module

public import PoissonReserve.Paper1.QuadChecker

/-!
# P3: soundness of the local checker

A port is absent, private, or labelled by the potential of its receiver. `shapeOk` runs over the
branches of the labelled ports; `shape_sound` turns a successful run into the real inequality.
-/

@[expose] public section


namespace PoissonReserve.Paper1

inductive Port
  | pin
  | free (p : Option Bool)
deriving DecidableEq

/-- A potential certificate: scale and the two labelled potentials. -/
structure RowN where
  (D : ℕ) (H0 H1 : PotN)

def RowN.pot (R : RowN) (b : Bool) : PotN := if b then R.H1 else R.H0

/-- Potentials in the original units. -/
noncomputable def RowN.H (R : RowN) (b : Bool) (y : ℝ) : ℝ :=
  potR (R.pot b).s (R.pot b).knots (R.D * y) / (R.D : ℝ) ^ 2

/-- Contribution of a port; on an absent variable it cancels the linear load. -/
noncomputable def portVal (H : Bool → ℝ → ℝ) : Port → ℝ → ℝ
  | .pin, y => -(2 * y)
  | .free none, _ => 0
  | .free (some b), y => H b y

noncomputable def inVal (H : Bool → ℝ → ℝ) : Option Bool → ℝ → ℝ
  | none, _ => 0
  | some b, z => H b z

def RowN.branches (R : RowN) : Port → List Branch
  | .pin => [⟨false, 0, 0, 0⟩]
  | .free none => [⟨false, R.D, 0, 0⟩]
  | .free (some b) => (R.pot b).brs

def PotN.ok (P : PotN) (D : ℕ) : Bool :=
  (match P.knots with | p :: _ => p.1 == 0 | [] => false) && coverOk D P.s P.knots P.brs

def RowN.ok (R : RowN) : Bool := decide (0 < R.D) && R.H0.ok R.D && R.H1.ok R.D

/-- Eliminated forms, one for each tail pattern of the ports. -/
inductive Tree
  | leaf (G : GForm)
  | node (f t : Tree)

structure Shape where
  (F : Form4) (p1 p2 p3 p4 : Port) (inp : Option Bool)

def finalOk (R : RowN) (inp : Option Bool) (W : ℕ) (G : GForm) (l1 l2 l3 l4 cp cn : ℕ) : Bool :=
  match inp with
  | none => Nat.ble (G.cst l1 l2 l3 l4 + G.den * cp) (G.den * (W + cn))
  | some b => belowOk G.den G.A (G.lin l1 l2 l3 l4) (G.cst l1 l2 l3 l4 + G.den * cp) (W + cn)
      (R.pot b).s (R.pot b).knots

def Tree.sub (T : Tree) (t : Bool) : Tree :=
  match T with
  | .leaf G => .leaf G
  | .node a b => if t then b else a

def Tree.get (T : Tree) (dflt : GForm) : GForm :=
  match T with
  | .leaf G => G
  | .node _ _ => dflt

def g0 : GForm := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

/-- The eliminated forms in `T` are correct on every tail pattern in use. -/
def portTails : Port → List Bool
  | .free (some _) => [false, true]
  | _ => [false]

def treeOk (S : Shape) (T : Tree) : Bool :=
  (portTails S.p1).all fun t1 => (portTails S.p2).all fun t2 => (portTails S.p3).all fun t3 =>
    (portTails S.p4).all fun t4 =>
      ((((T.sub t1).sub t2).sub t3).sub t4 |>.get g0).ok S.F t1 t2 t3 t4

def shapeOk (R : RowN) (S : Shape) (T : Tree) (W : ℕ) : Bool :=
  (R.branches S.p1).all fun b1 => let T1 := T.sub b1.t
    (R.branches S.p2).all fun b2 => let T2 := T1.sub b2.t
      (R.branches S.p3).all fun b3 => let T3 := T2.sub b3.t
        (R.branches S.p4).all fun b4 =>
          finalOk R S.inp W ((T3.sub b4.t).get g0) b1.l b2.l b3.l b4.l
            (b1.cp + b2.cp + b3.cp + b4.cp) (b1.cn + b2.cn + b3.cn + b4.cn)

theorem branch_cover (R : RowN) (hR : R.ok = true) (p : Port) (y : ℝ) (hy : 0 ≤ y) :
    ∃ b ∈ R.branches p, (b.t ∈ portTails p) ∧ (R.D : ℝ) ^ 2 * portVal R.H p y ≤ b.val R.D (R.D * y) := by
  simp only [RowN.ok, Bool.and_eq_true, decide_eq_true_eq] at hR
  have hD : (0 : ℝ) < R.D := by exact_mod_cast hR.1.1
  match p with
  | .pin =>
    refine ⟨⟨false, 0, 0, 0⟩, by simp [RowN.branches], by simp [portTails], le_of_eq ?_⟩
    simp [portVal, Branch.val, tailCoeff]; ring
  | .free none =>
    refine ⟨⟨false, R.D, 0, 0⟩, by simp [RowN.branches], by simp [portTails], le_of_eq ?_⟩
    simp [portVal, Branch.val, tailCoeff]
  | .free (some c) =>
    have hP : (R.pot c).ok R.D = true := by cases c <;> simp [RowN.pot, hR]
    simp only [PotN.ok, Bool.and_eq_true] at hP
    obtain ⟨b, hb, hv⟩ := cover_spec R.D (R.pot c).s _ _ hP.2 (R.D * y) (by
      intro q hq
      cases hK : (R.pot c).knots with
      | nil => simp [hK] at hq
      | cons a as =>
        rw [hK] at hq hP
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
        have h0 : a.1 = 0 := by simpa using hP.1
        rw [← hq, h0]; simpa using mul_nonneg hD.le hy)
    refine ⟨b, hb, by cases h : b.t <;> simp [portTails], ?_⟩
    simp only [portVal, RowN.H]
    rwa [mul_div_cancel₀ _ (by positivity)]

/-- Real inequality certified for a shape. -/
def ShapeBound (H : Bool → ℝ → ℝ) (S : Shape) (W : ℝ) : Prop :=
  ∀ y1 y2 y3 y4 z : ℝ, 0 ≤ y1 → 0 ≤ y2 → 0 ≤ y3 → 0 ≤ y4 → 0 ≤ z → (S.inp = none → z = 0) →
    S.F.quad y1 y2 y3 y4 z + 2 * (y1 + y2 + y3 + y4) +
      (portVal H S.p1 y1 + portVal H S.p2 y2 + portVal H S.p3 y3 + portVal H S.p4 y4) -
        inVal H S.inp z ≤ W

theorem final_sound (R : RowN) (hR : R.ok = true) (inp : Option Bool) (W : ℕ) (G : GForm)
    (l1 l2 l3 l4 cp cn : ℕ) (h : finalOk R inp W G l1 l2 l3 l4 cp cn = true)
    (z : ℝ) (hz : 0 ≤ z) (hi : inp = none → z = 0) :
    (G.A * (R.D * z) ^ 2 + G.lin l1 l2 l3 l4 * (R.D * z) + G.cst l1 l2 l3 l4 : ℝ) ≤
      G.den * (W + cn - cp + (R.D : ℝ) ^ 2 * inVal R.H inp z) := by
  simp only [RowN.ok, Bool.and_eq_true, decide_eq_true_eq] at hR
  have hD : (0 : ℝ) < R.D := by exact_mod_cast hR.1.1
  match inp with
  | none =>
    rw [hi rfl]
    simp only [finalOk, Nat.ble_eq] at h
    have h' : (G.cst l1 l2 l3 l4 + G.den * cp : ℝ) ≤ G.den * (W + cn) := by exact_mod_cast h
    simp only [inVal]; nlinarith
  | some b =>
    have hP : (R.pot b).ok R.D = true := by cases b <;> simp [RowN.pot, hR]
    simp only [PotN.ok, Bool.and_eq_true] at hP
    simp only [finalOk] at h
    have h1 := below_spec _ _ _ _ _ _ _ h (R.D * z) (by
      intro q hq
      cases hK : (R.pot b).knots with
      | nil => simp [hK] at hq
      | cons a as =>
        rw [hK] at hq hP
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
        have h0 : a.1 = 0 := by simpa using hP.1
        rw [← hq, h0]; simpa using mul_nonneg hD.le hz)
    simp only [inVal, RowN.H]
    rw [mul_div_cancel₀ _ (by positivity)]
    push_cast at h1
    linarith

theorem shape_sound (R : RowN) (hR : R.ok = true) (S : Shape) (T : Tree) (hT : treeOk S T = true)
    (W : ℕ) (h : shapeOk R S T W = true) : ShapeBound R.H S ((W : ℝ) / (R.D : ℝ) ^ 2) := by
  intro y1 y2 y3 y4 z h1 h2 h3 h4 hz hi
  obtain ⟨b1, m1, t1, v1⟩ := branch_cover R hR S.p1 y1 h1
  obtain ⟨b2, m2, t2, v2⟩ := branch_cover R hR S.p2 y2 h2
  obtain ⟨b3, m3, t3, v3⟩ := branch_cover R hR S.p3 y3 h3
  obtain ⟨b4, m4, t4, v4⟩ := branch_cover R hR S.p4 y4 h4
  simp only [shapeOk, List.all_eq_true] at h
  simp only [treeOk, List.all_eq_true] at hT
  have hf := h b1 m1 b2 m2 b3 m3 b4 m4
  have hG := hT b1.t t1 b2.t t2 b3.t t3 b4.t t4
  set G := ((((T.sub b1.t).sub b2.t).sub b3.t).sub b4.t).get g0 with hGd
  have hden : 0 < G.den := by
    simp only [GForm.ok, Bool.and_eq_true, decide_eq_true_eq] at hG; exact hG.1
  have hden' : (0 : ℝ) < G.den := by exact_mod_cast hden
  have hDn : 0 < R.D := by
    simp only [RowN.ok, Bool.and_eq_true, decide_eq_true_eq] at hR; exact hR.1.1
  have hD : (0 : ℝ) < R.D := by exact_mod_cast hDn
  have e1 := G.bound S.F _ _ _ _ hG b1.l b2.l b3.l b4.l (R.D * y1) (R.D * y2) (R.D * y3)
    (R.D * y4) (R.D * z)
  have e2 := final_sound R hR S.inp W G b1.l b2.l b3.l b4.l _ _ hf z hz hi
  have e3 := le_of_mul_le_mul_left (e1.trans e2) hden'
  rw [le_div_iff₀ (by positivity)]
  have e4 : S.F.quad (R.D * y1) (R.D * y2) (R.D * y3) (R.D * y4) (R.D * z) =
      S.F.quad y1 y2 y3 y4 z * (R.D : ℝ) ^ 2 := by simp only [Form4.quad]; ring
  rw [e4] at e3
  push_cast at e3
  simp only [Branch.val] at v1 v2 v3 v4
  nlinarith

end PoissonReserve.Paper1
