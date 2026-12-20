module

public import PoissonReserve.Paper1.LocalChecker

/-!
# P3: catalogue of local configurations

`Cfg` lists the shapes that a block, or a pair of blocks joined in both directions, can take.
Coefficients are evaluated at the end `x` of a time window. `buds` lists the budgets of all
pinned configurations sharing a shape.
-/

@[expose] public section


namespace PoissonReserve.Paper1

/-! ## Coefficients -/

/-- Block coefficients; `o = true` is the original tensor, `μ ≡ 1/2`. -/
def muQ (o : Bool) (m : ℕ) : ℚ := if o then 1/2 else if m = 1 then 66/125 else if m = 2 then 131/250 else 1/2
def cA (o : Bool) (x : ℚ) (m : ℕ) : ℚ := muQ o m * x
def cOO (o : Bool) (x : ℚ) (m : ℕ) : ℚ := 3/2 * (1 + 2 * x) / (1 + cA o x m) ^ 2 - 1
def cOI (o : Bool) (x : ℚ) (m : ℕ) : ℚ := (1 + 2 * x) / (1 + cA o x m) - 1
/-- Transit coefficient without (`false`) or with (`true`) a pinned input. -/
def cT (x : ℚ) (t : Bool) : ℚ :=
  if t then (1 + 2 * x) / ((1 + 1/2 * x) * (1 + x)) - 1 else 1/2 * x

/-- External output of a block of a reciprocal pair: pinned (shared or not) or free. -/
inductive Ext
  | pin (s : Bool)
  | free (p : Option Bool)
deriving DecidableEq

def sz (p : Option Bool) : ℕ := if p.isSome then 1 else 0
def Ext.size : Ext → ℕ
  | .pin s => s.toNat
  | .free p => sz p
def Ext.pinned : Ext → Bool
  | .pin _ => true
  | .free _ => false
def Ext.port : Ext → Port
  | .pin _ => .pin
  | .free p => .free p

/-- Second member of a residual transit pair. -/
inductive Tr
  | T (t : Bool)
  | C (s : Bool)
deriving DecidableEq

def Tr.coef (o : Bool) (x : ℚ) : Tr → ℚ
  | .T t => cT x t
  | .C s => cOI o x (1 + s.toNat)

inductive Cfg
  | zero
  | one (p : Option Bool)
  | two (p q : Option Bool)
  | twoB (p q : Option Bool)
  | oneT (t : Bool) (p : Option Bool)
  | oneC (s : Bool) (p : Option Bool)
  | twoA (p q : Option Bool)
  | oii (p : Option Bool)
  | tt (t : Bool) (u : Tr)
  | at (t : Bool) (p : Option Bool)
  | qq (pe pf : Bool) (x w : Ext)
deriving DecidableEq

def form0 : Form4 := ⟨1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def par (a b : ℚ) : ℚ := a + b + a * b

def Cfg.form (o : Bool) (x : ℚ) : Cfg → Form4
  | .zero => form0
  | .one _ => form0
  | .two _ _ => { form0 with r12 := 1/2 }
  | .twoB p q => { form0 with r12 := cOO o x (sz p + sz q) }
  | .oneT t _ => { form0 with c1 := cT x t }
  | .oneC s p => { form0 with c1 := cOI o x (s.toNat + sz p) }
  | .twoA p q => { form0 with r12 := 1/2, c1 := cA o x (sz p + sz q), c2 := cA o x (sz p + sz q) }
  | .oii _ => { form0 with m1 := 2/3 }
  | .tt t u => { form0 with r12 := par (cT x t) (u.coef o x) }
  | .at t p => { form0 with r12 := par (cA o x (1 + sz p)) (cT x t), r13 := cA o x (1 + sz p), r23 := 1/2 }
  | .qq pe pf a b =>
    let o1 := if pe || a.pinned then cOI o x (1 + a.size) else cA o x (1 + a.size)
    let o2 := if pf || b.pinned then cOI o x (1 + b.size) else cA o x (1 + b.size)
    { form0 with
      r12 := if pe || pf then 0 else par o1 o2
      r13 := if pe || a.pinned then 0 else if pf then cOO o x (1 + a.size) else 1/2
      r24 := if pf || b.pinned then 0 else if pe then cOO o x (1 + b.size) else 1/2
      r14 := if pe || b.pinned then 0 else o2
      r23 := if pf || a.pinned then 0 else o1 }

def freeIf (b : Bool) : Port := if b then .pin else .free none

def Cfg.shape (o : Bool) (x : ℚ) (c : Cfg) : Shape :=
  match c with
  | .zero => ⟨c.form o x, .pin, .pin, .pin, .pin, none⟩
  | .one p => ⟨c.form o x, .free p, .pin, .pin, .pin, none⟩
  | .two p q => ⟨c.form o x, .free p, .free q, .pin, .pin, none⟩
  | .twoB p q => ⟨c.form o x, .free p, .free q, .pin, .pin, none⟩
  | .oneT _ p => ⟨c.form o x, .free p, .pin, .pin, .pin, some false⟩
  | .oneC _ p => ⟨c.form o x, .free p, .pin, .pin, .pin, some true⟩
  | .twoA p q => ⟨c.form o x, .free p, .free q, .pin, .pin, some false⟩
  | .oii p => ⟨c.form o x, .free p, .pin, .pin, .pin, none⟩
  | .tt _ _ => ⟨c.form o x, .free none, .free none, .pin, .pin, none⟩
  | .at _ p => ⟨c.form o x, .free none, .free none, .free p, .pin, none⟩
  | .qq pe pf a b => ⟨c.form o x, freeIf pe, freeIf pf, a.port, b.port, none⟩

/-! ## Budgets -/

/-- Prices over a ring; `qh` is half the price of a reciprocal pair. -/
structure PriceR (R : Type*) where
  (d u p v0 v1 w qh vB t : R)

section budgets
variable {R : Type*} [Add R] [Sub R] [Mul R] [NatCast R]

def PriceR.lab (π : PriceR R) (b : Bool) : R := if b then π.v1 else π.v0
def PriceR.fl (π : PriceR R) : Option Bool → R
  | none => ((0 : ℕ) : R)
  | some b => π.lab b

/-- Budget of one block: pinned outputs `k` (`ks` shared), pinned inputs `l`, free outputs `o`
(`os` shared), inflow, outflow and reciprocal flag. -/
def PriceR.bud (π : PriceR R) (k l ks o os : ℕ) (inn out : R) (rec : ℕ) : R :=
  π.d + (k : R) * π.u + ((l : R) - (ks : R)) * π.p + (inn - out) + (o : R) * π.w +
    (rec : R) * π.qh + ((if ks + os = 2 then 1 else 0 : ℕ) : R) * π.vB - ((k : R) - (ks : R)) * π.t

def Cfg.buds (π : PriceR R) : Cfg → List R
  | .zero => (List.range 3).flatMap fun k => (List.range (4 - k)).flatMap fun l =>
      (List.range (k + 1)).flatMap fun ks => (List.range (4 - k - l)).map fun (i : ℕ) =>
        π.bud k l ks 0 0 ((i : R) * π.v0) ((0 : ℕ) : R) 0
  | .one p => (List.range 2).flatMap fun k => (List.range (3 - k)).flatMap fun l =>
      (List.range (k + 1)).map fun ks => π.bud k l ks 1 (sz p) ((0 : ℕ) : R) (π.fl p) 0
  | .two p q => [π.bud 0 0 0 2 (sz p + sz q) ((0 : ℕ) : R) (π.fl p + π.fl q) 0]
  | .twoB p q => [π.bud 0 1 0 2 (sz p + sz q) ((0 : ℕ) : R) (π.fl p + π.fl q) 0]
  | .oneT t p => [π.bud 0 t.toNat 0 1 (sz p) π.v0 (π.fl p) 0]
  | .oneC s p => [π.bud 1 0 s.toNat 1 (sz p) π.v1 (π.fl p) 0]
  | .twoA p q => [π.bud 0 0 0 2 (sz p + sz q) π.v0 (π.fl p + π.fl q) 0]
  | .oii p => [π.bud 0 0 0 1 (sz p) (((2 : ℕ) : R) * π.v0) (π.fl p) 0]
  | .tt t u => [π.bud 0 t.toNat 0 1 1 ((0 : ℕ) : R) ((0 : ℕ) : R) 0 +
      match u with
      | .T t' => π.bud 0 t'.toNat 0 1 1 ((0 : ℕ) : R) ((0 : ℕ) : R) 0
      | .C s => π.bud 1 0 s.toNat 1 1 ((0 : ℕ) : R) ((0 : ℕ) : R) 0]
  | .at t p => [π.bud 0 t.toNat 0 1 1 ((0 : ℕ) : R) ((0 : ℕ) : R) 0 +
      π.bud 0 0 0 2 (1 + sz p) ((0 : ℕ) : R) (π.fl p) 0]
  | .qq pe pf a b =>
    let one := fun (pe pf : Bool) (a : Ext) =>
      π.bud (pe.toNat + a.pinned.toNat) pf.toNat (pe.toNat + if a.pinned then a.size else 0)
        ((!pe).toNat + (!a.pinned).toNat) ((!pe).toNat + if a.pinned then 0 else a.size)
        ((0 : ℕ) : R) (match a with | .pin _ => ((0 : ℕ) : R) | .free p => π.fl p) 1
    [one pe pf a + one pf pe b]

end budgets

/-! ## Enumeration and the check of one certificate -/

def ports : List (Option Bool) := [none, some false, some true]
def exts : List Ext := [.pin false, .pin true, .free none, .free (some false), .free (some true)]
def bools : List Bool := [false, true]

def allCfg : List Cfg :=
  [.zero] ++ ports.map .one ++ ports.flatMap (fun p => ports.map (.two p)) ++
    ports.flatMap (fun p => ports.map (.twoB p)) ++ bools.flatMap (fun t => ports.map (.oneT t)) ++
    bools.flatMap (fun t => ports.map (.oneC t)) ++ ports.flatMap (fun p => ports.map (.twoA p)) ++
    ports.map .oii ++ bools.flatMap (fun t => [.tt t (.T false), .tt t (.T true), .tt t (.C false),
      .tt t (.C true)]) ++ bools.flatMap (fun t => ports.map (.at t)) ++
    bools.flatMap (fun a => bools.flatMap fun b => exts.flatMap fun c => exts.map (.qq a b c))

theorem mem_bools (b : Bool) : b ∈ bools := by cases b <;> simp [bools]
theorem mem_ports (p : Option Bool) : p ∈ ports := by
  rcases p with _ | b
  · simp [ports]
  · cases b <;> simp [ports]
theorem mem_exts (a : Ext) : a ∈ exts := by
  rcases a with b | p
  · cases b <;> simp [exts]
  · have := mem_ports p
    simp only [ports, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h <;> subst h <;> simp [exts]

theorem mem_allCfg (c : Cfg) : c ∈ allCfg := by
  simp only [allCfg, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton]
  rcases c with _ | p | ⟨p, q⟩ | ⟨p, q⟩ | ⟨t, p⟩ | ⟨t, p⟩ | ⟨p, q⟩ | p | ⟨t, u⟩ | ⟨t, p⟩ |
    ⟨a, b, c, d⟩
  · simp
  · simp [mem_ports]
  · simp [mem_ports]
  · simp [mem_ports]
  · simp [mem_ports, mem_bools]
  · simp [mem_ports, mem_bools]
  · simp [mem_ports]
  · simp [mem_ports]
  · rcases u with u | u <;> cases u <;> simp [mem_bools]
  · simp [mem_ports, mem_bools]
  · simp [mem_bools, mem_exts]

/-- Table of eliminated forms of a window, aligned with `allCfg`. -/
def tableOk (o : Bool) (x : ℚ) (Ts : List Tree) : Bool :=
  Ts.length == allCfg.length && (allCfg.zip Ts).all fun p => treeOk (p.1.shape o x) p.2

/-- Extra cost of two unpinned inputs. -/
def Cfg.offset (C : ℕ) : Cfg → ℕ
  | .oii _ => 2 * C
  | _ => 0

def rowOk (o : Bool) (x : ℚ) (R : RowN) (C : ℕ) (P : List (PriceR ℤ)) (Ts : List Tree) (Vs : List ℕ) : Bool :=
  R.ok && belowOk 12 1 0 0 C R.H0.s R.H0.knots && (Vs.length == allCfg.length) &&
    (allCfg.zip (Ts.zip Vs)).all fun q =>
      (P.all fun π => (q.1.buds π).all fun b => decide (((q.2.2 + q.1.offset C : ℕ) : ℤ) ≤ b)) &&
        shapeOk R (q.1.shape o x) q.2.1 q.2.2

/-- Real version of `Cfg.offset`. -/
def Cfg.offR (C : ℝ) : Cfg → ℝ
  | .oii _ => 2 * C
  | _ => 0

/-- What a certified price provides: every shape is paid by every budget that uses it. -/
structure LocalOk (o : Bool) (x : ℚ) (H : Bool → ℝ → ℝ) (π : PriceR ℝ) : Prop where
  nonneg : ∀ b z, 0 ≤ z → 0 ≤ H b z
  pays : ∃ C : ℝ, (∀ z : ℝ, 0 ≤ z → z ^ 2 / 12 ≤ C + H false z) ∧
    ∀ c : Cfg, ∀ b ∈ c.buds π,
      ShapeBound H (c.shape o x) (b - c.offR C)

end PoissonReserve.Paper1
