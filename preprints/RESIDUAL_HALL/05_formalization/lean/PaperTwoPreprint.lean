import PaperTwoR3
import FairDirections

/- The relay, coordinate maps and exterior seed are fixed before H is known.
Only the four-edge early prescriptions depend on the simple center H. -/
noncomputable section
namespace ResidualHall.Layout
open Finset Exterior

variable {a n b q k z : ℕ} [NeZero n]

def center_indicator (H : Fin n → Fin n → Bool) : MatrixN (Fin n) (Fin n) :=
  fun i v => if H i v then 1 else 0

def center_colors (p : Copy a ≃ Coord (Fin n)) (H : Fin n → Fin n → Bool) (d : Fin n ⊕ Fin z) :=
  useEdge ((p.trans (paint H d)).trans p.symm)

theorem center_lookup (p : Copy a ≃ Coord (Fin n)) (H : Fin n → Fin n → Bool) (i v : Copy a) :
    (∑ d : Fin n ⊕ Fin z, center_colors p H d i v) = used z H (p i) (p v) := by
  refine sum_congr rfl fun d _ => ?_
  unfold center_colors useEdge
  simp [Equiv.symm_apply_eq]

def CenterFits (j : Index a) (h : q+b = n) (p : Copy a ≃ Coord (Fin n))
    (names : Fin (a+1) ≃ Fin k ⊕ Fin n ⊕ Fin z)
    (f : Fin k → Equiv.Perm (Busy n q)) (H : Fin n → Fin n → Bool) :=
  Extension j (p.trans (left h).symm) (p.trans (right h).symm)
    names (fun d => useEdge (f d)) (center_colors p H)

theorem center_lift_network (j : Index a) (hj : j.val = 2) (h : q+b = n)
    (p : Copy a ≃ Coord (Fin n)) (names : Fin (a+1) ≃ Fin k ⊕ Fin n ⊕ Fin z)
    (f : Fin k → Equiv.Perm (Busy n q)) (H : Fin n → Fin n → Bool)
    (ok : CenterFits j h p names f H) :
    ∃ (x : Fin k → MatrixN (Holes n b) (Holes n b))
      (F : Color a → MatrixN (Side a) (Side a)), Full F ∧
      ∀ d, F (.inl d) = seed j (plan (p.trans (left h).symm) (p.trans (right h).symm)
        names (fun t => useEdge (f t)) (center_colors p H) x d) := by
  obtain ⟨x,F,hx,hf,hr,he⟩ := ok
  refine ⟨x,F,full_of_plan (j:=j) ?_ ?_ _ ?_ F hf hr ?_,hf⟩
  · intro e; rw [e] at hj; simp [first] at hj
  · intro e; rw [e] at hj; simp [second] at hj
  · intro d
    unfold plan
    cases names d with
    | inl t => exact patch_regular _ _ (hx t) (unit (f t))
    | inr w => exact unit _
  · intro i v
    obtain ⟨e,_⟩ := he i v
    exact ⟨e⟩

/-- Require the local commitments only. No restrictions on the exterior
other than the two internal marks and the full factorization equalities.
The matrices x have no regularity or capacity hypotheses. -/
def CenterExterior (j : Index a) (h : q+b = n) (p : Copy a ≃ Coord (Fin n))
    (names : Fin (a+1) ≃ Fin k ⊕ Fin n ⊕ Fin z)
    (f : Fin k → Equiv.Perm (Busy n q)) (H : Fin n → Fin n → Bool) :=
  ∃ (x : Fin k → MatrixN (Holes n b) (Holes n b))
    (F : Color a → MatrixN (Side a) (Side a)), Full F ∧
      ∀ d i v, F (.inl d) (.inr (j,i)) (.inr (j,v)) =
        plan (p.trans (left h).symm) (p.trans (right h).symm)
          names (fun t => useEdge (f t)) (center_colors p H) x d i v

theorem center_any_iff (j : Index a) (hj : j.val = 2) (h : q+b = n)
    (p : Copy a ≃ Coord (Fin n)) (names : Fin (a+1) ≃ Fin k ⊕ Fin n ⊕ Fin z)
    (f : Fin k → Equiv.Perm (Busy n q)) (H : Fin n → Fin n → Bool) :
    CenterExterior j h p names f H ↔ CenterFits j h p names f H := by
  let l := p.trans (left h).symm
  let r := p.trans (right h).symm
  have h1 : j ≠ first := by intro e; rw [e] at hj; simp [first] at hj
  have h2 : j ≠ second := by intro e; rw [e] at hj; simp [second] at hj
  constructor
  · rintro ⟨x,F,hf,he⟩
    let y := plan l r names (fun t => useEdge (f t)) (center_colors p H) x
    have reg (d : Fin (a+1)) : Regular (y d) 1 := by
      have hy := restricted hf j h1 h2 d
      simp_rw [he] at hy
      exact hy
    have hx (t : Fin k) : Regular (x t) 1 := by
      constructor
      · intro i
        have e := (reg (names.symm (.inl t))).1 (l.symm (.inl i))
        unfold row y plan at e
        rw [names.apply_symm_apply,l.apply_symm_apply] at e
        simp only [Sum.elim_inl] at e
        rw [Equiv.sum_comp r (patch (x t) (useEdge (f t)) (.inl i)),Fintype.sum_sum_type] at e
        simpa [patch,row] using e
      · intro v
        have e := (reg (names.symm (.inl t))).2 (r.symm (.inl v))
        unfold col y plan at e
        rw [names.apply_symm_apply,r.apply_symm_apply] at e
        simp only [Sum.elim_inl] at e
        rw [Equiv.sum_comp l (fun i => patch (x t) (useEdge (f t)) i (.inl v)),
          Fintype.sum_sum_type] at e
        simpa [patch,col] using e
    have off (i v : Copy a) (ne : i ≠ v) : ∑ d, y d i v ≤ 1 := by
      have e := hf.1 (.inr (j,i)) (.inr (j,v))
      rw [Fintype.sum_sum_type] at e
      have hh : host (.inr (j,i)) (.inr (j,v)) = 1 := by simp [host,center,ne]
      rw [hh] at e
      unfold y
      simp_rw [he] at e
      exact (Nat.le_add_right _ _).trans e.le
    obtain ⟨g,hg⟩ := host_completion j h1 h2 y reg off
    exact ⟨x,g,hx,hg⟩
  · intro ok
    obtain ⟨x,F,hf,he⟩ := center_lift_network j hj h p names f H ok
    refine ⟨x,F,hf,fun d i v => ?_⟩
    rw [he]
    simp [seed]

theorem center_criterion (j : Index a) (hj : j ≠ first) (hj' : j ≠ second)
    (h : q+b = n) (hk : 1 ≤ k) (hkb : k ≤ b)
    (p : Copy a ≃ Coord (Fin n)) (names : Fin (a+1) ≃ Fin k ⊕ Fin n ⊕ Fin z)
    (f : Fin k → Equiv.Perm (Busy n q))
    (hf : ∀ d i, Relay.Fixed k q d.val (src i) (dst (f d i)))
    (H : Fin n → Fin n → Bool) :
    CenterFits j h p names f H ↔
      ∃ x, x ≤ center_indicator H ∧ Bounded k x ∧ q*k ≤ mass x := by
  let l := p.trans (left h).symm
  let r := p.trans (right h).symm
  let c := freeCap h z k H
  have stock (i v : Copy a) (ne : i ≠ v) :
      patch c (fun u w => ∑ d, useEdge (f d) u w) (l i) (r v) +
        (∑ d : Fin n ⊕ Fin z, center_colors p H d i v) ≤ 1 := by
    rw [center_lookup]
    have a1 : left h (l i) = p i := (left h).apply_symm_apply _
    have a2 : right h (r v) = p v := (right h).apply_symm_apply _
    rw [← a1,← a2]
    exact available_off h z _ f hf _ _ (by rw [a1,a2]; exact p.injective.ne ne)
  have full (u v : Holes n b) :
      (if l.symm (.inl u) = r.symm (.inl v) then k else
      1 - ∑ d : Fin n ⊕ Fin z, center_colors p H d (l.symm (.inl u)) (r.symm (.inl v))) ≤ c u v := by
    rw [center_lookup]
    simp [l,r,c,freeCap]
  unfold CenterFits
  rw [extension_iff j hj hj' l r names (fun d => useEdge (f d)) (center_colors p H)
    (fun _ => unit _) (fun _ => unit _) c stock full]
  let P := fun i v => c (.inl i) (.inr v)
  let Q := fun i v => c (.inr v) (.inl i)
  let R := fun i v => c (.inr i) (.inr v)
  have mat : c = join (center_indicator H) P Q R := by
    funext i v
    rcases i with i|i <;> rcases v with v|v
    · change (if Coord.A i = Coord.B v then k else 1-used z H (Coord.A i) (Coord.B v)) = center_indicator H i v
      rw [if_neg (by simp), remaining]
      rfl
    all_goals rfl
  have hP : ∀ i v, 1 ≤ P i v := fun i v => (arms h hk z H i v).1
  have hQ : ∀ i v, 1 ≤ Q i v := fun i v => (arms h hk z H i v).2
  rw [mat, block_iff R hP hQ (by simp; omega) (by simpa using hkb),
    Fintype.card_fin, show n-b = q by omega]

/-- One and the same choice of layout works for every simple center,
including when q*k exceeds the size of a perfect matching. -/
theorem all_centers (ha : 1 ≤ a) (hw : 2*a+6 = 4*n) (hz : k+n+z = a+1)
    (h : q+b = n) (hk : 1 ≤ k) (hkb : k ≤ b) :
  ∃ (j : Index a) (p : Copy a ≃ Coord (Fin n))
    (names : Fin (a+1) ≃ Fin k ⊕ Fin n ⊕ Fin z)
    (f : Fin k → Equiv.Perm (Busy n q)),
    j.val = 2 ∧ (∀ d i, Relay.Fixed k q d.val (src i) (dst (f d i))) ∧
    ∀ H, CenterExterior j h p names f H ↔
      ∃ x, x ≤ center_indicator H ∧ Bounded k x ∧ q*k ≤ mass x := by
  let j : Index a := ⟨2,by omega⟩
  let p : Copy a ≃ Holes n b ⊕ Busy n q := Fintype.equivOfCardEq (by
    rw [size]
    simp only [Holes,Busy,Fintype.card_sum,Fintype.card_fin,width]
    omega)
  let names : Fin (a+1) ≃ Fin k ⊕ Fin n ⊕ Fin z := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  choose f hf using relay_perm (show k+q ≤ n by omega)
  refine ⟨j,p.trans (left h),names,f,rfl,hf,fun H => ?_⟩
  rw [center_any_iff j rfl]
  exact center_criterion j (by simp [j,first]) (by simp [j,second]) h hk hkb _ names f hf H

end ResidualHall.Layout
end


noncomputable section
namespace ResidualHall.Tariff
open Extension Finset PoissonReserve
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

/-- Test the ceiling for a constant shared by both laws of Paper 1. -/
def ceilingCap (n j : Nat) : Rat := (count n)^j *
  ((List.range j).map fun i : Nat => (1-(i:Rat)*((58/553)/n))).prod

theorem ceiling_cast (n j : ℕ) :
    (ceilingCap n j : ℝ) = capN n (58/553) j := by
  unfold ceilingCap capN degreeProfile
  rw [Private.listprod,Rat.cast_mul,Rat.cast_pow,castCount]
  push_cast <;> rfl

theorem ceiling_nonneg {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    0 ≤ capN n (58/553) j := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold capN degreeProfile
  refine mul_nonneg (by unfold meanN; positivity) (prod_nonneg fun i h => sub_nonneg.mpr ?_)
  rw [← mul_div_assoc,div_le_one hn']
  exact (mul_le_of_le_one_right (Nat.cast_nonneg i) (by norm_num)).trans
    (by exact_mod_cast (mem_range.mp h).le.trans hj)

/-- Even at the ceiling the next demand fails for each budget.
The two strict lower bounds are on the attained common maxima. -/
theorem ceiling_obstruction :
    Side 48 25 (capN 48 (58/553)) (47/100000) false ∧
    Side 96 51 (capN 96 (58/553)) (14/100000000) false := by
  constructor
  · have t : test 48 25 10 15 (ceilingCap 48) (47/100000) false = true := by decide +kernel
    simpa using fromTest (by decide) (by decide) (by decide) (by decide) (by decide)
      (ceiling_cast 48) (fun _ _ hj => ceiling_nonneg (by decide) hj) t
  · have t : test 96 51 21 31 (ceilingCap 96) (14/100000000) false = true := by decide +kernel
    simpa using fromTest (by decide) (by decide) (by decide) (by decide) (by decide)
      (ceiling_cast 96) (fun _ _ hj => ceiling_nonneg (by decide) hj) t

end ResidualHall.Tariff
end
