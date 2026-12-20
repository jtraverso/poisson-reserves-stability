module

public import PoissonReserve.Paper1.Gamma2Form

/-!
# γ₂(V) = 58/(553 s): assembly of the local inequalities

Unpaired blocks are bounded one at a time; the two blocks of a reverse pair `a ⇄ b`
(edges in both directions) are bounded together.  A block lies in at most one reverse pair
(`rev_unique`), so pairing is an involution and `∑_a β_a ≥ 0`.  Scaling then gives
`(∑ x)² ≤ D₀ s Q(x)` and the final bound `zbar_quadratic_bound`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1.Gamma2

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

section Assembly
variable (src : E → B) (dst : E → Option B) (x : E → ℝ)

omit [Fintype B] [DecidableEq B] in
theorem small_sum (hx : ∀ e, 0 ≤ x e) (s : Finset E) (hs : s.card ≤ 2) :
    ∃ y1 y2 : ℝ, 0 ≤ y1 ∧ 0 ≤ y2 ∧ ∑ e ∈ s, x e = y1 + y2 ∧
      ∑ e ∈ s, x e ^ 2 = y1 ^ 2 + y2 ^ 2 ∧ ∑ e ∈ s, Hp (x e) = Hp y1 + Hp y2 ∧
      (s.card ≤ 1 → y2 = 0) ∧ (s.card = 0 → y1 = 0) := by
  rcases (by omega : s.card = 0 ∨ s.card = 1 ∨ s.card = 2) with h | h | h
  · rw [Finset.card_eq_zero] at h; subst h
    exact ⟨0, 0, le_rfl, le_rfl, by simp, by simp, by simp [Hp_zero], fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    exact ⟨x a, 0, hx a, le_rfl, by simp, by simp, by simp [Hp_zero], fun _ => rfl, by simp⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    refine ⟨x a, x b, hx a, hx b, Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab,
      fun h1 => ?_, fun h1 => ?_⟩ <;> rw [Finset.card_pair hab] at h1 <;> omega

/-- `a` and `b` form a reverse pair: there are edges `a → b` and `b → a`. -/
def Rev (a b : B) : Prop :=
  (∃ e, src e = a ∧ dst e = some b) ∧ (∃ g, src g = b ∧ dst g = some a)

omit [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B] in
theorem rev_symm {a b : B} (h : Rev src dst a b) : Rev src dst b a := ⟨h.2, h.1⟩

omit [Fintype B] in
theorem rev_unique (hinc : ∀ a, (Out src a).card + (Inc dst a).card ≤ 3)
    {a b b' : B} (h : Rev src dst a b) (h' : Rev src dst a b') : b = b' := by
  by_contra hne
  obtain ⟨⟨e, he1, he2⟩, ⟨g, hg1, hg2⟩⟩ := h
  obtain ⟨⟨e', he1', he2'⟩, ⟨g', hg1', hg2'⟩⟩ := h'
  have hee : e ≠ e' := fun h => hne (Option.some_injective _ (by rw [← he2, ← he2', h]))
  have hgg : g ≠ g' := fun h => hne (by rw [← hg1, ← hg1', h])
  have h1 : ({e, e'} : Finset E) ⊆ Out src a := by
    intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl <;> simp [Out, *]
  have h2 : ({g, g'} : Finset E) ⊆ Inc dst a := by
    intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl <;> simp [Inc, *]
  have c1 := Finset.card_le_card h1
  have c2 := Finset.card_le_card h2
  rw [Finset.card_pair hee] at c1
  rw [Finset.card_pair hgg] at c2
  have := hinc a
  omega

omit [Fintype B] in
theorem Rv_unpaired (a : B) (hnp : ∀ b, ¬ Rev src dst a b) : Rv src dst x a = 0 := by
  unfold Rv
  apply Finset.sum_eq_zero; intro e he
  apply Finset.sum_eq_zero; intro g hg
  rw [ite_eq_right_iff]; intro h
  exact (hnp (src g) ⟨⟨e, (Finset.mem_filter.mp he).2, h⟩, ⟨g, rfl, (Finset.mem_filter.mp hg).2⟩⟩).elim

omit [Fintype B] in
theorem beta_unpaired (hx : ∀ e, 0 ≤ x e) (hout : ∀ a, (Out src a).card ≤ 2)
    (hinc : ∀ a, (Out src a).card + (Inc dst a).card ≤ 3)
    (a : B) (hnp : ∀ b, ¬ Rev src dst a b) : 0 ≤ beta src dst x a := by
  have hR := Rv_unpaired src dst x a hnp
  have ho := hout a
  have hi := hinc a
  obtain ⟨y1, y2, hy1, hy2, hO1, hO2, hOH, hO3, hO4⟩ := small_sum x hx (Out src a) ho
  unfold beta SO SO2 SI
  rw [hR, hO1, hO2, hOH]
  rcases (by omega : (Out src a).card = 0 ∨ (Out src a).card = 1 ∨ (Out src a).card = 2)
    with h | h | h
  · have e1 := hO4 h
    have e2 := hO3 (by omega)
    subst e1; subst e2
    have hHI : 0 ≤ ∑ e ∈ Inc dst a, Hp (x e) := Finset.sum_nonneg (fun e _ => Hp_nonneg _)
    have h0 := Hp_zero
    linarith
  · have e2 := hO3 (by omega)
    subst e2
    obtain ⟨z1, z2, hz1, hz2, hI1, -, hIH, -, -⟩ := small_sum x hx (Inc dst a) (by omega)
    rw [hI1, hIH]
    have key := local_one_two y1 z1 z2 hz1 hz2
    have h0 := Hp_zero
    linarith
  · obtain ⟨z1, z2, hz1, hz2, hI1, -, hIH, hI3, -⟩ := small_sum x hx (Inc dst a) (by omega)
    have e2 := hI3 (by omega)
    subst e2
    rw [hI1, hIH]
    have key := local_two_one y1 y2 z1 hz1
    have h0 := Hp_zero
    linarith

/-- Edges from `a` requested by `b`. -/
def T (a b : B) : Finset E := (Out src a).filter (fun e => dst e = some b)

omit [Fintype B] in
theorem inc_filter_eq (a b : B) : (Inc dst a).filter (fun e => src e = b) = T src dst b a := by
  ext e; simp only [T, Out, Inc, Finset.mem_filter, Finset.mem_univ, true_and]; tauto

omit [Fintype B] in
theorem Rv_paired (hinc : ∀ a, (Out src a).card + (Inc dst a).card ≤ 3)
    {a b : B} (hab : Rev src dst a b) :
    Rv src dst x a = (∑ e ∈ T src dst a b, x e) * (∑ g ∈ T src dst b a, x g) := by
  have hcond : ∀ e ∈ Out src a, ∀ g ∈ Inc dst a,
      (if dst e = some (src g) then x e * x g else 0) =
        if dst e = some b then (if src g = b then x e * x g else 0) else 0 := by
    intro e he g hg
    have hea : src e = a := (Finset.mem_filter.mp he).2
    have hga : dst g = some a := (Finset.mem_filter.mp hg).2
    by_cases h1 : dst e = some (src g)
    · have hb : src g = b := rev_unique src dst hinc
        ⟨⟨e, hea, h1⟩, ⟨g, rfl, hga⟩⟩ hab |>.symm |> fun h => h.symm
      rw [if_pos h1, if_pos (by rw [h1, hb]), if_pos hb]
    · rw [if_neg h1]
      by_cases h2 : dst e = some b
      · rw [if_pos h2, if_neg]; intro hb; exact h1 (by rw [h2, hb])
      · rw [if_neg h2]
  unfold Rv
  rw [Finset.sum_congr rfl (fun e he => Finset.sum_congr rfl (fun g hg => hcond e he g hg))]
  rw [← inc_filter_eq src dst a b, T, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro e _
  apply Finset.sum_congr rfl; intro g _
  split_ifs <;> simp

omit [Fintype B] in
/-- `β_a` written through the reverse partner `b`. -/
theorem beta_split (hinc : ∀ a, (Out src a).card + (Inc dst a).card ≤ 3)
    {a b : B} (hab : Rev src dst a b) :
    beta src dst x a =
      553/58 + ((∑ e ∈ T src dst a b, x e ^ 2) + ∑ e ∈ (Out src a).filter (fun e => ¬ dst e = some b), x e ^ 2)
        - 2 * ((∑ e ∈ T src dst a b, x e) + ∑ e ∈ (Out src a).filter (fun e => ¬ dst e = some b), x e)
        - (((∑ e ∈ T src dst a b, x e) + ∑ e ∈ (Out src a).filter (fun e => ¬ dst e = some b), x e) ^ 2
            - ((∑ e ∈ T src dst a b, x e ^ 2) +
              ∑ e ∈ (Out src a).filter (fun e => ¬ dst e = some b), x e ^ 2)) / 2
        - ((∑ e ∈ T src dst a b, x e) + ∑ e ∈ (Out src a).filter (fun e => ¬ dst e = some b), x e)
            * ((∑ e ∈ T src dst b a, x e) + ∑ e ∈ (Inc dst a).filter (fun e => ¬ src e = b), x e) / 4
        - (∑ e ∈ T src dst a b, x e) * (∑ e ∈ T src dst b a, x e) / 64
        - ((∑ e ∈ T src dst a b, Hp (x e)) + ∑ e ∈ (Out src a).filter (fun e => ¬ dst e = some b), Hp (x e))
        + ((∑ e ∈ T src dst b a, Hp (x e)) + ∑ e ∈ (Inc dst a).filter (fun e => ¬ src e = b), Hp (x e)) := by
  have sO : ∀ F : E → ℝ, ∑ e ∈ Out src a, F e =
      (∑ e ∈ T src dst a b, F e) + ∑ e ∈ (Out src a).filter (fun e => ¬ dst e = some b), F e :=
    fun F => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have sI : ∀ F : E → ℝ, ∑ e ∈ Inc dst a, F e =
      (∑ e ∈ T src dst b a, F e) + ∑ e ∈ (Inc dst a).filter (fun e => ¬ src e = b), F e := by
    intro F; rw [← inc_filter_eq src dst a b]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  unfold beta SO SO2 SI
  rw [Rv_paired src dst x hinc hab, sO, sO, sO, sI, sI]

/-- Cardinalities around a reverse pair. -/
theorem card_split (a b : B) :
    (Out src a).card + (Inc dst a).card =
      (T src dst a b).card + ((Out src a).filter (fun e => ¬ dst e = some b)).card +
        (T src dst b a).card + ((Inc dst a).filter (fun e => ¬ src e = b)).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Out src a)
    (fun e => dst e = some b)
  have h2 := Finset.card_filter_add_card_filter_not (s := Inc dst a)
    (fun e => src e = b)
  rw [inc_filter_eq src dst a b] at h2
  unfold T at *
  omega

theorem T_pos {a b : B} (h : ∃ e, src e = a ∧ dst e = some b) : 1 ≤ (T src dst a b).card := by
  obtain ⟨e, h1, h2⟩ := h
  apply Finset.card_pos.mpr
  exact ⟨e, by simp [T, Out, h1, h2]⟩

/-- The two blocks of a reverse pair. -/
theorem beta_pair (hx : ∀ e, 0 ≤ x e) (hinc : ∀ a, (Out src a).card + (Inc dst a).card ≤ 3)
    {a b : B} (hab : Rev src dst a b) : 0 ≤ beta src dst x a + beta src dst x b := by
  have hba := rev_symm src dst hab
  rw [beta_split src dst x hinc hab, beta_split src dst x hinc hba]
  have ca := card_split src dst a b
  have cb := card_split src dst b a
  have ia := hinc a
  have ib := hinc b
  have p1 := T_pos src dst hab.1
  have p2 := T_pos src dst hab.2
  obtain ⟨p, p', hp, hp', hP1, hP2, hPH, hP3, -⟩ := small_sum x hx (T src dst a b) (by omega)
  obtain ⟨r, r', hr, hr', hR1, hR2, hRH, hR3, -⟩ := small_sum x hx (T src dst b a) (by omega)
  obtain ⟨ya, ya', hya, -, hA1, hA2, hAH, hA3, hA4⟩ :=
    small_sum x hx ((Out src a).filter (fun e => ¬ dst e = some b)) (by omega)
  obtain ⟨za, za', hza, -, hZ1, -, hZH, hZ3, hZ4⟩ :=
    small_sum x hx ((Inc dst a).filter (fun e => ¬ src e = b)) (by omega)
  obtain ⟨yb, yb', hyb, -, hB1, hB2, hBH, hB3, hB4⟩ :=
    small_sum x hx ((Out src b).filter (fun e => ¬ dst e = some a)) (by omega)
  obtain ⟨zb, zb', hzb, -, hW1, -, hWH, hW3, hW4⟩ :=
    small_sum x hx ((Inc dst b).filter (fun e => ¬ src e = a)) (by omega)
  rw [hP1, hP2, hPH, hR1, hR2, hRH, hA1, hA2, hAH, hZ1, hZH, hB1, hB2, hBH, hW1, hWH]
  have h0 := Hp_zero
  have eA := hA3 (by omega)
  have eZ := hZ3 (by omega)
  have eB := hB3 (by omega)
  have eW := hW3 (by omega)
  subst eA eZ eB eW
  rcases (by omega : (T src dst a b).card = 2 ∨ (T src dst b a).card = 2 ∨
      ((T src dst a b).card = 1 ∧ (T src dst b a).card = 1)) with h | h | ⟨h1, h2⟩
  · have e1 := hR3 (by omega)
    have e2 := hA4 (by omega)
    have e3 := hZ4 (by omega)
    have e4 := hB4 (by omega)
    have e5 := hW4 (by omega)
    subst e1 e2 e3 e4 e5
    have key := local_parallel p p' r
    linarith
  · have e1 := hP3 (by omega)
    have e2 := hA4 (by omega)
    have e3 := hZ4 (by omega)
    have e4 := hB4 (by omega)
    have e5 := hW4 (by omega)
    subst e1 e2 e3 e4 e5
    have key := local_parallel r r' p
    linarith
  · have e1 := hP3 (by omega)
    have e2 := hR3 (by omega)
    subst e1 e2
    have hA : ya = 0 ∨ za = 0 := by
      rcases (by omega : ((Out src a).filter (fun e => ¬ dst e = some b)).card = 0 ∨
        ((Inc dst a).filter (fun e => ¬ src e = b)).card = 0) with h | h
      · exact Or.inl (hA4 h)
      · exact Or.inr (hZ4 h)
    have hB : yb = 0 ∨ zb = 0 := by
      rcases (by omega : ((Out src b).filter (fun e => ¬ dst e = some a)).card = 0 ∨
        ((Inc dst b).filter (fun e => ¬ src e = a)).card = 0) with h | h
      · exact Or.inl (hB4 h)
      · exact Or.inr (hW4 h)
    have key := local_cluster p r ya za yb zb hp hr hya hza hyb hzb hA hB
    linarith

end Assembly

end PoissonReserve.Paper1.Gamma2
