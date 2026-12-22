module

public import PoissonReserve.Paper1.BridgeRayCheck
public import PoissonReserve.Paper1.BridgeRound
public import PoissonReserve.Paper1.LocalCatalogue
public import PoissonReserve.Paper1.BridgeChain

/-!
# P6: soundness of the bridge ray checker

* `up_rhoN`: `rhoN s a p q` bounds `ρ = (1 - q/p) / r_a` from above, and `1 - q/p = ρ r_a`.
* `kMin_spec`: the selected capacity is `(0,0)` or the value of an admissible line of the list.
* `kLoop_sound`: an accepted loop gives, at every depth `n` it reads, an admissible capacity and,
  where `pw[n] ≠ 0`, the bound `val_{n+2} · pw[n] ≤ S` on the rounded chain.
* `colsOk_sound`, `rowsOk_sound`: every count domain has an accepted line list.
-/

@[expose] public section


noncomputable section
namespace PoissonReserve.Paper1.RayCert
open Round PoissonReserve.Paper1

/-- `γ = g/s` with `g = GN/GD`. -/
def gam (s : ℕ) : ℝ := (GN : ℝ) / (GD * s)

theorem up_div (S n m : ℕ) (hS : 0 < S) (hm : 0 < m) :
    Up S ((n : ℝ) / m) ((n * S + m - 1) / m) := by
  unfold Up
  have key : n * S ≤ m * ((n * S + m - 1) / m) := by
    have h := Nat.div_add_mod (n * S + m - 1) m
    have hmod := Nat.mod_lt (n * S + m - 1) hm
    have : n * S + m - 1 < m * ((n * S + m - 1) / m) + m := by omega
    omega
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_div_iff₀ hmr hSr]
  have : ((n * S : ℕ) : ℝ) ≤ ((m * ((n * S + m - 1) / m) : ℕ) : ℝ) := by exact_mod_cast key
  push_cast at this
  linarith

theorem profRatio_gam (s a : ℕ) (hs : 0 < s) (h : GN * (a + 1) < GD * s) :
    profRatio (gam s) a = ((GD * s - GN * (a + 1) : ℕ) : ℝ) / ((GD * s - GN * a : ℕ) : ℝ) := by
  have h1 : GN * a ≤ GD * s := by unfold GN GD at *; omega
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hd : (0 : ℝ) < ((GD * s - GN * a : ℕ) : ℝ) := by
    have : GN * a < GD * s := by unfold GN GD at *; omega
    exact_mod_cast Nat.sub_pos_of_lt this
  rw [Nat.cast_sub h.le, Nat.cast_sub h1] at *
  unfold profRatio gam
  push_cast at hd ⊢
  unfold GN GD at hd ⊢
  push_cast at hd ⊢
  field_simp
  try ring

theorem profRatio_pos (s a : ℕ) (hs : 0 < s) (h : GN * (a + 1) < GD * s) :
    0 < profRatio (gam s) a := by
  rw [profRatio_gam s a hs h]
  have h1 : GN * a < GD * s := by unfold GN GD at *; omega
  apply div_pos <;> exact_mod_cast Nat.sub_pos_of_lt (by assumption)

/-- The real ratio read by `rhoN`. -/
def rhoR (s a p q : ℕ) : ℝ := (1 - 1 / ((p : ℝ) / q)) / profRatio (gam s) a

theorem rhoR_spec (s a p q : ℕ) (hs : 0 < s) (hq : 0 < q) (hqp : q ≤ p)
    (h : GN * (a + 1) < GD * s) :
    0 ≤ rhoR s a p q ∧ 1 - 1 / ((p : ℝ) / q) = rhoR s a p q * profRatio (gam s) a ∧
      Up SC (rhoR s a p q) (rhoN s a p q) := by
  have hr := profRatio_pos s a hs h
  have hp : 0 < p := lt_of_lt_of_le hq hqp
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hK : 0 ≤ 1 - 1 / ((p : ℝ) / q) := by
    rw [one_div_div, sub_nonneg, div_le_one hpr]; exact_mod_cast hqp
  refine ⟨div_nonneg hK hr.le, by unfold rhoR; field_simp, ?_⟩
  have h1 : GN * a < GD * s := by unfold GN GD at *; omega
  have hm : 0 < p * (GD * s - GN * (a + 1)) := Nat.mul_pos hp (Nat.sub_pos_of_lt h)
  have e : rhoR s a p q = (((p - q) * (GD * s - GN * a) : ℕ) : ℝ) /
      ((p * (GD * s - GN * (a + 1)) : ℕ) : ℝ) := by
    unfold rhoR
    rw [profRatio_gam s a hs h]
    have hd1 : (0 : ℝ) < ((GD * s - GN * (a + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt h
    have hd0 : (0 : ℝ) < ((GD * s - GN * a : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hqp]
    field_simp
  rw [e]
  exact up_div SC _ _ (by unfold SC; positivity) hm

theorem kMin_spec (s b q r a : ℕ) : ∀ (Ls : List (ℕ × PriceR ℤ)) (cur : ℕ × ℕ),
    kMin s b q r a Ls cur = cur ∨ ∃ L ∈ Ls, lineGood L s b q r a = true ∧
      kMin s b q r a Ls cur = ((lineNum L s b q r a).toNat, L.1 ^ 2)
  | [], cur => Or.inl rfl
  | L :: rest, cur => by
    unfold kMin
    split_ifs with hc
    · rcases kMin_spec s b q r a rest _ with h | ⟨L', hL', hg, he⟩
      · exact Or.inr ⟨L, List.mem_cons_self .., hc.1, h⟩
      · exact Or.inr ⟨L', List.mem_cons_of_mem _ hL', hg, he⟩
    · rcases kMin_spec s b q r a rest cur with h | ⟨L', hL', hg, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨L', List.mem_cons_of_mem _ hL', hg, he⟩

theorem kLoop_sound (kf : ℕ → ℕ × ℕ) (s r : ℕ) (rh : ℕ → ℕ)
    (hrh : ∀ n, rh n = rhoN s n (kf n).1 (kf n).2) : ∀ (pw : List ℕ) (a : ℕ),
    kLoop kf s r pw a (chain SC rh a).1 (chain SC rh a).2 = true → ∀ n, a ≤ n → n + 2 ≤ r →
      n < a + pw.length →
      0 < (kf n).2 ∧ (kf n).2 ≤ (kf n).1 ∧ GN * (n + 1) < GD * s ∧
        (pw.getD (n - a) 0 = 0 ∨ mulU SC (chain SC rh (n + 1)).2 (pw.getD (n - a) 0) ≤ SC)
  | [], a, _, n, _, _, hn => by simp at hn; omega
  | c :: pw, a, h, n, han, hnr, hn => by
    unfold kLoop at h
    rw [if_neg (show ¬ r < a + 2 by omega)] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := h
    have hc : chain SC rh (a + 1) =
        (mulU SC (chain SC rh a).1 (rhoN s a (kf a).1 (kf a).2),
          mulU SC (chain SC rh a).2 (mulU SC (chain SC rh a).1 (rhoN s a (kf a).1 (kf a).2))) := by
      simp [chain, hrh]
    rcases Nat.eq_or_lt_of_le han with rfl | hlt
    · refine ⟨h1, h2, h3, ?_⟩
      simp only [Nat.sub_self, List.getD_cons_zero]
      rcases h4 with h4 | h4
      · exact Or.inl h4
      · exact Or.inr (by rw [hc]; exact h4)
    · have e1 : (chain SC rh (a + 1)).1 = mulU SC (chain SC rh a).1 (rhoN s a (kf a).1 (kf a).2) := by
        rw [hc]
      have e2 : (chain SC rh (a + 1)).2 = mulU SC (chain SC rh a).2
          (mulU SC (chain SC rh a).1 (rhoN s a (kf a).1 (kf a).2)) := by rw [hc]
      rw [← e2, ← e1] at h5
      have := kLoop_sound kf s r rh hrh pw (a + 1) h5 n (by omega) hnr (by simp at hn; omega)
      obtain ⟨k1, k2, k3, k4⟩ := this
      refine ⟨k1, k2, k3, ?_⟩
      rw [show n - a = (n - (a + 1)) + 1 by omega, List.getD_cons_succ]
      exact k4

theorem colsOk_sound (lines : List (ℕ × PriceR ℤ)) (pw : List ℕ) (s b : ℕ) :
    ∀ (rows : List (List ℕ)) (q0 : ℕ), colsOk lines pw s b q0 rows = true →
      ∀ q, q0 ≤ q → q ≤ s → ∃ idx, domOk lines pw s b q idx = true
  | [], q0, h, q, hq, hs => by
    simp only [colsOk, decide_eq_true_eq] at h; omega
  | r :: rest, q0, h, q, hq, hs => by
    simp only [colsOk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hq with rfl | hlt
    · exact ⟨r, h.1⟩
    · exact colsOk_sound lines pw s b rest (q0 + 1) h.2 q hlt hs

theorem rowsOk_sound (lines : List (ℕ × PriceR ℤ)) (pw : List ℕ) (s : ℕ) :
    ∀ (rows : List (List (List ℕ))) (b0 : ℕ), rowsOk lines pw s b0 rows = true →
      ∀ b q, b0 ≤ b → 4 * b ≤ 3 * s → q ≤ s → ∃ idx, domOk lines pw s b q idx = true
  | [], b0, h, b, q, hb, hb3, hq => by
    simp only [rowsOk, decide_eq_true_eq] at h; omega
  | row :: rest, b0, h, b, q, hb, hb3, hq => by
    simp only [rowsOk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hb with rfl | hlt
    · exact colsOk_sound lines pw s b0 row 0 h.1 q (Nat.zero_le _) hq
    · exact rowsOk_sound lines pw s rest (b0 + 1) h.2 b q hlt hb3 hq

end PoissonReserve.Paper1.RayCert
