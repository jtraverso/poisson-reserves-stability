module

public import PoissonReserve.Paper1.ComposedTails
public import PoissonReserve.OptimizationRescueOptimality
public import PoissonReserve.RedirectionOptimizedGlobal

/-!
# The two marked laws as instances of the reserve interface

`RescueReserve g` and `RedirectionReserve g` are the statements of Paper 1 at constant `g`.
This file proves them for `g = 1/91` (R020). `paper1Target = 18351/200000` is only a
definition: the reserve at that constant is NOT proved here (steps P2–P6 are open in Lean).
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R020

/-- The constant announced in Paper 1. No theorem below asserts it for the marked laws. -/
def paper1Target : ℝ := 18351 / 200000

/-- Reserve `g/s` for the rescue law, all networks, banks and times, with `s ∈ I`. -/
def RescueReserve.{u} (g : ℝ) (I : Set ℕ) : Prop :=
  ∀ (E B R V : Type u) [Fintype E] [Fintype B] [Fintype R] [Fintype V]
    [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V) (d : ℕ),
    Fintype.card V = d + 1 → 5 ≤ d → d % 2 = 1 → 1 ≤ Fintype.card B → Fintype.card B ∈ I →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      FactorialReserve (markedPathWeight net emb d t) (markedPathOutput net emb)
        (g / Fintype.card B) (2 * Fintype.card B)

/-- Reserve `g/s` for the redirection law. -/
def RedirectionReserve.{u} (g : ℝ) (I : Set ℕ) : Prop :=
  ∀ (E B R V : Type u) [Fintype E] [Fintype B] [Fintype R] [Fintype V]
    [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V) (d : ℕ),
    Fintype.card V = d + 1 → 5 ≤ d → d % 2 = 1 → 1 ≤ Fintype.card B → Fintype.card B ∈ I →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      FactorialReserve (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb)
        (g / Fintype.card B) (2 * Fintype.card B)

theorem rescueReserve_one_ninety_first.{u} : RescueReserve.{u} (1 / 91) Set.univ := by
  intro E B R V _ _ _ _ _ _ _ _ _ net emb d hV hd hodd hs _ t ht ht1
  refine ⟨markedPathWeight_probability net emb d t (by exact_mod_cast hd) ht ht1, ?_, ?_⟩
  · intro w hw j hj
    have h := markedPath_all_degrees_91 net emb d hV hd hodd hs t ht ht1 w hw j hj
    have hI : lawIntensity (markedPathWeight net emb d t) (markedPathOutput net emb) w =
        rescuePathMarginal d t * ∑ e, w e := by
      simp only [lawIntensity, markedPath_marginal_nat net emb d hV hd t, Finset.mul_sum]
    rw [hI, div_div]
    exact h
  · intro w j hj
    exact markedPath_coefficient_above_rank net emb d t w j (by omega)

theorem redirectionReserve_one_ninety_first.{u} : RedirectionReserve.{u} (1 / 91) Set.univ := by
  intro E B R V _ _ _ _ _ _ _ _ _ net emb d hV hd hodd hs _ h h0 h1
  refine ⟨markedRedirectionWeight_probability net emb h h0 h1, ?_, ?_⟩
  · intro w hw j hj
    have hp := markedRedirection_one_ninety_first_constructed_bank net emb d hV hd hodd hs h h0 h1
      w hw j hj
    have hcast : (Fintype.card V : ℝ) - 1 = d := by rw [hV]; push_cast; ring
    have hI : lawIntensity (markedRedirectionWeight net emb h)
        (markedRedirectionPathOutput net emb) w = R016.redirectionMarginal d h * ∑ e, w e := by
      simp only [lawIntensity, markedRedirection_marginal_exact net emb h, hcast, Finset.mul_sum]
    rw [hI, div_div]
    exact hp
  · intro w j hj
    exact markedRedirection_coefficient_above_rank net emb d j hV (by omega) h w

/-- Transfer of a reserve to a smaller constant; `g ≤ 1/2` keeps all factors nonnegative. -/
theorem RescueReserve.mono.{u} {g g' : ℝ} {I : Set ℕ} (h : RescueReserve.{u} g I) (hg : 0 ≤ g)
    (hg2 : g ≤ 1 / 2) (hle : g' ≤ g) : RescueReserve.{u} g' I := by
  intro E B R V _ _ _ _ _ _ _ _ _ net emb d hV hd hodd hs hI t ht ht1
  have hs0 : (0 : ℝ) < Fintype.card B := by exact_mod_cast hs
  refine (h E B R V net emb d hV hd hodd hs hI t ht ht1).mono
    (div_le_div_of_nonneg_right hle hs0.le) (by positivity) ?_
  push_cast
  rw [mul_assoc, mul_div_cancel₀ _ hs0.ne']
  linarith

theorem RedirectionReserve.mono.{u} {g g' : ℝ} {I : Set ℕ} (h : RedirectionReserve.{u} g I)
    (hg : 0 ≤ g) (hg2 : g ≤ 1 / 2) (hle : g' ≤ g) : RedirectionReserve.{u} g' I := by
  intro E B R V _ _ _ _ _ _ _ _ _ net emb d hV hd hodd hs hI t ht ht1
  have hs0 : (0 : ℝ) < Fintype.card B := by exact_mod_cast hs
  refine (h E B R V net emb d hV hd hodd hs hI t ht ht1).mono
    (div_le_div_of_nonneg_right hle hs0.le) (by positivity) ?_
  push_cast
  rw [mul_assoc, mul_div_cancel₀ _ hs0.ne']
  linarith

/-- P7 as a reduction: the atlas range (P3–P5) and the finite bridge (P6) at their own
constants imply the announced reserve for the rescue law. Both hypotheses are open in Lean. -/
theorem rescue_target_of_ranges.{u}
    (hatlas : RescueReserve.{u} paper1Target {s | 48 ≤ s})
    (hbridge : RescueReserve.{u} (1147 / 12500) {s | s < 48}) :
    RescueReserve.{u} paper1Target Set.univ := by
  have hb := hbridge.mono (g' := paper1Target) (by norm_num) (by norm_num)
    (by unfold paper1Target; norm_num)
  intro E B R V _ _ _ _ _ _ _ _ _ net emb d hV hd hodd hs _ t ht ht1
  rcases Nat.lt_or_ge (Fintype.card B) 48 with hlt | hge
  · exact hb E B R V net emb d hV hd hodd hs hlt t ht ht1
  · exact hatlas E B R V net emb d hV hd hodd hs hge t ht ht1

theorem redirection_target_of_ranges.{u}
    (hatlas : RedirectionReserve.{u} paper1Target {s | 48 ≤ s})
    (hbridge : RedirectionReserve.{u} (1147 / 12500) {s | s < 48}) :
    RedirectionReserve.{u} paper1Target Set.univ := by
  have hb := hbridge.mono (g' := paper1Target) (by norm_num) (by norm_num)
    (by unfold paper1Target; norm_num)
  intro E B R V _ _ _ _ _ _ _ _ _ net emb d hV hd hodd hs _ t ht ht1
  rcases Nat.lt_or_ge (Fintype.card B) 48 with hlt | hge
  · exact hb E B R V net emb d hV hd hodd hs hlt t ht ht1
  · exact hatlas E B R V net emb d hV hd hodd hs hge t ht ht1

end PoissonReserve.Paper1
