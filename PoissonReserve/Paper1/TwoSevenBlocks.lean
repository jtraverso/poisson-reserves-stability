module

public import PoissonReserve.Paper1.TwoSevenEngine

/-!
# Local block sums over the six injections

Each lemma sums the local factor of one block over its six injection states.  Outgoing edges
appear as injection indicators; incoming shared edges read the omitted row.  The slots of the
edges incident to one block are pairwise distinct.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

theorem block_00 : (∑ _x : InjectionState, (1 : ℝ)) = 6 := by
  simp

theorem block_10 (c : Fin 2) (s : Fin 3) :
    (∑ x : InjectionState, injInd x c s) = 2 := by
  unfold injInd
  fin_cases c <;> fin_cases s <;> simp [Fin.sum_univ_six, injectionRow] <;> norm_num

theorem block_20 (c c' : Fin 2) (s s' : Fin 3) (hc : c ≠ c') (hs : s ≠ s') :
    (∑ x : InjectionState, injInd x c s * injInd x c' s') = 1 := by
  unfold injInd
  fin_cases c <;> fin_cases c' <;> fin_cases s <;> fin_cases s' <;>
    simp_all [Fin.sum_univ_six, injectionRow]

theorem block_01 (s : Fin 3) (A Y M : ℝ) :
    (∑ x : InjectionState, (A + omitSel x s Y M)) = 2*(A+Y) + 4*(A+M) := by
  unfold omitSel
  fin_cases s <;> simp [Fin.sum_univ_six, omittedRow] <;> ring

theorem block_02 (s₁ s₂ : Fin 3) (hs : s₁ ≠ s₂) (A₁ Y₁ M₁ A₂ Y₂ M₂ : ℝ) :
    (∑ x : InjectionState, (A₁ + omitSel x s₁ Y₁ M₁) * (A₂ + omitSel x s₂ Y₂ M₂)) =
      2*((A₁+Y₁)*(A₂+M₂)) + 2*((A₁+M₁)*(A₂+Y₂)) + 2*((A₁+M₁)*(A₂+M₂)) := by
  unfold omitSel
  fin_cases s₁ <;> fin_cases s₂ <;> simp_all [Fin.sum_univ_six, omittedRow] <;> ring

theorem block_11 (c : Fin 2) (s s' : Fin 3) (hs : s' ≠ s) (A Y M : ℝ) :
    (∑ x : InjectionState, injInd x c s * (A + omitSel x s' Y M)) = (A + Y) + (A + M) := by
  unfold injInd omitSel
  fin_cases c <;> fin_cases s <;> fin_cases s' <;>
    simp_all [Fin.sum_univ_six, injectionRow, omittedRow] <;> ring

theorem block_12 (c : Fin 2) (s s₁ s₂ : Fin 3) (h₁ : s₁ ≠ s) (h₂ : s₂ ≠ s) (h₁₂ : s₁ ≠ s₂)
    (A₁ Y₁ M₁ A₂ Y₂ M₂ : ℝ) :
    (∑ x : InjectionState, injInd x c s * ((A₁ + omitSel x s₁ Y₁ M₁) * (A₂ + omitSel x s₂ Y₂ M₂))) =
      (A₁+Y₁)*(A₂+M₂) + (A₁+M₁)*(A₂+Y₂) := by
  unfold injInd omitSel
  fin_cases c <;> fin_cases s <;> fin_cases s₁ <;> fin_cases s₂ <;>
    simp_all [Fin.sum_univ_six, injectionRow, omittedRow] <;> ring

theorem block_21 (c c' : Fin 2) (s s' s'' : Fin 3) (hc : c ≠ c') (hs : s ≠ s')
    (h₁ : s'' ≠ s) (h₂ : s'' ≠ s') (A Y M : ℝ) :
    (∑ x : InjectionState, injInd x c s * injInd x c' s' * (A + omitSel x s'' Y M)) = A + Y := by
  unfold injInd omitSel
  fin_cases c <;> fin_cases c' <;> fin_cases s <;> fin_cases s' <;> fin_cases s'' <;>
    simp_all [Fin.sum_univ_six, injectionRow, omittedRow]

end PoissonReserve.Paper1
