module

public import PoissonReserve.Paper1.TwoSevenLocal
public import PoissonReserve.PhysicalCompression

/-!
# Enumerating the small subsets of a compatible support

Sums over `powersetCard` of explicit sets of size at most four, and the reduction of a
homogeneous moment to the support of the activity.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

section Enum

variable {α : Type*} [DecidableEq α]
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem sum_pc_insert {x : α} {s : Finset α} (hx : x ∉ s) (n : ℕ) (F : Finset α → ℝ) :
    (∑ S ∈ (insert x s).powersetCard (n + 1), F S) =
      (∑ S ∈ s.powersetCard (n + 1), F S) + ∑ S ∈ s.powersetCard n, F (insert x S) := by
  rw [Finset.powersetCard_succ_insert hx, Finset.sum_union, Finset.sum_image]
  · intro S hS U hU hSU
    have hxS : x ∉ S := fun h => hx ((Finset.mem_powersetCard.1 hS).1 h)
    have hxU : x ∉ U := fun h => hx ((Finset.mem_powersetCard.1 hU).1 h)
    have h1 := Finset.erase_insert hxS
    have h2 := Finset.erase_insert hxU
    rw [← h1, ← h2, hSU]
  · rw [Finset.disjoint_left]
    intro S hS hS'
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.1 hS'
    exact hx ((Finset.mem_powersetCard.1 hS).1 (Finset.mem_insert_self x U))

theorem sum_pc_zero (s : Finset α) (F : Finset α → ℝ) :
    (∑ S ∈ s.powersetCard 0, F S) = F ∅ := by
  simp

theorem sum_pc_succ_empty (n : ℕ) (F : Finset α → ℝ) :
    (∑ S ∈ (∅ : Finset α).powersetCard (n + 1), F S) = 0 := by
  rw [Finset.powersetCard_eq_empty.2 (by simp)]
  simp

theorem sum_pc_one_single (a : α) (F : Finset α → ℝ) :
    (∑ S ∈ ({a} : Finset α).powersetCard 1, F S) = F {a} := by
  have h : ({a} : Finset α).powersetCard 1 = {{a}} := by
    simpa using Finset.powersetCard_self ({a} : Finset α)
  rw [h, Finset.sum_singleton]

theorem sum_pc_two_single (a : α) (F : Finset α → ℝ) :
    (∑ S ∈ ({a} : Finset α).powersetCard 2, F S) = 0 := by
  rw [Finset.powersetCard_eq_empty.2 (by simp)]
  simp

theorem sum_pc_two_two {a b : α} (hab : a ≠ b) (F : Finset α → ℝ) :
    (∑ S ∈ ({a, b} : Finset α).powersetCard 2, F S) = F {a, b} := by
  have h := sum_pc_insert (s := {b}) (x := a) (by simpa using hab) 1 F
  rw [h, sum_pc_two_single, sum_pc_one_single]
  simp

theorem sum_pc_one_two {a b : α} (hab : a ≠ b) (F : Finset α → ℝ) :
    (∑ S ∈ ({a, b} : Finset α).powersetCard 1, F S) = F {a} + F {b} := by
  have h := sum_pc_insert (s := {b}) (x := a) (by simpa using hab) 0 F
  rw [h, sum_pc_one_single, sum_pc_zero]
  simp [add_comm]

theorem sum_pc_three_two {a b : α} (hab : a ≠ b) (F : Finset α → ℝ) :
    (∑ S ∈ ({a, b} : Finset α).powersetCard 3, F S) = 0 := by
  rw [Finset.powersetCard_eq_empty.2]
  · simp
  · exact (Finset.card_le_two).trans_lt (by norm_num)

theorem sum_pc_two_three {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (F : Finset α → ℝ) :
    (∑ S ∈ ({a, b, c} : Finset α).powersetCard 2, F S) = F {a, b} + F {a, c} + F {b, c} := by
  have h := sum_pc_insert (s := {b, c}) (x := a) (by simp [hab, hac]) 1 F
  rw [h, sum_pc_two_two hbc, sum_pc_one_two hbc]
  simp only [Finset.insert_eq]
  ring

theorem sum_pc_three_three {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (F : Finset α → ℝ) :
    (∑ S ∈ ({a, b, c} : Finset α).powersetCard 3, F S) = F {a, b, c} := by
  have h := sum_pc_insert (s := {b, c}) (x := a) (by simp [hab, hac]) 2 F
  rw [h, sum_pc_three_two hbc, sum_pc_two_two hbc, zero_add]

theorem sum_pc_two_four {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (F : Finset α → ℝ) :
    (∑ S ∈ ({a, b, c, d} : Finset α).powersetCard 2, F S) =
      F {a, b} + F {a, c} + F {a, d} + F {b, c} + F {b, d} + F {c, d} := by
  have h := sum_pc_insert (s := {b, c, d}) (x := a) (by simp [hab, hac, had]) 1 F
  rw [h, sum_pc_two_three hbc hbd hcd]
  have h1 := sum_pc_insert (s := {c, d}) (x := b) (by simp [hbc, hbd]) 0 (fun S => F (insert a S))
  rw [h1, sum_pc_one_two hcd, sum_pc_zero]
  simp only [Finset.insert_eq, Finset.union_empty]
  ring

theorem sum_pc_three_four {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (F : Finset α → ℝ) :
    (∑ S ∈ ({a, b, c, d} : Finset α).powersetCard 3, F S) =
      F {a, b, c} + F {a, b, d} + F {a, c, d} + F {b, c, d} := by
  have h := sum_pc_insert (s := {b, c, d}) (x := a) (by simp [hab, hac, had]) 2 F
  rw [h, sum_pc_three_three hbc hbd hcd, sum_pc_two_three hbc hbd hcd]
  ring

theorem sum_pc_four_four {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (F : Finset α → ℝ) :
    (∑ S ∈ ({a, b, c, d} : Finset α).powersetCard 4, F S) = F {a, b, c, d} := by
  have h := sum_pc_insert (s := {b, c, d}) (x := a) (by simp [hab, hac, had]) 3 F
  rw [h, sum_pc_three_three hbc hbd hcd]
  rw [Finset.powersetCard_eq_empty.2]
  · simp
  · exact (Finset.card_le_three).trans_lt (by norm_num)

end Enum

end PoissonReserve.Paper1
