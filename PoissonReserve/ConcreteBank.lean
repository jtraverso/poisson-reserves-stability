module

public import PoissonReserve.FinitePosterior
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A concrete uniform perfect-matching bank

A bank state is a fixed-point-free involution on the vertex set.  The law
is uniform on this finite state space.  Relabeling is an actual bijection
of states, so its exchangeability is proved from a finite sum.
-/

@[expose] public section


noncomputable section

open scoped BigOperators

namespace PoissonReserve.R019

variable {V : Type*}

def BankState (V : Type*) :=
  {f : V → V // Function.Involutive f ∧ ∀ v, f v ≠ v}

instance bankStateFinite [Fintype V] : Finite (BankState V) :=
  Subtype.finite (p := fun (f : V → V) => Function.Involutive f ∧ ∀ v, f v ≠ v)

instance bankStateFintype [Fintype V] : Fintype (BankState V) := Fintype.ofFinite _

def bankPartner (σ : BankState V) : V → V := σ.val

theorem bankPartner_involutive (σ : BankState V) :
    Function.Involutive (bankPartner σ) := σ.property.1

theorem bankPartner_ne (σ : BankState V) (v : V) : bankPartner σ v ≠ v :=
  σ.property.2 v

theorem bankPartner_injective (σ : BankState V) :
    Function.Injective (bankPartner σ) := (bankPartner_involutive σ).injective

def bankRelabel (g : V ≃ V) : BankState V ≃ BankState V where
  toFun σ := ⟨fun v => g (σ.val (g.symm v)), by
    constructor
    · intro v
      simp only [Equiv.symm_apply_apply]
      rw [σ.property.1 (g.symm v), Equiv.apply_symm_apply]
    · intro v hv
      have h := congrArg g.symm hv
      simp only [Equiv.symm_apply_apply] at h
      exact σ.property.2 (g.symm v) h⟩
  invFun σ := ⟨fun v => g.symm (σ.val (g v)), by
    constructor
    · intro v
      simp only [Equiv.apply_symm_apply]
      rw [σ.property.1 (g v), Equiv.symm_apply_apply]
    · intro v hv
      have h := congrArg g hv
      simp only [Equiv.apply_symm_apply] at h
      exact σ.property.2 (g v) h⟩
  left_inv σ := by
    apply Subtype.ext
    funext v
    simp
  right_inv σ := by
    apply Subtype.ext
    funext v
    simp

theorem bankPartner_relabel (g : V ≃ V) (σ : BankState V) (v : V) :
    bankPartner (bankRelabel g σ) (g v) = g (bankPartner σ v) := by
  change g (σ.val (g.symm (g v))) = g (σ.val v)
  rw [Equiv.symm_apply_apply]

variable [Fintype V]

def uniformBankWeight (_ : BankState V) : ℝ := (Fintype.card (BankState V) : ℝ)⁻¹

theorem uniformBankWeight_probability [Nonempty (BankState V)] :
    probabilityWeights (uniformBankWeight (V := V)) := by
  constructor
  · intro σ
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · have hn : (Fintype.card (BankState V) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
    simp [uniformBankWeight, hn]

def bankMass (A : BankState V → Prop) : ℝ := by
  classical
  exact ∑ σ, if A σ then uniformBankWeight σ else 0

theorem bankMass_nonneg (A : BankState V → Prop) : 0 ≤ bankMass A := by
  classical
  apply Finset.sum_nonneg
  intro σ _
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

theorem bankMass_congr {A B : BankState V → Prop} (h : ∀ σ, A σ ↔ B σ) :
    bankMass A = bankMass B := by
  classical
  unfold bankMass
  apply Finset.sum_congr rfl
  intro σ _
  simp only [h σ]

theorem bankMass_relabel (g : V ≃ V) (A : BankState V → Prop) :
    bankMass (fun σ => A (bankRelabel g σ)) = bankMass A := by
  classical
  unfold bankMass
  exact (bankRelabel g).sum_comp (fun σ => if A σ then uniformBankWeight σ else 0)

theorem bankMass_univ [Nonempty (BankState V)] :
    bankMass (fun _ : BankState V => True) = 1 := by
  classical
  simpa only [bankMass, ite_true] using (uniformBankWeight_probability (V := V)).2

theorem bankMass_partner_partition (A : BankState V → Prop) (a : V)
    (R : Finset V) (hR : ∀ σ, A σ → bankPartner σ a ∈ R) :
    (∑ b ∈ R, bankMass (fun σ => A σ ∧ bankPartner σ a = b)) = bankMass A := by
  classical
  unfold bankMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hA : A σ
  · simp [hA, hR σ hA]
  · simp [hA]

variable [DecidableEq V]

theorem bankMass_partner_swap (A : BankState V → Prop) (a b c : V)
    (hba : b ≠ a) (hca : c ≠ a)
    (hA : ∀ σ, A (bankRelabel (Equiv.swap b c) σ) ↔ A σ) :
    bankMass (fun σ => A σ ∧ bankPartner σ a = b) =
      bankMass (fun σ => A σ ∧ bankPartner σ a = c) := by
  classical
  let g := Equiv.swap b c
  have ha : g a = a := Equiv.swap_apply_of_ne_of_ne (Ne.symm hba) (Ne.symm hca)
  have hb : g b = c := Equiv.swap_apply_left b c
  rw [← bankMass_relabel g (fun σ => A σ ∧ bankPartner σ a = c)]
  apply bankMass_congr
  intro σ
  have hp : bankPartner (bankRelabel g σ) a = c ↔ bankPartner σ a = b := by
    have hr : bankPartner (bankRelabel g σ) a = g (bankPartner σ a) := by
      simpa only [ha] using bankPartner_relabel g σ a
    rw [hr, ← hb]
    exact g.injective.eq_iff
  rw [hA σ, hp]

theorem bankMass_uniform_allowed (A : BankState V → Prop) (a b : V)
    (R : Finset V) (hb : b ∈ R)
    (hR : ∀ σ, A σ → bankPartner σ a ∈ R)
    (hne : ∀ c ∈ R, c ≠ a)
    (hA : ∀ c ∈ R, ∀ σ, A (bankRelabel (Equiv.swap b c) σ) ↔ A σ) :
    (R.card : ℝ) * bankMass (fun σ => A σ ∧ bankPartner σ a = b) = bankMass A := by
  classical
  calc
    (R.card : ℝ) * bankMass (fun σ => A σ ∧ bankPartner σ a = b) =
        ∑ c ∈ R, bankMass (fun σ => A σ ∧ bankPartner σ a = b) := by simp
    _ = ∑ c ∈ R, bankMass (fun σ => A σ ∧ bankPartner σ a = c) := by
      apply Finset.sum_congr rfl
      intro c hc
      exact bankMass_partner_swap A a b c (hne b hb) (hne c hc) (hA c hc)
    _ = bankMass A := bankMass_partner_partition A a R hR

def pairedBankState (α : Type*) : BankState (α × Bool) :=
  ⟨fun v => (v.1, !v.2), by
    constructor
    · rintro ⟨a, b⟩
      cases b <;> rfl
    · rintro ⟨a, b⟩ h
      have he := congrArg Prod.snd h
      cases b <;> cases he⟩

instance pairedBankStateNonempty (α : Type*) : Nonempty (BankState (α × Bool)) :=
  ⟨pairedBankState α⟩

end PoissonReserve.R019
