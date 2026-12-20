module

public import PoissonReserve.RequirementBankPolynomial
public import PoissonReserve.BankTriggerBounds


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

theorem requirementMajorant_trigger_factor (req : RescueRequirement) (q t r C : ℝ) :
    requirementMajorant req q (t*C) r =
      (if req=.trigger then C else 1)*requirementMajorant req q t r := by
  cases req with
  | impossible => simp [requirementMajorant]
  | retained => simp [requirementMajorant]
  | ordinary p => cases p <;> simp [requirementMajorant]
  | trigger => simp [requirementMajorant,mul_comm]

theorem requirementMajorant_trigger_product {E : Type*} (req : E→RescueRequirement)
    (S : Finset E) (q t r C : ℝ) :
    (∏e∈S,requirementMajorant (req e) q (t*C) r) =
      C^(S.filter (fun e => req e=.trigger)).card * ∏e∈S,requirementMajorant (req e) q t r := by
  simp_rw [requirementMajorant_trigger_factor]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [←Finset.prod_filter]
  simp

theorem requirementBankPolynomial_geometric_bound {E : Type*} (c : ℕ→ℝ)
    (req : E→RescueRequirement) (S : Finset E) (q t r C : ℝ)
    (hq : 0≤q) (ht : 0≤t) (hr : 0≤r)
    (hc : c (S.filter (fun e => req e=.trigger)).card≤C^(S.filter (fun e => req e=.trigger)).card) :
    requirementBankPolynomial c q t r req S≤∏e∈S,requirementMajorant (req e) q (t*C) r := by
  unfold requirementBankPolynomial
  rw [requirementMajorant_trigger_product]
  exact mul_le_mul_of_nonneg_right hc
    (Finset.prod_nonneg (fun e _ => requirementMajorant_nonneg (req e) q t r hq ht hr))

/-- The exact geometric trigger bound turns the bank polynomial into the
product of the actual row majorants at the coarse trigger. -/
theorem requirementBankPolynomial_coarse_bound {E : Type*} (req : E→RescueRequirement)
    (S : Finset E) (d j : ℕ) (hd : 1≤d) (hodd : d%2=1) (hphys : 2*j≤d+1)
    (hSj : S.card≤j) (q t r : ℝ) (hq : 0≤q) (ht : 0≤t) (hr : 0≤r) :
    requirementBankPolynomial (bankQ d) q t r req S ≤
      ∏e∈S,requirementMajorant (req e) q (t*rescueCoarseTrigger d j) r := by
  apply requirementBankPolynomial_geometric_bound _ req S q t r _ hq ht hr
  exact bankQ_le_coarse_trigger d j _ hd hodd hphys ((Finset.card_filter_le S _).trans hSj)

end PoissonReserve.R019
