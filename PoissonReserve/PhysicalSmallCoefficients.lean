module

public import PoissonReserve.TwoBlockCoefficients
public import PoissonReserve.PhysicalCoefficientTransfer


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

theorem physical_two_block_degree_three (net : PhysicalIncidence E B R)
    (hs : Fintype.card B=2) (h : ℝ) (h0 : 0≤h) (h1 : h≤1)
    (w : E→ℝ) (hw : ∀e,0≤w e) :
    6*(generatingPolynomial (physicalWeight net h) (physicalOutput net) w).coeff 3 ≤
      (27/32)*(((3+h)/18)*(∑e,w e))^3 := by
  apply physical_scaled_coefficient_transfer net h 6 (27/32) ((3+h)/18) (by norm_num) 3 _ w hw
  intro S hS b hb
  exact redirection_two_block_degree_three (restrictIncidence net S hS) hs h h0 h1 b hb

theorem physical_two_block_degree_four (net : PhysicalIncidence E B R)
    (hs : Fintype.card B=2) (h : ℝ) (h0 : 0≤h) (h1 : h≤1)
    (w : E→ℝ) (hw : ∀e,0≤w e) :
    24*(generatingPolynomial (physicalWeight net h) (physicalOutput net) w).coeff 4 ≤
      (243/512)*(((3+h)/18)*(∑e,w e))^4 := by
  apply physical_scaled_coefficient_transfer net h 24 (243/512) ((3+h)/18) (by norm_num) 4 _ w hw
  intro S hS b hb
  exact redirection_two_block_degree_four (restrictIncidence net S hS) hs h h0 h1 b hb

end PoissonReserve.R019
