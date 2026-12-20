module

public import PoissonReserve.Paper1.TwoBlockExactLayouts
public import PoissonReserve.Paper1.TwoBlockExactPairs
public import PoissonReserve.Paper1.TwoSevenRescueHyp

@[expose] public section

/-! Exact pair polynomials for the private and shared edge in one block. -/

noncomputable section
namespace PoissonReserve.Paper1
open R019

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]

private def averageSame (F G : RescueRequirement → Bool → ℝ) : ℝ :=
  (1/2 : ℝ) ^ 2 * (1/36 : ℝ) *
    gsum (fun β₀ β₁ => fPv F β₀ * (2 * fSo G β₀ + 4 * fSp G β₀ β₁))

private def integrandSame (m₀ m₁ : RescueRequirement → Bool → ℝ) (z : ℝ) : ℝ :=
  averageSame (Phi m₀ z) (Phi m₁ z)
    - z ^ 2 * averageSame (Psi m₀) (fun r fl => Ret r fl * Phi m₁ z r fl)
    - z ^ 2 * averageSame (fun r fl => Ret r fl * Phi m₀ z r fl) (Psi m₁)

private theorem integrandSame_eq (net : CompletePhysicalIncidence E B R) (b₀ b₁ : B)
    (hne : b₀ ≠ b₁) (hB : (Finset.univ : Finset B) = {b₀, b₁}) (x y : E) (hxy : x ≠ y)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) {x, y})
    (hsx : net.source x = b₀) (hsy : net.source y = b₀)
    (hrx : net.requester x = none) (hry : net.requester y = some b₁)
    (m : E → RescueRequirement → Bool → ℝ) (z : ℝ) :
    (∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
      (if ∀ e ∈ ({x, y} : Finset E), physicalCanonical net θ.1 e then
        lawIntegrand net m {x, y} θ z else 0)) = integrandSame (m x) (m y) z := by
  classical
  have hc := compat_col_ne net.toPhysicalIncidence _ hS x y (by simp) (by simp) hxy
    (hsx.trans hsy.symm)
  rw [pair_same_expand net m x y hxy (hsx.trans hsy.symm) hc]
  simp only [exactAv_shapeH net b₀ b₁ hne hB x y hxy hS hsx hsy hrx hry,
    integrandSame, averageSame, ite_true, ite_eq_right hxy.symm]

theorem rescue_same_pair_exact (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hV : Fintype.card V = 8) (t : ℝ)
    (b₀ b₁ : B) (hne : b₀ ≠ b₁) (hB : (Finset.univ : Finset B) = {b₀, b₁})
    (x y : E) (hxy : x ≠ y) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) {x, y})
    (hsx : net.source x = b₀) (hsy : net.source y = b₀)
    (hrx : net.requester x = none) (hry : net.requester y = some b₁) :
    markedInclusion net emb 7 t {x, y} = 1961 / 30240 + 5003 / 2047680 * t + 1 / 44793 * t ^ 2 := by
  rw [rescue_inclusion_exact net emb hV t {x, y} hS Finset.card_le_two]
  rw [Lz_congr (fun z => integrandSame_eq net b₀ b₁ hne hB x y hxy hS hsx hsy hrx hry
    (fun _ => mRes t) z)]
  norm_num [integrandSame, averageSame, Lz, gsum, Fintype.sum_bool, fPv, fSo, fSp, fA,
    bernoulliGateWeight, Phi, Psi, Ret, kap0, mRes, requirementMajorant, rs27_r]
  ring

theorem redirection_same_pair_exact (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hV : Fintype.card V = 8) (t : ℝ)
    (b₀ b₁ : B) (hne : b₀ ≠ b₁) (hB : (Finset.univ : Finset B) = {b₀, b₁})
    (x y : E) (hxy : x ≠ y) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) {x, y})
    (hsx : net.source x = b₀) (hsy : net.source y = b₀)
    (hrx : net.requester x = none) (hry : net.requester y = some b₁) :
    markedRedirectionInclusion net emb t {x, y} =
      131 / 3360 + 113 / 5040 * t + 13 / 3780 * t ^ 2 := by
  have hx := net.requesterShared x
  have hy := net.requesterShared y
  rw [hrx] at hx
  rw [hry] at hy
  rw [redirection_inclusion_exact net emb hV t {x, y} hS Finset.card_le_two]
  rw [Lz_congr (fun z => integrandSame_eq net b₀ b₁ hne hB x y hxy hS hsx hsy hrx hry _ z)]
  norm_num [integrandSame, averageSame, Lz, gsum, Fintype.sum_bool, fPv, fSo, fSp, fA,
    bernoulliGateWeight, Phi, Psi, Ret, kap0, mRed, physicalRowRate, ← hx, ← hy]
  ring

end PoissonReserve.Paper1
