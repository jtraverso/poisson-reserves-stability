module

public import PoissonReserve.Paper1.TwoBlockOptimalPinSums
public import PoissonReserve.Paper1.TwoSevenRescueHyp

@[expose] public section

/-! The exact pair of shared edges in a rank-four support. -/

noncomputable section
namespace PoissonReserve.Paper1
open R019

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]

set_option linter.unusedSectionVars false

theorem pinSet_with_selected (net : CompletePhysicalIncidence E B R) (x y z : E)
    (hy : net.source y = net.source x) (hz : net.requester z = some (net.source x))
    (hc : net.column y ≠ net.column x) (hxy : net.row x ≠ net.row y)
    (hxz : net.row x ≠ net.row z) (hyz : net.row y ≠ net.row z) :
    pinSet net x = {edgeOnRow net (net.source x) x (net.column y), y,
      edgeOnRow net (net.source x) z (net.column y)} := by
  rw [pinSet_eq_rows net x y z (Or.inl hy) (Or.inr hz) hxy hxz hyz _ hc]
  have h := edgeOnRow_spec net (net.source x) y (net.column y) (Or.inl hy)
  rw [net.edge_ext _ _ (h.1.trans hy.symm) h.2.1 h.2.2]

theorem pinSet_other_rows (net : CompletePhysicalIncidence E B R) (x y z : E)
    (hy : net.source y = net.source x) (hz : net.requester z = some (net.source x))
    (hc : net.column y ≠ net.column x) (hxy : net.row x ≠ net.row y)
    (hxz : net.row x ≠ net.row z) (hyz : net.row y ≠ net.row z) :
    ∀ g ∈ pinSet net x, g ∉ ({y} : Finset E) → net.row g = net.row x ∨ net.row g = net.row z := by
  intro g hg hgy
  rw [pinSet_with_selected net x y z hy hz hc hxy hxz hyz] at hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg hgy
  rcases hg with rfl | rfl | rfl
  · exact Or.inl (edgeOnRow_spec net _ x _ (Or.inl rfl)).2.2
  · exact (hgy rfl).elim
  · exact Or.inr (edgeOnRow_spec net _ z _ (Or.inr hz)).2.2

private def sharedPairIntegrand (m₀ m₁ : RescueRequirement → Bool → ℝ) (z : ℝ) : ℝ :=
  (1/2 : ℝ) ^ 2 * (1/36 : ℝ) * gsum (fun b c =>
    (fSo (Phi m₁ z) c + fSp (Phi m₁ z) c b) * (fSo (Phi m₀ z) b + fSp (Phi m₀ z) b c))
  - z ^ 2 * ((1/2 : ℝ) ^ 3 * (1/36 : ℝ) * gsum (fun b c =>
    fPv Ret b * fSo (Phi m₁ z) c * (fSo (Psi m₀) b + fSp (Psi m₀) b c)))
  - z ^ 2 * ((1/2 : ℝ) ^ 3 * (1/36 : ℝ) * gsum (fun c b =>
    fPv Ret c * fSo (Phi m₀ z) b * (fSo (Psi m₁) c + fSp (Psi m₁) c b)))
  + z ^ 4 * ((1/2 : ℝ) ^ 4 * (1/36 : ℝ) * gsum (fun b c =>
    fPv Ret b * fPv Ret c * fSo (Psi m₁) c * fSo (Psi m₀) b))

private theorem sharedPairIntegrand_eq (net : CompletePhysicalIncidence E B R) (b₀ b₁ : B)
    (hne : b₀ ≠ b₁) (hB : (Finset.univ : Finset B) = {b₀, b₁})
    (u e v f : E) (hue : u ≠ e) (huv : u ≠ v) (huf : u ≠ f)
    (hev : e ≠ v) (hef : e ≠ f) (hvf : v ≠ f)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) {u, e, v, f})
    (hsu : net.source u = b₀) (hse : net.source e = b₀)
    (hsv : net.source v = b₁) (hsf : net.source f = b₁)
    (hru : net.requester u = none) (hre : net.requester e = some b₁)
    (hrv : net.requester v = none) (hrf : net.requester f = some b₀)
    (m : E → RescueRequirement → Bool → ℝ) (hm : ∀ e fl, m e .impossible fl = 0) (z : ℝ) :
    (∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
      (if ∀ a ∈ ({e, f} : Finset E), physicalCanonical net θ.1 a then
        lawIntegrand net m {e, f} θ z else 0)) = sharedPairIntegrand (m e) (m f) z := by
  classical
  have hom₀ : net.source u = net.source e := hsu.trans hse.symm
  have hom₁ : net.source v = net.source f := hsv.trans hsf.symm
  have hc₀ := compat_col_ne net.toPhysicalIncidence _ hS u e (by simp) (by simp) hue hom₀
  have hc₁ := compat_col_ne net.toPhysicalIncidence _ hS v f (by simp) (by simp) hvf hom₁
  have rows (a b : E) (ha : a ∈ ({u, e, v, f} : Finset E))
      (hb : b ∈ ({u, e, v, f} : Finset E)) (hab : a ≠ b) : net.row a ≠ net.row b :=
    fun h => hab (congrArg Subtype.val (compatible_row_injective _ _ hS
      (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h))
  have r₁ := rows e u (by simp) (by simp) hue.symm
  have r₂ := rows e f (by simp) (by simp) hef
  have r₃ := rows u f (by simp) (by simp) huf
  have r₄ := rows f v (by simp) (by simp) hvf.symm
  have r₅ := rows v e (by simp) (by simp) hev.symm
  have hleft : ({u} : Finset E) ⊆ pinSet net e := by
    simpa only [Finset.singleton_subset_iff, mem_pin_iff] using And.intro hom₀ hc₀
  have hright : ({v} : Finset E) ⊆ pinSet net f := by
    simpa only [Finset.singleton_subset_iff, mem_pin_iff] using And.intro hom₁ hc₁
  have htrim₀ := pinSet_other_rows net e u f hom₀ (by simpa [hse] using hrf) hc₀ r₁ r₂ r₃
  have htrim₁ := pinSet_other_rows net f v e hom₁ (by simpa [hsf] using hre) hc₁ r₄ r₂.symm r₅
  rw [pair_diff_trim net m hm e f hef (by rwa [hse, hsf]) z {u} {v} hleft hright htrim₀
    (fun g hg hn => (htrim₁ g hg hn).symm), Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_singleton, Finset.sum_singleton]
  have hG : compatibleSet (physicalCompatible net.toPhysicalIncidence) {e, f} :=
    compatibleSet_subset hS (by simp [Finset.insert_subset_iff])
  have hE : compatibleSet (physicalCompatible net.toPhysicalIncidence) {u, e, f} :=
    compatibleSet_subset hS (by simp [Finset.insert_subset_iff])
  have hE' : compatibleSet (physicalCompatible net.toPhysicalIncidence) {v, f, e} :=
    compatibleSet_subset hS (by simp [Finset.insert_subset_iff])
  have eqE : ({e, f, u} : Finset E) = {u, e, f} := by ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have eqE' : ({e, f, v} : Finset E) = {v, f, e} := by ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have eqC : ({e, f, u, v} : Finset E) = {u, e, v, f} := by ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hB' : (Finset.univ : Finset B) = {b₁, b₀} := hB.trans (Finset.pair_comm b₀ b₁)
  rw [exactAv_shapeG net b₀ b₁ hne hB e f hef hG hse hsf hre hrf, eqE, eqE', eqC,
    exactAv_shapeE net b₀ b₁ hne hB u e f hue huf hef hE hsu hse hsf hru hre hrf,
    exactAv_shapeE net b₁ b₀ hne.symm hB' v f e hvf hev.symm hef.symm hE' hsv hsf hse hrv hrf hre,
    exactAv_shapeC net b₀ b₁ hne hB u e v f hue huv huf hev hef hvf hS hsu hse hsv hsf hru hre hrv hrf]
  simp only [sharedPairIntegrand, ite_true, ite_eq_right hef.symm, ite_eq_right hue,
    ite_eq_right huf, ite_eq_right hev.symm, ite_eq_right hvf]

theorem shared_pair_integrands (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hV : Fintype.card V = 8) (t : ℝ)
    (b₀ b₁ : B) (hne : b₀ ≠ b₁) (hB : (Finset.univ : Finset B) = {b₀, b₁})
    (u e v f : E) (hue : u ≠ e) (huv : u ≠ v) (huf : u ≠ f)
    (hev : e ≠ v) (hef : e ≠ f) (hvf : v ≠ f)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) {u, e, v, f})
    (hsu : net.source u = b₀) (hse : net.source e = b₀)
    (hsv : net.source v = b₁) (hsf : net.source f = b₁)
    (hru : net.requester u = none) (hre : net.requester e = some b₁)
    (hrv : net.requester v = none) (hrf : net.requester f = some b₀) :
    markedInclusion net emb 7 t {e, f} = 17351 / 322560 + 1 / 840 * t + 1 / 80640 * t ^ 2 ∧
    markedRedirectionInclusion net emb t {e, f} = 521 / 20160 + 41 / 1792 * t + 109 / 21504 * t ^ 2 := by
  have hc : compatibleSet (physicalCompatible net.toPhysicalIncidence) {e, f} :=
    compatibleSet_subset hS (by simp [Finset.insert_subset_iff])
  have hI := sharedPairIntegrand_eq net b₀ b₁ hne hB u e v f hue huv huf hev hef hvf hS
    hsu hse hsv hsf hru hre hrv hrf
  constructor
  · rw [rescue_inclusion_exact net emb hV t {e, f} hc Finset.card_le_two,
      Lz_congr (fun z => hI (fun _ => mRes t) (by simp [mRes, requirementMajorant]) z)]
    norm_num [sharedPairIntegrand, Lz, gsum, Fintype.sum_bool, fPv, fSo, fSp, fA,
      bernoulliGateWeight, Phi, Psi, Ret, kap0, mRes, requirementMajorant, rs27_r]
    ring
  · have re := net.requesterShared e
    have rf := net.requesterShared f
    rw [hre] at re
    rw [hrf] at rf
    rw [redirection_inclusion_exact net emb hV t {e, f} hc Finset.card_le_two,
      Lz_congr (fun z => hI _ (by simp [mRed]) z)]
    norm_num [sharedPairIntegrand, Lz, gsum, Fintype.sum_bool, fPv, fSo, fSp, fA,
      bernoulliGateWeight, Phi, Psi, Ret, kap0, mRed, physicalRowRate, ← re, ← rf]
    ring

end PoissonReserve.Paper1
