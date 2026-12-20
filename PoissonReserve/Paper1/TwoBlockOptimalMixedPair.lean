module

public import PoissonReserve.Paper1.TwoBlockOptimalPrivatePair

@[expose] public section

/-! Exact inclusion of a private edge and the shared edge of the other block. -/

noncomputable section
namespace PoissonReserve.Paper1
open R019

set_option maxHeartbeats 2000000

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]

private def mixedPairIntegrand (m₀ m₁ : EdgeFactor) (z : ℝ) : ℝ :=
  (1/2 : ℝ)^2 * (1/36 : ℝ) * gsum (fun b c =>
    fPv (Phi m₀ z) b * (fSo (Phi m₁ z) c + fSp (Phi m₁ z) c b) * 2)
  - z^2 * ((1/2 : ℝ)^3 * (1/36 : ℝ) * gsum (fun b c =>
    fPv (Psi m₀) b * fSo (Phi m₁ z) c * (fSo Ret b + fSp Ret b c)))
  - z^2 * ((1/2 : ℝ)^3 * (1/36 : ℝ) * gsum (fun c b =>
    fPv Ret c * fPv (Phi m₀ z) b * (fSo (Psi m₁) c + fSp (Psi m₁) c b)) +
      (1/2 : ℝ)^3 * (1/36 : ℝ) * gsum (fun b c =>
        fPv (Phi m₀ z) b * (fSo (Psi m₁) c * fSp Ret c b + fSp (Psi m₁) c b * fSo Ret c)))
  + z^4 * ((1/2 : ℝ)^4 * (1/36 : ℝ) * gsum (fun b c =>
    fPv (Psi m₀) b * fPv Ret c * fSo (Psi m₁) c * fSo Ret b))

private theorem mixedPairIntegrand_eq (net : CompletePhysicalIncidence E B R) (b₀ b₁ : B)
    (hne : b₀ ≠ b₁) (hB : (Finset.univ : Finset B) = {b₀, b₁})
    (u e v f : E) (hue : u ≠ e) (huv : u ≠ v) (huf : u ≠ f)
    (hev : e ≠ v) (hef : e ≠ f) (hvf : v ≠ f)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) {u, e, v, f})
    (hsu : net.source u = b₀) (hse : net.source e = b₀)
    (hsv : net.source v = b₁) (hsf : net.source f = b₁)
    (hru : net.requester u = none) (hre : net.requester e = some b₁)
    (hrv : net.requester v = none) (hrf : net.requester f = some b₀)
    (m : E → EdgeFactor) (hm : ∀ e fl, m e .impossible fl = 0) (z : ℝ) :
    (∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
      (if ∀ a ∈ ({u, f} : Finset E), physicalCanonical net θ.1 a then
        lawIntegrand net m {u, f} θ z else 0)) = mixedPairIntegrand (m u) (m f) z := by
  classical
  let b := edgeOnRow net b₁ e (net.column v)
  obtain ⟨hsb, hcb, hrowb⟩ : net.source b = b₁ ∧ net.column b = net.column v ∧ net.row b = net.row e :=
    edgeOnRow_spec net b₁ e _ (Or.inr hre)
  have hrb := (net.otherRequester b e hrowb (by simpa only [hsb, hse] using hne.symm)).trans
    (congrArg some hse)
  have hom₀ := hse.trans hsu.symm
  have hom₁ := hsv.trans hsf.symm
  have hc₀ := compat_col_ne net.toPhysicalIncidence _ hS e u (by simp) (by simp) hue.symm hom₀
  have hc₁ := compat_col_ne net.toPhysicalIncidence _ hS v f (by simp) (by simp) hvf hom₁
  have rows (i j : E) (hi : i ∈ ({u, e, v, f} : Finset E))
      (hj : j ∈ ({u, e, v, f} : Finset E)) (hij : i ≠ j) : net.row i ≠ net.row j :=
    fun h => hij (congrArg Subtype.val (compatible_row_injective _ _ hS
      (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h))
  have rue := rows u e (by simp) (by simp) hue
  have ruf := rows u f (by simp) (by simp) huf
  have rev := rows e v (by simp) (by simp) hev
  have ref' := rows e f (by simp) (by simp) hef
  have rvf := rows v f (by simp) (by simp) hvf
  have hvb : v ≠ b := fun h => rev ((congrArg net.row h).trans hrowb).symm
  have hub : u ≠ b := fun h => rue ((congrArg net.row h).trans hrowb)
  have hfb : f ≠ b := fun h => ref' ((congrArg net.row h).trans hrowb).symm
  have heb : e ≠ b := by intro h; exact hne (hse.symm.trans ((congrArg net.source h).trans hsb))
  have hpin : pinSet net f = {edgeOnRow net b₁ f (net.column v), v, b} := by
    simpa [hsf, b] using pinSet_with_selected net f v e hom₁ (by simpa [hsf] using hre)
      hc₁ rvf.symm ref'.symm rev.symm
  have hx : ({e} : Finset E) ⊆ pinSet net u := by
    simpa only [Finset.singleton_subset_iff, mem_pin_iff] using And.intro hom₀ hc₀
  have hy : ({v, b} : Finset E) ⊆ pinSet net f := by rw [hpin]; simp [Finset.insert_subset_iff]
  have hx' := pinSet_other_rows net u e f hom₀ (by simpa [hsu] using hrf) hc₀ rue ruf ref'
  have hy' (g : E) (hg : g ∈ pinSet net f) (hn : g ∉ ({v, b} : Finset E)) :
      net.row g = net.row u ∨ net.row g = net.row f := by
    rw [hpin] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg hn
    rcases hg with rfl | h | h
    · exact Or.inr (edgeOnRow_spec net _ f _ (Or.inl hsf)).2.2
    · exact (hn (Or.inl h)).elim
    · exact (hn (Or.inr h)).elim
  rw [pair_diff_trim net m hm u f huf (by rwa [hsu, hsf]) z {e} {v, b} hx hy hx' hy',
    Finset.sum_singleton, Finset.sum_pair hvb, Finset.sum_singleton, Finset.sum_pair hvb]
  have hmiss : exactAv net {u, f, e, b}
      (fun x => if x = u then Psi (m u) else if x = f then Psi (m f) else Ret) = 0 :=
    exactAv_retained_row_zero net _ _ e b (by simp) (by simp) heb hrowb.symm
      (by simp [hue.symm, hef]) (by simp [hub.symm, hfb.symm, Ret])
  have hD : compatibleSet (physicalCompatible net.toPhysicalIncidence) {u, f} :=
    compatibleSet_subset hS (by simp [Finset.insert_subset_iff])
  have hE : compatibleSet (physicalCompatible net.toPhysicalIncidence) {u, e, f} :=
    compatibleSet_subset hS (by simp [Finset.insert_subset_iff])
  have hBcompat : compatibleSet (physicalCompatible net.toPhysicalIncidence) {v, f, u} :=
    compatibleSet_subset hS (by simp [Finset.insert_subset_iff])
  have hF : compatibleSet (physicalCompatible net.toPhysicalIncidence) {u, f, b} := by
    simp only [compatibleSet, physicalCompatible, Finset.mem_insert, Finset.mem_singleton]
    grind
  have hB' : (Finset.univ : Finset B) = {b₁, b₀} := hB.trans (Finset.pair_comm b₀ b₁)
  have eq₁ : ({u, f, e} : Finset E) = {u, e, f} := by rw [Finset.pair_comm f e]
  have eq₂ : ({u, f, v} : Finset E) = {v, f, u} := by ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have eq₃ : ({u, f, e, v} : Finset E) = {u, e, v, f} := by ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hmiss, eq₁, eq₂, eq₃,
    exactAv_shapeD net b₀ b₁ hne hB u f huf hD hsu hsf hru hrf,
    exactAv_shapeE net b₀ b₁ hne hB u e f hue huf hef hE hsu hse hsf hru hre hrf,
    exactAv_shapeB net b₁ b₀ hne.symm hB' v f u hvf huv.symm huf.symm hBcompat hsv hsf hsu hrv hrf hru,
    exactAv_shapeF net b₀ b₁ hne hB u f b huf hub hfb hF hsu hsf hsb hru hrf hrb,
    exactAv_shapeC net b₀ b₁ hne hB u e v f hue huv huf hev hef hvf hS hsu hse hsv hsf hru hre hrv hrf]
  simp only [mixedPairIntegrand, ite_true, ite_eq_right huf.symm, ite_eq_right hue.symm,
    ite_eq_right hef, ite_eq_right huv.symm, ite_eq_right hvf, ite_eq_right hub.symm, ite_eq_right hfb.symm]
  ring

theorem mixed_pair_integrands (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hV : Fintype.card V = 8) (t : ℝ)
    (b₀ b₁ : B) (hne : b₀ ≠ b₁) (hB : (Finset.univ : Finset B) = {b₀, b₁})
    (u e v f : E) (hue : u ≠ e) (huv : u ≠ v) (huf : u ≠ f)
    (hev : e ≠ v) (hef : e ≠ f) (hvf : v ≠ f)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) {u, e, v, f})
    (hsu : net.source u = b₀) (hse : net.source e = b₀)
    (hsv : net.source v = b₁) (hsf : net.source f = b₁)
    (hru : net.requester u = none) (hre : net.requester e = some b₁)
    (hrv : net.requester v = none) (hrf : net.requester f = some b₀) :
    markedInclusion net emb 7 t {u, f} = 15553 / 322560 + 27857 / 19111680 * t + 1 / 89586 * t ^ 2 ∧
    markedRedirectionInclusion net emb t {u, f} = 521 / 20160 + 383 / 20160 * t + 121 / 35840 * t ^ 2 := by
  have hc : compatibleSet (physicalCompatible net.toPhysicalIncidence) {u, f} :=
    compatibleSet_subset hS (by simp [Finset.insert_subset_iff])
  have hI := mixedPairIntegrand_eq net b₀ b₁ hne hB u e v f hue huv huf hev hef hvf hS
    hsu hse hsv hsf hru hre hrv hrf
  constructor
  · rw [rescue_inclusion_exact net emb hV t {u, f} hc Finset.card_le_two,
      Lz_congr (fun z => hI (fun _ => mRes t) (by simp [mRes, requirementMajorant]) z)]
    norm_num [mixedPairIntegrand, Lz, gsum, Fintype.sum_bool, fPv, fSo, fSp, fA,
      bernoulliGateWeight, Phi, Psi, Ret, kap0, mRes, requirementMajorant, rs27_r]
    ring
  · have ru := net.requesterShared u
    have rf := net.requesterShared f
    rw [hru] at ru
    rw [hrf] at rf
    rw [redirection_inclusion_exact net emb hV t {u, f} hc Finset.card_le_two,
      Lz_congr (fun z => hI _ (by simp [mRed]) z)]
    norm_num [mixedPairIntegrand, Lz, gsum, Fintype.sum_bool, fPv, fSo, fSp, fA,
      bernoulliGateWeight, Phi, Psi, Ret, kap0, mRed, physicalRowRate, ← ru, ← rf]
    ring

end PoissonReserve.Paper1
