module

public import PoissonReserve.Paper1.TwoBlockOptimalSharedPair

@[expose] public section

/-! Exact inclusion of the private edge from each block in a rank-four support. -/

noncomputable section
namespace PoissonReserve.Paper1
open R019

set_option maxHeartbeats 2000000

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]

abbrev EdgeFactor := RescueRequirement → Bool → ℝ

private def privatePairIntegrand (m₀ m₁ : EdgeFactor) (z : ℝ) : ℝ :=
  (1/2 : ℝ)^2 * (1/36 : ℝ) * gsum (fun b c => fPv (Phi m₀ z) b * fPv (Phi m₁ z) c * 4)
  - z^2 * (2 * ((1/2 : ℝ)^3 * (1/36 : ℝ) * gsum (fun b c =>
    fPv (Psi m₀) b * fPv (Phi m₁ z) c * (fSo Ret b + fSp Ret b c))))
  - z^2 * (2 * ((1/2 : ℝ)^3 * (1/36 : ℝ) * gsum (fun c b =>
    fPv (Psi m₁) c * fPv (Phi m₀ z) b * (fSo Ret c + fSp Ret c b))))
  + z^4 * (2 * ((1/2 : ℝ)^4 * (1/36 : ℝ) * gsum (fun b c =>
    fPv (Psi m₀) b * fPv (Psi m₁) c * fSo Ret c * fSo Ret b)))

private theorem privatePairIntegrand_eq (net : CompletePhysicalIncidence E B R) (b₀ b₁ : B)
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
      (if ∀ a ∈ ({u, v} : Finset E), physicalCanonical net θ.1 a then
        lawIntegrand net m {u, v} θ z else 0)) = privatePairIntegrand (m u) (m v) z := by
  classical
  let a := edgeOnRow net b₀ f (net.column e)
  let b := edgeOnRow net b₁ e (net.column f)
  obtain ⟨hsa, hca, hrowa⟩ : net.source a = b₀ ∧ net.column a = net.column e ∧ net.row a = net.row f :=
    edgeOnRow_spec net b₀ f _ (Or.inr hrf)
  obtain ⟨hsb, hcb, hrowb⟩ : net.source b = b₁ ∧ net.column b = net.column f ∧ net.row b = net.row e :=
    edgeOnRow_spec net b₁ e _ (Or.inr hre)
  have hra := (net.otherRequester a f hrowa (by rwa [hsa, hsf])).trans (congrArg some hsf)
  have hrb := (net.otherRequester b e hrowb (by simpa only [hsb, hse] using hne.symm)).trans
    (congrArg some hse)
  have hom₀ := hse.trans hsu.symm
  have hom₁ := hsf.trans hsv.symm
  have hc₀ := compat_col_ne net.toPhysicalIncidence _ hS e u (by simp) (by simp) hue.symm hom₀
  have hc₁ := compat_col_ne net.toPhysicalIncidence _ hS f v (by simp) (by simp) hvf.symm hom₁
  have rows (i j : E) (hi : i ∈ ({u, e, v, f} : Finset E))
      (hj : j ∈ ({u, e, v, f} : Finset E)) (hij : i ≠ j) : net.row i ≠ net.row j :=
    fun h => hij (congrArg Subtype.val (compatible_row_injective _ _ hS
      (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h))
  have rue := rows u e (by simp) (by simp) hue
  have ruv := rows u v (by simp) (by simp) huv
  have ruf := rows u f (by simp) (by simp) huf
  have rev := rows e v (by simp) (by simp) hev
  have ref' := rows e f (by simp) (by simp) hef
  have rvf := rows v f (by simp) (by simp) hvf
  have hue' : u ≠ a := fun h => ruf ((congrArg net.row h).trans hrowa)
  have haev : a ≠ v := fun h => rvf ((congrArg net.row h).symm.trans hrowa)
  have hvf' : v ≠ b := fun h => rev ((congrArg net.row h).trans hrowb).symm
  have hub : u ≠ b := fun h => rue ((congrArg net.row h).trans hrowb)
  have hab : a ≠ b := fun h => ref' (hrowb.symm.trans ((congrArg net.row h).symm.trans hrowa))
  have hea : e ≠ a := fun h => ref' ((congrArg net.row h).trans hrowa)
  have hfb : f ≠ b := fun h => ref' ((congrArg net.row h).trans hrowb).symm
  have heb : e ≠ b := by intro h; exact hne (hse.symm.trans ((congrArg net.source h).trans hsb))
  have haf : a ≠ f := by intro h; exact hne (hsa.symm.trans ((congrArg net.source h).trans hsf))
  have hpin₀ : pinSet net u = {edgeOnRow net b₀ u (net.column e), e, a} := by
    simpa [hsu, a] using pinSet_with_selected net u e f hom₀ (by simpa [hsu] using hrf) hc₀ rue ruf ref'
  have hpin₁ : pinSet net v = {edgeOnRow net b₁ v (net.column f), f, b} := by
    simpa [hsv, b] using pinSet_with_selected net v f e hom₁ (by simpa [hsv] using hre) hc₁ rvf rev.symm ref'.symm
  have hx : ({e, a} : Finset E) ⊆ pinSet net u := by rw [hpin₀]; simp [Finset.insert_subset_iff]
  have hy : ({f, b} : Finset E) ⊆ pinSet net v := by rw [hpin₁]; simp [Finset.insert_subset_iff]
  have hx' (g : E) (hg : g ∈ pinSet net u) (hn : g ∉ ({e, a} : Finset E)) :
      net.row g = net.row u ∨ net.row g = net.row v := by
    rw [hpin₀] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg hn
    rcases hg with rfl | h | h
    · exact Or.inl (edgeOnRow_spec net _ u _ (Or.inl hsu)).2.2
    · exact (hn (Or.inl h)).elim
    · exact (hn (Or.inr h)).elim
  have hy' (g : E) (hg : g ∈ pinSet net v) (hn : g ∉ ({f, b} : Finset E)) :
      net.row g = net.row u ∨ net.row g = net.row v := by
    rw [hpin₁] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg hn
    rcases hg with rfl | h | h
    · exact Or.inr (edgeOnRow_spec net _ v _ (Or.inl hsv)).2.2
    · exact (hn (Or.inl h)).elim
    · exact (hn (Or.inr h)).elim
  rw [pair_diff_trim net m hm u v huv (by rwa [hsu, hsv]) z {e, a} {f, b} hx hy hx' hy',
    Finset.sum_pair hea, Finset.sum_pair hfb, Finset.sum_pair hea, Finset.sum_pair hfb, Finset.sum_pair hfb]
  have hmiss₁ : exactAv net {u, v, e, b}
      (fun x => if x = u then Psi (m u) else if x = v then Psi (m v) else Ret) = 0 :=
    exactAv_retained_row_zero net _ _ e b (by simp) (by simp) heb hrowb.symm
      (by simp [hue.symm, hev]) (by simp [hub.symm, hvf'.symm, Ret])
  have hmiss₂ : exactAv net {u, v, a, f}
      (fun x => if x = u then Psi (m u) else if x = v then Psi (m v) else Ret) = 0 :=
    exactAv_retained_row_zero net _ _ a f (by simp) (by simp) haf hrowa
      (by simp [hue'.symm, haev]) (by simp [huf.symm, hvf.symm, Ret])
  have subset_uv : compatibleSet (physicalCompatible net.toPhysicalIncidence) {u, v} :=
    compatibleSet_subset hS (by simp [Finset.insert_subset_iff])
  have subset_uev : compatibleSet (physicalCompatible net.toPhysicalIncidence) {u, e, v} :=
    compatibleSet_subset hS (by simp [Finset.insert_subset_iff])
  have subset_vfu : compatibleSet (physicalCompatible net.toPhysicalIncidence) {v, f, u} :=
    compatibleSet_subset hS (by simp [Finset.insert_subset_iff])
  have swap_compat : compatibleSet (physicalCompatible net.toPhysicalIncidence) {u, a, v, b} := by
    simp only [compatibleSet, physicalCompatible, Finset.mem_insert, Finset.mem_singleton]
    grind
  have subset_uav : compatibleSet (physicalCompatible net.toPhysicalIncidence) {u, a, v} :=
    compatibleSet_subset swap_compat (by simp [Finset.insert_subset_iff])
  have subset_vbu : compatibleSet (physicalCompatible net.toPhysicalIncidence) {v, b, u} :=
    compatibleSet_subset swap_compat (by simp [Finset.insert_subset_iff])
  have hB' : (Finset.univ : Finset B) = {b₁, b₀} := hB.trans (Finset.pair_comm b₀ b₁)
  have eq₁ : ({u, v, e} : Finset E) = {u, e, v} := by ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have eq₂ : ({u, v, a} : Finset E) = {u, a, v} := by ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have eq₃ : ({u, v, f} : Finset E) = {v, f, u} := by ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have eq₄ : ({u, v, b} : Finset E) = {v, b, u} := by ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have eq₅ : ({u, v, e, f} : Finset E) = {u, e, v, f} := by rw [Finset.insert_comm v e]
  have eq₆ : ({u, v, a, b} : Finset E) = {u, a, v, b} := by rw [Finset.insert_comm v a]
  rw [hmiss₁, hmiss₂, eq₁, eq₂, eq₃, eq₄, eq₅, eq₆,
    exactAv_shapeA net b₀ b₁ hne hB u v huv subset_uv hsu hsv hru hrv,
    exactAv_shapeB net b₀ b₁ hne hB u e v hue huv hev subset_uev hsu hse hsv hru hre hrv,
    exactAv_shapeB net b₀ b₁ hne hB u a v hue' huv haev subset_uav hsu hsa hsv hru hra hrv,
    exactAv_shapeB net b₁ b₀ hne.symm hB' v f u hvf huv.symm huf.symm subset_vfu hsv hsf hsu hrv hrf hru,
    exactAv_shapeB net b₁ b₀ hne.symm hB' v b u hvf' huv.symm hub.symm subset_vbu hsv hsb hsu hrv hrb hru,
    exactAv_shapeC net b₀ b₁ hne hB u e v f hue huv huf hev hef hvf hS hsu hse hsv hsf hru hre hrv hrf,
    exactAv_shapeC net b₀ b₁ hne hB u a v b hue' huv hub haev hab hvf' swap_compat
      hsu hsa hsv hsb hru hra hrv hrb]
  simp only [privatePairIntegrand, ite_true, ite_eq_right huv.symm, ite_eq_right hue.symm,
    ite_eq_right hev, ite_eq_right hue'.symm, ite_eq_right haev, ite_eq_right huf.symm,
    ite_eq_right hvf.symm, ite_eq_right hub.symm, ite_eq_right hvf'.symm]
  ring

theorem private_pair_integrands (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hV : Fintype.card V = 8) (t : ℝ)
    (b₀ b₁ : B) (hne : b₀ ≠ b₁) (hB : (Finset.univ : Finset B) = {b₀, b₁})
    (u e v f : E) (hue : u ≠ e) (huv : u ≠ v) (huf : u ≠ f)
    (hev : e ≠ v) (hef : e ≠ f) (hvf : v ≠ f)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) {u, e, v, f})
    (hsu : net.source u = b₀) (hse : net.source e = b₀)
    (hsv : net.source v = b₁) (hsf : net.source f = b₁)
    (hru : net.requester u = none) (hre : net.requester e = some b₁)
    (hrv : net.requester v = none) (hrf : net.requester f = some b₀) :
    markedInclusion net emb 7 t {u, v} = 20929 / 483840 + 4757 / 2866752 * t + 605 / 37745568 * t ^ 2 ∧
    markedRedirectionInclusion net emb t {u, v} = 521 / 20160 + 131 / 8640 * t + 121 / 53760 * t ^ 2 := by
  have hc : compatibleSet (physicalCompatible net.toPhysicalIncidence) {u, v} :=
    compatibleSet_subset hS (by simp [Finset.insert_subset_iff])
  have hI := privatePairIntegrand_eq net b₀ b₁ hne hB u e v f hue huv huf hev hef hvf hS
    hsu hse hsv hsf hru hre hrv hrf
  constructor
  · rw [rescue_inclusion_exact net emb hV t {u, v} hc Finset.card_le_two,
      Lz_congr (fun z => hI (fun _ => mRes t) (by simp [mRes, requirementMajorant]) z)]
    norm_num [privatePairIntegrand, Lz, gsum, Fintype.sum_bool, fPv, fSo, fSp, fA,
      bernoulliGateWeight, Phi, Psi, Ret, kap0, mRes, requirementMajorant, rs27_r]
    ring
  · have ru := net.requesterShared u
    have rv := net.requesterShared v
    rw [hru] at ru
    rw [hrv] at rv
    rw [redirection_inclusion_exact net emb hV t {u, v} hc Finset.card_le_two,
      Lz_congr (fun z => hI _ (by simp [mRed]) z)]
    norm_num [privatePairIntegrand, Lz, gsum, Fintype.sum_bool, fPv, fSo, fSp, fA,
      bernoulliGateWeight, Phi, Psi, Ret, kap0, mRed, physicalRowRate, ← ru, ← rv]
    ring

end PoissonReserve.Paper1
