module

public import PoissonReserve.Paper1.TwoBlockOptimalGeometry

@[expose] public section

/-! In a pin sum, discard pins on rows of the original pair. -/

noncomputable section
namespace PoissonReserve.Paper1
open R019

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

set_option linter.unusedSectionVars false

theorem mem_pin_iff (net : CompletePhysicalIncidence E B R) (x g : E) :
    g ∈ pinSet net x ↔ net.source g = net.source x ∧ net.column g ≠ net.column x := by
  simp [pinSet]

private theorem pin_ne_pair (net : CompletePhysicalIncidence E B R) {x y g : E}
    (hxy : net.source x ≠ net.source y) (hg : g ∈ pinSet net x) : g ≠ x ∧ g ≠ y := by
  obtain ⟨hs, hc⟩ := (mem_pin_iff net x g).mp hg
  exact ⟨fun h => hc (congrArg net.column h), fun h => hxy (hs.symm.trans (congrArg net.source h))⟩

theorem pair_diff_trim (net : CompletePhysicalIncidence E B R)
    (m : E → RescueRequirement → Bool → ℝ) (hm : ∀ e fl, m e .impossible fl = 0)
    (x y : E) (hxy : x ≠ y) (hsrc : net.source x ≠ net.source y) (z : ℝ) (P Q : Finset E)
    (hP : P ⊆ pinSet net x) (hQ : Q ⊆ pinSet net y)
    (hPx : ∀ g ∈ pinSet net x, g ∉ P → net.row g = net.row x ∨ net.row g = net.row y)
    (hQy : ∀ f ∈ pinSet net y, f ∉ Q → net.row f = net.row x ∨ net.row f = net.row y) :
    (∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
      (if ∀ e ∈ ({x, y} : Finset E), physicalCanonical net θ.1 e then
        lawIntegrand net m {x, y} θ z else 0)) =
      exactAv net {x, y} (fun e => Phi (m e) z)
      - z ^ 2 * ∑ g ∈ P, exactAv net {x, y, g}
          (fun e => if e = x then Psi (m x) else if e = y then Phi (m y) z else Ret)
      - z ^ 2 * ∑ f ∈ Q, exactAv net {x, y, f}
          (fun e => if e = x then Phi (m x) z else if e = y then Psi (m y) else Ret)
      + z ^ 4 * ∑ g ∈ P, ∑ f ∈ Q, exactAv net {x, y, g, f}
          (fun e => if e = x then Psi (m x) else if e = y then Psi (m y) else Ret) := by
  classical
  rw [pair_diff_expand net m x y hxy hsrc]
  have left_zero (g : E) (hg : g ∈ pinSet net x) (hn : g ∉ P) :
      exactAv net {x, y, g}
        (fun e => if e = x then Psi (m x) else if e = y then Phi (m y) z else Ret) = 0 := by
    obtain ⟨hnx, hny⟩ := pin_ne_pair net hsrc hg
    rcases hPx g hg hn with h | h
    · exact exactAv_retained_row_zero net _ _ g x (by simp) (by simp) hnx h
        (by simp [hnx, hny]) (by simp [Psi])
    · exact exactAv_retained_row_zero net _ _ g y (by simp) (by simp) hny h
        (by simp [hnx, hny]) (by simp [hxy.symm, Phi, hm])
  have right_zero (f : E) (hf : f ∈ pinSet net y) (hn : f ∉ Q) :
      exactAv net {x, y, f}
        (fun e => if e = x then Phi (m x) z else if e = y then Psi (m y) else Ret) = 0 := by
    obtain ⟨hny, hnx⟩ := pin_ne_pair net hsrc.symm hf
    rcases hQy f hf hn with h | h
    · exact exactAv_retained_row_zero net _ _ f x (by simp) (by simp) hnx h
        (by simp [hnx, hny]) (by simp [Phi, hm])
    · exact exactAv_retained_row_zero net _ _ f y (by simp) (by simp) hny h
        (by simp [hnx, hny]) (by simp [hxy.symm, Psi])
  have both_zero (g f : E) (hg : g ∈ pinSet net x) (hf : f ∈ pinSet net y)
      (h : (net.row g = net.row x ∨ net.row g = net.row y) ∨
           (net.row f = net.row x ∨ net.row f = net.row y)) :
      exactAv net {x, y, g, f}
        (fun e => if e = x then Psi (m x) else if e = y then Psi (m y) else Ret) = 0 := by
    obtain ⟨hgx, hgy⟩ := pin_ne_pair net hsrc hg
    obtain ⟨hfy, hfx⟩ := pin_ne_pair net hsrc.symm hf
    rcases h with (h | h) | (h | h)
    · exact exactAv_retained_row_zero net _ _ g x (by simp) (by simp) hgx h
        (by simp [hgx, hgy]) (by simp [Psi])
    · exact exactAv_retained_row_zero net _ _ g y (by simp) (by simp) hgy h
        (by simp [hgx, hgy]) (by simp [hxy.symm, Psi])
    · exact exactAv_retained_row_zero net _ _ f x (by simp) (by simp) hfx h
        (by simp [hfx, hfy]) (by simp [Psi])
    · exact exactAv_retained_row_zero net _ _ f y (by simp) (by simp) hfy h
        (by simp [hfx, hfy]) (by simp [hxy.symm, Psi])
  rw [← Finset.sum_subset hP left_zero, ← Finset.sum_subset hQ right_zero]
  rw [← Finset.sum_subset hP (fun g hg hn => Finset.sum_eq_zero
    (fun f hf => both_zero g f hg hf (Or.inl (hPx g hg hn))))]
  rw [Finset.sum_congr rfl (fun g hg => (Finset.sum_subset hQ
    (fun f hf hn => both_zero g f (hP hg) hf (Or.inr (hQy f hf hn)))).symm)]

end PoissonReserve.Paper1
