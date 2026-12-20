module

public import PoissonReserve.Paper1.ReaderPolys

/-!
# P5: from the reader's segment data to the hypothesis of `reserve_of_slack`

The profile is `(A, B, hinges)`. On a segment `l ≤ t < h` the hinges split into the passed ones
(`lo ≤ l`) and the future ones (`h ≤ lo`). Future hinges contribute nothing at `t`
(`future_*`), the profile is `a + b t` with `b = B + Σ c`, `a = A - Σ c lo` (`phiH_segment`), and
`neg`, `mom` are the reader's sums over the passed downward jumps. `hF_of_slack` turns the
reader's slack `G ≥ 0` and the bonus bound `α x ≥ A0 t - A1 + x (B1 - B0 t)` into the slack
hypothesis of `reserve_of_slack`.
-/

@[expose] public section


namespace PoissonReserve.Paper1

theorem hingeVal_append (p q : List (ℝ × ℝ)) (t : ℝ) :
    hingeVal (p ++ q) t = hingeVal p t + hingeVal q t := by simp [hingeVal]

theorem future_hinge (q : List (ℚ × ℚ)) (t : ℝ) (hq : ∀ p ∈ q, t < (p.2 : ℝ)) :
    hingeVal (realH q) t = 0 ∧
    ((realH q).map fun p => p.1 * max 0 (t - p.2) ^ 3 / 6).sum = 0 ∧
    negH (realH q) t = 0 ∧ momH (realH q) t = 0 := by
  induction q with
  | nil => simp [hingeVal, negH, momH, realH]
  | cons p q ih =>
    have hp := hq p (by simp)
    obtain ⟨h1, h2, h3, h4⟩ := ih (fun r hr => hq r (by simp [hr]))
    have hm : max 0 (t - (p.2 : ℝ)) = 0 := max_eq_left (by linarith)
    have hc : ¬ ((p.1 : ℝ) < 0 ∧ (p.2 : ℝ) ≤ t) := fun h => by linarith [h.2]
    simp only [realH, List.map_cons, hingeVal, negH, momH, List.sum_cons] at h1 h2 h3 h4 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hm, mul_zero, zero_add]; exact h1
    · rw [hm]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_div, zero_add]; exact h2
    · rw [if_neg hc, zero_add]; exact h3
    · rw [if_neg hc, zero_add]; exact h4

/-- Reader sums over passed hinges. -/
def slopeOf (B : ℚ) (hs : List (ℚ × ℚ)) : ℚ := B + (hs.map fun p => p.1).sum
def interOf (A : ℚ) (hs : List (ℚ × ℚ)) : ℚ := A - (hs.map fun p => p.1 * p.2).sum
def negOf (hs : List (ℚ × ℚ)) : ℚ := (hs.map fun p => if p.1 < 0 then -p.1 else 0).sum
def momOf (hs : List (ℚ × ℚ)) : ℚ := (hs.map fun p => if p.1 < 0 then -p.1 * p.2 else 0).sum

theorem passed_sums (hs : List (ℚ × ℚ)) (t : ℝ) (ht : ∀ p ∈ hs, (p.2 : ℝ) ≤ t) :
    (hs.map fun p => (p.1 : ℝ) * (t - p.2)).sum =
      (((hs.map fun p => p.1).sum : ℚ) : ℝ) * t - (((hs.map fun p => p.1 * p.2).sum : ℚ) : ℝ)
      ∧ negH (realH hs) t = negOf hs ∧ momH (realH hs) t = momOf hs := by
  induction hs with
  | nil => simp [negH, momH, negOf, momOf, realH]
  | cons p hs ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun r hr => ht r (by simp [hr]))
    have hp := ht p (by simp)
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]; push_cast at h1 ⊢
      rw [h1]; ring
    · simp only [realH, negH, negOf, List.map_cons, List.sum_cons] at h2 ⊢
      by_cases hc : p.1 < 0
      · rw [if_pos ⟨by exact_mod_cast hc, hp⟩, if_pos hc, h2]; push_cast; ring
      · rw [if_neg (fun h => hc (by exact_mod_cast h.1)), if_neg hc, h2]; push_cast; ring
    · simp only [realH, momH, momOf, List.map_cons, List.sum_cons] at h3 ⊢
      by_cases hc : p.1 < 0
      · rw [if_pos ⟨by exact_mod_cast hc, hp⟩, if_pos hc, h3]; push_cast; ring
      · rw [if_neg (fun h => hc (by exact_mod_cast h.1)), if_neg hc, h3]; push_cast; ring

/-- **The profile on a segment.** With passed hinges `P` and future hinges `Q`, at `t`. -/
theorem segment_values (A B : ℚ) (P Q : List (ℚ × ℚ)) (t : ℝ)
    (hP : ∀ p ∈ P, (p.2 : ℝ) ≤ t) (hQ : ∀ p ∈ Q, t < (p.2 : ℝ)) :
    phiH A B (realH (P ++ Q)) t = (interOf A P : ℝ) + (slopeOf B P : ℝ) * t ∧
    intH A B (realH (P ++ Q)) t = evalP (Ipoly A B P) t ∧
    negH (realH (P ++ Q)) t = negOf P ∧ momH (realH (P ++ Q)) t = momOf P := by
  obtain ⟨f1, f2, f3, f4⟩ := future_hinge Q t hQ
  obtain ⟨p1, p2, p3⟩ := passed_sums P t hP
  have hr : realH (P ++ Q) = realH P ++ realH Q := by simp [realH]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [phiH, hr, hingeVal_append, f1, add_zero, hingeVal_active P t hP, p1]
    simp only [interOf, slopeOf]; push_cast; ring
  · rw [Ipoly_eval A B P t hP, intH, intH, hr, List.map_append, List.sum_append, f2, add_zero]
  · rw [hr]; unfold negH at f3 ⊢; rw [List.map_append, List.sum_append, f3, add_zero]; exact p2
  · rw [hr]; unfold momH at f4 ⊢; rw [List.map_append, List.sum_append, f4, add_zero]; exact p3

/-- **The slack hypothesis of `reserve_of_slack` from the reader.** -/
theorem hF_of_slack {A B : ℚ} {P Q : List (ℚ × ℚ)} {err A0 A1 B0 B1 C u0 u1 α x t : ℝ}
    (hP : ∀ p ∈ P, (p.2 : ℝ) ≤ t) (hQ : ∀ p ∈ Q, t < (p.2 : ℝ))
    (hbonus : (A0 * t - A1) + x * (B1 - B0 * t) ≤ α * x)
    (hG : 0 ≤ slackG (evalP (Ipoly A B P) t) A (interOf A P) (slopeOf B P) err (negOf P)
      (momOf P) A0 A1 B0 B1 C u0 u1 x t) :
    0 ≤ intH A B (realH (P ++ Q)) t + x * t * (A / 2 - err * t / 2) +
      x ^ 2 * ((A - phiH A B (realH (P ++ Q)) t) / 6 - err * t / 2) -
      x ^ 2 * (negH (realH (P ++ Q)) t * t - momH (realH (P ++ Q)) t) / 8 -
      x ^ 3 * negH (realH (P ++ Q)) t / 24 + α * x - C * x ^ 2 * (t + x) * (u0 + u1 * t) := by
  obtain ⟨e1, e2, e3, e4⟩ := segment_values A B P Q t hP hQ
  rw [e1, e2, e3, e4]
  unfold slackG at hG
  linarith

end PoissonReserve.Paper1
