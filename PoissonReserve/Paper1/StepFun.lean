module

public import PoissonReserve.Paper1.StepIntegral

/-!
# Step functions given by cut lists

`stepT v [(c₁,v₁), (c₂,v₂), …] z` is `v` for `z < c₁`, then `v₁` until `c₂`, and so on (left-closed
steps). With nonincreasing values it is antitone; on an open interval containing no cut it is
constant, equal to its rational value `stepQ` at any interior point.
-/

@[expose] public section


noncomputable section
open MeasureTheory Set intervalIntegral
namespace PoissonReserve.Paper1

def stepT : ℚ → List (ℚ × ℚ) → ℝ → ℝ
  | v, [], _ => v
  | v, (c, w) :: rest, z => if z < c then v else stepT w rest z

def stepQ : ℚ → List (ℚ × ℚ) → ℚ → ℚ
  | v, [], _ => v
  | v, (c, w) :: rest, z => if z < c then v else stepQ w rest z

theorem stepT_cast : ∀ (v : ℚ) (rest : List (ℚ × ℚ)) (m : ℚ), stepT v rest m = stepQ v rest m
  | v, [], m => by simp [stepT, stepQ]
  | v, (c, w) :: rest, m => by
    simp only [stepT, stepQ, Rat.cast_lt]
    split_ifs
    · rfl
    · exact stepT_cast w rest m

/-- `v ≥ v₁ ≥ v₂ ≥ … ≥ 0`. -/
def decNN : ℚ → List (ℚ × ℚ) → Bool
  | v, [] => decide (0 ≤ v)
  | v, (_, w) :: rest => decide (w ≤ v) && decNN w rest

theorem stepT_le_head : ∀ (v : ℚ) (rest : List (ℚ × ℚ)), decNN v rest = true →
    ∀ z, stepT v rest z ≤ v
  | v, [], _, z => by simp [stepT]
  | v, (c, w) :: rest, h, z => by
    simp only [decNN, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [stepT]
    split_ifs
    · exact le_rfl
    · have := stepT_le_head w rest h.2 z
      have hw : (w : ℝ) ≤ v := by exact_mod_cast h.1
      linarith

theorem stepT_nonneg : ∀ (v : ℚ) (rest : List (ℚ × ℚ)), decNN v rest = true →
    ∀ z, 0 ≤ stepT v rest z
  | v, [], h, z => by simp only [decNN, decide_eq_true_eq] at h; simp [stepT]; exact_mod_cast h
  | v, (c, w) :: rest, h, z => by
    simp only [decNN, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [stepT]
    split_ifs
    · have := stepT_nonneg w rest h.2 z
      have h1 := stepT_le_head w rest h.2 z
      have hw : (w : ℝ) ≤ v := by exact_mod_cast h.1
      linarith
    · exact stepT_nonneg w rest h.2 z

theorem stepT_anti : ∀ (v : ℚ) (rest : List (ℚ × ℚ)), decNN v rest = true →
    Antitone (stepT v rest)
  | v, [], _ => by intro a b _; simp [stepT]
  | v, (c, w) :: rest, h => by
    simp only [decNN, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := stepT_anti w rest h.2
    have hw : (w : ℝ) ≤ v := by exact_mod_cast h.1
    intro a b hab
    simp only [stepT]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_le_of_lt hab h1) h2
    · have := stepT_le_head w rest h.2 b; linarith
    · exact ih hab

/-- No cut strictly inside `(a, b)`. -/
def noCut (a b : ℚ) (rest : List (ℚ × ℚ)) : Bool := rest.all fun p => decide (p.1 ≤ a ∨ b ≤ p.1)

theorem stepT_on : ∀ (v : ℚ) (rest : List (ℚ × ℚ)) (a b : ℚ), noCut a b rest = true →
    ∀ z ∈ Ioo (a : ℝ) b, ∀ z' ∈ Ioo (a : ℝ) b, stepT v rest z = stepT v rest z'
  | v, [], a, b, _, z, _, z', _ => by simp [stepT]
  | v, (c, w) :: rest, a, b, h, z, hz, z', hz' => by
    simp only [noCut, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := stepT_on w rest a b (by simpa [noCut] using h.2) z hz z' hz'
    simp only [stepT]
    rcases h.1 with hc | hc
    · have hc' : (c : ℝ) ≤ a := by exact_mod_cast hc
      have h1 : ¬ z < c := by linarith [hz.1]
      have h2 : ¬ z' < c := by linarith [hz'.1]
      simp only [h1, h2, ite_false]; exact ih
    · have hc' : (b : ℝ) ≤ c := by exact_mod_cast hc
      have h1 : z < c := by linarith [hz.2]
      have h2 : z' < c := by linarith [hz'.2]
      simp only [h1, h2, ite_true]

/-- The value on a cut-free open interval is the rational value at its midpoint. -/
theorem stepT_mid (v : ℚ) (rest : List (ℚ × ℚ)) (a b : ℚ) (hab : a < b)
    (h : noCut a b rest = true) : ∀ z ∈ Ioo (a : ℝ) b, stepT v rest z = stepQ v rest ((a + b) / 2) := by
  intro z hz
  have hm : (((a + b) / 2 : ℚ) : ℝ) ∈ Ioo (a : ℝ) b := by
    have : (a : ℝ) < b := by exact_mod_cast hab
    constructor <;> push_cast <;> linarith
  rw [stepT_on v rest a b h z hz _ hm, stepT_cast]

theorem stepT_intervalIntegrable (v : ℚ) (rest : List (ℚ × ℚ)) (h : decNN v rest = true)
    (a b : ℝ) : IntervalIntegrable (stepT v rest) volume a b :=
  (stepT_anti v rest h).intervalIntegrable

end PoissonReserve.Paper1
