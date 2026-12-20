module

public import PoissonReserve.RescueFiniteDefinitions
public import PoissonReserve.ConditionalBudgetMonotonicity


@[expose] public section

noncomputable section
namespace PoissonReserve.R019
open R018

def conditionalOORat (i : PinType) (h : ℚ) : ℚ :=
  match i.val with | 0 => 1/2 | 1 => 1 - 2/(2+h)^2 | _ => 0
def conditionalOIRat (i : PinType) (h : ℚ) : ℚ :=
  match i.val with
  | 0 => h/(2*(3+h))
  | 1 => h/(6*(1+h/2)*(1+2*h/3))
  | 2 => h/(2+h)
  | _ => 0
def conditionalIIRat (i : PinType) (h : ℚ) : ℚ :=
  match i.val with
  | 0 => h^2/(3+h)^2
  | 1 => h^2/(3+2*h)^2
  | 2 => h^2/(2+h)^2
  | _ => 0

def conditionalIncidenceBudgetRat (i j : PinType) (o z y v q : ℕ) (h : ℚ) : ℚ :=
  o * conditionalOORat i h +
  (z-q) * conditionalOIRat i h / optimizedWeight i +
  q * (conditionalOIRat i h + conditionalOIRat j h + conditionalOIRat i h * conditionalOIRat j h) *
    optimizedWeight j / optimizedWeight i +
  (y-q) * conditionalOIRat j h * optimizedWeight j / optimizedWeight i +
  v * conditionalIIRat j h / optimizedWeight i

theorem conditionalOORat_cast (i : PinType) (h : ℚ) :
    (conditionalOORat i h : ℝ) = conditionalOO i (h : ℝ) := by
  fin_cases i <;> simp [conditionalOORat, conditionalOO, pow_two]

theorem conditionalOIRat_cast (i : PinType) (h : ℚ) :
    (conditionalOIRat i h : ℝ) = conditionalOI i (h : ℝ) := by
  fin_cases i <;> simp [conditionalOIRat, conditionalOI]

theorem conditionalIIRat_cast (i : PinType) (h : ℚ) :
    (conditionalIIRat i h : ℝ) = conditionalII i (h : ℝ) := by
  fin_cases i <;> simp [conditionalIIRat, conditionalII, pow_two]

theorem conditionalIncidenceBudgetRat_cast (i j : PinType) (o z y v q : ℕ) (h : ℚ) :
    (conditionalIncidenceBudgetRat i j o z y v q h : ℝ) =
      conditionalIncidenceBudget i j o z y v q (h : ℝ) := by
  unfold conditionalIncidenceBudgetRat conditionalIncidenceBudget
  push_cast
  rw [conditionalOORat_cast, conditionalOIRat_cast, conditionalOIRat_cast, conditionalIIRat_cast]

/-- A decidable finite local statement; no real-number oracle is used. -/
def RescueFiniteLocalCheck (d j : ℕ) : Prop :=
  ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (rescueRatTime d j) ≤ rescueFiniteTheta d j
instance (d j : ℕ) : Decidable (RescueFiniteLocalCheck d j) := by
  unfold RescueFiniteLocalCheck
  infer_instance

theorem rescueFiniteLocalCheck_real (d j : ℕ) (hcheck : RescueFiniteLocalCheck d j) :
    LocalIncidenceBudgetBound (rescueRatTime d j : ℝ) (rescueFiniteTheta d j : ℝ) := by
  intro i l o z y v q hadm
  obtain ⟨ho, hz, hy, hv, hq⟩ := incidence_count_bounds i l o z y v q hadm
  have hr := hcheck i l ⟨o, ho⟩ ⟨z, hz⟩ ⟨y, hy⟩ ⟨v, hv⟩ ⟨q, hq⟩ hadm
  rw [← conditionalIncidenceBudgetRat_cast]
  exact_mod_cast hr

end PoissonReserve.R019
