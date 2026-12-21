/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Factorial Poisson reserves for the marked laws (Paper 1): Challenge

The challenge imports only Mathlib. Its definitions specify the objects used in the
comparison. The library obtains PoissonMatching.inclusionMass from the registered
poisson-matchings dependency (PALOMAR-2026-12-11-000022 v2).

Objects. `CompletePhysicalIncidence E B R`: a network of complete `K_{3,2}` blocks (`B` blocks,
edges `E`, rows `R`, two private columns per block). `PhysicalVertexEmbedding B R V`: rows and
columns embedded disjointly into the bank `V` (with `|V| = d + 1`). `BankState V`: fixed-point-free
involutions of `V` (perfect matchings of the bank). `markedPathWeight net emb d t` and
`markedRedirectionWeight net emb h`: the two marked laws (rescue at time `t`, redirection at
intensity `h`) on the finite sample space `MarkedRescueSample B R V`, with output edge sets
`markedPathOutput` and `markedRedirectionPathOutput`. `FactorialReserve μ M γ r`: `μ` is a
probability weight and, for every load `w ≥ 0`, the `j`-th coefficient of the generating polynomial
is at most `Λ(w)^j / j! · ∏_{a<j} (1 - a γ)` for `j ≤ r` and vanishes for `j > r`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

/-! ## Registered entry poisson-matchings (verbatim) -/

namespace PoissonMatching

noncomputable def inclusionMass {E Ω : Type*} [DecidableEq E] [Fintype Ω] (w : Ω → ℝ) (M : Ω → Finset E) (T : Finset E) : ℝ :=
  ∑ u, if T ⊆ M u then w u else 0

end PoissonMatching

/-! ## Finite laws (`ReserveSpending`, `FiniteLaw`) -/

/- The same real numerals occur in different modules of the solution and in
one file in the challenge. Name their standard witnesses so that Lean does
not assign them different auxiliary names depending on declaration order. -/
namespace PoissonReserve.WeightNumerals

scoped instance two : Nat.AtLeastTwo 2 := inferInstance
scoped instance three : Nat.AtLeastTwo 3 := inferInstance
scoped instance four : Nat.AtLeastTwo 4 := inferInstance
scoped instance six : Nat.AtLeastTwo 6 := inferInstance

end PoissonReserve.WeightNumerals

namespace PoissonReserve

def degreeProfile (gamma : ℝ) (j : ℕ) : ℝ :=
  ∏ ell ∈ Finset.range j, (1 - (ell : ℝ) * gamma)

section FiniteLaw

variable {ι Ω : Type*} [DecidableEq ι] [Fintype Ω]

def probabilityWeights (μ : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ μ ω) ∧ ∑ ω, μ ω = 1

export PoissonMatching (inclusionMass)

def marginalMass (μ : Ω → ℝ) (M : Ω → Finset ι) (i : ι) : ℝ :=
  inclusionMass μ M {i}

def generatingPolynomial (μ : Ω → ℝ) (M : Ω → Finset ι)
    (b : ι → ℝ) : Polynomial ℝ :=
  ∑ ω, Polynomial.C (μ ω) *
    ∏ i ∈ M ω, (1 + Polynomial.C (b i) * Polynomial.X)

end FiniteLaw

end PoissonReserve

/-! ## Banks, incidences and the marked samplers (`R016`, `R019`) -/

namespace PoissonReserve.R016

def gainFactor (d : ℝ) : ℝ := 1 - 1/d - 3/(8*d*(d-2))

end PoissonReserve.R016

namespace PoissonReserve.R019

section ConcreteBank

variable {V : Type*}

def BankState (V : Type*) :=
  {f : V → V // Function.Involutive f ∧ ∀ v, f v ≠ v}

instance bankStateFinite [Fintype V] : Finite (BankState V) :=
  Subtype.finite (p := fun (f : V → V) => Function.Involutive f ∧ ∀ v, f v ≠ v)

instance bankStateFintype [Fintype V] : Fintype (BankState V) := Fintype.ofFinite _

def bankPartner (σ : BankState V) : V → V := σ.val

variable [Fintype V]

def uniformBankWeight (_ : BankState V) : ℝ := (Fintype.card (BankState V) : ℝ)⁻¹

end ConcreteBank

section RedirectionLaw

abbrev InjectionState := Fin 6

def injectionRow (u : InjectionState) (c : Fin 2) : Fin 3 :=
  match u.val, c.val with
  | 0, 0 => 0 | 0, _ => 1
  | 1, 0 => 0 | 1, _ => 2
  | 2, 0 => 1 | 2, _ => 0
  | 3, 0 => 1 | 3, _ => 2
  | 4, 0 => 2 | 4, _ => 0
  | _, 0 => 2 | _, _ => 1

def omittedRow (u : InjectionState) : Fin 3 :=
  match u.val with | 0 => 2 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1 | _ => 0

open scoped PoissonReserve.WeightNumerals in
def injectionProductWeight {B : Type*} [Fintype B] (_u : B → InjectionState) : ℝ :=
  ∏ _b : B, (1/6 : ℝ)

def productChoiceWeight {E S : Type*} [Fintype E] (w : E → S → ℝ)
    (z : E → S) : ℝ := ∏ e, w e (z e)

open scoped PoissonReserve.WeightNumerals in
def rowChoiceWeight (rate : ℝ) (z : Bool × Bool) : ℝ :=
  (1/2)*(if z.2 then rate else 1-rate)

def rowSelected (omits : Bool) (z : Bool × Bool) : Prop :=
  z.1 = true ∨ (z.1 = false ∧ omits = true ∧ z.2 = true)

instance (omits : Bool) (z : Bool × Bool) : Decidable (rowSelected omits z) :=
  inferInstanceAs (Decidable (z.1 = true ∨ (z.1 = false ∧ omits = true ∧ z.2 = true)))

end RedirectionLaw

/-- Physical incidences before choosing a compatible set of edges. Rows may be
shared by two blocks, columns are private, and each block has three row slots.
The Boolean label orients the two possible requests at a shared physical row. -/
structure PhysicalIncidence (E B R : Type*) where
  source : E → B
  requester : E → Option B
  column : E → Fin 2
  slot : B → E → Fin 3
  row : E → R
  label : E → Bool
  rowShared : R → Bool
  noLoop : ∀ e, requester e ≠ some (source e)
  requesterShared : ∀ e, (requester e).isSome = rowShared (row e)
  labelSameSource : ∀ e f, row e = row f → source e = source f → label e = label f
  labelDistinctSource : ∀ e f, row e = row f → source e ≠ source f → label e ≠ label f
  otherRequester : ∀ e f, row e = row f → source e ≠ source f → requester e = some (source f)
  requesterSameSource : ∀ e f, row e = row f → source e = source f → requester e = requester f
  rowSlot : ∀ b e f, (source e = b ∨ requester e = some b) →
    (source f = b ∨ requester f = some b) → (slot b e = slot b f ↔ row e = row f)
  edge_ext : ∀ e f, source e = source f → column e = column f → row e = row f → e = f

section PhysicalRedirection

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

open scoped PoissonReserve.WeightNumerals in
def physicalRowRate (net : PhysicalIncidence E B R) (h : ℝ) (r : R) : ℝ :=
  if net.rowShared r then h else h/3

def orientChoice (label : Bool) (z : Bool × Bool) : Bool × Bool :=
  (decide (z.1 = label), z.2)

def physicalOmittedAt (net : PhysicalIncidence E B R) (u : B → InjectionState) (e : E) : Bool :=
  match net.requester e with
  | none => true
  | some b => decide (omittedRow (u b) = net.slot b e)

def physicalEdgeSelected (net : PhysicalIncidence E B R) (u : B → InjectionState)
    (e : E) (z : Bool × Bool) : Prop :=
  injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e ∧
    rowSelected (physicalOmittedAt net u e) (orientChoice (net.label e) z)

instance (net : PhysicalIncidence E B R) (u : B → InjectionState)
    (e : E) (z : Bool × Bool) : Decidable (physicalEdgeSelected net u e z) :=
  inferInstanceAs (Decidable (
    injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e ∧
    rowSelected (physicalOmittedAt net u e) (orientChoice (net.label e) z)))

abbrev PhysicalSample (B R : Type*) := (B → InjectionState) × (R → Bool × Bool)

def physicalWeight (net : PhysicalIncidence E B R) (h : ℝ) (ω : PhysicalSample B R) : ℝ :=
  injectionProductWeight ω.1 * productChoiceWeight (fun r => rowChoiceWeight (physicalRowRate net h r)) ω.2

def physicalOutput (net : PhysicalIncidence E B R) (ω : PhysicalSample B R) : Finset E :=
  Finset.univ.filter (fun e => physicalEdgeSelected net ω.1 e (ω.2 (net.row e)))

end PhysicalRedirection

section Clocks

def binaryClockWeight (a : ℝ) (b : Bool) : ℝ := if b then a else 1 - a

variable {R : Type*} [Fintype R] [DecidableEq R]

def clockBinaryWeight (a : R → ℝ) (x : R → Bool) : ℝ :=
  productChoiceWeight (fun r => binaryClockWeight (a r)) x

end Clocks

inductive RescueRowPlan where
  | empty
  | fixed (side : Bool)
  | shared (side : Bool)
  | privateBirth (side : Bool)
  deriving DecidableEq

def rescueRowPlan (shared : Bool) (available opened bank : Bool → Bool)
    (chosen : Bool) : RescueRowPlan :=
  if available chosen then
    if !bank chosen || opened chosen then .fixed chosen
    else if shared && available (!chosen) then .shared (!chosen)
    else .empty
  else if available (!chosen) && !bank (!chosen) then
    if shared then .fixed (!chosen) else .privateBirth (!chosen)
  else .empty

def rescueRowOutput (plan : RescueRowPlan) (activated : Bool) : Option Bool :=
  match plan with
  | .empty => none
  | .fixed side => some side
  | .shared side | .privateBirth side => if activated then some side else none

section CompletionDensity

structure OwnedColumnData (B V : Type*) where
  column : B × Bool ↪ V
  occupied : B → Finset Bool
  row : B → Bool → V
  row_injective : ∀ i t u, t ∈ occupied i → u ∈ occupied i → row i t = row i u → t = u
  row_column_ne : ∀ i t, t ∈ occupied i → ∀ j u, row i t ≠ column (j, u)

variable {B V : Type*} (D : OwnedColumnData B V)

def completionGood (i : B) (σ : BankState V) : Prop :=
  ∃ t ∈ D.occupied i, bankPartner σ (D.row i t) = D.column (i, t)

def completionBad (i : B) (σ : BankState V) : Prop :=
  ∃ t ∈ D.occupied i, bankPartner σ (D.row i t) = D.column (i, !t)

open scoped PoissonReserve.WeightNumerals in
def completionKappa (i : B) (σ : BankState V) : ℝ :=
  @ite ℝ (completionGood D i σ) (Classical.propDecidable _) 2
    (@ite ℝ (completionBad D i σ) (Classical.propDecidable _) 0 1)

def completionDensity (S : Finset B) (σ : BankState V) : ℝ :=
  ∏ i ∈ S, completionKappa D i σ

def markedBankWeight [Fintype V] (S : Finset B) (σ : BankState V) : ℝ :=
  uniformBankWeight σ * completionDensity D S σ

end CompletionDensity

def boolColumn (t : Bool) : Fin 2 := if t then 1 else 0

/-- Complete physical K3,2 blocks; vertex embeddings are separate so the bank
may contain additional vertices. -/
structure CompletePhysicalIncidence (E B R : Type*) extends PhysicalIncidence E B R where
  complete : ∀ b : B, ∀ r : Fin 3, ∀ c : Fin 2,
    ∃ e, source e = b ∧ slot b e = r ∧ column e = c

structure PhysicalVertexEmbedding (B R V : Type*) where
  rowVertex : R ↪ V
  columnVertex : B × Bool ↪ V
  disjoint : ∀ r b t, rowVertex r ≠ columnVertex (b,t)

section BlockSampler

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

def canonicalEdge (net : CompletePhysicalIncidence E B R) (u : B → InjectionState)
    (b : B) (t : Bool) : E :=
  Classical.choose (net.complete b (injectionRow (u b) (boolColumn t)) (boolColumn t))

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem canonicalEdge_row_injective (net : CompletePhysicalIncidence E B R)
    (u : B → InjectionState) (b : B) :
    Function.Injective (fun t => net.row (canonicalEdge net u b t)) := by
  sorry

abbrev MarkedAuxiliary (B R : Type*) := (B → InjectionState) × ((B → Bool) × (R → Bool))

def markedOccupied (net : CompletePhysicalIncidence E B R) (θ : MarkedAuxiliary B R) (b : B) : Finset Bool :=
  Finset.univ.filter (fun t => θ.2.1 b = true ∧
    θ.2.2 (net.row (canonicalEdge net θ.1 b t)) = net.label (canonicalEdge net θ.1 b t))

def markedOwnedColumnData (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) : OwnedColumnData B V where
  column := emb.columnVertex
  occupied := markedOccupied net θ
  row b t := emb.rowVertex (net.row (canonicalEdge net θ.1 b t))
  row_injective b _t _v _ _ h := canonicalEdge_row_injective net θ.1 b (emb.rowVertex.injective h)
  row_column_ne _b _t _ j v := emb.disjoint _ j v

open scoped PoissonReserve.WeightNumerals in
def markedAuxiliaryWeight (θ : MarkedAuxiliary B R) : ℝ :=
  injectionProductWeight θ.1 *
    productChoiceWeight (fun _p : B => fun z : Bool => if z then (3/4 : ℝ) else 1/4) θ.2.1 *
    productChoiceWeight (fun _r : R => fun _z : Bool => (1/2 : ℝ)) θ.2.2

end BlockSampler

section RescueSampler

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq R] [DecidableEq V]

def canonicalRequestKey (net : CompletePhysicalIncidence E B R) (u : B → InjectionState)
    (p : B × Bool) : R × Bool :=
  (net.row (canonicalEdge net u p.1 p.2), net.label (canonicalEdge net u p.1 p.2))

def markedRowAvailable (net : CompletePhysicalIncidence E B R) (u : B → InjectionState)
    (r : R) (side : Bool) : Bool :=
  decide (∃ p : B × Bool, canonicalRequestKey net u p = (r, side))

def markedRowOpened (net : CompletePhysicalIncidence E B R) (θ : MarkedAuxiliary B R)
    (r : R) (side : Bool) : Bool :=
  decide (∃ p : B × Bool, canonicalRequestKey net θ.1 p = (r, side) ∧ θ.2.1 p.1 = true)

def canonicalBankHit (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (u : B → InjectionState) (σ : BankState V) (p : B × Bool) : Prop :=
  bankPartner σ (emb.rowVertex (net.row (canonicalEdge net u p.1 p.2))) = emb.columnVertex p

instance (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (u : B → InjectionState) (σ : BankState V) (p : B × Bool) :
    Decidable (canonicalBankHit net emb u σ p) :=
  inferInstanceAs (Decidable (
    bankPartner σ (emb.rowVertex (net.row (canonicalEdge net u p.1 p.2))) = emb.columnVertex p))

def markedRowBank (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (r : R) (side : Bool) : Bool :=
  decide (∃ p : B × Bool, canonicalRequestKey net θ.1 p = (r, side) ∧ canonicalBankHit net emb θ.1 σ p)

def markedRowPlan (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (r : R) : RescueRowPlan :=
  rescueRowPlan (net.rowShared r) (markedRowAvailable net θ.1 r) (markedRowOpened net θ r)
    (markedRowBank net emb θ σ r) (θ.2.2 r)

def markedRowLabels (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (a : R → Bool) (r : R) : Option Bool :=
  rescueRowOutput (markedRowPlan net emb θ σ r) (a r)

def markedRescueOutput (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (a : R → Bool) : Finset E :=
  (Finset.univ.filter (fun p : B × Bool =>
    markedRowLabels net emb θ σ a (canonicalRequestKey net θ.1 p).1 = some (canonicalRequestKey net θ.1 p).2)).image
      (fun p => canonicalEdge net θ.1 p.1 p.2)

def markedRedirectionRowPlan (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (r : R) : RescueRowPlan :=
  rescueRowPlan false (markedRowAvailable net θ.1 r) (markedRowOpened net θ r)
    (markedRowBank net emb θ σ r) (θ.2.2 r)

def markedRedirectionRowLabels (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (a : R → Bool) (r : R) : Option Bool :=
  rescueRowOutput (markedRedirectionRowPlan net emb θ σ r) (a r)

def markedRedirectionOutput (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (a : R → Bool) : Finset E :=
  (Finset.univ.filter (fun p : B × Bool =>
    markedRedirectionRowLabels net emb θ σ a (canonicalRequestKey net θ.1 p).1 = some (canonicalRequestKey net θ.1 p).2)).image
      (fun p => canonicalEdge net θ.1 p.1 p.2)

end RescueSampler

instance rescueBankStateDecidableEq {V : Type*} : DecidableEq (BankState V) := Classical.decEq _

abbrev MarkedBankSample (B R V : Type*) := MarkedAuxiliary B R × BankState V

abbrev MarkedRescueSample (B R V : Type*) := MarkedBankSample B R V × (R → Bool)

section MarkedLaws

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

def markedJointWeight (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (x : MarkedBankSample B R V) : ℝ :=
  markedAuxiliaryWeight x.1 * markedBankWeight (markedOwnedColumnData net emb x.1) Finset.univ x.2

open scoped PoissonReserve.WeightNumerals in
def rescuePrivateClock (d t : ℝ) : ℝ := 1/3 + t/(6*d*R016.gainFactor d)

def rescueActivationRate (net : CompletePhysicalIncidence E B R) (d t : ℝ) (r : R) : ℝ :=
  if net.rowShared r then t else rescuePrivateClock d t

/-- The marked rescue law at time `t` (degree parameter `d`). -/
def markedPathWeight (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (d t : ℝ) (ω : MarkedRescueSample B R V) : ℝ :=
  markedJointWeight net emb ω.1 * clockBinaryWeight (rescueActivationRate net d t) ω.2

def markedPathOutput (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (ω : MarkedRescueSample B R V) : Finset E :=
  markedRescueOutput net emb ω.1.1 ω.1.2 ω.2

/-- The marked redirection law at intensity `h`. -/
def markedRedirectionWeight (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (h : ℝ) (ω : MarkedRescueSample B R V) : ℝ :=
  markedJointWeight net emb ω.1 * clockBinaryWeight (physicalRowRate net.toPhysicalIncidence h) ω.2

def markedRedirectionPathOutput (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (ω : MarkedRescueSample B R V) : Finset E :=
  markedRedirectionOutput net emb ω.1.1 ω.1.2 ω.2

end MarkedLaws

end PoissonReserve.R019

/-! ## The reserve interface and the statements of Paper 1 -/

namespace PoissonReserve.Paper1

section Interface

variable {ι Ω : Type*} [DecidableEq ι] [Fintype ι] [Fintype Ω]

/-- The intensity computed from the exact marginals of the law. -/
def lawIntensity (μ : Ω → ℝ) (M : Ω → Finset ι) (w : ι → ℝ) : ℝ :=
  ∑ e, marginalMass μ M e * w e

/-- `j! J_j(w) ≤ Λ(w)^j C_j(γ)` for all nonnegative weights and `j ≤ r`,
with zero coefficients above `r`. -/
structure FactorialReserve (μ : Ω → ℝ) (M : Ω → Finset ι) (γ : ℝ) (r : ℕ) : Prop where
  prob : probabilityWeights μ
  profile : ∀ w : ι → ℝ, (∀ e, 0 ≤ w e) → ∀ j ≤ r,
    (generatingPolynomial μ M w).coeff j ≤
      lawIntensity μ M w ^ j / (j.factorial : ℝ) * degreeProfile γ j
  vanish : ∀ w : ι → ℝ, ∀ j, r < j → (generatingPolynomial μ M w).coeff j = 0

/-- Probability of an event of the finite law. -/
def eventMass (μ : Ω → ℝ) (A : Ω → Prop) [DecidablePred A] : ℝ :=
  ∑ ω, if A ω then μ ω else 0

end Interface

section Marked

open R019

/-- The constant of Paper 1. -/
def paper1Target : ℝ := 18351 / 200000

/-- Reserve `g/s` for the rescue law, all networks, banks and times, with `s ∈ I`. -/
def RescueReserve.{u} (g : ℝ) (I : Set ℕ) : Prop :=
  ∀ (E B R V : Type u) [Fintype E] [Fintype B] [Fintype R] [Fintype V]
    [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V) (d : ℕ),
    Fintype.card V = d + 1 → 5 ≤ d → d % 2 = 1 → 1 ≤ Fintype.card B → Fintype.card B ∈ I →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      FactorialReserve (markedPathWeight net emb d t) (markedPathOutput net emb)
        (g / Fintype.card B) (2 * Fintype.card B)

/-- Reserve `g/s` for the redirection law. -/
def RedirectionReserve.{u} (g : ℝ) (I : Set ℕ) : Prop :=
  ∀ (E B R V : Type u) [Fintype E] [Fintype B] [Fintype R] [Fintype V]
    [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V) (d : ℕ),
    Fintype.card V = d + 1 → 5 ≤ d → d % 2 = 1 → 1 ≤ Fintype.card B → Fintype.card B ∈ I →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      FactorialReserve (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb)
        (g / Fintype.card B) (2 * Fintype.card B)

end Marked

universe u

/-! ### (1) Main theorem -/

/-- Paper 1: both marked laws have factorial reserve `γ/s`, `γ = 18351/200000`, up to rank `2s`,
for every complete network, `s ≥ 1` blocks, odd `d ≥ 5` and `t, h ∈ [0, 1]`. -/
theorem paper1_main :
    RescueReserve.{u} paper1Target Set.univ ∧ RedirectionReserve.{u} paper1Target Set.univ := by
  sorry

/-! ### (2) The optimal common constant -/

namespace WitnessP8Univ

/-- Constants `g` with reserve `g/s` for both marked laws, types in `Type u`. -/
def commonReserveConstantsUniv : Set ℝ :=
  {g | RescueReserve.{u} g Set.univ ∧ RedirectionReserve.{u} g Set.univ}

theorem redirectionReserve_le_ceiling_univ (g : ℝ) (I : Set ℕ) (h8 : 8 ∈ I)
    (hR : RedirectionReserve.{u} g I) : g ≤ 58/553 := by
  sorry

theorem optimal_common_constant_interval_univ :
    18351/200000 ≤ sSup commonReserveConstantsUniv.{u} ∧
      sSup commonReserveConstantsUniv.{u} ≤ 58/553 := by
  sorry

end WitnessP8Univ

/-! ### (3) `γ₂(V)` on every physical network -/

namespace Gamma2

open R019

section Physical

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

theorem physical_gamma2 (net : PhysicalIncidence E B R) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hs : 0 < Fintype.card B) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    2 * (generatingPolynomial (physicalWeight net h) (physicalOutput net) w).coeff 2 ≤
      (1 - (58/553) / (Fintype.card B : ℝ)) * (((3+h)/18) * (∑ e, w e)) ^ 2 := by
  sorry

end Physical

end Gamma2

/-! ### (4) Two banks (P9) -/

namespace TwoBanks

open Finset

/-- Edges: `(i, none)` is the private column of row `i`; `(i, some (b, c))` is column `c` of
bank `b`. -/
abbrev Edge (R C : Type*) := R × Option (Fin 2 × C)

/-- A sample: the row types and one injection per bank. -/
abbrev Sample (R C : Type*) := (R → Option (Fin 2)) × (Fin 2 → (R ↪ C))

section Law

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

/-- The edge used by row `i`. -/
def rowEdge (ω : Sample R C) (i : R) : Edge R C := (i, (ω.1 i).map fun b => (b, ω.2 b i))

theorem rowEdge_injective (ω : Sample R C) : Function.Injective (rowEdge ω) := by
  sorry

def rowEdgeEmb (ω : Sample R C) : R ↪ Edge R C := ⟨rowEdge ω, rowEdge_injective ω⟩

/-- The output matching: one edge per row. -/
def output (ω : Sample R C) : Finset (Edge R C) := univ.map (rowEdgeEmb ω)

/-- Admissible type probabilities, fixed before the activities. -/
def TypeLaw (p : R → Option (Fin 2) → ℝ) : Prop := (∀ i t, 0 ≤ p i t) ∧ ∀ i, ∑ t, p i t = 1

def typeMass (p : R → Option (Fin 2) → ℝ) (τ : R → Option (Fin 2)) : ℝ := ∏ i, p i (τ i)

variable (R C) in
/-- Mass of one injection. -/
def injMass : ℝ := ((Fintype.card C).descFactorial (Fintype.card R) : ℝ)⁻¹

/-- The two-bank law. -/
def weight (p : R → Option (Fin 2) → ℝ) (ω : Sample R C) : ℝ :=
  typeMass p ω.1 * ∏ _b : Fin 2, injMass R C

/-- Row masses: the private activity, or the bank activity averaged over the `d` columns. -/
def rowMass (a : Edge R C → ℝ) (i : R) : Option (Fin 2) → ℝ
  | none => a (i, none)
  | some b => (∑ c, a (i, some (b, c))) / Fintype.card C

/-- Bank factor `d^k/(d)_k`. -/
def bankRatio (d k : ℕ) : ℝ := (d : ℝ) ^ k / (d.descFactorial k : ℝ)

/-- `w_{i,t} = p_{i,t} m_i(t)`. -/
def typeWeight (p : R → Option (Fin 2) → ℝ) (a : Edge R C → ℝ) (i : R) (t : Option (Fin 2)) : ℝ :=
  p i t * rowMass a i t

/-- Activity share of the type `t`: `L_t = ∑_i w_{i,t}` (so `∑_t L_t = Λ`). -/
def typeShare (p : R → Option (Fin 2) → ℝ) (a : Edge R C → ℝ) (t : Option (Fin 2)) : ℝ :=
  ∑ i, typeWeight p a i t

/-- `γ₀ = (d - s)/(s (d - 1))`. -/
def uniformReserve (s d : ℕ) : ℝ := ((d : ℝ) - s) / ((s : ℝ) * ((d : ℝ) - 1))

theorem twoBank_rank_one {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hs : Fintype.card R = 1) (hd : 1 ≤ Fintype.card C) (γ : ℝ) :
    FactorialReserve (weight p : Sample R C → ℝ) output γ 1 := by
  sorry

theorem twoBank_uniform_reserve {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hs : 1 ≤ Fintype.card R) (hsd : Fintype.card R ≤ Fintype.card C) :
    FactorialReserve (weight p : Sample R C → ℝ) output
      (uniformReserve (Fintype.card R) (Fintype.card C)) (Fintype.card R) := by
  sorry

theorem twoBank_uniform_optimal {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hs : 2 ≤ Fintype.card R) (hsd : Fintype.card R ≤ Fintype.card C) (b₀ : Fin 2)
    (hpos : ∀ i, 0 < p i (some b₀)) {γ : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (h : FactorialReserve (weight p : Sample R C → ℝ) output γ r) :
    γ ≤ uniformReserve (Fintype.card R) (Fintype.card C) := by
  sorry

theorem twoBank_two_level {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hsd : Fintype.card R ≤ Fintype.card C) (a : Edge R C → ℝ) (ha : ∀ e, 0 ≤ a e)
    (j : ℕ) (hj2 : 2 ≤ j) (hjs : j ≤ Fintype.card R) :
    (generatingPolynomial (weight p) output a).coeff j ≤
      degreeProfile (1 / Fintype.card R) j / (j.factorial : ℝ) *
        (bankRatio (Fintype.card C) (j - 1) * lawIntensity (weight p) output a ^ j +
          (bankRatio (Fintype.card C) j - bankRatio (Fintype.card C) (j - 1)) *
            (typeShare p a (some 0) ^ j + typeShare p a (some 1) ^ j)) := by
  sorry

theorem twoBank_adaptive_reserve {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hs : 1 ≤ Fintype.card R) (hsd : Fintype.card R ≤ Fintype.card C)
    (α₁ α₂ : ℝ) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα : α₁ + α₂ ≤ 1)
    (h : ℝ) (hh : 0 ≤ h)
    (hmin : ∀ j, 2 ≤ j → j ≤ Fintype.card R →
      h * ∑ a ∈ range j, (a : ℝ) / (1 - a * uniformReserve (Fintype.card R) (Fintype.card C)) ≤
        ((j : ℝ) - 1) * (1 - α₁ ^ j - α₂ ^ j) / Fintype.card C)
    (a : Edge R C → ℝ) (ha : ∀ e, 0 ≤ a e)
    (h₁ : typeShare p a (some 0) = α₁ * lawIntensity (weight p) output a)
    (h₂ : typeShare p a (some 1) = α₂ * lawIntensity (weight p) output a) :
    ∀ j ≤ Fintype.card R, (generatingPolynomial (weight p) output a).coeff j ≤
      lawIntensity (weight p) output a ^ j / (j.factorial : ℝ) *
        degreeProfile (uniformReserve (Fintype.card R) (Fintype.card C) + h) j := by
  sorry

theorem twoBank_table_16_32 {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hR : Fintype.card R = 16) (hC : Fintype.card C = 32)
    (a : Edge R C → ℝ) (ha : ∀ e, 0 ≤ a e)
    (hshare : ∀ t, typeShare p a t = lawIntensity (weight p) output a / 3) :
    (∀ j ≤ 16, (generatingPolynomial (weight p) output a).coeff j ≤
      lawIntensity (weight p) output a ^ j / (j.factorial : ℝ) *
        degreeProfile ((34393 / 40000 : ℝ) / 16) j) ∧
    ∀ j, 16 < j → (generatingPolynomial (weight p) output a).coeff j = 0 := by
  sorry

theorem twoBank_table_48_96 {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hR : Fintype.card R = 48) (hC : Fintype.card C = 96)
    (a : Edge R C → ℝ) (ha : ∀ e, 0 ≤ a e)
    (hshare : ∀ t, typeShare p a t = lawIntensity (weight p) output a / 3) :
    (∀ j ≤ 48, (generatingPolynomial (weight p) output a).coeff j ≤
      lawIntensity (weight p) output a ^ j / (j.factorial : ℝ) *
        degreeProfile ((425919 / 500000 : ℝ) / 48) j) ∧
    ∀ j, 48 < j → (generatingPolynomial (weight p) output a).coeff j = 0 := by
  sorry

end Law

end TwoBanks

/-! ### (5) Examples P10–P12 (every network with 48 blocks and 192 bank vertices) -/

section Stages

variable {Ω S : Type*} [Fintype Ω]

variable (κ : ℕ → S → Ω → ℝ) (next : ℕ → S → Ω → S) (L : ℕ → S → Ω → ℕ)

/-- Joint weight of a trajectory of `m` stages started at stage `i` in state `s`. -/
def pathWeight : (m : ℕ) → ℕ → S → (Fin m → Ω) → ℝ
  | 0, _, _, _ => 1
  | m + 1, i, s, ω => κ i s (ω 0) * pathWeight m (i + 1) (next i s (ω 0)) (Fin.tail ω)

/-- Total load along a trajectory, counting every occurrence. -/
def pathLoad : (m : ℕ) → ℕ → S → (Fin m → Ω) → ℕ
  | 0, _, _, _ => 0
  | m + 1, i, s, ω => L i s (ω 0) + pathLoad m (i + 1) (next i s (ω 0)) (Fin.tail ω)

end Stages

open R019


section Cycle

variable {E B R V : Type u} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

open scoped PoissonReserve.WeightNumerals in
/-- Costs 1 on `F₁`, 2 on `F₂`, 0 elsewhere. -/
def twoLevelCost (F₁ F₂ : Finset E) (e : E) : ℝ :=
  if e ∈ F₁ then 1 else if e ∈ F₂ then 2 else 0

theorem overload_example_unconditional (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hB : Fintype.card B = 48) (hV : Fintype.card V = 192)
    (F : Finset E) (hF : F.card = 48) :
    eventMass (markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
      (fun ω => 26 ≤ (markedPathOutput net emb ω ∩ F).card) < 195248083 / 10 ^ 12 := by
  sorry

theorem overload_example_above_rank (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hB : Fintype.card B = 48) (hV : Fintype.card V = 192)
    (F : Finset E) (k : ℕ) (hk : 96 < k) :
    eventMass (markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
      (fun ω => k ≤ (markedPathOutput net emb ω ∩ F).card) = 0 := by
  sorry

theorem composition_example_common_rate (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hB : Fintype.card B = 48) (hV : Fintype.card V = 192)
    (F : ℕ → Finset E) (hF : ∀ i, (F i).card = 48) :
    eventMass (pathWeight (fun _ _ => markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
        (fun _ _ _ => ()) 2 0 ())
      (fun ω => 52 ≤ pathLoad (fun _ _ _ => ())
        (fun i _ ω => (markedPathOutput net emb ω ∩ F i).card) 2 0 () ω) < 6005924 / 10 ^ 14 := by
  sorry

theorem composition_example_integer (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hB : Fintype.card B = 48) (hV : Fintype.card V = 192)
    (F : ℕ → Finset E) (hF : ∀ i, (F i).card = 48) :
    eventMass (pathWeight (fun _ _ => markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
        (fun _ _ _ => ()) 2 0 ())
      (fun ω => 52 ≤ pathLoad (fun _ _ _ => ())
        (fun i _ ω => (markedPathOutput net emb ω ∩ F i).card) 2 0 () ω) < 6010737 / 10 ^ 14 := by
  sorry

theorem weighted_example (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hB : Fintype.card B = 48) (hV : Fintype.card V = 192)
    (F₁ F₂ : Finset E) (hdisj : Disjoint F₁ F₂) (h₁ : F₁.card = 24) (h₂ : F₂.card = 24) :
    eventMass (markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
      (fun ω => 42 ≤ ∑ e ∈ markedPathOutput net emb ω, twoLevelCost F₁ F₂ e) <
        160249 / 10 ^ 9 := by
  sorry

theorem weighted_example_binomial (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hB : Fintype.card B = 48) (hV : Fintype.card V = 192)
    (F₁ F₂ : Finset E) (hdisj : Disjoint F₁ F₂) (h₁ : F₁.card = 24) (h₂ : F₂.card = 24) :
    eventMass (markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
      (fun ω => 42 ≤ ∑ e ∈ markedPathOutput net emb ω, twoLevelCost F₁ F₂ e) < 9 / 50000 := by
  sorry

end Cycle

/-! ### Non-vacuity of (5)

The network and bank cardinalities in the load examples are realized by a cycle of 48 blocks.
Stated existentially so that the concrete cycle (whose definitions contain tactic proofs) need not
be copied here. -/
theorem exists_network_48_192 :
    ∃ (E B R V : Type) (_ : Fintype E) (_ : Fintype B) (_ : Fintype R) (_ : Fintype V)
      (_ : CompletePhysicalIncidence E B R) (_ : PhysicalVertexEmbedding B R V),
      Fintype.card B = 48 ∧ Fintype.card V = 192 := by
  sorry


section SharpTwoBlock

noncomputable def twoBlockOptimalReserve : ℝ := 22425197419 / 365142833064

/-- The rescue reserve for two blocks and bank parameter seven (R025). -/
def Rescue27 (g : ℝ) : Prop :=
  ∀ (E B R V : Type u) [Fintype E] [Fintype B] [Fintype R] [Fintype V]
    [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V),
    Fintype.card V = 7 + 1 → Fintype.card B = 2 →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      FactorialReserve (markedPathWeight net emb 7 t) (markedPathOutput net emb)
        (g / Fintype.card B) (2 * Fintype.card B)

/-- The redirection reserve for two blocks and bank parameter seven (R025). -/
def Redirection27 (g : ℝ) : Prop :=
  ∀ (E B R V : Type u) [Fintype E] [Fintype B] [Fintype R] [Fintype V]
    [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V),
    Fintype.card V = 7 + 1 → Fintype.card B = 2 →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      FactorialReserve (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb)
        (g / Fintype.card B) (2 * Fintype.card B)

theorem rescue27_exact_reserve : Rescue27.{u} (2 * twoBlockOptimalReserve) := by
  sorry

theorem redirection27_exact_reserve : Redirection27.{u} (2 * twoBlockOptimalReserve) := by
  sorry

theorem twoBlockOptimalReserve_isGreatest :
    IsGreatest {γ : ℝ | Rescue27.{0} (2 * γ) ∧ Redirection27.{0} (2 * γ)} twoBlockOptimalReserve := by
  sorry

end SharpTwoBlock

end PoissonReserve.Paper1
