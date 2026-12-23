/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Optimal factorial reserve for the marked laws on two blocks

The bank has eight vertices, so the bank parameter is seven. Both the rescue and redirection
laws admit the reserve through rank four. The greatest common reserve in Type 0 is
22425197419 / 365142833064. The lower bounds are stated in every universe.

The challenge imports Mathlib. It states the finite law, the reserve property and the
supporting injectivity lemma used to define the owner data.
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

open R019

universe u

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
