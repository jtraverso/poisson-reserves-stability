module

public import PoissonReserve.Paper1.ColdCert
public import PoissonReserve.Paper1.SupportObligation
public import PoissonReserve.Paper1.PriceCapacities

/-!
# The cold window: auxiliary times `u ≤ 49/50`

Every cell of `coldCert` carries a capacity line coming from a certified price without density
terms and without private credit (window `1` or `49/50`). With no credit (`β = α = 0`) the
credit states are plain capacities, and `cert_sound` gives the reserve at `18351/200000` for
every network with `s ≥ 48`, every degree and every auxiliary time `u ≤ 49/50`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

/-- A certified price that gives the capacity line of a cell. -/
def priceMatch (q : ℕ × PriceR ℤ) (cl : Cell) : Bool :=
  decide (q.2.qh = 0) && decide (q.2.vB = 0) && decide (q.2.t = 0) && decide (0 ≤ q.2.w) &&
  decide (cl.α = ((q.2.d + 2 * q.2.w : ℤ) : ℚ) / ((q.1 : ℚ) ^ 2)) &&
  decide (cl.β = ((q.2.u - q.2.w : ℤ) : ℚ) / ((q.1 : ℚ) ^ 2))

def coldPriced : Bool :=
  coldCert.cells.all fun cl =>
    Prices.linesOne.any (priceMatch · cl) || Prices.linesT98.any (priceMatch · cl)

theorem coldPriced_ok : coldPriced = true := by decide +kernel

theorem coldBonus_zero :
    coldCert.pieces.all (fun pc => decide (pc.A0 = 0 ∧ pc.A1 = 0 ∧ pc.B0 = 0 ∧ pc.B1 = 0)) =
      true := by decide +kernel

theorem cellsFrom_mem_ok (ok : Cell → Bool) :
    ∀ (cs : List Cell) (s : ℚ), cellsFrom ok s cs = true → ∀ c ∈ cs, ok c = true
  | [], s, h => by simp [cellsFrom] at h
  | [c], s, h => by
    simp only [cellsFrom, Bool.and_eq_true] at h
    intro e he; simp at he; rw [he]; exact h.2
  | c :: c' :: rest, s, h => by
    simp only [cellsFrom, Bool.and_eq_true] at h
    intro e he
    rcases List.mem_cons.1 he with he | he
    · rw [he]; exact h.1.2
    · exact cellsFrom_mem_ok ok (c' :: rest) c.h h.2 e he

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

theorem lineValue_of_match (net : RedirectionIncidence E B) (q : ℕ × PriceR ℤ) (cl : Cell)
    (hm : priceMatch q cl = true) (A : Finset E) (hs : 0 < (Fintype.card B : ℝ)) :
    lineValue net (q.2.real q.1) A ≤
      (Fintype.card B : ℝ) * (cl.α + cl.β * (A.card / (Fintype.card B : ℝ))) := by
  simp only [priceMatch, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨⟨⟨⟨hqh, hvB⟩, ht⟩, hw⟩, hα⟩, hβ⟩ := hm
  have hdom := (support_domain net).2.2.1
  have hE : (Fintype.card E : ℝ) ≤ 2 * Fintype.card B := by exact_mod_cast hdom
  have hα' : (cl.α : ℝ) = ((q.2.d : ℝ) + 2 * q.2.w) / (q.1 : ℝ) ^ 2 := by
    rw [hα]; push_cast; ring
  have hβ' : (cl.β : ℝ) = ((q.2.u : ℝ) - q.2.w) / (q.1 : ℝ) ^ 2 := by
    rw [hβ]; push_cast; ring
  have hw' : (0 : ℝ) ≤ (q.2.w : ℝ) / (q.1 : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ q.2.w := by exact_mod_cast hw
    positivity
  unfold lineValue PriceR.real
  simp only [hqh, hvB, ht, Int.cast_zero, zero_div, zero_mul, add_zero, sub_zero]
  rw [hα', hβ']
  set D2 : ℝ := (q.1 : ℝ) ^ 2
  set sB : ℝ := (Fintype.card B : ℝ)
  have e : sB * (((q.2.d : ℝ) + 2 * q.2.w) / D2 + ((q.2.u : ℝ) - q.2.w) / D2 * (A.card / sB)) =
      sB * ((q.2.d : ℝ) / D2) + 2 * sB * ((q.2.w : ℝ) / D2) +
        ((q.2.u : ℝ) / D2 - (q.2.w : ℝ) / D2) * A.card := by
    field_simp
  rw [e]
  have h2 := mul_le_mul_of_nonneg_left hE hw'
  nlinarith [h2]

/-- A cold cell gives a capacity at every auxiliary time `u ≤ 49/50`. -/
theorem cold_capacity (net : RedirectionIncidence E B) (cl : Cell) (hcl : cl ∈ coldCert.cells)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 49 / 50) (A : Finset E) (K : ℝ) (hK0 : 0 < K)
    (hs : 0 < (Fintype.card B : ℝ))
    (hK : (Fintype.card B : ℝ) * (cl.α + cl.β * (A.card / (Fintype.card B : ℝ))) ≤ K) :
    Capacity (topologyArray net (blockMu false net) u) A K := by
  have hp := coldPriced_ok
  simp only [coldPriced, List.all_eq_true, Bool.or_eq_true, List.any_eq_true] at hp
  rcases hp cl hcl with ⟨q, hq, hm⟩ | ⟨q, hq, hm⟩
  · exact capacity_linesOne net u hu0 (by linarith) q hq A K hK0
      ((lineValue_of_match net q cl hm A hs).trans hK)
  · exact capacity_linesT98 net u hu0 hu1 q hq A K hK0
      ((lineValue_of_match net q cl hm A hs).trans hK)

theorem coldCert_g : ((coldCert.g : ℚ) : ℝ) = paper1Target := by
  simp only [coldCert, paper1Target]; push_cast; norm_num

/-- **The cold window.** -/
theorem cold_window (net : RedirectionIncidence E B) (d j : ℕ) (hs : 48 ≤ Fintype.card B)
    (hds : 7 * Fintype.card B ≤ 2 * d + 2) (hj : 2 ≤ j) (hjs : j ≤ 2 * Fintype.card B)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 49 / 50) :
    ∃ (P : Finset E) (K β α : ℕ → ℝ),
      (∀ a, a + 2 ≤ j → 1 ≤ K a) ∧ β (j - 1) = 0 ∧ α (j - 1) = 0 ∧
      (∀ A : Finset E, A.card + 2 ≤ j →
        CreditStateC (topologyArray net (blockMu false net) u) P K β α j A) ∧
      ((1 - bankLoss d j) ^ j)⁻¹ * (uniformProduct K j 0 * Real.exp (-α 0)) ≤
        degreeProfile (paper1Target / Fintype.card B) j := by
  set s : ℝ := (Fintype.card B : ℝ) with hsdef
  have hs48 : (48 : ℝ) ≤ s := by rw [hsdef]; exact_mod_cast hs
  have hs0 : 0 < s := by linarith
  have hok := coldCert_ok
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at hok
  obtain ⟨-, -, -, -, -, -, -, -, -, hcells, -⟩ := hok
  have hgood := cellsFrom_mem_ok _ coldCert.cells 0 hcells
  have hcov := cellsFrom_cover _ (fun c h => cellGood_lt h) coldCert.cells 0 hcells
  have hex : ∀ a : ℕ, ∃ cl ∈ coldCert.cells,
      (cl.l : ℝ) ≤ min ((a : ℝ) / s) 2 ∧ min ((a : ℝ) / s) 2 ≤ cl.h := by
    intro a
    obtain ⟨c, hc, -, h1, h2⟩ := hcov (min ((a : ℝ) / s) 2)
      (by push_cast; exact le_min (by positivity) (by norm_num)) (min_le_right _ _)
    exact ⟨c, hc, h1, h2⟩
  choose cl hclm hcl using hex
  set K : ℕ → ℝ := fun a => s * ((cl a).α + (cl a).β * ((a : ℝ) / s)) with hKdef
  have hz : ∀ a, a + 2 ≤ j → (a : ℝ) / s ≤ 2 - 2 / s ∧ min ((a : ℝ) / s) 2 = (a : ℝ) / s := by
    intro a ha
    have h1 : (a : ℝ) + 2 ≤ 2 * s := by
      have : (a : ℝ) + 2 ≤ j := by exact_mod_cast ha
      have : (j : ℝ) ≤ 2 * s := by rw [hsdef]; exact_mod_cast hjs
      linarith
    have h2 : (a : ℝ) / s ≤ 2 - 2 / s := by
      rw [div_le_iff₀ hs0, sub_mul, div_mul_cancel₀ _ hs0.ne']; linarith
    have h3 : 2 / s > 0 := by positivity
    exact ⟨h2, min_eq_left (by linarith)⟩
  have hcl' : ∀ a, a + 2 ≤ j → ((cl a).l : ℝ) ≤ (a : ℝ) / s ∧ (a : ℝ) / s ≤ (cl a).h := by
    intro a ha
    have := hcl a
    rw [(hz a ha).2] at this
    exact this
  have hK1 : ∀ a, a + 2 ≤ j → 1 < K a := by
    intro a ha
    exact (cellGood_sound (hgood _ (hclm a)) _ (hcl' a ha).1 (hcl' a ha).2).2.1 s
      (by simp only [coldCert]; push_cast; linarith) (by simp only [coldCert]; norm_num)
      (hz a ha).1
  have hcap : ∀ A : Finset E, A.card + 2 ≤ j →
      Capacity (topologyArray net (blockMu false net) u) A (K A.card) := fun A hA =>
    cold_capacity net (cl A.card) (hclm _) u hu0 hu1 A (K A.card) (by linarith [hK1 _ hA]) hs0
      le_rfl
  refine ⟨∅, K, fun _ => 0, fun _ => 0, fun a ha => (hK1 a ha).le, rfl, rfl, ?_, ?_⟩
  · intro A hA
    refine ⟨hK1 _ hA, le_rfl, K A.card, K A.card, 0, fun _ => 0, by linarith [hK1 _ hA],
      hcap A hA, le_rfl, zero_le_one, fun _ => le_rfl, ?_, hK1 _ hA, le_rfl, by simp, by simp,
      by simp [curvedGain]⟩
    intro e _
    simp [privInd]
  · -- the scalar inequality from the certificate
    have hj1 : 1 ≤ j - 1 := by omega
    have hjn : j - 1 + 1 = j := by omega
    have hnR : ((j - 1 : ℕ) : ℝ) + 1 ≤ 2 * s := by
      have h1 : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast hjn
      rw [h1, hsdef]; exact_mod_cast hjs
    have hbl := bankLoss_reader 48 s d j (by norm_num) hs48
      (by rw [hsdef]; exact_mod_cast hds) (by omega)
    simp only at hbl
    have hblank : 0 ≤ bankLoss d j := by
      unfold bankLoss
      have : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
      have hd : (0 : ℝ) < d := by
        have : (7 : ℝ) * s ≤ 2 * d + 2 := by rw [hsdef]; exact_mod_cast hds
        linarith
      have : 0 ≤ 115 / 72 * ((j : ℝ) - 1) + 10 / 9 := by nlinarith
      positivity
    have hcast : (((j - 1 : ℕ) : ℝ)) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hA : bankLoss d j ≤ (1 / s) ^ 2 *
        ((coldCert.u0 : ℝ) + coldCert.u1 * (((j - 1 : ℕ) : ℝ) / s)) := by
      rw [hcast]
      have e0 : ((coldCert.u0 : ℚ) : ℝ) = (197 / 528) / ((7 * 48 - 2) / (2 * 48)) ^ 2 +
          (10 / 9) / (48 * ((7 * 48 - 2) / (2 * 48)) ^ 3) := by
        simp only [coldCert]; push_cast; norm_num
      have e1 : ((coldCert.u1 : ℚ) : ℝ) = (115 / 72) / ((7 * 48 - 2) / (2 * 48)) ^ 3 := by
        simp only [coldCert]; push_cast; norm_num
      rw [e0, e1]; linarith
    have hsound := cert_sound coldCert coldCert_ok s (by simp only [coldCert]; push_cast; linarith)
      (j - 1) hj1 hnR K
      (fun a ha => ⟨(hK1 a (by omega)).le, cl a, hclm a, (hcl' a (by omega)).1,
        (hcl' a (by omega)).2, le_rfl⟩)
      0 (fun pc hpc _ _ => by
        have hz0 := coldBonus_zero
        simp only [List.all_eq_true, decide_eq_true_eq] at hz0
        obtain ⟨h0, h1, h2, h3⟩ := hz0 pc hpc
        rw [h0, h1, h2, h3]; simp)
      (bankLoss d j) hblank hA
    rw [hjn, coldCert_g] at hsound
    simpa using hsound

end PoissonReserve.Paper1
