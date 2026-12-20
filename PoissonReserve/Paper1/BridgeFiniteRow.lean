module

public import PoissonReserve.Paper1.BridgeFiniteRoute
public import PoissonReserve.RedirectionOptimizedEndpoint

/-!
# P6: one finite bridge row `(s, d, j)` from a time-split certificate

A route `(kind, root, P)` is the original profile (`kind = 0`), the warm ray profile
(`kind = 1`, with the size's ray certificate) or a cold window (`kind = 2, 3, 4`: `linesT95`,
`linesT97`, `linesT98`), each with the root `root` at depth `0`, and the number `P` (`P / S` caps
the cost).  `routeChain` checks the reserve chain, `routeTime` that the route applies at the
auxiliary time.  `route_aux` gives the auxiliary bound `(S/P) C_j(g/s)`.

A row certificate splits `[0, 1]` into pieces `[lo, hi]`; on each the cost is at most `P/S` of its
route (`costOk`, monotonicity of every factor), and the route applies at `u(lo)`, the largest
auxiliary time of the piece.  `finite_row` gives both bridge obligations of the row.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1.RayCert
open Round PoissonReserve.Paper1 R019 R018 R020

/-- `pw` read only at degree `j`. -/
def pwOf (j P : ℕ) : List ℕ := List.replicate (j - 2) 0 ++ [P]

theorem pwOf_getD (j P : ℕ) : (pwOf j P).getD (j - 2) 0 = P := by
  simp [pwOf, List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem pwOf_length (j P : ℕ) : (pwOf j P).length = j - 2 + 1 := by simp [pwOf]

def coldList : ℕ → List (ℕ × PriceR ℤ)
  | 0 => Prices.linesT95
  | 1 => Prices.linesT97
  | _ => Prices.linesT98

def coldH : ℕ → ℚ
  | 0 => 19 / 20
  | 1 => 97 / 100
  | _ => 49 / 50

def routeChain (s j : ℕ) (wcert ccert : List (List (List ℕ))) : ℕ × ℕ × ℕ → Bool
  | (0, i, P) => decide (0 < P) && kLoop (kfOR (rootPair s i) s) s (2 * s) (pwOf j P) 0 SC SC
  | (1, i, P) => decide (0 < P) && rowsOkR Prices.linesOne (pwOf j P) s (rootPair s i) 0 wcert
  | (k + 2, i, P) => decide (0 < P) && decide (k ≤ 2) &&
      rowsOkR (coldList k) (pwOf j P) s (rootPair s i) 0 ccert

def routeTime : ℕ × ℕ × ℕ → ℚ → Bool
  | (0, i, _), u => rootTime true i u
  | (1, i, _), u => rootTime false i u
  | (k + 2, i, _), u => rootTime false i u && decide (u ≤ coldH k)

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

theorem cold_cap (k : ℕ) (hk : k ≤ 2) (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h)
    (hh : h ≤ coldH k) : ∀ L ∈ coldList k, ∀ (A : Finset E) (K : ℝ), 0 < K →
      lineValue net (L.2.real L.1) A ≤ K → Capacity (topologyArray net (blockMu false net) h) A K := by
  intro L hL A K hK hl
  interval_cases k
  · exact capacity_linesT95 net h h0 (by simpa [coldH] using hh) L hL A K hK hl
  · exact capacity_linesT97 net h h0 (by simpa [coldH] using hh) L hL A K hK hl
  · exact capacity_linesT98 net h h0 (by simpa [coldH] using hh) L hL A K hK hl

/-- From `x^j Π ≤ C` with `x^j = P/S` to `Π ≤ (S/P) C`. -/
theorem conv_P (P : ℕ) (hP : 0 < P) (j : ℕ) (hj : j ≠ 0) (C : ℝ) :
    let x : ℝ := ((P : ℝ) / SC) ^ ((j : ℝ)⁻¹)
    (0 ≤ x ∧ Up SC (x ^ j) P) ∧ ∀ Pr : ℝ, x ^ j * Pr ≤ C → Pr ≤ (SC : ℝ) / P * C := by
  intro x
  have hS : (0 : ℝ) < SC := by unfold SC; positivity
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hxj : x ^ j = (P : ℝ) / SC := Real.rpow_inv_natCast_pow (by positivity) hj
  refine ⟨⟨by positivity, by unfold Up; rw [hxj]⟩, fun Pr h => ?_⟩
  rw [hxj] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hP']
  rw [div_mul_eq_mul_div, div_le_iff₀ hS] at h
  linarith

/-- **An accepted route gives an auxiliary bound** at every time `u ≤ uq` of the route. -/
theorem route_aux {R : Type*} [Fintype R] [DecidableEq R] (net : PhysicalIncidence E B R)
    (s : ℕ) (hs : 0 < s) (hB : Fintype.card B = s) (j : ℕ) (hj2 : 2 ≤ j) (hjs : j ≤ 2 * s)
    (wcert ccert : List (List (List ℕ))) (rt : ℕ × ℕ × ℕ)
    (hc : routeChain s j wcert ccert rt = true) (uq : ℚ) (ht : routeTime rt uq = true)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (huq : u ≤ uq) :
    0 < rt.2.2 ∧ AuxiliaryBound net u j
      ((SC : ℝ) / rt.2.2 * degreeProfile ((1147 / 12500 : ℝ) / s) j) := by
  obtain ⟨k, i, P⟩ := rt
  have hP : 0 < P := by
    rcases k with _ | _ | k <;> simp only [routeChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    · exact hc.1
    · exact hc.1
    · exact hc.1.1
  have hD := degreeProfile_gam_nonneg s j hs hjs
  obtain ⟨⟨hx0, hx⟩, hconv⟩ := conv_P P hP j (by omega) (degreeProfile ((1147 / 12500 : ℝ) / s) j)
  set x : ℝ := ((P : ℝ) / SC) ^ ((j : ℝ)⁻¹)
  have hU : 0 ≤ (SC : ℝ) / P * degreeProfile ((1147 / 12500 : ℝ) / s) j := by
    have : (0 : ℝ) < SC := by unfold SC; positivity
    positivity
  have hpw := pwOf_getD j P
  have hlen := pwOf_length j P
  refine ⟨hP, ?_⟩
  apply auxiliary_of_capacities_small net u hu0 j (by omega) _ hU
  intro S hS hjS
  have hE : j ≤ Fintype.card S := by simpa using hjS
  rcases k with _ | _ | k
  · -- original profile
    simp only [routeChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [routeTime] at ht
    obtain ⟨hk, hres⟩ := reserve_of_kLoop (kfOR (rootPair s i) s) s (2 * s) (pwOf j P) hc.2 hs j
      hj2 hjs hjs (by omega) (by rw [hpw]; omega) x hx0 (by rw [hpw]; exact hx)
    refine ⟨_, _, selective_majorant (o := true) _ u hu0 hu1, ?_, ?_, hconv _ hres⟩
    · intro a ha
      obtain ⟨k1, k2⟩ := hk a ha
      have : (0 : ℝ) < (kfOR (rootPair s i) s a).2 := by exact_mod_cast k1
      rw [le_div_iff₀ this, one_mul]; exact_mod_cast k2
    · intro A hA
      exact orig_capacityR (restrictIncidence net S hS) s hB u hu0 hu1 _
        (rootPair_cap (restrictIncidence net S hS) s hB true i uq ht u hu0 hu1 huq) A
        (hk A.card hA)
  · -- warm profile
    simp only [routeChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [routeTime] at ht
    obtain ⟨K, hK, hcap, hres⟩ := warm_reserveR Prices.linesOne (restrictIncidence net S hS) u
      (fun L hL A K hK hl => capacity_linesOne _ u hu0 hu1 L hL A K hK hl) (rootPair s i)
      (rootPair_cap (restrictIncidence net S hS) s hB false i uq ht u hu0 hu1 huq)
      (pwOf j P) s hs wcert hc.2 j hj2 hjs (by omega) (by rw [hpw]; omega) x hx0
      (by rw [hpw]; exact hx) hB hE
    exact ⟨_, K, selective_majorant (o := false) _ u hu0 hu1, hK, hcap, hconv _ hres⟩
  · -- cold window
    simp only [routeChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [routeTime, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨-, hk2⟩, hrows⟩ := hc
    have hh : u ≤ coldH k := huq.trans (by exact_mod_cast ht.2)
    obtain ⟨K, hK, hcap, hres⟩ := warm_reserveR (coldList k) (restrictIncidence net S hS) u
      (cold_cap k hk2 _ u hu0 hh) (rootPair s i)
      (rootPair_cap (restrictIncidence net S hS) s hB false i uq ht.1 u hu0 hu1 huq)
      (pwOf j P) s hs ccert hrows j hj2 hjs (by omega) (by rw [hpw]; omega) x hx0
      (by rw [hpw]; exact hx) hB hE
    exact ⟨_, K, selective_majorant (o := false) _ u hu0 hu1, hK, hcap, hconv _ hres⟩

/-! ## Time pieces -/

def piecesOk (d j : ℕ) (routes : List (ℕ × ℕ × ℕ)) : ℚ → List (ℚ × ℚ × ℕ) → Bool
  | cur, [] => decide (1 ≤ cur)
  | cur, (lo, hi, i) :: rest =>
    decide (lo ≤ cur) && decide (0 ≤ lo) &&
      (match routes[i]? with
        | some rt => costOk SC d j lo hi rt.2.2 && routeTime rt (uQ d j lo)
        | none => false) && piecesOk d j routes hi rest

theorem piecesOk_cover (d j : ℕ) (routes : List (ℕ × ℕ × ℕ)) :
    ∀ (ps : List (ℚ × ℚ × ℕ)) (cur : ℚ), piecesOk d j routes cur ps = true →
      ∀ t : ℝ, ((cur : ℝ) < t ∨ ((cur : ℝ) ≤ t ∧ ps ≠ [])) → t ≤ 1 → ∃ lo hi : ℚ, ∃ rt ∈ routes, 0 ≤ lo ∧ (lo : ℝ) ≤ t ∧
        t ≤ hi ∧ costOk SC d j lo hi rt.2.2 = true ∧ routeTime rt (uQ d j lo) = true
  | [], cur, h, t, ht, ht1 => by
    simp only [piecesOk, decide_eq_true_eq] at h
    have : (1 : ℝ) ≤ cur := by exact_mod_cast h
    rcases ht with ht | ⟨-, hne⟩
    · linarith
    · exact absurd rfl hne
  | (lo, hi, i) :: rest, cur, h, t, ht', ht1 => by
    have ht : (cur : ℝ) ≤ t := by rcases ht' with h | h; exacts [h.le, h.1]
    simp only [piecesOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hlc, hlo⟩, hm⟩, hrest⟩ := h
    by_cases hth : t ≤ hi
    · cases hr : routes[i]? with
      | none => rw [hr] at hm; simp at hm
      | some rt =>
        rw [hr] at hm
        simp only [Bool.and_eq_true] at hm
        refine ⟨lo, hi, rt, List.mem_of_getElem? hr, hlo, ?_, hth, hm.1, hm.2⟩
        exact (show (lo : ℝ) ≤ cur by exact_mod_cast hlc).trans ht
    · exact piecesOk_cover d j routes rest hi hrest t (Or.inl (not_le.1 hth)) ht1

def finRowOk (s d j : ℕ) (wcert ccert : List (List (List ℕ))) (routes : List (ℕ × ℕ × ℕ))
    (ps : List (ℚ × ℚ × ℕ)) : Bool :=
  decide (0 < s) && decide (5 ≤ d) && decide (2 ≤ j) && decide (j ≤ 2 * s) &&
    decide (2 * j ≤ d + 1) && routes.all (routeChain s j wcert ccert) && piecesOk d j routes 0 ps

/-- **One finite bridge row**: both bridge obligations at `(s, d, j)`. -/
theorem finite_row (s d j : ℕ) (wcert ccert : List (List (List ℕ))) (routes : List (ℕ × ℕ × ℕ))
    (ps : List (ℚ × ℚ × ℕ)) (hok : finRowOk s d j wcert ccert routes ps = true)
    {R : Type*} [Fintype R] [DecidableEq R] (net : PhysicalIncidence E B R)
    (hB : Fintype.card B = s) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ U : ℝ, AuxiliaryBound net (rescueRefinedTime d j t) j U ∧
      gateAwareCost d j t * U ≤ degreeProfile ((1147 / 12500 : ℝ) / Fintype.card B) j) ∧
    (∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∃ U : ℝ, 0 ≤ U ∧ AuxiliaryBound net (h * repairEta d j) j U ∧
      gateAwareCost d j 0 * U ≤ degreeProfile ((1147 / 12500 : ℝ) / Fintype.card B) j) := by
  simp only [finRowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hs, hd⟩, hj2⟩, hjs⟩, hph⟩, hroutes⟩, hps⟩ := hok
  have hdR : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hJ : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  have hD := degreeProfile_gam_nonneg s j hs hjs
  have hS : (0 : ℝ) < SC := by unfold SC; positivity
  have hne : ps ≠ [] := by
    rintro rfl; simp only [piecesOk, decide_eq_true_eq] at hps; norm_num at hps
  rw [hB]
  -- the common step: a piece containing `t` and an auxiliary time below `u(lo)`
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ≤ rescueRefinedTime d j t →
      ∃ U : ℝ, 0 ≤ U ∧ AuxiliaryBound net u j U ∧
        gateAwareCost d j t * U ≤ degreeProfile ((1147 / 12500 : ℝ) / s) j := by
    intro t ht0 ht1 u hu0 hu1 hut
    obtain ⟨lo, hi, rt, hrt, hlo, hlt, hth, hcost, htime⟩ :=
      piecesOk_cover d j routes ps 0 hps t (Or.inr ⟨by simpa using ht0, hne⟩) ht1
    have hlo' : (0 : ℝ) ≤ lo := by exact_mod_cast hlo
    have huq : u ≤ (uQ d j lo : ℝ) := by
      rw [uQ_cast]; exact hut.trans (rescueRefinedTime_le_lo d j hdR hj2 hlo' hlt)
    obtain ⟨hP, haux⟩ := route_aux net s hs hB j hj2 hjs wcert ccert rt (hroutes rt hrt) _ htime
      u hu0 hu1 huq
    have hP' : (0 : ℝ) < rt.2.2 := by exact_mod_cast hP
    have hc := cost_le_of_costOk SC d j (by unfold SC; positivity) hd hj2 hph lo hi rt.2.2 hcost
      t hlo' hlt hth
    refine ⟨_, by positivity, haux, ?_⟩
    calc gateAwareCost d j t * ((SC : ℝ) / rt.2.2 * degreeProfile ((1147 / 12500 : ℝ) / s) j)
        ≤ (rt.2.2 : ℝ) / SC * ((SC : ℝ) / rt.2.2 * degreeProfile ((1147 / 12500 : ℝ) / s) j) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = degreeProfile ((1147 / 12500 : ℝ) / s) j := by field_simp
  refine ⟨fun t ht0 ht1 => ?_, fun h h0 h1 => ?_⟩
  · obtain ⟨⟨hu0, hu1⟩, -, hη⟩ := auxiliary_times d j t hdR hJ ht0 ht1
    obtain ⟨U, -, haux, hle⟩ := key t ht0 ht1 _ hu0 (hu1.trans hη) le_rfl
    exact ⟨U, haux, hle⟩
  · obtain ⟨-, ⟨hu0, hu1⟩, hη⟩ := auxiliary_times d j h hdR hJ h0 h1
    exact key 0 le_rfl zero_le_one _ hu0 (hu1.trans hη)
      (by rw [← repairEta_eq_rescue_time_zero]; exact hu1)

end PoissonReserve.Paper1.RayCert
