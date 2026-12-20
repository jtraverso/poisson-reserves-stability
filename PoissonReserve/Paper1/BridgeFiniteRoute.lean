module

public import PoissonReserve.Paper1.BridgeRayAssembly
public import PoissonReserve.Paper1.BridgeFiniteCost
public import PoissonReserve.Paper1.BridgePrices.Root00
public import PoissonReserve.Paper1.BridgePrices.Root01
public import PoissonReserve.Paper1.BridgePrices.Root02
public import PoissonReserve.Paper1.BridgePrices.Root03
public import PoissonReserve.Paper1.BridgePrices.Root04
public import PoissonReserve.Paper1.BridgePrices.Root05
public import PoissonReserve.Paper1.BridgePrices.Root06
public import PoissonReserve.Paper1.BridgePrices.Root07
public import PoissonReserve.Paper1.BridgePrices.Root09
public import PoissonReserve.Paper1.BridgePrices.Root10
public import PoissonReserve.Paper1.BridgePrices.Root11
public import PoissonReserve.Paper1.BridgePrices.Root12
public import PoissonReserve.Paper1.BridgePrices.Root13
public import PoissonReserve.Paper1.BridgePrices.Root14
public import PoissonReserve.Paper1.BridgePrices.Root15
public import PoissonReserve.Paper1.BridgePrices.Root16
public import PoissonReserve.Paper1.BridgePrices.Root17

/-!
# P6: time-dependent profiles for the finite bridge rows

Below the ray the auxiliary time `u` is small at late rescue clocks, so more capacities apply:

* the 18 root rows of `BridgePrices` (`rootTab`): capacity `(n/D²) s` at `A = ∅` whenever
  `timeX u ≤ x` (`RootOk`);
* the cold windows `linesT95/T97/T98` when `u ≤ 19/20, 97/100, 49/50`.

`warm_reserveR` is `warm_reserve` for any certified line list, with an optional root at depth `0`
(the seed of `kMin`); `orig_reserveR` is the original profile with a chosen root.
`route_aux` turns an accepted route `(kind, root, P)` into an auxiliary bound
`(S/P) · C_j(g/s)` at every time below the window of the route.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1.RayCert
open Round PoissonReserve.Paper1 R019 R018 R020


/-! ## Root rows -/

/-- A root capacity: `(n / D²) s` at `A = ∅` while `timeX h ≤ x`. -/
def RootOk.{v, w} (o : Bool) (x : ℚ) (n D : ℕ) : Prop :=
  ∀ (E : Type v) (B : Type w) [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]
    (net : RedirectionIncidence E B) (h : ℝ), 0 ≤ h → h ≤ 1 → timeX h ≤ x → ∀ K : ℝ, 0 < K →
    (n : ℝ) / (D : ℝ) ^ 2 * Fintype.card B ≤ K → Capacity (topologyArray net (blockMu o net) h) ∅ K

theorem rootOk_of_row {o : Bool} {x : ℚ} (hx1 : x ≤ 1 / 4) (R : RowN) {C : ℕ} {P : List (PriceR ℤ)}
    {Ts : List Tree} {Vs : List ℕ} (hT : tableOk o x Ts = true) (hr : rowOk o x R C P Ts Vs = true)
    {π : PriceR ℤ} (hπ : π ∈ P) {n D : ℕ} (hd : π.d = n) (hD : R.D = D) (hw : π.w = 0)
    (hq : π.qh = 0) (hb : π.vB = 0) (ht : π.t = 0) : RootOk o x n D := by
  intro E B _ _ _ _ net h h0 h1 hx K hK hl
  refine root_capacity_of_row net h h0 h1 x hx hx1 R C P Ts Vs hT hr π hπ hw hq hb ht K hK ?_
  rw [hd, hD]; push_cast; exact hl

def rootTab : List (Bool × ℚ × ℕ × ℕ) :=
  [(true, 4/19, 77385000000, 100000),
   (true, 17/77, 81081000000, 100000),
   (true, 3/13, 85085000000, 100000),
   (true, 91/391, 86086000000, 100000),
   (true, 23/98, 87087000000, 100000),
   (true, 31/131, 88088000000, 100000),
   (true, 47/197, 89089000000, 100000),
   (true, 19/79, 90450000000, 100000),
   (true, 1/4, 80265185000000, 2900000),
   (false, 125/627, 77385000000, 100000),
   (false, 2125/10164, 81081000000, 100000),
   (false, 125/572, 85085000000, 100000),
   (false, 11375/51612, 86086000000, 100000),
   (false, 2875/12936, 87087000000, 100000),
   (false, 3875/17292, 88088000000, 100000),
   (false, 5875/26004, 89089000000, 100000),
   (false, 2375/10428, 90450000000, 100000),
   (false, 125/528, 80265185000000, 2900000)]

theorem rootO80 : RootOk true (4/19) 77385000000 100000 :=
  rootOk_of_row (by norm_num) BridgePrices.rowO80 BridgePrices.table00_ok BridgePrices.rowO80_ok
    (by unfold BridgePrices.pricesO80; exact List.mem_singleton_self _) rfl rfl rfl rfl rfl rfl

theorem rootO85 : RootOk true (17/77) 81081000000 100000 :=
  rootOk_of_row (by norm_num) BridgePrices.rowO85 BridgePrices.table01_ok BridgePrices.rowO85_ok
    (by unfold BridgePrices.pricesO85; exact List.mem_singleton_self _) rfl rfl rfl rfl rfl rfl

theorem rootO90 : RootOk true (3/13) 85085000000 100000 :=
  rootOk_of_row (by norm_num) BridgePrices.rowO90 BridgePrices.table02_ok BridgePrices.rowO90_ok
    (by unfold BridgePrices.pricesO90; exact List.mem_singleton_self _) rfl rfl rfl rfl rfl rfl

theorem rootO91 : RootOk true (91/391) 86086000000 100000 :=
  rootOk_of_row (by norm_num) BridgePrices.rowO91 BridgePrices.table03_ok BridgePrices.rowO91_ok
    (by unfold BridgePrices.pricesO91; exact List.mem_singleton_self _) rfl rfl rfl rfl rfl rfl

theorem rootO92 : RootOk true (23/98) 87087000000 100000 :=
  rootOk_of_row (by norm_num) BridgePrices.rowO92 BridgePrices.table04_ok BridgePrices.rowO92_ok
    (by unfold BridgePrices.pricesO92; exact List.mem_singleton_self _) rfl rfl rfl rfl rfl rfl

theorem rootO93 : RootOk true (31/131) 88088000000 100000 :=
  rootOk_of_row (by norm_num) BridgePrices.rowO93 BridgePrices.table05_ok BridgePrices.rowO93_ok
    (by unfold BridgePrices.pricesO93; exact List.mem_singleton_self _) rfl rfl rfl rfl rfl rfl

theorem rootO94 : RootOk true (47/197) 89089000000 100000 :=
  rootOk_of_row (by norm_num) BridgePrices.rowO94 BridgePrices.table06_ok BridgePrices.rowO94_ok
    (by unfold BridgePrices.pricesO94; exact List.mem_singleton_self _) rfl rfl rfl rfl rfl rfl

theorem rootO95 : RootOk true (19/79) 90450000000 100000 :=
  rootOk_of_row (by norm_num) BridgePrices.rowO95 BridgePrices.table07_ok BridgePrices.rowO95_ok
    (by unfold BridgePrices.pricesO95; exact List.mem_singleton_self _) rfl rfl rfl rfl rfl rfl

theorem rootOD0 : RootOk true (1/4) 80265185000000 2900000 :=
  rootOk_of_row (by norm_num) BridgePrices.rowOD0 BridgePrices.table08_ok BridgePrices.rowOD0_ok
    (by unfold BridgePrices.pricesOD0; exact List.mem_singleton_self _) rfl rfl rfl rfl rfl rfl

theorem rootT80 : RootOk false (125/627) 77385000000 100000 :=
  rootOk_of_row (by norm_num) BridgePrices.rowT80 BridgePrices.table09_ok BridgePrices.rowT80_ok
    (by unfold BridgePrices.pricesT80; exact List.mem_singleton_self _) rfl rfl rfl rfl rfl rfl

theorem rootT85 : RootOk false (2125/10164) 81081000000 100000 :=
  rootOk_of_row (by norm_num) BridgePrices.rowT85 BridgePrices.table10_ok BridgePrices.rowT85_ok
    (by unfold BridgePrices.pricesT85; exact List.mem_singleton_self _) rfl rfl rfl rfl rfl rfl

theorem rootT90 : RootOk false (125/572) 85085000000 100000 :=
  rootOk_of_row (by norm_num) BridgePrices.rowT90 BridgePrices.table11_ok BridgePrices.rowT90_ok
    (by unfold BridgePrices.pricesT90; exact List.mem_singleton_self _) rfl rfl rfl rfl rfl rfl

theorem rootT91 : RootOk false (11375/51612) 86086000000 100000 :=
  rootOk_of_row (by norm_num) BridgePrices.rowT91 BridgePrices.table12_ok BridgePrices.rowT91_ok
    (by unfold BridgePrices.pricesT91; exact List.mem_singleton_self _) rfl rfl rfl rfl rfl rfl

theorem rootT92 : RootOk false (2875/12936) 87087000000 100000 :=
  rootOk_of_row (by norm_num) BridgePrices.rowT92 BridgePrices.table13_ok BridgePrices.rowT92_ok
    (by unfold BridgePrices.pricesT92; exact List.mem_singleton_self _) rfl rfl rfl rfl rfl rfl

theorem rootT93 : RootOk false (3875/17292) 88088000000 100000 :=
  rootOk_of_row (by norm_num) BridgePrices.rowT93 BridgePrices.table14_ok BridgePrices.rowT93_ok
    (by unfold BridgePrices.pricesT93; exact List.mem_singleton_self _) rfl rfl rfl rfl rfl rfl

theorem rootT94 : RootOk false (5875/26004) 89089000000 100000 :=
  rootOk_of_row (by norm_num) BridgePrices.rowT94 BridgePrices.table15_ok BridgePrices.rowT94_ok
    (by unfold BridgePrices.pricesT94; exact List.mem_singleton_self _) rfl rfl rfl rfl rfl rfl

theorem rootT95 : RootOk false (2375/10428) 90450000000 100000 :=
  rootOk_of_row (by norm_num) BridgePrices.rowT95 BridgePrices.table16_ok BridgePrices.rowT95_ok
    (by unfold BridgePrices.pricesT95; exact List.mem_singleton_self _) rfl rfl rfl rfl rfl rfl

theorem rootTD0 : RootOk false (125/528) 80265185000000 2900000 :=
  rootOk_of_row (by norm_num) BridgePrices.rowTD0 BridgePrices.table17_ok BridgePrices.rowTD0_ok
    (by unfold BridgePrices.pricesTD0; exact List.mem_singleton_self _) rfl rfl rfl rfl rfl rfl

theorem rootTab_ok : ∀ e ∈ rootTab, RootOk e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [rootTab, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [rootO80, rootO85, rootO90, rootO91, rootO92, rootO93, rootO94, rootO95, rootOD0, rootT80, rootT85, rootT90, rootT91, rootT92, rootT93, rootT94, rootT95, rootTD0]

/-- The root of index `i`, as the capacity pair `(n s, D²)`; `(0, 0)` if there is none. -/
def rootPair (s i : ℕ) : ℕ × ℕ :=
  match rootTab[i]? with
  | some e => (e.2.2.1 * s, e.2.2.2 ^ 2)
  | none => (0, 0)

/-- The root `i` applies at auxiliary time `≤ u` for the tensor `o` (or there is no root). -/
def rootTime (o : Bool) (i : ℕ) (u : ℚ) : Bool :=
  match rootTab[i]? with
  | some e => (e.1 == o) && decide (0 ≤ u) && decide (u / (3 + u) ≤ e.2.1) && decide (e.2.1 ≤ 1 / 4)
  | none => true

theorem rootPair_cap {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]
    (net : RedirectionIncidence E B) (s : ℕ) (hB : Fintype.card B = s) (o : Bool) (i : ℕ)
    (uq : ℚ) (hu : rootTime o i uq = true) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hhu : h ≤ uq) :
    0 < (rootPair s i).2 → (rootPair s i).2 ≤ (rootPair s i).1 →
      Capacity (topologyArray net (blockMu o net) h) ∅
        (((rootPair s i).1 : ℝ) / (rootPair s i).2) := by
  intro h2 h21
  unfold rootPair at h2 h21 ⊢
  unfold rootTime at hu
  cases he : rootTab[i]? with
  | none => rw [he] at h2; simp at h2
  | some e =>
    rw [he] at h2 h21 hu
    dsimp only at h2 h21 ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hu
    obtain ⟨⟨⟨ho, hu0⟩, hux⟩, -⟩ := hu
    have hmem : e ∈ rootTab := List.mem_of_getElem? he
    have hR := rootTab_ok e hmem
    rw [ho] at hR
    have hx : timeX h ≤ (e.2.1 : ℝ) := by
      have hq : ((uq / (3 + uq) : ℚ) : ℝ) ≤ e.2.1 := by exact_mod_cast hux
      have hu0' : (0 : ℝ) ≤ uq := by exact_mod_cast hu0
      refine (timeX_mono h0 hhu).trans ?_
      unfold timeX; push_cast at hq; exact hq
    have hpos : (0 : ℝ) < ((e.2.2.1 * s : ℕ) : ℝ) / ((e.2.2.2 ^ 2 : ℕ) : ℝ) := by
      have a : (0 : ℝ) < ((e.2.2.2 ^ 2 : ℕ) : ℝ) := by exact_mod_cast h2
      have b : (0 : ℝ) < ((e.2.2.1 * s : ℕ) : ℝ) := by exact_mod_cast lt_of_lt_of_le h2 h21
      positivity
    refine hR E B net h h0 h1 hx _ hpos ?_
    rw [hB]; push_cast; rw [div_mul_eq_mul_div]

/-! ## Warm and cold profiles with a root -/

def kfW (s b q : ℕ) (Ls : List (ℕ × PriceR ℤ)) (root : ℕ × ℕ) (a : ℕ) : ℕ × ℕ :=
  kMin s b q (rmaxN s b q) a Ls (if a = 0 then root else (0, 0))

def domOkR (lines : List (ℕ × PriceR ℤ)) (pw : List ℕ) (s b q : ℕ) (root : ℕ × ℕ)
    (idx : List ℕ) : Bool :=
  kLoop (kfW s b q (idx.map fun i => lines.getD i dflt) root) s (rmaxN s b q) pw 0 SC SC

def colsOkR (lines : List (ℕ × PriceR ℤ)) (pw : List ℕ) (s b : ℕ) (root : ℕ × ℕ) :
    ℕ → List (List ℕ) → Bool
  | q, [] => decide (s < q)
  | q, r :: rest => domOkR lines pw s b q root r && colsOkR lines pw s b root (q + 1) rest

def rowsOkR (lines : List (ℕ × PriceR ℤ)) (pw : List ℕ) (s : ℕ) (root : ℕ × ℕ) :
    ℕ → List (List (List ℕ)) → Bool
  | b, [] => decide (3 * s < 4 * b)
  | b, row :: rest => colsOkR lines pw s b root 0 row && rowsOkR lines pw s root (b + 1) rest

theorem colsOkR_sound (lines : List (ℕ × PriceR ℤ)) (pw : List ℕ) (s b : ℕ) (root : ℕ × ℕ) :
    ∀ (rows : List (List ℕ)) (q0 : ℕ), colsOkR lines pw s b root q0 rows = true →
      ∀ q, q0 ≤ q → q ≤ s → ∃ idx, domOkR lines pw s b q root idx = true
  | [], q0, h, q, hq, hs => by
    simp only [colsOkR, decide_eq_true_eq] at h; omega
  | r :: rest, q0, h, q, hq, hs => by
    simp only [colsOkR, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hq with rfl | hlt
    · exact ⟨r, h.1⟩
    · exact colsOkR_sound lines pw s b root rest (q0 + 1) h.2 q hlt hs

theorem rowsOkR_sound (lines : List (ℕ × PriceR ℤ)) (pw : List ℕ) (s : ℕ) (root : ℕ × ℕ) :
    ∀ (rows : List (List (List ℕ))) (b0 : ℕ), rowsOkR lines pw s root b0 rows = true →
      ∀ b q, b0 ≤ b → 4 * b ≤ 3 * s → q ≤ s → ∃ idx, domOkR lines pw s b q root idx = true
  | [], b0, h, b, q, hb, hb3, hq => by
    simp only [rowsOkR, decide_eq_true_eq] at h; omega
  | row :: rest, b0, h, b, q, hb, hb3, hq => by
    simp only [rowsOkR, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hb with rfl | hlt
    · exact colsOkR_sound lines pw s b0 root row 0 h.1 q (Nat.zero_le _) hq
    · exact rowsOkR_sound lines pw s root rest (b0 + 1) h.2 b q hlt hb3 hq

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

/-- **Warm profile with a root**, for any line list with certified capacities at time `h`. -/
theorem warm_reserveR (lines : List (ℕ × PriceR ℤ)) (net : RedirectionIncidence E B) (h : ℝ)
    (hcapL : ∀ L ∈ lines, ∀ (A : Finset E) (K : ℝ), 0 < K → lineValue net (L.2.real L.1) A ≤ K →
      Capacity (topologyArray net (blockMu false net) h) A K)
    (root : ℕ × ℕ) (hroot : 0 < root.2 → root.2 ≤ root.1 →
      Capacity (topologyArray net (blockMu false net) h) ∅ ((root.1 : ℝ) / root.2))
    (pw : List ℕ) (s : ℕ) (hs : 0 < s) (cert : List (List (List ℕ)))
    (hc : rowsOkR lines pw s root 0 cert = true)
    (j : ℕ) (hj2 : 2 ≤ j) (hjs : j ≤ 2 * s) (hlen : j - 1 ≤ pw.length) (hpw : pw.getD (j - 2) 0 ≠ 0)
    (x : ℝ) (hx0 : 0 ≤ x) (hx : Up SC (x ^ j) (pw.getD (j - 2) 0))
    (hB : Fintype.card B = s) (hE : j ≤ Fintype.card E) :
    ∃ K : ℕ → ℝ, (∀ a, a + 2 ≤ j → 1 ≤ K a) ∧
      (∀ A : Finset E, A.card + 2 ≤ j → Capacity (topologyArray net (blockMu false net) h) A (K A.card)) ∧
      x ^ j * uniformProduct K j 0 ≤ degreeProfile ((1147 / 12500 : ℝ) / s) j := by
  set b := (branchBlocks net).card with hb
  set q := (reciprocalBlocks net).card with hq
  have hr := card_le_rmax net
  rw [hB] at hr
  have h2b : 2 * b ≤ Fintype.card E := by
    refine (two_branch_le_shared net).trans ?_
    exact Finset.card_le_univ _
  have hb4 : 4 * b ≤ 3 * s := by unfold rmax at hr; omega
  have hqs : q ≤ s := by rw [← hB]; exact Finset.card_le_univ _
  obtain ⟨idx, hidx⟩ := rowsOkR_sound lines pw s root cert 0 hc b q (Nat.zero_le _) hb4 hqs
  set r := rmaxN s b q with hrdef
  have hrr : rmaxN s b q = rmax s b q := rfl
  set Ls := idx.map fun i => lines.getD i dflt with hLs
  set kf : ℕ → ℕ × ℕ := kfW s b q Ls root with hkf
  set rh : ℕ → ℕ := fun a => rhoN s a (kf a).1 (kf a).2 with hrh
  have hloop : kLoop kf s r pw 0 (chain SC rh 0).1 (chain SC rh 0).2 = true := hidx
  have hr' : Fintype.card E ≤ rmax s b q := hr
  have hjr : j ≤ r := by rw [hrdef, hrr]; omega
  have hsound := kLoop_sound kf s r rh (fun n => rfl) pw 0 hloop
  have hloopf : ∀ a, a + 2 ≤ j → 0 < (kf a).2 ∧ (kf a).2 ≤ (kf a).1 ∧ GN * (a + 1) < GD * s := by
    intro a ha
    obtain ⟨k1, k2, k3, -⟩ := hsound a (Nat.zero_le _) (by omega) (by omega)
    exact ⟨k1, k2, k3⟩
  -- each read depth carries the root (at depth 0) or an admissible certified line
  have hline : ∀ a, a + 2 ≤ j → (a = 0 ∧ kf a = root) ∨ ∃ L ∈ lines, lineGood L s b q r a = true ∧
      kf a = ((lineNum L s b q r a).toNat, L.1 ^ 2) := by
    intro a ha
    obtain ⟨k1, -, -⟩ := hloopf a ha
    rcases kMin_spec s b q r a Ls (if a = 0 then root else (0, 0)) with he | ⟨L, hL, hg, he⟩
    · by_cases ha0 : a = 0
      · left; refine ⟨ha0, ?_⟩
        simp only [hkf, kfW]; rw [he, if_pos ha0]
      · exfalso
        have : kf a = (0, 0) := by simp only [hkf, kfW]; rw [he, if_neg ha0]
        rw [this] at k1; exact absurd k1 (lt_irrefl 0)
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hL
      rcases getD_mem_or lines i dflt with hm | hd
      · exact Or.inr ⟨_, hm, hg, he⟩
      · rw [hd] at hg; simp [lineGood, dflt] at hg
  set K : ℕ → ℝ := fun a => ((kf a).1 : ℝ) / (kf a).2 with hK
  have hK1 : ∀ a, a + 2 ≤ j → 1 ≤ K a := by
    intro a ha
    obtain ⟨k1, k2, -⟩ := hloopf a ha
    have : (0 : ℝ) < (kf a).2 := by exact_mod_cast k1
    simp only [hK]
    rw [le_div_iff₀ this, one_mul]; exact_mod_cast k2
  refine ⟨K, hK1, ?_, ?_⟩
  · intro A hA
    rcases hline A.card hA with ⟨ha0, he⟩ | ⟨L, hL, hg, he⟩
    · have hA0 : A = ∅ := Finset.card_eq_zero.1 ha0
      obtain ⟨k1, k2, -⟩ := hloopf A.card hA
      rw [he] at k1 k2
      have : K A.card = (root.1 : ℝ) / root.2 := by simp only [hK]; rw [he]
      rw [this, hA0]
      exact hroot k1 k2
    · simp only [lineGood, Bool.and_eq_true, decide_eq_true_eq] at hg
      obtain ⟨⟨⟨hnum, hw⟩, ht⟩, hD⟩ := hg
      have hDr : (0 : ℝ) < (L.1 : ℝ) ^ 2 := by positivity
      have hn : 0 ≤ lineNum L s b q r A.card := le_trans (by positivity) hnum
      have hc' : (((lineNum L s b q r A.card).toNat : ℕ) : ℝ) =
          ((lineNum L s b q r A.card : ℤ) : ℝ) := by
        have := Int.toNat_of_nonneg hn
        exact_mod_cast this
      have hKv : K A.card = (lineNum L s b q r A.card : ℝ) / (L.1 : ℝ) ^ 2 := by
        simp only [hK, he]; rw [hc']; push_cast; rfl
      refine hcapL L hL A (K A.card) (lt_of_lt_of_le one_pos (hK1 A.card hA)) ?_
      refine (lineValue_le_countLine net _ A ?_ ?_).trans ?_
      · simp only [PriceR.real]; exact div_nonneg (by exact_mod_cast hw) hDr.le
      · simp only [PriceR.real]; exact div_nonneg (by exact_mod_cast ht) hDr.le
      · rw [hB, ← hrr, countLine_real L hD, hKv]
  · rw [← gam_eq s hs]
    set ρ : ℕ → ℝ := fun a => if a + 2 ≤ j then rhoR s a (kf a).1 (kf a).2 else 0 with hρ
    have hspec : ∀ a, a + 2 ≤ j → 0 ≤ rhoR s a (kf a).1 (kf a).2 ∧
        1 - 1 / K a = rhoR s a (kf a).1 (kf a).2 * profRatio (gam s) a ∧
        Up SC (rhoR s a (kf a).1 (kf a).2) (rh a) := by
      intro a ha
      obtain ⟨k1, k2, k3⟩ := hloopf a ha
      exact rhoR_spec s a _ _ hs k1 k2 k3
    obtain ⟨-, -, -, k4⟩ := hsound (j - 2) (Nat.zero_le _) (by omega) (by omega)
    rw [Nat.sub_zero] at k4
    have hok : mulU SC (chain SC rh (j - 1)).2 (pw.getD (j - 2) 0) ≤ SC := by
      rcases k4 with k4 | k4
      · exact absurd k4 hpw
      · rwa [show j - 2 + 1 = j - 1 by omega] at k4
    refine reserve_of_chainP K ρ rh (gam s) j (by omega) (gam_ne s j hs hjs) ?_ ?_ ?_ ?_ ?_ x hx0 _
      hx hok
    · intro a ha
      have := hK1 a (by omega)
      rw [sub_nonneg]
      exact div_le_one_of_le₀ this (by linarith)
    · intro a ha
      obtain ⟨-, -, k3⟩ := hloopf a (by omega)
      exact (profRatio_pos s a hs k3).le
    · intro a
      simp only [hρ]
      split_ifs with ha
      · exact (hspec a ha).1
      · exact le_rfl
    · intro a ha
      have ha' : a + 2 ≤ j := by omega
      simp only [hρ, if_pos ha']
      exact (hspec a ha').2.1.le
    · intro a
      simp only [hρ]
      split_ifs with ha
      · exact (hspec a ha).2.2
      · unfold Up; positivity

/-! ## The original profile with a root -/

def kfOR (rt : ℕ × ℕ) (s a : ℕ) : ℕ × ℕ :=
  if a = 0 then rt else (oA * s - oB * a, oD ^ 2)

theorem orig_capacityR (net : RedirectionIncidence E B) (s : ℕ) (hB : Fintype.card B = s)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (rt : ℕ × ℕ)
    (hroot : 0 < rt.2 → rt.2 ≤ rt.1 →
      Capacity (topologyArray net (blockMu true net) h) ∅ ((rt.1 : ℝ) / rt.2)) (A : Finset E)
    (hk : 0 < (kfOR rt s A.card).2 ∧ (kfOR rt s A.card).2 ≤ (kfOR rt s A.card).1) :
    Capacity (topologyArray net (blockMu true net) h) A
      (((kfOR rt s A.card).1 : ℝ) / (kfOR rt s A.card).2) := by
  have hx : timeX h ≤ ((1 / 4 : ℚ) : ℝ) := by
    have := (timeX_bounds h h0 h1).2; push_cast; linarith
  have hK : (0 : ℝ) < ((kfOR rt s A.card).1 : ℝ) / (kfOR rt s A.card).2 := by
    have h2 : (0 : ℝ) < (kfOR rt s A.card).2 := by exact_mod_cast hk.1
    have h3 : (0 : ℝ) < (kfOR rt s A.card).1 := by exact_mod_cast lt_of_lt_of_le hk.1 hk.2
    positivity
  by_cases hr : A.card = 0
  · have hA : A = ∅ := Finset.card_eq_zero.1 hr
    have e : kfOR rt s A.card = rt := if_pos hr
    rw [e] at hk ⊢
    rw [hA]
    exact hroot hk.1 hk.2
  · have e : kfOR rt s A.card = (oA * s - oB * A.card, oD ^ 2) := if_neg hr
    rw [e] at hk ⊢
    have hsub : oB * A.card ≤ oA * s := by
      have := hk.2; have h0 : 0 < oD ^ 2 := hk.1; omega
    refine capacity_of_plain_row net h h0 h1 (1 / 4) hx le_rfl BridgePrices.rowOR025 _ _ _ _
      BridgePrices.table08_ok BridgePrices.rowOR025_ok _
      (by rw [pricesOR025_eq]; exact List.mem_singleton_self _) rfl rfl rfl rfl A _
      (by rw [e] at hK; exact hK) ?_
    rw [rowOR025_D, hB, Nat.cast_sub hsub]
    push_cast
    have : (0 : ℝ) < (oD : ℝ) ^ 2 := by unfold oD; positivity
    field_simp
    ring_nf
    exact le_rfl

end PoissonReserve.Paper1.RayCert
