module

public import PoissonReserve.Paper1.WarmSound

/-!
# Profile certificates with recorded hinge aggregates

The kernel evaluates lazily: an aggregate threaded through a recursion becomes a deep unevaluated
term. Here the aggregates of the passed hinges (`St`) are part of the data, one per cell and one per
piece. Each step checks that the recorded aggregate is obtained from the previous one by pushing the
hinges in between (`stepOK`), so every check works on literals.

`certOK_of_parts` gives `certOK` from three checks: the scalar header, the cells and the pieces.
`recOK_of_parts` adds the remaining record conditions; each of the three can be its own declaration,
which keeps the kernel cache of each small.
-/

@[expose] public section


namespace PoissonReserve.Paper1

/-- Aggregates of the first `k` hinges. -/
structure St where
  (k : ℕ) (I : List ℚ) (inter slope neg mom : ℚ)
deriving DecidableEq

def St.push (σ : St) (p : ℚ × ℚ) : St :=
  ⟨σ.k + 1, addP σ.I (hingeCube p.1 p.2), σ.inter - p.1 * p.2, σ.slope + p.1,
    σ.neg + (if p.1 < 0 then -p.1 else 0), σ.mom + (if p.1 < 0 then -p.1 * p.2 else 0)⟩

def St.pushList : St → List (ℚ × ℚ) → St
  | σ, [] => σ
  | σ, p :: l => (σ.push p).pushList l

def St.agg (hs : List (ℚ × ℚ)) (σ : St) : Agg :=
  ⟨σ.k, σ.I, σ.inter, σ.slope, σ.neg, σ.mom, hs.drop σ.k⟩

def St.init (A B : ℚ) : St := ⟨0, Ipoly A B [], interOf A [], slopeOf B [], negOf [], momOf []⟩

/-- `σ` holds the aggregates of the list `P`. -/
def St.Rep (A B : ℚ) (σ : St) (P : List (ℚ × ℚ)) : Prop :=
  σ.k = P.length ∧ σ.I = Ipoly A B P ∧ σ.inter = interOf A P ∧ σ.slope = slopeOf B P ∧
    σ.neg = negOf P ∧ σ.mom = momOf P

theorem St.rep_init (A B : ℚ) : (St.init A B).Rep A B [] := by
  simp [St.Rep, St.init]

theorem St.rep_push {A B : ℚ} {σ : St} {P : List (ℚ × ℚ)} (h : σ.Rep A B P) (p : ℚ × ℚ) :
    (σ.push p).Rep A B (P ++ [p]) := by
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [St.push, h2]
  · simp [St.push, h3, Ipoly_snoc]
  · simp [St.push, h4, interOf]; ring
  · simp [St.push, h5, slopeOf]; ring
  · simp [St.push, h6, negOf]
  · simp [St.push, h7, momOf]

theorem St.rep_pushList {A B : ℚ} : ∀ (l : List (ℚ × ℚ)) (σ : St) (P : List (ℚ × ℚ)),
    σ.Rep A B P → (σ.pushList l).Rep A B (P ++ l)
  | [], σ, P, h => by simpa [St.pushList] using h
  | p :: l, σ, P, h => by
    have := St.rep_pushList l (σ.push p) (P ++ [p]) (St.rep_push h p)
    simpa [St.pushList] using this

theorem St.agg_inv {A B : ℚ} {hs : List (ℚ × ℚ)} {σ : St} (h : σ.Rep A B (hs.take σ.k))
    (hk : σ.k ≤ hs.length) : (σ.agg hs).Inv A B hs (hs.take σ.k) := by
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨by simp [St.agg], by simp [St.agg, hk], h3, h4, h5, h6, h7⟩

/-- `σ'` is `σ` with the next hinges pushed, all of them at positions at most `x`. -/
def stepOK (hs : List (ℚ × ℚ)) (x : ℚ) (σ σ' : St) : Bool :=
  decide (σ.k ≤ σ'.k) && decide (σ'.k ≤ hs.length) &&
  ((hs.drop σ.k).take (σ'.k - σ.k)).all (fun p => decide (p.2 ≤ x)) &&
  decide (σ.pushList ((hs.drop σ.k).take (σ'.k - σ.k)) = σ')

theorem stepOK_sound {A B : ℚ} {hs : List (ℚ × ℚ)} {x : ℚ} {σ σ' : St}
    (hσ : σ.Rep A B (hs.take σ.k)) (hP : ∀ p ∈ hs.take σ.k, p.2 ≤ x)
    (h : stepOK hs x σ σ' = true) :
    σ'.Rep A B (hs.take σ'.k) ∧ (∀ p ∈ hs.take σ'.k, p.2 ≤ x) ∧ σ'.k ≤ hs.length := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hk, hlen⟩, hseg⟩, heq⟩ := h
  have htake : hs.take σ'.k = hs.take σ.k ++ (hs.drop σ.k).take (σ'.k - σ.k) := by
    rw [← List.take_add]; congr 1; omega
  refine ⟨?_, ?_, hlen⟩
  · have := St.rep_pushList ((hs.drop σ.k).take (σ'.k - σ.k)) σ _ hσ
    rw [heq] at this; rw [htake]; exact this
  · intro p hp
    rw [htake] at hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hP p hp
    · exact hseg p hp

/-! ## Cells -/

def cellsSt (g S0 err : ℚ) (hs : List (ℚ × ℚ)) : St → ℚ → List St → List Cell → Bool
  | σ, s, [σ'], [c] => decide (c.l = s) && decide (c.h = 2) && stepOK hs c.l σ σ' &&
      cellFast g S0 err (σ'.agg hs) c
  | σ, s, σ' :: ss, c :: c' :: cs => decide (c.l = s) && stepOK hs c.l σ σ' &&
      cellFast g S0 err (σ'.agg hs) c && cellsSt g S0 err hs σ' c.h ss (c' :: cs)
  | _, _, _, _ => false

theorem cellsSt_sound {g S0 A B err : ℚ} {hs : List (ℚ × ℚ)} (hsort : sortedPos hs = true) :
    ∀ (cs : List Cell) (ss : List St) (σ : St) (s : ℚ), σ.Rep A B (hs.take σ.k) →
      (∀ p ∈ hs.take σ.k, p.2 ≤ s) → cellsSt g S0 err hs σ s ss cs = true →
      cellsFrom (cellGood g S0 A B err hs) s cs = true
  | [], ss, σ, s, _, _, h => by cases ss <;> simp [cellsSt] at h
  | [c], [], σ, s, _, _, h => by simp [cellsSt] at h
  | [c], [σ'], σ, s, hσ, hP, h => by
    simp only [cellsSt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hl, hh⟩, hst⟩, hc⟩ := h
    obtain ⟨hσ', hP', hk⟩ := stepOK_sound hσ (fun p hp => hl ▸ hP p hp) hst
    simp only [cellsFrom, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hl, hh⟩, cellFast_good hsort (St.agg_inv hσ' hk) hP' (cellFast_lt hc) hc⟩
  | [c], σ' :: σ'' :: ss, σ, s, _, _, h => by simp [cellsSt] at h
  | c :: c' :: cs, [], σ, s, _, _, h => by simp [cellsSt] at h
  | c :: c' :: cs, σ' :: ss, σ, s, hσ, hP, h => by
    simp only [cellsSt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hl, hst⟩, hc⟩, hrest⟩ := h
    obtain ⟨hσ', hP', hk⟩ := stepOK_sound hσ (fun p hp => hl ▸ hP p hp) hst
    have hlt := cellFast_lt hc
    simp only [cellsFrom, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hl, cellFast_good hsort (St.agg_inv hσ' hk) hP' hlt hc⟩,
      cellsSt_sound hsort (c' :: cs) ss σ' c.h hσ' (fun p hp => le_trans (hP' p hp) hlt.le) hrest⟩

/-! ## Pieces -/

def walkSt (f : ℕ) (pr : Prof) : St → ℚ → List St → List Piece → Bool
  | σ, s, [σ'], [pc] => decide (pc.l = s) && decide (pc.h = 2) &&
      decide (σ'.k = pr.hs.length) && stepOK pr.hs pc.l σ σ' && pieceFast f pr (σ'.agg pr.hs) pc
  | σ, s, σ' :: ss, pc :: pc' :: ps => decide (pc.l = s) && stepOK pr.hs pc.l σ σ' &&
      pieceFast f pr (σ'.agg pr.hs) pc && walkSt f pr σ' pc.h ss (pc' :: ps)
  | _, _, _, _ => false

theorem walkSt_sound {f : ℕ} {pr : Prof} (hsort : sortedPos pr.hs = true) :
    ∀ (ps : List Piece) (ss : List St) (σ : St) (s : ℚ), σ.Rep pr.A pr.B (pr.hs.take σ.k) →
      (∀ p ∈ pr.hs.take σ.k, p.2 ≤ s) → walkSt f pr σ s ss ps = true → walkFrom f pr s ps = true
  | [], ss, σ, s, _, _, h => by cases ss <;> simp [walkSt] at h
  | [pc], [], σ, s, _, _, h => by simp [walkSt] at h
  | [pc], [σ'], σ, s, hσ, hP, h => by
    simp only [walkSt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hl, hh⟩, hlen⟩, hst⟩, hc⟩ := h
    obtain ⟨hσ', hP', hk⟩ := stepOK_sound hσ (fun p hp => hl ▸ hP p hp) hst
    obtain ⟨hok, hQ, -⟩ := pieceFast_ok hsort (St.agg_inv hσ' hk) hP' hc
    have hQe : (pr.Q pc).isEmpty = true := by
      rw [hQ]; simp [St.agg, hlen]
    simp only [walkFrom, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hl, hh⟩, hQe⟩, hok⟩
  | [pc], σ' :: σ'' :: ss, σ, s, _, _, h => by simp [walkSt] at h
  | pc :: pc' :: ps, [], σ, s, _, _, h => by simp [walkSt] at h
  | pc :: pc' :: ps, σ' :: ss, σ, s, hσ, hP, h => by
    simp only [walkSt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hl, hst⟩, hc⟩, hrest⟩ := h
    obtain ⟨hσ', hP', hk⟩ := stepOK_sound hσ (fun p hp => hl ▸ hP p hp) hst
    obtain ⟨hok, -, hlt⟩ := pieceFast_ok hsort (St.agg_inv hσ' hk) hP' hc
    simp only [walkFrom, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hl, hok⟩, walkSt_sound hsort (pc' :: ps) ss σ' pc.h hσ'
      (fun p hp => le_trans (hP' p hp) hlt.le) hrest⟩

/-! ## Assembly -/

def certHead (c : Cert) : Bool :=
  decide (0 < c.g) && decide (3 * c.g < 1) && decide (1 ≤ c.S0) && decide (0 ≤ c.err) &&
  c.hs.all (fun p => decide (0 ≤ p.2)) &&
  decide (0 ≤ c.u0) && decide (0 ≤ c.u1) && decide ((c.u0 + 2 * c.u1) / c.S0 ^ 2 < 1) &&
  decide (1 / (1 - (c.u0 + 2 * c.u1) / c.S0 ^ 2) ≤ c.C) &&
  sortedPos c.hs

def certCells (c : Cert) (ss : List St) : Bool :=
  cellsSt c.g c.S0 c.err c.hs (St.init c.A c.B) 0 ss c.cells

def certWalk (c : Cert) (ss : List St) : Bool :=
  walkSt c.fuel c.prof (St.init c.A c.B) 0 ss c.pieces

theorem certOK_of_parts {c : Cert} {sc sw : List St} (h1 : certHead c = true)
    (h2 : certCells c sc = true) (h3 : certWalk c sw = true) : certOK c = true := by
  simp only [certHead, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, hsort⟩ := h1
  have h0 : (St.init c.A c.B).Rep c.A c.B (c.hs.take (St.init c.A c.B).k) := by
    simpa [St.init] using St.rep_init c.A c.B
  have hc := cellsSt_sound hsort c.cells sc _ 0 h0 (by simp [St.init]) h2
  have hw := walkSt_sound (f := c.fuel) (pr := c.prof) hsort c.pieces sw _ 0 h0
    (by simp [St.init]) h3
  simp only [certOK, a1, a2, a3, a4, a5, a6, a7, a8, a9, hc, walkOK, hw, Bool.and_self]

def recRest (R : WRec) : Bool :=
  certHead R.cert && cellsEq R.cert.cells (R.tcells.map TCell.c) &&
  decide (R.cert.g = 18351 / 200000) && decide (R.cert.S0 = 48) &&
  decide (R.cert.u0 = U0q) && decide (R.cert.u1 = U1q) &&
  R.tcells.all (tcellOK R) && R.cert.pieces.all (pieceBonusOK R) &&
  (!R.weighted || weightedOK R)

theorem recOK_of_parts {R : WRec} {sc sw : List St} (h1 : recRest R = true)
    (h2 : certCells R.cert sc = true) (h3 : certWalk R.cert sw = true) : recOK R = true := by
  simp only [recRest, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hh, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := h1
  have hc := certOK_of_parts hh h2 h3
  simp only [recOK, hc, a2, a3, a4, a5, a6, a7, a8, a9, Bool.and_self]

end PoissonReserve.Paper1
