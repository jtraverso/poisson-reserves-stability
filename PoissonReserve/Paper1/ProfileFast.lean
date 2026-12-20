module

public import PoissonReserve.Paper1.ProfileCert

/-!
# A linear-time profile checker

`certOK` re-evaluates the profile and the passed-hinge sums from scratch on every cell and every
piece.  `certFast` walks the cells and the pieces once, carrying the aggregates of the passed
hinges (`Agg`): the cubic `Ipoly`, the current line `interOf`/`slopeOf`, `negOf` and `momOf`.
With hinge positions sorted, a cell or piece only looks at the first future hinge.

`certFast_sound : certFast c = true → certOK c = true`.
-/

@[expose] public section


namespace PoissonReserve.Paper1

/-! ## Lists of coefficients -/

theorem addP_nil_right : ∀ p : List ℚ, addP p [] = p
  | [] => rfl
  | _ :: _ => rfl

theorem addP_assoc : ∀ p q r : List ℚ, addP (addP p q) r = addP p (addP q r)
  | [], q, r => by simp [addP]
  | a :: p, [], r => by simp [addP]
  | a :: p, b :: q, [] => by simp [addP, addP_nil_right]
  | a :: p, b :: q, c :: r => by simp [addP, addP_assoc p q r, add_assoc]

theorem sumP_append_single : ∀ (xs : List (List ℚ)) (x : List ℚ),
    sumP (xs ++ [x]) = addP (sumP xs) x
  | [], x => by simp [sumP, addP, addP_nil_right]
  | y :: ys, x => by
    simp only [List.cons_append, sumP]
    rw [sumP_append_single ys x, addP_assoc]

theorem Ipoly_snoc (A B : ℚ) (P : List (ℚ × ℚ)) (p : ℚ × ℚ) :
    Ipoly A B (P ++ [p]) = addP (Ipoly A B P) (hingeCube p.1 p.2) := by
  simp only [Ipoly, List.map_append, List.map_cons, List.map_nil, sumP_append_single, addP_assoc]

/-! ## Aggregates of the passed hinges -/

structure Agg where
  (k : ℕ) (I : List ℚ) (inter slope neg mom : ℚ) (Q : List (ℚ × ℚ))

def Agg.push (st : Agg) (p : ℚ × ℚ) (Q : List (ℚ × ℚ)) : Agg :=
  ⟨st.k + 1, addP st.I (hingeCube p.1 p.2), st.inter - p.1 * p.2, st.slope + p.1,
    st.neg + (if p.1 < 0 then -p.1 else 0), st.mom + (if p.1 < 0 then -p.1 * p.2 else 0), Q⟩

/-- Pass the future hinges at positions `≤ x`. -/
def adv (x : ℚ) : Agg → List (ℚ × ℚ) → Agg
  | st, [] => { st with Q := [] }
  | st, p :: Q => if p.2 ≤ x then adv x (st.push p Q) Q else { st with Q := p :: Q }

def Agg.Inv (A B : ℚ) (hs : List (ℚ × ℚ)) (st : Agg) (P : List (ℚ × ℚ)) : Prop :=
  hs = P ++ st.Q ∧ st.k = P.length ∧ st.I = Ipoly A B P ∧ st.inter = interOf A P ∧
    st.slope = slopeOf B P ∧ st.neg = negOf P ∧ st.mom = momOf P

def Agg.init (A B : ℚ) (hs : List (ℚ × ℚ)) : Agg :=
  ⟨0, Ipoly A B [], interOf A [], slopeOf B [], negOf [], momOf [], hs⟩

theorem Agg.init_inv (A B : ℚ) (hs : List (ℚ × ℚ)) : (Agg.init A B hs).Inv A B hs [] := by
  simp [Agg.Inv, Agg.init]

theorem push_inv {A B : ℚ} {hs : List (ℚ × ℚ)} {st : Agg} {P : List (ℚ × ℚ)} {p : ℚ × ℚ}
    {Q : List (ℚ × ℚ)} (h : st.Inv A B hs P) (hQ : st.Q = p :: Q) :
    (st.push p Q).Inv A B hs (P ++ [p]) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, hQ]; simp [Agg.push]
  · simp [Agg.push, h2]
  · simp [Agg.push, h3, Ipoly_snoc]
  · simp [Agg.push, h4, interOf]; ring
  · simp [Agg.push, h5, slopeOf]; ring
  · simp [Agg.push, h6, negOf]
  · simp [Agg.push, h7, momOf]

theorem adv_inv (A B : ℚ) (hs : List (ℚ × ℚ)) (x : ℚ) :
    ∀ (Q : List (ℚ × ℚ)) (st : Agg) (P : List (ℚ × ℚ)), st.Q = Q → st.Inv A B hs P →
      (∀ p ∈ P, p.2 ≤ x) →
      ∃ P', (adv x st Q).Inv A B hs P' ∧ (∀ p ∈ P', p.2 ≤ x) ∧
        (∀ p ∈ (adv x st Q).Q.head?, x < p.2)
  | [], st, P, hQ, h, hP => by
    refine ⟨P, ?_, hP, by simp [adv]⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨by rw [h1, hQ]; simp [adv], h2, h3, h4, h5, h6, h7⟩
  | p :: Q, st, P, hQ, h, hP => by
    simp only [adv]
    split_ifs with hp
    · obtain ⟨P', hP', hle, hhd⟩ := adv_inv A B hs x Q (st.push p Q) (P ++ [p]) rfl
        (push_inv h hQ) (fun q hq => by
          rcases List.mem_append.1 hq with hq | hq
          · exact hP q hq
          · simp at hq; rw [hq]; exact hp)
      exact ⟨P', hP', hle, hhd⟩
    · refine ⟨P, ?_, hP, ?_⟩
      · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
        exact ⟨by rw [h1, hQ], h2, h3, h4, h5, h6, h7⟩
      · simp; push Not at hp; exact hp

/-! ## Sorted hinge positions -/

def sortedPos : List (ℚ × ℚ) → Bool
  | p :: q :: r => decide (p.2 ≤ q.2) && sortedPos (q :: r)
  | _ => true

theorem sortedPos_head : ∀ (p : ℚ × ℚ) (Q : List (ℚ × ℚ)), sortedPos (p :: Q) = true →
    ∀ q ∈ Q, p.2 ≤ q.2
  | p, [], _, q, hq => by simp at hq
  | p, q' :: r, h, q, hq => by
    simp only [sortedPos, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hq with hq | hq
    · rw [hq]; exact h.1
    · exact le_trans h.1 (sortedPos_head q' r h.2 q hq)

theorem sortedPos_suffix : ∀ (P Q : List (ℚ × ℚ)), sortedPos (P ++ Q) = true → sortedPos Q = true
  | [], Q, h => h
  | [p], Q, h => by
    cases Q with
    | nil => rfl
    | cons q r => simp only [List.singleton_append, sortedPos, Bool.and_eq_true] at h; exact h.2
  | p :: p' :: P, Q, h => by
    simp only [List.cons_append, sortedPos, Bool.and_eq_true] at h
    exact sortedPos_suffix (p' :: P) Q (by simpa using h.2)

/-- After `adv x`, every future hinge is beyond `y` once the first one is. -/
theorem future_ge {hs P : List (ℚ × ℚ)} {st : Agg} {A B y : ℚ} (hsort : sortedPos hs = true)
    (h : st.Inv A B hs P) (hy : ∀ p ∈ st.Q.head?, y ≤ p.2) : ∀ p ∈ st.Q, y ≤ p.2 := by
  obtain ⟨h1, -⟩ := h
  have hs' : sortedPos st.Q = true := sortedPos_suffix P st.Q (h1 ▸ hsort)
  intro p hp
  cases hQ : st.Q with
  | nil => rw [hQ] at hp; simp at hp
  | cons q r =>
    rw [hQ] at hp hs' hy
    have hq := hy q (by simp)
    rcases List.mem_cons.1 hp with hp | hp
    · rw [hp]; exact hq
    · exact le_trans hq (sortedPos_head q r hs' p hp)

/-! ## The profile on a split -/

theorem phiQ_split (A B : ℚ) (t : ℚ) :
    ∀ (P Q : List (ℚ × ℚ)), (∀ p ∈ P, p.2 ≤ t) → (∀ p ∈ Q, t ≤ p.2) →
      phiQ A B (P ++ Q) t = interOf A P + slopeOf B P * t
  | [], Q, _, hQ => by
    have : (Q.map fun p => p.1 * max 0 (t - p.2)).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      rw [max_eq_left (by linarith [hQ p hp]), mul_zero]
    simp [phiQ, interOf, slopeOf, this]
  | p :: P, Q, hP, hQ => by
    have ih := phiQ_split A B t P Q (fun q hq => hP q (by simp [hq])) hQ
    have hp : p.2 ≤ t := hP p (by simp)
    simp only [phiQ, List.cons_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [max_eq_right (by linarith)]
    simp only [interOf, slopeOf, List.map_cons, List.sum_cons] at ih ⊢
    linarith

/-! ## Cells -/

def headGe (Q : List (ℚ × ℚ)) (y : ℚ) : Bool :=
  match Q with
  | [] => true
  | p :: _ => decide (y ≤ p.2)

theorem headGe_spec {Q : List (ℚ × ℚ)} {y : ℚ} (h : headGe Q y = true) :
    ∀ p ∈ Q.head?, y ≤ p.2 := by
  cases Q with
  | nil => simp
  | cons q r => simp only [headGe, decide_eq_true_eq] at h; simpa using h

def cellFast (g S0 err : ℚ) (st : Agg) (c : Cell) : Bool :=
  headGe st.Q c.h &&
  cellOK g c.r c.α c.β c.l c.h (st.inter + st.slope * c.l) (st.inter + st.slope * c.h) &&
  decide (1 / S0 < c.α + c.β * c.l) &&
  (decide (1 / S0 < c.α + c.β * c.h) ||
    decide (c.h = 2) && decide (0 ≤ c.α + 2 * c.β) && decide (c.β < -1 / 2)) &&
  decide (-(st.inter + st.slope * c.l) * (g / (1 - 3 * g)) ≤ err) &&
  decide (-(st.inter + st.slope * c.h) * (g / (1 - 3 * g)) ≤ err)

def cellsFast (g S0 err : ℚ) : Agg → ℚ → List Cell → Bool
  | _, _, [] => false
  | st, s, [c] => decide (c.l = s) && decide (c.h = 2) && cellFast g S0 err (adv c.l st st.Q) c
  | st, s, c :: c' :: rest => decide (c.l = s) && cellFast g S0 err (adv c.l st st.Q) c &&
      cellsFast g S0 err (adv c.l st st.Q) c.h (c' :: rest)

theorem cellFast_good {g S0 A B err : ℚ} {hs : List (ℚ × ℚ)} (hsort : sortedPos hs = true)
    {st : Agg} {P : List (ℚ × ℚ)} {c : Cell} (hinv : st.Inv A B hs P)
    (hP : ∀ p ∈ P, p.2 ≤ c.l) (hlt : c.l < c.h) (h : cellFast g S0 err st c = true) :
    cellGood g S0 A B err hs c = true := by
  simp only [cellFast, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hhead, hok⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have hQ := future_ge hsort hinv (headGe_spec hhead)
  obtain ⟨hsplit, -, -, hint, hsl, -, -⟩ := hinv
  have hQl : ∀ p ∈ st.Q, c.l ≤ p.2 := fun p hp => le_trans hlt.le (hQ p hp)
  have hPh : ∀ p ∈ P, p.2 ≤ c.h := fun p hp => le_trans (hP p hp) hlt.le
  have el : phiQ A B hs c.l = st.inter + st.slope * c.l := by
    rw [hsplit, phiQ_split A B c.l P st.Q hP hQl, hint, hsl]
  have eh : phiQ A B hs c.h = st.inter + st.slope * c.h := by
    rw [hsplit, phiQ_split A B c.h P st.Q hPh hQ, hint, hsl]
  have hall : hs.all (fun p => decide (p.2 ≤ c.l ∨ c.h ≤ p.2)) = true := by
    rw [List.all_eq_true]
    intro p hp
    rw [hsplit] at hp
    rcases List.mem_append.1 hp with hp | hp
    · exact decide_eq_true (Or.inl (hP p hp))
    · exact decide_eq_true (Or.inr (hQ p hp))
  simp only [cellGood, el, eh, hok, hall, h1, h2, h3, h4, Bool.and_self]

theorem cellOK_lt {g r α β l h yl yh : ℚ} (hc : cellOK g r α β l h yl yh = true) : l < h := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc.1.1.1.1.1.1.2

theorem cellFast_lt {g S0 err : ℚ} {st : Agg} {c : Cell} (h : cellFast g S0 err st c = true) :
    c.l < c.h := by
  simp only [cellFast, Bool.and_eq_true] at h
  exact cellOK_lt h.1.1.1.1.2

theorem cellsFast_sound {g S0 A B err : ℚ} {hs : List (ℚ × ℚ)} (hsort : sortedPos hs = true) :
    ∀ (cs : List Cell) (st : Agg) (P : List (ℚ × ℚ)) (s : ℚ), st.Inv A B hs P →
      (∀ p ∈ P, p.2 ≤ s) → cellsFast g S0 err st s cs = true →
      cellsFrom (cellGood g S0 A B err hs) s cs = true
  | [], _, _, _, _, _, h => by simp [cellsFast] at h
  | [c], st, P, s, hinv, hP, h => by
    simp only [cellsFast, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hh⟩, hc⟩ := h
    obtain ⟨P', hinv', hP', -⟩ := adv_inv A B hs c.l st.Q st P rfl hinv
      (fun p hp => hl ▸ hP p hp)
    simp only [cellsFrom, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hl, hh⟩, cellFast_good hsort hinv' hP' (cellFast_lt hc) hc⟩
  | c :: c' :: rest, st, P, s, hinv, hP, h => by
    simp only [cellsFast, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hc⟩, hrest⟩ := h
    obtain ⟨P', hinv', hP', -⟩ := adv_inv A B hs c.l st.Q st P rfl hinv
      (fun p hp => hl ▸ hP p hp)
    have hlt := cellFast_lt hc
    simp only [cellsFrom, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hl, cellFast_good hsort hinv' hP' hlt hc⟩,
      cellsFast_sound hsort (c' :: rest) _ P' c.h hinv' (fun p hp => le_trans (hP' p hp) hlt.le)
        hrest⟩

/-! ## Pieces -/

def pieceFast (f : ℕ) (pr : Prof) (st : Agg) (pc : Piece) : Bool :=
  decide (st.k = pc.k) && headGe st.Q pc.h &&
  decide (pc.l < pc.h) && decide (0 ≤ pc.l) && decide (pc.h ≤ 2) &&
  decide (0 ≤ pc.B1) && decide (pc.B0 + pr.err ≤ pr.A / 2) && decide (0 ≤ pr.err) &&
  decide (0 ≤ pr.C) && decide (0 ≤ pr.u0) && decide (0 ≤ pr.u1) && decide (0 < pr.u) &&
  certRec f (integralP st.I pc.A0 pc.A1) pc.l pc.h &&
  (if pc.l < pr.u then
    certRec f (tailTP st.I pr.A st.inter st.slope pr.err st.neg st.mom pc.A0 pc.A1 pc.B0 pc.B1
      pr.C pr.u0 pr.u1) pc.l (min pc.h pr.u) else true) &&
  (if pr.u < pc.h then
    certRec f (tailUP st.I pr.A st.inter st.slope pr.err st.neg st.mom pc.A0 pc.A1 pc.B0 pc.B1
      pr.C pr.u0 pr.u1 pr.u) (max pc.l pr.u) pc.h else true)

def walkFast (f : ℕ) (pr : Prof) : Agg → ℚ → List Piece → Bool
  | _, _, [] => false
  | st, s, [pc] => decide (pc.l = s) && decide (pc.h = 2) && (adv pc.l st st.Q).Q.isEmpty &&
      pieceFast f pr (adv pc.l st st.Q) pc
  | st, s, pc :: pc' :: rest => decide (pc.l = s) && pieceFast f pr (adv pc.l st st.Q) pc &&
      walkFast f pr (adv pc.l st st.Q) pc.h (pc' :: rest)

theorem pieceFast_ok {f : ℕ} {pr : Prof} (hsort : sortedPos pr.hs = true) {st : Agg}
    {P : List (ℚ × ℚ)} {pc : Piece} (hinv : st.Inv pr.A pr.B pr.hs P) (hP : ∀ p ∈ P, p.2 ≤ pc.l)
    (h : pieceFast f pr st pc = true) :
    pieceOK f pr pc = true ∧ pr.Q pc = st.Q ∧ pc.l < pc.h := by
  have h' := h
  simp only [pieceFast, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hhead⟩, hlh⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h'
  have hQ := future_ge hsort hinv (headGe_spec hhead)
  obtain ⟨hsplit, hlen, hI, hint, hsl, hneg, hmom⟩ := hinv
  have hPeq : pr.P pc = P := by
    simp only [Prof.P, hsplit, ← hk, hlen, List.take_left']
  have hQeq : pr.Q pc = st.Q := by
    simp only [Prof.Q, hsplit, ← hk, hlen, List.drop_left']
  refine ⟨?_, hQeq, hlh⟩
  have hPall : P.all (fun p => decide (p.2 ≤ pc.l)) = true := by
    rw [List.all_eq_true]; exact fun p hp => decide_eq_true (hP p hp)
  have hQall : (pr.Q pc).all (fun p => decide (pc.h ≤ p.2)) = true := by
    rw [hQeq, List.all_eq_true]; exact fun p hp => decide_eq_true (hQ p hp)
  have hIeq : pr.I pc = st.I := by rw [Prof.I, hPeq, hI]
  simp only [pieceFast, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩ :=
    h
  simp only [pieceOK, hPall, hQall, hIeq, hPeq, ← hint, ← hsl, ← hneg, ← hmom, a1, a2, a3, a4, a5,
    a6, a7, a8, a9, a10, a11, a12, a13, Bool.and_self]

theorem walkFast_sound {f : ℕ} {pr : Prof} (hsort : sortedPos pr.hs = true) :
    ∀ (ps : List Piece) (st : Agg) (P : List (ℚ × ℚ)) (s : ℚ), st.Inv pr.A pr.B pr.hs P →
      (∀ p ∈ P, p.2 ≤ s) → walkFast f pr st s ps = true → walkFrom f pr s ps = true
  | [], _, _, _, _, _, h => by simp [walkFast] at h
  | [pc], st, P, s, hinv, hP, h => by
    simp only [walkFast, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hl, hh⟩, hQe⟩, hc⟩ := h
    obtain ⟨P', hinv', hP', -⟩ := adv_inv pr.A pr.B pr.hs pc.l st.Q st P rfl hinv
      (fun p hp => hl ▸ hP p hp)
    obtain ⟨hok, hQ, -⟩ := pieceFast_ok hsort hinv' hP' hc
    simp only [walkFrom, Bool.and_eq_true, decide_eq_true_eq, hQ]
    exact ⟨⟨⟨hl, hh⟩, hQe⟩, hok⟩
  | pc :: pc' :: rest, st, P, s, hinv, hP, h => by
    simp only [walkFast, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hc⟩, hrest⟩ := h
    obtain ⟨P', hinv', hP', -⟩ := adv_inv pr.A pr.B pr.hs pc.l st.Q st P rfl hinv
      (fun p hp => hl ▸ hP p hp)
    obtain ⟨hok, -, hlt⟩ := pieceFast_ok hsort hinv' hP' hc
    simp only [walkFrom, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hl, hok⟩, walkFast_sound hsort (pc' :: rest) _ P' pc.h hinv'
      (fun p hp => le_trans (hP' p hp) hlt.le) hrest⟩

/-! ## The fast certificate -/

def certFast (c : Cert) : Bool :=
  decide (0 < c.g) && decide (3 * c.g < 1) && decide (1 ≤ c.S0) && decide (0 ≤ c.err) &&
  c.hs.all (fun p => decide (0 ≤ p.2)) &&
  decide (0 ≤ c.u0) && decide (0 ≤ c.u1) && decide ((c.u0 + 2 * c.u1) / c.S0 ^ 2 < 1) &&
  decide (1 / (1 - (c.u0 + 2 * c.u1) / c.S0 ^ 2) ≤ c.C) &&
  sortedPos c.hs &&
  cellsFast c.g c.S0 c.err (Agg.init c.A c.B c.hs) 0 c.cells &&
  walkFast c.fuel c.prof (Agg.init c.A c.B c.hs) 0 c.pieces

theorem certFast_sound {c : Cert} (h : certFast c = true) : certOK c = true := by
  simp only [certFast, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, hsort⟩, hcells⟩, hwalk⟩ := h
  have hc := cellsFast_sound hsort c.cells _ [] 0 (Agg.init_inv c.A c.B c.hs) (by simp) hcells
  have hw := walkFast_sound (pr := c.prof) hsort c.pieces _ [] 0 (Agg.init_inv c.A c.B c.hs)
    (by simp) hwalk
  simp only [certOK, h1, h2, h3, h4, h5, h6, h7, h8, h9, hc, walkOK, hw, Bool.and_self]

end PoissonReserve.Paper1
