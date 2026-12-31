import OMAReductions.R_bb25_3rb1lb_R1

-- Step bb25-3rb1lb.R1.H1: state B never reads 0 immediately right of 3 1.
-- Proved via a closed finite-state tape language (2-cell left window, 1-cell right window)
-- with 15 left states, 4 right states, and 216 abstract configurations, holding from step 0.

namespace OMA.P_bb25_3rb1lb_R1_H1
open OMA.S_bb25_3rb1lb
open State Symbol

inductive QL where
  | lNil | l02 | l03 | l1 | l12 | l13 | l2 | l20 | l21 | l22 | l23 | l3 | l30 | l32 | l33
  deriving DecidableEq

inductive QR where
  | rNil | r1 | r2 | r4
  deriving DecidableEq

private def allStates : List State := [.A, .B]
private def allSymbols : List Symbol := [.s0, .s1, .s2, .s3, .s4]
private def allQL : List QL := [.lNil, .l02, .l03, .l1, .l12, .l13, .l2, .l20, .l21, .l22, .l23, .l3, .l30, .l32, .l33]
private def allQR : List QR := [.rNil, .r1, .r2, .r4]

private def pushL : QL → Symbol → Option QL
  | .lNil, .s1 => some .l1
  | .lNil, .s2 => some .l2
  | .lNil, .s3 => some .l3
  | .l02, .s2 => some .l20
  | .l02, .s3 => some .l30
  | .l03, .s2 => some .l20
  | .l03, .s3 => some .l30
  | .l1, .s2 => some .l21
  | .l12, .s2 => some .l21
  | .l13, .s2 => some .l21
  | .l2, .s2 => some .l22
  | .l2, .s3 => some .l32
  | .l20, .s2 => some .l22
  | .l20, .s3 => some .l32
  | .l21, .s0 => some .l02
  | .l21, .s1 => some .l12
  | .l21, .s2 => some .l22
  | .l21, .s3 => some .l32
  | .l22, .s0 => some .l02
  | .l22, .s1 => some .l12
  | .l22, .s2 => some .l22
  | .l22, .s3 => some .l32
  | .l23, .s0 => some .l02
  | .l23, .s1 => some .l12
  | .l23, .s2 => some .l22
  | .l23, .s3 => some .l32
  | .l3, .s2 => some .l23
  | .l30, .s0 => some .l03
  | .l30, .s1 => some .l13
  | .l30, .s2 => some .l23
  | .l30, .s3 => some .l33
  | .l32, .s0 => some .l03
  | .l32, .s1 => some .l13
  | .l32, .s2 => some .l23
  | .l32, .s3 => some .l33
  | .l33, .s2 => some .l23
  | _, _ => none

private def pushR : QR → Symbol → Option QR
  | .rNil, .s1 => some .r1
  | .rNil, .s2 => some .r2
  | .r1, .s1 => some .r1
  | .r1, .s2 => some .r2
  | .r1, .s4 => some .r4
  | .r2, .s1 => some .r1
  | .r4, .s1 => some .r1
  | .r4, .s2 => some .r2
  | .r4, .s4 => some .r4
  | _, _ => none

private def good : State → QL → Symbol → QR → Bool
  | .A, .lNil, .s0, .rNil => true
  | .A, .lNil, .s0, .r1 => true
  | .A, .lNil, .s0, .r2 => true
  | .A, .lNil, .s1, .r1 => true
  | .A, .lNil, .s1, .r2 => true
  | .A, .lNil, .s2, .r1 => true
  | .A, .lNil, .s3, .r1 => true
  | .A, .l02, .s1, .rNil => true
  | .A, .l02, .s1, .r1 => true
  | .A, .l02, .s1, .r2 => true
  | .A, .l02, .s1, .r4 => true
  | .A, .l02, .s2, .r1 => true
  | .A, .l02, .s3, .r1 => true
  | .A, .l02, .s3, .r2 => true
  | .A, .l02, .s4, .r1 => true
  | .A, .l02, .s4, .r4 => true
  | .A, .l03, .s1, .rNil => true
  | .A, .l03, .s1, .r1 => true
  | .A, .l03, .s1, .r2 => true
  | .A, .l03, .s1, .r4 => true
  | .A, .l03, .s2, .r1 => true
  | .A, .l03, .s3, .r1 => true
  | .A, .l03, .s3, .r2 => true
  | .A, .l03, .s4, .r1 => true
  | .A, .l03, .s4, .r4 => true
  | .A, .l1, .s2, .r1 => true
  | .A, .l1, .s2, .r2 => true
  | .A, .l12, .s2, .r1 => true
  | .A, .l12, .s2, .r2 => true
  | .A, .l13, .s2, .r1 => true
  | .A, .l13, .s2, .r2 => true
  | .A, .l2, .s1, .rNil => true
  | .A, .l2, .s1, .r1 => true
  | .A, .l2, .s1, .r2 => true
  | .A, .l2, .s1, .r4 => true
  | .A, .l2, .s2, .r1 => true
  | .A, .l2, .s2, .r2 => true
  | .A, .l2, .s3, .r1 => true
  | .A, .l2, .s3, .r2 => true
  | .A, .l20, .s1, .rNil => true
  | .A, .l20, .s1, .r1 => true
  | .A, .l20, .s1, .r2 => true
  | .A, .l20, .s1, .r4 => true
  | .A, .l20, .s2, .rNil => true
  | .A, .l20, .s2, .r1 => true
  | .A, .l20, .s2, .r2 => true
  | .A, .l20, .s2, .r4 => true
  | .A, .l20, .s3, .r1 => true
  | .A, .l20, .s3, .r2 => true
  | .A, .l21, .s0, .r1 => true
  | .A, .l21, .s1, .r1 => true
  | .A, .l21, .s2, .r1 => true
  | .A, .l21, .s2, .r2 => true
  | .A, .l21, .s3, .r1 => true
  | .A, .l21, .s3, .r2 => true
  | .A, .l22, .s0, .r1 => true
  | .A, .l22, .s1, .rNil => true
  | .A, .l22, .s1, .r1 => true
  | .A, .l22, .s1, .r2 => true
  | .A, .l22, .s1, .r4 => true
  | .A, .l22, .s2, .rNil => true
  | .A, .l22, .s2, .r1 => true
  | .A, .l22, .s2, .r2 => true
  | .A, .l22, .s2, .r4 => true
  | .A, .l22, .s3, .r1 => true
  | .A, .l22, .s3, .r2 => true
  | .A, .l23, .s0, .r1 => true
  | .A, .l23, .s1, .rNil => true
  | .A, .l23, .s1, .r1 => true
  | .A, .l23, .s1, .r2 => true
  | .A, .l23, .s1, .r4 => true
  | .A, .l23, .s2, .r1 => true
  | .A, .l23, .s2, .r2 => true
  | .A, .l23, .s3, .r1 => true
  | .A, .l23, .s3, .r2 => true
  | .A, .l3, .s2, .r1 => true
  | .A, .l3, .s2, .r2 => true
  | .A, .l30, .s0, .r1 => true
  | .A, .l30, .s1, .r1 => true
  | .A, .l30, .s2, .r1 => true
  | .A, .l30, .s2, .r2 => true
  | .A, .l30, .s3, .r1 => true
  | .A, .l32, .s0, .r1 => true
  | .A, .l32, .s1, .r1 => true
  | .A, .l32, .s2, .r1 => true
  | .A, .l32, .s2, .r2 => true
  | .A, .l32, .s3, .r1 => true
  | .A, .l33, .s2, .r1 => true
  | .A, .l33, .s2, .r2 => true
  | .B, .lNil, .s0, .r1 => true
  | .B, .lNil, .s0, .r4 => true
  | .B, .lNil, .s1, .r1 => true
  | .B, .lNil, .s2, .r1 => true
  | .B, .lNil, .s2, .r4 => true
  | .B, .lNil, .s3, .r1 => true
  | .B, .l02, .s2, .r1 => true
  | .B, .l02, .s2, .r4 => true
  | .B, .l02, .s3, .r1 => true
  | .B, .l02, .s3, .r4 => true
  | .B, .l03, .s2, .r1 => true
  | .B, .l03, .s2, .r4 => true
  | .B, .l03, .s3, .r1 => true
  | .B, .l03, .s3, .r4 => true
  | .B, .l1, .s0, .rNil => true
  | .B, .l1, .s1, .rNil => true
  | .B, .l1, .s1, .r1 => true
  | .B, .l1, .s1, .r2 => true
  | .B, .l1, .s1, .r4 => true
  | .B, .l1, .s2, .rNil => true
  | .B, .l1, .s2, .r1 => true
  | .B, .l1, .s2, .r4 => true
  | .B, .l12, .s1, .rNil => true
  | .B, .l12, .s1, .r1 => true
  | .B, .l12, .s1, .r2 => true
  | .B, .l12, .s1, .r4 => true
  | .B, .l12, .s2, .r1 => true
  | .B, .l12, .s2, .r4 => true
  | .B, .l13, .s1, .rNil => true
  | .B, .l13, .s1, .r1 => true
  | .B, .l13, .s1, .r2 => true
  | .B, .l13, .s1, .r4 => true
  | .B, .l13, .s2, .r1 => true
  | .B, .l13, .s2, .r4 => true
  | .B, .l2, .s1, .rNil => true
  | .B, .l2, .s1, .r1 => true
  | .B, .l2, .s1, .r2 => true
  | .B, .l2, .s1, .r4 => true
  | .B, .l2, .s2, .r1 => true
  | .B, .l2, .s2, .r4 => true
  | .B, .l2, .s3, .r1 => true
  | .B, .l2, .s3, .r4 => true
  | .B, .l20, .s2, .r1 => true
  | .B, .l20, .s2, .r4 => true
  | .B, .l20, .s3, .r1 => true
  | .B, .l20, .s3, .r4 => true
  | .B, .l21, .s0, .rNil => true
  | .B, .l21, .s0, .r1 => true
  | .B, .l21, .s0, .r4 => true
  | .B, .l21, .s1, .rNil => true
  | .B, .l21, .s1, .r1 => true
  | .B, .l21, .s1, .r2 => true
  | .B, .l21, .s1, .r4 => true
  | .B, .l21, .s2, .rNil => true
  | .B, .l21, .s2, .r1 => true
  | .B, .l21, .s2, .r4 => true
  | .B, .l21, .s3, .r1 => true
  | .B, .l21, .s3, .r4 => true
  | .B, .l21, .s4, .r1 => true
  | .B, .l21, .s4, .r4 => true
  | .B, .l22, .s0, .rNil => true
  | .B, .l22, .s0, .r1 => true
  | .B, .l22, .s0, .r4 => true
  | .B, .l22, .s1, .rNil => true
  | .B, .l22, .s1, .r1 => true
  | .B, .l22, .s1, .r2 => true
  | .B, .l22, .s1, .r4 => true
  | .B, .l22, .s2, .rNil => true
  | .B, .l22, .s2, .r1 => true
  | .B, .l22, .s2, .r4 => true
  | .B, .l22, .s3, .r1 => true
  | .B, .l22, .s3, .r4 => true
  | .B, .l22, .s4, .r1 => true
  | .B, .l22, .s4, .r4 => true
  | .B, .l23, .s0, .rNil => true
  | .B, .l23, .s0, .r1 => true
  | .B, .l23, .s0, .r4 => true
  | .B, .l23, .s1, .rNil => true
  | .B, .l23, .s1, .r1 => true
  | .B, .l23, .s1, .r2 => true
  | .B, .l23, .s1, .r4 => true
  | .B, .l23, .s2, .rNil => true
  | .B, .l23, .s2, .r1 => true
  | .B, .l23, .s2, .r4 => true
  | .B, .l23, .s3, .r1 => true
  | .B, .l23, .s3, .r4 => true
  | .B, .l23, .s4, .r1 => true
  | .B, .l23, .s4, .r4 => true
  | .B, .l3, .s1, .rNil => true
  | .B, .l3, .s1, .r1 => true
  | .B, .l3, .s1, .r2 => true
  | .B, .l3, .s1, .r4 => true
  | .B, .l3, .s2, .rNil => true
  | .B, .l3, .s2, .r1 => true
  | .B, .l3, .s2, .r4 => true
  | .B, .l30, .s0, .rNil => true
  | .B, .l30, .s0, .r1 => true
  | .B, .l30, .s0, .r4 => true
  | .B, .l30, .s1, .rNil => true
  | .B, .l30, .s1, .r1 => true
  | .B, .l30, .s1, .r2 => true
  | .B, .l30, .s1, .r4 => true
  | .B, .l30, .s2, .rNil => true
  | .B, .l30, .s2, .r1 => true
  | .B, .l30, .s2, .r4 => true
  | .B, .l30, .s3, .r1 => true
  | .B, .l30, .s4, .r1 => true
  | .B, .l30, .s4, .r4 => true
  | .B, .l32, .s0, .rNil => true
  | .B, .l32, .s0, .r1 => true
  | .B, .l32, .s0, .r4 => true
  | .B, .l32, .s1, .rNil => true
  | .B, .l32, .s1, .r1 => true
  | .B, .l32, .s1, .r2 => true
  | .B, .l32, .s1, .r4 => true
  | .B, .l32, .s2, .rNil => true
  | .B, .l32, .s2, .r1 => true
  | .B, .l32, .s2, .r4 => true
  | .B, .l32, .s3, .r1 => true
  | .B, .l32, .s4, .r1 => true
  | .B, .l32, .s4, .r4 => true
  | .B, .l33, .s1, .rNil => true
  | .B, .l33, .s1, .r1 => true
  | .B, .l33, .s1, .r2 => true
  | .B, .l33, .s1, .r4 => true
  | .B, .l33, .s2, .r1 => true
  | .B, .l33, .s2, .r4 => true
  | _, _, _, _ => false

private inductive LeftOk : QL → List Symbol → Prop where
  | nil : LeftOk .lNil []
  | cons {p q : QL} {w : Symbol} {l : List Symbol} :
      pushL p w = some q → LeftOk p l → LeftOk q (w :: l)

private inductive RightOk : QR → List Symbol → Prop where
  | nil : RightOk .rNil []
  | cons {p q : QR} {w : Symbol} {r : List Symbol} :
      pushR p w = some q → RightOk p r → RightOk q (w :: r)

private lemma mem_allStates (q : State) : q ∈ allStates := by cases q <;> simp [allStates]
private lemma mem_allSymbols (s : Symbol) : s ∈ allSymbols := by cases s <;> simp [allSymbols]
private lemma mem_allQL (ql : QL) : ql ∈ allQL := by cases ql <;> decide
private lemma mem_allQR (qr : QR) : qr ∈ allQR := by cases qr <;> decide

private def checkRightPush : Bool :=
  allStates.all fun q => allQL.all fun ql => allSymbols.all fun h => allQR.all fun qr =>
    if good q ql h qr then
      match table q h with
      | some (w, true, nq) =>
        match pushL ql w with
        | none => false
        | some nql =>
          (if qr == .rNil then good nq nql .s0 .rNil else true) &&
          allQR.all fun qr' => allSymbols.all fun h' =>
            if pushR qr' h' == some qr then good nq nql h' qr' else true
      | _ => true
    else true

private def checkLeftPush : Bool :=
  allStates.all fun q => allQL.all fun ql => allSymbols.all fun h => allQR.all fun qr =>
    if good q ql h qr then
      match table q h with
      | some (w, false, nq) =>
        match pushR qr w with
        | none => false
        | some nqr =>
          (if ql == .lNil then good nq .lNil .s0 nqr else true) &&
          allQL.all fun ql' => allSymbols.all fun h' =>
            if pushL ql' h' == some ql then good nq ql' h' nqr else true
      | _ => true
    else true

private def checkNoH1 : Bool :=
  allQL.all fun p2 => allQL.all fun p1 => allQL.all fun ql => allQR.all fun qr =>
    if pushL p2 .s3 == some p1 && pushL p1 .s1 == some ql then !good .B ql .s0 qr else true

private lemma checkRightPush_eq : checkRightPush = true := by decide
private lemma checkLeftPush_eq : checkLeftPush = true := by decide
private lemma checkNoH1_eq : checkNoH1 = true := by decide

private lemma step_right_ok {q nq : State} {ql : QL} {h w : Symbol} {qr : QR} {l r : List Symbol}
    (hg : good q ql h qr = true) (ht : table q h = some (w, true, nq))
    (hl : LeftOk ql l) (hr : RightOk qr r) :
    ∃ nql nqr, good nq nql (r.headD .s0) nqr = true ∧ LeftOk nql (w :: l) ∧ RightOk nqr r.tail := by
  have hchk := checkRightPush_eq
  simp only [checkRightPush, List.all_eq_true] at hchk
  have h1 := hchk q (mem_allStates q) ql (mem_allQL ql) h (mem_allSymbols h) qr (mem_allQR qr)
  rw [hg, if_pos rfl, ht] at h1
  dsimp only at h1
  cases hp : pushL ql w with
  | none => simp [hp] at h1
  | some nql =>
    rw [hp] at h1
    dsimp only at h1
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    rcases h1 with ⟨hnil, hcons⟩
    cases hr with
    | nil =>
      simp only [beq_self_eq_true, ↓reduceIte] at hnil
      exact ⟨nql, .rNil, hnil, LeftOk.cons hp hl, RightOk.nil⟩
    | @cons qr' _ h' rt hpr hrt =>
      have h2 := hcons qr' (mem_allQR qr') h' (mem_allSymbols h')
      rw [hpr] at h2
      simp only [beq_self_eq_true, ↓reduceIte] at h2
      exact ⟨nql, qr', h2, LeftOk.cons hp hl, hrt⟩

private lemma step_left_ok {q nq : State} {ql : QL} {h w : Symbol} {qr : QR} {l r : List Symbol}
    (hg : good q ql h qr = true) (ht : table q h = some (w, false, nq))
    (hl : LeftOk ql l) (hr : RightOk qr r) :
    ∃ nql nqr, good nq nql (l.headD .s0) nqr = true ∧ LeftOk nql l.tail ∧ RightOk nqr (w :: r) := by
  have hchk := checkLeftPush_eq
  simp only [checkLeftPush, List.all_eq_true] at hchk
  have h1 := hchk q (mem_allStates q) ql (mem_allQL ql) h (mem_allSymbols h) qr (mem_allQR qr)
  rw [hg, if_pos rfl, ht] at h1
  dsimp only at h1
  cases hp : pushR qr w with
  | none => simp [hp] at h1
  | some nqr =>
    rw [hp] at h1
    dsimp only at h1
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    rcases h1 with ⟨hnil, hcons⟩
    cases hl with
    | nil =>
      simp only [beq_self_eq_true, ↓reduceIte] at hnil
      exact ⟨.lNil, nqr, hnil, LeftOk.nil, RightOk.cons hp hr⟩
    | @cons ql' _ h' lt hpl hlt =>
      have h2 := hcons ql' (mem_allQL ql') h' (mem_allSymbols h')
      rw [hpl] at h2
      simp only [beq_self_eq_true, ↓reduceIte] at h2
      exact ⟨ql', nqr, h2, hlt, RightOk.cons hp hr⟩

private def Good (c : Cfg) : Prop :=
  ∃ ql qr, good c.q ql c.h qr = true ∧ LeftOk ql c.l ∧ RightOk qr c.r

private lemma good_step {c d : Cfg} (hc : Good c) (hs : step c = some d) : Good d := by
  rcases c with ⟨q, l, h, r⟩
  rcases hc with ⟨ql, qr, hg, hl, hr⟩
  unfold step at hs
  cases ht : table q h with
  | none => rw [ht] at hs; cases hs
  | some t =>
    rcases t with ⟨w, dir, nq⟩
    rw [ht] at hs
    cases dir with
    | true =>
      cases hs
      exact step_right_ok hg ht hl hr
    | false =>
      cases hs
      exact step_left_ok hg ht hl hr

private lemma good_run (n : ℕ) : ∀ c, run n = some c → Good c := by
  induction n with
  | zero =>
    intro c hc
    cases hc
    exact ⟨.lNil, .rNil, rfl, LeftOk.nil, RightOk.nil⟩
  | succ n ih =>
    intro c hc
    rw [run, Option.bind_eq_some_iff] at hc
    rcases hc with ⟨b, hb, hs⟩
    exact good_step (ih b hb) hs

private lemma no_h1 {l r : List Symbol} (hg : Good ⟨B, s1 :: s3 :: l, s0, r⟩) : False := by
  rcases hg with ⟨ql, qr, hg, hl, _⟩
  cases hl with
  | @cons p1 _ _ _ hp1 hl1 =>
    cases hl1 with
    | @cons p2 _ _ _ hp2 _ =>
      have hchk := checkNoH1_eq
      simp only [checkNoH1, List.all_eq_true] at hchk
      have h1 := hchk p2 (mem_allQL p2) p1 (mem_allQL p1) ql (mem_allQL ql) qr (mem_allQR qr)
      rw [hp2, hp1] at h1
      simp [hg] at h1

end OMA.P_bb25_3rb1lb_R1_H1

open OMA.S_bb25_3rb1lb OMA.P_bb25_3rb1lb_R1_H1 State Symbol in
theorem OMA.solution : OMA.R_bb25_3rb1lb_R1.H1 := by
  intro n l r h
  exact no_h1 (good_run n _ h)
