import OMAReductions.R_bb25_3rb1lb_R1

-- Step bb25-3rb1lb.R1.H1: state B never reads 0 immediately right of 3 1.
-- Based on @csjune's two-sided invariant (#408119). Merging left
-- contexts with the same relevant extensions and recomputing the
-- closure needs only four left classes and three right classes.
-- lSingle marks an initial 1 or 3. lLow includes 1 above a 3.
-- B reading 0 is excluded throughout lLow, for every right class.
namespace OMA.P_bb25_3rb1lb_R1_H1
open OMA.S_bb25_3rb1lb
open State Symbol

inductive QL where
  | lNil | lSingle | lLow | lHigh
  deriving DecidableEq

inductive QR where
  | rNil | rSmall | rFour
  deriving DecidableEq

private def allStates : List State := [.A, .B]
private def allSymbols : List Symbol := [.s0, .s1, .s2, .s3, .s4]
private def allQL : List QL := [.lNil, .lSingle, .lLow, .lHigh]
private def allQR : List QR := [.rNil, .rSmall, .rFour]

private def pushL : QL → Symbol → Option QL
  | .lNil, .s1 | .lNil, .s3 => some .lSingle
  | .lNil, .s2 | .lHigh, .s0 | .lHigh, .s1 => some .lLow
  | _, .s2 | .lLow, .s3 | .lHigh, .s3 => some .lHigh
  | _, _ => none

private def pushR : QR → Symbol → Option QR
  | _, .s1 | _, .s2 => some .rSmall
  | .rSmall, .s4 | .rFour, .s4 => some .rFour
  | _, _ => none

-- These cases describe exactly the 57 abstract configurations.
private def good : State → QL → Symbol → QR → Bool
  | A, .lNil, s0, .rNil => true
  | A, .lNil, s4, _ => false
  | A, .lNil, _, r | A, .lSingle, s2, r => r == .rSmall
  | A, .lSingle, _, _ => false
  | A, .lHigh, s0, r | A, _, s3, r => r == .rSmall
  | A, _, s1, _ | A, _, s2, _ => true
  | A, .lLow, s4, r => r != .rNil
  | B, .lNil, s0, r | B, .lNil, s2, r => r != .rNil
  | B, .lNil, s1, r | B, .lNil, s3, r => r == .rSmall
  | B, .lSingle, s0, r => r == .rNil
  | B, .lHigh, s0, _ | B, _, s1, _ | B, _, s2, _ => true
  | B, .lHigh, s3, r | B, .lLow, s3, r | B, .lHigh, s4, r => r != .rNil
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

