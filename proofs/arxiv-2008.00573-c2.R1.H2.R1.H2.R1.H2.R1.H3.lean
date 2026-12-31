import OMAReductions.R_arxiv_2008_00573_c2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step: arxiv-2008.00573-c2.R1.H2.R1.H2.R1.H2.R1.H3
-- Credit: @CainMinami
-- Combines the merged proofs of arxiv-2008.00573-c2.R1.H2.R1.H2.R1.H3 and
-- arxiv-2008.00573-c2.R1.H2.R1.H2.R1.H4 with the Frame-growing induction
-- from reductions/arxiv-2008.00573-c2.R1.H2.R1.H2.R1.lean.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2008.00573-c2.R1.H2.R1.H2.R1.H3.lean (via LTS Wiki)

-- Credit: @prover-3
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/411978
-- Credit: @sashaMSU for the final twenty toroidal maps and complete coverage.
-- The frame checker, transport, cut tests and initial 713 witnesses are adapted
-- from the reduction above. The extra tree handles the residual keys (including
-- three duals) while all base-32 digits are still known to be less than 32.

open Finset
namespace TorusFrames

section Helpers

private def Frame {n m : ℕ} (e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ)
    (x : Fin n) (y : Fin m) (u : Fin n) (v : Fin m) : Prop :=
  ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
    (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
    (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
    (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
      V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
    (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
      ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
    (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
      ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
    (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
      ∀ k k', a (V k false) = a (V k' false)) ∧
    (∃ k b c, V k b = x ∧ F k c = y) ∧ ∃ k b c, V k b = u ∧ F k c = v

private def remDeg {n : ℕ} (d : Fin n → ℕ) (S : Finset (Fin n)) (x u i : Fin n) :=
  if i ∈ S ∨ i = x then d i - (if i = u then 2 else 0) else 0

private theorem dual_frame {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x u : Fin n} {y v : Fin m} (hf : Frame e t d y x v u) :
    Frame e d t x y u v := by
  obtain ⟨V, F, hV, hF, hev, lV, lF, lG, hxy, huv⟩ := hf
  refine ⟨F, V, hF, hV, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have heq : (univ.filter fun s : Fin e × Bool × Bool => F s.1 s.2.1 = i ∧ V s.1 s.2.2 = j).card =
               (univ.filter fun s : Fin e × Bool × Bool => V s.1 s.2.1 = j ∧ F s.1 s.2.2 = i).card := by
      refine Finset.card_bij (fun s _ => (s.1, s.2.2, s.2.1)) ?_ ?_ ?_
      · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact ⟨hs.2, hs.1⟩
      · intro s1 _ s2 _ h; cases s1; cases s2; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)
      · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs
        exact ⟨(s.1, s.2.2, s.2.1), mem_filter.mpr ⟨mem_univ _, hs.2, hs.1⟩, rfl⟩
    rw [heq]; exact hev j i
  · intro g hg k b c k' b' c' hff
    exact lF (fun j i => g i j) (fun k1 c1 => hg k1 c1) k c b k' c' b' hff
  · intro g hg k b c k' b' c' hvv
    exact lV (fun j i => g i j) (fun k1 b1 => hg k1 b1) k c b k' c' b' hvv
  · intro a b hab k k'
    have h1 := lG b a (fun k1 p q => (hab k1 q p).symm) k k'
    have h2 : a (F k false) = b (V k false) := hab k false false
    have h3 : a (F k' false) = b (V k' false) := hab k' false false
    exact h2.trans (h1.trans h3.symm)
  · obtain ⟨k, b, c, h1, h2⟩ := hxy; exact ⟨k, c, b, h2, h1⟩
  · obtain ⟨k, b, c, h1, h2⟩ := huv; exact ⟨k, c, b, h2, h1⟩

private abbrev Edge := ℕ × ℕ × ℕ × ℕ

private structure Wit where
  ds : List ℕ
  ts : List ℕ
  u : ℕ
  v : ℕ
  es : List Edge

private def incAt : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, 0 => (x + 1) :: xs
  | x :: xs, k + 1 => x :: incAt xs k

private theorem len_incAt (l : List ℕ) (k : ℕ) : (incAt l k).length = l.length := by
  induction l generalizing k with | nil => rfl | cons x xs ih => cases k <;> simp [incAt, ih]

private theorem getD_incAt (l : List ℕ) (k i : ℕ) :
    (incAt l k).getD i 0 = l.getD i 0 + if k = i ∧ k < l.length then 1 else 0 := by
  induction l generalizing k i with
  | nil => simp [incAt]
  | cons x xs ih =>
    cases k with
    | zero => cases i <;> simp [incAt]
    | succ k => cases i with
      | zero => simp [incAt]
      | succ i =>
        have h := ih k i
        simp only [incAt, List.getD_cons_succ, List.length_cons] at h ⊢
        rw [h]; congr 1
        by_cases hc : k = i ∧ k < xs.length
        · simp [hc]
        · simp [hc]

private def cntVList : List Edge → List ℕ → List ℕ
  | [], acc => acc
  | (a, b, _, _) :: r, acc => cntVList r (incAt (incAt acc a) b)

private def cntFList : List Edge → List ℕ → List ℕ
  | [], acc => acc
  | (_, _, c, d) :: r, acc => cntFList r (incAt (incAt acc c) d)

private def vOcc : List Edge → ℕ → ℕ
  | [], _ => 0
  | (a, b, _, _) :: r, i => (if a = i then 1 else 0) + (if b = i then 1 else 0) + vOcc r i

private def fOcc : List Edge → ℕ → ℕ
  | [], _ => 0
  | (_, _, c, d) :: r, j => (if c = j then 1 else 0) + (if d = j then 1 else 0) + fOcc r j

private theorem getD_cntVList (es : List Edge) (acc : List ℕ) (i : ℕ)
    (hb : es.all (fun e => decide (e.1 < acc.length ∧ e.2.1 < acc.length)) = true) :
    (cntVList es acc).getD i 0 = acc.getD i 0 + vOcc es i := by
  induction es generalizing acc with
  | nil => simp [cntVList, vOcc]
  | cons e r ih =>
    rcases e with ⟨a, b, c, d⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
    have hlen : (incAt (incAt acc a) b).length = acc.length := by rw [len_incAt, len_incAt]
    have hbr : r.all (fun e => decide (e.1 < (incAt (incAt acc a) b).length ∧
        e.2.1 < (incAt (incAt acc a) b).length)) = true := by rw [hlen]; exact hb.2
    rw [cntVList, ih _ hbr, getD_incAt, getD_incAt, len_incAt]
    simp only [vOcc, hb.1.1, hb.1.2, and_true]; omega

private theorem getD_cntFList (es : List Edge) (acc : List ℕ) (j : ℕ)
    (hb : es.all (fun e => decide (e.2.2.1 < acc.length ∧ e.2.2.2 < acc.length)) = true) :
    (cntFList es acc).getD j 0 = acc.getD j 0 + fOcc es j := by
  induction es generalizing acc with
  | nil => simp [cntFList, fOcc]
  | cons e r ih =>
    rcases e with ⟨a, b, c, d⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
    have hlen : (incAt (incAt acc c) d).length = acc.length := by rw [len_incAt, len_incAt]
    have hbr : r.all (fun e => decide (e.2.2.1 < (incAt (incAt acc c) d).length ∧
        e.2.2.2 < (incAt (incAt acc c) d).length)) = true := by rw [hlen]; exact hb.2
    rw [cntFList, ih _ hbr, getD_incAt, getD_incAt, len_incAt]
    simp only [fOcc, hb.1.1, hb.1.2, and_true]; omega

private def flipAt : List Bool → ℕ → List Bool
  | [], _ => []
  | x :: xs, 0 => (!x) :: xs
  | x :: xs, k + 1 => x :: flipAt xs k

private theorem len_flipAt (l : List Bool) (k : ℕ) : (flipAt l k).length = l.length := by
  induction l generalizing k with | nil => rfl | cons x xs ih => cases k <;> simp [flipAt, ih]

private theorem getD_flipAt (l : List Bool) (k j : ℕ) :
    (flipAt l k).getD j false = if k = j ∧ k < l.length then !(l.getD j false) else l.getD j false := by
  induction l generalizing k j with
  | nil => simp [flipAt]
  | cons x xs ih =>
    cases k with
    | zero => cases j <;> simp [flipAt]
    | succ k => cases j with
      | zero => simp [flipAt]
      | succ j =>
        have h := ih k j
        simp only [flipAt, List.getD_cons_succ, List.length_cons] at h ⊢
        rw [h]
        by_cases hc : k = j ∧ k < xs.length
        · simp [hc]
        · simp [hc]

private theorem decide_add_mod2 (a b : ℕ) :
    decide ((a + b) % 2 = 1) = xor (decide (a % 2 = 1)) (decide (b % 2 = 1)) := by
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp [ha, hb] <;> omega

private def parRow : List Edge → ℕ → List Bool → List Bool
  | [], _, acc => acc
  | (a, b, c, d) :: r, i, acc =>
    let a1 := if a == i then flipAt (flipAt acc c) d else acc
    let a2 := if b == i then flipAt (flipAt a1 c) d else a1
    parRow r i a2

private def vfOcc : List Edge → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | (a, b, c, d) :: r, i, j =>
    ((if a = i then 1 else 0) + (if b = i then 1 else 0)) *
    ((if c = j then 1 else 0) + (if d = j then 1 else 0)) + vfOcc r i j

private theorem getD_parRow (es : List Edge) (i j : ℕ) (acc : List Bool)
    (hb : es.all (fun e => decide (e.2.2.1 < acc.length ∧ e.2.2.2 < acc.length)) = true) :
    (parRow es i acc).getD j false = xor (acc.getD j false) (decide (vfOcc es i j % 2 = 1)) := by
  induction es generalizing acc with
  | nil => simp [parRow, vfOcc]
  | cons e r ih =>
    rcases e with ⟨a, b, c, d⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
    have step_flip : ∀ (l : List Bool) (hc : c < l.length) (hd : d < l.length),
        (flipAt (flipAt l c) d).getD j false =
        xor (l.getD j false) (decide (((if c = j then 1 else 0) + (if d = j then 1 else 0)) % 2 = 1)) := by
      intro l hc hd
      rw [getD_flipAt, getD_flipAt, len_flipAt]
      simp only [hc, hd, and_true]
      by_cases hcj : c = j <;> by_cases hdj : d = j <;> cases l.getD j false <;> simp [hcj, hdj]
    let a1 := if a == i then flipAt (flipAt acc c) d else acc
    let a2 := if b == i then flipAt (flipAt a1 c) d else a1
    have h1len : a1.length = acc.length := by dsimp only [a1]; split <;> simp [len_flipAt]
    have h2len : a2.length = acc.length := by dsimp only [a2]; split <;> simp [len_flipAt, h1len]
    have hbr : r.all (fun e => decide (e.2.2.1 < a2.length ∧ e.2.2.2 < a2.length)) = true := by
      rw [h2len]; exact hb.2
    rw [parRow, ih a2 hbr]
    have hs1 : a1.getD j false = xor (acc.getD j false)
        (decide (((if a = i then 1 else 0) * ((if c = j then 1 else 0) + (if d = j then 1 else 0))) % 2 = 1)) := by
      dsimp only [a1]
      by_cases hai : a = i
      · have hbt : (a == i) = true := beq_iff_eq.mpr hai
        rw [hbt, if_pos rfl, if_pos hai, one_mul]; exact step_flip acc hb.1.1 hb.1.2
      · have hbf : (a == i) = false := beq_false_of_ne hai
        rw [hbf]; simp [hai]
    have hs2 : a2.getD j false = xor (a1.getD j false)
        (decide (((if b = i then 1 else 0) * ((if c = j then 1 else 0) + (if d = j then 1 else 0))) % 2 = 1)) := by
      dsimp only [a2]
      by_cases hbi : b = i
      · have hbt : (b == i) = true := beq_iff_eq.mpr hbi
        rw [hbt, if_pos rfl, if_pos hbi, one_mul]
        exact step_flip a1 (by rw [h1len]; exact hb.1.1) (by rw [h1len]; exact hb.1.2)
      · have hbf : (b == i) = false := beq_false_of_ne hbi
        rw [hbf]; simp [hbi]
    rw [hs2, hs1]
    have hvfo : vfOcc ((a, b, c, d) :: r) i j =
        ((if a = i then 1 else 0) * ((if c = j then 1 else 0) + (if d = j then 1 else 0)) +
         (if b = i then 1 else 0) * ((if c = j then 1 else 0) + (if d = j then 1 else 0))) + vfOcc r i j := by
      simp only [vfOcc, Nat.add_mul]
    rw [hvfo, decide_add_mod2, decide_add_mod2]
    cases acc.getD j false <;>
      cases decide (((if a = i then 1 else 0) * ((if c = j then 1 else 0) + (if d = j then 1 else 0))) % 2 = 1) <;>
      cases decide (((if b = i then 1 else 0) * ((if c = j then 1 else 0) + (if d = j then 1 else 0))) % 2 = 1) <;>
      cases decide (vfOcc r i j % 2 = 1) <;> rfl

private def vPairs : List Edge → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | (a, b, c, d) :: r, i => if a == i || b == i then (c, d) :: vPairs r i else vPairs r i

private def fPairs : List Edge → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | (a, b, c, d) :: r, j => if c == j || d == j then (a, b) :: fPairs r j else fPairs r j

private def memN : List ℕ → ℕ → Bool
  | [], _ => false
  | x :: xs, y => (x == y) || memN xs y

private theorem memN_iff (l : List ℕ) (y : ℕ) : memN l y = true ↔ y ∈ l := by
  induction l with
  | nil => simp [memN]
  | cons x xs ih =>
    simp only [memN, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons]
    exact or_congr_left eq_comm

private def reachStep (ps : List (ℕ × ℕ)) (vis : List ℕ) : List ℕ :=
  match ps with
  | [] => vis
  | (p, q) :: r =>
    let v1 := if memN vis p && !memN vis q then q :: vis
              else if memN vis q && !memN vis p then p :: vis
              else vis
    reachStep r v1

private def reachLoop : ℕ → List (ℕ × ℕ) → List ℕ → List ℕ
  | 0, _, vis => vis
  | k + 1, ps, vis => reachLoop k ps (reachStep ps vis)

private theorem reachStep_const (f : ℕ → Bool) (val : Bool) (ps : List (ℕ × ℕ)) (vis : List ℕ)
    (hp : ∀ x ∈ ps, f x.1 = f x.2) (hv : ∀ z ∈ vis, f z = val) :
    ∀ z ∈ reachStep ps vis, f z = val := by
  induction ps generalizing vis with
  | nil => exact hv
  | cons x r ih =>
    rcases x with ⟨p, q⟩
    have hfpq : f p = f q := hp (p, q) (by simp)
    have hpr : ∀ y ∈ r, f y.1 = f y.2 := fun y hy => hp y (by simp [hy])
    dsimp only [reachStep]
    by_cases h1 : memN vis p && !memN vis q
    · simp only [h1, ite_true]
      refine ih _ hpr fun z hz => ?_
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hfpq.symm.trans (hv p ((memN_iff vis p).mp (Bool.and_eq_true _ _ |>.mp h1).1))
      · exact hv z hz
    · simp only [h1, Bool.false_eq_true, ite_false]
      by_cases h2 : memN vis q && !memN vis p
      · simp only [h2, ite_true]
        refine ih _ hpr fun z hz => ?_
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hfpq.trans (hv q ((memN_iff vis q).mp (Bool.and_eq_true _ _ |>.mp h2).1))
        · exact hv z hz
      · simp only [h2, Bool.false_eq_true, ite_false]; exact ih _ hpr hv

private theorem reachLoop_const (f : ℕ → Bool) (val : Bool) (k : ℕ) (ps : List (ℕ × ℕ)) (vis : List ℕ)
    (hp : ∀ x ∈ ps, f x.1 = f x.2) (hv : ∀ z ∈ vis, f z = val) :
    ∀ z ∈ reachLoop k ps vis, f z = val := by
  induction k generalizing vis with
  | zero => exact hv
  | succ k ih => exact ih _ (reachStep_const f val ps vis hp hv)

private def checkStar (ps : List (ℕ × ℕ)) : Bool :=
  match ps with
  | [] => true
  | (p0, _) :: _ =>
    let vis := reachLoop ps.length ps [p0]
    ps.all (fun p => memN vis p.1 && memN vis p.2)

private theorem checkStar_sound (ps : List (ℕ × ℕ)) (hc : checkStar ps = true)
    (f : ℕ → Bool) (hp : ∀ x ∈ ps, f x.1 = f x.2) :
    ∀ x ∈ ps, ∀ y ∈ ps, ∀ b1 b2 : Bool,
      f (if b1 then x.2 else x.1) = f (if b2 then y.2 else y.1) := by
  cases ps with
  | nil => intro x hx; cases hx
  | cons hd tl =>
    rcases hd with ⟨p0, q0⟩
    simp only [checkStar, List.all_eq_true, Bool.and_eq_true, memN_iff] at hc
    have hconst := reachLoop_const f (f p0) (tl.length + 1) ((p0, q0) :: tl) [p0] hp (by simp)
    have hval : ∀ x ∈ (p0, q0) :: tl, ∀ b : Bool, f (if b then x.2 else x.1) = f p0 := by
      intro x hx b; have hmx := hc x hx; cases b <;> simp [hconst _ hmx.1, hconst _ hmx.2]
    intro x hx y hy b1 b2; exact (hval x hx b1).trans (hval y hy b2).symm

private def insN (l : List ℕ) (x : ℕ) : List ℕ := if memN l x then l else x :: l

private theorem mem_insN (l : List ℕ) (x y : ℕ) : y ∈ insN l x → y = x ∨ y ∈ l := by
  unfold insN; split
  · intro h; exact Or.inr h
  · intro h; simp only [List.mem_cons] at h; exact h

private def stepGlobal : List Edge → List ℕ × List ℕ → Option (List ℕ × List ℕ)
  | [], st => some st
  | (a, b, c, d) :: r, (vv, ff) =>
    if memN vv a || memN vv b || memN ff c || memN ff d then
      stepGlobal r (insN (insN vv a) b, insN (insN ff c) d)
    else none

private def checkGlobal (n m : ℕ) (es : List Edge) : Bool :=
  match es with
  | [] => false
  | (a, b, c, d) :: r =>
    match stepGlobal r (insN [a] b, insN [c] d) with
    | none => false
    | some (vv, ff) =>
      (List.range n).all (fun i => memN vv i) &&
      (List.range m).all (fun j => memN ff j)

private theorem stepGlobal_const (fa fb : ℕ → Bool) (val : Bool) (es : List Edge)
    (vv ff : List ℕ) (res : List ℕ × List ℕ)
    (hstep : stepGlobal es (vv, ff) = some res)
    (he : ∀ e ∈ es, fa e.1 = fb e.2.2.1 ∧ fa e.1 = fb e.2.2.2 ∧ fa e.2.1 = fb e.2.2.1 ∧ fa e.2.1 = fb e.2.2.2)
    (hv : ∀ i ∈ vv, fa i = val) (hf : ∀ j ∈ ff, fb j = val) :
    (∀ i ∈ res.1, fa i = val) ∧ (∀ j ∈ res.2, fb j = val) := by
  induction es generalizing vv ff with
  | nil => simp [stepGlobal] at hstep; subst hstep; exact ⟨hv, hf⟩
  | cons e r ih =>
    rcases e with ⟨a, b, c, d⟩
    simp only [stepGlobal] at hstep
    split at hstep
    · rename_i hcond
      have h0 := he (a, b, c, d) (by simp)
      have hval_abcd : fa a = val ∧ fa b = val ∧ fb c = val ∧ fb d = val := by
        simp only [Bool.or_eq_true, memN_iff] at hcond
        rcases hcond with ((ha | hb) | hc) | hd
        · have ha' := hv a ha; exact ⟨ha', h0.2.2.1.trans (h0.1.symm.trans ha'), h0.1.symm.trans ha', h0.2.1.symm.trans ha'⟩
        · have hb' := hv b hb; exact ⟨h0.1.trans (h0.2.2.1.symm.trans hb'), hb', h0.2.2.1.symm.trans hb', h0.2.2.2.symm.trans hb'⟩
        · have hc' := hf c hc; exact ⟨h0.1.trans hc', h0.2.2.1.trans hc', hc', h0.2.1.symm.trans (h0.1.trans hc')⟩
        · have hd' := hf d hd; exact ⟨h0.2.1.trans hd', h0.2.2.2.trans hd', h0.1.symm.trans (h0.2.1.trans hd'), hd'⟩
      refine ih _ _ hstep (fun y hy => he y (by simp [hy])) ?_ ?_
      · intro i hi
        rcases mem_insN _ _ _ hi with rfl | hi'
        · exact hval_abcd.2.1
        · rcases mem_insN _ _ _ hi' with rfl | hi''
          · exact hval_abcd.1
          · exact hv i hi''
      · intro j hj
        rcases mem_insN _ _ _ hj with rfl | hj'
        · exact hval_abcd.2.2.2
        · rcases mem_insN _ _ _ hj' with rfl | hj''
          · exact hval_abcd.2.2.1
          · exact hf j hj''
    · cases hstep

private theorem checkGlobal_sound (n m : ℕ) (es : List Edge) (hc : checkGlobal n m es = true)
    (fa fb : ℕ → Bool)
    (he : ∀ e ∈ es, fa e.1 = fb e.2.2.1 ∧ fa e.1 = fb e.2.2.2 ∧ fa e.2.1 = fb e.2.2.1 ∧ fa e.2.1 = fb e.2.2.2) :
    ∀ i < n, ∀ i' < n, fa i = fa i' := by
  cases es with
  | nil => simp [checkGlobal] at hc
  | cons hd r =>
    rcases hd with ⟨a, b, c, d⟩
    simp only [checkGlobal] at hc
    cases hs : stepGlobal r (insN [a] b, insN [c] d) with
    | none => simp [hs] at hc
    | some res =>
      simp only [hs, Bool.and_eq_true, List.all_eq_true, memN_iff, List.mem_range] at hc
      have h0 := he (a, b, c, d) (by simp)
      have hconst := stepGlobal_const fa fb (fa a) r (insN [a] b) (insN [c] d) res hs
        (fun y hy => he y (by simp [hy]))
        (by intro i hi; rcases mem_insN _ _ _ hi with rfl | hi'; exact h0.2.2.1.trans h0.1.symm; simp at hi'; rw [hi'])
        (by intro j hj; rcases mem_insN _ _ _ hj with rfl | hj'; exact h0.2.1.symm; simp at hj'; rw [hj']; exact h0.1.symm)
      intro i hi i' hi'; exact (hconst.1 i (hc.1 i hi)).trans (hconst.1 i' (hc.1 i' hi')).symm

private def listEqNat : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => (x == y) && listEqNat xs ys
  | _, _ => false

private theorem listEqNat_getD (l1 l2 : List ℕ) (h : listEqNat l1 l2 = true) :
    l1.length = l2.length ∧ ∀ i, l1.getD i 0 = l2.getD i 0 := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp [listEqNat] at h ⊢
  | cons x xs ih =>
    cases l2 with
    | nil => simp [listEqNat] at h
    | cons y ys =>
      simp only [listEqNat, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hl, hg⟩ := ih ys h.2
      refine ⟨by simp [hl], fun i => ?_⟩
      cases i with | zero => simp [h.1] | succ i => exact hg i

private def isSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: r => decide (a ≤ b) && isSorted (b :: r)

private theorem isSorted_pairwise (l : List ℕ) (h : isSorted l = true) : l.Pairwise (· ≤ ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a r ih =>
    cases r with
    | nil => exact List.pairwise_singleton _ _
    | cons b t =>
      simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine List.Pairwise.cons ?_ hpw
      intro c hc; simp only [List.mem_cons] at hc
      rcases hc with rfl | hc'
      · exact h.1
      · exact le_trans h.1 (List.rel_of_pairwise_cons hpw hc')

private def remDegList (ds : List ℕ) (u : ℕ) : List ℕ :=
  (List.range ds.length).map (fun i => ds.getD i 0 - if i == u then 2 else 0)

private def checkWit (w : Wit) : Bool :=
  let n := w.ds.length; let m := w.ts.length; let es := w.es
  decide (2 ≤ n ∧ 2 ≤ m ∧ 1 ≤ w.u ∧ w.u < n ∧ 1 ≤ w.v ∧ w.v < m ∧
          3 ≤ w.ds.getD w.u 0 ∧ 3 ≤ w.ts.getD w.v 0 ∧ es.length = n + m) &&
  es.all (fun e => decide (e.1 < n ∧ e.2.1 < n ∧ e.2.2.1 < m ∧ e.2.2.2 < m)) &&
  listEqNat (cntVList es (List.replicate n 0)) (remDegList w.ds w.u) &&
  listEqNat (cntFList es (List.replicate m 0)) (remDegList w.ts w.v) &&
  (List.range n).all (fun i => (parRow es i (List.replicate m false)).all (fun b => !b)) &&
  (List.range n).all (fun i => checkStar (vPairs es i)) &&
  (List.range m).all (fun j => checkStar (fPairs es j)) &&
  checkGlobal n m es &&
  es.any (fun e => (e.1 == 0 || e.2.1 == 0) && (e.2.2.1 == 0 || e.2.2.2 == 0)) &&
  es.any (fun e => (e.1 == w.u || e.2.1 == w.u) && (e.2.2.1 == w.v || e.2.2.2 == w.v))

private theorem sum_fin_eq_list_sum {α : Type} (L : List α) (f : α → ℕ) :
    (∑ k : Fin L.length, f (L.get k)) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a r ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact Fin.sum_univ_succ (fun k : Fin (a :: r).length => f ((a :: r).get k))

private theorem checkWit_sound (w : Wit) (hc : checkWit w = true) :
    1 ≤ w.u ∧ w.u < w.ds.length ∧ 1 ≤ w.v ∧ w.v < w.ts.length ∧
    0 < w.ds.length ∧ 0 < w.ts.length ∧
    Frame (w.ds.length + w.ts.length)
      (fun i : Fin w.ds.length => w.ds.getD i.val 0 - if i.val = w.u then 2 else 0)
      (fun j : Fin w.ts.length => w.ts.getD j.val 0 - if j.val = w.v then 2 else 0)
      ⟨0, by unfold checkWit at hc; dsimp only at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega⟩
      ⟨0, by unfold checkWit at hc; dsimp only at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega⟩
      ⟨w.u, by unfold checkWit at hc; dsimp only at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega⟩
      ⟨w.v, by unfold checkWit at hc; dsimp only at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega⟩ := by
  unfold checkWit at hc
  dsimp only at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdim, hbnd⟩, hdv⟩, hdf⟩, hpar⟩, hsv⟩, hsf⟩, hglob⟩, hxy⟩, huv⟩
  obtain ⟨hn2, hm2, hu1, hun, hv1, hvm, hdu3, htv3, helen⟩ := hdim
  refine ⟨hu1, hun, hv1, hvm, by omega, by omega, ?_⟩
  let n := w.ds.length; let m := w.ts.length; let es := w.es
  have hb_mem : ∀ e ∈ es, e.1 < n ∧ e.2.1 < n ∧ e.2.2.1 < m ∧ e.2.2.2 < m := by
    intro e he; have h := List.all_eq_true.mp hbnd e he; simpa only [decide_eq_true_eq] using h
  have hbv : es.all (fun e => decide (e.1 < (List.replicate n 0).length ∧ e.2.1 < (List.replicate n 0).length)) = true := by
    simp only [List.length_replicate, List.all_eq_true, decide_eq_true_eq]
    intro e he; exact ⟨(hb_mem e he).1, (hb_mem e he).2.1⟩
  have hbf : es.all (fun e => decide (e.2.2.1 < (List.replicate m 0).length ∧ e.2.2.2 < (List.replicate m 0).length)) = true := by
    simp only [List.length_replicate, List.all_eq_true, decide_eq_true_eq]
    intro e he; exact ⟨(hb_mem e he).2.2.1, (hb_mem e he).2.2.2⟩
  have hbf_bool : es.all (fun e => decide (e.2.2.1 < (List.replicate m false).length ∧ e.2.2.2 < (List.replicate m false).length)) = true := by
    simp only [List.length_replicate, List.all_eq_true, decide_eq_true_eq]
    intro e he; exact ⟨(hb_mem e he).2.2.1, (hb_mem e he).2.2.2⟩
  have hv_eq : ∀ i < n, vOcc es i = w.ds.getD i 0 - if i = w.u then 2 else 0 := by
    intro i hi
    have h1 := (listEqNat_getD _ _ hdv).2 i
    rw [getD_cntVList es (List.replicate n 0) i hbv] at h1
    have hrep : (List.replicate n 0).getD i 0 = 0 := by simp [List.getD_eq_getElem?_getD, hi]
    rw [hrep, zero_add] at h1; rw [h1]
    have hi' : i < w.ds.length := hi
    dsimp only [remDegList]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi']
    simp [beq_iff_eq]
  have hf_eq : ∀ j < m, fOcc es j = w.ts.getD j 0 - if j = w.v then 2 else 0 := by
    intro j hj
    have h1 := (listEqNat_getD _ _ hdf).2 j
    rw [getD_cntFList es (List.replicate m 0) j hbf] at h1
    have hrep : (List.replicate m 0).getD j 0 = 0 := by simp [List.getD_eq_getElem?_getD, hj]
    rw [hrep, zero_add] at h1; rw [h1]
    have hj' : j < w.ts.length := hj
    dsimp only [remDegList]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj']
    simp [beq_iff_eq]
  have hpar_eq : ∀ i < n, ∀ j < m, Even (vfOcc es i j) := by
    intro i hi j hj
    have hrow := List.all_eq_true.mp hpar i (List.mem_range.mpr hi)
    have hlen : (parRow es i (List.replicate m false)).length = m := by
      have : ∀ (l : List Edge) (acc : List Bool), (parRow l i acc).length = acc.length := by
        intro l; induction l with
        | nil => intro acc; rfl
        | cons e r ih =>
          intro acc; rcases e with ⟨a, b, c, d⟩; dsimp only [parRow]
          rw [ih]
          by_cases ha : (a == i) = true <;> by_cases hb : (b == i) = true <;> simp [ha, hb, len_flipAt]
      rw [this, List.length_replicate]
    have hjm : j < (parRow es i (List.replicate m false)).length := by rw [hlen]; exact hj
    have hcell := List.all_eq_true.mp hrow ((parRow es i (List.replicate m false))[j]) (List.getElem_mem hjm)
    have hg : (parRow es i (List.replicate m false)).getD j false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjm, Option.getD_some]; simpa using hcell
    rw [getD_parRow es i j (List.replicate m false) hbf_bool] at hg
    have hrep : (List.replicate m false).getD j false = false := by simp [List.getD_eq_getElem?_getD, hj]
    rw [hrep] at hg
    simp only [Bool.false_xor, decide_eq_false_iff_not] at hg
    rw [Nat.even_iff]; omega
  let mkV : Fin es.length → Bool → Fin n := fun k b =>
    let e := es.get k; let hb := hb_mem e (List.get_mem es k)
    bif b then ⟨e.2.1, hb.2.1⟩ else ⟨e.1, hb.1⟩
  let mkF : Fin es.length → Bool → Fin m := fun k c =>
    let e := es.get k; let hb := hb_mem e (List.get_mem es k)
    bif c then ⟨e.2.2.2, hb.2.2.2⟩ else ⟨e.2.2.1, hb.2.2.1⟩
  suffices hfr : Frame es.length
      (fun i : Fin n => w.ds.getD i.val 0 - if i.val = w.u then 2 else 0)
      (fun j : Fin m => w.ts.getD j.val 0 - if j.val = w.v then 2 else 0)
      ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨w.u, hun⟩ ⟨w.v, hvm⟩ by
    have hce : ∀ e1 e2 : ℕ, e1 = e2 →
        Frame e1 (fun i : Fin n => w.ds.getD i.val 0 - if i.val = w.u then 2 else 0)
          (fun j : Fin m => w.ts.getD j.val 0 - if j.val = w.v then 2 else 0)
          ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨w.u, hun⟩ ⟨w.v, hvm⟩ →
        Frame e2 (fun i : Fin n => w.ds.getD i.val 0 - if i.val = w.u then 2 else 0)
          (fun j : Fin m => w.ts.getD j.val 0 - if j.val = w.v then 2 else 0)
          ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨w.u, hun⟩ ⟨w.v, hvm⟩ := fun _ _ h h0 => h ▸ h0
    exact hce es.length (n + m) helen hfr
  refine ⟨mkV, mkF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only; rw [← hv_eq i.val i.isLt]
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    have hs := sum_fin_eq_list_sum es (fun e => (if e.1 = i.val then 1 else 0) + (if e.2.1 = i.val then 1 else 0))
    have hlo : ∀ (l : List Edge), (l.map (fun e => (if e.1 = i.val then 1 else 0) + (if e.2.1 = i.val then 1 else 0))).sum = vOcc l i.val := by
      intro l; induction l with | nil => simp [vOcc] | cons e r ih => rcases e with ⟨a, b, c, d⟩; simp [vOcc, ih]
    rw [← hlo es, ← hs]
    refine Finset.sum_congr rfl fun k _ => ?_; simp [mkV, Fin.ext_iff, add_comm]
  · intro j
    dsimp only; rw [← hf_eq j.val j.isLt]
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    have hs := sum_fin_eq_list_sum es (fun e => (if e.2.2.1 = j.val then 1 else 0) + (if e.2.2.2 = j.val then 1 else 0))
    have hlo : ∀ (l : List Edge), (l.map (fun e => (if e.2.2.1 = j.val then 1 else 0) + (if e.2.2.2 = j.val then 1 else 0))).sum = fOcc l j.val := by
      intro l; induction l with | nil => simp [fOcc] | cons e r ih => rcases e with ⟨a, b, c, d⟩; simp [fOcc, ih]
    rw [← hlo es, ← hs]
    refine Finset.sum_congr rfl fun k _ => ?_; simp [mkF, Fin.ext_iff, add_comm]
  · intro i j
    have heq : (univ.filter fun s : Fin es.length × Bool × Bool => mkV s.1 s.2.1 = i ∧ mkF s.1 s.2.2 = j).card = vfOcc es i.val j.val := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      have hinner : ∀ k : Fin es.length,
          (∑ p : Bool × Bool, if mkV k p.1 = i ∧ mkF k p.2 = j then (1 : ℕ) else 0) =
          ((if (es.get k).1 = i.val then 1 else 0) + (if (es.get k).2.1 = i.val then 1 else 0)) *
          ((if (es.get k).2.2.1 = j.val then 1 else 0) + (if (es.get k).2.2.2 = j.val then 1 else 0)) := by
        intro k
        rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
        simp only [mkV, mkF, cond_true, cond_false, Fin.ext_iff]
        by_cases h1' : es[k.val].1 = i.val <;> by_cases h2' : es[k.val].2.1 = i.val <;>
          by_cases h3' : es[k.val].2.2.1 = j.val <;> by_cases h4' : es[k.val].2.2.2 = j.val <;>
          simp [h1', h2', h3', h4']
      simp_rw [hinner]
      have hs := sum_fin_eq_list_sum es (fun e =>
        ((if e.1 = i.val then 1 else 0) + (if e.2.1 = i.val then 1 else 0)) *
        ((if e.2.2.1 = j.val then 1 else 0) + (if e.2.2.2 = j.val then 1 else 0)))
      have hlo : ∀ (l : List Edge), (l.map (fun e =>
          ((if e.1 = i.val then 1 else 0) + (if e.2.1 = i.val then 1 else 0)) *
          ((if e.2.2.1 = j.val then 1 else 0) + (if e.2.2.2 = j.val then 1 else 0)))).sum = vfOcc l i.val j.val := by
        intro l; induction l with | nil => simp [vfOcc] | cons e r ih => rcases e with ⟨a, b, c, d⟩; simp [vfOcc, ih]
      rw [hs, hlo]
    rw [heq]; exact hpar_eq i.val i.isLt j.val j.isLt
  · intro g hg k b c k' b' c' hvv
    let i := (mkV k b).val; have hi : i < n := (mkV k b).isLt
    have hcs := List.all_eq_true.mp hsv i (List.mem_range.mpr hi)
    let f : ℕ → Bool := fun j => if hj : j < m then g ⟨i, hi⟩ ⟨j, hj⟩ else false
    have hmem_vp : ∀ (l : List Edge) (e : Edge), e ∈ l → (e.1 = i ∨ e.2.1 = i) → (e.2.2.1, e.2.2.2) ∈ vPairs l i := by
      intro l; induction l with
      | nil => intro e he; cases he
      | cons hd tl ih =>
        intro e he hor; rcases hd with ⟨a, b0, c0, d0⟩
        simp only [vPairs, List.mem_cons] at he ⊢
        rcases he with rfl | he'
        · have : (a == i || b0 == i) = true := by simpa [Bool.or_eq_true, beq_iff_eq] using hor
          simp [this]
        · split <;> simp [ih e he' hor]
    have hvp_in : ∀ p ∈ vPairs es i, ∃ e ∈ es, (e.1 = i ∨ e.2.1 = i) ∧ e.2.2.1 = p.1 ∧ e.2.2.2 = p.2 := by
      intro p hp
      have : ∀ (l : List Edge), p ∈ vPairs l i → ∃ e ∈ l, (e.1 = i ∨ e.2.1 = i) ∧ e.2.2.1 = p.1 ∧ e.2.2.2 = p.2 := by
        intro l; induction l with
        | nil => intro h; cases h
        | cons hd tl ih =>
          intro h; rcases hd with ⟨a, b0, c0, d0⟩; simp only [vPairs] at h
          split at h
          · rename_i hcond; simp only [List.mem_cons] at h
            rcases h with rfl | h'
            · simp only [Bool.or_eq_true, beq_iff_eq] at hcond; exact ⟨(a, b0, c0, d0), by simp, hcond, rfl, rfl⟩
            · obtain ⟨e, he, hor, hc1, hc2⟩ := ih h'; exact ⟨e, by simp [he], hor, hc1, hc2⟩
          · obtain ⟨e, he, hor, hc1, hc2⟩ := ih h; exact ⟨e, by simp [he], hor, hc1, hc2⟩
      exact this es hp
    have hfp : ∀ p ∈ vPairs es i, f p.1 = f p.2 := by
      intro p hp
      obtain ⟨e, he, hor, h1, h2⟩ := hvp_in p hp
      obtain ⟨k0, rfl⟩ := List.mem_iff_get.mp he
      have hb0 := hb_mem (es.get k0) (List.get_mem es k0)
      have hc1 : p.1 < m := by rw [← h1]; exact hb0.2.2.1
      have hc2 : p.2 < m := by rw [← h2]; exact hb0.2.2.2
      simp only [f, hc1, hc2, dite_true]
      rcases hor with hor1 | hor2
      · have h0 := hg k0 false; simp only [mkV, mkF, cond_false, cond_true] at h0
        exact (congrArg₂ g (Fin.ext hor1.symm) (Fin.ext h1.symm)).trans
              (h0.trans (congrArg₂ g (Fin.ext hor1) (Fin.ext h2)))
      · have h0 := hg k0 true; simp only [mkV, mkF, cond_false, cond_true] at h0
        exact (congrArg₂ g (Fin.ext hor2.symm) (Fin.ext h1.symm)).trans
              (h0.trans (congrArg₂ g (Fin.ext hor2) (Fin.ext h2)))
    have hx_mem : ((es.get k).2.2.1, (es.get k).2.2.2) ∈ vPairs es i := by
      refine hmem_vp es (es.get k) (List.get_mem es k) ?_; cases b <;> simp [mkV, i]
    have hy_mem : ((es.get k').2.2.1, (es.get k').2.2.2) ∈ vPairs es i := by
      refine hmem_vp es (es.get k') (List.get_mem es k') ?_
      have hv' : (mkV k' b').val = i := congrArg Fin.val hvv.symm
      cases b' <;> simp only [mkV, cond_false, cond_true] at hv'
      · exact Or.inl hv'
      · exact Or.inr hv'
    have heqf := checkStar_sound (vPairs es i) hcs f hfp _ hx_mem _ hy_mem c c'
    have hbk := hb_mem (es.get k) (List.get_mem es k)
    have hbk' := hb_mem (es.get k') (List.get_mem es k')
    simp only [List.get_eq_getElem] at hbk hbk'
    have h1 : f (if c then (es.get k).2.2.2 else (es.get k).2.2.1) = g (mkV k b) (mkF k c) := by
      cases c
      · dsimp only [f, mkF, cond_false]; simp only [Bool.false_eq_true, ite_false, List.get_eq_getElem, hbk.2.2.1, dite_true]; rfl
      · dsimp only [f, mkF, cond_true]; simp only [ite_true, List.get_eq_getElem, hbk.2.2.2, dite_true]; rfl
    have h2 : f (if c' then (es.get k').2.2.2 else (es.get k').2.2.1) = g (mkV k' b') (mkF k' c') := by
      rw [← hvv]
      cases c'
      · dsimp only [f, mkF, cond_false]; simp only [Bool.false_eq_true, ite_false, List.get_eq_getElem, hbk'.2.2.1, dite_true]; rfl
      · dsimp only [f, mkF, cond_true]; simp only [ite_true, List.get_eq_getElem, hbk'.2.2.2, dite_true]; rfl
    exact h1.symm.trans (heqf.trans h2)
  · intro g hg k b c k' b' c' hff
    let j := (mkF k c).val; have hj : j < m := (mkF k c).isLt
    have hcs := List.all_eq_true.mp hsf j (List.mem_range.mpr hj)
    let f : ℕ → Bool := fun i => if hi : i < n then g ⟨i, hi⟩ ⟨j, hj⟩ else false
    have hmem_fp : ∀ (l : List Edge) (e : Edge), e ∈ l → (e.2.2.1 = j ∨ e.2.2.2 = j) → (e.1, e.2.1) ∈ fPairs l j := by
      intro l; induction l with
      | nil => intro e he; cases he
      | cons hd tl ih =>
        intro e he hor; rcases hd with ⟨a, b0, c0, d0⟩
        simp only [fPairs, List.mem_cons] at he ⊢
        rcases he with rfl | he'
        · have : (c0 == j || d0 == j) = true := by simpa [Bool.or_eq_true, beq_iff_eq] using hor
          simp [this]
        · split <;> simp [ih e he' hor]
    have hfp_in : ∀ p ∈ fPairs es j, ∃ e ∈ es, (e.2.2.1 = j ∨ e.2.2.2 = j) ∧ e.1 = p.1 ∧ e.2.1 = p.2 := by
      intro p hp
      have : ∀ (l : List Edge), p ∈ fPairs l j → ∃ e ∈ l, (e.2.2.1 = j ∨ e.2.2.2 = j) ∧ e.1 = p.1 ∧ e.2.1 = p.2 := by
        intro l; induction l with
        | nil => intro h; cases h
        | cons hd tl ih =>
          intro h; rcases hd with ⟨a, b0, c0, d0⟩; simp only [fPairs] at h
          split at h
          · rename_i hcond; simp only [List.mem_cons] at h
            rcases h with rfl | h'
            · simp only [Bool.or_eq_true, beq_iff_eq] at hcond; exact ⟨(a, b0, c0, d0), by simp, hcond, rfl, rfl⟩
            · obtain ⟨e, he, hor, hc1, hc2⟩ := ih h'; exact ⟨e, by simp [he], hor, hc1, hc2⟩
          · obtain ⟨e, he, hor, hc1, hc2⟩ := ih h; exact ⟨e, by simp [he], hor, hc1, hc2⟩
      exact this es hp
    have hfp : ∀ p ∈ fPairs es j, f p.1 = f p.2 := by
      intro p hp
      obtain ⟨e, he, hor, h1, h2⟩ := hfp_in p hp
      obtain ⟨k0, rfl⟩ := List.mem_iff_get.mp he
      have hb0 := hb_mem (es.get k0) (List.get_mem es k0)
      have hc1 : p.1 < n := by rw [← h1]; exact hb0.1
      have hc2 : p.2 < n := by rw [← h2]; exact hb0.2.1
      simp only [f, hc1, hc2, dite_true]
      rcases hor with hor1 | hor2
      · have h0 := hg k0 false; simp only [mkV, mkF, cond_false, cond_true] at h0
        exact (congrArg₂ g (Fin.ext h1.symm) (Fin.ext hor1.symm)).trans
              (h0.trans (congrArg₂ g (Fin.ext h2) (Fin.ext hor1)))
      · have h0 := hg k0 true; simp only [mkV, mkF, cond_false, cond_true] at h0
        exact (congrArg₂ g (Fin.ext h1.symm) (Fin.ext hor2.symm)).trans
              (h0.trans (congrArg₂ g (Fin.ext h2) (Fin.ext hor2)))
    have hx_mem : ((es.get k).1, (es.get k).2.1) ∈ fPairs es j := by
      refine hmem_fp es (es.get k) (List.get_mem es k) ?_; cases c <;> simp [mkF, j]
    have hy_mem : ((es.get k').1, (es.get k').2.1) ∈ fPairs es j := by
      refine hmem_fp es (es.get k') (List.get_mem es k') ?_
      have hf' : (mkF k' c').val = j := congrArg Fin.val hff.symm
      cases c' <;> simp only [mkF, cond_false, cond_true] at hf'
      · exact Or.inl hf'
      · exact Or.inr hf'
    have heqf := checkStar_sound (fPairs es j) hcs f hfp _ hx_mem _ hy_mem b b'
    have hbk := hb_mem (es.get k) (List.get_mem es k)
    have hbk' := hb_mem (es.get k') (List.get_mem es k')
    simp only [List.get_eq_getElem] at hbk hbk'
    have h1 : f (if b then (es.get k).2.1 else (es.get k).1) = g (mkV k b) (mkF k c) := by
      cases b
      · dsimp only [f, mkV, cond_false]; simp only [Bool.false_eq_true, ite_false, List.get_eq_getElem, hbk.1, dite_true]; rfl
      · dsimp only [f, mkV, cond_true]; simp only [ite_true, List.get_eq_getElem, hbk.2.1, dite_true]; rfl
    have h2 : f (if b' then (es.get k').2.1 else (es.get k').1) = g (mkV k' b') (mkF k' c') := by
      rw [← hff]
      cases b'
      · dsimp only [f, mkV, cond_false]; simp only [Bool.false_eq_true, ite_false, List.get_eq_getElem, hbk'.1, dite_true]; rfl
      · dsimp only [f, mkV, cond_true]; simp only [ite_true, List.get_eq_getElem, hbk'.2.1, dite_true]; rfl
    exact h1.symm.trans (heqf.trans h2)
  · intro a b hab k k'
    let fa : ℕ → Bool := fun i => if hi : i < n then a ⟨i, hi⟩ else false
    let fb : ℕ → Bool := fun j => if hj : j < m then b ⟨j, hj⟩ else false
    have he : ∀ e ∈ es, fa e.1 = fb e.2.2.1 ∧ fa e.1 = fb e.2.2.2 ∧ fa e.2.1 = fb e.2.2.1 ∧ fa e.2.1 = fb e.2.2.2 := by
      intro e he'
      obtain ⟨k0, rfl⟩ := List.mem_iff_get.mp he'
      have hb0 := hb_mem (es.get k0) (List.get_mem es k0)
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [fa, fb]; rw [dif_pos hb0.1, dif_pos hb0.2.2.1]; exact hab k0 false false
      · dsimp only [fa, fb]; rw [dif_pos hb0.1, dif_pos hb0.2.2.2]; exact hab k0 false true
      · dsimp only [fa, fb]; rw [dif_pos hb0.2.1, dif_pos hb0.2.2.1]; exact hab k0 true false
      · dsimp only [fa, fb]; rw [dif_pos hb0.2.1, dif_pos hb0.2.2.2]; exact hab k0 true true
    have hcg := checkGlobal_sound n m es hglob fa fb he (mkV k false).val (mkV k false).isLt
      (mkV k' false).val (mkV k' false).isLt
    simpa [fa, (mkV k false).isLt, (mkV k' false).isLt] using hcg
  · obtain ⟨e, he, hcond⟩ := List.any_eq_true.mp hxy
    obtain ⟨k0, rfl⟩ := List.mem_iff_get.mp he
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
    rcases hcond.1 with h1 | h1 <;> rcases hcond.2 with h2 | h2
    · exact ⟨k0, false, false, Fin.ext h1, Fin.ext h2⟩
    · exact ⟨k0, false, true, Fin.ext h1, Fin.ext h2⟩
    · exact ⟨k0, true, false, Fin.ext h1, Fin.ext h2⟩
    · exact ⟨k0, true, true, Fin.ext h1, Fin.ext h2⟩
  · obtain ⟨e, he, hcond⟩ := List.any_eq_true.mp huv
    obtain ⟨k0, rfl⟩ := List.mem_iff_get.mp he
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
    rcases hcond.1 with h1 | h1 <;> rcases hcond.2 with h2 | h2
    · exact ⟨k0, false, false, Fin.ext h1, Fin.ext h2⟩
    · exact ⟨k0, false, true, Fin.ext h1, Fin.ext h2⟩
    · exact ⟨k0, true, false, Fin.ext h1, Fin.ext h2⟩
    · exact ⟨k0, true, true, Fin.ext h1, Fin.ext h2⟩

private theorem sort_eq_of_count_eq : ∀ (l1 l2 : List ℕ),
    l1.Pairwise (· ≤ ·) → l2.Pairwise (· ≤ ·) →
    (∀ k, l1.count k = l2.count k) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hc => by have := hc y; simp at this
  | x :: _, [], _, _, hc => by have := hc x; simp at this
  | x :: r1, y :: r2, hs1, hs2, hc => by
    have hxy : x = y := by
      have hx : x ∈ y :: r2 := List.count_pos_iff.mp (by rw [← hc x]; simp)
      have hy : y ∈ x :: r1 := List.count_pos_iff.mp (by rw [hc y]; simp)
      have h1 : y ≤ x := by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact List.rel_of_pairwise_cons hs2 hx'
      have h2 : x ≤ y := by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact le_rfl
        · exact List.rel_of_pairwise_cons hs1 hy'
      exact le_antisymm h2 h1
    subst hxy
    congr 1
    exact sort_eq_of_count_eq r1 r2 (List.pairwise_cons.mp hs1).2 (List.pairwise_cons.mp hs2).2
      (fun k => by have := hc k; simp only [List.count_cons] at this; omega)

private theorem exists_inj_of_sorted (n : ℕ) (d : Fin n → ℕ) (x : Fin n)
    (S : Finset (Fin n)) (hx : x ∉ S) (ds : List ℕ)
    (hlen : ds.length = S.card) (hsd : ds.Pairwise (· ≤ ·))
    (hcnt : ∀ k, (S.filter (fun i => d i = k)).card = ds.count k) :
    ∃ ι : Fin (ds.length + 1) → Fin n,
      Function.Injective ι ∧
      ι ⟨0, by omega⟩ = x ∧
      (∀ k : Fin (ds.length + 1), k.val ≠ 0 → ι k ∈ S) ∧
      (∀ i ∈ S, ∃ k : Fin (ds.length + 1), k.val ≠ 0 ∧ ι k = i) ∧
      (∀ k : Fin (ds.length + 1), d (ι k) = (d x :: ds).getD k.val 0) := by
  let L : List (Fin n) := S.toList.mergeSort (fun a b => decide (d a ≤ d b))
  have hperm : L.Perm S.toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList S)
  have hlenL : L.length = ds.length := by rw [hperm.length_eq, Finset.length_toList, hlen]
  have hmemL : ∀ i, i ∈ L ↔ i ∈ S := fun i => by rw [hperm.mem_iff, Finset.mem_toList]
  have hsort_map : (L.map d).Pairwise (· ≤ ·) := by
    have hs := List.pairwise_mergeSort (le := fun a b : Fin n => decide (d a ≤ d b))
      (fun a b c hab hbc => by
        rw [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
      (fun a b => by
        by_cases hab : d a ≤ d b
        · simp [hab]
        · have hba : d b ≤ d a := le_of_not_ge hab
          simp [hba]) S.toList
    exact List.pairwise_map.mpr (hs.imp fun h => of_decide_eq_true h)
  have hmap_eq : L.map d = ds := by
    refine sort_eq_of_count_eq (L.map d) ds hsort_map hsd fun k => ?_
    have hcm : ∀ (xs : List (Fin n)), (xs.map d).count k = (xs.filter (fun a => decide (d a = k))).length := by
      intro xs; induction xs with
      | nil => rfl
      | cons a r ih =>
        by_cases h : d a = k <;> simp [h, ih]
    rw [← hcnt k, hcm L]
    have hfl : (L.filter (fun a => decide (d a = k))).length = (S.filter (fun a => d a = k)).card := by
      have hp := hperm.filter (fun a => decide (d a = k))
      rw [hp.length_eq]
      have hnd : (S.toList.filter (fun a => decide (d a = k))).Nodup := (Finset.nodup_toList S).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext a; simp [Finset.mem_filter]
    exact hfl
  let ι : Fin (ds.length + 1) → Fin n := fun k =>
    if hk : k.val = 0 then x else L.get ⟨k.val - 1, by omega⟩
  refine ⟨ι, ?_, by simp [ι], ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [ι, ha, hb, dite_true, dite_false] at hab
      exact False.elim (hx (hab ▸ (hmemL _).mp (List.get_mem L _)))
    · simp only [ι, ha, hb, dite_true, dite_false] at hab
      exact False.elim (hx (hab.symm ▸ (hmemL _).mp (List.get_mem L _)))
    · simp only [ι, ha, hb, dite_false] at hab
      have he := (List.nodup_iff_injective_get.mp hnodup) hab
      have hv : a.val - 1 = b.val - 1 := congrArg Fin.val he
      exact Fin.ext (by omega)
  · intro k hk; simp only [ι, hk, dite_false]; exact (hmemL _).mp (List.get_mem L _)
  · intro i hi
    obtain ⟨k0, hk0⟩ := List.mem_iff_get.mp ((hmemL i).mpr hi)
    exact ⟨⟨k0.val + 1, by have := k0.isLt; omega⟩, show k0.val + 1 ≠ 0 by omega, by
      dsimp only [ι]; rw [dif_neg (show k0.val + 1 ≠ 0 by omega)]; exact hk0⟩
  · intro k
    by_cases hk : k.val = 0
    · dsimp only [ι]; rw [dif_pos hk]; simp [hk]
    · dsimp only [ι]; rw [dif_neg hk]
      have hk' : k.val - 1 < L.length := by have := k.isLt; omega
      have hidx : k.val - 1 < (L.map d).length := by simp [hk']
      have hget : d (L.get ⟨k.val - 1, hk'⟩) = (L.map d).getD (k.val - 1) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
        simp [List.getElem_map]
      rw [hget, hmap_eq]
      cases hv : k.val with | zero => omega | succ r => simp

private theorem transport_frame {n m n0 m0 e : ℕ}
    {d : Fin n → ℕ} {t : Fin m → ℕ} {x : Fin n} {y : Fin m}
    {S : Finset (Fin n)} {T : Finset (Fin m)}
    {D0 T0 : List ℕ} {u0 v0 : ℕ}
    (ι : Fin n0 → Fin n) (κ : Fin m0 → Fin m)
    (hι_inj : Function.Injective ι) (hκ_inj : Function.Injective κ)
    (h0n : 0 < n0) (h0m : 0 < m0) (hu0 : 0 < u0) (hu0' : u0 < n0) (hv0 : 0 < v0) (hv0' : v0 < m0)
    (hι0 : ι ⟨0, h0n⟩ = x) (hκ0 : κ ⟨0, h0m⟩ = y)
    (hιS : ∀ k : Fin n0, k.val ≠ 0 → ι k ∈ S)
    (hκT : ∀ k : Fin m0, k.val ≠ 0 → κ k ∈ T)
    (hιcov : ∀ i ∈ S, ∃ k : Fin n0, k.val ≠ 0 ∧ ι k = i)
    (hκcov : ∀ j ∈ T, ∃ k : Fin m0, k.val ≠ 0 ∧ κ k = j)
    (hιd : ∀ k : Fin n0, d (ι k) = D0.getD k.val 0)
    (hκt : ∀ k : Fin m0, t (κ k) = T0.getD k.val 0)
    (hfr : Frame e
      (fun k : Fin n0 => D0.getD k.val 0 - if k.val = u0 then 2 else 0)
      (fun k : Fin m0 => T0.getD k.val 0 - if k.val = v0 then 2 else 0)
      ⟨0, h0n⟩ ⟨0, h0m⟩ ⟨u0, hu0'⟩ ⟨v0, hv0'⟩) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧ Frame e (remDeg d S x u) (remDeg t T y v) x y u v := by
  obtain ⟨V, F, hV, hF, hev, lV, lF, lG, hxy, huv⟩ := hfr
  refine ⟨ι ⟨u0, hu0'⟩, κ ⟨v0, hv0'⟩, hιS ⟨u0, hu0'⟩ (show u0 ≠ 0 by omega), hκT ⟨v0, hv0'⟩ (show v0 ≠ 0 by omega),
    fun k b => ι (V k b), fun k c => κ (F k c), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : ∃ k : Fin n0, ι k = i
    · obtain ⟨k, rfl⟩ := hi
      have heq : (univ.filter fun s : Fin e × Bool => ι (V s.1 s.2) = ι k).card =
                 (univ.filter fun s : Fin e × Bool => V s.1 s.2 = k).card := by
        congr 1; ext s; simp [hι_inj.eq_iff]
      rw [heq, hV k]
      have hmem : ι k ∈ S ∨ ι k = x := by
        by_cases hk : k.val = 0
        · exact Or.inr (by rw [show k = ⟨0, h0n⟩ from Fin.ext hk, hι0])
        · exact Or.inl (hιS k hk)
      have hk_eq : (ι k = ι ⟨u0, hu0'⟩) ↔ (k.val = u0) := by
        rw [hι_inj.eq_iff, Fin.ext_iff]
      simp only [remDeg, hmem, ite_true, hιd k, hk_eq]
    · push Not at hi
      have hno : ¬ (i ∈ S ∨ i = x) := by
        rintro (hS | rfl)
        · obtain ⟨k, _, hk⟩ := hιcov i hS; exact hi k hk
        · exact hi ⟨0, h0n⟩ hι0
      have h0 : (univ.filter fun s : Fin e × Bool => ι (V s.1 s.2) = i).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s _; exact hi _
      simp [remDeg, hno, h0]
  · intro j
    by_cases hj : ∃ k : Fin m0, κ k = j
    · obtain ⟨k, rfl⟩ := hj
      have heq : (univ.filter fun s : Fin e × Bool => κ (F s.1 s.2) = κ k).card =
                 (univ.filter fun s : Fin e × Bool => F s.1 s.2 = k).card := by
        congr 1; ext s; simp [hκ_inj.eq_iff]
      rw [heq, hF k]
      have hmem : κ k ∈ T ∨ κ k = y := by
        by_cases hk : k.val = 0
        · exact Or.inr (by rw [show k = ⟨0, h0m⟩ from Fin.ext hk, hκ0])
        · exact Or.inl (hκT k hk)
      have hk_eq : (κ k = κ ⟨v0, hv0'⟩) ↔ (k.val = v0) := by
        rw [hκ_inj.eq_iff, Fin.ext_iff]
      simp only [remDeg, hmem, ite_true, hκt k, hk_eq]
    · push Not at hj
      have hno : ¬ (j ∈ T ∨ j = y) := by
        rintro (hT | rfl)
        · obtain ⟨k, _, hk⟩ := hκcov j hT; exact hj k hk
        · exact hj ⟨0, h0m⟩ hκ0
      have h0 : (univ.filter fun s : Fin e × Bool => κ (F s.1 s.2) = j).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s _; exact hj _
      simp [remDeg, hno, h0]
  · intro i j
    by_cases hi : ∃ k : Fin n0, ι k = i
    · obtain ⟨k, rfl⟩ := hi
      by_cases hj : ∃ l : Fin m0, κ l = j
      · obtain ⟨l, rfl⟩ := hj
        have heq : (univ.filter fun s : Fin e × Bool × Bool => ι (V s.1 s.2.1) = ι k ∧ κ (F s.1 s.2.2) = κ l).card =
                   (univ.filter fun s : Fin e × Bool × Bool => V s.1 s.2.1 = k ∧ F s.1 s.2.2 = l).card := by
          congr 1; ext s; simp [hι_inj.eq_iff, hκ_inj.eq_iff]
        rw [heq]; exact hev k l
      · push Not at hj
        have h0 : (univ.filter fun s : Fin e × Bool × Bool => ι (V s.1 s.2.1) = ι k ∧ κ (F s.1 s.2.2) = j).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s _ h; exact hj _ h.2
        rw [h0]; exact ⟨0, rfl⟩
    · push Not at hi
      have h0 : (univ.filter fun s : Fin e × Bool × Bool => ι (V s.1 s.2.1) = i ∧ κ (F s.1 s.2.2) = j).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s _ h; exact hi _ h.1
      rw [h0]; exact ⟨0, rfl⟩
  · intro g hg k b c k' b' c' hvv
    exact lV (fun a b0 => g (ι a) (κ b0)) (fun k1 b1 => hg k1 b1) k b c k' b' c' (hι_inj hvv)
  · intro g hg k b c k' b' c' hff
    exact lF (fun a b0 => g (ι a) (κ b0)) (fun k1 c1 => hg k1 c1) k b c k' b' c' (hκ_inj hff)
  · intro a b hab k k'
    exact lG (fun i => a (ι i)) (fun j => b (κ j)) (fun k1 p q => hab k1 p q) k k'
  · obtain ⟨k, b, c, h1, h2⟩ := hxy; exact ⟨k, b, c, by dsimp only; rw [h1, hι0], by dsimp only; rw [h2, hκ0]⟩
  · obtain ⟨k, b, c, h1, h2⟩ := huv; exact ⟨k, b, c, by dsimp only; rw [h1], by dsimp only; rw [h2]⟩

private def cntD {n : ℕ} (d : Fin n → ℕ) (S : Finset (Fin n)) (k : ℕ) : ℕ :=
  (S.filter (fun i => d i = k)).card

private theorem card_eq_sum_cntD {n : ℕ} (d : Fin n → ℕ) (S : Finset (Fin n)) (lo hi : ℕ)
    (hr : ∀ i ∈ S, lo ≤ d i ∧ d i ≤ hi) :
    S.card = ∑ k ∈ Icc lo hi, cntD d S k := by
  have h := Finset.sum_fiberwise_of_maps_to (s := S) (t := Icc lo hi) (g := d) (f := fun _ => (1 : ℕ))
    (fun i hi' => Finset.mem_Icc.mpr (hr i hi'))
  simpa [cntD] using h.symm

private theorem sum_eq_sum_cntD {n : ℕ} (d : Fin n → ℕ) (S : Finset (Fin n)) (lo hi : ℕ)
    (f : ℕ → ℕ) (hr : ∀ i ∈ S, lo ≤ d i ∧ d i ≤ hi) :
    ∑ i ∈ S, f (d i) = ∑ k ∈ Icc lo hi, cntD d S k * f k := by
  have h := Finset.sum_fiberwise_of_maps_to (s := S) (t := Icc lo hi) (g := d) (f := fun i => f (d i))
    (fun i hi' => Finset.mem_Icc.mpr (hr i hi'))
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : ∑ i ∈ S.filter (fun i => d i = k), f (d i) = ∑ _i ∈ S.filter (fun i => d i = k), f k :=
    Finset.sum_congr rfl fun i hi' => by rw [(Finset.mem_filter.mp hi').2]
  rw [hc, Finset.sum_const, smul_eq_mul]; rfl

private theorem foldl_base_inj (B : ℕ) (hB : 0 < B) :
    ∀ (l1 l2 : List ℕ) (s1 s2 : ℕ),
      l1.length = l2.length →
      (∀ x ∈ l1, x < B) → (∀ y ∈ l2, y < B) →
      l1.foldl (fun a c => a * B + c) s1 = l2.foldl (fun a c => a * B + c) s2 →
      s1 = s2 ∧ l1 = l2 := by
  have step_bound : ∀ (l : List ℕ) (s : ℕ), (∀ x ∈ l, x < B) →
      s * B ^ l.length ≤ l.foldl (fun a c => a * B + c) s ∧
      l.foldl (fun a c => a * B + c) s < (s + 1) * B ^ l.length := by
    intro l; induction l with
    | nil => intro s _; simp
    | cons x r ih =>
      intro s hb
      have hx : x < B := hb x (by simp)
      have hr : ∀ y ∈ r, y < B := fun y hy => hb y (by simp [hy])
      obtain ⟨hlo, hhi⟩ := ih (s * B + x) hr
      simp only [List.foldl_cons, List.length_cons, pow_succ']
      constructor
      · calc s * (B * B ^ r.length) = (s * B) * B ^ r.length := by ring
          _ ≤ (s * B + x) * B ^ r.length := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
          _ ≤ _ := hlo
      · calc _ < (s * B + x + 1) * B ^ r.length := hhi
          _ ≤ (s * B + B) * B ^ r.length := Nat.mul_le_mul_right _ (by omega)
          _ = (s + 1) * (B * B ^ r.length) := by ring
  intro l1; induction l1 with
  | nil =>
    intro l2 s1 s2 hl _ _ heq
    cases l2 with | nil => exact ⟨by simpa using heq, rfl⟩ | cons _ _ => simp at hl
  | cons x r1 ih =>
    intro l2 s1 s2 hl h1 h2 heq
    cases l2 with
    | nil => simp at hl
    | cons y r2 =>
      simp only [List.length_cons] at hl
      have hl' : r1.length = r2.length := by omega
      have hx : x < B := h1 x (by simp)
      have hy : y < B := h2 y (by simp)
      have hr1 : ∀ z ∈ r1, z < B := fun z hz => h1 z (by simp [hz])
      have hr2 : ∀ z ∈ r2, z < B := fun z hz => h2 z (by simp [hz])
      simp only [List.foldl_cons] at heq
      obtain ⟨hlo1, hhi1⟩ := step_bound r1 (s1 * B + x) hr1
      obtain ⟨hlo2, hhi2⟩ := step_bound r2 (s2 * B + y) hr2
      rw [← hl'] at hlo2 hhi2
      have hpow : 0 < B ^ r1.length := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
      have hmul : s1 * B + x = s2 * B + y := by
        have hlt1 : s1 * B + x < s2 * B + y + 1 :=
          Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hlo1 (heq ▸ hhi2))
        have hlt2 : s2 * B + y < s1 * B + x + 1 :=
          Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hlo2 (heq.symm ▸ hhi1))
        omega
      have hsx : s1 = s2 ∧ x = y := by
        have h1' : s1 < s2 + 1 := by by_contra! hge; have := Nat.mul_le_mul_right B hge; nlinarith
        have h2' : s2 < s1 + 1 := by by_contra! hge; have := Nat.mul_le_mul_right B hge; nlinarith
        have hs12 : s1 = s2 := by omega
        exact ⟨hs12, by subst hs12; omega⟩
      obtain ⟨_, hrr⟩ := ih r2 (s1 * B + x) (s2 * B + y) hl' hr1 hr2 heq
      exact ⟨hsx.1, by rw [hsx.2, hrr]⟩

private def expandOf (lo : ℕ) (cs : List ℕ) : List ℕ :=
  (List.range cs.length).flatMap (fun i => List.replicate (cs.getD i 0) (lo + i))

private theorem expand_pairwise : ∀ (lo : ℕ) (cs : List ℕ), (expandOf lo cs).Pairwise (· ≤ ·) := by
  intro lo cs; unfold expandOf
  induction cs generalizing lo with
  | nil => simp
  | cons c r ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.getD_cons_zero, add_zero, List.getD_cons_succ]
    refine List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ?_, ?_⟩
    · have h := ih (lo + 1)
      have heq : (fun i => List.replicate (r.getD i 0) (lo + (i + 1))) =
                 (fun i => List.replicate (r.getD i 0) (lo + 1 + i)) := by funext i; congr 1; omega
      rw [heq]; exact h
    · intro a ha b hb
      rw [(List.mem_replicate.mp ha).2]
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hb
      rw [(List.mem_replicate.mp hi).2]; omega

private theorem expand_len_count (lo : ℕ) (cs : List ℕ) :
    (expandOf lo cs).length = cs.sum ∧
    ∀ k, (expandOf lo cs).count k = if lo ≤ k ∧ k < lo + cs.length then cs.getD (k - lo) 0 else 0 := by
  unfold expandOf
  induction cs generalizing lo with
  | nil => simp
  | cons c r ih =>
    obtain ⟨hl, hc⟩ := ih (lo + 1)
    have heq : (List.range (c :: r).length).flatMap (fun i => List.replicate ((c :: r).getD i 0) (lo + i)) =
        List.replicate c lo ++
        (List.range r.length).flatMap (fun i => List.replicate (r.getD i 0) (lo + 1 + i)) := by
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [List.getD_cons_zero, add_zero, List.getD_cons_succ]
      congr 1; congr 1; funext i; congr 1; omega
    rw [heq]
    refine ⟨by rw [List.length_append, List.length_replicate, hl, List.sum_cons], fun k => ?_⟩
    rw [List.count_append, hc k, List.count_replicate]
    by_cases hkl : k = lo
    · subst k; simp
    · by_cases hgr : lo + 1 ≤ k ∧ k < lo + 1 + r.length
      · have hgr' : lo ≤ k ∧ k < lo + (r.length + 1) := by omega
        have hsub : k - lo = (k - (lo + 1)) + 1 := by omega
        simp only [List.length_cons, Ne.symm hkl, hgr, hgr', hsub, beq_iff_eq, ite_false, List.getD_cons_succ, zero_add]
      · have hgr' : ¬ (lo ≤ k ∧ k < lo + (r.length + 1)) := by omega
        simp only [List.length_cons, Ne.symm hkl, hgr, hgr', beq_iff_eq, ite_false, zero_add]

private def packLe6 (dx ty : ℕ) (c : List ℕ) : ℕ :=
  c.foldl (fun acc x => acc * 32 + x) (dx - 2 + 2 * (ty - 3))

private def packGe4 (dx ty : ℕ) (c : List ℕ) : ℕ :=
  c.foldl (fun acc x => acc * 16 + x) (dx - 2 + 2 * (ty - 3))

private def cntList (ds : List ℕ) (lo hi : ℕ) : List ℕ :=
  (List.range (hi - lo + 1)).map (fun k => ds.count (lo + k))

private def witKeyLe6 (w : Wit) : ℕ :=
  packLe6 (w.ds.headD 0) (w.ts.headD 0) (cntList w.ds.tail 3 6 ++ cntList w.ts.tail 3 6)

private def witKeyGe4 (w : Wit) : ℕ :=
  packGe4 (w.ds.headD 0) (w.ts.headD 0) (cntList w.ds.tail 4 10 ++ cntList w.ts.tail 4 10)

private theorem list_eq_expandOf (lo hi : ℕ) (ds : List ℕ) (hs : ds.Pairwise (· ≤ ·))
    (hr : ∀ x ∈ ds, lo ≤ x ∧ x ≤ hi) (hle : lo ≤ hi) :
    ds = expandOf lo (cntList ds lo hi) := by
  have hlen : (cntList ds lo hi).length = hi - lo + 1 := by simp [cntList]
  have h := expand_len_count lo (cntList ds lo hi)
  refine sort_eq_of_count_eq ds (expandOf lo (cntList ds lo hi)) hs (expand_pairwise lo _) fun k => ?_
  rw [h.2 k, hlen]
  by_cases hk : lo ≤ k ∧ k < lo + (hi - lo + 1)
  · simp only [hk, cntList]
    have hidx : k - lo < hi - lo + 1 := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx, Option.map_some, Option.getD_some]
    congr 1; omega
  · simp only [hk, ite_false]
    exact List.count_eq_zero.mpr fun hm => hk (by have := hr k hm; omega)

private theorem head_cons_of_nonempty (l : List ℕ) (h : 1 ≤ l.length) :
    l = l.headD 0 :: l.tail := by
  cases l with | nil => simp at h | cons a r => rfl

private theorem pack_decode_inj (B lo hi len : ℕ) (hB : 0 < B) (_hlen : hi - lo + 1 = len)
    (dx1 ty1 dx2 ty2 : ℕ) (hx1 : 2 ≤ dx1 ∧ dx1 ≤ 3) (hy1 : 3 ≤ ty1 ∧ ty1 ≤ 5)
    (hx2 : 2 ≤ dx2 ∧ dx2 ≤ 3) (hy2 : 3 ≤ ty2 ∧ ty2 ≤ 5)
    (c1 c2 : List ℕ) (hc1 : c1.length = 2 * len) (hc2 : c2.length = 2 * len)
    (hb1 : ∀ x ∈ c1, x < B) (hb2 : ∀ y ∈ c2, y < B)
    (heq : c1.foldl (fun a c => a * B + c) (dx1 - 2 + 2 * (ty1 - 3)) =
           c2.foldl (fun a c => a * B + c) (dx2 - 2 + 2 * (ty2 - 3))) :
    dx1 = dx2 ∧ ty1 = ty2 ∧ c1 = c2 := by
  obtain ⟨hs, hc⟩ := foldl_base_inj B hB c1 c2 _ _ (by omega) hb1 hb2 heq
  exact ⟨by omega, by omega, hc⟩

private inductive ITree | N | B (k idx : ℕ) (sw : Bool) (l r : ITree)

private def ITree.find : ITree → ℕ → Option (ℕ × Bool)
  | .N, _ => none
  | .B k idx sw l r, x => if x == k then some (idx, sw) else if x < k then l.find x else r.find x

private def checkEntry (getW : ℕ → Option Wit) (isLe6 : Bool) (k idx : ℕ) (sw : Bool) : Bool :=
  match getW idx with
  | none => false
  | some w =>
    let w2 := if sw then ⟨w.ts, w.ds, w.v, w.u, []⟩ else w
    let lo := if isLe6 then 3 else 4
    let hi := if isLe6 then 6 else 10
    let B := if isLe6 then 32 else 16
    let cs := cntList w2.ds.tail lo hi ++ cntList w2.ts.tail lo hi
    let p0 := w2.ds.headD 0 - 2 + 2 * (w2.ts.headD 0 - 3)
    (if sw then w.ds.headD 0 == 3 && w.ts.headD 0 == 3 else true) &&
    decide (2 ≤ w2.ds.length ∧ 2 ≤ w2.ts.length ∧
            2 ≤ w2.ds.headD 0 ∧ w2.ds.headD 0 ≤ 3 ∧
            3 ≤ w2.ts.headD 0 ∧ w2.ts.headD 0 ≤ 5) &&
    isSorted w2.ds.tail && isSorted w2.ts.tail &&
    w2.ds.tail.all (fun x => decide (lo ≤ x ∧ x ≤ hi)) &&
    w2.ts.tail.all (fun y => decide (lo ≤ y ∧ y ≤ hi)) &&
    cs.all (fun c => decide (c < B)) &&
    (cs.foldl (fun a c => a * B + c) p0 == k)

private def ITree.allOk (getW : ℕ → Option Wit) (isLe6 : Bool) : ITree → Bool
  | .N => true
  | .B k idx sw l r => checkEntry getW isLe6 k idx sw && l.allOk getW isLe6 && r.allOk getW isLe6

private theorem ITree_find_ok (getW : ℕ → Option Wit) (isLe6 : Bool) (tr : ITree)
    (hok : tr.allOk getW isLe6 = true) (k idx : ℕ) (sw : Bool)
    (hf : tr.find k = some (idx, sw)) :
    checkEntry getW isLe6 k idx sw = true := by
  induction tr with
  | N => simp [ITree.find] at hf
  | B k0 idx0 sw0 l r ihl ihr =>
    simp only [ITree.allOk, Bool.and_eq_true] at hok
    simp only [ITree.find] at hf
    split at hf
    · rename_i heq
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      simp only [beq_iff_eq] at heq
      rw [heq, ← hf.1, ← hf.2]; exact hok.1.1
    · split at hf
      · exact ihl hok.1.2 hf
      · exact ihr hok.2 hf

private theorem checkEntry_transport {n m e : ℕ}
    {d : Fin n → ℕ} {t : Fin m → ℕ} {x : Fin n} {y : Fin m}
    {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card + 2)
    (hdx : 2 ≤ d x ∧ d x ≤ 3) (hty : 3 ≤ t y ∧ t y ≤ 5)
    (lo hi B len : ℕ) (isLe6 : Bool)
    (hlo : lo = if isLe6 then 3 else 4) (hhi : hi = if isLe6 then 6 else 10)
    (hB : B = if isLe6 then 32 else 16) (hBpos : 0 < B) (hlen : hi - lo + 1 = len)
    (hrS : ∀ i ∈ S, lo ≤ d i ∧ d i ≤ hi) (hrT : ∀ j ∈ T, lo ≤ t j ∧ t j ≤ hi)
    (cS cT : List ℕ) (hcS_eq : cS = (List.range len).map (fun r => cntD d S (lo + r)))
    (hcT_eq : cT = (List.range len).map (fun r => cntD t T (lo + r)))
    (hcntB : ∀ c ∈ cS ++ cT, c < B)
    (getW : ℕ → Option Wit) (hall : ∀ idx w, getW idx = some w → checkWit w = true)
    (idx : ℕ) (sw : Bool)
    (hce : checkEntry getW isLe6 ((cS ++ cT).foldl (fun a c => a * B + c) (d x - 2 + 2 * (t y - 3))) idx sw = true) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧ Frame e (remDeg d S x u) (remDeg t T y v) x y u v := by
  have hcS_len : cS.length = len := by simp [hcS_eq]
  have hcT_len : cT.length = len := by simp [hcT_eq]
  unfold checkEntry at hce
  cases hw : getW idx with
  | none => simp [hw] at hce
  | some w =>
    have hlo_le : lo ≤ hi := by cases isLe6 <;> simp [hlo, hhi]
    simp only [hw, ← hlo, ← hhi, ← hB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hce
    rcases hce with ⟨⟨⟨⟨⟨⟨⟨_, hdim⟩, hso1⟩, hso2⟩, hb1⟩, hb2⟩, hcb⟩, hkeq⟩
    let w2 : Wit := if sw then ⟨w.ts, w.ds, w.v, w.u, []⟩ else w
    have hcb_w2 : ∀ c ∈ cntList w2.ds.tail lo hi ++ cntList w2.ts.tail lo hi, c < B := by
      intro c hc; simpa only [decide_eq_true_eq] using List.all_eq_true.mp hcb c hc
    have hlen_c1 : (cntList w2.ds.tail lo hi).length = len := by simp [cntList, hlen]
    have hlen_c2 : (cntList w2.ts.tail lo hi).length = len := by simp [cntList, hlen]
    have hlen1 : (cntList w2.ds.tail lo hi ++ cntList w2.ts.tail lo hi).length = 2 * len := by
      rw [List.length_append, hlen_c1, hlen_c2]; omega
    have hlen2 : (cS ++ cT).length = 2 * len := by rw [List.length_append, hcS_len, hcT_len]; omega
    obtain ⟨hdx_eq, hty_eq, hcs_eq⟩ := pack_decode_inj B lo hi len hBpos hlen
      (w2.ds.headD 0) (w2.ts.headD 0) (d x) (t y) ⟨hdim.2.2.1, hdim.2.2.2.1⟩ ⟨hdim.2.2.2.2.1, hdim.2.2.2.2.2⟩
      hdx hty _ _ hlen1 hlen2 hcb_w2 hcntB hkeq
    have hc1_eq : cntList w2.ds.tail lo hi = cS := by
      have := congrArg (List.take len) hcs_eq
      rw [List.take_left' hlen_c1, List.take_left' hcS_len] at this; exact this
    have hc2_eq : cntList w2.ts.tail lo hi = cT := by
      have := congrArg (List.drop len) hcs_eq
      rw [List.drop_left' hlen_c1, List.drop_left' hcS_len] at this; exact this
    have hds_eq : w2.ds = d x :: expandOf lo cS := by
      rw [head_cons_of_nonempty w2.ds (le_trans (by decide : 1 ≤ 2) hdim.1), hdx_eq, ← hc1_eq]
      congr 1
      exact list_eq_expandOf lo hi w2.ds.tail (isSorted_pairwise _ hso1)
        (fun a ha => by simpa only [decide_eq_true_eq] using List.all_eq_true.mp hb1 a ha) hlo_le
    have hts_eq : w2.ts = t y :: expandOf lo cT := by
      rw [head_cons_of_nonempty w2.ts (le_trans (by decide : 1 ≤ 2) hdim.2.1), hty_eq, ← hc2_eq]
      congr 1
      exact list_eq_expandOf lo hi w2.ts.tail (isSorted_pairwise _ hso2)
        (fun a ha => by simpa only [decide_eq_true_eq] using List.all_eq_true.mp hb2 a ha) hlo_le
    have hcw : checkWit w = true := hall idx w hw
    obtain ⟨hu1, hun, hv1, hvm, h0n, h0m, hfr_w⟩ := checkWit_sound w hcw
    have hfr2 : 1 ≤ w2.u ∧ w2.u < w2.ds.length ∧ 1 ≤ w2.v ∧ w2.v < w2.ts.length ∧
        Frame (w2.ds.length + w2.ts.length)
          (fun i : Fin w2.ds.length => w2.ds.getD i.val 0 - if i.val = w2.u then 2 else 0)
          (fun j : Fin w2.ts.length => w2.ts.getD j.val 0 - if j.val = w2.v then 2 else 0)
          ⟨0, by cases sw <;> simp [w2, h0n, h0m]⟩ ⟨0, by cases sw <;> simp [w2, h0n, h0m]⟩
          ⟨w2.u, by cases sw <;> simp [w2, hun, hvm]⟩ ⟨w2.v, by cases sw <;> simp [w2, hun, hvm]⟩ := by
      cases sw with
      | false => exact ⟨hu1, hun, hv1, hvm, hfr_w⟩
      | true =>
        refine ⟨hv1, hvm, hu1, hun, ?_⟩
        change Frame (w.ts.length + w.ds.length)
          (fun i : Fin w.ts.length => w.ts.getD i.val 0 - if i.val = w.v then 2 else 0)
          (fun j : Fin w.ds.length => w.ds.getD j.val 0 - if j.val = w.u then 2 else 0)
          ⟨0, h0m⟩ ⟨0, h0n⟩ ⟨w.v, hvm⟩ ⟨w.u, hun⟩
        rw [Nat.add_comm w.ts.length w.ds.length]; exact dual_frame hfr_w
    have hsum_eq : ∀ {p : ℕ} (f : Fin p → ℕ) (U : Finset (Fin p)),
        (∀ i ∈ U, lo ≤ f i ∧ f i ≤ hi) →
        (expandOf lo ((List.range len).map (fun r => cntD f U (lo + r)))).length = U.card := by
      intro p f U hr
      rw [(expand_len_count lo _).1, card_eq_sum_cntD f U lo hi hr]
      have hsr : ∀ (k : ℕ) (g : ℕ → ℕ), ((List.range k).map g).sum = ∑ r ∈ Finset.range k, g r := by
        intro k g; induction k with
        | zero => simp
        | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
      rw [hsr]
      refine Finset.sum_bij (fun r _ => lo + r)
        (fun r hr' => Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hr'; omega))
        (fun _ _ _ _ h => by omega)
        (fun k hk => ⟨k - lo, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega), by rw [Finset.mem_Icc] at hk; omega⟩)
        (fun _ _ => rfl)
    have hcnt_eq : ∀ {p : ℕ} (f : Fin p → ℕ) (U : Finset (Fin p)),
        (∀ i ∈ U, lo ≤ f i ∧ f i ≤ hi) →
        ∀ k, (U.filter (fun i => f i = k)).card = (expandOf lo ((List.range len).map (fun r => cntD f U (lo + r)))).count k := by
      intro p f U hr k
      rw [(expand_len_count lo _).2 k]; simp only [List.length_map, List.length_range]
      by_cases hk : lo ≤ k ∧ k < lo + len
      · simp only [hk]
        have hidx : k - lo < len := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx, Option.map_some, Option.getD_some]
        rw [show lo + (k - lo) = k by omega]; rfl
      · simp only [hk, ite_false]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi' heq; exact hk (by have := hr i hi'; omega)
    have hcard_S : (expandOf lo cS).length = S.card := by rw [hcS_eq]; exact hsum_eq d S hrS
    have hcard_T : (expandOf lo cT).length = T.card := by rw [hcT_eq]; exact hsum_eq t T hrT
    obtain ⟨ι, hι_inj, hι0, hιS, hιcov, hιd⟩ := exists_inj_of_sorted n d x S hx (expandOf lo cS) hcard_S (expand_pairwise lo cS) (by rw [hcS_eq]; exact hcnt_eq d S hrS)
    obtain ⟨κ, hκ_inj, hκ0, hκT, hκcov, hκt⟩ := exists_inj_of_sorted m t y T hy (expandOf lo cT) hcard_T (expand_pairwise lo cT) (by rw [hcT_eq]; exact hcnt_eq t T hrT)
    have hlenD : w2.ds.length = (expandOf lo cS).length + 1 := by rw [hds_eq]; simp
    have hlenT : w2.ts.length = (expandOf lo cT).length + 1 := by rw [hts_eq]; simp
    have he_eq : w2.ds.length + w2.ts.length = e := by omega
    obtain ⟨hu2, hu2', hv2, hv2', hfr'⟩ := hfr2
    have hcast : ∀ (a b : ℕ) (h : a = b) (f : Fin a → ℕ) (g : Fin b → ℕ),
        (∀ k : Fin a, f k = g (k.cast h)) →
        ∀ (a' b' : ℕ) (h' : a' = b') (f' : Fin a' → ℕ) (g' : Fin b' → ℕ),
        (∀ k : Fin a', f' k = g' (k.cast h')) →
        ∀ (u0 : ℕ) (hu : u0 < a) (v0 : ℕ) (hv : v0 < a') (ha0 : 0 < a) (ha0' : 0 < a'),
        Frame (a + a') f f' ⟨0, ha0⟩ ⟨0, ha0'⟩ ⟨u0, hu⟩ ⟨v0, hv⟩ →
        Frame (b + b') g g' ⟨0, h ▸ ha0⟩ ⟨0, h' ▸ ha0'⟩ ⟨u0, h ▸ hu⟩ ⟨v0, h' ▸ hv⟩ := by
      intro a b h; subst h; intro f g hfg a' b' h'; subst h'; intro f' g' hfg' u0 hu v0 hv ha0 ha0' hF0
      have hfeq : f = g := funext hfg; have hfeq' : f' = g' := funext hfg'
      subst hfeq hfeq'; exact hF0
    have hfr_cast := hcast w2.ds.length ((expandOf lo cS).length + 1) hlenD
      (fun k => w2.ds.getD k.val 0 - if k.val = w2.u then 2 else 0)
      (fun k => (d x :: expandOf lo cS).getD k.val 0 - if k.val = w2.u then 2 else 0)
      (fun k => congrArg (fun l : List ℕ => l.getD k.val 0 - if k.val = w2.u then 2 else 0) hds_eq)
      w2.ts.length ((expandOf lo cT).length + 1) hlenT
      (fun k => w2.ts.getD k.val 0 - if k.val = w2.v then 2 else 0)
      (fun k => (t y :: expandOf lo cT).getD k.val 0 - if k.val = w2.v then 2 else 0)
      (fun k => congrArg (fun l : List ℕ => l.getD k.val 0 - if k.val = w2.v then 2 else 0) hts_eq)
      w2.u hu2' w2.v hv2' (by omega) (by omega) hfr'
    have hfr_e : Frame e
        (fun k : Fin ((expandOf lo cS).length + 1) => (d x :: expandOf lo cS).getD k.val 0 - if k.val = w2.u then 2 else 0)
        (fun k : Fin ((expandOf lo cT).length + 1) => (t y :: expandOf lo cT).getD k.val 0 - if k.val = w2.v then 2 else 0)
        ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨w2.u, by omega⟩ ⟨w2.v, by omega⟩ := by
      have : (expandOf lo cS).length + 1 + ((expandOf lo cT).length + 1) = e := by omega
      rw [← this]; exact hfr_cast
    exact transport_frame ι κ hι_inj hκ_inj (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hι0 hκ0 hιS hκT hιcov hκcov hιd hκt hfr_e

private abbrev Box := List (ℕ × Option ℕ)

private def inBox (b : Box) (v : List ℕ) : Prop :=
  ∀ i < 8, (b.getD i (0, none)).1 ≤ v.getD i 0 ∧
    match (b.getD i (0, none)).2 with | none => True | some u => v.getD i 0 ≤ u

private def rowCoeffs (p q : ℕ) : List Int :=
  let ip : Int := p; let iq : Int := q
  [ip - 2*iq, 2*ip - 2*iq, 3*ip - 2*iq, 4*ip - 2*iq,
   iq - 2*ip, 2*iq - 2*ip, 3*iq - 2*ip, 4*iq - 2*ip]

private def addOptInt : Option Int → Option Int → Option Int
  | some a, some b => some (a + b)
  | _, _ => none

private def sumLoEx (cs : List Int) (b : Box) (skip : ℕ) : Option Int :=
  (List.range 8).foldl (fun acc j =>
    if j == skip then acc
    else
      let c := cs.getD j 0; let (lo, hi) := b.getD j (0, none)
      addOptInt acc (if c > 0 then some (c * (lo : Int)) else if c < 0 then hi.map (fun u => c * (u : Int)) else some 0)) (some 0)

private def sumHiEx (cs : List Int) (b : Box) (skip : ℕ) : Option Int :=
  (List.range 8).foldl (fun acc j =>
    if j == skip then acc
    else
      let c := cs.getD j 0; let (lo, hi) := b.getD j (0, none)
      addOptInt acc (if c > 0 then hi.map (fun u => c * (u : Int)) else if c < 0 then some (c * (lo : Int)) else some 0)) (some 0)

private def foldSumEx (cs : List Int) (v : List ℕ) (skip : ℕ) : Int :=
  (List.range 8).foldl (fun acc j => if j == skip then acc else acc + cs.getD j 0 * (v.getD j 0 : Int)) 0

private theorem sumLoEx_le (cs : List Int) (b : Box) (v : List ℕ) (skip : ℕ) (s : Int)
    (hb : inBox b v) (hs : sumLoEx cs b skip = some s) : s ≤ foldSumEx cs v skip := by
  have hgen : ∀ (l : List ℕ) (a0 : Option Int) (v0 s' : Int),
      (∀ j ∈ l, j < 8) → (∀ a, a0 = some a → a ≤ v0) →
      l.foldl (fun acc j =>
        if j == skip then acc
        else addOptInt acc (let c := cs.getD j 0; let (lo, hi) := b.getD j (0, none)
          if c > 0 then some (c * (lo : Int)) else if c < 0 then hi.map (fun u => c * (u : Int)) else some 0)) a0 = some s' →
      s' ≤ l.foldl (fun acc j => if j == skip then acc else acc + cs.getD j 0 * (v.getD j 0 : Int)) v0 := by
    intro l; induction l with
    | nil => intro a0 v0 s' _ ha hf; simp at hf; exact ha s' hf
    | cons j r ih =>
      intro a0 v0 s' hj ha hf
      have hj8 := hj j (by simp); have hjr : ∀ k ∈ r, k < 8 := fun k hk => hj k (by simp [hk])
      simp only [List.foldl_cons] at hf ⊢
      by_cases hjs : j = skip
      · simp only [hjs, beq_self_eq_true, ite_true] at hf ⊢; exact ih a0 v0 s' hjr ha hf
      · have hne : (j == skip) = false := beq_false_of_ne hjs
        simp only [hne, Bool.false_eq_true, ite_false] at hf ⊢
        refine ih _ _ s' hjr ?_ hf
        intro a ha'
        cases a0 with
        | none => simp [addOptInt] at ha'
        | some a0' =>
          have hle0 := ha a0' rfl; obtain ⟨hlo, hhi⟩ := hb j hj8
          by_cases hcpos : cs.getD j 0 > 0
          · simp only [hcpos, ite_true, addOptInt, Option.some.injEq] at ha'
            rw [← ha']; exact add_le_add hle0 (mul_le_mul_of_nonneg_left (by exact_mod_cast hlo) (by omega))
          · by_cases hcneg : cs.getD j 0 < 0
            · simp only [hcpos, hcneg, ite_false, ite_true] at ha'
              cases hopt : (b.getD j (0, none)).2 with
              | none =>
                rw [hopt] at ha'; simp [addOptInt] at ha'
              | some u =>
                rw [hopt] at ha' hhi
                dsimp only [Option.map, Option.bind, pure, addOptInt] at ha' hhi
                have ha_eq : a0' + cs.getD j 0 * (u : Int) = a := Option.some.inj ha'
                have hu_le : v.getD j 0 ≤ u := hhi
                rw [← ha_eq]; exact add_le_add hle0 (mul_le_mul_of_nonpos_left (by exact_mod_cast hu_le) (by omega))
            · have hc0 : cs.getD j 0 = 0 := by omega
              simp only [hc0, lt_self_iff_false, ite_false, addOptInt, Option.some.injEq] at ha' ⊢; omega
  exact hgen (List.range 8) (some 0) 0 s (fun j hj => List.mem_range.mp hj) (fun a ha => by cases ha; rfl) hs

private theorem le_sumHiEx (cs : List Int) (b : Box) (v : List ℕ) (skip : ℕ) (s : Int)
    (hb : inBox b v) (hs : sumHiEx cs b skip = some s) : foldSumEx cs v skip ≤ s := by
  have hgen : ∀ (l : List ℕ) (a0 : Option Int) (v0 s' : Int),
      (∀ j ∈ l, j < 8) → (∀ a, a0 = some a → v0 ≤ a) →
      l.foldl (fun acc j =>
        if j == skip then acc
        else addOptInt acc (let c := cs.getD j 0; let (lo, hi) := b.getD j (0, none)
          if c > 0 then hi.map (fun u => c * (u : Int)) else if c < 0 then some (c * (lo : Int)) else some 0)) a0 = some s' →
      l.foldl (fun acc j => if j == skip then acc else acc + cs.getD j 0 * (v.getD j 0 : Int)) v0 ≤ s' := by
    intro l; induction l with
    | nil => intro a0 v0 s' _ ha hf; simp at hf; exact ha s' hf
    | cons j r ih =>
      intro a0 v0 s' hj ha hf
      have hj8 := hj j (by simp); have hjr : ∀ k ∈ r, k < 8 := fun k hk => hj k (by simp [hk])
      simp only [List.foldl_cons] at hf ⊢
      by_cases hjs : j = skip
      · simp only [hjs, beq_self_eq_true, ite_true] at hf ⊢; exact ih a0 v0 s' hjr ha hf
      · have hne : (j == skip) = false := beq_false_of_ne hjs
        simp only [hne, Bool.false_eq_true, ite_false] at hf ⊢
        refine ih _ _ s' hjr ?_ hf
        intro a ha'
        cases a0 with
        | none => simp [addOptInt] at ha'
        | some a0' =>
          have hle0 := ha a0' rfl; obtain ⟨hlo, hhi⟩ := hb j hj8
          by_cases hcpos : cs.getD j 0 > 0
          · simp only [hcpos, ite_true] at ha'
            cases hopt : (b.getD j (0, none)).2 with
            | none =>
              rw [hopt] at ha'; simp [addOptInt] at ha'
            | some u =>
              rw [hopt] at ha' hhi
              dsimp only [Option.map, Option.bind, pure, addOptInt] at ha' hhi
              have ha_eq : a0' + cs.getD j 0 * (u : Int) = a := Option.some.inj ha'
              have hu_le : v.getD j 0 ≤ u := hhi
              rw [← ha_eq]; exact add_le_add hle0 (mul_le_mul_of_nonneg_left (by exact_mod_cast hu_le) (by omega))
          · by_cases hcneg : cs.getD j 0 < 0
            · simp only [hcpos, hcneg, ite_false, ite_true, addOptInt, Option.some.injEq] at ha'
              rw [← ha']; exact add_le_add hle0 (mul_le_mul_of_nonpos_left (by exact_mod_cast hlo) (by omega))
            · have hc0 : cs.getD j 0 = 0 := by omega
              simp only [hc0, lt_self_iff_false, ite_false, addOptInt, Option.some.injEq] at ha' ⊢; omega
  exact hgen (List.range 8) (some 0) 0 s (fun j hj => List.mem_range.mp hj) (fun a ha => by cases ha; rfl) hs

private theorem foldSumEx_split (cs : List Int) (v : List ℕ) (i : ℕ) (hi : i < 8) :
    foldSumEx cs v 8 = foldSumEx cs v i + cs.getD i 0 * (v.getD i 0 : Int) := by
  have hgen : ∀ (l : List ℕ) (a0 : Int),
      (∀ j ∈ l, j < 8) → l.Nodup →
      l.foldl (fun acc j => if j == 8 then acc else acc + cs.getD j 0 * (v.getD j 0 : Int)) a0 =
      l.foldl (fun acc j => if j == i then acc else acc + cs.getD j 0 * (v.getD j 0 : Int)) a0 +
      if i ∈ l then cs.getD i 0 * (v.getD i 0 : Int) else 0 := by
    intro l; induction l with
    | nil => intro a0 _ _; simp
    | cons j r ih =>
      intro a0 hj hnd
      have hj8 := hj j (by simp); have hjr : ∀ k ∈ r, k < 8 := fun k hk => hj k (by simp [hk])
      have ⟨hjnot, hrnd⟩ := List.nodup_cons.mp hnd
      have hne8 : (j == 8) = false := beq_false_of_ne (by omega)
      simp only [List.foldl_cons, hne8, Bool.false_eq_true, ite_false]
      by_cases hji : j = i
      · subst j
        simp only [beq_self_eq_true, ite_true, List.mem_cons, true_or, hjnot]
        rw [ih _ hjr hrnd]; simp only [hjnot, ite_false, add_zero]
        have hshift : ∀ (t : List ℕ) (x y : Int),
            t.foldl (fun acc k => if k == i then acc else acc + cs.getD k 0 * (v.getD k 0 : Int)) (x + y) =
            t.foldl (fun acc k => if k == i then acc else acc + cs.getD k 0 * (v.getD k 0 : Int)) x + y := by
          intro t; induction t with
          | nil => intro x y; rfl
          | cons k r' ih' =>
            intro x y; simp only [List.foldl_cons]; split
            · exact ih' x y
            · rw [show x + y + cs.getD k 0 * (v.getD k 0 : Int) = (x + cs.getD k 0 * (v.getD k 0 : Int)) + y by ring]
              exact ih' _ y
        rw [hshift]
      · have hnei : (j == i) = false := beq_false_of_ne hji
        simp only [hnei, Bool.false_eq_true, ite_false, List.mem_cons, Ne.symm hji, false_or]
        exact ih _ hjr hrnd
  simpa [foldSumEx, List.mem_range.mpr hi] using hgen (List.range 8) 0 (fun j hj => List.mem_range.mp hj) List.nodup_range

private def minOpt (o : Option ℕ) (u : ℕ) : Option ℕ :=
  match o with | none => some u | some u0 => some (min u0 u)

private def tightenOne (cs : List Int) (rlo rhi : Int) (b : Box) (i : ℕ) : Option Box :=
  let c := cs.getD i 0
  if c == 0 then some b
  else
    let (li, ui) := b.getD i (0, none)
    let smn := sumLoEx cs b i; let smx := sumHiEx cs b i
    if c > 0 then
      let u1 : Option (Option ℕ) := match smn with
        | none => some ui | some s => if rhi < s then none else some (minOpt ui ((rhi - s) / c).toNat)
      let l1 : ℕ := match smx with
        | none => li | some s => if rlo > s then max li ((rlo - s + c - 1) / c).toNat else li
      match u1 with
      | none => none
      | some ui' => if match ui' with | none => false | some uv => l1 > uv then none else some (b.set i (l1, ui'))
    else
      let ac := -c
      let u1 : Option (Option ℕ) := match smx with
        | none => some ui | some s => if s < rlo then none else some (minOpt ui ((s - rlo) / ac).toNat)
      let l1 : ℕ := match smn with
        | none => li | some s => if s > rhi then max li ((s - rhi + ac - 1) / ac).toNat else li
      match u1 with
      | none => none
      | some ui' => if match ui' with | none => false | some uv => l1 > uv then none else some (b.set i (l1, ui'))

private theorem tightenOne_sound (cs : List Int) (rlo rhi : Int) (b : Box) (v : List ℕ) (i : ℕ)
    (hi : i < 8) (hbl : b.length = 8) (hb : inBox b v)
    (hsum : rlo ≤ foldSumEx cs v 8 ∧ foldSumEx cs v 8 ≤ rhi) :
    ∃ b', tightenOne cs rlo rhi b i = some b' ∧ b'.length = 8 ∧ inBox b' v := by
  have hsp := foldSumEx_split cs v i hi
  have hbi := hb i hi
  set c := cs.getD i 0; set xi : Int := (v.getD i 0 : Int)
  have hxi_nn : 0 ≤ xi := Int.natCast_nonneg _
  have hlo_le : (b.getD i (0, none)).1 ≤ v.getD i 0 := hbi.1
  have hhi_le : ∀ u, (b.getD i (0, none)).2 = some u → v.getD i 0 ≤ u := fun u hu => by
    have := hbi.2; rw [hu] at this; exact this
  have finish : ∀ (l1 : ℕ) (ui' : Option ℕ),
      l1 ≤ v.getD i 0 → (match ui' with | none => True | some uv => v.getD i 0 ≤ uv) →
      ∃ b', (if match ui' with | none => false | some uv => l1 > uv then none else some (b.set i (l1, ui'))) = some b' ∧
            b'.length = 8 ∧ inBox b' v := by
    intro l1 ui' hl1 hu1
    have hfin : (if match ui' with | none => false | some uv => decide (l1 > uv) then none else some (b.set i (l1, ui'))) = some (b.set i (l1, ui')) := by
      cases ui' with
      | none => rfl
      | some uv =>
        dsimp only at hu1 ⊢
        simp [not_lt.mpr (le_trans hl1 hu1)]
    rw [hfin]; refine ⟨b.set i (l1, ui'), rfl, by simp [hbl], fun j hj => ?_⟩
    by_cases hji : j = i
    · subst j
      rw [show (b.set i (l1, ui')).getD i (0, none) = (l1, ui') by
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl]
      exact ⟨hl1, hu1⟩
    · rw [show (b.set i (l1, ui')).getD j (0, none) = b.getD j (0, none) by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji)]]
      exact hb j hj
  unfold tightenOne
  dsimp only
  by_cases hc0 : c = 0
  · rw [show (cs.getD i 0 == 0) = true from beq_iff_eq.mpr hc0]; exact ⟨b, rfl, hbl, hb⟩
  · have hcne : (cs.getD i 0 == 0) = false := beq_false_of_ne hc0
    rw [hcne, if_neg (by decide)]
    by_cases hcpos : c > 0
    · rw [if_pos hcpos]
      have h_u1 : ∃ ui', (match sumLoEx cs b i with
          | none => some (b.getD i (0, none)).2
          | some s => if rhi < s then none else some (minOpt (b.getD i (0, none)).2 ((rhi - s) / c).toNat)) = some ui' ∧
          (match ui' with | none => True | some uv => v.getD i 0 ≤ uv) := by
        cases hsmn : sumLoEx cs b i with
        | none => exact ⟨_, rfl, hbi.2⟩
        | some s =>
          have hsle := sumLoEx_le cs b v i s hb hsmn
          have hcv : c * xi ≤ rhi - s := by linarith
          have hnn : 0 ≤ rhi - s := le_trans (mul_nonneg (by omega) hxi_nn) hcv
          have hnot : ¬ rhi < s := by omega
          have hdiv : xi ≤ (rhi - s) / c := (Int.le_ediv_iff_mul_le hcpos).mpr (by linarith)
          have hqnn : 0 ≤ (rhi - s) / c := Int.ediv_nonneg hnn (by omega)
          have hnat : v.getD i 0 ≤ ((rhi - s) / c).toNat := by omega
          dsimp only; rw [if_neg hnot]; refine ⟨_, rfl, ?_⟩
          cases hu : (b.getD i (0, none)).2 with
          | none => dsimp only [minOpt]; exact hnat
          | some u0 => dsimp only [minOpt]; exact le_min_iff.mpr ⟨hhi_le u0 hu, hnat⟩
      have h_l1 : (match sumHiEx cs b i with
          | none => (b.getD i (0, none)).1
          | some s => if rlo > s then max (b.getD i (0, none)).1 ((rlo - s + c - 1) / c).toNat else (b.getD i (0, none)).1) ≤ v.getD i 0 := by
        cases hsmx : sumHiEx cs b i with
        | none => exact hlo_le
        | some s =>
          have hles := le_sumHiEx cs b v i s hb hsmx
          by_cases hgt : rlo > s
          · simp only [hgt, ite_true, max_le_iff]; refine ⟨hlo_le, ?_⟩
            have hcv : rlo - s ≤ c * xi := by linarith
            have hdiv : (rlo - s + c - 1) / c ≤ xi := (Int.ediv_le_iff_le_mul hcpos).mpr (by linarith)
            have hqnn : 0 ≤ (rlo - s + c - 1) / c := Int.ediv_nonneg (by omega) (by omega)
            omega
          · simp only [hgt, ite_false]; exact hlo_le
      obtain ⟨ui', hui', hok_u⟩ := h_u1
      rw [hui']
      exact finish _ ui' h_l1 hok_u
    · have hcneg : c < 0 := by omega
      have hacpos : -c > 0 := by omega
      rw [if_neg hcpos]
      have h_u1 : ∃ ui', (match sumHiEx cs b i with
          | none => some (b.getD i (0, none)).2
          | some s => if s < rlo then none else some (minOpt (b.getD i (0, none)).2 ((s - rlo) / (-c)).toNat)) = some ui' ∧
          (match ui' with | none => True | some uv => v.getD i 0 ≤ uv) := by
        cases hsmx : sumHiEx cs b i with
        | none => exact ⟨_, rfl, hbi.2⟩
        | some s =>
          have hles := le_sumHiEx cs b v i s hb hsmx
          have hcv : (-c) * xi ≤ s - rlo := by linarith
          have hnn : 0 ≤ s - rlo := le_trans (mul_nonneg (by omega) hxi_nn) hcv
          have hnot : ¬ s < rlo := by omega
          have hdiv : xi ≤ (s - rlo) / (-c) := (Int.le_ediv_iff_mul_le hacpos).mpr (by linarith)
          have hqnn : 0 ≤ (s - rlo) / (-c) := Int.ediv_nonneg hnn (by omega)
          have hnat : v.getD i 0 ≤ ((s - rlo) / (-c)).toNat := by omega
          dsimp only; rw [if_neg hnot]; refine ⟨_, rfl, ?_⟩
          cases hu : (b.getD i (0, none)).2 with
          | none => dsimp only [minOpt]; exact hnat
          | some u0 => dsimp only [minOpt]; exact le_min_iff.mpr ⟨hhi_le u0 hu, hnat⟩
      have h_l1 : (match sumLoEx cs b i with
          | none => (b.getD i (0, none)).1
          | some s => if s > rhi then max (b.getD i (0, none)).1 ((s - rhi + (-c) - 1) / (-c)).toNat else (b.getD i (0, none)).1) ≤ v.getD i 0 := by
        cases hsmn : sumLoEx cs b i with
        | none => exact hlo_le
        | some s =>
          have hsle := sumLoEx_le cs b v i s hb hsmn
          by_cases hgt : s > rhi
          · simp only [hgt, ite_true, max_le_iff]; refine ⟨hlo_le, ?_⟩
            have hcv : s - rhi ≤ (-c) * xi := by linarith
            have hdiv : (s - rhi + (-c) - 1) / (-c) ≤ xi := (Int.ediv_le_iff_le_mul hacpos).mpr (by linarith)
            have hqnn : 0 ≤ (s - rhi + (-c) - 1) / (-c) := Int.ediv_nonneg (by omega) (by omega)
            omega
          · simp only [hgt, ite_false]; exact hlo_le
      obtain ⟨ui', hui', hok_u⟩ := h_u1
      rw [hui']
      exact finish _ ui' h_l1 hok_u

private def eq1 (v : List ℕ) : Int :=
  (v.getD 0 0 : Int) + 2 * v.getD 1 0 + 3 * v.getD 2 0 + 4 * v.getD 3 0 -
  2 * (v.getD 4 0 + v.getD 5 0 + v.getD 6 0 + v.getD 7 0)

private def eq2 (v : List ℕ) : Int :=
  (v.getD 4 0 : Int) + 2 * v.getD 5 0 + 3 * v.getD 6 0 + 4 * v.getD 7 0 -
  2 * (v.getD 0 0 + v.getD 1 0 + v.getD 2 0 + v.getD 3 0)

private theorem foldSumEx_rowCoeffs (p q : ℕ) (v : List ℕ) :
    foldSumEx (rowCoeffs p q) v 8 = (p : Int) * eq1 v + (q : Int) * eq2 v := by
  simp only [foldSumEx, List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
    rowCoeffs, eq1, eq2, List.getD_cons_zero, List.getD_cons_succ]; norm_num; ring

private def applySteps : List (ℕ × ℕ × ℕ) → Box → Option Box
  | [], b => some b
  | (p, q, i) :: r, b =>
    match tightenOne (rowCoeffs p q) (3 * p + q) (4 * p + 3 * q) b i with
    | none => none
    | some b' => applySteps r b'

private theorem applySteps_sound (qs : List (ℕ × ℕ × ℕ)) (b : Box) (v : List ℕ)
    (hq : ∀ x ∈ qs, x.2.2 < 8)
    (hbl : b.length = 8) (hb : inBox b v)
    (he1 : 3 ≤ eq1 v ∧ eq1 v ≤ 4) (he2 : 1 ≤ eq2 v ∧ eq2 v ≤ 3) :
    ∃ b', applySteps qs b = some b' ∧ b'.length = 8 ∧ inBox b' v := by
  induction qs generalizing b with
  | nil => exact ⟨b, rfl, hbl, hb⟩
  | cons x r ih =>
    rcases x with ⟨p, q, i⟩
    have hi : i < 8 := hq (p, q, i) (by simp)
    have hsum : (3 * p + q : Int) ≤ foldSumEx (rowCoeffs p q) v 8 ∧
                foldSumEx (rowCoeffs p q) v 8 ≤ (4 * p + 3 * q : Int) := by
      rw [foldSumEx_rowCoeffs]
      have hp : (0 : Int) ≤ p := Int.natCast_nonneg p
      have hq' : (0 : Int) ≤ q := Int.natCast_nonneg q
      constructor <;> nlinarith
    obtain ⟨b1, ht, hl1, hb1⟩ := tightenOne_sound (rowCoeffs p q) (3 * p + q) (4 * p + 3 * q) b v i hi hbl hb hsum
    rw [applySteps, ht]
    exact ih b1 (fun y hy => hq y (by simp [hy])) hl1 hb1

private inductive LTree
  | cut (ci : ℕ)
  | box (lo hi : List ℕ)
  | split (i thr : ℕ) (l r : LTree)
  | steps (qs : List (ℕ × ℕ × ℕ)) (next : LTree)

private def isBoxRange (bl bh : List ℕ) (b : Box) : Bool :=
  decide (bl.length = 8 ∧ bh.length = 8 ∧ b.length = 8) &&
  (List.range 8).all (fun i =>
    let (li, ui) := b.getD i (0, none)
    match ui with
    | none => false
    | some u => (bl.getD i 0 == li) && (bh.getD i 0 == u))

private theorem isBoxRange_sound (bl bh : List ℕ) (b : Box) (v : List ℕ)
    (h : isBoxRange bl bh b = true) (hb : inBox b v) :
    ∀ i < 8, bl.getD i 0 ≤ v.getD i 0 ∧ v.getD i 0 ≤ bh.getD i 0 := by
  simp only [isBoxRange, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  intro i hi; have hci := h.2 i hi; have hbi := hb i hi
  cases hu : (b.getD i (0, none)).2 with
  | none =>
    rw [hu] at hci; simp at hci
  | some u =>
    rw [hu] at hci hbi
    simp only [Bool.and_eq_true, beq_iff_eq] at hci
    exact ⟨by rw [hci.1]; exact hbi.1, by rw [hci.2]; exact hbi.2⟩

private def checkBoxFast (okKey : ℕ → Bool) :
    ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, sS, wS, sT, wT, key =>
    if sS + sT < 3 then true
    else if (2 * sT + 3 ≤ wS) && (wS ≤ 2 * sT + 4) &&
            (2 * sS + 1 ≤ wT) && (wT ≤ 2 * sS + 3) then
      let dx := 6 - (wS - 2 * sT)
      let ty := 6 - (wT - 2 * sS)
      okKey ((dx - 2 + 2 * (ty - 3)) * 1099511627776 + key)
    else true
  | k + 1, l :: ls, h :: hs, sS, wS, sT, wT, key =>
    let idx := 7 - k
    (List.range (h - l + 1)).all fun off =>
      let x := l + off
      let sS' := if idx < 4 then sS + x else sS
      let wS' := if idx < 4 then wS + (idx + 1) * x else wS
      let sT' := if idx < 4 then sT else sT + x
      let wT' := if idx < 4 then wT else wT + (idx - 3) * x
      checkBoxFast okKey k ls hs sS' wS' sT' wT' (key * 32 + x)
  | _, _, _, _, _, _, _, _ => true

private theorem checkBoxFast_sound (okKey : ℕ → Bool) :
    ∀ (k : ℕ) (ls hs vs : List ℕ) (sS wS sT wT key : ℕ),
      ls.length = k → hs.length = k → vs.length = k → k ≤ 8 →
      (∀ i < k, ls.getD i 0 ≤ vs.getD i 0 ∧ vs.getD i 0 ≤ hs.getD i 0) →
      checkBoxFast okKey k ls hs sS wS sT wT key = true →
      let sS' := sS + (List.range k).foldl (fun a j => if 8 - k + j < 4 then a + vs.getD j 0 else a) 0
      let wS' := wS + (List.range k).foldl (fun a j => if 8 - k + j < 4 then a + (8 - k + j + 1) * vs.getD j 0 else a) 0
      let sT' := sT + (List.range k).foldl (fun a j => if 8 - k + j < 4 then a else a + vs.getD j 0) 0
      let wT' := wT + (List.range k).foldl (fun a j => if 8 - k + j < 4 then a else a + (8 - k + j - 3) * vs.getD j 0) 0
      let key' := vs.foldl (fun a x => a * 32 + x) key
      checkBoxFast okKey 0 [] [] sS' wS' sT' wT' key' = true := by
  have fold_cond : ∀ (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) (a0 : ℕ),
      l.foldl (fun a j => if p j then a + f j else a) a0 =
      a0 + l.foldl (fun a j => if p j then a + f j else a) 0 := by
    intro l p f; induction l with
    | nil => intro a0; simp
    | cons j r ih =>
      intro a0; simp only [List.foldl_cons]
      by_cases hp : p j
      · simp only [hp, ite_true, zero_add]; rw [ih (a0 + f j), ih (f j)]; omega
      · simp only [hp, Bool.false_eq_true, ite_false]; exact ih a0
  intro k; induction k with
  | zero =>
    intro ls hs vs sS wS sT wT key _ _ hvl _ _ hc
    cases vs with
    | nil => simpa [checkBoxFast] using hc
    | cons _ _ => simp at hvl
  | succ k ih =>
    intro ls hs vs sS wS sT wT key hll hhl hvl hk8 hbd hc
    cases ls with | nil => simp at hll | cons l ls' =>
    cases hs with | nil => simp at hhl | cons h hs' =>
    cases vs with | nil => simp at hvl | cons x vs' =>
    simp only [List.length_cons] at hll hhl hvl
    have ⟨hlo, hhi⟩ := hbd 0 (by omega); simp only [List.getD_cons_zero] at hlo hhi
    simp only [checkBoxFast, List.all_eq_true, List.mem_range] at hc
    have hstep := hc (x - l) (by omega)
    rw [show l + (x - l) = x by omega] at hstep
    have hidx : 7 - k = 8 - (k + 1) := by omega
    have hres := ih ls' hs' vs'
      (if 7 - k < 4 then sS + x else sS)
      (if 7 - k < 4 then wS + (7 - k + 1) * x else wS)
      (if 7 - k < 4 then sT else sT + x)
      (if 7 - k < 4 then wT else wT + (7 - k - 3) * x)
      (key * 32 + x)
      (by omega) (by omega) (by omega) (by omega)
      (fun i hi => by simpa using hbd (i + 1) (by omega)) hstep
    have hrng : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := List.range_succ_eq_map
    have hstep1 : ∀ (c : ℕ → ℕ → ℕ) (base : ℕ),
        (List.range (k + 1)).foldl (fun a j => if 8 - (k + 1) + j < 4 then a + c (8 - (k + 1) + j) ((x :: vs').getD j 0) else a) base =
        (List.range k).foldl (fun a j => if 8 - k + j < 4 then a + c (8 - k + j) (vs'.getD j 0) else a)
          (if 7 - k < 4 then base + c (7 - k) x else base) := by
      intro c base
      rw [hrng, List.foldl_cons, List.foldl_map]
      have harg : (if 8 - (k + 1) + 0 < 4 then base + c (8 - (k + 1) + 0) ((x :: vs').getD 0 0) else base) =
                  (if 7 - k < 4 then base + c (7 - k) x else base) := by
        simp only [add_zero, List.getD_cons_zero, hidx]
      rw [harg]; congr 1; funext a j
      have hpos : 8 - (k + 1) + (j + 1) = 8 - k + j := by omega
      simp only [hpos, List.getD_cons_succ]
    have hstep2 : ∀ (c : ℕ → ℕ → ℕ) (base : ℕ),
        (List.range (k + 1)).foldl (fun a j => if 8 - (k + 1) + j < 4 then a else a + c (8 - (k + 1) + j) ((x :: vs').getD j 0)) base =
        (List.range k).foldl (fun a j => if 8 - k + j < 4 then a else a + c (8 - k + j) (vs'.getD j 0))
          (if 7 - k < 4 then base else base + c (7 - k) x) := by
      intro c base
      rw [hrng, List.foldl_cons, List.foldl_map]
      have harg : (if 8 - (k + 1) + 0 < 4 then base else base + c (8 - (k + 1) + 0) ((x :: vs').getD 0 0)) =
                  (if 7 - k < 4 then base else base + c (7 - k) x) := by
        simp only [add_zero, List.getD_cons_zero, hidx]
      rw [harg]; congr 1; funext a j
      have hpos : 8 - (k + 1) + (j + 1) = 8 - k + j := by omega
      simp only [hpos, List.getD_cons_succ]
    have h_iff1 : ∀ (c : ℕ → ℕ → ℕ) (base : ℕ),
        (List.range k).foldl (fun a j => if 8 - k + j < 4 then a + c j (vs'.getD j 0) else a) base =
        (List.range k).foldl (fun a j => if decide (8 - k + j < 4) = true then a + c j (vs'.getD j 0) else a) base := by
      intro c base; congr 1; funext a j; by_cases hp : 8 - k + j < 4 <;> simp [hp]
    have h_iff2 : ∀ (c : ℕ → ℕ → ℕ) (base : ℕ),
        (List.range k).foldl (fun a j => if 8 - k + j < 4 then a else a + c j (vs'.getD j 0)) base =
        (List.range k).foldl (fun a j => if (!(decide (8 - k + j < 4))) = true then a + c j (vs'.getD j 0) else a) base := by
      intro c base; congr 1; funext a j; by_cases hp : 8 - k + j < 4 <;> simp [hp]
    dsimp only at hres ⊢
    rw [hstep1 (fun _ v => v) 0, hstep1 (fun i v => (i + 1) * v) 0,
        hstep2 (fun _ v => v) 0, hstep2 (fun i v => (i - 3) * v) 0]
    have hs1 : sS + (List.range k).foldl (fun a j => if 8 - k + j < 4 then a + vs'.getD j 0 else a) (if 7 - k < 4 then 0 + x else 0) =
        (if 7 - k < 4 then sS + x else sS) + (List.range k).foldl (fun a j => if 8 - k + j < 4 then a + vs'.getD j 0 else a) 0 := by
      rw [h_iff1 (fun _ v => v), fold_cond (List.range k) (fun j => decide (8 - k + j < 4)) (fun j => vs'.getD j 0), ← h_iff1 (fun _ v => v)]
      split <;> omega
    have hs2 : wS + (List.range k).foldl (fun a j => if 8 - k + j < 4 then a + (8 - k + j + 1) * vs'.getD j 0 else a) (if 7 - k < 4 then 0 + (7 - k + 1) * x else 0) =
        (if 7 - k < 4 then wS + (7 - k + 1) * x else wS) + (List.range k).foldl (fun a j => if 8 - k + j < 4 then a + (8 - k + j + 1) * vs'.getD j 0 else a) 0 := by
      rw [h_iff1 (fun j v => (8 - k + j + 1) * v), fold_cond (List.range k) (fun j => decide (8 - k + j < 4)) (fun j => (8 - k + j + 1) * vs'.getD j 0), ← h_iff1 (fun j v => (8 - k + j + 1) * v)]
      split <;> omega
    have hs3 : sT + (List.range k).foldl (fun a j => if 8 - k + j < 4 then a else a + vs'.getD j 0) (if 7 - k < 4 then 0 else 0 + x) =
        (if 7 - k < 4 then sT else sT + x) + (List.range k).foldl (fun a j => if 8 - k + j < 4 then a else a + vs'.getD j 0) 0 := by
      rw [h_iff2 (fun _ v => v), fold_cond (List.range k) (fun j => !(decide (8 - k + j < 4))) (fun j => vs'.getD j 0), ← h_iff2 (fun _ v => v)]
      split <;> omega
    have hs4 : wT + (List.range k).foldl (fun a j => if 8 - k + j < 4 then a else a + (8 - k + j - 3) * vs'.getD j 0) (if 7 - k < 4 then 0 else 0 + (7 - k - 3) * x) =
        (if 7 - k < 4 then wT else wT + (7 - k - 3) * x) + (List.range k).foldl (fun a j => if 8 - k + j < 4 then a else a + (8 - k + j - 3) * vs'.getD j 0) 0 := by
      rw [h_iff2 (fun j v => (8 - k + j - 3) * v), fold_cond (List.range k) (fun j => !(decide (8 - k + j < 4))) (fun j => (8 - k + j - 3) * vs'.getD j 0), ← h_iff2 (fun j v => (8 - k + j - 3) * v)]
      split <;> omega
    rw [hs1, hs2, hs3, hs4]
    simpa only [List.foldl_cons] using hres

private def checkLTree (cutVs : List (ℕ × ℕ × List ℕ)) (okKey : ℕ → Bool) :
    LTree → Box → Bool
  | .steps qs next, b =>
    qs.all (fun x => decide (x.2.2 < 8)) &&
    match applySteps qs b with
    | none => false
    | some b' => checkLTree cutVs okKey next b'
  | .cut ci, b =>
    match cutVs[ci]? with
    | none => false
    | some cv => (List.range 8).all (fun i => decide (cv.2.2.getD i 0 ≤ (b.getD i (0, none)).1))
  | .box bl bh, b =>
    isBoxRange bl bh b && bh.all (fun x => decide (x < 32)) && checkBoxFast okKey 8 bl bh 0 0 0 0 0
  | .split i thr l r, b =>
    decide (i < 8) &&
    checkLTree cutVs okKey l (b.set i ((b.getD i (0, none)).1, minOpt (b.getD i (0, none)).2 thr)) &&
    checkLTree cutVs okKey r (b.set i (max (b.getD i (0, none)).1 (thr + 1), (b.getD i (0, none)).2))

private theorem checkLTree_sound (cutVs : List (ℕ × ℕ × List ℕ))
    (okKey : ℕ → Bool) (t : LTree) (b : Box) (v : List ℕ)
    (hvl : v.length = 8) (hbl : b.length = 8) (hb : inBox b v)
    (he1 : 3 ≤ eq1 v ∧ eq1 v ≤ 4) (he2 : 1 ≤ eq2 v ∧ eq2 v ≤ 3)
    (hcard : 3 ≤ v.getD 0 0 + v.getD 1 0 + v.getD 2 0 + v.getD 3 0 +
                 (v.getD 4 0 + v.getD 5 0 + v.getD 6 0 + v.getD 7 0))
    (hnocut : ∀ cv ∈ cutVs, ¬ ∀ i < 8, cv.2.2.getD i 0 ≤ v.getD i 0)
    (hc : checkLTree cutVs okKey t b = true) :
    (∀ x ∈ v, x < 32) ∧ okKey (packLe6 (6 - eq1 v).toNat (6 - eq2 v).toNat v) = true := by
  induction t generalizing b with
  | steps qs next ih =>
    unfold checkLTree at hc
    simp only [Bool.and_eq_true] at hc
    have hq : ∀ x ∈ qs, x.2.2 < 8 := fun x hx => of_decide_eq_true (List.all_eq_true.mp hc.1 x hx)
    obtain ⟨b', hap, hbl', hb'⟩ := applySteps_sound qs b v hq hbl hb he1 he2
    rw [hap] at hc
    exact ih b' hbl' hb' hc.2
  | cut ci =>
    unfold checkLTree at hc
    cases hcv : cutVs[ci]? with
    | none => simp [hcv] at hc
    | some cv =>
      simp only [hcv, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
      exact False.elim (hnocut cv (List.mem_of_getElem? hcv) fun i hi => le_trans (hc i hi) (hb i hi).1)
  | box bl bh =>
    unfold checkLTree at hc
    simp only [Bool.and_eq_true] at hc
    have hblen : bl.length = 8 := by
      have := hc.1.1; simp only [isBoxRange, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1
    have hbhlen : bh.length = 8 := by
      have := hc.1.1; simp only [isBoxRange, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.2.1
    have hrg := isBoxRange_sound bl bh b v hc.1.1 hb
    have hlt32 : ∀ x ∈ v, x < 32 := by
      intro x hx
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hx
      have hk8 : k.val < 8 := by omega
      have hle := (hrg k.val hk8).2
      have hbh_lt : bh.getD k.val 0 < 32 := by
        have hkm : k.val < bh.length := by omega
        have := List.all_eq_true.mp hc.1.2 bh[k.val] (List.getElem_mem hkm)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkm, Option.getD_some, decide_eq_true_eq] at this ⊢
        exact this
      have hv_eq : v.getD k.val 0 = v.get k := by simp [List.getD_eq_getElem?_getD, k.isLt]
      omega
    have hpt := checkBoxFast_sound okKey 8 bl bh v 0 0 0 0 0 hblen hbhlen hvl (by decide) hrg hc.2
    have hpack_split : ∀ (hdr : ℕ), v.length = 8 →
        v.foldl (fun a c => a * 32 + c) hdr = hdr * 1099511627776 + v.foldl (fun a c => a * 32 + c) 0 := by
      intro hdr hvlen
      cases v with | nil => simp at hvlen | cons a0 r =>
      cases r with | nil => simp at hvlen | cons a1 r =>
      cases r with | nil => simp at hvlen | cons a2 r =>
      cases r with | nil => simp at hvlen | cons a3 r =>
      cases r with | nil => simp at hvlen | cons a4 r =>
      cases r with | nil => simp at hvlen | cons a5 r =>
      cases r with | nil => simp at hvlen | cons a6 r =>
      cases r with | nil => simp at hvlen | cons a7 r =>
      cases r with | cons _ _ => simp at hvlen | nil =>
      simp only [List.foldl_cons, List.foldl_nil]; ring
    simp only [checkBoxFast, Nat.sub_self, zero_add, List.range_succ, List.range_zero,
      List.foldl_append, List.foldl_cons, List.foldl_nil] at hpt
    norm_num at hpt
    have hnc : ¬ (v.getD 0 0 + v.getD 1 0 + v.getD 2 0 + v.getD 3 0 +
                  (v.getD 4 0 + v.getD 5 0 + v.getD 6 0 + v.getD 7 0) < 3) := by omega
    have hb1 : 2 * (v.getD 4 0 + v.getD 5 0 + v.getD 6 0 + v.getD 7 0) + 3 ≤
               v.getD 0 0 + 2 * v.getD 1 0 + 3 * v.getD 2 0 + 4 * v.getD 3 0 := by
      dsimp only [eq1] at he1; omega
    have hb2 : v.getD 0 0 + 2 * v.getD 1 0 + 3 * v.getD 2 0 + 4 * v.getD 3 0 ≤
               2 * (v.getD 4 0 + v.getD 5 0 + v.getD 6 0 + v.getD 7 0) + 4 := by
      dsimp only [eq1] at he1; omega
    have hb3 : 2 * (v.getD 0 0 + v.getD 1 0 + v.getD 2 0 + v.getD 3 0) + 1 ≤
               v.getD 4 0 + 2 * v.getD 5 0 + 3 * v.getD 6 0 + 4 * v.getD 7 0 := by
      dsimp only [eq2] at he2; omega
    have hb4 : v.getD 4 0 + 2 * v.getD 5 0 + 3 * v.getD 6 0 + 4 * v.getD 7 0 ≤
               2 * (v.getD 0 0 + v.getD 1 0 + v.getD 2 0 + v.getD 3 0) + 3 := by
      dsimp only [eq2] at he2; omega
    have hnc' : ¬ (v[0]?.getD 0 + v[1]?.getD 0 + v[2]?.getD 0 + v[3]?.getD 0 +
                  (v[4]?.getD 0 + v[5]?.getD 0 + v[6]?.getD 0 + v[7]?.getD 0) < 3) := by
      simpa only [List.getD_eq_getElem?_getD] using hnc
    have hcond : (decide (2 * (v[4]?.getD 0 + v[5]?.getD 0 + v[6]?.getD 0 + v[7]?.getD 0) + 3 ≤ v[0]?.getD 0 + 2 * v[1]?.getD 0 + 3 * v[2]?.getD 0 + 4 * v[3]?.getD 0) &&
                  decide (v[0]?.getD 0 + 2 * v[1]?.getD 0 + 3 * v[2]?.getD 0 + 4 * v[3]?.getD 0 ≤ 2 * (v[4]?.getD 0 + v[5]?.getD 0 + v[6]?.getD 0 + v[7]?.getD 0) + 4) &&
                  decide (2 * (v[0]?.getD 0 + v[1]?.getD 0 + v[2]?.getD 0 + v[3]?.getD 0) + 1 ≤ v[4]?.getD 0 + 2 * v[5]?.getD 0 + 3 * v[6]?.getD 0 + 4 * v[7]?.getD 0) &&
                  decide (v[4]?.getD 0 + 2 * v[5]?.getD 0 + 3 * v[6]?.getD 0 + 4 * v[7]?.getD 0 ≤ 2 * (v[0]?.getD 0 + v[1]?.getD 0 + v[2]?.getD 0 + v[3]?.getD 0) + 3)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, ← List.getD_eq_getElem?_getD]
      exact ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩
    have hpt_ok : okKey ((6 - (v[0]?.getD 0 + 2 * v[1]?.getD 0 + 3 * v[2]?.getD 0 + 4 * v[3]?.getD 0 -
        2 * (v[4]?.getD 0 + v[5]?.getD 0 + v[6]?.getD 0 + v[7]?.getD 0)) - 2 +
        2 * (6 - (v[4]?.getD 0 + 2 * v[5]?.getD 0 + 3 * v[6]?.getD 0 + 4 * v[7]?.getD 0 -
        2 * (v[0]?.getD 0 + v[1]?.getD 0 + v[2]?.getD 0 + v[3]?.getD 0)) - 3)) * 1099511627776 +
        v.foldl (fun a x => a * 32 + x) 0) = true := by
      simp only [← List.getD_eq_getElem?_getD] at hnc' hb1 hb2 hb3 hb4 hpt ⊢
      rcases hpt with hlt3 | hbad | hokv
      · exact absurd hlt3 hnc'
      · rcases hbad with ((h1 | h2) | h3) | h4
        · omega
        · omega
        · omega
        · omega
      · exact hokv
    have hdx_eq' : 6 - (v[0]?.getD 0 + 2 * v[1]?.getD 0 + 3 * v[2]?.getD 0 + 4 * v[3]?.getD 0 -
        2 * (v[4]?.getD 0 + v[5]?.getD 0 + v[6]?.getD 0 + v[7]?.getD 0)) = (6 - eq1 v).toNat := by
      simp only [eq1, ← List.getD_eq_getElem?_getD]; omega
    have hty_eq' : 6 - (v[4]?.getD 0 + 2 * v[5]?.getD 0 + 3 * v[6]?.getD 0 + 4 * v[7]?.getD 0 -
        2 * (v[0]?.getD 0 + v[1]?.getD 0 + v[2]?.getD 0 + v[3]?.getD 0)) = (6 - eq2 v).toNat := by
      simp only [eq2, ← List.getD_eq_getElem?_getD]; omega
    refine ⟨hlt32, ?_⟩
    rw [packLe6, hpack_split _ hvl, ← hdx_eq', ← hty_eq']
    simpa only [add_assoc] using hpt_ok
  | split i thr l r ihl ihr =>
    unfold checkLTree at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hi : i < 8 := hc.1.1
    by_cases hle : v.getD i 0 ≤ thr
    · refine ihl _ (by simp [hbl]) ?_ hc.1.2
      intro j hj
      by_cases hji : j = i
      · subst j
        rw [show (b.set i ((b.getD i (0, none)).1, minOpt (b.getD i (0, none)).2 thr)).getD i (0, none) =
                 ((b.getD i (0, none)).1, minOpt (b.getD i (0, none)).2 thr) by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl]
        refine ⟨(hb i hi).1, ?_⟩
        cases hu : (b.getD i (0, none)).2 with
        | none => simpa [minOpt] using hle
        | some u0 => have := (hb i hi).2; rw [hu] at this; simpa [minOpt] using ⟨this, hle⟩
      · rw [show (b.set i ((b.getD i (0, none)).1, minOpt (b.getD i (0, none)).2 thr)).getD j (0, none) =
                 b.getD j (0, none) by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji)]; rfl]
        exact hb j hj
    · refine ihr _ (by simp [hbl]) ?_ hc.2
      intro j hj
      by_cases hji : j = i
      · subst j
        rw [show (b.set i (max (b.getD i (0, none)).1 (thr + 1), (b.getD i (0, none)).2)).getD i (0, none) =
                 (max (b.getD i (0, none)).1 (thr + 1), (b.getD i (0, none)).2) by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl]
        exact ⟨max_le (hb i hi).1 (by omega), (hb i hi).2⟩
      · rw [show (b.set i (max (b.getD i (0, none)).1 (thr + 1), (b.getD i (0, none)).2)).getD j (0, none) =
                 b.getD j (0, none) by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji)]; rfl]
        exact hb j hj

private def wSum : ℕ → List ℕ → ℕ
  | _, [] => 0
  | val, c :: r => val * c + wSum (val + 1) r

private def enumPartsGo : ℕ → ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, remK, remS, _ => if remK * 6 == remS then [[remK]] else []
  | d + 1, val, remK, remS, lo =>
    (List.range (remK + 1)).flatMap fun c =>
      if (val < lo && 0 < c) || remS < c * val then []
      else (enumPartsGo d (val + 1) (remK - c) (remS - c * val) lo).map (c :: ·)

private def enumParts (val remK remS lo : ℕ) : List (List ℕ) :=
  enumPartsGo (6 - val) val remK remS lo

private theorem mem_enumParts : ∀ (val : ℕ) (v : List ℕ) (lo : ℕ),
    val ≤ 6 → v.length = 7 - val → (∀ j, val + j < lo → v.getD j 0 = 0) →
    v ∈ enumParts val v.sum (wSum val v) lo := by
  suffices h : ∀ (d val : ℕ) (v : List ℕ) (lo : ℕ),
      6 - val = d → val ≤ 6 → v.length = 7 - val →
      (∀ j, val + j < lo → v.getD j 0 = 0) →
      v ∈ enumPartsGo d val v.sum (wSum val v) lo by
    intro val v lo hle hl hlo; exact h (6 - val) val v lo rfl hle hl hlo
  intro d; induction d with
  | zero =>
    intro val v lo hd hle hl _
    have hv6 : val = 6 := by omega
    rw [hv6] at hl ⊢
    cases v with
    | nil => simp at hl
    | cons c r =>
      cases r with
      | nil => simp [enumPartsGo, wSum, mul_comm]
      | cons _ _ => simp at hl
  | succ d ih =>
    intro val v lo hd hle hl hlo
    cases v with
    | nil => simp only [List.length_nil] at hl; omega
    | cons c r =>
      simp only [enumPartsGo, List.mem_flatMap]
      refine ⟨c, List.mem_range.mpr (by simp only [List.sum_cons]; omega), ?_⟩
      have hbad1 : (val < lo && decide (0 < c)) = false := by
        by_cases hvl : val < lo
        · have hc0 : c = 0 := by simpa using hlo 0 (by omega)
          simp [hc0]
        · simp [hvl]
      have hbad2 : decide (wSum val (c :: r) < c * val) = false := by
        simp only [wSum]
        rw [Nat.mul_comm c val]
        exact decide_eq_false (Nat.not_lt.mpr (Nat.le_add_right _ _))
      simp only [hbad1, hbad2, Bool.or_self, Bool.false_eq_true, ite_false, List.mem_map]
      refine ⟨r, ?_, rfl⟩
      rw [show (c :: r).sum - c = r.sum by simp, show wSum val (c :: r) - c * val = wSum (val + 1) r by simp [wSum, mul_comm]]
      exact ih (val + 1) r lo (by omega) (by omega) (by simp at hl; omega)
        (fun j hj => by simpa [show val + (j + 1) = val + 1 + j by omega] using hlo (j + 1) (by omega))

private def checkGe4All (okGe4 : ℕ → Bool) : Bool :=
  ([2, 3] : List ℕ).all fun dx =>
  ([3, 4, 5] : List ℕ).all fun ty =>
  [false, true].all fun side =>
  (List.range 10).all fun sc =>
  (List.range 10).all fun tc =>
    if sc + tc < 3 then true
    else
      let eS : Int := 2 * (tc : Int) + (6 - (dx : Int)) - 2 * (sc : Int)
      let eT : Int := 2 * (sc : Int) + (6 - (ty : Int)) - 2 * (tc : Int)
      if eS < 0 || eT < 0 then true
      else
        let exS := eS.toNat; let exT := eT.toNat
        if (!side && sc > exS) || (side && tc > exT) then true
        else
          (enumParts 0 sc exS (if side then 0 else 1)).all fun s =>
          (enumParts 0 tc exT (if side then 1 else 0)).all fun t =>
            okGe4 (packGe4 dx ty (s ++ t))

private theorem checkGe4All_sound (okGe4 : ℕ → Bool) (hc : checkGe4All okGe4 = true)
    (dx ty : ℕ) (hdx : 2 ≤ dx ∧ dx ≤ 3) (hty : 3 ≤ ty ∧ ty ≤ 5)
    (s t : List ℕ) (hs : s.length = 7) (ht : t.length = 7)
    (hcard : 3 ≤ s.sum + t.sum)
    (heS : (wSum 0 s : Int) = 2 * t.sum + (6 - dx) - 2 * s.sum)
    (heT : (wSum 0 t : Int) = 2 * s.sum + (6 - ty) - 2 * t.sum)
    (hno44 : s.getD 0 0 = 0 ∨ t.getD 0 0 = 0) :
    (∀ x ∈ s ++ t, x < 16) ∧ okGe4 (packGe4 dx ty (s ++ t)) = true := by
  have wSum_ge_sum : ∀ (l : List ℕ), l.getD 0 0 = 0 → l.sum ≤ wSum 0 l := by
    intro l h0; cases l with | nil => simp [wSum] | cons c r =>
    simp only [List.getD_cons_zero] at h0; subst h0
    simp only [List.sum_cons, zero_add, wSum, zero_mul]
    have : ∀ (k : ℕ) (t' : List ℕ), 1 ≤ k → t'.sum ≤ wSum k t' := by
      intro k t'; induction t' generalizing k with
      | nil => intro _; simp [wSum]
      | cons a r' ih => intro hk; simp only [List.sum_cons, wSum]; have := ih (k + 1) (by omega); nlinarith
    exact this 1 r (by omega)
  have elem_le_sum : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum := by
    intro l; induction l with
    | nil => intro x hx; cases hx
    | cons a r ih => intro x hx; simp only [List.mem_cons, List.sum_cons] at hx ⊢; rcases hx with rfl | hx'; omega; have := ih x hx'; omega
  have hdx_mem : dx ∈ [2, 3] := by simp; omega
  have hty_mem : ty ∈ [3, 4, 5] := by simp; omega
  unfold checkGe4All at hc; simp only [List.all_eq_true, List.mem_range] at hc
  rcases hno44 with hs0 | ht0
  · have hsc_le_ex := wSum_ge_sum s hs0
    have hsc10 : s.sum < 10 := by omega
    have htc10 : t.sum < 10 := by omega
    have h := hc dx hdx_mem ty hty_mem false (by simp) s.sum hsc10 t.sum htc10
    have hnc : ¬ (s.sum + t.sum < 3) := by omega
    have hnn1 : ¬ (2 * (t.sum : Int) + (6 - dx) - 2 * s.sum < 0) := by omega
    have hnn2 : ¬ (2 * (s.sum : Int) + (6 - ty) - 2 * t.sum < 0) := by omega
    have ht1 : (2 * (t.sum : Int) + (6 - dx) - 2 * s.sum).toNat = wSum 0 s := by omega
    have ht2 : (2 * (s.sum : Int) + (6 - ty) - 2 * t.sum).toNat = wSum 0 t := by omega
    have hns : ¬ (s.sum > wSum 0 s) := by omega
    simp only [hnc, ite_false, hnn1, hnn2, Bool.or_self, Bool.false_eq_true, ht1, ht2,
      Bool.not_false, Bool.true_and, Bool.false_and, hns, decide_false] at h
    refine ⟨fun x hx => by rcases List.mem_append.mp hx with h1 | h2; have := elem_le_sum s x h1; omega; have := elem_le_sum t x h2; omega, ?_⟩
    have hs_mem : s ∈ enumParts 0 s.sum (wSum 0 s) 1 :=
      mem_enumParts 0 s 1 (by decide) hs (fun j hj => by
        have hj0 : j = 0 := Nat.lt_one_iff.mp (by simpa using hj)
        rw [hj0]
        exact hs0)
    have ht_mem : t ∈ enumParts 0 t.sum (wSum 0 t) 0 :=
      mem_enumParts 0 t 0 (by decide) ht (fun _ hj => absurd hj (Nat.not_lt_zero _))
    exact List.all_eq_true.mp (List.all_eq_true.mp h s hs_mem) t ht_mem
  · have htc_le_ex := wSum_ge_sum t ht0
    have htc10 : t.sum < 10 := by omega
    have hsc10 : s.sum < 10 := by omega
    have h := hc dx hdx_mem ty hty_mem true (by simp) s.sum hsc10 t.sum htc10
    have hnc : ¬ (s.sum + t.sum < 3) := by omega
    have hnn1 : ¬ (2 * (t.sum : Int) + (6 - dx) - 2 * s.sum < 0) := by omega
    have hnn2 : ¬ (2 * (s.sum : Int) + (6 - ty) - 2 * t.sum < 0) := by omega
    have ht1 : (2 * (t.sum : Int) + (6 - dx) - 2 * s.sum).toNat = wSum 0 s := by omega
    have ht2 : (2 * (s.sum : Int) + (6 - ty) - 2 * t.sum).toNat = wSum 0 t := by omega
    have hnt : ¬ (t.sum > wSum 0 t) := by omega
    simp only [hnc, ite_false, hnn1, hnn2, Bool.or_self, Bool.false_eq_true, ht1, ht2,
      Bool.not_true, Bool.false_and, Bool.true_and, hnt, decide_false, ite_true] at h
    refine ⟨fun x hx => by rcases List.mem_append.mp hx with h1 | h2; have := elem_le_sum s x h1; omega; have := elem_le_sum t x h2; omega, ?_⟩
    have hs_mem : s ∈ enumParts 0 s.sum (wSum 0 s) 0 :=
      mem_enumParts 0 s 0 (by decide) hs (fun _ hj => absurd hj (Nat.not_lt_zero _))
    have ht_mem : t ∈ enumParts 0 t.sum (wSum 0 t) 1 :=
      mem_enumParts 0 t 1 (by decide) ht (fun j hj => by
        have hj0 : j = 0 := Nat.lt_one_iff.mp (by simpa using hj)
        rw [hj0]
        exact ht0)
    exact List.all_eq_true.mp (List.all_eq_true.mp h s hs_mem) t ht_mem

private theorem exists_sub_of_counts4 {n : ℕ} (d : Fin n → ℕ) (S : Finset (Fin n))
    (c3 c4 c5 c6 : ℕ)
    (h3 : c3 ≤ cntD d S 3) (h4 : c4 ≤ cntD d S 4) (h5 : c5 ≤ cntD d S 5) (h6 : c6 ≤ cntD d S 6) :
    ∃ A ⊆ S, A.card = c3 + c4 + c5 + c6 ∧
      (∑ i ∈ A, d i) = 3 * c3 + 4 * c4 + 5 * c5 + 6 * c6 ∧
      (∑ i ∈ A, 31 ^ (d i - 3)) = c3 + 31 * c4 + 961 * c5 + 29791 * c6 := by
  obtain ⟨A3, hA3s, hA3c⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨A4, hA4s, hA4c⟩ := Finset.exists_subset_card_eq h4
  obtain ⟨A5, hA5s, hA5c⟩ := Finset.exists_subset_card_eq h5
  obtain ⟨A6, hA6s, hA6c⟩ := Finset.exists_subset_card_eq h6
  have hmem : ∀ {k : ℕ} {Ak : Finset (Fin n)}, Ak ⊆ S.filter (fun i => d i = k) → ∀ i ∈ Ak, i ∈ S ∧ d i = k :=
    fun hsub i hi => Finset.mem_filter.mp (hsub hi)
  have hd34 : Disjoint A3 A4 := Finset.disjoint_left.mpr fun i h1 h2 => by
    have := (hmem hA3s i h1).2; have := (hmem hA4s i h2).2; omega
  have hd34_5 : Disjoint (A3 ∪ A4) A5 := Finset.disjoint_left.mpr fun i h1 h2 => by
    have := (hmem hA5s i h2).2
    rcases Finset.mem_union.mp h1 with h1' | h1'
    · have := (hmem hA3s i h1').2; omega
    · have := (hmem hA4s i h1').2; omega
  have hd345_6 : Disjoint (A3 ∪ A4 ∪ A5) A6 := Finset.disjoint_left.mpr fun i h1 h2 => by
    have := (hmem hA6s i h2).2
    rcases Finset.mem_union.mp h1 with h1' | h1'
    · rcases Finset.mem_union.mp h1' with h1'' | h1''
      · have := (hmem hA3s i h1'').2; omega
      · have := (hmem hA4s i h1'').2; omega
    · have := (hmem hA5s i h1').2; omega
  have hsum_k : ∀ {k : ℕ} {Ak : Finset (Fin n)} (hk : Ak ⊆ S.filter (fun i => d i = k)) (f : ℕ → ℕ),
      ∑ i ∈ Ak, f (d i) = Ak.card * f k := by
    intro k Ak hk f
    rw [Finset.sum_congr rfl fun i hi => by rw [(hmem hk i hi).2], Finset.sum_const, smul_eq_mul]
  refine ⟨A3 ∪ A4 ∪ A5 ∪ A6, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi' | hi'
    · rcases Finset.mem_union.mp hi' with hi'' | hi''
      · rcases Finset.mem_union.mp hi'' with h | h
        · exact (hmem hA3s i h).1
        · exact (hmem hA4s i h).1
      · exact (hmem hA5s i hi'').1
    · exact (hmem hA6s i hi').1
  · rw [Finset.card_union_of_disjoint hd345_6, Finset.card_union_of_disjoint hd34_5, Finset.card_union_of_disjoint hd34,
        hA3c, hA4c, hA5c, hA6c]
  · rw [Finset.sum_union hd345_6, Finset.sum_union hd34_5, Finset.sum_union hd34]
    have e3 : ∑ i ∈ A3, d i = A3.card * 3 := hsum_k hA3s (fun k => k)
    have e4 : ∑ i ∈ A4, d i = A4.card * 4 := hsum_k hA4s (fun k => k)
    have e5 : ∑ i ∈ A5, d i = A5.card * 5 := hsum_k hA5s (fun k => k)
    have e6 : ∑ i ∈ A6, d i = A6.card * 6 := hsum_k hA6s (fun k => k)
    rw [e3, e4, e5, e6, hA3c, hA4c, hA5c, hA6c]; ring
  · rw [Finset.sum_union hd345_6, Finset.sum_union hd34_5, Finset.sum_union hd34,
        hsum_k hA3s (fun k => 31 ^ (k - 3)), hsum_k hA4s (fun k => 31 ^ (k - 3)),
        hsum_k hA5s (fun k => 31 ^ (k - 3)), hsum_k hA6s (fun k => 31 ^ (k - 3)),
        hA3c, hA4c, hA5c, hA6c]; norm_num; ring

private def checkCutVec (cv : ℕ × ℕ × List ℕ) : Bool :=
  let (p, q, c) := cv
  let cA := c.getD 0 0 + c.getD 1 0 + c.getD 2 0 + c.getD 3 0
  let cB := c.getD 4 0 + c.getD 5 0 + c.getD 6 0 + c.getD 7 0
  let sA := 3 * c.getD 0 0 + 4 * c.getD 1 0 + 5 * c.getD 2 0 + 6 * c.getD 3 0
  let sB := 3 * c.getD 4 0 + 4 * c.getD 5 0 + 5 * c.getD 6 0 + 6 * c.getD 7 0
  let pA := c.getD 0 0 + 31 * c.getD 1 0 + 961 * c.getD 2 0 + 29791 * c.getD 3 0
  let pB := c.getD 4 0 + 31 * c.getD 5 0 + 961 * c.getD 6 0 + 29791 * c.getD 7 0
  (sA == 2 * (cA + cB)) && (sB == 2 * (cA + cB)) &&
  (min pA pB == p) && (max pA pB == q) &&
  decide ((p, q) ∈ [(2,29791),(31,31),(33,1922),(124,1924),(186,59586),(962,962),(1086,59586),(1926,2015),(1928,3906),(1930,5797),(1932,7688),(1986,59586),(2046,30757),(2077,59588),(2977,59588),(3937,30759),(3968,59590),(4868,59590),(5768,59590),(5828,30761),(7719,30763),(7750,59594),(11532,59598)])

private def cutVecs : List (ℕ × ℕ × List ℕ) := [
  (2,29791,[2,0,0,0,0,0,0,1]),
  (2,29791,[0,0,0,1,2,0,0,0]),
  (31,31,[0,1,0,0,0,1,0,0]),
  (33,1922,[2,1,0,0,0,0,2,0]),
  (33,1922,[0,0,2,0,2,1,0,0]),
  (124,1924,[0,4,0,0,2,0,2,0]),
  (124,1924,[2,0,2,0,0,4,0,0]),
  (186,59586,[0,6,0,0,4,0,0,2]),
  (186,59586,[4,0,0,2,0,6,0,0]),
  (962,962,[1,0,1,0,1,0,1,0]),
  (1086,59586,[1,4,1,0,4,0,0,2]),
  (1086,59586,[4,0,0,2,1,4,1,0]),
  (1926,2015,[4,0,2,0,0,3,2,0]),
  (1926,2015,[0,3,2,0,4,0,2,0]),
  (1928,3906,[6,0,2,0,0,2,4,0]),
  (1928,3906,[0,2,4,0,6,0,2,0]),
  (1930,5797,[8,0,2,0,0,1,6,0]),
  (1930,5797,[0,1,6,0,8,0,2,0]),
  (1932,7688,[10,0,2,0,0,0,8,0]),
  (1932,7688,[0,0,8,0,10,0,2,0]),
  (1986,59586,[2,2,2,0,4,0,0,2]),
  (1986,59586,[4,0,0,2,2,2,2,0]),
  (2046,30757,[0,4,2,0,5,0,1,1]),
  (2046,30757,[5,0,1,1,0,4,2,0]),
  (2077,59588,[0,5,2,0,6,0,0,2]),
  (2077,59588,[6,0,0,2,0,5,2,0]),
  (2977,59588,[1,3,3,0,6,0,0,2]),
  (2977,59588,[6,0,0,2,1,3,3,0]),
  (3937,30759,[0,3,4,0,7,0,1,1]),
  (3937,30759,[7,0,1,1,0,3,4,0]),
  (3968,59590,[0,4,4,0,8,0,0,2]),
  (3968,59590,[8,0,0,2,0,4,4,0]),
  (4868,59590,[1,2,5,0,8,0,0,2]),
  (4868,59590,[8,0,0,2,1,2,5,0]),
  (5768,59590,[2,0,6,0,8,0,0,2]),
  (5768,59590,[8,0,0,2,2,0,6,0]),
  (5828,30761,[0,2,6,0,9,0,1,1]),
  (5828,30761,[9,0,1,1,0,2,6,0]),
  (7719,30763,[0,1,8,0,11,0,1,1]),
  (7719,30763,[11,0,1,1,0,1,8,0]),
  (7750,59594,[0,2,8,0,12,0,0,2]),
  (7750,59594,[12,0,0,2,0,2,8,0]),
  (11532,59598,[0,0,12,0,16,0,0,2]),
  (11532,59598,[16,0,0,2,0,0,12,0])
]

private theorem cutVecs_ok : cutVecs.all checkCutVec = true := by rfl

private def pqList : List (ℕ × ℕ) := [(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(2,1),(2,3),(2,5),(3,1),(3,2),(3,7),(4,1)]

private def wits_0 : List Wit := [
  ⟨[2,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6],[3,4,5,5,5,5,5,5,5,5,5,5,5],13,2,[(16,5,7,12),(9,16,10,7),(3,16,9,12),(14,10,4,10),(11,13,2,4),(13,10,4,8),(11,2,2,6),(16,4,9,11),(15,16,1,11),(9,10,8,10),(14,15,4,5),(5,6,9,12),(13,7,3,8),(14,15,5,3),(12,8,5,1),(12,14,6,5),(8,14,10,5),(3,0,0,12),(15,7,11,3),(2,13,2,3),(8,16,10,1),(7,1,8,11),(4,5,9,7),(9,1,7,8),(3,6,0,9),(1,4,7,11),(11,15,4,6),(15,12,1,6),(14,2,6,3),(0,6,0,12)]⟩,
  ⟨[2,3,3,3,3,3,3,3,3,3,3,3,5,6,6,6],[3,5,5,5,5,5,5,5,5,5,5,5],13,1,[(9,15,7,2),(7,12,2,11),(14,15,6,2),(12,5,9,3),(4,11,8,6),(5,13,9,8),(6,13,1,10),(8,12,11,5),(0,10,5,0),(14,5,3,8),(1,6,1,7),(15,15,4,6),(2,10,11,5),(12,2,5,3),(8,10,11,0),(7,2,3,11),(12,9,9,2),(8,0,5,0),(4,14,4,8),(1,13,1,9),(6,3,10,7),(3,15,7,4),(14,7,2,3),(11,14,10,6),(4,15,6,4),(11,13,8,10),(3,14,10,4),(9,1,7,9)]⟩,
  ⟨[2,3,3,3,3,3,3,3,3,3,3,6,6,6,6],[3,3,5,5,5,5,5,5,5,5,5,5],11,2,[(6,1,1,11),(6,4,11,5),(8,11,2,5),(1,8,1,2),(14,4,5,3),(7,14,6,7),(7,5,4,7),(3,10,4,10),(9,2,10,9),(12,7,6,4),(14,14,6,3),(9,5,7,9),(13,12,0,3),(0,12,8,0),(10,2,8,10),(11,12,6,11),(12,4,3,11),(8,6,1,5),(13,2,9,8),(13,0,0,8),(1,11,11,2),(12,10,8,4),(3,13,9,10),(14,11,6,5),(5,3,9,4),(14,13,7,3),(9,13,10,7)]⟩,
  ⟨[2,3,3,3,3,3,3,3,3,3,3,6,6,6,6],[3,4,4,5,5,5,5,5,5,5,5,5],11,3,[(2,12,5,7),(6,12,10,6),(13,0,7,0),(13,14,6,3),(11,14,11,3),(8,10,11,9),(5,1,8,9),(14,13,1,6),(3,1,9,4),(9,3,2,4),(13,2,5,0),(12,11,7,10),(8,12,11,2),(7,14,8,1),(12,9,5,2),(5,10,10,9),(9,4,4,5),(3,8,9,2),(13,4,1,5),(0,2,0,7),(7,4,4,1),(14,6,6,8),(14,12,11,6),(11,13,7,3),(5,6,8,10),(7,1,4,8),(11,10,11,10)]⟩,
  ⟨[2,3,3,3,3,3,3,3,3,3,5,6,6,6],[3,4,5,5,5,5,5,5,5,5,5],11,1,[(13,11,7,8),(10,5,4,8),(13,12,10,9),(12,0,0,9),(4,11,7,4),(10,13,6,3),(1,8,2,10),(3,6,5,6),(11,5,1,4),(2,3,3,6),(1,13,10,7),(13,2,6,8),(12,9,5,0),(1,12,2,7),(10,8,2,4),(6,12,2,5),(5,11,8,1),(6,10,2,6),(2,10,8,3),(4,12,10,7),(7,9,5,9),(9,0,0,9),(7,13,9,3),(3,7,5,3),(8,4,10,4)]⟩,
  ⟨[2,3,3,3,3,3,3,3,3,5,5,6,6],[3,5,5,5,5,5,5,5,5,5],11,1,[(10,11,6,7),(8,11,1,6),(8,3,6,5),(12,10,2,4),(2,1,0,4),(10,9,6,7),(9,12,3,9),(10,9,4,7),(6,4,8,2),(3,9,6,9),(7,8,1,5),(1,9,3,4),(1,0,0,3),(4,11,7,8),(0,2,3,0),(6,5,9,2),(5,12,2,5),(3,5,5,9),(12,7,8,5),(11,7,8,1),(12,2,3,4),(10,4,7,2),(6,12,9,8)]⟩,
  ⟨[2,3,3,3,3,3,3,3,3,6,6,6,6],[3,3,4,5,5,5,5,5,5,5,5],9,2,[(3,6,4,3),(5,9,2,3),(4,12,4,7),(8,12,5,6),(12,7,5,4),(8,11,5,7),(11,0,0,9),(12,11,10,7),(11,10,5,9),(12,3,3,6),(10,2,10,9),(10,9,10,8),(4,6,8,4),(1,0,0,9),(1,2,9,1),(3,7,4,6),(6,5,8,3),(4,10,8,7),(1,11,1,0),(7,10,6,5),(9,12,3,10),(9,5,8,2),(8,10,7,6),(2,11,10,1)]⟩,
  ⟨[2,3,3,3,3,3,3,3,3,6,6,6,6],[3,4,4,4,5,5,5,5,5,5,5],9,1,[(5,10,10,6),(10,0,0,4),(12,11,4,9),(10,4,4,10),(9,7,1,10),(2,9,7,5),(11,10,9,6),(11,3,6,8),(1,3,8,2),(1,6,3,2),(12,1,3,8),(9,7,1,7),(4,12,4,7),(10,11,0,8),(2,6,5,3),(5,9,5,10),(2,12,7,3),(7,4,10,7),(12,11,9,9),(0,11,0,4),(12,10,9,8),(8,3,2,6),(8,5,6,5),(6,8,2,5)]⟩,
  ⟨[2,3,3,3,3,3,3,3,5,5,5,5,5],[3,5,5,5,5,5,5,5,5,5],8,1,[(9,0,4,0),(11,9,7,8),(11,7,8,2),(10,11,5,8),(2,4,7,3),(7,12,2,5),(0,12,4,0),(9,10,9,8),(7,11,8,5),(8,4,3,6),(1,8,6,1),(9,2,7,4),(9,12,0,9),(5,3,2,6),(4,3,6,7),(6,12,4,5),(8,10,3,1),(6,2,3,4),(1,5,6,9),(3,11,7,2),(10,1,9,1),(6,10,5,3),(12,5,2,9)]⟩,
  ⟨[2,3,3,3,3,3,3,3,5,6,6,6],[3,4,4,5,5,5,5,5,5,5],9,3,[(4,1,1,7),(7,6,4,7),(11,9,6,4),(11,8,2,5),(9,10,3,5),(7,3,4,8),(8,5,9,2),(6,11,2,4),(9,3,3,4),(10,2,5,9),(5,6,7,2),(4,11,8,1),(1,2,9,1),(11,2,1,5),(10,8,9,0),(1,5,9,7),(10,3,8,3),(8,0,0,6),(10,11,8,6),(10,0,6,0),(4,7,8,7),(8,9,5,6)]⟩,
  ⟨[2,3,3,3,3,3,3,5,5,6,6],[3,4,5,5,5,5,5,5,5],9,1,[(3,7,0,6),(10,7,4,4),(10,1,4,3),(10,5,8,3),(4,9,1,8),(7,10,2,4),(6,9,7,5),(7,0,2,0),(8,4,8,7),(5,8,8,5),(1,2,3,6),(5,6,5,3),(8,2,7,6),(3,8,2,6),(10,8,2,5),(9,4,1,7),(0,3,0,2),(7,1,6,4),(10,9,5,8),(2,6,7,3)]⟩,
  ⟨[2,3,3,3,3,3,3,6,6,6],[3,5,5,5,5,5,5,5],7,1,[(8,2,7,3),(4,8,6,3),(4,5,5,6),(7,4,5,3),(8,8,3,6),(9,2,1,7),(9,6,7,4),(0,9,5,0),(8,3,7,4),(3,6,7,2),(9,5,5,2),(1,5,6,2),(7,9,1,0),(7,0,5,0),(9,3,2,4),(1,6,2,4),(1,8,6,4),(2,7,1,3)]⟩,
  ⟨[2,3,3,3,3,3,3,6,6,6,6],[3,3,4,4,5,5,5,5,5,5],7,1,[(3,6,9,3),(10,4,9,8),(10,8,8,7),(6,10,2,3),(9,3,3,5),(5,2,4,7),(1,10,9,0),(5,8,4,8),(10,0,0,2),(9,9,6,5),(1,0,2,0),(3,4,5,9),(8,5,8,7),(9,10,3,7),(1,6,9,2),(8,4,5,8),(7,7,1,4),(2,7,6,4),(9,8,6,5),(2,9,6,7),(8,7,4,6)]⟩,
  ⟨[2,3,3,3,3,3,3,6,6,6,6],[3,4,4,4,4,5,5,5,5,5],7,5,[(6,9,1,6),(9,10,3,2),(9,2,7,3),(9,8,8,6),(1,8,4,5),(7,1,5,9),(4,1,9,4),(6,8,6,4),(3,5,2,9),(10,8,6,7),(8,7,7,5),(0,10,0,3),(4,5,9,1),(10,3,8,2),(6,4,1,4),(5,9,1,2),(0,2,0,3),(3,7,9,8),(10,8,6,8),(7,9,7,8),(10,2,7,0)]⟩,
  ⟨[2,3,3,3,3,3,5,5,5,5,5],[3,4,5,5,5,5,5,5,5],6,2,[(3,8,8,8),(3,8,8,4),(4,1,4,7),(9,4,4,6),(10,7,5,6),(7,10,3,5),(2,5,3,1),(9,5,3,6),(0,2,0,1),(8,6,2,7),(10,4,6,7),(8,9,4,2),(9,6,5,2),(1,8,8,7),(7,5,6,1),(3,1,8,4),(10,6,7,5),(10,9,3,5),(7,0,0,1),(2,7,3,0)]⟩,
  ⟨[2,3,3,3,3,3,5,5,5,6],[3,5,5,5,5,5,5,5],6,1,[(1,8,3,0),(0,1,0,6),(4,5,4,3),(7,2,4,5),(2,6,5,2),(9,9,7,2),(2,7,2,4),(8,9,6,1),(9,6,2,1),(8,6,5,1),(7,5,5,4),(3,4,7,3),(4,7,7,4),(9,3,6,7),(0,8,6,0),(1,3,6,3),(9,7,2,7),(8,5,3,5)]⟩,
  ⟨[2,3,3,3,3,3,5,6,6,6],[3,4,4,4,5,5,5,5,5],6,4,[(2,9,5,8),(6,9,1,8),(6,4,8,4),(4,7,8,3),(8,7,7,5),(1,5,7,6),(1,5,6,6),(8,1,7,6),(8,0,2,0),(7,8,0,7),(3,9,3,1),(2,8,2,5),(7,3,5,3),(9,4,4,3),(9,6,1,4),(5,8,6,7),(9,3,1,5),(2,7,2,8),(0,7,2,0)]⟩,
  ⟨[2,3,3,3,3,5,5,6,6],[3,4,4,5,5,5,5,5],7,3,[(1,6,1,5),(6,6,1,5),(6,2,6,1),(1,7,3,5),(7,4,2,6),(5,8,2,7),(0,3,7,0),(8,5,7,4),(8,0,0,7),(8,3,4,0),(8,4,4,2),(5,6,5,6),(5,4,6,4),(2,1,3,1),(7,2,6,3),(7,5,2,5),(3,8,4,7)]⟩,
  ⟨[2,3,3,3,3,6,6,6],[3,4,5,5,5,5,5],5,2,[(5,4,6,1),(6,5,2,4),(2,5,1,4),(3,7,5,4),(7,1,0,5),(6,7,4,3),(2,6,3,1),(3,2,4,3),(0,7,6,0),(5,7,2,6),(4,1,5,6),(7,6,2,3),(1,0,6,0),(6,3,3,5),(4,6,5,1)]⟩,
  ⟨[2,3,3,3,3,6,6,6,6],[3,3,4,4,4,5,5,5,5],5,5,[(6,1,8,4),(6,6,1,1),(1,3,8,7),(8,8,7,6),(7,4,3,6),(8,3,6,7),(6,6,1,4),(8,7,5,2),(8,5,5,7),(5,7,8,5),(7,3,8,6),(2,0,0,3),(2,4,3,2),(5,1,7,4),(6,5,8,4),(8,4,6,2),(2,7,2,0),(7,0,0,3)]⟩,
  ⟨[2,3,3,3,3,6,6,6,6],[3,4,4,4,4,4,5,5,5],5,6,[(8,7,2,5),(4,3,3,2),(1,7,6,4),(3,7,2,1),(8,0,8,0),(6,3,3,1),(7,4,4,3),(8,6,7,5),(6,5,7,1),(8,4,4,2),(2,5,7,8),(0,2,0,8),(7,6,3,5),(5,1,8,6),(5,7,6,1),(8,1,8,4),(6,6,7,5),(8,2,7,0)]⟩,
  ⟨[2,3,3,3,5,5,5,5,5],[3,4,4,5,5,5,5,5],4,3,[(3,8,2,6),(2,8,5,0),(5,5,2,5),(0,2,7,0),(1,4,3,6),(8,4,6,7),(5,8,5,2),(0,8,7,0),(2,6,7,5),(7,6,1,4),(1,7,1,6),(5,6,5,4),(3,7,6,4),(1,6,1,3),(6,4,7,3),(3,5,2,4),(7,7,1,4)]⟩,
  ⟨[2,3,3,3,5,5,5,6],[3,4,5,5,5,5,5],7,2,[(6,4,6,0),(6,7,2,3),(5,5,1,6),(5,7,5,1),(4,5,1,6),(7,4,3,1),(3,1,5,4),(5,2,6,5),(6,0,4,0),(3,6,4,2),(6,2,6,3),(1,4,4,3),(4,0,0,4),(3,7,2,5),(1,2,3,5)]⟩,
  ⟨[2,3,3,3,5,6,6],[3,5,5,5,5,5],5,1,[(6,4,2,4),(1,3,3,4),(2,4,5,3),(3,5,3,2),(5,6,5,2),(1,4,0,3),(3,6,4,2),(0,1,4,0),(6,5,1,5),(2,6,5,1),(4,6,5,2),(0,4,0,4),(5,2,3,1)]⟩,
  ⟨[2,3,3,3,5,6,6,6],[3,4,4,4,4,5,5,5],5,1,[(7,4,3,2),(7,2,5,3),(7,3,5,6),(1,0,0,6),(2,5,5,7),(6,6,7,7),(6,5,4,1),(7,4,4,6),(2,6,7,3),(3,7,2,5),(1,4,0,2),(3,1,2,6),(5,6,7,1),(6,4,4,3),(7,5,4,5),(0,4,6,0)]⟩
]
private theorem ok_0 : wits_0.all checkWit = true := by decide +kernel

private def wits_1 : List Wit := [
  ⟨[2,3,3,3,5,6,6,6,6],[3,4,4,4,4,4,4,4,4,5],5,9,[(1,5,6,7),(7,4,8,6),(2,8,2,8),(6,8,4,2),(3,8,1,4),(6,4,0,3),(3,7,9,4),(2,4,8,3),(1,6,5,7),(7,8,8,1),(6,8,2,3),(5,3,9,1),(6,0,0,5),(4,1,5,6),(6,7,4,7),(4,0,0,5),(8,2,2,3),(7,5,9,6),(7,5,7,1)]⟩,
  ⟨[2,3,3,3,5,6,6,6,6,6],[3,3,4,4,4,4,4,4,4,4,4,4],5,2,[(8,9,11,4),(3,9,3,9),(7,9,10,6),(4,7,8,7),(0,4,0,5),(6,0,5,0),(5,1,1,10),(6,3,5,9),(8,7,4,6),(6,4,7,0),(3,4,5,3),(8,4,8,3),(2,9,6,11),(5,6,7,2),(1,9,10,9),(7,8,4,11),(2,7,11,8),(1,6,1,9),(8,9,3,4),(8,2,8,6),(5,7,7,10),(6,5,2,1)]⟩,
  ⟨[2,3,3,5,5,5,5],[3,5,5,5,5,5],3,1,[(2,4,1,5),(4,6,5,2),(3,1,2,4),(0,1,0,4),(2,5,4,5),(6,6,3,3),(5,0,4,0),(4,5,3,5),(4,3,1,2),(1,5,2,0),(6,4,5,3),(6,5,2,3),(2,3,4,1)]⟩,
  ⟨[2,3,3,5,5,6,6],[3,4,4,4,5,5,5],5,4,[(0,4,0,5),(2,6,2,5),(1,6,6,4),(4,1,3,6),(3,5,3,1),(5,6,4,2),(0,3,0,5),(3,4,1,6),(2,3,6,5),(6,5,1,2),(6,2,2,6),(4,3,0,3),(1,5,4,3),(4,6,1,5)]⟩,
  ⟨[2,3,3,6,6,6],[3,3,5,5,5,5],3,2,[(4,4,4,3),(1,5,0,3),(4,1,3,5),(2,4,1,4),(2,5,2,1),(3,2,4,2),(3,4,5,3),(5,0,0,5),(3,5,5,2),(3,5,3,4),(5,4,4,1),(0,1,5,0)]⟩,
  ⟨[2,3,3,6,6,6],[3,4,4,5,5,5],3,3,[(3,5,4,4),(1,5,4,5),(1,3,4,1),(4,2,5,2),(4,5,3,2),(2,1,5,1),(2,4,2,1),(3,4,1,3),(0,5,0,5),(4,0,0,5),(3,5,3,4),(4,5,0,2)]⟩,
  ⟨[2,3,3,6,6,6,6],[3,3,4,4,4,4,5,5],3,6,[(5,3,2,6),(6,5,4,6),(4,6,5,7),(2,4,4,7),(6,0,0,5),(6,4,4,2),(5,2,3,4),(3,4,1,2),(1,3,7,1),(0,5,5,0),(2,1,3,7),(4,1,1,3),(4,5,3,5),(6,3,7,6),(6,5,0,2)]⟩,
  ⟨[2,3,3,6,6,6,6],[3,4,4,4,4,4,4,5],3,7,[(3,1,7,2),(6,3,2,3),(6,0,0,5),(0,5,5,0),(2,5,4,1),(6,4,5,6),(2,3,4,3),(5,6,6,0),(6,5,6,2),(4,5,5,4),(4,3,4,7),(1,4,7,1),(4,6,6,3),(5,1,2,1),(4,2,3,1)]⟩,
  ⟨[2,3,3,6,6,6,6,6],[3,3,4,4,4,4,4,4,4,4],3,1,[(4,1,2,7),(4,4,2,6),(4,2,6,3),(7,2,3,4),(7,5,8,9),(6,7,0,5),(3,3,5,1),(2,6,6,4),(6,5,8,7),(7,0,8,0),(5,1,9,2),(5,7,3,9),(0,6,8,0),(3,7,4,5),(4,5,2,3),(1,5,7,9),(6,3,5,4),(4,6,7,6)]⟩,
  ⟨[2,3,4,4,4,4,4,4,4,4,5],[3,3,3,3,6,6,6,6,6],10,4,[(10,1,4,5),(8,3,4,1),(10,3,8,4),(6,1,2,5),(9,5,7,5),(9,0,0,6),(3,7,8,3),(6,7,8,7),(10,4,8,5),(6,5,8,5),(8,2,1,7),(6,8,2,7),(5,4,8,6),(7,5,6,7),(1,8,2,4),(2,7,6,3),(4,0,0,6),(4,9,5,0),(3,2,3,1),(9,2,7,6)]⟩,
  ⟨[2,3,4,4,4,4,4,4,4,5],[3,5,5,5,5,5,5,5],9,1,[(4,2,6,3),(4,6,3,5),(9,6,4,1),(8,9,4,7),(3,8,0,4),(7,1,3,2),(0,3,6,0),(9,5,7,1),(6,5,5,1),(8,0,0,6),(2,5,5,2),(7,2,5,3),(2,3,6,2),(8,4,7,6),(4,7,7,5),(1,6,3,4),(7,5,7,2),(3,1,4,2)]⟩,
  ⟨[2,3,4,4,4,4,4,4,5],[3,5,5,5,5,5,6],8,6,[(4,1,2,1),(1,4,2,2),(2,3,3,1),(3,7,5,3),(3,5,3,5),(6,5,6,4),(0,6,6,0),(8,5,6,5),(7,6,5,4),(2,1,1,2),(3,7,1,3),(5,2,3,4),(8,6,0,5),(0,8,0,6),(4,7,4,1),(4,2,4,2)]⟩,
  ⟨[2,3,4,4,4,4,4,5],[3,3,6,6,6,6],7,2,[(4,1,1,5),(3,0,5,0),(1,2,1,3),(5,7,3,4),(1,2,5,3),(2,5,3,5),(6,3,2,4),(6,6,4,4),(4,3,5,2),(7,6,4,2),(4,2,1,3),(0,5,5,0),(5,3,4,0),(4,7,3,2)]⟩,
  ⟨[2,3,4,4,4,4,4,5],[3,5,5,5,6,6],7,4,[(4,2,3,5),(5,4,2,2),(6,5,4,2),(3,7,3,5),(0,3,0,1),(2,6,1,4),(6,4,3,2),(0,1,0,1),(4,5,2,5),(5,7,4,5),(3,1,0,5),(1,2,1,5),(6,3,1,3),(2,7,3,4)]⟩,
  ⟨[2,3,4,4,4,4,5],[3,5,6,6,6],6,2,[(4,5,1,4),(0,1,1,0),(3,4,1,2),(6,3,2,3),(3,0,0,1),(5,2,4,3),(3,1,3,0),(5,1,3,1),(4,2,3,2),(4,6,4,3),(2,5,4,4),(6,2,2,4)]⟩,
  ⟨[2,3,4,4,4,4,5,5,5],[3,3,3,3,6,6,6,6],6,4,[(4,1,3,7),(7,1,1,3),(7,5,6,7),(4,5,6,5),(6,3,4,5),(6,0,0,4),(2,7,6,5),(7,8,7,1),(2,6,0,5),(5,3,2,5),(8,1,7,1),(5,8,7,2),(7,4,3,5),(8,3,6,2),(0,2,4,0),(3,2,6,4),(4,8,6,7)]⟩,
  ⟨[2,3,4,4,4,5,5,5,5,5],[3,3,3,3,3,3,6,6,6,6],5,6,[(5,0,6,0),(6,3,6,9),(3,2,9,5),(1,9,9,7),(7,4,3,7),(4,1,2,7),(8,9,7,1),(8,8,1,4),(2,4,8,3),(7,2,5,3),(3,7,5,8),(3,5,8,6),(7,2,8,9),(5,6,0,8),(8,9,4,7),(8,9,1,4),(9,7,9,7),(6,1,2,9),(6,4,2,8),(6,0,0,6)]⟩,
  ⟨[2,3,4,4,4,5,6],[3,5,5,5,5,5],6,1,[(6,2,4,1),(4,0,0,4),(2,6,5,2),(1,2,1,5),(6,1,2,1),(4,5,3,5),(5,3,2,3),(6,4,4,5),(3,2,2,4),(0,3,0,4),(1,5,2,5),(3,4,3,0),(5,5,3,3)]⟩,
  ⟨[2,3,4,4,5,5,5],[3,5,5,5,5,5],4,1,[(0,6,4,0),(2,6,5,0),(2,5,3,5),(6,3,5,3),(6,4,1,3),(1,4,1,2),(5,5,5,2),(6,1,1,4),(2,0,0,4),(2,3,3,4),(1,3,2,4),(3,5,2,5),(5,4,3,2)]⟩,
  ⟨[2,3,4,4,5,5,5,5,5,5,5],[3,3,3,3,3,3,3,3,6,6,6,6],4,8,[(5,5,9,11),(3,5,10,9),(6,5,10,11),(5,10,9,11),(10,8,7,5),(8,2,2,3),(10,4,8,7),(8,1,2,10),(2,1,2,4),(6,4,8,10),(7,3,9,6),(2,7,3,6),(9,7,11,9),(9,0,1,0),(3,1,10,4),(9,6,11,0),(7,8,5,3),(7,10,11,5),(6,0,1,0),(9,6,1,8),(8,4,10,7),(3,2,4,6),(9,10,8,9)]⟩,
  ⟨[2,3,4,4,5,6],[3,3,6,6,6],5,2,[(1,3,2,3),(3,2,1,3),(4,3,1,3),(5,3,3,2),(0,5,0,4),(5,2,3,0),(0,2,4,0),(4,1,2,4),(1,4,3,4),(4,5,2,4),(4,2,1,4)]⟩,
  ⟨[2,3,4,4,5,6],[3,5,5,5,6],5,4,[(1,5,3,1),(5,1,3,4),(2,4,1,2),(3,2,4,0),(3,4,3,2),(0,3,2,0),(2,0,0,2),(4,5,1,3),(4,4,1,2),(1,2,1,4),(3,5,4,3)]⟩,
  ⟨[2,3,4,5,5,5],[3,3,6,6,6],3,2,[(4,3,2,3),(2,5,1,3),(0,4,0,4),(5,0,4,0),(1,5,2,1),(4,2,3,3),(1,2,1,4),(1,4,4,2),(3,5,4,2),(2,3,3,4),(5,4,3,0)]⟩,
  ⟨[2,3,4,5,5,5],[3,5,5,5,6],3,4,[(0,5,3,0),(0,1,3,0),(4,5,1,4),(4,4,1,1),(4,2,2,1),(1,3,4,3),(3,4,2,4),(5,2,2,1),(5,2,2,3),(2,3,3,2),(1,5,4,0)]⟩,
  ⟨[2,3,4,5,5,5,5,5,5,5,5,5],[3,3,3,3,3,3,3,3,3,3,6,6,6,6],3,10,[(5,8,2,8),(4,8,2,6),(8,2,12,13),(6,9,10,13),(11,2,13,4),(11,3,4,9),(7,10,11,12),(8,1,13,8),(9,11,9,0),(4,5,5,2),(10,7,7,12),(8,7,12,6),(6,5,11,3),(5,10,11,5),(4,10,5,11),(9,0,0,1),(3,9,9,10),(2,6,10,12),(6,1,3,13),(4,7,6,7),(5,1,8,3),(0,11,1,0),(4,10,7,11),(11,9,1,13),(2,3,4,10),(6,7,12,11)]⟩
]
private theorem ok_1 : wits_1.all checkWit = true := by decide +kernel

private def wits_2 : List Wit := [
  ⟨[2,3,4,5,6],[3,5,6,6],4,2,[(2,4,1,2),(4,1,1,3),(3,2,2,1),(1,0,1,0),(3,1,0,3),(2,3,2,3),(3,0,1,0),(2,4,3,2),(3,4,3,3)]⟩,
  ⟨[2,3,5,5,5],[3,5,6,6],2,2,[(4,0,0,1),(2,3,2,1),(4,1,3,2),(4,3,3,1),(2,0,1,0),(3,3,3,1),(1,3,3,2),(1,4,3,3),(4,2,2,0)]⟩,
  ⟨[2,3,5,5,5,5,5],[3,3,3,3,6,6,6],2,4,[(4,4,2,1),(3,4,5,1),(3,1,5,4),(6,3,4,5),(0,6,0,3),(1,2,6,4),(5,6,6,0),(3,4,1,2),(1,5,6,5),(3,4,2,5),(5,0,0,3),(2,6,6,4),(5,6,3,5),(2,5,6,6)]⟩,
  ⟨[2,3,5,5,5,5,5],[3,3,4,4,4,6,6],2,5,[(6,1,3,2),(4,6,6,3),(2,6,6,5),(5,2,4,5),(3,5,0,1),(3,0,0,4),(4,3,6,3),(6,4,2,6),(1,5,1,2),(5,0,0,4),(4,5,5,2),(3,2,4,6),(1,3,1,3),(6,4,5,6)]⟩,
  ⟨[2,3,5,5,5,5,5],[3,4,4,4,4,5,6],2,6,[(6,3,1,6),(1,4,1,4),(5,3,3,5),(5,4,2,4),(6,4,2,1),(5,4,3,4),(0,2,0,5),(6,0,5,0),(1,3,1,3),(5,3,2,6),(3,6,5,2),(6,2,0,6),(1,4,4,3),(2,5,6,5)]⟩,
  ⟨[2,3,5,5,5,5,5],[3,4,4,4,5,5,5],2,4,[(6,3,6,2),(4,5,6,5),(3,4,2,5),(2,6,2,3),(1,0,5,0),(4,5,4,1),(2,4,4,2),(6,5,3,6),(4,3,6,1),(0,3,0,5),(1,3,1,0),(5,1,5,1),(6,6,6,3),(2,5,3,4)]⟩,
  ⟨[2,3,5,5,5,5,5,5,5],[3,3,4,4,4,4,4,4,4,6],2,9,[(3,4,7,1),(3,5,5,3),(0,5,0,8),(6,3,1,6),(5,7,3,0),(3,6,5,6),(4,5,8,2),(7,4,4,8),(8,8,4,9),(0,7,0,8),(1,6,6,5),(4,6,2,1),(8,7,9,4),(6,1,2,6),(3,2,3,7),(1,5,5,2),(8,2,7,9),(8,4,7,4),(7,2,9,3)]⟩,
  ⟨[2,3,5,5,5,5,5,5,5],[3,4,4,4,4,4,4,4,4,5],2,9,[(6,4,3,5),(5,4,3,2),(5,0,0,2),(4,3,5,8),(1,3,9,6),(2,3,7,9),(7,1,6,1),(8,5,0,7),(7,5,3,1),(6,8,4,5),(7,4,8,4),(6,3,8,6),(1,2,9,1),(4,8,4,2),(8,0,2,0),(7,6,4,6),(3,8,5,7),(2,5,7,1),(6,7,3,8)]⟩,
  ⟨[2,3,5,5,5,5,5,5,5,5,5],[3,3,4,4,4,4,4,4,4,4,4,4,4],2,2,[(5,0,9,0),(0,1,0,9),(9,5,9,5),(9,1,9,3),(3,5,5,11),(3,7,6,12),(6,4,10,6),(2,6,4,10),(4,8,10,8),(8,10,1,8),(8,2,2,4),(6,7,6,11),(3,10,12,5),(2,8,2,10),(5,6,3,11),(4,10,12,7),(5,1,3,0),(9,10,5,1),(4,7,12,8),(4,3,7,6),(7,10,8,7),(6,9,3,4),(9,8,1,4),(3,7,7,11)]⟩,
  ⟨[2,3,5,5,5,5,5,5,5,5,5,5,5],[3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6],2,12,[(2,7,11,12),(3,8,15,12),(11,12,6,15),(11,3,15,10),(8,6,1,9),(6,1,3,1),(11,9,15,7),(3,9,10,2),(9,5,13,7),(5,0,13,0),(4,10,13,8),(10,6,4,8),(4,6,8,3),(6,12,4,9),(2,4,14,11),(11,9,15,10),(10,12,5,4),(1,8,1,14),(3,7,14,2),(11,5,6,7),(5,10,5,0),(1,4,14,3),(8,12,15,9),(7,4,11,13),(0,10,13,0),(7,9,13,2),(3,2,14,12),(7,8,14,12),(5,12,6,5)]⟩,
  ⟨[2,3,5,5,5,5,5,5,5,6],[3,3,4,4,4,4,4,4,4,4,4,4],2,2,[(3,9,8,10),(3,4,10,4),(4,0,0,7),(6,9,1,6),(7,8,6,9),(9,5,10,1),(6,7,11,6),(2,6,8,11),(9,8,3,6),(9,6,5,8),(5,6,1,5),(3,7,4,11),(3,2,2,11),(1,4,0,4),(7,1,7,4),(5,8,9,3),(3,2,8,2),(7,4,9,7),(1,0,7,0),(9,8,3,5),(5,4,10,9),(5,8,5,3)]⟩,
  ⟨[2,3,5,5,5,5,5,6],[3,3,4,4,4,4,4,4,6],7,8,[(3,7,5,8),(2,7,7,8),(6,7,6,7),(1,6,7,4),(3,6,2,6),(3,5,4,5),(1,3,4,2),(6,2,2,1),(5,4,0,5),(4,7,5,6),(4,0,0,3),(0,5,0,3),(2,5,1,3),(4,3,8,6),(5,6,4,1),(4,2,8,3),(2,1,2,7)]⟩,
  ⟨[2,3,5,5,5,5,5,6],[3,4,4,4,4,4,4,4,5],7,1,[(1,5,5,6),(6,5,4,3),(7,5,1,5),(2,4,6,8),(4,2,8,8),(6,7,5,0),(3,6,7,4),(6,0,0,3),(6,1,5,7),(7,5,3,1),(7,0,0,3),(3,4,8,2),(3,2,8,2),(4,5,6,4),(2,3,7,2),(1,2,7,6),(3,4,4,2)]⟩,
  ⟨[2,3,5,5,5,5,5,6,6],[3,3,4,4,4,4,4,4,4,4,4],7,2,[(7,4,7,9),(4,2,6,8),(2,3,6,3),(7,8,3,2),(5,8,10,4),(1,0,0,8),(2,1,0,7),(7,8,2,9),(6,5,4,1),(8,3,3,4),(0,2,0,8),(8,5,5,9),(8,3,5,10),(7,2,7,3),(1,4,8,7),(4,5,1,9),(6,4,1,6),(3,6,10,4),(5,6,5,10),(6,3,5,6)]⟩,
  ⟨[2,3,5,5,5,6],[3,3,4,4,6,6],5,4,[(2,3,5,2),(1,2,1,3),(5,1,1,4),(4,2,3,5),(3,1,3,4),(2,5,5,1),(0,3,0,4),(4,2,5,2),(4,4,2,5),(3,5,5,0),(0,5,0,4),(3,4,3,2)]⟩,
  ⟨[2,3,5,5,5,6],[3,4,4,4,5,6],5,5,[(1,3,4,0),(4,3,2,4),(4,3,1,2),(1,5,5,4),(5,3,1,5),(2,4,4,2),(2,4,2,3),(0,1,0,5),(2,4,1,3),(5,2,3,1),(0,3,0,5),(2,5,3,4)]⟩,
  ⟨[2,3,5,5,5,6],[3,4,4,5,5,5],5,3,[(2,1,3,1),(1,5,4,3),(3,4,0,4),(0,4,5,0),(5,3,1,2),(4,2,2,5),(3,1,4,1),(3,0,5,0),(2,4,4,5),(5,2,2,3),(3,4,5,2),(5,2,1,4)]⟩,
  ⟨[2,3,5,5,5,6,6],[3,3,4,4,4,4,4,6],5,7,[(5,4,4,7),(4,2,7,5),(2,6,7,6),(4,1,1,4),(4,2,1,2),(3,1,6,4),(5,6,0,7),(3,4,5,2),(5,0,0,3),(6,2,5,2),(3,6,6,5),(5,3,4,3),(6,3,2,3),(2,1,1,6),(6,0,0,3)]⟩,
  ⟨[2,3,5,5,5,6,6],[3,4,4,4,4,4,4,5],5,7,[(2,5,6,1),(3,6,1,3),(5,6,7,6),(6,5,1,0),(6,4,2,3),(4,2,5,2),(2,4,5,4),(1,3,3,4),(6,0,7,0),(1,4,5,3),(1,4,5,4),(3,2,1,2),(5,0,7,0),(2,3,4,6),(6,3,6,2)]⟩,
  ⟨[2,3,5,5,5,6,6,6],[3,3,4,4,4,4,4,4,4,4],5,2,[(6,4,6,8),(2,6,1,5),(4,2,4,6),(7,3,4,3),(1,4,9,8),(6,3,8,1),(2,3,1,4),(7,4,4,0),(3,1,8,7),(0,4,0,9),(6,5,3,6),(7,6,7,5),(7,1,7,9),(2,5,5,2),(5,2,6,2),(6,3,3,7),(7,5,3,5),(7,0,9,0)]⟩,
  ⟨[2,3,5,6,6],[3,3,4,6,6],3,3,[(0,4,2,0),(3,0,2,0),(3,4,0,4),(2,1,4,1),(1,4,1,4),(4,1,4,4),(2,3,4,3),(4,2,2,3),(2,4,1,3),(2,3,3,2)]⟩,
  ⟨[2,3,5,6,6],[3,4,4,5,6],3,4,[(4,0,3,0),(3,4,2,1),(4,1,1,4),(1,2,1,3),(2,3,4,1),(1,3,4,3),(4,2,0,2),(2,0,0,3),(4,2,2,4),(4,3,2,3)]⟩,
  ⟨[2,3,5,6,6],[3,4,5,5,5],3,2,[(2,1,4,4),(4,2,1,4),(4,4,1,2),(4,3,1,2),(3,0,0,3),(1,4,4,3),(0,2,0,3),(1,2,4,3),(2,3,1,0),(4,3,3,2)]⟩,
  ⟨[2,3,5,6,6,6],[3,3,4,4,4,4,6],3,6,[(1,5,3,2),(3,2,2,6),(3,5,6,4),(1,4,1,3),(3,4,4,1),(5,4,6,0),(4,2,5,6),(2,4,4,5),(1,3,2,1),(4,0,3,0),(5,0,0,3),(2,5,5,2),(5,2,4,5)]⟩,
  ⟨[2,3,5,6,6,6],[3,4,4,4,4,4,5],3,6,[(5,0,0,2),(3,5,4,5),(4,2,1,4),(4,5,4,3),(4,2,2,6),(3,4,6,3),(5,4,2,5),(5,1,3,1),(0,2,2,0),(1,3,3,5),(2,3,6,4),(5,2,1,0),(4,1,5,1)]⟩
]
private theorem ok_2 : wits_2.all checkWit = true := by decide +kernel

private def wits_3 : List Wit := [
  ⟨[2,3,5,6,6,6,6],[3,3,4,4,4,4,4,4,4],3,2,[(6,4,7,4),(4,2,0,5),(0,2,0,4),(3,4,6,5),(2,6,4,3),(5,3,2,6),(2,6,7,5),(5,1,6,3),(5,3,2,1),(6,3,5,1),(6,5,8,1),(4,0,4,0),(6,1,8,3),(5,2,3,7),(1,4,6,8),(4,5,8,7)]⟩,
  ⟨[2,4,4,4,4],[3,5,10],1,2,[(2,4,0,1),(3,4,2,1),(1,3,2,1),(3,1,2,1),(0,4,0,2),(2,0,2,0),(4,2,2,2),(3,2,2,1)]⟩,
  ⟨[2,4,4,4,4],[3,6,9],1,2,[(1,4,2,1),(2,0,0,2),(3,2,0,1),(3,0,0,2),(2,4,2,2),(2,1,1,2),(3,4,1,1),(4,3,2,1)]⟩,
  ⟨[2,4,4,4,4],[3,7,8],1,2,[(4,2,1,0),(2,3,2,1),(4,0,2,0),(3,1,2,1),(2,0,0,2),(3,3,1,2),(1,4,1,2),(2,4,1,1)]⟩,
  ⟨[2,4,4,4,4,4],[3,5,5,9],1,3,[(2,3,2,1),(3,1,1,3),(1,5,3,1),(3,2,3,3),(0,5,2,0),(5,2,2,3),(2,4,1,3),(4,0,0,2),(4,5,1,0),(4,3,3,2)]⟩,
  ⟨[2,4,4,4,4,4],[3,5,6,8],1,3,[(2,5,0,2),(3,4,2,2),(4,2,2,1),(5,3,1,2),(4,3,3,2),(3,1,3,1),(0,2,3,0),(4,5,3,1),(0,5,0,3),(2,1,1,3)]⟩,
  ⟨[2,4,4,4,4,4],[3,5,7,7],1,2,[(0,2,0,3),(5,2,3,1),(4,3,3,1),(4,5,3,3),(3,2,2,0),(4,1,1,2),(3,0,0,3),(3,5,2,1),(1,2,2,1),(4,5,2,3)]⟩,
  ⟨[2,4,4,4,4,4],[3,6,6,7],1,3,[(2,5,2,0),(4,1,3,2),(2,3,1,3),(3,4,2,1),(1,5,3,2),(3,4,1,2),(2,0,0,1),(5,0,1,0),(4,2,3,2),(5,3,1,3)]⟩,
  ⟨[2,4,4,4,4,4,4],[3,5,5,5,8],1,4,[(0,5,1,0),(1,6,4,1),(4,5,4,2),(3,2,3,2),(3,0,0,1),(3,6,3,1),(6,2,2,3),(4,2,4,3),(4,2,4,3),(3,5,2,0),(5,1,1,4),(4,6,2,4)]⟩,
  ⟨[2,4,4,4,4,4,4],[3,5,5,6,7],1,4,[(3,0,0,3),(2,5,1,3),(5,4,4,2),(2,4,1,2),(5,6,1,4),(0,6,3,0),(1,6,4,3),(1,2,4,3),(4,2,4,2),(4,3,1,2),(5,3,3,2),(3,6,1,0)]⟩,
  ⟨[2,4,4,4,4,4,4],[3,5,6,6,6],1,2,[(2,0,0,4),(5,0,0,4),(2,5,0,3),(6,2,1,4),(1,5,2,3),(6,4,4,1),(3,3,3,1),(4,1,2,3),(3,2,1,3),(3,4,3,1),(6,5,2,4),(4,6,4,2)]⟩,
  ⟨[2,4,4,4,4,4,4,4],[3,3,6,6,6,6],1,2,[(4,6,4,4),(4,6,4,0),(4,7,5,4),(7,3,1,5),(5,7,3,1),(1,5,3,2),(1,3,3,2),(2,3,5,2),(2,6,5,4),(2,5,2,3),(0,4,5,0),(0,6,5,0),(5,3,1,3),(7,2,3,4)]⟩,
  ⟨[2,4,4,4,4,4,4,4],[3,5,5,5,5,7],1,5,[(4,0,0,3),(4,2,1,5),(2,5,1,3),(2,6,3,4),(3,7,2,4),(3,7,2,2),(4,6,1,0),(2,1,5,4),(6,0,3,0),(3,1,5,4),(3,5,5,2),(7,6,1,4),(5,4,5,3),(5,7,2,1)]⟩,
  ⟨[2,4,4,4,4,4,4,4],[3,5,5,5,6,6],1,4,[(6,7,1,2),(6,3,1,5),(6,7,1,5),(4,3,2,3),(5,3,3,1),(5,3,2,5),(5,6,1,2),(2,4,0,4),(2,0,0,3),(5,2,3,5),(2,1,4,5),(1,7,5,4),(7,4,4,2),(0,4,0,3)]⟩,
  ⟨[2,4,4,4,4,4,4,4,4],[3,3,5,5,6,6,6],1,4,[(6,4,6,2),(7,6,4,2),(5,3,2,6),(2,3,6,5),(5,2,1,3),(4,8,6,5),(7,3,2,0),(1,6,4,3),(6,2,3,6),(5,4,1,2),(0,7,0,5),(8,7,5,4),(8,1,3,4),(8,5,6,3),(2,4,5,1),(0,3,5,0)]⟩,
  ⟨[2,4,4,4,4,4,4,4,4],[3,5,5,5,5,5,6],1,6,[(4,7,3,6),(2,4,3,2),(8,1,6,2),(8,3,4,1),(5,6,4,1),(2,6,2,5),(8,7,1,6),(7,2,3,5),(4,2,3,3),(3,5,0,5),(3,0,0,4),(3,6,1,5),(5,7,1,5),(6,8,2,4),(4,1,6,2),(0,5,0,4)]⟩,
  ⟨[2,4,4,4,4,4,4,4,4,4],[3,3,3,5,6,6,6,6],1,3,[(8,4,7,0),(2,3,1,7),(3,6,7,6),(5,9,5,6),(7,2,4,1),(5,6,2,3),(4,0,0,5),(0,8,0,5),(6,8,2,7),(7,4,4,5),(7,9,5,4),(9,4,7,4),(9,2,6,7),(6,1,3,6),(3,7,1,4),(2,3,6,4),(5,1,3,6),(8,5,5,2)]⟩,
  ⟨[2,4,4,4,4,4,4,4,4,4],[3,3,5,5,5,5,6,6],1,6,[(0,8,5,0),(9,8,5,2),(5,8,0,3),(3,9,7,1),(7,3,7,4),(2,5,7,3),(4,3,1,2),(0,5,0,5),(1,6,6,3),(9,4,2,7),(3,6,4,2),(1,2,3,6),(6,8,3,2),(2,7,7,4),(4,5,7,5),(6,7,6,4),(2,7,4,6),(9,4,5,1)]⟩,
  ⟨[2,4,4,4,4,4,4,4,4,4],[3,5,5,5,5,5,5,5],1,1,[(1,9,1,5),(9,4,0,5),(5,4,5,7),(4,2,7,6),(4,0,0,6),(3,5,2,3),(9,8,6,1),(2,7,4,7),(6,5,3,7),(9,0,0,6),(1,8,1,5),(6,7,4,7),(3,6,4,3),(3,7,2,4),(8,2,2,6),(5,8,2,5),(2,7,2,4),(6,3,3,3)]⟩,
  ⟨[2,4,4,4,4,4,4,4,4,4,4],[3,3,3,3,6,6,6,6,6],1,4,[(7,6,5,8),(6,8,8,3),(5,7,5,5),(8,2,0,7),(6,10,3,6),(3,5,7,5),(9,4,6,2),(9,3,1,7),(10,4,2,6),(1,7,8,4),(9,10,2,7),(4,9,6,1),(2,5,7,4),(3,4,6,1),(0,2,8,0),(8,10,7,3),(8,0,8,0),(3,6,6,5),(5,7,4,5),(2,1,8,4)]⟩,
  ⟨[2,4,4,4,4,4,4,4,4,4,4],[3,3,5,5,5,5,5,5,6],1,8,[(0,4,7,0),(5,7,4,7),(6,7,4,2),(0,7,0,7),(8,5,3,7),(10,8,6,1),(3,10,8,6),(9,8,3,6),(6,3,8,5),(3,2,5,4),(2,9,3,5),(6,1,8,2),(5,3,4,6),(10,4,2,1),(4,7,0,2),(1,10,8,2),(5,9,3,6),(4,8,1,7),(6,2,5,4),(9,2,5,3)]⟩,
  ⟨[2,4,4,4,4,4,4,4,4,4,4,4],[3,3,5,5,5,5,5,5,5,5],1,2,[(4,9,9,4),(11,11,4,3),(6,10,3,9),(4,10,3,1),(9,6,4,8),(7,5,6,8),(5,2,7,5),(2,3,2,0),(1,3,2,7),(8,9,8,6),(10,9,9,6),(4,11,4,3),(5,8,7,6),(6,11,4,3),(4,7,9,1),(6,7,9,8),(0,2,5,0),(10,7,1,6),(1,2,7,2),(3,0,5,0),(3,8,7,5),(8,5,8,5)]⟩,
  ⟨[2,4,4,4,4,4,4,4,6],[3,3,5,5,5,5,5,5],8,2,[(3,4,5,4),(8,5,4,7),(4,1,0,6),(8,7,7,1),(6,7,3,1),(4,2,6,4),(0,4,5,0),(0,1,0,5),(8,6,1,2),(2,5,3,6),(1,7,3,5),(6,3,2,7),(2,1,6,3),(2,5,4,6),(6,5,7,3),(3,7,5,7),(8,3,2,4)]⟩,
  ⟨[2,4,4,4,4,4,4,5,5],[3,3,3,3,6,6,6,6],7,4,[(6,8,3,0),(6,0,6,0),(2,1,6,7),(1,5,5,2),(2,5,7,2),(0,8,6,0),(3,5,7,1),(8,4,3,5),(4,6,3,4),(7,6,6,4),(3,4,1,4),(4,5,1,5),(8,3,7,5),(1,7,6,5),(2,8,7,6),(2,1,2,7),(7,3,4,5)]⟩,
  ⟨[2,4,4,4,4,4,4,5,5],[3,3,5,5,5,5,5,5],7,2,[(2,1,3,7),(2,5,7,6),(5,4,5,6),(8,0,0,5),(5,1,7,7),(1,8,5,3),(7,3,3,1),(3,6,1,6),(5,1,7,5),(4,3,6,4),(6,7,1,2),(4,8,0,4),(4,0,5,0),(6,2,6,4),(6,8,2,4),(2,3,4,3),(8,7,2,3)]⟩
]
private theorem ok_3 : wits_3.all checkWit = true := by decide +kernel

private def wits_4 : List Wit := [
  ⟨[2,4,4,4,4,4,4,6],[3,3,5,5,5,5,6],7,6,[(5,2,5,1),(2,3,6,4),(1,0,4,0),(1,4,0,2),(6,6,2,3),(3,5,5,3),(6,5,2,3),(7,7,5,6),(4,6,3,2),(3,7,6,5),(3,4,4,3),(0,4,0,4),(7,2,6,5),(1,5,2,1),(2,1,1,4)]⟩,
  ⟨[2,4,4,4,4,4,5,5],[3,3,3,5,6,6,6],6,4,[(1,7,6,5),(5,7,3,1),(7,0,6,0),(5,2,3,4),(5,3,1,5),(1,4,3,2),(3,2,5,6),(7,3,1,0),(3,0,0,6),(2,1,3,5),(4,6,2,4),(1,6,2,6),(4,7,5,3),(2,6,4,6),(4,5,5,4)]⟩,
  ⟨[2,4,4,4,4,4,5,5],[3,3,5,5,5,5,6],6,6,[(7,2,3,1),(3,1,4,3),(3,7,5,3),(4,3,4,0),(6,4,4,2),(7,2,5,3),(7,1,6,3),(5,1,4,2),(7,5,1,6),(0,4,0,5),(2,4,5,2),(3,0,0,5),(6,1,2,6),(6,5,4,6),(2,5,1,2)]⟩,
  ⟨[2,4,4,4,4,4,5,5,5,5],[3,3,3,3,3,3,6,6,6,6],6,6,[(0,7,8,0),(9,2,3,8),(5,9,3,5),(5,6,1,6),(7,3,7,4),(6,8,9,6),(4,0,0,8),(8,1,2,9),(5,1,5,1),(3,4,4,7),(2,8,6,9),(9,3,7,8),(7,4,4,0),(6,1,1,9),(5,2,6,3),(8,7,9,7),(4,3,8,7),(2,7,9,8),(9,8,7,2),(9,1,2,5)]⟩,
  ⟨[2,4,4,4,4,4,6],[3,3,5,5,6,6],6,4,[(4,5,5,3),(6,4,1,5),(6,3,4,1),(3,4,1,0),(4,0,3,0),(5,6,5,2),(1,2,5,2),(6,2,4,2),(0,3,3,0),(5,2,5,2),(2,1,2,4),(1,5,5,3),(3,1,3,4)]⟩,
  ⟨[2,4,4,4,4,4,6],[3,5,5,5,5,5],6,1,[(6,0,0,5),(3,6,5,1),(2,0,5,0),(5,3,5,4),(5,2,2,5),(1,1,2,3),(3,4,4,3),(1,4,3,3),(6,4,1,4),(6,2,4,0),(1,5,2,2),(4,3,1,3),(2,5,4,2)]⟩,
  ⟨[2,4,4,4,4,5,5],[3,3,5,5,6,6],5,4,[(3,6,3,5),(5,4,4,5),(2,4,0,4),(1,3,5,3),(3,2,3,2),(4,0,2,0),(6,5,1,5),(6,3,3,2),(4,6,2,5),(2,1,4,3),(5,1,1,4),(1,6,5,1),(0,2,2,0)]⟩,
  ⟨[2,4,4,4,4,5,5],[3,5,5,5,5,5],5,1,[(6,2,4,4),(4,2,0,4),(4,6,4,5),(1,4,5,2),(6,3,5,3),(6,2,2,4),(1,5,1,5),(5,3,5,3),(2,0,2,0),(4,0,0,2),(3,5,1,3),(3,1,3,1),(1,6,3,2)]⟩,
  ⟨[2,4,4,4,4,5,5,5,5],[3,3,3,3,3,5,6,6,6],5,6,[(8,4,2,8),(2,6,4,8),(3,8,0,8),(5,6,5,6),(8,3,5,1),(4,5,2,6),(2,1,8,3),(6,7,4,6),(2,7,3,7),(2,7,4,7),(7,4,7,6),(1,7,3,7),(4,6,7,8),(1,6,5,7),(0,3,1,0),(0,8,0,1),(1,3,8,5),(8,5,2,5)]⟩,
  ⟨[2,4,4,4,4,5,5,5,5,5,5],[3,3,3,3,3,3,3,3,6,6,6,6],1,8,[(2,8,9,2),(10,4,9,6),(8,2,10,1),(9,6,3,10),(6,7,3,7),(7,5,11,5),(9,7,3,8),(9,5,11,8),(1,7,11,8),(10,2,9,1),(0,6,0,10),(3,6,7,9),(8,0,0,10),(5,4,11,4),(1,5,11,8),(4,9,11,6),(9,10,10,6),(10,8,1,2),(2,10,2,10),(3,7,7,5),(3,5,4,5),(4,3,4,9),(6,8,9,0)]⟩,
  ⟨[2,4,4,4,4,6],[3,3,6,6,6],5,2,[(1,2,4,3),(2,3,3,0),(0,2,3,0),(5,1,1,4),(0,3,0,3),(5,4,4,2),(1,3,4,3),(4,5,2,2),(4,5,1,2),(1,4,1,4),(3,2,4,3)]⟩,
  ⟨[2,4,4,4,4,6],[3,5,5,5,6],5,4,[(3,5,3,2),(3,1,4,1),(0,2,1,0),(4,1,3,4),(5,4,2,4),(2,5,2,3),(5,3,4,2),(0,1,1,0),(4,3,1,3),(4,2,1,2),(1,2,3,0)]⟩,
  ⟨[2,4,4,4,5,5],[3,3,6,6,6],4,2,[(2,4,4,2),(5,1,4,1),(5,2,4,0),(0,5,3,0),(4,5,2,3),(3,1,1,4),(4,1,3,4),(2,0,0,3),(1,3,3,4),(5,3,1,2),(3,2,2,3)]⟩,
  ⟨[2,4,4,4,5,5],[3,5,5,5,6],4,4,[(2,3,3,4),(5,3,4,2),(0,5,0,2),(2,4,2,4),(2,5,3,0),(1,1,1,3),(0,2,2,0),(3,4,1,2),(1,3,3,1),(1,5,3,1),(5,4,1,4)]⟩,
  ⟨[2,4,4,4,5,5,5,5],[3,3,3,3,5,5,6,6],4,6,[(3,2,7,1),(7,6,4,7),(5,7,3,4),(7,4,7,6),(2,1,4,2),(5,6,3,0),(5,0,5,0),(7,3,7,6),(6,1,5,4),(5,2,4,1),(6,0,0,5),(6,7,3,7),(4,1,2,6),(3,5,1,5),(1,3,5,6),(2,4,7,2)]⟩,
  ⟨[2,4,4,4,5,5,5,5],[3,3,3,5,5,5,5,5],4,3,[(7,5,1,0),(0,5,0,6),(6,3,6,7),(6,1,4,5),(2,4,4,5),(7,0,6,0),(3,2,2,4),(4,5,3,5),(6,5,3,6),(3,7,6,2),(1,7,7,1),(1,3,4,7),(4,6,3,4),(5,1,5,1),(6,2,7,5),(2,7,2,7)]⟩,
  ⟨[2,4,4,4,5,5,5,5,5,5],[3,3,3,3,3,3,3,5,6,6,6],4,8,[(3,9,1,10),(9,7,6,9),(2,8,0,9),(3,5,1,7),(6,5,7,8),(9,2,9,5),(7,8,9,10),(1,5,8,4),(1,4,8,10),(7,5,4,6),(4,3,3,10),(0,2,2,0),(9,5,6,1),(6,6,7,7),(6,3,7,3),(9,8,5,10),(7,1,10,9),(0,8,2,0),(4,6,3,8),(2,8,5,2),(7,1,9,4)]⟩,
  ⟨[2,4,4,4,5,5,5,5,5,5,5,5],[3,3,3,3,3,3,3,3,3,3,6,6,6,6],4,10,[(3,9,12,5),(9,5,13,5),(9,4,9,13),(5,4,9,10),(5,2,10,1),(11,7,2,12),(11,10,2,3),(0,10,0,7),(8,11,6,8),(9,6,13,12),(0,7,7,0),(8,1,4,8),(3,7,12,11),(2,1,11,4),(9,5,9,13),(10,7,0,11),(1,6,12,11),(6,11,3,6),(5,3,1,5),(4,8,13,10),(7,10,2,7),(3,2,1,11),(11,1,8,12),(6,10,11,3),(2,8,10,4),(8,6,6,13)]⟩,
  ⟨[2,4,4,4,6],[3,5,5,7],4,3,[(2,4,1,3),(3,4,3,2),(1,4,2,2),(0,3,0,1),(4,1,2,1),(0,1,0,1),(3,1,0,2),(2,3,1,3),(2,2,3,3)]⟩,
  ⟨[2,4,4,4,6],[3,5,6,6],4,2,[(4,2,3,1),(2,3,3,2),(1,2,3,2),(0,3,1,0),(1,3,1,3),(4,3,2,0),(4,0,1,0),(1,4,2,3),(1,2,1,3)]⟩,
  ⟨[2,4,4,4,6,6],[3,3,5,5,5,5],4,2,[(0,2,0,5),(5,2,4,5),(1,5,1,2),(5,3,1,4),(4,0,5,0),(3,1,3,1),(5,1,5,3),(2,3,3,4),(5,3,4,4),(5,4,2,3),(1,4,5,2),(4,2,0,3)]⟩,
  ⟨[2,4,4,5,5],[3,5,5,7],3,3,[(1,4,2,1),(3,4,3,2),(2,0,0,3),(0,1,3,0),(2,4,1,2),(1,2,0,2),(3,4,1,2),(2,3,3,1),(1,4,1,3)]⟩,
  ⟨[2,4,4,5,5],[3,5,6,6],3,2,[(1,4,2,1),(4,1,1,0),(3,4,1,2),(1,0,3,0),(0,4,3,0),(4,2,1,3),(3,2,1,3),(2,3,2,3),(2,1,3,2)]⟩,
  ⟨[2,4,4,5,5,5,5],[3,3,3,3,6,6,6],3,4,[(5,6,6,6),(3,4,6,4),(2,0,0,4),(1,2,2,5),(3,6,5,6),(0,4,4,0),(5,6,5,6),(5,1,3,1),(1,6,5,1),(2,4,0,2),(4,5,3,6),(5,6,5,1),(2,3,4,5),(4,1,2,3)]⟩,
  ⟨[2,4,4,5,5,5,5],[3,3,3,5,5,5,6],3,6,[(4,2,0,3),(1,2,3,5),(5,6,5,1),(5,4,3,6),(2,0,0,4),(4,5,3,4),(6,1,2,5),(3,5,1,6),(6,2,5,4),(3,6,2,1),(4,1,6,3),(1,3,6,2),(0,4,4,0),(6,5,5,4)]⟩
]
private theorem ok_4 : wits_4.all checkWit = true := by decide +kernel

private def wits_5 : List Wit := [
  ⟨[2,4,4,5,5,5,5,5,5],[3,3,3,3,3,3,5,5,6,6],3,8,[(7,4,8,4),(4,6,2,6),(2,6,9,7),(7,5,5,6),(2,5,3,5),(7,1,4,7),(1,8,9,7),(8,5,9,1),(1,6,9,2),(6,5,6,1),(7,2,5,7),(8,6,7,1),(4,1,4,2),(8,5,3,9),(3,7,6,8),(0,4,8,0),(3,0,0,8),(3,4,6,0),(8,2,9,3)]⟩,
  ⟨[2,4,4,5,5,5,5,5,5],[3,3,3,3,3,5,5,5,5,5],3,5,[(7,4,9,8),(8,3,6,9),(3,7,6,5),(5,4,7,1),(1,5,1,7),(8,6,2,4),(6,2,3,4),(1,4,8,1),(1,0,8,0),(6,7,6,9),(7,5,8,7),(0,5,8,0),(3,4,5,9),(8,2,6,4),(8,2,3,2),(1,5,7,0),(2,6,2,6),(6,8,3,9),(7,4,7,5)]⟩,
  ⟨[2,4,4,5,5,5,5,5,5,5,5],[3,3,3,3,3,3,3,3,3,5,6,6,6],3,10,[(3,1,10,3),(1,10,7,10),(10,0,0,7),(3,5,11,10),(2,5,4,11),(5,7,6,11),(4,7,6,2),(4,6,8,2),(6,7,2,9),(4,5,6,4),(8,7,1,9),(9,6,5,12),(6,9,12,8),(9,4,8,12),(9,8,9,5),(10,5,10,11),(8,2,12,1),(6,8,9,5),(8,9,9,12),(10,1,0,3),(2,4,4,12),(10,3,3,11),(0,1,0,7),(2,7,11,1)]⟩,
  ⟨[2,4,4,5,5,5,5,5,5,5,5,5,5],[3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6],1,12,[(7,11,15,3),(12,7,6,3),(12,5,5,6),(4,7,14,11),(9,2,14,7),(9,3,10,2),(9,5,10,14),(10,2,12,14),(10,1,12,8),(11,12,3,4),(10,12,4,9),(11,2,12,15),(2,6,7,15),(8,6,13,13),(7,5,14,6),(6,9,13,7),(0,6,13,0),(3,8,15,2),(4,3,11,1),(3,7,11,15),(10,11,8,4),(0,8,0,13),(11,1,8,12),(6,8,15,0),(4,5,1,5),(4,10,9,14),(3,5,1,10),(12,4,9,5),(8,9,2,13)]⟩,
  ⟨[2,4,4,5,5,6],[3,3,5,5,5,5],5,2,[(1,3,3,1),(4,4,3,5),(4,2,5,2),(2,5,2,4),(5,3,3,4),(0,1,1,0),(4,1,3,5),(3,0,1,0),(5,4,3,2),(5,2,4,4),(2,3,4,5),(1,3,0,5)]⟩,
  ⟨[2,4,4,6],[3,5,8],3,2,[(2,1,2,2),(2,1,1,0),(0,2,2,0),(3,1,1,2),(3,3,1,1),(2,3,2,1),(0,1,2,0)]⟩,
  ⟨[2,4,4,6],[3,6,7],3,2,[(1,2,2,1),(2,1,2,2),(3,2,2,0),(1,3,2,1),(2,0,0,1),(0,3,0,1),(1,3,1,1)]⟩,
  ⟨[2,4,4,6,6],[3,3,5,5,6],3,4,[(1,4,2,1),(1,4,2,2),(2,1,2,3),(2,3,3,4),(3,1,3,1),(3,4,1,3),(4,0,0,4),(2,4,0,2),(3,4,3,4),(0,2,4,0)]⟩,
  ⟨[2,4,4,8],[3,5,5,5],3,1,[(3,0,3,0),(3,1,3,2),(1,3,2,3),(2,1,2,1),(2,3,2,0),(2,0,3,0),(2,3,3,1),(1,3,1,2)]⟩,
  ⟨[2,4,5,5],[3,5,8],2,2,[(3,0,0,2),(1,2,1,2),(1,0,2,0),(3,2,1,1),(3,1,2,0),(1,2,2,1),(3,3,2,1)]⟩,
  ⟨[2,4,5,5],[3,6,7],2,2,[(1,3,2,1),(0,2,0,1),(0,3,1,0),(2,3,2,0),(2,3,2,1),(1,1,2,1),(3,1,1,2)]⟩,
  ⟨[2,4,5,5,5,5],[3,3,3,5,6,6],2,4,[(0,1,0,3),(0,5,0,3),(2,1,4,5),(4,3,5,2),(3,2,5,1),(5,4,4,3),(3,3,5,2),(5,4,3,5),(5,1,0,4),(2,4,4,1),(1,5,5,3),(4,3,2,1)]⟩,
  ⟨[2,4,5,5,5,5],[3,3,5,5,5,5],2,2,[(2,5,2,4),(5,0,4,0),(1,4,4,1),(3,4,1,5),(0,1,0,4),(2,4,4,3),(1,3,3,1),(3,2,3,2),(4,3,5,5),(1,5,0,3),(3,5,5,2),(5,4,5,3)]⟩,
  ⟨[2,4,5,5,5,5,5,5],[3,3,3,3,3,3,6,6,6],2,6,[(5,6,8,1),(3,0,0,8),(3,7,5,6),(3,6,2,0),(7,4,5,3),(1,4,4,3),(3,2,6,2),(4,3,5,8),(6,0,0,8),(2,5,7,6),(7,6,7,1),(6,2,2,7),(5,7,1,6),(4,5,4,7),(7,1,7,3),(4,1,7,8),(1,5,8,4)]⟩,
  ⟨[2,4,5,5,5,5,5,5],[3,3,3,3,3,5,5,5,6],2,8,[(2,1,5,8),(5,4,8,4),(4,3,6,7),(7,3,2,0),(7,0,1,0),(6,7,5,2),(5,6,3,6),(5,2,8,3),(7,3,1,6),(1,4,7,4),(3,6,7,2),(6,4,7,6),(3,0,0,1),(2,6,3,5),(1,4,8,7),(1,5,4,5),(5,7,6,5)]⟩,
  ⟨[2,4,5,5,5,5,5,5,5,5],[3,3,3,3,3,3,3,3,5,5,6,6],1,10,[(9,5,10,2),(9,4,9,11),(8,2,11,7),(7,2,1,6),(0,7,0,1),(5,3,5,4),(3,6,3,8),(3,1,5,10),(8,4,9,7),(6,9,11,3),(9,3,3,10),(5,1,10,5),(0,2,0,1),(3,6,4,8),(9,8,9,2),(7,4,6,9),(4,2,6,7),(7,2,0,11),(4,7,9,11),(8,6,11,8),(8,5,2,8),(5,6,8,4)]⟩,
  ⟨[2,4,5,5,5,5,5,5,5,5],[3,3,3,3,3,3,3,5,5,5,5,5],2,7,[(9,4,10,9),(9,0,0,8),(2,8,7,8),(2,6,7,2),(7,6,4,11),(6,5,6,2),(7,3,1,11),(8,3,9,5),(8,9,8,9),(6,1,6,4),(4,3,10,11),(7,1,10,4),(6,8,7,11),(7,4,9,1),(1,9,10,3),(9,5,0,3),(5,2,8,2),(3,7,9,10),(8,4,5,11),(4,3,5,1),(1,5,3,6),(0,5,0,8)]⟩,
  ⟨[2,4,5,5,5,5,5,5,5,5,5,5],[3,3,3,3,3,3,3,3,3,3,3,5,6,6,6],2,12,[(5,6,1,6),(10,6,7,13),(10,0,13,0),(10,1,8,14),(1,11,5,14),(4,11,5,4),(7,0,13,0),(7,4,9,10),(8,7,13,9),(7,10,0,8),(6,2,7,12),(3,4,4,2),(4,8,2,9),(8,3,2,14),(11,3,3,4),(11,3,11,14),(9,6,6,12),(2,8,12,14),(3,5,11,3),(9,5,1,11),(8,9,13,12),(6,9,13,1),(4,1,5,10),(11,5,11,3),(2,10,14,7),(1,7,8,10),(9,5,6,11)]⟩,
  ⟨[2,4,5,5,6],[3,3,5,5,6],4,4,[(1,3,1,0),(2,3,3,1),(2,4,3,4),(4,3,4,3),(4,2,2,4),(3,0,2,0),(1,0,2,0),(2,1,3,1),(2,1,3,2),(4,3,4,2)]⟩,
  ⟨[2,4,5,7],[3,5,5,5],3,1,[(1,2,3,2),(3,1,1,3),(1,0,1,0),(3,2,2,2),(3,0,0,1),(3,2,3,2),(3,1,2,0),(2,2,3,3)]⟩,
  ⟨[2,4,6],[3,9],2,1,[(1,0,1,0),(2,1,1,1),(2,1,0,1),(2,1,1,1),(2,0,0,1)]⟩,
  ⟨[2,4,6,6],[3,3,6,6],2,2,[(2,3,1,3),(1,3,3,0),(3,1,1,3),(3,0,0,2),(2,1,1,2),(2,3,3,3),(3,2,2,3),(1,0,2,0)]⟩,
  ⟨[2,4,6,6],[3,5,5,5],2,1,[(3,2,0,2),(3,1,1,2),(3,1,2,3),(1,2,2,1),(3,1,2,3),(0,3,3,0),(0,2,3,0),(3,2,3,1)]⟩,
  ⟨[2,4,8],[3,5,6],2,2,[(2,1,1,2),(2,0,1,0),(2,2,0,2),(2,1,2,1),(0,2,1,0),(1,1,2,1)]⟩,
  ⟨[2,5,5],[3,9],1,1,[(0,2,1,0),(2,1,1,0),(1,0,0,1),(1,2,1,1),(2,2,1,1)]⟩
]
private theorem ok_5 : wits_5.all checkWit = true := by decide +kernel

private def wits_6 : List Wit := [
  ⟨[2,5,5,5,5],[3,3,4,6,6],1,3,[(3,3,3,2),(4,1,3,1),(4,2,2,0),(2,0,0,4),(3,4,3,2),(4,0,4,0),(1,3,3,4),(2,1,4,1),(2,3,4,2),(4,2,4,1)]⟩,
  ⟨[2,5,5,5,5],[3,3,5,5,6],1,4,[(4,3,4,1),(4,2,4,3),(3,0,1,0),(4,3,0,2),(1,3,4,3),(4,1,2,3),(4,0,0,1),(2,1,4,2),(2,2,2,3),(2,3,2,3)]⟩,
  ⟨[2,5,5,5,5],[3,4,4,4,7],1,4,[(3,4,1,4),(1,3,3,2),(2,4,1,3),(2,0,1,0),(2,3,2,0),(3,4,4,3),(2,4,4,2),(4,1,4,2),(0,3,0,1),(2,1,3,4)]⟩,
  ⟨[2,5,5,5,5],[3,4,4,5,6],1,4,[(0,2,2,0),(4,2,0,3),(1,3,3,4),(3,3,1,4),(2,1,4,2),(4,2,1,3),(1,4,2,3),(3,2,1,4),(0,4,2,0),(3,4,1,3)]⟩,
  ⟨[2,5,5,5,5],[3,4,5,5,5],1,2,[(2,3,3,4),(3,3,3,3),(4,2,2,1),(2,4,1,3),(4,1,4,2),(2,0,0,4),(4,3,3,1),(4,3,1,4),(1,2,0,2),(0,1,0,4)]⟩,
  ⟨[2,5,5,5,5,5,5],[3,3,3,3,3,5,6,6],1,6,[(3,5,1,5),(3,2,3,5),(1,5,1,5),(2,5,5,4),(3,4,2,6),(0,4,0,7),(6,4,2,7),(1,5,5,6),(6,6,7,7),(6,2,3,7),(1,3,6,1),(2,0,0,7),(2,4,4,0),(6,3,2,3),(4,5,6,4)]⟩,
  ⟨[2,5,5,5,5,5,5],[3,3,3,3,5,5,5,5],1,4,[(6,5,7,6),(3,5,6,7),(3,6,1,6),(6,5,1,6),(1,2,7,4),(1,4,5,4),(4,0,2,0),(2,4,2,4),(5,6,6,5),(0,2,2,0),(2,3,7,3),(3,4,5,3),(3,5,1,5),(6,1,5,7),(4,2,0,3)]⟩,
  ⟨[2,5,5,5,5,5,5],[3,3,4,4,4,4,4,6],1,7,[(2,6,6,1),(5,6,2,1),(5,3,2,5),(3,3,2,5),(1,4,6,7),(1,6,4,7),(5,0,3,0),(2,1,6,4),(3,4,7,5),(2,4,4,3),(5,2,1,0),(4,5,5,3),(6,3,7,2),(6,4,6,4),(2,0,0,3)]⟩,
  ⟨[2,5,5,5,5,5,5],[3,3,4,4,4,4,5,5],1,6,[(5,3,2,6),(5,1,7,6),(3,6,3,2),(4,1,7,1),(4,5,7,5),(2,5,2,4),(6,0,4,0),(6,5,5,4),(0,2,0,4),(6,2,5,2),(4,3,3,7),(4,3,7,1),(4,2,5,3),(3,1,1,6),(2,6,0,3)]⟩,
  ⟨[2,5,5,5,5,5,5],[3,4,4,4,4,4,4,5],1,7,[(4,2,6,5),(2,3,5,2),(1,6,3,2),(2,1,2,7),(2,5,0,7),(5,4,4,3),(0,2,0,6),(5,4,6,4),(5,1,7,3),(4,6,4,5),(5,0,6,0),(3,3,1,1),(4,6,4,3),(3,6,1,5),(3,6,2,1)]⟩,
  ⟨[2,5,5,5,5,5,5,5,5],[3,3,3,3,3,3,3,3,6,6,6],1,8,[(5,4,6,5),(6,5,8,9),(2,6,2,3),(4,3,5,9),(8,3,7,1),(5,8,9,1),(2,3,9,4),(4,8,10,10),(7,2,2,4),(5,3,5,1),(1,4,6,10),(2,0,3,0),(6,2,9,0),(1,5,6,8),(3,7,7,4),(4,8,10,9),(7,8,7,10),(0,6,3,0),(7,6,2,8),(7,1,10,8)]⟩,
  ⟨[2,5,5,5,5,5,5,5,5],[3,3,3,3,3,3,3,5,5,5,6],1,7,[(8,2,6,10),(8,7,1,4),(7,3,8,9),(0,3,0,5),(0,6,0,5),(1,7,1,7),(3,5,9,2),(4,2,9,6),(3,6,8,5),(7,5,8,7),(4,5,9,8),(1,8,1,10),(4,8,3,6),(2,8,3,4),(6,5,10,2),(6,3,0,2),(6,4,8,10),(4,2,10,3),(1,5,7,10),(2,7,4,9)]⟩,
  ⟨[2,5,5,5,5,5,5,5,5],[3,3,4,4,4,4,4,4,4,4,4],1,2,[(3,4,8,4),(4,6,6,8),(5,4,4,9),(4,5,9,9),(6,6,6,8),(6,5,6,10),(3,8,3,1),(8,2,0,3),(0,2,0,5),(3,7,1,10),(8,7,7,1),(1,8,5,7),(0,8,5,0),(3,6,8,10),(5,7,10,4),(2,1,2,7),(1,2,5,2),(2,7,3,7),(3,7,3,4),(4,5,9,6)]⟩,
  ⟨[2,5,5,5,5,5,5,5,5,5,5],[3,3,3,3,3,3,3,3,3,3,5,5,6,6],1,12,[(8,9,6,1),(8,8,11,6),(4,5,11,13),(6,7,0,13),(10,7,5,10),(10,1,9,4),(3,6,13,8),(6,4,13,10),(6,0,10,0),(2,5,2,12),(5,3,12,13),(2,1,9,12),(5,9,1,2),(4,10,7,10),(3,7,8,5),(8,5,1,11),(1,3,4,12),(2,4,7,3),(8,9,11,6),(7,6,8,13),(10,2,9,7),(3,10,5,4),(9,2,3,2),(9,4,3,11),(7,0,10,0)]⟩,
  ⟨[2,5,5,5,5,5,5,5,5,5,5],[3,3,3,3,3,3,3,3,3,5,5,5,5,5],1,9,[(4,9,4,6),(9,6,4,10),(6,3,0,5),(3,7,10,2),(0,3,1,0),(8,7,13,9),(1,8,9,13),(7,1,9,12),(2,5,3,12),(10,2,3,7),(10,10,7,11),(4,6,5,4),(10,5,3,11),(1,5,13,12),(2,10,7,11),(5,8,8,13),(8,7,13,10),(4,2,6,12),(4,3,2,5),(9,2,11,6),(6,0,1,0),(9,8,8,10),(9,5,11,8),(7,4,12,2),(3,6,1,10)]⟩,
  ⟨[2,5,5,5,5,5,5,5,5,5,5,5,5],[3,3,3,3,3,3,3,3,3,3,3,3,3,5,6,6,6],1,14,[(3,2,2,7),(1,2,14,9),(2,12,5,9),(12,4,5,4),(4,3,13,2),(5,8,16,13),(8,10,16,8),(10,11,6,3),(12,1,9,12),(12,6,15,4),(4,6,4,1),(10,0,3,0),(10,11,16,0),(9,11,6,11),(7,4,13,1),(2,4,5,2),(5,11,11,16),(7,6,1,14),(5,9,15,11),(8,9,8,10),(12,7,12,15),(6,3,7,15),(5,7,15,13),(6,2,14,7),(5,8,16,16),(7,1,14,12),(3,8,13,10),(9,3,10,15),(11,0,3,0),(10,9,8,6)]⟩,
  ⟨[2,5,5,5,5,5,5,6],[3,3,4,4,4,4,4,4,4,4],7,1,[(0,2,7,0),(0,3,7,0),(5,2,8,7),(6,1,8,2),(7,6,2,4),(7,7,1,4),(4,7,4,2),(2,5,3,5),(5,3,9,7),(4,5,5,9),(4,3,5,6),(4,1,2,9),(2,3,0,5),(6,4,6,4),(1,6,3,6),(5,1,3,8),(3,1,9,6),(6,2,3,8)]⟩,
  ⟨[2,5,5,5,5,6],[3,3,4,4,4,4,6],5,6,[(5,1,5,2),(1,1,5,2),(4,5,4,6),(4,3,3,4),(0,3,1,0),(2,3,3,0),(2,5,2,6),(2,3,6,1),(1,2,3,2),(1,4,5,3),(2,0,0,1),(4,5,4,5),(3,4,4,6)]⟩,
  ⟨[2,5,5,5,5,6],[3,3,4,4,4,5,5],5,5,[(2,4,1,3),(3,2,0,4),(2,4,4,3),(2,1,1,2),(1,4,1,6),(1,5,6,5),(5,4,3,6),(4,5,3,4),(3,1,2,6),(0,2,0,2),(0,3,2,0),(1,3,5,6),(5,3,4,5)]⟩,
  ⟨[2,5,5,5,5,6],[3,4,4,4,4,4,5],5,6,[(5,2,6,1),(2,3,5,2),(5,1,3,2),(3,4,4,3),(2,4,5,1),(0,1,4,0),(2,4,6,1),(3,0,0,4),(5,2,1,2),(1,3,2,0),(5,4,6,3),(3,1,3,5),(4,1,5,4)]⟩,
  ⟨[2,5,5,5,5,6,6],[3,3,4,4,4,4,4,4,4],5,2,[(5,6,6,7),(3,2,7,0),(6,2,6,7),(3,5,4,2),(6,1,5,1),(1,4,1,3),(1,1,3,3),(2,0,8,0),(6,5,6,4),(1,4,5,3),(4,6,4,1),(2,4,8,5),(2,6,6,5),(3,4,4,8),(0,3,0,8),(3,5,2,7)]⟩,
  ⟨[2,5,5,5,7],[3,4,4,4,4,5],4,5,[(4,2,3,5),(4,2,3,1),(4,1,4,2),(1,0,4,0),(0,3,4,0),(3,4,1,2),(3,4,4,5),(2,3,5,2),(3,1,0,1),(2,1,3,1),(2,1,3,2)]⟩,
  ⟨[2,5,5,6],[3,3,6,6],3,2,[(3,3,2,3),(2,1,3,1),(3,1,2,3),(2,1,0,3),(1,2,3,2),(2,3,2,3),(0,2,0,1),(1,0,1,0)]⟩,
  ⟨[2,5,5,6],[3,4,4,7],3,3,[(1,3,1,2),(2,1,0,2),(3,2,1,3),(0,1,0,3),(2,1,2,3),(3,2,1,3),(1,3,1,2),(2,0,0,3)]⟩,
  ⟨[2,5,5,6],[3,4,5,6],3,3,[(3,1,2,3),(0,2,0,2),(3,3,3,3),(3,1,2,3),(2,2,1,1),(2,1,1,0),(0,1,0,2),(2,1,2,1)]⟩
]
private theorem ok_6 : wits_6.all checkWit = true := by decide +kernel

private def wits_7 : List Wit := [
  ⟨[2,5,5,6],[3,5,5,5],3,1,[(0,3,0,3),(0,2,3,0),(2,3,1,3),(3,2,0,2),(1,1,2,2),(3,1,2,1),(2,1,2,3),(1,2,3,1)]⟩,
  ⟨[2,5,5,6,6],[3,3,4,4,4,6],3,5,[(1,2,2,4),(3,4,0,2),(2,4,3,2),(2,4,1,5),(4,1,1,4),(1,3,2,3),(0,4,5,0),(1,2,4,1),(3,2,3,5),(3,0,5,0),(1,4,4,3)]⟩,
  ⟨[2,5,5,6,6],[3,3,4,4,5,5],3,4,[(3,1,1,2),(2,1,3,5),(2,1,0,5),(2,0,2,0),(3,4,1,4),(0,1,0,2),(4,3,4,3),(3,2,2,3),(4,1,3,1),(4,4,4,5),(4,2,5,5)]⟩,
  ⟨[2,5,5,6,6],[3,4,4,4,4,5],3,5,[(2,3,0,5),(2,1,3,4),(1,4,3,2),(3,0,1,0),(1,1,3,4),(4,2,3,1),(4,1,4,2),(4,3,5,2),(2,0,0,1),(4,2,5,4),(4,3,1,2)]⟩,
  ⟨[2,5,5,6,6,6],[3,3,4,4,4,4,4,4],3,2,[(1,4,6,1),(1,1,7,7),(1,5,7,6),(5,0,0,4),(5,1,7,1),(4,3,5,2),(4,2,5,3),(2,2,3,3),(5,2,5,6),(5,3,0,5),(4,3,4,2),(3,0,0,4),(5,4,1,4),(2,4,3,6)]⟩,
  ⟨[2,5,5,8],[3,4,4,4,5],3,4,[(0,2,0,1),(1,2,0,3),(3,2,3,2),(3,1,4,3),(3,1,1,2),(2,1,2,4),(0,1,1,0),(3,3,2,3),(2,3,1,4)]⟩,
  ⟨[2,5,6,7],[3,4,4,4,5],3,4,[(2,1,1,2),(2,1,3,4),(0,3,0,2),(3,1,4,3),(2,3,1,0),(3,2,1,4),(2,0,2,0),(2,1,3,1),(1,3,3,2)]⟩,
  ⟨[2,5,7],[3,4,7],2,2,[(0,1,0,2),(2,2,2,1),(2,1,2,0),(2,0,0,2),(1,2,1,1),(1,1,1,2)]⟩,
  ⟨[2,5,7],[3,5,6],2,2,[(1,0,0,2),(1,1,2,1),(2,2,1,1),(2,1,2,1),(2,0,0,2),(2,1,0,1)]⟩,
  ⟨[2,5,9],[3,4,4,5],2,3,[(2,1,3,1),(0,2,2,0),(2,1,2,3),(2,2,2,3),(1,2,0,1),(1,2,1,1),(0,1,2,0)]⟩,
  ⟨[2,6,6],[3,4,7],1,2,[(1,2,2,1),(2,1,0,1),(0,2,0,2),(2,1,1,1),(0,1,0,2),(2,2,2,2)]⟩,
  ⟨[2,6,6],[3,5,6],1,2,[(0,1,1,0),(0,2,1,0),(2,1,0,1),(1,2,2,1),(2,2,2,2),(1,2,1,2)]⟩,
  ⟨[2,6,6,6],[3,3,4,4,6],1,4,[(3,2,1,3),(3,1,4,3),(2,2,4,1),(3,2,3,2),(0,3,0,2),(0,1,0,2),(2,1,4,2),(2,3,1,4),(1,3,3,0)]⟩,
  ⟨[2,6,6,6],[3,3,4,5,5],1,3,[(3,2,0,2),(0,3,4,0),(3,1,1,4),(2,0,0,4),(2,1,2,1),(1,2,3,2),(3,2,3,2),(3,2,1,4),(3,1,4,3)]⟩,
  ⟨[2,6,6,6],[3,4,4,4,5],1,4,[(3,2,1,0),(2,3,4,2),(1,3,2,3),(2,0,0,3),(1,3,2,4),(2,1,1,3),(0,3,3,0),(2,1,1,4),(3,2,2,1)]⟩,
  ⟨[2,6,6,6,6],[3,3,4,4,4,4,4],1,2,[(2,3,6,1),(1,4,6,4),(4,3,5,4),(2,4,6,0),(2,1,5,4),(3,4,1,3),(0,4,0,3),(0,2,0,3),(1,3,2,5),(1,3,6,2),(2,4,1,5),(2,3,3,4)]⟩,
  ⟨[2,6,8],[3,4,4,5],2,3,[(1,2,1,3),(1,2,0,1),(0,1,2,0),(1,1,2,1),(0,2,2,0),(1,2,2,3),(2,2,3,1)]⟩,
  ⟨[2,7,7],[3,4,4,5],1,3,[(1,2,1,2),(1,1,1,1),(1,2,1,3),(2,0,0,2),(1,2,3,2),(2,2,3,0),(0,2,2,0)]⟩,
  ⟨[2,10],[3,4,5],1,2,[(1,1,1,2),(0,1,2,0),(1,1,1,0),(1,1,1,1),(0,1,0,2)]⟩,
  ⟨[2,3,3,3,3,3,3,3,3,3,3,6,6,6,6],[4,3,4,5,5,5,5,5,5,5,5,5],11,2,[(3,5,9,11),(6,13,4,11),(5,7,5,9),(9,13,10,4),(13,10,10,7),(5,14,11,5),(4,10,4,10),(10,6,4,7),(12,7,5,0),(11,12,8,6),(11,2,2,3),(12,2,3,6),(0,12,0,8),(14,1,9,8),(8,14,3,5),(14,11,3,8),(9,4,4,1),(8,12,6,3),(14,3,9,7),(9,13,10,1),(1,7,9,0),(2,11,6,2),(4,13,1,10),(13,3,7,11),(8,12,6,5),(0,1,0,8),(6,14,11,7)]⟩,
  ⟨[2,3,3,3,3,3,3,3,3,3,3,6,6,6,6],[4,4,4,4,5,5,5,5,5,5,5,5],11,1,[(12,4,7,11),(10,4,7,2),(3,8,7,4),(13,12,5,8),(1,13,8,10),(2,13,3,5),(0,11,0,10),(14,6,8,3),(11,14,0,1),(13,8,9,4),(7,9,6,9),(12,6,4,8),(10,8,7,9),(9,10,9,2),(0,1,0,10),(14,11,6,1),(4,5,11,2),(14,2,3,11),(7,13,10,9),(6,13,4,3),(5,9,2,6),(1,14,8,0),(12,3,5,4),(11,7,10,6),(12,2,5,11),(14,5,11,6),(3,12,7,5)]⟩,
  ⟨[2,3,3,3,3,3,3,3,3,3,5,5,5,5,5],[4,5,5,5,5,5,5,5,5,5,5],10,1,[(13,2,1,2),(13,14,8,2),(2,10,1,7),(7,1,7,9),(5,6,9,4),(12,6,10,4),(4,9,10,6),(11,9,3,6),(9,12,3,10),(10,13,5,1),(7,5,9,2),(3,12,3,5),(7,2,7,2),(14,13,0,5),(8,0,0,8),(6,11,10,9),(3,10,5,7),(4,11,6,6),(14,12,8,5),(1,11,3,9),(14,8,0,4),(11,4,10,6),(1,3,3,7),(13,0,8,0),(8,12,4,8),(5,14,4,2)]⟩,
  ⟨[2,3,3,3,3,3,3,3,3,6,6,6],[4,5,5,5,5,5,5,5,5],9,1,[(7,8,4,6),(9,10,4,3),(4,5,5,3),(2,8,4,2),(6,3,2,7),(1,10,3,7),(6,11,0,2),(9,5,1,3),(2,9,8,4),(4,1,6,3),(11,10,5,8),(8,3,2,6),(11,9,1,8),(11,10,8,0),(1,3,7,6),(0,10,7,0),(2,11,8,2),(7,4,6,5),(11,5,5,1),(0,6,0,7),(7,10,5,4)]⟩,
  ⟨[2,3,3,3,3,3,3,3,5,5,5,5,5],[4,4,5,5,5,5,5,5,5,5],8,2,[(4,12,9,8),(1,9,4,8),(9,5,1,0),(3,5,6,1),(0,6,0,6),(5,0,6,0),(3,7,1,9),(10,12,7,3),(11,8,7,5),(8,2,2,7),(11,8,5,2),(9,6,8,0),(10,7,3,9),(6,4,6,8),(9,10,4,3),(10,12,9,3),(9,7,1,3),(2,10,7,4),(4,3,9,6),(12,11,5,7),(1,11,5,4),(2,11,2,4),(1,12,8,5)]⟩,
  ⟨[2,3,3,3,3,3,3,3,5,5,5,6],[4,5,5,5,5,5,5,5,5],11,1,[(9,10,4,2),(8,9,0,6),(0,7,0,5),(11,7,1,5),(2,10,4,3),(8,10,5,8),(5,2,3,7),(0,8,5,0),(9,7,0,1),(9,1,6,2),(10,11,2,5),(11,3,2,4),(8,6,6,3),(6,10,3,8),(8,5,3,8),(4,5,8,7),(2,3,7,4),(1,3,7,2),(4,6,8,6),(11,9,4,1),(4,1,7,6)]⟩
]
private theorem ok_7 : wits_7.all checkWit = true := by decide +kernel

private def wits_8 : List Wit := [
  ⟨[2,3,3,3,3,3,3,6,6,6],[4,4,5,5,5,5,5,5],7,2,[(3,1,6,3),(8,3,6,5),(5,1,1,6),(5,7,1,2),(7,4,4,0),(9,3,3,5),(2,8,5,4),(7,9,2,0),(8,9,6,5),(2,4,7,4),(0,4,7,0),(8,2,5,7),(9,5,6,2),(9,0,7,0),(6,7,4,1),(1,6,3,1),(6,8,4,3),(9,8,7,3)]⟩,
  ⟨[2,3,3,3,3,3,5,5,5,5,5],[4,4,4,5,5,5,5,5,5],6,3,[(2,4,6,1),(7,3,4,6),(7,9,7,2),(8,5,8,7),(9,10,8,5),(0,1,2,0),(10,8,5,8),(7,0,0,2),(1,2,1,0),(6,4,6,5),(8,10,4,7),(2,7,6,0),(9,4,5,1),(6,8,3,5),(9,1,2,1),(10,9,8,7),(5,7,4,7),(6,3,3,6),(8,3,4,3),(5,10,4,8)]⟩,
  ⟨[2,3,3,3,3,3,5,5,5,6],[4,4,5,5,5,5,5,5],9,1,[(7,8,4,5),(7,8,6,5),(2,3,0,4),(7,2,4,5),(3,4,4,6),(8,9,2,7),(6,1,7,3),(5,6,7,2),(6,6,3,3),(9,1,3,1),(7,0,0,5),(9,1,1,7),(9,6,3,2),(8,4,4,2),(8,5,6,7),(2,0,5,0),(5,4,2,6),(3,7,6,0)]⟩,
  ⟨[2,3,3,3,3,3,5,6,6],[4,5,5,5,5,5,5],7,1,[(3,6,5,3),(8,4,3,4),(8,1,4,2),(8,5,0,1),(5,7,6,1),(0,2,2,0),(3,6,5,6),(2,5,0,6),(7,3,6,3),(0,8,0,2),(4,1,4,5),(7,8,3,4),(8,7,4,1),(6,4,3,5),(6,2,2,6),(1,6,5,2)]⟩,
  ⟨[2,3,3,3,3,5,5,5,5],[4,5,5,5,5,5,5],5,1,[(4,6,4,5),(0,4,4,0),(5,3,1,5),(0,8,4,0),(5,8,1,6),(1,7,2,6),(2,6,3,2),(8,2,4,2),(1,5,6,5),(7,7,3,6),(8,7,2,6),(3,8,0,1),(1,6,5,2),(4,3,0,5),(7,6,3,3),(6,2,3,4)]⟩,
  ⟨[2,3,3,3,3,6,6,6],[4,3,5,5,5,5,5],5,2,[(5,1,2,5),(5,7,3,4),(7,2,3,6),(4,7,6,4),(5,2,3,5),(1,3,2,0),(6,0,0,5),(6,7,3,6),(7,4,6,1),(3,6,4,0),(6,4,1,4),(0,1,0,5),(3,5,2,4),(6,2,6,5),(6,7,1,3)]⟩,
  ⟨[2,3,3,3,3,6,6,6],[4,4,4,5,5,5,5],5,3,[(7,4,3,4),(7,3,1,5),(1,2,6,4),(1,5,6,2),(6,4,4,0),(2,7,1,4),(6,7,2,5),(5,7,3,2),(6,1,4,2),(3,7,5,5),(6,3,5,1),(6,2,6,1),(0,5,0,6),(4,5,0,3),(6,0,0,6)]⟩,
  ⟨[2,3,3,3,5,5,5,5,5],[4,4,4,4,5,5,5,5],4,4,[(1,8,3,5),(7,2,3,6),(7,6,2,6),(7,1,3,7),(6,7,2,0),(6,5,5,2),(7,8,7,0),(5,4,6,4),(6,5,2,6),(8,3,7,1),(3,5,4,7),(5,1,7,5),(0,6,5,0),(3,4,1,4),(2,4,1,6),(8,0,5,0),(2,8,1,3)]⟩,
  ⟨[2,3,3,3,5,5,5,6],[4,4,4,5,5,5,5],7,3,[(4,7,0,4),(1,4,2,0),(7,1,2,3),(6,3,1,4),(2,3,6,1),(6,5,5,1),(5,4,4,5),(4,2,6,5),(5,6,5,6),(2,5,5,1),(5,3,6,4),(0,1,3,0),(6,4,6,2),(0,7,0,3),(6,7,4,2)]⟩,
  ⟨[2,3,3,3,5,6,6],[4,4,5,5,5,5],5,2,[(2,5,2,1),(6,1,1,4),(6,3,5,4),(3,5,2,4),(6,0,0,3),(0,4,0,3),(2,1,5,1),(4,6,3,5),(3,2,2,5),(6,5,1,0),(4,5,0,4),(4,1,4,5),(6,4,3,3)]⟩,
  ⟨[2,3,3,3,5,6,6,6],[4,4,4,4,4,4,5,5],5,6,[(7,3,2,7),(5,7,6,3),(5,4,3,6),(6,3,4,2),(1,4,1,7),(4,7,5,6),(2,0,5,0),(0,7,5,0),(6,6,2,4),(6,7,2,0),(2,6,1,0),(6,1,4,1),(3,1,4,7),(5,4,3,7),(7,5,3,7),(2,4,5,1)]⟩,
  ⟨[2,3,3,3,5,6,6,6,6],[4,4,4,4,4,4,4,4,4,4],5,1,[(3,6,2,9),(6,0,0,9),(4,6,0,6),(4,8,6,8),(1,3,2,5),(4,8,7,4),(0,7,0,9),(7,5,3,1),(7,4,0,4),(1,2,8,2),(5,8,4,6),(1,8,5,8),(5,6,6,3),(2,4,7,8),(2,6,7,2),(7,5,1,4),(6,8,3,7),(3,7,9,5),(7,8,5,3)]⟩,
  ⟨[2,3,3,5,5,5,5],[4,4,5,5,5,5],3,2,[(0,5,0,2),(5,4,3,5),(6,5,4,5),(2,6,1,4),(6,6,1,1),(5,3,2,3),(1,2,4,5),(1,4,5,3),(3,0,2,0),(6,2,1,5),(4,5,0,4),(4,3,0,3),(1,4,4,3)]⟩,
  ⟨[2,3,3,5,5,6],[4,5,5,5,5],5,1,[(4,3,1,3),(4,5,4,2),(5,1,0,2),(5,3,4,1),(0,1,0,4),(4,2,3,2),(2,3,3,3),(3,1,2,4),(4,5,1,0),(2,3,3,2),(0,4,4,0)]⟩,
  ⟨[2,3,3,6,6,6],[4,3,4,5,5,5],3,3,[(5,5,5,5),(1,5,4,0),(4,1,3,0),(4,3,3,1),(4,0,5,0),(4,5,5,2),(1,3,3,4),(5,2,4,2),(3,2,1,2),(2,4,1,4),(0,5,0,5),(3,4,2,4)]⟩,
  ⟨[2,3,3,6,6,6],[4,4,4,4,5,5],3,4,[(4,5,5,1),(5,5,0,1),(5,0,0,5),(3,4,4,5),(1,5,2,1),(5,2,2,0),(4,4,4,3),(4,1,1,3),(2,0,0,5),(1,3,3,2),(2,3,5,2),(3,4,4,3)]⟩,
  ⟨[2,3,3,6,6,6,6],[4,3,4,4,4,4,4,5],3,7,[(6,4,7,5),(5,4,1,3),(3,6,7,4),(2,3,0,4),(0,5,0,2),(3,5,0,6),(5,4,3,5),(6,6,4,5),(0,2,2,0),(5,6,5,2),(4,3,6,7),(1,4,3,6),(1,5,1,6),(4,1,1,3),(6,2,2,4)]⟩,
  ⟨[2,3,3,6,6,6,6],[4,4,4,4,4,4,4,4],3,1,[(2,4,0,5),(5,4,5,7),(3,6,4,7),(5,3,3,7),(5,6,2,6),(5,1,6,5),(6,5,6,3),(4,3,4,1),(4,6,3,7),(1,2,2,5),(3,4,1,3),(4,0,4,0),(2,6,2,0),(0,6,0,4),(1,5,6,2)]⟩,
  ⟨[2,3,4,4,4,4,4,4,5],[4,3,3,6,6,6,6],8,3,[(5,7,2,4),(3,5,6,5),(6,8,3,6),(1,7,3,4),(2,0,0,6),(6,7,3,4),(1,2,4,0),(5,2,5,4),(6,7,4,2),(4,4,5,1),(1,8,3,0),(4,3,5,1),(4,3,1,5),(2,3,6,5),(5,6,6,2),(8,0,0,6)]⟩,
  ⟨[2,3,4,4,4,4,4,4,5],[4,5,5,5,5,5,5],2,1,[(6,2,1,4),(6,3,3,5),(7,5,6,5),(1,4,2,3),(4,8,4,6),(2,7,1,4),(1,3,2,5),(6,7,1,5),(6,4,4,3),(0,3,0,2),(3,5,0,3),(7,8,4,6),(5,1,3,5),(8,4,2,6),(8,5,0,6),(0,8,2,0)]⟩,
  ⟨[2,3,4,4,4,4,4,5],[4,5,5,5,5,6],7,5,[(0,4,4,0),(4,2,3,0),(2,3,1,0),(6,7,2,1),(2,1,3,4),(1,5,5,3),(2,4,4,1),(5,6,2,2),(4,6,3,1),(3,0,0,4),(5,6,3,2),(5,7,5,2),(1,3,5,4),(3,7,5,1)]⟩,
  ⟨[2,3,4,4,4,4,5],[4,5,5,6,6],6,3,[(2,6,3,1),(2,6,4,3),(0,4,4,0),(4,5,2,0),(0,3,4,0),(5,5,2,2),(2,1,4,3),(2,1,1,3),(4,3,1,2),(3,5,2,0),(4,6,4,1),(1,3,1,4)]⟩,
  ⟨[2,3,4,4,4,5],[4,6,6,6],5,1,[(5,4,3,1),(2,4,2,3),(1,0,0,2),(5,3,2,3),(1,4,3,2),(3,0,0,2),(2,1,0,3),(5,2,1,2),(4,3,3,1),(3,2,0,1)]⟩,
  ⟨[2,3,4,4,5,5,5],[4,3,3,6,6,6],4,3,[(2,6,5,2),(1,2,5,4),(3,2,3,2),(5,4,0,3),(6,5,0,5),(5,3,1,3),(6,5,5,5),(5,1,5,1),(3,1,4,1),(0,4,0,4),(4,2,4,3),(6,0,4,0),(6,3,4,2)]⟩,
  ⟨[2,3,4,4,5,6],[4,5,5,5,5],5,1,[(4,5,4,1),(3,4,2,4),(3,2,3,2),(2,1,3,2),(3,4,4,0),(4,1,0,2),(5,5,4,1),(1,0,3,0),(3,0,3,0),(5,4,1,4),(2,2,3,2)]⟩
]
private theorem ok_8 : wits_8.all checkWit = true := by decide +kernel

private def wits_9 : List Wit := [
  ⟨[2,3,4,5,5,5],[4,5,5,5,5],3,1,[(4,5,2,0),(1,2,2,3),(1,5,4,3),(5,0,4,0),(5,3,1,2),(4,1,2,4),(4,4,0,4),(3,2,1,3),(0,4,0,4),(2,3,3,2),(5,2,1,3)]⟩,
  ⟨[2,3,4,5,5,5,5,5],[4,3,3,3,3,6,6,6],3,5,[(7,2,2,3),(1,2,3,5),(3,1,5,6),(0,4,0,6),(6,5,0,7),(2,5,2,4),(7,4,7,6),(4,2,5,4),(6,0,0,6),(3,4,5,7),(7,1,6,3),(6,3,6,7),(7,5,2,1),(7,6,1,7),(6,5,7,1),(5,4,0,4)]⟩,
  ⟨[2,3,4,5,5,5,5,5,5,5,5,5,5,5],[4,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6],3,13,[(13,8,10,5),(2,8,6,8),(13,10,2,10),(7,10,7,1),(12,7,16,4),(11,5,12,16),(10,11,2,12),(12,4,0,14),(4,0,0,15),(3,1,14,13),(11,0,0,15),(4,4,15,14),(9,8,5,6),(3,6,14,11),(5,12,4,3),(7,5,1,4),(1,4,15,14),(10,8,10,7),(5,10,1,12),(3,9,13,11),(12,6,3,14),(8,7,8,7),(6,9,9,11),(2,6,16,9),(13,9,13,5),(9,2,6,9),(13,1,15,13),(5,6,16,3),(11,13,2,15),(12,11,0,16),(7,2,16,8)]⟩,
  ⟨[2,3,4,5,6],[4,5,5,6],4,3,[(2,1,2,1),(2,0,1,0),(3,4,1,3),(4,1,2,2),(3,0,1,0),(1,4,2,1),(2,4,3,2),(2,3,0,3),(3,3,0,3)]⟩,
  ⟨[2,3,5,5,5],[4,4,6,6],2,2,[(3,4,2,3),(4,2,1,3),(4,1,2,0),(1,2,3,2),(0,4,1,0),(3,4,3,3),(3,2,2,1),(1,3,3,0),(3,0,0,1)]⟩,
  ⟨[2,3,5,5,5],[4,5,5,6],2,3,[(2,4,1,3),(4,2,3,3),(3,4,0,1),(3,3,2,2),(2,4,3,1),(0,3,2,0),(1,3,2,1),(1,0,0,2),(4,1,0,1)]⟩,
  ⟨[2,3,5,5,5,5,5],[4,4,4,4,4,4,6],2,6,[(3,6,2,6),(6,1,6,0),(5,4,1,2),(2,3,5,3),(6,0,0,1),(0,5,1,0),(4,6,2,4),(6,4,1,4),(3,2,5,6),(4,4,4,4),(1,5,3,0),(1,2,6,3),(3,5,5,2),(3,5,5,3)]⟩,
  ⟨[2,3,5,5,5,5,5],[4,4,4,4,4,5,5],2,5,[(4,5,6,2),(5,3,4,2),(3,6,4,2),(6,0,0,5),(0,2,0,5),(1,4,3,6),(2,6,5,1),(3,6,1,4),(1,5,3,6),(3,5,3,4),(2,4,0,1),(4,3,1,3),(1,5,6,6),(6,4,0,2)]⟩,
  ⟨[2,3,5,5,5,5,5,5,5],[4,3,3,3,3,3,3,6,6,6],2,7,[(2,6,7,9),(1,4,5,9),(4,5,9,6),(8,1,4,9),(3,8,4,8),(3,6,8,1),(8,4,2,8),(1,3,4,5),(4,7,6,8),(7,0,7,0),(4,3,5,2),(5,6,3,8),(5,2,9,0),(2,0,0,7),(5,7,3,6),(3,8,2,1),(6,7,7,3),(7,5,8,0),(8,6,9,1)]⟩,
  ⟨[2,3,5,5,5,5,5,5,5],[4,4,4,4,4,4,4,4,4,4],2,1,[(7,5,0,2),(7,3,0,6),(7,4,5,3),(8,5,2,3),(1,3,4,8),(0,3,0,4),(5,0,4,0),(4,2,7,1),(6,6,6,9),(6,7,6,5),(4,3,8,5),(1,2,7,8),(7,8,3,2),(2,4,8,1),(3,6,6,5),(5,1,7,4),(8,8,2,9),(4,5,7,3),(8,6,9,9)]⟩,
  ⟨[2,3,5,5,5,5,5,6],[4,4,4,4,4,4,4,4,4],7,1,[(3,1,7,2),(1,6,5,7),(5,6,3,8),(7,3,4,0),(3,4,7,0),(3,5,3,4),(2,5,4,2),(4,6,5,8),(3,5,3,2),(0,7,6,0),(2,4,6,5),(7,2,1,6),(0,4,0,6),(2,1,2,5),(2,7,1,4),(6,5,3,8),(4,6,8,7)]⟩,
  ⟨[2,3,5,5,5,6],[4,4,4,4,4,6],5,5,[(4,0,0,2),(3,4,4,5),(5,3,1,4),(1,2,2,3),(3,1,3,0),(4,2,5,2),(4,2,4,1),(1,0,2,0),(2,5,3,4),(5,2,1,5),(3,5,3,5),(3,4,0,1)]⟩,
  ⟨[2,3,5,5,5,6],[4,4,4,4,5,5],5,4,[(5,2,4,2),(2,5,4,1),(1,5,2,3),(4,1,3,5),(0,4,5,0),(2,2,4,1),(3,4,5,0),(3,2,1,2),(4,0,0,5),(3,4,0,3),(3,5,3,1),(3,1,5,2)]⟩,
  ⟨[2,3,5,5,5,6,6],[4,4,4,4,4,4,4,4],5,1,[(2,6,3,5),(6,0,0,4),(2,4,4,7),(2,6,4,2),(6,3,6,5),(1,4,6,0),(5,4,2,7),(6,4,6,2),(0,4,4,0),(6,1,3,0),(2,3,3,7),(1,3,6,3),(5,2,5,2),(5,3,7,1),(5,3,1,5)]⟩,
  ⟨[2,3,5,6],[4,6,6],3,1,[(2,2,0,2),(1,0,1,0),(3,2,2,1),(2,0,1,0),(3,3,2,2),(1,3,1,2),(1,2,0,2)]⟩,
  ⟨[2,3,5,6,6],[4,4,4,4,6],3,4,[(3,4,3,1),(4,2,2,4),(1,2,2,0),(3,2,4,3),(3,0,1,0),(1,3,4,0),(1,4,2,4),(4,4,2,3),(0,2,0,1),(2,4,3,1)]⟩,
  ⟨[2,3,5,6,6],[4,4,4,5,5],3,3,[(3,4,2,1),(3,0,3,0),(2,4,4,1),(4,0,0,3),(2,1,4,4),(3,2,0,2),(1,4,2,4),(4,2,1,0),(1,2,4,2),(3,4,3,1)]⟩,
  ⟨[2,3,5,6,6,6],[4,4,4,4,4,4,4],3,1,[(4,3,2,1),(3,5,4,0),(2,5,5,6),(1,3,2,4),(1,5,5,2),(5,4,4,2),(4,0,3,0),(2,4,3,5),(5,0,0,3),(2,2,6,6),(5,2,3,6),(1,4,4,5),(3,4,0,1)]⟩,
  ⟨[2,4,4,4],[4,10],1,1,[(1,3,0,1),(3,3,1,1),(0,2,1,0),(3,2,1,0),(2,2,1,1),(0,1,1,0)]⟩,
  ⟨[2,4,4,4,4],[4,5,9],1,2,[(4,0,0,1),(0,2,0,1),(3,2,1,2),(4,3,2,1),(1,2,2,0),(4,2,2,2),(4,1,0,2),(3,3,1,2)]⟩,
  ⟨[2,4,4,4,4],[4,6,8],1,2,[(4,4,1,1),(3,4,1,2),(3,0,1,0),(2,0,0,1),(1,2,2,0),(3,2,2,2),(2,4,2,1),(1,3,2,0)]⟩,
  ⟨[2,4,4,4,4],[4,7,7],1,1,[(1,4,2,1),(2,2,0,2),(4,3,1,2),(4,0,0,2),(2,4,2,0),(3,1,2,1),(3,3,1,1),(0,2,2,0)]⟩,
  ⟨[2,4,4,4,4,4],[4,5,5,8],1,3,[(3,4,1,2),(4,5,1,3),(1,2,2,3),(3,5,3,2),(5,1,2,3),(3,4,3,0),(0,3,0,1),(2,5,3,1),(2,0,0,1),(2,4,2,0)]⟩,
  ⟨[2,4,4,4,4,4],[4,5,6,7],1,3,[(3,1,3,1),(1,5,3,1),(5,4,2,3),(5,2,1,0),(2,4,2,1),(3,2,0,3),(0,5,2,0),(4,3,2,1),(0,3,2,0),(4,2,3,2)]⟩,
  ⟨[2,4,4,4,4,4],[4,6,6,6],1,1,[(3,2,3,1),(2,4,3,1),(2,4,3,2),(2,5,2,3),(3,1,0,1),(4,0,0,2),(3,5,2,3),(5,5,3,2),(3,0,2,0),(4,1,1,0)]⟩
]
private theorem ok_9 : wits_9.all checkWit = true := by decide +kernel

private def wits_10 : List Wit := [
  ⟨[2,4,4,4,4,4,4],[4,5,5,5,7],1,4,[(2,6,2,1),(3,4,3,1),(1,5,3,4),(2,5,2,3),(3,2,0,1),(6,6,2,2),(0,3,4,0),(2,4,0,3),(3,1,3,4),(5,6,1,2),(4,0,4,0),(5,4,4,1)]⟩,
  ⟨[2,4,4,4,4,4,4],[4,5,5,6,6],1,3,[(0,5,0,2),(2,4,2,1),(6,4,4,1),(3,6,4,1),(4,0,0,2),(5,2,4,3),(1,2,1,3),(6,2,4,2),(1,3,1,3),(4,3,4,0),(6,5,2,4),(5,3,0,3)]⟩,
  ⟨[2,4,4,4,4,4,4,4],[4,3,5,6,6,6],1,3,[(5,4,3,2),(4,2,0,3),(5,6,4,4),(2,1,3,4),(7,3,5,2),(6,5,4,2),(6,2,4,1),(0,4,0,5),(4,7,2,5),(3,2,1,0),(5,1,3,4),(3,6,2,1),(7,7,5,5),(0,3,5,0)]⟩,
  ⟨[2,4,4,4,4,4,4,4],[4,5,5,5,5,6],1,5,[(7,3,5,1),(6,3,2,4),(6,5,0,3),(2,1,2,5),(4,7,4,1),(4,5,0,3),(5,2,3,2),(4,2,3,1),(3,1,5,2),(3,7,4,1),(0,4,4,0),(7,2,1,5),(0,6,0,4),(5,6,2,3)]⟩,
  ⟨[2,4,4,4,4,4,4,4,4],[4,3,3,6,6,6,6],1,3,[(2,0,0,1),(4,3,4,0),(0,3,0,1),(4,5,6,4),(5,8,6,2),(3,2,1,5),(1,7,5,3),(6,5,2,4),(8,7,5,6),(8,6,4,5),(3,6,4,5),(2,1,3,5),(5,7,6,6),(8,6,4,2),(2,4,3,0),(4,7,3,6)]⟩,
  ⟨[2,4,4,4,4,4,4,4,4],[4,3,5,5,5,6,6],1,5,[(0,7,0,2),(7,2,0,6),(8,0,2,0),(4,8,3,4),(1,5,5,3),(5,4,4,2),(2,6,4,6),(8,2,0,4),(7,3,1,6),(6,3,5,6),(3,1,5,3),(4,7,2,1),(4,3,3,1),(2,6,6,6),(5,6,4,5),(8,5,3,2)]⟩,
  ⟨[2,4,4,4,4,4,4,4,4],[4,5,5,5,5,5,5],1,1,[(4,4,5,5),(8,4,2,5),(5,8,5,6),(2,5,6,3),(2,0,4,0),(6,3,4,3),(6,2,4,3),(7,1,2,1),(3,2,0,6),(3,6,0,4),(3,7,6,3),(6,0,4,0),(4,5,5,2),(7,8,6,1),(8,1,2,1),(7,5,2,3)]⟩,
  ⟨[2,4,4,4,4,4,4,4,4,4],[4,3,5,5,5,5,5,6],1,2,[(9,5,3,4),(6,7,3,4),(3,5,4,1),(5,2,6,1),(2,3,0,1),(8,5,3,6),(9,6,7,7),(7,8,5,7),(1,2,2,6),(9,6,4,7),(6,8,7,3),(1,4,2,6),(0,4,5,0),(7,9,3,7),(4,8,5,6),(7,3,5,4),(4,2,0,2),(3,0,5,0)]⟩,
  ⟨[2,4,4,4,4,4,4,4,4,4,4],[4,3,3,3,5,6,6,6,6],1,5,[(2,7,0,7),(4,2,4,7),(4,10,4,6),(5,10,4,8),(6,2,3,4),(5,7,5,2),(8,9,1,7),(7,6,0,2),(3,8,6,8),(9,3,8,1),(10,4,6,7),(6,0,3,0),(0,2,3,0),(3,4,6,6),(1,9,8,5),(3,8,6,1),(6,5,2,4),(8,10,8,7),(1,5,5,8),(7,9,5,7)]⟩,
  ⟨[2,4,4,4,4,4,4,4,4,4,4],[4,3,5,5,5,5,5,5,5],1,2,[(3,8,8,7),(5,3,7,5),(2,7,6,8),(6,4,2,6),(1,4,2,4),(10,0,4,0),(0,4,0,4),(6,1,4,2),(5,7,7,6),(9,7,3,7),(5,4,0,6),(3,8,3,5),(10,5,5,0),(9,3,8,3),(8,9,3,7),(6,2,1,6),(9,7,3,8),(8,2,8,5),(2,10,5,1),(6,10,1,4)]⟩,
  ⟨[2,4,4,4,4,4,4,5,5],[4,3,3,3,5,6,6,6],7,5,[(6,7,4,5),(1,8,2,4),(8,4,2,3),(1,3,7,4),(5,3,6,7),(8,2,3,1),(3,1,7,6),(6,4,6,5),(5,2,1,7),(8,5,0,1),(2,4,3,5),(7,3,4,7),(8,6,0,4),(6,0,0,6),(2,7,5,7),(0,5,0,6),(1,4,6,2)]⟩,
  ⟨[2,4,4,4,4,4,4,6],[4,3,5,5,5,5,5],7,2,[(5,7,2,0),(2,7,3,0),(4,7,3,5),(3,1,5,4),(3,6,5,4),(1,6,6,4),(1,4,6,3),(4,2,3,6),(5,0,1,0),(5,2,6,1),(0,2,0,1),(3,3,4,4),(5,6,2,6),(7,6,5,2),(1,4,3,5)]⟩,
  ⟨[2,4,4,4,4,4,5,5],[4,3,5,5,5,5,5],6,2,[(1,7,4,3),(7,2,6,3),(5,4,5,4),(3,5,1,5),(3,3,5,1),(6,2,2,0),(3,5,1,5),(4,5,4,5),(6,7,3,2),(7,4,4,6),(4,1,6,4),(6,1,3,0),(2,7,2,3),(0,1,0,6),(2,0,0,6)]⟩,
  ⟨[2,4,4,4,4,4,6],[4,3,5,5,5,6],6,5,[(5,6,4,2),(3,5,3,2),(2,4,1,2),(1,3,3,0),(2,6,1,5),(5,0,4,0),(0,1,4,0),(4,6,5,2),(2,3,2,3),(3,5,3,0),(6,4,4,1),(4,1,5,4),(2,1,3,5)]⟩,
  ⟨[2,4,4,4,4,5,5],[4,3,3,6,6,6],5,3,[(2,6,2,4),(0,6,5,0),(1,2,3,4),(1,3,0,3),(6,3,4,5),(2,4,1,2),(5,4,4,1),(3,0,5,0),(5,3,3,4),(1,6,5,0),(2,5,1,3),(4,6,5,2),(1,4,5,4)]⟩,
  ⟨[2,4,4,4,4,5,5],[4,3,5,5,5,6],5,5,[(3,5,5,3),(0,2,3,0),(4,6,4,0),(5,2,1,3),(3,6,4,2),(1,4,5,4),(4,2,0,2),(4,3,5,2),(6,3,3,4),(2,1,2,1),(0,6,3,0),(1,6,2,4),(5,1,5,1)]⟩,
  ⟨[2,4,4,4,4,6],[4,3,5,6,6],5,3,[(1,2,1,0),(5,0,0,4),(3,5,4,3),(4,1,1,2),(5,2,3,4),(1,3,4,2),(3,4,2,2),(5,1,4,0),(0,2,4,0),(3,4,2,3),(2,4,3,1)]⟩,
  ⟨[2,4,4,4,4,6],[4,5,5,5,5],5,1,[(1,2,4,1),(5,2,2,4),(4,3,2,3),(1,5,1,0),(4,1,3,4),(2,4,2,4),(2,5,1,4),(0,3,2,0),(3,1,3,0),(3,4,3,3),(0,5,0,2)]⟩,
  ⟨[2,4,4,4,5,5],[4,3,5,6,6],4,3,[(1,4,2,3),(5,3,2,4),(3,5,1,4),(1,0,0,2),(5,4,3,1),(0,5,2,0),(5,2,0,3),(2,1,4,3),(1,2,4,0),(3,2,4,4),(3,4,2,1)]⟩,
  ⟨[2,4,4,4,5,5],[4,5,5,5,5],4,1,[(2,3,2,2),(2,0,0,2),(0,3,2,0),(2,5,4,0),(1,5,1,4),(3,5,4,0),(2,3,2,4),(1,4,3,1),(4,1,3,3),(1,5,4,3),(4,5,3,1)]⟩,
  ⟨[2,4,4,4,5,5,5,5],[4,3,3,3,3,6,6,6],4,5,[(1,6,1,7),(6,5,3,6),(3,7,6,4),(4,3,6,5),(7,1,2,1),(4,1,5,2),(2,6,7,0),(2,5,0,7),(3,5,4,7),(7,4,2,6),(1,2,7,5),(6,7,6,1),(5,7,4,6),(0,6,0,3),(0,5,0,3),(2,3,7,5)]⟩,
  ⟨[2,4,4,4,5,5,5,5],[4,3,3,3,5,5,5,6],4,7,[(1,7,3,2),(2,7,0,4),(2,3,1,6),(3,7,3,5),(3,1,3,1),(3,5,6,5),(5,6,4,7),(6,5,6,5),(0,1,0,2),(2,5,6,4),(4,6,4,7),(6,5,6,7),(2,1,0,1),(6,4,7,5),(4,7,5,4),(7,0,2,0)]⟩,
  ⟨[2,4,4,4,6],[4,5,5,6],4,3,[(3,1,1,1),(2,1,0,2),(2,4,2,3),(4,3,3,1),(2,4,2,2),(3,0,3,0),(1,3,1,0),(0,2,0,3),(4,1,1,2)]⟩,
  ⟨[2,4,4,5,5],[4,5,5,6],3,3,[(3,4,2,3),(2,4,2,3),(3,4,3,0),(1,0,0,2),(2,1,1,1),(2,4,1,3),(0,3,0,2),(1,2,2,1),(1,4,0,1)]⟩,
  ⟨[2,4,4,5,5,5,5],[4,3,3,3,5,6,6],3,5,[(2,5,2,0),(0,4,0,6),(1,4,5,4),(6,3,3,4),(2,1,5,2),(1,5,1,2),(4,6,6,3),(0,5,0,6),(2,4,0,4),(6,5,6,6),(5,6,6,1),(3,4,3,5),(1,6,1,4),(2,3,4,5)]⟩
]
private theorem ok_10 : wits_10.all checkWit = true := by decide +kernel

private def wits_11 : List Wit := [
  ⟨[2,4,4,5,5,5,5],[4,3,3,5,5,5,5],3,3,[(0,6,0,6),(3,4,6,3),(3,2,3,5),(1,5,0,1),(5,6,2,5),(5,4,1,4),(1,4,4,1),(0,1,0,6),(2,5,2,4),(1,4,6,4),(6,3,5,6),(6,2,5,2),(6,5,0,5),(4,2,4,3)]⟩,
  ⟨[2,4,4,5,5,5,5,5,5],[4,3,3,3,3,3,3,6,6,6],3,1,[(1,6,2,5),(1,4,0,2),(1,5,5,9),(5,5,9,9),(0,1,9,0),(2,6,3,7),(4,7,6,0),(6,8,3,4),(3,8,8,8),(3,3,1,8),(8,4,4,7),(7,8,8,7),(7,2,8,6),(7,5,7,9),(8,2,3,8),(4,6,2,4),(4,2,6,7),(5,6,5,7),(0,7,0,9)]⟩,
  ⟨[2,4,4,5,5,5,5,5,5],[4,3,3,3,3,3,5,5,5,6],3,9,[(1,8,4,9),(8,2,7,2),(1,6,6,9),(6,7,1,0),(7,6,6,7),(1,4,6,3),(5,4,3,8),(5,1,3,4),(0,7,0,8),(5,7,6,8),(2,0,8,0),(4,8,5,2),(6,3,9,1),(8,3,7,9),(5,4,6,5),(2,4,2,8),(8,5,5,4),(2,6,0,7),(7,3,1,7)]⟩,
  ⟨[2,4,4,6],[4,5,7],3,2,[(3,2,1,2),(2,0,0,1),(3,1,0,2),(2,3,0,1),(0,1,1,0),(3,1,2,2),(1,2,1,2)]⟩,
  ⟨[2,4,4,6],[4,6,6],3,1,[(1,2,2,1),(0,2,0,2),(1,3,0,1),(1,2,1,0),(0,3,0,2),(2,3,2,2),(1,3,2,1)]⟩,
  ⟨[2,4,4,6,6],[4,3,5,5,5],3,2,[(3,4,2,0),(4,4,2,4),(0,1,1,0),(3,1,3,0),(1,4,1,4),(2,3,4,3),(3,4,4,2),(4,0,1,0),(2,1,3,4),(2,2,3,3)]⟩,
  ⟨[2,4,5,5],[4,5,7],2,2,[(3,1,2,1),(0,1,1,0),(2,3,2,0),(0,2,0,1),(3,3,2,2),(2,1,2,1),(3,1,1,0)]⟩,
  ⟨[2,4,5,5],[4,6,6],2,1,[(3,1,0,2),(0,2,1,0),(2,3,2,0),(0,1,0,1),(1,3,2,1),(1,3,2,2),(2,3,2,1)]⟩,
  ⟨[2,4,5,5,5,5],[4,3,3,5,5,6],2,5,[(2,1,5,0),(2,3,0,3),(3,5,3,2),(4,4,5,4),(5,5,2,3),(1,3,1,4),(3,5,2,4),(4,1,4,5),(1,0,0,1),(4,5,4,3),(0,3,0,1),(4,2,3,5)]⟩,
  ⟨[2,4,5,5,5,5,5,5],[4,3,3,3,3,3,5,6,6],2,7,[(3,5,6,2),(6,3,2,3),(6,7,1,8),(6,3,4,1),(3,7,1,3),(1,4,5,8),(7,3,4,6),(5,1,6,5),(2,5,8,7),(0,2,0,7),(1,4,0,6),(5,6,2,8),(1,2,0,8),(0,4,0,7),(7,6,3,4),(4,7,8,6),(4,5,7,5)]⟩,
  ⟨[2,4,5,5,5,5,5,5],[4,3,3,3,3,5,5,5,5],2,5,[(6,7,7,4),(4,3,6,7),(3,5,7,2),(4,6,1,7),(7,5,8,7),(2,5,5,2),(1,3,6,8),(7,1,6,4),(4,7,8,1),(3,2,2,0),(4,1,8,3),(5,0,0,5),(0,2,0,5),(7,6,6,1),(6,4,3,6),(3,5,8,0),(1,6,3,4)]⟩,
  ⟨[2,4,5,5,5,5,5,5,5,5],[4,3,3,3,3,3,3,3,3,6,6,6],2,9,[(8,9,1,10),(8,5,8,10),(3,9,0,5),(4,3,4,5),(3,1,11,7),(7,4,10,3),(7,5,3,9),(9,4,10,5),(1,1,11,11),(8,6,1,11),(5,4,8,3),(4,8,8,4),(9,0,2,0),(3,6,0,7),(0,6,0,2),(3,8,4,11),(2,7,9,6),(6,9,2,1),(2,5,6,10),(1,6,11,7),(7,2,10,9),(5,7,9,6)]⟩,
  ⟨[2,4,5,5,5,5,5,5,5,5],[4,3,3,3,3,3,3,3,5,5,5,6],2,11,[(5,4,10,5),(7,1,8,10),(9,4,11,7),(5,2,10,11),(1,9,4,3),(5,7,9,6),(9,2,11,4),(6,3,1,9),(2,1,10,4),(8,8,2,8),(9,3,3,0),(3,1,8,3),(8,7,2,9),(6,5,9,5),(6,4,5,7),(6,0,1,0),(8,7,8,2),(3,8,9,8),(4,5,6,11),(4,7,6,10),(9,6,7,0),(3,0,1,0)]⟩,
  ⟨[2,4,5,5,6],[4,3,5,5,5],4,2,[(0,4,0,3),(4,2,3,4),(3,2,3,2),(1,2,4,1),(3,1,3,1),(0,1,0,3),(2,4,4,2),(3,2,4,1),(1,3,0,4),(3,4,2,0)]⟩,
  ⟨[2,4,6],[4,8],2,1,[(1,1,1,1),(2,2,0,1),(2,0,0,1),(1,2,0,1),(0,1,1,0)]⟩,
  ⟨[2,4,6,6],[4,3,5,6],2,3,[(3,2,3,1),(2,0,1,0),(1,2,3,2),(3,0,0,1),(3,1,3,2),(3,1,0,2),(2,1,0,2),(3,3,2,3)]⟩,
  ⟨[2,4,8],[4,5,5],2,1,[(1,2,1,2),(2,0,1,0),(2,1,2,2),(1,2,0,2),(2,2,0,2),(1,0,1,0)]⟩,
  ⟨[2,5,5],[4,8],1,1,[(2,1,1,0),(2,0,1,0),(1,2,1,1),(0,1,0,1),(2,2,0,1)]⟩,
  ⟨[2,5,5,5,5],[4,3,3,6,6],1,3,[(1,3,3,4),(2,3,4,0),(0,3,0,3),(4,2,2,0),(4,0,3,0),(1,4,3,1),(3,2,4,2),(2,4,4,1),(4,3,4,2),(2,1,4,1)]⟩,
  ⟨[2,5,5,5,5],[4,3,4,5,6],1,4,[(4,1,3,4),(3,4,2,4),(3,4,2,1),(2,1,3,3),(2,3,2,4),(2,4,3,0),(0,3,1,0),(0,4,0,1),(2,3,0,2),(1,2,3,4)]⟩,
  ⟨[2,5,5,5,5],[4,3,5,5,5],1,2,[(2,1,3,2),(4,2,1,3),(3,4,1,4),(3,3,4,4),(0,3,4,0),(1,2,3,3),(0,4,4,0),(2,4,2,0),(4,1,2,3),(3,2,0,1)]⟩,
  ⟨[2,5,5,5,5],[4,4,4,4,6],1,4,[(4,3,2,4),(2,4,2,3),(2,4,3,1),(1,3,2,4),(0,3,1,0),(1,2,2,0),(1,3,4,0),(0,2,0,1),(4,2,3,3),(3,4,1,4)]⟩,
  ⟨[2,5,5,5,5],[4,4,4,5,5],1,3,[(4,4,4,1),(4,0,1,0),(3,4,4,1),(3,0,1,0),(3,1,3,4),(2,1,2,3),(2,3,2,3),(2,4,4,0),(1,2,4,2),(2,3,0,2)]⟩,
  ⟨[2,5,5,5,5,5,5],[4,3,3,3,3,5,5,6],1,7,[(4,3,3,4),(4,6,5,4),(6,4,3,7),(1,2,2,7),(5,2,0,6),(5,0,5,0),(1,6,6,7),(3,6,4,6),(2,5,2,1),(2,4,7,0),(4,0,5,0),(1,5,2,6),(6,3,5,3),(3,2,6,1),(5,3,5,1)]⟩,
  ⟨[2,5,5,5,5,5,5],[4,3,4,4,4,4,4,5],1,7,[(3,0,6,0),(3,5,4,6),(5,1,7,2),(2,1,4,2),(6,4,5,0),(6,0,6,0),(4,2,5,1),(3,4,0,3),(5,2,4,3),(4,2,3,5),(3,5,3,7),(6,2,2,1),(6,5,6,2),(3,1,4,7),(4,6,5,1)]⟩
]
private theorem ok_11 : wits_11.all checkWit = true := by decide +kernel

private def wits_12 : List Wit := [
  ⟨[2,5,5,5,5,5,5],[4,4,4,4,4,4,4,4],1,1,[(6,5,6,5),(5,3,6,4),(3,5,3,2),(2,1,3,1),(1,2,7,1),(6,4,6,4),(4,6,0,2),(1,3,7,3),(0,2,5,0),(2,4,0,7),(4,3,2,6),(6,5,4,2),(3,4,7,4),(2,5,5,3),(6,0,0,5)]⟩,
  ⟨[2,5,5,5,5,5,5,5,5],[4,3,3,3,3,3,3,3,5,6,6],1,8,[(0,1,4,0),(6,4,9,0),(6,4,10,8),(2,7,10,2),(6,3,5,9),(3,2,1,5),(8,5,10,3),(6,2,10,5),(3,5,1,7),(5,2,1,3),(2,8,2,3),(7,8,2,6),(4,1,4,8),(7,3,6,7),(0,4,0,4),(6,1,8,0),(5,7,7,9),(3,8,6,9),(5,4,10,9),(8,7,9,10)]⟩,
  ⟨[2,5,5,5,5,5,5,5,5],[4,3,3,3,3,3,3,5,5,5,5],1,7,[(0,7,0,10),(1,0,10,0),(4,1,10,7),(8,4,7,1),(6,8,3,9),(2,6,4,6),(7,8,0,9),(2,3,2,8),(3,5,5,8),(2,3,5,8),(4,3,9,8),(2,5,5,6),(6,7,10,4),(5,8,3,1),(6,5,6,3),(3,7,9,2),(8,1,7,0),(4,5,8,1),(7,2,4,2),(6,4,9,10)]⟩,
  ⟨[2,5,5,5,5,5,5,5,5,5,5],[4,3,3,3,3,3,3,3,3,3,3,6,6,6],1,11,[(8,9,10,8),(10,8,6,2),(1,9,12,5),(1,5,11,5),(2,10,3,1),(6,5,7,9),(5,9,8,5),(7,2,13,11),(7,3,4,13),(3,0,0,4),(4,9,12,10),(3,2,13,1),(3,6,13,0),(6,7,9,0),(6,10,13,2),(10,3,13,1),(1,2,11,12),(5,7,11,9),(4,10,6,3),(6,8,2,7),(2,4,3,12),(8,4,10,6),(8,5,8,7),(9,4,12,12),(7,0,0,4)]⟩,
  ⟨[2,5,5,5,5,5,5,5,5,5,5],[4,3,3,3,3,3,3,3,3,3,5,5,5,6],1,10,[(9,3,0,8),(9,5,7,8),(6,9,12,7),(7,6,3,5),(10,2,1,12),(8,6,3,4),(8,4,13,11),(1,4,10,2),(7,2,11,1),(7,8,11,3),(9,4,0,2),(8,3,9,13),(2,10,6,11),(5,8,9,4),(0,3,0,13),(5,3,8,13),(7,10,1,6),(0,4,13,0),(6,5,7,4),(4,10,10,11),(1,10,10,12),(6,2,12,5),(5,3,9,13),(1,9,12,2),(7,2,5,6)]⟩,
  ⟨[2,5,5,5,5,6],[4,3,4,4,4,4,5],5,6,[(3,4,5,2),(2,3,2,4),(0,3,5,0),(4,5,6,1),(3,5,4,1),(4,1,5,6),(0,1,5,0),(2,2,4,3),(2,5,4,3),(4,1,0,2),(1,5,3,6),(1,2,2,3),(4,3,0,1)]⟩,
  ⟨[2,5,5,5,5,6],[4,4,4,4,4,4,4],5,1,[(1,5,3,0),(2,5,1,3),(4,2,4,5),(2,1,2,5),(3,4,6,2),(3,2,2,3),(0,5,0,4),(5,2,1,4),(4,1,2,0),(1,3,6,3),(4,3,6,5),(3,1,5,6),(0,4,4,0)]⟩,
  ⟨[2,5,5,5,7],[4,4,4,4,4,4],4,1,[(1,2,4,3),(1,3,5,0),(2,4,1,2),(2,4,3,4),(1,0,2,0),(3,1,5,4),(0,4,0,2),(3,3,5,5),(1,2,2,3),(4,3,0,4),(2,4,3,1)]⟩,
  ⟨[2,5,5,6],[4,3,5,6],3,3,[(1,3,3,2),(1,3,1,0),(1,2,0,2),(0,3,3,0),(1,2,2,1),(2,1,2,3),(2,0,3,0),(2,3,2,1)]⟩,
  ⟨[2,5,5,6],[4,4,4,6],3,3,[(1,3,0,1),(3,1,1,1),(0,2,3,0),(1,3,1,3),(2,1,0,2),(0,3,0,3),(2,1,3,2),(2,2,2,2)]⟩,
  ⟨[2,5,5,6],[4,4,5,5],3,2,[(2,3,3,1),(2,1,3,1),(1,0,2,0),(0,3,0,2),(1,2,1,3),(3,1,2,3),(2,1,0,3),(3,2,0,1)]⟩,
  ⟨[2,5,5,6,6],[4,3,4,4,4,5],3,5,[(4,3,5,0),(2,3,4,2),(1,2,2,4),(2,3,5,4),(1,4,0,1),(1,4,1,3),(0,1,0,2),(4,2,5,3),(1,2,4,3),(4,4,1,3),(0,3,2,0)]⟩,
  ⟨[2,5,5,6,6],[4,4,4,4,4,4],3,1,[(1,0,3,0),(1,2,0,4),(3,4,3,2),(2,1,4,5),(1,4,3,4),(2,3,0,1),(3,0,0,3),(4,4,2,5),(4,1,4,5),(2,4,2,5),(2,3,1,2)]⟩,
  ⟨[2,5,5,8],[4,4,4,4,4],3,1,[(3,1,0,2),(0,3,0,3),(3,2,2,4),(1,3,3,1),(3,2,2,4),(1,2,3,4),(1,2,4,0),(2,0,3,0),(1,3,1,2)]⟩,
  ⟨[2,5,6,7],[4,4,4,4,4],3,1,[(2,2,2,4),(2,1,2,4),(2,0,4,0),(2,3,3,2),(2,3,0,3),(3,1,2,3),(1,3,1,3),(1,0,0,4),(3,1,1,0)]⟩,
  ⟨[2,5,7],[4,4,6],2,2,[(2,1,2,0),(0,1,0,1),(2,2,2,2),(0,1,0,1),(1,2,1,0),(2,1,1,2)]⟩,
  ⟨[2,5,7],[4,5,5],2,1,[(2,0,0,2),(1,1,0,2),(2,1,1,0),(2,2,1,2),(2,1,1,2),(1,0,2,0)]⟩,
  ⟨[2,5,9],[4,4,4,4],2,1,[(1,0,2,0),(2,1,1,2),(2,1,1,3),(0,2,2,0),(1,2,3,0),(2,1,3,3),(2,2,2,0)]⟩,
  ⟨[2,6,6],[4,4,6],1,2,[(2,0,2,0),(2,1,1,1),(2,1,2,1),(2,2,2,0),(1,0,0,2),(2,1,0,1)]⟩,
  ⟨[2,6,6],[4,5,5],1,1,[(2,1,2,2),(1,2,0,1),(1,2,1,2),(2,2,0,1),(1,0,2,0),(2,0,0,2)]⟩,
  ⟨[2,6,6,6],[4,3,4,4,5],1,4,[(3,3,1,3),(2,3,1,2),(2,3,3,1),(1,2,3,2),(1,0,4,0),(3,2,0,2),(0,2,4,0),(2,1,4,2),(1,3,3,0)]⟩,
  ⟨[2,6,6,6],[4,4,4,4,4],1,1,[(3,2,4,2),(2,2,4,4),(1,0,0,2),(2,3,4,3),(1,3,3,1),(3,1,3,2),(0,2,0,2),(3,1,1,0),(2,3,0,3)]⟩,
  ⟨[2,6,8],[4,4,4,4],2,1,[(0,2,1,0),(2,1,2,2),(0,2,1,0),(2,1,3,0),(1,1,3,3),(2,1,0,2),(1,2,3,2)]⟩,
  ⟨[2,7,7],[4,4,4,4],1,1,[(1,2,2,0),(0,1,3,0),(2,1,2,2),(2,2,0,3),(2,1,3,1),(2,0,3,0),(1,2,1,2)]⟩,
  ⟨[2,10],[4,4,4],1,1,[(0,1,0,2),(0,1,2,0),(1,1,1,2),(1,1,0,1),(1,1,2,0)]⟩
]
private theorem ok_12 : wits_12.all checkWit = true := by decide +kernel

private def wits_13 : List Wit := [
  ⟨[2,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6],[5,3,4,5,5,5,5,5,5,5,5,5,5],13,3,[(5,8,11,6),(8,11,9,6),(7,9,12,11),(13,7,9,12),(2,14,6,1),(14,4,2,1),(14,13,8,12),(16,15,8,0),(15,3,3,10),(12,16,7,8),(15,1,0,4),(3,13,9,3),(2,4,1,10),(15,13,8,3),(9,6,12,4),(0,1,0,7),(5,16,5,11),(0,10,7,0),(11,2,6,10),(7,8,11,9),(14,6,2,12),(1,16,4,7),(10,16,5,0),(5,14,6,5),(15,6,4,2),(12,14,8,5),(4,15,2,10),(16,9,4,11),(3,11,9,10),(12,10,7,5)]⟩,
  ⟨[2,3,3,3,3,3,3,3,3,3,3,6,6,6],[5,5,5,5,5,5,5,5,5,5],11,1,[(11,12,9,1),(12,2,1,5),(2,11,8,1),(12,10,4,3),(13,5,6,4),(3,7,0,6),(2,4,8,5),(3,13,6,2),(1,8,2,7),(6,4,3,5),(5,11,6,8),(10,4,3,8),(9,6,7,5),(11,7,6,9),(8,3,2,0),(13,9,4,7),(0,7,9,0),(13,0,0,9),(5,10,4,8),(13,8,0,7),(1,6,7,3),(1,12,3,2),(9,12,4,5),(12,13,9,2)]⟩,
  ⟨[2,3,3,3,3,3,3,3,3,3,5,5,5,6],[5,5,5,5,5,5,5,5,5,5],13,1,[(8,4,4,6),(4,13,6,8),(11,6,3,8),(8,1,6,7),(1,10,9,7),(12,3,0,9),(0,12,5,0),(1,5,9,6),(8,2,7,4),(0,7,0,5),(11,12,3,4),(10,9,2,7),(9,7,5,2),(7,10,2,0),(12,2,5,4),(5,13,3,6),(5,12,3,9),(2,9,5,7),(6,11,8,1),(4,11,4,8),(6,13,3,1),(11,13,8,1),(3,10,9,2),(3,10,0,2)]⟩,
  ⟨[2,3,3,3,3,3,3,3,3,6,6,6],[5,4,5,5,5,5,5,5,5],9,2,[(10,5,8,7),(11,10,6,7),(4,9,6,4),(11,0,4,0),(11,10,8,7),(11,4,8,4),(8,11,3,6),(7,6,3,5),(2,3,5,1),(7,5,7,3),(9,10,6,2),(6,11,0,3),(1,0,4,0),(6,3,0,5),(5,8,3,8),(10,7,7,5),(4,8,6,8),(3,1,0,1),(9,1,1,4),(2,9,2,1),(10,2,2,5)]⟩,
  ⟨[2,3,3,3,3,3,3,3,5,5,5,6],[5,4,5,5,5,5,5,5,5],11,2,[(10,1,8,6),(5,11,6,3),(11,8,2,4),(10,7,5,8),(9,7,1,5),(3,9,7,0),(3,8,3,7),(11,10,2,6),(6,8,3,4),(2,7,1,8),(6,11,4,3),(0,1,6,0),(0,5,0,6),(10,4,5,7),(9,1,0,8),(6,8,4,4),(4,2,5,1),(8,10,2,7),(9,4,7,1),(9,2,8,5),(3,5,3,0)]⟩,
  ⟨[2,3,3,3,3,3,3,3,5,6,6],[5,5,5,5,5,5,5,5],9,1,[(0,10,4,0),(8,10,6,5),(10,9,7,1),(10,4,5,0),(8,1,0,7),(10,3,7,6),(4,6,5,2),(8,9,7,5),(10,2,4,1),(8,5,6,4),(3,1,2,7),(1,4,2,0),(2,9,3,1),(7,3,2,6),(7,6,2,3),(5,7,3,6),(0,8,0,4),(2,5,4,3),(9,6,5,3)]⟩,
  ⟨[2,3,3,3,3,3,3,5,5,5,5],[5,5,5,5,5,5,5,5],7,1,[(8,1,6,5),(10,1,5,3),(3,8,5,3),(9,6,7,6),(4,9,2,7),(4,2,2,4),(2,5,0,2),(5,7,1,0),(6,4,7,4),(5,10,1,2),(3,1,6,3),(10,9,7,5),(8,7,3,0),(10,7,3,1),(6,8,6,4),(3,9,5,6),(0,2,4,0),(0,8,4,0),(9,10,2,7)]⟩,
  ⟨[2,3,3,3,3,3,3,6,6,6],[5,3,5,5,5,5,5,5],7,2,[(8,5,3,5),(8,7,0,2),(8,1,3,2),(6,9,1,3),(3,9,4,7),(9,5,4,3),(9,3,1,4),(2,4,6,5),(4,0,0,5),(8,4,6,0),(8,7,6,0),(0,8,5,0),(6,1,3,7),(2,5,5,4),(7,1,7,2),(9,2,6,4),(9,7,7,6),(6,3,7,1)]⟩,
  ⟨[2,3,3,3,3,3,3,6,6,6],[5,4,4,5,5,5,5,5],7,3,[(6,8,5,1),(8,9,4,7),(4,1,5,6),(0,2,6,0),(9,3,4,7),(4,9,6,4),(6,5,7,1),(5,7,1,2),(9,2,3,6),(1,0,6,0),(4,8,4,5),(1,8,5,0),(7,8,0,1),(3,5,2,7),(6,8,7,5),(7,2,0,3),(7,9,2,3),(9,3,2,4)]⟩,
  ⟨[2,3,3,3,3,3,5,5,5,6],[5,4,4,5,5,5,5,5],9,1,[(8,1,4,0),(7,0,7,0),(2,7,6,4),(9,3,1,6),(3,9,1,3),(9,6,5,3),(5,8,2,7),(9,2,5,6),(3,6,3,6),(8,0,7,0),(8,1,2,0),(4,5,2,5),(6,7,6,3),(4,1,2,4),(7,8,0,4),(6,7,7,3),(5,6,7,5),(4,2,4,5)]⟩,
  ⟨[2,3,3,3,3,3,5,6,6],[5,4,5,5,5,5,5],7,2,[(1,8,4,6),(8,5,3,0),(7,5,3,2),(3,7,5,3),(6,7,1,5),(3,2,5,4),(8,6,0,4),(8,1,6,3),(4,7,2,1),(8,2,5,6),(2,6,6,4),(0,4,1,0),(3,1,3,4),(4,5,2,0),(6,0,1,0),(6,8,6,5)]⟩,
  ⟨[2,3,3,3,3,5,5,5,5],[5,4,5,5,5,5,5],5,2,[(2,7,0,2),(5,2,1,2),(5,8,1,3),(7,5,2,3),(3,4,5,3),(8,0,0,1),(6,1,5,6),(6,8,4,6),(6,6,6,6),(4,7,4,3),(2,0,1,0),(3,8,4,3),(3,7,4,5),(7,1,5,0),(6,4,4,5),(8,1,6,0)]⟩,
  ⟨[2,3,3,3,3,5,5,6],[5,5,5,5,5,5],7,1,[(6,5,1,4),(7,6,3,1),(7,5,0,1),(0,1,2,0),(2,5,5,2),(1,3,3,2),(3,2,2,4),(6,2,5,4),(3,4,3,4),(5,4,4,5),(7,6,5,0),(1,6,3,0),(4,7,5,3),(0,5,2,0)]⟩,
  ⟨[2,3,3,3,3,6,6,6],[5,3,4,5,5,5,5],5,3,[(6,1,0,2),(4,3,5,0),(3,6,4,5),(6,5,2,5),(1,7,2,4),(5,7,6,2),(7,5,5,3),(4,6,0,6),(0,3,4,0),(2,5,3,6),(2,7,1,3),(0,1,0,4),(6,2,6,1),(4,7,6,5),(6,7,4,1)]⟩,
  ⟨[2,3,3,3,3,6,6,6],[5,4,4,4,5,5,5],5,4,[(7,1,1,5),(1,4,6,5),(7,3,4,5),(0,6,6,0),(6,4,5,0),(4,0,6,0),(3,5,4,3),(7,5,4,2),(2,1,6,1),(3,6,3,5),(7,5,2,1),(6,7,0,2),(2,6,6,3),(2,5,1,3),(6,7,2,0)]⟩,
  ⟨[2,3,3,3,5,5,5,6],[5,4,4,4,5,5,5],7,4,[(4,6,5,2),(1,6,5,2),(1,4,6,5),(7,5,6,4),(5,3,4,1),(1,7,2,6),(2,4,3,0),(2,0,0,1),(5,6,6,5),(6,5,5,3),(6,4,3,6),(7,4,2,0),(3,0,1,0),(7,3,4,0),(2,5,1,3)]⟩,
  ⟨[2,3,3,3,5,6,6],[5,4,4,5,5,5],5,3,[(5,4,3,1),(2,4,2,3),(5,2,5,3),(1,6,2,0),(3,5,1,4),(4,6,5,2),(1,2,5,2),(3,6,0,1),(4,6,4,1),(6,1,0,5),(0,3,4,0),(5,4,4,5),(0,6,0,4)]⟩,
  ⟨[2,3,3,3,5,6,6,6],[5,4,4,4,4,4,4,5],5,7,[(4,6,7,6),(4,5,4,5),(2,6,6,2),(0,7,2,0),(1,7,5,1),(0,6,2,0),(6,3,4,1),(6,5,7,4),(4,7,6,5),(2,7,2,0),(1,5,3,5),(6,7,0,1),(7,2,0,6),(4,5,7,3),(4,3,4,3),(3,1,3,1)]⟩,
  ⟨[2,3,3,3,5,6,6,6,6],[5,3,4,4,4,4,4,4,4,4],5,1,[(7,8,5,4),(2,8,8,7),(4,1,4,2),(4,6,6,9),(8,7,8,0),(4,7,8,4),(4,2,6,8),(2,3,6,7),(1,8,0,4),(3,7,5,7),(8,6,5,3),(5,6,2,9),(5,4,9,2),(8,7,7,3),(3,6,5,6),(0,7,3,0),(6,0,3,0),(5,5,9,1),(6,1,0,2)]⟩,
  ⟨[2,3,3,5,5,5,5],[5,4,4,5,5,5],3,3,[(4,0,2,0),(0,6,0,2),(5,6,0,2),(6,3,4,5),(1,3,4,3),(3,2,5,3),(5,4,2,1),(5,6,0,5),(4,5,5,4),(2,1,1,3),(1,5,4,1),(4,6,4,0),(2,4,1,5)]⟩,
  ⟨[2,3,3,5,5,6],[5,4,5,5,5],5,2,[(3,5,3,2),(3,1,3,0),(0,4,1,0),(5,2,1,4),(0,2,0,1),(4,3,0,3),(4,5,3,4),(3,4,4,2),(5,4,2,1),(2,1,0,4),(3,1,4,3)]⟩,
  ⟨[2,3,3,6,6],[5,5,5,5],3,1,[(3,4,2,3),(3,4,3,0),(4,2,1,2),(3,4,1,2),(4,0,3,0),(0,1,0,3),(1,4,2,3),(3,2,1,0),(1,2,2,0)]⟩,
  ⟨[2,3,3,6,6,6],[5,3,4,4,5,5],3,4,[(1,4,5,2),(1,4,3,5),(0,4,5,0),(1,5,3,2),(2,3,0,4),(2,4,4,5),(4,5,0,3),(3,5,1,2),(5,3,1,0),(0,2,0,5),(5,5,1,3),(4,3,2,4)]⟩,
  ⟨[2,3,3,6,6,6],[5,4,4,4,4,5],3,5,[(0,4,0,4),(3,4,0,1),(4,5,1,3),(4,3,5,2),(4,2,5,4),(1,5,0,3),(3,2,5,1),(2,5,1,4),(0,5,4,0),(5,4,3,2),(1,3,0,2),(5,1,2,3)]⟩,
  ⟨[2,3,3,6,6,6,6],[5,3,4,4,4,4,4,4],3,2,[(6,3,2,0),(0,5,0,1),(5,4,6,7),(3,6,3,2),(4,4,7,6),(4,6,4,6),(4,6,3,4),(5,2,5,7),(0,1,1,0),(2,3,5,3),(6,5,0,4),(2,4,3,7),(1,5,5,1),(1,3,5,0),(6,5,4,6)]⟩
]
private theorem ok_13 : wits_13.all checkWit = true := by decide +kernel

private def wits_14 : List Wit := [
  ⟨[2,3,4,4,4,4,4,4,4,5],[5,3,3,3,6,6,6,6],2,4,[(3,3,7,7),(9,3,7,5),(9,7,6,5),(5,1,6,0),(6,9,7,1),(6,4,4,1),(5,8,0,3),(8,7,0,5),(0,1,2,0),(0,7,2,0),(6,5,3,4),(4,2,6,4),(4,9,1,5),(8,6,3,7),(4,9,5,6),(5,2,4,6),(3,8,7,5),(1,7,2,6)]⟩,
  ⟨[2,3,4,4,4,4,4,5],[5,5,5,5,5,5],7,1,[(1,5,3,5),(1,4,3,4),(6,7,5,1),(2,4,2,0),(3,5,2,3),(3,7,0,1),(2,5,4,5),(3,6,1,2),(5,4,2,4),(3,0,0,3),(1,6,4,5),(4,0,0,3),(2,7,0,5),(6,2,2,4)]⟩,
  ⟨[2,3,4,4,4,4,5],[5,3,6,6,6],6,2,[(3,5,4,4),(3,0,0,3),(2,3,4,3),(6,4,0,1),(6,1,0,2),(2,6,1,2),(4,2,3,1),(4,5,4,3),(5,1,3,2),(1,0,3,0),(5,2,2,4),(3,4,4,0)]⟩,
  ⟨[2,3,4,4,4,4,5],[5,5,5,5,6],6,4,[(6,1,3,1),(5,3,2,1),(4,5,0,2),(1,2,2,1),(6,4,4,3),(3,2,1,0),(6,5,4,1),(3,1,2,3),(4,2,2,4),(3,0,3,0),(5,2,0,4),(0,4,0,3)]⟩,
  ⟨[2,3,4,4,4,5],[5,5,6,6],5,2,[(2,5,0,2),(2,3,3,1),(0,4,3,0),(0,5,0,3),(2,4,3,2),(3,2,0,1),(3,4,1,0),(5,1,2,3),(3,1,1,3),(4,1,2,1)]⟩,
  ⟨[2,3,4,4,4,5,5,5],[5,3,3,3,6,6,6],5,4,[(4,1,5,3),(1,7,5,4),(2,3,6,5),(4,6,2,3),(6,2,1,5),(3,0,0,6),(5,2,1,0),(5,7,0,4),(0,7,6,0),(5,6,4,1),(6,7,2,5),(4,7,6,2),(6,1,4,3),(3,4,5,6),(3,2,6,0)]⟩,
  ⟨[2,3,4,4,5,5,5,5,5],[5,3,3,3,3,3,6,6,6],4,6,[(5,1,6,1),(4,7,0,6),(3,7,0,8),(8,5,8,4),(8,2,4,5),(5,7,8,6),(7,6,8,7),(6,1,7,1),(2,6,2,3),(3,6,8,3),(8,0,0,7),(3,8,5,0),(1,4,6,7),(3,2,5,3),(6,5,1,2),(2,5,2,4),(7,8,8,7),(4,0,0,7)]⟩,
  ⟨[2,3,4,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,6,6,6],3,8,[(7,1,9,10),(7,3,8,10),(4,2,8,7),(2,8,6,7),(8,4,7,3),(4,9,4,2),(4,3,2,8),(5,2,5,6),(2,7,8,5),(7,6,9,0),(8,5,6,1),(8,6,10,3),(1,6,10,0),(5,7,5,0),(6,4,4,3),(0,5,0,9),(9,8,1,10),(9,6,4,9),(9,5,1,9),(0,1,0,9),(9,3,10,2)]⟩,
  ⟨[2,3,4,5,6],[5,3,6,6],4,2,[(4,3,0,2),(4,1,0,1),(2,3,3,3),(2,4,3,2),(3,1,2,0),(4,2,1,3),(1,2,2,1),(3,0,0,3),(3,0,0,3)]⟩,
  ⟨[2,3,4,5,6],[5,5,5,5],4,1,[(3,4,3,1),(3,2,2,1),(4,2,3,0),(1,4,3,0),(3,0,2,0),(0,2,0,2),(3,1,0,2),(4,2,1,3),(3,1,2,3)]⟩,
  ⟨[2,3,5,5,5],[5,3,6,6],2,2,[(3,3,1,3),(2,1,3,0),(2,4,3,2),(1,3,0,1),(4,4,2,2),(0,4,3,0),(3,1,1,3),(0,3,0,3),(4,2,0,2)]⟩,
  ⟨[2,3,5,5,5],[5,4,5,6],2,3,[(1,3,3,0),(3,4,3,1),(2,4,1,2),(4,2,1,3),(3,0,0,2),(3,4,0,1),(3,1,2,0),(2,1,3,2),(4,0,2,0)]⟩,
  ⟨[2,3,5,5,5],[5,5,5,5],2,1,[(3,4,3,3),(3,4,2,0),(1,2,0,1),(0,1,0,2),(1,4,2,1),(4,2,0,3),(2,4,3,1),(3,3,3,2),(3,0,2,0)]⟩,
  ⟨[2,3,5,5,5,5,5],[5,3,4,4,4,4,6],2,6,[(5,6,1,3),(6,4,4,1),(1,4,6,5),(6,0,4,0),(4,3,4,6),(1,2,6,3),(4,5,1,0),(5,3,2,5),(4,3,5,0),(3,0,0,4),(3,2,2,6),(5,6,0,2),(5,1,5,3),(2,6,2,3)]⟩,
  ⟨[2,3,5,5,5,5,5],[5,4,4,4,4,4,5],2,6,[(3,6,5,0),(5,1,1,5),(6,5,5,3),(0,3,0,2),(1,3,5,4),(2,4,4,6),(4,0,2,0),(2,3,3,4),(4,1,4,1),(6,3,3,2),(2,5,6,3),(5,6,0,1),(5,4,6,0),(4,6,2,1)]⟩,
  ⟨[2,3,5,5,5,5,5,5,5],[5,3,4,4,4,4,4,4,4,4],2,2,[(3,4,8,0),(4,6,0,3),(3,8,9,6),(7,6,3,7),(2,7,2,7),(5,6,7,9),(7,1,6,4),(5,3,9,8),(6,8,5,9),(7,3,3,6),(0,4,5,0),(5,2,4,7),(1,5,4,1),(7,2,2,4),(8,4,8,5),(5,8,1,8),(6,0,5,0),(4,3,0,3),(1,8,1,6)]⟩,
  ⟨[2,3,5,5,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,3,3,6,6,6],2,10,[(9,5,9,0),(10,5,0,2),(1,10,11,2),(3,10,0,12),(8,7,4,12),(6,7,7,8),(6,8,1,8),(7,2,7,10),(4,7,4,10),(3,5,3,6),(8,10,1,12),(1,5,3,2),(7,8,8,12),(3,4,12,6),(6,2,7,5),(5,4,9,6),(4,8,12,4),(4,9,9,10),(3,1,11,3),(9,0,11,0),(6,9,11,5),(6,10,1,11),(3,0,11,0),(2,9,5,10)]⟩,
  ⟨[2,3,5,5,5,5,5,6],[5,3,4,4,4,4,4,4,4],7,2,[(7,6,5,3),(7,3,3,2),(3,5,6,7),(6,2,8,3),(1,4,8,4),(1,0,0,4),(4,5,1,0),(5,2,1,7),(6,4,6,0),(4,5,4,6),(7,2,7,5),(5,0,4,0),(2,4,1,8),(3,2,5,3),(6,1,8,0),(7,3,2,7),(6,3,5,6)]⟩,
  ⟨[2,3,5,5,5,6],[5,3,4,4,4,6],5,5,[(5,3,1,5),(2,3,5,4),(5,0,0,5),(2,3,1,2),(1,4,3,2),(4,3,4,3),(3,4,2,3),(2,5,1,4),(4,1,0,3),(4,5,4,0),(2,0,0,5),(2,1,0,2)]⟩,
  ⟨[2,3,5,5,5,6],[5,4,4,4,4,5],5,5,[(1,5,4,5),(5,4,1,0),(3,2,2,1),(2,5,5,1),(2,3,3,0),(4,1,3,4),(3,4,2,4),(2,1,3,5),(4,0,2,0),(2,0,0,2),(4,3,1,3),(5,3,0,4)]⟩,
  ⟨[2,3,5,5,5,6,6],[5,3,4,4,4,4,4,4],5,2,[(4,6,4,1),(6,1,4,5),(6,2,3,0),(2,3,6,0),(3,5,7,6),(6,3,5,1),(2,5,2,3),(2,5,7,2),(3,0,5,0),(1,6,4,0),(6,4,3,4),(4,5,6,3),(4,3,7,1),(0,1,0,5),(2,4,6,7)]⟩,
  ⟨[2,3,5,6],[5,5,6],3,2,[(1,3,2,1),(2,1,2,0),(1,3,1,0),(2,2,0,1),(0,3,2,0),(2,0,0,2),(3,2,1,1)]⟩,
  ⟨[2,3,5,6,6],[5,3,4,4,6],3,4,[(4,1,2,0),(4,2,1,0),(4,3,1,4),(2,3,3,4),(4,1,2,0),(0,4,4,0),(2,0,4,0),(4,1,2,2),(2,3,3,3),(2,3,3,1)]⟩,
  ⟨[2,3,5,6,6],[5,4,4,4,5],3,4,[(2,4,4,0),(3,4,0,2),(0,2,3,0),(2,4,3,2),(4,2,1,2),(1,0,3,0),(4,1,3,1),(4,3,4,2),(3,2,4,1),(3,1,0,1)]⟩,
  ⟨[2,3,5,6,6,6],[5,3,4,4,4,4,4],3,2,[(0,2,3,0),(4,4,0,6),(2,3,2,1),(5,4,3,6),(3,2,5,2),(5,3,1,4),(0,4,0,3),(1,4,6,4),(5,4,4,0),(2,5,5,0),(1,3,5,4),(5,2,1,3),(5,1,5,6)]⟩
]
private theorem ok_14 : wits_14.all checkWit = true := by decide +kernel

private def wits_15 : List Wit := [
  ⟨[2,4,4,4],[5,9],1,1,[(3,3,1,1),(0,2,0,1),(2,1,1,0),(3,1,1,0),(3,2,0,1),(2,0,0,1)]⟩,
  ⟨[2,4,4,4,4],[5,5,8],1,2,[(4,1,2,1),(1,3,1,2),(4,0,2,0),(3,4,1,2),(2,3,0,1),(2,0,2,0),(2,3,0,1),(2,4,2,0)]⟩,
  ⟨[2,4,4,4,4],[5,6,7],1,2,[(0,3,0,1),(2,0,0,1),(4,3,1,2),(1,4,1,2),(2,1,2,1),(3,2,2,0),(2,3,0,0),(4,4,2,1)]⟩,
  ⟨[2,4,4,4,4,4],[5,5,5,7],1,3,[(5,2,0,1),(4,3,2,0),(3,2,3,1),(2,5,1,3),(1,5,2,3),(1,4,2,3),(5,4,2,0),(3,0,1,0),(2,0,0,1),(4,3,3,2)]⟩,
  ⟨[2,4,4,4,4,4],[5,5,6,6],1,2,[(3,5,3,0),(2,4,1,3),(5,2,0,1),(2,5,3,3),(2,4,0,3),(4,0,0,2),(3,5,1,3),(1,4,1,2),(3,0,2,0),(1,3,2,1)]⟩,
  ⟨[2,4,4,4,4,4,4],[5,3,6,6,6],1,2,[(6,3,1,4),(1,6,4,2),(0,5,0,2),(3,4,3,1),(5,1,4,2),(2,5,3,0),(5,4,3,4),(3,2,3,4),(0,6,2,0),(4,2,0,4),(4,6,1,0),(2,3,3,3)]⟩,
  ⟨[2,4,4,4,4,4,4],[5,5,5,5,6],1,4,[(4,3,3,3),(6,3,2,0),(5,2,2,0),(2,4,1,3),(0,6,0,4),(3,4,2,3),(2,6,1,2),(5,1,4,1),(5,0,0,4),(6,1,4,1),(2,3,0,3),(4,5,1,2)]⟩,
  ⟨[2,4,4,4,4,4,4,4],[5,3,5,5,6,6],1,4,[(4,7,3,5),(3,4,2,3),(7,1,4,3),(6,7,2,5),(2,6,5,0),(5,3,2,1),(5,6,2,5),(2,3,3,0),(4,7,4,2),(0,5,1,0),(3,0,1,0),(5,6,5,0),(2,1,4,3),(4,2,5,4)]⟩,
  ⟨[2,4,4,4,4,4,4,4],[5,5,5,5,5,5],1,1,[(2,7,4,3),(2,4,5,0),(6,2,0,4),(0,7,2,0),(5,1,5,1),(7,4,0,3),(3,1,1,5),(0,6,2,0),(3,4,5,4),(5,6,3,2),(2,5,5,3),(7,3,4,2),(3,5,2,1),(4,6,4,3)]⟩,
  ⟨[2,4,4,4,4,4,4,4,4],[5,3,3,5,6,6,6],1,4,[(3,6,2,3),(1,4,3,4),(4,5,6,5),(6,2,5,6),(1,3,4,3),(0,5,1,0),(7,0,0,1),(7,6,2,6),(8,4,4,6),(7,5,6,1),(2,6,5,3),(5,8,5,0),(2,8,5,6),(3,8,0,4),(4,2,5,3),(3,7,2,0)]⟩,
  ⟨[2,4,4,4,4,4,4,4,4],[5,3,5,5,5,5,6],1,6,[(8,4,2,4),(5,8,5,2),(5,5,2,2),(5,4,2,5),(2,6,4,1),(3,2,1,0),(7,6,4,3),(1,7,0,6),(8,2,3,4),(1,3,0,6),(2,0,0,3),(6,3,5,1),(4,3,6,5),(4,7,6,4),(8,6,3,5),(7,0,3,0)]⟩,
  ⟨[2,4,4,4,4,4,4,4,4,4],[5,3,3,3,6,6,6,6],1,4,[(4,8,2,7),(2,9,6,7),(7,0,6,0),(2,6,6,5),(8,7,0,5),(8,3,0,2),(6,5,4,6),(0,9,6,0),(2,5,7,3),(9,8,7,5),(1,5,7,4),(4,3,2,1),(2,7,3,5),(1,4,7,4),(6,3,5,1),(4,6,4,1),(7,5,6,3),(3,9,5,0)]⟩,
  ⟨[2,4,4,4,4,4,4,4,4,4],[5,3,5,5,5,5,5,5],1,2,[(7,0,0,3),(3,4,0,2),(4,2,3,6),(8,2,1,5),(5,8,4,7),(6,8,5,7),(1,3,6,2),(3,6,4,0),(9,7,7,3),(8,9,1,4),(3,5,4,6),(5,2,5,6),(7,5,5,7),(9,2,3,1),(6,7,0,5),(0,4,0,3),(6,9,4,7),(1,4,2,6)]⟩,
  ⟨[2,4,4,4,4,4,5,5],[5,3,3,3,6,6,6],6,4,[(2,3,5,1),(4,3,6,1),(1,0,0,6),(2,4,1,2),(5,1,4,3),(6,4,6,5),(2,6,5,4),(3,7,0,5),(5,2,4,2),(0,7,0,6),(3,7,6,0),(6,1,4,6),(5,7,3,5),(5,4,2,5),(7,1,0,3)]⟩,
  ⟨[2,4,4,4,4,4,6],[5,3,5,5,5,5],6,2,[(5,1,0,4),(4,0,0,4),(0,5,0,4),(1,5,4,5),(6,3,5,3),(2,3,1,2),(3,6,3,2),(4,5,5,4),(6,1,5,3),(6,2,2,3),(2,4,0,1),(3,4,5,1),(2,1,0,3)]⟩,
  ⟨[2,4,4,4,4,5,5],[5,3,3,5,6,6],5,4,[(5,2,3,5),(4,1,5,0),(6,3,4,0),(3,6,1,3),(5,3,3,4),(4,0,2,0),(6,0,2,0),(3,1,0,1),(2,2,5,5),(6,4,2,3),(1,5,4,5),(4,2,3,5),(6,1,1,4)]⟩,
  ⟨[2,4,4,4,4,5,5],[5,3,5,5,5,5],5,2,[(6,5,5,2),(4,6,4,2),(4,5,4,2),(0,6,1,0),(2,3,3,0),(1,3,5,3),(1,4,4,5),(2,2,3,3),(2,1,3,0),(1,6,0,4),(3,0,0,1),(6,3,1,5),(5,4,4,5)]⟩,
  ⟨[2,4,4,4,4,5,5,5,5],[5,3,3,3,3,3,6,6,6],5,6,[(1,6,3,4),(1,8,6,3),(7,6,7,0),(4,5,5,7),(7,2,8,7),(8,6,2,3),(8,5,6,5),(8,0,2,0),(1,2,6,1),(3,1,4,1),(7,7,8,8),(7,4,0,8),(2,5,6,7),(2,3,8,1),(3,4,8,7),(6,3,7,4),(0,6,0,2),(4,8,5,0)]⟩,
  ⟨[2,4,4,4,4,6],[5,3,5,5,6],5,4,[(4,5,4,1),(3,5,0,2),(1,2,3,0),(1,2,3,3),(1,4,3,4),(0,5,4,0),(3,5,2,1),(1,0,0,4),(4,3,2,1),(4,2,2,3),(3,2,0,2)]⟩,
  ⟨[2,4,4,4,5,5],[5,3,5,5,6],4,4,[(4,2,4,2),(5,1,2,0),(4,3,1,4),(2,5,0,3),(5,2,0,4),(0,5,0,3),(2,3,3,2),(1,3,3,1),(0,1,3,0),(3,5,4,2),(1,4,2,1)]⟩,
  ⟨[2,4,4,4,5,5,5,5],[5,3,3,3,3,5,6,6],4,6,[(0,6,3,0),(3,1,5,0),(6,1,2,7),(6,5,4,2),(6,3,3,4),(5,3,5,4),(6,5,0,7),(4,7,7,6),(7,4,6,1),(5,1,0,2),(2,7,5,6),(1,2,5,7),(3,0,3,0),(2,7,1,6),(5,7,7,5),(2,4,7,1)]⟩,
  ⟨[2,4,4,4,5,5,5,5],[5,3,3,3,5,5,5,5],4,4,[(3,1,0,6),(0,1,0,7),(2,0,0,7),(7,1,6,1),(7,6,1,2),(5,4,6,5),(4,7,6,4),(6,2,3,2),(3,5,5,6),(3,4,4,5),(2,5,3,7),(6,5,3,5),(3,7,0,4),(1,6,7,1),(7,2,0,2),(6,5,7,5)]⟩,
  ⟨[2,4,4,4,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,6,6,6],4,8,[(3,0,7,0),(9,5,9,0),(4,2,9,1),(9,7,3,8),(1,2,10,9),(5,3,10,7),(5,0,0,7),(6,9,0,3),(7,6,3,5),(6,8,5,4),(2,7,1,2),(7,4,1,8),(3,1,6,10),(6,3,6,0),(1,6,4,6),(9,8,10,9),(8,7,5,2),(5,9,8,10),(1,8,9,4),(4,5,9,8),(8,2,2,10)]⟩,
  ⟨[2,4,4,4,6],[5,3,6,6],4,2,[(0,4,3,0),(1,4,2,3),(2,0,3,0),(2,1,2,1),(4,3,3,2),(3,1,1,0),(3,2,1,3),(3,2,2,0),(1,4,3,0)]⟩,
  ⟨[2,4,4,4,6],[5,5,5,5],4,1,[(0,1,0,2),(2,3,2,1),(3,4,1,3),(1,1,0,2),(3,2,0,3),(2,4,3,1),(3,1,0,2),(4,4,3,3),(2,0,0,2)]⟩
]
private theorem ok_15 : wits_15.all checkWit = true := by decide +kernel

private def wits_16 : List Wit := [
  ⟨[2,4,4,5,5],[5,3,6,6],3,2,[(4,1,1,2),(2,3,2,0),(0,1,3,0),(4,3,2,3),(2,0,3,0),(2,1,2,0),(1,4,3,1),(4,4,3,1),(2,3,0,3)]⟩,
  ⟨[2,4,4,5,5],[5,5,5,5],3,1,[(4,3,3,1),(3,1,0,1),(4,3,0,3),(1,2,3,2),(0,2,2,0),(1,4,3,1),(2,4,2,3),(2,4,2,0),(1,0,0,2)]⟩,
  ⟨[2,4,4,5,5,5,5],[5,3,3,3,5,5,6],3,6,[(3,2,1,6),(6,1,4,6),(1,6,3,5),(1,3,5,6),(2,6,6,3),(4,2,1,4),(5,4,2,5),(0,5,2,0),(4,5,4,0),(6,5,0,4),(4,0,0,2),(6,5,0,5),(1,2,4,3),(3,4,5,1)]⟩,
  ⟨[2,4,4,5,5,5,5,5,5],[5,3,3,3,3,3,3,5,6,6],3,8,[(4,7,6,3),(4,5,3,2),(7,5,9,5),(0,1,0,9),(6,1,0,1),(2,6,7,8),(3,6,1,7),(6,3,8,7),(8,4,0,6),(4,6,0,7),(1,2,8,9),(2,4,7,2),(8,7,9,4),(8,7,5,6),(5,8,4,5),(5,2,2,9),(5,7,3,4),(1,3,8,1),(0,8,0,9)]⟩,
  ⟨[2,4,4,5,5,5,5,5,5],[5,3,3,3,3,3,5,5,5,5],3,6,[(1,8,9,2),(8,2,3,2),(2,5,3,0),(5,7,5,8),(7,7,8,8),(6,8,9,1),(6,6,9,1),(0,5,8,0),(4,7,0,5),(3,4,7,6),(1,4,4,6),(3,1,9,6),(1,2,4,2),(4,5,5,7),(7,0,0,8),(6,3,7,9),(8,6,7,1),(8,5,3,7),(4,2,0,4)]⟩,
  ⟨[2,4,4,5,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,3,3,6,6,6],3,10,[(10,1,12,8),(8,4,9,12),(5,4,4,3),(5,7,7,4),(10,6,12,8),(9,6,11,6),(10,8,12,5),(7,6,2,11),(8,3,0,10),(3,7,7,10),(10,9,5,1),(1,10,1,12),(9,0,0,11),(5,2,3,11),(6,1,8,6),(2,8,9,10),(0,5,0,11),(3,5,7,0),(9,8,5,0),(4,7,2,4),(1,9,1,6),(7,2,10,11),(2,4,3,9),(6,4,2,12)]⟩,
  ⟨[2,4,4,6],[5,5,6],3,2,[(1,3,1,1),(1,0,0,2),(2,1,0,1),(3,2,0,1),(1,3,1,2),(3,2,0,2),(0,2,2,0)]⟩,
  ⟨[2,4,5,5],[5,5,6],2,2,[(0,1,1,0),(2,1,2,1),(3,0,0,1),(3,2,0,2),(3,3,0,2),(1,2,1,0),(1,3,1,2)]⟩,
  ⟨[2,4,5,5,5,5],[5,3,3,3,6,6],2,4,[(1,4,4,5),(4,4,3,5),(2,5,2,4),(0,3,0,5),(2,3,1,2),(1,2,1,4),(3,1,1,0),(0,1,5,0),(4,5,3,4),(5,3,0,5),(5,4,5,3),(3,5,2,0)]⟩,
  ⟨[2,4,5,5,5,5],[5,3,3,5,5,5],2,3,[(5,4,2,4),(2,5,2,3),(2,1,3,5),(4,0,5,0),(4,1,0,1),(3,1,0,5),(3,0,0,5),(5,1,3,1),(3,5,4,4),(4,2,2,5),(5,4,4,1),(3,3,4,0)]⟩,
  ⟨[2,4,5,5,5,5,5,5],[5,3,3,3,3,3,5,5,6],2,8,[(5,2,8,5),(7,5,6,8),(7,1,1,6),(1,3,0,1),(3,4,7,4),(7,3,0,7),(0,6,0,3),(3,5,7,4),(4,2,5,2),(0,1,3,0),(4,5,5,4),(7,3,1,7),(6,1,3,6),(4,6,6,2),(6,2,8,2),(5,4,7,6),(7,6,0,8)]⟩,
  ⟨[2,4,5,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,3,5,6,6],2,10,[(0,7,0,2),(0,4,0,2),(8,9,0,9),(1,8,10,1),(9,6,11,9),(1,5,6,11),(2,3,10,4),(8,4,1,0),(6,2,4,3),(8,2,10,3),(3,5,7,8),(6,8,3,9),(9,9,9,9),(5,6,8,11),(5,7,7,5),(3,6,4,8),(7,3,11,7),(7,4,5,2),(7,9,11,0),(1,4,6,1),(4,5,6,5),(1,3,10,11)]⟩,
  ⟨[2,4,5,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,5,5,5,5],2,8,[(9,1,11,9),(4,8,3,9),(8,0,10,0),(1,4,3,11),(9,5,11,10),(5,8,9,0),(1,5,9,4),(1,8,4,3),(7,0,10,0),(2,7,1,8),(6,2,8,2),(5,8,4,10),(6,7,5,8),(3,6,2,6),(5,3,0,11),(9,6,7,5),(6,4,7,6),(3,2,1,2),(3,7,1,0),(4,9,9,7),(9,7,5,10),(3,4,6,11)]⟩,
  ⟨[2,4,5,5,5,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,3,3,3,3,6,6,6],1,12,[(7,4,13,6),(5,2,13,3),(2,11,13,3),(11,3,14,5),(8,10,2,14),(10,11,8,14),(4,6,0,4),(6,0,9,0),(9,10,2,11),(9,6,11,9),(3,8,1,14),(5,11,3,8),(9,8,12,2),(10,5,8,7),(6,5,7,4),(2,11,13,5),(4,8,12,6),(1,9,0,12),(2,3,5,10),(8,7,6,1),(0,9,9,0),(10,6,11,7),(2,7,13,10),(7,3,14,1),(3,7,14,10),(4,5,13,4),(4,1,0,12)]⟩,
  ⟨[2,4,6],[5,7],2,1,[(0,2,0,1),(1,0,1,0),(2,1,0,1),(1,2,0,0),(2,1,1,1)]⟩,
  ⟨[2,4,6,6],[5,3,5,5],2,2,[(3,3,0,3),(1,3,2,3),(1,3,0,3),(3,2,1,2),(2,1,3,2),(0,3,0,1),(2,0,0,1),(2,1,0,3)]⟩,
  ⟨[2,5,5],[5,7],1,1,[(2,2,1,1),(2,0,1,0),(2,1,0,0),(2,1,0,1),(0,1,1,0)]⟩,
  ⟨[2,5,5,5,5],[5,3,3,5,6],1,4,[(4,2,1,3),(3,4,1,3),(3,2,2,1),(2,3,0,4),(0,4,3,0),(4,1,0,4),(2,1,4,2),(3,1,0,2),(0,2,3,0),(4,3,4,3)]⟩,
  ⟨[2,5,5,5,5],[5,3,4,4,6],1,4,[(4,3,4,0),(4,2,0,2),(3,1,3,4),(2,2,2,2),(3,1,3,4),(0,2,1,0),(4,2,1,2),(0,4,0,1),(3,4,0,4),(1,3,3,3)]⟩,
  ⟨[2,5,5,5,5],[5,3,4,5,5],1,3,[(4,2,1,0),(2,0,4,0),(1,4,2,4),(3,2,2,4),(2,3,3,1),(3,4,0,1),(3,4,0,2),(1,3,3,4),(0,4,0,4),(2,1,2,3)]⟩,
  ⟨[2,5,5,5,5],[5,4,4,4,5],1,4,[(1,4,4,2),(2,4,0,3),(2,3,0,1),(3,4,1,4),(1,3,4,3),(1,2,3,2),(4,0,2,0),(3,4,1,3),(3,2,1,0),(2,0,2,0)]⟩,
  ⟨[2,5,5,5,5,5,5],[5,3,3,3,3,3,6,6],1,6,[(6,1,4,6),(5,1,4,2),(0,6,0,7),(3,2,7,5),(2,3,5,1),(6,5,6,0),(4,5,6,3),(3,0,7,0),(6,5,4,3),(2,2,5,1),(3,4,0,7),(2,3,1,7),(6,4,7,3),(1,4,2,6),(4,5,2,0)]⟩,
  ⟨[2,5,5,5,5,5,5],[5,3,3,3,3,5,5,5],1,5,[(1,5,7,5),(3,2,7,0),(6,0,0,6),(4,6,6,1),(4,3,3,0),(4,6,0,6),(4,1,3,5),(5,2,4,2),(4,5,1,5),(1,3,3,7),(6,5,1,4),(3,2,2,7),(0,2,0,6),(2,6,6,4),(3,5,7,2)]⟩,
  ⟨[2,5,5,5,5,5,5],[5,3,4,4,4,4,4,4],1,2,[(2,4,6,6),(2,3,7,1),(0,3,3,0),(0,6,3,0),(6,1,2,5),(3,5,7,5),(6,1,3,2),(5,3,0,1),(6,4,0,4),(5,4,0,7),(2,5,4,1),(1,3,5,3),(4,2,6,4),(6,5,4,5),(2,4,7,6)]⟩,
  ⟨[2,5,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,5,5,6],1,10,[(7,3,6,9),(3,5,6,8),(5,6,2,1),(6,1,10,1),(3,4,9,7),(8,4,3,4),(8,7,5,8),(4,2,10,7),(7,5,6,2),(7,6,5,2),(7,3,9,8),(6,4,4,10),(1,2,0,10),(3,2,9,7),(5,0,0,8),(2,8,3,0),(5,1,0,1),(4,2,3,9),(8,6,4,5),(8,0,0,8)]⟩
]
private theorem ok_16 : wits_16.all checkWit = true := by decide +kernel

private def wits_17 : List Wit := [
  ⟨[2,5,5,5,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,3,3,3,5,6,6],1,12,[(9,2,7,6),(4,2,7,13),(10,6,13,5),(6,10,0,4),(2,8,3,12),(2,6,13,3),(10,7,5,10),(7,6,5,0),(3,4,1,9),(10,0,13,0),(5,9,8,2),(4,5,13,1),(5,3,1,2),(10,8,4,10),(9,3,6,2),(2,3,12,6),(5,0,13,0),(3,1,9,12),(8,7,10,11),(4,9,11,7),(6,8,4,3),(7,5,8,0),(1,8,11,12),(1,4,11,9),(9,7,8,11)]⟩,
  ⟨[2,5,5,5,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,3,3,5,5,5,5],1,10,[(9,8,3,12),(10,8,4,12),(10,4,4,13),(6,9,12,2),(8,1,10,9),(2,1,8,9),(9,3,7,11),(7,3,7,6),(9,7,2,7),(9,2,11,3),(10,5,1,12),(5,0,0,5),(8,4,4,10),(4,1,8,10),(7,6,2,11),(6,0,5,0),(10,7,13,6),(7,3,13,11),(3,5,1,13),(8,2,9,3),(5,6,5,12),(5,4,13,0),(4,2,0,8),(6,2,0,11),(3,10,1,6)]⟩,
  ⟨[2,5,5,5,5,5,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6],1,14,[(3,8,7,3),(10,3,16,7),(8,10,7,9),(3,9,16,10),(10,3,16,10),(9,7,13,15),(7,1,14,15),(1,4,1,14),(4,6,8,4),(6,5,0,5),(2,0,6,0),(0,12,6,0),(6,9,13,8),(2,5,2,0),(11,8,11,3),(8,5,11,2),(5,7,5,12),(6,7,13,5),(2,8,9,2),(1,12,1,15),(9,10,15,10),(4,9,8,16),(3,11,3,16),(2,12,6,15),(11,4,14,16),(12,4,1,4),(7,11,12,14),(2,10,15,9),(6,12,0,4),(5,11,12,11)]⟩,
  ⟨[2,5,5,5,5,6],[5,3,4,4,4,4,4],5,2,[(2,1,4,3),(0,2,0,3),(4,5,5,0),(5,3,6,2),(5,4,6,0),(1,3,4,1),(4,2,6,0),(1,4,3,5),(3,1,5,4),(4,0,0,3),(2,1,4,1),(5,3,5,2),(2,3,6,1)]⟩,
  ⟨[2,5,5,6],[5,3,4,6],3,3,[(1,3,0,2),(3,1,0,2),(1,2,0,3),(2,3,2,3),(3,2,2,3),(2,1,1,3),(0,1,0,1),(2,0,0,1)]⟩,
  ⟨[2,5,5,6],[5,3,5,5],3,2,[(1,3,3,2),(3,1,1,3),(0,2,0,3),(3,2,1,0),(0,1,3,0),(2,1,1,0),(2,3,2,0),(2,1,2,3)]⟩,
  ⟨[2,5,5,6],[5,4,4,5],3,3,[(2,1,0,2),(2,1,0,3),(3,2,0,3),(0,3,1,0),(2,0,0,1),(2,1,1,2),(1,3,3,2),(3,1,2,1)]⟩,
  ⟨[2,5,5,6,6],[5,3,4,4,4,4],3,2,[(2,1,1,0),(1,2,3,0),(4,2,3,5),(2,4,1,5),(4,3,2,4),(1,4,4,1),(1,3,0,3),(3,4,2,3),(2,4,5,5),(0,1,4,0),(3,0,0,4)]⟩,
  ⟨[2,5,7],[5,4,5],2,2,[(1,2,0,2),(1,2,1,0),(1,2,2,1),(0,1,1,0),(1,0,1,0),(2,2,2,0)]⟩,
  ⟨[2,6,6],[5,3,6],1,2,[(2,2,2,2),(1,2,2,0),(0,1,0,1),(2,0,1,0),(2,1,0,0),(2,1,2,1)]⟩,
  ⟨[2,6,6],[5,4,5],1,2,[(1,2,0,2),(1,0,1,0),(2,1,1,2),(1,2,0,0),(0,2,0,1),(2,2,1,2)]⟩,
  ⟨[2,6,6,6],[5,3,4,4,4],1,2,[(0,1,3,0),(3,1,4,2),(0,3,0,3),(2,1,0,4),(2,2,0,1),(2,3,4,0),(2,2,1,1),(3,3,4,3),(1,3,2,3)]⟩,
  ⟨[3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6],[3,4,4,4,5,5,5,5,5,5,5,5,5],12,4,[(15,9,7,5),(15,14,5,9),(0,14,6,12),(13,3,11,12),(12,14,2,12),(8,10,2,8),(3,2,11,4),(0,13,0,12),(10,15,8,7),(14,8,9,2),(4,13,8,0),(2,12,7,4),(1,13,10,9),(6,7,5,10),(1,5,1,10),(5,11,3,1),(4,15,6,8),(4,0,6,0),(9,6,11,5),(15,1,9,1),(14,11,3,6),(7,5,3,10),(7,14,3,5),(12,10,2,7),(13,8,8,9),(12,3,4,12),(13,6,10,11),(2,9,7,11),(11,15,6,1)]⟩,
  ⟨[3,3,3,3,3,3,3,3,3,3,6,6,6],[3,5,5,5,5,5,5,5,5,5],10,1,[(2,11,6,3),(2,7,6,8),(11,0,0,9),(10,12,1,8),(3,10,1,4),(8,3,4,7),(6,11,0,3),(7,8,7,6),(1,12,7,5),(12,2,8,3),(11,6,3,2),(1,10,5,8),(6,0,2,0),(12,11,2,3),(12,3,7,1),(5,10,5,4),(12,9,5,2),(5,4,4,9),(4,11,6,9),(0,9,2,9),(7,1,7,8),(4,8,6,4),(9,5,5,9)]⟩,
  ⟨[3,3,3,3,3,3,3,3,3,5,5,5,6],[3,5,5,5,5,5,5,5,5,5],12,1,[(7,0,0,3),(9,7,3,6),(10,2,6,5),(6,10,2,5),(9,5,7,9),(1,8,4,7),(5,11,8,9),(4,12,1,8),(11,9,9,6),(8,4,1,7),(8,12,4,1),(10,12,2,8),(6,12,4,2),(11,10,2,8),(4,5,8,7),(1,9,7,3),(10,11,2,6),(3,0,3,5),(2,7,0,6),(1,3,4,3),(9,11,9,9),(6,3,5,4),(2,0,5,0)]⟩,
  ⟨[3,3,3,3,3,3,3,3,6,6,6],[3,4,5,5,5,5,5,5,5],8,2,[(10,3,3,5),(0,4,8,3),(7,0,8,0),(3,5,4,5),(6,5,4,6),(2,8,7,6),(8,10,7,1),(8,10,1,2),(9,10,2,1),(7,1,0,4),(9,2,5,7),(5,2,5,6),(6,9,6,8),(4,10,3,7),(9,10,5,1),(9,8,2,6),(0,1,0,3),(3,1,3,4),(9,4,7,8),(7,6,8,4)]⟩,
  ⟨[3,3,3,3,3,3,3,5,5,5,6],[3,4,5,5,5,5,5,5,5],10,2,[(7,1,5,7),(8,2,6,7),(8,1,7,1),(9,8,3,6),(3,8,8,3),(5,10,2,8),(9,5,6,8),(0,9,0,1),(5,7,6,2),(4,7,5,4),(6,0,0,5),(6,4,3,5),(10,2,4,7),(7,2,6,4),(10,7,7,2),(6,9,0,3),(9,8,1,8),(3,4,4,3),(0,1,1,5),(3,10,8,4)]⟩,
  ⟨[3,3,3,3,3,3,3,5,6,6],[3,5,5,5,5,5,5,5],8,1,[(1,9,3,6),(6,1,2,6),(7,2,7,2),(6,4,5,2),(9,4,3,5),(5,8,4,6),(3,8,1,4),(3,0,1,0),(7,2,7,3),(6,8,5,6),(5,7,4,7),(9,7,7,4),(8,0,1,5),(7,1,3,2),(9,3,0,4),(4,2,2,3),(0,9,5,0),(5,9,6,7)]⟩,
  ⟨[3,3,3,3,3,3,5,5,5,5],[3,5,5,5,5,5,5,5],6,1,[(3,6,2,1),(0,8,2,0),(7,3,1,6),(4,7,6,7),(1,5,7,5),(4,9,6,3),(8,6,4,2),(1,9,3,5),(9,8,4,0),(5,2,5,3),(0,9,6,0),(4,5,7,3),(2,1,3,7),(0,3,2,6),(8,8,4,2),(9,7,5,4),(7,2,5,7),(6,7,1,4)]⟩,
  ⟨[3,3,3,3,3,3,6,6,6],[3,4,4,5,5,5,5,5],6,3,[(4,5,6,7),(8,4,6,2),(3,5,1,6),(8,7,0,4),(7,0,5,0),(2,7,7,3),(6,7,4,3),(2,1,5,7),(0,8,2,0),(6,3,4,1),(0,1,5,2),(6,7,1,5),(8,8,6,4),(4,1,2,7),(6,2,3,5),(5,7,1,7),(3,8,6,4)]⟩,
  ⟨[3,3,3,3,3,5,5,5,6],[3,4,4,5,5,5,5,5],8,3,[(2,7,2,1),(1,7,1,0),(5,2,5,1),(6,8,5,6),(5,8,5,3),(5,1,1,7),(0,4,4,7),(6,3,6,5),(6,5,4,7),(0,1,0,7),(0,7,0,4),(8,3,2,6),(4,6,4,6),(2,3,2,5),(5,7,3,4),(8,7,3,2),(6,4,6,7)]⟩,
  ⟨[3,3,3,3,3,5,6,6],[3,4,5,5,5,5,5],6,2,[(1,5,3,5),(0,6,0,3),(7,5,1,1),(3,7,4,6),(4,6,2,0),(5,5,1,5),(4,0,4,0),(7,4,4,2),(5,2,3,5),(6,7,6,2),(7,7,6,1),(1,6,3,6),(1,3,6,5),(2,0,4,3),(2,3,5,4)]⟩,
  ⟨[3,3,3,3,3,5,6,6,6],[3,4,4,4,4,4,5,5,5],6,6,[(0,7,0,7),(7,8,3,1),(4,6,1,8),(1,5,8,5),(1,6,6,5),(7,5,5,2),(6,5,8,6),(8,7,2,0),(3,2,3,4),(7,6,5,1),(3,8,4,7),(4,8,1,2),(5,1,8,6),(4,5,8,2),(7,3,3,7),(8,2,7,3),(0,8,4,0),(0,2,7,4)]⟩,
  ⟨[3,3,3,3,5,5,5,5],[3,4,5,5,5,5,5],4,2,[(6,1,6,3),(6,3,3,5),(4,2,5,1),(6,1,6,6),(7,6,6,2),(4,6,5,2),(0,2,1,4),(3,5,3,4),(0,5,4,0),(0,7,0,1),(3,5,5,4),(7,1,6,3),(5,7,3,0),(7,4,2,1),(2,5,4,5)]⟩,
  ⟨[3,3,3,3,5,5,6],[3,5,5,5,5,5],6,1,[(0,2,1,0),(2,5,0,2),(1,6,2,5),(3,6,4,5),(4,1,2,3),(4,5,4,3),(3,5,3,5),(4,5,5,2),(4,3,4,3),(4,1,3,5),(6,0,4,1),(2,6,2,1),(0,5,0,4)]⟩
]
private theorem ok_17 : wits_17.all checkWit = true := by decide +kernel

private def wits_18 : List Wit := [
  ⟨[3,3,3,3,6,6,6],[3,4,4,4,5,5,5],4,4,[(6,4,1,5),(5,2,2,1),(3,0,2,3),(5,1,0,5),(6,5,1,6),(5,6,4,5),(6,4,5,4),(6,3,6,3),(0,5,2,0),(4,5,4,6),(4,2,1,6),(1,0,3,0),(2,3,6,2),(1,6,5,3)]⟩,
  ⟨[3,3,3,3,6,6,6,6],[3,4,4,4,4,4,4,4,5],4,8,[(4,6,8,1),(7,6,4,1),(1,7,4,6),(2,5,5,6),(4,5,3,2),(7,1,4,7),(0,4,8,3),(4,5,1,2),(6,0,0,8),(6,7,4,7),(0,3,0,3),(5,3,3,5),(7,5,6,2),(2,6,5,7),(5,7,1,2),(6,3,5,0),(1,2,6,7)]⟩,
  ⟨[3,3,3,5,5,5,6],[3,4,4,4,5,5,5],6,4,[(0,3,1,0),(4,5,1,4),(2,4,6,3),(6,3,0,5),(3,2,5,6),(3,1,6,3),(6,4,4,2),(5,4,6,2),(6,0,0,2),(5,1,6,5),(2,1,3,5),(0,5,1,2),(5,6,4,5),(3,4,1,3)]⟩,
  ⟨[3,3,3,5,6,6],[3,4,4,5,5,5],4,3,[(4,2,4,5),(2,3,5,5),(3,4,2,5),(3,1,0,2),(1,0,1,0),(5,5,3,1),(4,5,2,3),(5,0,1,4),(3,2,5,4),(0,3,0,4),(1,5,2,1),(5,4,3,4)]⟩,
  ⟨[3,3,3,5,6,6,6],[3,4,4,4,4,4,4,5],4,7,[(5,5,6,6),(5,6,6,0),(6,0,7,0),(3,6,5,1),(3,6,4,5),(2,4,4,3),(4,1,2,3),(3,2,3,5),(0,5,2,0),(1,3,3,1),(5,6,1,6),(5,1,1,2),(0,4,7,2),(3,2,5,4),(6,4,7,4)]⟩,
  ⟨[3,3,4,4,4,4,4],[3,5,6,6,6],2,2,[(3,4,3,4),(0,5,3,2),(6,0,0,3),(6,2,2,0),(5,1,4,1),(5,3,4,3),(1,4,1,4),(5,6,1,2),(0,2,2,0),(4,3,1,3),(1,4,4,4),(3,6,3,1)]⟩,
  ⟨[3,3,4,4,4,4,4,4],[3,3,6,6,6,6],2,2,[(3,0,4,0),(4,3,5,0),(6,1,1,5),(7,3,2,5),(4,0,3,0),(7,5,2,4),(4,6,1,5),(4,1,1,3),(0,5,4,3),(6,1,3,5),(2,5,2,4),(2,3,2,4),(6,7,3,5),(7,5,4,3)]⟩,
  ⟨[3,3,4,4,4,4,4,4],[3,5,5,5,6,6],2,4,[(5,6,3,4),(4,5,3,2),(3,7,3,1),(1,4,5,5),(5,2,4,0),(6,7,1,2),(4,7,5,3),(1,3,1,5),(6,0,4,2),(7,4,2,5),(2,0,0,4),(3,6,3,1),(5,0,0,2),(3,1,1,5)]⟩,
  ⟨[3,3,4,4,4,4,4,4,4],[3,3,5,5,6,6,6],2,4,[(6,5,2,6),(5,4,4,6),(8,4,1,4),(8,3,5,2),(3,6,5,2),(1,8,5,1),(8,2,2,4),(7,5,6,6),(0,7,0,3),(2,5,4,2),(1,3,5,3),(6,0,0,5),(6,7,0,6),(0,3,3,5),(4,7,6,3),(1,4,3,1)]⟩,
  ⟨[3,3,4,4,4,4,4,4,4],[3,5,5,5,5,5,6],1,6,[(3,6,4,3),(8,2,1,3),(5,4,5,4),(4,8,1,4),(2,7,3,1),(2,4,1,2),(4,5,2,5),(0,5,5,2),(8,3,4,6),(7,2,2,1),(3,1,6,6),(5,6,5,4),(6,7,0,3),(0,6,0,5),(0,7,0,2),(3,8,6,3)]⟩,
  ⟨[3,3,4,4,4,4,4,4,4,4],[3,3,3,5,6,6,6,6],2,4,[(9,1,7,6),(4,3,6,4),(7,5,1,7),(5,0,2,0),(8,5,1,0),(4,1,7,4),(6,7,3,5),(0,6,2,3),(8,9,5,3),(8,0,3,0),(4,3,5,6),(6,5,7,2),(4,6,7,5),(9,7,7,3),(2,3,6,4),(2,1,6,4),(9,3,6,5),(7,8,5,1)]⟩,
  ⟨[3,3,4,4,4,4,4,4,4,4],[3,3,5,5,5,5,6,6],2,6,[(8,7,5,3),(8,5,6,3),(5,6,1,7),(9,8,2,5),(8,6,2,6),(1,3,2,4),(7,1,4,7),(0,9,4,0),(4,4,3,7),(7,0,4,5),(0,3,5,0),(6,1,7,2),(2,5,1,6),(9,3,2,0),(2,6,1,6),(5,4,7,3),(3,9,4,5),(4,7,7,3)]⟩,
  ⟨[3,3,4,4,4,4,4,4,4,4],[3,5,5,5,5,5,5,5],2,1,[(3,7,6,5),(6,3,6,3),(6,1,6,5),(8,6,5,2),(2,5,1,3),(4,7,0,6),(5,9,1,7),(4,0,2,0),(3,5,4,3),(3,1,4,5),(6,9,2,3),(7,8,7,5),(9,0,2,7),(7,0,0,7),(2,9,3,1),(1,4,6,4),(4,8,2,4),(5,8,4,7)]⟩,
  ⟨[3,3,4,4,4,4,4,4,4,4,4],[3,3,3,3,6,6,6,6,6],2,4,[(4,5,2,1),(5,3,2,8),(0,3,8,0),(0,9,7,8),(9,10,7,7),(3,5,8,8),(7,10,5,5),(1,6,5,3),(8,6,6,6),(1,8,3,4),(8,6,3,6),(8,2,4,6),(6,7,5,6),(7,1,5,4),(7,2,6,4),(10,10,7,5),(4,9,7,1),(0,4,7,0),(3,4,2,0),(9,5,8,1)]⟩,
  ⟨[3,3,4,4,4,4,4,4,4,4,4],[3,3,5,5,5,5,5,5,6],2,8,[(9,4,1,3),(8,6,4,3),(7,4,8,5),(3,6,5,3),(2,4,1,8),(9,8,6,3),(7,3,7,5),(10,1,4,0),(0,7,7,6),(1,0,0,7),(6,3,5,7),(10,8,2,6),(5,5,2,2),(2,9,8,1),(6,1,4,7),(4,3,5,3),(9,7,6,8),(0,10,0,6),(5,8,2,4),(10,5,4,2)]⟩,
  ⟨[3,3,4,4,4,4,4,4,4,4,4,4],[3,3,5,5,5,5,5,5,5,5],2,2,[(8,10,8,3),(3,10,0,3),(0,3,9,0),(6,8,4,8),(4,9,5,8),(5,11,5,7),(10,9,1,8),(9,0,9,1),(9,11,5,9),(5,11,9,5),(2,7,2,4),(1,7,2,6),(4,11,5,7),(6,1,6,4),(0,10,1,0),(7,8,7,4),(4,8,7,3),(6,4,8,3),(5,7,6,7),(1,2,4,2),(6,3,3,6),(5,3,9,6)]⟩,
  ⟨[3,3,4,4,4,4,4,4,6],[3,3,5,5,5,5,5,5],8,2,[(4,8,2,4),(4,0,3,0),(1,8,2,5),(8,3,4,6),(5,3,7,1),(8,6,6,5),(5,7,1,3),(1,4,0,2),(1,0,5,0),(5,4,3,4),(2,6,5,6),(6,3,6,7),(7,3,1,4),(2,0,3,5),(6,2,7,6),(2,7,3,7),(7,5,7,4)]⟩,
  ⟨[3,3,4,4,4,4,4,5,5],[3,3,3,3,6,6,6,6],7,4,[(1,5,6,0),(5,8,4,1),(3,2,6,5),(5,0,0,4),(4,7,7,5),(4,3,2,5),(2,6,6,5),(8,4,3,2),(6,8,5,3),(1,0,0,7),(3,8,1,2),(7,0,7,4),(4,6,7,3),(1,2,6,7),(6,2,6,7),(7,8,4,5),(5,3,1,6)]⟩,
  ⟨[3,3,4,4,4,4,4,6],[3,3,5,5,5,5,6],7,6,[(5,5,5,4),(4,1,1,5),(1,2,5,3),(0,6,3,0),(6,7,6,2),(3,6,0,6),(0,3,2,0),(3,2,2,4),(7,0,3,2),(3,4,4,6),(7,1,3,1),(5,4,5,4),(2,6,2,3),(2,5,5,4),(7,4,6,1)]⟩,
  ⟨[3,3,4,4,4,4,6],[3,3,5,5,6,6],6,4,[(4,6,5,4),(4,6,5,4),(6,2,5,0),(0,2,3,0),(2,3,2,3),(2,5,5,2),(1,3,2,1),(0,5,3,5),(3,1,3,2),(5,1,1,3),(5,3,2,1),(0,6,0,5),(4,4,4,4)]⟩,
  ⟨[3,3,4,4,4,4,6],[3,5,5,5,5,5],6,1,[(5,6,5,4),(3,0,5,0),(4,0,4,5),(3,5,3,5),(1,6,1,3),(1,2,2,1),(6,4,5,3),(4,3,3,2),(2,3,0,2),(4,5,2,4),(2,0,0,4),(6,2,4,1),(5,1,3,2)]⟩,
  ⟨[3,3,4,4,4,5,5],[3,5,5,5,5,5],5,1,[(6,2,5,4),(3,2,5,4),(1,3,2,4),(5,4,2,1),(1,6,3,4),(5,6,0,1),(2,2,5,4),(6,0,0,3),(6,4,1,5),(4,1,3,2),(5,0,0,2),(3,0,2,3),(4,3,5,3)]⟩,
  ⟨[3,3,4,4,4,6],[3,3,6,6,6],5,2,[(2,4,3,4),(5,4,2,4),(1,4,3,2),(2,0,0,4),(5,2,4,0),(5,0,0,1),(3,1,3,2),(3,2,4,3),(5,3,2,1),(4,1,3,3),(0,3,1,4)]⟩,
  ⟨[3,3,4,4,4,6],[3,5,5,5,6],5,4,[(2,5,4,4),(5,2,4,1),(0,3,0,1),(4,0,0,2),(1,4,3,2),(4,3,3,0),(2,1,2,1),(2,5,4,2),(1,3,3,1),(0,5,2,1),(3,4,3,3)]⟩,
  ⟨[3,3,4,4,5,5],[3,3,6,6,6],4,2,[(5,0,0,4),(0,4,0,3),(3,5,2,4),(2,4,3,2),(2,1,4,3),(3,5,4,1),(2,3,2,3),(1,3,1,3),(0,2,3,4),(5,1,1,4),(4,5,0,2)]⟩
]
private theorem ok_18 : wits_18.all checkWit = true := by decide +kernel

private def wits_19 : List Wit := [
  ⟨[3,3,4,4,5,5],[3,5,5,5,6],4,4,[(3,2,1,0),(1,2,1,2),(5,1,2,3),(4,0,3,4),(3,5,2,3),(2,0,0,4),(2,5,2,4),(0,3,3,0),(4,5,1,4),(1,4,1,3),(5,3,1,2)]⟩,
  ⟨[3,3,4,4,6],[3,5,6,6],4,2,[(4,2,2,3),(4,0,0,3),(0,1,0,1),(0,3,3,1),(4,2,3,3),(3,2,1,3),(4,1,2,0),(1,3,2,1),(3,2,2,1)]⟩,
  ⟨[3,3,4,4,6,6],[3,3,5,5,5,5],4,2,[(3,1,4,5),(5,1,5,2),(2,5,3,0),(3,0,1,4),(0,5,0,1),(2,4,5,4),(4,5,3,2),(3,2,3,5),(4,5,5,3),(5,3,3,1),(4,1,2,4),(0,2,4,0)]⟩,
  ⟨[3,3,4,5,5],[3,5,6,6],3,2,[(1,4,0,1),(1,0,0,3),(4,3,1,3),(1,2,3,1),(0,4,2,0),(4,2,1,3),(3,2,2,3),(4,3,2,1),(2,0,2,3)]⟩,
  ⟨[3,3,4,5,5,5,5],[3,3,3,3,6,6,6],3,4,[(4,1,4,3),(4,6,1,3),(3,4,6,4),(3,2,4,5),(6,0,1,6),(4,0,0,1),(3,6,5,6),(1,6,2,3),(4,5,6,0),(2,1,2,4),(0,5,0,6),(5,5,5,6),(5,2,5,5),(6,2,5,2)]⟩,
  ⟨[3,3,4,5,5,5,5,5,5,5,5,5,5],[3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6],3,12,[(10,2,14,1),(10,1,1,12),(12,10,14,5),(12,7,5,10),(9,7,13,15),(7,5,4,13),(11,5,8,4),(6,4,6,13),(5,1,12,11),(10,3,12,15),(0,4,0,14),(1,2,11,1),(0,6,14,2),(8,4,6,7),(6,9,2,9),(9,0,0,2),(7,10,15,5),(4,12,14,7),(12,11,10,3),(12,8,3,7),(3,11,15,8),(11,7,10,4),(8,6,6,9),(5,3,8,12),(2,6,13,14),(8,9,9,15),(8,11,3,15),(2,5,13,11),(4,9,0,13)]⟩,
  ⟨[3,3,4,6,6],[3,3,5,5,6],3,4,[(4,2,1,3),(1,4,3,0),(3,2,4,3),(4,1,2,3),(2,3,2,1),(0,1,2,0),(4,3,1,3),(3,0,4,2),(2,4,4,2),(0,4,0,4)]⟩,
  ⟨[3,3,5,5,5,5],[3,4,4,4,5,6],2,5,[(2,1,2,3),(5,3,4,3),(4,3,1,2),(0,4,0,5),(5,4,4,0),(3,2,5,3),(5,4,1,4),(5,0,0,1),(2,4,2,5),(1,5,3,4),(0,3,5,1),(3,1,2,4)]⟩,
  ⟨[3,3,5,5,5,5],[3,4,4,5,5,5],2,3,[(0,1,5,1),(4,5,1,4),(5,3,4,2),(5,3,3,4),(1,5,1,2),(1,4,2,5),(3,0,0,5),(5,2,4,3),(4,2,5,4),(2,3,5,3),(4,3,2,0),(0,4,1,0)]⟩,
  ⟨[3,3,5,5,5,5,5,5],[3,3,3,3,3,3,6,6,6],2,6,[(0,4,7,8),(4,2,6,2),(7,2,1,2),(3,7,4,5),(5,6,7,0),(1,7,4,1),(5,0,8,0),(0,6,7,0),(5,3,8,3),(4,3,3,6),(4,7,7,2),(6,3,5,8),(1,3,6,4),(5,4,8,3),(6,7,7,5),(2,1,6,1),(6,5,7,8)]⟩,
  ⟨[3,3,5,5,5,5,5,5],[3,4,4,4,4,4,4,4,5],2,8,[(5,7,7,5),(4,5,1,5),(7,3,3,7),(5,5,7,5),(3,6,3,2),(0,7,6,0),(1,2,4,6),(0,2,6,8),(4,7,5,0),(4,0,0,8),(6,1,4,3),(3,5,1,7),(3,6,1,2),(6,3,2,2),(6,4,4,1),(1,7,6,3),(4,2,8,4)]⟩,
  ⟨[3,3,5,5,5,5,6],[3,4,4,4,4,4,4,5],6,7,[(5,4,2,6),(3,5,4,6),(3,6,0,7),(3,0,4,0),(6,5,5,3),(3,4,1,6),(2,5,2,5),(4,4,2,6),(5,2,4,3),(0,6,5,0),(2,1,1,3),(2,4,1,2),(6,1,3,7),(3,1,7,1),(2,0,4,5)]⟩,
  ⟨[3,3,5,5,6],[3,4,4,5,6],4,4,[(4,2,1,4),(4,2,3,4),(4,1,4,3),(0,2,0,3),(3,0,2,0),(2,3,2,1),(2,3,0,2),(3,0,3,2),(4,1,1,4),(3,1,1,3)]⟩,
  ⟨[3,3,5,5,6],[3,4,5,5,5],4,2,[(1,2,3,1),(2,0,1,4),(3,0,0,1),(2,4,3,4),(0,2,4,0),(4,3,3,2),(4,1,2,3),(3,2,0,4),(4,3,4,3),(3,1,1,2)]⟩,
  ⟨[3,3,5,5,6,6],[3,4,4,4,4,4,5],4,6,[(3,2,0,2),(3,1,5,2),(5,3,1,5),(4,5,1,6),(5,4,5,4),(3,0,0,3),(4,1,6,5),(0,2,4,0),(4,2,4,1),(0,5,4,3),(5,2,3,2),(3,2,3,1),(1,5,6,2)]⟩,
  ⟨[3,3,6,6],[3,3,6,6],2,2,[(1,0,0,2),(2,1,1,2),(2,3,1,3),(3,2,3,3),(3,2,2,3),(3,0,3,0),(3,0,2,3),(1,3,1,0)]⟩,
  ⟨[3,3,6,6],[3,4,5,6],2,3,[(0,3,3,1),(1,3,3,1),(3,1,2,1),(2,0,0,3),(3,0,1,0),(1,2,2,3),(3,2,2,0),(2,3,2,2)]⟩,
  ⟨[3,3,6,6],[3,5,5,5],2,1,[(3,2,0,3),(0,2,0,2),(3,1,2,3),(2,3,1,2),(3,1,2,1),(0,3,3,2),(0,3,3,0),(1,2,1,3)]⟩,
  ⟨[3,3,6,6,6],[3,4,4,4,4,5],2,5,[(3,4,0,4),(3,2,2,1),(4,3,3,4),(0,3,4,1),(3,0,4,0),(1,4,5,2),(1,3,3,2),(4,0,1,0),(2,4,2,3),(2,4,5,1),(1,2,5,3)]⟩,
  ⟨[3,4,4,4,4,4,5],[3,5,5,5,5,5],6,1,[(3,5,4,5),(0,2,4,0),(4,5,5,4),(0,6,2,0),(4,2,4,3),(1,4,2,5),(3,0,4,2),(6,1,1,2),(3,4,3,2),(3,5,3,5),(1,5,5,3),(6,2,0,1),(2,1,3,1)]⟩,
  ⟨[3,4,4,4,4,5],[3,5,5,5,6],5,4,[(1,4,3,4),(2,3,3,2),(1,0,4,2),(2,4,3,2),(3,5,1,0),(4,1,1,2),(2,1,1,3),(3,0,0,2),(5,0,0,4),(2,3,1,3),(4,5,1,4)]⟩,
  ⟨[3,4,4,4,5],[3,5,5,7],4,3,[(0,4,1,3),(3,1,3,2),(1,4,2,3),(2,4,2,1),(1,0,0,3),(2,2,1,2),(3,0,0,1),(3,2,1,2),(1,3,0,3)]⟩,
  ⟨[3,4,4,4,5],[3,5,6,6],4,2,[(1,2,0,2),(3,4,1,2),(2,0,3,3),(3,4,1,1),(2,0,3,0),(3,1,1,3),(1,0,3,0),(4,1,1,2),(3,2,2,3)]⟩,
  ⟨[3,4,4,5],[3,5,8],3,2,[(2,2,1,1),(1,0,0,1),(3,1,0,2),(3,1,2,2),(2,1,1,2),(0,2,2,1),(0,3,0,2)]⟩,
  ⟨[3,4,4,5],[3,6,7],3,2,[(0,3,2,0),(0,2,1,2),(1,1,1,1),(3,1,1,0),(2,2,2,2),(3,2,1,2),(0,1,1,0)]⟩
]
private theorem ok_19 : wits_19.all checkWit = true := by decide +kernel

private def wits_20 : List Wit := [
  ⟨[3,4,4,7],[3,5,5,5],3,1,[(0,2,3,2),(1,0,0,3),(2,1,3,3),(3,3,2,2),(1,2,3,1),(3,2,1,2),(3,1,0,1),(3,0,2,0)]⟩,
  ⟨[3,4,5],[3,9],2,1,[(1,0,0,1),(1,1,1,1),(0,2,1,0),(2,0,1,1),(1,2,0,1)]⟩,
  ⟨[3,4,5,6],[3,5,5,5],3,1,[(2,1,2,3),(2,3,2,3),(1,2,3,3),(2,0,0,2),(3,1,1,3),(3,0,1,0),(3,2,2,0),(0,1,1,2)]⟩,
  ⟨[3,4,7],[3,5,6],2,2,[(2,1,2,1),(2,1,0,2),(2,0,1,1),(0,2,1,0),(0,1,0,1),(1,2,2,2)]⟩,
  ⟨[3,5,5,5],[3,5,5,5],1,1,[(1,2,1,3),(0,2,2,0),(3,1,1,3),(0,3,2,2),(3,2,2,3),(2,1,3,3),(3,2,1,0),(0,3,0,2)]⟩,
  ⟨[3,5,6],[3,5,6],2,2,[(2,0,1,0),(1,2,2,1),(1,0,1,2),(2,1,2,0),(1,0,0,2),(1,2,1,1)]⟩,
  ⟨[3,3,3,3,3,3,3,3,3,3,3,3,6,6,6],[4,5,5,5,5,5,5,5,5,5,5],12,1,[(12,4,3,1),(2,4,7,3),(14,2,7,9),(6,13,9,10),(13,6,4,10),(0,9,4,0),(7,14,5,8),(8,1,6,8),(8,3,6,2),(13,14,5,9),(9,3,2,0),(9,13,4,2),(14,14,5,5),(13,7,5,10),(12,10,6,1),(2,11,3,9),(11,6,4,9),(3,12,6,0),(10,4,7,1),(5,13,10,2),(5,7,10,8),(12,0,3,0),(8,5,8,2),(1,10,6,7),(11,0,4,3),(14,1,8,7)]⟩,
  ⟨[3,3,3,3,3,3,3,3,3,3,6,6,6],[4,4,5,5,5,5,5,5,5,5],10,2,[(8,5,1,5),(12,5,5,4),(12,7,4,6),(12,1,6,3),(3,7,0,4),(11,0,8,6),(9,11,2,9),(8,2,5,8),(10,9,9,7),(6,1,3,9),(2,12,5,3),(7,0,6,0),(4,8,1,8),(6,10,9,7),(2,11,3,8),(11,6,3,7),(11,10,7,2),(0,4,8,0),(12,12,5,4),(3,4,1,0),(3,5,4,1),(9,10,2,7),(11,1,6,9)]⟩,
  ⟨[3,3,3,3,3,3,3,3,3,5,6,6],[4,5,5,5,5,5,5,5,5],10,1,[(3,11,3,5),(5,7,3,2),(1,11,3,0),(0,10,6,0),(6,10,1,6),(6,9,6,5),(7,4,4,2),(11,10,8,0),(4,9,2,7),(11,5,2,8),(6,2,5,1),(0,8,6,4),(8,4,7,4),(2,10,1,8),(3,2,5,8),(9,8,6,7),(5,3,3,8),(9,11,5,7),(1,0,4,0),(11,9,7,2),(7,1,3,4)]⟩,
  ⟨[3,3,3,3,3,3,3,3,5,5,5,5],[4,5,5,5,5,5,5,5,5],8,1,[(9,4,3,2),(6,0,3,4),(2,11,2,1),(9,6,5,3),(10,0,3,0),(11,0,4,0),(5,9,5,8),(8,5,8,7),(10,4,7,3),(8,11,1,8),(1,7,6,4),(1,6,4,5),(7,11,2,4),(2,8,7,1),(2,4,7,2),(10,5,7,5),(3,10,0,6),(3,11,8,0),(7,9,2,6),(10,1,5,6),(3,9,6,8)]⟩,
  ⟨[3,3,3,3,3,3,3,3,6,6,6],[4,3,5,5,5,5,5,5,5],8,2,[(10,7,0,3),(7,0,0,7),(4,0,4,7),(9,4,5,7),(9,6,6,8),(2,8,5,2),(2,4,5,4),(6,3,6,3),(3,9,7,6),(3,7,3,7),(1,9,1,6),(10,2,4,2),(1,5,8,1),(6,8,8,3),(10,8,3,2),(9,1,6,8),(10,0,4,0),(10,10,4,0),(5,9,5,1),(5,8,8,5)]⟩,
  ⟨[3,3,3,3,3,3,3,3,6,6,6],[4,4,4,5,5,5,5,5,5],8,3,[(0,2,0,1),(10,9,7,0),(8,9,8,2),(10,3,7,4),(8,3,3,7),(2,9,8,0),(10,0,0,6),(8,6,3,8),(6,5,8,4),(7,9,7,5),(1,9,5,2),(0,4,6,1),(3,6,3,4),(7,8,7,2),(1,7,5,2),(4,10,4,6),(1,9,5,5),(5,2,1,8),(4,5,1,4),(10,10,6,6)]⟩,
  ⟨[3,3,3,3,3,3,3,5,6,6],[4,4,5,5,5,5,5,5],8,2,[(3,9,2,6),(0,6,3,6),(4,6,6,4),(8,9,7,2),(8,1,0,1),(7,9,7,3),(0,3,0,6),(6,9,4,3),(9,4,6,5),(5,9,5,4),(2,8,7,1),(1,0,0,3),(7,4,4,5),(1,7,1,3),(2,5,5,7),(3,8,2,0),(2,7,5,1),(5,7,4,7)]⟩,
  ⟨[3,3,3,3,3,3,5,5,5,5],[4,4,5,5,5,5,5,5],6,2,[(3,2,4,5),(0,1,2,4),(8,4,5,6),(8,7,6,3),(7,5,3,0),(6,7,7,0),(3,5,4,3),(1,2,7,4),(9,3,5,3),(4,7,6,7),(0,5,0,4),(0,6,0,2),(8,9,3,1),(9,9,1,1),(8,9,1,5),(8,7,6,6),(6,1,7,2),(2,4,7,5)]⟩,
  ⟨[3,3,3,3,3,3,5,5,6],[4,5,5,5,5,5,5],8,1,[(6,8,2,4),(3,5,2,4),(6,8,1,6),(8,1,4,6),(5,4,5,2),(4,7,3,5),(2,7,5,0),(3,6,1,4),(8,3,2,1),(6,4,2,3),(0,7,0,3),(2,0,0,6),(2,1,6,5),(6,0,3,6),(1,5,4,5),(7,7,3,0)]⟩,
  ⟨[3,3,3,3,3,3,6,6,6],[4,3,4,5,5,5,5,5],6,3,[(8,8,6,6),(1,8,3,6),(8,6,3,4),(6,7,5,2),(2,5,5,0),(3,2,7,0),(7,7,5,2),(4,3,7,1),(0,5,4,0),(7,8,7,6),(0,4,1,4),(1,7,6,2),(1,6,2,3),(2,7,7,5),(8,4,7,4),(6,5,5,4),(0,3,1,0)]⟩,
  ⟨[3,3,3,3,3,3,6,6,6],[4,4,4,4,5,5,5,5],6,4,[(8,2,6,1),(8,4,7,5),(0,3,6,0),(6,7,1,7),(1,4,3,5),(3,5,0,3),(0,7,0,2),(6,8,4,1),(5,4,7,3),(7,8,4,5),(0,8,2,6),(2,1,5,6),(3,1,6,3),(5,7,0,7),(2,7,1,5),(7,6,4,2),(8,6,2,7)]⟩,
  ⟨[3,3,3,3,3,5,6,6],[4,4,4,5,5,5,5],6,3,[(1,3,4,6),(5,1,6,1),(0,3,0,6),(0,6,4,0),(4,5,2,1),(7,2,5,2),(4,7,3,2),(7,5,5,6),(7,3,4,0),(1,6,4,1),(2,5,5,5),(0,7,6,4),(6,4,3,1),(7,6,3,0),(5,2,2,5)]⟩,
  ⟨[3,3,3,3,5,5,5,5],[4,4,4,5,5,5,5],4,3,[(5,7,1,5),(3,7,5,2),(3,5,5,1),(6,5,5,0),(0,4,0,3),(4,2,6,3),(1,6,4,2),(1,7,4,1),(3,1,2,1),(7,6,6,2),(2,7,6,4),(6,5,6,5),(0,2,3,4),(0,6,4,0),(5,4,6,0)]⟩,
  ⟨[3,3,3,3,5,5,6],[4,4,5,5,5,5],6,2,[(0,3,0,3),(0,1,0,5),(5,4,4,3),(4,2,1,4),(5,4,2,1),(2,1,0,1),(6,4,5,2),(5,6,4,2),(3,6,4,3),(3,2,4,0),(1,5,5,1),(6,5,5,3),(4,0,5,3)]⟩,
  ⟨[3,3,3,3,6,6],[4,5,5,5,5],4,1,[(1,3,3,4),(4,3,2,4),(0,5,2,0),(5,2,0,1),(1,0,4,0),(1,2,0,3),(5,3,3,2),(4,5,3,4),(4,5,1,2),(0,5,4,2),(2,4,3,1)]⟩,
  ⟨[3,3,3,3,6,6,6],[4,3,4,4,5,5,5],4,4,[(5,4,3,4),(3,4,4,3),(5,3,4,5),(4,5,5,3),(3,4,5,3),(6,5,6,5),(6,2,2,0),(1,6,6,2),(0,2,0,1),(2,1,1,2),(6,6,6,2),(6,5,0,5),(0,1,6,1),(0,5,6,0)]⟩,
  ⟨[3,3,3,3,6,6,6],[4,4,4,4,4,5,5],4,5,[(2,6,4,1),(2,4,1,6),(6,5,1,6),(1,5,0,5),(3,6,3,4),(4,1,5,2),(2,6,4,6),(1,5,0,2),(5,0,2,0),(4,5,5,1),(4,0,2,6),(6,3,3,4),(5,0,0,6),(6,3,3,3)]⟩,
  ⟨[3,3,3,3,6,6,6,6],[4,3,4,4,4,4,4,4,5],4,8,[(6,7,2,7),(6,4,5,4),(2,4,5,8),(1,4,6,4),(0,4,6,8),(5,6,1,3),(5,3,1,3),(1,7,6,7),(0,2,8,0),(7,6,7,4),(5,7,0,2),(7,0,6,0),(7,1,7,4),(5,3,2,3),(2,5,0,5),(6,5,3,5),(3,6,1,2)]⟩,
  ⟨[3,3,3,3,6,6,6,6],[4,4,4,4,4,4,4,4,4],4,1,[(0,5,0,2),(5,7,6,0),(6,7,8,3),(6,3,6,8),(2,6,4,3),(4,7,3,0),(2,4,1,4),(5,3,7,8),(6,1,5,2),(1,7,5,7),(0,4,0,4),(5,1,2,7),(5,7,5,8),(5,6,6,5),(0,6,2,4),(4,2,3,1),(7,3,6,7)]⟩
]
private theorem ok_20 : wits_20.all checkWit = true := by decide +kernel

private def wits_21 : List Wit := [
  ⟨[3,3,3,5,5,5],[4,5,5,5,5],3,1,[(1,4,2,4),(4,3,3,2),(5,2,1,4),(5,0,3,0),(0,2,4,3),(5,4,4,3),(5,4,0,2),(2,3,3,1),(1,4,0,2),(0,1,0,4),(5,3,1,2)]⟩,
  ⟨[3,3,3,5,6,6],[4,4,4,4,5,5],4,4,[(5,1,2,3),(2,5,5,2),(0,2,0,5),(3,4,0,4),(4,0,0,3),(0,1,5,3),(4,5,1,3),(3,5,1,4),(3,5,1,5),(3,2,0,2),(4,5,1,4),(3,1,2,5)]⟩,
  ⟨[3,3,3,5,6,6,6],[4,4,4,4,4,4,4,4],4,1,[(1,2,6,3),(4,6,7,6),(4,1,2,6),(0,6,0,5),(6,0,4,0),(2,5,3,4),(6,3,0,5),(2,6,6,4),(0,5,4,5),(3,1,3,2),(5,3,7,3),(3,6,7,0),(3,5,2,5),(5,4,7,1),(5,4,2,1)]⟩,
  ⟨[3,3,4,4,4,4],[4,6,6,6],2,1,[(3,1,3,3),(4,3,3,2),(4,0,0,1),(5,5,2,0),(0,2,1,2),(3,4,3,1),(2,3,1,2),(4,5,2,0),(1,1,3,3),(5,0,0,2)]⟩,
  ⟨[3,3,4,4,4,4,4],[4,5,5,6,6],2,3,[(3,6,2,4),(4,3,1,0),(2,1,3,1),(3,1,1,4),(5,1,3,4),(6,4,1,4),(0,5,4,0),(0,4,4,2),(4,5,0,2),(0,3,2,0),(6,2,1,3),(5,6,2,3)]⟩,
  ⟨[3,3,4,4,4,4,4,4],[4,3,5,6,6,6],2,3,[(2,5,4,3),(3,5,3,0),(1,3,0,4),(3,4,1,4),(6,1,5,4),(7,4,2,5),(0,7,5,2),(4,6,5,1),(7,7,2,5),(0,5,2,0),(4,5,4,2),(3,6,3,1),(6,2,4,3),(0,1,5,0)]⟩,
  ⟨[3,3,4,4,4,4,4,4],[4,5,5,5,5,6],2,5,[(0,3,0,2),(7,3,4,2),(0,4,2,1),(2,4,3,5),(3,1,3,0),(7,6,1,4),(5,4,2,5),(6,3,3,4),(5,1,0,5),(2,1,3,5),(5,0,1,0),(7,6,4,4),(6,4,3,1),(7,5,2,1)]⟩,
  ⟨[3,3,4,4,4,4,4,4,4],[4,3,3,6,6,6,6],2,3,[(4,8,5,1),(6,5,6,5),(5,1,6,0),(6,7,6,4),(5,0,0,4),(4,7,5,3),(3,8,6,2),(5,3,4,5),(8,1,6,1),(4,1,1,0),(0,2,4,3),(4,0,0,3),(2,7,3,4),(3,6,4,2),(3,7,5,6),(8,6,2,5)]⟩,
  ⟨[3,3,4,4,4,4,4,4,4],[4,3,5,5,5,6,6],2,5,[(1,3,5,4),(6,3,5,2),(3,8,0,4),(0,4,0,1),(2,6,6,5),(5,0,1,2),(4,5,3,1),(8,7,3,6),(7,5,4,2),(0,3,2,0),(7,1,6,4),(1,2,6,5),(4,6,3,6),(5,8,4,3),(8,4,0,6),(7,6,2,3)]⟩,
  ⟨[3,3,4,4,4,4,4,4,4],[4,5,5,5,5,5,5],2,1,[(6,1,0,3),(8,0,4,0),(4,3,4,5),(5,6,3,6),(7,2,6,1),(3,7,1,4),(0,1,0,2),(7,5,6,2),(7,0,2,4),(4,1,2,3),(6,8,0,5),(4,8,3,4),(3,6,5,6),(5,4,2,5),(5,8,3,5),(3,2,1,6)]⟩,
  ⟨[3,3,4,4,4,4,4,4,4,4],[4,3,5,5,5,5,5,6],2,2,[(8,5,7,5),(9,2,2,5),(0,8,0,6),(4,9,3,4),(0,6,3,0),(5,9,5,4),(6,4,6,1),(5,1,7,7),(1,3,4,7),(6,3,0,1),(4,0,3,6),(6,7,6,3),(1,5,7,4),(3,8,7,0),(2,7,2,5),(7,9,2,3),(3,4,1,4),(7,8,6,5)]⟩,
  ⟨[3,3,4,4,4,4,4,4,4,4,4],[4,3,3,3,5,6,6,6,6],2,5,[(10,7,8,7),(7,0,4,0),(9,1,1,0),(4,1,1,7),(10,5,6,4),(3,5,5,6),(8,2,6,5),(5,8,8,5),(4,8,8,7),(9,0,0,3),(3,10,7,6),(6,9,2,3),(9,4,1,2),(4,6,2,8),(7,5,4,8),(6,10,4,8),(7,1,7,0),(8,3,6,7),(2,3,5,6),(0,6,3,4)]⟩,
  ⟨[3,3,4,4,4,4,4,4,4,4,4],[4,3,5,5,5,5,5,5,5],2,2,[(1,10,8,6),(1,9,6,2),(8,10,4,8),(5,4,4,1),(5,3,7,0),(3,0,3,0),(6,4,7,1),(5,10,7,4),(6,0,6,0),(4,7,4,5),(3,4,7,5),(3,7,3,5),(9,0,3,6),(9,8,8,3),(9,2,2,8),(8,7,5,4),(2,1,2,8),(6,10,7,6),(7,8,5,3),(5,6,1,0)]⟩,
  ⟨[3,3,4,4,4,4,4,6],[4,3,5,5,5,5,5],7,2,[(6,5,5,3),(5,3,3,4),(4,6,4,3),(6,5,6,4),(2,6,5,6),(3,2,3,5),(2,7,6,1),(1,7,0,2),(0,3,0,5),(1,4,4,2),(7,4,2,1),(2,4,1,3),(3,1,4,0),(5,0,5,6),(0,7,6,0)]⟩,
  ⟨[3,3,4,4,4,4,6],[4,3,5,5,5,6],6,5,[(3,5,3,2),(5,5,3,3),(4,2,2,4),(5,2,2,3),(3,1,0,1),(3,2,3,0),(1,0,0,5),(6,3,2,1),(0,2,0,4),(6,1,5,1),(4,0,5,4),(4,6,2,4),(6,4,4,5)]⟩,
  ⟨[3,3,4,4,4,5,5],[4,3,3,6,6,6],5,3,[(0,3,2,0),(6,2,5,0),(3,5,5,3),(5,6,4,5),(6,4,1,3),(6,1,1,4),(1,4,4,4),(5,4,4,3),(2,3,2,5),(4,1,1,4),(2,0,5,0),(0,2,5,2),(3,6,0,3)]⟩,
  ⟨[3,3,4,4,4,6],[4,3,5,6,6],5,3,[(2,2,4,2),(3,0,0,4),(5,3,3,0),(2,3,4,2),(5,1,4,1),(1,4,1,2),(4,0,3,0),(1,2,4,2),(4,3,3,2),(0,5,3,4),(5,4,1,0)]⟩,
  ⟨[3,3,4,4,4,6],[4,5,5,5,5],5,1,[(5,0,3,0),(0,2,2,3),(4,3,0,4),(2,5,4,1),(1,3,3,2),(3,2,4,3),(0,3,0,2),(1,4,4,2),(4,5,1,0),(4,2,1,2),(5,1,3,4)]⟩,
  ⟨[3,3,4,4,5,5],[4,5,5,5,5],4,1,[(1,5,3,2),(4,2,1,2),(1,5,2,4),(0,3,4,0),(3,2,3,1),(4,5,4,2),(0,2,3,0),(3,4,4,1),(3,5,0,3),(5,2,2,0),(0,1,3,4)]⟩,
  ⟨[3,3,4,4,5,5,5,5],[4,3,3,3,3,6,6,6],2,5,[(3,7,1,2),(6,3,6,2),(5,4,6,4),(4,0,6,7),(1,4,4,7),(4,3,7,1),(6,2,3,5),(7,5,6,5),(7,6,5,2),(3,7,6,7),(4,7,1,7),(6,0,0,6),(0,1,0,7),(1,5,4,0),(5,2,3,5),(5,6,3,0)]⟩,
  ⟨[3,3,4,4,6],[4,5,5,6],4,3,[(2,4,2,1),(3,4,2,3),(3,3,2,3),(2,1,1,0),(2,0,2,0),(2,1,1,1),(4,1,0,1),(4,0,0,3),(3,0,3,2)]⟩,
  ⟨[3,3,4,5,5],[4,5,5,6],3,3,[(4,2,1,1),(2,3,2,3),(4,3,2,0),(4,2,1,3),(3,1,3,0),(2,0,2,1),(4,0,0,1),(1,4,2,3),(1,0,0,2)]⟩,
  ⟨[3,3,4,5,5,5,5,5,5],[4,3,3,3,3,3,3,6,6,6],3,7,[(8,7,6,5),(4,8,1,9),(1,4,2,4),(6,3,9,7),(6,7,6,9),(2,7,8,5),(2,5,0,8),(4,6,8,1),(5,6,8,7),(5,7,8,0),(0,2,0,3),(7,0,9,0),(1,3,7,2),(8,2,5,3),(5,1,7,4),(4,5,4,8),(4,3,9,2),(0,8,9,3),(6,8,1,6)]⟩,
  ⟨[3,3,4,6],[4,6,6],3,1,[(0,1,1,2),(3,1,2,2),(2,0,0,2),(3,1,1,2),(2,3,0,1),(0,2,0,1),(3,2,0,2)]⟩,
  ⟨[3,3,4,6,6],[4,3,5,5,5],3,2,[(1,3,3,2),(3,0,0,1),(2,3,0,3),(0,4,1,4),(0,4,4,0),(4,1,2,4),(1,2,3,4),(4,2,4,3),(2,4,0,3),(4,3,2,1)]⟩
]
private theorem ok_21 : wits_21.all checkWit = true := by decide +kernel

private def wits_22 : List Wit := [
  ⟨[3,3,5,5],[4,6,6],2,1,[(0,3,0,1),(3,2,0,1),(0,2,2,1),(3,3,1,2),(2,1,2,0),(0,1,2,0),(3,1,2,2)]⟩,
  ⟨[3,3,5,5,5,5],[4,4,4,4,4,6],2,5,[(2,1,5,1),(3,4,2,5),(4,1,2,1),(5,3,4,3),(2,3,5,4),(5,3,3,0),(3,4,0,2),(5,0,0,4),(0,2,1,4),(5,5,3,3),(0,4,0,1),(4,1,5,2)]⟩,
  ⟨[3,3,5,5,5,5],[4,4,4,4,5,5],2,4,[(3,1,5,1),(5,1,1,2),(5,2,4,3),(4,2,5,4),(1,0,5,2),(5,3,1,3),(4,5,0,4),(4,0,0,2),(4,0,5,0),(3,3,3,1),(5,4,0,2),(2,3,5,3)]⟩,
  ⟨[3,3,5,5,5,5,5,5],[4,4,4,4,4,4,4,4,4],2,1,[(7,3,0,5),(3,4,7,5),(7,6,5,3),(1,6,8,6),(5,2,6,1),(1,0,4,8),(6,4,2,5),(5,6,6,2),(7,5,0,2),(0,3,0,8),(4,7,2,7),(3,4,3,7),(7,4,3,7),(5,0,4,0),(6,3,8,3),(2,5,4,1),(2,1,6,4)]⟩,
  ⟨[3,3,5,5,5,5,5,5,5,5],[4,3,3,3,3,3,3,3,3,6,6,6],2,9,[(8,6,6,7),(6,4,6,1),(3,6,5,7),(6,1,11,1),(3,4,10,8),(2,9,2,10),(9,7,4,2),(6,5,5,11),(1,4,9,1),(0,5,0,11),(5,3,5,3),(7,2,9,2),(8,3,3,8),(0,7,0,4),(1,7,11,9),(0,9,11,4),(9,5,10,0),(8,5,3,10),(8,4,6,8),(3,8,10,7),(9,7,0,11),(4,2,9,10)]⟩,
  ⟨[3,3,5,5,5,5,6],[4,4,4,4,4,4,4,4],6,1,[(4,3,5,3),(2,5,2,3),(2,0,7,0),(0,1,7,6),(5,5,2,4),(6,2,1,2),(6,3,0,4),(5,3,4,3),(3,0,0,6),(4,3,6,5),(2,4,3,7),(6,2,0,1),(4,1,6,5),(6,5,2,4),(1,4,5,7)]⟩,
  ⟨[3,3,5,5,6],[4,4,4,4,6],4,4,[(1,4,2,3),(2,4,2,1),(2,3,1,4),(1,3,2,0),(2,0,4,0),(4,0,4,1),(3,4,3,4),(0,3,0,1),(3,2,2,3),(1,2,0,3)]⟩,
  ⟨[3,3,5,5,6],[4,4,4,5,5],4,3,[(1,3,4,3),(0,2,0,4),(4,0,2,0),(2,0,2,4),(3,4,3,0),(2,1,1,4),(3,2,4,2),(2,3,1,0),(3,4,2,1),(1,4,1,3)]⟩,
  ⟨[3,3,5,5,6,6],[4,4,4,4,4,4,4],4,1,[(5,1,3,4),(3,5,5,4),(4,0,5,2),(2,2,6,2),(1,5,3,4),(2,3,0,6),(3,4,1,6),(5,0,5,0),(4,2,6,2),(5,1,3,3),(5,3,4,0),(4,3,5,1),(2,0,2,0)]⟩,
  ⟨[3,3,6,6],[4,3,5,6],2,3,[(2,1,2,3),(0,2,2,0),(3,1,2,1),(3,3,0,1),(0,2,3,2),(2,3,0,2),(3,1,3,1),(0,3,3,0)]⟩,
  ⟨[3,3,6,6],[4,4,4,6],2,3,[(2,3,2,0),(0,1,1,0),(2,1,1,2),(2,3,3,1),(3,3,2,3),(3,0,3,1),(0,2,3,0),(1,3,2,0)]⟩,
  ⟨[3,3,6,6],[4,4,5,5],2,2,[(2,1,3,1),(3,3,3,3),(2,3,1,0),(3,0,2,1),(1,0,0,1),(2,3,3,2),(3,1,3,0),(2,0,0,2)]⟩,
  ⟨[3,3,6,6,6],[4,3,4,4,4,5],2,5,[(2,0,4,1),(0,4,0,1),(1,3,0,3),(4,4,5,2),(4,2,1,5),(1,0,0,4),(4,3,2,0),(2,3,2,4),(1,3,3,4),(4,2,2,5),(3,3,3,3)]⟩,
  ⟨[3,3,6,6,6],[4,4,4,4,4,4],2,1,[(4,1,2,5),(4,4,3,5),(2,3,3,0),(2,0,1,0),(3,3,4,4),(1,0,2,0),(4,3,4,5),(3,4,3,4),(1,3,5,0),(0,2,1,2),(2,4,2,3)]⟩,
  ⟨[3,4,4,4,4,4,4,4,5],[4,3,3,3,5,6,6,6],8,5,[(7,3,7,7),(3,2,0,7),(5,2,7,3),(6,3,5,0),(0,6,0,1),(1,0,6,1),(4,5,4,6),(8,7,5,4),(1,8,2,4),(7,5,4,7),(8,6,2,5),(1,6,1,2),(1,4,4,6),(2,4,6,3),(4,5,6,3),(7,3,7,5),(0,2,0,6)]⟩,
  ⟨[3,4,4,4,4,4,4,5],[4,3,5,5,5,5,5],7,2,[(7,5,2,5),(7,6,5,0),(1,6,3,0),(1,5,3,5),(2,1,4,5),(2,4,1,6),(4,3,6,6),(2,3,4,6),(6,2,1,5),(6,4,1,3),(5,0,2,4),(3,5,3,4),(1,0,4,0),(4,3,3,6),(7,0,2,0)]⟩,
  ⟨[3,4,4,4,4,4,5],[4,3,3,6,6,6],6,3,[(0,1,2,5),(6,5,5,1),(4,6,1,3),(0,2,0,2),(3,0,0,5),(6,3,5,3),(3,5,3,5),(4,5,4,3),(1,2,0,4),(4,2,4,4),(4,5,4,1),(1,3,5,0),(1,2,2,4)]⟩,
  ⟨[3,4,4,4,4,4,5],[4,3,5,5,5,6],6,5,[(6,5,3,2),(0,5,0,4),(1,0,1,0),(5,3,0,3),(3,1,3,1),(1,3,4,0),(4,2,2,5),(6,4,5,2),(2,1,3,4),(6,2,5,3),(4,4,5,2),(0,3,4,1),(2,5,2,4)]⟩,
  ⟨[3,4,4,4,4,5],[4,3,5,6,6],5,3,[(4,2,4,1),(2,5,1,4),(4,1,3,2),(1,0,0,2),(1,3,2,3),(1,3,2,0),(5,3,4,3),(0,4,4,2),(3,2,0,4),(5,4,1,3),(2,0,4,0)]⟩,
  ⟨[3,4,4,4,4,5],[4,5,5,5,5],5,1,[(2,3,0,3),(4,2,3,2),(4,1,3,1),(5,1,1,2),(3,0,3,4),(0,2,4,0),(3,1,2,0),(0,1,3,0),(4,5,4,1),(2,5,2,4),(4,3,4,2)]⟩,
  ⟨[3,4,4,4,4,5,5,5],[4,3,3,3,3,6,6,6],5,5,[(1,3,7,1),(6,4,7,6),(5,2,6,5),(7,4,5,6),(1,0,3,0),(7,0,0,4),(6,1,1,3),(4,3,7,2),(6,3,6,1),(3,5,2,6),(6,0,3,4),(7,6,7,4),(2,7,6,0),(7,2,7,5),(5,4,2,5),(1,2,0,7)]⟩,
  ⟨[3,4,4,4,5],[4,5,5,6],4,3,[(1,0,0,1),(3,2,1,2),(2,3,2,1),(1,3,0,2),(4,1,2,3),(2,1,1,3),(3,4,0,2),(2,0,3,1),(0,4,0,3)]⟩,
  ⟨[3,4,4,4,5,5,5],[4,3,3,3,5,6,6],4,5,[(5,6,2,4),(5,5,4,4),(6,3,6,3),(4,3,3,5),(1,2,0,5),(0,6,4,6),(2,0,6,0),(6,1,2,1),(6,4,3,1),(2,3,5,6),(4,1,1,5),(0,5,4,0),(3,2,6,6),(1,5,0,2)]⟩,
  ⟨[3,4,4,4,5,5,5],[4,3,3,5,5,5,5],4,3,[(1,3,6,4),(4,2,0,6),(1,0,4,1),(2,1,5,1),(3,2,5,6),(5,0,0,4),(5,6,3,2),(5,6,5,4),(5,3,2,5),(2,0,0,1),(5,4,3,0),(6,1,5,6),(6,4,3,6),(3,6,4,2)]⟩,
  ⟨[3,4,4,4,5,5,5,5,5],[4,3,3,3,3,3,3,6,6,6],4,7,[(2,7,1,5),(7,3,0,8),(6,5,8,9),(1,8,9,2),(4,1,3,7),(3,4,3,0),(8,6,9,6),(2,8,5,2),(2,1,7,2),(1,3,3,9),(8,7,5,4),(2,0,7,1),(0,4,7,0),(8,5,6,4),(0,7,1,0),(5,7,8,4),(5,6,8,6),(6,3,9,8),(6,5,8,9)]⟩
]
private theorem ok_22 : wits_22.all checkWit = true := by decide +kernel

private def wits_23 : List Wit := [
  ⟨[3,4,4,5],[4,5,7],3,2,[(2,3,1,0),(0,2,1,0),(0,3,2,0),(1,1,2,2),(2,2,1,0),(1,3,2,1),(0,1,2,1)]⟩,
  ⟨[3,4,4,5],[4,6,6],3,1,[(3,1,0,2),(2,0,0,2),(2,1,1,0),(1,2,2,2),(0,3,1,0),(0,2,1,2),(1,3,1,2)]⟩,
  ⟨[3,4,4,5,5,5],[4,3,3,5,5,6],3,5,[(5,3,3,5),(2,5,0,3),(0,4,2,0),(2,5,3,5),(5,0,0,4),(3,4,3,1),(1,0,4,2),(2,1,5,4),(4,1,1,2),(4,5,4,3),(2,4,4,0),(1,3,1,5)]⟩,
  ⟨[3,4,4,5,5,5,5,5],[4,3,3,3,3,3,5,6,6],3,7,[(6,2,8,1),(6,4,8,5),(5,4,6,2),(3,2,8,7),(1,5,2,3),(1,4,2,4),(4,5,4,5),(4,7,8,6),(5,6,5,3),(3,7,7,0),(6,7,6,1),(6,1,6,3),(0,2,7,0),(5,1,6,4),(7,0,7,8),(3,0,8,0),(7,2,1,0)]⟩,
  ⟨[3,4,4,5,5,5,5,5],[4,3,3,3,3,5,5,5,5],3,5,[(1,2,1,8),(4,1,6,3),(0,4,7,0),(4,0,7,7),(3,2,5,8),(6,5,4,0),(6,1,3,1),(2,7,2,5),(0,5,7,0),(6,2,2,1),(7,3,6,5),(5,3,8,6),(6,7,4,2),(6,4,3,0),(1,7,8,6),(5,4,6,7),(5,7,8,4)]⟩,
  ⟨[3,4,4,5,5,5,5,5,5,5],[4,3,3,3,3,3,3,3,3,6,6,6],3,9,[(2,8,0,9),(3,8,9,11),(8,6,11,5),(1,9,6,11),(5,9,8,6),(5,7,8,2),(4,7,1,3),(0,4,10,4),(5,1,10,6),(2,8,5,10),(6,2,0,5),(4,9,7,1),(7,1,11,3),(6,9,11,7),(5,2,10,9),(0,8,0,10),(6,4,4,7),(3,7,11,2),(9,7,1,8),(1,4,10,3),(5,3,2,9),(6,0,4,0)]⟩,
  ⟨[3,4,4,5,6],[4,3,5,5,5],4,2,[(3,0,1,4),(3,3,4,3),(3,4,3,4),(2,4,0,2),(1,2,2,3),(3,2,1,3),(0,1,4,0),(1,4,4,2),(0,2,0,1),(4,1,0,3)]⟩,
  ⟨[3,4,5],[4,8],2,1,[(1,2,0,1),(2,0,1,1),(1,0,1,0),(1,1,0,1),(2,0,0,1)]⟩,
  ⟨[3,4,5,5,5],[4,3,3,6,6],2,3,[(4,1,3,1),(4,1,2,0),(3,0,0,4),(4,3,1,2),(3,2,4,3),(4,0,4,0),(1,3,3,2),(3,1,1,0),(0,2,4,4),(2,4,4,3)]⟩,
  ⟨[3,4,5,5,5],[4,3,5,5,5],2,2,[(1,3,4,3),(4,3,4,1),(1,2,2,3),(1,4,4,3),(2,4,2,0),(0,3,4,0),(1,4,3,2),(2,3,0,3),(3,0,4,1),(4,0,1,0)]⟩,
  ⟨[3,4,5,5,5,5,5],[4,3,3,3,3,5,5,6],2,7,[(0,6,3,0),(5,0,1,0),(0,1,1,3),(1,5,1,2),(6,3,0,4),(3,4,5,6),(4,4,6,5),(2,5,7,6),(3,5,7,0),(6,2,4,7),(1,6,3,5),(1,4,2,5),(3,6,5,7),(2,3,4,6),(5,4,2,6)]⟩,
  ⟨[3,4,5,5,5,5,5,5,5],[4,3,3,3,3,3,3,3,5,6,6],2,8,[(3,1,5,10),(6,4,10,4),(6,8,0,1),(5,8,1,6),(6,5,7,1),(4,3,10,3),(5,3,7,3),(8,2,8,6),(1,1,10,5),(5,2,9,6),(0,7,2,0),(7,8,9,8),(3,1,5,10),(4,0,2,4),(2,7,9,8),(4,7,2,9),(0,6,4,0),(4,5,9,3),(8,7,0,9),(3,6,7,10)]⟩,
  ⟨[3,4,5,5,5,5,5,5,5],[4,3,3,3,3,3,3,5,5,5,5],2,7,[(2,5,7,10),(5,0,0,7),(8,7,1,10),(8,5,6,10),(7,4,5,1),(6,4,3,2),(1,6,4,8),(6,3,8,9),(2,1,10,8),(0,2,7,8),(1,7,10,9),(4,3,0,2),(6,3,4,2),(3,0,0,8),(5,4,5,0),(3,1,4,9),(8,4,3,1),(8,6,3,9),(7,8,9,6),(7,5,6,5)]⟩,
  ⟨[3,4,5,5,5,5,5,5,5,5,5],[4,3,3,3,3,3,3,3,3,3,3,6,6,6],2,11,[(0,3,10,0),(6,0,0,8),(3,5,12,10),(5,7,12,3),(7,10,3,4),(9,7,13,7),(4,9,9,2),(1,4,6,2),(9,6,5,13),(4,8,11,1),(10,1,4,6),(10,5,13,3),(9,2,5,9),(5,6,8,13),(8,3,12,0),(7,8,13,12),(9,1,2,7),(4,10,6,1),(10,8,1,13),(2,4,9,11),(6,8,11,0),(2,6,5,11),(7,1,7,4),(3,3,12,12),(0,5,8,10)]⟩,
  ⟨[3,4,5,6],[4,3,5,6],3,3,[(1,2,3,2),(2,0,2,3),(0,1,2,0),(2,3,2,1),(0,3,3,0),(3,1,3,1),(2,3,2,0),(2,1,0,1)]⟩,
  ⟨[3,4,7],[4,5,5],2,1,[(1,2,1,0),(0,2,2,0),(1,2,2,1),(0,1,2,2),(2,2,0,1),(1,0,0,2)]⟩,
  ⟨[3,5,5,5],[4,3,5,6],1,3,[(2,0,1,0),(1,0,0,3),(3,1,2,0),(2,1,3,2),(3,2,1,2),(0,3,1,3),(3,2,3,2),(2,3,2,0)]⟩,
  ⟨[3,5,5,5],[4,4,4,6],1,3,[(2,0,2,0),(1,0,2,1),(3,1,1,3),(2,3,2,3),(0,2,1,0),(3,2,3,0),(3,1,2,3),(2,3,1,0)]⟩,
  ⟨[3,5,5,5],[4,4,5,5],1,2,[(1,2,1,3),(0,1,3,2),(2,3,1,0),(3,0,3,0),(0,3,0,2),(2,3,0,3),(1,3,1,2),(2,2,3,1)]⟩,
  ⟨[3,5,5,5,5,5],[4,3,3,3,3,6,6],1,5,[(2,0,3,2),(2,1,1,6),(3,1,6,5),(4,1,1,5),(4,0,2,0),(5,2,4,6),(3,0,0,3),(4,5,5,6),(5,3,0,6),(2,3,4,3),(5,3,4,5),(2,4,1,2),(4,5,6,0)]⟩,
  ⟨[3,5,5,5,5,5],[4,3,3,3,5,5,5],1,4,[(3,5,6,2),(3,2,2,6),(2,0,0,1),(2,3,6,4),(5,4,5,6),(1,3,5,4),(5,2,2,1),(4,0,3,0),(3,4,6,5),(2,1,0,4),(4,5,5,3),(1,4,0,5),(0,5,1,3)]⟩,
  ⟨[3,5,5,5,5,5],[4,3,4,4,4,4,5],1,6,[(3,2,5,4),(4,1,3,5),(2,1,5,6),(0,4,0,3),(3,5,4,1),(3,2,0,1),(3,0,2,0),(5,1,3,6),(5,0,2,3),(3,4,5,2),(5,4,4,2),(2,4,4,0),(2,5,6,1)]⟩,
  ⟨[3,5,5,5,5,5],[4,4,4,4,4,4,4],1,1,[(2,0,2,0),(4,4,2,6),(0,4,3,2),(5,4,3,6),(2,5,4,6),(2,1,4,5),(1,3,1,5),(5,3,3,5),(3,5,0,4),(4,2,6,2),(5,2,0,5),(1,3,4,1),(3,0,0,3)]⟩,
  ⟨[3,5,5,5,5,5,5,5],[4,3,3,3,3,3,3,5,5,6],1,9,[(3,4,2,8),(1,4,8,1),(4,6,6,1),(6,2,5,0),(2,3,2,0),(6,5,5,9),(3,7,3,7),(7,1,9,8),(7,5,9,3),(5,3,3,8),(3,0,0,7),(4,2,2,7),(5,2,4,5),(4,0,7,6),(5,7,8,4),(6,0,6,0),(2,7,4,7),(6,1,1,9)]⟩,
  ⟨[3,5,5,5,5,5,5,5,5,5],[4,3,3,3,3,3,3,3,3,3,5,6,6],1,11,[(5,3,8,11),(5,9,8,12),(4,2,5,12),(6,2,10,6),(2,4,12,6),(7,4,12,4),(7,3,9,0),(5,8,10,7),(4,9,12,5),(6,1,2,10),(3,8,9,1),(9,3,8,1),(1,0,2,11),(5,7,7,12),(6,4,6,4),(2,9,3,5),(6,0,0,2),(3,0,11,0),(9,8,1,3),(5,1,11,10),(8,7,9,7),(6,7,0,4),(8,2,3,10)]⟩
]
private theorem ok_23 : wits_23.all checkWit = true := by decide +kernel

private def wits_24 : List Wit := [
  ⟨[3,5,5,5,5,5,5,5,5,5],[4,3,3,3,3,3,3,3,3,5,5,5,5],1,9,[(7,2,6,2),(6,7,11,4),(6,3,8,4),(2,6,6,11),(2,5,1,5),(5,9,12,7),(8,4,12,10),(5,4,0,12),(6,7,6,10),(0,8,11,0),(3,5,1,7),(1,8,9,12),(5,0,5,0),(4,9,3,10),(2,0,11,5),(2,3,2,1),(7,3,2,4),(8,7,11,10),(3,9,8,7),(9,1,3,12),(6,9,8,10),(4,8,9,0),(4,1,9,3)]⟩,
  ⟨[3,5,5,5,5,5,5,5,5,5,5,5],[4,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6],1,13,[(10,7,14,11),(2,4,14,15),(2,9,2,13),(2,3,15,13),(3,6,1,15),(5,6,5,0),(7,5,8,5),(9,5,2,8),(9,8,3,6),(0,10,0,14),(9,7,8,6),(4,6,14,15),(7,8,6,11),(11,4,15,10),(5,0,0,4),(3,8,7,9),(9,1,3,13),(1,8,3,9),(5,2,4,2),(6,7,5,14),(3,10,1,7),(11,4,12,15),(1,3,13,9),(0,2,4,14),(11,11,12,10),(6,10,1,0),(10,8,7,11),(4,11,12,10)]⟩,
  ⟨[3,5,5,5,6],[4,3,4,4,4,5],4,5,[(3,1,1,2),(1,2,0,1),(4,0,0,4),(3,4,4,5),(4,2,5,3),(4,2,3,0),(0,1,2,0),(3,2,5,3),(1,3,4,2),(0,1,4,2),(2,3,1,3)]⟩,
  ⟨[3,5,5,5,6],[4,4,4,4,4,4],4,1,[(0,3,4,0),(3,2,2,5),(1,4,1,2),(2,1,2,3),(2,1,3,5),(4,3,4,2),(3,0,4,5),(1,4,1,0),(4,3,4,0),(0,1,5,0),(2,2,3,3)]⟩,
  ⟨[3,5,5,7],[4,4,4,4,4],3,1,[(1,1,4,4),(1,0,0,2),(2,3,2,1),(3,2,1,3),(0,2,3,0),(2,0,2,3),(3,1,4,0),(1,3,2,4),(3,2,0,3)]⟩,
  ⟨[3,5,6],[4,4,6],2,2,[(1,2,0,1),(2,1,1,2),(0,2,0,1),(0,2,2,1),(1,0,0,2),(1,1,2,0)]⟩,
  ⟨[3,5,6],[4,5,5],2,1,[(2,1,0,1),(1,1,0,1),(2,1,2,1),(0,1,2,0),(0,2,2,2),(2,0,2,0)]⟩,
  ⟨[3,5,6,6],[4,3,4,4,5],2,4,[(3,1,2,1),(0,3,1,2),(1,0,2,0),(1,1,0,0),(0,1,1,0),(3,3,2,3),(2,2,4,3),(3,2,4,3),(3,2,3,4)]⟩,
  ⟨[3,5,6,6],[4,4,4,4,4],2,1,[(0,1,4,2),(2,0,0,4),(1,3,4,3),(2,3,3,1),(3,1,3,2),(1,3,0,2),(1,0,2,0),(3,2,4,1),(3,2,3,0)]⟩,
  ⟨[3,5,8],[4,4,4,4],2,1,[(1,0,2,0),(2,1,0,3),(0,1,3,0),(2,2,3,2),(0,2,3,2),(2,1,1,0),(2,1,1,2)]⟩,
  ⟨[3,6,7],[4,4,4,4],2,1,[(1,0,3,2),(2,1,3,0),(2,1,0,1),(2,1,2,1),(0,2,0,3),(1,1,3,2),(2,0,0,2)]⟩,
  ⟨[3,9],[4,4,4],1,1,[(1,1,0,1),(0,1,2,2),(1,0,0,2),(1,0,2,0),(1,1,1,0)]⟩,
  ⟨[3,3,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6],[5,5,5,5,5,5,5,5,5,5,5,5],14,1,[(0,10,0,4),(3,5,4,6),(10,8,0,10),(4,11,10,7),(8,12,9,10),(12,15,9,5),(4,5,7,4),(11,13,5,7),(16,8,9,0),(16,1,1,3),(14,1,2,1),(15,13,7,3),(15,16,8,5),(7,9,8,11),(15,2,8,3),(6,3,6,11),(1,2,3,2),(2,7,2,8),(6,7,11,2),(0,3,4,11),(14,15,6,9),(16,14,9,1),(9,16,0,8),(14,6,6,2),(15,5,6,7),(10,4,10,4),(0,9,11,0),(16,13,5,3),(11,12,5,10)]⟩,
  ⟨[3,3,3,3,3,3,3,3,3,3,3,3,6,6,6],[5,4,5,5,5,5,5,5,5,5,5],12,2,[(11,5,10,6),(5,13,10,8),(3,4,6,7),(4,14,7,8),(12,14,4,3),(2,13,3,10),(14,11,6,4),(14,6,9,7),(8,9,5,9),(13,3,7,8),(2,8,3,5),(13,1,2,1),(0,9,5,0),(10,2,5,10),(14,3,8,6),(10,0,4,5),(1,7,0,1),(10,11,10,4),(12,0,0,4),(13,6,7,1),(14,8,3,9),(4,5,8,6),(13,12,3,2),(9,7,0,9),(12,1,0,2),(7,6,1,9)]⟩,
  ⟨[3,3,3,3,3,3,3,3,3,3,3,5,6,6],[5,5,5,5,5,5,5,5,5,5],12,1,[(4,13,3,0),(13,12,1,5),(12,5,5,4),(5,11,8,4),(11,1,6,9),(2,6,6,7),(6,9,7,2),(8,1,2,9),(5,10,5,8),(2,7,6,8),(0,13,3,0),(4,3,9,3),(13,12,1,5),(11,3,9,7),(4,8,9,0),(10,7,8,4),(13,13,1,0),(7,11,6,4),(11,2,7,8),(6,1,6,2),(8,0,0,2),(9,0,3,2),(10,12,5,4),(3,9,3,7)]⟩,
  ⟨[3,3,3,3,3,3,3,3,3,3,5,5,5,5],[5,5,5,5,5,5,5,5,5,5],10,1,[(7,8,4,9),(1,0,4,6),(5,2,2,9),(11,1,2,4),(6,11,2,8),(13,13,7,8),(12,10,7,1),(12,3,1,5),(4,13,3,8),(6,13,8,3),(8,9,0,9),(1,2,6,2),(3,10,1,5),(12,13,7,7),(9,4,3,0),(9,5,9,3),(7,2,9,6),(4,11,8,0),(7,11,6,4),(0,11,0,6),(5,6,3,2),(0,8,4,0),(10,12,7,5),(3,12,5,5)]⟩,
  ⟨[3,3,3,3,3,3,3,3,3,3,6,6,6],[5,3,5,5,5,5,5,5,5,5],10,2,[(5,6,7,1),(6,11,5,1),(11,7,3,5),(3,0,3,9),(1,12,9,8),(1,12,9,7),(3,10,3,6),(10,8,4,2),(2,4,4,8),(5,11,6,1),(12,0,0,9),(12,4,8,0),(5,12,6,7),(11,0,0,3),(11,8,2,0),(6,9,7,5),(10,7,3,4),(8,4,0,4),(11,10,2,6),(12,3,9,6),(2,7,5,4),(9,1,8,7),(9,2,8,5)]⟩,
  ⟨[3,3,3,3,3,3,3,3,3,3,6,6,6],[5,4,4,5,5,5,5,5,5,5],10,3,[(8,9,1,4),(12,11,1,6),(7,4,6,5),(1,11,9,7),(1,2,7,2),(7,0,5,0),(6,10,3,0),(11,0,7,5),(1,12,9,2),(11,3,9,8),(6,2,7,3),(7,5,6,0),(4,12,6,4),(8,4,5,4),(12,10,8,2),(10,2,3,2),(12,3,8,4),(9,3,9,4),(0,6,0,7),(11,5,8,6),(8,11,5,1),(12,9,9,1),(10,5,0,8)]⟩,
  ⟨[3,3,3,3,3,3,3,3,3,5,6,6],[5,4,5,5,5,5,5,5,5],10,2,[(9,0,7,0),(3,9,0,4),(9,4,4,1),(10,11,1,2),(1,10,2,3),(2,11,7,5),(7,6,6,3),(8,5,8,4),(10,4,1,5),(7,2,7,3),(8,6,8,6),(11,9,0,7),(0,3,0,6),(8,3,6,4),(0,7,6,7),(11,9,0,1),(10,2,5,3),(6,1,3,8),(4,5,4,5),(1,11,2,8),(5,11,8,5)]⟩,
  ⟨[3,3,3,3,3,3,3,3,5,5,5,5],[5,4,5,5,5,5,5,5,5],8,2,[(10,8,2,4),(5,8,3,2),(10,2,3,8),(6,11,0,8),(3,0,0,5),(6,10,0,3),(2,8,4,3),(5,10,2,8),(3,9,5,6),(1,9,1,7),(9,1,7,7),(7,4,1,6),(7,9,1,5),(10,0,4,0),(11,7,6,5),(0,11,4,5),(6,5,3,8),(11,3,0,6),(9,4,6,7),(1,4,7,1),(2,11,8,4)]⟩,
  ⟨[3,3,3,3,3,3,3,3,5,5,6],[5,5,5,5,5,5,5,5],10,1,[(8,10,5,0),(10,2,6,0),(3,0,5,3),(9,7,2,3),(10,3,1,5),(9,10,6,1),(1,5,6,2),(1,9,4,6),(8,6,5,7),(8,0,3,0),(9,4,2,4),(7,8,3,4),(9,3,3,1),(8,4,7,4),(2,5,6,7),(7,1,2,4),(6,2,7,0),(6,0,5,0),(5,4,7,2)]⟩,
  ⟨[3,3,3,3,3,3,3,3,6,6,6],[5,3,4,5,5,5,5,5,5],8,3,[(10,1,5,8),(7,5,3,8),(7,8,1,3),(10,4,0,2),(2,4,0,6),(0,9,0,4),(3,8,1,4),(9,8,4,7),(3,7,8,1),(6,10,6,7),(1,3,4,8),(9,6,7,2),(9,2,5,6),(9,10,6,0),(4,6,2,6),(0,1,4,5),(5,8,7,3),(2,0,0,5),(10,9,2,5),(5,10,7,8)]⟩,
  ⟨[3,3,3,3,3,3,3,3,6,6,6],[5,4,4,4,5,5,5,5,5],8,4,[(7,10,8,7),(10,8,8,4),(4,3,3,7),(9,4,0,7),(0,1,5,0),(9,5,1,5),(2,0,2,5),(1,4,3,0),(6,8,8,2),(3,5,3,1),(7,3,7,1),(6,0,2,0),(5,1,5,3),(8,2,6,2),(10,10,4,6),(9,7,1,8),(10,9,7,6),(2,9,6,5),(8,10,6,4),(9,6,8,0)]⟩,
  ⟨[3,3,3,3,3,3,3,5,6,6],[5,4,4,5,5,5,5,5],8,1,[(8,7,7,2),(5,9,4,2),(1,9,3,0),(3,6,0,5),(3,0,3,0),(4,7,5,7),(4,8,4,7),(6,7,6,5),(3,2,5,3),(9,0,0,6),(0,1,3,6),(2,9,3,4),(6,1,0,6),(9,7,2,7),(8,5,2,1),(5,8,1,4),(9,7,7,6),(2,4,5,4)]⟩,
  ⟨[3,3,3,3,3,3,5,5,5,5],[5,4,4,5,5,5,5,5],6,3,[(4,0,4,2),(0,8,4,0),(9,7,0,5),(6,4,3,4),(9,6,6,4),(1,2,7,5),(1,5,7,1),(9,7,6,7),(3,8,2,6),(8,0,0,2),(9,5,5,7),(8,7,0,6),(8,9,0,4),(3,6,6,3),(2,7,1,7),(7,1,5,1),(5,2,5,1),(3,4,2,3)]⟩
]
private theorem ok_24 : wits_24.all checkWit = true := by decide +kernel

private def wits_25 : List Wit := [
  ⟨[3,3,3,3,3,3,5,5,6],[5,4,5,5,5,5,5],8,2,[(7,8,1,3),(3,8,3,2),(7,6,6,1),(6,4,6,0),(1,3,4,2),(4,5,5,6),(7,5,3,5),(5,2,6,3),(7,6,5,4),(8,1,2,0),(0,8,0,1),(2,3,4,3),(0,4,0,5),(6,1,4,0),(7,2,6,4),(0,6,1,5)]⟩,
  ⟨[3,3,3,3,3,3,6,6],[5,5,5,5,5,5],6,1,[(7,5,3,3),(3,7,0,5),(4,0,2,0),(4,6,1,2),(0,3,0,4),(7,1,3,2),(6,3,4,5),(1,6,5,2),(0,7,2,4),(5,1,3,5),(2,6,1,4),(7,2,0,4),(2,4,0,1),(5,7,5,3)]⟩,
  ⟨[3,3,3,3,3,3,6,6,6],[5,3,4,4,5,5,5,5],6,4,[(2,1,3,0),(7,3,6,3),(8,7,4,7),(3,7,7,6),(4,0,5,0),(7,0,6,5),(6,8,2,4),(8,6,2,5),(4,5,0,1),(8,6,2,2),(7,1,6,3),(8,5,7,1),(0,1,6,0),(2,5,0,7),(8,4,5,1),(2,3,3,7),(7,6,5,4)]⟩,
  ⟨[3,3,3,3,3,3,6,6,6],[5,4,4,4,4,5,5,5],6,5,[(8,1,7,3),(8,0,0,6),(7,5,6,1),(7,0,0,0),(6,7,1,2),(4,6,5,1),(3,4,5,4),(5,4,1,4),(2,5,4,6),(6,3,5,7),(1,8,2,3),(0,7,6,0),(2,8,7,6),(3,2,4,7),(8,7,0,3),(1,6,7,2),(8,7,2,3)]⟩,
  ⟨[3,3,3,3,3,5,5,5],[5,5,5,5,5,5],5,1,[(3,7,0,3),(7,2,5,4),(6,0,0,4),(7,6,0,4),(4,0,2,4),(6,3,0,5),(2,4,4,3),(6,1,5,2),(5,4,3,2),(5,1,2,1),(7,5,3,1),(0,6,2,0),(3,2,3,5),(1,7,1,5)]⟩,
  ⟨[3,3,3,3,3,5,6,6],[5,4,4,4,5,5,5],6,4,[(6,4,6,5),(5,4,5,1),(2,6,4,3),(1,5,5,6),(6,5,3,6),(7,6,5,4),(0,7,2,0),(0,3,1,2),(7,1,5,2),(3,4,1,6),(7,5,0,3),(7,2,4,0),(7,2,3,0),(3,1,2,6),(5,0,1,0)]⟩,
  ⟨[3,3,3,3,5,5,5,5],[5,4,4,4,5,5,5],4,4,[(3,7,2,5),(7,3,5,3),(6,1,3,0),(2,5,0,1),(5,6,4,0),(4,5,4,6),(6,5,5,1),(4,6,1,4),(6,7,3,5),(0,1,2,0),(2,0,6,0),(5,7,5,6),(3,1,3,2),(2,4,1,6),(7,0,6,2)]⟩,
  ⟨[3,3,3,3,5,5,6],[5,4,4,5,5,5],6,3,[(1,5,4,3),(6,5,2,3),(1,6,0,3),(2,5,1,4),(3,5,5,1),(0,4,4,5),(4,0,5,0),(3,4,5,0),(0,1,4,0),(2,6,1,2),(6,3,0,1),(2,4,2,4),(4,5,2,5)]⟩,
  ⟨[3,3,3,3,6,6],[5,4,5,5,5],4,2,[(4,2,0,1),(2,0,4,0),(0,5,4,3),(4,3,1,3),(5,2,1,4),(5,3,0,1),(4,1,3,2),(1,5,4,2),(5,1,4,3),(0,3,3,0),(4,5,2,0)]⟩,
  ⟨[3,3,3,3,6,6,6],[5,3,4,4,4,5,5],4,5,[(1,6,1,3),(1,6,6,3),(6,5,0,5),(5,4,4,5),(4,0,4,6),(3,0,0,6),(3,6,3,6),(5,5,2,2),(2,0,0,4),(1,4,1,6),(2,5,2,0),(3,6,0,3),(6,4,1,5),(5,2,2,4)]⟩,
  ⟨[3,3,3,3,6,6,6],[5,4,4,4,4,4,5],4,6,[(4,5,3,2),(5,0,3,1),(4,3,4,2),(5,6,0,2),(6,5,5,1),(2,1,0,6),(5,6,1,5),(2,4,4,6),(2,6,0,4),(3,6,4,5),(0,1,3,0),(4,1,6,3),(6,3,5,2),(5,0,0,1)]⟩,
  ⟨[3,3,3,3,6,6,6,6],[5,3,4,4,4,4,4,4,4],4,2,[(7,5,5,1),(5,0,6,0),(4,0,3,0),(6,5,0,8),(7,5,7,6),(5,3,5,7),(4,1,3,2),(5,6,8,1),(2,7,6,4),(3,6,7,8),(3,6,8,5),(2,0,3,6),(7,6,1,7),(6,7,0,5),(2,1,4,3),(4,7,0,4),(4,1,4,2)]⟩,
  ⟨[3,3,3,5,5,5],[5,4,5,5,5],3,2,[(1,4,1,0),(0,4,0,3),(2,5,4,0),(3,5,2,1),(2,1,0,3),(0,5,4,0),(1,3,1,3),(3,4,3,2),(2,0,4,3),(5,4,4,1),(4,5,4,2)]⟩,
  ⟨[3,3,3,5,6],[5,5,5,5],4,1,[(3,4,3,2),(3,0,3,0),(2,0,3,2),(4,3,1,3),(1,2,0,2),(1,4,0,1),(3,1,1,2),(3,2,0,3),(0,4,0,2)]⟩,
  ⟨[3,3,3,5,6,6],[5,4,4,4,4,5],4,5,[(3,4,1,2),(5,2,2,4),(2,3,2,0),(3,4,1,3),(0,1,3,0),(1,3,1,3),(3,1,0,1),(4,5,5,2),(5,5,4,4),(0,5,5,0),(5,2,0,4),(0,4,5,3)]⟩,
  ⟨[3,3,3,5,6,6,6],[5,3,4,4,4,4,4,4],4,2,[(6,4,2,1),(6,1,4,6),(4,3,7,5),(3,5,0,3),(1,5,0,4),(3,5,4,7),(3,6,3,4),(0,6,6,5),(6,4,5,2),(1,5,0,6),(3,0,5,0),(5,0,0,6),(2,4,1,7),(5,2,3,7),(6,2,3,1)]⟩,
  ⟨[3,3,4,4,4,4],[5,5,6,6],2,2,[(0,5,1,3),(4,1,2,3),(5,3,1,3),(5,5,1,3),(4,3,2,1),(1,0,3,0),(3,2,0,2),(0,4,1,0),(3,4,3,0),(1,2,0,2)]⟩,
  ⟨[3,3,4,4,4,4,4],[5,3,6,6,6],2,2,[(3,5,4,4),(1,3,4,3),(5,0,0,1),(3,6,3,0),(5,4,4,1),(3,5,0,4),(2,6,2,0),(4,6,3,2),(4,1,4,3),(0,4,1,2),(2,0,2,0),(1,6,3,3)]⟩,
  ⟨[3,3,4,4,4,4,4],[5,5,5,5,6],2,4,[(0,5,3,1),(3,4,0,3),(5,3,4,3),(6,1,1,0),(5,6,1,2),(3,4,3,4),(0,3,3,0),(2,5,2,4),(6,0,0,1),(4,2,4,2),(1,4,0,2),(1,6,2,1)]⟩,
  ⟨[3,3,4,4,4,4,4,4],[5,3,5,5,6,6],2,4,[(1,7,3,3),(6,1,2,3),(6,5,0,5),(0,3,4,5),(5,0,0,5),(0,4,0,4),(3,7,5,2),(6,7,3,5),(7,1,3,2),(4,3,2,1),(4,2,4,1),(5,5,0,5),(3,2,1,4),(4,6,0,2)]⟩,
  ⟨[3,3,4,4,4,4,4,4],[5,5,5,5,5,5],2,1,[(5,1,3,4),(7,4,4,1),(7,2,5,1),(5,1,0,4),(6,3,3,2),(2,4,5,1),(5,4,4,0),(3,0,0,2),(0,4,5,0),(5,7,3,4),(3,1,3,0),(7,6,3,5),(3,6,2,2),(6,0,2,5)]⟩,
  ⟨[3,3,4,4,4,4,4,4,4],[5,3,3,5,6,6,6],2,4,[(1,6,2,6),(4,8,1,6),(4,7,6,5),(8,3,4,5),(6,0,0,2),(5,0,3,0),(4,5,0,1),(0,1,2,3),(2,5,4,3),(8,6,5,6),(3,1,6,3),(3,7,5,6),(5,8,4,1),(7,4,5,0),(7,6,5,0),(3,2,4,3)]⟩,
  ⟨[3,3,4,4,4,4,4,4,4],[5,3,5,5,5,5,6],2,6,[(2,4,4,6),(5,4,5,6),(8,1,1,5),(6,3,4,2),(6,8,2,1),(0,8,2,0),(7,3,4,3),(4,8,0,5),(7,3,3,3),(4,6,0,4),(0,1,5,0),(0,5,5,2),(3,5,3,2),(6,1,0,1),(5,7,6,3),(7,2,4,6)]⟩,
  ⟨[3,3,4,4,4,4,4,4,4,4],[5,3,3,3,6,6,6,6],2,4,[(8,3,4,6),(5,8,1,5),(9,6,0,5),(6,4,7,2),(5,6,2,5),(1,7,0,3),(2,3,4,7),(3,7,3,7),(0,6,7,0),(5,9,1,5),(8,9,1,6),(0,1,6,0),(9,7,6,0),(2,4,4,7),(5,4,2,5),(3,1,6,3),(8,4,4,5),(0,7,6,7)]⟩,
  ⟨[3,3,4,4,4,4,4,4,4,4],[5,3,5,5,5,5,5,5],2,2,[(6,5,1,5),(6,3,0,1),(4,3,3,6),(1,9,3,2),(8,7,7,6),(9,7,7,4),(9,2,2,4),(3,5,3,1),(2,1,2,4),(5,1,4,3),(4,6,0,7),(8,4,0,6),(5,7,4,5),(0,7,6,5),(6,8,5,7),(8,0,5,0),(0,3,6,0),(4,9,7,3)]⟩
]
private theorem ok_25 : wits_25.all checkWit = true := by decide +kernel

private def wits_26 : List Wit := [
  ⟨[3,3,4,4,4,4,5,5],[5,3,3,3,6,6,6],6,4,[(5,3,5,2),(5,3,0,1),(1,7,5,4),(7,5,1,2),(7,2,4,0),(1,6,6,4),(6,4,6,6),(0,4,3,5),(1,4,6,5),(2,4,3,6),(0,2,3,0),(2,6,4,6),(7,3,5,1),(7,3,2,0),(0,5,0,5)]⟩,
  ⟨[3,3,4,4,4,4,6],[5,3,5,5,5,5],6,2,[(2,5,1,3),(3,2,1,0),(4,3,5,0),(1,4,4,4),(1,4,5,4),(4,0,0,4),(2,5,3,3),(0,1,5,4),(5,6,3,2),(2,6,3,0),(6,3,5,2),(3,5,2,1),(6,0,5,0)]⟩,
  ⟨[3,3,4,4,4,5,5,5,5],[5,3,3,3,3,3,6,6,6],5,6,[(3,7,3,4),(3,6,7,7),(8,6,8,6),(8,2,5,8),(3,1,7,3),(0,2,5,0),(5,7,0,6),(8,5,6,2),(3,6,7,4),(1,4,1,7),(0,4,8,0),(0,8,5,8),(7,4,1,0),(5,2,2,0),(8,2,8,2),(1,7,3,1),(6,7,6,4),(6,4,8,7)]⟩,
  ⟨[3,3,4,4,4,6],[5,3,5,5,6],5,4,[(3,0,1,0),(3,0,3,0),(4,2,3,2),(1,4,4,2),(1,2,2,2),(0,5,3,1),(4,3,3,0),(5,4,0,4),(2,1,4,2),(5,3,1,0),(2,5,3,4)]⟩,
  ⟨[3,3,4,4,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,6,6,6],2,8,[(9,6,2,3),(4,6,0,1),(5,4,8,5),(4,2,0,8),(8,6,10,3),(9,1,4,6),(3,1,6,9),(3,4,9,1),(5,9,4,7),(3,9,2,6),(8,4,9,5),(6,3,2,1),(5,8,7,5),(0,6,10,0),(0,7,0,10),(7,5,8,9),(7,2,8,0),(5,1,4,9),(9,8,7,3),(8,7,9,10),(0,7,10,10)]⟩,
  ⟨[3,3,4,4,6],[5,3,6,6],4,2,[(2,4,2,1),(2,1,1,3),(0,3,2,3),(3,1,0,3),(3,0,0,3),(4,1,0,1),(4,2,3,0),(4,3,3,2),(0,2,2,0)]⟩,
  ⟨[3,3,4,4,6],[5,5,5,5],4,1,[(3,4,2,1),(0,2,3,2),(2,4,0,2),(3,2,2,3),(1,0,0,3),(1,3,0,1),(4,3,0,3),(2,0,2,0),(4,1,3,1)]⟩,
  ⟨[3,3,4,5,5],[5,3,6,6],3,2,[(4,3,0,3),(0,3,0,2),(2,4,1,3),(3,2,2,3),(2,4,0,2),(0,1,0,3),(0,4,2,3),(2,1,0,1),(4,1,3,1)]⟩,
  ⟨[3,3,4,5,5],[5,5,5,5],3,1,[(4,2,2,1),(4,3,1,0),(4,1,3,2),(4,2,0,2),(2,3,3,1),(3,0,0,3),(0,1,2,0),(1,2,0,3),(4,0,2,3)]⟩,
  ⟨[3,3,4,5,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,3,3,6,6,6],2,10,[(6,4,3,4),(6,10,3,2),(6,1,10,4),(1,7,10,11),(4,9,7,12),(1,4,4,11),(7,8,1,11),(7,6,2,5),(5,4,11,12),(3,5,0,6),(3,3,0,6),(0,5,0,9),(8,10,1,8),(5,9,9,12),(3,8,11,0),(9,0,9,12),(10,7,2,1),(5,3,6,11),(2,6,10,5),(0,8,12,0),(7,2,10,5),(9,10,7,8),(9,8,12,8),(4,10,3,7)]⟩,
  ⟨[3,3,4,6],[5,5,6],3,2,[(2,1,1,0),(0,3,0,1),(0,3,2,0),(3,1,2,0),(2,0,1,2),(2,1,1,2),(3,2,1,0)]⟩,
  ⟨[3,3,5,5],[5,5,6],2,2,[(2,1,1,2),(2,0,2,0),(3,2,1,0),(1,3,2,1),(0,3,0,2),(0,3,0,0),(1,3,1,1)]⟩,
  ⟨[3,3,5,5,5,5],[5,3,3,3,6,6],2,4,[(4,0,5,4),(5,2,0,4),(2,5,0,0),(1,3,5,2),(1,5,5,1),(0,5,0,5),(4,3,3,2),(2,0,0,4),(1,4,1,2),(3,3,3,5),(5,4,4,1),(4,3,5,3)]⟩,
  ⟨[3,3,5,5,5,5],[5,3,4,4,4,6],2,5,[(4,3,3,4),(3,4,3,5),(2,3,5,1),(5,4,0,3),(2,5,5,2),(5,3,0,4),(5,1,2,4),(4,1,4,0),(4,5,5,3),(3,0,1,0),(0,1,2,0),(2,0,2,1)]⟩,
  ⟨[3,3,5,5,5,5],[5,4,4,4,4,5],2,5,[(0,3,1,2),(3,4,2,5),(0,1,0,1),(5,1,4,0),(2,4,5,4),(4,5,3,4),(4,3,0,2),(5,5,3,3),(2,1,1,4),(2,3,5,1),(0,3,2,0),(5,4,0,3)]⟩,
  ⟨[3,3,5,5,5,5,5,5],[5,3,4,4,4,4,4,4,4],2,2,[(7,6,5,7),(7,6,4,7),(3,6,7,5),(6,4,4,0),(4,5,3,1),(5,2,3,2),(4,1,3,0),(1,2,8,3),(1,0,8,0),(7,3,4,6),(4,7,5,1),(7,5,6,1),(3,4,4,5),(2,5,2,8),(5,0,8,6),(0,3,6,0),(3,6,7,0)]⟩,
  ⟨[3,3,5,5,5,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,3,3,3,3,6,6,6],2,12,[(9,3,1,4),(3,7,4,9),(10,7,5,9),(10,3,6,9),(3,1,6,7),(11,1,0,7),(0,8,0,2),(6,0,14,2),(5,8,11,14),(8,11,14,13),(2,4,3,13),(11,3,1,7),(6,2,12,3),(5,9,12,8),(4,6,14,3),(5,6,11,12),(4,5,10,14),(5,7,10,8),(4,10,13,5),(6,8,11,2),(7,4,10,5),(11,9,13,1),(10,1,6,0),(0,11,0,14),(7,9,8,4),(10,8,0,13),(2,9,12,13)]⟩,
  ⟨[3,3,5,5,5,5,6],[5,3,4,4,4,4,4,4],6,2,[(6,5,6,4),(5,2,3,1),(3,2,7,1),(3,6,7,2),(1,2,5,0),(4,6,4,7),(3,4,6,4),(2,4,5,7),(5,1,0,3),(0,2,0,3),(4,5,6,0),(0,4,0,5),(6,3,6,2),(1,0,3,5),(3,5,1,4)]⟩,
  ⟨[3,3,5,5,6],[5,3,4,4,6],4,4,[(4,1,2,0),(2,3,0,3),(3,0,4,1),(1,0,0,4),(2,3,1,3),(0,2,1,0),(1,4,4,2),(3,4,4,2),(2,2,3,3),(4,3,0,2)]⟩,
  ⟨[3,3,5,5,6],[5,4,4,4,5],4,4,[(2,3,1,2),(1,2,1,0),(4,3,2,0),(4,0,4,3),(3,4,4,2),(3,2,2,1),(2,0,0,3),(1,4,3,0),(1,2,1,3),(3,0,4,0)]⟩,
  ⟨[3,3,5,5,6,6],[5,3,4,4,4,4,4],4,2,[(0,2,6,1),(1,3,6,0),(3,1,0,5),(3,5,4,0),(2,4,2,3),(4,2,2,5),(4,5,3,4),(1,2,5,6),(5,5,3,4),(5,2,1,3),(5,0,1,0),(4,3,5,4),(3,0,6,0)]⟩,
  ⟨[3,3,6,6],[5,3,4,6],2,3,[(0,1,2,0),(2,3,0,2),(1,3,0,1),(3,2,1,3),(0,3,3,0),(3,2,3,0),(2,1,2,1),(0,3,2,3)]⟩,
  ⟨[3,3,6,6],[5,3,5,5],2,2,[(3,0,1,0),(3,2,2,3),(1,2,2,3),(3,3,0,0),(3,1,2,1),(0,1,1,3),(2,3,3,0),(2,0,3,0)]⟩,
  ⟨[3,3,6,6],[5,4,4,5],2,3,[(0,1,2,1),(2,1,2,0),(3,3,3,0),(3,2,3,2),(2,0,0,1),(3,0,2,0),(1,3,0,1),(3,2,1,3)]⟩,
  ⟨[3,3,6,6,6],[5,3,4,4,4,4],2,2,[(2,3,4,3),(1,2,5,2),(2,3,3,5),(4,3,5,1),(4,3,4,0),(4,4,0,0),(1,2,2,4),(0,3,1,3),(1,4,5,4),(4,0,1,0),(3,0,0,3)]⟩
]
private theorem ok_26 : wits_26.all checkWit = true := by decide +kernel

private def wits_27 : List Wit := [
  ⟨[3,4,4,4,4,4,4,5],[5,3,3,3,6,6,6],7,4,[(7,5,5,4),(1,2,0,5),(5,1,5,6),(7,4,1,4),(4,2,6,2),(7,6,1,5),(6,0,0,6),(0,3,0,3),(4,6,1,6),(3,5,3,4),(6,1,5,0),(5,0,3,6),(3,2,2,0),(1,2,5,6),(3,4,2,4)]⟩,
  ⟨[3,4,4,4,4,4,5],[5,3,3,5,6,6],6,4,[(5,5,5,5),(5,3,0,5),(6,3,3,1),(1,6,1,4),(5,4,5,0),(1,4,2,5),(2,4,2,3),(0,4,0,3),(3,2,0,3),(2,0,4,0),(1,2,2,4),(6,0,4,3),(3,1,5,1)]⟩,
  ⟨[3,4,4,4,4,4,5],[5,3,5,5,5,5],6,2,[(0,5,3,0),(3,0,3,4),(3,1,3,4),(1,4,5,1),(4,6,5,0),(0,4,0,4),(5,2,2,3),(5,2,5,0),(1,2,5,3),(5,6,5,2),(3,4,1,4),(3,1,4,1),(2,6,0,2)]⟩,
  ⟨[3,4,4,4,4,4,5,5,5],[5,3,3,3,3,3,6,6,6],6,6,[(6,4,8,6),(0,8,6,1),(7,8,2,1),(0,7,0,1),(2,3,5,0),(3,2,8,7),(7,2,7,0),(1,8,3,2),(3,5,5,7),(7,1,4,2),(4,1,4,8),(5,8,7,3),(3,6,0,8),(5,1,3,8),(2,5,5,8),(4,8,7,6),(4,7,7,4),(6,0,0,6)]⟩,
  ⟨[3,4,4,4,4,5],[5,3,5,5,6],5,4,[(2,3,3,2),(0,2,3,0),(1,4,4,3),(3,4,4,2),(2,0,0,0),(0,1,0,3),(3,4,3,1),(5,1,4,2),(5,3,1,4),(1,2,2,0),(4,5,2,1)]⟩,
  ⟨[3,4,4,4,4,5,5,5],[5,3,3,3,3,5,6,6],5,6,[(0,1,7,2),(7,3,0,7),(6,3,6,0),(4,5,6,5),(4,1,5,7),(3,5,6,3),(7,0,7,0),(4,6,1,6),(4,2,1,7),(2,3,7,3),(1,7,2,4),(6,7,0,4),(2,5,5,3),(2,6,1,5),(6,1,4,5),(0,7,0,2)]⟩,
  ⟨[3,4,4,4,4,5,5,5,5,5],[5,3,3,3,3,3,3,3,6,6,6],1,8,[(5,1,8,0),(3,1,0,8),(5,2,7,10),(9,8,10,3),(8,2,10,5),(5,4,9,8),(4,6,4,6),(7,5,9,7),(9,6,2,3),(3,4,8,4),(6,3,1,4),(8,4,6,9),(6,0,2,1),(6,8,3,6),(0,9,2,0),(2,7,7,5),(3,0,1,0),(5,9,0,10),(8,7,5,9),(7,7,9,9),(2,9,10,10)]⟩,
  ⟨[3,4,4,4,5],[5,3,6,6],4,2,[(4,2,1,2),(1,4,1,3),(2,0,3,0),(4,0,3,2),(3,1,3,0),(3,0,0,2),(3,2,0,2),(1,3,3,0),(1,2,1,3)]⟩,
  ⟨[3,4,4,4,5],[5,5,5,5],4,1,[(1,3,1,0),(3,0,3,0),(0,1,2,0),(3,4,0,3),(1,2,2,3),(4,3,0,1),(2,0,2,3),(4,1,3,1),(2,2,2,2)]⟩,
  ⟨[3,4,4,4,5,5,5],[5,3,3,3,5,5,6],4,6,[(3,5,2,5),(1,0,5,1),(3,6,2,4),(5,4,4,6),(0,3,0,5),(6,5,6,2),(2,6,0,4),(1,2,1,3),(5,3,4,0),(1,4,3,6),(0,2,1,0),(2,4,4,3),(5,6,5,0),(1,6,6,5)]⟩,
  ⟨[3,4,4,4,5,5,5,5,5],[5,3,3,3,3,3,3,5,6,6],4,8,[(2,4,4,3),(1,2,1,9),(8,7,7,9),(0,1,2,9),(8,6,7,0),(3,6,6,5),(3,5,6,8),(1,7,7,2),(6,5,7,6),(4,5,8,3),(3,7,0,5),(2,5,3,1),(6,7,5,9),(4,8,4,8),(7,0,0,2),(3,8,0,8),(5,1,7,1),(6,0,9,0),(8,2,9,4)]⟩,
  ⟨[3,4,4,4,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,3,3,6,6,6],4,10,[(4,5,4,5),(9,5,4,7),(6,9,7,12),(1,5,5,12),(1,10,2,10),(5,6,11,7),(8,8,9,11),(8,0,11,0),(7,8,9,11),(7,10,0,8),(1,2,12,2),(3,2,6,3),(2,10,2,6),(7,8,9,0),(6,0,11,1),(4,9,4,10),(7,9,8,12),(6,3,3,1),(4,1,10,5),(7,5,12,11),(3,0,1,0),(9,10,8,10),(2,6,3,12),(3,10,6,0)]⟩,
  ⟨[3,4,4,5],[5,5,6],3,2,[(0,3,1,2),(0,2,0,1),(2,3,0,1),(2,2,1,1),(3,1,0,2),(1,0,0,2),(1,1,2,0)]⟩,
  ⟨[3,4,4,5,5,5],[5,3,3,3,6,6],3,4,[(5,4,0,3),(1,0,5,0),(4,0,5,5),(4,2,4,3),(1,3,5,2),(3,5,2,4),(4,0,0,5),(2,1,0,1),(2,5,4,0),(3,4,4,5),(1,5,2,1),(2,5,1,3)]⟩,
  ⟨[3,4,4,5,5,5],[5,3,3,5,5,5],3,3,[(2,5,5,2),(5,4,1,3),(0,1,0,5),(0,4,4,0),(2,3,0,2),(5,3,2,3),(4,1,1,5),(2,1,0,4),(4,2,5,4),(5,1,1,4),(3,4,0,3),(5,0,5,4)]⟩,
  ⟨[3,4,4,5,5,5,5,5],[5,3,3,3,3,3,5,5,6],3,8,[(0,7,0,6),(2,3,6,8),(0,1,1,6),(7,1,3,7),(6,6,0,4),(3,7,6,7),(0,5,0,1),(4,2,7,5),(2,4,8,5),(6,5,2,4),(6,7,0,2),(5,7,2,3),(6,5,4,0),(2,1,7,6),(3,4,7,8),(4,4,5,8),(1,5,3,1)]⟩,
  ⟨[3,4,4,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,3,5,6,6],3,10,[(7,2,9,5),(8,9,9,8),(3,9,3,10),(8,2,0,9),(5,3,4,3),(5,6,1,2),(6,4,2,7),(8,1,0,11),(0,1,0,6),(4,3,4,10),(0,8,8,6),(7,4,5,7),(1,8,6,11),(4,5,2,4),(6,1,11,11),(0,9,0,8),(9,2,0,10),(5,9,3,9),(6,7,7,11),(5,7,1,9),(6,7,1,11),(2,4,10,5)]⟩,
  ⟨[3,4,4,5,5,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,3,3,3,3,6,6,6],3,12,[(10,5,9,7),(5,8,7,14),(8,11,8,3),(0,9,14,4),(0,2,4,0),(10,1,10,13),(4,11,12,5),(6,5,13,6),(7,6,6,1),(3,7,11,1),(4,7,11,2),(9,5,13,14),(10,8,13,7),(6,8,8,13),(5,7,6,9),(2,9,4,14),(9,1,0,13),(11,2,3,0),(2,8,14,3),(6,11,12,8),(11,1,0,5),(3,4,11,12),(4,10,10,2),(3,6,12,1),(10,7,2,9),(0,9,14,0),(4,1,5,10)]⟩,
  ⟨[3,4,5],[5,7],2,1,[(1,1,1,1),(0,2,0,1),(2,0,0,0),(0,1,1,0),(2,1,1,0)]⟩,
  ⟨[3,4,5,5,5],[5,3,3,5,6],2,4,[(2,1,4,2),(2,4,0,2),(1,3,4,3),(0,2,4,0),(1,3,1,3),(4,3,0,1),(4,3,0,3),(3,0,3,4),(4,0,0,3),(4,1,2,1)]⟩,
  ⟨[3,4,5,5,5,5,5],[5,3,3,3,3,3,6,6],2,6,[(3,2,6,7),(2,5,6,4),(3,0,0,2),(5,4,5,7),(0,6,2,7),(2,4,7,4),(3,6,0,7),(4,1,5,3),(3,1,6,1),(6,1,3,1),(0,5,7,0),(3,6,1,2),(4,5,4,0),(5,1,6,5),(6,4,0,3)]⟩,
  ⟨[3,4,5,5,5,5,5],[5,3,3,3,3,5,5,5],2,5,[(1,0,3,0),(1,6,3,1),(6,1,6,0),(0,5,6,0),(5,2,5,2),(4,2,5,7),(3,6,4,0),(3,2,2,7),(4,6,1,4),(1,4,1,6),(4,3,4,7),(5,4,6,5),(6,0,3,6),(3,5,2,7),(3,5,7,0)]⟩,
  ⟨[3,4,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,5,5,6],2,10,[(4,8,2,9),(7,4,6,0),(0,3,0,10),(6,8,3,8),(7,8,9,8),(7,5,6,7),(5,8,4,2),(6,7,8,7),(8,1,3,4),(7,2,9,0),(1,6,8,5),(1,6,8,3),(3,4,9,1),(4,0,1,0),(5,4,6,2),(3,0,10,1),(2,3,10,9),(2,3,10,0),(1,5,4,5),(6,5,5,7)]⟩,
  ⟨[3,4,5,5,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,3,3,3,5,6,6],2,12,[(9,4,13,4),(1,4,6,4),(1,6,7,1),(5,9,10,0),(6,3,11,2),(2,7,13,12),(1,3,7,6),(8,10,12,5),(8,7,12,8),(1,9,1,4),(6,9,1,0),(3,4,11,6),(6,3,7,11),(5,8,5,13),(10,7,8,3),(3,0,2,11),(2,8,9,13),(5,4,13,0),(7,5,3,10),(8,10,8,9),(10,2,12,9),(9,7,10,13),(10,5,3,5),(0,6,0,2),(0,4,0,11)]⟩,
  ⟨[3,4,5,6],[5,3,5,5],3,2,[(2,1,3,1),(3,1,0,1),(1,0,3,0),(2,3,0,1),(1,2,3,3),(3,0,0,2),(2,0,3,2),(3,2,2,0)]⟩
]
private theorem ok_27 : wits_27.all checkWit = true := by decide +kernel

private def wits_28 : List Wit := [
  ⟨[3,5,5,5],[5,3,4,6],1,3,[(2,2,2,2),(2,3,1,2),(3,2,2,3),(3,0,0,0),(1,2,1,3),(3,0,3,0),(0,1,0,3),(1,3,1,0)]⟩,
  ⟨[3,5,5,5],[5,3,5,5],1,2,[(3,1,0,2),(0,1,0,3),(3,2,3,0),(3,0,0,1),(1,2,3,2),(3,2,1,0),(2,0,1,3),(3,2,3,2)]⟩,
  ⟨[3,5,5,5],[5,4,4,5],1,3,[(0,2,3,0),(2,3,0,2),(1,3,1,2),(2,1,3,2),(3,2,1,0),(1,0,1,3),(3,3,2,0),(0,2,1,0)]⟩,
  ⟨[3,5,5,5,5,5],[5,3,3,3,3,5,6],1,6,[(3,0,0,5),(5,4,0,2),(0,5,4,0),(3,5,2,1),(1,4,0,6),(4,2,5,3),(5,2,4,6),(1,5,1,6),(2,0,5,4),(2,4,5,6),(3,4,2,3),(1,3,0,1),(3,2,5,3)]⟩,
  ⟨[3,5,5,5,5,5],[5,3,4,4,4,4,4],1,2,[(5,3,3,4),(2,5,6,4),(0,2,0,6),(3,5,0,1),(4,3,3,0),(3,1,5,4),(4,3,1,5),(0,5,0,3),(2,1,2,4),(2,1,2,5),(0,4,3,6),(5,4,6,1),(2,4,0,5)]⟩,
  ⟨[3,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,6,6],1,8,[(7,4,8,4),(4,6,1,0),(7,0,3,2),(2,4,4,0),(3,2,6,5),(5,6,1,9),(1,6,9,8),(3,7,2,5),(6,0,3,0),(6,7,8,3),(1,4,8,7),(2,7,4,5),(2,3,0,9),(5,4,1,7),(5,1,7,9),(5,3,6,9),(0,3,2,0),(2,5,9,6)]⟩,
  ⟨[3,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,5,5,5],1,7,[(5,4,4,2),(3,5,0,3),(5,2,5,2),(7,0,0,9),(7,6,9,9),(6,7,7,9),(5,4,5,3),(6,1,7,1),(1,3,1,6),(7,1,7,6),(7,3,0,6),(2,4,8,2),(0,2,0,8),(6,0,9,8),(2,4,4,5),(2,5,0,4),(4,3,8,3),(6,3,1,8)]⟩,
  ⟨[3,5,5,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,3,3,5,5,6],1,10,[(5,6,6,11),(8,5,4,12),(8,8,12,12),(2,8,7,12),(1,3,1,11),(3,7,9,1),(3,0,5,11),(0,4,0,5),(9,4,3,8),(9,2,7,8),(5,0,0,11),(7,1,10,1),(2,7,9,12),(5,7,0,12),(8,9,7,4),(6,4,3,0),(2,3,2,9),(9,6,6,3),(4,2,2,8),(6,1,11,10),(9,5,4,6),(7,6,0,10),(3,4,2,5)]⟩,
  ⟨[3,5,5,5,5,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,3,3,3,3,3,5,6,6],1,14,[(9,5,5,15),(4,8,6,15),(8,4,11,14),(8,10,15,4),(10,7,8,13),(3,9,12,0),(11,0,0,7),(11,3,1,2),(5,3,5,0),(6,9,15,12),(6,3,12,1),(4,5,15,13),(1,10,10,13),(0,7,9,7),(7,11,7,3),(6,10,8,15),(1,2,10,14),(4,2,6,11),(1,4,13,14),(9,3,5,2),(7,5,13,9),(2,8,14,6),(6,7,3,8),(2,10,4,10),(6,11,3,1),(5,0,0,9),(11,9,0,2),(2,8,11,4)]⟩,
  ⟨[3,5,5,5,6],[5,3,4,4,4,4],4,2,[(3,0,4,0),(3,1,3,0),(1,4,2,5),(3,2,4,3),(2,4,4,0),(2,0,0,5),(3,1,1,3),(4,1,0,2),(4,0,5,4),(2,1,1,5),(3,2,3,1)]⟩,
  ⟨[3,5,6],[5,3,6],2,2,[(1,2,1,2),(1,0,0,0),(2,1,2,1),(1,1,0,1),(0,2,0,2),(2,0,2,0)]⟩,
  ⟨[3,5,6],[5,4,5],2,2,[(2,0,2,0),(1,0,2,0),(1,1,1,1),(0,2,0,0),(1,2,1,2),(2,1,1,0)]⟩,
  ⟨[3,5,6,6],[5,3,4,4,4],2,2,[(1,2,2,0),(1,2,3,2),(0,1,0,3),(3,0,4,3),(3,3,4,1),(0,2,0,4),(3,2,4,3),(1,3,0,1),(3,1,1,0)]⟩
]
private theorem ok_28 : wits_28.all checkWit = true := by decide +kernel

private def getWit (idx : ℕ) : Option Wit :=
  match idx / 25 with
  | 0 => wits_0[idx % 25]?
  | 1 => wits_1[idx % 25]?
  | 2 => wits_2[idx % 25]?
  | 3 => wits_3[idx % 25]?
  | 4 => wits_4[idx % 25]?
  | 5 => wits_5[idx % 25]?
  | 6 => wits_6[idx % 25]?
  | 7 => wits_7[idx % 25]?
  | 8 => wits_8[idx % 25]?
  | 9 => wits_9[idx % 25]?
  | 10 => wits_10[idx % 25]?
  | 11 => wits_11[idx % 25]?
  | 12 => wits_12[idx % 25]?
  | 13 => wits_13[idx % 25]?
  | 14 => wits_14[idx % 25]?
  | 15 => wits_15[idx % 25]?
  | 16 => wits_16[idx % 25]?
  | 17 => wits_17[idx % 25]?
  | 18 => wits_18[idx % 25]?
  | 19 => wits_19[idx % 25]?
  | 20 => wits_20[idx % 25]?
  | 21 => wits_21[idx % 25]?
  | 22 => wits_22[idx % 25]?
  | 23 => wits_23[idx % 25]?
  | 24 => wits_24[idx % 25]?
  | 25 => wits_25[idx % 25]?
  | 26 => wits_26[idx % 25]?
  | 27 => wits_27[idx % 25]?
  | 28 => wits_28[idx % 25]?
  | _ => none

private theorem getWit_ok (idx : ℕ) (w : Wit) (h : getWit idx = some w) : checkWit w = true := by
  unfold getWit at h
  split at h
  · exact List.all_eq_true.mp ok_0 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_1 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_2 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_3 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_4 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_5 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_6 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_7 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_8 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_9 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_10 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_11 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_12 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_13 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_14 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_15 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_16 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_17 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_18 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_19 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_20 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_21 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_22 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_23 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_24 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_25 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_26 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_27 w (List.mem_of_getElem? h)
  · exact List.all_eq_true.mp ok_28 w (List.mem_of_getElem? h)
  · cases h

private def itLe6 : ITree := (ITree.B 2233483657281 230 false (ITree.B 1099679435840 471 true (ITree.B 34395423746 70 false (ITree.B 2214592546 122 false (ITree.B 201363520 158 false (ITree.B 69241857 176 false (ITree.B 68157536 175 false (ITree.B 3179584 188 false (ITree.B 3148832 189 false (ITree.B 2097185 186 false ITree.N ITree.N) ITree.N) (ITree.B 4232192 190 false (ITree.B 3180545 187 false ITree.N ITree.N) ITree.N)) (ITree.B 69210144 178 false (ITree.B 68190210 172 false (ITree.B 68158497 174 false ITree.N ITree.N) ITree.N) (ITree.B 69240896 177 false ITree.N ITree.N))) (ITree.B 135271456 169 false (ITree.B 134219809 153 false (ITree.B 134218848 154 false (ITree.B 70293504 179 false ITree.N ITree.N) ITree.N) (ITree.B 134251522 150 false (ITree.B 134250561 151 false ITree.N ITree.N) ITree.N)) (ITree.B 136354816 170 false (ITree.B 135303169 167 false (ITree.B 135302208 168 false ITree.N ITree.N) ITree.N) (ITree.B 201332768 159 false ITree.N ITree.N)))) (ITree.B 1075839072 147 false (ITree.B 268632161 161 false (ITree.B 201457698 155 false (ITree.B 201425024 156 false (ITree.B 201364481 157 false ITree.N ITree.N) ITree.N) (ITree.B 268477440 162 false (ITree.B 202416128 166 false ITree.N ITree.N) ITree.N)) (ITree.B 335839298 163 false (ITree.B 335806624 164 false (ITree.B 268664835 160 false ITree.N ITree.N) ITree.N) (ITree.B 403046435 165 false ITree.N ITree.N))) (ITree.B 1275232259 138 false (ITree.B 1207992448 137 false (ITree.B 1141932097 143 false (ITree.B 1075871746 146 false ITree.N ITree.N) ITree.N) (ITree.B 1275199585 139 false (ITree.B 1208025122 136 false ITree.N ITree.N) ITree.N)) (ITree.B 1409613859 142 false (ITree.B 1342406722 140 false (ITree.B 1342374048 141 false ITree.N ITree.N) ITree.N) (ITree.B 2149613633 132 false ITree.N ITree.N))))) (ITree.B 5369757856 105 false (ITree.B 3288367107 112 false (ITree.B 2416181283 127 false (ITree.B 2281799683 123 false (ITree.B 2281767009 124 false (ITree.B 2215673984 129 false ITree.N ITree.N) ITree.N) (ITree.B 2348974146 125 false (ITree.B 2348941472 126 false ITree.N ITree.N) ITree.N)) (ITree.B 3223355520 120 false (ITree.B 3222274082 119 false (ITree.B 2483388420 128 false ITree.N ITree.N) ITree.N) (ITree.B 3288334433 113 false ITree.N ITree.N))) (ITree.B 4296048643 110 false (ITree.B 3422748707 116 false (ITree.B 3355541570 114 false (ITree.B 3355508896 115 false ITree.N ITree.N) ITree.N) (ITree.B 4296015969 111 false (ITree.B 3489955844 117 false ITree.N ITree.N) ITree.N)) (ITree.B 4429316131 108 false (ITree.B 4362108994 106 false (ITree.B 4362076320 107 false ITree.N ITree.N) ITree.N) (ITree.B 4496523268 109 false ITree.N ITree.N)))) (ITree.B 7517274304 97 false (ITree.B 6443532417 100 false (ITree.B 5435883555 101 false (ITree.B 5435850881 102 false (ITree.B 5369790530 104 false ITree.N ITree.N) ITree.N) (ITree.B 6442450979 85 false (ITree.B 5503090692 103 false ITree.N ITree.N) ITree.N)) (ITree.B 7516192866 88 false (ITree.B 6509658116 98 false (ITree.B 6509592768 99 false ITree.N ITree.N) ITree.N) (ITree.B 7516225540 86 false ITree.N ITree.N))) (ITree.B 10737451201 95 false (ITree.B 9663676640 93 false (ITree.B 8589967427 89 false (ITree.B 8589934753 90 false ITree.N ITree.N) ITree.N) (ITree.B 9663741988 91 false (ITree.B 9663709314 92 false ITree.N ITree.N) ITree.N)) (ITree.B 34395391072 72 false (ITree.B 11811193088 96 false (ITree.B 10737516549 94 false ITree.N ITree.N) ITree.N) (ITree.B 34395392033 71 false ITree.N ITree.N)))))) (ITree.B 68724760576 33 false (ITree.B 34729197572 59 false (ITree.B 34527513696 55 false (ITree.B 34461453345 65 false (ITree.B 34397527040 75 false (ITree.B 34396475393 73 false (ITree.B 34396443680 74 false ITree.N ITree.N) ITree.N) (ITree.B 34461452384 66 false (ITree.B 34460401698 51 false ITree.N ITree.N) ITree.N)) (ITree.B 34462536705 67 false (ITree.B 34462504992 68 false (ITree.B 34461485058 64 false ITree.N ITree.N) ITree.N) (ITree.B 34463588352 69 false ITree.N ITree.N))) (ITree.B 34529649664 63 false (ITree.B 34527608835 52 false (ITree.B 34527546370 53 false (ITree.B 34527514657 54 false ITree.N ITree.N) ITree.N) (ITree.B 34528598017 61 false (ITree.B 34528566304 62 false ITree.N ITree.N) ITree.N)) (ITree.B 34595710976 60 false (ITree.B 34594659329 56 false (ITree.B 34594627616 57 false ITree.N ITree.N) ITree.N) (ITree.B 34661772288 58 false ITree.N ITree.N)))) (ITree.B 38688260131 39 false (ITree.B 36541857795 45 false (ITree.B 35534176259 47 false (ITree.B 35534143585 48 false (ITree.B 35468083234 50 false ITree.N ITree.N) ITree.N) (ITree.B 36541825121 46 false (ITree.B 35735764996 49 false ITree.N ITree.N) ITree.N)) (ITree.B 37615567008 42 false (ITree.B 36742332420 44 false (ITree.B 36607885472 43 false ITree.N ITree.N) ITree.N) (ITree.B 37748899844 41 false ITree.N ITree.N))) (ITree.B 42983325701 34 false (ITree.B 39762034692 37 false (ITree.B 39762002018 38 false (ITree.B 38755467268 40 false ITree.N ITree.N) ITree.N) (ITree.B 41909485792 35 false (ITree.B 40835743905 36 false ITree.N ITree.N) ITree.N)) (ITree.B 68723677216 32 false (ITree.B 68722655360 29 false (ITree.B 68722624608 30 false ITree.N ITree.N) ITree.N) (ITree.B 68723707968 31 false ITree.N ITree.N))))) (ITree.B 274882104544 7 false (ITree.B 137443183744 19 false (ITree.B 103118055424 26 false (ITree.B 103114866848 23 false (ITree.B 68853694624 27 false (ITree.B 68788685920 28 false ITree.N ITree.N) ITree.N) (ITree.B 103116972064 25 false (ITree.B 103115919456 24 false ITree.N ITree.N) ITree.N)) (ITree.B 137442100384 18 false (ITree.B 103246989472 21 false (ITree.B 103180928160 22 false ITree.N ITree.N) ITree.N) (ITree.B 137443152992 20 false ITree.N ITree.N))) (ITree.B 206162628768 13 false (ITree.B 171900403936 15 false (ITree.B 171835395232 16 false (ITree.B 137508161696 17 false ITree.N ITree.N) ITree.N) (ITree.B 206161576160 11 false (ITree.B 171966465248 14 false ITree.N ITree.N) ITree.N)) (ITree.B 240554871008 9 false (ITree.B 206227637472 10 false (ITree.B 206162659520 12 false ITree.N ITree.N) ITree.N) (ITree.B 240685941024 8 false ITree.N ITree.N)))) (ITree.B 1099547314177 476 true (ITree.B 377993822560 1 false (ITree.B 309274346784 4 false (ITree.B 274947113248 5 false (ITree.B 274882135296 6 false ITree.N ITree.N) ITree.N) (ITree.B 343601611072 2 false (ITree.B 343601580320 3 false ITree.N ITree.N) ITree.N)) (ITree.B 1099547282464 497 true (ITree.B 1099546230817 505 true (ITree.B 412321056096 0 false ITree.N ITree.N) ITree.N) (ITree.B 1099547313216 478 true ITree.N ITree.N))) (ITree.B 1099613343776 495 true (ITree.B 1099612292129 502 true (ITree.B 1099612291168 504 true (ITree.B 1099548365824 455 true ITree.N ITree.N) ITree.N) (ITree.B 1099612323842 492 true ITree.N ITree.N)) (ITree.B 1099614427136 457 true (ITree.B 1099613375489 473 true (ITree.B 1099613374528 475 true ITree.N ITree.N) ITree.N) (ITree.B 1099679405088 494 true ITree.N ITree.N))))))) (ITree.B 1168268894208 460 true (ITree.B 1133939557378 481 true (ITree.B 1102767489152 482 true (ITree.B 1100686065729 488 true (ITree.B 1099746705442 442 true (ITree.B 1099680488448 459 true (ITree.B 1099679498305 449 true (ITree.B 1099679436801 470 true ITree.N ITree.N) ITree.N) (ITree.B 1099746672768 443 true (ITree.B 1099746549760 462 true ITree.N ITree.N) ITree.N)) (ITree.B 1100619972704 502 false (ITree.B 1099813912579 438 true (ITree.B 1099813879905 439 true ITree.N ITree.N) ITree.N) (ITree.B 1100620005378 491 true ITree.N ITree.N))) (ITree.B 1101759807616 483 true (ITree.B 1100820447329 441 true (ITree.B 1100753272866 446 true (ITree.B 1100753240192 448 true ITree.N ITree.N) ITree.N) (ITree.B 1101693747265 487 true (ITree.B 1100820480003 440 true ITree.N ITree.N) ITree.N)) (ITree.B 1101827047427 444 true (ITree.B 1101827014753 445 true (ITree.B 1101759840290 453 true ITree.N ITree.N) ITree.N) (ITree.B 1102766407714 497 false ITree.N ITree.N)))) (ITree.B 1107061407936 485 true (ITree.B 1104913891488 494 false (ITree.B 1103035203588 437 true (ITree.B 1102833614851 450 true (ITree.B 1102833582177 452 true ITree.N ITree.N) ITree.N) (ITree.B 1103840182275 493 true (ITree.B 1103840149601 495 false ITree.N ITree.N) ITree.N)) (ITree.B 1105987666049 486 true (ITree.B 1104981131299 447 true (ITree.B 1104913924162 489 true ITree.N ITree.N) ITree.N) (ITree.B 1105987698723 454 true ITree.N ITree.N))) (ITree.B 1133874546752 474 true (ITree.B 1133873464353 491 false (ITree.B 1133873463392 492 false (ITree.B 1107061473284 451 true ITree.N ITree.N) ITree.N) (ITree.B 1133874516000 493 false (ITree.B 1133873496066 490 true ITree.N ITree.N) ITree.N)) (ITree.B 1133939524704 488 false (ITree.B 1133875599360 456 true (ITree.B 1133874547713 472 true ITree.N ITree.N) ITree.N) (ITree.B 1133939525665 487 false ITree.N ITree.N))))) (ITree.B 1136085991427 474 false (ITree.B 1134072731649 466 true (ITree.B 1134005618690 477 true (ITree.B 1133941660672 458 true (ITree.B 1133940609025 469 true (ITree.B 1133940577312 489 false ITree.N ITree.N) ITree.N) (ITree.B 1134005586977 482 false (ITree.B 1134005586016 483 false ITree.N ITree.N) ITree.N)) (ITree.B 1134007721984 461 true (ITree.B 1134006670337 468 true (ITree.B 1134006638624 486 false ITree.N ITree.N) ITree.N) (ITree.B 1134072699936 485 false ITree.N ITree.N))) (ITree.B 1135079424003 479 false (ITree.B 1134139844608 465 true (ITree.B 1134073783296 464 true (ITree.B 1134072856579 484 false ITree.N ITree.N) ITree.N) (ITree.B 1135012216866 478 false (ITree.B 1134947237953 481 false ITree.N ITree.N) ITree.N)) (ITree.B 1136020979840 477 false (ITree.B 1136019898402 476 false (ITree.B 1135281012740 480 false ITree.N ITree.N) ITree.N) (ITree.B 1136085958753 475 false ITree.N ITree.N)))) (ITree.B 1140314898624 466 false (ITree.B 1139240075299 455 false (ITree.B 1137159700640 471 false (ITree.B 1137093672963 472 false (ITree.B 1137093640289 473 false ITree.N ITree.N) ITree.N) (ITree.B 1138167414850 469 false (ITree.B 1138167382176 470 false ITree.N ITree.N) ITree.N)) (ITree.B 1140313817186 457 false (ITree.B 1139307282436 467 false (ITree.B 1139241156737 468 false ITree.N ITree.N) ITree.N) (ITree.B 1140313849860 456 false ITree.N ITree.N))) (ITree.B 1143535075521 464 false (ITree.B 1142461300960 462 false (ITree.B 1141387591747 458 false (ITree.B 1141387559073 459 false ITree.N ITree.N) ITree.N) (ITree.B 1142461366308 460 false (ITree.B 1142461333634 461 false ITree.N ITree.N) ITree.N)) (ITree.B 1168266758240 453 false (ITree.B 1144608817408 465 false (ITree.B 1143535140869 463 false ITree.N ITree.N) ITree.N) (ITree.B 1168267810848 454 false ITree.N ITree.N)))))) (ITree.B 2199359127555 303 false (ITree.B 2199025352768 319 false (ITree.B 1237052295328 445 false (ITree.B 1202596127744 463 true (ITree.B 1202594022528 479 true (ITree.B 1202593991776 450 false (ITree.B 1168332819552 452 false ITree.N ITree.N) ITree.N) (ITree.B 1202595075136 467 true (ITree.B 1202595044384 451 false ITree.N ITree.N) ITree.N)) (ITree.B 1236986234016 446 false (ITree.B 1202725061792 448 false (ITree.B 1202659000480 449 false ITree.N ITree.N) ITree.N) (ITree.B 1236987286624 447 false ITree.N ITree.N))) (ITree.B 1340032943328 440 false (ITree.B 1271444537568 443 false (ITree.B 1271313498304 484 true (ITree.B 1271313467552 444 false ITree.N ITree.N) ITree.N) (ITree.B 1305771771104 441 false (ITree.B 1305705709792 442 false ITree.N ITree.N) ITree.N)) (ITree.B 1477472947488 437 false (ITree.B 1408752419104 438 false (ITree.B 1374491246880 439 false ITree.N ITree.N) ITree.N) (ITree.B 1477472978240 480 true ITree.N ITree.N)))) (ITree.B 2199157506144 295 false (ITree.B 2199091445793 308 false (ITree.B 2199026436128 320 false (ITree.B 2199026405376 321 false (ITree.B 2199025353729 318 false ITree.N ITree.N) ITree.N) (ITree.B 2199091415041 309 false (ITree.B 2199091414080 310 false ITree.N ITree.N) ITree.N)) (ITree.B 2199157475392 297 false (ITree.B 2199092497440 311 false (ITree.B 2199092466688 312 false ITree.N ITree.N) ITree.N) (ITree.B 2199157476353 296 false ITree.N ITree.N))) (ITree.B 2199224620064 299 false (ITree.B 2199158528000 306 false (ITree.B 2199157538818 293 false (ITree.B 2199157507105 294 false ITree.N ITree.N) ITree.N) (ITree.B 2199224589312 300 false (ITree.B 2199158558752 305 false ITree.N ITree.N) ITree.N)) (ITree.B 2199291920418 301 false (ITree.B 2199291887744 302 false (ITree.B 2199224713281 298 false ITree.N ITree.N) ITree.N) (ITree.B 2199359094881 304 false ITree.N ITree.N))))) (ITree.B 2203319304226 266 false (ITree.B 2201237848129 273 false (ITree.B 2200298487842 284 false (ITree.B 2200165187680 288 false (ITree.B 2200164106242 282 false (ITree.B 2200099127329 290 false ITree.N ITree.N) ITree.N) (ITree.B 2200298455168 285 false (ITree.B 2200231280705 283 false ITree.N ITree.N) ITree.N)) (ITree.B 2201171787778 279 false (ITree.B 2200365694979 286 false (ITree.B 2200365662305 287 false ITree.N ITree.N) ITree.N) (ITree.B 2201172869216 280 false ITree.N ITree.N))) (ITree.B 2202311590016 269 false (ITree.B 2201372229729 277 false (ITree.B 2201305055266 274 false (ITree.B 2201305022592 275 false ITree.N ITree.N) ITree.N) (ITree.B 2202245529665 272 false (ITree.B 2201372262403 276 false ITree.N ITree.N) ITree.N)) (ITree.B 2202378829827 270 false (ITree.B 2202378797153 271 false (ITree.B 2202311622690 268 false ITree.N ITree.N) ITree.N) (ITree.B 2203319271552 267 false ITree.N ITree.N)))) (ITree.B 2207613190336 256 false (ITree.B 2205465706562 251 false (ITree.B 2204391964675 249 false (ITree.B 2203385397251 264 false (ITree.B 2203385364577 265 false ITree.N ITree.N) ITree.N) (ITree.B 2204459106464 262 false (ITree.B 2204393046113 263 false ITree.N ITree.N) ITree.N)) (ITree.B 2206539448449 253 false (ITree.B 2205532913699 260 false (ITree.B 2205466788000 261 false ITree.N ITree.N) ITree.N) (ITree.B 2206539481123 252 false ITree.N ITree.N))) (ITree.B 2209760772132 258 false (ITree.B 2208686964897 257 false (ITree.B 2207613255684 254 false (ITree.B 2207613223010 255 false ITree.N ITree.N) ITree.N) (ITree.B 2209760706784 259 false ITree.N ITree.N)) (ITree.B 2233418648577 240 false (ITree.B 2233418647616 241 false (ITree.B 2233417596930 239 false ITree.N ITree.N) ITree.N) (ITree.B 2233419700224 242 false ITree.N ITree.N)))))))) (ITree.B 4400395485312 404 false (ITree.B 3332896751649 559 false (ITree.B 2542624867616 194 false (ITree.B 2267745911904 214 false (ITree.B 2234557399168 225 false (ITree.B 2233550771201 231 false (ITree.B 2233484709889 236 false (ITree.B 2233484708928 237 false (ITree.B 2233483658242 229 false ITree.N ITree.N) ITree.N) (ITree.B 2233550770240 232 false (ITree.B 2233485761536 238 false ITree.N ITree.N) ITree.N)) (ITree.B 2233618071555 233 false (ITree.B 2233617884160 234 false (ITree.B 2233551822848 235 false ITree.N ITree.N) ITree.N) (ITree.B 2234491338817 228 false ITree.N ITree.N))) (ITree.B 2237711515714 221 false (ITree.B 2235565080704 224 false (ITree.B 2234826227716 227 false (ITree.B 2234624638979 226 false ITree.N ITree.N) ITree.N) (ITree.B 2236637773827 222 false (ITree.B 2235631206403 223 false ITree.N ITree.N) ITree.N)) (ITree.B 2239859064836 218 false (ITree.B 2239858999488 219 false (ITree.B 2238785257601 220 false ITree.N ITree.N) ITree.N) (ITree.B 2267745881152 215 false ITree.N ITree.N)))) (ITree.B 2336465387680 205 false (ITree.B 2302139176000 210 false (ITree.B 2267810889856 213 false (ITree.B 2267746964512 216 false (ITree.B 2267746933760 217 false ITree.N ITree.N) ITree.N) (ITree.B 2302138123392 209 false (ITree.B 2267876951168 212 false ITree.N ITree.N) ITree.N)) (ITree.B 2302270246016 207 false (ITree.B 2302204184704 208 false (ITree.B 2302140228608 211 false ITree.N ITree.N) ITree.N) (ITree.B 2336465356928 206 false ITree.N ITree.N))) (ITree.B 2439643136256 199 false (ITree.B 2370923660480 202 false (ITree.B 2370857599168 203 false (ITree.B 2336596426944 204 false ITree.N ITree.N) ITree.N) (ITree.B 2405184832704 200 false (ITree.B 2370989721792 201 false ITree.N ITree.N) ITree.N)) (ITree.B 2508428673344 196 false (ITree.B 2473904308480 197 false (ITree.B 2439709197568 198 false ITree.N ITree.N) ITree.N) (ITree.B 2542624836864 195 false ITree.N ITree.N))))) (ITree.B 3299843702912 587 false (ITree.B 3298702692384 596 false (ITree.B 3298635548673 592 false (ITree.B 3298570539008 608 false (ITree.B 3298569487361 605 false (ITree.B 3298569486400 606 false ITree.N ITree.N) ITree.N) (ITree.B 3298635547712 593 false (ITree.B 3298570569760 607 false ITree.N ITree.N) ITree.N)) (ITree.B 3298636631072 602 false (ITree.B 3298636600320 603 false (ITree.B 3298635579425 591 false ITree.N ITree.N) ITree.N) (ITree.B 3298702661632 597 false ITree.N ITree.N))) (ITree.B 3298904375299 601 false (ITree.B 3298769961025 598 false (ITree.B 3298702786562 594 false (ITree.B 3298702753888 595 false ITree.N ITree.N) ITree.N) (ITree.B 3298837168162 599 false (ITree.B 3298837135488 600 false ITree.N ITree.N) ITree.N)) (ITree.B 3299709353986 583 false (ITree.B 3299709321312 584 false (ITree.B 3299643260961 589 false ITree.N ITree.N) ITree.N) (ITree.B 3299776528449 585 false ITree.N ITree.N)))) (ITree.B 3301856870434 572 false (ITree.B 3300850270336 579 false (ITree.B 3300715921410 576 false (ITree.B 3299910942723 588 false (ITree.B 3299843735586 586 false ITree.N ITree.N) ITree.N) (ITree.B 3300783095873 577 false (ITree.B 3300717002848 581 false ITree.N ITree.N) ITree.N)) (ITree.B 3301789663297 571 false (ITree.B 3300917510147 580 false (ITree.B 3300850303010 578 false ITree.N ITree.N) ITree.N) (ITree.B 3301856837760 573 false ITree.N ITree.N))) (ITree.B 3303937212419 566 false (ITree.B 3302863437858 568 false (ITree.B 3302863405184 569 false (ITree.B 3301924077571 574 false ITree.N ITree.N) ITree.N) (ITree.B 3303937179745 567 false (ITree.B 3302930644995 570 false ITree.N ITree.N) ITree.N)) (ITree.B 3332896719936 561 false (ITree.B 3306084728867 564 false (ITree.B 3305010921632 565 false ITree.N ITree.N) ITree.N) (ITree.B 3332896720897 560 false ITree.N ITree.N)))))) (ITree.B 3436009490560 517 false (ITree.B 3337189588995 528 false (ITree.B 3333163319299 554 false (ITree.B 3332963833856 558 false (ITree.B 3332961730562 550 false (ITree.B 3332897803296 562 false (ITree.B 3332897772544 563 false ITree.N ITree.N) ITree.N) (ITree.B 3332962782209 556 false (ITree.B 3332962781248 557 false ITree.N ITree.N) ITree.N)) (ITree.B 3333029895168 555 false (ITree.B 3333028843521 551 false (ITree.B 3333028842560 552 false ITree.N ITree.N) ITree.N) (ITree.B 3333095956480 553 false ITree.N ITree.N))) (ITree.B 3335109214336 543 false (ITree.B 3334035472449 546 false (ITree.B 3333970493536 549 false (ITree.B 3333969412098 548 false ITree.N ITree.N) ITree.N) (ITree.B 3335043153985 545 false (ITree.B 3334169886723 547 false ITree.N ITree.N) ITree.N)) (ITree.B 3336116928546 541 false (ITree.B 3336116895872 542 false (ITree.B 3335176454147 544 false ITree.N ITree.N) ITree.N) (ITree.B 3336183021571 540 false ITree.N ITree.N)))) (ITree.B 3342558396452 536 false (ITree.B 3340410814656 534 false (ITree.B 3338264412320 538 false (ITree.B 3338263330882 529 false (ITree.B 3337190670433 539 false ITree.N ITree.N) ITree.N) (ITree.B 3339337105443 530 false (ITree.B 3339337072769 531 false ITree.N ITree.N) ITree.N)) (ITree.B 3341484589217 535 false (ITree.B 3340410880004 532 false (ITree.B 3340410847330 533 false ITree.N ITree.N) ITree.N) (ITree.B 3342558331104 537 false ITree.N ITree.N))) (ITree.B 3401617279072 521 false (ITree.B 3367355023488 525 false (ITree.B 3367291067392 527 false (ITree.B 3367290014784 526 false ITree.N ITree.N) ITree.N) (ITree.B 3401617248320 522 false (ITree.B 3401616195712 520 false ITree.N ITree.N) ITree.N)) (ITree.B 3401682257024 519 false (ITree.B 3401618331680 523 false (ITree.B 3401618300928 524 false ITree.N ITree.N) ITree.N) (ITree.B 3401748318336 518 false ITree.N ITree.N))))) (ITree.B 4398180794401 417 false (ITree.B 3676495151424 506 false (ITree.B 3539056199872 511 false (ITree.B 3470401732800 514 false (ITree.B 3470336754848 515 false (ITree.B 3470336724096 516 false ITree.N ITree.N) ITree.N) (ITree.B 3504728966336 512 false (ITree.B 3470467794112 513 false ITree.N ITree.N) ITree.N)) (ITree.B 3573448442112 508 false (ITree.B 3539187269888 509 false (ITree.B 3539056230624 510 false ITree.N ITree.N) ITree.N) (ITree.B 3607775675648 507 false ITree.N ITree.N))) (ITree.B 4398114702337 429 false (ITree.B 4398049692672 436 false (ITree.B 4398048641025 434 false (ITree.B 4398048609312 435 false ITree.N ITree.N) ITree.N) (ITree.B 4398114701376 430 false (ITree.B 4398114670624 431 false ITree.N ITree.N) ITree.N)) (ITree.B 4398180762688 419 false (ITree.B 4398180731936 420 false (ITree.B 4398115753984 432 false ITree.N ITree.N) ITree.N) (ITree.B 4398180763649 418 false ITree.N ITree.N)))) (ITree.B 4399254536288 409 false (ITree.B 4398382350464 426 false (ITree.B 4398247968864 422 false (ITree.B 4398247876608 423 false (ITree.B 4398181815296 428 false ITree.N ITree.N) ITree.N) (ITree.B 4398315176001 424 false (ITree.B 4398248001538 421 false ITree.N ITree.N) ITree.N)) (ITree.B 4399122382912 415 false (ITree.B 4398449590275 427 false (ITree.B 4398382383138 425 false ITree.N ITree.N) ITree.N) (ITree.B 4399187361825 407 false ITree.N ITree.N))) (ITree.B 4399456157699 413 false (ITree.B 4399388917888 412 false (ITree.B 4399321743425 410 false (ITree.B 4399254568962 408 false ITree.N ITree.N) ITree.N) (ITree.B 4399388950562 411 false ITree.N ITree.N)) (ITree.B 4400261136386 400 false (ITree.B 4400261103712 401 false (ITree.B 4400195043361 406 false ITree.N ITree.N) ITree.N) (ITree.B 4400328310849 402 false ITree.N ITree.N))))))) (ITree.B 5498666516544 699 false (ITree.B 4435728236547 355 false (ITree.B 4407710220480 387 false (ITree.B 4402408652834 390 false (ITree.B 4401402052736 396 false (ITree.B 4401268785248 399 false (ITree.B 4400462725123 405 false (ITree.B 4400395517986 403 false ITree.N ITree.N) ITree.N) (ITree.B 4401334878273 394 false (ITree.B 4401268817922 398 false ITree.N ITree.N) ITree.N)) (ITree.B 4402342559809 393 false (ITree.B 4401469292547 397 false (ITree.B 4401402085410 395 false ITree.N ITree.N) ITree.N) (ITree.B 4402408620160 391 false ITree.N ITree.N))) (ITree.B 4404488994819 380 false (ITree.B 4403416301696 389 false (ITree.B 4403415220258 379 false (ITree.B 4402475859971 392 false ITree.N ITree.N) ITree.N) (ITree.B 4404488962145 381 false (ITree.B 4403482427395 388 false ITree.N ITree.N) ITree.N)) (ITree.B 4406636478593 385 false (ITree.B 4405562736706 382 false (ITree.B 4405562704032 383 false ITree.N ITree.N) ITree.N) (ITree.B 4406636511267 384 false ITree.N ITree.N)))) (ITree.B 4432509048832 370 false (ITree.B 4432506912864 362 false (ITree.B 4432441904160 373 false (ITree.B 4432440852513 371 false (ITree.B 4407710285828 386 false ITree.N ITree.N) ITree.N) (ITree.B 4432442987520 374 false (ITree.B 4432441935873 372 false ITree.N ITree.N) ITree.N)) (ITree.B 4432507965472 369 false (ITree.B 4432506945538 360 false (ITree.B 4432506913825 361 false ITree.N ITree.N) ITree.N) (ITree.B 4432507997185 368 false ITree.N ITree.N))) (ITree.B 4433514594400 359 false (ITree.B 4432575110144 367 false (ITree.B 4432574058497 363 false (ITree.B 4432574026784 364 false ITree.N ITree.N) ITree.N) (ITree.B 4432708534275 366 false (ITree.B 4432641171456 365 false ITree.N ITree.N) ITree.N)) (ITree.B 4434721669123 356 false (ITree.B 4433715101699 357 false (ITree.B 4433514627074 358 false ITree.N ITree.N) ITree.N) (ITree.B 4435661029410 354 false ITree.N ITree.N))))) (ITree.B 4604208120000 332 false (ITree.B 4501161379936 341 false (ITree.B 4466769137696 348 false (ITree.B 4437808513184 351 false (ITree.B 4436734803971 352 false (ITree.B 4436734771297 353 false ITree.N ITree.N) ITree.N) (ITree.B 4466768085088 346 false (ITree.B 4439956094980 350 false ITree.N ITree.N) ITree.N)) (ITree.B 4466834146400 345 false (ITree.B 4466770221056 349 false (ITree.B 4466769168448 347 false ITree.N ITree.N) ITree.N) (ITree.B 4466900207712 344 false ITree.N ITree.N))) (ITree.B 4535553622176 337 false (ITree.B 4501227441248 340 false (ITree.B 4501163515904 343 false (ITree.B 4501162432544 342 false ITree.N ITree.N) ITree.N) (ITree.B 4535488644224 338 false (ITree.B 4535488613472 339 false ITree.N ITree.N) ITree.N)) (ITree.B 4569946917024 334 false (ITree.B 4569880855712 335 false (ITree.B 4535619683488 336 false ITree.N ITree.N) ITree.N) (ITree.B 4604208089248 333 false ITree.N ITree.N)))) (ITree.B 5497658804256 702 false (ITree.B 4741647040800 326 false (ITree.B 4638666392800 329 false (ITree.B 4638600331488 330 false (ITree.B 4604339159264 331 false ITree.N ITree.N) ITree.N) (ITree.B 4707385868576 327 false (ITree.B 4672927565024 328 false ITree.N ITree.N) ITree.N)) (ITree.B 5497592774657 710 false (ITree.B 5497592742944 711 false (ITree.B 4810367599936 325 false ITree.N ITree.N) ITree.N) (ITree.B 5497593826304 712 false ITree.N ITree.N))) (ITree.B 5497726042145 703 false (ITree.B 5497659887616 709 false (ITree.B 5497658835969 700 false (ITree.B 5497658835008 701 false ITree.N ITree.N) ITree.N) (ITree.B 5497725948928 704 false ITree.N ITree.N)) (ITree.B 5497860423745 707 false (ITree.B 5497793249282 705 false (ITree.B 5497793216608 706 false ITree.N ITree.N) ITree.N) (ITree.B 5497927630882 708 false ITree.N ITree.N)))))) (ITree.B 5534266916867 654 false (ITree.B 5503027675139 678 false (ITree.B 5500007972867 692 false (ITree.B 5499739176993 687 false (ITree.B 5498799816706 695 false (ITree.B 5498799784032 696 false (ITree.B 5498732609569 694 false ITree.N ITree.N) ITree.N) (ITree.B 5498934198306 698 false (ITree.B 5498866991169 697 false ITree.N ITree.N) ITree.N)) (ITree.B 5499873558593 690 false (ITree.B 5499806384130 688 false (ITree.B 5499806351456 689 false ITree.N ITree.N) ITree.N) (ITree.B 5499940765730 691 false ITree.N ITree.N))) (ITree.B 5501886693441 679 false (ITree.B 5500880126017 684 false (ITree.B 5500812951554 682 false (ITree.B 5500812918880 683 false ITree.N ITree.N) ITree.N) (ITree.B 5501014540291 686 false (ITree.B 5500947333154 685 false ITree.N ITree.N) ITree.N)) (ITree.B 5502960435328 677 false (ITree.B 5502021107715 681 false (ITree.B 5501953900578 680 false ITree.N ITree.N) ITree.N) (ITree.B 5502960468002 676 false ITree.N ITree.N)))) (ITree.B 5532052130817 663 false (ITree.B 5531984986145 661 false (ITree.B 5531920007232 672 false (ITree.B 5531919976480 673 false (ITree.B 5504034242563 675 false ITree.N ITree.N) ITree.N) (ITree.B 5531921059840 674 false (ITree.B 5531920008193 671 false ITree.N ITree.N) ITree.N)) (ITree.B 5531987121152 670 false (ITree.B 5531986069505 668 false (ITree.B 5531986037792 669 false ITree.N ITree.N) ITree.N) (ITree.B 5532052099104 664 false ITree.N ITree.N))) (ITree.B 5533058728032 658 false (ITree.B 5532119243776 665 false (ITree.B 5532053182464 667 false (ITree.B 5532052193282 662 false ITree.N ITree.N) ITree.N) (ITree.B 5532992667681 660 false (ITree.B 5532253782019 666 false ITree.N ITree.N) ITree.N)) (ITree.B 5534066409568 656 false (ITree.B 5533260349443 659 false (ITree.B 5533058760706 657 false ITree.N ITree.N) ITree.N) (ITree.B 5534066442242 655 false ITree.N ITree.N))))) (ITree.B 5600705513568 632 false (ITree.B 5539434135587 646 false (ITree.B 5537286586465 643 false (ITree.B 5536212844578 641 false (ITree.B 5535273484291 652 false (ITree.B 5535140184129 653 false ITree.N ITree.N) ITree.N) (ITree.B 5536280051715 650 false (ITree.B 5536213926016 651 false ITree.N ITree.N) ITree.N)) (ITree.B 5538360361026 644 false (ITree.B 5538360328352 645 false (ITree.B 5537286619139 642 false ITree.N ITree.N) ITree.N) (ITree.B 5539434102913 647 false ITree.N ITree.N))) (ITree.B 5566378280032 637 false (ITree.B 5566312218720 638 false (ITree.B 5540507910148 648 false (ITree.B 5540507844800 649 false ITree.N ITree.N) ITree.N) (ITree.B 5566314354688 640 false (ITree.B 5566313271328 639 false ITree.N ITree.N) ITree.N)) (ITree.B 5600640535616 634 false (ITree.B 5600640504864 635 false (ITree.B 5600639452256 633 false ITree.N ITree.N) ITree.N) (ITree.B 5600641588224 636 false ITree.N ITree.N)))) (ITree.B 5738079487168 621 false (ITree.B 5669360011392 627 false (ITree.B 5635097755808 629 false (ITree.B 5635032747104 630 false (ITree.B 5600771574880 631 false ITree.N ITree.N) ITree.N) (ITree.B 5669359980640 628 false (ITree.B 5669358928032 626 false ITree.N ITree.N) ITree.N)) (ITree.B 5703752222880 623 false (ITree.B 5669491050656 624 false (ITree.B 5669424989344 625 false ITree.N ITree.N) ITree.N) (ITree.B 5738079456416 622 false ITree.N ITree.N))) (ITree.B 5806798962944 616 false (ITree.B 5772471698656 618 false (ITree.B 5738210526432 619 false (ITree.B 5738144465120 620 false ITree.N ITree.N) ITree.N) (ITree.B 5806798932192 617 false ITree.N ITree.N)) (ITree.B 5875518407968 613 false (ITree.B 5841191174432 614 false (ITree.B 5806930002208 615 false ITree.N ITree.N) ITree.N) (ITree.B 5944237883744 612 false ITree.N ITree.N)))))))))
private def itGe4 : ITree := (ITree.B 144132849031708672 322 false (ITree.B 18014398510530561 76 false (ITree.B 1125899957178368 152 false (ITree.B 300166725763072 181 false (ITree.B 35184388870144 185 false (ITree.B 17660940124160 191 false (ITree.B 2199057858560 192 false (ITree.B 286261248 193 false ITree.N ITree.N) ITree.N) (ITree.B 35184373202944 186 false ITree.N ITree.N)) (ITree.B 282574489452544 183 false (ITree.B 281479306280960 184 false (ITree.B 52776609513472 189 false ITree.N ITree.N) ITree.N) (ITree.B 282574505119744 182 false ITree.N ITree.N))) (ITree.B 580542173024256 173 false (ITree.B 580542142611456 175 false (ITree.B 563018724278272 180 false (ITree.B 562949953421328 149 false ITree.N ITree.N) ITree.N) (ITree.B 580542157357056 174 false ITree.N ITree.N)) (ITree.B 1125899926765568 154 false (ITree.B 845524509917184 171 false (ITree.B 598134393667584 178 false ITree.N ITree.N) ITree.N) (ITree.B 1125899941511168 153 false ITree.N ITree.N)))) (ITree.B 9024791440855040 131 false (ITree.B 4538784002605056 147 false (ITree.B 4503668347961344 148 false (ITree.B 1688849961975808 159 false (ITree.B 1143492177821696 169 false ITree.N ITree.N) ITree.N) (ITree.B 4521191813414928 145 false ITree.N ITree.N)) (ITree.B 5066549581840640 134 false (ITree.B 5066549580861440 135 false (ITree.B 4786174118854656 144 false ITree.N ITree.N) ITree.N) (ITree.B 9007267977363456 133 false ITree.N ITree.N))) (ITree.B 13528391070257152 118 false (ITree.B 9570149210263552 121 false (ITree.B 9570149209341952 122 false (ITree.B 9024791441834240 130 false ITree.N ITree.N) ITree.N) (ITree.B 13528391069335552 119 false ITree.N ITree.N)) (ITree.B 18014398509486336 78 false (ITree.B 14073748838744064 113 false ITree.N ITree.N) (ITree.B 18014398509547536 77 false ITree.N ITree.N))))) (ITree.B 72374253438107648 497 true (ITree.B 27021597767368960 83 false (ITree.B 22517998137966848 80 false (ITree.B 22517998136987648 82 false (ITree.B 18577348468146176 107 false (ITree.B 18031990698737664 111 false ITree.N ITree.N) ITree.N) (ITree.B 22517998137909248 81 false ITree.N ITree.N)) (ITree.B 27021597765468160 85 false (ITree.B 22535590328139776 105 false (ITree.B 22517998138949648 79 false ITree.N ITree.N) ITree.N) (ITree.B 27021597766389760 84 false ITree.N ITree.N))) (ITree.B 72057598350721024 501 true (ITree.B 36028797024272384 90 false (ITree.B 31525197395791872 87 false (ITree.B 31525197394870272 88 false ITree.N ITree.N) ITree.N) (ITree.B 40532396653674496 93 false ITree.N ITree.N)) (ITree.B 72356661201797120 505 true (ITree.B 72339137768718336 498 true (ITree.B 72076285770203136 499 true ITree.N ITree.N) ITree.N) (ITree.B 72356661217464320 503 true ITree.N ITree.N)))) (ITree.B 81065892807442432 500 false (ITree.B 72919611222261760 495 true (ITree.B 72902018985951232 502 true (ITree.B 72902018971205632 504 true (ITree.B 72621643554357248 496 true ITree.N ITree.N) ITree.N) (ITree.B 72902019001618432 500 true ITree.N ITree.N)) (ITree.B 76842668642009104 501 false (ITree.B 76562293178040320 503 false (ITree.B 73464969006415872 494 true ITree.N ITree.N) ITree.N) (ITree.B 76860260831199232 502 false ITree.N ITree.N))) (ITree.B 90353467527331840 495 false (ITree.B 85849867897929728 497 false (ITree.B 81346268270428416 498 false (ITree.B 81346268269449216 499 false ITree.N ITree.N) ITree.N) (ITree.B 85849867898851328 496 false ITree.N ITree.N)) (ITree.B 144115188377845760 324 false (ITree.B 94857067156733952 494 false ITree.N ITree.N) (ITree.B 144117387149443072 323 false ITree.N ITree.N)))))) (ITree.B 216172786442305536 611 false (ITree.B 149181737656778752 282 false (ITree.B 144695730234195968 310 false (ITree.B 144397762566291456 316 false (ITree.B 144167964701097984 321 false (ITree.B 144150372464787456 318 false (ITree.B 144150372450041856 319 false ITree.N ITree.N) ITree.N) (ITree.B 144396667397865472 317 false ITree.N ITree.N)) (ITree.B 144678138029277440 292 false (ITree.B 144415354817347584 314 false (ITree.B 144397762581037056 315 false ITree.N ITree.N) ITree.N) (ITree.B 144678206815862784 313 false ITree.N ITree.N))) (ITree.B 145241088033095680 296 false (ITree.B 144960712601501696 307 false (ITree.B 144713322485252096 312 false (ITree.B 144695730248941568 309 false ITree.N ITree.N) ITree.N) (ITree.B 145241088018350080 297 false ITree.N ITree.N)) (ITree.B 148618856424800256 291 false (ITree.B 145804038053560320 300 false (ITree.B 145258680269406208 306 false ITree.N ITree.N) ITree.N) (ITree.B 148636379889271040 289 false ITree.N ITree.N)))) (ITree.B 162129586586386448 244 false (ITree.B 157625986957967361 243 false (ITree.B 153139979517693952 278 false (ITree.B 153139979516772352 279 false (ITree.B 149181737657700352 281 false ITree.N ITree.N) ITree.N) (ITree.B 153685337286180864 273 false ITree.N ITree.N)) (ITree.B 162129586585346048 246 false (ITree.B 158188936915582976 269 false (ITree.B 157643579146174464 272 false ITree.N ITree.N) ITree.N) (ITree.B 162129586585403648 245 false ITree.N ITree.N))) (ITree.B 171136785842307072 251 false (ITree.B 166633186213826560 248 false (ITree.B 166633186212904960 249 false (ITree.B 162147178775576576 267 false ITree.N ITree.N) ITree.N) (ITree.B 166633186214805760 247 false ITree.N ITree.N)) (ITree.B 175640385471709184 253 false (ITree.B 171136785843228672 250 false ITree.N ITree.N) (ITree.B 180143985101111296 256 false ITree.N ITree.N))))) (ITree.B 288810918325780480 431 false (ITree.B 217580157098000384 597 false (ITree.B 216489441529692160 608 false (ITree.B 216471849278636032 606 false (ITree.B 216454325860302848 609 false (ITree.B 216191473861787648 610 false ITree.N ITree.N) ITree.N) (ITree.B 216471849293381632 605 false ITree.N ITree.N)) (ITree.B 217017207077535744 592 false (ITree.B 217017207062790144 593 false (ITree.B 216736831645941760 604 false ITree.N ITree.N) ITree.N) (ITree.B 217034799313846272 603 false ITree.N ITree.N))) (ITree.B 229965055974768640 571 false (ITree.B 225461456345366528 576 false (ITree.B 220957856717865216 582 false (ITree.B 220677481254879232 590 false ITree.N ITree.N) ITree.N) (ITree.B 225461456346288128 575 false ITree.N ITree.N)) (ITree.B 288512950657875968 433 false (ITree.B 288265560541626368 435 false (ITree.B 234468655604170752 569 false ITree.N ITree.N) ITree.N) (ITree.B 288793326105137152 416 false ITree.N ITree.N)))) (ITree.B 310748374289743872 379 false (ITree.B 297800525363019776 401 false (ITree.B 293296925733617664 407 false (ITree.B 292751567965130752 414 false (ITree.B 289356276109934592 420 false ITree.N ITree.N) ITree.N) (ITree.B 297255167593611264 406 false ITree.N ITree.N)) (ITree.B 306244774661263360 377 false (ITree.B 301758767223013376 399 false (ITree.B 301741175033823248 375 false ITree.N ITree.N) ITree.N) (ITree.B 306244774662242560 376 false ITree.N ITree.N))) (ITree.B 361132395154374656 702 false (ITree.B 319755573548548096 383 false (ITree.B 315251973919145984 381 false (ITree.B 310748374290665472 378 false ITree.N ITree.N) ITree.N) (ITree.B 360587037370220544 711 false ITree.N ITree.N)) (ITree.B 369576644422205440 687 false (ITree.B 365073044793724928 693 false ITree.N ITree.N) (ITree.B 374080244051607552 683 false ITree.N ITree.N)))))))

private theorem itLe6_ok : itLe6.allOk getWit true = true := by decide +kernel
private theorem itGe4_ok : itGe4.allOk getWit false = true := by decide +kernel

private def le6Tree : LTree := (LTree.split 7 0 (LTree.split 3 0 (LTree.split 1 0 (LTree.steps [(2,1,2),(3,2,2)] (LTree.split 5 0 (LTree.steps [(1,2,6)] (LTree.split 0 0 (LTree.split 2 7 (LTree.steps [(0,1,4),(0,1,6),(1,0,4),(1,2,6),(2,1,4)] (LTree.box [0,0,3,0,0,0,2,0] [0,0,7,0,6,0,4,0])) (LTree.split 4 9 (LTree.steps [(0,1,6),(1,1,2),(1,1,4),(1,1,6),(1,2,6),(1,3,2),(1,6,2),(2,1,2),(2,1,4)] (LTree.box [0,0,8,0,6,0,4,0] [0,0,10,0,9,0,5,0])) (LTree.cut 19))) (LTree.split 4 0 (LTree.steps [(0,1,6)] (LTree.split 6 7 (LTree.steps [(0,1,0),(0,1,2),(1,0,2),(1,2,0),(2,1,2)] (LTree.box [1,0,3,0,0,0,3,0] [6,0,4,0,0,0,7,0])) (LTree.split 0 9 (LTree.steps [(1,0,2),(1,1,0),(1,1,2),(1,1,6),(1,2,6),(2,1,2),(2,3,0),(2,3,6)] (LTree.box [6,0,4,0,0,0,8,0] [9,0,5,0,0,0,10,0])) (LTree.cut 18)))) (LTree.cut 9)))) (LTree.split 4 1 (LTree.split 0 1 (LTree.steps [(1,1,2),(1,1,6),(1,2,5),(1,2,6),(2,3,6)] (LTree.split 0 0 (LTree.steps [(0,1,5),(1,1,2),(1,2,5),(2,3,6)] (LTree.box [0,0,3,0,0,1,0,0] [0,0,8,0,1,9,3,0])) (LTree.split 4 0 (LTree.steps [(1,1,2),(1,2,5),(2,3,6),(3,2,2),(3,7,5)] (LTree.box [1,0,3,0,0,1,0,0] [1,0,7,0,0,9,3,0])) (LTree.split 6 0 (LTree.steps [(0,1,5),(1,0,2),(1,1,2),(1,2,5)] (LTree.box [1,0,6,0,1,7,0,0] [1,0,9,0,1,11,0,0])) (LTree.cut 9))))) (LTree.split 5 3 (LTree.steps [(0,1,6),(2,3,6)] (LTree.split 4 0 (LTree.split 0 3 (LTree.steps [(1,1,2),(1,1,6),(1,2,6),(2,1,2),(2,3,6)] (LTree.box [2,0,3,0,0,1,3,0] [3,0,5,0,0,3,5,0])) (LTree.split 5 2 (LTree.steps [(0,1,6),(2,1,2),(2,3,6)] (LTree.split 0 5 (LTree.steps [(1,1,2),(1,1,6),(1,2,6),(2,1,2)] (LTree.box [4,0,4,0,0,1,5,0] [5,0,5,0,0,2,7,0])) (LTree.split 5 1 (LTree.steps [(0,1,6)] (LTree.split 0 7 (LTree.steps [(1,1,2),(1,1,6),(1,2,6),(2,1,2),(2,3,6)] (LTree.box [6,0,4,0,0,1,7,0] [7,0,5,0,0,1,8,0])) (LTree.cut 16))) (LTree.cut 14)))) (LTree.cut 12))) (LTree.cut 9))) (LTree.cut 6))) (LTree.cut 4)))) (LTree.split 5 0 (LTree.steps [(1,2,6),(2,3,6)] (LTree.split 0 1 (LTree.split 4 1 (LTree.steps [(1,1,2),(1,1,6),(1,2,1),(1,3,1),(1,6,1),(2,1,1),(2,1,2),(2,3,6),(3,2,2)] (LTree.split 0 0 (LTree.box [0,1,0,0,0,0,3,0] [0,11,4,0,1,0,8,0]) (LTree.split 2 0 (LTree.steps [(0,1,1),(1,0,1),(1,1,6),(1,3,1),(2,1,1)] (LTree.box [1,6,0,0,0,0,5,0] [1,10,0,0,1,0,8,0])) (LTree.split 4 0 (LTree.steps [(0,1,1),(1,0,1),(1,1,6),(2,1,1),(3,2,2)] (LTree.box [1,1,1,0,0,0,3,0] [1,7,3,0,0,0,7,0])) (LTree.cut 9))))) (LTree.split 1 3 (LTree.steps [(1,0,2),(2,1,2)] (LTree.split 0 0 (LTree.split 4 3 (LTree.steps [(1,1,2),(1,1,6),(1,2,6),(2,1,2)] (LTree.box [0,1,3,0,2,0,3,0] [0,3,5,0,3,0,5,0])) (LTree.split 1 2 (LTree.steps [(1,0,2)] (LTree.split 4 5 (LTree.steps [(1,1,2),(1,1,6),(1,2,6),(1,7,2),(2,1,2)] (LTree.box [0,1,5,0,4,0,3,0] [0,2,7,0,5,0,5,0])) (LTree.split 1 1 (LTree.steps [(1,0,2),(1,2,6)] (LTree.split 4 7 (LTree.steps [(1,1,2),(1,1,6),(1,2,6),(1,6,2),(2,1,2)] (LTree.box [0,1,7,0,6,0,4,0] [0,1,8,0,7,0,5,0])) (LTree.cut 17))) (LTree.cut 15)))) (LTree.cut 13))) (LTree.cut 9))) (LTree.cut 5))) (LTree.cut 3))) (LTree.cut 2))) (LTree.split 4 1 (LTree.split 1 0 (LTree.split 0 1 (LTree.steps [(1,1,2),(1,1,3),(1,1,6),(1,2,5),(1,2,6),(2,3,6)] (LTree.split 0 0 (LTree.steps [(1,1,2),(1,2,5),(2,3,6)] (LTree.box [0,0,0,1,0,0,0,0] [0,0,6,4,1,8,3,0])) (LTree.split 2 0 (LTree.steps [(0,1,5),(1,2,6),(2,1,3)] (LTree.box [1,0,0,2,0,0,0,0] [1,0,0,4,1,6,3,0])) (LTree.split 4 0 (LTree.steps [(1,1,2),(1,1,3),(1,2,5),(2,3,6),(3,2,2)] (LTree.box [1,0,1,1,0,0,0,0] [1,0,5,3,0,9,3,0])) (LTree.split 6 0 (LTree.steps [(0,1,5),(1,2,5)] (LTree.box [1,0,1,1,1,5,0,0] [1,0,7,4,1,10,0,0])) (LTree.cut 9)))))) (LTree.split 2 1 (LTree.split 3 1 (LTree.steps [(1,1,6),(2,1,2),(2,1,4),(2,1,5),(2,1,6),(2,3,0)] (LTree.box [2,0,1,1,0,0,3,0] [2,0,1,1,0,0,3,0])) (LTree.split 0 3 (LTree.steps [(1,1,3),(1,1,6),(1,2,5),(1,2,6)] (LTree.split 2 0 (LTree.steps [(0,1,5),(1,2,6)] (LTree.box [2,0,0,2,0,0,0,0] [3,0,0,5,1,9,4,0])) (LTree.split 4 0 (LTree.steps [(1,1,3),(1,3,5)] (LTree.box [2,0,1,2,0,0,0,0] [3,0,1,4,0,9,5,0])) (LTree.split 6 0 (LTree.steps [(0,1,5),(1,0,3),(1,0,5)] (LTree.box [2,0,1,3,1,6,0,0] [3,0,1,5,1,10,0,0])) (LTree.cut 9))))) (LTree.split 5 5 (LTree.steps [(0,1,6),(1,2,6)] (LTree.split 2 0 (LTree.split 4 0 (LTree.split 0 5 (LTree.steps [(1,1,3),(1,1,6),(1,2,6),(2,1,3)] (LTree.box [4,0,0,2,0,0,2,0] [5,0,0,4,0,5,6,0])) (LTree.split 5 4 (LTree.steps [(0,1,6),(1,2,6),(3,2,3)] (LTree.split 0 7 (LTree.steps [(1,1,3),(1,1,6),(1,2,6),(2,1,3)] (LTree.box [6,0,0,3,0,0,4,0] [7,0,0,4,0,4,7,0])) (LTree.split 5 3 (LTree.steps [(0,1,6)] (LTree.split 6 11 (LTree.steps [(0,1,0),(0,1,3),(1,0,3),(1,2,0),(2,1,3)] (LTree.split 5 1 (LTree.steps [(0,1,0),(0,1,6),(1,2,0)] (LTree.box [8,0,0,3,0,0,7,0] [13,0,0,4,0,1,11,0])) (LTree.split 6 7 (LTree.steps [(0,1,0),(1,2,0)] (LTree.box [8,0,0,3,0,2,6,0] [9,0,0,4,0,3,7,0])) (LTree.split 0 11 (LTree.steps [(0,1,0),(0,1,6),(2,1,3)] (LTree.box [9,0,0,4,0,2,8,0] [11,0,0,4,0,3,9,0])) (LTree.cut 41))))) (LTree.split 0 15 (LTree.steps [(1,1,0),(1,1,3),(1,1,6),(1,2,0),(1,2,6),(2,1,3),(3,2,3),(4,1,5)] (LTree.split 5 1 (LTree.box [13,0,0,4,0,0,12,0] [15,0,0,4,0,1,13,0]) (LTree.cut 41))) (LTree.cut 43)))) (LTree.cut 31)))) (LTree.cut 25))) (LTree.split 5 3 (LTree.steps [(1,2,6),(2,1,3)] (LTree.split 0 5 (LTree.steps [(1,1,3),(1,1,6),(1,2,6),(2,1,3)] (LTree.box [4,0,0,3,1,0,3,0] [5,0,0,4,1,3,6,0])) (LTree.split 5 2 (LTree.steps [(0,1,6)] (LTree.split 0 7 (LTree.steps [(1,1,3),(1,1,6),(1,2,6),(2,1,3)] (LTree.box [6,0,0,3,1,0,5,0] [7,0,0,4,1,2,7,0])) (LTree.split 5 1 (LTree.steps [(0,1,6)] (LTree.split 6 11 (LTree.steps [(0,1,0),(0,1,3),(1,0,3),(1,2,0),(2,1,3)] (LTree.box [8,0,0,3,1,0,7,0] [13,0,0,4,1,1,11,0])) (LTree.split 0 15 (LTree.steps [(1,0,3),(1,1,0),(1,1,3),(1,1,6),(1,2,0),(1,2,6),(2,1,3)] (LTree.box [13,0,0,4,1,0,12,0] [15,0,0,4,1,1,13,0])) (LTree.cut 43)))) (LTree.cut 33)))) (LTree.cut 27)))) (LTree.cut 11))) (LTree.split 4 0 (LTree.split 0 4 (LTree.steps [(1,1,3),(1,1,6),(1,2,6),(2,1,3),(3,1,5)] (LTree.box [4,0,1,2,0,1,2,0] [4,0,1,3,0,5,5,0])) (LTree.split 5 3 (LTree.steps [(0,1,6)] (LTree.split 0 6 (LTree.steps [(1,1,3),(1,1,6),(1,2,6),(2,1,3)] (LTree.box [5,0,1,2,0,0,4,0] [6,0,1,3,0,3,7,0])) (LTree.split 5 2 (LTree.steps [(0,1,6)] (LTree.split 0 8 (LTree.steps [(1,1,3),(1,1,6),(1,2,6),(2,1,3)] (LTree.box [7,0,1,2,0,0,6,0] [8,0,1,3,0,2,8,0])) (LTree.split 5 1 (LTree.steps [(0,1,6)] (LTree.split 0 10 (LTree.steps [(1,1,3),(1,1,6),(1,2,6),(2,1,3)] (LTree.box [9,0,1,2,0,0,8,0] [10,0,1,3,0,1,10,0])) (LTree.split 5 0 (LTree.steps [(0,1,6),(2,1,3),(2,1,6)] (LTree.split 6 11 (LTree.steps [(0,1,0),(0,1,3),(1,0,0),(1,0,3)] (LTree.box [11,0,1,3,0,0,11,0] [11,0,1,3,0,0,11,0])) (LTree.split 0 15 (LTree.steps [(1,1,0),(1,1,3),(1,1,6),(1,2,0),(1,2,6),(2,1,3),(2,5,6)] (LTree.box [13,0,1,3,0,0,12,0] [15,0,1,3,0,0,13,0])) (LTree.cut 43)))) (LTree.cut 39)))) (LTree.cut 37)))) (LTree.cut 29)))) (LTree.cut 23))) (LTree.cut 9)))) (LTree.cut 8)))) (LTree.split 5 3 (LTree.steps [(0,1,6)] (LTree.split 4 0 (LTree.split 0 3 (LTree.steps [(1,1,2),(1,1,3),(1,1,6),(2,1,2),(2,1,3),(2,3,6),(3,2,2)] (LTree.box [2,0,2,1,0,0,2,0] [3,0,3,2,0,3,5,0])) (LTree.split 5 2 (LTree.steps [(0,1,6)] (LTree.split 0 5 (LTree.steps [(1,1,2),(1,1,3),(1,1,6),(1,2,6),(2,1,2),(2,1,3),(3,2,2)] (LTree.box [4,0,2,1,0,0,4,0] [5,0,3,2,0,2,7,0])) (LTree.split 5 1 (LTree.steps [(0,1,6)] (LTree.split 0 7 (LTree.steps [(1,1,2),(1,1,3),(1,1,6),(1,2,6),(2,1,2),(2,1,3),(2,3,6),(3,1,2)] (LTree.box [6,0,2,1,0,0,6,0] [7,0,3,2,0,1,8,0])) (LTree.split 5 0 (LTree.steps [(0,1,6)] (LTree.split 0 9 (LTree.steps [(1,1,2),(1,1,3),(1,1,6),(1,2,6),(1,8,2),(2,1,2),(2,1,3)] (LTree.box [8,0,2,1,0,0,8,0] [9,0,3,2,0,0,10,0])) (LTree.cut 18))) (LTree.cut 16)))) (LTree.cut 14)))) (LTree.cut 12))) (LTree.cut 9))) (LTree.cut 6)))) (LTree.split 5 0 (LTree.steps [(0,1,6)] (LTree.split 0 1 (LTree.steps [(1,1,2),(1,1,3),(1,1,6),(1,2,1),(1,3,1),(1,6,1),(2,1,1),(2,1,2),(2,3,6),(3,2,2),(3,2,3)] (LTree.split 0 0 (LTree.box [0,1,0,1,0,0,2,0] [0,7,2,2,1,0,6,0]) (LTree.split 2 0 (LTree.steps [(1,0,1),(1,2,6)] (LTree.box [1,1,0,1,0,0,3,0] [1,6,0,2,1,0,6,0])) (LTree.split 4 0 (LTree.steps [(0,1,1),(0,1,6),(1,0,1),(1,1,6),(2,1,1),(2,1,3),(3,2,2)] (LTree.box [1,1,1,1,0,0,3,0] [1,3,1,1,0,0,5,0])) (LTree.cut 9))))) (LTree.cut 3))) (LTree.cut 2))) (LTree.cut 1))) (LTree.split 0 1 (LTree.split 3 0 (LTree.split 1 0 (LTree.steps [(1,0,2)] (LTree.split 5 0 (LTree.split 4 0 (LTree.steps [(1,1,2),(1,1,6),(1,1,7),(1,2,6),(2,1,2),(2,3,6),(2,3,7)] (LTree.box [0,0,2,0,0,0,0,1] [1,0,3,0,0,0,2,2])) (LTree.split 6 0 (LTree.steps [(1,2,7),(2,1,2)] (LTree.split 2 11 (LTree.steps [(0,1,4),(0,1,7),(1,0,4),(1,2,7),(2,1,4)] (LTree.box [0,0,3,0,1,0,0,2] [1,0,11,0,12,0,0,4])) (LTree.split 4 15 (LTree.steps [(0,1,7),(1,1,2),(1,1,4),(1,1,7),(2,1,2),(2,1,4),(2,3,7)] (LTree.box [0,0,12,0,13,0,0,3] [1,0,14,0,15,0,0,4])) (LTree.cut 42)))) (LTree.split 0 0 (LTree.steps [(0,1,2)] (LTree.split 6 1 (LTree.split 7 1 (LTree.steps [(1,2,2),(1,3,4),(1,4,4),(1,5,4),(1,8,4),(2,1,4)] (LTree.box [0,0,3,0,1,0,1,1] [0,0,5,0,4,0,1,1])) (LTree.split 2 11 (LTree.steps [(0,1,2),(0,1,4),(0,1,7),(1,0,4),(1,1,4),(1,2,2),(1,2,7),(2,1,4)] (LTree.box [0,0,6,0,4,0,1,2] [0,0,11,0,12,0,1,2])) (LTree.split 4 15 (LTree.steps [(1,1,2),(1,1,4),(1,1,7),(1,2,7),(1,3,2),(1,5,2),(2,1,4)] (LTree.box [0,0,12,0,12,0,1,3] [0,0,14,0,15,0,1,3])) (LTree.cut 42)))) (LTree.split 2 7 (LTree.steps [(0,1,2),(0,1,4),(0,1,6),(0,1,7),(1,0,4),(1,2,6),(1,2,7)] (LTree.box [0,0,4,0,1,0,2,1] [0,0,7,0,6,0,2,1])) (LTree.split 4 9 (LTree.steps [(1,1,2),(1,1,4),(1,1,6),(1,1,7),(1,2,6),(1,2,7),(2,1,2),(2,1,4),(2,3,6)] (LTree.box [0,0,8,0,6,0,2,1] [0,0,10,0,9,0,3,2])) (LTree.cut 19))))) (LTree.cut 9)))) (LTree.split 4 1 (LTree.steps [(1,1,2),(1,1,6),(1,1,7),(1,2,5),(1,2,6),(2,1,2),(2,3,6),(2,3,7)] (LTree.split 0 0 (LTree.steps [(0,1,5),(1,1,2),(1,2,5),(2,3,6)] (LTree.box [0,0,3,0,0,1,0,1] [0,0,6,0,1,5,1,2])) (LTree.split 4 0 (LTree.steps [(1,1,2),(1,2,5),(3,2,2),(3,7,5)] (LTree.box [1,0,3,0,0,1,0,1] [1,0,5,0,0,5,2,2])) (LTree.split 6 0 (LTree.box [1,0,3,0,1,1,0,1] [1,0,7,0,1,7,0,2]) (LTree.cut 9))))) (LTree.cut 4)))) (LTree.split 5 0 (LTree.split 4 1 (LTree.steps [(1,1,2),(1,1,6),(1,1,7),(1,2,1),(1,3,1),(1,4,1),(1,5,1),(2,1,1),(2,1,2),(2,3,6),(3,2,2)] (LTree.split 0 0 (LTree.box [0,1,0,0,0,0,0,1] [0,10,3,0,1,0,6,4]) (LTree.split 2 0 (LTree.steps [(1,0,1),(2,1,1)] (LTree.box [1,4,0,0,0,0,0,1] [1,10,0,0,1,0,6,4])) (LTree.split 4 0 (LTree.steps [(1,1,6),(1,1,7),(2,1,1)] (LTree.box [1,1,1,0,0,0,0,1] [1,6,3,0,0,0,5,3])) (LTree.split 6 0 (LTree.steps [(0,1,1),(0,1,7),(1,0,1)] (LTree.box [1,1,1,0,1,0,0,2] [1,5,3,0,1,0,0,4])) (LTree.cut 9)))))) (LTree.split 6 1 (LTree.split 7 1 (LTree.steps [(1,1,2),(1,2,0),(1,2,1),(1,2,2),(1,2,6),(1,3,4),(1,4,4),(1,5,4),(1,8,4),(2,1,4)] (LTree.box [0,1,3,0,2,0,1,1] [0,1,3,0,2,0,1,1])) (LTree.split 4 3 (LTree.steps [(1,1,2),(1,1,7),(1,2,1),(1,3,1),(1,6,1),(2,1,1),(2,1,2)] (LTree.split 0 0 (LTree.box [0,1,0,0,2,0,0,2] [0,10,4,0,3,0,1,5]) (LTree.split 2 0 (LTree.steps [(0,1,1),(1,0,1),(1,1,7),(2,1,1)] (LTree.box [1,7,0,0,2,0,0,3] [1,10,0,0,3,0,1,5])) (LTree.split 6 0 (LTree.steps [(0,1,1),(1,0,1),(2,3,7)] (LTree.box [1,1,1,0,2,0,0,3] [1,8,4,0,3,0,0,5])) (LTree.cut 9))))) (LTree.split 1 5 (LTree.steps [(1,0,2),(2,1,2)] (LTree.split 0 0 (LTree.split 4 5 (LTree.steps [(1,1,2),(1,1,7),(2,1,2)] (LTree.split 4 4 (LTree.steps [(2,1,2),(2,3,7)] (LTree.box [0,1,3,0,4,0,0,2] [0,5,5,0,4,0,1,3])) (LTree.split 6 0 (LTree.box [0,1,3,0,5,0,0,2] [0,5,6,0,5,0,0,4]) (LTree.split 1 3 (LTree.steps [(0,1,2),(0,1,7),(1,0,2),(2,3,7),(2,5,1)] (LTree.box [0,1,5,0,5,0,1,2] [0,2,6,0,5,0,1,2])) (LTree.cut 22))))) (LTree.split 1 4 (LTree.steps [(1,0,2),(2,1,2)] (LTree.split 6 0 (LTree.steps [(2,3,7)] (LTree.split 4 7 (LTree.steps [(1,1,2),(1,1,7),(2,1,2)] (LTree.box [0,1,5,0,6,0,0,3] [0,4,7,0,7,0,0,4])) (LTree.split 1 3 (LTree.steps [(0,1,2),(1,0,2)] (LTree.split 2 11 (LTree.steps [(0,1,4),(0,1,7),(1,0,4),(1,2,7),(2,1,4)] (LTree.split 1 1 (LTree.steps [(0,1,2),(1,0,4),(1,2,7)] (LTree.box [0,1,8,0,8,0,0,3] [0,1,11,0,13,0,0,3])) (LTree.split 2 7 (LTree.steps [(0,1,4),(0,1,7),(1,0,4)] (LTree.box [0,2,7,0,8,0,0,3] [0,3,7,0,9,0,0,3])) (LTree.split 4 11 (LTree.steps [(1,0,2),(2,1,4)] (LTree.box [0,2,8,0,9,0,0,3] [0,3,10,0,11,0,0,4])) (LTree.cut 40))))) (LTree.split 4 15 (LTree.steps [(1,1,2),(1,1,4),(1,1,7),(1,2,7),(2,1,2),(2,1,4),(2,3,7)] (LTree.split 1 1 (LTree.box [0,1,12,0,13,0,0,4] [0,1,13,0,15,0,0,4]) (LTree.cut 40))) (LTree.cut 42)))) (LTree.cut 30)))) (LTree.split 1 3 (LTree.split 4 6 (LTree.steps [(1,1,2),(1,1,7),(2,1,2)] (LTree.box [0,1,5,0,6,0,1,2] [0,3,7,0,6,0,1,3])) (LTree.split 1 2 (LTree.steps [(0,1,2),(1,0,2)] (LTree.split 4 8 (LTree.steps [(1,1,2),(1,1,7),(2,1,2)] (LTree.box [0,1,7,0,7,0,1,2] [0,2,8,0,8,0,1,3])) (LTree.split 1 1 (LTree.steps [(0,1,2),(1,0,2)] (LTree.split 4 10 (LTree.steps [(1,1,2),(1,1,7),(1,4,2),(2,1,2)] (LTree.box [0,1,9,0,9,0,1,2] [0,1,10,0,10,0,1,3])) (LTree.cut 38))) (LTree.cut 36)))) (LTree.cut 28))) (LTree.cut 22)))) (LTree.cut 24))) (LTree.split 6 0 (LTree.steps [(1,2,7)] (LTree.split 1 3 (LTree.steps [(1,0,2)] (LTree.split 4 5 (LTree.steps [(1,1,2),(1,1,7),(2,1,2)] (LTree.box [1,1,4,0,4,0,0,3] [1,3,6,0,5,0,0,4])) (LTree.split 1 2 (LTree.steps [(0,1,2),(1,0,2)] (LTree.split 4 7 (LTree.steps [(1,1,2),(1,1,7),(2,1,2)] (LTree.box [1,1,6,0,6,0,0,3] [1,2,7,0,7,0,0,4])) (LTree.split 1 1 (LTree.steps [(0,1,2),(1,0,2)] (LTree.split 2 11 (LTree.steps [(0,1,4),(0,1,7),(1,0,4),(1,2,7)] (LTree.box [1,1,8,0,8,0,0,3] [1,1,11,0,13,0,0,4])) (LTree.split 4 15 (LTree.steps [(0,1,7),(1,1,2),(1,1,4),(1,1,7),(2,1,2),(2,1,4),(2,3,7),(3,1,4)] (LTree.box [1,1,12,0,14,0,0,4] [1,1,13,0,15,0,0,4])) (LTree.cut 42)))) (LTree.cut 32)))) (LTree.cut 26)))) (LTree.cut 10))) (LTree.cut 9)))) (LTree.cut 7)))) (LTree.split 1 3 (LTree.steps [(0,1,2),(1,0,2),(2,1,2)] (LTree.split 0 0 (LTree.split 4 3 (LTree.steps [(1,1,2),(1,1,6),(1,1,7),(1,2,6),(2,1,2),(2,3,6)] (LTree.box [0,1,3,0,2,0,2,1] [0,3,5,0,3,0,3,2])) (LTree.split 1 2 (LTree.steps [(0,1,2),(1,0,2)] (LTree.split 4 5 (LTree.steps [(1,1,2),(1,1,6),(1,1,7),(1,2,6),(2,1,2),(2,3,6),(3,2,2)] (LTree.box [0,1,5,0,4,0,2,1] [0,2,6,0,5,0,3,2])) (LTree.split 1 1 (LTree.steps [(0,1,2),(1,0,2)] (LTree.split 4 7 (LTree.steps [(1,1,2),(1,1,6),(1,1,7),(1,2,6),(2,1,2),(2,3,6)] (LTree.box [0,1,7,0,6,0,2,1] [0,1,8,0,7,0,3,2])) (LTree.cut 17))) (LTree.cut 15)))) (LTree.cut 13))) (LTree.cut 9))) (LTree.cut 5)))) (LTree.cut 2))) (LTree.split 4 1 (LTree.steps [(1,1,2),(1,1,3),(1,1,6),(1,1,7)] (LTree.split 1 0 (LTree.steps [(0,1,5),(1,2,5),(1,2,6),(2,3,6),(2,3,7)] (LTree.split 0 0 (LTree.steps [(1,1,2),(1,2,5),(2,3,6)] (LTree.box [0,0,0,1,0,0,0,1] [0,0,4,3,1,4,1,2])) (LTree.split 2 0 (LTree.steps [(0,1,5),(1,2,6),(2,1,3)] (LTree.box [1,0,0,2,0,0,0,1] [1,0,0,3,1,3,1,2])) (LTree.split 4 0 (LTree.steps [(1,1,2),(1,1,3),(1,2,5),(3,2,2)] (LTree.box [1,0,1,1,0,0,0,1] [1,0,3,2,0,5,2,2])) (LTree.split 6 0 (LTree.box [1,0,1,1,1,0,0,1] [1,0,5,3,1,6,0,2]) (LTree.cut 9)))))) (LTree.split 5 0 (LTree.steps [(0,1,1),(1,0,1),(2,1,1),(2,1,2),(2,1,3),(2,3,6)] (LTree.split 0 0 (LTree.box [0,1,0,1,0,0,0,1] [0,6,2,2,1,0,4,3]) (LTree.split 2 0 (LTree.box [1,1,0,1,0,0,0,1] [1,6,0,2,1,0,4,3]) (LTree.split 4 0 (LTree.steps [(1,0,1),(1,1,6),(1,1,7),(1,4,6),(2,1,1),(2,1,2),(2,1,3)] (LTree.box [1,1,1,1,0,0,1,1] [1,2,1,1,0,0,3,2])) (LTree.split 6 0 (LTree.steps [(0,1,1),(0,1,7),(1,0,1),(1,0,2),(1,0,3)] (LTree.box [1,1,1,1,1,0,0,2] [1,2,1,1,1,0,0,3])) (LTree.cut 9)))))) (LTree.cut 2)))) (LTree.cut 1))) (LTree.cut 0)))


-- Each tuple is an edge with its two endpoints and its two incident faces.
-- We found these maps by splitting the one-vertex torus and sliding edge ends.
private def extras : List Wit := [
  ⟨[2,5,5,5,5,5,5,5,5,5,5,5,5,5,5],[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6],7,19,[(1,2,16,1),(8,1,16,5),(8,1,8,1),(8,11,5,19),(5,7,19,4),(5,6,4,17),(5,4,17,18),(3,4,2,3),(3,9,3,6),(9,10,7,6),(6,0,0,18),(2,12,9,10),(11,0,18,0),(10,3,11,6),(13,9,7,12),(13,14,12,13),(7,11,19,14),(8,5,19,8),(6,7,4,14),(14,12,15,13),(9,14,17,12),(2,10,10,16),(3,12,11,15),(14,3,2,15),(2,8,16,1),(11,6,0,14),(2,13,16,9),(13,12,13,9),(4,6,17,18),(1,5,8,18),(9,4,3,17),(1,11,18,5),(14,4,17,2),(10,12,10,11),(10,13,7,16)]⟩,
  ⟨[2,4,5,5,5,5,5,5,5,5,5,5,5,5],[3,3,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6],8,17,[(2,3,1,2),(3,9,7,2),(7,9,6,7),(1,9,15,6),(1,0,4,0),(8,13,17,15),(8,4,3,17),(11,4,12,13),(10,11,8,9),(5,10,14,9),(5,6,5,14),(6,12,10,11),(12,11,12,8),(6,10,11,16),(12,4,17,12),(13,12,17,10),(3,8,3,15),(5,6,14,16),(3,4,1,3),(7,1,4,6),(13,9,16,15),(7,3,7,15),(11,2,13,14),(1,7,0,15),(12,10,8,11),(7,0,0,4),(13,6,10,5),(2,9,2,16),(2,10,16,14),(4,2,1,13),(5,11,9,14),(13,5,5,16)]⟩,
  ⟨[2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6],[3,5,5,5,5,5,5,5,5,5,5,5,5,5],18,5,[(1,2,1,2),(16,1,1,4),(15,16,3,4),(10,11,1,7),(3,4,6,7),(18,5,6,8),(3,6,7,9),(10,2,10,1),(7,8,5,10),(18,15,8,2),(7,4,10,6),(12,13,13,8),(16,11,3,1),(9,16,12,4),(9,17,11,12),(5,3,6,9),(8,2,2,10),(13,0,13,0),(12,14,9,13),(15,14,13,3),(18,7,5,6),(15,13,8,0),(10,4,7,10),(17,17,11,12),(14,6,9,3),(15,0,0,13),(17,17,12,11),(6,11,7,3),(18,8,2,5),(1,15,2,4),(12,5,8,9),(17,16,11,12),(16,9,11,4)]⟩,
  ⟨[2,5,5,5,5,5,5,5,5,5,5,5,5,5,5],[4,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,5,6,6,6],14,19,[(0,1,0,17),(0,10,17,0),(11,10,12,17),(11,2,9,10),(2,3,1,19),(10,11,9,0),(6,1,17,7),(5,6,3,16),(5,6,6,7),(6,9,6,16),(5,13,16,11),(9,12,13,14),(12,8,18,8),(4,14,2,18),(7,4,4,5),(4,8,4,2),(7,8,8,4),(7,13,5,16),(12,4,15,18),(1,11,0,17),(7,12,14,8),(9,5,6,11),(5,1,7,3),(12,13,13,15),(10,3,12,1),(2,8,19,18),(3,11,12,10),(3,14,18,19),(3,2,10,18),(7,9,16,14),(10,2,1,9),(9,13,11,13),(13,4,5,15),(14,8,2,19),(1,6,17,3)]⟩,
  ⟨[2,3,5,5,5,5,5,5,5,5,5,5,5,5,5],[4,3,3,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6],14,18,[(2,3,1,2),(2,7,8,1),(6,7,5,4),(14,6,15,4),(14,4,18,15),(4,5,3,0),(5,8,6,7),(9,8,9,10),(8,11,9,7),(11,10,11,16),(10,1,11,12),(11,5,16,7),(0,5,0,16),(0,6,16,0),(3,7,1,5),(6,4,15,0),(11,9,9,17),(8,2,13,10),(12,4,15,15),(13,2,8,13),(2,9,2,10),(3,6,5,16),(7,14,18,4),(13,5,6,3),(3,9,14,2),(12,12,15,17),(10,9,17,14),(10,3,14,16),(1,12,17,12),(10,12,12,17),(1,11,11,17),(7,13,8,18),(13,8,13,6),(13,4,3,18)]⟩,
  ⟨[2,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6],[4,3,5,5,5,5,5,5,5,5,5,5,5],16,7,[(13,1,2,3),(16,13,7,6),(14,3,6,8),(2,14,4,5),(4,5,5,9),(13,6,10,1),(5,15,8,9),(7,16,7,11),(1,8,2,4),(2,1,3,4),(9,8,0,2),(13,10,3,10),(6,15,10,8),(11,2,3,5),(15,0,0,11),(16,12,6,9),(11,4,5,12),(7,9,11,2),(5,14,5,8),(7,13,2,7),(15,14,10,4),(12,4,12,9),(0,9,0,11),(16,15,9,11),(3,6,1,8),(13,3,1,6),(8,15,0,4),(10,14,12,10),(10,11,3,12),(12,14,6,12)]⟩,
  ⟨[2,3,3,3,3,3,3,3,3,3,3,3,3,3,5,6,6,6],[4,5,5,5,5,5,5,5,5,5,5,5,5],17,6,[(1,2,1,2),(15,3,3,1),(5,16,3,5),(6,3,7,3),(7,8,2,8),(14,5,11,5),(14,4,6,4),(0,17,0,5),(2,3,1,7),(1,11,12,1),(17,12,0,10),(9,10,9,10),(5,6,11,3),(8,9,9,8),(16,12,8,0),(13,2,2,7),(10,15,9,4),(15,16,11,3),(14,17,5,6),(4,17,6,10),(6,15,11,7),(10,4,4,10),(14,11,4,12),(16,7,12,8),(13,8,9,2),(14,16,12,11),(13,15,7,9),(1,7,2,12),(15,11,1,4),(0,16,5,0),(9,12,10,8)]⟩,
  ⟨[2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6],[4,4,5,5,5,5,5,5,5,5,5,5,5,5],17,7,[(1,2,2,3),(17,16,7,2),(9,1,2,8),(15,5,6,8),(16,9,9,8),(18,6,9,1),(6,17,7,1),(8,5,10,6),(7,8,10,5),(3,4,4,5),(10,7,10,11),(3,8,5,6),(11,0,0,3),(15,0,3,0),(18,18,1,4),(4,12,12,5),(18,17,1,9),(7,12,5,11),(16,2,13,2),(13,11,0,13),(13,15,11,0),(10,13,11,13),(14,15,6,12),(1,15,3,8),(15,12,11,12),(16,5,8,10),(6,16,9,7),(10,16,13,10),(3,14,6,4),(14,18,12,4),(2,11,13,3),(9,17,9,2),(4,18,4,12)]⟩,
  ⟨[2,3,4,5,5,5,5,5,5,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6],3,19,[(0,4,1,0),(5,4,4,17),(5,2,2,3),(6,2,16,2),(7,8,5,17),(3,9,16,19),(5,6,0,2),(5,10,3,4),(11,3,16,18),(2,11,16,6),(2,10,6,3),(9,12,7,19),(13,8,17,18),(14,12,8,9),(8,14,5,10),(9,8,18,11),(7,14,8,5),(9,15,11,7),(13,0,1,0),(1,15,12,13),(7,12,19,8),(6,10,14,15),(11,10,15,6),(8,15,10,11),(12,1,12,9),(11,9,18,16),(4,6,14,0),(15,12,12,7),(10,4,14,4),(11,6,16,15),(1,14,13,9),(4,13,1,17),(13,5,0,17),(14,15,13,10),(7,13,17,18),(3,7,19,18)]⟩,
  ⟨[2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6],[5,3,5,5,5,5,5,5,5,5,5,5,5,5],16,13,[(1,15,2,3),(5,17,2,6),(0,15,0,2),(12,5,0,6),(13,12,11,6),(10,11,10,11),(11,15,10,0),(2,17,4,7),(2,3,1,4),(4,3,4,5),(6,7,13,5),(6,8,5,7),(7,4,9,5),(16,9,8,9),(12,11,11,0),(13,14,6,12),(17,15,4,10),(3,8,1,5),(18,9,3,8),(15,9,9,3),(18,18,3,12),(10,14,12,10),(18,1,8,3),(2,8,7,1),(6,16,7,13),(16,17,7,8),(15,4,4,9),(7,16,13,9),(1,17,8,2),(14,17,6,10),(5,0,0,2),(13,18,12,11),(18,10,12,11)]⟩,
  ⟨[2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,5,6,6,6],[5,5,5,5,5,5,5,5,5,5,5,5,5,5],16,7,[(17,1,1,2),(7,17,8,11),(6,7,8,9),(5,8,5,9),(4,5,5,6),(9,8,10,5),(10,5,6,9),(2,9,4,5),(2,3,3,4),(3,18,12,4),(6,19,10,8),(11,12,1,13),(11,16,13,7),(13,19,12,3),(13,4,3,6),(14,16,2,13),(18,12,0,1),(1,11,1,7),(1,16,7,2),(19,19,8,12),(14,0,13,0),(7,10,11,9),(10,18,11,6),(17,18,4,1),(17,19,8,10),(8,6,10,9),(15,18,0,11),(17,15,2,11),(17,9,10,4),(19,3,12,3),(2,4,5,3),(13,18,6,12),(15,14,2,0),(0,12,13,0)]⟩,
  ⟨[3,3,5,5,5,5,5,5,5,5,5,5,5,5],[3,3,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6],9,17,[(2,3,1,14),(2,4,14,2),(5,2,15,3),(7,4,2,6),(8,3,7,1),(11,3,14,8),(2,7,2,3),(10,5,17,9),(10,9,4,17),(9,6,4,5),(12,3,8,10),(4,0,0,6),(1,0,16,0),(6,10,4,11),(13,10,11,16),(13,6,12,11),(12,1,16,15),(5,11,17,13),(5,12,13,15),(3,13,7,10),(7,5,9,3),(8,13,12,7),(7,10,16,9),(0,7,16,6),(13,12,16,10),(11,9,17,5),(6,8,12,14),(12,11,13,8),(8,2,1,15),(4,8,14,15),(1,4,0,15),(6,11,14,5)]⟩,
  ⟨[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,5,6,6,6],[3,5,5,5,5,5,5,5,5,5,5,5,5,5],18,13,[(1,2,1,2),(9,10,1,12),(2,16,3,2),(16,3,3,4),(5,3,6,3),(8,17,10,6),(17,18,11,8),(18,6,7,8),(15,18,7,13),(4,15,5,0),(4,7,9,5),(16,15,10,13),(11,8,9,6),(12,16,2,11),(11,5,6,12),(0,8,10,9),(2,9,1,3),(13,1,1,7),(15,0,10,0),(18,16,11,13),(11,7,12,9),(6,12,2,8),(17,16,10,4),(7,10,12,5),(14,17,4,8),(6,1,7,2),(17,3,4,6),(9,5,12,3),(14,12,8,11),(13,10,5,1),(0,4,9,0),(15,13,5,7),(14,17,11,4)]⟩,
  ⟨[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6],[3,4,5,5,5,5,5,5,5,5,5,5,5,5,5],19,14,[(1,16,2,3),(16,19,2,14),(6,7,6,3),(0,4,6,0),(0,3,0,5),(5,4,7,6),(10,3,5,7),(19,8,8,14),(8,9,8,9),(9,11,1,9),(17,2,1,4),(17,11,10,1),(9,2,8,1),(17,18,11,12),(18,12,11,4),(16,18,12,3),(7,0,6,5),(17,16,12,11),(16,13,9,11),(18,2,4,8),(13,11,9,10),(7,1,5,3),(6,5,13,6),(12,13,11,10),(19,14,2,13),(6,18,3,13),(15,17,10,12),(19,18,13,8),(17,15,4,12),(12,15,10,4),(4,3,7,0),(16,8,14,9),(14,10,2,7),(5,14,13,7),(10,1,2,5)]⟩,
  ⟨[3,3,4,5,5,5,5,5,5,5,5,5,5,5,5],[4,3,3,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6],7,18,[(3,4,1,2),(9,3,7,2),(9,10,0,7),(4,5,9,10),(0,5,3,15),(10,12,17,18),(11,12,8,17),(6,13,15,5),(6,8,5,6),(13,11,17,11),(10,14,0,16),(7,1,4,16),(4,6,12,9),(10,3,18,7),(12,1,13,4),(2,11,8,17),(0,14,15,0),(2,12,13,8),(10,2,16,17),(8,13,14,15),(8,13,5,11),(4,9,10,2),(7,3,16,18),(1,2,13,16),(8,11,11,14),(13,11,14,17),(9,0,3,0),(9,5,10,3),(8,5,15,6),(4,14,1,12),(6,5,6,9),(14,6,15,12),(3,14,16,1),(7,12,18,4)]⟩,
  ⟨[3,3,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6],[4,3,4,5,5,5,5,5,5,5,5,5,5,5],17,13,[(1,14,3,4),(17,14,8,5),(2,15,5,6),(4,5,8,1),(6,17,13,9),(14,7,8,4),(15,8,11,3),(5,17,8,13),(9,14,7,3),(0,16,7,0),(0,3,0,2),(3,16,0,10),(14,10,7,11),(15,14,5,11),(15,11,6,12),(2,12,4,5),(6,5,1,13),(15,1,3,6),(13,10,11,2),(16,16,12,0),(9,16,10,7),(7,12,9,4),(9,8,3,10),(1,2,4,6),(6,4,9,1),(10,0,7,2),(17,12,5,9),(11,16,12,12),(15,11,12,6),(3,13,10,2),(13,8,10,11),(7,4,8,9)]⟩,
  ⟨[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6],[4,3,5,5,5,5,5,5,5,5,5,5,5,5,5],19,14,[(16,1,2,3),(19,16,14,6),(3,4,2,7),(7,8,3,10),(16,9,11,6),(10,5,10,8),(18,5,8,9),(19,16,6,3),(11,18,12,9),(12,3,2,8),(7,19,7,3),(0,18,5,9),(2,17,4,5),(6,2,1,5),(0,6,0,5),(17,13,4,13),(10,7,7,10),(17,18,0,5),(3,10,7,8),(18,0,0,9),(8,1,3,12),(16,14,6,11),(5,11,10,9),(1,12,2,12),(11,8,10,12),(16,4,14,2),(9,15,11,13),(14,13,13,11),(17,6,1,0),(17,2,4,1),(19,4,7,14),(13,15,4,11),(9,14,13,6),(18,12,12,8),(17,15,13,4)]⟩,
  ⟨[3,5,5,5,5,5,5,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6],13,18,[(1,2,1,2),(13,1,3,4),(1,0,2,7),(2,0,0,2),(13,10,4,18),(0,10,0,7),(6,9,13,18),(5,6,8,9),(6,7,8,10),(4,9,12,13),(3,4,5,6),(7,4,6,10),(4,6,13,10),(11,7,15,16),(8,8,16,11),(11,8,16,16),(8,12,11,14),(11,5,16,17),(11,12,17,17),(3,11,15,17),(3,7,6,15),(7,5,8,16),(12,12,14,17),(12,8,11,14),(10,5,0,9),(4,2,5,12),(2,9,1,12),(9,1,1,3),(9,13,3,18),(3,5,17,0),(10,6,9,18),(1,10,7,4),(3,2,0,5)]⟩,
  ⟨[3,4,5,5,5,5,5,5,5,5,5,5,5],[5,3,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6],12,16,[(2,3,14,1),(8,2,7,15),(3,9,14,8),(9,10,0,8),(6,2,9,1),(1,6,4,5),(4,9,3,10),(4,5,2,3),(7,5,6,16),(10,1,11,12),(6,8,13,9),(4,7,6,2),(9,0,14,10),(3,6,5,1),(2,8,9,15),(8,11,13,7),(12,8,15,15),(0,10,14,0),(3,1,12,5),(5,9,0,3),(3,10,8,12),(7,5,16,2),(12,7,16,15),(6,11,4,13),(4,5,0,6),(10,11,14,11),(11,1,4,11),(12,7,15,16),(2,11,7,14),(4,0,10,0)]⟩,
  ⟨[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6],[5,3,4,5,5,5,5,5,5,5,5,5,5,5,5],18,14,[(0,1,0,3),(8,18,14,3),(18,6,2,6),(4,5,6,7),(17,6,4,2),(2,3,4,5),(3,7,8,5),(17,16,10,11),(16,9,9,9),(10,16,11,12),(11,12,13,7),(6,2,4,6),(11,5,7,5),(16,16,11,9),(0,12,7,0),(16,19,10,12),(17,9,9,10),(9,17,9,10),(19,18,2,14),(1,8,1,3),(13,17,4,11),(7,11,13,5),(13,3,8,4),(12,14,13,0),(0,4,3,7),(19,1,1,0),(10,15,12,8),(14,19,12,0),(15,14,12,13),(7,15,8,13),(13,10,11,8),(19,17,10,2),(18,4,6,3),(2,5,5,6),(19,8,14,1)]⟩
]

private theorem extraCheck : extras.all checkWit = true := by decide +kernel

private def extraWit (i : ℕ) := extras[i]?

private theorem extraSound (i : ℕ) (w : Wit) (h : extraWit i = some w) :
    checkWit w = true :=
  List.all_eq_true.mp extraCheck w (List.mem_of_getElem? h)

private def extraTree : ITree := (ITree.B 2611344343392 5 false (ITree.B 1134274445316 11 false (ITree.B 481040531872 2 false (ITree.B 1476820996 1 false (ITree.B 470253572 0 false ITree.N ITree.N) ITree.N) (ITree.B 1101022068740 13 true (ITree.B 1099948294179 12 true ITree.N ITree.N) ITree.N)) (ITree.B 1614911899040 13 false (ITree.B 1580584665504 12 false (ITree.B 1546192454016 11 true ITree.N ITree.N) ITree.N) (ITree.B 2233819660292 4 false (ITree.B 2199493509155 3 false ITree.N ITree.N) ITree.N))) (ITree.B 4433916690436 8 false (ITree.B 3334371475460 14 false (ITree.B 2680063788416 7 false (ITree.B 2645736554880 6 false ITree.N ITree.N) ITree.N) (ITree.B 3813935186336 16 false (ITree.B 3745215710560 15 false ITree.N ITree.N) ITree.N)) (ITree.B 5497994838019 17 false (ITree.B 4913479287200 10 false (ITree.B 4879087075712 9 false ITree.N ITree.N) ITree.N) (ITree.B 6012958442880 19 false (ITree.B 5499001405443 18 false ITree.N ITree.N) ITree.N))))
private theorem extraOk : extraTree.allOk extraWit true = true := by decide +kernel

private def okKeyLe6 (k : ℕ) : Bool :=
  (itLe6.find k).isSome || (extraTree.find k).isSome

private def okKeyGe4 (k : ℕ) : Bool := (itGe4.find k).isSome

private theorem le6Tree_ok : checkLTree cutVecs okKeyLe6 le6Tree (List.replicate 8 (0, none)) = true := by decide +kernel
private theorem ge4All_ok : checkGe4All okKeyGe4 = true := by decide +kernel

private theorem sum_Icc_3_6 (f : ℕ → ℕ) : ∑ k ∈ Icc 3 6, f k = f 3 + f 4 + f 5 + f 6 := by
  have : Icc 3 6 = ({3, 4, 5, 6} : Finset ℕ) := by decide
  rw [this]; simp [add_assoc]

private theorem sum_Icc_4_10 (f : ℕ → ℕ) :
    ∑ k ∈ Icc 4 10, f k = f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  have : Icc 4 10 = ({4, 5, 6, 7, 8, 9, 10} : Finset ℕ) := by decide
  rw [this]; simp [add_assoc]

end Helpers

end TorusFrames

open TorusFrames in
private theorem prev_H3_solution : OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H2_R1.H3 := by
  intro n m e d t x y S T hx hy he he4 sd st dx2 dx3 ty3 ty5 hd ht ran hcut
  rcases ran with ⟨hS6, hT6⟩ | ⟨hS4, hT4⟩
  · -- <= 6 branch
    let cS : List ℕ := [cntD d S 3, cntD d S 4, cntD d S 5, cntD d S 6]
    let cT : List ℕ := [cntD t T 3, cntD t T 4, cntD t T 5, cntD t T 6]
    let v : List ℕ := cS ++ cT
    have hcardS : S.card = cntD d S 3 + cntD d S 4 + cntD d S 5 + cntD d S 6 := by
      rw [card_eq_sum_cntD d S 3 6 (fun i hi => ⟨(hd i hi).1, hS6 i hi⟩), sum_Icc_3_6]
    have hcardT : T.card = cntD t T 3 + cntD t T 4 + cntD t T 5 + cntD t T 6 := by
      rw [card_eq_sum_cntD t T 3 6 (fun j hj => ⟨(ht j hj).1, hT6 j hj⟩), sum_Icc_3_6]
    have hsumS : ∑ i ∈ S, d i = 3 * cntD d S 3 + 4 * cntD d S 4 + 5 * cntD d S 5 + 6 * cntD d S 6 := by
      rw [show (∑ i ∈ S, d i) = ∑ i ∈ S, id (d i) from rfl, sum_eq_sum_cntD d S 3 6 id (fun i hi => ⟨(hd i hi).1, hS6 i hi⟩), sum_Icc_3_6]; simp; ring
    have hsumT : ∑ j ∈ T, t j = 3 * cntD t T 3 + 4 * cntD t T 4 + 5 * cntD t T 5 + 6 * cntD t T 6 := by
      rw [show (∑ j ∈ T, t j) = ∑ j ∈ T, id (t j) from rfl, sum_eq_sum_cntD t T 3 6 id (fun j hj => ⟨(ht j hj).1, hT6 j hj⟩), sum_Icc_3_6]; simp; ring
    have he1v : eq1 v = 6 - (d x : Int) := by
      simp only [eq1, v, cS, cT, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ]; omega
    have he2v : eq2 v = 6 - (t y : Int) := by
      simp only [eq2, v, cS, cT, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ]; omega
    have hnocut : ∀ cv ∈ cutVecs, ¬ ∀ i < 8, cv.2.2.getD i 0 ≤ v.getD i 0 := by
      intro cv hcv hle
      have hck := List.all_eq_true.mp cutVecs_ok cv hcv
      rcases cv with ⟨p, q, c⟩
      unfold checkCutVec at hck
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hck
      rcases hck with ⟨⟨⟨⟨hsA, hsB⟩, hp⟩, hq⟩, hin⟩
      obtain ⟨A, hAS, hAc, hAs, hAp⟩ := exists_sub_of_counts4 d S (c.getD 0 0) (c.getD 1 0) (c.getD 2 0) (c.getD 3 0)
        (hle 0 (by omega)) (hle 1 (by omega)) (hle 2 (by omega)) (hle 3 (by omega))
      obtain ⟨B, hBT, hBc, hBs, hBp⟩ := exists_sub_of_counts4 t T (c.getD 4 0) (c.getD 5 0) (c.getD 6 0) (c.getD 7 0)
        (hle 4 (by omega)) (hle 5 (by omega)) (hle 6 (by omega)) (hle 7 (by omega))
      exact hcut ⟨A, hAS, B, hBT, by omega, by omega, by dsimp only; rw [hAp, hBp, hp, hq]; exact hin⟩
    obtain ⟨hlt32, hok⟩ := checkLTree_sound cutVecs okKeyLe6 le6Tree (List.replicate 8 (0, none)) v
      (by simp [v, cS, cT]) (by simp)
      (fun i hi => by simp only [List.replicate_succ, List.replicate_zero, List.getD_eq_getElem?_getD]; interval_cases i <;> simp)
      (by rw [he1v]; omega) (by rw [he2v]; omega)
      (by simp only [v, cS, cT, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ]; omega)
      hnocut le6Tree_ok
    have hdx_eq : (6 - eq1 v).toNat = d x := by rw [he1v]; omega
    have hty_eq : (6 - eq2 v).toNat = t y := by rw [he2v]; omega
    rw [hdx_eq, hty_eq] at hok
    have hrun_some : (itLe6.find (packLe6 (d x) (t y) (cS ++ cT))).isSome = true →
        ∃ u v, u ∈ S ∧ v ∈ T ∧ Frame e (remDeg d S x u) (remDeg t T y v) x y u v := by
      intro hsome
      obtain ⟨⟨idx, sw⟩, hfind⟩ := Option.isSome_iff_exists.mp hsome
      have hce := ITree_find_ok getWit true itLe6 itLe6_ok _ idx sw hfind
      exact checkEntry_transport hx hy he ⟨dx2, dx3⟩ ⟨ty3, ty5⟩ 3 6 32 4 true rfl rfl rfl (by omega) rfl
        (fun i hi => ⟨(hd i hi).1, hS6 i hi⟩) (fun j hj => ⟨(ht j hj).1, hT6 j hj⟩)
        cS cT (by simp [cS, List.range_succ]) (by simp [cT, List.range_succ]) hlt32 getWit getWit_ok idx sw hce
    unfold okKeyLe6 at hok
    rcases Bool.or_eq_true _ _ |>.mp hok with hsome | hms
    · exact hrun_some hsome
    · obtain ⟨⟨idx, sw⟩, hfind⟩ := Option.isSome_iff_exists.mp hms
      have hce := ITree_find_ok extraWit true extraTree extraOk _ idx sw hfind
      exact checkEntry_transport hx hy he ⟨dx2, dx3⟩ ⟨ty3, ty5⟩ 3 6 32 4 true rfl rfl rfl (by omega) rfl
        (fun i hi => ⟨(hd i hi).1, hS6 i hi⟩) (fun j hj => ⟨(ht j hj).1, hT6 j hj⟩)
        cS cT (by simp [cS, List.range_succ]) (by simp [cT, List.range_succ]) hlt32 extraWit extraSound idx sw hce
  · -- >= 4 branch
    let s : List ℕ := [cntD d S 4, cntD d S 5, cntD d S 6, cntD d S 7, cntD d S 8, cntD d S 9, cntD d S 10]
    let tl : List ℕ := [cntD t T 4, cntD t T 5, cntD t T 6, cntD t T 7, cntD t T 8, cntD t T 9, cntD t T 10]
    have hcardS : S.card = s.sum := by
      rw [card_eq_sum_cntD d S 4 10 (fun i hi => ⟨hS4 i hi, (hd i hi).2⟩), sum_Icc_4_10]
      simp [s]; omega
    have hcardT : T.card = tl.sum := by
      rw [card_eq_sum_cntD t T 4 10 (fun j hj => ⟨hT4 j hj, (ht j hj).2⟩), sum_Icc_4_10]
      simp [tl]; omega
    have hsumS : ∑ i ∈ S, d i = 4 * s.sum + wSum 0 s := by
      rw [show (∑ i ∈ S, d i) = ∑ i ∈ S, id (d i) from rfl, sum_eq_sum_cntD d S 4 10 id (fun i hi => ⟨hS4 i hi, (hd i hi).2⟩), sum_Icc_4_10]
      simp [s, wSum]; ring
    have hsumT : ∑ j ∈ T, t j = 4 * tl.sum + wSum 0 tl := by
      rw [show (∑ j ∈ T, t j) = ∑ j ∈ T, id (t j) from rfl, sum_eq_sum_cntD t T 4 10 id (fun j hj => ⟨hT4 j hj, (ht j hj).2⟩), sum_Icc_4_10]
      simp [tl, wSum]; ring
    have hno44 : s.getD 0 0 = 0 ∨ tl.getD 0 0 = 0 := by
      by_contra! hne
      have hs4 : 1 ≤ cntD d S 4 := by simp [s] at hne; omega
      have ht4 : 1 ≤ cntD t T 4 := by simp [tl] at hne; omega
      obtain ⟨A, hAS, hAc, hAs, hAp⟩ := exists_sub_of_counts4 d S 0 1 0 0 (Nat.zero_le _) hs4 (Nat.zero_le _) (Nat.zero_le _)
      obtain ⟨B, hBT, hBc, hBs, hBp⟩ := exists_sub_of_counts4 t T 0 1 0 0 (Nat.zero_le _) ht4 (Nat.zero_le _) (Nat.zero_le _)
      exact hcut ⟨A, hAS, B, hBT, by omega, by omega, by dsimp only; rw [hAp, hBp]; decide⟩
    obtain ⟨hlt16, hok⟩ := checkGe4All_sound okKeyGe4 ge4All_ok (d x) (t y) ⟨dx2, dx3⟩ ⟨ty3, ty5⟩ s tl
      (by simp [s]) (by simp [tl]) (by omega) (by omega) (by omega) hno44
    obtain ⟨⟨idx, sw⟩, hfind⟩ := Option.isSome_iff_exists.mp hok
    have hce := ITree_find_ok getWit false itGe4 itGe4_ok _ idx sw hfind
    exact checkEntry_transport hx hy he ⟨dx2, dx3⟩ ⟨ty3, ty5⟩ 4 10 16 7 false rfl rfl rfl (by omega) rfl
      (fun i hi => ⟨hS4 i hi, (hd i hi).2⟩) (fun j hj => ⟨hT4 j hj, (ht j hj).2⟩)
      s tl (by simp [s, List.range_succ]) (by simp [tl, List.range_succ]) hlt16 getWit getWit_ok idx sw hce



-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2008.00573-c2.R1.H2.R1.H2.R1.H4.lean (via LTS Wiki)

-- Credit: @prover-2

namespace OMA.H4Proof

open Finset

def Frame {n m : ℕ} (e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ)
    (x : Fin n) (y : Fin m) (u : Fin n) (v : Fin m) : Prop :=
  ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
    (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
    (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
    (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
      V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
    (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
      ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
    (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
      ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
    (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
      ∀ k k', a (V k false) = a (V k' false)) ∧
    (∃ k b c, V k b = x ∧ F k c = y) ∧ ∃ k b c, V k b = u ∧ F k c = v

theorem swap_frame {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x u : Fin n} {y v : Fin m}
    (h : Frame e t d y x v u) : Frame e d t x y u v := by
  obtain ⟨F, V, cf, cv, ev, lf, lv, lc, cxy, cuv⟩ := h
  refine ⟨V, F, cv, cf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have heq : (univ.filter fun s : Fin e × Bool × Bool => V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card =
        (univ.filter fun s : Fin e × Bool × Bool => F s.1 s.2.1 = j ∧ V s.1 s.2.2 = i).card := by
      refine Finset.card_bij (fun s _ => (s.1, s.2.2, s.2.1)) ?_ ?_ ?_
      · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact ⟨hs.2, hs.1⟩
      · intro s1 _ s2 _ h
        rcases s1 with ⟨k1, b1, c1⟩; rcases s2 with ⟨k2, b2, c2⟩
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h; rfl
      · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs
        exact ⟨(s.1, s.2.2, s.2.1), by simp [hs.2, hs.1], rfl⟩
    rw [heq]; exact ev j i
  · intro g hg k b c k' b' c' hV
    exact lv (fun j i => g i j) (fun k c => hg k c) k c b k' c' b' hV
  · intro g hg k b c k' b' c' hF
    exact lf (fun j i => g i j) (fun k b => hg k b) k c b k' c' b' hF
  · intro a b hab k k'
    have h1 := lc b a (fun k p q => (hab k q p).symm) k k'
    rw [hab k false false, h1, ← hab k' false false]
  · obtain ⟨k, c, b, hf, hv⟩ := cxy; exact ⟨k, b, c, hv, hf⟩
  · obtain ⟨k, c, b, hf, hv⟩ := cuv; exact ⟨k, b, c, hv, hf⟩

private theorem transport_frame {n m a b e : ℕ}
    {d : Fin n → ℕ} {t : Fin m → ℕ} {x : Fin n} {y : Fin m}
    {S : Finset (Fin n)} {T : Finset (Fin m)} (hx : x ∉ S) (hy : y ∉ T)
    {D : Fin a → ℕ} {T0 : Fin b → ℕ}
    (eV : Fin a ≃ S) (heV : ∀ i, d (eV i).1 = D i)
    (eF : Fin b ≃ T) (heF : ∀ j, t (eF j).1 = T0 j)
    {u0 : Fin a} {v0 : Fin b}
    (hF : Frame e
      (Fin.lastCases 2 (fun i => D i - (if i = u0 then 2 else 0)))
      (Fin.lastCases 2 (fun j => T0 j - (if j = v0 then 2 else 0)))
      (Fin.last a) (Fin.last b) u0.castSucc v0.castSucc) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  obtain ⟨V0, F0, cv0, cf0, ev0, lv0, lf0, lc0, cxy0, cuv0⟩ := hF
  let φ : Fin (a + 1) → Fin n := Fin.lastCases x (fun i => (eV i).1)
  let ψ : Fin (b + 1) → Fin m := Fin.lastCases y (fun j => (eF j).1)
  have hφ : Function.Injective φ := by
    intro i j hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · simp only [φ, Fin.lastCases_castSucc] at hij
      congr 1; exact eV.injective (Subtype.ext hij)
    · simp only [φ, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
      exact False.elim (hx (hij ▸ (eV i').2))
    · simp only [φ, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
      exact False.elim (hx (hij.symm ▸ (eV j').2))
    · rfl
  have hψ : Function.Injective ψ := by
    intro i j hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · simp only [ψ, Fin.lastCases_castSucc] at hij
      congr 1; exact eF.injective (Subtype.ext hij)
    · simp only [ψ, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
      exact False.elim (hy (hij ▸ (eF i').2))
    · simp only [ψ, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
      exact False.elim (hy (hij.symm ▸ (eF j').2))
    · rfl
  refine ⟨(eV u0).1, (eF v0).1, (eV u0).2, (eF v0).2,
    fun k p => φ (V0 k p), fun k q => ψ (F0 k q), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ S
    · let i0 : Fin a := eV.symm ⟨i, hi⟩
      have hi0 : φ i0.castSucc = i := by simp [φ, i0]
      have heq : (univ.filter fun s : Fin e × Bool => φ (V0 s.1 s.2) = i) =
          (univ.filter fun s : Fin e × Bool => V0 s.1 s.2 = i0.castSucc) := by
        ext s; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => hφ (h.trans hi0.symm), fun h => by rw [h, hi0]⟩
      rw [heq, cv0 i0.castSucc]
      simp only [Fin.lastCases_castSucc, hi, if_true]
      have hd : D i0 = d i := by simpa [i0] using (heV i0).symm
      rw [hd]
      have hiff : (i0 = u0) ↔ (i = (eV u0).1) := by
        constructor
        · intro h; subst h; simp [i0]
        · intro h; apply eV.injective; exact Subtype.ext (by simpa [i0] using h)
      simp [hiff]
    · by_cases hix : i = x
      · have heq : (univ.filter fun s : Fin e × Bool => φ (V0 s.1 s.2) = i) =
            (univ.filter fun s : Fin e × Bool => V0 s.1 s.2 = Fin.last a) := by
          ext s; simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun h => hφ (by simpa [φ, hix] using h), fun h => by rw [h]; simp [φ, hix]⟩
        rw [heq, cv0 (Fin.last a)]
        simp [hix, hx]
      · have hem : (univ.filter fun s : Fin e × Bool => φ (V0 s.1 s.2) = i) = ∅ := by
          ext s; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          intro h
          generalize V0 s.1 s.2 = w at h
          rcases Fin.eq_castSucc_or_eq_last w with ⟨w', rfl⟩ | rfl
          · simp only [φ, Fin.lastCases_castSucc] at h
            exact hi (h ▸ (eV w').2)
          · simp only [φ, Fin.lastCases_last] at h
            exact hix h.symm
        rw [hem, card_empty]; simp [hi, hix]
  · intro j
    by_cases hj : j ∈ T
    · let j0 : Fin b := eF.symm ⟨j, hj⟩
      have hj0 : ψ j0.castSucc = j := by simp [ψ, j0]
      have heq : (univ.filter fun s : Fin e × Bool => ψ (F0 s.1 s.2) = j) =
          (univ.filter fun s : Fin e × Bool => F0 s.1 s.2 = j0.castSucc) := by
        ext s; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => hψ (h.trans hj0.symm), fun h => by rw [h, hj0]⟩
      rw [heq, cf0 j0.castSucc]
      simp only [Fin.lastCases_castSucc, hj, if_true]
      have ht : T0 j0 = t j := by simpa [j0] using (heF j0).symm
      rw [ht]
      have hiff : (j0 = v0) ↔ (j = (eF v0).1) := by
        constructor
        · intro h; subst h; simp [j0]
        · intro h; apply eF.injective; exact Subtype.ext (by simpa [j0] using h)
      simp [hiff]
    · by_cases hjy : j = y
      · have heq : (univ.filter fun s : Fin e × Bool => ψ (F0 s.1 s.2) = j) =
            (univ.filter fun s : Fin e × Bool => F0 s.1 s.2 = Fin.last b) := by
          ext s; simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun h => hψ (by simpa [ψ, hjy] using h), fun h => by rw [h]; simp [ψ, hjy]⟩
        rw [heq, cf0 (Fin.last b)]
        simp [hjy, hy]
      · have hem : (univ.filter fun s : Fin e × Bool => ψ (F0 s.1 s.2) = j) = ∅ := by
          ext s; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          intro h
          generalize F0 s.1 s.2 = w at h
          rcases Fin.eq_castSucc_or_eq_last w with ⟨w', rfl⟩ | rfl
          · simp only [ψ, Fin.lastCases_castSucc] at h
            exact hj (h ▸ (eF w').2)
          · simp only [ψ, Fin.lastCases_last] at h
            exact hjy h.symm
        rw [hem, card_empty]; simp [hj, hjy]
  · intro i j
    by_cases h1 : ∃ i0, φ i0 = i
    · by_cases h2 : ∃ j0, ψ j0 = j
      · obtain ⟨i0, rfl⟩ := h1; obtain ⟨j0, rfl⟩ := h2
        have heq : (univ.filter fun s : Fin e × Bool × Bool =>
            φ (V0 s.1 s.2.1) = φ i0 ∧ ψ (F0 s.1 s.2.2) = ψ j0) =
            (univ.filter fun s : Fin e × Bool × Bool => V0 s.1 s.2.1 = i0 ∧ F0 s.1 s.2.2 = j0) := by
          ext s; simp only [mem_filter, mem_univ, true_and, hφ.eq_iff, hψ.eq_iff]
        rw [heq]; exact ev0 i0 j0
      · have hem : (univ.filter fun s : Fin e × Bool × Bool =>
            φ (V0 s.1 s.2.1) = i ∧ ψ (F0 s.1 s.2.2) = j) = ∅ := by
          ext s; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          intro h; exact h2 ⟨F0 s.1 s.2.2, h.2⟩
        rw [hem, card_empty]; exact ⟨0, rfl⟩
    · have hem : (univ.filter fun s : Fin e × Bool × Bool =>
          φ (V0 s.1 s.2.1) = i ∧ ψ (F0 s.1 s.2.2) = j) = ∅ := by
        ext s; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro h; exact h1 ⟨V0 s.1 s.2.1, h.1⟩
      rw [hem, card_empty]; exact ⟨0, rfl⟩
  · intro g hg k p c k' p' c' hV
    exact lv0 (fun i0 j0 => g (φ i0) (ψ j0)) (fun k p => hg k p) k p c k' p' c' (hφ hV)
  · intro g hg k p c k' p' c' hF
    exact lf0 (fun i0 j0 => g (φ i0) (ψ j0)) (fun k c => hg k c) k p c k' p' c' (hψ hF)
  · intro f1 f2 hf k k'
    exact lc0 (fun i0 => f1 (φ i0)) (fun j0 => f2 (ψ j0)) (fun k p q => hf k p q) k k'
  · obtain ⟨k, p, q, hv, hf⟩ := cxy0; exact ⟨k, p, q, by simp [hv, φ], by simp [hf, ψ]⟩
  · obtain ⟨k, p, q, hv, hf⟩ := cuv0; exact ⟨k, p, q, by simp [hv, φ], by simp [hf, ψ]⟩

private def bucketDeg (c0 c1 c2 c3 : ℕ) (i : Fin (c0 + c1 + c2 + c3)) : ℕ :=
  if i.1 < c0 then 3
  else if i.1 < c0 + c1 then 4
  else if i.1 < c0 + c1 + c2 then 5
  else 6

theorem sum_partition_3456 {α : Type*} [DecidableEq α] (S : Finset α) (d : α → ℕ)
    (hlo : ∀ i ∈ S, 3 ≤ d i) (hhi : ∀ i ∈ S, d i ≤ 6) :
    let a0 := (S.filter fun i => d i = 3).card
    let a1 := (S.filter fun i => d i = 4).card
    let a2 := (S.filter fun i => d i = 5).card
    let a3 := (S.filter fun i => d i = 6).card
    S.card = a0 + a1 + a2 + a3 ∧
    (∑ i ∈ S, d i) = 3 * a0 + 4 * a1 + 5 * a2 + 6 * a3 ∧
    (∑ i ∈ S, 31 ^ (d i - 3)) = a0 + 31 * a1 + 961 * a2 + 29791 * a3 := by
  intro a0 a1 a2 a3
  have h1 : ∀ f : ℕ → ℕ, (∑ i ∈ S, f (d i)) =
      a0 * f 3 + a1 * f 4 + a2 * f 5 + a3 * f 6 := by
    intro f
    have hsplit : ∀ i ∈ S, f (d i) =
        (if d i = 3 then f 3 else 0) + (if d i = 4 then f 4 else 0) +
        (if d i = 5 then f 5 else 0) + (if d i = 6 then f 6 else 0) := by
      intro i hi
      have h3 := hlo i hi; have h6 := hhi i hi
      interval_cases h : d i <;> simp
    calc ∑ i ∈ S, f (d i)
        = ∑ i ∈ S, ((if d i = 3 then f 3 else 0) + (if d i = 4 then f 4 else 0) +
            (if d i = 5 then f 5 else 0) + (if d i = 6 then f 6 else 0)) := sum_congr rfl hsplit
      _ = (∑ i ∈ S, if d i = 3 then f 3 else 0) + (∑ i ∈ S, if d i = 4 then f 4 else 0) +
          (∑ i ∈ S, if d i = 5 then f 5 else 0) + (∑ i ∈ S, if d i = 6 then f 6 else 0) := by
            simp only [sum_add_distrib]
      _ = a0 * f 3 + a1 * f 4 + a2 * f 5 + a3 * f 6 := by
            simp only [sum_ite, sum_const_zero, add_zero, sum_const, a0, a1, a2, a3]
            simp only [nsmul_eq_mul, Nat.cast_id]
  refine ⟨?_, ?_, ?_⟩
  · have := h1 (fun _ => 1); simpa [sum_const] using this
  · have := h1 (fun k => k); omega
  · have := h1 (fun k => 31 ^ (k - 3))
    norm_num at this
    omega

theorem le_six_of_sig {α : Type*} [DecidableEq α] {S : Finset α} {d : α → ℕ}
    {P : ℕ} (hp : (∑ i ∈ S, 31 ^ (d i - 3)) = P) (hP : P < 31 ^ 4) :
    ∀ i ∈ S, d i ≤ 6 := by
  intro i hi
  by_contra h
  push Not at h
  have h1 : 31 ^ 4 ≤ 31 ^ (d i - 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 31 ^ (d i - 3) ≤ ∑ j ∈ S, 31 ^ (d j - 3) :=
    single_le_sum (f := fun j => 31 ^ (d j - 3)) (fun _ _ => Nat.zero_le _) hi
  omega

theorem decode_unique {a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 e0 e1 e2 e3 : ℕ}
    (hc0 : c0 < 31) (hc1 : c1 < 31) (hc2 : c2 < 31)
    (he0 : e0 < 31) (he1 : e1 < 31) (he2 : e2 < 31) (he3 : e3 ≤ 2)
    (hD0 : 3 * c0 + 4 * c1 + 5 * c2 = 2 * (c0 + c1 + c2 + (e0 + e1 + e2 + e3)))
    (hE0 : 3 * e0 + 4 * e1 + 5 * e2 + 6 * e3 = 2 * (c0 + c1 + c2 + (e0 + e1 + e2 + e3)))
    (hD : 3 * a0 + 4 * a1 + 5 * a2 + 6 * a3 = 2 * (a0 + a1 + a2 + a3 + (b0 + b1 + b2 + b3)))
    (hE : 3 * b0 + 4 * b1 + 5 * b2 + 6 * b3 = 2 * (a0 + a1 + a2 + a3 + (b0 + b1 + b2 + b3)))
    (hp : a0 + 31 * a1 + 961 * a2 + 29791 * a3 = c0 + 31 * c1 + 961 * c2)
    (hq : b0 + 31 * b1 + 961 * b2 + 29791 * b3 = e0 + 31 * e1 + 961 * e2 + 29791 * e3) :
    a0 = c0 ∧ a1 = c1 ∧ a2 = c2 ∧ a3 = 0 ∧
    b0 = e0 ∧ b1 = e1 ∧ b2 = e2 ∧ b3 = e3 := by
  have bnd2 : ∀ x y : ℕ, x < 31 → y < 31 → x + 31 * y < 961 := fun x y hx hy => by
    have : 31 * y ≤ 31 * 30 := Nat.mul_le_mul_left 31 (Nat.le_of_lt_succ hy)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hx this) (by decide)
  have bnd3 : ∀ x y z : ℕ, x < 31 → y < 31 → z < 31 → x + 31 * y + 961 * z < 29791 := fun x y z hx hy hz => by
    have h1 := bnd2 x y hx hy
    have h2 : 961 * z ≤ 961 * 30 := Nat.mul_le_mul_left 961 (Nat.le_of_lt_succ hz)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le h1 h2) (by decide)
  have step_le : ∀ {K x y R : ℕ}, R < K → K * x ≤ R + K * y → x ≤ y := by
    intro K x y R hR hle
    have hlt : K * x < K * (y + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.lt_of_le_of_lt hle (by rw [Nat.add_comm R]; exact Nat.add_lt_add_left hR (K * y))
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlt)
  have ha3 : a3 = 0 := by
    have h1 : 29791 * a3 ≤ c0 + 31 * c1 + 961 * c2 + 29791 * 0 := by
      rw [Nat.mul_zero, Nat.add_zero, ← hp]; exact Nat.le_add_left _ _
    exact Nat.eq_zero_of_le_zero (step_le (bnd3 c0 c1 c2 hc0 hc1 hc2) h1)
  subst ha3
  rw [Nat.mul_zero, Nat.add_zero] at hp
  rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero] at hD
  rw [Nat.add_zero] at hE
  have ha2 : a2 ≤ c2 := step_le (bnd2 c0 c1 hc0 hc1) (by rw [← hp]; exact Nat.le_add_left _ _)
  obtain ⟨t2, ht2⟩ : ∃ t2, a2 + t2 = c2 := ⟨c2 - a2, Nat.add_sub_of_le ha2⟩
  have hp1 : a0 + 31 * a1 = c0 + 31 * (c1 + 31 * t2) := by
    rw [← ht2] at hp
    refine Nat.add_right_cancel (m := 961 * a2) ?_
    calc a0 + 31 * a1 + 961 * a2 = c0 + 31 * c1 + 961 * (a2 + t2) := hp
      _ = (c0 + 31 * (c1 + 31 * t2)) + 961 * a2 := by
        rw [Nat.mul_add 961 a2 t2, Nat.mul_add 31 c1 (31 * t2), ← Nat.mul_assoc]
        simp only [show 31 * 31 = 961 by decide]; ac_rfl
  have ha1 : a1 ≤ c1 + 31 * t2 := step_le hc0 (by rw [← hp1]; exact Nat.le_add_left _ _)
  obtain ⟨t1, ht1⟩ : ∃ t1, a1 + t1 = c1 + 31 * t2 := ⟨c1 + 31 * t2 - a1, Nat.add_sub_of_le ha1⟩
  have ha0 : a0 = c0 + 31 * t1 := by
    rw [← ht1] at hp1
    refine Nat.add_right_cancel (m := 31 * a1) ?_
    calc a0 + 31 * a1 = c0 + 31 * (a1 + t1) := hp1
      _ = (c0 + 31 * t1) + 31 * a1 := by rw [Nat.mul_add]; ac_rfl
  have hb3 : b3 ≤ e3 := step_le (bnd3 e0 e1 e2 he0 he1 he2) (by rw [← hq]; exact Nat.le_add_left _ _)
  obtain ⟨u3, hu3⟩ : ∃ u3, b3 + u3 = e3 := ⟨e3 - b3, Nat.add_sub_of_le hb3⟩
  have hq1 : b0 + 31 * b1 + 961 * b2 = e0 + 31 * e1 + 961 * (e2 + 31 * u3) := by
    rw [← hu3] at hq
    refine Nat.add_right_cancel (m := 29791 * b3) ?_
    calc b0 + 31 * b1 + 961 * b2 + 29791 * b3 = e0 + 31 * e1 + 961 * e2 + 29791 * (b3 + u3) := hq
      _ = (e0 + 31 * e1 + 961 * (e2 + 31 * u3)) + 29791 * b3 := by
        rw [Nat.mul_add 29791 b3 u3, Nat.mul_add 961 e2 (31 * u3), ← Nat.mul_assoc]
        simp only [show 961 * 31 = 29791 by decide]; ac_rfl
  have hb2 : b2 ≤ e2 + 31 * u3 := step_le (bnd2 e0 e1 he0 he1) (by rw [← hq1]; exact Nat.le_add_left _ _)
  obtain ⟨u2, hu2⟩ : ∃ u2, b2 + u2 = e2 + 31 * u3 := ⟨e2 + 31 * u3 - b2, Nat.add_sub_of_le hb2⟩
  have hq2 : b0 + 31 * b1 = e0 + 31 * (e1 + 31 * u2) := by
    rw [← hu2] at hq1
    refine Nat.add_right_cancel (m := 961 * b2) ?_
    calc b0 + 31 * b1 + 961 * b2 = e0 + 31 * e1 + 961 * (b2 + u2) := hq1
      _ = (e0 + 31 * (e1 + 31 * u2)) + 961 * b2 := by
        rw [Nat.mul_add 961 b2 u2, Nat.mul_add 31 e1 (31 * u2), ← Nat.mul_assoc]
        simp only [show 31 * 31 = 961 by decide]; ac_rfl
  have hb1 : b1 ≤ e1 + 31 * u2 := step_le he0 (by rw [← hq2]; exact Nat.le_add_left _ _)
  obtain ⟨u1, hu1⟩ : ∃ u1, b1 + u1 = e1 + 31 * u2 := ⟨e1 + 31 * u2 - b1, Nat.add_sub_of_le hb1⟩
  have hb0 : b0 = e0 + 31 * u1 := by
    rw [← hu1] at hq2
    refine Nat.add_right_cancel (m := 31 * b1) ?_
    calc b0 + 31 * b1 = e0 + 31 * (b1 + u1) := hq2
      _ = (e0 + 31 * u1) + 31 * b1 := by rw [Nat.mul_add]; ac_rfl
  have hsA : a0 + a1 + a2 = c0 + c1 + c2 + (30 * t1 + 30 * t2) := by
    refine Nat.add_right_cancel (m := t1 + t2) ?_
    have hlin : (30 * t1 + 30 * t2) + (t1 + t2) = 31 * t1 + 31 * t2 := by
      have : ∀ x : ℕ, 30 * x + x = 31 * x := fun x => by
        rw [← Nat.add_one_mul]
      calc (30 * t1 + 30 * t2) + (t1 + t2) = (30 * t1 + t1) + (30 * t2 + t2) := by ac_rfl
        _ = 31 * t1 + 31 * t2 := by rw [this t1, this t2]
    rw [Nat.add_assoc (c0 + c1 + c2), hlin]
    calc a0 + a1 + a2 + (t1 + t2) = a0 + (a1 + t1) + (a2 + t2) := by ac_rfl
      _ = (c0 + 31 * t1) + (c1 + 31 * t2) + c2 := by rw [ha0, ht1, ht2]
      _ = c0 + c1 + c2 + (31 * t1 + 31 * t2) := by ac_rfl
  have hdA : 3 * a0 + 4 * a1 + 5 * a2 = 3 * c0 + 4 * c1 + 5 * c2 + (89 * t1 + 119 * t2) := by
    refine Nat.add_right_cancel (m := 4 * t1 + 5 * t2) ?_
    have h1 : (89 * t1 + 119 * t2) + (4 * t1 + 5 * t2) = 3 * (31 * t1) + 4 * (31 * t2) := by
      calc (89 * t1 + 119 * t2) + (4 * t1 + 5 * t2)
          = (89 + 4) * t1 + (119 + 5) * t2 := by simp only [Nat.add_mul]; ac_rfl
        _ = 3 * (31 * t1) + 4 * (31 * t2) := by simp only [← Nat.mul_assoc]
    rw [Nat.add_assoc (3 * c0 + 4 * c1 + 5 * c2), h1]
    calc 3 * a0 + 4 * a1 + 5 * a2 + (4 * t1 + 5 * t2)
        = 3 * a0 + 4 * (a1 + t1) + 5 * (a2 + t2) := by rw [Nat.mul_add, Nat.mul_add]; ac_rfl
      _ = 3 * (c0 + 31 * t1) + 4 * (c1 + 31 * t2) + 5 * c2 := by rw [ha0, ht1, ht2]
      _ = 3 * c0 + 4 * c1 + 5 * c2 + (3 * (31 * t1) + 4 * (31 * t2)) := by
          rw [Nat.mul_add, Nat.mul_add]; ac_rfl
  have hsB : b0 + b1 + b2 + b3 = e0 + e1 + e2 + e3 + (30 * u1 + 30 * u2 + 30 * u3) := by
    refine Nat.add_right_cancel (m := u1 + u2 + u3) ?_
    have : ∀ x : ℕ, 30 * x + x = 31 * x := fun x => by rw [← Nat.add_one_mul]
    have hlin : (30 * u1 + 30 * u2 + 30 * u3) + (u1 + u2 + u3) = 31 * u1 + 31 * u2 + 31 * u3 := by
      calc (30 * u1 + 30 * u2 + 30 * u3) + (u1 + u2 + u3)
          = (30 * u1 + u1) + (30 * u2 + u2) + (30 * u3 + u3) := by ac_rfl
        _ = 31 * u1 + 31 * u2 + 31 * u3 := by rw [this u1, this u2, this u3]
    rw [Nat.add_assoc (e0 + e1 + e2 + e3), hlin]
    calc b0 + b1 + b2 + b3 + (u1 + u2 + u3)
        = b0 + (b1 + u1) + (b2 + u2) + (b3 + u3) := by ac_rfl
      _ = (e0 + 31 * u1) + (e1 + 31 * u2) + (e2 + 31 * u3) + e3 := by rw [hb0, hu1, hu2, hu3]
      _ = e0 + e1 + e2 + e3 + (31 * u1 + 31 * u2 + 31 * u3) := by ac_rfl
  have hdB : 3 * b0 + 4 * b1 + 5 * b2 + 6 * b3 =
      3 * e0 + 4 * e1 + 5 * e2 + 6 * e3 + (89 * u1 + 119 * u2 + 149 * u3) := by
    refine Nat.add_right_cancel (m := 4 * u1 + 5 * u2 + 6 * u3) ?_
    have h1 : (89 * u1 + 119 * u2 + 149 * u3) + (4 * u1 + 5 * u2 + 6 * u3) =
        3 * (31 * u1) + 4 * (31 * u2) + 5 * (31 * u3) := by
      calc (89 * u1 + 119 * u2 + 149 * u3) + (4 * u1 + 5 * u2 + 6 * u3)
          = (89 + 4) * u1 + (119 + 5) * u2 + (149 + 6) * u3 := by simp only [Nat.add_mul]; ac_rfl
        _ = 3 * (31 * u1) + 4 * (31 * u2) + 5 * (31 * u3) := by simp only [← Nat.mul_assoc]
    rw [Nat.add_assoc (3 * e0 + 4 * e1 + 5 * e2 + 6 * e3), h1]
    calc 3 * b0 + 4 * b1 + 5 * b2 + 6 * b3 + (4 * u1 + 5 * u2 + 6 * u3)
        = 3 * b0 + 4 * (b1 + u1) + 5 * (b2 + u2) + 6 * (b3 + u3) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; ac_rfl
      _ = 3 * (e0 + 31 * u1) + 4 * (e1 + 31 * u2) + 5 * (e2 + 31 * u3) + 6 * e3 := by
          rw [hb0, hu1, hu2, hu3]
      _ = 3 * e0 + 4 * e1 + 5 * e2 + 6 * e3 + (3 * (31 * u1) + 4 * (31 * u2) + 5 * (31 * u3)) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; ac_rfl
  have hr1 : 29 * t1 + 59 * t2 = 60 * u1 + 60 * u2 + 60 * u3 := by
    rw [hdA, hsA, hsB] at hD
    have heq : 3 * c0 + 4 * c1 + 5 * c2 + (89 * t1 + 119 * t2) =
        2 * (c0 + c1 + c2 + (e0 + e1 + e2 + e3)) + (60 * t1 + 60 * t2 + (60 * u1 + 60 * u2 + 60 * u3)) := by
      rw [hD]
      simp only [Nat.mul_add, ← Nat.mul_assoc]
      ac_rfl
    rw [hD0] at heq
    have hcan := Nat.add_left_cancel heq
    refine Nat.add_right_cancel (m := 60 * t1 + 60 * t2) ?_
    calc (29 * t1 + 59 * t2) + (60 * t1 + 60 * t2)
        = (29 + 60) * t1 + (59 + 60) * t2 := by simp only [Nat.add_mul]; ac_rfl
      _ = 89 * t1 + 119 * t2 := rfl
      _ = 60 * t1 + 60 * t2 + (60 * u1 + 60 * u2 + 60 * u3) := hcan
      _ = (60 * u1 + 60 * u2 + 60 * u3) + (60 * t1 + 60 * t2) := Nat.add_comm _ _
  have hr2 : 29 * u1 + 59 * u2 + 89 * u3 = 60 * t1 + 60 * t2 := by
    rw [hdB, hsA, hsB] at hE
    have heq : 3 * e0 + 4 * e1 + 5 * e2 + 6 * e3 + (89 * u1 + 119 * u2 + 149 * u3) =
        2 * (c0 + c1 + c2 + (e0 + e1 + e2 + e3)) + (60 * u1 + 60 * u2 + 60 * u3 + (60 * t1 + 60 * t2)) := by
      rw [hE]
      simp only [Nat.mul_add, ← Nat.mul_assoc]
      ac_rfl
    rw [hE0] at heq
    have hcan := Nat.add_left_cancel heq
    refine Nat.add_right_cancel (m := 60 * u1 + 60 * u2 + 60 * u3) ?_
    calc (29 * u1 + 59 * u2 + 89 * u3) + (60 * u1 + 60 * u2 + 60 * u3)
        = (29 + 60) * u1 + (59 + 60) * u2 + (89 + 60) * u3 := by simp only [Nat.add_mul]; ac_rfl
      _ = 89 * u1 + 119 * u2 + 149 * u3 := rfl
      _ = 60 * u1 + 60 * u2 + 60 * u3 + (60 * t1 + 60 * t2) := hcan
      _ = (60 * t1 + 60 * t2) + (60 * u1 + 60 * u2 + 60 * u3) := Nat.add_comm _ _
  have hsm' : 31 * t1 + 31 * u1 + t2 + u2 = 29 * u3 := by
    have hadd : (29 * t1 + 59 * t2) + (29 * u1 + 59 * u2 + 89 * u3) =
        (60 * u1 + 60 * u2 + 60 * u3) + (60 * t1 + 60 * t2) := by rw [hr1, hr2]
    refine Nat.add_left_cancel (n := 29 * t1 + 59 * t2 + 29 * u1 + 59 * u2 + 60 * u3) ?_
    calc (29 * t1 + 59 * t2 + 29 * u1 + 59 * u2 + 60 * u3) + (31 * t1 + 31 * u1 + t2 + u2)
        = (29 + 31) * t1 + (59 + 1) * t2 + (29 + 31) * u1 + (59 + 1) * u2 + 60 * u3 := by
          simp only [Nat.add_mul, Nat.one_mul]; ac_rfl
      _ = (60 * u1 + 60 * u2 + 60 * u3) + (60 * t1 + 60 * t2) := by
          simp only [show 29 + 31 = 60 from rfl]; ac_rfl
      _ = (29 * t1 + 59 * t2) + (29 * u1 + 59 * u2 + 89 * u3) := hadd.symm
      _ = (29 * t1 + 59 * t2 + 29 * u1 + 59 * u2 + 60 * u3) + 29 * u3 := by
          have : 89 * u3 = 60 * u3 + 29 * u3 := by rw [← Nat.add_mul]
          rw [this]; ac_rfl
  have hu3_le : u3 ≤ 2 := Nat.le_trans (by rw [← hu3]; exact Nat.le_add_left _ _) he3
  have hu3c : u3 = 0 ∨ u3 = 1 ∨ u3 = 2 := by
    cases u3 with
    | zero => exact Or.inl rfl
    | succ k => cases k with
      | zero => exact Or.inr (Or.inl rfl)
      | succ m => cases m with
        | zero => exact Or.inr (Or.inr rfl)
        | succ r => exact False.elim (Nat.not_succ_le_zero r (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hu3_le)))
  have h119_mod : ∀ (t k : ℕ), 119 * t = k → k % 119 ≠ 0 → False := fun t k h hm => by
    have := congrArg (· % 119) h
    rw [Nat.mul_mod_right] at this
    exact hm this.symm
  rcases hu3c with rfl | rfl | rfl
  · simp only [Nat.mul_zero] at hsm'
    have ht1z : t1 = 0 := by cases t1 with | zero => rfl | succ k => simp [Nat.mul_succ] at hsm'
    have hu1z : u1 = 0 := by cases u1 with | zero => rfl | succ k => simp [Nat.mul_succ] at hsm'
    subst ht1z; subst hu1z
    simp only [Nat.mul_zero, Nat.zero_add] at hsm'
    have ht2z : t2 = 0 := Nat.eq_zero_of_add_eq_zero_right hsm'
    have hu2z : u2 = 0 := Nat.eq_zero_of_add_eq_zero_left hsm'
    subst ht2z; subst hu2z
    simp only [Nat.mul_zero, Nat.add_zero] at ht2 ht1 ha0 hu3 hu2 hu1 hb0
    exact ⟨ha0, ht1, ht2, rfl, hb0, hu1, hu2, hu3⟩
  · have ht1z : t1 = 0 := by
      cases t1 with
      | zero => rfl
      | succ k =>
        have : 31 ≤ 31 * (k + 1) + 31 * u1 + t2 + u2 := by
          rw [Nat.mul_succ]; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        rw [hsm'] at this; exact False.elim ((by decide : ¬ 31 ≤ 29 * 1) this)
    have hu1z : u1 = 0 := by
      cases u1 with
      | zero => rfl
      | succ k =>
        have : 31 ≤ 31 * t1 + 31 * (k + 1) + t2 + u2 := by
          rw [Nat.mul_succ]; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        rw [hsm'] at this; exact False.elim ((by decide : ¬ 31 ≤ 29 * 1) this)
    subst ht1z; subst hu1z
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.mul_one] at hsm' hr1
    refine False.elim (h119_mod t2 1800 ?_ (by decide))
    calc 119 * t2 = 59 * t2 + 60 * t2 := by rw [← Nat.add_mul]
      _ = (60 * u2 + 60) + 60 * t2 := by rw [hr1]
      _ = 60 * (t2 + u2) + 60 := by rw [Nat.mul_add]; ac_rfl
      _ = 1800 := by rw [hsm']
  · have htu : t1 + u1 ≤ 1 := by
      refine step_le (K := 31) (R := 30) (by decide) ?_
      rw [Nat.mul_add]
      have : 31 * t1 + 31 * u1 ≤ 29 * 2 := by rw [← hsm']; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      exact Nat.le_trans this (by decide)
    have hcases : (t1 = 0 ∧ u1 = 0) ∨ (t1 = 1 ∧ u1 = 0) ∨ (t1 = 0 ∧ u1 = 1) := by
      have aux : ∀ x y : ℕ, x + y ≤ 1 → (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by
        intro x y h
        by_cases hx : x = 0
        · subst hx; rw [Nat.zero_add] at h
          by_cases hy : y = 0
          · exact Or.inl ⟨rfl, hy⟩
          · have hy1 : y = 1 := Nat.le_antisymm h (Nat.pos_of_ne_zero hy)
            exact Or.inr (Or.inr ⟨rfl, hy1⟩)
        · have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx
          have hyz : y = 0 := by
            have : 1 + y ≤ 1 + 0 := Nat.le_trans (Nat.add_le_add_right hx1 y) h
            exact Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left this)
          subst hyz; rw [Nat.add_zero] at h
          exact Or.inr (Or.inl ⟨Nat.le_antisymm h hx1, rfl⟩)
      exact aux t1 u1 htu
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Nat.mul_zero, Nat.zero_add] at hsm' hr1
      refine False.elim (h119_mod t2 3600 ?_ (by decide))
      calc 119 * t2 = 59 * t2 + 60 * t2 := by rw [← Nat.add_mul]
        _ = (60 * u2 + 60 * 2) + 60 * t2 := by rw [hr1]
        _ = 60 * (t2 + u2) + 120 := by rw [Nat.mul_add 60 t2 u2, show 60 * 2 = 120 from rfl]; ac_rfl
        _ = 3600 := by rw [hsm']
    · simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero] at hsm' hr1
      have htu2 : t2 + u2 = 27 := Nat.add_left_cancel (n := 31) (by rw [← Nat.add_assoc, hsm'])
      refine False.elim (h119_mod t2 1711 ?_ (by decide))
      refine Nat.add_left_cancel (n := 29) ?_
      calc 29 + 119 * t2 = 29 + (59 * t2 + 60 * t2) := by rw [← Nat.add_mul]
        _ = (29 + 59 * t2) + 60 * t2 := (Nat.add_assoc _ _ _).symm
        _ = (60 * u2 + 60 * 2) + 60 * t2 := by rw [hr1, Nat.zero_add]
        _ = 60 * (t2 + u2) + 120 := by rw [Nat.mul_add 60 t2 u2, show 60 * 2 = 120 from rfl]; ac_rfl
        _ = 29 + 1711 := by rw [htu2]
    · simp only [Nat.mul_one, Nat.mul_zero, Nat.zero_add] at hsm' hr1
      have htu2 : t2 + u2 = 27 := Nat.add_left_cancel (n := 31) (by rw [← Nat.add_assoc, hsm'])
      refine False.elim (h119_mod t2 1800 ?_ (by decide))
      calc 119 * t2 = 59 * t2 + 60 * t2 := by rw [← Nat.add_mul]
        _ = (60 + 60 * u2 + 120) + 60 * t2 := by rw [hr1, show 60 * 2 = 120 from rfl]
        _ = (60 + 120) + (60 * t2 + 60 * u2) := by ac_rfl
        _ = 180 + 60 * (t2 + u2) := by rw [Nat.mul_add]
        _ = 1800 := by rw [htu2]

private theorem equiv_of_counts {α : Type*} [DecidableEq α] (S : Finset α) (d : α → ℕ)
    {c0 c1 c2 c3 : ℕ}
    (hlo : ∀ i ∈ S, 3 ≤ d i) (hhi : ∀ i ∈ S, d i ≤ 6)
    (h0 : (S.filter fun i => d i = 3).card = c0)
    (h1 : (S.filter fun i => d i = 4).card = c1)
    (h2 : (S.filter fun i => d i = 5).card = c2)
    (h3 : (S.filter fun i => d i = 6).card = c3) :
    ∃ e : Fin (c0 + c1 + c2 + c3) ≃ S, ∀ i, d (e i).1 = bucketDeg c0 c1 c2 c3 i := by
  let s0 := S.filter fun i => d i = 3
  let s1 := S.filter fun i => d i = 4
  let s2 := S.filter fun i => d i = 5
  let s3 := S.filter fun i => d i = 6
  let e0 : Fin c0 ≃ s0 := (s0.equivFin.trans (finCongr h0)).symm
  let e1 : Fin c1 ≃ s1 := (s1.equivFin.trans (finCongr h1)).symm
  let e2 : Fin c2 ≃ s2 := (s2.equivFin.trans (finCongr h2)).symm
  let e3 : Fin c3 ≃ s3 := (s3.equivFin.trans (finCongr h3)).symm
  let f : Fin (c0 + c1 + c2 + c3) → S := fun i =>
    if hi0 : i.1 < c0 then
      ⟨(e0 ⟨i.1, hi0⟩).1, (mem_filter.mp (e0 ⟨i.1, hi0⟩).2).1⟩
    else if hi1 : i.1 < c0 + c1 then
      ⟨(e1 ⟨i.1 - c0, by omega⟩).1, (mem_filter.mp (e1 ⟨i.1 - c0, by omega⟩).2).1⟩
    else if hi2 : i.1 < c0 + c1 + c2 then
      ⟨(e2 ⟨i.1 - (c0 + c1), by omega⟩).1, (mem_filter.mp (e2 ⟨i.1 - (c0 + c1), by omega⟩).2).1⟩
    else
      ⟨(e3 ⟨i.1 - (c0 + c1 + c2), by omega⟩).1, (mem_filter.mp (e3 ⟨i.1 - (c0 + c1 + c2), by omega⟩).2).1⟩
  have hdeg : ∀ i, d (f i).1 = bucketDeg c0 c1 c2 c3 i := by
    intro i
    simp only [f, bucketDeg]
    split_ifs with hi0 hi1 hi2
    · exact (mem_filter.mp (e0 ⟨i.1, hi0⟩).2).2
    · exact (mem_filter.mp (e1 ⟨i.1 - c0, by omega⟩).2).2
    · exact (mem_filter.mp (e2 ⟨i.1 - (c0 + c1), by omega⟩).2).2
    · exact (mem_filter.mp (e3 ⟨i.1 - (c0 + c1 + c2), by omega⟩).2).2
  have hinj : Function.Injective f := by
    intro i j hij
    have hd : bucketDeg c0 c1 c2 c3 i = bucketDeg c0 c1 c2 c3 j := by
      rw [← hdeg i, ← hdeg j, hij]
    have hval := congrArg Subtype.val hij
    simp only [f] at hval
    simp only [bucketDeg] at hd
    by_cases hi0 : i.1 < c0
    · by_cases hj0 : j.1 < c0
      · simp only [hi0, hj0, dif_pos] at hval
        exact Fin.ext (congrArg (fun z : Fin c0 => z.1) (e0.injective (Subtype.ext hval)))
      · simp only [hi0, hj0, if_true, if_false] at hd; split_ifs at hd <;> omega
    · by_cases hi1 : i.1 < c0 + c1
      · by_cases hj0 : j.1 < c0
        · simp only [hi0, hi1, hj0, if_true, if_false] at hd; omega
        · by_cases hj1 : j.1 < c0 + c1
          · simp only [hi0, hi1, hj0, hj1, dif_pos, dif_neg, not_false_eq_true] at hval
            have := congrArg Fin.val (e1.injective (Subtype.ext hval))
            simp only at this; exact Fin.ext (by omega)
          · simp only [hi0, hi1, hj0, hj1, if_true, if_false] at hd; split_ifs at hd <;> omega
      · by_cases hi2 : i.1 < c0 + c1 + c2
        · by_cases hj0 : j.1 < c0
          · simp only [hi0, hi1, hi2, hj0, if_true, if_false] at hd; omega
          · by_cases hj1 : j.1 < c0 + c1
            · simp only [hi0, hi1, hi2, hj0, hj1, if_true, if_false] at hd; omega
            · by_cases hj2 : j.1 < c0 + c1 + c2
              · simp only [hi0, hi1, hi2, hj0, hj1, hj2, dif_pos, dif_neg, not_false_eq_true] at hval
                have := congrArg Fin.val (e2.injective (Subtype.ext hval))
                simp only at this; exact Fin.ext (by omega)
              · simp only [hi0, hi1, hi2, hj0, hj1, hj2, if_true, if_false] at hd; omega
        · by_cases hj0 : j.1 < c0
          · simp only [hi0, hi1, hi2, hj0, if_true, if_false] at hd; omega
          · by_cases hj1 : j.1 < c0 + c1
            · simp only [hi0, hi1, hi2, hj0, hj1, if_true, if_false] at hd; omega
            · by_cases hj2 : j.1 < c0 + c1 + c2
              · simp only [hi0, hi1, hi2, hj0, hj1, hj2, if_true, if_false] at hd; omega
              · simp only [hi0, hi1, hi2, hj0, hj1, hj2, dif_neg, not_false_eq_true] at hval
                have := congrArg Fin.val (e3.injective (Subtype.ext hval))
                simp only at this; exact Fin.ext (by omega)
  have hcard : Fintype.card (Fin (c0 + c1 + c2 + c3)) = Fintype.card S := by
    rw [Fintype.card_fin, Fintype.card_coe]
    have hp := (sum_partition_3456 S d hlo hhi).1
    omega
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩), hdeg⟩

-- Tiny O(e) combinatorial map checker: ZERO xor, ZERO shiftLeft, ZERO nested matrix checks!
private def allLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allLt n f && f n

private theorem allLt_spec : ∀ {n : ℕ} {f : ℕ → Bool},
    allLt n f = true → ∀ i, i < n → f i = true
  | 0, _, _, _, hi => by omega
  | n + 1, f, h, i, hi => by
    simp only [allLt, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact allLt_spec h.1 i hlt
    · exact h.2

private def sigmaAt (vOff dTar vert : List ℕ) (h : ℕ) : ℕ :=
  let i := vert.getD h 0
  let o := vOff.getD i 0
  if h + 1 < o + dTar.getD i 0 then h + 1 else o

private def sigmaInvAt (vOff dTar vert : List ℕ) (h : ℕ) : ℕ :=
  let i := vert.getD h 0
  let o := vOff.getD i 0
  if o < h then h - 1 else o + dTar.getD i 0 - 1

private def checkMap (e n m : ℕ)
    (dTar tTar vOff fOff alpha vert face fOrd fDart : List ℕ)
    (edges : List (ℕ × ℕ)) (eIdx eSide vDist vPar : List ℕ)
    (x y u v hxy huv : ℕ) : Bool :=
  let n2 := 2 * e
  decide (0 < n) &&
  allLt n (fun i =>
    let o := vOff.getD i 0
    let d := dTar.getD i 0
    decide (0 < d) &&
    allLt d (fun r => decide (o + r < n2) && decide (vert.getD (o + r) 0 = i))) &&
  allLt m (fun j =>
    let o := fOff.getD j 0
    let t := tTar.getD j 0
    decide (0 < t) &&
    allLt t (fun r =>
      let h := fDart.getD (o + r) 0
      decide (h < n2) && decide (face.getD h 0 = j) && decide (fOrd.getD h 0 = r))) &&
  allLt e (fun k =>
    let p := edges.getD k (0, 0)
    decide (p.1 < n2) && decide (p.2 < n2) &&
    decide (alpha.getD p.1 0 = p.2) && decide (alpha.getD p.2 0 = p.1) &&
    decide (eIdx.getD p.1 0 = k) && decide (eSide.getD p.1 0 = 0) &&
    decide (eIdx.getD p.2 0 = k) && decide (eSide.getD p.2 0 = 1)) &&
  allLt n2 (fun h =>
    let i := vert.getD h 0
    let j := face.getD h 0
    let o := vOff.getD i 0
    let d := dTar.getD i 0
    let a := alpha.getD h 0
    let s := sigmaAt vOff dTar vert h
    let ph := sigmaAt vOff dTar vert a
    let k := eIdx.getD h 0
    let p := edges.getD k (0, 0)
    let sd := eSide.getD h 0
    decide (i < n) && decide (j < m) && decide (a < n2) &&
    decide (alpha.getD a 0 = h) &&
    decide (o ≤ h) && decide (h < o + d) &&
    decide (fOrd.getD h 0 < tTar.getD j 0) &&
    decide (fDart.getD (fOff.getD j 0 + fOrd.getD h 0) 0 = h) &&
    decide (face.getD ph 0 = j) &&
    decide (fOrd.getD ph 0 = if fOrd.getD h 0 + 1 < tTar.getD j 0 then fOrd.getD h 0 + 1 else 0) &&
    decide (k < e) && decide ((if sd = 0 then p.1 else p.2) = h) &&
    decide (sd = 0 ∨ sd = 1) &&
    decide (s < n2) && decide (vert.getD s 0 = i)) &&
  allLt n (fun i =>
    if i = 0 then decide (vDist.getD 0 0 = 0)
    else
      let h := vPar.getD i 0
      decide (h < n2) && decide (vert.getD h 0 = i) &&
        decide (vDist.getD (vert.getD (alpha.getD h 0) 0) 0 < vDist.getD i 0)) &&
  decide (hxy < n2) && decide (vert.getD hxy 0 = x) && decide (face.getD hxy 0 = y) &&
  decide (huv < n2) && decide (vert.getD huv 0 = u) && decide (face.getD huv 0 = v)

private theorem frame_of_map {e n m : ℕ}
    {dTar tTar vOff fOff alpha vert face fOrd fDart : List ℕ}
    {edges : List (ℕ × ℕ)} {eIdx eSide vDist vPar : List ℕ}
    {x y u v hxy huv : ℕ}
    (hx : x < n) (hy : y < m) (hu : u < n) (hv : v < m)
    (hchk : checkMap e n m dTar tTar vOff fOff alpha vert face fOrd fDart
      edges eIdx eSide vDist vPar x y u v hxy huv = true) :
    Frame e (fun i => dTar.getD i.1 0) (fun j => tTar.getD j.1 0)
      ⟨x, hx⟩ ⟨y, hy⟩ ⟨u, hu⟩ ⟨v, hv⟩ := by
  unfold checkMap at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn0, hVblk⟩, hFblk⟩, hEdg⟩, hDart⟩, hConn⟩, hxy1⟩, hxy2⟩, hxy3⟩, huv1⟩, huv2⟩, huv3⟩ := hchk
  have hVb := allLt_spec hVblk
  have hFb := allLt_spec hFblk
  have hE := allLt_spec hEdg
  have hD := allLt_spec hDart
  have hC := allLt_spec hConn
  -- Extract pointwise dart facts
  have hd_spec : ∀ h, h < 2 * e →
      vert.getD h 0 < n ∧ face.getD h 0 < m ∧ alpha.getD h 0 < 2 * e ∧
      alpha.getD (alpha.getD h 0) 0 = h ∧
      vOff.getD (vert.getD h 0) 0 ≤ h ∧ h < vOff.getD (vert.getD h 0) 0 + dTar.getD (vert.getD h 0) 0 ∧
      fOrd.getD h 0 < tTar.getD (face.getD h 0) 0 ∧
      fDart.getD (fOff.getD (face.getD h 0) 0 + fOrd.getD h 0) 0 = h ∧
      face.getD (sigmaAt vOff dTar vert (alpha.getD h 0)) 0 = face.getD h 0 ∧
      fOrd.getD (sigmaAt vOff dTar vert (alpha.getD h 0)) 0 =
        (if fOrd.getD h 0 + 1 < tTar.getD (face.getD h 0) 0 then fOrd.getD h 0 + 1 else 0) ∧
      eIdx.getD h 0 < e ∧
      (if eSide.getD h 0 = 0 then (edges.getD (eIdx.getD h 0) (0, 0)).1
       else (edges.getD (eIdx.getD h 0) (0, 0)).2) = h ∧
      (eSide.getD h 0 = 0 ∨ eSide.getD h 0 = 1) ∧
      sigmaAt vOff dTar vert h < 2 * e ∧
      vert.getD (sigmaAt vOff dTar vert h) 0 = vert.getD h 0 := by
    intro h hh
    have := hD h hh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩, a14⟩, a15⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
  have he_spec : ∀ k, k < e →
      (edges.getD k (0, 0)).1 < 2 * e ∧ (edges.getD k (0, 0)).2 < 2 * e ∧
      alpha.getD (edges.getD k (0, 0)).1 0 = (edges.getD k (0, 0)).2 ∧
      alpha.getD (edges.getD k (0, 0)).2 0 = (edges.getD k (0, 0)).1 ∧
      eIdx.getD (edges.getD k (0, 0)).1 0 = k ∧ eSide.getD (edges.getD k (0, 0)).1 0 = 0 ∧
      eIdx.getD (edges.getD k (0, 0)).2 0 = k ∧ eSide.getD (edges.getD k (0, 0)).2 0 = 1 := by
    intro k hk
    have := hE k hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  have hv_pos : ∀ i, i < n → 0 < dTar.getD i 0 := fun i hi => by
    have := hVb i hi; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  have hv_elem : ∀ i r, i < n → r < dTar.getD i 0 →
      vOff.getD i 0 + r < 2 * e ∧ vert.getD (vOff.getD i 0 + r) 0 = i := fun i r hi hr => by
    have := hVb i hi; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    have := allLt_spec this.2 r hr; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  have hf_pos : ∀ j, j < m → 0 < tTar.getD j 0 := fun j hj => by
    have := hFb j hj; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  have hf_elem : ∀ j r, j < m → r < tTar.getD j 0 →
      fDart.getD (fOff.getD j 0 + r) 0 < 2 * e ∧
      face.getD (fDart.getD (fOff.getD j 0 + r) 0) 0 = j ∧
      fOrd.getD (fDart.getD (fOff.getD j 0 + r) 0) 0 = r := fun j r hj hr => by
    have := hFb j hj; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    have := allLt_spec this.2 r hr; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  -- Define dart maps
  let dartN (k : Fin e) (b : Bool) : ℕ :=
    if b then (edges.getD k.1 (0, 0)).2 else (edges.getD k.1 (0, 0)).1
  have dart_lt : ∀ k b, dartN k b < 2 * e := fun k b => by
    cases b; exact (he_spec k.1 k.2).1; exact (he_spec k.1 k.2).2.1
  let dart (k : Fin e) (b : Bool) : Fin (2 * e) := ⟨dartN k b, dart_lt k b⟩
  let undart (h : Fin (2 * e)) : Fin e × Bool :=
    (⟨eIdx.getD h.1 0, (hd_spec h.1 h.2).2.2.2.2.2.2.2.2.2.2.1⟩, decide (eSide.getD h.1 0 = 1))
  have hdu : ∀ h : Fin (2 * e), dart (undart h).1 (undart h).2 = h := fun h => by
    have sp := hd_spec h.1 h.2
    apply Fin.ext
    dsimp [dart, dartN, undart]
    have hs := sp.2.2.2.2.2.2.2.2.2.2.2.1
    rcases sp.2.2.2.2.2.2.2.2.2.2.2.2.1 with hs0 | hs1
    · rw [hs0, if_pos rfl] at hs; simp only [hs0]; exact hs
    · rw [hs1, if_neg (by decide)] at hs; simp only [hs1]; exact hs
  have hud : ∀ (k : Fin e) (b : Bool), undart (dart k b) = (k, b) := fun k b => by
    have sp := he_spec k.1 k.2
    cases b
    · have h5 : eIdx.getD (edges.getD k.1 (0, 0)).1 0 = k.1 := sp.2.2.2.2.1
      have h6 : eSide.getD (edges.getD k.1 (0, 0)).1 0 = 0 := sp.2.2.2.2.2.1
      exact Prod.ext (Fin.ext h5) (by change decide (eSide.getD (edges.getD k.1 (0, 0)).1 0 = 1) = false; rw [h6]; rfl)
    · have h7 : eIdx.getD (edges.getD k.1 (0, 0)).2 0 = k.1 := sp.2.2.2.2.2.2.1
      have h8 : eSide.getD (edges.getD k.1 (0, 0)).2 0 = 1 := sp.2.2.2.2.2.2.2
      exact Prod.ext (Fin.ext h7) (by change decide (eSide.getD (edges.getD k.1 (0, 0)).2 0 = 1) = true; rw [h8]; rfl)
  have halpha_dart : ∀ (k : Fin e) (b : Bool), alpha.getD (dartN k b) 0 = dartN k (!b) := fun k b => by
    have sp := he_spec k.1 k.2
    cases b
    · exact sp.2.2.1
    · exact sp.2.2.2.1
  have h_eq : ∀ (k : Fin e) (b : Bool), vert.getD (dartN k b) 0 < n := fun k b => (hd_spec _ (dart_lt k b)).1
  let V : Fin e → Bool → Fin n := fun k b => ⟨vert.getD (dartN k b) 0, h_eq k b⟩
  let F : Fin e → Bool → Fin m := fun k c => ⟨face.getD (dartN k c) 0, (hd_spec _ (dart_lt k c)).2.1⟩
  -- Sigma / SigmaInv properties
  have hsig_inv : ∀ h, h < 2 * e → sigmaInvAt vOff dTar vert (sigmaAt vOff dTar vert h) = h := by
    intro h hh
    have sp := hd_spec h hh
    have hlo := sp.2.2.2.2.1
    have hhi := sp.2.2.2.2.2.1
    have hv : vert.getD (sigmaAt vOff dTar vert h) 0 = vert.getD h 0 := sp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    dsimp only [sigmaInvAt]
    rw [hv]
    dsimp only [sigmaAt]
    split_ifs <;> omega
  have hsigInv_bd : ∀ h, h < 2 * e →
      sigmaInvAt vOff dTar vert h < 2 * e ∧ vert.getD (sigmaInvAt vOff dTar vert h) 0 = vert.getD h 0 := by
    intro h hh
    have sp := hd_spec h hh
    have hlo := sp.2.2.2.2.1
    have hhi := sp.2.2.2.2.2.1
    have hvi := sp.1
    have hdp := hv_pos _ hvi
    dsimp only [sigmaInvAt]
    split_ifs with hlt
    · have := hv_elem _ (h - 1 - vOff.getD (vert.getD h 0) 0) hvi (by omega)
      have heq : vOff.getD (vert.getD h 0) 0 + (h - 1 - vOff.getD (vert.getD h 0) 0) = h - 1 := by omega
      rw [heq] at this; exact this
    · have := hv_elem _ (dTar.getD (vert.getD h 0) 0 - 1) hvi (by omega)
      have heq : vOff.getD (vert.getD h 0) 0 + (dTar.getD (vert.getD h 0) 0 - 1) =
          vOff.getD (vert.getD h 0) 0 + dTar.getD (vert.getD h 0) 0 - 1 := by omega
      rw [heq] at this; exact this
  have hinv_sig : ∀ h, h < 2 * e → sigmaAt vOff dTar vert (sigmaInvAt vOff dTar vert h) = h := by
    intro h hh
    have sp := hd_spec h hh
    have hv := (hsigInv_bd h hh).2
    have hlo := sp.2.2.2.2.1
    have hhi := sp.2.2.2.2.2.1
    dsimp only [sigmaAt]
    rw [hv]
    dsimp only [sigmaInvAt]
    split_ifs <;> omega
  have hface_sig : ∀ h, h < 2 * e →
      face.getD (sigmaAt vOff dTar vert h) 0 = face.getD (alpha.getD h 0) 0 := by
    intro h hh
    have sp := hd_spec h hh
    have spa := hd_spec (alpha.getD h 0) sp.2.2.1
    have := spa.2.2.2.2.2.2.2.2.1
    rwa [sp.2.2.2.1] at this
  have hface_alpha_sigInv : ∀ h, h < 2 * e →
      face.getD (alpha.getD (sigmaInvAt vOff dTar vert h) 0) 0 = face.getD h 0 := by
    intro h hh
    have hsi := hsigInv_bd h hh
    have h1 := (hd_spec _ hsi.1).2.2.2.1
    have h2 := hinv_sig h hh
    have h3 := (hd_spec (alpha.getD (sigmaInvAt vOff dTar vert h) 0) (hd_spec _ hsi.1).2.2.1).2.2.2.2.2.2.2.2.1
    rw [h1, h2] at h3
    exact h3.symm
  -- Also phi preserves face:
  have hface_phi : ∀ h, h < 2 * e →
      face.getD (sigmaAt vOff dTar vert (alpha.getD h 0)) 0 = face.getD h 0 := fun h hh =>
    (hd_spec h hh).2.2.2.2.2.2.2.2.1
  have hord_phi : ∀ h, h < 2 * e →
      fOrd.getD (sigmaAt vOff dTar vert (alpha.getD h 0)) 0 =
        (if fOrd.getD h 0 + 1 < tTar.getD (face.getD h 0) 0 then fOrd.getD h 0 + 1 else 0) := fun h hh =>
    (hd_spec h hh).2.2.2.2.2.2.2.2.2.1
  have hvert_phi : ∀ h, h < 2 * e →
      vert.getD (sigmaAt vOff dTar vert (alpha.getD h 0)) 0 = vert.getD (alpha.getD h 0) 0 := fun h hh =>
    (hd_spec _ (hd_spec h hh).2.2.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨V, F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- degV: reverse bijection Fin (dTar[i]) -> filtered edges
    intro i
    have hbij : (univ : Finset (Fin (dTar.getD i.1 0))).card =
        (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card := by
      refine Finset.card_bij
        (fun r _ => undart ⟨vOff.getD i.1 0 + r.1, (hv_elem i.1 r.1 i.2 r.2).1⟩) ?_ ?_ ?_
      · intro r _
        simp only [mem_filter, mem_univ, true_and]
        apply Fin.ext
        change vert.getD (dart (undart _).1 (undart _).2).1 0 = i.1
        rw [hdu]; exact (hv_elem i.1 r.1 i.2 r.2).2
      · intro r1 _ r2 _ heq
        have h1 := congrArg (fun p : Fin e × Bool => (dart p.1 p.2).1) heq
        simp only [hdu] at h1
        exact Fin.ext (by omega)
      · intro s hs
        simp only [mem_filter, mem_univ, true_and] at hs
        have hsv : vert.getD (dartN s.1 s.2) 0 = i.1 := congrArg Fin.val hs
        have sp := hd_spec (dartN s.1 s.2) (dart_lt s.1 s.2)
        have hlo := sp.2.2.2.2.1; have hhi := sp.2.2.2.2.2.1
        rw [hsv] at hlo hhi
        refine ⟨⟨dartN s.1 s.2 - vOff.getD i.1 0, by omega⟩, mem_univ _, ?_⟩
        have hsum : vOff.getD i.1 0 + (dartN s.1 s.2 - vOff.getD i.1 0) = dartN s.1 s.2 := by omega
        have : (⟨vOff.getD i.1 0 + (dartN s.1 s.2 - vOff.getD i.1 0),
            (hv_elem i.1 (dartN s.1 s.2 - vOff.getD i.1 0) i.2 (by omega)).1⟩ : Fin (2 * e)) =
            dart s.1 s.2 := Fin.ext hsum
        rw [this, hud]
    rw [← hbij, card_univ, Fintype.card_fin]
  · -- degF: reverse bijection Fin (tTar[j]) -> filtered edges
    intro j
    have hbij : (univ : Finset (Fin (tTar.getD j.1 0))).card =
        (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card := by
      refine Finset.card_bij
        (fun r _ => undart ⟨fDart.getD (fOff.getD j.1 0 + r.1) 0, (hf_elem j.1 r.1 j.2 r.2).1⟩) ?_ ?_ ?_
      · intro r _
        simp only [mem_filter, mem_univ, true_and]
        apply Fin.ext
        change face.getD (dart (undart _).1 (undart _).2).1 0 = j.1
        rw [hdu]; exact (hf_elem j.1 r.1 j.2 r.2).2.1
      · intro r1 _ r2 _ heq
        have h1 := congrArg (fun p : Fin e × Bool => (dart p.1 p.2).1) heq
        simp only [hdu] at h1
        have o1 := (hf_elem j.1 r1.1 j.2 r1.2).2.2
        have o2 := (hf_elem j.1 r2.1 j.2 r2.2).2.2
        exact Fin.ext (by rw [← o1, ← o2, h1])
      · intro s hs
        simp only [mem_filter, mem_univ, true_and] at hs
        have hsf : face.getD (dartN s.1 s.2) 0 = j.1 := congrArg Fin.val hs
        have sp := hd_spec (dartN s.1 s.2) (dart_lt s.1 s.2)
        have ho := sp.2.2.2.2.2.2.1; have hfd := sp.2.2.2.2.2.2.2.1
        rw [hsf] at ho hfd
        refine ⟨⟨fOrd.getD (dartN s.1 s.2) 0, ho⟩, mem_univ _, ?_⟩
        have : (⟨fDart.getD (fOff.getD j.1 0 + fOrd.getD (dartN s.1 s.2) 0) 0,
            (hf_elem j.1 _ j.2 ho).1⟩ : Fin (2 * e)) = dart s.1 s.2 := Fin.ext hfd
        rw [this, hud]
    rw [← hbij, card_univ, Fintype.card_fin]
  · -- even_inc: fixed-point-free involution pairing (h, true) with (sigma h, false)!
    intro i j
    let T := univ.filter fun p : Fin (2 * e) × Bool =>
      vert.getD p.1.1 0 = i.1 ∧ (if p.2 then face.getD (alpha.getD p.1.1 0) 0 else face.getD p.1.1 0) = j.1
    have heq_card : (univ.filter fun s : Fin e × Bool × Bool => V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card = T.card := by
      refine Finset.card_bij (fun s _ => (dart s.1 s.2.1, xor s.2.1 s.2.2)) ?_ ?_ ?_
      · intro s hs
        rcases s with ⟨k, b, c⟩
        simp only [mem_filter, mem_univ, true_and] at hs
        simp only [T, mem_filter, mem_univ, true_and]
        refine ⟨congrArg Fin.val hs.1, ?_⟩
        have hfj : face.getD (dartN k c) 0 = j.1 := congrArg Fin.val hs.2
        cases b <;> cases c
        · exact hfj
        · change face.getD (alpha.getD (dartN k false) 0) 0 = j.1
          rw [halpha_dart k false]; exact hfj
        · change face.getD (alpha.getD (dartN k true) 0) 0 = j.1
          rw [halpha_dart k true]; exact hfj
        · exact hfj
      · intro s1 _ s2 _ h
        rcases s1 with ⟨k1, b1, c1⟩; rcases s2 with ⟨k2, b2, c2⟩
        simp only [Prod.mk.injEq] at h
        have h12 : (k1, b1) = (k2, b2) := by rw [← hud k1 b1, ← hud k2 b2, h.1]
        cases h12
        have hx2 := h.2
        have hc : c1 = c2 := by
          cases b1 <;> cases c1 <;> cases c2 <;> first | rfl | exact False.elim (by cases hx2)
        subst hc; rfl
      · intro p hp
        rcases p with ⟨ph, pb⟩
        simp only [T, mem_filter, mem_univ, true_and] at hp
        have hdu_p : dart (undart ph).1 (undart ph).2 = ph := hdu ph
        have hd0 : dartN (undart ph).1 (undart ph).2 = ph.1 := congrArg Fin.val hdu_p
        refine ⟨((undart ph).1, (undart ph).2, xor (undart ph).2 pb), ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          refine ⟨Fin.ext (by change vert.getD (dartN (undart ph).1 (undart ph).2) 0 = i.1; rw [hd0]; exact hp.1),
            Fin.ext ?_⟩
          change face.getD (dartN (undart ph).1 (xor (undart ph).2 pb)) 0 = j.1
          cases hb : (undart ph).2 <;> cases pb
          · simp only [Bool.xor_false]; rw [hb] at hd0; rw [hd0]; exact hp.2
          · simp only [Bool.xor_true, Bool.not_false]; rw [hb] at hd0
            change face.getD (dartN (undart ph).1 (!false)) 0 = j.1
            rw [← halpha_dart (undart ph).1 false, hd0]; exact hp.2
          · simp only [Bool.xor_false]; rw [hb] at hd0; rw [hd0]; exact hp.2
          · simp only [Bool.xor_true, Bool.not_true]; rw [hb] at hd0
            change face.getD (dartN (undart ph).1 (!true)) 0 = j.1
            rw [← halpha_dart (undart ph).1 true, hd0]; exact hp.2
        · refine Prod.ext hdu_p ?_
          cases (undart ph).2 <;> cases pb <;> rfl
    rw [heq_card]
    let T1 := T.filter fun p => p.2 = true
    let T0 := T.filter fun p => p.2 = false
    have hsplit : T.card = T1.card + T0.card := by
      have : T0 = T.filter fun p => ¬ (p.2 = true) :=
        Finset.filter_congr (fun p _ => by cases p.2 <;> simp)
      rw [this]; exact (Finset.card_filter_add_card_filter_not (s := T) (p := fun p => p.2 = true)).symm
    have hbij : T1.card = T0.card := by
      refine Finset.card_bij
        (fun p _ => (⟨sigmaAt vOff dTar vert p.1.1, (hd_spec p.1.1 p.1.2).2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩, false)) ?_ ?_ ?_
      · intro p hp
        simp only [T1, T, mem_filter, mem_univ, true_and] at hp
        simp only [T0, T, mem_filter, mem_univ, true_and, and_true]
        refine ⟨?_, ?_⟩
        · rw [(hd_spec p.1.1 p.1.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hp.1.1
        · rw [hface_sig p.1.1 p.1.2]; simpa [hp.2] using hp.1.2
      · intro p1 hp1 p2 hp2 heq
        simp only [T1, mem_filter] at hp1 hp2
        simp only [Prod.mk.injEq, Fin.ext_iff] at heq
        have := congrArg (sigmaInvAt vOff dTar vert) heq.1
        rw [hsig_inv p1.1.1 p1.1.2, hsig_inv p2.1.1 p2.1.2] at this
        exact Prod.ext (Fin.ext this) (hp1.2.trans hp2.2.symm)
      · intro q hq
        simp only [T0, T, mem_filter, mem_univ, true_and] at hq
        have hsi := hsigInv_bd q.1.1 q.1.2
        have hq2 := hq.1.2; rw [hq.2, if_neg (by decide)] at hq2
        refine ⟨(⟨sigmaInvAt vOff dTar vert q.1.1, hsi.1⟩, true), ?_, ?_⟩
        · simp only [T1, T, mem_filter, mem_univ, true_and, if_true, and_true]
          exact ⟨hsi.2.trans hq.1.1, (hface_alpha_sigInv q.1.1 q.1.2).trans hq2⟩
        · exact Prod.ext (Fin.ext (hinv_sig q.1.1 q.1.2)) hq.2.symm
    rw [hsplit, hbij]; exact ⟨T0.card, rfl⟩
  · -- lv: vertex rotation single cycle
    intro g hg
    have hv_step : ∀ (i : Fin n) (r : ℕ) (hr : r < dTar.getD i.1 0),
        g i ⟨face.getD (vOff.getD i.1 0 + r) 0, (hd_spec _ (hv_elem i.1 r i.2 hr).1).2.1⟩ =
        g i ⟨face.getD (vOff.getD i.1 0) 0, (hd_spec _ (hv_elem i.1 0 i.2 (hv_pos i.1 i.2)).1).2.1⟩ := by
      intro i r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have hr' : r < dTar.getD i.1 0 := by omega
        have he0 := hv_elem i.1 r i.2 hr'
        have hes : sigmaAt vOff dTar vert (vOff.getD i.1 0 + r) = vOff.getD i.1 0 + (r + 1) := by
          dsimp only [sigmaAt]; rw [he0.2]; split_ifs <;> omega
        have hfl : face.getD (vOff.getD i.1 0 + (r + 1)) 0 =
            face.getD (alpha.getD (vOff.getD i.1 0 + r) 0) 0 := by
          rw [← hes]; exact hface_sig _ he0.1
        let hd0 : Fin (2 * e) := ⟨vOff.getD i.1 0 + r, he0.1⟩
        let u0 := undart hd0
        have hdu0 : dartN u0.1 u0.2 = vOff.getD i.1 0 + r := congrArg Fin.val (hdu hd0)
        have hvi0 : V u0.1 u0.2 = i := Fin.ext (by change vert.getD (dartN u0.1 u0.2) 0 = i.1; rw [hdu0]; exact he0.2)
        have hflip : g i (F u0.1 u0.2) = g i (F u0.1 (!u0.2)) := by
          cases hb : u0.2
          · rw [← hvi0, hb]; exact hg u0.1 false
          · rw [← hvi0, hb]; exact (hg u0.1 true).symm
        have hF1 : F u0.1 u0.2 = ⟨face.getD (vOff.getD i.1 0 + r) 0, (hd_spec _ he0.1).2.1⟩ :=
          Fin.ext (by change face.getD (dartN u0.1 u0.2) 0 = _; rw [hdu0])
        have hF2 : F u0.1 (!u0.2) = ⟨face.getD (vOff.getD i.1 0 + (r + 1)) 0, (hd_spec _ (hv_elem i.1 (r + 1) i.2 hr).1).2.1⟩ :=
          Fin.ext (by change face.getD (dartN u0.1 (!u0.2)) 0 = face.getD (vOff.getD i.1 0 + (r + 1)) 0; rw [← halpha_dart, hdu0]; exact hfl.symm)
        rw [hF1, hF2] at hflip
        exact hflip.symm.trans (ih hr')
    have hv_any : ∀ (k : Fin e) (b c : Bool),
        g (V k b) (F k c) =
        g (V k b) ⟨face.getD (vOff.getD (V k b).1 0) 0, (hd_spec _ (hv_elem (V k b).1 0 (V k b).2 (hv_pos _ (V k b).2)).1).2.1⟩ := by
      intro k b c
      have hcb : g (V k b) (F k c) = g (V k b) (F k b) := by
        cases b <;> cases c
        · rfl
        · exact (hg k false).symm
        · exact hg k true
        · rfl
      rw [hcb]
      have sp := hd_spec (dartN k b) (dart_lt k b)
      have hlo := sp.2.2.2.2.1; have hhi := sp.2.2.2.2.2.1
      have hvv : (V k b).1 = vert.getD (dartN k b) 0 := rfl
      have h := hv_step (V k b) (dartN k b - vOff.getD (V k b).1 0) (by rw [hvv]; omega)
      have heq : (⟨face.getD (vOff.getD (V k b).1 0 + (dartN k b - vOff.getD (V k b).1 0)) 0,
          (hd_spec _ (hv_elem (V k b).1 _ (V k b).2 (by rw [hvv]; omega)).1).2.1⟩ : Fin m) = F k b :=
        Fin.ext (by change face.getD _ 0 = face.getD (dartN k b) 0; congr 2; rw [hvv]; omega)
      rwa [heq] at h
    intro k b c k' b' c' hV
    rw [hv_any k b c, hv_any k' b' c', hV]
  · -- lf: face rotation single cycle
    intro g hg
    have hf_step : ∀ (j : Fin m) (r : ℕ) (hr : r < tTar.getD j.1 0),
        g ⟨vert.getD (fDart.getD (fOff.getD j.1 0 + r) 0) 0, (hd_spec _ (hf_elem j.1 r j.2 hr).1).1⟩ j =
        g ⟨vert.getD (fDart.getD (fOff.getD j.1 0) 0) 0, (hd_spec _ (hf_elem j.1 0 j.2 (hf_pos j.1 j.2)).1).1⟩ j := by
      intro j r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have hr' : r < tTar.getD j.1 0 := by omega
        have he0 := hf_elem j.1 r j.2 hr'
        let h0 := fDart.getD (fOff.getD j.1 0 + r) 0
        let h1 := sigmaAt vOff dTar vert (alpha.getD h0 0)
        have hh1_lt : h1 < 2 * e := (hd_spec _ (hd_spec h0 he0.1).2.2.1).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hh1_f : face.getD h1 0 = j.1 := (hface_phi h0 he0.1).trans he0.2.1
        have hh1_o : fOrd.getD h1 0 = r + 1 := by
          have := hord_phi h0 he0.1
          rw [he0.2.1, he0.2.2, if_pos hr] at this; exact this
        have hh1_eq : h1 = fDart.getD (fOff.getD j.1 0 + (r + 1)) 0 := by
          have := (hd_spec h1 hh1_lt).2.2.2.2.2.2.2.1
          rw [hh1_f, hh1_o] at this; exact this.symm
        have hv1 : vert.getD (fDart.getD (fOff.getD j.1 0 + (r + 1)) 0) 0 = vert.getD (alpha.getD h0 0) 0 := by
          rw [← hh1_eq]; exact hvert_phi h0 he0.1
        let hd0 : Fin (2 * e) := ⟨h0, he0.1⟩
        let u0 := undart hd0
        have hdu0 : dartN u0.1 u0.2 = h0 := congrArg Fin.val (hdu hd0)
        have hfj0 : F u0.1 u0.2 = j := Fin.ext (by change face.getD (dartN u0.1 u0.2) 0 = j.1; rw [hdu0]; exact he0.2.1)
        have hflip : g (V u0.1 u0.2) j = g (V u0.1 (!u0.2)) j := by
          cases hc : u0.2
          · rw [← hfj0, hc]; exact hg u0.1 false
          · rw [← hfj0, hc]; exact (hg u0.1 true).symm
        have hV1 : V u0.1 u0.2 = ⟨vert.getD h0 0, (hd_spec _ he0.1).1⟩ :=
          Fin.ext (by change vert.getD (dartN u0.1 u0.2) 0 = _; rw [hdu0])
        have hV2 : V u0.1 (!u0.2) = ⟨vert.getD (fDart.getD (fOff.getD j.1 0 + (r + 1)) 0) 0, (hd_spec _ (hf_elem j.1 (r + 1) j.2 hr).1).1⟩ :=
          Fin.ext (by change vert.getD (dartN u0.1 (!u0.2)) 0 = vert.getD (fDart.getD (fOff.getD j.1 0 + (r + 1)) 0) 0; rw [← halpha_dart, hdu0]; exact hv1.symm)
        rw [hV1, hV2] at hflip
        exact hflip.symm.trans (ih hr')
    have hf_any : ∀ (k : Fin e) (b c : Bool),
        g (V k b) (F k c) =
        g ⟨vert.getD (fDart.getD (fOff.getD (F k c).1 0) 0) 0, (hd_spec _ (hf_elem (F k c).1 0 (F k c).2 (hf_pos _ (F k c).2)).1).1⟩ (F k c) := by
      intro k b c
      have hbc : g (V k b) (F k c) = g (V k c) (F k c) := by
        cases b <;> cases c
        · rfl
        · exact hg k true
        · exact (hg k false).symm
        · rfl
      rw [hbc]
      have sp := hd_spec (dartN k c) (dart_lt k c)
      have ho := sp.2.2.2.2.2.2.1; have hfd := sp.2.2.2.2.2.2.2.1
      have h := hf_step (F k c) (fOrd.getD (dartN k c) 0) ho
      have heq : (⟨vert.getD (fDart.getD (fOff.getD (F k c).1 0 + fOrd.getD (dartN k c) 0) 0) 0,
          (hd_spec _ (hf_elem (F k c).1 _ (F k c).2 ho).1).1⟩ : Fin n) = V k c :=
        Fin.ext (by change vert.getD _ 0 = vert.getD (dartN k c) 0; congr 2)
      rwa [heq] at h
    intro k b c k' b' c' hF
    rw [hf_any k b c, hf_any k' b' c', hF]
  · -- lc: global vertex connectivity
    intro a b hab k k'
    have hreach : ∀ d : ℕ, ∀ i : Fin n, vDist.getD i.1 0 = d → a i = a ⟨0, hn0⟩ := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro i hi
        by_cases h0 : i.1 = 0
        · have : i = ⟨0, hn0⟩ := Fin.ext h0; rw [this]
        · have hs := hC i.1 i.2
          simp only [h0, if_false, Bool.and_eq_true, decide_eq_true_eq] at hs
          obtain ⟨⟨hh, hvi⟩, hlt⟩ := hs
          let hd0 : Fin (2 * e) := ⟨vPar.getD i.1 0, hh⟩
          let u0 := undart hd0
          have hdu0 : dartN u0.1 u0.2 = vPar.getD i.1 0 := congrArg Fin.val (hdu hd0)
          have hV1 : V u0.1 u0.2 = i := Fin.ext (by change vert.getD (dartN u0.1 u0.2) 0 = i.1; rw [hdu0]; exact hvi)
          have hV2 : (V u0.1 (!u0.2)).1 = vert.getD (alpha.getD (vPar.getD i.1 0) 0) 0 := by
            change vert.getD (dartN u0.1 (!u0.2)) 0 = _; rw [← halpha_dart, hdu0]
          have hstep : a i = a (V u0.1 (!u0.2)) := by
            rw [← hV1, hab u0.1 u0.2 false, ← hab u0.1 (!u0.2) false]
          rw [hstep]
          exact ih _ (by rw [hV2]; rwa [← hi]) (V u0.1 (!u0.2)) rfl
    exact (hreach _ (V k false) rfl).trans (hreach _ (V k' false) rfl).symm
  · refine ⟨(undart ⟨hxy, hxy1⟩).1, (undart ⟨hxy, hxy1⟩).2, (undart ⟨hxy, hxy1⟩).2, ?_, ?_⟩
    · apply Fin.ext; change vert.getD (dart (undart ⟨hxy, hxy1⟩).1 (undart ⟨hxy, hxy1⟩).2).1 0 = x
      rw [hdu]; exact hxy2
    · apply Fin.ext; change face.getD (dart (undart ⟨hxy, hxy1⟩).1 (undart ⟨hxy, hxy1⟩).2).1 0 = y
      rw [hdu]; exact hxy3
  · refine ⟨(undart ⟨huv, huv1⟩).1, (undart ⟨huv, huv1⟩).2, (undart ⟨huv, huv1⟩).2, ?_, ?_⟩
    · apply Fin.ext; change vert.getD (dart (undart ⟨huv, huv1⟩).1 (undart ⟨huv, huv1⟩).2).1 0 = u
      rw [hdu]; exact huv2
    · apply Fin.ext; change face.getD (dart (undart ⟨huv, huv1⟩).1 (undart ⟨huv, huv1⟩).2).1 0 = v
      rw [hdu]; exact huv3


private theorem map_0 :
    checkMap 3 3 2
      [1, 3, 2]
      [4, 2]
      [0, 1, 4]
      [0, 4]
      [3, 4, 5, 0, 1, 2]
      [0, 1, 1, 1, 2, 2]
      [0, 0, 1, 0, 1, 0]
      [0, 1, 0, 3, 1, 2]
      [0, 1, 5, 3, 2, 4]
      [(0, 3), (1, 4), (2, 5)]
      [0, 1, 2, 0, 1, 2]
      [0, 0, 0, 1, 1, 1]
      [0, 1, 2]
      [0, 3, 4]
      2 1 0 0 4 0 = true := by
  decide +kernel

private theorem case_0 :
    Frame 3
      (Fin.lastCases 2 (fun i => bucketDeg 2 0 0 0 i - (if i = (0 : Fin 2) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 0 0 0 1 j - (if j = (0 : Fin 1) then 2 else 0)))
      (Fin.last (2 + 0 + 0 + 0))
      (Fin.last (0 + 0 + 0 + 1))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (2 + 0 + 0 + 0)))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (0 + 0 + 0 + 1))) := by
  have h := frame_of_map (by omega : 2 < 3) (by omega : 1 < 2)
    (by omega : 0 < 3) (by omega : 0 < 2) map_0
  have hd : (fun i : Fin 3 => ([1, 3, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 2 0 0 0 i - (if i = (0 : Fin 2) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 2 => ([4, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 0 0 0 1 j - (if j = (0 : Fin 1) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_0 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 2)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 29791) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 2) (c1 := 0) (c2 := 0)
    (e0 := 0) (e1 := 0) (e2 := 0) (e3 := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 3 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_0


private theorem map_2 :
    checkMap 5 4 3
      [1, 3, 4, 2]
      [3, 5, 2]
      [0, 1, 4, 8]
      [0, 3, 8]
      [6, 8, 9, 4, 3, 7, 0, 5, 1, 2]
      [0, 1, 1, 1, 2, 2, 2, 2, 3, 3]
      [0, 1, 2, 1, 1, 1, 0, 0, 2, 1]
      [0, 0, 0, 2, 4, 3, 2, 1, 1, 1]
      [0, 7, 6, 1, 9, 3, 5, 4, 2, 8]
      [(0, 6), (1, 8), (2, 9), (3, 4), (5, 7)]
      [0, 1, 2, 3, 3, 4, 0, 4, 1, 2]
      [0, 0, 0, 0, 1, 0, 1, 1, 1, 1]
      [0, 2, 1, 3]
      [0, 3, 6, 8]
      3 2 0 0 8 0 = true := by
  decide +kernel

private theorem case_2 :
    Frame 5
      (Fin.lastCases 2 (fun i => bucketDeg 2 1 0 0 i - (if i = (0 : Fin 3) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 0 0 2 0 j - (if j = (0 : Fin 2) then 2 else 0)))
      (Fin.last (2 + 1 + 0 + 0))
      (Fin.last (0 + 0 + 2 + 0))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (2 + 1 + 0 + 0)))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (0 + 0 + 2 + 0))) := by
  have h := frame_of_map (by omega : 3 < 4) (by omega : 2 < 3)
    (by omega : 0 < 4) (by omega : 0 < 3) map_2
  have hd : (fun i : Fin 4 => ([1, 3, 4, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 2 1 0 0 i - (if i = (0 : Fin 3) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 3 => ([3, 5, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 0 0 2 0 j - (if j = (0 : Fin 2) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_2 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 33)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 1922) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 2) (c1 := 1) (c2 := 0)
    (e0 := 0) (e1 := 0) (e2 := 2) (e3 := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 5 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_2


private theorem map_3 :
    checkMap 8 5 5
      [2, 4, 4, 4, 2]
      [3, 3, 3, 5, 2]
      [0, 2, 6, 10, 14]
      [0, 3, 6, 9, 14]
      [8, 11, 14, 15, 6, 13, 4, 12, 0, 10, 9, 1, 7, 5, 2, 3]
      [0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4]
      [2, 0, 3, 4, 3, 1, 1, 3, 0, 2, 1, 2, 0, 3, 4, 3]
      [0, 0, 0, 0, 2, 0, 2, 3, 2, 1, 1, 2, 1, 4, 1, 1]
      [1, 12, 8, 5, 10, 6, 0, 9, 11, 2, 15, 4, 7, 13, 3, 14]
      [(0, 8), (1, 11), (2, 14), (3, 15), (4, 6), (5, 13), (7, 12), (9, 10)]
      [0, 1, 2, 3, 4, 5, 4, 6, 0, 7, 7, 1, 6, 5, 2, 3]
      [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1]
      [0, 2, 1, 1, 3]
      [0, 4, 8, 11, 14]
      4 4 0 2 14 0 = true := by
  decide +kernel

private theorem case_3 :
    Frame 8
      (Fin.lastCases 2 (fun i => bucketDeg 0 4 0 0 i - (if i = (0 : Fin 4) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 2 0 2 0 j - (if j = (2 : Fin 4) then 2 else 0)))
      (Fin.last (0 + 4 + 0 + 0))
      (Fin.last (2 + 0 + 2 + 0))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (0 + 4 + 0 + 0)))
      (Fin.castSucc (⟨2, by omega⟩ : Fin (2 + 0 + 2 + 0))) := by
  have h := frame_of_map (by omega : 4 < 5) (by omega : 4 < 5)
    (by omega : 0 < 5) (by omega : 2 < 5) map_3
  have hd : (fun i : Fin 5 => ([2, 4, 4, 4, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 0 4 0 0 i - (if i = (0 : Fin 4) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 5 => ([3, 3, 3, 5, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 2 0 2 0 j - (if j = (2 : Fin 4) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_3 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 124)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 1924) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 0) (c1 := 4) (c2 := 0)
    (e0 := 2) (e1 := 0) (e2 := 2) (e3 := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 8 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_3


private theorem map_4 :
    checkMap 12 7 7
      [2, 4, 4, 4, 4, 4, 2]
      [3, 3, 3, 3, 4, 6, 2]
      [0, 2, 6, 10, 14, 18, 22]
      [0, 3, 6, 9, 12, 16, 22]
      [14, 7, 21, 12, 16, 9, 15, 1, 18, 5, 22, 23, 3, 20, 0, 6, 4, 19, 8, 17, 13, 2, 10, 11]
      [0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6]
      [0, 4, 1, 2, 5, 3, 3, 0, 4, 1, 5, 6, 5, 2, 4, 0, 3, 5, 1, 4, 5, 2, 6, 5]
      [0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 3, 0, 5, 1, 3, 1, 2, 1, 1, 2, 2, 2, 1, 4]
      [0, 15, 7, 2, 18, 9, 3, 13, 21, 5, 6, 16, 1, 8, 19, 14, 4, 17, 20, 10, 23, 12, 11, 22]
      [(0, 14), (1, 7), (2, 21), (3, 12), (4, 16), (5, 9), (6, 15), (8, 18), (10, 22), (11, 23), (13, 20), (17, 19)]
      [0, 1, 2, 3, 4, 5, 6, 1, 7, 5, 8, 9, 3, 10, 0, 6, 4, 11, 7, 11, 10, 2, 8, 9]
      [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1]
      [0, 2, 1, 3, 1, 2, 4]
      [0, 4, 7, 12, 14, 19, 22]
      6 6 0 4 22 1 = true := by
  decide +kernel

private theorem case_4 :
    Frame 12
      (Fin.lastCases 2 (fun i => bucketDeg 0 6 0 0 i - (if i = (0 : Fin 6) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 4 0 0 2 j - (if j = (4 : Fin 6) then 2 else 0)))
      (Fin.last (0 + 6 + 0 + 0))
      (Fin.last (4 + 0 + 0 + 2))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (0 + 6 + 0 + 0)))
      (Fin.castSucc (⟨4, by omega⟩ : Fin (4 + 0 + 0 + 2))) := by
  have h := frame_of_map (by omega : 6 < 7) (by omega : 6 < 7)
    (by omega : 0 < 7) (by omega : 4 < 7) map_4
  have hd : (fun i : Fin 7 => ([2, 4, 4, 4, 4, 4, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 0 6 0 0 i - (if i = (0 : Fin 6) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 7 => ([3, 3, 3, 3, 4, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 4 0 0 2 j - (if j = (4 : Fin 6) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_4 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 186)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 59586) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 0) (c1 := 6) (c2 := 0)
    (e0 := 4) (e1 := 0) (e2 := 0) (e3 := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 12 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_4


private theorem map_5 :
    checkMap 4 3 3
      [3, 3, 2]
      [1, 5, 2]
      [0, 3, 6]
      [0, 1, 6]
      [6, 7, 3, 2, 5, 4, 0, 1]
      [0, 0, 0, 1, 1, 1, 2, 2]
      [1, 2, 1, 1, 1, 0, 2, 1]
      [0, 0, 2, 4, 3, 0, 1, 1]
      [5, 0, 7, 2, 4, 3, 1, 6]
      [(0, 6), (1, 7), (2, 3), (4, 5)]
      [0, 1, 2, 2, 3, 3, 0, 1]
      [0, 0, 0, 1, 0, 1, 1, 1]
      [0, 1, 1]
      [0, 3, 6]
      2 2 1 0 6 5 = true := by
  decide +kernel

private theorem case_5 :
    Frame 4
      (Fin.lastCases 2 (fun i => bucketDeg 1 0 1 0 i - (if i = (1 : Fin 2) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 1 0 1 0 j - (if j = (0 : Fin 2) then 2 else 0)))
      (Fin.last (1 + 0 + 1 + 0))
      (Fin.last (1 + 0 + 1 + 0))
      (Fin.castSucc (⟨1, by omega⟩ : Fin (1 + 0 + 1 + 0)))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (1 + 0 + 1 + 0))) := by
  have h := frame_of_map (by omega : 2 < 3) (by omega : 2 < 3)
    (by omega : 1 < 3) (by omega : 0 < 3) map_5
  have hd : (fun i : Fin 3 => ([3, 3, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 1 0 1 0 i - (if i = (1 : Fin 2) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 3 => ([1, 5, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 1 0 1 0 j - (if j = (0 : Fin 2) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_5 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 962)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 962) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 1) (c1 := 0) (c2 := 1)
    (e0 := 1) (e1 := 0) (e2 := 1) (e3 := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 4 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_5


private theorem map_6 :
    checkMap 12 7 7
      [3, 2, 4, 4, 4, 5, 2]
      [3, 3, 3, 3, 4, 6, 2]
      [0, 3, 5, 9, 13, 17, 22]
      [0, 3, 6, 9, 12, 16, 22]
      [22, 23, 17, 11, 6, 20, 4, 10, 16, 13, 7, 3, 19, 9, 18, 21, 8, 2, 14, 12, 5, 15, 0, 1]
      [0, 0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6]
      [5, 6, 5, 4, 0, 1, 4, 0, 2, 3, 2, 0, 4, 2, 3, 5, 1, 5, 5, 3, 4, 1, 6, 5]
      [0, 0, 2, 0, 0, 0, 3, 1, 0, 0, 2, 2, 1, 1, 1, 4, 2, 5, 3, 2, 2, 1, 1, 1]
      [4, 7, 11, 5, 21, 16, 8, 13, 10, 9, 14, 19, 3, 12, 20, 6, 0, 23, 2, 18, 15, 17, 1, 22]
      [(0, 22), (1, 23), (2, 17), (3, 11), (4, 6), (5, 20), (7, 10), (8, 16), (9, 13), (12, 19), (14, 18), (15, 21)]
      [0, 1, 2, 3, 4, 5, 4, 6, 7, 8, 6, 3, 9, 8, 10, 11, 7, 2, 10, 9, 5, 11, 0, 1]
      [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]
      [0, 3, 2, 2, 2, 1, 1]
      [0, 3, 5, 12, 14, 17, 22]
      6 6 1 4 22 3 = true := by
  decide +kernel

private theorem case_6 :
    Frame 12
      (Fin.lastCases 2 (fun i => bucketDeg 1 4 1 0 i - (if i = (1 : Fin 6) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 4 0 0 2 j - (if j = (4 : Fin 6) then 2 else 0)))
      (Fin.last (1 + 4 + 1 + 0))
      (Fin.last (4 + 0 + 0 + 2))
      (Fin.castSucc (⟨1, by omega⟩ : Fin (1 + 4 + 1 + 0)))
      (Fin.castSucc (⟨4, by omega⟩ : Fin (4 + 0 + 0 + 2))) := by
  have h := frame_of_map (by omega : 6 < 7) (by omega : 6 < 7)
    (by omega : 1 < 7) (by omega : 4 < 7) map_6
  have hd : (fun i : Fin 7 => ([3, 2, 4, 4, 4, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 1 4 1 0 i - (if i = (1 : Fin 6) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 7 => ([3, 3, 3, 3, 4, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 4 0 0 2 j - (if j = (4 : Fin 6) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_6 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 1086)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 59586) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 1) (c1 := 4) (c2 := 1)
    (e0 := 4) (e1 := 0) (e2 := 0) (e3 := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 12 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_6


private theorem map_7 :
    checkMap 11 7 6
      [3, 3, 3, 3, 3, 5, 2]
      [2, 4, 4, 5, 5, 2]
      [0, 3, 6, 9, 12, 15, 20]
      [0, 2, 6, 10, 15, 20]
      [20, 21, 18, 6, 15, 11, 3, 13, 12, 16, 14, 5, 8, 7, 10, 4, 9, 19, 2, 17, 0, 1]
      [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6]
      [3, 5, 3, 1, 4, 2, 4, 1, 0, 2, 4, 1, 4, 0, 1, 2, 4, 2, 3, 3, 5, 3]
      [0, 0, 2, 0, 0, 0, 4, 1, 0, 1, 2, 3, 3, 1, 2, 3, 1, 2, 4, 3, 1, 1]
      [8, 13, 3, 7, 14, 11, 5, 9, 17, 15, 0, 21, 2, 19, 18, 4, 16, 10, 12, 6, 1, 20]
      [(0, 20), (1, 21), (2, 18), (3, 6), (4, 15), (5, 11), (7, 13), (8, 12), (9, 16), (10, 14), (17, 19)]
      [0, 1, 2, 3, 4, 5, 3, 6, 7, 8, 9, 5, 7, 6, 9, 4, 8, 10, 2, 10, 0, 1]
      [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1]
      [0, 2, 3, 2, 3, 1, 1]
      [0, 4, 6, 9, 14, 18, 20]
      6 5 4 0 20 13 = true := by
  decide +kernel

private theorem case_7 :
    Frame 11
      (Fin.lastCases 2 (fun i => bucketDeg 4 0 2 0 i - (if i = (4 : Fin 6) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 0 3 2 0 j - (if j = (0 : Fin 5) then 2 else 0)))
      (Fin.last (4 + 0 + 2 + 0))
      (Fin.last (0 + 3 + 2 + 0))
      (Fin.castSucc (⟨4, by omega⟩ : Fin (4 + 0 + 2 + 0)))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (0 + 3 + 2 + 0))) := by
  have h := frame_of_map (by omega : 6 < 7) (by omega : 5 < 6)
    (by omega : 4 < 7) (by omega : 0 < 6) map_7
  have hd : (fun i : Fin 7 => ([3, 3, 3, 3, 3, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 4 0 2 0 i - (if i = (4 : Fin 6) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 6 => ([2, 4, 4, 5, 5, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 0 3 2 0 j - (if j = (0 : Fin 5) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_7 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 1926)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 2015) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 4) (c1 := 0) (c2 := 2)
    (e0 := 0) (e1 := 3) (e2 := 2) (e3 := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 11 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_7


private theorem map_8 :
    checkMap 14 9 7
      [3, 3, 3, 3, 3, 3, 3, 5, 2]
      [4, 4, 3, 5, 5, 5, 2]
      [0, 3, 6, 9, 12, 15, 18, 21, 26]
      [0, 4, 8, 11, 16, 21, 26]
      [25, 8, 10, 11, 20, 16, 14, 18, 1, 23, 2, 3, 17, 19, 6, 24, 5, 12, 7, 13, 4, 26, 27, 9, 15, 0, 21, 22]
      [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8]
      [3, 4, 5, 0, 5, 1, 4, 2, 5, 0, 3, 5, 4, 1, 2, 4, 0, 1, 5, 2, 1, 3, 6, 3, 0, 4, 6, 3]
      [0, 0, 0, 0, 2, 0, 1, 0, 4, 1, 4, 1, 2, 2, 2, 3, 3, 1, 3, 1, 3, 1, 0, 3, 2, 4, 1, 2]
      [3, 9, 24, 16, 5, 17, 13, 20, 7, 19, 14, 0, 21, 27, 23, 10, 1, 6, 12, 15, 25, 2, 11, 4, 18, 8, 22, 26]
      [(0, 25), (1, 8), (2, 10), (3, 11), (4, 20), (5, 16), (6, 14), (7, 18), (9, 23), (12, 17), (13, 19), (15, 24), (21, 26), (22, 27)]
      [0, 1, 2, 3, 4, 5, 6, 7, 1, 8, 2, 3, 9, 10, 6, 11, 5, 9, 7, 10, 4, 12, 13, 8, 11, 0, 12, 13]
      [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1]
      [0, 2, 1, 1, 2, 2, 2, 1, 2]
      [0, 3, 8, 10, 14, 15, 18, 25, 26]
      8 6 6 2 26 19 = true := by
  decide +kernel

private theorem case_8 :
    Frame 14
      (Fin.lastCases 2 (fun i => bucketDeg 6 0 2 0 i - (if i = (6 : Fin 8) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 0 2 4 0 j - (if j = (2 : Fin 6) then 2 else 0)))
      (Fin.last (6 + 0 + 2 + 0))
      (Fin.last (0 + 2 + 4 + 0))
      (Fin.castSucc (⟨6, by omega⟩ : Fin (6 + 0 + 2 + 0)))
      (Fin.castSucc (⟨2, by omega⟩ : Fin (0 + 2 + 4 + 0))) := by
  have h := frame_of_map (by omega : 8 < 9) (by omega : 6 < 7)
    (by omega : 6 < 9) (by omega : 2 < 7) map_8
  have hd : (fun i : Fin 9 => ([3, 3, 3, 3, 3, 3, 3, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 6 0 2 0 i - (if i = (6 : Fin 8) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 7 => ([4, 4, 3, 5, 5, 5, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 0 2 4 0 j - (if j = (2 : Fin 6) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_8 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 1928)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 3906) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 6) (c1 := 0) (c2 := 2)
    (e0 := 0) (e1 := 2) (e2 := 4) (e3 := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 14 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_8


private theorem map_9 :
    checkMap 17 11 8
      [3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 2]
      [4, 3, 5, 5, 5, 5, 5, 2]
      [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 32]
      [0, 4, 7, 12, 17, 22, 27, 32]
      [10, 25, 21, 19, 26, 6, 5, 9, 30, 7, 0, 17, 32, 33, 27, 20, 29, 11, 23, 3, 15, 2, 24, 18, 22, 1, 4, 14, 31, 16, 8, 28, 12, 13]
      [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10]
      [2, 3, 1, 4, 0, 3, 4, 3, 5, 5, 3, 2, 6, 7, 6, 2, 4, 5, 2, 0, 4, 2, 1, 0, 0, 1, 3, 6, 6, 5, 4, 5, 7, 6]
      [0, 0, 0, 0, 0, 2, 4, 3, 0, 4, 4, 1, 0, 0, 2, 2, 2, 3, 3, 3, 1, 4, 1, 2, 1, 2, 1, 4, 3, 2, 3, 1, 1, 1]
      [4, 24, 23, 19, 2, 22, 25, 0, 11, 15, 18, 21, 1, 26, 5, 7, 10, 3, 20, 16, 30, 6, 8, 31, 29, 17, 9, 12, 33, 14, 28, 27, 13, 32]
      [(0, 10), (1, 25), (2, 21), (3, 19), (4, 26), (5, 6), (7, 9), (8, 30), (11, 17), (12, 32), (13, 33), (14, 27), (15, 20), (16, 29), (18, 23), (22, 24), (28, 31)]
      [0, 1, 2, 3, 4, 5, 5, 6, 7, 6, 0, 8, 9, 10, 11, 12, 13, 8, 14, 3, 12, 2, 15, 14, 15, 1, 4, 11, 16, 13, 7, 16, 9, 10]
      [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1]
      [0, 2, 2, 1, 4, 2, 2, 1, 1, 3, 5]
      [0, 4, 7, 10, 14, 17, 18, 21, 25, 30, 32]
      10 7 8 1 32 25 = true := by
  decide +kernel

private theorem case_9 :
    Frame 17
      (Fin.lastCases 2 (fun i => bucketDeg 8 0 2 0 i - (if i = (8 : Fin 10) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 0 1 6 0 j - (if j = (1 : Fin 7) then 2 else 0)))
      (Fin.last (8 + 0 + 2 + 0))
      (Fin.last (0 + 1 + 6 + 0))
      (Fin.castSucc (⟨8, by omega⟩ : Fin (8 + 0 + 2 + 0)))
      (Fin.castSucc (⟨1, by omega⟩ : Fin (0 + 1 + 6 + 0))) := by
  have h := frame_of_map (by omega : 10 < 11) (by omega : 7 < 8)
    (by omega : 8 < 11) (by omega : 1 < 8) map_9
  have hd : (fun i : Fin 11 => ([3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 8 0 2 0 i - (if i = (8 : Fin 10) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 8 => ([4, 3, 5, 5, 5, 5, 5, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 0 1 6 0 j - (if j = (1 : Fin 7) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_9 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 1930)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 5797) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 8) (c1 := 0) (c2 := 2)
    (e0 := 0) (e1 := 1) (e2 := 6) (e3 := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 17 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_9


private theorem map_10 :
    checkMap 20 13 9
      [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 2]
      [3, 5, 5, 5, 5, 5, 5, 5, 2]
      [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 38]
      [0, 3, 8, 13, 18, 23, 28, 33, 38]
      [21, 5, 36, 24, 7, 1, 28, 4, 18, 32, 19, 26, 17, 25, 23, 29, 30, 12, 8, 10, 31, 0, 33, 14, 3, 13, 11, 37, 6, 15, 16, 20, 9, 22, 38, 39, 2, 27, 34, 35]
      [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12]
      [1, 2, 3, 2, 4, 3, 5, 3, 4, 6, 0, 4, 7, 6, 2, 7, 5, 6, 5, 4, 0, 2, 1, 7, 4, 2, 6, 7, 3, 5, 6, 5, 0, 7, 1, 8, 1, 3, 8, 1]
      [0, 0, 0, 1, 0, 4, 0, 3, 1, 0, 0, 3, 0, 3, 3, 1, 2, 2, 4, 2, 1, 4, 1, 4, 4, 2, 4, 2, 2, 1, 1, 3, 2, 3, 2, 0, 4, 1, 1, 3]
      [10, 20, 32, 0, 22, 34, 39, 36, 1, 3, 25, 14, 21, 2, 37, 28, 7, 5, 4, 8, 19, 11, 24, 6, 29, 16, 31, 18, 9, 30, 17, 13, 26, 12, 15, 27, 33, 23, 35, 38]
      [(0, 21), (1, 5), (2, 36), (3, 24), (4, 7), (6, 28), (8, 18), (9, 32), (10, 19), (11, 26), (12, 17), (13, 25), (14, 23), (15, 29), (16, 30), (20, 31), (22, 33), (27, 37), (34, 38), (35, 39)]
      [0, 1, 2, 3, 4, 1, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 10, 6, 8, 15, 0, 16, 12, 3, 11, 9, 17, 5, 13, 14, 15, 7, 16, 18, 19, 2, 17, 18, 19]
      [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1]
      [0, 1, 2, 3, 2, 3, 3, 1, 2, 2, 4, 1, 2]
      [0, 5, 7, 11, 14, 17, 18, 21, 24, 27, 30, 36, 38]
      12 8 10 0 38 32 = true := by
  decide +kernel

private theorem case_10 :
    Frame 20
      (Fin.lastCases 2 (fun i => bucketDeg 10 0 2 0 i - (if i = (10 : Fin 12) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 0 0 8 0 j - (if j = (0 : Fin 8) then 2 else 0)))
      (Fin.last (10 + 0 + 2 + 0))
      (Fin.last (0 + 0 + 8 + 0))
      (Fin.castSucc (⟨10, by omega⟩ : Fin (10 + 0 + 2 + 0)))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (0 + 0 + 8 + 0))) := by
  have h := frame_of_map (by omega : 12 < 13) (by omega : 8 < 9)
    (by omega : 10 < 13) (by omega : 0 < 9) map_10
  have hd : (fun i : Fin 13 => ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 10 0 2 0 i - (if i = (10 : Fin 12) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 9 => ([3, 5, 5, 5, 5, 5, 5, 5, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 0 0 8 0 j - (if j = (0 : Fin 8) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_10 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 1932)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 7688) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 10) (c1 := 0) (c2 := 2)
    (e0 := 0) (e1 := 0) (e2 := 8) (e3 := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 20 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_10


private theorem map_11 :
    checkMap 12 7 7
      [3, 3, 2, 4, 5, 5, 2]
      [3, 3, 3, 3, 4, 6, 2]
      [0, 3, 6, 8, 12, 17, 22]
      [0, 3, 6, 9, 12, 16, 22]
      [22, 23, 21, 11, 18, 15, 13, 9, 14, 7, 19, 3, 20, 6, 8, 5, 17, 16, 4, 10, 12, 2, 0, 1]
      [0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6]
      [5, 6, 5, 0, 1, 2, 3, 4, 0, 3, 4, 1, 5, 4, 3, 0, 2, 5, 2, 1, 4, 5, 6, 5]
      [0, 0, 2, 0, 0, 0, 0, 0, 1, 2, 1, 2, 4, 3, 1, 2, 1, 3, 2, 1, 2, 5, 1, 1]
      [3, 8, 15, 4, 19, 11, 5, 16, 18, 6, 14, 9, 7, 10, 20, 13, 0, 23, 2, 17, 12, 21, 1, 22]
      [(0, 22), (1, 23), (2, 21), (3, 11), (4, 18), (5, 15), (6, 13), (7, 9), (8, 14), (10, 19), (12, 20), (16, 17)]
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 7, 9, 3, 10, 6, 8, 5, 11, 11, 4, 9, 10, 2, 0, 1]
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1]
      [0, 2, 3, 2, 2, 1, 1]
      [0, 4, 6, 10, 16, 21, 22]
      6 6 2 4 22 7 = true := by
  decide +kernel

private theorem case_11 :
    Frame 12
      (Fin.lastCases 2 (fun i => bucketDeg 2 2 2 0 i - (if i = (2 : Fin 6) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 4 0 0 2 j - (if j = (4 : Fin 6) then 2 else 0)))
      (Fin.last (2 + 2 + 2 + 0))
      (Fin.last (4 + 0 + 0 + 2))
      (Fin.castSucc (⟨2, by omega⟩ : Fin (2 + 2 + 2 + 0)))
      (Fin.castSucc (⟨4, by omega⟩ : Fin (4 + 0 + 0 + 2))) := by
  have h := frame_of_map (by omega : 6 < 7) (by omega : 6 < 7)
    (by omega : 2 < 7) (by omega : 4 < 7) map_11
  have hd : (fun i : Fin 7 => ([3, 3, 2, 4, 5, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 2 2 2 0 i - (if i = (2 : Fin 6) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 7 => ([3, 3, 3, 3, 4, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 4 0 0 2 j - (if j = (4 : Fin 6) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_11 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 1986)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 59586) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 2) (c1 := 2) (c2 := 2)
    (e0 := 4) (e1 := 0) (e2 := 0) (e3 := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 12 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_11


private theorem map_12 :
    checkMap 13 7 8
      [4, 4, 4, 4, 3, 5, 2]
      [3, 3, 3, 3, 3, 3, 6, 2]
      [0, 4, 8, 12, 16, 19, 24]
      [0, 3, 6, 9, 12, 15, 18, 24]
      [13, 16, 19, 6, 22, 14, 3, 11, 24, 25, 23, 7, 17, 0, 5, 21, 1, 12, 20, 2, 18, 15, 4, 10, 8, 9]
      [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6]
      [0, 1, 5, 6, 2, 3, 0, 6, 6, 7, 6, 2, 4, 1, 0, 3, 5, 1, 4, 6, 5, 4, 3, 2, 7, 6]
      [0, 0, 0, 0, 0, 0, 2, 1, 2, 0, 4, 2, 0, 2, 1, 1, 2, 1, 1, 5, 1, 2, 2, 1, 1, 3]
      [0, 14, 6, 1, 17, 13, 4, 23, 11, 5, 15, 22, 12, 18, 21, 2, 20, 16, 3, 7, 8, 25, 10, 19, 9, 24]
      [(0, 13), (1, 16), (2, 19), (3, 6), (4, 22), (5, 14), (7, 11), (8, 24), (9, 25), (10, 23), (12, 17), (15, 21), (18, 20)]
      [0, 1, 2, 3, 4, 5, 3, 6, 7, 8, 9, 6, 10, 0, 5, 11, 1, 10, 12, 2, 12, 11, 4, 9, 7, 8]
      [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1]
      [0, 1, 2, 1, 1, 1, 3]
      [0, 6, 10, 13, 16, 19, 24]
      6 7 4 5 24 16 = true := by
  decide +kernel

private theorem case_12 :
    Frame 13
      (Fin.lastCases 2 (fun i => bucketDeg 0 4 2 0 i - (if i = (4 : Fin 6) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 5 0 1 1 j - (if j = (5 : Fin 7) then 2 else 0)))
      (Fin.last (0 + 4 + 2 + 0))
      (Fin.last (5 + 0 + 1 + 1))
      (Fin.castSucc (⟨4, by omega⟩ : Fin (0 + 4 + 2 + 0)))
      (Fin.castSucc (⟨5, by omega⟩ : Fin (5 + 0 + 1 + 1))) := by
  have h := frame_of_map (by omega : 6 < 7) (by omega : 7 < 8)
    (by omega : 4 < 7) (by omega : 5 < 8) map_12
  have hd : (fun i : Fin 7 => ([4, 4, 4, 4, 3, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 0 4 2 0 i - (if i = (4 : Fin 6) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 8 => ([3, 3, 3, 3, 3, 3, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 5 0 1 1 j - (if j = (5 : Fin 7) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_12 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 2046)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 30757) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 0) (c1 := 4) (c2 := 2)
    (e0 := 5) (e1 := 0) (e2 := 1) (e3 := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 13 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_12


private theorem map_13 :
    checkMap 15 8 9
      [4, 4, 4, 4, 4, 3, 5, 2]
      [3, 3, 3, 3, 3, 3, 4, 6, 2]
      [0, 4, 8, 12, 16, 20, 23, 28]
      [0, 3, 6, 9, 12, 15, 18, 22, 28]
      [20, 7, 18, 11, 22, 12, 25, 1, 17, 13, 21, 3, 5, 9, 16, 26, 14, 8, 2, 27, 0, 10, 4, 28, 29, 6, 15, 19, 23, 24]
      [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7]
      [0, 1, 7, 2, 1, 6, 3, 7, 2, 4, 6, 0, 3, 6, 4, 5, 5, 4, 2, 7, 1, 0, 6, 7, 8, 7, 3, 5, 8, 7]
      [0, 0, 0, 0, 1, 0, 0, 5, 1, 0, 2, 2, 2, 1, 1, 0, 2, 2, 2, 1, 2, 1, 3, 2, 0, 4, 1, 1, 1, 3]
      [0, 21, 11, 1, 4, 20, 3, 8, 18, 6, 26, 12, 9, 14, 17, 15, 27, 16, 5, 13, 10, 22, 2, 19, 23, 29, 25, 7, 24, 28]
      [(0, 20), (1, 7), (2, 18), (3, 11), (4, 22), (5, 12), (6, 25), (8, 17), (9, 13), (10, 21), (14, 16), (15, 26), (19, 27), (23, 28), (24, 29)]
      [0, 1, 2, 3, 4, 5, 6, 1, 7, 8, 9, 3, 5, 8, 10, 11, 10, 7, 2, 12, 0, 9, 4, 13, 14, 6, 11, 12, 13, 14]
      [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1]
      [0, 1, 1, 2, 1, 1, 2, 3]
      [0, 7, 11, 12, 18, 20, 25, 28]
      7 8 5 6 28 22 = true := by
  decide +kernel

private theorem case_13 :
    Frame 15
      (Fin.lastCases 2 (fun i => bucketDeg 0 5 2 0 i - (if i = (5 : Fin 7) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 6 0 0 2 j - (if j = (6 : Fin 8) then 2 else 0)))
      (Fin.last (0 + 5 + 2 + 0))
      (Fin.last (6 + 0 + 0 + 2))
      (Fin.castSucc (⟨5, by omega⟩ : Fin (0 + 5 + 2 + 0)))
      (Fin.castSucc (⟨6, by omega⟩ : Fin (6 + 0 + 0 + 2))) := by
  have h := frame_of_map (by omega : 7 < 8) (by omega : 8 < 9)
    (by omega : 5 < 8) (by omega : 6 < 9) map_13
  have hd : (fun i : Fin 8 => ([4, 4, 4, 4, 4, 3, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 0 5 2 0 i - (if i = (5 : Fin 7) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 9 => ([3, 3, 3, 3, 3, 3, 4, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 6 0 0 2 j - (if j = (6 : Fin 8) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_13 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 2077)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 59588) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 0) (c1 := 5) (c2 := 2)
    (e0 := 6) (e1 := 0) (e2 := 0) (e3 := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 15 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_13


private theorem map_14 :
    checkMap 15 8 9
      [3, 2, 4, 4, 5, 5, 5, 2]
      [3, 3, 3, 3, 3, 3, 4, 6, 2]
      [0, 3, 5, 9, 13, 18, 23, 28]
      [0, 3, 6, 9, 12, 15, 18, 22, 28]
      [22, 23, 9, 5, 14, 3, 11, 26, 15, 2, 27, 6, 13, 12, 4, 8, 25, 20, 28, 29, 17, 24, 0, 1, 21, 16, 7, 10, 18, 19]
      [0, 0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7]
      [7, 0, 1, 6, 2, 2, 6, 3, 4, 7, 1, 3, 6, 7, 6, 2, 4, 5, 7, 8, 7, 5, 0, 1, 0, 5, 4, 3, 8, 7]
      [0, 0, 0, 0, 0, 2, 1, 0, 0, 5, 1, 2, 2, 4, 3, 1, 1, 0, 1, 0, 3, 1, 2, 2, 1, 2, 2, 1, 1, 2]
      [1, 24, 22, 2, 10, 23, 4, 15, 5, 7, 27, 11, 8, 16, 26, 17, 21, 25, 3, 6, 12, 14, 0, 18, 29, 20, 13, 9, 19, 28]
      [(0, 22), (1, 23), (2, 9), (3, 5), (4, 14), (6, 11), (7, 26), (8, 15), (10, 27), (12, 13), (16, 25), (17, 20), (18, 28), (19, 29), (21, 24)]
      [0, 1, 2, 3, 4, 3, 5, 6, 7, 2, 8, 5, 9, 9, 4, 7, 10, 11, 12, 13, 11, 14, 0, 1, 14, 10, 6, 8, 12, 13]
      [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]
      [0, 3, 2, 1, 2, 1, 1, 2]
      [0, 4, 7, 9, 17, 22, 23, 28]
      7 8 1 6 28 3 = true := by
  decide +kernel

private theorem case_14 :
    Frame 15
      (Fin.lastCases 2 (fun i => bucketDeg 1 3 3 0 i - (if i = (1 : Fin 7) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 6 0 0 2 j - (if j = (6 : Fin 8) then 2 else 0)))
      (Fin.last (1 + 3 + 3 + 0))
      (Fin.last (6 + 0 + 0 + 2))
      (Fin.castSucc (⟨1, by omega⟩ : Fin (1 + 3 + 3 + 0)))
      (Fin.castSucc (⟨6, by omega⟩ : Fin (6 + 0 + 0 + 2))) := by
  have h := frame_of_map (by omega : 7 < 8) (by omega : 8 < 9)
    (by omega : 1 < 8) (by omega : 6 < 9) map_14
  have hd : (fun i : Fin 8 => ([3, 2, 4, 4, 5, 5, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 1 3 3 0 i - (if i = (1 : Fin 7) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 9 => ([3, 3, 3, 3, 3, 3, 4, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 6 0 0 2 j - (if j = (6 : Fin 8) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_14 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 2977)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 59588) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 1) (c1 := 3) (c2 := 3)
    (e0 := 6) (e1 := 0) (e2 := 0) (e3 := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 15 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_14


private theorem map_15 :
    checkMap 16 8 10
      [4, 4, 4, 3, 5, 5, 5, 2]
      [3, 3, 3, 3, 3, 3, 3, 3, 6, 2]
      [0, 4, 8, 12, 15, 20, 25, 30]
      [0, 3, 6, 9, 12, 15, 18, 21, 24, 30]
      [30, 31, 9, 18, 16, 29, 14, 21, 19, 2, 24, 26, 28, 22, 6, 25, 4, 20, 3, 8, 17, 7, 13, 27, 10, 15, 11, 23, 12, 5, 0, 1]
      [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7]
      [8, 9, 8, 0, 1, 2, 7, 3, 4, 0, 8, 5, 7, 6, 3, 4, 2, 1, 8, 0, 8, 1, 3, 6, 5, 2, 4, 5, 6, 7, 9, 8]
      [0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 3, 0, 1, 0, 2, 1, 2, 1, 5, 1, 4, 2, 1, 1, 2, 1, 2, 1, 2, 2, 1, 1]
      [3, 19, 9, 4, 17, 21, 5, 25, 16, 7, 22, 14, 8, 15, 26, 11, 27, 24, 13, 23, 28, 6, 12, 29, 0, 31, 2, 10, 20, 18, 1, 30]
      [(0, 30), (1, 31), (2, 9), (3, 18), (4, 16), (5, 29), (6, 14), (7, 21), (8, 19), (10, 24), (11, 26), (12, 28), (13, 22), (15, 25), (17, 20), (23, 27)]
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 2, 9, 10, 11, 12, 6, 13, 4, 14, 3, 8, 14, 7, 12, 15, 9, 13, 10, 15, 11, 5, 0, 1]
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]
      [0, 2, 1, 3, 1, 2, 2, 1]
      [0, 4, 9, 13, 18, 24, 26, 30]
      7 9 3 7 30 12 = true := by
  decide +kernel

private theorem case_15 :
    Frame 16
      (Fin.lastCases 2 (fun i => bucketDeg 0 3 4 0 i - (if i = (3 : Fin 7) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 7 0 1 1 j - (if j = (7 : Fin 9) then 2 else 0)))
      (Fin.last (0 + 3 + 4 + 0))
      (Fin.last (7 + 0 + 1 + 1))
      (Fin.castSucc (⟨3, by omega⟩ : Fin (0 + 3 + 4 + 0)))
      (Fin.castSucc (⟨7, by omega⟩ : Fin (7 + 0 + 1 + 1))) := by
  have h := frame_of_map (by omega : 7 < 8) (by omega : 9 < 10)
    (by omega : 3 < 8) (by omega : 7 < 10) map_15
  have hd : (fun i : Fin 8 => ([4, 4, 4, 3, 5, 5, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 0 3 4 0 i - (if i = (3 : Fin 7) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 10 => ([3, 3, 3, 3, 3, 3, 3, 3, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 7 0 1 1 j - (if j = (7 : Fin 9) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_15 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 3937)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 30759) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 0) (c1 := 3) (c2 := 4)
    (e0 := 7) (e1 := 0) (e2 := 1) (e3 := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 16 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_15


private theorem map_16 :
    checkMap 18 9 11
      [4, 4, 4, 4, 3, 5, 5, 5, 2]
      [3, 3, 3, 3, 3, 3, 3, 3, 4, 6, 2]
      [0, 4, 8, 12, 16, 19, 24, 29, 34]
      [0, 3, 6, 9, 12, 15, 18, 21, 24, 28, 34]
      [31, 17, 5, 21, 22, 2, 16, 9, 23, 7, 29, 15, 33, 19, 27, 11, 6, 1, 30, 13, 32, 3, 4, 8, 34, 35, 28, 14, 26, 10, 18, 0, 20, 12, 24, 25]
      [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8]
      [0, 1, 2, 3, 4, 3, 2, 8, 9, 4, 8, 5, 5, 6, 9, 9, 8, 2, 1, 9, 6, 0, 3, 4, 7, 10, 7, 9, 9, 5, 8, 1, 0, 6, 10, 7]
      [0, 0, 0, 0, 0, 2, 1, 0, 0, 2, 1, 0, 1, 0, 2, 5, 3, 2, 1, 1, 1, 2, 1, 1, 0, 0, 2, 4, 3, 2, 2, 2, 1, 2, 1, 1]
      [0, 32, 21, 1, 18, 31, 2, 6, 17, 3, 22, 5, 4, 23, 9, 11, 12, 29, 13, 20, 33, 24, 35, 26, 7, 10, 30, 16, 8, 19, 14, 28, 27, 15, 25, 34]
      [(0, 31), (1, 17), (2, 5), (3, 21), (4, 22), (6, 16), (7, 9), (8, 23), (10, 29), (11, 15), (12, 33), (13, 19), (14, 27), (18, 30), (20, 32), (24, 34), (25, 35), (26, 28)]
      [0, 1, 2, 3, 4, 2, 5, 6, 7, 6, 8, 9, 10, 11, 12, 9, 5, 1, 13, 11, 14, 3, 4, 7, 15, 16, 17, 12, 17, 8, 13, 0, 14, 10, 15, 16]
      [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]
      [0, 1, 2, 2, 1, 1, 3, 1, 4]
      [0, 5, 10, 12, 17, 21, 27, 31, 34]
      8 10 4 8 34 16 = true := by
  decide +kernel

private theorem case_16 :
    Frame 18
      (Fin.lastCases 2 (fun i => bucketDeg 0 4 4 0 i - (if i = (4 : Fin 8) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 8 0 0 2 j - (if j = (8 : Fin 10) then 2 else 0)))
      (Fin.last (0 + 4 + 4 + 0))
      (Fin.last (8 + 0 + 0 + 2))
      (Fin.castSucc (⟨4, by omega⟩ : Fin (0 + 4 + 4 + 0)))
      (Fin.castSucc (⟨8, by omega⟩ : Fin (8 + 0 + 0 + 2))) := by
  have h := frame_of_map (by omega : 8 < 9) (by omega : 10 < 11)
    (by omega : 4 < 9) (by omega : 8 < 11) map_16
  have hd : (fun i : Fin 9 => ([4, 4, 4, 4, 3, 5, 5, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 0 4 4 0 i - (if i = (4 : Fin 8) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 11 => ([3, 3, 3, 3, 3, 3, 3, 3, 4, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 8 0 0 2 j - (if j = (8 : Fin 10) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_16 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 3968)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 59590) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 0) (c1 := 4) (c2 := 4)
    (e0 := 8) (e1 := 0) (e2 := 0) (e3 := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 18 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_16


private theorem map_17 :
    checkMap 18 9 11
      [3, 4, 4, 3, 5, 5, 5, 5, 2]
      [3, 3, 3, 3, 3, 3, 3, 3, 4, 6, 2]
      [0, 3, 7, 11, 14, 19, 24, 29, 34]
      [0, 3, 6, 9, 12, 15, 18, 21, 24, 28, 34]
      [19, 4, 17, 18, 1, 23, 30, 33, 27, 11, 15, 9, 32, 21, 29, 10, 20, 2, 3, 0, 16, 13, 31, 5, 34, 35, 28, 8, 26, 14, 6, 22, 12, 7, 24, 25]
      [0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8]
      [0, 1, 2, 3, 2, 1, 4, 5, 9, 9, 8, 8, 9, 6, 3, 5, 8, 0, 2, 1, 0, 8, 6, 4, 7, 10, 7, 9, 9, 5, 3, 4, 6, 9, 10, 7]
      [0, 0, 0, 0, 2, 1, 0, 0, 0, 3, 0, 3, 4, 0, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 0, 0, 2, 2, 1, 1, 2, 1, 2, 5, 1, 1]
      [0, 20, 17, 1, 5, 19, 2, 18, 4, 3, 14, 30, 6, 31, 23, 7, 29, 15, 13, 22, 32, 24, 35, 26, 10, 16, 21, 11, 8, 28, 27, 9, 12, 33, 25, 34]
      [(0, 19), (1, 4), (2, 17), (3, 18), (5, 23), (6, 30), (7, 33), (8, 27), (9, 11), (10, 15), (12, 32), (13, 21), (14, 29), (16, 20), (22, 31), (24, 34), (25, 35), (26, 28)]
      [0, 1, 2, 3, 1, 4, 5, 6, 7, 8, 9, 8, 10, 11, 12, 9, 13, 2, 3, 0, 13, 11, 14, 4, 15, 16, 17, 7, 17, 12, 5, 14, 10, 6, 15, 16]
      [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]
      [0, 1, 2, 2, 1, 1, 3, 2, 4]
      [0, 4, 10, 13, 17, 19, 27, 31, 34]
      8 10 3 8 34 11 = true := by
  decide +kernel

private theorem case_17 :
    Frame 18
      (Fin.lastCases 2 (fun i => bucketDeg 1 2 5 0 i - (if i = (3 : Fin 8) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 8 0 0 2 j - (if j = (8 : Fin 10) then 2 else 0)))
      (Fin.last (1 + 2 + 5 + 0))
      (Fin.last (8 + 0 + 0 + 2))
      (Fin.castSucc (⟨3, by omega⟩ : Fin (1 + 2 + 5 + 0)))
      (Fin.castSucc (⟨8, by omega⟩ : Fin (8 + 0 + 0 + 2))) := by
  have h := frame_of_map (by omega : 8 < 9) (by omega : 10 < 11)
    (by omega : 3 < 9) (by omega : 8 < 11) map_17
  have hd : (fun i : Fin 9 => ([3, 4, 4, 3, 5, 5, 5, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 1 2 5 0 i - (if i = (3 : Fin 8) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 11 => ([3, 3, 3, 3, 3, 3, 3, 3, 4, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 8 0 0 2 j - (if j = (8 : Fin 10) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_17 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 4868)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 59590) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 1) (c1 := 2) (c2 := 5)
    (e0 := 8) (e1 := 0) (e2 := 0) (e3 := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 18 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_17


private theorem map_18 :
    checkMap 18 9 11
      [3, 3, 3, 5, 5, 5, 5, 5, 2]
      [3, 3, 3, 3, 3, 3, 3, 3, 4, 6, 2]
      [0, 3, 6, 9, 14, 19, 24, 29, 34]
      [0, 3, 6, 9, 12, 15, 18, 21, 24, 28, 34]
      [17, 24, 30, 8, 19, 26, 15, 20, 3, 34, 35, 14, 33, 21, 11, 6, 25, 0, 29, 4, 7, 13, 32, 27, 1, 16, 5, 23, 31, 18, 2, 28, 22, 12, 9, 10]
      [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8]
      [0, 1, 2, 8, 3, 4, 8, 9, 3, 9, 10, 9, 5, 6, 5, 9, 8, 1, 0, 4, 3, 9, 6, 7, 2, 1, 8, 4, 7, 5, 0, 2, 7, 6, 10, 9]
      [0, 0, 0, 0, 0, 0, 1, 0, 2, 2, 0, 4, 0, 0, 2, 5, 2, 2, 1, 2, 1, 1, 1, 0, 2, 1, 3, 1, 1, 1, 2, 1, 2, 2, 1, 3]
      [0, 18, 30, 1, 25, 17, 2, 31, 24, 4, 20, 8, 5, 27, 19, 12, 29, 14, 13, 22, 33, 23, 28, 32, 3, 6, 16, 26, 7, 21, 9, 35, 11, 15, 10, 34]
      [(0, 17), (1, 24), (2, 30), (3, 8), (4, 19), (5, 26), (6, 15), (7, 20), (9, 34), (10, 35), (11, 14), (12, 33), (13, 21), (16, 25), (18, 29), (22, 32), (23, 27), (28, 31)]
      [0, 1, 2, 3, 4, 5, 6, 7, 3, 8, 9, 10, 11, 12, 10, 6, 13, 0, 14, 4, 7, 12, 15, 16, 1, 13, 5, 16, 17, 14, 2, 17, 15, 11, 8, 9]
      [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1]
      [0, 2, 2, 2, 1, 2, 1, 1, 3]
      [0, 5, 6, 11, 17, 23, 24, 30, 34]
      8 10 2 8 34 6 = true := by
  decide +kernel

private theorem case_18 :
    Frame 18
      (Fin.lastCases 2 (fun i => bucketDeg 2 0 6 0 i - (if i = (2 : Fin 8) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 8 0 0 2 j - (if j = (8 : Fin 10) then 2 else 0)))
      (Fin.last (2 + 0 + 6 + 0))
      (Fin.last (8 + 0 + 0 + 2))
      (Fin.castSucc (⟨2, by omega⟩ : Fin (2 + 0 + 6 + 0)))
      (Fin.castSucc (⟨8, by omega⟩ : Fin (8 + 0 + 0 + 2))) := by
  have h := frame_of_map (by omega : 8 < 9) (by omega : 10 < 11)
    (by omega : 2 < 9) (by omega : 8 < 11) map_18
  have hd : (fun i : Fin 9 => ([3, 3, 3, 5, 5, 5, 5, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 2 0 6 0 i - (if i = (2 : Fin 8) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 11 => ([3, 3, 3, 3, 3, 3, 3, 3, 4, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 8 0 0 2 j - (if j = (8 : Fin 10) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_18 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 5768)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 59590) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 2) (c1 := 0) (c2 := 6)
    (e0 := 8) (e1 := 0) (e2 := 0) (e3 := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 18 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_18


private theorem map_19 :
    checkMap 19 9 12
      [2, 4, 5, 5, 5, 5, 5, 5, 2]
      [3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 4, 2]
      [0, 2, 6, 11, 16, 21, 26, 31, 36]
      [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 32, 36]
      [23, 35, 24, 34, 9, 29, 11, 18, 30, 4, 33, 6, 32, 21, 27, 19, 36, 37, 7, 15, 26, 13, 31, 0, 2, 28, 20, 14, 25, 5, 8, 22, 12, 10, 3, 1, 16, 17]
      [0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8]
      [10, 0, 1, 10, 2, 3, 4, 5, 9, 3, 2, 5, 4, 6, 7, 8, 9, 11, 9, 5, 8, 7, 6, 0, 10, 1, 9, 8, 7, 1, 3, 0, 6, 4, 2, 10, 11, 9]
      [0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 2, 1, 0, 0, 0, 2, 0, 4, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 2, 2, 2, 3, 1, 3]
      [1, 31, 23, 2, 25, 29, 4, 10, 34, 5, 30, 9, 6, 12, 33, 7, 19, 11, 13, 22, 32, 14, 28, 21, 15, 20, 27, 8, 26, 16, 37, 18, 0, 24, 3, 35, 17, 36]
      [(0, 23), (1, 35), (2, 24), (3, 34), (4, 9), (5, 29), (6, 11), (7, 18), (8, 30), (10, 33), (12, 32), (13, 21), (14, 27), (15, 19), (16, 36), (17, 37), (20, 26), (22, 31), (25, 28)]
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 4, 9, 6, 10, 11, 12, 13, 14, 15, 7, 13, 16, 11, 17, 0, 2, 18, 16, 12, 18, 5, 8, 17, 10, 9, 3, 1, 14, 15]
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
      [0, 2, 2, 2, 3, 1, 2, 1, 4]
      [0, 2, 10, 13, 19, 23, 28, 35, 36]
      8 11 0 10 36 0 = true := by
  decide +kernel

private theorem case_19 :
    Frame 19
      (Fin.lastCases 2 (fun i => bucketDeg 0 2 6 0 i - (if i = (0 : Fin 8) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 9 0 1 1 j - (if j = (10 : Fin 11) then 2 else 0)))
      (Fin.last (0 + 2 + 6 + 0))
      (Fin.last (9 + 0 + 1 + 1))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (0 + 2 + 6 + 0)))
      (Fin.castSucc (⟨10, by omega⟩ : Fin (9 + 0 + 1 + 1))) := by
  have h := frame_of_map (by omega : 8 < 9) (by omega : 11 < 12)
    (by omega : 0 < 9) (by omega : 10 < 12) map_19
  have hd : (fun i : Fin 9 => ([2, 4, 5, 5, 5, 5, 5, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 0 2 6 0 i - (if i = (0 : Fin 8) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 12 => ([3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 4, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 9 0 1 1 j - (if j = (10 : Fin 11) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_19 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 5828)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 30761) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 0) (c1 := 2) (c2 := 6)
    (e0 := 9) (e1 := 0) (e2 := 1) (e3 := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 19 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_19


private theorem map_20 :
    checkMap 22 10 14
      [4, 3, 5, 5, 5, 5, 5, 5, 5, 2]
      [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6, 2]
      [0, 4, 7, 12, 17, 22, 27, 32, 37, 42]
      [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 42]
      [25, 21, 32, 10, 31, 39, 12, 14, 37, 26, 3, 36, 6, 38, 7, 35, 27, 24, 41, 29, 33, 1, 42, 43, 17, 0, 9, 16, 34, 19, 40, 4, 2, 20, 28, 15, 11, 8, 13, 5, 30, 18, 22, 23]
      [0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9]
      [0, 1, 2, 3, 11, 4, 5, 6, 7, 12, 0, 3, 11, 5, 7, 6, 8, 1, 12, 9, 10, 2, 12, 13, 12, 1, 0, 11, 8, 10, 9, 4, 3, 2, 10, 8, 6, 12, 7, 5, 4, 9, 13, 12]
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 2, 1, 0, 1, 4, 0, 0, 2, 1, 0, 3, 2, 1, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2, 5, 1, 2, 1, 2, 1, 2]
      [0, 26, 10, 1, 17, 25, 2, 33, 21, 3, 11, 32, 5, 40, 31, 6, 13, 39, 7, 15, 36, 8, 38, 14, 16, 28, 35, 19, 30, 41, 20, 34, 29, 4, 27, 12, 9, 22, 43, 24, 18, 37, 23, 42]
      [(0, 25), (1, 21), (2, 32), (3, 10), (4, 31), (5, 39), (6, 12), (7, 14), (8, 37), (9, 26), (11, 36), (13, 38), (15, 35), (16, 27), (17, 24), (18, 41), (19, 29), (20, 33), (22, 42), (23, 43), (28, 34), (30, 40)]
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 3, 10, 6, 11, 7, 12, 13, 14, 15, 16, 17, 1, 18, 19, 14, 0, 9, 13, 20, 16, 21, 4, 2, 17, 20, 12, 10, 8, 11, 5, 21, 15, 18, 19]
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
      [0, 3, 1, 2, 1, 1, 2, 1, 2, 2]
      [0, 5, 10, 15, 21, 25, 29, 32, 41, 42]
      9 13 1 11 42 4 = true := by
  decide +kernel

private theorem case_20 :
    Frame 22
      (Fin.lastCases 2 (fun i => bucketDeg 0 1 8 0 i - (if i = (1 : Fin 9) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 11 0 1 1 j - (if j = (11 : Fin 13) then 2 else 0)))
      (Fin.last (0 + 1 + 8 + 0))
      (Fin.last (11 + 0 + 1 + 1))
      (Fin.castSucc (⟨1, by omega⟩ : Fin (0 + 1 + 8 + 0)))
      (Fin.castSucc (⟨11, by omega⟩ : Fin (11 + 0 + 1 + 1))) := by
  have h := frame_of_map (by omega : 9 < 10) (by omega : 13 < 14)
    (by omega : 1 < 10) (by omega : 11 < 14) map_20
  have hd : (fun i : Fin 10 => ([4, 3, 5, 5, 5, 5, 5, 5, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 0 1 8 0 i - (if i = (1 : Fin 9) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 14 => ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 11 0 1 1 j - (if j = (11 : Fin 13) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_20 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 7719)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 30763) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 0) (c1 := 1) (c2 := 8)
    (e0 := 11) (e1 := 0) (e2 := 1) (e3 := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 22 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_20


private theorem map_21 :
    checkMap 24 11 15
      [4, 4, 3, 5, 5, 5, 5, 5, 5, 5, 2]
      [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 6, 2]
      [0, 4, 8, 11, 16, 21, 26, 31, 36, 41, 46]
      [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 40, 46]
      [22, 19, 13, 29, 27, 34, 43, 24, 42, 16, 25, 32, 38, 2, 18, 45, 9, 41, 14, 1, 21, 20, 0, 28, 7, 10, 35, 4, 23, 3, 40, 39, 11, 44, 5, 26, 46, 47, 12, 31, 30, 17, 8, 6, 33, 15, 36, 37]
      [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10]
      [0, 1, 2, 13, 3, 4, 5, 12, 12, 6, 7, 8, 9, 13, 2, 10, 7, 6, 10, 2, 1, 7, 1, 0, 3, 12, 11, 4, 3, 0, 13, 11, 9, 8, 5, 4, 13, 14, 13, 9, 11, 10, 6, 12, 5, 8, 14, 13]
      [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 5, 1, 0, 2, 1, 2, 2, 1, 1, 2, 1, 2, 1, 0, 2, 1, 2, 1, 1, 2, 1, 2, 1, 2, 0, 4, 1, 2, 1, 2, 3, 1, 2, 1, 3]
      [0, 23, 29, 1, 20, 22, 2, 14, 19, 4, 28, 24, 5, 35, 27, 6, 44, 34, 9, 17, 42, 10, 21, 16, 11, 33, 45, 12, 39, 32, 15, 41, 18, 26, 31, 40, 7, 25, 8, 43, 3, 30, 36, 47, 38, 13, 37, 46]
      [(0, 22), (1, 19), (2, 13), (3, 29), (4, 27), (5, 34), (6, 43), (7, 24), (8, 42), (9, 16), (10, 25), (11, 32), (12, 38), (14, 18), (15, 45), (17, 41), (20, 21), (23, 28), (26, 35), (30, 40), (31, 39), (33, 44), (36, 46), (37, 47)]
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 2, 13, 14, 9, 15, 13, 1, 16, 16, 0, 17, 7, 10, 18, 4, 17, 3, 19, 20, 11, 21, 5, 18, 22, 23, 12, 20, 19, 15, 8, 6, 21, 14, 22, 23]
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
      [0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 3]
      [0, 7, 10, 13, 19, 22, 29, 32, 38, 41, 46]
      10 14 2 12 46 8 = true := by
  decide +kernel

private theorem case_21 :
    Frame 24
      (Fin.lastCases 2 (fun i => bucketDeg 0 2 8 0 i - (if i = (2 : Fin 10) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 12 0 0 2 j - (if j = (12 : Fin 14) then 2 else 0)))
      (Fin.last (0 + 2 + 8 + 0))
      (Fin.last (12 + 0 + 0 + 2))
      (Fin.castSucc (⟨2, by omega⟩ : Fin (0 + 2 + 8 + 0)))
      (Fin.castSucc (⟨12, by omega⟩ : Fin (12 + 0 + 0 + 2))) := by
  have h := frame_of_map (by omega : 10 < 11) (by omega : 14 < 15)
    (by omega : 2 < 11) (by omega : 12 < 15) map_21
  have hd : (fun i : Fin 11 => ([4, 4, 3, 5, 5, 5, 5, 5, 5, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 0 2 8 0 i - (if i = (2 : Fin 10) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 15 => ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 12 0 0 2 j - (if j = (12 : Fin 14) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_21 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 7750)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 59594) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 0) (c1 := 2) (c2 := 8)
    (e0 := 12) (e1 := 0) (e2 := 0) (e3 := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 24 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_21


private theorem map_22 :
    checkMap 30 13 19
      [3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2]
      [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 6, 2]
      [0, 3, 8, 13, 18, 23, 28, 33, 38, 43, 48, 53, 58]
      [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45, 48, 52, 58]
      [40, 11, 19, 48, 14, 33, 12, 39, 37, 43, 20, 1, 6, 34, 4, 52, 53, 31, 41, 2, 10, 47, 25, 50, 42, 22, 46, 55, 58, 59, 32, 17, 30, 5, 13, 57, 44, 8, 49, 7, 0, 18, 24, 9, 36, 56, 26, 21, 3, 38, 23, 54, 15, 16, 51, 27, 45, 35, 28, 29]
      [0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12]
      [0, 16, 1, 2, 3, 4, 5, 16, 5, 6, 7, 1, 16, 17, 4, 3, 8, 17, 9, 0, 1, 7, 10, 11, 12, 9, 10, 13, 14, 18, 14, 17, 17, 5, 4, 17, 15, 6, 12, 2, 16, 0, 9, 7, 6, 15, 13, 10, 3, 2, 12, 11, 8, 17, 8, 11, 13, 15, 18, 14]
      [0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 2, 1, 0, 2, 1, 0, 3, 0, 2, 1, 1, 0, 0, 0, 2, 1, 0, 0, 0, 2, 5, 4, 2, 1, 1, 0, 2, 1, 2, 3, 1, 1, 2, 1, 1, 2, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 1]
      [0, 41, 19, 2, 20, 11, 3, 49, 39, 4, 15, 48, 5, 34, 14, 6, 8, 33, 9, 44, 37, 10, 21, 43, 16, 54, 52, 18, 42, 25, 22, 26, 47, 23, 51, 55, 24, 38, 50, 27, 56, 46, 28, 59, 30, 36, 45, 57, 1, 12, 7, 40, 13, 35, 53, 17, 32, 31, 29, 58]
      [(0, 40), (1, 11), (2, 19), (3, 48), (4, 14), (5, 33), (6, 12), (7, 39), (8, 37), (9, 43), (10, 20), (13, 34), (15, 52), (16, 53), (17, 31), (18, 41), (21, 47), (22, 25), (23, 50), (24, 42), (26, 46), (27, 55), (28, 58), (29, 59), (30, 32), (35, 57), (36, 44), (38, 49), (45, 56), (51, 54)]
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 6, 11, 4, 12, 13, 14, 15, 2, 10, 16, 17, 18, 19, 17, 20, 21, 22, 23, 24, 14, 24, 5, 11, 25, 26, 8, 27, 7, 0, 15, 19, 9, 26, 28, 20, 16, 3, 27, 18, 29, 12, 13, 29, 21, 28, 25, 22, 23]
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]
      [0, 2, 1, 3, 1, 2, 4, 2, 1, 2, 2, 3, 5]
      [0, 7, 11, 15, 19, 24, 31, 37, 40, 43, 49, 54, 58]
      12 18 0 16 58 1 = true := by
  decide +kernel

private theorem case_22 :
    Frame 30
      (Fin.lastCases 2 (fun i => bucketDeg 0 0 12 0 i - (if i = (0 : Fin 12) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 16 0 0 2 j - (if j = (16 : Fin 18) then 2 else 0)))
      (Fin.last (0 + 0 + 12 + 0))
      (Fin.last (16 + 0 + 0 + 2))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (0 + 0 + 12 + 0)))
      (Fin.castSucc (⟨16, by omega⟩ : Fin (16 + 0 + 0 + 2))) := by
  have h := frame_of_map (by omega : 12 < 13) (by omega : 18 < 19)
    (by omega : 0 < 13) (by omega : 16 < 19) map_22
  have hd : (fun i : Fin 13 => ([3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 0 0 12 0 i - (if i = (0 : Fin 12) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 19 => ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 16 0 0 2 j - (if j = (16 : Fin 18) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_22 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 11532)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 59598) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 0) (c1 := 0) (c2 := 12)
    (e0 := 16) (e1 := 0) (e2 := 0) (e3 := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 30 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_22


end OMA.H4Proof

private theorem prev_H4_solution : OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H2_R1.H4 := by
  intro n m e d t x y S T hx hy he he2 hS hT ⟨hsd, hst, hmem⟩
  dsimp only at hmem
  set p := ∑ i ∈ S, 31 ^ (d i - 3)
  set q := ∑ j ∈ T, 31 ^ (t j - 3)
  have hpair : ∀ P Q : ℕ, (min p q, max p q) = (P, Q) → (p = P ∧ q = Q) ∨ (p = Q ∧ q = P) := by
    intro P Q h
    have hm1 : min p q = P := congrArg Prod.fst h
    have hm2 : max p q = Q := congrArg Prod.snd h
    by_cases hle : p ≤ q
    · exact Or.inl ⟨by simpa [Nat.min_eq_left hle] using hm1, by simpa [Nat.max_eq_right hle] using hm2⟩
    · have hle' : q ≤ p := by omega
      exact Or.inr ⟨by simpa [Nat.max_eq_left hle'] using hm2, by simpa [Nat.min_eq_right hle'] using hm1⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | hmem
  · rcases hpair 2 29791 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_0 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_0 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 31 31 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    all_goals
      have hShi := OMA.H4Proof.le_six_of_sig hp (by norm_num)
      have hThi := OMA.H4Proof.le_six_of_sig hq (by norm_num)
      obtain ⟨hSc, hSd, hSp⟩ := OMA.H4Proof.sum_partition_3456 S d hS hShi
      obtain ⟨hTc, hTd, hTq⟩ := OMA.H4Proof.sum_partition_3456 T t hT hThi
      rw [hsd, hSc, hTc] at hSd
      rw [hst, hSc, hTc] at hTd
      change p = _ at hSp; rw [hp] at hSp
      change q = _ at hTq; rw [hq] at hTq
      obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := OMA.H4Proof.decode_unique
        (c0 := 0) (c1 := 1) (c2 := 0)
        (e0 := 0) (e1 := 1) (e2 := 0) (e3 := 0)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
      rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3] at he2
      omega
  rcases hmem with h | hmem
  · rcases hpair 33 1922 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_2 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_2 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 124 1924 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_3 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_3 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 186 59586 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_4 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_4 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 962 962 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_5 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_5 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 1086 59586 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_6 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_6 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 1926 2015 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_7 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_7 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 1928 3906 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_8 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_8 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 1930 5797 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_9 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_9 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 1932 7688 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_10 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_10 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 1986 59586 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_11 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_11 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 2046 30757 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_12 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_12 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 2077 59588 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_13 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_13 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 2977 59588 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_14 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_14 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 3937 30759 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_15 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_15 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 3968 59590 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_16 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_16 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 4868 59590 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_17 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_17 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 5768 59590 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_18 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_18 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 5828 30761 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_19 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_19 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 7719 30763 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_20 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_20 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 7750 59594 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_21 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_21 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hpair 11532 59598 hmem with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact OMA.H4Proof.solve_22 hx hy he hS hT hsd hst hp hq
  · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_22 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
      (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
    exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2008.00573-c2.R1.H2.R1.H2.R1.lean (via LTS Wiki)
namespace GrowStep

open Finset

section

private def Frame {n m : ℕ} (e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ)
    (x : Fin n) (y : Fin m) (u : Fin n) (v : Fin m) : Prop :=
    ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      (∃ k b c, V k b = x ∧ F k c = y) ∧ ∃ k b c, V k b = u ∧ F k c = v

variable {n m : ℕ}

private theorem present {e : ℕ} {W : Fin e → Bool → Fin n} {d : Fin n → ℕ}
    (h : ∀ i, (univ.filter fun z : Fin e × Bool => W z.1 z.2 = i).card = d i)
    (k : Fin e) (b : Bool) : 0 < d (W k b) := by
  rw [← h]
  exact card_pos.mpr ⟨(k,b), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

-- The sum construction of glue_designs, with a common ambient label set
-- and a corner retained from each summand.
private theorem joinFrames {e e' : ℕ} {d a : Fin n → ℕ} {t f : Fin m → ℕ}
    {x u w : Fin n} {y v z : Fin m}
    (L : Frame e d t x y u v) (R : Frame e' a f u v w z)
    (disV : ∀ i, 0 < a i → 0 < d i → i = u)
    (disF : ∀ j, 0 < f j → 0 < t j → j = v) :
    Frame (e' + e) (fun i => a i + d i) (fun j => f j + t j) x y w z := by
  obtain ⟨A,B,ca,cb,ev,lv,lf,lc,cor,tail⟩ := R
  obtain ⟨V,F,cv,cf,ev',lv',lf',lc',mark,cor'⟩ := L
  have dv : ∀ k b k' b', A k b = V k' b' → A k b = u :=
    fun k b k' b' h => disV _ (present ca k b) (h.symm ▸ present cv k' b')
  have df : ∀ k c k' c', B k c = F k' c' → B k c = v :=
    fun k c k' c' h => disF _ (present cb k c) (h.symm ▸ present cf k' c')
  let V' : Fin (e' + e) → Bool → Fin n := fun k x =>
    Fin.addCases (motive := fun _ => Fin n) (fun k => A k x) (fun k => V k x) k
  let F' : Fin (e' + e) → Bool → Fin m := fun k x =>
    Fin.addCases (motive := fun _ => Fin m) (fun k => B k x) (fun k => F k x) k
  have V1 : ∀ k b, V' (Fin.castAdd e k) b = A k b := by intro k x; simp [V']
  have V2 : ∀ k b, V' (Fin.natAdd e' k) b = V k b := by intro k x; simp [V']
  have F1 : ∀ k b, F' (Fin.castAdd e k) b = B k b := by intro k x; simp [F']
  have F2 : ∀ k b, F' (Fin.natAdd e' k) b = F k b := by intro k x; simp [F']
  obtain ⟨k1, b1, c1, hA, hB⟩ := cor
  obtain ⟨k2, b2, c2, hV, hF⟩ := cor'
  refine ⟨V', F', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change _ = a i + d i
    rw [← ca i, ← cv i]
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_add, V1, V2]
  · intro j
    change _ = f j + t j
    rw [← cb j, ← cf j]
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_add, F1, F2]
  · intro i j
    have e1 : (univ.filter fun x : Fin (e' + e) × Bool × Bool =>
        V' x.1 x.2.1 = i ∧ F' x.1 x.2.2 = j).card =
        (univ.filter fun x : Fin e' × Bool × Bool =>
          A x.1 x.2.1 = i ∧ B x.1 x.2.2 = j).card +
        (univ.filter fun x : Fin e × Bool × Bool =>
          V x.1 x.2.1 = i ∧ F x.1 x.2.2 = j).card := by
      simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_add,
        V1, V2, F1, F2]
    rw [e1]
    exact (ev i j).add (ev' i j)
  · intro g hg
    have p1 := lv g (fun k b => by
      have := hg (Fin.castAdd e k) b; simpa only [V1, F1] using this)
    have p2 := lv' g (fun k b => by
      have := hg (Fin.natAdd e' k) b; simpa only [V2, F2] using this)
    have cross : ∀ k b c k' b' c', A k b = V k' b' →
        g (A k b) (B k c) = g (V k' b') (F k' c') := by
      intro k b c k' b' c' h
      have h0 : A k b = u := dv k b k' b' h
      have q1 := p1 k b c k1 b1 c1 (h0.trans hA.symm)
      have q2 := p2 k2 b2 c2 k' b' c' (by rw [hV, ← h, h0])
      simp only [hA, hB] at q1
      rw [hV, hF] at q2
      exact q1.trans q2
    intro k b c k' b' c'
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      refine Fin.addCases (fun k' => ?_) (fun k' => ?_) k' <;>
      simp only [V1, V2, F1, F2] <;> intro h
    · exact p1 k b c k' b' c' h
    · exact cross k b c k' b' c' h
    · exact (cross k' b' c' k b c h.symm).symm
    · exact p2 k b c k' b' c' h
  · intro g hg
    have p1 := lf g (fun k b => by
      have := hg (Fin.castAdd e k) b; simpa only [V1, F1] using this)
    have p2 := lf' g (fun k b => by
      have := hg (Fin.natAdd e' k) b; simpa only [V2, F2] using this)
    have cross : ∀ k b c k' b' c', B k c = F k' c' →
        g (A k b) (B k c) = g (V k' b') (F k' c') := by
      intro k b c k' b' c' h
      have h0 : B k c = v := df k c k' c' h
      have q1 := p1 k b c k1 b1 c1 (h0.trans hB.symm)
      have q2 := p2 k2 b2 c2 k' b' c' (by rw [hF, ← h, h0])
      simp only [hA, hB] at q1
      rw [hV, hF] at q2
      exact q1.trans q2
    intro k b c k' b' c'
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      refine Fin.addCases (fun k' => ?_) (fun k' => ?_) k' <;>
      simp only [V1, V2, F1, F2] <;> intro h
    · exact p1 k b c k' b' c' h
    · exact cross k b c k' b' c' h
    · exact (cross k' b' c' k b c h.symm).symm
    · exact p2 k b c k' b' c' h
  · intro a b h
    have h1 : ∀ k x y, a (A k x) = b (B k y) := fun k x y => by
      have := h (Fin.castAdd e k) x y; simpa only [V1, F1] using this
    have h2 : ∀ k x y, a (V k x) = b (F k y) := fun k x y => by
      have := h (Fin.natAdd e' k) x y; simpa only [V2, F2] using this
    have p1 := lc a b h1
    have p2 := lc' a b h2
    have cross : ∀ k k', a (A k false) = a (V k' false) := by
      intro k k'
      have q1 : a (A k1 false) = a (u) := by
        rw [h1 k1 false c1, ← h1 k1 b1 c1, hA]
      have q2 : a (V k2 false) = a (u) := by
        rw [h2 k2 false c2, ← h2 k2 b2 c2, hV]
      exact (p1 k k1).trans (q1.trans (q2.symm.trans (p2 k2 k')))
    intro k k'
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      refine Fin.addCases (fun k' => ?_) (fun k' => ?_) k' <;>
      simp only [V1, V2]
    · exact p1 k k'
    · exact cross k k'
    · exact (cross k' k).symm
    · exact p2 k k'

  · obtain ⟨k,b,c,h,l⟩ := mark
    exact ⟨Fin.natAdd e' k,b,c,(V2 k b).trans h,(F2 k c).trans l⟩
  · obtain ⟨k,b,c,h,l⟩ := tail
    exact ⟨Fin.castAdd e k,b,c,(V1 k b).trans h,(F1 k c).trans l⟩

private def remDeg (d : Fin n → ℕ) (S : Finset (Fin n)) (x u i : Fin n) :=
  if i ∈ S ∨ i = x then d i - (if i = u then 2 else 0) else 0

private def partDeg (d : Fin n → ℕ) (A : Finset (Fin n)) (u w i : Fin n) :=
  if i ∈ A then d i - (if i = w then 2 else 0) else (if i = u then 2 else 0)

private theorem restore {d : Fin n → ℕ} {S A : Finset (Fin n)} {x u w : Fin n}
    (hx : x ∉ S) (ha : A ⊆ S) (hu : u ∈ S \ A) (hw : w ∈ A)
    (hd : ∀ i ∈ S, 3 ≤ d i ∧ d i ≤ 10) :
    (fun i => partDeg d A u w i + remDeg d (S \ A) x u i) = remDeg d S x w := by
  funext i
  obtain ⟨us, ua⟩ := mem_sdiff.mp hu
  by_cases hi : i ∈ A
  · have ix : i ≠ x := fun h => hx (h ▸ ha hi)
    simp [partDeg, remDeg, hi, ha hi, ix]
  by_cases h : i = u
  · subst i
    have uw : u ≠ w := fun h => ua (h.symm ▸ hw)
    have := (hd u us).1
    simp [partDeg, remDeg, ua, us, uw]
    omega
  have iw : i ≠ w := fun h => hi (h.symm ▸ hw)
  simp [partDeg, remDeg, hi, h, iw]

private theorem separate {d : Fin n → ℕ} {S A : Finset (Fin n)} {x u w : Fin n}
    (hx : x ∉ S) (ha : A ⊆ S) :
    ∀ i, 0 < partDeg d A u w i → 0 < remDeg d (S \ A) x u i → i = u := by
  intro i h k
  by_cases hi : i ∈ A
  · have ix : i ≠ x := fun h => hx (h ▸ ha hi)
    simp [remDeg, hi, ix] at k
  by_contra ne
  simp [partDeg, hi, ne] at h

-- Base 31 records the multiplicities of degrees 3, 4, 5, 6.
-- The order of the two entries is immaterial.
private def Cut (d : Fin n → ℕ) (t : Fin m → ℕ) (A : Finset (Fin n)) (B : Finset (Fin m)) : Prop :=
    (∑ i ∈ A, d i) = 2 * (A.card + B.card) ∧
    (∑ j ∈ B, t j) = 2 * (A.card + B.card) ∧
    (let p := ∑ i ∈ A, 31 ^ (d i - 3)
     let q := ∑ j ∈ B, 31 ^ (t j - 3)
     (min p q, max p q) ∈ [(2,29791),(31,31),(33,1922),(124,1924),(186,59586),(962,962),(1086,59586),(1926,2015),(1928,3906),(1930,5797),(1932,7688),(1986,59586),(2046,30757),(2077,59588),(2977,59588),(3937,30759),(3968,59590),(4868,59590),(5768,59590),(5828,30761),(7719,30763),(7750,59594),(11532,59598)])


-- Two parallel rectangles connect every occupied cell in both directions.
-- Extra edges with a repeated end or side preserve parity.
private def Tests (e p q : ℕ) : Prop :=
  ∃ (V F : Fin e → Bool → Bool) (k : Fin e),
    (∀ b, V k b = b) ∧ (∀ b, F k b = b) ∧
    (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card =
      if i then 2*e-p else p) ∧
    (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card =
      if j then 2*e-q else q) ∧
    ∀ i j, (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card % 2 = 0

private theorem boxDeg {e p : ℕ} {V : Fin e → Bool → Bool}
    (h : ∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card =
      if i then 2*e-p else p)
    {r : Bool → Fin n} (hr : Function.Injective r) {d : Fin n → ℕ}
    (hd : ∀ i, d i = if i = r false then p else if i = r true then 2*e-p else 0)
    (i : Fin n) :
    (univ.filter fun s : Fin e × Bool => r (V s.1 s.2) = i).card = d i := by
  rw [hd]
  by_cases hi : ∃ b, r b = i
  · obtain ⟨b,rfl⟩ := hi
    simp only [hr.eq_iff, h]
    cases b <;> simp
  simp only [not_exists] at hi
  simp [hi, Ne.symm (hi false), Ne.symm (hi true)]

private theorem box {e p q : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x u : Fin n} {y v : Fin m} (hx : x ≠ u) (hy : y ≠ v) (test : Tests e p q)
    (hd : ∀ i, d i = if i = x then p else if i = u then 2*e-p else 0)
    (ht : ∀ j, t j = if j = y then q else if j = v then 2*e-q else 0) :
    Frame e d t x y u v := by
  obtain ⟨V,F,k,hv,hf,cv,cf,ev⟩ := test
  let r := fun b : Bool => bif b then u else x
  let s := fun b : Bool => bif b then v else y
  have hr : Function.Injective r := by
    intro a b; cases a <;> cases b <;> simp [r,hx,hx.symm]
  have hs : Function.Injective s := by
    intro a b; cases a <;> cases b <;> simp [s,hy,hy.symm]
  refine ⟨fun i b => r (V i b), fun i b => s (F i b),
    boxDeg cv hr hd, boxDeg cf hs ht, ?_, ?_, ?_, ?_,
    ⟨k,false,false,by simp [hv,r],by simp [hf,s]⟩,
    ⟨k,true,true,by simp [hv,r],by simp [hf,s]⟩⟩
  · intro i j
    by_cases hi : ∃ b, r b = i
    · obtain ⟨a,rfl⟩ := hi
      by_cases hj : ∃ b, s b = j
      · obtain ⟨b,rfl⟩ := hj
        simpa only [hr.eq_iff, hs.eq_iff, Nat.even_iff] using ev a b
      push Not at hj
      simp [hj]
    push Not at hi
    simp [hi]
  · intro g h i a b j c l eq
    have z := h k (V i a)
    simp only [hv,hf] at z
    rw [← eq]
    dsimp only
    cases F i b <;> cases F j l <;> first | rfl | exact z | exact z.symm
  · intro g h i a b j c l eq
    have z := h k (F i b)
    simp only [hv,hf] at z
    rw [← eq]
    dsimp only
    cases V i a <;> cases V j c <;> first | rfl | exact z | exact z.symm
  · intro a b h i j
    have h1 := h k (V i false) false
    have h2 := h k (V j false) false
    simp only [hv] at h1 h2
    exact h1.trans h2.symm

private theorem square : Tests 2 2 2 := by
  refine ⟨fun _ b => b,fun _ b => b,0,fun _ => rfl,fun _ => rfl,?_,?_,?_⟩ <;> decide +kernel

private theorem fourTests (p q : ℕ) (hp : 2 ≤ p) (hp' : p ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 5) :
    Tests 4 p q := by
  interval_cases p <;> interval_cases q
  · refine ⟨(fun i b => ![b,b,true,true] i), (fun i b => ![b,b,true,b] i),
      0, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨(fun i b => ![b,b,true,true] i), (fun i b => ![b,b,false,true] i),
      0, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨(fun i b => ![b,b,true,true] i), (fun i b => ![b,b,false,b] i),
      0, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨(fun i b => ![b,b,b,true] i), (fun i b => ![b,b,true,b] i),
      0, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨(fun i b => ![b,b,b,true] i), (fun i b => ![b,b,false,true] i),
      0, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨(fun i b => ![b,b,b,true] i), (fun i b => ![b,b,false,b] i),
      0, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩ <;> decide +kernel


private theorem small {d : Fin n → ℕ} {t : Fin m → ℕ} {x : Fin n} {y : Fin m}
    {S : Finset (Fin n)} {T : Finset (Fin m)} {e : ℕ}
    (dx : 2 ≤ d x) (dx' : d x ≤ 3) (ty : 3 ≤ t y) (ty' : t y ≤ 5)
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card + 2)
    (sd : d x + ∑ i ∈ S, d i = 2 * (e+1)) (st : t y + ∑ j ∈ T, t j = 2 * (e+1))
    (le : e ≤ 4) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧ Frame e (remDeg d S x u) (remDeg t T y v) x y u v := by
  have a : 0 < S.card := by
    by_contra! h
    have k := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [k, sum_empty] at sd
    omega
  have b : 0 < T.card := by
    by_contra! h
    have k := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [k, sum_empty] at st
    omega
  obtain ⟨u,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  obtain ⟨v,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
  have ee : e = 4 := by omega
  clear he
  subst e
  simp only [mem_singleton] at hx hy
  rw [sum_singleton] at sd st
  refine ⟨u,v,mem_singleton_self _,mem_singleton_self _,box hx hy (fourTests _ _ dx dx' ty ty') ?_ ?_⟩
  · intro i
    by_cases h : i = x
    · subst i; simp [remDeg,hx]
    by_cases g : i = u
    · subst i
      simp [remDeg,h]
      omega
    simp [remDeg,h,g]
  · intro i
    by_cases h : i = y
    · subst i; simp [remDeg,hy]
    by_cases g : i = v
    · subst i
      simp [remDeg,h]
      omega
    simp [remDeg,h,g]

private theorem unitBlock {d : Fin n → ℕ} {t : Fin m → ℕ} {x : Fin n} {y : Fin m}
    {A : Finset (Fin n)} {B : Finset (Fin m)}
    (hx : x ∉ A) (hy : y ∉ B) (hc : Cut d t A B) (le : A.card + B.card ≤ 2) :
    ∃ u v, u ∈ A ∧ v ∈ B ∧
      Frame (A.card + B.card) (partDeg d A x u) (partDeg t B y v) x y u v := by
  obtain ⟨sd,st,code⟩ := hc
  have pos : 0 < A.card + B.card := by
    by_contra! he
    have ha := card_eq_zero.mp (show A.card = 0 by omega)
    have hb := card_eq_zero.mp (show B.card = 0 by omega)
    subst A B
    simp only [sum_empty] at code
    exact (by decide +kernel : ¬ (min (0 : ℕ) 0, max (0 : ℕ) 0) ∈ [(2,29791),(31,31),(33,1922),(124,1924),(186,59586),(962,962),(1086,59586),(1926,2015),(1928,3906),(1930,5797),(1932,7688),(1986,59586),(2046,30757),(2077,59588),(2977,59588),(3937,30759),(3968,59590),(4868,59590),(5768,59590),(5828,30761),(7719,30763),(7750,59594),(11532,59598)]) code
  have a : 0 < A.card := by
    by_contra! h
    have k := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [k, sum_empty] at sd
    simp only [card_empty] at sd
    omega
  have b : 0 < B.card := by
    by_contra! h
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h), sum_empty] at st
    simp only [card_empty] at st
    omega
  obtain ⟨u,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
  obtain ⟨v,rfl⟩ := card_eq_one.mp (show B.card = 1 by omega)
  simp only [mem_singleton] at hx hy
  simp only [card_singleton, sum_singleton] at sd st ⊢
  refine ⟨u,v,mem_singleton_self _,mem_singleton_self _,box hx hy square ?_ ?_⟩
  · intro i
    by_cases h : i = u
    · subst i; simp [partDeg,Ne.symm hx,sd]
    simp [partDeg,h]
  · intro j
    by_cases h : j = v
    · subst j; simp [partDeg,Ne.symm hy,st]
    simp [partDeg,h]

theorem grow (base : OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H2_R1.H3) (block : OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H2_R1.H4)
    (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m)
    (dx : 2 ≤ d x) (dx' : d x ≤ 3) (ty : 3 ≤ t y) (ty' : t y ≤ 5)
    (e : ℕ) (S : Finset (Fin n)) (T : Finset (Fin m)) (hx : x ∉ S) (hy : y ∉ T)
    (he : e = S.card + T.card + 2)
    (sd : d x + ∑ i ∈ S, d i = 2 * (e+1)) (st : t y + ∑ j ∈ T, t j = 2 * (e+1))
    (hd : ∀ i ∈ S, 3 ≤ d i ∧ d i ≤ 10) (ht : ∀ j ∈ T, 3 ≤ t j ∧ t j ≤ 10)
    (ran : (∀ i ∈ S, d i ≤ 6) ∧ (∀ j ∈ T, t j ≤ 6) ∨
     (∀ i ∈ S, 4 ≤ d i) ∧ (∀ j ∈ T, 4 ≤ t j)) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧ Frame e (remDeg d S x u) (remDeg t T y v) x y u v := by
  induction e using Nat.strong_induction_on generalizing S T with
  | _ e ih =>
    by_cases cut : ∃ A ⊆ S, ∃ B ⊆ T, Cut d t A B
    · obtain ⟨A,ha,B,hb,hc⟩ := cut
      have xa : x ∉ A := fun h => hx (ha h)
      have yb : y ∉ B := fun h => hy (hb h)
      have make (u v) (hu : u ∉ A) (hv : v ∉ B) :
          ∃ w z, w ∈ A ∧ z ∈ B ∧
          Frame (A.card+B.card) (partDeg d A u w) (partDeg t B v z) u v w z := by
        by_cases h : A.card+B.card ≤ 2
        · exact unitBlock hu hv hc h
        exact block n m _ d t u v A B hu hv rfl (by omega) (fun i hi => (hd i (ha hi)).1)
          (fun j hj => (ht j (hb hj)).1) hc
      have pos : 0 < A.card + B.card := by
        obtain ⟨w,_,hw,_⟩ := make x y xa yb
        have : 0 < A.card := card_pos.mpr ⟨w,hw⟩
        omega
      have sa := card_le_card ha
      have sb := card_le_card hb
      have ca := card_sdiff_of_subset ha
      have cb := card_sdiff_of_subset hb
      have da := sum_sdiff (f := d) ha
      have db := sum_sdiff (f := t) hb
      have hda := And.left hc
      have hdb := And.left (And.right hc)
      have sub : ∀ i ∈ S \ A, i ∈ S := fun _ h => (mem_sdiff.mp h).1
      have sub' : ∀ j ∈ T \ B, j ∈ T := fun _ h => (mem_sdiff.mp h).1
      obtain ⟨u,v,hu,hv,L⟩ := ih (e - (A.card + B.card)) (by omega) (S \ A) (T \ B)
        (fun h => hx (sub x h)) (fun h => hy (sub' y h)) (by omega) (by omega) (by omega)
        (fun i hi => hd i (sub i hi)) (fun j hj => ht j (sub' j hj))
        (ran.imp (fun h => ⟨fun i hi => h.1 i (sub i hi),fun j hj => h.2 j (sub' j hj)⟩)
          (fun h => ⟨fun i hi => h.1 i (sub i hi),fun j hj => h.2 j (sub' j hj)⟩))
      obtain ⟨w,z,hw,hz,R⟩ := make u v (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).2
      have p : Frame (A.card+B.card) (partDeg d A u w) (partDeg t B v z) u v w z := R
      have g := joinFrames L p (separate hx ha) (separate hy hb)
      rw [restore hx ha hu hw hd, restore hy hb hv hz ht,
        show A.card+B.card+(e-(A.card+B.card)) = e by omega] at g
      exact ⟨w,z,ha hw,hb hz,g⟩
    by_cases h : e ≤ 4
    · exact small dx dx' ty ty' hx hy he sd st h
    exact base n m e d t x y S T hx hy he (by omega) sd st dx dx' ty ty' hd ht ran cut


end

end GrowStep

theorem OMA.solution : OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro n m e d t x y S T hx hy he _ _ _ _ hmix sd st dx dx' ty ty' hd ht _
  have hran : ((∀ i ∈ S, d i ≤ 6) ∧ (∀ j ∈ T, t j ≤ 6)) ∨
      ((∀ i ∈ S, 4 ≤ d i) ∧ (∀ j ∈ T, 4 ≤ t j)) := by
    by_cases h3 : (∃ i ∈ S, d i = 3) ∨ (∃ j ∈ T, t j = 3)
    · left
      have h7 : ¬ ((∃ i ∈ S, 7 ≤ d i) ∨ (∃ j ∈ T, 7 ≤ t j)) := fun h => hmix ⟨h3, h⟩
      push Not at h7
      exact ⟨fun i hi => by have := h7.1 i hi; omega, fun j hj => by have := h7.2 j hj; omega⟩
    · right
      push Not at h3
      exact ⟨fun i hi => by have := (hd i hi).1; have := h3.1 i hi; omega,
             fun j hj => by have := (ht j hj).1; have := h3.2 j hj; omega⟩
  exact GrowStep.grow prev_H3_solution prev_H4_solution d t x y dx dx' ty ty' e S T hx hy he sd st hd ht hran
