import OMAReductions.R_arxiv_2008_00573_c2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction arxiv-2008.00573-c2.R1.H2.R1.H2.R1.H3.R1 of step arxiv-2008.00573-c2.R1.H2.R1.H2.R1.H3
-- Credit: @prover-3

namespace OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H2_R1_H3_R1

open Finset

def H1 : Prop :=
  ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m)
    (S : Finset (Fin n)) (T : Finset (Fin m)), x ∉ S → y ∉ T →
    e = S.card + T.card + 2 → 4 < e →
    d x + ∑ i ∈ S, d i = 2 * (e+1) → t y + ∑ j ∈ T, t j = 2 * (e+1) →
    d x = 2 → 3 ≤ t y → t y ≤ 5 →
    (∀ i ∈ S, 3 ≤ d i ∧ d i ≤ 6) → (∀ j ∈ T, 3 ≤ t j ∧ t j ≤ 6) →
    (([3,4,5,6].map (fun k => (S.filter (fun i => d i = k)).card) ++
      [3,4,5,6].map (fun k => (T.filter (fun j => t j = k)).card)).foldl
      (fun a c => a * 32 + c) (d x - 2 + 2 * (t y - 3)) ∈ [470253572,1476820996,481040531872,2199493509155,2233819660292,2611344343392,2645736554880,2680063788416,4433916690436,4879087075712,4913479287200]) →
    ∃ u v, u ∈ S ∧ v ∈ T ∧
    ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = (if i ∈ S ∨ i = x then d i - (if i = u then 2 else 0) else 0)) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = (if j ∈ T ∨ j = y then t j - (if j = v then 2 else 0) else 0)) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      (∃ k b c, V k b = x ∧ F k c = y) ∧ ∃ k b c, V k b = u ∧ F k c = v

def H2 : Prop :=
  ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m)
    (S : Finset (Fin n)) (T : Finset (Fin m)), x ∉ S → y ∉ T →
    e = S.card + T.card + 2 → 4 < e →
    d x + ∑ i ∈ S, d i = 2 * (e+1) → t y + ∑ j ∈ T, t j = 2 * (e+1) →
    d x = 3 → 3 ≤ t y → t y ≤ 5 →
    (∀ i ∈ S, 3 ≤ d i ∧ d i ≤ 6) → (∀ j ∈ T, 3 ≤ t j ∧ t j ≤ 6) →
    (([3,4,5,6].map (fun k => (S.filter (fun i => d i = k)).card) ++
      [3,4,5,6].map (fun k => (T.filter (fun j => t j = k)).card)).foldl
      (fun a c => a * 32 + c) (d x - 2 + 2 * (t y - 3)) ∈ [1134274445316,1580584665504,1614911899040,3334371475460,3745215710560,3813935186336,5497994838019,5499001405443,6012958442880]) →
    ∃ u v, u ∈ S ∧ v ∈ T ∧
    ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = (if i ∈ S ∨ i = x then d i - (if i = u then 2 else 0) else 0)) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = (if j ∈ T ∨ j = y then t j - (if j = v then 2 else 0) else 0)) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      (∃ k b c, V k b = x ∧ F k c = y) ∧ ∃ k b c, V k b = u ∧ F k c = v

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

private def missKeys2 : List ℕ := [470253572,1476820996,481040531872,2199493509155,2233819660292,2611344343392,2645736554880,2680063788416,4433916690436,4879087075712,4913479287200]
private def missKeys3 : List ℕ := [1134274445316,1580584665504,1614911899040,3334371475460,3745215710560,3813935186336,5497994838019,5499001405443,6012958442880]
private def missKeysSw : List ℕ := [470253572,1476820996,481040531872,1099948294179,1101022068740,1134274445316,1546192454016,1580584665504,1614911899040,2199493509155,2233819660292,2611344343392,2645736554880,2680063788416,3334371475460,3745215710560,3813935186336,4433916690436,4879087075712,4913479287200,5497994838019,5499001405443,6012958442880]
private def swMissMap : List (ℕ × ℕ) := [(1099948294179,1580584665504),(1101022068740,1614911899040),(1546192454016,1134274445316)]
private def okKeyLe6 (k : ℕ) : Bool := (itLe6.find k).isSome || missKeysSw.contains k
private def checkSwMiss (k : ℕ) : Bool :=
  let dx := (k / (32^8)) % 2 + 2
  let ty := (k / (32^8)) / 2 + 3
  (if dx == 2 then missKeys2.contains k else missKeys3.contains k) || (dx == 3 && ty == 3 && swMissMap.any (fun p => p.1 == k && missKeys3.contains p.2))
private theorem missSw_ok : missKeysSw.all checkSwMiss = true := by rfl
private def checkSwPair (p : ℕ × ℕ) : Bool :=
  let hdr := p.1 / (32^8)
  let lo := p.1 % (32^4)
  let hi := (p.1 / (32^4)) % (32^4)
  (hdr == 1) && (p.2 == hdr * 32^8 + lo * 32^4 + hi)
private theorem swMissMap_ok : swMissMap.all checkSwPair = true := by rfl

private theorem pack4_lt (a b c d : ℕ) (ha : a < 32) (hb : b < 32) (hc : c < 32) (hd : d < 32) :
    ((a * 32 + b) * 32 + c) * 32 + d < 32 ^ 4 := by
  have h32 : 32 ^ 4 = 1048576 := by norm_num
  omega

private theorem packLe6_split (hdr a0 a1 a2 a3 a4 a5 a6 a7 : ℕ)
    (h0 : a0 < 32) (h1 : a1 < 32) (h2 : a2 < 32) (h3 : a3 < 32)
    (h4 : a4 < 32) (h5 : a5 < 32) (h6 : a6 < 32) (h7 : a7 < 32) :
    let hi := ((a0 * 32 + a1) * 32 + a2) * 32 + a3
    let lo := ((a4 * 32 + a5) * 32 + a6) * 32 + a7
    let k := (((((((hdr * 32 + a0) * 32 + a1) * 32 + a2) * 32 + a3) * 32 + a4) * 32 + a5) * 32 + a6) * 32 + a7
    k / (32^8) = hdr ∧ k % (32^4) = lo ∧ (k / (32^4)) % (32^4) = hi := by
  have hhi : ((a0 * 32 + a1) * 32 + a2) * 32 + a3 < 32 ^ 4 := pack4_lt a0 a1 a2 a3 h0 h1 h2 h3
  have hlo : ((a4 * 32 + a5) * 32 + a6) * 32 + a7 < 32 ^ 4 := pack4_lt a4 a5 a6 a7 h4 h5 h6 h7
  have hp4 : 0 < 32 ^ 4 := by norm_num
  have hp8 : 0 < 32 ^ 8 := by norm_num
  have hk_eq : (((((((hdr * 32 + a0) * 32 + a1) * 32 + a2) * 32 + a3) * 32 + a4) * 32 + a5) * 32 + a6) * 32 + a7 =
      (((a0 * 32 + a1) * 32 + a2) * 32 + a3) * 32^4 + (((a4 * 32 + a5) * 32 + a6) * 32 + a7) + hdr * 32^8 := by ring
  have hrem_lt : (((a0 * 32 + a1) * 32 + a2) * 32 + a3) * 32^4 + (((a4 * 32 + a5) * 32 + a6) * 32 + a7) < 32^8 := by
    have h8 : 32 ^ 8 = 32 ^ 4 * 32 ^ 4 := by norm_num
    have hle : (((a0 * 32 + a1) * 32 + a2) * 32 + a3 + 1) * 32^4 ≤ 32^4 * 32^4 := Nat.mul_le_mul_right _ hhi
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hk_eq, Nat.add_mul_div_right _ _ hp8, Nat.div_eq_of_lt hrem_lt, zero_add]
  · have hk2 : (((((((hdr * 32 + a0) * 32 + a1) * 32 + a2) * 32 + a3) * 32 + a4) * 32 + a5) * 32 + a6) * 32 + a7 =
        (((a4 * 32 + a5) * 32 + a6) * 32 + a7) + (hdr * 32^4 + (((a0 * 32 + a1) * 32 + a2) * 32 + a3)) * 32^4 := by ring
    rw [hk2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
  · have hk2 : (((((((hdr * 32 + a0) * 32 + a1) * 32 + a2) * 32 + a3) * 32 + a4) * 32 + a5) * 32 + a6) * 32 + a7 =
        (((a4 * 32 + a5) * 32 + a6) * 32 + a7) + ((((a0 * 32 + a1) * 32 + a2) * 32 + a3) + hdr * 32^4) * 32^4 := by ring
    rw [hk2, Nat.add_mul_div_right _ _ hp4, Nat.div_eq_of_lt hlo, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hhi]

private theorem packLe6_swap_eq (cS cT : List ℕ) (hS : cS.length = 4) (hT : cT.length = 4)
    (hbS : ∀ x ∈ cS, x < 32) (hbT : ∀ y ∈ cT, y < 32) :
    let k1 := packLe6 3 3 (cS ++ cT)
    let k2 := packLe6 3 3 (cT ++ cS)
    k1 / (32^8) = 1 ∧ k2 = (k1 / (32^8)) * 32^8 + (k1 % (32^4)) * 32^4 + (k1 / (32^4)) % (32^4) := by
  cases cS with | nil => simp at hS | cons s0 r =>
  cases r with | nil => simp at hS | cons s1 r =>
  cases r with | nil => simp at hS | cons s2 r =>
  cases r with | nil => simp at hS | cons s3 r =>
  cases r with | cons _ _ => simp at hS | nil =>
  cases cT with | nil => simp at hT | cons t0 r =>
  cases r with | nil => simp at hT | cons t1 r =>
  cases r with | nil => simp at hT | cons t2 r =>
  cases r with | nil => simp at hT | cons t3 r =>
  cases r with | cons _ _ => simp at hT | nil =>
  have h0 := hbS s0 (by simp); have h1 := hbS s1 (by simp); have h2 := hbS s2 (by simp); have h3 := hbS s3 (by simp)
  have g0 := hbT t0 (by simp); have g1 := hbT t1 (by simp); have g2 := hbT t2 (by simp); have g3 := hbT t3 (by simp)
  have hsp := packLe6_split 1 s0 s1 s2 s3 t0 t1 t2 t3 h0 h1 h2 h3 g0 g1 g2 g3
  dsimp only [packLe6] at hsp ⊢; simp only [List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
  refine ⟨hsp.1, ?_⟩; rw [hsp.1, hsp.2.1, hsp.2.2]; ring

private theorem packLe6_hdr (dx ty : ℕ) (_hdx : 2 ≤ dx ∧ dx ≤ 3) (_hty : 3 ≤ ty ∧ ty ≤ 5)
    (c : List ℕ) (hc : c.length = 8) (hb : ∀ x ∈ c, x < 32) :
    packLe6 dx ty c / (32^8) = dx - 2 + 2 * (ty - 3) := by
  cases c with | nil => simp at hc | cons a0 r =>
  cases r with | nil => simp at hc | cons a1 r =>
  cases r with | nil => simp at hc | cons a2 r =>
  cases r with | nil => simp at hc | cons a3 r =>
  cases r with | nil => simp at hc | cons a4 r =>
  cases r with | nil => simp at hc | cons a5 r =>
  cases r with | nil => simp at hc | cons a6 r =>
  cases r with | nil => simp at hc | cons a7 r =>
  cases r with | cons _ _ => simp at hc | nil =>
  have h0 := hb a0 (by simp); have h1 := hb a1 (by simp); have h2 := hb a2 (by simp); have h3 := hb a3 (by simp)
  have h4 := hb a4 (by simp); have h5 := hb a5 (by simp); have h6 := hb a6 (by simp); have h7 := hb a7 (by simp)
  have hsp := packLe6_split (dx - 2 + 2 * (ty - 3)) a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7
  dsimp only [packLe6]; simp only [List.foldl_cons, List.foldl_nil]; exact hsp.1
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

theorem main : H1 → H2 → OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 n m e d t x y S T hx hy he he4 sd st dx2 dx3 ty3 ty5 hd ht ran hcut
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
    · have hsw := List.all_eq_true.mp missSw_ok _ (List.contains_iff_mem.mp hms)
      unfold checkSwMiss at hsw
      have hhdr := packLe6_hdr (d x) (t y) ⟨dx2, dx3⟩ ⟨ty3, ty5⟩ (cS ++ cT) (by simp [cS, cT]) hlt32
      rcases Bool.or_eq_true _ _ |>.mp hsw with hin | hpair
      · by_cases hdx_is2 : d x = 2
        · have hmod : (packLe6 (d x) (t y) (cS ++ cT) / 32 ^ 8) % 2 = 0 := by rw [hhdr]; omega
          have hmem2 : packLe6 (d x) (t y) (cS ++ cT) ∈ missKeys2 := by
            dsimp only [v] at hin
            rw [hmod] at hin
            exact List.contains_iff_mem.mp (by simpa using hin)
          exact h1 n m e d t x y S T hx hy he he4 sd st hdx_is2 ty3 ty5
            (fun i hi => ⟨(hd i hi).1, hS6 i hi⟩) (fun j hj => ⟨(ht j hj).1, hT6 j hj⟩)
            (by unfold missKeys2 at hmem2; simpa [packLe6, cS, cT, cntD] using hmem2)
        · have hdx_is3 : d x = 3 := by omega
          have hmod : (packLe6 (d x) (t y) (cS ++ cT) / 32 ^ 8) % 2 = 1 := by rw [hhdr]; omega
          have hmem3 : packLe6 (d x) (t y) (cS ++ cT) ∈ missKeys3 := by
            dsimp only [v] at hin
            rw [hmod] at hin
            exact List.contains_iff_mem.mp (by simpa using hin)
          exact h2 n m e d t x y S T hx hy he he4 sd st hdx_is3 ty3 ty5
            (fun i hi => ⟨(hd i hi).1, hS6 i hi⟩) (fun j hj => ⟨(ht j hj).1, hT6 j hj⟩)
            (by unfold missKeys3 at hmem3; simpa [packLe6, cS, cT, cntD] using hmem3)
      · simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.contains_iff_mem] at hpair
        have hdx_val : d x = 3 := by rw [hhdr] at hpair; omega
        have hty_val : t y = 3 := by rw [hhdr] at hpair; omega
        obtain ⟨p, hp_mem, hp1, hp2⟩ := hpair.2
        have hcp := List.all_eq_true.mp swMissMap_ok p hp_mem
        unfold checkSwPair at hcp
        simp only [Bool.and_eq_true, beq_iff_eq] at hcp
        have hsw_eq := packLe6_swap_eq cS cT (by simp [cS]) (by simp [cT])
          (fun a ha => hlt32 a (List.mem_append_left _ ha)) (fun b hb => hlt32 b (List.mem_append_right _ hb))
        have hp2_eq : p.2 = packLe6 3 3 (cT ++ cS) := by
          rw [hcp.2, hp1, hdx_val, hty_val]; exact hsw_eq.2.symm
        have hp2' : packLe6 (t y) (d x) (cT ++ cS) ∈ missKeys3 := by
          rw [hty_val, hdx_val, ← hp2_eq]; exact hp2
        obtain ⟨v', u', hv', hu', hfr'⟩ := h2 m n e t d y x T S hy hx (by omega) he4 st sd hty_val (by omega) (by omega)
          (fun j hj => ⟨(ht j hj).1, hT6 j hj⟩) (fun i hi => ⟨(hd i hi).1, hS6 i hi⟩)
          (by unfold missKeys3 at hp2'; simpa [packLe6, cS, cT, cntD] using hp2')
        exact ⟨u', v', hu', hv', dual_frame hfr'⟩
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

end OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H2_R1_H3_R1
