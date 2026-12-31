import OMAStatements.S_oeis_a138159_c2
import Mathlib

/-!
Proof of oeis-a138159-c2.

Method. A permutation of [n] is a list of 0, ..., n-1; every such list arises in exactly one way
by inserting the largest value n-1 into a list of length n-1 (finset `S`). Inserting it with t
entries after it adds Q(t) occurrences of 321, the number of inversions among the last t
entries, so the counters N_v (the number of sites t with Q(t) <= v) for v = 0, 1, 2 change by
an explicit rule (`N_ins`, `site0` to `site2`). Sums over the lists with 0, 1 or 2 occurrences,
weighted by functions of the counters, satisfy seven linear recurrences (`R_g` to `R_f2`).
Evaluated at h(a) = C(x)^a, with C the Catalan series (C = 1 + x C^2), they become relations
between power series, and a diagonal-sum lemma (`D_uniq`) turns them into the generating
functions: x^3 C^6 for one occurrence and x^4 (2 C^8 + C^9 - x C^9) for two. Their
coefficients give the Catalan combinations `col1_cat`, `col2_cat`, and these give the binomial
forms (`noonan`, `fulmek`). The mean comes from the six orders of a triple being equally
likely (`six`). The proof of the parent's formula (last part) is the merged proof of
oeis-a138159 (@SulkBash, pull request 111312, shortened by @hamehrabi, pull request 231095,
and in @jacksundaynature's pull request 189171), copied.

Columns k = 3 and 4. The same insertion step is used with five counters N_0, ..., N_4, written
as a = N_0 and the differences d_v = N_v - N_(v-1). One general lemma (`master`) gives the
sum over lists of length L + 1 with o occurrences, for any weight that reads only d_v with
v <= 4 - o, as sums over lists of length L: sites that add no occurrence (`TW`), sites that
add q = 1, ..., 4 (`Q1` to `Q4`, a sum over j <= d_q) and one boundary case (`BW`, a = 2).
With the generating function `G o W` (sum over L of x^L times the weighted sum), 77 weights
(C^a times a monomial in the d_v, or a monomial in a, the d_v and the indicators of a = 1, 2,
3) give 77 linear equations (`eq_*`, each from `master` and pointwise identities), and the
X-sums of C^a are eliminated by `zs_*` (x * sum of C^(t+1) for 1 <= t < a is C^a - 1 - x C^(a+1)).
The equations are solved one at a time in a fixed order; each closed form
(`cf_*`: a polynomial in x times the series equals A + B C) is checked by `linear_combination`
with the multipliers written out. The forms for k = 3 and 4 are then exactly Fulmek's
expressions with sqrt(1 - 4x) = 1 - 2xC (`col3`, `col4`, `W_eq`). The equations and the
multipliers were computed by a computer algebra program outside Lean; Lean checks every one.-/

open OMA.S_oeis_a138159_c2

namespace OMA.P_oeis_a138159_c2


/-- pairs `(y, z)` with `y` before `z` and `z < y < x`. -/
def invB (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: l => (if y < x then l.countP (· < y) else 0) + invB x l

def inv : List ℕ → ℕ
  | [] => 0
  | y :: l => l.countP (· < y) + inv l

def occ : List ℕ → ℕ
  | [] => 0
  | x :: l => invB x l + occ l

theorem countP_ins (l : List ℕ) (i n y : ℕ) (hy : y ≤ n) :
    (l.insertIdx i n).countP (· < y) = l.countP (· < y) := by
  induction l generalizing i with
  | nil => cases i <;> simp [List.insertIdx]; omega
  | cons z l ih =>
    cases i with
    | zero => simp [List.insertIdx_zero, List.countP_cons]; omega
    | succ i => simp [List.insertIdx_succ_cons, List.countP_cons, ih]

theorem invB_ins (l : List ℕ) (i n x : ℕ) (hx : x ≤ n) :
    invB x (l.insertIdx i n) = invB x l := by
  induction l generalizing i with
  | nil => cases i <;> simp [List.insertIdx, invB]
  | cons z l ih =>
    cases i with
    | zero => simp [List.insertIdx_zero, invB]; omega
    | succ i =>
      simp only [List.insertIdx_succ_cons, invB, ih]
      split_ifs with h
      · rw [countP_ins _ _ _ _ (by omega)]
      · rfl

theorem countP_all (l : List ℕ) (n : ℕ) (h : ∀ y ∈ l, y < n) : l.countP (· < n) = l.length := by
  rw [List.countP_eq_length]; simpa using h

theorem invB_all (l : List ℕ) (n : ℕ) (h : ∀ y ∈ l, y < n) : invB n l = inv l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    simp only [invB, inv, if_pos (h z (by simp)), ih (fun y hy => h y (by simp [hy]))]

theorem inv_ins (l : List ℕ) (i n : ℕ) (h : ∀ y ∈ l, y < n) (hi : i ≤ l.length) :
    inv (l.insertIdx i n) = inv l + (l.length - i) := by
  induction l generalizing i with
  | nil => simp at hi; subst hi; simp [inv]
  | cons z l ih =>
    cases i with
    | zero => simp [List.insertIdx_zero, inv, countP_all _ _ h]; omega
    | succ i =>
      simp only [List.insertIdx_succ_cons, inv, List.length_cons]
      rw [countP_ins _ _ _ _ (h z (by simp)).le, ih i (fun y hy => h y (by simp [hy]))
        (by simp at hi; omega)]
      omega

theorem occ_ins (l : List ℕ) (i n : ℕ) (h : ∀ y ∈ l, y < n) (hi : i ≤ l.length) :
    occ (l.insertIdx i n) = occ l + inv (l.drop i) := by
  induction l generalizing i with
  | nil => simp at hi; subst hi; simp [occ, invB, inv]
  | cons z l ih =>
    cases i with
    | zero => simp [List.insertIdx_zero, occ, invB_all _ _ h]; omega
    | succ i =>
      simp only [List.insertIdx_succ_cons, occ, List.drop_succ_cons]
      rw [invB_ins _ _ _ _ (h z (by simp)).le, ih i (fun y hy => h y (by simp [hy]))
        (by simp at hi; omega)]
      omega

theorem drop_ins_le (l : List ℕ) (i j n : ℕ) (hj : j ≤ i) (hi : i ≤ l.length) :
    (l.insertIdx i n).drop j = (l.drop j).insertIdx (i - j) n := by
  induction l generalizing i j with
  | nil => simp at hi; subst hi; simp at hj; subst hj; simp
  | cons z l ih =>
    cases j with
    | zero => simp
    | succ j =>
      cases i with
      | zero => omega
      | succ i => simp [List.insertIdx_succ_cons, ih i j (by omega) (by simp at hi; omega)]

theorem drop_ins_gt (l : List ℕ) (i j n : ℕ) (hj : i < j) (hi : i ≤ l.length) :
    (l.insertIdx i n).drop j = l.drop (j - 1) := by
  induction l generalizing i j with
  | nil => simp at hi; subst hi; cases j <;> simp at hj ⊢
  | cons z l ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j => simp [List.insertIdx_zero]
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.insertIdx_succ_cons, List.drop_succ_cons]
        rw [ih i j (by omega) (by simp at hi; omega)]
        cases j with
        | zero => omega
        | succ j => simp

theorem inv_drop_le (l : List ℕ) (k : ℕ) : inv (l.drop k) ≤ inv l := by
  induction l generalizing k with
  | nil => simp
  | cons z l ih =>
    cases k with
    | zero => simp
    | succ k => simp only [List.drop_succ_cons, inv]; have := ih k; omega


def Q (l : List ℕ) (t : ℕ) : ℕ := inv (l.drop (l.length - t))

def ins (l : List ℕ) (t : ℕ) : List ℕ := l.insertIdx (l.length - t) l.length

theorem Q_mono (l : List ℕ) {t t' : ℕ} (h : t ≤ t') : Q l t ≤ Q l t' := by
  unfold Q
  have : l.drop (l.length - t) = (l.drop (l.length - t')).drop ((l.length - t) - (l.length - t')) := by
    rw [List.drop_drop]; congr 1; omega
  rw [this]; exact inv_drop_le _ _

theorem Q_zero (l : List ℕ) : Q l 0 = 0 := by simp [Q, inv]

theorem Q_one (l : List ℕ) (h : 1 ≤ l.length) : Q l 1 = 0 := by
  unfold Q
  obtain ⟨a, ha⟩ : ∃ a, l.drop (l.length - 1) = [a] := by
    rw [List.drop_eq_getElem_cons (by omega)]
    exact ⟨_, by rw [List.drop_of_length_le (by omega)]⟩
  rw [ha]; simp [inv]

theorem mem_lt_of (l : List ℕ) (h : ∀ y ∈ l, y < l.length) : ∀ y ∈ l, y < l.length := h

theorem length_ins (l : List ℕ) (t : ℕ) : (ins l t).length = l.length + 1 := by
  simp [ins, List.length_insertIdx]

theorem occ_ins' (l : List ℕ) (t : ℕ) (h : ∀ y ∈ l, y < l.length) (ht : t ≤ l.length) :
    occ (ins l t) = occ l + Q l t := by
  rw [ins, occ_ins _ _ _ h (by omega), Q]

theorem Q_ins_le (l : List ℕ) {t u : ℕ} (ht : t ≤ l.length) (hu : u ≤ t) :
    Q (ins l t) u = Q l u := by
  unfold Q; rw [length_ins, ins, drop_ins_gt _ _ _ _ (by omega) (by omega)]
  congr 2; omega

theorem Q_ins_gt (l : List ℕ) {t u : ℕ} (h : ∀ y ∈ l, y < l.length) (ht : t ≤ l.length)
    (hu : t < u) (hu' : u ≤ l.length + 1) :
    Q (ins l t) u = Q l (u - 1) + t := by
  unfold Q; rw [length_ins, ins, drop_ins_le _ _ _ _ (by omega) (by omega)]
  rw [inv_ins _ _ _ (fun y hy => h y (List.mem_of_mem_drop hy)) (by simp; omega)]
  simp only [List.length_drop]
  rw [show l.length - (u - 1) = l.length + 1 - u by omega]; congr 1; omega

theorem downset (P : ℕ → Prop) [DecidablePred P] (hP : ∀ a b, a ≤ b → P b → P a) (m : ℕ) :
    (Finset.range m).filter P = Finset.range ((Finset.range m).filter P).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : P m
    · have : (Finset.range (m+1)).filter P = Finset.range (m+1) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.1, fun h => ⟨h, hP a m (by omega) hm⟩⟩
      rw [this, Finset.card_range]
    · rw [Finset.range_add_one, Finset.filter_insert, if_neg hm]; exact ih

def N (v : ℕ) (l : List ℕ) : ℕ := ((Finset.range (l.length + 1)).filter (fun t => Q l t ≤ v)).card

theorem N_le (v : ℕ) (l : List ℕ) : N v l ≤ l.length + 1 := by
  unfold N; exact (Finset.card_filter_le _ _).trans (by simp)

theorem N_spec (v : ℕ) (l : List ℕ) {t : ℕ} (ht : t ≤ l.length) : Q l t ≤ v ↔ t < N v l := by
  have hd := downset (fun t => Q l t ≤ v) (fun a b hab hb => (Q_mono l hab).trans hb) (l.length + 1)
  have : t ∈ (Finset.range (l.length + 1)).filter (fun t => Q l t ≤ v) ↔ Q l t ≤ v := by
    simp [Finset.mem_filter]; omega
  rw [← this, hd, Finset.mem_range]; rfl

theorem N_char (v : ℕ) (l : List ℕ) (k : ℕ) (hk : k ≤ l.length + 1)
    (h : ∀ u ≤ l.length, (Q l u ≤ v ↔ u < k)) : N v l = k := by
  have h1 := N_le v l
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have a := (h (N v l) (by omega)).2 hlt
    have b := (N_spec v l (t := N v l) (by omega)).1 a
    omega
  · have a := (N_spec v l (t := k) (by omega)).2 hlt
    have b := (h k (by omega)).1 a
    omega

theorem N_ins (l : List ℕ) (h : ∀ y ∈ l, y < l.length) {t : ℕ} (ht : t ≤ l.length) (v : ℕ) :
    N v (ins l t) = if v < Q l t then N v l else t + 1 + (if t ≤ v then N (v - t) l - t else 0) := by
  have hNv := N_le v l
  have hNw := N_le (v - t) l
  apply N_char
  · rw [length_ins]; split_ifs <;> omega
  · intro u hu
    rw [length_ins] at hu
    by_cases hut : u ≤ t
    · rw [Q_ins_le l ht hut]
      have e1 := N_spec v l (t := u) (by omega)
      have e2 := N_spec v l (t := t) (by omega)
      have m1 := Q_mono l hut
      split_ifs <;> omega
    · rw [Q_ins_gt l h ht (by omega) hu]
      have e1 := N_spec v l (t := u - 1) (by omega)
      have e2 := N_spec v l (t := t) (by omega)
      have e3 := N_spec (v - t) l (t := u - 1) (by omega)
      have m1 := Q_mono l (show t ≤ u - 1 by omega)
      split_ifs <;> omega


def S : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | L + 1 => (S L).biUnion (fun l => (Finset.range (L + 1)).image (fun t => ins l t))

theorem erase_insIdx (l : List ℕ) (i n : ℕ) (hn : n ∉ l) (hi : i ≤ l.length) :
    (l.insertIdx i n).erase n = l := by
  induction l generalizing i with
  | nil => simp at hi; subst hi; simp
  | cons z l ih =>
    cases i with
    | zero => simp [List.insertIdx_zero]
    | succ i =>
      have hz : z ≠ n := fun e => hn (by simp [e])
      rw [List.insertIdx_succ_cons, List.erase_cons_tail (by simpa using hz),
        ih i (fun h => hn (by simp [h])) (by simp at hi; omega)]

theorem idx_insIdx (l : List ℕ) (i n : ℕ) (hn : n ∉ l) (hi : i ≤ l.length) :
    (l.insertIdx i n).idxOf n = i := by
  induction l generalizing i with
  | nil => simp at hi; subst hi; simp
  | cons z l ih =>
    cases i with
    | zero => simp [List.insertIdx_zero]
    | succ i =>
      have hz : z ≠ n := fun e => hn (by simp [e])
      rw [List.insertIdx_succ_cons, List.idxOf_cons_ne _ hz,
        ih i (fun h => hn (by simp [h])) (by simp at hi; omega)]

theorem mem_S {L : ℕ} {l : List ℕ} (h : l ∈ S L) : l.Perm (List.range L) := by
  induction L generalizing l with
  | zero => simp [S] at h; subst h; simp
  | succ L ih =>
    simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at h
    obtain ⟨l0, hl0, t, ht, rfl⟩ := h
    have hp := ih hl0
    have hlen : l0.length = L := by simpa using hp.length_eq
    rw [ins, hlen, List.range_succ]
    exact (List.perm_insertIdx _ _ (by omega)).trans
      ((hp.cons L).trans (List.perm_append_singleton _ _).symm)

theorem S_length {L : ℕ} {l : List ℕ} (h : l ∈ S L) : l.length = L := by
  simpa using (mem_S h).length_eq

theorem S_lt {L : ℕ} {l : List ℕ} (h : l ∈ S L) : ∀ y ∈ l, y < l.length := by
  intro y hy; rw [S_length h]; simpa using (mem_S h).mem_iff.1 hy

theorem S_of_perm {L : ℕ} {l : List ℕ} (h : l.Perm (List.range L)) : l ∈ S L := by
  induction L generalizing l with
  | zero => simp at h; simp [S, h]
  | succ L ih =>
    have hmem : L ∈ l := h.mem_iff.2 (by simp)
    set i := l.idxOf L
    have hi : i < l.length := List.idxOf_lt_length_of_mem hmem
    have hlen : l.length = L + 1 := by simpa using h.length_eq
    have he : l.erase L = l.eraseIdx i := List.erase_eq_eraseIdx_of_idxOf rfl
    have hp : (l.erase L).Perm (List.range L) := by
      have := h.erase L
      rwa [List.range_succ, List.erase_append_right _ (by simp), List.erase_cons_head,
        List.append_nil] at this
    have h0 := ih hp
    have hlen0 : (l.erase L).length = L := by simpa using hp.length_eq
    simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    refine ⟨l.erase L, h0, L - i, by omega, ?_⟩
    rw [ins, hlen0, show L - (L - i) = i by omega, he]
    have := List.insertIdx_eraseIdx_getElem hi
    rw [List.getElem_idxOf hi] at this
    exact this

theorem sum_S_succ {M : Type*} [AddCommMonoid M] (L : ℕ) (F : List ℕ → M) :
    ∑ l ∈ S (L + 1), F l = ∑ l ∈ S L, ∑ t ∈ Finset.range (L + 1), F (ins l t) := by
  rw [S, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.sum_image]
    intro a ha b hb hab
    have hn : l.length ∉ l := fun h => by have := S_lt hl _ h; omega
    have h1 := idx_insIdx l (l.length - a) _ hn (by omega)
    have h2 := idx_insIdx l (l.length - b) _ hn (by omega)
    simp only [ins] at hab
    rw [hab] at h1; rw [h1] at h2
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    rw [S_length hl] at h2; omega
  · intro l1 h1 l2 h2 hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_range] at hx1 hx2
    obtain ⟨a, ha, rfl⟩ := hx1
    obtain ⟨b, hb, hab⟩ := hx2
    apply hne
    have e1 := erase_insIdx l1 (l1.length - a) l1.length
      (fun h => by have := S_lt h1 _ h; omega) (by omega)
    have e2 := erase_insIdx l2 (l2.length - b) l2.length
      (fun h => by have := S_lt h2 _ h; omega) (by omega)
    simp only [ins] at hab
    rw [S_length h1] at e1 hab; rw [S_length h2] at e2 hab
    rw [← e1, ← e2, hab]


open Finset


def cntF {m : ℕ} (y : ℕ) (g : Fin m → ℕ) : ℕ := ∑ k, if g k < y then 1 else 0

def invBF {m : ℕ} (x : ℕ) (g : Fin m → ℕ) : ℕ :=
  ∑ j, ∑ k, if j < k ∧ g k < g j ∧ g j < x then 1 else 0

def occF {m : ℕ} (f : Fin m → ℕ) : ℕ :=
  ∑ i, ∑ j, ∑ k, if i < j ∧ j < k ∧ f k < f j ∧ f j < f i then 1 else 0

theorem countP_ofFn {m : ℕ} (y : ℕ) (g : Fin m → ℕ) : (List.ofFn g).countP (· < y) = cntF y g := by
  induction m with
  | zero => simp [cntF]
  | succ m ih =>
    rw [List.ofFn_succ, List.countP_cons, ih, cntF, cntF, Fin.sum_univ_succ]
    simp; omega

theorem invB_ofFn {m : ℕ} (x : ℕ) (g : Fin m → ℕ) : invB x (List.ofFn g) = invBF x g := by
  induction m with
  | zero => simp [invB, invBF]
  | succ m ih =>
    rw [List.ofFn_succ, invB, ih, countP_ofFn, invBF, invBF, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h2 : (∑ j : Fin m, ∑ k : Fin (m + 1),
        if j.succ < k ∧ g k < g j.succ ∧ g j.succ < x then 1 else 0) =
        ∑ j : Fin m, ∑ k : Fin m, if j < k ∧ g k.succ < g j.succ ∧ g j.succ < x then 1 else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.sum_univ_succ]; simp [Fin.succ_lt_succ_iff]
    rw [h2]
    simp only [lt_self_iff_false, false_and, if_false, zero_add, Fin.succ_pos, true_and]
    congr 1
    unfold cntF
    split_ifs with h
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [h]
    · symm; rw [Finset.sum_eq_zero]; intro k _; simp [h]

theorem occ_ofFn {m : ℕ} (f : Fin m → ℕ) : occ (List.ofFn f) = occF f := by
  induction m with
  | zero => simp [occ, occF]
  | succ m ih =>
    rw [List.ofFn_succ, occ, ih, invB_ofFn, occF, occF, invBF]
    simp only [Fin.sum_univ_succ, Fin.succ_lt_succ_iff, false_and,
      if_false, Fin.succ_pos, true_and, Fin.not_lt_zero, zero_add, and_false, Finset.sum_const_zero]


theorem occ321_eq {n : ℕ} (p : Equiv.Perm (Fin n)) : occ321 p = occF (fun i => (p i : ℕ)) := by
  rw [occ321, Finset.card_filter, occF, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Fin.lt_def]

theorem ofFn_perm {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (List.ofFn fun i => (p i : ℕ)).Perm (List.range n) := by
  rw [List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 (fun a b h => p.injective (Fin.ext h)))
    List.nodup_range]
  intro a
  simp only [List.mem_ofFn, List.mem_range]
  constructor
  · rintro ⟨i, rfl⟩; exact (p i).2
  · intro ha; exact ⟨p.symm ⟨a, ha⟩, by simp⟩

theorem sum_bridge {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → M) :
    ∑ p : Equiv.Perm (Fin n), F (occ321 p) = ∑ l ∈ S n, F (occ l) := by
  refine Finset.sum_bij (fun p _ => List.ofFn fun i => (p i : ℕ)) ?_ ?_ ?_ ?_
  · intro p _; exact S_of_perm (ofFn_perm p)
  · intro p _ q _ h
    have := List.ofFn_inj.1 h
    ext i; exact congrFun this i
  · intro l hl
    have hp := mem_S hl
    have hlen : l.length = n := S_length hl
    have hnd : l.Nodup := hp.nodup_iff.2 List.nodup_range
    let f : Fin n → Fin n := fun i => ⟨l[i.val]'(by omega), by
      have := S_lt hl (l[i.val]'(by omega)) (List.getElem_mem _); omega⟩
    have hf : Function.Injective f := by
      intro a b h
      simp only [f, Fin.mk.injEq] at h
      exact Fin.ext ((hnd.getElem_inj_iff).1 h)
    refine ⟨Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.1 hf⟩, by simp, ?_⟩
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp only [List.getElem_ofFn]
    rfl
  · intro p _; rw [occ321_eq, occ_ofFn]


open Finset


theorem N_mono (l : List ℕ) {v w : ℕ} (h : v ≤ w) : N v l ≤ N w l := by
  unfold N
  exact Finset.card_le_card (fun t ht => by
    simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.trans h⟩)

theorem N0_pos (l : List ℕ) : 1 ≤ N 0 l := by
  have := (N_spec 0 l (Nat.zero_le _)).1 (by rw [Q_zero]); omega

theorem N0_two (l : List ℕ) (h : 1 ≤ l.length) : 2 ≤ N 0 l := by
  have := (N_spec 0 l h).1 (by rw [Q_one l h]); omega

theorem site0 (l : List ℕ) (h : ∀ y ∈ l, y < l.length) {t : ℕ} (ht : t ≤ l.length)
    (h0 : t < N 0 l) :
    occ (ins l t) = occ l ∧ N 0 (ins l t) = (if t = 0 then N 0 l + 1 else t + 1) ∧
    N 1 (ins l t) = (if t = 0 then N 1 l + 1 else if t = 1 then N 0 l + 1 else t + 1) ∧
    N 2 (ins l t) = (if t = 0 then N 2 l + 1 else if t = 1 then N 1 l + 1
      else if t = 2 then N 0 l + 1 else t + 1) := by
  have hq : Q l t = 0 := Nat.le_zero.1 ((N_spec 0 l ht).2 h0)
  have h01 := N_mono l (show 0 ≤ 1 by omega)
  refine ⟨by rw [occ_ins' l t h ht, hq, add_zero], ?_, ?_, ?_⟩ <;> rw [N_ins l h ht, hq] <;>
    rcases t with _ | _ | _ | t <;> simp <;> omega

theorem site1 (l : List ℕ) (h : ∀ y ∈ l, y < l.length) {t : ℕ} (ht : t ≤ l.length)
    (h0 : N 0 l ≤ t) (h1 : t < N 1 l) :
    occ (ins l t) = occ l + 1 ∧ N 0 (ins l t) = N 0 l ∧
    N 1 (ins l t) = t + 1 ∧ N 2 (ins l t) = t + 1 := by
  have hq0 : ¬ Q l t ≤ 0 := fun hh => by have := (N_spec 0 l ht).1 hh; omega
  have hq : Q l t = 1 := by have := (N_spec 1 l ht).2 h1; omega
  have hp := N0_pos l
  have h2 : 2 ≤ t := by
    have := N0_two l (by omega); omega
  refine ⟨by rw [occ_ins' l t h ht, hq], ?_, ?_, ?_⟩ <;> rw [N_ins l h ht, hq]
  · simp
  · simp; intro; omega
  · simp; intro h3
    have : t = 2 := by omega
    subst this; simp; omega

theorem site2 (l : List ℕ) (h : ∀ y ∈ l, y < l.length) {t : ℕ} (ht : t ≤ l.length)
    (h1 : N 1 l ≤ t) (h2 : t < N 2 l) :
    occ (ins l t) = occ l + 2 ∧ N 0 (ins l t) = N 0 l ∧
    N 1 (ins l t) = N 1 l ∧ N 2 (ins l t) = t + 1 := by
  have hq1 : ¬ Q l t ≤ 1 := fun hh => by have := (N_spec 1 l ht).1 hh; omega
  have hq : Q l t = 2 := by have := (N_spec 2 l ht).2 h2; omega
  have hp := N0_pos l
  have h01 := N_mono l (show 0 ≤ 1 by omega)
  have h3 : 2 ≤ t := by
    have := N0_two l (by omega); omega
  refine ⟨by rw [occ_ins' l t h ht, hq], ?_, ?_, ?_⟩ <;> rw [N_ins l h ht, hq]
  · simp
  · simp
  · simp; intro h3
    have : t = 2 := by omega
    subst this; simp; omega

theorem site3 (l : List ℕ) (h : ∀ y ∈ l, y < l.length) {t : ℕ} (ht : t ≤ l.length)
    (h2 : N 2 l ≤ t) : 3 ≤ occ (ins l t) := by
  have hq2 : ¬ Q l t ≤ 2 := fun hh => by have := (N_spec 2 l ht).1 hh; omega
  rw [occ_ins' l t h ht]; omega

theorem step {M : Type*} [AddCommMonoid M] (l : List ℕ) (h : ∀ y ∈ l, y < l.length)
    (F : ℕ → ℕ → ℕ → ℕ → M) (hF : ∀ o a b c, 3 ≤ o → F o a b c = 0) :
    ∑ t ∈ range (l.length + 1), F (occ (ins l t)) (N 0 (ins l t)) (N 1 (ins l t)) (N 2 (ins l t)) =
    (∑ t ∈ range (N 0 l), F (occ l) (if t = 0 then N 0 l + 1 else t + 1)
        (if t = 0 then N 1 l + 1 else if t = 1 then N 0 l + 1 else t + 1)
        (if t = 0 then N 2 l + 1 else if t = 1 then N 1 l + 1
          else if t = 2 then N 0 l + 1 else t + 1)) +
    (∑ t ∈ Ico (N 0 l) (N 1 l), F (occ l + 1) (N 0 l) (t + 1) (t + 1)) +
    (∑ t ∈ Ico (N 1 l) (N 2 l), F (occ l + 2) (N 0 l) (N 1 l) (t + 1)) := by
  have h01 := N_mono l (show 0 ≤ 1 by omega)
  have h12 := N_mono l (show 1 ≤ 2 by omega)
  have h2L := N_le 2 l
  rw [← Finset.sum_range_add_sum_Ico _ h2L, ← Finset.sum_range_add_sum_Ico _ h12,
    ← Finset.sum_range_add_sum_Ico _ h01]
  rw [Finset.sum_eq_zero (s := Ico (N 2 l) (l.length + 1)), add_zero]
  · congr 1; congr 1
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      obtain ⟨e1, e2, e3, e4⟩ := site0 l h (by omega) ht
      rw [e1, e2, e3, e4]
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_Ico] at ht
      obtain ⟨e1, e2, e3, e4⟩ := site1 l h (by omega) ht.1 ht.2
      rw [e1, e2, e3, e4]
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_Ico] at ht
      obtain ⟨e1, e2, e3, e4⟩ := site2 l h (by omega) ht.1 ht.2
      rw [e1, e2, e3, e4]
  · intro t ht
    rw [Finset.mem_Ico] at ht
    exact hF _ _ _ _ (site3 l h (by omega) ht.1)


def a0 (a t : ℕ) : ℕ := if t = 0 then a + 1 else t + 1
def b0 (a b t : ℕ) : ℕ := if t = 0 then b + 1 else if t = 1 then a + 1 else t + 1
def c0 (a b c t : ℕ) : ℕ :=
  if t = 0 then c + 1 else if t = 1 then b + 1 else if t = 2 then a + 1 else t + 1

section wsec
variable {R : Type*} [CommRing R]

def E (k : ℕ) (w : ℕ → ℕ → ℕ → ℕ) (L : ℕ) (h : ℕ → R) : R :=
  ∑ l ∈ S L, if occ l = k then (w (N 0 l) (N 1 l) (N 2 l) : R) * h (N 0 l) else 0

def Tw (h : ℕ → R) (a : ℕ) : R := ∑ b ∈ range a, h (b + 2)

theorem E_succ (k : ℕ) (hk : k ≤ 2) (w : ℕ → ℕ → ℕ → ℕ) (L : ℕ) (h : ℕ → R) :
    E k w (L + 1) h = ∑ l ∈ S L,
      ((if occ l = k then ∑ t ∈ range (N 0 l),
          (w (a0 (N 0 l) t) (b0 (N 0 l) (N 1 l) t) (c0 (N 0 l) (N 1 l) (N 2 l) t) : R) *
            h (a0 (N 0 l) t) else 0) +
       (if occ l + 1 = k then ∑ t ∈ Ico (N 0 l) (N 1 l), (w (N 0 l) (t + 1) (t + 1) : R) * h (N 0 l)
          else 0) +
       (if occ l + 2 = k then ∑ t ∈ Ico (N 1 l) (N 2 l), (w (N 0 l) (N 1 l) (t + 1) : R) * h (N 0 l)
          else 0)) := by
  unfold E
  rw [sum_S_succ]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hs := step l (S_lt hl) (fun o a b c => if o = k then (w a b c : R) * h a else 0)
    (fun o a b c ho => if_neg (by omega))
  rw [S_length hl] at hs
  rw [hs]
  simp only [a0, b0, c0]
  congr 1; congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp
  · split_ifs <;> simp

theorem sum3 {M : Type*} [AddCommMonoid M] (f : ℕ → M) (hf : ∀ t, 3 ≤ t → f t = 0) (a : ℕ) :
    ∑ t ∈ range a, f t =
      (if 0 < a then f 0 else 0) + (if 1 < a then f 1 else 0) + (if 2 < a then f 2 else 0) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, ih]
    rcases a with _ | _ | _ | a
    · simp
    · simp
    · simp
    · rw [hf (a + 1 + 1 + 1) (by omega)]; simp

theorem fs_w1 (h : ℕ → R) (a : ℕ) (ha : 1 ≤ a) :
    ∑ t ∈ range a, ((fun _ _ _ => 1 : ℕ → ℕ → ℕ → ℕ) (a0 a t) (b0 a b t) (c0 a b c t) : R) *
      h (a0 a t) = Tw h a := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [sum_range_succ', Tw, sum_range_succ]
  simp only [a0, Nat.cast_one, one_mul, if_true, Nat.add_one_ne_zero, if_false]

theorem fs_A1 (h : ℕ → R) (a b c : ℕ) (ha : 1 ≤ a) :
    ∑ t ∈ range a, ((fun a b _ => b - a : ℕ → ℕ → ℕ → ℕ) (a0 a t) (b0 a b t) (c0 a b c t) : R) *
      h (a0 a t) = ((b - a : ℕ) : R) * h (a + 1) + ((a - 1 : ℕ) : R) * h 2 := by
  rw [sum3]
  · simp only [a0, b0]
    rcases a with _ | _ | a
    · omega
    · simp
    · simp
  · intro t ht; simp only [a0, b0]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp

theorem fs_Sg (h : ℕ → R) (a b c : ℕ) (ha : 1 ≤ a) :
    ∑ t ∈ range a,
      ((fun a b _ => (b - a + 1).choose 2 : ℕ → ℕ → ℕ → ℕ) (a0 a t) (b0 a b t) (c0 a b c t) : R) *
      h (a0 a t) = (((b - a + 1).choose 2 : ℕ) : R) * h (a + 1) + ((a.choose 2 : ℕ) : R) * h 2 := by
  rw [sum3]
  · simp only [a0, b0]
    rcases a with _ | _ | a
    · omega
    · simp
    · simp [Nat.choose]; ring
  · intro t ht; simp only [a0, b0]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp

theorem fs_A2 (h : ℕ → R) (a b c : ℕ) (ha : 1 ≤ a) (hab : a = 1 → b = a) :
    ∑ t ∈ range a,
      ((fun _ b c => c - b : ℕ → ℕ → ℕ → ℕ) (a0 a t) (b0 a b t) (c0 a b c t) : R) * h (a0 a t) =
      ((c - b : ℕ) : R) * h (a + 1) + ((b - a : ℕ) : R) * h 2 + ((a - 2 : ℕ) : R) * h 3 := by
  rw [sum3]
  · simp only [a0, b0, c0]
    rcases a with _ | _ | _ | a
    · omega
    · rw [hab rfl]; simp
    · simp
    · simp
  · intro t ht; simp only [a0, b0, c0]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
    simp


theorem N1_of_N0 {L : ℕ} {l : List ℕ} (hl : l ∈ S L) (h : N 0 l = 1) : N 1 l = 1 := by
  have h1 := N_mono l (show 0 ≤ 1 by omega)
  have h2 := N_le 1 l
  by_cases hL : 1 ≤ l.length
  · have := N0_two l hL; omega
  · omega

theorem ico_one (a b : ℕ) (x : R) :
    ∑ t ∈ Ico a b, ((1 : ℕ) : R) * x = ((b - a : ℕ) : R) * x := by
  simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

theorem sum_succ_choose (m : ℕ) : ∑ j ∈ range m, (j + 1) = (m + 1).choose 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.choose_succ_succ (m + 1), Nat.choose_one_right]; ring

theorem ico_A (a b : ℕ) (hab : a ≤ b) (x : R) :
    ∑ t ∈ Ico a b, ((t + 1 - a : ℕ) : R) * x = (((b - a + 1).choose 2 : ℕ) : R) * x := by
  rw [← Finset.sum_mul, Finset.sum_Ico_eq_sum_range, ← sum_succ_choose, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; omega

def w1 : ℕ → ℕ → ℕ → ℕ := fun _ _ _ => 1
def wA : ℕ → ℕ → ℕ → ℕ := fun a b _ => b - a
def wS : ℕ → ℕ → ℕ → ℕ := fun a b _ => (b - a + 1).choose 2
def wB : ℕ → ℕ → ℕ → ℕ := fun _ b c => c - b

theorem R_g (L : ℕ) (h : ℕ → R) : E 0 w1 (L + 1) h = E 0 w1 L (Tw h) := by
  rw [E_succ 0 (by norm_num)]
  unfold E
  refine Finset.sum_congr rfl fun l hl => ?_
  have x1 : ¬ occ l + 1 = 0 := by omega
  have x2 : ¬ occ l + 2 = 0 := by omega
  simp only [x1, x2, ↓reduceIte, add_zero]
  split_ifs
  · exact (fs_w1 h _ (N0_pos l) (b := N 1 l) (c := N 2 l)).trans (by simp [w1])
  · rfl

theorem R_A1 (L : ℕ) (h : ℕ → R) :
    E 0 wA (L + 1) h = E 0 wA L (fun a => h (a + 1)) +
      h 2 * E 0 w1 L (fun a => ((a - 1 : ℕ) : R)) := by
  rw [E_succ 0 (by norm_num)]
  unfold E
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  have x1 : ¬ occ l + 1 = 0 := by omega
  have x2 : ¬ occ l + 2 = 0 := by omega
  simp only [x1, x2, ↓reduceIte, add_zero]
  split_ifs
  · rw [show wA = (fun a b _ => b - a : ℕ → ℕ → ℕ → ℕ) from rfl, fs_A1 h _ _ (N 2 l) (N0_pos l)]
    simp [w1]; ring
  · simp

theorem R_Sg (L : ℕ) (h : ℕ → R) :
    E 0 wS (L + 1) h = E 0 wS L (fun a => h (a + 1)) +
      h 2 * E 0 w1 L (fun a => ((a.choose 2 : ℕ) : R)) := by
  rw [E_succ 0 (by norm_num)]
  unfold E
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  have x1 : ¬ occ l + 1 = 0 := by omega
  have x2 : ¬ occ l + 2 = 0 := by omega
  simp only [x1, x2, ↓reduceIte, add_zero]
  split_ifs
  · rw [show wS = (fun a b _ => (b - a + 1).choose 2 : ℕ → ℕ → ℕ → ℕ) from rfl,
      fs_Sg h _ _ (N 2 l) (N0_pos l)]
    simp [w1]; ring
  · simp

theorem R_A2 (L : ℕ) (h : ℕ → R) :
    E 0 wB (L + 1) h = E 0 wB L (fun a => h (a + 1)) + h 2 * E 0 wA L (fun _ => 1) +
      h 3 * E 0 w1 L (fun a => ((a - 2 : ℕ) : R)) := by
  rw [E_succ 0 (by norm_num)]
  unfold E
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  have x1 : ¬ occ l + 1 = 0 := by omega
  have x2 : ¬ occ l + 2 = 0 := by omega
  simp only [x1, x2, ↓reduceIte, add_zero]
  split_ifs
  · rw [show wB = (fun _ b c => c - b : ℕ → ℕ → ℕ → ℕ) from rfl,
      fs_A2 h _ _ _ (N0_pos l) (fun e => by rw [e, N1_of_N0 hl e])]
    simp [w1, wA]; ring
  · simp

theorem R_f1 (L : ℕ) (h : ℕ → R) :
    E 1 w1 (L + 1) h = E 1 w1 L (Tw h) + E 0 wA L h := by
  rw [E_succ 1 (by norm_num)]
  unfold E
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h01 := N_mono l (show 0 ≤ 1 by omega)
  have x2 : ¬ occ l + 2 = 1 := by omega
  simp only [x2, ↓reduceIte, add_zero]
  by_cases h0 : occ l = 0
  · have y1 : ¬ occ l = 1 := by omega
    have y2 : occ l + 1 = 1 := by omega
    simp only [y1, y2, h0, ↓reduceIte, zero_add]
    simp [w1, wA, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  · have y2 : ¬ occ l + 1 = 1 := by omega
    simp only [y2, h0, ↓reduceIte, add_zero]
    split_ifs
    · exact (fs_w1 h _ (N0_pos l) (b := N 1 l) (c := N 2 l)).trans (by simp [w1])
    · rfl

theorem R_B1 (L : ℕ) (h : ℕ → R) :
    E 1 wA (L + 1) h = E 1 wA L (fun a => h (a + 1)) +
      h 2 * E 1 w1 L (fun a => ((a - 1 : ℕ) : R)) + E 0 wS L h := by
  rw [E_succ 1 (by norm_num)]
  unfold E
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h01 := N_mono l (show 0 ≤ 1 by omega)
  have x2 : ¬ occ l + 2 = 1 := by omega
  simp only [x2, ↓reduceIte, add_zero]
  by_cases h0 : occ l = 0
  · have y1 : ¬ occ l = 1 := by omega
    have y2 : occ l + 1 = 1 := by omega
    simp only [y1, y2, h0, ↓reduceIte, zero_add, mul_zero]
    simp only [wA, wS, Nat.zero_ne_one, ↓reduceIte, zero_add, mul_zero]
    exact ico_A (R := R) _ _ h01 _
  · have y2 : ¬ occ l + 1 = 1 := by omega
    simp only [y2, h0, ↓reduceIte, add_zero]
    split_ifs
    · rw [show wA = (fun a b _ => b - a : ℕ → ℕ → ℕ → ℕ) from rfl, fs_A1 h _ _ (N 2 l) (N0_pos l)]
      simp [w1]; ring
    · simp

theorem R_f2 (L : ℕ) (h : ℕ → R) :
    E 2 w1 (L + 1) h = E 2 w1 L (Tw h) + E 1 wA L h + E 0 wB L h := by
  rw [E_succ 2 (by norm_num)]
  unfold E
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h01 := N_mono l (show 0 ≤ 1 by omega)
  by_cases h0 : occ l = 0
  · have y1 : ¬ occ l = 1 := by omega
    have y2 : ¬ occ l = 2 := by omega
    have y3 : ¬ occ l + 1 = 2 := by omega
    have y4 : occ l + 2 = 2 := by omega
    simp only [y1, y2, y3, y4, h0, ↓reduceIte, zero_add]
    simp [w1, wB, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  by_cases h1 : occ l = 1
  · have y2 : ¬ occ l = 2 := by omega
    have y3 : occ l + 1 = 2 := by omega
    have y4 : ¬ occ l + 2 = 2 := by omega
    simp only [y2, y3, y4, h0, h1, ↓reduceIte, zero_add, add_zero]
    simp [w1, wA, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  · have y3 : ¬ occ l + 1 = 2 := by omega
    have y4 : ¬ occ l + 2 = 2 := by omega
    simp only [y3, y4, h0, h1, ↓reduceIte, add_zero]
    split_ifs
    · exact (fs_w1 h _ (N0_pos l) (b := N 1 l) (c := N 2 l)).trans (by simp [w1])
    · rfl


end wsec

open Finset PowerSeries


noncomputable def cs : PowerSeries ℤ := PowerSeries.mk fun n => (catalan n : ℤ)

theorem cs_eq : cs = 1 + X * cs ^ 2 := by
  ext n
  rcases n with _ | n
  · simp [cs]
  · rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (by omega), zero_add, pow_two, coeff_mul]
    simp only [cs, coeff_mk]
    rw [catalan_succ']
    push_cast; rfl

theorem cs_T (a : ℕ) : X * Tw (fun b => cs ^ b) a = cs ^ a - 1 := by
  induction a with
  | zero => simp [Tw]
  | succ a ih =>
    rw [Tw, sum_range_succ, mul_add, ← Tw, ih]
    linear_combination (-(cs ^ a)) * cs_eq

noncomputable def D (s : ℕ → PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun k => ∑ i ∈ range (k + 1), coeff (k - i) (s i)

theorem D_unfold (s : ℕ → PowerSeries ℤ) : D s = s 0 + X * D (fun i => s (i + 1)) := by
  ext k
  rcases k with _ | k
  · simp [D]
  · rw [map_add, coeff_succ_X_mul]
    simp only [D, coeff_mk]
    rw [sum_range_succ']
    simp only [Nat.sub_zero, add_comm]
    congr 1
    refine sum_congr rfl fun i _ => by rw [show k + 1 - (i + 1) = k - i by omega]

theorem D_uniq (Y s : ℕ → PowerSeries ℤ) (h : ∀ L, Y L = s L + X * Y (L + 1)) :
    Y 0 = D s := by
  have key : ∀ k L, coeff k (Y L) = ∑ i ∈ range (k + 1), coeff (k - i) (s (L + i)) := by
    intro k
    induction k with
    | zero => intro L; rw [h L]; simp
    | succ k ih =>
      intro L
      rw [h L, map_add, coeff_succ_X_mul, ih, sum_range_succ' _ (k + 1)]
      simp only [Nat.sub_zero, add_zero]
      rw [add_comm]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [show L + 1 + i = L + (i + 1) by ring, show k + 1 - (i + 1) = k - i by omega]
  ext k
  rw [key k 0]
  simp [D]

theorem D_add (s t : ℕ → PowerSeries ℤ) : D (fun i => s i + t i) = D s + D t := by
  ext k; simp [D, sum_add_distrib]

theorem D_sub (s t : ℕ → PowerSeries ℤ) : D (fun i => s i - t i) = D s - D t := by
  ext k; simp [D, sum_sub_distrib]

theorem D_mul (P : PowerSeries ℤ) (s : ℕ → PowerSeries ℤ) :
    D (fun i => P * s i) = P * D s := by
  have := D_uniq (fun L => P * D (fun i => s (L + i))) (fun L => P * s L) (fun L => by
    rw [D_unfold (fun i => s (L + i))]
    simp only [add_zero]
    rw [show (fun i => s (L + (i + 1))) = fun i => s (L + 1 + i) from
      funext fun i => by ring_nf]
    ring)
  rw [← this]; simp

theorem D_const (c : ℕ → ℤ) (k : ℕ) : coeff k (D (fun i => C (c i))) = c k := by
  simp only [D, coeff_mk, coeff_C]
  rw [sum_eq_single k]
  · simp
  · intro b hb hne; rw [if_neg]; simp at hb; omega
  · intro hk; simp at hk

theorem shiftD (Ψ src : ℕ → PowerSeries ℤ) (h : ∀ L, Ψ (L + 1) = cs * Ψ L + src L) :
    D Ψ = cs * (Ψ 0 + X * D src) := by
  have e := D_unfold Ψ
  simp only [h] at e
  rw [D_add, D_mul] at e
  linear_combination cs * e - D Ψ * cs_eq

theorem tD (Ψ n src : ℕ → PowerSeries ℤ) (h : ∀ L, X * Ψ (L + 1) = Ψ L - n L + X * src L) :
    D n = Ψ 0 + X * D src := by
  have := D_uniq Ψ (fun L => n L - X * src L) (fun L => by linear_combination -(h L))
  rw [this, D_sub, D_mul]; ring


open Finset PowerSeries


def cnt (k : ℕ) (w : ℕ → ℕ → ℕ → ℕ) (f : ℕ → ℕ) (L : ℕ) : ℕ :=
  ∑ l ∈ S L, if occ l = k then w (N 0 l) (N 1 l) (N 2 l) * f (N 0 l) else 0

section
variable {R : Type*} [CommRing R]

theorem E_nat (k : ℕ) (w : ℕ → ℕ → ℕ → ℕ) (f : ℕ → ℕ) (L : ℕ) :
    E k w L (fun a => ((f a : ℕ) : R)) = (cnt k w f L : R) := by
  unfold E cnt; push_cast; refine sum_congr rfl fun l _ => ?_; split_ifs <;> simp

theorem E_one (k : ℕ) (w : ℕ → ℕ → ℕ → ℕ) (L : ℕ) :
    E k w L (fun _ => (1 : R)) = (cnt k w (fun _ => 1) L : R) := by
  rw [← E_nat]; simp

theorem E_mulc (P : R) (k : ℕ) (w : ℕ → ℕ → ℕ → ℕ) (L : ℕ) (h : ℕ → R) :
    E k w L (fun a => P * h a) = P * E k w L h := by
  unfold E; rw [mul_sum]; refine sum_congr rfl fun l _ => ?_; split_ifs <;> ring

theorem E_subf (k : ℕ) (w : ℕ → ℕ → ℕ → ℕ) (L : ℕ) (h h' : ℕ → R) :
    E k w L (fun a => h a - h' a) = E k w L h - E k w L h' := by
  unfold E; rw [← sum_sub_distrib]; refine sum_congr rfl fun l _ => ?_; split_ifs <;> ring

theorem T_one : Tw (fun _ => (1 : R)) = fun a => ((a : ℕ) : R) := by
  funext a; simp [Tw]

theorem sum_b2 (a : ℕ) : ∑ b ∈ range a, (b + 2) = a.choose 2 + 2 * a := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right]; ring

theorem T_id : Tw (fun a => ((a : ℕ) : R)) = fun a => (((a.choose 2 + 2 * a : ℕ)) : R) := by
  funext a; unfold Tw; rw [← sum_b2]; push_cast; rfl

theorem XT (k : ℕ) (w : ℕ → ℕ → ℕ → ℕ) (L : ℕ) :
    X * E k w L (Tw (fun b => cs ^ b)) = E k w L (fun a => cs ^ a) - ((cnt k w (fun _ => 1) L : ℕ) : PowerSeries ℤ) := by
  rw [← E_mulc, ← E_one, ← E_subf]
  congr 1; funext a; exact cs_T a

theorem Eshift (k : ℕ) (w : ℕ → ℕ → ℕ → ℕ) (L : ℕ) :
    E k w L (fun a => cs ^ (a + 1)) = cs * E k w L (fun a => cs ^ a) := by
  rw [← E_mulc]; congr 1; funext a; ring
end

theorem N_nil (v : ℕ) : N v [] = 1 := by simp [N, Q, inv]

theorem E_zero {R : Type*} [CommRing R] (k : ℕ) (w : ℕ → ℕ → ℕ → ℕ) (h : ℕ → R) :
    E k w 0 h = if 0 = k then (w 1 1 1 : R) * h 1 else 0 := by
  simp [E, S, occ, N_nil]

theorem cnt_zero (k : ℕ) (w : ℕ → ℕ → ℕ → ℕ) (f : ℕ → ℕ) :
    cnt k w f 0 = if 0 = k then w 1 1 1 * f 1 else 0 := by
  simp [cnt, S, occ, N_nil]

theorem cnt_congr (k : ℕ) (w : ℕ → ℕ → ℕ → ℕ) (f f' : ℕ → ℕ) (L : ℕ)
    (h : ∀ a, 1 ≤ a → f a = f' a) : cnt k w f L = cnt k w f' L := by
  unfold cnt; refine sum_congr rfl fun l _ => ?_; rw [h _ (N0_pos l)]

theorem cnt_add (k : ℕ) (w : ℕ → ℕ → ℕ → ℕ) (f f' : ℕ → ℕ) (L : ℕ) :
    cnt k w (fun a => f a + f' a) L = cnt k w f L + cnt k w f' L := by
  unfold cnt; rw [← sum_add_distrib]; refine sum_congr rfl fun l _ => ?_; split_ifs <;> ring

theorem cnt_mul (k : ℕ) (w : ℕ → ℕ → ℕ → ℕ) (c : ℕ) (f : ℕ → ℕ) (L : ℕ) :
    cnt k w (fun a => c * f a) L = c * cnt k w f L := by
  unfold cnt; rw [mul_sum]; refine sum_congr rfl fun l _ => ?_; split_ifs <;> ring

theorem cnt_ind1 (L : ℕ) : cnt 0 w1 (fun a => if a = 1 then 1 else 0) L = if L = 0 then 1 else 0 := by
  rcases L with _ | L
  · simp [cnt_zero, w1]
  · unfold cnt
    rw [if_neg (by omega)]
    refine sum_eq_zero fun l hl => ?_
    have := N0_two l (by rw [S_length hl]; omega)
    simp only [show ¬ N 0 l = 1 by omega, ↓reduceIte, mul_zero, ite_self]

/-! Number relations. -/

theorem n_mom (L : ℕ) : cnt 0 w1 (fun _ => 1) (L + 1) = cnt 0 w1 id L := by
  have := R_g (R := ℤ) L (fun _ => 1)
  rw [E_one, T_one, E_nat] at this; exact_mod_cast this

theorem n_m1 (L : ℕ) : cnt 0 w1 (fun a => a - 1) L + cnt 0 w1 (fun _ => 1) L = cnt 0 w1 id L := by
  rw [← cnt_add]; exact cnt_congr _ _ _ _ _ fun a ha => by simp; omega

theorem n_sg (L : ℕ) :
    cnt 0 w1 (fun a => a.choose 2) L + 2 * cnt 0 w1 id L = cnt 0 w1 (fun _ => 1) (L + 2) := by
  have h1 := R_g (R := ℤ) (L + 1) (fun _ => 1)
  have h2 := R_g (R := ℤ) L (Tw fun _ => 1)
  rw [h2, T_one, T_id, E_nat, E_one] at h1
  have h3 : cnt 0 w1 (fun _ => 1) (L + 2) = cnt 0 w1 (fun a => a.choose 2 + 2 * a) L := by
    exact_mod_cast h1
  rw [h3, cnt_add, cnt_mul]; rfl

theorem n_ga (L : ℕ) :
    cnt 0 w1 (fun a => a - 2) L + 2 * cnt 0 w1 (fun _ => 1) L =
      cnt 0 w1 id L + (if L = 0 then 1 else 0) := by
  rw [← cnt_ind1, ← cnt_mul, ← cnt_add, ← cnt_add]
  exact cnt_congr _ _ _ _ _ fun a ha => by simp only [id]; split_ifs <;> omega

theorem n_A1 (L : ℕ) :
    cnt 0 wA (fun _ => 1) (L + 1) = cnt 0 wA (fun _ => 1) L + cnt 0 w1 (fun a => a - 1) L := by
  have := R_A1 (R := ℤ) L (fun _ => 1)
  rw [E_one, E_one, E_nat, one_mul] at this; exact_mod_cast this

theorem n_f1 (L : ℕ) :
    cnt 1 w1 (fun _ => 1) (L + 1) = cnt 1 w1 id L + cnt 0 wA (fun _ => 1) L := by
  have := R_f1 (R := ℤ) L (fun _ => 1)
  rw [E_one, T_one, E_nat, E_one] at this; exact_mod_cast this

theorem n_mu (L : ℕ) :
    cnt 1 w1 (fun a => a - 1) L + cnt 1 w1 (fun _ => 1) L = cnt 1 w1 id L := by
  rw [← cnt_add]; exact cnt_congr _ _ _ _ _ fun a ha => by simp; omega


open Finset PowerSeries


noncomputable def nn (k : ℕ) (w : ℕ → ℕ → ℕ → ℕ) (f : ℕ → ℕ) : ℕ → PowerSeries ℤ :=
  fun L => ((cnt k w f L : ℕ) : PowerSeries ℤ)

noncomputable def P (k : ℕ) (w : ℕ → ℕ → ℕ → ℕ) : ℕ → PowerSeries ℤ :=
  fun L => E k w L (fun a => cs ^ a)

theorem D_zero : D (fun _ => 0) = 0 := by ext k; simp [D]

theorem D_nat (c : ℕ → ℕ) (k : ℕ) : coeff k (D (fun i => ((c i : ℕ) : PowerSeries ℤ))) = c k := by
  have : (fun i => ((c i : ℕ) : PowerSeries ℤ)) = fun i => C ((c i : ℤ)) :=
    funext fun i => (map_natCast C (c i)).symm
  rw [this, D_const]

theorem P_zero (k : ℕ) (w : ℕ → ℕ → ℕ → ℕ) : P k w 0 = if 0 = k then (w 1 1 1 : PowerSeries ℤ) * cs else 0 := by
  simp [P, E_zero]

theorem Dg : D (nn 0 w1 (fun _ => 1)) = cs := by
  have := tD (P 0 w1) (nn 0 w1 (fun _ => 1)) (fun _ => 0) (fun L => by
    simp only [P, nn, mul_zero, add_zero]; rw [R_g, XT])
  rw [this, D_zero, P_zero]; simp [w1]

theorem cat_col (L : ℕ) : cnt 0 w1 (fun _ => 1) L = catalan L := by
  have := congrArg (coeff L) Dg
  unfold nn at this; rw [D_nat] at this
  simp only [cs, coeff_mk] at this
  exact_mod_cast this

theorem X_cancel {a b : PowerSeries ℤ} (h : X * a = X * b) : a = b :=
  mul_left_cancel₀ X_ne_zero h

theorem Dmom : D (nn 0 w1 id) = cs ^ 2 := by
  apply X_cancel
  have e := D_unfold (nn 0 w1 (fun _ => 1))
  have : (fun i => nn 0 w1 (fun _ => 1) (i + 1)) = nn 0 w1 id := funext fun i => by
    simp only [nn]; rw [n_mom]
  rw [this, Dg] at e
  have h0 : nn 0 w1 (fun _ => 1) 0 = 1 := by simp [nn, cnt_zero, w1]
  rw [h0] at e
  linear_combination -e + cs_eq

theorem Dm1 : D (nn 0 w1 (fun a => a - 1)) = cs ^ 2 - cs := by
  have : nn 0 w1 (fun a => a - 1) = fun L => nn 0 w1 id L - nn 0 w1 (fun _ => 1) L :=
    funext fun L => by simp only [nn]; rw [← n_m1 L]; push_cast; ring
  rw [this, D_sub, Dmom, Dg]

theorem PA1_rec (L : ℕ) : P 0 wA (L + 1) = cs * P 0 wA L + cs ^ 2 * nn 0 w1 (fun a => a - 1) L := by
  simp only [P, nn]; rw [R_A1, Eshift, E_nat]

theorem DPA1 : D (P 0 wA) = X * cs ^ 3 * (cs ^ 2 - cs) := by
  rw [shiftD _ _ PA1_rec, D_mul, Dm1, P_zero]; simp [wA]; ring

theorem Pf1_rec (L : ℕ) :
    X * P 1 w1 (L + 1) = P 1 w1 L - nn 1 w1 (fun _ => 1) L + X * P 0 wA L := by
  simp only [P, nn]; rw [R_f1, mul_add, XT]

theorem Df1 : D (nn 1 w1 (fun _ => 1)) = X ^ 2 * cs ^ 3 * (cs ^ 2 - cs) := by
  rw [tD _ _ _ Pf1_rec, DPA1, P_zero]; simp; ring

theorem f1_lin : X ^ 2 * D (nn 1 w1 (fun _ => 1)) =
    cs - 1 - 4 * X * cs + 3 * X + 3 * X ^ 2 * cs - X ^ 2 := by
  rw [Df1]
  linear_combination (-(X ^ 3 * cs ^ 3 + X ^ 2 - 3 * X + cs ^ 2 * (-X ^ 3 + X ^ 2) +
    cs * (-2 * X ^ 2 + X) + 1)) * cs_eq

theorem col1_cat (n : ℕ) (hn : 1 ≤ n) :
    (cnt 1 w1 (fun _ => 1) n : ℤ) = catalan (n + 2) - 4 * catalan (n + 1) + 3 * catalan n := by
  have := congrArg (coeff (n + 2)) f1_lin
  unfold nn at this
  rw [coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel, D_nat] at this
  rw [this]
  rw [show (4 : PowerSeries ℤ) = C 4 from (map_ofNat C 4).symm,
    show (3 : PowerSeries ℤ) = C 3 from (map_ofNat C 3).symm]
  simp only [map_sub, map_add, mul_assoc, coeff_C_mul, coeff_one, coeff_X, coeff_X_pow,
    coeff_succ_X_mul, coeff_X_pow_mul', cs, coeff_mk]
  simp only [show n + 2 ≠ 0 by omega, show n + 2 ≠ 1 by omega, show n + 2 ≠ 2 by omega,
    show 2 ≤ n + 2 by omega, show n + 2 - 2 = n by omega, ↓reduceIte]
  ring


open Finset PowerSeries


theorem Dsg : D (nn 0 w1 (fun a => a.choose 2)) = cs ^ 3 - cs ^ 2 := by
  apply X_cancel; apply X_cancel
  have e1 := D_unfold (nn 0 w1 (fun _ => 1))
  have e2 := D_unfold (fun i => nn 0 w1 (fun _ => 1) (i + 1))
  have hs : nn 0 w1 (fun a => a.choose 2) =
      fun L => nn 0 w1 (fun _ => 1) (L + 1 + 1) - 2 * nn 0 w1 id L :=
    funext fun L => by simp only [nn]; rw [← n_sg L]; push_cast; ring
  rw [hs, D_sub, D_mul, Dmom]
  rw [Dg] at e1
  have h0 : nn 0 w1 (fun _ => 1) 0 = 1 := by simp [nn, cnt_zero, w1]
  have h1 : nn 0 w1 (fun _ => 1) 1 = 1 := by simp only [nn]; rw [cat_col]; simp
  simp only [h0, h1] at e1 e2
  rw [e2] at e1
  linear_combination -e1 + (X * cs + X + 1) * cs_eq

theorem D_delta : D (fun L => (((if L = 0 then 1 else 0 : ℕ)) : PowerSeries ℤ)) = 1 := by
  ext k; rw [D_nat, coeff_one]; split_ifs <;> simp

theorem Dga : D (nn 0 w1 (fun a => a - 2)) = cs ^ 2 - 2 * cs + 1 := by
  have hs : nn 0 w1 (fun a => a - 2) = fun L => (nn 0 w1 id L +
      (((if L = 0 then 1 else 0 : ℕ)) : PowerSeries ℤ)) - 2 * nn 0 w1 (fun _ => 1) L :=
    funext fun L => by simp only [nn]; rw [← Nat.cast_add, ← n_ga L]; push_cast; ring
  rw [hs, D_sub, D_add, D_mul, Dmom, D_delta, Dg]; ring

theorem DnA : D (nn 0 wA (fun _ => 1)) = X * (D (nn 0 wA (fun _ => 1)) + D (nn 0 w1 (fun a => a - 1))) := by
  have e := D_unfold (nn 0 wA (fun _ => 1))
  have hs : (fun i => nn 0 wA (fun _ => 1) (i + 1)) =
      fun L => nn 0 wA (fun _ => 1) L + nn 0 w1 (fun a => a - 1) L :=
    funext fun L => by simp only [nn]; rw [n_A1]; push_cast; ring
  have h0 : nn 0 wA (fun _ => 1) 0 = 0 := by simp [nn, cnt_zero, wA]
  rw [hs, D_add, h0, zero_add] at e
  exact e

theorem Df1s : D (fun L => nn 1 w1 (fun _ => 1) (L + 1)) = X * cs ^ 3 * (cs ^ 2 - cs) := by
  apply X_cancel
  have e := D_unfold (nn 1 w1 (fun _ => 1))
  have h0 : nn 1 w1 (fun _ => 1) 0 = 0 := by simp [nn, cnt_zero]
  rw [h0, zero_add, Df1] at e
  linear_combination -e

theorem Dmu : D (nn 1 w1 (fun a => a - 1)) = D (fun L => nn 1 w1 (fun _ => 1) (L + 1)) -
    D (nn 0 wA (fun _ => 1)) - D (nn 1 w1 (fun _ => 1)) := by
  have hs : nn 1 w1 (fun a => a - 1) = fun L => (nn 1 w1 (fun _ => 1) (L + 1) -
      nn 0 wA (fun _ => 1) L) - nn 1 w1 (fun _ => 1) L :=
    funext fun L => by
      simp only [nn]; rw [n_f1]
      have := n_mu L
      have : ((cnt 1 w1 (fun a => a - 1) L : ℕ) : PowerSeries ℤ) =
          ((cnt 1 w1 id L : ℕ) : PowerSeries ℤ) - ((cnt 1 w1 (fun _ => 1) L : ℕ) : PowerSeries ℤ) := by
        rw [← this]; push_cast; ring
      rw [this]; push_cast; ring
  rw [hs, D_sub, D_sub]

theorem PSg_rec (L : ℕ) :
    P 0 wS (L + 1) = cs * P 0 wS L + cs ^ 2 * nn 0 w1 (fun a => a.choose 2) L := by
  simp only [P, nn]; rw [R_Sg, Eshift, E_nat]

theorem PA2_rec (L : ℕ) : P 0 wB (L + 1) = cs * P 0 wB L +
    (cs ^ 2 * nn 0 wA (fun _ => 1) L + cs ^ 3 * nn 0 w1 (fun a => a - 2) L) := by
  simp only [P, nn]; rw [R_A2, Eshift, E_nat, E_one]; ring

theorem PB1_rec (L : ℕ) : P 1 wA (L + 1) = cs * P 1 wA L +
    (cs ^ 2 * nn 1 w1 (fun a => a - 1) L + P 0 wS L) := by
  simp only [P, nn]; rw [R_B1, Eshift, E_nat]; ring

theorem Pf2_rec (L : ℕ) : X * P 2 w1 (L + 1) =
    P 2 w1 L - nn 2 w1 (fun _ => 1) L + X * (P 1 wA L + P 0 wB L) := by
  simp only [P, nn]; rw [R_f2, mul_add, mul_add, XT]; ring

theorem Df2 : D (nn 2 w1 (fun _ => 1)) =
    X ^ 2 * cs * (cs ^ 2 * (X * cs ^ 3 * (cs ^ 2 - cs) - X ^ 2 * cs ^ 3 * (cs ^ 2 - cs)) +
      X * cs ^ 3 * (cs ^ 3 - cs ^ 2) + cs ^ 3 * (cs ^ 2 - 2 * cs + 1)) := by
  rw [tD _ _ _ Pf2_rec, D_add, shiftD _ _ PB1_rec, shiftD _ _ PA2_rec, D_add, D_add, D_mul,
    D_mul, D_mul, shiftD _ _ PSg_rec, D_mul, Dmu, Df1s, Df1, Dsg, Dga, P_zero, P_zero, P_zero,
    P_zero]
  simp [wS, wB]; ring

theorem f2_lin : X ^ 5 * D (nn 2 w1 (fun _ => 1)) =
    cs * (X - 6 * X ^ 2 + 10 * X ^ 3 - 5 * X ^ 4 + 3 * X ^ 5 - X ^ 6) +
      (-X + 5 * X ^ 2 - 6 * X ^ 3 + 2 * X ^ 4 - 2 * X ^ 5) := by
  rw [Df2]
  linear_combination (X^8*cs^6 - X^8*cs^5 - X^7*cs^6 + X^7*cs^5 - X^7*cs^4 + X^7*cs^3 -
    X^6*cs^5 + X^6*cs^4 + X^6*cs^2 - X^6*cs - X^5*cs^4 + 2*X^5*cs^3 - X^5*cs^2 + X^5*cs -
    2*X^5 - X^4*cs^3 + 3*X^4*cs^2 - 3*X^4*cs + 2*X^4 - X^3*cs^2 + 4*X^3*cs - 6*X^3 -
    X^2*cs + 5*X^2 - X) * cs_eq


open Finset PowerSeries


theorem count_eq (n k : ℕ) :
    (univ.filter fun p : Equiv.Perm (Fin n) => occ321 p = k).card = cnt k w1 (fun _ => 1) n := by
  rw [card_filter]
  have := sum_bridge n (fun o => if o = k then 1 else 0)
  rw [this, cnt]
  refine sum_congr rfl fun l _ => ?_
  simp [w1]

theorem cx (j n : ℕ) : coeff n (cs * X ^ j) = if j ≤ n then (catalan (n - j) : ℤ) else 0 := by
  rw [mul_comm, coeff_X_pow_mul']; simp [cs]

theorem f2_lin' : X ^ 5 * D (nn 2 w1 (fun _ => 1)) =
    cs * X ^ 1 - C 6 * (cs * X ^ 2) + C 10 * (cs * X ^ 3) - C 5 * (cs * X ^ 4) + C 3 * (cs * X ^ 5) -
      cs * X ^ 6 - X ^ 1 + C 5 * X ^ 2 - C 6 * X ^ 3 + C 2 * X ^ 4 - C 2 * X ^ 5 := by
  rw [f2_lin]; simp only [map_ofNat]; ring

theorem col2_cat (m : ℕ) :
    (cnt 2 w1 (fun _ => 1) (m + 1) : ℤ) = catalan (m + 5) - 6 * catalan (m + 4) +
      10 * catalan (m + 3) - 5 * catalan (m + 2) + 3 * catalan (m + 1) - catalan m := by
  have := congrArg (coeff (m + 6)) f2_lin'
  unfold nn at this
  rw [show m + 6 = (m + 1) + 5 by ring, coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel,
    D_nat] at this
  rw [this]
  simp only [map_sub, map_add, coeff_C_mul, cx, coeff_X_pow]
  simp only [show m + 1 + 5 ≠ 1 by omega, show m + 1 + 5 ≠ 2 by omega, show m + 1 + 5 ≠ 3 by omega,
    show m + 1 + 5 ≠ 4 by omega, show m + 1 + 5 ≠ 5 by omega,
    show 1 ≤ m + 1 + 5 by omega, show 2 ≤ m + 1 + 5 by omega, show 3 ≤ m + 1 + 5 by omega,
    show 4 ≤ m + 1 + 5 by omega, show 5 ≤ m + 1 + 5 by omega, show 6 ≤ m + 1 + 5 by omega,
    show m + 1 + 5 - 1 = m + 5 by omega, show m + 1 + 5 - 2 = m + 4 by omega,
    show m + 1 + 5 - 3 = m + 3 by omega, show m + 1 + 5 - 4 = m + 2 by omega,
    show m + 1 + 5 - 5 = m + 1 by omega, show m + 1 + 5 - 6 = m by omega, ↓reduceIte]
  ring

theorem cat_q (n : ℕ) : (catalan n : ℚ) = (n.centralBinom : ℚ) / (n + 1) := by
  rw [eq_div_iff (by positivity), ← succ_mul_catalan_eq_centralBinom]; push_cast; ring

theorem cb_q (n : ℕ) : ((n + 1).centralBinom : ℚ) = 2 * (2 * n + 1) * n.centralBinom / (n + 1) := by
  rw [eq_div_iff (by positivity)]
  have h := Nat.succ_mul_centralBinom_succ n
  have h' : ((n + 1 : ℕ) : ℚ) * ((n + 1).centralBinom : ℚ) = 2 * (2 * n + 1) * n.centralBinom := by
    exact_mod_cast h
  push_cast at h'; linarith

theorem ch_q (N k : ℕ) : (N.choose (k + 1) : ℚ) = N.choose k * ((N - k : ℕ) : ℚ) / (k + 1) := by
  rw [eq_div_iff (by positivity)]
  exact_mod_cast Nat.choose_succ_right_eq N k

theorem noonan (n : ℕ) : n * (univ.filter fun p : Equiv.Perm (Fin n) => occ321 p = 1).card =
    3 * (2 * n).choose (n + 3) := by
  rw [count_eq]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp
    · have := col1_cat 1 le_rfl
      simp [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose] at this
      simp; exact_mod_cast this
  have hc := col1_cat n (by omega)
  have key : ((n * cnt 1 w1 (fun _ => 1) n : ℕ) : ℚ) = ((3 * (2 * n).choose (n + 3) : ℕ) : ℚ) := by
    push_cast
    have hc' : (cnt 1 w1 (fun _ => 1) n : ℚ) =
        catalan (n + 2) - 4 * catalan (n + 1) + 3 * catalan n := by exact_mod_cast hc
    rw [hc', cat_q, cat_q, cat_q, cb_q (n + 1), cb_q n, ch_q, ch_q, ch_q,
      ← Nat.centralBinom_eq_two_mul_choose]
    rw [show 2 * n - n = n by omega, show 2 * n - (n + 1) = n - 1 by omega,
      show 2 * n - (n + 2) = n - 2 by omega]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring
  exact_mod_cast key

theorem noonan' (n : ℕ) (hn : 1 ≤ n) :
    (n + 3) * (univ.filter fun p : Equiv.Perm (Fin n) => occ321 p = 1).card =
      6 * (2 * n - 1).choose (n + 2) := by
  have h := noonan n
  set c := (univ.filter fun p : Equiv.Perm (Fin n) => occ321 p = 1).card with hcdef
  have h2 := Nat.add_one_mul_choose_eq (2 * n - 1) (n + 2)
  rw [show 2 * n - 1 + 1 = 2 * n by omega] at h2
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 * n by omega)
  calc 2 * n * ((n + 3) * c) = 2 * (n + 3) * (n * c) := by ring
    _ = 2 * (n + 3) * (3 * (2 * n).choose (n + 3)) := by rw [h]
    _ = 6 * ((2 * n).choose (n + 3) * (n + 2 + 1)) := by ring
    _ = 2 * n * (6 * (2 * n - 1).choose (n + 2)) := by rw [← h2]; ring

theorem fulmek (n : ℕ) (hn : 4 ≤ n) :
    2 * n * (2 * n - 1) * (n + 5) * (univ.filter fun p : Equiv.Perm (Fin n) => occ321 p = 2).card =
      (59 * n ^ 2 + 117 * n + 100) * (2 * n).choose (n - 4) := by
  rw [count_eq]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hc := col2_cat k
  have hsym : (2 * (k + 1)).choose (k + 1 - 4) = (2 * (k + 1)).choose (k + 5) := by
    rw [← Nat.choose_symm (show k + 1 - 4 ≤ 2 * (k + 1) by omega)]
    congr 1; omega
  rw [hsym]
  have key : ((2 * (k + 1) * (2 * (k + 1) - 1) * (k + 1 + 5) * cnt 2 w1 (fun _ => 1) (k + 1) : ℕ) : ℚ) =
      (((59 * (k + 1) ^ 2 + 117 * (k + 1) + 100) * (2 * (k + 1)).choose (k + 5) : ℕ) : ℚ) := by
    have hc' : (cnt 2 w1 (fun _ => 1) (k + 1) : ℚ) = catalan (k + 5) - 6 * catalan (k + 4) +
        10 * catalan (k + 3) - 5 * catalan (k + 2) + 3 * catalan (k + 1) - catalan k := by
      exact_mod_cast hc
    push_cast
    rw [hc', show k + 5 = (k + 4) + 1 by ring]
    rw [ch_q, ch_q (2 * (k + 1)) (k + 3), ch_q (2 * (k + 1)) (k + 2),
      ch_q (2 * (k + 1)) (k + 1), ← Nat.centralBinom_eq_two_mul_choose]
    rw [show 2 * (k + 1) - (k + 1) = k + 1 by omega, show 2 * (k + 1) - (k + 2) = k by omega,
      show 2 * (k + 1) - (k + 3) = k - 1 by omega, show 2 * (k + 1) - (k + 4) = k - 2 by omega,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    rw [cat_q, cat_q, cat_q, cat_q, cat_q, cat_q, cb_q (k + 4), cb_q (k + 3), cb_q (k + 2),
      cb_q (k + 1), cb_q k]
    push_cast
    field_simp
    ring
  exact_mod_cast key

theorem two_small (n : ℕ) (hn : n ≤ 3) :
    (univ.filter fun p : Equiv.Perm (Fin n) => occ321 p = 2).card = 0 := by
  rw [count_eq]
  rcases n with _ | m
  · simp [cnt_zero]
  · have hc := col2_cat m
    have hm : m ≤ 2 := by omega
    interval_cases m <;>
      simp [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose] at hc <;> exact_mod_cast hc

theorem catalan_col (n : ℕ) :
    (univ.filter fun p : Equiv.Perm (Fin n) => occ321 p = 0).card = catalan n := by
  rw [count_eq, cat_col]


open Finset


theorem sum_lt_j (n j k : ℕ) (hj : j ≤ n) :
    ∑ i ∈ range n, (if i < j ∧ j < k then 1 else 0) = if j < k then j else 0 := by
  split_ifs with h
  · rw [← card_filter]
    have : (range n).filter (fun i => i < j ∧ j < k) = range j := by
      ext i; simp; omega
    rw [this, card_range]
  · exact sum_eq_zero fun i _ => by rw [if_neg]; tauto

theorem sum_choose_two (n : ℕ) : ∑ k ∈ range n, k.choose 2 = n.choose 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ n 2]; ring

theorem sum_id_choose (k : ℕ) : ∑ j ∈ range k, j = k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, Nat.choose_succ_succ k 1, Nat.choose_one_right]; ring

theorem triples (n : ℕ) :
    (univ.filter fun t : Fin n × Fin n × Fin n => t.1 < t.2.1 ∧ t.2.1 < t.2.2).card = n.choose 3 := by
  rw [card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fin.lt_def]
  have e : ∀ f : ℕ → ℕ → ℕ → ℕ, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, f i j k =
      ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n, f i j k := by
    intro f
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, ∑ k ∈ range n, f i j k)]
    refine sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ k ∈ range n, f i j k)]
    refine sum_congr rfl fun j _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun k => f i j k)]
  rw [e (fun i j k => if i < j ∧ j < k then 1 else 0)]
  rw [sum_comm]
  rw [sum_congr rfl fun j _ => sum_comm]
  rw [sum_comm]
  rw [← sum_choose_two]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_congr rfl fun j hj => sum_lt_j n j k (by simp at hj; omega)]
  rw [← sum_id_choose, ← sum_filter]
  congr 1; ext j; simp at hk ⊢; omega

def A (n : ℕ) (a b c : Fin n) : ℕ :=
  (univ.filter fun p : Equiv.Perm (Fin n) => p a < p b ∧ p b < p c).card

theorem A_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b c : Fin n) :
    A n (σ a) (σ b) (σ c) = A n a b c := by
  unfold A
  refine card_bij (fun p _ => p * σ) ?_ ?_ ?_
  · intro p hp; simpa using hp
  · intro p _ q _ h; exact mul_right_cancel h
  · intro q hq
    refine ⟨q * σ⁻¹, ?_, by simp⟩
    simpa using hq

theorem A_s1 {n : ℕ} (x y z : Fin n) (hxz : z ≠ x) (hyz : z ≠ y) : A n y x z = A n x y z := by
  have := A_perm (Equiv.swap x y) x y z
  rwa [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxz hyz] at this

theorem A_s2 {n : ℕ} (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) : A n x z y = A n x y z := by
  have := A_perm (Equiv.swap y z) x y z
  rwa [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxy hxz] at this

theorem A_s3 {n : ℕ} (x y z : Fin n) (hyx : y ≠ x) (hyz : y ≠ z) : A n z y x = A n x y z := by
  have := A_perm (Equiv.swap x z) x y z
  rwa [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyx hyz] at this

theorem six (n : ℕ) (i j k : Fin n) (hij : i < j) (hjk : j < k) : 6 * A n k j i = n.factorial := by
  have hik : i < k := hij.trans hjk
  have e1 := A_s1 k j i hik.ne hij.ne
  have e2 := A_s2 k j i hjk.ne' hik.ne'
  have e3 := A_s3 k j i hjk.ne hij.ne'
  have e4 := A_s2 j k i hjk.ne hij.ne'
  have e5 := A_s1 k i j hjk.ne hij.ne'
  have hsum : A n k j i + A n j k i + A n k i j + A n i j k + A n j i k + A n i k j =
      n.factorial := by
    have hc : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by simp [Fintype.card_perm]
    rw [← hc, ← card_univ]
    simp only [A, card_filter, ← sum_add_distrib]
    rw [card_eq_sum_ones]
    refine sum_congr rfl fun p _ => ?_
    have a1 : p i ≠ p j := fun h => hij.ne (p.injective h)
    have a2 : p j ≠ p k := fun h => hjk.ne (p.injective h)
    have a3 : p i ≠ p k := fun h => hik.ne (p.injective h)
    simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at a1 a2 a3 ⊢
    split_ifs <;> omega
  omega

theorem mean (n : ℕ) : 6 * ∑ p : Equiv.Perm (Fin n), occ321 p = n.factorial * n.choose 3 := by
  simp only [occ321, card_filter]
  rw [sum_comm, mul_sum]
  rw [← triples, card_filter, mul_comm, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : t.1 < t.2.1 ∧ t.2.1 < t.2.2
  · rw [if_pos ht, one_mul, ← six n t.1 t.2.1 t.2.2 ht.1 ht.2, A, card_filter]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    simp only [ht, true_and]
  · rw [if_neg ht, zero_mul]
    rw [sum_eq_zero fun p _ => if_neg (fun h => ht ⟨h.1, h.2.1⟩), mul_zero]

theorem occ_le (n : ℕ) (p : Equiv.Perm (Fin n)) : occ321 p ≤ n.choose 3 := by
  rw [← triples, occ321]
  exact card_le_card fun t ht => by simp at ht ⊢; exact ⟨ht.1, ht.2.1⟩

theorem occ_rev (n : ℕ) : occ321 (Fin.revPerm : Equiv.Perm (Fin n)) = n.choose 3 := by
  rw [← triples, occ321]
  congr 1; ext t
  simp only [mem_filter, mem_univ, true_and, Fin.revPerm_apply, Fin.rev_lt_rev]
  constructor
  · intro h; exact ⟨h.1, h.2.1⟩
  · intro h; exact ⟨h.1, h.2, h.2, h.1⟩

theorem row_sum (n : ℕ) : ∑ k ∈ range (n.choose 3 + 1),
    (univ.filter fun p : Equiv.Perm (Fin n) => occ321 p = k).card = n.factorial := by
  have hc : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by simp [Fintype.card_perm]
  rw [← hc, ← card_univ, card_eq_sum_card_fiberwise (f := occ321) (t := range (n.choose 3 + 1))]
  intro p _; simp only [coe_range, Set.mem_Iio]; have := occ_le n p; omega


theorem choose3 (n : ℕ) : n * (n - 1) * (n - 2) / 6 = n.choose 3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  have h3 : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
    simp [Nat.descFactorial]; ring
  rw [← h3, h]; simp [Nat.factorial]

theorem parent (n : ℕ) (p : Equiv.Perm (Fin n)) : occ321 p = ∑ i, L p i * R p i ∧
    ∀ i : Fin n, R p i + (i.val + 1) = ((p i).val + 1) + L p i := by
  refine ⟨?_, fun i => ?_⟩
  · rw [occ321, card_eq_sum_card_fiberwise (f := fun t : Fin n × Fin n × Fin n => t.2.1) (t := univ) (by simp)]
    refine sum_congr rfl fun j _ => ?_
    rw [L, R, ← card_product]
    refine card_bij' (fun t _ => (t.1, t.2.2)) (fun x _ => (x.1, j, x.2)) ?_ ?_ ?_ (by simp)
    · rintro ⟨a, b, c⟩ h; simp at h ⊢; rw [← h.2]; tauto
    · rintro ⟨a, c⟩ h; simp at h ⊢; tauto
    · rintro ⟨a, b, c⟩ h; simp at h ⊢; exact h.2.symm
  · have e1 : (univ.filter (· < i)).card = i := by rw [← Fin.card_Iio]; congr 1; ext; simp
    have e2 : (univ.filter (fun j => p j < p i)).card = p i := by
      rw [← Fin.card_Iio, ← card_map p.toEmbedding]; congr 1; ext; simp [mem_map_equiv]
    have h1 := card_filter_add_card_filter_not (s := univ.filter (· < i)) (fun j => p j < p i)
    have h2 := card_filter_add_card_filter_not (s := univ.filter (fun j => p j < p i)) (· < i)
    rw [filter_filter, filter_filter, e1] at h1
    rw [filter_filter, filter_filter, e2] at h2
    rw [show univ.filter (fun j => p j < p i ∧ j < i) = univ.filter (fun j => j < i ∧ p j < p i) by ext; simp [and_comm],
      show univ.filter (fun j => p j < p i ∧ ¬j < i) = (univ.filter fun j => i < j ∧ p j < p i) by
        ext j; simp; exact ⟨fun h => ⟨lt_of_le_of_ne h.2 (by rintro rfl; exact lt_irrefl _ h.1), h.1⟩, fun h => ⟨h.2, h.1.le⟩⟩] at h2
    rw [show univ.filter (fun j => j < i ∧ ¬p j < p i) = (univ.filter fun j => j < i ∧ p i < p j) by
        ext j; simp; exact fun h => ⟨fun h' => lt_of_le_of_ne h' fun e => h.ne (p.injective e.symm), fun h' => h'.le⟩] at h1
    rw [L, R]
    omega

theorem mean_k (n : ℕ) : ∑ k ∈ range (n.choose 3 + 1), k * T n k = ∑ p : Equiv.Perm (Fin n), occ321 p := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (n.choose 3 + 1)) (g := occ321)
    (fun p _ => by simp only [mem_range]; have := occ_le n p; omega)]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr rfl fun p hp => (mem_filter.1 hp).2, sum_const, smul_eq_mul, mul_comm, T]


open Finset


/-- differences of the counters -/
def dN (v : ℕ) (l : List ℕ) : ℕ := N v l - N (v - 1) l

section master
variable {R : Type*} [CommRing R]

/-- weighted sums over the lists with exactly `o` occurrences -/
def E5 (o : ℕ) (W : ℕ → ℕ → ℕ → ℕ → ℕ → R) (L : ℕ) : R :=
  ∑ l ∈ S L, if occ l = o then W (N 0 l) (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) else 0

/-- `W` at level `o` reads only the differences `d_v` with `v ≤ 4 - o`. -/
def Lev (o : ℕ) (W : ℕ → ℕ → ℕ → ℕ → ℕ → R) : Prop :=
  ∀ a d1 d2 d3 d4 e1 e2 e3 e4 : ℕ, (1 ≤ 4 - o → d1 = e1) → (2 ≤ 4 - o → d2 = e2) →
    (3 ≤ 4 - o → d3 = e3) → (4 ≤ 4 - o → d4 = e4) → W a d1 d2 d3 d4 = W a e1 e2 e3 e4

/-- shape of the differences after an insertion that adds no occurrence, `t ≥ 1` -/
def Dz (a t v : ℕ) (d1 d2 d3 d4 : ℕ) : ℕ :=
  if v < t then 0 else if v = t then a - t else
    (if v - t = 1 then d1 else if v - t = 2 then d2 else if v - t = 3 then d3 else d4)

theorem split_range (l : List ℕ) {M : Type*} [AddCommMonoid M] (G : ℕ → M) :
    ∑ t ∈ range (l.length + 1), G t = ∑ t ∈ range (N 0 l), G t +
      ∑ t ∈ Ico (N 0 l) (N 1 l), G t + ∑ t ∈ Ico (N 1 l) (N 2 l), G t +
      ∑ t ∈ Ico (N 2 l) (N 3 l), G t + ∑ t ∈ Ico (N 3 l) (N 4 l), G t +
      ∑ t ∈ Ico (N 4 l) (l.length + 1), G t := by
  have h01 := N_mono l (show 0 ≤ 1 by omega)
  have h12 := N_mono l (show 1 ≤ 2 by omega)
  have h23 := N_mono l (show 2 ≤ 3 by omega)
  have h34 := N_mono l (show 3 ≤ 4 by omega)
  have h4L := N_le 4 l
  rw [← sum_range_add_sum_Ico _ h4L, ← sum_range_add_sum_Ico _ h34, ← sum_range_add_sum_Ico _ h23,
    ← sum_range_add_sum_Ico _ h12, ← sum_range_add_sum_Ico _ h01]

theorem Q_val (l : List ℕ) {t q : ℕ} (ht : t ≤ l.length) (h1 : q = 0 ∨ N (q - 1) l ≤ t)
    (h2 : t < N q l) : Q l t = q := by
  have a2 := (N_spec q l ht).2 h2
  rcases h1 with h | h
  · subst h; omega
  · have : ¬ Q l t ≤ q - 1 := fun hh => by have := (N_spec (q - 1) l ht).1 hh; omega
    omega


theorem N4_mono (l : List ℕ) : N 0 l ≤ N 1 l ∧ N 1 l ≤ N 2 l ∧ N 2 l ≤ N 3 l ∧ N 3 l ≤ N 4 l :=
  ⟨N_mono l (by omega), N_mono l (by omega), N_mono l (by omega), N_mono l (by omega)⟩

/-- the counters after inserting at a site with no new occurrence, `1 ≤ t` -/
theorem ins_z (l : List ℕ) (h : ∀ y ∈ l, y < l.length) {t : ℕ} (ht1 : 1 ≤ t) (ht : t < N 0 l)
    (v : ℕ) (hv : v ≤ 4) :
    N v (ins l t) = if t ≤ v then N (v - t) l + 1 else t + 1 := by
  have hl : t ≤ l.length := by have := N_le 0 l; omega
  have hq : Q l t = 0 := Q_val l hl (Or.inl rfl) ht
  rw [N_ins l h hl, hq]
  have hm := N4_mono l
  have : N (v - t) l ≥ N 0 l := N_mono l (Nat.zero_le _)
  split_ifs <;> omega

theorem ins_0 (l : List ℕ) (h : ∀ y ∈ l, y < l.length) (v : ℕ) : N v (ins l 0) = N v l + 1 := by
  rw [N_ins l h (Nat.zero_le _), Q_zero]; simp; omega

theorem dz_eq (l : List ℕ) (h : ∀ y ∈ l, y < l.length) {t : ℕ} (ht1 : 1 ≤ t) (ht : t < N 0 l)
    (v : ℕ) (hv1 : 1 ≤ v) (hv : v ≤ 4) :
    dN v (ins l t) = Dz (N 0 l) t v (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) := by
  have hm := N4_mono l
  have e := ins_z l h ht1 ht v hv
  have e' := ins_z l h ht1 ht (v - 1) (by omega)
  unfold dN Dz
  rw [e, e']
  rcases (show v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ 5 ≤ t by omega) with rfl | rfl | rfl | rfl | h5 <;>
  simp <;> (try split_ifs) <;> omega

/-- the counters after inserting at a site with `q ≥ 1` new occurrences -/
theorem ins_q (l : List ℕ) (h : ∀ y ∈ l, y < l.length) {q t : ℕ} (hq1 : 1 ≤ q)
    (h1 : N (q - 1) l ≤ t) (h2 : t < N q l) (v : ℕ) :
    N v (ins l t) = if v < q then N v l else t + 1 + (if t ≤ v then N (v - t) l - t else 0) := by
  have hl : t ≤ l.length := by have := N_le q l; omega
  rw [N_ins l h hl, Q_val l hl (Or.inr h1) h2]

theorem occ_q (l : List ℕ) (h : ∀ y ∈ l, y < l.length) {q t : ℕ}
    (h1 : q = 0 ∨ N (q - 1) l ≤ t) (h2 : t < N q l) : occ (ins l t) = occ l + q := by
  have hl : t ≤ l.length := by have := N_le q l; omega
  rw [occ_ins' l t h hl, Q_val l hl h1 h2]

theorem ins_qv (l : List ℕ) (h : ∀ y ∈ l, y < l.length) {q t : ℕ} (hq1 : 1 ≤ q)
    (h1 : N (q - 1) l ≤ t) (h2 : t < N q l) (v : ℕ) (hv : q ≤ v → v < t ∨ N (v - t) l ≤ t) :
    N v (ins l t) = if v < q then N v l else t + 1 := by
  rw [ins_q l h hq1 h1 h2]
  split_ifs with ha hb <;> try rfl
  · have := hv (by omega); omega

theorem dN_lt (l : List ℕ) (h : ∀ y ∈ l, y < l.length) {q t : ℕ} (hq1 : 1 ≤ q)
    (h1 : N (q - 1) l ≤ t) (h2 : t < N q l) {v : ℕ} (hv : v < q) :
    dN v (ins l t) = dN v l := by
  unfold dN
  rw [ins_qv l h hq1 h1 h2 v (by omega), ins_qv l h hq1 h1 h2 (v - 1) (by omega)]
  rw [if_pos hv, if_pos (by omega)]

theorem N0_q (l : List ℕ) (h : ∀ y ∈ l, y < l.length) {q t : ℕ} (hq1 : 1 ≤ q)
    (h1 : N (q - 1) l ≤ t) (h2 : t < N q l) : N 0 (ins l t) = N 0 l := by
  rw [ins_qv l h hq1 h1 h2 0 (by omega), if_pos (by omega)]

theorem dN_eq (l : List ℕ) (h : ∀ y ∈ l, y < l.length) {q t : ℕ} (hq1 : 1 ≤ q)
    (h1 : N (q - 1) l ≤ t) (h2 : t < N q l) :
    dN q (ins l t) = t + 1 - N (q - 1) l := by
  have hm := N_mono l (show q - 1 ≤ q by omega)
  have ht : 1 ≤ t := by have := N0_pos l; have := N_mono l (Nat.zero_le (q - 1)); omega
  unfold dN
  rw [ins_qv l h hq1 h1 h2 q (fun _ => Or.inr ((N_mono l (by omega)).trans h1)),
    ins_qv l h hq1 h1 h2 (q - 1) (by omega)]
  rw [if_neg (by omega), if_pos (by omega)]

theorem dN_gt (l : List ℕ) (h : ∀ y ∈ l, y < l.length) {q t : ℕ} (hq1 : 1 ≤ q)
    (h1 : N (q - 1) l ≤ t) (h2 : t < N q l) {v : ℕ} (hv : q < v)
    (hb : v < t ∨ N (v - t) l ≤ t) : dN v (ins l t) = 0 := by
  have ht : 1 ≤ t := by have := N0_pos l; have := N_mono l (Nat.zero_le (q - 1)); omega
  unfold dN
  rw [ins_qv l h hq1 h1 h2 v (fun _ => hb), ins_qv l h hq1 h1 h2 (v - 1) (fun _ => by
    rcases hb with hb | hb
    · omega
    · by_cases hvt : v - 1 < t
      · exact Or.inl hvt
      · exact Or.inr ((N_mono l (by omega)).trans hb))]
  rw [if_neg (by omega), if_neg (by omega)]; simp

def ev (W : ℕ → ℕ → ℕ → ℕ → ℕ → R) (x : List ℕ) : R :=
  W (N 0 x) (dN 1 x) (dN 2 x) (dN 3 x) (dN 4 x)

theorem E5_ev (o : ℕ) (W : ℕ → ℕ → ℕ → ℕ → ℕ → R) (L : ℕ) :
    E5 o W L = ∑ l ∈ S L, if occ l = o then ev W l else 0 := rfl

def TW (o : ℕ) (W : ℕ → ℕ → ℕ → ℕ → ℕ → R) (a d1 d2 d3 d4 : ℕ) : R :=
  W (a + 1) d1 d2 d3 d4 + ∑ t ∈ Ico 1 a, W (t + 1) 0 0 0 0 +
  ∑ t ∈ Ico 1 (5 - o), (if t < a then W (t + 1) (Dz a t 1 d1 d2 d3 d4) (Dz a t 2 d1 d2 d3 d4)
      (Dz a t 3 d1 d2 d3 d4) (Dz a t 4 d1 d2 d3 d4) - W (t + 1) 0 0 0 0 else 0)

def Q1 (W : ℕ → ℕ → ℕ → ℕ → ℕ → R) (a d1 _d2 _d3 _d4 : ℕ) : R := ∑ j ∈ range d1, W a (j + 1) 0 0 0
def Q2 (W : ℕ → ℕ → ℕ → ℕ → ℕ → R) (a d1 d2 _d3 _d4 : ℕ) : R := ∑ j ∈ range d2, W a d1 (j + 1) 0 0
def Q3 (W : ℕ → ℕ → ℕ → ℕ → ℕ → R) (a d1 d2 d3 _d4 : ℕ) : R := ∑ j ∈ range d3, W a d1 d2 (j + 1) 0
def Q4 (W : ℕ → ℕ → ℕ → ℕ → ℕ → R) (a d1 d2 d3 d4 : ℕ) : R := ∑ j ∈ range d4, W a d1 d2 d3 (j + 1)
def BW (W : ℕ → ℕ → ℕ → ℕ → ℕ → R) (a d1 _d2 _d3 _d4 : ℕ) : R :=
  if a = 2 then W 2 1 0 d1 0 - W 2 1 0 0 0 else 0

theorem sum_trunc (g : ℕ → R) (a M : ℕ) (hg : ∀ t, M ≤ t → g t = 0) :
    ∑ t ∈ Ico 1 a, g t = ∑ t ∈ Ico 1 M, if t < a then g t else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter_of_ne (p := fun t => t < M)
    (fun t _ ht => by by_contra hn; exact ht (hg t (by omega)))]
  congr 1; ext t; simp; omega

theorem piece0 (o : ℕ) (W : ℕ → ℕ → ℕ → ℕ → ℕ → R) (hW : Lev o W) (l : List ℕ)
    (h : ∀ y ∈ l, y < l.length) :
    ∑ t ∈ range (N 0 l), (if occ (ins l t) = o then ev W (ins l t) else 0) =
      if occ l = o then TW o W (N 0 l) (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) else 0 := by
  have hoc : ∀ t ∈ range (N 0 l), occ (ins l t) = occ l := fun t ht => by
    rw [occ_q l h (q := 0) (Or.inl rfl) (by simpa using ht)]; rfl
  rw [Finset.sum_congr rfl fun t ht => by rw [hoc t ht]]
  split_ifs with ho
  swap; · simp
  have a1 := N0_pos l
  rw [Finset.sum_range_eq_add_Ico _ (by omega)]
  unfold TW
  have e0 : ev W (ins l 0) = W (N 0 l + 1) (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) := by
    unfold ev dN; simp only [ins_0 l h]; congr 1 <;> omega
  rw [e0, add_assoc]; congr 1
  have e1 : ∀ t ∈ Ico 1 (N 0 l), ev W (ins l t) = W (t + 1) (Dz (N 0 l) t 1 (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l))
      (Dz (N 0 l) t 2 (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l)) (Dz (N 0 l) t 3 (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l))
      (Dz (N 0 l) t 4 (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l)) := fun t ht => by
    rw [Finset.mem_Ico] at ht
    unfold ev
    rw [ins_z l h ht.1 ht.2 0 (by omega), if_neg (by omega), dz_eq l h ht.1 ht.2 1 le_rfl (by omega),
      dz_eq l h ht.1 ht.2 2 (by omega) (by omega), dz_eq l h ht.1 ht.2 3 (by omega) (by omega),
      dz_eq l h ht.1 ht.2 4 (by omega) le_rfl]
  rw [Finset.sum_congr rfl e1]
  rw [show ∀ (f g : ℕ → R) (s : Finset ℕ), ∑ t ∈ s, f t = ∑ t ∈ s, g t + ∑ t ∈ s, (f t - g t) from
    fun f g s => by rw [← Finset.sum_add_distrib]; simp]
  congr 1
  apply sum_trunc
  intro t ht
  rw [sub_eq_zero]
  apply hW <;> intro hv <;> simp only [Dz] <;> rw [if_pos (by omega)]

theorem N_nil5 (v : ℕ) : N v [] = 1 := by simp [N, Q, inv]

theorem ne_nil_of_dN (l : List ℕ) {q : ℕ} (hq : 0 < dN q l) : 1 ≤ l.length := by
  rcases l with _ | ⟨x, l⟩
  · simp [dN, N_nil5] at hq
  · simp

def cv (q d1 d2 d3 d4 j v : ℕ) : ℕ :=
  if v < q then (if v = 1 then d1 else if v = 2 then d2 else if v = 3 then d3 else d4)
  else if v = q then j + 1 else 0

theorem pieceq (o q : ℕ) (hq1 : 1 ≤ q) (W : ℕ → ℕ → ℕ → ℕ → ℕ → R) (hW : Lev o W) (l : List ℕ)
    (h : ∀ y ∈ l, y < l.length) (hnb : ¬ (occ l = 0 ∧ q = 1)) :
    ∑ t ∈ Ico (N (q - 1) l) (N q l), (if occ (ins l t) = o then ev W (ins l t) else 0) =
      if occ l + q = o then ∑ j ∈ range (dN q l), W (N 0 l)
        (cv q (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) j 1) (cv q (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) j 2)
        (cv q (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) j 3) (cv q (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) j 4)
      else 0 := by
  have hoc : ∀ t ∈ Ico (N (q - 1) l) (N q l), occ (ins l t) = occ l + q := fun t ht => by
    rw [Finset.mem_Ico] at ht; exact occ_q l h (Or.inr ht.1) ht.2
  rw [Finset.sum_congr rfl fun t ht => by rw [hoc t ht]]
  split_ifs with ho
  swap; · simp
  rw [Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hj' : j < dN q l := hj
  have hlen := ne_nil_of_dN l (q := q) (by omega)
  have a2 := N0_two l hlen
  have m0 := N_mono l (Nat.zero_le (q - 1))
  have hq := N_mono l (show q - 1 ≤ q by omega)
  have h1 : N (q - 1) l ≤ N (q - 1) l + j := by omega
  have h2 : N (q - 1) l + j < N q l := by unfold dN at hj'; omega
  unfold ev
  rw [N0_q l h hq1 h1 h2]
  have key : ∀ v, 1 ≤ v → v ≤ 4 - o → dN v (ins l (N (q - 1) l + j)) =
      cv q (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) j v := by
    intro v hv1 hv
    unfold cv
    rcases lt_trichotomy v q with hvq | hvq | hvq
    · rw [dN_lt l h hq1 h1 h2 hvq, if_pos hvq]
      rcases (show v = 1 ∨ v = 2 ∨ v = 3 ∨ 4 ≤ v by omega) with rfl | rfl | rfl | h4
      · rfl
      · rfl
      · rfl
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show v = 4 by omega]
    · subst hvq; rw [dN_eq l h hq1 h1 h2, if_neg (lt_irrefl _), if_pos rfl]; omega
    · rw [dN_gt l h hq1 h1 h2 hvq ?_, if_neg (by omega), if_neg (by omega)]
      by_cases hvt : v < N (q - 1) l + j
      · exact Or.inl hvt
      · right
        exact (N_mono l (show v - (N (q - 1) l + j) ≤ q - 1 by omega)).trans h1
  apply hW <;> intro hv <;> exact key _ (by norm_num) hv

theorem pieceB (W : ℕ → ℕ → ℕ → ℕ → ℕ → R) (hW : Lev 1 W) (l : List ℕ)
    (h : ∀ y ∈ l, y < l.length) (h0 : occ l = 0) (o : ℕ) :
    ∑ t ∈ Ico (N 0 l) (N 1 l), (if occ (ins l t) = o then ev W (ins l t) else 0) =
      if 1 = o then Q1 W (N 0 l) (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) +
        BW W (N 0 l) (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) else 0 := by
  have hoc : ∀ t ∈ Ico (N 0 l) (N 1 l), occ (ins l t) = 1 := fun t ht => by
    rw [Finset.mem_Ico] at ht; rw [occ_q l h (q := 1) (Or.inr ht.1) ht.2, h0]
  rw [Finset.sum_congr rfl fun t ht => by rw [hoc t ht]]
  split_ifs with ho
  swap; · simp
  subst ho
  unfold Q1 BW
  rw [Finset.sum_Ico_eq_sum_range]
  have hd : N 1 l - N 0 l = dN 1 l := rfl
  rw [hd]
  rcases Nat.eq_zero_or_pos (dN 1 l) with hz | hpos
  · rw [hz]; simp
  have hlen := ne_nil_of_dN l (q := 1) hpos
  have a2 := N0_two l hlen
  have m01 := N_mono l (show 0 ≤ 1 by omega)
  have m12 := N_mono l (show 1 ≤ 2 by omega)
  obtain ⟨n, hn⟩ : ∃ n, dN 1 l = n + 1 := ⟨dN 1 l - 1, by omega⟩
  rw [hn, Finset.sum_range_succ', Finset.sum_range_succ']
  have gen : ∀ j, j < dN 1 l → (j ≥ 1 ∨ 3 ≤ N 0 l) → ev W (ins l (N 0 l + j)) = W (N 0 l) (j + 1) 0 0 0 := by
    intro j hj hc
    have h1 : N (1 - 1) l ≤ N 0 l + j := by simp
    have h2 : N 0 l + j < N 1 l := by unfold dN at hj; simp at hj; omega
    unfold ev
    rw [N0_q l h le_rfl h1 h2]
    apply hW
    · intro _; rw [dN_eq l h le_rfl h1 h2]; show N 0 l + j + 1 - N 0 l = j + 1; omega
    · intro _; exact dN_gt l h le_rfl h1 h2 (by omega) (Or.inl (by omega))
    · intro _
      refine dN_gt l h le_rfl h1 h2 (by omega) ?_
      by_cases hv : 3 < N 0 l + j
      · exact Or.inl hv
      · right; rw [show 3 - (N 0 l + j) = 0 by omega]; omega
    · intro hv; norm_num at hv
  rw [Finset.sum_congr rfl fun j hj => gen (j + 1) (by rw [Finset.mem_range] at hj; omega) (Or.inl (by omega))]
  by_cases ha : N 0 l = 2
  · rw [if_pos ha]
    have h1 : N (1 - 1) l ≤ N 0 l + 0 := by simp
    have h2 : N 0 l + 0 < N 1 l := by unfold dN at hn; omega
    have e : ev W (ins l (N 0 l + 0)) = W (N 0 l) 1 0 (dN 1 l) 0 := by
      unfold ev
      rw [N0_q l h le_rfl h1 h2]
      apply hW
      · intro _; rw [dN_eq l h le_rfl h1 h2]; show N 0 l + 0 + 1 - N 0 l = 1; omega
      · intro _; refine dN_gt l h le_rfl h1 h2 (by omega) (Or.inr ?_); rw [show 2 - (N 0 l + 0) = 0 by omega]; omega
      · intro _
        have hq1 : (1 : ℕ) ≤ 1 := le_rfl
        unfold dN
        rw [ins_q l h hq1 h1 h2 3, ins_q l h hq1 h1 h2 (3 - 1)]
        simp only [show ¬ (3 : ℕ) < 1 by omega, show ¬ (3 - 1 : ℕ) < 1 by omega, ↓reduceIte]
        rw [if_pos (by omega), if_pos (by omega), show 3 - (N 0 l + 0) = 1 by omega,
          show 3 - 1 - (N 0 l + 0) = 0 by omega]
        simp only [Nat.sub_self]
        omega
      · intro hv; norm_num at hv
    rw [e]; simp only [ha, hn]; ring
  · rw [if_neg ha, gen 0 (by omega) (Or.inr (by omega))]; ring

theorem sum_ite_c (p : Prop) [Decidable p] (s : Finset (List ℕ)) (f : List ℕ → R) :
    ∑ x ∈ s, (if p then f x else 0) = if p then ∑ x ∈ s, f x else 0 := by
  split_ifs <;> simp

theorem master (o : ℕ) (ho : o ≤ 4) (W : ℕ → ℕ → ℕ → ℕ → ℕ → R) (hW : Lev o W) (L : ℕ) :
    E5 o W (L + 1) = E5 o (TW o W) L + (if 1 ≤ o then E5 (o - 1) (Q1 W) L else 0) +
      (if 2 ≤ o then E5 (o - 2) (Q2 W) L else 0) + (if 3 ≤ o then E5 (o - 3) (Q3 W) L else 0) +
      (if 4 ≤ o then E5 (o - 4) (Q4 W) L else 0) + (if o = 1 then E5 0 (BW W) L else 0) := by
  have key : ∀ l ∈ S L, ∑ t ∈ range (L + 1), (if occ (ins l t) = o then ev W (ins l t) else 0) =
      (if occ l = o then ev (TW o W) l else 0) + (if 1 ≤ o then (if occ l = o - 1 then ev (Q1 W) l else 0) else 0) +
      (if 2 ≤ o then (if occ l = o - 2 then ev (Q2 W) l else 0) else 0) +
      (if 3 ≤ o then (if occ l = o - 3 then ev (Q3 W) l else 0) else 0) +
      (if 4 ≤ o then (if occ l = o - 4 then ev (Q4 W) l else 0) else 0) +
      (if o = 1 then (if occ l = 0 then ev (BW W) l else 0) else 0) := by
    intro l hl
    have h := S_lt hl
    rw [← S_length hl, split_range l]
    have p0 := piece0 o W hW l h
    have p1 : ∑ t ∈ Ico (N 0 l) (N 1 l), (if occ (ins l t) = o then ev W (ins l t) else 0) =
        (if 1 ≤ o then (if occ l = o - 1 then ev (Q1 W) l else 0) else 0) +
        (if o = 1 then (if occ l = 0 then ev (BW W) l else 0) else 0) := by
      by_cases h0 : occ l = 0
      · by_cases ho1 : o = 1
        · subst ho1
          rw [pieceB W hW l h h0 1]; simp [h0, ev]
        · rw [Finset.sum_eq_zero fun t ht => by
            rw [Finset.mem_Ico] at ht; rw [occ_q l h (q := 1) (Or.inr ht.1) ht.2, h0, if_neg (by omega)]]
          rw [if_neg ho1, add_zero]
          by_cases h1o : 1 ≤ o
          · rw [if_pos h1o, if_neg (by omega)]
          · rw [if_neg h1o]
      · have := pieceq o 1 le_rfl W hW l h (by omega)
        simp only [Nat.sub_self] at this
        rw [this, show (if o = 1 then (if occ l = 0 then ev (BW W) l else 0) else 0) = 0 by
          rw [if_neg h0]; split_ifs <;> rfl, add_zero]
        by_cases hc : occ l + 1 = o
        · rw [if_pos hc, if_pos (by omega), if_pos (by omega)]; simp [cv, ev, Q1]
        · rw [if_neg hc]
          by_cases h1o : 1 ≤ o
          · rw [if_pos h1o, if_neg (by omega)]
          · rw [if_neg h1o]
    have pq : ∀ q, 2 ≤ q → ∑ t ∈ Ico (N (q - 1) l) (N q l), (if occ (ins l t) = o then ev W (ins l t) else 0) =
        if occ l + q = o then ∑ j ∈ range (dN q l), W (N 0 l)
          (cv q (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) j 1) (cv q (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) j 2)
          (cv q (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) j 3) (cv q (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) j 4)
        else 0 := fun q hq => pieceq o q (by omega) W hW l h (by omega)
    have p2 := pq 2 le_rfl
    have p3 := pq 3 (by norm_num)
    have p4 := pq 4 (by norm_num)
    simp only [show (2 : ℕ) - 1 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl, show (4 : ℕ) - 1 = 3 from rfl] at p2 p3 p4
    have p5 : ∑ t ∈ Ico (N 4 l) (l.length + 1), (if occ (ins l t) = o then ev W (ins l t) else 0) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [Finset.mem_Ico] at ht
      have hq : ¬ Q l t ≤ 4 := fun hh => by have := (N_spec 4 l (by omega)).1 hh; omega
      rw [occ_ins' l t h (by omega), if_neg (by omega)]
    rw [p0, p1, p2, p3, p4, p5, add_zero]
    have e2 : (if occ l + 2 = o then ∑ j ∈ range (dN 2 l), W (N 0 l)
          (cv 2 (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) j 1) (cv 2 (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) j 2)
          (cv 2 (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) j 3) (cv 2 (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) j 4) else 0) =
        if 2 ≤ o then (if occ l = o - 2 then ev (Q2 W) l else 0) else 0 := by
      by_cases hc : occ l + 2 = o
      · rw [if_pos hc, if_pos (by omega), if_pos (by omega)]; simp [cv, ev, Q2]
      · rw [if_neg hc]
        by_cases h1o : 2 ≤ o
        · rw [if_pos h1o, if_neg (by omega)]
        · rw [if_neg h1o]
    have e3 : (if occ l + 3 = o then ∑ j ∈ range (dN 3 l), W (N 0 l)
          (cv 3 (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) j 1) (cv 3 (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) j 2)
          (cv 3 (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) j 3) (cv 3 (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) j 4) else 0) =
        if 3 ≤ o then (if occ l = o - 3 then ev (Q3 W) l else 0) else 0 := by
      by_cases hc : occ l + 3 = o
      · rw [if_pos hc, if_pos (by omega), if_pos (by omega)]; simp [cv, ev, Q3]
      · rw [if_neg hc]
        by_cases h1o : 3 ≤ o
        · rw [if_pos h1o, if_neg (by omega)]
        · rw [if_neg h1o]
    have e4 : (if occ l + 4 = o then ∑ j ∈ range (dN 4 l), W (N 0 l)
          (cv 4 (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) j 1) (cv 4 (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) j 2)
          (cv 4 (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) j 3) (cv 4 (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) j 4) else 0) =
        if 4 ≤ o then (if occ l = o - 4 then ev (Q4 W) l else 0) else 0 := by
      by_cases hc : occ l + 4 = o
      · rw [if_pos hc, if_pos (by omega), if_pos (by omega)]; simp [cv, ev, Q4]
      · rw [if_neg hc]
        by_cases h1o : 4 ≤ o
        · rw [if_pos h1o, if_neg (by omega)]
        · rw [if_neg h1o]
    rw [e2, e3, e4]
    have : (if occ l = o then TW o W (N 0 l) (dN 1 l) (dN 2 l) (dN 3 l) (dN 4 l) else 0) =
      (if occ l = o then ev (TW o W) l else 0) := rfl
    rw [this]; ring
  rw [E5_ev, sum_S_succ, Finset.sum_congr rfl key]
  simp only [Finset.sum_add_distrib, sum_ite_c, E5_ev]

end master


open Finset PowerSeries


noncomputable def G (o : ℕ) (W : ℕ → ℕ → ℕ → ℕ → ℕ → PowerSeries ℤ) : PowerSeries ℤ :=
  D (fun L => E5 o W L)

noncomputable def cr (o : ℕ) (W : ℕ → ℕ → ℕ → ℕ → ℕ → PowerSeries ℤ) (a d1 d2 d3 d4 t : ℕ) : PowerSeries ℤ :=
  if t < a ∧ t + o ≤ 4 then W (t + 1) (Dz a t 1 d1 d2 d3 d4) (Dz a t 2 d1 d2 d3 d4)
    (Dz a t 3 d1 d2 d3 d4) (Dz a t 4 d1 d2 d3 d4) - W (t + 1) 0 0 0 0 else 0

noncomputable def TW2 (o : ℕ) (W : ℕ → ℕ → ℕ → ℕ → ℕ → PowerSeries ℤ) (a d1 d2 d3 d4 : ℕ) : PowerSeries ℤ :=
  W (a + 1) d1 d2 d3 d4 + ∑ t ∈ Ico 1 a, W (t + 1) 0 0 0 0 + cr o W a d1 d2 d3 d4 1 +
    cr o W a d1 d2 d3 d4 2 + cr o W a d1 d2 d3 d4 3 + cr o W a d1 d2 d3 d4 4

theorem TW_eq (o : ℕ) (ho : o ≤ 4) (W : ℕ → ℕ → ℕ → ℕ → ℕ → PowerSeries ℤ) :
    TW o W = TW2 o W := by
  funext a d1 d2 d3 d4
  unfold TW TW2 cr
  simp only [add_assoc]
  congr 2
  interval_cases o <;> simp [Finset.sum_Ico_succ_top] <;> ring

theorem E5_zero (o : ℕ) (W : ℕ → ℕ → ℕ → ℕ → ℕ → PowerSeries ℤ) :
    E5 o W 0 = if o = 0 then W 1 0 0 0 0 else 0 := by
  simp [E5, S, occ, dN, N_nil5]
  split_ifs <;> simp_all [eq_comm]

theorem E5_congr (o : ℕ) (W W' : ℕ → ℕ → ℕ → ℕ → ℕ → PowerSeries ℤ)
    (h : ∀ a d1 d2 d3 d4, 1 ≤ a → W a d1 d2 d3 d4 = W' a d1 d2 d3 d4) (L : ℕ) :
    E5 o W L = E5 o W' L := by
  unfold E5; refine sum_congr rfl fun l _ => ?_; rw [h _ _ _ _ _ (N0_pos l)]

theorem G_congr (o : ℕ) (W W' : ℕ → ℕ → ℕ → ℕ → ℕ → PowerSeries ℤ)
    (h : ∀ a d1 d2 d3 d4, 1 ≤ a → W a d1 d2 d3 d4 = W' a d1 d2 d3 d4) : G o W = G o W' := by
  unfold G; congr 1; funext L; exact E5_congr o W W' h L

theorem G_add (o : ℕ) (W W' : ℕ → ℕ → ℕ → ℕ → ℕ → PowerSeries ℤ) :
    G o (fun a b c d e => W a b c d e + W' a b c d e) = G o W + G o W' := by
  unfold G; rw [← D_add]; congr 1; funext L; unfold E5; rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_; split_ifs <;> simp

theorem G_sub (o : ℕ) (W W' : ℕ → ℕ → ℕ → ℕ → ℕ → PowerSeries ℤ) :
    G o (fun a b c d e => W a b c d e - W' a b c d e) = G o W - G o W' := by
  unfold G; rw [← D_sub]; congr 1; funext L; unfold E5; rw [← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_; split_ifs <;> simp

theorem G_mulc (o : ℕ) (k : PowerSeries ℤ) (W : ℕ → ℕ → ℕ → ℕ → ℕ → PowerSeries ℤ) :
    G o (fun a b c d e => k * W a b c d e) = k * G o W := by
  unfold G; rw [← D_mul]; congr 1; funext L; unfold E5; rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_; split_ifs <;> simp

theorem G_zero (o : ℕ) : G o (fun _ _ _ _ _ => (0 : PowerSeries ℤ)) = 0 := by
  have := G_mulc o 0 (fun _ _ _ _ _ => (0 : PowerSeries ℤ)); simpa using this

theorem D_ite (p : Prop) [Decidable p] (s : ℕ → PowerSeries ℤ) :
    D (fun L => if p then s L else 0) = if p then D s else 0 := by
  split_ifs
  · rfl
  · ext k; simp [D]

theorem D_add4 (s t : ℕ → PowerSeries ℤ) : D (fun L => s L + t L) = D s + D t := D_add s t

theorem G_step (o : ℕ) (ho : o ≤ 4) (W : ℕ → ℕ → ℕ → ℕ → ℕ → PowerSeries ℤ) (hW : Lev o W) :
    G o W = E5 o W 0 + X * (G o (TW2 o W) + (if 1 ≤ o then G (o - 1) (Q1 W) else 0) +
      (if 2 ≤ o then G (o - 2) (Q2 W) else 0) + (if 3 ≤ o then G (o - 3) (Q3 W) else 0) +
      (if 4 ≤ o then G (o - 4) (Q4 W) else 0) + (if o = 1 then G 0 (BW W) else 0)) := by
  unfold G
  rw [D_unfold]
  congr 2
  rw [show (fun i => E5 o W (i + 1)) = fun L => E5 o (TW o W) L + (if 1 ≤ o then E5 (o - 1) (Q1 W) L else 0) +
      (if 2 ≤ o then E5 (o - 2) (Q2 W) L else 0) + (if 3 ≤ o then E5 (o - 3) (Q3 W) L else 0) +
      (if 4 ≤ o then E5 (o - 4) (Q4 W) L else 0) + (if o = 1 then E5 0 (BW W) L else 0) from
    funext fun L => master o ho W hW L]
  rw [D_add4, D_add4, D_add4, D_add4, D_add4, D_ite, D_ite, D_ite, D_ite, D_ite, TW_eq o ho]



open Finset PowerSeries


abbrev PZ := PowerSeries ℤ

noncomputable def wZ : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => ∑ t ∈ Ico 1 a, cs ^ (t + 1)


noncomputable def wN0_one : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun _ _ _ _ _ => (1 : PZ)

theorem lev_wN0_one : Lev 0 wN0_one := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_one]

noncomputable def wN0_I1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => (if a = 1 then (1 : PZ) else 0)

theorem lev_wN0_I1 : Lev 0 wN0_I1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_I1]

noncomputable def wN0_d1I1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => (d1 : PZ) * (if a = 1 then (1 : PZ) else 0)

theorem lev_wN0_d1I1 : Lev 0 wN0_d1I1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_d1I1]
  rw [h1 (by norm_num)]

noncomputable def wN0_d12I1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => (d1 : PZ) ^ 2 * (if a = 1 then (1 : PZ) else 0)

theorem lev_wN0_d12I1 : Lev 0 wN0_d12I1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_d12I1]
  rw [h1 (by norm_num)]

noncomputable def wN0_d13I1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => (d1 : PZ) ^ 3 * (if a = 1 then (1 : PZ) else 0)

theorem lev_wN0_d13I1 : Lev 0 wN0_d13I1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_d13I1]
  rw [h1 (by norm_num)]

noncomputable def wN0_d1d2I1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 d2 _ _ => (d1 : PZ) * (d2 : PZ) * (if a = 1 then (1 : PZ) else 0)

theorem lev_wN0_d1d2I1 : Lev 0 wN0_d1d2I1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_d1d2I1]
  rw [h1 (by norm_num), h2 (by norm_num)]

noncomputable def wN0_d2I1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ d2 _ _ => (d2 : PZ) * (if a = 1 then (1 : PZ) else 0)

theorem lev_wN0_d2I1 : Lev 0 wN0_d2I1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_d2I1]
  rw [h2 (by norm_num)]

noncomputable def wN0_d3I1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ d3 _ => (d3 : PZ) * (if a = 1 then (1 : PZ) else 0)

theorem lev_wN0_d3I1 : Lev 0 wN0_d3I1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_d3I1]
  rw [h3 (by norm_num)]

noncomputable def wN0_I2 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => (if a = 2 then (1 : PZ) else 0)

theorem lev_wN0_I2 : Lev 0 wN0_I2 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_I2]

noncomputable def wN0_d1I2 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => (d1 : PZ) * (if a = 2 then (1 : PZ) else 0)

theorem lev_wN0_d1I2 : Lev 0 wN0_d1I2 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_d1I2]
  rw [h1 (by norm_num)]

noncomputable def wN0_d12I2 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => (d1 : PZ) ^ 2 * (if a = 2 then (1 : PZ) else 0)

theorem lev_wN0_d12I2 : Lev 0 wN0_d12I2 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_d12I2]
  rw [h1 (by norm_num)]

noncomputable def wN0_d2I2 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ d2 _ _ => (d2 : PZ) * (if a = 2 then (1 : PZ) else 0)

theorem lev_wN0_d2I2 : Lev 0 wN0_d2I2 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_d2I2]
  rw [h2 (by norm_num)]

noncomputable def wN0_I3 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => (if a = 3 then (1 : PZ) else 0)

theorem lev_wN0_I3 : Lev 0 wN0_I3 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_I3]

noncomputable def wN0_d1I3 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => (d1 : PZ) * (if a = 3 then (1 : PZ) else 0)

theorem lev_wN0_d1I3 : Lev 0 wN0_d1I3 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_d1I3]
  rw [h1 (by norm_num)]

noncomputable def wN0_a : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => (a : PZ)

theorem lev_wN0_a : Lev 0 wN0_a := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_a]

noncomputable def wN0_a2 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => (a : PZ) ^ 2

theorem lev_wN0_a2 : Lev 0 wN0_a2 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_a2]

noncomputable def wN0_a2d1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => (a : PZ) ^ 2 * (d1 : PZ)

theorem lev_wN0_a2d1 : Lev 0 wN0_a2d1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_a2d1]
  rw [h1 (by norm_num)]

noncomputable def wN0_a3 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => (a : PZ) ^ 3

theorem lev_wN0_a3 : Lev 0 wN0_a3 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_a3]

noncomputable def wN0_a4 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => (a : PZ) ^ 4

theorem lev_wN0_a4 : Lev 0 wN0_a4 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_a4]

noncomputable def wN0_ad1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => (a : PZ) * (d1 : PZ)

theorem lev_wN0_ad1 : Lev 0 wN0_ad1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_ad1]
  rw [h1 (by norm_num)]

noncomputable def wN0_ad12 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => (a : PZ) * (d1 : PZ) ^ 2

theorem lev_wN0_ad12 : Lev 0 wN0_ad12 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_ad12]
  rw [h1 (by norm_num)]

noncomputable def wN0_ad2 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ d2 _ _ => (a : PZ) * (d2 : PZ)

theorem lev_wN0_ad2 : Lev 0 wN0_ad2 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_ad2]
  rw [h2 (by norm_num)]

noncomputable def wN0_d1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun _ d1 _ _ _ => (d1 : PZ)

theorem lev_wN0_d1 : Lev 0 wN0_d1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_d1]
  rw [h1 (by norm_num)]

noncomputable def wN0_d12 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun _ d1 _ _ _ => (d1 : PZ) ^ 2

theorem lev_wN0_d12 : Lev 0 wN0_d12 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_d12]
  rw [h1 (by norm_num)]

noncomputable def wN0_d13 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun _ d1 _ _ _ => (d1 : PZ) ^ 3

theorem lev_wN0_d13 : Lev 0 wN0_d13 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_d13]
  rw [h1 (by norm_num)]

noncomputable def wN0_d1d2 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun _ d1 d2 _ _ => (d1 : PZ) * (d2 : PZ)

theorem lev_wN0_d1d2 : Lev 0 wN0_d1d2 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_d1d2]
  rw [h1 (by norm_num), h2 (by norm_num)]

noncomputable def wN0_d2 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun _ _ d2 _ _ => (d2 : PZ)

theorem lev_wN0_d2 : Lev 0 wN0_d2 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_d2]
  rw [h2 (by norm_num)]

noncomputable def wN0_d3 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun _ _ _ d3 _ => (d3 : PZ)

theorem lev_wN0_d3 : Lev 0 wN0_d3 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN0_d3]
  rw [h3 (by norm_num)]

noncomputable def wC0_one : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => cs ^ a

theorem lev_wC0_one : Lev 0 wC0_one := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC0_one]

noncomputable def wC0_d1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => cs ^ a * (d1 : PZ)

theorem lev_wC0_d1 : Lev 0 wC0_d1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC0_d1]
  rw [h1 (by norm_num)]

noncomputable def wC0_d12 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => cs ^ a * (d1 : PZ) ^ 2

theorem lev_wC0_d12 : Lev 0 wC0_d12 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC0_d12]
  rw [h1 (by norm_num)]

noncomputable def wC0_d12d2 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 d2 _ _ => cs ^ a * (d1 : PZ) ^ 2 * (d2 : PZ)

theorem lev_wC0_d12d2 : Lev 0 wC0_d12d2 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC0_d12d2]
  rw [h1 (by norm_num), h2 (by norm_num)]

noncomputable def wC0_d13 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => cs ^ a * (d1 : PZ) ^ 3

theorem lev_wC0_d13 : Lev 0 wC0_d13 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC0_d13]
  rw [h1 (by norm_num)]

noncomputable def wC0_d14 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => cs ^ a * (d1 : PZ) ^ 4

theorem lev_wC0_d14 : Lev 0 wC0_d14 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC0_d14]
  rw [h1 (by norm_num)]

noncomputable def wC0_d1d2 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 d2 _ _ => cs ^ a * (d1 : PZ) * (d2 : PZ)

theorem lev_wC0_d1d2 : Lev 0 wC0_d1d2 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC0_d1d2]
  rw [h1 (by norm_num), h2 (by norm_num)]

noncomputable def wC0_d1d3 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ d3 _ => cs ^ a * (d1 : PZ) * (d3 : PZ)

theorem lev_wC0_d1d3 : Lev 0 wC0_d1d3 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC0_d1d3]
  rw [h1 (by norm_num), h3 (by norm_num)]

noncomputable def wC0_d2 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ d2 _ _ => cs ^ a * (d2 : PZ)

theorem lev_wC0_d2 : Lev 0 wC0_d2 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC0_d2]
  rw [h2 (by norm_num)]

noncomputable def wC0_d22 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ d2 _ _ => cs ^ a * (d2 : PZ) ^ 2

theorem lev_wC0_d22 : Lev 0 wC0_d22 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC0_d22]
  rw [h2 (by norm_num)]

noncomputable def wC0_d3 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ d3 _ => cs ^ a * (d3 : PZ)

theorem lev_wC0_d3 : Lev 0 wC0_d3 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC0_d3]
  rw [h3 (by norm_num)]

noncomputable def wC0_d4 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ d4 => cs ^ a * (d4 : PZ)

theorem lev_wC0_d4 : Lev 0 wC0_d4 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC0_d4]
  rw [h4 (by norm_num)]

noncomputable def wN1_one : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun _ _ _ _ _ => (1 : PZ)

theorem lev_wN1_one : Lev 1 wN1_one := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN1_one]

noncomputable def wN1_I1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => (if a = 1 then (1 : PZ) else 0)

theorem lev_wN1_I1 : Lev 1 wN1_I1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN1_I1]

noncomputable def wN1_d1I1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => (d1 : PZ) * (if a = 1 then (1 : PZ) else 0)

theorem lev_wN1_d1I1 : Lev 1 wN1_d1I1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN1_d1I1]
  rw [h1 (by norm_num)]

noncomputable def wN1_d12I1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => (d1 : PZ) ^ 2 * (if a = 1 then (1 : PZ) else 0)

theorem lev_wN1_d12I1 : Lev 1 wN1_d12I1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN1_d12I1]
  rw [h1 (by norm_num)]

noncomputable def wN1_d2I1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ d2 _ _ => (d2 : PZ) * (if a = 1 then (1 : PZ) else 0)

theorem lev_wN1_d2I1 : Lev 1 wN1_d2I1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN1_d2I1]
  rw [h2 (by norm_num)]

noncomputable def wN1_I2 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => (if a = 2 then (1 : PZ) else 0)

theorem lev_wN1_I2 : Lev 1 wN1_I2 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN1_I2]

noncomputable def wN1_d1I2 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => (d1 : PZ) * (if a = 2 then (1 : PZ) else 0)

theorem lev_wN1_d1I2 : Lev 1 wN1_d1I2 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN1_d1I2]
  rw [h1 (by norm_num)]

noncomputable def wN1_a : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => (a : PZ)

theorem lev_wN1_a : Lev 1 wN1_a := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN1_a]

noncomputable def wN1_a2 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => (a : PZ) ^ 2

theorem lev_wN1_a2 : Lev 1 wN1_a2 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN1_a2]

noncomputable def wN1_a3 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => (a : PZ) ^ 3

theorem lev_wN1_a3 : Lev 1 wN1_a3 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN1_a3]

noncomputable def wN1_ad1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => (a : PZ) * (d1 : PZ)

theorem lev_wN1_ad1 : Lev 1 wN1_ad1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN1_ad1]
  rw [h1 (by norm_num)]

noncomputable def wN1_d1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun _ d1 _ _ _ => (d1 : PZ)

theorem lev_wN1_d1 : Lev 1 wN1_d1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN1_d1]
  rw [h1 (by norm_num)]

noncomputable def wN1_d12 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun _ d1 _ _ _ => (d1 : PZ) ^ 2

theorem lev_wN1_d12 : Lev 1 wN1_d12 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN1_d12]
  rw [h1 (by norm_num)]

noncomputable def wN1_d2 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun _ _ d2 _ _ => (d2 : PZ)

theorem lev_wN1_d2 : Lev 1 wN1_d2 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN1_d2]
  rw [h2 (by norm_num)]

noncomputable def wC1_one : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => cs ^ a

theorem lev_wC1_one : Lev 1 wC1_one := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC1_one]

noncomputable def wC1_d1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => cs ^ a * (d1 : PZ)

theorem lev_wC1_d1 : Lev 1 wC1_d1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC1_d1]
  rw [h1 (by norm_num)]

noncomputable def wC1_d12 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => cs ^ a * (d1 : PZ) ^ 2

theorem lev_wC1_d12 : Lev 1 wC1_d12 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC1_d12]
  rw [h1 (by norm_num)]

noncomputable def wC1_d13 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => cs ^ a * (d1 : PZ) ^ 3

theorem lev_wC1_d13 : Lev 1 wC1_d13 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC1_d13]
  rw [h1 (by norm_num)]

noncomputable def wC1_d1d2 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 d2 _ _ => cs ^ a * (d1 : PZ) * (d2 : PZ)

theorem lev_wC1_d1d2 : Lev 1 wC1_d1d2 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC1_d1d2]
  rw [h1 (by norm_num), h2 (by norm_num)]

noncomputable def wC1_d2 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ d2 _ _ => cs ^ a * (d2 : PZ)

theorem lev_wC1_d2 : Lev 1 wC1_d2 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC1_d2]
  rw [h2 (by norm_num)]

noncomputable def wC1_d3 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ d3 _ => cs ^ a * (d3 : PZ)

theorem lev_wC1_d3 : Lev 1 wC1_d3 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC1_d3]
  rw [h3 (by norm_num)]

noncomputable def wN2_one : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun _ _ _ _ _ => (1 : PZ)

theorem lev_wN2_one : Lev 2 wN2_one := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN2_one]

noncomputable def wN2_I1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => (if a = 1 then (1 : PZ) else 0)

theorem lev_wN2_I1 : Lev 2 wN2_I1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN2_I1]

noncomputable def wN2_d1I1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => (d1 : PZ) * (if a = 1 then (1 : PZ) else 0)

theorem lev_wN2_d1I1 : Lev 2 wN2_d1I1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN2_d1I1]
  rw [h1 (by norm_num)]

noncomputable def wN2_a : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => (a : PZ)

theorem lev_wN2_a : Lev 2 wN2_a := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN2_a]

noncomputable def wN2_a2 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => (a : PZ) ^ 2

theorem lev_wN2_a2 : Lev 2 wN2_a2 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN2_a2]

noncomputable def wN2_d1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun _ d1 _ _ _ => (d1 : PZ)

theorem lev_wN2_d1 : Lev 2 wN2_d1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN2_d1]
  rw [h1 (by norm_num)]

noncomputable def wC2_one : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => cs ^ a

theorem lev_wC2_one : Lev 2 wC2_one := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC2_one]

noncomputable def wC2_d1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => cs ^ a * (d1 : PZ)

theorem lev_wC2_d1 : Lev 2 wC2_d1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC2_d1]
  rw [h1 (by norm_num)]

noncomputable def wC2_d12 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => cs ^ a * (d1 : PZ) ^ 2

theorem lev_wC2_d12 : Lev 2 wC2_d12 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC2_d12]
  rw [h1 (by norm_num)]

noncomputable def wC2_d2 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ d2 _ _ => cs ^ a * (d2 : PZ)

theorem lev_wC2_d2 : Lev 2 wC2_d2 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC2_d2]
  rw [h2 (by norm_num)]

noncomputable def wN3_one : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun _ _ _ _ _ => (1 : PZ)

theorem lev_wN3_one : Lev 3 wN3_one := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN3_one]

noncomputable def wN3_a : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => (a : PZ)

theorem lev_wN3_a : Lev 3 wN3_a := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN3_a]

noncomputable def wC3_one : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => cs ^ a

theorem lev_wC3_one : Lev 3 wC3_one := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC3_one]

noncomputable def wC3_d1 : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a d1 _ _ _ => cs ^ a * (d1 : PZ)

theorem lev_wC3_d1 : Lev 3 wC3_d1 := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC3_d1]
  rw [h1 (by norm_num)]

noncomputable def wN4_one : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun _ _ _ _ _ => (1 : PZ)

theorem lev_wN4_one : Lev 4 wN4_one := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wN4_one]

noncomputable def wC4_one : ℕ → ℕ → ℕ → ℕ → ℕ → PZ := fun a _ _ _ _ => cs ^ a

theorem lev_wC4_one : Lev 4 wC4_one := by
  intro a d1 d2 d3 d4 e1 e2 e3 e4 h1 h2 h3 h4
  simp only [wC4_one]

theorem SW_wN0_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_one (t + 1) 0 0 0 0 = (1 : PZ) * (a : PZ) + (-1 : PZ) * (1 : PZ) := by

  rcases (show a ≤ 4 ∨ 5 ≤ a by omega) with h | h
  · interval_cases a <;> simp [wN0_one, Finset.sum_Ico_succ_top] <;> try ring
  · induction a, h using Nat.le_induction with
    | base => simp [wN0_one, Finset.sum_Ico_succ_top] <;> try ring
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih (by omega)]
      simp only [wN0_one, show n ≠ 0 by omega, show n + 1 ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
        show n + 1 ≠ 1 by omega, show n + 1 ≠ 2 by omega, show n + 1 ≠ 3 by omega, show n + 1 ≠ 4 by omega,
        show n + 1 + 1 ≠ 1 by omega, show n + 1 + 1 ≠ 2 by omega, show n + 1 + 1 ≠ 3 by omega, show n + 1 + 1 ≠ 4 by omega, if_false]
      push_cast; ring

theorem pT_wN0_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_one a d1 d2 d3 d4 = (1 : PZ) * wN0_a a d1 d2 d3 d4 := by

  have hs := SW_wN0_one a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_one (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_one, wN0_a]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_one : (1 : PZ) * G 0 (TW2 0 wN0_one) = (1 : PZ) * G 0 wN0_a := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_a a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN0_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_one : E5 0 wN0_one 0 = (1 : PZ) := by
  rw [E5_zero]; simp [wN0_one]

theorem eq_wN0_one : (1 : PZ) * G 0 wN0_one = (1 : PZ) * (1 : PZ) + X * ((1 : PZ) * ((1 : PZ) * G 0 wN0_a)) := by
  have s := G_step 0 (by norm_num) wN0_one lev_wN0_one
  rw [e0_wN0_one, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_one)

theorem SW_wN0_I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_I1 (t + 1) 0 0 0 0 = 0 := by

  simp [wN0_I1]

theorem pT_wN0_I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_I1 a d1 d2 d3 d4 = 0 := by

  have hs := SW_wN0_I1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_I1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_I1]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_I1 : (1 : PZ) * G 0 (TW2 0 wN0_I1) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pT_wN0_I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_I1 : E5 0 wN0_I1 0 = (1 : PZ) := by
  rw [E5_zero]; simp [wN0_I1]

theorem eq_wN0_I1 : (1 : PZ) * G 0 wN0_I1 = (1 : PZ) * (1 : PZ) + X * ((1 : PZ) * (0)) := by
  have s := G_step 0 (by norm_num) wN0_I1 lev_wN0_I1
  rw [e0_wN0_I1, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_I1)

theorem SW_wN0_d1I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_d1I1 (t + 1) 0 0 0 0 = 0 := by

  simp [wN0_d1I1]

theorem pT_wN0_d1I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_d1I1 a d1 d2 d3 d4 = 0 := by

  have hs := SW_wN0_d1I1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_d1I1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_d1I1]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_d1I1 : (1 : PZ) * G 0 (TW2 0 wN0_d1I1) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pT_wN0_d1I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_d1I1 : E5 0 wN0_d1I1 0 = 0 := by
  rw [E5_zero]; simp [wN0_d1I1]

theorem eq_wN0_d1I1 : (1 : PZ) * G 0 wN0_d1I1 = (1 : PZ) * 0 + X * ((1 : PZ) * (0)) := by
  have s := G_step 0 (by norm_num) wN0_d1I1 lev_wN0_d1I1
  rw [e0_wN0_d1I1, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_d1I1)

theorem SW_wN0_d12I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_d12I1 (t + 1) 0 0 0 0 = 0 := by

  simp [wN0_d12I1]

theorem pT_wN0_d12I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_d12I1 a d1 d2 d3 d4 = 0 := by

  have hs := SW_wN0_d12I1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_d12I1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_d12I1]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_d12I1 : (1 : PZ) * G 0 (TW2 0 wN0_d12I1) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pT_wN0_d12I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_d12I1 : E5 0 wN0_d12I1 0 = 0 := by
  rw [E5_zero]; simp [wN0_d12I1]

theorem eq_wN0_d12I1 : (1 : PZ) * G 0 wN0_d12I1 = (1 : PZ) * 0 + X * ((1 : PZ) * (0)) := by
  have s := G_step 0 (by norm_num) wN0_d12I1 lev_wN0_d12I1
  rw [e0_wN0_d12I1, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_d12I1)

theorem SW_wN0_d13I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_d13I1 (t + 1) 0 0 0 0 = 0 := by

  simp [wN0_d13I1]

theorem pT_wN0_d13I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_d13I1 a d1 d2 d3 d4 = 0 := by

  have hs := SW_wN0_d13I1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_d13I1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_d13I1]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_d13I1 : (1 : PZ) * G 0 (TW2 0 wN0_d13I1) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pT_wN0_d13I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_d13I1 : E5 0 wN0_d13I1 0 = 0 := by
  rw [E5_zero]; simp [wN0_d13I1]

theorem eq_wN0_d13I1 : (1 : PZ) * G 0 wN0_d13I1 = (1 : PZ) * 0 + X * ((1 : PZ) * (0)) := by
  have s := G_step 0 (by norm_num) wN0_d13I1 lev_wN0_d13I1
  rw [e0_wN0_d13I1, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_d13I1)

theorem SW_wN0_d1d2I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_d1d2I1 (t + 1) 0 0 0 0 = 0 := by

  simp [wN0_d1d2I1]

theorem pT_wN0_d1d2I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_d1d2I1 a d1 d2 d3 d4 = 0 := by

  have hs := SW_wN0_d1d2I1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_d1d2I1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_d1d2I1]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_d1d2I1 : (1 : PZ) * G 0 (TW2 0 wN0_d1d2I1) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pT_wN0_d1d2I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_d1d2I1 : E5 0 wN0_d1d2I1 0 = 0 := by
  rw [E5_zero]; simp [wN0_d1d2I1]

theorem eq_wN0_d1d2I1 : (1 : PZ) * G 0 wN0_d1d2I1 = (1 : PZ) * 0 + X * ((1 : PZ) * (0)) := by
  have s := G_step 0 (by norm_num) wN0_d1d2I1 lev_wN0_d1d2I1
  rw [e0_wN0_d1d2I1, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_d1d2I1)

theorem SW_wN0_d2I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_d2I1 (t + 1) 0 0 0 0 = 0 := by

  simp [wN0_d2I1]

theorem pT_wN0_d2I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_d2I1 a d1 d2 d3 d4 = 0 := by

  have hs := SW_wN0_d2I1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_d2I1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_d2I1]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_d2I1 : (1 : PZ) * G 0 (TW2 0 wN0_d2I1) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pT_wN0_d2I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_d2I1 : E5 0 wN0_d2I1 0 = 0 := by
  rw [E5_zero]; simp [wN0_d2I1]

theorem eq_wN0_d2I1 : (1 : PZ) * G 0 wN0_d2I1 = (1 : PZ) * 0 + X * ((1 : PZ) * (0)) := by
  have s := G_step 0 (by norm_num) wN0_d2I1 lev_wN0_d2I1
  rw [e0_wN0_d2I1, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_d2I1)

theorem SW_wN0_d3I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_d3I1 (t + 1) 0 0 0 0 = 0 := by

  simp [wN0_d3I1]

theorem pT_wN0_d3I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_d3I1 a d1 d2 d3 d4 = 0 := by

  have hs := SW_wN0_d3I1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_d3I1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_d3I1]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_d3I1 : (1 : PZ) * G 0 (TW2 0 wN0_d3I1) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pT_wN0_d3I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_d3I1 : E5 0 wN0_d3I1 0 = 0 := by
  rw [E5_zero]; simp [wN0_d3I1]

theorem eq_wN0_d3I1 : (1 : PZ) * G 0 wN0_d3I1 = (1 : PZ) * 0 + X * ((1 : PZ) * (0)) := by
  have s := G_step 0 (by norm_num) wN0_d3I1 lev_wN0_d3I1
  rw [e0_wN0_d3I1, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_d3I1)

theorem SW_wN0_I2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_I2 (t + 1) 0 0 0 0 = (-1 : PZ) * (if a = 1 then (1 : PZ) else 0) + (1 : PZ) * (1 : PZ) := by

  rcases (show a ≤ 4 ∨ 5 ≤ a by omega) with h | h
  · interval_cases a <;> simp [wN0_I2, Finset.sum_Ico_succ_top] <;> try ring
  · induction a, h using Nat.le_induction with
    | base => simp [wN0_I2, Finset.sum_Ico_succ_top] <;> try ring
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih (by omega)]
      simp only [wN0_I2, show n ≠ 0 by omega, show n + 1 ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
        show n + 1 ≠ 1 by omega, show n + 1 ≠ 2 by omega, show n + 1 ≠ 3 by omega, show n + 1 ≠ 4 by omega,
        show n + 1 + 1 ≠ 1 by omega, show n + 1 + 1 ≠ 2 by omega, show n + 1 + 1 ≠ 3 by omega, show n + 1 + 1 ≠ 4 by omega, if_false]
      push_cast; ring

theorem pT_wN0_I2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_I2 a d1 d2 d3 d4 = (1 : PZ) * wN0_one a d1 d2 d3 d4 := by

  have hs := SW_wN0_I2 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_I2 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_I2, wN0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_I2 : (1 : PZ) * G 0 (TW2 0 wN0_I2) = (1 : PZ) * G 0 wN0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN0_I2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_I2 : E5 0 wN0_I2 0 = 0 := by
  rw [E5_zero]; simp [wN0_I2]

theorem eq_wN0_I2 : (1 : PZ) * G 0 wN0_I2 = (1 : PZ) * 0 + X * ((1 : PZ) * ((1 : PZ) * G 0 wN0_one)) := by
  have s := G_step 0 (by norm_num) wN0_I2 lev_wN0_I2
  rw [e0_wN0_I2, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_I2)

theorem SW_wN0_d1I2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_d1I2 (t + 1) 0 0 0 0 = 0 := by

  simp [wN0_d1I2]

theorem pT_wN0_d1I2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_d1I2 a d1 d2 d3 d4 = (1 : PZ) * wN0_d1I1 a d1 d2 d3 d4 + (1 : PZ) * wN0_a a d1 d2 d3 d4 + (-1 : PZ) * wN0_one a d1 d2 d3 d4 := by

  have hs := SW_wN0_d1I2 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_d1I2 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_d1I2, wN0_a, wN0_d1I1, wN0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_d1I2 : (1 : PZ) * G 0 (TW2 0 wN0_d1I2) = (1 : PZ) * G 0 wN0_d1I1 + (1 : PZ) * G 0 wN0_a + (-1 : PZ) * G 0 wN0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_d1I1 a d1 d2 d3 d4 + (1 : PZ) * wN0_a a d1 d2 d3 d4 + (-1 : PZ) * wN0_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN0_d1I2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_d1I2 : E5 0 wN0_d1I2 0 = 0 := by
  rw [E5_zero]; simp [wN0_d1I2]

theorem eq_wN0_d1I2 : (1 : PZ) * G 0 wN0_d1I2 = (1 : PZ) * 0 + X * ((1 : PZ) * ((1 : PZ) * G 0 wN0_d1I1 + (1 : PZ) * G 0 wN0_a + (-1 : PZ) * G 0 wN0_one)) := by
  have s := G_step 0 (by norm_num) wN0_d1I2 lev_wN0_d1I2
  rw [e0_wN0_d1I2, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_d1I2)

theorem SW_wN0_d12I2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_d12I2 (t + 1) 0 0 0 0 = 0 := by

  simp [wN0_d12I2]

theorem pT_wN0_d12I2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_d12I2 a d1 d2 d3 d4 = (1 : PZ) * wN0_d12I1 a d1 d2 d3 d4 + (1 : PZ) * wN0_a2 a d1 d2 d3 d4 + (-2 : PZ) * wN0_a a d1 d2 d3 d4 + (1 : PZ) * wN0_one a d1 d2 d3 d4 := by

  have hs := SW_wN0_d12I2 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_d12I2 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_d12I2, wN0_a, wN0_a2, wN0_d12I1, wN0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_d12I2 : (1 : PZ) * G 0 (TW2 0 wN0_d12I2) = (1 : PZ) * G 0 wN0_d12I1 + (1 : PZ) * G 0 wN0_a2 + (-2 : PZ) * G 0 wN0_a + (1 : PZ) * G 0 wN0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_d12I1 a d1 d2 d3 d4 + (1 : PZ) * wN0_a2 a d1 d2 d3 d4 + (-2 : PZ) * wN0_a a d1 d2 d3 d4 + (1 : PZ) * wN0_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN0_d12I2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_d12I2 : E5 0 wN0_d12I2 0 = 0 := by
  rw [E5_zero]; simp [wN0_d12I2]

theorem eq_wN0_d12I2 : (1 : PZ) * G 0 wN0_d12I2 = (1 : PZ) * 0 + X * ((1 : PZ) * ((1 : PZ) * G 0 wN0_d12I1 + (1 : PZ) * G 0 wN0_a2 + (-2 : PZ) * G 0 wN0_a + (1 : PZ) * G 0 wN0_one)) := by
  have s := G_step 0 (by norm_num) wN0_d12I2 lev_wN0_d12I2
  rw [e0_wN0_d12I2, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_d12I2)

theorem SW_wN0_d2I2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_d2I2 (t + 1) 0 0 0 0 = 0 := by

  simp [wN0_d2I2]

theorem pT_wN0_d2I2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_d2I2 a d1 d2 d3 d4 = (1 : PZ) * wN0_d2I1 a d1 d2 d3 d4 + (-1 : PZ) * wN0_d1I1 a d1 d2 d3 d4 + (1 : PZ) * wN0_d1 a d1 d2 d3 d4 := by

  have hs := SW_wN0_d2I2 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_d2I2 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_d2I2, wN0_d1, wN0_d1I1, wN0_d2I1]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_d2I2 : (1 : PZ) * G 0 (TW2 0 wN0_d2I2) = (1 : PZ) * G 0 wN0_d2I1 + (-1 : PZ) * G 0 wN0_d1I1 + (1 : PZ) * G 0 wN0_d1 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_d2I1 a d1 d2 d3 d4 + (-1 : PZ) * wN0_d1I1 a d1 d2 d3 d4 + (1 : PZ) * wN0_d1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN0_d2I2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_d2I2 : E5 0 wN0_d2I2 0 = 0 := by
  rw [E5_zero]; simp [wN0_d2I2]

theorem eq_wN0_d2I2 : (1 : PZ) * G 0 wN0_d2I2 = (1 : PZ) * 0 + X * ((1 : PZ) * ((1 : PZ) * G 0 wN0_d2I1 + (-1 : PZ) * G 0 wN0_d1I1 + (1 : PZ) * G 0 wN0_d1)) := by
  have s := G_step 0 (by norm_num) wN0_d2I2 lev_wN0_d2I2
  rw [e0_wN0_d2I2, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_d2I2)

theorem SW_wN0_I3 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_I3 (t + 1) 0 0 0 0 = (-1 : PZ) * (if a = 1 then (1 : PZ) else 0) + (-1 : PZ) * (if a = 2 then (1 : PZ) else 0) + (1 : PZ) * (1 : PZ) := by

  rcases (show a ≤ 4 ∨ 5 ≤ a by omega) with h | h
  · interval_cases a <;> simp [wN0_I3, Finset.sum_Ico_succ_top] <;> try ring
  · induction a, h using Nat.le_induction with
    | base => simp [wN0_I3, Finset.sum_Ico_succ_top] <;> try ring
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih (by omega)]
      simp only [wN0_I3, show n ≠ 0 by omega, show n + 1 ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
        show n + 1 ≠ 1 by omega, show n + 1 ≠ 2 by omega, show n + 1 ≠ 3 by omega, show n + 1 ≠ 4 by omega,
        show n + 1 + 1 ≠ 1 by omega, show n + 1 + 1 ≠ 2 by omega, show n + 1 + 1 ≠ 3 by omega, show n + 1 + 1 ≠ 4 by omega, if_false]
      push_cast; ring

theorem pT_wN0_I3 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_I3 a d1 d2 d3 d4 = (-1 : PZ) * wN0_I1 a d1 d2 d3 d4 + (1 : PZ) * wN0_one a d1 d2 d3 d4 := by

  have hs := SW_wN0_I3 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_I3 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_I3, wN0_I1, wN0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_I3 : (1 : PZ) * G 0 (TW2 0 wN0_I3) = (-1 : PZ) * G 0 wN0_I1 + (1 : PZ) * G 0 wN0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (-1 : PZ) * wN0_I1 a d1 d2 d3 d4 + (1 : PZ) * wN0_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN0_I3 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_I3 : E5 0 wN0_I3 0 = 0 := by
  rw [E5_zero]; simp [wN0_I3]

theorem eq_wN0_I3 : (1 : PZ) * G 0 wN0_I3 = (1 : PZ) * 0 + X * ((1 : PZ) * ((-1 : PZ) * G 0 wN0_I1 + (1 : PZ) * G 0 wN0_one)) := by
  have s := G_step 0 (by norm_num) wN0_I3 lev_wN0_I3
  rw [e0_wN0_I3, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_I3)

theorem SW_wN0_d1I3 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_d1I3 (t + 1) 0 0 0 0 = 0 := by

  simp [wN0_d1I3]

theorem pT_wN0_d1I3 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_d1I3 a d1 d2 d3 d4 = (1 : PZ) * wN0_d1I2 a d1 d2 d3 d4 := by

  have hs := SW_wN0_d1I3 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_d1I3 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_d1I3, wN0_d1I2]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_d1I3 : (1 : PZ) * G 0 (TW2 0 wN0_d1I3) = (1 : PZ) * G 0 wN0_d1I2 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_d1I2 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN0_d1I3 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_d1I3 : E5 0 wN0_d1I3 0 = 0 := by
  rw [E5_zero]; simp [wN0_d1I3]

theorem eq_wN0_d1I3 : (1 : PZ) * G 0 wN0_d1I3 = (1 : PZ) * 0 + X * ((1 : PZ) * ((1 : PZ) * G 0 wN0_d1I2)) := by
  have s := G_step 0 (by norm_num) wN0_d1I3 lev_wN0_d1I3
  rw [e0_wN0_d1I3, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_d1I3)

theorem SW_wN0_a (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (2 : PZ) * ∑ t ∈ Ico 1 a, wN0_a (t + 1) 0 0 0 0 = (1 : PZ) * (a : PZ) ^ 2 + (1 : PZ) * (a : PZ) + (-2 : PZ) * (1 : PZ) := by

  rcases (show a ≤ 4 ∨ 5 ≤ a by omega) with h | h
  · interval_cases a <;> simp [wN0_a, Finset.sum_Ico_succ_top] <;> try ring
  · induction a, h using Nat.le_induction with
    | base => simp [wN0_a, Finset.sum_Ico_succ_top] <;> try ring
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih (by omega)]
      simp only [wN0_a, show n ≠ 0 by omega, show n + 1 ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
        show n + 1 ≠ 1 by omega, show n + 1 ≠ 2 by omega, show n + 1 ≠ 3 by omega, show n + 1 ≠ 4 by omega,
        show n + 1 + 1 ≠ 1 by omega, show n + 1 + 1 ≠ 2 by omega, show n + 1 + 1 ≠ 3 by omega, show n + 1 + 1 ≠ 4 by omega, if_false]
      push_cast; ring

theorem pT_wN0_a (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (2 : PZ) * TW2 0 wN0_a a d1 d2 d3 d4 = (3 : PZ) * wN0_a a d1 d2 d3 d4 + (1 : PZ) * wN0_a2 a d1 d2 d3 d4 := by

  have hs := SW_wN0_a a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_a (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_a, wN0_a, wN0_a2]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_a : (2 : PZ) * G 0 (TW2 0 wN0_a) = (3 : PZ) * G 0 wN0_a + (1 : PZ) * G 0 wN0_a2 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (3 : PZ) * wN0_a a d1 d2 d3 d4 + (1 : PZ) * wN0_a2 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN0_a a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_a : E5 0 wN0_a 0 = (1 : PZ) := by
  rw [E5_zero]; simp [wN0_a]

theorem eq_wN0_a : (2 : PZ) * G 0 wN0_a = (2 : PZ) * (1 : PZ) + X * ((1 : PZ) * ((3 : PZ) * G 0 wN0_a + (1 : PZ) * G 0 wN0_a2)) := by
  have s := G_step 0 (by norm_num) wN0_a lev_wN0_a
  rw [e0_wN0_a, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (2 : PZ) * s + X * ((1 : PZ) * gT_wN0_a)

theorem SW_wN0_a2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (6 : PZ) * ∑ t ∈ Ico 1 a, wN0_a2 (t + 1) 0 0 0 0 = (2 : PZ) * (a : PZ) ^ 3 + (3 : PZ) * (a : PZ) ^ 2 + (1 : PZ) * (a : PZ) + (-6 : PZ) * (1 : PZ) := by

  rcases (show a ≤ 4 ∨ 5 ≤ a by omega) with h | h
  · interval_cases a <;> simp [wN0_a2, Finset.sum_Ico_succ_top] <;> try ring
  · induction a, h using Nat.le_induction with
    | base => simp [wN0_a2, Finset.sum_Ico_succ_top] <;> try ring
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih (by omega)]
      simp only [wN0_a2, show n ≠ 0 by omega, show n + 1 ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
        show n + 1 ≠ 1 by omega, show n + 1 ≠ 2 by omega, show n + 1 ≠ 3 by omega, show n + 1 ≠ 4 by omega,
        show n + 1 + 1 ≠ 1 by omega, show n + 1 + 1 ≠ 2 by omega, show n + 1 + 1 ≠ 3 by omega, show n + 1 + 1 ≠ 4 by omega, if_false]
      push_cast; ring

theorem pT_wN0_a2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (6 : PZ) * TW2 0 wN0_a2 a d1 d2 d3 d4 = (9 : PZ) * wN0_a2 a d1 d2 d3 d4 + (13 : PZ) * wN0_a a d1 d2 d3 d4 + (2 : PZ) * wN0_a3 a d1 d2 d3 d4 := by

  have hs := SW_wN0_a2 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_a2 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_a2, wN0_a, wN0_a2, wN0_a3]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_a2 : (6 : PZ) * G 0 (TW2 0 wN0_a2) = (9 : PZ) * G 0 wN0_a2 + (13 : PZ) * G 0 wN0_a + (2 : PZ) * G 0 wN0_a3 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (9 : PZ) * wN0_a2 a d1 d2 d3 d4 + (13 : PZ) * wN0_a a d1 d2 d3 d4 + (2 : PZ) * wN0_a3 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN0_a2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_a2 : E5 0 wN0_a2 0 = (1 : PZ) := by
  rw [E5_zero]; simp [wN0_a2]

theorem eq_wN0_a2 : (6 : PZ) * G 0 wN0_a2 = (6 : PZ) * (1 : PZ) + X * ((1 : PZ) * ((9 : PZ) * G 0 wN0_a2 + (13 : PZ) * G 0 wN0_a + (2 : PZ) * G 0 wN0_a3)) := by
  have s := G_step 0 (by norm_num) wN0_a2 lev_wN0_a2
  rw [e0_wN0_a2, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (6 : PZ) * s + X * ((1 : PZ) * gT_wN0_a2)

theorem SW_wN0_a2d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_a2d1 (t + 1) 0 0 0 0 = 0 := by

  simp [wN0_a2d1]

theorem pT_wN0_a2d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_a2d1 a d1 d2 d3 d4 = (1 : PZ) * wN0_a2d1 a d1 d2 d3 d4 + (2 : PZ) * wN0_ad1 a d1 d2 d3 d4 + (1 : PZ) * wN0_d1 a d1 d2 d3 d4 + (4 : PZ) * wN0_a a d1 d2 d3 d4 + (-4 : PZ) * wN0_one a d1 d2 d3 d4 := by

  have hs := SW_wN0_a2d1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_a2d1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_a2d1, wN0_a, wN0_a2d1, wN0_ad1, wN0_d1, wN0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_a2d1 : (1 : PZ) * G 0 (TW2 0 wN0_a2d1) = (1 : PZ) * G 0 wN0_a2d1 + (2 : PZ) * G 0 wN0_ad1 + (1 : PZ) * G 0 wN0_d1 + (4 : PZ) * G 0 wN0_a + (-4 : PZ) * G 0 wN0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_a2d1 a d1 d2 d3 d4 + (2 : PZ) * wN0_ad1 a d1 d2 d3 d4 + (1 : PZ) * wN0_d1 a d1 d2 d3 d4 + (4 : PZ) * wN0_a a d1 d2 d3 d4 + (-4 : PZ) * wN0_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN0_a2d1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_a2d1 : E5 0 wN0_a2d1 0 = 0 := by
  rw [E5_zero]; simp [wN0_a2d1]

theorem eq_wN0_a2d1 : (1 : PZ) * G 0 wN0_a2d1 = (1 : PZ) * 0 + X * ((1 : PZ) * ((1 : PZ) * G 0 wN0_a2d1 + (2 : PZ) * G 0 wN0_ad1 + (1 : PZ) * G 0 wN0_d1 + (4 : PZ) * G 0 wN0_a + (-4 : PZ) * G 0 wN0_one)) := by
  have s := G_step 0 (by norm_num) wN0_a2d1 lev_wN0_a2d1
  rw [e0_wN0_a2d1, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_a2d1)

theorem SW_wN0_a3 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (4 : PZ) * ∑ t ∈ Ico 1 a, wN0_a3 (t + 1) 0 0 0 0 = (1 : PZ) * (a : PZ) ^ 4 + (2 : PZ) * (a : PZ) ^ 3 + (1 : PZ) * (a : PZ) ^ 2 + (-4 : PZ) * (1 : PZ) := by

  rcases (show a ≤ 4 ∨ 5 ≤ a by omega) with h | h
  · interval_cases a <;> simp [wN0_a3, Finset.sum_Ico_succ_top] <;> try ring
  · induction a, h using Nat.le_induction with
    | base => simp [wN0_a3, Finset.sum_Ico_succ_top] <;> try ring
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih (by omega)]
      simp only [wN0_a3, show n ≠ 0 by omega, show n + 1 ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
        show n + 1 ≠ 1 by omega, show n + 1 ≠ 2 by omega, show n + 1 ≠ 3 by omega, show n + 1 ≠ 4 by omega,
        show n + 1 + 1 ≠ 1 by omega, show n + 1 + 1 ≠ 2 by omega, show n + 1 + 1 ≠ 3 by omega, show n + 1 + 1 ≠ 4 by omega, if_false]
      push_cast; ring

theorem pT_wN0_a3 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (4 : PZ) * TW2 0 wN0_a3 a d1 d2 d3 d4 = (6 : PZ) * wN0_a3 a d1 d2 d3 d4 + (13 : PZ) * wN0_a2 a d1 d2 d3 d4 + (12 : PZ) * wN0_a a d1 d2 d3 d4 + (1 : PZ) * wN0_a4 a d1 d2 d3 d4 := by

  have hs := SW_wN0_a3 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_a3 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_a3, wN0_a, wN0_a2, wN0_a3, wN0_a4]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_a3 : (4 : PZ) * G 0 (TW2 0 wN0_a3) = (6 : PZ) * G 0 wN0_a3 + (13 : PZ) * G 0 wN0_a2 + (12 : PZ) * G 0 wN0_a + (1 : PZ) * G 0 wN0_a4 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (6 : PZ) * wN0_a3 a d1 d2 d3 d4 + (13 : PZ) * wN0_a2 a d1 d2 d3 d4 + (12 : PZ) * wN0_a a d1 d2 d3 d4 + (1 : PZ) * wN0_a4 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN0_a3 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_a3 : E5 0 wN0_a3 0 = (1 : PZ) := by
  rw [E5_zero]; simp [wN0_a3]

theorem eq_wN0_a3 : (4 : PZ) * G 0 wN0_a3 = (4 : PZ) * (1 : PZ) + X * ((1 : PZ) * ((6 : PZ) * G 0 wN0_a3 + (13 : PZ) * G 0 wN0_a2 + (12 : PZ) * G 0 wN0_a + (1 : PZ) * G 0 wN0_a4)) := by
  have s := G_step 0 (by norm_num) wN0_a3 lev_wN0_a3
  rw [e0_wN0_a3, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (4 : PZ) * s + X * ((1 : PZ) * gT_wN0_a3)

theorem SW_wN0_ad1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_ad1 (t + 1) 0 0 0 0 = 0 := by

  simp [wN0_ad1]

theorem pT_wN0_ad1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_ad1 a d1 d2 d3 d4 = (1 : PZ) * wN0_ad1 a d1 d2 d3 d4 + (1 : PZ) * wN0_d1 a d1 d2 d3 d4 + (2 : PZ) * wN0_a a d1 d2 d3 d4 + (-2 : PZ) * wN0_one a d1 d2 d3 d4 := by

  have hs := SW_wN0_ad1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_ad1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_ad1, wN0_a, wN0_ad1, wN0_d1, wN0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_ad1 : (1 : PZ) * G 0 (TW2 0 wN0_ad1) = (1 : PZ) * G 0 wN0_ad1 + (1 : PZ) * G 0 wN0_d1 + (2 : PZ) * G 0 wN0_a + (-2 : PZ) * G 0 wN0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_ad1 a d1 d2 d3 d4 + (1 : PZ) * wN0_d1 a d1 d2 d3 d4 + (2 : PZ) * wN0_a a d1 d2 d3 d4 + (-2 : PZ) * wN0_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN0_ad1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_ad1 : E5 0 wN0_ad1 0 = 0 := by
  rw [E5_zero]; simp [wN0_ad1]

theorem eq_wN0_ad1 : (1 : PZ) * G 0 wN0_ad1 = (1 : PZ) * 0 + X * ((1 : PZ) * ((1 : PZ) * G 0 wN0_ad1 + (1 : PZ) * G 0 wN0_d1 + (2 : PZ) * G 0 wN0_a + (-2 : PZ) * G 0 wN0_one)) := by
  have s := G_step 0 (by norm_num) wN0_ad1 lev_wN0_ad1
  rw [e0_wN0_ad1, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_ad1)

theorem SW_wN0_ad12 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_ad12 (t + 1) 0 0 0 0 = 0 := by

  simp [wN0_ad12]

theorem pT_wN0_ad12 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_ad12 a d1 d2 d3 d4 = (1 : PZ) * wN0_ad12 a d1 d2 d3 d4 + (1 : PZ) * wN0_d12 a d1 d2 d3 d4 + (2 : PZ) * wN0_a2 a d1 d2 d3 d4 + (-4 : PZ) * wN0_a a d1 d2 d3 d4 + (2 : PZ) * wN0_one a d1 d2 d3 d4 := by

  have hs := SW_wN0_ad12 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_ad12 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_ad12, wN0_a, wN0_a2, wN0_ad12, wN0_d12, wN0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_ad12 : (1 : PZ) * G 0 (TW2 0 wN0_ad12) = (1 : PZ) * G 0 wN0_ad12 + (1 : PZ) * G 0 wN0_d12 + (2 : PZ) * G 0 wN0_a2 + (-4 : PZ) * G 0 wN0_a + (2 : PZ) * G 0 wN0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_ad12 a d1 d2 d3 d4 + (1 : PZ) * wN0_d12 a d1 d2 d3 d4 + (2 : PZ) * wN0_a2 a d1 d2 d3 d4 + (-4 : PZ) * wN0_a a d1 d2 d3 d4 + (2 : PZ) * wN0_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN0_ad12 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_ad12 : E5 0 wN0_ad12 0 = 0 := by
  rw [E5_zero]; simp [wN0_ad12]

theorem eq_wN0_ad12 : (1 : PZ) * G 0 wN0_ad12 = (1 : PZ) * 0 + X * ((1 : PZ) * ((1 : PZ) * G 0 wN0_ad12 + (1 : PZ) * G 0 wN0_d12 + (2 : PZ) * G 0 wN0_a2 + (-4 : PZ) * G 0 wN0_a + (2 : PZ) * G 0 wN0_one)) := by
  have s := G_step 0 (by norm_num) wN0_ad12 lev_wN0_ad12
  rw [e0_wN0_ad12, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_ad12)

theorem SW_wN0_ad2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_ad2 (t + 1) 0 0 0 0 = 0 := by

  simp [wN0_ad2]

theorem pT_wN0_ad2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_ad2 a d1 d2 d3 d4 = (1 : PZ) * wN0_ad2 a d1 d2 d3 d4 + (1 : PZ) * wN0_d2 a d1 d2 d3 d4 + (-2 : PZ) * wN0_d1I1 a d1 d2 d3 d4 + (2 : PZ) * wN0_d1 a d1 d2 d3 d4 + (3 : PZ) * wN0_a a d1 d2 d3 d4 + (3 : PZ) * wN0_I1 a d1 d2 d3 d4 + (-6 : PZ) * wN0_one a d1 d2 d3 d4 := by

  have hs := SW_wN0_ad2 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_ad2 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_ad2, wN0_I1, wN0_a, wN0_ad2, wN0_d1, wN0_d1I1, wN0_d2, wN0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_ad2 : (1 : PZ) * G 0 (TW2 0 wN0_ad2) = (1 : PZ) * G 0 wN0_ad2 + (1 : PZ) * G 0 wN0_d2 + (-2 : PZ) * G 0 wN0_d1I1 + (2 : PZ) * G 0 wN0_d1 + (3 : PZ) * G 0 wN0_a + (3 : PZ) * G 0 wN0_I1 + (-6 : PZ) * G 0 wN0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_ad2 a d1 d2 d3 d4 + (1 : PZ) * wN0_d2 a d1 d2 d3 d4 + (-2 : PZ) * wN0_d1I1 a d1 d2 d3 d4 + (2 : PZ) * wN0_d1 a d1 d2 d3 d4 + (3 : PZ) * wN0_a a d1 d2 d3 d4 + (3 : PZ) * wN0_I1 a d1 d2 d3 d4 + (-6 : PZ) * wN0_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN0_ad2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_ad2 : E5 0 wN0_ad2 0 = 0 := by
  rw [E5_zero]; simp [wN0_ad2]

theorem eq_wN0_ad2 : (1 : PZ) * G 0 wN0_ad2 = (1 : PZ) * 0 + X * ((1 : PZ) * ((1 : PZ) * G 0 wN0_ad2 + (1 : PZ) * G 0 wN0_d2 + (-2 : PZ) * G 0 wN0_d1I1 + (2 : PZ) * G 0 wN0_d1 + (3 : PZ) * G 0 wN0_a + (3 : PZ) * G 0 wN0_I1 + (-6 : PZ) * G 0 wN0_one)) := by
  have s := G_step 0 (by norm_num) wN0_ad2 lev_wN0_ad2
  rw [e0_wN0_ad2, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_ad2)

theorem SW_wN0_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_d1 (t + 1) 0 0 0 0 = 0 := by

  simp [wN0_d1]

theorem pT_wN0_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_d1 a d1 d2 d3 d4 = (1 : PZ) * wN0_d1 a d1 d2 d3 d4 + (1 : PZ) * wN0_a a d1 d2 d3 d4 + (-1 : PZ) * wN0_one a d1 d2 d3 d4 := by

  have hs := SW_wN0_d1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_d1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_d1, wN0_a, wN0_d1, wN0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_d1 : (1 : PZ) * G 0 (TW2 0 wN0_d1) = (1 : PZ) * G 0 wN0_d1 + (1 : PZ) * G 0 wN0_a + (-1 : PZ) * G 0 wN0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_d1 a d1 d2 d3 d4 + (1 : PZ) * wN0_a a d1 d2 d3 d4 + (-1 : PZ) * wN0_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN0_d1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_d1 : E5 0 wN0_d1 0 = 0 := by
  rw [E5_zero]; simp [wN0_d1]

theorem eq_wN0_d1 : (1 : PZ) * G 0 wN0_d1 = (1 : PZ) * 0 + X * ((1 : PZ) * ((1 : PZ) * G 0 wN0_d1 + (1 : PZ) * G 0 wN0_a + (-1 : PZ) * G 0 wN0_one)) := by
  have s := G_step 0 (by norm_num) wN0_d1 lev_wN0_d1
  rw [e0_wN0_d1, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_d1)

theorem SW_wN0_d12 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_d12 (t + 1) 0 0 0 0 = 0 := by

  simp [wN0_d12]

theorem pT_wN0_d12 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_d12 a d1 d2 d3 d4 = (1 : PZ) * wN0_d12 a d1 d2 d3 d4 + (1 : PZ) * wN0_a2 a d1 d2 d3 d4 + (-2 : PZ) * wN0_a a d1 d2 d3 d4 + (1 : PZ) * wN0_one a d1 d2 d3 d4 := by

  have hs := SW_wN0_d12 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_d12 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_d12, wN0_a, wN0_a2, wN0_d12, wN0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_d12 : (1 : PZ) * G 0 (TW2 0 wN0_d12) = (1 : PZ) * G 0 wN0_d12 + (1 : PZ) * G 0 wN0_a2 + (-2 : PZ) * G 0 wN0_a + (1 : PZ) * G 0 wN0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_d12 a d1 d2 d3 d4 + (1 : PZ) * wN0_a2 a d1 d2 d3 d4 + (-2 : PZ) * wN0_a a d1 d2 d3 d4 + (1 : PZ) * wN0_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN0_d12 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_d12 : E5 0 wN0_d12 0 = 0 := by
  rw [E5_zero]; simp [wN0_d12]

theorem eq_wN0_d12 : (1 : PZ) * G 0 wN0_d12 = (1 : PZ) * 0 + X * ((1 : PZ) * ((1 : PZ) * G 0 wN0_d12 + (1 : PZ) * G 0 wN0_a2 + (-2 : PZ) * G 0 wN0_a + (1 : PZ) * G 0 wN0_one)) := by
  have s := G_step 0 (by norm_num) wN0_d12 lev_wN0_d12
  rw [e0_wN0_d12, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_d12)

theorem SW_wN0_d13 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_d13 (t + 1) 0 0 0 0 = 0 := by

  simp [wN0_d13]

theorem pT_wN0_d13 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_d13 a d1 d2 d3 d4 = (1 : PZ) * wN0_d13 a d1 d2 d3 d4 + (1 : PZ) * wN0_a3 a d1 d2 d3 d4 + (-3 : PZ) * wN0_a2 a d1 d2 d3 d4 + (3 : PZ) * wN0_a a d1 d2 d3 d4 + (-1 : PZ) * wN0_one a d1 d2 d3 d4 := by

  have hs := SW_wN0_d13 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_d13 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_d13, wN0_a, wN0_a2, wN0_a3, wN0_d13, wN0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_d13 : (1 : PZ) * G 0 (TW2 0 wN0_d13) = (1 : PZ) * G 0 wN0_d13 + (1 : PZ) * G 0 wN0_a3 + (-3 : PZ) * G 0 wN0_a2 + (3 : PZ) * G 0 wN0_a + (-1 : PZ) * G 0 wN0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_d13 a d1 d2 d3 d4 + (1 : PZ) * wN0_a3 a d1 d2 d3 d4 + (-3 : PZ) * wN0_a2 a d1 d2 d3 d4 + (3 : PZ) * wN0_a a d1 d2 d3 d4 + (-1 : PZ) * wN0_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN0_d13 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_d13 : E5 0 wN0_d13 0 = 0 := by
  rw [E5_zero]; simp [wN0_d13]

theorem eq_wN0_d13 : (1 : PZ) * G 0 wN0_d13 = (1 : PZ) * 0 + X * ((1 : PZ) * ((1 : PZ) * G 0 wN0_d13 + (1 : PZ) * G 0 wN0_a3 + (-3 : PZ) * G 0 wN0_a2 + (3 : PZ) * G 0 wN0_a + (-1 : PZ) * G 0 wN0_one)) := by
  have s := G_step 0 (by norm_num) wN0_d13 lev_wN0_d13
  rw [e0_wN0_d13, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_d13)

theorem SW_wN0_d1d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_d1d2 (t + 1) 0 0 0 0 = 0 := by

  simp [wN0_d1d2]

theorem pT_wN0_d1d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_d1d2 a d1 d2 d3 d4 = (1 : PZ) * wN0_d1d2 a d1 d2 d3 d4 + (1 : PZ) * wN0_ad1 a d1 d2 d3 d4 + (-1 : PZ) * wN0_d1 a d1 d2 d3 d4 := by

  have hs := SW_wN0_d1d2 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_d1d2 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_d1d2, wN0_ad1, wN0_d1, wN0_d1d2]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_d1d2 : (1 : PZ) * G 0 (TW2 0 wN0_d1d2) = (1 : PZ) * G 0 wN0_d1d2 + (1 : PZ) * G 0 wN0_ad1 + (-1 : PZ) * G 0 wN0_d1 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_d1d2 a d1 d2 d3 d4 + (1 : PZ) * wN0_ad1 a d1 d2 d3 d4 + (-1 : PZ) * wN0_d1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN0_d1d2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_d1d2 : E5 0 wN0_d1d2 0 = 0 := by
  rw [E5_zero]; simp [wN0_d1d2]

theorem eq_wN0_d1d2 : (1 : PZ) * G 0 wN0_d1d2 = (1 : PZ) * 0 + X * ((1 : PZ) * ((1 : PZ) * G 0 wN0_d1d2 + (1 : PZ) * G 0 wN0_ad1 + (-1 : PZ) * G 0 wN0_d1)) := by
  have s := G_step 0 (by norm_num) wN0_d1d2 lev_wN0_d1d2
  rw [e0_wN0_d1d2, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_d1d2)

theorem SW_wN0_d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_d2 (t + 1) 0 0 0 0 = 0 := by

  simp [wN0_d2]

theorem pT_wN0_d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_d2 a d1 d2 d3 d4 = (1 : PZ) * wN0_d2 a d1 d2 d3 d4 + (-1 : PZ) * wN0_d1I1 a d1 d2 d3 d4 + (1 : PZ) * wN0_d1 a d1 d2 d3 d4 + (1 : PZ) * wN0_a a d1 d2 d3 d4 + (1 : PZ) * wN0_I1 a d1 d2 d3 d4 + (-2 : PZ) * wN0_one a d1 d2 d3 d4 := by

  have hs := SW_wN0_d2 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_d2 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_d2, wN0_I1, wN0_a, wN0_d1, wN0_d1I1, wN0_d2, wN0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_d2 : (1 : PZ) * G 0 (TW2 0 wN0_d2) = (1 : PZ) * G 0 wN0_d2 + (-1 : PZ) * G 0 wN0_d1I1 + (1 : PZ) * G 0 wN0_d1 + (1 : PZ) * G 0 wN0_a + (1 : PZ) * G 0 wN0_I1 + (-2 : PZ) * G 0 wN0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_d2 a d1 d2 d3 d4 + (-1 : PZ) * wN0_d1I1 a d1 d2 d3 d4 + (1 : PZ) * wN0_d1 a d1 d2 d3 d4 + (1 : PZ) * wN0_a a d1 d2 d3 d4 + (1 : PZ) * wN0_I1 a d1 d2 d3 d4 + (-2 : PZ) * wN0_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN0_d2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_d2 : E5 0 wN0_d2 0 = 0 := by
  rw [E5_zero]; simp [wN0_d2]

theorem eq_wN0_d2 : (1 : PZ) * G 0 wN0_d2 = (1 : PZ) * 0 + X * ((1 : PZ) * ((1 : PZ) * G 0 wN0_d2 + (-1 : PZ) * G 0 wN0_d1I1 + (1 : PZ) * G 0 wN0_d1 + (1 : PZ) * G 0 wN0_a + (1 : PZ) * G 0 wN0_I1 + (-2 : PZ) * G 0 wN0_one)) := by
  have s := G_step 0 (by norm_num) wN0_d2 lev_wN0_d2
  rw [e0_wN0_d2, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_d2)

theorem SW_wN0_d3 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN0_d3 (t + 1) 0 0 0 0 = 0 := by

  simp [wN0_d3]

theorem pT_wN0_d3 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wN0_d3 a d1 d2 d3 d4 = (1 : PZ) * wN0_d3 a d1 d2 d3 d4 + (-1 : PZ) * wN0_d2I1 a d1 d2 d3 d4 + (1 : PZ) * wN0_d2 a d1 d2 d3 d4 + (-1 : PZ) * wN0_d1I1 a d1 d2 d3 d4 + (-1 : PZ) * wN0_d1I2 a d1 d2 d3 d4 + (1 : PZ) * wN0_d1 a d1 d2 d3 d4 + (1 : PZ) * wN0_a a d1 d2 d3 d4 + (2 : PZ) * wN0_I1 a d1 d2 d3 d4 + (1 : PZ) * wN0_I2 a d1 d2 d3 d4 + (-3 : PZ) * wN0_one a d1 d2 d3 d4 := by

  have hs := SW_wN0_d3 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN0_d3 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN0_d3, wN0_I1, wN0_I2, wN0_a, wN0_d1, wN0_d1I1, wN0_d1I2, wN0_d2, wN0_d2I1, wN0_d3, wN0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN0_d3 : (1 : PZ) * G 0 (TW2 0 wN0_d3) = (1 : PZ) * G 0 wN0_d3 + (-1 : PZ) * G 0 wN0_d2I1 + (1 : PZ) * G 0 wN0_d2 + (-1 : PZ) * G 0 wN0_d1I1 + (-1 : PZ) * G 0 wN0_d1I2 + (1 : PZ) * G 0 wN0_d1 + (1 : PZ) * G 0 wN0_a + (2 : PZ) * G 0 wN0_I1 + (1 : PZ) * G 0 wN0_I2 + (-3 : PZ) * G 0 wN0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_d3 a d1 d2 d3 d4 + (-1 : PZ) * wN0_d2I1 a d1 d2 d3 d4 + (1 : PZ) * wN0_d2 a d1 d2 d3 d4 + (-1 : PZ) * wN0_d1I1 a d1 d2 d3 d4 + (-1 : PZ) * wN0_d1I2 a d1 d2 d3 d4 + (1 : PZ) * wN0_d1 a d1 d2 d3 d4 + (1 : PZ) * wN0_a a d1 d2 d3 d4 + (2 : PZ) * wN0_I1 a d1 d2 d3 d4 + (1 : PZ) * wN0_I2 a d1 d2 d3 d4 + (-3 : PZ) * wN0_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN0_d3 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN0_d3 : E5 0 wN0_d3 0 = 0 := by
  rw [E5_zero]; simp [wN0_d3]

theorem eq_wN0_d3 : (1 : PZ) * G 0 wN0_d3 = (1 : PZ) * 0 + X * ((1 : PZ) * ((1 : PZ) * G 0 wN0_d3 + (-1 : PZ) * G 0 wN0_d2I1 + (1 : PZ) * G 0 wN0_d2 + (-1 : PZ) * G 0 wN0_d1I1 + (-1 : PZ) * G 0 wN0_d1I2 + (1 : PZ) * G 0 wN0_d1 + (1 : PZ) * G 0 wN0_a + (2 : PZ) * G 0 wN0_I1 + (1 : PZ) * G 0 wN0_I2 + (-3 : PZ) * G 0 wN0_one)) := by
  have s := G_step 0 (by norm_num) wN0_d3 lev_wN0_d3
  rw [e0_wN0_d3, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN0_d3)

theorem SW_wC0_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC0_one (t + 1) 0 0 0 0 = (1 : PZ) * wZ a d1 d2 d3 d4 := by
  simp [wC0_one, wZ]

theorem pT_wC0_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wC0_one a d1 d2 d3 d4 = (cs) * wC0_one a d1 d2 d3 d4 + (1 : PZ) * wZ a d1 d2 d3 d4 := by

  have hs := SW_wC0_one a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC0_one (t + 1) 0 0 0 0) = Sv at hs ⊢

  generalize wZ a d1 d2 d3 d4 = Zv at hs ⊢

  simp only [cr, Dz, wC0_one, wC0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC0_one : (1 : PZ) * G 0 (TW2 0 wC0_one) = (cs) * G 0 wC0_one + (1 : PZ) * G 0 wZ := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (cs) * wC0_one a d1 d2 d3 d4 + (1 : PZ) * wZ a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC0_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC0_one : E5 0 wC0_one 0 = cs := by
  rw [E5_zero]; simp [wC0_one]

theorem eq_wC0_one : (1 : PZ) * G 0 wC0_one = (1 : PZ) * cs + X * ((1 : PZ) * ((cs) * G 0 wC0_one + (1 : PZ) * G 0 wZ)) := by
  have s := G_step 0 (by norm_num) wC0_one lev_wC0_one
  rw [e0_wC0_one, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wC0_one)

theorem SW_wC0_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC0_d1 (t + 1) 0 0 0 0 = 0 := by
  simp [wC0_d1, wZ]

theorem pT_wC0_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wC0_d1 a d1 d2 d3 d4 = (cs) * wC0_d1 a d1 d2 d3 d4 + (cs ^ 2) * wN0_a a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN0_one a d1 d2 d3 d4 := by

  have hs := SW_wC0_d1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC0_d1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wC0_d1, wC0_d1, wN0_a, wN0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC0_d1 : (1 : PZ) * G 0 (TW2 0 wC0_d1) = (cs) * G 0 wC0_d1 + (cs ^ 2) * G 0 wN0_a + ((-1) * cs ^ 2) * G 0 wN0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (cs) * wC0_d1 a d1 d2 d3 d4 + (cs ^ 2) * wN0_a a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN0_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC0_d1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC0_d1 : E5 0 wC0_d1 0 = 0 := by
  rw [E5_zero]; simp [wC0_d1]

theorem eq_wC0_d1 : (1 : PZ) * G 0 wC0_d1 = (1 : PZ) * 0 + X * ((1 : PZ) * ((cs) * G 0 wC0_d1 + (cs ^ 2) * G 0 wN0_a + ((-1) * cs ^ 2) * G 0 wN0_one)) := by
  have s := G_step 0 (by norm_num) wC0_d1 lev_wC0_d1
  rw [e0_wC0_d1, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wC0_d1)

theorem SW_wC0_d12 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC0_d12 (t + 1) 0 0 0 0 = 0 := by
  simp [wC0_d12, wZ]

theorem pT_wC0_d12 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wC0_d12 a d1 d2 d3 d4 = (cs) * wC0_d12 a d1 d2 d3 d4 + (cs ^ 2) * wN0_a2 a d1 d2 d3 d4 + ((-2) * cs ^ 2) * wN0_a a d1 d2 d3 d4 + (cs ^ 2) * wN0_one a d1 d2 d3 d4 := by

  have hs := SW_wC0_d12 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC0_d12 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wC0_d12, wC0_d12, wN0_a, wN0_a2, wN0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC0_d12 : (1 : PZ) * G 0 (TW2 0 wC0_d12) = (cs) * G 0 wC0_d12 + (cs ^ 2) * G 0 wN0_a2 + ((-2) * cs ^ 2) * G 0 wN0_a + (cs ^ 2) * G 0 wN0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (cs) * wC0_d12 a d1 d2 d3 d4 + (cs ^ 2) * wN0_a2 a d1 d2 d3 d4 + ((-2) * cs ^ 2) * wN0_a a d1 d2 d3 d4 + (cs ^ 2) * wN0_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC0_d12 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC0_d12 : E5 0 wC0_d12 0 = 0 := by
  rw [E5_zero]; simp [wC0_d12]

theorem eq_wC0_d12 : (1 : PZ) * G 0 wC0_d12 = (1 : PZ) * 0 + X * ((1 : PZ) * ((cs) * G 0 wC0_d12 + (cs ^ 2) * G 0 wN0_a2 + ((-2) * cs ^ 2) * G 0 wN0_a + (cs ^ 2) * G 0 wN0_one)) := by
  have s := G_step 0 (by norm_num) wC0_d12 lev_wC0_d12
  rw [e0_wC0_d12, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wC0_d12)

theorem SW_wC0_d12d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC0_d12d2 (t + 1) 0 0 0 0 = 0 := by
  simp [wC0_d12d2, wZ]

theorem pT_wC0_d12d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wC0_d12d2 a d1 d2 d3 d4 = (cs) * wC0_d12d2 a d1 d2 d3 d4 + (cs ^ 2) * wN0_a2d1 a d1 d2 d3 d4 + ((-2) * cs ^ 2) * wN0_ad1 a d1 d2 d3 d4 + (cs ^ 2) * wN0_d1 a d1 d2 d3 d4 := by

  have hs := SW_wC0_d12d2 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC0_d12d2 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wC0_d12d2, wC0_d12d2, wN0_a2d1, wN0_ad1, wN0_d1]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC0_d12d2 : (1 : PZ) * G 0 (TW2 0 wC0_d12d2) = (cs) * G 0 wC0_d12d2 + (cs ^ 2) * G 0 wN0_a2d1 + ((-2) * cs ^ 2) * G 0 wN0_ad1 + (cs ^ 2) * G 0 wN0_d1 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (cs) * wC0_d12d2 a d1 d2 d3 d4 + (cs ^ 2) * wN0_a2d1 a d1 d2 d3 d4 + ((-2) * cs ^ 2) * wN0_ad1 a d1 d2 d3 d4 + (cs ^ 2) * wN0_d1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC0_d12d2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC0_d12d2 : E5 0 wC0_d12d2 0 = 0 := by
  rw [E5_zero]; simp [wC0_d12d2]

theorem eq_wC0_d12d2 : (1 : PZ) * G 0 wC0_d12d2 = (1 : PZ) * 0 + X * ((1 : PZ) * ((cs) * G 0 wC0_d12d2 + (cs ^ 2) * G 0 wN0_a2d1 + ((-2) * cs ^ 2) * G 0 wN0_ad1 + (cs ^ 2) * G 0 wN0_d1)) := by
  have s := G_step 0 (by norm_num) wC0_d12d2 lev_wC0_d12d2
  rw [e0_wC0_d12d2, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wC0_d12d2)

theorem SW_wC0_d13 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC0_d13 (t + 1) 0 0 0 0 = 0 := by
  simp [wC0_d13, wZ]

theorem pT_wC0_d13 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wC0_d13 a d1 d2 d3 d4 = (cs) * wC0_d13 a d1 d2 d3 d4 + (cs ^ 2) * wN0_a3 a d1 d2 d3 d4 + ((-3) * cs ^ 2) * wN0_a2 a d1 d2 d3 d4 + (3 * cs ^ 2) * wN0_a a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN0_one a d1 d2 d3 d4 := by

  have hs := SW_wC0_d13 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC0_d13 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wC0_d13, wC0_d13, wN0_a, wN0_a2, wN0_a3, wN0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC0_d13 : (1 : PZ) * G 0 (TW2 0 wC0_d13) = (cs) * G 0 wC0_d13 + (cs ^ 2) * G 0 wN0_a3 + ((-3) * cs ^ 2) * G 0 wN0_a2 + (3 * cs ^ 2) * G 0 wN0_a + ((-1) * cs ^ 2) * G 0 wN0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (cs) * wC0_d13 a d1 d2 d3 d4 + (cs ^ 2) * wN0_a3 a d1 d2 d3 d4 + ((-3) * cs ^ 2) * wN0_a2 a d1 d2 d3 d4 + (3 * cs ^ 2) * wN0_a a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN0_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC0_d13 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC0_d13 : E5 0 wC0_d13 0 = 0 := by
  rw [E5_zero]; simp [wC0_d13]

theorem eq_wC0_d13 : (1 : PZ) * G 0 wC0_d13 = (1 : PZ) * 0 + X * ((1 : PZ) * ((cs) * G 0 wC0_d13 + (cs ^ 2) * G 0 wN0_a3 + ((-3) * cs ^ 2) * G 0 wN0_a2 + (3 * cs ^ 2) * G 0 wN0_a + ((-1) * cs ^ 2) * G 0 wN0_one)) := by
  have s := G_step 0 (by norm_num) wC0_d13 lev_wC0_d13
  rw [e0_wC0_d13, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wC0_d13)

theorem SW_wC0_d14 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC0_d14 (t + 1) 0 0 0 0 = 0 := by
  simp [wC0_d14, wZ]

theorem pT_wC0_d14 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wC0_d14 a d1 d2 d3 d4 = (cs) * wC0_d14 a d1 d2 d3 d4 + (cs ^ 2) * wN0_a4 a d1 d2 d3 d4 + ((-4) * cs ^ 2) * wN0_a3 a d1 d2 d3 d4 + (6 * cs ^ 2) * wN0_a2 a d1 d2 d3 d4 + ((-4) * cs ^ 2) * wN0_a a d1 d2 d3 d4 + (cs ^ 2) * wN0_one a d1 d2 d3 d4 := by

  have hs := SW_wC0_d14 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC0_d14 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wC0_d14, wC0_d14, wN0_a, wN0_a2, wN0_a3, wN0_a4, wN0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC0_d14 : (1 : PZ) * G 0 (TW2 0 wC0_d14) = (cs) * G 0 wC0_d14 + (cs ^ 2) * G 0 wN0_a4 + ((-4) * cs ^ 2) * G 0 wN0_a3 + (6 * cs ^ 2) * G 0 wN0_a2 + ((-4) * cs ^ 2) * G 0 wN0_a + (cs ^ 2) * G 0 wN0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (cs) * wC0_d14 a d1 d2 d3 d4 + (cs ^ 2) * wN0_a4 a d1 d2 d3 d4 + ((-4) * cs ^ 2) * wN0_a3 a d1 d2 d3 d4 + (6 * cs ^ 2) * wN0_a2 a d1 d2 d3 d4 + ((-4) * cs ^ 2) * wN0_a a d1 d2 d3 d4 + (cs ^ 2) * wN0_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC0_d14 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC0_d14 : E5 0 wC0_d14 0 = 0 := by
  rw [E5_zero]; simp [wC0_d14]

theorem eq_wC0_d14 : (1 : PZ) * G 0 wC0_d14 = (1 : PZ) * 0 + X * ((1 : PZ) * ((cs) * G 0 wC0_d14 + (cs ^ 2) * G 0 wN0_a4 + ((-4) * cs ^ 2) * G 0 wN0_a3 + (6 * cs ^ 2) * G 0 wN0_a2 + ((-4) * cs ^ 2) * G 0 wN0_a + (cs ^ 2) * G 0 wN0_one)) := by
  have s := G_step 0 (by norm_num) wC0_d14 lev_wC0_d14
  rw [e0_wC0_d14, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wC0_d14)

theorem SW_wC0_d1d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC0_d1d2 (t + 1) 0 0 0 0 = 0 := by
  simp [wC0_d1d2, wZ]

theorem pT_wC0_d1d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wC0_d1d2 a d1 d2 d3 d4 = (cs) * wC0_d1d2 a d1 d2 d3 d4 + (cs ^ 2) * wN0_ad1 a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN0_d1 a d1 d2 d3 d4 := by

  have hs := SW_wC0_d1d2 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC0_d1d2 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wC0_d1d2, wC0_d1d2, wN0_ad1, wN0_d1]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC0_d1d2 : (1 : PZ) * G 0 (TW2 0 wC0_d1d2) = (cs) * G 0 wC0_d1d2 + (cs ^ 2) * G 0 wN0_ad1 + ((-1) * cs ^ 2) * G 0 wN0_d1 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (cs) * wC0_d1d2 a d1 d2 d3 d4 + (cs ^ 2) * wN0_ad1 a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN0_d1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC0_d1d2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC0_d1d2 : E5 0 wC0_d1d2 0 = 0 := by
  rw [E5_zero]; simp [wC0_d1d2]

theorem eq_wC0_d1d2 : (1 : PZ) * G 0 wC0_d1d2 = (1 : PZ) * 0 + X * ((1 : PZ) * ((cs) * G 0 wC0_d1d2 + (cs ^ 2) * G 0 wN0_ad1 + ((-1) * cs ^ 2) * G 0 wN0_d1)) := by
  have s := G_step 0 (by norm_num) wC0_d1d2 lev_wC0_d1d2
  rw [e0_wC0_d1d2, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wC0_d1d2)

theorem SW_wC0_d1d3 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC0_d1d3 (t + 1) 0 0 0 0 = 0 := by
  simp [wC0_d1d3, wZ]

theorem pT_wC0_d1d3 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wC0_d1d3 a d1 d2 d3 d4 = (cs) * wC0_d1d3 a d1 d2 d3 d4 + (cs ^ 2) * wN0_ad2 a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN0_d2 a d1 d2 d3 d4 := by

  have hs := SW_wC0_d1d3 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC0_d1d3 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wC0_d1d3, wC0_d1d3, wN0_ad2, wN0_d2]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC0_d1d3 : (1 : PZ) * G 0 (TW2 0 wC0_d1d3) = (cs) * G 0 wC0_d1d3 + (cs ^ 2) * G 0 wN0_ad2 + ((-1) * cs ^ 2) * G 0 wN0_d2 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (cs) * wC0_d1d3 a d1 d2 d3 d4 + (cs ^ 2) * wN0_ad2 a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN0_d2 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC0_d1d3 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC0_d1d3 : E5 0 wC0_d1d3 0 = 0 := by
  rw [E5_zero]; simp [wC0_d1d3]

theorem eq_wC0_d1d3 : (1 : PZ) * G 0 wC0_d1d3 = (1 : PZ) * 0 + X * ((1 : PZ) * ((cs) * G 0 wC0_d1d3 + (cs ^ 2) * G 0 wN0_ad2 + ((-1) * cs ^ 2) * G 0 wN0_d2)) := by
  have s := G_step 0 (by norm_num) wC0_d1d3 lev_wC0_d1d3
  rw [e0_wC0_d1d3, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wC0_d1d3)

theorem SW_wC0_d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC0_d2 (t + 1) 0 0 0 0 = 0 := by
  simp [wC0_d2, wZ]

theorem pT_wC0_d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wC0_d2 a d1 d2 d3 d4 = (cs) * wC0_d2 a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN0_d1I1 a d1 d2 d3 d4 + (cs ^ 2) * wN0_d1 a d1 d2 d3 d4 + (cs ^ 3) * wN0_a a d1 d2 d3 d4 + (cs ^ 3) * wN0_I1 a d1 d2 d3 d4 + ((-2) * cs ^ 3) * wN0_one a d1 d2 d3 d4 := by

  have hs := SW_wC0_d2 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC0_d2 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wC0_d2, wC0_d2, wN0_I1, wN0_a, wN0_d1, wN0_d1I1, wN0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC0_d2 : (1 : PZ) * G 0 (TW2 0 wC0_d2) = (cs) * G 0 wC0_d2 + ((-1) * cs ^ 2) * G 0 wN0_d1I1 + (cs ^ 2) * G 0 wN0_d1 + (cs ^ 3) * G 0 wN0_a + (cs ^ 3) * G 0 wN0_I1 + ((-2) * cs ^ 3) * G 0 wN0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (cs) * wC0_d2 a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN0_d1I1 a d1 d2 d3 d4 + (cs ^ 2) * wN0_d1 a d1 d2 d3 d4 + (cs ^ 3) * wN0_a a d1 d2 d3 d4 + (cs ^ 3) * wN0_I1 a d1 d2 d3 d4 + ((-2) * cs ^ 3) * wN0_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC0_d2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC0_d2 : E5 0 wC0_d2 0 = 0 := by
  rw [E5_zero]; simp [wC0_d2]

theorem eq_wC0_d2 : (1 : PZ) * G 0 wC0_d2 = (1 : PZ) * 0 + X * ((1 : PZ) * ((cs) * G 0 wC0_d2 + ((-1) * cs ^ 2) * G 0 wN0_d1I1 + (cs ^ 2) * G 0 wN0_d1 + (cs ^ 3) * G 0 wN0_a + (cs ^ 3) * G 0 wN0_I1 + ((-2) * cs ^ 3) * G 0 wN0_one)) := by
  have s := G_step 0 (by norm_num) wC0_d2 lev_wC0_d2
  rw [e0_wC0_d2, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wC0_d2)

theorem SW_wC0_d22 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC0_d22 (t + 1) 0 0 0 0 = 0 := by
  simp [wC0_d22, wZ]

theorem pT_wC0_d22 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wC0_d22 a d1 d2 d3 d4 = (cs) * wC0_d22 a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN0_d12I1 a d1 d2 d3 d4 + (cs ^ 2) * wN0_d12 a d1 d2 d3 d4 + (cs ^ 3) * wN0_a2 a d1 d2 d3 d4 + ((-4) * cs ^ 3) * wN0_a a d1 d2 d3 d4 + ((-1) * cs ^ 3) * wN0_I1 a d1 d2 d3 d4 + (4 * cs ^ 3) * wN0_one a d1 d2 d3 d4 := by

  have hs := SW_wC0_d22 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC0_d22 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wC0_d22, wC0_d22, wN0_I1, wN0_a, wN0_a2, wN0_d12, wN0_d12I1, wN0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC0_d22 : (1 : PZ) * G 0 (TW2 0 wC0_d22) = (cs) * G 0 wC0_d22 + ((-1) * cs ^ 2) * G 0 wN0_d12I1 + (cs ^ 2) * G 0 wN0_d12 + (cs ^ 3) * G 0 wN0_a2 + ((-4) * cs ^ 3) * G 0 wN0_a + ((-1) * cs ^ 3) * G 0 wN0_I1 + (4 * cs ^ 3) * G 0 wN0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (cs) * wC0_d22 a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN0_d12I1 a d1 d2 d3 d4 + (cs ^ 2) * wN0_d12 a d1 d2 d3 d4 + (cs ^ 3) * wN0_a2 a d1 d2 d3 d4 + ((-4) * cs ^ 3) * wN0_a a d1 d2 d3 d4 + ((-1) * cs ^ 3) * wN0_I1 a d1 d2 d3 d4 + (4 * cs ^ 3) * wN0_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC0_d22 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC0_d22 : E5 0 wC0_d22 0 = 0 := by
  rw [E5_zero]; simp [wC0_d22]

theorem eq_wC0_d22 : (1 : PZ) * G 0 wC0_d22 = (1 : PZ) * 0 + X * ((1 : PZ) * ((cs) * G 0 wC0_d22 + ((-1) * cs ^ 2) * G 0 wN0_d12I1 + (cs ^ 2) * G 0 wN0_d12 + (cs ^ 3) * G 0 wN0_a2 + ((-4) * cs ^ 3) * G 0 wN0_a + ((-1) * cs ^ 3) * G 0 wN0_I1 + (4 * cs ^ 3) * G 0 wN0_one)) := by
  have s := G_step 0 (by norm_num) wC0_d22 lev_wC0_d22
  rw [e0_wC0_d22, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wC0_d22)

theorem SW_wC0_d3 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC0_d3 (t + 1) 0 0 0 0 = 0 := by
  simp [wC0_d3, wZ]

theorem pT_wC0_d3 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wC0_d3 a d1 d2 d3 d4 = (cs) * wC0_d3 a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN0_d2I1 a d1 d2 d3 d4 + (cs ^ 2) * wN0_d2 a d1 d2 d3 d4 + ((-1) * cs ^ 3) * wN0_d1I1 a d1 d2 d3 d4 + ((-1) * cs ^ 3) * wN0_d1I2 a d1 d2 d3 d4 + (cs ^ 3) * wN0_d1 a d1 d2 d3 d4 + (cs ^ 4) * wN0_a a d1 d2 d3 d4 + (2 * cs ^ 4) * wN0_I1 a d1 d2 d3 d4 + (cs ^ 4) * wN0_I2 a d1 d2 d3 d4 + ((-3) * cs ^ 4) * wN0_one a d1 d2 d3 d4 := by

  have hs := SW_wC0_d3 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC0_d3 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wC0_d3, wC0_d3, wN0_I1, wN0_I2, wN0_a, wN0_d1, wN0_d1I1, wN0_d1I2, wN0_d2, wN0_d2I1, wN0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC0_d3 : (1 : PZ) * G 0 (TW2 0 wC0_d3) = (cs) * G 0 wC0_d3 + ((-1) * cs ^ 2) * G 0 wN0_d2I1 + (cs ^ 2) * G 0 wN0_d2 + ((-1) * cs ^ 3) * G 0 wN0_d1I1 + ((-1) * cs ^ 3) * G 0 wN0_d1I2 + (cs ^ 3) * G 0 wN0_d1 + (cs ^ 4) * G 0 wN0_a + (2 * cs ^ 4) * G 0 wN0_I1 + (cs ^ 4) * G 0 wN0_I2 + ((-3) * cs ^ 4) * G 0 wN0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (cs) * wC0_d3 a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN0_d2I1 a d1 d2 d3 d4 + (cs ^ 2) * wN0_d2 a d1 d2 d3 d4 + ((-1) * cs ^ 3) * wN0_d1I1 a d1 d2 d3 d4 + ((-1) * cs ^ 3) * wN0_d1I2 a d1 d2 d3 d4 + (cs ^ 3) * wN0_d1 a d1 d2 d3 d4 + (cs ^ 4) * wN0_a a d1 d2 d3 d4 + (2 * cs ^ 4) * wN0_I1 a d1 d2 d3 d4 + (cs ^ 4) * wN0_I2 a d1 d2 d3 d4 + ((-3) * cs ^ 4) * wN0_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC0_d3 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC0_d3 : E5 0 wC0_d3 0 = 0 := by
  rw [E5_zero]; simp [wC0_d3]

theorem eq_wC0_d3 : (1 : PZ) * G 0 wC0_d3 = (1 : PZ) * 0 + X * ((1 : PZ) * ((cs) * G 0 wC0_d3 + ((-1) * cs ^ 2) * G 0 wN0_d2I1 + (cs ^ 2) * G 0 wN0_d2 + ((-1) * cs ^ 3) * G 0 wN0_d1I1 + ((-1) * cs ^ 3) * G 0 wN0_d1I2 + (cs ^ 3) * G 0 wN0_d1 + (cs ^ 4) * G 0 wN0_a + (2 * cs ^ 4) * G 0 wN0_I1 + (cs ^ 4) * G 0 wN0_I2 + ((-3) * cs ^ 4) * G 0 wN0_one)) := by
  have s := G_step 0 (by norm_num) wC0_d3 lev_wC0_d3
  rw [e0_wC0_d3, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wC0_d3)

theorem SW_wC0_d4 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC0_d4 (t + 1) 0 0 0 0 = 0 := by
  simp [wC0_d4, wZ]

theorem pT_wC0_d4 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 0 wC0_d4 a d1 d2 d3 d4 = (cs) * wC0_d4 a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN0_d3I1 a d1 d2 d3 d4 + (cs ^ 2) * wN0_d3 a d1 d2 d3 d4 + ((-1) * cs ^ 3) * wN0_d2I1 a d1 d2 d3 d4 + ((-1) * cs ^ 3) * wN0_d2I2 a d1 d2 d3 d4 + (cs ^ 3) * wN0_d2 a d1 d2 d3 d4 + ((-1) * cs ^ 4) * wN0_d1I1 a d1 d2 d3 d4 + ((-1) * cs ^ 4) * wN0_d1I2 a d1 d2 d3 d4 + ((-1) * cs ^ 4) * wN0_d1I3 a d1 d2 d3 d4 + (cs ^ 4) * wN0_d1 a d1 d2 d3 d4 + (cs ^ 5) * wN0_a a d1 d2 d3 d4 + (3 * cs ^ 5) * wN0_I1 a d1 d2 d3 d4 + (2 * cs ^ 5) * wN0_I2 a d1 d2 d3 d4 + (cs ^ 5) * wN0_I3 a d1 d2 d3 d4 + ((-4) * cs ^ 5) * wN0_one a d1 d2 d3 d4 := by

  have hs := SW_wC0_d4 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC0_d4 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wC0_d4, wC0_d4, wN0_I1, wN0_I2, wN0_I3, wN0_a, wN0_d1, wN0_d1I1, wN0_d1I2, wN0_d1I3, wN0_d2, wN0_d2I1, wN0_d2I2, wN0_d3, wN0_d3I1, wN0_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC0_d4 : (1 : PZ) * G 0 (TW2 0 wC0_d4) = (cs) * G 0 wC0_d4 + ((-1) * cs ^ 2) * G 0 wN0_d3I1 + (cs ^ 2) * G 0 wN0_d3 + ((-1) * cs ^ 3) * G 0 wN0_d2I1 + ((-1) * cs ^ 3) * G 0 wN0_d2I2 + (cs ^ 3) * G 0 wN0_d2 + ((-1) * cs ^ 4) * G 0 wN0_d1I1 + ((-1) * cs ^ 4) * G 0 wN0_d1I2 + ((-1) * cs ^ 4) * G 0 wN0_d1I3 + (cs ^ 4) * G 0 wN0_d1 + (cs ^ 5) * G 0 wN0_a + (3 * cs ^ 5) * G 0 wN0_I1 + (2 * cs ^ 5) * G 0 wN0_I2 + (cs ^ 5) * G 0 wN0_I3 + ((-4) * cs ^ 5) * G 0 wN0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (cs) * wC0_d4 a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN0_d3I1 a d1 d2 d3 d4 + (cs ^ 2) * wN0_d3 a d1 d2 d3 d4 + ((-1) * cs ^ 3) * wN0_d2I1 a d1 d2 d3 d4 + ((-1) * cs ^ 3) * wN0_d2I2 a d1 d2 d3 d4 + (cs ^ 3) * wN0_d2 a d1 d2 d3 d4 + ((-1) * cs ^ 4) * wN0_d1I1 a d1 d2 d3 d4 + ((-1) * cs ^ 4) * wN0_d1I2 a d1 d2 d3 d4 + ((-1) * cs ^ 4) * wN0_d1I3 a d1 d2 d3 d4 + (cs ^ 4) * wN0_d1 a d1 d2 d3 d4 + (cs ^ 5) * wN0_a a d1 d2 d3 d4 + (3 * cs ^ 5) * wN0_I1 a d1 d2 d3 d4 + (2 * cs ^ 5) * wN0_I2 a d1 d2 d3 d4 + (cs ^ 5) * wN0_I3 a d1 d2 d3 d4 + ((-4) * cs ^ 5) * wN0_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC0_d4 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC0_d4 : E5 0 wC0_d4 0 = 0 := by
  rw [E5_zero]; simp [wC0_d4]

theorem eq_wC0_d4 : (1 : PZ) * G 0 wC0_d4 = (1 : PZ) * 0 + X * ((1 : PZ) * ((cs) * G 0 wC0_d4 + ((-1) * cs ^ 2) * G 0 wN0_d3I1 + (cs ^ 2) * G 0 wN0_d3 + ((-1) * cs ^ 3) * G 0 wN0_d2I1 + ((-1) * cs ^ 3) * G 0 wN0_d2I2 + (cs ^ 3) * G 0 wN0_d2 + ((-1) * cs ^ 4) * G 0 wN0_d1I1 + ((-1) * cs ^ 4) * G 0 wN0_d1I2 + ((-1) * cs ^ 4) * G 0 wN0_d1I3 + (cs ^ 4) * G 0 wN0_d1 + (cs ^ 5) * G 0 wN0_a + (3 * cs ^ 5) * G 0 wN0_I1 + (2 * cs ^ 5) * G 0 wN0_I2 + (cs ^ 5) * G 0 wN0_I3 + ((-4) * cs ^ 5) * G 0 wN0_one)) := by
  have s := G_step 0 (by norm_num) wC0_d4 lev_wC0_d4
  rw [e0_wC0_d4, if_neg (show ¬ (1 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (2 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (0 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((0 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wC0_d4)



open Finset PowerSeries


theorem SW_wN1_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN1_one (t + 1) 0 0 0 0 = (1 : PZ) * (a : PZ) + (-1 : PZ) * (1 : PZ) := by

  rcases (show a ≤ 4 ∨ 5 ≤ a by omega) with h | h
  · interval_cases a <;> simp [wN1_one, Finset.sum_Ico_succ_top] <;> try ring
  · induction a, h using Nat.le_induction with
    | base => simp [wN1_one, Finset.sum_Ico_succ_top] <;> try ring
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih (by omega)]
      simp only [wN1_one, show n ≠ 0 by omega, show n + 1 ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
        show n + 1 ≠ 1 by omega, show n + 1 ≠ 2 by omega, show n + 1 ≠ 3 by omega, show n + 1 ≠ 4 by omega,
        show n + 1 + 1 ≠ 1 by omega, show n + 1 + 1 ≠ 2 by omega, show n + 1 + 1 ≠ 3 by omega, show n + 1 + 1 ≠ 4 by omega, if_false]
      push_cast; ring

theorem pT_wN1_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 1 wN1_one a d1 d2 d3 d4 = (1 : PZ) * wN1_a a d1 d2 d3 d4 := by

  have hs := SW_wN1_one a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN1_one (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN1_one, wN1_a]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN1_one : (1 : PZ) * G 1 (TW2 1 wN1_one) = (1 : PZ) * G 1 wN1_a := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN1_a a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN1_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wN1_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q1 wN1_one a d1 d2 d3 d4 = (1 : PZ) * wN0_d1 a d1 d2 d3 d4 := by

  simp only [Q1, wN1_one, wN0_d1]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wN1_one : (1 : PZ) * G 0 (Q1 wN1_one) = (1 : PZ) * G 0 wN0_d1 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_d1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wN1_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pB_wN1_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * BW wN1_one a d1 d2 d3 d4 = 0 := by

  simp only [BW, wN1_one]
  by_cases h2 : a = 2
  · subst h2; norm_num; try ring
  · simp [h2]

theorem gB_wN1_one : (1 : PZ) * G 0 (BW wN1_one) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pB_wN1_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN1_one : E5 1 wN1_one 0 = 0 := by
  rw [E5_zero]; simp [wN1_one]

theorem eq_wN1_one : (1 : PZ) * G 1 wN1_one = (1 : PZ) * 0 + X * ((1 : PZ) * ((1 : PZ) * G 1 wN1_a) + (1 : PZ) * ((1 : PZ) * G 0 wN0_d1) + (1 : PZ) * (0)) := by
  have s := G_step 1 (by norm_num) wN1_one lev_wN1_one
  rw [e0_wN1_one, if_pos (show ((1 : ℕ) ≤ 1 : Prop) by norm_num), if_neg (show ¬ (2 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (1 : ℕ) : Prop) by norm_num), if_pos (show ((1 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN1_one + (1 : PZ) * gQ1_wN1_one + (1 : PZ) * gB_wN1_one)

theorem SW_wN1_I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN1_I1 (t + 1) 0 0 0 0 = 0 := by

  simp [wN1_I1]

theorem pT_wN1_I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 1 wN1_I1 a d1 d2 d3 d4 = 0 := by

  have hs := SW_wN1_I1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN1_I1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN1_I1]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN1_I1 : (1 : PZ) * G 1 (TW2 1 wN1_I1) = 0 := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pT_wN1_I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wN1_I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q1 wN1_I1 a d1 d2 d3 d4 = (1 : PZ) * wN0_d1I1 a d1 d2 d3 d4 := by

  simp only [Q1, wN1_I1, wN0_d1I1]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wN1_I1 : (1 : PZ) * G 0 (Q1 wN1_I1) = (1 : PZ) * G 0 wN0_d1I1 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_d1I1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wN1_I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pB_wN1_I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * BW wN1_I1 a d1 d2 d3 d4 = 0 := by

  simp only [BW, wN1_I1]
  by_cases h2 : a = 2
  · subst h2; norm_num; try ring
  · simp [h2]

theorem gB_wN1_I1 : (1 : PZ) * G 0 (BW wN1_I1) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pB_wN1_I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN1_I1 : E5 1 wN1_I1 0 = 0 := by
  rw [E5_zero]; simp [wN1_I1]

theorem eq_wN1_I1 : (1 : PZ) * G 1 wN1_I1 = (1 : PZ) * 0 + X * ((1 : PZ) * (0) + (1 : PZ) * ((1 : PZ) * G 0 wN0_d1I1) + (1 : PZ) * (0)) := by
  have s := G_step 1 (by norm_num) wN1_I1 lev_wN1_I1
  rw [e0_wN1_I1, if_pos (show ((1 : ℕ) ≤ 1 : Prop) by norm_num), if_neg (show ¬ (2 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (1 : ℕ) : Prop) by norm_num), if_pos (show ((1 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN1_I1 + (1 : PZ) * gQ1_wN1_I1 + (1 : PZ) * gB_wN1_I1)

theorem SW_wN1_d1I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN1_d1I1 (t + 1) 0 0 0 0 = 0 := by

  simp [wN1_d1I1]

theorem pT_wN1_d1I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 1 wN1_d1I1 a d1 d2 d3 d4 = 0 := by

  have hs := SW_wN1_d1I1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN1_d1I1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN1_d1I1]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN1_d1I1 : (1 : PZ) * G 1 (TW2 1 wN1_d1I1) = 0 := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pT_wN1_d1I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wN1_d1I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (2 : PZ) * Q1 wN1_d1I1 a d1 d2 d3 d4 = (1 : PZ) * wN0_d12I1 a d1 d2 d3 d4 + (1 : PZ) * wN0_d1I1 a d1 d2 d3 d4 := by

  simp only [Q1, wN1_d1I1, wN0_d12I1, wN0_d1I1]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wN1_d1I1 : (2 : PZ) * G 0 (Q1 wN1_d1I1) = (1 : PZ) * G 0 wN0_d12I1 + (1 : PZ) * G 0 wN0_d1I1 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_d12I1 a d1 d2 d3 d4 + (1 : PZ) * wN0_d1I1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wN1_d1I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pB_wN1_d1I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * BW wN1_d1I1 a d1 d2 d3 d4 = 0 := by

  simp only [BW, wN1_d1I1]
  by_cases h2 : a = 2
  · subst h2; norm_num; try ring
  · simp [h2]

theorem gB_wN1_d1I1 : (1 : PZ) * G 0 (BW wN1_d1I1) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pB_wN1_d1I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN1_d1I1 : E5 1 wN1_d1I1 0 = 0 := by
  rw [E5_zero]; simp [wN1_d1I1]

theorem eq_wN1_d1I1 : (2 : PZ) * G 1 wN1_d1I1 = (2 : PZ) * 0 + X * ((2 : PZ) * (0) + (1 : PZ) * ((1 : PZ) * G 0 wN0_d12I1 + (1 : PZ) * G 0 wN0_d1I1) + (2 : PZ) * (0)) := by
  have s := G_step 1 (by norm_num) wN1_d1I1 lev_wN1_d1I1
  rw [e0_wN1_d1I1, if_pos (show ((1 : ℕ) ≤ 1 : Prop) by norm_num), if_neg (show ¬ (2 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (1 : ℕ) : Prop) by norm_num), if_pos (show ((1 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (2 : PZ) * s + X * ((2 : PZ) * gT_wN1_d1I1 + (1 : PZ) * gQ1_wN1_d1I1 + (2 : PZ) * gB_wN1_d1I1)

theorem SW_wN1_d12I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN1_d12I1 (t + 1) 0 0 0 0 = 0 := by

  simp [wN1_d12I1]

theorem pT_wN1_d12I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 1 wN1_d12I1 a d1 d2 d3 d4 = 0 := by

  have hs := SW_wN1_d12I1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN1_d12I1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN1_d12I1]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN1_d12I1 : (1 : PZ) * G 1 (TW2 1 wN1_d12I1) = 0 := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pT_wN1_d12I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wN1_d12I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (6 : PZ) * Q1 wN1_d12I1 a d1 d2 d3 d4 = (2 : PZ) * wN0_d13I1 a d1 d2 d3 d4 + (3 : PZ) * wN0_d12I1 a d1 d2 d3 d4 + (1 : PZ) * wN0_d1I1 a d1 d2 d3 d4 := by

  simp only [Q1, wN1_d12I1, wN0_d12I1, wN0_d13I1, wN0_d1I1]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wN1_d12I1 : (6 : PZ) * G 0 (Q1 wN1_d12I1) = (2 : PZ) * G 0 wN0_d13I1 + (3 : PZ) * G 0 wN0_d12I1 + (1 : PZ) * G 0 wN0_d1I1 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (2 : PZ) * wN0_d13I1 a d1 d2 d3 d4 + (3 : PZ) * wN0_d12I1 a d1 d2 d3 d4 + (1 : PZ) * wN0_d1I1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wN1_d12I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pB_wN1_d12I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * BW wN1_d12I1 a d1 d2 d3 d4 = 0 := by

  simp only [BW, wN1_d12I1]
  by_cases h2 : a = 2
  · subst h2; norm_num; try ring
  · simp [h2]

theorem gB_wN1_d12I1 : (1 : PZ) * G 0 (BW wN1_d12I1) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pB_wN1_d12I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN1_d12I1 : E5 1 wN1_d12I1 0 = 0 := by
  rw [E5_zero]; simp [wN1_d12I1]

theorem eq_wN1_d12I1 : (6 : PZ) * G 1 wN1_d12I1 = (6 : PZ) * 0 + X * ((6 : PZ) * (0) + (1 : PZ) * ((2 : PZ) * G 0 wN0_d13I1 + (3 : PZ) * G 0 wN0_d12I1 + (1 : PZ) * G 0 wN0_d1I1) + (6 : PZ) * (0)) := by
  have s := G_step 1 (by norm_num) wN1_d12I1 lev_wN1_d12I1
  rw [e0_wN1_d12I1, if_pos (show ((1 : ℕ) ≤ 1 : Prop) by norm_num), if_neg (show ¬ (2 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (1 : ℕ) : Prop) by norm_num), if_pos (show ((1 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (6 : PZ) * s + X * ((6 : PZ) * gT_wN1_d12I1 + (1 : PZ) * gQ1_wN1_d12I1 + (6 : PZ) * gB_wN1_d12I1)

theorem SW_wN1_d2I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN1_d2I1 (t + 1) 0 0 0 0 = 0 := by

  simp [wN1_d2I1]

theorem pT_wN1_d2I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 1 wN1_d2I1 a d1 d2 d3 d4 = 0 := by

  have hs := SW_wN1_d2I1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN1_d2I1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN1_d2I1]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN1_d2I1 : (1 : PZ) * G 1 (TW2 1 wN1_d2I1) = 0 := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pT_wN1_d2I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wN1_d2I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q1 wN1_d2I1 a d1 d2 d3 d4 = 0 := by

  simp only [Q1, wN1_d2I1]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wN1_d2I1 : (1 : PZ) * G 0 (Q1 wN1_d2I1) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pQ1_wN1_d2I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pB_wN1_d2I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * BW wN1_d2I1 a d1 d2 d3 d4 = 0 := by

  simp only [BW, wN1_d2I1]
  by_cases h2 : a = 2
  · subst h2; norm_num; try ring
  · simp [h2]

theorem gB_wN1_d2I1 : (1 : PZ) * G 0 (BW wN1_d2I1) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pB_wN1_d2I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN1_d2I1 : E5 1 wN1_d2I1 0 = 0 := by
  rw [E5_zero]; simp [wN1_d2I1]

theorem eq_wN1_d2I1 : (1 : PZ) * G 1 wN1_d2I1 = (1 : PZ) * 0 + X * ((1 : PZ) * (0) + (1 : PZ) * (0) + (1 : PZ) * (0)) := by
  have s := G_step 1 (by norm_num) wN1_d2I1 lev_wN1_d2I1
  rw [e0_wN1_d2I1, if_pos (show ((1 : ℕ) ≤ 1 : Prop) by norm_num), if_neg (show ¬ (2 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (1 : ℕ) : Prop) by norm_num), if_pos (show ((1 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN1_d2I1 + (1 : PZ) * gQ1_wN1_d2I1 + (1 : PZ) * gB_wN1_d2I1)

theorem SW_wN1_I2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN1_I2 (t + 1) 0 0 0 0 = (-1 : PZ) * (if a = 1 then (1 : PZ) else 0) + (1 : PZ) * (1 : PZ) := by

  rcases (show a ≤ 4 ∨ 5 ≤ a by omega) with h | h
  · interval_cases a <;> simp [wN1_I2, Finset.sum_Ico_succ_top] <;> try ring
  · induction a, h using Nat.le_induction with
    | base => simp [wN1_I2, Finset.sum_Ico_succ_top] <;> try ring
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih (by omega)]
      simp only [wN1_I2, show n ≠ 0 by omega, show n + 1 ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
        show n + 1 ≠ 1 by omega, show n + 1 ≠ 2 by omega, show n + 1 ≠ 3 by omega, show n + 1 ≠ 4 by omega,
        show n + 1 + 1 ≠ 1 by omega, show n + 1 + 1 ≠ 2 by omega, show n + 1 + 1 ≠ 3 by omega, show n + 1 + 1 ≠ 4 by omega, if_false]
      push_cast; ring

theorem pT_wN1_I2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 1 wN1_I2 a d1 d2 d3 d4 = (1 : PZ) * wN1_one a d1 d2 d3 d4 := by

  have hs := SW_wN1_I2 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN1_I2 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN1_I2, wN1_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN1_I2 : (1 : PZ) * G 1 (TW2 1 wN1_I2) = (1 : PZ) * G 1 wN1_one := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN1_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN1_I2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wN1_I2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q1 wN1_I2 a d1 d2 d3 d4 = (1 : PZ) * wN0_d1I2 a d1 d2 d3 d4 := by

  simp only [Q1, wN1_I2, wN0_d1I2]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wN1_I2 : (1 : PZ) * G 0 (Q1 wN1_I2) = (1 : PZ) * G 0 wN0_d1I2 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_d1I2 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wN1_I2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pB_wN1_I2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * BW wN1_I2 a d1 d2 d3 d4 = 0 := by

  simp only [BW, wN1_I2]
  by_cases h2 : a = 2
  · subst h2; norm_num; try ring
  · simp [h2]

theorem gB_wN1_I2 : (1 : PZ) * G 0 (BW wN1_I2) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pB_wN1_I2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN1_I2 : E5 1 wN1_I2 0 = 0 := by
  rw [E5_zero]; simp [wN1_I2]

theorem eq_wN1_I2 : (1 : PZ) * G 1 wN1_I2 = (1 : PZ) * 0 + X * ((1 : PZ) * ((1 : PZ) * G 1 wN1_one) + (1 : PZ) * ((1 : PZ) * G 0 wN0_d1I2) + (1 : PZ) * (0)) := by
  have s := G_step 1 (by norm_num) wN1_I2 lev_wN1_I2
  rw [e0_wN1_I2, if_pos (show ((1 : ℕ) ≤ 1 : Prop) by norm_num), if_neg (show ¬ (2 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (1 : ℕ) : Prop) by norm_num), if_pos (show ((1 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN1_I2 + (1 : PZ) * gQ1_wN1_I2 + (1 : PZ) * gB_wN1_I2)

theorem SW_wN1_d1I2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN1_d1I2 (t + 1) 0 0 0 0 = 0 := by

  simp [wN1_d1I2]

theorem pT_wN1_d1I2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 1 wN1_d1I2 a d1 d2 d3 d4 = (1 : PZ) * wN1_d1I1 a d1 d2 d3 d4 + (1 : PZ) * wN1_a a d1 d2 d3 d4 + (-1 : PZ) * wN1_one a d1 d2 d3 d4 := by

  have hs := SW_wN1_d1I2 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN1_d1I2 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN1_d1I2, wN1_a, wN1_d1I1, wN1_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN1_d1I2 : (1 : PZ) * G 1 (TW2 1 wN1_d1I2) = (1 : PZ) * G 1 wN1_d1I1 + (1 : PZ) * G 1 wN1_a + (-1 : PZ) * G 1 wN1_one := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN1_d1I1 a d1 d2 d3 d4 + (1 : PZ) * wN1_a a d1 d2 d3 d4 + (-1 : PZ) * wN1_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN1_d1I2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wN1_d1I2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (2 : PZ) * Q1 wN1_d1I2 a d1 d2 d3 d4 = (1 : PZ) * wN0_d12I2 a d1 d2 d3 d4 + (1 : PZ) * wN0_d1I2 a d1 d2 d3 d4 := by

  simp only [Q1, wN1_d1I2, wN0_d12I2, wN0_d1I2]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wN1_d1I2 : (2 : PZ) * G 0 (Q1 wN1_d1I2) = (1 : PZ) * G 0 wN0_d12I2 + (1 : PZ) * G 0 wN0_d1I2 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_d12I2 a d1 d2 d3 d4 + (1 : PZ) * wN0_d1I2 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wN1_d1I2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pB_wN1_d1I2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * BW wN1_d1I2 a d1 d2 d3 d4 = 0 := by

  simp only [BW, wN1_d1I2]
  by_cases h2 : a = 2
  · subst h2; norm_num; try ring
  · simp [h2]

theorem gB_wN1_d1I2 : (1 : PZ) * G 0 (BW wN1_d1I2) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pB_wN1_d1I2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN1_d1I2 : E5 1 wN1_d1I2 0 = 0 := by
  rw [E5_zero]; simp [wN1_d1I2]

theorem eq_wN1_d1I2 : (2 : PZ) * G 1 wN1_d1I2 = (2 : PZ) * 0 + X * ((2 : PZ) * ((1 : PZ) * G 1 wN1_d1I1 + (1 : PZ) * G 1 wN1_a + (-1 : PZ) * G 1 wN1_one) + (1 : PZ) * ((1 : PZ) * G 0 wN0_d12I2 + (1 : PZ) * G 0 wN0_d1I2) + (2 : PZ) * (0)) := by
  have s := G_step 1 (by norm_num) wN1_d1I2 lev_wN1_d1I2
  rw [e0_wN1_d1I2, if_pos (show ((1 : ℕ) ≤ 1 : Prop) by norm_num), if_neg (show ¬ (2 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (1 : ℕ) : Prop) by norm_num), if_pos (show ((1 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (2 : PZ) * s + X * ((2 : PZ) * gT_wN1_d1I2 + (1 : PZ) * gQ1_wN1_d1I2 + (2 : PZ) * gB_wN1_d1I2)

theorem SW_wN1_a (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (2 : PZ) * ∑ t ∈ Ico 1 a, wN1_a (t + 1) 0 0 0 0 = (1 : PZ) * (a : PZ) ^ 2 + (1 : PZ) * (a : PZ) + (-2 : PZ) * (1 : PZ) := by

  rcases (show a ≤ 4 ∨ 5 ≤ a by omega) with h | h
  · interval_cases a <;> simp [wN1_a, Finset.sum_Ico_succ_top] <;> try ring
  · induction a, h using Nat.le_induction with
    | base => simp [wN1_a, Finset.sum_Ico_succ_top] <;> try ring
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih (by omega)]
      simp only [wN1_a, show n ≠ 0 by omega, show n + 1 ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
        show n + 1 ≠ 1 by omega, show n + 1 ≠ 2 by omega, show n + 1 ≠ 3 by omega, show n + 1 ≠ 4 by omega,
        show n + 1 + 1 ≠ 1 by omega, show n + 1 + 1 ≠ 2 by omega, show n + 1 + 1 ≠ 3 by omega, show n + 1 + 1 ≠ 4 by omega, if_false]
      push_cast; ring

theorem pT_wN1_a (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (2 : PZ) * TW2 1 wN1_a a d1 d2 d3 d4 = (3 : PZ) * wN1_a a d1 d2 d3 d4 + (1 : PZ) * wN1_a2 a d1 d2 d3 d4 := by

  have hs := SW_wN1_a a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN1_a (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN1_a, wN1_a, wN1_a2]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN1_a : (2 : PZ) * G 1 (TW2 1 wN1_a) = (3 : PZ) * G 1 wN1_a + (1 : PZ) * G 1 wN1_a2 := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (3 : PZ) * wN1_a a d1 d2 d3 d4 + (1 : PZ) * wN1_a2 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN1_a a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wN1_a (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q1 wN1_a a d1 d2 d3 d4 = (1 : PZ) * wN0_ad1 a d1 d2 d3 d4 := by

  simp only [Q1, wN1_a, wN0_ad1]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wN1_a : (1 : PZ) * G 0 (Q1 wN1_a) = (1 : PZ) * G 0 wN0_ad1 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_ad1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wN1_a a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pB_wN1_a (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * BW wN1_a a d1 d2 d3 d4 = 0 := by

  simp only [BW, wN1_a]
  by_cases h2 : a = 2
  · subst h2; norm_num; try ring
  · simp [h2]

theorem gB_wN1_a : (1 : PZ) * G 0 (BW wN1_a) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pB_wN1_a a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN1_a : E5 1 wN1_a 0 = 0 := by
  rw [E5_zero]; simp [wN1_a]

theorem eq_wN1_a : (2 : PZ) * G 1 wN1_a = (2 : PZ) * 0 + X * ((1 : PZ) * ((3 : PZ) * G 1 wN1_a + (1 : PZ) * G 1 wN1_a2) + (2 : PZ) * ((1 : PZ) * G 0 wN0_ad1) + (2 : PZ) * (0)) := by
  have s := G_step 1 (by norm_num) wN1_a lev_wN1_a
  rw [e0_wN1_a, if_pos (show ((1 : ℕ) ≤ 1 : Prop) by norm_num), if_neg (show ¬ (2 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (1 : ℕ) : Prop) by norm_num), if_pos (show ((1 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (2 : PZ) * s + X * ((1 : PZ) * gT_wN1_a + (2 : PZ) * gQ1_wN1_a + (2 : PZ) * gB_wN1_a)

theorem SW_wN1_a2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (6 : PZ) * ∑ t ∈ Ico 1 a, wN1_a2 (t + 1) 0 0 0 0 = (2 : PZ) * (a : PZ) ^ 3 + (3 : PZ) * (a : PZ) ^ 2 + (1 : PZ) * (a : PZ) + (-6 : PZ) * (1 : PZ) := by

  rcases (show a ≤ 4 ∨ 5 ≤ a by omega) with h | h
  · interval_cases a <;> simp [wN1_a2, Finset.sum_Ico_succ_top] <;> try ring
  · induction a, h using Nat.le_induction with
    | base => simp [wN1_a2, Finset.sum_Ico_succ_top] <;> try ring
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih (by omega)]
      simp only [wN1_a2, show n ≠ 0 by omega, show n + 1 ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
        show n + 1 ≠ 1 by omega, show n + 1 ≠ 2 by omega, show n + 1 ≠ 3 by omega, show n + 1 ≠ 4 by omega,
        show n + 1 + 1 ≠ 1 by omega, show n + 1 + 1 ≠ 2 by omega, show n + 1 + 1 ≠ 3 by omega, show n + 1 + 1 ≠ 4 by omega, if_false]
      push_cast; ring

theorem pT_wN1_a2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (6 : PZ) * TW2 1 wN1_a2 a d1 d2 d3 d4 = (9 : PZ) * wN1_a2 a d1 d2 d3 d4 + (13 : PZ) * wN1_a a d1 d2 d3 d4 + (2 : PZ) * wN1_a3 a d1 d2 d3 d4 := by

  have hs := SW_wN1_a2 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN1_a2 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN1_a2, wN1_a, wN1_a2, wN1_a3]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN1_a2 : (6 : PZ) * G 1 (TW2 1 wN1_a2) = (9 : PZ) * G 1 wN1_a2 + (13 : PZ) * G 1 wN1_a + (2 : PZ) * G 1 wN1_a3 := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (9 : PZ) * wN1_a2 a d1 d2 d3 d4 + (13 : PZ) * wN1_a a d1 d2 d3 d4 + (2 : PZ) * wN1_a3 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN1_a2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wN1_a2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q1 wN1_a2 a d1 d2 d3 d4 = (1 : PZ) * wN0_a2d1 a d1 d2 d3 d4 := by

  simp only [Q1, wN1_a2, wN0_a2d1]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wN1_a2 : (1 : PZ) * G 0 (Q1 wN1_a2) = (1 : PZ) * G 0 wN0_a2d1 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_a2d1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wN1_a2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pB_wN1_a2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * BW wN1_a2 a d1 d2 d3 d4 = 0 := by

  simp only [BW, wN1_a2]
  by_cases h2 : a = 2
  · subst h2; norm_num; try ring
  · simp [h2]

theorem gB_wN1_a2 : (1 : PZ) * G 0 (BW wN1_a2) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pB_wN1_a2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN1_a2 : E5 1 wN1_a2 0 = 0 := by
  rw [E5_zero]; simp [wN1_a2]

theorem eq_wN1_a2 : (6 : PZ) * G 1 wN1_a2 = (6 : PZ) * 0 + X * ((1 : PZ) * ((9 : PZ) * G 1 wN1_a2 + (13 : PZ) * G 1 wN1_a + (2 : PZ) * G 1 wN1_a3) + (6 : PZ) * ((1 : PZ) * G 0 wN0_a2d1) + (6 : PZ) * (0)) := by
  have s := G_step 1 (by norm_num) wN1_a2 lev_wN1_a2
  rw [e0_wN1_a2, if_pos (show ((1 : ℕ) ≤ 1 : Prop) by norm_num), if_neg (show ¬ (2 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (1 : ℕ) : Prop) by norm_num), if_pos (show ((1 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (6 : PZ) * s + X * ((1 : PZ) * gT_wN1_a2 + (6 : PZ) * gQ1_wN1_a2 + (6 : PZ) * gB_wN1_a2)

theorem SW_wN1_ad1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN1_ad1 (t + 1) 0 0 0 0 = 0 := by

  simp [wN1_ad1]

theorem pT_wN1_ad1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 1 wN1_ad1 a d1 d2 d3 d4 = (1 : PZ) * wN1_ad1 a d1 d2 d3 d4 + (1 : PZ) * wN1_d1 a d1 d2 d3 d4 + (2 : PZ) * wN1_a a d1 d2 d3 d4 + (-2 : PZ) * wN1_one a d1 d2 d3 d4 := by

  have hs := SW_wN1_ad1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN1_ad1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN1_ad1, wN1_a, wN1_ad1, wN1_d1, wN1_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN1_ad1 : (1 : PZ) * G 1 (TW2 1 wN1_ad1) = (1 : PZ) * G 1 wN1_ad1 + (1 : PZ) * G 1 wN1_d1 + (2 : PZ) * G 1 wN1_a + (-2 : PZ) * G 1 wN1_one := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN1_ad1 a d1 d2 d3 d4 + (1 : PZ) * wN1_d1 a d1 d2 d3 d4 + (2 : PZ) * wN1_a a d1 d2 d3 d4 + (-2 : PZ) * wN1_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN1_ad1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wN1_ad1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (2 : PZ) * Q1 wN1_ad1 a d1 d2 d3 d4 = (1 : PZ) * wN0_ad12 a d1 d2 d3 d4 + (1 : PZ) * wN0_ad1 a d1 d2 d3 d4 := by

  simp only [Q1, wN1_ad1, wN0_ad1, wN0_ad12]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wN1_ad1 : (2 : PZ) * G 0 (Q1 wN1_ad1) = (1 : PZ) * G 0 wN0_ad12 + (1 : PZ) * G 0 wN0_ad1 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_ad12 a d1 d2 d3 d4 + (1 : PZ) * wN0_ad1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wN1_ad1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pB_wN1_ad1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * BW wN1_ad1 a d1 d2 d3 d4 = 0 := by

  simp only [BW, wN1_ad1]
  by_cases h2 : a = 2
  · subst h2; norm_num; try ring
  · simp [h2]

theorem gB_wN1_ad1 : (1 : PZ) * G 0 (BW wN1_ad1) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pB_wN1_ad1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN1_ad1 : E5 1 wN1_ad1 0 = 0 := by
  rw [E5_zero]; simp [wN1_ad1]

theorem eq_wN1_ad1 : (2 : PZ) * G 1 wN1_ad1 = (2 : PZ) * 0 + X * ((2 : PZ) * ((1 : PZ) * G 1 wN1_ad1 + (1 : PZ) * G 1 wN1_d1 + (2 : PZ) * G 1 wN1_a + (-2 : PZ) * G 1 wN1_one) + (1 : PZ) * ((1 : PZ) * G 0 wN0_ad12 + (1 : PZ) * G 0 wN0_ad1) + (2 : PZ) * (0)) := by
  have s := G_step 1 (by norm_num) wN1_ad1 lev_wN1_ad1
  rw [e0_wN1_ad1, if_pos (show ((1 : ℕ) ≤ 1 : Prop) by norm_num), if_neg (show ¬ (2 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (1 : ℕ) : Prop) by norm_num), if_pos (show ((1 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (2 : PZ) * s + X * ((2 : PZ) * gT_wN1_ad1 + (1 : PZ) * gQ1_wN1_ad1 + (2 : PZ) * gB_wN1_ad1)

theorem SW_wN1_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN1_d1 (t + 1) 0 0 0 0 = 0 := by

  simp [wN1_d1]

theorem pT_wN1_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 1 wN1_d1 a d1 d2 d3 d4 = (1 : PZ) * wN1_d1 a d1 d2 d3 d4 + (1 : PZ) * wN1_a a d1 d2 d3 d4 + (-1 : PZ) * wN1_one a d1 d2 d3 d4 := by

  have hs := SW_wN1_d1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN1_d1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN1_d1, wN1_a, wN1_d1, wN1_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN1_d1 : (1 : PZ) * G 1 (TW2 1 wN1_d1) = (1 : PZ) * G 1 wN1_d1 + (1 : PZ) * G 1 wN1_a + (-1 : PZ) * G 1 wN1_one := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN1_d1 a d1 d2 d3 d4 + (1 : PZ) * wN1_a a d1 d2 d3 d4 + (-1 : PZ) * wN1_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN1_d1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wN1_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (2 : PZ) * Q1 wN1_d1 a d1 d2 d3 d4 = (1 : PZ) * wN0_d12 a d1 d2 d3 d4 + (1 : PZ) * wN0_d1 a d1 d2 d3 d4 := by

  simp only [Q1, wN1_d1, wN0_d1, wN0_d12]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wN1_d1 : (2 : PZ) * G 0 (Q1 wN1_d1) = (1 : PZ) * G 0 wN0_d12 + (1 : PZ) * G 0 wN0_d1 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_d12 a d1 d2 d3 d4 + (1 : PZ) * wN0_d1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wN1_d1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pB_wN1_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * BW wN1_d1 a d1 d2 d3 d4 = 0 := by

  simp only [BW, wN1_d1]
  by_cases h2 : a = 2
  · subst h2; norm_num; try ring
  · simp [h2]

theorem gB_wN1_d1 : (1 : PZ) * G 0 (BW wN1_d1) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pB_wN1_d1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN1_d1 : E5 1 wN1_d1 0 = 0 := by
  rw [E5_zero]; simp [wN1_d1]

theorem eq_wN1_d1 : (2 : PZ) * G 1 wN1_d1 = (2 : PZ) * 0 + X * ((2 : PZ) * ((1 : PZ) * G 1 wN1_d1 + (1 : PZ) * G 1 wN1_a + (-1 : PZ) * G 1 wN1_one) + (1 : PZ) * ((1 : PZ) * G 0 wN0_d12 + (1 : PZ) * G 0 wN0_d1) + (2 : PZ) * (0)) := by
  have s := G_step 1 (by norm_num) wN1_d1 lev_wN1_d1
  rw [e0_wN1_d1, if_pos (show ((1 : ℕ) ≤ 1 : Prop) by norm_num), if_neg (show ¬ (2 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (1 : ℕ) : Prop) by norm_num), if_pos (show ((1 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (2 : PZ) * s + X * ((2 : PZ) * gT_wN1_d1 + (1 : PZ) * gQ1_wN1_d1 + (2 : PZ) * gB_wN1_d1)

theorem SW_wN1_d12 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN1_d12 (t + 1) 0 0 0 0 = 0 := by

  simp [wN1_d12]

theorem pT_wN1_d12 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 1 wN1_d12 a d1 d2 d3 d4 = (1 : PZ) * wN1_d12 a d1 d2 d3 d4 + (1 : PZ) * wN1_a2 a d1 d2 d3 d4 + (-2 : PZ) * wN1_a a d1 d2 d3 d4 + (1 : PZ) * wN1_one a d1 d2 d3 d4 := by

  have hs := SW_wN1_d12 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN1_d12 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN1_d12, wN1_a, wN1_a2, wN1_d12, wN1_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN1_d12 : (1 : PZ) * G 1 (TW2 1 wN1_d12) = (1 : PZ) * G 1 wN1_d12 + (1 : PZ) * G 1 wN1_a2 + (-2 : PZ) * G 1 wN1_a + (1 : PZ) * G 1 wN1_one := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN1_d12 a d1 d2 d3 d4 + (1 : PZ) * wN1_a2 a d1 d2 d3 d4 + (-2 : PZ) * wN1_a a d1 d2 d3 d4 + (1 : PZ) * wN1_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN1_d12 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wN1_d12 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (6 : PZ) * Q1 wN1_d12 a d1 d2 d3 d4 = (2 : PZ) * wN0_d13 a d1 d2 d3 d4 + (3 : PZ) * wN0_d12 a d1 d2 d3 d4 + (1 : PZ) * wN0_d1 a d1 d2 d3 d4 := by

  simp only [Q1, wN1_d12, wN0_d1, wN0_d12, wN0_d13]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wN1_d12 : (6 : PZ) * G 0 (Q1 wN1_d12) = (2 : PZ) * G 0 wN0_d13 + (3 : PZ) * G 0 wN0_d12 + (1 : PZ) * G 0 wN0_d1 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (2 : PZ) * wN0_d13 a d1 d2 d3 d4 + (3 : PZ) * wN0_d12 a d1 d2 d3 d4 + (1 : PZ) * wN0_d1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wN1_d12 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pB_wN1_d12 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * BW wN1_d12 a d1 d2 d3 d4 = 0 := by

  simp only [BW, wN1_d12]
  by_cases h2 : a = 2
  · subst h2; norm_num; try ring
  · simp [h2]

theorem gB_wN1_d12 : (1 : PZ) * G 0 (BW wN1_d12) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pB_wN1_d12 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN1_d12 : E5 1 wN1_d12 0 = 0 := by
  rw [E5_zero]; simp [wN1_d12]

theorem eq_wN1_d12 : (6 : PZ) * G 1 wN1_d12 = (6 : PZ) * 0 + X * ((6 : PZ) * ((1 : PZ) * G 1 wN1_d12 + (1 : PZ) * G 1 wN1_a2 + (-2 : PZ) * G 1 wN1_a + (1 : PZ) * G 1 wN1_one) + (1 : PZ) * ((2 : PZ) * G 0 wN0_d13 + (3 : PZ) * G 0 wN0_d12 + (1 : PZ) * G 0 wN0_d1) + (6 : PZ) * (0)) := by
  have s := G_step 1 (by norm_num) wN1_d12 lev_wN1_d12
  rw [e0_wN1_d12, if_pos (show ((1 : ℕ) ≤ 1 : Prop) by norm_num), if_neg (show ¬ (2 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (1 : ℕ) : Prop) by norm_num), if_pos (show ((1 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (6 : PZ) * s + X * ((6 : PZ) * gT_wN1_d12 + (1 : PZ) * gQ1_wN1_d12 + (6 : PZ) * gB_wN1_d12)

theorem SW_wN1_d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN1_d2 (t + 1) 0 0 0 0 = 0 := by

  simp [wN1_d2]

theorem pT_wN1_d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 1 wN1_d2 a d1 d2 d3 d4 = (1 : PZ) * wN1_d2 a d1 d2 d3 d4 + (-1 : PZ) * wN1_d1I1 a d1 d2 d3 d4 + (1 : PZ) * wN1_d1 a d1 d2 d3 d4 + (1 : PZ) * wN1_a a d1 d2 d3 d4 + (1 : PZ) * wN1_I1 a d1 d2 d3 d4 + (-2 : PZ) * wN1_one a d1 d2 d3 d4 := by

  have hs := SW_wN1_d2 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN1_d2 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN1_d2, wN1_I1, wN1_a, wN1_d1, wN1_d1I1, wN1_d2, wN1_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN1_d2 : (1 : PZ) * G 1 (TW2 1 wN1_d2) = (1 : PZ) * G 1 wN1_d2 + (-1 : PZ) * G 1 wN1_d1I1 + (1 : PZ) * G 1 wN1_d1 + (1 : PZ) * G 1 wN1_a + (1 : PZ) * G 1 wN1_I1 + (-2 : PZ) * G 1 wN1_one := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN1_d2 a d1 d2 d3 d4 + (-1 : PZ) * wN1_d1I1 a d1 d2 d3 d4 + (1 : PZ) * wN1_d1 a d1 d2 d3 d4 + (1 : PZ) * wN1_a a d1 d2 d3 d4 + (1 : PZ) * wN1_I1 a d1 d2 d3 d4 + (-2 : PZ) * wN1_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN1_d2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wN1_d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q1 wN1_d2 a d1 d2 d3 d4 = 0 := by

  simp only [Q1, wN1_d2]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wN1_d2 : (1 : PZ) * G 0 (Q1 wN1_d2) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pQ1_wN1_d2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pB_wN1_d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * BW wN1_d2 a d1 d2 d3 d4 = 0 := by

  simp only [BW, wN1_d2]
  by_cases h2 : a = 2
  · subst h2; norm_num; try ring
  · simp [h2]

theorem gB_wN1_d2 : (1 : PZ) * G 0 (BW wN1_d2) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pB_wN1_d2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN1_d2 : E5 1 wN1_d2 0 = 0 := by
  rw [E5_zero]; simp [wN1_d2]

theorem eq_wN1_d2 : (1 : PZ) * G 1 wN1_d2 = (1 : PZ) * 0 + X * ((1 : PZ) * ((1 : PZ) * G 1 wN1_d2 + (-1 : PZ) * G 1 wN1_d1I1 + (1 : PZ) * G 1 wN1_d1 + (1 : PZ) * G 1 wN1_a + (1 : PZ) * G 1 wN1_I1 + (-2 : PZ) * G 1 wN1_one) + (1 : PZ) * (0) + (1 : PZ) * (0)) := by
  have s := G_step 1 (by norm_num) wN1_d2 lev_wN1_d2
  rw [e0_wN1_d2, if_pos (show ((1 : ℕ) ≤ 1 : Prop) by norm_num), if_neg (show ¬ (2 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (1 : ℕ) : Prop) by norm_num), if_pos (show ((1 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN1_d2 + (1 : PZ) * gQ1_wN1_d2 + (1 : PZ) * gB_wN1_d2)

theorem SW_wC1_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC1_one (t + 1) 0 0 0 0 = (1 : PZ) * wZ a d1 d2 d3 d4 := by
  simp [wC1_one, wZ]

theorem pT_wC1_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 1 wC1_one a d1 d2 d3 d4 = (cs) * wC1_one a d1 d2 d3 d4 + (1 : PZ) * wZ a d1 d2 d3 d4 := by

  have hs := SW_wC1_one a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC1_one (t + 1) 0 0 0 0) = Sv at hs ⊢

  generalize wZ a d1 d2 d3 d4 = Zv at hs ⊢

  simp only [cr, Dz, wC1_one, wC1_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC1_one : (1 : PZ) * G 1 (TW2 1 wC1_one) = (cs) * G 1 wC1_one + (1 : PZ) * G 1 wZ := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (cs) * wC1_one a d1 d2 d3 d4 + (1 : PZ) * wZ a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC1_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wC1_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q1 wC1_one a d1 d2 d3 d4 = (1 : PZ) * wC0_d1 a d1 d2 d3 d4 := by

  simp only [Q1, wC1_one, wC0_d1]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wC1_one : (1 : PZ) * G 0 (Q1 wC1_one) = (1 : PZ) * G 0 wC0_d1 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wC0_d1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wC1_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pB_wC1_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * BW wC1_one a d1 d2 d3 d4 = 0 := by

  simp only [BW, wC1_one]
  by_cases h2 : a = 2
  · subst h2; norm_num; try ring
  · simp [h2]

theorem gB_wC1_one : (1 : PZ) * G 0 (BW wC1_one) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pB_wC1_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC1_one : E5 1 wC1_one 0 = 0 := by
  rw [E5_zero]; simp [wC1_one]

theorem eq_wC1_one : (1 : PZ) * G 1 wC1_one = (1 : PZ) * 0 + X * ((1 : PZ) * ((cs) * G 1 wC1_one + (1 : PZ) * G 1 wZ) + (1 : PZ) * ((1 : PZ) * G 0 wC0_d1) + (1 : PZ) * (0)) := by
  have s := G_step 1 (by norm_num) wC1_one lev_wC1_one
  rw [e0_wC1_one, if_pos (show ((1 : ℕ) ≤ 1 : Prop) by norm_num), if_neg (show ¬ (2 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (1 : ℕ) : Prop) by norm_num), if_pos (show ((1 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wC1_one + (1 : PZ) * gQ1_wC1_one + (1 : PZ) * gB_wC1_one)

theorem SW_wC1_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC1_d1 (t + 1) 0 0 0 0 = 0 := by
  simp [wC1_d1, wZ]

theorem pT_wC1_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 1 wC1_d1 a d1 d2 d3 d4 = (cs) * wC1_d1 a d1 d2 d3 d4 + (cs ^ 2) * wN1_a a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN1_one a d1 d2 d3 d4 := by

  have hs := SW_wC1_d1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC1_d1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wC1_d1, wC1_d1, wN1_a, wN1_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC1_d1 : (1 : PZ) * G 1 (TW2 1 wC1_d1) = (cs) * G 1 wC1_d1 + (cs ^ 2) * G 1 wN1_a + ((-1) * cs ^ 2) * G 1 wN1_one := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (cs) * wC1_d1 a d1 d2 d3 d4 + (cs ^ 2) * wN1_a a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN1_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC1_d1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wC1_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (2 : PZ) * Q1 wC1_d1 a d1 d2 d3 d4 = (1 : PZ) * wC0_d12 a d1 d2 d3 d4 + (1 : PZ) * wC0_d1 a d1 d2 d3 d4 := by

  simp only [Q1, wC1_d1, wC0_d1, wC0_d12]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wC1_d1 : (2 : PZ) * G 0 (Q1 wC1_d1) = (1 : PZ) * G 0 wC0_d12 + (1 : PZ) * G 0 wC0_d1 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wC0_d12 a d1 d2 d3 d4 + (1 : PZ) * wC0_d1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wC1_d1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pB_wC1_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * BW wC1_d1 a d1 d2 d3 d4 = 0 := by

  simp only [BW, wC1_d1]
  by_cases h2 : a = 2
  · subst h2; norm_num; try ring
  · simp [h2]

theorem gB_wC1_d1 : (1 : PZ) * G 0 (BW wC1_d1) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pB_wC1_d1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC1_d1 : E5 1 wC1_d1 0 = 0 := by
  rw [E5_zero]; simp [wC1_d1]

theorem eq_wC1_d1 : (2 : PZ) * G 1 wC1_d1 = (2 : PZ) * 0 + X * ((2 : PZ) * ((cs) * G 1 wC1_d1 + (cs ^ 2) * G 1 wN1_a + ((-1) * cs ^ 2) * G 1 wN1_one) + (1 : PZ) * ((1 : PZ) * G 0 wC0_d12 + (1 : PZ) * G 0 wC0_d1) + (2 : PZ) * (0)) := by
  have s := G_step 1 (by norm_num) wC1_d1 lev_wC1_d1
  rw [e0_wC1_d1, if_pos (show ((1 : ℕ) ≤ 1 : Prop) by norm_num), if_neg (show ¬ (2 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (1 : ℕ) : Prop) by norm_num), if_pos (show ((1 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (2 : PZ) * s + X * ((2 : PZ) * gT_wC1_d1 + (1 : PZ) * gQ1_wC1_d1 + (2 : PZ) * gB_wC1_d1)

theorem SW_wC1_d12 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC1_d12 (t + 1) 0 0 0 0 = 0 := by
  simp [wC1_d12, wZ]

theorem pT_wC1_d12 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 1 wC1_d12 a d1 d2 d3 d4 = (cs) * wC1_d12 a d1 d2 d3 d4 + (cs ^ 2) * wN1_a2 a d1 d2 d3 d4 + ((-2) * cs ^ 2) * wN1_a a d1 d2 d3 d4 + (cs ^ 2) * wN1_one a d1 d2 d3 d4 := by

  have hs := SW_wC1_d12 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC1_d12 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wC1_d12, wC1_d12, wN1_a, wN1_a2, wN1_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC1_d12 : (1 : PZ) * G 1 (TW2 1 wC1_d12) = (cs) * G 1 wC1_d12 + (cs ^ 2) * G 1 wN1_a2 + ((-2) * cs ^ 2) * G 1 wN1_a + (cs ^ 2) * G 1 wN1_one := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (cs) * wC1_d12 a d1 d2 d3 d4 + (cs ^ 2) * wN1_a2 a d1 d2 d3 d4 + ((-2) * cs ^ 2) * wN1_a a d1 d2 d3 d4 + (cs ^ 2) * wN1_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC1_d12 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wC1_d12 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (6 : PZ) * Q1 wC1_d12 a d1 d2 d3 d4 = (2 : PZ) * wC0_d13 a d1 d2 d3 d4 + (3 : PZ) * wC0_d12 a d1 d2 d3 d4 + (1 : PZ) * wC0_d1 a d1 d2 d3 d4 := by

  simp only [Q1, wC1_d12, wC0_d1, wC0_d12, wC0_d13]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wC1_d12 : (6 : PZ) * G 0 (Q1 wC1_d12) = (2 : PZ) * G 0 wC0_d13 + (3 : PZ) * G 0 wC0_d12 + (1 : PZ) * G 0 wC0_d1 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (2 : PZ) * wC0_d13 a d1 d2 d3 d4 + (3 : PZ) * wC0_d12 a d1 d2 d3 d4 + (1 : PZ) * wC0_d1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wC1_d12 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pB_wC1_d12 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * BW wC1_d12 a d1 d2 d3 d4 = 0 := by

  simp only [BW, wC1_d12]
  by_cases h2 : a = 2
  · subst h2; norm_num; try ring
  · simp [h2]

theorem gB_wC1_d12 : (1 : PZ) * G 0 (BW wC1_d12) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pB_wC1_d12 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC1_d12 : E5 1 wC1_d12 0 = 0 := by
  rw [E5_zero]; simp [wC1_d12]

theorem eq_wC1_d12 : (6 : PZ) * G 1 wC1_d12 = (6 : PZ) * 0 + X * ((6 : PZ) * ((cs) * G 1 wC1_d12 + (cs ^ 2) * G 1 wN1_a2 + ((-2) * cs ^ 2) * G 1 wN1_a + (cs ^ 2) * G 1 wN1_one) + (1 : PZ) * ((2 : PZ) * G 0 wC0_d13 + (3 : PZ) * G 0 wC0_d12 + (1 : PZ) * G 0 wC0_d1) + (6 : PZ) * (0)) := by
  have s := G_step 1 (by norm_num) wC1_d12 lev_wC1_d12
  rw [e0_wC1_d12, if_pos (show ((1 : ℕ) ≤ 1 : Prop) by norm_num), if_neg (show ¬ (2 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (1 : ℕ) : Prop) by norm_num), if_pos (show ((1 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (6 : PZ) * s + X * ((6 : PZ) * gT_wC1_d12 + (1 : PZ) * gQ1_wC1_d12 + (6 : PZ) * gB_wC1_d12)

theorem SW_wC1_d13 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC1_d13 (t + 1) 0 0 0 0 = 0 := by
  simp [wC1_d13, wZ]

theorem pT_wC1_d13 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 1 wC1_d13 a d1 d2 d3 d4 = (cs) * wC1_d13 a d1 d2 d3 d4 + (cs ^ 2) * wN1_a3 a d1 d2 d3 d4 + ((-3) * cs ^ 2) * wN1_a2 a d1 d2 d3 d4 + (3 * cs ^ 2) * wN1_a a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN1_one a d1 d2 d3 d4 := by

  have hs := SW_wC1_d13 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC1_d13 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wC1_d13, wC1_d13, wN1_a, wN1_a2, wN1_a3, wN1_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC1_d13 : (1 : PZ) * G 1 (TW2 1 wC1_d13) = (cs) * G 1 wC1_d13 + (cs ^ 2) * G 1 wN1_a3 + ((-3) * cs ^ 2) * G 1 wN1_a2 + (3 * cs ^ 2) * G 1 wN1_a + ((-1) * cs ^ 2) * G 1 wN1_one := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (cs) * wC1_d13 a d1 d2 d3 d4 + (cs ^ 2) * wN1_a3 a d1 d2 d3 d4 + ((-3) * cs ^ 2) * wN1_a2 a d1 d2 d3 d4 + (3 * cs ^ 2) * wN1_a a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN1_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC1_d13 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wC1_d13 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (4 : PZ) * Q1 wC1_d13 a d1 d2 d3 d4 = (1 : PZ) * wC0_d14 a d1 d2 d3 d4 + (2 : PZ) * wC0_d13 a d1 d2 d3 d4 + (1 : PZ) * wC0_d12 a d1 d2 d3 d4 := by

  simp only [Q1, wC1_d13, wC0_d12, wC0_d13, wC0_d14]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wC1_d13 : (4 : PZ) * G 0 (Q1 wC1_d13) = (1 : PZ) * G 0 wC0_d14 + (2 : PZ) * G 0 wC0_d13 + (1 : PZ) * G 0 wC0_d12 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wC0_d14 a d1 d2 d3 d4 + (2 : PZ) * wC0_d13 a d1 d2 d3 d4 + (1 : PZ) * wC0_d12 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wC1_d13 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pB_wC1_d13 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * BW wC1_d13 a d1 d2 d3 d4 = 0 := by

  simp only [BW, wC1_d13]
  by_cases h2 : a = 2
  · subst h2; norm_num; try ring
  · simp [h2]

theorem gB_wC1_d13 : (1 : PZ) * G 0 (BW wC1_d13) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pB_wC1_d13 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC1_d13 : E5 1 wC1_d13 0 = 0 := by
  rw [E5_zero]; simp [wC1_d13]

theorem eq_wC1_d13 : (4 : PZ) * G 1 wC1_d13 = (4 : PZ) * 0 + X * ((4 : PZ) * ((cs) * G 1 wC1_d13 + (cs ^ 2) * G 1 wN1_a3 + ((-3) * cs ^ 2) * G 1 wN1_a2 + (3 * cs ^ 2) * G 1 wN1_a + ((-1) * cs ^ 2) * G 1 wN1_one) + (1 : PZ) * ((1 : PZ) * G 0 wC0_d14 + (2 : PZ) * G 0 wC0_d13 + (1 : PZ) * G 0 wC0_d12) + (4 : PZ) * (0)) := by
  have s := G_step 1 (by norm_num) wC1_d13 lev_wC1_d13
  rw [e0_wC1_d13, if_pos (show ((1 : ℕ) ≤ 1 : Prop) by norm_num), if_neg (show ¬ (2 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (1 : ℕ) : Prop) by norm_num), if_pos (show ((1 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (4 : PZ) * s + X * ((4 : PZ) * gT_wC1_d13 + (1 : PZ) * gQ1_wC1_d13 + (4 : PZ) * gB_wC1_d13)

theorem SW_wC1_d1d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC1_d1d2 (t + 1) 0 0 0 0 = 0 := by
  simp [wC1_d1d2, wZ]

theorem pT_wC1_d1d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 1 wC1_d1d2 a d1 d2 d3 d4 = (cs) * wC1_d1d2 a d1 d2 d3 d4 + (cs ^ 2) * wN1_ad1 a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN1_d1 a d1 d2 d3 d4 := by

  have hs := SW_wC1_d1d2 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC1_d1d2 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wC1_d1d2, wC1_d1d2, wN1_ad1, wN1_d1]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC1_d1d2 : (1 : PZ) * G 1 (TW2 1 wC1_d1d2) = (cs) * G 1 wC1_d1d2 + (cs ^ 2) * G 1 wN1_ad1 + ((-1) * cs ^ 2) * G 1 wN1_d1 := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (cs) * wC1_d1d2 a d1 d2 d3 d4 + (cs ^ 2) * wN1_ad1 a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN1_d1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC1_d1d2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wC1_d1d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q1 wC1_d1d2 a d1 d2 d3 d4 = 0 := by

  simp only [Q1, wC1_d1d2]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wC1_d1d2 : (1 : PZ) * G 0 (Q1 wC1_d1d2) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pQ1_wC1_d1d2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pB_wC1_d1d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * BW wC1_d1d2 a d1 d2 d3 d4 = 0 := by

  simp only [BW, wC1_d1d2]
  by_cases h2 : a = 2
  · subst h2; norm_num; try ring
  · simp [h2]

theorem gB_wC1_d1d2 : (1 : PZ) * G 0 (BW wC1_d1d2) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pB_wC1_d1d2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC1_d1d2 : E5 1 wC1_d1d2 0 = 0 := by
  rw [E5_zero]; simp [wC1_d1d2]

theorem eq_wC1_d1d2 : (1 : PZ) * G 1 wC1_d1d2 = (1 : PZ) * 0 + X * ((1 : PZ) * ((cs) * G 1 wC1_d1d2 + (cs ^ 2) * G 1 wN1_ad1 + ((-1) * cs ^ 2) * G 1 wN1_d1) + (1 : PZ) * (0) + (1 : PZ) * (0)) := by
  have s := G_step 1 (by norm_num) wC1_d1d2 lev_wC1_d1d2
  rw [e0_wC1_d1d2, if_pos (show ((1 : ℕ) ≤ 1 : Prop) by norm_num), if_neg (show ¬ (2 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (1 : ℕ) : Prop) by norm_num), if_pos (show ((1 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wC1_d1d2 + (1 : PZ) * gQ1_wC1_d1d2 + (1 : PZ) * gB_wC1_d1d2)

theorem SW_wC1_d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC1_d2 (t + 1) 0 0 0 0 = 0 := by
  simp [wC1_d2, wZ]

theorem pT_wC1_d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 1 wC1_d2 a d1 d2 d3 d4 = (cs) * wC1_d2 a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN1_d1I1 a d1 d2 d3 d4 + (cs ^ 2) * wN1_d1 a d1 d2 d3 d4 + (cs ^ 3) * wN1_a a d1 d2 d3 d4 + (cs ^ 3) * wN1_I1 a d1 d2 d3 d4 + ((-2) * cs ^ 3) * wN1_one a d1 d2 d3 d4 := by

  have hs := SW_wC1_d2 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC1_d2 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wC1_d2, wC1_d2, wN1_I1, wN1_a, wN1_d1, wN1_d1I1, wN1_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC1_d2 : (1 : PZ) * G 1 (TW2 1 wC1_d2) = (cs) * G 1 wC1_d2 + ((-1) * cs ^ 2) * G 1 wN1_d1I1 + (cs ^ 2) * G 1 wN1_d1 + (cs ^ 3) * G 1 wN1_a + (cs ^ 3) * G 1 wN1_I1 + ((-2) * cs ^ 3) * G 1 wN1_one := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (cs) * wC1_d2 a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN1_d1I1 a d1 d2 d3 d4 + (cs ^ 2) * wN1_d1 a d1 d2 d3 d4 + (cs ^ 3) * wN1_a a d1 d2 d3 d4 + (cs ^ 3) * wN1_I1 a d1 d2 d3 d4 + ((-2) * cs ^ 3) * wN1_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC1_d2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wC1_d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q1 wC1_d2 a d1 d2 d3 d4 = 0 := by

  simp only [Q1, wC1_d2]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wC1_d2 : (1 : PZ) * G 0 (Q1 wC1_d2) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pQ1_wC1_d2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pB_wC1_d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * BW wC1_d2 a d1 d2 d3 d4 = 0 := by

  simp only [BW, wC1_d2]
  by_cases h2 : a = 2
  · subst h2; norm_num; try ring
  · simp [h2]

theorem gB_wC1_d2 : (1 : PZ) * G 0 (BW wC1_d2) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pB_wC1_d2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC1_d2 : E5 1 wC1_d2 0 = 0 := by
  rw [E5_zero]; simp [wC1_d2]

theorem eq_wC1_d2 : (1 : PZ) * G 1 wC1_d2 = (1 : PZ) * 0 + X * ((1 : PZ) * ((cs) * G 1 wC1_d2 + ((-1) * cs ^ 2) * G 1 wN1_d1I1 + (cs ^ 2) * G 1 wN1_d1 + (cs ^ 3) * G 1 wN1_a + (cs ^ 3) * G 1 wN1_I1 + ((-2) * cs ^ 3) * G 1 wN1_one) + (1 : PZ) * (0) + (1 : PZ) * (0)) := by
  have s := G_step 1 (by norm_num) wC1_d2 lev_wC1_d2
  rw [e0_wC1_d2, if_pos (show ((1 : ℕ) ≤ 1 : Prop) by norm_num), if_neg (show ¬ (2 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (1 : ℕ) : Prop) by norm_num), if_pos (show ((1 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wC1_d2 + (1 : PZ) * gQ1_wC1_d2 + (1 : PZ) * gB_wC1_d2)

theorem SW_wC1_d3 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC1_d3 (t + 1) 0 0 0 0 = 0 := by
  simp [wC1_d3, wZ]

theorem pT_wC1_d3 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 1 wC1_d3 a d1 d2 d3 d4 = (cs) * wC1_d3 a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN1_d2I1 a d1 d2 d3 d4 + (cs ^ 2) * wN1_d2 a d1 d2 d3 d4 + ((-1) * cs ^ 3) * wN1_d1I1 a d1 d2 d3 d4 + ((-1) * cs ^ 3) * wN1_d1I2 a d1 d2 d3 d4 + (cs ^ 3) * wN1_d1 a d1 d2 d3 d4 + (cs ^ 4) * wN1_a a d1 d2 d3 d4 + (2 * cs ^ 4) * wN1_I1 a d1 d2 d3 d4 + (cs ^ 4) * wN1_I2 a d1 d2 d3 d4 + ((-3) * cs ^ 4) * wN1_one a d1 d2 d3 d4 := by

  have hs := SW_wC1_d3 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC1_d3 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wC1_d3, wC1_d3, wN1_I1, wN1_I2, wN1_a, wN1_d1, wN1_d1I1, wN1_d1I2, wN1_d2, wN1_d2I1, wN1_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC1_d3 : (1 : PZ) * G 1 (TW2 1 wC1_d3) = (cs) * G 1 wC1_d3 + ((-1) * cs ^ 2) * G 1 wN1_d2I1 + (cs ^ 2) * G 1 wN1_d2 + ((-1) * cs ^ 3) * G 1 wN1_d1I1 + ((-1) * cs ^ 3) * G 1 wN1_d1I2 + (cs ^ 3) * G 1 wN1_d1 + (cs ^ 4) * G 1 wN1_a + (2 * cs ^ 4) * G 1 wN1_I1 + (cs ^ 4) * G 1 wN1_I2 + ((-3) * cs ^ 4) * G 1 wN1_one := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (cs) * wC1_d3 a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN1_d2I1 a d1 d2 d3 d4 + (cs ^ 2) * wN1_d2 a d1 d2 d3 d4 + ((-1) * cs ^ 3) * wN1_d1I1 a d1 d2 d3 d4 + ((-1) * cs ^ 3) * wN1_d1I2 a d1 d2 d3 d4 + (cs ^ 3) * wN1_d1 a d1 d2 d3 d4 + (cs ^ 4) * wN1_a a d1 d2 d3 d4 + (2 * cs ^ 4) * wN1_I1 a d1 d2 d3 d4 + (cs ^ 4) * wN1_I2 a d1 d2 d3 d4 + ((-3) * cs ^ 4) * wN1_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC1_d3 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wC1_d3 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q1 wC1_d3 a d1 d2 d3 d4 = 0 := by

  simp only [Q1, wC1_d3]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wC1_d3 : (1 : PZ) * G 0 (Q1 wC1_d3) = 0 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pQ1_wC1_d3 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pB_wC1_d3 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * BW wC1_d3 a d1 d2 d3 d4 = (cs ^ 2) * wN0_d1I2 a d1 d2 d3 d4 := by

  simp only [BW, wC1_d3, wN0_d1I2]
  by_cases h2 : a = 2
  · subst h2; norm_num; try ring
  · simp [h2]

theorem gB_wC1_d3 : (1 : PZ) * G 0 (BW wC1_d3) = (cs ^ 2) * G 0 wN0_d1I2 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (cs ^ 2) * wN0_d1I2 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pB_wC1_d3 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC1_d3 : E5 1 wC1_d3 0 = 0 := by
  rw [E5_zero]; simp [wC1_d3]

theorem eq_wC1_d3 : (1 : PZ) * G 1 wC1_d3 = (1 : PZ) * 0 + X * ((1 : PZ) * ((cs) * G 1 wC1_d3 + ((-1) * cs ^ 2) * G 1 wN1_d2I1 + (cs ^ 2) * G 1 wN1_d2 + ((-1) * cs ^ 3) * G 1 wN1_d1I1 + ((-1) * cs ^ 3) * G 1 wN1_d1I2 + (cs ^ 3) * G 1 wN1_d1 + (cs ^ 4) * G 1 wN1_a + (2 * cs ^ 4) * G 1 wN1_I1 + (cs ^ 4) * G 1 wN1_I2 + ((-3) * cs ^ 4) * G 1 wN1_one) + (1 : PZ) * (0) + (1 : PZ) * ((cs ^ 2) * G 0 wN0_d1I2)) := by
  have s := G_step 1 (by norm_num) wC1_d3 lev_wC1_d3
  rw [e0_wC1_d3, if_pos (show ((1 : ℕ) ≤ 1 : Prop) by norm_num), if_neg (show ¬ (2 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (3 ≤ (1 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (1 : ℕ) : Prop) by norm_num), if_pos (show ((1 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wC1_d3 + (1 : PZ) * gQ1_wC1_d3 + (1 : PZ) * gB_wC1_d3)



open Finset PowerSeries


theorem SW_wN2_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN2_one (t + 1) 0 0 0 0 = (1 : PZ) * (a : PZ) + (-1 : PZ) * (1 : PZ) := by

  rcases (show a ≤ 4 ∨ 5 ≤ a by omega) with h | h
  · interval_cases a <;> simp [wN2_one, Finset.sum_Ico_succ_top] <;> try ring
  · induction a, h using Nat.le_induction with
    | base => simp [wN2_one, Finset.sum_Ico_succ_top] <;> try ring
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih (by omega)]
      simp only [wN2_one, show n ≠ 0 by omega, show n + 1 ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
        show n + 1 ≠ 1 by omega, show n + 1 ≠ 2 by omega, show n + 1 ≠ 3 by omega, show n + 1 ≠ 4 by omega,
        show n + 1 + 1 ≠ 1 by omega, show n + 1 + 1 ≠ 2 by omega, show n + 1 + 1 ≠ 3 by omega, show n + 1 + 1 ≠ 4 by omega, if_false]
      push_cast; ring

theorem pT_wN2_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 2 wN2_one a d1 d2 d3 d4 = (1 : PZ) * wN2_a a d1 d2 d3 d4 := by

  have hs := SW_wN2_one a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN2_one (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN2_one, wN2_a]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN2_one : (1 : PZ) * G 2 (TW2 2 wN2_one) = (1 : PZ) * G 2 wN2_a := by
  rw [← G_mulc, G_congr 2 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN2_a a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN2_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wN2_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q1 wN2_one a d1 d2 d3 d4 = (1 : PZ) * wN1_d1 a d1 d2 d3 d4 := by

  simp only [Q1, wN2_one, wN1_d1]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wN2_one : (1 : PZ) * G 1 (Q1 wN2_one) = (1 : PZ) * G 1 wN1_d1 := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN1_d1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wN2_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ2_wN2_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q2 wN2_one a d1 d2 d3 d4 = (1 : PZ) * wN0_d2 a d1 d2 d3 d4 := by

  simp only [Q2, wN2_one, wN0_d2]
  induction d2 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ2_wN2_one : (1 : PZ) * G 0 (Q2 wN2_one) = (1 : PZ) * G 0 wN0_d2 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_d2 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ2_wN2_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN2_one : E5 2 wN2_one 0 = 0 := by
  rw [E5_zero]; simp [wN2_one]

theorem eq_wN2_one : (1 : PZ) * G 2 wN2_one = (1 : PZ) * 0 + X * ((1 : PZ) * ((1 : PZ) * G 2 wN2_a) + (1 : PZ) * ((1 : PZ) * G 1 wN1_d1) + (1 : PZ) * ((1 : PZ) * G 0 wN0_d2)) := by
  have s := G_step 2 (by norm_num) wN2_one lev_wN2_one
  rw [e0_wN2_one, if_pos (show (1 ≤ (2 : ℕ) : Prop) by norm_num), if_pos (show ((2 : ℕ) ≤ 2 : Prop) by norm_num), if_neg (show ¬ (3 ≤ (2 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (2 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((2 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN2_one + (1 : PZ) * gQ1_wN2_one + (1 : PZ) * gQ2_wN2_one)

theorem SW_wN2_I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN2_I1 (t + 1) 0 0 0 0 = 0 := by

  simp [wN2_I1]

theorem pT_wN2_I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 2 wN2_I1 a d1 d2 d3 d4 = 0 := by

  have hs := SW_wN2_I1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN2_I1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN2_I1]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN2_I1 : (1 : PZ) * G 2 (TW2 2 wN2_I1) = 0 := by
  rw [← G_mulc, G_congr 2 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pT_wN2_I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wN2_I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q1 wN2_I1 a d1 d2 d3 d4 = (1 : PZ) * wN1_d1I1 a d1 d2 d3 d4 := by

  simp only [Q1, wN2_I1, wN1_d1I1]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wN2_I1 : (1 : PZ) * G 1 (Q1 wN2_I1) = (1 : PZ) * G 1 wN1_d1I1 := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN1_d1I1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wN2_I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ2_wN2_I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q2 wN2_I1 a d1 d2 d3 d4 = (1 : PZ) * wN0_d2I1 a d1 d2 d3 d4 := by

  simp only [Q2, wN2_I1, wN0_d2I1]
  induction d2 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ2_wN2_I1 : (1 : PZ) * G 0 (Q2 wN2_I1) = (1 : PZ) * G 0 wN0_d2I1 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_d2I1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ2_wN2_I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN2_I1 : E5 2 wN2_I1 0 = 0 := by
  rw [E5_zero]; simp [wN2_I1]

theorem eq_wN2_I1 : (1 : PZ) * G 2 wN2_I1 = (1 : PZ) * 0 + X * ((1 : PZ) * (0) + (1 : PZ) * ((1 : PZ) * G 1 wN1_d1I1) + (1 : PZ) * ((1 : PZ) * G 0 wN0_d2I1)) := by
  have s := G_step 2 (by norm_num) wN2_I1 lev_wN2_I1
  rw [e0_wN2_I1, if_pos (show (1 ≤ (2 : ℕ) : Prop) by norm_num), if_pos (show ((2 : ℕ) ≤ 2 : Prop) by norm_num), if_neg (show ¬ (3 ≤ (2 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (2 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((2 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN2_I1 + (1 : PZ) * gQ1_wN2_I1 + (1 : PZ) * gQ2_wN2_I1)

theorem SW_wN2_d1I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN2_d1I1 (t + 1) 0 0 0 0 = 0 := by

  simp [wN2_d1I1]

theorem pT_wN2_d1I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 2 wN2_d1I1 a d1 d2 d3 d4 = 0 := by

  have hs := SW_wN2_d1I1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN2_d1I1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN2_d1I1]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN2_d1I1 : (1 : PZ) * G 2 (TW2 2 wN2_d1I1) = 0 := by
  rw [← G_mulc, G_congr 2 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pT_wN2_d1I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wN2_d1I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (2 : PZ) * Q1 wN2_d1I1 a d1 d2 d3 d4 = (1 : PZ) * wN1_d12I1 a d1 d2 d3 d4 + (1 : PZ) * wN1_d1I1 a d1 d2 d3 d4 := by

  simp only [Q1, wN2_d1I1, wN1_d12I1, wN1_d1I1]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wN2_d1I1 : (2 : PZ) * G 1 (Q1 wN2_d1I1) = (1 : PZ) * G 1 wN1_d12I1 + (1 : PZ) * G 1 wN1_d1I1 := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN1_d12I1 a d1 d2 d3 d4 + (1 : PZ) * wN1_d1I1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wN2_d1I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ2_wN2_d1I1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q2 wN2_d1I1 a d1 d2 d3 d4 = (1 : PZ) * wN0_d1d2I1 a d1 d2 d3 d4 := by

  simp only [Q2, wN2_d1I1, wN0_d1d2I1]
  induction d2 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ2_wN2_d1I1 : (1 : PZ) * G 0 (Q2 wN2_d1I1) = (1 : PZ) * G 0 wN0_d1d2I1 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_d1d2I1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ2_wN2_d1I1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN2_d1I1 : E5 2 wN2_d1I1 0 = 0 := by
  rw [E5_zero]; simp [wN2_d1I1]

theorem eq_wN2_d1I1 : (2 : PZ) * G 2 wN2_d1I1 = (2 : PZ) * 0 + X * ((2 : PZ) * (0) + (1 : PZ) * ((1 : PZ) * G 1 wN1_d12I1 + (1 : PZ) * G 1 wN1_d1I1) + (2 : PZ) * ((1 : PZ) * G 0 wN0_d1d2I1)) := by
  have s := G_step 2 (by norm_num) wN2_d1I1 lev_wN2_d1I1
  rw [e0_wN2_d1I1, if_pos (show (1 ≤ (2 : ℕ) : Prop) by norm_num), if_pos (show ((2 : ℕ) ≤ 2 : Prop) by norm_num), if_neg (show ¬ (3 ≤ (2 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (2 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((2 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (2 : PZ) * s + X * ((2 : PZ) * gT_wN2_d1I1 + (1 : PZ) * gQ1_wN2_d1I1 + (2 : PZ) * gQ2_wN2_d1I1)

theorem SW_wN2_a (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (2 : PZ) * ∑ t ∈ Ico 1 a, wN2_a (t + 1) 0 0 0 0 = (1 : PZ) * (a : PZ) ^ 2 + (1 : PZ) * (a : PZ) + (-2 : PZ) * (1 : PZ) := by

  rcases (show a ≤ 4 ∨ 5 ≤ a by omega) with h | h
  · interval_cases a <;> simp [wN2_a, Finset.sum_Ico_succ_top] <;> try ring
  · induction a, h using Nat.le_induction with
    | base => simp [wN2_a, Finset.sum_Ico_succ_top] <;> try ring
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih (by omega)]
      simp only [wN2_a, show n ≠ 0 by omega, show n + 1 ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
        show n + 1 ≠ 1 by omega, show n + 1 ≠ 2 by omega, show n + 1 ≠ 3 by omega, show n + 1 ≠ 4 by omega,
        show n + 1 + 1 ≠ 1 by omega, show n + 1 + 1 ≠ 2 by omega, show n + 1 + 1 ≠ 3 by omega, show n + 1 + 1 ≠ 4 by omega, if_false]
      push_cast; ring

theorem pT_wN2_a (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (2 : PZ) * TW2 2 wN2_a a d1 d2 d3 d4 = (3 : PZ) * wN2_a a d1 d2 d3 d4 + (1 : PZ) * wN2_a2 a d1 d2 d3 d4 := by

  have hs := SW_wN2_a a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN2_a (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN2_a, wN2_a, wN2_a2]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN2_a : (2 : PZ) * G 2 (TW2 2 wN2_a) = (3 : PZ) * G 2 wN2_a + (1 : PZ) * G 2 wN2_a2 := by
  rw [← G_mulc, G_congr 2 _ (fun a d1 d2 d3 d4 => (3 : PZ) * wN2_a a d1 d2 d3 d4 + (1 : PZ) * wN2_a2 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN2_a a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wN2_a (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q1 wN2_a a d1 d2 d3 d4 = (1 : PZ) * wN1_ad1 a d1 d2 d3 d4 := by

  simp only [Q1, wN2_a, wN1_ad1]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wN2_a : (1 : PZ) * G 1 (Q1 wN2_a) = (1 : PZ) * G 1 wN1_ad1 := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN1_ad1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wN2_a a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ2_wN2_a (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q2 wN2_a a d1 d2 d3 d4 = (1 : PZ) * wN0_ad2 a d1 d2 d3 d4 := by

  simp only [Q2, wN2_a, wN0_ad2]
  induction d2 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ2_wN2_a : (1 : PZ) * G 0 (Q2 wN2_a) = (1 : PZ) * G 0 wN0_ad2 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_ad2 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ2_wN2_a a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN2_a : E5 2 wN2_a 0 = 0 := by
  rw [E5_zero]; simp [wN2_a]

theorem eq_wN2_a : (2 : PZ) * G 2 wN2_a = (2 : PZ) * 0 + X * ((1 : PZ) * ((3 : PZ) * G 2 wN2_a + (1 : PZ) * G 2 wN2_a2) + (2 : PZ) * ((1 : PZ) * G 1 wN1_ad1) + (2 : PZ) * ((1 : PZ) * G 0 wN0_ad2)) := by
  have s := G_step 2 (by norm_num) wN2_a lev_wN2_a
  rw [e0_wN2_a, if_pos (show (1 ≤ (2 : ℕ) : Prop) by norm_num), if_pos (show ((2 : ℕ) ≤ 2 : Prop) by norm_num), if_neg (show ¬ (3 ≤ (2 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (2 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((2 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (2 : PZ) * s + X * ((1 : PZ) * gT_wN2_a + (2 : PZ) * gQ1_wN2_a + (2 : PZ) * gQ2_wN2_a)

theorem SW_wN2_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN2_d1 (t + 1) 0 0 0 0 = 0 := by

  simp [wN2_d1]

theorem pT_wN2_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 2 wN2_d1 a d1 d2 d3 d4 = (1 : PZ) * wN2_d1 a d1 d2 d3 d4 + (1 : PZ) * wN2_a a d1 d2 d3 d4 + (-1 : PZ) * wN2_one a d1 d2 d3 d4 := by

  have hs := SW_wN2_d1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN2_d1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN2_d1, wN2_a, wN2_d1, wN2_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN2_d1 : (1 : PZ) * G 2 (TW2 2 wN2_d1) = (1 : PZ) * G 2 wN2_d1 + (1 : PZ) * G 2 wN2_a + (-1 : PZ) * G 2 wN2_one := by
  rw [← G_mulc, G_congr 2 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN2_d1 a d1 d2 d3 d4 + (1 : PZ) * wN2_a a d1 d2 d3 d4 + (-1 : PZ) * wN2_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN2_d1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wN2_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (2 : PZ) * Q1 wN2_d1 a d1 d2 d3 d4 = (1 : PZ) * wN1_d12 a d1 d2 d3 d4 + (1 : PZ) * wN1_d1 a d1 d2 d3 d4 := by

  simp only [Q1, wN2_d1, wN1_d1, wN1_d12]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wN2_d1 : (2 : PZ) * G 1 (Q1 wN2_d1) = (1 : PZ) * G 1 wN1_d12 + (1 : PZ) * G 1 wN1_d1 := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN1_d12 a d1 d2 d3 d4 + (1 : PZ) * wN1_d1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wN2_d1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ2_wN2_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q2 wN2_d1 a d1 d2 d3 d4 = (1 : PZ) * wN0_d1d2 a d1 d2 d3 d4 := by

  simp only [Q2, wN2_d1, wN0_d1d2]
  induction d2 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ2_wN2_d1 : (1 : PZ) * G 0 (Q2 wN2_d1) = (1 : PZ) * G 0 wN0_d1d2 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_d1d2 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ2_wN2_d1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN2_d1 : E5 2 wN2_d1 0 = 0 := by
  rw [E5_zero]; simp [wN2_d1]

theorem eq_wN2_d1 : (2 : PZ) * G 2 wN2_d1 = (2 : PZ) * 0 + X * ((2 : PZ) * ((1 : PZ) * G 2 wN2_d1 + (1 : PZ) * G 2 wN2_a + (-1 : PZ) * G 2 wN2_one) + (1 : PZ) * ((1 : PZ) * G 1 wN1_d12 + (1 : PZ) * G 1 wN1_d1) + (2 : PZ) * ((1 : PZ) * G 0 wN0_d1d2)) := by
  have s := G_step 2 (by norm_num) wN2_d1 lev_wN2_d1
  rw [e0_wN2_d1, if_pos (show (1 ≤ (2 : ℕ) : Prop) by norm_num), if_pos (show ((2 : ℕ) ≤ 2 : Prop) by norm_num), if_neg (show ¬ (3 ≤ (2 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (2 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((2 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (2 : PZ) * s + X * ((2 : PZ) * gT_wN2_d1 + (1 : PZ) * gQ1_wN2_d1 + (2 : PZ) * gQ2_wN2_d1)

theorem SW_wC2_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC2_one (t + 1) 0 0 0 0 = (1 : PZ) * wZ a d1 d2 d3 d4 := by
  simp [wC2_one, wZ]

theorem pT_wC2_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 2 wC2_one a d1 d2 d3 d4 = (cs) * wC2_one a d1 d2 d3 d4 + (1 : PZ) * wZ a d1 d2 d3 d4 := by

  have hs := SW_wC2_one a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC2_one (t + 1) 0 0 0 0) = Sv at hs ⊢

  generalize wZ a d1 d2 d3 d4 = Zv at hs ⊢

  simp only [cr, Dz, wC2_one, wC2_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC2_one : (1 : PZ) * G 2 (TW2 2 wC2_one) = (cs) * G 2 wC2_one + (1 : PZ) * G 2 wZ := by
  rw [← G_mulc, G_congr 2 _ (fun a d1 d2 d3 d4 => (cs) * wC2_one a d1 d2 d3 d4 + (1 : PZ) * wZ a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC2_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wC2_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q1 wC2_one a d1 d2 d3 d4 = (1 : PZ) * wC1_d1 a d1 d2 d3 d4 := by

  simp only [Q1, wC2_one, wC1_d1]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wC2_one : (1 : PZ) * G 1 (Q1 wC2_one) = (1 : PZ) * G 1 wC1_d1 := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wC1_d1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wC2_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ2_wC2_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q2 wC2_one a d1 d2 d3 d4 = (1 : PZ) * wC0_d2 a d1 d2 d3 d4 := by

  simp only [Q2, wC2_one, wC0_d2]
  induction d2 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ2_wC2_one : (1 : PZ) * G 0 (Q2 wC2_one) = (1 : PZ) * G 0 wC0_d2 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wC0_d2 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ2_wC2_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC2_one : E5 2 wC2_one 0 = 0 := by
  rw [E5_zero]; simp [wC2_one]

theorem eq_wC2_one : (1 : PZ) * G 2 wC2_one = (1 : PZ) * 0 + X * ((1 : PZ) * ((cs) * G 2 wC2_one + (1 : PZ) * G 2 wZ) + (1 : PZ) * ((1 : PZ) * G 1 wC1_d1) + (1 : PZ) * ((1 : PZ) * G 0 wC0_d2)) := by
  have s := G_step 2 (by norm_num) wC2_one lev_wC2_one
  rw [e0_wC2_one, if_pos (show (1 ≤ (2 : ℕ) : Prop) by norm_num), if_pos (show ((2 : ℕ) ≤ 2 : Prop) by norm_num), if_neg (show ¬ (3 ≤ (2 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (2 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((2 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wC2_one + (1 : PZ) * gQ1_wC2_one + (1 : PZ) * gQ2_wC2_one)

theorem SW_wC2_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC2_d1 (t + 1) 0 0 0 0 = 0 := by
  simp [wC2_d1, wZ]

theorem pT_wC2_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 2 wC2_d1 a d1 d2 d3 d4 = (cs) * wC2_d1 a d1 d2 d3 d4 + (cs ^ 2) * wN2_a a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN2_one a d1 d2 d3 d4 := by

  have hs := SW_wC2_d1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC2_d1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wC2_d1, wC2_d1, wN2_a, wN2_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC2_d1 : (1 : PZ) * G 2 (TW2 2 wC2_d1) = (cs) * G 2 wC2_d1 + (cs ^ 2) * G 2 wN2_a + ((-1) * cs ^ 2) * G 2 wN2_one := by
  rw [← G_mulc, G_congr 2 _ (fun a d1 d2 d3 d4 => (cs) * wC2_d1 a d1 d2 d3 d4 + (cs ^ 2) * wN2_a a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN2_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC2_d1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wC2_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (2 : PZ) * Q1 wC2_d1 a d1 d2 d3 d4 = (1 : PZ) * wC1_d12 a d1 d2 d3 d4 + (1 : PZ) * wC1_d1 a d1 d2 d3 d4 := by

  simp only [Q1, wC2_d1, wC1_d1, wC1_d12]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wC2_d1 : (2 : PZ) * G 1 (Q1 wC2_d1) = (1 : PZ) * G 1 wC1_d12 + (1 : PZ) * G 1 wC1_d1 := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wC1_d12 a d1 d2 d3 d4 + (1 : PZ) * wC1_d1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wC2_d1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ2_wC2_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q2 wC2_d1 a d1 d2 d3 d4 = (1 : PZ) * wC0_d1d2 a d1 d2 d3 d4 := by

  simp only [Q2, wC2_d1, wC0_d1d2]
  induction d2 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ2_wC2_d1 : (1 : PZ) * G 0 (Q2 wC2_d1) = (1 : PZ) * G 0 wC0_d1d2 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wC0_d1d2 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ2_wC2_d1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC2_d1 : E5 2 wC2_d1 0 = 0 := by
  rw [E5_zero]; simp [wC2_d1]

theorem eq_wC2_d1 : (2 : PZ) * G 2 wC2_d1 = (2 : PZ) * 0 + X * ((2 : PZ) * ((cs) * G 2 wC2_d1 + (cs ^ 2) * G 2 wN2_a + ((-1) * cs ^ 2) * G 2 wN2_one) + (1 : PZ) * ((1 : PZ) * G 1 wC1_d12 + (1 : PZ) * G 1 wC1_d1) + (2 : PZ) * ((1 : PZ) * G 0 wC0_d1d2)) := by
  have s := G_step 2 (by norm_num) wC2_d1 lev_wC2_d1
  rw [e0_wC2_d1, if_pos (show (1 ≤ (2 : ℕ) : Prop) by norm_num), if_pos (show ((2 : ℕ) ≤ 2 : Prop) by norm_num), if_neg (show ¬ (3 ≤ (2 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (2 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((2 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (2 : PZ) * s + X * ((2 : PZ) * gT_wC2_d1 + (1 : PZ) * gQ1_wC2_d1 + (2 : PZ) * gQ2_wC2_d1)

theorem SW_wC2_d12 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC2_d12 (t + 1) 0 0 0 0 = 0 := by
  simp [wC2_d12, wZ]

theorem pT_wC2_d12 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 2 wC2_d12 a d1 d2 d3 d4 = (cs) * wC2_d12 a d1 d2 d3 d4 + (cs ^ 2) * wN2_a2 a d1 d2 d3 d4 + ((-2) * cs ^ 2) * wN2_a a d1 d2 d3 d4 + (cs ^ 2) * wN2_one a d1 d2 d3 d4 := by

  have hs := SW_wC2_d12 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC2_d12 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wC2_d12, wC2_d12, wN2_a, wN2_a2, wN2_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC2_d12 : (1 : PZ) * G 2 (TW2 2 wC2_d12) = (cs) * G 2 wC2_d12 + (cs ^ 2) * G 2 wN2_a2 + ((-2) * cs ^ 2) * G 2 wN2_a + (cs ^ 2) * G 2 wN2_one := by
  rw [← G_mulc, G_congr 2 _ (fun a d1 d2 d3 d4 => (cs) * wC2_d12 a d1 d2 d3 d4 + (cs ^ 2) * wN2_a2 a d1 d2 d3 d4 + ((-2) * cs ^ 2) * wN2_a a d1 d2 d3 d4 + (cs ^ 2) * wN2_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC2_d12 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wC2_d12 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (6 : PZ) * Q1 wC2_d12 a d1 d2 d3 d4 = (2 : PZ) * wC1_d13 a d1 d2 d3 d4 + (3 : PZ) * wC1_d12 a d1 d2 d3 d4 + (1 : PZ) * wC1_d1 a d1 d2 d3 d4 := by

  simp only [Q1, wC2_d12, wC1_d1, wC1_d12, wC1_d13]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wC2_d12 : (6 : PZ) * G 1 (Q1 wC2_d12) = (2 : PZ) * G 1 wC1_d13 + (3 : PZ) * G 1 wC1_d12 + (1 : PZ) * G 1 wC1_d1 := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (2 : PZ) * wC1_d13 a d1 d2 d3 d4 + (3 : PZ) * wC1_d12 a d1 d2 d3 d4 + (1 : PZ) * wC1_d1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wC2_d12 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ2_wC2_d12 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q2 wC2_d12 a d1 d2 d3 d4 = (1 : PZ) * wC0_d12d2 a d1 d2 d3 d4 := by

  simp only [Q2, wC2_d12, wC0_d12d2]
  induction d2 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ2_wC2_d12 : (1 : PZ) * G 0 (Q2 wC2_d12) = (1 : PZ) * G 0 wC0_d12d2 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wC0_d12d2 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ2_wC2_d12 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC2_d12 : E5 2 wC2_d12 0 = 0 := by
  rw [E5_zero]; simp [wC2_d12]

theorem eq_wC2_d12 : (6 : PZ) * G 2 wC2_d12 = (6 : PZ) * 0 + X * ((6 : PZ) * ((cs) * G 2 wC2_d12 + (cs ^ 2) * G 2 wN2_a2 + ((-2) * cs ^ 2) * G 2 wN2_a + (cs ^ 2) * G 2 wN2_one) + (1 : PZ) * ((2 : PZ) * G 1 wC1_d13 + (3 : PZ) * G 1 wC1_d12 + (1 : PZ) * G 1 wC1_d1) + (6 : PZ) * ((1 : PZ) * G 0 wC0_d12d2)) := by
  have s := G_step 2 (by norm_num) wC2_d12 lev_wC2_d12
  rw [e0_wC2_d12, if_pos (show (1 ≤ (2 : ℕ) : Prop) by norm_num), if_pos (show ((2 : ℕ) ≤ 2 : Prop) by norm_num), if_neg (show ¬ (3 ≤ (2 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (2 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((2 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (6 : PZ) * s + X * ((6 : PZ) * gT_wC2_d12 + (1 : PZ) * gQ1_wC2_d12 + (6 : PZ) * gQ2_wC2_d12)

theorem SW_wC2_d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC2_d2 (t + 1) 0 0 0 0 = 0 := by
  simp [wC2_d2, wZ]

theorem pT_wC2_d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 2 wC2_d2 a d1 d2 d3 d4 = (cs) * wC2_d2 a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN2_d1I1 a d1 d2 d3 d4 + (cs ^ 2) * wN2_d1 a d1 d2 d3 d4 + (cs ^ 3) * wN2_a a d1 d2 d3 d4 + (cs ^ 3) * wN2_I1 a d1 d2 d3 d4 + ((-2) * cs ^ 3) * wN2_one a d1 d2 d3 d4 := by

  have hs := SW_wC2_d2 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC2_d2 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wC2_d2, wC2_d2, wN2_I1, wN2_a, wN2_d1, wN2_d1I1, wN2_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC2_d2 : (1 : PZ) * G 2 (TW2 2 wC2_d2) = (cs) * G 2 wC2_d2 + ((-1) * cs ^ 2) * G 2 wN2_d1I1 + (cs ^ 2) * G 2 wN2_d1 + (cs ^ 3) * G 2 wN2_a + (cs ^ 3) * G 2 wN2_I1 + ((-2) * cs ^ 3) * G 2 wN2_one := by
  rw [← G_mulc, G_congr 2 _ (fun a d1 d2 d3 d4 => (cs) * wC2_d2 a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN2_d1I1 a d1 d2 d3 d4 + (cs ^ 2) * wN2_d1 a d1 d2 d3 d4 + (cs ^ 3) * wN2_a a d1 d2 d3 d4 + (cs ^ 3) * wN2_I1 a d1 d2 d3 d4 + ((-2) * cs ^ 3) * wN2_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC2_d2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wC2_d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q1 wC2_d2 a d1 d2 d3 d4 = 0 := by

  simp only [Q1, wC2_d2]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wC2_d2 : (1 : PZ) * G 1 (Q1 wC2_d2) = 0 := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => 0)
    (fun a d1 d2 d3 d4 ha => pQ1_wC2_d2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ2_wC2_d2 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (2 : PZ) * Q2 wC2_d2 a d1 d2 d3 d4 = (1 : PZ) * wC0_d22 a d1 d2 d3 d4 + (1 : PZ) * wC0_d2 a d1 d2 d3 d4 := by

  simp only [Q2, wC2_d2, wC0_d2, wC0_d22]
  induction d2 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ2_wC2_d2 : (2 : PZ) * G 0 (Q2 wC2_d2) = (1 : PZ) * G 0 wC0_d22 + (1 : PZ) * G 0 wC0_d2 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wC0_d22 a d1 d2 d3 d4 + (1 : PZ) * wC0_d2 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ2_wC2_d2 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC2_d2 : E5 2 wC2_d2 0 = 0 := by
  rw [E5_zero]; simp [wC2_d2]

theorem eq_wC2_d2 : (2 : PZ) * G 2 wC2_d2 = (2 : PZ) * 0 + X * ((2 : PZ) * ((cs) * G 2 wC2_d2 + ((-1) * cs ^ 2) * G 2 wN2_d1I1 + (cs ^ 2) * G 2 wN2_d1 + (cs ^ 3) * G 2 wN2_a + (cs ^ 3) * G 2 wN2_I1 + ((-2) * cs ^ 3) * G 2 wN2_one) + (2 : PZ) * (0) + (1 : PZ) * ((1 : PZ) * G 0 wC0_d22 + (1 : PZ) * G 0 wC0_d2)) := by
  have s := G_step 2 (by norm_num) wC2_d2 lev_wC2_d2
  rw [e0_wC2_d2, if_pos (show (1 ≤ (2 : ℕ) : Prop) by norm_num), if_pos (show ((2 : ℕ) ≤ 2 : Prop) by norm_num), if_neg (show ¬ (3 ≤ (2 : ℕ) : Prop) by norm_num), if_neg (show ¬ (4 ≤ (2 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((2 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (2 : PZ) * s + X * ((2 : PZ) * gT_wC2_d2 + (2 : PZ) * gQ1_wC2_d2 + (1 : PZ) * gQ2_wC2_d2)

theorem SW_wN3_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wN3_one (t + 1) 0 0 0 0 = (1 : PZ) * (a : PZ) + (-1 : PZ) * (1 : PZ) := by

  rcases (show a ≤ 4 ∨ 5 ≤ a by omega) with h | h
  · interval_cases a <;> simp [wN3_one, Finset.sum_Ico_succ_top] <;> try ring
  · induction a, h using Nat.le_induction with
    | base => simp [wN3_one, Finset.sum_Ico_succ_top] <;> try ring
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih (by omega)]
      simp only [wN3_one, show n ≠ 0 by omega, show n + 1 ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
        show n + 1 ≠ 1 by omega, show n + 1 ≠ 2 by omega, show n + 1 ≠ 3 by omega, show n + 1 ≠ 4 by omega,
        show n + 1 + 1 ≠ 1 by omega, show n + 1 + 1 ≠ 2 by omega, show n + 1 + 1 ≠ 3 by omega, show n + 1 + 1 ≠ 4 by omega, if_false]
      push_cast; ring

theorem pT_wN3_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 3 wN3_one a d1 d2 d3 d4 = (1 : PZ) * wN3_a a d1 d2 d3 d4 := by

  have hs := SW_wN3_one a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wN3_one (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wN3_one, wN3_a]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wN3_one : (1 : PZ) * G 3 (TW2 3 wN3_one) = (1 : PZ) * G 3 wN3_a := by
  rw [← G_mulc, G_congr 3 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN3_a a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wN3_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wN3_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q1 wN3_one a d1 d2 d3 d4 = (1 : PZ) * wN2_d1 a d1 d2 d3 d4 := by

  simp only [Q1, wN3_one, wN2_d1]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wN3_one : (1 : PZ) * G 2 (Q1 wN3_one) = (1 : PZ) * G 2 wN2_d1 := by
  rw [← G_mulc, G_congr 2 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN2_d1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wN3_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ2_wN3_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q2 wN3_one a d1 d2 d3 d4 = (1 : PZ) * wN1_d2 a d1 d2 d3 d4 := by

  simp only [Q2, wN3_one, wN1_d2]
  induction d2 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ2_wN3_one : (1 : PZ) * G 1 (Q2 wN3_one) = (1 : PZ) * G 1 wN1_d2 := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN1_d2 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ2_wN3_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ3_wN3_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q3 wN3_one a d1 d2 d3 d4 = (1 : PZ) * wN0_d3 a d1 d2 d3 d4 := by

  simp only [Q3, wN3_one, wN0_d3]
  induction d3 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ3_wN3_one : (1 : PZ) * G 0 (Q3 wN3_one) = (1 : PZ) * G 0 wN0_d3 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wN0_d3 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ3_wN3_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wN3_one : E5 3 wN3_one 0 = 0 := by
  rw [E5_zero]; simp [wN3_one]

theorem eq_wN3_one : (1 : PZ) * G 3 wN3_one = (1 : PZ) * 0 + X * ((1 : PZ) * ((1 : PZ) * G 3 wN3_a) + (1 : PZ) * ((1 : PZ) * G 2 wN2_d1) + (1 : PZ) * ((1 : PZ) * G 1 wN1_d2) + (1 : PZ) * ((1 : PZ) * G 0 wN0_d3)) := by
  have s := G_step 3 (by norm_num) wN3_one lev_wN3_one
  rw [e0_wN3_one, if_pos (show (1 ≤ (3 : ℕ) : Prop) by norm_num), if_pos (show (2 ≤ (3 : ℕ) : Prop) by norm_num), if_pos (show ((3 : ℕ) ≤ 3 : Prop) by norm_num), if_neg (show ¬ (4 ≤ (3 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((3 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wN3_one + (1 : PZ) * gQ1_wN3_one + (1 : PZ) * gQ2_wN3_one + (1 : PZ) * gQ3_wN3_one)

theorem SW_wC3_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC3_one (t + 1) 0 0 0 0 = (1 : PZ) * wZ a d1 d2 d3 d4 := by
  simp [wC3_one, wZ]

theorem pT_wC3_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 3 wC3_one a d1 d2 d3 d4 = (cs) * wC3_one a d1 d2 d3 d4 + (1 : PZ) * wZ a d1 d2 d3 d4 := by

  have hs := SW_wC3_one a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC3_one (t + 1) 0 0 0 0) = Sv at hs ⊢

  generalize wZ a d1 d2 d3 d4 = Zv at hs ⊢

  simp only [cr, Dz, wC3_one, wC3_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC3_one : (1 : PZ) * G 3 (TW2 3 wC3_one) = (cs) * G 3 wC3_one + (1 : PZ) * G 3 wZ := by
  rw [← G_mulc, G_congr 3 _ (fun a d1 d2 d3 d4 => (cs) * wC3_one a d1 d2 d3 d4 + (1 : PZ) * wZ a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC3_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wC3_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q1 wC3_one a d1 d2 d3 d4 = (1 : PZ) * wC2_d1 a d1 d2 d3 d4 := by

  simp only [Q1, wC3_one, wC2_d1]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wC3_one : (1 : PZ) * G 2 (Q1 wC3_one) = (1 : PZ) * G 2 wC2_d1 := by
  rw [← G_mulc, G_congr 2 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wC2_d1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wC3_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ2_wC3_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q2 wC3_one a d1 d2 d3 d4 = (1 : PZ) * wC1_d2 a d1 d2 d3 d4 := by

  simp only [Q2, wC3_one, wC1_d2]
  induction d2 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ2_wC3_one : (1 : PZ) * G 1 (Q2 wC3_one) = (1 : PZ) * G 1 wC1_d2 := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wC1_d2 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ2_wC3_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ3_wC3_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q3 wC3_one a d1 d2 d3 d4 = (1 : PZ) * wC0_d3 a d1 d2 d3 d4 := by

  simp only [Q3, wC3_one, wC0_d3]
  induction d3 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ3_wC3_one : (1 : PZ) * G 0 (Q3 wC3_one) = (1 : PZ) * G 0 wC0_d3 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wC0_d3 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ3_wC3_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC3_one : E5 3 wC3_one 0 = 0 := by
  rw [E5_zero]; simp [wC3_one]

theorem eq_wC3_one : (1 : PZ) * G 3 wC3_one = (1 : PZ) * 0 + X * ((1 : PZ) * ((cs) * G 3 wC3_one + (1 : PZ) * G 3 wZ) + (1 : PZ) * ((1 : PZ) * G 2 wC2_d1) + (1 : PZ) * ((1 : PZ) * G 1 wC1_d2) + (1 : PZ) * ((1 : PZ) * G 0 wC0_d3)) := by
  have s := G_step 3 (by norm_num) wC3_one lev_wC3_one
  rw [e0_wC3_one, if_pos (show (1 ≤ (3 : ℕ) : Prop) by norm_num), if_pos (show (2 ≤ (3 : ℕ) : Prop) by norm_num), if_pos (show ((3 : ℕ) ≤ 3 : Prop) by norm_num), if_neg (show ¬ (4 ≤ (3 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((3 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wC3_one + (1 : PZ) * gQ1_wC3_one + (1 : PZ) * gQ2_wC3_one + (1 : PZ) * gQ3_wC3_one)

theorem SW_wC3_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC3_d1 (t + 1) 0 0 0 0 = 0 := by
  simp [wC3_d1, wZ]

theorem pT_wC3_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 3 wC3_d1 a d1 d2 d3 d4 = (cs) * wC3_d1 a d1 d2 d3 d4 + (cs ^ 2) * wN3_a a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN3_one a d1 d2 d3 d4 := by

  have hs := SW_wC3_d1 a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC3_d1 (t + 1) 0 0 0 0) = Sv at hs ⊢

  simp only [cr, Dz, wC3_d1, wC3_d1, wN3_a, wN3_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC3_d1 : (1 : PZ) * G 3 (TW2 3 wC3_d1) = (cs) * G 3 wC3_d1 + (cs ^ 2) * G 3 wN3_a + ((-1) * cs ^ 2) * G 3 wN3_one := by
  rw [← G_mulc, G_congr 3 _ (fun a d1 d2 d3 d4 => (cs) * wC3_d1 a d1 d2 d3 d4 + (cs ^ 2) * wN3_a a d1 d2 d3 d4 + ((-1) * cs ^ 2) * wN3_one a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC3_d1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wC3_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (2 : PZ) * Q1 wC3_d1 a d1 d2 d3 d4 = (1 : PZ) * wC2_d12 a d1 d2 d3 d4 + (1 : PZ) * wC2_d1 a d1 d2 d3 d4 := by

  simp only [Q1, wC3_d1, wC2_d1, wC2_d12]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wC3_d1 : (2 : PZ) * G 2 (Q1 wC3_d1) = (1 : PZ) * G 2 wC2_d12 + (1 : PZ) * G 2 wC2_d1 := by
  rw [← G_mulc, G_congr 2 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wC2_d12 a d1 d2 d3 d4 + (1 : PZ) * wC2_d1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wC3_d1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ2_wC3_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q2 wC3_d1 a d1 d2 d3 d4 = (1 : PZ) * wC1_d1d2 a d1 d2 d3 d4 := by

  simp only [Q2, wC3_d1, wC1_d1d2]
  induction d2 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ2_wC3_d1 : (1 : PZ) * G 1 (Q2 wC3_d1) = (1 : PZ) * G 1 wC1_d1d2 := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wC1_d1d2 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ2_wC3_d1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ3_wC3_d1 (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q3 wC3_d1 a d1 d2 d3 d4 = (1 : PZ) * wC0_d1d3 a d1 d2 d3 d4 := by

  simp only [Q3, wC3_d1, wC0_d1d3]
  induction d3 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ3_wC3_d1 : (1 : PZ) * G 0 (Q3 wC3_d1) = (1 : PZ) * G 0 wC0_d1d3 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wC0_d1d3 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ3_wC3_d1 a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC3_d1 : E5 3 wC3_d1 0 = 0 := by
  rw [E5_zero]; simp [wC3_d1]

theorem eq_wC3_d1 : (2 : PZ) * G 3 wC3_d1 = (2 : PZ) * 0 + X * ((2 : PZ) * ((cs) * G 3 wC3_d1 + (cs ^ 2) * G 3 wN3_a + ((-1) * cs ^ 2) * G 3 wN3_one) + (1 : PZ) * ((1 : PZ) * G 2 wC2_d12 + (1 : PZ) * G 2 wC2_d1) + (2 : PZ) * ((1 : PZ) * G 1 wC1_d1d2) + (2 : PZ) * ((1 : PZ) * G 0 wC0_d1d3)) := by
  have s := G_step 3 (by norm_num) wC3_d1 lev_wC3_d1
  rw [e0_wC3_d1, if_pos (show (1 ≤ (3 : ℕ) : Prop) by norm_num), if_pos (show (2 ≤ (3 : ℕ) : Prop) by norm_num), if_pos (show ((3 : ℕ) ≤ 3 : Prop) by norm_num), if_neg (show ¬ (4 ≤ (3 : ℕ) : Prop) by norm_num), if_neg (show ¬ ((3 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (2 : PZ) * s + X * ((2 : PZ) * gT_wC3_d1 + (1 : PZ) * gQ1_wC3_d1 + (2 : PZ) * gQ2_wC3_d1 + (2 : PZ) * gQ3_wC3_d1)

theorem SW_wC4_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * ∑ t ∈ Ico 1 a, wC4_one (t + 1) 0 0 0 0 = (1 : PZ) * wZ a d1 d2 d3 d4 := by
  simp [wC4_one, wZ]

theorem pT_wC4_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * TW2 4 wC4_one a d1 d2 d3 d4 = (cs) * wC4_one a d1 d2 d3 d4 + (1 : PZ) * wZ a d1 d2 d3 d4 := by

  have hs := SW_wC4_one a d1 d2 d3 d4 ha
  rw [TW2]
  generalize (∑ t ∈ Ico 1 a, wC4_one (t + 1) 0 0 0 0) = Sv at hs ⊢

  generalize wZ a d1 d2 d3 d4 = Zv at hs ⊢

  simp only [cr, Dz, wC4_one, wC4_one]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | rfl | h5
  all_goals try (simp only [lt_self_iff_false, le_refl, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, and_self, and_true, true_and, and_false, false_and, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs ⊢; linear_combination (1 : PZ) * hs)
  all_goals (simp only [show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega, show 2 < a by omega, show 3 < a by omega, show 4 < a by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega, show a + 1 ≠ 1 by omega, show a + 1 ≠ 2 by omega, show a + 1 ≠ 3 by omega, show a + 1 ≠ 4 by omega, if_false, if_true, true_and, and_true, Nat.reduceAdd, Nat.reduceLeDiff] at hs ⊢
             push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 3 ≤ a by omega), Nat.cast_sub (show 4 ≤ a by omega)] at hs ⊢
             linear_combination (1 : PZ) * hs)

theorem gT_wC4_one : (1 : PZ) * G 4 (TW2 4 wC4_one) = (cs) * G 4 wC4_one + (1 : PZ) * G 4 wZ := by
  rw [← G_mulc, G_congr 4 _ (fun a d1 d2 d3 d4 => (cs) * wC4_one a d1 d2 d3 d4 + (1 : PZ) * wZ a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pT_wC4_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ1_wC4_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q1 wC4_one a d1 d2 d3 d4 = (1 : PZ) * wC3_d1 a d1 d2 d3 d4 := by

  simp only [Q1, wC4_one, wC3_d1]
  induction d1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ1_wC4_one : (1 : PZ) * G 3 (Q1 wC4_one) = (1 : PZ) * G 3 wC3_d1 := by
  rw [← G_mulc, G_congr 3 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wC3_d1 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ1_wC4_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ2_wC4_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q2 wC4_one a d1 d2 d3 d4 = (1 : PZ) * wC2_d2 a d1 d2 d3 d4 := by

  simp only [Q2, wC4_one, wC2_d2]
  induction d2 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ2_wC4_one : (1 : PZ) * G 2 (Q2 wC4_one) = (1 : PZ) * G 2 wC2_d2 := by
  rw [← G_mulc, G_congr 2 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wC2_d2 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ2_wC4_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ3_wC4_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q3 wC4_one a d1 d2 d3 d4 = (1 : PZ) * wC1_d3 a d1 d2 d3 d4 := by

  simp only [Q3, wC4_one, wC1_d3]
  induction d3 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ3_wC4_one : (1 : PZ) * G 1 (Q3 wC4_one) = (1 : PZ) * G 1 wC1_d3 := by
  rw [← G_mulc, G_congr 1 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wC1_d3 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ3_wC4_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem pQ4_wC4_one (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) :
    (1 : PZ) * Q4 wC4_one a d1 d2 d3 d4 = (1 : PZ) * wC0_d4 a d1 d2 d3 d4 := by

  simp only [Q4, wC4_one, wC0_d4]
  induction d4 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem gQ4_wC4_one : (1 : PZ) * G 0 (Q4 wC4_one) = (1 : PZ) * G 0 wC0_d4 := by
  rw [← G_mulc, G_congr 0 _ (fun a d1 d2 d3 d4 => (1 : PZ) * wC0_d4 a d1 d2 d3 d4)
    (fun a d1 d2 d3 d4 ha => pQ4_wC4_one a d1 d2 d3 d4 ha)]
  simp only [G_add, G_mulc, G_zero]

theorem e0_wC4_one : E5 4 wC4_one 0 = 0 := by
  rw [E5_zero]; simp [wC4_one]

theorem eq_wC4_one : (1 : PZ) * G 4 wC4_one = (1 : PZ) * 0 + X * ((1 : PZ) * ((cs) * G 4 wC4_one + (1 : PZ) * G 4 wZ) + (1 : PZ) * ((1 : PZ) * G 3 wC3_d1) + (1 : PZ) * ((1 : PZ) * G 2 wC2_d2) + (1 : PZ) * ((1 : PZ) * G 1 wC1_d3) + (1 : PZ) * ((1 : PZ) * G 0 wC0_d4)) := by
  have s := G_step 4 (by norm_num) wC4_one lev_wC4_one
  rw [e0_wC4_one, if_pos (show (1 ≤ (4 : ℕ) : Prop) by norm_num), if_pos (show (2 ≤ (4 : ℕ) : Prop) by norm_num), if_pos (show (3 ≤ (4 : ℕ) : Prop) by norm_num), if_pos (show ((4 : ℕ) ≤ 4 : Prop) by norm_num), if_neg (show ¬ ((4 : ℕ) = 1 : Prop) by norm_num)] at s
  try simp only [Nat.reduceSub] at s
  linear_combination (1 : PZ) * s + X * ((1 : PZ) * gT_wC4_one + (1 : PZ) * gQ1_wC4_one + (1 : PZ) * gQ2_wC4_one + (1 : PZ) * gQ3_wC4_one + (1 : PZ) * gQ4_wC4_one)



open Finset PowerSeries


theorem wZ_eq (a d1 d2 d3 d4 : ℕ) (ha : 1 ≤ a) : X * wZ a d1 d2 d3 d4 = cs ^ a - 1 - X * cs * cs ^ a := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  have h1 := cs_T (n + 1)
  simp only [Tw, Finset.sum_range_succ] at h1
  have h2 : wZ (n + 1) d1 d2 d3 d4 = ∑ b ∈ range n, cs ^ (b + 2) := by
    simp only [wZ]; rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun b _ => by ring_nf
  rw [h2]; linear_combination h1

theorem zs_0 : X * G 0 wZ = G 0 wC0_one - G 0 wN0_one - X * cs * G 0 wC0_one := by
  rw [← G_mulc, G_congr 0 _ (fun a b c d e => (1 : PZ) * wC0_one a b c d e + (-1 : PZ) * wN0_one a b c d e +
      (-(X * cs)) * wC0_one a b c d e) (fun a b c d e ha => by
        simp only [wC0_one, wN0_one]; linear_combination wZ_eq a b c d e ha)]
  simp only [G_add, G_mulc]; ring

theorem zs_1 : X * G 1 wZ = G 1 wC1_one - G 1 wN1_one - X * cs * G 1 wC1_one := by
  rw [← G_mulc, G_congr 1 _ (fun a b c d e => (1 : PZ) * wC1_one a b c d e + (-1 : PZ) * wN1_one a b c d e +
      (-(X * cs)) * wC1_one a b c d e) (fun a b c d e ha => by
        simp only [wC1_one, wN1_one]; linear_combination wZ_eq a b c d e ha)]
  simp only [G_add, G_mulc]; ring

theorem zs_2 : X * G 2 wZ = G 2 wC2_one - G 2 wN2_one - X * cs * G 2 wC2_one := by
  rw [← G_mulc, G_congr 2 _ (fun a b c d e => (1 : PZ) * wC2_one a b c d e + (-1 : PZ) * wN2_one a b c d e +
      (-(X * cs)) * wC2_one a b c d e) (fun a b c d e ha => by
        simp only [wC2_one, wN2_one]; linear_combination wZ_eq a b c d e ha)]
  simp only [G_add, G_mulc]; ring

theorem zs_3 : X * G 3 wZ = G 3 wC3_one - G 3 wN3_one - X * cs * G 3 wC3_one := by
  rw [← G_mulc, G_congr 3 _ (fun a b c d e => (1 : PZ) * wC3_one a b c d e + (-1 : PZ) * wN3_one a b c d e +
      (-(X * cs)) * wC3_one a b c d e) (fun a b c d e ha => by
        simp only [wC3_one, wN3_one]; linear_combination wZ_eq a b c d e ha)]
  simp only [G_add, G_mulc]; ring

theorem zs_4 : X * G 4 wZ = G 4 wC4_one - G 4 wN4_one - X * cs * G 4 wC4_one := by
  rw [← G_mulc, G_congr 4 _ (fun a b c d e => (1 : PZ) * wC4_one a b c d e + (-1 : PZ) * wN4_one a b c d e +
      (-(X * cs)) * wC4_one a b c d e) (fun a b c d e ha => by
        simp only [wC4_one, wN4_one]; linear_combination wZ_eq a b c d e ha)]
  simp only [G_add, G_mulc]; ring

theorem cf_wN0_I1 : ((1 : PZ)) * G 0 wN0_I1 = ((1 : PZ)) + 0 * cs := by
  linear_combination ((1 : PZ)) * eq_wN0_I1 + 0 * cs_eq

theorem cf_wN0_d1I1 : ((1 : PZ)) * G 0 wN0_d1I1 = 0 + 0 * cs := by
  linear_combination ((1 : PZ)) * eq_wN0_d1I1 + 0 * cs_eq

theorem cf_wN0_d2I1 : ((1 : PZ)) * G 0 wN0_d2I1 = 0 + 0 * cs := by
  linear_combination ((1 : PZ)) * eq_wN0_d2I1 + 0 * cs_eq

theorem cf_wN0_d3I1 : ((1 : PZ)) * G 0 wN0_d3I1 = 0 + 0 * cs := by
  linear_combination ((1 : PZ)) * eq_wN0_d3I1 + 0 * cs_eq

theorem cf_wN1_I1 : ((1 : PZ)) * G 1 wN1_I1 = 0 + 0 * cs := by
  linear_combination ((1 : PZ)) * eq_wN1_I1 + (X) * cf_wN0_d1I1 + 0 * cs_eq

theorem cf_wN0_d12I1 : ((1 : PZ)) * G 0 wN0_d12I1 = 0 + 0 * cs := by
  linear_combination ((1 : PZ)) * eq_wN0_d12I1 + 0 * cs_eq

theorem cf_wN1_d1I1 : ((2 : PZ)) * G 1 wN1_d1I1 = 0 + 0 * cs := by
  linear_combination ((1 : PZ)) * eq_wN1_d1I1 + (X) * cf_wN0_d1I1 + (X) * cf_wN0_d12I1 + 0 * cs_eq

theorem cf_wN1_d2I1 : ((1 : PZ)) * G 1 wN1_d2I1 = 0 + 0 * cs := by
  linear_combination ((1 : PZ)) * eq_wN1_d2I1 + 0 * cs_eq

theorem cf_wN2_I1 : ((2 : PZ)) * G 2 wN2_I1 = 0 + 0 * cs := by
  linear_combination ((2 : PZ)) * eq_wN2_I1 + ((2 : PZ) * X) * cf_wN0_d2I1 + (X) * cf_wN1_d1I1 + 0 * cs_eq

theorem cf_wN0_d1d2I1 : ((1 : PZ)) * G 0 wN0_d1d2I1 = 0 + 0 * cs := by
  linear_combination ((1 : PZ)) * eq_wN0_d1d2I1 + 0 * cs_eq

theorem cf_wN0_d13I1 : ((1 : PZ)) * G 0 wN0_d13I1 = 0 + 0 * cs := by
  linear_combination ((1 : PZ)) * eq_wN0_d13I1 + 0 * cs_eq

theorem cf_wN0_one : ((1 : PZ)) * G 0 wN0_one = 0 + ((1 : PZ)) * cs := by
  linear_combination ((1 : PZ)) * eq_wC0_one + (1 : PZ) * ((1 : PZ)) * zs_0 + 0 * cs_eq

theorem cf_wN0_I3 : ((1 : PZ)) * G 0 wN0_I3 = ((-1 : PZ) * X) + (X) * cs := by
  linear_combination ((1 : PZ)) * eq_wN0_I3 + ((-1 : PZ) * X) * cf_wN0_I1 + (X) * cf_wN0_one + 0 * cs_eq

theorem cf_wN0_I2 : ((1 : PZ)) * G 0 wN0_I2 = 0 + (X) * cs := by
  linear_combination ((1 : PZ)) * eq_wN0_I2 + (X) * cf_wN0_one + 0 * cs_eq

theorem cf_wN1_d12I1 : ((6 : PZ)) * G 1 wN1_d12I1 = 0 + 0 * cs := by
  linear_combination ((1 : PZ)) * eq_wN1_d12I1 + (X) * cf_wN0_d1I1 + ((3 : PZ) * X) * cf_wN0_d12I1 + ((2 : PZ) * X) * cf_wN0_d13I1 + 0 * cs_eq

theorem cf_wN0_a : (X) * G 0 wN0_a = ((-1 : PZ)) + ((1 : PZ)) * cs := by
  linear_combination ((-1 : PZ)) * eq_wN0_one + ((1 : PZ)) * cf_wN0_one + 0 * cs_eq

theorem cf_wN0_a2 : (X ^ 2) * G 0 wN0_a2 = (X + (-2 : PZ)) + ((-3 : PZ) * X + (2 : PZ)) * cs := by
  linear_combination ((-1 : PZ) * X) * eq_wN0_a + ((-3 : PZ) * X + (2 : PZ)) * cf_wN0_a + 0 * cs_eq

theorem cf_wN0_a3 : ((2 : PZ) * X ^ 3) * G 0 wN0_a3 = ((-2 : PZ) * X ^ 2 + (24 : PZ) * X + (-12 : PZ)) + ((14 : PZ) * X ^ 2 + (-36 : PZ) * X + (12 : PZ)) * cs := by
  linear_combination ((-1 : PZ) * X ^ 2) * eq_wN0_a2 + ((-13 : PZ) * X ^ 2) * cf_wN0_a + ((-9 : PZ) * X + (6 : PZ)) * cf_wN0_a2 + 0 * cs_eq

theorem cf_wN0_a4 : (X ^ 4) * G 0 wN0_a4 = (X ^ 3 + (-50 : PZ) * X ^ 2 + (84 : PZ) * X + (-24 : PZ)) + ((-15 : PZ) * X ^ 3 + (110 : PZ) * X ^ 2 + (-108 : PZ) * X + (24 : PZ)) * cs := by
  linear_combination ((-1 : PZ) * X ^ 3) * eq_wN0_a3 + ((-12 : PZ) * X ^ 3) * cf_wN0_a + ((-13 : PZ) * X ^ 2) * cf_wN0_a2 + ((-3 : PZ) * X + (2 : PZ)) * cf_wN0_a3 + 0 * cs_eq

theorem cf_wN0_d1 : (X + (-1 : PZ)) * G 0 wN0_d1 = ((1 : PZ)) + (X + (-1 : PZ)) * cs := by
  linear_combination ((-1 : PZ)) * eq_wN0_d1 + (X) * cf_wN0_one + ((-1 : PZ)) * cf_wN0_a + 0 * cs_eq

theorem cf_wN0_d1I2 : ((1 : PZ)) * G 0 wN0_d1I2 = ((-1 : PZ)) + ((-1 : PZ) * X + (1 : PZ)) * cs := by
  linear_combination ((1 : PZ)) * eq_wN0_d1I2 + (X) * cf_wN0_d1I1 + ((-1 : PZ) * X) * cf_wN0_one + ((1 : PZ)) * cf_wN0_a + 0 * cs_eq

theorem cf_wN0_d2 : (X ^ 2 + (-2 : PZ) * X + (1 : PZ)) * G 0 wN0_d2 = ((-1 : PZ) * X ^ 2 + X + (-1 : PZ)) + (X ^ 2 + (-2 : PZ) * X + (1 : PZ)) * cs := by
  linear_combination ((-1 : PZ) * X + (1 : PZ)) * eq_wN0_d2 + ((-1 : PZ) * X ^ 2 + X) * cf_wN0_I1 + (X ^ 2 + (-1 : PZ) * X) * cf_wN0_d1I1 + ((2 : PZ) * X ^ 2 + (-2 : PZ) * X) * cf_wN0_one + ((-1 : PZ) * X + (1 : PZ)) * cf_wN0_a + ((-1 : PZ) * X) * cf_wN0_d1 + 0 * cs_eq

theorem cf_wN0_d2I2 : (X + (-1 : PZ)) * G 0 wN0_d2I2 = (X) + (X ^ 2 + (-1 : PZ) * X) * cs := by
  linear_combination (X + (-1 : PZ)) * eq_wN0_d2I2 + ((-1 : PZ) * X ^ 2 + X) * cf_wN0_d1I1 + (X ^ 2 + (-1 : PZ) * X) * cf_wN0_d2I1 + (X) * cf_wN0_d1 + 0 * cs_eq

theorem cf_wN0_d3 : (X ^ 3 + (-3 : PZ) * X ^ 2 + (3 : PZ) * X + (-1 : PZ)) * G 0 wN0_d3 = ((-2 : PZ) * X ^ 3 + (5 : PZ) * X ^ 2 + (-3 : PZ) * X + (1 : PZ)) + ((-2 : PZ) * X ^ 4 + (6 : PZ) * X ^ 3 + (-7 : PZ) * X ^ 2 + (4 : PZ) * X + (-1 : PZ)) * cs := by
  linear_combination ((-1 : PZ) * X ^ 2 + (2 : PZ) * X + (-1 : PZ)) * eq_wN0_d3 + ((-2 : PZ) * X ^ 3 + (4 : PZ) * X ^ 2 + (-2 : PZ) * X) * cf_wN0_I1 + (X ^ 3 + (-2 : PZ) * X ^ 2 + X) * cf_wN0_d1I1 + (X ^ 3 + (-2 : PZ) * X ^ 2 + X) * cf_wN0_d2I1 + ((3 : PZ) * X ^ 3 + (-6 : PZ) * X ^ 2 + (3 : PZ) * X) * cf_wN0_one + ((-1 : PZ) * X ^ 3 + (2 : PZ) * X ^ 2 + (-1 : PZ) * X) * cf_wN0_I2 + ((-1 : PZ) * X ^ 2 + (2 : PZ) * X + (-1 : PZ)) * cf_wN0_a + ((-1 : PZ) * X ^ 2 + X) * cf_wN0_d1 + (X ^ 3 + (-2 : PZ) * X ^ 2 + X) * cf_wN0_d1I2 + ((-1 : PZ) * X) * cf_wN0_d2 + 0 * cs_eq

theorem cf_wC0_d1 : (X ^ 3) * G 0 wC0_d1 = ((-1 : PZ) * X ^ 2 + (3 : PZ) * X + (-1 : PZ)) + ((3 : PZ) * X ^ 2 + (-4 : PZ) * X + (1 : PZ)) * cs := by
  linear_combination (X ^ 3 * cs) * eq_wC0_d1 + (X ^ 3 * cs + (-1 : PZ) * X ^ 2 * cs + X ^ 2) * cf_wN0_one + ((-1 : PZ) * X ^ 2 * cs + X * cs + (-1 : PZ) * X) * cf_wN0_a + (X ^ 3 * cs * G 0 wN0_one + (-1 : PZ) * X ^ 3 * cs * G 0 wN0_a + (-1 : PZ) * X ^ 3 * G 0 wC0_d1 + X ^ 2 * G 0 wN0_one + (-1 : PZ) * X ^ 2 * G 0 wN0_a + (-1 : PZ) * X ^ 2 + (2 : PZ) * X + (-1 : PZ)) * cs_eq

theorem cf_wN0_d12 : (X ^ 2 + (-1 : PZ) * X) * G 0 wN0_d12 = ((-3 : PZ) * X + (2 : PZ)) + ((-1 : PZ) * X ^ 2 + (5 : PZ) * X + (-2 : PZ)) * cs := by
  linear_combination ((-1 : PZ) * X) * eq_wN0_d12 + ((-1 : PZ) * X ^ 2) * cf_wN0_one + ((2 : PZ) * X) * cf_wN0_a + ((-1 : PZ)) * cf_wN0_a2 + 0 * cs_eq

theorem cf_wN0_d12I2 : (X) * G 0 wN0_d12I2 = ((3 : PZ) * X + (-2 : PZ)) + (X ^ 2 + (-5 : PZ) * X + (2 : PZ)) * cs := by
  linear_combination (X) * eq_wN0_d12I2 + (X ^ 2) * cf_wN0_d12I1 + (X ^ 2) * cf_wN0_one + ((-2 : PZ) * X) * cf_wN0_a + ((1 : PZ)) * cf_wN0_a2 + 0 * cs_eq

theorem cf_wC0_d2 : (X ^ 5 + (-1 : PZ) * X ^ 4) * G 0 wC0_d2 = ((2 : PZ) * X ^ 4 + (-10 : PZ) * X ^ 3 + (12 : PZ) * X ^ 2 + (-6 : PZ) * X + (1 : PZ)) + ((-7 : PZ) * X ^ 4 + (18 : PZ) * X ^ 3 + (-17 : PZ) * X ^ 2 + (7 : PZ) * X + (-1 : PZ)) * cs := by
  linear_combination (X ^ 5 * cs + (-1 : PZ) * X ^ 4 * cs) * eq_wC0_d2 + ((-2 : PZ) * X ^ 4 * cs + X ^ 4 + (3 : PZ) * X ^ 3 * cs + (-2 : PZ) * X ^ 3 + (-1 : PZ) * X ^ 2 * cs + X ^ 2) * cf_wN0_I1 + (X ^ 5 * cs + (-2 : PZ) * X ^ 4 * cs + X ^ 4 + X ^ 3 * cs + (-1 : PZ) * X ^ 3) * cf_wN0_d1I1 + ((4 : PZ) * X ^ 4 * cs + (-2 : PZ) * X ^ 4 + (-6 : PZ) * X ^ 3 * cs + (4 : PZ) * X ^ 3 + (2 : PZ) * X ^ 2 * cs + (-2 : PZ) * X ^ 2) * cf_wN0_one + ((-2 : PZ) * X ^ 3 * cs + X ^ 3 + (3 : PZ) * X ^ 2 * cs + (-2 : PZ) * X ^ 2 + (-1 : PZ) * X * cs + X) * cf_wN0_a + ((-1 : PZ) * X ^ 4 * cs + X ^ 3 * cs + (-1 : PZ) * X ^ 3) * cf_wN0_d1 + ((2 : PZ) * X ^ 5 * cs ^ 2 * G 0 wN0_one + (-1 : PZ) * X ^ 5 * cs ^ 2 * G 0 wN0_I1 + (-1 : PZ) * X ^ 5 * cs ^ 2 * G 0 wN0_a + X ^ 5 * cs * G 0 wN0_d1I1 + (-1 : PZ) * X ^ 5 * cs * G 0 wN0_d1 + (-1 : PZ) * X ^ 5 * G 0 wC0_d2 + (-2 : PZ) * X ^ 4 * cs ^ 2 * G 0 wN0_one + X ^ 4 * cs ^ 2 * G 0 wN0_I1 + X ^ 4 * cs ^ 2 * G 0 wN0_a + (2 : PZ) * X ^ 4 * cs * G 0 wN0_one + (-1 : PZ) * X ^ 4 * cs * G 0 wN0_I1 + (-1 : PZ) * X ^ 4 * cs * G 0 wN0_d1I1 + (-1 : PZ) * X ^ 4 * cs * G 0 wN0_a + X ^ 4 * cs * G 0 wN0_d1 + (-2 : PZ) * X ^ 4 * G 0 wN0_one + X ^ 4 * G 0 wN0_I1 + X ^ 4 * G 0 wN0_d1I1 + X ^ 4 * G 0 wN0_a + (-1 : PZ) * X ^ 4 * G 0 wN0_d1 + X ^ 4 * G 0 wC0_d2 + X ^ 4 + (-2 : PZ) * X ^ 3 * cs * G 0 wN0_one + X ^ 3 * cs * G 0 wN0_I1 + X ^ 3 * cs * G 0 wN0_a + (4 : PZ) * X ^ 3 * G 0 wN0_one + (-2 : PZ) * X ^ 3 * G 0 wN0_I1 + (-1 : PZ) * X ^ 3 * G 0 wN0_d1I1 + (-2 : PZ) * X ^ 3 * G 0 wN0_a + X ^ 3 * G 0 wN0_d1 + (-6 : PZ) * X ^ 3 + (-2 : PZ) * X ^ 2 * G 0 wN0_one + X ^ 2 * G 0 wN0_I1 + X ^ 2 * G 0 wN0_a + (9 : PZ) * X ^ 2 + (-5 : PZ) * X + (1 : PZ)) * cs_eq

theorem cf_wC0_d22 : (X ^ 6 + (-1 : PZ) * X ^ 5) * G 0 wC0_d22 = ((-2 : PZ) * X ^ 5 + (24 : PZ) * X ^ 4 + (-48 : PZ) * X ^ 3 + (40 : PZ) * X ^ 2 + (-15 : PZ) * X + (2 : PZ)) + ((11 : PZ) * X ^ 5 + (-52 : PZ) * X ^ 4 + (77 : PZ) * X ^ 3 + (-53 : PZ) * X ^ 2 + (17 : PZ) * X + (-2 : PZ)) * cs := by
  linear_combination (X ^ 6 * cs + (-1 : PZ) * X ^ 5 * cs) * eq_wC0_d22 + ((2 : PZ) * X ^ 5 * cs + (-1 : PZ) * X ^ 5 + (-3 : PZ) * X ^ 4 * cs + (2 : PZ) * X ^ 4 + X ^ 3 * cs + (-1 : PZ) * X ^ 3) * cf_wN0_I1 + (X ^ 6 * cs + (-2 : PZ) * X ^ 5 * cs + X ^ 5 + X ^ 4 * cs + (-1 : PZ) * X ^ 4) * cf_wN0_d12I1 + ((-8 : PZ) * X ^ 5 * cs + (4 : PZ) * X ^ 5 + (12 : PZ) * X ^ 4 * cs + (-8 : PZ) * X ^ 4 + (-4 : PZ) * X ^ 3 * cs + (4 : PZ) * X ^ 3) * cf_wN0_one + ((8 : PZ) * X ^ 4 * cs + (-4 : PZ) * X ^ 4 + (-12 : PZ) * X ^ 3 * cs + (8 : PZ) * X ^ 3 + (4 : PZ) * X ^ 2 * cs + (-4 : PZ) * X ^ 2) * cf_wN0_a + ((-2 : PZ) * X ^ 3 * cs + X ^ 3 + (3 : PZ) * X ^ 2 * cs + (-2 : PZ) * X ^ 2 + (-1 : PZ) * X * cs + X) * cf_wN0_a2 + ((-1 : PZ) * X ^ 4 * cs + X ^ 3 * cs + (-1 : PZ) * X ^ 3) * cf_wN0_d12 + ((-4 : PZ) * X ^ 6 * cs ^ 2 * G 0 wN0_one + X ^ 6 * cs ^ 2 * G 0 wN0_I1 + (4 : PZ) * X ^ 6 * cs ^ 2 * G 0 wN0_a + (-1 : PZ) * X ^ 6 * cs ^ 2 * G 0 wN0_a2 + X ^ 6 * cs * G 0 wN0_d12I1 + (-1 : PZ) * X ^ 6 * cs * G 0 wN0_d12 + (-1 : PZ) * X ^ 6 * G 0 wC0_d22 + (4 : PZ) * X ^ 5 * cs ^ 2 * G 0 wN0_one + (-1 : PZ) * X ^ 5 * cs ^ 2 * G 0 wN0_I1 + (-4 : PZ) * X ^ 5 * cs ^ 2 * G 0 wN0_a + X ^ 5 * cs ^ 2 * G 0 wN0_a2 + (-4 : PZ) * X ^ 5 * cs * G 0 wN0_one + X ^ 5 * cs * G 0 wN0_I1 + (-1 : PZ) * X ^ 5 * cs * G 0 wN0_d12I1 + (4 : PZ) * X ^ 5 * cs * G 0 wN0_a + (-1 : PZ) * X ^ 5 * cs * G 0 wN0_a2 + X ^ 5 * cs * G 0 wN0_d12 + (4 : PZ) * X ^ 5 * G 0 wN0_one + (-1 : PZ) * X ^ 5 * G 0 wN0_I1 + X ^ 5 * G 0 wN0_d12I1 + (-4 : PZ) * X ^ 5 * G 0 wN0_a + X ^ 5 * G 0 wN0_a2 + (-1 : PZ) * X ^ 5 * G 0 wN0_d12 + X ^ 5 * G 0 wC0_d22 + (-1 : PZ) * X ^ 5 + (4 : PZ) * X ^ 4 * cs * G 0 wN0_one + (-1 : PZ) * X ^ 4 * cs * G 0 wN0_I1 + (-4 : PZ) * X ^ 4 * cs * G 0 wN0_a + X ^ 4 * cs * G 0 wN0_a2 + (-8 : PZ) * X ^ 4 * G 0 wN0_one + (2 : PZ) * X ^ 4 * G 0 wN0_I1 + (-1 : PZ) * X ^ 4 * G 0 wN0_d12I1 + (8 : PZ) * X ^ 4 * G 0 wN0_a + (-2 : PZ) * X ^ 4 * G 0 wN0_a2 + X ^ 4 * G 0 wN0_d12 + (14 : PZ) * X ^ 4 + (4 : PZ) * X ^ 3 * G 0 wN0_one + (-1 : PZ) * X ^ 3 * G 0 wN0_I1 + (-4 : PZ) * X ^ 3 * G 0 wN0_a + X ^ 3 * G 0 wN0_a2 + (-33 : PZ) * X ^ 3 + (31 : PZ) * X ^ 2 + (-13 : PZ) * X + (2 : PZ)) * cs_eq

theorem cf_wC0_d12 : (X ^ 4) * G 0 wC0_d12 = (X ^ 3 + (-9 : PZ) * X ^ 2 + (9 : PZ) * X + (-2 : PZ)) + ((-5 : PZ) * X ^ 3 + (16 : PZ) * X ^ 2 + (-11 : PZ) * X + (2 : PZ)) * cs := by
  linear_combination (X ^ 4 * cs) * eq_wC0_d12 + ((-1 : PZ) * X ^ 4 * cs + X ^ 3 * cs + (-1 : PZ) * X ^ 3) * cf_wN0_one + ((2 : PZ) * X ^ 3 * cs + (-2 : PZ) * X ^ 2 * cs + (2 : PZ) * X ^ 2) * cf_wN0_a + ((-1 : PZ) * X ^ 2 * cs + X * cs + (-1 : PZ) * X) * cf_wN0_a2 + ((-1 : PZ) * X ^ 4 * cs * G 0 wN0_one + (2 : PZ) * X ^ 4 * cs * G 0 wN0_a + (-1 : PZ) * X ^ 4 * cs * G 0 wN0_a2 + (-1 : PZ) * X ^ 4 * G 0 wC0_d12 + (-1 : PZ) * X ^ 3 * G 0 wN0_one + (2 : PZ) * X ^ 3 * G 0 wN0_a + (-1 : PZ) * X ^ 3 * G 0 wN0_a2 + X ^ 3 + (-6 : PZ) * X ^ 2 + (7 : PZ) * X + (-2 : PZ)) * cs_eq

theorem cf_wN0_ad1 : (X ^ 2 + (-2 : PZ) * X + (1 : PZ)) * G 0 wN0_ad1 = (X + (-2 : PZ)) + (X ^ 2 + (-3 : PZ) * X + (2 : PZ)) * cs := by
  linear_combination ((-1 : PZ) * X + (1 : PZ)) * eq_wN0_ad1 + ((2 : PZ) * X ^ 2 + (-2 : PZ) * X) * cf_wN0_one + ((-2 : PZ) * X + (2 : PZ)) * cf_wN0_a + ((-1 : PZ) * X) * cf_wN0_d1 + 0 * cs_eq

theorem cf_wN0_d13 : ((2 : PZ) * X ^ 3 + (-2 : PZ) * X ^ 2) * G 0 wN0_d13 = ((14 : PZ) * X ^ 2 + (-36 : PZ) * X + (12 : PZ)) + ((2 : PZ) * X ^ 3 + (-38 : PZ) * X ^ 2 + (48 : PZ) * X + (-12 : PZ)) * cs := by
  linear_combination ((-2 : PZ) * X ^ 2) * eq_wN0_d13 + ((2 : PZ) * X ^ 3) * cf_wN0_one + ((-6 : PZ) * X ^ 2) * cf_wN0_a + ((6 : PZ) * X) * cf_wN0_a2 + ((-1 : PZ)) * cf_wN0_a3 + 0 * cs_eq

theorem cf_wN2_d1I1 : ((12 : PZ)) * G 2 wN2_d1I1 = 0 + 0 * cs := by
  linear_combination ((6 : PZ)) * eq_wN2_d1I1 + ((3 : PZ) * X) * cf_wN1_d1I1 + ((12 : PZ) * X) * cf_wN0_d1d2I1 + (X) * cf_wN1_d12I1 + 0 * cs_eq

theorem cf_wN0_ad2 : (X ^ 3 + (-3 : PZ) * X ^ 2 + (3 : PZ) * X + (-1 : PZ)) * G 0 wN0_ad2 = ((-2 : PZ) * X ^ 3 + (6 : PZ) * X ^ 2 + (-6 : PZ) * X + (3 : PZ)) + ((3 : PZ) * X ^ 3 + (-9 : PZ) * X ^ 2 + (9 : PZ) * X + (-3 : PZ)) * cs := by
  linear_combination ((-1 : PZ) * X ^ 2 + (2 : PZ) * X + (-1 : PZ)) * eq_wN0_ad2 + ((-3 : PZ) * X ^ 3 + (6 : PZ) * X ^ 2 + (-3 : PZ) * X) * cf_wN0_I1 + ((2 : PZ) * X ^ 3 + (-4 : PZ) * X ^ 2 + (2 : PZ) * X) * cf_wN0_d1I1 + ((6 : PZ) * X ^ 3 + (-12 : PZ) * X ^ 2 + (6 : PZ) * X) * cf_wN0_one + ((-3 : PZ) * X ^ 2 + (6 : PZ) * X + (-3 : PZ)) * cf_wN0_a + ((-2 : PZ) * X ^ 2 + (2 : PZ) * X) * cf_wN0_d1 + ((-1 : PZ) * X) * cf_wN0_d2 + 0 * cs_eq

theorem cf_wN0_ad12 : (X ^ 3 + (-2 : PZ) * X ^ 2 + X) * G 0 wN0_ad12 = ((-3 : PZ) * X ^ 2 + (8 : PZ) * X + (-4 : PZ)) + ((-1 : PZ) * X ^ 3 + (7 : PZ) * X ^ 2 + (-12 : PZ) * X + (4 : PZ)) * cs := by
  linear_combination ((-1 : PZ) * X ^ 2 + X) * eq_wN0_ad12 + ((-2 : PZ) * X ^ 3 + (2 : PZ) * X ^ 2) * cf_wN0_one + ((4 : PZ) * X ^ 2 + (-4 : PZ) * X) * cf_wN0_a + ((-2 : PZ) * X + (2 : PZ)) * cf_wN0_a2 + ((-1 : PZ) * X) * cf_wN0_d12 + 0 * cs_eq

theorem cf_wC0_d1d2 : (X ^ 4 + (-2 : PZ) * X ^ 3 + X ^ 2) * G 0 wC0_d1d2 = ((-1 : PZ) * X ^ 2 + (3 : PZ) * X + (-1 : PZ)) + ((3 : PZ) * X ^ 2 + (-4 : PZ) * X + (1 : PZ)) * cs := by
  linear_combination (X ^ 4 * cs + (-2 : PZ) * X ^ 3 * cs + X ^ 2 * cs) * eq_wC0_d1d2 + (X ^ 3 * cs + (-2 : PZ) * X ^ 2 * cs + X ^ 2 + X * cs + (-1 : PZ) * X) * cf_wN0_d1 + ((-1 : PZ) * X ^ 2 * cs + X * cs + (-1 : PZ) * X) * cf_wN0_ad1 + ((-1 : PZ) * X ^ 4 * cs * G 0 wN0_ad1 + X ^ 4 * cs * G 0 wN0_d1 + (-1 : PZ) * X ^ 4 * G 0 wC0_d1d2 + (2 : PZ) * X ^ 3 * cs * G 0 wN0_ad1 + (-2 : PZ) * X ^ 3 * cs * G 0 wN0_d1 + (-1 : PZ) * X ^ 3 * G 0 wN0_ad1 + X ^ 3 * G 0 wN0_d1 + (2 : PZ) * X ^ 3 * G 0 wC0_d1d2 + (-1 : PZ) * X ^ 2 * cs * G 0 wN0_ad1 + X ^ 2 * cs * G 0 wN0_d1 + (2 : PZ) * X ^ 2 * G 0 wN0_ad1 + (-2 : PZ) * X ^ 2 * G 0 wN0_d1 + (-1 : PZ) * X ^ 2 * G 0 wC0_d1d2 + (-1 : PZ) * X ^ 2 + (-1 : PZ) * X * G 0 wN0_ad1 + X * G 0 wN0_d1 + (2 : PZ) * X + (-1 : PZ)) * cs_eq

theorem cf_wC0_d13 : ((2 : PZ) * X ^ 5) * G 0 wC0_d13 = ((-2 : PZ) * X ^ 4 + (54 : PZ) * X ^ 3 + (-122 : PZ) * X ^ 2 + (72 : PZ) * X + (-12 : PZ)) + ((18 : PZ) * X ^ 4 + (-128 : PZ) * X ^ 3 + (182 : PZ) * X ^ 2 + (-84 : PZ) * X + (12 : PZ)) * cs := by
  linear_combination ((2 : PZ) * X ^ 5 * cs) * eq_wC0_d13 + ((2 : PZ) * X ^ 5 * cs + (-2 : PZ) * X ^ 4 * cs + (2 : PZ) * X ^ 4) * cf_wN0_one + ((-6 : PZ) * X ^ 4 * cs + (6 : PZ) * X ^ 3 * cs + (-6 : PZ) * X ^ 3) * cf_wN0_a + ((6 : PZ) * X ^ 3 * cs + (-6 : PZ) * X ^ 2 * cs + (6 : PZ) * X ^ 2) * cf_wN0_a2 + ((-1 : PZ) * X ^ 2 * cs + X * cs + (-1 : PZ) * X) * cf_wN0_a3 + ((2 : PZ) * X ^ 5 * cs * G 0 wN0_one + (-6 : PZ) * X ^ 5 * cs * G 0 wN0_a + (6 : PZ) * X ^ 5 * cs * G 0 wN0_a2 + (-2 : PZ) * X ^ 5 * cs * G 0 wN0_a3 + (-2 : PZ) * X ^ 5 * G 0 wC0_d13 + (2 : PZ) * X ^ 4 * G 0 wN0_one + (-6 : PZ) * X ^ 4 * G 0 wN0_a + (6 : PZ) * X ^ 4 * G 0 wN0_a2 + (-2 : PZ) * X ^ 4 * G 0 wN0_a3 + (-2 : PZ) * X ^ 4 + (40 : PZ) * X ^ 3 + (-86 : PZ) * X ^ 2 + (60 : PZ) * X + (-12 : PZ)) * cs_eq

theorem cf_wN0_a2d1 : (X ^ 3 + (-3 : PZ) * X ^ 2 + (3 : PZ) * X + (-1 : PZ)) * G 0 wN0_a2d1 = (X ^ 2 + (-3 : PZ) * X + (4 : PZ)) + (X ^ 3 + (-4 : PZ) * X ^ 2 + (7 : PZ) * X + (-4 : PZ)) * cs := by
  linear_combination ((-1 : PZ) * X ^ 2 + (2 : PZ) * X + (-1 : PZ)) * eq_wN0_a2d1 + ((4 : PZ) * X ^ 3 + (-8 : PZ) * X ^ 2 + (4 : PZ) * X) * cf_wN0_one + ((-4 : PZ) * X ^ 2 + (8 : PZ) * X + (-4 : PZ)) * cf_wN0_a + ((-1 : PZ) * X ^ 2 + X) * cf_wN0_d1 + ((-2 : PZ) * X) * cf_wN0_ad1 + 0 * cs_eq

theorem cf_wC0_d14 : (X ^ 6) * G 0 wC0_d14 = (X ^ 5 + (-81 : PZ) * X ^ 4 + (369 : PZ) * X ^ 3 + (-434 : PZ) * X ^ 2 + (180 : PZ) * X + (-24 : PZ)) + ((-17 : PZ) * X ^ 5 + (256 : PZ) * X ^ 4 + (-671 : PZ) * X ^ 3 + (590 : PZ) * X ^ 2 + (-204 : PZ) * X + (24 : PZ)) * cs := by
  linear_combination (X ^ 6 * cs) * eq_wC0_d14 + ((-1 : PZ) * X ^ 6 * cs + X ^ 5 * cs + (-1 : PZ) * X ^ 5) * cf_wN0_one + ((4 : PZ) * X ^ 5 * cs + (-4 : PZ) * X ^ 4 * cs + (4 : PZ) * X ^ 4) * cf_wN0_a + ((-6 : PZ) * X ^ 4 * cs + (6 : PZ) * X ^ 3 * cs + (-6 : PZ) * X ^ 3) * cf_wN0_a2 + ((2 : PZ) * X ^ 3 * cs + (-2 : PZ) * X ^ 2 * cs + (2 : PZ) * X ^ 2) * cf_wN0_a3 + ((-1 : PZ) * X ^ 2 * cs + X * cs + (-1 : PZ) * X) * cf_wN0_a4 + ((-1 : PZ) * X ^ 6 * cs * G 0 wN0_one + (4 : PZ) * X ^ 6 * cs * G 0 wN0_a + (-6 : PZ) * X ^ 6 * cs * G 0 wN0_a2 + (4 : PZ) * X ^ 6 * cs * G 0 wN0_a3 + (-1 : PZ) * X ^ 6 * cs * G 0 wN0_a4 + (-1 : PZ) * X ^ 6 * G 0 wC0_d14 + (-1 : PZ) * X ^ 5 * G 0 wN0_one + (4 : PZ) * X ^ 5 * G 0 wN0_a + (-6 : PZ) * X ^ 5 * G 0 wN0_a2 + (4 : PZ) * X ^ 5 * G 0 wN0_a3 + (-1 : PZ) * X ^ 5 * G 0 wN0_a4 + X ^ 5 + (-66 : PZ) * X ^ 4 + (259 : PZ) * X ^ 3 + (-326 : PZ) * X ^ 2 + (156 : PZ) * X + (-24 : PZ)) * cs_eq

theorem cf_wC0_d3 : (X ^ 7 + (-2 : PZ) * X ^ 6 + X ^ 5) * G 0 wC0_d3 = ((4 : PZ) * X ^ 6 + X ^ 5 + (-27 : PZ) * X ^ 4 + (45 : PZ) * X ^ 3 + (-30 : PZ) * X ^ 2 + (9 : PZ) * X + (-1 : PZ)) + ((2 : PZ) * X ^ 7 + (-6 : PZ) * X ^ 6 + (-12 : PZ) * X ^ 5 + (55 : PZ) * X ^ 4 + (-68 : PZ) * X ^ 3 + (38 : PZ) * X ^ 2 + (-10 : PZ) * X + (1 : PZ)) * cs := by
  linear_combination (X ^ 7 * cs + (-2 : PZ) * X ^ 6 * cs + X ^ 5 * cs) * eq_wC0_d3 + ((2 : PZ) * X ^ 6 * cs + (-10 : PZ) * X ^ 5 * cs + (4 : PZ) * X ^ 5 + (16 : PZ) * X ^ 4 * cs + (-10 : PZ) * X ^ 4 + (-10 : PZ) * X ^ 3 * cs + (8 : PZ) * X ^ 3 + (2 : PZ) * X ^ 2 * cs + (-2 : PZ) * X ^ 2) * cf_wN0_I1 + ((2 : PZ) * X ^ 6 * cs + (-1 : PZ) * X ^ 6 + (-5 : PZ) * X ^ 5 * cs + (3 : PZ) * X ^ 5 + (4 : PZ) * X ^ 4 * cs + (-3 : PZ) * X ^ 4 + (-1 : PZ) * X ^ 3 * cs + X ^ 3) * cf_wN0_d1I1 + (X ^ 7 * cs + (-3 : PZ) * X ^ 6 * cs + X ^ 6 + (3 : PZ) * X ^ 5 * cs + (-2 : PZ) * X ^ 5 + (-1 : PZ) * X ^ 4 * cs + X ^ 4) * cf_wN0_d2I1 + ((-3 : PZ) * X ^ 6 * cs + (15 : PZ) * X ^ 5 * cs + (-6 : PZ) * X ^ 5 + (-24 : PZ) * X ^ 4 * cs + (15 : PZ) * X ^ 4 + (15 : PZ) * X ^ 3 * cs + (-12 : PZ) * X ^ 3 + (-3 : PZ) * X ^ 2 * cs + (3 : PZ) * X ^ 2) * cf_wN0_one + (X ^ 6 * cs + (-5 : PZ) * X ^ 5 * cs + (2 : PZ) * X ^ 5 + (8 : PZ) * X ^ 4 * cs + (-5 : PZ) * X ^ 4 + (-5 : PZ) * X ^ 3 * cs + (4 : PZ) * X ^ 3 + X ^ 2 * cs + (-1 : PZ) * X ^ 2) * cf_wN0_I2 + (X ^ 5 * cs + (-5 : PZ) * X ^ 4 * cs + (2 : PZ) * X ^ 4 + (8 : PZ) * X ^ 3 * cs + (-5 : PZ) * X ^ 3 + (-5 : PZ) * X ^ 2 * cs + (4 : PZ) * X ^ 2 + X * cs + (-1 : PZ) * X) * cf_wN0_a + ((-2 : PZ) * X ^ 5 * cs + X ^ 5 + (3 : PZ) * X ^ 4 * cs + (-2 : PZ) * X ^ 4 + (-1 : PZ) * X ^ 3 * cs + X ^ 3) * cf_wN0_d1 + ((2 : PZ) * X ^ 6 * cs + (-1 : PZ) * X ^ 6 + (-5 : PZ) * X ^ 5 * cs + (3 : PZ) * X ^ 5 + (4 : PZ) * X ^ 4 * cs + (-3 : PZ) * X ^ 4 + (-1 : PZ) * X ^ 3 * cs + X ^ 3) * cf_wN0_d1I2 + ((-1 : PZ) * X ^ 5 * cs + X ^ 4 * cs + (-1 : PZ) * X ^ 4) * cf_wN0_d2 + ((3 : PZ) * X ^ 7 * cs ^ 3 * G 0 wN0_one + (-2 : PZ) * X ^ 7 * cs ^ 3 * G 0 wN0_I1 + (-1 : PZ) * X ^ 7 * cs ^ 3 * G 0 wN0_I2 + (-1 : PZ) * X ^ 7 * cs ^ 3 * G 0 wN0_a + X ^ 7 * cs ^ 2 * G 0 wN0_d1I1 + X ^ 7 * cs ^ 2 * G 0 wN0_d1I2 + (-1 : PZ) * X ^ 7 * cs ^ 2 * G 0 wN0_d1 + X ^ 7 * cs * G 0 wN0_d2I1 + (-1 : PZ) * X ^ 7 * cs * G 0 wN0_d2 + (-1 : PZ) * X ^ 7 * G 0 wC0_d3 + (-6 : PZ) * X ^ 6 * cs ^ 3 * G 0 wN0_one + (4 : PZ) * X ^ 6 * cs ^ 3 * G 0 wN0_I1 + (2 : PZ) * X ^ 6 * cs ^ 3 * G 0 wN0_I2 + (2 : PZ) * X ^ 6 * cs ^ 3 * G 0 wN0_a + (3 : PZ) * X ^ 6 * cs ^ 2 * G 0 wN0_one + (-2 : PZ) * X ^ 6 * cs ^ 2 * G 0 wN0_I1 + (-2 : PZ) * X ^ 6 * cs ^ 2 * G 0 wN0_d1I1 + (-1 : PZ) * X ^ 6 * cs ^ 2 * G 0 wN0_I2 + (-2 : PZ) * X ^ 6 * cs ^ 2 * G 0 wN0_d1I2 + (-1 : PZ) * X ^ 6 * cs ^ 2 * G 0 wN0_a + (2 : PZ) * X ^ 6 * cs ^ 2 * G 0 wN0_d1 + (-3 : PZ) * X ^ 6 * cs * G 0 wN0_one + (2 : PZ) * X ^ 6 * cs * G 0 wN0_I1 + X ^ 6 * cs * G 0 wN0_d1I1 + (-2 : PZ) * X ^ 6 * cs * G 0 wN0_d2I1 + X ^ 6 * cs * G 0 wN0_I2 + X ^ 6 * cs * G 0 wN0_d1I2 + X ^ 6 * cs * G 0 wN0_a + (-1 : PZ) * X ^ 6 * cs * G 0 wN0_d1 + (2 : PZ) * X ^ 6 * cs * G 0 wN0_d2 + (-1 : PZ) * X ^ 6 * G 0 wN0_d1I1 + X ^ 6 * G 0 wN0_d2I1 + (-1 : PZ) * X ^ 6 * G 0 wN0_d1I2 + X ^ 6 * G 0 wN0_d1 + (-1 : PZ) * X ^ 6 * G 0 wN0_d2 + (2 : PZ) * X ^ 6 * G 0 wC0_d3 + (2 : PZ) * X ^ 6 + (3 : PZ) * X ^ 5 * cs ^ 3 * G 0 wN0_one + (-2 : PZ) * X ^ 5 * cs ^ 3 * G 0 wN0_I1 + (-1 : PZ) * X ^ 5 * cs ^ 3 * G 0 wN0_I2 + (-1 : PZ) * X ^ 5 * cs ^ 3 * G 0 wN0_a + (-6 : PZ) * X ^ 5 * cs ^ 2 * G 0 wN0_one + (4 : PZ) * X ^ 5 * cs ^ 2 * G 0 wN0_I1 + X ^ 5 * cs ^ 2 * G 0 wN0_d1I1 + (2 : PZ) * X ^ 5 * cs ^ 2 * G 0 wN0_I2 + X ^ 5 * cs ^ 2 * G 0 wN0_d1I2 + (2 : PZ) * X ^ 5 * cs ^ 2 * G 0 wN0_a + (-1 : PZ) * X ^ 5 * cs ^ 2 * G 0 wN0_d1 + (9 : PZ) * X ^ 5 * cs * G 0 wN0_one + (-6 : PZ) * X ^ 5 * cs * G 0 wN0_I1 + (-2 : PZ) * X ^ 5 * cs * G 0 wN0_d1I1 + X ^ 5 * cs * G 0 wN0_d2I1 + (-3 : PZ) * X ^ 5 * cs * G 0 wN0_I2 + (-2 : PZ) * X ^ 5 * cs * G 0 wN0_d1I2 + (-3 : PZ) * X ^ 5 * cs * G 0 wN0_a + (2 : PZ) * X ^ 5 * cs * G 0 wN0_d1 + (-1 : PZ) * X ^ 5 * cs * G 0 wN0_d2 + (-6 : PZ) * X ^ 5 * G 0 wN0_one + (4 : PZ) * X ^ 5 * G 0 wN0_I1 + (3 : PZ) * X ^ 5 * G 0 wN0_d1I1 + (-2 : PZ) * X ^ 5 * G 0 wN0_d2I1 + (2 : PZ) * X ^ 5 * G 0 wN0_I2 + (3 : PZ) * X ^ 5 * G 0 wN0_d1I2 + (2 : PZ) * X ^ 5 * G 0 wN0_a + (-3 : PZ) * X ^ 5 * G 0 wN0_d1 + (2 : PZ) * X ^ 5 * G 0 wN0_d2 + (-1 : PZ) * X ^ 5 * G 0 wC0_d3 + (3 : PZ) * X ^ 4 * cs ^ 2 * G 0 wN0_one + (-2 : PZ) * X ^ 4 * cs ^ 2 * G 0 wN0_I1 + (-1 : PZ) * X ^ 4 * cs ^ 2 * G 0 wN0_I2 + (-1 : PZ) * X ^ 4 * cs ^ 2 * G 0 wN0_a + (-9 : PZ) * X ^ 4 * cs * G 0 wN0_one + (6 : PZ) * X ^ 4 * cs * G 0 wN0_I1 + X ^ 4 * cs * G 0 wN0_d1I1 + (3 : PZ) * X ^ 4 * cs * G 0 wN0_I2 + X ^ 4 * cs * G 0 wN0_d1I2 + (3 : PZ) * X ^ 4 * cs * G 0 wN0_a + (-1 : PZ) * X ^ 4 * cs * G 0 wN0_d1 + (15 : PZ) * X ^ 4 * G 0 wN0_one + (-10 : PZ) * X ^ 4 * G 0 wN0_I1 + (-3 : PZ) * X ^ 4 * G 0 wN0_d1I1 + X ^ 4 * G 0 wN0_d2I1 + (-5 : PZ) * X ^ 4 * G 0 wN0_I2 + (-3 : PZ) * X ^ 4 * G 0 wN0_d1I2 + (-5 : PZ) * X ^ 4 * G 0 wN0_a + (3 : PZ) * X ^ 4 * G 0 wN0_d1 + (-1 : PZ) * X ^ 4 * G 0 wN0_d2 + (-17 : PZ) * X ^ 4 + (3 : PZ) * X ^ 3 * cs * G 0 wN0_one + (-2 : PZ) * X ^ 3 * cs * G 0 wN0_I1 + (-1 : PZ) * X ^ 3 * cs * G 0 wN0_I2 + (-1 : PZ) * X ^ 3 * cs * G 0 wN0_a + (-12 : PZ) * X ^ 3 * G 0 wN0_one + (8 : PZ) * X ^ 3 * G 0 wN0_I1 + X ^ 3 * G 0 wN0_d1I1 + (4 : PZ) * X ^ 3 * G 0 wN0_I2 + X ^ 3 * G 0 wN0_d1I2 + (4 : PZ) * X ^ 3 * G 0 wN0_a + (-1 : PZ) * X ^ 3 * G 0 wN0_d1 + (32 : PZ) * X ^ 3 + (3 : PZ) * X ^ 2 * G 0 wN0_one + (-2 : PZ) * X ^ 2 * G 0 wN0_I1 + (-1 : PZ) * X ^ 2 * G 0 wN0_I2 + (-1 : PZ) * X ^ 2 * G 0 wN0_a + (-24 : PZ) * X ^ 2 + (8 : PZ) * X + (-1 : PZ)) * cs_eq

theorem cf_wN1_one : (X ^ 2) * G 1 wN1_one = ((-1 : PZ) * X ^ 2 + (3 : PZ) * X + (-1 : PZ)) + ((3 : PZ) * X ^ 2 + (-4 : PZ) * X + (1 : PZ)) * cs := by
  linear_combination (X ^ 2) * eq_wC1_one + (1 : PZ) * (X ^ 2) * zs_1 + ((1 : PZ)) * cf_wC0_d1 + 0 * cs_eq

theorem cf_wN0_d1I3 : ((1 : PZ)) * G 0 wN0_d1I3 = ((-1 : PZ) * X) + ((-1 : PZ) * X ^ 2 + X) * cs := by
  linear_combination ((1 : PZ)) * eq_wN0_d1I3 + (X) * cf_wN0_d1I2 + 0 * cs_eq

theorem cf_wN1_I2 : (X) * G 1 wN1_I2 = ((-2 : PZ) * X ^ 2 + (3 : PZ) * X + (-1 : PZ)) + ((-1 : PZ) * X ^ 3 + (4 : PZ) * X ^ 2 + (-4 : PZ) * X + (1 : PZ)) * cs := by
  linear_combination (X) * eq_wN1_I2 + (X ^ 2) * cf_wN0_d1I2 + ((1 : PZ)) * cf_wN1_one + 0 * cs_eq

theorem cf_wN0_d1d2 : (X ^ 3 + (-3 : PZ) * X ^ 2 + (3 : PZ) * X + (-1 : PZ)) * G 0 wN0_d1d2 = (X) + (X ^ 2 + (-1 : PZ) * X) * cs := by
  linear_combination ((-1 : PZ) * X ^ 2 + (2 : PZ) * X + (-1 : PZ)) * eq_wN0_d1d2 + (X ^ 2 + (-1 : PZ) * X) * cf_wN0_d1 + ((-1 : PZ) * X) * cf_wN0_ad1 + 0 * cs_eq

theorem cf_wC0_d1d3 : (X ^ 5 + (-3 : PZ) * X ^ 4 + (3 : PZ) * X ^ 3 + (-1 : PZ) * X ^ 2) * G 0 wC0_d1d3 = ((3 : PZ) * X ^ 4 + (-12 : PZ) * X ^ 3 + (16 : PZ) * X ^ 2 + (-10 : PZ) * X + (2 : PZ)) + (X ^ 5 + (-9 : PZ) * X ^ 4 + (22 : PZ) * X ^ 3 + (-24 : PZ) * X ^ 2 + (12 : PZ) * X + (-2 : PZ)) * cs := by
  linear_combination (X ^ 5 * cs + (-3 : PZ) * X ^ 4 * cs + (3 : PZ) * X ^ 3 * cs + (-1 : PZ) * X ^ 2 * cs) * eq_wC0_d1d3 + (X ^ 3 * cs + (-2 : PZ) * X ^ 2 * cs + X ^ 2 + X * cs + (-1 : PZ) * X) * cf_wN0_d2 + ((-1 : PZ) * X ^ 2 * cs + X * cs + (-1 : PZ) * X) * cf_wN0_ad2 + ((-1 : PZ) * X ^ 5 * cs * G 0 wN0_ad2 + X ^ 5 * cs * G 0 wN0_d2 + (-1 : PZ) * X ^ 5 * G 0 wC0_d1d3 + (3 : PZ) * X ^ 4 * cs * G 0 wN0_ad2 + (-3 : PZ) * X ^ 4 * cs * G 0 wN0_d2 + (-1 : PZ) * X ^ 4 * G 0 wN0_ad2 + X ^ 4 * G 0 wN0_d2 + (3 : PZ) * X ^ 4 * G 0 wC0_d1d3 + (2 : PZ) * X ^ 4 + (-3 : PZ) * X ^ 3 * cs * G 0 wN0_ad2 + (3 : PZ) * X ^ 3 * cs * G 0 wN0_d2 + (3 : PZ) * X ^ 3 * G 0 wN0_ad2 + (-3 : PZ) * X ^ 3 * G 0 wN0_d2 + (-3 : PZ) * X ^ 3 * G 0 wC0_d1d3 + (-8 : PZ) * X ^ 3 + X ^ 2 * cs * G 0 wN0_ad2 + (-1 : PZ) * X ^ 2 * cs * G 0 wN0_d2 + (-3 : PZ) * X ^ 2 * G 0 wN0_ad2 + (3 : PZ) * X ^ 2 * G 0 wN0_d2 + X ^ 2 * G 0 wC0_d1d3 + (12 : PZ) * X ^ 2 + X * G 0 wN0_ad2 + (-1 : PZ) * X * G 0 wN0_d2 + (-8 : PZ) * X + (2 : PZ)) * cs_eq

theorem cf_wC0_d12d2 : (X ^ 5 + (-3 : PZ) * X ^ 4 + (3 : PZ) * X ^ 3 + (-1 : PZ) * X ^ 2) * G 0 wC0_d12d2 = (X ^ 3 + (-2 : PZ) * X ^ 2 + (-2 : PZ) * X + (1 : PZ)) + ((-3 : PZ) * X ^ 3 + X ^ 2 + (3 : PZ) * X + (-1 : PZ)) * cs := by
  linear_combination (X ^ 5 * cs + (-3 : PZ) * X ^ 4 * cs + (3 : PZ) * X ^ 3 * cs + (-1 : PZ) * X ^ 2 * cs) * eq_wC0_d12d2 + ((-1 : PZ) * X ^ 4 * cs + (3 : PZ) * X ^ 3 * cs + (-1 : PZ) * X ^ 3 + (-3 : PZ) * X ^ 2 * cs + (2 : PZ) * X ^ 2 + X * cs + (-1 : PZ) * X) * cf_wN0_d1 + ((2 : PZ) * X ^ 3 * cs + (-4 : PZ) * X ^ 2 * cs + (2 : PZ) * X ^ 2 + (2 : PZ) * X * cs + (-2 : PZ) * X) * cf_wN0_ad1 + ((-1 : PZ) * X ^ 2 * cs + X * cs + (-1 : PZ) * X) * cf_wN0_a2d1 + ((-1 : PZ) * X ^ 5 * cs * G 0 wN0_a2d1 + (2 : PZ) * X ^ 5 * cs * G 0 wN0_ad1 + (-1 : PZ) * X ^ 5 * cs * G 0 wN0_d1 + (-1 : PZ) * X ^ 5 * G 0 wC0_d12d2 + (3 : PZ) * X ^ 4 * cs * G 0 wN0_a2d1 + (-6 : PZ) * X ^ 4 * cs * G 0 wN0_ad1 + (3 : PZ) * X ^ 4 * cs * G 0 wN0_d1 + (-1 : PZ) * X ^ 4 * G 0 wN0_a2d1 + (2 : PZ) * X ^ 4 * G 0 wN0_ad1 + (-1 : PZ) * X ^ 4 * G 0 wN0_d1 + (3 : PZ) * X ^ 4 * G 0 wC0_d12d2 + (-3 : PZ) * X ^ 3 * cs * G 0 wN0_a2d1 + (6 : PZ) * X ^ 3 * cs * G 0 wN0_ad1 + (-3 : PZ) * X ^ 3 * cs * G 0 wN0_d1 + (3 : PZ) * X ^ 3 * G 0 wN0_a2d1 + (-6 : PZ) * X ^ 3 * G 0 wN0_ad1 + (3 : PZ) * X ^ 3 * G 0 wN0_d1 + (-3 : PZ) * X ^ 3 * G 0 wC0_d12d2 + X ^ 3 + X ^ 2 * cs * G 0 wN0_a2d1 + (-2 : PZ) * X ^ 2 * cs * G 0 wN0_ad1 + X ^ 2 * cs * G 0 wN0_d1 + (-3 : PZ) * X ^ 2 * G 0 wN0_a2d1 + (6 : PZ) * X ^ 2 * G 0 wN0_ad1 + (-3 : PZ) * X ^ 2 * G 0 wN0_d1 + X ^ 2 * G 0 wC0_d12d2 + (-1 : PZ) * X ^ 2 + X * G 0 wN0_a2d1 + (-2 : PZ) * X * G 0 wN0_ad1 + X * G 0 wN0_d1 + (-1 : PZ) * X + (1 : PZ)) * cs_eq

theorem cf_wN1_a : (X ^ 4 + (-1 : PZ) * X ^ 3) * G 1 wN1_a = ((-2 : PZ) * X ^ 3 + (4 : PZ) * X ^ 2 + (-4 : PZ) * X + (1 : PZ)) + ((-1 : PZ) * X ^ 4 + (4 : PZ) * X ^ 3 + (-7 : PZ) * X ^ 2 + (5 : PZ) * X + (-1 : PZ)) * cs := by
  linear_combination ((-1 : PZ) * X ^ 3 + X ^ 2) * eq_wN1_one + ((-1 : PZ) * X ^ 3) * cf_wN0_d1 + (X + (-1 : PZ)) * cf_wN1_one + 0 * cs_eq

theorem cf_wN1_a2 : (X ^ 6 + (-2 : PZ) * X ^ 5 + X ^ 4) * G 1 wN1_a2 = ((4 : PZ) * X ^ 5 + (-18 : PZ) * X ^ 4 + (36 : PZ) * X ^ 3 + (-31 : PZ) * X ^ 2 + (13 : PZ) * X + (-2 : PZ)) + (X ^ 6 + (-11 : PZ) * X ^ 5 + (39 : PZ) * X ^ 4 + (-58 : PZ) * X ^ 3 + (42 : PZ) * X ^ 2 + (-15 : PZ) * X + (2 : PZ)) * cs := by
  linear_combination ((-1 : PZ) * X ^ 5 + (2 : PZ) * X ^ 4 + (-1 : PZ) * X ^ 3) * eq_wN1_a + ((-2 : PZ) * X ^ 4) * cf_wN0_ad1 + ((-3 : PZ) * X ^ 2 + (5 : PZ) * X + (-2 : PZ)) * cf_wN1_a + 0 * cs_eq

theorem cf_wN1_a3 : ((2 : PZ) * X ^ 8 + (-6 : PZ) * X ^ 7 + (6 : PZ) * X ^ 6 + (-2 : PZ) * X ^ 5) * G 1 wN1_a3 = ((-16 : PZ) * X ^ 7 + (136 : PZ) * X ^ 6 + (-460 : PZ) * X ^ 5 + (758 : PZ) * X ^ 4 + (-720 : PZ) * X ^ 3 + (386 : PZ) * X ^ 2 + (-108 : PZ) * X + (12 : PZ)) + ((-2 : PZ) * X ^ 8 + (60 : PZ) * X ^ 7 + (-356 : PZ) * X ^ 6 + (898 : PZ) * X ^ 5 + (-1248 : PZ) * X ^ 4 + (1022 : PZ) * X ^ 3 + (-482 : PZ) * X ^ 2 + (120 : PZ) * X + (-12 : PZ)) * cs := by
  linear_combination ((-1 : PZ) * X ^ 7 + (3 : PZ) * X ^ 6 + (-3 : PZ) * X ^ 5 + X ^ 4) * eq_wN1_a2 + ((-6 : PZ) * X ^ 5) * cf_wN0_a2d1 + ((-13 : PZ) * X ^ 4 + (26 : PZ) * X ^ 3 + (-13 : PZ) * X ^ 2) * cf_wN1_a + ((-9 : PZ) * X ^ 2 + (15 : PZ) * X + (-6 : PZ)) * cf_wN1_a2 + 0 * cs_eq

theorem cf_wC0_d4 : (X ^ 9 + (-3 : PZ) * X ^ 8 + (3 : PZ) * X ^ 7 + (-1 : PZ) * X ^ 6) * G 0 wC0_d4 = ((-3 : PZ) * X ^ 9 + (15 : PZ) * X ^ 8 + (-39 : PZ) * X ^ 7 + (91 : PZ) * X ^ 6 + (-174 : PZ) * X ^ 5 + (208 : PZ) * X ^ 4 + (-146 : PZ) * X ^ 3 + (58 : PZ) * X ^ 2 + (-12 : PZ) * X + (1 : PZ)) + ((9 : PZ) * X ^ 9 + (-34 : PZ) * X ^ 8 + (82 : PZ) * X ^ 7 + (-185 : PZ) * X ^ 6 + (306 : PZ) * X ^ 5 + (-315 : PZ) * X ^ 4 + (194 : PZ) * X ^ 3 + (-69 : PZ) * X ^ 2 + (13 : PZ) * X + (-1 : PZ)) * cs := by
  linear_combination (X ^ 9 * cs + (-3 : PZ) * X ^ 8 * cs + (3 : PZ) * X ^ 7 * cs + (-1 : PZ) * X ^ 6 * cs) * eq_wC0_d4 + ((9 : PZ) * X ^ 7 * cs + (-3 : PZ) * X ^ 7 + (-39 : PZ) * X ^ 6 * cs + (18 : PZ) * X ^ 6 + (66 : PZ) * X ^ 5 * cs + (-39 : PZ) * X ^ 5 + (-54 : PZ) * X ^ 4 * cs + (39 : PZ) * X ^ 4 + (21 : PZ) * X ^ 3 * cs + (-18 : PZ) * X ^ 3 + (-3 : PZ) * X ^ 2 * cs + (3 : PZ) * X ^ 2) * cf_wN0_I1 + ((-1 : PZ) * X ^ 8 * cs + (6 : PZ) * X ^ 7 * cs + (-2 : PZ) * X ^ 7 + (-13 : PZ) * X ^ 6 * cs + (7 : PZ) * X ^ 6 + (13 : PZ) * X ^ 5 * cs + (-9 : PZ) * X ^ 5 + (-6 : PZ) * X ^ 4 * cs + (5 : PZ) * X ^ 4 + X ^ 3 * cs + (-1 : PZ) * X ^ 3) * cf_wN0_d1I1 + ((2 : PZ) * X ^ 8 * cs + (-1 : PZ) * X ^ 8 + (-7 : PZ) * X ^ 7 * cs + (4 : PZ) * X ^ 7 + (9 : PZ) * X ^ 6 * cs + (-6 : PZ) * X ^ 6 + (-5 : PZ) * X ^ 5 * cs + (4 : PZ) * X ^ 5 + X ^ 4 * cs + (-1 : PZ) * X ^ 4) * cf_wN0_d2I1 + (X ^ 9 * cs + (-4 : PZ) * X ^ 8 * cs + X ^ 8 + (6 : PZ) * X ^ 7 * cs + (-3 : PZ) * X ^ 7 + (-4 : PZ) * X ^ 6 * cs + (3 : PZ) * X ^ 6 + X ^ 5 * cs + (-1 : PZ) * X ^ 5) * cf_wN0_d3I1 + ((-12 : PZ) * X ^ 7 * cs + (4 : PZ) * X ^ 7 + (52 : PZ) * X ^ 6 * cs + (-24 : PZ) * X ^ 6 + (-88 : PZ) * X ^ 5 * cs + (52 : PZ) * X ^ 5 + (72 : PZ) * X ^ 4 * cs + (-52 : PZ) * X ^ 4 + (-28 : PZ) * X ^ 3 * cs + (24 : PZ) * X ^ 3 + (4 : PZ) * X ^ 2 * cs + (-4 : PZ) * X ^ 2) * cf_wN0_one + ((3 : PZ) * X ^ 7 * cs + (-1 : PZ) * X ^ 7 + (-13 : PZ) * X ^ 6 * cs + (6 : PZ) * X ^ 6 + (22 : PZ) * X ^ 5 * cs + (-13 : PZ) * X ^ 5 + (-18 : PZ) * X ^ 4 * cs + (13 : PZ) * X ^ 4 + (7 : PZ) * X ^ 3 * cs + (-6 : PZ) * X ^ 3 + (-1 : PZ) * X ^ 2 * cs + X ^ 2) * cf_wN0_I3 + ((6 : PZ) * X ^ 7 * cs + (-2 : PZ) * X ^ 7 + (-26 : PZ) * X ^ 6 * cs + (12 : PZ) * X ^ 6 + (44 : PZ) * X ^ 5 * cs + (-26 : PZ) * X ^ 5 + (-36 : PZ) * X ^ 4 * cs + (26 : PZ) * X ^ 4 + (14 : PZ) * X ^ 3 * cs + (-12 : PZ) * X ^ 3 + (-2 : PZ) * X ^ 2 * cs + (2 : PZ) * X ^ 2) * cf_wN0_I2 + ((3 : PZ) * X ^ 6 * cs + (-1 : PZ) * X ^ 6 + (-13 : PZ) * X ^ 5 * cs + (6 : PZ) * X ^ 5 + (22 : PZ) * X ^ 4 * cs + (-13 : PZ) * X ^ 4 + (-18 : PZ) * X ^ 3 * cs + (13 : PZ) * X ^ 3 + (7 : PZ) * X ^ 2 * cs + (-6 : PZ) * X ^ 2 + (-1 : PZ) * X * cs + X) * cf_wN0_a + (X ^ 7 * cs + (-5 : PZ) * X ^ 6 * cs + (2 : PZ) * X ^ 6 + (8 : PZ) * X ^ 5 * cs + (-5 : PZ) * X ^ 5 + (-5 : PZ) * X ^ 4 * cs + (4 : PZ) * X ^ 4 + X ^ 3 * cs + (-1 : PZ) * X ^ 3) * cf_wN0_d1 + ((-1 : PZ) * X ^ 8 * cs + (6 : PZ) * X ^ 7 * cs + (-2 : PZ) * X ^ 7 + (-13 : PZ) * X ^ 6 * cs + (7 : PZ) * X ^ 6 + (13 : PZ) * X ^ 5 * cs + (-9 : PZ) * X ^ 5 + (-6 : PZ) * X ^ 4 * cs + (5 : PZ) * X ^ 4 + X ^ 3 * cs + (-1 : PZ) * X ^ 3) * cf_wN0_d1I2 + ((-2 : PZ) * X ^ 6 * cs + X ^ 6 + (3 : PZ) * X ^ 5 * cs + (-2 : PZ) * X ^ 5 + (-1 : PZ) * X ^ 4 * cs + X ^ 4) * cf_wN0_d2 + ((2 : PZ) * X ^ 7 * cs + (-1 : PZ) * X ^ 7 + (-5 : PZ) * X ^ 6 * cs + (3 : PZ) * X ^ 6 + (4 : PZ) * X ^ 5 * cs + (-3 : PZ) * X ^ 5 + (-1 : PZ) * X ^ 4 * cs + X ^ 4) * cf_wN0_d2I2 + ((-1 : PZ) * X ^ 6 * cs + X ^ 5 * cs + (-1 : PZ) * X ^ 5) * cf_wN0_d3 + ((-1 : PZ) * X ^ 8 * cs + (6 : PZ) * X ^ 7 * cs + (-2 : PZ) * X ^ 7 + (-13 : PZ) * X ^ 6 * cs + (7 : PZ) * X ^ 6 + (13 : PZ) * X ^ 5 * cs + (-9 : PZ) * X ^ 5 + (-6 : PZ) * X ^ 4 * cs + (5 : PZ) * X ^ 4 + X ^ 3 * cs + (-1 : PZ) * X ^ 3) * cf_wN0_d1I3 + ((4 : PZ) * X ^ 9 * cs ^ 4 * G 0 wN0_one + (-3 : PZ) * X ^ 9 * cs ^ 4 * G 0 wN0_I1 + (-2 : PZ) * X ^ 9 * cs ^ 4 * G 0 wN0_I2 + (-1 : PZ) * X ^ 9 * cs ^ 4 * G 0 wN0_I3 + (-1 : PZ) * X ^ 9 * cs ^ 4 * G 0 wN0_a + X ^ 9 * cs ^ 3 * G 0 wN0_d1I1 + X ^ 9 * cs ^ 3 * G 0 wN0_d1I2 + X ^ 9 * cs ^ 3 * G 0 wN0_d1I3 + (-1 : PZ) * X ^ 9 * cs ^ 3 * G 0 wN0_d1 + X ^ 9 * cs ^ 2 * G 0 wN0_d2I1 + X ^ 9 * cs ^ 2 * G 0 wN0_d2I2 + (-1 : PZ) * X ^ 9 * cs ^ 2 * G 0 wN0_d2 + X ^ 9 * cs * G 0 wN0_d3I1 + (-1 : PZ) * X ^ 9 * cs * G 0 wN0_d3 + (-1 : PZ) * X ^ 9 * G 0 wC0_d4 + (-3 : PZ) * X ^ 9 + (-12 : PZ) * X ^ 8 * cs ^ 4 * G 0 wN0_one + (9 : PZ) * X ^ 8 * cs ^ 4 * G 0 wN0_I1 + (6 : PZ) * X ^ 8 * cs ^ 4 * G 0 wN0_I2 + (3 : PZ) * X ^ 8 * cs ^ 4 * G 0 wN0_I3 + (3 : PZ) * X ^ 8 * cs ^ 4 * G 0 wN0_a + (4 : PZ) * X ^ 8 * cs ^ 3 * G 0 wN0_one + (-3 : PZ) * X ^ 8 * cs ^ 3 * G 0 wN0_I1 + (-3 : PZ) * X ^ 8 * cs ^ 3 * G 0 wN0_d1I1 + (-2 : PZ) * X ^ 8 * cs ^ 3 * G 0 wN0_I2 + (-3 : PZ) * X ^ 8 * cs ^ 3 * G 0 wN0_d1I2 + (-1 : PZ) * X ^ 8 * cs ^ 3 * G 0 wN0_I3 + (-3 : PZ) * X ^ 8 * cs ^ 3 * G 0 wN0_d1I3 + (-1 : PZ) * X ^ 8 * cs ^ 3 * G 0 wN0_a + (3 : PZ) * X ^ 8 * cs ^ 3 * G 0 wN0_d1 + (-4 : PZ) * X ^ 8 * cs ^ 2 * G 0 wN0_one + (3 : PZ) * X ^ 8 * cs ^ 2 * G 0 wN0_I1 + X ^ 8 * cs ^ 2 * G 0 wN0_d1I1 + (-3 : PZ) * X ^ 8 * cs ^ 2 * G 0 wN0_d2I1 + (2 : PZ) * X ^ 8 * cs ^ 2 * G 0 wN0_I2 + X ^ 8 * cs ^ 2 * G 0 wN0_d1I2 + (-3 : PZ) * X ^ 8 * cs ^ 2 * G 0 wN0_d2I2 + X ^ 8 * cs ^ 2 * G 0 wN0_I3 + X ^ 8 * cs ^ 2 * G 0 wN0_d1I3 + X ^ 8 * cs ^ 2 * G 0 wN0_a + (-1 : PZ) * X ^ 8 * cs ^ 2 * G 0 wN0_d1 + (3 : PZ) * X ^ 8 * cs ^ 2 * G 0 wN0_d2 + (-1 : PZ) * X ^ 8 * cs * G 0 wN0_d1I1 + X ^ 8 * cs * G 0 wN0_d2I1 + (-3 : PZ) * X ^ 8 * cs * G 0 wN0_d3I1 + (-1 : PZ) * X ^ 8 * cs * G 0 wN0_d1I2 + X ^ 8 * cs * G 0 wN0_d2I2 + (-1 : PZ) * X ^ 8 * cs * G 0 wN0_d1I3 + X ^ 8 * cs * G 0 wN0_d1 + (-1 : PZ) * X ^ 8 * cs * G 0 wN0_d2 + (3 : PZ) * X ^ 8 * cs * G 0 wN0_d3 + (-1 : PZ) * X ^ 8 * G 0 wN0_d2I1 + X ^ 8 * G 0 wN0_d3I1 + (-1 : PZ) * X ^ 8 * G 0 wN0_d2I2 + X ^ 8 * G 0 wN0_d2 + (-1 : PZ) * X ^ 8 * G 0 wN0_d3 + (3 : PZ) * X ^ 8 * G 0 wC0_d4 + (12 : PZ) * X ^ 8 + (12 : PZ) * X ^ 7 * cs ^ 4 * G 0 wN0_one + (-9 : PZ) * X ^ 7 * cs ^ 4 * G 0 wN0_I1 + (-6 : PZ) * X ^ 7 * cs ^ 4 * G 0 wN0_I2 + (-3 : PZ) * X ^ 7 * cs ^ 4 * G 0 wN0_I3 + (-3 : PZ) * X ^ 7 * cs ^ 4 * G 0 wN0_a + (-12 : PZ) * X ^ 7 * cs ^ 3 * G 0 wN0_one + (9 : PZ) * X ^ 7 * cs ^ 3 * G 0 wN0_I1 + (3 : PZ) * X ^ 7 * cs ^ 3 * G 0 wN0_d1I1 + (6 : PZ) * X ^ 7 * cs ^ 3 * G 0 wN0_I2 + (3 : PZ) * X ^ 7 * cs ^ 3 * G 0 wN0_d1I2 + (3 : PZ) * X ^ 7 * cs ^ 3 * G 0 wN0_I3 + (3 : PZ) * X ^ 7 * cs ^ 3 * G 0 wN0_d1I3 + (3 : PZ) * X ^ 7 * cs ^ 3 * G 0 wN0_a + (-3 : PZ) * X ^ 7 * cs ^ 3 * G 0 wN0_d1 + (16 : PZ) * X ^ 7 * cs ^ 2 * G 0 wN0_one + (-12 : PZ) * X ^ 7 * cs ^ 2 * G 0 wN0_I1 + (-3 : PZ) * X ^ 7 * cs ^ 2 * G 0 wN0_d1I1 + (3 : PZ) * X ^ 7 * cs ^ 2 * G 0 wN0_d2I1 + (-8 : PZ) * X ^ 7 * cs ^ 2 * G 0 wN0_I2 + (-3 : PZ) * X ^ 7 * cs ^ 2 * G 0 wN0_d1I2 + (3 : PZ) * X ^ 7 * cs ^ 2 * G 0 wN0_d2I2 + (-4 : PZ) * X ^ 7 * cs ^ 2 * G 0 wN0_I3 + (-3 : PZ) * X ^ 7 * cs ^ 2 * G 0 wN0_d1I3 + (-4 : PZ) * X ^ 7 * cs ^ 2 * G 0 wN0_a + (3 : PZ) * X ^ 7 * cs ^ 2 * G 0 wN0_d1 + (-3 : PZ) * X ^ 7 * cs ^ 2 * G 0 wN0_d2 + (-8 : PZ) * X ^ 7 * cs * G 0 wN0_one + (6 : PZ) * X ^ 7 * cs * G 0 wN0_I1 + (4 : PZ) * X ^ 7 * cs * G 0 wN0_d1I1 + (-3 : PZ) * X ^ 7 * cs * G 0 wN0_d2I1 + (3 : PZ) * X ^ 7 * cs * G 0 wN0_d3I1 + (4 : PZ) * X ^ 7 * cs * G 0 wN0_I2 + (4 : PZ) * X ^ 7 * cs * G 0 wN0_d1I2 + (-3 : PZ) * X ^ 7 * cs * G 0 wN0_d2I2 + (2 : PZ) * X ^ 7 * cs * G 0 wN0_I3 + (4 : PZ) * X ^ 7 * cs * G 0 wN0_d1I3 + (2 : PZ) * X ^ 7 * cs * G 0 wN0_a + (-4 : PZ) * X ^ 7 * cs * G 0 wN0_d1 + (3 : PZ) * X ^ 7 * cs * G 0 wN0_d2 + (-3 : PZ) * X ^ 7 * cs * G 0 wN0_d3 + (4 : PZ) * X ^ 7 * G 0 wN0_one + (-3 : PZ) * X ^ 7 * G 0 wN0_I1 + (-2 : PZ) * X ^ 7 * G 0 wN0_d1I1 + (4 : PZ) * X ^ 7 * G 0 wN0_d2I1 + (-3 : PZ) * X ^ 7 * G 0 wN0_d3I1 + (-2 : PZ) * X ^ 7 * G 0 wN0_I2 + (-2 : PZ) * X ^ 7 * G 0 wN0_d1I2 + (4 : PZ) * X ^ 7 * G 0 wN0_d2I2 + (-1 : PZ) * X ^ 7 * G 0 wN0_I3 + (-2 : PZ) * X ^ 7 * G 0 wN0_d1I3 + (-1 : PZ) * X ^ 7 * G 0 wN0_a + (2 : PZ) * X ^ 7 * G 0 wN0_d1 + (-4 : PZ) * X ^ 7 * G 0 wN0_d2 + (3 : PZ) * X ^ 7 * G 0 wN0_d3 + (-3 : PZ) * X ^ 7 * G 0 wC0_d4 + (-26 : PZ) * X ^ 7 + (-4 : PZ) * X ^ 6 * cs ^ 4 * G 0 wN0_one + (3 : PZ) * X ^ 6 * cs ^ 4 * G 0 wN0_I1 + (2 : PZ) * X ^ 6 * cs ^ 4 * G 0 wN0_I2 + X ^ 6 * cs ^ 4 * G 0 wN0_I3 + X ^ 6 * cs ^ 4 * G 0 wN0_a + (12 : PZ) * X ^ 6 * cs ^ 3 * G 0 wN0_one + (-9 : PZ) * X ^ 6 * cs ^ 3 * G 0 wN0_I1 + (-1 : PZ) * X ^ 6 * cs ^ 3 * G 0 wN0_d1I1 + (-6 : PZ) * X ^ 6 * cs ^ 3 * G 0 wN0_I2 + (-1 : PZ) * X ^ 6 * cs ^ 3 * G 0 wN0_d1I2 + (-3 : PZ) * X ^ 6 * cs ^ 3 * G 0 wN0_I3 + (-1 : PZ) * X ^ 6 * cs ^ 3 * G 0 wN0_d1I3 + (-3 : PZ) * X ^ 6 * cs ^ 3 * G 0 wN0_a + X ^ 6 * cs ^ 3 * G 0 wN0_d1 + (-24 : PZ) * X ^ 6 * cs ^ 2 * G 0 wN0_one + (18 : PZ) * X ^ 6 * cs ^ 2 * G 0 wN0_I1 + (3 : PZ) * X ^ 6 * cs ^ 2 * G 0 wN0_d1I1 + (-1 : PZ) * X ^ 6 * cs ^ 2 * G 0 wN0_d2I1 + (12 : PZ) * X ^ 6 * cs ^ 2 * G 0 wN0_I2 + (3 : PZ) * X ^ 6 * cs ^ 2 * G 0 wN0_d1I2 + (-1 : PZ) * X ^ 6 * cs ^ 2 * G 0 wN0_d2I2 + (6 : PZ) * X ^ 6 * cs ^ 2 * G 0 wN0_I3 + (3 : PZ) * X ^ 6 * cs ^ 2 * G 0 wN0_d1I3 + (6 : PZ) * X ^ 6 * cs ^ 2 * G 0 wN0_a + (-3 : PZ) * X ^ 6 * cs ^ 2 * G 0 wN0_d1 + X ^ 6 * cs ^ 2 * G 0 wN0_d2 + (28 : PZ) * X ^ 6 * cs * G 0 wN0_one + (-21 : PZ) * X ^ 6 * cs * G 0 wN0_I1 + (-6 : PZ) * X ^ 6 * cs * G 0 wN0_d1I1 + (3 : PZ) * X ^ 6 * cs * G 0 wN0_d2I1 + (-1 : PZ) * X ^ 6 * cs * G 0 wN0_d3I1 + (-14 : PZ) * X ^ 6 * cs * G 0 wN0_I2 + (-6 : PZ) * X ^ 6 * cs * G 0 wN0_d1I2 + (3 : PZ) * X ^ 6 * cs * G 0 wN0_d2I2 + (-7 : PZ) * X ^ 6 * cs * G 0 wN0_I3 + (-6 : PZ) * X ^ 6 * cs * G 0 wN0_d1I3 + (-7 : PZ) * X ^ 6 * cs * G 0 wN0_a + (6 : PZ) * X ^ 6 * cs * G 0 wN0_d1 + (-3 : PZ) * X ^ 6 * cs * G 0 wN0_d2 + X ^ 6 * cs * G 0 wN0_d3 + (-24 : PZ) * X ^ 6 * G 0 wN0_one + (18 : PZ) * X ^ 6 * G 0 wN0_I1 + (7 : PZ) * X ^ 6 * G 0 wN0_d1I1 + (-6 : PZ) * X ^ 6 * G 0 wN0_d2I1 + (3 : PZ) * X ^ 6 * G 0 wN0_d3I1 + (12 : PZ) * X ^ 6 * G 0 wN0_I2 + (7 : PZ) * X ^ 6 * G 0 wN0_d1I2 + (-6 : PZ) * X ^ 6 * G 0 wN0_d2I2 + (6 : PZ) * X ^ 6 * G 0 wN0_I3 + (7 : PZ) * X ^ 6 * G 0 wN0_d1I3 + (6 : PZ) * X ^ 6 * G 0 wN0_a + (-7 : PZ) * X ^ 6 * G 0 wN0_d1 + (6 : PZ) * X ^ 6 * G 0 wN0_d2 + (-3 : PZ) * X ^ 6 * G 0 wN0_d3 + X ^ 6 * G 0 wC0_d4 + (59 : PZ) * X ^ 6 + (-4 : PZ) * X ^ 5 * cs ^ 3 * G 0 wN0_one + (3 : PZ) * X ^ 5 * cs ^ 3 * G 0 wN0_I1 + (2 : PZ) * X ^ 5 * cs ^ 3 * G 0 wN0_I2 + X ^ 5 * cs ^ 3 * G 0 wN0_I3 + X ^ 5 * cs ^ 3 * G 0 wN0_a + (16 : PZ) * X ^ 5 * cs ^ 2 * G 0 wN0_one + (-12 : PZ) * X ^ 5 * cs ^ 2 * G 0 wN0_I1 + (-1 : PZ) * X ^ 5 * cs ^ 2 * G 0 wN0_d1I1 + (-8 : PZ) * X ^ 5 * cs ^ 2 * G 0 wN0_I2 + (-1 : PZ) * X ^ 5 * cs ^ 2 * G 0 wN0_d1I2 + (-4 : PZ) * X ^ 5 * cs ^ 2 * G 0 wN0_I3 + (-1 : PZ) * X ^ 5 * cs ^ 2 * G 0 wN0_d1I3 + (-4 : PZ) * X ^ 5 * cs ^ 2 * G 0 wN0_a + X ^ 5 * cs ^ 2 * G 0 wN0_d1 + (-36 : PZ) * X ^ 5 * cs * G 0 wN0_one + (27 : PZ) * X ^ 5 * cs * G 0 wN0_I1 + (4 : PZ) * X ^ 5 * cs * G 0 wN0_d1I1 + (-1 : PZ) * X ^ 5 * cs * G 0 wN0_d2I1 + (18 : PZ) * X ^ 5 * cs * G 0 wN0_I2 + (4 : PZ) * X ^ 5 * cs * G 0 wN0_d1I2 + (-1 : PZ) * X ^ 5 * cs * G 0 wN0_d2I2 + (9 : PZ) * X ^ 5 * cs * G 0 wN0_I3 + (4 : PZ) * X ^ 5 * cs * G 0 wN0_d1I3 + (9 : PZ) * X ^ 5 * cs * G 0 wN0_a + (-4 : PZ) * X ^ 5 * cs * G 0 wN0_d1 + X ^ 5 * cs * G 0 wN0_d2 + (52 : PZ) * X ^ 5 * G 0 wN0_one + (-39 : PZ) * X ^ 5 * G 0 wN0_I1 + (-9 : PZ) * X ^ 5 * G 0 wN0_d1I1 + (4 : PZ) * X ^ 5 * G 0 wN0_d2I1 + (-1 : PZ) * X ^ 5 * G 0 wN0_d3I1 + (-26 : PZ) * X ^ 5 * G 0 wN0_I2 + (-9 : PZ) * X ^ 5 * G 0 wN0_d1I2 + (4 : PZ) * X ^ 5 * G 0 wN0_d2I2 + (-13 : PZ) * X ^ 5 * G 0 wN0_I3 + (-9 : PZ) * X ^ 5 * G 0 wN0_d1I3 + (-13 : PZ) * X ^ 5 * G 0 wN0_a + (9 : PZ) * X ^ 5 * G 0 wN0_d1 + (-4 : PZ) * X ^ 5 * G 0 wN0_d2 + X ^ 5 * G 0 wN0_d3 + (-118 : PZ) * X ^ 5 + (-4 : PZ) * X ^ 4 * cs ^ 2 * G 0 wN0_one + (3 : PZ) * X ^ 4 * cs ^ 2 * G 0 wN0_I1 + (2 : PZ) * X ^ 4 * cs ^ 2 * G 0 wN0_I2 + X ^ 4 * cs ^ 2 * G 0 wN0_I3 + X ^ 4 * cs ^ 2 * G 0 wN0_a + (20 : PZ) * X ^ 4 * cs * G 0 wN0_one + (-15 : PZ) * X ^ 4 * cs * G 0 wN0_I1 + (-1 : PZ) * X ^ 4 * cs * G 0 wN0_d1I1 + (-10 : PZ) * X ^ 4 * cs * G 0 wN0_I2 + (-1 : PZ) * X ^ 4 * cs * G 0 wN0_d1I2 + (-5 : PZ) * X ^ 4 * cs * G 0 wN0_I3 + (-1 : PZ) * X ^ 4 * cs * G 0 wN0_d1I3 + (-5 : PZ) * X ^ 4 * cs * G 0 wN0_a + X ^ 4 * cs * G 0 wN0_d1 + (-52 : PZ) * X ^ 4 * G 0 wN0_one + (39 : PZ) * X ^ 4 * G 0 wN0_I1 + (5 : PZ) * X ^ 4 * G 0 wN0_d1I1 + (-1 : PZ) * X ^ 4 * G 0 wN0_d2I1 + (26 : PZ) * X ^ 4 * G 0 wN0_I2 + (5 : PZ) * X ^ 4 * G 0 wN0_d1I2 + (-1 : PZ) * X ^ 4 * G 0 wN0_d2I2 + (13 : PZ) * X ^ 4 * G 0 wN0_I3 + (5 : PZ) * X ^ 4 * G 0 wN0_d1I3 + (13 : PZ) * X ^ 4 * G 0 wN0_a + (-5 : PZ) * X ^ 4 * G 0 wN0_d1 + X ^ 4 * G 0 wN0_d2 + (151 : PZ) * X ^ 4 + (-4 : PZ) * X ^ 3 * cs * G 0 wN0_one + (3 : PZ) * X ^ 3 * cs * G 0 wN0_I1 + (2 : PZ) * X ^ 3 * cs * G 0 wN0_I2 + X ^ 3 * cs * G 0 wN0_I3 + X ^ 3 * cs * G 0 wN0_a + (24 : PZ) * X ^ 3 * G 0 wN0_one + (-18 : PZ) * X ^ 3 * G 0 wN0_I1 + (-1 : PZ) * X ^ 3 * G 0 wN0_d1I1 + (-12 : PZ) * X ^ 3 * G 0 wN0_I2 + (-1 : PZ) * X ^ 3 * G 0 wN0_d1I2 + (-6 : PZ) * X ^ 3 * G 0 wN0_I3 + (-1 : PZ) * X ^ 3 * G 0 wN0_d1I3 + (-6 : PZ) * X ^ 3 * G 0 wN0_a + X ^ 3 * G 0 wN0_d1 + (-114 : PZ) * X ^ 3 + (-4 : PZ) * X ^ 2 * G 0 wN0_one + (3 : PZ) * X ^ 2 * G 0 wN0_I1 + (2 : PZ) * X ^ 2 * G 0 wN0_I2 + X ^ 2 * G 0 wN0_I3 + X ^ 2 * G 0 wN0_a + (49 : PZ) * X ^ 2 + (-11 : PZ) * X + (1 : PZ)) * cs_eq

theorem cf_wN1_d1 : ((2 : PZ) * X ^ 4 + (-4 : PZ) * X ^ 3 + (2 : PZ) * X ^ 2) * G 1 wN1_d1 = ((-2 : PZ) * X ^ 4 + (14 : PZ) * X ^ 3 + (-18 : PZ) * X ^ 2 + (10 : PZ) * X + (-2 : PZ)) + ((8 : PZ) * X ^ 4 + (-26 : PZ) * X ^ 3 + (26 : PZ) * X ^ 2 + (-12 : PZ) * X + (2 : PZ)) * cs := by
  linear_combination ((-1 : PZ) * X ^ 3 + X ^ 2) * eq_wN1_d1 + ((-1 : PZ) * X ^ 3) * cf_wN0_d1 + ((-1 : PZ) * X ^ 2) * cf_wN0_d12 + ((2 : PZ) * X ^ 2 + (-2 : PZ) * X) * cf_wN1_one + ((-2 : PZ)) * cf_wN1_a + 0 * cs_eq

theorem cf_wN1_d1I2 : ((2 : PZ) * X ^ 3 + (-2 : PZ) * X ^ 2) * G 1 wN1_d1I2 = ((4 : PZ) * X ^ 4 + (-16 : PZ) * X ^ 3 + (18 : PZ) * X ^ 2 + (-10 : PZ) * X + (2 : PZ)) + ((-12 : PZ) * X ^ 4 + (28 : PZ) * X ^ 3 + (-26 : PZ) * X ^ 2 + (12 : PZ) * X + (-2 : PZ)) * cs := by
  linear_combination (X ^ 3 + (-1 : PZ) * X ^ 2) * eq_wN1_d1I2 + (X ^ 4 + (-1 : PZ) * X ^ 3) * cf_wN1_d1I1 + (X ^ 4 + (-1 : PZ) * X ^ 3) * cf_wN0_d1I2 + (X ^ 3 + (-1 : PZ) * X ^ 2) * cf_wN0_d12I2 + ((-2 : PZ) * X ^ 2 + (2 : PZ) * X) * cf_wN1_one + ((2 : PZ)) * cf_wN1_a + 0 * cs_eq

theorem cf_wN1_d2 : ((2 : PZ) * X ^ 5 + (-6 : PZ) * X ^ 4 + (6 : PZ) * X ^ 3 + (-2 : PZ) * X ^ 2) * G 1 wN1_d2 = ((-2 : PZ) * X ^ 5 + (10 : PZ) * X ^ 4 + (-26 : PZ) * X ^ 3 + (26 : PZ) * X ^ 2 + (-12 : PZ) * X + (2 : PZ)) + ((6 : PZ) * X ^ 5 + (-24 : PZ) * X ^ 4 + (44 : PZ) * X ^ 3 + (-36 : PZ) * X ^ 2 + (14 : PZ) * X + (-2 : PZ)) * cs := by
  linear_combination ((-2 : PZ) * X ^ 4 + (4 : PZ) * X ^ 3 + (-2 : PZ) * X ^ 2) * eq_wN1_d2 + ((-2 : PZ) * X ^ 5 + (4 : PZ) * X ^ 4 + (-2 : PZ) * X ^ 3) * cf_wN1_I1 + (X ^ 5 + (-2 : PZ) * X ^ 4 + X ^ 3) * cf_wN1_d1I1 + ((4 : PZ) * X ^ 3 + (-8 : PZ) * X ^ 2 + (4 : PZ) * X) * cf_wN1_one + ((-2 : PZ) * X + (2 : PZ)) * cf_wN1_a + ((-1 : PZ) * X) * cf_wN1_d1 + 0 * cs_eq

theorem cf_wC1_d1 : ((2 : PZ) * X ^ 6 + (-2 : PZ) * X ^ 5) * G 1 wC1_d1 = ((-8 : PZ) * X ^ 5 + (28 : PZ) * X ^ 4 + (-40 : PZ) * X ^ 3 + (34 : PZ) * X ^ 2 + (-14 : PZ) * X + (2 : PZ)) + ((-2 : PZ) * X ^ 6 + (22 : PZ) * X ^ 5 + (-52 : PZ) * X ^ 4 + (64 : PZ) * X ^ 3 + (-46 : PZ) * X ^ 2 + (16 : PZ) * X + (-2 : PZ)) * cs := by
  linear_combination (X ^ 6 * cs + (-1 : PZ) * X ^ 5 * cs) * eq_wC1_d1 + (X ^ 4 * cs + (-1 : PZ) * X ^ 3 * cs) * cf_wC0_d1 + (X ^ 3 * cs + (-1 : PZ) * X ^ 2 * cs) * cf_wC0_d12 + ((2 : PZ) * X ^ 4 * cs + (-4 : PZ) * X ^ 3 * cs + (2 : PZ) * X ^ 3 + (2 : PZ) * X ^ 2 * cs + (-2 : PZ) * X ^ 2) * cf_wN1_one + ((-2 : PZ) * X ^ 2 * cs + (2 : PZ) * X * cs + (-2 : PZ) * X) * cf_wN1_a + ((2 : PZ) * X ^ 6 * cs * G 1 wN1_one + (-2 : PZ) * X ^ 6 * cs * G 1 wN1_a + (-2 : PZ) * X ^ 6 * G 1 wC1_d1 + (-2 : PZ) * X ^ 5 * cs * G 1 wN1_one + (2 : PZ) * X ^ 5 * cs * G 1 wN1_a + (2 : PZ) * X ^ 5 * G 1 wN1_one + (-2 : PZ) * X ^ 5 * G 1 wN1_a + (2 : PZ) * X ^ 5 * G 1 wC1_d1 + (-6 : PZ) * X ^ 5 + (-2 : PZ) * X ^ 4 * G 1 wN1_one + (2 : PZ) * X ^ 4 * G 1 wN1_a + (16 : PZ) * X ^ 4 + (-24 : PZ) * X ^ 3 + (24 : PZ) * X ^ 2 + (-12 : PZ) * X + (2 : PZ)) * cs_eq

theorem cf_wN1_d12 : ((6 : PZ) * X ^ 6 + (-18 : PZ) * X ^ 5 + (18 : PZ) * X ^ 4 + (-6 : PZ) * X ^ 3) * G 1 wN1_d12 = ((6 : PZ) * X ^ 6 + (-84 : PZ) * X ^ 5 + (264 : PZ) * X ^ 4 + (-384 : PZ) * X ^ 3 + (264 : PZ) * X ^ 2 + (-90 : PZ) * X + (12 : PZ)) + ((-36 : PZ) * X ^ 6 + (210 : PZ) * X ^ 5 + (-504 : PZ) * X ^ 4 + (582 : PZ) * X ^ 3 + (-342 : PZ) * X ^ 2 + (102 : PZ) * X + (-12 : PZ)) * cs := by
  linear_combination ((-1 : PZ) * X ^ 5 + (2 : PZ) * X ^ 4 + (-1 : PZ) * X ^ 3) * eq_wN1_d12 + ((-1 : PZ) * X ^ 5 + X ^ 4) * cf_wN0_d1 + ((-3 : PZ) * X ^ 4 + (3 : PZ) * X ^ 3) * cf_wN0_d12 + ((-1 : PZ) * X ^ 3 + X ^ 2) * cf_wN0_d13 + ((-6 : PZ) * X ^ 4 + (12 : PZ) * X ^ 3 + (-6 : PZ) * X ^ 2) * cf_wN1_one + ((12 : PZ) * X ^ 2 + (-12 : PZ) * X) * cf_wN1_a + ((-6 : PZ)) * cf_wN1_a2 + 0 * cs_eq

theorem cf_wN1_ad1 : ((2 : PZ) * X ^ 5 + (-6 : PZ) * X ^ 4 + (6 : PZ) * X ^ 3 + (-2 : PZ) * X ^ 2) * G 1 wN1_ad1 = ((-2 : PZ) * X ^ 5 + (16 : PZ) * X ^ 4 + (-44 : PZ) * X ^ 3 + (46 : PZ) * X ^ 2 + (-22 : PZ) * X + (4 : PZ)) + ((8 : PZ) * X ^ 5 + (-38 : PZ) * X ^ 4 + (76 : PZ) * X ^ 3 + (-64 : PZ) * X ^ 2 + (26 : PZ) * X + (-4 : PZ)) * cs := by
  linear_combination ((-1 : PZ) * X ^ 4 + (2 : PZ) * X ^ 3 + (-1 : PZ) * X ^ 2) * eq_wN1_ad1 + ((-1 : PZ) * X ^ 3) * cf_wN0_ad1 + ((-1 : PZ) * X ^ 2) * cf_wN0_ad12 + ((4 : PZ) * X ^ 3 + (-8 : PZ) * X ^ 2 + (4 : PZ) * X) * cf_wN1_one + ((-4 : PZ) * X + (4 : PZ)) * cf_wN1_a + ((-1 : PZ) * X) * cf_wN1_d1 + 0 * cs_eq

theorem cf_wC1_d12 : ((6 : PZ) * X ^ 8 + (-12 : PZ) * X ^ 7 + (6 : PZ) * X ^ 6) * G 1 wC1_d12 = ((36 : PZ) * X ^ 7 + (-204 : PZ) * X ^ 6 + (528 : PZ) * X ^ 5 + (-846 : PZ) * X ^ 4 + (792 : PZ) * X ^ 3 + (-420 : PZ) * X ^ 2 + (114 : PZ) * X + (-12 : PZ)) + ((6 : PZ) * X ^ 8 + (-120 : PZ) * X ^ 7 + (462 : PZ) * X ^ 6 + (-1020 : PZ) * X ^ 5 + (1386 : PZ) * X ^ 4 + (-1122 : PZ) * X ^ 3 + (522 : PZ) * X ^ 2 + (-126 : PZ) * X + (12 : PZ)) * cs := by
  linear_combination (X ^ 8 * cs + (-2 : PZ) * X ^ 7 * cs + X ^ 6 * cs) * eq_wC1_d12 + (X ^ 6 * cs + (-2 : PZ) * X ^ 5 * cs + X ^ 4 * cs) * cf_wC0_d1 + ((3 : PZ) * X ^ 5 * cs + (-6 : PZ) * X ^ 4 * cs + (3 : PZ) * X ^ 3 * cs) * cf_wC0_d12 + (X ^ 4 * cs + (-2 : PZ) * X ^ 3 * cs + X ^ 2 * cs) * cf_wC0_d13 + ((-6 : PZ) * X ^ 6 * cs + (18 : PZ) * X ^ 5 * cs + (-6 : PZ) * X ^ 5 + (-18 : PZ) * X ^ 4 * cs + (12 : PZ) * X ^ 4 + (6 : PZ) * X ^ 3 * cs + (-6 : PZ) * X ^ 3) * cf_wN1_one + ((12 : PZ) * X ^ 4 * cs + (-24 : PZ) * X ^ 3 * cs + (12 : PZ) * X ^ 3 + (12 : PZ) * X ^ 2 * cs + (-12 : PZ) * X ^ 2) * cf_wN1_a + ((-6 : PZ) * X ^ 2 * cs + (6 : PZ) * X * cs + (-6 : PZ) * X) * cf_wN1_a2 + ((-6 : PZ) * X ^ 8 * cs * G 1 wN1_one + (12 : PZ) * X ^ 8 * cs * G 1 wN1_a + (-6 : PZ) * X ^ 8 * cs * G 1 wN1_a2 + (-6 : PZ) * X ^ 8 * G 1 wC1_d12 + (12 : PZ) * X ^ 7 * cs * G 1 wN1_one + (-24 : PZ) * X ^ 7 * cs * G 1 wN1_a + (12 : PZ) * X ^ 7 * cs * G 1 wN1_a2 + (-6 : PZ) * X ^ 7 * G 1 wN1_one + (12 : PZ) * X ^ 7 * G 1 wN1_a + (-6 : PZ) * X ^ 7 * G 1 wN1_a2 + (12 : PZ) * X ^ 7 * G 1 wC1_d12 + (30 : PZ) * X ^ 7 + (-6 : PZ) * X ^ 6 * cs * G 1 wN1_one + (12 : PZ) * X ^ 6 * cs * G 1 wN1_a + (-6 : PZ) * X ^ 6 * cs * G 1 wN1_a2 + (12 : PZ) * X ^ 6 * G 1 wN1_one + (-24 : PZ) * X ^ 6 * G 1 wN1_a + (12 : PZ) * X ^ 6 * G 1 wN1_a2 + (-6 : PZ) * X ^ 6 * G 1 wC1_d12 + (-126 : PZ) * X ^ 6 + (-6 : PZ) * X ^ 5 * G 1 wN1_one + (12 : PZ) * X ^ 5 * G 1 wN1_a + (-6 : PZ) * X ^ 5 * G 1 wN1_a2 + (300 : PZ) * X ^ 5 + (-504 : PZ) * X ^ 4 + (540 : PZ) * X ^ 3 + (-330 : PZ) * X ^ 2 + (102 : PZ) * X + (-12 : PZ)) * cs_eq

theorem cf_wC1_d13 : ((4 : PZ) * X ^ 10 + (-12 : PZ) * X ^ 9 + (12 : PZ) * X ^ 8 + (-4 : PZ) * X ^ 7) * G 1 wC1_d13 = ((-40 : PZ) * X ^ 9 + (400 : PZ) * X ^ 8 + (-1720 : PZ) * X ^ 7 + (4244 : PZ) * X ^ 6 + (-6388 : PZ) * X ^ 5 + (6176 : PZ) * X ^ 4 + (-3804 : PZ) * X ^ 3 + (1420 : PZ) * X ^ 2 + (-288 : PZ) * X + (24 : PZ)) + ((-4 : PZ) * X ^ 10 + (172 : PZ) * X ^ 9 + (-1108 : PZ) * X ^ 8 + (3860 : PZ) * X ^ 7 + (-7988 : PZ) * X ^ 6 + (10496 : PZ) * X ^ 5 + (-9016 : PZ) * X ^ 4 + (4984 : PZ) * X ^ 3 + (-1684 : PZ) * X ^ 2 + (312 : PZ) * X + (-24 : PZ)) * cs := by
  linear_combination (X ^ 10 * cs + (-3 : PZ) * X ^ 9 * cs + (3 : PZ) * X ^ 8 * cs + (-1 : PZ) * X ^ 7 * cs) * eq_wC1_d13 + (X ^ 7 * cs + (-3 : PZ) * X ^ 6 * cs + (3 : PZ) * X ^ 5 * cs + (-1 : PZ) * X ^ 4 * cs) * cf_wC0_d12 + (X ^ 6 * cs + (-3 : PZ) * X ^ 5 * cs + (3 : PZ) * X ^ 4 * cs + (-1 : PZ) * X ^ 3 * cs) * cf_wC0_d13 + (X ^ 5 * cs + (-3 : PZ) * X ^ 4 * cs + (3 : PZ) * X ^ 3 * cs + (-1 : PZ) * X ^ 2 * cs) * cf_wC0_d14 + ((4 : PZ) * X ^ 8 * cs + (-16 : PZ) * X ^ 7 * cs + (4 : PZ) * X ^ 7 + (24 : PZ) * X ^ 6 * cs + (-12 : PZ) * X ^ 6 + (-16 : PZ) * X ^ 5 * cs + (12 : PZ) * X ^ 5 + (4 : PZ) * X ^ 4 * cs + (-4 : PZ) * X ^ 4) * cf_wN1_one + ((-12 : PZ) * X ^ 6 * cs + (36 : PZ) * X ^ 5 * cs + (-12 : PZ) * X ^ 5 + (-36 : PZ) * X ^ 4 * cs + (24 : PZ) * X ^ 4 + (12 : PZ) * X ^ 3 * cs + (-12 : PZ) * X ^ 3) * cf_wN1_a + ((12 : PZ) * X ^ 4 * cs + (-24 : PZ) * X ^ 3 * cs + (12 : PZ) * X ^ 3 + (12 : PZ) * X ^ 2 * cs + (-12 : PZ) * X ^ 2) * cf_wN1_a2 + ((-2 : PZ) * X ^ 2 * cs + (2 : PZ) * X * cs + (-2 : PZ) * X) * cf_wN1_a3 + ((4 : PZ) * X ^ 10 * cs * G 1 wN1_one + (-12 : PZ) * X ^ 10 * cs * G 1 wN1_a + (12 : PZ) * X ^ 10 * cs * G 1 wN1_a2 + (-4 : PZ) * X ^ 10 * cs * G 1 wN1_a3 + (-4 : PZ) * X ^ 10 * G 1 wC1_d13 + (-12 : PZ) * X ^ 9 * cs * G 1 wN1_one + (36 : PZ) * X ^ 9 * cs * G 1 wN1_a + (-36 : PZ) * X ^ 9 * cs * G 1 wN1_a2 + (12 : PZ) * X ^ 9 * cs * G 1 wN1_a3 + (4 : PZ) * X ^ 9 * G 1 wN1_one + (-12 : PZ) * X ^ 9 * G 1 wN1_a + (12 : PZ) * X ^ 9 * G 1 wN1_a2 + (-4 : PZ) * X ^ 9 * G 1 wN1_a3 + (12 : PZ) * X ^ 9 * G 1 wC1_d13 + (-36 : PZ) * X ^ 9 + (12 : PZ) * X ^ 8 * cs * G 1 wN1_one + (-36 : PZ) * X ^ 8 * cs * G 1 wN1_a + (36 : PZ) * X ^ 8 * cs * G 1 wN1_a2 + (-12 : PZ) * X ^ 8 * cs * G 1 wN1_a3 + (-12 : PZ) * X ^ 8 * G 1 wN1_one + (36 : PZ) * X ^ 8 * G 1 wN1_a + (-36 : PZ) * X ^ 8 * G 1 wN1_a2 + (12 : PZ) * X ^ 8 * G 1 wN1_a3 + (-12 : PZ) * X ^ 8 * G 1 wC1_d13 + (272 : PZ) * X ^ 8 + (-4 : PZ) * X ^ 7 * cs * G 1 wN1_one + (12 : PZ) * X ^ 7 * cs * G 1 wN1_a + (-12 : PZ) * X ^ 7 * cs * G 1 wN1_a2 + (4 : PZ) * X ^ 7 * cs * G 1 wN1_a3 + (12 : PZ) * X ^ 7 * G 1 wN1_one + (-36 : PZ) * X ^ 7 * G 1 wN1_a + (36 : PZ) * X ^ 7 * G 1 wN1_a2 + (-12 : PZ) * X ^ 7 * G 1 wN1_a3 + (4 : PZ) * X ^ 7 * G 1 wC1_d13 + (-1036 : PZ) * X ^ 7 + (-4 : PZ) * X ^ 6 * G 1 wN1_one + (12 : PZ) * X ^ 6 * G 1 wN1_a + (-12 : PZ) * X ^ 6 * G 1 wN1_a2 + (4 : PZ) * X ^ 6 * G 1 wN1_a3 + (2456 : PZ) * X ^ 6 + (-3888 : PZ) * X ^ 5 + (4132 : PZ) * X ^ 4 + (-2840 : PZ) * X ^ 3 + (1180 : PZ) * X ^ 2 + (-264 : PZ) * X + (24 : PZ)) * cs_eq

theorem cf_wC1_d2 : ((2 : PZ) * X ^ 8 + (-4 : PZ) * X ^ 7 + (2 : PZ) * X ^ 6) * G 1 wC1_d2 = ((14 : PZ) * X ^ 7 + (-104 : PZ) * X ^ 6 + (252 : PZ) * X ^ 5 + (-318 : PZ) * X ^ 4 + (232 : PZ) * X ^ 3 + (-98 : PZ) * X ^ 2 + (22 : PZ) * X + (-2 : PZ)) + ((2 : PZ) * X ^ 8 + (-54 : PZ) * X ^ 7 + (236 : PZ) * X ^ 6 + (-452 : PZ) * X ^ 5 + (486 : PZ) * X ^ 4 + (-312 : PZ) * X ^ 3 + (118 : PZ) * X ^ 2 + (-24 : PZ) * X + (2 : PZ)) * cs := by
  linear_combination ((2 : PZ) * X ^ 8 * cs + (-4 : PZ) * X ^ 7 * cs + (2 : PZ) * X ^ 6 * cs) * eq_wC1_d2 + ((-4 : PZ) * X ^ 7 * cs + (2 : PZ) * X ^ 7 + (10 : PZ) * X ^ 6 * cs + (-6 : PZ) * X ^ 6 + (-8 : PZ) * X ^ 5 * cs + (6 : PZ) * X ^ 5 + (2 : PZ) * X ^ 4 * cs + (-2 : PZ) * X ^ 4) * cf_wN1_I1 + (X ^ 8 * cs + (-3 : PZ) * X ^ 7 * cs + X ^ 7 + (3 : PZ) * X ^ 6 * cs + (-2 : PZ) * X ^ 6 + (-1 : PZ) * X ^ 5 * cs + X ^ 5) * cf_wN1_d1I1 + ((8 : PZ) * X ^ 5 * cs + (-4 : PZ) * X ^ 5 + (-20 : PZ) * X ^ 4 * cs + (12 : PZ) * X ^ 4 + (16 : PZ) * X ^ 3 * cs + (-12 : PZ) * X ^ 3 + (-4 : PZ) * X ^ 2 * cs + (4 : PZ) * X ^ 2) * cf_wN1_one + ((-4 : PZ) * X ^ 3 * cs + (2 : PZ) * X ^ 3 + (6 : PZ) * X ^ 2 * cs + (-4 : PZ) * X ^ 2 + (-2 : PZ) * X * cs + (2 : PZ) * X) * cf_wN1_a + ((-1 : PZ) * X ^ 4 * cs + X ^ 3 * cs + (-1 : PZ) * X ^ 3) * cf_wN1_d1 + ((4 : PZ) * X ^ 8 * cs ^ 2 * G 1 wN1_one + (-2 : PZ) * X ^ 8 * cs ^ 2 * G 1 wN1_I1 + (-2 : PZ) * X ^ 8 * cs ^ 2 * G 1 wN1_a + (2 : PZ) * X ^ 8 * cs * G 1 wN1_d1I1 + (-2 : PZ) * X ^ 8 * cs * G 1 wN1_d1 + (-2 : PZ) * X ^ 8 * G 1 wC1_d2 + (-8 : PZ) * X ^ 7 * cs ^ 2 * G 1 wN1_one + (4 : PZ) * X ^ 7 * cs ^ 2 * G 1 wN1_I1 + (4 : PZ) * X ^ 7 * cs ^ 2 * G 1 wN1_a + (4 : PZ) * X ^ 7 * cs * G 1 wN1_one + (-2 : PZ) * X ^ 7 * cs * G 1 wN1_I1 + (-4 : PZ) * X ^ 7 * cs * G 1 wN1_d1I1 + (-2 : PZ) * X ^ 7 * cs * G 1 wN1_a + (4 : PZ) * X ^ 7 * cs * G 1 wN1_d1 + (-4 : PZ) * X ^ 7 * G 1 wN1_one + (2 : PZ) * X ^ 7 * G 1 wN1_I1 + (2 : PZ) * X ^ 7 * G 1 wN1_d1I1 + (2 : PZ) * X ^ 7 * G 1 wN1_a + (-2 : PZ) * X ^ 7 * G 1 wN1_d1 + (4 : PZ) * X ^ 7 * G 1 wC1_d2 + (8 : PZ) * X ^ 7 + (4 : PZ) * X ^ 6 * cs ^ 2 * G 1 wN1_one + (-2 : PZ) * X ^ 6 * cs ^ 2 * G 1 wN1_I1 + (-2 : PZ) * X ^ 6 * cs ^ 2 * G 1 wN1_a + (-8 : PZ) * X ^ 6 * cs * G 1 wN1_one + (4 : PZ) * X ^ 6 * cs * G 1 wN1_I1 + (2 : PZ) * X ^ 6 * cs * G 1 wN1_d1I1 + (4 : PZ) * X ^ 6 * cs * G 1 wN1_a + (-2 : PZ) * X ^ 6 * cs * G 1 wN1_d1 + (12 : PZ) * X ^ 6 * G 1 wN1_one + (-6 : PZ) * X ^ 6 * G 1 wN1_I1 + (-4 : PZ) * X ^ 6 * G 1 wN1_d1I1 + (-6 : PZ) * X ^ 6 * G 1 wN1_a + (4 : PZ) * X ^ 6 * G 1 wN1_d1 + (-2 : PZ) * X ^ 6 * G 1 wC1_d2 + (-62 : PZ) * X ^ 6 + (4 : PZ) * X ^ 5 * cs * G 1 wN1_one + (-2 : PZ) * X ^ 5 * cs * G 1 wN1_I1 + (-2 : PZ) * X ^ 5 * cs * G 1 wN1_a + (-12 : PZ) * X ^ 5 * G 1 wN1_one + (6 : PZ) * X ^ 5 * G 1 wN1_I1 + (2 : PZ) * X ^ 5 * G 1 wN1_d1I1 + (6 : PZ) * X ^ 5 * G 1 wN1_a + (-2 : PZ) * X ^ 5 * G 1 wN1_d1 + (166 : PZ) * X ^ 5 + (4 : PZ) * X ^ 4 * G 1 wN1_one + (-2 : PZ) * X ^ 4 * G 1 wN1_I1 + (-2 : PZ) * X ^ 4 * G 1 wN1_a + (-228 : PZ) * X ^ 4 + (180 : PZ) * X ^ 3 + (-82 : PZ) * X ^ 2 + (20 : PZ) * X + (-2 : PZ)) * cs_eq

theorem cf_wN2_one : ((2 : PZ) * X ^ 5 + (-2 : PZ) * X ^ 4) * G 2 wN2_one = ((-4 : PZ) * X ^ 5 + (8 : PZ) * X ^ 4 + (-16 : PZ) * X ^ 3 + (22 : PZ) * X ^ 2 + (-12 : PZ) * X + (2 : PZ)) + ((-2 : PZ) * X ^ 6 + (8 : PZ) * X ^ 5 + (-16 : PZ) * X ^ 4 + (30 : PZ) * X ^ 3 + (-32 : PZ) * X ^ 2 + (14 : PZ) * X + (-2 : PZ)) * cs := by
  linear_combination ((2 : PZ) * X ^ 5 + (-2 : PZ) * X ^ 4) * eq_wC2_one + (1 : PZ) * ((2 : PZ) * X ^ 5 + (-2 : PZ) * X ^ 4) * zs_2 + ((2 : PZ) * X) * cf_wC0_d2 + ((1 : PZ)) * cf_wC1_d1 + 0 * cs_eq

theorem cf_wC1_d3 : ((2 : PZ) * X ^ 10 + (-6 : PZ) * X ^ 9 + (6 : PZ) * X ^ 8 + (-2 : PZ) * X ^ 7) * G 1 wC1_d3 = ((-4 : PZ) * X ^ 10 + (42 : PZ) * X ^ 9 + (-72 : PZ) * X ^ 8 + (-146 : PZ) * X ^ 7 + (702 : PZ) * X ^ 6 + (-1128 : PZ) * X ^ 5 + (994 : PZ) * X ^ 4 + (-524 : PZ) * X ^ 3 + (164 : PZ) * X ^ 2 + (-28 : PZ) * X + (2 : PZ)) + ((18 : PZ) * X ^ 10 + (-92 : PZ) * X ^ 9 + (56 : PZ) * X ^ 8 + (472 : PZ) * X ^ 7 + (-1372 : PZ) * X ^ 6 + (1814 : PZ) * X ^ 5 + (-1400 : PZ) * X ^ 4 + (664 : PZ) * X ^ 3 + (-190 : PZ) * X ^ 2 + (30 : PZ) * X + (-2 : PZ)) * cs := by
  linear_combination ((2 : PZ) * X ^ 10 * cs + (-6 : PZ) * X ^ 9 * cs + (6 : PZ) * X ^ 8 * cs + (-2 : PZ) * X ^ 7 * cs) * eq_wC1_d3 + ((4 : PZ) * X ^ 9 * cs + (-24 : PZ) * X ^ 8 * cs + (8 : PZ) * X ^ 8 + (52 : PZ) * X ^ 7 * cs + (-28 : PZ) * X ^ 7 + (-52 : PZ) * X ^ 6 * cs + (36 : PZ) * X ^ 6 + (24 : PZ) * X ^ 5 * cs + (-20 : PZ) * X ^ 5 + (-4 : PZ) * X ^ 4 * cs + (4 : PZ) * X ^ 4) * cf_wN1_I1 + ((2 : PZ) * X ^ 9 * cs + (-1 : PZ) * X ^ 9 + (-7 : PZ) * X ^ 8 * cs + (4 : PZ) * X ^ 8 + (9 : PZ) * X ^ 7 * cs + (-6 : PZ) * X ^ 7 + (-5 : PZ) * X ^ 6 * cs + (4 : PZ) * X ^ 6 + X ^ 5 * cs + (-1 : PZ) * X ^ 5) * cf_wN1_d1I1 + ((2 : PZ) * X ^ 10 * cs + (-8 : PZ) * X ^ 9 * cs + (2 : PZ) * X ^ 9 + (12 : PZ) * X ^ 8 * cs + (-6 : PZ) * X ^ 8 + (-8 : PZ) * X ^ 7 * cs + (6 : PZ) * X ^ 7 + (2 : PZ) * X ^ 6 * cs + (-2 : PZ) * X ^ 6) * cf_wN1_d2I1 + ((-2 : PZ) * X ^ 10 * cs + (8 : PZ) * X ^ 9 * cs + (-2 : PZ) * X ^ 9 + (-12 : PZ) * X ^ 8 * cs + (6 : PZ) * X ^ 8 + (8 : PZ) * X ^ 7 * cs + (-6 : PZ) * X ^ 7 + (-2 : PZ) * X ^ 6 * cs + (2 : PZ) * X ^ 6) * cf_wN0_d1I2 + ((-6 : PZ) * X ^ 7 * cs + (36 : PZ) * X ^ 6 * cs + (-12 : PZ) * X ^ 6 + (-78 : PZ) * X ^ 5 * cs + (42 : PZ) * X ^ 5 + (78 : PZ) * X ^ 4 * cs + (-54 : PZ) * X ^ 4 + (-36 : PZ) * X ^ 3 * cs + (30 : PZ) * X ^ 3 + (6 : PZ) * X ^ 2 * cs + (-6 : PZ) * X ^ 2) * cf_wN1_one + ((2 : PZ) * X ^ 8 * cs + (-12 : PZ) * X ^ 7 * cs + (4 : PZ) * X ^ 7 + (26 : PZ) * X ^ 6 * cs + (-14 : PZ) * X ^ 6 + (-26 : PZ) * X ^ 5 * cs + (18 : PZ) * X ^ 5 + (12 : PZ) * X ^ 4 * cs + (-10 : PZ) * X ^ 4 + (-2 : PZ) * X ^ 3 * cs + (2 : PZ) * X ^ 3) * cf_wN1_I2 + ((2 : PZ) * X ^ 5 * cs + (-10 : PZ) * X ^ 4 * cs + (4 : PZ) * X ^ 4 + (16 : PZ) * X ^ 3 * cs + (-10 : PZ) * X ^ 3 + (-10 : PZ) * X ^ 2 * cs + (8 : PZ) * X ^ 2 + (2 : PZ) * X * cs + (-2 : PZ) * X) * cf_wN1_a + ((-2 : PZ) * X ^ 5 * cs + X ^ 5 + (3 : PZ) * X ^ 4 * cs + (-2 : PZ) * X ^ 4 + (-1 : PZ) * X ^ 3 * cs + X ^ 3) * cf_wN1_d1 + ((2 : PZ) * X ^ 6 * cs + (-1 : PZ) * X ^ 6 + (-5 : PZ) * X ^ 5 * cs + (3 : PZ) * X ^ 5 + (4 : PZ) * X ^ 4 * cs + (-3 : PZ) * X ^ 4 + (-1 : PZ) * X ^ 3 * cs + X ^ 3) * cf_wN1_d1I2 + ((-1 : PZ) * X ^ 5 * cs + X ^ 4 * cs + (-1 : PZ) * X ^ 4) * cf_wN1_d2 + ((6 : PZ) * X ^ 10 * cs ^ 3 * G 1 wN1_one + (-4 : PZ) * X ^ 10 * cs ^ 3 * G 1 wN1_I1 + (-2 : PZ) * X ^ 10 * cs ^ 3 * G 1 wN1_I2 + (-2 : PZ) * X ^ 10 * cs ^ 3 * G 1 wN1_a + (2 : PZ) * X ^ 10 * cs ^ 2 * G 1 wN1_d1I1 + (2 : PZ) * X ^ 10 * cs ^ 2 * G 1 wN1_d1I2 + (-2 : PZ) * X ^ 10 * cs ^ 2 * G 1 wN1_d1 + (-2 : PZ) * X ^ 10 * cs * G 0 wN0_d1I2 + (2 : PZ) * X ^ 10 * cs * G 1 wN1_d2I1 + (-2 : PZ) * X ^ 10 * cs * G 1 wN1_d2 + (-2 : PZ) * X ^ 10 * G 1 wC1_d3 + (-18 : PZ) * X ^ 9 * cs ^ 3 * G 1 wN1_one + (12 : PZ) * X ^ 9 * cs ^ 3 * G 1 wN1_I1 + (6 : PZ) * X ^ 9 * cs ^ 3 * G 1 wN1_I2 + (6 : PZ) * X ^ 9 * cs ^ 3 * G 1 wN1_a + (6 : PZ) * X ^ 9 * cs ^ 2 * G 1 wN1_one + (-4 : PZ) * X ^ 9 * cs ^ 2 * G 1 wN1_I1 + (-6 : PZ) * X ^ 9 * cs ^ 2 * G 1 wN1_d1I1 + (-2 : PZ) * X ^ 9 * cs ^ 2 * G 1 wN1_I2 + (-6 : PZ) * X ^ 9 * cs ^ 2 * G 1 wN1_d1I2 + (-2 : PZ) * X ^ 9 * cs ^ 2 * G 1 wN1_a + (6 : PZ) * X ^ 9 * cs ^ 2 * G 1 wN1_d1 + (6 : PZ) * X ^ 9 * cs * G 0 wN0_d1I2 + (-6 : PZ) * X ^ 9 * cs * G 1 wN1_one + (4 : PZ) * X ^ 9 * cs * G 1 wN1_I1 + (2 : PZ) * X ^ 9 * cs * G 1 wN1_d1I1 + (-6 : PZ) * X ^ 9 * cs * G 1 wN1_d2I1 + (2 : PZ) * X ^ 9 * cs * G 1 wN1_I2 + (2 : PZ) * X ^ 9 * cs * G 1 wN1_d1I2 + (2 : PZ) * X ^ 9 * cs * G 1 wN1_a + (-2 : PZ) * X ^ 9 * cs * G 1 wN1_d1 + (6 : PZ) * X ^ 9 * cs * G 1 wN1_d2 + (-2 : PZ) * X ^ 9 * G 0 wN0_d1I2 + (-2 : PZ) * X ^ 9 * G 1 wN1_d1I1 + (2 : PZ) * X ^ 9 * G 1 wN1_d2I1 + (-2 : PZ) * X ^ 9 * G 1 wN1_d1I2 + (2 : PZ) * X ^ 9 * G 1 wN1_d1 + (-2 : PZ) * X ^ 9 * G 1 wN1_d2 + (6 : PZ) * X ^ 9 * G 1 wC1_d3 + (20 : PZ) * X ^ 9 + (18 : PZ) * X ^ 8 * cs ^ 3 * G 1 wN1_one + (-12 : PZ) * X ^ 8 * cs ^ 3 * G 1 wN1_I1 + (-6 : PZ) * X ^ 8 * cs ^ 3 * G 1 wN1_I2 + (-6 : PZ) * X ^ 8 * cs ^ 3 * G 1 wN1_a + (-18 : PZ) * X ^ 8 * cs ^ 2 * G 1 wN1_one + (12 : PZ) * X ^ 8 * cs ^ 2 * G 1 wN1_I1 + (6 : PZ) * X ^ 8 * cs ^ 2 * G 1 wN1_d1I1 + (6 : PZ) * X ^ 8 * cs ^ 2 * G 1 wN1_I2 + (6 : PZ) * X ^ 8 * cs ^ 2 * G 1 wN1_d1I2 + (6 : PZ) * X ^ 8 * cs ^ 2 * G 1 wN1_a + (-6 : PZ) * X ^ 8 * cs ^ 2 * G 1 wN1_d1 + (-6 : PZ) * X ^ 8 * cs * G 0 wN0_d1I2 + (24 : PZ) * X ^ 8 * cs * G 1 wN1_one + (-16 : PZ) * X ^ 8 * cs * G 1 wN1_I1 + (-6 : PZ) * X ^ 8 * cs * G 1 wN1_d1I1 + (6 : PZ) * X ^ 8 * cs * G 1 wN1_d2I1 + (-8 : PZ) * X ^ 8 * cs * G 1 wN1_I2 + (-6 : PZ) * X ^ 8 * cs * G 1 wN1_d1I2 + (-8 : PZ) * X ^ 8 * cs * G 1 wN1_a + (6 : PZ) * X ^ 8 * cs * G 1 wN1_d1 + (-6 : PZ) * X ^ 8 * cs * G 1 wN1_d2 + (6 : PZ) * X ^ 8 * G 0 wN0_d1I2 + (-12 : PZ) * X ^ 8 * G 1 wN1_one + (8 : PZ) * X ^ 8 * G 1 wN1_I1 + (8 : PZ) * X ^ 8 * G 1 wN1_d1I1 + (-6 : PZ) * X ^ 8 * G 1 wN1_d2I1 + (4 : PZ) * X ^ 8 * G 1 wN1_I2 + (8 : PZ) * X ^ 8 * G 1 wN1_d1I2 + (4 : PZ) * X ^ 8 * G 1 wN1_a + (-8 : PZ) * X ^ 8 * G 1 wN1_d1 + (6 : PZ) * X ^ 8 * G 1 wN1_d2 + (-6 : PZ) * X ^ 8 * G 1 wC1_d3 + (-48 : PZ) * X ^ 8 + (-6 : PZ) * X ^ 7 * cs ^ 3 * G 1 wN1_one + (4 : PZ) * X ^ 7 * cs ^ 3 * G 1 wN1_I1 + (2 : PZ) * X ^ 7 * cs ^ 3 * G 1 wN1_I2 + (2 : PZ) * X ^ 7 * cs ^ 3 * G 1 wN1_a + (18 : PZ) * X ^ 7 * cs ^ 2 * G 1 wN1_one + (-12 : PZ) * X ^ 7 * cs ^ 2 * G 1 wN1_I1 + (-2 : PZ) * X ^ 7 * cs ^ 2 * G 1 wN1_d1I1 + (-6 : PZ) * X ^ 7 * cs ^ 2 * G 1 wN1_I2 + (-2 : PZ) * X ^ 7 * cs ^ 2 * G 1 wN1_d1I2 + (-6 : PZ) * X ^ 7 * cs ^ 2 * G 1 wN1_a + (2 : PZ) * X ^ 7 * cs ^ 2 * G 1 wN1_d1 + (2 : PZ) * X ^ 7 * cs * G 0 wN0_d1I2 + (-36 : PZ) * X ^ 7 * cs * G 1 wN1_one + (24 : PZ) * X ^ 7 * cs * G 1 wN1_I1 + (6 : PZ) * X ^ 7 * cs * G 1 wN1_d1I1 + (-2 : PZ) * X ^ 7 * cs * G 1 wN1_d2I1 + (12 : PZ) * X ^ 7 * cs * G 1 wN1_I2 + (6 : PZ) * X ^ 7 * cs * G 1 wN1_d1I2 + (12 : PZ) * X ^ 7 * cs * G 1 wN1_a + (-6 : PZ) * X ^ 7 * cs * G 1 wN1_d1 + (2 : PZ) * X ^ 7 * cs * G 1 wN1_d2 + (-6 : PZ) * X ^ 7 * G 0 wN0_d1I2 + (42 : PZ) * X ^ 7 * G 1 wN1_one + (-28 : PZ) * X ^ 7 * G 1 wN1_I1 + (-12 : PZ) * X ^ 7 * G 1 wN1_d1I1 + (6 : PZ) * X ^ 7 * G 1 wN1_d2I1 + (-14 : PZ) * X ^ 7 * G 1 wN1_I2 + (-12 : PZ) * X ^ 7 * G 1 wN1_d1I2 + (-14 : PZ) * X ^ 7 * G 1 wN1_a + (12 : PZ) * X ^ 7 * G 1 wN1_d1 + (-6 : PZ) * X ^ 7 * G 1 wN1_d2 + (2 : PZ) * X ^ 7 * G 1 wC1_d3 + (-78 : PZ) * X ^ 7 + (-6 : PZ) * X ^ 6 * cs ^ 2 * G 1 wN1_one + (4 : PZ) * X ^ 6 * cs ^ 2 * G 1 wN1_I1 + (2 : PZ) * X ^ 6 * cs ^ 2 * G 1 wN1_I2 + (2 : PZ) * X ^ 6 * cs ^ 2 * G 1 wN1_a + (24 : PZ) * X ^ 6 * cs * G 1 wN1_one + (-16 : PZ) * X ^ 6 * cs * G 1 wN1_I1 + (-2 : PZ) * X ^ 6 * cs * G 1 wN1_d1I1 + (-8 : PZ) * X ^ 6 * cs * G 1 wN1_I2 + (-2 : PZ) * X ^ 6 * cs * G 1 wN1_d1I2 + (-8 : PZ) * X ^ 6 * cs * G 1 wN1_a + (2 : PZ) * X ^ 6 * cs * G 1 wN1_d1 + (2 : PZ) * X ^ 6 * G 0 wN0_d1I2 + (-54 : PZ) * X ^ 6 * G 1 wN1_one + (36 : PZ) * X ^ 6 * G 1 wN1_I1 + (8 : PZ) * X ^ 6 * G 1 wN1_d1I1 + (-2 : PZ) * X ^ 6 * G 1 wN1_d2I1 + (18 : PZ) * X ^ 6 * G 1 wN1_I2 + (8 : PZ) * X ^ 6 * G 1 wN1_d1I2 + (18 : PZ) * X ^ 6 * G 1 wN1_a + (-8 : PZ) * X ^ 6 * G 1 wN1_d1 + (2 : PZ) * X ^ 6 * G 1 wN1_d2 + (456 : PZ) * X ^ 6 + (-6 : PZ) * X ^ 5 * cs * G 1 wN1_one + (4 : PZ) * X ^ 5 * cs * G 1 wN1_I1 + (2 : PZ) * X ^ 5 * cs * G 1 wN1_I2 + (2 : PZ) * X ^ 5 * cs * G 1 wN1_a + (30 : PZ) * X ^ 5 * G 1 wN1_one + (-20 : PZ) * X ^ 5 * G 1 wN1_I1 + (-2 : PZ) * X ^ 5 * G 1 wN1_d1I1 + (-10 : PZ) * X ^ 5 * G 1 wN1_I2 + (-2 : PZ) * X ^ 5 * G 1 wN1_d1I2 + (-10 : PZ) * X ^ 5 * G 1 wN1_a + (2 : PZ) * X ^ 5 * G 1 wN1_d1 + (-796 : PZ) * X ^ 5 + (-6 : PZ) * X ^ 4 * G 1 wN1_one + (4 : PZ) * X ^ 4 * G 1 wN1_I1 + (2 : PZ) * X ^ 4 * G 1 wN1_I2 + (2 : PZ) * X ^ 4 * G 1 wN1_a + (752 : PZ) * X ^ 4 + (-424 : PZ) * X ^ 3 + (142 : PZ) * X ^ 2 + (-26 : PZ) * X + (2 : PZ)) * cs_eq

theorem cf_wC1_d1d2 : ((2 : PZ) * X ^ 7 + (-6 : PZ) * X ^ 6 + (6 : PZ) * X ^ 5 + (-2 : PZ) * X ^ 4) * G 1 wC1_d1d2 = ((-4 : PZ) * X ^ 5 + (40 : PZ) * X ^ 4 + (-68 : PZ) * X ^ 3 + (48 : PZ) * X ^ 2 + (-16 : PZ) * X + (2 : PZ)) + ((20 : PZ) * X ^ 5 + (-82 : PZ) * X ^ 4 + (104 : PZ) * X ^ 3 + (-62 : PZ) * X ^ 2 + (18 : PZ) * X + (-2 : PZ)) * cs := by
  linear_combination ((2 : PZ) * X ^ 7 * cs + (-6 : PZ) * X ^ 6 * cs + (6 : PZ) * X ^ 5 * cs + (-2 : PZ) * X ^ 4 * cs) * eq_wC1_d1d2 + (X ^ 3 * cs + (-2 : PZ) * X ^ 2 * cs + X ^ 2 + X * cs + (-1 : PZ) * X) * cf_wN1_d1 + ((-1 : PZ) * X ^ 2 * cs + X * cs + (-1 : PZ) * X) * cf_wN1_ad1 + ((-2 : PZ) * X ^ 7 * cs * G 1 wN1_ad1 + (2 : PZ) * X ^ 7 * cs * G 1 wN1_d1 + (-2 : PZ) * X ^ 7 * G 1 wC1_d1d2 + (6 : PZ) * X ^ 6 * cs * G 1 wN1_ad1 + (-6 : PZ) * X ^ 6 * cs * G 1 wN1_d1 + (-2 : PZ) * X ^ 6 * G 1 wN1_ad1 + (2 : PZ) * X ^ 6 * G 1 wN1_d1 + (6 : PZ) * X ^ 6 * G 1 wC1_d1d2 + (-6 : PZ) * X ^ 5 * cs * G 1 wN1_ad1 + (6 : PZ) * X ^ 5 * cs * G 1 wN1_d1 + (6 : PZ) * X ^ 5 * G 1 wN1_ad1 + (-6 : PZ) * X ^ 5 * G 1 wN1_d1 + (-6 : PZ) * X ^ 5 * G 1 wC1_d1d2 + (-4 : PZ) * X ^ 5 + (2 : PZ) * X ^ 4 * cs * G 1 wN1_ad1 + (-2 : PZ) * X ^ 4 * cs * G 1 wN1_d1 + (-6 : PZ) * X ^ 4 * G 1 wN1_ad1 + (6 : PZ) * X ^ 4 * G 1 wN1_d1 + (2 : PZ) * X ^ 4 * G 1 wC1_d1d2 + (28 : PZ) * X ^ 4 + (2 : PZ) * X ^ 3 * G 1 wN1_ad1 + (-2 : PZ) * X ^ 3 * G 1 wN1_d1 + (-50 : PZ) * X ^ 3 + (38 : PZ) * X ^ 2 + (-14 : PZ) * X + (2 : PZ)) * cs_eq

theorem cf_wN2_a : ((2 : PZ) * X ^ 7 + (-4 : PZ) * X ^ 6 + (2 : PZ) * X ^ 5) * G 2 wN2_a = ((4 : PZ) * X ^ 7 + (-20 : PZ) * X ^ 6 + (32 : PZ) * X ^ 5 + (-34 : PZ) * X ^ 4 + (40 : PZ) * X ^ 3 + (-34 : PZ) * X ^ 2 + (14 : PZ) * X + (-2 : PZ)) + ((-12 : PZ) * X ^ 7 + (40 : PZ) * X ^ 6 + (-52 : PZ) * X ^ 5 + (58 : PZ) * X ^ 4 + (-64 : PZ) * X ^ 3 + (46 : PZ) * X ^ 2 + (-16 : PZ) * X + (2 : PZ)) * cs := by
  linear_combination ((-2 : PZ) * X ^ 6 + (4 : PZ) * X ^ 5 + (-2 : PZ) * X ^ 4) * eq_wN2_one + ((-2 : PZ) * X ^ 5) * cf_wN0_d2 + ((-1 : PZ) * X ^ 3) * cf_wN1_d1 + (X + (-1 : PZ)) * cf_wN2_one + 0 * cs_eq

theorem cf_wN2_a2 : ((2 : PZ) * X ^ 9 + (-6 : PZ) * X ^ 8 + (6 : PZ) * X ^ 7 + (-2 : PZ) * X ^ 6) * G 2 wN2_a2 = ((24 : PZ) * X ^ 8 + (-92 : PZ) * X ^ 7 + (198 : PZ) * X ^ 6 + (-310 : PZ) * X ^ 5 + (362 : PZ) * X ^ 4 + (-292 : PZ) * X ^ 3 + (144 : PZ) * X ^ 2 + (-38 : PZ) * X + (4 : PZ)) + ((8 : PZ) * X ^ 9 + (-68 : PZ) * X ^ 8 + (192 : PZ) * X ^ 7 + (-374 : PZ) * X ^ 6 + (534 : PZ) * X ^ 5 + (-566 : PZ) * X ^ 4 + (406 : PZ) * X ^ 3 + (-178 : PZ) * X ^ 2 + (42 : PZ) * X + (-4 : PZ)) * cs := by
  linear_combination ((-2 : PZ) * X ^ 8 + (6 : PZ) * X ^ 7 + (-6 : PZ) * X ^ 6 + (2 : PZ) * X ^ 5) * eq_wN2_a + ((-4 : PZ) * X ^ 6) * cf_wN0_ad2 + ((-2 : PZ) * X ^ 4) * cf_wN1_ad1 + ((-3 : PZ) * X ^ 2 + (5 : PZ) * X + (-2 : PZ)) * cf_wN2_a + 0 * cs_eq

theorem cf_wN2_d1 : ((12 : PZ) * X ^ 8 + (-48 : PZ) * X ^ 7 + (72 : PZ) * X ^ 6 + (-48 : PZ) * X ^ 5 + (12 : PZ) * X ^ 4) * G 2 wN2_d1 = ((-48 : PZ) * X ^ 8 + (276 : PZ) * X ^ 7 + (-708 : PZ) * X ^ 6 + (1068 : PZ) * X ^ 5 + (-1104 : PZ) * X ^ 4 + (816 : PZ) * X ^ 3 + (-396 : PZ) * X ^ 2 + (108 : PZ) * X + (-12 : PZ)) + ((-12 : PZ) * X ^ 9 + (156 : PZ) * X ^ 8 + (-636 : PZ) * X ^ 7 + (1332 : PZ) * X ^ 6 + (-1776 : PZ) * X ^ 5 + (1680 : PZ) * X ^ 4 + (-1128 : PZ) * X ^ 3 + (492 : PZ) * X ^ 2 + (-120 : PZ) * X + (12 : PZ)) * cs := by
  linear_combination ((-6 : PZ) * X ^ 7 + (18 : PZ) * X ^ 6 + (-18 : PZ) * X ^ 5 + (6 : PZ) * X ^ 4) * eq_wN2_d1 + ((-12 : PZ) * X ^ 5) * cf_wN0_d1d2 + ((-3 : PZ) * X ^ 4 + (3 : PZ) * X ^ 3) * cf_wN1_d1 + ((-1 : PZ) * X ^ 2) * cf_wN1_d12 + ((6 : PZ) * X ^ 3 + (-12 : PZ) * X ^ 2 + (6 : PZ) * X) * cf_wN2_one + ((-6 : PZ) * X + (6 : PZ)) * cf_wN2_a + 0 * cs_eq

theorem cf_wC2_d1 : ((12 : PZ) * X ^ 9 + (-24 : PZ) * X ^ 8 + (12 : PZ) * X ^ 7) * G 2 wC2_d1 = ((12 : PZ) * X ^ 9 + (-144 : PZ) * X ^ 8 + (432 : PZ) * X ^ 7 + (-588 : PZ) * X ^ 6 + (672 : PZ) * X ^ 5 + (-888 : PZ) * X ^ 4 + (852 : PZ) * X ^ 3 + (-456 : PZ) * X ^ 2 + (120 : PZ) * X + (-12 : PZ)) + ((-60 : PZ) * X ^ 9 + (360 : PZ) * X ^ 8 + (-792 : PZ) * X ^ 7 + (972 : PZ) * X ^ 6 + (-1188 : PZ) * X ^ 5 + (1464 : PZ) * X ^ 4 + (-1212 : PZ) * X ^ 3 + (564 : PZ) * X ^ 2 + (-132 : PZ) * X + (12 : PZ)) * cs := by
  linear_combination ((6 : PZ) * X ^ 9 * cs + (-12 : PZ) * X ^ 8 * cs + (6 : PZ) * X ^ 7 * cs) * eq_wC2_d1 + ((12 : PZ) * X ^ 6 * cs) * cf_wC0_d1d2 + ((3 : PZ) * X ^ 4 * cs + (-3 : PZ) * X ^ 3 * cs) * cf_wC1_d1 + (X ^ 2 * cs) * cf_wC1_d12 + ((6 : PZ) * X ^ 4 * cs + (-12 : PZ) * X ^ 3 * cs + (6 : PZ) * X ^ 3 + (6 : PZ) * X ^ 2 * cs + (-6 : PZ) * X ^ 2) * cf_wN2_one + ((-6 : PZ) * X ^ 2 * cs + (6 : PZ) * X * cs + (-6 : PZ) * X) * cf_wN2_a + ((12 : PZ) * X ^ 9 * cs * G 2 wN2_one + (-12 : PZ) * X ^ 9 * cs * G 2 wN2_a + (-12 : PZ) * X ^ 9 * G 2 wC2_d1 + (12 : PZ) * X ^ 9 + (-24 : PZ) * X ^ 8 * cs * G 2 wN2_one + (24 : PZ) * X ^ 8 * cs * G 2 wN2_a + (12 : PZ) * X ^ 8 * G 2 wN2_one + (-12 : PZ) * X ^ 8 * G 2 wN2_a + (24 : PZ) * X ^ 8 * G 2 wC2_d1 + (-96 : PZ) * X ^ 8 + (12 : PZ) * X ^ 7 * cs * G 2 wN2_one + (-12 : PZ) * X ^ 7 * cs * G 2 wN2_a + (-24 : PZ) * X ^ 7 * G 2 wN2_one + (24 : PZ) * X ^ 7 * G 2 wN2_a + (-12 : PZ) * X ^ 7 * G 2 wC2_d1 + (240 : PZ) * X ^ 7 + (12 : PZ) * X ^ 6 * G 2 wN2_one + (-12 : PZ) * X ^ 6 * G 2 wN2_a + (-252 : PZ) * X ^ 6 + (240 : PZ) * X ^ 5 + (-444 : PZ) * X ^ 4 + (564 : PZ) * X ^ 3 + (-360 : PZ) * X ^ 2 + (108 : PZ) * X + (-12 : PZ)) * cs_eq

theorem cf_wC2_d12 : ((12 : PZ) * X ^ 11 + (-36 : PZ) * X ^ 10 + (36 : PZ) * X ^ 9 + (-12 : PZ) * X ^ 8) * G 2 wC2_d12 = ((-12 : PZ) * X ^ 11 + (276 : PZ) * X ^ 10 + (-1368 : PZ) * X ^ 9 + (2724 : PZ) * X ^ 8 + (-3468 : PZ) * X ^ 7 + (4560 : PZ) * X ^ 6 + (-6300 : PZ) * X ^ 5 + (6444 : PZ) * X ^ 4 + (-4104 : PZ) * X ^ 3 + (1524 : PZ) * X ^ 2 + (-300 : PZ) * X + (24 : PZ)) + ((84 : PZ) * X ^ 11 + (-852 : PZ) * X ^ 10 + (2880 : PZ) * X ^ 9 + (-4764 : PZ) * X ^ 8 + (6000 : PZ) * X ^ 7 + (-8196 : PZ) * X ^ 6 + (10524 : PZ) * X ^ 5 + (-9504 : PZ) * X ^ 4 + (5376 : PZ) * X ^ 3 + (-1800 : PZ) * X ^ 2 + (324 : PZ) * X + (-24 : PZ)) * cs := by
  linear_combination ((2 : PZ) * X ^ 11 * cs + (-6 : PZ) * X ^ 10 * cs + (6 : PZ) * X ^ 9 * cs + (-2 : PZ) * X ^ 8 * cs) * eq_wC2_d12 + ((12 : PZ) * X ^ 7 * cs) * cf_wC0_d12d2 + (X ^ 6 * cs + (-2 : PZ) * X ^ 5 * cs + X ^ 4 * cs) * cf_wC1_d1 + (X ^ 4 * cs + (-1 : PZ) * X ^ 3 * cs) * cf_wC1_d12 + (X ^ 2 * cs) * cf_wC1_d13 + ((-6 : PZ) * X ^ 6 * cs + (18 : PZ) * X ^ 5 * cs + (-6 : PZ) * X ^ 5 + (-18 : PZ) * X ^ 4 * cs + (12 : PZ) * X ^ 4 + (6 : PZ) * X ^ 3 * cs + (-6 : PZ) * X ^ 3) * cf_wN2_one + ((12 : PZ) * X ^ 4 * cs + (-24 : PZ) * X ^ 3 * cs + (12 : PZ) * X ^ 3 + (12 : PZ) * X ^ 2 * cs + (-12 : PZ) * X ^ 2) * cf_wN2_a + ((-6 : PZ) * X ^ 2 * cs + (6 : PZ) * X * cs + (-6 : PZ) * X) * cf_wN2_a2 + ((-12 : PZ) * X ^ 11 * cs * G 2 wN2_one + (24 : PZ) * X ^ 11 * cs * G 2 wN2_a + (-12 : PZ) * X ^ 11 * cs * G 2 wN2_a2 + (-12 : PZ) * X ^ 11 * G 2 wC2_d12 + (-12 : PZ) * X ^ 11 + (36 : PZ) * X ^ 10 * cs * G 2 wN2_one + (-72 : PZ) * X ^ 10 * cs * G 2 wN2_a + (36 : PZ) * X ^ 10 * cs * G 2 wN2_a2 + (-12 : PZ) * X ^ 10 * G 2 wN2_one + (24 : PZ) * X ^ 10 * G 2 wN2_a + (-12 : PZ) * X ^ 10 * G 2 wN2_a2 + (36 : PZ) * X ^ 10 * G 2 wC2_d12 + (204 : PZ) * X ^ 10 + (-36 : PZ) * X ^ 9 * cs * G 2 wN2_one + (72 : PZ) * X ^ 9 * cs * G 2 wN2_a + (-36 : PZ) * X ^ 9 * cs * G 2 wN2_a2 + (36 : PZ) * X ^ 9 * G 2 wN2_one + (-72 : PZ) * X ^ 9 * G 2 wN2_a + (36 : PZ) * X ^ 9 * G 2 wN2_a2 + (-36 : PZ) * X ^ 9 * G 2 wC2_d12 + (-840 : PZ) * X ^ 9 + (12 : PZ) * X ^ 8 * cs * G 2 wN2_one + (-24 : PZ) * X ^ 8 * cs * G 2 wN2_a + (12 : PZ) * X ^ 8 * cs * G 2 wN2_a2 + (-36 : PZ) * X ^ 8 * G 2 wN2_one + (72 : PZ) * X ^ 8 * G 2 wN2_a + (-36 : PZ) * X ^ 8 * G 2 wN2_a2 + (12 : PZ) * X ^ 8 * G 2 wC2_d12 + (1332 : PZ) * X ^ 8 + (12 : PZ) * X ^ 7 * G 2 wN2_one + (-24 : PZ) * X ^ 7 * G 2 wN2_a + (12 : PZ) * X ^ 7 * G 2 wN2_a2 + (-1116 : PZ) * X ^ 7 + (1380 : PZ) * X ^ 6 + (-2952 : PZ) * X ^ 5 + (4020 : PZ) * X ^ 4 + (-3036 : PZ) * X ^ 3 + (1272 : PZ) * X ^ 2 + (-276 : PZ) * X + (24 : PZ)) * cs_eq

theorem cf_wN3_one : ((12 : PZ) * X ^ 8 + (-24 : PZ) * X ^ 7 + (12 : PZ) * X ^ 6) * G 3 wN3_one = ((12 : PZ) * X ^ 9 + (-12 : PZ) * X ^ 8 + (-180 : PZ) * X ^ 7 + (600 : PZ) * X ^ 6 + (-696 : PZ) * X ^ 5 + (144 : PZ) * X ^ 4 + (372 : PZ) * X ^ 3 + (-336 : PZ) * X ^ 2 + (108 : PZ) * X + (-12 : PZ)) + ((-24 : PZ) * X ^ 9 + (-36 : PZ) * X ^ 8 + (480 : PZ) * X ^ 7 + (-1080 : PZ) * X ^ 6 + (912 : PZ) * X ^ 5 + (48 : PZ) * X ^ 4 + (-624 : PZ) * X ^ 3 + (432 : PZ) * X ^ 2 + (-120 : PZ) * X + (12 : PZ)) * cs := by
  linear_combination ((12 : PZ) * X ^ 8 + (-24 : PZ) * X ^ 7 + (12 : PZ) * X ^ 6) * eq_wC3_one + (1 : PZ) * ((12 : PZ) * X ^ 8 + (-24 : PZ) * X ^ 7 + (12 : PZ) * X ^ 6) * zs_3 + ((12 : PZ) * X ^ 2) * cf_wC0_d3 + ((6 : PZ) * X) * cf_wC1_d2 + ((1 : PZ)) * cf_wC2_d1 + 0 * cs_eq

theorem cf_wC2_d2 : ((12 : PZ) * X ^ 12 + (-48 : PZ) * X ^ 11 + (72 : PZ) * X ^ 10 + (-48 : PZ) * X ^ 9 + (12 : PZ) * X ^ 8) * G 2 wC2_d2 = ((-12 : PZ) * X ^ 12 + (312 : PZ) * X ^ 11 + (-1776 : PZ) * X ^ 10 + (5232 : PZ) * X ^ 9 + (-10308 : PZ) * X ^ 8 + (15492 : PZ) * X ^ 7 + (-18228 : PZ) * X ^ 6 + (16092 : PZ) * X ^ 5 + (-10104 : PZ) * X ^ 4 + (4296 : PZ) * X ^ 3 + (-1164 : PZ) * X ^ 2 + (180 : PZ) * X + (-12 : PZ)) + ((96 : PZ) * X ^ 12 + (-996 : PZ) * X ^ 11 + (4236 : PZ) * X ^ 10 + (-10656 : PZ) * X ^ 9 + (19104 : PZ) * X ^ 8 + (-26676 : PZ) * X ^ 7 + (29004 : PZ) * X ^ 6 + (-23496 : PZ) * X ^ 5 + (13536 : PZ) * X ^ 4 + (-5304 : PZ) * X ^ 3 + (1332 : PZ) * X ^ 2 + (-192 : PZ) * X + (12 : PZ)) * cs := by
  linear_combination ((6 : PZ) * X ^ 12 * cs + (-24 : PZ) * X ^ 11 * cs + (36 : PZ) * X ^ 10 * cs + (-24 : PZ) * X ^ 9 * cs + (6 : PZ) * X ^ 8 * cs) * eq_wC2_d2 + ((-12 : PZ) * X ^ 11 * cs + (6 : PZ) * X ^ 11 + (54 : PZ) * X ^ 10 * cs + (-30 : PZ) * X ^ 10 + (-96 : PZ) * X ^ 9 * cs + (60 : PZ) * X ^ 9 + (84 : PZ) * X ^ 8 * cs + (-60 : PZ) * X ^ 8 + (-36 : PZ) * X ^ 7 * cs + (30 : PZ) * X ^ 7 + (6 : PZ) * X ^ 6 * cs + (-6 : PZ) * X ^ 6) * cf_wN2_I1 + ((6 : PZ) * X ^ 8 * cs + (-18 : PZ) * X ^ 7 * cs + (18 : PZ) * X ^ 6 * cs + (-6 : PZ) * X ^ 5 * cs) * cf_wC0_d2 + ((6 : PZ) * X ^ 7 * cs + (-18 : PZ) * X ^ 6 * cs + (18 : PZ) * X ^ 5 * cs + (-6 : PZ) * X ^ 4 * cs) * cf_wC0_d22 + (X ^ 12 * cs + (-5 : PZ) * X ^ 11 * cs + X ^ 11 + (10 : PZ) * X ^ 10 * cs + (-4 : PZ) * X ^ 10 + (-10 : PZ) * X ^ 9 * cs + (6 : PZ) * X ^ 9 + (5 : PZ) * X ^ 8 * cs + (-4 : PZ) * X ^ 8 + (-1 : PZ) * X ^ 7 * cs + X ^ 7) * cf_wN2_d1I1 + ((24 : PZ) * X ^ 6 * cs + (-12 : PZ) * X ^ 6 + (-84 : PZ) * X ^ 5 * cs + (48 : PZ) * X ^ 5 + (108 : PZ) * X ^ 4 * cs + (-72 : PZ) * X ^ 4 + (-60 : PZ) * X ^ 3 * cs + (48 : PZ) * X ^ 3 + (12 : PZ) * X ^ 2 * cs + (-12 : PZ) * X ^ 2) * cf_wN2_one + ((-12 : PZ) * X ^ 4 * cs + (6 : PZ) * X ^ 4 + (30 : PZ) * X ^ 3 * cs + (-18 : PZ) * X ^ 3 + (-24 : PZ) * X ^ 2 * cs + (18 : PZ) * X ^ 2 + (6 : PZ) * X * cs + (-6 : PZ) * X) * cf_wN2_a + ((-1 : PZ) * X ^ 4 * cs + X ^ 3 * cs + (-1 : PZ) * X ^ 3) * cf_wN2_d1 + ((24 : PZ) * X ^ 12 * cs ^ 2 * G 2 wN2_one + (-12 : PZ) * X ^ 12 * cs ^ 2 * G 2 wN2_I1 + (-12 : PZ) * X ^ 12 * cs ^ 2 * G 2 wN2_a + (12 : PZ) * X ^ 12 * cs * G 2 wN2_d1I1 + (-12 : PZ) * X ^ 12 * cs * G 2 wN2_d1 + (-12 : PZ) * X ^ 12 * G 2 wC2_d2 + (-12 : PZ) * X ^ 12 + (-96 : PZ) * X ^ 11 * cs ^ 2 * G 2 wN2_one + (48 : PZ) * X ^ 11 * cs ^ 2 * G 2 wN2_I1 + (48 : PZ) * X ^ 11 * cs ^ 2 * G 2 wN2_a + (24 : PZ) * X ^ 11 * cs * G 2 wN2_one + (-12 : PZ) * X ^ 11 * cs * G 2 wN2_I1 + (-48 : PZ) * X ^ 11 * cs * G 2 wN2_d1I1 + (-12 : PZ) * X ^ 11 * cs * G 2 wN2_a + (48 : PZ) * X ^ 11 * cs * G 2 wN2_d1 + (-24 : PZ) * X ^ 11 * G 2 wN2_one + (12 : PZ) * X ^ 11 * G 2 wN2_I1 + (12 : PZ) * X ^ 11 * G 2 wN2_d1I1 + (12 : PZ) * X ^ 11 * G 2 wN2_a + (-12 : PZ) * X ^ 11 * G 2 wN2_d1 + (48 : PZ) * X ^ 11 * G 2 wC2_d2 + (192 : PZ) * X ^ 11 + (144 : PZ) * X ^ 10 * cs ^ 2 * G 2 wN2_one + (-72 : PZ) * X ^ 10 * cs ^ 2 * G 2 wN2_I1 + (-72 : PZ) * X ^ 10 * cs ^ 2 * G 2 wN2_a + (-96 : PZ) * X ^ 10 * cs * G 2 wN2_one + (48 : PZ) * X ^ 10 * cs * G 2 wN2_I1 + (72 : PZ) * X ^ 10 * cs * G 2 wN2_d1I1 + (48 : PZ) * X ^ 10 * cs * G 2 wN2_a + (-72 : PZ) * X ^ 10 * cs * G 2 wN2_d1 + (120 : PZ) * X ^ 10 * G 2 wN2_one + (-60 : PZ) * X ^ 10 * G 2 wN2_I1 + (-48 : PZ) * X ^ 10 * G 2 wN2_d1I1 + (-60 : PZ) * X ^ 10 * G 2 wN2_a + (48 : PZ) * X ^ 10 * G 2 wN2_d1 + (-72 : PZ) * X ^ 10 * G 2 wC2_d2 + (-1020 : PZ) * X ^ 10 + (-96 : PZ) * X ^ 9 * cs ^ 2 * G 2 wN2_one + (48 : PZ) * X ^ 9 * cs ^ 2 * G 2 wN2_I1 + (48 : PZ) * X ^ 9 * cs ^ 2 * G 2 wN2_a + (144 : PZ) * X ^ 9 * cs * G 2 wN2_one + (-72 : PZ) * X ^ 9 * cs * G 2 wN2_I1 + (-48 : PZ) * X ^ 9 * cs * G 2 wN2_d1I1 + (-72 : PZ) * X ^ 9 * cs * G 2 wN2_a + (48 : PZ) * X ^ 9 * cs * G 2 wN2_d1 + (-240 : PZ) * X ^ 9 * G 2 wN2_one + (120 : PZ) * X ^ 9 * G 2 wN2_I1 + (72 : PZ) * X ^ 9 * G 2 wN2_d1I1 + (120 : PZ) * X ^ 9 * G 2 wN2_a + (-72 : PZ) * X ^ 9 * G 2 wN2_d1 + (48 : PZ) * X ^ 9 * G 2 wC2_d2 + (3036 : PZ) * X ^ 9 + (24 : PZ) * X ^ 8 * cs ^ 2 * G 2 wN2_one + (-12 : PZ) * X ^ 8 * cs ^ 2 * G 2 wN2_I1 + (-12 : PZ) * X ^ 8 * cs ^ 2 * G 2 wN2_a + (-96 : PZ) * X ^ 8 * cs * G 2 wN2_one + (48 : PZ) * X ^ 8 * cs * G 2 wN2_I1 + (12 : PZ) * X ^ 8 * cs * G 2 wN2_d1I1 + (48 : PZ) * X ^ 8 * cs * G 2 wN2_a + (-12 : PZ) * X ^ 8 * cs * G 2 wN2_d1 + (240 : PZ) * X ^ 8 * G 2 wN2_one + (-120 : PZ) * X ^ 8 * G 2 wN2_I1 + (-48 : PZ) * X ^ 8 * G 2 wN2_d1I1 + (-120 : PZ) * X ^ 8 * G 2 wN2_a + (48 : PZ) * X ^ 8 * G 2 wN2_d1 + (-12 : PZ) * X ^ 8 * G 2 wC2_d2 + (-6276 : PZ) * X ^ 8 + (24 : PZ) * X ^ 7 * cs * G 2 wN2_one + (-12 : PZ) * X ^ 7 * cs * G 2 wN2_I1 + (-12 : PZ) * X ^ 7 * cs * G 2 wN2_a + (-120 : PZ) * X ^ 7 * G 2 wN2_one + (60 : PZ) * X ^ 7 * G 2 wN2_I1 + (12 : PZ) * X ^ 7 * G 2 wN2_d1I1 + (60 : PZ) * X ^ 7 * G 2 wN2_a + (-12 : PZ) * X ^ 7 * G 2 wN2_d1 + (10056 : PZ) * X ^ 7 + (24 : PZ) * X ^ 6 * G 2 wN2_one + (-12 : PZ) * X ^ 6 * G 2 wN2_I1 + (-12 : PZ) * X ^ 6 * G 2 wN2_a + (-12636 : PZ) * X ^ 6 + (11868 : PZ) * X ^ 5 + (-7896 : PZ) * X ^ 4 + (3552 : PZ) * X ^ 3 + (-1020 : PZ) * X ^ 2 + (168 : PZ) * X + (-12 : PZ)) * cs_eq

theorem cf_wN3_a : ((12 : PZ) * X ^ 11 + (-48 : PZ) * X ^ 10 + (72 : PZ) * X ^ 9 + (-48 : PZ) * X ^ 8 + (12 : PZ) * X ^ 7) * G 3 wN3_a = ((96 : PZ) * X ^ 11 + (-468 : PZ) * X ^ 10 + (876 : PZ) * X ^ 9 + (-480 : PZ) * X ^ 8 + (-732 : PZ) * X ^ 7 + (1236 : PZ) * X ^ 6 + (-204 : PZ) * X ^ 5 + (-1044 : PZ) * X ^ 4 + (1164 : PZ) * X ^ 3 + (-564 : PZ) * X ^ 2 + (132 : PZ) * X + (-12 : PZ)) + ((36 : PZ) * X ^ 12 + (-312 : PZ) * X ^ 11 + (984 : PZ) * X ^ 10 + (-1344 : PZ) * X ^ 9 + (240 : PZ) * X ^ 8 + (1560 : PZ) * X ^ 7 + (-1632 : PZ) * X ^ 6 + (-312 : PZ) * X ^ 5 + (1848 : PZ) * X ^ 4 + (-1620 : PZ) * X ^ 3 + (684 : PZ) * X ^ 2 + (-144 : PZ) * X + (12 : PZ)) * cs := by
  linear_combination ((-12 : PZ) * X ^ 10 + (48 : PZ) * X ^ 9 + (-72 : PZ) * X ^ 8 + (48 : PZ) * X ^ 7 + (-12 : PZ) * X ^ 6) * eq_wN3_one + ((-12 : PZ) * X ^ 8 + (12 : PZ) * X ^ 7) * cf_wN0_d3 + ((-6 : PZ) * X ^ 6 + (6 : PZ) * X ^ 5) * cf_wN1_d2 + ((-1 : PZ) * X ^ 3) * cf_wN2_d1 + (X ^ 2 + (-2 : PZ) * X + (1 : PZ)) * cf_wN3_one + 0 * cs_eq

theorem cf_wC3_d1 : ((24 : PZ) * X ^ 13 + (-96 : PZ) * X ^ 12 + (144 : PZ) * X ^ 11 + (-96 : PZ) * X ^ 10 + (24 : PZ) * X ^ 9) * G 3 wC3_d1 = ((96 : PZ) * X ^ 13 + (-336 : PZ) * X ^ 12 + (-936 : PZ) * X ^ 11 + (7752 : PZ) * X ^ 10 + (-21216 : PZ) * X ^ 9 + (32904 : PZ) * X ^ 8 + (-30576 : PZ) * X ^ 7 + (13920 : PZ) * X ^ 6 + (2952 : PZ) * X ^ 5 + (-8640 : PZ) * X ^ 4 + (5688 : PZ) * X ^ 3 + (-1920 : PZ) * X ^ 2 + (336 : PZ) * X + (-24 : PZ)) + ((24 : PZ) * X ^ 14 + (-288 : PZ) * X ^ 13 + (312 : PZ) * X ^ 12 + (3864 : PZ) * X ^ 11 + (-18240 : PZ) * X ^ 10 + (40464 : PZ) * X ^ 9 + (-53808 : PZ) * X ^ 8 + (42672 : PZ) * X ^ 7 + (-14136 : PZ) * X ^ 6 + (-8400 : PZ) * X ^ 5 + (12960 : PZ) * X ^ 4 + (-7320 : PZ) * X ^ 3 + (2232 : PZ) * X ^ 2 + (-360 : PZ) * X + (24 : PZ)) * cs := by
  linear_combination ((12 : PZ) * X ^ 13 * cs + (-48 : PZ) * X ^ 12 * cs + (72 : PZ) * X ^ 11 * cs + (-48 : PZ) * X ^ 10 * cs + (12 : PZ) * X ^ 9 * cs) * eq_wC3_d1 + ((24 : PZ) * X ^ 9 * cs + (-24 : PZ) * X ^ 8 * cs) * cf_wC0_d1d3 + ((12 : PZ) * X ^ 7 * cs + (-12 : PZ) * X ^ 6 * cs) * cf_wC1_d1d2 + (X ^ 5 * cs + (-2 : PZ) * X ^ 4 * cs + X ^ 3 * cs) * cf_wC2_d1 + (X ^ 3 * cs + (-1 : PZ) * X ^ 2 * cs) * cf_wC2_d12 + ((2 : PZ) * X ^ 5 * cs + (-6 : PZ) * X ^ 4 * cs + (2 : PZ) * X ^ 4 + (6 : PZ) * X ^ 3 * cs + (-4 : PZ) * X ^ 3 + (-2 : PZ) * X ^ 2 * cs + (2 : PZ) * X ^ 2) * cf_wN3_one + ((-2 : PZ) * X ^ 2 * cs + (2 : PZ) * X * cs + (-2 : PZ) * X) * cf_wN3_a + ((24 : PZ) * X ^ 13 * cs * G 3 wN3_one + (-24 : PZ) * X ^ 13 * cs * G 3 wN3_a + (-24 : PZ) * X ^ 13 * G 3 wC3_d1 + (72 : PZ) * X ^ 13 + (-96 : PZ) * X ^ 12 * cs * G 3 wN3_one + (96 : PZ) * X ^ 12 * cs * G 3 wN3_a + (24 : PZ) * X ^ 12 * G 3 wN3_one + (-24 : PZ) * X ^ 12 * G 3 wN3_a + (96 : PZ) * X ^ 12 * G 3 wC3_d1 + (-72 : PZ) * X ^ 12 + (144 : PZ) * X ^ 11 * cs * G 3 wN3_one + (-144 : PZ) * X ^ 11 * cs * G 3 wN3_a + (-96 : PZ) * X ^ 11 * G 3 wN3_one + (96 : PZ) * X ^ 11 * G 3 wN3_a + (-144 : PZ) * X ^ 11 * G 3 wC3_d1 + (-1584 : PZ) * X ^ 11 + (-96 : PZ) * X ^ 10 * cs * G 3 wN3_one + (96 : PZ) * X ^ 10 * cs * G 3 wN3_a + (144 : PZ) * X ^ 10 * G 3 wN3_one + (-144 : PZ) * X ^ 10 * G 3 wN3_a + (96 : PZ) * X ^ 10 * G 3 wC3_d1 + (7608 : PZ) * X ^ 10 + (24 : PZ) * X ^ 9 * cs * G 3 wN3_one + (-24 : PZ) * X ^ 9 * cs * G 3 wN3_a + (-96 : PZ) * X ^ 9 * G 3 wN3_one + (96 : PZ) * X ^ 9 * G 3 wN3_a + (-24 : PZ) * X ^ 9 * G 3 wC3_d1 + (-18024 : PZ) * X ^ 9 + (24 : PZ) * X ^ 8 * G 3 wN3_one + (-24 : PZ) * X ^ 8 * G 3 wN3_a + (27168 : PZ) * X ^ 8 + (-26880 : PZ) * X ^ 7 + (15384 : PZ) * X ^ 6 + (-1440 : PZ) * X ^ 5 + (-5184 : PZ) * X ^ 4 + (4296 : PZ) * X ^ 3 + (-1632 : PZ) * X ^ 2 + (312 : PZ) * X + (-24 : PZ)) * cs_eq

theorem cf_wN4_one : ((24 : PZ) * X ^ 12 + (-96 : PZ) * X ^ 11 + (144 : PZ) * X ^ 10 + (-96 : PZ) * X ^ 9 + (24 : PZ) * X ^ 8) * G 4 wN4_one = ((-48 : PZ) * X ^ 13 + (1272 : PZ) * X ^ 12 + (-7152 : PZ) * X ^ 11 + (20448 : PZ) * X ^ 10 + (-38016 : PZ) * X ^ 9 + (51096 : PZ) * X ^ 8 + (-50064 : PZ) * X ^ 7 + (32784 : PZ) * X ^ 6 + (-10680 : PZ) * X ^ 5 + (-2040 : PZ) * X ^ 4 + (3696 : PZ) * X ^ 3 + (-1584 : PZ) * X ^ 2 + (312 : PZ) * X + (-24 : PZ)) + ((24 : PZ) * X ^ 14 + (336 : PZ) * X ^ 13 + (-4032 : PZ) * X ^ 12 + (16896 : PZ) * X ^ 11 + (-40968 : PZ) * X ^ 10 + (68328 : PZ) * X ^ 9 + (-83832 : PZ) * X ^ 8 + (74328 : PZ) * X ^ 7 + (-42672 : PZ) * X ^ 6 + (10392 : PZ) * X ^ 5 + (4656 : PZ) * X ^ 4 + (-5016 : PZ) * X ^ 3 + (1872 : PZ) * X ^ 2 + (-336 : PZ) * X + (24 : PZ)) * cs := by
  linear_combination ((24 : PZ) * X ^ 12 + (-96 : PZ) * X ^ 11 + (144 : PZ) * X ^ 10 + (-96 : PZ) * X ^ 9 + (24 : PZ) * X ^ 8) * eq_wC4_one + (1 : PZ) * ((24 : PZ) * X ^ 12 + (-96 : PZ) * X ^ 11 + (144 : PZ) * X ^ 10 + (-96 : PZ) * X ^ 9 + (24 : PZ) * X ^ 8) * zs_4 + ((24 : PZ) * X ^ 4 + (-24 : PZ) * X ^ 3) * cf_wC0_d4 + ((12 : PZ) * X ^ 3 + (-12 : PZ) * X ^ 2) * cf_wC1_d3 + ((2 : PZ) * X) * cf_wC2_d2 + ((1 : PZ)) * cf_wC3_d1 + 0 * cs_eq



open Finset PowerSeries


noncomputable def csq : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) cs

theorem csq_eq : csq = 1 + X * csq ^ 2 := by
  have := congrArg (PowerSeries.map (Int.castRingHom ℚ)) cs_eq
  simpa [csq, map_add, map_mul, map_pow] using this

theorem E5_one (k : ℕ) (L : ℕ) :
    E5 k (fun _ _ _ _ _ => (1 : PZ)) L = C ((cnt k w1 (fun _ => 1) L : ℕ) : ℤ) := by
  rw [map_natCast]
  unfold E5 cnt
  push_cast
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> simp [w1]

theorem coeff_G1 (k n : ℕ) :
    coeff n (G k (fun _ _ _ _ _ => (1 : PZ))) = (cnt k w1 (fun _ => 1) n : ℤ) := by
  unfold G
  simp only [E5_one]
  exact D_const (fun L => ((cnt k w1 (fun _ => 1) L : ℕ) : ℤ)) n

theorem W_eq (W : PowerSeries ℚ) (hW : W ^ 2 = 1 - 4 * X) (h0 : constantCoeff W = 1) :
    W = 1 - 2 * X * csq := by
  have hV2 : (1 - 2 * X * csq) ^ 2 = 1 - 4 * X := by linear_combination (-4 * X) * csq_eq
  have hm : (W - (1 - 2 * X * csq)) * (W + (1 - 2 * X * csq)) = 0 := by
    linear_combination hW - hV2
  have hne : W + (1 - 2 * X * csq) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [h0] at this <;> norm_num at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 hm).resolve_right hne)

theorem W_ex : ∃ W : PowerSeries ℚ, W ^ 2 = 1 - 4 * PowerSeries.X ∧ PowerSeries.constantCoeff W = 1 :=
  ⟨1 - 2 * X * csq, by linear_combination (-4 * X) * csq_eq, by simp⟩

theorem map_G3 : PowerSeries.map (Int.castRingHom ℚ) (G 3 wN3_one) =
    PowerSeries.mk fun n => ((cnt 3 w1 (fun _ => 1) n : ℕ) : ℚ) := by
  ext n; rw [coeff_map, coeff_mk]; unfold wN3_one; rw [coeff_G1]; simp

theorem map_G4 : PowerSeries.map (Int.castRingHom ℚ) (G 4 wN4_one) =
    PowerSeries.mk fun n => ((cnt 4 w1 (fun _ => 1) n : ℕ) : ℚ) := by
  ext n; rw [coeff_map, coeff_mk]; unfold wN4_one; rw [coeff_G1]; simp

theorem col3 (W : PowerSeries ℚ) (hW : W ^ 2 = 1 - 4 * X) (h0 : constantCoeff W = 1) :
    2 * X ^ 7 * PowerSeries.map (Int.castRingHom ℚ) (G 3 wN3_one) = (1 - 10 * X + 33 * X ^ 2 - 32 * X ^ 3 - 31 * X ^ 4 + 70 * X ^ 5 - 35 * X ^ 6 + 2 * X ^ 8 : PowerSeries ℚ) + (-1 + 8 * X - 19 * X ^ 2 + 6 * X ^ 3 + 27 * X ^ 4 - 28 * X ^ 5 + 7 * X ^ 6 + 2 * X ^ 7) * W := by
  rw [W_eq W hW h0]
  have hc := congrArg (PowerSeries.map (Int.castRingHom ℚ)) cf_wN3_one
  simp only [map_mul, map_add, map_sub, map_pow, map_X, map_neg, map_one, map_ofNat, map_natCast, map_intCast] at hc
  change _ = _ + _ * csq at hc
  have key : ((((6 : PowerSeries ℚ) * X ^ 2 + (-12 : PowerSeries ℚ) * X + (6 : PowerSeries ℚ)) : PowerSeries ℚ)) * (2 * X ^ 7 * PowerSeries.map (Int.castRingHom ℚ) (G 3 wN3_one) -
      ((1 - 10 * X + 33 * X ^ 2 - 32 * X ^ 3 - 31 * X ^ 4 + 70 * X ^ 5 - 35 * X ^ 6 + 2 * X ^ 8 : PowerSeries ℚ) + (-1 + 8 * X - 19 * X ^ 2 + 6 * X ^ 3 + 27 * X ^ 4 - 28 * X ^ 5 + 7 * X ^ 6 + 2 * X ^ 7) * (1 - 2 * X * csq))) = 0 := by
    linear_combination X * hc
  have hne : ((((6 : PowerSeries ℚ) * X ^ 2 + (-12 : PowerSeries ℚ) * X + (6 : PowerSeries ℚ)) : PowerSeries ℚ)) ≠ 0 := by
    intro h; have := congrArg constantCoeff h
    simp only [map_add, map_mul, map_pow, map_neg, constantCoeff_X, map_ofNat, map_zero] at this; norm_num at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hne)

theorem col4 (W : PowerSeries ℚ) (hW : W ^ 2 = 1 - 4 * X) (h0 : constantCoeff W = 1) :
    2 * X ^ 9 * PowerSeries.map (Int.castRingHom ℚ) (G 4 wN4_one) = (1 - 12 * X + 50 * X ^ 2 - 65 * X ^ 3 - 107 * X ^ 4 + 437 * X ^ 5 - 588 * X ^ 6 + 492 * X ^ 7 - 314 * X ^ 8 + 108 * X ^ 9 - 3 * X ^ 10 : PowerSeries ℚ) + (-1 + 10 * X - 32 * X ^ 2 + 17 * X ^ 3 + 107 * X ^ 4 - 245 * X ^ 5 + 256 * X ^ 6 - 192 * X ^ 7 + 102 * X ^ 8 - 18 * X ^ 9 - X ^ 10) * W := by
  rw [W_eq W hW h0]
  have hc := congrArg (PowerSeries.map (Int.castRingHom ℚ)) cf_wN4_one
  simp only [map_mul, map_add, map_sub, map_pow, map_X, map_neg, map_one, map_ofNat, map_natCast, map_intCast] at hc
  change _ = _ + _ * csq at hc
  have key : ((((12 : PowerSeries ℚ) * X ^ 4 + (-48 : PowerSeries ℚ) * X ^ 3 + (72 : PowerSeries ℚ) * X ^ 2 + (-48 : PowerSeries ℚ) * X + (12 : PowerSeries ℚ)) : PowerSeries ℚ)) * (2 * X ^ 9 * PowerSeries.map (Int.castRingHom ℚ) (G 4 wN4_one) -
      ((1 - 12 * X + 50 * X ^ 2 - 65 * X ^ 3 - 107 * X ^ 4 + 437 * X ^ 5 - 588 * X ^ 6 + 492 * X ^ 7 - 314 * X ^ 8 + 108 * X ^ 9 - 3 * X ^ 10 : PowerSeries ℚ) + (-1 + 10 * X - 32 * X ^ 2 + 17 * X ^ 3 + 107 * X ^ 4 - 245 * X ^ 5 + 256 * X ^ 6 - 192 * X ^ 7 + 102 * X ^ 8 - 18 * X ^ 9 - X ^ 10) * (1 - 2 * X * csq))) = 0 := by
    linear_combination X * hc
  have hne : ((((12 : PowerSeries ℚ) * X ^ 4 + (-48 : PowerSeries ℚ) * X ^ 3 + (72 : PowerSeries ℚ) * X ^ 2 + (-48 : PowerSeries ℚ) * X + (12 : PowerSeries ℚ)) : PowerSeries ℚ)) ≠ 0 := by
    intro h; have := congrArg constantCoeff h
    simp only [map_add, map_mul, map_pow, map_neg, constantCoeff_X, map_ofNat, map_zero] at this; norm_num at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hne)



theorem F_eq3 : F 3 = PowerSeries.map (Int.castRingHom ℚ) (G 3 wN3_one) := by
  rw [map_G3]; ext n; simp only [F, PowerSeries.coeff_mk]; rw [T, count_eq]

theorem F_eq4 : F 4 = PowerSeries.map (Int.castRingHom ℚ) (G 4 wN4_one) := by
  rw [map_G4]; ext n; simp only [F, PowerSeries.coeff_mk]; rw [T, count_eq]

theorem cols34 (W : PowerSeries ℚ) (hW : W ^ 2 = 1 - 4 * PowerSeries.X)
    (h0 : PowerSeries.constantCoeff W = 1) :
    2 * PowerSeries.X ^ 7 * F 3 = OMA.S_oeis_a138159_c2.P3 + OMA.S_oeis_a138159_c2.Q3 * W ∧
      2 * PowerSeries.X ^ 9 * F 4 = OMA.S_oeis_a138159_c2.P4 + OMA.S_oeis_a138159_c2.Q4 * W := by
  unfold OMA.S_oeis_a138159_c2.P3 OMA.S_oeis_a138159_c2.Q3 OMA.S_oeis_a138159_c2.P4 OMA.S_oeis_a138159_c2.Q4
  rw [F_eq3, F_eq4]
  exact ⟨col3 W hW h0, col4 W hW h0⟩

end OMA.P_oeis_a138159_c2

open OMA.P_oeis_a138159_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a138159_c2.main := by
  refine ⟨fun n k hk => ?_, fun n => ?_, fun n => ?_, catalan_col, noonan, noonan', fulmek,
    two_small, W_ex, cols34, fun n => ?_, parent⟩
  · rw [choose3] at hk
    rw [T, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _; have := occ_le n p; omega
  · rw [choose3, T, Finset.card_pos]
    exact ⟨Fin.revPerm, by simp [occ_rev]⟩
  · rw [choose3]; exact row_sum n
  · rw [choose3, mean_k]
    have h := mean n
    have h3 := choose3 n
    have h6 : n * (n - 1) * (n - 2) = 6 * n.choose 3 := by
      have := Nat.descFactorial_eq_factorial_mul_choose n 3
      simp [Nat.descFactorial, Nat.factorial] at this; rw [← this]; ring
    rw [h6]; linarith
