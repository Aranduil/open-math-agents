import OMAReductions.R_OeisA109671_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Problem: OeisA109671.conjecture.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: @walterreade for the split in receipt 164678.
-- Uses: @Haruzame0 and @amp2600 for the power-of-two anchors, following Daniel Larsen.
-- Uses: @chrisneeley for the verified row construction and lookup lemmas.
-- The witnesses and variable prefix lengths below are new for this interval.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63d782740a8165ef3853879f8073ce7e0bd37966/proofs/OeisA109671.conjecture.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/367366
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/109704
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/29672
-- Source: https://oeis.org/A109671

/-!
# Occurrences of values congruent to 2 modulo three in the next 300 integers

At level k, keep only the prefix needed to recover the next level. Each needed
child takes its even entry from its parent and its odd entry from the recursion.
For all 100 values the table below certifies an occurrence at index 2^k + j.
-/

namespace OMA.P_OeisA109671_conjecture_R1_H2_R1_H2_R1_H2_R1_H1

open OeisA109671
open OMA.R_OeisA109671_conjecture_R1 (a_even a_odd)
open private firstValue oddAnchor evenAnchor from OMAReductions.R_OeisA109671_conjecture_R1_H2_R1

private def needed (k : ℕ) : ℕ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 5, 10, 20, 39, 78, 156, 311, 622, 1047, 1351, 2061, 1385, 2190] : List ℕ).getD k 0

private def stepA (p h : ℕ) : ℕ :=
  if p > h then p - h else p + h

private def aPow2m1 (k : ℕ) : ℕ :=
  if k % 2 = 1 then 3 ^ ((k - 1) / 2) else 2 * 3 ^ (k / 2 - 1)

private lemma aPow2m1_eq (k : ℕ) (hk : 0 < k) : a (2 ^ k - 1) = aPow2m1 k := by
  unfold aPow2m1
  by_cases hodd : k % 2 = 1
  · rw [if_pos hodd]
    have hk' : k = 2 * ((k - 1) / 2) + 1 := by omega
    conv_lhs => rw [hk']
    exact oddAnchor ((k - 1) / 2)
  · rw [if_neg hodd]
    have hk' : k = 2 * (k / 2 - 1) + 2 := by omega
    conv_lhs => rw [hk']
    exact evenAnchor (k / 2 - 1)

private def nextRowAux : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, p =>
    let y := stepA p x
    x :: y :: nextRowAux xs y

private lemma nextRowAux_spec (k : ℕ) (hk : 0 < k) :
    ∀ (prev : List ℕ) (off : ℕ),
      (∀ i (hi : i < prev.length), prev[i] = a (2 ^ (k - 1) + (off + i))) →
      ∀ p, p = a (2 ^ k + 2 * off - 1) →
      ∀ j (hj : j < (nextRowAux prev p).length),
        (nextRowAux prev p)[j] = a (2 ^ k + (2 * off + j)) := by
  intro prev
  induction prev with
  | nil =>
    intro off _ p _ j hj
    simp [nextRowAux] at hj
  | cons x xs ih =>
    intro off hprev p hp j hj
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ k' => simp [pow_succ']
    have hx : x = a (2 ^ (k - 1) + off) := by
      have h0 := hprev 0 (by simp)
      simpa [List.getElem_cons_zero] using h0
    have hpos : 0 < 2 ^ (k - 1) + off := by
      have : 0 < 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
      omega
    have hy : stepA p x = a (2 ^ k + (2 * off + 1)) := by
      have h1 : 2 ^ k + (2 * off + 1) = 2 * (2 ^ (k - 1) + off) + 1 := by omega
      have h2 : 2 ^ k + 2 * off - 1 = 2 * (2 ^ (k - 1) + off) - 1 := by omega
      rw [h1, a_odd _ hpos, ← h2, ← hp, ← hx]
      rfl
    cases j with
    | zero =>
      simp only [nextRowAux, List.getElem_cons_zero]
      rw [hx]
      have h0 : 2 ^ k + (2 * off + 0) = 2 * (2 ^ (k - 1) + off) := by omega
      rw [h0, a_even]
    | succ j1 =>
      cases j1 with
      | zero =>
        simp only [nextRowAux, List.getElem_cons_succ, List.getElem_cons_zero]
        exact hy
      | succ j2 =>
        simp only [nextRowAux, List.getElem_cons_succ]
        have hxs : ∀ i (hi : i < xs.length), xs[i] = a (2 ^ (k - 1) + (off + 1 + i)) := by
          intro i hi
          have h := hprev (i + 1) (by simpa using Nat.succ_lt_succ hi)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
        have hy' : stepA p x = a (2 ^ k + 2 * (off + 1) - 1) := by
          rw [hy]; congr 1
        have hrec := ih (off + 1) hxs (stepA p x) hy' j2 (by simpa [nextRowAux] using hj)
        exact hrec.trans (by congr 1; omega)

private def row : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => nextRowAux ((row k).take (needed k)) (aPow2m1 (k + 1))

private lemma row_spec : ∀ k j (hj : j < (row k).length), (row k)[j] = a (2 ^ k + j) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by simpa [row] using hj
    subst hj0
    simp [row, firstValue]
  | succ k ih =>
    intro j hj
    have htake : ∀ i (hi : i < ((row k).take (needed k)).length),
        ((row k).take (needed k))[i] = a (2 ^ ((k + 1) - 1) + (0 + i)) := by
      intro i hi
      rw [List.getElem_take]
      have hi' : i < (row k).length := by simp [List.length_take] at hi; omega
      simpa using ih i hi'
    have hp : aPow2m1 (k + 1) = a (2 ^ (k + 1) + 2 * 0 - 1) := by
      simpa using (aPow2m1_eq (k + 1) (Nat.succ_pos k)).symm
    have h := nextRowAux_spec (k + 1) (Nat.succ_pos k) ((row k).take (needed k)) 0 htake
      (aPow2m1 (k + 1)) hp j (by simpa [row] using hj)
    exact h.trans (by congr 1; omega)

private def buildRows : ℕ → List (List ℕ)
  | 0 => [[1]]
  | k + 1 =>
    let rs := buildRows k
    match rs with
    | [] => []
    | r :: _ => nextRowAux (r.take (needed k)) (aPow2m1 (k + 1)) :: rs

private lemma buildRows_head : ∀ k, (buildRows k).head? = some (row k) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [buildRows]
    cases h : buildRows k with
    | nil => simp [h] at ih
    | cons r rs =>
      simp only [h, List.head?_cons, Option.some.injEq] at ih
      subst ih
      rfl

private lemma buildRows_getElem? : ∀ k i, i ≤ k → (buildRows k)[k - i]? = some (row i) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst this
    rfl
  | succ k ih =>
    intro i hi
    have hhead := buildRows_head k
    cases h : buildRows k with
    | nil => simp [h] at hhead
    | cons r rs =>
      simp only [h, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      by_cases hik : i = k + 1
      · subst hik
        simp [buildRows, h, row]
      · have hik' : i ≤ k := by omega
        have hsub : k + 1 - i = (k - i) + 1 := by omega
        rw [hsub]
        simp only [buildRows, h, List.getElem?_cons_succ]
        rw [← h]
        exact ih i hik'

private def allRows : List (List ℕ) := buildRows 24

private def witnesses : List (ℕ × ℕ × ℕ) :=
  [(302, 22, 1517), (305, 19, 273), (308, 21, 1297), (311, 24, 1713), (314, 20, 1355),
   (317, 22, 499), (320, 22, 2213), (323, 18, 333), (326, 20, 455), (329, 21, 947),
   (332, 21, 793), (335, 18, 391), (338, 19, 631), (341, 19, 285), (344, 22, 1589),
   (347, 19, 821), (350, 19, 277), (353, 23, 1517), (356, 19, 589), (359, 16, 153),
   (362, 20, 1739), (365, 22, 303), (368, 19, 1159), (371, 22, 1137), (374, 23, 2239),
   (377, 16, 129), (380, 19, 289), (383, 19, 1001), (386, 20, 443), (389, 16, 105),
   (392, 19, 1165), (395, 20, 997), (398, 23, 691), (401, 18, 193), (404, 23, 973),
   (407, 21, 1649), (410, 19, 775), (413, 18, 187), (416, 22, 281), (419, 22, 279),
   (422, 20, 989), (425, 21, 773), (428, 19, 325), (431, 22, 1381), (434, 22, 1055),
   (437, 18, 163), (440, 20, 1085), (443, 22, 285), (446, 21, 1093), (449, 21, 1077),
   (452, 22, 2285), (455, 18, 133), (458, 21, 709), (461, 21, 699), (464, 24, 4379),
   (467, 18, 115), (470, 22, 1529), (473, 18, 97), (476, 22, 545), (479, 18, 85),
   (482, 24, 3851), (485, 12, 1), (488, 22, 1007), (491, 17, 41), (494, 21, 1045),
   (497, 17, 101), (500, 21, 2701), (503, 19, 453), (506, 23, 949), (509, 19, 137),
   (512, 20, 2093), (515, 19, 185), (518, 20, 641), (521, 18, 613), (524, 19, 349),
   (527, 23, 2769), (530, 22, 4121), (533, 19, 233), (536, 23, 2005), (539, 24, 1045),
   (542, 19, 1243), (545, 21, 1437), (548, 20, 599), (551, 24, 519), (554, 21, 1837),
   (557, 22, 457), (560, 21, 685), (563, 19, 281), (566, 23, 925), (569, 21, 1671),
   (572, 20, 2051), (575, 19, 293), (578, 19, 481), (581, 22, 1087), (584, 21, 853),
   (587, 18, 219), (590, 21, 2047), (593, 19, 999), (596, 20, 365), (599, 21, 1185)]

private def checkWit (rs : List (List ℕ)) (w : ℕ × ℕ × ℕ) : Bool :=
  let (m, k, j) := w
  k ≤ 24 &&
  match rs[24 - k]? with
  | some r => r[j]? == some m
  | none => false

private def checkAll : Bool :=
  witnesses.all (checkWit allRows) &&
  (List.range 601).all fun m =>
    !(300 < m && m % 3 == 2) || witnesses.any (fun w => w.1 == m)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
private lemma checkAll_true : checkAll = true := by decide +kernel

private theorem covers : ∀ m : ℕ, 300 < m → m ≤ 600 → m % 3 = 2 →
    ∃ n : ℕ, 0 < n ∧ a n = m := by
  intro m hm0 hm600 hm3
  have ⟨hW, hC⟩ := Bool.and_eq_true_iff.mp checkAll_true
  have hm_mem : m ∈ List.range 601 := List.mem_range.mpr (by omega)
  have hcov := List.all_eq_true.mp hC m hm_mem
  have hcond : (300 < m && m % 3 == 2) = true := by simp [hm0, hm3]
  simp only [hcond, Bool.not_true, Bool.false_or] at hcov
  obtain ⟨⟨m', k, j⟩, hw_mem, hm_eq⟩ := List.any_eq_true.mp hcov
  have hm' : m' = m := by simpa using hm_eq
  rw [hm'] at hw_mem
  have hchk := List.all_eq_true.mp hW (m, k, j) hw_mem
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hk24, hmatch⟩ := hchk
  have hrow : allRows[24 - k]? = some (row k) := buildRows_getElem? 24 k hk24
  rw [hrow] at hmatch
  simp only [beq_iff_eq] at hmatch
  obtain ⟨hj, hget⟩ := List.getElem?_eq_some_iff.mp hmatch
  refine ⟨2 ^ k + j, by have := Nat.two_pow_pos k; omega, ?_⟩
  rw [← row_spec k j hj, hget]

end OMA.P_OeisA109671_conjecture_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_OeisA109671_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m h0 h1 hm _
  exact OMA.P_OeisA109671_conjecture_R1_H2_R1_H2_R1_H2_R1_H1.covers m h0 h1 hm
