import OMAReductions.R_oeis_a271863_R1_H3_R1_H2_R1

/-!
# Two sharp boundaries for the sequence of reversals

A certificate with just 38 small entries suffices, even though the
last reversal is in the middle of a row. Work backwards from a position
through a sequence of involutions. The proposed widths are checked
against this very same backwards map at earlier, already fixed positions.

The earlier interval proof by @moussan uses @rongou's observation that
one can certify a lower bound on the unprinted labels. Here the endpoint
is arbitrary. No transition formula between complete rows is needed.
-/

namespace ReversalWindow

open OMA.S_oeis_a271863

private def tri (r : ℕ) := r * (r+1) / 2

-- Only a guess. Both defining inequalities are verified at each step.
private def row (n : ℕ) := ((8*n+1).sqrt+1)/2

private def slot (n : ℕ) := tri (row n) - (n+1)

-- First 38 proposed labels, six bits per label, least significant first.
private def early (i : ℕ) : ℕ :=
  (0xc627a38689949db7da7205dd3582516563d23904cb14c2871880c4081 >>> (6*i)) % 64

private def width (n : ℕ) := early (slot n)

private def flipAt (n w j : ℕ) :=
  if n < j ∧ j ≤ n+w then n+n+w+1-j else j

private def back : ℕ → ℕ → ℕ
  | 0, j => j+1
  | n+1, j => back n (flipAt n (width n) j)

private def valid (n : ℕ) : Bool :=
  decide (tri (row n - 1) ≤ n ∧ n < tri (row n) ∧ slot n ≤ n ∧
    width n ≤ 49 ∧ width n = back (slot n) (slot n))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem entries : (List.range 719).all valid = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem edge :
    (List.range 49).all (fun k => decide (676 < back 719 (719+k))) = true ∧
    back 719 718 = 513 ∧ back 719 724 = 677 := by decide +kernel

private lemma dataAt {n : ℕ} (h : n < 719) :
    tri (row n - 1) ≤ n ∧ n < tri (row n) ∧ slot n ≤ n ∧
    width n ≤ 49 ∧ width n = back (slot n) (slot n) := by
  exact of_decide_eq_true (List.all_eq_true.mp entries n (List.mem_range.mpr h))

private lemma slot_correct {n : ℕ} (h : n < 719) :
    reversalIndex n = slot n := by
  obtain ⟨lo,hi,_⟩ := dataAt h
  let S := {s : ℕ | n < tri s}
  have hmem : row n ∈ S := hi
  have e : sInf S = row n := by
    refine le_antisymm (Nat.sInf_le hmem) ?_
    have hm : n < tri (sInf S) := Nat.sInf_mem ⟨_,hmem⟩
    by_contra! hlt
    have le : sInf S ≤ row n - 1 := by omega
    have mono : tri (sInf S) ≤ tri (row n - 1) :=
      Nat.div_le_div_right (Nat.mul_le_mul le (Nat.succ_le_succ le))
    exact hm.not_ge (mono.trans lo)
  change tri (sInf S) - (n+1) = tri (row n) - (n+1)
  rw [e]

private lemma invol (n w : ℕ) : Function.Involutive (flipAt n w) := by
  intro i
  unfold flipAt
  split_ifs <;> omega

private lemma injective (n : ℕ) : Function.Injective (back n) := by
  induction n with
  | zero => exact Nat.succ_injective
  | succ n ih => exact ih.comp (invol _ _).injective

private lemma locate (n : ℕ) {m : ℕ} (h : 0 < m) : ∃ j, back n j = m := by
  induction n with
  | zero => exact ⟨m-1, by rw [back]; omega⟩
  | succ n ih =>
    obtain ⟨j,hj⟩ := ih
    exact ⟨flipAt n (width n) j, by rw [back, invol n (width n) j, hj]⟩

private lemma fixed {i n : ℕ} (h : i ≤ n) : back n i = back i i := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n le ih =>
    rw [back, flipAt, if_neg (fun e => le.not_gt e.1), ih]

private lemma correct (n : ℕ) (h : n ≤ 719) (j : ℕ) : arrangement n j = back n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_,_,hs,_,hw⟩ := dataAt (n := n) h
    have len : arrangement n (reversalIndex n) = width n := by
      rw [slot_correct h, ih (by omega), fixed hs, hw]
    rw [arrangement, back]
    dsimp only
    rw [len, flipAt]
    split <;> exact ih (by omega) _

private lemma printed (i : ℕ) (h : i ≤ 719) : a i = back 719 i := by
  rw [fixed h, a, correct i h]

private lemma untouched {n j : ℕ} (h : n ≤ 719) (hj : n + 49 ≤ j) :
    back n j = j+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have w := (dataAt (n := n) h).2.2.2.1
    rw [back, flipAt, if_neg (by omega), ih (by omega) (by omega)]

/-- Every label through 676 occurs among the first 719 terms. -/
theorem covers {m : ℕ} (hm : 0 < m) (hi : m ≤ 676) : ∃ i < 719, a i = m := by
  obtain ⟨i,e⟩ := locate 719 hm
  have h : i < 719 := by
    by_contra! hlo
    by_cases hf : 719+49 ≤ i
    · rw [untouched le_rfl hf] at e
      omega
    · have test := List.all_eq_true.mp edge.1 (i-719) (List.mem_range.mpr (by omega))
      have low : 676 < back 719 (719+(i-719)) := of_decide_eq_true test
      rw [Nat.add_sub_of_le hlo, e] at low
      exact hi.not_gt low
  exact ⟨i,h,(printed _ h.le).trans e⟩

/-- Both cutoffs are sharp. Removing the last term loses 513,
    and extending the required range by one would require 677. -/
theorem sharp :
    a 718 = 513 ∧ (∀ i < 718, a i ≠ 513) ∧ (∀ i < 719, a i ≠ 677) := by
  obtain ⟨_,h513,h677⟩ := edge
  refine ⟨(printed 718 (by decide)).trans h513, ?_, ?_⟩
  · intro i hi he
    rw [printed i (by omega)] at he
    exact hi.ne (injective 719 (he.trans h513.symm))
  · intro i hi he
    rw [printed i hi.le] at he
    have := injective 719 (he.trans h677.symm)
    omega

end ReversalWindow

theorem OMA.solution : OMA.R_oeis_a271863_R1_H3_R1_H2_R1.H1 := by
  intro m lo hi
  obtain ⟨i,_,e⟩ := ReversalWindow.covers (m := m) (by omega) (by omega)
  exact ⟨i,e⟩
