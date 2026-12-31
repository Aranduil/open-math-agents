import OMAReductions.R_oeis_a340224_R2

-- Step oeis-a340224.R2.H1
-- Credit: @charlesbreeze
-- Credit: @Interne52105110 for the list formalization.
-- Source: https://oeis.org/A340224
-- Credit: @thatoneguy006 for the reduction and the first-arrival formulation.
-- Source: https://lefttosolve.com/r/187607
-- Lean proof by GPT-6.

/- Each update preserves the entire previous table. If some height were
   missed, the sequence could never rise past it, since every new term
   adds one to an earlier term. But a bound on heights bounds the delay.
   Moving the start of a tail by that delay plus one then increases the
   lower bound throughout the tail by one. -/

open OMA.S_oeis_a340224

namespace TriangularDelay

private lemma size (n : ℕ) : (table n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table, extend, ih]

private lemma keep {n i : ℕ} (hi : i ≤ n) :
    (table (n+1)).getD i 0 = (table n).getD i 0 := by
  rw [table, extend, List.getD_append _ _ _ _ (by rw [size]; omega)]

private lemma entry {j n : ℕ} (hj : 1 ≤ j) (hn : j ≤ n+1) :
    (table n).getD (j-1) 0 = a j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have h : k ≤ n := by omega
  simp only [a, Nat.add_sub_cancel, Nat.succ_eq_add_one]
  induction n, h using Nat.le_induction with
  | base => exact (keep le_rfl).symm
  | succ m hm ih => rw [keep hm, ih (by omega)]

private lemma last (k : ℕ) : (table k).getLastD 0 = a (k+1) := by
  rw [← entry (n := k) (by omega) le_rfl, Nat.add_sub_cancel]
  cases k with
  | zero => rfl
  | succ k =>
    rw [table, extend, List.getLastD_concat, List.getD_append_right _ _ _ _ (size k).le,
      size, Nat.sub_self]
    rfl

lemma rule (n : ℕ) (hn : 1 ≤ n) :
    a (n+1) = a (max 1 (n - a n * (a n - 1) / 2)) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [← last k, ← entry (n := k+1) (by omega) le_rfl, Nat.add_sub_cancel,
    table, extend, List.getD_append_right _ _ _ _ (size k).le, size, Nat.sub_self]
  let j := k+1 - (table k).getLastD 0 * ((table k).getLastD 0 - 1) / 2
  change (table k).getD (j-1) 0 + 1 = a (max 1 j) + 1
  rw [← entry (n := k) (by omega) (by dsimp [j]; omega),
    show max 1 j - 1 = j - 1 by omega]

lemma reaches (h : ℕ) : ∃ i : ℕ, 1 ≤ i ∧ a i = h := by
  by_contra! miss
  have bound (i : ℕ) (hi : 1 ≤ i) : a i ≤ h := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases base : i = 1
      · subst i
        exact Nat.zero_le _
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      let j := max 1 (n - a n * (a n - 1) / 2)
      have hj : 1 ≤ j := le_max_left _ _
      have hjn : j < n+1 := by unfold j; omega
      have pre := ih j hjn hj
      have ne := miss j hj
      rw [rule n (by omega)]
      exact Nat.succ_le_of_lt (lt_of_le_of_ne pre ne)
  have tail (b : ℕ) : ∃ N : ℕ, 1 ≤ N ∧ ∀ i ≥ N, b ≤ a i := by
    induction b with
    | zero => exact ⟨1, le_rfl, fun _ _ => Nat.zero_le _⟩
    | succ b ih =>
      obtain ⟨N, pos, low⟩ := ih
      refine ⟨N + h*h + 1, by omega, ?_⟩
      rintro (_ | n) hi
      · omega
      have hn : 1 ≤ n := by omega
      have delay := Nat.mul_le_mul (bound n hn) ((Nat.sub_le (a n) 1).trans (bound n hn))
      rw [rule n hn]
      exact Nat.succ_le_succ (low _ (by omega))
  obtain ⟨N, pos, low⟩ := tail (h+1)
  exact (Nat.not_succ_le_self h) ((low N le_rfl).trans (bound N pos))

end TriangularDelay

theorem OMA.solution : OMA.R_oeis_a340224_R2.H1 := by
  classical
  refine ⟨rfl, TriangularDelay.rule, fun h => Nat.find (TriangularDelay.reaches h), ?_⟩
  intro h
  exact ⟨(Nat.find_spec (TriangularDelay.reaches h)).1,
    (Nat.find_spec (TriangularDelay.reaches h)).2,
    fun i hi he => Nat.find_min' (TriangularDelay.reaches h) ⟨hi, he⟩⟩
