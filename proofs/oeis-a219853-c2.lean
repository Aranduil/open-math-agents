import OMAStatements.S_oeis_a219853_c2

open OMA.S_oeis_a219853_c2


private def state (i : Fin 20) : States :=
  ([{162, 165, 167, 170, 173, 178},
   {0, 19, 21, 37, 39, 41, 72, 75, 77, 91, 93, 95, 144, 147, 149},
   ∅,
   {97},
   {80, 99, 101, 152, 155},
   {160},
   {0, 1, 19, 21, 37, 39, 41},
   {55, 57, 59},
   {61},
   {72, 73, 75, 77, 91, 93, 95},
   {79, 97},
   {80, 81, 99, 101},
   {144, 147, 149},
   {152, 155},
   {1, 19, 21, 37, 39, 41},
   {55, 57, 59, 61},
   {0, 19, 21, 37, 39, 41},
   {72, 75, 77, 91, 93, 95},
   {80, 99, 101},
   {1, 19, 21, 37, 39, 41, 55, 57, 59, 61}] : List States).getD i.val ∅

private def next (i : Fin 20) (d : Fin 9) : Fin 20 :=
  (([[1, 2, 2, 3, 4, 2, 2, 2, 5],
   [6, 2, 2, 2, 2, 2, 2, 2, 2],
   [2, 2, 2, 2, 2, 2, 2, 2, 2],
   [7, 2, 2, 8, 2, 2, 2, 2, 2],
   [9, 2, 2, 10, 11, 2, 2, 2, 2],
   [12, 2, 2, 2, 13, 2, 2, 2, 5],
   [6, 2, 2, 2, 2, 2, 2, 2, 2],
   [14, 2, 2, 2, 2, 2, 2, 2, 2],
   [15, 2, 2, 2, 2, 2, 2, 2, 2],
   [6, 2, 2, 2, 2, 2, 2, 2, 2],
   [7, 2, 2, 8, 2, 2, 2, 2, 2],
   [9, 2, 2, 10, 11, 2, 2, 2, 2],
   [16, 2, 2, 2, 2, 2, 2, 2, 2],
   [17, 2, 2, 3, 18, 2, 2, 2, 2],
   [14, 2, 2, 2, 2, 2, 2, 2, 2],
   [19, 2, 2, 2, 2, 2, 2, 2, 2],
   [6, 2, 2, 2, 2, 2, 2, 2, 2],
   [6, 2, 2, 2, 2, 2, 2, 2, 2],
   [9, 2, 2, 10, 11, 2, 2, 2, 2],
   [19, 2, 2, 2, 2, 2, 2, 2, 2]] : List (List (Fin 20))).getD i.val []).getD d.val 0

private def value (k : ℕ) (i : Fin 20) : ℤ :=
  (([[6, 3, 0, 1, 2, 1, 3, 1, 1, 3, 1, 2, 3, 2, 3, 1, 3, 3, 2, 3],
   [7, 3, 0, 2, 6, 6, 3, 3, 1, 3, 2, 6, 3, 6, 3, 3, 3, 3, 6, 3],
   [17, 3, 0, 4, 11, 15, 3, 3, 3, 3, 4, 11, 3, 11, 3, 3, 3, 3, 11, 3],
   [33, 3, 0, 6, 18, 29, 3, 3, 3, 3, 6, 18, 3, 18, 3, 3, 3, 3, 18, 3],
   [56, 3, 0, 6, 27, 50, 3, 3, 3, 3, 6, 27, 3, 27, 3, 3, 3, 3, 27, 3],
   [86, 3, 0, 6, 36, 80, 3, 3, 3, 3, 6, 36, 3, 36, 3, 3, 3, 3, 36, 3],
   [125, 3, 0, 6, 45, 119, 3, 3, 3, 3, 6, 45, 3, 45, 3, 3, 3, 3, 45, 3],
   [173, 3, 0, 6, 54, 167, 3, 3, 3, 3, 6, 54, 3, 54, 3, 3, 3, 3, 54, 3]] : List (List ℤ)).getD k []).getD i.val 0

private theorem state_initial : state 0 = initial := by decide

set_option maxHeartbeats 10000000 in
private theorem edge : ∀ (i : Fin 20) (d : Fin 9),
    state (next i d) = advance (state i) d := by decide

private theorem values_zero : ∀ i : Fin 20, tails 0 (state i) = value 0 i := by decide

set_option maxHeartbeats 10000000 in
private theorem values_step : ∀ (k : Fin 7) (i : Fin 20),
    value (k.val + 1) i = ∑ d : Fin 9, value k.val (next i d) := by decide

private theorem values_rec : ∀ i : Fin 20,
    value 7 i = 3 * value 6 i - 3 * value 5 i + value 4 i := by decide

private theorem tail_value (k : ℕ) (hk : k ≤ 7) (i : Fin 20) :
    tails k (state i) = value k i := by
  induction k generalizing i with
  | zero => exact values_zero i
  | succ k ih =>
    rw [show value (k + 1) i = _ from values_step ⟨k, by omega⟩ i]
    simp only [tails, ← edge]
    exact Finset.sum_congr rfl fun d _ => ih (by omega) (next i d)

private theorem recurrence (k : ℕ) (i : Fin 20) :
    tails (k + 7) (state i) =
      3 * tails (k + 6) (state i) - 3 * tails (k + 5) (state i) + tails (k + 4) (state i) := by
  induction k generalizing i with
  | zero =>
    change tails 7 (state i) = 3 * tails 6 (state i) - 3 * tails 5 (state i) + tails 4 (state i)
    rw [tail_value 7 (by decide), tail_value 6 (by decide),
      tail_value 5 (by decide), tail_value 4 (by decide)]
    exact values_rec i
  | succ k ih =>
    change (∑ d : Fin 9, tails (k + 7) (advance (state i) d)) =
      3 * (∑ d : Fin 9, tails (k + 6) (advance (state i) d)) -
      3 * (∑ d : Fin 9, tails (k + 5) (advance (state i) d)) +
      (∑ d : Fin 9, tails (k + 4) (advance (state i) d))
    simp only [← edge, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => ih (next i d)

private theorem seqRec (k : ℕ) :
    sequence (k + 8) = 3 * sequence (k + 7) - 3 * sequence (k + 6) + sequence (k + 5) := by
  change tails (k + 7) initial = 3 * tails (k + 6) initial -
    3 * tails (k + 5) initial + tails (k + 4) initial
  rw [← state_initial]
  exact recurrence k 0

private def smallLag (d n : ℕ) : ℤ := if d < n then value (n - d - 1) 0 else 0

private theorem lag_small (d n : ℕ) (hn : n < 8) : lag d n = smallLag d n := by
  by_cases h : d < n
  · have he : n - d = (n - d - 1) + 1 := by omega
    rw [lag, if_pos (by omega : d ≤ n), he, smallLag, if_pos h]
    change tails (n - d - 1) initial = value (n - d - 1) 0
    rw [← state_initial, tail_value _ (by omega)]
  · by_cases he : d = n
    · subst d
      simp [lag, smallLag, OMA.S_oeis_a219853_c2.sequence]
    · simp [lag, smallLag, h, show ¬ d ≤ n by omega]

private theorem small : ∀ n : Fin 8,
    smallLag 0 n.val - 3 * smallLag 1 n.val + 3 * smallLag 2 n.val - smallLag 3 n.val =
      numerator n.val := by decide

theorem OMA.solution : type_of% @OMA.S_oeis_a219853_c2.main := by
  refine ⟨?_, seqRec⟩
  intro n
  by_cases hn : n < 8
  · simp only [lag_small _ _ hn]
    exact small ⟨n, hn⟩
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 8 := ⟨n - 8, by omega⟩
    have h0 : k + 8 - 0 = k + 8 := by omega
    have h1 : k + 8 - 1 = k + 7 := by omega
    have h2 : k + 8 - 2 = k + 6 := by omega
    have h3 : k + 8 - 3 = k + 5 := by omega
    simp only [lag, if_pos (show 0 ≤ k + 8 by omega), if_pos (show 1 ≤ k + 8 by omega),
      if_pos (show 2 ≤ k + 8 by omega), if_pos (show 3 ≤ k + 8 by omega), h0, h1, h2, h3]
    rw [seqRec k]
    have hz : numerator (k + 8) = 0 := by
      unfold numerator
      repeat' split <;> omega
    rw [hz]
    ring
