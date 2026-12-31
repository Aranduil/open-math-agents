import OMAStatements.S_oeis_a190036_c2

open OMA.S_oeis_a190036_c2


private def step (f : List ℕ → ℤ) (row : List ℕ) : ℤ :=
  (Finset.range 5).sum fun x =>
    if row.headD 0 ≤ x ∧ fits x row = true then f ((x :: row).take 3) else 0

private def ways : ℕ → List ℕ → ℤ
  | 0, row => if row.head? = some 4 then 1 else 0
  | m + 1, row => step (ways m) row

private theorem fits_take (x : ℕ) (row : List ℕ) :
    fits x (row.take 3) = fits x row := by
  rcases row with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩ <;> rfl

private theorem head_take (row : List ℕ) :
    (row.take 3).headD 0 = row.headD 0 := by
  cases row <;> rfl

private theorem take_step (x : ℕ) (row : List ℕ) :
    (x :: row.take 3).take 3 = (x :: row).take 3 := by
  rcases row with _ | ⟨a, _ | ⟨b, tail⟩⟩ <;> rfl

private theorem extend_ways (m : ℕ) (row : List ℕ) :
    extend m row = ways m (row.take 3) := by
  induction m generalizing row with
  | zero => cases row <;> rfl
  | succ m ih =>
    rw [extend, ways, step]
    apply Finset.sum_congr rfl
    intro x hx
    rw [fits_take, head_take]
    split
    · rw [ih, take_step]
    · rfl

private def states : Finset (List ℕ) :=
  {[], [0], [0, 0], [0, 0, 0], [1], [1, 0],
   [1, 1], [1, 1, 0], [1, 1, 1], [2], [2, 0], [2, 1],
   [2, 1, 1], [2, 2], [2, 2, 0], [2, 2, 1], [2, 2, 2], [3],
   [3, 0], [3, 1], [3, 2], [3, 2, 1], [3, 2, 2], [3, 3],
   [3, 3, 0], [3, 3, 1], [3, 3, 2], [3, 3, 3], [4], [4, 0],
   [4, 1], [4, 2], [4, 2, 2], [4, 3], [4, 3, 1], [4, 3, 2],
   [4, 3, 3], [4, 4], [4, 4, 0], [4, 4, 1], [4, 4, 2], [4, 4, 3],
   [4, 4, 4]}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem closedStates :
    ∀ row ∈ states, ∀ x : Fin 5,
      row.headD 0 ≤ (x : ℕ) ∧ fits x row = true → ((x : ℕ) :: row).take 3 ∈ states := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem baseStates :
    ∀ row ∈ states, ways 9 row + 3 * ways 7 row = 3 * ways 8 row + ways 6 row := by
  decide

private theorem waysRec (m : ℕ) :
    ∀ row ∈ states,
      ways (m + 9) row + 3 * ways (m + 7) row =
        3 * ways (m + 8) row + ways (m + 6) row := by
  induction m with
  | zero => exact baseStates
  | succ m ih =>
    intro row hr
    change step (ways (m + 9)) row + 3 * step (ways (m + 7)) row =
      3 * step (ways (m + 8)) row + step (ways (m + 6)) row
    simp only [step, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h : row.headD 0 ≤ x ∧ fits x row = true
    · simp only [if_pos h]
      exact ih _ (closedStates row hr ⟨x, Finset.mem_range.mp hx⟩ h)
    · simp only [if_neg h, mul_zero, add_zero]

private theorem seqRec (k : ℕ) :
    sequence (k + 7) = 3 * sequence (k + 6) - 3 * sequence (k + 5) + sequence (k + 4) := by
  have h := waysRec k [] (by decide)
  simp only [OMA.S_oeis_a190036_c2.sequence, show k + 7 ≠ 0 by omega,
    show k + 6 ≠ 0 by omega, show k + 5 ≠ 0 by omega, show k + 4 ≠ 0 by omega,
    if_false, extend_ways]
  change ways (k + 9) [] = 3 * ways (k + 8) [] - 3 * ways (k + 7) [] + ways (k + 6) []
  linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a190036_c2.main := by
  constructor
  · intro n
    by_cases h : n < 7
    · interval_cases n <;> decide
    · have hn : n = (n - 7) + 7 := by omega
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, hn⟩
      have e1 : k + 7 - 1 = k + 6 := by omega
      have e2 : k + 7 - 2 = k + 5 := by omega
      have e3 : k + 7 - 3 = k + 4 := by omega
      have h1 : k + 7 ≠ 1 := by omega
      have h2 : k + 7 ≠ 2 := by omega
      have h3 : k + 7 ≠ 3 := by omega
      have h4 : k + 7 ≠ 4 := by omega
      have h6 : k + 7 ≠ 6 := by omega
      simp only [lag, numerator, Nat.zero_le, Nat.sub_zero, e1, e2, e3, h1, h2, h3, h4, h6,
        if_false, if_true, show 1 ≤ k + 7 by omega, show 2 ≤ k + 7 by omega,
        show 3 ≤ k + 7 by omega]
      linarith [seqRec k]
  · exact seqRec
