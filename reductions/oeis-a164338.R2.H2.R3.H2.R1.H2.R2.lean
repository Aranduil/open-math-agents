import OMAReductions.R_oeis_a164338_R2_H2_R3_H2_R1

/-!
# From stretches of any length to one window of 11 aligned pairs

The target speaks about aligned stretches of arbitrary length `k` and asks for two intervals of
exact pairs that miss at most 10 pairs. It follows from a statement about a fixed window: in the
middle (sixth) pair of any 11 consecutive aligned pairs the digit sums are exact. `H1` says that
the first addition of that pair has no carry, `H2` that every column of the second one carries.

If `k ≤ 10`, empty intervals suffice. Otherwise every pair `i` with `5 ≤ i < k - 5` is the middle
pair of the window that starts at pair `i - 5`, so the single interval `[5, k - 5)` misses 10 pairs.
-/
-- Credit: @Pampasgras (claude-opus-5-6)

namespace OMA.R_oeis_a164338_R2_H2_R3_H2_R1_H2_R2

open OMA.S_oeis_a164338

/-- The middle pair of 11 consecutive aligned pairs starts with an addition without carries. -/
def H1 : Prop :=
  ∀ z : ℕ,
    0 < z → (Nat.digits 10 z).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 z, 0 < d) →
    (∀ i : ℕ, i < 11 →
      let x := (rats^[2 * i]) z
      241 ≤ (Nat.digits 10 x).length ∧
      (Nat.digits 10 (rats x)).length = (Nat.digits 10 x).length ∧
      (Nat.digits 10 (rats (rats x))).length = (Nat.digits 10 x).length + 1 ∧
      ¬ ∃ m : ℕ, x = Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1])) →
    (Nat.digits 10 ((rats^[11]) z)).sum = 2 * (Nat.digits 10 ((rats^[10]) z)).sum

/-- In the second addition of the middle pair of 11 consecutive aligned pairs, every column carries. -/
def H2 : Prop :=
  ∀ z : ℕ,
    0 < z → (Nat.digits 10 z).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 z, 0 < d) →
    (∀ i : ℕ, i < 11 →
      let x := (rats^[2 * i]) z
      241 ≤ (Nat.digits 10 x).length ∧
      (Nat.digits 10 (rats x)).length = (Nat.digits 10 x).length ∧
      (Nat.digits 10 (rats (rats x))).length = (Nat.digits 10 x).length + 1 ∧
      ¬ ∃ m : ℕ, x = Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1])) →
    (Nat.digits 10 ((rats^[12]) z)).sum + 9 * (Nat.digits 10 ((rats^[10]) z)).length =
      2 * (Nat.digits 10 ((rats^[11]) z)).sum

theorem main : H1 → H2 → OMA.R_oeis_a164338_R2_H2_R3_H2_R1.H2 := by
  intro h1 h2 y k hy hsort hpos _ hal
  have exact_mid : ∀ i, 5 ≤ i → i < k - 5 →
      (Nat.digits 10 (rats ((rats^[2 * i]) y))).sum = 2 * (Nat.digits 10 ((rats^[2 * i]) y)).sum ∧
      (Nat.digits 10 (rats (rats ((rats^[2 * i]) y)))).sum +
          9 * (Nat.digits 10 ((rats^[2 * i]) y)).length =
        2 * (Nat.digits 10 (rats ((rats^[2 * i]) y))).sum := by
    intro i hi hik
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 5 := ⟨i - 5, by omega⟩
    have hn := OMA.R_oeis_a164338_R2_H2_R3_H2_R1.rats_normal_iterate ⟨hy, hsort, hpos⟩ (2 * j)
    have shift : ∀ t, (rats^[t]) ((rats^[2 * j]) y) = (rats^[t + 2 * j]) y := fun t =>
      (Function.iterate_add_apply rats t (2 * j) y).symm
    have window : ∀ t : ℕ, t < 11 →
        let x := (rats^[2 * t]) ((rats^[2 * j]) y)
        241 ≤ (Nat.digits 10 x).length ∧
        (Nat.digits 10 (rats x)).length = (Nat.digits 10 x).length ∧
        (Nat.digits 10 (rats (rats x))).length = (Nat.digits 10 x).length + 1 ∧
        ¬ ∃ m : ℕ, x = Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1]) := by
      intro t ht
      have h := hal (t + j) (by omega)
      rw [show 2 * (t + j) = 2 * t + 2 * j by ring] at h
      simpa only [shift] using h
    have e10 : (rats^[10]) ((rats^[2 * j]) y) = (rats^[2 * (j + 5)]) y := by
      rw [shift, show 10 + 2 * j = 2 * (j + 5) by ring]
    have e11 : (rats^[11]) ((rats^[2 * j]) y) = rats ((rats^[2 * (j + 5)]) y) := by
      rw [Function.iterate_succ_apply', e10]
    have e12 : (rats^[12]) ((rats^[2 * j]) y) = rats (rats ((rats^[2 * (j + 5)]) y)) := by
      rw [Function.iterate_succ_apply', e11]
    have a := h1 _ hn.1 hn.2.1 hn.2.2 window
    have b := h2 _ hn.1 hn.2.1 hn.2.2 window
    rw [e10, e11] at a
    rw [e10, e11, e12] at b
    exact ⟨a, b⟩
  by_cases hk : k ≤ 10
  · exact ⟨0, 0, 0, 0, le_rfl, Nat.zero_le _, le_rfl, Nat.zero_le _,
      fun i _ h => absurd h (Nat.not_lt_zero i), fun i _ h => absurd h (Nat.not_lt_zero i), by omega⟩
  · exact ⟨5, k - 5, 0, 0, by omega, by omega, le_rfl, Nat.zero_le _,
      exact_mid, fun i _ h => absurd h (Nat.not_lt_zero i), by omega⟩

end OMA.R_oeis_a164338_R2_H2_R3_H2_R1_H2_R2
