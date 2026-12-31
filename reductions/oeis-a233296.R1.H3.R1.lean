import OMAReductions.R_oeis_a233296_R1

namespace OMA.R_oeis_a233296_R1_H3_R1

open OMA.S_oeis_a233296

private def covered (n : ℕ) : Prop :=
  ∃ i : ℕ, 3 ≤ i ∧ i ≤ 12 ∧ i < n ∧ n % 2 = i % 2 ∧
    (n - i + prime i).Prime

/-- A fixed index gives a prime whenever its translated value is prime.
Each fixed index at least three has arbitrarily large examples where the endpoint fails. -/
def H1 : Prop :=
  (∀ n i : ℕ, 3 ≤ i → i < n → n % 2 = i % 2 → (n - i + prime i).Prime →
    ∃ t : ℕ, 0 < t ∧ 2*t + 1 < n ∧
      let m := 2*t + prime (n - 2*t)
      ∀ q : ℕ, q.Prime → q^2 ≤ m → ¬ q ∣ m) ∧
  (∀ i B : ℕ, 3 ≤ i → ∃ n : ℕ, B < n ∧ i < n ∧ n % 2 = i % 2 ∧
    ¬ (n + 1).Prime ∧ (n - i + prime i).Prime)

/-- The residual case when the endpoint and the first ten fixed indices fail. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → ¬ (n+1).Prime → ¬ covered n →
    ∃ t : ℕ, 0 < t ∧ 2*t + 1 < n ∧
      let m := 2*t + prime (n - 2*t)
      ∀ q : ℕ, q.Prime → q^2 ≤ m → ¬ q ∣ m

theorem main : H1 → H2 → OMA.R_oeis_a233296_R1.H3 := by
  intro family residual n hn he
  by_cases h : covered n
  · obtain ⟨i, hi, _, hin, parity, hp⟩ := h
    exact family.1 n i hi hin parity hp
  · exact residual n hn he h

end OMA.R_oeis_a233296_R1_H3_R1
