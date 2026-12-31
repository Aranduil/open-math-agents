import OMAReductions.R_oeis_a236968_R1_H2_R2

/-!
Split step `oeis-a236968.R1.H2.R2.H2` at `n = 20000`.
H1 is the finite range `1001 < n ≤ 20000`, checked by kernel computation with a witness table.
H2 is the remaining tail `20000 < n`.
-/

namespace OMA.R_oeis_a236968_R1_H2_R2_H2_R1

/-- The finite range `1001 < n ≤ 20000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1001 < n → n ≤ 20000 → n%2 = 0 → n ≠ 1114 → n ≠ 2568 →
    (∀ l : ℕ, l.Prime → ∃ t : ℕ, 1 ≤ t ∧ t ≤ 4 ∧ ¬ l ∣ t ∧
      ¬ (18*t ≡ 6*n-1 [MOD l]) ∧ ¬ (18*t ≡ 6*n+1 [MOD l]) ∧
      ¬ (t ≡ n-2 [MOD l])) →
    ∃ d p : ℕ, (d = 3 ∨ d = 5 ∨ d = 7) ∧ p.Prime ∧ ¬ p ∣ d ∧ d*p < n ∧
      (6*(n-d*p)-1).Prime ∧ (6*(n-d*p)+1).Prime ∧ (n+1-d-p).Prime

/-- The tail `20000 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 20000 < n → n%2 = 0 →
    (∀ l : ℕ, l.Prime → ∃ t : ℕ, 1 ≤ t ∧ t ≤ 4 ∧ ¬ l ∣ t ∧
      ¬ (18*t ≡ 6*n-1 [MOD l]) ∧ ¬ (18*t ≡ 6*n+1 [MOD l]) ∧
      ¬ (t ≡ n-2 [MOD l])) →
    ∃ d p : ℕ, (d = 3 ∨ d = 5 ∨ d = 7) ∧ p.Prime ∧ ¬ p ∣ d ∧ d*p < n ∧
      (6*(n-d*p)-1).Prime ∧ (6*(n-d*p)+1).Prime ∧ (n+1-d-p).Prime

theorem main : H1 → H2 → OMA.R_oeis_a236968_R1_H2_R2.H2 := by
  intro h1 h2 n hn heven ha hb hl
  by_cases hle : n ≤ 20000
  · exact h1 n hn hle heven ha hb hl
  · exact h2 n (by omega) heven hl

end OMA.R_oeis_a236968_R1_H2_R2_H2_R1
