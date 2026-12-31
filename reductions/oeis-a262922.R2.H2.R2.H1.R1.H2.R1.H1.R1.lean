import OMAReductions.R_oeis_a262922_R2_H2_R2_H1_R1_H2_R1

/-!
Bisect H1 at R = 150.
-/

namespace OMA.R_oeis_a262922_R2_H2_R2_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a262922

def H1 : Prop :=
  ∀ R u T N : ℕ, R ≤ 150 → 4 ≤ R → 0 < u → 0 < T → R + 3 ≤ T → 2 ^ R ≤ 24576 * T →
    (∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n = 2 * sequence R u (n + T)) →
    (∃ n ≥ N, sequence R u (n + T) = sequence R u n) →
    (∀ n m : ℕ, N ≤ n → N ≤ m →
      sequence R u n < sequence R u (n + T) ∧
        T * sequence R u n = (sequence R u (n + T) - sequence R u n) * (n + 2) →
      sequence R u m < sequence R u (m + T) ∧
        T * sequence R u m = (sequence R u (m + T) - sequence R u m) * (m + 2) →
      n % T = m % T) →
    (∃ n : ℕ, N + 1 ≤ n ∧ sequence R u (n + T) = sequence R u n ∧
      sequence R u (n - 1) < sequence R u (n - 1 + T) ∧
      T * sequence R u (n - 1) =
        (sequence R u (n - 1 + T) - sequence R u (n - 1)) * (n + 1)) →
    (∃ n m l : ℕ, N ≤ n ∧ N ≤ m ∧ N ≤ l ∧
      n % T ≠ m % T ∧ n % T ≠ l % T ∧ m % T ≠ l % T ∧
      (sequence R u n).gcd (n + 2) ≠ 1 ∧ (sequence R u m).gcd (m + 2) ≠ 1 ∧
        (sequence R u l).gcd (l + 2) ≠ 1) →
    False

def H2 : Prop :=
  ∀ R u T N : ℕ, 150 < R → R ≤ 300 → 4 ≤ R → 0 < u → 0 < T → R + 3 ≤ T → 2 ^ R ≤ 24576 * T →
    (∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n = 2 * sequence R u (n + T)) →
    (∃ n ≥ N, sequence R u (n + T) = sequence R u n) →
    (∀ n m : ℕ, N ≤ n → N ≤ m →
      sequence R u n < sequence R u (n + T) ∧
        T * sequence R u n = (sequence R u (n + T) - sequence R u n) * (n + 2) →
      sequence R u m < sequence R u (m + T) ∧
        T * sequence R u m = (sequence R u (m + T) - sequence R u m) * (m + 2) →
      n % T = m % T) →
    (∃ n : ℕ, N + 1 ≤ n ∧ sequence R u (n + T) = sequence R u n ∧
      sequence R u (n - 1) < sequence R u (n - 1 + T) ∧
      T * sequence R u (n - 1) =
        (sequence R u (n - 1 + T) - sequence R u (n - 1)) * (n + 1)) →
    (∃ n m l : ℕ, N ≤ n ∧ N ≤ m ∧ N ≤ l ∧
      n % T ≠ m % T ∧ n % T ≠ l % T ∧ m % T ≠ l % T ∧
      (sequence R u n).gcd (n + 2) ≠ 1 ∧ (sequence R u m).gcd (m + 2) ≠ 1 ∧
        (sequence R u l).gcd (l + 2) ≠ 1) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R2_H2_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 R u T N hhi
  by_cases h : R ≤ 150
  · exact h1 R u T N h
  · exact h2 R u T N (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a262922_R2_H2_R2_H1_R1_H2_R1_H1_R1
