import OMAReductions.R_oeis_a245569_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 201200.
-/

namespace OMA.R_oeis_a245569_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 100600 < n → n ≤ 201200 → (n % 6 = 3 ∨ (n % 6 = 1 ∧ 2 ≤ n % 7)) →
    Squarefree ((2 ^ n - 1) / Nat.gcd (2 ^ n - 1) n) →
    ¬ (364 ∣ n) → ¬ (1755 ∣ n) →
    (∀ p d : ℕ, p.Prime → p % 2 = 1 → ¬ (p ∣ d) → d ∣ n → p ∣ 2 ^ d - 1 →
      (n / p ^ padicValNat p n) % p ^ 2 ≤
        p * ((((2 ^ d - 1) / p) * ((n / p ^ padicValNat p n) / d)) % p)) →
    (∀ pk ∈ ([(3, 7), (5, 4), (7, 4), (11, 2), (13, 2), (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2), (41, 2), (43, 2)] : List (ℕ × ℕ)),
      ∀ i j, 1 ≤ i → i < j → j ≤ pk.2 →
        ¬ ((2 ^ n - 1) % pk.1 ^ i < n % pk.1 ^ i ∧ (2 ^ n - 1) % pk.1 ^ j < n % pk.1 ^ j)) →
    (∃ j : ℕ, 1 ≤ j ∧ j ≠ (if 3 ∣ n then padicValNat 7 n + 1 else 1) ∧
      (2 ^ n - 1) % 7 ^ j < n % 7 ^ j) ∨
    (∃ p i j : ℕ, p.Prime ∧ 1 ≤ i ∧ i < j ∧
      (2 ^ n - 1) % p ^ i < n % p ^ i ∧ (2 ^ n - 1) % p ^ j < n % p ^ j)

def H2 : Prop :=
  ∀ n : ℕ, 201200 < n → (n % 6 = 3 ∨ (n % 6 = 1 ∧ 2 ≤ n % 7)) →
    Squarefree ((2 ^ n - 1) / Nat.gcd (2 ^ n - 1) n) →
    ¬ (364 ∣ n) → ¬ (1755 ∣ n) →
    (∀ p d : ℕ, p.Prime → p % 2 = 1 → ¬ (p ∣ d) → d ∣ n → p ∣ 2 ^ d - 1 →
      (n / p ^ padicValNat p n) % p ^ 2 ≤
        p * ((((2 ^ d - 1) / p) * ((n / p ^ padicValNat p n) / d)) % p)) →
    (∀ pk ∈ ([(3, 7), (5, 4), (7, 4), (11, 2), (13, 2), (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2), (41, 2), (43, 2)] : List (ℕ × ℕ)),
      ∀ i j, 1 ≤ i → i < j → j ≤ pk.2 →
        ¬ ((2 ^ n - 1) % pk.1 ^ i < n % pk.1 ^ i ∧ (2 ^ n - 1) % pk.1 ^ j < n % pk.1 ^ j)) →
    (∃ j : ℕ, 1 ≤ j ∧ j ≠ (if 3 ∣ n then padicValNat 7 n + 1 else 1) ∧
      (2 ^ n - 1) % 7 ^ j < n % 7 ^ j) ∨
    (∃ p i j : ℕ, p.Prime ∧ 1 ≤ i ∧ i < j ∧
      (2 ^ n - 1) % p ^ i < n % p ^ i ∧ (2 ^ n - 1) % p ^ j < n % p ^ j)

theorem main : H1 → H2 → OMA.R_oeis_a245569_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 201200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a245569_R1_H2_R1_H2_R1_H2_R1
