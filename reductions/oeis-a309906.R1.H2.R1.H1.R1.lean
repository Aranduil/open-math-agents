import OMAReductions.R_oeis_a309906_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_oeis_a309906_R1_H2_R1_H1_R1

open Finset Polynomial OMA.S_oeis_a309906

def H1 : Prop :=
  ∀ n a M : ℕ, n ≤ 150 → ∀ (F : ℕ → ℤ[X]), 0 < n → 0 < M →
    (∀ d ∈ n.divisors, Irreducible ((F d).map (Int.castRingHom ℚ)) ∧
      0 < (F d).leadingCoeff) →
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ¬ q ∣ a + M * t ∧
      ∀ d ∈ n.divisors, ¬ (q : ℤ) ∣ (F d).eval (t : ℤ)) →
    (∀ t : ℕ, (a + M * t) ^ n - 1 =
      fixedPart n * ∏ d ∈ n.divisors, ((F d).eval (t : ℤ)).toNat) →
    ∀ B : ℕ, ∃ t : ℕ, B < t ∧ (a + M * t).Prime ∧
      ∀ d ∈ n.divisors, ((F d).eval (t : ℤ)).toNat.Prime

def H2 : Prop :=
  ∀ n a M : ℕ, 150 < n → n ≤ 300 → ∀ (F : ℕ → ℤ[X]), 0 < n → 0 < M →
    (∀ d ∈ n.divisors, Irreducible ((F d).map (Int.castRingHom ℚ)) ∧
      0 < (F d).leadingCoeff) →
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ¬ q ∣ a + M * t ∧
      ∀ d ∈ n.divisors, ¬ (q : ℤ) ∣ (F d).eval (t : ℤ)) →
    (∀ t : ℕ, (a + M * t) ^ n - 1 =
      fixedPart n * ∏ d ∈ n.divisors, ((F d).eval (t : ℤ)).toNat) →
    ∀ B : ℕ, ∃ t : ℕ, B < t ∧ (a + M * t).Prime ∧
      ∀ d ∈ n.divisors, ((F d).eval (t : ℤ)).toNat.Prime

theorem main : H1 → H2 → OMA.R_oeis_a309906_R1_H2_R1.H1 := by
  intro h1 h2 n a M hhi
  by_cases h : n ≤ 150
  · exact h1 n a M h
  · exact h2 n a M (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a309906_R1_H2_R1_H1_R1
