import OMAReductions.R_oeis_a384537_R1_H2_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_oeis_a384537_R1_H2_R1_H2_R1

open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.A384537H2Skel

def H1 : Prop :=
  ∀ {q a b c : ℕ}, q ≤ 300 → q.Prime → 2 < q →
    2 ≤ a → a ≤ q → Even a →
    ¬ (2 + 1) * q ^ 2 ≤ 2 ^ a →
    IsDavisIn (2 ^ a * q ^ 2) b → IsDavisIn (2 ^ a * q ^ 2) c →
    b < c →
    max a 2 < b →
    (Nat.digits b q).length = 3 →
    (Nat.digits c q).length = 2 →
    c < q →
    2 ^ a * q ^ 2 = 2 * b ^ 5 + a * b ^ 4 + q * b + 2 →
    2 ^ a * q ^ 2 = 2 * c ^ 4 + a * c ^ 3 + q * c + 2 →
    (∀ p ts, factorTokens (2 ^ a * q ^ 2) = p :: ts →
      2 ^ a * q ^ 2 < (p + 1) * (ts.foldr max 0) ^ ts.length * ts.prod) →
    False

def H2 : Prop :=
  ∀ {q a b c : ℕ}, 300 < q → q.Prime → 2 < q →
    2 ≤ a → a ≤ q → Even a →
    ¬ (2 + 1) * q ^ 2 ≤ 2 ^ a →
    IsDavisIn (2 ^ a * q ^ 2) b → IsDavisIn (2 ^ a * q ^ 2) c →
    b < c →
    max a 2 < b →
    (Nat.digits b q).length = 3 →
    (Nat.digits c q).length = 2 →
    c < q →
    2 ^ a * q ^ 2 = 2 * b ^ 5 + a * b ^ 4 + q * b + 2 →
    2 ^ a * q ^ 2 = 2 * c ^ 4 + a * c ^ 3 + q * c + 2 →
    (∀ p ts, factorTokens (2 ^ a * q ^ 2) = p :: ts →
      2 ^ a * q ^ 2 < (p + 1) * (ts.foldr max 0) ^ ts.length * ts.prod) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a384537_R1_H2_R1.H2 := by
  intro h1 h2 q a b c
  by_cases h : q ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_oeis_a384537_R1_H2_R1_H2_R1
