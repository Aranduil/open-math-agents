import OMAReductions.R_oeis_a384537_R1_H2_R1

/-!
Split H3 at p = 300.
-/

namespace OMA.R_oeis_a384537_R1_H2_R1_H3_R1

open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.A384537H2Skel

def H1 : Prop :=
  ∀ {p q a b c : ℕ}, p ≤ 300 → p.Prime → q.Prime → p < q →
    2 ≤ a → a ≤ q → a % 3 ≠ 1 →
    IsDavisIn (p ^ a * q ^ 3) b → IsDavisIn (p ^ a * q ^ 3) c →
    b < c →
    max a 3 < b →
    b ≤ q → q < c →
    (Nat.digits b q).length = 2 →
    (Nat.digits c q).length = 1 →
    p ^ a * q ^ 3 = p * b ^ 4 + a * b ^ 3 + q * b + 3 →
    p ^ a * q ^ 3 = p * c ^ 3 + a * c ^ 2 + q * c + 3 →
    (∀ p0 ts, factorTokens (p ^ a * q ^ 3) = p0 :: ts →
      p ^ a * q ^ 3 < (p0 + 1) * (ts.foldr max 0) ^ ts.length * ts.prod) →
    False

def H2 : Prop :=
  ∀ {p q a b c : ℕ}, 300 < p → p.Prime → q.Prime → p < q →
    2 ≤ a → a ≤ q → a % 3 ≠ 1 →
    IsDavisIn (p ^ a * q ^ 3) b → IsDavisIn (p ^ a * q ^ 3) c →
    b < c →
    max a 3 < b →
    b ≤ q → q < c →
    (Nat.digits b q).length = 2 →
    (Nat.digits c q).length = 1 →
    p ^ a * q ^ 3 = p * b ^ 4 + a * b ^ 3 + q * b + 3 →
    p ^ a * q ^ 3 = p * c ^ 3 + a * c ^ 2 + q * c + 3 →
    (∀ p0 ts, factorTokens (p ^ a * q ^ 3) = p0 :: ts →
      p ^ a * q ^ 3 < (p0 + 1) * (ts.foldr max 0) ^ ts.length * ts.prod) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a384537_R1_H2_R1.H3 := by
  intro h1 h2 p q a b c
  by_cases h : p ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_oeis_a384537_R1_H2_R1_H3_R1
