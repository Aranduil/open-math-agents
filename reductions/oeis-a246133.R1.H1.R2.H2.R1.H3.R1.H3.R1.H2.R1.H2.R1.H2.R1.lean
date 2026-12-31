import OMAReductions.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → 2457600 ≤ p →
    (p : ℤ) ∣ (bernoulli (p - 3)).num →
    ¬ (p : ℤ) ∣ (bernoulli (p - 5)).num →
    ((p : ℤ) ^ 2) ∣
      4 * ((p - 2 : ℕ) : ℤ) * (bernoulli (p - 3)).num * ((bernoulli (2 * p - 4)).den : ℤ) -
        ((p - 3 : ℕ) : ℤ) * (bernoulli (2 * p - 4)).num * ((bernoulli (p - 3)).den : ℤ) →
    p ≠ 16843 → p ≠ 2124679 →
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ≠ 0 →
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 ≠ 0 →
    3 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ +
      (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3 = 0 →
    ¬ (∏ k ∈ Ico 1 (p / 2 + 1), (k * (p - k) + p ^ 2 + p ^ 4)) ≡
      ∏ k ∈ Ico 1 (p / 2 + 1), (k * (p - k) + p ^ 2) [MOD p ^ 8]

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p.Prime → 2457600 ≤ p →
    (p : ℤ) ∣ (bernoulli (p - 3)).num →
    ¬ (p : ℤ) ∣ (bernoulli (p - 5)).num →
    ((p : ℤ) ^ 2) ∣
      4 * ((p - 2 : ℕ) : ℤ) * (bernoulli (p - 3)).num * ((bernoulli (2 * p - 4)).den : ℤ) -
        ((p - 3 : ℕ) : ℤ) * (bernoulli (2 * p - 4)).num * ((bernoulli (p - 3)).den : ℤ) →
    p ≠ 16843 → p ≠ 2124679 →
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ≠ 0 →
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 ≠ 0 →
    3 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ +
      (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3 = 0 →
    ¬ (∏ k ∈ Ico 1 (p / 2 + 1), (k * (p - k) + p ^ 2 + p ^ 4)) ≡
      ∏ k ∈ Ico 1 (p / 2 + 1), (k * (p - k) + p ^ 2) [MOD p ^ 8]

theorem main : H1 → H2 → OMA.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
