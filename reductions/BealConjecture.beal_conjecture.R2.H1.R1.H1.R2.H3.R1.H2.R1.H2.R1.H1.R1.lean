import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H3_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at a = 450.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H3_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a b c p u v r1 r2 : ℕ, 300 < a → a ≤ 450 → 3 ≤ a → 6 ≤ b → a < c → b < c → 15 ≤ c →
    Odd a → 2 ∣ b → Odd c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → Odd p → 5 ≤ p →
    r1.Prime → r2.Prime → r1 ≠ r2 → r1 ∣ c → r2 ∣ c →
    (∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ b) →
    2 ^ p ∣ c - a → 32 ∣ c - a →
    0 < u → 0 < v → Odd u → Odd v → ¬ p ∣ v → u.Coprime v →
    ((¬ p ∣ a ∧ u * v = a ∧ c - b = u ^ p ∧
        (∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k)) = v ^ p) ∨
      (p ∣ a ∧ p * u * v = a ∧ c - b = p ^ (p - 1) * u ^ p ∧
        (∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k)) = p * v ^ p)) →
    a ^ p + b ^ p ≠ c ^ p

def H2 : Prop :=
  ∀ a b c p u v r1 r2 : ℕ, 450 < a → a ≤ 600 → 3 ≤ a → 6 ≤ b → a < c → b < c → 15 ≤ c →
    Odd a → 2 ∣ b → Odd c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → Odd p → 5 ≤ p →
    r1.Prime → r2.Prime → r1 ≠ r2 → r1 ∣ c → r2 ∣ c →
    (∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ b) →
    2 ^ p ∣ c - a → 32 ∣ c - a →
    0 < u → 0 < v → Odd u → Odd v → ¬ p ∣ v → u.Coprime v →
    ((¬ p ∣ a ∧ u * v = a ∧ c - b = u ^ p ∧
        (∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k)) = v ^ p) ∨
      (p ∣ a ∧ p * u * v = a ∧ c - b = p ^ (p - 1) * u ^ p ∧
        (∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k)) = p * v ^ p)) →
    a ^ p + b ^ p ≠ c ^ p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 a b c p u v r1 r2 hlo hhi
  by_cases h : a ≤ 450
  · exact h1 a b c p u v r1 r2 hlo h
  · exact h2 a b c p u v r1 r2 (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H3_R1_H2_R1_H2_R1_H1_R1
