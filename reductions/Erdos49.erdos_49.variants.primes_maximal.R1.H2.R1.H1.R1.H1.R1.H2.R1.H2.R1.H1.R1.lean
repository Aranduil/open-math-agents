import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p e : ℕ, 300 < p → p ≤ 450 → p.Prime → Odd p → 3 ≤ e →
    ∃ q : ℕ, q.Prime ∧ q ≤ p ^ e ∧ (p ^ e - q) ^ 3 < (p ^ e) ^ 2

def H2 : Prop :=
  ∀ p e : ℕ, 450 < p → p ≤ 600 → p.Prime → Odd p → 3 ≤ e →
    ∃ q : ℕ, q.Prime ∧ q ≤ p ^ e ∧ (p ^ e - q) ^ 3 < (p ^ e) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p e hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p e hlo h
  · exact h2 p e (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
