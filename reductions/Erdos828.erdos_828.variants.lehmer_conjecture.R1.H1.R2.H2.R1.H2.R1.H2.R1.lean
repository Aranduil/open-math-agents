import OMAReductions.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R2_H2_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m p c k : ℕ, 600 < m → m ≤ 1200 → 1 < m → Squarefree m → p.Prime →
    (∀ q ∈ m.primeFactors, q < p) → 0 < c → m - 1 = (p - 1) * c →
    3 ≤ k → m + c ≠ k * m.totient

def H2 : Prop :=
  ∀ m p c k : ℕ, 1200 < m → 1 < m → Squarefree m → p.Prime →
    (∀ q ∈ m.primeFactors, q < p) → 0 < c → m - 1 = (p - 1) * c →
    3 ≤ k → m + c ≠ k * m.totient

theorem main : H1 → H2 → OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 m p c k hlo
  by_cases h : m ≤ 1200
  · exact h1 m p c k hlo h
  · exact h2 m p c k (Nat.lt_of_not_ge h)

end OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R2_H2_R1_H2_R1_H2_R1
