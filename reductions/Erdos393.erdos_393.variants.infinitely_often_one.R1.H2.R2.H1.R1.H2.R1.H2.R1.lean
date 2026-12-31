import OMAReductions.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R2_H1_R1_H2_R1

/-!
Refine H2 at N = 1200.
-/

namespace OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ N : ℕ, 600 < N → N ≤ 1200 → ∃ n ≥ N, ∀ d : ℕ, (n + d + 1).Prime → n + d + 1 ≤ n ^ 3 →
    jacobiSym ((d.factorial : ℤ) * (d.factorial + 4 * (-1) ^ (d + 1))) (n + d + 1) ≠ -1

def H2 : Prop :=
  ∀ N : ℕ, 1200 < N → ∃ n ≥ N, ∀ d : ℕ, (n + d + 1).Prime → n + d + 1 ≤ n ^ 3 →
    jacobiSym ((d.factorial : ℤ) * (d.factorial + 4 * (-1) ^ (d + 1))) (n + d + 1) ≠ -1

theorem main : H1 → H2 → OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 N hlo
  by_cases h : N ≤ 1200
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R2_H1_R1_H2_R1_H2_R1
