import OMAReductions.R_Erdos396_erdos_396_R44_H2_R1_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_Erdos396_erdos_396_R44_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → ∃ C : ℕ, ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
    X ≤ C * ((Ioc k X).filter fun n => ∀ p : ℕ, p.Prime → k+1 < p →
      n.factorization p + (k.factorial.factorization p + ((n-1).choose k).factorization p) ≤ ((Ico 1 (Nat.log p (2*n) + 1)).filter fun i => p^i ≤ n % p^i + n % p^i).card).card

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∃ C : ℕ, ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
    X ≤ C * ((Ioc k X).filter fun n => ∀ p : ℕ, p.Prime → k+1 < p →
      n.factorization p + (k.factorial.factorization p + ((n-1).choose k).factorization p) ≤ ((Ico 1 (Nat.log p (2*n) + 1)).filter fun i => p^i ≤ n % p^i + n % p^i).card).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R44_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R44_H2_R1_H2_R1_H1_R1
