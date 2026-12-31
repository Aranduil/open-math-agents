import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1_H2_R2_H2_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1_H2_R2_H2_R1_H1_R1

open Finset
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ D : ℕ, 0 < D ∧
    ∀ r : ℕ, 0 < r → ∀ L : ℕ, ∃ X : ℕ, L ≤ X ∧
      X ≤ D * ((range X).filter (fun n =>
        k < n ∧ Nat.factorial (k + 1) ^ (k + 1) ∣ n + 1 ∧
          ∀ i p : ℕ, i ≤ k → p.Prime → k + 1 < p → p ∣ n - i →
            X < p ^ r →
            (n - i).factorization p ≤
              ((Ico 1 (2 * (n - i) + 1)).filter (fun j =>
                p ^ j ≤ (n - i) % p ^ j + (n - i) % p ^ j)).card)).card

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ D : ℕ, 0 < D ∧
    ∀ r : ℕ, 0 < r → ∀ L : ℕ, ∃ X : ℕ, L ≤ X ∧
      X ≤ D * ((range X).filter (fun n =>
        k < n ∧ Nat.factorial (k + 1) ^ (k + 1) ∣ n + 1 ∧
          ∀ i p : ℕ, i ≤ k → p.Prime → k + 1 < p → p ∣ n - i →
            X < p ^ r →
            (n - i).factorization p ≤
              ((Ico 1 (2 * (n - i) + 1)).filter (fun j =>
                p ^ j ≤ (n - i) % p ^ j + (n - i) % p ^ j)).card)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1_H2_R2_H2_R1_H1_R1
