import OMAReductions.R_Erdos396_erdos_396_R45_H2_R1_H2_R1

/-!
Bisect H1 band (0, 300] at w = 150.
-/

namespace OMA.R_Erdos396_erdos_396_R45_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ w : ℕ, 0 < w → w ≤ 150 → ∃ n : ℕ, w ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ w → p ^ (2*w) ∣ n+1) ∧
    ∀ p : ℕ, p.Prime → w < p → n % p < w →
      w ≤ n % (p^2) ∧ ∃ t ∈ Ico 1 (Nat.log p (2*n)+1), p^t ≤ 2*(n % p^t)

def H2 : Prop :=
  ∀ w : ℕ, 150 < w → w ≤ 300 → ∃ n : ℕ, w ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ w → p ^ (2*w) ∣ n+1) ∧
    ∀ p : ℕ, p.Prime → w < p → n % p < w →
      w ≤ n % (p^2) ∧ ∃ t ∈ Ico 1 (Nat.log p (2*n)+1), p^t ≤ 2*(n % p^t)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R45_H2_R1_H2_R1.H1 := by
  intro h1 h2 w hlo hhi
  by_cases h : w ≤ 150
  · exact h1 w hlo h
  · exact h2 w (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R45_H2_R1_H2_R1_H1_R1
