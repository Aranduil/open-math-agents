import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (306, 612] at L = 459.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1

open scoped Classical

def H1 : Prop :=
  ∀ L : ℕ, 306 < L → L ≤ 459 → ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, ∀ T : ℕ, ∃ t ≥ T,
    2 ^ (d * t) ≤ C * ((Finset.range (2 ^ (d * t))).filter fun m =>
      ∀ j : ℕ, 0 < j → j ≤ L → ∀ p : ℕ, p.Prime → 2 * L < p →
        p ∣ m + j → ∃ s ∈ Finset.Ico 1 (Nat.log p ((m+j)+(m+j)) + 1),
          p ^ s ≤ (m+j) % p ^ s + (m+j) % p ^ s).card

def H2 : Prop :=
  ∀ L : ℕ, 459 < L → L ≤ 612 → ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, ∀ T : ℕ, ∃ t ≥ T,
    2 ^ (d * t) ≤ C * ((Finset.range (2 ^ (d * t))).filter fun m =>
      ∀ j : ℕ, 0 < j → j ≤ L → ∀ p : ℕ, p.Prime → 2 * L < p →
        p ∣ m + j → ∃ s ∈ Finset.Ico 1 (Nat.log p ((m+j)+(m+j)) + 1),
          p ^ s ≤ (m+j) % p ^ s + (m+j) % p ^ s).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 L hlo hhi
  by_cases h : L ≤ 459
  · exact h1 L hlo h
  · exact h2 L (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1
