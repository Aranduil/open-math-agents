import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (606, 1212] at e = 909.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ e : ℕ, 606 < e → e ≤ 909 → Odd e → (∀ d, d ∣ e → d % 6 = 1) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → a % 4 = 2 → ¬ 5 ∣ a →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) → (∀ p ∈ S, p % 3 ≠ 2) →
      (1 + 2 ^ a) * (1 + 5 ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * 5 ^ e * (∏ p ∈ S, p) →
      (S.filter (fun p => ∃ i : ℕ, 1 + p = 2 ^ i)).card ≤ K

def H2 : Prop :=
  ∀ e : ℕ, 909 < e → e ≤ 1212 → Odd e → (∀ d, d ∣ e → d % 6 = 1) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → a % 4 = 2 → ¬ 5 ∣ a →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) → (∀ p ∈ S, p % 3 ≠ 2) →
      (1 + 2 ^ a) * (1 + 5 ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * 5 ^ e * (∏ p ∈ S, p) →
      (S.filter (fun p => ∃ i : ℕ, 1 + p = 2 ^ i)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 e hlo hhi
  by_cases h : e ≤ 909
  · exact h1 e hlo h
  · exact h2 e (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1_H1_R1
