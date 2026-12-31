import OMAReductions.R_Erdos723_erdos_723_R1_H3_R1_H4_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_Erdos723_erdos_723_R1_H3_R1_H4_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 75 → (n = 20 ∨ 24 ≤ n) → ¬ IsPrimePow n →
    (n % 4 = 1 ∨ n % 4 = 2 → ∃ a b : ℕ, n = a ^ 2 + b ^ 2) →
    ∀ h0 : 0 < n,
    ¬ ∃ L : Fin (n - 3) → Fin n → Fin n → Fin n,
      (∀ k c, L k ⟨0, h0⟩ c = c) ∧
      (∀ k r, Function.Injective (L k r)) ∧
      (∀ k c, Function.Injective (fun r => L k r c)) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Function.Injective (fun p : Fin n × Fin n => (L k₁ p.1 p.2, L k₂ p.1 p.2)))

def H2 : Prop :=
  ∀ n : ℕ, 75 < n → n ≤ 150 → (n = 20 ∨ 24 ≤ n) → ¬ IsPrimePow n →
    (n % 4 = 1 ∨ n % 4 = 2 → ∃ a b : ℕ, n = a ^ 2 + b ^ 2) →
    ∀ h0 : 0 < n,
    ¬ ∃ L : Fin (n - 3) → Fin n → Fin n → Fin n,
      (∀ k c, L k ⟨0, h0⟩ c = c) ∧
      (∀ k r, Function.Injective (L k r)) ∧
      (∀ k c, Function.Injective (fun r => L k r c)) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Function.Injective (fun p : Fin n × Fin n => (L k₁ p.1 p.2, L k₂ p.1 p.2)))

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 75
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos723_erdos_723_R1_H3_R1_H4_R1_H1_R1_H1_R1
