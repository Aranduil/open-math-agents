import OMAReductions.R_wp_szymanski_s_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1220.
-/

namespace OMA.R_wp_szymanski_s_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_wp_szymanski_s_conjecture

def H1 : Prop :=
  ∀ n : ℕ, 610 < n → n ≤ 1220 → ∀ σ : Equiv.Perm (Fin n → Bool),
    ¬ (∀ v, hammingDist v (σ v) ≤ 1) →
    ¬ (∃ c : Fin n → Bool, ∀ v i, σ v i = xor (v i) (c i)) →
    IsRoutable n σ

def H2 : Prop :=
  ∀ n : ℕ, 1220 < n → ∀ σ : Equiv.Perm (Fin n → Bool),
    ¬ (∀ v, hammingDist v (σ v) ≤ 1) →
    ¬ (∃ c : Fin n → Bool, ∀ v i, σ v i = xor (v i) (c i)) →
    IsRoutable n σ

theorem main : H1 → H2 → OMA.R_wp_szymanski_s_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1220
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_wp_szymanski_s_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
