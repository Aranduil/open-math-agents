import OMAReductions.R_oeis_a084673_R1_H2_R1

/-!
Split tail 32 < n at n = 332.
-/

namespace OMA.R_oeis_a084673_R1_H2_R1_H2_R1

open OMA.S_oeis_a084673

def H1 : Prop :=
  ∀ n : ℕ, 32 < n → n ≤ 332 → (¬ ∃ candidate : ℕ, candidate.Prime ∧ candidate ∈ candidateSet n ∧ candidate ≤ 10^n+3*repunit n) →
    ∀ digit altered place prime : ℕ, 2 ≤ digit → digit < 10 → altered < 10 → altered ≠ digit → place ≤ n →
      prime.Prime → 10^n+3*repunit n ≤ prime → prime < 10^(n+1) →
      prime + digit*10^place = digit*repunit (n+1) + altered*10^place →
      ∃ candidate : ℕ, candidate.Prime ∧ candidate ∈ candidateSet n ∧ candidate ≤ prime

def H2 : Prop :=
  ∀ n : ℕ, 332 < n → (¬ ∃ candidate : ℕ, candidate.Prime ∧ candidate ∈ candidateSet n ∧ candidate ≤ 10^n+3*repunit n) →
    ∀ digit altered place prime : ℕ, 2 ≤ digit → digit < 10 → altered < 10 → altered ≠ digit → place ≤ n →
      prime.Prime → 10^n+3*repunit n ≤ prime → prime < 10^(n+1) →
      prime + digit*10^place = digit*repunit (n+1) + altered*10^place →
      ∃ candidate : ℕ, candidate.Prime ∧ candidate ∈ candidateSet n ∧ candidate ≤ prime

theorem main : H1 → H2 → OMA.R_oeis_a084673_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 332
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a084673_R1_H2_R1_H2_R1
