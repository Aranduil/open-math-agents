import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ P : MvPolynomial (Fin 6) ℚ, P ≠ 0 ∧
    ∀ N : ℕ, 256 ≤ N → ∀ a q : ℕ → ℕ,
      (∀ i ≤ k+1, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →
      (∀ i < k+1, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →
      ∀ e : Fin 6 → Fin k × Bool,
        MvPolynomial.eval ((fun j : Fin k × Bool => ((if j.2 then (a (j.1.val+1):ℤ)-a j.1
          else (q (j.1.val+1):ℤ)-q j.1 : ℤ):ℚ)) ∘ e) P = 0

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ P : MvPolynomial (Fin 6) ℚ, P ≠ 0 ∧
    ∀ N : ℕ, 256 ≤ N → ∀ a q : ℕ → ℕ,
      (∀ i ≤ k+1, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →
      (∀ i < k+1, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →
      ∀ e : Fin 6 → Fin k × Bool,
        MvPolynomial.eval ((fun j : Fin k × Bool => ((if j.2 then (a (j.1.val+1):ℤ)-a j.1
          else (q (j.1.val+1):ℤ)-q j.1 : ℤ):ℚ)) ∘ e) P = 0

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R1_H1_R1
