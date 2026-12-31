import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R1_H2_R1

/-!
Bisect H1 band (0, 300] at u = 150.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ u : ℕ, 0 < u → u ≤ 150 → ∃ R : ℕ, 0 < R ∧
    ∀ k : ℕ, ∀ P : MvPolynomial (Fin 6) ℚ, P ≠ 0 →
    ∃ T : ℕ, ∀ N ≥ T, ∃ S : Finset (Submodule ℚ (Fin k × Bool → ℚ)),
      S.card^u ≤ N ∧
      (∀ V ∈ S, Module.finrank ℚ V < R ∧
        (∃ p : ℕ, 1 < p ∧ p^u ≤ N ∧
          ∀ e : Fin R → Fin k × Bool, ∃ c b : Fin R → Fin p, c ≠ b ∧
          ∀ v ∈ V, ∑ i, (((c i:ℕ):ℚ)-((b i:ℕ):ℚ))*v (e i) = 0)) ∧
      ∀ x : Fin k × Bool → ℤ, (∀ i, |x i| ≤ ((N^5:ℕ):ℤ)) →
        (∀ e : Fin 6 → Fin k × Bool, MvPolynomial.eval (fun i => (x (e i):ℚ)) P = 0) →
        ∃ V ∈ S, (fun i => (x i:ℚ)) ∈ V

def H2 : Prop :=
  ∀ u : ℕ, 150 < u → u ≤ 300 → ∃ R : ℕ, 0 < R ∧
    ∀ k : ℕ, ∀ P : MvPolynomial (Fin 6) ℚ, P ≠ 0 →
    ∃ T : ℕ, ∀ N ≥ T, ∃ S : Finset (Submodule ℚ (Fin k × Bool → ℚ)),
      S.card^u ≤ N ∧
      (∀ V ∈ S, Module.finrank ℚ V < R ∧
        (∃ p : ℕ, 1 < p ∧ p^u ≤ N ∧
          ∀ e : Fin R → Fin k × Bool, ∃ c b : Fin R → Fin p, c ≠ b ∧
          ∀ v ∈ V, ∑ i, (((c i:ℕ):ℚ)-((b i:ℕ):ℚ))*v (e i) = 0)) ∧
      ∀ x : Fin k × Bool → ℤ, (∀ i, |x i| ≤ ((N^5:ℕ):ℤ)) →
        (∀ e : Fin 6 → Fin k × Bool, MvPolynomial.eval (fun i => (x (e i):ℚ)) P = 0) →
        ∃ V ∈ S, (fun i => (x i:ℚ)) ∈ V

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 u hlo hhi
  by_cases h : u ≤ 150
  · exact h1 u hlo h
  · exact h2 u (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R1_H2_R1_H1_R1
