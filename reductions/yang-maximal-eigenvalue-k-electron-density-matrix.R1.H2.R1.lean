import OMAReductions.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1

/-!
A split of R1.H2 by whether there are exactly two more orbitals than particles.
It proves nothing by itself. Both cases concern odd K only.

The two-hole bound is known for every cut. The public Open Quantum Problems catalogue (B26)
lists two December 2026 preprints covering it, Kuprel's
*Sharp bounds for fermionic reduced density matrices through fourteen orbitals*
and Gallardo Loya's *Yang's conjecture for three- and four-particle reduced density matrices*.
Both come with Lean proofs of their own. The companion proof establishes the odd case in the
parent reduction's convention. Parts of the second case are known as well, for example K = 3.
-/

namespace OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1_H2_R1

open OMA.S_yang_maximal_eigenvalue_k_electron_density_matrix

/-- The alternating product bound for odd K with 3 ≤ K ≤ R and exactly two holes. -/
def H1 : Prop :=
  ∀ m n K R : ℕ, 1 ≤ n → m = n + 1 → K + R = 2 * n → 3 ≤ K → K ≤ R → K % 2 = 1 →
  ∀ (x : (Fin K → Fin (2 * m)) → ℂ) (y : (Fin R → Fin (2 * m)) → ℂ),
    Antisymmetric x → Antisymmetric y →
    let v := fun f : Fin (K + R) → Fin (2 * m) => x (f ∘ Fin.castAdd R) * y (f ∘ Fin.natAdd K)
    ((2 * n).choose K : ℝ) * (∑ f, ‖∑ σ : Equiv.Perm (Fin (K + R)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * v (f ∘ σ)‖ ^ 2) ≤
      ((K + R).factorial : ℝ) ^ 2 * (yangBound m n (K / 2) false *
        (∑ I, ‖x I‖ ^ 2) * ∑ L, ‖y L‖ ^ 2)

/-- The alternating product bound for odd K with 3 ≤ K ≤ R and at least four holes. -/
def H2 : Prop :=
  ∀ m n K R : ℕ, 1 ≤ n → n + 2 ≤ m → K + R = 2 * n → 3 ≤ K → K ≤ R → K % 2 = 1 →
  ∀ (x : (Fin K → Fin (2 * m)) → ℂ) (y : (Fin R → Fin (2 * m)) → ℂ),
    Antisymmetric x → Antisymmetric y →
    let v := fun f : Fin (K + R) → Fin (2 * m) => x (f ∘ Fin.castAdd R) * y (f ∘ Fin.natAdd K)
    ((2 * n).choose K : ℝ) * (∑ f, ‖∑ σ : Equiv.Perm (Fin (K + R)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * v (f ∘ σ)‖ ^ 2) ≤
      ((K + R).factorial : ℝ) ^ 2 * (yangBound m n (K / 2) false *
        (∑ I, ‖x I‖ ^ 2) * ∑ L, ‖y L‖ ^ 2)

theorem main : H1 → H2 → OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1.H2 := by
  intro h₁ h₂ m n K R hn hm h hk hle he
  rcases (show n + 1 ≤ m from hm).eq_or_lt with h' | h'
  · exact h₁ m n K R hn h'.symm h hk hle he
  · exact h₂ m n K R hn h' h hk hle he

end OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1_H2_R1
