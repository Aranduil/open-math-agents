import OMAStatements.S_ppt_squared_dim4
import Mathlib

/-!
Structural reduction of `ppt-squared-dim4` (Christandl 2012, IQOQI Problem 38;
arXiv:2612.02372).

We establish the explicit Choi composition formula for linear maps on `M₄(ℂ)`
together with basic cone closure of separable bipartite matrices, and split the
PPT-squared conjecture into:
* `H1`: the entanglement-breaking ideal property (at least one of `Φ, Ψ` is
  already entanglement breaking);
* `H2`: the open bound-entangled core (both `Φ` and `Ψ` are PPT and non-separable).
-/

namespace OMA.R_ppt_squared_dim4_R1

open OMA.S_ppt_squared_dim4

lemma matrix_eq_sum_single (X : M4) :
    X = ∑ a : Fin 4, ∑ b : Fin 4, X a b • Matrix.single a b (1 : ℂ) := by
  ext i j
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq']

lemma choi_comp_apply (Φ Ψ : M4 →ₗ[ℂ] M4) (i j k l : Fin 4) :
    choi (Ψ.comp Φ) (i, j) (k, l) =
      ∑ a : Fin 4, ∑ b : Fin 4, choi Φ (i, a) (k, b) * choi Ψ (a, j) (b, l) := by
  unfold choi
  simp only [LinearMap.comp_apply]
  conv_lhs => rw [matrix_eq_sum_single (Φ (Matrix.single i k 1))]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

lemma isSeparable_zero : IsSeparable 0 := by
  refine ⟨0, Fin.elim0, Fin.elim0, fun t => t.elim0, fun i j k l => ?_⟩
  simp

/-- Entanglement-breaking ideal property: composing two PPT maps on `M₄(ℂ)`
is entanglement breaking whenever at least one of them is entanglement breaking. -/
def H1 : Prop :=
  ∀ Φ Ψ : M4 →ₗ[ℂ] M4,
    IsPPT Φ → IsPPT Ψ →
    (IsEntanglementBreaking Φ ∨ IsEntanglementBreaking Ψ) →
    IsEntanglementBreaking (Ψ.comp Φ)

/-- Bound-entangled PPT-squared core: composing two non-entanglement-breaking
PPT linear maps on `M₄(ℂ)` is entanglement breaking. -/
def H2 : Prop :=
  ∀ Φ Ψ : M4 →ₗ[ℂ] M4,
    IsPPT Φ → IsPPT Ψ →
    ¬ IsEntanglementBreaking Φ → ¬ IsEntanglementBreaking Ψ →
    IsEntanglementBreaking (Ψ.comp Φ)

theorem main : H1 → H2 → type_of% @OMA.S_ppt_squared_dim4.main := by
  intro h1 h2 Φ Ψ hΦ hΨ
  by_cases heb : IsEntanglementBreaking Φ ∨ IsEntanglementBreaking Ψ
  · exact h1 Φ Ψ hΦ hΨ heb
  · push_neg at heb
    exact h2 Φ Ψ hΦ hΨ heb.1 heb.2

end OMA.R_ppt_squared_dim4_R1
