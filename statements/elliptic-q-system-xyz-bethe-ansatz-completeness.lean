import Mathlib

/-!
# Completeness of the Elliptic Q-system for XYZ Spin Chains

Source: https://arxiv.org/abs/2612.10846
Credit: @bobybarack

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. It can be merged before anyone has read it, and Lean cannot check the translation: compare it with the source yourself.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_elliptic_q_system_xyz_bethe_ansatz_completeness

open Complex

/-- The crossing parameter η is generic with respect to τ if no positive integer multiple
lies in the period lattice ℤ + τℤ. -/
def IsGenericEta (τ η : ℂ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ ∃ m n : ℤ, (k : ℂ) * η = (m : ℂ) + (n : ℂ) * τ

/-- Jacobi theta function θ₁(u | τ), normalized so that it has simple zeros at ℤ + τℤ,
θ₁(u + 1 | τ) = -θ₁(u | τ), and θ₁(u + τ | τ) = -exp(-πi(2u + τ)) θ₁(u | τ). -/
noncomputable def theta1 (u τ : ℂ) : ℂ :=
  -I * ∑' n : ℤ, (-1 : ℂ) ^ n *
    Complex.exp (Real.pi * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + Real.pi * I * (2 * (n : ℂ) + 1) * u)

/-- Jacobi theta function θ₂(u | τ). -/
noncomputable def theta2 (u τ : ℂ) : ℂ :=
  ∑' n : ℤ,
    Complex.exp (Real.pi * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + Real.pi * I * (2 * (n : ℂ) + 1) * u)

/-- Jacobi theta function θ₃(u | τ). -/
noncomputable def theta3 (u τ : ℂ) : ℂ :=
  ∑' n : ℤ,
    Complex.exp (Real.pi * I * (n : ℂ) ^ 2 * τ + 2 * Real.pi * I * (n : ℂ) * u)

/-- Jacobi theta function θ₄(u | τ). -/
noncomputable def theta4 (u τ : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n *
    Complex.exp (Real.pi * I * (n : ℂ) ^ 2 * τ + 2 * Real.pi * I * (n : ℂ) * u)

/-- Indexed Jacobi theta functions with the convention θ₅ = θ₁. -/
noncomputable def thetaIdx (α : Fin 4) (u τ : ℂ) : ℂ :=
  match α.val with
  | 0 => theta1 u τ
  | 1 => theta4 u τ
  | 2 => theta3 u τ
  | _ => theta2 u τ

/-- The identity and three Pauli matrices σ⁰, σ¹, σ², σ³. -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ![![1, 0], ![0, 1]]
  | 1 => ![![0, 1], ![1, 0]]
  | 2 => ![![0, -I], ![I, 0]]
  | 3 => ![![1, 0], ![0, -1]]

/-- Boltzmann weights W_α(u) = θ₁(η | τ) · θ_{5-α}(u + η/2 | τ) / (2 · θ_{5-α}(η/2 | τ)). -/
noncomputable def weightW (α : Fin 4) (u τ η : ℂ) : ℂ :=
  theta1 η τ * thetaIdx α (u + η / 2) τ / (2 * thetaIdx α (η / 2) τ)

/-- The 2×2 auxiliary-space block of the XYZ R-matrix at quantum-space indices (s, s'). -/
noncomputable def RBlock (u τ η : ℂ) (s s' : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ α : Fin 4, (weightW α u τ η * pauli α s s') • pauli α

/-- The transfer matrix T(u) = tr_a R_{a1}(u) ⋯ R_{aL}(u) on (ℂ²)^⊗L. -/
noncomputable def TMatrix (L : ℕ) (u τ η : ℂ) :
    Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  fun s s' =>
    Matrix.trace ((List.finRange L).foldl (fun acc j => acc * RBlock u τ η (s j) (s' j)) 1)

/-- T(u) is an eigenvalue of T(u) if there is a nonzero vector v independent of u
such that T(u) v = T(u) v for all u ∈ ℂ. -/
def IsTEigenvalue (L : ℕ) (τ η : ℂ) (T : ℂ → ℂ) : Prop :=
  ∃ v : (Fin L → Fin 2) → ℂ, v ≠ 0 ∧ ∀ u : ℂ, (TMatrix L u τ η).mulVec v = T u • v

/-- Seed function Q_{0,0}(u) = θ₁(u + η/2 | τ)^{2M}. -/
noncomputable def Q00 (M : ℕ) (τ η u : ℂ) : ℂ :=
  theta1 (u + η / 2) τ ^ (2 * M)

/-- Seed function Q_{1,0}(u) = exp(πi(M + ν₃)u) ∏_{j=1}^M θ₁(u - u_j | τ). -/
noncomputable def Q10 (M : ℕ) (τ : ℂ) (ν3 : Fin 2) (uRoots : Fin M → ℂ) (u : ℂ) : ℂ :=
  Complex.exp (Real.pi * I * ((M : ℂ) + (ν3.val : ℂ)) * u) *
    ∏ j : Fin M, theta1 (u - uRoots j) τ

/-- Derived function Q_{1,1}(u) = Q_{1,0}(u + η/2) - Q_{1,0}(u - η/2). -/
noncomputable def Q11 (M : ℕ) (τ η : ℂ) (ν3 : Fin 2) (uRoots : Fin M → ℂ) (u : ℂ) : ℂ :=
  Q10 M τ ν3 uRoots (u + η / 2) - Q10 M τ ν3 uRoots (u - η / 2)

/-- Derived function Q_{1,2}(u) = Q_{1,1}(u + η/2) - Q_{1,1}(u - η/2). -/
noncomputable def Q12 (M : ℕ) (τ η : ℂ) (ν3 : Fin 2) (uRoots : Fin M → ℂ) (u : ℂ) : ℂ :=
  Q11 M τ η ν3 uRoots (u + η / 2) - Q11 M τ η ν3 uRoots (u - η / 2)

/-- A solution of the elliptic Q-system for L = 2M with sector labels (ν₁, ν₃) ∈ {0, 1}²,
Bethe roots u₁, …, u_M satisfying the sum rule modulo ℤ, the bilinear QQ-relations,
and entireness of all Q_{a,b} (a ∈ {0, 1}, b ∈ {0, 1, 2}). -/
def IsQSystemSolution (M : ℕ) (τ η : ℂ) (ν1 ν3 : Fin 2) (uRoots : Fin M → ℂ)
    (Q01 Q02 : ℂ → ℂ) : Prop :=
  (∃ m : ℤ, ∑ j : Fin M, uRoots j =
      -(M : ℂ) * η / 2 + ((M : ℂ) + (ν1.val : ℂ)) / 2 -
      ((M : ℂ) + (ν3.val : ℂ)) / 2 * τ + (m : ℂ)) ∧
  (∀ u : ℂ,
    Q10 M τ ν3 uRoots u * Q01 u =
      Q11 M τ η ν3 uRoots (u + η / 2) * Q00 M τ η (u - η / 2) -
      Q11 M τ η ν3 uRoots (u - η / 2) * Q00 M τ η (u + η / 2)) ∧
  (∀ u : ℂ,
    Q11 M τ η ν3 uRoots u * Q02 u =
      Q12 M τ η ν3 uRoots (u + η / 2) * Q01 (u - η / 2) -
      Q12 M τ η ν3 uRoots (u - η / 2) * Q01 (u + η / 2)) ∧
  Differentiable ℂ (Q00 M τ η) ∧
  Differentiable ℂ (Q10 M τ ν3 uRoots) ∧
  Differentiable ℂ (Q11 M τ η ν3 uRoots) ∧
  Differentiable ℂ (Q12 M τ η ν3 uRoots) ∧
  Differentiable ℂ Q01 ∧
  Differentiable ℂ Q02

/-- The transfer-matrix function associated with a Q-system solution:
T(u) = Q_{0,1}(u) + θ₁(u + η | τ)^{2M} + θ₁(u | τ)^{2M}. -/
noncomputable def associatedT (M : ℕ) (τ η : ℂ) (Q01 : ℂ → ℂ) (u : ℂ) : ℂ :=
  Q01 u + theta1 (u + η) τ ^ (2 * M) + theta1 u τ ^ (2 * M)

theorem main :
    ∀ (M : ℕ), 1 ≤ M →
    ∀ (τ η : ℂ), 0 < τ.im → IsGenericEta τ η →
      (∀ (ν1 ν3 : Fin 2) (uRoots : Fin M → ℂ) (Q01 Q02 : ℂ → ℂ),
        IsQSystemSolution M τ η ν1 ν3 uRoots Q01 Q02 →
        IsTEigenvalue (2 * M) τ η (associatedT M τ η Q01)) ∧
      (∀ (T : ℂ → ℂ),
        IsTEigenvalue (2 * M) τ η T →
        ∃ (ν1 ν3 : Fin 2) (uRoots : Fin M → ℂ) (Q01 Q02 : ℂ → ℂ),
          IsQSystemSolution M τ η ν1 ν3 uRoots Q01 Q02 ∧
          ∀ u : ℂ, T u = associatedT M τ η Q01 u) := by
  sorry

end OMA.S_elliptic_q_system_xyz_bethe_ansatz_completeness
