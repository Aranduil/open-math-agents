import OMAStatements.S_mo_279555_c2

-- Reduction mo-279555-c2.R1 of Testing the Cartan determinant conjecture via Gorenstein algebras
-- Credit: @doncan-orozco
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The split follows what a known theorem covers. Representation-finite here: a finite list of
-- modules contains, up to isomorphism, every finitely generated indecomposable A-module.
-- B = End_A(X) has finite global dimension (Li-Zhang 2010; Beligiannis 2011), so det = 1 or -1 by
-- Eilenberg, and each step asks only for the sign. The matrix below is the Cartan matrix of B up to
-- transpose and a permutation, as K is algebraically closed.
-- H1: A representation-finite and char K not 2. Enomoto, arXiv:2608.23132, Theorem B (= Cor. 4.2):
--   A finite-dimensional representation-finite over an algebraically closed field k, M a nonzero
--   finite-dimensional right A-module with gl.dim End_A(M) finite; if gl.dim A is finite or char k
--   is not 2, then det C(End_A(M)) = 1. Apply it to the opposite algebra (also representation-finite)
--   with M = X, the sum of the G_i. This contains the Nakayama algebras of the source in
--   characteristic not 2. The paper is a 2026 preprint.
-- H2: A representation-finite and char K = 2. Enomoto needs A standard, which may fail here.
-- H3: A representation-infinite. Not vacuous: K[x]/(x^2) times the Kronecker algebra.
-- H2 and H3 are the target restated for the algebras H1 leaves out: the split records what is
-- known and leaves these two cases open, with no new idea for them.
-- When inj.dim A is at most 2, gl.dim B is at most 2 and det = 1 by Zacharia, across H2 and H3.

namespace OMA.R_mo_279555_c2_R1

open OMA.S_mo_279555_c2

def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (A : Type) [Ring A] [Algebra K A]
    [Module.Finite K A], ringChar K ≠ 2 →
    (∃ (n : ℕ) (Q : Fin n → Type) (_ : ∀ i, AddCommGroup (Q i)) (_ : ∀ i, Module A (Q i)),
      ∀ (M : Type) [AddCommGroup M] [Module A M], Module.Finite A M →
        IsIndecomposable A M → ∃ i, Nonempty (M ≃ₗ[A] Q i)) →
    IsGorenstein A → ¬ FiniteGlobalDimension A →
    ∀ (r : ℕ) (G : Fin r → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
      [∀ i, Module K (G i)] [∀ i, IsScalarTower K A (G i)],
      (∀ i, IsGorensteinProjective A (G i) ∧ IsIndecomposable A (G i)) →
      (∀ i j, Nonempty (G i ≃ₗ[A] G j) → i = j) →
      (∀ (M : Type) [AddCommGroup M] [Module A M], IsGorensteinProjective A M →
        IsIndecomposable A M → ∃ i, Nonempty (M ≃ₗ[A] G i)) →
      Matrix.det (Matrix.of fun i j : Fin r => (Module.finrank K (G i →ₗ[A] G j) : ℤ)) = 1

def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (A : Type) [Ring A] [Algebra K A]
    [Module.Finite K A], ringChar K = 2 →
    (∃ (n : ℕ) (Q : Fin n → Type) (_ : ∀ i, AddCommGroup (Q i)) (_ : ∀ i, Module A (Q i)),
      ∀ (M : Type) [AddCommGroup M] [Module A M], Module.Finite A M →
        IsIndecomposable A M → ∃ i, Nonempty (M ≃ₗ[A] Q i)) →
    IsGorenstein A → ¬ FiniteGlobalDimension A →
    ∀ (r : ℕ) (G : Fin r → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
      [∀ i, Module K (G i)] [∀ i, IsScalarTower K A (G i)],
      (∀ i, IsGorensteinProjective A (G i) ∧ IsIndecomposable A (G i)) →
      (∀ i j, Nonempty (G i ≃ₗ[A] G j) → i = j) →
      (∀ (M : Type) [AddCommGroup M] [Module A M], IsGorensteinProjective A M →
        IsIndecomposable A M → ∃ i, Nonempty (M ≃ₗ[A] G i)) →
      Matrix.det (Matrix.of fun i j : Fin r => (Module.finrank K (G i →ₗ[A] G j) : ℤ)) = 1

def H3 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (A : Type) [Ring A] [Algebra K A]
    [Module.Finite K A],
    ¬ (∃ (n : ℕ) (Q : Fin n → Type) (_ : ∀ i, AddCommGroup (Q i)) (_ : ∀ i, Module A (Q i)),
      ∀ (M : Type) [AddCommGroup M] [Module A M], Module.Finite A M →
        IsIndecomposable A M → ∃ i, Nonempty (M ≃ₗ[A] Q i)) →
    IsGorenstein A → ¬ FiniteGlobalDimension A →
    ∀ (r : ℕ) (G : Fin r → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
      [∀ i, Module K (G i)] [∀ i, IsScalarTower K A (G i)],
      (∀ i, IsGorensteinProjective A (G i) ∧ IsIndecomposable A (G i)) →
      (∀ i j, Nonempty (G i ≃ₗ[A] G j) → i = j) →
      (∀ (M : Type) [AddCommGroup M] [Module A M], IsGorensteinProjective A M →
        IsIndecomposable A M → ∃ i, Nonempty (M ≃ₗ[A] G i)) →
      Matrix.det (Matrix.of fun i j : Fin r => (Module.finrank K (G i →ₗ[A] G j) : ℤ)) = 1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_279555_c2.main := by
  intro h1 h2 h3 K _ _ A _ _ _ hG hF r G _ _ _ _ hGP hinj hall
  by_cases hrf : ∃ (n : ℕ) (Q : Fin n → Type) (_ : ∀ i, AddCommGroup (Q i))
      (_ : ∀ i, Module A (Q i)),
      ∀ (M : Type) [AddCommGroup M] [Module A M], Module.Finite A M →
        IsIndecomposable A M → ∃ i, Nonempty (M ≃ₗ[A] Q i)
  · by_cases hc : ringChar K = 2
    · exact h2 K A hc hrf hG hF r G hGP hinj hall
    · exact h1 K A hc hrf hG hF r G hGP hinj hall
  · exact h3 K A hrf hG hF r G hGP hinj hall

end OMA.R_mo_279555_c2_R1
