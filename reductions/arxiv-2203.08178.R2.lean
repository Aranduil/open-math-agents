import OMAStatements.S_arxiv_2203_08178

/-!
# Reduction for arXiv:2203.08178

We split closed embeddings `φ : k[X₀, X₁, X₂] →ₐ[k] k[t]` of the affine line in `𝔸³`
by the degree of the first coordinate polynomial `φ (X 0)`:
* `H1`: linear or constant first coordinate `(φ (X 0)).natDegree ≤ 1`,
* `H2`: nonlinear first coordinate `2 ≤ (φ (X 0)).natDegree`.
-/

namespace OMA.R_arxiv_2203_08178_R2

open MvPolynomial

def H1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (φ : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k),
    Function.Surjective φ → (φ (X 0)).natDegree ≤ 1 → OMA.S_arxiv_2203_08178.Rectifiable φ

def H2 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (φ : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k),
    Function.Surjective φ → 2 ≤ (φ (X 0)).natDegree → OMA.S_arxiv_2203_08178.Rectifiable φ

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2203_08178.main := by
  intro h1 h2 k _ _ _ φ hsurj
  by_cases hdeg : (φ (X 0)).natDegree ≤ 1
  · exact h1 k φ hsurj hdeg
  · exact h2 k φ hsurj (by omega)

end OMA.R_arxiv_2203_08178_R2
