import OMAStatements.S_arxiv_2111_13134

/-!
# Reduction for arXiv:2111.13134

We decouple the characterization of `k`-automatic primitive substitution fixed words via
finite odometer factors into its two implications:
* `H1`: `isAutomatic k x → finiteOdometerFactor k x`,
* `H2`: `finiteOdometerFactor k x → isAutomatic k x`.
-/

namespace OMA.R_arxiv_2111_13134_R2

def H1 : Prop :=
  ∀ {m k : ℕ}, 2 ≤ k → ∀ (φ : Fin m → List (Fin m)) (x : ℤ → Fin m),
    OMA.S_arxiv_2111_13134.isPrimitive φ → OMA.S_arxiv_2111_13134.isFixedWord φ x →
    OMA.S_arxiv_2111_13134.isAdmissible φ x → OMA.S_arxiv_2111_13134.isPerronValue φ k →
    (OMA.S_arxiv_2111_13134.orbitClosure x).Infinite →
    OMA.S_arxiv_2111_13134.isAutomatic k x → OMA.S_arxiv_2111_13134.finiteOdometerFactor k x

def H2 : Prop :=
  ∀ {m k : ℕ}, 2 ≤ k → ∀ (φ : Fin m → List (Fin m)) (x : ℤ → Fin m),
    OMA.S_arxiv_2111_13134.isPrimitive φ → OMA.S_arxiv_2111_13134.isFixedWord φ x →
    OMA.S_arxiv_2111_13134.isAdmissible φ x → OMA.S_arxiv_2111_13134.isPerronValue φ k →
    (OMA.S_arxiv_2111_13134.orbitClosure x).Infinite →
    OMA.S_arxiv_2111_13134.finiteOdometerFactor k x → OMA.S_arxiv_2111_13134.isAutomatic k x

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2111_13134.main := by
  intro h1 h2 m k hk φ x hprim hfix hadm hper hinf
  exact ⟨h1 hk φ x hprim hfix hadm hper hinf, h2 hk φ x hprim hfix hadm hper hinf⟩

end OMA.R_arxiv_2111_13134_R2
