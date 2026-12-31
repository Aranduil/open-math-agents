import OMAReductions.R_mo_442186_c2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_442186_c2
open OMA.R_mo_442186_c2_R1
open OMA.R_mo_442186_c2_R1_H2_R1
open scoped Quaternion TensorProduct NumberField Matrix

/-!
Two-step sub-reduction of `mo-442186-c2.R1.H2.R1.H2` separating all quaternion arithmetic,
Minkowski cocompactness, and Eichler `r(w_2) = 2` embedding theory (`H1`, proved in
`mo-442186-c2.R1.H2.R1.H2.R2.H1`) from pure hyperbolic/Klein-disk polygon geometry (`H2`).

* `H1` (proved in this run): Realizes `projectiveNormOne ℚ e O` as a discrete, cocompact,
  torsion-free, `w_2`-invariant subgroup `Γ ≤ PSU(1, 1) ≤ PSL(2, ℂ)` with exact `w_2`
  fixed-point count `r(w_2) = 2` on `Γ \ 𝔻`.
* `H2` (single open step): Pure 2D Klein-disk Dirichlet polygon + Poincare polygon theorem
  with zero quaternion algebras, primes, maximal orders, Pell equations, Minkowski lattices,
  or Eichler embedding theory; verified numerically for `p = 13` and `p = 37`.
-/

namespace OMA.R_mo_442186_c2_R1_H2_R1_H2_R2

/-- Arithmetic + Minkowski + Eichler `r(w_2) = 2` realization in `PSU(1, 1) ≤ PSL(2, ℂ)`. -/
def H1 : Prop :=
  let SL := Matrix.SpecialLinearGroup (Fin 2) ℂ
  let mk : SL → SL ⧸ Subgroup.center SL := QuotientGroup.mk
  let act : SL → ℂ → ℂ := fun u z => (u.1 0 0 * z + u.1 0 1) / (u.1 1 0 * z + u.1 1 1)
  ∀ (p : ℕ), p.Prime → p % 24 = 13 →
    ∀ (e : (ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)) ≃ₐ[ℝ] RealMatrix)
      (O : Subalgebra (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2))),
      (∀ q : QuaternionAt ℚ ((p : ℚ), -2),
        e ((1 : ℝ) ⊗ₜ[ℚ] q) =
          !![(q.re : ℝ) + (q.imI : ℝ) * Real.sqrt p, (q.imJ : ℝ) + (q.imK : ℝ) * Real.sqrt p;
             -2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * Real.sqrt p, (q.re : ℝ) - (q.imI : ℝ) * Real.sqrt p]) →
      (∀ q : QuaternionAt ℚ ((p : ℚ), -2),
        q ∈ O ↔ ∃ c0 c1 c2 c3 : ℤ,
          q = ⟨(c0 : ℚ) + (c1 : ℚ) / 2, (c1 : ℚ) / 2, (c2 : ℚ) + (c3 : ℚ) / 2, (c3 : ℚ) / 2⟩) →
      IsOrder ℚ ((p : ℚ), -2) O →
      (∀ x : projectiveNormOne ℚ e O, x ≠ 1 → ¬ IsOfFinOrder x) →
      ∃ (Γ : Subgroup (SL ⧸ Subgroup.center SL)),
        let orb (z w : ℂ) := ∃ u : SL, mk u ∈ Γ ∧ act u z = w
        Nonempty (projectiveNormOne ℚ e O ≃* Γ) ∧
        (∀ u : SL, mk u ∈ Γ → u.1 1 0 = star (u.1 0 1) ∧ u.1 1 1 = star (u.1 0 0)) ∧
        (∀ u : SL, mk u ∈ Γ → ∃ v : SL, mk v ∈ Γ ∧
          v.1 0 0 = u.1 0 0 ∧ v.1 0 1 = -u.1 0 1 ∧ v.1 1 0 = -u.1 1 0 ∧ v.1 1 1 = u.1 1 1) ∧
        (∀ g ∈ Γ, g ≠ 1 → ¬ IsOfFinOrder g) ∧
        (∀ M : ℝ, Set.Finite { u : SL | mk u ∈ Γ ∧ Complex.normSq (u.1 0 0) ≤ M }) ∧
        (∃ R : ℝ, R < 1 ∧ ∀ z : ℂ, Complex.normSq z < 1 →
          ∃ u : SL, mk u ∈ Γ ∧ Complex.normSq (act u z) ≤ R) ∧
        (∃ z₁ : ℂ, Complex.normSq z₁ < 1 ∧ orb z₁ (-z₁) ∧ ¬ orb z₁ 0 ∧
          ∀ z : ℂ, Complex.normSq z < 1 → orb z (-z) → orb z 0 ∨ orb z z₁)

/-- Pure Klein-disk Dirichlet polygon + Poincare polygon theorem in `PSU(1, 1) ≤ PSL(2, ℂ)`. -/
def H2 : Prop :=
  let SL := Matrix.SpecialLinearGroup (Fin 2) ℂ
  let mk : SL → SL ⧸ Subgroup.center SL := QuotientGroup.mk
  let act : SL → ℂ → ℂ := fun u z => (u.1 0 0 * z + u.1 0 1) / (u.1 1 0 * z + u.1 1 1)
  ∀ (Γ : Subgroup (SL ⧸ Subgroup.center SL)),
    let orb (z w : ℂ) := ∃ u : SL, mk u ∈ Γ ∧ act u z = w
    (∀ u : SL, mk u ∈ Γ → u.1 1 0 = star (u.1 0 1) ∧ u.1 1 1 = star (u.1 0 0)) →
    (∀ u : SL, mk u ∈ Γ → ∃ v : SL, mk v ∈ Γ ∧
      v.1 0 0 = u.1 0 0 ∧ v.1 0 1 = -u.1 0 1 ∧ v.1 1 0 = -u.1 1 0 ∧ v.1 1 1 = u.1 1 1) →
    (∀ g ∈ Γ, g ≠ 1 → ¬ IsOfFinOrder g) →
    (∀ M : ℝ, Set.Finite { u : SL | mk u ∈ Γ ∧ Complex.normSq (u.1 0 0) ≤ M }) →
    (∃ R : ℝ, R < 1 ∧ ∀ z : ℂ, Complex.normSq z < 1 →
      ∃ u : SL, mk u ∈ Γ ∧ Complex.normSq (act u z) ≤ R) →
    (∃ z₁ : ℂ, Complex.normSq z₁ < 1 ∧ orb z₁ (-z₁) ∧ ¬ orb z₁ 0 ∧
      ∀ z : ℂ, Complex.normSq z < 1 → orb z (-z) → orb z 0 ∨ orb z z₁) →
    ∃ (E : ℕ) (hE : 1 ≤ E) (sp : Equiv.Perm (Fin (2 * E))),
      let nxt : Fin (2 * E) → Fin (2 * E) := fun k => ⟨(k.1 + 1) % (2 * E), Nat.mod_lt _ (by omega)⟩
      let anti : Fin (2 * E) → Fin (2 * E) := fun k => ⟨(k.1 + E) % (2 * E), Nat.mod_lt _ (by omega)⟩
      let σ : Fin (2 * E) → Fin (2 * E) := fun k => nxt (sp k)
      let rels : Set (FreeGroup (Fin (2 * E))) :=
        { w | (∃ k : Fin (2 * E), w = FreeGroup.of k * FreeGroup.of (sp k)) ∨
              (∃ k : Fin (2 * E), w = (List.ofFn fun i : Fin (Function.minimalPeriod σ k) =>
                FreeGroup.of (σ^[i.1] k)).prod) }
      (∀ k, sp (sp k) = k) ∧ (∀ k, sp k ≠ k) ∧ (∀ k, sp (anti k) = anti (sp k)) ∧
      (((∃! e : Fin E, sp ⟨e.1, by omega⟩ = anti ⟨e.1, by omega⟩) ∧
          ∀ k n, σ^[n] k ≠ anti k) ∨
        ((∀ k, sp k ≠ anti k) ∧ ∃ k₀, (∃ n, σ^[n] k₀ = anti k₀) ∧
          ∀ k, (∃ n, σ^[n] k = anti k) → ∃ m, σ^[m] k₀ = k)) ∧
      Nonempty (Γ ≃* PresentedGroup rels)

theorem main : H1 → H2 → OMA.R_mo_442186_c2_R1_H2_R1.H2 := by
  intro h1 h2 p hp hmod e O he hO hord htf
  obtain ⟨Γ, ⟨e1⟩, hsu, hw2, htfΓ, hdisc, hcocomp, hfix⟩ := h1 p hp hmod e O he hO hord htf
  obtain ⟨E, hE, sp, hsp1, hsp2, hsp3, hfv, ⟨e2⟩⟩ := h2 Γ hsu hw2 htfΓ hdisc hcocomp hfix
  exact ⟨E, hE, sp, hsp1, hsp2, hsp3, hfv, ⟨e1.trans e2⟩⟩

end OMA.R_mo_442186_c2_R1_H2_R1_H2_R2
