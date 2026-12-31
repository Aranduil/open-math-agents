import OMAReductions.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H4_R1
import Mathlib

/- 由 OpenAI 的 openai/math (0364b3e), Apache-2.0 修改，合并依赖并适配此处的 Mathlib。 -/
open OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1
open OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H4_R1
namespace OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H4_R1_H1_R1
open Set Filter Matrix MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder MatrixOrder Quaternion ENNReal
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
  let E := EuclideanSpace ℝ (Fin m × Fin 4)
  let H := (quaternionSymbol m).exists.choose
  let D := (pfaffianVariation m).exists.choose
  let M := fun (f : E → ℝ) x => (H (fderiv ℝ (fderiv ℝ f) x)).1
  let d := fun (f : E → ℝ) x => (D.1 (H (fderiv ℝ (fderiv ℝ f) x)).2).re
  ∀ {P V ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] [Fintype ι]
    (L : E ≃L[ℝ] P × V) (b : Module.Basis ι ℝ P),
  let T := fun f : E → ℝ => ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    f (L.symm ((L x).1 + (l:P),(L x).2)) = f x
  ∀ {K : Set V}, IsCompact K → ∀ {r : E → ℝ}, ContDiff ℝ ∞ r → T r →
    (∀ x, r x ≤ 0 → (L x).2 ∈ K) → (∀ x, r x = 0 → fderiv ℝ r x ≠ 0) →
    (∀ x, r x ≤ 0 → (M r x).PosDef) →
  Nonempty {x // r x ≤ 0} →
  (∀ α : ℝ, 0 < α → α < 1 → ∀ ψ : E → ℝ, ContDiff ℝ 3 ψ → T ψ →
    (∀ x, r x ≤ 0 → (M ψ x).PosDef) → (linearConstant m L b r ψ α).exists.choose < ⊤) →
  (∀ B F : E → ℝ, ContDiff ℝ ∞ B → ContDiff ℝ ∞ F → T B → T F →
    (∀ x, r x ≤ 0 → (M B x).PosSemidef) →
    (∀ x, r x ≤ 0 → d B x = 0) →
    (∀ x, r x ≤ 0 → 0 < F x) → ∃ u : E → ℝ, ContDiff ℝ 4 u ∧ T u ∧
    (∀ x, r x = 0 → u x = B x) ∧ (∀ x, r x ≤ 0 → (M u x).PosDef) ∧
    ∀ x, r x ≤ 0 → d u x = F x) →
  ∀ B F : E → ℝ, ContDiff ℝ ∞ B → ContDiff ℝ ∞ F → T B → T F →
    (∀ x, r x ≤ 0 → (M B x).PosSemidef) →
    (∀ x, r x ≤ 0 → d B x = 0) →
    (∀ x, r x ≤ 0 → 0 < F x) → ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧ T u ∧
    (∀ x, r x = 0 → u x = B x) ∧ (∀ x, r x ≤ 0 → (M u x).PosDef) ∧
    ∀ x, r x ≤ 0 → d u x = F x

def H2 : Prop :=
  (∀ m : ℕ, 1 ≤ m →
  let E := EuclideanSpace ℝ (Fin m × Fin 4)
  let H := (quaternionSymbol m).exists.choose
  let D := (pfaffianVariation m).exists.choose
  let M := fun (f : E → ℝ) x => (H (fderiv ℝ (fderiv ℝ f) x)).1
  let d := fun (f : E → ℝ) x => (D.1 (H (fderiv ℝ (fderiv ℝ f) x)).2).re
  ∀ {P V ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] [Fintype ι]
    (L : E ≃L[ℝ] P × V) (b : Module.Basis ι ℝ P),
  let T := fun f : E → ℝ => ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    f (L.symm ((L x).1 + (l:P),(L x).2)) = f x
  ∀ {K : Set V}, IsCompact K → ∀ {r : E → ℝ}, ContDiff ℝ ∞ r → T r →
    (∀ x, r x ≤ 0 → (L x).2 ∈ K) → (∀ x, r x = 0 → fderiv ℝ r x ≠ 0) →
    (∀ x, r x ≤ 0 → (M r x).PosDef) →
  Nonempty {x // r x ≤ 0} →
  (∀ α : ℝ, 0 < α → α < 1 → ∀ ψ : E → ℝ, ContDiff ℝ 3 ψ → T ψ →
    (∀ x, r x ≤ 0 → (M ψ x).PosDef) → (linearConstant m L b r ψ α).exists.choose < ⊤) ∧
  (∀ B F : E → ℝ, ContDiff ℝ ∞ B → ContDiff ℝ ∞ F → T B → T F →
    (∀ x, r x ≤ 0 → (M B x).PosSemidef) →
    (∀ x, r x ≤ 0 → d B x = 0) →
    (∀ x, r x ≤ 0 → 0 < F x) → ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧ T u ∧
    (∀ x, r x = 0 → u x = B x) ∧ (∀ x, r x ≤ 0 → (M u x).PosDef) ∧
    ∀ x, r x ≤ 0 → d u x = F x)) →
  ∀ {n : ℕ} {ι : Type} [Fintype ι],
  let V := EuclideanSpace ℝ (Option (Fin (n+1)))
  let freq (κ : ℝ) (v : Fin (n+1) → ℝ) : V :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin (n+1)) => ℝ)).symm
    (fun i => Option.casesOn i (κ * (1 - (∑ j, v j * v j) / 2) / Real.sqrt 2)
      (fun j => κ * v j))
  ∀ (R : V ≃L[ℝ] V) (h a : ℝ), 0 < h → 0 < a → a ≤ 1/4 →
  ∀ (κ cR cI : ι → ℝ) (v : ι → Fin (n+1) → ℝ),
  (∀ i j, ∃ l : ℤ, inner ℝ (freq (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l:ℝ)*(2*Real.pi)/100) →
  Set.Ioi 0 ⊆ (physicalParameters R h a κ cR cI v).exists.choose

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H4_R1.H1 := by
  intro a b h
  apply b
  intro m hm
  dsimp only
  intro P V ι _ _ _ _ _ _ _ L e K hK r hr hp hb hg hpos hx
  have hs := h m hm L e hK hr hp hb hg hpos hx
  exact ⟨hs.1,a m hm L e hK hr hp hb hg hpos hx hs.1 hs.2⟩
end OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H4_R1_H1_R1
