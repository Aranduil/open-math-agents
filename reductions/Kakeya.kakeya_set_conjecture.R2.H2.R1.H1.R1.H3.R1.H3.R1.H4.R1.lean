import OMAReductions.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/- 由 OpenAI 的 openai/math (0364b3e), Apache-2.0 修改，合并依赖并适配此处的 Mathlib。 -/
open Matrix
open scoped BoundedContinuousFunction
open Filter OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1 OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1
open scoped Topology ContDiff ComplexOrder ENNReal
open OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1
namespace OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 3600000 in
theorem chartConstant (m : ℕ) {P V ι : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : EuclideanSpace ℝ (Fin m × Fin 4) ≃L[ℝ] P × V) (b : Module.Basis ι ℝ P)
    (r B F : EuclideanSpace ℝ (Fin m × Fin 4) → ℝ) (α : ℝ)
    (g : EuclideanSpace ℝ (Fin m × Fin 4) → EuclideanSpace ℝ (Fin m × Fin 4))
    (A : Set (EuclideanSpace ℝ (Fin m × Fin 4))) :
  let E := EuclideanSpace ℝ (Fin m × Fin 4)
  let G := E →L[ℝ] ℝ
  letI : NormedAddCommGroup G := inferInstanceAs (NormedAddCommGroup (E →L[ℝ] ℝ))
  letI : NormedSpace ℝ G := inferInstanceAs (NormedSpace ℝ (E →L[ℝ] ℝ))
  let J := E →L[ℝ] G
  letI : NormedAddCommGroup J := inferInstanceAs (NormedAddCommGroup (E →L[ℝ] G))
  letI : NormedSpace ℝ J := inferInstanceAs (NormedSpace ℝ (E →L[ℝ] G))
  let J3 := E →L[ℝ] J
  letI : NormedAddCommGroup J3 := inferInstanceAs (NormedAddCommGroup (E →L[ℝ] J))
  letI : NormedSpace ℝ J3 := inferInstanceAs (NormedSpace ℝ (E →L[ℝ] J))
  let J4 := E →L[ℝ] J3
  letI : NormedAddCommGroup J4 := inferInstanceAs (NormedAddCommGroup (E →L[ℝ] J3))
  letI : NormedSpace ℝ J4 := inferInstanceAs (NormedSpace ℝ (E →L[ℝ] J3))
  let H := (quaternionSymbol m).exists.choose
  let D := (pfaffianVariation m).exists.choose
  let M := fun (f : E → ℝ) x => (H (fderiv ℝ (fderiv ℝ f) x)).1
  let d := fun (f : E → ℝ) x => (D.1 (H (fderiv ℝ (fderiv ℝ f) x)).2).re
  let ρ := fun (t : ℝ) (x : E) => (1-t)*d (B+r) x + t*F x
  let T := fun f : E → ℝ => ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    f (L.symm ((L x).1 + (l:P),(L x).2)) = f x
  let S := fun (t : ℝ) (u : E → ℝ) => ContDiff ℝ 4 u ∧ T u ∧ (∀ x, r x = 0 → u x = 0) ∧
    (∀ x, r x < 0 → (M (B+u) x).PosDef) ∧ (∀ x, r x < 0 → d (B+u) x = ρ t x)
  let admissible := ∃ (l : ℕ) (e : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] E) (k : Fin l)
    (Q : E → E) (U : Set E) (Y : Fin l → E → E),
    ContDiff ℝ 4 g ∧ ContDiff ℝ 3 Q ∧ IsOpen U ∧ Convex ℝ U ∧ IsCompact (closure U) ∧
    (∀ x ∈ closure U, ∀ y ∈ closure U, ‖x-y‖ ≤ 1) ∧
    Set.MapsTo g (closure U) {x | r x ≤ 0} ∧ Set.MapsTo g U {x | r x < 0} ∧
    IsCompact A ∧ Convex ℝ A ∧ A ⊆ closure U ∧
    (∀ z ∈ A, (fun w => Q (g w)) =ᶠ[𝓝 z] id) ∧
    (∀ i, ContDiff ℝ 4 (Y i)) ∧ (∀ i (x : E) (a : Submodule.span ℤ (Set.range b)),
      Y i (L.symm ((L x).1 + (a:P),(L x).2)) = Y i x) ∧
    (∀ i, i ≠ k → ∀ x, r x = 0 → fderiv ℝ r x (Y i x) = 0) ∧
    ∀ i z, z ∈ A → Y i =ᶠ[𝓝 (g z)] fun y => fderiv ℝ g (Q y) (e (EuclideanSpace.single i 1))
  let X := ↥A
  let Z := {p : X × X // p.1 ≠ p.2}
  let estimate := fun C : ℝ => admissible → 0 < C ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ u, S t u →
    ∃ (a : X →ᵇ J4) (b : Z →ᵇ J4),
      (∀ z : Z, dist z.val.1 z.val.2 ^ (α/2) • b z = a z.val.1 - a z.val.2) ∧
      (∀ x : X, a x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ g)))) x) ∧
      max (@Norm.norm _ (BoundedContinuousFunction.instNorm (α := X) (β := J4)) a)
        (@Norm.norm _ (BoundedContinuousFunction.instNorm (α := Z) (β := J4)) b) ≤ C
  ∃! c : ℝ≥0∞, ∀ d : ℝ≥0∞, c < d ↔ ∃ C : ℝ, ENNReal.ofReal C < d ∧ estimate C := by
  exact OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1.bestConstant _

def H1 : Prop :=
  ∀ m: ℕ, 1 ≤ m →
  let E := EuclideanSpace ℝ (Fin m × Fin 4)
  let H := (quaternionSymbol m).exists.choose
  let D := (pfaffianVariation m).exists.choose
  let M := fun (f: E → ℝ) x => (H (fderiv ℝ (fderiv ℝ f) x)).1
  let d := fun (f: E → ℝ) x => (D.1 (H (fderiv ℝ (fderiv ℝ f) x)).2).re
  ∀ {P V ι: Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] [Fintype ι]
    (L: E ≃L[ℝ] P × V) (b: Module.Basis ι ℝ P),
  let T := fun f: E → ℝ => ∀ (x: E) (l: Submodule.span ℤ (Set.range b)),
    f (L.symm ((L x).1 + (l:P),(L x).2)) = f x
  ∀ {K: Set V}, IsCompact K → ∀ {r: E → ℝ}, ContDiff ℝ ∞ r → T r →
    (∀ x, r x ≤ 0 → (L x).2 ∈ K) → (∀ x, r x = 0 → fderiv ℝ r x ≠ 0) →
    (∀ x, r x ≤ 0 → (M r x).PosDef) →
  Nonempty {x // r x ≤ 0} →
  ∀ B F: E → ℝ, ContDiff ℝ ∞ B → ContDiff ℝ ∞ F → T B → T F →
    (∀ x, r x ≤ 0 → (M B x).PosSemidef) →
    (∀ x, r x ≤ 0 → d B x = 0) →
    (∀ x, r x ≤ 0 → 0 < F x) → ∀ α: ℝ, 0 < α → α < 1 → (priorConstant m L b r B F α).exists.choose < ⊤ →
  (thirdConstant m L b r B F α).exists.choose < ⊤ →
  (let per := fun (U: E → E) => ∀ (x: E) (l: Submodule.span ℤ (Set.range b)),
    U (L.symm ((L x).1 + (l:P),(L x).2)) = U x
  ∀ U W: E → E, ContDiff ℝ 4 U → ContDiff ℝ 4 W → per U → per W →
    (forcingConstant m L b r B F α U W).exists.choose < ⊤) →
  (let per := fun (U: E → E) => ∀ (x: E) (l: Submodule.span ℤ (Set.range b)),
    U (L.symm ((L x).1 + (l:P),(L x).2)) = U x
  ∀ U W: E → E, ContDiff ℝ 4 U → ContDiff ℝ 4 W → per U → per W →
    (∀ x, r x = 0 → fderiv ℝ r x (U x) = 0) →
    (∀ x, r x = 0 → fderiv ℝ r x (W x) = 0) →
    (tangentConstant m L b r B F α U W).exists.choose < ⊤) →
  ∀ (g : E → E) (A : Set E), (chartConstant m L b r B F α g A).exists.choose < ⊤

def H2 : Prop :=
  ∀ m: ℕ, 1 ≤ m →
  let E := EuclideanSpace ℝ (Fin m × Fin 4)
  let H := (quaternionSymbol m).exists.choose
  let D := (pfaffianVariation m).exists.choose
  let M := fun (f: E → ℝ) x => (H (fderiv ℝ (fderiv ℝ f) x)).1
  let d := fun (f: E → ℝ) x => (D.1 (H (fderiv ℝ (fderiv ℝ f) x)).2).re
  ∀ {P V ι: Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] [Fintype ι]
    (L: E ≃L[ℝ] P × V) (b: Module.Basis ι ℝ P),
  let T := fun f: E → ℝ => ∀ (x: E) (l: Submodule.span ℤ (Set.range b)),
    f (L.symm ((L x).1 + (l:P),(L x).2)) = f x
  ∀ {K: Set V}, IsCompact K → ∀ {r: E → ℝ}, ContDiff ℝ ∞ r → T r →
    (∀ x, r x ≤ 0 → (L x).2 ∈ K) → (∀ x, r x = 0 → fderiv ℝ r x ≠ 0) →
    (∀ x, r x ≤ 0 → (M r x).PosDef) →
  Nonempty {x // r x ≤ 0} →
  ∀ B F: E → ℝ, ContDiff ℝ ∞ B → ContDiff ℝ ∞ F → T B → T F →
    (∀ x, r x ≤ 0 → (M B x).PosSemidef) →
    (∀ x, r x ≤ 0 → d B x = 0) →
    (∀ x, r x ≤ 0 → 0 < F x) → ∀ α: ℝ, 0 < α → α < 1 → (priorConstant m L b r B F α).exists.choose < ⊤ →
  (thirdConstant m L b r B F α).exists.choose < ⊤ →
  (let per := fun (U: E → E) => ∀ (x: E) (l: Submodule.span ℤ (Set.range b)),
    U (L.symm ((L x).1 + (l:P),(L x).2)) = U x
  ∀ U W: E → E, ContDiff ℝ 4 U → ContDiff ℝ 4 W → per U → per W →
    (∀ x, r x = 0 → fderiv ℝ r x (U x) = 0) →
    (∀ x, r x = 0 → fderiv ℝ r x (W x) = 0) →
    (tangentConstant m L b r B F α U W).exists.choose < ⊤) →
  (∀ (g : E → E) (A : Set E), (chartConstant m L b r B F α g A).exists.choose < ⊤) →
  (fourthConstant m L b r B F α).exists.choose < ⊤

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro a b m hm
  dsimp only
  intro P V ι _ _ _ _ _ _ _ L e K hK r hr hp hb hg hpos hx B F hB hF hBp hFp hbase hdet hFpos α ha ha' hprior hthird hf ht
  exact b m hm L e hK hr hp hb hg hpos hx B F hB hF hBp hFp hbase hdet hFpos α ha ha' hprior hthird ht
    (a m hm L e hK hr hp hb hg hpos hx B F hB hF hBp hFp hbase hdet hFpos α ha ha' hprior hthird hf ht)
end OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
