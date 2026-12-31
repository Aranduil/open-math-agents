import OMAReductions.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1
import Mathlib

/- 由 OpenAI 的 openai/math (0364b3e), Apache-2.0 修改，合并依赖并适配此处的 Mathlib。 -/
open Filter
open scoped Topology ContDiff ComplexOrder BoundedContinuousFunction ENNReal
open OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1
namespace OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1500000 in
theorem priorConstant (m : ℕ) {P V ι : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : EuclideanSpace ℝ (Fin m × Fin 4) ≃L[ℝ] P × V) (b : Module.Basis ι ℝ P)
    (r B F : EuclideanSpace ℝ (Fin m × Fin 4) → ℝ) (α : ℝ) :
  let E := EuclideanSpace ℝ (Fin m × Fin 4)
  let G := E →L[ℝ] ℝ
  let J := E →L[ℝ] G
  let H := (quaternionSymbol m).exists.choose
  let D := (pfaffianVariation m).exists.choose
  let M := fun (f : E → ℝ) x => (H (fderiv ℝ (fderiv ℝ f) x)).1
  let d := fun (f : E → ℝ) x => (D.1 (H (fderiv ℝ (fderiv ℝ f) x)).2).re
  let ρ := fun (t : ℝ) (x : E) => (1-t)*d (B+r) x + t*F x
  let T := fun f : E → ℝ => ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    f (L.symm ((L x).1 + (l:P),(L x).2)) = f x
  let X := {x // r x ≤ 0}
  let Z := {p : X × X // p.1 ≠ p.2}
  let e := fun {F : Type} [Zero F] (g : X → F) (x : E) =>
    @dite F (r x ≤ 0) (Classical.propDecidable _) (fun h => g ⟨x,h⟩) (fun _ => 0)
  let S := fun (t : ℝ) (u : E → ℝ) => ContDiff ℝ 4 u ∧ T u ∧ (∀ x, r x = 0 → u x = 0) ∧
    (∀ x, r x < 0 → (M (B+u) x).PosDef) ∧ (∀ x, r x < 0 → d (B+u) x = ρ t x)
  let A := fun (f : E → ℝ) x (v : E) =>
    (D.2 (H (fderiv ℝ (fderiv ℝ f) x)).2
      (H ((innerSL ℝ).comp (InnerProductSpace.rankOne ℝ v v))).2).re
  let estimate := fun C : ℝ => 0 < C ∧ ∃ l h k : ℝ, 0 < l ∧ 0 ≤ h ∧ 0 ≤ k ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x, r x ≤ 0 → ‖fderiv ℝ (ρ t) x‖ ≤ k) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (ρ t) x - fderiv ℝ (ρ t) y‖ ≤ k * dist x y ^ α) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ u, S t u →
    (∀ x, r x < 0 → ∀ v, l*‖v‖^2 ≤ A (B+u) x v ∧ A (B+u) x v ≤ h*‖v‖^2) ∧
    ∃ (a : X →ᵇ ℝ) (b : X →ᵇ G) (c : X →ᵇ J) (p : Z →ᵇ J),
    max ‖a‖ (max ‖b‖ (max (@Norm.norm _ (BoundedContinuousFunction.instNorm (α := X) (β := J)) c)
      (@Norm.norm _ (BoundedContinuousFunction.instNorm (α := Z) (β := J)) p))) ≤ C ∧
    (∀ z : Z, dist z.val.1 z.val.2 ^ α • p z = c z.val.1 - c z.val.2) ∧
    (∀ x : X, r x < 0 → HasFDerivAt (e a) (b x) x.val ∧ HasFDerivAt (e b) (c x) x.val) ∧
    (∀ x : X, a x = (B+u) x) ∧ (∀ x : X, b x = fderiv ℝ (B+u) x) ∧
    ∀ x : X, c x = fderiv ℝ (fderiv ℝ (B+u)) x
  ∃! c : ℝ≥0∞, ∀ d : ℝ≥0∞, c < d ↔ ∃ C : ℝ, ENNReal.ofReal C < d ∧ estimate C := by
  exact OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1.bestConstant _

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1500000 in
theorem fourthConstant (m : ℕ) {P V ι : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : EuclideanSpace ℝ (Fin m × Fin 4) ≃L[ℝ] P × V) (b : Module.Basis ι ℝ P)
    (r B F : EuclideanSpace ℝ (Fin m × Fin 4) → ℝ) (α : ℝ) :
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
  let X := {x // r x ≤ 0}
  let Z := {p : X × X // p.1 ≠ p.2}
  let e := fun {F : Type} [Zero F] (g : X → F) (x : E) =>
    @dite F (r x ≤ 0) (Classical.propDecidable _) (fun h => g ⟨x,h⟩) (fun _ => 0)
  let S := fun (t : ℝ) (u : E → ℝ) => ContDiff ℝ 4 u ∧ T u ∧ (∀ x, r x = 0 → u x = 0) ∧
    (∀ x, r x < 0 → (M (B+u) x).PosDef) ∧ (∀ x, r x < 0 → d (B+u) x = ρ t x)
  let estimate := fun C : ℝ => 0 < C ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ u, S t u →
    ∃ (a : X →ᵇ J4) (b : Z →ᵇ J4),
      (∀ z : Z, dist z.val.1 z.val.2 ^ (α/2) • b z = a z.val.1 - a z.val.2) ∧
      (∀ x : X, a x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (B+u)))) x) ∧
      max (@Norm.norm _ (BoundedContinuousFunction.instNorm (α := X) (β := J4)) a)
        (@Norm.norm _ (BoundedContinuousFunction.instNorm (α := Z) (β := J4)) b) ≤ C
  ∃! c : ℝ≥0∞, ∀ d : ℝ≥0∞, c < d ↔ ∃ C : ℝ, ENNReal.ofReal C < d ∧ estimate C := by
  exact OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1.bestConstant _

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1500000 in
theorem thirdConstant (m : ℕ) {P V ι : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : EuclideanSpace ℝ (Fin m × Fin 4) ≃L[ℝ] P × V) (b : Module.Basis ι ℝ P)
    (r B F : EuclideanSpace ℝ (Fin m × Fin 4) → ℝ) (α : ℝ) :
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
  let H := (quaternionSymbol m).exists.choose
  let D := (pfaffianVariation m).exists.choose
  let M := fun (f : E → ℝ) x => (H (fderiv ℝ (fderiv ℝ f) x)).1
  let d := fun (f : E → ℝ) x => (D.1 (H (fderiv ℝ (fderiv ℝ f) x)).2).re
  let ρ := fun (t : ℝ) (x : E) => (1-t)*d (B+r) x + t*F x
  let T := fun f : E → ℝ => ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    f (L.symm ((L x).1 + (l:P),(L x).2)) = f x
  let X := {x // r x ≤ 0}
  let Z := {p : X × X // p.1 ≠ p.2}
  let e := fun {F : Type} [Zero F] (g : X → F) (x : E) =>
    @dite F (r x ≤ 0) (Classical.propDecidable _) (fun h => g ⟨x,h⟩) (fun _ => 0)
  let S := fun (t : ℝ) (u : E → ℝ) => ContDiff ℝ 4 u ∧ T u ∧ (∀ x, r x = 0 → u x = 0) ∧
    (∀ x, r x < 0 → (M (B+u) x).PosDef) ∧ (∀ x, r x < 0 → d (B+u) x = ρ t x)
  let estimate := fun C : ℝ => 0 < C ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ u, S t u →
    (∀ x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (B+u))) x‖ ≤ C) ∧
    ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (B+u))) x - fderiv ℝ (fderiv ℝ (fderiv ℝ (B+u))) y‖ ≤ C * dist x y ^ α
  ∃! c : ℝ≥0∞, ∀ d : ℝ≥0∞, c < d ↔ ∃ C : ℝ, ENNReal.ofReal C < d ∧ estimate C := by
  exact OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1.bestConstant _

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
  ∀ B F : E → ℝ, ContDiff ℝ ∞ B → ContDiff ℝ ∞ F → T B → T F →
    (∀ x, r x ≤ 0 → (M B x).PosSemidef) →
    (∀ x, r x ≤ 0 → d B x = 0) →
    (∀ x, r x ≤ 0 → 0 < F x) → ∃ α : ℝ, 0 < α ∧ α < 1 ∧ (priorConstant m L b r B F α).exists.choose < ⊤

def H2 : Prop :=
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
  ∀ B F : E → ℝ, ContDiff ℝ ∞ B → ContDiff ℝ ∞ F → T B → T F →
    (∀ x, r x ≤ 0 → (M B x).PosSemidef) →
    (∀ x, r x ≤ 0 → d B x = 0) →
    (∀ x, r x ≤ 0 → 0 < F x) → ∀ α : ℝ, 0 < α → α < 1 → (priorConstant m L b r B F α).exists.choose < ⊤ →
  (thirdConstant m L b r B F α).exists.choose < ⊤

def H3 : Prop :=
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
  ∀ B F : E → ℝ, ContDiff ℝ ∞ B → ContDiff ℝ ∞ F → T B → T F →
    (∀ x, r x ≤ 0 → (M B x).PosSemidef) →
    (∀ x, r x ≤ 0 → d B x = 0) →
    (∀ x, r x ≤ 0 → 0 < F x) → ∀ α : ℝ, 0 < α → α < 1 → (priorConstant m L b r B F α).exists.choose < ⊤ →
  (thirdConstant m L b r B F α).exists.choose < ⊤ →
  (fourthConstant m L b r B F α).exists.choose < ⊤

def H4 : Prop :=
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
  (∀ B F G : E → ℝ, ContDiff ℝ ∞ B → ContDiff ℝ ∞ F → ContDiff ℝ ∞ G → T B → T F → T G →
    (∀ x, r x ≤ 0 → 0 < F x) → (∀ x, r x ≤ 0 → 0 < G x) →
  let S := fun t : ℝ => ∃ u : E → ℝ, ContDiff ℝ 4 u ∧ T u ∧ (∀ x, r x = 0 → u x = 0) ∧
    (∀ x, r x < 0 → (M (B+u) x).PosDef) ∧
    (∀ x, r x < 0 → d (B+u) x = (1-t)*F x+t*G x)
  ∀ t ∈ Set.Icc (0:ℝ) 1, S t → ∀ᶠ y in 𝓝 t, y ∈ Set.Icc (0:ℝ) 1 → S y) →
  ∀ B F : E → ℝ, ContDiff ℝ ∞ B → ContDiff ℝ ∞ F → T B → T F →
    (∀ x, r x ≤ 0 → (M B x).PosSemidef) →
    (∀ x, r x ≤ 0 → d B x = 0) →
    (∀ x, r x ≤ 0 → 0 < F x) → ∀ α : ℝ, 0 < α → α < 1 → (priorConstant m L b r B F α).exists.choose < ⊤ →
  (thirdConstant m L b r B F α).exists.choose < ⊤ →
  (fourthConstant m L b r B F α).exists.choose < ⊤ →
  ∃ u : E → ℝ, ContDiff ℝ 4 u ∧ T u ∧
    (∀ x, r x = 0 → u x = B x) ∧ (∀ x, r x ≤ 0 → (M u x).PosDef) ∧
    ∀ x, r x ≤ 0 → d u x = F x

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1.H3 := by
  intro a b c d m hm
  dsimp only
  intro P V ι _ _ _ _ _ _ _ L e K hK r hr hp hb hg hpos hx hl ho B F hB hF hBp hFp hbase hdet hFpos
  obtain ⟨α,ha,ha',hprior⟩ := a m hm L e hK hr hp hb hg hpos hx B F hB hF hBp hFp hbase hdet hFpos
  have ht := b m hm L e hK hr hp hb hg hpos hx B F hB hF hBp hFp hbase hdet hFpos α ha ha' hprior
  exact d m hm L e hK hr hp hb hg hpos hx ho B F hB hF hBp hFp hbase hdet hFpos α ha ha' hprior ht
    (c m hm L e hK hr hp hb hg hpos hx hl B F hB hF hBp hFp hbase hdet hFpos α ha ha' hprior ht)
end OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1
