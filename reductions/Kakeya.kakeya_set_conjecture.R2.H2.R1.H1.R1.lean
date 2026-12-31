import OMAReductions.R_Kakeya_kakeya_set_conjecture_R2_H2_R1
import Mathlib

/- 由 OpenAI 的 openai/math (0364b3e), Apache-2.0 修改，合并依赖并适配此处的 Mathlib。 -/
open Filter
open scoped Topology
namespace OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1

open Matrix
open scoped ContDiff ComplexOrder BoundedContinuousFunction
/- 四元数 Hessian 的复矩阵与斜对称表示都保持加法。 -/
theorem quaternionSymbol (m : ℕ) :
    let E := EuclideanSpace ℝ (Fin m × Fin 4)
    let J := E →L[ℝ] E →L[ℝ] ℝ
    let i := Fin m × Fin 2
    let M := Matrix i i ℂ
    let q : Fin 4 → Quaternion ℝ := ![1,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]
    let e := fun a : Fin m × Fin 4 => EuclideanSpace.single a (1:ℝ)
    let H := fun (A : J) (a b : Fin m) => ∑ j, ∑ k,
      A (e (a,j)) (e (b,k)) • (q j * star (q k))
    let Q := fun p : Quaternion ℝ =>
      (!![⟨p.re,p.imI⟩,⟨p.imJ,p.imK⟩;⟨-p.imJ,p.imK⟩,⟨p.re,-p.imI⟩] : Matrix (Fin 2) (Fin 2) ℂ)
    let B := fun A => ((fun a b : i => Q (H A a.1 b.1) a.2 b.2 : M),
      (fun a b : i => (Q (H A a.1 b.1) * (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) ℂ)) a.2 b.2 : M))
    ∃! L : J → M × M, L = B ∧ ∀ x y, L (x + y) = L x + L y := by
  intro E J i M q e H Q B
  refine ⟨B, ⟨rfl, ?_⟩, fun _ h => h.1⟩
  intro x y
  have hadd (a b : Fin m) : H (x+y) a b = H x a b + H y a b := by
    simp only [H, ContinuousLinearMap.add_apply, add_smul, Finset.sum_add_distrib]
  have hQ (p r : Quaternion ℝ) : Q (p + r) = Q p + Q r := by
    ext a b
    fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp [Q] <;> ring
  apply Prod.ext
  · funext a b
    simp only [B, hadd, hQ, Matrix.add_apply] <;> rfl
  · funext a b
    simp only [B, hadd, hQ, Matrix.add_mul, Matrix.add_apply] <;> rfl

/- Pfaffian 的一阶变分和沿矩阵值曲线的求导法则。 -/
theorem pfaffianVariation (m : ℕ) :
    let i := Fin m × Fin 2
    let M := Matrix i i ℂ
    let p := fun A : M =>
      (2^m*(m.factorial:ℂ))⁻¹ * ∑ σ : Equiv.Perm i, ((Equiv.Perm.sign σ:ℤ):ℂ) *
        ∏ j : Fin m, A (σ (j,0)) (σ (j,1))
    let d := fun A B : M =>
      (2^m*(m.factorial:ℂ))⁻¹ * ∑ σ : Equiv.Perm i, ((Equiv.Perm.sign σ:ℤ):ℂ) *
        ∑ j : Fin m, (∏ k ∈ Finset.univ.erase j, A (σ (k,0)) (σ (k,1))) *
          B (σ (j,0)) (σ (j,1))
    ∃! P : (M → ℂ) × (M → M → ℂ), P = (p,d) ∧
      ∀ (A : ℝ → M) (B : M) (t : ℝ),
        (∀ j k, HasDerivAt (fun s => A s j k) (B j k) t) →
        HasDerivAt (fun s => P.1 (A s)) (P.2 (A t) B) t := by
  intro i M p d
  refine ⟨(p,d), ⟨rfl, ?_⟩, fun _ h => h.1⟩
  intro A B t h
  dsimp only [p,d]
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  simpa only [smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun j _ => h (σ (j,0)) (σ (j,1))))

open scoped ENNReal
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1500000 in
theorem linearConstant (m : ℕ) {P V ι : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : EuclideanSpace ℝ (Fin m × Fin 4) ≃L[ℝ] P × V) (b : Module.Basis ι ℝ P)
    (r ψ : EuclideanSpace ℝ (Fin m × Fin 4) → ℝ) (α : ℝ) :
  let E := EuclideanSpace ℝ (Fin m × Fin 4)
  let G := E →L[ℝ] ℝ
  let J := E →L[ℝ] G
  let H := (quaternionSymbol m).exists.choose
  let D := (pfaffianVariation m).exists.choose
  let T := fun f : E → ℝ => ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    f (L.symm ((L x).1 + (l:P),(L x).2)) = f x
  let X := {x // r x ≤ 0}
  let Z := {p : X × X // p.1 ≠ p.2}
  let e := fun {F : Type} [Zero F] (g : X → F) (x : E) =>
    @dite F (r x ≤ 0) (Classical.propDecidable _) (fun h => g ⟨x,h⟩) (fun _ => 0)
  let estimate := fun C : ℝ =>
    0 < C ∧ ∀ (f : X →ᵇ ℝ) (g : Z →ᵇ ℝ), T (e f) →
    (∀ z : Z, dist z.val.1 z.val.2 ^ α • g z = f z.val.1 - f z.val.2) →
    ∃ (v : X →ᵇ ℝ) (w : X →ᵇ G) (u : X →ᵇ J) (d : Z →ᵇ J),
    max ‖v‖ (max ‖w‖ (max (@Norm.norm _ (BoundedContinuousFunction.instNorm (α := X) (β := J)) u) (@Norm.norm _ (BoundedContinuousFunction.instNorm (α := Z) (β := J)) d))) ≤ C * max ‖f‖ ‖g‖ ∧ T (e v) ∧ (∀ x : X, ¬ r x < 0 → v x = 0) ∧
    (∀ z : Z, dist z.val.1 z.val.2 ^ α • d z = u z.val.1 - u z.val.2) ∧
    (∀ x : X, r x < 0 → HasFDerivAt (e v) (w x) x.val ∧ HasFDerivAt (e w) (u x) x.val) ∧
    ∀ x : X, (D.2 (H (fderiv ℝ (fderiv ℝ ψ) x)).2 (H (u x)).2).re = f x
  ∃! c : ℝ≥0∞, ∀ d : ℝ≥0∞, c < d ↔ ∃ C : ℝ, ENNReal.ofReal C < d ∧ estimate C := by
  exact OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1.bestConstant _

open MeasureTheory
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
  ∀ α : ℝ, 0 < α → α < 1 → ∀ ψ : E → ℝ, ContDiff ℝ 3 ψ → T ψ →
    (∀ x, r x ≤ 0 → (M ψ x).PosDef) → (linearConstant m L b r ψ α).exists.choose < ⊤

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
  (∀ α : ℝ, 0 < α → α < 1 → ∀ ψ : E → ℝ, ContDiff ℝ 3 ψ → T ψ →
    (∀ x, r x ≤ 0 → (M ψ x).PosDef) → (linearConstant m L b r ψ α).exists.choose < ⊤) →
  ∀ B F G : E → ℝ, ContDiff ℝ ∞ B → ContDiff ℝ ∞ F → ContDiff ℝ ∞ G → T B → T F → T G →
    (∀ x, r x ≤ 0 → 0 < F x) → (∀ x, r x ≤ 0 → 0 < G x) →
  let S := fun t : ℝ => ∃ u : E → ℝ, ContDiff ℝ 4 u ∧ T u ∧ (∀ x, r x = 0 → u x = 0) ∧
    (∀ x, r x < 0 → (M (B+u) x).PosDef) ∧
    (∀ x, r x < 0 → d (B+u) x = (1-t)*F x+t*G x)
  ∀ t ∈ Set.Icc (0:ℝ) 1, S t → ∀ᶠ y in 𝓝 t, y ∈ Set.Icc (0:ℝ) 1 → S y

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
  (∀ B F G : E → ℝ, ContDiff ℝ ∞ B → ContDiff ℝ ∞ F → ContDiff ℝ ∞ G → T B → T F → T G →
    (∀ x, r x ≤ 0 → 0 < F x) → (∀ x, r x ≤ 0 → 0 < G x) →
  let S := fun t : ℝ => ∃ u : E → ℝ, ContDiff ℝ 4 u ∧ T u ∧ (∀ x, r x = 0 → u x = 0) ∧
    (∀ x, r x < 0 → (M (B+u) x).PosDef) ∧
    (∀ x, r x < 0 → d (B+u) x = (1-t)*F x+t*G x)
  ∀ t ∈ Set.Icc (0:ℝ) 1, S t → ∀ᶠ y in 𝓝 t, y ∈ Set.Icc (0:ℝ) 1 → S y) →
  ∀ B F : E → ℝ, ContDiff ℝ ∞ B → ContDiff ℝ ∞ F → T B → T F →
    (∀ x, r x ≤ 0 → (M B x).PosSemidef) →
    (∀ x, r x ≤ 0 → d B x = 0) →
    (∀ x, r x ≤ 0 → 0 < F x) → ∃ u : E → ℝ, ContDiff ℝ 4 u ∧ T u ∧
    (∀ x, r x = 0 → u x = B x) ∧ (∀ x, r x ≤ 0 → (M u x).PosDef) ∧
    ∀ x, r x ≤ 0 → d u x = F x

def H4 : Prop :=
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
    (∀ x, r x ≤ 0 → 0 < F x) → ∃ u : E → ℝ, ContDiff ℝ 4 u ∧ T u ∧
    (∀ x, r x = 0 → u x = B x) ∧ (∀ x, r x ≤ 0 → (M u x).PosDef) ∧
    ∀ x, r x ≤ 0 → d u x = F x)) →
  ∀ n : ℕ,
  let V := EuclideanSpace ℝ (Option (Fin (n+1)))
  let s := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv (n+1)).symm).symm
  let k := fun y : V => (y none + ‖y‖)/Real.sqrt 2
  let v := fun y : V => (k y)⁻¹ • (WithLp.toLp 2 (fun i => (y (some i) : ℂ)) : EuclideanSpace ℂ (Fin (n+1)))
  ∀ {K : Set V}, IsCompact K → (∀ y ∈ K, 0 < k y) → (∀ y ∈ K, ‖v y‖ ≤ 1/40) →
  ∀ {A : ℝ}, 0 ≤ A → (OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1.sectorConstant n K A).exists.choose < ⊤

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1.H1 := by
  intro a b c d
  have hs := d (by
    intro m hm
    dsimp only
    intro P V ι _ _ _ _ _ _ _ L e K hK r hr hp hb hg hpos hx
    have hlin := a m hm L e hK hr hp hb hg hpos hx
    exact ⟨hlin, c m hm L e hK hr hp hb hg hpos hx hlin
      (b m hm L e hK hr hp hb hg hpos hx hlin)⟩)
  exact hs

end OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1
