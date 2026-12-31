import OMAReductions.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1
import Mathlib

/- 由 OpenAI 的 openai/math (0364b3e), Apache-2.0 修改，合并依赖并适配此处的 Mathlib。 -/
open Matrix
open scoped BoundedContinuousFunction
open Filter OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1 OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1
open scoped Topology ContDiff ComplexOrder ENNReal
namespace OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1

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
  ∀ B F : E → ℝ, ContDiff ℝ ∞ B → ContDiff ℝ ∞ F → T B → T F →
    (∀ x, r x ≤ 0 → (M B x).PosSemidef) →
    (∀ x, r x ≤ 0 → d B x = 0) →
    (∀ x, r x ≤ 0 → 0 < F x) → ∀ α : ℝ, 0 < α → α < 1 → (priorConstant m L b r B F α).exists.choose < ⊤ →
  (thirdConstant m L b r B F α).exists.choose < ⊤ →
  ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ u : E → ℝ,
    ContDiff ℝ 4 u → T u → (∀ x, r x = 0 → u x = 0) →
    (∀ x, r x < 0 → (M (B+u) x).PosDef) →
    (∀ x, r x < 0 → d (B+u) x = (1-t)*d (B+r) x + t*F x) →
    (linearConstant m L b r (B+u) (α/2)).exists.choose < ENNReal.ofReal C

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 4500000 in
theorem forcingConstant (m : ℕ) {P V ι : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : EuclideanSpace ℝ (Fin m × Fin 4) ≃L[ℝ] P × V) (b : Module.Basis ι ℝ P)
    (r B F : EuclideanSpace ℝ (Fin m × Fin 4) → ℝ) (α : ℝ)     (U W : EuclideanSpace ℝ (Fin m × Fin 4) → EuclideanSpace ℝ (Fin m × Fin 4)) :
  let E := EuclideanSpace ℝ (Fin m × Fin 4)
  let G := E →L[ℝ] ℝ
  let J := E →L[ℝ] G
  let H :=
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
    B
  let D :=
    let i := Fin m × Fin 2
    let M := Matrix i i ℂ
    let p := fun A : M =>
      (2^m*(m.factorial:ℂ))⁻¹ * ∑ σ : Equiv.Perm i, ((Equiv.Perm.sign σ:ℤ):ℂ) *
        ∏ j : Fin m, A (σ (j,0)) (σ (j,1))
    let d := fun A B : M =>
      (2^m*(m.factorial:ℂ))⁻¹ * ∑ σ : Equiv.Perm i, ((Equiv.Perm.sign σ:ℤ):ℂ) *
        ∑ j : Fin m, (∏ k ∈ Finset.univ.erase j, A (σ (k,0)) (σ (k,1))) *
          B (σ (j,0)) (σ (j,1))
    (p,d)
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
    (∀ x, r x < 0 → Matrix.PosDef (M (B+u) x)) ∧ (∀ x, r x < 0 → d (B+u) x = ρ t x)
  let I := Fin m × Fin 4
  let q : Fin 4 → Quaternion ℝ := ![1,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]
  let Q := fun p : Quaternion ℝ =>
    (!![⟨p.re,p.imI⟩,⟨p.imJ,p.imK⟩;⟨-p.imJ,p.imK⟩,⟨p.re,-p.imI⟩] : Matrix (Fin 2) (Fin 2) ℂ)
  let skew := fun (A : Matrix (Fin m) (Fin m) (Quaternion ℝ)) =>
    (fun a b : Fin m × Fin 2 => (Q (A a.1 b.1) * (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) ℂ)) a.2 b.2 :
      Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ)
  let A := fun (u : E → ℝ) (x : E) =>
    let Y : Matrix (Fin m) (Fin m) (Quaternion ℝ) := fun i j =>
      let R := fun p : Quaternion ℝ =>
        (D.2 (H (fderiv ℝ (fderiv ℝ u) x)).2 (skew (Matrix.single j i p))).re
      star (show Quaternion ℝ from ⟨R 1,R ⟨0,1,0,0⟩,R ⟨0,0,1,0⟩,R ⟨0,0,0,1⟩⟩)
    let C := (1/2 : ℝ) • (Y + Yᴴ)
    (fun a b : I => (star (q a.2) * C a.1 b.1 * q b.2).re : Matrix I I ℝ)
  let v := fun i : I => EuclideanSpace.single i (1:ℝ)
  let dT := fun (u : E → ℝ) (P : E → E) (x : E) => fderiv ℝ u x (P x)
  let tr := fun (a : E → Matrix I I ℝ) (u : E → ℝ) (x : E) =>
    ∑ i : I, ∑ j : I, a x i j * fderiv ℝ (fderiv ℝ u) x (v i) (v j)
  let c := fun (a : E → Matrix I I ℝ) (u : E → ℝ) (P : E → E) (x : E) =>
    ∑ i : I, ∑ j : I, a x i j * (fderiv ℝ (fderiv ℝ u) x (v i) (fderiv ℝ P x (v j)) +
      fderiv ℝ (fderiv ℝ u) x (v j) (fderiv ℝ P x (v i)) +
      fderiv ℝ u x (fderiv ℝ (fderiv ℝ P) x (v i) (v j)))
  let source := fun (u f : E → ℝ) (P Q : E → E) (x : E) =>
    dT (fun y => dT f P y + c (A u) u P y) Q x +
    (c (A u) (dT u P) Q x - tr (fun y i j => dT (fun z => A u z i j) Q y) (dT u P) x) -
    tr (A u) (dT (dT B P) Q) x
  let estimate := fun C : ℝ => 0 < C ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ u, S t u →
    ∃ (f : X →ᵇ ℝ) (g : Z →ᵇ ℝ), T (e f) ∧
      (∀ z : Z, dist z.val.1 z.val.2 ^ (α/2) • g z = f z.val.1 - f z.val.2) ∧
      (∀ x : X, f x = source (B+u) (ρ t) U W x) ∧ max ‖f‖ ‖g‖ ≤ C
  ∃! c : ℝ≥0∞, ∀ d : ℝ≥0∞, c < d ↔ ∃ C : ℝ, ENNReal.ofReal C < d ∧ estimate C := by
  exact OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1.bestConstant _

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
  (thirdConstant m L b r B F α).exists.choose < ⊤ →
  let per := fun (U : E → E) => ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    U (L.symm ((L x).1 + (l:P),(L x).2)) = U x
  ∀ U W : E → E, ContDiff ℝ 4 U → ContDiff ℝ 4 W → per U → per W →
    (forcingConstant m L b r B F α U W).exists.choose < ⊤

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 2500000 in
theorem tangentConstant (m : ℕ) {P V ι : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : EuclideanSpace ℝ (Fin m × Fin 4) ≃L[ℝ] P × V) (b : Module.Basis ι ℝ P)
    (r B F : EuclideanSpace ℝ (Fin m × Fin 4) → ℝ) (α : ℝ)
    (U W : EuclideanSpace ℝ (Fin m × Fin 4) → EuclideanSpace ℝ (Fin m × Fin 4)) :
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
  let df := fun (u : E → ℝ) (A : E → E) (x : E) => fderiv ℝ u x (A x)
  let estimate := fun C : ℝ => 0 < C ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ u, S t u →
    let y := df (df u U) W
    ∃ (a : X →ᵇ ℝ) (b : X →ᵇ G) (c : X →ᵇ J) (p : Z →ᵇ J),
    max ‖a‖ (max ‖b‖ (max (@Norm.norm _ (BoundedContinuousFunction.instNorm (α := X) (β := J)) c)
      (@Norm.norm _ (BoundedContinuousFunction.instNorm (α := Z) (β := J)) p))) ≤ C ∧
    (∀ z : Z, dist z.val.1 z.val.2 ^ (α/2) • p z = c z.val.1 - c z.val.2) ∧
    (∀ x : X, r x < 0 → HasFDerivAt (e a) (b x) x.val ∧ HasFDerivAt (e b) (c x) x.val) ∧
    (∀ x : X, ¬ r x < 0 → a x = 0) ∧ T (e a) ∧
    (∀ x : X, y x = a x) ∧ (∀ x : X, fderiv ℝ y x = b x) ∧
    ∀ x : X, fderiv ℝ (fderiv ℝ y) x = c x
  ∃! c : ℝ≥0∞, ∀ d : ℝ≥0∞, c < d ↔ ∃ C : ℝ, ENNReal.ofReal C < d ∧ estimate C := by
  exact OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1.bestConstant _

def H3 : Prop :=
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
  (∃ C: ℝ, 0 < C ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ u: E → ℝ,
    ContDiff ℝ 4 u → T u → (∀ x, r x = 0 → u x = 0) →
    (∀ x, r x < 0 → (M (B+u) x).PosDef) →
    (∀ x, r x < 0 → d (B+u) x = (1-t)*d (B+r) x + t*F x) →
    (linearConstant m L b r (B+u) (α/2)).exists.choose < ENNReal.ofReal C) →
  (let per := fun (U: E → E) => ∀ (x: E) (l: Submodule.span ℤ (Set.range b)),
    U (L.symm ((L x).1 + (l:P),(L x).2)) = U x
  ∀ U W: E → E, ContDiff ℝ 4 U → ContDiff ℝ 4 W → per U → per W →
    (forcingConstant m L b r B F α U W).exists.choose < ⊤) →
  let per := fun (U: E → E) => ∀ (x: E) (l: Submodule.span ℤ (Set.range b)),
    U (L.symm ((L x).1 + (l:P),(L x).2)) = U x
  ∀ U W: E → E, ContDiff ℝ 4 U → ContDiff ℝ 4 W → per U → per W →
    (∀ x, r x = 0 → fderiv ℝ r x (U x) = 0) →
    (∀ x, r x = 0 → fderiv ℝ r x (W x) = 0) →
    (tangentConstant m L b r B F α U W).exists.choose < ⊤

def H4 : Prop :=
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
  (fourthConstant m L b r B F α).exists.choose < ⊤

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1.H3 := by
  intro a b c d m hm
  dsimp only
  intro P V ι _ _ _ _ _ _ _ L e K hK r hr hp hb hg hpos hx hl B F hB hF hBp hFp hbase hdet hFpos α ha ha' hprior hthird
  have hs := a m hm L e hK hr hp hb hg hpos hx hl B F hB hF hBp hFp hbase hdet hFpos α ha ha' hprior hthird
  have hf := b m hm L e hK hr hp hb hg hpos hx B F hB hF hBp hFp hbase hdet hFpos α ha ha' hprior hthird
  exact d m hm L e hK hr hp hb hg hpos hx B F hB hF hBp hFp hbase hdet hFpos α ha ha' hprior hthird hf
    (c m hm L e hK hr hp hb hg hpos hx B F hB hF hBp hFp hbase hdet hFpos α ha ha' hprior hs hf)
end OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1
