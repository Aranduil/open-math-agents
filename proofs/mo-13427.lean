import OMAStatements.S_mo_13427
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.BilinearMap

open OMA.S_mo_13427

namespace OMA.P_mo_13427

variable {A : Type} (L : FreeMonoid A → ℝ)

abbrev Context := contextSpace L

abbrev Ambient (A : Type) := FreeMonoid A × FreeMonoid A → ℝ

noncomputable def realize : (FreeMonoid A →₀ ℝ) →ₗ[ℝ] Context L :=
  Finsupp.linearCombination ℝ (contextVecMem L)

theorem realize_surj : Function.Surjective (realize L) := by
  intro u
  have hu : u.val ∈ LinearMap.range (Finsupp.linearCombination ℝ (contextVec L)) := by
    rw [Finsupp.range_linearCombination]
    exact u.property
  obtain ⟨a, ha⟩ := hu
  refine ⟨a, Subtype.ext ?_⟩
  have h := Finsupp.apply_linearCombination (R := ℝ) (contextSpace L).subtype (contextVecMem L) a
  exact h.trans ha

theorem ctx_ext {N : Type*} [AddCommMonoid N] [Module ℝ N]
    {f g : Context L →ₗ[ℝ] N} (h : ∀ x, f (contextVecMem L x) = g (contextVecMem L x)) :
    f = g := by
  have hc : f.comp (realize L) = g.comp (realize L) := by
    apply Finsupp.lhom_ext
    intro x c
    simp [realize, h]
  apply LinearMap.ext
  intro u
  obtain ⟨a, rfl⟩ := realize_surj L u
  exact DFunLike.congr_fun hc a

def reindex (k : FreeMonoid A × FreeMonoid A → FreeMonoid A × FreeMonoid A) :
    Ambient A →ₗ[ℝ] Ambient A where
  toFun f := f ∘ k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def leftShift (x : FreeMonoid A) : Context L →ₗ[ℝ] Context L :=
  ((reindex fun p => (p.1 * x, p.2)).comp (contextSpace L).subtype).codRestrict
    (contextSpace L) (by
      intro u
      change (reindex fun p => (p.1 * x, p.2)) u.val ∈ contextSpace L
      refine Submodule.span_induction (p := fun f _ =>
        (reindex fun p => (p.1 * x, p.2)) f ∈ contextSpace L) ?_ ?_ ?_ ?_ u.property
      · rintro _ ⟨y, rfl⟩
        have h : (reindex fun p => (p.1 * x, p.2)) (contextVec L y) = contextVec L (x * y) := by
          funext p
          change L (p.1 * x * y * p.2) = L (p.1 * (x * y) * p.2)
          rw [mul_assoc p.1 x y]
        rw [h]
        exact (contextVecMem L (x * y)).property
      · simp
      · intro a b _ _ ha hb
        rw [map_add]
        exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        rw [map_smul]
        exact Submodule.smul_mem _ _ ha)

theorem leftShift_gen (x y : FreeMonoid A) :
    leftShift L x (contextVecMem L y) = contextVecMem L (x * y) := by
  apply Subtype.ext
  funext p
  change L (p.1 * x * y * p.2) = L (p.1 * (x * y) * p.2)
  rw [mul_assoc p.1 x y]

noncomputable def extendShift : (FreeMonoid A →₀ ℝ) →ₗ[ℝ] (Context L →ₗ[ℝ] Context L) :=
  Finsupp.linearCombination ℝ (leftShift L)

theorem shift_ker : LinearMap.ker (realize L) ≤ LinearMap.ker (extendShift L) := by
  intro a ha
  rw [LinearMap.mem_ker] at ha ⊢
  apply ctx_ext L
  intro y
  let eval : (Context L →ₗ[ℝ] Context L) →ₗ[ℝ] Ambient A :=
    { toFun := fun m => (m (contextVecMem L y)).val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let right : Context L →ₗ[ℝ] Ambient A :=
    (reindex fun p => (p.1, y * p.2)).comp (contextSpace L).subtype
  have he : eval.comp (extendShift L) = right.comp (realize L) := by
    apply Finsupp.lhom_ext
    intro x c
    simp only [LinearMap.comp_apply, extendShift, realize, Finsupp.linearCombination_single, map_smul]
    congr 1
    change (leftShift L x (contextVecMem L y)).val = right (contextVecMem L x)
    rw [leftShift_gen]
    funext p
    change L ((p.1 * (x * y)) * p.2) = L ((p.1 * x) * (y * p.2))
    rw [← mul_assoc p.1 x y, mul_assoc (p.1 * x) y p.2]
  have hz : eval (extendShift L a) = 0 := by
    change (eval.comp (extendShift L)) a = 0
    rw [he, LinearMap.comp_apply, ha, map_zero]
  exact Subtype.ext hz

section
variable {V W X : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup X]
  [Module ℝ V] [Module ℝ W] [Module ℝ X]

noncomputable def descend (f : V →ₗ[ℝ] W) (g : V →ₗ[ℝ] X)
    (hf : Function.Surjective f) (h : LinearMap.ker f ≤ LinearMap.ker g) : W →ₗ[ℝ] X :=
  ((LinearMap.ker f).liftQ (τ₁₂ := RingHom.id ℝ) g h) ∘ₗ
    (f.quotKerEquivOfSurjective hf).symm.toLinearMap

theorem descend_apply (f : V →ₗ[ℝ] W) (g : V →ₗ[ℝ] X)
    (hf : Function.Surjective f) (h : LinearMap.ker f ≤ LinearMap.ker g) (v : V) :
    descend f g hf h (f v) = g v := by
  simp [descend]

end

set_option maxHeartbeats 1200000 in
noncomputable def product : Context L →ₗ[ℝ] Context L →ₗ[ℝ] Context L := by
  refine descend (V := FreeMonoid A →₀ ℝ) (W := Context L) (X := Context L →ₗ[ℝ] Context L)
    (realize L) (extendShift L) (realize_surj L) ?_
  exact shift_ker L

theorem product_gen (x y : FreeMonoid A) :
    product L (contextVecMem L x) (contextVecMem L y) = contextVecMem L (x * y) := by
  have hx : realize L (Finsupp.single x 1) = contextVecMem L x := by simp [realize]
  rw [← hx, product, descend_apply]
  simpa [extendShift] using leftShift_gen L x y

end OMA.P_mo_13427

open OMA.P_mo_13427

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_13427.main := by
  intro A L
  let m := product L
  have hm := product_gen L
  refine ⟨m, ⟨hm, ?_, ?_, ?_⟩, ?_⟩
  · have hassoc : m.compr₂ₛₗ m =
        ((LinearMap.llcomp ℝ (Context L) (Context L) (Context L)).compl₂ m).comp m := by
      apply ctx_ext L
      intro x
      apply ctx_ext L
      intro y
      apply ctx_ext L
      intro z
      change product L (product L (contextVecMem L x) (contextVecMem L y))
        (contextVecMem L z) = product L (contextVecMem L x)
          (product L (contextVecMem L y) (contextVecMem L z))
      simp only [hm, mul_assoc]
    intro u v w
    exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hassoc u) v) w
  · have h : m (contextVecMem L 1) = LinearMap.id := by
      apply ctx_ext L
      intro x
      exact (hm 1 x).trans (congrArg (contextVecMem L) (one_mul x))
    intro u
    exact DFunLike.congr_fun h u
  · have h : m.flip (contextVecMem L 1) = LinearMap.id := by
      apply ctx_ext L
      intro x
      exact (hm x 1).trans (congrArg (contextVecMem L) (mul_one x))
    intro u
    exact DFunLike.congr_fun h u
  · intro n hn
    apply ctx_ext L
    intro x
    apply ctx_ext L
    intro y
    exact (hn.1 x y).trans (hm x y).symm
