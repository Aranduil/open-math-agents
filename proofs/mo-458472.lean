import OMAStatements.S_mo_458472
import Mathlib

-- Source: Qwert Otto, https://mathoverflow.net/questions/458472
-- Source: V. Ginzburg, https://arxiv.org/abs/math/0506603, §18.4 (opposite kernel sign)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/99f2098de859a48bd80744b7a36c1f4b812ffba1/proofs/mo-458472.lean

open OMA.S_mo_458472
open scoped TensorProduct
universe u

section
variable {K A M : Type u} [CommRing K] [Ring A] [Algebra K A]
  [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]

private theorem tm (a : A) (m : M) : mult K A M (a ⊗ₜ[K] m) = a • m := rfl

private def j : M →ₗ[K] A ⊗[K] M := TensorProduct.mk K A M 1

private theorem cs : HasConnection K A M ↔ Splits K A M := by
  constructor
  · rintro ⟨D, hz, hD⟩
    let S := j - D
    refine ⟨{ toFun := S, map_add' := map_add S, map_smul' := ?_ }, ?_⟩
    · intro a m
      change (1 : A) ⊗ₜ[K] (a • m) - D (a • m) = a • ((1 : A) ⊗ₜ[K] m - D m)
      rw [hD, smul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      abel
    · intro m
      change mult K A M ((1 : A) ⊗ₜ[K] m - D m) = m
      rw [map_sub, tm, one_smul, hz, sub_zero]
  · rintro ⟨s, hs⟩
    refine ⟨j - s.restrictScalars K, ?_, ?_⟩
    · intro m
      change mult K A M ((1 : A) ⊗ₜ[K] m - s m) = 0
      rw [map_sub, tm, one_smul, hs, sub_self]
    · intro a m
      change (1 : A) ⊗ₜ[K] (a • m) - s (a • m) = a • ((1 : A) ⊗ₜ[K] m - s m) + _
      rw [map_smul s, smul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      abel

section
variable {X Y : Type u}
  [AddCommGroup X] [Module A X] [Module K X] [IsScalarTower K A X]
  [AddCommGroup Y] [Module A Y] [Module K Y] [IsScalarTower K A Y]

private def mapA (g : M →ₗ[K] X) : A ⊗[K] M →ₗ[A] A ⊗[K] X :=
  TensorProduct.AlgebraTensorModule.map LinearMap.id g

-- A base-linear lift on generators induces an A-linear lift on the tensor product.
private theorem naturalMult (p : X →ₗ[A] Y) (f : M →ₗ[A] Y) (g : M →ₗ[K] X)
    (h : ∀ m, p (g m) = f m) (x : A ⊗[K] M) :
    p (mult K A X (mapA (A := A) g x)) = f (mult K A M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp [mapA, tm, h]
  | add x y hx hy => simp [hx, hy]
end

private theorem sr : Splits K A M ↔ RelativeProjective K A M := by
  constructor
  · rintro ⟨s, hs⟩ X Y _ _ _ _ _ _ _ _ p f ⟨t, ht⟩
    let g := t.comp (f.restrictScalars K)
    refine ⟨(mult K A X).comp ((mapA (A := A) g).comp s), fun m => ?_⟩
    exact (naturalMult p f g (fun m => ht (f m)) (s m)).trans (congrArg f (hs m))
  · intro h
    exact h (A ⊗[K] M) M (mult K A M) LinearMap.id
      ⟨j, fun m => one_smul A m⟩

end

private theorem fieldCase {K A M : Type u} [Field K] [Ring A] [Algebra K A]
  [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M] :
  HasConnection K A M ↔ Module.Projective A M := by
  rw [cs, sr]
  constructor
  · intro h
    apply Module.Projective.of_lifting_property
    intro X Y _ _ _ _ p f hp
    letI : Module K X := Module.compHom X (algebraMap K A)
    letI : Module K Y := Module.compHom Y (algebraMap K A)
    letI : IsScalarTower K A X := IsScalarTower.of_compHom K A X
    letI : IsScalarTower K A Y := IsScalarTower.of_compHom K A Y
    obtain ⟨t, ht⟩ := (p.restrictScalars K).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
    obtain ⟨g, hg⟩ := h X Y p f ⟨t, fun y => LinearMap.congr_fun ht y⟩
    exact ⟨g, LinearMap.ext hg⟩
  · rintro h X Y _ _ _ _ _ _ _ _ p f ⟨t,ht⟩
    letI := h
    obtain ⟨g, hg⟩ := Module.projective_lifting_property p f (fun y => ⟨t y, ht y⟩)
    exact ⟨g, fun m => LinearMap.congr_fun hg m⟩

theorem OMA.solution : type_of% @OMA.S_mo_458472.main := by
  refine ⟨fun K A M _ _ _ _ _ _ _ => ⟨cs, sr⟩, ?_⟩
  intro K A M _ _ _ _ _ _ _
  refine ⟨fieldCase, ?_, ?_⟩
  · intro P _ _ _ _ h
    exact Classical.axiomOfChoice (fun n => fieldCase.mpr (h n))
  · intro P₀ P₁ _ _ _ _ _ _ _ _ d q hex hq D₀ D₁ h₀ h₁
    let F := mapA (A := A) (d.restrictScalars K)
    let G := mapA (A := A) (q.restrictScalars K)
    let B := D₀.comp (d.restrictScalars K) - (F.restrictScalars K).comp D₁
    refine ⟨?_, ?_⟩
    · refine ⟨{ toFun := B, map_add' := map_add B, map_smul' := ?_ }, fun x => rfl⟩
      intro a x
      change D₀ (d (a • x)) - F (D₁ (a • x)) = a • (D₀ (d x) - F (D₁ x))
      rw [map_smul d, h₀.2, h₁.2, map_add, map_sub, map_smul F, smul_sub]
      change _ + _ - (_ + ((1 : A) ⊗ₜ[K] d (a • x) - a ⊗ₜ[K] d x)) = _
      rw [map_smul d]
      abel
    · intro hd
      have hz (x : P₀) (hx : q x = 0) : G (D₀ x) = 0 := by
        obtain ⟨z, rfl⟩ := (hex x).mp hx
        have hd' : D₀ (d z) = F (D₁ z) := hd z
        rw [hd']
        generalize D₁ z = w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul a y =>
          change a ⊗ₜ[K] q (d y) = 0
          rw [(hex (d y)).mpr ⟨y, rfl⟩, TensorProduct.tmul_zero]
        | add x y hx hy => simp [hx, hy]
      obtain ⟨t, ht⟩ := (q.restrictScalars K).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
      have ht' (m : M) : q (t m) = m := LinearMap.congr_fun ht m
      let E := ((G.restrictScalars K).comp D₀).comp t
      have he (x : P₀) : E (q x) = G (D₀ x) := by
        have hh := hz (t (q x) - x) (by rw [map_sub, ht', sub_self])
        simpa [E, map_sub, sub_eq_zero] using hh
      refine ⟨E, ⟨?_, ?_⟩, he⟩
      · intro m
        obtain ⟨x, rfl⟩ := hq m
        rw [he]
        exact (naturalMult (LinearMap.id : M →ₗ[A] M) q (q.restrictScalars K)
          (fun _ => rfl) (D₀ x)).trans (by rw [h₀.1, map_zero])
      · intro a m
        obtain ⟨x, rfl⟩ := hq m
        rw [← map_smul q a x, he, he, h₀.2, map_add, map_sub, map_smul G]
        rfl
