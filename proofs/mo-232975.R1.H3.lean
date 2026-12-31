import OMAReductions.R_mo_232975_R1
import Mathlib

-- Credit: @Aranduil
-- Source: https://mathoverflow.net/questions/232975
-- Source: https://stacks.math.columbia.edu/tag/074Q

/-!
The Skolem–Noether theorem for two embeddings of a field in a
finite-dimensional division algebra over its center, as needed in H3.

Fix a basis e over the center. Any linear transformation is uniquely
of the form x ↦ ∑ i, a i * x * e i. For uniqueness, normalize one nonzero
coefficient to 1 in a shortest relation. Commuting the coefficients with
any c gives a shorter relation, so all coefficients are central. The
relation at x = 1 now contradicts linear independence. Existence follows
by dimensions.

A linear functional relative to the first embedding, followed by the
second embedding, gives a nonzero intertwining linear map. By uniqueness,
each of its coefficients intertwines the embeddings. Any nonzero one is
the required conjugator.
-/

namespace DivisionIntertwiner

open Finset Module

variable {F D : Type} [Field F] [DivisionRing D] [Algebra F D]
  {I : Type} [Fintype I]

theorem unique [Algebra.IsCentral F D] (e : Basis I F D) (s : Finset I) (a : I → D)
    (hs : ∀ i, i ∉ s → a i = 0)
    (ha : ∀ x : D, ∑ i, a i * x * e i = 0) : ∀ j, a j = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    intro j
    by_contra hj
    have hjs : j ∈ s := by_contra (fun hn => hj (hs j hn))
    let v : I → D := fun i => (a j)⁻¹ * a i
    have hvj : v j = 1 := inv_mul_cancel₀ hj
    have hv (x : D) : ∑ i, v i * x * e i = 0 := by
      simpa only [v, mul_sum, mul_assoc, mul_zero] using congrArg ((a j)⁻¹ * ·) (ha x)
    have hcent (i : I) : ∃ t : F, algebraMap F D t = v i := by
      change v i ∈ (⊥ : Subalgebra F D)
      apply Algebra.IsCentral.out
      rw [Subalgebra.mem_center_iff]
      intro c
      let w : I → D := fun l => c * v l - v l * c
      have hw (l : I) (hl : l ∉ s.erase j) : w l = 0 := by
        by_cases h : l = j
        · subst l; simp [w,hvj]
        · have hl' : l ∉ s := fun hls => hl (mem_erase.mpr ⟨h,hls⟩)
          simp [w, v, hs l hl']
      have rel (x : D) : ∑ l, w l * x * e l = 0 := by
        calc
          _ = c * (∑ l, v l * x * e l) - (∑ l, v l * (c*x) * e l) := by
            simp only [w, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]
          _ = 0 := by rw [hv, hv]; simp
      exact sub_eq_zero.mp (ih _ (erase_ssubset hjs) w hw rel i)
    choose t ht using hcent
    have hz : ∑ i, t i • e i = 0 := by
      simpa only [Algebra.smul_def, ht, mul_one] using hv 1
    have htj := Fintype.linearIndependent_iff.mp e.linearIndependent t hz j
    have h := ht j
    rw [htj, map_zero, hvj] at h
    exact zero_ne_one h

noncomputable def act (e : Basis I F D) : (I → D) →ₗ[F] (D →ₗ[F] D) where
  toFun a :=
    { toFun := fun x => ∑ i, a i * x * e i
      map_add' := by intro x y; simp only [mul_add, add_mul, sum_add_distrib]
      map_smul' := by intro c x; simp [smul_sum] }
  map_add' := by intro a b; ext x; simp [add_mul, sum_add_distrib]
  map_smul' := by intro c a; ext x; simp [smul_sum]

theorem act_injective [Algebra.IsCentral F D] (e : Basis I F D) : Function.Injective (act e) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  exact funext (unique e univ a (by simp) (fun x => DFunLike.congr_fun ha x))

variable {K : Type} [Field K] [Algebra F K]

theorem functional (i j : K →ₐ[F] D) :
    ∃ f : D →ₗ[F] D, f 1 = 1 ∧ ∀ k x, f (i k * x) = j k * f x := by
  let : Module K D := Module.compHom D i.toRingHom
  let : IsScalarTower F K D := IsScalarTower.of_algebraMap_smul fun r x => by
    change i (algebraMap F K r) * x = r • x
    rw [i.commutes, Algebra.smul_def]
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:D) ≠ 0)
  refine ⟨j.toLinearMap.comp (g.restrictScalars F), ?_, ?_⟩
  · change j (g 1) = 1
    rw [hg, map_one]
  · intro k x
    change j (g (k • x)) = j k * j (g x)
    rw [map_smul, smul_eq_mul, map_mul]

theorem conjugate [Algebra.IsCentral F D] [Module.Finite F D] (i j : K →ₐ[F] D) :
    ∃ u : Dˣ, ∀ k : K, j k = (u : D) * i k * (↑(u⁻¹) : D) := by
  classical
  obtain ⟨f, hf, he⟩ := functional i j
  let e := Module.finBasis F D
  have hd : finrank F (Fin (finrank F D) → D) = finrank F (D →ₗ[F] D) := by
    rw [finrank_pi_fintype, finrank_linearMap]
    simp
  obtain ⟨a, ha⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp (act_injective e) f
  have hform (x : D) : ∑ l, a l * x * e l = f x := DFunLike.congr_fun ha x
  have hne : ∃ l, a l ≠ 0 := by
    by_contra! h
    have hc := hform 1
    simp [h, hf] at hc
  obtain ⟨l, hl⟩ := hne
  refine ⟨Units.mk0 (a l) hl, ?_⟩
  intro k
  let b := fun t => a t * i k - j k * a t
  have hb (x : D) : ∑ t, b t * x * e t = 0 := by
    calc
      _ = (∑ t, a t * (i k * x) * e t) - j k * ∑ t, a t * x * e t := by
        simp only [b, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]
      _ = 0 := by rw [hform, hform, he, sub_self]
  have h := sub_eq_zero.mp (unique e univ b (by simp) hb l)
  change j k = a l * i k * (a l)⁻¹
  rw [h, mul_assoc, mul_inv_cancel₀ hl, mul_one]

end DivisionIntertwiner

theorem OMA.solution : OMA.R_mo_232975_R1.H3 := by
  intro F D K _ _ _ _ _ _ _ i j
  exact DivisionIntertwiner.conjugate i j
