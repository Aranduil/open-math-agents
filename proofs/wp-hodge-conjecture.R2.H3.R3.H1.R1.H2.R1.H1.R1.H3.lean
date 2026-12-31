import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1
import Mathlib.LinearAlgebra.Dual.Lemmas

-- Credit: @drdedge
/-!
# Obtaining one projective carrier from moment tests

Intersect the ambient variety with the equations of degree q+1 vanishing
on all the lifts. Evaluation at any point of this intersection belongs
to the span of the evaluations on the lifts, by finite-dimensional
reflexivity. In particular it has a finite expression. At a common zero
of all the linear readings this expression annihilates every reading
times a degree q form. The tests force all coordinates to vanish.
-/
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2_H3_R3
open MvPolynomial

namespace CarrierTests

theorem represent {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {S : Type} (u : S → Module.Dual ℂ E) (v : Module.Dual ℂ E)
    (hv : ∀ p, (∀ s, u s p = 0) → v p = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → S) (c : ι → ℂ),
      ∀ p : E, ∑ i, c i * u (x i) p = v p := by
  classical
  have mem : v ∈ Submodule.span ℂ (Set.range u) := by
    by_contra hn
    obtain ⟨L,nz,h⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨p,rfl⟩ := (Module.evalEquiv ℂ E).surjective L
    apply nz
    exact hv p fun s => LinearMap.mem_ker.mp
      (h (Submodule.subset_span (Set.mem_range_self s)))
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp mem
  refine ⟨↥c.support, inferInstance, Subtype.val, fun i => c i.val, ?_⟩
  intro p
  have eq := DFunLike.congr_fun hc p
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at eq
  exact (Finset.sum_attach c.support (fun i => c i * u i p)).trans eq

end CarrierTests

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1.H3 := by
  classical
  rintro N j T K ⟨B,hB,tB⟩ kt ⟨q,A,test⟩
  let S := {z : Fin (N+1) → ℂ // z ≠ 0 ∧ projPt z ∈ K}
  let E := homogeneousSubmodule (Fin (N+1)) ℂ (q+1)
  have : Module.Finite ℂ E := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  let read : (Fin (N+1) → ℂ) → Module.Dual ℂ E := fun z =>
    (aeval z).toLinearMap.comp E.subtype
  have read_eq (z) (f : E) : read z f = eval z f.val := by
    change aeval z f.val = _
    rw [aeval_eq_eval]
  let D := {p : MvPolynomial (Fin (N+1)) ℂ | p ∈ E ∧ ∀ s : S, eval s.val p = 0}
  let Y := {y : HSpace N | ∃ z : Fin (N+1) → ℂ, z ≠ 0 ∧ projPt z = y ∧
    ∀ p ∈ B ∪ D, eval z p = 0}
  have hom : ∀ p ∈ B ∪ D, ∃ t, IsHomogeneous p t := by
    rintro p (h|h)
    · exact hB p h
    · exact ⟨q+1,h.1⟩
  have alg : ProjAlg N Y := ⟨B ∪ D,hom,fun y => Iff.rfl⟩
  refine ⟨Y,?_,?_,alg,A,?_⟩
  · intro y hy
    obtain ⟨z,nz,ez,b⟩ := (tB y).mp (kt hy)
    refine ⟨z,nz,ez,?_⟩
    rintro p (h|h)
    · exact b _ h
    · exact h.2 ⟨z,nz,ez.symm ▸ hy⟩
  · rintro y ⟨z,nz,ez,b⟩
    exact (tB y).mpr ⟨z,nz,ez,fun p hp => b p (Or.inl hp)⟩
  intro z nz hy
  by_contra! zero
  have van := (equations_at (Y := Y) hom (fun _ => Iff.rfl) z nz).mp hy
  have h : ∀ f : E, (∀ s : S, read s.val f = 0) → read z f = 0 := by
    intro f hf
    simp only [read_eq] at hf ⊢
    exact van f.val (Or.inr ⟨f.property,hf⟩)
  obtain ⟨ι,fi,x,c,eq⟩ := CarrierTests.represent (fun s : S => read s.val) (read z) h
  have ev (p : MvPolynomial (Fin (N+1)) ℂ) (hp : p.IsHomogeneous (q+1)) :
      ∑ i, c i * eval (x i).val p = eval z p := by
    simpa only [read_eq] using eq ⟨p,hp⟩
  have kill (a : Fin (j+2)) (f : MvPolynomial (Fin (N+1)) ℂ) (hf : f.IsHomogeneous q) :
      ∑ i, c i * ((∑ r, A a r * (x i).val r) * eval (x i).val f) = 0 := by
    have e := ev _ (show ((∑ r, MvPolynomial.C (A a r) * MvPolynomial.X r) * f).IsHomogeneous (q+1) by
      rw [Nat.add_comm q 1]
      exact (isHomogeneous_linForm (A a)).mul hf)
    simpa only [map_mul,eval_linForm,zero a,zero_mul] using e
  have powzero := test ι (fun i => (x i).val) c (fun i => (x i).property) kill
  apply nz
  funext r
  have poweq := ev (MvPolynomial.X r ^ (q+1)) (by
    simpa using (isHomogeneous_X ℂ r).pow (q+1))
  simp only [map_pow,eval_X] at poweq
  exact eq_zero_of_pow_eq_zero (poweq.symm.trans (powzero r))
