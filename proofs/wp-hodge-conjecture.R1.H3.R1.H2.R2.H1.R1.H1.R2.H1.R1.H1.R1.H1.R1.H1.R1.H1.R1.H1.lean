import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Incidence via a generic specialization

If the matrix entries satisfy no polynomial relation, specialize the product
ring to a domain retaining independence of those entries. One coordinate of
the projective representatives survives. Each row equation now makes the
entry in that column algebraic over the other entries and the coordinates.
The algebraic matroid shows that at least k+1 coordinates must be independent,
contradicting the prescribed projection relations.
-/

namespace Incidence
open Set MvPolynomial
open scoped Classical

private lemma erange {I K : Type} [Fintype I] (x : I → K) (hx : Function.Injective x) :
    (range x).encard = (Fintype.card I : ℕ∞) := by
  rw [← (finite_range x).cast_ncard_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (Equiv.ofInjective x hx).symm, Nat.card_eq_fintype_card]

private lemma small {K : Type} [CommRing K] [IsDomain K] [Algebra ℂ K]
    {n k : ℕ} (z : Fin (n+1) → K)
    (dep : ∀ h : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent ℂ (z ∘ h)) :
    (AlgebraicIndependent.matroid ℂ K).eRk (range z) ≤ k := by
  let M := AlgebraicIndependent.matroid ℂ K
  obtain ⟨B,hB⟩ := M.exists_isBasis (range z) (by simp [M])
  have hb : B.Finite := (finite_range z).subset hB.subset
  let := hb.fintype
  have h : Fintype.card B ≤ k := by
    by_contra! bad
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (k+1)) ≤ Fintype.card B by simpa using bad)
    have hi : AlgebraicIndependent ℂ (fun y : B => y.val) :=
      AlgebraicIndependent.matroid_indep_iff.mp hB.indep
    choose f hf using fun i => hB.subset (e i).property
    apply dep f
    have eq : z ∘ f = (fun y : B => y.val) ∘ e := funext hf
    rw [eq]
    exact hi.comp e e.injective
  change M.eRk _ ≤ _
  rw [hB.eRk_eq_encard,← hb.cast_ncard_eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact_mod_cast h

set_option maxHeartbeats 800000 in
private lemma obstruction {K : Type} [CommRing K] [IsDomain K] [Algebra ℂ K]
    {n k : ℕ} (z : Fin (n+1) → K)
    (dep : ∀ h : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent ℂ (z ∘ h))
    (A : Fin (k+1) × Fin (n+1) → K)
    (eq : ∀ i, ∑ j, A (i,j) * z j = 0) (p : Fin (n+1)) (hp : z p ≠ 0)
    (ind : AlgebraicIndependent ℂ A) : False := by
  let M := AlgebraicIndependent.matroid ℂ K
  let F := fun a : Fin (k+1) × {j : Fin (n+1) // j ≠ p} => A (a.1,a.2)
  have hf : Function.Injective F := by
    intro x y h
    have e := ind.injective (show A (x.1,x.2.val) = A (y.1,y.2.val) from h)
    exact Prod.ext (Prod.mk.inj e).1 (Subtype.ext (Prod.mk.inj e).2)
  let S := range z ∪ range F
  let R := Algebra.adjoin ℂ S
  have alg (x : K) (hx : x ∈ R) : IsAlgebraic R x :=
    isAlgebraic_algebraMap (R := ↥R) (A := K) ⟨x,hx⟩
  have hz (j) : z j ∈ R := Algebra.subset_adjoin (Or.inl (mem_range_self _))
  have ha (i j) (h : j ≠ p) : A (i,j) ∈ R :=
    Algebra.subset_adjoin (Or.inr (show A (i,j) ∈ range F from ⟨(i,⟨j,h⟩),rfl⟩))
  have sub : range A ⊆ M.closure S := by
    rw [show M = _ from rfl, AlgebraicIndependent.matroid_closure_eq]
    rintro x ⟨⟨i,j⟩,rfl⟩
    change IsAlgebraic R (A (i,j))
    by_cases h : j = p
    · subst j
      refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hp) (alg _ (hz p)) (alg _ ?_)
      have e := Finset.add_sum_erase Finset.univ (fun j => A (i,j) * z j) (Finset.mem_univ p)
      rw [eq] at e
      rw [mul_comm,eq_neg_of_add_eq_zero_left e]
      exact R.neg_mem (R.sum_mem fun j hj => R.mul_mem (ha i j (Finset.mem_erase.mp hj).1) (hz j))
    exact alg _ (ha _ _ h)
  have hm : M.Indep (range A) := AlgebraicIndependent.matroid_indep_iff.mpr ind.coe_range
  have h := M.eRk_mono sub
  rw [hm.eRk_eq_encard,erange A ind.injective,M.eRk_closure_eq] at h
  have ha' := h.trans ((M.eRk_union_le_eRk_add_encard (range z) (range F)).trans
    (add_le_add_left (small z dep) _))
  rw [erange F hf] at ha'
  have size : Fintype.card {j : Fin (n+1) // j ≠ p} = n := by simp
  simp only [Fintype.card_prod,Fintype.card_fin,size] at ha'
  have b : (k+1)*(n+1) ≤ k + (k+1)*n := by exact_mod_cast ha'
  nlinarith

private lemma evaluate {ι D : Type} (a : D → ι → ℂ) (P : MvPolynomial D ℂ) (i : ι) :
    aeval a P i = eval (fun j => a j i) P := by
  change Pi.evalAlgHom ℂ (fun _ => ℂ) i (aeval a P) = _
  rw [comp_aeval_apply,aeval_eq_eval]
  rfl

private lemma specialize {ι D : Type} (a : D → ι → ℂ) (ha : AlgebraicIndependent ℂ a) :
    ∃ (J : Ideal (ι → ℂ)) (_ : J.IsPrime),
      AlgebraicIndependent ℂ ((Ideal.Quotient.mkₐ ℂ J) ∘ a) := by
  have le : Ideal.comap (aeval a) (⊥ : Ideal (ι → ℂ)) ≤ (⊥ : Ideal (MvPolynomial D ℂ)) := by
    intro p h
    exact algebraicIndependent_iff.mp ha p h
  obtain ⟨J,_,prime,hJ⟩ := Ideal.exists_ideal_comap_le_prime _ _ le
  refine ⟨J,prime,algebraicIndependent_iff.mpr ?_⟩
  intro p hp
  apply hJ
  change aeval a p ∈ J
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mkₐ ℂ J (aeval a p) = 0
  rw [comp_aeval_apply]
  exact hp

private lemma survive {ι : Type} {n : ℕ} (z : ι → Fin (n+1) → ℂ) (hz : ∀ i, z i ≠ 0)
    {K : Type} [CommRing K] [Nontrivial K] [Algebra ℂ K] (φ : (ι → ℂ) →ₐ[ℂ] K) :
    ∃ j, φ (fun i => z i j) ≠ 0 := by
  by_contra! kill
  have p : ∀ i, ∃ j, z i j ≠ 0 := fun i => Function.ne_iff.mp (hz i)
  choose a ha using p
  let w := fun j i => if j = a i then (z i j)⁻¹ else 0
  have eq : ∑ j, (fun i => z i j) * w j = 1 := by
    funext i
    simp [Finset.sum_apply,w,ha]
  have h := congrArg φ eq
  simp [map_sum,kill] at h

private lemma depend {ι : Type} {n k : ℕ} (z : ι → Fin (n+1) → ℂ)
    (dep : ∀ h : Fin (k+1) → Fin (n+1), ∃ P : MvPolynomial (Fin (k+1)) ℂ,
      P ≠ 0 ∧ ∀ i, eval (z i ∘ h) P = 0)
    {K : Type} [CommRing K] [Algebra ℂ K] (φ : (ι → ℂ) →ₐ[ℂ] K) :
    ∀ h : Fin (k+1) → Fin (n+1),
      ¬ AlgebraicIndependent ℂ ((fun j => φ (fun i => z i j)) ∘ h) := by
  intro h hi
  obtain ⟨P,hP,e⟩ := dep h
  apply hP
  apply algebraicIndependent_iff.mp hi P
  have l : aeval (fun j i => z i (h j)) P = 0 := by
    funext i
    rw [evaluate]
    exact e i
  have hs := congrArg φ l
  rw [comp_aeval_apply,map_zero] at hs
  exact hs

end Incidence

open Incidence

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n k ι z hz dep A hA
  by_contra! bad
  let a := fun j i => A i j
  have ha : AlgebraicIndependent ℂ a := by
    apply algebraicIndependent_iff.mpr
    intro P h
    by_contra hn
    obtain ⟨i,hi⟩ := bad P hn
    apply hi
    exact (evaluate a P i).symm.trans (congrFun h i)
  obtain ⟨J,hJ,hind⟩ := specialize a ha
  let φ := Ideal.Quotient.mkₐ ℂ J
  obtain ⟨j,hj⟩ := survive z hz φ
  refine obstruction _ (depend z dep φ) (φ ∘ a) ?_ j hj hind
  intro i
  have eq : (∑ l, a (i,l) * fun b => z b l) = 0 := by
    funext b
    simp only [Finset.sum_apply,Pi.mul_apply,Pi.zero_apply]
    exact hA b i
  simp only [Function.comp_apply,← map_mul,← map_sum,eq,map_zero]
