import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R2
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f21b69c4f36344976a37debe8729cf8458c15c4e/reductions/wp-hodge-conjecture.R2.H3.R1.H2.R2.H1.R2.lean
/-!
# From coordinate projections to arbitrary linear projections
Take the algebra of functions on the parametrized cone. It may have
zero divisors. If some linear projection gave independent functions,
a prime quotient avoiding their nonzero polynomials would preserve
independence. The algebraic matroid there would supply as many
independent original coordinates. Finally separate homogeneous degrees.
-/
noncomputable section
namespace ProjectTest
open MvPolynomial Algebra AlgebraicIndependent

theorem commute {A D : Type} [CommRing A] [Algebra ℂ A] [CommRing D] [Algebra ℂ D]
    (f : A →ₐ[ℂ] D) {k : ℕ} (x : Fin k → A) (p : MvPolynomial (Fin k) ℂ) :
    aeval (f ∘ x) p = f (aeval x p) := by
  have eq : (aeval (f ∘ x) : MvPolynomial (Fin k) ℂ →ₐ[ℂ] D) = f.comp (aeval x) := by
    ext i
    simp
  rw [eq]
  rfl

theorem survive {A : Type} [CommRing A] [Algebra ℂ A] {k : ℕ} (y : Fin k → A)
    (hy : AlgebraicIndependent ℂ y) :
    ∃ P : Ideal A, P.IsPrime ∧ AlgebraicIndependent ℂ (Ideal.Quotient.mkₐ ℂ P ∘ y) := by
  let E : MvPolynomial (Fin k) ℂ →ₐ[ℂ] A := aeval y
  let M := (nonZeroDivisors (MvPolynomial (Fin k) ℂ)).map E.toMonoidHom
  have dis : Disjoint ((⊥ : Ideal A) : Set A) (M : Set A) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨p,hp,rfl⟩
    apply (mem_nonZeroDivisors_iff_ne_zero.mp hp)
    exact hy.eq_zero_of_aeval_eq_zero p (Ideal.mem_bot.mp h)
  obtain ⟨P, hP, _, hd⟩ := Ideal.exists_le_prime_disjoint _ _ dis
  refine ⟨P,hP,algebraicIndependent_iff.mpr ?_⟩
  intro p hp
  rw [commute] at hp
  by_contra hn
  exact Set.disjoint_left.mp hd (Ideal.Quotient.eq_zero_iff_mem.mp hp)
    ⟨p,mem_nonZeroDivisors_iff_ne_zero.mpr hn,rfl⟩

theorem coordinate {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    {n k : ℕ} (x : Fin n → A) (y : Fin k → A)
    (lin : ∀ i, y i ∈ Algebra.adjoin ℂ (Set.range x)) (hy : AlgebraicIndependent ℂ y) :
    ∃ u : Fin k ↪ Fin n, AlgebraicIndependent ℂ (x ∘ u) := by
  classical
  let M := AlgebraicIndependent.matroid ℂ A
  obtain ⟨B,hB⟩ := M.exists_isBasis (Set.range x)
  have hi : M.Indep (Set.range y) := matroid_indep_iff.mpr hy.coe_range
  have incl : Set.range y ⊆ M.closure (Set.range x) := by
    change Set.range y ⊆ (AlgebraicIndependent.matroid ℂ A).closure _
    rw [matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    exact isAlgebraic_algebraMap (A := A) (⟨y i, lin i⟩ : Algebra.adjoin ℂ (Set.range x))
  obtain ⟨g⟩ : Nonempty (Set.range y ↪ B) := (hi.cardinalMk_le_isBasis hB.isBasis_closure_right incl)
  let f : Fin k → B := g ∘ Set.rangeFactorization y
  have hf : Function.Injective f := g.injective.comp fun a b h => hy.injective (congrArg Subtype.val h)
  choose u hu using fun i => hB.subset (f i).property
  have hin : Function.Injective u := by
    intro a b h
    apply hf
    exact Subtype.ext ((hu a).symm.trans ((congrArg x h).trans (hu b)))
  refine ⟨⟨u,hin⟩, ?_⟩
  have hx : AlgebraicIndependent ℂ ((↑) : B → A) := matroid_indep_iff.mp hB.indep
  have eq : x ∘ (⟨u,hin⟩ : Fin k ↪ Fin n) = ((↑) : B → A) ∘ f := funext hu
  rw [eq]
  exact hx.comp _ hf

end ProjectTest

namespace ProjectTest

/-- Read one nonzero homogeneous component of a polynomial by restricting to
each line and extracting the corresponding univariate coefficient. -/
theorem extract {k : ℕ} (S : Set (Fin k → ℂ)) (p : MvPolynomial (Fin k) ℂ)
    (hp : p ≠ 0)
    (van : ∀ z ∈ S, ∀ t : ℂ, MvPolynomial.eval (fun i => t * z i) p = 0) :
    ∃ (e : ℕ) (q : MvPolynomial (Fin k) ℂ), q ≠ 0 ∧ q.IsHomogeneous e ∧
      ∀ z ∈ S, MvPolynomial.eval z q = 0 := by
  classical
  obtain ⟨d, hd⟩ := MvPolynomial.exists_coeff_ne_zero hp
  refine ⟨d.degree, MvPolynomial.homogeneousComponent d.degree p, ?_,
    MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩
  · intro h
    apply hd
    simpa [MvPolynomial.coeff_homogeneousComponent]
      using congrArg (MvPolynomial.coeff d) h
  intro z hz
  let P : Polynomial ℂ := ∑ a ∈ p.support,
    Polynomial.monomial a.degree (MvPolynomial.eval z (MvPolynomial.monomial a (p.coeff a)))
  have hP : P = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero, ← van z hz t]
    dsimp only [P]
    rw [Polynomial.eval_finsetSum, MvPolynomial.eval_eq (fun i => t * z i) p]
    refine Finset.sum_congr rfl ?_
    intro a _
    simp only [Polynomial.eval_monomial, MvPolynomial.eval_monomial, Finsupp.prod,
      Finsupp.degree_apply, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  have hcoeff := congrArg (fun Q : Polynomial ℂ => Q.coeff d.degree) hP
  rw [MvPolynomial.homogeneousComponent_apply, map_sum, Finset.sum_filter]
  simpa only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero]
    using hcoeff

end ProjectTest
namespace ProjectTest
open MvPolynomial

lemma on_points {α : Type} {k : ℕ} (x : Fin k → α → ℂ)
    (p : MvPolynomial (Fin k) ℂ) (a : α) :
    (aeval x p) a = eval (fun j => x j a) p := by
  let ev : (α → ℂ) →ₐ[ℂ] ℂ := Pi.evalAlgHom ℂ (fun _ => ℂ) a
  change ev (aeval x p) = _
  rw [← ProjectTest.commute, aeval_eq_eval]
  rfl

-- Credit: @William7743, reduction R2.H1.R1.H2.R1, and the earlier source below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

theorem transfer {A : Type} [CommRing A] [Algebra ℂ A]
    {k n : ℕ} (x : Fin n → A) (L : Fin k → Fin n → ℂ)
    (hy : AlgebraicIndependent ℂ (fun i => ∑ a, L i a • x a)) :
    ∃ u : Fin k ↪ Fin n, AlgebraicIndependent ℂ (x ∘ u) := by
  obtain ⟨P,hP,h⟩ := survive _ hy
  let _ : P.IsPrime := hP
  let f := Ideal.Quotient.mkₐ ℂ P
  have lin (i : Fin k) : f (∑ a, L i a • x a) ∈ Algebra.adjoin ℂ (Set.range (f ∘ x)) := by
    rw [map_sum]
    apply Subalgebra.sum_mem
    intro a _
    rw [map_smul]
    have hx : f (x a) ∈ Algebra.adjoin ℂ (Set.range (f ∘ x)) := by
      apply Algebra.subset_adjoin
      exact ⟨a,rfl⟩
    exact (Algebra.adjoin ℂ (Set.range (f ∘ x))).toSubmodule.smul_mem (L i a) hx
  obtain ⟨u,hu⟩ := coordinate (f ∘ x) _ lin h
  exact ⟨u, AlgebraicIndependent.of_comp f hu⟩

end ProjectTest
end

open ProjectTest MvPolynomial in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R2.H3 := by
  classical
  intro n j S coord L
  let x (i : Fin (n+1)) (a : S × ℂ) : ℂ := a.2 * a.1.val i
  let y (i : Fin (j+2)) := ∑ a, L i a • x a
  have dep : ¬ AlgebraicIndependent ℂ y := by
    intro ind
    obtain ⟨u,hu⟩ := transfer x L ind
    obtain ⟨e,q,hq,hom,h⟩ := coord u
    apply hq
    apply hu.eq_zero_of_aeval_eq_zero q
    funext a
    rw [on_points]
    change eval (a.2 • (a.1.val ∘ u)) q = 0
    rw [ProjectTest.eval_smul hom, h _ a.1.property, mul_zero]
  rw [algebraicIndependent_iff] at dep
  push Not at dep
  obtain ⟨p,hp,ne⟩ := dep
  let M := fun z : Fin (n+1) → ℂ => fun i => ∑ a, L i a * z a
  have vanish (z) (hz : z ∈ M '' S) (t : ℂ) :
      eval (fun i => t * z i) p = 0 := by
    obtain ⟨w,hw,rfl⟩ := hz
    let a : S × ℂ := (⟨w,hw⟩,t)
    have eq (i) : t * M w i = y i a := by
      simp only [M, y, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x, a]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm ..
    rw [funext eq, ← on_points y p a, hp]
    rfl
  obtain ⟨e,q,hq,hhom,hvan⟩ := extract (M '' S) p ne vanish
  exact ⟨e,q,hq,hhom,fun z hz => hvan _ ⟨z,hz,rfl⟩⟩
