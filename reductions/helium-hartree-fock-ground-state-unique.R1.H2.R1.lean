import OMAReductions.R_helium_hartree_fock_ground_state_unique_R1
import Mathlib

/-
A quantitative gap for the two-electron test of @Katsurado.
By @bigdog69-lab with OpenAI Codex (GPT-6).
Statement by @nlhoahiep. The weak derivative argument below also
acknowledges @longvvy's work on the companion step.

For every allowed nuclear charge Z the gap can be taken to be Z²/1000.
This file derives the full scalar test from three one-electron estimates.
It constructs the square root of the Coulomb pairing by convolution with
the normalized inverse square of distance.
It proves the complex stationary equation directly from
constrained minimality. A positive semidefinite matrix comparison applies
the one-electron estimates on both factors of any finite sum of products.
The Gram matrices need not be invertible. The only finite sets are lists
of test functions. In particular the orbitals remain functions on ℝ³.

The three hypotheses are the hydrogen spectral gap, an energy and overlap
bound, and an exchange bound on one orbital.
See the mathematical argument and the exact polynomial certificates at
https://github.com/bigdog69-lab/open-math-agents/tree/96ad0b5062e50705dbfcc855b52d08302056aed4/research/chemistry/helium
The numerical certificates are external to this reduction. No numerical
data or computational assumptions are used as axioms.
-/

namespace OMA.R_helium_hartree_fock_ground_state_unique_R1_H2_R1

open BigOperators MeasureTheory Filter
open OMA.S_helium_hartree_fock_ground_state_unique
open OMA.R_helium_hartree_fock_ground_state_unique_R1
open Matrix
open scoped ComplexOrder MatrixOrder

/-! Finite Gram matrices. Inner products are conjugate linear in the first slot. -/
section
variable {ι : Type} [Fintype ι]

lemma he_eval_add (u : ι → ℂ) (A B : Matrix ι ι ℂ) :
    (star u ⬝ᵥ (A+B) *ᵥ u).re =
    (star u ⬝ᵥ A *ᵥ u).re + (star u ⬝ᵥ B *ᵥ u).re := by
  rw [add_mulVec, dotProduct_add, Complex.add_re]

lemma he_eval_sub (u : ι → ℂ) (A B : Matrix ι ι ℂ) :
    (star u ⬝ᵥ (A-B) *ᵥ u).re =
    (star u ⬝ᵥ A *ᵥ u).re - (star u ⬝ᵥ B *ᵥ u).re := by
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re]

lemma he_eval_scale (u : ι → ℂ) (A : Matrix ι ι ℂ) (s : ℝ) :
    (star u ⬝ᵥ ((s : ℂ) • A) *ᵥ u).re =
    s * (star u ⬝ᵥ A *ᵥ u).re := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma he_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (u : ι → ℂ) :
    0 ≤ (star u ⬝ᵥ A *ᵥ u).re :=
  (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg u)).1

lemma he_dot_rank (u e : ι → ℂ) (i : ι) :
    (vecMulVec (star e) e *ᵥ u) i = star (e i) * (e ⬝ᵥ u) := by
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, Finset.mul_sum, mul_assoc]

lemma he_eval_rank (u e : ι → ℂ) :
    (star u ⬝ᵥ vecMulVec (star e) e *ᵥ u).re = ‖e ⬝ᵥ u‖ ^ 2 := by
  have eq : star u ⬝ᵥ vecMulVec (star e) e *ᵥ u =
      star (e ⬝ᵥ u) * (e ⬝ᵥ u) := by
    simp only [dotProduct, he_dot_rank, Pi.star_apply, star_sum, star_mul, Finset.sum_mul,
      mul_assoc]
  rw [eq, ← square_as_product, Complex.ofReal_re]

lemma he_eval_contract (u s : ι → ℂ) (A : Matrix ι ι ℂ) :
    star u ⬝ᵥ (A ⊙ vecMulVec (star s) s) *ᵥ u =
      star (u * s) ⬝ᵥ A *ᵥ (u * s) := by
  simp only [mulVec, dotProduct, hadamard_apply, vecMulVec_apply, Pi.star_apply,
    Pi.mul_apply, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [Fintype ι] in
lemma he_schur_rank (e f : ι → ℂ) :
    vecMulVec (star e) e ⊙ vecMulVec (star f) f = vecMulVec (star (e*f)) (e*f) := by
  ext i j
  simp only [hadamard_apply, vecMulVec_apply, Pi.star_apply, Pi.mul_apply, star_mul]
  ring

omit [Fintype ι] in
lemma he_sub_right (A B C : Matrix ι ι ℂ) :
    A ⊙ (B-C) = A ⊙ B - A ⊙ C := by
  ext i j
  exact mul_sub _ _ _

omit [Fintype ι] in
lemma he_sub_left (A B C : Matrix ι ι ℂ) :
    (A-B) ⊙ C = A ⊙ C - B ⊙ C := by
  ext i j
  exact sub_mul _ _ _

set_option maxHeartbeats 800000 in
lemma he_cs {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (v w : ι → ℂ) :
    ‖star v ⬝ᵥ A *ᵥ w‖ ^ 2 ≤
    (star v ⬝ᵥ A *ᵥ v).re * (star w ⬝ᵥ A *ᵥ w).re := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have aux (x y : ι → ℂ) :
      star x ⬝ᵥ (star B * B) *ᵥ y =
      inner ℂ (WithLp.toLp 2 (B *ᵥ x)) (WithLp.toLp 2 (B *ᵥ y)) := by
    rw [← mulVec_mulVec, dotProduct_mulVec _ _ (B *ᵥ y),
      star_eq_conjTranspose, vecMul_conjTranspose, star_star,
      EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [aux, aux, aux]
  have H (x : EuclideanSpace ℂ ι) : (inner ℂ x x).re = ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((↑‖x‖ : ℂ)^2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [H,H, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

lemma he_cs_at {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (u : ι → ℂ) (i : ι) :
    ‖(A *ᵥ u) i‖ ^ 2 ≤ (A i i).re * (star u ⬝ᵥ A *ᵥ u).re := by
  classical
  have z (x : ι → ℂ) : star (Pi.single i (1 : ℂ) : ι → ℂ) ⬝ᵥ x = x i := by
    simp [dotProduct, Pi.single_apply]
  have h := he_cs hA (Pi.single i 1) u
  rw [z,z] at h
  simpa [mulVec, dotProduct, Pi.single_apply] using h
end


section
variable {ι : Type} [Fintype ι]

/-- Joint spectral cost of two commuting rank-one projections. -/
lemma he_two_projections (M N X Y : Matrix ι ι ℂ) (u : ι → ℂ)
    (hx : (M-X).PosSemidef) (hy : (N-Y).PosSemidef) :
    (star u ⬝ᵥ (X ⊙ N) *ᵥ u).re + (star u ⬝ᵥ (M ⊙ Y) *ᵥ u).re ≤
    (star u ⬝ᵥ (M ⊙ N) *ᵥ u).re + (star u ⬝ᵥ (X ⊙ Y) *ᵥ u).re := by
  have h := he_nonneg (hx.hadamard hy) u
  simp only [he_sub_right, he_sub_left, he_eval_sub] at h
  linarith

lemma he_rank_positive (v : ι → ℂ) :
    (vecMulVec (star v) v).PosSemidef :=
  posSemidef_vecMulVec_star_self v

lemma he_missing (M N : Matrix ι ι ℂ) (e f : ι → ℂ)
    (hx : (M - vecMulVec (star e) e).PosSemidef)
    (hy : (N - vecMulVec (star f) f).PosSemidef) :
    (M ⊙ N - vecMulVec (star (e*f)) (e*f)).PosSemidef := by
  have hn := hy.add (he_rank_positive f)
  rw [sub_add_cancel] at hn
  have h := (hx.hadamard hn).add ((he_rank_positive e).hadamard hy)
  rw [he_sub_left, he_sub_right, he_schur_rank, sub_add_sub_cancel] at h
  exact h

set_option maxHeartbeats 800000 in
/-- If u is orthogonal to a distinguished unit vector, its component
on a second unit vector has squared norm at most the missing overlap.
We only require that the residual Gram matrix is positive. -/
lemma he_loss (K : Matrix ι ι ℂ) (u w : ι → ℂ) (i : ι)
    (hK : K.PosSemidef) (h : (K - vecMulVec (star w) w).PosSemidef)
    (hone : K i i = 1) (hz : (K *ᵥ u) i = 0)
    (ho : (982/1000 : ℝ)^4 ≤ ‖w i‖^2) :
    ‖w ⬝ᵥ u‖^2 ≤ (1 - (982/1000:ℝ)^4) * (star u ⬝ᵥ K *ᵥ u).re := by
  have hcs := he_cs_at h u i
  rw [he_eval_sub, he_eval_rank, sub_mulVec, Pi.sub_apply, hz, he_dot_rank, zero_sub, norm_neg, norm_mul,
    norm_star, mul_pow, Matrix.sub_apply, hone, vecMulVec_apply, Pi.star_apply,
    ← square_as_product, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hcs
  linarith only [hcs, mul_le_mul_of_nonneg_right ho (he_nonneg hK u)]

set_option maxHeartbeats 800000 in
lemma he_spectral_cost (M N : Matrix ι ι ℂ) (e f u : ι → ℂ) (i : ι)
    (hx : (M - vecMulVec (star e) e).PosSemidef)
    (hy : (N - vecMulVec (star f) f).PosSemidef)
    (hone : (M ⊙ N) i i = 1) (hz : ((M ⊙ N) *ᵥ u) i = 0)
    (ho : (982/1000 : ℝ)^4 ≤ ‖e i * f i‖^2) :
    (star u ⬝ᵥ (vecMulVec (star e) e ⊙ N) *ᵥ u).re +
    (star u ⬝ᵥ (M ⊙ vecMulVec (star f) f) *ᵥ u).re ≤
    (2 - (982/1000:ℝ)^4) * (star u ⬝ᵥ (M ⊙ N) *ᵥ u).re := by
  have hm := hx.add (he_rank_positive e)
  have hn := hy.add (he_rank_positive f)
  rw [sub_add_cancel] at hm hn
  have h1 := he_loss _ u (e*f) i (hm.hadamard hn) (he_missing M N e f hx hy) hone hz ho
  have h2 := he_two_projections M N _ _ u hx hy
  rw [he_schur_rank, he_eval_rank] at h2
  linarith

set_option maxHeartbeats 800000 in
/-- The two contractions target orthogonal subspaces on the complement
of the reference product. -/
lemma he_mass_cost (M N : Matrix ι ι ℂ) (p q u : ι → ℂ)
    (hx : (M - vecMulVec (star p) p).PosSemidef)
    (hy : (N - vecMulVec (star q) q).PosSemidef)
    (hz : (p*q) ⬝ᵥ u = 0) :
    (star (u*p) ⬝ᵥ N *ᵥ (u*p)).re + (star (u*q) ⬝ᵥ M *ᵥ (u*q)).re ≤
    (star u ⬝ᵥ (M ⊙ N) *ᵥ u).re := by
  have h := he_two_projections M N _ _ u hx hy
  rw [he_schur_rank, he_eval_rank, hz, norm_zero, sq, mul_zero, add_zero,
    hadamard_comm (vecMulVec (star p) p) N, he_eval_contract, he_eval_contract] at h
  exact h

/-- The numerical comparison in physical units. Here d=(E+r)/2+Z²/8
and a=Z². The constants require only the indicated one-body estimates. -/
lemma he_scalar (a d mass xm ym low high l r t s : ℝ)
    (ha : 0 ≤ a) (hd : d ≤ -(29/125)*a) (hm : 0 ≤ mass)
    (hcost : xm + ym ≤ mass)
    (hproj : low + high ≤ (2-(982/1000)^4)*mass)
    (hl : t ≤ l + d*mass + 3*a/8*low + a/16*xm)
    (hr : s ≤ r + d*mass + 3*a/8*high + a/16*ym) :
    t + s ≤ l + r := by
  linarith only [hl,hr, mul_le_mul_of_nonneg_left hcost ha, mul_le_mul_of_nonneg_left hproj ha,
    mul_le_mul_of_nonneg_right hd hm, mul_nonneg ha hm]

end


section
variable {ι : Type} [Fintype ι]

set_option maxHeartbeats 800000 in
/-- A one-body lower bound continues to hold for linear combinations of
products. Keep the cost on the contracted part and discard the orthogonal
remainder via the Schur product theorem. -/
lemma he_charge (M N A X : Matrix ι ι ℂ) (q u : ι → ℂ) (a d : ℝ)
    (hA : (A + (d : ℂ) • M + ((3*a/8 : ℝ) : ℂ) • X).PosSemidef)
    (hn : (N - vecMulVec (star q) q).PosSemidef) :
    (star (u*q) ⬝ᵥ (A + (d : ℂ) • M + ((3*a/8 : ℝ) : ℂ) • X) *ᵥ (u*q)).re ≤
    (star u ⬝ᵥ (A ⊙ N) *ᵥ u).re + d * (star u ⬝ᵥ (M ⊙ N) *ᵥ u).re +
        (3*a/8) * (star u ⬝ᵥ (X ⊙ N) *ᵥ u).re := by
  have h := he_nonneg (hA.hadamard hn) u
  rw [he_sub_right, he_eval_sub, he_eval_contract, add_hadamard,
    add_hadamard, smul_hadamard, smul_hadamard, he_eval_add, he_eval_add,
    he_eval_scale, he_eval_scale] at h
  exact sub_nonneg.mp h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Tensorize the two one-body inequalities on the complement of p ⊗ p.
The distinguished column i has x i = y i = p. We retain only the scalar
hypotheses actually used here. -/
lemma he_tensorize (M N A B : Matrix ι ι ℂ) (p q e f u : ι → ℂ) (i : ι)
    (a d k l : ℝ)
    (ha : 0 ≤ a) (hd : d ≤ -(29/125)*a)
    (hp : (M - vecMulVec (star p) p).PosSemidef)
    (hq : (N - vecMulVec (star q) q).PosSemidef)
    (he : (M - vecMulVec (star e) e).PosSemidef)
    (hf : (N - vecMulVec (star f) f).PosSemidef)
    (hA : (A + (d : ℂ) • M + ((3*a/8 : ℝ) : ℂ) • vecMulVec (star e) e).PosSemidef)
    (hB : (B + (d : ℂ) • N + ((3*a/8 : ℝ) : ℂ) • vecMulVec (star f) f).PosSemidef)
    (hone : (M ⊙ N) i i = 1)
    (hz : (p*q) ⬝ᵥ u = 0)
    (hrow : ((M ⊙ N) *ᵥ u) i = 0)
    (hov : (982/1000 : ℝ)^4 ≤ ‖e i * f i‖^2)
    (hk : k ≤ (star (u*q) ⬝ᵥ
      (A + (d : ℂ) • M + ((3*a/8 : ℝ) : ℂ) • vecMulVec (star e) e) *ᵥ (u*q)).re +
      a/16 * (star (u*q) ⬝ᵥ M *ᵥ (u*q)).re)
    (hl : l ≤ (star (u*p) ⬝ᵥ
      (B + (d : ℂ) • N + ((3*a/8 : ℝ) : ℂ) • vecMulVec (star f) f) *ᵥ (u*p)).re +
      a/16 * (star (u*p) ⬝ᵥ N *ᵥ (u*p)).re) :
    k + l ≤ (star u ⬝ᵥ (A ⊙ N) *ᵥ u).re + (star u ⬝ᵥ (M ⊙ B) *ᵥ u).re := by
  have h1 := he_charge M N A _ q u a d hA hq
  have h2 := he_charge N M B _ p u a d hB hp
  rw [hadamard_comm B M, hadamard_comm N M, hadamard_comm (vecMulVec (star f) f) M] at h2
  have hmass := he_mass_cost M N p q u hp hq hz
  rw [add_comm] at hmass
  have hs := he_spectral_cost M N e f u i he hf hone hrow hov
  have hm := hp.add (he_rank_positive p)
  have hn := hq.add (he_rank_positive q)
  rw [sub_add_cancel] at hm hn
  exact he_scalar _ _ _ _ _ _ _ _ _ _ _ ha hd (he_nonneg (hm.hadamard hn) u) hmass hs
    (hk.trans (add_le_add h1 le_rfl)) (hl.trans (add_le_add h2 le_rfl))
end


/-- The ordinary one-electron hydrogen gap. The right side of the form
bound amounts to retaining only the 1s projection and the n=2 energy. -/
def H1 : Prop :=
  let V := fun f : E3 → ℂ =>
    MemLp f 2 ∧ ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g
  ∀ Z : ℕ, 2 ≤ Z → Z ≤ 34 →
    let u := fun x : E3 => ((Real.sqrt ((Z : ℝ)^3 / Real.pi) *
      Real.exp (-(Z : ℝ) * ‖x‖) : ℝ) : ℂ)
    MemLp u 2 ∧ inner2 u u = 1 ∧
    ∀ f, V f →
      0 ≤ ((1 / 2 : ℝ) * dirichlet f - ∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2) +
        (Z : ℝ)^2 / 8 * (inner2 f f).re +
        3 * (Z : ℝ)^2 / 8 * ‖inner2 u f‖ ^ 2

/-- Two numbers at the restricted minimum. Both follow from a small
residual for a trial orbital by positivity on the density difference. -/
def H2 : Prop :=
  let V := fun f : E3 → ℂ =>
    MemLp f 2 ∧ ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g
  let ε := fun (Z : ℕ) (f : E3 → ℂ) =>
    (1 / 2 : ℝ) * dirichlet f - ∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2
  let E := fun (Z : ℕ) (p : E3 → ℂ) =>
    2 * ε Z p + ∫ x, ∫ y, ‖p x‖ ^ 2 * ‖p y‖ ^ 2 / dist x y
  ∀ Z : ℕ, 2 ≤ Z → Z ≤ 34 →
    let u := fun x : E3 => ((Real.sqrt ((Z : ℝ)^3 / Real.pi) *
      Real.exp (-(Z : ℝ) * ‖x‖) : ℝ) : ℂ)
    ∀ p, V p → inner2 p p = 1 →
      (∀ f, V f → inner2 f f = 1 → E Z p ≤ E Z f) →
      E Z p ≤ -(143/200) * (Z : ℝ)^2 ∧ 982/1000 ≤ ‖inner2 u p‖

/-- One-electron exchange on the orthogonal complement of p.
The kinetic energy in this estimate retains the extra spectral gap
above the second hydrogen shell. -/
def H3 : Prop :=
  let V := fun f : E3 → ℂ =>
    MemLp f 2 ∧ ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g
  let ε := fun (Z : ℕ) (f : E3 → ℂ) =>
    (1 / 2 : ℝ) * dirichlet f - ∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2
  let E := fun (Z : ℕ) (p : E3 → ℂ) =>
    2 * ε Z p + ∫ x, ∫ y, ‖p x‖ ^ 2 * ‖p y‖ ^ 2 / dist x y
  ∀ Z : ℕ, 2 ≤ Z → Z ≤ 34 →
    let u := fun x : E3 => ((Real.sqrt ((Z : ℝ)^3 / Real.pi) *
      Real.exp (-(Z : ℝ) * ‖x‖) : ℝ) : ℂ)
    ∀ p, V p → inner2 p p = 1 →
      (∀ f, V f → inner2 f f = 1 → E Z p ≤ E Z f) →
      ∀ f, V f → inner2 p f = 0 →
        (∫ x, ∫ y, star (f x * p y) * (p x * f y) / (dist x y : ℂ)).re ≤
          ε Z f + (Z : ℝ)^2 / 8 * (inner2 f f).re +
            3 * (Z : ℝ)^2 / 8 * ‖inner2 u f‖ ^ 2 +
            (Z : ℝ)^2 / 16 * (inner2 f f).re


/-! The one-body form on the exact weak-derivative domain. The elementary
test-function argument for addition follows the approach of @longvvy in
PR 398738. For uniqueness use the fundamental lemma for smooth tests. -/

set_option maxHeartbeats 800000 in
lemma he_grad_unique {f : (E3 → ℂ)} {g h : (Fin 3 → E3 → ℂ)}
    (hg : ∀ i, MemLp (g i) 2) (hh : ∀ i, MemLp (h i) 2)
    (ag : IsWeakGrad f g) (ah : IsWeakGrad f h) (i : Fin 3) :
    g i =ᵐ[volume] h i := by
  apply ae_eq_of_integral_contDiff_smul_eq ((hg i).locallyIntegrable (by norm_num))
    ((hh i).locallyIntegrable (by norm_num))
  intro φ hφ hs
  have t : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have e := neg_injective ((ag φ t hs i).symm.trans (ah φ t hs i))
  simpa only [Complex.real_smul, mul_comm] using e

set_option maxHeartbeats 800000 in
lemma he_dir {f : (E3 → ℂ)} {g : (Fin 3 → E3 → ℂ)}
    (_hf : MemLp f 2) (hg : ∀ i, MemLp (g i) 2) (ag : IsWeakGrad f g) :
    dirichlet f = ∑ i, (inner2 (g i) (g i)).re := by
  simp_rw [inner_self_mass, Complex.ofReal_re]
  unfold dirichlet
  let v : ℝ := ∑ i, ∫ x, ‖g i x‖ ^ 2
  have h : {e | ∃ w : (Fin 3 → E3 → ℂ), (∀ i, MemLp (w i) 2) ∧ IsWeakGrad f w ∧
      e = ∑ i, ∫ x, ‖w i x‖ ^ 2} = {v} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, hu, rfl⟩
      apply Finset.sum_congr rfl
      intro i _
      apply integral_congr_ae
      filter_upwards [he_grad_unique hw hg hu ag i] with x hx
      rw [hx]
    · rintro rfl
      exact ⟨g, hg, ag, rfl⟩
  rw [h, csInf_singleton]

set_option maxHeartbeats 800000 in
lemma he_grad_linear {f h : (E3 → ℂ)} {g k : (Fin 3 → E3 → ℂ)}
    (hf : MemLp f 2) (hg : ∀ i, MemLp (g i) 2) (ag : IsWeakGrad f g)
    (hh : MemLp h 2) (hk : ∀ i, MemLp (k i) 2) (ak : IsWeakGrad h k)
    (c : ℂ) : IsWeakGrad (f + c • h) (g + c • k) := by
  intro φ hp hs i
  let d : (E3 → ℂ) := fun x => (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ)
  let a : (E3 → ℂ) := fun x => (φ x : ℂ)
  have ha : MemLp a 2 :=
    (Complex.continuous_ofReal.comp hp.continuous).memLp_of_hasCompactSupport
      (hs.comp_left Complex.ofReal_zero)
  have hd : MemLp d 2 := by
    have hc : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
      (hp.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hu : HasCompactSupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
      HasCompactSupport.of_support_subset_isCompact (hs.fderiv ℝ) fun x hx =>
        subset_tsupport (fderiv ℝ φ) fun h0 => hx (by simp [h0])
    exact (Complex.continuous_ofReal.comp hc).memLp_of_hasCompactSupport
      (hu.comp_left Complex.ofReal_zero)
  have lin {u v w : (E3 → ℂ)} (hu : MemLp u 2) (hv : MemLp v 2) (hw : MemLp w 2) :
      (∫ x, (u x + c * v x) * w x) = (∫ x, u x * w x) + c * ∫ x, v x * w x := by
    simp_rw [add_mul, mul_assoc]
    rw [← integral_const_mul]
    exact integral_add (hu.integrable_mul hw) ((hv.integrable_mul hw).const_mul c)
  change (∫ x, (f x + c * h x) * d x) = -(∫ x, (g i x + c * k i x) * a x)
  rw [lin hf hh hd, lin (hg i) (hk i) ha]
  have af : (∫ x, f x * d x) = -(∫ x, g i x * a x) := ag φ hp hs i
  have ah : (∫ x, h x * d x) = -(∫ x, k i x * a x) := ak φ hp hs i
  rw [af,ah]
  ring

lemma he_zero : OMA.S_helium_hartree_fock_ground_state_unique.H1 0 := by
  refine ⟨MemLp.zero, 0, fun _ => MemLp.zero, ?_⟩
  intro φ _ _ i
  simp

lemma he_combine {f h : (E3 → ℂ)} (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hh : OMA.S_helium_hartree_fock_ground_state_unique.H1 h) (c : ℂ) :
    OMA.S_helium_hartree_fock_ground_state_unique.H1 (f + c • h) := by
  obtain ⟨uf, g, hg, ag⟩ := hf
  obtain ⟨uh, k, hk, ak⟩ := hh
  exact ⟨uf.add (uh.const_mul c), g + c • k, fun i => (hg i).add ((hk i).const_mul c),
    he_grad_linear uf hg ag uh hk ak c⟩

lemma he_scale {f : (E3 → ℂ)} (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (c : ℂ) :
    OMA.S_helium_hartree_fock_ground_state_unique.H1 (c • f) := by
  simpa only [zero_add] using he_combine he_zero hf c

set_option maxHeartbeats 800000 in
lemma he_inner_lin {f h k : (E3 → ℂ)} (hf : MemLp f 2) (hh : MemLp h 2)
    (hk : MemLp k 2) (c : ℂ) :
    inner2 f (h + c • k) = inner2 f h + c * inner2 f k := by
  unfold inner2
  have h : (fun x => star (f x) * ((h + c • k) x)) =
      fun x => star (f x) * h x + c * (star (f x) * k x) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, ← integral_const_mul]
  exact integral_add (hf.star.integrable_mul hh) ((hf.star.integrable_mul hk).const_mul c)

lemma he_inner_ae {f h k : (E3 → ℂ)} (e : h =ᵐ[volume] k) :
    inner2 f h = inner2 f k := by
  apply integral_congr_ae
  filter_upwards [e] with x hx
  rw [hx]

lemma he_select :
    ∃ g : (E3 → ℂ) → (Fin 3 → E3 → ℂ), ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f →
      (∀ i, MemLp (g f i) 2) ∧ IsWeakGrad f (g f) := by
  classical
  let g (f : (E3 → ℂ)) := if hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f then hf.2.choose else 0
  refine ⟨g, fun f hf => ?_⟩
  simp only [g, dif_pos hf]
  exact hf.2.choose_spec

lemma he_root_integrable {α : Type} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ} {f : α → ℂ} (hw : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hf : AEStronglyMeasurable f μ) (hi : Integrable (fun x => w x * ‖f x‖^2) μ) :
    MemLp (fun x => (Real.sqrt (w x) : ℂ) * f x) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    (((Complex.continuous_ofReal.measurable.comp hw.sqrt).aestronglyMeasurable).mul hf)).mpr
  change Integrable (fun x => ‖(Real.sqrt (w x) : ℂ) * f x‖ ^ 2) μ
  simpa only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hn _)] using hi


set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Polarize the actual one-electron form. Uniqueness is used only
for the weak gradient. The nuclear term is a weighted L² pairing. -/
lemma he_atomic (Z : ℕ)
    (hn : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → Integrable (fun x => (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2)) :
    ∃ K : (E3 → ℂ) → (E3 → ℂ) → ℂ,
    (∀ f g, K g f = star (K f g)) ∧
    (∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ c : ℂ,
        K f (g+c • h) = K f g + c*K f h) ∧
    ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f →
      K f f = (((1 / 2 : ℝ) * dirichlet f - ∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨D, hD⟩ := he_select
  let w := fun x : E3 => (Z : ℝ) / ‖x‖
  let W (f : (E3 → ℂ)) := fun x => (Real.sqrt (w x) : ℂ) * f x
  have hw (x) : 0 ≤ w x := div_nonneg (Nat.cast_nonneg Z) (norm_nonneg x)
  have hm (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) : MemLp (W f) 2 :=
    he_root_integrable (measurable_const.div measurable_norm) hw hf.1.aestronglyMeasurable (hn f hf)
  refine ⟨fun f g => (1/2 : ℂ) * (∑ i, inner2 (D f i) (D g i)) - inner2 (W f) (W g),
      ?_, ?_, ?_⟩
  · intro f g
    simp only [star_sub, star_mul, star_sum, ← inner_flip, star_div₀, star_one, star_ofNat]
    ring
  · intro f g h hf hg hh c
    have hgm := hD g hg
    have hhm := hD h hh
    have hsm := hD _ (he_combine hg hh c)
    have he (i : Fin 3) :
        D (g+c • h) i =ᵐ[volume] D g i + c • D h i :=
      he_grad_unique hsm.1 (fun j => (hgm.1 j).add ((hhm.1 j).const_mul c)) hsm.2
        (he_grad_linear hg.1 hgm.1 hgm.2 hh.1 hhm.1 hhm.2 c) i
    have hwc : W (g+c • h) = W g + c • W h := by
      funext x
      simp only [W, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hd (i : Fin 3) :
        inner2 (D f i) (D (g+c • h) i) =
          inner2 (D f i) (D g i) + c * inner2 (D f i) (D h i) := by
      rw [he_inner_ae (he i), he_inner_lin ((hD f hf).1 i) (hgm.1 i) (hhm.1 i)]
    simp only [hd, hwc, he_inner_lin (hm f hf) (hm g hg) (hm h hh), Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  · intro f hf
    have hw2 : inner2 (W f) (W f) =
        ((∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_mass]
      simp only [W, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (hw _), w]
    dsimp only
    rw [hw2, he_dir hf.1 (hD f hf).1 (hD f hf).2]
    simp only [inner_self_mass, Complex.ofReal_re, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]


section
variable {ι : Type} [Fintype ι]

set_option maxHeartbeats 800000 in
lemma he_sum_v (x : ι → (E3 → ℂ)) (hx : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i)) (c : ι → ℂ) :
    OMA.S_helium_hartree_fock_ground_state_unique.H1 (∑ i, c i • x i) := by
  classical
  suffices ∀ s : Finset ι, OMA.S_helium_hartree_fock_ground_state_unique.H1 (∑ i ∈ s, c i • x i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using he_zero
  | @insert i s h hs =>
    rw [Finset.sum_insert h, add_comm]
    exact he_combine hs (hx i) (c i)

set_option maxHeartbeats 800000 in
lemma he_sum_fun (b : (E3 → ℂ) → ℂ)
    (hb : ∀ g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ t : ℂ, b (g + t • h) = b g + t * b h)
    (x : ι → (E3 → ℂ)) (hx : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i)) (c : ι → ℂ) :
    b (∑ i, c i • x i) = (fun i => b (x i)) ⬝ᵥ c := by
  classical
  have hz := hb 0 0 he_zero he_zero 1
  simp only [one_smul, add_zero, one_mul] at hz
  have hb0 : b 0 = 0 := add_left_cancel (show b 0 + b 0 = b 0 + 0 by rw [← hz, add_zero])
  have step (s : Finset ι) : OMA.S_helium_hartree_fock_ground_state_unique.H1 (∑ i ∈ s, c i • x i) ∧
      b (∑ i ∈ s, c i • x i) = ∑ i ∈ s, b (x i) * c i := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, he_zero, hb0, and_self]
    | @insert i s hi hs =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (c i • x i)]
      exact ⟨he_combine hs.1 (hx i) _, by rw [hb _ _ hs.1 (hx i), hs.2]; ring⟩
  exact (step _).2

lemma he_sum_ip {p : (E3 → ℂ)} (hp : MemLp p 2) (x : ι → (E3 → ℂ)) (hx : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i))
    (c : ι → ℂ) :
    inner2 p (∑ i, c i • x i) = (fun i => inner2 p (x i)) ⬝ᵥ c :=
  he_sum_fun (inner2 p) (fun _ _ hg hh => he_inner_lin hp hg.1 hh.1) x hx c

set_option maxHeartbeats 800000 in
/-- A diagonal quadratic form on a finite linear combination is a
quadratic form for a finite matrix, without a linear independence assumption. -/
lemma he_dm (B : (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (hb : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → B g f = star (B f g))
    (hl : ∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ, B f (g+z • h) = B f g + z * B f h)
    (x : ι → (E3 → ℂ)) (hx : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i)) (c : ι → ℂ) :
    star c ⬝ᵥ (Matrix.of fun i j => B (x i) (x j)) *ᵥ c =
      B (∑ i, c i • x i) (∑ i, c i • x i) := by
  let y := ∑ i, c i • x i
  have hy : OMA.S_helium_hartree_fock_ground_state_unique.H1 y := he_sum_v x hx c
  have hfun (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) :
      B f y = (fun i => B f (x i)) ⬝ᵥ c :=
    he_sum_fun _ (fun g h => hl f g h hf) x hx c
  change _ = B y y
  conv_rhs => rw [hb y y hy hy, hfun y hy]
  simp only [dotProduct, star_sum, star_mul, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hri : ((Matrix.of fun i j => B (x i) (x j)) *ᵥ c) i =
      B (x i) y := (hfun _ (hx i)).symm
  rw [hri, hb y (x i) hy (hx i)]

lemma he_dm_ip (x : ι → (E3 → ℂ)) (hx : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i)) (c : ι → ℂ) :
    star c ⬝ᵥ (Matrix.of fun i j => inner2 (x i) (x j)) *ᵥ c =
      inner2 (∑ i, c i • x i) (∑ i, c i • x i) :=
  he_dm inner2 (fun f g _ _ => inner_flip f g)
    (fun _ _ _ hf hg hh => he_inner_lin hf.1 hg.1 hh.1) x hx c

set_option maxHeartbeats 800000 in
lemma he_matrix_real {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (c : ι → ℂ) : (star c ⬝ᵥ M *ᵥ c).im = 0 := by
  have h : star (star c ⬝ᵥ M *ᵥ c) = star c ⬝ᵥ M *ᵥ c := by
    simp only [mulVec, dotProduct, star_sum, star_mul, star_star, Finset.mul_sum,
      Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [IsHermitian.ext_iff.mp hM i j]
    ring
  have t := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at t
  linarith

lemma he_real_psd {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (h : ∀ c : ι → ℂ, 0 ≤ (star c ⬝ᵥ M *ᵥ c).re) : M.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg hM fun c =>
    Complex.nonneg_iff.mpr ⟨h c, (he_matrix_real hM c).symm⟩

omit [Fintype ι] in
lemma he_ip_matrix (x : ι → (E3 → ℂ)) :
    (Matrix.of fun i j => inner2 (x i) (x j)).IsHermitian :=
  IsHermitian.ext fun i j => (inner_flip (x j) (x i)).symm

set_option maxHeartbeats 800000 in
lemma he_defect_psd (x : ι → (E3 → ℂ)) (hx : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i))
    (p : (E3 → ℂ)) (hp : MemLp p 2) (hu : inner2 p p = 1) :
    let v := fun i => inner2 p (x i)
    (Matrix.of (fun i j => inner2 (x i) (x j)) - vecMulVec (star v) v).PosSemidef := by
  intro v
  apply he_real_psd ((he_ip_matrix x).sub (he_rank_positive v).isHermitian)
  intro c
  rw [he_eval_sub, he_eval_rank, he_dm_ip x hx, sub_nonneg]
  have hb := (projection_test hp hu (he_sum_v x hx c).1).1
  rw [he_sum_ip hp x hx] at hb
  exact hb

end


lemma he_real_star (s : ℝ) : star (s : ℂ) = s := by simp

section
variable {ι : Type} [Fintype ι]

set_option maxHeartbeats 800000 in
/-- Convert the one-body assumptions to the two finite matrices used by
the tensor bound, including the exact diagonal on every combination. -/
lemma he_form (A : (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (hA : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → A g f = star (A f g))
    (hlin : ∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ, A f (g+z • h) = A f g + z * A f h)
    (x : ι → (E3 → ℂ)) (hx : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i)) (u : (E3 → ℂ)) (hu : MemLp u 2)
    (d a : ℝ)
    (ha : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → 0 ≤ (A f f).re + d*(inner2 f f).re + 3*a/8 * ‖inner2 u f‖^2) :
    let M := Matrix.of (fun i j => inner2 (x i) (x j))
    let e := fun i => inner2 u (x i)
    let C := Matrix.of (fun i j => A (x i) (x j)) +
      (d : ℂ) • M + ((3*a/8 : ℝ) : ℂ) • vecMulVec (star e) e
    C.PosSemidef ∧ ∀ c : ι → ℂ,
      let f := ∑ i, c i • x i
      (star c ⬝ᵥ C *ᵥ c).re =
        (A f f).re + d*(inner2 f f).re + 3*a/8*‖inner2 u f‖^2 := by
  intro M e C
  have diag (c : ι → ℂ) :
      let f := ∑ i, c i • x i
      (star c ⬝ᵥ C *ᵥ c).re =
        (A f f).re + d*(inner2 f f).re + 3*a/8*‖inner2 u f‖^2 := by
    dsimp only [C, M, e]
    rw [he_eval_add, he_eval_add, he_eval_scale, he_eval_scale, he_dm A hA hlin x hx,
      he_dm_ip x hx, he_eval_rank, he_sum_ip hu x hx]
  refine ⟨he_real_psd ?_ (fun c => (diag c).symm ▸ ha _ (he_sum_v x hx c)), diag⟩
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [C, M, e, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, star_add, star_mul, he_real_star,
    ← hA _ _ (hx j) (hx i), ← inner_flip]
  ring

/-- The contraction by p in one factor produces a single orbital in the
orthogonal complement of p in the other factor. -/
lemma he_take (x : ι → (E3 → ℂ)) (hx : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i))
    (p : (E3 → ℂ)) (hp : MemLp p 2) (y c : ι → ℂ)
    (hz : ((fun i => inner2 p (x i)) * y) ⬝ᵥ c = 0) :
    inner2 p (∑ i, (c*y) i • x i) = 0 := by
  rw [he_sum_ip hp x hx]
  refine Eq.trans ?_ hz
  simp only [dotProduct, Pi.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- In the normalization of the project the chosen gap is Z²/1000. -/
lemma he_shift {E a : ℝ} (h : E ≤ -(143/200)*a) :
    (E+a/1000)/2 + a/8 ≤ -(29/125)*a := by
  linarith

set_option maxHeartbeats 800000 in
lemma he_shift_form (K : (E3 → ℂ) → (E3 → ℂ) → ℂ) (d : ℝ)
    (hk : ∀ f g, K g f = star (K f g))
    (hl : ∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ,
        K f (g+z • h) = K f g + z * K f h) :
    let A := fun f g => K f g - (d : ℂ) * inner2 f g
    (∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → A g f = star (A f g)) ∧
    (∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ,
        A f (g+z • h) = A f g + z * A f h) ∧
    ∀ f, (A f f).re = (K f f).re - d * (inner2 f f).re := by
  dsimp only
  refine ⟨?_, ?_, fun f => by rw [Complex.sub_re, Complex.re_ofReal_mul]⟩
  · intro f g _ _
    rw [hk f g, inner_flip f g, star_sub, star_mul, he_real_star]
    ring
  · intro f g h hf hg hh z
    rw [hl _ _ _ hf hg hh, he_inner_lin hf.1 hg.1 hh.1]
    ring

end

/-! The repulsion form is the ordinary Gram form of weighted products
on six-dimensional space. This also handles its singular kernel on the
diagonal, where the integral conventions give a value of zero. -/

lemma he_root_mul (a b : ℂ) (d : ℝ) (hd : 0 ≤ d) :
    star ((Real.sqrt d : ℂ) * a) * ((Real.sqrt d : ℂ) * b) = (d : ℂ) * (star a * b) := by
  rw [star_mul, he_real_star]
  calc
    _ = ((Real.sqrt d : ℂ)^2) * (star a * b) := by ring
    _ = _ := by rw [← Complex.ofReal_pow, Real.sq_sqrt hd]

lemma he_root_sq (a : ℂ) (d : ℝ) (hd : 0 ≤ d) :
    ‖(Real.sqrt d : ℂ) * a‖^2 = d*‖a‖^2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hd]

set_option maxHeartbeats 800000 in
lemma he_weight (f g : (E3 → ℂ)) (hf : MemLp f 2) (hg : MemLp g 2)
    (hi : Integrable (fun z : E3 × E3 => ‖f z.1‖^2 * ‖g z.2‖^2 / dist z.1 z.2)
      (volume.prod volume)) :
    MemLp (fun z : E3 × E3 =>
      (Real.sqrt ((dist z.1 z.2)⁻¹) : ℂ) * (f z.1 * g z.2)) 2 (volume.prod volume) := by
  refine he_root_integrable (w := fun z : E3 × E3 => (dist z.1 z.2)⁻¹)
    (f := fun z => f z.1 * g z.2) (measurable_fst.dist measurable_snd).inv
    (fun _ => inv_nonneg.mpr dist_nonneg) ?_ ?_
  · exact hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd
  · simpa only [norm_mul, mul_pow, div_eq_mul_inv, mul_comm (dist _ _)⁻¹] using hi

lemma he_L_real {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (f : Ω → ℂ) :
    ((∫ z, star (f z) * f z ∂μ) : ℂ).re = ∫ z, ‖f z‖ ^ 2 ∂μ := by
  simp_rw [← square_as_product, integral_complex_ofReal, Complex.ofReal_re]

lemma he_L_cross {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (f g : Ω → ℂ) :
    (∫ z, star (g z) * f z ∂μ) = star (∫ z, star (f z) * g z ∂μ) := by
  rw [Complex.star_def, ← integral_conj]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [starRingEnd_apply, star_mul, star_star]

set_option maxHeartbeats 800000 in
lemma he_L_add {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g h : Ω → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) (c : ℂ) :
    (∫ z, star (f z) * ((g+c • h) z) ∂μ) = (∫ z, star (f z) * g z ∂μ) +
      c * ∫ z, star (f z) * h z ∂μ := by
  have hw : (fun z => star (f z) * ((g+c • h) z)) =
      fun z => star (f z) * g z + c * (star (f z) * h z) := by
    funext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hw, ← integral_const_mul]
  exact integral_add (hf.star.integrable_mul hg) ((hf.star.integrable_mul hh).const_mul c)

set_option maxHeartbeats 800000 in
lemma he_young {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p f : Ω → ℂ} (hp : MemLp p 2 μ) (hf : MemLp f 2 μ) (c : ℂ) :
    2 * (star c * ∫ z, star (p z) * f z ∂μ).re -
      ‖c‖^2 * (∫ z, star (p z) * p z ∂μ).re ≤ ∫ z, ‖f z‖^2 ∂μ := by
  have hc : Integrable (fun z => star c * (star (p z) * f z)) μ :=
    (hp.star.integrable_mul hf).const_mul _
  have hr : Integrable (fun z => (star c * (star (p z) * f z)).re) μ := hc.re
  have hre : (∫ z, (star c * (star (p z) * f z)).re ∂μ) =
      (∫ z, star c * (star (p z) * f z) ∂μ).re := integral_re hc
  have hps : Integrable (fun z => ‖p z‖^2) μ := hp.norm.integrable_sq
  rw [he_L_real, ← integral_const_mul, ← hre, ← integral_const_mul,
    ← integral_const_mul, ← integral_sub (hr.const_mul (2:ℝ)) (hps.const_mul _)]
  refine integral_mono (Integrable.sub (hr.const_mul (2:ℝ))
    (hps.const_mul _)) hf.norm.integrable_sq (fun z => ?_)
  change 2 * (star c * (star (p z) * f z)).re - ‖c‖^2 * ‖p z‖^2 ≤ ‖f z‖^2
  have h := Complex.re_le_norm (star c * (star (p z) * f z))
  rw [norm_mul, norm_mul, norm_star, norm_star] at h
  nlinarith only [h, sq_nonneg (‖c‖ * ‖p z‖ - ‖f z‖)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma he_pair (hn : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g →
    Integrable (fun z : E3 × E3 => ‖f z.1‖^2 * ‖g z.2‖^2 / dist z.1 z.2)
      (volume.prod volume)) :
    ∃ C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ,
    (∀ f g h k, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k →
      C f g h k = ∫ x, ∫ y, star (f x * g y) * (h x * k y) / (dist x y : ℂ)) ∧
    (∀ f g h k, C h k f g = star (C f g h k)) ∧
    (∀ f g h k, C g f k h = C f g h k) ∧
    (∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g (h+t • k) l = C f g h l + t * C f g k l) ∧
    (∀ p, OMA.S_helium_hartree_fock_ground_state_unique.H1 p →
      (C p p p p).re = ∫ x, ∫ y, ‖p x‖^2 * ‖p y‖^2 / dist x y) ∧
    (∀ p f g h k, OMA.S_helium_hartree_fock_ground_state_unique.H1 p → OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → ∀ z : ℂ,
      2 * (star z * (C p p f g - C p p h k)).re - ‖z‖^2 * (C p p p p).re ≤
        ∫ x, ∫ y, ‖f x * g y - h x * k y‖ ^ 2 / dist x y) := by
  let μ : Measure (E3 × E3) := volume.prod volume
  let w := fun z : E3 × E3 => (dist z.1 z.2)⁻¹
  let U (f g : (E3 → ℂ)) (z : E3 × E3) :=
    (Real.sqrt (w z) : ℂ) * (f z.1 * g z.2)
  let C (f g h k : (E3 → ℂ)) := ∫ z, star (U f g z) * U h k z ∂μ
  have hw (z) : 0 ≤ w z := inv_nonneg.mpr dist_nonneg
  have hm (f g) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) : MemLp (U f g) 2 μ :=
    he_weight f g hf.1 hg.1 (hn f g hf hg)
  have hd (f g h k) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) (hh : OMA.S_helium_hartree_fock_ground_state_unique.H1 h) (hk : OMA.S_helium_hartree_fock_ground_state_unique.H1 k) :
      C f g h k = ∫ x, ∫ y, star (f x * g y) * (h x * k y) / (dist x y : ℂ) := by
    have hi : Integrable (fun z => star (U f g z) * U h k z) (volume.prod volume) :=
      (hm f g hf hg).star.integrable_mul (hm h k hh hk)
    unfold C μ
    rw [integral_prod _ hi]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => integral_congr_ae ?_
    refine Eventually.of_forall fun y => ?_
    dsimp only [U]
    rw [he_root_mul _ _ _ (hw _)]
    dsimp only [w]
    rw [Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  refine ⟨C, hd, fun _ _ _ _ => he_L_cross _ _, ?_, ?_, ?_, ?_⟩
  · intro f g h k
    unfold C μ
    rw [← integral_prod_swap (μ := (volume : Measure E3)) (ν := (volume : Measure E3))
      (fun z => star (U f g z) * U h k z)]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    dsimp only [U, w, Prod.fst_swap, Prod.snd_swap]
    rw [dist_comm z.2 z.1, mul_comm (f z.2), mul_comm (h z.2)]
  · intro f g h k l hf hg hh hk hl t
    have hu : U (h+t • k) l = U h l + t • U k l := by
      funext z
      dsimp only [U, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    unfold C
    rw [hu]
    exact he_L_add (hm f g hf hg) (hm h l hh hl) (hm k l hk hl) t
  · intro p hp
    unfold C
    rw [he_L_real]
    have hi : Integrable (fun z => ‖U p p z‖^2) (volume.prod volume) :=
      (hm p p hp hp).norm.integrable_sq
    unfold μ
    rw [integral_prod _ hi]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => integral_congr_ae ?_
    refine Eventually.of_forall fun y => ?_
    dsimp only [U]
    rw [he_root_sq _ _ (hw _), norm_mul, mul_pow]
    dsimp only [w]
    rw [div_eq_mul_inv, mul_comm]
  · intro p f g h k hp hf hg hh hk z
    have hf1 := hm f g hf hg
    have hf2 := hm h k hh hk
    have hpp := hm p p hp hp
    have ht := he_young hpp (hf1.sub hf2) z
    have sub : (∫ y, star (U p p y) * ((U f g - U h k) y) ∂μ) =
        C p p f g - C p p h k := by
      simp only [Pi.sub_apply, mul_sub, C]
      exact integral_sub (hpp.star.integrable_mul hf1) (hpp.star.integrable_mul hf2)
    rw [sub] at ht
    refine ht.trans_eq ?_
    have hi : Integrable (fun a => ‖(U f g - U h k) a‖^2) (volume.prod volume) :=
      (hf1.sub hf2).norm.integrable_sq
    unfold μ
    rw [integral_prod _ hi]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => integral_congr_ae ?_
    refine Eventually.of_forall fun y => ?_
    dsimp only [U, Pi.sub_apply]
    rw [← mul_sub, he_root_sq _ _ (hw _)]
    dsimp only [w]
    rw [div_eq_mul_inv, mul_comm]

/-- The same relation in the second ket slot. -/
lemma he_lin2 (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (hs : ∀ f g h k, C g f k h = C f g h k)
    (hl : ∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g (h+t • k) l = C f g h l + t * C f g k l) :
    ∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g l (h+t • k) = C f g l h + t * C f g l k := by
  intro f g h k l hf hg hh hk hu t
  rw [hs g f, hl _ _ _ _ _ hg hf hh hk hu, hs f g l h, hs f g l k]

/-! Constrained variation. First homogenize the restricted problem.
We multiply by the square of the squared norm before differentiating. -/

lemma he_line_smul (b : (E3 → ℂ) → ℂ)
    (h : ∀ g k, OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → ∀ t : ℂ, b (g+t • k) = b g + t*b k)
    (g) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) (t : ℂ) : b (t • g) = t * b g := by
  have x := h 0 0 he_zero he_zero 1
  simp only [one_smul, add_zero, one_mul] at x
  have hb : b 0 = 0 := add_left_cancel (show b 0 + b 0 = b 0 + 0 by rw [← x, add_zero])
  simpa only [zero_add, hb] using h 0 g he_zero hg t

set_option maxHeartbeats 800000 in
lemma he_smul_pair (A : (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (ha : ∀ f g, A g f = star (A f g))
    (hl : ∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ, A f (g+z • h) = A f g + z * A f h)
    (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (c : ℝ) :
    A ((c : ℂ) • f) ((c : ℂ) • f) = ((c^2 : ℝ) : ℂ) * A f f := by
  have h1 (g) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) (a : ℂ) : A g (a • f) = a * A g f :=
    he_line_smul (A g) (fun k l => hl g k l hg) f hf a
  rw [h1 _ (he_scale hf _), ha f, h1 _ hf, star_mul, he_real_star,
    ← ha f f, Complex.ofReal_pow]
  ring

set_option maxHeartbeats 800000 in
lemma he_smul_four (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (hc : ∀ f g h k, C h k f g = star (C f g h k))
    (hs : ∀ f g h k, C g f k h = C f g h k)
    (hl : ∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g (h+t • k) l = C f g h l + t * C f g k l)
    (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (c : ℝ) :
    let v := (c : ℂ) • f
    C v v v v = ((c^4 : ℝ) : ℂ) * C f f f f := by
  intro v
  have hv : OMA.S_helium_hartree_fock_ground_state_unique.H1 v := he_scale hf _
  have h1 (x y) (hx : OMA.S_helium_hartree_fock_ground_state_unique.H1 x) (hy : OMA.S_helium_hartree_fock_ground_state_unique.H1 y) :
      C x y v v = (c : ℂ)^2 * C x y f f := by
    have k1 : C x y v v = (c : ℂ) * C x y f v :=
      he_line_smul (fun w => C x y w v)
        (fun g h hg hh => hl x y g h v hx hy hg hh hv) f hf _
    have k2 : C x y f v = (c : ℂ) * C x y f f :=
      he_line_smul (C x y f)
        (fun g h hg hh => he_lin2 C hs hl x y g h f hx hy hg hh hf) f hf _
    rw [k1,k2,sq,mul_assoc]
  rw [h1 v v hv hv, hc f f, h1 f f hf hf, star_mul, star_pow, he_real_star,
    ← hc f f f f, Complex.ofReal_pow]
  ring

set_option maxHeartbeats 800000 in
lemma he_homogeneous (K : (E3 → ℂ) → (E3 → ℂ) → ℂ) (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (hk : ∀ f g, K g f = star (K f g))
    (hkl : ∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ, K f (g+z • h) = K f g + z * K f h)
    (hc : ∀ f g h k, C h k f g = star (C f g h k))
    (hs : ∀ f g h k, C g f k h = C f g h k)
    (hl : ∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g (h+t • k) l = C f g h l + t * C f g k l)
    (E : ℝ)
    (he : ∀ u, OMA.S_helium_hartree_fock_ground_state_unique.H1 u → inner2 u u = 1 → E ≤ 2 * (K u u).re + (C u u u u).re)
    (w) (hw : OMA.S_helium_hartree_fock_ground_state_unique.H1 w) (hm : 0 < (inner2 w w).re) :
    E * (inner2 w w).re^2 ≤ 2 * (K w w).re * (inner2 w w).re + (C w w w w).re := by
  let m := (inner2 w w).re
  let c := (Real.sqrt m)⁻¹
  have mpos : 0 < m := hm
  have e2 : c^2 = m⁻¹ := by unfold c; rw [inv_pow, Real.sq_sqrt mpos.le]
  have e4 : c^4 = (m^2)⁻¹ := by rw [show (4:ℕ) = 2*2 by rfl, pow_mul, e2, inv_pow]
  have hn : inner2 ((c:ℂ) • w) ((c:ℂ) • w) = 1 := by
    rw [he_smul_pair inner2 inner_flip (fun _ _ _ hf hg hh =>
      he_inner_lin hf.1 hg.1 hh.1) w hw c, e2]
    have hh : inner2 w w = (m:ℂ) := by
      dsimp only [m]
      rw [inner_self_mass, Complex.ofReal_re]
    rw [hh, ← Complex.ofReal_mul, inv_mul_cancel₀ mpos.ne', Complex.ofReal_one]
  have h := he _ (he_scale hw _) hn
  have sc := he_smul_four C hc hs hl w hw c
  dsimp only at sc
  rw [he_smul_pair K hk hkl w hw c, sc, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    e2, e4] at h
  change E * m^2 ≤ 2 * _ * m + _
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg m)).trans_eq ?_
  field_simp

set_option maxHeartbeats 800000 in
lemma he_diff_exists (a b c d e : ℝ) :
    HasDerivAt (fun t : ℝ => a+t*(b+t*(c+t*(d+t*e)))) b 0 := by
  have ha := hasDerivAt_const (0 : ℝ) a
  have hb := hasDerivAt_const (0 : ℝ) b
  have hc := hasDerivAt_const (0 : ℝ) c
  have hd := hasDerivAt_const (0 : ℝ) d
  have he := hasDerivAt_const (0 : ℝ) e
  have ht := hasDerivAt_id' (0 : ℝ)
  have hu := ha.add (ht.mul (hb.add (ht.mul (hc.add (ht.mul (hd.add (ht.mul he)))))))
  simp only [Pi.add_apply, Pi.mul_apply, zero_mul, mul_zero, one_mul, zero_add, add_zero] at hu
  exact hu

lemma he_diff_two (a b c : ℝ) :
    HasDerivAt (fun t : ℝ => a+t*(b+t*c)) b 0 := by
  simpa using he_diff_exists a b c 0 0

set_option maxHeartbeats 800000 in
lemma he_stationary (m k d : ℝ → ℝ) (m' k' d' : ℝ)
    (hm : HasDerivAt m (2*m') 0) (hk : HasDerivAt k (2*k') 0)
    (hd : HasDerivAt d (4*d') 0)
    (h1 : m 0 = 1)
    (he : ∀ t, 0 < m t → (2 * k 0 + d 0) * m t ^ 2 ≤ 2 * k t * m t + d t) :
    k' + d' = (k 0 + d 0) * m' := by
  have hw : IsLocalMin (fun t => 2*k t*m t + d t - (2*k 0+d 0)*(m t)^2) 0 := by
    have ht := hm.continuousAt.eventually (lt_mem_nhds (show (0:ℝ) < m 0 by rw [h1]; norm_num))
    filter_upwards [ht] with t ht
    rw [h1]
    linarith only [he t ht]
  have hdif := (((hk.const_mul 2).mul hm).add hd).sub ((hm.pow 2).const_mul (2*k 0+d 0))
  have h := hw.hasDerivAt_eq_zero hdif
  norm_num [h1] at h
  linarith

lemma he_star_real (z : ℂ) : (star z).re = z.re := by simp

set_option maxHeartbeats 800000 in
lemma he_pair_derivative (K : (E3 → ℂ) → (E3 → ℂ) → ℂ) (p f : (E3 → ℂ))
    (hk : ∀ f g, K g f = star (K f g))
    (hl : ∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ, K f (g+z • h) = K f g + z * K f h)
    (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) :
    let w := fun t : ℝ => p + (t:ℂ) • f
    HasDerivAt (fun t => (K (w t) (w t)).re) (2 * (K p f).re) 0 := by
  intro w
  have ex (t : ℝ) : (K (w t) (w t)).re =
      (K p p).re + t * (2 * (K p f).re + t * (K f f).re) := by
    have hw := he_combine hp hf (t:ℂ)
    have left (x) (hx : OMA.S_helium_hartree_fock_ground_state_unique.H1 x) :
        (K (w t) x).re = (K p x).re + t * (K f x).re := by
      rw [hk x (w t)]
      unfold w
      rw [hl _ _ _ hx hp hf, he_star_real, Complex.add_re, Complex.re_ofReal_mul,
        hk x p, hk x f, he_star_real, he_star_real]
    have right : K (w t) (w t) = K (w t) p + (t:ℂ) * K (w t) f :=
      hl _ _ _ hw hp hf _
    rw [right, Complex.add_re, Complex.re_ofReal_mul, left p hp, left f hf, hk p f,
      he_star_real]
    ring
  simp_rw [ex]
  exact he_diff_two _ _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma he_direct_derivative (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ) (p f : (E3 → ℂ))
    (hc : ∀ f g h k, C h k f g = star (C f g h k))
    (hs : ∀ f g h k, C g f k h = C f g h k)
    (hl : ∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g (h+t • k) l = C f g h l + t * C f g k l)
    (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) :
    let w := fun t : ℝ => p + (t:ℂ) • f
    HasDerivAt (fun t => (C (w t) (w t) (w t) (w t)).re) (4*(C p p f p).re) 0 := by
  intro w
  have hl' := he_lin2 C hs hl
  have rev (a b c d) : (C a b c d).re = (C c d a b).re := by
    rw [hc c d, he_star_real]
  let b2 := 2*((C p p f f).re + (C p f p f).re + (C p f f p).re)
  have ex (t : ℝ) : (C (w t) (w t) (w t) (w t)).re =
      (C p p p p).re + t * (4 * (C p p f p).re + t *
        (b2 + t * (4 * (C f f f p).re + t * (C f f f f).re))) := by
    have hw : OMA.S_helium_hartree_fock_ground_state_unique.H1 (w t) := he_combine hp hf _
    have bet (a b) (ha : OMA.S_helium_hartree_fock_ground_state_unique.H1 a) (hb : OMA.S_helium_hartree_fock_ground_state_unique.H1 b) :
        (C a b (w t) (w t)).re =
        (C a b p p).re + t*(C a b p f).re + t*((C a b f p).re + t*(C a b f f).re) := by
      have heq : C a b (w t) (w t) = C a b p (w t) + (t:ℂ) * C a b f (w t) :=
        hl _ _ _ _ _ ha hb hp hf hw _
      rw [heq]
      unfold w
      rw [hl' _ _ _ _ _ ha hb hp hf hp, hl' _ _ _ _ _ ha hb hp hf hf]
      simp only [Complex.add_re, Complex.re_ofReal_mul]
    have bra (a b) (ha : OMA.S_helium_hartree_fock_ground_state_unique.H1 a) (hb : OMA.S_helium_hartree_fock_ground_state_unique.H1 b) :
        (C (w t) (w t) a b).re =
        (C p p a b).re + t*(C p f a b).re + t*((C f p a b).re + t*(C f f a b).re) := by
      rw [rev, bet a b ha hb, rev a b p p, rev a b p f, rev a b f p, rev a b f f]
    rw [bet _ _ hw hw, bra p p hp hp, bra p f hp hf, bra f p hf hp, bra f f hf hf]
    rw [rev f p p p, rev p f p p, rev f f p p, rev f p f f, rev p f f f]
    rw [hs p p f p, hs f f f p, hs p f p f, hs p f f p]
    dsimp only [b2]
    ring
  simp_rw [ex]
  exact he_diff_exists _ _ _ _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Euler equation, obtained by testing both a real and an
imaginary variation. This uses only the constrained minimum. -/
lemma he_euler (K : (E3 → ℂ) → (E3 → ℂ) → ℂ) (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (hk : ∀ f g, K g f = star (K f g))
    (hkl : ∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ, K f (g+z • h) = K f g + z * K f h)
    (hc : ∀ f g h k, C h k f g = star (C f g h k))
    (hs : ∀ f g h k, C g f k h = C f g h k)
    (hl : ∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g (h+t • k) l = C f g h l + t * C f g k l)
    (p) (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p) (hu : inner2 p p = 1)
    (he : ∀ u, OMA.S_helium_hartree_fock_ground_state_unique.H1 u → inner2 u u = 1 →
      2 * (K p p).re + (C p p p p).re ≤ 2 * (K u u).re + (C u u u u).re) :
    ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f →
      K p f + C p p f p = (((K p p).re + (C p p p p).re : ℝ) : ℂ) * inner2 p f := by
  have hm := he_homogeneous K C hk hkl hc hs hl _ he
  have realPart (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) :
      (K p f).re + (C p p f p).re = ((K p p).re + (C p p p p).re) * (inner2 p f).re := by
    let w := fun t : ℝ => p+(t:ℂ) • f
    have h0 : w 0 = p := by simp [w]
    have hw (t) : OMA.S_helium_hartree_fock_ground_state_unique.H1 (w t) := he_combine hp hf _
    have hd1 := he_pair_derivative inner2 p f inner_flip
      (fun _ _ _ hx hy hz => he_inner_lin hx.1 hy.1 hz.1) hp hf
    have hd2 := he_pair_derivative K p f hk hkl hp hf
    have hd3 := he_direct_derivative C p f hc hs hl hp hf
    have resid := he_stationary
      (fun t => (inner2 (w t) (w t)).re)
      (fun t => (K (w t) (w t)).re)
      (fun t => (C (w t) (w t) (w t) (w t)).re)
      _ _ _ hd1 hd2 hd3 (by rw [h0, hu, Complex.one_re])
      (fun t => by rw [h0]; exact hm (w t) (hw t))
    rw [h0] at resid
    exact resid
  intro f hf
  have ik := he_line_smul (K p) (fun g h => hkl p g h hp) f hf Complex.I
  have idr := he_line_smul (fun x => C p p x p) (fun g h hg hh => hl p p g h p hp hp hg hh hp)
    f hf Complex.I
  have im := he_line_smul (inner2 p) (fun _ _ hg hh => he_inner_lin hp.1 hg.1 hh.1)
    f hf Complex.I
  apply Complex.ext
  · rw [Complex.add_re, Complex.re_ofReal_mul]
    exact realPart f hf
  · have h := realPart _ (he_scale hf Complex.I)
    rw [ik, idr, im] at h
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h
    rw [Complex.add_im, Complex.im_ofReal_mul]
    linarith

section
variable {ι : Type} [Fintype ι]

set_option maxHeartbeats 800000 in
lemma he_image_gram (x : ι → (E3 → ℂ)) (hx : ∀ i, MemLp (x i) 2) (c : ι → ℂ) :
    inner2 (∑ i, c i • x i) (∑ i, c i • x i) =
      star c ⬝ᵥ (Matrix.of fun i j => inner2 (x i) (x j)) *ᵥ c := by
  let y := ∑ i, c i • x i
  have hy : MemLp y 2 := by
    have hy' : y = fun z => ∑ i, c i * x i z := by
      funext z
      simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hy']
    exact memLp_finsetSum _ fun i _ => (hx i).const_mul (c i)
  have rhs (f : (E3 → ℂ)) (hf : MemLp f 2) :
      inner2 f y = (fun i => inner2 f (x i)) ⬝ᵥ c := by
    unfold inner2 y dotProduct
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    have hi (i) : Integrable (fun z => star (f z) * (c i * x i z)) :=
      hf.star.integrable_mul ((hx i).const_mul (c i))
    rw [integral_finsetSum _ (fun i _ => hi i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun z => by dsimp; ring)
  change inner2 y y = _
  rw [inner_flip y y, rhs y hy]
  simp only [dotProduct, star_sum, star_mul, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_flip y (x i), rhs _ (hx i)]
  rfl

set_option maxHeartbeats 800000 in
/-- The squared norm of a combination of the Coulomb images can be
computed on the original orbitals. No representative choices for S are
required beyond its two pairings. -/
lemma he_image (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ) (p : (E3 → ℂ)) (S : (E3 → ℂ) → (E3 → ℂ))
    (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p)
    (hc : ∀ f g h k, C h k f g = star (C f g h k))
    (hs : ∀ f g h k, C g f k h = C f g h k)
    (hl : ∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g (h+t • k) l = C f g h l + t * C f g k l)
    (hm : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → MemLp (S f) 2)
    (hS : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → inner2 (S f) (S g) = C f p p g)
    (x : ι → (E3 → ℂ)) (hx : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i)) (c : ι → ℂ) :
    let f := ∑ i, c i • x i
    (∫ z, ‖(∑ i, c i • S (x i)) z‖^2) = (C f p p f).re := by
  intro f
  have hb (g h : (E3 → ℂ)) (_ : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) (_ : OMA.S_helium_hartree_fock_ground_state_unique.H1 h) : C h p p g = star (C g p p h) := by
    rw [← hc g p p h, hs h p p g]
  have heq : (Matrix.of fun i j => inner2 (S (x i)) (S (x j))) =
      Matrix.of (fun i j => C (x i) p p (x j)) := by
    ext i j
    exact hS _ _ (hx i) (hx j)
  have eq := he_image_gram (fun i => S (x i)) (fun i => hm _ (hx i)) c
  rw [heq, he_dm (fun f g => C f p p g) hb
    (fun f g h hf hg hh => he_lin2 C hs hl f p g h p hf hp hg hh hp) x hx] at eq
  rw [inner_self_mass] at eq
  exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re eq)

end

section
variable {ι : Type} [Fintype ι]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- A bound on every finite sum of spatial product functions orthogonal
to the reference. The operators M and K below occur through finite matrices.
They do not require any finite-dimensional approximation of the orbitals. -/
lemma he_all (a d : ℝ) (p e : (E3 → ℂ)) (S : (E3 → ℂ) → (E3 → ℂ))
    (A : (E3 → ℂ) → (E3 → ℂ) → ℂ) (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (ha : 0 ≤ a) (hd : d ≤ -(29/125)*a)
    (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p) (hpu : inner2 p p = 1)
    (he : MemLp e 2) (heu : inner2 e e = 1) (hov : 982/1000 ≤ ‖inner2 e p‖)
    (hA : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → A g f = star (A f g))
    (haL : ∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ, A f (g+z • h) = A f g + z * A f h)
    (hc : ∀ f g h k, C h k f g = star (C f g h k))
    (hs : ∀ f g h k, C g f k h = C f g h k)
    (hl : ∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g (h+t • k) l = C f g h l + t * C f g k l)
    (hm : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → MemLp (S f) 2)
    (hS : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → inner2 (S f) (S g) = C f p p g)
    (h_pos : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → 0 ≤ (A f f).re + d*(inner2 f f).re + 3*a/8 * ‖inner2 e f‖^2)
    (h_ex : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → inner2 p f = 0 →
      (C f p p f).re ≤ (A f f).re + d*(inner2 f f).re +
        3*a/8 * ‖inner2 e f‖^2 + a/16 * (inner2 f f).re)
    (x y : ι → (E3 → ℂ)) (hx : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i)) (hy : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (y i))
    (j : ι) (hjx : x j = p) (hjy : y j = p) (c : ι → ℂ)
    (hz : ((fun i => inner2 p (x i)) * (fun i => inner2 p (y i))) ⬝ᵥ c = 0) :
    let M := fun v : ι → (E3 → ℂ) => Matrix.of (fun i j => inner2 (v i) (v j))
    let K := fun v : ι → (E3 → ℂ) => Matrix.of (fun i j => A (v i) (v j))
    let b := fun v : ι → (E3 → ℂ) => fun i => inner2 p (v i)
    (∫ z, ‖(∑ i, (c * b y) i • S (x i)) z‖^2) +
      (∫ z, ‖(∑ i, (c * b x) i • S (y i)) z‖^2) ≤
    (star c ⬝ᵥ (K x ⊙ M y) *ᵥ c).re + (star c ⬝ᵥ (M x ⊙ K y) *ᵥ c).re := by
  intro M K b
  let u := fun v : ι → (E3 → ℂ) => fun i => inner2 e (v i)
  have hU (v : ι → (E3 → ℂ)) (hv : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (v i)) :=
    he_form A hA haL v hv e he d a h_pos
  have contract (v : ι → (E3 → ℂ)) (hv : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (v i)) (w : ι → ℂ)
      (hw : (b v * w) ⬝ᵥ c = 0) :
      (∫ z, ‖(∑ i, (c * w) i • S (v i)) z‖^2) ≤
      (star (c*w) ⬝ᵥ
        (K v + (d:ℂ) • M v + ((3*a/8:ℝ):ℂ) • vecMulVec (star (u v)) (u v)) *ᵥ (c*w)).re +
      a/16 * (star (c*w) ⬝ᵥ (M v) *ᵥ (c*w)).re := by
    have h1 := he_take v hv p hp.1 w c hw
    have h2 := h_ex _ (he_sum_v v hv (c*w)) h1
    have hh := he_image C p S hp hc hs hl hm hS v hv (c*w)
    have hvd := (hU v hv).2 (c*w)
    exact hh.trans_le (h2.trans_eq (congrArg₂ (· + ·) hvd.symm
      (congrArg (fun t : ℂ => a/16*t.re) (he_dm_ip v hv (c*w)).symm)))
  have one : (M x ⊙ M y) j j = 1 := by
    simp only [M, hadamard_apply, Matrix.of_apply, hjx, hjy, hpu, mul_one]
  have zero : ((M x ⊙ M y) *ᵥ c) j = 0 := by
    simpa only [M, mulVec, dotProduct, hadamard_apply, Matrix.of_apply, hjx, hjy,
      Pi.mul_apply] using hz
  have ho : (982/1000 : ℝ)^4 ≤ ‖u x j * u y j‖^2 := by
    rw [show u x j = inner2 e p by simp [u,hjx], show u y j = inner2 e p by simp [u,hjy],
      norm_mul, ← sq, ← pow_mul]
    exact pow_le_pow_left₀ (by norm_num) hov 4
  have hz' : (b y * b x) ⬝ᵥ c = 0 := by rw [mul_comm]; exact hz
  exact he_tensorize (M x) (M y) (K x) (K y) (b x) (b y) (u x) (u y) c j a d _ _
    ha hd (he_defect_psd x hx p hp.1 hpu) (he_defect_psd y hy p hp.1 hpu)
    (he_defect_psd x hx e he heu) (he_defect_psd y hy e he heu)
    (hU x hx).1 (hU y hy).1 one hz zero ho (contract x hx (b y) hz)
    (contract y hy (b x) hz')

end

set_option maxHeartbeats 800000 in
/-! Specialization to a difference of products with the reference removed. -/
lemma he_triple (A : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ)
    (h10 : A 1 0 = star (A 0 1))
    (h02 : A 0 2 = star (A 2 0))
    (h12 : A 1 2 = star (A 2 1)) :
    let c := ![(1:ℂ), -1, -z]
    (star c ⬝ᵥ A *ᵥ c).re =
      (A 0 0).re + (A 1 1).re - 2*(A 0 1).re -
        2*(star z * (A 2 0 - A 2 1)).re + ‖z‖^2*(A 2 2).re := by
  intro c
  have aux : star c ⬝ᵥ A *ᵥ c = A 0 0 + A 1 1 - A 0 1 - star (A 0 1) -
      star z * (A 2 0 - A 2 1) - star (star z * (A 2 0 - A 2 1)) +
      ((‖z‖^2:ℝ):ℂ) * A 2 2 := by
    rw [square_as_product]
    simp [c, mulVec, dotProduct, Fin.sum_univ_three, h10, h02, h12, star_mul]
    ring
  rw [aux]
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, he_star_real]
  ring

lemma he_scaled_mass (A : (E3 → ℂ) → (E3 → ℂ) → ℂ) (f g : (E3 → ℂ)) :
    (A f f * inner2 g g + inner2 f f * A g g).re =
      (A f f).re * (inner2 g g).re + (inner2 f f).re * (A g g).re := by
  rw [inner_self_mass, inner_self_mass]
  simp [Complex.mul_re]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma he_tripcost (A : (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (p f g h k : (E3 → ℂ))
    (hA : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → A g f = star (A f g))
    (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) (hh : OMA.S_helium_hartree_fock_ground_state_unique.H1 h) (hk : OMA.S_helium_hartree_fock_ground_state_unique.H1 k)
    (hpu : inner2 p p = 1) (z : ℂ) :
    let M := fun v : Fin 3 → (E3 → ℂ) => Matrix.of (fun i j => inner2 (v i) (v j))
    let K := fun v : Fin 3 → (E3 → ℂ) => Matrix.of (fun i j => A (v i) (v j))
    let x := ![f,h,p]
    let y := ![g,k,p]
    let c := ![(1:ℂ), -1, -z]
    let s := inner2 p
    let q := fun u v => A p u * s v + s u * A p v
    let m := fun t => (inner2 t t).re
    (star c ⬝ᵥ (K x ⊙ M y) *ᵥ c).re + (star c ⬝ᵥ (M x ⊙ K y) *ᵥ c).re =
      (A f f).re*m g + m f*(A g g).re + (A h h).re*m k + m h*(A k k).re -
        2*(A f h * inner2 g k + inner2 f h * A g k).re -
        2*(star z * (q f g - q h k)).re + ‖z‖^2 * (2*(A p p).re) := by
  intro M K x y c s q m
  let J := (K x ⊙ M y) + (M x ⊙ K y)
  have hx (i : Fin 3) : OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i) := by fin_cases i <;> first | exact hf | exact hh | exact hp
  have hy (i : Fin 3) : OMA.S_helium_hartree_fock_ground_state_unique.H1 (y i) := by fin_cases i <;> first | exact hg | exact hk | exact hp
  have herm (i j : Fin 3) : J j i = star (J i j) := by
    simp only [J, M, K, Matrix.add_apply, hadamard_apply, Matrix.of_apply,
      star_add, star_mul]
    rw [hA _ _ (hx i) (hx j), hA _ _ (hy i) (hy j), inner_flip (y i) (y j),
        inner_flip (x i) (x j)]
    ring
  have pp : (J 2 2).re = 2 * (A p p).re := by
    change (A p p * inner2 p p + inner2 p p * A p p).re = _
    rw [hpu, mul_one, one_mul, Complex.add_re, two_mul]
  rw [← he_eval_add, show (star c ⬝ᵥ J *ᵥ c).re = _ from
    he_triple J z (herm 0 1) (herm 2 0) (herm 2 1), pp]
  rw [show (J 0 0).re = _ from he_scaled_mass A f g,
      show (J 1 1).re = _ from he_scaled_mass A h k, ← add_assoc]
  rfl

set_option maxHeartbeats 800000 in
lemma he_apply_three (p f g h k : (E3 → ℂ)) (S : (E3 → ℂ) → (E3 → ℂ)) (hpu : inner2 p p = 1) :
    let s := inner2 p
    let T := fun u => S u - s u • S p
    let z := s f * s g - s h * s k
    let x := ![f,h,p]
    let y := ![g,k,p]
    let c := ![(1:ℂ), -1, -z]
    let b := fun v : Fin 3 → (E3 → ℂ) => fun i => inner2 p (v i)
    (b x * b y) ⬝ᵥ c = 0 ∧
      (∑ i, (c * b y) i • S (x i)) = s g • T f - s k • T h ∧
      (∑ i, (c * b x) i • S (y i)) = -(s h • T k - s f • T g) := by
  intro s T z x y c b
  constructor
  · simp [b,x,y,c,s,z,dotProduct,Fin.sum_univ_three,hpu]
    ring
  constructor <;> funext w <;>
    simp [b,x,y,c,s,z,T,Fin.sum_univ_three,hpu,smul_eq_mul] <;> ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma he_contract (a d : ℝ) (p e : (E3 → ℂ)) (S : (E3 → ℂ) → (E3 → ℂ))
    (A : (E3 → ℂ) → (E3 → ℂ) → ℂ) (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (ha : 0 ≤ a) (hd : d ≤ -(29/125)*a)
    (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p) (hpu : inner2 p p = 1)
    (he : MemLp e 2) (heu : inner2 e e = 1) (hov : 982/1000 ≤ ‖inner2 e p‖)
    (hA : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → A g f = star (A f g))
    (haL : ∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ, A f (g+z • h) = A f g + z * A f h)
    (hc : ∀ f g h k, C h k f g = star (C f g h k))
    (hs : ∀ f g h k, C g f k h = C f g h k)
    (hl : ∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g (h+t • k) l = C f g h l + t * C f g k l)
    (hm : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → MemLp (S f) 2)
    (hS : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → inner2 (S f) (S g) = C f p p g)
    (h_pos : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → 0 ≤ (A f f).re + d*(inner2 f f).re + 3*a/8 * ‖inner2 e f‖^2)
    (h_ex : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → inner2 p f = 0 →
      (C f p p f).re ≤ (A f f).re + d*(inner2 f f).re +
        3*a/8 * ‖inner2 e f‖^2 + a/16 * (inner2 f f).re)
    (f g h k : (E3 → ℂ)) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) (hh : OMA.S_helium_hartree_fock_ground_state_unique.H1 h) (hk : OMA.S_helium_hartree_fock_ground_state_unique.H1 k) :
    let s := inner2 p
    let T := fun u => S u - s u • S p
    let z := s f * s g - s h * s k
    let q := fun u v => A p u * s v + s u * A p v
    let m := fun t => (inner2 t t).re
    let B := fun u : (E3 → ℂ) => ∫ x, ‖u x‖^2
    B (s g • T f - s k • T h) + B (s h • T k - s f • T g) ≤
      (A f f).re*m g + m f*(A g g).re + (A h h).re*m k + m h*(A k k).re -
        2*(A f h * inner2 g k + inner2 f h * A g k).re -
        2*(star z * (q f g - q h k)).re + ‖z‖^2 * (2*(A p p).re) := by
  intro s T z q m B
  let x := ![f,h,p]
  let y := ![g,k,p]
  have hx (i : Fin 3) : OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i) := by fin_cases i <;> first | exact hf | exact hh | exact hp
  have hy (i : Fin 3) : OMA.S_helium_hartree_fock_ground_state_unique.H1 (y i) := by fin_cases i <;> first | exact hg | exact hk | exact hp
  obtain ⟨hz, h1, h2⟩ := he_apply_three p f g h k S hpu
  have cost := he_all a d p e S A C ha hd hp hpu he heu hov hA haL hc hs hl hm hS h_pos h_ex
    x y hx hy 2 rfl rfl ![(1:ℂ), -1, -z] hz
  have hf0 := cost.trans_eq (he_tripcost A p f g h k hA hp hf hg hh hk hpu z)
  rw [h1, h2] at hf0
  simpa only [Pi.neg_apply, norm_neg] using hf0

lemma he_bilin_sub (f g p : (E3 → ℂ)) (hf : MemLp f 2) (hg : MemLp g 2) (hp : MemLp p 2)
    (a : ℂ) :
    (∫ x, f x * (g - a • p) x) = (∫ x, f x * g x) - a * (∫ x, f x * p x) := by
  have h : (fun x => f x * (g - a • p) x) = fun x => f x * g x - a * (f x * p x) := by
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, ← integral_const_mul]
  exact integral_sub (hf.integrable_mul hg) ((hf.integrable_mul hp).const_mul a)

lemma he_refl (z : ℂ) (hz : z = star z) : z = ↑z.re := by
  have hi := congrArg Complex.im hz
  simp only [Complex.star_def, Complex.conj_im] at hi
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im]
    linarith

set_option maxHeartbeats 800000 in
lemma he_project (p : (E3 → ℂ)) (S : (E3 → ℂ) → (E3 → ℂ)) (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p)
    (hc : ∀ f g h k, C h k f g = star (C f g h k))
    (hm : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → MemLp (S f) 2)
    (hs : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → (∫ x, S f x * S g x) = C p p f g)
    (f g) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) :
    let s := inner2 p
    let T := fun u => S u - s u • S p
    (∫ x, T f x * T g x) =
      C p p f g - s g * C p p f p - s f * C p p g p +
        s f * s g * ((C p p p p).re:ℂ) := by
  intro s T
  have ht : MemLp (T g) 2 := (hm g hg).sub ((hm p hp).const_mul (s g))
  have swap (a b : (E3 → ℂ)) : (∫ x, a x * b x) = (∫ x, b x * a x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  rw [swap, he_bilin_sub _ _ _ ht (hm f hf) (hm p hp), swap (T g) (S f), swap (T g) (S p),
      he_bilin_sub _ _ _ (hm f hf) (hm g hg) (hm p hp),
      he_bilin_sub _ _ _ (hm p hp) (hm g hg) (hm p hp), swap (S p) (S g),
      hs _ _ hf hg, hs _ _ hf hp, hs _ _ hg hp, hs _ _ hp hp, ← he_refl _ (hc p p p p)]
  ring

set_option maxHeartbeats 800000 in
lemma he_mixed (p : (E3 → ℂ)) (S : (E3 → ℂ) → (E3 → ℂ)) (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (A : (E3 → ℂ) → (E3 → ℂ) → ℂ) (r : ℝ) (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p)
    (hc : ∀ f g h k, C h k f g = star (C f g h k))
    (hm : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → MemLp (S f) 2)
    (hs : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → (∫ x, S f x * S g x) = C p p f g)
    (he : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → A p f + C p p f p =
      ((((C p p p p).re - r)/2:ℝ):ℂ) * inner2 p f)
    (f g) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) :
    let s := inner2 p
    let T := fun u => S u - s u • S p
    A p f * s g + s f * A p g + C p p f g =
      (∫ x, T f x * T g x) - r * (s f * s g) := by
  intro s T
  rw [he_project p S C hp hc hm hs _ _ hf hg, eq_sub_of_add_eq (he f hf),
      eq_sub_of_add_eq (he g hg)]
  dsimp only [s]
  push_cast
  ring

set_option maxHeartbeats 800000 in
lemma he_collect (r D P U V F R : ℝ) (z L J W : ℂ)
    (hcost : U + V ≤ D - 2 * (star z * J).re + ‖z‖^2 * P)
    (hrep : 2 * (star z * W).re - ‖z‖^2 * F ≤ R)
    (hmix : J + W = L - r*z) (hp : P + F = -r) :
    2 * (star z * L).re + U + V - r * ‖z‖^2 ≤ D + R := by
  have aux : star z * J + star z * W =
      star z * L - (r:ℂ)*((‖z‖^2:ℝ):ℂ) := by
    rw [← mul_add, hmix, square_as_product]
    ring
  have ht := congrArg Complex.re aux
  rw [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at ht
  linarith only [ht, hcost, hrep, congrArg (fun v => ‖z‖^2*v) hp]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Together the two contraction costs give precisely the conclusion
in the parent's test, including its interaction with the reference. -/
lemma he_bounds (a d : ℝ) (p e : (E3 → ℂ)) (S : (E3 → ℂ) → (E3 → ℂ))
    (A : (E3 → ℂ) → (E3 → ℂ) → ℂ) (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (ha : 0 ≤ a) (hd : d ≤ -(29/125)*a)
    (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p) (hpu : inner2 p p = 1)
    (he : MemLp e 2) (heu : inner2 e e = 1) (hov : 982/1000 ≤ ‖inner2 e p‖)
    (hA : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → A g f = star (A f g))
    (haL : ∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ, A f (g+z • h) = A f g + z * A f h)
    (hc : ∀ f g h k, C h k f g = star (C f g h k))
    (hs : ∀ f g h k, C g f k h = C f g h k)
    (hl : ∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g (h+t • k) l = C f g h l + t * C f g k l)
    (hm : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → MemLp (S f) 2)
    (hS : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → inner2 (S f) (S g) = C f p p g)
    (h_pos : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → 0 ≤ (A f f).re + d*(inner2 f f).re + 3*a/8 * ‖inner2 e f‖^2)
    (h_ex : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → inner2 p f = 0 →
      (C f p p f).re ≤ (A f f).re + d*(inner2 f f).re +
        3*a/8 * ‖inner2 e f‖^2 + a/16 * (inner2 f f).re)
    (r : ℝ)
    (hB : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → (∫ x, S f x * S g x) = C p p f g)
    (heq : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → A p f + C p p f p =
      ((((C p p p p).re - r)/2:ℝ):ℂ) * inner2 p f)
    (hdiag : 2*(A p p).re + (C p p p p).re = -r)
    (hrep : ∀ p f g h k, OMA.S_helium_hartree_fock_ground_state_unique.H1 p → OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → ∀ z : ℂ,
      2 * (star z * (C p p f g - C p p h k)).re - ‖z‖^2 * (C p p p p).re ≤
        ∫ x, ∫ y, ‖f x * g y - h x * k y‖ ^ 2 / dist x y) :
    let m := fun f => (inner2 f f).re
    let s := inner2 p
    let T := fun u => S u - s u • S p
    let L := fun f g => ∫ x, T f x * T g x
    let B := fun u : (E3 → ℂ) => ∫ x, ‖u x‖^2
    ∀ f g h k, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k →
      let z := s f * s g - s h * s k
      2 * (star z * (L f g - L h k)).re + B (s g • T f - s k • T h) +
        B (s h • T k - s f • T g) - r * ‖z‖ ^ 2 ≤
        (A f f).re*m g + m f*(A g g).re + (A h h).re*m k + m h*(A k k).re -
          2*(A f h * inner2 g k + inner2 f h * A g k).re +
          ∫ x, ∫ y, ‖f x * g y - h x * k y‖ ^ 2 / dist x y := by
  intro m s T L B f g h k hf hg hh hk z
  have hu := he_contract a d p e S A C ha hd hp hpu he heu hov hA haL hc hs hl hm hS
    h_pos h_ex f g h k hf hg hh hk
  refine he_collect _ _ _ _ _ _ _ z _ _ _ hu (hrep _ _ _ _ _ hp hf hg hh hk z) ?_ hdiag
  have mix (u v) (hu : OMA.S_helium_hartree_fock_ground_state_unique.H1 u) (hv : OMA.S_helium_hartree_fock_ground_state_unique.H1 v) :
      A p u * s v + s u * A p v + C p p u v = L u v - r * (s u * s v) :=
    he_mixed p S C A r hp hc hm hB heq _ _ hu hv
  rw [sub_add_sub_comm, mix _ _ hf hg, mix _ _ hh hk]
  dsimp only [z]
  ring

set_option maxHeartbeats 800000 in
lemma he_shift_euler (K : (E3 → ℂ) → (E3 → ℂ) → ℂ) (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (p : (E3 → ℂ)) (r E : ℝ) (hE : E = 2*(K p p).re + (C p p p p).re)
    (he : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → K p f + C p p f p =
        (((K p p).re + (C p p p p).re : ℝ) : ℂ) * inner2 p f) :
    let A := fun f g => K f g - (((E+r)/2:ℝ):ℂ) * inner2 f g
    ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → A p f + C p p f p =
      ((((C p p p p).re - r)/2:ℝ):ℂ) * inner2 p f := by
  intro A f hf
  dsimp only [A]
  rw [sub_add_eq_add_sub, he _ hf, hE]
  push_cast
  ring

set_option maxRecDepth 4096 in
/-! Square root of the Coulomb pairing on transition densities. -/

set_option maxHeartbeats 800000 in
/-- An integrable majorant which costs only the Cauchy integral in radial variables. -/
lemma he_reference (x : E3) :
    Integrable (fun z : E3 => 1 / (dist z x ^ 2 * (1 + dist z x ^ 2))) := by
  let g := fun r : ℝ => 1 / (r ^ 2 * (1 + r ^ 2))
  have hg : Integrable (fun z : E3 => g ‖z‖) := by
    apply (integrable_fun_norm_addHaar (volume : Measure E3) (f := g)).mpr
    refine integrable_inv_one_add_sq.integrableOn.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : (0:ℝ) < r := hr
    rw [finrank_euclideanSpace_fin, smul_eq_mul]
    change (1 + r ^ 2)⁻¹ = r ^ 2 * (1 / (r ^ 2 * (1 + r ^ 2)))
    field_simp
  simpa only [g, dist_eq_norm] using hg.comp_sub_right x

lemma he_inv_two (r s : ℝ) (hr : 0 < r) (hrs : r ≤ s) (ht : 1 ≤ r+s) :
    1 / (r^2 * s^2) ≤ 5 * (1 / (r^2 * (1+r^2))) := by
  have : 0 < s := hr.trans_le hrs
  have le : 1+r^2 ≤ 5*s^2 := by
    nlinarith [sq_le_sq₀ hr.le this.le |>.mpr hrs, mul_nonneg (show 0 ≤ 2*s-1 by linarith)
      (show 0 ≤ 2*s+1 by linarith)]
  field_simp
  linarith

lemma he_diff_ae (x : E3) : ∀ᵐ z : E3, z ≠ x := by
  rw [ae_iff]
  simp

set_option maxHeartbeats 800000 in
lemma he_inv_integrable (x y : E3) (hd : dist x y = 1) :
    Integrable (fun z : E3 => 1 / (dist z x ^ 2 * dist z y ^ 2)) := by
  refine (((he_reference x).add (he_reference y)).const_mul 5).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [he_diff_ae x, he_diff_ae y] with z hzx hzy
  have hx := dist_pos.mpr hzx
  have hy := dist_pos.mpr hzy
  have ht := dist_triangle x z y
  rw [hd, dist_comm x z] at ht
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  rcases le_total (dist z x) (dist z y) with h|h
  · exact (he_inv_two _ _ hx h ht).trans (by apply mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num))
  · rw [mul_comm (dist z x ^ 2), add_comm (1 / _) (1 / _)]
    exact (he_inv_two _ _ hy h (by linarith)).trans
      (by apply mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num))

set_option maxHeartbeats 800000 in
lemma he_reference_pos (x y : E3) (hd : dist x y = 1) :
    0 < ∫ z, 1 / (dist z x ^ 2 * dist z y ^ 2) := by
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (fun _ => by
    dsimp only [Pi.zero_apply]; positivity)) (he_inv_integrable x y hd)]
  have h : Function.support (fun z => 1 / (dist z x ^ 2 * dist z y ^ 2)) =ᵐ[volume]
      (Set.univ : Set E3) := by
    filter_upwards [he_diff_ae x, he_diff_ae y] with z hzx hzy
    have hx := dist_pos.mpr hzx
    have hy := dist_pos.mpr hzy
    exact propext (iff_of_true (show (1:ℝ) / (dist z x ^ 2 * dist z y ^ 2) ≠ 0 by positivity)
      (Set.mem_univ z))
  rw [measure_congr h]
  exact pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr (NeZero.ne _))

open scoped InnerProductSpace

/-- Reference integral at unit distance, transported by reflection. -/
lemma he_rotate (e v : E3) (hv : ‖e‖ = ‖v‖) :
    (∫ z, 1 / (dist z 0 ^ 2 * dist z v ^ 2)) =
      ∫ z, 1 / (dist z 0 ^ 2 * dist z e ^ 2) := by
  let R := Submodule.reflection (Submodule.span ℝ ({e - v} : Set E3))ᗮ
  have he : R e = v := Submodule.reflection_sub hv
  rw [← R.measurePreserving.integral_comp R.toMeasurableEquiv.measurableEmbedding
    (fun z => 1 / (dist z 0 ^ 2 * dist z v ^ 2))]
  simp only [dist_zero_right, R.norm_map, ← he, R.dist_map]

set_option maxHeartbeats 800000 in
lemma he_dilate (v : E3) (r : ℝ) (hr : 0 < r) :
    (∫ z, 1 / (dist z 0 ^ 2 * dist z (r • v) ^ 2)) =
      (∫ z, 1 / (dist z 0 ^ 2 * dist z v ^ 2)) / r := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure E3)
    (fun z => 1 / (dist z 0 ^ 2 * dist z (r • v) ^ 2)) r (hR := hr.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at h
  have he : (r ^ 3)⁻¹ * (∫ z, 1 / (dist z 0 ^ 2 * dist z (r • v) ^ 2)) =
      (r^4)⁻¹ * (∫ z, 1 / (dist z 0 ^ 2 * dist z v ^ 2)) := by
    rw [← h, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [dist_smul₀, dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    rw [show (r * ‖z‖) ^ 2 * (r * dist z v) ^ 2 =
      r^4 * (‖z‖ ^ 2 * dist z v ^ 2) by ring]
    rw [one_div, _root_.mul_inv_rev, one_div, mul_comm]
  field_simp at he ⊢
  linarith

set_option maxHeartbeats 800000 in
lemma he_transport (e x y : E3) (he : ‖e‖ = 1) (hxy : x ≠ y) :
    (∫ z, 1 / (dist z x ^ 2 * dist z y ^ 2)) =
      (∫ z, 1 / (dist z 0 ^ 2 * dist z e ^ 2)) / dist x y := by
  let r := dist x y
  let v := r⁻¹ • (y-x)
  have hr : 0 < r := dist_pos.mpr hxy
  have hu : ‖e‖ = ‖v‖ := by
    unfold v
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    rw [← dist_eq_norm, dist_comm y x]
    exact (inv_mul_cancel₀ hr.ne').symm
  have hy : r • v = y-x := smul_inv_smul₀ hr.ne' _
  rw [← he_rotate e v hu]
  change _ = _ / r
  rw [← he_dilate v r hr, hy, ← integral_add_right_eq_self
    (fun z => 1 / (dist z x ^ 2 * dist z y ^ 2)) x]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [dist_eq_norm, add_sub_cancel_right, sub_zero]
  rw [show z + x - y = z - (y-x) by abel]

set_option maxHeartbeats 800000 in
lemma he_knorm (d : ℝ) (hd : 0 < d) (ht : ∀ x y : E3, x ≠ y →
    (∫ z, 1 / (dist z x ^ 2 * dist z y ^ 2)) = d / dist x y) :
    ∃ K : E3 → E3 → ℝ, Measurable (fun u : E3 × E3 => K u.1 u.2) ∧
    (∀ z x, 0 ≤ K z x) ∧ ∀ x y, x ≠ y → (∫ z, K z x * K z y) = (dist x y)⁻¹ := by
  let b := (Real.sqrt d)⁻¹
  have hb : 0 ≤ b := inv_nonneg.mpr (Real.sqrt_nonneg d)
  have hb2 : b ^ 2 = d⁻¹ := by simp only [b, inv_pow, Real.sq_sqrt hd.le]
  refine ⟨fun z x => b / dist z x ^ 2, ?_, fun _ _ => div_nonneg hb (sq_nonneg _), ?_⟩
  · exact measurable_const.div ((measurable_fst.dist measurable_snd).pow_const _)
  intro x y hxy
  calc
    _ = b^2 * (∫ z, 1 / (dist z x ^ 2 * dist z y ^ 2)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [div_mul_div_comm, mul_one_div, sq b]
    _ = _ := by
      rw [hb2, ht x y hxy, ← mul_div_assoc, inv_mul_cancel₀ hd.ne', one_div]

/-- Normalize the Riesz kernel by its integral at unit displacement.
Translation, reflection and dilation determine every off-diagonal value. -/
lemma he_riesz :
    ∃ K : E3 → E3 → ℝ, Measurable (fun u : E3 × E3 => K u.1 u.2) ∧
    (∀ z x, 0 ≤ K z x) ∧ ∀ x y, x ≠ y → (∫ z, K z x * K z y) = (dist x y)⁻¹ := by
  let e : E3 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := (PiLp.norm_single 2 (fun _ : Fin 3 => ℝ) 0 1).trans norm_one
  exact he_knorm _ (he_reference_pos 0 e ((dist_comm _ _).trans ((dist_zero_right _).trans he)))
    (fun x y => he_transport e x y he)

lemma he_diag : ∀ᵐ w : E3 × E3 ∂(volume.prod volume), w.1 ≠ w.2 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  refine Eventually.of_forall (fun x => ?_)
  filter_upwards [he_diff_ae x] with y hy
  exact Ne.symm hy

lemma he_Ksymm (K : E3 → E3 → ℝ) (hK : Measurable (fun u : E3 × E3 => K u.1 u.2))
    (a : (E3 → ℂ)) (ha : AEStronglyMeasurable a) :
    AEStronglyMeasurable (fun z => ∫ x, (K z x : ℂ) * a x) := by
  have hm : AEStronglyMeasurable (fun w : E3 × E3 => (K w.1 w.2 : ℂ) * a w.2)
      (volume.prod volume) :=
    (Complex.continuous_ofReal.measurable.comp hK).aestronglyMeasurable.mul ha.comp_snd
  exact hm.integral_prod_right'

lemma he_Kstar (K : E3 → E3 → ℝ) (a : (E3 → ℂ)) (z : E3) :
    (∫ x, (K z x : ℂ) * star (a x)) = star (∫ x, (K z x : ℂ) * a x) := by
  rw [Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  change (K z x : ℂ) * star (a x) = star ((K z x : ℂ) * a x)
  rw [star_mul, show star (K z x : ℂ) = K z x by simp, mul_comm]

set_option maxHeartbeats 800000 in
lemma he_Kidentity (K : E3 → E3 → ℝ) (a b : (E3 → ℂ))
    (h : ∀ x y, x ≠ y → (∫ z, K z x * K z y) = (dist x y)⁻¹)
    (x y : E3) (hxy : x ≠ y) :
    (∫ z, ((K z x : ℂ) * a x) * ((K z y : ℂ) * b y)) =
      a x * b y / (dist x y : ℂ) := by
  calc
    _ = ∫ z, ((K z x * K z y : ℝ) : ℂ) * (a x * b y) := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Complex.ofReal_mul]
      ring
    _ = _ := by
      rw [integral_mul_const, integral_complex_ofReal, h x y hxy, Complex.ofReal_inv,
        mul_comm, div_eq_mul_inv]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Integrate in the kernel variable first, using the off-diagonal identity
for the absolute value as well as for the complex integrand. -/
lemma he_Kint (K : E3 → E3 → ℝ) (hK : Measurable (fun u : E3 × E3 => K u.1 u.2))
    (hn : ∀ z x, 0 ≤ K z x)
    (h : ∀ x y, x ≠ y → (∫ z, K z x * K z y) = (dist x y)⁻¹)
    (a b : (E3 → ℂ)) (ha : AEStronglyMeasurable a) (hb : AEStronglyMeasurable b)
    (hi : Integrable (fun w : E3 × E3 => a w.1 * b w.2 / (dist w.1 w.2 : ℂ))
      (volume.prod volume)) :
    Integrable (fun u : (E3 × E3) × E3 =>
      ((K u.2 u.1.1 : ℂ) * a u.1.1) * ((K u.2 u.1.2 : ℂ) * b u.1.2))
      ((volume.prod volume).prod volume) := by
  have hmk := Complex.continuous_ofReal.measurable.comp hK
  have hm : AEStronglyMeasurable (fun u : (E3 × E3) × E3 =>
      ((K u.2 u.1.1 : ℂ) * a u.1.1) * ((K u.2 u.1.2 : ℂ) * b u.1.2))
      ((volume.prod volume).prod volume) :=
    ((hmk.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).aestronglyMeasurable.mul
      ha.comp_fst.comp_fst).mul
    ((hmk.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).aestronglyMeasurable.mul
      hb.comp_snd.comp_fst)
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards [he_diag] with w hw
    have hi' : Integrable (fun z => K z w.1 * K z w.2) := by
      by_contra hh
      have e := h w.1 w.2 hw
      rw [integral_undef hh] at e
      exact (inv_ne_zero (dist_ne_zero.mpr hw)) e.symm
    refine (hi'.ofReal.mul_const (a w.1 * b w.2)).congr ?_
    refine Eventually.of_forall fun z => ?_
    change ((K z w.1 * K z w.2 : ℝ) : ℂ) * (a w.1 * b w.2) = _
    rw [Complex.ofReal_mul]
    ring
  · apply hi.norm.congr
    filter_upwards [he_diag] with w hw
    have e (z : E3) :
        ‖((K z w.1 : ℂ) * a w.1) * ((K z w.2 : ℂ) * b w.2)‖ =
          (K z w.1 * K z w.2) * ‖a w.1 * b w.2‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn _ _)]
      ring
    simp_rw [e, integral_mul_const, h _ _ hw, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg dist_nonneg, div_eq_mul_inv]
    ring

set_option maxHeartbeats 800000 in
lemma he_Kfold (K : E3 → E3 → ℝ) (hK : Measurable (fun u : E3 × E3 => K u.1 u.2))
    (hn : ∀ z x, 0 ≤ K z x)
    (h : ∀ x y, x ≠ y → (∫ z, K z x * K z y) = (dist x y)⁻¹)
    (a b : (E3 → ℂ)) (ha : AEStronglyMeasurable a) (hb : AEStronglyMeasurable b)
    (hi : Integrable (fun w : E3 × E3 => a w.1 * b w.2 / (dist w.1 w.2 : ℂ))
      (volume.prod volume)) :
    let T := fun (u : (E3 → ℂ)) z => ∫ x, (K z x : ℂ) * u x
    Integrable (fun z => T a z * T b z) ∧
    (∫ z, T a z * T b z) = ∫ x, ∫ y, a x * b y / (dist x y : ℂ) := by
  intro T
  let F := fun (u : (E3 × E3) × E3) =>
    ((K u.2 u.1.1 : ℂ) * a u.1.1) * ((K u.2 u.1.2 : ℂ) * b u.1.2)
  have hF : Integrable F ((volume.prod volume).prod volume) := he_Kint K hK hn h a b ha hb hi
  have eq (z : E3) : (∫ w, F (w,z) ∂(volume.prod volume)) = T a z * T b z :=
    integral_prod_mul (fun x => (K z x : ℂ) * a x) (fun y => (K z y : ℂ) * b y)
  constructor
  · exact hF.integral_prod_right.congr (Eventually.of_forall eq)
  · rw [← integral_prod _ hi]
    calc
      _ = ∫ z, ∫ w, F (w,z) ∂(volume.prod volume) := integral_congr_ae
        (Eventually.of_forall fun z => (eq z).symm)
      _ = ∫ u, F u ∂((volume.prod volume).prod volume) := (integral_prod_symm F hF).symm
      _ = _ := by
        rw [integral_prod F hF]
        refine integral_congr_ae ?_
        filter_upwards [he_diag] with w hw
        exact he_Kidentity K a b h _ _ hw

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma he_Kpair
    (hi : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g →
      Integrable (fun z : E3 × E3 => ‖f z.1‖^2 * ‖g z.2‖^2 / dist z.1 z.2)
        (volume.prod volume))
    (K : E3 → E3 → ℝ) (hK : Measurable (fun u : E3 × E3 => K u.1 u.2))
    (hn : ∀ z x, 0 ≤ K z x)
    (h : ∀ x y, x ≠ y → (∫ z, K z x * K z y) = (dist x y)⁻¹)
    (p q f g : (E3 → ℂ)) (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p) (hq : OMA.S_helium_hartree_fock_ground_state_unique.H1 q) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) :
    let T := fun (u v : (E3 → ℂ)) z => ∫ x, (K z x : ℂ) * (star (u x) * v x)
    Integrable (fun z => T p f z * T q g z) ∧
    (∫ z, T p f z * T q g z) = ∫ x, ∫ y, star (p x * q y) * (f x * g y) / (dist x y : ℂ) := by
  intro T
  let a (x : E3) := star (p x) * f x
  let b (x : E3) := star (q x) * g x
  have ha : AEStronglyMeasurable a := hp.1.aestronglyMeasurable.star.mul hf.1.aestronglyMeasurable
  have hb : AEStronglyMeasurable b := hq.1.aestronglyMeasurable.star.mul hg.1.aestronglyMeasurable
  have he (x y : E3) : a x * b y = star (p x * q y) * (f x * g y) := by
    unfold a b
    rw [star_mul]
    ring
  have hw : Integrable (fun w : E3 × E3 => a w.1 * b w.2 / (dist w.1 w.2 : ℂ))
      (volume.prod volume) := by
    have hu := he_weight p q hp.1 hq.1 (hi p q hp hq)
    have hv := he_weight f g hf.1 hg.1 (hi f g hf hg)
    refine (hu.star.integrable_mul hv).congr (Eventually.of_forall fun w => ?_)
    change star ((Real.sqrt ((dist w.1 w.2)⁻¹) : ℂ) * (p w.1 * q w.2)) *
      ((Real.sqrt ((dist w.1 w.2)⁻¹) : ℂ) * (f w.1 * g w.2)) = a w.1 * b w.2 / (dist w.1 w.2 : ℂ)
    rw [he_root_mul _ _ _ (inv_nonneg.mpr dist_nonneg), Complex.ofReal_inv, he, div_eq_mul_inv, mul_comm]
  obtain ⟨hu, hv⟩ := he_Kfold K hK hn h a b ha hb hw
  refine ⟨hu, ?_⟩
  simp_rw [he] at hv
  exact hv

lemma he_Kadj (K : E3 → E3 → ℝ) (p f : (E3 → ℂ)) (z : E3) :
    (∫ x, (K z x : ℂ) * (star (f x) * p x)) =
      star (∫ x, (K z x : ℂ) * (star (p x) * f x)) := by
  rw [← he_Kstar K (fun x => star (p x) * f x)]
  simp only [star_mul, star_star]

set_option maxHeartbeats 800000 in
/-- Square root of the Coulomb pairing, for complex transition densities.
The same real kernel supplies the bilinear and Hermitian identities. -/
lemma he_coulomb_root
    (hi : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g →
      Integrable (fun z : E3 × E3 => ‖f z.1‖^2 * ‖g z.2‖^2 / dist z.1 z.2)
        (volume.prod volume))
    (p : (E3 → ℂ)) (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p) :
    ∃ S : (E3 → ℂ) → E3 → ℂ,
      (∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → MemLp (S f) 2) ∧
      ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g →
        (∫ x, S f x * S g x) =
          (∫ x, ∫ y, star (p x * p y) * (f x * g y) / (dist x y : ℂ)) ∧
        inner2 (S f) (S g) =
          (∫ x, ∫ y, star (f x * p y) * (p x * g y) / (dist x y : ℂ)) := by
  obtain ⟨K, hK, hn, h⟩ := he_riesz
  let T := fun (u v : (E3 → ℂ)) z => ∫ x, (K z x : ℂ) * (star (u x) * v x)
  have he (f : (E3 → ℂ)) (z : E3) : T f p z = star (T p f z) := he_Kadj K p f z
  refine ⟨T p, ?_, ?_⟩
  · intro f hf
    have hm : AEStronglyMeasurable (T p f) :=
      he_Ksymm K hK (fun x => star (p x) * f x)
        (hp.1.aestronglyMeasurable.star.mul hf.1.aestronglyMeasurable)
    have hh : Integrable (fun z => T f p z * T p f z) :=
      (he_Kpair hi K hK hn h f p p f hf hp hp hf).1
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    simpa only [he, norm_mul, norm_star, sq] using hh.norm
  · intro f g hf hg
    refine ⟨(he_Kpair hi K hK hn h p p f g hp hp hf hg).2, ?_⟩
    have hh : (∫ z, T f p z * T p g z) =
        ∫ x, ∫ y, star (f x * p y) * (p x * g y) / (dist x y : ℂ) :=
      (he_Kpair hi K hK hn h f p p g hf hp hp hg).2
    simp_rw [he] at hh
    exact hh

set_option maxHeartbeats 800000 in
/-- Assemble the test using only the stated one-orbital hypotheses.
The two integrability inputs are already proved in the parent file. -/
lemma he_finish
    (hn : ∀ (Z : ℕ) f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → Integrable (fun x => (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2))
    (hi : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g →
      Integrable (fun z : E3 × E3 => ‖f z.1‖^2 * ‖g z.2‖^2 / dist z.1 z.2)
        (volume.prod volume))
    (h1 : OMA.R_helium_hartree_fock_ground_state_unique_R1_H2_R1.H1)
    (h2 : OMA.R_helium_hartree_fock_ground_state_unique_R1_H2_R1.H2)
    (h3 : H3) :
    OMA.R_helium_hartree_fock_ground_state_unique_R1.H2 := by
  unfold OMA.R_helium_hartree_fock_ground_state_unique_R1.H2
  intro V ε E Z hZ hmax p hp hpu hmin
  let a := (Z:ℝ)^2
  let r := a/1000
  let e := fun x : E3 => ((Real.sqrt ((Z : ℝ)^3 / Real.pi) *
    Real.exp (-(Z : ℝ) * ‖x‖) : ℝ) : ℂ)
  let d := (E Z p + r)/2
  have hp' : OMA.S_helium_hartree_fock_ground_state_unique.H1 p := hp
  have ha : 0 < a := by
    have hpz : 0 < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
    exact sq_pos_of_pos hpz
  obtain ⟨he, heu, hbase⟩ := h1 Z hZ hmax
  obtain ⟨hE, hov⟩ := h2 Z hZ hmax p hp' hpu hmin
  obtain ⟨S, hm, htr⟩ := he_coulomb_root hi p hp'
  have hex := h3 Z hZ hmax p hp' hpu hmin
  obtain ⟨K, hk, hkl, hk0⟩ := he_atomic Z (hn Z)
  obtain ⟨C, hC0, hc, hs, hl, hc0, hrep⟩ := he_pair hi
  have hkε (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) : (K f f).re = ε Z f := by
    rw [hk0 _ hf, Complex.ofReal_re]
  have hKE (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) : E Z f = 2*(K f f).re + (C f f f f).re := by
    rw [hkε _ hf, hc0 _ hf]
  have hleast (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hu : inner2 f f = 1) :
      2*(K p p).re + (C p p p p).re ≤ 2*(K f f).re + (C f f f f).re := by
    rw [← hKE _ hp', ← hKE _ hf]
    exact hmin _ hf hu
  have hstat := he_euler K C hk hkl hc hs hl p hp' hpu hleast
  let A := fun f g => K f g - (d : ℂ) * inner2 f g
  obtain ⟨hA, hAl, ha0⟩ := he_shift_form K d hk hkl
  have hae (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) :
      (A f f).re = ε Z f - d * (inner2 f f).re := by
    rw [ha0, hkε _ hf]
  have heq := he_shift_euler K C p r (E Z p) (hKE _ hp') hstat
  have hdiag : 2*(A p p).re + (C p p p p).re = -r := by
    rw [ha0, hpu, Complex.one_re]
    dsimp only [d]
    rw [hKE _ hp']
    ring
  have hB (f g) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) :
      (∫ x, S f x * S g x) = C p p f g := by
    rw [hC0 _ _ _ _ hp' hp' hf hg]
    exact (htr _ _ hf hg).1
  have hS (f g) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) :
      inner2 (S f) (S g) = C f p p g := by
    rw [hC0 _ _ _ _ hf hp' hp' hg]
    exact (htr _ _ hf hg).2
  have normal (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) :
      (A f f).re + (d+a/8)*(inner2 f f).re =
        ε Z f + a/8*(inner2 f f).re := by
    rw [hae _ hf]
    ring
  have pos (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) :
      0 ≤ (A f f).re + (d+a/8)*(inner2 f f).re + 3*a/8 * ‖inner2 e f‖^2 := by
    rw [normal _ hf]
    exact hbase _ hf
  have ex (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (ho : inner2 p f = 0) :
      (C f p p f).re ≤ (A f f).re + (d+a/8)*(inner2 f f).re +
        3*a/8 * ‖inner2 e f‖^2 + a/16 * (inner2 f f).re := by
    rw [normal _ hf, hC0 _ _ _ _ hf hp' hp' hf]
    exact hex _ hf ho
  have bound := he_bounds a (d+a/8) p e S A C ha.le (he_shift hE) hp' hpu he heu hov
    hA hAl hc hs hl hm hS pos ex r hB heq hdiag hrep
  let T := fun f => S f - inner2 p f • S p
  refine ⟨r, div_pos ha (by norm_num), A, T, fun f hf =>
    (hm _ hf).sub ((hm _ hp').const_mul (inner2 p f)), ?_⟩
  intro m s D L B f g h k hf hg hh hk z
  have hu := bound f g h k hf hg hh hk
  rw [hae f hf, hae g hg, hae h hh, hae k hk] at hu
  exact hu

theorem main : H1 → H2 → H3 → OMA.R_helium_hartree_fock_ground_state_unique_R1.H2 := by
  refine he_finish ?_ ?_
  · intro Z f hf
    obtain ⟨hf, g, hg, hfg⟩ := hf
    have hh := (coulomb_grad_bound (f := f) (g := g) ⟨hf, hg, hfg⟩ 0).1
    simpa only [sub_zero, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hh.const_mul (Z : ℝ)
  · intro f g hf hg
    obtain ⟨hg, k, hk, hgk⟩ := hg
    exact coulomb_prod_integrable_sq (gv := k) hf.1 ⟨hg, hk, hgk⟩

end OMA.R_helium_hartree_fock_ground_state_unique_R1_H2_R1
