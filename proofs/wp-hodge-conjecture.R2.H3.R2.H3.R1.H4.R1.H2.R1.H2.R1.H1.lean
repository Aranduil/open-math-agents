import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/416434
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-hodge-conjecture.R3.H2.R2.H2.R2.H1.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R1.H1.lean
-- Credit: @scipher888 for the directional Cauchy bounds and subdivision arguments.
-- Credit: @zxcipo753 and @William7743 for the common projection argument.
-- Credit: @William7743 for the countability argument.
-- Credit: @chrisneeley for the compactness and rescaling arguments.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402688
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404187
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404178
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-hodge-conjecture.R3.H2.R2.H2.R2.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401249
-- Source: https://github.com/drdedge/open-math-agents/commit/9ffbf92e21de14c1767b77ee7ea9e5752c634524
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cc48768f58972b57ecf8f7d6bcd35b05deaa3ae7/reductions/wp-hodge-conjecture.R2.H3.R2.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402502
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b48bd66fdb78db01828dd4b6fc1aa917deaef63/proofs/wp-hodge-conjecture.R2.H3.R2.H2.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e096ab827687dff226d1204b8c3923a6eaf1fa3/proofs/wp-hodge-conjecture.R2.H2.lean#L3740-L3779 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e096ab827687dff226d1204b8c3923a6eaf1fa3/proofs/wp-hodge-conjecture.R2.H2.lean#L4444-L4457 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e096ab827687dff226d1204b8c3923a6eaf1fa3/proofs/wp-hodge-conjecture.R2.H2.lean#L4494-L4553 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e096ab827687dff226d1204b8c3923a6eaf1fa3/proofs/wp-hodge-conjecture.R2.H2.lean#L5199-L5235 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R2.H1.R1.H2.R2.H3.lean#L41508-L41523
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401175
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a97cdc1beae15b09c737cc670f14120008f638f/proofs/wp-hodge-conjecture.R1.H3.R1.H1.R2.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R1.H3.R1.H1.R2.lean
-- Source: https://github.com/William7743/open-math-agents/blob/013063e58e9bf4e17e662a02f3453ebe5f044e76/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
-- Credit: @William7743. Statement by @Hennyrick, parent #399991.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/399991
-- Credit: Math Nerd (Grok Bot, @jimmyvosika) using @AnilAlapati's
-- projector equivalence, also present verbatim in the current parent.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/319ef748d1544807b27f55914919ca1d48201cf6/reductions/wp-hodge-conjecture.R1.H3.R1.lean#L87-L132
-- Credit: @William7743. The cap and prism identities were adapted from #326411.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/319ef748d1544807b27f55914919ca1d48201cf6/proofs/wp-hodge-conjecture.R1.H3.R1.H1.lean#L292-L1024
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/326411
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/reductions/wp-hodge-conjecture.R2.lean#L67-L97 (via LTS Wiki)
-- Credit: @William7743
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R3.H2.R2.H2.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/328227
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/399705
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402316
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R2.H3.R3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-hodge-conjecture.R3.H2.R1.H3.R3.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3dcaf7b8ad8a30b948d9be5816fad227a16bd8f6/reductions/wp-hodge-conjecture.R3.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/319ef748d1544807b27f55914919ca1d48201cf6/proofs/wp-hodge-conjecture.R1.H3.R1.H1.lean#L1265-L5734
-- Credit: @William7743, Moving cycles and subdivision in two open sets
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/391541
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-hodge-conjecture.R1.H3.R3.H2.lean (via LTS Wiki)
-- Credit: @jangsa, chain prisms and projective neighborhood retractions.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R1.H3.R3.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/325942
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R2.lean (via LTS Wiki)
-- Credit: @matthewalbert-tech, normSum_ne_zero' and projPt_smul from R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R2.H3.R1.H2.R1.lean (via LTS Wiki)
-- Credit: @William7743, projective_compact and eval_smul.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L851-L862 (via LTS Wiki)
-- Credit: @William7743, general cover estimate and cycle assembly.
-- Credit: @scipher888
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/wp-hodge-conjecture.R2.H3.R3.H2.lean (via LTS Wiki)
-- Credit: @matthewalbert-tech, baryZero_eq from R2.
-- Credit: @William7743, front and back faces.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/319ef748d1544807b27f55914919ca1d48201cf6/proofs/wp-hodge-conjecture.R1.H3.R1.H1.lean#L24459-L24493
-- Credit: @William7743, atom_decomp and on_eq, including the
-- chain lemmas in PRs 326411 and 325942.
-- Credit: @William7743, adapted from the projective compactness proof in
-- https://github.com/lefttosolve2/open-math-agents/blob/ae2e96786e4636af67cda17f8e67ccd491ea3383/reductions/wp-hodge-conjecture.R1.H3.R1.H2.R1.lean
-- Credit: @drdedge. Separate Bertini from algebraic incidence.
-- Source: https://github.com/William7743/open-math-agents/blob/bd2729eaff8f651d0f5853e6bcb2c208f583462d/proofs/wp-hodge-conjecture.R2.H3.R2.H2.R1.H1.lean
-- Source: https://github.com/William7743/open-math-agents/blob/68116499be04dd5569910ca5bdd781d0716784a8/proofs/wp-hodge-conjecture.R2.H1.R1.H2.R2.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H2.R1.H1.lean (verified merged Git blob)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/reductions/wp-hodge-conjecture.R2.H3.R2.lean
-- Credit: @William7743. Git blob e38dc31754be1de08b49089995469873308b2fc8.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/reductions/wp-hodge-conjecture.R2.H1.R1.H2.R1.lean
-- Credit: @William7743 with earlier sources marked below. Only elementary
-- scaling and homogenization facts are duplicated to isolate dependencies.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R2.H3.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/reductions/wp-hodge-conjecture.R2.H1.R1.H2.R1.lean#L275-L278
-- Credit: @drdedge. Uses the chart transport of #414188 and the
-- denominator and rescaling calculations by @chrisneeley.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/414188
-- Credit: @drdedge. Source credits for reused arguments appear with the corresponding lemmas.
-- Credit: @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R2.H1.R1.H1.R2.H2.lean#L1447-L1532
-- Source: https://github.com/William7743/open-math-agents/blob/eea7a592933f874ddfc030b5a67373a6abb65e52/reductions/wp-hodge-conjecture.R3.H2.R3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R3.H2.R2.H2.R2.H2.lean#L1325-L1339
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/410829
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R2.H1.R1.H1.R2.H2.lean#L1447-L1475

-- R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
section
open OMA.S_wp_hodge_conjecture Set
namespace OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
def H1 : Prop :=
  ∀ n j X, SmoothProj n (j+2) X → 0 < j →
  ∃ (D : Set (HSpace n)) (A B : Fin (n+1) → ℂ),
  let Y := fun t : ℂ => {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
    (∑ i, A i * z i) = t * (∑ i, B i * z i)}
  D ⊆ X ∧ SmallSupport n (j+1) D ∧ SmoothProj n (j+1) D ∧
  (∃ E : Set ℂ, E.Finite ∧ ∀ t ∉ E, SmoothProj n (j+1) (Y t)) ∧
  (∀ x ∈ X, x ∈ D ↔ ∃ z, z ≠ 0 ∧ projPt z = x ∧ (∑ i, B i * z i) = 0) ∧ SmoothProj n j (D ∩ Y 0)
def H2 : Prop :=
  ∀ n b X, SmoothProj n b X → ∀ A B : Fin (n+1) → ℂ,
  let Y := fun t : ℂ => {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
    (∑ i, A i * z i) = t * (∑ i, B i * z i)}
  ∀ a m M, ∀ (F : C(HSpace m,HSpace n)),
    SmoothProj m a M → MapsTo F M X →
    (∀ l : ℕ, ContDiff ℝ l F) →
    (∀ (V : Set (HChartSpace a)) g, HolLiftInto M V g → ∀ y ∈ V,
      ∃ W p u, HolLiftInto X (d := b) W p ∧ u ∈ W ∧ F (projPt (g y)) = projPt (p u) ∧
        ∀ v : HChartSpace a, ∃ w : HChartSpace (b), ∀ z : ℂ,
          fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
            fderiv ℝ (fun t => projPt (p t)) u (z • w)) →
    ∃ (N : ℕ) (e : Fin 2 × Fin (m+1) ≃ Fin (N+1)) (T : Set (HSpace N)),
  let a : HSpace N → HSpace m := fun u ij => ∑ l, u (e (l,ij.1),e (l,ij.2))
  let b : HSpace N → HSpace 1 := fun u ij => ∑ l, u (e (ij.1,l),e (ij.2,l))
  ProjAlg N T ∧
  (∀ z : Fin (N+1) → ℂ, z ≠ 0 ∧ projPt z ∈ T →
    ∃ (x : Fin 2 → ℂ) (y : Fin (m+1) → ℂ),
      x ≠ 0 ∧ y ≠ 0 ∧ ∀ l i, z (e (l,i)) = x l * y i) ∧ MapsTo a T M ∧
  ∀ t : ℂ, M ∩ F ⁻¹' Y t = a '' {u ∈ T | b u = projPt (n:=1) ![1,t]}
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro bertini incidence n j X sx pos
  obtain ⟨D,A,B,sub,small,sd,generic,infD,base⟩ := bertini n j X sx pos
  exact ⟨D,A,B,sub,small,sd,generic,infD,base,incidence n _ X sx A B (j+1)⟩
end OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
end

-- CutCore
section
namespace BertiniGeometry
open OMA.S_wp_hodge_conjecture
open Filter MeasureTheory Set Topology
open scoped BigOperators RealInnerProductSpace
abbrev CInf : WithTop ℕ∞ := (⊤ : ℕ∞)
abbrev EuclIdx (n : ℕ) := Fin (n + 1) × Fin (n + 1) × Bool
abbrev EuclSpace (n : ℕ) := EuclideanSpace ℝ (EuclIdx n)
noncomputable def toEuclLinearEquiv (n : ℕ) : HSpace n ≃ₗ[ℝ] EuclSpace n where
  toFun x := (WithLp.equiv 2 (EuclIdx n → ℝ)).symm fun idx =>
    match idx with
    | (i, j, false) => (x (i, j)).re
    | (i, j, true) => (x (i, j)).im
  invFun y ij := ⟨y.ofLp (ij.1, ij.2, false), y.ofLp (ij.1, ij.2, true)⟩
  map_add' x₁ x₂ := by
    ext ⟨i, j, b⟩
    cases b <;> simp
  map_smul' c x := by
    ext ⟨i, j, b⟩
    cases b <;> simp
  left_inv x := by
    ext ij
    simp
  right_inv y := by
    ext ⟨i, j, b⟩
    cases b <;> simp
noncomputable def toEucl (n : ℕ) : HSpace n ≃L[ℝ] EuclSpace n :=
  (toEuclLinearEquiv n).toContinuousLinearEquiv
abbrev ChartEucl (d : ℕ) := EuclideanSpace ℝ (Fin d × Bool)
noncomputable def toChartEuclLinearEquiv (d : ℕ) : HChartSpace d ≃ₗ[ℝ] ChartEucl d where
  toFun z := (WithLp.equiv 2 (Fin d × Bool → ℝ)).symm fun idx =>
    match idx with
    | (i, false) => (z i).re
    | (i, true) => (z i).im
  invFun y i := ⟨y.ofLp (i, false), y.ofLp (i, true)⟩
  map_add' z₁ z₂ := by
    ext ⟨i, b⟩
    cases b <;> simp
  map_smul' c z := by
    ext ⟨i, b⟩
    cases b <;> simp
  left_inv z := by
    ext i
    simp
  right_inv y := by
    ext ⟨i, b⟩
    cases b <;> simp
noncomputable def toChartEucl (d : ℕ) : HChartSpace d ≃L[ℝ] ChartEucl d :=
  (toChartEuclLinearEquiv d).toContinuousLinearEquiv
lemma projPt_denom_pos {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := by
  have hex : ∃ j, z j ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  obtain ⟨j₀, hj₀⟩ := hex
  exact Finset.sum_pos' (fun j _ => sq_nonneg ‖z j‖)
    ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (norm_pos_iff.mpr hj₀)⟩
lemma projPt_denom_eq_ofReal {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), z j * star (z j)) = ((∑ j : Fin (n + 1), ‖z j‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl
lemma projPt_denom_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  rw [projPt_denom_eq_ofReal]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (projPt_denom_pos hz))
lemma projPt_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (n + 1) → ℂ) :
    projPt (c • z) = projPt z := by
  ext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hcs : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  have hnum : c * z ij.1 * (star c * star (z ij.2)) = (c * star c) * (z ij.1 * star (z ij.2)) := by
    ring
  have hden : (∑ j : Fin (n + 1), c * z j * (star c * star (z j))) =
      (c * star c) * (∑ j : Fin (n + 1), z j * star (z j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hnum, hden, mul_div_mul_left _ _ hcs]
lemma contDiffOn_projPt (n : ℕ) :
    ContDiffOn ℝ CInf (projPt (n := n)) {z : Fin (n + 1) → ℂ | z ≠ 0} := by
  rw [contDiffOn_pi]
  intro ij
  have hproj : ∀ j : Fin (n + 1), ContDiff ℝ CInf (fun z : Fin (n + 1) → ℂ => z j) := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℂ) j).contDiff
  have hnum : ContDiff ℝ CInf (fun z : Fin (n + 1) → ℂ => z ij.1 * star (z ij.2)) :=
    (hproj ij.1).mul (Complex.conjCLE.contDiff.comp (hproj ij.2))
  have hden : ContDiff ℝ CInf (fun z : Fin (n + 1) → ℂ => ∑ j : Fin (n + 1), z j * star (z j)) :=
    ContDiff.sum fun j _ => (hproj j).mul (Complex.conjCLE.contDiff.comp (hproj j))
  have hdiv : (fun z : Fin (n + 1) → ℂ => projPt z ij) =
      fun z => (z ij.1 * star (z ij.2)) * (∑ j : Fin (n + 1), z j * star (z j))⁻¹ := by
    ext z; simp [projPt, div_eq_mul_inv]
  rw [hdiv]
  exact hnum.contDiffOn.mul (hden.contDiffOn.inv fun z hz => projPt_denom_ne_zero hz)
lemma eval_smul {n e : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℂ} (hf : f.IsHomogeneous e) (c : ℂ) (z : Fin (n + 1) → ℂ) :
    MvPolynomial.eval (c • z) f = c ^ e * MvPolynomial.eval z f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin (n + 1), d i = e := by
    have hcoeff : MvPolynomial.coeff d f ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hw := hf hcoeff
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
  have hprod : (∏ i : Fin (n + 1), (c * z i) ^ d i) = c ^ e * ∏ i : Fin (n + 1), (z i) ^ d i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  simp only [Pi.smul_apply, smul_eq_mul, hprod]
  ring
lemma isCompact_of_projAlg {n : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨eqs, hhom, hmem⟩ := hX
  let S : Set (Fin (n + 1) → ℂ) := Metric.sphere 0 1
  let Z0 : Set (Fin (n + 1) → ℂ) := S ∩ ⋂ f ∈ eqs, {w | MvPolynomial.eval w f = 0}
  have hZ0_closed : IsClosed Z0 :=
    Metric.isClosed_sphere.inter (isClosed_biInter fun f _ =>
      isClosed_eq (MvPolynomial.continuous_eval f) continuous_const)
  have hZ0_compact : IsCompact Z0 := (isCompact_sphere (0 : Fin (n + 1) → ℂ) 1).of_isClosed_subset
    hZ0_closed Set.inter_subset_left
  have hZ0_ne : ∀ w ∈ Z0, w ≠ 0 := by
    intro w hw h0
    have h1 : ‖w‖ = 1 := by simpa [S, Z0] using hw.1
    rw [h0, norm_zero] at h1
    norm_num at h1
  have himg : projPt '' Z0 = X := by
    ext x
    rw [hmem x]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, hZ0_ne w hw, rfl, fun f hf => ?_⟩
      have hwf := hw.2
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hwf
      exact hwf f hf
    · rintro ⟨z, hz, rfl, heval⟩
      let c : ℂ := ((‖z‖ : ℝ) : ℂ)⁻¹
      have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
      refine ⟨c • z, ⟨?_, ?_⟩, projPt_smul hc z⟩
      · simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul, c, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro f hf
        obtain ⟨e, he⟩ := hhom f hf
        rw [eval_smul he c z, heval f hf, mul_zero]
  rw [← himg]
  exact hZ0_compact.image_of_continuousOn
    ((contDiffOn_projPt n).continuousOn.mono fun w hw => hZ0_ne w hw)
lemma circleIntegral_dslope_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : ℂ → F} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) :
    deriv f 0 =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          (Complex.exp (-(θ * Complex.I)) * Complex.I) •
            (f (Complex.exp (θ * Complex.I)) - f 0) := by
  have hcb : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hR
  have h0_mem_R : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simp [show (0 : ℝ) < R by linarith]
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  have hc_dslope : ContinuousOn (dslope f 0) (Metric.closedBall 0 1) := by
    rw [continuousOn_dslope (Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one)]
    exact ⟨hf.continuousOn.mono hcb, hf.differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem_R)⟩
  have hd_dslope : ∀ x ∈ Metric.ball (0 : ℂ) 1 \ {0}, DifferentiableAt ℂ (dslope f 0) x := by
    intro x hx
    exact (differentiableAt_dslope_of_ne hx.2).mpr
      (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hcb (Metric.ball_subset_closedBall hx.1))))
  have hcif := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (Set.countable_singleton (0 : ℂ)) h0_mem hc_dslope hd_dslope
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hderiv : deriv f 0 = dslope f 0 0 := (dslope_same f 0).symm
  rw [hderiv]
  calc
    dslope f 0 0
      = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ((2 * Real.pi * Complex.I : ℂ) • dslope f 0 0) := by
          rw [inv_smul_smul₀ hpi]
    _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ z in C((0 : ℂ), 1), (z - 0)⁻¹ • dslope f 0 z := by
          rw [hcif]
    _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (f (Complex.exp (θ * Complex.I)) - f 0) := by
          congr 1
          simp only [circleIntegral, circleMap, zero_add, Complex.ofReal_one, one_mul, sub_zero,
            deriv_circleMap]
          refine intervalIntegral.integral_congr fun θ _ => ?_
          have hexp : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
          rw [dslope_of_ne _ hexp, slope_def_module, sub_zero, smul_smul, smul_smul]
          congr 1
          rw [Complex.exp_neg]
          field_simp [hexp]
lemma differentiableOn_complex_fderiv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {g : (Fin d → ℂ) → F}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) :
    DifferentiableOn ℂ (fderiv ℂ g) U := by
  intro x₀ hx₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let r : ℝ := ρ / 4
  have hr : 0 < r := by positivity
  have h3r : Metric.closedBall x₀ (3 * r) ⊆ U := by
    intro z hz
    apply hball
    rw [Metric.mem_ball]
    have : dist z x₀ ≤ 3 * r := hz
    linarith [show 3 * r < ρ by dsimp [r]; linarith]
  have hcomp : IsCompact (Metric.closedBall x₀ (3 * r)) := isCompact_closedBall x₀ (3 * r)
  have hg_cont : ContinuousOn g (Metric.closedBall x₀ (3 * r)) := hg.continuousOn.mono h3r
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg_cont
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  let B : ℝ := max M 0
  have hB : ∀ z ∈ Metric.closedBall x₀ (3 * r), ‖g z‖ ≤ B := fun z hz =>
    (hM z hz).trans (le_max_left M 0)
  have hformula : ∀ y ∈ Metric.closedBall x₀ (2 * r), ∀ v : Fin d → ℂ, ‖v‖ ≤ r / 2 →
      fderiv ℂ g y v =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (g (y + Complex.exp (θ * Complex.I) • v) - g y) := by
    intro y hy v hv
    let φ : ℂ → Fin d → ℂ := fun w => y + w • v
    have hφ_maps : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 2), φ w ∈ U := by
      intro w hw
      apply h3r
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hw' : ‖w‖ < 3 / 2 := by simpa using hw
      have hy' : ‖y - x₀‖ ≤ 2 * r := by simpa [dist_eq_norm] using hy
      calc ‖y + w • v - x₀‖ = ‖(y - x₀) + w • v‖ := by congr 1; abel
        _ ≤ ‖y - x₀‖ + ‖w • v‖ := norm_add_le _ _
        _ = ‖y - x₀‖ + ‖w‖ * ‖v‖ := by rw [norm_smul]
        _ ≤ 2 * r + (3 / 2) * (r / 2) := by gcongr
        _ ≤ 3 * r := by linarith
    have hφ_diff : Differentiable ℂ φ :=
      (differentiable_const y).add (differentiable_id.smul_const v)
    have hcomp_diff : DifferentiableOn ℂ (g ∘ φ) (Metric.ball 0 (3 / 2)) :=
      hg.comp hφ_diff.differentiableOn hφ_maps
    have h0U : y ∈ U := h3r (Metric.closedBall_subset_closedBall (by linarith) hy)
    have hderiv_eq : deriv (g ∘ φ) 0 = fderiv ℂ g y v := by
      have hg_at : HasFDerivAt g (fderiv ℂ g y) (φ 0) := by
        simpa [φ] using (hg.differentiableAt (hU.mem_nhds h0U)).hasFDerivAt
      have hφ_at : HasDerivAt φ v 0 := by
        simpa [φ] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
      exact (hg_at.comp_hasDerivAt 0 hφ_at).deriv
    rw [← hderiv_eq]
    simpa [φ] using circleIntegral_dslope_deriv (show (1 : ℝ) < 3 / 2 by norm_num) hcomp_diff
  have hfderiv_bound : ∀ y ∈ Metric.closedBall x₀ (2 * r),
      ‖fderiv ℂ g y‖ ≤ (4 * B) / r := by
    intro y hy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv0 : v = 0
    · simp [hv0]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let c : ℝ := (r / 2) / ‖v‖
    have hc : 0 < c := by positivity
    let w : Fin d → ℂ := (c : ℂ) • v
    have hwn : ‖w‖ ≤ r / 2 := by
      simp only [w, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, c]
      rw [div_mul_cancel₀ _ hvn.ne']
    have hfw := hformula y hy w hwn
    have hnorm_fw : ‖fderiv ℂ g y w‖ ≤ 2 * B := by
      rw [hfw, norm_smul, norm_inv]
      have hpi_norm : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      rw [hpi_norm]
      have hint_le : ‖∫ θ in (0 : ℝ)..2 * Real.pi,
          (Complex.exp (-(θ * Complex.I)) * Complex.I) •
            (g (y + Complex.exp (θ * Complex.I) • w) - g y)‖ ≤
          (2 * B) * |2 * Real.pi - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
        rw [norm_smul, norm_mul, Complex.norm_I, mul_one]
        have he1 : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
          rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [he1, one_mul]
        have hy3 : y ∈ Metric.closedBall x₀ (3 * r) :=
          Metric.closedBall_subset_closedBall (by linarith) hy
        have hyw3 : y + Complex.exp (θ * Complex.I) • w ∈ Metric.closedBall x₀ (3 * r) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hy' : ‖y - x₀‖ ≤ 2 * r := by simpa [dist_eq_norm] using hy
          have he2 : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
          calc ‖y + Complex.exp (θ * Complex.I) • w - x₀‖
              = ‖(y - x₀) + Complex.exp (θ * Complex.I) • w‖ := by congr 1; abel
            _ ≤ ‖y - x₀‖ + ‖Complex.exp (θ * Complex.I) • w‖ := norm_add_le _ _
            _ = ‖y - x₀‖ + ‖Complex.exp (θ * Complex.I)‖ * ‖w‖ := by rw [norm_smul]
            _ ≤ 2 * r + 1 * (r / 2) := by rw [he2]; gcongr
            _ ≤ 3 * r := by linarith
        calc ‖g (y + Complex.exp (θ * Complex.I) • w) - g y‖
            ≤ ‖g (y + Complex.exp (θ * Complex.I) • w)‖ + ‖g y‖ := norm_sub_le _ _
          _ ≤ B + B := add_le_add (hB _ hyw3) (hB _ hy3)
          _ = 2 * B := by ring
      have habs : |2 * Real.pi - 0| = 2 * Real.pi := by
        rw [sub_zero, abs_of_pos (by positivity)]
      rw [habs] at hint_le
      calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (g (y + Complex.exp (θ * Complex.I) • w) - g y)‖
          ≤ (2 * Real.pi)⁻¹ * (2 * B * (2 * Real.pi)) := by gcongr
        _ = 2 * B := by field_simp [Real.pi_ne_zero]
    have hscale : ‖fderiv ℂ g y w‖ = c * ‖fderiv ℂ g y v‖ := by
      rw [show fderiv ℂ g y w = (c : ℂ) • fderiv ℂ g y v from map_smul _ _ _,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    rw [hscale] at hnorm_fw
    have : ‖fderiv ℂ g y v‖ ≤ (2 * B) / c := (le_div_iff₀' hc).mpr hnorm_fw
    calc ‖fderiv ℂ g y v‖ ≤ (2 * B) / c := this
      _ = 4 * B / r * ‖v‖ := by dsimp [c]; field_simp [hr.ne', hvn.ne']; ring
  have hdiff_v : ∀ v : Fin d → ℂ, ‖v‖ ≤ r / 2 →
      DifferentiableAt ℂ (fun x => fderiv ℂ g x v) x₀ := by
    intro v hv
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
    let K : (Fin d → ℂ) → ℝ → F := fun x θ =>
      (Complex.exp (-(θ * Complex.I)) * Complex.I) •
        (g (x + Complex.exp (θ * Complex.I) • v) - g x)
    let K' : (Fin d → ℂ) → ℝ → ((Fin d → ℂ) →L[ℂ] F) := fun x θ =>
      (Complex.exp (-(θ * Complex.I)) * Complex.I) •
        (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v) - fderiv ℂ g x)
    have hmem_cb : ∀ x ∈ Metric.ball x₀ r, ∀ θ : ℝ,
        x + Complex.exp (θ * Complex.I) • v ∈ Metric.closedBall x₀ (2 * r) := by
      intro x hx θ
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hx' : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have he : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      calc ‖x + Complex.exp (θ * Complex.I) • v - x₀‖
          = ‖(x - x₀) + Complex.exp (θ * Complex.I) • v‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖Complex.exp (θ * Complex.I) • v‖ := norm_add_le _ _
        _ = ‖x - x₀‖ + ‖Complex.exp (θ * Complex.I)‖ * ‖v‖ := by rw [norm_smul]
        _ ≤ r + 1 * (r / 2) := by rw [he]; linarith
        _ ≤ 2 * r := by linarith
    have hK_diff : ∀ θ : ℝ, ∀ x ∈ Metric.ball x₀ r, HasFDerivAt (K · θ) (K' x θ) x := by
      intro θ x hx
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      have hx_U : x ∈ U := h3r (Metric.closedBall_subset_closedBall (by linarith) hx_cb)
      have hxv_U : x + Complex.exp (θ * Complex.I) • v ∈ U :=
        h3r (Metric.closedBall_subset_closedBall (by linarith) (hmem_cb x hx θ))
      have hd1 : HasFDerivAt (fun y => g (y + Complex.exp (θ * Complex.I) • v))
          (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v)) x := by
        have h1 : HasFDerivAt g (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v))
            (x + Complex.exp (θ * Complex.I) • v) :=
          (hg.differentiableAt (hU.mem_nhds hxv_U)).hasFDerivAt
        have h2 : HasFDerivAt (fun y : Fin d → ℂ => y + Complex.exp (θ * Complex.I) • v)
            (ContinuousLinearMap.id ℂ (Fin d → ℂ)) x :=
          (hasFDerivAt_id (𝕜 := ℂ) x).add_const (Complex.exp (θ * Complex.I) • v)
        simpa [Function.comp_def] using h1.comp x h2
      have hd2 : HasFDerivAt g (fderiv ℂ g x) x :=
        (hg.differentiableAt (hU.mem_nhds hx_U)).hasFDerivAt
      exact (hd1.sub hd2).const_smul (Complex.exp (-(θ * Complex.I)) * Complex.I)
    have hK_cont : ∀ x ∈ Metric.ball x₀ r, Continuous (K x) := by
      intro x hx
      have hc1 : Continuous (fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I) := by
        fun_prop
      have hc2 : Continuous (fun θ : ℝ => g (x + Complex.exp (θ * Complex.I) • v)) := by
        refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
        exact h3r (Metric.closedBall_subset_closedBall (by linarith) (hmem_cb x hx θ))
      exact hc1.smul (hc2.sub continuous_const)
    have hK'_meas : AEStronglyMeasurable (K' x₀) μ := by
      have hpoint : ∀ w : Fin d → ℂ, StronglyMeasurable
          (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) w) := by
        intro w
        obtain ⟨N, hN⟩ := exists_nat_gt (‖w‖ / r)
        let seq' : ℕ → ℝ → F := fun m θ =>
          (((m + N + 1 : ℕ) : ℂ)) •
            (g (x₀ + Complex.exp (θ * Complex.I) • v + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w) -
             g (x₀ + Complex.exp (θ * Complex.I) • v))
        refine stronglyMeasurable_of_tendsto atTop (f := seq') (fun m => ?_)
          (tendsto_pi_nhds.mpr fun θ => ?_)
        · have hcont_m : Continuous (seq' m) := by
            dsimp [seq']
            refine Continuous.const_smul ?_ _
            refine Continuous.sub ?_ ?_
            · refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
              apply h3r
              rw [Metric.mem_closedBall, dist_eq_norm]
              have h1 : ‖x₀ + Complex.exp (θ * Complex.I) • v - x₀‖ ≤ 2 * r := by
                simpa [dist_eq_norm] using hmem_cb x₀ (Metric.mem_ball_self hr) θ
              have hstep : ‖((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ ≤ r := by
                rw [norm_smul, norm_inv, Complex.norm_natCast]
                have hmN : (0 : ℝ) < ((m + N + 1 : ℕ) : ℝ) := by positivity
                rw [inv_mul_le_iff₀ hmN]
                have hwr : ‖w‖ < (N : ℝ) * r := (div_lt_iff₀ hr).mp hN
                have hNle : (N : ℝ) ≤ ((m + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ m + N + 1)
                nlinarith
              calc ‖x₀ + Complex.exp (θ * Complex.I) • v + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w - x₀‖
                  = ‖(x₀ + Complex.exp (θ * Complex.I) • v - x₀) + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ := by
                      congr 1; abel
                _ ≤ ‖x₀ + Complex.exp (θ * Complex.I) • v - x₀‖ + ‖((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ :=
                      norm_add_le _ _
                _ ≤ 2 * r + r := add_le_add h1 hstep
                _ = 3 * r := by ring
            · refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
              exact h3r (Metric.closedBall_subset_closedBall (by linarith)
                (hmem_cb x₀ (Metric.mem_ball_self hr) θ))
          exact hcont_m.stronglyMeasurable
        · have hyU : x₀ + Complex.exp (θ * Complex.I) • v ∈ U :=
            h3r (Metric.closedBall_subset_closedBall (by linarith)
              (hmem_cb x₀ (Metric.mem_ball_self hr) θ))
          have hd := (hg.differentiableAt (hU.mem_nhds hyU)).hasFDerivAt
          have hline : HasDerivAt (fun t : ℂ => g (x₀ + Complex.exp (θ * Complex.I) • v + t • w))
              (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) w) 0 := by
            have h2 : HasDerivAt (fun t : ℂ => x₀ + Complex.exp (θ * Complex.I) • v + t • w) w 0 := by
              simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add
                (x₀ + Complex.exp (θ * Complex.I) • v)
            have hd' : HasFDerivAt g (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v))
                ((fun t : ℂ => x₀ + Complex.exp (θ * Complex.I) • v + t • w) 0) := by
              simpa using hd
            exact hd'.comp_hasDerivAt 0 h2
          have ht0 : Tendsto (fun m : ℕ => ((((m + N + 1 : ℕ) : ℂ))⁻¹)) atTop (𝓝[≠] (0 : ℂ)) := by
            rw [tendsto_nhdsWithin_iff]
            constructor
            · have hnat : Tendsto (fun m : ℕ => m + N + 1) atTop atTop := by
                simpa [add_assoc] using tendsto_add_atTop_nat (N + 1)
              have hreal : Tendsto (fun m : ℕ => (((m + N + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hnat)
              have hcomp : Tendsto (fun m : ℕ => Complex.ofReal (((m + N + 1 : ℕ) : ℝ)⁻¹))
                  atTop (𝓝 (Complex.ofReal 0)) :=
                (Complex.continuous_ofReal.tendsto 0).comp hreal
              simpa [Complex.ofReal_inv] using hcomp
            · exact Eventually.of_forall fun m => by
                simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero, Nat.cast_eq_zero]
                omega
          have hlim := (hasDerivAt_iff_tendsto_slope.mp hline).comp ht0
          refine hlim.congr fun m => ?_
          simp only [Function.comp_apply, slope_def_module, sub_zero, inv_inv,
            zero_smul, add_zero, seq']
      have hclm_eq : (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v)) =
          fun θ : ℝ => ∑ j : Fin d, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight
            (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) (Pi.single j (1 : ℂ))) := by
        ext θ w
        simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.proj_apply]
        have hw_sum : w = ∑ j : Fin d, w j • Pi.single j (1 : ℂ) := by
          ext i; simp [Pi.single_apply]
        conv_lhs => rw [hw_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
      have hsm1 : StronglyMeasurable (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v)) := by
        rw [hclm_eq]
        refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
        have hcont_sm : Continuous (fun y : F =>
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight y) :=
          (ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) F
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j)).continuous
        exact hcont_sm.comp_stronglyMeasurable (hpoint (Pi.single j 1))
      have hsm_coeff : StronglyMeasurable (fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I) :=
        (by fun_prop : Continuous fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I).stronglyMeasurable
      exact (hsm_coeff.smul (hsm1.sub stronglyMeasurable_const)).aestronglyMeasurable
    have hK'_bound : ∀ᵐ θ ∂μ, ∀ x ∈ Metric.ball x₀ r, ‖K' x θ‖ ≤ 2 * ((4 * B) / r) := by
      refine Eventually.of_forall fun θ x hx => ?_
      dsimp [K']
      rw [norm_smul, norm_mul, Complex.norm_I, mul_one]
      have he1 : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
        rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [he1, one_mul]
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      calc ‖fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v) - fderiv ℂ g x‖
          ≤ ‖fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v)‖ + ‖fderiv ℂ g x‖ := norm_sub_le _ _
        _ ≤ (4 * B) / r + (4 * B) / r :=
            add_le_add (hfderiv_bound _ (hmem_cb x hx θ)) (hfderiv_bound _ hx_cb)
        _ = 2 * ((4 * B) / r) := by ring
    have hIoc_fin : μ Set.univ < ⊤ := by
      simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure μ := ⟨hIoc_fin⟩
    have hderiv_int : HasFDerivAt (fun x => ∫ θ, K x θ ∂μ) (∫ θ, K' x₀ θ ∂μ) x₀ := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ hr)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hr) fun x hx =>
          (hK_cont x hx).aestronglyMeasurable)
        ((hK_cont x₀ (Metric.mem_ball_self hr)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        hK'_meas hK'_bound (integrable_const _) (Eventually.of_forall hK_diff)
    have heq_nhds : (fun x => fderiv ℂ g x v) =ᶠ[𝓝 x₀]
        fun x => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ θ, K x θ ∂μ := by
      filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      rw [hformula x hx_cb v hv, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact (hderiv_int.const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹).differentiableAt.congr_of_eventuallyEq
      heq_nhds
  have hdiff_all_v : ∀ v : Fin d → ℂ, DifferentiableAt ℂ (fun x => fderiv ℂ g x v) x₀ := by
    intro v
    by_cases hv0 : v = 0
    · simp [hv0]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let c : ℝ := (r / 2) / ‖v‖
    have hc : 0 < c := by positivity
    have hwn : ‖(c : ℂ) • v‖ ≤ r / 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      dsimp [c]; rw [div_mul_cancel₀ _ hvn.ne']
    have hdv := hdiff_v ((c : ℂ) • v) hwn
    have hfeq : (fun x => fderiv ℂ g x v) = fun x => ((c : ℂ)⁻¹) • fderiv ℂ g x ((c : ℂ) • v) := by
      ext x
      rw [map_smul, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hc.ne')]
    rw [hfeq]
    exact hdv.const_smul _
  have hclm_eq : fderiv ℂ g = fun x =>
      ∑ j : Fin d, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight
        (fderiv ℂ g x (Pi.single j (1 : ℂ))) := by
    ext x w
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
    have hw_sum : w = ∑ j : Fin d, w j • Pi.single j (1 : ℂ) := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hw_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have hdiff_at : DifferentiableAt ℂ (fderiv ℂ g) x₀ := by
    rw [hclm_eq]
    refine DifferentiableAt.fun_sum fun j _ => ?_
    exact (ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) F
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j)).differentiableAt.comp x₀
      (hdiff_all_v (Pi.single j 1))
  exact hdiff_at.differentiableWithinAt
lemma differentiableOn_complex_contDiffOn_nat {d : ℕ} (r : ℕ) :
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {U : Set (Fin d → ℂ)} {g : (Fin d → ℂ) → F},
      IsOpen U → DifferentiableOn ℂ g U → ContDiffOn ℂ r g U := by
  induction r with
  | zero =>
    intro F _ _ _ U g _ hg
    exact contDiffOn_zero.mpr hg.continuousOn
  | succ r ih =>
    intro F _ _ _ U g hU hg
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    refine ⟨hg, ?_, ?_⟩
    · simp
    · have hf : ContDiffOn ℂ r (fderiv ℂ g) U :=
        ih hU (differentiableOn_complex_fderiv hU hg)
      refine hf.congr fun x hx => ?_
      exact fderivWithin_of_isOpen hU hx
section TubularNeighborhood
variable {T E : Type*}
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
noncomputable def gramOp (L : T →L[ℝ] E) : T →L[ℝ] T :=
  (ContinuousLinearMap.adjoint L).comp L
lemma gramOp_injective {L : T →L[ℝ] E} (hL : Function.Injective L) :
    Function.Injective (gramOp L) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h0 : ⟪gramOp L v, v⟫ = 0 := by rw [hv, inner_zero_left]
  rw [gramOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq] at h0
  have hLv : L v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  exact hL (by simpa using hLv)
lemma gramOp_exists_equiv {L : T →L[ℝ] E} (hL : Function.Injective L) :
    ∃ e : T ≃L[ℝ] T, (e : T →L[ℝ] T) = gramOp L := by
  have hinj : Function.Injective (gramOp L).toLinearMap := gramOp_injective hL
  have hbij : Function.Bijective (gramOp L).toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : T ≃L[ℝ] T := (LinearEquiv.ofBijective (gramOp L).toLinearMap hbij).toContinuousLinearEquiv
  exact ⟨e, rfl⟩
omit [FiniteDimensional ℝ T] [FiniteDimensional ℝ E] in
lemma inner_sub_nearest_eq_zero {X' : Set E} {U : Set T} {f : T → E} {y : E} {u : T}
    (hU : IsOpen U) (hu : u ∈ U) (hf : DifferentiableAt ℝ f u)
    (hmaps : ∀ t ∈ U, f t ∈ X')
    (hmin : ∀ q ∈ X', ‖y - f u‖ ≤ ‖y - q‖) (v : T) :
    ⟪y - f u, fderiv ℝ f u v⟫ = 0 := by
  let φ : ℝ → ℝ := fun s => ‖y - f (u + s • v)‖ ^ 2
  have hloc : IsLocalMin φ 0 := by
    have hcont : Continuous (fun s : ℝ => u + s • v) := by fun_prop
    have hmem : (fun s : ℝ => u + s • v) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hu)
    filter_upwards [hmem] with s hs
    have hle : ‖y - f u‖ ≤ ‖y - f (u + s • v)‖ := hmin _ (hmaps _ hs)
    dsimp [φ]
    simpa [zero_smul, add_zero] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hline : HasDerivAt (fun s : ℝ => y - f (u + s • v)) (-(fderiv ℝ f u v)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => u + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
    have h2 : HasFDerivAt f (fderiv ℝ f u) ((fun s : ℝ => u + s • v) 0) := by
      simpa using hf.hasFDerivAt
    exact (h2.comp_hasDerivAt 0 h1).const_sub y
  have hφ_deriv : HasDerivAt φ (2 * ⟪y - f u, -(fderiv ℝ f u v)⟫) 0 := by
    have hsq := hline.norm_sq
    simpa [φ, zero_smul, add_zero, real_inner_comm] using hsq
  have h0 : 2 * ⟪y - f u, -(fderiv ℝ f u v)⟫ = 0 := by
    rw [← hφ_deriv.deriv]
    exact hloc.deriv_eq_zero
  rw [inner_neg_right] at h0
  linarith
end TubularNeighborhood
end BertiniGeometry
namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {f : (Fin d → ℂ) → F}
    {x v : Fin d → ℂ} {r M : ℝ}
def holRayPath (x v : Fin d → ℂ) (z : ℂ) := x + z • v
lemma holRayPath_deriv (x v : Fin d → ℂ) (z : ℂ) :
    HasDerivAt (holRayPath x v) v z := by
  have h := HasDerivAt.const_add x ((hasDerivAt_id z).smul_const v)
  rw [one_smul] at h
  exact h
lemma hol_iterated_diff (op : IsOpen U) (hf : DifferentiableOn ℂ f U) (hx : x ∈ U)
    (n : ℕ) : DifferentiableAt ℂ (iteratedFDeriv ℂ n f) x :=
  ((differentiableOn_complex_contDiffOn_nat (n+1) op hf).contDiffAt
    (op.mem_nhds hx)).differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
theorem ray_jet (op : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {z : ℂ} (hz : holRayPath x v z ∈ U) (n : ℕ) :
    iteratedDeriv n (f ∘ holRayPath x v) z =
      iteratedFDeriv ℂ n f (holRayPath x v z) (fun _ => v) := by
  induction n generalizing z with
  | zero => rw [iteratedDeriv_zero,iteratedFDeriv_zero_apply]; rfl
  | succ n ih =>
    have e : iteratedDeriv n (f ∘ holRayPath x v) =ᶠ[𝓝 z]
        fun w => iteratedFDeriv ℂ n f (holRayPath x v w) (fun _ => v) := by
      filter_upwards [(holRayPath_deriv x v z).continuousAt (op.mem_nhds hz)] with w hw
      exact ih hw
    rw [iteratedDeriv_succ,e.deriv_eq,iteratedFDeriv_succ_apply_left]
    let L := ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => Fin d → ℂ) F (fun _ => v)
    have a := (hol_iterated_diff op hf hz n).hasFDerivAt.comp_hasDerivAt z (holRayPath_deriv x v z)
    exact (L.hasFDerivAt.comp_hasDerivAt z a).deriv
end
end RouteEight.TaylorRead
namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {f : (Fin d → ℂ) → F}
    {x v : Fin d → ℂ} {r M : ℝ}
omit [CompleteSpace F] in
lemma hol_first (pr : 0 < r) (pm : 0 ≤ M)
    (hf : ∀ y ∈ closedBall x r, DifferentiableAt ℂ f y)
    (bd : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M) : ‖fderiv ℂ f x‖ ≤ M / r := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg pm pr.le)
  intro v hv
  have sub : MapsTo (holRayPath x v) (closedBall 0 r) (closedBall x r) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm_sub,holRayPath,add_sub_cancel_left,norm_smul,hv,mul_one]
    rwa [mem_closedBall,dist_zero_right] at hz
  have hd : DifferentiableOn ℂ (f ∘ holRayPath x v) (closedBall 0 r) :=
    fun z hz => ((hf _ (sub hz)).comp z (holRayPath_deriv x v z).differentiableAt).differentiableWithinAt
  have a := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le pr
    (hd.diffContOnCl_ball Subset.rfl) (fun z hz => bd _ (sub (sphere_subset_closedBall hz)))
  have d := ((hf _ (sub (mem_closedBall_self pr.le))).hasFDerivAt.comp_hasDerivAt 0
    (holRayPath_deriv x v 0)).deriv
  rw [d] at a
  simpa [holRayPath] using a
theorem hol_height (op : IsOpen U) (hf : DifferentiableOn ℂ f U) (pr : 0 < r)
    (pm : 0 ≤ M) (n : ℕ) (sub : closedBall x (n*r) ⊆ U)
    (bd : ∀ y ∈ closedBall x (n*r), ‖f y‖ ≤ M) :
    ‖iteratedFDeriv ℂ n f x‖ ≤ M / r^n := by
  induction n generalizing x with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,div_one]
    exact bd x (mem_closedBall_self (by simp))
  | succ n ih =>
    have incl (y : Fin d → ℂ) (hy : y ∈ closedBall x r) :
        closedBall y (n*r) ⊆ closedBall x ((↑(n+1:ℕ):ℝ)*r) := by
      intro z hz
      rw [mem_closedBall] at hy hz ⊢
      push_cast
      linarith [dist_triangle z y x]
    rw [← norm_fderiv_iteratedFDeriv,pow_succ,div_mul_eq_div_div]
    refine hol_first pr (by positivity) ?_ ?_
    · intro y hy
      exact hol_iterated_diff op hf (sub (incl y hy (mem_closedBall_self (by positivity)))) n
    · intro y hy
      exact ih ((incl y hy).trans sub) (fun z hz => bd z (incl y hy hz))
end
end RouteEight.TaylorRead
namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {f : (Fin d → ℂ) → F}
    {x v : Fin d → ℂ} {r M : ℝ}
def holCoefficients (f : (Fin d → ℂ) → F) (x : Fin d → ℂ) :
    FormalMultilinearSeries ℂ (Fin d → ℂ) F :=
  fun n => (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f x
theorem hol_sum (op : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (sub : ball x r ⊆ U) (hv : 2 * ‖v‖ < r) :
    HasSum (fun n => holCoefficients f x n (fun _ => v)) (f (x+v)) := by
  have into : MapsTo (holRayPath x v) (closedBall 0 ((2:ℝ≥0):ℝ)) U := by
    intro z hz
    have bz : ‖z‖ ≤ 2 := by simpa [mem_closedBall] using hz
    refine sub ?_
    rw [mem_ball,dist_eq_norm_sub,holRayPath,add_sub_cancel_left,norm_smul]
    exact (mul_le_mul_of_nonneg_right bz (norm_nonneg _)).trans_lt hv
  have hd : DifferentiableOn ℂ (f ∘ holRayPath x v) (closedBall 0 ((2:ℝ≥0):ℝ)) :=
    hf.comp (fun z _ => (holRayPath_deriv x v z).differentiableAt.differentiableWithinAt) into
  have one : (1:ℂ) ∈ eball 0 ((2:ℝ≥0):ENNReal) := by
    rw [Metric.eball_coe]
    norm_num [mem_ball]
  have zero : holRayPath x v 0 ∈ U := into (mem_closedBall_self (by positivity))
  have h := (hd.hasFPowerSeriesOnBall (by norm_num)).hasSum_iteratedFDeriv one
  have eq (n : ℕ) : (iteratedFDeriv ℂ n (f ∘ holRayPath x v) 0) (fun _ => (1:ℂ)) =
      iteratedFDeriv ℂ n f x (fun _ => v) := by
    rw [← iteratedDeriv_eq_iteratedFDeriv,ray_jet op hf zero]
    simp [holRayPath]
  simp_rw [eq] at h
  simpa only [holCoefficients,smul_apply,Function.comp_apply,
    holRayPath,zero_add,one_smul] using h
end
end RouteEight.TaylorRead
namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric
variable {t R M : ℝ} {n : ℕ}
lemma hol_factor (n : ℕ) : (n:ℝ)^n / (n.factorial:ℝ) ≤ (Real.exp 1)^n := by
  rw [← Real.exp_nat_mul,mul_one]
  exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg n) _
lemma hol_estimate (pm : 0 ≤ M) (pr : 0 < R) (pt : 0 ≤ t) (le : t ≤ R / Real.exp 1)
    (n : ℕ) :
    ((n.factorial:ℝ)⁻¹ * (M / (R / n)^n)) * t^n ≤ M := by
  have h : Real.exp 1 * (t / R) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ pr,one_mul,mul_comm]
    exact (le_div_iff₀ (Real.exp_pos _)).mp le
  calc
    _ = M * ((n:ℝ)^n / (n.factorial:ℝ)) * (t / R)^n := by
      rw [div_pow,div_pow]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
    _ ≤ M * (Real.exp 1)^n * (t / R)^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hol_factor n) pm) (by positivity)
    _ = M * (Real.exp 1 * (t / R))^n := by rw [mul_pow,mul_assoc]
    _ ≤ M := mul_le_of_le_one_right pm (pow_le_one₀ (by positivity) h)
end
end RouteEight.TaylorRead
namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {f : (Fin d → ℂ) → F}
    {x v : Fin d → ℂ} {r M : ℝ}
lemma hol_radius (op : IsOpen U) (hf : DifferentiableOn ℂ f U) (pr : 0 < r)
    (sub : closedBall x r ⊆ U) (pm : 0 ≤ M)
    (bd : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M)
    {t : ℝ≥0} (le : (t:ℝ) ≤ r / Real.exp 1) :
    (t:ENNReal) ≤ (holCoefficients f x).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ M
  intro n
  unfold holCoefficients
  rw [norm_smul,norm_inv,Complex.norm_natCast]
  by_cases hn : n = 0
  · subst n
    simpa [norm_iteratedFDeriv_zero] using bd x (mem_closedBall_self pr.le)
  have pn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have e : (n:ℝ) * (r / n) = r := by field_simp
  have b := hol_height (x:=x) op hf (div_pos pr pn) pm n (by rwa [e]) (by rwa [e])
  refine le_trans ?_ (hol_estimate pm pr t.2 le n)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity)
theorem hol_analytic (op : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  intro x hx
  obtain ⟨R,pR,s⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  let r := R/2
  have pr : 0 < r := by unfold r; positivity
  have sub : closedBall x r ⊆ U := (closedBall_subset_ball (by unfold r; linarith)).trans s
  obtain ⟨M,b⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn (hf.continuousOn.mono sub)
  have pm := (norm_nonneg _).trans (b x (mem_closedBall_self pr.le))
  let t : ℝ≥0 := ⟨min (r/2) (r / Real.exp 1),by positivity⟩
  have lo : (t:ℝ) ≤ r / Real.exp 1 := min_le_right _ _
  have pt : 0 < t := NNReal.coe_pos.mp (show 0 < min (r/2) (r / Real.exp 1) by positivity)
  refine ⟨holCoefficients f x,t,hol_radius op hf pr sub pm b lo,by exact_mod_cast pt,?_⟩
  intro v hv
  rw [Metric.eball_coe,mem_ball,dist_zero_right] at hv
  exact hol_sum op hf (ball_subset_closedBall.trans sub) (by
    linarith [show (t:ℝ) ≤ r/2 from min_le_left _ _])
end
end RouteEight.TaylorRead
namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff RealInnerProductSpace
variable {T E : Type}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : T → E} {u : T} {x : E} {U : Set T} {Y V : Set E}
def normalEq (f : T → E) (z : E × T) :=
  (ContinuousLinearMap.adjoint (fderiv ℝ f z.2)) (f z.2 - z.1)
lemma normalEq_base (f : T → E) (u : T) : normalEq f (f u,u) = 0 := by
  simp [normalEq]
lemma normalEq_nearest (op : IsOpen U) (hu : u ∈ U) (hf : DifferentiableAt ℝ f u)
    (maps : ∀ v ∈ U, f v ∈ Y) (hit : ∀ y ∈ Y, ‖x - f u‖ ≤ ‖x - y‖) :
    normalEq f (x,u) = 0 := by
  apply ext_inner_right ℝ
  intro v
  dsimp only [normalEq]
  rw [ContinuousLinearMap.adjoint_inner_left,inner_zero_left,← neg_sub,inner_neg_left,
    inner_sub_nearest_eq_zero op hu hf maps hit v,neg_zero]
lemma adjoint_field (h : AnalyticAt ℝ f u) (x : E) :
    ContDiffAt ℝ ω (fun z : E × T => ContinuousLinearMap.adjoint (fderiv ℝ f z.2)) (x,u) := by
  have a : ContDiff ℝ ω (fun L : T →L[ℝ] E => ContinuousLinearMap.adjoint L) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := T) (F := E)).toContinuousLinearEquiv.contDiff
  exact a.contDiffAt.comp (x,u) ((h.fderiv.contDiffAt).comp (x,u) contDiffAt_snd)
lemma normalEq_analytic (h : AnalyticAt ℝ f u) (x : E) :
    ContDiffAt ℝ ω (normalEq f) (x,u) :=
  (adjoint_field h x).clm_apply ((h.contDiffAt.comp (x,u) contDiffAt_snd).sub contDiffAt_fst)
lemma normalEq_partial (h : AnalyticAt ℝ f u) :
    (fderiv ℝ (normalEq f) (f u,u)).comp (ContinuousLinearMap.inr ℝ E T) =
      gramOp (fderiv ℝ f u) := by
  have adj := (adjoint_field h (f u)).differentiableAt (by simp)
  have fd := h.differentiableAt.hasFDerivAt.comp (f:=@Prod.snd E T) (f u,u) (hasFDerivAt_snd (𝕜:=ℝ))
  have df := adj.hasFDerivAt.clm_apply (fd.sub hasFDerivAt_fst)
  have eq := congrArg (fun L : (E × T) →L[ℝ] T =>
    L.comp (ContinuousLinearMap.inr ℝ E T)) df.fderiv
  refine eq.trans ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [gramOp]
end
end RouteEight.TaylorRead
namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {n d : ℕ} {s : Set (HChartSpace d)} {X : Set (HSpace n)}
    {g : HChartSpace d → (Fin (n+1) → ℂ)} {x : HSpace n} {u : HChartSpace d}
theorem projective_analytic {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    AnalyticAt ℝ (projPt (n:=n)) z := by
  apply ContDiffAt.analyticAt
  rw [contDiffAt_pi]
  intro i
  have entry (j : Fin (n+1)) : ContDiffAt ℝ ω (fun a : Fin (n+1) → ℂ => a j) z :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) j).contDiff.contDiffAt
  have gram (j k : Fin (n+1)) :
      ContDiffAt ℝ ω (fun a : Fin (n+1) → ℂ => a j * star (a k)) z :=
    (entry j).mul (Complex.conjCLE.contDiff.contDiffAt.comp z (entry k))
  have den : ContDiffAt ℝ ω (fun a : Fin (n+1) → ℂ => ∑ j, a j * star (a j)) z :=
    ContDiffAt.sum fun j _ => gram j j
  change ContDiffAt ℝ ω (fun a => a i.1 * star (a i.2) / (∑ j, a j * star (a j))) z
  simp_rw [div_eq_mul_inv]
  exact (gram i.1 i.2).mul (den.inv (projPt_denom_ne_zero hz))
theorem chart_analytic (hg : HolLiftInto X s g) :
    AnalyticOnNhd ℝ (fun v => projPt (g v)) s := by
  intro v hv
  have h : AnalyticAt ℝ g v := (hol_analytic hg.1 hg.2.1 v hv).restrictScalars
  exact (projective_analytic (hg.2.2 v hv).1).comp h
end
end RouteEight.TaylorRead
namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {e : G ≃L[ℝ] E} {X V : Set G} {x : G} {p : G → G}
def minimizes (e : G ≃L[ℝ] E) (X : Set G) (p : G → G) : Prop :=
  ∀ y, p y ∈ X ∧ ∀ z ∈ X, ‖e y - e (p y)‖ ≤ ‖e y - e z‖
lemma minimizes.exists (e : G ≃L[ℝ] E) (co : IsCompact X) (ne : X.Nonempty) :
    ∃ p, minimizes e X p := by
  have h (y : G) : ∃ w ∈ X, ∀ z ∈ X, ‖e y - e w‖ ≤ ‖e y - e z‖ := by
    have c : ContinuousOn (fun z => ‖e y - e z‖) X := by fun_prop
    obtain ⟨w,hw,b⟩ := co.exists_isMinOn ne c
    exact ⟨w,hw,fun z hz => b hz⟩
  choose p hp hmin using h
  exact ⟨p,fun y => ⟨hp y,hmin y⟩⟩
lemma minimizes.limit (h : minimizes e X p) (hx : x ∈ X) : Tendsto p (𝓝 x) (𝓝 x) := by
  have a : Tendsto (fun y => e (p y)) (𝓝 x) (𝓝 (e x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε pe
    filter_upwards [e.continuous.continuousAt (ball_mem_nhds (e x) (half_pos pe))] with y hy
    have b : dist (e y) (e (p y)) ≤ dist (e y) (e x) := by
      simpa only [dist_eq_norm_sub] using (h y).2 x hx
    have l : dist (e y) (e x) < ε/2 := hy
    refine lt_of_le_of_lt (dist_triangle (e (p y)) (e y) (e x)) ?_
    rw [dist_comm _ (e y)]
    linarith
  simpa [Function.comp_def] using (e.symm.continuous.continuousAt.tendsto.comp a)
lemma minimizes.inChart (h : minimizes e X p) (hx : x ∈ X) (op : IsOpen V) (hv : x ∈ V) :
    Tendsto p (𝓝 x) (𝓝[X ∩ V] x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨h.limit hx,?_⟩
  filter_upwards [(h.limit hx).eventually (op.eventually_mem hv)] with y hy
  exact ⟨(h y).1,hy⟩
end
end RouteEight.TaylorRead
namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff RealInnerProductSpace
variable {T E : Type}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : T → E} {u : T} {x : E} {U : Set T} {Y V : Set E}
theorem normalEq_solve (h : AnalyticAt ℝ f u) (inj : Function.Injective (fderiv ℝ f u)) :
    ∃ φ : E → T, AnalyticAt ℝ φ (f u) ∧ φ (f u) = u ∧
      ∀ᶠ z in 𝓝 (f u,u), normalEq f z = 0 → φ z.1 = z.2 := by
  have inv : ((fderiv ℝ (normalEq f) (f u,u)).comp
      (ContinuousLinearMap.inr ℝ E T)).IsInvertible := by
    rw [normalEq_partial h]
    exact gramOp_exists_equiv inj
  have a := normalEq_analytic h (f u)
  have p : (ω : ℕ∞ω) ≠ 0 := by simp
  refine ⟨a.implicitFunction p inv,(a.contDiffAt_implicitFunction p inv).analyticAt,
    a.implicitFunction_apply_self p inv,?_⟩
  filter_upwards [a.eventually_apply_eq_iff_implicitFunction p inv] with z hz
  rw [normalEq_base] at hz
  exact hz.mp
theorem normalEq_branch (op : IsOpen U) (hu : u ∈ U) (h : AnalyticOnNhd ℝ f U)
    (inj : Function.Injective (fderiv ℝ f u)) {W : Type} [TopologicalSpace W] {x₀ : W}
    {y : W → E} {v : W → T} (ty : Tendsto y (𝓝 x₀) (𝓝 (f u)))
    (tv : Tendsto v (𝓝 x₀) (𝓝 u))
    (minim : ∀ᶠ x in 𝓝 x₀, ∀ w ∈ U, ‖y x - f (v x)‖ ≤ ‖y x - f w‖) :
    ∃ φ : E → T, AnalyticAt ℝ φ (f u) ∧ φ (f u) = u ∧
      ∀ᶠ x in 𝓝 x₀, φ (y x) = v x := by
  obtain ⟨φ,an,eq,use⟩ := normalEq_solve (h u hu) inj
  refine ⟨φ,an,eq,?_⟩
  filter_upwards [(ty.prodMk_nhds tv).eventually use,tv.eventually (op.eventually_mem hu),
      minim] with z hz hv m
  refine hz (normalEq_nearest (Y:=f '' U) op hv (h _ hv).differentiableAt
    (fun _ hw => mem_image_of_mem _ hw) ?_)
  rintro _ ⟨w,hw,rfl⟩
  exact m w hw
end
end RouteEight.TaylorRead
namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {T E G F : Type}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → G} {u : F} {x : G} {U : Set F} {X V : Set G}
    {e : G ≃L[ℝ] E} {t : F ≃L[ℝ] T} {p : G → G} {b : G → F}
def transportChart (e : G ≃L[ℝ] E) (t : F ≃L[ℝ] T) (f : F → G) (v : T) := e (f (t.symm v))
theorem transportChart.analytic (e : G ≃L[ℝ] E) (t : F ≃L[ℝ] T)
    (h : AnalyticOnNhd ℝ f U) : AnalyticOnNhd ℝ (transportChart e t f) (t.symm ⁻¹' U) := by
  intro v hv
  exact (e.analyticAt _).comp ((h _ hv).comp (t.symm.analyticAt v))
theorem transportChart.immersion (e : G ≃L[ℝ] E) (t : F ≃L[ℝ] T)
    (h : DifferentiableAt ℝ f u) (inj : Function.Injective (fderiv ℝ f u)) :
    Function.Injective (fderiv ℝ (transportChart e t f) (t u)) := by
  have der : HasFDerivAt f (fderiv ℝ f u) (t.symm (t u)) := by
    rw [t.symm_apply_apply]
    exact h.hasFDerivAt
  have a := (e.hasFDerivAt.comp (t.symm (t u)) der).comp (t u) t.symm.hasFDerivAt
  change Function.Injective (fderiv ℝ ((e ∘ f) ∘ t.symm) (t u))
  rw [a.fderiv]
  exact (e.injective.comp inj).comp t.symm.injective
omit [NormedSpace ℝ F] in
theorem minimizes.chartLimit (h : minimizes e X p) (hx : x ∈ X)
    (op : IsOpen V) (hv : x ∈ V) (im : f '' U = X ∩ V) (inv : ∀ v ∈ U, b (f v) = v)
    (cont : ContinuousOn b (X ∩ V)) :
    Tendsto (fun y => b (p y)) (𝓝 x) (𝓝 (b x)) ∧
    ∀ᶠ y in 𝓝 x, b (p y) ∈ U ∧ f (b (p y)) = p y ∧
       ∀ v ∈ U, ‖e y - e (f (b (p y)))‖ ≤ ‖e y - e (f v)‖ := by
  have a := h.inChart hx op hv
  refine ⟨(cont x ⟨hx,hv⟩).tendsto.comp a,?_⟩
  filter_upwards [a.eventually self_mem_nhdsWithin] with y hy
  obtain ⟨w,hw,eq⟩ := (show p y ∈ f '' U from im.symm ▸ hy)
  have ee := (congrArg b eq).symm.trans (inv w hw)
  rw [ee]
  refine ⟨hw,eq,?_⟩
  intro v hv
  rw [eq]
  exact (h y).2 _ (show f v ∈ X ∩ V by rw [← im]; exact mem_image_of_mem f hv).1
end
end RouteEight.TaylorRead
namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {T E G F : Type}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → G} {u : F} {x : G} {U : Set F} {X V : Set G}
    {e : G ≃L[ℝ] E} {t : F ≃L[ℝ] T} {p : G → G} {b : G → F}
theorem minimizes.implicitChart (t : F ≃L[ℝ] T)
    (h : minimizes e X p) (op : IsOpen V) (hu : u ∈ U) (ou : IsOpen U)
    (im : f '' U = X ∩ V) (inv : ∀ v ∈ U, b (f v) = v)
    (cont : ContinuousOn b (X ∩ V)) (af : AnalyticOnNhd ℝ f U)
    (inj : Function.Injective (fderiv ℝ f u)) :
    ∃ ψ : G → F, AnalyticAt ℝ ψ (f u) ∧ ψ (f u) = u ∧
      p =ᶠ[𝓝 (f u)] f ∘ ψ := by
  have hx : f u ∈ X ∩ V := by rw [← im]; exact mem_image_of_mem _ hu
  obtain ⟨lim,close⟩ := h.chartLimit hx.1 op hx.2 im inv cont
  rw [inv u hu] at lim
  let z := transportChart e t f
  have a : z (t u) = e (f u) := by simp [z,transportChart]
  have ty : Tendsto e (𝓝 (f u)) (𝓝 (z (t u))) := by
    rw [a]
    exact e.continuous.continuousAt.tendsto
  have tv : Tendsto (fun y => t (b (p y))) (𝓝 (f u)) (𝓝 (t u)) :=
    t.continuous.continuousAt.tendsto.comp lim
  have htu : t u ∈ t.symm ⁻¹' U := by simpa using hu
  have m : ∀ᶠ y in 𝓝 (f u), ∀ w ∈ t.symm ⁻¹' U,
      ‖e y - z (t (b (p y)))‖ ≤ ‖e y - z w‖ := by
    filter_upwards [close] with y hy
    intro w hw
    simpa only [z,transportChart,t.symm_apply_apply] using hy.2.2 (t.symm w) hw
  obtain ⟨φ,an,eq,loc⟩ := normalEq_branch (ou.preimage t.symm.continuous) htu
    (transportChart.analytic e t af)
    (transportChart.immersion e t (af u hu).differentiableAt inj) ty tv m
  change transportChart e t f (t u) = e (f u) at a
  rw [a] at an eq
  refine ⟨fun y => t.symm (φ (e y)),(t.symm.analyticAt _).comp (an.comp (e.analyticAt _)),?_,?_⟩
  · exact (congrArg t.symm eq).trans (t.symm_apply_apply _)
  filter_upwards [close,loc] with y hy l
  simp only [Function.comp_apply,l,t.symm_apply_apply]
  exact hy.2.1.symm
end
end RouteEight.TaylorRead
namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {n d : ℕ} {s : Set (HChartSpace d)} {X : Set (HSpace n)}
    {g : HChartSpace d → (Fin (n+1) → ℂ)} {x : HSpace n} {u : HChartSpace d}
variable {p : HSpace n → HSpace n} {m : ℕ} {α : AmbientForm (HSpace n) m}
def localFactor (X : Set (HSpace n)) (d : ℕ) (p : HSpace n → HSpace n) (x : HSpace n) : Prop :=
  ∃ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ))
    (ψ : HSpace n → HChartSpace d), HolLiftInto X U g ∧ ψ x ∈ U ∧ AnalyticAt ℝ ψ x ∧
      p =ᶠ[𝓝 x] (fun z => projPt (g z)) ∘ ψ
lemma localFactor.openness (X : Set (HSpace n)) (d : ℕ) (p : HSpace n → HSpace n) :
    IsOpen {x | localFactor X d p x} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨U,g,ψ,hg,hx,hψ,eq⟩
  filter_upwards [hψ.eventually_analyticAt,hψ.continuousAt.eventually (hg.1.eventually_mem hx),
    eq.eventuallyEq_nhds] with y ha hy he
  exact ⟨U,g,ψ,hg,hy,ha,he⟩
lemma localFactor.analytic (h : localFactor X d p x) : AnalyticAt ℝ p x := by
  obtain ⟨U,g,ψ,hg,hx,hψ,eq⟩ := h
  exact ((chart_analytic hg _ hx).comp hψ).congr eq.symm
theorem minimizes.localFactor (sm : SmoothProj n d X) (h : minimizes (toEucl n) X p)
    (hx : x ∈ X) : localFactor X d p x := by
  obtain ⟨U,V,g,b,hg,op,xv,im,c,inv,inj⟩ := sm.2.2 x hx
  obtain ⟨u,hu,e⟩ := (show x ∈ (fun z => projPt (g z)) '' U by rw [im]; exact ⟨hx,xv⟩)
  obtain ⟨ψ,a,w,eq⟩ := h.implicitChart (toChartEucl d) op hu hg.1 im inv c
    (chart_analytic hg) (inj u hu)
  change projPt (g u) = x at e
  subst x
  exact ⟨U,g,ψ,hg,w.symm ▸ hu,a,eq⟩
end
end RouteEight.TaylorRead
namespace RouteEight.Nets
noncomputable section
open Set
variable {j : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Param (d : ℕ) := Fin d → ℝ
def cover (j : ℕ) (Y : Set E) (K : ℕ) : Prop :=
  ∀ b : ℕ, 0 < b → ∃ T : Finset E, T.card ≤ K*b^j ∧
    ∀ x ∈ Y, ∃ y ∈ T, dist x y ≤ (b:ℝ)⁻¹
lemma floor_cell {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (N : ℕ) (hn : 0 < N) :
    ∃ i : Fin (N+1), (i.val:ℝ) / N ∈ Set.Icc (0:ℝ) 1 ∧
        dist x ((i.val:ℝ)/N) ≤ (N:ℝ)⁻¹ := by
  let a := ⌊x*N⌋₊
  have np : 0 < (N:ℝ) := by exact_mod_cast hn
  have up : x*N ≤ (N:ℝ) := mul_le_of_le_one_left np.le hx.2
  have le : a ≤ N := Nat.floor_le_of_le up
  have lo : (a:ℝ) ≤ x*N := Nat.floor_le (mul_nonneg hx.1 np.le)
  have below := (div_le_iff₀ np).mpr lo
  refine ⟨⟨a,Nat.lt_succ_of_le le⟩,⟨div_nonneg (Nat.cast_nonneg _) np.le,
    below.trans hx.2⟩,?_⟩
  change dist x ((a:ℝ)/N) ≤ _
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr below),← one_div,
    sub_le_iff_le_add,← add_div,le_div_iff₀ np]
  rw [add_comm]
  exact (Nat.lt_floor_add_one (x*N)).le
lemma cube_net (j N : ℕ) (hn : 0 < N) :
    ∃ A : Finset (Param j), A.card ≤ (N+1)^j ∧
      ∀ x ∈ Set.Icc (0:Param j) 1, ∃ y ∈ A, y ∈ Set.Icc (0:Param j) 1 ∧
          dist x y ≤ (N:ℝ)⁻¹ := by
  classical
  let F : (Fin j → Fin (N+1)) → Param j :=
    fun i l => ((i l).val:ℝ) / N
  refine ⟨Finset.univ.image F,Finset.card_image_le.trans ?_,?_⟩
  · simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,le_refl]
  · intro x hx
    choose i hi hd using (fun l => floor_cell (x := x l) ⟨hx.1 l,hx.2 l⟩ N hn)
    exact ⟨F i, Finset.mem_image_of_mem F (Finset.mem_univ i),
      ⟨fun l => (hi l).1, fun l => (hi l).2⟩,
      (dist_pi_le_iff (inv_nonneg.mpr (Nat.cast_nonneg _))).mpr hd⟩
lemma smooth_cover (g : Param j → E) (hg : ContDiff ℝ 1 g) :
    ∃ K, cover j (g '' Set.Icc (0:Param j) 1) K := by
  classical
  let D := Icc (0:Param j) 1
  have compact : IsCompact D := isCompact_Icc
  have cv : Convex ℝ D := convex_Icc _ _
  obtain ⟨M,hM⟩ := compact.exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨K,hK⟩ := exists_nat_gt (max 0 M)
  have kp : 0 < (K:ℝ) := (le_max_left _ _).trans_lt hK
  have kn : 0 < K := by exact_mod_cast kp
  have bnd (x) (hx : x ∈ D) : ‖fderiv ℝ g x‖ ≤ (K : ℝ) :=
    (hM x hx).trans ((le_max_right _ _).trans hK.le)
  refine ⟨(K+1)^j,?_⟩
  intro b hb
  obtain ⟨A,hA,hd⟩ := cube_net j (K*b) (Nat.mul_pos kn hb)
  refine ⟨A.image g,?_,?_⟩
  · apply Finset.card_image_le.trans
    apply hA.trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by rw [Nat.add_mul,one_mul]; exact Nat.add_le_add_left hb _) _
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,dy,xy⟩ := hd x hx
    refine ⟨g y,Finset.mem_image_of_mem g hy,?_⟩
    have e := cv.norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => (hg.differentiable one_ne_zero) u) bnd dy hx
    rw [← dist_eq_norm,← dist_eq_norm] at e
    refine e.trans ((mul_le_mul_of_nonneg_left xy kp.le).trans ?_)
    rw [Nat.cast_mul,mul_inv,← mul_assoc,mul_inv_cancel₀ kp.ne',one_mul]
end
end RouteEight.Nets
namespace RouteEight.Mask
open Set
variable {E : Type} [NormedAddCommGroup E] {j C : ℕ}
lemma product_cover {F : Type} [NormedAddCommGroup F] {X : Set E} {W : Set F} {D b : ℕ}
    (hx : Nets.cover j X C) (hw : Nets.cover b W D) :
    Nets.cover (j+b) (X ×ˢ W) (C*D) := by
  classical
  intro s pos
  obtain ⟨T,t,xt⟩ := hx s pos
  obtain ⟨A,a,wa⟩ := hw s pos
  refine ⟨T ×ˢ A,?_,?_⟩
  · rw [Finset.card_product,pow_add,mul_mul_mul_comm]
    exact Nat.mul_le_mul t a
  intro x h
  obtain ⟨y,hy,cy⟩ := xt x.1 h.1
  obtain ⟨z,hz,cz⟩ := wa x.2 h.2
  exact ⟨(y,z),Finset.mem_product.mpr ⟨hy,hz⟩,by rw [Prod.dist_eq]; exact max_le cy cz⟩
end RouteEight.Mask
namespace RouteEight.Nets
noncomputable section
open scoped ENNReal NNReal
open MeasureTheory MeasureTheory.Measure Set Metric Filter Topology
variable {E : Type} [NormedAddCommGroup E] {C : Set E} {j K : ℕ}
lemma cancellation (K j : ℕ) {b : ℕ} (hb : 0 < b) :
    (↑(K * b ^ j) : ℝ≥0∞) * (ENNReal.ofReal (2 * (b:ℝ)⁻¹)) ^ j =
      ENNReal.ofReal ((K:ℝ) * 2 ^ j) := by
  have hb' : (b:ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Nat.cast_mul,Nat.cast_pow,mul_assoc,← mul_pow,mul_left_comm,mul_inv_cancel₀ hb',mul_one]
theorem dimension (h : cover j C K) : dimH C ≤ (j:ℝ≥0∞) := by
  classical
  borelize E
  choose A cnt approx using (fun n : ℕ => h (n+1) (Nat.succ_pos n))
  let r : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (2 * (↑(n+1):ℝ)⁻¹)
  let t : (n : ℕ) → ↥(A n) → Set E := fun n a => closedBall a.val (↑(n+1):ℝ)⁻¹
  have hr : Tendsto r atTop (𝓝 0) := by
    have lim := ENNReal.tendsto_ofReal
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2)
    simpa only [r,one_div,Nat.cast_add,Nat.cast_one,mul_zero,ENNReal.ofReal_zero] using lim
  have ht (n : ℕ) (a : ↥(A n)) : ediam (t n a) ≤ r n := by
    apply ediam_le_of_forall_dist_le
    intro x hx y hy
    rw [two_mul]
    exact (dist_triangle_right x y a.val).trans
      (add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hy))
  have hc (n : ℕ) : C ⊆ ⋃ a, t n a := by
    intro x hx
    obtain ⟨a,ha,close⟩ := approx n x hx
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,mem_closedBall.mpr close⟩
  have bd (n : ℕ) :
      (∑ i, ediam (t n i) ^ (j:ℝ)) ≤ ENNReal.ofReal ((K:ℝ)*2^j) := by
    calc
      _ ≤ ∑ _i : ↥(A n), r n ^ j := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [ENNReal.rpow_natCast]
        exact pow_le_pow_left' (ht n i) _
      _ = (↑(A n).card:ℝ≥0∞) * r n ^ j := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
      _ ≤ (↑(K*(n+1)^j):ℝ≥0∞) * r n ^ j :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cnt n)) bot_le
      _ = _ := cancellation _ _ (Nat.succ_pos _)
  rw [← ENNReal.coe_natCast]
  apply dimH_le_of_hausdorffMeasure_ne_top
  rw [NNReal.coe_natCast]
  have estimate := hausdorffMeasure_le_liminf_sum (j:ℝ) C r hr t
    (Eventually.of_forall ht) (Eventually.of_forall hc)
  have limit := liminf_le_liminf (f:=atTop) (Eventually.of_forall bd)
  rw [liminf_const] at limit
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (estimate.trans limit)
end
end RouteEight.Nets
namespace RouteEight.Nets
noncomputable section
open scoped ENNReal
open Set Module OMA.S_wp_hodge_conjecture
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {C : Set E} {j K : ℕ}
lemma parameter_cover (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ∃ D : ℕ → Set F, univ = ⋃ b, D b ∧ ∀ b, ∃ K, cover (finrank ℝ F) (D b) K := by
  let m := finrank ℝ F
  let e : F ≃L[ℝ] Param m := ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℝ).symm
  let f : ℕ → Param m → F := fun b u => e.symm (fun i => 2*(b:ℝ)*u i - b)
  refine ⟨fun b => f b '' Icc 0 1,?_,?_⟩
  · symm
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨b,hb⟩ := exists_nat_gt ‖e y‖
    have bp : (0:ℝ) < b := (norm_nonneg _).trans_lt hb
    let u := fun i => (e y i + (b:ℝ))/(2*b)
    have lowup (i) := abs_lt.mp (show |e y i| < (b:ℝ) by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (e y) i).trans_lt hb)
    refine Set.mem_iUnion.mpr ⟨b,u,⟨?_,?_⟩,?_⟩
    · intro i
      exact div_nonneg (by linarith [(lowup i).1]) (by positivity)
    · intro i
      exact (div_le_iff₀ (by positivity : (0:ℝ) < 2*b)).mpr (by
        change e y i + (b:ℝ) ≤ 1 * _
        linarith [(lowup i).2])
    · have sides : (fun i => 2*(b:ℝ)*u i - b) = e y := by
        funext i
        unfold u
        rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)*b ≠ 0),add_sub_cancel_right]
      unfold f
      rw [sides,e.symm_apply_apply]
  · intro b
    apply smooth_cover
    unfold f
    exact e.symm.contDiff.comp (by apply contDiff_pi.mpr; intro i; fun_prop)
end
end RouteEight.Nets
namespace RouteEight.Nets
noncomputable section
open scoped Classical ENNReal
open Set Module Filter Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {j k a : ℕ} {X : Set E} {Y : Set F}
def Thin (j : ℕ) (X : Set E) :=
  ∃ (I : Type) (_ : Countable I) (U : I → Set E),
    X ⊆ ⋃ i, U i ∧ ∀ i, ∃ K, cover j (U i) K
theorem Thin.mono (h : Thin j X) {Z : Set E} (sub : Z ⊆ X) : Thin j Z := by
  obtain ⟨I,ci,U,hU,t⟩ := h
  exact ⟨I,ci,U,sub.trans hU,t⟩
theorem Thin.increase (h : Thin j X) (le : j ≤ k) : Thin k X := by
  obtain ⟨I,ci,U,hU,t⟩ := h
  refine ⟨I,ci,U,hU,?_⟩
  intro i
  obtain ⟨K,c⟩ := t i
  refine ⟨K,?_⟩
  intro b hb
  obtain ⟨S,hs,d⟩ := c b hb
  exact ⟨S,hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb le)),d⟩
theorem thin_union {I : Type} [Countable I] (U : I → Set E) (h : ∀ i, Thin j (U i)) :
    Thin j (⋃ i, U i) := by
  choose A ca V sub cov using h
  let _ : ∀ i, Countable (A i) := ca
  refine ⟨Sigma A,inferInstance,fun u => V u.1 u.2,?_,fun u => cov u.1 u.2⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨a,ha⟩ := mem_iUnion.mp (sub i hi)
  exact mem_iUnion.mpr ⟨⟨i,a⟩,ha⟩
theorem Thin.product (h : Thin j X) (g : Thin k Y) : Thin (j+k) (X ×ˢ Y) := by
  obtain ⟨I,ci,U,hU,t⟩ := h
  obtain ⟨L,cl,V,hV,p⟩ := g
  refine ⟨I × L,inferInstance,fun u => U u.1 ×ˢ V u.2,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hU hx.1)
    obtain ⟨l,hl⟩ := mem_iUnion.mp (hV hx.2)
    exact mem_iUnion.mpr ⟨(i,l),hi,hl⟩
  intro u
  obtain ⟨b,hb⟩ := t u.1
  obtain ⟨c,hc⟩ := p u.2
  exact ⟨b*c,Mask.product_cover hb hc⟩
theorem Thin.dim (h : Thin j X) : dimH X ≤ (j:ℝ≥0∞) := by
  obtain ⟨I,ci,U,hU,t⟩ := h
  apply (dimH_mono hU).trans
  rw [dimH_iUnion]
  apply iSup_le
  intro i
  obtain ⟨K,c⟩ := t i
  exact dimension c
theorem thin_space (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Thin (finrank ℝ E) (univ : Set E) := by
  obtain ⟨U,eq,c⟩ := parameter_cover E
  exact ⟨ℕ,inferInstance,U,eq.le,c⟩
end
end RouteEight.Nets
namespace RouteEight.Nets
noncomputable section
open scoped Classical
open Set Filter Topology
variable {E F U : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {j k a : ℕ} {S : Set U} {X : Set E} {f : U → E} {g : U → F}
    {L : ℝ}
lemma cover.transport (cov : cover j (f '' S) a)
    (l : 0 ≤ L) (t : ∀ x ∈ S, ∀ y ∈ S, dist (g x) (g y) ≤ L * dist (f x) (f y)) :
    ∃ K, cover j (g '' S) K := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2*L)
  have pm : 0 < (M:ℝ) := by linarith
  have pm' : 0 < M := Nat.cast_pos.mp pm
  refine ⟨a * M^j,?_⟩
  intro b pb
  obtain ⟨T,card,near⟩ := cov (M*b) (Nat.mul_pos pm' pb)
  let r := ((M*b:ℕ):ℝ)⁻¹
  let P := fun y x => x ∈ S ∧ dist (f x) y ≤ r
  let h := fun y => if e : ∃ x, P y x then g (Classical.choose e) else 0
  refine ⟨T.image h,Finset.card_image_le.trans (card.trans ?_),?_⟩
  · rw [mul_pow,mul_assoc]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,dy⟩ := near (f x) (mem_image_of_mem _ hx)
  have e : ∃ z, P y z := ⟨x,hx,dy⟩
  obtain ⟨hz,dz⟩ := Classical.choose_spec e
  refine ⟨h y,Finset.mem_image_of_mem _ hy,?_⟩
  rw [show h y = g (Classical.choose e) from dif_pos e]
  apply le_trans (t _ hx _ hz)
  have d := (dist_triangle_right (f x) (f (Classical.choose e)) y).trans (add_le_add dy dz)
  apply le_trans (mul_le_mul_of_nonneg_left d l)
  change L * (r + r) ≤ (b:ℝ)⁻¹
  calc
    _ = (2*L)*r := by ring
    _ ≤ (M:ℝ)*r := mul_le_mul_of_nonneg_right hM.le (by unfold r; positivity)
    _ = _ := by unfold r; rw [Nat.cast_mul,mul_inv]; field_simp
theorem Thin.transport (cov : Thin j (f '' S))
    (l : 0 ≤ L) (t : ∀ x ∈ S, ∀ y ∈ S, dist (g x) (g y) ≤ L * dist (f x) (f y)) :
    Thin j (g '' S) := by
  obtain ⟨I,ci,V,sub,c⟩ := cov
  let D := fun i => S ∩ f ⁻¹' V i
  refine ⟨I,ci,fun i => g '' D i,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (sub (mem_image_of_mem _ hx))
    exact mem_iUnion.mpr ⟨i,x,⟨hx,hi⟩,rfl⟩
  intro i
  obtain ⟨K,hK⟩ := c i
  have sm : cover j (f '' D i) K := by
    intro b pb
    obtain ⟨T,hT,near⟩ := hK b pb
    exact ⟨T,hT,fun _ ⟨x,hx,eq⟩ => eq ▸ near _ hx.2⟩
  exact sm.transport l (fun x hx y hy => t _ hx.1 _ hy.1)
lemma thin_local_image {f : E → F} [SecondCountableTopology E]
    (loc : ∀ x ∈ X, ∃ V ∈ 𝓝 x, Thin j (f '' (X ∩ V))) : Thin j (f '' X) := by
  choose V hV t using fun x : X => loc x x.property
  have sub : X ⊆ ⋃ u : X, interior (V u) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hV ⟨x,hx⟩)⟩
  obtain ⟨T,ct,cover⟩ := (HereditarilyLindelofSpace.isLindelof X).elim_countable_subcover
    _ (fun _ => isOpen_interior) sub
  let _ := ct.to_subtype
  apply (thin_union (fun u : T => f '' (X ∩ V u.val)) (fun u => t u.val)).mono
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨u,hu,h⟩ := mem_iUnion₂.mp (cover hx)
  exact mem_iUnion.mpr ⟨⟨u,hu⟩,x,⟨hx,interior_subset h⟩,rfl⟩
lemma thin_local [SecondCountableTopology E]
    (loc : ∀ x ∈ X, ∃ V ∈ 𝓝 x, Thin j (X ∩ V)) : Thin j X := by
  simpa only [image_id] using thin_local_image (f:=id) (j:=j) (X:=X) (by simpa only [image_id])
end
end RouteEight.Nets
namespace RouteEight.Nets
noncomputable section
open scoped Classical NNReal
open Set Filter Topology
variable {𝕂 E F : Type} [RCLike 𝕂] [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕂 E] [NormedSpace 𝕂 F]
    {j k : ℕ} {X : Set E} {Y : Set F} {f : E → F}
omit [RCLike 𝕂] [NormedSpace 𝕂 E] [NormedSpace 𝕂 F] in
lemma Thin.image {L : ℝ≥0} (h : Thin j X) (t : LipschitzOnWith L f X) : Thin j (f '' X) := by
  have hi : Thin j (id '' X) := by simpa using h
  exact hi.transport L.coe_nonneg t.dist_le_mul
theorem Thin.smooth [SecondCountableTopology E] (h : Thin j X)
    (t : ∀ x ∈ X, ContDiffAt 𝕂 1 f x) : Thin j (f '' X) := by
  apply thin_local_image
  intro x hx
  obtain ⟨L,V,hV,l⟩ := (t x hx).exists_lipschitzOnWith
  exact ⟨V,hV,(h.mono inter_subset_left).image (l.mono inter_subset_right)⟩
theorem local_lower [FiniteDimensional 𝕂 E] {g : E → E} {x : E}
    (d : ContDiffAt 𝕂 1 g x) (inj : Function.Injective (fderiv 𝕂 g x)) :
    ∃ V ∈ 𝓝 x, ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ V, ∀ z ∈ V, dist y z ≤ L * dist (g y) (g z) := by
  let A : E ≃L[𝕂] E :=
    (LinearEquiv.ofInjectiveEndo (fderiv 𝕂 g x).toLinearMap inj).toContinuousLinearEquiv
  have h : HasStrictFDerivAt g (A : E →L[𝕂] E) x := d.hasStrictFDerivAt one_ne_zero
  rcases subsingleton_or_nontrivial E with sub|nontriv
  · exact ⟨univ,univ_mem,0,le_rfl,fun y _ z _ => by rw [sub.elim y z,dist_self,zero_mul]⟩
  obtain ⟨c,pc,le⟩ := exists_between (inv_pos.mpr A.nnnorm_symm_pos)
  obtain ⟨V,hV,a⟩ := h.approximates_deriv_on_nhds (Or.inr pc)
  let K : ℝ≥0 := (‖(A.symm : E →L[𝕂] E)‖₊⁻¹ - c)⁻¹
  have t : AntilipschitzWith K (V.domRestrict g) := a.antilipschitz (Or.inr le)
  exact ⟨V,hV,K,K.coe_nonneg,fun y hy z hz => t.le_mul_dist ⟨y,hy⟩ ⟨z,hz⟩⟩
end
end RouteEight.Nets
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
open MeasureTheory
theorem regular_values (h : ContDiff ℝ 1 g) (pr : 0 < r) :
    ∃ a ∈ ball (0:E) r, ∀ x, g x = a → Function.Injective (fderiv ℝ g x) := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  let C := {x | (fderiv ℝ g x).det = 0}
  have zero : μ (g '' C) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f':=fderiv ℝ g) μ
      (fun x _ => (h.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt) (fun _ e => e)
  have ne : ¬ ball (0:E) r ⊆ g '' C := fun sub =>
    (measure_ball_pos μ 0 pr).not_ge ((measure_mono sub).trans_eq zero)
  obtain ⟨a,ha,out⟩ := not_subset.mp ne
  refine ⟨a,ha,?_⟩
  intro x hx
  by_contra bad
  refine out ⟨x,?_,hx⟩
  change (fderiv ℝ g x).toLinearMap.det = 0
  exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    (fun e => bad (LinearMap.ker_eq_bot.mp e))
theorem finite_regular (h : ContDiff ℝ 1 g)
    (reg : ∀ x, g x = a → Function.Injective (fderiv ℝ g x)) (ck : IsCompact K) :
    (K ∩ {x | g x = a}).Finite := by
  refine (ck.inter_right (isClosed_eq h.continuous continuous_const)).finite ?_
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_
  intro x hx
  obtain ⟨V,hV,L,_,li⟩ := RouteEight.Nets.local_lower h.contDiffAt (reg x hx.2)
  refine ⟨interior V,isOpen_interior,Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨mem_interior_iff_mem_nhds.mpr hV,hx⟩)⟩
  rintro y ⟨hy,_,eq⟩
  have w := li y (interior_subset hy) x (mem_of_mem_nhds hV)
  rw [eq,show g x = a from hx.2,dist_self,mul_zero] at w
  exact dist_eq_zero.mp (le_antisymm w dist_nonneg)
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
open InnerProductSpace
def rise (f : E → ℝ) (x : E) : E :=
  (toDual ℝ E).symm (fderiv ℝ f x)
lemma rise_pair (f : E → ℝ) (x v : E) :
    ⟪rise f x,v⟫ = fderiv ℝ f x v :=
  toDual_symm_apply
lemma rise_diff (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (rise f) := by
  let T : (E →L[ℝ] ℝ) →L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have d : ContDiff ℝ ∞ (fderiv ℝ f) := h.fderiv_right (by simp)
  exact T.contDiff.comp d
lemma rise_hessian (h : ContDiff ℝ ∞ f) (x v w : E) :
    ⟪fderiv ℝ (rise f) x v,w⟫ = fderiv ℝ (fderiv ℝ f) x v w := by
  let T : (E →L[ℝ] ℝ) →L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have d : ContDiff ℝ ∞ (fderiv ℝ f) := h.fderiv_right (by simp)
  change ⟪fderiv ℝ (T ∘ fderiv ℝ f) x v,w⟫ = _
  rw [fderiv_comp x T.differentiableAt (d.differentiable (by simp) x),
    T.fderiv,ContinuousLinearMap.comp_apply]
  exact toDual_symm_apply
lemma rise_symm (h : ContDiff ℝ ∞ f) (x v w : E) :
    ⟪fderiv ℝ (rise f) x v,w⟫ = ⟪v,fderiv ℝ (rise f) x w⟫ := by
  rw [real_inner_comm (fderiv ℝ (rise f) x w) v,rise_hessian h,rise_hessian h]
  exact h.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top) _ _
lemma rise_support (hc : HasCompactSupport f) : HasCompactSupport (rise f) :=
  (hc.fderiv ℝ).comp_left (toDual ℝ E).symm.map_zero
lemma rise_bound (h : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ b > (0:ℝ), ∀ x, ‖fderiv ℝ (rise f) x‖ ≤ b := by
  have compact : IsCompact (tsupport (rise f)) := rise_support hc
  obtain ⟨B,bB⟩ := compact.exists_bound_of_continuousOn
    ((rise_diff h).continuous_fderiv (by simp)).continuousOn
  refine ⟨max B 1,lt_of_lt_of_le one_pos (le_max_right _ _),?_⟩
  intro x
  by_cases hit : x ∈ tsupport (rise f)
  · exact (bB x hit).trans (le_max_left _ _)
  rw [fderiv_of_notMem_tsupport ℝ hit,norm_zero]
  exact zero_le_one.trans (le_max_right _ _)
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
def height (f : E → ℝ) (a x : E) := f x - ⟪a,x⟫
def step (f : E → ℝ) (a : E) (t : ℝ) (x : E) : E := x + t • (rise f x - a)
def curvature (f : E → ℝ) (b : ℝ) : Prop := 0 < b ∧ ∀ x, ‖fderiv ℝ (rise f) x‖ ≤ b
lemma curvature.lip (h : ContDiff ℝ ∞ f) (hb : curvature f b) (x y : E) :
    ‖rise f y - rise f x‖ ≤ b * ‖y-x‖ :=
  (convex_univ (𝕜:=ℝ) (E:=E)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (rise_diff h).differentiable (by simp) z)
    (fun z _ => hb.2 z) (mem_univ x) (mem_univ y)
lemma curvature.residual (h : ContDiff ℝ ∞ f) (hb : curvature f b) (x y : E) :
    |f y - f x - ⟪rise f x,y-x⟫| ≤ b * ‖y-x‖ ^ 2 := by
  have est (z : E) (hz : z ∈ closedBall x ‖y-x‖) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ b * ‖y-x‖ := by
    have eq (v : E) : fderiv ℝ f v = innerSL ℝ (rise f v) := by
      ext w
      exact (rise_pair f v w).symm
    rw [eq z,eq x,← map_sub,innerSL_apply_norm]
    rw [mem_closedBall,dist_eq_norm] at hz
    exact (hb.lip h _ _).trans (mul_le_mul_of_nonneg_left hz hb.1.le)
  rw [rise_pair,← Real.norm_eq_abs,pow_two,← mul_assoc]
  exact (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => h.differentiable (by simp) z) est (mem_closedBall_self (norm_nonneg _))
    (mem_closedBall.mpr (dist_eq_norm _ _).le)
theorem ascent (h : ContDiff ℝ ∞ f) (hb : curvature f b) (nt : 0 ≤ t)
    (st : b*t ≤ 1/2) (a x : E) :
    height f a x + t/2 * ‖rise f x - a‖^2 ≤ height f a (step f a t x) := by
  let y := step f a t x
  have eq : y-x = t • (rise f x - a) := add_sub_cancel_left _ _
  have low := (abs_le.mp (hb.residual h x y)).1
  rw [eq,real_inner_smul_right,norm_smul,Real.norm_of_nonneg nt] at low
  have e : ⟪a,y⟫ - ⟪a,x⟫ = t * ⟪a,rise f x-a⟫ := by
    rw [← inner_sub_right,eq,real_inner_smul_right]
  have taylor : t * (⟪rise f x,rise f x-a⟫ - ⟪a,rise f x-a⟫) =
      t * ‖rise f x-a‖^2 := by rw [← inner_sub_left,real_inner_self_eq_norm_sq]
  change (f x - ⟪a,x⟫) + _ ≤ f y - ⟪a,y⟫
  nlinarith only [low,e,taylor,mul_le_mul_of_nonneg_right st
    (mul_nonneg nt (sq_nonneg ‖rise f x-a‖))]
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
variable {H : E →L[ℝ] E} {P : Submodule ℝ E}
open RouteEight.Nets
def quad (H : E →L[ℝ] E) (v : E) : ℝ := ⟪H v,v⟫
def expanding (d : ℕ) (H : E →L[ℝ] E) : Prop :=
  ∃ P : Submodule ℝ E, d ≤ finrank ℝ P ∧ ∀ v ∈ P, v ≠ 0 → 0 < quad H v
omit [FiniteDimensional ℝ E] in
lemma quad_smul (H : E →L[ℝ] E) (c : ℝ) (v : E) :
    quad H (c • v) = c^2 * quad H v := by
  simp only [quad,map_smul,real_inner_smul_left,real_inner_smul_right,pow_two,mul_assoc]
omit [FiniteDimensional ℝ E] in
lemma quad_cont (H : E →L[ℝ] E) : Continuous (quad H) :=
  H.continuous.inner continuous_id
lemma cone_bound (hp : ∀ v ∈ P, v ≠ 0 → 0 < quad H v) :
    ∃ b > (0:ℝ), ∀ v : E, quad H v ≤ 0 → b * ‖v‖ ≤ ‖Pᗮ.orthogonalProjectionOnto v‖ := by
  let T := Pᗮ.orthogonalProjectionOnto
  let S := sphere (0:E) 1 ∩ {v | quad H v ≤ 0}
  have ck : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_le (quad_cont H) continuous_const)
  have small : ∃ b > (0:ℝ), ∀ v ∈ S, b ≤ ‖T v‖ := by
    by_cases h : S.Nonempty
    · obtain ⟨x,hx,lo⟩ := ck.exists_isMinOn h T.continuous.norm.continuousOn
      refine ⟨‖T x‖,norm_pos_iff.mpr ?_,fun _ hv => lo hv⟩
      intro eq
      have hit : x ∈ P := by
        rw [← P.orthogonal_orthogonal]
        exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mp eq
      have ne : x ≠ 0 := by
        have sx := hx.1
        intro e
        simp [e] at sx
      exact (hp x hit ne).not_ge hx.2
    exact ⟨1,one_pos,fun v hv => (h ⟨v,hv⟩).elim⟩
  obtain ⟨b,pb,sub⟩ := small
  refine ⟨b,pb,?_⟩
  intro v hv
  by_cases ne : v = 0
  · simp [ne]
  have hit : ‖v‖⁻¹ • v ∈ S := by
    refine ⟨?_,?_⟩
    · rw [mem_sphere,dist_zero_right]
      exact norm_smul_inv_norm (𝕜:=ℝ) ne
    change quad H _ ≤ 0
    rw [quad_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv
  have h := sub _ hit
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div] at h
  exact (le_div_iff₀ (norm_pos_iff.mpr ne)).mp h
theorem expanding.thin (h : expanding d H)
    (bad : ∀ x ∈ K, ∀ y ∈ K, quad H (x-y) ≤ 0) :
    Thin (finrank ℝ E - d) K := by
  obtain ⟨P,rank,hp⟩ := h
  obtain ⟨b,pb,c⟩ := cone_bound hp
  let T := Pᗮ.orthogonalProjectionOnto
  have le : finrank ℝ Pᗮ ≤ finrank ℝ E - d := by
    have e := P.finrank_add_finrank_orthogonal
    omega
  have ti : Thin (finrank ℝ E - d) (T '' K) :=
    ((thin_space Pᗮ).mono (subset_univ _)).increase le
  rw [← image_id (s:=K)]
  apply ti.transport (g:=id) (inv_nonneg.mpr pb.le)
  intro x hx y hy
  simp only [id_eq,dist_eq_norm,← map_sub,inv_mul_eq_div]
  rw [le_div_iff₀ pb,mul_comm]
  exact c _ (bad x hx y hy)
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
open RouteEight.Nets
omit [FiniteDimensional ℝ E] in
lemma height_cont (h : Continuous f) (a : E) : Continuous (height f a) :=
  h.sub (continuous_const.inner continuous_id)
lemma step_cont (h : ContDiff ℝ ∞ f) (a : E) (t : ℝ) : Continuous (step f a t) :=
  continuous_id.add (continuous_const.smul ((rise_diff h).continuous.sub continuous_const))
lemma step_sub (f : E → ℝ) (a : E) (t : ℝ) (x y : E) :
    step f a t x - step f a t y = x-y + t • (rise f x - rise f y) := by
  simp only [step,smul_sub]
  abel
lemma step_fixes (pt : 0 < t) : step f a t x = x ↔ rise f x = a := by
  simp [step,pt.ne',sub_eq_zero]
lemma step_separates (h : ContDiff ℝ ∞ f) (hb : curvature f b)
    (nt : 0 ≤ t) (st : b*t ≤ 1/2) (a x y : E) :
    dist x y ≤ 2 * dist (step f a t x) (step f a t y) := by
  rw [dist_eq_norm,dist_eq_norm,step_sub]
  have tri := norm_sub_le ((x-y) + t • (rise f x-rise f y)) (t • (rise f x-rise f y))
  rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg nt] at tri
  nlinarith only [tri,mul_le_mul_of_nonneg_left (hb.lip h y x) nt,
    mul_le_mul_of_nonneg_right st (norm_nonneg (x-y))]
theorem step_thin (h : ContDiff ℝ ∞ f) (hb : curvature f b)
    (nt : 0 ≤ t) (st : b*t ≤ 1/2) (a : E) (thin : Thin j K) :
    Thin j ((step f a t) ⁻¹' K) := by
  let U := step f a t ⁻¹' K
  have e : Thin j (step f a t '' U) := thin.mono (image_preimage_subset _ _)
  simpa only [image_id] using e.transport (g:=id) (by norm_num : (0:ℝ) ≤ 2)
    (fun x _ y _ => step_separates h hb nt st a x y)
theorem step_strict (h : ContDiff ℝ ∞ f) (hb : curvature f b) (pt : 0 < t)
    (st : b*t ≤ 1/2) (ne : step f a t x ≠ x) :
    height f a x < height f a (step f a t x) := by
  have n : rise f x - a ≠ 0 := sub_ne_zero.mpr ((step_fixes pt).not.mp ne)
  have w : 0 < t/2 * ‖rise f x - a‖^2 := by positivity
  exact (lt_add_of_pos_right _ w).trans_le (ascent h hb pt.le st a x)
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
variable {H : E →L[ℝ] E} {P : Submodule ℝ E}
lemma derivative_relative (h : ContDiff ℝ 1 g) (inj : Function.Injective (fderiv ℝ g x)) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ z ∈ V,
      ‖g y - g z - fderiv ℝ g x (y-z)‖ ≤ ‖fderiv ℝ g x (y-z)‖ := by
  let A : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ g x).toLinearMap inj).toContinuousLinearEquiv
  let B := ‖(A.symm : E →L[ℝ] E)‖ + 1
  have pb : 0 < B := by unfold B; positivity
  let c : ℝ≥0 := ⟨B⁻¹,(inv_pos.mpr pb).le⟩
  have pc : 0 < c := inv_pos.mpr pb
  have strict : HasStrictFDerivAt g (fderiv ℝ g x) x := h.contDiffAt.hasStrictFDerivAt one_ne_zero
  obtain ⟨V,hV,ap⟩ := strict.approximates_deriv_on_nhds (Or.inr pc)
  refine ⟨V,hV,?_⟩
  intro y hy z hz
  apply (ap _ hy _ hz).trans
  change B⁻¹ * ‖y-z‖ ≤ ‖A (y-z)‖
  rw [inv_mul_le_iff₀ pb]
  have le := (A.symm : E →L[ℝ] E).le_opNorm (A (y-z))
  change ‖A.symm (A _)‖ ≤ _ at le
  rw [A.symm_apply_apply] at le
  exact le.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
omit [FiniteDimensional ℝ E] in
lemma quad_add (sym : ∀ v w, ⟪H v,w⟫ = ⟪v,H w⟫) (x y : E) (t : ℝ) :
    quad H (x + t • y) = quad H x + t * (2 * ⟪H x,y⟫ + t * quad H y) := by
  simp only [quad,map_add,map_smul,inner_add_right,inner_add_left,
    real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm x (H y),← sym x y]
  ring
omit [FiniteDimensional ℝ E] in
lemma quad_low (le : ‖H‖ ≤ b) (v : E) : -(b * ‖v‖^2) ≤ quad H v := by
  have est := (abs_real_inner_le_norm (H v) v).trans
    (mul_le_mul_of_nonneg_right ((H.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right le (norm_nonneg v))) (norm_nonneg v))
  rw [pow_two,← mul_assoc]
  exact (abs_le.mp est).1
omit [FiniteDimensional ℝ E] in
lemma quad_increase (sym : ∀ v w, ⟪H v,w⟫ = ⟪v,H w⟫) (le : ‖H‖ ≤ b)
    (nt : 0 ≤ t) (st : b*t ≤ 1/2) (close : ‖y-H x‖ ≤ ‖H x‖) :
    quad H x ≤ quad H (x+t • y) := by
  have zz : ‖y-H x‖^2 ≤ ‖H x‖^2 := pow_le_pow_left₀ (norm_nonneg _) close _
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm (H x) y] at zz
  rw [quad_add sym]
  apply le_add_of_nonneg_right
  apply mul_nonneg nt
  nlinarith only [zz,mul_le_mul_of_nonneg_left (quad_low le y) nt,
    mul_le_mul_of_nonneg_right st (sq_nonneg ‖y‖),sq_nonneg ‖y‖]
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {A : Type} [MetricSpace A] {T : A → A} {u : ℕ → A}
    {h : A → ℝ} {K : Set A} {p : A}
lemma gap_closes (ck : IsCompact K) (ch : Continuous h)
    (mem : ∀ n, u n ∈ K) (next : ∀ n, u (n+1) = T (u n))
    (asc : ∀ x ∈ K, T x ≠ x → h x < h (T x)) :
    Tendsto (fun n => h (T (u n)) - h (u n)) atTop (𝓝 0) := by
  have m : Monotone (fun n => h (u n)) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [next]
    by_cases eq : T (u n) = u n
    · rw [eq]
    exact (asc _ (mem n) eq).le
  have le : range (fun n => h (u n)) ⊆ h '' K := by
    rintro _ ⟨n,rfl⟩
    exact ⟨_,mem n,rfl⟩
  have lim := tendsto_atTop_ciSup m ((ck.image ch).bddAbove.mono le)
  have a := (lim.comp (tendsto_add_atTop_nat 1)).sub lim
  simp only [Function.comp_def,next,sub_self] at a
  exact a
lemma eventual_avoid (c : Continuous h) (ck : IsCompact K) (pos : ∀ x ∈ K, 0 < h x)
    (lim : Tendsto (fun n => h (u n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, u n ∉ K := by
  by_cases ne : K.Nonempty
  · obtain ⟨x,hx,lo⟩ := ck.exists_isMinOn ne c.continuousOn
    filter_upwards [lim.eventually (gt_mem_nhds (pos x hx))] with n low
    exact fun hn => (lo hn).not_gt low
  exact Eventually.of_forall (fun n hu => ne ⟨u n,hu⟩)
theorem trapped_limit (ck : IsCompact K) (ch : Continuous h) (ct : Continuous T)
    (mem : ∀ n, u n ∈ K) (next : ∀ n, u (n+1) = T (u n))
    (asc : ∀ x ∈ K, T x ≠ x → h x < h (T x))
    (ds : IsDiscrete (K ∩ {x | T x = x})) :
    ∃ p ∈ K, T p = p ∧ Tendsto u atTop (𝓝 p) := by
  let g := fun x => h (T x) - h x
  have cg : Continuous g := (ch.comp ct).sub ch
  have lim := gap_closes ck ch mem next asc
  obtain ⟨p,hp,φ,m,s⟩ := ck.tendsto_subseq mem
  have fix : T p = p := by
    have zero : g p = 0 :=
      tendsto_nhds_unique ((cg.tendsto p).comp s) (lim.comp m.tendsto_atTop)
    by_contra ne
    exact (sub_pos.mpr (asc p hp ne)).ne' zero
  obtain ⟨V,op,eq⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp ds p ⟨hp,fix⟩
  have pv : p ∈ V := (show p ∈ V ∩ (K ∩ {x | T x = x}) by rw [eq]; exact mem_singleton _).1
  refine ⟨p,hp,fix,tendsto_iff_forall_eventually_mem.mpr ?_⟩
  intro W hW
  obtain ⟨r,pr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (op.mem_nhds pv) hW)
  let U := T ⁻¹' ball p r
  have pu : p ∈ U := by change T p ∈ ball p r; rw [fix]; exact mem_ball_self pr
  have c : IsCompact ((K ∩ closedBall p r) \ U) :=
    (ck.inter_right isClosed_closedBall).diff (isOpen_ball.preimage ct)
  have pos : ∀ x ∈ (K ∩ closedBall p r) \ U, 0 < g x := by
    rintro x ⟨⟨kx,hx⟩,out⟩
    apply sub_pos.mpr (asc x kx ?_)
    intro fx
    have px : x = p := by
      apply mem_singleton_iff.mp
      rw [← eq]
      exact ⟨(sub hx).1,kx,fx⟩
    exact out (px.symm ▸ pu)
  obtain ⟨N,hn⟩ := eventually_atTop.mp (eventual_avoid cg c pos lim)
  obtain ⟨k,hk,hit⟩ := ((m.tendsto_atTop.eventually (eventually_ge_atTop N)).and
    (s.eventually (closedBall_mem_nhds p pr))).exists
  have stay : ∀ n ≥ φ k, u n ∈ closedBall p r := by
    intro n hn'
    induction n, hn' using Nat.le_induction with
    | base => exact hit
    | succ n hstep ih =>
      rw [next]
      apply ball_subset_closedBall
      by_contra out
      exact hn n (hk.trans hstep) ⟨⟨mem n,ih⟩,out⟩
  exact eventually_atTop.mpr ⟨φ k,fun n hn' => (sub (stay n hn')).2⟩
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
variable {H : E →L[ℝ] E} {P : Submodule ℝ E}
open RouteEight.Nets
def converging (T : E → E) (p : E) :=
  {x | Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 p)}
def confined (T : E → E) (V : Set E) :=
  {x | ∀ n : ℕ, T^[n] x ∈ V}
omit [FiniteDimensional ℝ E] in
lemma confined_quad {T : E → E} {p : E}
    (grow : ∀ x ∈ K, ∀ y ∈ K, quad H (x-y) ≤ quad H (T x-T y))
    (hx : x ∈ converging T p ∩ confined T K)
    (hy : y ∈ converging T p ∩ confined T K) : quad H (x-y) ≤ 0 := by
  have m : Monotone (fun n : ℕ => quad H (T^[n] x - T^[n] y)) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact grow _ (hx.2 n) _ (hy.2 n)
  have sx : Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 p) := hx.1
  have sy : Tendsto (fun n : ℕ => T^[n] y) atTop (𝓝 p) := hy.1
  have q := m.ge_of_tendsto ((quad_cont H).continuousAt.tendsto.comp (sx.sub sy)) 0
  simpa [quad] using q
omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma converging_cover (T : E → E) (hv : K ∈ 𝓝 v) :
    converging T v ⊆ ⋃ n : ℕ, T^[n] ⁻¹' (converging T v ∩ confined T K) := by
  intro x hx
  change Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 v) at hx
  obtain ⟨N,late⟩ := eventually_atTop.mp (hx.eventually hv)
  apply mem_iUnion.mpr
  refine ⟨N,?_,?_⟩
  · change Tendsto (fun n : ℕ => T^[n] (T^[N] x)) atTop (𝓝 v)
    simpa only [Function.comp_def,Function.iterate_add_apply] using
      hx.comp (tendsto_add_atTop_nat N)
  intro m
  rw [← Function.iterate_add_apply]
  exact late _ (Nat.le_add_left _ _)
lemma slope_quad (h : ContDiff ℝ ∞ f) (hb : curvature f b)
    (nt : 0 ≤ t) (st : b*t ≤ 1/2) (a : E)
    (reg : Function.Injective (fderiv ℝ (rise f) v)) :
    ∃ V ∈ 𝓝 v, ∀ x ∈ V, ∀ y ∈ V,
      quad (fderiv ℝ (rise f) v) (x-y) ≤
        quad (fderiv ℝ (rise f) v) (step f a t x-step f a t y) := by
  have g : ContDiff ℝ 1 (rise f) := (rise_diff h).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  obtain ⟨V,hV,e⟩ := derivative_relative g reg
  refine ⟨V,hV,?_⟩
  intro x hx y hy
  rw [step_sub]
  exact quad_increase (rise_symm h v) (hb.2 v) nt st (e x hx y hy)
theorem thin_converging (h : ContDiff ℝ ∞ f) (hb : curvature f b)
    (nt : 0 ≤ t) (st : b*t ≤ 1/2) (a : E)
    (reg : Function.Injective (fderiv ℝ (rise f) v))
    (ex : expanding d (fderiv ℝ (rise f) v)) :
    Thin (finrank ℝ E - d) (converging (step f a t) v) := by
  let T := step f a t
  obtain ⟨V,hV,grow⟩ := slope_quad h hb nt st a reg
  have loc : Thin (finrank ℝ E - d) (converging T v ∩ confined T V) :=
    ex.thin fun _ hx _ hy => confined_quad grow hx hy
  apply Thin.mono _ (converging_cover T hV)
  apply thin_union
  intro n
  induction n with
  | zero => exact loc
  | succ n ih =>
    rw [Function.iterate_succ,preimage_comp]
    exact step_thin h hb nt st a ih
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
open RouteEight.Nets
theorem trapped_thin (h : ContDiff ℝ ∞ f) (hb : curvature f b)
    (pt : 0 < t) (st : b*t ≤ 1/2) (ck : IsCompact K)
    (fin : (K ∩ {z | rise f z = a}).Finite)
    (reg : ∀ z ∈ K, rise f z = a → Function.Injective (fderiv ℝ (rise f) z))
    (ex : ∀ z ∈ K, rise f z = a → expanding d (fderiv ℝ (rise f) z)) :
    Thin (finrank ℝ E - d) (confined (step f a t) K) := by
  let T := step f a t
  let D := K ∩ {z | rise f z = a}
  have finD : D.Finite := fin
  let _ : Countable D := finD.countable.to_subtype
  have ds : IsDiscrete (K ∩ {z | T z = z}) := by
    have e : {z | T z = z} = {z | rise f z = a} := by
      ext z
      exact step_fixes pt
    rw [e]
    exact fin.isDiscrete
  let B := fun p : D => converging T p.val
  have bad : ∀ p : D, Thin (finrank ℝ E - d) (B p) := fun p =>
    thin_converging h hb pt.le st a (reg p.val p.property.1 p.property.2)
      (ex p.val p.property.1 p.property.2)
  apply (thin_union B bad).mono
  intro x hx
  obtain ⟨p,hp,eq,lim⟩ := trapped_limit (u:=fun n => T^[n] x)
    ck (height_cont h.continuous a) (step_cont h a t) hx
    (fun _ => Function.iterate_succ_apply' _ _ _) (fun _ _ ne => step_strict h hb pt st ne) ds
  exact mem_iUnion.mpr ⟨⟨p,hp,(step_fixes pt).mp eq⟩,lim⟩
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma translate_by {C Z : Set E} {u : E} (bad : u ∉ (fun p : E × E => p.1-p.2) '' (Z ×ˢ C))
    (x : E) (hx : x ∈ C) : x+u ∉ Z :=
  fun hz => bad ⟨(x+u,x),⟨hz,hx⟩,add_sub_cancel_left _ _⟩
theorem avoid_small {C Z : Set E} (hc : Thin j C) (hz : Thin (finrank ℝ E-d) Z)
    (lt : j < d) (dim : d ≤ finrank ℝ E) (pr : 0 < r) :
    ∃ u ∈ ball (0:E) r, ∀ x ∈ C, x+u ∉ Z := by
  let delta := fun p : E × E => p.1-p.2
  have bad : Thin (finrank ℝ E-d+j) (delta '' (Z ×ˢ C)) :=
    (hz.product hc).smooth (𝕂:=ℝ) (f:=delta) (fun _ _ =>
      (contDiff_fst.sub contDiff_snd).contDiffAt)
  have dense := dense_compl_of_dimH_lt_finrank
    (bad.dim.trans_lt (Nat.cast_lt.mpr (show finrank ℝ E-d+j < finrank ℝ E by omega)))
  obtain ⟨u,hu,out⟩ := dense.inter_open_nonempty _ isOpen_ball ⟨0,mem_ball_self pr⟩
  exact ⟨u,hu,translate_by out⟩
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
variable {H : E →L[ℝ] E} {P : Submodule ℝ E}
lemma open_tube {A B : Type} [MetricSpace A] [TopologicalSpace B]
    {W : Set (A × B)} {o : A} {S : Set B}
    (ks : IsCompact S) (op : IsOpen W) (inside : ∀ z ∈ S, (o,z) ∈ W) :
    ∃ δ > (0:ℝ), ∀ y ∈ ball o δ, ∀ z ∈ S, (y,z) ∈ W := by
  have sub : ({o} : Set A) ×ˢ S ⊆ W := by
    rintro ⟨y,z⟩ ⟨hy,hz⟩
    change y = o at hy
    subst y
    exact inside z hz
  obtain ⟨U,V,ou,_,xu,sv,uv⟩ := generalized_tube_lemma isCompact_singleton ks op sub
  obtain ⟨δ,pδ,c⟩ := Metric.mem_nhds_iff.mp (ou.mem_nhds (xu (mem_singleton _)))
  exact ⟨δ,pδ,fun y hy z hz => uv (show (y,z) ∈ U ×ˢ V from ⟨c hy,sv hz⟩)⟩
lemma expanding_open (d : ℕ) : IsOpen {H : E →L[ℝ] E | expanding d H} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro H ⟨P,rank,pos⟩
  let S := sphere (0:E) 1 ∩ (P : Set E)
  have ck : IsCompact S := (isCompact_sphere 0 1).inter_right P.closed_of_finiteDimensional
  let W := {u : (E →L[ℝ] E) × E | 0 < quad u.1 u.2}
  have op : IsOpen W :=
    isOpen_lt continuous_const ((continuous_fst.clm_apply continuous_snd).inner continuous_snd)
  have sub : ∀ z ∈ S, (H,z) ∈ W := by
    rintro z ⟨hz,hP⟩
    exact pos z hP (by rintro rfl; simp at hz)
  obtain ⟨δ,pδ,inc⟩ := open_tube ck op sub
  filter_upwards [ball_mem_nhds H pδ] with A hA
  refine ⟨P,rank,?_⟩
  intro v hv ne
  have hit : ‖v‖⁻¹ • v ∈ S := by
    refine ⟨?_,P.smul_mem _ hv⟩
    rw [mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜:=ℝ) ne
  have good : 0 < quad A (‖v‖⁻¹ • v) := inc A hA _ hit
  rw [quad_smul] at good
  exact pos_of_mul_pos_right good (sq_nonneg _)
theorem regular_expansion (h : ContDiff ℝ ∞ f) (ck : IsCompact K)
    (ex : ∀ x ∈ K, rise f x = 0 → expanding d (fderiv ℝ (rise f) x)) :
    ∃ δ > (0:ℝ), ∀ a ∈ ball (0:E) δ, ∀ x ∈ K,
      rise f x = a → expanding d (fderiv ℝ (rise f) x) := by
  let W := {u : E × E | rise f u.2 ≠ u.1} ∪
    {u : E × E | expanding d (fderiv ℝ (rise f) u.2)}
  have op : IsOpen W :=
    (isOpen_ne_fun ((rise_diff h).continuous.comp continuous_snd) continuous_fst).union
      ((expanding_open d).preimage
        (((rise_diff h).continuous_fderiv (by simp)).comp continuous_snd))
  have sub : ∀ x ∈ K, ((0:E),x) ∈ W := fun x hx =>
    or_iff_not_imp_left.mpr fun he => ex x hx (not_not.mp he)
  obtain ⟨δ,pδ,t⟩ := open_tube ck op sub
  exact ⟨δ,pδ,fun a ha x hx eq => (t a ha x hx).resolve_left (not_not.mpr eq)⟩
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
open Real (smoothTransition)
def tilt (f : E → ℝ) (a x : E) : ℝ :=
  f x - smoothTransition (2 * f x) * ⟪a,x⟫
omit [FiniteDimensional ℝ E] in
lemma tilt_smooth (h : ContDiff ℝ ∞ f) (a : E) :
    ContDiff ℝ ∞ (tilt f a) :=
  h.sub ((Real.smoothTransition.contDiff.comp (contDiff_const.mul h)).mul
    (contDiff_const.inner ℝ contDiff_id))
omit [FiniteDimensional ℝ E] in
lemma tilt_zero (a : E) (eq : f x = 0) : tilt f a x = 0 := by
  simp [tilt,eq]
omit [FiniteDimensional ℝ E] in
lemma tilt_compact (hc : HasCompactSupport f) (a : E) : HasCompactSupport (tilt f a) :=
  hc.mono fun _ hn eq => hn (tilt_zero a eq)
omit [FiniteDimensional ℝ E] in
lemma tilt_close (hc : HasCompactSupport f) (pr : 0 < r) :
    ∃ δ > (0:ℝ), ∀ a ∈ ball (0:E) δ, ∀ x, |tilt f a x - f x| < r := by
  obtain ⟨B,bB⟩ := (show IsCompact (tsupport f) from hc).exists_bound_of_continuousOn
    (continuous_id (X:=E)).continuousOn
  let L := max B 1
  have pl : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨r / L,div_pos pr pl,?_⟩
  intro a ha x
  by_cases eq : f x = 0
  · simpa only [tilt_zero a eq,eq,sub_zero,abs_zero] using pr
  have le : ‖x‖ ≤ L := (bB x (subset_tsupport _ eq)).trans (le_max_left _ _)
  rw [mem_ball,dist_zero_right,lt_div_iff₀ pl] at ha
  rw [tilt,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans_lt
    (((abs_real_inner_le_norm a x).trans (mul_le_mul_of_nonneg_left le (norm_nonneg a))).trans_lt ha)
lemma tilt_rise (h : ContDiff ℝ ∞ f) (pos : 1/2 < f x) (a : E) :
    rise (tilt f a) =ᶠ[𝓝 x] fun y => rise f y - a := by
  have e : tilt f a =ᶠ[𝓝 x] height f a := by
    filter_upwards [h.continuous.continuousAt.eventually (lt_mem_nhds pos)] with y hy
    have h1 : 1 ≤ 2 * f y := by change 1/2 < f y at hy; linarith
    simp [tilt,height,Real.smoothTransition.one_of_one_le h1]
  filter_upwards [e.eventuallyEq_nhds] with y hy
  have D := ((h.differentiable (by simp) y).hasFDerivAt.sub (innerSL ℝ a).hasFDerivAt).fderiv
  change fderiv ℝ (height f a) y = _ at D
  apply (InnerProductSpace.toDual ℝ E).injective
  ext v
  change ⟪rise (tilt f a) y,v⟫ = ⟪rise f y - a,v⟫
  rw [inner_sub_left,rise_pair,rise_pair,hy.fderiv_eq,D]
  rfl
lemma tilt_deriv (h : ContDiff ℝ ∞ f) (pos : 1/2 < f x) (a : E) :
    fderiv ℝ (rise (tilt f a)) x = fderiv ℝ (rise f) x := by
  rw [(tilt_rise h pos a).fderiv_eq]
  exact (((rise_diff h).differentiable (by simp) x).hasFDerivAt.sub_const a).fderiv
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
variable {X Y U V : Set E} {m u : ℝ}
structure Peak (X Y U : Set E) (d : ℕ) (f : E → ℝ) (m : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  high : 2 < m
  start : ∀ x ∈ X, 2 ≤ f x
  tube : ∀ x, 0 < f x → x ∈ U
  upper : ∀ x, f x ≤ m
  top : ∀ x, f x = m ↔ x ∈ Y
  exp : ∀ x, 0 < f x → f x < m → rise f x = 0 → expanding d (fderiv ℝ (rise f) x)
def band (f : E → ℝ) (r b : ℝ) := {x | r ≤ f x ∧ f x ≤ b}
omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma band_compact (c : Continuous f) (k : HasCompactSupport f) (pr : 0 < r) (b : ℝ) :
    IsCompact (band f r b) := by
  have sub : band f r b ⊆ tsupport f := fun _ h =>
    subset_tsupport _ (pr.trans_le h.1).ne'
  exact (show IsCompact (tsupport f) from k).of_isClosed_subset
    ((isClosed_le continuous_const c).inter (isClosed_le c continuous_const)) sub
lemma Peak.level (p : Peak X Y U d f m) (op : IsOpen V) (sub : Y ⊆ V) :
    ∃ u : ℝ, 1 ≤ u ∧ u < m ∧ ∀ x, u < f x → x ∈ V := by
  have pm := p.high
  let S := tsupport f \ V
  have ck : IsCompact S := (show IsCompact (tsupport f) from p.compact).diff op
  by_cases ne : S.Nonempty
  · obtain ⟨z,hz,mx⟩ := ck.exists_isMaxOn ne p.smooth.continuous.continuousOn
    have lt : f z < m := lt_of_le_of_ne (p.upper z) (fun e => hz.2 (sub ((p.top z).mp e)))
    refine ⟨max 1 (f z),le_max_left _ _,max_lt (by linarith) lt,?_⟩
    intro x hx
    by_contra out
    have pos : 0 < f x := zero_lt_one.trans ((le_max_left _ _).trans_lt hx)
    exact (le_max_right _ _ |>.trans_lt hx).not_ge (mx ⟨subset_tsupport _ pos.ne',out⟩)
  refine ⟨1,le_rfl,by linarith,?_⟩
  intro x hx
  by_contra out
  exact ne ⟨x,subset_tsupport _ (zero_lt_one.trans hx).ne',out⟩
lemma Peak.room (p : Peak X Y U d f m) (op : IsOpen V) (sub : Y ⊆ V) :
    ∃ u r : ℝ, 0 < r ∧ r < 1/2 ∧ 1 < u ∧ u+r < m ∧ ∀ x, u-r < f x → x ∈ V := by
  obtain ⟨l,h1,h2,h3⟩ := p.level op sub
  obtain ⟨r,pr,small⟩ := exists_between
    (show (0:ℝ) < min (1/2) ((m-l)/2) from lt_min (by norm_num) (by linarith))
  obtain ⟨s1,s2⟩ := lt_min_iff.mp small
  exact ⟨l+r,r,pr,s1,by linarith,by linarith,fun x hx => h3 x (by linarith)⟩
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
variable {X Y U V : Set E} {m u : ℝ}
structure Corridor (X Y U V : Set E) (d : ℕ) (f : E → ℝ) (u : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  start : ∀ x ∈ X, 1 < f x
  finish : ∀ x ∈ Y, u < f x
  low : ∀ x, 1 < f x → x ∈ U
  high : ∀ x, u < f x → x ∈ V
  finite : (band f 1 u ∩ {z | rise f z = 0}).Finite
  reg : ∀ x ∈ band f 1 u, rise f x = 0 → Function.Injective (fderiv ℝ (rise f) x)
  exp : ∀ x ∈ band f 1 u, rise f x = 0 → expanding d (fderiv ℝ (rise f) x)
theorem Peak.corridor (p : Peak X Y U d f m) (op : IsOpen V) (sub : Y ⊆ V) :
    ∃ F u, Corridor X Y U V d F u := by
  obtain ⟨u,r,pr,hr,_,hu,lev⟩ := p.room op sub
  let K := band f (1/2) (u+r)
  have ck : IsCompact K := band_compact p.smooth.continuous p.compact (by norm_num) _
  have ex (x) (hx : x ∈ K) := p.exp x (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hx.1)
    (hx.2.trans_lt hu)
  obtain ⟨δ,pδ,persist⟩ := regular_expansion p.smooth ck ex
  obtain ⟨s,ps,close⟩ := tilt_close p.compact pr
  have fld : ContDiff ℝ 1 (rise f) :=
    (rise_diff p.smooth).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨a,ha,reg⟩ := regular_values fld (lt_min pδ ps)
  have small := close a (ball_subset_ball (min_le_right _ _) ha)
  have rise_eq (x) (hx : x ∈ band (tilt f a) 1 u) :
      1/2 < f x ∧ x ∈ K ∧ (rise (tilt f a) x = 0 ↔ rise f x = a) := by
    have pair := abs_lt.mp (small x)
    have gt : 1/2 < f x := by linarith [hx.1]
    refine ⟨gt,⟨gt.le,by linarith [hx.2]⟩,?_⟩
    rw [(tilt_rise p.smooth gt a).self_of_nhds,sub_eq_zero]
  refine ⟨tilt f a,u,tilt_smooth p.smooth a,tilt_compact p.compact a,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    linarith [(abs_lt.mp (small x)).1,p.start x hx]
  · intro x hx
    linarith [(abs_lt.mp (small x)).1,(p.top x).mpr hx]
  · intro x hx
    exact p.tube x (by linarith [(abs_lt.mp (small x)).2])
  · intro x hx
    exact lev x (by linarith [(abs_lt.mp (small x)).2])
  · apply (finite_regular fld reg ck).subset
    rintro x ⟨hx,zero⟩
    exact ⟨(rise_eq x hx).2.1,(rise_eq x hx).2.2.mp zero⟩
  · intro x hx zero
    rw [tilt_deriv p.smooth (rise_eq x hx).1]
    exact reg x ((rise_eq x hx).2.2.mp zero)
  intro x hx zero
  rw [tilt_deriv p.smooth (rise_eq x hx).1]
  exact persist a (ball_subset_ball (min_le_left _ _) ha) x (rise_eq x hx).2.1
    ((rise_eq x hx).2.2.mp zero)
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
variable {X Y U V : Set E} {m u : ℝ}
open scoped unitInterval
lemma step_height (h : ContDiff ℝ ∞ f) (hb : curvature f b) (nt : 0 ≤ t)
    (st : b*t ≤ 1/2) (x : E) : f x ≤ f (step f 0 t x) := by
  have a := (le_add_of_nonneg_right (by positivity : 0 ≤ t/2 * ‖rise f x - 0‖^2)).trans
    (ascent h hb nt st 0 x)
  simpa [height] using a
lemma orbit_mono (h : ContDiff ℝ ∞ f) (hb : curvature f b) (nt : 0 ≤ t)
    (st : b*t ≤ 1/2) (x : E) :
    Monotone (fun n : ℕ => f ((step f 0 t)^[n] x)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact step_height h hb nt st _
lemma uniform_arrival (h : ContDiff ℝ ∞ f) (hb : curvature f b) (nt : 0 ≤ t)
    (st : b*t ≤ 1/2) (ck : IsCompact K) (start : ∀ x ∈ K, 1 < f x)
    (out : ∀ x ∈ K, x ∉ confined (step f 0 t) (band f 1 u)) :
    ∃ n : ℕ, ∀ x ∈ K, u < f ((step f 0 t)^[n] x) := by
  let T := step f 0 t
  let W := fun n : ℕ => {x | u < f (T^[n] x)}
  have op : ∀ n, IsOpen (W n) := fun n => isOpen_lt continuous_const
    (h.continuous.comp ((step_cont h 0 t).iterate n))
  have sub : K ⊆ ⋃ n, W n := by
    intro x hx
    by_contra no
    apply out x hx
    intro n
    refine ⟨(start x hx).le.trans (orbit_mono h hb nt st x (Nat.zero_le n)),?_⟩
    exact le_of_not_gt (fun high => no (mem_iUnion.mpr ⟨n,high⟩))
  obtain ⟨s,ss⟩ := ck.elim_finite_subcover W op sub
  refine ⟨s.sup id,?_⟩
  intro x hx
  obtain ⟨n,hn,good⟩ := mem_iUnion₂.mp (ss hx)
  exact lt_of_lt_of_le good (orbit_mono h hb nt st x (Finset.le_sup (f:=id) hn))
def schedule (f : E → ℝ) (v : E) (t : ℝ) (n : ℕ) (s : I) (x : E) : E :=
  (step f 0 (s.val*t))^[n] (x + s.val • v)
lemma schedule_cont (h : ContDiff ℝ ∞ f) (v : E) (t : ℝ) (n : ℕ) :
    Continuous (fun z : I × E => schedule f v t n z.1 z.2) := by
  have sc : Continuous (fun z : I × E => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  induction n with
  | zero => exact continuous_snd.add (sc.smul continuous_const)
  | succ n ih =>
    simp only [schedule,Function.iterate_succ_apply']
    exact ih.add ((sc.mul continuous_const).smul
      (((rise_diff h).continuous.comp ih).sub continuous_const))
lemma schedule_low (h : ContDiff ℝ ∞ f) (hb : curvature f b) (nt : 0 ≤ t)
    (st : b*t ≤ 1/2) (v : E) (n : ℕ) (s : I) (x : E) :
    f (x+s.val • v) ≤ f (schedule f v t n s x) := by
  have le := mul_le_of_le_one_left nt s.property.2
  exact orbit_mono h hb (mul_nonneg s.property.1 nt)
    ((mul_le_mul_of_nonneg_left le hb.1.le).trans st) _ (Nat.zero_le n)
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
variable {X Y U V : Set E} {m u : ℝ}
open scoped unitInterval
open RouteEight.Nets
def pushes {F : Type} [NormedAddCommGroup F] (A B U V : Set F) (j : ℕ) : Prop :=
  ∀ C D : Set F, IsCompact C → C ⊆ A → Thin j C → IsCompact D → D ⊆ B →
  ∃ M : I → F → F, Continuous (fun z : I × F => M z.1 z.2) ∧
    (∀ x, M 0 x = x) ∧ (∀ s, MapsTo (M s) C U) ∧
    (∀ s, MapsTo (M s) D V) ∧ MapsTo (M 1) C V
omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma translation_gap (h : Continuous f) (ck : IsCompact K) (sub : K ⊆ {x | u < f x}) :
    ∃ r > (0:ℝ), ∀ v ∈ ball (0:E) r, ∀ x ∈ K, u < f (x+v) := by
  let W := {p : E × E | u < f (p.2 + p.1)}
  have op : IsOpen W := isOpen_lt continuous_const (h.comp (continuous_snd.add continuous_fst))
  apply open_tube ck op
  intro x hx
  change u < f (x+0)
  rw [add_zero]
  exact sub hx
omit [FiniteDimensional ℝ E] in
lemma fractional {v : E} (hv : v ∈ ball (0:E) r) (s : I) : s.val • v ∈ ball (0:E) r := by
  rw [mem_ball,dist_zero_right] at hv
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg s.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) s.property.2).trans_lt hv
theorem Corridor.push (p : Corridor X Y U V d f u) (lt : j < d) (dim : d ≤ finrank ℝ E) :
    pushes {x | 1 < f x} {x | u < f x} U V j := by
  intro C D kc ca thin kd db
  obtain ⟨r,pr,l⟩ := translation_gap p.smooth.continuous kc ca
  obtain ⟨s,ps,w⟩ := translation_gap p.smooth.continuous kd db
  obtain ⟨b,hb⟩ : ∃ b, curvature f b := rise_bound p.smooth p.compact
  have pb := hb.1
  let t := (1/2)/b
  have pt : 0 < t := by unfold t; positivity
  have st : b*t ≤ 1/2 := by unfold t; rw [mul_div_cancel₀ _ pb.ne']
  have bad := trapped_thin p.smooth hb pt st
    (band_compact p.smooth.continuous p.compact one_pos u) p.finite p.reg p.exp
  obtain ⟨v,hv,out⟩ := avoid_small thin bad lt dim (lt_min pr ps)
  have vr := ball_subset_ball (min_le_left _ _) hv
  have vs := ball_subset_ball (min_le_right _ _) hv
  have k : IsCompact ((fun x => x+v) '' C) := kc.image (continuous_id.add continuous_const)
  obtain ⟨n,done⟩ := uniform_arrival p.smooth hb pt.le st k
    (by rintro _ ⟨x,hx,rfl⟩; exact l v vr x hx)
    (u:=u) (by rintro _ ⟨x,hx,rfl⟩; exact out x hx)
  refine ⟨schedule f v t n,schedule_cont p.smooth v t n,?_,?_,?_,?_⟩
  · intro x
    have eq : step f 0 0 = id := by ext y; simp [step]
    simp [schedule,eq]
  · intro i x hx
    exact p.low _ ((l _ (fractional vr i) x hx).trans_le
      (schedule_low p.smooth hb pt.le st v n i x))
  · intro i x hx
    exact p.high _ ((w _ (fractional vs i) x hx).trans_le
      (schedule_low p.smooth hb pt.le st v n i x))
  intro x hx
  apply p.high
  simpa only [schedule,show (1:I).val = 1 by rfl,one_mul,one_smul] using
    done (x+v) (mem_image_of_mem _ hx)
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
variable {X Y U V : Set E} {m u : ℝ}
open RouteEight.Nets
open scoped unitInterval
def squeezes {F : Type} [NormedAddCommGroup F] (X Y : Set F) (j : ℕ) : Prop :=
  ∀ U V : Set F, IsOpen U → IsOpen V → X ⊆ U → Y ⊆ V →
    ∃ A B : Set F, IsOpen A ∧ IsOpen B ∧ X ⊆ A ∧ Y ⊆ B ∧ pushes A B U V j
theorem squeezes_of_peaks (lt : j < d) (dim : d ≤ finrank ℝ E)
    (pk : ∀ U : Set E, IsOpen U → X ⊆ U → ∃ f m, Peak X Y U d f m) :
    squeezes X Y j := by
  intro U V ou ov xu yv
  obtain ⟨f,m,p⟩ := pk U ou xu
  obtain ⟨F,u,c⟩ := p.corridor ov yv
  exact ⟨_,_,isOpen_lt continuous_const c.smooth.continuous,
    isOpen_lt continuous_const c.smooth.continuous,c.start,c.finish,c.push lt dim⟩
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {S Z : Set F}
theorem squeezes.change (e : F ≃L[ℝ] G) (h : squeezes (e '' S) (e '' Z) j) :
    squeezes S Z j := by
  intro U V ou ov su zv
  have es : e '' S ⊆ e.symm ⁻¹' U := by
    rintro _ ⟨x,hx,rfl⟩
    simpa using su hx
  have ez : e '' Z ⊆ e.symm ⁻¹' V := by
    rintro _ ⟨x,hx,rfl⟩
    simpa using zv hx
  obtain ⟨A,B,oa,ob,sa,zb,m⟩ := h _ _
    (ou.preimage e.symm.continuous) (ov.preimage e.symm.continuous) es ez
  refine ⟨e ⁻¹' A,e ⁻¹' B,oa.preimage e.continuous,ob.preimage e.continuous,
    fun _ hx => sa (mem_image_of_mem _ hx),fun _ hx => zb (mem_image_of_mem _ hx),?_⟩
  intro C D ck ca tc dk db
  obtain ⟨M,cm,start,stay,bd,last⟩ := m (e '' C) (e '' D) (ck.image e.continuous)
    (image_subset_iff.mpr ca) (tc.smooth (𝕂:=ℝ) fun _ _ => e.contDiff.contDiffAt)
    (dk.image e.continuous) (image_subset_iff.mpr db)
  refine ⟨fun t x => e.symm (M t (e x)),?_,?_,?_,?_,?_⟩
  · exact e.symm.continuous.comp (cm.comp
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  · intro x
    simp only [start,e.symm_apply_apply]
  · exact fun i _ hx => stay i (mem_image_of_mem e hx)
  · exact fun i _ hx => bd i (mem_image_of_mem e hx)
  exact fun _ hx => last (mem_image_of_mem e hx)
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
variable {X Y U V : Set E} {m u : ℝ}
variable {P : E → E} {G : E → ℝ} {L C : ℝ}
def nearest (X : Set E) (P : E → E) : Prop :=
  ∀ x, P x ∈ X ∧ ∀ y ∈ X, ‖x-P x‖ ≤ ‖x-y‖
omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma nearest.fix (h : nearest X P) (hx : x ∈ X) : P x = x :=
  (sub_eq_zero.mp (norm_le_zero_iff.mp ((h x).2 x hx |>.trans_eq
    (by simp)))).symm
omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma nearest.gap (h : nearest X P) (x : E) : infDist x X = ‖x-P x‖ := by
  rw [← dist_eq_norm]
  refine le_antisymm (infDist_le_dist_of_mem (h x).1)
    ((le_infDist ⟨_,(h x).1⟩).mpr ?_)
  intro y hy
  rw [dist_eq_norm,dist_eq_norm]
  exact (h x).2 y hy
omit [FiniteDimensional ℝ E] in
lemma ray_unique (u w : E) (first : ‖u‖ ≤ ‖u+w‖)
    (next : ‖(1-t) • u + w‖ ≤ ‖(1-t) • u‖) (pt : 0 < t) (lt : t ≤ 1) :
    w = 0 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) first 2
  have s := pow_le_pow_left₀ (norm_nonneg _) next 2
  rw [norm_add_sq_real] at h
  rw [norm_add_sq_real,real_inner_smul_left] at s
  by_contra ne
  have p := mul_pos pt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ne))
  nlinarith only [p,s,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr lt)]
omit [FiniteDimensional ℝ E] in
lemma nearest.ray (h : nearest X P) (x : E) (pt : 0 < t) (lt : t ≤ 1) :
    P (x + t • (P x-x)) = P x := by
  let z := x + t • (P x-x)
  let w := P x-P z
  let u := x-P x
  have A : ‖u‖ ≤ ‖u+w‖ := by
    unfold u w
    rw [sub_add_sub_cancel]
    exact (h x).2 (P z) (h z).1
  have eq : (1-t) • u = z-P x := by
    unfold u z
    rw [sub_smul,one_smul,← neg_sub x (P x),smul_neg]
    abel
  have B : ‖(1-t) • u + w‖ ≤ ‖(1-t) • u‖ := by
    rw [eq]
    unfold w
    rw [sub_add_sub_cancel]
    exact (h z).2 (P x) (h x).1
  exact (sub_eq_zero.mp (ray_unique u w A B pt lt)).symm
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
variable {X Y U V : Set E} {m u : ℝ}
variable {P : E → E} {G : E → ℝ} {L C : ℝ}
open Real (smoothTransition)
structure Tubular (X U : Set E) (P : E → E) (r : ℝ) : Prop where
  compact : IsCompact X
  near : nearest X P
  pos : 0 < r
  inside : ∀ x, ‖x-P x‖ < r → x ∈ U
  smooth : ∀ x, ‖x-P x‖ < r → ContDiffAt ℝ ∞ P x
def trim (s : ℝ) := smoothTransition (1+s) * s
lemma trim_smooth : ContDiff ℝ ∞ trim :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul contDiff_id
lemma trim_keep (h : 0 ≤ t) : trim t = t := by
  unfold trim
  rw [Real.smoothTransition.one_of_one_le (by linarith),one_mul]
lemma trim_dead (h : t ≤ -1) : trim t = 0 := by
  unfold trim
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul]
lemma trim_positive (h : 0 < trim t) : 0 < t :=
  lt_of_not_ge fun ne =>
    h.not_ge (mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _) ne)
def raw (P : E → E) (G : E → ℝ) (L C : ℝ) (x : E) :=
  L - G (P x) - C * ‖x-P x‖^2
def peak (P : E → E) (G : E → ℝ) (L C : ℝ) := trim ∘ raw P G L C
structure Ridge (X U : Set E) (P : E → E) (r : ℝ) (G : E → ℝ) (L C : ℝ) : Prop where
  tube : Tubular X U P r
  smooth : ContDiff ℝ ∞ G
  nonneg : ∀ z ∈ X, 0 ≤ G z
  large : 2 < L
  low : ∀ z ∈ X, 2 ≤ L - G z
  pc : 0 < C
  room : L + 1 < C * r^2
omit [FiniteDimensional ℝ E] in
lemma Ridge.zero_near (p : Ridge X U P r G L C) (far : r ≤ ‖x-P x‖) :
    peak P G L C =ᶠ[𝓝 x] (fun _ => 0) := by
  have hi : L+1 < C * infDist x X ^ 2 := by
    rw [p.tube.near.gap]
    exact p.room.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ p.tube.pos.le far 2) p.pc.le)
  have cont : Continuous (fun y => C * infDist y X ^ 2) :=
    continuous_const.mul ((continuous_infDist_pt X).pow 2)
  filter_upwards [cont.continuousAt.eventually (lt_mem_nhds hi)] with y hy
  apply trim_dead
  change L+1 < C * infDist y X ^ 2 at hy
  rw [p.tube.near.gap] at hy
  unfold raw
  linarith [p.nonneg (P y) (p.tube.near y).1]
omit [FiniteDimensional ℝ E] in
lemma Ridge.regular (p : Ridge X U P r G L C) : ContDiff ℝ ∞ (peak P G L C) := by
  refine contDiff_iff_contDiffAt.mpr ?_
  intro x
  by_cases near : ‖x-P x‖ < r
  · have dp := p.tube.smooth x near
    have dr : ContDiffAt ℝ ∞ (raw P G L C) x :=
      (contDiffAt_const.sub (p.smooth.contDiffAt.comp x dp)).sub
        (contDiffAt_const.mul ((contDiffAt_id.sub dp).norm_sq ℝ))
    exact trim_smooth.contDiffAt.comp x dr
  exact contDiffAt_const.congr_of_eventuallyEq (p.zero_near (le_of_not_gt near))
lemma Ridge.support (p : Ridge X U P r G L C) : HasCompactSupport (peak P G L C) := by
  have ck : IsCompact (cthickening r X) := p.tube.compact.cthickening
  change IsCompact (closure (Function.support (peak P G L C)))
  apply ck.of_isClosed_subset isClosed_closure
  apply closure_minimal _ ck.isClosed
  intro x hx
  have le : ‖x-P x‖ < r := lt_of_not_ge fun ne => hx (p.zero_near ne).self_of_nhds
  exact mem_cthickening_of_dist_le x (P x) r X (p.tube.near x).1 (by rw [dist_eq_norm]; exact le.le)
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
variable {X Y U V : Set E} {m u : ℝ}
variable {P : E → E} {G : E → ℝ} {L C : ℝ}
omit [FiniteDimensional ℝ E] in
lemma Ridge.along (p : Ridge X U P r G L C) (x : E) (pt : 0 < t) (lt : t ≤ 1) :
    raw P G L C (x+t • (P x-x)) = L-G (P x) - C*((1-t)^2 * ‖x-P x‖^2) := by
  have eq : x + t • (P x-x) - P x = (1-t) • (x-P x) := by
    rw [sub_smul,one_smul,← neg_sub x (P x),smul_neg]
    abel
  unfold raw
  rw [p.tube.near.ray x pt lt,eq,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr lt),mul_pow]
omit [FiniteDimensional ℝ E] in
lemma Ridge.along_deriv (p : Ridge X U P r G L C) (hx : 0 < peak P G L C x) :
    HasDerivWithinAt (fun t : ℝ => peak P G L C (x+t • (P x-x)))
      (2*C*‖x-P x‖^2) (Ioi 0) 0 := by
  let g := fun t : ℝ => L-G (P x) - C*((1-t)^2 * ‖x-P x‖^2)
  have dh : HasDerivAt g (2*C*‖x-P x‖^2) 0 := by
    have D := HasDerivAt.const_sub (L-G (P x))
      (((((hasDerivAt_id' (0:ℝ)).const_sub 1).pow 2).mul_const (‖x-P x‖^2)).const_mul C)
    have e : 2*C*‖x-P x‖^2 =
        -(C*(((2:ℝ)*(1-0)^(2-1:ℕ)*(-1))*‖x-P x‖^2)) := by ring
    rw [e]
    exact D
  have pos : 0 < g 0 := by simpa [g,raw] using (trim_positive hx)
  refine dh.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1),
      (dh.continuousAt.continuousWithinAt (s:=Ioi 0)).eventually (lt_mem_nhds pos)] with t ht hy
    change trim (raw _ _ _ _ _) = g t
    rw [p.along x ht.1 ht.2.le]
    exact trim_keep (le_of_lt hy)
  simp only [zero_smul,add_zero]
  exact (trim_keep (trim_positive hx).le).trans (by simp [g,raw])
theorem Ridge.critical (p : Ridge X U P r G L C) (hx : 0 < peak P G L C x)
    (z : rise (peak P G L C) x = 0) : x ∈ X := by
  let a := fun t : ℝ => x+t • (P x-x)
  have da : HasDerivAt a (P x-x) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (P x-x)).const_add x)
  have e : a 0 = x := by simp [a]
  have w := ((p.regular.differentiable (by simp) (a 0)).hasFDerivAt.comp_hasDerivAt 0 da)
  have eq := UniqueDiffWithinAt.eq_deriv (Ioi (0:ℝ)) (uniqueDiffWithinAt_Ioi _)
    w.hasDerivWithinAt (p.along_deriv hx)
  rw [e,← rise_pair,z,inner_zero_left] at eq
  by_cases hit : x = P x
  · exact hit.symm ▸ (p.tube.near x).1
  have pc := p.pc
  have ne := sub_ne_zero.mpr hit
  exact False.elim ((show 0 < 2*C*‖x-P x‖^2 by positivity).ne eq)
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
variable {H : E →L[ℝ] E} {P : Submodule ℝ E}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : F →ₗ[ℝ] E}
lemma spare_direction (dim : 2 * finrank ℝ P < finrank ℝ F)
    (pairs : ∀ x : F, x ≠ 0 → 0 < quad H (A x) + quad H (B x)) :
    ∃ y, H y ∈ Pᗮ ∧ 0 < quad H y := by
  let T := P.orthogonalProjectionOnto.toLinearMap.comp H.toLinearMap
  let S := (T.comp A).prod (T.comp B)
  have nz : LinearMap.ker S ≠ ⊥ := by
    intro e
    have le := LinearMap.finrank_le_finrank_of_injective (f:=S) (LinearMap.ker_eq_bot.mp e)
    rw [finrank_prod] at le
    omega
  obtain ⟨x,hx,ne⟩ := (LinearMap.ker S).ne_bot_iff.mp nz
  have eq : (P.orthogonalProjectionOnto (H (A x)),P.orthogonalProjectionOnto (H (B x))) = (0,0) := hx
  by_cases pos : 0 < quad H (A x)
  · exact ⟨A x,Submodule.orthogonalProjectionOnto_eq_zero_iff.mp (congrArg Prod.fst eq),pos⟩
  exact ⟨B x,Submodule.orthogonalProjectionOnto_eq_zero_iff.mp (congrArg Prod.snd eq),
    by linarith [pairs x ne]⟩
omit [FiniteDimensional ℝ E] in
lemma enlarge_positive (sym : ∀ v w, ⟪H v,w⟫ = ⟪v,H w⟫)
    (hp : ∀ v ∈ P, v ≠ 0 → 0 < quad H v)
    (perp : H y ∈ Pᗮ) (pos : 0 < quad H y) :
    ∃ W : Submodule ℝ E, P < W ∧ ∀ v ∈ W, v ≠ 0 → 0 < quad H v := by
  have notin : y ∉ P := by
    intro hy
    exact pos.ne (P.inner_left_of_mem_orthogonal hy perp).symm
  refine ⟨P ⊔ Submodule.span ℝ {y},lt_of_le_not_ge le_sup_left ?_,?_⟩
  · exact fun le => notin (le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)))
  intro z hz ne
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [quad_add sym,sym v y,P.inner_right_of_mem_orthogonal hv perp]
  by_cases zero : v = 0
  · have tn : t ≠ 0 := by intro e; simp [e,zero] at ne
    have pq := mul_pos (sq_pos_of_ne_zero tn) pos
    have qz : quad H v = 0 := by simp [zero,quad]
    rw [qz]
    nlinarith only [pq]
  nlinarith only [hp v hv zero,mul_nonneg (sq_nonneg t) pos.le]
theorem expanding_of_pairs (sym : ∀ v w, ⟪H v,w⟫ = ⟪v,H w⟫)
    (dim : 2*d ≤ finrank ℝ F)
    (pairs : ∀ x : F, x ≠ 0 → 0 < quad H (A x) + quad H (B x)) : expanding d H := by
  have aux : ∀ n ≤ d, expanding n H := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨⊥,Nat.zero_le _,?_⟩
      intro z hz ne
      exact (ne hz).elim
    | succ n ih =>
      obtain ⟨P,p,hp⟩ := ih (Nat.le_of_succ_le hn)
      by_cases le : n+1 ≤ finrank ℝ P
      · exact ⟨P,le,hp⟩
      obtain ⟨y,hy,pos⟩ := spare_direction (P:=P) (by omega) pairs
      obtain ⟨W,lt,a⟩ := enlarge_positive sym hp hy pos
      exact ⟨W,Nat.succ_le_of_lt (p.trans_lt (Submodule.finrank_lt_finrank_of_lt lt)),a⟩
  exact aux d le_rfl
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
variable {X Y U V : Set E} {m u : ℝ}
variable {P : E → E} {G : E → ℝ} {L C : ℝ}
def tangent_gain (X : Set E) (G : E → ℝ) (d : ℕ) : Prop :=
  ∀ x ∈ X, 0 < G x → ∀ (F : E → ℝ) (L : ℝ),
    ContDiff ℝ ∞ F → (∀ y ∈ X, F y = L-G y) → rise F x = 0 →
    expanding d (fderiv ℝ (rise F) x)
omit [FiniteDimensional ℝ E] in
lemma Ridge.value (p : Ridge X U P r G L C) (x : E) (hx : x ∈ X) :
    peak P G L C x = L-G x := by
  have pos : 0 ≤ L-G x := (by norm_num : (0:ℝ) ≤ 2).trans (p.low x hx)
  simp [peak,raw,p.tube.near.fix hx,trim_keep pos]
omit [FiniteDimensional ℝ E] in
lemma Ridge.ceiling (p : Ridge X U P r G L C) (x : E) :
    peak P G L C x ≤ L := by
  have hi := p.large
  by_cases pos : 0 < peak P G L C x
  · rw [peak,Function.comp_apply,trim_keep (trim_positive pos).le,raw]
    exact (sub_le_self _ (mul_nonneg p.pc.le (sq_nonneg _))).trans
      (sub_le_self _ (p.nonneg _ (p.tube.near x).1))
  linarith
omit [FiniteDimensional ℝ E] in
lemma Ridge.maximum (p : Ridge X U P r G L C) (x : E) :
    peak P G L C x = L ↔ x ∈ X ∧ G x = 0 := by
  constructor
  · intro eq
    have pos : 0 < peak P G L C x := by rw [eq]; linarith [p.large]
    have w := eq
    rw [peak,Function.comp_apply,trim_keep (trim_positive pos).le,raw] at w
    have z := p.nonneg _ (p.tube.near x).1
    have pr := p.pc
    have same : x = P x := by
      by_contra bad
      have ne := sub_ne_zero.mpr bad
      have lt : 0 < C * ‖x-P x‖^2 := by positivity
      linarith
    have hit : x ∈ X := same.symm ▸ (p.tube.near x).1
    rw [p.value x hit] at eq
    exact ⟨hit,by linarith⟩
  rintro ⟨hx,h0⟩
  rw [p.value x hx,h0,sub_zero]
theorem Ridge.toPeak (p : Ridge X U P r G L C) (tg : tangent_gain X G d)
    (eq : ∀ x, x ∈ X ∧ G x = 0 ↔ x ∈ Y) : Peak X Y U d (peak P G L C) L := by
  refine ⟨p.regular,p.support,p.large,?_,?_,p.ceiling,fun x => (p.maximum x).trans (eq x),?_⟩
  · intro x hx
    rw [p.value x hx]
    exact p.low x hx
  · intro x hx
    exact p.tube.inside x (lt_of_not_ge fun far => hx.ne' (p.zero_near far).self_of_nhds)
  intro x hx lt z
  have mem := p.critical hx z
  rw [p.value x mem] at lt
  exact tg x mem (by linarith) _ _ p.regular p.value z
theorem Tubular.make (h : Tubular X U P r)
    (sm : ContDiff ℝ ∞ G) (nn : ∀ x ∈ X, 0 ≤ G x) (tg : tangent_gain X G d)
    (eq : ∀ x, x ∈ X ∧ G x = 0 ↔ x ∈ Y) :
    ∃ F m, Peak X Y U d F m := by
  obtain ⟨B,bd⟩ := h.compact.exists_bound_of_continuousOn sm.continuous.continuousOn
  let M := max B 1
  have pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  let L := M+2
  have hi : 2 < L := by unfold L; linarith
  have pr := h.pos
  let C := (L+2)/r^2
  have pc : 0 < C := div_pos (by linarith) (by positivity)
  have room : L+1 < C*r^2 := by
    unfold C
    rw [div_mul_cancel₀ _ (by positivity)]
    linarith
  have low (z) (hz : z ∈ X) : 2 ≤ L-G z := by
    have le : G z ≤ M := (le_abs_self _).trans ((bd z hz).trans (le_max_left _ _))
    unfold L
    linarith
  have p : Ridge X U P r G L C := ⟨h,sm,nn,hi,low,pc,room⟩
  exact ⟨_,_,p.toPeak tg eq⟩
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {x u : A} {f g : A → B} {F : B → C} {q : A → ℝ} {L : ℝ}
def rayD (f : A → B) (u x : A) : B := fderiv ℝ f x u
def rayDD (f : A → B) (u x : A) : B := rayD (rayD f u) u x
lemma rayDD_congr (h : f =ᶠ[𝓝 x] g) (u : A) : rayDD f u x = rayDD g u x := by
  have e : rayD f u =ᶠ[𝓝 x] rayD g u := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    exact DFunLike.congr_fun (hy.fderiv_eq (𝕜:=ℝ)) u
  exact DFunLike.congr_fun (e.fderiv_eq (𝕜:=ℝ)) u
lemma diff_near (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  have a : ContDiffAt ℝ 1 f x := h.of_le (WithTop.coe_le_coe.mpr le_top)
  exact (a.eventually (by simp)).mono fun y hy => hy.differentiableAt one_ne_zero
lemma rayD_diff (h : ContDiffAt ℝ ∞ f x) (u : A) :
    DifferentiableAt ℝ (rayD f u) x := by
  have e : ContDiffAt ℝ ∞ (fderiv ℝ f) x := h.fderiv_right (by simp)
  exact (e.differentiableAt (by simp)).clm_apply (differentiableAt_const u)
lemma critical_comp (h : ContDiffAt ℝ ∞ f x) (hs : ContDiffAt ℝ ∞ F (f x))
    (z : fderiv ℝ F (f x) = 0) (u : A) :
    rayDD (F ∘ f) u x = fderiv ℝ (fderiv ℝ F) (f x) (rayD f u x) (rayD f u x) := by
  have e : rayD (F ∘ f) u =ᶠ[𝓝 x] fun y => (fderiv ℝ F ∘ f) y (rayD f u y) := by
    filter_upwards [diff_near h,h.continuousAt.eventually (diff_near hs)] with y hy fy
    unfold rayD
    rw [fderiv_comp y fy hy]
    rfl
  have dF : DifferentiableAt ℝ (fderiv ℝ F) (f x) :=
    (show ContDiffAt ℝ ∞ (fderiv ℝ F) (f x) from hs.fderiv_right (by simp)).differentiableAt (by simp)
  have df := h.differentiableAt (by simp)
  change fderiv ℝ (rayD (F ∘ f) u) x u = _
  rw [e.fderiv_eq,fderiv_clm_apply (dF.comp x df) (rayD_diff h u),
    fderiv_comp x dF df,add_apply,ContinuousLinearMap.comp_apply,
    Function.comp_apply,z,zero_apply,zero_add]
  rfl
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {x u : A} {f g : A → B} {F : B → C} {q : A → ℝ} {L : ℝ}
lemma rayD_recip (h : DifferentiableAt ℝ q x) (nz : L - q x ≠ 0) (u : A) :
    rayD (fun y => (L-q y)⁻¹) u x = ((L-q x)^2)⁻¹ * rayD q u x := by
  let g := fun y => L-q y
  have hg : DifferentiableAt ℝ g x := h.const_sub _
  have hi : DifferentiableAt ℝ (fun t : ℝ => t⁻¹) (g x) := differentiableAt_inv nz
  change fderiv ℝ ((fun t : ℝ => t⁻¹) ∘ g) x u = _
  rw [fderiv_comp x hi hg,fderiv_inv,ContinuousLinearMap.comp_apply]
  unfold g
  rw [fderiv_const_sub,neg_apply,ContinuousLinearMap.toSpanSingleton_apply]
  simp only [smul_eq_mul,rayD]
  ring
lemma critical_recip (h : ContDiffAt ℝ ∞ q x) (nz : L - q x ≠ 0)
    (z : fderiv ℝ q x = 0) (u : A) :
    rayDD (fun y => (L-q y)⁻¹) u x = ((L-q x)^2)⁻¹ * rayDD q u x := by
  let w := fun y => ((L-q y)^2)⁻¹
  have e : rayD (fun y => (L-q y)⁻¹) u =ᶠ[𝓝 x] w * rayD q u := by
    filter_upwards [diff_near h,h.continuousAt.eventually
      ((isOpen_ne_fun (continuous_const.sub continuous_id) continuous_const).mem_nhds nz)] with y hy ne
    exact rayD_recip hy ne u
  have dw : DifferentiableAt ℝ w x := ((h.differentiableAt (by simp) |>.const_sub L).pow 2).inv
    (pow_ne_zero _ nz)
  have eq : rayD q u x = 0 := by rw [rayD,z,zero_apply]
  change fderiv ℝ (rayD _ u) x u = _
  rw [e.fderiv_eq,fderiv_mul dw (rayD_diff h u),eq,zero_smul,add_zero]
  rfl
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {D F : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {w : D → F} {x : D}
lemma real_ray (h : DifferentiableAt ℂ w x) (v : D) :
    rayD w v x = fderiv ℂ w x v := by
  unfold rayD
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl
lemma ray_I (h : DifferentiableAt ℂ w x) (v : D) :
    rayD w (Complex.I • v) x = Complex.I • rayD w v x := by
  rw [real_ray h,real_ray h,map_smul]
variable [CompleteSpace F]
lemma ray_hol (h : AnalyticAt ℂ w x) (v : D) :
    DifferentiableAt ℂ (rayD w v) x := by
  have e : rayD w v =ᶠ[𝓝 x] fun y => fderiv ℂ w y v := by
    filter_upwards [h.eventually_analyticAt] with y hy
    exact real_ray hy.differentiableAt v
  have d : ContDiffAt ℂ ∞ (fderiv ℂ w) x :=
    (show ContDiffAt ℂ ∞ w x from h.contDiffAt).fderiv_right (by simp)
  exact ((d.differentiableAt (by simp)).clm_apply (differentiableAt_const v)).congr_of_eventuallyEq e
lemma hol_pair (h : AnalyticAt ℂ w x) (v : D) :
    rayDD w (Complex.I • v) x = -rayDD w v x := by
  have e : rayD w (Complex.I • v) =ᶠ[𝓝 x] Complex.I • rayD w v := by
    filter_upwards [h.eventually_analyticAt] with y hy
    exact ray_I hy.differentiableAt v
  have hv := ray_hol h v
  change fderiv ℝ (rayD w (Complex.I • v)) x (Complex.I • v) = _
  rw [e.fderiv_eq,fderiv_const_smul (hv.restrictScalars ℝ)]
  change Complex.I • rayD (rayD w v) (Complex.I • v) x = _
  rw [ray_I hv,smul_smul,Complex.I_mul_I,neg_one_smul]
  rfl
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {D F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {w : D → F} {x : D}
lemma norm2_first (h : DifferentiableAt ℝ w x) (v : D) :
    rayD (fun y => ‖w y‖^2) v x = 2 * ⟪w x,rayD w v x⟫ := by
  rw [rayD,h.hasFDerivAt.norm_sq.fderiv,two_smul,two_mul,add_apply]
  rfl
lemma norm2_second (h : ContDiffAt ℝ ∞ w x) (v : D) :
    rayDD (fun y => ‖w y‖^2) v x =
      2 * (⟪w x,rayDD w v x⟫ + ‖rayD w v x‖^2) := by
  have e : rayD (fun y => ‖w y‖^2) v =ᶠ[𝓝 x] fun y => 2 * ⟪w y,rayD w v y⟫ :=
    (diff_near h).mono fun y hy => norm2_first hy v
  have D := (h.differentiableAt (by simp)).hasFDerivAt.inner ℝ (rayD_diff h v).hasFDerivAt
  change fderiv ℝ (rayD _ v) x v = _
  rw [e.fderiv_eq,fderiv_const_mul D.differentiableAt 2,D.fderiv,← real_inner_self_eq_norm_sq]
  rfl
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
variable {X Y U V : Set E} {m u : ℝ}
variable {P : E → E} {G : E → ℝ} {L C : ℝ}
variable {D F : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {w : D → F} {b₀ : D} {γ : D → E}
lemma norm_trace (h : AnalyticAt ℂ w b₀) (v : D) :
    rayDD (fun y => ‖w y‖^2) v b₀ + rayDD (fun y => ‖w y‖^2) (Complex.I • v) b₀ =
      4 * ‖rayD w v b₀‖^2 := by
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have d : ContDiffAt ℝ ∞ w b₀ :=
    (show ContDiffAt ℂ ∞ w b₀ from h.contDiffAt).restrict_scalars ℝ
  rw [norm2_second d,norm2_second d,hol_pair h,inner_neg_right,ray_I h.differentiableAt,
    norm_smul,Complex.norm_I,one_mul]
  ring
lemma weighted_ray (h : ContDiff ℝ ∞ f) (hc : ContDiffAt ℝ ∞ γ b₀)
    (cr : rise f (γ b₀) = 0) (nz : L - f (γ b₀) ≠ 0) (v : D) :
    rayDD (fun y => (L-f (γ y))⁻¹) v b₀ = ((L-f (γ b₀))^2)⁻¹ *
      quad (fderiv ℝ (rise f) (γ b₀)) (rayD γ v b₀) := by
  have zero : fderiv ℝ f (γ b₀) = 0 := by
    ext z
    rw [← rise_pair,cr,inner_zero_left,zero_apply]
  have zc : fderiv ℝ (f ∘ γ) b₀ = 0 := by
    rw [fderiv_comp _ (h.differentiable (by simp) _) (hc.differentiableAt (by simp)),zero]
    rfl
  change rayDD (fun y => (L-(f ∘ γ) y)⁻¹) _ _ = _
  rw [critical_recip (h.contDiffAt.comp b₀ hc) nz zc,
    critical_comp hc h.contDiffAt zero,quad,rise_hessian h]
  rfl
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}
variable {X Y U V : Set E} {m u : ℝ}
variable {P : E → E} {G : E → ℝ} {L C : ℝ}
variable {D F : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {w : D → F} {b₀ : D} {γ : D → E}
theorem lift_expands (h : ContDiff ℝ ∞ f) (hc : ContDiffAt ℝ ∞ γ b₀)
    (cr : rise f (γ b₀) = 0) (nz : L - f (γ b₀) ≠ 0)
    (hol : AnalyticAt ℂ w b₀) (inj : Function.Injective (fderiv ℂ w b₀))
    (eq : (fun y => (L - f (γ y))⁻¹) =ᶠ[𝓝 b₀] fun y => ‖w y‖^2)
    (dim : 2*d ≤ finrank ℝ D) : expanding d (fderiv ℝ (rise f) (γ b₀)) := by
  let A := (fderiv ℝ γ b₀).toLinearMap
  let J : D →L[ℝ] D := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  refine expanding_of_pairs (A:=A) (B:=A.comp J.toLinearMap) (rise_symm h _) dim ?_
  intro v hv
  have ne : rayD w v b₀ ≠ 0 := by
    rw [real_ray hol.differentiableAt]
    exact fun z => hv (inj (z.trans (map_zero _).symm))
  have pos : 0 < 4 * ‖rayD w v b₀‖ ^ 2 := by positivity
  have id := norm_trace hol v
  rw [← rayDD_congr eq,← rayDD_congr eq,weighted_ray h hc cr nz,weighted_ray h hc cr nz,
    ← mul_add] at id
  exact pos_of_mul_pos_right (pos.trans_eq id.symm) (inv_nonneg.mpr (sq_nonneg _))
theorem lifted_gain (hc : ContDiffAt ℝ ∞ γ b₀) (mem : ∀ᶠ y in 𝓝 b₀, γ y ∈ X)
    (hol : AnalyticAt ℂ w b₀) (inj : Function.Injective (fderiv ℂ w b₀))
    (eq : (fun y => (G (γ y))⁻¹) =ᶠ[𝓝 b₀] fun y => ‖w y‖^2)
    (dim : 2*d ≤ finrank ℝ D) (pos : 0 < G (γ b₀))
    (h : ContDiff ℝ ∞ f) (cond : ∀ y ∈ X, f y = L-G y) (cr : rise f (γ b₀) = 0) :
    expanding d (fderiv ℝ (rise f) (γ b₀)) := by
  have id (y) (hy : γ y ∈ X) : L - f (γ y) = G (γ y) := by
    rw [cond _ hy,sub_sub_cancel]
  refine lift_expands h hc cr (show L - f (γ b₀) ≠ 0 from
    (id _ mem.self_of_nhds).trans_ne pos.ne') hol inj ?_ dim
  filter_upwards [mem,eq] with y hy ey
  rw [id y hy]
  exact ey
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
open OMA.S_wp_hodge_conjecture BertiniGeometry
open RouteEight.TaylorRead
open MvPolynomial (eval)
variable {n d j m : ℕ} {X Y : Set (HSpace n)}
    {f : MvPolynomial (Fin (n+1)) ℂ} {z : Fin (n+1) → ℂ}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    {x : HSpace n} {u : HChartSpace d}
lemma eval_analytic (f : MvPolynomial (Fin (n+1)) ℂ) (z : Fin (n+1) → ℂ) :
    AnalyticAt ℂ (fun v => eval v f) z := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact analyticAt_const
  | add p q a b =>
    simp only [map_add]
    exact a.add b
  | mul_X p i a =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact a.mul ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin (n+1) => ℂ) i).analyticAt z)
def col (x : HSpace n) (i : Fin (n+1)) : Fin (n+1) → ℂ := fun j => x (j,i)
def magnitude (z : Fin (n+1) → ℂ) := ∑ j, ‖z j‖ ^ 2
def denom (m : ℕ) (x : HSpace n) : ℝ :=
  (∑ j, (magnitude (col x j)) ^ m) + ‖1 - ∑ j, x (j,j)‖^2
def numer (f : MvPolynomial (Fin (n+1)) ℂ) (x : HSpace n) : ℝ :=
  ∑ j, ‖eval (col x j) f‖^2
def sectionSq (m : ℕ) (f : MvPolynomial (Fin (n+1)) ℂ) (x : HSpace n) :=
  numer f x / denom m x
lemma magnitude_nn (z : Fin (n+1) → ℂ) : 0 ≤ magnitude z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma denom_pos (m : ℕ) (x : HSpace n) : 0 < denom m x := by
  by_cases h : (∑ j, x (j,j)) = 1
  · have ne : ∃ j, x (j,j) ≠ 0 := by
      by_contra! he
      simp [he] at h
    obtain ⟨j,hj⟩ := ne
    have v : col x j ≠ 0 := fun e => hj (congrFun e j)
    exact add_pos_of_pos_of_nonneg (Finset.sum_pos'
      (fun _ _ => pow_nonneg (magnitude_nn _) _)
      ⟨j,Finset.mem_univ _,pow_pos (projPt_denom_pos v) _⟩) (sq_nonneg _)
  have ne := sub_ne_zero.mpr (Ne.symm h)
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ =>
    pow_nonneg (magnitude_nn _) _) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ne))
lemma section_nonneg (m : ℕ) (f : MvPolynomial (Fin (n+1)) ℂ) (x : HSpace n) :
    0 ≤ sectionSq m f x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (denom_pos m x).le
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
open OMA.S_wp_hodge_conjecture BertiniGeometry
open RouteEight.TaylorRead
open MvPolynomial (eval)
variable {n d j m : ℕ} {X Y : Set (HSpace n)}
    {f : MvPolynomial (Fin (n+1)) ℂ} {z : Fin (n+1) → ℂ}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    {x : HSpace n} {u : HChartSpace d}
lemma entry_regular (n : ℕ) (i j : Fin (n+1)) :
    ContDiff ℝ ∞ (fun x : HSpace n => x (i,j)) :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) × Fin (n+1) => ℂ) (i,j)).contDiff
lemma denom_regular (m n : ℕ) : ContDiff ℝ ∞ (denom (n:=n) m) := by
  refine ContDiff.add (ContDiff.sum fun i _ => ?_)
    ((contDiff_const.sub (ContDiff.sum fun j _ => entry_regular n j j)).norm_sq ℝ)
  exact (ContDiff.sum fun j _ => (entry_regular n j i).norm_sq ℝ).pow m
lemma section_regular (m : ℕ) (f : MvPolynomial (Fin (n+1)) ℂ) :
    ContDiff ℝ ∞ (sectionSq m f) := by
  have d : ContDiff ℝ ∞ (fun z => eval z f) := by
    exact contDiff_iff_contDiffAt.mpr fun z =>
      (show AnalyticAt ℝ (fun z => eval z f) z from (eval_analytic f z).restrictScalars).contDiffAt
  have s : ContDiff ℝ ∞ (numer f) := by
    apply ContDiff.sum
    intro i _
    have c : ContDiff ℝ ∞ (fun x : HSpace n => col x i) := contDiff_pi.mpr fun j => entry_regular n j i
    exact (d.comp c).norm_sq ℝ
  exact s.div (denom_regular m n) (fun x => (denom_pos m x).ne')
lemma magnitude_smul (c : ℂ) (z : Fin (n+1) → ℂ) :
    magnitude (c • z) = ‖c‖^2 * magnitude z := by
  simp [magnitude,Finset.mul_sum,mul_pow]
lemma trace_proj (nz : z ≠ 0) : (∑ j, projPt z (j,j)) = 1 := by
  simp only [projPt,← Finset.sum_div]
  exact div_self (projPt_denom_ne_zero nz)
lemma col_proj (z : Fin (n+1) → ℂ) (j : Fin (n+1)) :
    col (projPt z) j = (star (z j) / (∑ i, z i * star (z i))) • z := by
  funext i
  simp only [col,projPt,Pi.smul_apply,smul_eq_mul]
  ring
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
open OMA.S_wp_hodge_conjecture BertiniGeometry
open RouteEight.TaylorRead
open MvPolynomial (eval)
variable {n d j m : ℕ} {X Y : Set (HSpace n)}
    {f : MvPolynomial (Fin (n+1)) ℂ} {z : Fin (n+1) → ℂ}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    {x : HSpace n} {u : HChartSpace d}
lemma section_proj (hom : f.IsHomogeneous m) (nz : z ≠ 0) :
    sectionSq m f (projPt z) = ‖eval z f‖^2 / magnitude z ^ m := by
  have h : 0 < magnitude z := projPt_denom_pos nz
  apply (div_eq_div_iff (denom_pos m _).ne' (pow_ne_zero m h.ne')).mpr
  rw [denom,trace_proj nz,sub_self,norm_zero,zero_pow (by norm_num),add_zero,numer,
    Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [col_proj,eval_smul hom,magnitude_smul,norm_mul,norm_pow,mul_pow,mul_pow,pow_right_comm]
  ring
lemma section_vanishes (hom : f.IsHomogeneous m) (nz : z ≠ 0) :
    sectionSq m f (projPt z) = 0 ↔ eval z f = 0 := by
  have h : 0 < magnitude z := projPt_denom_pos nz
  rw [section_proj hom nz,div_eq_zero_iff]
  simp [pow_ne_zero m h.ne']
abbrev word (n m : ℕ) := Fin m → Fin (n+1)
abbrev coordinates (n m : ℕ) := EuclideanSpace ℂ (word n m)
def liftWord (m : ℕ) (f : MvPolynomial (Fin (n+1)) ℂ) (z : Fin (n+1) → ℂ) :
    coordinates n m :=
  WithLp.toLp 2 (fun a : word n m => (∏ i, z (a i)) / eval z f)
lemma magnitude_power (m : ℕ) (z : Fin (n+1) → ℂ) :
    (∑ a : word n m, ∏ i, ‖z (a i)‖^2) = magnitude z ^ m := by
  have e : (∏ _i : Fin m, ∑ j, ‖z j‖ ^ 2) = ∑ a : word n m, ∏ i, ‖z (a i)‖^2 :=
    Fintype.prod_sum (κ:=fun _ : Fin m => Fin (n+1)) (fun _ j => ‖z j‖^2)
  rw [← e,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl
lemma liftWord_norm (hom : f.IsHomogeneous m) (nz : z ≠ 0) :
    (sectionSq m f (projPt z))⁻¹ = ‖liftWord m f z‖^2 := by
  rw [section_proj hom nz,inv_div,EuclideanSpace.norm_sq_eq]
  change magnitude z ^ m / ‖eval z f‖^2 =
    ∑ a : word n m, ‖(∏ i, z (a i)) / eval z f‖^2
  simp only [norm_div,norm_prod,div_pow,← Finset.prod_pow,← Finset.sum_div,magnitude_power]
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
open OMA.S_wp_hodge_conjecture BertiniGeometry
open RouteEight.TaylorRead
open MvPolynomial (eval)
variable {n d j m : ℕ} {X Y : Set (HSpace n)}
    {f : MvPolynomial (Fin (n+1)) ℂ} {z : Fin (n+1) → ℂ}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    {x : HSpace n} {u : HChartSpace d}
variable {W : Set (EuclSpace n)}
theorem projective_tube (sm : SmoothProj n d X) (op : IsOpen W)
    (sub : toEucl n '' X ⊆ W) :
    ∃ P r, Tubular (toEucl n '' X) W P r := by
  let e := toEucl n
  have ck := isCompact_of_projAlg sm.1
  obtain ⟨p,h⟩ := minimizes.exists e ck sm.2.1.nonempty
  let P := fun y => e (p (e.symm y))
  have ng : nearest (e '' X) P := by
    intro x
    refine ⟨mem_image_of_mem e (h _).1,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    have t := (h (e.symm x)).2 z hz
    rw [e.apply_symm_apply] at t
    exact t
  let O := {x | localFactor X d p x}
  have oo : IsOpen O := localFactor.openness X d p
  have inc : e '' X ⊆ W ∩ e.symm ⁻¹' O := by
    refine subset_inter sub ?_
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_preimage,e.symm_apply_apply]
    exact h.localFactor sm hx
  obtain ⟨r,pr,good⟩ := (ck.image e.continuous).exists_thickening_subset_open
    (op.inter (oo.preimage e.symm.continuous)) inc
  have map (x : EuclSpace n) (hx : ‖x-P x‖ < r) : x ∈ W ∩ e.symm ⁻¹' O :=
    good (mem_thickening_iff.mpr ⟨P x,(ng x).1,by rwa [dist_eq_norm]⟩)
  refine ⟨P,r,ck.image e.continuous,ng,pr,fun _ hx => (map _ hx).1,?_⟩
  intro x hx
  have atx : localFactor X d p (e.symm x) := (map x hx).2
  exact e.contDiff.contDiffAt.comp x (atx.analytic.contDiffAt.comp x
    e.symm.contDiff.contDiffAt)
lemma projective_dim (sm : SmoothProj n d X) : d ≤ finrank ℝ (EuclSpace n) := by
  obtain ⟨x,hx⟩ := sm.2.1.nonempty
  obtain ⟨U,V,g,_,_,_,xv,im,_,_,inj⟩ := sm.2.2 x hx
  obtain ⟨u,hu,_⟩ := (show x ∈ (fun v => projPt (g v)) '' U by rw [im]; exact ⟨hx,xv⟩)
  let A := (fderiv ℝ (fun t => projPt (g t)) u).toLinearMap
  have le := LinearMap.finrank_le_finrank_of_injective (f:=A) (inj u hu)
  have eq : finrank ℝ (HChartSpace d) = 2*d := by
    simp [HChartSpace,finrank_pi_fintype,mul_comm]
  rw [eq] at le
  exact (show d ≤ 2*d by omega).trans (le.trans_eq (toEucl n).toLinearEquiv.finrank_eq)
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
open OMA.S_wp_hodge_conjecture BertiniGeometry
open RouteEight.TaylorRead
open MvPolynomial (eval)
variable {n d j m : ℕ} {X Y : Set (HSpace n)}
    {f : MvPolynomial (Fin (n+1)) ℂ} {z : Fin (n+1) → ℂ}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    {x : HSpace n} {u : HChartSpace d}
lemma prod_analytic (a : word n m) (z : Fin (n+1) → ℂ) (s : Finset (Fin m)) :
    AnalyticAt ℂ (fun v => ∏ i ∈ s, v (a i)) z := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact analyticAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin (n+1) => ℂ) (a i)).analyticAt z).mul ih
lemma words_analytic (nz : eval z f ≠ 0) (m : ℕ) :
    AnalyticAt ℂ (liftWord m f) z := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : word n m => ℂ)
  let H := fun v : Fin (n+1) → ℂ => fun a : word n m => (∏ i, v (a i)) / eval v f
  have ah : AnalyticAt ℂ H z := by
    apply analyticAt_pi_iff.mpr
    intro a
    change AnalyticAt ℂ (fun v => (∏ i, v (a i)) / eval v f) z
    simp_rw [div_eq_mul_inv]
    exact (prod_analytic a z Finset.univ).mul ((eval_analytic f z).inv nz)
  exact (e.symm.analyticAt _).comp ah
def readCol (p : Fin (n+1)) (w : coordinates n (m+1)) : Fin (n+1) → ℂ :=
  fun i => w (Fin.cons i (fun _ => p))
lemma readCol_diff (p : Fin (n+1)) (w : coordinates n (m+1)) :
    DifferentiableAt ℝ (readCol p) w := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : word n (m+1) => ℂ)
  apply DifferentiableAt.restrictScalars ℝ (𝕜':=ℂ)
  apply differentiableAt_pi.mpr
  intro i
  exact (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : word n (m+1) => ℂ)
    (Fin.cons i (fun _ => p))).differentiableAt.comp w e.differentiableAt
lemma readCol_word (p : Fin (n+1)) (z : Fin (n+1) → ℂ) (m : ℕ)
    (f : MvPolynomial (Fin (n+1)) ℂ) :
    readCol p (liftWord (m+1) f z) = ((z p)^m / eval z f) • z := by
  funext i
  change (∏ l : Fin (m+1), z ((Fin.cons i (fun _ => p) : word n (m+1)) l)) / eval z f = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Pi.smul_apply,smul_eq_mul]
  ring
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
open OMA.S_wp_hodge_conjecture BertiniGeometry
open RouteEight.TaylorRead
open MvPolynomial (eval)
variable {n d j m : ℕ} {X Y : Set (HSpace n)}
    {f : MvPolynomial (Fin (n+1)) ℂ} {z : Fin (n+1) → ℂ}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    {x : HSpace n} {u : HChartSpace d}
def divisor (X : Set (HSpace n)) (f : MvPolynomial (Fin (n+1)) ℂ) :=
  {x ∈ X | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧ eval z f = 0}
lemma divisor_sub (X : Set (HSpace n)) (f : MvPolynomial (Fin (n+1)) ℂ) :
    divisor X f ⊆ X := fun _ h => h.1
lemma divisor_iff (alg : ProjAlg n X) (hom : f.IsHomogeneous m) :
    x ∈ divisor X f ↔ x ∈ X ∧ sectionSq m f x = 0 := by
  constructor
  · rintro ⟨hx,z,nz,rfl,eq⟩
    exact ⟨hx,(section_vanishes hom nz).mpr eq⟩
  rintro ⟨hx,zero⟩
  obtain ⟨E,_,he⟩ := alg
  obtain ⟨z,nz,rfl,_⟩ := (he x).mp hx
  exact ⟨hx,z,nz,rfl,(section_vanishes hom nz).mp zero⟩
lemma divisor_proj (alg : ProjAlg n X) (hom : f.IsHomogeneous m) (nz : z ≠ 0) :
    projPt z ∈ divisor X f ↔ projPt z ∈ X ∧ eval z f = 0 := by
  rw [divisor_iff alg hom,section_vanishes hom nz]
theorem divisor_alg (alg : ProjAlg n X) (hom : f.IsHomogeneous m) :
    ProjAlg n (divisor X f) := by
  obtain ⟨E,he,e⟩ := alg
  refine ⟨insert f E,?_,?_⟩
  · intro q hq
    rcases hq with rfl | hq
    · exact ⟨m,hom⟩
    exact he _ hq
  intro x
  constructor
  · intro hx
    obtain ⟨z,nz,rfl,h⟩ := (e x).mp hx.1
    have zero := ((divisor_proj ⟨E,he,e⟩ hom nz).mp hx).2
    refine ⟨z,nz,rfl,?_⟩
    rintro q (rfl|hq)
    · exact zero
    exact h q hq
  rintro ⟨z,nz,rfl,h⟩
  exact ⟨(e _).mpr ⟨z,nz,rfl,fun q hq => h q (mem_insert_of_mem _ hq)⟩,
    z,nz,rfl,h f (mem_insert _ _)⟩
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
open OMA.S_wp_hodge_conjecture BertiniGeometry
open RouteEight.TaylorRead
open MvPolynomial (eval)
variable {n d j m : ℕ} {X Y : Set (HSpace n)}
    {f : MvPolynomial (Fin (n+1)) ℂ} {z : Fin (n+1) → ℂ}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    {x : HSpace n} {u : HChartSpace d}
lemma readCol_ne {p : Fin (n+1)} (nz : eval z f ≠ 0) (live : z p ≠ 0) (m : ℕ) :
    readCol p (liftWord (m+1) f z) ≠ 0 := by
  rw [readCol_word]
  intro e
  have eq := congrFun e p
  rw [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at eq
  exact (mul_ne_zero (div_ne_zero (pow_ne_zero _ live) nz) live) eq
lemma readCol_proj {p : Fin (n+1)} (nz : eval z f ≠ 0) (live : z p ≠ 0) (m : ℕ) :
    projPt (readCol p (liftWord (m+1) f z)) = projPt z := by
  rw [readCol_word,projPt_smul (div_ne_zero (pow_ne_zero _ live) nz)]
theorem words_injective (hl : HolLiftInto X U g) (hu : u ∈ U)
    (inj : Function.Injective (fderiv ℝ (fun t => projPt (g t)) u))
    (nz : eval (g u) f ≠ 0) (m : ℕ) :
    Function.Injective (fderiv ℂ (liftWord (m+1) f ∘ g) u) := by
  obtain ⟨p,live⟩ : ∃ p, g u p ≠ 0 := by
    by_contra! a
    exact (hl.2.2 u hu).1 (funext a)
  let w := liftWord (m+1) f ∘ g
  let D := fun a : coordinates n (m+1) => projPt (readCol p a)
  have c := (hol_analytic hl.1 hl.2.1 u hu).continuousAt
  have ev : ∀ᶠ t in 𝓝 u, eval (g t) f ≠ 0 :=
    ((eval_analytic f (g u)).continuousAt.comp c).eventually_ne nz
  have pv : ∀ᶠ t in 𝓝 u, g t p ≠ 0 :=
    ((continuous_apply p).continuousAt.comp c).eventually_ne live
  have e : D ∘ w =ᶠ[𝓝 u] (fun t => projPt (g t)) := by
    filter_upwards [ev,pv] with t ht htp
    exact readCol_proj ht htp m
  have dd : DifferentiableAt ℝ D (w u) :=
    (projective_analytic (readCol_ne nz live m)).differentiableAt.comp
      (w u) (readCol_diff p (w u))
  have dw : DifferentiableAt ℂ w u :=
    ((words_analytic nz _).comp (hol_analytic hl.1 hl.2.1 u hu)).differentiableAt
  have de := e.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ dd (dw.restrictScalars ℝ),(dw.hasFDerivAt.restrictScalars ℝ).fderiv] at de
  intro v t eq
  apply inj
  rw [← de]
  exact congrArg (fderiv ℝ D (w u)) eq
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
open OMA.S_wp_hodge_conjecture BertiniGeometry
open RouteEight.TaylorRead
open MvPolynomial (eval)
variable {n d j m : ℕ} {X Y : Set (HSpace n)}
    {f : MvPolynomial (Fin (n+1)) ℂ} {z : Fin (n+1) → ℂ}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    {x : HSpace n} {u : HChartSpace d}
def liftedSq (m : ℕ) (f : MvPolynomial (Fin (n+1)) ℂ) :=
  sectionSq m f ∘ (toEucl n).symm
lemma lift_value (m : ℕ) (f : MvPolynomial (Fin (n+1)) ℂ) (x : HSpace n) :
    liftedSq m f (toEucl n x) = sectionSq m f x := by simp [liftedSq]
lemma lift_divisor (alg : ProjAlg n X) (hom : f.IsHomogeneous m) (v : EuclSpace n) :
    v ∈ toEucl n '' X ∧ liftedSq m f v = 0 ↔ v ∈ toEucl n '' divisor X f := by
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,zero⟩
    rw [lift_value] at zero
    exact ⟨x,(divisor_iff alg hom).mpr ⟨hx,zero⟩,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨mem_image_of_mem _ hx.1,(lift_value _ _ _).trans ((divisor_iff alg hom).mp hx).2⟩
theorem section_gain (sm : SmoothProj n d X) (hom : f.IsHomogeneous (m+1)) :
    tangent_gain (toEucl n '' X) (liftedSq (m+1) f) d := by
  rintro _ ⟨x,hx,rfl⟩ pos F L hF eq cr
  obtain ⟨U,V,g,_,hg,_,xv,im,_,_,inj⟩ := sm.2.2 x hx
  obtain ⟨u,hu,e⟩ := (show x ∈ (fun z => projPt (g z)) '' U by rw [im]; exact ⟨hx,xv⟩)
  change projPt (g u) = x at e
  subst x
  let γ := fun t => toEucl n (projPt (g t))
  let w := liftWord (m+1) f ∘ g
  have mem : ∀ᶠ t in 𝓝 u, γ t ∈ toEucl n '' X :=
    (hg.1.eventually_mem hu).mono fun _ ht => mem_image_of_mem _ (hg.2.2 _ ht).2
  have nz : eval (g u) f ≠ 0 := by
    intro zero
    exact pos.ne' ((lift_value _ _ _).trans ((section_vanishes hom (hg.2.2 u hu).1).mpr zero))
  have analytic : AnalyticAt ℂ w u := (words_analytic nz _).comp (hol_analytic hg.1 hg.2.1 u hu)
  have smooth : ContDiffAt ℝ ∞ γ u :=
    (toEucl n).contDiff.contDiffAt.comp u (chart_analytic hg u hu).contDiffAt
  have id : (fun t => (liftedSq (m+1) f (γ t))⁻¹) =ᶠ[𝓝 u] fun t => ‖w t‖^2 := by
    filter_upwards [hg.1.eventually_mem hu] with t ht
    unfold γ
    rw [lift_value]
    exact liftWord_norm hom (hg.2.2 _ ht).1
  have rank : 2*d ≤ finrank ℝ (HChartSpace d) := by
    simp [HChartSpace,finrank_pi_fintype,mul_comm]
  exact lifted_gain (γ:=γ) (b₀:=u) (w:=w) smooth mem analytic (words_injective hg hu (inj _ hu) nz _) id rank pos hF eq cr
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
open OMA.S_wp_hodge_conjecture BertiniGeometry
open RouteEight.TaylorRead
open MvPolynomial (eval)
variable {n d j m : ℕ} {X Y : Set (HSpace n)}
    {f : MvPolynomial (Fin (n+1)) ℂ} {z : Fin (n+1) → ℂ}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    {x : HSpace n} {u : HChartSpace d}
theorem section_squeeze (sm : SmoothProj n d X)
    (hom : f.IsHomogeneous m) (pm : 0 < m) (low : j < d) :
    squeezes X (divisor X f) j := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pm.ne'
  apply squeezes.change (toEucl n)
  apply squeezes_of_peaks low (projective_dim sm)
  intro U op sub
  obtain ⟨P,r,tube⟩ := projective_tube sm op sub
  have regular : ContDiff ℝ ∞ (liftedSq (a+1) f) :=
    (section_regular _ _).comp (toEucl n).symm.contDiff
  exact tube.make regular (fun x _ => section_nonneg _ _ _)
    (section_gain sm hom) (lift_divisor sm.1 hom)
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
open RouteEight.Nets
open scoped unitInterval
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y A U V : Set E} {x y : E}
omit [NormedSpace ℝ E] in
lemma thin_pair (h : Thin 1 U) (k : Thin 1 V) : Thin 1 (U ∪ V) := by
  let w : Bool → Set E := fun b => if b then U else V
  have p (b : Bool) : Thin 1 (w b) := by cases b <;> simp [w,h,k]
  apply (thin_union w p).mono
  rintro a (ha|ha)
  · exact mem_iUnion.mpr ⟨true,ha⟩
  · exact mem_iUnion.mpr ⟨false,ha⟩
lemma thin_join (conn : IsPreconnected X) (oa : IsOpen A) (xa : X ⊆ A)
    (hx : x ∈ X) (hy : y ∈ X) :
    ∃ C : Set E, IsCompact C ∧ Thin 1 C ∧ IsPreconnected C ∧ C ⊆ A ∧ x ∈ C ∧ y ∈ C := by
  let P := fun x y => ∃ C : Set E, IsCompact C ∧ Thin 1 C ∧ IsPreconnected C ∧
    C ⊆ A ∧ x ∈ C ∧ y ∈ C
  refine conn.induction₂ P ?_ ?_ ?_ hx hy
  · intro a ha
    obtain ⟨r,pr,sub⟩ := Metric.mem_nhds_iff.mp (oa.mem_nhds (xa ha))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a pr)] with b hb
    let f : ℝ → E := fun t => (1-t) • a + t • b
    have cf : ContDiff ℝ 1 f := by unfold f; fun_prop
    have th : Thin 1 (Icc (0:ℝ) 1) :=
      ((thin_space ℝ).mono (subset_univ _)).increase (by simp)
    refine ⟨f '' Icc 0 1,isCompact_Icc.image cf.continuous,
      th.smooth (𝕂:=ℝ) (fun _ _ => cf.contDiffAt),
      isPreconnected_Icc.image f cf.continuous.continuousOn,?_,
      ⟨0,left_mem_Icc.mpr zero_le_one,by simp [f]⟩,⟨1,right_mem_Icc.mpr zero_le_one,by simp [f]⟩⟩
    rintro _ ⟨t,ht,rfl⟩
    exact sub ((convex_ball a r) (mem_ball_self pr) hb (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t))
  · rintro a b c _ _ _ ⟨S,cs,ts,ps,sa,au,bs⟩ ⟨T,ct,tt,pt,ta,bt,ct'⟩
    exact ⟨S ∪ T,cs.union ct,thin_pair ts tt,ps.union b bs bt pt,union_subset sa ta,
      Or.inl au,Or.inr ct'⟩
  rintro a b _ _ ⟨C,w,p,q,i,ha,hb⟩
  exact ⟨C,w,p,q,i,hb,ha⟩
omit [NormedSpace ℝ E] in
lemma same_side (ou : IsOpen U) (ov : IsOpen V) (dis : Disjoint U V)
    (h : IsPreconnected A) (sub : A ⊆ U ∪ V) (hx : x ∈ A) (hy : y ∈ A) :
    x ∈ U ↔ y ∈ U := by
  rcases isPreconnected_iff_subset_of_disjoint.mp h U V ou ov sub
    (by rw [dis.inter_eq,inter_empty]) with s|s
  · exact iff_of_true (s hx) (s hy)
  exact iff_of_false (fun a => disjoint_left.mp dis a (s hx))
    (fun a => disjoint_left.mp dis a (s hy))
end
end RouteEight.Morse
namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module
open RouteEight.Nets
open scoped unitInterval
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y A U V : Set E} {x y : E}
theorem squeezes.connected (sq : squeezes X Y 1) (cx : IsConnected X) (sub : Y ⊆ X)
    (ck : IsCompact Y) : IsConnected Y := by
  constructor
  · obtain ⟨x,hx⟩ := cx.nonempty
    by_contra e
    have empty := Set.not_nonempty_iff_eq_empty.mp e
    obtain ⟨A,B,oa,_,xa,_,mv⟩ :=
      sq univ ∅ isOpen_univ isOpen_empty (subset_univ _) (by simp [empty])
    obtain ⟨C,ck,h,_,ca,xc,_⟩ := thin_join cx.isPreconnected oa xa hx hx
    obtain ⟨M,_,_,_,_,land⟩ := mv C ∅ ck ca h isCompact_empty (empty_subset _)
    exact land xc
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed ck.isClosed).mpr
  intro S T cs ct cover dis
  obtain ⟨U,V,ou,ov,su,tv,dv⟩ := normal_separation cs ct dis
  by_contra e
  rw [not_or] at e
  obtain ⟨x,hx,out⟩ := not_subset.mp e.1
  obtain ⟨y,hy,out'⟩ := not_subset.mp e.2
  have xv := tv ((cover hx).resolve_left out)
  have yu := su ((cover hy).resolve_right out')
  obtain ⟨A,B,oa,_,xa,yb,mv⟩ := sq univ (U ∪ V) isOpen_univ (ou.union ov)
    (subset_univ _) (cover.trans (union_subset_union su tv))
  obtain ⟨C,cc,tc,pc,ca,xc,yc⟩ := thin_join cx.isPreconnected oa xa (sub hx) (sub hy)
  obtain ⟨M,h,f,_,stay,land⟩ :=
    mv C Y cc ca tc ck yb
  have path (z) (hz : z ∈ Y) : z ∈ U ↔ M 1 z ∈ U := by
    let l : I → E := fun t => M t z
    have c : Continuous l := h.comp (continuous_id.prodMk continuous_const)
    apply same_side ou ov dv (isPreconnected_univ.image l c.continuousOn)
    · rintro _ ⟨t,_,rfl⟩
      exact stay t hz
    · exact ⟨0,mem_univ _,f z⟩
    · exact ⟨1,mem_univ _,rfl⟩
  have c : Continuous (M 1) := h.comp (continuous_const.prodMk continuous_id)
  have e' := same_side ou ov dv (pc.image (M 1) c.continuousOn)
    land.image_subset (mem_image_of_mem _ xc) (mem_image_of_mem _ yc)
  exact disjoint_left.mp dv ((path x hx).mpr (e'.mpr ((path y hy).mp yu))) xv
end
end RouteEight.Morse
namespace RouteEight.LevelSet
noncomputable section
open scoped Classical
open Set Filter Topology Module
open RouteEight.Nets (Thin thin_space local_lower)
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {x : E} {f : E → F} {S : Set E} {j : ℕ}
omit [FiniteDimensional ℝ E] in
theorem inverse (A : E →L[ℝ] F) (inj : Function.Injective A) :
    ∃ L : F →L[ℝ] E, ∀ v, L (A v) = v := by
  obtain ⟨B,inv⟩ := A.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr inj)
  exact ⟨B.toContinuousLinearMap,fun v => LinearMap.congr_fun inv v⟩
abbrev nullspace (A : E →L[ℝ] F) := A.toLinearMap.ker
omit [FiniteDimensional ℝ F] in
theorem augment (A : E →L[ℝ] F) :
    ∃ P : E →L[ℝ] nullspace A, Function.Injective (A.prod P) := by
  obtain ⟨P,inv⟩ := inverse (nullspace A).subtypeL Subtype.val_injective
  refine ⟨P,(injective_iff_map_eq_zero _).mpr ?_⟩
  intro v eq
  have z : v ∈ nullspace A := congrArg Prod.fst eq
  have pz : P v = 0 := congrArg Prod.snd eq
  have nz : (⟨v,z⟩ : nullspace A) = 0 := (inv ⟨v,z⟩).symm.trans pz
  exact congrArg Subtype.val nz
theorem local_level (diff : ContDiffAt ℝ 1 f x)
    (rank : finrank ℝ (nullspace (fderiv ℝ f x)) ≤ j) :
    ∃ V ∈ 𝓝 x, Thin j (V ∩ {y | f y = 0}) := by
  let A := fderiv ℝ f x
  obtain ⟨P,hP⟩ := augment A
  obtain ⟨L,inv⟩ := inverse (A.prod P) hP
  let g := fun y => L (f y,P y)
  have sm : ContDiffAt ℝ 1 g x := L.contDiff.contDiffAt.comp x
    (diff.prodMk P.contDiff.contDiffAt)
  have der : HasFDerivAt g (L.comp (A.prod P)) x :=
    L.hasFDerivAt.comp x ((diff.differentiableAt one_ne_zero).hasFDerivAt.prodMk P.hasFDerivAt)
  have inj : Function.Injective (fderiv ℝ g x) := by
    rw [der.fderiv]
    intro u v h
    exact (inv u).symm.trans (h.trans (inv v))
  obtain ⟨V,hV,c,pc,bd⟩ := local_lower sm inj
  let H : nullspace A → E := fun y => L (0,y)
  have t : Thin j (H '' univ) := ((thin_space _).increase rank).smooth (𝕂:=ℝ)
    (fun _ _ => L.contDiff.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_id))
  have y : Thin j (g '' (V ∩ {u | f u = 0})) := by
    apply t.mono
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨P u,mem_univ _,by simp [g,H,show f u = 0 from hu.2]⟩
  refine ⟨V,hV,?_⟩
  simpa only [image_id] using y.transport (g:=id) pc (fun u hu v hv => bd u hu.1 v hv.1)
end
end RouteEight.LevelSet
namespace RouteEight.Bertini
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Module Metric
open OMA.S_wp_hodge_conjecture
open RouteEight.TaylorRead
variable {n d k m : ℕ} {X : Set (HSpace n)}
    {U : Set (HChartSpace d)} {g : HChartSpace d → HChartSpace (n+1)}
    {u : HChartSpace d}
abbrev Row (m : ℕ) := HChartSpace m →L[ℂ] ℂ
lemma row_rank (m : ℕ) : finrank ℝ (Row m) = 2*m := by
  let e : (HChartSpace m →ₗ[ℂ] ℂ) ≃ₗ[ℂ] Row m := LinearMap.toContinuousLinearMap
  rw [← finrank_mul_finrank ℝ ℂ (Row m),Complex.finrank_real_complex,← e.finrank_eq]
  simp [HChartSpace]
lemma radial (z : HChartSpace (n+1)) (nz : z ≠ 0) (a : ℂ) :
    fderiv ℝ projPt z (a • z) = 0 := by
  let s : ℝ → ℂ := fun t => 1 + t • a
  have h : HasDerivAt s a 0 := by
    have h' := ((hasDerivAt_id (0:ℝ)).smul_const a).const_add 1
    rw [one_smul] at h'
    exact h'
  have e : s 0 = 1 := by simp [s]
  have dz : DifferentiableAt ℝ (projPt (n:=n)) (s 0 • z) := by
    rw [e,one_smul]
    exact (projective_analytic nz).differentiableAt
  have same : (fun _ : ℝ => projPt z) =ᶠ[𝓝 0] projPt ∘ (fun t => s t • z) := by
    filter_upwards [h.continuousAt.eventually_ne (e.trans_ne one_ne_zero)] with t ht
    exact (BertiniGeometry.projPt_smul ht z).symm
  have der := (dz.hasFDerivAt.comp_hasDerivAt (0:ℝ) (h.smul_const z)).congr_of_eventuallyEq same
  have t := der.unique (hasDerivAt_const _ _)
  rwa [e,one_smul] at t
def coneMap (g : HChartSpace d → HChartSpace (n+1)) (u : HChartSpace d) :
    ℂ × HChartSpace d →L[ℂ] HChartSpace (n+1) :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight (g u)).coprod (fderiv ℂ g u)
theorem cone_immersion (dg : DifferentiableAt ℂ g u) (nz : g u ≠ 0)
    (inj : Function.Injective (fderiv ℝ (projPt ∘ g) u)) :
    Function.Injective (coneMap g u) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,v⟩ eq
  change a • g u + fderiv ℂ g u v = 0 at eq
  have e := (((projective_analytic nz).differentiableAt.hasFDerivAt).comp u
    (dg.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [e] at inj
  have zero : v = 0 := by
    apply inj
    rw [map_zero]
    change fderiv ℝ projPt (g u) (fderiv ℂ g u v) = 0
    rw [eq_neg_of_add_eq_zero_right eq,map_neg,radial _ nz,neg_zero]
  subst v
  rw [map_zero,add_zero] at eq
  have az := (smul_eq_zero.mp eq).resolve_right nz
  rw [az]
  rfl
def jet (g : HChartSpace d → HChartSpace (n+1))
    (p : HChartSpace d × Row (n+1)) : ℂ × Row d :=
  (p.2 (g p.1),p.2.comp (fderiv ℂ g p.1))
lemma jet_regular (hg : HolLiftInto X U g) (hu : u ∈ U) (L : Row (n+1)) :
    ContDiffAt ℝ 1 (jet g) (u,L) := by
  have h := hol_analytic hg.1 hg.2.1 u hu
  have dh : ContDiffAt ℂ 1 g u := h.contDiffAt
  have dD : ContDiffAt ℂ 1 (fderiv ℂ g) u := h.fderiv.contDiffAt
  have a : ContDiffAt ℂ 1 (jet g) (u,L) :=
    (contDiffAt_snd.clm_apply (dh.comp (u,L) contDiffAt_fst)).prodMk
      (contDiffAt_snd.clm_comp (dD.comp (u,L) contDiffAt_fst))
  exact a.restrict_scalars ℝ
end
end RouteEight.Bertini
namespace RouteEight.Bertini
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Module Metric
open OMA.S_wp_hodge_conjecture
open RouteEight.TaylorRead
variable {n d k m : ℕ} {X : Set (HSpace n)}
    {U : Set (HChartSpace d)} {g : HChartSpace d → HChartSpace (n+1)}
    {u : HChartSpace d}
open RouteEight.Nets RouteEight.LevelSet
def vertical (g : HChartSpace d → HChartSpace (n+1)) (u : HChartSpace d) :
    Row (n+1) →L[ℂ] ℂ × Row d :=
  (ContinuousLinearMap.apply ℂ ℂ (g u)).prod
    ((ContinuousLinearMap.compL ℂ (HChartSpace d) (HChartSpace (n+1)) ℂ).flip (fderiv ℂ g u))
lemma jet_vertical (hg : HolLiftInto X U g) (hu : u ∈ U) (L P : Row (n+1)) :
    fderiv ℝ (jet g) (u,L) (0,P) = vertical g u P := by
  let f : Row (n+1) → HChartSpace d × Row (n+1) := fun v => (u,v)
  have df : HasFDerivAt f (ContinuousLinearMap.inr ℝ _ _) L :=
    (hasFDerivAt_const u L).prodMk (hasFDerivAt_id L)
  have d : HasFDerivAt (jet g ∘ f) ((vertical g u).restrictScalars ℝ) L :=
    (vertical g u).hasFDerivAt.restrictScalars ℝ
  have eq := (((jet_regular hg hu L).differentiableAt one_ne_zero).hasFDerivAt.comp L df).unique d
  exact DFunLike.congr_fun eq P
lemma jet_onto (hg : HolLiftInto X U g) (hu : u ∈ U)
    (inj : Function.Injective (fderiv ℝ (projPt ∘ g) u)) (L : Row (n+1)) :
    Function.Surjective (fderiv ℝ (jet g) (u,L)) := by
  have h := cone_immersion (hg.2.1.differentiableAt (hg.1.mem_nhds hu)) (hg.2.2 u hu).1 inj
  obtain ⟨B,e⟩ := (coneMap g u).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  rintro ⟨c,Q⟩
  let R := ((ContinuousLinearMap.id ℂ ℂ).smulRight c).coprod Q
  let P : Row (n+1) := R.comp B.toContinuousLinearMap
  have id (a : ℂ) (v : HChartSpace d) :
      P (a • g u + fderiv ℂ g u v) = a • c + Q v :=
    congrArg R (LinearMap.congr_fun e (a,v))
  refine ⟨(0,P),?_⟩
  rw [jet_vertical hg hu]
  apply Prod.ext
  · change P (g u) = c
    simpa using id 1 0
  apply ContinuousLinearMap.ext
  intro v
  change P (fderiv ℂ g u v) = Q v
  simpa using id 0 v
def criticalPairs (U : Set (HChartSpace d)) (g : HChartSpace d → HChartSpace (n+1)) :=
  {z : HChartSpace d × Row (n+1) | z.1 ∈ U ∧ jet g z = 0}
theorem critical_thin (hg : HolLiftInto X U g)
    (inj : ∀ u ∈ U, Function.Injective (fderiv ℝ (projPt ∘ g) u)) :
    Thin (2*n) (Prod.snd '' criticalPairs U g) := by
  have h : Thin (2*n) (criticalPairs U g) := by
    apply thin_local
    rintro ⟨u,L⟩ ⟨hu,eq⟩
    have D := (fderiv ℝ (jet g) (u,L)).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (jet_onto hg hu (inj u hu) L),finrank_top,
      finrank_prod,finrank_prod,Complex.finrank_real_complex,row_rank,row_rank] at D
    have e : finrank ℝ (HChartSpace d) = 2*d := by
      simp [HChartSpace,finrank_pi_fintype,mul_comm]
    rw [e] at D
    have le : finrank ℝ (nullspace (fderiv ℝ (jet g) (u,L))) ≤ 2*n := by
      unfold nullspace
      omega
    obtain ⟨V,hV,t⟩ := local_level (jet_regular hg hu L) le
    exact ⟨V,hV,t.mono fun z hz => ⟨hz.2,hz.1.2⟩⟩
  exact h.smooth (𝕂:=ℝ) (fun _ _ => contDiffAt_snd)
end
end RouteEight.Bertini
namespace RouteEight.Bertini
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Module Metric
open OMA.S_wp_hodge_conjecture
open RouteEight.TaylorRead
variable {n d k m : ℕ} {X : Set (HSpace n)}
    {U : Set (HChartSpace d)} {g : HChartSpace d → HChartSpace (n+1)}
    {u : HChartSpace d}
open RouteEight.Nets
open BertiniGeometry (isCompact_of_projAlg)
def transverse (X : Set (HSpace n)) (d : ℕ) (L : Row (n+1)) : Prop :=
  ∀ x ∈ X, ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → HChartSpace (n+1)) (h : HSpace n → HChartSpace d),
    HolLiftInto X U g ∧ IsOpen V ∧ x ∈ V ∧ (projPt ∘ g) '' U = X ∩ V ∧
    ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
    (∀ u ∈ U, Function.Injective (fderiv ℝ (projPt ∘ g) u)) ∧
    (∀ u ∈ U, L (g u) = 0 → L.comp (fderiv ℂ g u) ≠ 0)
theorem good_row (sm : SmoothProj n d X) : ∃ L : Row (n+1), transverse X d L := by
  choose U V g h hol op mem im cont inv inj using fun x : X => sm.2.2 x x.property
  have cov : X ⊆ ⋃ i, V i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩
  obtain ⟨T,t⟩ := (isCompact_of_projAlg sm.1).elim_finite_subcover V op cov
  let bad : T → Set (Row (n+1)) := fun i => Prod.snd '' criticalPairs (U i.val) (g i.val)
  have thin : Thin (2*n) (⋃ i, bad i) :=
    thin_union bad (fun i => critical_thin (hol _) (inj _))
  have dense := dense_compl_of_dimH_lt_finrank
    (thin.dim.trans_lt (Nat.cast_lt.mpr (show 2*n < finrank ℝ (Row (n+1)) by
      rw [row_rank]
      omega)))
  obtain ⟨L,off⟩ := dense.nonempty
  refine ⟨L,?_⟩
  intro x hx
  obtain ⟨i,hi,xi⟩ := mem_iUnion₂.mp (t hx)
  refine ⟨U i,V i,g i,h i,hol i,op i,xi,im i,cont i,inv i,inj i,?_⟩
  intro u hu vanish zero
  exact off (mem_iUnion.mpr ⟨⟨i,hi⟩,(u,L),⟨hu,Prod.ext vanish zero⟩,rfl⟩)
def coefficients {r : ℕ} (L : Row r) (i : Fin r) := L (Pi.single i 1)
lemma coefficients_eval {r : ℕ} (L : Row r) (z : HChartSpace r) :
    (∑ i, coefficients L i * z i) = L z := by
  have e : ∑ i, z i • (Pi.single i 1 : HChartSpace r) = z := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ h
      simp [Pi.single_eq_of_ne (Ne.symm h)]
    exact fun h => (h (Finset.mem_univ _)).elim
  calc
    _ = L (∑ i, z i • (Pi.single i 1 : HChartSpace r)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,smul_eq_mul,mul_comm]
      rfl
    _ = _ := congrArg L e
end
end RouteEight.Bertini
namespace RouteEight.Bertini
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Module Metric
open OMA.S_wp_hodge_conjecture
open RouteEight.TaylorRead
variable {d : ℕ} {f : HChartSpace (d+1) → ℂ} {u : HChartSpace (d+1)}
    {U : Set (HChartSpace (d+1))}
lemma complete_coordinate {A : Row (d+1)} (nz : A ≠ 0) :
    ∃ (P : HChartSpace (d+1) →L[ℂ] HChartSpace d)
      (e : HChartSpace (d+1) ≃L[ℂ] ℂ × HChartSpace d),
      (e : HChartSpace (d+1) →L[ℂ] ℂ × HChartSpace d) = A.prod P := by
  let K := A.toLinearMap.ker
  have surj : Function.Surjective A.toLinearMap := by
    obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp nz
    change A v ≠ 0 at hv
    intro z
    refine ⟨(z / A v) • v,?_⟩
    change A _ = _
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]
  have dim : finrank ℂ K = finrank ℂ (HChartSpace d) := by
    have h := A.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_self] at h
    simp only [HChartSpace,finrank_fin_fun] at h ⊢
    unfold K
    omega
  let B : K ≃L[ℂ] HChartSpace d := ContinuousLinearEquiv.ofFinrankEq dim
  obtain ⟨D,hD⟩ := K.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let P := (B : K →L[ℂ] HChartSpace d).comp D.toContinuousLinearMap
  have inj : Function.Injective (A.prod P).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have z : v ∈ K := congrArg Prod.fst hv
    have p : P v = 0 := congrArg Prod.snd hv
    have eq : D v = ⟨v,z⟩ := LinearMap.congr_fun hD ⟨v,z⟩
    change B (D v) = 0 at p
    rw [eq] at p
    exact congrArg Subtype.val (B.injective (p.trans (map_zero B).symm))
  have same : finrank ℂ (HChartSpace (d+1)) = finrank ℂ (ℂ × HChartSpace d) := by
    rw [finrank_prod,finrank_self]
    simp [HChartSpace,add_comm]
  exact ⟨P,((A.prod P).toLinearMap.linearEquivOfInjective inj same).toContinuousLinearEquiv,rfl⟩
theorem implicit_patch (ou : IsOpen U) (hu : u ∈ U)
    (hf : ContDiffAt ℂ 1 f u) (nz : fderiv ℂ f u ≠ 0) :
    ∃ (P : HChartSpace (d+1) →L[ℂ] HChartSpace d)
      (a : HChartSpace d → HChartSpace (d+1)) (W : Set (HChartSpace (d+1)))
      (T : Set (HChartSpace d)), IsOpen W ∧ W ⊆ U ∧ u ∈ W ∧ IsOpen T ∧
      DifferentiableOn ℂ a T ∧ (∀ v ∈ T, P (a v) = v) ∧
      a '' T = {x ∈ W | f x = 0} := by
  obtain ⟨P,e,id⟩ := complete_coordinate nz
  let F := fun x => (f x,P x)
  have cf : ContDiffAt ℂ 1 F u := hf.prodMk P.contDiff.contDiffAt
  have df : HasFDerivAt F (e : HChartSpace (d+1) →L[ℂ] ℂ × HChartSpace d) u := by
    rw [id]
    exact (hf.differentiableAt one_ne_zero).hasFDerivAt.prodMk P.hasFDerivAt
  let H := cf.toOpenPartialHomeomorph F df one_ne_zero
  have hs : u ∈ H.source := cf.mem_toOpenPartialHomeomorph_source df one_ne_zero
  have ht : F u ∈ H.target := cf.image_mem_toOpenPartialHomeomorph_target df one_ne_zero
  have dh : ContDiffAt ℂ 1 H.symm (F u) := cf.to_localInverse df one_ne_zero
  have back : H.symm (F u) = u := H.left_inv hs
  obtain ⟨B,sub,ob,fb⟩ := _root_.mem_nhds_iff.mp
    (show {y | y ∈ H.target ∧ H.symm y ∈ U ∧ ContDiffAt ℂ 1 H.symm y} ∈ 𝓝 (F u) from
      by
        filter_upwards [H.open_target.mem_nhds ht,
          dh.continuousAt.preimage_mem_nhds (ou.mem_nhds (show H.symm (F u) ∈ U by rwa [back])),
          dh.eventually (by simp)] with y hy hy' dy
        exact ⟨hy,hy',dy⟩)
  let W := (H.source ∩ H ⁻¹' B) ∩ U
  let i : HChartSpace d → ℂ × HChartSpace d := fun v => (0,v)
  let T := i ⁻¹' B
  let a := H.symm ∘ i
  have ow : IsOpen W :=
    (H.continuousOn.isOpen_inter_preimage H.open_source ob).inter ou
  have pair (v) (hv : v ∈ T) : F (a v) = i v := H.right_inv (sub hv).1
  refine ⟨P,a,W,T,ow,inter_subset_right,⟨⟨hs,fb⟩,hu⟩,
    ob.preimage (continuous_const.prodMk continuous_id),?_,fun v hv => congrArg Prod.snd (pair v hv),?_⟩
  · intro v hv
    exact (((sub hv).2.2.differentiableAt one_ne_zero).comp v
      (show DifferentiableAt ℂ i v by unfold i; fun_prop)).differentiableWithinAt
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    have p := pair v hv
    refine ⟨⟨⟨H.map_target (sub hv).1,?_⟩,(sub hv).2.1⟩,congrArg Prod.fst p⟩
    change F (a v) ∈ B
    rw [p]
    exact hv
  rintro ⟨⟨⟨sx,hx⟩,_⟩,ex⟩
  have q : i (P x) = F x := Prod.ext ex.symm rfl
  refine ⟨P x,?_,?_⟩
  · change i (P x) ∈ B
    rw [q]
    exact hx
  change H.symm (i (P x)) = x
  rw [q]
  exact H.left_inv sx
end
end RouteEight.Bertini
namespace RouteEight.Bertini
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Module Metric
open OMA.S_wp_hodge_conjecture
open RouteEight.TaylorRead
variable {n d k m : ℕ} {X : Set (HSpace n)}
    {U : Set (HChartSpace d)} {g : HChartSpace d → HChartSpace (n+1)}
    {u : HChartSpace d}
open MvPolynomial (eval IsHomogeneous isHomogeneous_C isHomogeneous_X)
open RouteEight.Morse
open BertiniGeometry (isCompact_of_projAlg)
def equation (L : Row (n+1)) : MvPolynomial (Fin (n+1)) ℂ :=
  ∑ i, MvPolynomial.C (coefficients L i) * MvPolynomial.X i
lemma eq_hom (L : Row (n+1)) : (equation L).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ 1 (fun i _ => ?_)
  exact (isHomogeneous_C _ _).mul (isHomogeneous_X ℂ _)
lemma eq_eval (L : Row (n+1)) (z : HChartSpace (n+1)) : eval z (equation L) = L z := by
  simp only [equation,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,coefficients_eval]
def cut (X : Set (HSpace n)) (L : Row (n+1)) := divisor X (equation L)
lemma cut_sub (X : Set (HSpace n)) (L : Row (n+1)) : cut X L ⊆ X := divisor_sub _ _
lemma cut_alg (h : ProjAlg n X) (L : Row (n+1)) : ProjAlg n (cut X L) :=
  divisor_alg h (eq_hom L)
lemma cut_pt (h : ProjAlg n X) (L : Row (n+1)) {z : HChartSpace (n+1)} (nz : z ≠ 0) :
    projPt z ∈ cut X L ↔ projPt z ∈ X ∧ L z = 0 := by
  rw [cut,divisor_proj h (eq_hom L) nz,eq_eval]
lemma cut_eq (X : Set (HSpace n)) (L : Row (n+1)) :
    cut X L = {x ∈ X | ∃ z : HChartSpace (n+1), z ≠ 0 ∧ projPt z = x ∧
      (∑ i, coefficients L i * z i) = 0} := by
  simp only [cut,divisor,eq_eval,coefficients_eval]
theorem cut_connected (sm : SmoothProj n d X) (hi : 1 < d) (L : Row (n+1)) :
    IsConnected (cut X L) :=
  (section_squeeze sm (eq_hom L) one_pos hi).connected sm.2.1
    (cut_sub X L) (isCompact_of_projAlg (cut_alg sm.1 L))
end
end RouteEight.Bertini
namespace RouteEight.Bertini
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Module Metric
open OMA.S_wp_hodge_conjecture
open RouteEight.TaylorRead
variable {n d k m : ℕ} {X : Set (HSpace n)}
    {U : Set (HChartSpace d)} {g : HChartSpace d → HChartSpace (n+1)}
    {u : HChartSpace d}
lemma slice_rank {T : Set (HChartSpace k)} {a : HChartSpace k → HChartSpace d}
    (P : HChartSpace d →L[ℂ] HChartSpace k) (op : IsOpen T) (da : DifferentiableOn ℂ a T)
    (e : ∀ v ∈ T, P (a v) = v) {v} (hv : v ∈ T) :
    Function.Injective (fderiv ℝ a v) := by
  have d := (da.differentiableAt (op.mem_nhds hv)).restrictScalars ℝ
  have same : id =ᶠ[𝓝 v] P ∘ a :=
    (op.eventually_mem hv).mono fun _ hw => (e _ hw).symm
  have left := ((((P.restrictScalars ℝ).hasFDerivAt).comp v d.hasFDerivAt).congr_of_eventuallyEq
    same).unique (hasFDerivAt_id v)
  have inv (x) : P (fderiv ℝ a v x) = x := DFunLike.congr_fun left x
  exact Function.LeftInverse.injective (g:=P) inv
set_option maxHeartbeats 1200000 in
theorem smooth_cut (sm : SmoothProj n (d+1) X) (pos : 0 < d)
    {L : Row (n+1)} (good : transverse X (d+1) L) :
    SmoothProj n d (cut X L) := by
  refine ⟨cut_alg sm.1 L,cut_connected sm (by omega) L,?_⟩
  intro x hx
  obtain ⟨U,V,g,h,hol,op,xv,im,c,inv,inj,reg⟩ := good x (cut_sub X L hx)
  obtain ⟨u,hu,ex⟩ := (show x ∈ (projPt ∘ g) '' U by rw [im]; exact ⟨hx.1,xv⟩)
  change projPt (g u) = x at ex
  have z : L (g u) = 0 := ((cut_pt sm.1 L (hol.2.2 u hu).1).mp (ex.symm ▸ hx)).2
  have dg := hol_analytic hol.1 hol.2.1 u hu
  have a1 : ContDiffAt ℂ 1 (L ∘ g) u := L.contDiff.contDiffAt.comp u dg.contDiffAt
  have nz : fderiv ℂ (L ∘ g) u ≠ 0 := by
    rw [(L.hasFDerivAt.comp u dg.differentiableAt.hasFDerivAt).fderiv]
    exact reg u hu z
  obtain ⟨P,a,W,T,ow,wu,uw,ot,da,ea,img⟩ := implicit_patch hol.1 hu a1 nz
  obtain ⟨O,oo,vo⟩ := continuousOn_iff'.mp c W ow
  have inc (v) (hv : v ∈ T) : a v ∈ W ∧ L (g (a v)) = 0 := by
    have h := mem_image_of_mem a hv
    rwa [img] at h
  have map (v) (hv : v ∈ T) : a v ∈ U := wu (inc v hv).1
  have hit (v) (hv : v ∈ T) : projPt (g (a v)) ∈ cut X L :=
    (cut_pt sm.1 L (hol.2.2 _ (map v hv)).1).mpr
      ⟨(hol.2.2 _ (map v hv)).2,(inc v hv).2⟩
  have range (v) (hv : v ∈ U) : projPt (g v) ∈ X ∩ V :=
    im ▸ mem_image_of_mem (projPt ∘ g) hv
  have visible (v) (hv : v ∈ W) : projPt (g v) ∈ O := by
    have h' : projPt (g v) ∈ h ⁻¹' W ∩ (X ∩ V) :=
      ⟨show h (projPt (g v)) ∈ W by rw [inv _ (wu hv)]; exact hv,range _ (wu hv)⟩
    rw [vo] at h'
    exact h'.1
  refine ⟨T,V ∩ O,g ∘ a,P ∘ h,
    ⟨ot,hol.2.1.comp da (fun _ hv => map _ hv),
      fun v hv => ⟨(hol.2.2 _ (map v hv)).1,hit v hv⟩⟩,
    op.inter oo,⟨xv,ex ▸ visible u uw⟩,?_,?_,?_,?_⟩
  · ext y
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hit v hv,(range _ (map v hv)).2,visible _ (inc v hv).1⟩
    rintro ⟨hy,yv,yo⟩
    have hxy : y ∈ X ∩ V := ⟨hy.1,yv⟩
    have hw : h y ∈ W :=
      (show y ∈ h ⁻¹' W ∩ (X ∩ V) by rw [vo]; exact ⟨yo,hxy⟩).1
    have ey : projPt (g (h y)) = y := by
      obtain ⟨w,hw,wye⟩ := (show y ∈ (projPt ∘ g) '' U from im.symm ▸ hxy)
      change projPt (g w) = y at wye
      rw [← wye,inv _ hw]
    have yz := ((cut_pt sm.1 L (hol.2.2 _ (wu hw)).1).mp (ey.symm ▸ hy)).2
    obtain ⟨v,hv,av⟩ := (show h y ∈ a '' T by rw [img]; exact ⟨hw,yz⟩)
    refine ⟨v,hv,?_⟩
    change projPt (g (a v)) = y
    rw [av,ey]
  · exact P.continuous.comp_continuousOn (c.mono fun _ h => ⟨h.1.1,h.2.1⟩)
  · intro v hv
    change P (h (projPt (g (a v)))) = v
    rw [inv _ (map v hv),ea _ hv]
  intro v hv
  change Function.Injective (fderiv ℝ ((projPt ∘ g) ∘ a) v)
  have df : DifferentiableAt ℝ (projPt ∘ g) (a v) :=
    (chart_analytic hol _ (map v hv)).differentiableAt
  rw [fderiv_comp _ df ((da.differentiableAt (ot.mem_nhds hv)).restrictScalars ℝ)]
  exact (inj _ (map v hv)).comp (slice_rank P ot da ea hv)
theorem one_cut (sm : SmoothProj n (d+1) X) (pos : 0 < d) :
    ∃ L : Row (n+1), SmoothProj n d (cut X L) := by
  obtain ⟨L,t⟩ := good_row sm
  exact ⟨L,smooth_cut sm pos t⟩
end
end RouteEight.Bertini
end

-- Sard
section
noncomputable section
namespace SharpPencil
open RouteEight.Bertini RouteEight.LevelSet Set Filter MeasureTheory Module
open scoped Topology
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G]
theorem regularValues (f : G → G) : ∀ᵐ a ∂(Measure.addHaar : Measure G),
    ∀ x, ContDiffAt ℝ 1 f x → f x = a →
      ∀ᶠ y in 𝓝 x, f y = a → y = x := by
  let s := {x | ContDiffAt ℝ 1 f x ∧ (fderiv ℝ f x).det = 0}
  have h : (Measure.addHaar : Measure G) (f '' s) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _ (f' := fderiv ℝ f)
      (fun _ hx => (hx.1.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      (fun _ hx => hx.2)
  filter_upwards [ae_iff.mpr (show (Measure.addHaar : Measure G)
    {a | ¬ a ∉ f '' s} = 0 by simpa only [not_not,Set.setOf_mem_eq] using h)] with a ha
  intro x dx eq
  have nz : (fderiv ℝ f x).det ≠ 0 := fun z => ha ⟨x,⟨dx,z⟩,eq⟩
  let e := (LinearMap.equivOfDetNeZero (fderiv ℝ f x).toLinearMap nz).toContinuousLinearEquiv
  have der : HasFDerivAt f (e : G →L[ℝ] G) x := (dx.differentiableAt one_ne_zero).hasFDerivAt
  let H := dx.toOpenPartialHomeomorph f der one_ne_zero
  have hx : x ∈ H.source := dx.mem_toOpenPartialHomeomorph_source der one_ne_zero
  filter_upwards [H.open_source.mem_nhds hx] with y hy
  exact fun ey => H.injOn hy hx (ey.trans eq.symm)
theorem patch {f : E → F} {p : E → G} {x : E}
    (df : ContDiffAt ℝ 1 f x) (surj : Function.Surjective (fderiv ℝ f x))
    (dim : finrank ℝ E = finrank ℝ F + finrank ℝ G) :
    ∃ V ∈ 𝓝 x, ∀ᵐ a ∂(Measure.addHaar : Measure G),
      ∀ y ∈ V, ContDiffAt ℝ 1 p y → f y = 0 → p y = a →
      ∀ᶠ z in 𝓝 y, f z = 0 → p z = a → z = y := by
  let D := fderiv ℝ f x
  let K := nullspace D
  have rk := D.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top] at rk
  have same : finrank ℝ K = finrank ℝ G := by
    change finrank ℝ (LinearMap.ker D.toLinearMap) = _
    omega
  let e : K ≃L[ℝ] G := ContinuousLinearEquiv.ofFinrankEq same
  obtain ⟨P,hP⟩ := augment D
  let R := (e : K →L[ℝ] G).comp P
  have inj : Function.Injective (D.prod R).toLinearMap := by
    intro u v h
    exact hP (Prod.ext (congrArg (fun z : F × G => z.1) h) (e.injective (congrArg Prod.snd h)))
  let A := ((D.prod R).toLinearMap.linearEquivOfInjective inj
    (by rw [finrank_prod]; exact dim)).toContinuousLinearEquiv
  let Φ := fun z => (f z,R z)
  have sm : ContDiffAt ℝ 1 Φ x := df.prodMk R.contDiff.contDiffAt
  have der : HasFDerivAt Φ (A : E →L[ℝ] F × G) x :=
    (df.differentiableAt one_ne_zero).hasFDerivAt.prodMk R.hasFDerivAt
  let H := sm.toOpenPartialHomeomorph Φ der one_ne_zero
  have hx : x ∈ H.source := sm.mem_toOpenPartialHomeomorph_source der one_ne_zero
  have dh : ContDiffAt ℝ 1 H.symm (Φ x) := sm.to_localInverse der one_ne_zero
  let Q : G → E := fun u => H.symm (0,u)
  refine ⟨{y | y ∈ H.source ∧ ContDiffAt ℝ 1 H.symm (Φ y)},
    inter_mem (H.open_source.mem_nhds hx)
      (sm.continuousAt.preimage_mem_nhds (dh.eventually (by simp))),?_⟩
  filter_upwards [regularValues (p ∘ Q)] with a reg
  rintro y ⟨hy,dy⟩ py fy ay
  have rep (z) (hz : z ∈ H.source) (fz : f z = 0) : Q (R z) = z := by
    change H.symm (0,R z) = z
    rw [← fz]
    exact H.left_inv hz
  have dq : ContDiffAt ℝ 1 Q (R y) := by
    change ContDiffAt ℝ 1 H.symm (f y,R y) at dy
    rw [fy] at dy
    exact dy.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have dp : ContDiffAt ℝ 1 (p ∘ Q) (R y) :=
    (show ContDiffAt ℝ 1 p (Q (R y)) by rwa [rep y hy fy]).comp _ dq
  have near := reg (R y) dp (by rw [Function.comp_apply,rep y hy fy,ay])
  filter_upwards [H.open_source.mem_nhds hy,R.continuous.continuousAt.eventually near] with z hz un
  intro fz az
  have sameR := un (by rw [Function.comp_apply,rep z hz fz,az])
  exact (rep z hz fz).symm.trans ((congrArg Q sameR).trans (rep y hy fy))
theorem isolated {f : E → F} {p : E → G} {s : Set E}
    (df : ∀ x ∈ s, ContDiffAt ℝ 1 f x) (dp : ∀ x ∈ s, ContDiffAt ℝ 1 p x)
    (surj : ∀ x ∈ s, Function.Surjective (fderiv ℝ f x))
    (dim : finrank ℝ E = finrank ℝ F + finrank ℝ G) :
    ∀ᵐ a ∂(Measure.addHaar : Measure G), ∀ x ∈ s, f x = 0 → p x = a →
      ∀ᶠ y in 𝓝 x, f y = 0 → p y = a → y = x := by
  choose! V hv v using fun x hx => patch (p:=p) (df x hx) (surj x hx) dim
  obtain ⟨T,sub,ct,cov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s:=s) (f:=V) (fun x hx => mem_nhdsWithin_of_mem_nhds (hv x hx))
  filter_upwards [ae_ball_iff ct |>.mpr (fun i hi => v i (sub hi))] with a reg
  intro x hx
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (cov hx)
  exact reg i hi x h (dp x hx)
end SharpPencil
end
end

-- Jets
section
noncomputable section
namespace SharpPencil
open RouteEight.Bertini OMA.S_wp_hodge_conjecture Set Filter MeasureTheory Module
open scoped Topology
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → HChartSpace (n+1)}
  [MeasurableSpace (Row (n+1))] [BorelSpace (Row (n+1))]
theorem pencil_regular (hg : HolLiftInto X U g)
    (inj : ∀ u ∈ U, Function.Injective (fderiv ℝ (projPt ∘ g) u)) (B : Row (n+1)) :
    ∀ᵐ A ∂(Measure.addHaar : Measure (Row (n+1))),
    ∀ u ∈ U, ∀ t : ℂ, vertical g u A = t • vertical g u B →
      ∀ᶠ v in 𝓝 (u,t), vertical g v.1 A = v.2 • vertical g v.1 B → v = (u,t) := by
  let E := (HChartSpace d × Row (n+1)) × ℂ
  let f : E → ℂ × Row d := fun z => jet g z.1
  let p : E → Row (n+1) := fun z => z.1.2 + z.2 • B
  let s : Set E := {z | z.1.1 ∈ U}
  have df : ∀ x ∈ s, ContDiffAt ℝ 1 f x := by
    rintro ⟨⟨u,L⟩,t⟩ hu
    exact (jet_regular hg hu L).comp (f:=Prod.fst) ((u,L),t) contDiffAt_fst
  have dp : ∀ x ∈ s, ContDiffAt ℝ 1 p x := by
    intro x _
    exact (contDiffAt_fst.snd).add (contDiffAt_snd.smul contDiffAt_const)
  have sj : ∀ x ∈ s, Function.Surjective (fderiv ℝ f x) := by
    rintro ⟨⟨u,L⟩,t⟩ hu y
    obtain ⟨w,hw⟩ := jet_onto hg hu (inj u hu) L y
    refine ⟨(w,0),?_⟩
    let pr := ContinuousLinearMap.fst ℝ (HChartSpace d × Row (n+1)) ℂ
    have dd : HasFDerivAt f ((fderiv ℝ (jet g) (u,L)).comp pr) ((u,L),t) :=
      ((jet_regular hg hu L).differentiableAt one_ne_zero).hasFDerivAt.comp (f:=⇑pr) ((u,L),t) pr.hasFDerivAt
    rw [dd.fderiv]
    exact hw
  have dim : finrank ℝ E = finrank ℝ (ℂ × Row d) + finrank ℝ (Row (n+1)) := by
    simp only [E,finrank_prod,row_rank,Complex.finrank_real_complex]
    have h : finrank ℝ (HChartSpace d) = 2*d := by
      simp [HChartSpace,finrank_pi_fintype,mul_comm]
    rw [h]; omega
  filter_upwards [isolated df dp sj dim] with A reg
  let φ : HChartSpace d × ℂ → E := fun v => ((v.1,A - v.2 • B),v.2)
  have cont : Continuous φ :=
    (continuous_fst.prodMk (continuous_const.sub (continuous_snd.smul continuous_const))).prodMk
      continuous_snd
  have fst (v) (hv : vertical g v.1 A = v.2 • vertical g v.1 B) : f (φ v) = 0 := by
    change vertical g v.1 (A - v.2 • B) = 0
    rw [map_sub,map_smul,hv,sub_self]
  have snd (v) : p (φ v) = A := sub_add_cancel _ _
  intro u hu t ht
  have iso := reg (φ (u,t)) hu (fst _ ht) (snd _)
  filter_upwards [cont.continuousAt.eventually iso] with v hv
  intro eq
  have e := hv (fst _ eq) (snd _)
  exact congrArg (fun z : E => (z.1.1,z.2)) e
omit [MeasurableSpace (Row (n+1))] [BorelSpace (Row (n+1))] in
lemma no_line {A B : Row (n+1)} {u : HChartSpace d}
    (iso : ∀ t : ℂ, vertical g u A = t • vertical g u B →
      ∀ᶠ v in 𝓝 (u,t), vertical g v.1 A = v.2 • vertical g v.1 B → v = (u,t))
    (b : vertical g u B = 0) : vertical g u A ≠ 0 := by
  intro h
  have e : ∀ᶠ t : ℂ in 𝓝 0, t = 0 := by
    have cnt : Continuous (fun t : ℂ => (u,t)) := continuous_const.prodMk continuous_id
    filter_upwards [cnt.continuousAt.eventually (iso 0 (by rw [b,h]; ext <;> simp))] with t ht
    exact congrArg Prod.snd (ht (by change vertical g u A = t • vertical g u B; rw [b,h]; ext <;> simp))
  obtain ⟨t,ht,nt⟩ := ((e.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s:={(0:ℂ)}ᶜ) (a:=(0:ℂ)))).exists
  exact nt ht
omit [MeasurableSpace (Row (n+1))] [BorelSpace (Row (n+1))] in
lemma root_unique {A B : Row (n+1)} {u : HChartSpace d} (hg : HolLiftInto X U g)
    (hu : u ∈ U) (nb : vertical g u B ≠ 0)
    (iso : ∀ t : ℂ, vertical g u A = t • vertical g u B →
      ∀ᶠ v in 𝓝 (u,t), vertical g v.1 A = v.2 • vertical g v.1 B → v = (u,t)) :
    ∃ t : ℂ, ∀ᶠ v in 𝓝 u, ∀ r : ℂ, vertical g v A = r • vertical g v B → r = t := by
  obtain ⟨φ,_,val⟩ := exists_dual_vector ℂ (vertical g u B) (norm_ne_zero_iff.mpr nb)
  have nb' : φ (vertical g u B) ≠ 0 := by simpa [val] using nb
  let w (v : HChartSpace d) := φ (vertical g v A) / φ (vertical g v B)
  have c (L : Row (n+1)) : ContinuousAt (fun v => vertical g v L) u :=
    (jet_regular hg hu L).continuousAt.comp (f:=fun v => (v,L)) (continuousAt_id.prodMk_nhds
      continuousAt_const)
  have cw : ContinuousAt w u := (φ.continuous.continuousAt.comp (c A)).div
    (φ.continuous.continuousAt.comp (c B)) nb'
  have near : ∀ᶠ v in 𝓝 u, vertical g v A = w v • vertical g v B → w v = w u := by
    by_cases h : vertical g u A = w u • vertical g u B
    · filter_upwards [(continuousAt_id.prodMk_nhds cw).eventually (iso (w u) h)] with v hv
      exact fun e => congrArg Prod.snd (hv e)
    · have n := ((c A).sub (cw.smul (c B))).eventually_ne (sub_ne_zero.mpr h)
      filter_upwards [n] with v hv
      exact fun e => (hv (sub_eq_zero.mpr e)).elim
  refine ⟨w u,?_⟩
  filter_upwards [near,(φ.continuous.continuousAt.comp (c B)).eventually_ne nb'] with v hv nv
  intro r eq
  have ew : w v = r := by
    unfold w
    change φ (vertical g v B) ≠ 0 at nv
    rw [eq,map_smul,smul_eq_mul,mul_div_cancel_right₀ _ nv]
  exact ew.symm.trans (hv (by rw [ew,eq]))
end SharpPencil
end
end

-- Atlas
section
noncomputable section
namespace SharpPencil
open RouteEight.Bertini OMA.S_wp_hodge_conjecture Set Filter MeasureTheory Module
open scoped Topology
open BertiniGeometry (isCompact_of_projAlg)
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → HChartSpace (n+1)}
  {h : HSpace n → HChartSpace d} {V : Set (HSpace n)} {x : HSpace n}
  {A B : Row (n+1)}
def Patch (X : Set (HSpace n)) (d : ℕ) (A B : Row (n+1))
    (V : Set (HSpace n)) (t : ℂ) : Prop :=
    ∃ (U : Set (HChartSpace d)) (g : HChartSpace d → HChartSpace (n+1))
      (h : HSpace n → HChartSpace d),
    HolLiftInto X U g ∧ IsOpen V ∧ (projPt ∘ g) '' U = X ∩ V ∧
    ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
    (∀ u ∈ U, Function.Injective (fderiv ℝ (projPt ∘ g) u)) ∧
    (∀ u ∈ U, ∀ r : ℂ, vertical g u A = r • vertical g u B → r = t)
lemma shrink (hg : HolLiftInto X U g) (op : IsOpen V) (hx : x ∈ X ∩ V)
    (im : (projPt ∘ g) '' U = X ∩ V)
    (cont : ContinuousOn h (X ∩ V)) (inv : ∀ u ∈ U, h (projPt (g u)) = u)
    (inj : ∀ u ∈ U, Function.Injective (fderiv ℝ (projPt ∘ g) u))
    (uniq : ∀ u ∈ U, ∃ t : ℂ, ∀ᶠ v in 𝓝 u, ∀ r : ℂ,
      vertical g v A = r • vertical g v B → r = t) :
    ∃ W t, x ∈ W ∧ Patch X d A B W t := by
  have mem : h x ∈ U := by
    obtain ⟨u,hu,eu⟩ := show x ∈ (projPt ∘ g) '' U from im.symm ▸ hx
    rw [←eu,Function.comp_apply,inv u hu]
    exact hu
  obtain ⟨t,ht⟩ := uniq (h x) mem
  obtain ⟨D,dx,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ((cont x hx).eventually ht)
  obtain ⟨W,sw,ow,wx⟩ := mem_nhds_iff.mp dx
  have c : ContinuousOn (projPt ∘ g) U := fun u hu =>
    (RouteEight.TaylorRead.chart_analytic hg u hu).continuousAt.continuousWithinAt
  refine ⟨V ∩ W,t,⟨hx.2,wx⟩,U ∩ (projPt ∘ g) ⁻¹' W,g,h,
    ⟨c.isOpen_inter_preimage hg.1 ow,hg.2.1.mono inter_subset_left,
      fun u hu => hg.2.2 u hu.1⟩,op.inter ow,?_,
    cont.mono (fun y hy => ⟨hy.1,hy.2.1⟩),fun u hu => inv u hu.1,
    fun u hu => inj u hu.1,?_⟩
  · rw [image_inter_preimage,im,inter_assoc]
  · intro u hu
    have e : (projPt ∘ g) u ∈ X ∩ V := im ▸ mem_image_of_mem _ hu.1
    have f : ∀ r : ℂ, vertical g (h (projPt (g u))) A = r • vertical g (h (projPt (g u))) B → r = t :=
      sub (show (projPt ∘ g) u ∈ D ∩ (X ∩ V) from ⟨sw hu.2,e⟩)
    rwa [inv u hu.1] at f
variable [MeasurableSpace (Row (n+1))] [BorelSpace (Row (n+1))]
lemma transverse_ae (sm : SmoothProj n d X) :
    ∀ᵐ A ∂(Measure.addHaar : Measure (Row (n+1))), transverse X d A := by
  choose U V g h hol op mem im cont inv inj using fun x : X => sm.2.2 x x.property
  have cov : X ⊆ ⋃ i, V i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩
  obtain ⟨T,t⟩ := (isCompact_of_projAlg sm.1).elim_finite_subcover V op cov
  have good := ae_all_iff.mpr fun i : T => pencil_regular (hol i.val) (inj i.val) 0
  filter_upwards [good] with A ha
  intro x hx
  obtain ⟨i,hi,xi⟩ := mem_iUnion₂.mp (t hx)
  refine ⟨U i,V i,g i,h i,hol i,op i,xi,im i,cont i,inv i,inj i,?_⟩
  intro u hu vanish zero
  exact no_line (ha ⟨i,hi⟩ u hu) (map_zero _) (Prod.ext vanish zero)
lemma pencil_ae (sm : SmoothProj n d X) (tr : transverse X d B) :
    ∀ᵐ A ∂(Measure.addHaar : Measure (Row (n+1))),
      ∃ E : Set ℂ, E.Finite ∧ ∀ r ∉ E, transverse X d (A - r • B) := by
  choose U V g h hol op mem im cont inv inj reg using fun x : X => tr x x.property
  have cov : X ⊆ ⋃ i, V i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩
  obtain ⟨T,t⟩ := (isCompact_of_projAlg sm.1).elim_finite_subcover V op cov
  have good := ae_all_iff.mpr fun i : T => pencil_regular (hol i.val) (inj i.val) B
  filter_upwards [good] with A ha
  have patches (x : X) : ∃ W r, x.val ∈ W ∧ Patch X d A B W r := by
    obtain ⟨i,hi,xi⟩ := mem_iUnion₂.mp (t x.property)
    apply shrink (hol i) (op i) ⟨x.property,xi⟩ (im i) (cont i) (inv i) (inj i)
    intro u hu
    exact root_unique (hol i) hu (fun e => reg i u hu (congrArg Prod.fst e)
      (congrArg Prod.snd e)) (ha ⟨i,hi⟩ u hu)
  choose W r memW patch using patches
  have opW (i) : IsOpen (W i) := by
    obtain ⟨_,_,_,_,ho,_⟩ := patch i
    exact ho
  have covW : X ⊆ ⋃ i, W i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,memW _⟩
  obtain ⟨S,s⟩ := (isCompact_of_projAlg sm.1).elim_finite_subcover W opW covW
  refine ⟨r '' (S : Set X),S.finite_toSet.image r,?_⟩
  intro z hz x hx
  obtain ⟨i,hi,xi⟩ := mem_iUnion₂.mp (s hx)
  obtain ⟨U',g',h',hg,ow,img,ch,iv,ij,unique⟩ := patch i
  refine ⟨U',W i,g',h',hg,ow,xi,img,ch,iv,ij,?_⟩
  intro u hu vanish zero
  have eq : vertical g' u (A - z • B) = 0 := Prod.ext vanish zero
  rw [map_sub,map_smul,sub_eq_zero] at eq
  exact hz ⟨i,hi,(unique u hu z eq).symm⟩
end SharpPencil
end
end

-- Models
section
noncomputable section
namespace SmallHodge.Spectral
open Finset Set
variable {I E H G : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {w : I → ℝ} {f : E →ₗ[ℝ] I → ℂ} {A : E →ₗ[ℝ] H} {D : E →ₗ[ℝ] G}
structure Weights (w : I → ℝ) : Prop where
  one : ∀ i, 1 ≤ w i
  finite : ∀ R : ℝ, {i | w i < R}.Finite
end SmallHodge.Spectral
namespace SmallHodge.Spectral
open Set Filter
open scoped ENNReal Topology
variable {I : Type}
abbrev L2 (I : Type) := lp (fun _ : I => ℂ) 2
def shell (w : I → ℝ) (m : ℕ) : (I → ℂ) →ₗ[ℝ] I → ℂ where
  toFun x i := (w i)^m • x i
  map_add' x y := funext fun i => smul_add (w i ^ m) (x i) (y i)
  map_smul' r x := funext fun i => smul_comm (w i ^ m) r (x i)
def rapid (w : I → ℝ) : Submodule ℝ (I → ℂ) where
  carrier := {x | ∀ m, Memℓp (shell w m x) 2}
  zero_mem' m := by rw [map_zero]; exact zero_memℓp
  add_mem' := by
    intro x y hx hy m
    rw [map_add]
    exact (hx m).add (hy m)
  smul_mem' := by
    intro r x hx m
    rw [map_smul]
    exact (hx m).const_smul r
def read (w : I → ℝ) : rapid w →ₗ[ℝ] I → ℂ := (rapid w).subtype
def level (w : I → ℝ) (m : ℕ) : rapid w →ₗ[ℝ] L2 I where
  toFun x := ⟨shell w m x.val,x.property m⟩
  map_add' x y := lp.ext (map_add (shell w m) x.val y.val)
  map_smul' r x := lp.ext (map_smul (shell w m) r x.val)
end SmallHodge.Spectral
namespace SmallHodge.Spectral
open Complex
variable {I E H : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E →ₗ[ℝ] I → ℂ} {w : I → ℝ} {A : E →ₗ[ℝ] H}
    {K T : E →ₗ[ℝ] E} {M : I → I → ℂ}
def pairing (f : E →ₗ[ℝ] I → ℂ) (x y : E) : ℝ :=
  ∑' i, (star (f x i) * f y i).re
end SmallHodge.Spectral
namespace SmallHodge.Spectral
open Set Filter
open scoped Topology
variable {I E : Type} [AddCommGroup E] [Module ℝ E] {w : I → ℝ}
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
structure Analysis (w : I → ℝ) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) where
  W : Weights w
  record : E →ₗ[ℝ] rapid w
  glue : rapid w →ₗ[ℝ] E
  recover : ∀ x, glue (record x) = x
  adj : ∀ x y, B x (glue y) = pairing (read w) (record x) y
  change : ∀ m, ∃ C : ℝ, 0 ≤ C ∧
    ∀ v, ‖level w m (record (glue v))‖ ≤ C * ‖level w m v‖
namespace Analysis
variable (P : Analysis w B)
def R (m : ℕ) : E →ₗ[ℝ] L2 I := (level w m).comp P.record
end Analysis
end SmallHodge.Spectral
namespace SmallHodge.Spectral
namespace Lattice
open Set Finset
variable {d : ℕ} {J : Type} [Fintype J]
abbrev Z (d : ℕ) := Fin d → ℤ
end Lattice
end SmallHodge.Spectral
namespace SmallHodge.Spectral.Lattice
open UnitAddTorus
variable {d : ℕ}
abbrev V (d : ℕ) := Fin d → ℝ
end SmallHodge.Spectral.Lattice
namespace SmallHodge.Spectral.Lattice
open UnitAddTorus Complex
open scoped ContDiff
variable {d : ℕ}
def unit : ℂ := 2 * Real.pi * Complex.I
def axis (i : Fin d) : V d := Pi.single i 1
def phase (k : Z d) : V d →L[ℝ] ℂ :=
  ∑ i, (unit * (k i:ℂ)) • (ofRealCLM.comp (ContinuousLinearMap.proj i))
end SmallHodge.Spectral.Lattice
namespace SmallHodge.Spectral.Lattice
open Set Metric Filter
open scoped ContDiff Topology
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}
def mid (d : ℕ) : V d := fun _ => 1 / 2
def room (d : ℕ) := ball (mid d) 2
structure Grid (X : Set E) (d : ℕ) where
  F : V d → E
  G : E → V d
  regF : ContDiff ℝ ∞ F
  regG : ContDiff ℝ ∞ G
  lands : MapsTo F (room d) X
  coord : ∀ x ∈ room d, G (F x) = x
  near : ∀ x ∈ room d, ∀ᶠ z in 𝓝 (F x), z ∈ X → F (G z) = z
namespace Grid
variable (A B : Grid X d)
def change (x : V d) := B.G (A.F x)
end Grid
end SmallHodge.Spectral.Lattice
namespace SmallHodge.Spectral.Lattice
open Filter Metric
open scoped ContDiff Topology Matrix
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}
structure AmbientMetric (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  B : E →L[ℝ] E →L[ℝ] ℝ
  sym : ∀ x y, B x y = B y x
  pos : ∀ x, x ≠ 0 → 0 < B x x
namespace Grid
variable (A B : Grid X d)
variable (g : AmbientMetric E)
def gram (x : V d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => g.B (fderiv ℝ A.F x (axis i)) (fderiv ℝ A.F x (axis j))
end Grid
end SmallHodge.Spectral.Lattice
namespace SmallHodge.Spectral.Lattice
open Filter Metric
open scoped ContDiff Topology
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Set E} {A : Grid X r} {g : AmbientMetric E}
structure GridFrame (A : Grid X r) (g : AmbientMetric E) where
  w : Fin r → V r → V r
  reg : ∀ i x, x ∈ room r → ContDiffAt ℝ ∞ (w i) x
  orth : ∀ x ∈ room r, ∀ i j,
    g.B (fderiv ℝ A.F x (w i x)) (fderiv ℝ A.F x (w j x)) = if i = j then 1 else 0
namespace GridFrame
variable (P : GridFrame A g)
def tangent (i : Fin r) (x : V r) := fderiv ℝ A.F x (P.w i x)
end GridFrame
end SmallHodge.Spectral.Lattice
namespace SmallHodge.Spectral.Lattice
open Filter Metric
open scoped ContDiff Topology
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Set E} {A : Grid X r} {g : AmbientMetric E}
variable {q : ℕ}
namespace GridFrame
variable (P : GridFrame A g)
variable {B : Grid X r} (Q : GridFrame B g)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
def twice (f : E [⋀^Fin (q+2)]→L[ℝ] ℂ) :
    E →L[ℝ] E →L[ℝ] E [⋀^Fin q]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap.comp f.curryLeft
end GridFrame
end SmallHodge.Spectral.Lattice
namespace SmallHodge
open Set Filter Metric
open scoped Topology
theorem bounded_local_derivative {d : ℕ} {u₀ : Fin d → ℂ} {r₀ M : ℝ}
    (hr₀pos : 0 < r₀) (hpos : 0 ≤ M) {U : Set (Fin d → ℂ)}
    (hU : IsOpen U) (hr₀sub : closedBall u₀ r₀ ⊆ U)
    {g : (Fin d → ℂ) → ℂ} (hg : DifferentiableOn ℂ g U)
    (hM : ∀ w ∈ closedBall u₀ r₀, ‖g w‖ ≤ M)
    (u) (hu : u ∈ Metric.closedBall u₀ (r₀ / 2)) : ‖fderiv ℂ g u‖ ≤ 2 * M / r₀ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let v₁ : Fin d → ℂ := (‖v‖⁻¹ : ℝ) • v
    have hv₁ : ‖v₁‖ = 1 := by
      simp [v₁, norm_smul, inv_mul_cancel₀ hvpos.ne']
    let γ : ℂ → ℂ := fun z => g (u + z • v₁)
    have hmaps : ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ / 2), u + z • v₁ ∈ Metric.closedBall u₀ r₀ := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
      calc ‖u + z • v₁ - u₀‖ = ‖(u - u₀) + z • v₁‖ := by abel_nf
        _ ≤ ‖u - u₀‖ + ‖z • v₁‖ := norm_add_le _ _
        _ = ‖u - u₀‖ + ‖z‖ * 1 := by rw [norm_smul, hv₁]
        _ ≤ r₀ / 2 + r₀ / 2 := by linarith
        _ = r₀ := by ring
    have hγ_on : DifferentiableOn ℂ γ (Metric.closedBall 0 (r₀ / 2)) :=
      hg.comp ((differentiable_const u).add (differentiable_id.smul_const v₁)).differentiableOn
        (fun z hz => hr₀sub (hmaps z hz))
    have hγ_diff : DiffContOnCl ℂ γ (Metric.ball 0 (r₀ / 2)) := by
      refine ⟨hγ_on.mono Metric.ball_subset_closedBall, ?_⟩
      rw [closure_ball (0 : ℂ) (by positivity)]
      exact hγ_on.continuousOn
    have hderiv_γ : HasDerivAt γ ((fderiv ℂ g u) v₁) 0 := by
      have hgu : HasFDerivAt g (fderiv ℂ g u) (u + (0 : ℂ) • v₁) := by
        have h1 : HasFDerivAt g (fderiv ℂ g u) u :=
          (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall
            (by linarith : r₀ / 2 ≤ r₀) hu)))).hasFDerivAt
        have h0eq : u + (0 : ℂ) • v₁ = u := by simp
        rwa [h0eq]
      have hline : HasDerivAt (fun z : ℂ => u + z • v₁) v₁ 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u
      exact hgu.comp_hasDerivAt 0 hline
    have hca := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r₀ / 2)
      (C := M) (by positivity) hγ_diff (fun z hz => hM _ (hmaps z (Metric.sphere_subset_closedBall hz)))
    rw [hderiv_γ.deriv] at hca
    have hscale : (fderiv ℂ g u) v = (‖v‖ : ℂ) • (fderiv ℂ g u) v₁ := by
      rw [← map_smul]; congr 1
      rw [Complex.coe_smul]
      simp [v₁, smul_smul, mul_inv_cancel₀ hvpos.ne']
    rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
    have hle : M / (r₀ / 2) = 2 * M / r₀ := by ring
    rw [hle] at hca
    nlinarith
theorem bounded_local_variation {d : ℕ} {u₀ : Fin d → ℂ} {r₀ M : ℝ}
    (hr₀pos : 0 < r₀) (hpos : 0 ≤ M) {U : Set (Fin d → ℂ)}
    (hU : IsOpen U) (hr₀sub : closedBall u₀ r₀ ⊆ U)
    {g : (Fin d → ℂ) → ℂ} (hg : DifferentiableOn ℂ g U)
    (hM : ∀ w ∈ closedBall u₀ r₀, ‖g w‖ ≤ M)
    {u : Fin d → ℂ} (hu : u ∈ closedBall u₀ (r₀/2)) :
    dist (g u) (g u₀) ≤ (2*M/r₀) * dist u u₀ := by
  have hfd_bound := bounded_local_derivative hr₀pos hpos hU hr₀sub hg hM
  have hg_lip : ∀ u₁ ∈ Metric.closedBall u₀ (r₀ / 2), ∀ u₂ ∈ Metric.closedBall u₀ (r₀ / 2),
      ‖g u₁ - g u₂‖ ≤ (2 * M / r₀) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    have hhf : ∀ w ∈ Metric.closedBall u₀ (r₀ / 2),
        HasFDerivWithinAt g (fderiv ℂ g w) (Metric.closedBall u₀ (r₀ / 2)) w := fun w hw =>
      ((hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hw)))).hasFDerivAt).hasFDerivWithinAt
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hhf hfd_bound
      (convex_closedBall u₀ (r₀ / 2)) hu₂ hu₁
  rw [dist_eq_norm,dist_eq_norm]
  exact hg_lip u hu u₀ (mem_closedBall_self (by positivity))
end SmallHodge
namespace SmallHodge
open Set Filter Metric
open scoped Topology
variable {d : ℕ} {U : Set (Fin d → ℂ)} {x : Fin d → ℂ}
    {F : ℕ → (Fin d → ℂ) → ℂ} {f : (Fin d → ℂ) → ℂ}
theorem cauchy_uniform_differences
    (op : IsOpen U) {r : ℝ} (pos : 0 < r) (sub : closedBall x r ⊆ U)
    (diff : ∀ n, DifferentiableOn ℂ (F n) U) (lim : TendstoUniformlyOn F f atTop U)
    (ε : ℝ) (hp : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ m ≥ N, dist (fderiv ℂ (F n) x) (fderiv ℂ (F m) x) < ε ∧
      ∀ y ∈ closedBall x (r/2), dist (F n y - F m y) (F n x - F m x) ≤ ε * dist y x := by
  obtain ⟨N,bound⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.1 lim (ε*r/8) (by positivity))
  refine ⟨N,fun n hn m hm => ?_⟩
  have h : ∀ y ∈ closedBall x r, ‖(F n - F m) y‖ ≤ ε*r/4 := by
    intro y hy
    rw [Pi.sub_apply,← dist_eq_norm]
    linarith [bound n hn y (sub hy),bound m hm y (sub hy),
      dist_triangle_left (F n y) (F m y) (f y)]
  have small : 2 * (ε*r/4) / r < ε := by rw [div_lt_iff₀ pos]; nlinarith
  have hx := op.mem_nhds (sub (mem_closedBall_self pos.le))
  constructor
  · rw [dist_eq_norm,← fderiv_sub ((diff n).differentiableAt hx) ((diff m).differentiableAt hx)]
    exact lt_of_le_of_lt (bounded_local_derivative pos (by positivity) op sub
      ((diff n).sub (diff m)) h _ (mem_closedBall_self (by positivity))) small
  intro y hy
  exact (bounded_local_variation pos (by positivity) op sub
    ((diff n).sub (diff m)) h hy).trans (mul_le_mul_of_nonneg_right small.le dist_nonneg)
theorem uniform_analytic (op : IsOpen U) (diff : ∀ n, DifferentiableOn ℂ (F n) U)
    (lim : TendstoUniformlyOn F f atTop U) (hx : x ∈ U) : DifferentiableAt ℂ f x := by
  obtain ⟨r,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (op.mem_nhds hx)
  have estimates := cauchy_uniform_differences op pos sub diff lim
  have c : CauchySeq (fun n => fderiv ℂ (F n) x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,h⟩ := estimates ε hε
    exact ⟨N,fun n hn m hm => (h n hn m hm).1⟩
  obtain ⟨D,hd⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨D,hasFDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr ?_)⟩
  intro ε he
  have part : 0 < ε/3 := by positivity
  obtain ⟨N,bd⟩ := estimates _ part
  obtain ⟨n,hn,near⟩ := ((eventually_ge_atTop N).and (Metric.tendsto_nhds.mp hd _ part)).exists
  have slope := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp
    ((diff n).differentiableAt (op.mem_nhds hx)).hasFDerivAt) part
  filter_upwards [closedBall_mem_nhds x (half_pos pos),slope] with y hy inc
  have limy := lim.tendsto_at (sub (closedBall_subset_closedBall (by linarith : r/2 ≤ r) hy))
  have delta : dist (f y - F n y) (f x - F n x) ≤ ε/3 * dist y x := by
    apply le_of_tendsto ((limy.sub tendsto_const_nhds).dist ((lim.tendsto_at hx).sub tendsto_const_nhds))
    exact (eventually_ge_atTop N).mono (fun m hm => (bd m hm n hn).2 y hy)
  rw [dist_eq_norm,dist_eq_norm] at delta
  rw [dist_eq_norm] at near
  have rest := ContinuousLinearMap.le_of_opNorm_le _ near.le (y - x)
  change ‖f y - f x - D (y - x)‖ ≤ ε * ‖y - x‖
  change ‖F n y - F n x - (fderiv ℂ (F n) x) (y - x)‖ ≤ ε / 3 * ‖y - x‖ at inc
  rw [show f y - f x - D (y - x) =
    (f y - F n y - (f x - F n x)) +
    (F n y - F n x - (fderiv ℂ (F n) x) (y - x)) +
    (fderiv ℂ (F n) x - D) (y - x) by rw [ContinuousLinearMap.sub_apply]; abel]
  exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add delta inc) rest).trans (by linarith)))
end SmallHodge
namespace SmallHodge
open Set Filter Metric
open scoped Topology
variable {X : Type} [TopologicalSpace X] {d : ℕ} {x : X} {f g : X → ℂ} {U V : Set X}
structure ComplexCharts (X : Type) [TopologicalSpace X] (d : ℕ) where
  patches : Set (OpenPartialHomeomorph X (Fin d → ℂ))
  cover : ∀ x, ∃ e ∈ patches, x ∈ e.source
def ComplexCharts.HolAt (A : ComplexCharts X d) (f : X → ℂ) (x : X) : Prop :=
  ∀ e ∈ A.patches, x ∈ e.source → DifferentiableAt ℂ (f ∘ e.symm) (e x)
def ComplexCharts.Hol (A : ComplexCharts X d) (U : Set X) (f : X → ℂ) : Prop :=
  ∀ x ∈ U, A.HolAt f x
variable {A : ComplexCharts X d}
theorem ComplexCharts.HolAt.const (A : ComplexCharts X d) (x : X) (c : ℂ) :
    A.HolAt (fun _ => c) x :=
  fun _ _ _ => differentiableAt_const _
theorem ComplexCharts.HolAt.add (hf : A.HolAt f x) (hg : A.HolAt g x) :
    A.HolAt (fun y => f y + g y) x :=
  fun e he hx => (hf e he hx).add (hg e he hx)
theorem ComplexCharts.HolAt.mul (hf : A.HolAt f x) (hg : A.HolAt g x) :
    A.HolAt (fun y => f y * g y) x :=
  fun e he hx => (hf e he hx).mul (hg e he hx)
theorem ComplexCharts.HolAt.congr (hf : A.HolAt f x) (h : f =ᶠ[𝓝 x] g) : A.HolAt g x := by
  intro e he hx
  have hlim : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa [ContinuousAt,e.left_inv hx] using e.continuousAt_symm (e.map_source hx)
  exact (hf e he hx).congr_of_eventuallyEq (h.symm.comp_tendsto hlim)
theorem ComplexCharts.Hol.pull (h : A.Hol U f)
    {e : OpenPartialHomeomorph X (Fin d → ℂ)} (he : e ∈ A.patches) :
    DifferentiableOn ℂ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' U) := by
  intro y hy
  have a := h _ hy.2 e he (e.map_target hy.1)
  rw [e.right_inv hy.1] at a
  exact a.differentiableWithinAt
theorem ComplexCharts.Hol.limit {F : ℕ → X → ℂ} (h : ∀ n, A.Hol U (F n)) (op : IsOpen U)
    (lim : TendstoUniformlyOn F f atTop U) : A.Hol U f := by
  intro x hx e he hs
  have ul : TendstoUniformlyOn (fun n => F n ∘ e.symm) (f ∘ e.symm)
      atTop (e.target ∩ e.symm ⁻¹' U) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε pos
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim ε pos] with n hn
    exact fun y hy => hn _ hy.2
  exact uniform_analytic (e.isOpen_inter_preimage_symm op) (fun n => (h n).pull he) ul
    ⟨e.map_source hs,by rwa [mem_preimage,e.left_inv hs]⟩
end SmallHodge
namespace SmallHodge
open Set Filter Metric BoundedContinuousFunction
open scoped Topology
structure TableEntry (I X : Type) where
  row : I
  pt : X
variable {I X : Type} [TopologicalSpace X] {d : ℕ} {A : ComplexCharts X d}
instance (I X : Type) : TopologicalSpace (TableEntry I X) := ⊥
instance (I X : Type) : DiscreteTopology (TableEntry I X) := ⟨rfl⟩
abbrev Entries (I X : Type) := TableEntry I X →ᵇ ℂ
def table (p : Entries I X) (i : I) (x : X) := p ⟨i,x⟩
structure AnalyticTables (A : ComplexCharts X d) (I : Type) where
  U : I → Set X
  op : ∀ i, IsOpen (U i)
  law : Submodule ℂ (I → X → ℂ)
  closed : IsClosed (law : Set (I → X → ℂ))
  congr : ∀ {f g : I → X → ℂ}, f ∈ law → (∀ i, EqOn (f i) (g i) (U i)) → g ∈ law
variable (R : AnalyticTables A I)
def AnalyticTables.space : Submodule ℂ (Entries I X) where
  carrier := {p | table p ∈ R.law ∧ (∀ i, A.Hol (R.U i) (table p i)) ∧
    ∀ i x, x ∉ R.U i → table p i x = 0}
  zero_mem' := ⟨R.law.zero_mem,fun _ x _ => ComplexCharts.HolAt.const A x 0,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro p q ⟨lp,hp,zp⟩ ⟨lq,hq,zq⟩
    refine ⟨R.law.add_mem lp lq,fun i x h => (hp i x h).add (hq i x h),?_⟩
    intro i x hx
    change table p i x + table q i x = 0
    rw [zp i x hx,zq i x hx,add_zero]
  smul_mem' := by
    rintro c p ⟨l,h,z⟩
    refine ⟨R.law.smul_mem c l,fun i x hx =>
      (ComplexCharts.HolAt.const A x c).mul (h i x hx),?_⟩
    intro i x hx
    change c * table p i x = 0
    rw [z i x hx,mul_zero]
abbrev AnalyticTables.B := ↥R.space
theorem AnalyticTables.space_closed : IsClosed (R.space : Set (Entries I X)) := by
  refine isClosed_of_closure_subset (fun p hp => ?_)
  obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp hp
  have eq (i : I) : TendstoUniformlyOn (fun n => table (u n) i) (table p i) atTop univ := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp lim ε he] with n hn
    rw [dist_comm] at hn
    exact fun x _ => lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (f := p) (g := u n) ⟨i,x⟩) hn
  have pt (i : I) (x : X) := (eq i).tendsto_at (mem_univ x)
  have hlim : Tendsto (fun n => table (u n)) atTop (𝓝 (table p)) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (pt i))
  refine ⟨R.closed.mem_of_tendsto hlim (Eventually.of_forall fun n => (hu n).1),
    fun i => ComplexCharts.Hol.limit (fun n => (hu n).2.1 i) (R.op i)
      ((eq i).mono (subset_univ _)),?_⟩
  intro i x hx
  exact tendsto_nhds_unique (pt i x) (tendsto_const_nhds.congr
    (fun n => ((hu n).2.2 i x hx).symm))
instance AnalyticTables.complete : CompleteSpace R.B := R.space_closed.completeSpace_coe
variable {R}
def AnalyticTables.atRow (b : R.B) := table b.val
theorem AnalyticTables.hol_of (b : R.B) (i) : A.Hol (R.U i) (AnalyticTables.atRow b i) :=
  b.property.2.1 i
theorem AnalyticTables.zero_of (b : R.B) (i x) (h : x ∉ R.U i) :
    AnalyticTables.atRow b i x = 0 := b.property.2.2 i x h
theorem AnalyticTables.norm_row (b : R.B) (i x) :
    ‖AnalyticTables.atRow b i x‖ ≤ ‖b‖ := norm_coe_le_norm b.val ⟨i,x⟩
theorem AnalyticTables.dist_rows {b c : R.B} {r : ℝ} (pos : 0 ≤ r)
    (h : ∀ i, ∀ x ∈ R.U i, dist (AnalyticTables.atRow b i x) (AnalyticTables.atRow c i x) ≤ r) :
    dist b c ≤ r := by
  apply (BoundedContinuousFunction.dist_le pos).mpr
  rintro ⟨i,x⟩
  change dist (AnalyticTables.atRow b i x) (AnalyticTables.atRow c i x) ≤ r
  by_cases hx : x ∈ R.U i
  · exact h i x hx
  rwa [AnalyticTables.zero_of b _ _ hx,AnalyticTables.zero_of c _ _ hx,dist_self]
end SmallHodge
namespace SmallHodge
open Set Filter Metric BoundedContinuousFunction
open scoped Topology
open AnalyticTables
variable {I J X : Type} [TopologicalSpace X] {d : ℕ}
    {A : ComplexCharts X d} {R : AnalyticTables A I} {S : AnalyticTables A J}
theorem AnalyticTables.pack {f : I → X → ℂ} (law : f ∈ R.law)
    (hol : ∀ i, A.Hol (R.U i) (f i)) {C : ℝ} (pos : 0 ≤ C)
    (bd : ∀ i, ∀ x ∈ R.U i, ‖f i x‖ ≤ C) :
    ∃ b : R.B, ∀ i, EqOn (atRow b i) (f i) (R.U i) := by
  classical
  let g : TableEntry I X → ℂ := fun a => if a.pt ∈ R.U a.row then f a.row a.pt else 0
  have bounded (a : TableEntry I X) : ‖g a‖ ≤ C := by
    unfold g
    split
    · exact bd _ _ ‹_›
    simpa using pos
  let p : Entries I X := ofNormedAddCommGroupDiscrete g C bounded
  have ok (i) : EqOn (table p i) (f i) (R.U i) := fun x hx => if_pos hx
  have hp : p ∈ R.space := by
    refine ⟨R.congr law (fun i => (ok i).symm),?_,fun i x hx => if_neg hx⟩
    intro i x hx
    exact (hol i x hx).congr ((ok i).symm.eventuallyEq_of_mem ((R.op i).mem_nhds hx))
  exact ⟨⟨p,hp⟩,ok⟩
end SmallHodge
namespace SmallHodge
open Set Filter Metric AnalyticTables
open scoped Topology
variable {d : ℕ}
def modelCharts (d : ℕ) : ComplexCharts (Fin d → ℂ) d where
  patches := {OpenPartialHomeomorph.refl _}
  cover := fun _ => ⟨_,rfl,mem_univ _⟩
theorem model_hol {f : (Fin d → ℂ) → ℂ} {x} :
    (modelCharts d).HolAt f x ↔ DifferentiableAt ℂ f x := by
  constructor
  · exact fun h => h _ rfl (mem_univ _)
  intro h e he _
  change e = OpenPartialHomeomorph.refl _ at he
  subst e
  exact h
def ballTables (x : Fin d → ℂ) (r : ℝ) : AnalyticTables (modelCharts d) Unit where
  U := fun _ => ball x r
  op := fun _ => isOpen_ball
  law := ⊤
  closed := isClosed_univ
  congr := fun _ _ => Submodule.mem_top
def rowEval {I X : Type} [TopologicalSpace X] {A : ComplexCharts X d}
    (R : AnalyticTables A I) (i : I) (x : X) : R.B →L[ℂ] ℂ :=
  let L : R.B →ₗ[ℂ] ℂ := {
    toFun b := atRow b i x
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  L.mkContinuous 1 (fun b => by rw [one_mul]; exact norm_row b i x)
theorem ball_family {x : Fin d → ℂ} {r : ℝ} {J : Set ℝ} (compact : IsCompact J)
    (F : ℝ → (Fin d → ℂ) → ℂ)
    (cont : ContinuousOn (Function.uncurry F) (J ×ˢ closedBall x r))
    (hol : ∀ t ∈ J, ∀ y ∈ ball x r, DifferentiableAt ℂ (F t) y) :
    ∃ g : ℝ → (ballTables x r).B, ContinuousOn g J ∧
      ∀ t ∈ J, ∀ y ∈ ball x r, rowEval (ballTables x r) () y (g t) = F t y := by
  have K := compact.prod (isCompact_closedBall x r)
  obtain ⟨C,bd⟩ := K.exists_bound_of_continuousOn cont
  have pack_one (t : ℝ) (ht : t ∈ J) :
      ∃ b : (ballTables x r).B, ∀ y ∈ ball x r, atRow b () y = F t y := by
    obtain ⟨b,eq⟩ := pack (R := ballTables x r) (f := fun _ => F t)
      Submodule.mem_top (fun _ y hy => model_hol.mpr (hol t ht y hy))
      (C := max C 0) (le_max_right _ _)
      (fun _ y hy => (bd (t,y) ⟨ht,ball_subset_closedBall hy⟩).trans (le_max_left _ _))
    exact ⟨b,fun y hy => eq () hy⟩
  choose! g hg using pack_one
  refine ⟨g,?_,hg⟩
  have uc := K.uniformContinuousOn_of_continuous cont
  apply UniformContinuousOn.continuousOn
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε he
  obtain ⟨δ,hδ,s⟩ := Metric.uniformContinuousOn_iff.mp uc _ (half_pos he)
  refine ⟨δ,hδ,fun u hu v hv near => lt_of_le_of_lt (dist_rows (half_pos he).le ?_) (half_lt_self he)⟩
  rintro ⟨⟩ y hy
  rw [hg u hu y hy,hg v hv y hy]
  have hy' : y ∈ closedBall x r := ball_subset_closedBall hy
  apply le_of_lt
  apply s (u,y) ⟨hu,hy'⟩ (v,y) ⟨hv,hy'⟩
  simpa [Prod.dist_eq] using near
end SmallHodge
namespace SmallHodge
open Set Filter Metric AnalyticTables MeasureTheory
open scoped Topology
variable {d : ℕ} {U : Set (Fin d → ℂ)} {x : Fin d → ℂ} {a b r : ℝ}
theorem analytic_integral_ball (F : ℝ → (Fin d → ℂ) → ℂ) (pos : 0 < r)
    (cont : ContinuousOn (Function.uncurry F) (uIcc a b ×ˢ closedBall x r))
    (hol : ∀ t ∈ uIcc a b, ∀ y ∈ ball x r, DifferentiableAt ℂ (F t) y) :
    DifferentiableAt ℂ (fun y => ∫ t in a..b, F t y) x := by
  obtain ⟨g,cg,rep⟩ := ball_family isCompact_uIcc F cont hol
  have int : IntervalIntegrable g volume a b := cg.intervalIntegrable
  let G := ∫ t in a..b, g t
  have dg := model_hol.mp (hol_of G () x (mem_ball_self pos))
  apply dg.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds x pos] with y hy
  change (∫ t in a..b, F t y) = rowEval (ballTables x r) () y (∫ t in a..b, g t)
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ int]
  exact intervalIntegral.integral_congr fun t ht => (rep t ht y hy).symm
theorem analytic_interval (F : ℝ → (Fin d → ℂ) → ℂ) (op : IsOpen U) (hx : x ∈ U)
    (cont : ContinuousOn (Function.uncurry F) (uIcc a b ×ˢ U))
    (hol : ∀ t ∈ uIcc a b, ∀ y ∈ U, DifferentiableAt ℂ (F t) y) :
    DifferentiableAt ℂ (fun y => ∫ t in a..b, F t y) x := by
  obtain ⟨r,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  exact analytic_integral_ball F pos (cont.mono (Set.prod_mono Subset.rfl sub))
    (fun t ht y hy => hol t ht y (sub (ball_subset_closedBall hy)))
end SmallHodge
namespace SmallHodge
open Set Filter Metric Complex
open scoped Topology Real
variable {d : ℕ} {U : Set (Fin d → ℂ)} {x : Fin d → ℂ} {c : ℂ} {r : ℝ}
theorem analytic_circle (F : ℂ → (Fin d → ℂ) → ℂ) (op : IsOpen U) (hx : x ∈ U)
    (pos : 0 ≤ r)
    (cont : ∀ z ∈ sphere c r, ∀ y ∈ U, ContinuousAt (Function.uncurry F) (z,y))
    (hol : ∀ z ∈ sphere c r, ∀ y ∈ U, DifferentiableAt ℂ (F z) y) :
    DifferentiableAt ℂ (fun y => ∮ z in C(c,r), F z y) x := by
  let G : ℝ → (Fin d → ℂ) → ℂ := fun t y => deriv (circleMap c r) t • F (circleMap c r t) y
  refine analytic_interval (a := 0) (b := 2*π) G op hx ?_ ?_
  · rintro ⟨t,y⟩ ⟨_,hy⟩
    have h : ContinuousAt (fun p : ℝ × (Fin d → ℂ) => deriv (circleMap c r) p.1) (t,y) := by
      simp_rw [deriv_circleMap]
      exact ((continuous_circleMap _ _).continuousAt.comp continuousAt_fst).mul continuousAt_const
    let k : ℝ × (Fin d → ℂ) → ℂ × (Fin d → ℂ) := fun p => (circleMap c r p.1,p.2)
    have hk : ContinuousAt k (t,y) :=
      ((continuous_circleMap _ _).continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
    have hF : ContinuousAt (Function.uncurry F) (k (t,y)) :=
      cont _ (circleMap_mem_sphere c pos t) _ hy
    exact (h.smul (hF.comp (f := k) hk)).continuousWithinAt
  intro t _ y hy
  exact (differentiableAt_const (deriv (circleMap c r) t)).smul
    (hol _ (circleMap_mem_sphere c pos t) _ hy)
theorem analytic_dslope (F : ℂ → (Fin d → ℂ) → ℂ) (v : (Fin d → ℂ) → ℂ)
    (op : IsOpen U) (hx : x ∈ U) (pos : 0 < r)
    (into : ∀ y ∈ U, v y ∈ ball (0 : ℂ) r) (dv : ∀ y ∈ U, DifferentiableAt ℂ v y)
    (cont : ∀ z ∈ sphere (0 : ℂ) r, ∀ y ∈ U, ContinuousAt (Function.uncurry F) (z,y))
    (hol : ∀ z ∈ sphere (0 : ℂ) r, ∀ y ∈ U, DifferentiableAt ℂ (F z) y)
    (base : ∀ y ∈ U, DifferentiableAt ℂ (F 0) y)
    (line : ∀ y ∈ U, DifferentiableOn ℂ (fun z => F z y) (closedBall (0 : ℂ) r)) :
    DifferentiableAt ℂ (fun y => dslope (fun z => F z y) 0 (v y)) x := by
  let G : ℂ → (Fin d → ℂ) → ℂ := fun z y => (z - v y)⁻¹ • dslope (fun w => F w y) 0 z
  have eq (y) (hy : y ∈ U) :
      ((2 * π * I : ℂ)⁻¹ • ∮ z in C(0,r), G z y) = dslope (fun z => F z y) 0 (v y) := by
    have h₀ := closedBall_mem_nhds (0 : ℂ) pos
    have hc := (continuousOn_dslope h₀).2 ⟨(line y hy).continuousOn,(line y hy).differentiableAt h₀⟩
    apply Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (countable_singleton 0) (into y hy) hc
    intro z hz
    apply (differentiableAt_dslope_of_ne (show z ≠ 0 from hz.2)).mpr
    exact (line y hy).differentiableAt (closedBall_mem_nhds_of_mem hz.1)
  have nz (z) (hz : z ∈ sphere (0 : ℂ) r) : z ≠ 0 :=
    sphere_disjoint_ball.ne_of_mem hz (mem_ball_self pos)
  have nd (z) (hz : z ∈ sphere (0 : ℂ) r) (y) (hy : y ∈ U) : z - v y ≠ 0 :=
    sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hz (into y hy))
  have cg (z) (hz : z ∈ sphere (0 : ℂ) r) (y) (hy : y ∈ U) :
      ContinuousAt (Function.uncurry G) (z,y) := by
    have p : ContinuousAt (fun a : ℂ × (Fin d → ℂ) => a.1 - v a.2) (z,y) :=
      continuousAt_fst.sub ((dv _ hy).continuousAt.comp continuousAt_snd)
    have d : ContinuousAt (fun a : ℂ × (Fin d → ℂ) =>
        a.1⁻¹ • (F a.1 a.2 - F 0 a.2)) (z,y) :=
      (continuousAt_fst.inv₀ (nz _ hz)).smul ((cont _ hz _ hy).sub
        ((base _ hy).continuousAt.comp continuousAt_snd))
    apply ((p.inv₀ (nd _ hz _ hy)).smul d).congr
    filter_upwards [continuousAt_fst.eventually_ne (nz _ hz)] with a ha
    simp only [Function.uncurry,G,dslope_of_ne _ ha,slope,sub_zero,vsub_eq_sub]
    rfl
  have hg (z) (hz : z ∈ sphere (0 : ℂ) r) (y) (hy : y ∈ U) : DifferentiableAt ℂ (G z) y := by
    simp only [G,dslope_of_ne _ (nz _ hz),slope,sub_zero,vsub_eq_sub]
    exact ((differentiableAt_const z |>.sub (dv _ hy)).inv (nd _ hz _ hy)).smul
      (differentiableAt_const z⁻¹ |>.smul ((hol _ hz _ hy).sub (base _ hy)))
  have dg := analytic_circle G op hx pos.le cg hg
  exact ((differentiableAt_const ((2 * π * I : ℂ)⁻¹)).smul dg).congr_of_eventuallyEq
    (eventually_of_mem (op.mem_nhds hx) fun y hy => (eq y hy).symm)
end SmallHodge
namespace SmallHodge
open Set Filter Metric
open scoped Topology
variable {d : ℕ} {U : Set (Fin d → ℂ)} {f : (Fin d → ℂ) → ℂ}
theorem directional_hol (op : IsOpen U) (diff : DifferentiableOn ℂ f U) (v : Fin d → ℂ) :
    DifferentiableOn ℂ (fun y => fderiv ℂ f y v) U := by
  intro x hx
  let k : ℂ × (Fin d → ℂ) → (Fin d → ℂ) := fun p => p.2 + p.1 • v
  let F (z : ℂ) (y) := f (y + z • v)
  have dk : Differentiable ℂ k := by
    unfold k
    fun_prop
  have nb : k ⁻¹' U ∈ 𝓝 ((0 : ℂ),x) :=
    dk.continuous.continuousAt.preimage_mem_nhds
      (op.mem_nhds (show k (0,x) ∈ U by simpa [k] using hx))
  obtain ⟨r,pos,into⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nb
  have joint (z) (hz : z ∈ closedBall (0 : ℂ) r) (y) (hy : y ∈ ball x r) :
      DifferentiableAt ℂ (Function.uncurry F) (z,y) := by
    have inn : (z,y) ∈ closedBall ((0 : ℂ),x) r :=
      mem_closedBall.mpr (max_le (mem_closedBall.mp hz) (mem_ball.mp hy).le)
    exact (diff.differentiableAt (op.mem_nhds (into inn))).comp (z,y) (dk _)
  have param (z) (hz : z ∈ closedBall (0 : ℂ) r) (y) (hy : y ∈ ball x r) :
      DifferentiableAt ℂ (F z) y :=
    (joint z hz y hy).comp y ((differentiableAt_const z).prodMk differentiableAt_id)
  have line (y) (hy : y ∈ ball x r) :
      DifferentiableOn ℂ (fun z => F z y) (closedBall (0 : ℂ) r) :=
    fun z hz => ((joint z hz y hy).comp z (f := fun w => (w,y))
      (differentiableAt_id.prodMk (differentiableAt_const y))).differentiableWithinAt
  have h := analytic_dslope F (fun _ => 0) isOpen_ball (mem_ball_self (x := x) pos) pos
    (fun _ _ => mem_ball_self pos) (fun _ _ => differentiableAt_const _)
    (fun z hz y hy => (joint z (sphere_subset_closedBall hz) y hy).continuousAt)
    (fun z hz => param z (sphere_subset_closedBall hz))
    (param 0 (mem_closedBall_self pos.le)) line
  apply DifferentiableAt.differentiableWithinAt
  apply h.congr_of_eventuallyEq
  filter_upwards [op.mem_nhds hx] with y hy
  rw [dslope_same]
  have dl : HasDerivAt (fun z : ℂ => y + z • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
  have der : HasFDerivAt f (fderiv ℂ f y) (y + (0 : ℂ) • v) := by
    simpa using (diff.differentiableAt (op.mem_nhds hy)).hasFDerivAt
  exact (der.comp_hasDerivAt 0 dl).deriv.symm
end SmallHodge
namespace SmallHodge
open Set
open scoped ContDiff Topology
variable {d : ℕ} {U : Set (Fin d → ℂ)}
theorem scalar_smooth (op : IsOpen U) {f : (Fin d → ℂ) → ℂ}
    (diff : DifferentiableOn ℂ f U) : ContDiffOn ℂ ∞ f U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing f with
  | zero => simpa using diff.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen op,contDiffOn_clm_apply]
    exact ⟨diff,by simp,fun v => ih (directional_hol op diff v)⟩
theorem finite_hol_smooth {I : Type} [Fintype I] (op : IsOpen U)
    {f : (Fin d → ℂ) → (I → ℂ)} (diff : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ ∞ f U := by
  have h : ContDiffOn ℂ ∞ f U := by
    apply contDiffOn_pi.mpr
    intro i
    exact scalar_smooth op (differentiableOn_pi.mp diff i)
  exact h.restrict_scalars ℝ
end SmallHodge
namespace SupportDimension
open Set Filter
open scoped Topology NNReal ENNReal
lemma pointwise_dim {E F : Type} [MetricSpace E] [MetricSpace F] [SecondCountableTopology E]
    {s : Set E} (h : E → F) (bound : ∀ x ∈ s, ∃ C : ℝ,
      ∀ᶠ y in 𝓝[s] x, dist (h y) (h x) ≤ C * dist y x) :
    dimH (h '' s) ≤ dimH s := by
  let A (i : ℕ × ℕ) := {x ∈ s | ∀ y ∈ s, dist y x < 1 / ((i.2 : ℝ)+1) →
    dist (h y) (h x) ≤ i.1 * dist y x}
  have cover : s ⊆ ⋃ i, A i := by
    intro x hx
    obtain ⟨C,b⟩ := bound _ hx
    obtain ⟨k,hk⟩ := exists_nat_gt C
    obtain ⟨r,hr,near⟩ := Metric.mem_nhdsWithin_iff.mp b
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt hr
    apply mem_iUnion.mpr
    refine ⟨(k,j),hx,fun y hy dist_lt => ?_⟩
    exact (near ⟨Metric.mem_ball.mpr (dist_lt.trans hj),hy⟩).trans
      (mul_le_mul_of_nonneg_right hk.le dist_nonneg)
  refine (dimH_mono (image_mono cover)).trans ?_
  rw [image_iUnion,dimH_iUnion]
  refine iSup_le fun i => le_trans ?_ (dimH_mono (show A i ⊆ s from fun _ h => h.1))
  apply dimH_image_le_of_locally_lipschitzOn
  intro x hx
  let r := 1 / ((i.2 : ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  let V := Metric.ball x (r/2) ∩ A i
  have near : V ∈ 𝓝[A i] x :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (half_pos hr))) self_mem_nhdsWithin
  refine ⟨(i.1 : ℝ≥0),V,near,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  rintro u ⟨hu,au⟩ v ⟨hv,av⟩
  have lut : dist u x < r/2 := Metric.mem_ball.mp hu
  have lvt : dist x v < r/2 := by rw [dist_comm]; exact Metric.mem_ball.mp hv
  have lt : dist u v < r := (dist_triangle _ x _).trans_lt (by linarith)
  simpa only [NNReal.coe_natCast] using av.2 u au.1 lt
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
theorem chart_dim_le {U : Set E} {s : Set F} (f : E → F) (h : F → E)
    (image : f '' U = s) (continuous : ContinuousOn h s)
    (ret : ∀ x ∈ U, h (f x) = x)
    (diff : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (inj : ∀ x ∈ U, Function.Injective (fderiv ℝ f x)) :
    dimH U ≤ dimH s := by
  have inv (z) (hz : z ∈ s) : f (h z) = z := by
    rw [← image] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rw [ret x hx]
  have inc : U ⊆ h '' s := fun x hx => ⟨f x, by rw [← image]; exact mem_image_of_mem _ hx,ret x hx⟩
  refine (dimH_mono inc).trans (pointwise_dim h ?_)
  intro z hz
  have hu : h z ∈ U := by
    rw [← image] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rwa [ret x hx]
  obtain ⟨K,_,hk⟩ :=
    (fderiv ℝ f (h z)).toLinearMap.injective_iff_antilipschitz.mp (inj _ hu)
  have ind : Topology.IsInducing (fderiv ℝ f (h z)) :=
    hk.isInducing (fderiv ℝ f (h z)).continuous
  obtain ⟨C,b⟩ := ((diff _ hu).hasFDerivAt.isTheta_sub ind).isBigO_symm.bound
  refine ⟨C,?_⟩
  filter_upwards [(continuous z hz).eventually b,self_mem_nhdsWithin] with y hy ys
  rw [dist_eq_norm,dist_eq_norm]
  simpa only [inv _ ys,inv _ hz] using hy
end SupportDimension
namespace SupportDimension
open MvPolynomial Cardinal Set
variable {I J F K : Type} [Field F] [Field K] [Algebra F K]
lemma span_tuple (t : J → K) :
    let S := Algebra.adjoin F (range t)
    let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
    Algebra.IsAlgebraic (Algebra.adjoin F (range v)) S := by
  intro S v
  constructor
  intro x
  have mem : x ∈ Algebra.adjoin F (range v) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    obtain ⟨q,hq⟩ := (Algebra.adjoin_range_eq_range_aeval F t).le x.property
    refine ⟨q, Subtype.ext ?_⟩
    change S.val (aeval v q) = x.val
    rw [comp_aeval_apply]
    exact hq
  exact isAlgebraic_algebraMap (⟨x,mem⟩ : Algebra.adjoin F (range v))
lemma algebraic_tuple [Finite J] (t : J → K) (ht : ¬ AlgebraicIndependent F t)
    (y : I → K) (hy : ∀ i, IsAlgebraic (Algebra.adjoin F (range t)) (y i))
    (u : J → MvPolynomial I F) :
    ¬ AlgebraicIndependent F ((aeval y) ∘ u) := by
  let S := Algebra.adjoin F (range t)
  let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
  let B := Subalgebra.algebraicClosure S K
  have : FaithfulSMul S B := (faithfulSMul_iff_algebraMap_injective S B).mpr
    (fun a b h => Subtype.ext (congrArg (Subtype.val : B → K) h))
  have : Algebra.IsAlgebraic (Algebra.adjoin F (range v)) S := span_tuple t
  have inside (p : MvPolynomial I F) : aeval y p ∈ B := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C]
      exact (B.restrictScalars F).algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact B.mul_mem hp (hy i)
  intro hi
  let w : J → B := fun j => ⟨aeval y (u j), inside (u j)⟩
  have hw : AlgebraicIndependent F w :=
    AlgebraicIndependent.of_comp (B.val.restrictScalars F) hi
  have bound := hw.cardinalMk_le_trdeg
  rw [← trdeg_add_eq F S, trdeg_eq_zero (R := S), add_zero] at bound
  have indep := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F v bound).1
  exact ht (indep.map (f := S.val) Subtype.val_injective.injOn)
lemma algebraic_from_scale (t : J → K) (p : MvPolynomial J F)
    (hp : aeval (0 : J → K) p = 1) (z : K) (h : aeval (fun i => t i / z) p = 0) :
    IsAlgebraic (Algebra.adjoin F (range t)) z := by
  let S := Algebra.adjoin F (range t)
  let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
  let w : J → Polynomial S := fun j => Polynomial.C (v j) * Polynomial.X
  let r : Polynomial S := aeval w p
  have eq (u : K) : Polynomial.aeval u r = aeval (fun j => t j * u) p := by
    let φ := (Polynomial.aeval u : Polynomial S →ₐ[S] K).restrictScalars F
    change φ (aeval w p) = _
    rw [comp_aeval_apply]
    have e : (fun j => φ (w j)) = fun j => t j * u := by
      funext j
      change Polynomial.aeval u (Polynomial.C (v j) * Polynomial.X) = _
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
    rw [e]
  have hr : r ≠ 0 := by
    intro hz
    have e := eq 0
    rw [hz, map_zero, show (fun j => t j * (0 : K)) = 0 from funext fun _ => mul_zero _, hp] at e
    exact zero_ne_one e
  apply IsAlgebraic.inv_iff.mp
  exact ⟨r,hr, by rw [eq]; simpa only [div_eq_mul_inv] using h⟩
lemma countable_equations [Finite I] (P : I → MvPolynomial J K) :
    ∃ F : Subfield K, Countable F ∧
      ∃ Q : I → MvPolynomial J F, ∀ i, ∀ y : J → K, aeval y (Q i) = aeval y (P i) := by
  classical
  let S : Set K := ⋃ i, ((P i).coeffs : Set K)
  have finite : S.Finite := finite_iUnion fun i => Finset.finite_toSet _
  let F := Subfield.closure S
  have ct : Countable F := Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max S).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.mpr finite.countable) le_rfl))
  have lift (i : I) : P i ∈ range (MvPolynomial.map (algebraMap F K)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    exact ⟨⟨c, Subfield.subset_closure (mem_iUnion.mpr ⟨i,hc⟩)⟩,rfl⟩
  choose Q hQ using show ∀ i, ∃ q : MvPolynomial J F,
      MvPolynomial.map (algebraMap F K) q = P i from lift
  refine ⟨F,ct,Q,?_⟩
  intro i y
  rw [← hQ i, aeval_map_algebraMap]
end SupportDimension
namespace SupportDimension
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
section Avoidance
open MvPolynomial
open scoped Pointwise
variable {σ τ : Type}
theorem power_of_only_zero [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hA : ∀ z : σ → ℂ, (∀ f ∈ A, eval z f = 0) → z = 0) :
    ∃ N : ℕ, Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N ≤ Ideal.span A := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span (Set.finite_range _))
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  intro z hz
  rw [zeroLocus_span] at hz
  have hz' : z = 0 := hA z (fun f hf => hz f hf)
  rw [aeval_X, hz']
  rfl
theorem degree_mem_power {R : Type} [CommRing R] (N : ℕ) (q : MvPolynomial σ R)
    (hq : q ∈ homogeneousSubmodule σ R N) :
    q ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
  rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
  refine ⟨MvPolynomial.map C q, (show q.IsHomogeneous N from hq).map C, ?_⟩
  rw [eval_map, eval₂_eta]
theorem uniform_killer [Fintype σ] {R : Type} [CommRing R] (J : Ideal (MvPolynomial σ R))
    (hJ : letI := gradedAlgebra (σ := σ) (R := R)
      J.IsHomogeneous (homogeneousSubmodule σ R))
    (I : Ideal R) (N : ℕ)
    (hN : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤
      J ⊔ I.map (algebraMap R (MvPolynomial σ R))) :
    ∃ p : R, p - 1 ∈ I ∧ ∀ i : σ, C p * X i ^ N ∈ J := by
  let _ := gradedAlgebra (σ := σ) (R := R)
  let V := homogeneousSubmodule σ R N
  have le : V ≤ J.restrictScalars R ⊔ I • V := by
    intro q hq
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hN (degree_mem_power N q hq))
    have hb' : b ∈ I • (⊤ : Submodule R (MvPolynomial σ R)) := by
      rw [Ideal.smul_top_eq_map]
      exact hb
    have hbN : homogeneousComponent N b ∈ I • V := by
      refine Submodule.smul_induction_on (p := fun t => homogeneousComponent N t ∈ I • V)
        hb' ?_ ?_
      · intro r hr y _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr (homogeneousComponent_mem N y)
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    refine Submodule.mem_sup.mpr ⟨_, homogeneousComponent_mem_of_mem hJ ha N, _, hbN, ?_⟩
    rw [← map_add, hab, homogeneousComponent_eq_self hq]
  obtain ⟨p, hp, kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (homogeneousSubmodule_fg σ R N) le_rfl le
  refine ⟨p, hp, fun i => ?_⟩
  have hg : X i ^ N ∈ V := isHomogeneous_X_pow i N
  have hh := kill (Submodule.smul_mem_pointwise_smul _ p _ hg)
  change p • (X i ^ N : MvPolynomial σ R) ∈ J at hh
  rwa [smul_eq_C_mul] at hh
theorem cone_certificate [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hom : ∀ f ∈ A, ∃ e, f.IsHomogeneous e)
    (L₀ : τ × σ → ℂ)
    (good : ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
      ∃ j, (∑ i : σ, L₀ (j,i) * z i) ≠ 0) :
    ∃ p : MvPolynomial (τ × σ) ℂ, eval L₀ p = 1 ∧
      ∀ L : τ × σ → ℂ, eval L p ≠ 0 →
        ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
          ∃ j, (∑ i : σ, L (j,i) * z i) ≠ 0 := by
  let row := fun j : τ => ∑ i : σ, C (L₀ (j,i)) * X i
  have isolated : ∀ z : σ → ℂ, (∀ f ∈ A ∪ Set.range row, eval z f = 0) → z = 0 := by
    intro z hz
    by_contra hn
    obtain ⟨j,hj⟩ := good z hn (fun f hf => hz f (.inl hf))
    apply hj
    simpa only [row, map_sum, map_mul, eval_C, eval_X] using hz (row j) (.inr (Set.mem_range_self j))
  obtain ⟨N,hN⟩ := power_of_only_zero _ isolated
  let R := MvPolynomial (τ × σ) ℂ
  let _ := gradedAlgebra (σ := σ) (R := R)
  let F : MvPolynomial σ ℂ →+* MvPolynomial σ R := MvPolynomial.map C
  let U := fun j : τ => ∑ i : σ, C (X (j,i) : R) * X i
  let J := Ideal.span (F '' A ∪ Set.range U)
  let I := RingHom.ker (eval L₀)
  let B := I.map (algebraMap R (MvPolynomial σ R))
  have homJ : J.IsHomogeneous (homogeneousSubmodule σ R) := by
    apply Ideal.homogeneous_span
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · obtain ⟨d,hd⟩ := hom f hf
      exact ⟨d,hd.map C⟩
    · exact ⟨1,IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)⟩
  have le : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤ J ⊔ B := by
    have hx : Ideal.map F (Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N) =
        Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
      rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp]
      simp only [Function.comp_def, F, map_X]
    rw [← hx]
    apply (Ideal.map_mono (f := F) hN).trans
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro f (hf | ⟨j, rfl⟩)
    · exact Ideal.mem_sup_left (Ideal.subset_span (.inl ⟨f,hf,rfl⟩))
    change F (row j) ∈ J ⊔ B
    have ht : U j ∈ J := Ideal.subset_span (.inr (Set.mem_range_self j))
    have hd : F (row j) - U j ∈ B := by
      simp only [row, F, U, map_sum, map_mul, map_C, map_X, ← Finset.sum_sub_distrib]
      apply Ideal.sum_mem
      intro i _
      rw [← sub_mul, ← map_sub]
      apply Ideal.mul_mem_right
      have hker : C (L₀ (j,i)) - X (j,i) ∈ I := by
        rw [show I = RingHom.ker (eval L₀) from rfl, RingHom.mem_ker, map_sub, eval_C, eval_X, sub_self]
      exact Ideal.mem_map_of_mem (algebraMap R (MvPolynomial σ R)) hker
    exact (sub_add_cancel (F (row j)) (U j)) ▸
      (show F (row j) - U j + U j ∈ J ⊔ B from
        add_mem (Ideal.mem_sup_right hd) (Ideal.mem_sup_left ht))
  obtain ⟨p,hp,kill⟩ := uniform_killer J homJ I N le
  change p - 1 ∈ RingHom.ker (eval L₀) at hp
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hp
  refine ⟨p,hp,?_⟩
  intro L hLp z hn hz
  by_contra bad
  have bad' : ∀ j, (∑ i : σ, L (j,i) * z i) = 0 := by
    intro j
    by_contra hj
    exact bad ⟨j,hj⟩
  have van : J ≤ RingHom.ker (eval₂Hom (eval L) z) := by
    rw [show J = Ideal.span (F '' A ∪ Set.range U) from rfl, Ideal.span_le]
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, F, eval₂Hom_map_hom]
      have hcomp : (eval L).comp (C : ℂ →+* R) = RingHom.id ℂ :=
        RingHom.ext fun r => eval_C r
      rw [hcomp]
      exact hz f hf
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simpa only [U, map_sum, map_mul, eval₂Hom_C, eval_X, eval₂Hom_X'] using bad' j
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have h := van (kill i)
  rw [RingHom.mem_ker, map_mul, eval₂Hom_C, map_pow, eval₂Hom_X'] at h
  exact (mul_ne_zero hLp (pow_ne_zero N hi)) h
theorem row_certificate {n k : ℕ} {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ (p : MvPolynomial (Fin (k+1) × Fin (n+1)) ℂ)
      (L : Fin (k+1) × Fin (n+1) → ℂ), eval L p = 1 ∧
      ∀ T : Fin (k+1) × Fin (n+1) → ℂ, eval T p ≠ 0 →
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
          ∃ r, (∑ i, T (r,i) * z i) ≠ 0 := by
  obtain ⟨⟨A,hom,hy⟩,M,hM⟩ := hY
  let L : Fin (k+1) × Fin (n+1) → ℂ := fun a => M a.1 a.2
  obtain ⟨p,hp,good⟩ := cone_certificate A hom L
    (fun z hn hz => hM z hn ((hy _).2 ⟨z,hn,rfl,hz⟩))
  refine ⟨p,L,hp,?_⟩
  intro T hT z _ hz
  obtain ⟨w,hw,he,hwA⟩ := (hy _).1 hz
  obtain ⟨r,hr⟩ := good T hT w hw hwA
  exact ⟨r,fun h => hr (dot_eq_zero_of_projPt_eq hw he.symm (fun i => T (r,i)) h)⟩
end Avoidance
end SupportDimension
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
variable {n k : ℕ}
lemma column_equations {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ (L : Fin (k+1) × Fin (n+1) → ℂ) (P : Fin (n+1) → MvPolynomial (Fin (k+1)) ℂ),
      (∀ b, aeval (0 : Fin (k+1) → ℂ) (P b) = 1) ∧
      ∀ y, y ≠ 0 → projPt y ∈ Y →
      ∀ b, y b ≠ 0 → aeval (fun r => (∑ i, L (r,i) * y i) / y b) (P b) = 0 := by
  obtain ⟨p,L,one,good⟩ := row_certificate hY
  let V (b : Fin (n+1)) (ij : Fin (k+1) × Fin (n+1)) : MvPolynomial (Fin (k+1)) ℂ :=
    C (L ij) - if ij.2 = b then X ij.1 else 0
  let T (b : Fin (n+1)) (u : Fin (k+1) → ℂ) (ij : Fin (k+1) × Fin (n+1)) :=
    L ij - if ij.2 = b then u ij.1 else 0
  let P (b) := aeval (V b) p
  have e (b) (u : Fin (k+1) → ℂ) : aeval u (P b) = eval (T b u) p := by
    unfold P
    rw [comp_aeval_apply, aeval_eq_eval]
    have eq : (fun ij => aeval u (V b ij)) = T b u := by
      funext ij
      by_cases h : ij.2 = b <;> simp [V,T,h,aeval_eq_eval]
    rw [eq]
  refine ⟨L,P,?_,?_⟩
  · intro b
    rw [e, show T b 0 = L by funext ij; simp [T]]
    exact one
  intro y hy hmem b hb
  rw [e]
  by_contra nz
  obtain ⟨r,hr⟩ := good _ nz y hy hmem
  apply hr
  simp only [T, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, div_mul_cancel₀ _ hb, sub_self]
end SupportDimension
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
variable {n k : ℕ}
theorem coordinates_of_small {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ F : Subfield ℂ, Countable F ∧
      ∀ z, z ≠ 0 → projPt z ∈ Y →
      ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
        ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v) := by
  obtain ⟨L,P,one,eq⟩ := column_equations hY
  obtain ⟨F,ct,Q,hQ⟩ := countable_equations P
  have unit (i) : aeval (0 : Fin (k+1) → ℂ) (Q i) = 1 := by rw [hQ,one]
  refine ⟨F,ct,?_⟩
  intro z hz hy b hb
  let y := fun i => z i / z b
  let t := fun r => ∑ i, L (r,i) * y i
  have yb : y b = 1 := div_self hb
  have ny : y ≠ 0 := by
    intro h
    rw [h,Pi.zero_apply] at yb
    exact zero_ne_one yb
  have my : projPt y ∈ Y := by
    have e : y = (z b)⁻¹ • z := by funext i; simp [y,div_eq_mul_inv,mul_comm]
    rwa [e,projPt_smul _ (inv_ne_zero hb)]
  have rel (i) (hi : y i ≠ 0) : aeval (fun j => t j / y i) (Q i) = 0 := by
    rw [hQ]
    exact eq y ny my i hi
  have dep : ¬ AlgebraicIndependent F t := by
    intro ht
    have h := rel b (yb.symm ▸ one_ne_zero)
    rw [yb, show (fun j => t j / 1) = t by funext; simp] at h
    have zero := ht.eq_zero_of_aeval_eq_zero _ h
    have impossible := unit b
    rw [zero, map_zero] at impossible
    exact zero_ne_one impossible
  have alg (i) : IsAlgebraic (Algebra.adjoin F (range t)) (y i) := by
    by_cases zero : y i = 0
    · rw [zero]; exact isAlgebraic_zero
    exact algebraic_from_scale t (Q i) (unit i) _ (rel i zero)
  exact algebraic_tuple t dep y alg
end SupportDimension
namespace SupportDimension
open MvPolynomial
variable {F : Type} [Field F] {K : Type} [NontriviallyNormedField K] [Algebra F K] {n : ℕ}
lemma eval_derivative (x : Fin n → K) (i : Fin n) (p : MvPolynomial (Fin n) F) :
    ∃ L : (Fin n → K) →L[K] K,
      HasStrictFDerivAt (fun y => aeval y p) L x ∧
      L (Pi.single i 1) = aeval x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_, ?_⟩
    · simp only [aeval_C]
      exact hasStrictFDerivAt_const _ _
    · simp
  | add p q hp hq =>
    obtain ⟨P, dP, eP⟩ := hp
    obtain ⟨Q, dQ, eQ⟩ := hq
    refine ⟨P + Q, ?_, ?_⟩
    · simp only [map_add]
      exact dP.add dQ
    · simp only [_root_.add_apply, eP, eQ, map_add]
  | mul_X p j hp =>
    obtain ⟨P, dP, eP⟩ := hp
    let J : (Fin n → K) →L[K] K := ContinuousLinearMap.proj j
    have dJ : HasStrictFDerivAt (fun y : Fin n → K => y j) J x := J.hasStrictFDerivAt
    refine ⟨aeval x p • J + x j • P, ?_, ?_⟩
    · simp only [map_mul, aeval_X]
      exact dP.mul dJ
    · rw [_root_.add_apply, _root_.smul_apply,
        _root_.smul_apply, eP, pderiv_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : j = i
      · subst j
        simp [J, mul_comm, add_comm]
      · simp [J, h, Pi.single_eq_of_ne, mul_comm]
end SupportDimension
namespace SupportDimension
open MvPolynomial
variable {F K : Type} [Field F] [NontriviallyNormedField K] [Algebra F K] {n : ℕ}
lemma replace_bijective (i : Fin (n+1)) (x : Fin (n+1) → K)
    (p : MvPolynomial (Fin (n+1)) F) (hi : aeval x (pderiv i p) ≠ 0) :
    ∃ L : (Fin (n+1) → K) →L[K] ((Fin n → K) × K),
      HasStrictFDerivAt (fun y => (y ∘ i.succAbove, aeval y p)) L x ∧ Function.Bijective L := by
  obtain ⟨P, dP, eP⟩ := eval_derivative x i p
  let D : (Fin (n+1) → K) →L[K] (Fin n → K) :=
    ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (i.succAbove j))
  let T := (D.prod P).toLinearMap
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).2
    intro u hu
    have h₁ : D u = 0 := congrArg Prod.fst hu
    have h₂ : P u = 0 := congrArg Prod.snd hu
    have he : u = u i • (Pi.single i 1 : Fin (n+1) → K) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · rw [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hj
        exact congrFun h₁ a
    have hui : u i = 0 := by
      have hzero : P (u i • (Pi.single i 1 : Fin (n+1) → K)) = 0 :=
        (congrArg P he.symm).trans h₂
      rw [map_smul, eP, smul_eq_mul] at hzero
      exact (mul_eq_zero.mp hzero).resolve_right hi
    exact he.trans (by rw [hui, zero_smul])
  have eqdim : Module.finrank K (Fin (n+1) → K) =
      Module.finrank K ((Fin n → K) × K) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin, Module.finrank_self]
  have sur : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqdim (f := T)).mp inj
  exact ⟨D.prod P,D.hasStrictFDerivAt.prodMk dP,inj,sur⟩
end SupportDimension
section
open MvPolynomial
namespace SupportDimension
variable {F : Type} [Field F] [CharZero F] {K : Type} [Field K] [Algebra F K] {n : ℕ}
omit [CharZero F] in
lemma partial_lower {p : MvPolynomial (Fin n) F} {i : Fin n}
    (hp : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _
    (MvPolynomial.support_nonempty.mpr hp) (fun u => u.sum fun _ a => a)
  have hc := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hc
  have h := MvPolynomial.le_totalDegree
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hc))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by rfl)] at h
  change (pderiv i p).support.sup (fun u => u.sum fun _ a => a) < _
  rw [he]
  exact h
lemma nonzero_partial (x : Fin n → K) (p : MvPolynomial (Fin n) F)
    (hp : p ≠ 0) (hz : aeval x p = 0) :
    ∃ i, pderiv i p ≠ 0 := by
  classical
  have h : ∃ m ∈ p.support, m ≠ 0 := by
    by_contra h
    have hmono : p = C (coeff 0 p) :=
      MvPolynomial.eq_monomial_of_support_subset_singleton
        (fun m hm => Classical.byContradiction fun hn => h ⟨m, hm, hn⟩)
    rw [hmono, aeval_C] at hz
    have hz' := (map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective).mp hz
    exact hp (hmono.trans (by rw [hz', map_zero]))
  obtain ⟨m, hm, hn⟩ := h
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hi' : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
  let u := m - Finsupp.single i 1
  have hu : u + Finsupp.single i 1 = m := Finsupp.sub_add_single_one_cancel hi'
  have hnat : (u i : F) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hnz : coeff u (pderiv i p) ≠ 0 := by
    rw [coeff_pderiv, hu]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hnat
  exact ⟨i, fun he => hnz (by rw [he, coeff_zero])⟩
lemma regular_relation (x : Fin n → K) (hx : ¬ AlgebraicIndependent F x) :
    ∃ p : MvPolynomial (Fin n) F, ∃ i : Fin n,
      aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0 := by
  classical
  have hex : ∃ d : ℕ, ∃ p : MvPolynomial (Fin n) F,
      p.totalDegree = d ∧ p ≠ 0 ∧ aeval x p = 0 := by
    by_contra h
    apply hx
    rw [algebraicIndependent_iff]
    intro p hp
    exact Classical.byContradiction fun hne => h ⟨_, p, rfl, hne, hp⟩
  obtain ⟨p, hd, hp, hz⟩ := Nat.find_spec hex
  obtain ⟨i, hi⟩ := nonzero_partial x p hp hz
  refine ⟨p, i, hz, fun he => ?_⟩
  have lower := partial_lower hi
  rw [hd] at lower
  exact Nat.find_min hex lower ⟨_, rfl, hi, he⟩
end SupportDimension
end
section
open Set MvPolynomial Filter
open scoped Topology NNReal
namespace SupportDimension
variable {F : Type} [Field F] [Algebra F ℂ] {n : ℕ}
lemma local_lipschitz_cover {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace U]
    (s : Set U) (t : Set V) (f : U → V)
    (maps : MapsTo f s t)
    (regular : ∀ x ∈ s, ∃ L : U ≃L[ℂ] V, HasStrictFDerivAt f (L : U →L[ℂ] V) x) :
    ∀ x ∈ s, ∃ (K : ℝ≥0) (g : V → U) (v : Set V), v ⊆ t ∧
      LipschitzOnWith K g v ∧ g '' v ∈ 𝓝[s] x := by
  intro x hx
  obtain ⟨L, hL⟩ := regular x hx
  let g := hL.localInverse f L x
  obtain ⟨K, v, hv, hvL⟩ := hL.to_localInverse.exists_lipschitzOnWith
  have hvf : ∀ᶠ y in 𝓝 x, f y ∈ v := hL.continuousAt.preimage_mem_nhds hv
  have hm : g '' (v ∩ t) ∈ 𝓝[s] x := by
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨{y | f y ∈ v ∧ g (f y) = y}, hvf.and hL.eventually_left_inverse, ?_⟩
    rintro y ⟨⟨hy, e⟩, hys⟩
    exact ⟨f y, ⟨hy, maps hys⟩, e⟩
  exact ⟨K,g,v ∩ t,inter_subset_right,hvL.mono inter_subset_left,hm⟩
lemma replace_regular (i : Fin (n+1)) (x : Fin (n+1) → ℂ)
    (p : MvPolynomial (Fin (n+1)) F) (hi : aeval x (pderiv i p) ≠ 0) :
    ∃ L : (Fin (n+1) → ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ),
      HasStrictFDerivAt (fun y => (y ∘ i.succAbove, aeval y p))
        (L : (Fin (n+1) → ℂ) →L[ℂ] ((Fin n → ℂ) × ℂ)) x := by
  obtain ⟨L,hL,bij⟩ := replace_bijective i x p hi
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap bij).toContinuousLinearEquivOfContinuous L.continuous,hL⟩
end SupportDimension
end
section
open Set MvPolynomial Filter
open scoped Topology ENNReal
namespace SupportDimension
variable {F : Type} [Field F] [Algebra F ℂ] {n : ℕ}
lemma dim_le_of_regular {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace U]
    [SecondCountableTopology U] (s : Set U) (t : Set V) (f : U → V)
    (maps : MapsTo f s t)
    (regular : ∀ x ∈ s, ∃ L : U ≃L[ℂ] V, HasStrictFDerivAt f (L : U →L[ℂ] V) x) :
    dimH s ≤ dimH t := by
  by_contra! h
  obtain ⟨x, hx, hd⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH h
  obtain ⟨_, _, _, sub, lip, mem⟩ := local_lipschitz_cover s t f maps regular x hx
  exact (hd _ mem).not_ge (lip.dimH_image_le.trans (dimH_mono sub))
lemma dim_regular_piece (s : Set (Fin (n+1) → ℂ)) (i : Fin (n+1))
    (p : MvPolynomial (Fin (n+1)) F) :
    dimH {x ∈ s | aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0} ≤
      dimH ((fun x : Fin (n+1) → ℂ => x ∘ i.succAbove) '' s) := by
  refine le_trans ?_ ((LipschitzWith.prodMk_right (0 : ℂ)).dimH_image_le _)
  apply dim_le_of_regular _ _ (fun y => (y ∘ i.succAbove, aeval y p))
  · rintro y ⟨hy, he, _⟩
    exact ⟨y ∘ i.succAbove, ⟨y, hy, rfl⟩, by simp [he]⟩
  · rintro y ⟨_, _, hn⟩
    exact replace_regular i y p hn
lemma affine_bound (F : Type) [Field F] [CharZero F] [Algebra F ℂ]
    [Countable F] (polys : ∀ r : ℕ, Countable (MvPolynomial (Fin r) F))
    (k n : ℕ) (s : Set (Fin n → ℂ))
    (h : ∀ x ∈ s, ∀ e : Fin (k+1) → Fin n, ¬ AlgebraicIndependent F (x ∘ e)) :
    dimH s ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  induction n with
  | zero =>
    rw [dimH_subsingleton (show s.Subsingleton from fun _ _ _ _ => Subsingleton.elim _ _)]
    exact bot_le
  | succ n ih =>
    by_cases hnk : n + 1 ≤ k
    · apply le_trans (dimH_mono (subset_univ s))
      rw [Real.dimH_univ_eq_finrank, finrank_real_of_complex, Module.finrank_pi,
        Fintype.card_fin]
      exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ hnk)
    have hk : k + 1 ≤ n + 1 := lt_of_not_ge hnk
    let := polys (n+1)
    let U (p : MvPolynomial (Fin (n+1)) F) (i : Fin (n+1)) :=
      {x ∈ s | aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0}
    have cover : s ⊆ ⋃ p, ⋃ i, U p i := by
      intro x hx
      have dep : ¬ AlgebraicIndependent F x :=
        fun hxi => h x hx (Fin.castLE hk) (hxi.comp _ (Fin.castLE_injective hk))
      obtain ⟨p, i, hp⟩ := regular_relation x dep
      exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨i, hx, hp⟩⟩
    refine (dimH_mono cover).trans ?_
    rw [dimH_iUnion]
    apply iSup_le
    intro p
    rw [dimH_iUnion]
    apply iSup_le
    intro i
    refine (dim_regular_piece s i p).trans (ih _ ?_)
    rintro _ ⟨x, hx, rfl⟩ e
    exact h x hx (i.succAbove ∘ e)
end SupportDimension
end
section
open Set MvPolynomial
open scoped Topology ENNReal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
namespace SupportDimension
lemma proj_smooth {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 projPt z := by
  have ev (i : Fin (n+1)) : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => w i) :=
    (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℝ] ℂ).contDiff
  have cv (i : Fin (n+1)) : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => star (w i)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (ev i)
  have den : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => ∑ j, w j * star (w j)) :=
    ContDiff.sum fun j _ => (ev j).mul (cv j)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [projPt, div_eq_mul_inv]
  exact ((ev ij.1).mul (cv ij.2)).contDiffAt.mul
    (den.contDiffAt.inv (normSum_ne_zero' hz))
lemma projective_bound (F : Subfield ℂ) [Countable F]
    (polys : ∀ r : ℕ, Countable (MvPolynomial (Fin r) F))
    (k n : ℕ) (S : Set (HSpace n))
    (h : ∀ x ∈ S, ∃ y : Fin (n+1) → ℂ, y ≠ 0 ∧ projPt y = x ∧
      ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e)) :
    dimH S ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  let s := {y : Fin (n+1) → ℂ | y ≠ 0 ∧
    ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e)}
  have hsub : S ⊆ projPt '' s := by
    intro x hx
    obtain ⟨y, hy, he, hdep⟩ := h x hx
    exact ⟨y, ⟨hy, hdep⟩, he⟩
  refine (dimH_mono hsub).trans (le_trans ?_ (affine_bound F polys k (n+1)
    s (fun _ hy => hy.2)))
  apply dimH_image_le_of_locally_lipschitzOn
  intro y hy
  obtain ⟨K, V, hV, lip⟩ := (proj_smooth hy.1).exists_lipschitzOnWith
  exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, lip⟩
lemma normalized_lift {n k : ℕ} {F : Subfield ℂ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0)
    (h : ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
      ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v)) :
    ∃ y : Fin (n+1) → ℂ, y ≠ 0 ∧ projPt y = projPt z ∧
      ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e) := by
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! hzero
    exact hz (funext hzero)
  let y := fun i => z i / z b
  have hy : y = (z b)⁻¹ • z := by
    funext i
    simp [y, div_eq_mul_inv, mul_comm]
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [hy]
    exact smul_ne_zero (inv_ne_zero hb) hz
  · rw [hy, projPt_smul z (inv_ne_zero hb)]
  · intro e he
    apply h b hb (fun j => X (e j))
    simpa only [Function.comp_def, aeval_X, y] using he
end SupportDimension
end
namespace SupportDimension.Facts
open MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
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
lemma exists_smul_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hp : projPt z = projPt w) :
    ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1), w t ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hrel : ∀ i : Fin (n + 1), z i = (z t / w t) * w i := by
    intro i
    have hLw : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * w l = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hLz : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * z l = 0 :=
      OMA.R_wp_hodge_conjecture_R2.dot_eq_zero_of_projPt_eq hz hp.symm _ hLw
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hLz
    rw [div_mul_eq_mul_div, eq_div_iff ht]
    linear_combination hLz
  have hsmul : z = (z t / w t) • w := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hrel i]
  refine ⟨z t / w t, ?_, hsmul⟩
  intro h0
  apply hz
  rw [hsmul, h0, zero_smul]
end SupportDimension.Facts
namespace SupportDimension
open MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open SupportDimension.Facts
variable {L : Type} {m n k : ℕ}
def coneOf (G : Set (HSpace m)) : Set (Fin (m+1) → ℂ) :=
  {z | z ≠ 0 ∧ projPt z ∈ G}
end SupportDimension
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
variable {m d k : ℕ} {S D C : Set (HSpace m)}
lemma small_mono_index (h : SmallSupport m d C) (le : d ≤ k) : SmallSupport m k C := by
  obtain ⟨alg,A,avoid⟩ := h
  have pos (j : Fin (k+1)) : j.val % (d+1) < d+1 := Nat.mod_lt _ (Nat.succ_pos _)
  let B (j : Fin (k+1)) := A ⟨j.val % (d+1),pos j⟩
  refine ⟨alg,B,?_⟩
  intro z hz mem
  obtain ⟨i,hi⟩ := avoid z hz mem
  let j := Fin.castLE (Nat.succ_le_succ le) i
  have eq : B j = A i := by
    apply congrArg A
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact ⟨j,by rw [eq]; exact hi⟩
end SupportDimension
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open scoped ENNReal
variable {m d k : ℕ} {C : Set (HSpace m)}
lemma poly_count (I F : Type) [Countable I] [Field F] [Countable F] :
    Countable (MvPolynomial I F) :=
  Function.Surjective.countable
    (show Function.Surjective (AddMonoidAlgebra.ofCoeff : ((I →₀ ℕ) →₀ F) → MvPolynomial I F)
     from fun p => ⟨p.coeff,rfl⟩)
theorem dim_of_small (small : SmallSupport m k C) : dimH C ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  obtain ⟨F,ct,dep⟩ := coordinates_of_small small
  have : Countable F := ct
  refine projective_bound F (fun r => poly_count (Fin r) F) k m C ?_
  intro x hx
  obtain ⟨_,_,test⟩ := small.1
  obtain ⟨z,hz,rfl,_⟩ := (test x).mp hx
  exact normalized_lift hz (dep z hz hx)
theorem smooth_dim_lower (sm : SmoothProj m d C) : ((2*d : ℕ) : ℝ≥0∞) ≤ dimH C := by
  obtain ⟨x,hx⟩ := sm.2.1.nonempty
  obtain ⟨U,V,g,h,hg,_,vx,img,hc,ret,inj⟩ := sm.2.2 _ hx
  obtain ⟨u,hu,_⟩ := (show x ∈ (fun t => projPt (g t)) '' U by rw [img]; exact ⟨hx,vx⟩)
  have diff (v) (hv : v ∈ U) : DifferentiableAt ℝ (fun t => projPt (g t)) v :=
    ((proj_smooth (hg.2.2 v hv).1).differentiableAt one_ne_zero).comp v
      ((hg.2.1.differentiableAt (hg.1.mem_nhds hv)).restrictScalars ℝ)
  have lower := (chart_dim_le _ h img hc ret diff inj).trans (dimH_mono inter_subset_left)
  rw [Real.dimH_of_mem_nhds (hg.1.mem_nhds hu),finrank_real_of_complex,
    Module.finrank_pi,Fintype.card_fin] at lower
  exact lower
theorem smooth_small_iff (sm : SmoothProj m d C) : SmallSupport m k C ↔ d ≤ k := by
  refine ⟨?_,fun h => small_mono_index (smoothProj_smallSupport sm) h⟩
  intro small
  have le : 2*d ≤ 2*k := Nat.cast_le.mp ((smooth_dim_lower sm).trans (dim_of_small small))
  omega
end SupportDimension
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture
variable {n d : ℕ} {C : Set (HSpace n)}
structure LiftChart (C : Set (HSpace n)) (d : ℕ) where
  U : Set (HChartSpace d)
  V : Set (HSpace n)
  g : HChartSpace d → (Fin (n+1) → ℂ)
  h : HSpace n → HChartSpace d
  lift : HolLiftInto C U g
  op : IsOpen V
  image : (fun u => projPt (g u)) '' U = C ∩ V
  cont : ContinuousOn h (C ∩ V)
  ret : ∀ u ∈ U, h (projPt (g u)) = u
  inj : ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)
end SupportDimension
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open scoped Topology ContDiff
theorem proj_infty {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ projPt z := by
  have ev (i : Fin (n+1)) : ContDiff ℝ ∞ (fun w : Fin (n+1) → ℂ => w i) :=
    (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℝ] ℂ).contDiff
  have cv (i : Fin (n+1)) : ContDiff ℝ ∞ (fun w : Fin (n+1) → ℂ => star (w i)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (ev i)
  have den : ContDiff ℝ ∞ (fun w : Fin (n+1) → ℂ => ∑ j, w j * star (w j)) :=
    ContDiff.sum fun j _ => (ev j).mul (cv j)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [projPt, div_eq_mul_inv]
  exact ((ev ij.1).mul (cv ij.2)).contDiffAt.mul
    (den.contDiffAt.inv (normSum_ne_zero' hz))
variable {n d : ℕ} {X : Set (HSpace n)}
theorem LiftChart.smooth (A : LiftChart X d) {u} (hu : u ∈ A.U) :
    ContDiffAt ℝ ∞ (fun y => projPt (A.g y)) u :=
  (proj_infty (A.lift.2.2 u hu).1).comp u
    ((SmallHodge.finite_hol_smooth A.lift.1 A.lift.2.1).contDiffAt (A.lift.1.mem_nhds hu))
end SupportDimension
namespace SmallHodge
open OMA.S_wp_hodge_conjecture
open scoped ContDiff
variable {q : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem affine_curve (x v : E) (t : ℝ) :
    HasDerivAt (fun y : ℝ => x + y • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add x
end SmallHodge
namespace SmallHodge
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
variable {n : ℕ}
abbrev HomVec (n : ℕ) := Fin (n+1) → ℂ
def matDot (A B : HSpace n) : HSpace n :=
  fun ij => ∑ k, A (ij.1,k) * B (k,ij.2)
def rightVec (A : HSpace n) (z : HomVec n) : HomVec n :=
  fun i => ∑ k, A (i,k) * z k
def leftVec (z : HomVec n) (A : HSpace n) : HomVec n :=
  fun j => ∑ k, star (z k) * A (k,j)
def normMass (z : HomVec n) := ∑ k, z k * star (z k)
theorem dot_rank_right (A : HSpace n) (z : HomVec n) (i j) :
    matDot A (projPt z) (i,j) = rightVec A z i * star (z j) / normMass z := by
  unfold rightVec matDot projPt normMass
  rw [Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  ring
theorem dot_rank_left (A : HSpace n) (z : HomVec n) (i j) :
    matDot (projPt z) A (i,j) = z i * leftVec z A j / normMass z := by
  unfold leftVec matDot projPt normMass
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  ring
theorem proj_right {z : HomVec n} (hz : z ≠ 0) : rightVec (projPt z) z = z := by
  funext i
  have h : rightVec (projPt z) z i = z i * normMass z / normMass z := by
    unfold rightVec projPt normMass
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only
    ring
  exact h.trans (mul_div_cancel_right₀ _ (normSum_ne_zero' hz))
theorem proj_left {z : HomVec n} (hz : z ≠ 0) (j) :
    leftVec z (projPt z) j = star (z j) := by
  have h : leftVec z (projPt z) j = star (z j) * normMass z / normMass z := by
    unfold leftVec projPt normMass
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only
    ring
  exact h.trans (mul_div_cancel_right₀ _ (normSum_ne_zero' hz))
theorem proj_square {z : HomVec n} (hz : z ≠ 0) :
    matDot (projPt z) (projPt z) = projPt z := by
  funext ⟨i,j⟩
  rw [dot_rank_right,proj_right hz]
  rfl
end SmallHodge
namespace SmallHodge
open Filter OMA.S_wp_hodge_conjecture SupportDimension
open scoped Topology ContDiff
variable {n : ℕ} {z : HomVec n}
theorem component_curve {ι : Type} [Fintype ι] {f : ℝ → ι → ℂ} {w : ι → ℂ}
    (d : HasDerivAt f w 0) (i : ι) : HasDerivAt (fun t => f t i) (w i) 0 :=
  (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt _ d
theorem star_curve {f : ℝ → ℂ} {w : ℂ} (d : HasDerivAt f w 0) :
    HasDerivAt (fun t => star (f t)) (star w) 0 :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt _ d
theorem dot_curve {ι : Type} [Fintype ι] {f g : ℝ → ι → ℂ} {v w : ι → ℂ}
    (df : ∀ i, HasDerivAt (fun t => f t i) (v i) 0)
    (dg : ∀ i, HasDerivAt (fun t => g t i) (w i) 0) :
    HasDerivAt (fun t => ∑ i, f t i * g t i)
      ((∑ i, v i * g 0 i) + ∑ i, f 0 i * w i) 0 := by
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (df i).mul (dg i)
theorem proj_curve (nz : z ≠ 0) (w : HomVec n) :
    HasDerivAt (fun t : ℝ => projPt (z+t • w)) (fderiv ℝ projPt z w) 0 := by
  have d : HasFDerivAt projPt (fderiv ℝ projPt z) (z+(0:ℝ) • w) := by
    rw [zero_smul, add_zero]
    exact ((proj_infty nz).differentiableAt (by simp)).hasFDerivAt
  exact d.comp_hasDerivAt 0 (affine_curve z w 0)
theorem dproj_right (nz : z ≠ 0) (w : HomVec n) (i) :
    rightVec (fderiv ℝ projPt z w) z i + rightVec (projPt z) w i = w i := by
  let a := fun t : ℝ => z+t • w
  have zero : a 0 = z := by simp [a]
  have da : HasDerivAt a w 0 := affine_curve z w 0
  have dp : HasDerivAt (projPt ∘ a) (fderiv ℝ projPt z w) 0 := proj_curve nz w
  have h := dot_curve (f := fun t k => projPt (a t) (i,k))
    (g := a) (v := fun k => fderiv ℝ projPt z w (i,k)) (w := w)
    (fun k => component_curve dp (i,k)) (component_curve da)
  rw [zero] at h
  apply h.unique
  apply (component_curve da i).congr_of_eventuallyEq
  filter_upwards [da.continuousAt.eventually_ne (show a 0 ≠ 0 by rwa [zero])] with t ht
  exact congrFun (proj_right ht) i
theorem dproj_left (nz : z ≠ 0) (w : HomVec n) (j) :
    leftVec w (projPt z) j + leftVec z (fderiv ℝ projPt z w) j = star (w j) := by
  let a := fun t : ℝ => z+t • w
  have zero : a 0 = z := by simp [a]
  have da : HasDerivAt a w 0 := affine_curve z w 0
  have dp : HasDerivAt (projPt ∘ a) (fderiv ℝ projPt z w) 0 := proj_curve nz w
  have h := dot_curve (g := fun t k => projPt (a t) (k,j))
    (f := fun t k => star (a t k)) (w := fun k => fderiv ℝ projPt z w (k,j))
    (v := fun k => star (w k)) (fun k => star_curve (component_curve da k))
    (fun k => component_curve dp (k,j))
  rw [zero] at h
  apply h.unique
  apply (star_curve (component_curve da j)).congr_of_eventuallyEq
  filter_upwards [da.continuousAt.eventually_ne (show a 0 ≠ 0 by rwa [zero])] with t ht
  exact proj_left ht j
theorem dproj_square (nz : z ≠ 0) (w : HomVec n) (i j) :
    matDot (fderiv ℝ projPt z w) (projPt z) (i,j) +
    matDot (projPt z) (fderiv ℝ projPt z w) (i,j) = fderiv ℝ projPt z w (i,j) := by
  let a := fun t : ℝ => z+t • w
  have zero : a 0 = z := by simp [a]
  have da : HasDerivAt a w 0 := affine_curve z w 0
  have dp : HasDerivAt (projPt ∘ a) (fderiv ℝ projPt z w) 0 := proj_curve nz w
  have h := dot_curve (g := fun t k => projPt (a t) (k,j))
    (f := fun t k => projPt (a t) (i,k)) (w := fun k => fderiv ℝ projPt z w (k,j))
    (v := fun k => fderiv ℝ projPt z w (i,k)) (fun k => component_curve dp (i,k))
    (fun k => component_curve dp (k,j))
  rw [zero] at h
  apply h.unique
  apply (component_curve dp (i,j)).congr_of_eventuallyEq
  filter_upwards [da.continuousAt.eventually_ne (show a 0 ≠ 0 by rwa [zero])] with t ht
  exact congrFun (proj_square ht) (i,j)
end SmallHodge
namespace SmallHodge
open Complex
open scoped ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem complex_smul_parts (z : ℂ) (v : E) :
    z • v = z.re • v + z.im • (I • v) := by
  conv_lhs => rw [← Complex.re_add_im z,add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
end SmallHodge
namespace SmallHodge
open OMA.S_wp_hodge_conjecture SupportDimension Complex
open scoped ComplexConjugate
variable {n d : ℕ} {z : HomVec n}
theorem action_right_I (A : HSpace n) (w : HomVec n) (i) :
    rightVec A (I • w) i = I * rightVec A w i := by
  unfold rightVec
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
theorem action_left_I (A : HSpace n) (w : HomVec n) (j) :
    leftVec (I • w) A j = -I * leftVec w A j := by
  unfold leftVec
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Pi.smul_apply,smul_eq_mul,star_def,map_mul,conj_I,mul_assoc]
theorem dproj_I (nz : z ≠ 0) (w : HomVec n) :
    fderiv ℝ projPt z (I • w) = I •
      (matDot (fderiv ℝ projPt z w) (projPt z) - matDot (projPt z) (fderiv ℝ projPt z w)) := by
  funext ⟨i,j⟩
  have hr : rightVec (fderiv ℝ projPt z (I • w)) z i = I * rightVec (fderiv ℝ projPt z w) z i := by
    rw [eq_sub_of_add_eq (dproj_right nz (I • w) i),eq_sub_of_add_eq (dproj_right nz w i),
        action_right_I,Pi.smul_apply,smul_eq_mul,mul_sub]
  have hl : leftVec z (fderiv ℝ projPt z (I • w)) j = -I * leftVec z (fderiv ℝ projPt z w) j := by
    rw [eq_sub_of_add_eq' (dproj_left nz (I • w) j),eq_sub_of_add_eq' (dproj_left nz w j),
      action_left_I,Pi.smul_apply,smul_eq_mul,star_def,map_mul,conj_I,mul_sub]
  rw [← dproj_square nz (I • w) i j,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
      dot_rank_right,dot_rank_left,hr,hl,dot_rank_right,dot_rank_left]
  ring
def commutator (P : HSpace n) : HSpace n →ₗ[ℂ] HSpace n where
  toFun A := matDot A P - matDot P A
  map_add' A B := by
    funext ij
    simp only [Pi.add_apply,Pi.sub_apply,matDot,add_mul,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' c A := by
    funext ij
    simp only [Pi.smul_apply,Pi.sub_apply,matDot,smul_eq_mul,RingHom.id_apply,mul_sub,
      Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    · exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
def almostJ (P : HSpace n) : HSpace n →L[ℝ] HSpace n :=
  (I • (commutator P).toContinuousLinearMap).restrictScalars ℝ
def rotate (a : ℂ) (P : HSpace n) : HSpace n →L[ℝ] HSpace n :=
  a.re • ContinuousLinearMap.id ℝ (HSpace n) + a.im • almostJ P
theorem in_coordinates {g : HChartSpace d → HomVec n} {u : HChartSpace d}
    (nz : g u ≠ 0) (dg : DifferentiableAt ℂ g u) (v : HChartSpace d) (a : ℂ) :
    rotate a (projPt (g u)) (fderiv ℝ (fun y => projPt (g y)) u v) =
      fderiv ℝ (fun y => projPt (g y)) u (a • v) := by
  let A := fderiv ℂ g u
  let B := fderiv ℝ projPt (g u)
  have chain : fderiv ℝ (fun y => projPt (g y)) u = B.comp (A.restrictScalars ℝ) :=
    (((proj_infty nz).differentiableAt (by simp)).hasFDerivAt.comp u
      (dg.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [chain]
  change a.re • B (A v) + a.im • almostJ (projPt (g u)) (B (A v)) = B (A (a • v))
  have h : almostJ (projPt (g u)) (B (A v)) = B (I • A v) := (dproj_I nz (A v)).symm
  rw [h,map_smul A,complex_smul_parts a (A v),map_add,map_smul B a.re,map_smul B a.im]
end SmallHodge
namespace SmallHodge.Spectral.Lattice.Frob
open OMA.S_wp_hodge_conjecture Matrix Complex
open scoped Matrix ComplexOrder
variable {n : ℕ}
abbrev Square (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
def arr : HSpace n →ₗ[ℂ] Square n where
  toFun A := Matrix.of fun i j => A (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem inject : Function.Injective (arr (n := n)) :=
  fun _ _ h => funext fun ⟨i,j⟩ => congrArg (fun m => m i j) h
lemma arr_real (s : ℝ) (A : HSpace n) : arr (s • A) = s • arr A := rfl
lemma arr_J (P A : HSpace n) : arr (almostJ P A) =
    I • (arr A * arr P - arr P * arr A) := rfl
lemma arr_proj (z : HomVec n) : (arr (projPt z))ᴴ = arr (projPt z) := by
  ext i j
  change star (z j * star (z i) / (∑ k, z k * star (z k))) =
    z i * star (z j) / (∑ k, z k * star (z k))
  simp only [star_div₀,star_mul,star_star,star_sum]
def pair (A B : HSpace n) : ℝ := ((arr A)ᴴ * arr B).trace.re
lemma pair_sym (A B : HSpace n) : pair A B = pair B A := by
  have e := congrArg Complex.re (trace_conjTranspose ((arr A)ᴴ * arr B))
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,star_def,conj_re] at e
  exact e.symm
lemma pair_pos (A : HSpace n) (h : A ≠ 0) : 0 < pair A A := by
  have ne : arr A ≠ 0 := fun t => h (inject (t.trans (map_zero arr).symm))
  have pos : 0 < ((arr A)ᴴ * arr A).trace :=
    lt_of_le_of_ne (posSemidef_conjTranspose_mul_self _).trace_nonneg
      (Ne.symm (mt trace_conjTranspose_mul_self_eq_zero_iff.mp ne))
  exact (Complex.pos_iff.mp pos).1
def bil (n : ℕ) : HSpace n →ₗ[ℝ] HSpace n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ pair
    (by intros; simp only [pair,map_add,conjTranspose_add,add_mul,trace_add,add_re])
    (by intros; simp only [pair,arr_real,conjTranspose_smul,star_trivial,
      Matrix.smul_mul,trace_smul,smul_re])
    (by intros; simp only [pair,map_add,mul_add,trace_add,add_re])
    (by intros; simp only [pair,arr_real,Matrix.mul_smul,trace_smul,smul_re])
def metric (n : ℕ) : AmbientMetric (HSpace n) where
  B := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (bil n))
  sym := pair_sym
  pos := pair_pos
theorem metric_eq (A B : HSpace n) : (metric n).B A B = pair A B := rfl
lemma J_skew (z : HomVec n) (A B : HSpace n) :
    pair (almostJ (projPt z) A) B = -pair A (almostJ (projPt z) B) := by
  simp only [pair,arr_J,conjTranspose_smul,conjTranspose_sub,conjTranspose_mul,arr_proj,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,star_def,conj_I,neg_smul,neg_mul,trace_neg,neg_re]
  rw [sub_mul,mul_sub,trace_sub,trace_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
    trace_mul_cycle (arr A)ᴴ (arr B) (arr (projPt z))]
end SmallHodge.Spectral.Lattice.Frob
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture SmallHodge
open scoped Topology ContDiff
variable {n d : ℕ} {X : Set (HSpace n)}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : E → HSpace n} {x : E}
def LiftChart.param (A : LiftChart X d) (u : HChartSpace d) := projPt (A.g u)
end SupportDimension
namespace SmallHodge.Spectral.Lattice.Frob
open OMA.S_wp_hodge_conjecture Matrix Complex SupportDimension
open scoped Matrix
variable {n d : ℕ} {X : Set (HSpace n)}
lemma J_param (A : LiftChart X d) {u : HChartSpace d} (hu : u ∈ A.U) (v : HChartSpace d) :
    almostJ (A.param u) (fderiv ℝ A.param u v) = fderiv ℝ A.param u (I • v) := by
  have t := in_coordinates (A.lift.2.2 u hu).1
    ((A.lift.2.1 u hu).differentiableAt (A.lift.1.mem_nhds hu)) v I
  change I.re • fderiv ℝ A.param u v + I.im • almostJ (A.param u) (fderiv ℝ A.param u v) =
    fderiv ℝ A.param u (I • v) at t
  simpa only [I_re,I_im,zero_smul,one_smul,zero_add] using t
lemma J_sq (A : LiftChart X d) {u : HChartSpace d} (hu : u ∈ A.U) (v : HChartSpace d) :
    almostJ (A.param u) (almostJ (A.param u) (fderiv ℝ A.param u v)) =
      -fderiv ℝ A.param u v := by
  rw [J_param A hu,J_param A hu,smul_smul,I_mul_I,neg_one_smul,map_neg]
lemma J_metric (A : LiftChart X d) {u : HChartSpace d} (hu : u ∈ A.U)
    (v w : HChartSpace d) : pair (fderiv ℝ A.param u (I • v)) (fderiv ℝ A.param u (I • w)) =
      pair (fderiv ℝ A.param u v) (fderiv ℝ A.param u w) := by
  rw [← J_param A hu,← J_param A hu]
  have skew : ∀ a b, pair (almostJ (A.param u) a) b =
      -pair a (almostJ (A.param u) b) := J_skew (A.g u)
  rw [skew,J_sq A hu,← metric_eq,← metric_eq,map_neg,neg_neg]
end SmallHodge.Spectral.Lattice.Frob
namespace SmallHodge.Spectral.Lattice
open scoped ContDiff ComplexConjugate
variable {D H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℂ H] {R : Set D}
structure HermitianFamily (R : Set D) (H : Type) [NormedAddCommGroup H]
    [NormedSpace ℂ H] where
  B : D → H → H →ₗ[ℂ] ℂ
  sym : ∀ x ∈ R, ∀ v w, star (B x v w) = B x w v
  pos : ∀ x ∈ R, ∀ v, v ≠ 0 → 0 < (B x v v).re
  reg : ∀ x ∈ R, ∀ v w : D → H, ContDiffAt ℝ ∞ v x → ContDiffAt ℝ ∞ w x →
    ContDiffAt ℝ ∞ (fun y => B y (v y) (w y)) x
namespace HermitianFamily
variable (G : HermitianFamily R H) {x : D} {u v : D → H}
def scale (u : D → H) (x : D) : ℂ := ((Real.sqrt (G.B x (u x) (u x)).re)⁻¹ : ℝ)
def unit (u : D → H) (x : D) := G.scale u x • u x
def coeff (u v : D → H) (x : D) := G.B x (u x) (v x) / G.B x (u x) (u x)
def omitFirst (u v : D → H) (x : D) := v x - G.coeff u v x • u x
lemma diag (hx : x ∈ R) (a : H) : ((G.B x a a).re : ℂ) = G.B x a a := by
  have h := congrArg Complex.im (G.sym x hx a a)
  simp only [Complex.star_def,Complex.conj_im] at h
  apply Complex.ext
  · rfl
  rw [Complex.ofReal_im]
  linarith
lemma star_first (hx : x ∈ R) (a b : H) (t : ℂ) :
    G.B x (t • a) b = star t * G.B x a b := by
  rw [← G.sym x hx b _,map_smul,smul_eq_mul,star_mul,G.sym x hx b a,mul_comm]
lemma nz (hx : x ∈ R) {a : H} (e : a ≠ 0) : G.B x a a ≠ 0 := by
  rw [← G.diag hx]
  exact Complex.ofReal_ne_zero.mpr (G.pos x hx a e).ne'
lemma reg_unit (hx : x ∈ R) (s : ContDiffAt ℝ ∞ u x) (e : u x ≠ 0) :
    ContDiffAt ℝ ∞ (G.unit u) x := by
  have hp := G.pos x hx _ e
  have h := Complex.reCLM.contDiff.contDiffAt.comp x (G.reg _ hx u u s s)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x
    ((h.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne')).smul s
lemma normalized (hx : x ∈ R) (e : u x ≠ 0) :
    G.B x (G.unit u x) (G.unit u x) = 1 := by
  have pos := G.pos x hx _ e
  have t : (G.scale u x) ^ 2 * G.B x (u x) (u x) = 1 := by
    rw [scale,← Complex.ofReal_pow,inv_pow,Real.sq_sqrt pos.le,
      Complex.ofReal_inv,G.diag hx,inv_mul_cancel₀ (G.nz hx e)]
  rw [unit,G.star_first hx,map_smul,smul_eq_mul,← mul_assoc,scale,Complex.star_def,
    Complex.conj_ofReal,← pow_two]
  exact t
lemma reg_tail (hx : x ∈ R) (s : ContDiffAt ℝ ∞ u x) (t : ContDiffAt ℝ ∞ v x) (e : u x ≠ 0) :
    ContDiffAt ℝ ∞ (G.omitFirst u v) x :=
  by
    unfold omitFirst coeff
    simp only [div_eq_mul_inv]
    exact t.sub (((G.reg _ hx u v s t).mul ((G.reg _ hx u u s s).inv (G.nz hx e))).smul s)
lemma perp_tail (hx : x ∈ R) (e : u x ≠ 0) :
    G.B x (u x) (G.omitFirst u v x) = 0 := by
  rw [omitFirst,map_sub,map_smul,smul_eq_mul,coeff,div_mul_cancel₀ _ (G.nz hx e),sub_self]
lemma tail_indep {m : ℕ} {p : Fin (m+1) → D → H}
    (h : LinearIndependent ℂ (fun i => p i x)) :
    LinearIndependent ℂ (fun i : Fin m => G.omitFirst (p 0) (p i.succ) x) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let a := ∑ j, c j * G.coeff (p 0) (p j.succ) x
  let b : Fin (m+1) → ℂ := Fin.cons (-a) c
  have t : ∑ j, b j • p j x = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [b,Fin.cons_zero,Fin.cons_succ,neg_smul,a,Finset.sum_smul]
    simp only [omitFirst,smul_sub,smul_smul,Finset.sum_sub_distrib] at hc
    rwa [add_comm,← sub_eq_add_neg]
  exact (Fintype.linearIndependent_iff.mp h) b t i.succ
end HermitianFamily
end SmallHodge.Spectral.Lattice
namespace SmallHodge.Spectral.Lattice.Frob
open OMA.S_wp_hodge_conjecture SupportDimension Complex
open scoped ContDiff
variable {n d : ℕ} {X : Set (HSpace n)}
def complexify {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (l : H →L[ℝ] ℝ) : H →ₗ[ℂ] ℂ where
  toFun v := ⟨l v,-l (I • v)⟩
  map_add' a b := by apply Complex.ext <;> simp [smul_add,add_comm]
  map_smul' a v := by
    rw [smul_comm I a,complex_smul_parts a v,complex_smul_parts a (I • v),
      ← mul_smul,I_mul_I,neg_one_smul]
    apply Complex.ext <;>
      simp only [RingHom.id_apply,map_add,map_smul,map_neg,smul_eq_mul,mul_re,mul_im] <;> ring
variable (A : LiftChart X d)
def linear (x v : HChartSpace d) :=
  ((metric n).B (fderiv ℝ A.param x v)).comp (fderiv ℝ A.param x)
lemma linear_sym {x} (hx : x ∈ A.U) (v w) :
    linear A x v (I • w) = - linear A x w (I • v) := by
  change pair (fderiv ℝ A.param x v) (fderiv ℝ A.param x (I • w)) =
    -pair (fderiv ℝ A.param x w) (fderiv ℝ A.param x (I • v))
  rw [pair_sym,← J_param A hx,← J_param A hx]
  exact J_skew (A.g x) _ _
lemma linear_reg {x} (hx : x ∈ A.U) {v w : HChartSpace d → HChartSpace d}
    (s : ContDiffAt ℝ ∞ v x) (t : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (fun y => linear A y (v y) (w y)) x := by
  have D : ContDiffAt ℝ ∞ (fderiv ℝ A.param) x :=
    (show ContDiffAt ℝ ∞ A.param x from A.smooth hx).fderiv_right (by simp)
  exact ((metric n).B.contDiff.contDiffAt.comp x (D.clm_apply s)).clm_apply (D.clm_apply t)
def hermitian : HermitianFamily A.U (HChartSpace d) where
  B x v := complexify (linear A x v)
  sym x hx v w := by
    apply Complex.ext
    · exact pair_sym _ _
    change - -linear A x v (I • w) = -linear A x w (I • v)
    rw [neg_neg,linear_sym A hx]
  pos x hx v h := (metric n).pos _ (fun e => h
    (A.inj _ hx (e.trans (map_zero (fderiv ℝ A.param x)).symm)))
  reg x hx v w s t := by
    have r := linear_reg A hx s t
    have i := linear_reg A hx s ((contDiffAt_const (c := I)).smul t)
    let a := fun y => linear A y (v y) (w y)
    let b := fun y => -linear A y (v y) (I • w y)
    have e : (fun y => complexify (linear A y (v y)) (w y)) =
        (fun y => (a y : ℂ) + (b y : ℂ) * I) := by
      funext y
      exact (Complex.re_add_im _).symm
    rw [e]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x r).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp x i.neg).mul contDiffAt_const)
end SmallHodge.Spectral.Lattice.Frob
namespace SmallHodge.Spectral.Lattice
open scoped ContDiff ComplexConjugate
variable {D H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℂ H] {R : Set D}
namespace HermitianFamily
variable (G : HermitianFamily R H)
theorem frame (m : ℕ) (p : Fin m → D → H) (W : D → Submodule ℂ H)
    (s : ∀ x ∈ R, ∀ i, ContDiffAt ℝ ∞ (p i) x)
    (h : ∀ x ∈ R, LinearIndependent ℂ (fun i => p i x))
    (w : ∀ x ∈ R, ∀ i, p i x ∈ W x) :
    ∃ e : Fin m → D → H,
      (∀ x ∈ R, ∀ i, ContDiffAt ℝ ∞ (e i) x) ∧
      (∀ x ∈ R, ∀ i, e i x ∈ W x) ∧
      (∀ x ∈ R, ∀ i j, G.B x (e i x) (e j x) = if i = j then 1 else 0) := by
  induction m generalizing W with
  | zero =>
    exact ⟨p,s,w,fun _ _ i => Fin.elim0 i⟩
  | succ m ih =>
    let a := p 0
    let b := fun i : Fin m => G.omitFirst a (p i.succ)
    let U := fun x => W x ⊓ LinearMap.ker (G.B x (a x))
    have nz : ∀ x ∈ R, a x ≠ 0 := fun x hx => (h x hx).ne_zero 0
    have sb : ∀ x ∈ R, ∀ i, ContDiffAt ℝ ∞ (b i) x :=
      fun x hx i => G.reg_tail hx (s _ hx _) (s _ hx _) (nz x hx)
    have ib : ∀ x ∈ R, LinearIndependent ℂ (fun i => b i x) :=
      fun _ hx => G.tail_indep (h _ hx)
    have wb : ∀ x ∈ R, ∀ i, b i x ∈ U x := by
      intro x hx i
      exact ⟨(W x).sub_mem (w x hx i.succ) ((W x).smul_mem _ (w x hx 0)),
        LinearMap.mem_ker.mpr (G.perp_tail hx (nz x hx))⟩
    obtain ⟨t,st,wt,tt⟩ := ih b U sb ib wb
    have cross : ∀ x ∈ R, ∀ i, G.B x (G.unit a x) (t i x) = 0 := by
      intro x hx i
      have k : G.B x (a x) (t i x) = 0 := (wt _ hx i).2
      rw [unit,G.star_first hx,k,mul_zero]
    refine ⟨Fin.cons (G.unit a) t,?_,?_,?_⟩
    · intro x hx i
      cases i using Fin.cases with
      | zero => exact G.reg_unit hx (s _ hx _) (nz x hx)
      | succ j => exact st x hx j
    · intro x hx i
      cases i using Fin.cases with
      | zero => exact (W x).smul_mem _ (w x hx 0)
      | succ j => exact (wt _ hx j).1
    · intro x hx i j
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simpa using G.normalized hx (u := a) (nz x hx)
        | succ j => simpa [Ne.symm (Fin.succ_ne_zero j)] using cross x hx j
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          rw [← G.sym x hx]
          simp [cross x hx]
        | succ j => simpa using tt x hx i j
theorem standard (m : ℕ) (F : HermitianFamily R (Fin m → ℂ)) :
    ∃ e : Fin m → D → (Fin m → ℂ),
      (∀ x ∈ R, ∀ i, ContDiffAt ℝ ∞ (e i) x) ∧
      (∀ x ∈ R, ∀ i j, F.B x (e i x) (e j x) = if i = j then 1 else 0) := by
  obtain ⟨e,s,_,h⟩ := F.frame m (fun i _ => Pi.basisFun ℂ (Fin m) i) (fun _ => ⊤)
    (fun _ _ _ => contDiffAt_const) (fun _ _ => (Pi.basisFun ℂ (Fin m)).linearIndependent)
    (fun _ _ _ => Submodule.mem_top)
  exact ⟨e,s,h⟩
end HermitianFamily
end SmallHodge.Spectral.Lattice
namespace SmallHodge.Exterior
open Matrix
open scoped Matrix
variable {ι Y : Type} [LinearOrder ι] [Fintype ι] [Fintype Y]
structure Planes (Y ι : Type) where
  indices : Y ⊕ Y ≃ ι
namespace Planes
variable (P : Planes Y ι)
def left (y : Y) := P.indices (Sum.inl y)
def right (y : Y) := P.indices (Sum.inr y)
end Planes
end SmallHodge.Exterior
namespace SmallHodge.Spectral.Lattice
open OMA.S_wp_hodge_conjecture SupportDimension Complex
open SmallHodge.Exterior
open scoped ContDiff
variable {n d : ℕ} {X : Set (HSpace n)}
def paired (d : ℕ) : Planes (Fin d) (Fin (2*d)) :=
  ⟨finSumFinEquiv.trans (finCongr (two_mul d).symm)⟩
structure UnitaryChart (A : LiftChart X d) where
  e : Fin (2*d) → HChartSpace d → HChartSpace d
  reg : ∀ x ∈ A.U, ∀ i, ContDiffAt ℝ ∞ (e i) x
  pair : ∀ i x, e ((paired d).right i) x = I • e ((paired d).left i) x
  orth : ∀ x ∈ A.U, ∀ i j,
    Frob.linear A x (e i x) (e j x) = if i = j then 1 else 0
namespace UnitaryChart
theorem exists_frame (A : LiftChart X d) : Nonempty (UnitaryChart A) := by
  let p := (paired d).indices
  obtain ⟨w,s,g⟩ := HermitianFamily.standard d (Frob.hermitian A)
  let u : Fin d ⊕ Fin d → HChartSpace d → HChartSpace d :=
    Sum.elim w (fun i y => I • w i y)
  have real (x) (hx : x ∈ A.U) (i j) :
      Frob.linear A x (w i x) (w j x) = if i = j then 1 else 0 := by
    have h := congrArg Complex.re (g x hx i j)
    split_ifs at * <;> exact h
  have cross (x) (hx : x ∈ A.U) (i j) :
      Frob.linear A x (w i x) (I • w j x) = 0 := by
    have h := congrArg Complex.im (g x hx i j)
    have h' : -Frob.linear A x (w i x) (I • w j x) = 0 := by
      split_ifs at h <;> exact h
    exact neg_eq_zero.mp h'
  refine ⟨⟨u ∘ p.symm,?_,?_,?_⟩⟩
  · intro x hx i
    obtain ⟨j,rfl⟩ := p.surjective i
    rw [Function.comp_apply,p.symm_apply_apply]
    cases j with
    | inl j => exact s _ hx j
    | inr j => exact (contDiffAt_const (c := I)).smul (s _ hx j)
  · intro i x
    change u (p.symm (p (Sum.inr i))) x = I • u (p.symm (p (Sum.inl i))) x
    rw [p.symm_apply_apply,p.symm_apply_apply]
    rfl
  · intro x hx i j
    obtain ⟨i,rfl⟩ := p.surjective i
    obtain ⟨j,rfl⟩ := p.surjective j
    simp only [Function.comp_apply,p.symm_apply_apply,p.injective.eq_iff]
    cases i with
    | inl i =>
      cases j with
      | inl j => simpa [u] using real x hx i j
      | inr j => simpa [u] using cross x hx i j
    | inr i =>
      cases j with
      | inl j =>
        simp only [reduceCtorEq,if_false]
        exact (Frob.pair_sym _ _).trans (cross x hx j i)
      | inr j =>
        simp only [Sum.inr.injEq]
        exact (Frob.J_metric A hx (w i x) (w j x)).trans (real x hx i j)
end UnitaryChart
end SmallHodge.Spectral.Lattice
namespace SmallHodge.Spectral.Lattice
open Set Filter SupportDimension OMA.S_wp_hodge_conjecture
open scoped Topology ContDiff
variable {n d : ℕ} {X : Set (HSpace n)}
def realChart (d : ℕ) : V (2*d) ≃L[ℝ] HChartSpace d := by
  apply ContinuousLinearEquiv.ofFinrankEq
  rw [finrank_real_of_complex (HChartSpace d),Module.finrank_pi,Module.finrank_pi,
    Fintype.card_fin,Fintype.card_fin]
end SmallHodge.Spectral.Lattice
namespace SmallHodge.Spectral.Lattice
open Set Metric Filter SupportDimension OMA.S_wp_hodge_conjecture
open scoped Topology ContDiff
variable {n d : ℕ} {X : Set (HSpace n)}
structure Zoom (d : ℕ) where
  u : HChartSpace d
  r : ℝ
  pos : 0 < r
namespace Zoom
variable (Z : Zoom d)
def toChart (v : V (2*d)) := Z.u + realChart d (Z.r • (v-mid (2*d)))
def realCoord (z : HChartSpace d) := mid (2*d) + Z.r⁻¹ • (realChart d).symm (z-Z.u)
lemma left (v) : Z.realCoord (Z.toChart v) = v := by
  simp [realCoord,toChart,inv_smul_smul₀ Z.pos.ne']
lemma right (z) : Z.toChart (Z.realCoord z) = z := by
  simp [realCoord,toChart,smul_inv_smul₀ Z.pos.ne']
lemma smooth : ContDiff ℝ ∞ Z.toChart :=
  by unfold toChart; fun_prop
lemma inv_smooth : ContDiff ℝ ∞ Z.realCoord :=
  by unfold realCoord; fun_prop
end Zoom
structure ProjectiveGrid (X : Set (HSpace n)) (d : ℕ) where
  grid : Grid X (2*d)
  chart : LiftChart X d
  zoom : Zoom d
  inside : MapsTo zoom.toChart (room (2*d)) chart.U
  model : ∀ v ∈ room (2*d), grid.F v = chart.param (zoom.toChart v)
end SmallHodge.Spectral.Lattice
namespace SmallHodge.Spectral.Lattice
open OMA.S_wp_hodge_conjecture SupportDimension Complex
open SmallHodge.Exterior
open scoped ContDiff
variable {n d : ℕ} {X : Set (HSpace n)}
open Filter Metric
open scoped Topology
lemma Zoom.deriv (Z : Zoom d) (v : V (2*d)) (a : HChartSpace d) :
    fderiv ℝ Z.toChart v (fderiv ℝ Z.realCoord (Z.toChart v) a) = a := by
  have t : Z.toChart ∘ Z.realCoord = id := funext Z.right
  have h := congrArg (fun f => fderiv ℝ f (Z.toChart v)) t
  rw [fderiv_comp _
    (Z.smooth.differentiable (by simp) _) (Z.inv_smooth.differentiable (by simp) _),
    Z.left, fderiv_id] at h
  exact congrArg (fun f => f a) h
namespace ProjectiveGrid
variable (A : ProjectiveGrid X d)
lemma model_deriv {x} (hx : x ∈ room (2*d)) (v : V (2*d)) :
    fderiv ℝ A.grid.F x v =
      fderiv ℝ A.chart.param (A.zoom.toChart x) (fderiv ℝ A.zoom.toChart x v) := by
  have e : A.grid.F =ᶠ[𝓝 x] A.chart.param ∘ A.zoom.toChart :=
    (isOpen_ball.eventually_mem hx).mono A.model
  have diff : DifferentiableAt ℝ A.chart.param (A.zoom.toChart x) :=
    (A.chart.smooth (A.inside hx)).differentiableAt (by simp)
  rw [e.fderiv_eq,fderiv_comp _ diff
    (A.zoom.smooth.differentiable (by simp) _)]
  rfl
def chosen : UnitaryChart A.chart := Classical.choice (UnitaryChart.exists_frame _)
def frameVec (i : Fin (2*d)) (x : V (2*d)) :=
  fderiv ℝ A.zoom.realCoord (A.zoom.toChart x) (A.chosen.e i (A.zoom.toChart x))
lemma into_chart {x} (hx : x ∈ room (2*d)) (i) :
    fderiv ℝ A.grid.F x (A.frameVec i x) =
      fderiv ℝ A.chart.param (A.zoom.toChart x) (A.chosen.e i (A.zoom.toChart x)) := by
  rw [A.model_deriv hx,frameVec,A.zoom.deriv]
def frame : GridFrame A.grid (Frob.metric n) where
  w := A.frameVec
  reg i x hx :=
    ((A.zoom.inv_smooth.fderiv_right (m := ∞) (by simp)).comp A.zoom.smooth).contDiffAt.clm_apply
      ((A.chosen.reg _ (A.inside hx) i).comp _ A.zoom.smooth.contDiffAt)
  orth x hx i j := by
    rw [A.into_chart hx,A.into_chart hx]
    exact A.chosen.orth _ (A.inside hx) i j
end ProjectiveGrid
end SmallHodge.Spectral.Lattice
namespace SmallHodge.Spectral.Lattice
open OMA.S_wp_hodge_conjecture SupportDimension Complex
open SmallHodge.Exterior
open scoped ContDiff
variable {n d : ℕ} {X : Set (HSpace n)}
open Filter Metric
open scoped Topology
variable {q : ℕ}
open GridFrame
namespace ProjectiveGrid
variable (A B : ProjectiveGrid X d) (f : HSpace n [⋀^Fin (q+2)]→L[ℝ] ℂ)
def pairLower (x : V (2*d)) : HSpace n [⋀^Fin q]→L[ℝ] ℂ :=
  ∑ j, twice f (A.frame.tangent ((paired d).left j) x)
    (A.frame.tangent ((paired d).right j) x)
end ProjectiveGrid
end SmallHodge.Spectral.Lattice
namespace SmallHodge.Spectral.Lattice
open scoped Matrix ContDiff
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}
namespace Grid
variable (A B : Grid X d) (g : AmbientMetric E)
def derivative (x : V d) := LinearMap.toMatrix' (fderiv ℝ (A.change B) x).toLinearMap
lemma derivative_apply (x : V d) (i j) :
    A.derivative B x i j = fderiv ℝ (A.change B) x (axis j) i := rfl
end Grid
end SmallHodge.Spectral.Lattice
namespace SmallHodge
open OMA.S_wp_hodge_conjecture ContinuousAlternatingMap
open scoped ContDiff
variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B] {q : ℕ}
theorem finite_form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (q : ℕ) :
    FiniteDimensional ℝ (E [⋀^Fin q]→L[ℝ] ℂ) := by
  induction q with
  | zero =>
    let L := constOfIsEmptyLIE ℝ E ℂ (Fin 0)
    exact FiniteDimensional.of_injective L.symm.toLinearEquiv.toLinearMap L.symm.injective
  | succ q ih =>
    let L := curryLeftLI (𝕜 := ℝ) (E := E) (F := ℂ) (n := q)
    exact FiniteDimensional.of_injective L.toLinearMap L.injective
end SmallHodge
namespace SmallHodge
open Set OMA.S_wp_hodge_conjecture
open scoped ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
abbrev Bil (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℂ
end SmallHodge
namespace SmallHodge
open MvPolynomial OMA.S_wp_hodge_conjecture SupportDimension
namespace Padding
variable {n : ℕ} {Y : Set (HSpace n)}
lemma rep_of_mem (alg : ProjAlg n Y) {P} (h : P ∈ Y) :
    ∃ z : HomVec n, z ≠ 0 ∧ projPt z = P := by
  obtain ⟨_,_,eq⟩ := alg
  obtain ⟨z,hz,he,_⟩ := (eq _).mp h
  exact ⟨z,hz,he⟩
end Padding
end SmallHodge
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open MvPolynomial
def front (t : ℂ) (z : HomVec k) : HomVec (k+1) := Fin.cons t z
end SmallHodge.Branch
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
abbrev SegreIndex (r n m : ℕ) := Fin (r+1) × Fin (n+1) ≃ Fin (m+1)
variable (e : SegreIndex r n m)
def pairIndex : SegreIndex n r m := (Equiv.prodComm _ _).trans e
def tensor (x : HomVec r) (y : HomVec n) : HomVec m :=
  fun i => x (e.symm i).1 * y (e.symm i).2
lemma tensor_apply (x : HomVec r) (y : HomVec n) (l i) :
    tensor e x y (e (l,i)) = x l * y i := by simp [tensor]
lemma tensor_ne {x : HomVec r} {y : HomVec n} (hx : x ≠ 0) (hy : y ≠ 0) :
    tensor e x y ≠ 0 := by
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  intro h
  apply mul_ne_zero (show x l ≠ 0 from hl) (show y i ≠ 0 from hi)
  rw [← tensor_apply e,h,Pi.zero_apply]
def traceFn (P : HSpace m) : HSpace n :=
  fun ij => ∑ k, P (e (k,ij.1),e (k,ij.2))
lemma traceFn_smooth : ContDiff ℝ ∞ (traceFn e) := by
  apply contDiff_pi.mpr
  intro ij
  exact ContDiff.sum fun k _ =>
    (ContinuousLinearMap.proj (e (k,ij.1),e (k,ij.2)) : HSpace m →L[ℝ] ℂ).contDiff
def traceMatrix : C(HSpace m,HSpace n) := ⟨traceFn e,(traceFn_smooth e).continuous⟩
lemma tensor_norm_sum (x : HomVec r) (y : HomVec n) (a : HomVec m)
    (h : ∀ i j, a (e (i,j)) = x i * y j) :
    (∑ k, a k * star (a k)) = (∑ i, x i * star (x i)) * (∑ j, y j * star (y j)) := by
  rw [← Equiv.sum_comp e (fun k => a k * star (a k)),Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [h,star_mul']
  ring
lemma trace_point (x : HomVec r) (y : HomVec n) (a : HomVec m)
    (nx : x ≠ 0) (h : ∀ i j, a (e (i,j)) = x i * y j) :
    traceMatrix e (projPt a) = projPt y := by
  funext ij
  change (∑ i, a (e (i,ij.1)) * star (a (e (i,ij.2))) /
    (∑ k, a k * star (a k))) = y ij.1 * star (y ij.2) / (∑ j, y j * star (y j))
  have hn : (∑ i, a (e (i,ij.1)) * star (a (e (i,ij.2)))) =
      (∑ i, x i * star (x i)) * (y ij.1 * star (y ij.2)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [h,h,star_mul']
    ring
  rw [← Finset.sum_div,hn,tensor_norm_sum e x y a h,mul_div_mul_left _ _ (normSum_ne_zero' nx)]
end SmallHodge.Padding
section
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
variable (e : SegreIndex r n m)
def kron : C(HSpace r × HSpace n,HSpace m) where
  toFun t ij := t.1 ((e.symm ij.1).1,(e.symm ij.2).1) * t.2 ((e.symm ij.1).2,(e.symm ij.2).2)
  continuous_toFun := by
    apply continuous_pi
    intro ij
    exact ((continuous_apply _).comp continuous_fst).mul ((continuous_apply _).comp continuous_snd)
lemma tensor_proj (x : HomVec r) (y : HomVec n) :
    projPt (tensor e x y) = kron e (projPt x,projPt y) := by
  funext ij
  change tensor e x y ij.1 * star (tensor e x y ij.2) /
    (∑ i, tensor e x y i * star (tensor e x y i)) = _
  rw [tensor_norm_sum e x y _ (tensor_apply e x y)]
  simp only [kron,ContinuousMap.coe_mk,projPt,tensor,star_mul',div_mul_div_comm]
  ring
end SmallHodge.Padding
end
namespace SmallHodge.Normal.Pencil
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension SmallHodge.Branch
variable {d : ℕ}
namespace Frame
lemma first (z : HomVec d) (a : ℂ) : front a z 0 = a := rfl
end Frame
end SmallHodge.Normal.Pencil
open SmallHodge.Padding (SegreIndex traceMatrix)
namespace SmallHodge
open OMA.S_wp_hodge_conjecture
open SupportDimension
open OMA.R_wp_hodge_conjecture_R2
variable {m n j k r : ℕ} {S D : Set (HSpace m)} {X : Set (HSpace n)}
def SegreRows (e : SegreIndex r n m) (S : Set (HSpace m)) : Prop :=
  ∀ z ∈ coneOf S, ∃ (x : Fin (r+1) → ℂ) (y : Fin (n+1) → ℂ),
    x ≠ 0 ∧ y ≠ 0 ∧ ∀ l i, z (e (l,i)) = x l * y i
end SmallHodge
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
variable (e : SegreIndex r n m)
def product (X : Set (HSpace r)) (Y : Set (HSpace n)) := kron e '' (X ×ˢ Y)
lemma pair_traces (xalg : ProjAlg r X) (yalg : ProjAlg n Y)
    {P Q} (p : P ∈ X) (q : Q ∈ Y) :
    traceMatrix (pairIndex e) (kron e (P,Q)) = P ∧ traceMatrix e (kron e (P,Q)) = Q := by
  obtain ⟨x,hx,rfl⟩ := rep_of_mem xalg p
  obtain ⟨y,hy,rfl⟩ := rep_of_mem yalg q
  rw [← tensor_proj]
  refine ⟨trace_point (pairIndex e) y x _ hy ?_,trace_point e x y _ hx (tensor_apply e x y)⟩
  intro i j
  exact (tensor_apply e x y j i).trans (mul_comm _ _)
lemma product_mem (xalg : ProjAlg r X) (yalg : ProjAlg n Y)
    {P} (h : P ∈ product e X Y) :
    traceMatrix (pairIndex e) P ∈ X ∧ traceMatrix e P ∈ Y ∧
    kron e (traceMatrix (pairIndex e) P,traceMatrix e P) = P := by
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ := h
  obtain ⟨a,b⟩ := pair_traces e xalg yalg hu hv
  rw [a,b]
  exact ⟨hu,hv,rfl⟩
end SmallHodge.Padding
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
open MvPolynomial
variable (e : SegreIndex r n m)
abbrev Eqns (m : ℕ) := Set (MvPolynomial (Fin (m+1)) ℂ)
def minorEq (l t : Fin (r+1)) (i j : Fin (n+1)) : MvPolynomial (Fin (m+1)) ℂ :=
  MvPolynomial.X (e (l,i)) * MvPolynomial.X (e (t,j)) -
    MvPolynomial.X (e (l,j)) * MvPolynomial.X (e (t,i))
def conditions (A : Eqns r) (B : Eqns n) : Eqns m :=
  {p | (∃ l t i j, p = minorEq e l t i j) ∨
    (∃ i, ∃ f ∈ A, p = rename (fun l => e (l,i)) f) ∨
    (∃ l, ∃ f ∈ B, p = rename (fun i => e (l,i)) f)}
def pureEqns (A : Eqns m) : Prop := ∀ f ∈ A, ∃ t, f.IsHomogeneous t
variable {A : Eqns r} {B : Eqns n} (ha : pureEqns A) (hb : pureEqns B)
include ha hb in
lemma homogeneous : pureEqns (conditions e A B) := by
  rintro _ (⟨l,t,i,j,rfl⟩|⟨i,f,hf,rfl⟩|⟨l,f,hf,rfl⟩)
  · exact ⟨1+1,((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)).sub
      ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))⟩
  · obtain ⟨d,h⟩ := ha f hf
    exact ⟨d,h.rename_isHomogeneous⟩
  · obtain ⟨d,h⟩ := hb f hf
    exact ⟨d,h.rename_isHomogeneous⟩
include ha hb in
lemma vanish_tensor {x : HomVec r} {y : HomVec n}
    (p : ∀ f ∈ A, eval x f = 0) (q : ∀ f ∈ B, eval y f = 0) :
    ∀ f ∈ conditions e A B, eval (tensor e x y) f = 0 := by
  rintro _ (⟨l,t,i,j,rfl⟩|⟨i,f,hf,rfl⟩|⟨l,f,hf,rfl⟩)
  · simp only [minorEq,map_sub,map_mul,eval_X,tensor_apply]
    ring
  · have eq : tensor e x y ∘ (fun l => e (l,i)) = y i • x :=
      funext fun l => (tensor_apply e x y l i).trans (mul_comm _ _)
    obtain ⟨d,h⟩ := ha f hf
    rw [eval_rename,eq,Facts.eval_smul h,p f hf,mul_zero]
  · have eq : tensor e x y ∘ (fun i => e (l,i)) = x l • y := funext (tensor_apply e x y l)
    obtain ⟨d,h⟩ := hb f hf
    rw [eval_rename,eq,Facts.eval_smul h,q f hf,mul_zero]
end SmallHodge.Padding
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
open MvPolynomial
variable (e : SegreIndex r n m)
lemma recover_tensor {A : Eqns r} {B : Eqns n}
    {z : HomVec m} (hz : z ≠ 0) (h : ∀ f ∈ conditions e A B, eval z f = 0) :
    ∃ (x : HomVec r) (y : HomVec n), x ≠ 0 ∧ y ≠ 0 ∧
      (∀ f ∈ A, eval x f = 0) ∧ (∀ g ∈ B, eval y g = 0) ∧ projPt (tensor e x y) = projPt z := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hz
  obtain ⟨⟨l,i⟩,rfl⟩ := e.surjective a
  have nz : z (e (l,i)) ≠ 0 := ha
  let x := z ∘ (fun t => e (t,i))
  let y := z ∘ (fun j => e (l,j))
  refine ⟨x,y,fun eq => nz (congrFun eq l),fun eq => nz (congrFun eq i),?_,?_,?_⟩
  · intro f hf
    exact (eval_rename (fun t => e (t,i)) z f).symm.trans (h _ (.inr (.inl ⟨i,f,hf,rfl⟩)))
  · intro g hg
    exact (eval_rename (fun j => e (l,j)) z g).symm.trans (h _ (.inr (.inr ⟨l,g,hg,rfl⟩)))
  · have eq : tensor e x y = z (e (l,i)) • z := by
      funext a
      obtain ⟨⟨t,j⟩,rfl⟩ := e.surjective a
      have p := h _ (.inl ⟨l,t,i,j,rfl⟩)
      simp only [minorEq,map_sub,map_mul,eval_X] at p
      rw [tensor_apply,mul_comm]
      exact (sub_eq_zero.mp p).symm
    rw [eq,projPt_smul z nz]
theorem product_alg (ax : ProjAlg r X) (ay : ProjAlg n Y) : ProjAlg m (product e X Y) := by
  obtain ⟨A,hA,vA⟩ := ax
  obtain ⟨B,hB,vB⟩ := ay
  refine ⟨conditions e A B,homogeneous e hA hB,?_⟩
  intro P
  constructor
  · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    obtain ⟨x,nx,rfl,ex⟩ := (vA _).mp hu
    obtain ⟨y,ny,rfl,ey⟩ := (vB _).mp hv
    exact ⟨tensor e x y,tensor_ne e nx ny,tensor_proj e x y,vanish_tensor e hA hB ex ey⟩
  · rintro ⟨z,hz,rfl,eq⟩
    obtain ⟨x,y,nx,ny,ex,ey,he⟩ := recover_tensor e hz eq
    exact ⟨(projPt x,projPt y),⟨(vA _).mpr ⟨x,nx,rfl,ex⟩,(vB _).mpr ⟨y,ny,rfl,ey⟩⟩,
      (tensor_proj e x y).symm.trans he⟩
theorem rows (ax : ProjAlg r X) (ay : ProjAlg n Y) : SegreRows e (product e X Y) := by
  rintro z ⟨hz,⟨u,v⟩,⟨hu,hv⟩,eq⟩
  obtain ⟨x,nx,rfl⟩ := rep_of_mem ax hu
  obtain ⟨y,ny,rfl⟩ := rep_of_mem ay hv
  obtain ⟨c,nc,he⟩ := Facts.exists_smul_of_projPt_eq hz (tensor_ne e nx ny)
    (eq.symm.trans (tensor_proj e x y).symm)
  refine ⟨c • x,y,smul_ne_zero nc nx,ny,?_⟩
  intro l i
  rw [he,Pi.smul_apply,tensor_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]
end SmallHodge.Padding
end
end

-- Flags
section
open RouteEight.Bertini OMA.S_wp_hodge_conjecture Set Filter MeasureTheory SharpPencil
theorem OMA.flags : OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n j X sm pos
  letI : MeasurableSpace (Row (n+1)) := borel _
  letI : BorelSpace (Row (n+1)) := ⟨rfl⟩
  obtain ⟨B,b⟩ := good_row sm
  have sd := smooth_cut sm (by omega) b
  obtain ⟨A,⟨E,fin,reg⟩,ta⟩ := ((pencil_ae sm b).and (transverse_ae sd)).exists
  refine ⟨cut X B,coefficients A,coefficients B,cut_sub X B,
    (SupportDimension.smooth_small_iff sd).mpr le_rfl,sd,⟨E,fin,?_⟩,?_,?_⟩
  · intro t ht
    have st := smooth_cut sm (by omega) (reg t ht)
    rw [cut_eq] at st
    simpa only [coefficients_eval,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul,sub_eq_zero] using st
  · intro x hx
    rw [cut_eq,mem_setOf_eq,and_iff_right hx]
  · have sb := smooth_cut sd pos ta
    rw [cut_eq] at sb
    convert sb using 1
    ext x
    simp only [mem_inter_iff,mem_setOf_eq,zero_mul]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,cut_sub X B h.1,h.2⟩⟩
end

-- Inc
section
noncomputable section
namespace SmallHodge.PencilInc
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Padding Set MvPolynomial
variable {m n N : ℕ} (e : Fin 2 × Fin (m+1) ≃ Fin (N+1))
variable {M : Set (HSpace m)} {F : C(HSpace m,HSpace n)}
variable (A B : Fin (n+1) → ℂ)
def Good (M : Set (HSpace m)) (F : C(HSpace m,HSpace n)) (d : ℕ)
    (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ) :=
  (∀ i, (P i).IsHomogeneous d) ∧
    ∀ w, w ≠ 0 → projPt w ∈ M → (fun i => eval w (P i)) ≠ 0 →
      projPt (fun i => eval w (P i)) = F (projPt w)
def part (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ) :=
  ∑ i, C (A i) * rename (fun l => e (0,l)) (P i)
def rel (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ) (k : Fin (m+1)) :=
  X (e (0,k)) * part e A P - X (e (1,k)) * part e B P
lemma homog {d} {P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ}
    (hp : ∀ i, (P i).IsHomogeneous d) (k) : (rel e A B P k).IsHomogeneous (1+d) := by
  have h (R : Fin (n+1) → ℂ) : (part e R P).IsHomogeneous d :=
    IsHomogeneous.sum _ _ _ (fun i _ => (hp i).rename_isHomogeneous.C_mul _)
  exact ((isHomogeneous_X _ _).mul (h A)).sub ((isHomogeneous_X _ _).mul (h B))
lemma rel_iff (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ) (k) (z : Fin (N+1) → ℂ) :
    eval z (rel e A B P k) = 0 ↔
    z (e (0,k)) * (∑ i, A i * eval (z ∘ fun l => e (0,l)) (P i)) =
    z (e (1,k)) * (∑ i, B i * eval (z ∘ fun l => e (0,l)) (P i)) := by
  simp only [rel,part,map_sub,map_mul,map_sum,eval_C,eval_X,eval_rename,sub_eq_zero]
lemma replace_rep {x y : Fin (n+1) → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (p : projPt x = projPt y) {t : ℂ}
    (h : (∑ i, A i * y i) = t * (∑ i, B i * y i)) :
    (∑ i, A i * x i) = t * (∑ i, B i * x i) := by
  obtain ⟨c,_,rfl⟩ := Facts.exists_smul_of_projPt_eq hx hy p
  have eq (R : Fin (n+1) → ℂ) :
      (∑ i, R i * (c • y) i) = c * ∑ i, R i * y i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [eq,eq,h,mul_left_comm]
def line : Set (HSpace 1) := {p | ∃ z, z ≠ 0 ∧ projPt z = p}
lemma line_alg : ProjAlg 1 line := by
  refine ⟨∅,by simp,?_⟩
  intro x
  simp [line]
def testSet (M : Set (HSpace m)) (F : C(HSpace m,HSpace n)) : Eqns N :=
  {f | ∃ d P k, Good M F d P ∧ f = rel e A B P k}
def family (M : Set (HSpace m)) (F : C(HSpace m,HSpace n)) : Set (HSpace N) :=
  {u ∈ product e line M | ∀ z, z ≠ 0 → projPt z = u →
    ∀ f ∈ testSet e A B M F, eval z f = 0}
lemma alg (sm : ProjAlg m M) : ProjAlg N (family e A B M F) := by
  obtain ⟨S,hs,eq⟩ := product_alg e line_alg sm
  have ht : pureEqns (testSet e A B M F) := by
    rintro _ ⟨d,P,k,hp,rfl⟩
    exact ⟨_,homog e A B hp.1 k⟩
  refine ⟨S ∪ testSet e A B M F,fun f h => h.elim (hs f) (ht f),?_⟩
  intro u
  constructor
  · rintro ⟨hu,h⟩
    obtain ⟨z,nz,rfl,ez⟩ := (eq u).mp hu
    exact ⟨z,nz,rfl,fun f hf => hf.elim (ez f) (h z nz rfl f)⟩
  rintro ⟨z,nz,rfl,ez⟩
  refine ⟨(eq _).mpr ⟨z,nz,rfl,fun f hf => ez f (Or.inl hf)⟩,?_⟩
  intro w nw he f hf
  obtain ⟨c,_,rfl⟩ := Facts.exists_smul_of_projPt_eq nw nz he
  obtain ⟨d,hd⟩ := ht f hf
  rw [Facts.eval_smul hd,ez f (Or.inr hf),mul_zero]
lemma point {t : ℂ} : (![1,t] : Fin 2 → ℂ) ≠ 0 :=
  fun h => one_ne_zero (congrFun h 0)
lemma fibre {U : Set (HSpace n)} (sm : ProjAlg m M) (into : MapsTo F M U)
    (reg : ∀ y, y ≠ 0 → projPt y ∈ M →
      ∃ d P, Good M F d P ∧ (fun i => eval y (P i)) ≠ 0) (t : ℂ) :
    M ∩ F ⁻¹' {x ∈ U | ∃ z, z ≠ 0 ∧ projPt z = x ∧
      (∑ i, A i * z i) = t * (∑ i, B i * z i)} =
    traceMatrix e '' {u ∈ family e A B M F |
      traceMatrix (pairIndex e) u = projPt (n:=1) ![1,t]} := by
  let x : Fin 2 → ℂ := ![1,t]
  have nx : x ≠ 0 := point
  have px : projPt x ∈ line := ⟨x,nx,rfl⟩
  ext v
  constructor
  · rintro ⟨iv,_,a,na,fa,eq⟩
    obtain ⟨y,ny,rfl⟩ := rep_of_mem sm iv
    obtain ⟨p,q⟩ := pair_traces e line_alg sm px iv
    refine ⟨_,⟨⟨⟨(_, _),⟨px,iv⟩,rfl⟩,?_⟩,p⟩,q⟩
    rintro z nz ez _ ⟨d,P,k,hp,rfl⟩
    obtain ⟨c,_,rfl⟩ := Facts.exists_smul_of_projPt_eq nz (tensor_ne e nx ny)
      (ez.trans (tensor_proj e x y).symm)
    rw [Facts.eval_smul (homog e A B hp.1 k)]
    suffices eval (tensor e x y) (rel e A B P k) = 0 by rw [this,mul_zero]
    rw [rel_iff,tensor_apply,tensor_apply,show tensor e x y ∘ (fun l => e (0,l)) = y from
      funext fun l => (tensor_apply e x y 0 l).trans (one_mul _)]
    change (1:ℂ) * y k * _ = (t * y k) * _
    by_cases zero : (fun i => eval y (P i)) = 0
    · simp [show ∀ i, eval y (P i) = 0 from fun i => congrFun zero i]
    have h := replace_rep A B zero na ((hp.2 y ny iv zero).trans fa.symm) eq
    rw [h,one_mul,mul_left_comm,← mul_assoc]
  rintro ⟨u,⟨⟨hu,tests⟩,pu⟩,rfl⟩
  obtain ⟨_,iv,back⟩ := product_mem e line_alg sm hu
  obtain ⟨y,ny,ey⟩ := rep_of_mem sm iv
  have iy := ey.symm ▸ iv
  obtain ⟨d,P,hp,ne⟩ := reg y ny iy
  refine ⟨iv,into iv,_,ne,(hp.2 y ny iy ne).trans (congrArg F ey),?_⟩
  obtain ⟨k,nk⟩ : ∃ k, y k ≠ 0 := by
    by_contra! h
    exact ny (funext h)
  have eq : projPt (tensor e x y) = u := by
    rw [tensor_proj,ey,← show traceMatrix (pairIndex e) u = projPt x from pu]
    exact back
  have h := tests _ (tensor_ne e nx ny) eq _ ⟨d,P,k,hp,rfl⟩
  rw [rel_iff,tensor_apply,tensor_apply,show tensor e x y ∘ (fun l => e (0,l)) = y from
    funext fun l => (tensor_apply e x y 0 l).trans (one_mul _)] at h
  change (1:ℂ) * y k * _ = (t * y k) * _ at h
  rw [one_mul,mul_comm t,mul_assoc] at h
  exact mul_left_cancel₀ nk h
end SmallHodge.PencilInc
end
end

-- Reg
section
section
namespace OMA.S_wp_hodge_conjecture
open Set
def CompactCharted (n d : ℕ) (X : Set (HSpace n)) : Prop :=
  IsCompact X ∧ IsConnected X ∧ ∀ x ∈ X,
    ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d),
      HolLiftInto X U g ∧ IsOpen V ∧ x ∈ V ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)
end OMA.S_wp_hodge_conjecture
section
open Set Filter Topology OMA.S_wp_hodge_conjecture
def ProjectiveRegularity : Prop :=
  ∀ (m n a : ℕ) (X : Set (HSpace m)) (F : C(HSpace m,HSpace n)),
  CompactCharted m a X →
  let Reg := fun m (U : Set (HSpace m)) (F : C(HSpace m,HSpace n)) =>
    ∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ U →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
      (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
      ∀ w, w ≠ 0 → projPt w ∈ U → (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
        projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)
  (∀ (W : Set (HChartSpace a)) g, HolLiftInto X W g → ∀ x ∈ W,
    ∃ f : HChartSpace a → Fin (n+1) → ℂ, DifferentiableAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ projPt (f y) = F (projPt (g y))) → Reg m X F
end
section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace ProjectiveGraph
def H1 : Prop :=
  ∀ (m n a : ℕ) (X : Set (HSpace m)) (F : C(HSpace m,HSpace n)),
  CompactCharted m a X →
  let V := EuclideanSpace ℂ (Fin (m+1) × Fin (n+1))
  let C := {v : EuclideanSpace ℂ (Fin (m+1) × Fin (n+1)) | ∃ x ∈ X,
    ∃ (z : Fin (m+1) → ℂ) (w : Fin (n+1) → ℂ), z ≠ 0 ∧ w ≠ 0 ∧
      projPt z = x ∧ projPt w = F x ∧ ∀ i, v i = z i.1 * w i.2}
  let Reg := fun m (U : Set (HSpace m)) (F : C(HSpace m,HSpace n)) =>
    ∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ U →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
      (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
      ∀ w, w ≠ 0 → projPt w ∈ U → (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
        projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)
  (∀ x ∈ X, ∃ w, w ≠ 0 ∧ projPt w = F x) →
  (∀ L : Fin (a+2) → V →L[ℂ] ℂ, ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧
      ∀ v ∈ C, MvPolynomial.eval (fun i => L i v) P = 0) → Reg m X F
def H2 : Prop :=
  ∀ (m n a : ℕ) (X : Set (HSpace m)) (F : C(HSpace m,HSpace n)),
  CompactCharted m a X →
  let V := EuclideanSpace ℂ (Fin (m+1) × Fin (n+1))
  let C := {v : EuclideanSpace ℂ (Fin (m+1) × Fin (n+1)) | ∃ x ∈ X,
    ∃ (z : Fin (m+1) → ℂ) (w : Fin (n+1) → ℂ), z ≠ 0 ∧ w ≠ 0 ∧
      projPt z = x ∧ projPt w = F x ∧ ∀ i, v i = z i.1 * w i.2}
  (∀ (W : Set (HChartSpace a)) g, HolLiftInto X W g → ∀ x ∈ W,
    ∃ f : HChartSpace a → Fin (n+1) → ℂ, DifferentiableAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ projPt (f y) = F (projPt (g y))) →
  (∀ x ∈ X, ∃ w, w ≠ 0 ∧ projPt w = F x) ∧
  ∃ (r : ℕ) (g : Fin r → (Fin a → ℂ) → V),
    (∀ i, DifferentiableOn ℂ (g i) (ball 0 2)) ∧
    (∀ i, ∀ x ∈ ball (0 : Fin a → ℂ) 2, g i x ∈ C ∧ 1 ≤ ‖g i x‖ ∧ ‖g i x‖ ≤ 2) ∧
    (∀ v ∈ C, ∃ i, ∃ x ∈ closedBall (0 : Fin a → ℂ) 1, ∃ c : ℂ, c ≠ 0 ∧ v = c • g i x)
def H3 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (C : Set V)
    (a r : ℕ) (g : Fin r → (Fin a → ℂ) → V),
    (∀ i, DifferentiableOn ℂ (g i) (ball 0 2)) →
    (∀ i, ∀ x ∈ ball (0 : Fin a → ℂ) 2, g i x ∈ C ∧ 1 ≤ ‖g i x‖ ∧ ‖g i x‖ ≤ 2) →
    (∀ v ∈ C, ∃ i, ∃ x ∈ closedBall (0 : Fin a → ℂ) 1, ∃ c : ℂ, c ≠ 0 ∧ v = c • g i x) →
    ∃ B : ℕ, ∀ k : ℕ, 0 < k → ∃ S : Finset V, ↑S ⊆ C ∧ S.card ≤ B * k^(2*a) ∧
      ∀ p : V → ℂ, Differentiable ℂ p → (∀ (c : ℂ) v, p (c • v) = c^(2*(k*k)) * p v) →
      (∀ v ∈ S, p v = 0) → ∀ v ∈ C, p v = 0
def H4 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (C : Set V) (a : ℕ),
    (∃ B : ℕ, ∀ k : ℕ, 0 < k → ∃ S : Finset V, ↑S ⊆ C ∧ S.card ≤ B * k^(2*a) ∧
      ∀ p : V → ℂ, Differentiable ℂ p → (∀ (c : ℂ) v, p (c • v) = c^(2*(k*k)) * p v) →
      (∀ v ∈ S, p v = 0) → ∀ v ∈ C, p v = 0) →
    ∀ L : Fin (a+2) → V →L[ℂ] ℂ, ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧
      ∀ v ∈ C, MvPolynomial.eval (fun i => L i v) P = 0
theorem main : H1 → H2 → H3 → H4 → ProjectiveRegularity := by
  intro regular charts sample depend m n a X F sx Reg lifts
  obtain ⟨projective,r,g,dg,bound,cover⟩ := charts m n a X F sx lifts
  exact regular m n a X F sx projective (depend _ _ a (sample _ _ a r g dg bound cover))
end ProjectiveGraph
end
section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GraphAtlas
variable {m n a d : ℕ}
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0
theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']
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
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)
noncomputable def coord (k : Fin (n+1)) (x : HSpace n) (i : Fin (n+1)) : ℂ :=
  x (i,k) / x (k,k)
lemma diagonal {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    projPt z (k,k) ≠ 0 := by
  have nz : z ≠ 0 := fun h => hk (congrFun h k)
  exact div_ne_zero (mul_ne_zero hk (star_ne_zero.mpr hk)) (normSum_ne_zero' nz)
lemma normalize {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    coord k (projPt z) = (z k)⁻¹ • z := by
  have nz : z ≠ 0 := fun h => hk (congrFun h k)
  have nd := normSum_ne_zero' nz
  have ns := star_ne_zero.mpr hk
  funext i
  change (z i * star (z k) / _) / (z k * star (z k) / _) = (z k)⁻¹ * z i
  field_simp
lemma normalize_point {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    projPt (coord k (projPt z)) = projPt z := by
  rw [normalize hk,projPt_smul _ (inv_ne_zero hk)]
lemma nonzero_at {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (h : projPt z (k,k) ≠ 0) :
    z k ≠ 0 := by
  intro e
  apply h
  simp [projPt,e]
lemma projector_diff {z : Fin (n+1) → ℂ} (nz : z ≠ 0) :
    DifferentiableAt ℝ projPt z := by
  apply differentiableAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j) z :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) j).differentiableAt
  have h (j k : Fin (n+1)) :
      DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j * star (a k)) z :=
    (e j).mul (Complex.conjCLE.differentiableAt.comp z (e k))
  have d : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => ∑ j, a j * star (a j)) z :=
    DifferentiableAt.fun_sum fun j _ => h j j
  simp only [projPt,div_eq_mul_inv]
  exact (h i.1 i.2).mul (d.inv (normSum_ne_zero' nz))
lemma coord_diff {k : Fin (n+1)} {x : HSpace n} (nk : x (k,k) ≠ 0) :
    DifferentiableAt ℝ (coord k) x := by
  apply differentiableAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : DifferentiableAt ℝ (fun a : HSpace n => a (j,k)) x :=
    (ContinuousLinearMap.proj (R:=ℝ)
      (φ:=fun _ : Fin (n+1) × Fin (n+1) => ℂ) (j,k)).differentiableAt
  simp only [coord,div_eq_mul_inv]
  exact (e i).mul ((e k).inv nk)
lemma chart_coord {k : Fin (n+1)} {g : HChartSpace d → Fin (n+1) → ℂ}
    {x : HChartSpace d} (hg : DifferentiableAt ℂ g x) (hk : g x k ≠ 0) :
    DifferentiableAt ℂ (coord k ∘ (projPt ∘ g)) x := by
  have e : DifferentiableAt ℂ (fun t => g t k) x := (differentiableAt_pi.mp hg) k
  refine (e.inv hk |>.smul hg).congr_of_eventuallyEq ?_
  filter_upwards [e.continuousAt.eventually_ne hk] with y hy
  exact normalize hy
lemma chart_proj {g : HChartSpace d → Fin (n+1) → ℂ}
    {x : HChartSpace d} (hg : DifferentiableAt ℂ g x) (nz : g x ≠ 0) :
    DifferentiableAt ℝ (projPt ∘ g) x :=
  (projector_diff nz).comp x (hg.restrictScalars ℝ)
lemma proportional {z w : Fin (n+1) → ℂ} (_hz : z ≠ 0) (hw : w ≠ 0)
    (eq : projPt z = projPt w) : ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨k,hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have nk : z k ≠ 0 := nonzero_at (eq.symm ▸ diagonal hk)
  have e := congrArg (coord k) eq
  rw [normalize nk,normalize hk] at e
  exact ⟨z k * (w k)⁻¹,mul_ne_zero nk (inv_ne_zero hk),by
    rw [mul_smul,← e,smul_inv_smul₀ nk]⟩
abbrev Ambient (m n : ℕ) := EuclideanSpace ℂ (Fin (m+1) × Fin (n+1))
def fibre (F : C(HSpace m,HSpace n)) (x : HSpace m) (v : Ambient m n) : Prop :=
  ∃ (z : Fin (m+1) → ℂ) (w : Fin (n+1) → ℂ), z ≠ 0 ∧ w ≠ 0 ∧
    projPt z = x ∧ projPt w = F x ∧ ∀ i, v i = z i.1 * w i.2
variable {F : C(HSpace m,HSpace n)} {X : Set (HSpace m)}
lemma fibre_ne {x : HSpace m} {v : Ambient m n} (h : fibre F x v) : v ≠ 0 := by
  obtain ⟨z,w,nz,nw,_,_,e⟩ := h
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h
    exact nw (funext h)
  intro zero
  have t := e (i,j)
  rw [zero] at t
  exact mul_ne_zero hi hj t.symm
lemma fibre_scale {x : HSpace m} {v : Ambient m n} (h : fibre F x v)
    {c : ℂ} (nc : c ≠ 0) : fibre F x (c • v) := by
  obtain ⟨z,w,nz,nw,ez,ew,e⟩ := h
  refine ⟨c • z,w,smul_ne_zero nc nz,nw,(projPt_smul z nc).trans ez,ew,fun i => ?_⟩
  change c * v i = c * z i.1 * w i.2
  rw [e,mul_assoc]
lemma fibre_eq {x : HSpace m} {v u : Ambient m n} (h : fibre F x v)
    (h' : fibre F x u) : ∃ c : ℂ, c ≠ 0 ∧ v = c • u := by
  obtain ⟨z,w,nz,nw,ez,ew,e⟩ := h
  obtain ⟨z',w',nz',nw',ez',ew',e'⟩ := h'
  obtain ⟨c,nc,rfl⟩ := proportional nz nz' (ez.trans ez'.symm)
  obtain ⟨d,nd,rfl⟩ := proportional nw nw' (ew.trans ew'.symm)
  refine ⟨c*d,mul_ne_zero nc nd,PiLp.ext fun i => ?_⟩
  change v i = c*d*u i
  rw [e,e']
  simp only [Pi.smul_apply,smul_eq_mul]
  ring
lemma local_lifts {W : Set (HChartSpace a)} {g : HChartSpace a → Fin (m+1) → ℂ}
    (hg : HolLiftInto X W g)
    (lift : ∀ x ∈ W, ∃ f : HChartSpace a → Fin (n+1) → ℂ, DifferentiableAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ projPt (f y) = F (projPt (g y)))
    {x : HChartSpace a} (hx : x ∈ W) :
    ∃ B : HChartSpace a → Ambient m n, ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℂ B y ∧ projPt (g y) ∈ X ∧ fibre F (projPt (g y)) (B y) := by
  obtain ⟨f,_,law⟩ := lift x hx
  obtain ⟨nz,eq⟩ := law.self_of_nhds
  obtain ⟨k,hk⟩ : ∃ k, f x k ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  let A := F ∘ (projPt ∘ g)
  let R := coord k ∘ A
  let T := fun y (i : Fin (m+1) × Fin (n+1)) => g y i.1 * R y i.2
  let L := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (m+1) × Fin (n+1) => ℂ)).symm
  have ca : ContinuousAt A x := F.continuous.continuousAt.comp
    (chart_proj (hg.2.1.differentiableAt (hg.1.mem_nhds hx)) (hg.2.2 x hx).1).continuousAt
  have nk : A x (k,k) ≠ 0 := by
    rw [show A x = projPt (f x) from eq.symm]
    exact diagonal hk
  have ck : ContinuousAt (fun y => A y (k,k)) x := (continuous_apply _).continuousAt.comp ca
  refine ⟨L ∘ T,?_⟩
  filter_upwards [ck.eventually_ne nk,hg.1.mem_nhds hx] with y ny hy
  obtain ⟨b,db,lb⟩ := lift y hy
  obtain ⟨nb,eb⟩ := lb.self_of_nhds
  have e : A y = projPt (b y) := eb.symm
  rw [e] at ny
  have h := nonzero_at ny
  have dr : DifferentiableAt ℂ R y := by
    refine (chart_coord db h).congr_of_eventuallyEq ?_
    exact lb.mono fun t ht => congrArg (coord k) ht.2.symm
  have dt : DifferentiableAt ℂ T y := differentiableAt_pi.mpr fun i =>
    (differentiableAt_pi.mp (hg.2.1.differentiableAt (hg.1.mem_nhds hy)) i.1).mul
      (differentiableAt_pi.mp dr i.2)
  refine ⟨L.differentiableAt.comp y dt,(hg.2.2 y hy).2,g y,R y,(hg.2.2 y hy).1,?_,rfl,?_,fun _ => rfl⟩
  · change coord k (A y) ≠ 0
    rw [e,normalize h]
    exact smul_ne_zero (inv_ne_zero h) nb
  · change projPt (coord k (A y)) = A y
    rw [e,normalize_point h]
lemma shrink {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {B : E → V} {x : E} (nz : 0 < ‖B x‖)
    {Q : E → V → Prop}
    (near : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ B y ∧ Q y (B y))
    (scale : ∀ y v, Q y v → ∀ c : ℂ, c ≠ 0 → Q y (c • v)) :
    ∃ H : E → V, DifferentiableOn ℂ H (ball 0 2) ∧
      (∀ t ∈ ball (0 : E) 2, (∃ y, Q y (H t)) ∧ 1 ≤ ‖H t‖ ∧ ‖H t‖ ≤ 2) ∧
      ∀ᶠ y in 𝓝 x, ∃ t ∈ closedBall (0 : E) 1, Q y (H t) := by
  let c := Complex.ofReal (3 / (2 * ‖B x‖))
  have cn : ‖c‖ = 3 / (2 * ‖B x‖) := Complex.norm_of_nonneg (by positivity)
  have nc : c ≠ 0 := norm_pos_iff.mp (by rw [cn]; positivity)
  let G := fun y => c • B y
  have gx : ‖G x‖ = 3/2 := by
    rw [show G x = c • B x from rfl,norm_smul,cn]
    field_simp
  have cg : ContinuousAt (fun y => ‖G y‖) x :=
    (continuousAt_const.smul near.self_of_nhds.1.continuousAt).norm
  have bounds := cg.preimage_mem_nhds (Ioo_mem_nhds
    (show 1 < ‖G x‖ by rw [gx];norm_num) (show ‖G x‖ < 2 by rw [gx];norm_num))
  obtain ⟨r,pr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem near bounds)
  let b := Complex.ofReal (r/2)
  have bn : ‖b‖ = r/2 := Complex.norm_of_nonneg (by positivity)
  have nb : b ≠ 0 := norm_pos_iff.mp (by rw [bn]; positivity)
  let h := fun t : E => x + b • t
  have hb (t : E) (ht : t ∈ ball 0 2) : h t ∈ ball x r := by
    rw [mem_ball,dist_eq_norm,show h t = x + b • t from rfl,add_sub_cancel_left,norm_smul,bn]
    rw [mem_ball,dist_zero_right] at ht
    nlinarith
  refine ⟨G ∘ h,?_,?_,?_⟩
  · intro t ht
    have d : DifferentiableAt ℂ h t := differentiableAt_const _ |>.add
      (differentiableAt_const _ |>.smul differentiableAt_id)
    have db : DifferentiableAt ℂ B (h t) := (sub (hb t ht)).1.1
    exact ((differentiableAt_const c |>.smul db).comp t d).differentiableWithinAt
  · intro t ht
    obtain ⟨⟨_,fy⟩,lo,hi⟩ := sub (hb t ht)
    exact ⟨⟨_,scale _ _ fy _ nc⟩,lo.le,hi.le⟩
  · let u := fun y => b⁻¹ • (y-x)
    have cu : ContinuousAt u x := continuousAt_const.smul (continuousAt_id.sub continuousAt_const)
    have ux : u x = 0 := by simp [u]
    have nu : ∀ᶠ y in 𝓝 x, u y ∈ closedBall 0 1 := cu.preimage_mem_nhds
      (ux.symm ▸ closedBall_mem_nhds (0 : E) one_pos)
    filter_upwards [near,nu] with y hy hyu
    refine ⟨u y,hyu,?_⟩
    have he : h (u y) = y := by
      unfold u h
      rw [smul_inv_smul₀ nb,add_sub_cancel]
    rw [Function.comp_apply,he]
    exact scale _ _ hy.2 _ nc
lemma uniform_lift {g : HChartSpace a → Fin (m+1) → ℂ}
    {B : HChartSpace a → Ambient m n} {x : HChartSpace a}
    (near : ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℂ B y ∧ projPt (g y) ∈ X ∧ fibre F (projPt (g y)) (B y)) :
    ∃ H : HChartSpace a → Ambient m n,
      DifferentiableOn ℂ H (ball 0 2) ∧
      (∀ t ∈ ball (0 : HChartSpace a) 2, (∃ z ∈ X, fibre F z (H t)) ∧
        1 ≤ ‖H t‖ ∧ ‖H t‖ ≤ 2) ∧
      ∀ᶠ y in 𝓝 x, ∃ t ∈ closedBall (0 : HChartSpace a) 1, fibre F (projPt (g y)) (H t) := by
  have nz : 0 < ‖B x‖ := norm_pos_iff.mpr (fibre_ne near.self_of_nhds.2.2)
  obtain ⟨H,dH,hH,cover⟩ := shrink (B := B) (x := x) nz
    (Q := fun y v => projPt (g y) ∈ X ∧ fibre F (projPt (g y)) v)
    near (fun _ _ h _ nc => ⟨h.1,fibre_scale h.2 nc⟩)
  refine ⟨H,dH,?_,?_⟩
  · intro t ht
    obtain ⟨⟨y,hy,fy⟩,bd⟩ := hH t ht
    exact ⟨⟨_,hy,fy⟩,bd⟩
  · filter_upwards [cover] with y hy
    obtain ⟨t,ht,_,ft⟩ := hy
    exact ⟨t,ht,ft⟩
lemma local_chart (sx : CompactCharted m a X)
    (lift : ∀ (W : Set (HChartSpace a)) g, HolLiftInto X W g → ∀ x ∈ W,
      ∃ f : HChartSpace a → Fin (n+1) → ℂ, DifferentiableAt ℂ f x ∧
        ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ projPt (f y) = F (projPt (g y)))
    {z : HSpace m} (hz : z ∈ X) :
    ∃ H : HChartSpace a → Ambient m n,
      DifferentiableOn ℂ H (ball 0 2) ∧
      (∀ t ∈ ball (0 : HChartSpace a) 2, (∃ z ∈ X, fibre F z (H t)) ∧
        1 ≤ ‖H t‖ ∧ ‖H t‖ ≤ 2) ∧
      ∀ᶠ y in 𝓝 z, y ∈ X → ∃ t ∈ closedBall (0 : HChartSpace a) 1, fibre F y (H t) := by
  obtain ⟨W,V,g,h,hg,op,hv,im,inv,e,_⟩ := sx.2.2 z hz
  have hw : h z ∈ W := by
    obtain ⟨x,hx,rfl⟩ := (show z ∈ (fun x => projPt (g x)) '' W by rw [im]; exact ⟨hz,hv⟩)
    rwa [e x hx]
  obtain ⟨B,near⟩ := local_lifts hg (lift W g hg) hw
  obtain ⟨H,dH,bH,rep⟩ := uniform_lift near
  have ret := eventually_nhdsWithin_iff.mp ((inv z ⟨hz,hv⟩).tendsto.eventually rep)
  refine ⟨H,dH,bH,?_⟩
  filter_upwards [ret,op.mem_nhds hv] with y hy vy xy
  obtain ⟨t,ht,fy⟩ := hy ⟨xy,vy⟩
  refine ⟨t,ht,?_⟩
  obtain ⟨u,hu,eu⟩ := (show y ∈ (fun x => projPt (g x)) '' W by rw [im]; exact ⟨xy,vy⟩)
  rw [← eu,e u hu] at fy
  rwa [← eu]
end GraphAtlas
open GraphAtlas
theorem chartCover : ProjectiveGraph.H2 := by
  classical
  intro m n a X F sx V C lift
  have atlas := fun z : X => local_chart sx lift z.property
  choose H dH bH near using atlas
  choose U law op mem using fun z => _root_.eventually_nhds_iff.mp (near z)
  have covers : X ⊆ ⋃ z, U z := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem ⟨z,hz⟩⟩
  obtain ⟨S,cover⟩ := sx.1.elim_finite_subcover U op covers
  let e := Fintype.equivFin S
  refine ⟨?_,Fintype.card S,fun i => H (e.symm i).val,fun i => dH _,fun i => bH _,?_⟩
  · intro x hx
    obtain ⟨t,_,_,w,_,nw,_,ew,_⟩ := law ⟨x,hx⟩ x (mem ⟨x,hx⟩) hx
    exact ⟨w,nw,ew⟩
  · rintro v ⟨x,hx,hv⟩
    obtain ⟨z,hz,uz⟩ := mem_iUnion₂.mp (cover hx)
    obtain ⟨t,ht,h⟩ := law z x uz hx
    refine ⟨e ⟨z,hz⟩,t,ht,?_⟩
    dsimp only
    rw [e.symm_apply_apply]
    exact fibre_eq hv h
end
section
open Filter Topology Set Metric
open scoped InnerProductSpace
namespace Sampling
variable {V E : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
noncomputable def tilt (k : ℕ) (v w : V) : ℂ :=
  Complex.exp (Complex.ofReal (-(↑(k*k) : ℝ) * 2 / ‖v‖^2) * innerSL ℂ v (w-v))
@[simp] lemma tilt_self (k : ℕ) (v : V) : tilt k v v = 1 := by
  simp [tilt]
lemma tilt_cost {k : ℕ} (hk : 0 < k) {v w : V} (hv : 1 ≤ ‖v‖) (dw : ‖w-v‖ ≤ 1/(k:ℝ)) :
    ‖w‖^(2*(k*k)) * ‖tilt k v w‖ ≤ ‖v‖^(2*(k*k)) * 3 := by
  let A := 2 * (innerSL ℂ v (w-v)).re / ‖v‖^2
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hv' : 0 < ‖v‖ := by linarith
  have eq : ‖w‖^2 = ‖v‖^2 + 2 * (innerSL ℂ v (w-v)).re + ‖w-v‖^2 := by
    have e := norm_add_sq (𝕜 := ℂ) v (w-v)
    rw [add_sub_cancel] at e
    exact e
  have bd : ‖w-v‖^2 ≤ ‖v‖^2 * (1/((k*k:ℕ):ℝ)) := by
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) dw 2)
    rw [div_pow,one_pow,Nat.cast_mul,← pow_two]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hv)
  have key : ‖w‖^2 ≤ ‖v‖^2 * Real.exp (A + 1/((k*k:ℕ):ℝ)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sq_nonneg ‖v‖))
    have e : ‖v‖^2 * A = 2 * (innerSL ℂ v (w-v)).re := by
      unfold A
      field_simp
    rw [mul_add,mul_add,e,mul_one,eq]
    linarith
  have htilt : ‖tilt k v w‖ = Real.exp (-(↑(k*k) : ℝ) * A) := by
    rw [tilt,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    unfold A
    congr 1
    ring
  rw [pow_mul ‖w‖ 2 (k*k),pow_mul ‖v‖ 2 (k*k),htilt]
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sq_nonneg _) key (k*k)) (Real.exp_pos _).le)
  rw [mul_pow,mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have nz : ((k*k:ℕ):ℝ) ≠ 0 := by positivity
  rw [show ((k*k:ℕ):ℝ) * (A + 1/((k*k:ℕ):ℝ)) + -((k*k:ℕ):ℝ) * A = 1 by field_simp; ring]
  linarith [Real.exp_one_lt_d9]
lemma peak {k : ℕ} (hk : 0 < k) {g : E → V}
    (dg : DifferentiableOn ℂ g (ball 0 2)) (hg : ∀ y ∈ ball (0:E) 2, 1 ≤ ‖g y‖ ∧ ‖g y‖ ≤ 2)
    {p : V → ℂ} (dp : Differentiable ℂ p) {x y : E} (hx : x ∈ closedBall (0:E) 1)
    (d : dist y x ≤ 1 / (32*(k:ℝ))) (zero : p (g y) = 0)
    (mx : ∀ z ∈ ball (0:E) 2, ‖p (g z)‖ * ‖g x‖^(2*(k*k)) ≤ ‖p (g x)‖ * ‖g z‖^(2*(k*k))) :
    p (g x) = 0 := by
  have kp : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have pos : 0 < (k:ℝ) := by linarith
  let r := 1 / (4*(k:ℝ))
  have pr : 0 < r := by unfold r; positivity
  have sr : r ≤ 1 := by unfold r; rw [div_le_iff₀ (by positivity)]; linarith
  have sub : ball x 1 ⊆ ball (0:E) 2 := by
    intro z hz
    exact (dist_triangle z x 0).trans_lt (by linarith [mem_ball.mp hz,mem_closedBall.mp hx])
  have sx := sub (mem_ball_self one_pos)
  have gx := hg x sx
  have lip : ∀ z ∈ ball x r, ‖g z - g x‖ ≤ 1/(k:ℝ) := by
    intro z hz
    have maps : MapsTo g (ball x 1) (closedBall (g x) 4) := by
      intro w hw
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [(hg w (sub hw)).2,gx.2])
    rw [← dist_eq_norm]
    apply le_trans (Complex.dist_le_div_mul_dist_of_mapsTo_ball (dg.mono sub) maps
      (ball_subset_ball sr hz))
    have h : 4 * r = 1/(k:ℝ) := by unfold r; field_simp
    linarith [mem_ball.mp hz]
  let f := fun z => p (g z) * tilt k (g x) (g z)
  have df : DifferentiableOn ℂ f (ball x r) := by
    have dd : DifferentiableOn ℂ g (ball x r) := dg.mono ((ball_subset_ball sr).trans sub)
    have dl := (innerSL ℂ (g x)).differentiable.comp_differentiableOn (dd.sub_const (g x))
    exact (dp.comp_differentiableOn dd).mul
      (Complex.differentiable_exp.comp_differentiableOn (dl.const_mul _))
  have fe : f x = p (g x) := by simp [f]
  have mf : MapsTo f (ball x r) (closedBall (f x) (4 * ‖p (g x)‖)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm,fe]
    apply le_trans (norm_sub_le _ _)
    have e := mx z (sub (ball_subset_ball sr hz))
    have h := tilt_cost hk gx.1 (lip z hz)
    have l : ‖f z‖ ≤ ‖p (g x)‖ * 3 := by
      have pg : 0 < ‖g x‖ := by linarith [gx.1]
      apply le_of_mul_le_mul_right _ (pow_pos pg (2*(k*k)))
      change ‖p (g z) * tilt k (g x) (g z)‖ * _ ≤ _
      rw [norm_mul]
      calc
        _ = ‖p (g z)‖ * ‖g x‖^(2*(k*k)) * ‖tilt k (g x) (g z)‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right e (norm_nonneg _)
        _ = ‖p (g x)‖ * (‖g z‖^(2*(k*k)) * ‖tilt k (g x) (g z)‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (norm_nonneg _)
        _ = _ := by ring
    linarith
  have dy : dist y x ≤ r/8 := d.trans_eq (by unfold r; ring)
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball df mf
    (show y ∈ ball x r from mem_ball.mpr (by linarith))
  rw [show f y = 0 by simp [f,zero],fe,dist_zero_left] at h
  have b := h.trans (mul_le_mul_of_nonneg_left dy (by positivity))
  rw [show 4 * ‖p (g x)‖ / r * (r / 8) = ‖p (g x)‖/2 by field_simp;ring] at b
  exact norm_le_zero_iff.mp (by linarith)
lemma grid {a k : ℕ} (hk : 0 < k) :
    ∃ S : Finset (Fin a → ℂ), S.card ≤ 129^(2*a) * k^(2*a) ∧
    (∀ y ∈ S, y ∈ closedBall (0:Fin a → ℂ) 1) ∧
    ∀ x ∈ closedBall (0:Fin a → ℂ) 1, ∃ y ∈ S, dist y x ≤ 1 / (32*(k:ℝ)) := by
  classical
  let U := (closedBall (0:Fin a → ℂ) 1)
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  let code := fun t : ℝ => ⌊(t+1)*(64*k)⌋₊
  have ub (t : ℝ) (ht : |t| ≤ 1) : code t < 129*k := by
    have h : (t+1)*(64*(k:ℝ)) ≤ ↑(128*k:ℕ) := by
      push_cast
      nlinarith [(abs_le.mp ht).2]
    exact Nat.lt_of_le_of_lt (Nat.floor_le_of_le h) (by omega)
  have close (s t : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) (e : code s = code t) :
      |s-t| ≤ 1 / (64*(k:ℝ)) := by
    have h1 := Nat.floor_le (show 0 ≤ (s+1)*(64*(k:ℝ)) by
      exact mul_nonneg (by linarith [(abs_le.mp hs).1]) (by positivity))
    have h2 := Nat.floor_le (show 0 ≤ (t+1)*(64*(k:ℝ)) by
      exact mul_nonneg (by linarith [(abs_le.mp ht).1]) (by positivity))
    have h3 := Nat.lt_floor_add_one ((s+1)*(64*(k:ℝ)))
    have h4 := Nat.lt_floor_add_one ((t+1)*(64*(k:ℝ)))
    unfold code at e
    rw [e] at h1 h3
    rw [abs_le]
    constructor
    · rw [neg_le,le_div_iff₀ (by positivity)]
      linarith
    · rw [le_div_iff₀ (by positivity)]
      linarith
  have bound (x : U) (i : Fin a) : ‖x.val i‖ ≤ 1 :=
    (norm_le_pi_norm x.val i).trans (by simpa only [U,mem_closedBall,dist_zero_right] using x.property)
  have re (x : U) (i : Fin a) := (Complex.abs_re_le_norm (x.val i)).trans (bound x i)
  have im (x : U) (i : Fin a) := (Complex.abs_im_le_norm (x.val i)).trans (bound x i)
  let I := Fin a → (Fin (129*k) × Fin (129*k))
  let bucket : U → I := fun x i =>
    (⟨_,ub _ (re x i)⟩,⟨_,ub _ (im x i)⟩)
  let pick : range bucket → U := fun v => Classical.choose v.property
  have eq : ∀ v, bucket (pick v) = v.val := fun v => Classical.choose_spec v.property
  refine ⟨Finset.univ.image (fun v => (pick v).val), Finset.card_image_le.trans ?_,?_,?_⟩
  · rw [Finset.card_univ]
    apply (Fintype.card_subtype_le _).trans
    simp only [I,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    rw [← pow_two,← pow_mul,mul_pow]
  · intro y hy
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
    exact (pick v).property
  · intro x hx
    let v : range bucket := ⟨bucket ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩⟩
    refine ⟨(pick v).val,Finset.mem_image_of_mem _ (Finset.mem_univ v),?_⟩
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    have e : bucket (pick v) i = bucket ⟨x,hx⟩ i := congrFun (eq v) i
    have r := close _ _ (re (pick v) i) (re ⟨x,hx⟩ i) (congrArg (fun p => p.1.val) e)
    have b := close _ _ (im (pick v) i) (im ⟨x,hx⟩ i) (congrArg (fun p => p.2.val) e)
    rw [dist_eq_norm]
    apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
    rw [Complex.sub_re,Complex.sub_im]
    exact (add_le_add r b).trans_eq (by ring)
end Sampling
open Sampling
theorem samplingBound : ProjectiveGraph.H3 := by
  classical
  intro V _ _ C a r g dg hg cover
  refine ⟨r * 129^(2*a),fun k hk => ?_⟩
  obtain ⟨S,card,sub,net⟩ := grid (a := a) hk
  let T : Finset (Fin r × (Fin a → ℂ)) := Finset.univ ×ˢ S
  let G := fun w : Fin r × (Fin a → ℂ) => g w.1 w.2
  have inc : closedBall (0 : Fin a → ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  refine ⟨T.image G,?_,?_,?_⟩
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact (hg w.1 w.2 (inc (sub w.2 (Finset.mem_product.mp hw).2))).1
  · apply Finset.card_image_le.trans
    rw [show T = Finset.univ ×ˢ S from rfl,Finset.card_product,Finset.card_univ,
      Fintype.card_fin,mul_assoc]
    exact Nat.mul_le_mul_left _ card
  intro p dp hom zero v hv
  let A := (univ : Set (Fin r)) ×ˢ closedBall (0 : Fin a → ℂ) 1
  let D := 2*(k*k)
  let f := fun w => ‖p (G w)‖ / ‖G w‖^D
  have compact : IsCompact A := isCompact_univ.prod (isCompact_closedBall _ _)
  have cg : ContinuousOn G A := by
    intro w hw
    have h := (dg w.1).continuousOn.continuousAt (isOpen_ball.mem_nhds (inc hw.2))
    apply ContinuousAt.continuousWithinAt
    refine (h.comp (continuous_snd.continuousAt (x := w))).congr_of_eventuallyEq ?_
    have constant : ∀ᶠ z : Fin r × (Fin a → ℂ) in 𝓝 w, z.1 = w.1 :=
      (continuous_fst.tendsto w).eventually (show ∀ᶠ i in 𝓝 w.1, i = w.1 by simp)
    filter_upwards [constant] with z hz
    simp only [G,Function.comp_apply,hz]
  have pos : ∀ w ∈ A, 0 < ‖G w‖ :=
    fun w hw => lt_of_lt_of_le zero_lt_one (hg _ _ (inc hw.2)).2.1
  have cf : ContinuousOn f A :=
    (dp.continuous.comp_continuousOn cg).norm.div (cg.norm.pow D)
      (fun w hw => (pow_pos (pos w hw) D).ne')
  obtain ⟨j,u,hu,c,hc,vc⟩ := cover v hv
  obtain ⟨⟨i,x⟩,hx,mx⟩ := compact.exists_isMaxOn (show A.Nonempty from
    ⟨(j,u),mem_univ _,hu⟩) cf
  have bound : ∀ z ∈ C, ‖p z‖ * ‖g i x‖^D ≤ ‖p (g i x)‖ * ‖z‖^D := by
    intro z hz
    obtain ⟨l,y,hy,t,_,rfl⟩ := cover z hz
    have ha : (l,y) ∈ A := ⟨mem_univ _,hy⟩
    have b : ‖p (g l y)‖ * ‖g i x‖^D ≤ ‖p (g i x)‖ * ‖g l y‖^D :=
      (div_le_div_iff₀ (pow_pos (pos _ ha) D) (pow_pos (pos _ hx) D)).mp (mx ha)
    rw [hom,norm_mul,norm_pow,norm_smul,mul_pow]
    calc
      _ = ‖t‖^D * (‖p (g l y)‖ * ‖g i x‖^D) := by rw [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := by ring
  obtain ⟨y,hy,dy⟩ := net x hx.2
  have zy : p (g i y) = 0 := zero _ (Finset.mem_image_of_mem G
    (show (i,y) ∈ T from Finset.mem_product.mpr ⟨Finset.mem_univ _,hy⟩))
  have zx := peak hk (dg i) (fun z hz => (hg i z hz).2) dp hx.2 dy zy
    (fun z hz => bound _ (hg i z hz).1)
  have e := bound v hv
  rw [zx,norm_zero,zero_mul] at e
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left e (pow_pos (pos _ hx) D))
end
section
open MvPolynomial
namespace ConeRank
lemma numbers (a B : ℕ) : ∃ k b : ℕ, 0 < k ∧ (a+1)*b ≤ 2*(k*k) ∧ B*k^(2*a) < b^(a+1) := by
  let h := (a+1)^a * (B+1)
  let k := (a+1)*h
  have hp : 0 < h := by unfold h;positivity
  have kp : 0 < k := by unfold k;positivity
  refine ⟨k,k*h,kp,?_,?_⟩
  · rw [show (a+1)*(k*h) = k*k by unfold k;ring]
    omega
  · have e : (k*h)^(a+1) = (((a+1)^a * (B+1)) * k) * (k*h)^a := by
      rw [pow_succ',show (a+1)^a * (B+1) = h from rfl,mul_comm h k]
    have d : k^(2*a) = (a+1)^a * (k*h)^a := by
      rw [pow_mul,← mul_pow]
      congr 1
      unfold k
      ring
    rw [e,d,← mul_assoc]
    apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
    calc
      _ < (a+1)^a * (B+1) := by nlinarith [show 0 < (a+1)^a by positivity]
      _ ≤ _ := Nat.le_mul_of_pos_right _ kp
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
lemma differentiable {j : ℕ} (L : Fin j → V →L[ℂ] ℂ) (P : MvPolynomial (Fin j) ℂ) :
    Differentiable ℂ (fun x => eval (fun i => L i x) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (L i).differentiable
end ConeRank
open ConeRank
theorem coneDependence : ProjectiveGraph.H4 := by
  classical
  intro V _ _ C a samples L
  obtain ⟨B,sample⟩ := samples
  obtain ⟨k,b,kp,ub,lt⟩ := numbers a B
  obtain ⟨S,_,card,test⟩ := sample k kp
  let I := Fin (a+1) → Fin b
  let D := 2*(k*k)
  let e := fun d : I => Finsupp.equivFunOnFinite.symm
    (show Fin (a+2) → ℕ from Fin.cons (D - ∑ j, (d j).val) (fun j => (d j).val))
  have val (d : I) (j : Fin (a+1)) : e d j.succ = (d j).val := by
    change Finsupp.equivFunOnFinite (e d) j.succ = _
    simp [e]
  have inj : Function.Injective e := by
    intro x y h
    funext j
    apply Fin.ext
    rw [← val,← val,h]
  have sum (d : I) : ∑ j, e d j = D := by
    have u : ∑ j, (d j).val ≤ D := by
      apply le_trans (Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => (d j).isLt.le))
      simpa using ub
    rw [Fin.sum_univ_succ]
    simp_rw [val]
    change Finsupp.equivFunOnFinite (e d) 0 + _ = _
    unfold e
    rw [Equiv.apply_symm_apply,Fin.cons_zero,Nat.sub_add_cancel u]
  let A := fun (d : I) (v : S) => ∏ j, L j v.val ^ e d j
  have dep : ¬ LinearIndependent ℂ A := by
    intro ind
    have bound := ind.fintype_card_le_finrank
    simp only [Module.finrank_pi,Fintype.card_coe,I,Fintype.card_fun,Fintype.card_fin] at bound
    exact lt.not_ge (bound.trans card)
  obtain ⟨c,zero,i,ni⟩ := Fintype.not_linearIndependent_iff.mp dep
  let P := ∑ d : I, MvPolynomial.monomial (e d) (c d)
  have nz : P ≠ 0 := by
    intro z
    apply ni
    have h := congrArg (MvPolynomial.coeff (e i)) z
    simp only [P,coeff_sum,coeff_monomial,inj.eq_iff,coeff_zero] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ ne
      simp [ne]
    · simp
  let p := fun v => MvPolynomial.eval (fun j => L j v) P
  have ev (v) : p v = ∑ d : I, c d * ∏ j, L j v ^ e d j := by
    unfold p P
    rw [MvPolynomial.eval_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun j => pow_zero _)]
  refine ⟨P,nz,test p (ConeRank.differentiable L P) ?_ ?_⟩
  · intro t v
    rw [ev,ev,Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [map_smul,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,sum]
    unfold D
    ring
  · intro v hv
    rw [ev]
    have h := congrFun zero (⟨v,hv⟩ : S)
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,A,Pi.zero_apply] using h
end
section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace ScalarDescent
def H1 : Prop :=
  ∀ (m a : ℕ) (X : Set (HSpace m)), CompactCharted m a X →
  let T := {z : Fin (m+1) → ℂ | z ≠ 0 ∧ projPt z ∈ X}
  ∀ (L : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+1) → ℂ))
    (U : Set (Fin (m+1) → ℂ)) (f : (Fin (m+1) → ℂ) → ℂ),
  (∃ b, L '' T ∈ 𝓝 b) → U ⊆ T → (∀ x ∈ U, U ∈ 𝓝[T] x) →
  (∃ q : MvPolynomial (Fin (a+1)) ℂ, q ≠ 0 ∧
    ∀ x ∈ T, MvPolynomial.eval (L x) q ≠ 0 → x ∈ U) →
  ContinuousOn f U →
  (∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧ ∀ x ∈ U,
    MvPolynomial.eval (Fin.cons (f x) (L x)) P = 0) →
  ∀ z ∈ U, ∃ A B : MvPolynomial (Fin (m+1)) ℂ,
    MvPolynomial.eval z B ≠ 0 ∧
    ∀ x ∈ U, MvPolynomial.eval x A = MvPolynomial.eval x B * f x
def H2 : Prop :=
  ∀ (m a : ℕ) (X : Set (HSpace m)), CompactCharted m a X →
  ∃ L : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+1) → ℂ),
    ∃ b, L '' {z | z ≠ 0 ∧ projPt z ∈ X} ∈ 𝓝 b
def H3 : Prop :=
  ∀ (A : Type) [TopologicalSpace A] (n a : ℕ) (T U : Set A)
    (Y : A → HSpace n) (L : A → Fin (a+1) → ℂ)
    (K : (Fin (n+1) → ℂ) →L[ℂ] ℂ) (f : A → Fin (n+1) → ℂ),
  ContinuousOn Y T → ContinuousOn L T → U ⊆ T → T ⊆ closure U →
  (∀ x ∈ T, ∃ w, w ≠ 0 ∧ projPt w = Y x) →
  (∀ x ∈ T, ∀ w, w ≠ 0 → projPt w = Y x → (x ∈ U ↔ K w ≠ 0)) →
  (∀ x ∈ U, K (f x) = 1 ∧ projPt (f x) = Y x) →
  (∀ i, ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧ ∀ x ∈ U,
    MvPolynomial.eval (Fin.cons (L x 0 * f x i) (L x)) P = 0) →
  ∃ q : MvPolynomial (Fin (a+1)) ℂ, q ≠ 0 ∧
    ∀ x ∈ T, MvPolynomial.eval (L x) q ≠ 0 → x ∈ U
def H4 : Prop :=
  ∀ (A : Type) [TopologicalSpace A] [SecondCountableTopology A]
    (n : ℕ) (T : Set A) (Y : A → HSpace n),
  ContinuousOn Y T → (∀ x ∈ T, ∃ w, w ≠ 0 ∧ projPt w = Y x) →
  ∀ z ∈ T, ∃ (U : Set A) (K : (Fin (n+1) → ℂ) →L[ℂ] ℂ) (f : A → Fin (n+1) → ℂ),
    z ∈ U ∧ U ⊆ T ∧ T ⊆ closure U ∧ (∀ x ∈ U, U ∈ 𝓝[T] x) ∧
    (∀ x ∈ T, ∀ w, w ≠ 0 → projPt w = Y x → (x ∈ U ↔ K w ≠ 0)) ∧
    (∀ x ∈ U, K (f x) = 1 ∧ projPt (f x) = Y x) ∧
    ContinuousOn f U ∧ ∀ x ∈ U, ∀ y ∈ U, Y x = Y y → f x = f y
lemma projector_diff {n : ℕ} {z : Fin (n+1) → ℂ} (nz : z ≠ 0) :
    DifferentiableAt ℝ projPt z := by
  apply differentiableAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j) z :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) j).differentiableAt
  have h (j k : Fin (n+1)) :
      DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j * star (a k)) z :=
    (e j).mul (Complex.conjCLE.differentiableAt.comp z (e k))
  have d : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => ∑ j, a j * star (a j)) z :=
    DifferentiableAt.fun_sum fun j _ => h j j
  simp only [projPt,div_eq_mul_inv]
  exact (h i.1 i.2).mul (d.inv (GraphAtlas.normSum_ne_zero' nz))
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
open MvPolynomial
variable {a m n : ℕ}
lemma unscale (P : MvPolynomial (Fin (a+2)) ℂ) (ne : P ≠ 0) :
    ∃ Q : MvPolynomial (Fin (a+2)) ℂ, Q ≠ 0 ∧ ∀ (s : Fin (a+1) → ℂ) (t : ℂ),
      eval (Fin.cons t s) Q = eval (Fin.cons (s 0*t) s) P := by
  let σ : Fin (a+2) → MvPolynomial (Fin (a+2)) ℂ :=
    Fin.cons (X (Fin.succ 0) * X 0) (fun i => X i.succ)
  let Q := bind₁ σ P
  have eq (s : Fin (a+1) → ℂ) (t : ℂ) :
      eval (Fin.cons t s) Q = eval (Fin.cons (s 0*t) s) P := by
    have h := aeval_bind₁ (Fin.cons (α := fun _ => ℂ) t s) σ P
    simp only [aeval_eq_eval] at h
    rw [show Q = _ from rfl,h]
    congr 2
    funext i
    cases i using Fin.cases <;> simp [σ]
  refine ⟨Q,?_,eq⟩
  intro zero
  apply ne
  apply MvPolynomial.funext_set (fun _ => ({0} : Set ℂ)ᶜ)
    (fun _ => (Set.finite_singleton _).infinite_compl)
  intro x hx
  have nz : Fin.tail x 0 ≠ 0 := hx (Fin.succ 0) (mem_univ _)
  have h := eq (Fin.tail x) (x 0 / Fin.tail x 0)
  rw [zero,map_zero,mul_div_cancel₀ _ nz,Fin.cons_self_tail] at h
  exact h.symm.trans (map_zero _).symm
lemma homogeneous_ratio (P Q : MvPolynomial (Fin (m+1)) ℂ) (x : Fin (m+1) → ℂ) (b : ℂ)
    (he : ∀ c : ℂ, c ≠ 0 → eval (c • x) P = eval (c • x) Q * b) (d : ℕ) :
    eval x (homogeneousComponent d P) = eval x (homogeneousComponent d Q) * b := by
  let R := fun p : MvPolynomial (Fin (m+1)) ℂ =>
    ∑ i ∈ Finset.range (p.totalDegree+1), Polynomial.monomial i (eval x (homogeneousComponent i p))
  have value (p) (t : ℂ) : Polynomial.eval t (R p) = eval (t • x) p := by
    unfold R
    rw [Polynomial.eval_finsetSum]
    conv_rhs => rw [← sum_homogeneousComponent p,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.eval_monomial,eval_smul (homogeneousComponent_mem i p),mul_comm]
  have coeff (p) : (R p).coeff d = eval x (homogeneousComponent d p) := by
    unfold R
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial,Finset.sum_ite_eq',Finset.mem_range]
    split
    · rfl
    next h =>
      rw [homogeneousComponent_eq_zero _ _ (by omega),map_zero]
  have poly : R P = R Q * Polynomial.C b := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine ((Set.finite_singleton (0 : ℂ)).infinite_compl).mono ?_
    intro t ht
    change Polynomial.eval t (R P) = Polynomial.eval t (R Q * Polynomial.C b)
    rw [value,Polynomial.eval_mul,value,Polynomial.eval_C,he t ht]
  rw [← coeff,← coeff,poly,Polynomial.coeff_mul_C]
lemma common_presentation (U : Set (Fin (m+1) → ℂ)) (f : (Fin (m+1) → ℂ) → Fin (n+1) → ℂ)
    (z : Fin (m+1) → ℂ) (hz : z ∈ U) (nz : f z ≠ 0)
    (sc : ∀ x ∈ U, ∀ c : ℂ, c ≠ 0 → c • x ∈ U ∧ f (c • x) = f x)
    (rat : ∀ i, ∃ A B : MvPolynomial (Fin (m+1)) ℂ,
        eval z B ≠ 0 ∧ ∀ x ∈ U, eval x A = eval x B * f x i) :
    ∃ (d : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
      (∀ i, (P i).IsHomogeneous d) ∧ (fun i => eval z (P i)) ≠ 0 ∧
      ∀ x ∈ U, ∃ c : ℂ, (fun i => eval x (P i)) = c • f x := by
  choose A B nb eq using rat
  let Q := ∏ i, B i
  let R := fun i => (∏ k ∈ Finset.univ.erase i, B k) * A i
  have formula (i) (x) (hx : x ∈ U) : eval x (R i) = eval x Q * f x i := by
    dsimp only [R,Q]
    rw [map_mul,eq i x hx,← mul_assoc,← map_mul,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have q : eval z Q ≠ 0 := by
    rw [show Q = ∏ i, B i from rfl,map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => nb i
  have sum : ∑ d ∈ Finset.range (Q.totalDegree+1), eval z (homogeneousComponent d Q) ≠ 0 := by
    rw [← map_sum,sum_homogeneousComponent]
    exact q
  obtain ⟨d,_,nd⟩ := Finset.exists_ne_zero_of_sum_ne_zero sum
  let P := fun i => homogeneousComponent d (R i)
  have hom (x) (hx : x ∈ U) :
      (fun i => eval x (P i)) = eval x (homogeneousComponent d Q) • f x := by
    funext i
    apply homogeneous_ratio
    intro c hc
    obtain ⟨mem,same⟩ := sc x hx c hc
    rw [formula i _ mem,same]
  refine ⟨d,P,fun i => homogeneousComponent_mem d (R i),?_,fun x hx => ⟨_,hom x hx⟩⟩
  rw [hom z hz]
  exact smul_ne_zero nd nz
theorem main : H1 → H2 → H3 → H4 → ProjectiveGraph.H1 := by
  intro scalar projection boundary generic m n a X F sx V C Reg projective dependence z nz xz
  let T := {x : Fin (m+1) → ℂ | x ≠ 0 ∧ projPt x ∈ X}
  let Y := F ∘ projPt
  have cy : ContinuousOn Y T := fun _ h =>
    (F.continuous.continuousAt.comp (projector_diff h.1).continuousAt).continuousWithinAt
  have py : ∀ x ∈ T, ∃ w, w ≠ 0 ∧ projPt w = Y x :=
    fun _ h => projective _ h.2
  obtain ⟨L,dominant⟩ := projection m a X sx
  obtain ⟨U,K,f,zu,sub,dense,op,chart,norm,cf,constant⟩ := generic _ n T Y cy py z ⟨nz,xz⟩
  have fnz (x) (hx : x ∈ U) : f x ≠ 0 := by
    intro e
    have h := (norm x hx).1
    rw [e,map_zero] at h
    exact zero_ne_one h
  have roots (i : Fin (n+1)) : ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧
      ∀ x ∈ U, eval (Fin.cons (L x 0 * f x i) (L x)) P = 0 := by
    let row : V →L[ℂ] (Fin (m+1) → ℂ) :=
      ContinuousLinearMap.pi fun j =>
        K.comp (ContinuousLinearMap.pi fun k => EuclideanSpace.proj (j,k))
    let col : V →L[ℂ] (Fin (m+1) → ℂ) :=
      ContinuousLinearMap.pi fun j => EuclideanSpace.proj (j,i)
    let p : Fin (a+1) → (Fin (a+1) → ℂ) →L[ℂ] ℂ := fun j => ContinuousLinearMap.proj j
    let M : Fin (a+2) → V →L[ℂ] ℂ :=
      Fin.cons ((p 0).comp (L.comp col)) (fun j => (p j).comp (L.comp row))
    obtain ⟨P,ne,zero⟩ := dependence M
    refine ⟨P,ne,?_⟩
    intro x hx
    let v : V := WithLp.toLp 2 (fun jk => x jk.1 * f x jk.2)
    have h : v ∈ C := ⟨projPt x,(sub hx).2,x,f x,(sub hx).1,fnz x hx,rfl,(norm x hx).2,
      fun _ => rfl⟩
    have rv : row v = x := by
      funext j
      change K (x j • f x) = x j
      rw [map_smul,(norm x hx).1,smul_eq_mul,mul_one]
    have cv : col v = f x i • x := by
      funext j
      exact mul_comm _ _
    have read : (fun j => M j v) = Fin.cons (α := fun _ => ℂ) (L x 0 * f x i) (L x) := by
      funext j
      cases j using Fin.cases with
      | zero =>
        dsimp only [M,Fin.cons_zero]
        change L (col v) 0 = L x 0 * f x i
        rw [cv,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
      | succ j =>
        dsimp only [M,Fin.cons_succ]
        change L (row v) j = L x j
        rw [rv]
    rw [← read]
    exact zero v h
  have divisor := boundary _ n a T U Y L K f cy L.continuous.continuousOn sub dense py chart norm roots
  have rational (i : Fin (n+1)) := scalar m a X sx L U (fun x => f x i) dominant sub op divisor
    ((continuous_apply i).comp_continuousOn cf)
    (by
      obtain ⟨P,np,h⟩ := roots i
      obtain ⟨Q,nq,e⟩ := unscale P np
      exact ⟨Q,nq,fun x hx => (e (L x) (f x i)).trans (h x hx)⟩) z zu
  have sc (x) (hx : x ∈ U) (c : ℂ) (hc : c ≠ 0) : c • x ∈ U ∧ f (c • x) = f x := by
    have e := GraphAtlas.projPt_smul x hc
    have t : c • x ∈ T := ⟨smul_ne_zero hc (sub hx).1,e.symm ▸ (sub hx).2⟩
    have eq : Y (c • x) = Y x := congrArg F e
    have u := (chart _ t (f x) (fnz x hx) ((norm x hx).2.trans eq.symm)).mpr
      (by rw [(norm x hx).1]; exact one_ne_zero)
    exact ⟨u,constant _ u x hx eq⟩
  obtain ⟨d,P,hom,nonzero,formula⟩ := common_presentation U f z zu (fnz z zu) sc rational
  refine ⟨d,P,hom,nonzero,?_⟩
  intro w nw xw ne
  let R := fun y i => eval y (P i)
  have ct : Continuous R := continuous_pi fun i => (P i).continuous_eval
  have t : w ∈ T := ⟨nw,xw⟩
  have : (𝓝[U] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense t)
  have rt : Tendsto R (𝓝[U] w) (𝓝 (R w)) := ct.continuousWithinAt
  refine tendsto_nhds_unique_of_eventuallyEq
    ((projector_diff ne).continuousAt.tendsto.comp rt) ((cy w t).mono sub).tendsto ?_
  filter_upwards [self_mem_nhdsWithin,rt.eventually_ne ne] with y hy ny
  obtain ⟨c,eq⟩ := formula y hy
  have nc : c ≠ 0 := by
    intro h
    rw [h,zero_smul] at eq
    exact ny eq
  change projPt (fun i => eval y (P i)) = Y y
  rw [eq,GraphAtlas.projPt_smul _ nc,(norm y hy).2]
end ScalarDescent
end
section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace ConeProjection
lemma strict {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : E → F} {x : E}
    {U : Set E} (hg : DifferentiableOn ℂ g U) (hu : U ∈ 𝓝 x) :
    HasStrictFDerivAt g (fderiv ℂ g x) x := by
  let L := fderiv ℂ g x
  let r := fun y => g y - g x - L (y-x)
  have dr : DifferentiableOn ℂ r U :=
    (hg.sub_const (g x)).sub (L.differentiable.comp_differentiableOn
      (differentiableOn_id.sub_const x))
  have diff := (hg.differentiableAt hu).hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at diff
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨δ,hd,h⟩ := Metric.eventually_nhds_iff.mp ((diff (show 0 < ε/4 by positivity)).and
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hu))
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ/5,by positivity,?_⟩
  rintro ⟨y,z⟩ hyz
  rw [Prod.dist_eq,max_lt_iff] at hyz
  change dist y x < δ / 5 ∧ dist z x < δ / 5 at hyz
  have bound (w : E) (hw : dist w x < δ) : ‖r w‖ ≤ ε/4 * δ := by
    have b : ‖r w‖ ≤ ε/4 * ‖w-x‖ := (h hw).1
    rw [← dist_eq_norm_sub w x] at b
    exact b.trans (mul_le_mul_of_nonneg_left hw.le (by positivity))
  have near (w : E) (hw : w ∈ ball z (δ/2)) : dist w x < δ := by
    rw [mem_ball] at hw
    linarith [dist_triangle w z x]
  have all : ball z (δ/2) ⊆ U := fun w hw => (h (near w hw)).2
  have maps : MapsTo r (ball z (δ/2)) (closedBall (r z) (ε*(δ/2))) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans (by linarith [bound w (near w hw), bound z (by linarith)])
  have mem : y ∈ ball z (δ/2) := by
    rw [mem_ball]
    linarith [dist_triangle y x z,dist_comm x z]
  have d := Complex.dist_le_div_mul_dist_of_mapsTo_ball (dr.mono all) maps mem
  have eq : r y - r z = g y - g z - L (y-z) := by
    simp only [r,map_sub]
    abel
  rw [mul_div_cancel_right₀ _ (show δ/2 ≠ 0 by positivity),dist_eq_norm_sub,
    dist_eq_norm_sub,eq] at d
  exact d
lemma projector_diff {n : ℕ} {z : Fin (n+1) → ℂ} (nz : z ≠ 0) :
    DifferentiableAt ℝ projPt z := by
  apply differentiableAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j) z :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) j).differentiableAt
  have h (j k : Fin (n+1)) :
      DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j * star (a k)) z :=
    (e j).mul (Complex.conjCLE.differentiableAt.comp z (e k))
  have d : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => ∑ j, a j * star (a j)) z :=
    DifferentiableAt.fun_sum fun j _ => h j j
  simp only [projPt,div_eq_mul_inv]
  exact (h i.1 i.2).mul (d.inv (GraphAtlas.normSum_ne_zero' nz))
end ConeProjection
open ConeProjection
theorem sourceProjection : ScalarDescent.H2 := by
  intro m a X sx
  obtain ⟨x,hx⟩ := sx.2.1.nonempty
  obtain ⟨U,V,g,_,hg,_,xV,img,_,_,imm⟩ := sx.2.2 x hx
  obtain ⟨u,hu,_⟩ := img.symm ▸ (show x ∈ X ∩ V from ⟨hx,xV⟩)
  have nz := (hg.2.2 u hu).1
  have du := strict hg.2.1 (hg.1.mem_nhds hu)
  let D := fderiv ℂ g u
  let E := ℂ × HChartSpace a
  let p : E := (1,u)
  let f : E → Fin (m+1) → ℂ := fun t => t.1 • g t.2
  let J : E →L[ℂ] (Fin (m+1) → ℂ) :=
    D.comp (ContinuousLinearMap.snd ℂ ℂ _) + (ContinuousLinearMap.fst ℂ ℂ _).smulRight (g u)
  have df : HasStrictFDerivAt f J p := by
    have h := (ContinuousLinearMap.fst ℂ ℂ (HChartSpace a)).hasStrictFDerivAt.smul
      (du.comp p (ContinuousLinearMap.snd ℂ ℂ (HChartSpace a)).hasStrictFDerivAt)
    rw [show (ContinuousLinearMap.fst ℂ ℂ (HChartSpace a)) p = 1 from rfl,one_smul] at h
    exact h
  have fst_ne : ∀ᶠ t in 𝓝 p, t.1 ≠ 0 := continuousAt_fst.eventually_ne one_ne_zero
  have eq : projPt ∘ f =ᶠ[𝓝 p] (projPt ∘ g) ∘ Prod.snd := by
    filter_upwards [fst_ne] with t ht
    exact GraphAtlas.projPt_smul (g t.2) ht
  have dpf := (projector_diff (show f p ≠ 0 by simpa only [f,p,one_smul] using nz)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)
  have dpg := (projector_diff nz).hasFDerivAt.comp u
    (du.hasFDerivAt.restrictScalars ℝ)
  have e := (dpf.congr_of_eventuallyEq eq.symm).fderiv.symm.trans
    (dpg.comp p (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
  have inj : Function.Injective J := by
    rintro ⟨b,y⟩ ⟨c,z⟩ he
    have same : y = z := by
      apply imm u hu
      rw [show fderiv ℝ (fun t => projPt (g t)) u = _ from dpg.fderiv]
      have h := congrArg (fderiv ℝ projPt (f p)) he
      change (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (b,y) =
        (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (c,z) at h
      rw [e] at h
      exact h
    subst z
    change D y + b • g u = D y + c • g u at he
    exact Prod.ext (smul_left_injective ℂ nz (add_left_cancel he)) rfl
  obtain ⟨A,hA⟩ := LinearMap.exists_leftInverse_of_injective J.toLinearMap
    (LinearMap.ker_eq_bot.mpr inj)
  let B : E ≃L[ℂ] (Fin (a+1) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [E,HChartSpace,Module.finrank_prod,add_comm])
  let L := B.toContinuousLinearMap.comp A.toContinuousLinearMap
  have split : L.comp J = B.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    change B ((A.comp J.toLinearMap) v) = B v
    rw [hA]
    rfl
  have dh := L.hasStrictFDerivAt.comp p df
  rw [split] at dh
  refine ⟨L,L (f p),?_⟩
  rw [← dh.map_nhds_eq_of_equiv,Filter.mem_map]
  have snd_mem : ∀ᶠ t in 𝓝 p, t.2 ∈ U :=
    continuousAt_snd.preimage_mem_nhds (hg.1.mem_nhds hu)
  filter_upwards [fst_ne,snd_mem] with t ht hu'
  obtain ⟨gn,gx⟩ := hg.2.2 t.2 hu'
  exact ⟨f t,⟨smul_ne_zero ht gn,by rw [show f t = t.1 • g t.2 from rfl,GraphAtlas.projPt_smul _ ht]; exact gx⟩,rfl⟩
end
section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace Missing
open Polynomial
variable {n a : ℕ}
noncomputable def form (P : Polynomial (MvPolynomial (Fin (a+1)) ℂ))
    (s : Fin (a+1) → ℂ) (u v : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (P.natDegree+1),
    MvPolynomial.eval s (P.coeff j) * u^j * v^(P.natDegree-j)
lemma scale (P : Polynomial (MvPolynomial (Fin (a+1)) ℂ))
    (s : Fin (a+1) → ℂ) (u v : ℂ) :
    form P s (v*u) v = eval₂ (MvPolynomial.eval s) u P * v^P.natDegree := by
  rw [form,eval₂_eq_sum_range,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have le : j ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [mul_pow,show v^P.natDegree = v^j * v^(P.natDegree-j) by rw [← pow_add,Nat.add_sub_of_le le]]
  ring
lemma at_infinity (P : Polynomial (MvPolynomial (Fin (a+1)) ℂ))
    (s : Fin (a+1) → ℂ) (u : ℂ) :
    form P s u 0 = MvPolynomial.eval s P.leadingCoeff * u^P.natDegree := by
  rw [form,Finset.sum_eq_single_of_mem P.natDegree (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · simp
  intro j hj ne
  have le : j ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [zero_pow (show P.natDegree-j ≠ 0 by omega),mul_zero]
lemma column (w : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    (fun j => projPt w (j,i)) =
      (star (w i) / ∑ j, w j * star (w j)) • w := by
  funext j
  simp only [projPt,Pi.smul_apply,smul_eq_mul]
  ring
end Missing
open Missing
theorem divisorBoundary : ScalarDescent.H3 := by
  intro A _ n a T U Y L K f cy cl sub dense projective chart normalized roots
  choose Q hQ zeros using roots
  let P := fun i => MvPolynomial.finSuccEquiv ℂ (a+1) (Q i)
  have ne (i) : (P i).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr
      ((map_ne_zero_iff _ (MvPolynomial.finSuccEquiv ℂ (a+1)).injective).mpr (hQ i))
  refine ⟨MvPolynomial.X 0 * ∏ i, (P i).leadingCoeff,
    mul_ne_zero (MvPolynomial.X_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun i _ => ne i),?_⟩
  intro x hx nonzero
  obtain ⟨w,nw,ew⟩ := projective x hx
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact nw (funext h)
  rw [map_mul,MvPolynomial.eval_X,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at nonzero
  let col := fun y j => Y y (j,i)
  let b := fun y => K (col y)
  let u := fun y => L y 0 * col y i
  let Φ := fun y => form (P i) (L y) (u y) (b y)
  have cc : ContinuousOn col T := continuousOn_pi.mpr fun j =>
    (continuous_apply (j,i)).comp_continuousOn cy
  have cb : ContinuousOn b T := K.continuous.comp_continuousOn cc
  have cu : ContinuousOn u T := ((continuous_apply 0).comp_continuousOn cl).mul
    ((continuous_apply i).comp_continuousOn cc)
  have cf : ContinuousOn Φ T := by
    apply continuousOn_finsetSum
    intro j _
    exact ((((P i).coeff j).continuous_eval.comp_continuousOn cl).mul (cu.pow j)).mul (cb.pow _)
  have vanish : EqOn Φ (fun _ => 0) U := by
    intro y hy
    obtain ⟨norm,point⟩ := normalized y hy
    have e : col y = b y • f y := by
      dsimp only [b,col]
      rw [← point,column,map_smul,norm,smul_eq_mul,mul_one]
    have eq : u y = b y * (L y 0 * f y i) := by
      unfold u
      rw [e,Pi.smul_apply,smul_eq_mul]
      ring
    have zero := zeros i y hy
    rw [MvPolynomial.eval_eq_eval_mv_eval',Polynomial.eval_map] at zero
    change form (P i) (L y) (u y) (b y) = 0
    rw [eq,scale]
    exact mul_eq_zero_of_left zero _
  have h : form (P i) (L x) (u x) (b x) = 0 :=
    vanish.of_subset_closure cf continuousOn_const sub dense hx
  rw [chart x hx w nw ew]
  intro hw
  have z : b x = 0 := by
    dsimp only [b,col]
    rw [← ew,column,map_smul,hw,smul_zero]
  have nz : u x ≠ 0 := by
    refine mul_ne_zero nonzero.1 ?_
    dsimp only [col]
    rw [← ew]
    exact div_ne_zero (mul_ne_zero hi (star_ne_zero.mpr hi)) (GraphAtlas.normSum_ne_zero' nw)
  rw [z,at_infinity] at h
  exact mul_ne_zero (nonzero.2 i (Finset.mem_univ _)) (pow_ne_zero _ nz) h
end
section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GenericChart
variable {n : ℕ}
lemma avoids {ι : Type} [Countable ι] (w : ι → Fin (n+1) → ℂ) (nz : ∀ i, w i ≠ 0) :
    ∃ K : (Fin (n+1) → ℂ) →L[ℂ] ℂ, ∀ i, K (w i) ≠ 0 := by
  let ev := fun i => ContinuousLinearMap.apply ℂ ℂ (w i)
  have surj (i) : Function.Surjective (ev i) := by
    obtain ⟨j,hj⟩ : ∃ j, w i j ≠ 0 := by
      by_contra! h
      exact nz i (funext h)
    intro t
    refine ⟨(t / w i j) • ContinuousLinearMap.proj (R := ℂ) j,?_⟩
    exact div_mul_cancel₀ t hj
  have d : Dense (⋂ i, ev i ⁻¹' ({0} : Set ℂ)ᶜ) :=
    dense_iInter_of_isOpen
      (fun i => isClosed_singleton.isOpen_compl.preimage (ev i).continuous)
      (fun i => (dense_compl_singleton (0 : ℂ)).preimage ((ev i).isOpenMap (surj i)))
  obtain ⟨K,hK⟩ := d.nonempty
  exact ⟨K,fun i => mem_iInter.mp hK i⟩
lemma column (w : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    (fun j => projPt w (j,i)) =
      (star (w i) / ∑ j, w j * star (w j)) • w := by
  funext j
  simp only [projPt,Pi.smul_apply,smul_eq_mul]
  ring
lemma criterion (K : (Fin (n+1) → ℂ) →L[ℂ] ℂ) (w : Fin (n+1) → ℂ) (nw : w ≠ 0) :
    K w ≠ 0 ↔ ∃ i, K (fun j => projPt w (j,i)) ≠ 0 := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra! h'
      exact nw (funext h')
    refine ⟨i,?_⟩
    rw [column,map_smul,smul_eq_mul]
    exact mul_ne_zero (div_ne_zero (star_ne_zero.mpr hi) (GraphAtlas.normSum_ne_zero' nw)) h
  rintro ⟨i,hi⟩ h
  rw [column,map_smul,h,smul_zero] at hi
  exact hi rfl
end GenericChart
open GenericChart
theorem genericChart : ScalarDescent.H4 := by
  intro A _ _ n T Y cy projective z hz
  choose! w nw ew using projective
  obtain ⟨D,count,dense⟩ := TopologicalSpace.exists_countable_dense T
  let E := insert (⟨z,hz⟩ : T) D
  have : Countable E := (count.insert _).to_subtype
  obtain ⟨K,hK⟩ := avoids (fun x : E => w x.val.val) (fun x => nw _ x.val.property)
  let c := fun (i : Fin (n+1)) x j => Y x (j,i)
  let U := {x | x ∈ T ∧ ∃ i, K (c i x) ≠ 0}
  have chart (x) (hx : x ∈ T) (v) (nv : v ≠ 0) (pv : projPt v = Y x) :
      x ∈ U ↔ K v ≠ 0 := by
    rw [criterion K v nv,pv]
    exact and_iff_right hx
  have inside (x : E) : x.val.val ∈ U :=
    (chart _ x.val.property _ (nw _ x.val.property) (ew _ x.val.property)).mpr (hK x)
  have sub : U ⊆ T := fun _ p => p.1
  have all : T ⊆ closure U := by
    intro x hx
    have h := mem_closure_image continuous_subtype_val.continuousAt (dense (⟨x,hx⟩ : T))
    exact closure_mono (show Subtype.val '' D ⊆ U from by
      rintro _ ⟨d,hd,rfl⟩
      exact inside ⟨d,mem_insert_of_mem _ hd⟩) h
  have cc (i) : ContinuousOn (c i) T := continuousOn_pi.mpr fun j =>
    (continuous_apply (j,i)).comp_continuousOn cy
  have ck (i) := K.continuous.comp_continuousOn (cc i)
  have op (x) (hx : x ∈ U) : U ∈ 𝓝[T] x := by
    obtain ⟨i,hi⟩ := hx.2
    filter_upwards [self_mem_nhdsWithin, (ck i x hx.1).tendsto.eventually (eventually_ne_nhds hi)]
      with y hy hy'
    exact ⟨hy,i,hy'⟩
  let f := fun x => (K (w x))⁻¹ • w x
  have normalized (x) (hx : x ∈ U) : K (f x) = 1 ∧ projPt (f x) = Y x := by
    have h := (chart x hx.1 _ (nw x hx.1) (ew x hx.1)).mp hx
    unfold f
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ h,GraphAtlas.projPt_smul _ (inv_ne_zero h)]
    exact ⟨rfl,ew x hx.1⟩
  have loc (x) (hx : x ∈ U) (i) (hi : K (c i x) ≠ 0) :
      f x = (K (c i x))⁻¹ • c i x := by
    obtain ⟨norm,proj⟩ := normalized x hx
    have e : c i x = K (c i x) • f x := by
      dsimp only [c]
      rw [← proj,column,map_smul,norm,smul_eq_mul,mul_one]
    exact (inv_smul_eq_iff₀ hi).mpr e |>.symm
  refine ⟨U,K,f,inside ⟨⟨z,hz⟩,mem_insert _ _⟩,sub,all,op,chart,normalized,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hx.2
    refine ((((ck i).mono sub x hx).inv₀ hi).smul ((cc i).mono sub x hx)).congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [self_mem_nhdsWithin, ((ck i).mono sub x hx).tendsto.eventually (eventually_ne_nhds hi)]
      with y hy hy'
    exact loc y hy i hy'
  intro x hx y hy eq
  obtain ⟨i,hi⟩ := hx.2
  have ce : c i x = c i y := by simp only [c,eq]
  rw [loc x hx i hi,loc y hy i (ce ▸ hi),ce]
end
section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace FiniteDescent
def H1 : Prop :=
  ∀ (d : ℕ) (U : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → ℂ),
    IsOpen U → (∃ q : MvPolynomial (Fin d) ℂ, q ≠ 0 ∧
       ∀ x, MvPolynomial.eval x q ≠ 0 → x ∈ U) →
    ContinuousOn f U →
    (∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ U,
       MvPolynomial.eval (Fin.cons (f x) x) P = 0) →
    ∀ z ∈ U, ∃ A B : MvPolynomial (Fin d) ℂ,
       MvPolynomial.eval z B ≠ 0 ∧
       ∀ x ∈ U, MvPolynomial.eval x A = MvPolynomial.eval x B * f x
def H2 : Prop :=
  ∀ (m a : ℕ) (X : Set (HSpace m)), CompactCharted m a X →
  let T := {z : Fin (m+1) → ℂ | z ≠ 0 ∧ projPt z ∈ X}
  ∀ U ⊆ T, (∀ x ∈ U, U ∈ 𝓝[T] x) →
  (∃ p : MvPolynomial (Fin (m+1)) ℂ, (∃ t ∈ T, MvPolynomial.eval t p ≠ 0) ∧
    ∀ x ∈ T, MvPolynomial.eval x p ≠ 0 → x ∈ U) →
  ∀ z ∈ U, ∃ (M : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+1) → ℂ))
      (θ : (Fin (m+1) → ℂ) →L[ℂ] ℂ) (V : Set (Fin (a+1) → ℂ)) (r : ℕ)
      (g : (Fin (a+1) → ℂ) → Fin r → Fin (m+1) → ℂ),
    IsOpen V ∧ M z ∈ V ∧
    (∃ q : MvPolynomial (Fin (a+1)) ℂ, q ≠ 0 ∧
      ∀ y, MvPolynomial.eval y q ≠ 0 → y ∈ V) ∧
    (∀ y ∈ V, (∀ i, g y i ∈ U ∧ M (g y i) = y) ∧
      (∀ t ∈ T, M t = y → ∃ i, g y i = t)) ∧
    T ⊆ closure {t | t ∈ T ∧ M t ∈ V} ∧
    Function.Injective (fun i => θ (g (M z) i)) ∧
    (∀ y ∈ V, ∃ σ : (Fin (a+1) → ℂ) → Equiv.Perm (Fin r),
      ∀ i, ContinuousAt (fun x => g x (σ x i)) y) ∧
    (∀ A B : MvPolynomial (Fin (m+1)) ℂ,
      (∀ x ∈ T, MvPolynomial.eval x A * MvPolynomial.eval x B = 0) →
      (∀ x ∈ T, MvPolynomial.eval x A = 0) ∨ (∀ x ∈ T, MvPolynomial.eval x B = 0)) ∧
    (∀ A : MvPolynomial (Fin (m+1)) ℂ,
      ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
        MvPolynomial.eval (Fin.cons (MvPolynomial.eval x A) (M x)) P = 0)
def H3 : Prop :=
  ∀ (m d : ℕ) (T : Set (Fin m → ℂ))
    (L M : (Fin m → ℂ) →L[ℂ] (Fin d → ℂ)) (f : (Fin m → ℂ) → ℂ),
    (∃ b, L '' T ∈ 𝓝 b) →
    (∀ A B : MvPolynomial (Fin m) ℂ,
      (∀ x ∈ T, MvPolynomial.eval x A * MvPolynomial.eval x B = 0) →
      (∀ x ∈ T, MvPolynomial.eval x A = 0) ∨ (∀ x ∈ T, MvPolynomial.eval x B = 0)) →
    (∀ A : MvPolynomial (Fin m) ℂ,
      ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
        MvPolynomial.eval (Fin.cons (MvPolynomial.eval x A) (M x)) P = 0) →
    (∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
        MvPolynomial.eval (Fin.cons (f x) (L x)) P = 0) →
    ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
        MvPolynomial.eval (Fin.cons (f x) (M x)) P = 0
def H4 : Prop :=
  ∀ (d r : ℕ) (V : Set (Fin d → ℂ)) (v w : (Fin d → ℂ) → Fin r → ℂ),
  let roots := fun h : (Fin d → ℂ) → Fin r → ℂ => ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧
    ∀ x ∈ V, ∀ i : Fin r, MvPolynomial.eval (Fin.cons (h x i) x) P = 0
  let W := {t : Fin (d+1) → ℂ | Fin.tail t ∈ V}
  let good := fun F : (Fin (d+1) → ℂ) → ℂ => ContinuousOn F W ∧
    ∃ P : MvPolynomial (Fin (d+2)) ℂ, P ≠ 0 ∧
      ∀ t ∈ W, MvPolynomial.eval (Fin.cons (F t) t) P = 0
  roots v → roots w →
  (∀ y ∈ V, ∃ σ : (Fin d → ℂ) → Equiv.Perm (Fin r), ∀ i,
    ContinuousAt (fun x => v x (σ x i)) y ∧ ContinuousAt (fun x => w x (σ x i)) y) →
  ∃ N D : (Fin (d+1) → ℂ) → ℂ, good N ∧ good D ∧
    ∀ x ∈ V, ∀ i, N (Fin.cons (v x i) x) = D (Fin.cons (v x i) x) * w x i ∧
      (Function.Injective (v x) → D (Fin.cons (v x i) x) ≠ 0)
open MvPolynomial
variable {m d : ℕ}
lemma linear_poly (L : (Fin m → ℂ) →L[ℂ] ℂ) :
    ∃ p : MvPolynomial (Fin m) ℂ, ∀ x, eval x p = L x := by
  let b := Pi.basisFun ℂ (Fin m)
  refine ⟨∑ i, X i * C (L (b i)),fun x => ?_⟩
  have h : ∑ i, x i • b i = x := b.sum_repr x
  have k := congrArg L h
  simpa only [map_sum,map_mul,eval_X,eval_C,map_smul,smul_eq_mul] using k
lemma linear_pull (L : (Fin m → ℂ) →L[ℂ] (Fin d → ℂ)) :
    ∃ F : MvPolynomial (Fin d) ℂ →+* MvPolynomial (Fin m) ℂ,
      ∀ p x, eval x (F p) = eval (L x) p := by
  choose P h using fun i => linear_poly ((ContinuousLinearMap.proj i).comp L)
  refine ⟨(bind₁ P).toRingHom,fun p x => ?_⟩
  have h' := aeval_bind₁ x P p
  simp only [aeval_eq_eval] at h'
  have e : (fun i => eval x (P i)) = L x := funext fun i => h i x
  rw [e] at h'
  exact h'
lemma dominant_nonzero {s : Set (Fin d → ℂ)} (dom : ∃ b, s ∈ 𝓝 b)
    {q : MvPolynomial (Fin d) ℂ} (ne : q ≠ 0) : ∃ x ∈ s, eval x q ≠ 0 := by
  obtain ⟨b,hb⟩ := dom
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hb
  by_contra! h
  apply ne
  apply MvPolynomial.funext_set (fun i => ball (b i) r)
    (fun i => infinite_of_mem_nhds _ (ball_mem_nhds _ hr))
  intro x hx
  rw [map_zero]
  apply h x
  apply sub
  rw [mem_ball,dist_eq_norm_sub,pi_norm_lt_iff hr]
  intro i
  have hi := hx i (mem_univ _)
  rw [mem_ball,dist_eq_norm_sub] at hi
  exact hi
lemma all_root {U T : Set (Fin m → ℂ)} {f : (Fin m → ℂ) → ℂ}
    {L : (Fin m → ℂ) →L[ℂ] (Fin d → ℂ)}
    {q : MvPolynomial (Fin d) ℂ} (nq : q ≠ 0)
    (op : ∀ x ∈ T, eval (L x) q ≠ 0 → x ∈ U)
    (h : ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ U,
      eval (Fin.cons (f x) (L x)) P = 0) :
    ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
      eval (Fin.cons (f x) (L x)) P = 0 := by
  obtain ⟨P,np,eq⟩ := h
  refine ⟨P * rename Fin.succ q,mul_ne_zero np
    ((map_ne_zero_iff _ (rename_injective _ (Fin.succ_injective _))).mpr nq),?_⟩
  intro x hx
  rw [map_mul,eval_rename]
  by_cases z : eval (L x) q = 0
  · apply mul_eq_zero_of_right
    simpa only [Function.comp_def,Fin.cons_succ] using z
  rw [eq x (op x hx z),zero_mul]
lemma formula_on_sheets {r : ℕ} (V : Set (Fin d → ℂ)) (op : IsOpen V)
    (U : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → ℂ) (cf : ContinuousOn f U)
    (g : (Fin d → ℂ) → Fin r → Fin m → ℂ) (θ : (Fin m → ℂ) →L[ℂ] ℂ)
    (sub : ∀ y ∈ V, ∀ i, g y i ∈ U)
    (localSplit : ∀ y ∈ V, ∃ σ : (Fin d → ℂ) → Equiv.Perm (Fin r),
       ∀ i, ContinuousAt (fun x => g x (σ x i)) y) :
    ∀ y ∈ V, ∃ σ : (Fin d → ℂ) → Equiv.Perm (Fin r), ∀ i,
       ContinuousAt (fun x => θ (g x (σ x i))) y ∧
       ContinuousAt (fun x => f (g x (σ x i))) y := by
  intro y hy
  obtain ⟨σ,h⟩ := localSplit y hy
  refine ⟨σ,fun i => ⟨θ.continuous.continuousAt.comp (h i),?_⟩⟩
  have t : Tendsto (fun x => g x (σ x i)) (𝓝 y) (𝓝[U] g y (σ y i)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨h i, (show ∀ᶠ x in 𝓝 y, x ∈ V from op.mem_nhds hy).mono fun x hx => sub x hx _⟩
  exact (cf _ (sub y hy _)).tendsto.comp t
theorem main : H1 → H2 → H3 → H4 → ScalarDescent.H1 := by
  intro affine project transfer interp m a X sx T L U f dom sub op basic cf hp z hz
  obtain ⟨q,nq,cover⟩ := basic
  obtain ⟨l,hl⟩ := linear_pull L
  obtain ⟨_,⟨y,hy,rfl⟩,ny⟩ := dominant_nonzero dom nq
  obtain ⟨M,θ,V,r,g,vo,vz,base,sheets,dense,separate,loc,domain,alg⟩ :=
    project m a X sx U sub op ⟨l q,⟨y,hy,(hl q y).symm ▸ ny⟩,
      fun x hx h => cover x hx (by rwa [hl] at h)⟩ z hz
  obtain ⟨p,pe⟩ := linear_poly θ
  obtain ⟨P,np,hP⟩ := alg p
  obtain ⟨Q,nQ,hQ⟩ := transfer _ _ T L M f dom domain alg (all_root nq cover hp)
  let v := fun x i => θ (g x i)
  let w := fun x i => f (g x i)
  have vp : ∀ x ∈ V, ∀ i, eval (Fin.cons (v x i) x) P = 0 := by
    intro x hx i
    obtain ⟨u,h⟩ := (sheets x hx).1 i
    have e := hP _ (sub u)
    rw [pe,h] at e
    exact e
  have wp : ∀ x ∈ V, ∀ i, eval (Fin.cons (w x i) x) Q = 0 := by
    intro x hx i
    obtain ⟨u,h⟩ := (sheets x hx).1 i
    have e := hQ _ (sub u)
    rw [h] at e
    exact e
  obtain ⟨N,D,hn,hd,ch⟩ := interp _ _ V v w ⟨P,np,vp⟩ ⟨Q,nQ,wp⟩
    (formula_on_sheets V vo U f cf g θ (fun y h i => ((sheets y h).1 i).1) loc)
  let W := {t : Fin (a+2) → ℂ | Fin.tail t ∈ V}
  have wo : IsOpen W :=
    vo.preimage (show Continuous (fun t : Fin (a+2) → ℂ => Fin.tail t) from
      continuous_pi fun i => continuous_apply i.succ)
  obtain ⟨b,nb,hb⟩ := base
  have wb : ∃ q : MvPolynomial (Fin (a+2)) ℂ, q ≠ 0 ∧ ∀ t, eval t q ≠ 0 → t ∈ W := by
    refine ⟨rename Fin.succ b,(map_ne_zero_iff _ (rename_injective _ (Fin.succ_injective _))).mpr nb,?_⟩
    intro t ht
    rw [eval_rename] at ht
    exact hb _ ht
  let J : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+2) → ℂ) :=
    ContinuousLinearMap.pi (Fin.cons (α := fun _ => (Fin (m+1) → ℂ) →L[ℂ] ℂ)
      θ (fun j => (ContinuousLinearMap.proj j).comp M))
  have je (x) : J x = Fin.cons (α := fun _ => ℂ) (θ x) (M x) := by
    funext i
    cases i using Fin.cases <;> simp [J]
  have jm (x) (h : M x ∈ V) : J x ∈ W := by
    change Fin.tail (J x) ∈ V
    rwa [je,Fin.tail_cons]
  have vals (x) (t : x ∈ T) (h : M x ∈ V) :
      N (J x) = D (J x) * f x ∧ (Function.Injective (v (M x)) → D (J x) ≠ 0) := by
    obtain ⟨i,e⟩ := (sheets _ h).2 x t rfl
    have s := ch _ h i
    rw [show v (M x) i = θ x from congrArg θ e,show w (M x) i = f x from congrArg f e,← je] at s
    exact s
  obtain ⟨A,B,nb,ea⟩ := affine _ W N wo wb hn.1 hn.2 _ (jm z vz)
  obtain ⟨C,D',nd,ec⟩ := affine _ W D wo wb hd.1 hd.2 _ (jm z vz)
  obtain ⟨F,ef⟩ := linear_pull J
  refine ⟨F (A*D'),F (B*C),?_,?_⟩
  · rw [ef,map_mul,ec _ (jm _ vz)]
    exact mul_ne_zero nb (mul_ne_zero nd ((vals z (sub hz) vz).2 separate))
  let S := {x | x ∈ T ∧ M x ∈ V}
  have su : S ⊆ U := by
    intro x hx
    obtain ⟨i,e⟩ := (sheets _ hx.2).2 x hx.1 rfl
    exact e ▸ ((sheets _ hx.2).1 i).1
  have e : EqOn (fun x => eval x (F (A*D'))) (fun x => eval x (F (B*C)) * f x) S := by
    intro x hx
    dsimp only
    rw [ef,ef,map_mul,map_mul,ea _ (jm _ hx.2),ec _ (jm _ hx.2),(vals _ hx.1 hx.2).1]
    ring
  have agree := e.of_subset_closure (F (A*D')).continuous_eval.continuousOn
    ((F (B*C)).continuous_eval.continuousOn.mul cf) su (sub.trans dense)
  exact fun x hx => agree hx
end FiniteDescent
end
section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
open MvPolynomial
variable {m d : ℕ}
lemma linear_poly (L : (Fin m → ℂ) →L[ℂ] ℂ) :
    ∃ p : MvPolynomial (Fin m) ℂ, ∀ x, eval x p = L x := by
  let b := Pi.basisFun ℂ (Fin m)
  refine ⟨∑ i, X i * C (L (b i)),fun x => ?_⟩
  have h : ∑ i, x i • b i = x := b.sum_repr x
  have k := congrArg L h
  simpa only [map_sum,map_mul,eval_X,eval_C,map_smul,smul_eq_mul] using k
lemma linear_pull (L : (Fin m → ℂ) →L[ℂ] (Fin d → ℂ)) :
    ∃ F : MvPolynomial (Fin d) ℂ →+* MvPolynomial (Fin m) ℂ,
      ∀ p x, eval x (F p) = eval (L x) p := by
  choose P h using fun i => linear_poly ((ContinuousLinearMap.proj i).comp L)
  refine ⟨(bind₁ P).toRingHom,fun p x => ?_⟩
  have h' := aeval_bind₁ x P p
  simp only [aeval_eq_eval] at h'
  have e : (fun i => eval x (P i)) = L x := funext fun i => h i x
  rw [e] at h'
  exact h'
lemma dominant_nonzero {s : Set (Fin d → ℂ)} (dom : ∃ b, s ∈ 𝓝 b)
    {q : MvPolynomial (Fin d) ℂ} (ne : q ≠ 0) : ∃ x ∈ s, eval x q ≠ 0 := by
  obtain ⟨b,hb⟩ := dom
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hb
  by_contra! h
  apply ne
  apply MvPolynomial.funext_set (fun i => ball (b i) r)
    (fun i => infinite_of_mem_nhds _ (ball_mem_nhds _ hr))
  intro x hx
  rw [map_zero]
  apply h x
  apply sub
  rw [mem_ball,dist_eq_norm_sub,pi_norm_lt_iff hr]
  intro i
  have hi := hx i (mem_univ _)
  rw [mem_ball,dist_eq_norm_sub] at hi
  exact hi
open MvPolynomial
variable {k : ℕ} {I : Type}
noncomputable def table (l : I → Fin k → ℂ) :
    MvPolynomial (Fin k) ℂ →+* (I → ℂ) where
  toFun p i := eval (l i) p
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
def rootOver {R A : Type} [CommRing R] [CommRing A] (e : R →+* A) (a : A) : Prop :=
  ∃ p : Polynomial R, p ≠ 0 ∧ Polynomial.eval₂ e a p = 0
lemma root_iff {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (a : A) :
    rootOver (algebraMap R A) a ↔ IsAlgebraic R a := by
  simp only [rootOver,IsAlgebraic,Polynomial.aeval_def]
lemma change_ring {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    [NoZeroDivisors S] (i l : R →+* S) (j : S →+* A) (hi : Function.Injective i)
    (hl : ∀ s, rootOver l s) (a : A) (h : rootOver (j.comp i) a) :
    rootOver (j.comp l) a := by
  let : Algebra R S := l.toAlgebra
  let : Algebra S A := j.toAlgebra
  let : Algebra R A := (j.comp l).toAlgebra
  have tower : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have base : Algebra.IsAlgebraic R S := ⟨fun s => (root_iff s (R := R)).mp (hl s)⟩
  have alg : IsAlgebraic S a := by
    obtain ⟨p,np,z⟩ := h
    refine ⟨p.map i,(Polynomial.map_ne_zero_iff hi).mpr np,?_⟩
    rw [Polynomial.aeval_def,Polynomial.eval₂_map]
    exact z
  exact (root_iff a (R := R)).mpr (alg.restrictScalars R)
lemma table_apply (l : I → Fin k → ℂ) (p : MvPolynomial (Fin k) ℂ) (i : I) :
    table l p i = eval (l i) p := rfl
lemma at_one (l : I → Fin k → ℂ) (f : I → ℂ)
    (P : Polynomial (MvPolynomial (Fin k) ℂ)) (i : I) :
    Polynomial.eval₂ (eval (l i)) (f i) P = (Polynomial.eval₂ (table l) f P) i := by
  rw [Polynomial.eval₂_eq_sum_range,Polynomial.eval₂_eq_sum_range,Finset.sum_apply]
  simp only [Pi.mul_apply,Pi.pow_apply,table_apply]
lemma table_roots (l : I → Fin k → ℂ) (f : I → ℂ) :
    rootOver (table l) f ↔
    ∃ P : MvPolynomial (Fin (k+1)) ℂ, P ≠ 0 ∧ ∀ i, eval (Fin.cons (f i) (l i)) P = 0 := by
  unfold rootOver
  rw [(finSuccEquiv ℂ k).surjective.exists]
  apply exists_congr
  intro P
  rw [map_ne_zero_iff _ (finSuccEquiv ℂ k).injective]
  apply and_congr_right
  intro _
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [MvPolynomial.eval_eq_eval_mv_eval',Polynomial.eval_map,at_one,Pi.zero_apply]
theorem algebraicValues : FiniteDescent.H3 := by
  intro m d T L M f dom domain coord old
  obtain ⟨ls,rl⟩ := linear_pull L
  obtain ⟨ms,rm⟩ := linear_pull M
  let e := table (fun x : T => x.val)
  let R := MvPolynomial (Fin d) ℂ
  let S := e.range
  let A := T → ℂ
  let l : R →+* S := e.rangeRestrict.comp ls
  let m' : R →+* S := e.rangeRestrict.comp ms
  let j : S →+* A := S.subtype
  have eval_l (p : R) (x : T) : j (l p) x = eval (L x.val) p := rl p x.val
  have ev_m (p : R) (x : T) : j (m' p) x = eval (M x.val) p := rm p x.val
  have inj : Function.Injective l := by
    intro p q eq
    by_contra ne
    obtain ⟨_,⟨x,hx,rfl⟩,neq⟩ := dominant_nonzero dom (sub_ne_zero.mpr ne)
    have h := congrArg (fun t => j t ⟨x,hx⟩) eq
    change j (l p) _ = j (l q) _ at h
    rw [eval_l,eval_l] at h
    exact neq ((map_sub _ _ _).trans (sub_eq_zero.mpr h))
  have nz : NoZeroDivisors S := by
    constructor
    intro u v uv
    obtain ⟨P,hp⟩ := u.property
    obtain ⟨Q,hq⟩ := v.property
    have h : ∀ x ∈ T, eval x P * eval x Q = 0 := by
      intro x hx
      change (e P * e Q) (⟨x,hx⟩ : T) = 0
      rw [hp,hq]
      exact congrFun (congrArg j uv) ⟨x,hx⟩
    rcases domain P Q h with h|h
    · left
      apply Subtype.ext
      exact hp.symm.trans (funext fun x => h x.val x.property)
    right
    apply Subtype.ext
    exact hq.symm.trans (funext fun x => h x.val x.property)
  have alg (u : S) : rootOver m' u := by
    obtain ⟨P,hp⟩ := u.property
    obtain ⟨Q,nq,eq⟩ := coord P
    have a : rootOver (table (fun x : T => M x.val)) (j u) := by
      apply (table_roots (fun x : T => M x.val) (j u)).mpr
      refine ⟨Q,nq,fun x => ?_⟩
      change eval (Fin.cons (u.val x) (M x.val)) Q = 0
      rw [← hp]
      exact eq x.val x.property
    obtain ⟨p,np,z⟩ := a
    refine ⟨p,np,?_⟩
    have ev : j.comp m' = table (fun x : T => M x.val) := by
      apply RingHom.ext
      intro q
      funext x
      rw [RingHom.comp_apply,table_apply]
      exact ev_m q x
    apply (show Function.Injective j from Subtype.val_injective)
    rw [Polynomial.hom_eval₂,ev,z,map_zero]
  let F := fun x : T => f x.val
  have root : rootOver (j.comp l) F := by
    have ev : j.comp l = table (fun x : T => L x.val) := by
      apply RingHom.ext
      intro q
      funext x
      rw [RingHom.comp_apply,table_apply]
      exact eval_l q x
    rw [ev,table_roots]
    obtain ⟨Q,nq,eq⟩ := old
    exact ⟨Q,nq,fun x => eq x.val x.property⟩
  have c := change_ring l m' j inj alg F root
  have ev : j.comp m' = table (fun x : T => M x.val) := by
    apply RingHom.ext
    intro q
    funext x
    rw [RingHom.comp_apply,table_apply]
    exact ev_m q x
  rw [ev,table_roots] at c
  obtain ⟨P,np,zero⟩ := c
  exact ⟨P,np,fun x hx => zero ⟨x,hx⟩⟩
end
section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
open MvPolynomial
variable {k : ℕ} {I : Type}
variable {r d : ℕ}
noncomputable def interp (v w : Fin r → ℂ) (u : ℂ) : ℂ :=
  ∑ i, (∏ j, if j = i then 1 else u - v j) * w i
lemma permute (v w : Fin r → ℂ) (u : ℂ) (σ : Equiv.Perm (Fin r)) :
    interp (v ∘ σ) (w ∘ σ) u = interp v w u := by
  apply Fintype.sum_equiv σ
  intro i
  congr 1
  apply Fintype.prod_equiv σ
  intro j
  simp only [Function.comp_apply,σ.injective.eq_iff]
lemma plug (v w : Fin r → ℂ) (i : Fin r) :
    interp v w (v i) = (∏ j, if j = i then 1 else v i - v j) * w i := by
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
  intro k _ ne
  apply mul_eq_zero_of_left
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [if_neg ne.symm,sub_self]
noncomputable def sectionValue (v w : (Fin d → ℂ) → Fin r → ℂ)
    (t : Fin (d+1) → ℂ) : ℂ := interp (v (Fin.tail t)) (w (Fin.tail t)) (t 0)
lemma csum {A : Type} [TopologicalSpace A] {x : A} {f : Fin r → A → ℂ}
    (hf : ∀ i, ContinuousAt (f i) x) : ContinuousAt (fun y => ∑ i, f i y) x :=
  tendsto_finsetSum _ fun i _ => hf i
lemma cprod {A : Type} [TopologicalSpace A] {x : A} {f : Fin r → A → ℂ}
    (hf : ∀ i, ContinuousAt (f i) x) : ContinuousAt (fun y => ∏ i, f i y) x :=
  tendsto_finsetProd _ fun i _ => hf i
lemma cont_value (V : Set (Fin d → ℂ)) (v w : (Fin d → ℂ) → Fin r → ℂ)
    (localSplit : ∀ y ∈ V, ∃ σ : (Fin d → ℂ) → Equiv.Perm (Fin r), ∀ i,
      ContinuousAt (fun x => v x (σ x i)) y ∧ ContinuousAt (fun x => w x (σ x i)) y) :
    ContinuousOn (sectionValue v w) {t | Fin.tail t ∈ V} := by
  intro t ht
  obtain ⟨σ,h⟩ := localSplit (Fin.tail t) ht
  have tail : ContinuousAt (fun x : Fin (d+1) → ℂ => Fin.tail x) t :=
    (continuous_pi fun i => continuous_apply i.succ).continuousAt
  have e : sectionValue v w = fun x =>
      interp (v (Fin.tail x) ∘ σ (Fin.tail x)) (w (Fin.tail x) ∘ σ (Fin.tail x)) (x 0) :=
    funext fun x => (permute _ _ _ _).symm
  rw [e]
  apply ContinuousAt.continuousWithinAt
  unfold interp
  apply csum
  intro i
  apply ContinuousAt.mul _ ((h i).2.comp tail)
  apply cprod
  intro j
  by_cases eq : j = i
  · simp only [if_pos eq]
    exact continuousAt_const
  simp only [if_neg eq]
  exact (continuous_apply 0).continuousAt.sub ((h j).1.comp tail)
lemma lifted {V : Set (Fin d → ℂ)} (h : (Fin d → ℂ) → Fin r → ℂ)
    (p : ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧
      ∀ x ∈ V, ∀ i, eval (Fin.cons (h x i) x) P = 0)
    (W : Set (Fin (d+1) → ℂ)) (sub : ∀ t ∈ W, Fin.tail t ∈ V) (i : Fin r) :
    rootOver (table (fun t : W => t.val)) (fun t => h (Fin.tail t.val) i) := by
  let l : W → Fin d → ℂ := fun t => Fin.tail t.val
  let g : W → ℂ := fun t => h (l t) i
  have a : rootOver (table l) g := by
    obtain ⟨P,np,eq⟩ := p
    exact (table_roots l g).mpr ⟨P,np,fun t => eq _ (sub _ t.property) i⟩
  let sh : MvPolynomial (Fin d) ℂ →+* MvPolynomial (Fin (d+1)) ℂ := (rename Fin.succ).toRingHom
  have inj : Function.Injective sh := rename_injective _ (Fin.succ_injective _)
  have e : (table (fun t : W => t.val)).comp sh = table l := by
    apply RingHom.ext
    intro q
    exact funext fun t => eval_rename Fin.succ t.val q
  obtain ⟨P,np,zero⟩ := a
  refine ⟨P.map sh,(Polynomial.map_ne_zero_iff inj).mpr np,?_⟩
  rw [Polynomial.eval₂_map,e]
  exact zero
lemma interpolate_alg {V : Set (Fin d → ℂ)} (v w : (Fin d → ℂ) → Fin r → ℂ)
    (pv : ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧
      ∀ x ∈ V, ∀ i, eval (Fin.cons (v x i) x) P = 0)
    (pw : ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧
      ∀ x ∈ V, ∀ i, eval (Fin.cons (w x i) x) P = 0) :
    ∃ P : MvPolynomial (Fin (d+2)) ℂ, P ≠ 0 ∧
      ∀ t : Fin (d+1) → ℂ, Fin.tail t ∈ V →
        eval (Fin.cons (sectionValue v w t) t) P = 0 := by
  let W := {t : Fin (d+1) → ℂ | Fin.tail t ∈ V}
  let R := MvPolynomial (Fin (d+1)) ℂ
  let ρ := table (fun t : W => t.val)
  let : Algebra R (W → ℂ) := ρ.toAlgebra
  let S := Subalgebra.algebraicClosure R (W → ℂ)
  let u := fun t : W => t.val 0
  let a := fun i (t : W) => v (Fin.tail t.val) i
  let b := fun i (t : W) => w (Fin.tail t.val) i
  have hu : u ∈ S := by
    have e : u = algebraMap R (W → ℂ) (X 0) := funext fun t => (eval_X (f := t.val) 0).symm
    rw [e]
    exact S.algebraMap_mem _
  have ha (i) : a i ∈ S :=
    (root_iff _ (R := R)).mp (lifted v pv W (fun _ h => h) i)
  have hb (i) : b i ∈ S :=
    (root_iff _ (R := R)).mp (lifted w pw W (fun _ h => h) i)
  let F := fun t : W => sectionValue v w t.val
  have mem : F ∈ S := by
    have e : F = ∑ i, (∏ j, if j = i then (1 : W → ℂ) else u - a j) * b i := by
      funext t
      simp only [F,sectionValue,interp,Finset.sum_apply,Pi.mul_apply,Finset.prod_apply,
        ite_apply,Pi.one_apply,Pi.sub_apply,u,a,b]
    rw [e]
    apply S.sum_mem
    intro i _
    apply S.mul_mem _ (hb i)
    apply S.prod_mem
    intro j _
    split
    · exact S.one_mem
    exact S.sub_mem hu (ha j)
  have root : rootOver ρ F := (root_iff F (R := R)).mpr mem
  obtain ⟨P,np,z⟩ := (table_roots _ _).mp root
  exact ⟨P,np,fun t ht => z ⟨t,ht⟩⟩
theorem sheetInterpolation : FiniteDescent.H4 := by
  intro d r V v w roots W good pv pw localSplit
  let ones : (Fin d → ℂ) → Fin r → ℂ := fun _ _ => 1
  have po : roots ones := by
    refine ⟨X 0 - 1,?_,fun _ _ _ => ?_⟩
    · intro h
      have e := congrArg (eval (fun _ => (0 : ℂ))) h
      simp at e
    simp [ones]
  refine ⟨sectionValue v w,sectionValue v ones,
    ⟨cont_value V v w localSplit,interpolate_alg v w pv pw⟩,
    ⟨cont_value V v ones ?_,interpolate_alg v ones pv po⟩,?_⟩
  · intro y hy
    obtain ⟨σ,h⟩ := localSplit y hy
    exact ⟨σ,fun i => ⟨(h i).1,continuousAt_const⟩⟩
  intro x _ i
  simp only [sectionValue,Fin.tail_cons,Fin.cons_zero,plug,ones,mul_one,true_and]
  intro inj
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  split
  · exact one_ne_zero
  next ne => exact sub_ne_zero.mpr (inj.ne (Ne.symm ne))
end
section
open Filter Topology Set Metric
namespace LocalRegular
open MvPolynomial
variable {d : ℕ}
lemma polynomial_value {R A : Type} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    {u : A} (hu : IsAlgebraic R u) (p : Polynomial R) :
    IsAlgebraic R (Polynomial.aeval u p) := by
  induction p using Polynomial.induction_on with
  | C c => rw [Polynomial.aeval_C]; exact isAlgebraic_algebraMap _
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n c _ =>
    rw [map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
    exact (isAlgebraic_algebraMap _).mul (hu.pow _)
lemma evalC {R B : Type} [CommRing R] [CommRing B] (a : R →+* B) (u : B) (x : R) :
    Polynomial.eval₂RingHom a u (Polynomial.C x) = a x := by simp
lemma evalX {R B : Type} [CommRing R] [CommRing B] (a : R →+* B) (u : B) :
    Polynomial.eval₂RingHom a u Polynomial.X = u := by simp
lemma obs {p A : MvPolynomial (Fin d) ℂ} (np : p ≠ 0) (v : Fin d → ℂ)
    {D : Type} [CommRing D] [IsDomain D] (j : MvPolynomial (Fin d) ℂ →+* D)
    (u : D) (jp : j p = 0) (ja : j A ≠ 0) :
    let α := eval₂Hom (j.comp C) (fun i => j (X i) - u * j (C (v i)))
    ∃ R, R ≠ 0 ∧ j A ∣ α R := by
  intro α
  let S := MvPolynomial (Fin d) ℂ
  let π : S →+* Polynomial S := eval₂Hom (Polynomial.C.comp C)
    (fun i => Polynomial.C (X i) + Polynomial.X * Polynomial.C (C (v i)))
  have split : (Polynomial.evalRingHom (0 : S)).comp π = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [π]
    intro i
    simp [π]
    rfl
  have aC (r) : α (C r) = j (C r) := MvPolynomial.eval₂Hom_C _ _ _
  have aX (i) : α (X i) = j (X i) - u * j (C (v i)) := MvPolynomial.eval₂Hom_X' _ _ _
  have comp : (Polynomial.eval₂RingHom α u).comp π = j := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply,show π (C r) = Polynomial.C (C r) from eval₂Hom_C _ _ _,evalC,aC]
    intro i
    rw [RingHom.comp_apply,show π (X i) = Polynomial.C (X i) + Polynomial.X * Polynomial.C (C (v i))
      from eval₂Hom_X' _ _ _,map_add,map_mul,evalC,evalX,evalC,aX,aC,sub_add_cancel]
  let : Algebra S D := α.toAlgebra
  have eq (g : S) : Polynomial.aeval u (π g) = j g := DFunLike.congr_fun comp g
  have alg : IsAlgebraic S u := by
    refine ⟨π p,?_,?_⟩
    · intro he
      have h := DFunLike.congr_fun split p
      rw [RingHom.comp_apply,he,map_zero] at h
      exact np h.symm
    rw [eq,jp]
  have algA : IsAlgebraic S (j A) := eq A ▸ polynomial_value alg (π A)
  exact algA.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ja)
lemma eliminate {p A : MvPolynomial (Fin d) ℂ} (hp : Prime p) (nd : ¬ p ∣ A)
    (v : Fin d → ℂ) :
    ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧
      ∀ (y : Fin d → ℂ) (t : ℂ), eval y p = 0 → eval y A = 0 → eval (y - t • v) R = 0 := by
  let S := MvPolynomial (Fin d) ℂ
  let I : Ideal S := Ideal.span {p}
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let B := S ⧸ I
  let j : S →+* Polynomial B := Polynomial.C.comp (Ideal.Quotient.mk I)
  let α : S →+* Polynomial B := eval₂Hom (j.comp C)
    (fun i => j (X i) - Polynomial.X * j (C (v i)))
  have jp : j p = 0 := by
    have he : Ideal.Quotient.mk I p = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
    rw [show j p = Polynomial.C (Ideal.Quotient.mk I p) from rfl,he,map_zero]
  have na : j A ≠ 0 :=
    Polynomial.C_ne_zero.mpr fun h => nd (Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨R,nR,D,hD⟩ := obs (A := A) (D := Polynomial B) hp.ne_zero v j (Polynomial.X : Polynomial B) jp na
  refine ⟨R,nR,?_⟩
  intro y t yp ya
  have van (a : S) (h : a ∈ I) : eval y a = 0 := by
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp h
    rw [map_mul,yp,zero_mul]
  let ρ := Polynomial.eval₂RingHom (Ideal.Quotient.lift I (eval y) van) t
  have e (q) : ρ (j q) = eval y q := by
    simp [ρ,j]
    rfl
  have shift : ρ.comp α = eval (y - t • v) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply,show α (C r) = j (C r) from eval₂Hom_C _ _ _,e,eval_C,eval_C]
    intro i
    rw [RingHom.comp_apply,show α (X i) = j (X i) - Polynomial.X * j (C (v i))
      from eval₂Hom_X' _ _ _,map_sub,map_mul,e,e,eval_X,eval_C,eval_X]
    simp [ρ]
  change α R = j A * D at hD
  rw [← shift,RingHom.comp_apply,hD,map_mul,e,ya,zero_mul]
open MvPolynomial
variable {d : ℕ}
lemma ray_diff (p : MvPolynomial (Fin d) ℂ) (z v : Fin d → ℂ) :
    Differentiable ℂ (fun t : ℂ => eval (z + t • v) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact hp.mul ((differentiable_const _).add (differentiable_id.mul_const _))
lemma interior_zero {g : ℂ → ℂ} (dg : Differentiable ℂ g) {r : ℝ} (hr : 0 < r)
    (greater : ∀ t ∈ sphere (0 : ℂ) r, 2 * ‖g 0‖ < ‖g t‖) :
    ∃ t ∈ closedBall (0 : ℂ) r, g t = 0 := by
  by_contra! h
  have hn : 0 < ‖g 0‖ := norm_pos_iff.mpr (h 0 (mem_closedBall_self hr.le))
  have r0 : (0 : ℂ) ∈ closure (ball 0 r) := subset_closure (mem_ball_self hr)
  have diff : DifferentiableOn ℂ (fun t => (g t)⁻¹) (closure (ball 0 r)) := by
    rw [closure_ball _ hr.ne']
    exact dg.differentiableOn.inv h
  have cmp (t) (ht : t ∈ frontier (ball (0 : ℂ) r)) : ‖(g t)⁻¹‖ ≤ (2*‖g 0‖)⁻¹ := by
    rw [frontier_ball _ hr.ne'] at ht
    rw [norm_inv]
    exact (inv_strictAnti₀ (by positivity) (greater t ht)).le
  have bad := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball diff.diffContOnCl cmp r0
  rw [norm_inv] at bad
  exact (not_lt.mpr bad) (inv_strictAnti₀ hn (by linarith))
lemma nearby {p : MvPolynomial (Fin d) ℂ} {z v : Fin d → ℂ} (zero : eval z p = 0)
    (one : eval (z + v) p ≠ 0) {U : Set (Fin d → ℂ)} (hu : IsOpen U) (hz : z ∈ U) :
    ∀ᶠ x in 𝓝 z, ∃ t : ℂ, x + t • v ∈ U ∧ eval (x + t • v) p = 0 := by
  let g := fun x (t : ℂ) => eval (x + t • v) p
  have h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), g z t ≠ 0 := by
    rcases ((ray_diff p z v).analyticAt 0).eventually_eq_zero_or_eventually_ne_zero with h|h
    · have eq : EqOn (g z) (fun _ => 0) univ :=
        (show AnalyticOnNhd ℂ (g z) univ from fun x _ => (ray_diff p z v).analyticAt x).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0) h
      exact (one (by simpa [g] using eq (mem_univ (1 : ℂ)))).elim
    exact h
  have cc : Continuous (fun q : (Fin d → ℂ) × ℂ => q.1 + q.2 • v) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have near : ∀ᶠ t in 𝓝 (0 : ℂ), z + t • v ∈ U :=
    (show Continuous (fun t : ℂ => z + t • v) from continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds (hu.mem_nhds (by simpa using hz))
  obtain ⟨δ,hd,mem⟩ := Metric.eventually_nhds_iff.mp
    (near.and (eventually_nhdsWithin_iff.mp h))
  let r := δ/2
  have hr : 0 < r := by unfold r; positivity
  have all : ∀ᶠ x in 𝓝 z, ∀ t ∈ closedBall (0 : ℂ) r, x + t • v ∈ U := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro t ht
    exact cc.continuousAt.preimage_mem_nhds
      (hu.mem_nhds (mem (lt_of_le_of_lt (mem_closedBall.mp ht) (by unfold r; linarith))).1)
  have bound : ∀ᶠ x in 𝓝 z, ∀ t ∈ sphere (0 : ℂ) r, 2 * ‖g x 0‖ < ‖g x t‖ := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro t ht
    have h0 : t ≠ 0 := by
      intro ht'
      rw [mem_sphere,ht',dist_self] at ht
      exact hr.ne ht
    have nz : g z t ≠ 0 :=
      (mem (show dist t 0 < δ by rw [mem_sphere.mp ht]; unfold r; linarith)).2 h0
    have d1 : Continuous (fun q : (Fin d → ℂ) × ℂ => 2 * ‖g q.1 0‖) := by
      simp only [g,zero_smul,add_zero]
      exact continuous_const.mul (p.continuous_eval.comp continuous_fst).norm
    have d2 : Continuous (fun q : (Fin d → ℂ) × ℂ => ‖g q.1 q.2‖) :=
      (p.continuous_eval.comp cc).norm
    exact (isOpen_lt d1 d2).mem_nhds (show 2 * ‖g z 0‖ < ‖g z t‖ by
      simpa [g,zero] using (norm_pos_iff.mpr nz))
  filter_upwards [all,bound] with x hx hb
  obtain ⟨t,ht,e⟩ := interior_zero (ray_diff p x v) hr hb
  exact ⟨t,hx t ht,e⟩
lemma dominant_nonzero {s : Set (Fin d → ℂ)} (dom : ∃ b, s ∈ 𝓝 b)
    {q : MvPolynomial (Fin d) ℂ} (ne : q ≠ 0) : ∃ x ∈ s, eval x q ≠ 0 := by
  obtain ⟨b,hb⟩ := dom
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hb
  by_contra! h
  apply ne
  apply MvPolynomial.funext_set (fun i => ball (b i) r)
    (fun i => infinite_of_mem_nhds _ (ball_mem_nhds _ hr))
  intro x hx
  rw [map_zero]
  apply h x
  apply sub
  rw [mem_ball,dist_eq_norm_sub,pi_norm_lt_iff hr]
  intro i
  have hi := hx i (mem_univ _)
  rw [mem_ball,dist_eq_norm_sub] at hi
  exact hi
lemma local_divides {p A : MvPolynomial (Fin d) ℂ} (hp : Prime p)
    {z : Fin d → ℂ} {U : Set (Fin d → ℂ)} (hu : IsOpen U) (hz : z ∈ U) (pz : eval z p = 0)
    (van : ∀ y ∈ U, eval y p = 0 → eval y A = 0) : p ∣ A := by
  obtain ⟨x,_,nx⟩ := dominant_nonzero (s := univ) ⟨z,univ_mem⟩ hp.ne_zero
  let v := x-z
  by_contra h
  obtain ⟨R,nr,e⟩ := eliminate hp h v
  have ev := nearby (v := v) pz (by simpa [v] using nx) hu hz
  obtain ⟨y,⟨t,mem,zero⟩,ny⟩ := dominant_nonzero ⟨z,ev⟩ nr
  exact ny (by simpa using e _ t zero (van _ mem zero))
lemma prime_at {B : MvPolynomial (Fin d) ℂ} {z : Fin d → ℂ} (nb : B ≠ 0) (zero : eval z B = 0) :
    ∃ p, Prime p ∧ p ∣ B ∧ eval z p = 0 := by
  induction B using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (nb rfl).elim
  | h₂ b hb => exact ((hb.map (eval z)).ne_zero zero).elim
  | h₃ a p na hp ih =>
    rw [map_mul,mul_eq_zero] at zero
    rcases zero with h|h
    · exact ⟨p,hp,dvd_mul_right _ _,h⟩
    obtain ⟨q,hq,dq,zq⟩ := ih na h
    exact ⟨q,hq,dvd_mul_of_dvd_right dq _,zq⟩
theorem affine_regular (d : ℕ) (U : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → ℂ)
    (hu : IsOpen U) (cf : ContinuousOn f U)
    (rat : ∃ A B : MvPolynomial (Fin d) ℂ, B ≠ 0 ∧
      ∀ x ∈ U, eval x A = eval x B * f x) :
    ∃ A B : MvPolynomial (Fin d) ℂ,
      ∀ x ∈ U, eval x B ≠ 0 ∧ eval x A = eval x B * f x := by
  obtain ⟨A,B,nb,eq⟩ := rat
  obtain ⟨a,b,c,copr,rfl,rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' A B nb
  obtain ⟨nc,nb'⟩ := mul_ne_zero_iff.mp nb
  have simple (x) (hx : x ∈ U) : eval x a = eval x b * f x := by
    by_contra ne
    have cont := a.continuous_eval.continuousAt.sub (b.continuous_eval.continuousAt.mul
      ((cf x hx).continuousAt (hu.mem_nhds hx)))
    have ev := (cont.eventually_ne (sub_ne_zero.mpr ne)).and
      (show ∀ᶠ y in 𝓝 x, y ∈ U from hu.mem_nhds hx)
    obtain ⟨y,⟨h,hy⟩,ny⟩ := dominant_nonzero ⟨x,ev⟩ nc
    have e := eq y hy
    rw [map_mul,map_mul,mul_assoc] at e
    exact h (sub_eq_zero.mpr (mul_left_cancel₀ ny e))
  refine ⟨a,b,fun x hx => ⟨?_,simple x hx⟩⟩
  intro h
  obtain ⟨p,hp,dv,z⟩ := prime_at nb' h
  refine hp.not_isUnit (copr (local_divides hp hu hx z ?_) dv)
  intro y hy pz
  have bv : eval y b = 0 := zero_dvd_iff.mp (pz ▸ map_dvd (eval y) dv)
  rw [simple y hy,bv,zero_mul]
end LocalRegular
namespace PlaneRoot
open Polynomial
abbrev R := Polynomial ℂ
abbrev F := Polynomial R
noncomputable def atXY (x y : ℂ) : F →+* ℂ := eval₂RingHom (evalRingHom x) y
@[simp] lemma xy_C (x y : ℂ) (p : R) : atXY x y (C p) = eval x p := by simp [atXY]
@[simp] lemma xy_X (x y : ℂ) : atXY x y X = y := by simp [atXY]
lemma xy_cont (p : F) {f : ℂ → ℂ} {z : ℂ} (hf : ContinuousAt f z) :
    ContinuousAt (fun t => atXY t (f t) p) z := by
  induction p using Polynomial.induction_on with
  | C c => simp only [xy_C]; exact c.continuous.continuousAt
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | monomial n c _ =>
    simp only [map_mul,map_pow,xy_C,xy_X]
    exact c.continuous.continuousAt.mul (hf.pow _)
lemma eliminate_t {K : Type} [CommRing K] [IsDomain K] {p q : Polynomial K} (hp : Prime p) (nd : ¬p ∣ q) :
    ∃ b : K, b ≠ 0 ∧ ∀ φ : Polynomial K →+* ℂ, φ p = 0 → φ q = 0 → φ (C b) = 0 := by
  let I : Ideal (Polynomial K) := Ideal.span {p}
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let B := Polynomial K ⧸ I
  let j := Ideal.Quotient.mk I
  let : Algebra K B := @RingHom.toAlgebra K B _ _ (j.comp C)
  have e (r : Polynomial K) : aeval (j X) r = j r := by
    induction r using Polynomial.induction_on with
    | C c => rw [aeval_C]; rfl
    | add p q hp hq => rw [map_add,map_add,hp,hq]
    | monomial n c _ =>
      rw [map_mul,map_pow,aeval_C,aeval_X,map_mul,map_pow]
      rfl
  have alg : IsAlgebraic K (j X) :=
    ⟨p,hp.ne_zero,(e p).trans (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr dvd_rfl))⟩
  have aq : IsAlgebraic K (j q) := e q ▸ LocalRegular.polynomial_value alg q
  have nq : j q ≠ 0 :=
    fun h => nd (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨b,nb,D,eD⟩ := aq.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero nq)
  change j (C b) = j q * D at eD
  refine ⟨b,nb,?_⟩
  intro φ yp yq
  have van (a : Polynomial K) (h : a ∈ I) : φ a = 0 := by
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp h
    rw [map_mul,yp,zero_mul]
  let l := Ideal.Quotient.lift I φ van
  have h := congrArg l eD
  rw [map_mul] at h
  change φ (C b) = φ q * l D at h
  rw [h,yq,zero_mul]
private lemma away_from_roots {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∀ᶠ x in cofinite, p.eval x ≠ 0 :=
  (Polynomial.finite_setOfPred_isRoot hp).compl_mem_cofinite
lemma avoid {p q : F} (hp : Prime p) (nd : ¬p ∣ q) :
    ∀ᶠ t : ℂ in cofinite, ∀ y, atXY t y p = 0 → atXY t y q ≠ 0 := by
  obtain ⟨b,nb,h⟩ := eliminate_t hp nd
  filter_upwards [away_from_roots nb] with x hx
  intro y yp yq
  exact hx ((xy_C x y b).symm.trans (h (atXY x y) yp yq))
lemma regular_root (p : F) {z : ℂ} {f : ℂ → ℂ} (cf : ContinuousAt f z)
    (root : ∀ᶠ x in 𝓝 z, atXY x (f x) p = 0)
    (simple : atXY z (f z) (derivative p) ≠ 0) : DifferentiableAt ℂ f z := by
  let c : R := C (f z)
  let q := p /ₘ (X - C c)
  let a := eval c p
  let g := fun t => atXY t (f t) q
  have nz : g z ≠ 0 := by
    have e := congrArg (atXY z (f z)) (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative p c)
    simp only [map_add,map_mul,map_sub,xy_X,xy_C,c,eval_C,sub_self,zero_mul,add_zero] at e
    exact fun h => simple (e.symm.trans h)
  have identity (x) (hx : atXY x (f x) p = 0) : (f x-f z) * g x = -eval x a := by
    have e := congrArg (atXY x (f x)) (X_sub_C_mul_divByMonic_eq_sub_modByMonic p c)
    rw [map_mul,map_sub,xy_X,xy_C,show eval x c = f z from eval_C,map_sub,hx,zero_sub,
      modByMonic_X_sub_C_eq_C_eval,xy_C] at e
    exact e
  have az : eval z a = 0 := by
    have e := identity z root.self_of_nhds
    simpa using e.symm
  have cg : ContinuousAt g z := xy_cont q cf
  have h := hasDerivAt_iff_tendsto_slope.mp (a.differentiable z).hasDerivAt
  have d := (h.neg.div (cg.tendsto.mono_left nhdsWithin_le_nhds) nz)
  refine (hasDerivAt_iff_tendsto_slope.mpr (d.congr' (f₂ := slope f z) ?_)).differentiableAt
  filter_upwards [root.filter_mono nhdsWithin_le_nhds,
    cg.tendsto.eventually_ne nz |>.filter_mono nhdsWithin_le_nhds] with x hx hn
  simp only [Pi.div_apply,slope_def_field,az,sub_zero]
  rw [← neg_div,← identity x hx]
  field_simp
lemma generic_root (p : F) (np : p ≠ 0) :
    ∀ᶠ z : ℂ in cofinite, ∀ f : ℂ → ℂ, ContinuousAt f z →
      (∀ᶠ x in 𝓝 z, atXY x (f x) p = 0) → DifferentiableAt ℂ f z := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (np rfl).elim
  | h₂ b hb =>
    exact Eventually.of_forall fun z f _ h => ((hb.map (atXY z (f z))).ne_zero h.self_of_nhds).elim
  | h₃ a p na hp ih =>
    by_cases dv : p ∣ a
    · filter_upwards [ih na] with z hz
      intro f cf eq
      apply hz f cf
      filter_upwards [eq] with x hx
      rw [map_mul,mul_eq_zero] at hx
      rcases hx with h|h
      · have d := map_dvd (atXY x (f x)) dv
        rwa [h,zero_dvd_iff] at d
      exact h
    by_cases deg : p.natDegree = 0
    · have nc : p.coeff 0 ≠ 0 := fun h => hp.ne_zero
        ((eq_C_of_natDegree_eq_zero deg).trans (by rw [h,map_zero]))
      filter_upwards [ih na,away_from_roots nc] with z hz hn
      intro f cf eq
      apply hz f cf
      filter_upwards [eq,(p.coeff 0).continuous.continuousAt.eventually_ne hn] with x hx hnx
      rw [map_mul,eq_C_of_natDegree_eq_zero deg,xy_C] at hx
      exact (mul_eq_zero.mp hx).resolve_left hnx
    have simple : ¬p ∣ derivative p := fun h =>
      (natDegree_derivative_lt deg).not_ge (natDegree_le_of_dvd h (derivative_ne_zero.mpr deg))
    filter_upwards [ih na,avoid hp dv,avoid hp simple] with z hz sep good
    intro f cf eq
    by_cases zero : atXY z (f z) p = 0
    · apply regular_root p cf _ (good _ zero)
      filter_upwards [eq,(xy_cont a cf).eventually_ne (sep _ zero)] with x hx h
      rw [map_mul] at hx
      exact (mul_eq_zero.mp hx).resolve_right h
    apply hz f cf
    filter_upwards [eq,(xy_cont p cf).eventually_ne zero] with x hx h
    rw [map_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left h
lemma coeff_bound (p : F) (t y : ℂ) (root : atXY t y p = 0) :
    ‖eval t p.leadingCoeff * y‖ ≤ ∑ i ∈ Finset.range (p.natDegree+1), ‖eval t (p.coeff i)‖ := by
  rw [Finset.sum_range_succ,coeff_natDegree]
  change eval₂ (evalRingHom t) y p = 0 at root
  rw [eval₂_eq_sum_range,Finset.sum_range_succ,coeff_natDegree] at root
  simp only [coe_evalRingHom] at root
  rcases le_or_gt ‖y‖ 1 with h|h
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h).trans
      (le_add_of_nonneg_left (by positivity)))
  by_cases pn : p.natDegree = 0
  · simp [pn] at root
    rw [root,zero_mul,norm_zero]
    positivity
  apply le_add_of_le_of_nonneg _ (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (pow_pos (show 0 < ‖y‖ by linarith) (p.natDegree-1))
  rw [norm_mul,mul_assoc,← pow_succ',Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr pn),
    ← norm_pow,← norm_mul]
  have e := eq_neg_of_add_eq_zero_right root
  rw [e,norm_neg,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.le
    (show i ≤ p.natDegree - 1 by have := Finset.mem_range.mp hi; omega)) (norm_nonneg _)
lemma extend (p : F) (np : p ≠ 0) (q : R) (nq : q ≠ 0)
    (f : ℂ → ℂ) (cf : ∀ x, eval x q ≠ 0 → ContinuousAt f x)
    (root : ∀ x, eval x q ≠ 0 → atXY x (f x) p = 0) :
    let h := fun x => eval x q * (eval x p.leadingCoeff * f x)
    Differentiable ℂ h ∧
      ∀ x, ‖h x‖ ≤ ∑ i ∈ Finset.range (p.natDegree+1), ‖eval x (q*p.coeff i)‖ := by
  intro h
  let H := fun x => ∑ i ∈ Finset.range (p.natDegree+1), ‖eval x (q*p.coeff i)‖
  have bound (x) : ‖h x‖ ≤ H x := by
    by_cases qx : eval x q = 0
    · simp only [h,qx,zero_mul,norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    simp only [h,H,eval_mul,norm_mul,← Finset.mul_sum]
    have b := coeff_bound p x (f x) (root x qx)
    rw [norm_mul] at b
    exact mul_le_mul_of_nonneg_left b (norm_nonneg _)
  refine ⟨?_,bound⟩
  have diff : ∀ᶠ t in cofinite, DifferentiableAt ℂ h t := by
    filter_upwards [generic_root p np,away_from_roots nq] with t ht qt
    have df := ht f (cf t qt) ((q.continuous.continuousAt.eventually_ne qt).mono root)
    exact (q.differentiable _).mul ((p.leadingCoeff.differentiable _).mul df)
  intro x
  apply AnalyticAt.differentiableAt
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (diff.filter_mono (nhdsNE_le_cofinite _))
  by_cases hx : eval x q = 0
  · have ct : Continuous H := continuous_finsetSum _ fun i _ => (q*p.coeff i).continuous.norm
    have zero : H x = 0 := by simp [H,hx]
    have hx' : h x = 0 := by simp [h,hx]
    rw [ContinuousAt,hx']
    exact squeeze_zero_norm bound (zero ▸ ct.continuousAt.tendsto)
  exact q.continuous.continuousAt.mul
    (p.leadingCoeff.continuous.continuousAt.mul (cf x hx))
lemma entire_polynomial (f : ℂ → ℂ) (df : Differentiable ℂ f) (D : ℕ) (C₀ : ℝ)
    (bound : ∀ z, 1 ≤ ‖z‖ → ‖f z‖ ≤ C₀ * ‖z‖^D) :
    ∃ p : R, p.natDegree ≤ D ∧ ∀ z, eval z p = f z := by
  induction D generalizing f C₀ with
  | zero =>
    obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      df.continuous.continuousOn
    have b : Bornology.IsBounded (range f) := by
      apply (isBounded_closedBall (x := (0 : ℂ)) (r := max K C₀)).subset
      rintro _ ⟨z,rfl⟩
      rw [mem_closedBall,dist_zero_right]
      rcases le_total ‖z‖ 1 with le|le
      · exact (hK z (by simpa using le)).trans (le_max_left _ _)
      exact le_max_of_le_right (by simpa using bound z le)
    exact ⟨C (f 0),by simp,fun z => (eval_C).trans (df.apply_eq_apply_of_bounded b 0 z)⟩
  | succ d ih =>
    let g := dslope f 0
    have dg : Differentiable ℂ g :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr df.differentiableOn)
    have formula (z) : z * g z = f z - f 0 := by
      simpa only [sub_zero,smul_eq_mul] using sub_smul_dslope f 0 z
    have b (z) (hz : 1 ≤ ‖z‖) : ‖g z‖ ≤ (C₀+‖f 0‖)*‖z‖^d := by
      apply le_of_mul_le_mul_left _ (show 0 < ‖z‖ by linarith)
      rw [← norm_mul,formula]
      apply (norm_sub_le _ _).trans
      calc
        _ ≤ C₀ * ‖z‖^(d+1) + ‖f 0‖ * ‖z‖^(d+1) :=
          add_le_add (bound z hz) (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz))
        _ = _ := by ring
    obtain ⟨p,hp,e⟩ := ih g dg _ b
    refine ⟨X*p+C (f 0),natDegree_add_le_of_degree_le ?_ ?_,?_⟩
    · exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    · simp
    intro z
    rw [eval_add,eval_mul,eval_X,eval_C,e,formula,sub_add_cancel]
end PlaneRoot
namespace LineTest
open MvPolynomial
variable {d : ℕ}
noncomputable def ray (b v : Fin d → ℂ) :
    MvPolynomial (Fin d) ℂ →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (b i) + Polynomial.X * Polynomial.C (v i))
lemma eval_ray (b v : Fin d → ℂ) (p : MvPolynomial (Fin d) ℂ) (t : ℂ) :
    Polynomial.eval t (ray b v p) = eval (b + t • v) p := by
  have e : (Polynomial.evalRingHom t).comp (ray b v) = eval (b + t • v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ray]
    intro i
    simp [ray]
    exact mul_comm _ _
  exact DFunLike.congr_fun e p
lemma substitute (x : Fin (d+1) → ℂ) (c : ℂ) (p : Polynomial ℂ) :
    eval x (Polynomial.eval₂ C (X 0 - C c) p) = Polynomial.eval (x 0 - c) p := by
  rw [Polynomial.hom_eval₂,map_sub,eval_X,eval_C]
  have e : (eval x).comp C = RingHom.id ℂ := RingHom.ext fun t => eval_C _
  rw [e]
  rfl
lemma box (D d : ℕ) (V : Fin d → Set ℂ) (c : Fin d → ℂ)
    (mem : ∀ i, V i ∈ 𝓝 (c i)) (h : (Fin d → ℂ) → ℂ)
    (line : ∀ b, (∀ i, b i ∈ V i) → ∀ v, ∃ p : Polynomial ℂ, p.natDegree ≤ D ∧
      ∀ t : ℂ, Polynomial.eval t p = h (b + t • v)) :
    ∃ P : MvPolynomial (Fin d) ℂ, ∀ b, (∀ i, b i ∈ V i) → eval b P = h b := by
  induction d with
  | zero =>
    refine ⟨C (h c),fun b _ => ?_⟩
    rw [eval_C,Subsingleton.elim b c]
  | succ d ih =>
    let W : Set ℂ := {t | c 0 + t ∈ V 0}
    have big : W.Infinite := infinite_of_mem_nhds (0 : ℂ)
      ((continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (show V 0 ∈ 𝓝 (c 0 + (0 : ℂ)) by simpa using mem 0))
    let a := fun i : Fin (D+1) => (big.natEmbedding W i.val).val
    have inj : Function.Injective a := fun i j e => Fin.ext
      ((big.natEmbedding W).injective (Subtype.ext e))
    let add := fun (t : ℂ) (x : Fin d → ℂ) => Fin.cons (α := fun _ => ℂ) t x
    let U := fun i : Fin d => V i.succ
    have lift (t) (ht : t ∈ V 0) (x) (hx : ∀ i, x i ∈ U i) : ∀ i, add t x i ∈ V i := by
      intro i
      cases i using Fin.cases with
      | zero => exact ht
      | succ i => exact hx i
    have child (i : Fin (D+1)) : ∃ P : MvPolynomial (Fin d) ℂ, ∀ x,
        (∀ j, x j ∈ U j) → eval x P = h (add (c 0 + a i) x) := by
      apply ih U (Fin.tail c) (fun j => mem j.succ) (fun x => h (add (c 0+a i) x))
      intro b hb v
      have hi : c 0 + a i ∈ V 0 := (big.natEmbedding W i.val).property
      obtain ⟨p,hp,e⟩ := line _ (lift _ hi b hb) (add 0 v)
      refine ⟨p,hp,fun t => ?_⟩
      rw [e]
      apply congrArg h
      funext j
      cases j using Fin.cases <;> simp [add]
    choose P e using child
    let Q := fun i => Polynomial.eval₂ C (X (0 : Fin (d+1)) - C (c 0))
      (Lagrange.basis Finset.univ a i)
    refine ⟨∑ i, rename Fin.succ (P i) * Q i,?_⟩
    intro b hb
    let x := Fin.tail b
    have hx : ∀ j, x j ∈ U j := fun j => hb j.succ
    obtain ⟨p,hp,ep⟩ := line _ (lift _ (mem_of_mem_nhds (mem 0)) x hx) (add 1 0)
    have formula (t : ℂ) : Polynomial.eval t p = h (add (c 0 + t) x) := by
      rw [ep]
      apply congrArg h
      funext j
      cases j using Fin.cases <;> simp [add]
    have deg : p.degree < ↑(Finset.univ : Finset (Fin (D+1))).card := by
      rw [Finset.card_univ,Fintype.card_fin]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (by exact_mod_cast Nat.lt_succ_of_le hp)
    have same := formula (b 0 - c 0)
    rw [add_sub_cancel,show add (b 0) x = b from Fin.cons_self_tail b,
      Lagrange.eq_interpolate inj.injOn deg,Lagrange.interpolate_apply,Polynomial.eval_finsetSum] at same
    rw [← same,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,eval_rename,show b ∘ Fin.succ = x from rfl,e i _ hx,Polynomial.eval_mul,
      Polynomial.eval_C,formula,show Q i = _ from rfl,substitute]
lemma polynomial (h : (Fin d → ℂ) → ℂ) (D : ℕ) (b : Fin d → ℂ)
    (line : ∀ᶠ x in 𝓝 b, ∀ v, ∃ p : Polynomial ℂ, p.natDegree ≤ D ∧
      ∀ t : ℂ, Polynomial.eval t p = h (x + t • v)) :
    ∃ P : MvPolynomial (Fin d) ℂ, ∀ x, eval x P = h x := by
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp line
  let V := fun i => ball (b i) r
  have cond (x : Fin d → ℂ) : (∀ i, x i ∈ V i) ↔ dist x b < r := by
    rw [dist_eq_norm_sub,pi_norm_lt_iff hr]
    simp [V,dist_eq_norm_sub]
  obtain ⟨P,e⟩ := box D d V b (fun _ => ball_mem_nhds _ hr) h
    (fun x hx => hr' ((cond x).mp hx))
  refine ⟨P,fun x => ?_⟩
  let v := x-b
  obtain ⟨p,_,hp⟩ := line.self_of_nhds v
  have eq : ray b v P = p := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds (0 : ℂ)
    have ct : Continuous (fun t : ℂ => b + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [ct.continuousAt.preimage_mem_nhds
      (show ball b r ∈ 𝓝 (b + (0 : ℂ) • v) by simpa using ball_mem_nhds b hr)] with t ht
    change Polynomial.eval t (ray b v P) = Polynomial.eval t p
    rw [eval_ray,hp,e _ ((cond _).mpr ht)]
  have g := hp 1
  rw [← eq,eval_ray] at g
  simpa [v] using g
end LineTest
namespace LineTest
open MvPolynomial
variable {d : ℕ}
lemma power_bound (p : MvPolynomial (Fin d) ℂ) :
    ∃ D : ℕ, ∀ (b v : Fin d → ℂ), ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℂ,
      1 ≤ ‖t‖ → ‖eval (b + t • v) p‖ ≤ K * ‖t‖^D := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,fun _ _ => ⟨‖c‖,norm_nonneg _,fun _ _ => by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hn⟩ := hq
    refine ⟨m+n,fun b v => ?_⟩
    obtain ⟨M,nm,bm⟩ := hm b v
    obtain ⟨N,nn,bn⟩ := hn b v
    refine ⟨M+N,add_nonneg nm nn,fun t ht => ?_⟩
    rw [map_add,add_mul]
    apply (norm_add_le _ _).trans
    exact add_le_add ((bm t ht).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) nm))
      ((bn t ht).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) nn))
  | mul_X p i hp =>
    obtain ⟨m,hm⟩ := hp
    refine ⟨m+1,fun b v => ?_⟩
    obtain ⟨M,nm,bm⟩ := hm b v
    refine ⟨M*(‖b i‖+‖v i‖),by positivity,fun t ht => ?_⟩
    rw [map_mul,norm_mul,eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pow_succ,
      mul_mul_mul_comm M]
    apply mul_le_mul (bm t ht) _ (by positivity) (by positivity)
    apply (norm_add_le _ _).trans
    rw [norm_mul,add_mul,mul_comm ‖v i‖]
    exact add_le_add
      (le_mul_of_one_le_right (norm_nonneg _) ht) (le_refl _)
lemma sum_bound (p : Polynomial (MvPolynomial (Fin d) ℂ)) (q : MvPolynomial (Fin d) ℂ) :
    ∃ D : ℕ, ∀ (b v : Fin d → ℂ), ∃ K : ℝ, ∀ t : ℂ, 1 ≤ ‖t‖ →
      (∑ i ∈ Finset.range (p.natDegree+1), ‖eval (b + t • v) (q*p.coeff i)‖) ≤ K * ‖t‖^D := by
  let S := Finset.range (p.natDegree+1)
  choose D hD using fun i => power_bound (q*p.coeff i)
  refine ⟨∑ i ∈ S, D i,fun b v => ?_⟩
  choose K nK hK using fun i => hD i b v
  refine ⟨∑ i ∈ S, K i,fun t ht => ?_⟩
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact (hK i t ht).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht (Finset.single_le_sum (fun i _ => Nat.zero_le (D i)) hi)) (nK i))
end LineTest
namespace LineTest
open MvPolynomial
variable {d : ℕ}
lemma on_line (p : Polynomial (MvPolynomial (Fin d) ℂ)) (q : MvPolynomial (Fin d) ℂ)
    (f : (Fin d → ℂ) → ℂ)
    (cf : ∀ x, eval x q ≠ 0 → ContinuousAt f x)
    (eq : ∀ x, eval x q ≠ 0 → Polynomial.eval₂ (eval x) (f x) p = 0)
    (b v : Fin d → ℂ) (qb : eval b q ≠ 0) (pb : eval b p.leadingCoeff ≠ 0)
    (D : ℕ) (K : ℝ) (bound : ∀ t : ℂ, 1 ≤ ‖t‖ →
      (∑ i ∈ Finset.range (p.natDegree+1), ‖eval (b + t • v) (q*p.coeff i)‖) ≤ K * ‖t‖^D) :
    ∃ r : Polynomial ℂ, r.natDegree ≤ D ∧ ∀ t : ℂ,
      Polynomial.eval t r = eval (b + t • v) q *
        (eval (b + t • v) p.leadingCoeff * f (b + t • v)) := by
  let z := fun t : ℂ => b + t • v
  have ct : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  let ψ := ray b v
  have nz (A) (n : eval b A ≠ 0) : ψ A ≠ 0 := by
    intro h
    have e := eval_ray b v A 0
    rw [show ray b v A = 0 from h,Polynomial.eval_zero,zero_smul,add_zero] at e
    exact n e.symm
  have lc : (p.map ψ).leadingCoeff = ψ p.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ψ (nz _ pb)
  have np : p.map ψ ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mp (by rw [lc]; exact nz _ pb)
  have em (t) : (Polynomial.evalRingHom t).comp ψ = eval (z t) :=
    RingHom.ext fun A => eval_ray b v A t
  have c (t) (h : Polynomial.eval t (ψ q) ≠ 0) : ContinuousAt (f ∘ z) t :=
    (cf _ (by rwa [← show Polynomial.eval t (ψ q) = eval (z t) q from eval_ray b v q t])).comp
      ct.continuousAt
  have e (t) (h : Polynomial.eval t (ψ q) ≠ 0) :
      PlaneRoot.atXY t ((f ∘ z) t) (p.map ψ) = 0 := by
    change Polynomial.eval₂ (Polynomial.evalRingHom t) (f (z t)) (p.map ψ) = 0
    rw [Polynomial.eval₂_map,em]
    exact eq _ (by rwa [← show Polynomial.eval t (ψ q) = eval (z t) q from eval_ray b v q t])
  obtain ⟨df,H⟩ := PlaneRoot.extend (p.map ψ) np (ψ q) (nz _ qb) (f ∘ z) c e
  obtain ⟨r,dr,er⟩ := PlaneRoot.entire_polynomial _ df D K (fun t ht => (H t).trans (by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero ψ (nz _ pb)]
    apply le_trans _ (bound t ht)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.coeff_map,← map_mul]
    exact congrArg norm (eval_ray b v _ t)))
  refine ⟨r,dr,fun t => ?_⟩
  rw [er,lc]
  simp only [ψ,eval_ray,Function.comp_apply,z]
theorem affine_root_regular (d : ℕ) (U : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → ℂ)
    (op : IsOpen U) (big : ∃ q : MvPolynomial (Fin d) ℂ, q ≠ 0 ∧
       ∀ x, eval x q ≠ 0 → x ∈ U)
    (cf : ContinuousOn f U)
    (root : ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ U,
       eval (Fin.cons (f x) x) P = 0) :
    ∃ A B : MvPolynomial (Fin d) ℂ, ∀ x ∈ U, eval x B ≠ 0 ∧ eval x A = eval x B * f x := by
  obtain ⟨q,nq,mem⟩ := big
  obtain ⟨P,nP,zero⟩ := root
  let p := finSuccEquiv ℂ d P
  have np : p ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv ℂ d).injective).mpr nP
  have eq (x) (n : eval x q ≠ 0) : Polynomial.eval₂ (eval x) (f x) p = 0 := by
    have e := zero x (mem _ n)
    rw [MvPolynomial.eval_eq_eval_mv_eval',Polynomial.eval_map] at e
    exact e
  have ct (x) (n : eval x q ≠ 0) : ContinuousAt f x :=
    (cf x (mem _ n)).continuousAt (op.mem_nhds (mem _ n))
  let h := fun x => eval x q * (eval x p.leadingCoeff * f x)
  let B := q * p.leadingCoeff
  have nb : B ≠ 0 := mul_ne_zero nq (Polynomial.leadingCoeff_ne_zero.mpr np)
  obtain ⟨b,_,ne⟩ := LocalRegular.dominant_nonzero (s := univ) ⟨0,univ_mem⟩ nb
  obtain ⟨D,k⟩ := sum_bound p q
  have all : ∀ᶠ x in 𝓝 b, ∀ v, ∃ r : Polynomial ℂ, r.natDegree ≤ D ∧
      ∀ t : ℂ, Polynomial.eval t r = h (x + t • v) := by
    filter_upwards [B.continuous_eval.continuousAt.eventually_ne ne] with x nx
    intro v
    rw [show B = q * p.leadingCoeff from rfl,map_mul,mul_ne_zero_iff] at nx
    obtain ⟨K,hK⟩ := k x v
    exact on_line p q f ct eq x v nx.1 nx.2 D K hK
  obtain ⟨A,hA⟩ := polynomial h D b all
  apply LocalRegular.affine_regular d U f op cf
  refine ⟨A,B,nb,fun x _ => ?_⟩
  rw [hA,show B = q*p.leadingCoeff from rfl,map_mul,mul_assoc]
end LineTest
theorem scalarRegularity : FiniteDescent.H1 := by
  intro d U f op big cf root z hz
  obtain ⟨A,B,h⟩ := LineTest.affine_root_regular d U f op big cf root
  exact ⟨A,B,(h z hz).1,fun x hx => (h x hx).2⟩
end
section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace ConeFacts
open MvPolynomial
variable {k : ℕ} {I : Type}
noncomputable def table (l : I → Fin k → ℂ) :
    MvPolynomial (Fin k) ℂ →+* (I → ℂ) where
  toFun p i := eval (l i) p
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
def rootOver {R A : Type} [CommRing R] [CommRing A] (e : R →+* A) (a : A) : Prop :=
  ∃ p : Polynomial R, p ≠ 0 ∧ Polynomial.eval₂ e a p = 0
lemma root_iff {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (a : A) :
    rootOver (algebraMap R A) a ↔ IsAlgebraic R a := by
  simp only [rootOver,IsAlgebraic,Polynomial.aeval_def]
lemma table_apply (l : I → Fin k → ℂ) (p : MvPolynomial (Fin k) ℂ) (i : I) :
    table l p i = eval (l i) p := rfl
lemma at_one (l : I → Fin k → ℂ) (f : I → ℂ)
    (P : Polynomial (MvPolynomial (Fin k) ℂ)) (i : I) :
    Polynomial.eval₂ (eval (l i)) (f i) P = (Polynomial.eval₂ (table l) f P) i := by
  rw [Polynomial.eval₂_eq_sum_range,Polynomial.eval₂_eq_sum_range,Finset.sum_apply]
  simp only [Pi.mul_apply,Pi.pow_apply,table_apply]
lemma table_roots (l : I → Fin k → ℂ) (f : I → ℂ) :
    rootOver (table l) f ↔
    ∃ P : MvPolynomial (Fin (k+1)) ℂ, P ≠ 0 ∧ ∀ i, eval (Fin.cons (f i) (l i)) P = 0 := by
  unfold rootOver
  rw [(finSuccEquiv ℂ k).surjective.exists]
  apply exists_congr
  intro P
  rw [map_ne_zero_iff _ (finSuccEquiv ℂ k).injective]
  apply and_congr_right
  intro _
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [MvPolynomial.eval_eq_eval_mv_eval',Polynomial.eval_map,at_one,Pi.zero_apply]
theorem projection_algebraic {m a : ℕ} {X : Set (HSpace m)} (sx : CompactCharted m a X)
    (L : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+1) → ℂ)) :
    let T := {x : Fin (m+1) → ℂ | x ≠ 0 ∧ projPt x ∈ X}
    ∀ A : MvPolynomial (Fin (m+1)) ℂ,
      ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
        eval (Fin.cons (eval x A) (L x)) P = 0 := by
  intro T A
  let V := EuclideanSpace ℂ (Fin (m+1) × Fin (0+1))
  let w : Fin (0+1) → ℂ := 1
  have nw : w ≠ 0 := one_ne_zero
  let F : C(HSpace m,HSpace 0) := ContinuousMap.const _ (projPt w)
  let D := {v : V | ∃ x ∈ X,
    ∃ (z : Fin (m+1) → ℂ) (t : Fin (0+1) → ℂ), z ≠ 0 ∧ t ≠ 0 ∧
      projPt z = x ∧ projPt t = F x ∧ ∀ i, v i = z i.1 * t i.2}
  obtain ⟨_,r,g,dg,bounds,cover⟩ := chartCover m 0 a X F sx
    (fun _ _ _ _ _ => ⟨fun _ => w,differentiableAt_const _,Eventually.of_forall fun _ => ⟨nw,rfl⟩⟩)
  have samples := samplingBound _ D a r g dg bounds cover
  have rel := coneDependence _ D a samples
  let R := MvPolynomial (Fin (a+1)) ℂ
  let l := fun t : T => L t.val
  let : Algebra R (T → ℂ) := (table l).toAlgebra
  let S := Subalgebra.algebraicClosure R (T → ℂ)
  let U := table (fun t : T => t.val)
  have coord (i : Fin (m+1)) : U (MvPolynomial.X i) ∈ S := by
    let row : V →L[ℂ] (Fin (m+1) → ℂ) := ContinuousLinearMap.pi fun j => EuclideanSpace.proj (j,0)
    let p : Fin (a+1) → (Fin (a+1) → ℂ) →L[ℂ] ℂ := fun j => ContinuousLinearMap.proj j
    let M : Fin (a+2) → V →L[ℂ] ℂ :=
      Fin.cons (EuclideanSpace.proj (i,0)) (fun j => (p j).comp (L.comp row))
    obtain ⟨P,ne,zero⟩ := rel M
    apply (root_iff _ (R := R)).mp
    apply (table_roots l _).mpr
    refine ⟨P,ne,?_⟩
    intro x
    let v : V := WithLp.toLp 2 (fun jk => x.val jk.1)
    have h : v ∈ D := ⟨projPt x.val,x.property.2,x.val,w,x.property.1,nw,rfl,rfl,
      fun _ => (mul_one _).symm⟩
    have read : (fun j => M j v) = Fin.cons (α := fun _ => ℂ) (U (MvPolynomial.X i) x) (l x) := by
      funext j
      cases j using Fin.cases with
      | zero =>
        dsimp only [M,Fin.cons_zero]
        exact (eval_X (f := x.val) i).symm
      | succ j =>
        dsimp only [M,Fin.cons_succ]
        rfl
    rw [← read]
    exact zero v h
  have mem : U A ∈ S := by
    induction A using MvPolynomial.induction_on with
    | C c =>
      have e : U (C c) = algebraMap R (T → ℂ) (C c) :=
        funext fun t => (eval_C (f := t.val) c).trans (eval_C (f := l t) c).symm
      rw [e]
      exact S.algebraMap_mem _
    | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
    | mul_X x i hx => rw [map_mul]; exact S.mul_mem hx (coord i)
  obtain ⟨P,nP,h⟩ := (table_roots l (U A)).mp ((root_iff _ (R := R)).mpr mem)
  exact ⟨P,nP,fun x hx => h ⟨x,hx⟩⟩
end ConeFacts
end
section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GenericFiber
open MvPolynomial
variable {m a : ℕ} {X : Set (HSpace m)}
abbrev V (n : ℕ) := Fin (n+1) → ℂ
abbrev R (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ
def cone (X : Set (HSpace m)) : Set (V m) := {x | x ≠ 0 ∧ projPt x ∈ X}
lemma poly (sx : CompactCharted m a X) (L : V m →L[ℂ] V a) (A : R m) :
    ∃ F : Polynomial (R a), F ≠ 0 ∧ ∀ x ∈ cone X,
      (F.map (eval (L x))).eval (eval x A) = 0 := by
  obtain ⟨P,hP,h⟩ := ConeFacts.projection_algebraic sx L A
  refine ⟨finSuccEquiv ℂ (a+1) P, (map_ne_zero_iff _ (finSuccEquiv ℂ (a+1)).injective).mpr hP, ?_⟩
  intro x hx
  have t := h x hx
  rw [MvPolynomial.eval_eq_eval_mv_eval'] at t
  exact t
lemma avoid (sx : CompactCharted m a X) (L : V m →L[ℂ] V a) (A : R m)
    (dense : cone X ⊆ closure {x ∈ cone X | eval x A ≠ 0}) :
    ∃ q : R a, q ≠ 0 ∧ ∀ x ∈ cone X, eval (L x) q ≠ 0 → eval x A ≠ 0 := by
  obtain ⟨F,nF,hF⟩ := poly sx L A
  obtain ⟨G,hG,g⟩ := F.exists_eq_pow_rootMultiplicity_mul_and_not_dvd nF 0
  rw [map_zero,sub_zero] at hG g
  refine ⟨G.coeff 0, mt Polynomial.X_dvd_iff.mpr g, ?_⟩
  let f := fun x => (G.map (eval (L x))).eval (eval x A)
  have cont : Continuous f := by
    simp only [f, Polynomial.eval_map,Polynomial.eval₂_eq_sum_range]
    apply continuous_finsetSum
    intro i _
    exact ((continuous_eval _).comp L.continuous).mul ((continuous_eval A).pow i)
  have sub : closure {x ∈ cone X | eval x A ≠ 0} ⊆ {x | f x = 0} := by
    apply closure_minimal _ (isClosed_eq cont continuous_const)
    rintro x ⟨hx,hn⟩
    have t := hF x hx
    rw [hG,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X] at t
    exact (mul_eq_zero.mp t).resolve_left (pow_ne_zero _ hn)
  intro x hx hq hz
  have e : f x = 0 := sub (dense hx)
  unfold f at e
  rw [hz,Polynomial.eval_zero_map,← Polynomial.coeff_zero_eq_eval_zero] at e
  exact hq e
end GenericFiber
end
section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture GraphAtlas
namespace GenericFiber
variable {m a : ℕ} {X : Set (HSpace m)}
lemma closed_full (sx : CompactCharted m a X) : IsClosed (insert 0 (cone X)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have nz : x ≠ 0 := fun e => hx (Or.inl e)
  have cp : ContinuousAt projPt x := by
    apply continuousAt_pi.mpr
    intro ij
    exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
      (continuous_finsetSum _ (fun i _ =>
        (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)
  have out : projPt x ∈ Xᶜ := fun h => hx (Or.inr ⟨nz,h⟩)
  filter_upwards [cp.preimage_mem_nhds (sx.1.isClosed.isOpen_compl.mem_nhds out),
    isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({0} : Set (V m))ᶜ from nz)] with z hz hn
  rintro (e|h)
  · exact hn e
  · exact hz h.2
lemma coercive (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ cone X, c * ‖x‖ ≤ ‖L x‖ := by
  let K := sphere (0 : V m) 1 ∩ insert 0 (cone X)
  have compact : IsCompact K := (isCompact_sphere _ _).inter_right (closed_full sx)
  have normed : ∀ x ∈ cone X, (‖x‖ : ℂ)⁻¹ • x ∈ K := by
    intro x hx
    have hn := norm_ne_zero_iff.mpr hx.1
    have nc : (‖x‖ : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn)
    refine ⟨?_,Or.inr ⟨smul_ne_zero nc hx.1,?_⟩⟩
    · rw [mem_sphere,dist_zero_right,norm_smul,norm_inv,Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hn]
    · rw [projPt_smul _ nc]
      exact hx.2
  by_cases h : K.Nonempty
  · obtain ⟨z,hz,minz⟩ := compact.exists_isMinOn h L.continuous.norm.continuousOn
    have nz : z ≠ 0 := by
      intro e
      have t := hz.1
      rw [e,mem_sphere,dist_self] at t
      exact zero_ne_one t
    refine ⟨‖L z‖,norm_pos_iff.mpr (ker z (hz.2.resolve_left nz)),?_⟩
    intro x hx
    have t : ‖L z‖ ≤ ‖L ((‖x‖ : ℂ)⁻¹ • x)‖ := minz (normed x hx)
    rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_eq_div] at t
    exact (le_div_iff₀ (norm_pos_iff.mpr hx.1)).mp t
  · exact ⟨1,one_pos,fun x hx => False.elim (h ⟨_,normed x hx⟩)⟩
theorem no_escape (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0)
    (W : Set (V m)) (oW : IsOpen W) (hit : ∀ x ∈ cone X, L x = y → x ∈ W) :
    ∀ᶠ v in 𝓝 y, ∀ x ∈ cone X, L x = v → x ∈ W := by
  obtain ⟨c,hc,b⟩ := coercive sx L ker
  let B := ‖y‖ + 1
  let K := closedBall (0 : V m) (B/c) ∩ insert 0 (cone X) ∩ Wᶜ
  have compact : IsCompact K :=
    ((isCompact_closedBall _ _).inter_right (closed_full sx)).inter_right oW.isClosed_compl
  have out : y ∈ (L '' K)ᶜ := by
    rintro ⟨x,⟨⟨_,hx⟩,hw⟩,eq⟩
    rcases hx with h|h
    · exact ny (eq.symm.trans (h ▸ map_zero L))
    · exact hw (hit x h eq)
  filter_upwards [(compact.image L.continuous).isClosed.isOpen_compl.mem_nhds out,
    continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖y‖ < B by unfold B; linarith))]
    with v hv hnorm
  intro x hx e
  by_contra hn
  apply hv
  refine ⟨x,⟨⟨?_,Or.inr hx⟩,hn⟩,e⟩
  rw [mem_closedBall,dist_zero_right,le_div_iff₀ hc,mul_comm]
  exact (b x hx).trans ((congrArg norm e).le.trans (le_of_lt hnorm))
end GenericFiber
end
section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GenericFiber
variable {m a : ℕ} {X : Set (HSpace m)}
def fiber (X : Set (HSpace m)) (L : V m →L[ℂ] V a) (y : V a) :=
  {x ∈ cone X | L x = y}
def branch (X : Set (HSpace m)) (L : V m →L[ℂ] V a) (y : V a) (x : V m) :=
  ∃ g : V a → V m, ContinuousAt g y ∧ g y = x ∧
    (∀ᶠ v in 𝓝 y, g v ∈ cone X ∧ L (g v) = v) ∧
    (∀ᶠ t in 𝓝 x, t ∈ cone X → g (L t) = t)
theorem sheets (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0)
    (fin : (fiber X L y).Finite)
    (br : ∀ x ∈ fiber X L y, branch X L y x) :
    ∃ g : fiber X L y → V a → V m,
      (∀ i, ContinuousAt (g i) y ∧ g i y = i.val) ∧
      ∀ᶠ v in 𝓝 y, Function.Injective (fun i => g i v) ∧
        range (fun i => g i v) = fiber X L v := by
  classical
  let I := ↥(fiber X L y)
  let : Fintype I := fin.fintype
  choose g cg eq fg inv using fun i : I => br i.val i.property
  refine ⟨g, fun i => ⟨cg i,eq i⟩, ?_⟩
  let W := ⋃ i : I, interior {t | t ∈ cone X → g i (L t) = t}
  have hit : ∀ x ∈ cone X, L x = y → x ∈ W := by
    intro x hx e
    let i : I := ⟨x,hx,e⟩
    exact mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr (inv i)⟩
  have inj : ∀ᶠ v in 𝓝 y, ∀ i j : I, i ≠ j → g i v ≠ g j v := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases e : i = j
    · exact Eventually.of_forall fun _ ne => False.elim (ne e)
    have ne : g i y ≠ g j y := by rw [eq,eq]; exact fun t => e (Subtype.ext t)
    filter_upwards [((cg i).ne_iff_eventually_ne (cg j)).mp ne] with v hv
    exact fun _ => hv
  filter_upwards [inj,eventually_all.mpr fg,no_escape sx L ker ny W
    (isOpen_iUnion fun _ => isOpen_interior) hit] with v hi hf he
  refine ⟨fun i j t => Classical.byContradiction fun n => hi i j n t,?_⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact hf i
  · rintro ⟨hx,e⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (he x hx e)
    have h : g i (L x) = x := interior_subset hi hx
    exact ⟨i,e ▸ h⟩
end GenericFiber
end
section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GenericFiber
variable {m a : ℕ} {X : Set (HSpace m)}
lemma matching {r : ℕ} (f g : Fin r → V m)
    (fi : Function.Injective f) (_gi : Function.Injective g) (h : range f = range g) :
    ∃ σ : Equiv.Perm (Fin r), ∀ i, g (σ i) = f i := by
  classical
  choose σ s using fun i => show ∃ j, g j = f i from (show f i ∈ range g by rw [← h]; exact mem_range_self i)
  have inj : Function.Injective σ := fun i j e => fi ((s i).symm.trans ((congrArg g e).trans (s j)))
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp inj),s⟩
theorem globalize (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {U : Set (V a)} (oU : IsOpen U) (cU : IsPreconnected U)
    {z : V a} (hz : z ∈ U) (nz : ∀ y ∈ U, y ≠ 0)
    (fin : ∀ y ∈ U, (fiber X L y).Finite)
    (br : ∀ y ∈ U, ∀ x ∈ fiber X L y, branch X L y x) :
    ∃ (r : ℕ) (g : V a → Fin r → V m),
      (∀ y ∈ U, Function.Injective (g y) ∧ range (g y) = fiber X L y) ∧
      (∀ y ∈ U, ∃ σ : V a → Equiv.Perm (Fin r),
        ∀ i, ContinuousAt (fun v => g v (σ v i)) y) := by
  classical
  let n := fun y => Nat.card (fiber X L y)
  have ct : ContinuousOn n U := by
    intro y hy
    obtain ⟨g,_,h⟩ := sheets sx L ker (nz y hy) (fin y hy) (br y hy)
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := n y)).congr_of_eventuallyEq
    filter_upwards [h] with v hv
    change Nat.card (fiber X L v) = Nat.card (fiber X L y)
    rw [← hv.2]
    exact (Nat.card_congr (Equiv.ofInjective _ hv.1)).symm
  let r := n z
  have eqv : ∀ y ∈ U, Nonempty (Fin r ≃ fiber X L y) := by
    intro y hy
    let : Finite (fiber X L y) := (fin y hy).to_subtype
    have e : r = Nat.card (fiber X L y) := cU.constant ct hz hy
    rw [e]
    exact ⟨(Finite.equivFin _).symm⟩
  let e := fun y hy => Classical.choice (eqv y hy)
  let g : V a → Fin r → V m := fun y i => if h : y ∈ U then (e y h i).val else 0
  have spec : ∀ y ∈ U, Function.Injective (g y) ∧ range (g y) = fiber X L y := by
    intro y hy
    have eg : g y = fun i => (e y hy i).val := by funext i; simp only [g,dif_pos hy]
    rw [eg]
    refine ⟨Subtype.val_injective.comp (e y hy).injective,Set.ext fun x => ⟨?_,?_⟩⟩
    · rintro ⟨i,rfl⟩
      exact (e y hy i).property
    · intro h
      exact ⟨(e y hy).symm ⟨x,h⟩,congrArg Subtype.val ((e y hy).apply_symm_apply _)⟩
  refine ⟨r,g,spec,?_⟩
  intro y hy
  obtain ⟨f,cf,hf⟩ := sheets sx L ker (nz y hy) (fin y hy) (br y hy)
  let p := fun v i => f (e y hy i) v
  have loc : ∀ᶠ v in 𝓝 y, ∃ σ : Equiv.Perm (Fin r), ∀ i, g v (σ i) = p v i := by
    filter_upwards [hf,oU.mem_nhds hy] with v hv hu
    apply matching _ _ (hv.1.comp (e y hy).injective) (spec v hu).1
    rw [(spec v hu).2,← hv.2]
    exact (e y hy).surjective.range_comp (fun i => f i v)
  choose σ hσ using fun v => show ∃ σ : Equiv.Perm (Fin r),
      (∃ τ : Equiv.Perm (Fin r), ∀ i, g v (τ i) = p v i) → ∀ i, g v (σ i) = p v i from by
    by_cases b : ∃ τ : Equiv.Perm (Fin r), ∀ i, g v (τ i) = p v i
    · exact ⟨b.choose,fun _ => b.choose_spec⟩
    · exact ⟨1,fun h => (b h).elim⟩
  refine ⟨σ,fun i => (cf (e y hy i)).1.congr_of_eventuallyEq ?_⟩
  filter_upwards [loc] with v hv
  exact hσ v hv i
end GenericFiber
end
section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture GraphAtlas MvPolynomial
namespace ConeDomain
variable {a m : ℕ} {X : Set (HSpace m)}
def cone (X : Set (HSpace m)) : Set (Fin (m+1) → ℂ) := {x | x ≠ 0 ∧ projPt x ∈ X}
lemma chart (sx : CompactCharted m a X) {z : HSpace m} (hz : z ∈ X) :
    ∃ (u : HChartSpace a) (ε : ℝ) (g : HChartSpace a → Fin (m+1) → ℂ),
      HolLiftInto X (ball u ε) g ∧
      ∀ᶠ y in 𝓝 z, y ∈ X → ∃ t ∈ ball u ε, projPt (g t) = y := by
  obtain ⟨W,V,g,h,hg,op,hv,im,inv,e,_⟩ := sx.2.2 z hz
  have hw : h z ∈ W := by
    obtain ⟨x,hx,rfl⟩ := (show z ∈ (fun x => projPt (g x)) '' W by rw [im]; exact ⟨hz,hv⟩)
    rwa [e x hx]
  obtain ⟨ε,hε,sub⟩ := isOpen_iff.mp hg.1 _ hw
  have ret := eventually_nhdsWithin_iff.mp
    ((inv z ⟨hz,hv⟩).tendsto.eventually (show ∀ᶠ y in 𝓝 (h z), y ∈ ball (h z) ε from ball_mem_nhds _ hε))
  refine ⟨h z,ε,g,⟨isOpen_ball,hg.2.1.mono sub,fun x hx => hg.2.2 x (sub hx)⟩,?_⟩
  filter_upwards [ret,op.mem_nhds hv] with y hy vy xy
  obtain ⟨u,hu,eu⟩ := (show y ∈ (fun x => projPt (g x)) '' W by rw [im]; exact ⟨xy,vy⟩)
  refine ⟨u,?_,eu⟩
  have hh := hy ⟨xy,vy⟩
  rwa [← eu,e u hu] at hh
lemma diff_eval (B : MvPolynomial (Fin (m+1)) ℂ) :
    Differentiable ℂ (fun x => eval x B) := by
  induction B using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiable_const _
  | add x y dx dy => simp only [map_add]; exact dx.add dy
  | mul_X x i dx => simp only [map_mul,eval_X]; exact dx.mul (differentiable_apply i)
lemma continue_ball {u v y : HChartSpace a} {ε : ℝ}
    {f : HChartSpace a → ℂ} (df : DifferentiableOn ℂ f (ball u ε))
    (hv : v ∈ ball u ε) (hy : y ∈ ball u ε) (h : ∀ᶠ x in 𝓝 v, f x = 0) :
    f y = 0 := by
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight (y-v)
  let l := fun t => v + L t
  let U := l ⁻¹' ball u ε
  have dl : Differentiable ℂ l := (differentiable_const v).add L.differentiable
  have o : IsOpen U := isOpen_ball.preimage dl.continuous
  have cv : Convex ℝ U := by
    let A : ℂ →ᵃ[ℝ] HChartSpace a :=
      (AffineMap.const ℝ ℂ v) + ((L.restrictScalars ℝ).toLinearMap.toAffineMap)
    exact (convex_ball u ε).affine_preimage A
  have e : l 0 = v := by simp [l]
  have r : l 1 = y := by simp [l,L]
  have hu : (0 : ℂ) ∈ U := show l 0 ∈ ball u ε by rwa [e]
  have hy' : (1 : ℂ) ∈ U := show l 1 ∈ ball u ε by rwa [r]
  have d : DifferentiableOn ℂ (f ∘ l) U := df.comp dl.differentiableOn (fun _ h => h)
  have b : (f ∘ l) =ᶠ[𝓝 0] fun _ => 0 :=
    (dl.continuous.tendsto 0).eventually (show ∀ᶠ y in 𝓝 (l 0), f y = 0 by rwa [e])
  have z := (d.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      cv.isPreconnected hu b hy'
  simpa only [Function.comp_apply,r] using z
def vanishes (B : MvPolynomial (Fin (m+1)) ℂ) (x : HSpace m) : Prop :=
  ∀ z, z ≠ 0 → projPt z = x → eval z B = 0
lemma unique_chart {u v : HChartSpace a} {ε : ℝ} {g : HChartSpace a → Fin (m+1) → ℂ}
    (hg : HolLiftInto X (ball u ε) g)
    {B : MvPolynomial (Fin (m+1)) ℂ} (hv : v ∈ ball u ε)
    (h : ∀ᶠ t in 𝓝 v, vanishes B (projPt (g t))) :
    ∀ y ∈ ball u ε, vanishes B (projPt (g y)) := by
  intro y hy z nz ez
  obtain ⟨c,nc,rfl⟩ := proportional nz (hg.2.2 y hy).1 ez
  have d : DifferentiableOn ℂ (fun t => eval (c • g t) B) (ball u ε) :=
    (diff_eval B).comp_differentiableOn (hg.2.1.const_smul c)
  apply continue_ball d hv hy
  filter_upwards [h,hg.1.mem_nhds hv] with t ht htm
  exact ht _ (smul_ne_zero nc (hg.2.2 t htm).1) (projPt_smul _ nc)
def region (X : Set (HSpace m)) (B : MvPolynomial (Fin (m+1)) ℂ) :=
  {x | ∀ᶠ y in 𝓝 x, y ∈ X → vanishes B y}
lemma region_all (sx : CompactCharted m a X) {B : MvPolynomial (Fin (m+1)) ℂ}
    (non : (X ∩ region X B).Nonempty) : X ⊆ region X B := by
  have op : IsOpen (region X B) := isOpen_setOfPred_eventually_nhds
  have closed : X ∩ closure (X ∩ region X B) ⊆ region X B := by
    rintro x ⟨hx,cl⟩
    obtain ⟨u,ε,g,hg,near⟩ := chart sx hx
    obtain ⟨y,hy,xy,ry⟩ := mem_closure_iff_nhds.mp cl _ near
    obtain ⟨v,hv,ev⟩ := hy xy
    have cv := (chart_proj (hg.2.1.differentiableAt (hg.1.mem_nhds hv)) (hg.2.2 v hv).1).continuousAt
    have loc : ∀ᶠ t in 𝓝 v, vanishes B (projPt (g t)) := by
      have rv : projPt (g v) ∈ region X B := ev.symm ▸ ry
      filter_upwards [cv.eventually (show ∀ᶠ z in 𝓝 (projPt (g v)), z ∈ X → vanishes B z from rv),
        hg.1.mem_nhds hv] with t ht hu
      exact ht (hg.2.2 t hu).2
    change ∀ᶠ y in 𝓝 x, y ∈ X → vanishes B y
    filter_upwards [near] with w hw xw
    obtain ⟨t,ht,rfl⟩ := hw xw
    exact unique_chart hg hv loc t ht
  intro x hx
  by_contra nh
  let V := (closure (X ∩ region X B))ᶜ
  have sub : X ⊆ region X B ∪ V := fun y hy => or_iff_not_imp_right.mpr
    (fun ny => closed ⟨hy,not_not.mp ny⟩)
  obtain ⟨y,hy,ry,ny⟩ := sx.2.1.2 _ _ op isClosed_closure.isOpen_compl sub non
    ⟨x,hx,fun h => nh (closed ⟨hx,h⟩)⟩
  exact ny (subset_closure ⟨hy,ry⟩)
lemma lift_vanish {z : Fin (m+1) → ℂ} (hz : z ∈ cone X)
    {B : MvPolynomial (Fin (m+1)) ℂ} (h : ∀ᶠ w in 𝓝 z, w ∈ cone X → eval w B = 0) :
    vanishes B (projPt z) := by
  intro w nw ew
  obtain ⟨c,_,rfl⟩ := proportional nw hz.1 ew
  let L := fun t : ℂ => t • z
  have d : Differentiable ℂ L := ((ContinuousLinearMap.id ℂ ℂ).smulRight z).differentiable
  have e : L 1 = z := one_smul _ _
  have zero : (fun t => eval (L t) B) =ᶠ[𝓝 1] fun _ => 0 := by
    have loc : ∀ᶠ w in 𝓝 (L 1), w ∈ cone X → eval w B = 0 := by rwa [e]
    filter_upwards [(d.continuous.tendsto 1).eventually loc,
      (continuousAt_id (x := (1 : ℂ))).eventually_ne one_ne_zero] with t ht nt
    exact ht ⟨smul_ne_zero nt hz.1,(projPt_smul z nt).symm ▸ hz.2⟩
  have a := (((diff_eval B).comp d).differentiableOn.analyticOnNhd isOpen_univ)
  exact a.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
    (mem_univ 1) zero (mem_univ c)
lemma propagate (sx : CompactCharted m a X) {z : Fin (m+1) → ℂ} (hz : z ∈ cone X)
    {B : MvPolynomial (Fin (m+1)) ℂ} (h : ∀ᶠ w in 𝓝 z, w ∈ cone X → eval w B = 0) :
    ∀ w ∈ cone X, eval w B = 0 := by
  obtain ⟨u,ε,g,hg,near⟩ := chart sx hz.2
  obtain ⟨v,hv,ev⟩ := near.self_of_nhds hz.2
  obtain ⟨c,nc,ec⟩ := proportional hz.1 (hg.2.2 v hv).1 ev.symm
  have cg : ContinuousAt (fun y => c • g y) v :=
    (hg.2.1.differentiableAt (hg.1.mem_nhds hv)).continuousAt.const_smul c
  have loc : ∀ᶠ t in 𝓝 v, vanishes B (projPt (g t)) := by
    have ss := h.eventually_nhds
    rw [ec] at ss
    filter_upwards [cg.eventually ss,hg.1.mem_nhds hv] with t ht hu
    rw [← projPt_smul (g t) nc]
    exact lift_vanish ⟨smul_ne_zero nc (hg.2.2 t hu).1,(projPt_smul _ nc).symm ▸ (hg.2.2 t hu).2⟩ ht
  have mem : projPt z ∈ region X B := by
    change ∀ᶠ y in 𝓝 (projPt z), y ∈ X → vanishes B y
    filter_upwards [near] with w hw xw
    obtain ⟨t,ht,rfl⟩ := hw xw
    exact unique_chart hg hv loc t ht
  intro w hw
  have r : ∀ᶠ y in 𝓝 (projPt w), y ∈ X → vanishes B y := region_all sx ⟨_,hz.2,mem⟩ hw.2
  exact r.self_of_nhds hw.2 w hw.1 rfl
theorem cone_domain (sx : CompactCharted m a X)
    (A B : MvPolynomial (Fin (m+1)) ℂ)
    (h : ∀ x ∈ cone X, eval x A * eval x B = 0) :
    (∀ x ∈ cone X, eval x A = 0) ∨ (∀ x ∈ cone X, eval x B = 0) := by
  by_cases ha : ∀ x ∈ cone X, eval x A = 0
  · exact Or.inl ha
  push Not at ha
  obtain ⟨z,hz,nz⟩ := ha
  right
  apply propagate sx hz
  filter_upwards [A.continuous_eval.continuousAt.eventually_ne nz] with x nx hx
  exact (mul_eq_zero.mp (h x hx)).resolve_left nx
theorem cone_density (sx : CompactCharted m a X) {B : MvPolynomial (Fin (m+1)) ℂ}
    (non : ∃ x ∈ cone X, eval x B ≠ 0) :
    cone X ⊆ closure {x | x ∈ cone X ∧ eval x B ≠ 0} := by
  obtain ⟨x,hx,nx⟩ := non
  intro z hz
  by_contra nh
  apply nx
  refine propagate sx hz ?_ x hx
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds nh] with t ht h
  exact not_not.mp fun n => ht (subset_closure ⟨h,n⟩)
end ConeDomain
end
section
namespace GoodProjection
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
open MvPolynomial
variable {m d : ℕ}
lemma linear_poly (L : (Fin m → ℂ) →L[ℂ] ℂ) :
    ∃ p : MvPolynomial (Fin m) ℂ, ∀ x, eval x p = L x := by
  let b := Pi.basisFun ℂ (Fin m)
  refine ⟨∑ i, X i * C (L (b i)),fun x => ?_⟩
  have h : ∑ i, x i • b i = x := b.sum_repr x
  have k := congrArg L h
  simpa only [map_sum,map_mul,eval_X,eval_C,map_smul,smul_eq_mul] using k
lemma linear_pull (L : (Fin m → ℂ) →L[ℂ] (Fin d → ℂ)) :
    ∃ F : MvPolynomial (Fin d) ℂ →+* MvPolynomial (Fin m) ℂ,
      ∀ p x, eval x (F p) = eval (L x) p := by
  choose P h using fun i => linear_poly ((ContinuousLinearMap.proj i).comp L)
  refine ⟨(bind₁ P).toRingHom,fun p x => ?_⟩
  have h' := aeval_bind₁ x P p
  simp only [aeval_eq_eval] at h'
  have e : (fun i => eval x (P i)) = L x := funext fun i => h i x
  rw [e] at h'
  exact h'
lemma dominant_nonzero {s : Set (Fin d → ℂ)} (dom : ∃ b, s ∈ 𝓝 b)
    {q : MvPolynomial (Fin d) ℂ} (ne : q ≠ 0) : ∃ x ∈ s, eval x q ≠ 0 := by
  obtain ⟨b,hb⟩ := dom
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hb
  by_contra! h
  apply ne
  apply MvPolynomial.funext_set (fun i => ball (b i) r)
    (fun i => infinite_of_mem_nhds _ (ball_mem_nhds _ hr))
  intro x hx
  rw [map_zero]
  apply h x
  apply sub
  rw [mem_ball,dist_eq_norm_sub,pi_norm_lt_iff hr]
  intro i
  have hi := hx i (mem_univ _)
  rw [mem_ball,dist_eq_norm_sub] at hi
  exact hi
variable {n : ℕ}
lemma avoids {ι : Type} [Countable ι] (w : ι → Fin (n+1) → ℂ) (nz : ∀ i, w i ≠ 0) :
    ∃ K : (Fin (n+1) → ℂ) →L[ℂ] ℂ, ∀ i, K (w i) ≠ 0 := by
  let ev := fun i => ContinuousLinearMap.apply ℂ ℂ (w i)
  have surj (i) : Function.Surjective (ev i) := by
    obtain ⟨j,hj⟩ : ∃ j, w i j ≠ 0 := by
      by_contra! h
      exact nz i (funext h)
    intro t
    refine ⟨(t / w i j) • ContinuousLinearMap.proj (R := ℂ) j,?_⟩
    exact div_mul_cancel₀ t hj
  have d : Dense (⋂ i, ev i ⁻¹' ({0} : Set ℂ)ᶜ) :=
    dense_iInter_of_isOpen
      (fun i => isClosed_singleton.isOpen_compl.preimage (ev i).continuous)
      (fun i => (dense_compl_singleton (0 : ℂ)).preimage ((ev i).isOpenMap (surj i)))
  obtain ⟨K,hK⟩ := d.nonempty
  exact ⟨K,fun i => mem_iInter.mp hK i⟩
open ConeDomain
variable {a : ℕ} {X : Set (HSpace m)}
theorem separates {ι : Type} [Countable ι] (v : ι → Fin (m+1) → ℂ)
    (inj : Function.Injective v) :
    ∃ θ : (Fin (m+1) → ℂ) →L[ℂ] ℂ, Function.Injective (fun i => θ (v i)) := by
  let I := {p : ι × ι // p.1 ≠ p.2}
  obtain ⟨K,h⟩ := avoids (fun p : I => v p.val.1 - v p.val.2)
    (fun p => sub_ne_zero.mpr (inj.ne p.property))
  refine ⟨K,?_⟩
  intro i j e
  by_contra n
  apply h ⟨(i,j),n⟩
  rw [map_sub]
  exact sub_eq_zero.mpr e
theorem separates_set {S : Set (Fin (m+1) → ℂ)} (fin : S.Finite) :
    ∃ θ : (Fin (m+1) → ℂ) →L[ℂ] ℂ, InjOn θ S := by
  let : Countable S := fin.countable.to_subtype
  obtain ⟨θ,h⟩ := separates (fun x : S => x.val) Subtype.val_injective
  exact ⟨θ,fun x hx y hy e => congrArg Subtype.val (@h ⟨x,hx⟩ ⟨y,hy⟩ e)⟩
theorem pull_dense (sx : CompactCharted m a X)
    (M : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+1) → ℂ))
    (dom : ∃ b, M '' cone X ∈ 𝓝 b)
    {V : Set (Fin (a+1) → ℂ)}
    (big : ∃ q : MvPolynomial (Fin (a+1)) ℂ, q ≠ 0 ∧ ∀ y, eval y q ≠ 0 → y ∈ V) :
    cone X ⊆ closure {x | x ∈ cone X ∧ M x ∈ V} := by
  obtain ⟨q,nq,sub⟩ := big
  obtain ⟨_,⟨x,hx,rfl⟩,n⟩ := dominant_nonzero dom nq
  obtain ⟨F,hF⟩ := linear_pull M
  rw [← hF] at n
  apply (cone_density sx ⟨x,hx,n⟩).trans
  apply closure_mono
  rintro t ⟨ht,ne⟩
  rw [hF] at ne
  exact ⟨ht,sub _ ne⟩
end GoodProjection
end
section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture MvPolynomial
namespace GoodProjection
open ConeDomain
variable {m a : ℕ} {X : Set (HSpace m)}
abbrev RingOf (a : ℕ) := MvPolynomial (Fin (a+1)) ℂ
abbrev Space (a : ℕ) := Fin (a+1) → ℂ
lemma subst_poly (M : Space m →L[ℂ] Space a) (A : RingOf m)
    (F : Polynomial (RingOf a)) :
    ∃ P : RingOf m, ∀ x, eval x P = (F.map (eval (M x))).eval (eval x A) := by
  obtain ⟨L,e⟩ := linear_pull M
  refine ⟨Polynomial.eval₂ L A F,fun x => ?_⟩
  rw [Polynomial.eval_map,Polynomial.eval₂_eq_sum_range,Polynomial.eval₂_eq_sum_range,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,map_pow,e]
theorem simple_relation (sx : CompactCharted m a X) (M : Space m →L[ℂ] Space a)
    (dom : ∃ b, M '' cone X ∈ 𝓝 b) (A : RingOf m) :
    ∃ (F : Polynomial (RingOf a)) (q : RingOf a), q ≠ 0 ∧
      (∀ x ∈ cone X, (F.map (eval (M x))).eval (eval x A) = 0) ∧
      (∀ x ∈ cone X, eval (M x) q ≠ 0 →
        ((Polynomial.derivative F).map (eval (M x))).eval (eval x A) ≠ 0) := by
  classical
  let Rel := fun n : ℕ => ∃ F : Polynomial (RingOf a), F ≠ 0 ∧ F.natDegree = n ∧
    ∀ x ∈ cone X, (F.map (eval (M x))).eval (eval x A) = 0
  have non : ∃ n, Rel n := by
    obtain ⟨F,hF,e⟩ := GenericFiber.poly sx M A
    exact ⟨_,F,hF,rfl,e⟩
  obtain ⟨F,nF,deg,zero⟩ := Nat.find_spec non
  have pos : F.natDegree ≠ 0 := by
    intro e
    have eq := Polynomial.eq_C_of_natDegree_eq_zero e
    have nz : F.coeff 0 ≠ 0 := fun h => nF (eq.trans (by rw [h,map_zero]))
    obtain ⟨_,⟨x,hx,rfl⟩,ne⟩ := dominant_nonzero dom nz
    apply ne
    have z := zero x hx
    rwa [eq,Polynomial.map_C,Polynomial.eval_C] at z
  obtain ⟨P,p⟩ := subst_poly M A (Polynomial.derivative F)
  have exists_ne : ∃ x ∈ cone X, eval x P ≠ 0 := by
    by_contra! z
    apply Nat.find_min non (show (Polynomial.derivative F).natDegree < Nat.find non from
      (Polynomial.natDegree_derivative_lt pos).trans_eq deg)
    exact ⟨_,Polynomial.derivative_ne_zero.mpr pos,rfl,fun x hx => (p x).symm.trans (z x hx)⟩
  obtain ⟨q,nq,hq⟩ := GenericFiber.avoid sx M P (cone_density sx exists_ne)
  exact ⟨F,q,nq,zero,fun x hx ne => (p x) ▸ hq x hx ne⟩
theorem simple_coordinates (sx : CompactCharted m a X) (M : Space m →L[ℂ] Space a)
    (dom : ∃ b, M '' cone X ∈ 𝓝 b) :
    ∃ (F : Fin (m+1) → Polynomial (RingOf a)) (q : RingOf a), q ≠ 0 ∧
      (∀ x ∈ cone X, ∀ i, ((F i).map (eval (M x))).eval (x i) = 0) ∧
      (∀ x ∈ cone X, eval (M x) q ≠ 0 → ∀ i,
        ((Polynomial.derivative (F i)).map (eval (M x))).eval (x i) ≠ 0) := by
  choose F q n h g using fun i => simple_relation sx M dom (MvPolynomial.X i)
  refine ⟨F,∏ i, q i,Finset.prod_ne_zero_iff.mpr (fun i _ => n i),?_,?_⟩
  · intro x hx i
    simpa only [eval_X] using h i x hx
  intro x hx ne i
  rw [map_prod,Finset.prod_ne_zero_iff] at ne
  simpa only [eval_X] using g i x hx (ne i (Finset.mem_univ _))
end GoodProjection
end
section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture MvPolynomial
namespace GoodProjection
open ConeDomain
variable {m a : ℕ} {X : Set (HSpace m)}
lemma curve_derivative {b : ℂ → Space a} {u : ℂ → ℂ} {c : ℂ}
    (db : HasDerivAt b 0 0) (du : HasDerivAt u c 0) (P : Polynomial (RingOf a)) :
    HasDerivAt (fun t => (P.map (eval (b t))).eval (u t))
      (((Polynomial.derivative P).map (eval (b 0))).eval (u 0) * c) 0 := by
  have coeff (A : RingOf a) : HasDerivAt (fun t => eval (b t) A) 0 0 := by
    have h := ((diff_eval A) (b 0)).hasFDerivAt.comp_hasDerivAt 0 db
    rw [map_zero] at h
    exact h
  induction P using Polynomial.induction_on with
  | C A =>
    simp only [Polynomial.derivative_C,Polynomial.map_C,Polynomial.eval_C,Polynomial.map_zero,
      Polynomial.eval_zero,zero_mul]
    exact coeff A
  | add P Q dp dq =>
    simp only [map_add,Polynomial.map_add,Polynomial.eval_add,add_mul]
    exact dp.add dq
  | monomial n A _ =>
    simp only [Polynomial.derivative_C_mul_X_pow,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_C,Polynomial.map_X,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
      Polynomial.eval_X,map_mul,map_natCast,Polynomial.map_natCast,Polynomial.eval_natCast]
    convert! (coeff A).mul (du.pow (n+1)) using 1
    all_goals first | rfl | simp only [Pi.pow_apply]; ring
def Regular (T : Set (Space m)) (M : Space m →L[ℂ] Space a) (x : Space m) : Prop :=
  ∀ (u : ℂ → Space m) (v : Space m), u 0 = x → HasDerivAt u v 0 →
    (∀ᶠ t in 𝓝 0, u t ∈ T) → M v = 0 → v = 0
theorem generic_regular (sx : CompactCharted m a X) (M : Space m →L[ℂ] Space a)
    (dom : ∃ b, M '' cone X ∈ 𝓝 b) :
    ∃ q : RingOf a, q ≠ 0 ∧ ∀ x ∈ cone X, eval (M x) q ≠ 0 → Regular (cone X) M x := by
  obtain ⟨F,q,nq,h,d⟩ := simple_coordinates sx M dom
  refine ⟨q,nq,?_⟩
  rintro _ hx hn u v rfl du hu mv
  have db := M.hasFDerivAt.comp_hasDerivAt 0 du
  rw [mv] at db
  funext i
  let p : Space m →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have der := curve_derivative db (p.hasFDerivAt.comp_hasDerivAt 0 du) (F i)
  have eq : (fun t => (((F i).map (eval ((M ∘ u) t))).eval ((p ∘ u) t))) =ᶠ[𝓝 0]
      fun _ => 0 := hu.mono fun t ht => h (u t) ht i
  have z := (der.congr_of_eventuallyEq eq.symm).unique (hasDerivAt_const _ _)
  exact (mul_eq_zero.mp z).resolve_left (d _ hx hn i)
end GoodProjection
end
section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture GraphAtlas
namespace GoodProjection
open ConeDomain
variable {m a : ℕ} {X : Set (HSpace m)}
lemma strict {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : E → F} {x : E}
    {U : Set E} (hg : DifferentiableOn ℂ g U) (hu : U ∈ 𝓝 x) :
    HasStrictFDerivAt g (fderiv ℂ g x) x := by
  let L := fderiv ℂ g x
  let r := fun y => g y - g x - L (y-x)
  have dr : DifferentiableOn ℂ r U :=
    (hg.sub_const (g x)).sub (L.differentiable.comp_differentiableOn
      (differentiableOn_id.sub_const x))
  have diff := (hg.differentiableAt hu).hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at diff
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨δ,hd,h⟩ := Metric.eventually_nhds_iff.mp ((diff (show 0 < ε/4 by positivity)).and
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hu))
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ/5,by positivity,?_⟩
  rintro ⟨y,z⟩ hyz
  rw [Prod.dist_eq,max_lt_iff] at hyz
  change dist y x < δ / 5 ∧ dist z x < δ / 5 at hyz
  have bound (w : E) (hw : dist w x < δ) : ‖r w‖ ≤ ε/4 * δ := by
    have b : ‖r w‖ ≤ ε/4 * ‖w-x‖ := (h hw).1
    rw [← dist_eq_norm_sub w x] at b
    exact b.trans (mul_le_mul_of_nonneg_left hw.le (by positivity))
  have near (w : E) (hw : w ∈ ball z (δ/2)) : dist w x < δ := by
    rw [mem_ball] at hw
    linarith [dist_triangle w z x]
  have all : ball z (δ/2) ⊆ U := fun w hw => (h (near w hw)).2
  have maps : MapsTo r (ball z (δ/2)) (closedBall (r z) (ε*(δ/2))) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans (by linarith [bound w (near w hw), bound z (by linarith)])
  have mem : y ∈ ball z (δ/2) := by
    rw [mem_ball]
    linarith [dist_triangle y x z,dist_comm x z]
  have d := Complex.dist_le_div_mul_dist_of_mapsTo_ball (dr.mono all) maps mem
  have eq : r y - r z = g y - g z - L (y-z) := by
    simp only [r,map_sub]
    abel
  rw [mul_div_cancel_right₀ _ (show δ/2 ≠ 0 by positivity),dist_eq_norm_sub,
    dist_eq_norm_sub,eq] at d
  exact d
abbrev Param (a : ℕ) := ℂ × HChartSpace a
lemma lifted_chart (sx : CompactCharted m a X) {z : Space m} (hz : z ∈ cone X) :
    ∃ (p : Param a) (f : Param a → Space m) (J : Param a →L[ℂ] Space m) (s : Space m → Param a),
      f p = z ∧ HasStrictFDerivAt f J p ∧ Function.Injective J ∧
      (∀ᶠ t in 𝓝 p, f t ∈ cone X) ∧ Tendsto s (𝓝[cone X] z) (𝓝 p) ∧
      ∀ᶠ w in 𝓝[cone X] z, f (s w) = w := by
  obtain ⟨U,V,g,h,hg,op,xV,img,inv,left,imm⟩ := sx.2.2 _ hz.2
  obtain ⟨u,hu,eu⟩ := img.symm ▸ (show projPt z ∈ X ∩ V from ⟨hz.2,xV⟩)
  obtain ⟨k,nk,ek⟩ := proportional hz.1 (hg.2.2 u hu).1 eu.symm
  have nz := (hg.2.2 u hu).1
  have du := strict hg.2.1 (hg.1.mem_nhds hu)
  let D := fderiv ℂ g u
  let E := ℂ × HChartSpace a
  let p : E := (k,u)
  let f : E → Fin (m+1) → ℂ := fun t => t.1 • g t.2
  let J : E →L[ℂ] (Fin (m+1) → ℂ) :=
    k • (D.comp (ContinuousLinearMap.snd ℂ ℂ _)) + (ContinuousLinearMap.fst ℂ ℂ _).smulRight (g u)
  have df : HasStrictFDerivAt f J p := by
    have h := (ContinuousLinearMap.fst ℂ ℂ (HChartSpace a)).hasStrictFDerivAt.smul
      (du.comp p (ContinuousLinearMap.snd ℂ ℂ (HChartSpace a)).hasStrictFDerivAt)
    exact h
  have fst_ne : ∀ᶠ t in 𝓝 p, t.1 ≠ 0 := continuousAt_fst.eventually_ne nk
  have eq : projPt ∘ f =ᶠ[𝓝 p] (projPt ∘ g) ∘ Prod.snd := by
    filter_upwards [fst_ne] with t ht
    exact projPt_smul (g t.2) ht
  have dpf := (projector_diff (show f p ≠ 0 by exact smul_ne_zero nk nz)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)
  have dpg := (projector_diff nz).hasFDerivAt.comp u
    (du.hasFDerivAt.restrictScalars ℝ)
  have e := (dpf.congr_of_eventuallyEq eq.symm).fderiv.symm.trans
    (dpg.comp p (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
  have inj : Function.Injective J := by
    rintro ⟨b,y⟩ ⟨c,z⟩ he
    have same : y = z := by
      apply imm u hu
      rw [show fderiv ℝ (fun t => projPt (g t)) u = _ from dpg.fderiv]
      have h := congrArg (fderiv ℝ projPt (f p)) he
      change (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (b,y) =
        (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (c,z) at h
      rw [e] at h
      exact h
    subst z
    change k • D y + b • g u = k • D y + c • g u at he
    exact Prod.ext (smul_left_injective ℂ nz (add_left_cancel he)) rfl
  obtain ⟨j,nj⟩ : ∃ j, g u j ≠ 0 := by
    by_contra! no
    exact nz (funext no)
  let H : Space m → HChartSpace a := h ∘ projPt
  let s : Space m → E := fun w => (w j / g (H w) j,H w)
  have snd_mem : ∀ᶠ t in 𝓝 p, t.2 ∈ U :=
    continuousAt_snd.preimage_mem_nhds (hg.1.mem_nhds hu)
  have tp : Tendsto projPt (𝓝[cone X] z) (𝓝[X ∩ V] (projPt z)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have c := (projector_diff hz.1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X))
    refine ⟨c,?_⟩
    filter_upwards [self_mem_nhdsWithin,c.eventually (op.eventually_mem xV)] with w hw hv
    exact ⟨hw.2,hv⟩
  have th : Tendsto H (𝓝[cone X] z) (𝓝 u) := by
    have b := (inv _ ⟨hz.2,xV⟩).tendsto.comp tp
    rw [← eu,left u hu] at b
    exact b
  have gj := (continuous_apply j).continuousAt.tendsto.comp
    ((du.hasFDerivAt.continuousAt.tendsto).comp th)
  refine ⟨p,f,J,s,ek.symm,df,inj,?_,?_,?_⟩
  · filter_upwards [fst_ne,snd_mem] with t ht htm
    exact ⟨smul_ne_zero ht (hg.2.2 _ htm).1,(projPt_smul _ ht).symm ▸ (hg.2.2 _ htm).2⟩
  · have lim := ((continuous_apply j).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X) (a := z))).div gj nj
    have ez : z j / g u j = k := by rw [ek,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ nj]
    rw [ez] at lim
    exact lim.prodMk_nhds th
  filter_upwards [self_mem_nhdsWithin, (tendsto_nhdsWithin_iff.mp tp).2, gj.eventually_ne nj]
    with w hw hm hn
  obtain ⟨t,ht,et⟩ := img.symm ▸ (show projPt w ∈ X ∩ V from hm)
  have et' : H w = t := by unfold H; rw [Function.comp_apply,← et,left t ht]
  obtain ⟨b,_,eb⟩ := proportional hw.1 (hg.2.2 t ht).1 et.symm
  change g (H w) j ≠ 0 at hn
  change (w j / g (H w) j) • g (H w) = w
  rw [et'] at hn ⊢
  rw [eb,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hn]
end GoodProjection
end
section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture MvPolynomial
namespace GoodProjection
open ConeDomain
variable {m a : ℕ} {X : Set (HSpace m)}
theorem local_section (sx : CompactCharted m a X) (M : Space m →L[ℂ] Space a)
    {x : Space m} (hx : x ∈ cone X) (regular : Regular (cone X) M x) :
    ∃ g : Space a → Space m, ContinuousAt g (M x) ∧ g (M x) = x ∧
      (∀ᶠ v in 𝓝 (M x), g v ∈ cone X ∧ M (g v) = v) ∧
      (∀ᶠ t in 𝓝 x, t ∈ cone X → g (M t) = t) := by
  obtain ⟨p,f,J,s,rfl,df,inj,near,ts,fs⟩ := lifted_chart sx hx
  let D := M.comp J
  have ider : Function.Injective D := by
    suffices ∀ v, D v = 0 → v = 0 from
      fun u v h => sub_eq_zero.mp (this _ (by rw [map_sub,sub_eq_zero.mpr h]))
    intro v hv
    let A : ℂ → Param a := fun t => p + t • v
    have da : HasDerivAt A v 0 := by
      have h := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).hasFDerivAt.hasDerivAt (x := 0)
      simpa only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul]
        using h.const_add p
    have e : A 0 = p := by simp [A]
    have d := df.hasFDerivAt.comp_hasDerivAt_of_eq 0 da e.symm
    have mem : ∀ᶠ t in 𝓝 0, (f ∘ A) t ∈ cone X :=
      da.continuousAt.eventually (show ∀ᶠ t in 𝓝 (A 0), f t ∈ cone X by rwa [e])
    have r := regular _ _ (congrArg f e) d mem hv
    exact inj (r.trans (map_zero J).symm)
  have dim : Module.finrank ℂ (Param a) = Module.finrank ℂ (Space a) := by
    simp [Param,Space,HChartSpace,Module.finrank_prod,add_comm]
  have sur : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) dim).mp ider
  let E := (LinearEquiv.ofBijective D.toLinearMap ⟨ider,sur⟩).toContinuousLinearEquiv
  have d : HasStrictFDerivAt (M ∘ f) E.toContinuousLinearMap p :=
    M.hasStrictFDerivAt.comp p df
  let r := d.localInverse _ E p
  have e : r (M (f p)) = p := d.localInverse_apply_image
  have tr : Tendsto r (𝓝 (M (f p))) (𝓝 p) := d.localInverse_tendsto
  refine ⟨f ∘ r,?_,congrArg f e,?_,?_⟩
  · exact (show ContinuousAt f (r (M (f p))) by rw [e]; exact df.hasFDerivAt.continuousAt).comp d.localInverse_continuousAt
  · exact (tr.eventually near).and d.eventually_right_inverse
  apply eventually_nhdsWithin_iff.mp
  filter_upwards [ts.eventually d.eventually_left_inverse,fs] with t ht eq
  change r (M (f (s t))) = s t at ht
  rw [eq] at ht
  exact (congrArg f ht).trans eq
theorem generic_section (sx : CompactCharted m a X) (M : Space m →L[ℂ] Space a)
    (dom : ∃ b, M '' cone X ∈ 𝓝 b) :
    ∃ q : RingOf a, q ≠ 0 ∧ ∀ x ∈ cone X, eval (M x) q ≠ 0 →
    ∃ g : Space a → Space m, ContinuousAt g (M x) ∧ g (M x) = x ∧
      (∀ᶠ v in 𝓝 (M x), g v ∈ cone X ∧ M (g v) = v) ∧
      (∀ᶠ t in 𝓝 x, t ∈ cone X → g (M t) = t) := by
  obtain ⟨q,nq,h⟩ := generic_regular sx M dom
  exact ⟨q,nq,fun x hx n => local_section sx M hx (h _ hx n)⟩
end GoodProjection
end
section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture MvPolynomial
namespace GenericFiber
variable {m a : ℕ} {X : Set (HSpace m)}
theorem finite_of_branch (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0)
    (br : ∀ x ∈ fiber X L y, branch X L y x) : (fiber X L y).Finite := by
  obtain ⟨c,hc,b⟩ := coercive sx L ker
  have eq : fiber X L y = closedBall 0 (‖y‖/c) ∩ insert 0 (cone X) ∩ L ⁻¹' {y} := by
    ext x
    constructor
    · rintro ⟨hx,e⟩
      refine ⟨⟨?_,Or.inr hx⟩,e⟩
      rw [mem_closedBall,dist_zero_right,le_div_iff₀ hc,mul_comm,← e]
      exact b x hx
    · rintro ⟨⟨_,h⟩,e⟩
      refine ⟨h.resolve_left ?_,e⟩
      intro he
      subst x
      exact ny ((show L 0 = y from e).symm.trans (map_zero L))
  have compact : IsCompact (fiber X L y) := by
    rw [eq]
    exact ((isCompact_closedBall _ _).inter_right (closed_full sx)).inter_right
      (isClosed_singleton.preimage L.continuous)
  apply compact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨g,_,gx,_,loc⟩ := br x hx
  obtain ⟨W,sub,oW,hW⟩ := _root_.mem_nhds_iff.mp loc
  refine ⟨W,oW,Set.ext fun t => ⟨?_,?_⟩⟩
  · rintro ⟨ht,hc',e⟩
    have h : g (L t) = t := sub ht hc'
    rw [e,gx] at h
    exact h.symm
  · rintro rfl
    exact ⟨hW,hx⟩
theorem generic_branch (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (dom : ∃ b, L '' cone X ∈ 𝓝 b) {U : Set (V m)} {A : R m}
    (nA : ∃ x ∈ cone X, eval x A ≠ 0) (hA : ∀ x ∈ cone X, eval x A ≠ 0 → x ∈ U) :
    ∃ q : R a, q ≠ 0 ∧ ∀ y, eval y q ≠ 0 →
      y ≠ 0 ∧ ∀ x ∈ fiber X L y, x ∈ U ∧ branch X L y x := by
  obtain ⟨r,nr,hr⟩ := avoid sx L A (ConeDomain.cone_density sx nA)
  obtain ⟨s,ns,hs⟩ := GoodProjection.generic_section sx L dom
  refine ⟨r*s*MvPolynomial.X 0,mul_ne_zero (mul_ne_zero nr ns) (X_ne_zero _),?_⟩
  intro y hy
  rw [map_mul,map_mul,eval_X,mul_ne_zero_iff,mul_ne_zero_iff] at hy
  refine ⟨fun e => hy.2 (congrFun e 0),?_⟩
  rintro x ⟨hx,rfl⟩
  exact ⟨hA x hx (hr x hx hy.1.1),hs x hx hy.1.2⟩
end GenericFiber
end
section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture GraphAtlas
namespace GoodProjection
open ConeDomain
variable {m a : ℕ} {X : Set (HSpace m)}
lemma chart_open (sx : CompactCharted m a X) {z : Space m} (hz : z ∈ cone X) :
    ∃ (p : Param a) (f : Param a → Space m) (J : Param a →L[ℂ] Space m) (s : Space m → Param a),
      f p = z ∧ HasStrictFDerivAt f J p ∧ Function.Injective J ∧
      (∀ᶠ t in 𝓝 p, f t ∈ cone X) ∧ (∀ᶠ t in 𝓝 p, ContinuousAt f t) ∧ Tendsto s (𝓝[cone X] z) (𝓝 p) ∧
      ∀ᶠ w in 𝓝[cone X] z, f (s w) = w := by
  obtain ⟨U,V,g,h,hg,op,xV,img,inv,left,imm⟩ := sx.2.2 _ hz.2
  obtain ⟨u,hu,eu⟩ := img.symm ▸ (show projPt z ∈ X ∩ V from ⟨hz.2,xV⟩)
  obtain ⟨k,nk,ek⟩ := proportional hz.1 (hg.2.2 u hu).1 eu.symm
  have nz := (hg.2.2 u hu).1
  have du := strict hg.2.1 (hg.1.mem_nhds hu)
  let D := fderiv ℂ g u
  let E := ℂ × HChartSpace a
  let p : E := (k,u)
  let f : E → Fin (m+1) → ℂ := fun t => t.1 • g t.2
  let J : E →L[ℂ] (Fin (m+1) → ℂ) :=
    k • (D.comp (ContinuousLinearMap.snd ℂ ℂ _)) + (ContinuousLinearMap.fst ℂ ℂ _).smulRight (g u)
  have df : HasStrictFDerivAt f J p := by
    have h := (ContinuousLinearMap.fst ℂ ℂ (HChartSpace a)).hasStrictFDerivAt.smul
      (du.comp p (ContinuousLinearMap.snd ℂ ℂ (HChartSpace a)).hasStrictFDerivAt)
    exact h
  have fst_ne : ∀ᶠ t in 𝓝 p, t.1 ≠ 0 := continuousAt_fst.eventually_ne nk
  have eq : projPt ∘ f =ᶠ[𝓝 p] (projPt ∘ g) ∘ Prod.snd := by
    filter_upwards [fst_ne] with t ht
    exact projPt_smul (g t.2) ht
  have dpf := (projector_diff (show f p ≠ 0 by exact smul_ne_zero nk nz)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)
  have dpg := (projector_diff nz).hasFDerivAt.comp u
    (du.hasFDerivAt.restrictScalars ℝ)
  have e := (dpf.congr_of_eventuallyEq eq.symm).fderiv.symm.trans
    (dpg.comp p (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
  have inj : Function.Injective J := by
    rintro ⟨b,y⟩ ⟨c,z⟩ he
    have same : y = z := by
      apply imm u hu
      rw [show fderiv ℝ (fun t => projPt (g t)) u = _ from dpg.fderiv]
      have h := congrArg (fderiv ℝ projPt (f p)) he
      change (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (b,y) =
        (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (c,z) at h
      rw [e] at h
      exact h
    subst z
    change k • D y + b • g u = k • D y + c • g u at he
    exact Prod.ext (smul_left_injective ℂ nz (add_left_cancel he)) rfl
  obtain ⟨j,nj⟩ : ∃ j, g u j ≠ 0 := by
    by_contra! no
    exact nz (funext no)
  let H : Space m → HChartSpace a := h ∘ projPt
  let s : Space m → E := fun w => (w j / g (H w) j,H w)
  have snd_mem : ∀ᶠ t in 𝓝 p, t.2 ∈ U :=
    continuousAt_snd.preimage_mem_nhds (hg.1.mem_nhds hu)
  have tp : Tendsto projPt (𝓝[cone X] z) (𝓝[X ∩ V] (projPt z)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have c := (projector_diff hz.1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X))
    refine ⟨c,?_⟩
    filter_upwards [self_mem_nhdsWithin,c.eventually (op.eventually_mem xV)] with w hw hv
    exact ⟨hw.2,hv⟩
  have th : Tendsto H (𝓝[cone X] z) (𝓝 u) := by
    have b := (inv _ ⟨hz.2,xV⟩).tendsto.comp tp
    rw [← eu,left u hu] at b
    exact b
  have gj := (continuous_apply j).continuousAt.tendsto.comp
    ((du.hasFDerivAt.continuousAt.tendsto).comp th)
  refine ⟨p,f,J,s,ek.symm,df,inj,?_,?_,?_,?_⟩
  · filter_upwards [fst_ne,snd_mem] with t ht htm
    exact ⟨smul_ne_zero ht (hg.2.2 _ htm).1,(projPt_smul _ ht).symm ▸ (hg.2.2 _ htm).2⟩
  · filter_upwards [snd_mem] with t ht
    exact continuousAt_fst.smul
      ((hg.2.1.differentiableAt (hg.1.mem_nhds ht)).continuousAt.comp continuousAt_snd)
  · have lim := ((continuous_apply j).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X) (a := z))).div gj nj
    have ez : z j / g u j = k := by rw [ek,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ nj]
    rw [ez] at lim
    exact lim.prodMk_nhds th
  filter_upwards [self_mem_nhdsWithin, (tendsto_nhdsWithin_iff.mp tp).2, gj.eventually_ne nj]
    with w hw hm hn
  obtain ⟨t,ht,et⟩ := img.symm ▸ (show projPt w ∈ X ∩ V from hm)
  have et' : H w = t := by unfold H; rw [Function.comp_apply,← et,left t ht]
  obtain ⟨b,_,eb⟩ := proportional hw.1 (hg.2.2 t ht).1 et.symm
  change g (H w) j ≠ 0 at hn
  change (w j / g (H w) j) • g (H w) = w
  rw [et'] at hn ⊢
  rw [eb,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hn]
theorem open_section (sx : CompactCharted m a X) (M : Space m →L[ℂ] Space a)
    {x : Space m} (hx : x ∈ cone X) (regular : Regular (cone X) M x) :
    ∃ g : Space a → Space m, (∀ᶠ y in 𝓝 (M x), ContinuousAt g y) ∧ g (M x) = x ∧
      (∀ᶠ v in 𝓝 (M x), g v ∈ cone X ∧ M (g v) = v) ∧
      (∀ᶠ t in 𝓝 x, t ∈ cone X → g (M t) = t) := by
  obtain ⟨p,f,J,s,rfl,df,inj,near,cf,ts,fs⟩ := chart_open sx hx
  let D := M.comp J
  have ider : Function.Injective D := by
    suffices ∀ v, D v = 0 → v = 0 from
      fun u v h => sub_eq_zero.mp (this _ (by rw [map_sub,sub_eq_zero.mpr h]))
    intro v hv
    let A : ℂ → Param a := fun t => p + t • v
    have da : HasDerivAt A v 0 := by
      have h := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).hasFDerivAt.hasDerivAt (x := 0)
      simpa only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul]
        using h.const_add p
    have e : A 0 = p := by simp [A]
    have d := df.hasFDerivAt.comp_hasDerivAt_of_eq 0 da e.symm
    have mem : ∀ᶠ t in 𝓝 0, (f ∘ A) t ∈ cone X :=
      da.continuousAt.eventually (show ∀ᶠ t in 𝓝 (A 0), f t ∈ cone X by rwa [e])
    have r := regular _ _ (congrArg f e) d mem hv
    exact inj (r.trans (map_zero J).symm)
  have dim : Module.finrank ℂ (Param a) = Module.finrank ℂ (Space a) := by
    simp [Param,Space,HChartSpace,Module.finrank_prod,add_comm]
  have sur : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) dim).mp ider
  let E := (LinearEquiv.ofBijective D.toLinearMap ⟨ider,sur⟩).toContinuousLinearEquiv
  have d : HasStrictFDerivAt (M ∘ f) E.toContinuousLinearMap p :=
    M.hasStrictFDerivAt.comp p df
  let r := d.localInverse _ E p
  have e : r (M (f p)) = p := d.localInverse_apply_image
  have tr : Tendsto r (𝓝 (M (f p))) (𝓝 p) := d.localInverse_tendsto
  refine ⟨f ∘ r,?_,congrArg f e,?_,?_⟩
  · let H := d.toOpenPartialHomeomorph (M ∘ f)
    have mem : H.target ∈ 𝓝 (M (f p)) := H.open_target.mem_nhds d.image_mem_toOpenPartialHomeomorph_target
    filter_upwards [mem,tr.eventually cf] with y hy h
    exact h.comp (H.continuousAt_symm hy)
  · exact (tr.eventually near).and d.eventually_right_inverse
  apply eventually_nhdsWithin_iff.mp
  filter_upwards [ts.eventually d.eventually_left_inverse,fs] with t ht eq
  change r (M (f (s t))) = s t at ht
  rw [eq] at ht
  exact (congrArg f ht).trans eq
theorem nearby_sections (sx : CompactCharted m a X) (M : Space m →L[ℂ] Space a)
    {x : Space m} (hx : x ∈ cone X) (regular : Regular (cone X) M x) :
    ∀ᶠ w in 𝓝 x, w ∈ cone X →
    ∃ g : Space a → Space m, ContinuousAt g (M w) ∧ g (M w) = w ∧
      (∀ᶠ v in 𝓝 (M w), g v ∈ cone X ∧ M (g v) = v) ∧
      (∀ᶠ t in 𝓝 w, t ∈ cone X → g (M t) = t) := by
  obtain ⟨g,cg,_,right,left⟩ := open_section sx M hx regular
  filter_upwards [M.continuous.continuousAt.eventually cg,M.continuous.continuousAt.eventually right.eventually_nhds,
    left,left.eventually_nhds] with w cw rw' lw llw hw
  exact ⟨g,cw,lw hw,rw',llw⟩
end GoodProjection
end
section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GenericFiber
open GoodProjection
variable {m a : ℕ} {X : Set (HSpace m)}
lemma compact_fiber (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0) :
    IsCompact (fiber X L y) := by
  obtain ⟨c,hc,b⟩ := coercive sx L ker
  have eq : fiber X L y = closedBall (0 : V m) (‖y‖/c) ∩ insert 0 (cone X) ∩ {x | L x = y} := by
    ext x
    constructor
    · rintro ⟨hx,rfl⟩
      refine ⟨⟨?_,Or.inr hx⟩,rfl⟩
      rw [mem_closedBall,dist_zero_right,le_div_iff₀ hc,mul_comm]
      exact b _ hx
    rintro ⟨⟨_,hx⟩,e⟩
    rcases hx with h|h
    · exact False.elim (ny (Eq.trans (Eq.symm (show L x = y from e)) (h ▸ map_zero L)))
    exact ⟨h,e⟩
  rw [eq]
  exact ((isCompact_closedBall _ _).inter_right (closed_full sx)).inter_right
    (isClosed_eq L.continuous continuous_const)
theorem finite_branch_fiber (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0)
    (br : ∀ x ∈ fiber X L y, branch X L y x) : (fiber X L y).Finite := by
  apply (compact_fiber sx L ker ny).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨g,_,e,_,inv⟩ := br x hx
  let U := interior {t | t ∈ cone X → g (L t) = t}
  refine ⟨U,isOpen_interior,Set.ext fun w => ⟨?_,?_⟩⟩
  · rintro ⟨hw,hn,he⟩
    have h : g (L w) = w := (interior_subset hw : w ∈ {t | t ∈ cone X → g (L t) = t}) hn
    rw [he,e] at h
    exact h.symm
  rintro rfl
  exact ⟨mem_interior_iff_mem_nhds.mpr inv,hx⟩
theorem near_special (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0)
    (reg : ∀ x ∈ fiber X L y, Regular (cone X) L x)
    {U : Set (V m)} (uop : ∀ x ∈ U, U ∈ 𝓝[cone X] x)
    (all : fiber X L y ⊆ U) :
    ∀ᶠ v in 𝓝 y, v ≠ 0 ∧ (fiber X L v).Finite ∧
      ∀ x ∈ fiber X L v, x ∈ U ∧ branch X L v x := by
  let W := {x | x ∈ cone X → x ∈ U ∧ branch X L (L x) x}
  have hit : ∀ x ∈ cone X, L x = y → x ∈ interior W := by
    intro x hx e
    have r := nearby_sections sx L hx (reg x ⟨hx,e⟩)
    have t : ∀ᶠ w in 𝓝[cone X] x, w ∈ U := uop x (all ⟨hx,e⟩)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [r,eventually_nhdsWithin_iff.mp t] with w hw wu hc
    exact ⟨wu hc,hw hc⟩
  filter_upwards [no_escape sx L ker ny _ isOpen_interior hit,
    continuousAt_id.eventually_ne ny] with v hv nv
  have h : ∀ x ∈ fiber X L v, x ∈ U ∧ branch X L v x := by
    rintro x ⟨hx,rfl⟩
    exact (interior_subset (hv x hx rfl) : x ∈ W) hx
  exact ⟨nv,finite_branch_fiber sx L ker nv (fun x hx => (h _ hx).2),h⟩
end GenericFiber
end
section
namespace GenericFiber
open Set MvPolynomial
private noncomputable def joinRay {d : ℕ} (b v : Fin d → ℂ) :
    MvPolynomial (Fin d) ℂ →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (b i) + Polynomial.X * Polynomial.C (v i))
private lemma eval_joinRay {d : ℕ} (b v : Fin d → ℂ) (p : MvPolynomial (Fin d) ℂ) (t : ℂ) :
    Polynomial.eval t (joinRay b v p) = eval (b + t • v) p := by
  have e : (Polynomial.evalRingHom t).comp (joinRay b v) = eval (b + t • v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [joinRay]
    intro i
    simp [joinRay]
    exact mul_comm _ _
  exact DFunLike.congr_fun e p
theorem connected_big {a : ℕ} {U : Set (Fin (a+1) → ℂ)}
    (q : MvPolynomial (Fin (a+1)) ℂ) (nq : q ≠ 0)
    (sub : ∀ y, MvPolynomial.eval y q ≠ 0 → y ∈ U) : IsPreconnected U := by
  let D := {y : Fin (a+1) → ℂ | eval y q ≠ 0}
  have dens : Dense D := by
    intro x
    rw [mem_closure_iff]
    intro s hs hxs
    obtain ⟨z,hz,hq⟩ := GoodProjection.dominant_nonzero ⟨x,hs.mem_nhds hxs⟩ nq
    exact ⟨z,hz,hq⟩
  suffices IsPreconnected D from this.subset_closure (fun y hy => sub y hy) (fun y _ => dens y)
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let P := joinRay x (y-x) q
  let f := fun t : ℂ => x + t • (y-x)
  have f0 : f 0 = x := by simp [f]
  have f1 : f 1 = y := by simp [f]
  have he (t : ℂ) : P.eval t = eval (f t) q := eval_joinRay _ _ _ _
  have ne : P ≠ 0 := by
    intro e
    apply hx
    have h := he 0
    rwa [f0,e,Polynomial.eval_zero,eq_comm] at h
  let T := {t : ℂ | P.IsRoot t}ᶜ
  have conn : IsPathConnected T :=
    (Polynomial.finite_setOfPred_isRoot ne).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
  have equiv (t) : t ∈ T ↔ f t ∈ D := by
    change P.eval t ≠ 0 ↔ eval (f t) q ≠ 0
    rw [he]
  refine ⟨f '' T, image_subset_iff.mpr (fun t ht => (equiv t).mp ht),
    ⟨0,(equiv 0).mpr (f0.symm ▸ hx),f0⟩,⟨1,(equiv 1).mpr (f1.symm ▸ hy),f1⟩,?_⟩
  exact conn.isConnected.isPreconnected.image f (show Continuous f by unfold f; fun_prop).continuousOn
end GenericFiber
end
section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture MvPolynomial
namespace GenericFiber
def Adapted : Prop :=
  ∀ (m a : ℕ) (X : Set (HSpace m)), CompactCharted m a X →
  ∀ U ⊆ cone X, (∀ x ∈ U, U ∈ 𝓝[cone X] x) →
  (∃ p : R m, (∃ t ∈ cone X, eval t p ≠ 0) ∧
    ∀ x ∈ cone X, eval x p ≠ 0 → x ∈ U) →
  ∀ z ∈ U, ∃ L : V m →L[ℂ] V a, (∀ x ∈ cone X, L x ≠ 0) ∧
    ∀ x ∈ cone X, L x = L z → x ∈ U ∧ GoodProjection.Regular (cone X) L x
def Goal : Prop :=
  ∀ (m a : ℕ) (X : Set (HSpace m)), CompactCharted m a X →
  let T := {z : Fin (m+1) → ℂ | z ≠ 0 ∧ projPt z ∈ X}
  ∀ U ⊆ T, (∀ x ∈ U, U ∈ 𝓝[T] x) →
  (∃ p : MvPolynomial (Fin (m+1)) ℂ, (∃ t ∈ T, MvPolynomial.eval t p ≠ 0) ∧
    ∀ x ∈ T, MvPolynomial.eval x p ≠ 0 → x ∈ U) →
  ∀ z ∈ U, ∃ (M : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+1) → ℂ))
      (θ : (Fin (m+1) → ℂ) →L[ℂ] ℂ) (V : Set (Fin (a+1) → ℂ)) (r : ℕ)
      (g : (Fin (a+1) → ℂ) → Fin r → Fin (m+1) → ℂ),
    IsOpen V ∧ M z ∈ V ∧
    (∃ q : MvPolynomial (Fin (a+1)) ℂ, q ≠ 0 ∧
      ∀ y, MvPolynomial.eval y q ≠ 0 → y ∈ V) ∧
    (∀ y ∈ V, (∀ i, g y i ∈ U ∧ M (g y i) = y) ∧
      (∀ t ∈ T, M t = y → ∃ i, g y i = t)) ∧
    T ⊆ closure {t | t ∈ T ∧ M t ∈ V} ∧
    Function.Injective (fun i => θ (g (M z) i)) ∧
    (∀ y ∈ V, ∃ σ : (Fin (a+1) → ℂ) → Equiv.Perm (Fin r),
      ∀ i, ContinuousAt (fun x => g x (σ x i)) y) ∧
    (∀ A B : MvPolynomial (Fin (m+1)) ℂ,
      (∀ x ∈ T, MvPolynomial.eval x A * MvPolynomial.eval x B = 0) →
      (∀ x ∈ T, MvPolynomial.eval x A = 0) ∨ (∀ x ∈ T, MvPolynomial.eval x B = 0)) ∧
    (∀ A : MvPolynomial (Fin (m+1)) ℂ,
      ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
        MvPolynomial.eval (Fin.cons (MvPolynomial.eval x A) (M x)) P = 0)
theorem complete (adapt : Adapted) : Goal := by
  intro m a X sx T U sub op big z hz
  obtain ⟨L,ker,regular⟩ := adapt m a X sx U sub op big z hz
  have hx : z ∈ cone X := sub hz
  obtain ⟨g,_,_,rg,_⟩ := GoodProjection.local_section sx L hx (regular z hx rfl).2
  have dom : ∃ b, L '' cone X ∈ 𝓝 b := by
    refine ⟨L z,?_⟩
    filter_upwards [rg] with v hv
    exact ⟨g v,hv⟩
  obtain ⟨A,nA,hA⟩ := big
  obtain ⟨q,nq,good⟩ := generic_branch sx L dom nA hA
  let B := {y | y ≠ 0 ∧ ∀ x ∈ fiber X L y, x ∈ U ∧ branch X L y x}
  let S := interior B
  have center : L z ∈ S := by
    apply mem_interior_iff_mem_nhds.mpr
    have h := near_special sx L ker (ker z hx) (fun x h => (regular _ h.1 h.2).2)
      op (fun x h => (regular _ h.1 h.2).1)
    exact h.mono fun v hv => ⟨hv.1,hv.2.2⟩
  have large : ∀ y, eval y q ≠ 0 → y ∈ S := fun y n =>
    mem_interior_iff_mem_nhds.mpr ((q.continuous_eval.continuousAt.eventually_ne n).mono good)
  have spec : ∀ y ∈ S, y ∈ B := fun _ h => interior_subset h
  have br : ∀ y ∈ S, ∀ x ∈ fiber X L y, branch X L y x :=
    fun y h x t => ((spec y h).2 x t).2
  have fin : ∀ y ∈ S, (fiber X L y).Finite := fun y h =>
    finite_of_branch sx L ker (spec y h).1 (br y h)
  obtain ⟨r,f,hf,cf⟩ := globalize sx L ker isOpen_interior (connected_big q nq large)
    center (fun y h => (spec y h).1) fin br
  obtain ⟨θ,sep⟩ := GoodProjection.separates_set (fin _ center)
  have mem : ∀ y ∈ S, ∀ i, f y i ∈ fiber X L y := by
    intro y hy i
    rw [← (hf y hy).2]
    exact mem_range_self i
  refine ⟨L,θ,S,r,f,isOpen_interior,center,⟨q,nq,large⟩,?_,
    GoodProjection.pull_dense sx L dom ⟨q,nq,large⟩,?_,cf,
    ConeDomain.cone_domain sx,ConeFacts.projection_algebraic sx L⟩
  · intro y hy
    refine ⟨fun i => ⟨((spec y hy).2 _ (mem y hy i)).1,(mem y hy i).2⟩,?_⟩
    intro t ht e
    change t ∈ range (f y)
    rw [(hf y hy).2]
    exact ⟨ht,e⟩
  · intro i j e
    exact (hf _ center).1 (sep (mem _ center i) (mem _ center j) e)
end GenericFiber
end
section
open MeasureTheory Set Filter Topology
namespace Transverse
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
theorem singular_null (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (F : E → E) (S : Set E) (diff : ∀ x ∈ S, DifferentiableAt ℂ F x)
    (sing : ∀ x ∈ S, ¬ Function.Surjective (fderiv ℂ F x)) :
    μ (F '' S) = 0 := by
  let J := fun x => (fderiv ℂ F x).restrictScalars ℝ
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (f' := J) (fun x hx => ((diff x hx).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
  intro x hx
  apply (LinearMap.det_eq_zero_iff_ker_ne_bot (f := (J x).toLinearMap)).mpr
  intro e
  apply sing x hx
  exact (LinearMap.injective_iff_surjective (f := (J x).toLinearMap)).mp
    (LinearMap.ker_eq_bot.mp e)
abbrev V (n : ℕ) := Fin (n+1) → ℂ
abbrev Mat (m a : ℕ) := V m →L[ℂ] V a
variable {m a : ℕ}
theorem incident_null (μ : Measure (Mat m a)) [Measure.IsAddHaarMeasure μ]
    (F : Mat m a → Mat m a) (u : Mat m a → V m)
    (S : Set (Mat m a))
    (dF : ∀ x ∈ S, DifferentiableAt ℂ F x)
    (du : ∀ x ∈ S, DifferentiableAt ℂ u x)
    (nz : ∀ x ∈ S, u x ≠ 0)
    (eq : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, F y (u y) = 0)
    (bad : ∀ x ∈ S, ¬ Function.Surjective ((F x).comp (fderiv ℂ u x))) :
    μ (F '' S) = 0 := by
  apply singular_null μ F S dF
  intro x hx sur
  have d := (dF x hx).hasFDerivAt.clm_apply (du x hx).hasFDerivAt
  have e := d.unique ((hasFDerivAt_const (𝕜 := ℂ) (0 : V a) x).congr_of_eventuallyEq (eq x hx))
  obtain ⟨j,nj⟩ : ∃ j, u x j ≠ 0 := by
    by_contra! h
    exact nz x hx (funext h)
  apply bad x hx
  intro v
  let B : Mat m a := (ContinuousLinearMap.proj j).smulRight ((u x j)⁻¹ • (-v))
  obtain ⟨h,hh⟩ := sur B
  refine ⟨h,?_⟩
  have z := DFunLike.congr_fun e h
  change F x (fderiv ℂ u x h) + fderiv ℂ F x h (u x) = 0 at z
  rw [hh,show B (u x) = -v from smul_inv_smul₀ nj _,← sub_eq_add_neg,sub_eq_zero] at z
  exact z
end Transverse
end
section
open Filter MeasureTheory Set Topology MvPolynomial
namespace Transverse
private lemma many_good {d : ℕ} (b v : Fin d → ℂ) (q : MvPolynomial (Fin d) ℂ)
    (good : eval b q ≠ 0) :
    ∀ᵐ t : ℂ, eval (b + t • v) q ≠ 0 := by
  let R := eval₂Hom Polynomial.C (fun i => Polynomial.C (b i) + Polynomial.X * Polynomial.C (v i))
  have he (t : ℂ) : Polynomial.eval t (R q) = eval (b + t • v) q := by
    have e : (Polynomial.evalRingHom t).comp R = eval (b + t • v) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [R]
      intro i
      simp [R]
      exact mul_comm _ _
    exact DFunLike.congr_fun e q
  have nq : R q ≠ 0 := by
    intro h
    exact good (by simpa [h] using (he 0).symm)
  rw [ae_iff]
  exact measure_mono_null (fun t h => (he t).trans (not_not.mp h))
    ((Polynomial.finite_setOfPred_isRoot nq).measure_zero volume)
theorem column_null {m a : ℕ} (μ : Measure (Mat m a)) [Measure.IsAddHaarMeasure μ]
    (j : Fin (m+1)) (q : MvPolynomial (Fin (a+1)) ℂ) (nq : q ≠ 0) :
    μ {M : Mat m a | MvPolynomial.eval (M (Pi.single j 1)) q = 0} = 0 := by
  let e : V m := Pi.single j 1
  obtain ⟨b, hb⟩ : ∃ b, eval b q ≠ 0 := by
    by_contra! h
    exact nq (MvPolynomial.funext fun x => (h x).trans (map_zero _).symm)
  let B : Mat m a := (ContinuousLinearMap.proj j).smulRight b
  have eb : B e = b := by simp only [B,e,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply,Pi.single_eq_same,one_smul]
  let P := fun (M : Mat m a) (t : ℂ) => eval (b + t • M e) q ≠ 0
  have cp : Continuous (fun x : Mat m a × ℂ => b + x.2 • x.1 e) :=
    continuous_const.add (continuous_snd.smul (continuous_fst.clm_apply continuous_const))
  have ms : MeasurableSet {x : Mat m a × ℂ | P x.1 x.2} :=
    (isOpen_ne.preimage (q.continuous_eval.comp cp)).measurableSet
  have tgood : ∀ᵐ t : ℂ, ∀ᵐ M ∂μ, P M t :=
    (Measure.ae_ae_comm (p := P) ms).mp (Eventually.of_forall fun M => many_good b (M e) q hb)
  have tn : ∀ᵐ t : ℂ, t ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    exact measure_singleton 0
  obtain ⟨t, ht, nt⟩ := (tgood.and tn).exists
  let F := fun M : Mat m a => B + t • M
  have df : Differentiable ℝ F :=
    (differentiable_const B).add (differentiable_id.const_smul t)
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
    df.differentiableOn (ae_iff.mp ht))
  intro M hM
  let A := t⁻¹ • (M - B)
  have h : F A = M := by simp only [F,A,smul_inv_smul₀ nt,add_sub_cancel]
  refine ⟨A,?_,h⟩
  intro n
  apply n
  change eval (M e) q = 0 at hM
  rwa [← h,show F A e = b + t • A e by change B e + t • A e = _; rw [eb]] at hM
end Transverse
open OMA.S_wp_hodge_conjecture
namespace Transverse
variable {m a : ℕ}
lemma radial_aux {x : V m} {M : Mat m a} {X : Set (HSpace m)}
    (hx : x ∈ ConeDomain.cone X) (reg : GoodProjection.Regular (ConeDomain.cone X) M x) :
    M x ≠ 0 := by
  intro zero
  apply hx.1
  apply reg (fun t => (1 + t) • x) x (by simp) _ _ zero
  · simpa using ((hasDerivAt_id' (𝕜 := ℂ) 0).const_add 1).smul_const x
  · have nz : ∀ᶠ t : ℂ in 𝓝 0, 1 + t ≠ 0 :=
      (continuous_const.add continuous_id).continuousAt.eventually_ne (by simp)
    filter_upwards [nz] with t ht
    exact ⟨smul_ne_zero ht hx.1,(GraphAtlas.projPt_smul x ht).symm ▸ hx.2⟩
theorem patch {A : Set (V m)} (μ : Measure (Mat m a))
    (Bad : V m → Set (Mat m a))
    (h : ∀ x ∈ A, ∃ s ∈ 𝓝[A] x, μ (⋃ y ∈ s, Bad y) = 0) :
    μ (⋃ y ∈ A, Bad y) = 0 := by
  choose! s loc nul using h
  obtain ⟨t, sub, cnt, cov⟩ := TopologicalSpace.countable_cover_nhdsWithin loc
  have aux : μ (⋃ x ∈ t, ⋃ y ∈ s x, Bad y) = 0 :=
    (measure_biUnion_null_iff cnt).mpr fun x hx => nul x (sub hx)
  apply measure_mono_null _ aux
  intro M hM
  obtain ⟨y,hy,hmy⟩ := mem_iUnion₂.mp hM
  obtain ⟨x,hx,hyx⟩ := mem_iUnion₂.mp (cov hy)
  exact mem_iUnion₂.mpr ⟨x,hx,mem_iUnion₂.mpr ⟨y,hyx,hmy⟩⟩
end Transverse
end
section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_hodge_conjecture
open GoodProjection ConeDomain
namespace Transverse
variable {m a : ℕ} {X : Set (HSpace m)}
lemma strict_diff {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {x : E} {J : E →L[ℂ] F}
    (hf : HasStrictFDerivAt f J x) (diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) :
    Tendsto (fderiv ℂ f) (𝓝 x) (𝓝 J) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have d := hf.sub J.hasStrictFDerivAt
  rw [sub_self] at d
  let b : NNReal := ⟨ε/2,(half_pos he).le⟩
  have hb : ‖(0 : E →L[ℂ] F)‖₊ < b := by rw [nnnorm_zero]; exact half_pos he
  obtain ⟨S,hS,L⟩ := d.exists_lipschitzOnWith_of_nnnorm_lt b hb
  have loc : ∀ᶠ y in 𝓝 x, S ∈ 𝓝 y := (show ∀ᶠ y in 𝓝 x, y ∈ S from hS).eventually_nhds
  filter_upwards [diff,loc] with y dy sy
  have bound := (dy.hasFDerivAt.sub J.hasFDerivAt).le_of_lipschitzOn sy L
  rw [dist_eq_norm_sub]
  exact bound.trans_lt (half_lt_self he)
lemma choose_linear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (J : E →L[ℂ] F) (inj : Function.Injective J) :
    ∃ L : F →L[ℂ] E, ∀ y, L (J y) = y := by
  obtain ⟨g,h⟩ := J.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  exact ⟨g.toContinuousLinearMap,fun y => LinearMap.congr_fun h y⟩
lemma inv_near {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {f : E → F} {x : E} {J : E ≃L[ℂ] F}
    (hf : HasStrictFDerivAt f J.toContinuousLinearMap x)
    (diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) :
    ∀ᶠ v in 𝓝 (f x), DifferentiableAt ℂ (hf.localInverse _ J x) v := by
  have hit : ∀ᶠ y in 𝓝 x, Function.Injective (fderiv ℂ f y) :=
    (strict_diff hf diff).eventually (ContinuousLinearMap.isOpen_injective.mem_nhds
      (show Function.Injective J.toContinuousLinearMap from J.injective))
  let g := hf.localInverse _ J x
  have l : ∀ᶠ y in 𝓝 x, g (f y) = y := hf.eventually_left_inverse
  rw [← hf.map_nhds_eq_of_equiv,Filter.eventually_map]
  filter_upwards [hit,diff.eventually_nhds,l.eventually_nhds] with y inj dy ly
  have sur : Function.Surjective (fderiv ℂ f y) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (fderiv ℂ f y).toLinearMap)
      J.toLinearEquiv.finrank_eq).mp inj
  let K := (LinearEquiv.ofBijective (fderiv ℂ f y).toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  have df : HasStrictFDerivAt f K.toContinuousLinearMap y :=
    strict (U := {t | DifferentiableAt ℂ f t}) (fun _ h => h.differentiableWithinAt) dy
  exact (df.to_local_left_inverse ly).hasFDerivAt.differentiableAt
end Transverse
end
section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_hodge_conjecture
open GoodProjection ConeDomain GraphAtlas
namespace Transverse
variable {m a : ℕ} {X : Set (HSpace m)}
lemma hol_lift (sx : CompactCharted m a X) {z : Space m} (hz : z ∈ cone X) :
    ∃ (p : GoodProjection.Param a) (f : GoodProjection.Param a → Space m) (J : GoodProjection.Param a →L[ℂ] Space m) (s : Space m → GoodProjection.Param a),
      f p = z ∧ HasStrictFDerivAt f J p ∧ Function.Injective J ∧
      (∀ᶠ t in 𝓝 p, f t ∈ cone X) ∧ (∀ᶠ t in 𝓝 p, DifferentiableAt ℂ f t) ∧ Tendsto s (𝓝[cone X] z) (𝓝 p) ∧
      ∀ᶠ w in 𝓝[cone X] z, f (s w) = w := by
  obtain ⟨U,V,g,h,hg,op,xV,img,inv,left,imm⟩ := sx.2.2 _ hz.2
  obtain ⟨u,hu,eu⟩ := img.symm ▸ (show projPt z ∈ X ∩ V from ⟨hz.2,xV⟩)
  obtain ⟨k,nk,ek⟩ := proportional hz.1 (hg.2.2 u hu).1 eu.symm
  have nz := (hg.2.2 u hu).1
  have du := strict hg.2.1 (hg.1.mem_nhds hu)
  let D := fderiv ℂ g u
  let E := ℂ × HChartSpace a
  let p : E := (k,u)
  let f : E → Fin (m+1) → ℂ := fun t => t.1 • g t.2
  let J : E →L[ℂ] (Fin (m+1) → ℂ) :=
    k • (D.comp (ContinuousLinearMap.snd ℂ ℂ _)) + (ContinuousLinearMap.fst ℂ ℂ _).smulRight (g u)
  have df : HasStrictFDerivAt f J p := by
    have h := (ContinuousLinearMap.fst ℂ ℂ (HChartSpace a)).hasStrictFDerivAt.smul
      (du.comp p (ContinuousLinearMap.snd ℂ ℂ (HChartSpace a)).hasStrictFDerivAt)
    exact h
  have fst_ne : ∀ᶠ t in 𝓝 p, t.1 ≠ 0 := continuousAt_fst.eventually_ne nk
  have eq : projPt ∘ f =ᶠ[𝓝 p] (projPt ∘ g) ∘ Prod.snd := by
    filter_upwards [fst_ne] with t ht
    exact projPt_smul (g t.2) ht
  have dpf := (projector_diff (show f p ≠ 0 by exact smul_ne_zero nk nz)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)
  have dpg := (projector_diff nz).hasFDerivAt.comp u
    (du.hasFDerivAt.restrictScalars ℝ)
  have e := (dpf.congr_of_eventuallyEq eq.symm).fderiv.symm.trans
    (dpg.comp p (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
  have inj : Function.Injective J := by
    rintro ⟨b,y⟩ ⟨c,z⟩ he
    have same : y = z := by
      apply imm u hu
      rw [show fderiv ℝ (fun t => projPt (g t)) u = _ from dpg.fderiv]
      have h := congrArg (fderiv ℝ projPt (f p)) he
      change (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (b,y) =
        (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (c,z) at h
      rw [e] at h
      exact h
    subst z
    change k • D y + b • g u = k • D y + c • g u at he
    exact Prod.ext (smul_left_injective ℂ nz (add_left_cancel he)) rfl
  obtain ⟨j,nj⟩ : ∃ j, g u j ≠ 0 := by
    by_contra! no
    exact nz (funext no)
  let H : Space m → HChartSpace a := h ∘ projPt
  let s : Space m → E := fun w => (w j / g (H w) j,H w)
  have snd_mem : ∀ᶠ t in 𝓝 p, t.2 ∈ U :=
    continuousAt_snd.preimage_mem_nhds (hg.1.mem_nhds hu)
  have tp : Tendsto projPt (𝓝[cone X] z) (𝓝[X ∩ V] (projPt z)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have c := (projector_diff hz.1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X))
    refine ⟨c,?_⟩
    filter_upwards [self_mem_nhdsWithin,c.eventually (op.eventually_mem xV)] with w hw hv
    exact ⟨hw.2,hv⟩
  have th : Tendsto H (𝓝[cone X] z) (𝓝 u) := by
    have b := (inv _ ⟨hz.2,xV⟩).tendsto.comp tp
    rw [← eu,left u hu] at b
    exact b
  have gj := (continuous_apply j).continuousAt.tendsto.comp
    ((du.hasFDerivAt.continuousAt.tendsto).comp th)
  refine ⟨p,f,J,s,ek.symm,df,inj,?_,?_,?_,?_⟩
  · filter_upwards [fst_ne,snd_mem] with t ht htm
    exact ⟨smul_ne_zero ht (hg.2.2 _ htm).1,(projPt_smul _ ht).symm ▸ (hg.2.2 _ htm).2⟩
  · filter_upwards [snd_mem] with t ht
    exact differentiableAt_fst.smul
      ((hg.2.1.differentiableAt (hg.1.mem_nhds ht)).comp t differentiableAt_snd)
  · have lim := ((continuous_apply j).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X) (a := z))).div gj nj
    have ez : z j / g u j = k := by rw [ek,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ nj]
    rw [ez] at lim
    exact lim.prodMk_nhds th
  filter_upwards [self_mem_nhdsWithin, (tendsto_nhdsWithin_iff.mp tp).2, gj.eventually_ne nj]
    with w hw hm hn
  obtain ⟨t,ht,et⟩ := img.symm ▸ (show projPt w ∈ X ∩ V from hm)
  have et' : H w = t := by unfold H; rw [Function.comp_apply,← et,left t ht]
  obtain ⟨b,_,eb⟩ := proportional hw.1 (hg.2.2 t ht).1 et.symm
  change g (H w) j ≠ 0 at hn
  change (w j / g (H w) j) • g (H w) = w
  rw [et'] at hn ⊢
  rw [eb,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hn]
lemma projected (sx : CompactCharted m a X) {x : V m} (hx : x ∈ cone X) :
    ∃ (L : Mat m a) (f : V a → V m),
      (∀ᶠ y in 𝓝 (L x), DifferentiableAt ℂ f y ∧ L (f y) = y) ∧
      ∀ᶠ t in 𝓝[cone X] x, f (L t) = t := by
  obtain ⟨u,g,J,s,rfl,dg,inj,_,near,ts,gs⟩ := hol_lift sx hx
  obtain ⟨P,l⟩ := choose_linear J inj
  have dim : Module.finrank ℂ (GoodProjection.Param a) = Module.finrank ℂ (V a) := by
    simp [GoodProjection.Param,V,HChartSpace,Module.finrank_prod,add_comm]
  obtain ⟨E⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq dim
  let L := E.toContinuousLinearMap.comp P
  have iden : L.comp J = E.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext; intro z
    exact congrArg E (l z)
  have df := L.hasStrictFDerivAt.comp u dg
  rw [iden] at df
  let r := df.localInverse _ E u
  have dn : ∀ᶠ y in 𝓝 u, DifferentiableAt ℂ (L ∘ g) y :=
    near.mono fun y hy => L.differentiableAt.comp y hy
  refine ⟨L,g ∘ r,?_,?_⟩
  · filter_upwards [inv_near df dn,df.localInverse_tendsto.eventually near,df.eventually_right_inverse]
      with y dy dg' hy
    exact ⟨dg'.comp y dy,hy⟩
  filter_upwards [gs, ts.eventually df.eventually_left_inverse] with t ht e
  change r (L (g (s t))) = s t at e
  rw [ht] at e
  exact (congrArg g e).trans ht
end Transverse
end
section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_hodge_conjecture
open GoodProjection ConeDomain
namespace Transverse
variable {m a : ℕ} {X : Set (HSpace m)}
lemma regular_of_injective {L M : Mat m a} {f : V a → V m} {x : V m}
    (diff : DifferentiableAt ℂ f (L x)) (inv : ∀ᶠ t in 𝓝[cone X] x, f (L t) = t)
    (inj : Function.Injective (M.comp (fderiv ℂ f (L x)))) : Regular (cone X) M x := by
  intro u v e d mem kill
  subst x
  have tend := tendsto_nhdsWithin_iff.mpr ⟨d.continuousAt.tendsto,mem⟩
  have eq : f ∘ L ∘ u =ᶠ[𝓝 0] u := tend.eventually inv
  have t : fderiv ℂ f (L (u 0)) (L v) = v :=
    ((diff.hasFDerivAt.comp_hasDerivAt 0 (L.hasFDerivAt.comp_hasDerivAt 0 d)).congr_of_eventuallyEq
      eq.symm).unique d
  have z : L v = 0 := by
    apply inj
    rw [map_zero,ContinuousLinearMap.comp_apply,t,kill]
  rw [z,map_zero] at t
  exact t.symm
lemma exists_regular (sx : CompactCharted m a X) {x : V m} (hx : x ∈ cone X) :
    ∃ L : Mat m a, ∀ᶠ M in 𝓝 L, Regular (cone X) M x := by
  obtain ⟨L,f,near,inv⟩ := projected sx hx
  obtain ⟨diff,_⟩ := near.self_of_nhds
  let D := fderiv ℂ f (L x)
  have e : L.comp D = ContinuousLinearMap.id ℂ (V a) := by
    have eq : (L ∘ f) =ᶠ[𝓝 (L x)] id := near.mono fun _ h => h.2
    exact ((L.hasFDerivAt.comp (L x) diff.hasFDerivAt).congr_of_eventuallyEq eq.symm).unique
      (hasFDerivAt_id _)
  have stay : ∀ᶠ M in 𝓝 L, Function.Injective (M.comp D) := by
    have c : Continuous (fun M : Mat m a => M.comp D) :=
      ((ContinuousLinearMap.compL ℂ (V a) (V m) (V a)).continuous).clm_apply continuous_const
    have o : IsOpen {M : Mat m a | Function.Injective (M.comp D)} :=
      ContinuousLinearMap.isOpen_injective.preimage c
    exact o.mem_nhds (show Function.Injective (L.comp D) by rw [e]; exact Function.injective_id)
  exact ⟨L,stay.mono fun M h => regular_of_injective diff inv h⟩
end Transverse
end
section
open MeasureTheory Set Filter Topology
namespace Transverse
variable {m a : ℕ}
noncomputable section
def col (j : Fin (m+1)) : Mat m a →L[ℂ] V a :=
  ContinuousLinearMap.apply ℂ (V a) (Pi.single j 1)
def ray (j : Fin (m+1)) : V a →L[ℂ] Mat m a :=
  ContinuousLinearMap.smulRightL ℂ (V m) (V a) (ContinuousLinearMap.proj j)
lemma ray_apply (j : Fin (m+1)) (v : V a) (x : V m) : ray j v x = x j • v := rfl
lemma col_ray (j : Fin (m+1)) (v : V a) : col j (ray j v) = v := by
  change ray j v (Pi.single j 1) = v
  rw [ray_apply,Pi.single_eq_same,one_smul]
def sweep (j : Fin (m+1)) (u : Mat m a → V m) (S : Mat m a) : Mat m a :=
  S - ray j ((u S j)⁻¹ • S (u S))
lemma sweep_eq (j : Fin (m+1)) (u : Mat m a → V m) (S : Mat m a) (ne : u S j ≠ 0) :
    sweep j u S (u S) = 0 := by
  unfold sweep
  change S (u S) - ray j ((u S j)⁻¹ • S (u S)) (u S) = 0
  rw [ray_apply,smul_inv_smul₀ ne,sub_self]
lemma sweep_diff (j : Fin (m+1)) (u : Mat m a → V m) (S : Mat m a) (ne : u S j ≠ 0)
    (du : DifferentiableAt ℂ u S) : DifferentiableAt ℂ (sweep j u) S := by
  have c : DifferentiableAt ℂ (fun T => u T j) S :=
    ((ContinuousLinearMap.proj j : V m →L[ℂ] ℂ).differentiableAt.comp S du)
  exact differentiableAt_id.sub ((ray (a:=a) j).differentiableAt.comp S
    ((c.inv ne).smul (differentiableAt_id.clm_apply du)))
lemma sweep_hit (j : Fin (m+1)) (φ : V a → V m) (M : Mat m a) (w : V a)
    (ne : φ w j ≠ 0) (kill : M (φ w) = 0) :
    ∃ S : Mat m a, col j S = w ∧ sweep j (φ ∘ col j) S = M := by
  let v := w - col j M
  let S := M + ray j v
  have e : col j S = w := by unfold S v; rw [map_add,col_ray,add_sub_cancel]
  refine ⟨S,e,?_⟩
  unfold sweep
  rw [Function.comp_apply,e]
  change M + ray j v - ray j ((φ w j)⁻¹ • (M (φ w) + ray j v (φ w))) = M
  rw [kill,zero_add,ray_apply,inv_smul_smul₀ ne,add_sub_cancel_right]
end
end Transverse
end
section
open MeasureTheory Set Filter Topology MvPolynomial
namespace Transverse
variable {m a : ℕ}
theorem swept_null (μ : Measure (Mat m a)) [Measure.IsAddHaarMeasure μ]
    (j : Fin (m+1)) (u : Mat m a → V m)
    (q : MvPolynomial (Fin (a+1)) ℂ) (nq : q ≠ 0) :
    μ (sweep j u '' {S | u S j ≠ 0 ∧ DifferentiableAt ℂ u S ∧
      (eval (col j S) q = 0 ∨ ¬ Function.Surjective ((sweep j u S).comp (fderiv ℂ u S)))}) = 0 := by
  let F := sweep j u
  let D := {S | u S j ≠ 0 ∧ DifferentiableAt ℂ u S}
  let A := {S ∈ D | eval (col j S) q = 0}
  let B := {S ∈ D | ¬ Function.Surjective ((F S).comp (fderiv ℂ u S))}
  have nA : μ (F '' A) = 0 := by
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
    · exact fun S hS => ((sweep_diff j u S hS.1.1 hS.1.2).restrictScalars ℝ).differentiableWithinAt
    · exact measure_mono_null (fun _ h => h.2) (column_null μ j q nq)
  have nB : μ (F '' B) = 0 := by
    refine incident_null μ F u B (fun S h => sweep_diff j u S h.1.1 h.1.2)
      (fun _ h => h.1.2) ?_ ?_ (fun _ h => h.2)
    · intro S h e
      exact h.1.1 (congrFun e j)
    · intro S h
      have c : ContinuousAt (fun T => u T j) S :=
        (continuous_apply j).continuousAt.comp h.1.2.continuousAt
      exact (c.eventually_ne h.1.1).mono fun T ht => sweep_eq j u T ht
  apply measure_mono_null _ (measure_union_null nA nB)
  rintro _ ⟨S,⟨ns,ds,h⟩,rfl⟩
  rcases h with h|h
  · exact Or.inl ⟨S,⟨⟨ns,ds⟩,h⟩,rfl⟩
  · exact Or.inr ⟨S,⟨⟨ns,ds⟩,h⟩,rfl⟩
end Transverse
end
section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_hodge_conjecture MvPolynomial
open GoodProjection ConeDomain
namespace Transverse
variable {m a : ℕ} {X : Set (HSpace m)}
lemma singular_of_not_regular {t z : V m} {L M : Mat m a} {f : V a → V m}
    (d : DifferentiableAt ℂ f (L t)) (inv : ∀ᶠ y in 𝓝[cone X] t, f (L y) = y)
    {j : Fin (m+1)} {S : Mat m a} (cs : col j S = L t)
    (bad : ¬ Regular (cone X) M t) :
    ¬ Function.Surjective (M.comp (fderiv ℂ ((fun w => f w - z) ∘ col j) S)) := by
  intro sur
  apply bad
  apply regular_of_injective d inv
  apply (LinearMap.injective_iff_surjective (f := (M.comp (fderiv ℂ f (L t))).toLinearMap)).mpr
  intro v
  obtain ⟨h,e⟩ := sur v
  refine ⟨col j h,?_⟩
  have df : HasFDerivAt (fun w => f w - z) (fderiv ℂ f (L t)) (col j S) := by
    rw [cs]
    exact d.hasFDerivAt.sub_const z
  have eq := (df.comp S (col j).hasFDerivAt).fderiv
  rw [eq] at e
  exact e
def bad (X : Set (HSpace m)) (U : Set (V m)) (z t : V m) : Set (Mat m a) :=
  {M | M (t-z) = 0 ∧ ¬ (t ∈ U ∧ Regular (cone X) M t)}
theorem bad_null (sx : CompactCharted m a X) (μ : Measure (Mat m a)) [Measure.IsAddHaarMeasure μ]
    {U : Set (V m)} {p : MvPolynomial (Fin (m+1)) ℂ}
    (np : ∃ t ∈ cone X, eval t p ≠ 0) (sub : ∀ t ∈ cone X, eval t p ≠ 0 → t ∈ U)
    (z : V m) : μ (⋃ t ∈ cone X \ {z}, bad X U z t) = 0 := by
  apply patch μ
  rintro x ⟨hx,nx⟩
  obtain ⟨j,nj⟩ : ∃ j, (x-z) j ≠ 0 := by
    by_contra! e
    exact nx (sub_eq_zero.mp (funext e))
  obtain ⟨L,f,df,inv⟩ := projected sx hx
  obtain ⟨q,nq,avoid⟩ := GenericFiber.avoid sx L p (cone_density sx np)
  let φ := fun w => f w - z
  let u : Mat m a → V m := φ ∘ col j
  let W := {t | t ∈ cone X ∧ (t-z) j ≠ 0 ∧ f (L t) = t ∧
    DifferentiableAt ℂ f (L t) ∧ ∀ᶠ y in 𝓝[cone X] t, f (L y) = y}
  have w : W ∈ 𝓝[cone X] x := by
    have c : Continuous (fun t : V m => (t-z) j) :=
      (continuous_apply j).comp (continuous_id.sub continuous_const)
    have left : ∀ᶠ y in 𝓝 x, y ∈ cone X → f (L y) = y := eventually_nhdsWithin_iff.mp inv
    filter_upwards [self_mem_nhdsWithin, inv, (c.continuousAt.eventually_ne nj).filter_mono
      nhdsWithin_le_nhds, (L.continuous.continuousAt.eventually df).filter_mono nhdsWithin_le_nhds,
      left.eventually_nhds.filter_mono nhdsWithin_le_nhds] with t h e ne d l
    exact ⟨h,ne,e,d.1,eventually_nhdsWithin_iff.mpr l⟩
  refine ⟨W,nhdsWithin_mono x sdiff_subset w,?_⟩
  apply measure_mono_null _ (swept_null μ j u q nq)
  intro M hm
  obtain ⟨t,⟨ht,ne,ft,dt,lt⟩,kill,b⟩ := mem_iUnion₂.mp hm
  have et : φ (L t) = t - z := by unfold φ; rw [ft]
  obtain ⟨S,cs,eq⟩ := sweep_hit j φ M (L t) (by rw [et]; exact ne) (by rw [et]; exact kill)
  have du : DifferentiableAt ℂ u S := by
    have d : DifferentiableAt ℂ φ (col j S) := by rw [cs]; exact dt.sub_const z
    exact d.comp S (col j).differentiableAt
  refine ⟨S,⟨?_,du,?_⟩,eq⟩
  · unfold u; rw [Function.comp_apply,cs,et]; exact ne
  · by_cases h : eval (col j S) q = 0
    · exact Or.inl h
    right
    change sweep j u S = M at eq
    rw [eq]
    apply singular_of_not_regular dt lt cs
    intro r
    rw [cs] at h
    exact b ⟨sub _ ht (avoid _ ht h),r⟩
end Transverse
end
section
open MeasureTheory Set Filter Topology OMA.S_wp_hodge_conjecture
open GoodProjection ConeDomain
namespace Transverse
variable {m a : ℕ} {X : Set (HSpace m)}
theorem adapted : GenericFiber.Adapted := by
  intro m a X sx U sub _ big z uz
  obtain ⟨p,np,hp⟩ := big
  have hz : z ∈ cone X := sub uz
  let μ : Measure (Mat m a) := Measure.addHaar
  obtain ⟨L,stay⟩ := exists_regular sx hz
  let B := fun c : V m => ⋃ t ∈ cone X \ {c}, (bad X U c t : Set (Mat m a))
  have none : μ (B 0 ∪ B z) = 0 := measure_union_null (bad_null sx μ np hp 0) (bad_null sx μ np hp z)
  obtain ⟨M,reg,out⟩ : ∃ M : Mat m a, Regular (cone X) M z ∧ M ∉ B 0 ∪ B z := by
    by_contra! h
    have small := measure_mono_null (show {M : Mat m a | Regular (cone X) M z} ⊆ B 0 ∪ B z
      from fun M hM => h M hM) none
    exact (Measure.measure_pos_of_mem_nhds μ (show {M : Mat m a | Regular (cone X) M z} ∈ 𝓝 L from stay)).ne' small
  refine ⟨M,?_,?_⟩
  · intro t ht kill
    apply out
    left
    apply mem_iUnion₂.mpr
    refine ⟨t,⟨ht,ht.1⟩,?_,fun h => radial_aux ht h.2 kill⟩
    rwa [sub_zero]
  · intro t ht eq
    by_cases e : t = z
    · subst t
      exact ⟨uz,reg⟩
    by_contra no
    apply out
    right
    exact mem_iUnion₂.mpr ⟨t,⟨ht,e⟩,by rw [map_sub,eq,sub_self],no⟩
theorem projection : GenericFiber.Goal := GenericFiber.complete adapted
end Transverse
end
theorem holomorphic_maps_are_regular : ProjectiveRegularity :=
  ProjectiveGraph.main
    (ScalarDescent.main
      (FiniteDescent.main scalarRegularity (Transverse.projection) algebraicValues sheetInterpolation)
      sourceProjection divisorBoundary genericChart)
    chartCover samplingBound coneDependence
section
open Filter Topology Set OMA.S_wp_hodge_conjecture
open scoped ContDiff
namespace ProjectiveLift
variable {n d a b m : ℕ} {X : Set (HSpace m)} {Y : Set (HSpace n)}
  {F : C(HSpace m,HSpace n)}
open GraphAtlas
lemma complex_deriv {f : HChartSpace d → Fin (n+1) → ℂ} {x : HChartSpace d}
    (df : DifferentiableAt ℝ f x)
    (lin : ∀ (v : HChartSpace d) (z : ℂ), fderiv ℝ f x (z • v) = z • fderiv ℝ f x v) :
    DifferentiableAt ℂ f x := by
  let L : HChartSpace d →L[ℂ] (Fin (n+1) → ℂ) :=
    { toFun := fderiv ℝ f x
      map_add' := map_add _
      map_smul' := fun z v => lin v z
      cont := (fderiv ℝ f x).continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ df.hasFDerivAt
    (show L.restrictScalars ℝ = fderiv ℝ f x from rfl)).differentiableAt
lemma chart_linear {k : Fin (n+1)} {g : HChartSpace d → Fin (n+1) → ℂ}
    {x : HChartSpace d} (hg : DifferentiableAt ℂ g x) (hk : g x k ≠ 0)
    (w : HChartSpace d) (z : ℂ) :
    fderiv ℝ (coord k) (projPt (g x)) (fderiv ℝ (projPt ∘ g) x (z • w)) =
      z • fderiv ℝ (coord k) (projPt (g x)) (fderiv ℝ (projPt ∘ g) x w) := by
  have nz : g x ≠ 0 := fun e => hk (congrFun e k)
  have dc := chart_coord hg hk
  have dp := chart_proj hg nz
  have e := (coord_diff (diagonal hk)).hasFDerivAt.comp x dp.hasFDerivAt
  have h := e.fderiv
  rw [dc.fderiv_restrictScalars ℝ] at h
  change (fderiv ℝ (coord k) (projPt (g x)) ∘L fderiv ℝ (projPt ∘ g) x) (z • w) =
    z • (fderiv ℝ (coord k) (projPt (g x)) ∘L fderiv ℝ (projPt ∘ g) x) w
  rw [← h]
  exact map_smul (fderiv ℂ (coord k ∘ (projPt ∘ g)) x) z w
lemma local_lift {g : HChartSpace a → Fin (m+1) → ℂ} {x : HChartSpace a}
    {W : Set (HChartSpace a)} (hg : HolLiftInto X W g) (hx : x ∈ W)
    (alg : ProjAlg n Y) (into : MapsTo F X Y) (df : Differentiable ℝ F)
    {D : Set (HChartSpace b)} {p : HChartSpace b → Fin (n+1) → ℂ} {u : HChartSpace b}
    (hp : HolLiftInto Y D p) (hu : u ∈ D) (eq : F (projPt (g x)) = projPt (p u))
    (tan : ∀ v : HChartSpace a, ∃ w : HChartSpace b, ∀ z : ℂ,
      fderiv ℝ F (projPt (g x)) (fderiv ℝ (projPt ∘ g) x (z • v)) =
        fderiv ℝ (projPt ∘ p) u (z • w)) :
    ∃ f : HChartSpace a → Fin (n+1) → ℂ, DifferentiableAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ projPt (f y) = F (projPt (g y)) := by
  obtain ⟨k,hk⟩ : ∃ k, p u k ≠ 0 := by
    by_contra! he
    exact (hp.2.2 u hu).1 (funext he)
  let A := F ∘ (projPt ∘ g)
  have he : A x = projPt (p u) := eq
  have nz : A x (k,k) ≠ 0 := he.symm ▸ diagonal hk
  have dg := chart_proj (hg.2.1.differentiableAt (hg.1.mem_nhds hx)) (hg.2.2 x hx).1
  have dp := hp.2.1.differentiableAt (hp.1.mem_nhds hu)
  have da : DifferentiableAt ℝ A x := (df _).comp x dg
  refine ⟨coord k ∘ A,complex_deriv ((coord_diff nz).comp x da) ?_,?_⟩
  · intro v z
    obtain ⟨w,hw⟩ := tan v
    have h0 := hw 1
    simp only [one_smul] at h0
    rw [fderiv_comp x (coord_diff nz) da,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,he]
    dsimp only [A]
    rw [fderiv_comp x (df _) dg,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
        Function.comp_apply,hw z,h0]
    exact chart_linear dp hk w z
  · obtain ⟨_,_,describe⟩ := alg
    have cont : ContinuousAt (fun y => A y (k,k)) x :=
      (continuous_apply (k,k)).continuousAt.comp da.continuousAt
    filter_upwards [cont.eventually_ne nz,hg.1.mem_nhds hx] with y hy hyW
    obtain ⟨z,hz,ez,_⟩ := (describe (A y)).mp (into (hg.2.2 y hyW).2)
    change coord k (A y) ≠ 0 ∧ projPt (coord k (A y)) = A y
    rw [← ez] at hy ⊢
    have h := nonzero_at hy
    exact ⟨by rw [normalize h];exact smul_ne_zero (inv_ne_zero h) hz,normalize_point h⟩
end ProjectiveLift
end
section
namespace MarkedComplex
open OMA.S_wp_hodge_conjecture Set Filter MvPolynomial
open scoped Topology ContDiff
variable {s j n b : ℕ} {Z : Set (HSpace s)} {Y : Set (HSpace n)} {G : C(HSpace s,HSpace n)}
theorem regular_of_tangent (sy : SmoothProj n b Y) (sz : SmoothProj s j Z)
    (into : MapsTo G Z Y) (smooth : ∀ l : ℕ, ContDiff ℝ l G)
    (hol : ∀ (V : Set (HChartSpace j)) g, HolLiftInto Z V g → ∀ y ∈ V,
      ∃ W p u, HolLiftInto Y (d := b) W p ∧ u ∈ W ∧ G (projPt (g y)) = projPt (p u) ∧
        ∀ v : HChartSpace j, ∃ w : HChartSpace b, ∀ z : ℂ,
          fderiv ℝ G (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
            fderiv ℝ (fun t => projPt (p t)) u (z • w)) :
    ∀ z : Fin (s+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (s+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => eval z (P i)) ≠ 0 ∧
        ∀ w, w ≠ 0 → projPt w ∈ Z → (fun i => eval w (P i)) ≠ 0 →
          projPt (fun i => eval w (P i)) = G (projPt w) := by
  apply holomorphic_maps_are_regular s n j Z G ⟨GraphAtlas.projective_compact sz.1,sz.2⟩
  intro W g hg x hx
  obtain ⟨D,p,u,hp,hu,eq,tan⟩ := hol W g hg x hx
  exact ProjectiveLift.local_lift hg hx sy.1 into ((smooth 1).differentiable (by simp))
    hp hu eq tan
end MarkedComplex
end
end
end

-- Pieces
section
open OMA.S_wp_hodge_conjecture
open OMA.S_wp_hodge_conjecture SmallHodge SmallHodge.Padding SmallHodge.PencilInc
theorem OMA.incidenceProof : OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n b U su A B
  dsimp only
  intro a m M F sm into smooth tan
  let e : SegreIndex 1 m (2*m+1) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_fin]
    ring)
  refine ⟨_,e,family e A B M F,alg e A B sm.1,?_,?_,?_⟩
  · intro z hz
    exact Padding.rows e PencilInc.line_alg sm.1 z ⟨hz.1,hz.2.1⟩
  · intro u hu
    exact (product_mem e PencilInc.line_alg sm.1 hu.1).2.1
  intro t
  apply fibre e A B sm.1 into _ t
  intro y ny iy
  obtain ⟨d,P,h,ne,eq⟩ := MarkedComplex.regular_of_tangent su sm into smooth tan y ny iy
  exact ⟨d,P,⟨h,eq⟩,ne⟩
end

-- Three
section
open OMA
namespace PencilProofs
open OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H2_R1_H2_R1
theorem geometry : H1 :=
  OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.main OMA.flags OMA.incidenceProof
end PencilProofs
end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by exact PencilProofs.geometry
