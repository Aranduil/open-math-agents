import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R3_H1_R1
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-
Proof of `wp-hodge-conjecture.R1.H3.R1.H2.R3.H1.R1.H3`.

Author: Xavier Butler (with AI research assistance).

Attribution: The elementary projective compactness and column-rank test lemmas
(`projective_compact` and `column_test`) are adapted from the Apache-2.0
formalization of `wp-hodge-conjecture.R1.H3.R1.H2.R3.H1.R1.H1` by `@William7743`
and `@jangsa` in `lefttosolve2/open-math-agents`.

Proof overview (zero-scheme real-algebraic stratification + local normal-kill
and holomorphic-rank cancellation):
1. Forms & Normal-Kill (`HodgeH3.Forms`): defines `RankLeK`, the determinant
   form `detAltMap`, and the local pullback-and-homotopy operator
   `normalKill_graph_local` along any smooth graph `y = Φ(x)`.
2. Real/Complex Polynomial Algebra (`HodgeH3.PolyAlg`): unpacks `HSpace n` into
   real coordinates, proves `projective_compact`, `realZeroLocus_vanishing_subset_of_projAlg`,
   transcendence-degree bounds, and `smallSupport_of_homPrimes`.
3. Field Chart & Derivation Dichotomy (`HodgeH3.AlgChart`, `HodgeH3.DerivDichotomy`):
   from the shadow polynomial hypothesis on a prime real vanishing ideal `P`,
   either produces a homogeneous complex prime `Q` of transcendence degree `≤ k + 1`
   covering a dense Zariski open of `Z(P)` (Case A), or constructs a primitive-element
   smooth chart algebra `SmoothChartAlgebra` with Steinitz Jacobian non-degeneracy
   at top dimension `2k` (Case B).
4. Smooth Graph & Local Annihilation (`HodgeH3.SmoothGraph`): applies the 1D smooth
   implicit function theorem to `SmoothChartAlgebra` to establish `GoodPoint` on
   the Zariski-open locus `H ≠ 0`, yielding `prime_dichotomy`.
5. Noetherian Stratification & Backward Induction (`HodgeH3.Main`): builds a
   compact stratification chain `Z₀ = L₀ ⊇ L₁ ⊇ ... ⊇ L_m ⊆ Y` by well-founded
   induction on `Ideal (MvPolynomial (RealIdx n) ℝ)` and kills `β` on `RankLeK`
   step-by-step via a smooth multiplicative partition of unity and an open tube
   argument, yielding `OMA.solution`.
-/

/- -------------------------------------------------------------------------
   PART: H3_Mod3_FormsAndNormalKill
   ------------------------------------------------------------------------- -/

namespace HodgeH3.Forms

open OMA.S_wp_hodge_conjecture
open Set Filter
open scoped BigOperators Classical Topology

noncomputable section

abbrev CInf : WithTop ℕ∞ := (⊤ : ℕ∞)

lemma minSmoothness_two_le_CInf : minSmoothness ℝ 2 ≤ CInf := by
  have h : minSmoothness ℝ 2 = ((2 : ℕ∞) : WithTop ℕ∞) := by simp
  rw [h]
  exact WithTop.coe_le_coe.mpr le_top

lemma cInf_ne_zero : CInf ≠ 0 := by
  simp [CInf]

/- =========================================================================
   SECTION 1: RANK-≤ k TEST AND DETERMINANT WEDGE FORMS
   ========================================================================= -/

abbrev Coord (n : ℕ) := Fin (n + 1) × Fin (n + 1)

def mulRightMat {n : ℕ} (x w : HSpace n) : HSpace n :=
  fun p => ∑ a : Fin (n + 1), w (p.1, a) * x (a, p.2)

def mulRightCLM {n : ℕ} (x : HSpace n) : HSpace n →L[ℂ] HSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => mulRightMat x w
      map_add' := fun w₁ w₂ => by
        funext p; simp [mulRightMat, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        funext p; simp [mulRightMat, mul_assoc, Finset.mul_sum] }

def RankLeK {n k : ℕ} (x : HSpace n) (v : Fin (2 * k) → HSpace n) : Prop :=
  ∀ (s : Fin (k + 1) → Fin (2 * k)) (t : Fin (k + 1) → Coord n),
    (Matrix.of fun i j => ∑ a, v (s i) ((t j).1, a) * x (a, (t j).2)).det = 0

lemma finrank_span_mulRightMat_le {n k : ℕ} {x : HSpace n} {v : Fin (2 * k) → HSpace n}
    (hrk : RankLeK x v) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i : Fin (2 * k) => mulRightMat x (v i)))) ≤ k := by
  by_contra hgt
  have hge : k + 1 ≤ Module.finrank ℂ
      (Submodule.span ℂ (Set.range (fun i : Fin (2 * k) => mulRightMat x (v i)))) := by omega
  let S : Set (HSpace n) := Set.range (fun i : Fin (2 * k) => mulRightMat x (v i))
  obtain ⟨B, hBS, hBspan, hBli⟩ := exists_linearIndependent ℂ S
  have hBfin : B.Finite := (Set.finite_range _).subset hBS
  have hBcard : k + 1 ≤ hBfin.toFinset.card := by
    have hBli' : LinearIndependent ℂ (fun x : hBfin.toFinset => x.val) :=
      hBli.comp (fun x : hBfin.toFinset => (⟨x.val, hBfin.mem_toFinset.mp x.property⟩ : B))
        (fun x y h => Subtype.ext (congrArg (fun z : B => z.val) h))
    have h1 := finrank_span_eq_card hBli'
    have hrng : Set.range (fun x : hBfin.toFinset => x.val) = B := by
      ext y; simp [hBfin.mem_toFinset]
    rw [hrng, hBspan, Fintype.card_coe] at h1
    change k + 1 ≤ Module.finrank ℂ (Submodule.span ℂ S) at hge
    omega
  let eB : Fin hBfin.toFinset.card ≃ hBfin.toFinset := hBfin.toFinset.equivFin.symm
  let emb : Fin (k + 1) → B := fun i =>
    ⟨(eB ⟨i.val, lt_of_lt_of_le i.isLt hBcard⟩).val,
      hBfin.mem_toFinset.mp (eB ⟨i.val, lt_of_lt_of_le i.isLt hBcard⟩).property⟩
  have hemb_inj : Function.Injective emb := by
    intro i₁ i₂ h
    have hv : (eB ⟨i₁.val, lt_of_lt_of_le i₁.isLt hBcard⟩).val =
        (eB ⟨i₂.val, lt_of_lt_of_le i₂.isLt hBcard⟩).val := congrArg (fun x : B => x.val) h
    have he : (⟨i₁.val, lt_of_lt_of_le i₁.isLt hBcard⟩ : Fin hBfin.toFinset.card) =
        ⟨i₂.val, lt_of_lt_of_le i₂.isLt hBcard⟩ := eB.injective (Subtype.ext hv)
    exact Fin.ext (congrArg (fun x : Fin hBfin.toFinset.card => x.val) he)
  have hli_emb : LinearIndependent ℂ (fun i : Fin (k + 1) => (emb i).val) :=
    hBli.comp emb hemb_inj
  choose s hs using fun i : Fin (k + 1) => hBS (emb i).property
  have hli_s : LinearIndependent ℂ (fun i : Fin (k + 1) => mulRightMat x (v (s i))) := by
    have heq : (fun i : Fin (k + 1) => mulRightMat x (v (s i))) = fun i => (emb i).val :=
      funext hs
    rw [heq]; exact hli_emb
  let M : Matrix (Fin (k + 1)) (Coord n) ℂ := fun i p => mulRightMat x (v (s i)) p
  have hrow_li : LinearIndependent ℂ M := hli_s
  have hcol_span : Submodule.span ℂ (Set.range (fun p : Coord n => fun i : Fin (k + 1) => M i p)) = ⊤ := by
    rw [eq_top_iff]
    by_contra hnot
    have hlt : Submodule.span ℂ (Set.range (fun p : Coord n => fun i : Fin (k + 1) => M i p)) < ⊤ :=
      lt_top_iff_ne_top.mpr fun h => hnot (le_of_eq h.symm)
    obtain ⟨f, hfne, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    let c : Fin (k + 1) → ℂ := fun i => f (Pi.single i 1)
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hfne
      apply LinearMap.ext
      intro u
      have hu : u = ∑ i : Fin (k + 1), u i • Pi.single i (1 : ℂ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hu, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, show f (Pi.single i 1) = 0 from congrFun hc0 i, smul_zero]
    have hcomb : ∑ i : Fin (k + 1), c i • M i = 0 := by
      funext p
      have hp : (fun i : Fin (k + 1) => M i p) ∈
          Submodule.span ℂ (Set.range (fun q : Coord n => fun i : Fin (k + 1) => M i q)) :=
        Submodule.subset_span ⟨p, rfl⟩
      have hf0 : f (fun i => M i p) = 0 := LinearMap.mem_ker.mp (hker hp)
      have hdecomp : (fun i : Fin (k + 1) => M i p) = ∑ i : Fin (k + 1), M i p • Pi.single i (1 : ℂ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum] at hf0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simpa [c, mul_comm] using hf0
    have hzero := Fintype.linearIndependent_iff.mp hrow_li c hcomb
    exact hc_ne (funext hzero)
  obtain ⟨Cset, hCsub, hCspan, hCli⟩ := exists_linearIndependent ℂ
    (Set.range (fun p : Coord n => fun i : Fin (k + 1) => M i p))
  have hCfin : Cset.Finite := (Set.finite_range _).subset hCsub
  have hCcard : hCfin.toFinset.card = k + 1 := by
    have hCli' : LinearIndependent ℂ (fun x : hCfin.toFinset => x.val) :=
      hCli.comp (fun x : hCfin.toFinset => (⟨x.val, hCfin.mem_toFinset.mp x.property⟩ : Cset))
        (fun x y h => Subtype.ext (congrArg (fun z : Cset => z.val) h))
    have h1 := finrank_span_eq_card hCli'
    have hrng : Set.range (fun x : hCfin.toFinset => x.val) = Cset := by
      ext y; simp [hCfin.mem_toFinset]
    rw [hrng, hCspan, hcol_span, finrank_top, Module.finrank_fin_fun, Fintype.card_coe] at h1
    omega
  let eC : Fin (k + 1) ≃ Cset :=
    (finCongr hCcard.symm).trans (hCfin.toFinset.equivFin.symm.trans
      (Equiv.setCongr (Set.Finite.coe_toFinset hCfin)))
  choose t ht using fun j : Fin (k + 1) => hCsub (eC j).property
  have hli_cols : LinearIndependent ℂ (fun j : Fin (k + 1) => fun i : Fin (k + 1) => M i (t j)) := by
    have heq : (fun j : Fin (k + 1) => fun i : Fin (k + 1) => M i (t j)) = fun j => (eC j).val :=
      funext ht
    rw [heq]
    exact hCli.comp eC eC.injective
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := Matrix.of fun i j => M i (t j)
  have hdet0 : A.det = 0 := hrk s t
  obtain ⟨w, hw_ne, hAw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hcomb : ∑ j : Fin (k + 1), w j • (fun i : Fin (k + 1) => M i (t j)) = 0 := by
    funext i
    have hi := congrFun hAw i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A, Matrix.of_apply] at hi
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa [mul_comm] using hi
  exact hw_ne (funext (Fintype.linearIndependent_iff.mp hli_cols w hcomb))

lemma rankLeK_det_zero {n k : ℕ} (hk : 1 ≤ k) {x : HSpace n} {v : Fin (2 * k) → HSpace n}
    (hrk : RankLeK x v)
    (lam : Fin (k + 1) → HSpace n →ₗ[ℂ] ℂ)
    (mu : Fin (2 * k) → HSpace n → ℂ)
    (hfirst : ∀ (i : Fin (2 * k)) (hi : i.val < k + 1) (j : Fin (2 * k)),
      mu i (v j) = lam ⟨i.val, hi⟩ (mulRightMat x (v j))) :
    (Matrix.of fun i j : Fin (2 * k) => mu i (v j)).det = 0 := by
  let U := Submodule.span ℂ (Set.range (fun j : Fin (2 * k) => mulRightMat x (v j)))
  have hUle : Module.finrank ℂ U ≤ k := finrank_span_mulRightMat_le hrk
  let Ψ : U →ₗ[ℂ] (Fin (k + 1) → ℂ) :=
    { toFun := fun u a => lam a u.val
      map_add' := fun u₁ u₂ => by funext a; exact map_add (lam a) u₁.val u₂.val
      map_smul' := fun c u => by funext a; exact map_smul (lam a) c u.val }
  have hlt : LinearMap.range Ψ < ⊤ := by
    have hfin : Module.finrank ℂ (LinearMap.range Ψ) ≤ k :=
      le_trans (LinearMap.finrank_range_le Ψ) hUle
    refine lt_top_iff_ne_top.mpr fun htop => ?_
    have : Module.finrank ℂ (Fin (k + 1) → ℂ) ≤ k := by
      rw [← finrank_top (R := ℂ), ← htop]; exact hfin
    rw [Module.finrank_fin_fun] at this
    omega
  obtain ⟨f, hfne, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  let c : Fin (k + 1) → ℂ := fun a => f (Pi.single a 1)
  have hcne : c ≠ 0 := by
    intro hc0
    apply hfne
    apply LinearMap.ext
    intro u
    have hu : u = ∑ a : Fin (k + 1), u a • Pi.single a (1 : ℂ) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    rw [hu, map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_smul, show f (Pi.single a 1) = 0 from congrFun hc0 a, smul_zero]
  let c' : Fin (2 * k) → ℂ := fun i => if hi : i.val < k + 1 then c ⟨i.val, hi⟩ else 0
  have hc'ne : c' ≠ 0 := by
    intro h0
    apply hcne
    funext a
    have ha : a.val < 2 * k := by omega
    have hval := congrFun h0 ⟨a.val, ha⟩
    have hlt_a : a.val < k + 1 := a.isLt
    simp only [c', dif_pos hlt_a, Fin.eta, Pi.zero_apply] at hval
    exact hval
  have hvecMul : Matrix.vecMul c' (Matrix.of fun i j : Fin (2 * k) => mu i (v j)) = 0 := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have hsum : ∑ i : Fin (2 * k), c' i * mu i (v j) =
        ∑ a : Fin (k + 1), c a * lam a (mulRightMat x (v j)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * k) => i.val < k + 1)]
      have hzero_rest : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k) => ¬ i.val < k + 1),
          c' i * mu i (v j) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hnot : ¬ i.val < k + 1 := (Finset.mem_filter.mp hi).2
        simp only [c', dif_neg hnot, zero_mul]
      rw [hzero_rest, add_zero]
      refine Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (k + 1)))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (fun x : Fin (k + 1) => x.val) h)
      · intro a _
        have ha := a.isLt
        refine ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, ?_⟩
        ext; rfl
      · intro i hi
        have hlt_i : i.val < k + 1 := (Finset.mem_filter.mp hi).2
        simp only [c', dif_pos hlt_i]
        rw [hfirst i hlt_i j]
    rw [hsum]
    have huj : mulRightMat x (v j) ∈ U := Submodule.subset_span ⟨j, rfl⟩
    have hf0 : f (Ψ ⟨mulRightMat x (v j), huj⟩) = 0 :=
      LinearMap.mem_ker.mp (hker ⟨⟨mulRightMat x (v j), huj⟩, rfl⟩)
    have hdecomp : Ψ ⟨mulRightMat x (v j), huj⟩ =
        ∑ a : Fin (k + 1), lam a (mulRightMat x (v j)) • Pi.single a (1 : ℂ) := by
      ext b; simp [Ψ, Finset.sum_apply, Pi.single_apply]
    rw [hdecomp, map_sum] at hf0
    simpa [c, mul_comm] using hf0
  exact Matrix.exists_vecMul_eq_zero_iff.mp ⟨c', hc'ne, hvecMul⟩

private def detFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (L : Fin m → (E →L[ℝ] ℂ)) (v : Fin m → E) : ℂ :=
  (Matrix.of fun i j : Fin m => L i (v j)).det

private lemma detAltMap_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (L : Fin m → (E →L[ℝ] ℂ)) [hdec : DecidableEq (Fin m)] (v : Fin m → E) (j : Fin m) (x y : E) :
    detFun L (@Function.update (Fin m) (fun _ => E) hdec v j (x + y)) =
      detFun L (@Function.update (Fin m) (fun _ => E) hdec v j x) +
      detFun L (@Function.update (Fin m) (fun _ => E) hdec v j y) := by
  have hsub : hdec = instDecidableEqFin m := Subsingleton.elim _ _
  subst hsub
  unfold detFun
  let M : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun r i => L i (v r)
  have h1 : Matrix.transpose (Matrix.of fun i r : Fin m => L i (Function.update v j (x + y) r)) =
      Matrix.updateRow M j ((fun i => L i x) + (fun i => L i y)) := by
    ext r i
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.updateRow_apply, M]
    by_cases hr : r = j
    · subst hr; simp [Function.update, map_add]
    · simp [Function.update, hr]
  have h2 : Matrix.transpose (Matrix.of fun i r : Fin m => L i (Function.update v j x r)) =
      Matrix.updateRow M j (fun i => L i x) := by
    ext r i
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.updateRow_apply, M]
    by_cases hr : r = j
    · subst hr; simp [Function.update]
    · simp [Function.update, hr]
  have h3 : Matrix.transpose (Matrix.of fun i r : Fin m => L i (Function.update v j y r)) =
      Matrix.updateRow M j (fun i => L i y) := by
    ext r i
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.updateRow_apply, M]
    by_cases hr : r = j
    · subst hr; simp [Function.update]
    · simp [Function.update, hr]
  rw [← Matrix.det_transpose (Matrix.of fun i r : Fin m => L i (Function.update v j (x + y) r)),
    ← Matrix.det_transpose (Matrix.of fun i r : Fin m => L i (Function.update v j x r)),
    ← Matrix.det_transpose (Matrix.of fun i r : Fin m => L i (Function.update v j y r)),
    h1, h2, h3, Matrix.det_updateRow_add]

private lemma detAltMap_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (L : Fin m → (E →L[ℝ] ℂ)) [hdec : DecidableEq (Fin m)] (v : Fin m → E) (j : Fin m) (c : ℝ) (x : E) :
    detFun L (@Function.update (Fin m) (fun _ => E) hdec v j (c • x)) =
      c • detFun L (@Function.update (Fin m) (fun _ => E) hdec v j x) := by
  have hsub : hdec = instDecidableEqFin m := Subsingleton.elim _ _
  subst hsub
  unfold detFun
  let M : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun r i => L i (v r)
  have h1 : Matrix.transpose (Matrix.of fun i r : Fin m => L i (Function.update v j (c • x) r)) =
      Matrix.updateRow M j ((c : ℂ) • fun i => L i x) := by
    ext r i
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.updateRow_apply, M]
    by_cases hr : r = j
    · subst hr; simp [Function.update, map_smul, Complex.real_smul]
    · simp [Function.update, hr]
  have h2 : Matrix.transpose (Matrix.of fun i r : Fin m => L i (Function.update v j x r)) =
      Matrix.updateRow M j (fun i => L i x) := by
    ext r i
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.updateRow_apply, M]
    by_cases hr : r = j
    · subst hr; simp [Function.update]
    · simp [Function.update, hr]
  rw [← Matrix.det_transpose (Matrix.of fun i r : Fin m => L i (Function.update v j (c • x) r)),
    ← Matrix.det_transpose (Matrix.of fun i r : Fin m => L i (Function.update v j x r)),
    h1, h2, Matrix.det_updateRow_smul]
  simp [Complex.real_smul]

def detAltMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (L : Fin m → (E →L[ℝ] ℂ)) : E [⋀^Fin m]→L[ℝ] ℂ :=
  AlternatingMap.mkContinuous
    { toFun := detFun L
      map_update_add' := fun v j x y => detAltMap_add L v j x y
      map_update_smul' := fun v j c x => detAltMap_smul L v j c x
      map_eq_zero_of_eq' := fun v i₁ i₂ hv hne => by
        unfold detFun
        apply Matrix.det_zero_of_column_eq hne
        intro r; simp [hv] }
    ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ∏ i : Fin m, ‖L i‖)
    (fun v => by
      change ‖(Matrix.of fun i j : Fin m => L i (v j)).det‖ ≤ _
      rw [Matrix.det_apply]
      calc ‖∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, L (σ i) (v i)‖
          ≤ ∑ σ : Equiv.Perm (Fin m), ‖Equiv.Perm.sign σ • ∏ i : Fin m, L (σ i) (v i)‖ :=
            norm_sum_le _ _
        _ = ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, ‖L (σ i) (v i)‖ := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod]
            have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
            rw [hsign, one_mul]
        _ ≤ ∑ _σ : Equiv.Perm (Fin m), (∏ i : Fin m, ‖L i‖) * ∏ i : Fin m, ‖v i‖ := by
            refine Finset.sum_le_sum fun σ _ => ?_
            calc ∏ i : Fin m, ‖L (σ i) (v i)‖
                ≤ ∏ i : Fin m, (‖L (σ i)‖ * ‖v i‖) :=
                  Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => (L (σ i)).le_opNorm (v i)
              _ = (∏ i : Fin m, ‖L (σ i)‖) * ∏ i : Fin m, ‖v i‖ := Finset.prod_mul_distrib
              _ = (∏ i : Fin m, ‖L i‖) * ∏ i : Fin m, ‖v i‖ := by
                  rw [Equiv.prod_comp σ (fun i => ‖L i‖)]
        _ = ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ∏ i : Fin m, ‖L i‖) * ∏ i : Fin m, ‖v i‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc])

/- Finite-dimensional smoothness helper: a map into E [⋀^Fin m]→L[ℝ] ℂ is C^∞ iff its
   evaluations on basis tuples are C^∞. -/
lemma contDiffAt_alt_iff_basis {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} {f : X → (E [⋀^Fin m]→L[ℝ] ℂ)} {x₀ : X}
    (hf : ∀ v : Fin m → E, ContDiffAt ℝ CInf (fun x => f x v) x₀) :
    ContDiffAt ℝ CInf f x₀ := by
  let bE := Module.finBasis ℝ E
  let IdxE := Fin m → Fin (Module.finrank ℝ E)
  let evE : (E [⋀^Fin m]→L[ℝ] ℂ) →ₗ[ℝ] (IdxE → ℂ) :=
    { toFun := fun A idx => A (fun i => bE (idx i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hevE_inj : Function.Injective evE := by
    intro A₁ A₂ h
    apply ContinuousAlternatingMap.ext
    intro v
    have h1 : A₁.toMultilinearMap = A₂.toMultilinearMap :=
      Module.Basis.ext_multilinear (fun _ => bE) fun idx => congrFun h idx
    exact congrArg (fun M => M v) h1
  obtain ⟨L_lin, hL_lin⟩ := evE.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hevE_inj)
  let L : (IdxE → ℂ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℂ) := L_lin.toContinuousLinearMap
  have hL_left : ∀ A : E [⋀^Fin m]→L[ℝ] ℂ, L (evE A) = A := fun A =>
    LinearMap.congr_fun hL_lin A
  have heq : f = fun x => L (evE (f x)) := funext fun x => (hL_left (f x)).symm
  rw [heq]
  exact L.contDiff.contDiffAt.comp x₀ (contDiffAt_pi.mpr fun idx => hf (fun i => bE (idx i)))

lemma contDiff_detAltMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (α : Fin m → E → (E →L[ℝ] ℂ)) (hα : ∀ i, ContDiff ℝ CInf (α i)) :
    ContDiff ℝ CInf (fun x => detAltMap (fun i => α i x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  refine contDiffAt_alt_iff_basis fun v => ?_
  have heq : (fun x => detAltMap (fun i => α i x) v) =
      fun x => ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Fin m, α (σ i) x (v i) := by
    funext x
    have hdet : detAltMap (fun i => α i x) v = (Matrix.of fun i j : Fin m => α i x (v j)).det := rfl
    rw [hdet, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  rw [heq]
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  have hprod : ∀ S : Finset (Fin m),
      ContDiffAt ℝ CInf (fun x => ∏ i ∈ S, α (σ i) x (v i)) x₀ := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using contDiffAt_const
    | @insert a s ha ih =>
      have hstep : (fun x => ∏ i ∈ insert a s, α (σ i) x (v i)) =
          fun x => (α (σ a) x (v a)) * ∏ i ∈ s, α (σ i) x (v i) := by
        funext x; exact Finset.prod_insert ha
      rw [hstep]
      have ha_cd : ContDiffAt ℝ CInf (fun x => α (σ a) x (v a)) x₀ :=
        (ContinuousLinearMap.apply ℝ ℂ (v a)).contDiff.contDiffAt.comp x₀ (hα (σ a)).contDiffAt
      exact ha_cd.mul ih
  exact hprod Finset.univ

/- =========================================================================
   SECTION 2: FINITE-SUM NORMAL-KILL PRIMITIVE ALONG A SMOOTH GRAPH
   ========================================================================= -/

section NormalKill

variable {B F : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def splitVec {q : ℕ} (S : Finset (Fin q)) (w : Fin q → B × F) : Fin q → B × F :=
  fun i => if i ∈ S then (0, (w i).2) else ((w i).1, 0)

omit [NormedSpace ℝ B] [NormedSpace ℝ F] in
private lemma norm_splitVec_le {q : ℕ} (S : Finset (Fin q)) (w : Fin q → B × F) (i : Fin q) :
    ‖splitVec S w i‖ ≤ ‖w i‖ := by
  unfold splitVec
  split_ifs
  · simp [Prod.norm_def]
  · simp [Prod.norm_def]

private lemma alt_expand_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (A : E [⋀^Fin m]→L[ℝ] ℂ) (v₀ v₁ : Fin m → E) :
    A (fun i => v₀ i + v₁ i) = ∑ S : Finset (Fin m), A (fun i => if i ∈ S then v₁ i else v₀ i) := by
  have hgen : ∀ (K : Finset (Fin m)) (u : Fin m → E),
      A (fun i => if i ∈ K then v₀ i + v₁ i else u i) =
      ∑ S ∈ K.powerset, A (fun i => if i ∈ S then v₁ i else if i ∈ K then v₀ i else u i) := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
      intro u; simp
    | @insert a K ha ih =>
      intro u
      let base : Fin m → E := fun i => if i ∈ K then v₀ i + v₁ i else u i
      have hupd : (fun i => if i ∈ insert a K then v₀ i + v₁ i else u i) =
          Function.update base a (v₀ a + v₁ a) := by
        funext i
        by_cases hi : i = a
        · subst hi; simp [Function.update]
        · simp [Function.update, base, hi]
      rw [hupd, A.map_update_add]
      have h0 : Function.update base a (v₀ a) =
          fun i => if i ∈ K then v₀ i + v₁ i else Function.update u a (v₀ a) i := by
        funext i
        by_cases hi : i = a
        · subst hi; simp [Function.update, ha]
        · simp [Function.update, base, hi]
      have h1 : Function.update base a (v₁ a) =
          fun i => if i ∈ K then v₀ i + v₁ i else Function.update u a (v₁ a) i := by
        funext i
        by_cases hi : i = a
        · subst hi; simp [Function.update, ha]
        · simp [Function.update, base, hi]
      rw [h0, h1, ih (Function.update u a (v₀ a)), ih (Function.update u a (v₁ a))]
      rw [Finset.powerset_insert]
      have hdisj : Disjoint K.powerset (K.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro S hSK hSimg
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hSimg
        exact ha (Finset.mem_powerset.mp hSK (Finset.mem_insert_self a T))
      rw [Finset.sum_union hdisj, Finset.sum_image (by
        intro S₁ hS₁ S₂ hS₂ heq
        have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
        have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
        ext x
        by_cases hx : x = a
        · subst hx; simp [ha₁, ha₂]
        · have := congrArg (fun Z => x ∈ Z) heq
          simpa [hx] using this)]
      congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        congr 1; funext i
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        by_cases hi : i = a
        · subst hi; simp [haS, ha, Function.update]
        · simp [hi, Function.update]
      · refine Finset.sum_congr rfl fun S hS => ?_
        congr 1; funext i
        by_cases hi : i = a
        · subst hi; simp [ha, Function.update]
        · simp [hi, Function.update]
  have h := hgen Finset.univ (fun _ => 0)
  simpa using h

private lemma alt_expand_split {m : ℕ} (A : (B × F) [⋀^Fin m]→L[ℝ] ℂ) (w : Fin m → B × F) :
    A w = ∑ S : Finset (Fin m), A (splitVec S w) := by
  have hw : w = fun i => ((w i).1, (0 : F)) + ((0 : B), (w i).2) := by
    funext i; ext <;> simp
  conv_lhs => rw [hw]
  exact alt_expand_add A (fun i => ((w i).1, 0)) (fun i => (0, (w i).2))

private lemma alt_insertNth_eq_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
    (A : E [⋀^Fin (q + 1)]→L[ℝ] ℂ) (a : Fin (q + 1)) (x : E) (u : Fin q → E) :
    A (a.insertNth x u) = ((-1 : ℂ) ^ a.val) * A (Fin.cons x u) := by
  refine Fin.induction ?_ ?_ a
  · simp
  · intro j ih
    have hcomp : j.succ.insertNth x u =
        (j.castSucc.insertNth x u) ∘ Equiv.swap j.castSucc j.succ := by
      funext i
      simp only [Function.comp_apply]
      by_cases h1 : i = j.succ
      · subst h1; simp [Fin.insertNth_apply_same]
      · by_cases h2 : i = j.castSucc
        · subst h2
          rw [Equiv.swap_apply_left]
          have hL : j.succ.succAbove j = j.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ
          have hR : j.castSucc.succAbove j = j.succ :=
            Fin.succAbove_of_le_castSucc _ _ le_rfl
          have heqL : j.succ.insertNth (α := fun _ => E) x u j.castSucc = u j := by
            rw [← hL]; exact Fin.insertNth_apply_succAbove (α := fun _ => E) j.succ x u j
          have heqR : j.castSucc.insertNth (α := fun _ => E) x u j.succ = u j := by
            rw [← hR]; exact Fin.insertNth_apply_succAbove (α := fun _ => E) j.castSucc x u j
          rw [heqL, heqR]
        · rw [Equiv.swap_apply_of_ne_of_ne h2 h1]
          by_cases hlt : i.val < j.val
          · let r : Fin q := ⟨i.val, lt_trans hlt j.isLt⟩
            have hL : j.succ.succAbove r = i := by
              rw [Fin.succAbove_of_castSucc_lt _ _ (show r.castSucc < j.succ by
                change i.val < j.val + 1; omega)]
              ext; rfl
            have hR : j.castSucc.succAbove r = i := by
              rw [Fin.succAbove_of_castSucc_lt _ _ (show r.castSucc < j.castSucc by
                change i.val < j.val; exact hlt)]
              ext; rfl
            have heqL : j.succ.insertNth (α := fun _ => E) x u i = u r := by
              rw [← hL]; exact Fin.insertNth_apply_succAbove (α := fun _ => E) j.succ x u r
            have heqR : j.castSucc.insertNth (α := fun _ => E) x u i = u r := by
              rw [← hR]; exact Fin.insertNth_apply_succAbove (α := fun _ => E) j.castSucc x u r
            rw [heqL, heqR]
          · have hgt : j.val + 1 < i.val := by
              have hne1 : i.val ≠ j.val + 1 := fun h => h1 (Fin.ext h)
              have hne2 : i.val ≠ j.val := fun h => h2 (Fin.ext h)
              omega
            let r : Fin q := ⟨i.val - 1, by omega⟩
            have hL : j.succ.succAbove r = i := by
              rw [Fin.succAbove_of_le_castSucc _ _ (show j.succ ≤ r.castSucc by
                change j.val + 1 ≤ i.val - 1; omega)]
              ext; dsimp [r]; omega
            have hR : j.castSucc.succAbove r = i := by
              rw [Fin.succAbove_of_le_castSucc _ _ (show j.castSucc ≤ r.castSucc by
                change j.val ≤ i.val - 1; omega)]
              ext; dsimp [r]; omega
            have heqL : j.succ.insertNth (α := fun _ => E) x u i = u r := by
              rw [← hL]; exact Fin.insertNth_apply_succAbove (α := fun _ => E) j.succ x u r
            have heqR : j.castSucc.insertNth (α := fun _ => E) x u i = u r := by
              rw [← hR]; exact Fin.insertNth_apply_succAbove (α := fun _ => E) j.castSucc x u r
            rw [heqL, heqR]
    rw [hcomp]
    have hne : j.castSucc ≠ j.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
    have hperm := A.toAlternatingMap.map_perm (j.castSucc.insertNth x u)
      (Equiv.swap j.castSucc j.succ)
    change A.toAlternatingMap ((j.castSucc.insertNth x u) ∘ Equiv.swap j.castSucc j.succ) = _
    rw [hperm, Equiv.Perm.sign_swap hne, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]
    change -A (j.castSucc.insertNth x u) = _
    rw [ih]
    simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
    ring

private def normalKillAlt {q : ℕ} (A : (B × F) [⋀^Fin (q + 1)]→L[ℝ] ℂ) (y : F) :
    (B × F) [⋀^Fin q]→L[ℝ] ℂ :=
  AlternatingMap.mkContinuous
    { toFun := fun w =>
        ∑ S : Finset (Fin q), ((S.card + 1 : ℕ) : ℂ)⁻¹ * A (Fin.cons ((0 : B), y) (splitVec S w))
      map_update_add' := fun w i u₁ u₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hsplit : Fin.cons (α := fun _ => B × F) ((0 : B), y)
              (splitVec S (Function.update w i (u₁ + u₂))) =
            Function.update (Fin.cons (α := fun _ => B × F) ((0 : B), y) (splitVec S w)) i.succ
              ((if i ∈ S then ((0 : B), u₁.2) else (u₁.1, (0 : F))) +
                (if i ∈ S then ((0 : B), u₂.2) else (u₂.1, (0 : F)))) := by
          funext j; refine Fin.cases (by simp [Function.update, (Fin.succ_ne_zero i).symm]) (fun r => ?_) j
          by_cases hr : r = i
          · subst hr; by_cases hS : r ∈ S <;> simp [splitVec, Function.update, hS]
          · simp [splitVec, Function.update, hr, Fin.succ_injective _ |>.ne hr]
        rw [hsplit, A.map_update_add, mul_add]
        congr 1 <;>
          · congr 2; funext j; refine Fin.cases (by simp [Function.update, (Fin.succ_ne_zero i).symm]) (fun r => ?_) j
            by_cases hr : r = i
            · subst hr; by_cases hS : r ∈ S <;> simp [splitVec, Function.update, hS]
            · simp [splitVec, Function.update, hr, Fin.succ_injective _ |>.ne hr]
      map_update_smul' := fun w i c u => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hsplit : Fin.cons (α := fun _ => B × F) ((0 : B), y)
              (splitVec S (Function.update w i (c • u))) =
            Function.update (Fin.cons (α := fun _ => B × F) ((0 : B), y) (splitVec S w)) i.succ
              (c • (if i ∈ S then ((0 : B), u.2) else (u.1, (0 : F)))) := by
          funext j; refine Fin.cases (by simp [Function.update, (Fin.succ_ne_zero i).symm]) (fun r => ?_) j
          by_cases hr : r = i
          · subst hr; by_cases hS : r ∈ S <;> simp [splitVec, Function.update, hS]
          · simp [splitVec, Function.update, hr, Fin.succ_injective _ |>.ne hr]
        rw [hsplit, A.map_update_smul]
        simp only [Complex.real_smul]
        have harg : Function.update (Fin.cons (α := fun _ => B × F) ((0 : B), y) (splitVec S w)) i.succ
            (if i ∈ S then ((0 : B), u.2) else (u.1, (0 : F))) =
            Fin.cons (α := fun _ => B × F) ((0 : B), y) (splitVec S (Function.update w i u)) := by
          funext j; refine Fin.cases (by simp [Function.update, (Fin.succ_ne_zero i).symm]) (fun r => ?_) j
          by_cases hr : r = i
          · subst hr; by_cases hS : r ∈ S <;> simp [splitVec, Function.update, hS]
          · simp [splitVec, Function.update, hr, Fin.succ_injective _ |>.ne hr]
        rw [harg]
        ring
      map_eq_zero_of_eq' := fun w i₁ i₂ hw hne => by
        let τ : Equiv.Perm (Fin q) := Equiv.swap i₁ i₂
        let σ : Equiv.Perm (Fin (q + 1)) := Equiv.swap i₁.succ i₂.succ
        have hσ_sign : Equiv.Perm.sign σ = -1 := Equiv.Perm.sign_swap (Fin.succ_injective _ |>.ne hne)
        have hneg : ∀ S : Finset (Fin q),
            (((S.map τ.toEmbedding).card + 1 : ℕ) : ℂ)⁻¹ *
              A (Fin.cons ((0 : B), y) (splitVec (S.map τ.toEmbedding) w)) =
            -(((S.card + 1 : ℕ) : ℂ)⁻¹ * A (Fin.cons ((0 : B), y) (splitVec S w))) := by
          intro S
          rw [Finset.card_map]
          have hcomp : Fin.cons ((0 : B), y) (splitVec (S.map τ.toEmbedding) w) =
              (Fin.cons ((0 : B), y) (splitVec S w)) ∘ σ := by
            funext j
            refine Fin.cases ?_ (fun r => ?_) j
            · have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm
                (Fin.succ_ne_zero _).symm
              simp [hσ0]
            · have hσr : σ r.succ = (τ r).succ := by
                by_cases h1 : r = i₁
                · subst h1; simp [σ, τ]
                · by_cases h2 : r = i₂
                  · subst h2; simp [σ, τ]
                  · simp [σ, τ, Equiv.swap_apply_of_ne_of_ne h1 h2,
                      Equiv.swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne h1)
                        (Fin.succ_injective _ |>.ne h2)]
              simp only [Function.comp_apply, hσr, Fin.cons_succ, splitVec]
              have hmem : r ∈ S.map τ.toEmbedding ↔ τ r ∈ S := by
                rw [Finset.mem_map]
                constructor
                · rintro ⟨a, ha, hta⟩
                  have : τ r = a := by rw [← hta]; simp [τ]
                  rwa [this]
                · intro h; exact ⟨τ r, h, by simp [τ]⟩
              have hwr : w r = w (τ r) := by
                by_cases h1 : r = i₁
                · subst h1; simpa [τ] using hw
                · by_cases h2 : r = i₂
                  · subst h2; simpa [τ] using hw.symm
                  · simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
              simp only [hmem, hwr]
          rw [hcomp]
          have hperm := A.toAlternatingMap.map_perm (Fin.cons ((0 : B), y) (splitVec S w)) σ
          change ((S.card + 1 : ℕ) : ℂ)⁻¹ * A.toAlternatingMap ((Fin.cons ((0 : B), y) (splitVec S w)) ∘ σ) = _
          rw [hperm, hσ_sign, Units.smul_def]
          simp [mul_neg]
        let sumVal : ℂ := ∑ S : Finset (Fin q),
          ((S.card + 1 : ℕ) : ℂ)⁻¹ * A (Fin.cons ((0 : B), y) (splitVec S w))
        have hsum_neg : sumVal = -sumVal := by
          have hbij : sumVal = ∑ S : Finset (Fin q),
              (((S.map τ.toEmbedding).card + 1 : ℕ) : ℂ)⁻¹ *
                A (Fin.cons ((0 : B), y) (splitVec (S.map τ.toEmbedding) w)) := by
            refine (Finset.sum_bij (fun S _ => S.map τ.toEmbedding) (fun _ _ => Finset.mem_univ _)
              ?_ ?_ (fun _ _ => rfl)).symm
            · intro S₁ _ S₂ _ h
              ext x
              have := congrArg (fun Z => τ x ∈ Z) h
              simpa [Finset.mem_map, τ] using this
            · intro S _
              refine ⟨S.map τ.toEmbedding, Finset.mem_univ _, ?_⟩
              ext x
              simp only [Finset.mem_map, Equiv.coe_toEmbedding]
              constructor
              · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
                have hinv : τ (τ b) = b := Equiv.swap_apply_self i₁ i₂ b
                rwa [hinv]
              · intro hx
                exact ⟨τ x, ⟨x, hx, rfl⟩, Equiv.swap_apply_self i₁ i₂ x⟩
          conv_lhs => rw [hbij]
          simp_rw [hneg, Finset.sum_neg_distrib]
          rfl
        have h2 : (2 : ℂ) * sumVal = 0 := by linear_combination hsum_neg
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num) }
    (((Fintype.card (Finset (Fin q)) : ℕ) : ℝ) * (‖A‖ * ‖y‖))
    (fun w => by
      change ‖∑ S : Finset (Fin q), ((S.card + 1 : ℕ) : ℂ)⁻¹ * A (Fin.cons ((0 : B), y) (splitVec S w))‖ ≤ _
      calc ‖∑ S : Finset (Fin q), ((S.card + 1 : ℕ) : ℂ)⁻¹ * A (Fin.cons ((0 : B), y) (splitVec S w))‖
          ≤ ∑ S : Finset (Fin q), ‖((S.card + 1 : ℕ) : ℂ)⁻¹ * A (Fin.cons ((0 : B), y) (splitVec S w))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _S : Finset (Fin q), (‖A‖ * ‖y‖) * ∏ i : Fin q, ‖w i‖ := by
            refine Finset.sum_le_sum fun S _ => ?_
            rw [norm_mul, norm_inv]
            have hinv : ‖((S.card + 1 : ℕ) : ℂ)‖⁻¹ ≤ 1 := by
              rw [Complex.norm_natCast]
              exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos S.card)
            have hA : ‖A (Fin.cons ((0 : B), y) (splitVec S w))‖ ≤ (‖A‖ * ‖y‖) * ∏ i : Fin q, ‖w i‖ := by
              have h1 := A.le_opNorm (Fin.cons ((0 : B), y) (splitVec S w))
              rw [Fin.prod_univ_succ] at h1
              have hy0 : ‖((0 : B), y)‖ = ‖y‖ := by simp [Prod.norm_def]
              have hprod : ∏ i : Fin q, ‖splitVec S w i‖ ≤ ∏ i : Fin q, ‖w i‖ :=
                Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => norm_splitVec_le S w i
              calc ‖A (Fin.cons ((0 : B), y) (splitVec S w))‖
                  ≤ ‖A‖ * (‖((0 : B), y)‖ * ∏ i : Fin q, ‖splitVec S w i‖) := h1
                _ = (‖A‖ * ‖y‖) * ∏ i : Fin q, ‖splitVec S w i‖ := by rw [hy0, mul_assoc]
                _ ≤ (‖A‖ * ‖y‖) * ∏ i : Fin q, ‖w i‖ :=
                    mul_le_mul_of_nonneg_left hprod (mul_nonneg (norm_nonneg A) (norm_nonneg y))
            calc ‖((S.card + 1 : ℕ) : ℂ)‖⁻¹ * ‖A (Fin.cons ((0 : B), y) (splitVec S w))‖
                ≤ 1 * ((‖A‖ * ‖y‖) * ∏ i : Fin q, ‖w i‖) :=
                  mul_le_mul hinv hA (norm_nonneg _) zero_le_one
              _ = (‖A‖ * ‖y‖) * ∏ i : Fin q, ‖w i‖ := one_mul _
        _ = (((Fintype.card (Finset (Fin q)) : ℕ) : ℝ) * (‖A‖ * ‖y‖)) * ∏ i : Fin q, ‖w i‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)

def normalKillLinear {q : ℕ} (A : (B × F) [⋀^Fin (q + 1)]→L[ℝ] ℂ) :
    F →L[ℝ] ((B × F) [⋀^Fin q]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    ({ toFun := fun y => normalKillAlt A y
       map_add' := fun y₁ y₂ => by
         ext w
         change (∑ S : Finset (Fin q), ((S.card + 1 : ℕ) : ℂ)⁻¹ *
           A (Fin.cons ((0 : B), y₁ + y₂) (splitVec S w))) =
           (∑ S : Finset (Fin q), ((S.card + 1 : ℕ) : ℂ)⁻¹ *
             A (Fin.cons ((0 : B), y₁) (splitVec S w))) +
           (∑ S : Finset (Fin q), ((S.card + 1 : ℕ) : ℂ)⁻¹ *
             A (Fin.cons ((0 : B), y₂) (splitVec S w)))
         rw [← Finset.sum_add_distrib]
         refine Finset.sum_congr rfl fun S _ => ?_
         have hcons : Fin.cons (α := fun _ => B × F) ((0 : B), y₁ + y₂) (splitVec S w) =
             Function.update (Fin.cons (α := fun _ => B × F) ((0 : B), y₁) (splitVec S w))
               (0 : Fin (q + 1)) (((0 : B), y₁) + ((0 : B), y₂)) := by
           funext j; refine Fin.cases (by simp [Function.update]) (fun r => by simp [Function.update]) j
         rw [hcons, A.map_update_add, mul_add]
         congr 1 <;>
           · congr 2; funext j; refine Fin.cases (by simp [Function.update])
               (fun r => by simp [Function.update]) j
       map_smul' := fun c y => by
         ext w
         change (∑ S : Finset (Fin q), ((S.card + 1 : ℕ) : ℂ)⁻¹ *
           A (Fin.cons ((0 : B), c • y) (splitVec S w))) =
           c • (∑ S : Finset (Fin q), ((S.card + 1 : ℕ) : ℂ)⁻¹ *
             A (Fin.cons ((0 : B), y) (splitVec S w)))
         rw [Finset.smul_sum]
         refine Finset.sum_congr rfl fun S _ => ?_
         have hcons : Fin.cons (α := fun _ => B × F) ((0 : B), c • y) (splitVec S w) =
             Function.update (Fin.cons (α := fun _ => B × F) ((0 : B), y) (splitVec S w))
               (0 : Fin (q + 1)) (c • ((0 : B), y)) := by
           funext j; refine Fin.cases (by simp [Function.update]) (fun r => by simp [Function.update]) j
         rw [hcons, A.map_update_smul]
         simp only [Complex.real_smul]
         have harg : Function.update (Fin.cons (α := fun _ => B × F) ((0 : B), y) (splitVec S w))
             (0 : Fin (q + 1)) ((0 : B), y) =
             Fin.cons (α := fun _ => B × F) ((0 : B), y) (splitVec S w) := by
           funext j; refine Fin.cases (by simp [Function.update]) (fun r => by simp [Function.update]) j
         rw [harg]
         ring } : F →ₗ[ℝ] ((B × F) [⋀^Fin q]→L[ℝ] ℂ))
    (((Fintype.card (Finset (Fin q)) : ℕ) : ℝ) * ‖A‖)
    (fun y => by
      refine ContinuousAlternatingMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg A)) (norm_nonneg y)) fun w => ?_
      change ‖∑ S : Finset (Fin q), ((S.card + 1 : ℕ) : ℂ)⁻¹ *
        A (Fin.cons ((0 : B), y) (splitVec S w))‖ ≤ _
      calc ‖∑ S : Finset (Fin q), ((S.card + 1 : ℕ) : ℂ)⁻¹ *
            A (Fin.cons ((0 : B), y) (splitVec S w))‖
          ≤ ∑ S : Finset (Fin q), ‖((S.card + 1 : ℕ) : ℂ)⁻¹ *
            A (Fin.cons ((0 : B), y) (splitVec S w))‖ := norm_sum_le _ _
        _ ≤ ∑ _S : Finset (Fin q), (‖A‖ * ‖y‖) * ∏ i : Fin q, ‖w i‖ := by
            refine Finset.sum_le_sum fun S _ => ?_
            rw [norm_mul, norm_inv]
            have hinv : ‖((S.card + 1 : ℕ) : ℂ)‖⁻¹ ≤ 1 := by
              rw [Complex.norm_natCast]
              exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos S.card)
            have hA : ‖A (Fin.cons ((0 : B), y) (splitVec S w))‖ ≤ (‖A‖ * ‖y‖) * ∏ i : Fin q, ‖w i‖ := by
              have h1 := A.le_opNorm (Fin.cons ((0 : B), y) (splitVec S w))
              rw [Fin.prod_univ_succ] at h1
              have hy0 : ‖((0 : B), y)‖ = ‖y‖ := by simp [Prod.norm_def]
              have hprod : ∏ i : Fin q, ‖splitVec S w i‖ ≤ ∏ i : Fin q, ‖w i‖ :=
                Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => norm_splitVec_le S w i
              calc ‖A (Fin.cons ((0 : B), y) (splitVec S w))‖
                  ≤ ‖A‖ * (‖((0 : B), y)‖ * ∏ i : Fin q, ‖splitVec S w i‖) := h1
                _ = (‖A‖ * ‖y‖) * ∏ i : Fin q, ‖splitVec S w i‖ := by rw [hy0, mul_assoc]
                _ ≤ (‖A‖ * ‖y‖) * ∏ i : Fin q, ‖w i‖ :=
                    mul_le_mul_of_nonneg_left hprod (mul_nonneg (norm_nonneg A) (norm_nonneg y))
            calc ‖((S.card + 1 : ℕ) : ℂ)‖⁻¹ * ‖A (Fin.cons ((0 : B), y) (splitVec S w))‖
                ≤ 1 * ((‖A‖ * ‖y‖) * ∏ i : Fin q, ‖w i‖) :=
                  mul_le_mul hinv hA (norm_nonneg _) zero_le_one
              _ = (‖A‖ * ‖y‖) * ∏ i : Fin q, ‖w i‖ := one_mul _
        _ = (((Fintype.card (Finset (Fin q)) : ℕ) : ℝ) * ‖A‖ * ‖y‖) * ∏ i : Fin q, ‖w i‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)

private lemma contDiffAt_normalKillLinear [FiniteDimensional ℝ B] [FiniteDimensional ℝ F] {q : ℕ}
    {ω : B × F → (B × F) [⋀^Fin (q + 1)]→L[ℝ] ℂ} {p₀ : B × F}
    (hω : ContDiffAt ℝ CInf ω (p₀.1, 0)) :
    ContDiffAt ℝ CInf (fun p : B × F => normalKillLinear (ω (p.1, 0)) p.2) p₀ := by
  let bF := Module.finBasis ℝ F
  have hexp : (fun p : B × F => normalKillLinear (ω (p.1, 0)) p.2) =
      fun p => ∑ k : Fin (Module.finrank ℝ F),
        (bF.repr p.2 k) • normalKillLinear (ω (p.1, 0)) (bF k) := by
    funext p
    have hsum : p.2 = ∑ k : Fin (Module.finrank ℝ F), (bF.repr p.2 k) • bF k :=
      (bF.sum_repr p.2).symm
    conv_lhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => map_smul _ _ _
  rw [hexp]
  refine ContDiffAt.sum fun k _ => ?_
  have hcoord : ContDiffAt ℝ CInf (fun p : B × F => bF.repr p.2 k) p₀ :=
    ((bF.coord k).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ B F)).contDiff.contDiffAt
  have hval : ContDiffAt ℝ CInf (fun p : B × F => normalKillLinear (ω (p.1, 0)) (bF k)) p₀ := by
    refine contDiffAt_alt_iff_basis fun w => ?_
    change ContDiffAt ℝ CInf (fun p : B × F =>
      ∑ S : Finset (Fin q), ((S.card + 1 : ℕ) : ℂ)⁻¹ *
        ω (p.1, 0) (Fin.cons ((0 : B), bF k) (splitVec S w))) p₀
    refine ContDiffAt.sum fun S _ => contDiffAt_const.mul ?_
    have h0 : ContDiffAt ℝ CInf (fun p : B × F => (p.1, (0 : F))) p₀ :=
      contDiffAt_fst.prodMk contDiffAt_const
    exact (ContinuousAlternatingMap.apply ℝ (B × F) ℂ
      (Fin.cons ((0 : B), bF k) (splitVec S w))).contDiff.contDiffAt.comp p₀
      (hω.comp p₀ h0)
  exact hcoord.smul hval

private lemma normalKill_algebraic_id {q : ℕ} (A : (B × F) [⋀^Fin (q + 1)]→L[ℝ] ℂ)
    (w : Fin (q + 1) → B × F) :
    ∑ a : Fin (q + 1), ((-1 : ℤ) ^ a.val) • normalKillLinear A (w a).2 (a.removeNth w) =
      A w - A (fun i => ((w i).1, 0)) := by
  have hterm : ∀ a : Fin (q + 1),
      ((-1 : ℤ) ^ a.val) • normalKillLinear A (w a).2 (a.removeNth w) =
      ∑ S : Finset (Fin q), ((S.card + 1 : ℕ) : ℂ)⁻¹ *
        A (splitVec (insert a (S.map a.succAboveEmb)) w) := by
    intro a
    change ((-1 : ℤ) ^ a.val) • ∑ S : Finset (Fin q),
      ((S.card + 1 : ℕ) : ℂ)⁻¹ * A (Fin.cons ((0 : B), (w a).2) (splitVec S (a.removeNth w))) = _
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [zsmul_eq_mul]
    have hins := alt_insertNth_eq_cons A a ((0 : B), (w a).2) (splitVec S (a.removeNth w))
    have hsplit : a.insertNth ((0 : B), (w a).2) (splitVec S (a.removeNth w)) =
        splitVec (insert a (S.map a.succAboveEmb)) w := by
      funext j
      by_cases hja : j = a
      · subst hja; simp [Fin.insertNth_apply_same, splitVec]
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hja
        rw [Fin.insertNth_apply_succAbove]
        simp only [splitVec, Fin.removeNth, Finset.mem_insert, Finset.mem_map]
        have hne : a.succAbove r ≠ a := Fin.succAbove_ne a r
        have hmem : (∃ x ∈ S, a.succAboveEmb x = a.succAbove r) ↔ r ∈ S := by
          constructor
          · rintro ⟨x, hx, hxe⟩
            have : x = r := Fin.succAbove_right_injective hxe
            rwa [← this]
          · intro hr; exact ⟨r, hr, rfl⟩
        simp only [hne, false_or, hmem]
    rw [hsplit] at hins
    rw [hins]
    push_cast
    ring
  simp_rw [hterm]
  have hgroup : (∑ a : Fin (q + 1), ∑ S : Finset (Fin q),
      ((S.card + 1 : ℕ) : ℂ)⁻¹ * A (splitVec (insert a (S.map a.succAboveEmb)) w)) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (q + 1)) => T.Nonempty),
        A (splitVec T w) := by
    have hpair : (∑ a : Fin (q + 1), ∑ S : Finset (Fin q),
        ((S.card + 1 : ℕ) : ℂ)⁻¹ * A (splitVec (insert a (S.map a.succAboveEmb)) w)) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (q + 1)) => T.Nonempty),
          ∑ a ∈ T, ((T.card : ℕ) : ℂ)⁻¹ * A (splitVec T w) := by
      have hsig : (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (q + 1)) => T.Nonempty),
          ∑ a ∈ T, ((T.card : ℕ) : ℂ)⁻¹ * A (splitVec T w)) =
          ∑ x ∈ (Finset.univ.filter (fun T : Finset (Fin (q + 1)) => T.Nonempty)).sigma (fun T => T),
            ((x.1.card : ℕ) : ℂ)⁻¹ * A (splitVec x.1 w) :=
        (Finset.sum_sigma (Finset.univ.filter (fun T : Finset (Fin (q + 1)) => T.Nonempty))
          (fun T => T) (fun x => ((x.1.card : ℕ) : ℂ)⁻¹ * A (splitVec x.1 w))).symm
      rw [← Finset.sum_product', hsig]
      refine Finset.sum_bij (fun (p : Fin (q + 1) × Finset (Fin q)) _ =>
        ⟨insert p.1 (p.2.map p.1.succAboveEmb), p.1⟩) ?_ ?_ ?_ ?_
      · intro p _
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.insert_nonempty _ _⟩, Finset.mem_insert_self _ _⟩
      · intro p₁ _ p₂ _ h
        have ha : p₁.1 = p₂.1 := congrArg Sigma.snd h
        have hT : insert p₁.1 (p₁.2.map p₁.1.succAboveEmb) =
            insert p₂.1 (p₂.2.map p₂.1.succAboveEmb) := congrArg Sigma.fst h
        cases p₁ with | mk a₁ S₁ =>
        cases p₂ with | mk a₂ S₂ =>
        dsimp at ha hT
        subst ha
        congr 1
        ext r
        have hmem := congrArg (fun Z => a₁.succAbove r ∈ Z) hT
        have hne : a₁.succAbove r ≠ a₁ := Fin.succAbove_ne a₁ r
        simpa [Finset.mem_insert, Finset.mem_map, hne, Fin.succAbove_right_injective.eq_iff] using hmem
      · intro ⟨T, a⟩ hTa
        have haT : a ∈ T := (Finset.mem_sigma.mp hTa).2
        let S : Finset (Fin q) := Finset.univ.filter (fun r => a.succAbove r ∈ T)
        refine ⟨(a, S), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
        refine Sigma.ext ?_ HEq.rfl
        ext j
        by_cases hja : j = a
        · subst hja; simp [haT]
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hja
          simp [S, Fin.succAbove_ne, Fin.succAbove_right_injective.eq_iff]
      · intro ⟨a, S⟩ _
        have hnot : a ∉ S.map a.succAboveEmb := by
          simp [Finset.mem_map, Fin.succAbove_ne]
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
    rw [hpair]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hne : (T.card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (Finset.mem_filter.mp hT).2).ne'
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [hgroup]
  have hexp := alt_expand_split A w
  have hpart : ∑ T : Finset (Fin (q + 1)), A (splitVec T w) =
      A (splitVec ∅ w) +
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (q + 1)) => T.Nonempty), A (splitVec T w) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun T : Finset (Fin (q + 1)) => T.Nonempty), add_comm]
    congr 1
    have hfilt : Finset.univ.filter (fun T : Finset (Fin (q + 1)) => ¬ T.Nonempty) = {∅} := by
      ext T; simp [Finset.not_nonempty_iff_eq_empty]
    rw [hfilt, Finset.sum_singleton]
  have hempty : splitVec (∅ : Finset (Fin (q + 1))) w = fun i => ((w i).1, 0) := by
    funext i; simp [splitVec]
  rw [hempty, ← hexp] at hpart
  exact eq_sub_of_add_eq' hpart.symm

lemma extDeriv_normalKillPB_zero [FiniteDimensional ℝ B] [FiniteDimensional ℝ F] {q : ℕ}
    {ω : B × F → (B × F) [⋀^Fin (q + 1)]→L[ℝ] ℂ} {t₀ : B}
    (hω : ContDiffAt ℝ CInf ω (t₀, 0)) :
    let η : B × F → (B × F) [⋀^Fin q]→L[ℝ] ℂ :=
      fun p => normalKillLinear (ω (p.1, 0)) p.2
    ContDiffAt ℝ CInf η (t₀, 0) ∧
    η (t₀, 0) = 0 ∧
    ∀ w : Fin (q + 1) → B × F,
      extDeriv η (t₀, 0) w = ω (t₀, 0) w - ω (t₀, 0) (fun i => ((w i).1, 0)) := by
  intro η
  have hη_cd : ContDiffAt ℝ CInf η (t₀, 0) := contDiffAt_normalKillLinear (p₀ := (t₀, 0)) hω
  have hη0 : η (t₀, 0) = 0 := map_zero (normalKillLinear (ω (t₀, 0)))
  refine ⟨hη_cd, hη0, fun w => ?_⟩
  let bF := Module.finBasis ℝ F
  have hfd_η : HasFDerivAt η ((normalKillLinear (ω (t₀, 0))).comp (ContinuousLinearMap.snd ℝ B F)) (t₀, 0) := by
    have hexp : η = fun p => ∑ k : Fin (Module.finrank ℝ F),
        (bF.repr p.2 k) • normalKillLinear (ω (p.1, 0)) (bF k) := by
      funext p
      have hsum : p.2 = ∑ k : Fin (Module.finrank ℝ F), (bF.repr p.2 k) • bF k :=
        (bF.sum_repr p.2).symm
      change normalKillLinear (ω (p.1, 0)) p.2 = _
      conv_lhs => rw [hsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => map_smul _ _ _
    have hsum_fd : HasFDerivAt
        (fun p : B × F => ∑ k : Fin (Module.finrank ℝ F),
          (bF.repr p.2 k) • normalKillLinear (ω (p.1, 0)) (bF k))
        (∑ k : Fin (Module.finrank ℝ F),
          (((bF.coord k).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ B F)).smulRight
            (normalKillLinear (ω (t₀, 0)) (bF k)))) (t₀, 0) := by
      refine HasFDerivAt.fun_sum fun k _ => ?_
      have hcoord_fd : HasFDerivAt (fun p : B × F => bF.repr p.2 k)
          ((bF.coord k).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ B F)) (t₀, 0) :=
        ((bF.coord k).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ B F)).hasFDerivAt
      have hval_cd : ContDiffAt ℝ CInf (fun p : B × F => normalKillLinear (ω (p.1, 0)) (bF k)) (t₀, 0) := by
        refine contDiffAt_alt_iff_basis fun u => ?_
        change ContDiffAt ℝ CInf (fun p : B × F =>
          ∑ S : Finset (Fin q), ((S.card + 1 : ℕ) : ℂ)⁻¹ *
            ω (p.1, 0) (Fin.cons ((0 : B), bF k) (splitVec S u))) (t₀, 0)
        refine ContDiffAt.sum fun S _ => contDiffAt_const.mul ?_
        have h0 : ContDiffAt ℝ CInf (fun p : B × F => (p.1, (0 : F))) (t₀, 0) :=
          contDiffAt_fst.prodMk contDiffAt_const
        exact (ContinuousAlternatingMap.apply ℝ (B × F) ℂ
          (Fin.cons ((0 : B), bF k) (splitVec S u))).contDiff.contDiffAt.comp (t₀, 0)
          (hω.comp (t₀, 0) h0)
      have hsm := hcoord_fd.smul (hval_cd.differentiableAt cInf_ne_zero).hasFDerivAt
      have h0r : bF.repr (0 : F) k = 0 := by simp
      simp only [h0r, zero_smul, zero_add] at hsm
      exact hsm
    have hclm_eq : (∑ k : Fin (Module.finrank ℝ F),
          (((bF.coord k).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ B F)).smulRight
            (normalKillLinear (ω (t₀, 0)) (bF k)))) =
        (normalKillLinear (ω (t₀, 0))).comp (ContinuousLinearMap.snd ℝ B F) := by
      apply ContinuousLinearMap.ext
      intro p
      simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply]
      change (∑ k : Fin (Module.finrank ℝ F),
          (bF.repr p.2 k) • normalKillLinear (ω (t₀, 0)) (bF k)) =
        normalKillLinear (ω (t₀, 0)) p.2
      have hsum : p.2 = ∑ k : Fin (Module.finrank ℝ F), (bF.repr p.2 k) • bF k :=
        (bF.sum_repr p.2).symm
      conv_rhs => rw [hsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]
    rw [hexp, ← hclm_eq]
    exact hsum_fd
  rw [extDeriv, hfd_η.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  exact normalKill_algebraic_id (ω (t₀, 0)) w

private lemma contDiff_compContinuousLinearMap_pair {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (m : ℕ) :
    ContDiff ℝ CInf
      (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) => p.1.compContinuousLinearMap p.2) := by
  let bE := Module.finBasis ℝ E
  let bF := Module.finBasis ℝ F
  let IdxE := Fin m → Fin (Module.finrank ℝ E)
  let evE : (E [⋀^Fin m]→L[ℝ] ℂ) →ₗ[ℝ] (IdxE → ℂ) :=
    { toFun := fun A idx => A (fun i => bE (idx i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hevE_inj : Function.Injective evE := by
    intro A₁ A₂ h
    apply ContinuousAlternatingMap.ext
    intro v
    have h1 : A₁.toMultilinearMap = A₂.toMultilinearMap :=
      Module.Basis.ext_multilinear (fun _ => bE) fun idx => congrFun h idx
    exact congrArg (fun M => M v) h1
  obtain ⟨L_lin, hL_lin⟩ := evE.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hevE_inj)
  let L : (IdxE → ℂ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℂ) := L_lin.toContinuousLinearMap
  have hL_left : ∀ A : E [⋀^Fin m]→L[ℝ] ℂ, L (evE A) = A := fun A =>
    LinearMap.congr_fun hL_lin A
  have hev_eq : ∀ (p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F)) (idx : IdxE),
      evE (p.1.compContinuousLinearMap p.2) idx =
        ∑ k : Fin m → Fin (Module.finrank ℝ F),
          (∏ i : Fin m, bF.repr (p.2 (bE (idx i))) (k i)) • p.1 (fun i => bF (k i)) := by
    intro p idx
    change p.1 (fun i => p.2 (bE (idx i))) = _
    have hexp : (fun i : Fin m => p.2 (bE (idx i))) =
        fun i => ∑ j : Fin (Module.finrank ℝ F), bF.repr (p.2 (bE (idx i))) j • bF j := by
      ext i
      exact (bF.sum_repr (p.2 (bE (idx i)))).symm
    rw [hexp]
    have hml := p.1.toMultilinearMap.map_sum_finset
      (fun i j => bF.repr (p.2 (bE (idx i))) j • bF j)
      (fun _ => (Finset.univ : Finset (Fin (Module.finrank ℝ F))))
    change p.1.toMultilinearMap (fun i => ∑ j ∈ Finset.univ, bF.repr (p.2 (bE (idx i))) j • bF j) = _
    rw [hml]
    have hpi_univ : (Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset (Fin (Module.finrank ℝ F)))) = Finset.univ := by
      ext k; simp
    rw [hpi_univ]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact p.1.toMultilinearMap.map_smul_univ (fun i => bF.repr (p.2 (bE (idx i))) (k i)) (fun i => bF (k i))
  have hcomp_smooth : ContDiff ℝ CInf
      (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) => evE (p.1.compContinuousLinearMap p.2)) := by
    rw [contDiff_pi]
    intro idx
    have heq_idx : (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) =>
        evE (p.1.compContinuousLinearMap p.2) idx) =
        fun p => ∑ k : Fin m → Fin (Module.finrank ℝ F),
          (∏ i : Fin m, bF.repr (p.2 (bE (idx i))) (k i)) • p.1 (fun i => bF (k i)) :=
      funext fun p => hev_eq p idx
    rw [heq_idx]
    refine ContDiff.sum fun k _ => ?_
    have hprod : ContDiff ℝ CInf (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) =>
        ∏ i ∈ (Finset.univ : Finset (Fin m)), bF.repr (p.2 (bE (idx i))) (k i)) := by
      classical
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simpa using (contDiff_const (c := (1 : ℝ)))
      | insert a s ha ih =>
        have hstep : (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) =>
            ∏ i ∈ insert a s, bF.repr (p.2 (bE (idx i))) (k i)) =
            fun p => bF.repr (p.2 (bE (idx a))) (k a) *
              ∏ i ∈ s, bF.repr (p.2 (bE (idx i))) (k i) := by
          ext p; exact Finset.prod_insert ha
        rw [hstep]
        let coord : F →L[ℝ] ℝ := (bF.coord (k a)).toContinuousLinearMap
        let ev_g : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (bE (idx a))
        exact ((coord.comp ev_g).contDiff.comp contDiff_snd).mul ih
    have hval : ContDiff ℝ CInf (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) =>
        p.1 (fun i => bF (k i))) :=
      (ContinuousAlternatingMap.apply ℝ F ℂ (fun i => bF (k i))).contDiff.comp contDiff_fst
    exact hprod.smul hval
  have heq : (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) => p.1.compContinuousLinearMap p.2) =
      fun p => L (evE (p.1.compContinuousLinearMap p.2)) := by
    ext p v; rw [hL_left]
  rw [heq]
  exact L.contDiff.comp hcomp_smooth

private lemma contDiffOn_fderiv_of_contDiffOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} (hU : IsOpen U) (hf : ContDiffOn ℝ CInf f U) :
    ContDiffOn ℝ CInf (fderiv ℝ f) U := by
  refine contDiffOn_infty.mpr fun r => ?_
  have hle : (((r : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) ≤ CInf := WithTop.coe_le_coe.mpr le_top
  have hr : ContDiffOn ℝ ((r : ℕ∞) + 1) f U := by
    simpa using hf.of_le hle
  exact (hr.fderivWithin hU.uniqueDiffOn (by simp)).congr fun u hu =>
    (fderivWithin_of_isOpen hU hu).symm

lemma extDeriv_real_smul_of_zero {n q : ℕ} {χ : HSpace n → ℝ} {η : AmbientForm (HSpace n) q}
    {z : HSpace n} (hχ : DifferentiableAt ℝ χ z) (hη : DifferentiableAt ℝ η z) (hη0 : η z = 0) :
    extDeriv (fun y => (χ y : ℂ) • η y) z = (χ z : ℂ) • extDeriv η z := by
  have hχc : DifferentiableAt ℝ (fun y => (χ y : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hχ
  have hfd : HasFDerivAt (fun y => (χ y : ℂ) • η y) ((χ z : ℂ) • fderiv ℝ η z) z := by
    have h1 := hχc.hasFDerivAt.smul hη.hasFDerivAt
    rw [hη0, ContinuousLinearMap.smulRight_zero, add_zero] at h1
    exact h1
  ext v
  rw [extDeriv, extDeriv, hfd.fderiv]
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Finset.smul_sum]

lemma normalKill_graph_local {n q : ℕ} [FiniteDimensional ℝ B] [FiniteDimensional ℝ F]
    (e : HSpace n ≃L[ℝ] B × F)
    {Φ : B → F} {U₀ : Set B} (hU₀ : IsOpen U₀) (hΦ : ContDiffOn ℝ CInf Φ U₀)
    {ω : AmbientForm (HSpace n) (q + 1)} (hω : ContDiff ℝ CInf ω) :
    let Ψ : HSpace n → B × F := fun z => ((e z).1, (e z).2 - Φ (e z).1)
    let Ψinv : B × F → HSpace n := fun p => e.symm (p.1, p.2 + Φ p.1)
    let ω_pb : B × F → (B × F) [⋀^Fin (q + 1)]→L[ℝ] ℂ :=
      fun p => (ω (Ψinv p)).compContinuousLinearMap (fderiv ℝ Ψinv p)
    let η_pb : B × F → (B × F) [⋀^Fin q]→L[ℝ] ℂ :=
      fun p => normalKillLinear (ω_pb (p.1, 0)) p.2
    let η_loc : AmbientForm (HSpace n) q :=
      fun z => (η_pb (Ψ z)).compContinuousLinearMap (fderiv ℝ Ψ z)
    (∀ z, (e z).1 ∈ U₀ → ContDiffAt ℝ CInf η_loc z) ∧
    (∀ z, (e z).1 ∈ U₀ → (e z).2 = Φ (e z).1 →
      η_loc z = 0 ∧
      ∀ v : Fin (q + 1) → HSpace n,
        extDeriv η_loc z v =
          ω z v - ω z (fun i => fderiv ℝ (fun t => e.symm (t, Φ t)) (e z).1 ((e (v i)).1))) := by
  intro Ψ Ψinv ω_pb η_pb η_loc
  have hU_BF : IsOpen {p : B × F | p.1 ∈ U₀} := hU₀.preimage continuous_fst
  have hU_H : IsOpen {z : HSpace n | (e z).1 ∈ U₀} :=
    hU₀.preimage (continuous_fst.comp e.continuous)
  have hΨ_cd : ∀ z, (e z).1 ∈ U₀ → ContDiffAt ℝ CInf Ψ z := by
    intro z hz
    have h1 : ContDiffAt ℝ CInf (fun w : HSpace n => (e w).1) z :=
      (ContinuousLinearMap.fst ℝ B F).contDiff.contDiffAt.comp z e.contDiff.contDiffAt
    have h2 : ContDiffAt ℝ CInf (fun w : HSpace n => (e w).2) z :=
      (ContinuousLinearMap.snd ℝ B F).contDiff.contDiffAt.comp z e.contDiff.contDiffAt
    have h3 : ContDiffAt ℝ CInf (fun w : HSpace n => Φ (e w).1) z :=
      (hΦ.contDiffAt (hU₀.mem_nhds hz)).comp z h1
    exact h1.prodMk (h2.sub h3)
  have hΨ_on : ContDiffOn ℝ CInf Ψ {z : HSpace n | (e z).1 ∈ U₀} := fun z hz =>
    (hΨ_cd z hz).contDiffWithinAt
  have hΨinv_cd : ∀ p : B × F, p.1 ∈ U₀ → ContDiffAt ℝ CInf Ψinv p := by
    intro p hp
    have h1 : ContDiffAt ℝ CInf (fun p' : B × F => p'.1) p := contDiffAt_fst
    have h2 : ContDiffAt ℝ CInf (fun p' : B × F => p'.2 + Φ p'.1) p :=
      contDiffAt_snd.add ((hΦ.contDiffAt (hU₀.mem_nhds hp)).comp p contDiffAt_fst)
    exact e.symm.contDiff.contDiffAt.comp p (h1.prodMk h2)
  have hΨinv_on : ContDiffOn ℝ CInf Ψinv {p : B × F | p.1 ∈ U₀} := fun p hp =>
    (hΨinv_cd p hp).contDiffWithinAt
  have hω_pb_cd : ∀ p : B × F, p.1 ∈ U₀ → ContDiffAt ℝ CInf ω_pb p := by
    intro p hp
    have hfd : ContDiffAt ℝ CInf (fderiv ℝ Ψinv) p :=
      (contDiffOn_fderiv_of_contDiffOn hU_BF hΨinv_on).contDiffAt (hU_BF.mem_nhds hp)
    have hωc : ContDiffAt ℝ CInf (fun p' => ω (Ψinv p')) p := hω.contDiffAt.comp p (hΨinv_cd p hp)
    exact (contDiff_compContinuousLinearMap_pair (E := B × F) (F := HSpace n) (q + 1)).contDiffAt.comp
      p (hωc.prodMk hfd)
  have hη_pb_cd : ∀ p : B × F, p.1 ∈ U₀ → ContDiffAt ℝ CInf η_pb p := fun p hp =>
    contDiffAt_normalKillLinear (p₀ := p) (hω_pb_cd (p.1, 0) hp)
  have hη_loc_cd : ∀ z, (e z).1 ∈ U₀ → ContDiffAt ℝ CInf η_loc z := by
    intro z hz
    have hfd : ContDiffAt ℝ CInf (fderiv ℝ Ψ) z :=
      (contDiffOn_fderiv_of_contDiffOn hU_H hΨ_on).contDiffAt (hU_H.mem_nhds hz)
    have hηc : ContDiffAt ℝ CInf (fun w => η_pb (Ψ w)) z :=
      (hη_pb_cd (Ψ z) hz).comp z (hΨ_cd z hz)
    exact (contDiff_compContinuousLinearMap_pair (E := HSpace n) (F := B × F) q).contDiffAt.comp
      z (hηc.prodMk hfd)
  refine ⟨hη_loc_cd, fun z hz hgraph => ?_⟩
  have hΨz : Ψ z = ((e z).1, 0) := by
    ext
    · rfl
    · simp [Ψ, hgraph]
  have hpb_res := extDeriv_normalKillPB_zero (q := q) (ω := ω_pb) (hω_pb_cd ((e z).1, 0) hz)
  have hη0 : η_loc z = 0 := by
    change (η_pb (Ψ z)).compContinuousLinearMap (fderiv ℝ Ψ z) = 0
    have hzero : η_pb ((e z).1, 0) = 0 := hpb_res.2.1
    rw [hΨz, hzero]
    ext v; simp
  refine ⟨hη0, fun v => ?_⟩
  have hpb := extDeriv_pullback (r := CInf) (ω := η_pb) (f := Ψ)
    ((hη_pb_cd (Ψ z) hz).differentiableAt cInf_ne_zero)
    (hΨ_cd z hz) minSmoothness_two_le_CInf
  change extDeriv (fun w => (η_pb (Ψ w)).compContinuousLinearMap (fderiv ℝ Ψ w)) z v = _
  rw [hpb]
  change extDeriv η_pb (Ψ z) (fun i => fderiv ℝ Ψ z (v i)) = _
  rw [hΨz, hpb_res.2.2]
  have hΨinv_z : Ψinv ((e z).1, 0) = z := by
    rw [← hΨz]; simp [Ψinv, Ψ]
  have hchain : (fderiv ℝ Ψinv ((e z).1, 0)).comp (fderiv ℝ Ψ z) = ContinuousLinearMap.id ℝ (HSpace n) := by
    have hd1 : HasFDerivAt Ψinv (fderiv ℝ Ψinv (Ψ z)) (Ψ z) :=
      ((hΨinv_cd (Ψ z) hz).differentiableAt cInf_ne_zero).hasFDerivAt
    have hd2 : HasFDerivAt Ψ (fderiv ℝ Ψ z) z :=
      ((hΨ_cd z hz).differentiableAt cInf_ne_zero).hasFDerivAt
    have hcomp := hd1.comp z hd2
    have hid : (Ψinv ∘ Ψ) = id := funext fun w => by simp [Ψinv, Ψ]
    rw [hid] at hcomp
    have := hcomp.unique (hasFDerivAt_id z)
    rwa [hΨz] at this
  have hfst_Ψ : ∀ u : HSpace n, (fderiv ℝ Ψ z u).1 = (e u).1 := by
    intro u
    have h1 : HasFDerivAt (fun w => (e w).1) ((ContinuousLinearMap.fst ℝ B F).comp e.toContinuousLinearMap) z :=
      (ContinuousLinearMap.fst ℝ B F).hasFDerivAt.comp z e.hasFDerivAt
    have h2 : HasFDerivAt (Prod.fst ∘ Ψ) ((ContinuousLinearMap.fst ℝ B F).comp (fderiv ℝ Ψ z)) z :=
      (ContinuousLinearMap.fst ℝ B F).hasFDerivAt.comp z
        ((hΨ_cd z hz).differentiableAt cInf_ne_zero).hasFDerivAt
    have hfun : (Prod.fst ∘ Ψ) = fun w => (e w).1 := rfl
    rw [hfun] at h2
    have heq := h2.unique h1
    exact congrArg (fun L : HSpace n →L[ℝ] B => L u) heq
  have htan_eq : ∀ b : B,
      fderiv ℝ Ψinv ((e z).1, 0) (b, (0 : F)) =
      fderiv ℝ (fun t => e.symm (t, Φ t)) (e z).1 b := by
    intro b
    let emb : B →L[ℝ] B × F := ContinuousLinearMap.inl ℝ B F
    have h1 : HasFDerivAt (fun t => Ψinv (emb t))
        ((fderiv ℝ Ψinv ((e z).1, 0)).comp emb) (e z).1 := by
      have hd : HasFDerivAt Ψinv (fderiv ℝ Ψinv (emb (e z).1)) (emb (e z).1) :=
        ((hΨinv_cd ((e z).1, 0) hz).differentiableAt cInf_ne_zero).hasFDerivAt
      exact hd.comp (e z).1 emb.hasFDerivAt
    have hfun : (fun t => Ψinv (emb t)) = fun t => e.symm (t, Φ t) := by
      funext t; simp [Ψinv, emb]
    rw [hfun] at h1
    rw [h1.fderiv]
    rfl
  change ω (Ψinv ((e z).1, 0)) (fun i => fderiv ℝ Ψinv ((e z).1, 0) (fderiv ℝ Ψ z (v i))) -
    ω (Ψinv ((e z).1, 0)) (fun i => fderiv ℝ Ψinv ((e z).1, 0) ((fderiv ℝ Ψ z (v i)).1, 0)) = _
  rw [hΨinv_z]
  congr 1
  · congr 1; funext i
    exact congrArg (fun L : HSpace n →L[ℝ] HSpace n => L (v i)) hchain
  · congr 1; funext i
    rw [hfst_Ψ (v i), htan_eq ((e (v i)).1)]

end NormalKill

end

end HodgeH3.Forms

/- -------------------------------------------------------------------------
   PART: H3_Mod1_PolyAlg
   ------------------------------------------------------------------------- -/

namespace HodgeH3.PolyAlg

open OMA.S_wp_hodge_conjecture HodgeH3.Forms
open Set Filter
open scoped BigOperators Classical Topology

noncomputable section

/- =========================================================================
   SECTION 1: REAL COORDINATE EQUIVALENCE & HERMITIAN COMPLEX FUNCTIONALS
   ========================================================================= -/

abbrev RealIdx (n : ℕ) := Coord n × Bool

def unpackLinear {n : ℕ} : HSpace n ≃ₗ[ℝ] (RealIdx n → ℝ) where
  toFun x a := if a.2 then (x a.1).im else (x a.1).re
  invFun v p := ⟨v (p, false), v (p, true)⟩
  left_inv x := by
    funext p
    exact Complex.eta (x p)
  right_inv v := by
    funext ⟨p, b⟩
    cases b <;> rfl
  map_add' x y := by
    funext ⟨p, b⟩
    cases b <;> simp
  map_smul' c x := by
    funext ⟨p, b⟩
    cases b <;> simp

def unpack {n : ℕ} : HSpace n ≃L[ℝ] (RealIdx n → ℝ) :=
  unpackLinear.toContinuousLinearEquiv

lemma unpack_apply_false {n : ℕ} (x : HSpace n) (p : Coord n) :
    unpack x (p, false) = (x p).re := rfl

lemma unpack_apply_true {n : ℕ} (x : HSpace n) (p : Coord n) :
    unpack x (p, true) = (x p).im := rfl

lemma unpack_symm_apply {n : ℕ} (v : RealIdx n → ℝ) (p : Coord n) :
    unpack.symm v p = ⟨v (p, false), v (p, true)⟩ := rfl

def realCoordCLM {n : ℕ} (a : RealIdx n) : HSpace n →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x =>
        if a.2 then (x a.1 - x (a.1.2, a.1.1)) / (2 * Complex.I)
        else (x a.1 + x (a.1.2, a.1.1)) / 2
      map_add' := fun x y => by
        cases a.2 <;> simp [add_div, sub_div] <;> ring
      map_smul' := fun c x => by
        cases a.2
        · simp only [Bool.false_eq_true, ↓reduceIte, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          ring
        · simp only [↓reduceIte, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          ring }

lemma projPt_herm {n : ℕ} (z : Fin (n + 1) → ℂ) (p : Coord n) :
    projPt z (p.2, p.1) = star (projPt z p) := by
  simp only [projPt]
  have hden : star (∑ j : Fin (n + 1), z j * star (z j)) =
      ∑ j : Fin (n + 1), z j * star (z j) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul, star_star, mul_comm]
  rw [star_div₀, star_mul, star_star, hden, mul_comm]

lemma realCoordCLM_eq_unpack_of_herm {n : ℕ} {x : HSpace n}
    (hherm : ∀ p : Coord n, x (p.2, p.1) = star (x p)) (a : RealIdx n) :
    realCoordCLM a x = ((unpack x a : ℝ) : ℂ) := by
  rcases a with ⟨p, b⟩
  cases b
  · change (x p + x (p.2, p.1)) / 2 = ((x p).re : ℂ)
    rw [hherm p, Complex.star_def, Complex.add_conj]
    push_cast
    ring
  · change (x p - x (p.2, p.1)) / (2 * Complex.I) = ((x p).im : ℂ)
    rw [hherm p, Complex.star_def, Complex.sub_conj]
    have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [hI]
    push_cast
    ring

/- =========================================================================
   SECTION 2: PROJECTIVE ALGEBRAIC SETS, COMPACTNESS & COLUMN TEST
   (Adapted under Apache 2.0 from merged OMA steps by @William7743 & @jangsa)
   ========================================================================= -/

lemma sum_mul_star_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  have hex : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  obtain ⟨i, hi⟩ := hex
  have hre : (∑ j : Fin (n + 1), z j * star (z j)).re =
      ∑ j : Fin (n + 1), Complex.normSq (z j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hpos : 0 < ∑ j : Fin (n + 1), Complex.normSq (z j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (z j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  intro h0
  rw [h0, Complex.zero_re] at hre
  linarith

lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPt z = projPt w ↔ ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  constructor
  · intro h
    have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    obtain ⟨j₀, hwj⟩ := hex
    have hNz : (∑ j, z j * star (z j)) ≠ 0 := sum_mul_star_ne_zero hz
    have hNw : (∑ j, w j * star (w j)) ≠ 0 := sum_mul_star_ne_zero hw
    have hdiag : z j₀ * star (z j₀) / (∑ j, z j * star (z j)) =
        w j₀ * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (j₀, j₀)
    have hzj : z j₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_div] at hdiag
      exact (div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hNw) hdiag.symm
    have hsz : star (z j₀) ≠ 0 := star_ne_zero.mpr hzj
    have hsw : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
    refine ⟨(star (w j₀) * ∑ j, z j * star (z j)) / (star (z j₀) * ∑ j, w j * star (w j)),
      div_ne_zero (mul_ne_zero hsw hNz) (mul_ne_zero hsz hNw), fun i => ?_⟩
    have hij : z i * star (z j₀) / (∑ j, z j * star (z j)) =
        w i * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (i, j₀)
    field_simp [hNz, hNw, hsz] at hij ⊢
    linear_combination hij
  · rintro ⟨α, hα, hzw⟩
    ext ⟨i, j⟩
    simp only [projPt]
    have hαs : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
    have hnum : z i * star (z j) = (α * star α) * (w i * star (w j)) := by
      rw [hzw i, hzw j, star_mul]; ring
    have hden : (∑ k, z k * star (z k)) = (α * star α) * ∑ k, w k * star (w k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hzw k, star_mul]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hαs]

lemma eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

lemma mvpoly_continuous_eval {ι : Type*} {K : Type*} [NormedField K] (p : MvPolynomial ι K) :
    Continuous (fun z : ι → K => MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    have : (fun z : ι → K => MvPolynomial.eval z (p + q)) =
        (fun z => MvPolynomial.eval z p + MvPolynomial.eval z q) :=
      funext fun z => map_add _ _ _
    rw [this]; exact hp.add hq
  | mul_X p i hp =>
    have : (fun z : ι → K => MvPolynomial.eval z (p * MvPolynomial.X i)) =
        (fun z => MvPolynomial.eval z p * z i) :=
      funext fun z => by rw [map_mul, MvPolynomial.eval_X]
    rw [this]; exact hp.mul (continuous_apply i)

lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n + 1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z; simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq (mvpoly_continuous_eval p.val) continuous_const
  have image : projPt '' (Metric.sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hs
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
      have hnz : a • z ≠ 0 := smul_ne_zero ha hz
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [Metric.mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact ((projPt_eq_iff hnz hz).mpr ⟨a, ha, fun _ => rfl⟩).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n + 1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (sum_mul_star_ne_zero nz)

def energy {ι : Type*} [Fintype ι] (z : ι → ℂ) : ℂ := ∑ i, z i * star (z i)

def col {n : ℕ} (x : HSpace n) (j : Fin (n + 1)) : Fin (n + 1) → ℂ := fun i => x (i, j)

def residual {n : ℕ} (x : HSpace n) (j : Fin (n + 1)) (a : Coord n) : ℂ :=
  x a * energy (col x j) - col x j a.1 * star (col x j a.2)

private lemma finitely_many_forms {n : ℕ} (S : Set (MvPolynomial (Fin (n + 1)) ℂ)) :
    ∃ T : Finset (MvPolynomial (Fin (n + 1)) ℂ), ↑T ⊆ S ∧
      ∀ z, (∀ p ∈ T, MvPolynomial.eval z p = 0) → ∀ p ∈ S, MvPolynomial.eval z p = 0 := by
  have hfg : (Ideal.span S).FG := isNoetherian_def.mp inferInstance _
  obtain ⟨T, ht, he⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (Fin (n + 1)) ℂ) S).mp hfg
  refine ⟨T, ht, ?_⟩
  intro z hz
  have hh : Ideal.span S ≤ RingHom.ker (MvPolynomial.eval z) := by
    rw [show Ideal.span S = Ideal.span (↑T : Set (MvPolynomial (Fin (n + 1)) ℂ)) from he]
    exact Ideal.span_le.mpr fun p hp => hz p hp
  exact fun _ hp => hh (Ideal.subset_span hp)

private lemma energy_proj {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    energy (projPt z) = 1 := by
  let D := ∑ i, z i * star (z i)
  have hd : D ≠ 0 := sum_mul_star_ne_zero hz
  have he (a : Coord n) : projPt z a * star (projPt z a) =
      z a.1 * star (z a.1) * (z a.2 * star (z a.2)) / (D * star D) := by
    change z a.1 * star (z a.2) / D * star (z a.1 * star (z a.2) / D) = _
    rw [star_div₀, star_mul, star_star, div_mul_div_comm]
    ring
  unfold energy
  simp_rw [he]
  rw [← Finset.sum_div, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hstar : star D = D := by
    unfold D
    simp only [star_sum, star_mul, star_star]
  change D * D / (D * star D) = _
  rw [hstar, div_self (mul_ne_zero hd hd)]

private lemma col_proj {n : ℕ} (z : Fin (n + 1) → ℂ) (j : Fin (n + 1)) :
    ∃ c : ℂ, col (projPt z) j = c • z := by
  refine ⟨star (z j) / energy z, ?_⟩
  funext i
  simp only [col, projPt, Pi.smul_apply, smul_eq_mul, energy]
  ring

private lemma residual_proj {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0)
    (j : Fin (n + 1)) (a : Coord n) :
    residual (projPt z) j a = 0 := by
  unfold residual
  by_cases hc : col (projPt z) j = 0
  · simp [hc, energy]
  obtain ⟨c, he⟩ := col_proj z j
  have hne : c ≠ 0 := fun h => hc (by rw [he, h, zero_smul])
  have hp := (projPt_eq_iff hc hz).mpr ⟨c, hne, fun i => by rw [he]; rfl⟩
  have hq := congrFun hp a
  change col (projPt z) j a.1 * star (col (projPt z) j a.2) / energy (col (projPt z) j)
    = projPt z a at hq
  exact sub_eq_zero.mpr ((div_eq_iff (sum_mul_star_ne_zero hc)).mp hq).symm

theorem column_test {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    ∃ T : Finset (MvPolynomial (Fin (n + 1)) ℂ), ∀ x, x ∈ X ↔ energy x = 1 ∧
      (∀ j a, residual x j a = 0) ∧
      ∀ j, ∀ p ∈ T, MvPolynomial.eval (col x j) p = 0 := by
  obtain ⟨S, hom, mem⟩ := h
  obtain ⟨T, ht, he⟩ := finitely_many_forms S
  refine ⟨T, fun x => ?_⟩
  rw [mem]
  constructor
  · rintro ⟨z, hz, rfl, hp⟩
    refine ⟨energy_proj hz, residual_proj hz, fun j p hpt => ?_⟩
    obtain ⟨c, hc⟩ := col_proj z j
    obtain ⟨d, hd⟩ := hom p (ht hpt)
    rw [hc, eval_smul hd, hp p (ht hpt), mul_zero]
  rintro ⟨hs, hr, hp⟩
  have hn : ∃ j, col x j ≠ 0 := by
    by_contra h₀
    push Not at h₀
    have hx : x = 0 := funext fun a => congrFun (h₀ a.2) a.1
    simp [hx, energy] at hs
  obtain ⟨j, hj⟩ := hn
  refine ⟨col x j, hj, ?_, he _ (hp j)⟩
  funext a
  exact (div_eq_iff (sum_mul_star_ne_zero hj)).mpr (sub_eq_zero.mp (hr j a)).symm

/- =========================================================================
   SECTION 3: REAL POLYNOMIAL IDEALS & REAL-ALGEBRAICITY OF X
   ========================================================================= -/

def realPoly (n : ℕ) := MvPolynomial (RealIdx n) ℝ

-- Cleaner direct definitions of real and imaginary parts of a complex MvPolynomial
def mvRe {ι : Type*} (p : MvPolynomial ι ℂ) : MvPolynomial ι ℝ :=
  ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d).re

def mvIm {ι : Type*} (p : MvPolynomial ι ℂ) : MvPolynomial ι ℝ :=
  ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d).im

lemma mvRe_coeff {ι : Type*} (p : MvPolynomial ι ℂ) (d : ι →₀ ℕ) :
    (mvRe p).coeff d = (p.coeff d).re := by
  unfold mvRe
  rw [MvPolynomial.coeff_sum]
  by_cases hd : d ∈ p.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hne; simp [MvPolynomial.coeff_monomial, hne]
    · intro h; exact absurd hd h
  · have hp0 : p.coeff d = 0 := by simpa [MvPolynomial.mem_support_iff] using hd
    rw [hp0, Complex.zero_re]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ≠ d := fun h => hd (h ▸ hb)
    simp [MvPolynomial.coeff_monomial, hne]

lemma mvIm_coeff {ι : Type*} (p : MvPolynomial ι ℂ) (d : ι →₀ ℕ) :
    (mvIm p).coeff d = (p.coeff d).im := by
  unfold mvIm
  rw [MvPolynomial.coeff_sum]
  by_cases hd : d ∈ p.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hne; simp [MvPolynomial.coeff_monomial, hne]
    · intro h; exact absurd hd h
  · have hp0 : p.coeff d = 0 := by simpa [MvPolynomial.mem_support_iff] using hd
    rw [hp0, Complex.zero_im]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ≠ d := fun h => hd (h ▸ hb)
    simp [MvPolynomial.coeff_monomial, hne]

lemma map_ofReal_mvRe_add_I_mvIm {ι : Type*} (p : MvPolynomial ι ℂ) :
    MvPolynomial.map Complex.ofRealHom (mvRe p) +
      MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom (mvIm p) = p := by
  ext d
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map, mvRe_coeff, mvIm_coeff]
  change ((p.coeff d).re : ℂ) + Complex.I * ((p.coeff d).im : ℂ) = p.coeff d
  rw [mul_comm]
  exact Complex.re_add_im (p.coeff d)

lemma algHom_aeval {K σ A B : Type*} [CommSemiring K] [CommSemiring A] [CommSemiring B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (f : σ → A) (p : MvPolynomial σ K) :
    φ (MvPolynomial.aeval f p) = MvPolynomial.aeval (φ ∘ f) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

lemma eval_map_ofReal {ι : Type*} (r : MvPolynomial ι ℝ) (v : ι → ℝ) :
    MvPolynomial.eval (fun i => (v i : ℂ)) (MvPolynomial.map Complex.ofRealHom r) =
      ((MvPolynomial.eval v r : ℝ) : ℂ) := by
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

lemma eval_complex_of_real_args {ι : Type*} (p : MvPolynomial ι ℂ) (v : ι → ℝ) :
    MvPolynomial.eval (fun i => (v i : ℂ)) p =
      ((MvPolynomial.eval v (mvRe p) : ℝ) : ℂ) +
      Complex.I * ((MvPolynomial.eval v (mvIm p) : ℝ) : ℂ) := by
  conv_lhs => rw [← map_ofReal_mvRe_add_I_mvIm p]
  rw [map_add, map_mul, MvPolynomial.eval_C, eval_map_ofReal, eval_map_ofReal]

-- Lift a complex MvPolynomial in Fin (n+1) variables evaluated on `col x j`
-- into a complex MvPolynomial in `RealIdx n` evaluated on `fun a => (unpack x a : ℂ)`.
def entryComplexPoly {n : ℕ} (a : Coord n) : MvPolynomial (RealIdx n) ℂ :=
  MvPolynomial.X (a, false) + MvPolynomial.C Complex.I * MvPolynomial.X (a, true)

def entryConjComplexPoly {n : ℕ} (a : Coord n) : MvPolynomial (RealIdx n) ℂ :=
  MvPolynomial.X (a, false) - MvPolynomial.C Complex.I * MvPolynomial.X (a, true)

lemma eval_entryComplexPoly {n : ℕ} (x : HSpace n) (a : Coord n) :
    MvPolynomial.eval (fun r : RealIdx n => (unpack x r : ℂ)) (entryComplexPoly a) = x a := by
  simp only [entryComplexPoly, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
    unpack_apply_false, unpack_apply_true]
  rw [mul_comm]
  exact Complex.re_add_im (x a)

lemma eval_entryConjComplexPoly {n : ℕ} (x : HSpace n) (a : Coord n) :
    MvPolynomial.eval (fun r : RealIdx n => (unpack x r : ℂ)) (entryConjComplexPoly a) =
      star (x a) := by
  simp only [entryConjComplexPoly, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
    unpack_apply_false, unpack_apply_true, Complex.star_def]
  apply Complex.ext <;> simp

def energyPoly (n : ℕ) : MvPolynomial (RealIdx n) ℂ :=
  ∑ a : Coord n, entryComplexPoly a * entryConjComplexPoly a - 1

def residualPoly {n : ℕ} (j : Fin (n + 1)) (a : Coord n) : MvPolynomial (RealIdx n) ℂ :=
  entryComplexPoly a * (∑ i : Fin (n + 1), entryComplexPoly (i, j) * entryConjComplexPoly (i, j)) -
    entryComplexPoly (a.1, j) * entryConjComplexPoly (a.2, j)

def colEvalPoly {n : ℕ} (j : Fin (n + 1)) (p : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial (RealIdx n) ℂ :=
  MvPolynomial.aeval (fun i : Fin (n + 1) => entryComplexPoly (i, j)) p

lemma eval_energyPoly {n : ℕ} (x : HSpace n) :
    MvPolynomial.eval (fun r : RealIdx n => (unpack x r : ℂ)) (energyPoly n) = energy x - 1 := by
  simp only [energyPoly, energy, map_sub, map_sum, map_mul, map_one,
    eval_entryComplexPoly, eval_entryConjComplexPoly]

lemma eval_residualPoly {n : ℕ} (x : HSpace n) (j : Fin (n + 1)) (a : Coord n) :
    MvPolynomial.eval (fun r : RealIdx n => (unpack x r : ℂ)) (residualPoly j a) =
      residual x j a := by
  simp only [residualPoly, residual, col, energy, map_sub, map_mul, map_sum,
    eval_entryComplexPoly, eval_entryConjComplexPoly]

lemma eval_colEvalPoly {n : ℕ} (x : HSpace n) (j : Fin (n + 1))
    (p : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial.eval (fun r : RealIdx n => (unpack x r : ℂ)) (colEvalPoly j p) =
      MvPolynomial.eval (col x j) p := by
  unfold colEvalPoly
  rw [← MvPolynomial.aeval_eq_eval, algHom_aeval]
  have hfn : ((MvPolynomial.aeval (fun r : RealIdx n => (unpack x r : ℂ))) ∘
      fun i : Fin (n + 1) => entryComplexPoly (i, j)) = col x j := by
    funext i
    simp only [Function.comp_apply, MvPolynomial.aeval_eq_eval]
    exact eval_entryComplexPoly x (i, j)
  rw [hfn, MvPolynomial.aeval_eq_eval]

def realZeroLocus {n : ℕ} (I : Ideal (MvPolynomial (RealIdx n) ℝ)) : Set (HSpace n) :=
  {x | ∀ f ∈ I, MvPolynomial.eval (unpack x) f = 0}

def realVanishingIdeal {n : ℕ} (S : Set (HSpace n)) : Ideal (MvPolynomial (RealIdx n) ℝ) :=
  { carrier := {f | ∀ x ∈ S, MvPolynomial.eval (unpack x) f = 0}
    add_mem' := fun ha hb x hx => by rw [map_add, ha x hx, hb x hx, add_zero]
    zero_mem' := fun _ _ => map_zero _
    smul_mem' := fun _ _ hf x hx => by
      simp only [smul_eq_mul, map_mul, hf x hx, mul_zero] }

lemma isClosed_realZeroLocus {n : ℕ} (I : Ideal (MvPolynomial (RealIdx n) ℝ)) :
    IsClosed (realZeroLocus I) := by
  have heq : realZeroLocus I = ⋂ f : I, {x : HSpace n | MvPolynomial.eval (unpack x) f.val = 0} := by
    ext x; simp [realZeroLocus]
  rw [heq]
  exact isClosed_iInter fun f =>
    isClosed_eq ((mvpoly_continuous_eval f.val).comp unpack.continuous) continuous_const

lemma subset_realZeroLocus_vanishing {n : ℕ} (S : Set (HSpace n)) :
    S ⊆ realZeroLocus (realVanishingIdeal S) :=
  fun x hx _ hf => hf x hx

lemma realZeroLocus_anti {n : ℕ} {I J : Ideal (MvPolynomial (RealIdx n) ℝ)} (h : I ≤ J) :
    realZeroLocus J ⊆ realZeroLocus I :=
  fun _ hx f hf => hx f (h hf)

lemma realZeroLocus_vanishing_subset_of_projAlg {n : ℕ} {X W' : Set (HSpace n)}
    (hX : ProjAlg n X) (hWX : W' ⊆ X) :
    realZeroLocus (realVanishingIdeal W') ⊆ X := by
  obtain ⟨T, hT⟩ := column_test hX
  intro x hx
  have hzero_c : ∀ q : MvPolynomial (RealIdx n) ℂ,
      (∀ y ∈ W', MvPolynomial.eval (fun r => (unpack y r : ℂ)) q = 0) →
      MvPolynomial.eval (fun r => (unpack x r : ℂ)) q = 0 := by
    intro q hq
    have hre_mem : mvRe q ∈ realVanishingIdeal W' := fun y hy => by
      have h1 := hq y hy
      rw [eval_complex_of_real_args] at h1
      have hre := congrArg Complex.re h1
      simpa using hre
    have him_mem : mvIm q ∈ realVanishingIdeal W' := fun y hy => by
      have h1 := hq y hy
      rw [eval_complex_of_real_args] at h1
      have him := congrArg Complex.im h1
      simpa using him
    rw [eval_complex_of_real_args, hx (mvRe q) hre_mem, hx (mvIm q) him_mem]
    simp
  rw [hT]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hzero_c (energyPoly n) fun y hy => by
      rw [eval_energyPoly, ((hT y).mp (hWX hy)).1, sub_self]
    rw [eval_energyPoly] at h1
    exact sub_eq_zero.mp h1
  · intro j a
    have h1 := hzero_c (residualPoly j a) fun y hy => by
      rw [eval_residualPoly]
      exact ((hT y).mp (hWX hy)).2.1 j a
    rwa [eval_residualPoly] at h1
  · intro j p hp
    have h1 := hzero_c (colEvalPoly j p) fun y hy => by
      rw [eval_colEvalPoly]
      exact ((hT y).mp (hWX hy)).2.2 j p hp
    rwa [eval_colEvalPoly] at h1

/- Real vanishing ideal is real: a^2 + b^2 ∈ I(W') → a ∈ I(W') ∧ b ∈ I(W'). -/
lemma realVanishingIdeal_sum_sq {n : ℕ} (S : Set (HSpace n))
    {a b : MvPolynomial (RealIdx n) ℝ} (h : a ^ 2 + b ^ 2 ∈ realVanishingIdeal S) :
    a ∈ realVanishingIdeal S ∧ b ∈ realVanishingIdeal S := by
  constructor <;> intro x hx
  · have h0 := h x hx
    rw [map_add, map_pow, map_pow] at h0
    nlinarith [sq_nonneg (MvPolynomial.eval (unpack x) a),
      sq_nonneg (MvPolynomial.eval (unpack x) b)]
  · have h0 := h x hx
    rw [map_add, map_pow, map_pow] at h0
    nlinarith [sq_nonneg (MvPolynomial.eval (unpack x) a),
      sq_nonneg (MvPolynomial.eval (unpack x) b)]

/- =========================================================================
   SECTION 4: TRANSCENDENCE DEGREE BOUND & PRIME DROP LEMMA
   ========================================================================= -/

def TrDegLe (K A : Type*) [Field K] [CommRing A] [Algebra K A] (d : ℕ) : Prop :=
  ∀ f : Fin (d + 1) → A, ¬ AlgebraicIndependent K f

lemma trDegLe_mono {K A : Type*} [Field K] [CommRing A] [Algebra K A] {d₁ d₂ : ℕ}
    (h : d₁ ≤ d₂) (hd : TrDegLe K A d₁) : TrDegLe K A d₂ := by
  intro f hf
  apply hd (fun i : Fin (d₁ + 1) => f ⟨i.val, by omega⟩)
  exact hf.comp (fun i : Fin (d₁ + 1) => ⟨i.val, by omega⟩)
    (fun i j hij => Fin.ext (congrArg (fun x : Fin (d₂ + 1) => x.val) hij))

lemma trDegLe_of_algHom_surj {K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {d : ℕ} (φ : A →ₐ[K] B) (hsurj : Function.Surjective φ)
    (hd : TrDegLe K A d) : TrDegLe K B d := by
  intro f hf
  choose g hg using fun i : Fin (d + 1) => hsurj (f i)
  apply hd g
  have hcomp : f = φ ∘ g := funext fun i => (hg i).symm
  rw [hcomp] at hf
  rw [algebraicIndependent_iff] at hf ⊢
  intro p hp
  apply hf p
  rw [← algHom_aeval, hp, map_zero]

lemma trDegLe_of_algHom_inj {K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {d : ℕ} (φ : A →ₐ[K] B) (hinj : Function.Injective φ)
    (hd : TrDegLe K B d) : TrDegLe K A d := by
  intro f hf
  apply hd (φ ∘ f)
  rw [algebraicIndependent_iff] at hf ⊢
  intro p hp
  apply hf p
  apply hinj
  rw [map_zero, ← hp]
  exact algHom_aeval φ f p

private lemma eval₂_finSuccEquiv_eq {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {m : ℕ} (a₀ : A) (u : Fin m → A) (p : MvPolynomial (Fin (m + 1)) K) :
    Polynomial.eval₂AlgHom (MvPolynomial.aeval u) a₀ (fun _ => Commute.all _ _)
      (MvPolynomial.finSuccEquiv K m p) = MvPolynomial.aeval (Fin.cons a₀ u) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    simp only [AlgHom.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X p₁ i h₁ =>
    rw [map_mul, map_mul, map_mul, h₁]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_X,
        MvPolynomial.aeval_X, Fin.cons_zero]
    · rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_C,
        AlgHom.coe_toRingHom, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Fin.cons_succ]

lemma trDegLe_drop_of_prime_lt {K σ : Type*} [Field K]
    {P Q : Ideal (MvPolynomial σ K)} [P.IsPrime] [Q.IsPrime] (hPQ : P < Q)
    {d : ℕ} (hd : TrDegLe K (MvPolynomial σ K ⧸ P) d) :
    1 ≤ d ∧ TrDegLe K (MvPolynomial σ K ⧸ Q) (d - 1) := by
  have hex : ∃ g ∈ Q, g ∉ P := SetLike.exists_of_lt hPQ
  obtain ⟨g, hgQ, hgP⟩ := hex
  let πPQ : (MvPolynomial σ K ⧸ P) →ₐ[K] (MvPolynomial σ K ⧸ Q) :=
    Ideal.Quotient.liftₐ P (Ideal.Quotient.mkₐ K Q) (fun a ha =>
      (Ideal.Quotient.eq_zero_iff_mem).mpr (hPQ.le ha))
  have hπPQ_mk : ∀ a : MvPolynomial σ K, πPQ (Ideal.Quotient.mk P a) = Ideal.Quotient.mk Q a :=
    fun _ => rfl
  have hgP_ne : Ideal.Quotient.mk P g ≠ 0 := by
    intro h0; exact hgP ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  have hgQ_eq : Ideal.Quotient.mk Q g = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hgQ
  cases d with
  | zero =>
    exfalso
    have hdep : ¬ AlgebraicIndependent K (fun _ : Fin 1 => Ideal.Quotient.mk P g) := hd _
    rw [algebraicIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨F, hF0, hFne⟩ := hdep
    let e0 : MvPolynomial (Fin 1) K ≃ₐ[K] Polynomial K :=
      (MvPolynomial.finSuccEquiv K 0).trans (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv K (Fin 0)))
    let q : Polynomial K := e0 F
    have hq_ne : q ≠ 0 := fun h => hFne (e0.injective (by simpa [q] using h))
    have hq_eval : Polynomial.aeval (Ideal.Quotient.mk P g) q = 0 := by
      have hcomm : ∀ p : MvPolynomial (Fin 1) K,
          Polynomial.aeval (Ideal.Quotient.mk P g) (e0 p) =
            MvPolynomial.aeval (fun _ : Fin 1 => Ideal.Quotient.mk P g) p := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C c =>
          rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
          simp
        | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | mul_X p₁ i h₁ =>
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          rw [map_mul, map_mul, map_mul, h₁]
          congr 1
          simp [e0, MvPolynomial.finSuccEquiv_X_zero]
      rw [hcomm F, hF0]
    -- Factor out minimal degree polynomial vanishing at `mk P g`
    have hex_deg0 : ∃ k, ∃ r : Polynomial K, r ≠ 0 ∧ r.natDegree = k ∧
        Polynomial.aeval (Ideal.Quotient.mk P g) r = 0 :=
      ⟨q.natDegree, q, hq_ne, rfl, hq_eval⟩
    obtain ⟨r, hr_ne, hr_deg, hr_eval⟩ := Nat.find_spec hex_deg0
    have hr0_ne : r.coeff 0 ≠ 0 := by
      intro hc0
      have hdvd : Polynomial.X ∣ r := Polynomial.X_dvd_iff.mpr hc0
      obtain ⟨r₁, hr₁⟩ := hdvd
      have hr₁_ne : r₁ ≠ 0 := fun h => hr_ne (by simp [hr₁, h])
      have hr₁_eval : Polynomial.aeval (Ideal.Quotient.mk P g) r₁ = 0 := by
        rw [hr₁, map_mul, Polynomial.aeval_X] at hr_eval
        exact (mul_eq_zero.mp hr_eval).resolve_left hgP_ne
      have hr₁_lt : r₁.natDegree < Nat.find hex_deg0 := by
        have hdeg := Polynomial.natDegree_X_mul hr₁_ne
        rw [← hr₁, hr_deg] at hdeg
        omega
      exact Nat.find_min hex_deg0 hr₁_lt ⟨r₁, hr₁_ne, rfl, hr₁_eval⟩
    have hproj := congrArg πPQ hr_eval
    rw [map_zero, ← Polynomial.aeval_algHom_apply πPQ] at hproj
    have hzero : πPQ (Ideal.Quotient.mk P g) = 0 := by rw [hπPQ_mk, hgQ_eq]
    rw [hzero, Polynomial.aeval_def, Polynomial.eval₂_at_zero] at hproj
    have h1 : (algebraMap K (MvPolynomial σ K ⧸ Q)) 1 = 0 := by
      have : (algebraMap K (MvPolynomial σ K ⧸ Q)) ((r.coeff 0)⁻¹ * r.coeff 0) = 0 := by
        rw [map_mul, hproj, mul_zero]
      rwa [inv_mul_cancel₀ hr0_ne] at this
    rw [map_one] at h1
    exact zero_ne_one h1.symm
  | succ d' =>
    refine ⟨Nat.succ_pos d', ?_⟩
    change TrDegLe K (MvPolynomial σ K ⧸ Q) d'
    intro u hu
    choose a ha using fun i : Fin (d' + 1) => Ideal.Quotient.mk_surjective (u i)
    let uP : Fin (d' + 1) → MvPolynomial σ K ⧸ P := fun i => Ideal.Quotient.mk P (a i)
    have hπu : ∀ i, πPQ (uP i) = u i := fun i => by rw [hπPQ_mk, ha i]
    have hdep : ¬ AlgebraicIndependent K (Fin.cons (Ideal.Quotient.mk P g) uP) := hd _
    rw [algebraicIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨F, hF0, hFne⟩ := hdep
    let evalPoly : Polynomial (MvPolynomial (Fin (d' + 1)) K) →ₐ[K] (MvPolynomial σ K ⧸ P) :=
      Polynomial.eval₂AlgHom (MvPolynomial.aeval uP) (Ideal.Quotient.mk P g)
        (fun _ => Commute.all _ _)
    have hq_ne : MvPolynomial.finSuccEquiv K (d' + 1) F ≠ 0 :=
      fun h => hFne ((MvPolynomial.finSuccEquiv K (d' + 1)).injective (by simpa using h))
    have hq_eval : evalPoly (MvPolynomial.finSuccEquiv K (d' + 1) F) = 0 := by
      rw [eval₂_finSuccEquiv_eq, hF0]
    have hex_deg : ∃ k, ∃ r : Polynomial (MvPolynomial (Fin (d' + 1)) K),
        r ≠ 0 ∧ r.natDegree = k ∧ evalPoly r = 0 :=
      ⟨(MvPolynomial.finSuccEquiv K (d' + 1) F).natDegree,
        MvPolynomial.finSuccEquiv K (d' + 1) F, hq_ne, rfl, hq_eval⟩
    obtain ⟨r, hr_ne, hr_deg, hr_eval⟩ := Nat.find_spec hex_deg
    have hr0_ne : r.coeff 0 ≠ 0 := by
      intro hc0
      obtain ⟨r₁, hr₁⟩ := Polynomial.X_dvd_iff.mpr hc0
      have hr₁_ne : r₁ ≠ 0 := fun h => hr_ne (by simp [hr₁, h])
      have hr₁_eval : evalPoly r₁ = 0 := by
        rw [hr₁, map_mul] at hr_eval
        have hX : evalPoly Polynomial.X = Ideal.Quotient.mk P g := by
          simp [evalPoly]
        rw [hX] at hr_eval
        exact (mul_eq_zero.mp hr_eval).resolve_left hgP_ne
      have hr₁_lt : r₁.natDegree < Nat.find hex_deg := by
        have hdeg := Polynomial.natDegree_X_mul hr₁_ne
        rw [← hr₁, hr_deg] at hdeg
        omega
      exact Nat.find_min hex_deg hr₁_lt ⟨r₁, hr₁_ne, rfl, hr₁_eval⟩
    -- Project `evalPoly r = 0` via `πPQ` to `MvPolynomial σ K ⧸ Q`
    have hproj : πPQ (evalPoly r) = 0 := by rw [hr_eval, map_zero]
    have hproj_eq : πPQ (evalPoly r) = MvPolynomial.aeval u (r.coeff 0) := by
      unfold evalPoly
      rw [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_eq_sum_range, map_sum]
      rw [Finset.sum_eq_single 0]
      · simp only [pow_zero, mul_one, AlgHom.coe_toRingHom]
        rw [algHom_aeval]
        congr 2
        funext i
        exact hπu i
      · intro b _ hb0
        rw [map_mul, map_pow, hπPQ_mk, hgQ_eq, zero_pow hb0, mul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    rw [hproj_eq] at hproj
    exact hr0_ne (algebraicIndependent_iff.mp hu (r.coeff 0) hproj)

/- =========================================================================
   SECTION 5: AVOIDING FINITELY MANY PROPER SUBSPACES OVER ℂ & SMALL SUPPORT
   ========================================================================= -/

lemma exists_not_mem_biUnion_proper_subspace {E : Type*} [AddCommGroup E] [Module ℂ E]
    (S : Finset (Submodule ℂ E)) (hS : ∀ V ∈ S, V ≠ ⊤) :
    ∃ x : E, ∀ V ∈ S, x ∉ V := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert W S hW ih =>
    obtain ⟨x, hx⟩ := ih fun V hV => hS V (Finset.mem_insert_of_mem hV)
    by_cases hxW : x ∈ W
    · have hWne : W ≠ ⊤ := hS W (Finset.mem_insert_self W S)
      have hex_y : ∃ y : E, y ∉ W := by
        by_contra hall; push Not at hall
        exact hWne (eq_top_iff.mpr fun z _ => hall z)
      obtain ⟨y, hy⟩ := hex_y
      -- For each V ∈ S, at most one t : ℂ has x + t • y ∈ V
      let bad (V : Submodule ℂ E) : Set ℂ := {t : ℂ | x + t • y ∈ V}
      have hbad_sub : ∀ V ∈ S, (bad V).Subsingleton := by
        intro V hV t₁ ht₁ t₂ ht₂
        by_contra hne
        have hdiff : (t₁ - t₂) • y ∈ V := by
          have h1 : (x + t₁ • y) - (x + t₂ • y) ∈ V := V.sub_mem ht₁ ht₂
          simpa [sub_smul] using h1
        have hyV : y ∈ V := by
          have := V.smul_mem (t₁ - t₂)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
        have hxV : x ∈ V := by
          have := V.sub_mem ht₁ (V.smul_mem t₁ hyV)
          simpa using this
        exact hx V hV hxV
      have hfin : (⋃ V ∈ S, bad V).Finite :=
        S.finite_toSet.biUnion fun V hV => (hbad_sub V hV).finite
      have hex_t : ∃ t : ℂ, t ≠ 0 ∧ t ∉ ⋃ V ∈ S, bad V := by
        have hfin' : ({(0 : ℂ)} ∪ ⋃ V ∈ S, bad V).Finite := (Set.finite_singleton 0).union hfin
        obtain ⟨t, _, ht⟩ := Set.Infinite.exists_notMem_finite Set.infinite_univ hfin'
        exact ⟨t, fun h0 => ht (Or.inl h0), fun hmem => ht (Or.inr hmem)⟩
      obtain ⟨t, ht0, ht_not⟩ := hex_t
      refine ⟨x + t • y, fun V hV => ?_⟩
      rcases Finset.mem_insert.mp hV with rfl | hVS
      · intro hmem
        have hty : t • y ∈ V := by
          have := V.sub_mem hmem hxW
          simpa using this
        have hyW : y ∈ V := by
          have := V.smul_mem t⁻¹ hty
          rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul] at this
        exact hy hyW
      · intro hmem
        exact ht_not (Set.mem_biUnion hVS hmem)
    · refine ⟨x, fun V hV => ?_⟩
      rcases Finset.mem_insert.mp hV with rfl | hVS
      · exact hxW
      · exact hx V hVS

def HomPrimeTrDegLe (n k : ℕ) (Q : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) : Prop :=
  Q.IsPrime ∧
  (∃ S : Set (MvPolynomial (Fin (n + 1)) ℂ),
    (∀ f ∈ S, ∃ e : ℕ, f.IsHomogeneous e) ∧ Q = Ideal.span S) ∧
  TrDegLe ℂ (MvPolynomial (Fin (n + 1)) ℂ ⧸ Q) (k + 1)

def projZeroLocus {n : ℕ} (Q : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) : Set (HSpace n) :=
  {x | ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x ∧ ∀ f ∈ Q, MvPolynomial.eval z f = 0}

lemma projAlg_empty (n : ℕ) : ProjAlg n ∅ := by
  refine ⟨{1}, fun f hf => ?_, fun x => ?_⟩
  · rw [Set.mem_singleton_iff.mp hf]; exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · simp

lemma projAlg_inter {n : ℕ} {A B : Set (HSpace n)} (hA : ProjAlg n A) (hB : ProjAlg n B) :
    ProjAlg n (A ∩ B) := by
  obtain ⟨SA, homA, descA⟩ := hA
  obtain ⟨SB, homB, descB⟩ := hB
  refine ⟨SA ∪ SB, fun f hf => hf.elim (homA f) (homB f), fun x => ?_⟩
  constructor
  · rintro ⟨hxA, hxB⟩
    obtain ⟨z, hz, rfl, hzA⟩ := (descA x).mp hxA
    obtain ⟨w, hw, hpw, hwB⟩ := (descB (projPt z)).mp hxB
    obtain ⟨α, hα, hzw⟩ := (projPt_eq_iff hz hw).mp hpw.symm
    refine ⟨z, hz, rfl, fun f hf => ?_⟩
    rcases hf with hfA | hfB
    · exact hzA f hfA
    · obtain ⟨e, he⟩ := homB f hfB
      have hsm : z = α • w := funext hzw
      rw [hsm, eval_smul he, hwB f hfB, mul_zero]
  · rintro ⟨z, hz, rfl, hzAB⟩
    exact ⟨(descA _).mpr ⟨z, hz, rfl, fun f hf => hzAB f (Or.inl hf)⟩,
      (descB _).mpr ⟨z, hz, rfl, fun f hf => hzAB f (Or.inr hf)⟩⟩

lemma projAlg_union {n : ℕ} {A B : Set (HSpace n)} (hA : ProjAlg n A) (hB : ProjAlg n B) :
    ProjAlg n (A ∪ B) := by
  obtain ⟨SA, homA, descA⟩ := hA
  obtain ⟨SB, homB, descB⟩ := hB
  refine ⟨{h | ∃ f ∈ SA, ∃ g ∈ SB, h = f * g}, ?_, fun x => ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨e₁, he₁⟩ := homA f hf
    obtain ⟨e₂, he₂⟩ := homB g hg
    exact ⟨e₁ + e₂, he₁.mul he₂⟩
  · constructor
    · rintro (hxA | hxB)
      · obtain ⟨z, hz, rfl, hzA⟩ := (descA x).mp hxA
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, hf, g, _, rfl⟩
        rw [map_mul, hzA f hf, zero_mul]
      · obtain ⟨z, hz, rfl, hzB⟩ := (descB x).mp hxB
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, _, g, hg, rfl⟩
        rw [map_mul, hzB g hg, mul_zero]
    · rintro ⟨z, hz, rfl, hmul⟩
      by_cases hA0 : ∀ f ∈ SA, MvPolynomial.eval z f = 0
      · exact Or.inl ((descA _).mpr ⟨z, hz, rfl, hA0⟩)
      · push Not at hA0
        obtain ⟨f, hf, hfz⟩ := hA0
        refine Or.inr ((descB _).mpr ⟨z, hz, rfl, fun g hg => ?_⟩)
        have hfg := hmul (f * g) ⟨f, hf, g, hg, rfl⟩
        rw [map_mul] at hfg
        exact (mul_eq_zero.mp hfg).resolve_left hfz

lemma projAlg_projZeroLocus {n : ℕ} {Q : Ideal (MvPolynomial (Fin (n + 1)) ℂ)}
    (hQ : ∃ S : Set (MvPolynomial (Fin (n + 1)) ℂ),
      (∀ f ∈ S, ∃ e : ℕ, f.IsHomogeneous e) ∧ Q = Ideal.span S) :
    ProjAlg n (projZeroLocus Q) := by
  obtain ⟨S, homS, rfl⟩ := hQ
  refine ⟨S, homS, fun x => ?_⟩
  constructor
  · rintro ⟨z, hz, rfl, hzQ⟩
    exact ⟨z, hz, rfl, fun f hf => hzQ f (Ideal.subset_span hf)⟩
  · rintro ⟨z, hz, rfl, hzS⟩
    refine ⟨z, hz, rfl, fun f hf => ?_⟩
    have hle : Ideal.span S ≤ RingHom.ker (MvPolynomial.eval z) :=
      Ideal.span_le.mpr fun p hp => hzS p hp
    exact hle hf

lemma projAlg_biUnion_finset {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Set (HSpace n))
    (hF : ∀ i ∈ s, ProjAlg n (F i)) :
    ProjAlg n (⋃ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using projAlg_empty n
  | @insert a s ha ih =>
    have heq : (⋃ i ∈ insert a s, F i) = F a ∪ ⋃ i ∈ s, F i := by
      ext x; simp
    rw [heq]
    exact projAlg_union (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private def linearFormPoly {n : ℕ} (v : Fin (n + 1) → ℂ) : MvPolynomial (Fin (n + 1)) ℂ :=
  ∑ i : Fin (n + 1), MvPolynomial.C (v i) * MvPolynomial.X i

private lemma eval_linearFormPoly {n : ℕ} (v z : Fin (n + 1) → ℂ) :
    MvPolynomial.eval z (linearFormPoly v) = ∑ i : Fin (n + 1), v i * z i := by
  simp [linearFormPoly]

private lemma lineHom_vanish_of_homIdeal {n : ℕ}
    {Q : Ideal (MvPolynomial (Fin (n + 1)) ℂ)}
    (hQhom : ∃ S : Set (MvPolynomial (Fin (n + 1)) ℂ),
      (∀ f ∈ S, ∃ e : ℕ, f.IsHomogeneous e) ∧ Q = Ideal.span S)
    {z : Fin (n + 1) → ℂ} (hzQ : ∀ f ∈ Q, MvPolynomial.eval z f = 0) :
    Q ≤ RingHom.ker
      (MvPolynomial.aeval (fun i : Fin (n + 1) => Polynomial.C (z i) * Polynomial.X) :
        MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] Polynomial ℂ).toRingHom := by
  obtain ⟨S, homS, rfl⟩ := hQhom
  rw [Ideal.span_le]
  intro f hf
  obtain ⟨e, he⟩ := homS f hf
  change MvPolynomial.aeval (fun i => Polynomial.C (z i) * Polynomial.X) f = 0
  have hfe : MvPolynomial.aeval (fun i => Polynomial.C (z i) * Polynomial.X) f =
      Polynomial.C (MvPolynomial.eval z f) * Polynomial.X ^ e := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval_eq]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdeg := he.degree_eq_sum_deg_support hd
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
      Finset.prod_pow_eq_pow_sum, ← hdeg, Polynomial.algebraMap_eq]
    rw [← mul_assoc, ← map_mul]
  rw [hfe, hzQ f (Ideal.subset_span hf), map_zero, zero_mul]

theorem smallSupport_of_homPrimes {n k : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X)
    (Ps : Finset (Ideal (MvPolynomial (Fin (n + 1)) ℂ)))
    (hPs : ∀ Q ∈ Ps, HomPrimeTrDegLe n k Q) :
    SmallSupport n k (X ∩ ⋃ Q ∈ Ps, projZeroLocus Q) := by
  refine ⟨projAlg_inter hX (projAlg_biUnion_finset Ps _ fun Q hQ =>
    projAlg_projZeroLocus (hPs Q hQ).2.1), ?_⟩
  -- Build a sequence of r linear forms reducing trdeg of all non-irrelevant minimal primes by r
  let R := MvPolynomial (Fin (n + 1)) ℂ
  let NonIrrel (Q' : Ideal R) : Prop := ∃ i : Fin (n + 1), MvPolynomial.X i ∉ Q'
  have hstep : ∀ (r : ℕ), r ≤ k + 1 →
      ∃ L : Fin r → Fin (n + 1) → ℂ,
        ∀ Q ∈ Ps, ∀ Q' ∈ (Q ⊔ Ideal.span (Set.range (fun j : Fin r => linearFormPoly (L j)))).minimalPrimes,
          NonIrrel Q' → TrDegLe ℂ (R ⧸ Q') (k + 1 - r) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun Q hQ Q' hQ' _ => ?_⟩
      have hspan : Ideal.span (Set.range (fun j : Fin 0 => linearFormPoly (n := n) (Fin.elim0 j))) = ⊥ := by
        simp [Set.range_eq_empty]
      rw [hspan, sup_bot_eq] at hQ'
      have heq : Q' = Q := by
        have h1 : Q ≤ Q' := hQ'.1.2
        have h2 : Q' ≤ Q := hQ'.2 ⟨(hPs Q hQ).1, le_rfl⟩ h1
        exact le_antisymm h2 h1
      rw [heq]
      simpa using (hPs Q hQ).2.2
    | succ r ih =>
      intro hr
      obtain ⟨L, hL⟩ := ih (Nat.le_of_succ_le hr)
      let I_r (Q : Ideal R) : Ideal R :=
        Q ⊔ Ideal.span (Set.range (fun j : Fin r => linearFormPoly (L j)))
      have hfin_mp : ∀ Q : Ideal R, (I_r Q).minimalPrimes.Finite := fun Q =>
        Ideal.finite_minimalPrimes_of_isNoetherianRing R (I_r Q)
      let allMP : Finset (Ideal R) :=
        Ps.biUnion fun Q => (hfin_mp Q).toFinset.filter (fun Q' => NonIrrel Q')
      let subOf (Q' : Ideal R) : Submodule ℂ (Fin (n + 1) → ℂ) :=
        { carrier := {v | linearFormPoly v ∈ Q'}
          add_mem' := fun {u v} hu hv => by
            change linearFormPoly (u + v) ∈ Q'
            have hadd : linearFormPoly (u + v) = linearFormPoly u + linearFormPoly v := by
              simp only [linearFormPoly, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
            rw [hadd]; exact Q'.add_mem hu hv
          zero_mem' := by
            change linearFormPoly (0 : Fin (n + 1) → ℂ) ∈ Q'
            have hz : linearFormPoly (0 : Fin (n + 1) → ℂ) = 0 := by simp [linearFormPoly]
            rw [hz]; exact Q'.zero_mem
          smul_mem' := fun c v hv => by
            change linearFormPoly (c • v) ∈ Q'
            have hsm : linearFormPoly (c • v) = MvPolynomial.C c * linearFormPoly v := by
              simp only [linearFormPoly, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
                Finset.mul_sum]
            rw [hsm]; exact Q'.mul_mem_left _ hv }
      let subs : Finset (Submodule ℂ (Fin (n + 1) → ℂ)) := allMP.image subOf
      have hproper : ∀ V ∈ subs, V ≠ ⊤ := by
        intro V hV
        obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hV
        obtain ⟨Q, _, hQ'f⟩ := Finset.mem_biUnion.mp hQ'
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hQ'f).2
        intro htop
        have hmem : Pi.single i (1 : ℂ) ∈ subOf Q' := by rw [htop]; trivial
        have hlin : linearFormPoly (Pi.single i (1 : ℂ)) = MvPolynomial.X i := by
          unfold linearFormPoly
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ i) h
        exact hi (hlin ▸ hmem)
      obtain ⟨v, hv⟩ := exists_not_mem_biUnion_proper_subspace subs hproper
      let L' : Fin (r + 1) → Fin (n + 1) → ℂ := Fin.snoc L v
      refine ⟨L', fun Q hQ Q'' hQ'' hni'' => ?_⟩
      have hle_Ir : I_r Q ≤ Q'' := by
        have hsub : Set.range (fun j : Fin r => linearFormPoly (L j)) ⊆
            Set.range (fun j : Fin (r + 1) => linearFormPoly (L' j)) := by
          rintro _ ⟨j, rfl⟩
          exact ⟨j.castSucc, by simp [L']⟩
        exact le_trans (sup_le_sup_left (Ideal.span_mono hsub) Q) hQ''.1.2
      obtain ⟨Q', hQ'mp, hQ'le⟩ := @Ideal.exists_minimalPrimes_le R _ (I_r Q) Q'' hQ''.1.1 hle_Ir
      have hni' : NonIrrel Q' := by
        obtain ⟨i, hi⟩ := hni''
        exact ⟨i, fun h => hi (hQ'le h)⟩
      have hQ'mem : Q' ∈ allMP :=
        Finset.mem_biUnion.mpr ⟨Q, hQ, Finset.mem_filter.mpr ⟨(hfin_mp Q).mem_toFinset.mpr hQ'mp, hni'⟩⟩
      have hv_not : linearFormPoly v ∉ Q' := hv (subOf Q') (Finset.mem_image_of_mem subOf hQ'mem)
      have hv_in : linearFormPoly v ∈ Q'' := by
        have hmem : linearFormPoly v ∈ Ideal.span (Set.range (fun j : Fin (r + 1) => linearFormPoly (L' j))) :=
          Ideal.subset_span ⟨Fin.last r, by simp [L']⟩
        have hleR : Ideal.span (Set.range (fun j : Fin (r + 1) => linearFormPoly (L' j))) ≤
            Q ⊔ Ideal.span (Set.range (fun j : Fin (r + 1) => linearFormPoly (L' j))) := le_sup_right
        exact hQ''.1.2 (hleR hmem)
      have hlt : Q' < Q'' := lt_of_le_of_ne hQ'le fun heq => hv_not (heq ▸ hv_in)
      have hdrop := @trDegLe_drop_of_prime_lt ℂ (Fin (n + 1)) _ Q' Q'' hQ'mp.1.1 hQ''.1.1 hlt
        (k + 1 - r) (hL Q hQ Q' hQ'mp hni')
      have hsub_eq : k + 1 - r - 1 = k + 1 - (r + 1) := by omega
      rw [← hsub_eq]
      exact hdrop.2
  obtain ⟨L, hL⟩ := hstep (k + 1) le_rfl
  refine ⟨L, fun z hz hmem => ?_⟩
  by_contra hall
  push Not at hall
  obtain ⟨_, hU⟩ := hmem
  obtain ⟨Q, hQ, hQz⟩ := Set.mem_iUnion₂.mp hU
  obtain ⟨w, hw, hpw, hwQ⟩ := hQz
  obtain ⟨α, hα, hzw⟩ := (projPt_eq_iff hz hw).mp hpw.symm
  have hzQ : ∀ f ∈ Q, MvPolynomial.eval z f = 0 := by
    obtain ⟨S, homS, rfl⟩ := (hPs Q hQ).2.1
    intro f hf
    have hle : Ideal.span S ≤ RingHom.ker (MvPolynomial.eval z) := by
      rw [Ideal.span_le]
      intro p hp
      obtain ⟨e, he⟩ := homS p hp
      have hsm : z = α • w := funext hzw
      change MvPolynomial.eval z p = 0
      rw [hsm, eval_smul he, hwQ p (Ideal.subset_span hp), mul_zero]
    exact hle hf
  let φ : R →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval (fun i : Fin (n + 1) => Polynomial.C (z i) * Polynomial.X)
  let Kker : Ideal R := RingHom.ker φ.toRingHom
  have hKprime : Kker.IsPrime := RingHom.ker_isPrime φ.toRingHom
  have hQle : Q ≤ Kker := lineHom_vanish_of_homIdeal (hPs Q hQ).2.1 hzQ
  have hLle : Ideal.span (Set.range (fun j : Fin (k + 1) => linearFormPoly (L j))) ≤ Kker := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    change φ (linearFormPoly (L j)) = 0
    have hev : φ (linearFormPoly (L j)) =
        ∑ i : Fin (n + 1), Polynomial.C (L j i) * (Polynomial.C (z i) * Polynomial.X) := by
      simp only [linearFormPoly, φ, map_sum, map_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_X, Polynomial.algebraMap_eq]
    have hfac : ∑ i : Fin (n + 1), Polynomial.C (L j i) * (Polynomial.C (z i) * Polynomial.X) =
        Polynomial.C (∑ i : Fin (n + 1), L j i * z i) * Polynomial.X := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, mul_assoc]
    rw [hev, hfac, hall j, map_zero, zero_mul]
  obtain ⟨Q', hQ'mp, hQ'le⟩ := @Ideal.exists_minimalPrimes_le R _ (Q ⊔ Ideal.span (Set.range (fun j : Fin (k + 1) => linearFormPoly (L j)))) Kker hKprime (sup_le hQle hLle)
  have hex_i : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h0; push Not at h0; exact hz (funext h0)
  obtain ⟨i₀, hi₀⟩ := hex_i
  have hXi₀_not : MvPolynomial.X i₀ ∉ Kker := by
    intro hmem
    have h0 : MvPolynomial.aeval (fun i : Fin (n + 1) => Polynomial.C (z i) * Polynomial.X)
        (MvPolynomial.X i₀) = 0 := hmem
    rw [MvPolynomial.aeval_X] at h0
    have h1 := congrArg (fun p : Polynomial ℂ => p.coeff 1) h0
    simp [hi₀] at h1
  have hni' : NonIrrel Q' := ⟨i₀, fun h => hXi₀_not (hQ'le h)⟩
  have htr0 : TrDegLe ℂ (R ⧸ Q') 0 := by simpa using hL Q hQ Q' hQ'mp hni'
  -- Yet `X i₀ mod Q'` is transcendental over `ℂ` because `φ(X i₀) = C (z i₀) * X` is!
  apply htr0 (fun _ : Fin 1 => Ideal.Quotient.mk Q' (MvPolynomial.X i₀))
  rw [algebraicIndependent_iff]
  intro p hp
  let πQK : (R ⧸ Q') →ₐ[ℂ] Polynomial ℂ :=
    Ideal.Quotient.liftₐ Q' φ (fun a ha => hQ'le ha)
  have hp_img : πQK (MvPolynomial.aeval (fun _ : Fin 1 => Ideal.Quotient.mk Q' (MvPolynomial.X i₀)) p) = 0 := by
    rw [hp, map_zero]
  rw [algHom_aeval] at hp_img
  let e0 : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] Polynomial ℂ :=
    (MvPolynomial.finSuccEquiv ℂ 0).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)))
  have hcomm : ∀ q : MvPolynomial (Fin 1) ℂ,
      MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.C (z i₀) * Polynomial.X) q =
        Polynomial.comp (e0 q) (Polynomial.C (z i₀) * Polynomial.X) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
      simp [Polynomial.algebraMap_eq]
    | add q₁ q₂ h₁ h₂ => simp [map_add, Polynomial.add_comp, h₁, h₂]
    | mul_X q₁ i h₁ =>
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [map_mul, map_mul, Polynomial.mul_comp, h₁]
      congr 1
      have hX0 : e0 (MvPolynomial.X 0) = Polynomial.X := by
        simp [e0, MvPolynomial.finSuccEquiv_X_zero]
      rw [hX0, MvPolynomial.aeval_X, Polynomial.X_comp]
  have hpi_eq : (⇑πQK ∘ fun _ : Fin 1 => Ideal.Quotient.mk Q' (MvPolynomial.X i₀)) =
      fun _ => Polynomial.C (z i₀) * Polynomial.X := by
    funext _
    change Ideal.Quotient.liftₐ Q' φ (fun a ha => hQ'le ha)
      (Ideal.Quotient.mk Q' (MvPolynomial.X i₀)) = _
    change φ (MvPolynomial.X i₀) = _
    exact MvPolynomial.aeval_X (fun i : Fin (n + 1) => Polynomial.C (z i) * Polynomial.X) i₀
  rw [hpi_eq, hcomm p] at hp_img
  have hcomp0 : e0 p = 0 := by
    by_contra hne
    have hdeg_lin : (Polynomial.C (z i₀) * Polynomial.X).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul hi₀, Polynomial.natDegree_X]
    have hlc_lin : (Polynomial.C (z i₀) * Polynomial.X).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero (Polynomial.C_ne_zero.mpr hi₀) Polynomial.X_ne_zero)
    have hcomp_ne : Polynomial.comp (e0 p) (Polynomial.C (z i₀) * Polynomial.X) ≠ 0 := by
      intro h0
      have hdeg := Polynomial.natDegree_comp (p := e0 p) (q := Polynomial.C (z i₀) * Polynomial.X)
      by_cases hd0 : (e0 p).natDegree = 0
      · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hd0
        rw [← hc, Polynomial.C_comp] at h0
        exact hne (by rw [← hc, h0])
      · rw [h0, Polynomial.natDegree_zero, hdeg_lin, mul_one] at hdeg
        exact hd0 hdeg.symm
    exact hcomp_ne hp_img
  exact e0.injective (by simpa using hcomp0)

end
end HodgeH3.PolyAlg

/- -------------------------------------------------------------------------
   PART: H3_Mod2a_AlgFieldChart
   ------------------------------------------------------------------------- -/

namespace HodgeH3.AlgChart

open OMA.S_wp_hodge_conjecture HodgeH3.Forms HodgeH3.PolyAlg
open Set Filter
open scoped BigOperators Classical Topology

noncomputable section

/- =========================================================================
   SECTION 1: COMPLEX VANISHING IDEAL & SHADOW ALGEBRAIC DEPENDENCE
   ========================================================================= -/

def complexVanishingIdeal {n : ℕ} (S : Set (HSpace n)) : Ideal (MvPolynomial (RealIdx n) ℂ) where
  carrier := {q | ∀ x ∈ S, MvPolynomial.eval (fun r => (unpack x r : ℂ)) q = 0}
  add_mem' ha hb x hx := by rw [map_add, ha x hx, hb x hx, add_zero]
  zero_mem' _ _ := map_zero _
  smul_mem' _ _ hf x hx := by simp only [smul_eq_mul, map_mul, hf x hx, mul_zero]

lemma mem_complexVanishingIdeal_iff {n : ℕ} (S : Set (HSpace n))
    (q : MvPolynomial (RealIdx n) ℂ) :
    q ∈ complexVanishingIdeal S ↔ mvRe q ∈ realVanishingIdeal S ∧ mvIm q ∈ realVanishingIdeal S := by
  constructor
  · intro hq
    constructor <;> intro x hx
    · have h1 := hq x hx
      rw [eval_complex_of_real_args] at h1
      have hre := congrArg Complex.re h1
      simpa using hre
    · have h1 := hq x hx
      rw [eval_complex_of_real_args] at h1
      have him := congrArg Complex.im h1
      simpa using him
  · rintro ⟨hre, him⟩ x hx
    rw [eval_complex_of_real_args, hre x hx, him x hx]
    simp

lemma complexVanishingIdeal_isPrime {n : ℕ} {S : Set (HSpace n)}
    (hP : (realVanishingIdeal S).IsPrime) :
    (complexVanishingIdeal S).IsPrime := by
  constructor
  · intro htop
    have h1 : (1 : MvPolynomial (RealIdx n) ℂ) ∈ complexVanishingIdeal S := by rw [htop]; trivial
    have hre := ((mem_complexVanishingIdeal_iff S 1).mp h1).1
    have hmv : mvRe (1 : MvPolynomial (RealIdx n) ℂ) = 1 := by
      ext d
      rw [mvRe_coeff, MvPolynomial.coeff_one, MvPolynomial.coeff_one]
      split_ifs <;> simp
    rw [hmv] at hre
    exact hP.1 (Ideal.eq_top_of_isUnit_mem _ hre isUnit_one)
  · intro q₁ q₂ hmul
    have h12 : (mvRe q₁ ^ 2 + mvIm q₁ ^ 2) * (mvRe q₂ ^ 2 + mvIm q₂ ^ 2) ∈ realVanishingIdeal S := by
      intro x hx
      have hm := hmul x hx
      rw [map_mul, eval_complex_of_real_args, eval_complex_of_real_args] at hm
      have hre := congrArg Complex.re hm
      have him := congrArg Complex.im hm
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, one_mul, add_zero, zero_add, sub_zero, Complex.zero_re,
        Complex.zero_im] at hre him
      simp only [map_mul, map_add, map_pow]
      nlinarith [sq_nonneg (MvPolynomial.eval (unpack x) (mvRe q₁) * MvPolynomial.eval (unpack x) (mvRe q₂) -
          MvPolynomial.eval (unpack x) (mvIm q₁) * MvPolynomial.eval (unpack x) (mvIm q₂)),
        sq_nonneg (MvPolynomial.eval (unpack x) (mvRe q₁) * MvPolynomial.eval (unpack x) (mvIm q₂) +
          MvPolynomial.eval (unpack x) (mvIm q₁) * MvPolynomial.eval (unpack x) (mvRe q₂))]
    rcases hP.mem_or_mem h12 with h1 | h2
    · left
      exact (mem_complexVanishingIdeal_iff S q₁).mpr (realVanishingIdeal_sum_sq S h1)
    · right
      exact (mem_complexVanishingIdeal_iff S q₂).mpr (realVanishingIdeal_sum_sq S h2)

lemma shadow_dep_real {n k : ℕ} {X W' : Set (HSpace n)}
    (hX : ProjAlg n X) (hWX : W' ⊆ X)
    (hW_shadow : ∀ l : Fin (2 * k + 1) → HSpace n →L[ℂ] ℂ,
      ∃ (e : ℕ) (P : (Fin (2 * k + 1) → Fin (e + 1)) → ℂ),
        P ∈ Metric.sphere 0 1 ∧ ∀ x ∈ W', ∑ j, P j * ∏ a, l a x ^ (j a).val = 0)
    (idx : Fin (2 * k + 1) → RealIdx n) :
    ¬ AlgebraicIndependent ℝ
      (fun r : Fin (2 * k + 1) => Ideal.Quotient.mk (realVanishingIdeal W') (MvPolynomial.X (idx r))) := by
  intro hind
  obtain ⟨e, c, hc_sph, hc_van⟩ := hW_shadow (fun r => realCoordCLM (idx r))
  have hc_norm : ‖c‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hc_sph
  have hc_ne : c ≠ 0 := fun h0 => by simp [h0] at hc_norm
  have hex_j : ∃ j₀ : Fin (2 * k + 1) → Fin (e + 1), c j₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hc_ne (funext h0)
  obtain ⟨j₀, hj₀⟩ := hex_j
  have hre_or_im : (c j₀).re ≠ 0 ∨ (c j₀).im ≠ 0 := by
    by_contra h0; push Not at h0
    exact hj₀ (Complex.ext (by simpa using h0.1) (by simpa using h0.2))
  let F_of (coeff : (Fin (2 * k + 1) → Fin (e + 1)) → ℝ) : MvPolynomial (Fin (2 * k + 1)) ℝ :=
    ∑ j : Fin (2 * k + 1) → Fin (e + 1),
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun r => (j r).val) (coeff j)
  have hcoeff_F : ∀ (coeff : (Fin (2 * k + 1) → Fin (e + 1)) → ℝ)
      (j : Fin (2 * k + 1) → Fin (e + 1)),
      (F_of coeff).coeff (Finsupp.equivFunOnFinite.symm fun r => (j r).val) = coeff j := by
    intro coeff j
    unfold F_of
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j]
    · simp
    · intro b _ hne
      have hne_d : (Finsupp.equivFunOnFinite.symm fun r => (b r).val) ≠
          (Finsupp.equivFunOnFinite.symm fun r => (j r).val) := by
        intro heq
        apply hne
        funext r
        have := congrArg (fun f : Fin (2 * k + 1) →₀ ℕ => f r) heq
        exact Fin.ext this
      simp [MvPolynomial.coeff_monomial, hne_d]
    · intro h; exact absurd (Finset.mem_univ j) h
  have heval_F : ∀ (coeff : (Fin (2 * k + 1) → Fin (e + 1)) → ℝ) (v : Fin (2 * k + 1) → ℝ),
      MvPolynomial.eval v (F_of coeff) = ∑ j, coeff j * ∏ r, v r ^ (j r).val := by
    intro coeff v
    unfold F_of
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  have hvan_x : ∀ x ∈ W',
      ∑ j, c j * ∏ r, ((unpack x (idx r) : ℝ) : ℂ) ^ (j r).val = 0 := by
    intro x hx
    obtain ⟨S, _, desc⟩ := hX
    obtain ⟨z, _, rfl, _⟩ := (desc x).mp (hWX hx)
    have h1 := hc_van (projPt z) hx
    have hfn : ∀ r, realCoordCLM (idx r) (projPt z) = ((unpack (projPt z) (idx r) : ℝ) : ℂ) :=
      fun r => realCoordCLM_eq_unpack_of_herm (projPt_herm z) (idx r)
    simpa only [hfn] using h1
  let coeff : (Fin (2 * k + 1) → Fin (e + 1)) → ℝ :=
    if (c j₀).re ≠ 0 then fun j => (c j).re else fun j => (c j).im
  have hF_ne : F_of coeff ≠ 0 := by
    intro h0
    have hc0 := congrArg (fun p : MvPolynomial (Fin (2 * k + 1)) ℝ =>
      p.coeff (Finsupp.equivFunOnFinite.symm fun r => (j₀ r).val)) h0
    rw [hcoeff_F, MvPolynomial.coeff_zero] at hc0
    by_cases hre : (c j₀).re ≠ 0
    · simp only [coeff, if_pos hre] at hc0; exact hre hc0
    · simp only [coeff, if_neg hre] at hc0; exact (hre_or_im.resolve_left hre) hc0
  have hF_mem : MvPolynomial.aeval (fun r => MvPolynomial.X (R := ℝ) (idx r)) (F_of coeff) ∈
      realVanishingIdeal W' := by
    intro x hx
    rw [← MvPolynomial.aeval_eq_eval, algHom_aeval]
    have hcomp : ((MvPolynomial.aeval (unpack x)) ∘ fun r => MvPolynomial.X (R := ℝ) (idx r)) =
        fun r => unpack x (idx r) := by
      funext r; simp
    rw [hcomp, MvPolynomial.aeval_eq_eval, heval_F]
    have hsum0 := hvan_x x hx
    by_cases hre : (c j₀).re ≠ 0
    · simp only [coeff, if_pos hre]
      have hre0 := congrArg Complex.re hsum0
      rw [Complex.re_sum, Complex.zero_re] at hre0
      rw [← hre0]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hprod : (∏ r : Fin (2 * k + 1), ((unpack x (idx r) : ℝ) : ℂ) ^ (j r).val) =
          (((∏ r : Fin (2 * k + 1), unpack x (idx r) ^ (j r).val) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    · simp only [coeff, if_neg hre]
      have him0 := congrArg Complex.im hsum0
      rw [Complex.im_sum, Complex.zero_im] at him0
      rw [← him0]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hprod : (∏ r : Fin (2 * k + 1), ((unpack x (idx r) : ℝ) : ℂ) ^ (j r).val) =
          (((∏ r : Fin (2 * k + 1), unpack x (idx r) ^ (j r).val) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  have haev0 : MvPolynomial.aeval
      (fun r => Ideal.Quotient.mk (realVanishingIdeal W') (MvPolynomial.X (idx r))) (F_of coeff) = 0 := by
    have hmk : (fun r => Ideal.Quotient.mk (realVanishingIdeal W') (MvPolynomial.X (idx r))) =
        ⇑(Ideal.Quotient.mkₐ ℝ (realVanishingIdeal W')) ∘ fun r => MvPolynomial.X (R := ℝ) (idx r) := rfl
    rw [hmk, ← algHom_aeval]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hF_mem
  exact hF_ne (algebraicIndependent_iff.mp hind (F_of coeff) haev0)

/- =========================================================================
   SECTION 2: GENERAL ALGEBRAIC HELPERS FOR FINITE-TYPE FIELD EXTENSIONS
   ========================================================================= -/

/- Every element of `IntermediateField.adjoin K s` is a quotient of two elements of
   `Algebra.adjoin K s` with nonzero denominator. -/
lemma mem_intermediateField_adjoin_iff_div {K L : Type*} [Field K] [Field L] [Algebra K L]
    (s : Set L) (z : L) :
    z ∈ IntermediateField.adjoin K s ↔
      ∃ a b : L, a ∈ Algebra.adjoin K s ∧ b ∈ Algebra.adjoin K s ∧ b ≠ 0 ∧ z = a / b := by
  let F : IntermediateField K L :=
    { carrier := {w | ∃ a b : L, a ∈ Algebra.adjoin K s ∧ b ∈ Algebra.adjoin K s ∧ b ≠ 0 ∧ w = a / b}
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, ha₁, hb₁, hb₁0, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, rfl⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂,
          (Algebra.adjoin K s).add_mem ((Algebra.adjoin K s).mul_mem ha₁ hb₂)
            ((Algebra.adjoin K s).mul_mem ha₂ hb₁),
          (Algebra.adjoin K s).mul_mem hb₁ hb₂, mul_ne_zero hb₁0 hb₂0, ?_⟩
        field_simp [hb₁0, hb₂0]
      zero_mem' := ⟨0, 1, (Algebra.adjoin K s).zero_mem, (Algebra.adjoin K s).one_mem,
        one_ne_zero, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, ha₁, hb₁, hb₁0, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, rfl⟩
        exact ⟨a₁ * a₂, b₁ * b₂, (Algebra.adjoin K s).mul_mem ha₁ ha₂,
          (Algebra.adjoin K s).mul_mem hb₁ hb₂, mul_ne_zero hb₁0 hb₂0, by ring⟩
      one_mem' := ⟨1, 1, (Algebra.adjoin K s).one_mem, (Algebra.adjoin K s).one_mem,
        one_ne_zero, by simp⟩
      inv_mem' := by
        rintro _ ⟨a, b, ha, hb, hb0, rfl⟩
        by_cases ha0 : a = 0
        · subst ha0; exact ⟨0, 1, (Algebra.adjoin K s).zero_mem, (Algebra.adjoin K s).one_mem,
            one_ne_zero, by simp⟩
        · exact ⟨b, a, hb, ha, ha0, by field_simp [ha0, hb0]⟩
      algebraMap_mem' := fun c =>
        ⟨algebraMap K L c, 1, (Algebra.adjoin K s).algebraMap_mem c,
          (Algebra.adjoin K s).one_mem, one_ne_zero, by simp⟩ }
  constructor
  · intro hz
    have hle : IntermediateField.adjoin K s ≤ F := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      exact ⟨x, 1, Algebra.subset_adjoin hx, (Algebra.adjoin K s).one_mem, one_ne_zero, by simp⟩
    exact hle hz
  · rintro ⟨a, b, ha, hb, _, rfl⟩
    have hsub : Algebra.adjoin K s ≤ (IntermediateField.adjoin K s).toSubalgebra :=
      Algebra.adjoin_le fun x hx => IntermediateField.subset_adjoin K s hx
    exact (IntermediateField.adjoin K s).div_mem (hsub ha) (hsub hb)

lemma isAlgebraic_adjoin_of_isAlgebraic_intermediateField {K L : Type*} [Field K] [Field L]
    [Algebra K L] (s : Set L) {z : L}
    (hz : IsAlgebraic (IntermediateField.adjoin K s) z) :
    IsAlgebraic (Algebra.adjoin K s) z := by
  obtain ⟨p, hp_ne, hp_ev⟩ := hz
  -- Clear denominators of all coefficients of p using `mem_intermediateField_adjoin_iff_div`
  choose a b ha hb hb0 hdiv using fun m : p.support =>
    (mem_intermediateField_adjoin_iff_div s (p.coeff m.val).val).mp (p.coeff m.val).property
  let D : L := ∏ m : p.support, b m
  have hD_mem : D ∈ Algebra.adjoin K s :=
    (Algebra.adjoin K s).prod_mem fun m _ => hb m
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hb0 m
  have hDb_mem : ∀ m : p.support, D * (p.coeff m.val).val ∈ Algebra.adjoin K s := by
    intro m
    have hfac : D * (p.coeff m.val).val = a m * ∏ j ∈ Finset.univ.erase m, b j := by
      rw [hdiv m]
      have hprod : D = b m * ∏ j ∈ Finset.univ.erase m, b j :=
        (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ m)).symm
      rw [hprod]
      field_simp [hb0 m]
    rw [hfac]
    exact (Algebra.adjoin K s).mul_mem (ha m)
      ((Algebra.adjoin K s).prod_mem fun j _ => hb j)
  let q : Polynomial (Algebra.adjoin K s) :=
    ∑ m ∈ p.support.attach,
      Polynomial.monomial m.val ⟨D * (p.coeff m.val).val, hDb_mem m⟩
  have hq_ne : q ≠ 0 := by
    have hsupp : p.support.Nonempty := Polynomial.support_nonempty.mpr hp_ne
    obtain ⟨m₀, hm₀⟩ := hsupp
    intro hq0
    have hc := congrArg (fun r : Polynomial (Algebra.adjoin K s) => (r.coeff m₀).val) hq0
    simp only [Polynomial.coeff_zero, ZeroMemClass.coe_zero, q, Polynomial.finsetSum_coeff,
      AddSubmonoidClass.coe_finsetSum] at hc
    rw [Finset.sum_eq_single ⟨m₀, hm₀⟩] at hc
    · simp only [Polynomial.coeff_monomial, ↓reduceIte] at hc
      have hp0 : (p.coeff m₀).val ≠ 0 := fun h =>
        (Polynomial.mem_support_iff.mp hm₀) (Subtype.ext h)
      exact (mul_ne_zero hD_ne hp0) hc
    · intro x _ hne
      have hne' : x.val ≠ m₀ := fun h => hne (Subtype.ext h)
      simp [Polynomial.coeff_monomial, hne']
    · intro h; exact absurd (Finset.mem_attach _ _) h
  refine ⟨q, hq_ne, ?_⟩
  have hq_ev : Polynomial.aeval z q = D * Polynomial.aeval z p := by
    simp only [q, map_sum, Polynomial.aeval_monomial]
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    have hsum1 : ∑ m ∈ p.support.attach,
        (algebraMap (Algebra.adjoin K s) L) ⟨D * (p.coeff m.val).val, hDb_mem m⟩ * z ^ m.val =
        ∑ m ∈ p.support, D * ((p.coeff m).val * z ^ m) := by
      rw [← Finset.sum_attach p.support]
      refine Finset.sum_congr rfl fun m _ => ?_
      change D * (p.coeff m.val).val * z ^ m.val = _
      ring
    rw [hsum1, ← Finset.mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_subset (fun m hm => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp m hm))) ?_
    intro m _ hm
    have h0 : p.coeff m = 0 := by simpa [Polynomial.mem_support_iff] using hm
    simp [h0]
  rw [hq_ev, hp_ev, mul_zero]

/- Maximal algebraically independent subset helper: if `S` maximizes cardinality among
   algebraically independent subsets of `x : ι → L`, then every `x i` is algebraic over `F_S`. -/
lemma isAlgebraic_of_maximal_indep {K L : Type*} {ι : Type} [Field K] [Field L]
    [Algebra K L] [Fintype ι] (x : ι → L) (S : Finset ι)
    (hSind : AlgebraicIndependent K (fun i : S => x i.val))
    (hSmax : ∀ T : Finset ι, AlgebraicIndependent K (fun i : T => x i.val) → T.card ≤ S.card)
    (i : ι) :
    IsAlgebraic (IntermediateField.adjoin K (Set.range (fun j : S => x j.val))) (x i) := by
  let F_S : IntermediateField K L := IntermediateField.adjoin K (Set.range (fun j : S => x j.val))
  by_cases hi : i ∈ S
  · exact isAlgebraic_algebraMap (⟨x i, IntermediateField.subset_adjoin K _ ⟨⟨i, hi⟩, rfl⟩⟩ : F_S)
  · have hnot : ¬ AlgebraicIndependent K (fun a : (insert i S : Finset ι) => x a.val) := by
      intro hg
      have hle := hSmax (insert i S) hg
      rw [Finset.card_insert_of_notMem hi] at hle
      omega
    rw [algebraicIndependent_iff] at hnot
    push Not at hnot
    obtain ⟨F, hF0, hFne⟩ := hnot
    let eOpt : Option S ≃ (insert i S : Finset ι) :=
      { toFun := fun o => match o with
          | none => ⟨i, Finset.mem_insert_self i S⟩
          | some j => ⟨j.val, Finset.mem_insert_of_mem j.property⟩
        invFun := fun a => if h : a.val = i then none else
          some ⟨a.val, (Finset.mem_insert.mp a.property).resolve_left h⟩
        left_inv := fun o => by
          cases o with
          | none => simp
          | some j =>
            have hne : j.val ≠ i := fun h => hi (h ▸ j.property)
            simp [hne]
        right_inv := fun a => by
          by_cases h : a.val = i
          · ext; simp [h]
          · ext; simp [h] }
    let F' : MvPolynomial (Option S) K := MvPolynomial.rename eOpt.symm F
    have hF'_ne : F' ≠ 0 := fun h0 =>
      hFne ((MvPolynomial.rename_injective eOpt.symm eOpt.symm.injective) (by simpa [F'] using h0))
    let evS : MvPolynomial S K →ₐ[K] F_S :=
      MvPolynomial.aeval (fun j : S => (⟨x j.val, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩ : F_S))
    have hevS_inj : Function.Injective evS := by
      rw [injective_iff_map_eq_zero]
      intro p hp
      apply algebraicIndependent_iff.mp hSind p
      have hval := congrArg Subtype.val hp
      have hcomp : (fun j : S => x j.val) = ⇑F_S.val ∘
          fun j : S => (⟨x j.val, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩ : F_S) := rfl
      rw [hcomp, ← algHom_aeval]
      exact hval
    let Q : Polynomial F_S := Polynomial.map evS.toRingHom (MvPolynomial.optionEquivLeft K S F')
    have hQ_ne : Q ≠ 0 := by
      intro h0
      have hopt_ne : MvPolynomial.optionEquivLeft K S F' ≠ 0 := fun h =>
        hF'_ne ((MvPolynomial.optionEquivLeft K S).injective (by simpa using h))
      apply hopt_ne
      apply Polynomial.ext
      intro d
      have hd := congrArg (fun q : Polynomial F_S => q.coeff d) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hd
      exact hevS_inj (by rw [Polynomial.coeff_zero, map_zero]; exact hd)
    refine ⟨Q, hQ_ne, ?_⟩
    have hcomm : ∀ p : MvPolynomial (Option S) K,
        Polynomial.aeval (x i) (Polynomial.map evS.toRingHom (MvPolynomial.optionEquivLeft K S p)) =
          MvPolynomial.aeval (fun o : Option S => x (eOpt o).val) p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
        simp [evS]
      | add p₁ p₂ h₁ h₂ => simp only [map_add, Polynomial.map_add, h₁, h₂]
      | mul_X p₁ o h₁ =>
        rw [map_mul, map_mul, Polynomial.map_mul, map_mul, h₁]
        congr 1
        cases o with
        | none =>
          simp [MvPolynomial.optionEquivLeft_X_none, eOpt]
        | some j =>
          rw [MvPolynomial.optionEquivLeft_X_some, Polynomial.map_C, Polynomial.aeval_C]
          change (evS (MvPolynomial.X j)).val = _
          simp [evS, eOpt]
    rw [hcomm F']
    have hren : MvPolynomial.aeval (fun o : Option S => x (eOpt o).val) F' =
        MvPolynomial.aeval (fun a : (insert i S : Finset ι) => x a.val) F := by
      unfold F'
      rw [MvPolynomial.aeval_rename]
      congr 2
      funext a
      simp [eOpt.apply_symm_apply]
    rw [hren, hF0]

/- Given a finite family `x : ι → L` (`ι : Type`) in a field `L / K` such that `L` is
   algebraic over `IntermediateField.adjoin K (range x)`, `TrDegLe K L (Fintype.card ι)`. -/
lemma trdeg_le_of_finset_adjoin_algebraic {K L : Type*} {ι : Type} [Field K] [Field L]
    [Algebra K L] [Fintype ι] (x : ι → L)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range x)) L) :
    TrDegLe K L (Fintype.card ι) := by
  intro f hf
  let good (S : Finset ι) : Prop := AlgebraicIndependent K (fun i : S => x i.val)
  have hex : ∃ S : Finset ι, good S := ⟨∅, by
    dsimp only [good]
    rw [algebraicIndependent_iff]
    intro p hp
    have haev : MvPolynomial.aeval (fun i : (∅ : Finset ι) => x i.val) p =
        algebraMap K L (MvPolynomial.isEmptyAlgEquiv K (∅ : Finset ι) p) := by
      have hp' := (MvPolynomial.isEmptyAlgEquiv K (∅ : Finset ι)).symm_apply_apply p
      conv_lhs => rw [← hp']
      change MvPolynomial.aeval _ (MvPolynomial.C _) = _
      simp
    rw [hp] at haev
    have hc0 : MvPolynomial.isEmptyAlgEquiv K (∅ : Finset ι) p = 0 :=
      (algebraMap K L).injective (by rw [map_zero, ← haev])
    exact (MvPolynomial.isEmptyAlgEquiv K (∅ : Finset ι)).injective (by simpa using hc0)⟩
  have hnonempty : (Finset.univ.filter good).Nonempty := by
    obtain ⟨S, hS⟩ := hex
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image (Finset.univ.filter good) Finset.card hnonempty
  have hSind : AlgebraicIndependent K (fun i : S => x i.val) := (Finset.mem_filter.mp hSmem).2
  let F_S : IntermediateField K L := IntermediateField.adjoin K (Set.range (fun j : S => x j.val))
  have hSalg_x : ∀ i : ι, IsAlgebraic F_S (x i) := fun i =>
    isAlgebraic_of_maximal_indep x S hSind (fun T hT =>
      hSmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩)) i
  let F_x : IntermediateField K L := IntermediateField.adjoin K (Set.range x)
  have hle_ext : F_x ≤ (IntermediateField.adjoin F_S (Set.range x)).restrictScalars K := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    exact IntermediateField.subset_adjoin F_S (Set.range x) hy
  have hfin_ext : FiniteDimensional F_S (IntermediateField.adjoin F_S (Set.range x)) :=
    @IntermediateField.finiteDimensional_adjoin F_S _ L _ _ (Set.range x)
      (Set.finite_range x).to_subtype fun y hy => by
        obtain ⟨i, rfl⟩ := hy
        exact (hSalg_x i).isIntegral
  have hSalg_L_field : Algebra.IsAlgebraic F_S L := by
    refine ⟨fun z => ?_⟩
    obtain ⟨p, hp_ne, hp_ev⟩ := halg.isAlgebraic z
    let E_ext := IntermediateField.adjoin F_S (Set.range x)
    let incl : F_x →+* E_ext :=
      { toFun := fun a => ⟨a.val, hle_ext a.property⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hz_E : IsAlgebraic E_ext z := by
      refine ⟨p.map incl, ?_, ?_⟩
      · intro h0
        apply hp_ne
        apply Polynomial.ext
        intro d
        have hd := congrArg (fun r : Polynomial E_ext => (r.coeff d).val) h0
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hd
        exact Subtype.ext (by simpa [incl] using hd)
      · have hev : ∀ q : Polynomial F_x, Polynomial.aeval z (q.map incl) = Polynomial.aeval z q := by
          intro q
          induction q using Polynomial.induction_on with
          | C c => simp [incl]
          | add q₁ q₂ h₁ h₂ => rw [Polynomial.map_add, map_add, map_add, h₁, h₂]
          | monomial k c _ =>
            rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
              map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_C, Polynomial.aeval_C,
              Polynomial.aeval_X, Polynomial.aeval_X]
            rfl
        rw [hev p, hp_ev]
    have hE_int : Algebra.IsIntegral F_S E_ext :=
      @Algebra.IsIntegral.of_finite F_S E_ext _ _ _ hfin_ext
    have hz_int : IsIntegral F_S z :=
      @isIntegral_trans F_S E_ext L _ _ _ _ _ _ _ hE_int z hz_E.isIntegral
    exact hz_int.isAlgebraic
  have hSalg_L : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (fun j : S => x j.val))) L :=
    ⟨fun z => isAlgebraic_adjoin_of_isAlgebraic_intermediateField _ (hSalg_L_field.isAlgebraic z)⟩
  have htb : IsTranscendenceBasis K (fun j : S => x j.val) :=
    (hSind.isTranscendenceBasis_iff_isAlgebraic).mpr hSalg_L
  have h1 := hf.lift_cardinalMk_le_trdeg
  have h2 := htb.lift_cardinalMk_eq_trdeg
  rw [← h2] at h1
  simp only [Cardinal.mk_fintype, Cardinal.lift_natCast, Nat.cast_le, Fintype.card_fin,
    Fintype.card_coe] at h1
  have hSle : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  omega

/- =========================================================================
   SECTION 3: POLYNOMIAL EVALUATION & PARTIAL DERIVATIVE HELPERS
   ========================================================================= -/

def polyEvalAt {S : Type*} (P : Polynomial (MvPolynomial S ℝ)) (t : S → ℝ) (u : ℝ) : ℝ :=
  Polynomial.eval u (P.map (MvPolynomial.eval t))

def polyEvalPDeriv {S : Type*} (i : S) (P : Polynomial (MvPolynomial S ℝ))
    (t : S → ℝ) (u : ℝ) : ℝ :=
  ∑ m ∈ P.support, MvPolynomial.eval t (MvPolynomial.pderiv i (P.coeff m)) * u ^ m

def polyEvalDerivU {S : Type*} (P : Polynomial (MvPolynomial S ℝ))
    (t : S → ℝ) (u : ℝ) : ℝ :=
  Polynomial.eval u ((Polynomial.derivative P).map (MvPolynomial.eval t))

/- =========================================================================
   SECTION 4: RATIONAL PARAMETRIZATION DATA FROM A PRIME REAL IDEAL
   ========================================================================= -/

structure SmoothChartAlgebra (n k : ℕ) (P : Ideal (MvPolynomial (RealIdx n) ℝ)) where
  S : Finset (RealIdx n)
  hS_card : S.card ≤ 2 * k
  numY : MvPolynomial (RealIdx n) ℝ
  denY : MvPolynomial (RealIdx n) ℝ
  hdenY_not : denY ∉ P
  G : Polynomial (MvPolynomial S ℝ)
  hG_van : ∀ x ∈ realZeroLocus P, MvPolynomial.eval (unpack x) denY ≠ 0 →
    polyEvalAt G (fun i : S => unpack x i.val)
      (MvPolynomial.eval (unpack x) numY / MvPolynomial.eval (unpack x) denY) = 0
  B : RealIdx n → MvPolynomial S ℝ
  A : RealIdx n → Polynomial (MvPolynomial S ℝ)
  hB_not : ∀ j : RealIdx n, MvPolynomial.rename Subtype.val (B j) ∉ P
  hBA_van : ∀ (j : RealIdx n) (x : HSpace n), x ∈ realZeroLocus P →
    MvPolynomial.eval (unpack x) denY ≠ 0 →
    MvPolynomial.eval (fun i : S => unpack x i.val) (B j) * unpack x j =
      polyEvalAt (A j) (fun i : S => unpack x i.val)
        (MvPolynomial.eval (unpack x) numY / MvPolynomial.eval (unpack x) denY)
  H : MvPolynomial (RealIdx n) ℝ
  hH_not : H ∉ P
  hH_denY : ∀ x : HSpace n, MvPolynomial.eval (unpack x) H ≠ 0 →
    MvPolynomial.eval (unpack x) denY ≠ 0
  hH_B : ∀ (j : RealIdx n) (x : HSpace n), MvPolynomial.eval (unpack x) H ≠ 0 →
    MvPolynomial.eval (fun i : S => unpack x i.val) (B j) ≠ 0
  hH_dG : ∀ x ∈ realZeroLocus P, MvPolynomial.eval (unpack x) H ≠ 0 →
    polyEvalDerivU G (fun i : S => unpack x i.val)
      (MvPolynomial.eval (unpack x) numY / MvPolynomial.eval (unpack x) denY) ≠ 0
  hH_in_P : ∀ (t : S → ℝ) (u : ℝ),
    (∀ j : RealIdx n, MvPolynomial.eval t (B j) ≠ 0) →
    polyEvalAt G t u = 0 →
    let z : HSpace n := unpack.symm (fun j : RealIdx n =>
      if hj : j ∈ S then t ⟨j, hj⟩
      else polyEvalAt (A j) t u / MvPolynomial.eval t (B j))
    MvPolynomial.eval (unpack z) H ≠ 0 →
    z ∈ realZeroLocus P
  j₀ : Fin (n + 1)
  hH_diag : ∀ x : HSpace n, MvPolynomial.eval (unpack x) H ≠ 0 → x (j₀, j₀) ≠ 0
  topDimData : S.card = 2 * k →
    ∃ (eS : Fin (2 * k) ≃ S) (i_sub : Fin (k + 1) → Fin (n + 1))
      (c_sub : Fin (k - 1) → Fin (2 * k)),
      ∀ (x : HSpace n), x ∈ realZeroLocus P → MvPolynomial.eval (unpack x) H ≠ 0 →
        let u := MvPolynomial.eval (unpack x) numY / MvPolynomial.eval (unpack x) denY
        let t : S → ℝ := fun i => unpack x i.val
        let dGdu := polyEvalDerivU G t u
        let dφdt (r : Fin (2 * k)) : ℝ := -(polyEvalPDeriv (eS r) G t u) / dGdu
        let v_tan (r : Fin (2 * k)) : HSpace n := unpack.symm fun j : RealIdx n =>
          if hj : j ∈ S then (if (⟨j, hj⟩ : S) = eS r then 1 else 0)
          else
            let Bj := MvPolynomial.eval t (B j)
            let Aj := polyEvalAt (A j) t u
            let dB := MvPolynomial.eval t (MvPolynomial.pderiv (eS r) (B j))
            let dA := polyEvalPDeriv (eS r) (A j) t u + polyEvalDerivU (A j) t u * dφdt r
            (dA * Bj - Aj * dB) / Bj ^ 2
        (Matrix.of fun (row col : Fin (2 * k)) =>
          if hrow : row.val < k + 1 then
            (v_tan col (i_sub ⟨row.val, hrow⟩, j₀) * x (j₀, j₀) -
              x (i_sub ⟨row.val, hrow⟩, j₀) * v_tan col (j₀, j₀))
          else
            ((unpack (v_tan col) (eS (c_sub ⟨row.val - (k + 1), by omega⟩)).val : ℝ) : ℂ)).det ≠ 0

/- =========================================================================
   SECTION 5: REAL PRIMITIVE ELEMENT & CLEARING DENOMINATORS
   ========================================================================= -/

def fracToK {n : ℕ} (P : Ideal (MvPolynomial (RealIdx n) ℝ)) [P.IsPrime] :
    MvPolynomial (RealIdx n) ℝ →ₐ[ℝ] FractionRing (MvPolynomial (RealIdx n) ℝ ⧸ P) :=
  (IsScalarTower.toAlgHom ℝ (MvPolynomial (RealIdx n) ℝ ⧸ P)
    (FractionRing (MvPolynomial (RealIdx n) ℝ ⧸ P))).comp (Ideal.Quotient.mkₐ ℝ P)

def fracToKS {n : ℕ} (P : Ideal (MvPolynomial (RealIdx n) ℝ)) [P.IsPrime]
    (S : Finset (RealIdx n)) :
    MvPolynomial S ℝ →ₐ[ℝ] FractionRing (MvPolynomial (RealIdx n) ℝ ⧸ P) :=
  (fracToK P).comp (MvPolynomial.rename Subtype.val)

structure RealParamCore (n k : ℕ) (P : Ideal (MvPolynomial (RealIdx n) ℝ)) [P.IsPrime] where
  S : Finset (RealIdx n)
  hS_card : S.card ≤ 2 * k
  hS_ind : AlgebraicIndependent ℝ (fun i : S => fracToK P (MvPolynomial.X i.val))
  numY : MvPolynomial (RealIdx n) ℝ
  denY : MvPolynomial (RealIdx n) ℝ
  hdenY_not : denY ∉ P
  G : Polynomial (MvPolynomial S ℝ)
  B : RealIdx n → MvPolynomial S ℝ
  A : RealIdx n → Polynomial (MvPolynomial S ℝ)
  hB_ne : ∀ j : RealIdx n, B j ≠ 0
  gens : Finset (MvPolynomial (RealIdx n) ℝ)
  hgens : Ideal.span (↑gens : Set (MvPolynomial (RealIdx n) ℝ)) = P
  D_gen : MvPolynomial (RealIdx n) ℝ → MvPolynomial S ℝ
  Q_gen : MvPolynomial (RealIdx n) ℝ → Polynomial (MvPolynomial S ℝ)
  hD_ne : ∀ f ∈ gens, D_gen f ≠ 0
  hG_y : Polynomial.aeval (fracToK P numY / fracToK P denY) (G.map (fracToKS P S).toRingHom) = 0
  hdG_y : Polynomial.aeval (fracToK P numY / fracToK P denY)
      ((Polynomial.derivative G).map (fracToKS P S).toRingHom) ≠ 0
  hBA_y : ∀ j : RealIdx n,
    fracToKS P S (B j) * fracToK P (MvPolynomial.X j) =
      Polynomial.aeval (fracToK P numY / fracToK P denY) ((A j).map (fracToKS P S).toRingHom)
  substPoly : MvPolynomial (RealIdx n) ℝ → Polynomial (MvPolynomial S ℝ)
  hsubst_eval : ∀ (f : MvPolynomial (RealIdx n) ℝ) (t : S → ℝ) (u : ℝ),
    (∀ j : RealIdx n, MvPolynomial.eval t (B j) ≠ 0) →
    let z : RealIdx n → ℝ := fun j =>
      if hj : j ∈ S then t ⟨j, hj⟩ else polyEvalAt (A j) t u / MvPolynomial.eval t (B j)
    polyEvalAt (substPoly f) t u =
      (∏ j : RealIdx n, MvPolynomial.eval t (B j)) ^ f.totalDegree * MvPolynomial.eval z f
  hsubst_id : ∀ f ∈ gens,
    Polynomial.C (D_gen f) * substPoly f = Q_gen f * G
  hsubst_deriv : ∀ (f : MvPolynomial (RealIdx n) ℝ) (i : S)
      (dφ : FractionRing (MvPolynomial (RealIdx n) ℝ ⧸ P)),
    let y := fracToK P numY / fracToK P denY
    let Bprod := ∏ j : RealIdx n, fracToKS P S (B j)
    let dx (j : RealIdx n) : FractionRing (MvPolynomial (RealIdx n) ℝ ⧸ P) :=
      if hj : j ∈ S then (if (⟨j, hj⟩ : S) = i then 1 else 0)
      else
        let Bj := fracToKS P S (B j)
        let Aj := Polynomial.aeval y ((A j).map (fracToKS P S).toRingHom)
        let dB := fracToKS P S (MvPolynomial.pderiv i (B j))
        let dA := (∑ m ∈ (A j).support, fracToKS P S (MvPolynomial.pderiv i ((A j).coeff m)) * y ^ m) +
          Polynomial.aeval y ((Polynomial.derivative (A j)).map (fracToKS P S).toRingHom) * dφ
        (dA * Bj - Aj * dB) / Bj ^ 2
    f ∈ P →
    (∑ m ∈ (substPoly f).support, fracToKS P S (MvPolynomial.pderiv i ((substPoly f).coeff m)) * y ^ m) +
      Polynomial.aeval y ((Polynomial.derivative (substPoly f)).map (fracToKS P S).toRingHom) * dφ =
    Bprod ^ f.totalDegree * ∑ j : RealIdx n, fracToK P (MvPolynomial.pderiv j f) * dx j

/- =========================================================================
   SECTION 6: TOTAL DERIVATION ON `Polynomial (MvPolynomial S ℝ)` & `exists_realParamCore`
   ========================================================================= -/

def polyTotalDeriv {S : Type*} {K : Type*} [CommRing K] [Algebra ℝ K]
    (toKS : MvPolynomial S ℝ →ₐ[ℝ] K) (y dφ : K) (i : S)
    (P : Polynomial (MvPolynomial S ℝ)) : K :=
  (∑ m ∈ P.support, toKS (MvPolynomial.pderiv i (P.coeff m)) * y ^ m) +
    Polynomial.aeval y ((Polynomial.derivative P).map toKS.toRingHom) * dφ

lemma polyTotalDeriv_eq_sum_range {S : Type*} {K : Type*} [CommRing K] [Algebra ℝ K]
    (toKS : MvPolynomial S ℝ →ₐ[ℝ] K) (y dφ : K) (i : S)
    (P : Polynomial (MvPolynomial S ℝ)) (N : ℕ) (hN : P.natDegree < N) :
    polyTotalDeriv toKS y dφ i P =
      (∑ m ∈ Finset.range N, toKS (MvPolynomial.pderiv i (P.coeff m)) * y ^ m) +
      Polynomial.aeval y ((Polynomial.derivative P).map toKS.toRingHom) * dφ := by
  unfold polyTotalDeriv
  congr 1
  refine Finset.sum_subset (fun m hm => Finset.mem_range.mpr
    (lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp m hm) hN)) fun m _ hm => ?_
  have h0 : P.coeff m = 0 := by simpa [Polynomial.mem_support_iff] using hm
  rw [h0, map_zero, map_zero, zero_mul]

lemma polyTotalDeriv_zero {S : Type*} {K : Type*} [CommRing K] [Algebra ℝ K]
    (toKS : MvPolynomial S ℝ →ₐ[ℝ] K) (y dφ : K) (i : S) :
    polyTotalDeriv toKS y dφ i 0 = 0 := by
  simp [polyTotalDeriv]

lemma polyTotalDeriv_add {S : Type*} {K : Type*} [CommRing K] [Algebra ℝ K]
    (toKS : MvPolynomial S ℝ →ₐ[ℝ] K) (y dφ : K) (i : S)
    (P Q : Polynomial (MvPolynomial S ℝ)) :
    polyTotalDeriv toKS y dφ i (P + Q) =
      polyTotalDeriv toKS y dφ i P + polyTotalDeriv toKS y dφ i Q := by
  let N := max P.natDegree Q.natDegree + 1
  have hNP : P.natDegree < N := by omega
  have hNQ : Q.natDegree < N := by omega
  have hNPQ : (P + Q).natDegree < N := lt_of_le_of_lt (Polynomial.natDegree_add_le P Q) (by omega)
  rw [polyTotalDeriv_eq_sum_range _ _ _ _ _ N hNPQ,
    polyTotalDeriv_eq_sum_range _ _ _ _ _ N hNP,
    polyTotalDeriv_eq_sum_range _ _ _ _ _ N hNQ]
  have hsum : ∑ m ∈ Finset.range N, toKS (MvPolynomial.pderiv i ((P + Q).coeff m)) * y ^ m =
      (∑ m ∈ Finset.range N, toKS (MvPolynomial.pderiv i (P.coeff m)) * y ^ m) +
      (∑ m ∈ Finset.range N, toKS (MvPolynomial.pderiv i (Q.coeff m)) * y ^ m) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.coeff_add, map_add, map_add, add_mul]
  rw [hsum, Polynomial.derivative_add, Polynomial.map_add, map_add, add_mul]
  ring

lemma polyTotalDeriv_sum {S ι : Type*} {K : Type*} [CommRing K] [Algebra ℝ K]
    (toKS : MvPolynomial S ℝ →ₐ[ℝ] K) (y dφ : K) (i : S)
    (s : Finset ι) (f : ι → Polynomial (MvPolynomial S ℝ)) :
    polyTotalDeriv toKS y dφ i (∑ a ∈ s, f a) = ∑ a ∈ s, polyTotalDeriv toKS y dφ i (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [polyTotalDeriv_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, polyTotalDeriv_add, ih]

lemma polyTotalDeriv_C {S : Type*} {K : Type*} [CommRing K] [Algebra ℝ K]
    (toKS : MvPolynomial S ℝ →ₐ[ℝ] K) (y dφ : K) (i : S) (a : MvPolynomial S ℝ) :
    polyTotalDeriv toKS y dφ i (Polynomial.C a) = toKS (MvPolynomial.pderiv i a) := by
  rw [polyTotalDeriv_eq_sum_range _ _ _ _ _ 1 (by simp)]
  simp [Polynomial.derivative_C]

lemma polyTotalDeriv_X {S : Type*} {K : Type*} [CommRing K] [Algebra ℝ K]
    (toKS : MvPolynomial S ℝ →ₐ[ℝ] K) (y dφ : K) (i : S) :
    polyTotalDeriv toKS y dφ i Polynomial.X = dφ := by
  rw [polyTotalDeriv_eq_sum_range _ _ _ _ _ 2 (by simp)]
  simp [Finset.sum_range_succ, Polynomial.derivative_X]

lemma polyTotalDeriv_monomial {S : Type*} {K : Type*} [CommRing K] [Algebra ℝ K]
    (toKS : MvPolynomial S ℝ →ₐ[ℝ] K) (y dφ : K) (i : S) (m : ℕ) (a : MvPolynomial S ℝ) :
    polyTotalDeriv toKS y dφ i (Polynomial.monomial m a) =
      toKS (MvPolynomial.pderiv i a) * y ^ m +
        (m : K) * toKS a * y ^ (m - 1) * dφ := by
  rw [polyTotalDeriv_eq_sum_range _ _ _ _ _ (m + 1) (by
    exact Nat.lt_succ_of_le (Polynomial.natDegree_monomial_le a))]
  have h1 : ∑ r ∈ Finset.range (m + 1),
      toKS (MvPolynomial.pderiv i ((Polynomial.monomial m a).coeff r)) * y ^ r =
      toKS (MvPolynomial.pderiv i a) * y ^ m := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro r _ hne; simp [Polynomial.coeff_monomial, hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h
  rw [h1, Polynomial.derivative_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial]
  simp only [map_mul, map_natCast]
  cases m with
  | zero => simp
  | succ m' => simp; ring

lemma polyTotalDeriv_mul {S : Type*} {K : Type*} [CommRing K] [Algebra ℝ K]
    (toKS : MvPolynomial S ℝ →ₐ[ℝ] K) (y dφ : K) (i : S)
    (P Q : Polynomial (MvPolynomial S ℝ)) :
    polyTotalDeriv toKS y dφ i (P * Q) =
      polyTotalDeriv toKS y dφ i P * Polynomial.aeval y (Q.map toKS.toRingHom) +
      Polynomial.aeval y (P.map toKS.toRingHom) * polyTotalDeriv toKS y dφ i Q := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    rw [add_mul, polyTotalDeriv_add, polyTotalDeriv_add, Polynomial.map_add, map_add, h₁, h₂]
    ring
  | monomial m a =>
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ h₁ h₂ =>
      rw [mul_add, polyTotalDeriv_add, polyTotalDeriv_add, Polynomial.map_add, map_add, h₁, h₂]
      ring
    | monomial r b =>
      rw [Polynomial.monomial_mul_monomial, polyTotalDeriv_monomial, polyTotalDeriv_monomial,
        polyTotalDeriv_monomial, Polynomial.map_monomial, Polynomial.map_monomial,
        Polynomial.aeval_monomial, Polynomial.aeval_monomial]
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add]
      cases m with
      | zero =>
        cases r with
        | zero => simp; ring
        | succ r' => simp [pow_succ]; ring
      | succ m' =>
        cases r with
        | zero => simp [pow_succ]; ring
        | succ r' =>
          have hpow : y ^ (m' + 1 + (r' + 1) - 1) = y ^ m' * y ^ (r' + 1) := by
            rw [← pow_add]; congr 1; omega
          have hpow2 : y ^ (m' + 1 + (r' + 1)) = y ^ (m' + 1) * y ^ (r' + 1) := pow_add _ _ _
          have hpow3 : y ^ (m' + 1) * y ^ r' = y ^ m' * y ^ (r' + 1) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          rw [hpow, hpow2]
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          linear_combination (toKS a * toKS b * (r' + 1) * dφ) * hpow3.symm

lemma polyTotalDeriv_pow {S : Type*} {K : Type*} [CommRing K] [Algebra ℝ K]
    (toKS : MvPolynomial S ℝ →ₐ[ℝ] K) (y dφ : K) (i : S)
    (P : Polynomial (MvPolynomial S ℝ)) (e : ℕ) :
    polyTotalDeriv toKS y dφ i (P ^ e) =
      (e : K) * Polynomial.aeval y (P.map toKS.toRingHom) ^ (e - 1) *
        polyTotalDeriv toKS y dφ i P := by
  induction e with
  | zero =>
    rw [pow_zero]
    have h1 : (1 : Polynomial (MvPolynomial S ℝ)) = Polynomial.C 1 := rfl
    rw [h1, polyTotalDeriv_C, Derivation.map_one_eq_zero, map_zero]
    simp
  | succ e ih =>
    rw [pow_succ, polyTotalDeriv_mul, ih, Polynomial.map_pow, map_pow]
    cases e with
    | zero => simp
    | succ e' =>
      have hpow : Polynomial.aeval y (P.map toKS.toRingHom) ^ e' *
          Polynomial.aeval y (P.map toKS.toRingHom) =
          Polynomial.aeval y (P.map toKS.toRingHom) ^ (e' + 1) := (pow_succ _ _).symm
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      linear_combination (e' + 1) * polyTotalDeriv toKS y dφ i P * hpow

lemma polyTotalDeriv_prod {S ι : Type*} [DecidableEq ι] {K : Type*} [CommRing K] [Algebra ℝ K]
    (toKS : MvPolynomial S ℝ →ₐ[ℝ] K) (y dφ : K) (i : S)
    (s : Finset ι) (f : ι → Polynomial (MvPolynomial S ℝ)) :
    polyTotalDeriv toKS y dφ i (∏ a ∈ s, f a) =
      ∑ a ∈ s, (∏ b ∈ s.erase a, Polynomial.aeval y ((f b).map toKS.toRingHom)) *
        polyTotalDeriv toKS y dφ i (f a) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    have h1 : (1 : Polynomial (MvPolynomial S ℝ)) = Polynomial.C 1 := rfl
    rw [h1, polyTotalDeriv_C, Derivation.map_one_eq_zero, map_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, polyTotalDeriv_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Polynomial.map_prod, map_prod, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      have her : (insert a s).erase b = insert a (s.erase b) := Finset.erase_insert_of_ne hba.symm
      have ha_not : a ∉ s.erase b := fun h => ha (Finset.mem_of_mem_erase h)
      rw [her, Finset.prod_insert ha_not]
      ring

private lemma clear_denom_FS {S : Type*} {K : Type*} [Field K] [Algebra ℝ K]
    (x : S → K)
    (p : Polynomial (IntermediateField.adjoin ℝ (Set.range x))) :
    let F_S := IntermediateField.adjoin ℝ (Set.range x)
    let toFS : MvPolynomial S ℝ →ₐ[ℝ] F_S :=
      MvPolynomial.aeval (fun i : S => (⟨x i, IntermediateField.subset_adjoin ℝ _ ⟨i, rfl⟩⟩ : F_S))
    ∃ (D : MvPolynomial S ℝ) (P_lift : Polynomial (MvPolynomial S ℝ)),
      toFS D ≠ 0 ∧ P_lift.map toFS.toRingHom = Polynomial.C (toFS D) * p := by
  intro F_S toFS
  have hmem_adjoin : ∀ a : K, a ∈ Algebra.adjoin ℝ (Set.range x) →
      ∃ q : MvPolynomial S ℝ, (toFS q).val = a := by
    intro a ha
    refine Algebra.adjoin_induction (hx := ha) ?_ ?_ ?_ ?_
    · rintro _ ⟨i, rfl⟩; exact ⟨MvPolynomial.X i, by simp [toFS]⟩
    · intro c; exact ⟨MvPolynomial.C c, by simp [toFS]⟩
    · rintro _ _ _ _ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩; exact ⟨q₁ + q₂, by simp [h₁, h₂]⟩
    · rintro _ _ _ _ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩; exact ⟨q₁ * q₂, by simp [h₁, h₂]⟩
  have hrep : ∀ c : F_S, ∃ a b : MvPolynomial S ℝ, toFS b ≠ 0 ∧ c = toFS a / toFS b := by
    intro c
    obtain ⟨u, v, hu, hv, hv0, hdiv⟩ :=
      (mem_intermediateField_adjoin_iff_div (Set.range x) c.val).mp c.property
    obtain ⟨a, ha⟩ := hmem_adjoin u hu
    obtain ⟨b, hb⟩ := hmem_adjoin v hv
    refine ⟨a, b, fun h0 => hv0 (by rw [← hb, h0]; rfl), ?_⟩
    apply Subtype.ext
    change c.val = (toFS a).val / (toFS b).val
    rw [ha, hb, hdiv]
  choose a b hb0 hdiv using fun m : p.support => hrep (p.coeff m.val)
  let D : MvPolynomial S ℝ := ∏ m : p.support, b m
  have hD_ne : toFS D ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun m _ => hb0 m
  let P_lift : Polynomial (MvPolynomial S ℝ) :=
    ∑ m ∈ p.support.attach, Polynomial.monomial m.val (a m * ∏ j ∈ Finset.univ.erase m, b j)
  refine ⟨D, P_lift, hD_ne, ?_⟩
  apply Polynomial.ext
  intro k
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  simp only [P_lift, Polynomial.finsetSum_coeff, map_sum]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp only [Polynomial.coeff_monomial, ↓reduceIte, map_mul, map_prod]
      rw [hdiv ⟨k, hk⟩]
      have hDprod : toFS D = toFS (b ⟨k, hk⟩) * ∏ j ∈ Finset.univ.erase ⟨k, hk⟩, toFS (b j) := by
        simp only [D, map_prod]
        exact (Finset.mul_prod_erase Finset.univ (fun j => toFS (b j)) (Finset.mem_univ _)).symm
      rw [hDprod]
      have hbk := hb0 ⟨k, hk⟩
      change toFS (a ⟨k, hk⟩) * ∏ j ∈ Finset.univ.erase ⟨k, hk⟩, toFS (b j) = _
      field_simp [hbk]
    · intro x _ hne
      have hne' : x.val ≠ k := fun h => hne (Subtype.ext h)
      simp [Polynomial.coeff_monomial, hne']
    · intro h; exact absurd (Finset.mem_attach _ _) h
  · have hp0 : p.coeff k = 0 := by simpa [Polynomial.mem_support_iff] using hk
    rw [hp0, mul_zero]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne' : x.val ≠ k := fun h => hk (h ▸ x.property)
    simp [Polynomial.coeff_monomial, hne']

private lemma mk'_eq_div_fractionRing {R : Type*} [CommRing R] [IsDomain R]
    (num : R) (den : nonZeroDivisors R) :
    IsLocalization.mk' (FractionRing R) num den =
      algebraMap R (FractionRing R) num / algebraMap R (FractionRing R) den.val := by
  have hden : algebraMap R (FractionRing R) den.val ≠ 0 :=
    (map_ne_zero_iff (algebraMap R (FractionRing R))
      (IsFractionRing.injective R (FractionRing R))).mpr (nonZeroDivisors.ne_zero den.property)
  rw [eq_div_iff hden, mul_comm]
  exact IsLocalization.mk'_spec' (FractionRing R) num den

private lemma aeval_map_subalg_val {S K : Type*} [Field K] [Algebra ℝ K]
    (F_S : IntermediateField ℝ K) (toFS : MvPolynomial S ℝ →ₐ[ℝ] F_S)
    (toKS : MvPolynomial S ℝ →ₐ[ℝ] K)
    (hval : ∀ p : MvPolynomial S ℝ, (toFS p).val = toKS p)
    (y : K) (P : Polynomial (MvPolynomial S ℝ)) :
    Polynomial.aeval y (P.map toKS.toRingHom) =
      Polynomial.aeval y (P.map toFS.toRingHom) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ => simp only [Polynomial.map_add, map_add, h₁, h₂]
  | monomial m c =>
    rw [Polynomial.map_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial,
      Polynomial.aeval_monomial]
    change toKS c * y ^ m = (toFS c).val * y ^ m
    rw [hval]

private def mkWPoly {n : ℕ} {S : Finset (RealIdx n)}
    (B : RealIdx n → MvPolynomial S ℝ) (A : RealIdx n → Polynomial (MvPolynomial S ℝ))
    (j : RealIdx n) : Polynomial (MvPolynomial S ℝ) :=
  (if hj : j ∈ S then Polynomial.C (MvPolynomial.X ⟨j, hj⟩ * B j) else A j) *
    Polynomial.C (∏ r ∈ Finset.univ.erase j, B r)

private def mkSubstPoly {n : ℕ} {S : Finset (RealIdx n)}
    (B : RealIdx n → MvPolynomial S ℝ) (A : RealIdx n → Polynomial (MvPolynomial S ℝ))
    (f : MvPolynomial (RealIdx n) ℝ) : Polynomial (MvPolynomial S ℝ) :=
  ∑ d ∈ f.support,
    Polynomial.C (MvPolynomial.C (f.coeff d) * (∏ j : RealIdx n, B j) ^
      (f.totalDegree - d.sum (fun _ e => e))) *
      ∏ j : RealIdx n, (mkWPoly B A j) ^ (d j)

private lemma mkWPoly_eval {n : ℕ} {S : Finset (RealIdx n)}
    (B : RealIdx n → MvPolynomial S ℝ) (A : RealIdx n → Polynomial (MvPolynomial S ℝ))
    (j : RealIdx n) (t : S → ℝ) (u : ℝ)
    (hBnz : ∀ r : RealIdx n, MvPolynomial.eval t (B r) ≠ 0) :
    polyEvalAt (mkWPoly B A j) t u =
      (∏ r : RealIdx n, MvPolynomial.eval t (B r)) *
        (if hj : j ∈ S then t ⟨j, hj⟩ else polyEvalAt (A j) t u / MvPolynomial.eval t (B j)) := by
  unfold polyEvalAt mkWPoly
  rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C, map_prod]
  have hprod : (∏ r : RealIdx n, MvPolynomial.eval t (B r)) =
      MvPolynomial.eval t (B j) * ∏ r ∈ Finset.univ.erase j, MvPolynomial.eval t (B r) :=
    (Finset.mul_prod_erase Finset.univ (fun r => MvPolynomial.eval t (B r)) (Finset.mem_univ j)).symm
  by_cases hj : j ∈ S
  · simp only [dif_pos hj]
    rw [Polynomial.map_C, Polynomial.eval_C, map_mul, MvPolynomial.eval_X, hprod]
    ring
  · simp only [dif_neg hj]
    rw [hprod]
    have hBj := hBnz j
    field_simp [hBj]

private lemma mkSubstPoly_eval {n : ℕ} {S : Finset (RealIdx n)}
    (B : RealIdx n → MvPolynomial S ℝ) (A : RealIdx n → Polynomial (MvPolynomial S ℝ))
    (f : MvPolynomial (RealIdx n) ℝ) (t : S → ℝ) (u : ℝ)
    (hBnz : ∀ j : RealIdx n, MvPolynomial.eval t (B j) ≠ 0) :
    let z : RealIdx n → ℝ := fun j =>
      if hj : j ∈ S then t ⟨j, hj⟩ else polyEvalAt (A j) t u / MvPolynomial.eval t (B j)
    polyEvalAt (mkSubstPoly B A f) t u =
      (∏ j : RealIdx n, MvPolynomial.eval t (B j)) ^ f.totalDegree * MvPolynomial.eval z f := by
  intro z
  unfold polyEvalAt mkSubstPoly
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C,
    map_mul, MvPolynomial.eval_C, map_pow, map_prod, Polynomial.map_prod,
    Polynomial.eval_prod]
  have hprod_d : ∏ j : RealIdx n, Polynomial.eval u ((mkWPoly B A j ^ d j).map (MvPolynomial.eval t)) =
      (∏ r : RealIdx n, MvPolynomial.eval t (B r)) ^ (d.sum fun _ e => e) *
        ∏ j : RealIdx n, z j ^ d j := by
    have hterm : ∀ j : RealIdx n,
        Polynomial.eval u ((mkWPoly B A j ^ d j).map (MvPolynomial.eval t)) =
          (∏ r : RealIdx n, MvPolynomial.eval t (B r)) ^ d j * z j ^ d j := by
      intro j
      rw [Polynomial.map_pow, Polynomial.eval_pow]
      change (polyEvalAt (mkWPoly B A j) t u) ^ d j = _
      rw [mkWPoly_eval B A j t u hBnz, mul_pow]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rw [hprod_d]
  have hle : d.sum (fun _ e => e) ≤ f.totalDegree := MvPolynomial.le_totalDegree hd
  have hpow_add : (∏ r : RealIdx n, MvPolynomial.eval t (B r)) ^ (f.totalDegree - d.sum fun _ e => e) *
      (∏ r : RealIdx n, MvPolynomial.eval t (B r)) ^ (d.sum fun _ e => e) =
      (∏ r : RealIdx n, MvPolynomial.eval t (B r)) ^ f.totalDegree := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hsupp_prod : ∏ j ∈ d.support, z j ^ d j = ∏ j : RealIdx n, z j ^ d j := by
    refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
    have h0 : d j = 0 := by simpa [Finsupp.mem_support_iff] using hj
    simp [h0]
  rw [hsupp_prod]
  linear_combination (f.coeff d * ∏ j : RealIdx n, z j ^ d j) * hpow_add

private lemma mkWPoly_aeval {n : ℕ} {S : Finset (RealIdx n)} {K : Type*} [Field K] [Algebra ℝ K]
    (toK : MvPolynomial (RealIdx n) ℝ →ₐ[ℝ] K)
    (B : RealIdx n → MvPolynomial S ℝ) (A : RealIdx n → Polynomial (MvPolynomial S ℝ))
    (y : K)
    (hBA : ∀ j : RealIdx n, (toK.comp (MvPolynomial.rename Subtype.val)) (B j) * toK (MvPolynomial.X j) =
      Polynomial.aeval y ((A j).map (toK.comp (MvPolynomial.rename Subtype.val)).toRingHom))
    (j : RealIdx n) :
    let toKS := toK.comp (MvPolynomial.rename Subtype.val)
    Polynomial.aeval y ((mkWPoly B A j).map toKS.toRingHom) =
      toKS (∏ r : RealIdx n, B r) * toK (MvPolynomial.X j) := by
  intro toKS
  unfold mkWPoly
  rw [Polynomial.map_mul, map_mul, Polynomial.map_C, Polynomial.aeval_C, map_prod]
  have hprod : toKS (∏ r : RealIdx n, B r) =
      toKS (B j) * ∏ r ∈ Finset.univ.erase j, toKS (B r) := by
    rw [map_prod]
    exact (Finset.mul_prod_erase Finset.univ (fun r => toKS (B r)) (Finset.mem_univ j)).symm
  by_cases hj : j ∈ S
  · simp only [dif_pos hj]
    rw [Polynomial.map_C, Polynomial.aeval_C]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    have hXj : toKS (MvPolynomial.X ⟨j, hj⟩) = toK (MvPolynomial.X j) := by
      simp [toKS, MvPolynomial.rename_X]
    rw [hXj, hprod]; ring
  · simp only [dif_neg hj, Algebra.algebraMap_self, RingHom.id_apply]
    change Polynomial.aeval y ((A j).map toKS.toRingHom) * (∏ x ∈ Finset.univ.erase j, toKS (B x)) = _
    rw [← hBA j, hprod]
    ring

private lemma mkSubstPoly_aeval {n : ℕ} {S : Finset (RealIdx n)} {K : Type*} [Field K] [Algebra ℝ K]
    (toK : MvPolynomial (RealIdx n) ℝ →ₐ[ℝ] K)
    (B : RealIdx n → MvPolynomial S ℝ) (A : RealIdx n → Polynomial (MvPolynomial S ℝ))
    (y : K)
    (hBA : ∀ j : RealIdx n, (toK.comp (MvPolynomial.rename Subtype.val)) (B j) * toK (MvPolynomial.X j) =
      Polynomial.aeval y ((A j).map (toK.comp (MvPolynomial.rename Subtype.val)).toRingHom))
    (f : MvPolynomial (RealIdx n) ℝ) :
    let toKS := toK.comp (MvPolynomial.rename Subtype.val)
    Polynomial.aeval y ((mkSubstPoly B A f).map toKS.toRingHom) =
      toKS (∏ r : RealIdx n, B r) ^ f.totalDegree * toK f := by
  intro toKS
  unfold mkSubstPoly
  rw [Polynomial.map_sum, map_sum]
  have hf_exp : toK f = ∑ d ∈ f.support, algebraMap ℝ K (f.coeff d) *
      ∏ j : RealIdx n, toK (MvPolynomial.X j) ^ d j := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
    have hC : toK (MvPolynomial.C (f.coeff d)) = algebraMap ℝ K (f.coeff d) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rw [hC]
    simp only [Finsupp.prod, map_pow]
    congr 1
    refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
    have h0 : d j = 0 := by simpa [Finsupp.mem_support_iff] using hj
    simp [h0]
  rw [hf_exp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Polynomial.map_mul, map_mul, Polynomial.map_C, Polynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply]
  change toKS (MvPolynomial.C (f.coeff d) * (∏ j : RealIdx n, B j) ^ (f.totalDegree - d.sum fun _ e => e)) *
      Polynomial.aeval y ((∏ j : RealIdx n, mkWPoly B A j ^ d j).map toKS.toRingHom) = _
  rw [map_mul, map_pow, Polynomial.map_prod, map_prod (Polynomial.aeval (R := K) y)]
  have hC : toKS (MvPolynomial.C (f.coeff d)) = algebraMap ℝ K (f.coeff d) := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rw [hC]
  have hprod_d : ∏ j : RealIdx n, Polynomial.aeval y ((mkWPoly B A j ^ d j).map toKS.toRingHom) =
      toKS (∏ r : RealIdx n, B r) ^ (d.sum fun _ e => e) * ∏ j : RealIdx n, toK (MvPolynomial.X j) ^ d j := by
    have hterm : ∀ j : RealIdx n,
        Polynomial.aeval y ((mkWPoly B A j ^ d j).map toKS.toRingHom) =
          toKS (∏ r : RealIdx n, B r) ^ d j * toK (MvPolynomial.X j) ^ d j := by
      intro j
      rw [Polynomial.map_pow, map_pow, mkWPoly_aeval toK B A y hBA j, mul_pow]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rw [hprod_d]
  have hle : d.sum (fun _ e => e) ≤ f.totalDegree := MvPolynomial.le_totalDegree hd
  have hpow_add : toKS (∏ r : RealIdx n, B r) ^ (f.totalDegree - d.sum fun _ e => e) *
      toKS (∏ r : RealIdx n, B r) ^ (d.sum fun _ e => e) = toKS (∏ r : RealIdx n, B r) ^ f.totalDegree := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  linear_combination (algebraMap ℝ K (f.coeff d) * ∏ j : RealIdx n, toK (MvPolynomial.X j) ^ d j) * hpow_add

private lemma mkWPoly_deriv {n : ℕ} {S : Finset (RealIdx n)} {K : Type*} [Field K] [Algebra ℝ K]
    (toK : MvPolynomial (RealIdx n) ℝ →ₐ[ℝ] K)
    (B : RealIdx n → MvPolynomial S ℝ) (A : RealIdx n → Polynomial (MvPolynomial S ℝ))
    (y dφ : K) (i : S)
    (hB_ne : ∀ j : RealIdx n, (toK.comp (MvPolynomial.rename Subtype.val)) (B j) ≠ 0)
    (hBA : ∀ j : RealIdx n, (toK.comp (MvPolynomial.rename Subtype.val)) (B j) * toK (MvPolynomial.X j) =
      Polynomial.aeval y ((A j).map (toK.comp (MvPolynomial.rename Subtype.val)).toRingHom))
    (j : RealIdx n) :
    let toKS := toK.comp (MvPolynomial.rename Subtype.val)
    let BprodK := ∏ r : RealIdx n, toKS (B r)
    let dBprod := toKS (MvPolynomial.pderiv i (∏ r : RealIdx n, B r))
    let dx : K :=
      if hj : j ∈ S then (if (⟨j, hj⟩ : S) = i then 1 else 0)
      else
        let Bj := toKS (B j)
        let Aj := Polynomial.aeval y ((A j).map toKS.toRingHom)
        let dB := toKS (MvPolynomial.pderiv i (B j))
        let dA := polyTotalDeriv toKS y dφ i (A j)
        (dA * Bj - Aj * dB) / Bj ^ 2
    polyTotalDeriv toKS y dφ i (mkWPoly B A j) = dBprod * toK (MvPolynomial.X j) + BprodK * dx := by
  intro toKS BprodK dBprod dx
  let Bprod : MvPolynomial S ℝ := ∏ r : RealIdx n, B r
  have hBprod_eq : toKS Bprod = BprodK := map_prod _ _ _
  have hprod_erase : Bprod = B j * ∏ r ∈ Finset.univ.erase j, B r :=
    (Finset.mul_prod_erase Finset.univ B (Finset.mem_univ j)).symm
  have hdprod : dBprod = toKS (MvPolynomial.pderiv i (B j)) *
      toKS (∏ r ∈ Finset.univ.erase j, B r) +
      toKS (B j) * toKS (MvPolynomial.pderiv i (∏ r ∈ Finset.univ.erase j, B r)) := by
    change toKS (MvPolynomial.pderiv i Bprod) = _
    conv_lhs => rw [hprod_erase]
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
    ring
  have hBprod_f : BprodK = toKS (B j) * toKS (∏ r ∈ Finset.univ.erase j, B r) := by
    rw [← hBprod_eq, hprod_erase, map_mul]
  unfold mkWPoly
  rw [polyTotalDeriv_mul, polyTotalDeriv_C, Polynomial.map_C, Polynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply]
  by_cases hj : j ∈ S
  · simp only [dif_pos hj, dx]
    rw [polyTotalDeriv_C, Polynomial.map_C, Polynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    have htr1 : toKS.toRingHom (∏ r ∈ Finset.univ.erase j, B r) = toKS (∏ r ∈ Finset.univ.erase j, B r) := rfl
    have htr2 : toKS.toRingHom (MvPolynomial.X ⟨j, hj⟩ * B j) = toKS (MvPolynomial.X ⟨j, hj⟩ * B j) := rfl
    rw [htr1, htr2, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul,
      MvPolynomial.pderiv_X]
    have hXj : toKS (MvPolynomial.X ⟨j, hj⟩) = toK (MvPolynomial.X j) := by
      simp [toKS, MvPolynomial.rename_X]
    rw [hXj, hdprod, hBprod_f]
    by_cases hij : (⟨j, hj⟩ : S) = i
    · subst hij; simp [Pi.single_eq_same]; ring
    · simp [hij]; ring
  · simp only [dif_neg hj, dx]
    have htr1 : toKS.toRingHom (∏ r ∈ Finset.univ.erase j, B r) = toKS (∏ r ∈ Finset.univ.erase j, B r) := rfl
    have hAj : Polynomial.aeval y ((A j).map toKS.toRingHom) = toKS (B j) * toK (MvPolynomial.X j) :=
      (hBA j).symm
    have hBj_ne : toKS (B j) ≠ 0 := hB_ne j
    rw [htr1, hAj, hdprod, hBprod_f]
    field_simp [hBj_ne]
    ring

private lemma mkSubstPoly_monomial_deriv {n : ℕ} {S : Finset (RealIdx n)} {K : Type*} [Field K] [Algebra ℝ K]
    (toK : MvPolynomial (RealIdx n) ℝ →ₐ[ℝ] K)
    (B : RealIdx n → MvPolynomial S ℝ) (A : RealIdx n → Polynomial (MvPolynomial S ℝ))
    (y dφ : K) (i : S)
    (hB_ne : ∀ j : RealIdx n, (toK.comp (MvPolynomial.rename Subtype.val)) (B j) ≠ 0)
    (hBA : ∀ j : RealIdx n, (toK.comp (MvPolynomial.rename Subtype.val)) (B j) * toK (MvPolynomial.X j) =
      Polynomial.aeval y ((A j).map (toK.comp (MvPolynomial.rename Subtype.val)).toRingHom))
    (c : ℝ) (totDeg : ℕ) (d : RealIdx n →₀ ℕ) (hle : d.sum (fun _ e => e) ≤ totDeg) :
    let toKS := toK.comp (MvPolynomial.rename Subtype.val)
    let Bprod : MvPolynomial S ℝ := ∏ j : RealIdx n, B j
    let BprodK := ∏ j : RealIdx n, toKS (B j)
    let dBprod := toKS (MvPolynomial.pderiv i Bprod)
    let dx (j : RealIdx n) : K :=
      if hj : j ∈ S then (if (⟨j, hj⟩ : S) = i then 1 else 0)
      else
        let Bj := toKS (B j)
        let Aj := Polynomial.aeval y ((A j).map toKS.toRingHom)
        let dB := toKS (MvPolynomial.pderiv i (B j))
        let dA := polyTotalDeriv toKS y dφ i (A j)
        (dA * Bj - Aj * dB) / Bj ^ 2
    polyTotalDeriv toKS y dφ i
      (Polynomial.C (MvPolynomial.C c * Bprod ^ (totDeg - d.sum fun _ e => e)) *
        ∏ j : RealIdx n, mkWPoly B A j ^ d j) =
    (totDeg : K) * BprodK ^ (totDeg - 1) * dBprod *
      (algebraMap ℝ K c * ∏ j : RealIdx n, toK (MvPolynomial.X j) ^ d j) +
    BprodK ^ totDeg * ∑ j : RealIdx n,
      algebraMap ℝ K c * (d j : K) * toK (MvPolynomial.X j) ^ (d j - 1) *
        (∏ r ∈ Finset.univ.erase j, toK (MvPolynomial.X r) ^ d r) * dx j := by
  intro toKS Bprod BprodK dBprod dx
  have hBprod_eq : toKS Bprod = BprodK := map_prod _ _ _
  let deg_d := d.sum (fun _ e => e)
  rw [polyTotalDeriv_mul, polyTotalDeriv_C, polyTotalDeriv_prod, Polynomial.map_C,
    Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, Polynomial.map_prod,
    map_prod (Polynomial.aeval (R := K) y)]
  have htr : toKS.toRingHom (MvPolynomial.C c * Bprod ^ (totDeg - deg_d)) =
      toKS (MvPolynomial.C c * Bprod ^ (totDeg - deg_d)) := rfl
  rw [htr]
  have hC_s : toKS (MvPolynomial.C c) = algebraMap ℝ K c := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hC_val : toKS (MvPolynomial.C c * Bprod ^ (totDeg - deg_d)) =
      algebraMap ℝ K c * BprodK ^ (totDeg - deg_d) := by
    rw [map_mul, map_pow, hBprod_eq, hC_s]
  have hdC_val : toKS (MvPolynomial.pderiv i (MvPolynomial.C c * Bprod ^ (totDeg - deg_d))) =
      algebraMap ℝ K c * ((totDeg - deg_d : ℕ) : K) *
        BprodK ^ (totDeg - deg_d - 1) * dBprod := by
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul,
      Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_mul, map_mul, map_mul,
      map_pow, map_natCast, hBprod_eq, hC_s]
    ring
  rw [hC_val, hdC_val]
  have hprod_w : ∀ s : Finset (RealIdx n),
      ∏ j ∈ s, Polynomial.aeval y ((mkWPoly B A j ^ d j).map toKS.toRingHom) =
        BprodK ^ (∑ j ∈ s, d j) * ∏ j ∈ s, toK (MvPolynomial.X j) ^ d j := by
    intro s
    have ht : ∀ j : RealIdx n,
        Polynomial.aeval y ((mkWPoly B A j ^ d j).map toKS.toRingHom) =
          BprodK ^ d j * toK (MvPolynomial.X j) ^ d j := by
      intro j; rw [Polynomial.map_pow, map_pow, mkWPoly_aeval toK B A y hBA j, hBprod_eq, mul_pow]
    simp_rw [ht, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hdeg_eq : ∑ j : RealIdx n, d j = deg_d :=
    (Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)).symm
  rw [hprod_w Finset.univ, hdeg_eq]
  have hsum_j : ∑ j : RealIdx n,
      (∏ r ∈ Finset.univ.erase j, Polynomial.aeval y ((mkWPoly B A r ^ d r).map toKS.toRingHom)) *
        polyTotalDeriv toKS y dφ i (mkWPoly B A j ^ d j) =
      (deg_d : K) * BprodK ^ (deg_d - 1) * dBprod * (∏ j : RealIdx n, toK (MvPolynomial.X j) ^ d j) +
      BprodK ^ deg_d * ∑ j : RealIdx n,
        (d j : K) * toK (MvPolynomial.X j) ^ (d j - 1) *
          (∏ r ∈ Finset.univ.erase j, toK (MvPolynomial.X r) ^ d r) * dx j := by
    have hstep : ∀ j : RealIdx n,
        (∏ r ∈ Finset.univ.erase j, Polynomial.aeval y ((mkWPoly B A r ^ d r).map toKS.toRingHom)) *
          polyTotalDeriv toKS y dφ i (mkWPoly B A j ^ d j) =
        (d j : K) * BprodK ^ (deg_d - 1) * dBprod * (∏ r : RealIdx n, toK (MvPolynomial.X r) ^ d r) +
        BprodK ^ deg_d * ((d j : K) * toK (MvPolynomial.X j) ^ (d j - 1) *
          (∏ r ∈ Finset.univ.erase j, toK (MvPolynomial.X r) ^ d r) * dx j) := by
      intro j
      rw [hprod_w (Finset.univ.erase j), polyTotalDeriv_pow, mkWPoly_aeval toK B A y hBA j,
        hBprod_eq, mkWPoly_deriv toK B A y dφ i hB_ne hBA j]
      cases hdj : d j with
      | zero => simp
      | succ m =>
        have hsum_er : (∑ r ∈ Finset.univ.erase j, d r) + (m + 1) = deg_d := by
          rw [← hdeg_eq, ← hdj, Finset.sum_erase_add _ _ (Finset.mem_univ j)]
        have hB1 : BprodK ^ (∑ r ∈ Finset.univ.erase j, d r) * BprodK ^ m = BprodK ^ (deg_d - 1) := by
          rw [← pow_add]; congr 1; omega
        have hB2 : BprodK ^ (∑ r ∈ Finset.univ.erase j, d r) * BprodK ^ m * BprodK = BprodK ^ deg_d := by
          rw [hB1, ← pow_succ]; congr 1; omega
        have hXprod : (∏ r ∈ Finset.univ.erase j, toK (MvPolynomial.X r) ^ d r) *
            toK (MvPolynomial.X j) ^ (m + 1) = ∏ r : RealIdx n, toK (MvPolynomial.X r) ^ d r := by
          rw [← hdj]; exact Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)
        rw [mul_pow, Nat.add_sub_cancel]
        have hXmul : toK (MvPolynomial.X j) ^ m * toK (MvPolynomial.X j) =
            toK (MvPolynomial.X j) ^ (m + 1) := (pow_succ _ _).symm
        calc BprodK ^ (∑ r ∈ Finset.univ.erase j, d r) *
              (∏ r ∈ Finset.univ.erase j, toK (MvPolynomial.X r) ^ d r) *
              ((↑(m + 1) : K) * (BprodK ^ m * toK (MvPolynomial.X j) ^ m) *
                (dBprod * toK (MvPolynomial.X j) + BprodK * dx j))
            = (↑(m + 1) : K) * (BprodK ^ (∑ r ∈ Finset.univ.erase j, d r) * BprodK ^ m) * dBprod *
                ((∏ r ∈ Finset.univ.erase j, toK (MvPolynomial.X r) ^ d r) *
                  (toK (MvPolynomial.X j) ^ m * toK (MvPolynomial.X j))) +
              (BprodK ^ (∑ r ∈ Finset.univ.erase j, d r) * BprodK ^ m * BprodK) *
                ((↑(m + 1) : K) * toK (MvPolynomial.X j) ^ m *
                  (∏ r ∈ Finset.univ.erase j, toK (MvPolynomial.X r) ^ d r) * dx j) := by ring
          _ = _ := by rw [hB2, hB1, hXmul, hXprod]
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 1
    have hcast : (∑ j : RealIdx n, (d j : K)) = (deg_d : K) := by
      rw [← Nat.cast_sum, hdeg_eq]
    rw [hcast]
  rw [hsum_j]
  have hB_comb : ((totDeg - deg_d : ℕ) : K) * BprodK ^ (totDeg - deg_d - 1) * BprodK ^ deg_d +
      BprodK ^ (totDeg - deg_d) * ((deg_d : K) * BprodK ^ (deg_d - 1)) =
      (totDeg : K) * BprodK ^ (totDeg - 1) := by
    by_cases h1 : totDeg = deg_d
    · rw [h1, Nat.sub_self, Nat.cast_zero, zero_mul, zero_mul, zero_add, pow_zero, one_mul]
    · by_cases h2 : deg_d = 0
      · rw [h2, Nat.sub_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero, pow_zero, mul_one]
      · have hp1 : BprodK ^ (totDeg - deg_d - 1) * BprodK ^ deg_d = BprodK ^ (totDeg - 1) := by
          rw [← pow_add]; congr 1; omega
        have hp2 : BprodK ^ (totDeg - deg_d) * BprodK ^ (deg_d - 1) = BprodK ^ (totDeg - 1) := by
          rw [← pow_add]; congr 1; omega
        have hcast : ((totDeg - deg_d : ℕ) : K) + (deg_d : K) = (totDeg : K) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hle]
        calc ((totDeg - deg_d : ℕ) : K) * BprodK ^ (totDeg - deg_d - 1) * BprodK ^ deg_d +
              BprodK ^ (totDeg - deg_d) * ((deg_d : K) * BprodK ^ (deg_d - 1))
            = (((totDeg - deg_d : ℕ) : K) + (deg_d : K)) * BprodK ^ (totDeg - 1) := by
              rw [mul_assoc, hp1]
              have : BprodK ^ (totDeg - deg_d) * ((deg_d : K) * BprodK ^ (deg_d - 1)) =
                  (deg_d : K) * (BprodK ^ (totDeg - deg_d) * BprodK ^ (deg_d - 1)) := by ring
              rw [this, hp2]; ring
          _ = (totDeg : K) * BprodK ^ (totDeg - 1) := by rw [hcast]
  have hB_tot : BprodK ^ (totDeg - deg_d) * BprodK ^ deg_d = BprodK ^ totDeg := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have hpart2 : ∑ j : RealIdx n,
        algebraMap ℝ K c * BprodK ^ (totDeg - deg_d) *
          (BprodK ^ deg_d * ((d j : K) * toK (MvPolynomial.X j) ^ (d j - 1) *
            (∏ r ∈ Finset.univ.erase j, toK (MvPolynomial.X r) ^ d r) * dx j)) =
      ∑ j : RealIdx n,
        BprodK ^ totDeg * (algebraMap ℝ K c * (d j : K) *
          toK (MvPolynomial.X j) ^ (d j - 1) *
          (∏ r ∈ Finset.univ.erase j, toK (MvPolynomial.X r) ^ d r) * dx j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (algebraMap ℝ K c * (d j : K) * toK (MvPolynomial.X j) ^ (d j - 1) *
      (∏ r ∈ Finset.univ.erase j, toK (MvPolynomial.X r) ^ d r) * dx j) * hB_tot
  rw [hpart2, ← Finset.mul_sum]
  linear_combination (algebraMap ℝ K c * dBprod *
    (∏ j : RealIdx n, toK (MvPolynomial.X j) ^ d j)) * hB_comb

private lemma mkSubstPoly_deriv {n : ℕ} {S : Finset (RealIdx n)} {K : Type*} [Field K] [Algebra ℝ K]
    (toK : MvPolynomial (RealIdx n) ℝ →ₐ[ℝ] K)
    (B : RealIdx n → MvPolynomial S ℝ) (A : RealIdx n → Polynomial (MvPolynomial S ℝ))
    (y dφ : K) (i : S)
    (hB_ne : ∀ j : RealIdx n, (toK.comp (MvPolynomial.rename Subtype.val)) (B j) ≠ 0)
    (hBA : ∀ j : RealIdx n, (toK.comp (MvPolynomial.rename Subtype.val)) (B j) * toK (MvPolynomial.X j) =
      Polynomial.aeval y ((A j).map (toK.comp (MvPolynomial.rename Subtype.val)).toRingHom))
    (f : MvPolynomial (RealIdx n) ℝ) (hf0 : toK f = 0) :
    let toKS := toK.comp (MvPolynomial.rename Subtype.val)
    let BprodK := ∏ j : RealIdx n, toKS (B j)
    let dx (j : RealIdx n) : K :=
      if hj : j ∈ S then (if (⟨j, hj⟩ : S) = i then 1 else 0)
      else
        let Bj := toKS (B j)
        let Aj := Polynomial.aeval y ((A j).map toKS.toRingHom)
        let dB := toKS (MvPolynomial.pderiv i (B j))
        let dA := polyTotalDeriv toKS y dφ i (A j)
        (dA * Bj - Aj * dB) / Bj ^ 2
    polyTotalDeriv toKS y dφ i (mkSubstPoly B A f) =
      BprodK ^ f.totalDegree * ∑ j : RealIdx n, toK (MvPolynomial.pderiv j f) * dx j := by
  intro toKS BprodK dx
  unfold mkSubstPoly
  rw [polyTotalDeriv_sum]
  have hterm_eq : ∀ d ∈ f.support,
      polyTotalDeriv toKS y dφ i
        (Polynomial.C (MvPolynomial.C (f.coeff d) * (∏ j : RealIdx n, B j) ^ (f.totalDegree - d.sum fun _ e => e)) *
          ∏ j : RealIdx n, mkWPoly B A j ^ d j) =
      (f.totalDegree : K) * BprodK ^ (f.totalDegree - 1) * toKS (MvPolynomial.pderiv i (∏ j : RealIdx n, B j)) *
        (algebraMap ℝ K (f.coeff d) * ∏ j : RealIdx n, toK (MvPolynomial.X j) ^ d j) +
      BprodK ^ f.totalDegree * ∑ j : RealIdx n,
        algebraMap ℝ K (f.coeff d) * (d j : K) * toK (MvPolynomial.X j) ^ (d j - 1) *
          (∏ r ∈ Finset.univ.erase j, toK (MvPolynomial.X r) ^ d r) * dx j :=
    fun d hd => mkSubstPoly_monomial_deriv toK B A y dφ i hB_ne hBA (f.coeff d) f.totalDegree d
      (MvPolynomial.le_totalDegree hd)
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hvan1 : ∑ d ∈ f.support, algebraMap ℝ K (f.coeff d) *
      ∏ j : RealIdx n, toK (MvPolynomial.X j) ^ d j = 0 := by
    rw [← hf0]
    conv_rhs => rw [f.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
    have hC : toK (MvPolynomial.C (f.coeff d)) = algebraMap ℝ K (f.coeff d) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rw [hC]
    simp only [Finsupp.prod, map_pow]
    congr 1
    refine (Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
    have h0 : d j = 0 := by simpa [Finsupp.mem_support_iff] using hj
    simp [h0]
  rw [hvan1, mul_zero, zero_add, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.pderiv_monomial]
  by_cases hdj : d j = 0
  · simp [hdj]
  · rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
    have hC : toK (MvPolynomial.C (f.coeff d * (d j : ℝ))) =
        algebraMap ℝ K (f.coeff d * (d j : ℝ)) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rw [hC]
    simp only [Finsupp.prod, map_pow, map_mul, map_natCast]
    have hprod_eq : ∏ r ∈ (d - Finsupp.single j (1 : ℕ)).support,
          toK (MvPolynomial.X r) ^ (d - Finsupp.single j (1 : ℕ)) r =
        toK (MvPolynomial.X j) ^ (d j - 1) *
          ∏ r ∈ Finset.univ.erase j, toK (MvPolynomial.X r) ^ d r := by
      have hfull : ∏ r ∈ (d - Finsupp.single j (1 : ℕ)).support,
          toK (MvPolynomial.X r) ^ (d - Finsupp.single j (1 : ℕ)) r =
          ∏ r : RealIdx n, toK (MvPolynomial.X r) ^ (d - Finsupp.single j (1 : ℕ)) r := by
        refine Finset.prod_subset (Finset.subset_univ _) fun r _ hr => ?_
        have h0 : (d - Finsupp.single j (1 : ℕ)) r = 0 := by simpa [Finsupp.mem_support_iff] using hr
        simp [h0]
      rw [hfull, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun r hr => ?_
        have hne : r ≠ j := Finset.ne_of_mem_erase hr
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne, Nat.sub_zero]
    rw [hprod_eq]
    ring

private lemma exists_primitive_elem_real {n k : ℕ} {X W' : Set (HSpace n)}
    (hX : ProjAlg n X) (hWX : W' ⊆ X)
    (hW_shadow : ∀ l : Fin (2 * k + 1) → HSpace n →L[ℂ] ℂ,
      ∃ (e : ℕ) (P : (Fin (2 * k + 1) → Fin (e + 1)) → ℂ),
        P ∈ Metric.sphere 0 1 ∧ ∀ x ∈ W', ∑ j, P j * ∏ a, l a x ^ (j a).val = 0)
    [hP : (realVanishingIdeal W').IsPrime] :
    ∃ (S : Finset (RealIdx n)) (y : FractionRing (MvPolynomial (RealIdx n) ℝ ⧸ realVanishingIdeal W')),
      S.card ≤ 2 * k ∧
      AlgebraicIndependent ℝ (fun i : S => fracToK (realVanishingIdeal W') (MvPolynomial.X i.val)) ∧
      FiniteDimensional (IntermediateField.adjoin ℝ (Set.range (fun i : S => fracToK (realVanishingIdeal W') (MvPolynomial.X i.val))))
        (FractionRing (MvPolynomial (RealIdx n) ℝ ⧸ realVanishingIdeal W')) ∧
      IntermediateField.adjoin (IntermediateField.adjoin ℝ (Set.range (fun i : S => fracToK (realVanishingIdeal W') (MvPolynomial.X i.val)))) {y} = ⊤ := by
  let P := realVanishingIdeal W'
  let Rℝ := MvPolynomial (RealIdx n) ℝ
  let Kℝ := FractionRing (Rℝ ⧸ P)
  let toK : Rℝ →ₐ[ℝ] Kℝ := fracToK P
  let good (S : Finset (RealIdx n)) : Prop :=
    AlgebraicIndependent ℝ (fun i : S => toK (MvPolynomial.X i.val))
  have hex : ∃ S : Finset (RealIdx n), good S := ⟨∅, by
    dsimp only [good]
    rw [algebraicIndependent_iff]
    intro p hp
    have haev : MvPolynomial.aeval (fun i : (∅ : Finset (RealIdx n)) => toK (MvPolynomial.X i.val)) p =
        algebraMap ℝ Kℝ (MvPolynomial.isEmptyAlgEquiv ℝ (∅ : Finset (RealIdx n)) p) := by
      have hp' := (MvPolynomial.isEmptyAlgEquiv ℝ (∅ : Finset (RealIdx n))).symm_apply_apply p
      conv_lhs => rw [← hp']
      change MvPolynomial.aeval _ (MvPolynomial.C _) = _
      simp
    rw [hp] at haev
    have hc0 : MvPolynomial.isEmptyAlgEquiv ℝ (∅ : Finset (RealIdx n)) p = 0 :=
      (algebraMap ℝ Kℝ).injective (by rw [map_zero, ← haev])
    exact (MvPolynomial.isEmptyAlgEquiv ℝ (∅ : Finset (RealIdx n))).injective (by simpa using hc0)⟩
  have hnonempty : (Finset.univ.filter good).Nonempty := by
    obtain ⟨S, hS⟩ := hex
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image (Finset.univ.filter good) Finset.card hnonempty
  have hSind : AlgebraicIndependent ℝ (fun i : S => toK (MvPolynomial.X i.val)) :=
    (Finset.mem_filter.mp hSmem).2
  have hS_card : S.card ≤ 2 * k := by
    by_contra hgt
    have hge : 2 * k + 1 ≤ S.card := by omega
    let eS := S.equivFin.symm
    let idx : Fin (2 * k + 1) → RealIdx n := fun r => (eS ⟨r.val, lt_of_lt_of_le r.isLt hge⟩).val
    apply shadow_dep_real hX hWX hW_shadow idx
    have hind_K : AlgebraicIndependent ℝ (fun r : Fin (2 * k + 1) => toK (MvPolynomial.X (idx r))) := by
      refine hSind.comp (fun r : Fin (2 * k + 1) => eS ⟨r.val, lt_of_lt_of_le r.isLt hge⟩) ?_
      intro r₁ r₂ heq
      have h1 := eS.injective heq
      exact Fin.ext (congrArg (fun x : Fin S.card => x.val) h1)
    rw [algebraicIndependent_iff] at hind_K ⊢
    intro p hp
    apply hind_K p
    have hcomp : (fun r : Fin (2 * k + 1) => toK (MvPolynomial.X (idx r))) =
        ⇑(IsScalarTower.toAlgHom ℝ (Rℝ ⧸ P) Kℝ) ∘
          fun r : Fin (2 * k + 1) => Ideal.Quotient.mk P (MvPolynomial.X (idx r)) := rfl
    rw [hcomp, ← algHom_aeval, hp, map_zero]
  let F_S : IntermediateField ℝ Kℝ :=
    IntermediateField.adjoin ℝ (Set.range (fun i : S => toK (MvPolynomial.X i.val)))
  have hSalg_x : ∀ a : RealIdx n, IsAlgebraic F_S (toK (MvPolynomial.X a)) := fun a =>
    isAlgebraic_of_maximal_indep (fun r : RealIdx n => toK (MvPolynomial.X r)) S hSind
      (fun T hT => hSmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩)) a
  have hE_eq_top : IntermediateField.adjoin F_S (Set.range (fun a : RealIdx n => toK (MvPolynomial.X a))) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨⟨num, den⟩, hz_eq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Rℝ ⧸ P)) z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective num
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective den.val
    have hmem_toK : ∀ r : Rℝ, toK r ∈
        IntermediateField.adjoin F_S (Set.range (fun a : RealIdx n => toK (MvPolynomial.X a))) := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c =>
        exact (IntermediateField.adjoin F_S _).algebraMap_mem (algebraMap ℝ F_S c)
      | add r₁ r₂ h₁ h₂ =>
        rw [map_add]; exact (IntermediateField.adjoin F_S _).add_mem h₁ h₂
      | mul_X r₁ a h₁ =>
        rw [map_mul]
        exact (IntermediateField.adjoin F_S _).mul_mem h₁
          (IntermediateField.subset_adjoin F_S _ ⟨a, rfl⟩)
    have hdiv_eq : z = toK p / toK q := by
      rw [← hz_eq]
      change IsLocalization.mk' Kℝ (Ideal.Quotient.mk P p) den = _
      rw [mk'_eq_div_fractionRing]
      change algebraMap (Rℝ ⧸ P) Kℝ (Ideal.Quotient.mk P p) / algebraMap (Rℝ ⧸ P) Kℝ den.val = _
      rw [← hq]
      rfl
    rw [hdiv_eq]
    exact (IntermediateField.adjoin F_S _).div_mem (hmem_toK p) (hmem_toK q)
  have hfin_adjoin : FiniteDimensional F_S
      (IntermediateField.adjoin F_S (Set.range (fun a : RealIdx n => toK (MvPolynomial.X a)))) :=
    @IntermediateField.finiteDimensional_adjoin F_S _ Kℝ _ _
      (Set.range (fun a : RealIdx n => toK (MvPolynomial.X a)))
      (Set.finite_range _).to_subtype fun w hw => by
        obtain ⟨a, rfl⟩ := hw
        exact (hSalg_x a).isIntegral
  have hfin_Kℝ : FiniteDimensional F_S Kℝ := by
    let eTop := (IntermediateField.equivOfEq hE_eq_top).trans IntermediateField.topEquiv
    exact Module.Finite.equiv eTop.toLinearEquiv
  have hchar0_FS : CharZero F_S :=
    charZero_of_injective_algebraMap (algebraMap ℝ F_S).injective
  have hint_Kℝ : Algebra.IsIntegral F_S Kℝ :=
    @Algebra.IsIntegral.of_finite F_S Kℝ _ _ _ hfin_Kℝ
  have hsep_Kℝ : Algebra.IsSeparable F_S Kℝ :=
    ⟨fun x => @Irreducible.separable F_S _ hchar0_FS (minpoly F_S x)
      (minpoly.irreducible (hint_Kℝ.isIntegral x))⟩
  obtain ⟨y, hy_top⟩ := @Field.exists_primitive_element F_S Kℝ _ _ _ hfin_Kℝ hsep_Kℝ
  exact ⟨S, y, hS_card, hSind, hfin_Kℝ, hy_top⟩

private lemma build_G_A_B_abstract {n : ℕ} {K : Type*} [Field K] [Algebra ℝ K]
    (toK : MvPolynomial (RealIdx n) ℝ →ₐ[ℝ] K)
    (P : Ideal (MvPolynomial (RealIdx n) ℝ))
    (htoK_zero : ∀ f : MvPolynomial (RealIdx n) ℝ, toK f = 0 ↔ f ∈ P)
    (S : Finset (RealIdx n)) (y : K)
    (hSind : AlgebraicIndependent ℝ (fun i : S => toK (MvPolynomial.X i.val)))
    (hfin_K : FiniteDimensional
      (IntermediateField.adjoin ℝ (Set.range (fun i : S => toK (MvPolynomial.X i.val)))) K)
    (hy_top : IntermediateField.adjoin
      (IntermediateField.adjoin ℝ (Set.range (fun i : S => toK (MvPolynomial.X i.val)))) {y} = ⊤) :
    let toKS : MvPolynomial S ℝ →ₐ[ℝ] K := toK.comp (MvPolynomial.rename Subtype.val)
    ∃ (G : Polynomial (MvPolynomial S ℝ))
      (B : RealIdx n → MvPolynomial S ℝ) (A : RealIdx n → Polynomial (MvPolynomial S ℝ))
      (gens : Finset (MvPolynomial (RealIdx n) ℝ))
      (D_gen : MvPolynomial (RealIdx n) ℝ → MvPolynomial S ℝ)
      (Q_gen : MvPolynomial (RealIdx n) ℝ → Polynomial (MvPolynomial S ℝ)),
      (∀ j, B j ≠ 0) ∧
      (∀ j, toKS (B j) ≠ 0) ∧
      Ideal.span (↑gens : Set (MvPolynomial (RealIdx n) ℝ)) = P ∧
      (∀ f ∈ gens, D_gen f ≠ 0) ∧
      Polynomial.aeval y (G.map toKS.toRingHom) = 0 ∧
      Polynomial.aeval y ((Polynomial.derivative G).map toKS.toRingHom) ≠ 0 ∧
      (∀ j, toKS (B j) * toK (MvPolynomial.X j) = Polynomial.aeval y ((A j).map toKS.toRingHom)) ∧
      (∀ f ∈ gens, Polynomial.C (D_gen f) * mkSubstPoly B A f = Q_gen f * G) := by
  intro toKS
  let F_S : IntermediateField ℝ K :=
    IntermediateField.adjoin ℝ (Set.range (fun i : S => toK (MvPolynomial.X i.val)))
  have hchar0_FS : CharZero F_S :=
    charZero_of_injective_algebraMap (algebraMap ℝ F_S).injective
  have hint_K : Algebra.IsIntegral F_S K :=
    @Algebra.IsIntegral.of_finite F_S K _ _ _ hfin_K
  let toFS : MvPolynomial S ℝ →ₐ[ℝ] F_S :=
    MvPolynomial.aeval (fun i : S => (⟨toK (MvPolynomial.X i.val),
      IntermediateField.subset_adjoin ℝ _ ⟨i, rfl⟩⟩ : F_S))
  have htoFS_val : ∀ p : MvPolynomial S ℝ, (toFS p).val = toKS p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp [toFS, toKS]
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X p₁ i h₁ =>
      simp only [map_mul, IntermediateField.coe_mul, h₁]
      congr 1
      simp only [toFS, toKS, MvPolynomial.aeval_X, AlgHom.comp_apply, MvPolynomial.rename_X]
  have htoKS_aeval : ∀ q : MvPolynomial S ℝ,
      toKS q = MvPolynomial.aeval (fun i : S => toK (MvPolynomial.X i.val)) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [toKS]
    | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X q₁ i h₁ =>
      rw [map_mul, map_mul, h₁]
      congr 1
      simp only [toKS, MvPolynomial.aeval_X, AlgHom.comp_apply, MvPolynomial.rename_X]
  have htoFS_inj : Function.Injective toFS := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    apply algebraicIndependent_iff.mp hSind p
    have hval := congrArg Subtype.val hp
    rw [htoFS_val, htoKS_aeval] at hval
    exact hval
  have hy_int : IsIntegral F_S y := hint_K.isIntegral y
  let mY : Polynomial F_S := minpoly F_S y
  obtain ⟨D_G, G, hDG_ne, hG_lift⟩ := clear_denom_FS (fun i : S => toK (MvPolynomial.X i.val)) mY
  have hDG_poly_ne : D_G ≠ 0 := fun h0 => hDG_ne (by rw [h0, map_zero])
  have hG_y : Polynomial.aeval y (G.map toKS.toRingHom) = 0 := by
    rw [aeval_map_subalg_val F_S toFS toKS htoFS_val, hG_lift, map_mul,
      Polynomial.aeval_C, minpoly.aeval F_S y, mul_zero]
  have hdG_y : Polynomial.aeval y ((Polynomial.derivative G).map toKS.toRingHom) ≠ 0 := by
    rw [aeval_map_subalg_val F_S toFS toKS htoFS_val]
    have hdm : (Polynomial.derivative G).map toFS.toRingHom =
        Polynomial.derivative (G.map toFS.toRingHom) :=
      (Polynomial.derivative_map G toFS.toRingHom).symm
    rw [hdm, hG_lift, Polynomial.derivative_C_mul, map_mul, Polynomial.aeval_C]
    have hirr : Irreducible mY := minpoly.irreducible hy_int
    have hsep : Polynomial.Separable mY := @Irreducible.separable F_S _ hchar0_FS mY hirr
    have hmY'_ne : Polynomial.aeval y (Polynomial.derivative mY) ≠ 0 := by
      intro h0
      obtain ⟨a, b, hab⟩ := hsep
      have hev := congrArg (Polynomial.aeval y) hab
      rw [map_add, map_mul, map_mul, map_one, minpoly.aeval F_S y, h0, mul_zero, mul_zero,
        add_zero] at hev
      exact zero_ne_one hev
    exact mul_ne_zero (fun h0 => hDG_ne (Subtype.ext h0)) hmY'_ne
  have hpoly_sub : IntermediateField.adjoin F_S {y} ≤
      ({ carrier := {z : K | ∃ p : Polynomial F_S, Polynomial.aeval y p = z}
         add_mem' := by
           rintro _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩; exact ⟨p₁ + p₂, map_add _ _ _⟩
         zero_mem' := ⟨0, map_zero _⟩
         mul_mem' := by
           rintro _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩; exact ⟨p₁ * p₂, map_mul _ _ _⟩
         one_mem' := ⟨1, map_one _⟩
         inv_mem' := by
           rintro _ ⟨p, rfl⟩
           by_cases hp0 : Polynomial.aeval y p = 0
           · rw [hp0, inv_zero]; exact ⟨0, map_zero _⟩
           · have hndvd : ¬ mY ∣ p := fun h => hp0 (by
               obtain ⟨q, rfl⟩ := h; rw [map_mul, minpoly.aeval F_S y, zero_mul])
             have hcop : IsCoprime mY p :=
               (minpoly.irreducible hy_int).coprime_iff_not_dvd.mpr hndvd
             obtain ⟨a, b, hab⟩ := hcop
             have hev := congrArg (Polynomial.aeval y) hab
             rw [map_add, map_mul, map_mul, map_one, minpoly.aeval F_S y, mul_zero, zero_add] at hev
             refine ⟨b, ?_⟩
             exact eq_inv_of_mul_eq_one_left hev
         algebraMap_mem' := fun c => ⟨Polynomial.C c, Polynomial.aeval_C y c⟩ } : IntermediateField F_S K) := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨Polynomial.X, Polynomial.aeval_X y⟩
  have hXj_poly : ∀ j : RealIdx n, ∃ Pj : Polynomial F_S, Polynomial.aeval y Pj = toK (MvPolynomial.X j) := by
    intro j
    have hmem : toK (MvPolynomial.X j) ∈ IntermediateField.adjoin F_S {y} := by rw [hy_top]; trivial
    exact hpoly_sub hmem
  choose Pj hPj using hXj_poly
  choose B A hB_toFS hBA_lift using fun j : RealIdx n =>
    clear_denom_FS (fun i : S => toK (MvPolynomial.X i.val)) (Pj j)
  have hB_ne : ∀ j : RealIdx n, B j ≠ 0 := fun j h0 => hB_toFS j (by rw [h0, map_zero])
  have hB_K_ne : ∀ j : RealIdx n, toKS (B j) ≠ 0 := fun j h0 =>
    hB_toFS j (Subtype.ext (by rw [htoFS_val]; exact h0))
  have hBA_y : ∀ j : RealIdx n, toKS (B j) * toK (MvPolynomial.X j) =
      Polynomial.aeval y ((A j).map toKS.toRingHom) := by
    intro j
    rw [aeval_map_subalg_val F_S toFS toKS htoFS_val, hBA_lift j, map_mul,
      Polynomial.aeval_C, hPj j]
    change toKS (B j) * toK (MvPolynomial.X j) = (toFS (B j)).val * toK (MvPolynomial.X j)
    rw [htoFS_val]
  have hPfg : P.FG := IsNoetherian.noetherian P
  obtain ⟨gens, hgens⟩ := hPfg
  have hdiv_gen : ∀ f : MvPolynomial (RealIdx n) ℝ, f ∈ P →
      ∃ (Df : MvPolynomial S ℝ) (Qf : Polynomial (MvPolynomial S ℝ)),
        Df ≠ 0 ∧ Polynomial.C Df * mkSubstPoly B A f = Qf * G := by
    intro f hf
    have hev0 : Polynomial.aeval y ((mkSubstPoly B A f).map toFS.toRingHom) = 0 := by
      rw [← aeval_map_subalg_val F_S toFS toKS htoFS_val,
        mkSubstPoly_aeval toK B A y hBA_y f, (htoK_zero f).mpr hf, mul_zero]
    have hdvd : mY ∣ (mkSubstPoly B A f).map toFS.toRingHom := minpoly.dvd F_S y hev0
    obtain ⟨Q_F, hQF⟩ := hdvd
    obtain ⟨D_Q, Q_lift, hDQ_ne, hQ_lift⟩ :=
      clear_denom_FS (fun i : S => toK (MvPolynomial.X i.val)) Q_F
    have hDQ_poly_ne : D_Q ≠ 0 := fun h0 => hDQ_ne (by rw [h0, map_zero])
    refine ⟨D_G * D_Q, Q_lift, mul_ne_zero hDG_poly_ne hDQ_poly_ne, ?_⟩
    apply Polynomial.map_injective toFS.toRingHom htoFS_inj
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hQ_lift, hG_lift, hQF]
    change Polynomial.C (toFS (D_G * D_Q)) * (mY * Q_F) =
      Polynomial.C (toFS D_Q) * Q_F * (Polynomial.C (toFS D_G) * mY)
    rw [map_mul, Polynomial.C_mul]
    ring
  choose D_gen Q_gen hDQ_cond using fun f : MvPolynomial (RealIdx n) ℝ =>
    (show ∃ Df Qf, (f ∈ P → Df ≠ 0 ∧ Polynomial.C Df * mkSubstPoly B A f = Qf * G) from
      if hf : f ∈ P then
        let ⟨Df, Qf, h1, h2⟩ := hdiv_gen f hf
        ⟨Df, Qf, fun _ => ⟨h1, h2⟩⟩
      else ⟨1, 0, fun h => absurd h hf⟩)
  have hD_ne' : ∀ f ∈ gens, D_gen f ≠ 0 := fun f hf =>
    (hDQ_cond f (by rw [← hgens]; exact Ideal.subset_span hf)).1
  have hsubst_id' : ∀ f ∈ gens, Polynomial.C (D_gen f) * mkSubstPoly B A f = Q_gen f * G := fun f hf =>
    (hDQ_cond f (by rw [← hgens]; exact Ideal.subset_span hf)).2
  exact ⟨G, B, A, gens, D_gen, Q_gen, hB_ne, hB_K_ne, hgens, hD_ne', hG_y, hdG_y, hBA_y, hsubst_id'⟩

theorem exists_realParamCore {n k : ℕ} {X W' : Set (HSpace n)}
    (hX : ProjAlg n X) (hWX : W' ⊆ X)
    (hW_shadow : ∀ l : Fin (2 * k + 1) → HSpace n →L[ℂ] ℂ,
      ∃ (e : ℕ) (P : (Fin (2 * k + 1) → Fin (e + 1)) → ℂ),
        P ∈ Metric.sphere 0 1 ∧ ∀ x ∈ W', ∑ j, P j * ∏ a, l a x ^ (j a).val = 0)
    [hP : (realVanishingIdeal W').IsPrime] :
    Nonempty (RealParamCore n k (realVanishingIdeal W')) := by
  let P := realVanishingIdeal W'
  let Rℝ := MvPolynomial (RealIdx n) ℝ
  let Kℝ := FractionRing (Rℝ ⧸ P)
  have htoK_zero : ∀ f : Rℝ, fracToK P f = 0 ↔ f ∈ P := fun f => by
    have hinj := IsFractionRing.injective (Rℝ ⧸ P) Kℝ
    constructor
    · intro h0
      have hmk0 : Ideal.Quotient.mk P f = 0 := hinj (by rw [map_zero]; exact h0)
      exact (Ideal.Quotient.eq_zero_iff_mem).mp hmk0
    · intro hf
      change algebraMap (Rℝ ⧸ P) Kℝ (Ideal.Quotient.mk P f) = 0
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hf, map_zero]
  obtain ⟨S, y, hS_card, hSind, hfin_Kℝ, hy_top⟩ :=
    exists_primitive_elem_real hX hWX hW_shadow
  obtain ⟨⟨num_q, den_q⟩, hy_mk⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Rℝ ⧸ P)) y
  obtain ⟨numY, hnumY⟩ := Ideal.Quotient.mk_surjective num_q
  obtain ⟨denY, hdenY⟩ := Ideal.Quotient.mk_surjective den_q.val
  have hdenY_not : denY ∉ P := by
    intro hmem
    have h0 : den_q.val = 0 := by rw [← hdenY]; exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    exact nonZeroDivisors.ne_zero den_q.property h0
  have hy_eq : y = fracToK P numY / fracToK P denY := by
    rw [← hy_mk]
    change IsLocalization.mk' Kℝ num_q den_q = _
    rw [mk'_eq_div_fractionRing]
    change algebraMap (Rℝ ⧸ P) Kℝ num_q / algebraMap (Rℝ ⧸ P) Kℝ den_q.val = _
    rw [← hnumY, ← hdenY]
    rfl
  obtain ⟨G, B, A, gens, D_gen, Q_gen, hB_ne, hB_K_ne, hgens, hD_ne', hG_y, hdG_y, hBA_y, hsubst_id'⟩ :=
    build_G_A_B_abstract (fracToK P) P htoK_zero S y hSind hfin_Kℝ hy_top
  exact ⟨{
    S := S
    hS_card := hS_card
    hS_ind := hSind
    numY := numY
    denY := denY
    hdenY_not := hdenY_not
    G := G
    B := B
    A := A
    hB_ne := hB_ne
    gens := gens
    hgens := hgens
    D_gen := D_gen
    Q_gen := Q_gen
    hD_ne := hD_ne'
    hG_y := by rw [← hy_eq]; exact hG_y
    hdG_y := by rw [← hy_eq]; exact hdG_y
    hBA_y := fun j => by rw [← hy_eq]; exact hBA_y j
    substPoly := mkSubstPoly B A
    hsubst_eval := mkSubstPoly_eval B A
    hsubst_id := hsubst_id'
    hsubst_deriv := fun f i dφ hfP => by
      have hf0 : fracToK P f = 0 := (htoK_zero f).mpr hfP
      have h := mkSubstPoly_deriv (fracToK P) B A y dφ i hB_K_ne hBA_y f hf0
      change polyTotalDeriv (fracToKS P S) (fracToK P numY / fracToK P denY) dφ i (mkSubstPoly B A f) = _
      rw [← hy_eq]
      exact h
  }⟩

end
end HodgeH3.AlgChart

/- -------------------------------------------------------------------------
   PART: H3_Mod2a2_DerivDichotomy
   ------------------------------------------------------------------------- -/

namespace HodgeH3.DerivDichotomy

open OMA.S_wp_hodge_conjecture HodgeH3.Forms HodgeH3.PolyAlg HodgeH3.AlgChart
open Set Filter
open scoped BigOperators Classical Topology

noncomputable section

/- =========================================================================
   SECTION 1: COMPLEX FRACTION FIELD, EMBEDDING `Kℝ ↪ Kℂ`, AND `EvalAtC`
   ========================================================================= -/

private lemma mk'_eq_div_frac {R : Type*} [CommRing R] [IsDomain R]
    (num : R) (den : nonZeroDivisors R) :
    IsLocalization.mk' (FractionRing R) num den =
      algebraMap R (FractionRing R) num / algebraMap R (FractionRing R) den.val := by
  have hden : algebraMap R (FractionRing R) den.val ≠ 0 :=
    (map_ne_zero_iff (algebraMap R (FractionRing R))
      (IsFractionRing.injective R (FractionRing R))).mpr (nonZeroDivisors.ne_zero den.property)
  rw [eq_div_iff hden, mul_comm]
  exact IsLocalization.mk'_spec' (FractionRing R) num den

def fracToKC {n : ℕ} (W' : Set (HSpace n)) [(complexVanishingIdeal W').IsPrime] :
    MvPolynomial (RealIdx n) ℂ →ₐ[ℂ]
      FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W') :=
  (IsScalarTower.toAlgHom ℂ (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')
    (FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W'))).comp
    (Ideal.Quotient.mkₐ ℂ (complexVanishingIdeal W'))

lemma fracToKC_eq_zero_iff {n : ℕ} (W' : Set (HSpace n)) [(complexVanishingIdeal W').IsPrime]
    (q : MvPolynomial (RealIdx n) ℂ) :
    fracToKC W' q = 0 ↔ q ∈ complexVanishingIdeal W' := by
  have hinj := IsFractionRing.injective
    (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')
    (FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W'))
  constructor
  · intro h0
    have hmk : Ideal.Quotient.mk (complexVanishingIdeal W') q = 0 :=
      hinj (by rw [map_zero]; exact h0)
    exact (Ideal.Quotient.eq_zero_iff_mem).mp hmk
  · intro hq
    change algebraMap (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')
      (FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W'))
      (Ideal.Quotient.mk (complexVanishingIdeal W') q) = 0
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hq, map_zero]

lemma mvRe_map_ofReal {ι : Type*} (f : MvPolynomial ι ℝ) :
    mvRe (MvPolynomial.map Complex.ofRealHom f) = f := by
  ext d
  rw [mvRe_coeff, MvPolynomial.coeff_map]
  simp

lemma mvIm_map_ofReal {ι : Type*} (f : MvPolynomial ι ℝ) :
    mvIm (MvPolynomial.map Complex.ofRealHom f) = 0 := by
  ext d
  rw [mvIm_coeff, MvPolynomial.coeff_map]
  simp

private def embedRCBase {n : ℕ} (W' : Set (HSpace n)) [(realVanishingIdeal W').IsPrime]
    [(complexVanishingIdeal W').IsPrime] :
    (MvPolynomial (RealIdx n) ℝ ⧸ realVanishingIdeal W') →+*
      FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W') :=
  Ideal.Quotient.lift (realVanishingIdeal W')
    ((fracToKC W').toRingHom.comp (MvPolynomial.map Complex.ofRealHom))
    (fun a ha => by
      change fracToKC W' (MvPolynomial.map Complex.ofRealHom a) = 0
      rw [fracToKC_eq_zero_iff, mem_complexVanishingIdeal_iff, mvRe_map_ofReal, mvIm_map_ofReal]
      exact ⟨ha, (realVanishingIdeal W').zero_mem⟩)

private lemma embedRCBase_injective {n : ℕ} (W' : Set (HSpace n))
    [(realVanishingIdeal W').IsPrime] [(complexVanishingIdeal W').IsPrime] :
    Function.Injective (embedRCBase W') := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h0 : fracToKC W' (MvPolynomial.map Complex.ofRealHom a) = 0 := hx
  rw [fracToKC_eq_zero_iff, mem_complexVanishingIdeal_iff, mvRe_map_ofReal] at h0
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr h0.1

private def embedRCLift {n : ℕ} (W' : Set (HSpace n)) [(realVanishingIdeal W').IsPrime]
    [(complexVanishingIdeal W').IsPrime] :
    FractionRing (MvPolynomial (RealIdx n) ℝ ⧸ realVanishingIdeal W') →+*
      FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W') :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (RealIdx n) ℝ ⧸ realVanishingIdeal W'))
    (g := embedRCBase W') (fun y => by
      have hy0 : y.val ≠ 0 := nonZeroDivisors.ne_zero y.property
      have hby : embedRCBase W' y.val ≠ 0 :=
        fun h => hy0 (embedRCBase_injective W' (by rw [map_zero]; exact h))
      exact isUnit_iff_ne_zero.mpr hby)

def embedRC {n : ℕ} (W' : Set (HSpace n)) [(realVanishingIdeal W').IsPrime]
    [(complexVanishingIdeal W').IsPrime] :
    FractionRing (MvPolynomial (RealIdx n) ℝ ⧸ realVanishingIdeal W') →ₐ[ℝ]
      FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W') :=
  { toRingHom := embedRCLift W'
    commutes' := fun r => by
      have h1 : algebraMap ℝ (FractionRing (MvPolynomial (RealIdx n) ℝ ⧸ realVanishingIdeal W')) r =
          algebraMap (MvPolynomial (RealIdx n) ℝ ⧸ realVanishingIdeal W')
            (FractionRing (MvPolynomial (RealIdx n) ℝ ⧸ realVanishingIdeal W'))
            (Ideal.Quotient.mk (realVanishingIdeal W') (MvPolynomial.C r)) := rfl
      rw [h1]
      change embedRCLift W' (algebraMap _ _ (Ideal.Quotient.mk (realVanishingIdeal W') (MvPolynomial.C r))) = _
      unfold embedRCLift
      rw [IsLocalization.lift_eq]
      change fracToKC W' (MvPolynomial.map Complex.ofRealHom (MvPolynomial.C r)) = _
      rw [MvPolynomial.map_C]
      change fracToKC W' (MvPolynomial.C (r : ℂ)) = _
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      rfl }

lemma embedRC_fracToK {n : ℕ} (W' : Set (HSpace n)) [(realVanishingIdeal W').IsPrime]
    [(complexVanishingIdeal W').IsPrime] (f : MvPolynomial (RealIdx n) ℝ) :
    embedRC W' (fracToK (realVanishingIdeal W') f) =
      fracToKC W' (MvPolynomial.map Complex.ofRealHom f) := by
  change embedRCLift W' (algebraMap _ _ (Ideal.Quotient.mk (realVanishingIdeal W') f)) = _
  unfold embedRCLift
  rw [IsLocalization.lift_eq]
  rfl

lemma embedRC_fracToKS {n : ℕ} (W' : Set (HSpace n)) [(realVanishingIdeal W').IsPrime]
    [(complexVanishingIdeal W').IsPrime] (S : Finset (RealIdx n)) (p : MvPolynomial S ℝ) :
    embedRC W' (fracToKS (realVanishingIdeal W') S p) =
      fracToKC W' (MvPolynomial.map Complex.ofRealHom (MvPolynomial.rename Subtype.val p)) :=
  embedRC_fracToK W' (MvPolynomial.rename Subtype.val p)

lemma eval_complex_vanish_of_mem_realZeroLocus {n : ℕ} {W' : Set (HSpace n)} {x : HSpace n}
    (hx : x ∈ realZeroLocus (realVanishingIdeal W'))
    {q : MvPolynomial (RealIdx n) ℂ} (hq : q ∈ complexVanishingIdeal W') :
    MvPolynomial.eval (fun r => (unpack x r : ℂ)) q = 0 := by
  obtain ⟨hre, him⟩ := (mem_complexVanishingIdeal_iff W' q).mp hq
  rw [eval_complex_of_real_args, hx (mvRe q) hre, hx (mvIm q) him]
  simp

/- Partial evaluation relation from `Kℂ` to `ℂ` at a point `x ∈ realZeroLocus (realVanishingIdeal W')`. -/
def EvalAtC {n : ℕ} (W' : Set (HSpace n)) [(complexVanishingIdeal W').IsPrime]
    (x : HSpace n)
    (z : FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')) (v : ℂ) : Prop :=
  ∃ a b : MvPolynomial (RealIdx n) ℂ,
    MvPolynomial.eval (fun r => (unpack x r : ℂ)) b ≠ 0 ∧
    z = fracToKC W' a / fracToKC W' b ∧
    v = MvPolynomial.eval (fun r => (unpack x r : ℂ)) a /
        MvPolynomial.eval (fun r => (unpack x r : ℂ)) b

lemma evalAtC_of_poly {n : ℕ} {W' : Set (HSpace n)} [(complexVanishingIdeal W').IsPrime]
    {x : HSpace n} (a : MvPolynomial (RealIdx n) ℂ) :
    EvalAtC W' x (fracToKC W' a) (MvPolynomial.eval (fun r => (unpack x r : ℂ)) a) :=
  ⟨a, 1, by simp, by simp, by simp⟩

lemma evalAtC_of_realPoly {n : ℕ} {W' : Set (HSpace n)} [(realVanishingIdeal W').IsPrime]
    [(complexVanishingIdeal W').IsPrime] {x : HSpace n} (f : MvPolynomial (RealIdx n) ℝ) :
    EvalAtC W' x (embedRC W' (fracToK (realVanishingIdeal W') f))
      ((MvPolynomial.eval (unpack x) f : ℝ) : ℂ) := by
  rw [embedRC_fracToK, ← eval_map_ofReal f (unpack x)]
  exact evalAtC_of_poly _

lemma evalAtC_const {n : ℕ} {W' : Set (HSpace n)} [(complexVanishingIdeal W').IsPrime]
    {x : HSpace n} (c : ℂ) :
    EvalAtC W' x (algebraMap ℂ _ c) c := by
  have h1 : (algebraMap ℂ _ c) = fracToKC W' (MvPolynomial.C c) := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rw [h1]
  simpa using evalAtC_of_poly (W' := W') (x := x) (MvPolynomial.C c)

lemma evalAtC_add {n : ℕ} {W' : Set (HSpace n)} [(complexVanishingIdeal W').IsPrime]
    {x : HSpace n} {z₁ z₂ : FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')}
    {v₁ v₂ : ℂ} (h₁ : EvalAtC W' x z₁ v₁) (h₂ : EvalAtC W' x z₂ v₂)
    (hx : x ∈ realZeroLocus (realVanishingIdeal W')) :
    EvalAtC W' x (z₁ + z₂) (v₁ + v₂) := by
  obtain ⟨a₁, b₁, hb₁, rfl, rfl⟩ := h₁
  obtain ⟨a₂, b₂, hb₂, rfl, rfl⟩ := h₂
  have hkb₁ : fracToKC W' b₁ ≠ 0 := fun h0 =>
    hb₁ (eval_complex_vanish_of_mem_realZeroLocus hx ((fracToKC_eq_zero_iff W' b₁).mp h0))
  have hkb₂ : fracToKC W' b₂ ≠ 0 := fun h0 =>
    hb₂ (eval_complex_vanish_of_mem_realZeroLocus hx ((fracToKC_eq_zero_iff W' b₂).mp h0))
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_mul]; field_simp [hkb₁, hkb₂]
  · rw [map_add, map_mul, map_mul, map_mul]; field_simp [hb₁, hb₂]

lemma evalAtC_neg {n : ℕ} {W' : Set (HSpace n)} [(complexVanishingIdeal W').IsPrime]
    {x : HSpace n} {z : FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')}
    {v : ℂ} (h : EvalAtC W' x z v) :
    EvalAtC W' x (-z) (-v) := by
  obtain ⟨a, b, hb, rfl, rfl⟩ := h
  exact ⟨-a, b, hb, by rw [map_neg, neg_div], by rw [map_neg, neg_div]⟩

lemma evalAtC_sub {n : ℕ} {W' : Set (HSpace n)} [(complexVanishingIdeal W').IsPrime]
    {x : HSpace n} {z₁ z₂ : FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')}
    {v₁ v₂ : ℂ} (h₁ : EvalAtC W' x z₁ v₁) (h₂ : EvalAtC W' x z₂ v₂)
    (hx : x ∈ realZeroLocus (realVanishingIdeal W')) :
    EvalAtC W' x (z₁ - z₂) (v₁ - v₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact evalAtC_add h₁ (evalAtC_neg h₂) hx

lemma evalAtC_mul {n : ℕ} {W' : Set (HSpace n)} [(complexVanishingIdeal W').IsPrime]
    {x : HSpace n} {z₁ z₂ : FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')}
    {v₁ v₂ : ℂ} (h₁ : EvalAtC W' x z₁ v₁) (h₂ : EvalAtC W' x z₂ v₂) :
    EvalAtC W' x (z₁ * z₂) (v₁ * v₂) := by
  obtain ⟨a₁, b₁, hb₁, rfl, rfl⟩ := h₁
  obtain ⟨a₂, b₂, hb₂, rfl, rfl⟩ := h₂
  refine ⟨a₁ * a₂, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, ?_, ?_⟩
  · rw [map_mul, map_mul]; ring
  · rw [map_mul, map_mul]; ring

lemma evalAtC_div {n : ℕ} {W' : Set (HSpace n)} [(complexVanishingIdeal W').IsPrime]
    {x : HSpace n} {z₁ z₂ : FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')}
    {v₁ v₂ : ℂ} (h₁ : EvalAtC W' x z₁ v₁) (h₂ : EvalAtC W' x z₂ v₂) (hv₂ : v₂ ≠ 0) :
    EvalAtC W' x (z₁ / z₂) (v₁ / v₂) := by
  obtain ⟨a₁, b₁, hb₁, rfl, rfl⟩ := h₁
  obtain ⟨a₂, b₂, hb₂, rfl, rfl⟩ := h₂
  have ha₂ : MvPolynomial.eval (fun r => (unpack x r : ℂ)) a₂ ≠ 0 := by
    intro h0; exact hv₂ (by rw [h0, zero_div])
  refine ⟨a₁ * b₂, b₁ * a₂, by rw [map_mul]; exact mul_ne_zero hb₁ ha₂, ?_, ?_⟩
  · rw [map_mul, map_mul, div_div_div_eq]
  · rw [map_mul, map_mul, div_div_div_eq]

lemma evalAtC_pow {n : ℕ} {W' : Set (HSpace n)} [(complexVanishingIdeal W').IsPrime]
    {x : HSpace n} {z : FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')}
    {v : ℂ} (h : EvalAtC W' x z v) (m : ℕ) :
    EvalAtC W' x (z ^ m) (v ^ m) := by
  induction m with
  | zero => simpa using evalAtC_const (W' := W') (x := x) 1
  | succ m ih => rw [pow_succ, pow_succ]; exact evalAtC_mul ih h

lemma evalAtC_sum {n : ℕ} {ι : Type*} {W' : Set (HSpace n)} [(complexVanishingIdeal W').IsPrime]
    {x : HSpace n} (hx : x ∈ realZeroLocus (realVanishingIdeal W'))
    (s : Finset ι)
    (z : ι → FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W'))
    (v : ι → ℂ) (h : ∀ i ∈ s, EvalAtC W' x (z i) (v i)) :
    EvalAtC W' x (∑ i ∈ s, z i) (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simpa using evalAtC_const (W' := W') (x := x) 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact evalAtC_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) hx

lemma evalAtC_prod {n : ℕ} {ι : Type*} {W' : Set (HSpace n)} [(complexVanishingIdeal W').IsPrime]
    {x : HSpace n} (s : Finset ι)
    (z : ι → FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W'))
    (v : ι → ℂ) (h : ∀ i ∈ s, EvalAtC W' x (z i) (v i)) :
    EvalAtC W' x (∏ i ∈ s, z i) (∏ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simpa using evalAtC_const (W' := W') (x := x) 1
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact evalAtC_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma evalAtC_det {n m : ℕ} {W' : Set (HSpace n)} [(complexVanishingIdeal W').IsPrime]
    {x : HSpace n} (hx : x ∈ realZeroLocus (realVanishingIdeal W'))
    (M : Matrix (Fin m) (Fin m) (FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')))
    (V : Matrix (Fin m) (Fin m) ℂ)
    (h : ∀ i j, EvalAtC W' x (M i j) (V i j)) :
    EvalAtC W' x M.det V.det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  refine evalAtC_sum hx Finset.univ _ _ fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
  have hsign : EvalAtC W' x ((Equiv.Perm.sign σ : ℤ) : FractionRing _) ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    have heq : (((Equiv.Perm.sign σ : ℤ) : FractionRing _) :
        FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')) =
        algebraMap ℂ _ ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
      simp
    rw [heq]
    exact evalAtC_const _
  exact evalAtC_mul hsign (evalAtC_prod Finset.univ _ _ fun i _ => h (σ i) i)

lemma evalAtC_unique {n : ℕ} {W' : Set (HSpace n)} [(complexVanishingIdeal W').IsPrime]
    {x : HSpace n} (hx : x ∈ realZeroLocus (realVanishingIdeal W'))
    {z : FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')}
    {v₁ v₂ : ℂ} (h₁ : EvalAtC W' x z v₁) (h₂ : EvalAtC W' x z v₂) : v₁ = v₂ := by
  obtain ⟨a₁, b₁, hb₁, hz₁, rfl⟩ := h₁
  obtain ⟨a₂, b₂, hb₂, hz₂, rfl⟩ := h₂
  have hkb₁ : fracToKC W' b₁ ≠ 0 := fun h0 =>
    hb₁ (eval_complex_vanish_of_mem_realZeroLocus hx ((fracToKC_eq_zero_iff W' b₁).mp h0))
  have hkb₂ : fracToKC W' b₂ ≠ 0 := fun h0 =>
    hb₂ (eval_complex_vanish_of_mem_realZeroLocus hx ((fracToKC_eq_zero_iff W' b₂).mp h0))
  have heq : fracToKC W' (a₁ * b₂ - a₂ * b₁) = 0 := by
    rw [map_sub, map_mul, map_mul]
    have hdiv : fracToKC W' a₁ / fracToKC W' b₁ = fracToKC W' a₂ / fracToKC W' b₂ :=
      hz₁.symm.trans hz₂
    have hcross : fracToKC W' a₁ * fracToKC W' b₂ = fracToKC W' a₂ * fracToKC W' b₁ := by
      field_simp [hkb₁, hkb₂] at hdiv
      linear_combination hdiv
    exact sub_eq_zero.mpr hcross
  have hev0 := eval_complex_vanish_of_mem_realZeroLocus hx ((fracToKC_eq_zero_iff W' _).mp heq)
  rw [map_sub, map_mul, map_mul] at hev0
  have hcross : MvPolynomial.eval (fun r => (unpack x r : ℂ)) a₁ *
      MvPolynomial.eval (fun r => (unpack x r : ℂ)) b₂ =
      MvPolynomial.eval (fun r => (unpack x r : ℂ)) a₂ *
      MvPolynomial.eval (fun r => (unpack x r : ℂ)) b₁ := sub_eq_zero.mp hev0
  field_simp [hb₁, hb₂]
  linear_combination hcross

/- =========================================================================
   SECTION 2: CASE A — COLUMN MAP HAS TRANSCENDENCE DEGREE ≤ k
   ========================================================================= -/

private lemma isAlgebraic_lift_ratfunc {K : Type*} [Field K] [Algebra ℂ K]
    (F_T : IntermediateField ℂ K) (L_big : IntermediateField ℂ (RatFunc K))
    (F0 : IntermediateField ℂ L_big)
    (C_RF : K →ₐ[ℂ] RatFunc K) (hCinj : Function.Injective C_RF)
    (hFT_in : ∀ w : F_T, C_RF w.val ∈ (F0.map L_big.val))
    (x : K) (hx_mem : C_RF x ∈ L_big) (hx_alg : IsAlgebraic F_T x) :
    IsAlgebraic F0 (⟨C_RF x, hx_mem⟩ : L_big) := by
  obtain ⟨p, hp_ne, hp_ev⟩ := hx_alg
  have hmem_L : ∀ w : F_T, C_RF w.val ∈ L_big := fun w => by
    obtain ⟨a, _, ha⟩ := hFT_in w
    rw [← ha]; exact a.property
  let mapT : F_T →+* F0 :=
    { toFun := fun w =>
        ⟨⟨C_RF w.val, hmem_L w⟩, by
          obtain ⟨a, haF0, ha⟩ := hFT_in w
          have heq : (⟨C_RF w.val, hmem_L w⟩ : L_big) = a := Subtype.ext ha.symm
          rw [heq]; exact haF0⟩
      map_one' := by apply Subtype.ext; apply Subtype.ext; simp
      map_mul' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; simp
      map_zero' := by apply Subtype.ext; apply Subtype.ext; simp
      map_add' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; simp }
  refine ⟨p.map mapT, ?_, ?_⟩
  · intro h0
    apply hp_ne
    apply Polynomial.ext; intro d
    have hd := congrArg (fun q : Polynomial F0 => (q.coeff d).val.val) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hd
    have hd' : C_RF (p.coeff d).val = 0 := hd
    rw [Polynomial.coeff_zero]
    exact Subtype.ext (hCinj (by rw [ZeroMemClass.coe_zero, map_zero]; exact hd'))
  · apply Subtype.ext
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range,
      AddSubmonoidClass.coe_finsetSum]
    have hrhs : C_RF (Polynomial.aeval x p) =
        ∑ m ∈ Finset.range (p.natDegree + 1), C_RF (p.coeff m).val * (C_RF x) ^ m := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [map_mul, map_pow]; rfl
    rw [hp_ev, map_zero] at hrhs
    change _ = (0 : RatFunc K)
    rw [hrhs]
    refine Finset.sum_congr rfl fun m _ => ?_
    change ((mapT (p.coeff m)).val * (⟨C_RF x, hx_mem⟩ : L_big) ^ m).val = _
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    rfl

private lemma trdeg_ker_hom_le {n k : ℕ} {K : Type*} [Field K] [Algebra ℂ K]
    (c_col : Fin (n + 1) → K) (j₀ : Fin (n + 1)) (hc_j₀_ne : c_col j₀ ≠ 0)
    (hno_ind : ∀ i_sub : Fin (k + 1) → Fin (n + 1),
      ¬ AlgebraicIndependent ℂ (fun a : Fin (k + 1) => c_col (i_sub a) / c_col j₀)) :
    let ψ : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] Polynomial K :=
      MvPolynomial.aeval (fun i => Polynomial.C (c_col i) * Polynomial.X)
    TrDegLe ℂ (MvPolynomial (Fin (n + 1)) ℂ ⧸ RingHom.ker ψ.toRingHom) (k + 1) := by
  intro ψ
  let Q : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := RingHom.ker ψ.toRingHom
  let π : Fin (n + 1) → K := fun i => c_col i / c_col j₀
  let emb : (MvPolynomial (Fin (n + 1)) ℂ ⧸ Q) →ₐ[ℂ] RatFunc K :=
    (IsScalarTower.toAlgHom ℂ (Polynomial K) (RatFunc K)).comp
      (Ideal.Quotient.liftₐ Q ψ (fun _ ha => ha))
  have hemb_inj : Function.Injective emb := by
    have h1 : Function.Injective (Ideal.Quotient.liftₐ Q ψ (fun _ ha => ha)) := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hu
    exact (IsFractionRing.injective (Polynomial K) (RatFunc K)).comp h1
  let good (T : Finset (Fin (n + 1))) : Prop := AlgebraicIndependent ℂ (fun i : T => π i.val)
  have hex : ∃ T : Finset (Fin (n + 1)), good T := ⟨∅, by
    dsimp only [good]
    rw [algebraicIndependent_iff]
    intro p hp
    have haev : MvPolynomial.aeval (fun i : (∅ : Finset (Fin (n + 1))) => π i.val) p =
        algebraMap ℂ K (MvPolynomial.isEmptyAlgEquiv ℂ (∅ : Finset (Fin (n + 1))) p) := by
      have hp' := (MvPolynomial.isEmptyAlgEquiv ℂ (∅ : Finset (Fin (n + 1)))).symm_apply_apply p
      conv_lhs => rw [← hp']
      change MvPolynomial.aeval _ (MvPolynomial.C _) = _
      simp
    rw [hp] at haev
    have hc0 : MvPolynomial.isEmptyAlgEquiv ℂ (∅ : Finset (Fin (n + 1))) p = 0 :=
      (algebraMap ℂ K).injective (by rw [map_zero, ← haev])
    exact (MvPolynomial.isEmptyAlgEquiv ℂ (∅ : Finset (Fin (n + 1)))).injective (by simpa using hc0)⟩
  have hne : (Finset.univ.filter good).Nonempty := by
    obtain ⟨T, hT⟩ := hex; exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩⟩
  obtain ⟨T, hTmem, hTmax⟩ := Finset.exists_max_image (Finset.univ.filter good) Finset.card hne
  have hTind : AlgebraicIndependent ℂ (fun i : T => π i.val) := (Finset.mem_filter.mp hTmem).2
  have hTcard : T.card ≤ k := by
    by_contra hgt
    have hge : k + 1 ≤ T.card := by omega
    let eT := T.equivFin.symm
    apply hno_ind (fun a : Fin (k + 1) => (eT ⟨a.val, lt_of_lt_of_le a.isLt hge⟩).val)
    refine hTind.comp (fun a : Fin (k + 1) => eT ⟨a.val, lt_of_lt_of_le a.isLt hge⟩) ?_
    intro a₁ a₂ heq
    exact Fin.ext (congrArg (fun x : Fin T.card => x.val) (eT.injective heq))
  have hTalg : ∀ i : Fin (n + 1), IsAlgebraic (IntermediateField.adjoin ℂ (Set.range (fun j : T => π j.val))) (π i) :=
    fun i => isAlgebraic_of_maximal_indep π T hTind
      (fun T' hT' => hTmax T' (Finset.mem_filter.mpr ⟨Finset.mem_univ T', hT'⟩)) i
  let toRF : Polynomial K →ₐ[ℂ] RatFunc K := IsScalarTower.toAlgHom ℂ (Polynomial K) (RatFunc K)
  let C_RF : K →ₐ[ℂ] RatFunc K := toRF.comp (Polynomial.CAlgHom (R := ℂ) (A := K))
  let u_RF : RatFunc K := toRF (Polynomial.C (c_col j₀) * Polynomial.X)
  let genRF : Option T → RatFunc K := fun o => match o with
    | none => u_RF
    | some j => C_RF (π j.val)
  let L_big : IntermediateField ℂ (RatFunc K) :=
    IntermediateField.adjoin ℂ (Set.range genRF ∪ Set.range (fun i : Fin (n + 1) => C_RF (π i)))
  let genRF_L : Option T → L_big := fun o =>
    ⟨genRF o, IntermediateField.subset_adjoin ℂ _ (Or.inl ⟨o, rfl⟩)⟩
  let F0 : IntermediateField ℂ L_big := IntermediateField.adjoin ℂ (Set.range genRF_L)
  have hCinj : Function.Injective C_RF :=
    (IsFractionRing.injective (Polynomial K) (RatFunc K)).comp Polynomial.C_injective
  have hFT_in : ∀ w : IntermediateField.adjoin ℂ (Set.range (fun j : T => π j.val)),
      C_RF w.val ∈ (F0.map L_big.val) := by
    intro w
    have hsub : IntermediateField.adjoin ℂ (Set.range (fun j : T => π j.val)) ≤
        (F0.map L_big.val).comap C_RF := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact ⟨genRF_L (some j), IntermediateField.subset_adjoin ℂ _ ⟨some j, rfl⟩, rfl⟩
    exact hsub w.property
  have hgen_alg : ∀ i : Fin (n + 1), IsAlgebraic F0
      (⟨C_RF (π i), IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨i, rfl⟩)⟩ : L_big) :=
    fun i => isAlgebraic_lift_ratfunc _ L_big F0 C_RF hCinj hFT_in (π i) _ (hTalg i)
  have htop_eq : IntermediateField.adjoin F0
      (Set.range fun i : Fin (n + 1) =>
        (⟨C_RF (π i), IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨i, rfl⟩)⟩ : L_big)) = ⊤ := by
    rw [eq_top_iff]
    intro ⟨z, hz⟩ _
    let target : IntermediateField ℂ (RatFunc K) :=
      ((IntermediateField.adjoin F0
        (Set.range fun i : Fin (n + 1) =>
          (⟨C_RF (π i), IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨i, rfl⟩)⟩ : L_big))).restrictScalars ℂ).map L_big.val
    have hle : L_big ≤ target := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨o, rfl⟩ | ⟨i, rfl⟩)
      · refine ⟨genRF_L o, ?_, rfl⟩
        exact (IntermediateField.adjoin F0 _).algebraMap_mem
          ⟨genRF_L o, IntermediateField.subset_adjoin ℂ _ ⟨o, rfl⟩⟩
      · refine ⟨⟨C_RF (π i), IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨i, rfl⟩)⟩, ?_, rfl⟩
        exact IntermediateField.subset_adjoin F0 _ ⟨i, rfl⟩
    obtain ⟨a, ha, ha_eq⟩ := hle hz
    have hsub_eq : a = ⟨z, hz⟩ := Subtype.ext ha_eq
    rwa [← hsub_eq]
  have hfin_adj : FiniteDimensional F0
      (IntermediateField.adjoin F0
        (Set.range fun i : Fin (n + 1) =>
          (⟨C_RF (π i), IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨i, rfl⟩)⟩ : L_big))) :=
    @IntermediateField.finiteDimensional_adjoin F0 _ L_big _ _ _
      (Set.finite_range _).to_subtype fun w hw => by
        obtain ⟨i, rfl⟩ := hw; exact (hgen_alg i).isIntegral
  have hfin_Lbig : FiniteDimensional F0 L_big := by
    let eTop := (IntermediateField.equivOfEq htop_eq).trans IntermediateField.topEquiv
    exact Module.Finite.equiv eTop.toLinearEquiv
  have hbig_alg : Algebra.IsAlgebraic F0 L_big := @Algebra.IsAlgebraic.of_finite F0 L_big _ _ _ _ hfin_Lbig
  have htr_big' : TrDegLe ℂ L_big (k + 1) :=
    trDegLe_mono (by simp only [Fintype.card_option, Fintype.card_coe]; omega)
      (trdeg_le_of_finset_adjoin_algebraic genRF_L hbig_alg)
  have hemb_mem : ∀ u : MvPolynomial (Fin (n + 1)) ℂ ⧸ Q, emb u ∈ L_big := by
    intro u
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hC : emb (Ideal.Quotient.mk Q (MvPolynomial.C c)) = algebraMap ℂ (RatFunc K) c := by
        rw [← MvPolynomial.algebraMap_eq, ← Ideal.Quotient.mkₐ_eq_mk ℂ, AlgHom.commutes, AlgHom.commutes]
      rw [hC]; exact L_big.algebraMap_mem c
    | add p₁ p₂ h₁ h₂ => rw [map_add, map_add]; exact L_big.add_mem h₁ h₂
    | mul_X p₁ i h₁ =>
      rw [map_mul, map_mul]
      have heq : emb (Ideal.Quotient.mk Q (MvPolynomial.X i)) = C_RF (π i) * u_RF := by
        change toRF (ψ (MvPolynomial.X i)) = _
        simp only [ψ, MvPolynomial.aeval_X, C_RF, u_RF, AlgHom.comp_apply, ← map_mul]
        congr 1
        change Polynomial.C (c_col i) * Polynomial.X =
          Polynomial.C (c_col i / c_col j₀) * (Polynomial.C (c_col j₀) * Polynomial.X)
        rw [← mul_assoc, ← Polynomial.C_mul, div_mul_cancel₀ _ hc_j₀_ne]
      rw [heq]
      exact L_big.mul_mem h₁ (L_big.mul_mem
        (IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨i, rfl⟩))
        (IntermediateField.subset_adjoin ℂ _ (Or.inl ⟨none, rfl⟩)))
  let embBig : (MvPolynomial (Fin (n + 1)) ℂ ⧸ Q) →ₐ[ℂ] L_big :=
    { toFun := fun u => ⟨emb u, hemb_mem u⟩
      map_one' := Subtype.ext (map_one emb)
      map_mul' := fun _ _ => Subtype.ext (map_mul emb _ _)
      map_zero' := Subtype.ext (map_zero emb)
      map_add' := fun _ _ => Subtype.ext (map_add emb _ _)
      commutes' := fun c => Subtype.ext (emb.commutes c) }
  exact trDegLe_of_algHom_inj embBig (fun _ _ h => hemb_inj (congrArg Subtype.val h)) htr_big'

private lemma caseA_homPrime {n k : ℕ} {X W' : Set (HSpace n)}
    (hX : ProjAlg n X) (hWX : W' ⊆ X)
    [(realVanishingIdeal W').IsPrime] [(complexVanishingIdeal W').IsPrime]
    (j₀ : Fin (n + 1)) (hj₀ : MvPolynomial.X ((j₀, j₀), false) ∉ realVanishingIdeal W')
    (hno_ind : ∀ i_sub : Fin (k + 1) → Fin (n + 1),
      ¬ AlgebraicIndependent ℂ (fun a : Fin (k + 1) =>
        fracToKC W' (entryComplexPoly (i_sub a, j₀)) / fracToKC W' (entryComplexPoly (j₀, j₀)))) :
    ∃ (Q : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (H : MvPolynomial (RealIdx n) ℝ),
      HomPrimeTrDegLe n k Q ∧ H ∉ realVanishingIdeal W' ∧
      ∀ x ∈ W', MvPolynomial.eval (unpack x) H ≠ 0 → x ∈ projZeroLocus Q := by
  let Kℂ := FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')
  let c_col : Fin (n + 1) → Kℂ := fun i => fracToKC W' (entryComplexPoly (i, j₀))
  have hc_j₀_ne : c_col j₀ ≠ 0 := by
    intro h0
    have hmem := (fracToKC_eq_zero_iff W' (entryComplexPoly (j₀, j₀))).mp h0
    have hre := ((mem_complexVanishingIdeal_iff W' _).mp hmem).1
    have hmv : mvRe (entryComplexPoly (j₀, j₀)) = MvPolynomial.X ((j₀, j₀), false) := by
      unfold entryComplexPoly
      ext d
      rw [mvRe_coeff, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
        MvPolynomial.coeff_X]
      split_ifs <;> simp
    rw [hmv] at hre
    exact hj₀ hre
  let ψ : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] Polynomial Kℂ :=
    MvPolynomial.aeval (fun i => Polynomial.C (c_col i) * Polynomial.X)
  let Q : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := RingHom.ker ψ.toRingHom
  have hQ_prime : Q.IsPrime := RingHom.ker_isPrime ψ.toRingHom
  have hψ_hom : ∀ (f : MvPolynomial (Fin (n + 1)) ℂ) (e : ℕ), f.IsHomogeneous e →
      ψ f = Polynomial.C (MvPolynomial.aeval c_col f) * Polynomial.X ^ e := by
    intro f e he
    unfold ψ
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq,
      map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdeg := he.degree_eq_sum_deg_support hd
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
      Finset.prod_pow_eq_pow_sum, ← hdeg]
    have hC : algebraMap ℂ (Polynomial Kℂ) (MvPolynomial.coeff d f) =
        Polynomial.C (algebraMap ℂ Kℂ (MvPolynomial.coeff d f)) := rfl
    rw [hC, ← mul_assoc, ← Polynomial.C_mul]
  have hQ_hom_gen : ∃ S : Set (MvPolynomial (Fin (n + 1)) ℂ),
      (∀ f ∈ S, ∃ e : ℕ, f.IsHomogeneous e) ∧ Q = Ideal.span S := by
    refine ⟨{p ∈ Q | ∃ e : ℕ, p.IsHomogeneous e}, fun p hp => hp.2, ?_⟩
    apply le_antisymm
    · intro f hf
      have hf0 : ψ f = 0 := hf
      rw [← MvPolynomial.sum_homogeneousComponent f]
      refine Ideal.sum_mem _ fun e _ => Ideal.subset_span ⟨?_, e, MvPolynomial.homogeneousComponent_isHomogeneous e f⟩
      change ψ (MvPolynomial.homogeneousComponent e f) = 0
      rw [hψ_hom _ e (MvPolynomial.homogeneousComponent_isHomogeneous e f)]
      have hcoeff : (ψ f).coeff e = MvPolynomial.aeval c_col (MvPolynomial.homogeneousComponent e f) := by
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
        rw [map_sum, Polynomial.finsetSum_coeff]
        by_cases he_mem : e ∈ Finset.range (f.totalDegree + 1)
        · rw [Finset.sum_eq_single e]
          · rw [hψ_hom _ e (MvPolynomial.homogeneousComponent_isHomogeneous e f),
              Polynomial.coeff_C_mul_X_pow, if_pos rfl]
          · intro b _ hne
            rw [hψ_hom _ b (MvPolynomial.homogeneousComponent_isHomogeneous b f),
              Polynomial.coeff_C_mul_X_pow, if_neg hne.symm]
          · intro h; exact absurd he_mem h
        · have hcomp0 : MvPolynomial.homogeneousComponent e f = 0 :=
            MvPolynomial.homogeneousComponent_eq_zero _ _ (by rw [Finset.mem_range] at he_mem; omega)
          rw [hcomp0, map_zero]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hne : b ≠ e := fun h => he_mem (h ▸ hb)
          rw [hψ_hom _ b (MvPolynomial.homogeneousComponent_isHomogeneous b f),
            Polynomial.coeff_C_mul_X_pow, if_neg hne.symm]
      rw [hf0, Polynomial.coeff_zero] at hcoeff
      rw [← hcoeff, map_zero, zero_mul]
    · exact Ideal.span_le.mpr fun p hp => hp.1
  have hQ_trdeg : TrDegLe ℂ (MvPolynomial (Fin (n + 1)) ℂ ⧸ Q) (k + 1) :=
    trdeg_ker_hom_le c_col j₀ hc_j₀_ne hno_ind
  -- Finally verify `H_diag := X ((j₀, j₀), false)` covers `W' ∩ {H_diag ≠ 0}`
  refine ⟨Q, MvPolynomial.X ((j₀, j₀), false), ⟨hQ_prime, hQ_hom_gen, hQ_trdeg⟩, hj₀, ?_⟩
  intro x hx hne
  have hx_diag : x (j₀, j₀) ≠ 0 := by
    intro h0
    apply hne
    rw [MvPolynomial.eval_X, unpack_apply_false, h0, Complex.zero_re]
  obtain ⟨T, hT⟩ := column_test hX
  have hcol_ne : col x j₀ ≠ 0 := fun h0 => hx_diag (congrFun h0 j₀)
  have hproj : projPt (col x j₀) = x := by
    have hres := ((hT x).mp (hWX hx)).2.1 j₀
    funext a
    exact (div_eq_iff (sum_mul_star_ne_zero hcol_ne)).mpr (sub_eq_zero.mp (hres a)).symm
  refine ⟨col x j₀, hcol_ne, hproj, fun f hf => ?_⟩
  rw [← MvPolynomial.sum_homogeneousComponent f, map_sum]
  refine Finset.sum_eq_zero fun e _ => ?_
  have hf0 : ψ f = 0 := hf
  have hcomp_coeff : MvPolynomial.aeval c_col (MvPolynomial.homogeneousComponent e f) = 0 := by
    have hcoeff : (ψ f).coeff e = MvPolynomial.aeval c_col (MvPolynomial.homogeneousComponent e f) := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
      rw [map_sum, Polynomial.finsetSum_coeff]
      by_cases he_mem : e ∈ Finset.range (f.totalDegree + 1)
      · rw [Finset.sum_eq_single e]
        · rw [hψ_hom _ e (MvPolynomial.homogeneousComponent_isHomogeneous e f),
            Polynomial.coeff_C_mul_X_pow, if_pos rfl]
        · intro b _ hne'
          rw [hψ_hom _ b (MvPolynomial.homogeneousComponent_isHomogeneous b f),
            Polynomial.coeff_C_mul_X_pow, if_neg hne'.symm]
        · intro h; exact absurd he_mem h
      · have hcomp0 : MvPolynomial.homogeneousComponent e f = 0 :=
          MvPolynomial.homogeneousComponent_eq_zero _ _ (by rw [Finset.mem_range] at he_mem; omega)
        rw [hcomp0, map_zero]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hne' : b ≠ e := fun h => he_mem (h ▸ hb)
        rw [hψ_hom _ b (MvPolynomial.homogeneousComponent_isHomogeneous b f),
          Polynomial.coeff_C_mul_X_pow, if_neg hne'.symm]
    rw [hf0, Polynomial.coeff_zero] at hcoeff
    exact hcoeff.symm
  have hcol_mem : colEvalPoly j₀ (MvPolynomial.homogeneousComponent e f) ∈ complexVanishingIdeal W' := by
    rw [← fracToKC_eq_zero_iff]
    unfold colEvalPoly
    rw [algHom_aeval]
    exact hcomp_coeff
  rw [← eval_colEvalPoly x j₀]
  exact hcol_mem x hx

/- =========================================================================
   SECTION 3: COMPLEX DERIVATIONS `D_K : Kℂ → Kℂ` & STEINITZ JACOBIAN MATRIX
   ========================================================================= -/

private lemma exists_diag_not_mem {n : ℕ} {X W' : Set (HSpace n)}
    (hX : ProjAlg n X) (hWX : W' ⊆ X) (hWne : W'.Nonempty) :
    ∃ j₀ : Fin (n + 1), MvPolynomial.X ((j₀, j₀), false) ∉ realVanishingIdeal W' := by
  by_contra hall
  push Not at hall
  obtain ⟨x, hxW⟩ := hWne
  obtain ⟨S, _, desc⟩ := hX
  obtain ⟨z, hz, rfl, _⟩ := (desc x).mp (hWX hxW)
  have htr : ∑ j : Fin (n + 1), projPt z (j, j) = 1 := by
    simp only [projPt, ← Finset.sum_div]
    exact div_self (sum_mul_star_ne_zero hz)
  have hre := congrArg Complex.re htr
  rw [Complex.re_sum, Complex.one_re] at hre
  have hzero : ∑ j : Fin (n + 1), (projPt z (j, j)).re = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have hj := hall j (projPt z) hxW
      simpa [unpack_apply_false] using hj
  linarith

/- Given a `ℂ`-derivation `D : Kℂ → Kℂ` constructed from `RealParamCore`, prove that
   `D_poly` vanishes on `P_ℂ` and descends to `Kℂ` with Leibniz rule. -/
private structure FieldDeriv (K : Type*) [Field K] [Algebra ℂ K] where
  toFun : K → K
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_smul : ∀ (c : ℂ) (a : K), toFun (algebraMap ℂ K c * a) = algebraMap ℂ K c * toFun a
  map_const : ∀ c : ℂ, toFun (algebraMap ℂ K c) = 0
  map_mul : ∀ a b, toFun (a * b) = toFun a * b + a * toFun b

private lemma fieldDeriv_pow {K : Type*} [Field K] [Algebra ℂ K] (D : FieldDeriv K)
    (a : K) (m : ℕ) : D.toFun (a ^ m) = (m : K) * a ^ (m - 1) * D.toFun a := by
  induction m with
  | zero =>
    rw [pow_zero]
    have h1 : (1 : K) = algebraMap ℂ K 1 := (map_one _).symm
    rw [h1, D.map_const]; simp
  | succ m ih =>
    rw [pow_succ, D.map_mul, ih]
    cases m with
    | zero => simp
    | succ m' =>
      have hp : a ^ m' * a = a ^ (m' + 1) := (pow_succ _ _).symm
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      linear_combination (m' + 1) * D.toFun a * hp

private lemma fieldDeriv_sum {K ι : Type*} [Field K] [Algebra ℂ K] (D : FieldDeriv K)
    (s : Finset ι) (f : ι → K) : D.toFun (∑ i ∈ s, f i) = ∑ i ∈ s, D.toFun (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 : (0 : K) = algebraMap ℂ K 0 := (map_zero _).symm
    conv_lhs => rw [h0]
    exact D.map_const 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, D.map_add, ih]

private lemma fieldDeriv_prod {K ι : Type*} [DecidableEq ι] [Field K] [Algebra ℂ K] (D : FieldDeriv K)
    (s : Finset ι) (f : ι → K) :
    D.toFun (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D.toFun (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    have h1 : (1 : K) = algebraMap ℂ K 1 := (map_one _).symm
    rw [h1, D.map_const]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, D.map_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      have her : (insert a s).erase b = insert a (s.erase b) := Finset.erase_insert_of_ne hba.symm
      have ha_not : a ∉ s.erase b := fun h => ha (Finset.mem_of_mem_erase h)
      rw [her, Finset.prod_insert ha_not]
      ring

private lemma fieldDeriv_aeval {K σ : Type*} [Fintype σ] [Field K] [Algebra ℂ K]
    (D : FieldDeriv K) (u : σ → K) (F : MvPolynomial σ ℂ) :
    D.toFun (MvPolynomial.aeval u F) =
      ∑ a : σ, MvPolynomial.aeval u (MvPolynomial.pderiv a F) * D.toFun (u a) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, D.map_const]
    refine (Finset.sum_eq_zero fun a _ => ?_).symm
    rw [MvPolynomial.pderiv_C, map_zero, zero_mul]
  | add F₁ F₂ h₁ h₂ =>
    rw [map_add, D.map_add, h₁, h₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_add, map_add, add_mul]
  | mul_X F₁ b h₁ =>
    rw [map_mul, D.map_mul, h₁, MvPolynomial.aeval_X, Finset.sum_mul]
    have hp : ∀ a : σ, MvPolynomial.aeval u (MvPolynomial.pderiv a (F₁ * MvPolynomial.X b)) * D.toFun (u a) =
        MvPolynomial.aeval u (MvPolynomial.pderiv a F₁) * D.toFun (u a) * u b +
        (if a = b then MvPolynomial.aeval u F₁ * D.toFun (u b) else 0) := by
      intro a
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        MvPolynomial.aeval_X, MvPolynomial.pderiv_X]
      by_cases hab : a = b
      · subst hab; simp [Pi.single_eq_same]; ring
      · simp [hab]; ring
    simp_rw [hp, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq' Finset.univ b]
    simp

private lemma fieldDeriv_div {K : Type*} [Field K] [Algebra ℂ K] (D : FieldDeriv K)
    {a b : K} (hb : b ≠ 0) :
    D.toFun (a / b) = (D.toFun a * b - a * D.toFun b) / b ^ 2 := by
  have h1 : a = (a / b) * b := (div_mul_cancel₀ a hb).symm
  have hd := congrArg D.toFun h1
  rw [D.map_mul] at hd
  have hd' : b * D.toFun a = D.toFun (a / b) * b ^ 2 + a * D.toFun b := by
    calc b * D.toFun a = b * (D.toFun (a / b) * b + a / b * D.toFun b) := by rw [hd]
      _ = D.toFun (a / b) * b ^ 2 + (a / b * b) * D.toFun b := by ring
      _ = D.toFun (a / b) * b ^ 2 + a * D.toFun b := by rw [div_mul_cancel₀ a hb]
  have hsub : D.toFun (a / b) * b ^ 2 = D.toFun a * b - a * D.toFun b := by
    linear_combination -hd'
  exact eq_div_of_mul_eq (pow_ne_zero 2 hb) hsub

/- Abstract descent of a polynomial `ℂ`-derivation vanishing on `PC` to `FractionRing (Rℂ ⧸ PC)`. -/
private def fracMapC {σ : Type*} (PC : Ideal (MvPolynomial σ ℂ)) [PC.IsPrime] :
    MvPolynomial σ ℂ →ₐ[ℂ] FractionRing (MvPolynomial σ ℂ ⧸ PC) :=
  (IsScalarTower.toAlgHom ℂ (MvPolynomial σ ℂ ⧸ PC)
    (FractionRing (MvPolynomial σ ℂ ⧸ PC))).comp (Ideal.Quotient.mkₐ ℂ PC)

private lemma fracMapC_eq_zero_iff {σ : Type*} (PC : Ideal (MvPolynomial σ ℂ)) [PC.IsPrime]
    (q : MvPolynomial σ ℂ) : fracMapC PC q = 0 ↔ q ∈ PC := by
  have hinj := IsFractionRing.injective (MvPolynomial σ ℂ ⧸ PC)
    (FractionRing (MvPolynomial σ ℂ ⧸ PC))
  constructor
  · intro h0; exact (Ideal.Quotient.eq_zero_iff_mem).mp (hinj (by rw [map_zero]; exact h0))
  · intro hq
    change algebraMap (MvPolynomial σ ℂ ⧸ PC) (FractionRing (MvPolynomial σ ℂ ⧸ PC))
      (Ideal.Quotient.mk PC q) = 0
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hq, map_zero]

private lemma fracMapC_rep {σ : Type*} (PC : Ideal (MvPolynomial σ ℂ)) [PC.IsPrime]
    (z : FractionRing (MvPolynomial σ ℂ ⧸ PC)) :
    ∃ a b : MvPolynomial σ ℂ, fracMapC PC b ≠ 0 ∧ z = fracMapC PC a / fracMapC PC b := by
  obtain ⟨⟨n₁, d₁⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial σ ℂ ⧸ PC)) z
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective n₁
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective d₁.val
  refine ⟨a, b, fun h0 => nonZeroDivisors.ne_zero d₁.property
    (by rw [← hb]; exact (Ideal.Quotient.eq_zero_iff_mem).mpr ((fracMapC_eq_zero_iff PC _).mp h0)), ?_⟩
  dsimp only
  rw [mk'_eq_div_frac]
  change algebraMap (MvPolynomial σ ℂ ⧸ PC) (FractionRing (MvPolynomial σ ℂ ⧸ PC)) n₁ /
    algebraMap (MvPolynomial σ ℂ ⧸ PC) (FractionRing (MvPolynomial σ ℂ ⧸ PC)) d₁.val = _
  rw [← ha, ← hb]; rfl

private lemma descend_deriv_well_defined {σ : Type*} (PC : Ideal (MvPolynomial σ ℂ)) [PC.IsPrime]
    (D_poly : MvPolynomial σ ℂ → FractionRing (MvPolynomial σ ℂ ⧸ PC))
    (hadd : ∀ q₁ q₂, D_poly (q₁ + q₂) = D_poly q₁ + D_poly q₂)
    (hmul : ∀ q₁ q₂, D_poly (q₁ * q₂) =
      D_poly q₁ * fracMapC PC q₂ + fracMapC PC q₁ * D_poly q₂)
    (hPC : ∀ q ∈ PC, D_poly q = 0)
    {a b a' b' : MvPolynomial σ ℂ} (hb : fracMapC PC b ≠ 0) (hb' : fracMapC PC b' ≠ 0)
    (heq : fracMapC PC a' / fracMapC PC b' = fracMapC PC a / fracMapC PC b) :
    (D_poly a' * fracMapC PC b' - fracMapC PC a' * D_poly b') / fracMapC PC b' ^ 2 =
    (D_poly a * fracMapC PC b - fracMapC PC a * D_poly b) / fracMapC PC b ^ 2 := by
  have hcross_eq : fracMapC PC a' * fracMapC PC b = fracMapC PC a * fracMapC PC b' := by
    have h1 := heq; field_simp [hb, hb'] at h1; linear_combination h1
  have hcross : fracMapC PC (a' * b - a * b') = 0 := by
    rw [map_sub, map_mul, map_mul]; exact sub_eq_zero.mpr hcross_eq
  have hDcross : D_poly (a' * b - a * b') = 0 := hPC _ ((fracMapC_eq_zero_iff PC _).mp hcross)
  have hDsub : D_poly (a' * b) = D_poly (a * b') := by
    have h1 : D_poly (a' * b - a * b') + D_poly (a * b') = D_poly (a' * b) := by
      rw [← hadd, sub_add_cancel]
    rw [hDcross, zero_add] at h1; exact h1.symm
  rw [hmul, hmul] at hDsub
  field_simp [hb, hb']
  linear_combination fracMapC PC b * fracMapC PC b' * hDsub -
    (fracMapC PC b * D_poly b' + D_poly b * fracMapC PC b') * hcross_eq

private lemma descend_deriv_to_fractionRing {σ : Type*} (PC : Ideal (MvPolynomial σ ℂ)) [PC.IsPrime]
    (D_poly : MvPolynomial σ ℂ → FractionRing (MvPolynomial σ ℂ ⧸ PC))
    (hadd : ∀ q₁ q₂, D_poly (q₁ + q₂) = D_poly q₁ + D_poly q₂)
    (hmul : ∀ q₁ q₂, D_poly (q₁ * q₂) =
      D_poly q₁ * fracMapC PC q₂ + fracMapC PC q₁ * D_poly q₂)
    (hC : ∀ c : ℂ, D_poly (MvPolynomial.C c) = 0)
    (hPC : ∀ q ∈ PC, D_poly q = 0) :
    ∃ D : FieldDeriv (FractionRing (MvPolynomial σ ℂ ⧸ PC)),
      ∀ q : MvPolynomial σ ℂ, D.toFun (fracMapC PC q) = D_poly q := by
  let K := FractionRing (MvPolynomial σ ℂ ⧸ PC)
  let D_fun (z : K) : K :=
    let a := (fracMapC_rep PC z).choose
    let b := (fracMapC_rep PC z).choose_spec.choose
    (D_poly a * fracMapC PC b - fracMapC PC a * D_poly b) / fracMapC PC b ^ 2
  have hD_formula : ∀ a b : MvPolynomial σ ℂ, fracMapC PC b ≠ 0 →
      D_fun (fracMapC PC a / fracMapC PC b) =
        (D_poly a * fracMapC PC b - fracMapC PC a * D_poly b) / fracMapC PC b ^ 2 := by
    intro a b hb
    let z := fracMapC PC a / fracMapC PC b
    let a' := (fracMapC_rep PC z).choose
    let b' := (fracMapC_rep PC z).choose_spec.choose
    have hspec := (fracMapC_rep PC z).choose_spec.choose_spec
    exact descend_deriv_well_defined PC D_poly hadd hmul hPC hb hspec.1 hspec.2.symm
  have hD_poly_eq : ∀ a : MvPolynomial σ ℂ, D_fun (fracMapC PC a) = D_poly a := by
    intro a
    have h1 := hD_formula a 1 (by simp)
    have hD1 : D_poly 1 = 0 := by simpa using hC 1
    simp only [map_one, div_one, one_pow, mul_one, hD1, mul_zero, sub_zero] at h1
    exact h1
  refine ⟨{
    toFun := D_fun
    map_add := fun z₁ z₂ => by
      obtain ⟨a₁, b₁, hb₁, rfl⟩ := fracMapC_rep PC z₁
      obtain ⟨a₂, b₂, hb₂, rfl⟩ := fracMapC_rep PC z₂
      have hsum : fracMapC PC a₁ / fracMapC PC b₁ + fracMapC PC a₂ / fracMapC PC b₂ =
          fracMapC PC (a₁ * b₂ + a₂ * b₁) / fracMapC PC (b₁ * b₂) := by
        rw [map_add, map_mul, map_mul, map_mul]; field_simp [hb₁, hb₂]
      rw [hsum, hD_formula _ _ (by rw [map_mul]; exact mul_ne_zero hb₁ hb₂),
        hD_formula _ _ hb₁, hD_formula _ _ hb₂, hadd, hmul, hmul, hmul,
        map_add, map_mul, map_mul, map_mul]
      field_simp [hb₁, hb₂]
      ring
    map_smul := fun c z => by
      obtain ⟨a₁, b₁, hb₁, rfl⟩ := fracMapC_rep PC z
      have hCc : algebraMap ℂ K c = fracMapC PC (MvPolynomial.C c) := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      have hsmul : algebraMap ℂ K c * (fracMapC PC a₁ / fracMapC PC b₁) =
          fracMapC PC (MvPolynomial.C c * a₁) / fracMapC PC b₁ := by
        rw [hCc, map_mul, mul_div_assoc]
      rw [hsmul, hD_formula _ _ hb₁, hD_formula _ _ hb₁, hmul, hC, zero_mul, zero_add,
        map_mul, ← hCc]
      ring
    map_const := fun c => by
      have hCc : algebraMap ℂ K c = fracMapC PC (MvPolynomial.C c) := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      rw [hCc, hD_poly_eq, hC]
    map_mul := fun z₁ z₂ => by
      obtain ⟨a₁, b₁, hb₁, rfl⟩ := fracMapC_rep PC z₁
      obtain ⟨a₂, b₂, hb₂, rfl⟩ := fracMapC_rep PC z₂
      have hmul_eq : (fracMapC PC a₁ / fracMapC PC b₁) * (fracMapC PC a₂ / fracMapC PC b₂) =
          fracMapC PC (a₁ * a₂) / fracMapC PC (b₁ * b₂) := by
        rw [map_mul, map_mul]; ring
      rw [hmul_eq, hD_formula _ _ (by rw [map_mul]; exact mul_ne_zero hb₁ hb₂),
        hD_formula _ _ hb₁, hD_formula _ _ hb₂, hmul, hmul, map_mul, map_mul]
      field_simp [hb₁, hb₂]
      ring
  }, hD_poly_eq⟩

/- Show the real coordinate derivation `D_real` from `RealParamCore` vanishes on `P`. -/
private lemma real_coord_deriv_vanishes {n k : ℕ} {P : Ideal (MvPolynomial (RealIdx n) ℝ)} [P.IsPrime]
    (core : RealParamCore n k P) (i : core.S) :
    let Kℝ := FractionRing (MvPolynomial (RealIdx n) ℝ ⧸ P)
    let y : Kℝ := fracToK P core.numY / fracToK P core.denY
    let dGdu : Kℝ := Polynomial.aeval y ((Polynomial.derivative core.G).map (fracToKS P core.S).toRingHom)
    let dφ : Kℝ := -(∑ m ∈ core.G.support, fracToKS P core.S (MvPolynomial.pderiv i (core.G.coeff m)) * y ^ m) / dGdu
    let dx (j : RealIdx n) : Kℝ :=
      if hj : j ∈ core.S then (if (⟨j, hj⟩ : core.S) = i then 1 else 0)
      else
        let Bj := fracToKS P core.S (core.B j)
        let Aj := Polynomial.aeval y ((core.A j).map (fracToKS P core.S).toRingHom)
        let dB := fracToKS P core.S (MvPolynomial.pderiv i (core.B j))
        let dA := polyTotalDeriv (fracToKS P core.S) y dφ i (core.A j)
        (dA * Bj - Aj * dB) / Bj ^ 2
    ∀ f ∈ P, ∑ j : RealIdx n, fracToK P (MvPolynomial.pderiv j f) * dx j = 0 := by
  intro Kℝ y dGdu dφ dx
  have hdG_zero : polyTotalDeriv (fracToKS P core.S) y dφ i core.G = 0 := by
    unfold polyTotalDeriv
    have hne : dGdu ≠ 0 := core.hdG_y
    change (∑ m ∈ core.G.support, fracToKS P core.S (MvPolynomial.pderiv i (core.G.coeff m)) * y ^ m) +
      dGdu * dφ = 0
    simp only [dφ]
    rw [mul_comm, div_mul_cancel₀ _ hne, add_neg_cancel]
  have hS_inj : ∀ p : MvPolynomial core.S ℝ, p ≠ 0 → fracToKS P core.S p ≠ 0 := by
    intro p hp h0
    apply hp
    apply algebraicIndependent_iff.mp core.hS_ind p
    have hcomp : ∀ q : MvPolynomial core.S ℝ,
        fracToKS P core.S q = MvPolynomial.aeval (fun a : core.S => fracToK P (MvPolynomial.X a.val)) q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp [fracToKS]
      | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X q₁ a h₁ =>
        rw [map_mul, map_mul, h₁]; congr 1
        simp only [fracToKS, AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.aeval_X]
    rw [← hcomp]; exact h0
  let D_real (f : MvPolynomial (RealIdx n) ℝ) : Kℝ :=
    ∑ j : RealIdx n, fracToK P (MvPolynomial.pderiv j f) * dx j
  have hD_real_gen : ∀ f ∈ core.gens, D_real f = 0 := by
    intro f hf
    have hfP : f ∈ P := by rw [← core.hgens]; exact Ideal.subset_span hf
    have hDf_ne : fracToKS P core.S (core.D_gen f) ≠ 0 := hS_inj _ (core.hD_ne f hf)
    have hGy : Polynomial.aeval y (core.G.map (fracToKS P core.S).toRingHom) = 0 := core.hG_y
    have hsub_y0 : Polynomial.aeval y ((core.substPoly f).map (fracToKS P core.S).toRingHom) = 0 := by
      have hmid := congrArg (fun Q : Polynomial (MvPolynomial core.S ℝ) =>
        Polynomial.aeval y (Q.map (fracToKS P core.S).toRingHom)) (core.hsubst_id f hf)
      rw [Polynomial.map_mul, Polynomial.map_mul, map_mul, map_mul, Polynomial.map_C,
        Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, hGy, mul_zero] at hmid
      exact (mul_eq_zero.mp hmid).resolve_left hDf_ne
    have hid := congrArg (polyTotalDeriv (fracToKS P core.S) y dφ i) (core.hsubst_id f hf)
    rw [polyTotalDeriv_mul, polyTotalDeriv_mul, polyTotalDeriv_C, Polynomial.map_C,
      Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at hid
    simp only [hGy, hdG_zero, hsub_y0, mul_zero, add_zero, zero_add] at hid
    have hsub_d0 : polyTotalDeriv (fracToKS P core.S) y dφ i (core.substPoly f) = 0 :=
      (mul_eq_zero.mp hid).resolve_left hDf_ne
    have hderiv_eq := core.hsubst_deriv f i dφ hfP
    change polyTotalDeriv (fracToKS P core.S) y dφ i (core.substPoly f) =
      (∏ j : RealIdx n, fracToKS P core.S (core.B j)) ^ f.totalDegree * D_real f at hderiv_eq
    rw [hsub_d0] at hderiv_eq
    have hBp_ne : (∏ j : RealIdx n, fracToKS P core.S (core.B j)) ^ f.totalDegree ≠ 0 :=
      pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j _ => hS_inj _ (core.hB_ne j))
    exact (mul_eq_zero.mp hderiv_eq.symm).resolve_left hBp_ne
  intro f hf
  change D_real f = 0
  rw [← core.hgens] at hf
  refine Submodule.span_induction (hx := hf) ?_ ?_ ?_ ?_
  · exact fun g hg => hD_real_gen g hg
  · simp [D_real]
  · intro a b _ _ ha hb
    change ∑ j : RealIdx n, fracToK P (MvPolynomial.pderiv j (a + b)) * dx j = 0
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    change D_real a + D_real b = 0
    rw [ha, hb, add_zero]
  · intro c a haP ha
    have ha0 : fracToK P a = 0 := by
      change algebraMap (MvPolynomial (RealIdx n) ℝ ⧸ P) Kℝ (Ideal.Quotient.mk P a) = 0
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr (by rw [← core.hgens]; exact haP), map_zero]
    change ∑ j : RealIdx n, fracToK P (MvPolynomial.pderiv j (c • a)) * dx j = 0
    simp only [smul_eq_mul, Derivation.leibniz, map_add, map_mul, ha0, zero_mul, add_zero]
    have hfac : ∑ j : RealIdx n, fracToK P c * fracToK P (MvPolynomial.pderiv j a) * dx j =
        fracToK P c * D_real a := by
      unfold D_real; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfac, ha, mul_zero]

private lemma pderiv_map_ofReal {σ : Type*} (j : σ) (f : MvPolynomial σ ℝ) :
    MvPolynomial.pderiv j (MvPolynomial.map Complex.ofRealHom f) =
      MvPolynomial.map Complex.ofRealHom (MvPolynomial.pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X f₁ a h₁ =>
    rw [map_mul, MvPolynomial.map_X, Derivation.leibniz, Derivation.leibniz, map_add,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, MvPolynomial.map_X,
      h₁, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
    by_cases hja : j = a
    · subst hja; simp [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne (Ne.symm hja)]

private lemma exists_complex_deriv_of_real_vanish {n : ℕ} {W' : Set (HSpace n)}
    [(realVanishingIdeal W').IsPrime] [(complexVanishingIdeal W').IsPrime]
    (dx : RealIdx n → FractionRing (MvPolynomial (RealIdx n) ℝ ⧸ realVanishingIdeal W'))
    (hD_real_P : ∀ f ∈ realVanishingIdeal W',
      ∑ j : RealIdx n, fracToK (realVanishingIdeal W') (MvPolynomial.pderiv j f) * dx j = 0) :
    ∃ D : FieldDeriv (FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')),
      ∀ j : RealIdx n, D.toFun (fracToKC W' (MvPolynomial.X j)) = embedRC W' (dx j) := by
  let P := realVanishingIdeal W'
  let Kℂ := FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')
  let D_poly (q : MvPolynomial (RealIdx n) ℂ) : Kℂ :=
    ∑ j : RealIdx n, fracToKC W' (MvPolynomial.pderiv j q) * embedRC W' (dx j)
  have hD_poly_add : ∀ q₁ q₂, D_poly (q₁ + q₂) = D_poly q₁ + D_poly q₂ := fun q₁ q₂ => by
    simp only [D_poly, map_add, add_mul, Finset.sum_add_distrib]
  have hD_poly_mul : ∀ q₁ q₂, D_poly (q₁ * q₂) =
      D_poly q₁ * fracMapC (complexVanishingIdeal W') q₂ +
      fracMapC (complexVanishingIdeal W') q₁ * D_poly q₂ := by
    intro q₁ q₂
    change D_poly (q₁ * q₂) = D_poly q₁ * fracToKC W' q₂ + fracToKC W' q₁ * D_poly q₂
    simp only [D_poly, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
      Finset.sum_add_distrib]
    rw [add_comm, Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
  have hD_poly_C : ∀ c : ℂ, D_poly (MvPolynomial.C c) = 0 := fun c => by simp [D_poly]
  have hD_poly_ofReal : ∀ f : MvPolynomial (RealIdx n) ℝ,
      D_poly (MvPolynomial.map Complex.ofRealHom f) =
        embedRC W' (∑ j : RealIdx n, fracToK P (MvPolynomial.pderiv j f) * dx j) := by
    intro f
    simp only [D_poly, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => by rw [pderiv_map_ofReal, embedRC_fracToK]
  have hD_poly_PC : ∀ q ∈ complexVanishingIdeal W', D_poly q = 0 := by
    intro q hq
    obtain ⟨hre, him⟩ := (mem_complexVanishingIdeal_iff W' q).mp hq
    rw [← map_ofReal_mvRe_add_I_mvIm q, hD_poly_add]
    have hmulI : D_poly (MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom (mvIm q)) =
        fracToKC W' (MvPolynomial.C Complex.I) * D_poly (MvPolynomial.map Complex.ofRealHom (mvIm q)) := by
      rw [hD_poly_mul, hD_poly_C, zero_mul, zero_add]; rfl
    rw [hmulI, hD_poly_ofReal, hD_poly_ofReal, hD_real_P _ hre, hD_real_P _ him, map_zero,
      mul_zero, add_zero]
  obtain ⟨D, hD⟩ := descend_deriv_to_fractionRing (complexVanishingIdeal W') D_poly
    hD_poly_add hD_poly_mul hD_poly_C hD_poly_PC
  refine ⟨D, fun j => ?_⟩
  change D.toFun (fracMapC (complexVanishingIdeal W') (MvPolynomial.X j)) = _
  rw [hD (MvPolynomial.X j)]
  unfold D_poly
  rw [Finset.sum_eq_single j]
  · rw [MvPolynomial.pderiv_X_self, map_one, one_mul]
  · intro r _ hne
    rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (Ne.symm hne), map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ j) h

/- Build the complex `FieldDeriv` on `Kℂ` corresponding to `∂/∂t_i` (`i : core.S`). -/
private lemma exists_complex_coord_deriv {n k : ℕ} {W' : Set (HSpace n)}
    [(realVanishingIdeal W').IsPrime] [(complexVanishingIdeal W').IsPrime]
    (core : RealParamCore n k (realVanishingIdeal W')) (i : core.S) :
    let P := realVanishingIdeal W'
    let Kℝ := FractionRing (MvPolynomial (RealIdx n) ℝ ⧸ P)
    let Kℂ := FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')
    let y : Kℝ := fracToK P core.numY / fracToK P core.denY
    let dGdu : Kℝ := Polynomial.aeval y ((Polynomial.derivative core.G).map (fracToKS P core.S).toRingHom)
    let dφ : Kℝ := -(∑ m ∈ core.G.support, fracToKS P core.S (MvPolynomial.pderiv i (core.G.coeff m)) * y ^ m) / dGdu
    let dx (j : RealIdx n) : Kℝ :=
      if hj : j ∈ core.S then (if (⟨j, hj⟩ : core.S) = i then 1 else 0)
      else
        let Bj := fracToKS P core.S (core.B j)
        let Aj := Polynomial.aeval y ((core.A j).map (fracToKS P core.S).toRingHom)
        let dB := fracToKS P core.S (MvPolynomial.pderiv i (core.B j))
        let dA := polyTotalDeriv (fracToKS P core.S) y dφ i (core.A j)
        (dA * Bj - Aj * dB) / Bj ^ 2
    ∃ D : FieldDeriv Kℂ,
      ∀ j : RealIdx n, D.toFun (fracToKC W' (MvPolynomial.X j)) = embedRC W' (dx j) :=
  exists_complex_deriv_of_real_vanish _ (real_coord_deriv_vanishes core i)

private lemma aeval_optionEquivLeft_map {K σ : Type*} [Field K] [Algebra ℂ K]
    (E : IntermediateField ℂ K) (extFam : σ → K)
    (hext : ∀ s : σ, extFam s ∈ E) (y : K) (q : MvPolynomial (Option σ) ℂ) :
    Polynomial.aeval y ((MvPolynomial.optionEquivLeft ℂ σ q).map
      (MvPolynomial.aeval (R := ℂ) (S₁ := E) (fun s => ⟨extFam s, hext s⟩)).toRingHom) =
      MvPolynomial.aeval (fun o : Option σ => match o with | none => y | some s => extFam s) q := by
  let toE : MvPolynomial σ ℂ →ₐ[ℂ] E := MvPolynomial.aeval fun s => (⟨extFam s, hext s⟩ : E)
  let uOpt : Option σ → K := fun o => match o with | none => y | some s => extFam s
  change Polynomial.aeval y ((MvPolynomial.optionEquivLeft ℂ σ q).map toE.toRingHom) =
    MvPolynomial.aeval uOpt q
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.optionEquivLeft_C, Polynomial.map_C, Polynomial.aeval_C, MvPolynomial.aeval_C]
    change (toE (MvPolynomial.C c)).val = algebraMap ℂ K c
    rw [MvPolynomial.aeval_C]; rfl
  | add q₁ q₂ h₁ h₂ => simp only [map_add, Polynomial.map_add, h₁, h₂]
  | mul_X q₁ o h₁ =>
    rw [map_mul, Polynomial.map_mul, map_mul, map_mul, h₁]
    refine congrArg (MvPolynomial.aeval uOpt q₁ * ·) ?_
    cases o with
    | none =>
      rw [MvPolynomial.optionEquivLeft_X_none, Polynomial.map_X, Polynomial.aeval_X,
        MvPolynomial.aeval_X]
    | some s =>
      rw [MvPolynomial.optionEquivLeft_X_some, Polynomial.map_C, Polynomial.aeval_C,
        MvPolynomial.aeval_X]
      change (toE (MvPolynomial.X s)).val = extFam s
      rw [MvPolynomial.aeval_X]

private lemma pderiv_none_optionEquivLeft {K σ : Type*} [Field K] [Algebra ℂ K]
    (E : IntermediateField ℂ K) (extFam : σ → K)
    (hext : ∀ s : σ, extFam s ∈ E) (y : K) (q : MvPolynomial (Option σ) ℂ) :
    MvPolynomial.aeval (fun o : Option σ => match o with | none => y | some s => extFam s)
      (MvPolynomial.pderiv none q) =
      Polynomial.aeval y (Polynomial.derivative ((MvPolynomial.optionEquivLeft ℂ σ q).map
        (MvPolynomial.aeval (R := ℂ) (S₁ := E) (fun s => ⟨extFam s, hext s⟩)).toRingHom)) := by
  let toE : MvPolynomial σ ℂ →ₐ[ℂ] E := MvPolynomial.aeval fun s => (⟨extFam s, hext s⟩ : E)
  let uOpt : Option σ → K := fun o => match o with | none => y | some s => extFam s
  change MvPolynomial.aeval uOpt (MvPolynomial.pderiv none q) =
    Polynomial.aeval y (Polynomial.derivative ((MvPolynomial.optionEquivLeft ℂ σ q).map toE.toRingHom))
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.pderiv_C, map_zero, MvPolynomial.optionEquivLeft_C, Polynomial.map_C,
      Polynomial.derivative_C, map_zero]
  | add q₁ q₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, Polynomial.map_add, Polynomial.derivative_add, map_add, h₁, h₂]
  | mul_X q₁ o h₁ =>
    have hq₁ : Polynomial.aeval y ((MvPolynomial.optionEquivLeft ℂ σ q₁).map toE.toRingHom) =
        MvPolynomial.aeval uOpt q₁ := aeval_optionEquivLeft_map E extFam hext y q₁
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, h₁, ← hq₁,
      map_mul, Polynomial.map_mul, Polynomial.derivative_mul, map_add, map_mul, map_mul,
      MvPolynomial.pderiv_X]
    cases o with
    | none =>
      rw [MvPolynomial.optionEquivLeft_X_none, Polynomial.map_X, Polynomial.derivative_X,
        Pi.single_eq_same, MvPolynomial.aeval_X, map_one, map_one, Polynomial.aeval_X]
      dsimp only [uOpt]; ring
    | some s =>
      rw [MvPolynomial.optionEquivLeft_X_some, Polynomial.map_C, Polynomial.derivative_C,
        Polynomial.aeval_C, Pi.single_eq_of_ne (by simp), map_zero, map_zero, mul_zero,
        zero_add, add_zero, MvPolynomial.aeval_X]
      change extFam s * _ = _ * (toE (MvPolynomial.X s)).val
      rw [MvPolynomial.aeval_X]; dsimp only; ring

private lemma clear_denom_minpoly_EC {K σ : Type*} [Fintype σ] [Field K] [Algebra ℂ K]
    (extFam : σ → K) (y : K)
    (halg : IsAlgebraic (IntermediateField.adjoin ℂ (Set.range extFam)) y) :
    let uOpt : Option σ → K := fun o => match o with | none => y | some s => extFam s
    ∃ F : MvPolynomial (Option σ) ℂ,
      MvPolynomial.aeval uOpt F = 0 ∧
      MvPolynomial.aeval uOpt (MvPolynomial.pderiv none F) ≠ 0 := by
  intro uOpt
  let E_C : IntermediateField ℂ K := IntermediateField.adjoin ℂ (Set.range extFam)
  have hchar0_EC : CharZero E_C := charZero_of_injective_algebraMap (algebraMap ℂ E_C).injective
  let m_b := minpoly E_C y
  have hm_sep : Polynomial.Separable m_b :=
    @Irreducible.separable E_C _ hchar0_EC m_b (minpoly.irreducible halg.isIntegral)
  have hm'_ne : Polynomial.aeval y (Polynomial.derivative m_b) ≠ 0 := by
    intro h0
    obtain ⟨a, c, hac⟩ := hm_sep
    have hev := congrArg (Polynomial.aeval y) hac
    rw [map_add, map_mul, map_mul, map_one, minpoly.aeval E_C y, h0, mul_zero, mul_zero,
      add_zero] at hev
    exact zero_ne_one hev
  let toEC : MvPolynomial σ ℂ →ₐ[ℂ] E_C :=
    MvPolynomial.aeval (fun s => (⟨extFam s, IntermediateField.subset_adjoin ℂ _ ⟨s, rfl⟩⟩ : E_C))
  have hmem_adjoin : ∀ a : K, a ∈ Algebra.adjoin ℂ (Set.range extFam) →
      ∃ q : MvPolynomial σ ℂ, (toEC q).val = a := by
    intro a ha
    refine Algebra.adjoin_induction (hx := ha) ?_ ?_ ?_ ?_
    · rintro _ ⟨s, rfl⟩; exact ⟨MvPolynomial.X s, by simp [toEC]⟩
    · intro c; exact ⟨MvPolynomial.C c, by simp [toEC]⟩
    · rintro _ _ _ _ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩; exact ⟨q₁ + q₂, by simp [h₁, h₂]⟩
    · rintro _ _ _ _ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩; exact ⟨q₁ * q₂, by simp [h₁, h₂]⟩
  have hrep : ∀ c : E_C, ∃ a d : MvPolynomial σ ℂ, toEC d ≠ 0 ∧ c = toEC a / toEC d := by
    intro c
    obtain ⟨u₁, u₂, hu₁, hu₂, hu₂0, hdiv⟩ :=
      (mem_intermediateField_adjoin_iff_div (Set.range extFam) c.val).mp c.property
    obtain ⟨a, ha⟩ := hmem_adjoin u₁ hu₁
    obtain ⟨d, hd⟩ := hmem_adjoin u₂ hu₂
    refine ⟨a, d, fun h0 => hu₂0 (by rw [← hd, h0]; rfl), Subtype.ext ?_⟩
    change c.val = (toEC a).val / (toEC d).val; rw [ha, hd, hdiv]
  choose numM denM hdenM_ne hdivM using fun j : m_b.support => hrep (m_b.coeff j.val)
  let D_m : MvPolynomial σ ℂ := ∏ j : m_b.support, denM j
  have hDm_ne : toEC D_m ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hdenM_ne j
  let P_lift : Polynomial (MvPolynomial σ ℂ) :=
    ∑ j ∈ m_b.support.attach,
      Polynomial.monomial j.val (numM j * ∏ l ∈ Finset.univ.erase j, denM l)
  have hP_lift : P_lift.map toEC.toRingHom = Polynomial.C (toEC D_m) * m_b := by
    apply Polynomial.ext; intro deg
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    simp only [P_lift, Polynomial.finsetSum_coeff, map_sum]
    by_cases hdeg : deg ∈ m_b.support
    · rw [Finset.sum_eq_single ⟨deg, hdeg⟩]
      · simp only [Polynomial.coeff_monomial, ↓reduceIte, map_mul, map_prod]
        rw [hdivM ⟨deg, hdeg⟩]
        have hDprod : toEC D_m = toEC (denM ⟨deg, hdeg⟩) *
            ∏ l ∈ Finset.univ.erase ⟨deg, hdeg⟩, toEC (denM l) := by
          simp only [D_m, map_prod]
          exact (Finset.mul_prod_erase Finset.univ (fun l => toEC (denM l)) (Finset.mem_univ _)).symm
        rw [hDprod]
        have hbk := hdenM_ne ⟨deg, hdeg⟩
        change toEC (numM ⟨deg, hdeg⟩) * ∏ l ∈ Finset.univ.erase ⟨deg, hdeg⟩, toEC (denM l) = _
        field_simp [hbk]
      · intro x _ hne'; simp [Polynomial.coeff_monomial, show x.val ≠ deg from fun h => hne' (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_attach _ _) h
    · have hm0 : m_b.coeff deg = 0 := by simpa [Polynomial.mem_support_iff] using hdeg
      rw [hm0, mul_zero]
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [Polynomial.coeff_monomial, show x.val ≠ deg from fun h => hdeg (h ▸ x.property)]
  let F_b : MvPolynomial (Option σ) ℂ := (MvPolynomial.optionEquivLeft ℂ σ).symm P_lift
  have hhext : ∀ s : σ, extFam s ∈ E_C := fun s => IntermediateField.subset_adjoin ℂ _ ⟨s, rfl⟩
  refine ⟨F_b, ?_, ?_⟩
  · rw [← aeval_optionEquivLeft_map E_C extFam hhext y F_b, AlgEquiv.apply_symm_apply, hP_lift,
      map_mul, Polynomial.aeval_C, minpoly.aeval E_C y, mul_zero]
  · rw [pderiv_none_optionEquivLeft E_C extFam hhext y F_b, AlgEquiv.apply_symm_apply, hP_lift,
      Polynomial.derivative_C_mul, map_mul, Polynomial.aeval_C]
    exact mul_ne_zero (fun h0 => hDm_ne (Subtype.ext h0)) hm'_ne

/- Given `t b` algebraic over `E_C = adjoin ℂ (range extFam)`, prove `Pi.single b 1` lies in
   the `K`-span of `{D_r(extFam s)}`. -/
private lemma single_mem_span_rowVec_of_algebraic {K σ : Type*} [Fintype σ] [Field K] [Algebra ℂ K]
    {m : ℕ} (t : Fin m → K) (D : Fin m → FieldDeriv K)
    (hDt : ∀ r b : Fin m, (D r).toFun (t b) = if b = r then 1 else 0)
    (extFam : σ → K) (b : Fin m)
    (halg_tb : IsAlgebraic (IntermediateField.adjoin ℂ (Set.range extFam)) (t b)) :
    Pi.single b (1 : K) ∈ Submodule.span K (Set.range fun s : σ => fun r : Fin m => (D r).toFun (extFam s)) := by
  let uOpt : Option σ → K := fun o => match o with | none => t b | some s => extFam s
  obtain ⟨F_b, hFb_zero, hFb_d_ne⟩ := clear_denom_minpoly_EC extFam (t b) halg_tb
  let c_coeff (s : σ) : K :=
    -(MvPolynomial.aeval uOpt (MvPolynomial.pderiv (some s) F_b)) /
      MvPolynomial.aeval uOpt (MvPolynomial.pderiv none F_b)
  have hlin : Pi.single b (1 : K) = ∑ s : σ, c_coeff s • (fun r : Fin m => (D r).toFun (extFam s)) := by
    funext r
    have hDr0 := congrArg (D r).toFun hFb_zero
    have hD0 : (D r).toFun 0 = 0 := by
      have h0 : (0 : K) = algebraMap ℂ K 0 := (map_zero _).symm
      conv_lhs => rw [h0]
      exact (D r).map_const 0
    rw [hD0, fieldDeriv_aeval (D r) uOpt F_b, Fintype.sum_option] at hDr0
    simp only [uOpt, hDt r b] at hDr0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c_coeff]
    have hsum_eq : ∑ s : σ,
        -(MvPolynomial.aeval uOpt (MvPolynomial.pderiv (some s) F_b)) /
          MvPolynomial.aeval uOpt (MvPolynomial.pderiv none F_b) * (D r).toFun (extFam s) =
        -(∑ s : σ,
          MvPolynomial.aeval uOpt (MvPolynomial.pderiv (some s) F_b) * (D r).toFun (extFam s)) /
          MvPolynomial.aeval uOpt (MvPolynomial.pderiv none F_b) := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsum_eq]
    by_cases hbr : b = r
    · subst hbr
      simp only [Pi.single_eq_same, ↓reduceIte, mul_one] at hDr0 ⊢
      have h1 : -(∑ s : σ,
          MvPolynomial.aeval uOpt (MvPolynomial.pderiv (some s) F_b) * (D b).toFun (extFam s)) =
          MvPolynomial.aeval uOpt (MvPolynomial.pderiv none F_b) := by
        linear_combination -hDr0
      rw [h1, div_self hFb_d_ne]
    · have hrb : r ≠ b := Ne.symm hbr
      simp only [Pi.single_eq_of_ne hrb, hbr, ↓reduceIte, mul_zero, zero_add] at hDr0 ⊢
      rw [hDr0, neg_zero, zero_div]
  rw [hlin]
  exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

private lemma isAlgebraic_of_dep_insert {K : Type*} [Field K] [Algebra ℂ K]
    {m k : ℕ} (t : Fin m → K) (u : Fin (k + 1) → K)
    (C : Finset (Fin m)) (b : Fin m) (hb : b ∉ C)
    (hCind : AlgebraicIndependent ℂ (Sum.elim u (fun c : C => t c.val)))
    (hnot : ¬ AlgebraicIndependent ℂ (Sum.elim u (fun c : (insert b C : Finset (Fin m)) => t c.val))) :
    IsAlgebraic (IntermediateField.adjoin ℂ (Set.range (Sum.elim u (fun c : C => t c.val)))) (t b) := by
  let extFam (S : Finset (Fin m)) : Fin (k + 1) ⊕ S → K := Sum.elim u (fun c => t c.val)
  let E_C : IntermediateField ℂ K := IntermediateField.adjoin ℂ (Set.range (extFam C))
  rw [algebraicIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨F, hF0, hFne⟩ := hnot
  let eOpt : Option (Fin (k + 1) ⊕ C) ≃ (Fin (k + 1) ⊕ (insert b C : Finset (Fin m))) :=
    { toFun := fun o => match o with
        | none => Sum.inr ⟨b, Finset.mem_insert_self b C⟩
        | some (Sum.inl a) => Sum.inl a
        | some (Sum.inr c) => Sum.inr ⟨c.val, Finset.mem_insert_of_mem c.property⟩
      invFun := fun s => match s with
        | Sum.inl a => some (Sum.inl a)
        | Sum.inr c => if h : c.val = b then none else
            some (Sum.inr ⟨c.val, (Finset.mem_insert.mp c.property).resolve_left h⟩)
      left_inv := fun o => by
        cases o with
        | none => simp
        | some s =>
          cases s with
          | inl a => simp
          | inr c =>
            have hne' : c.val ≠ b := fun h => hb (h ▸ c.property)
            simp [hne']
      right_inv := fun s => by
        cases s with
        | inl a => simp
        | inr c =>
          by_cases h : c.val = b
          · simp [h]; exact Subtype.ext h.symm
          · simp [h] }
  let F' : MvPolynomial (Option (Fin (k + 1) ⊕ C)) ℂ := MvPolynomial.rename eOpt.symm F
  have hF'_ne : F' ≠ 0 := fun h0 =>
    hFne ((MvPolynomial.rename_injective eOpt.symm eOpt.symm.injective) (by simpa [F'] using h0))
  let evC : MvPolynomial (Fin (k + 1) ⊕ C) ℂ →ₐ[ℂ] E_C :=
    MvPolynomial.aeval (fun s => (⟨extFam C s, IntermediateField.subset_adjoin ℂ _ ⟨s, rfl⟩⟩ : E_C))
  have hevC_inj : Function.Injective evC := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    apply algebraicIndependent_iff.mp hCind p
    have hval := congrArg Subtype.val hp
    have hcomp : extFam C = ⇑E_C.val ∘ fun s => (⟨extFam C s, IntermediateField.subset_adjoin ℂ _ ⟨s, rfl⟩⟩ : E_C) := rfl
    change MvPolynomial.aeval (extFam C) p = 0
    rw [hcomp, ← algHom_aeval]
    exact hval
  let Q : Polynomial E_C := Polynomial.map evC.toRingHom (MvPolynomial.optionEquivLeft ℂ _ F')
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hopt_ne : MvPolynomial.optionEquivLeft ℂ _ F' ≠ 0 := fun h =>
      hF'_ne ((MvPolynomial.optionEquivLeft ℂ _).injective (by simpa using h))
    apply hopt_ne
    apply Polynomial.ext; intro d
    have hd := congrArg (fun q : Polynomial E_C => q.coeff d) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hd
    exact hevC_inj (by rw [Polynomial.coeff_zero, map_zero]; exact hd)
  refine ⟨Q, hQ_ne, ?_⟩
  have hhext : ∀ s : Fin (k + 1) ⊕ C, extFam C s ∈ E_C :=
    fun s => IntermediateField.subset_adjoin ℂ _ ⟨s, rfl⟩
  have hcomm := aeval_optionEquivLeft_map E_C (extFam C) hhext (t b) F'
  dsimp only [Q]
  rw [hcomm]
  have hren : MvPolynomial.aeval (fun o => extFam (insert b C) (eOpt o)) F' =
      MvPolynomial.aeval (extFam (insert b C)) F := by
    unfold F'
    rw [MvPolynomial.aeval_rename]
    congr 2; funext s; simp [eOpt.apply_symm_apply]
  have h0 : MvPolynomial.aeval (fun o => extFam (insert b C) (eOpt o)) F' = 0 := hren.trans hF0
  convert h0 using 3
  funext o; cases o with | none => rfl | some s => cases s <;> rfl

/- Steinitz exchange + Jacobian non-degeneracy over an abstract field `K / ℂ` with `m`
   `ℂ`-derivations `D_r` dual to coordinates `t_r` (`D_r (t_b) = δ_{r, b}`). -/
private lemma steinitz_jacobian_det_ne_zero {K : Type*} [Field K] [Algebra ℂ K]
    {k : ℕ} (hk : 2 ≤ k)
    (t : Fin (2 * k) → K)
    (D : Fin (2 * k) → FieldDeriv K)
    (hDt : ∀ r b : Fin (2 * k), (D r).toFun (t b) = if b = r then 1 else 0)
    (htr : TrDegLe ℂ K (2 * k))
    (u : Fin (k + 1) → K) (hu : AlgebraicIndependent ℂ u) :
    ∃ c_sub : Fin (k - 1) → Fin (2 * k),
      (Matrix.of fun row col : Fin (2 * k) =>
        if hrow : row.val < k + 1 then (D col).toFun (u ⟨row.val, hrow⟩)
        else (D col).toFun (t (c_sub ⟨row.val - (k + 1), by omega⟩))).det ≠ 0 := by
  let extFam (C : Finset (Fin (2 * k))) : Fin (k + 1) ⊕ C → K :=
    Sum.elim u (fun c => t c.val)
  let good (C : Finset (Fin (2 * k))) : Prop := AlgebraicIndependent ℂ (extFam C)
  have hex : ∃ C : Finset (Fin (2 * k)), good C := ⟨∅, by
    dsimp only [good, extFam]
    let e : Fin (k + 1) ⊕ (∅ : Finset (Fin (2 * k))) ≃ Fin (k + 1) :=
      Equiv.sumEmpty (Fin (k + 1)) (∅ : Finset (Fin (2 * k)))
    have hcomp : Sum.elim u (fun c : (∅ : Finset (Fin (2 * k))) => t c.val) = u ∘ e := by
      funext x; cases x with
      | inl a => simp [e]
      | inr c => exact absurd c.property (Finset.notMem_empty _)
    rw [hcomp]
    exact hu.comp e e.injective⟩
  have hne : (Finset.univ.filter good).Nonempty := by
    obtain ⟨C, hC⟩ := hex; exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩⟩
  obtain ⟨C, hCmem, hCmax⟩ := Finset.exists_max_image (Finset.univ.filter good) Finset.card hne
  have hCind : AlgebraicIndependent ℂ (extFam C) := (Finset.mem_filter.mp hCmem).2
  have hC_le : C.card ≤ k - 1 := by
    by_contra hgt
    have hge : 2 * k + 1 ≤ (k + 1) + C.card := by omega
    let eCard : Fin ((k + 1) + C.card) ≃ (Fin (k + 1) ⊕ C) :=
      (finCongr (by simp [Fintype.card_sum, Fintype.card_coe])).trans
        (Fintype.equivFin (Fin (k + 1) ⊕ C)).symm
    apply htr (fun i : Fin (2 * k + 1) => extFam C (eCard ⟨i.val, lt_of_lt_of_le i.isLt hge⟩))
    refine hCind.comp (fun i : Fin (2 * k + 1) => eCard ⟨i.val, lt_of_lt_of_le i.isLt hge⟩) ?_
    intro i₁ i₂ heq
    exact Fin.ext (congrArg (fun x : Fin ((k + 1) + C.card) => x.val) (eCard.injective heq))
  have halg_tb : ∀ b : Fin (2 * k),
      IsAlgebraic (IntermediateField.adjoin ℂ (Set.range (extFam C))) (t b) := by
    intro b
    by_cases hb : b ∈ C
    · exact isAlgebraic_algebraMap
        (⟨t b, IntermediateField.subset_adjoin ℂ _ ⟨Sum.inr ⟨b, hb⟩, rfl⟩⟩ :
          IntermediateField.adjoin ℂ (Set.range (extFam C)))
    · refine isAlgebraic_of_dep_insert t u C b hb hCind ?_
      intro hg
      have hle := hCmax (insert b C) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)
      rw [Finset.card_insert_of_notMem hb] at hle; omega
  let rowVec (s : Fin (k + 1) ⊕ C) : Fin (2 * k) → K := fun r => (D r).toFun (extFam C s)
  have hspan_top : Submodule.span K (Set.range rowVec) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ b : Fin (2 * k), v b • Pi.single b (1 : K) := by
      funext r; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (single_mem_span_rowVec_of_algebraic t D hDt (extFam C) b (halg_tb b))
  -- Since `rowVec` spans `Fin (2*k) → K` (dimension `2*k`), we get `2*k ≤ (k+1) + C.card`,
  -- hence `C.card = k - 1`, AND the `(2k)×(2k)` matrix of `rowVec` has nonzero determinant!
  have hge_card : 2 * k ≤ (k + 1) + C.card := by
    have h1 := finrank_span_le_card (R := K) (Set.range rowVec)
    have hcard_rng : (Set.range rowVec).toFinset.card ≤ Fintype.card (Fin (k + 1) ⊕ C) := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le
    rw [hspan_top, finrank_top, Module.finrank_fin_fun] at h1
    have hcard_eq : Fintype.card (Fin (k + 1) ⊕ C) = (k + 1) + C.card := by
      simp [Fintype.card_sum, Fintype.card_coe]
    have htofin : Fintype.card (Set.range rowVec) = (Set.range rowVec).toFinset.card :=
      (Set.toFinset_card _).symm
    omega
  have hC_eq : C.card = k - 1 := by omega
  let eC : Fin (k - 1) ≃ C := (finCongr hC_eq.symm).trans C.equivFin.symm
  refine ⟨fun b => (eC b).val, ?_⟩
  let M : Matrix (Fin (2 * k)) (Fin (2 * k)) K := Matrix.of fun row col =>
    if hrow : row.val < k + 1 then (D col).toFun (u ⟨row.val, hrow⟩)
    else (D col).toFun (t (eC ⟨row.val - (k + 1), by omega⟩).val)
  have hM_span : Submodule.span K (Set.range (fun row : Fin (2 * k) => M row)) = ⊤ := by
    rw [← hspan_top]
    apply le_antisymm
    · exact le_top.trans (le_of_eq hspan_top.symm)
    · rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      apply Submodule.subset_span
      cases s with
      | inl a =>
        refine ⟨⟨a.val, by omega⟩, ?_⟩
        funext col
        simp only [M, Matrix.of_apply, dif_pos a.isLt, Fin.eta, rowVec, extFam, Sum.elim_inl]
      | inr c =>
        let idx := eC.symm c
        refine ⟨⟨(k + 1) + idx.val, by omega⟩, ?_⟩
        funext col
        have hnot : ¬ ((k + 1) + idx.val) < k + 1 := by omega
        simp only [M, Matrix.of_apply, dif_neg hnot, rowVec, extFam, Sum.elim_inr]
        have heq : (⟨((k + 1) + idx.val) - (k + 1), by omega⟩ : Fin (k - 1)) = idx := by
          ext; dsimp; omega
        rw [heq, Equiv.apply_symm_apply]
  -- A `(2k) × (2k)` matrix whose rows span `K^{2k}` has nonzero determinant!
  intro hdet0
  obtain ⟨w, hw_ne, hMw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
  have hli : LinearIndependent K (fun row : Fin (2 * k) => M row) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hM_span.symm) (by simp)
  have hcomb : ∑ row : Fin (2 * k), w row • M row = 0 := by
    funext col
    have hc := congrFun hMw col
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact hc
  exact hw_ne (funext (Fintype.linearIndependent_iff.mp hli w hcomb))

/- =========================================================================
   SECTION 4: HOMOGENIZATION, TOP-DIM JACOBIAN EVALUATION & MAIN DICHOTOMY
   ========================================================================= -/

private lemma poly_eval_map_eq_sum_support {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (Q : Polynomial R) (u : S) :
    Polynomial.eval u (Q.map f) = ∑ m ∈ Q.support, f (Q.coeff m) * u ^ m := by
  conv_lhs => rw [Q.as_sum_support]
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.map_monomial, Polynomial.eval_monomial]

private lemma poly_aeval_map_eq_sum_support {R K : Type*} [CommSemiring R] [CommRing K]
    (f : R →+* K) (Q : Polynomial R) (y : K) :
    Polynomial.aeval y (Q.map f) = ∑ m ∈ Q.support, f (Q.coeff m) * y ^ m := by
  conv_lhs => rw [Q.as_sum_support]
  rw [Polynomial.map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.map_monomial, Polynomial.aeval_monomial]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]

private def homogPoly {n : ℕ} {S : Finset (RealIdx n)}
    (Q : Polynomial (MvPolynomial S ℝ)) (numY denY : MvPolynomial (RealIdx n) ℝ) :
    MvPolynomial (RealIdx n) ℝ :=
  ∑ m ∈ Q.support,
    MvPolynomial.rename Subtype.val (Q.coeff m) * numY ^ m * denY ^ (Q.natDegree - m)

private lemma homogPoly_eval {n : ℕ} {S : Finset (RealIdx n)}
    (Q : Polynomial (MvPolynomial S ℝ)) (numY denY : MvPolynomial (RealIdx n) ℝ)
    (x : HSpace n) (hden : MvPolynomial.eval (unpack x) denY ≠ 0) :
    MvPolynomial.eval (unpack x) (homogPoly Q numY denY) =
      MvPolynomial.eval (unpack x) denY ^ Q.natDegree *
        polyEvalAt Q (fun i : S => unpack x i.val)
          (MvPolynomial.eval (unpack x) numY / MvPolynomial.eval (unpack x) denY) := by
  unfold homogPoly polyEvalAt
  rw [map_sum, poly_eval_map_eq_sum_support, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : m ≤ Q.natDegree := Polynomial.le_natDegree_of_mem_supp m hm
  rw [map_mul, map_mul, map_pow, map_pow, MvPolynomial.eval_rename]
  change MvPolynomial.eval (fun i : S => unpack x i.val) (Q.coeff m) *
      MvPolynomial.eval (unpack x) numY ^ m *
      MvPolynomial.eval (unpack x) denY ^ (Q.natDegree - m) = _
  rw [div_pow]
  have hpow : MvPolynomial.eval (unpack x) denY ^ Q.natDegree =
      MvPolynomial.eval (unpack x) denY ^ m *
        MvPolynomial.eval (unpack x) denY ^ (Q.natDegree - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [hpow]
  have hdm : MvPolynomial.eval (unpack x) denY ^ m ≠ 0 := pow_ne_zero m hden
  field_simp [hdm]

private lemma homogPoly_fracToK {n : ℕ} {P : Ideal (MvPolynomial (RealIdx n) ℝ)} [P.IsPrime]
    {S : Finset (RealIdx n)}
    (Q : Polynomial (MvPolynomial S ℝ)) (numY denY : MvPolynomial (RealIdx n) ℝ)
    (hden : fracToK P denY ≠ 0) :
    fracToK P (homogPoly Q numY denY) =
      fracToK P denY ^ Q.natDegree *
        Polynomial.aeval (fracToK P numY / fracToK P denY) (Q.map (fracToKS P S).toRingHom) := by
  unfold homogPoly
  rw [map_sum, poly_aeval_map_eq_sum_support, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : m ≤ Q.natDegree := Polynomial.le_natDegree_of_mem_supp m hm
  rw [map_mul, map_mul, map_pow, map_pow]
  change fracToKS P S (Q.coeff m) * fracToK P numY ^ m * fracToK P denY ^ (Q.natDegree - m) = _
  rw [div_pow]
  have hpow : fracToK P denY ^ Q.natDegree =
      fracToK P denY ^ m * fracToK P denY ^ (Q.natDegree - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [hpow]
  have hdm : fracToK P denY ^ m ≠ 0 := pow_ne_zero m hden
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  field_simp [hdm]

private lemma eval_entryComplexPoly {n : ℕ} (x : HSpace n) (a : Coord n) :
    MvPolynomial.eval (fun r => (unpack x r : ℂ)) (entryComplexPoly a) = x a := by
  unfold entryComplexPoly
  rw [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_X,
    unpack_apply_false, unpack_apply_true, mul_comm Complex.I]
  exact Complex.re_add_im (x a)

private lemma trdeg_le_of_adjoin_simple_top {K : Type*} [Field K] [Algebra ℂ K]
    {m : ℕ} (t : Fin m → K) (y : K)
    (hy_alg : IsAlgebraic (IntermediateField.adjoin ℂ (Set.range t)) y)
    (htop : IntermediateField.adjoin (IntermediateField.adjoin ℂ (Set.range t)) ({y} : Set K) = ⊤) :
    TrDegLe ℂ K m := by
  let F_t : IntermediateField ℂ K := IntermediateField.adjoin ℂ (Set.range t)
  have hfin_Ey : FiniteDimensional F_t (IntermediateField.adjoin F_t ({y} : Set K)) :=
    @IntermediateField.finiteDimensional_adjoin F_t _ K _ _ _ (Set.finite_singleton y).to_subtype
      fun w hw => by rw [Set.mem_singleton_iff] at hw; subst hw; exact hy_alg.isIntegral
  have hfin_K : FiniteDimensional F_t K := by
    let eTop := (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
    exact Module.Finite.equiv eTop.toLinearEquiv
  have halg_K : Algebra.IsAlgebraic F_t K := @Algebra.IsAlgebraic.of_finite F_t K _ _ _ _ hfin_K
  simpa [Fintype.card_fin] using trdeg_le_of_finset_adjoin_algebraic t halg_K

private lemma trdeg_KC_X_mem {n k : ℕ} {W' : Set (HSpace n)}
    [hP : (realVanishingIdeal W').IsPrime] [hPC : (complexVanishingIdeal W').IsPrime]
    (core : RealParamCore n k (realVanishingIdeal W')) (eS : Fin (2 * k) ≃ core.S)
    (j : RealIdx n) :
    let Kℂ := FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')
    let t : Fin (2 * k) → Kℂ := fun r => fracToKC W' (MvPolynomial.X (eS r).val)
    let F_t : IntermediateField ℂ Kℂ := IntermediateField.adjoin ℂ (Set.range t)
    let yℂ : Kℂ := embedRC W' (fracToK (realVanishingIdeal W') core.numY / fracToK (realVanishingIdeal W') core.denY)
    fracToKC W' (MvPolynomial.X j) ∈ IntermediateField.adjoin F_t ({yℂ} : Set Kℂ) := by
  intro Kℂ t F_t yℂ
  let E_y := IntermediateField.adjoin F_t ({yℂ} : Set Kℂ)
  let toFt : MvPolynomial core.S ℝ →ₐ[ℝ] F_t :=
    MvPolynomial.aeval fun a : core.S =>
      (⟨t (eS.symm a), IntermediateField.subset_adjoin ℂ _ ⟨eS.symm a, rfl⟩⟩ : F_t)
  have htoFt_val : ∀ p : MvPolynomial core.S ℝ,
      (toFt p).val = embedRC W' (fracToKS (realVanishingIdeal W') core.S p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, fracToKS, AlgHom.comp_apply, MvPolynomial.rename_C,
        ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]; rfl
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, map_add, map_add]; change (toFt p₁).val + (toFt p₂).val = _; rw [h₁, h₂]
    | mul_X p₁ a h₁ =>
      rw [map_mul, map_mul, map_mul]; change (toFt p₁).val * (toFt (MvPolynomial.X a)).val = _
      rw [h₁]; congr 1; rw [MvPolynomial.aeval_X]
      change t (eS.symm a) = embedRC W' (fracToKS (realVanishingIdeal W') core.S (MvPolynomial.X a))
      rw [embedRC_fracToKS, MvPolynomial.rename_X, MvPolynomial.map_X]; simp [t]
  have hBj_ne : fracToKS (realVanishingIdeal W') core.S (core.B j) ≠ 0 := by
    intro h0
    apply core.hB_ne j
    apply algebraicIndependent_iff.mp core.hS_ind (core.B j)
    have hcomp : ∀ q : MvPolynomial core.S ℝ,
        fracToKS (realVanishingIdeal W') core.S q =
          MvPolynomial.aeval (fun a : core.S => fracToK (realVanishingIdeal W') (MvPolynomial.X a.val)) q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp [fracToKS]
      | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X q₁ a h₁ =>
        rw [map_mul, map_mul, h₁]; congr 1
        simp only [fracToKS, AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.aeval_X]
    rw [← hcomp]; exact h0
  have hBj_ne_C : embedRC W' (fracToKS (realVanishingIdeal W') core.S (core.B j)) ≠ 0 := fun h0 =>
    hBj_ne ((embedRC W').injective (by rw [map_zero]; exact h0))
  have hBA_C := congrArg (embedRC W') (core.hBA_y j)
  rw [map_mul, embedRC_fracToK, MvPolynomial.map_X] at hBA_C
  have hXj_eq : fracToKC W' (MvPolynomial.X j) =
      embedRC W' (Polynomial.aeval (fracToK (realVanishingIdeal W') core.numY /
          fracToK (realVanishingIdeal W') core.denY)
        ((core.A j).map (fracToKS (realVanishingIdeal W') core.S).toRingHom)) /
        embedRC W' (fracToKS (realVanishingIdeal W') core.S (core.B j)) :=
    eq_div_of_mul_eq hBj_ne_C (by rw [mul_comm]; exact hBA_C)
  rw [hXj_eq]
  have hden_mem : embedRC W' (fracToKS (realVanishingIdeal W') core.S (core.B j)) ∈ E_y := by
    rw [← htoFt_val]; exact E_y.algebraMap_mem (toFt (core.B j))
  have hnum_mem : embedRC W' (Polynomial.aeval (fracToK (realVanishingIdeal W') core.numY /
      fracToK (realVanishingIdeal W') core.denY)
      ((core.A j).map (fracToKS (realVanishingIdeal W') core.S).toRingHom)) ∈ E_y := by
    rw [poly_aeval_map_eq_sum_support, map_sum]
    refine E_y.sum_mem fun m _ => ?_
    rw [map_mul, map_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← htoFt_val]
    exact E_y.mul_mem (E_y.algebraMap_mem (toFt ((core.A j).coeff m)))
      (E_y.pow_mem (IntermediateField.subset_adjoin F_t _ (Set.mem_singleton yℂ)) m)
  exact E_y.div_mem hnum_mem hden_mem

private lemma trdeg_KC_le_of_core {n k : ℕ} {W' : Set (HSpace n)}
    [hP : (realVanishingIdeal W').IsPrime] [hPC : (complexVanishingIdeal W').IsPrime]
    (core : RealParamCore n k (realVanishingIdeal W')) (hcard : core.S.card = 2 * k) :
    TrDegLe ℂ (FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')) (2 * k) := by
  let Kℝ := FractionRing (MvPolynomial (RealIdx n) ℝ ⧸ realVanishingIdeal W')
  let Kℂ := FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')
  let eS : Fin (2 * k) ≃ core.S := (finCongr hcard.symm).trans core.S.equivFin.symm
  let t : Fin (2 * k) → Kℂ := fun r => fracToKC W' (MvPolynomial.X (eS r).val)
  let F_t : IntermediateField ℂ Kℂ := IntermediateField.adjoin ℂ (Set.range t)
  let toFt : MvPolynomial core.S ℝ →ₐ[ℝ] F_t :=
    MvPolynomial.aeval fun a : core.S =>
      (⟨t (eS.symm a), IntermediateField.subset_adjoin ℂ _ ⟨eS.symm a, rfl⟩⟩ : F_t)
  have htoFt_val : ∀ p : MvPolynomial core.S ℝ,
      (toFt p).val = embedRC W' (fracToKS (realVanishingIdeal W') core.S p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, fracToKS, AlgHom.comp_apply, MvPolynomial.rename_C,
        ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]; rfl
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, map_add, map_add]; change (toFt p₁).val + (toFt p₂).val = _; rw [h₁, h₂]
    | mul_X p₁ a h₁ =>
      rw [map_mul, map_mul, map_mul]; change (toFt p₁).val * (toFt (MvPolynomial.X a)).val = _
      rw [h₁]; congr 1; rw [MvPolynomial.aeval_X]
      change t (eS.symm a) = embedRC W' (fracToKS (realVanishingIdeal W') core.S (MvPolynomial.X a))
      rw [embedRC_fracToKS, MvPolynomial.rename_X, MvPolynomial.map_X]; simp [t]
  let y : Kℝ := fracToK (realVanishingIdeal W') core.numY / fracToK (realVanishingIdeal W') core.denY
  let yℂ : Kℂ := embedRC W' y
  have hG_map_ne : core.G.map toFt.toRingHom ≠ 0 := by
    intro h0
    have hG0 : core.G.map (fracToKS (realVanishingIdeal W') core.S).toRingHom = 0 := by
      apply Polynomial.ext; intro m
      have hm := congrArg (fun q : Polynomial F_t => (q.coeff m).val) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hm
      change (toFt (core.G.coeff m)).val = 0 at hm
      rw [htoFt_val] at hm
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      exact (embedRC W').injective (by rw [map_zero]; exact hm)
    have hd0 : (Polynomial.derivative core.G).map (fracToKS (realVanishingIdeal W') core.S).toRingHom = 0 := by
      rw [← Polynomial.derivative_map, hG0, Polynomial.derivative_zero]
    have hzero := core.hdG_y
    rw [hd0, map_zero] at hzero
    exact hzero rfl
  have hy_alg : IsAlgebraic F_t yℂ := by
    refine ⟨core.G.map toFt.toRingHom, hG_map_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    conv_lhs => rw [core.G.as_sum_support]
    rw [Polynomial.eval₂_finsetSum]
    have hG0 := congrArg (embedRC W') core.hG_y
    rw [poly_aeval_map_eq_sum_support, map_sum, map_zero] at hG0
    rw [← hG0]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.eval₂_monomial, map_mul, map_pow]
    change (toFt (core.G.coeff m)).val * yℂ ^ m = _
    rw [htoFt_val]
    rfl
  let E_y : IntermediateField F_t Kℂ := IntermediateField.adjoin F_t ({yℂ} : Set Kℂ)
  have hEy_top : E_y = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, _, rfl⟩ := fracMapC_rep (complexVanishingIdeal W') z
    have hpoly_mem : ∀ q : MvPolynomial (RealIdx n) ℂ, fracMapC (complexVanishingIdeal W') q ∈ E_y := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c =>
        have hC : fracMapC (complexVanishingIdeal W') (MvPolynomial.C c) = algebraMap ℂ Kℂ c := by
          rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        rw [hC]
        exact E_y.algebraMap_mem (⟨algebraMap ℂ Kℂ c, F_t.algebraMap_mem c⟩ : F_t)
      | add q₁ q₂ h₁ h₂ => rw [map_add]; exact E_y.add_mem h₁ h₂
      | mul_X q₁ j h₁ => rw [map_mul]; exact E_y.mul_mem h₁ (trdeg_KC_X_mem core eS j)
    exact E_y.div_mem (hpoly_mem a) (hpoly_mem b)
  exact trdeg_le_of_adjoin_simple_top t yℂ hy_alg hEy_top

private lemma evalAtC_DX_coord {n k : ℕ} {W' : Set (HSpace n)}
    [(realVanishingIdeal W').IsPrime] [(complexVanishingIdeal W').IsPrime]
    (core : RealParamCore n k (realVanishingIdeal W'))
    (eS : Fin (2 * k) ≃ core.S)
    (D : Fin (2 * k) → FieldDeriv (FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')))
    (hD : ∀ (r : Fin (2 * k)) (j : RealIdx n),
      let P := realVanishingIdeal W'
      let y := fracToK P core.numY / fracToK P core.denY
      let dGdu := Polynomial.aeval y ((Polynomial.derivative core.G).map (fracToKS P core.S).toRingHom)
      let dφ := -(∑ m ∈ core.G.support, fracToKS P core.S (MvPolynomial.pderiv (eS r) (core.G.coeff m)) * y ^ m) / dGdu
      (D r).toFun (fracToKC W' (MvPolynomial.X j)) = embedRC W' (
        if hj : j ∈ core.S then (if (⟨j, hj⟩ : core.S) = eS r then 1 else 0)
        else
          let Bj := fracToKS P core.S (core.B j)
          let Aj := Polynomial.aeval y ((core.A j).map (fracToKS P core.S).toRingHom)
          let dB := fracToKS P core.S (MvPolynomial.pderiv (eS r) (core.B j))
          let dA := polyTotalDeriv (fracToKS P core.S) y dφ (eS r) (core.A j)
          (dA * Bj - Aj * dB) / Bj ^ 2))
    (x : HSpace n) (hx : x ∈ realZeroLocus (realVanishingIdeal W'))
    (hdenY_x : MvPolynomial.eval (unpack x) core.denY ≠ 0)
    (hB_x : ∀ j : RealIdx n, MvPolynomial.eval (fun i : core.S => unpack x i.val) (core.B j) ≠ 0)
    (hdG_x : polyEvalDerivU core.G (fun i : core.S => unpack x i.val)
      (MvPolynomial.eval (unpack x) core.numY / MvPolynomial.eval (unpack x) core.denY) ≠ 0)
    (col : Fin (2 * k)) (j : RealIdx n) :
    let u := MvPolynomial.eval (unpack x) core.numY / MvPolynomial.eval (unpack x) core.denY
    let t : core.S → ℝ := fun i => unpack x i.val
    let dGdu := polyEvalDerivU core.G t u
    let dφdt := -(polyEvalPDeriv (eS col) core.G t u) / dGdu
    let v_tan : HSpace n := unpack.symm fun j : RealIdx n =>
      if hj : j ∈ core.S then (if (⟨j, hj⟩ : core.S) = eS col then 1 else 0)
      else
        let Bj := MvPolynomial.eval t (core.B j)
        let Aj := polyEvalAt (core.A j) t u
        let dB := MvPolynomial.eval t (MvPolynomial.pderiv (eS col) (core.B j))
        let dA := polyEvalPDeriv (eS col) (core.A j) t u + polyEvalDerivU (core.A j) t u * dφdt
        (dA * Bj - Aj * dB) / Bj ^ 2
    EvalAtC W' x ((D col).toFun (fracToKC W' (MvPolynomial.X j))) ((unpack v_tan j : ℝ) : ℂ) := by
  intro u t dGdu dφdt v_tan
  let P := realVanishingIdeal W'
  let yK := fracToK P core.numY / fracToK P core.denY
  have hev_y : EvalAtC W' x (embedRC W' yK) (u : ℂ) := by
    have h1 : embedRC W' yK = embedRC W' (fracToK P core.numY) / embedRC W' (fracToK P core.denY) :=
      map_div₀ (embedRC W') _ _
    rw [h1]
    have hu_eq : (u : ℂ) = ((MvPolynomial.eval (unpack x) core.numY : ℝ) : ℂ) /
        ((MvPolynomial.eval (unpack x) core.denY : ℝ) : ℂ) := by simp [u]
    rw [hu_eq]
    exact evalAtC_div (evalAtC_of_realPoly core.numY) (evalAtC_of_realPoly core.denY)
      (Complex.ofReal_ne_zero.mpr hdenY_x)
  have hev_KS : ∀ p : MvPolynomial core.S ℝ,
      EvalAtC W' x (embedRC W' (fracToKS P core.S p)) ((MvPolynomial.eval t p : ℝ) : ℂ) := by
    intro p
    have hev_ren : MvPolynomial.eval (unpack x) (MvPolynomial.rename Subtype.val p) =
        MvPolynomial.eval t p := MvPolynomial.eval_rename _ _ _
    rw [← hev_ren]
    exact evalAtC_of_realPoly (MvPolynomial.rename Subtype.val p)
  have hev_polyAt : ∀ Q : Polynomial (MvPolynomial core.S ℝ),
      EvalAtC W' x (embedRC W' (Polynomial.aeval yK (Q.map (fracToKS P core.S).toRingHom)))
        ((polyEvalAt Q t u : ℝ) : ℂ) := by
    intro Q
    rw [poly_aeval_map_eq_sum_support, map_sum]
    unfold polyEvalAt
    rw [poly_eval_map_eq_sum_support, Complex.ofReal_sum]
    refine evalAtC_sum hx Q.support _ _ fun m _ => ?_
    rw [map_mul, map_pow, Complex.ofReal_mul, Complex.ofReal_pow]
    exact evalAtC_mul (hev_KS (Q.coeff m)) (evalAtC_pow hev_y m)
  have hev_polyPDeriv : ∀ (i : core.S) (Q : Polynomial (MvPolynomial core.S ℝ)),
      EvalAtC W' x
        (embedRC W' (∑ m ∈ Q.support, fracToKS P core.S (MvPolynomial.pderiv i (Q.coeff m)) * yK ^ m))
        ((polyEvalPDeriv i Q t u : ℝ) : ℂ) := by
    intro i Q
    rw [map_sum]
    unfold polyEvalPDeriv
    rw [Complex.ofReal_sum]
    refine evalAtC_sum hx Q.support _ _ fun m _ => ?_
    rw [map_mul, map_pow, Complex.ofReal_mul, Complex.ofReal_pow]
    exact evalAtC_mul (hev_KS (MvPolynomial.pderiv i (Q.coeff m))) (evalAtC_pow hev_y m)
  have hev_dφ :
      EvalAtC W' x (embedRC W' (-(∑ m ∈ core.G.support,
          fracToKS P core.S (MvPolynomial.pderiv (eS col) (core.G.coeff m)) * yK ^ m) /
        Polynomial.aeval yK ((Polynomial.derivative core.G).map (fracToKS P core.S).toRingHom)))
        ((dφdt : ℝ) : ℂ) := by
    rw [map_div₀, map_neg]
    have hd_eq : (dφdt : ℂ) = -((polyEvalPDeriv (eS col) core.G t u : ℝ) : ℂ) / ((dGdu : ℝ) : ℂ) := by
      simp [dφdt]
    rw [hd_eq]
    exact evalAtC_div (evalAtC_neg (hev_polyPDeriv (eS col) core.G))
      (hev_polyAt (Polynomial.derivative core.G)) (Complex.ofReal_ne_zero.mpr hdG_x)
  rw [hD col j]
  have huv : unpack v_tan j =
      if hj : j ∈ core.S then (if (⟨j, hj⟩ : core.S) = eS col then 1 else 0)
      else
        let Bj := MvPolynomial.eval t (core.B j)
        let Aj := polyEvalAt (core.A j) t u
        let dB := MvPolynomial.eval t (MvPolynomial.pderiv (eS col) (core.B j))
        let dA := polyEvalPDeriv (eS col) (core.A j) t u + polyEvalDerivU (core.A j) t u * dφdt
        (dA * Bj - Aj * dB) / Bj ^ 2 := by
    change (unpack (unpack.symm _)) j = _; rw [unpack.apply_symm_apply]
  rw [huv]
  by_cases hj : j ∈ core.S
  · simp only [dif_pos hj]
    by_cases hij : (⟨j, hj⟩ : core.S) = eS col
    · simp only [if_pos hij, map_one, Complex.ofReal_one]
      simpa using evalAtC_const (W' := W') (x := x) 1
    · simp only [if_neg hij, map_zero, Complex.ofReal_zero]
      simpa using evalAtC_const (W' := W') (x := x) 0
  · simp only [dif_neg hj]
    rw [map_div₀, map_sub, map_mul, map_mul, map_pow]
    have hdA_ev : EvalAtC W' x (embedRC W' (polyTotalDeriv (fracToKS P core.S) yK
        (-(∑ m ∈ core.G.support, fracToKS P core.S (MvPolynomial.pderiv (eS col) (core.G.coeff m)) * yK ^ m) /
          Polynomial.aeval yK ((Polynomial.derivative core.G).map (fracToKS P core.S).toRingHom))
        (eS col) (core.A j)))
        (((polyEvalPDeriv (eS col) (core.A j) t u + polyEvalDerivU (core.A j) t u * dφdt : ℝ)) : ℂ) := by
      unfold polyTotalDeriv
      rw [map_add, map_mul, Complex.ofReal_add, Complex.ofReal_mul]
      exact evalAtC_add (hev_polyPDeriv (eS col) (core.A j))
        (evalAtC_mul (hev_polyAt (Polynomial.derivative (core.A j))) hev_dφ) hx
    have hrhs : ((((polyEvalPDeriv (eS col) (core.A j) t u +
        polyEvalDerivU (core.A j) t u * dφdt) * MvPolynomial.eval t (core.B j) -
        polyEvalAt (core.A j) t u * MvPolynomial.eval t (MvPolynomial.pderiv (eS col) (core.B j))) /
        MvPolynomial.eval t (core.B j) ^ 2 : ℝ) : ℂ) =
        (((polyEvalPDeriv (eS col) (core.A j) t u + polyEvalDerivU (core.A j) t u * dφdt : ℝ) : ℂ) *
          ((MvPolynomial.eval t (core.B j) : ℝ) : ℂ) -
        ((polyEvalAt (core.A j) t u : ℝ) : ℂ) *
          ((MvPolynomial.eval t (MvPolynomial.pderiv (eS col) (core.B j)) : ℝ) : ℂ)) /
        ((MvPolynomial.eval t (core.B j) : ℝ) : ℂ) ^ 2 := by push_cast; rfl
    rw [hrhs]
    exact evalAtC_div
      (evalAtC_sub (evalAtC_mul hdA_ev (hev_KS (core.B j)))
        (evalAtC_mul (hev_polyAt (core.A j)) (hev_KS (MvPolynomial.pderiv (eS col) (core.B j)))) hx)
      (evalAtC_pow (hev_KS (core.B j)) 2)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hB_x j)))

private lemma evalAtC_topDim_matrix {n k : ℕ} {W' : Set (HSpace n)}
    [(realVanishingIdeal W').IsPrime] [(complexVanishingIdeal W').IsPrime]
    (core : RealParamCore n k (realVanishingIdeal W'))
    (eS : Fin (2 * k) ≃ core.S) (j₀ : Fin (n + 1))
    (i_sub : Fin (k + 1) → Fin (n + 1)) (c_sub : Fin (k - 1) → Fin (2 * k))
    (D : Fin (2 * k) → FieldDeriv (FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')))
    (hD : ∀ (r : Fin (2 * k)) (j : RealIdx n),
      let P := realVanishingIdeal W'
      let y := fracToK P core.numY / fracToK P core.denY
      let dGdu := Polynomial.aeval y ((Polynomial.derivative core.G).map (fracToKS P core.S).toRingHom)
      let dφ := -(∑ m ∈ core.G.support, fracToKS P core.S (MvPolynomial.pderiv (eS r) (core.G.coeff m)) * y ^ m) / dGdu
      (D r).toFun (fracToKC W' (MvPolynomial.X j)) = embedRC W' (
        if hj : j ∈ core.S then (if (⟨j, hj⟩ : core.S) = eS r then 1 else 0)
        else
          let Bj := fracToKS P core.S (core.B j)
          let Aj := Polynomial.aeval y ((core.A j).map (fracToKS P core.S).toRingHom)
          let dB := fracToKS P core.S (MvPolynomial.pderiv (eS r) (core.B j))
          let dA := polyTotalDeriv (fracToKS P core.S) y dφ (eS r) (core.A j)
          (dA * Bj - Aj * dB) / Bj ^ 2))
    (x : HSpace n) (hx : x ∈ realZeroLocus (realVanishingIdeal W'))
    (hdenY_x : MvPolynomial.eval (unpack x) core.denY ≠ 0)
    (hB_x : ∀ j : RealIdx n, MvPolynomial.eval (fun i : core.S => unpack x i.val) (core.B j) ≠ 0)
    (hdG_x : polyEvalDerivU core.G (fun i : core.S => unpack x i.val)
      (MvPolynomial.eval (unpack x) core.numY / MvPolynomial.eval (unpack x) core.denY) ≠ 0) :
    let Kℂ := FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')
    let c_col : Fin (n + 1) → Kℂ := fun i => fracToKC W' (entryComplexPoly (i, j₀))
    let tK : Fin (2 * k) → Kℂ := fun r => fracToKC W' (MvPolynomial.X (eS r).val)
    let M_K : Matrix (Fin (2 * k)) (Fin (2 * k)) Kℂ := Matrix.of fun row col =>
      if hrow : row.val < k + 1 then
        (D col).toFun (c_col (i_sub ⟨row.val, hrow⟩)) * c_col j₀ -
          c_col (i_sub ⟨row.val, hrow⟩) * (D col).toFun (c_col j₀)
      else (D col).toFun (tK (c_sub ⟨row.val - (k + 1), by omega⟩))
    let u := MvPolynomial.eval (unpack x) core.numY / MvPolynomial.eval (unpack x) core.denY
    let t : core.S → ℝ := fun i => unpack x i.val
    let dGdu := polyEvalDerivU core.G t u
    let dφdt (r : Fin (2 * k)) : ℝ := -(polyEvalPDeriv (eS r) core.G t u) / dGdu
    let v_tan (r : Fin (2 * k)) : HSpace n := unpack.symm fun j : RealIdx n =>
      if hj : j ∈ core.S then (if (⟨j, hj⟩ : core.S) = eS r then 1 else 0)
      else
        let Bj := MvPolynomial.eval t (core.B j)
        let Aj := polyEvalAt (core.A j) t u
        let dB := MvPolynomial.eval t (MvPolynomial.pderiv (eS r) (core.B j))
        let dA := polyEvalPDeriv (eS r) (core.A j) t u + polyEvalDerivU (core.A j) t u * dφdt r
        (dA * Bj - Aj * dB) / Bj ^ 2
    let V_x : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ := Matrix.of fun row col =>
      if hrow : row.val < k + 1 then
        (v_tan col (i_sub ⟨row.val, hrow⟩, j₀) * x (j₀, j₀) -
          x (i_sub ⟨row.val, hrow⟩, j₀) * v_tan col (j₀, j₀))
      else
        ((unpack (v_tan col) (eS (c_sub ⟨row.val - (k + 1), by omega⟩)).val : ℝ) : ℂ)
    EvalAtC W' x M_K.det V_x.det := by
  intro Kℂ c_col tK M_K u t dGdu dφdt v_tan V_x
  have hev_DX : ∀ (col : Fin (2 * k)) (j : RealIdx n),
      EvalAtC W' x ((D col).toFun (fracToKC W' (MvPolynomial.X j)))
        ((unpack (v_tan col) j : ℝ) : ℂ) :=
    fun col j => evalAtC_DX_coord core eS D hD x hx hdenY_x hB_x hdG_x col j
  have hev_Dc : ∀ (col : Fin (2 * k)) (i : Fin (n + 1)),
      EvalAtC W' x ((D col).toFun (c_col i)) (v_tan col (i, j₀)) := by
    intro col i
    have hsplit : (D col).toFun (c_col i) =
        (D col).toFun (fracToKC W' (MvPolynomial.X ((i, j₀), false))) +
        algebraMap ℂ Kℂ Complex.I * (D col).toFun (fracToKC W' (MvPolynomial.X ((i, j₀), true))) := by
      dsimp only [c_col, entryComplexPoly]
      rw [map_add, map_mul, (D col).map_add]
      have hCI : fracToKC W' (MvPolynomial.C Complex.I) = algebraMap ℂ Kℂ Complex.I := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      rw [hCI, (D col).map_smul]
    rw [hsplit]
    have hv_eq : v_tan col (i, j₀) =
        ((unpack (v_tan col) ((i, j₀), false) : ℝ) : ℂ) +
        Complex.I * ((unpack (v_tan col) ((i, j₀), true) : ℝ) : ℂ) := by
      rw [unpack_apply_false, unpack_apply_true, mul_comm Complex.I]
      exact (Complex.re_add_im (v_tan col (i, j₀))).symm
    rw [hv_eq]
    exact evalAtC_add (hev_DX col ((i, j₀), false))
      (evalAtC_mul (evalAtC_const Complex.I) (hev_DX col ((i, j₀), true))) hx
  have hev_c : ∀ i : Fin (n + 1), EvalAtC W' x (c_col i) (x (i, j₀)) := fun i => by
    rw [← eval_entryComplexPoly x (i, j₀)]
    exact evalAtC_of_poly (entryComplexPoly (i, j₀))
  refine evalAtC_det hx M_K V_x fun row col => ?_
  simp only [M_K, V_x, Matrix.of_apply]
  by_cases hrow : row.val < k + 1
  · simp only [dif_pos hrow]
    exact evalAtC_sub
      (evalAtC_mul (hev_Dc col (i_sub ⟨row.val, hrow⟩)) (hev_c j₀))
      (evalAtC_mul (hev_c (i_sub ⟨row.val, hrow⟩)) (hev_Dc col j₀)) hx
  · simp only [dif_neg hrow]
    exact hev_DX col (eS (c_sub ⟨row.val - (k + 1), by omega⟩)).val

private lemma topDim_data_of_core {n k : ℕ} {W' : Set (HSpace n)}
    (hk : 2 ≤ k)
    [hP : (realVanishingIdeal W').IsPrime] [hPC : (complexVanishingIdeal W').IsPrime]
    (core : RealParamCore n k (realVanishingIdeal W')) (hcard : core.S.card = 2 * k)
    (j₀ : Fin (n + 1)) (hj₀ : MvPolynomial.X ((j₀, j₀), false) ∉ realVanishingIdeal W')
    (i_sub : Fin (k + 1) → Fin (n + 1))
    (hi_sub : AlgebraicIndependent ℂ (fun a : Fin (k + 1) =>
      fracToKC W' (entryComplexPoly (i_sub a, j₀)) / fracToKC W' (entryComplexPoly (j₀, j₀)))) :
    ∃ (H_det : MvPolynomial (RealIdx n) ℝ) (eS : Fin (2 * k) ≃ core.S)
      (c_sub : Fin (k - 1) → Fin (2 * k)),
      H_det ∉ realVanishingIdeal W' ∧
      ∀ (x : HSpace n), x ∈ realZeroLocus (realVanishingIdeal W') →
        MvPolynomial.eval (unpack x) core.denY ≠ 0 →
        (∀ j : RealIdx n, MvPolynomial.eval (fun i : core.S => unpack x i.val) (core.B j) ≠ 0) →
        polyEvalDerivU core.G (fun i : core.S => unpack x i.val)
          (MvPolynomial.eval (unpack x) core.numY / MvPolynomial.eval (unpack x) core.denY) ≠ 0 →
        MvPolynomial.eval (unpack x) H_det ≠ 0 →
        let u := MvPolynomial.eval (unpack x) core.numY / MvPolynomial.eval (unpack x) core.denY
        let t : core.S → ℝ := fun i => unpack x i.val
        let dGdu := polyEvalDerivU core.G t u
        let dφdt (r : Fin (2 * k)) : ℝ := -(polyEvalPDeriv (eS r) core.G t u) / dGdu
        let v_tan (r : Fin (2 * k)) : HSpace n := unpack.symm fun j : RealIdx n =>
          if hj : j ∈ core.S then (if (⟨j, hj⟩ : core.S) = eS r then 1 else 0)
          else
            let Bj := MvPolynomial.eval t (core.B j)
            let Aj := polyEvalAt (core.A j) t u
            let dB := MvPolynomial.eval t (MvPolynomial.pderiv (eS r) (core.B j))
            let dA := polyEvalPDeriv (eS r) (core.A j) t u + polyEvalDerivU (core.A j) t u * dφdt r
            (dA * Bj - Aj * dB) / Bj ^ 2
        (Matrix.of fun (row col : Fin (2 * k)) =>
          if hrow : row.val < k + 1 then
            (v_tan col (i_sub ⟨row.val, hrow⟩, j₀) * x (j₀, j₀) -
              x (i_sub ⟨row.val, hrow⟩, j₀) * v_tan col (j₀, j₀))
          else
            ((unpack (v_tan col) (eS (c_sub ⟨row.val - (k + 1), by omega⟩)).val : ℝ) : ℂ)).det ≠ 0 := by
  let P := realVanishingIdeal W'
  let Kℂ := FractionRing (MvPolynomial (RealIdx n) ℂ ⧸ complexVanishingIdeal W')
  let eS : Fin (2 * k) ≃ core.S := (finCongr hcard.symm).trans core.S.equivFin.symm
  let tK : Fin (2 * k) → Kℂ := fun r => fracToKC W' (MvPolynomial.X (eS r).val)
  let c_col : Fin (n + 1) → Kℂ := fun i => fracToKC W' (entryComplexPoly (i, j₀))
  have hc_j₀_ne : c_col j₀ ≠ 0 := by
    intro h0
    have hmem := (fracToKC_eq_zero_iff W' _).mp h0
    have hre := ((mem_complexVanishingIdeal_iff W' _).mp hmem).1
    have hmv : mvRe (entryComplexPoly (j₀, j₀)) = MvPolynomial.X ((j₀, j₀), false) := by
      unfold entryComplexPoly; ext d
      rw [mvRe_coeff, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
        MvPolynomial.coeff_X]
      split_ifs <;> simp
    rw [hmv] at hre; exact hj₀ hre
  choose D hD using fun r : Fin (2 * k) => exists_complex_coord_deriv core (eS r)
  have hDt : ∀ r b : Fin (2 * k), (D r).toFun (tK b) = if b = r then 1 else 0 := by
    intro r b
    dsimp only [tK]
    rw [hD r (eS b).val]
    have hmem : (eS b).val ∈ core.S := (eS b).property
    simp only [dif_pos hmem, Subtype.coe_eta]
    by_cases hbr : b = r
    · subst hbr; simp
    · have hne : eS b ≠ eS r := fun h => hbr (eS.injective h)
      simp [hne, hbr]
  have htr_Kℂ : TrDegLe ℂ Kℂ (2 * k) := trdeg_KC_le_of_core core hcard
  obtain ⟨c_sub, hMπ_det⟩ := steinitz_jacobian_det_ne_zero hk tK D hDt htr_Kℂ
    (fun a => c_col (i_sub a) / c_col j₀) hi_sub
  let M_π : Matrix (Fin (2 * k)) (Fin (2 * k)) Kℂ := Matrix.of fun row col =>
    if hrow : row.val < k + 1 then (D col).toFun (c_col (i_sub ⟨row.val, hrow⟩) / c_col j₀)
    else (D col).toFun (tK (c_sub ⟨row.val - (k + 1), by omega⟩))
  let M_K : Matrix (Fin (2 * k)) (Fin (2 * k)) Kℂ := Matrix.of fun row col =>
    if hrow : row.val < k + 1 then
      (D col).toFun (c_col (i_sub ⟨row.val, hrow⟩)) * c_col j₀ -
        c_col (i_sub ⟨row.val, hrow⟩) * (D col).toFun (c_col j₀)
    else (D col).toFun (tK (c_sub ⟨row.val - (k + 1), by omega⟩))
  let d_row : Fin (2 * k) → Kℂ := fun row => if row.val < k + 1 then c_col j₀ ^ 2 else 1
  have hMK_eq : M_K = Matrix.diagonal d_row * M_π := by
    ext row col
    rw [Matrix.diagonal_mul]
    simp only [M_K, M_π, d_row, Matrix.of_apply]
    by_cases hrow : row.val < k + 1
    · simp only [dif_pos hrow, if_pos hrow, fieldDeriv_div (D col) hc_j₀_ne]
      have hsq : c_col j₀ ^ 2 ≠ 0 := pow_ne_zero 2 hc_j₀_ne
      field_simp [hsq]
    · simp only [dif_neg hrow, if_neg hrow, one_mul]
  have hMK_det_ne : M_K.det ≠ 0 := by
    rw [hMK_eq, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero ?_ hMπ_det
    refine Finset.prod_ne_zero_iff.mpr fun row _ => ?_
    dsimp only [d_row]
    split_ifs
    · exact pow_ne_zero 2 hc_j₀_ne
    · exact one_ne_zero
  obtain ⟨numDet, denDet, hdenDet_ne, hMK_frac⟩ := fracMapC_rep (complexVanishingIdeal W') M_K.det
  have hdenDet_not : denDet ∉ complexVanishingIdeal W' := fun hmem =>
    hdenDet_ne ((fracMapC_eq_zero_iff _ _).mpr hmem)
  have hnumDet_not : numDet ∉ complexVanishingIdeal W' := fun hmem =>
    hMK_det_ne (by rw [hMK_frac, (fracMapC_eq_zero_iff _ _).mpr hmem, zero_div])
  let H_num : MvPolynomial (RealIdx n) ℝ := mvRe numDet ^ 2 + mvIm numDet ^ 2
  let H_den : MvPolynomial (RealIdx n) ℝ := mvRe denDet ^ 2 + mvIm denDet ^ 2
  let H_det : MvPolynomial (RealIdx n) ℝ := H_num * H_den
  have hH_num_not : H_num ∉ P := fun hmem =>
    hnumDet_not ((mem_complexVanishingIdeal_iff W' numDet).mpr (realVanishingIdeal_sum_sq W' hmem))
  have hH_den_not : H_den ∉ P := fun hmem =>
    hdenDet_not ((mem_complexVanishingIdeal_iff W' denDet).mpr (realVanishingIdeal_sum_sq W' hmem))
  have hH_det_not : H_det ∉ P := fun hmem =>
    (hP.mem_or_mem hmem).elim hH_num_not hH_den_not
  refine ⟨H_det, eS, c_sub, hH_det_not, ?_⟩
  intro x hx hdenY_x hB_x hdG_x hHdet_x
  have hHnum_x : MvPolynomial.eval (unpack x) H_num ≠ 0 := by
    intro h0; apply hHdet_x; dsimp only [H_det]; rw [map_mul, h0, zero_mul]
  have hHden_x : MvPolynomial.eval (unpack x) H_den ≠ 0 := by
    intro h0; apply hHdet_x; dsimp only [H_det]; rw [map_mul, h0, mul_zero]
  have hev_num_ne : MvPolynomial.eval (fun r => (unpack x r : ℂ)) numDet ≠ 0 := by
    intro h0; apply hHnum_x; rw [eval_complex_of_real_args] at h0
    have hre0 : MvPolynomial.eval (unpack x) (mvRe numDet) = 0 := by
      have := congrArg Complex.re h0; simpa using this
    have him0 : MvPolynomial.eval (unpack x) (mvIm numDet) = 0 := by
      have := congrArg Complex.im h0; simpa using this
    dsimp only [H_num]; simp [hre0, him0]
  have hev_den_ne : MvPolynomial.eval (fun r => (unpack x r : ℂ)) denDet ≠ 0 := by
    intro h0; apply hHden_x; rw [eval_complex_of_real_args] at h0
    have hre0 : MvPolynomial.eval (unpack x) (mvRe denDet) = 0 := by
      have := congrArg Complex.re h0; simpa using this
    have him0 : MvPolynomial.eval (unpack x) (mvIm denDet) = 0 := by
      have := congrArg Complex.im h0; simpa using this
    dsimp only [H_den]; simp [hre0, him0]
  have hev_MK_det_val : EvalAtC W' x M_K.det
      (MvPolynomial.eval (fun r => (unpack x r : ℂ)) numDet /
        MvPolynomial.eval (fun r => (unpack x r : ℂ)) denDet) :=
    ⟨numDet, denDet, hev_den_ne, hMK_frac, rfl⟩
  have hev_V := evalAtC_topDim_matrix core eS j₀ i_sub c_sub D hD x hx hdenY_x hB_x hdG_x
  have hdet_eq := evalAtC_unique hx hev_V hev_MK_det_val
  intro u t dGdu dφdt v_tan
  rw [show (Matrix.of fun (row col : Fin (2 * k)) =>
      if hrow : row.val < k + 1 then
        v_tan col (i_sub ⟨row.val, hrow⟩, j₀) * x (j₀, j₀) -
          x (i_sub ⟨row.val, hrow⟩, j₀) * v_tan col (j₀, j₀)
      else ((unpack (v_tan col) (eS (c_sub ⟨row.val - (k + 1), by omega⟩)).val : ℝ) : ℂ)).det =
      MvPolynomial.eval (fun r => (unpack x r : ℂ)) numDet /
        MvPolynomial.eval (fun r => (unpack x r : ℂ)) denDet from hdet_eq]
  exact div_ne_zero hev_num_ne hev_den_ne

private lemma core_hBA_van {n k : ℕ} {P : Ideal (MvPolynomial (RealIdx n) ℝ)} [P.IsPrime]
    (core : RealParamCore n k P)
    (hfrac_zero : ∀ q : MvPolynomial (RealIdx n) ℝ, fracToK P q = 0 ↔ q ∈ P)
    (j : RealIdx n) (x : HSpace n) (hx : x ∈ realZeroLocus P)
    (hden : MvPolynomial.eval (unpack x) core.denY ≠ 0) :
    MvPolynomial.eval (fun i : core.S => unpack x i.val) (core.B j) * unpack x j =
      polyEvalAt (core.A j) (fun i : core.S => unpack x i.val)
        (MvPolynomial.eval (unpack x) core.numY / MvPolynomial.eval (unpack x) core.denY) := by
  have hdenY_K : fracToK P core.denY ≠ 0 := fun h0 => core.hdenY_not ((hfrac_zero core.denY).mp h0)
  let rel : MvPolynomial (RealIdx n) ℝ :=
    core.denY ^ (core.A j).natDegree *
      (MvPolynomial.rename Subtype.val (core.B j) * MvPolynomial.X j) -
    homogPoly (core.A j) core.numY core.denY
  have hrel_P : rel ∈ P := by
    rw [← hfrac_zero]
    dsimp only [rel]
    rw [map_sub, map_mul, map_pow, map_mul, homogPoly_fracToK _ _ _ hdenY_K]
    change fracToK P core.denY ^ (core.A j).natDegree *
        (fracToKS P core.S (core.B j) * fracToK P (MvPolynomial.X j)) -
      fracToK P core.denY ^ (core.A j).natDegree *
        Polynomial.aeval (fracToK P core.numY / fracToK P core.denY)
          ((core.A j).map (fracToKS P core.S).toRingHom) = 0
    rw [core.hBA_y j, sub_self]
  have hev0 := hx _ hrel_P
  dsimp only [rel] at hev0
  rw [map_sub, map_mul, map_pow, map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_X,
    homogPoly_eval _ _ _ x hden] at hev0
  exact mul_left_cancel₀ (pow_ne_zero _ hden) (sub_eq_zero.mp hev0)

private lemma core_hH_in_P {n k : ℕ} {P : Ideal (MvPolynomial (RealIdx n) ℝ)} [P.IsPrime]
    (core : RealParamCore n k P)
    (t : core.S → ℝ) (u : ℝ)
    (hBnz : ∀ j : RealIdx n, MvPolynomial.eval t (core.B j) ≠ 0)
    (hG0 : polyEvalAt core.G t u = 0)
    (hD_ne_t : ∀ f ∈ core.gens, MvPolynomial.eval t (core.D_gen f) ≠ 0) :
    unpack.symm (fun j : RealIdx n =>
      if hj : j ∈ core.S then t ⟨j, hj⟩
      else polyEvalAt (core.A j) t u / MvPolynomial.eval t (core.B j)) ∈ realZeroLocus P := by
  intro f hfP
  rw [← core.hgens] at hfP
  refine Submodule.span_induction (hx := hfP) ?_ ?_ ?_ ?_
  · intro g hg
    have hid := congrArg (fun Q => polyEvalAt Q t u) (core.hsubst_id g hg)
    unfold polyEvalAt at hid
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.map_C, Polynomial.eval_C] at hid
    have hG0' : Polynomial.eval u (core.G.map (MvPolynomial.eval t)) = 0 := hG0
    rw [hG0', mul_zero] at hid
    have hsub0 : polyEvalAt (core.substPoly g) t u = 0 :=
      (mul_eq_zero.mp hid).resolve_left (hD_ne_t g hg)
    have hev := core.hsubst_eval g t u hBnz
    rw [hsub0] at hev
    have hBp_ne : (∏ j : RealIdx n, MvPolynomial.eval t (core.B j)) ^ g.totalDegree ≠ 0 :=
      pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j _ => hBnz j)
    rw [unpack.apply_symm_apply]
    exact (mul_eq_zero.mp hev.symm).resolve_left hBp_ne
  · simp
  · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
  · intro c a _ ha; rw [smul_eq_mul, map_mul, ha, mul_zero]

private lemma core_fracToK_zero_iff {n : ℕ} (P : Ideal (MvPolynomial (RealIdx n) ℝ)) [P.IsPrime]
    (q : MvPolynomial (RealIdx n) ℝ) : fracToK P q = 0 ↔ q ∈ P := by
  have hinj := IsFractionRing.injective (MvPolynomial (RealIdx n) ℝ ⧸ P)
    (FractionRing (MvPolynomial (RealIdx n) ℝ ⧸ P))
  constructor
  · intro h0; exact (Ideal.Quotient.eq_zero_iff_mem).mp (hinj (by rw [map_zero]; exact h0))
  · intro hq
    change algebraMap (MvPolynomial (RealIdx n) ℝ ⧸ P)
      (FractionRing (MvPolynomial (RealIdx n) ℝ ⧸ P)) (Ideal.Quotient.mk P q) = 0
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hq, map_zero]

private lemma core_rename_not_mem {n k : ℕ} {P : Ideal (MvPolynomial (RealIdx n) ℝ)} [P.IsPrime]
    (core : RealParamCore n k P) (p : MvPolynomial core.S ℝ) (hp : p ≠ 0) :
    MvPolynomial.rename Subtype.val p ∉ P := by
  intro hmem
  apply hp
  apply algebraicIndependent_iff.mp core.hS_ind p
  have hcomp : ∀ q : MvPolynomial core.S ℝ,
      fracToKS P core.S q = MvPolynomial.aeval (fun a : core.S => fracToK P (MvPolynomial.X a.val)) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [fracToKS]
    | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X q₁ a h₁ =>
      rw [map_mul, map_mul, h₁]; congr 1
      simp only [fracToKS, AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.aeval_X]
  rw [← hcomp]; exact (core_fracToK_zero_iff P _).mpr hmem

private lemma core_prod_not_mem {n : ℕ} {ι : Type*} {P : Ideal (MvPolynomial (RealIdx n) ℝ)} [P.IsPrime]
    (s : Finset ι) (g : ι → MvPolynomial (RealIdx n) ℝ)
    (hg : ∀ a ∈ s, g a ∉ P) : (∏ a ∈ s, g a) ∉ P := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact fun h1 => (inferInstance : P.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hmem
    exact ((inferInstance : P.IsPrime).mem_or_mem hmem).elim (hg a (Finset.mem_insert_self a s))
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private lemma build_smoothChartAlgebra_of_core {n k : ℕ} {W' : Set (HSpace n)}
    (hk : 2 ≤ k)
    [hP : (realVanishingIdeal W').IsPrime] [hPC : (complexVanishingIdeal W').IsPrime]
    (core : RealParamCore n k (realVanishingIdeal W'))
    (j₀ : Fin (n + 1)) (hj₀ : MvPolynomial.X ((j₀, j₀), false) ∉ realVanishingIdeal W')
    (i_sub : Fin (k + 1) → Fin (n + 1))
    (hi_sub : AlgebraicIndependent ℂ (fun a : Fin (k + 1) =>
      fracToKC W' (entryComplexPoly (i_sub a, j₀)) / fracToKC W' (entryComplexPoly (j₀, j₀)))) :
    Nonempty (SmoothChartAlgebra n k (realVanishingIdeal W')) := by
  let P := realVanishingIdeal W'
  have hdenY_K : fracToK P core.denY ≠ 0 := fun h0 =>
    core.hdenY_not ((core_fracToK_zero_iff P core.denY).mp h0)
  let dG_hom : MvPolynomial (RealIdx n) ℝ := homogPoly (Polynomial.derivative core.G) core.numY core.denY
  have hdG_hom_not : dG_hom ∉ P := by
    intro hmem
    have h0 := (core_fracToK_zero_iff P dG_hom).mpr hmem
    rw [homogPoly_fracToK _ _ _ hdenY_K] at h0
    exact mul_ne_zero (pow_ne_zero _ hdenY_K) core.hdG_y h0
  have htop_ex : ∃ H_top : MvPolynomial (RealIdx n) ℝ, H_top ∉ P ∧
      (core.S.card = 2 * k →
        ∃ (eS : Fin (2 * k) ≃ core.S) (c_sub : Fin (k - 1) → Fin (2 * k)),
          ∀ (x : HSpace n), x ∈ realZeroLocus P →
            MvPolynomial.eval (unpack x) core.denY ≠ 0 →
            (∀ j : RealIdx n, MvPolynomial.eval (fun i : core.S => unpack x i.val) (core.B j) ≠ 0) →
            polyEvalDerivU core.G (fun i : core.S => unpack x i.val)
              (MvPolynomial.eval (unpack x) core.numY / MvPolynomial.eval (unpack x) core.denY) ≠ 0 →
            MvPolynomial.eval (unpack x) H_top ≠ 0 →
            let u := MvPolynomial.eval (unpack x) core.numY / MvPolynomial.eval (unpack x) core.denY
            let t : core.S → ℝ := fun i => unpack x i.val
            let dGdu := polyEvalDerivU core.G t u
            let dφdt (r : Fin (2 * k)) : ℝ := -(polyEvalPDeriv (eS r) core.G t u) / dGdu
            let v_tan (r : Fin (2 * k)) : HSpace n := unpack.symm fun j : RealIdx n =>
              if hj : j ∈ core.S then (if (⟨j, hj⟩ : core.S) = eS r then 1 else 0)
              else
                let Bj := MvPolynomial.eval t (core.B j)
                let Aj := polyEvalAt (core.A j) t u
                let dB := MvPolynomial.eval t (MvPolynomial.pderiv (eS r) (core.B j))
                let dA := polyEvalPDeriv (eS r) (core.A j) t u + polyEvalDerivU (core.A j) t u * dφdt r
                (dA * Bj - Aj * dB) / Bj ^ 2
            (Matrix.of fun (row col : Fin (2 * k)) =>
              if hrow : row.val < k + 1 then
                (v_tan col (i_sub ⟨row.val, hrow⟩, j₀) * x (j₀, j₀) -
                  x (i_sub ⟨row.val, hrow⟩, j₀) * v_tan col (j₀, j₀))
              else
                ((unpack (v_tan col) (eS (c_sub ⟨row.val - (k + 1), by omega⟩)).val : ℝ) : ℂ)).det ≠ 0) := by
    by_cases hcard : core.S.card = 2 * k
    · obtain ⟨H_det, eS, c_sub, hHdet_not, hdet_ok⟩ :=
        topDim_data_of_core hk core hcard j₀ hj₀ i_sub hi_sub
      exact ⟨H_det, hHdet_not, fun _ => ⟨eS, c_sub, hdet_ok⟩⟩
    · exact ⟨1, fun h1 => hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one),
        fun h => absurd h hcard⟩
  obtain ⟨H_top, hHtop_not, htop_ok⟩ := htop_ex
  let Bprod_amb : MvPolynomial (RealIdx n) ℝ := ∏ j : RealIdx n, MvPolynomial.rename Subtype.val (core.B j)
  let Dprod_amb : MvPolynomial (RealIdx n) ℝ := ∏ f ∈ core.gens, MvPolynomial.rename Subtype.val (core.D_gen f)
  let H : MvPolynomial (RealIdx n) ℝ :=
    core.denY * MvPolynomial.X ((j₀, j₀), false) * Bprod_amb * Dprod_amb * dG_hom * H_top
  have hmul_not : ∀ a b : MvPolynomial (RealIdx n) ℝ, a ∉ P → b ∉ P → a * b ∉ P :=
    fun _ _ ha hb h => (hP.mem_or_mem h).elim ha hb
  have hH_not : H ∉ P :=
    hmul_not _ _ (hmul_not _ _ (hmul_not _ _ (hmul_not _ _
      (hmul_not _ _ core.hdenY_not hj₀)
      (core_prod_not_mem Finset.univ _ fun j _ => core_rename_not_mem core (core.B j) (core.hB_ne j)))
      (core_prod_not_mem core.gens _ fun f hf => core_rename_not_mem core (core.D_gen f) (core.hD_ne f hf)))
      hdG_hom_not) hHtop_not
  have hH_factors : ∀ x : HSpace n, MvPolynomial.eval (unpack x) H ≠ 0 →
      MvPolynomial.eval (unpack x) core.denY ≠ 0 ∧
      MvPolynomial.eval (unpack x) (MvPolynomial.X ((j₀, j₀), false)) ≠ 0 ∧
      MvPolynomial.eval (unpack x) Bprod_amb ≠ 0 ∧
      MvPolynomial.eval (unpack x) Dprod_amb ≠ 0 ∧
      MvPolynomial.eval (unpack x) dG_hom ≠ 0 ∧
      MvPolynomial.eval (unpack x) H_top ≠ 0 := by
    intro x hxH; simp only [H, map_mul] at hxH
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro h0; apply hxH; simp [h0]
  have hH_B : ∀ (j : RealIdx n) (x : HSpace n), MvPolynomial.eval (unpack x) H ≠ 0 →
      MvPolynomial.eval (fun i : core.S => unpack x i.val) (core.B j) ≠ 0 := by
    intro j x hxH h0
    apply (hH_factors x hxH).2.2.1
    dsimp only [Bprod_amb]; rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [MvPolynomial.eval_rename]; exact h0)
  refine ⟨{
    S := core.S
    hS_card := core.hS_card
    numY := core.numY
    denY := core.denY
    hdenY_not := core.hdenY_not
    G := core.G
    hG_van := fun x hx hden => by
      have hGhom_P : homogPoly core.G core.numY core.denY ∈ P := by
        rw [← core_fracToK_zero_iff P, homogPoly_fracToK _ _ _ hdenY_K, core.hG_y, mul_zero]
      have hev0 := hx _ hGhom_P
      rw [homogPoly_eval _ _ _ x hden] at hev0
      exact (mul_eq_zero.mp hev0).resolve_left (pow_ne_zero _ hden)
    B := core.B
    A := core.A
    hB_not := fun j => core_rename_not_mem core (core.B j) (core.hB_ne j)
    hBA_van := fun j x hx hden => core_hBA_van core (core_fracToK_zero_iff P) j x hx hden
    H := H
    hH_not := hH_not
    hH_denY := fun x hxH => (hH_factors x hxH).1
    hH_B := hH_B
    hH_dG := fun x _ hxH => by
      have hfac := hH_factors x hxH
      have hd := hfac.2.2.2.2.1
      rw [homogPoly_eval _ _ _ x hfac.1] at hd
      exact (mul_ne_zero_iff.mp hd).2
    hH_in_P := fun t u hBnz hG0 hzH => by
      let z : HSpace n := unpack.symm (fun j : RealIdx n =>
        if hj : j ∈ core.S then t ⟨j, hj⟩
        else polyEvalAt (core.A j) t u / MvPolynomial.eval t (core.B j))
      have hDp := (hH_factors z hzH).2.2.2.1
      have hD_ne_t : ∀ f ∈ core.gens, MvPolynomial.eval t (core.D_gen f) ≠ 0 := by
        intro f hf h0
        apply hDp; dsimp only [Dprod_amb]; rw [map_prod]
        refine Finset.prod_eq_zero hf ?_
        rw [MvPolynomial.eval_rename]
        have hfun : (unpack z ∘ Subtype.val) = t := funext fun a => by
          change (unpack (unpack.symm _)) a.val = t a
          rw [unpack.apply_symm_apply]; simp [a.property]
        rw [hfun]; exact h0
      exact core_hH_in_P core t u hBnz hG0 hD_ne_t
    j₀ := j₀
    hH_diag := fun x hxH h0 => by
      have hXdiag := (hH_factors x hxH).2.1
      rw [MvPolynomial.eval_X, unpack_apply_false, h0, Complex.zero_re] at hXdiag
      exact hXdiag rfl
    topDimData := fun hcard => by
      obtain ⟨eS, c_sub, hok⟩ := htop_ok hcard
      refine ⟨eS, i_sub, c_sub, fun x hx hxH => ?_⟩
      have hfac := hH_factors x hxH
      have hdG_x : polyEvalDerivU core.G (fun i : core.S => unpack x i.val)
          (MvPolynomial.eval (unpack x) core.numY / MvPolynomial.eval (unpack x) core.denY) ≠ 0 := by
        have hd := hfac.2.2.2.2.1
        rw [homogPoly_eval _ _ _ x hfac.1] at hd
        exact (mul_ne_zero_iff.mp hd).2
      exact hok x hx hfac.1 (fun j => hH_B j x hxH) hdG_x hfac.2.2.2.2.2
  }⟩

theorem exists_homPrime_or_smoothChartAlgebra {n k : ℕ} {X W' : Set (HSpace n)}
    (hX : ProjAlg n X) (hk : 2 ≤ k) (hWX : W' ⊆ X) (hWne : W'.Nonempty)
    (hW_shadow : ∀ l : Fin (2 * k + 1) → HSpace n →L[ℂ] ℂ,
      ∃ (e : ℕ) (P : (Fin (2 * k + 1) → Fin (e + 1)) → ℂ),
        P ∈ Metric.sphere 0 1 ∧ ∀ x ∈ W', ∑ j, P j * ∏ a, l a x ^ (j a).val = 0)
    [hP : (realVanishingIdeal W').IsPrime] [hPC : (complexVanishingIdeal W').IsPrime] :
    (∃ (Q : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (H : MvPolynomial (RealIdx n) ℝ),
      HomPrimeTrDegLe n k Q ∧ H ∉ realVanishingIdeal W' ∧
      ∀ x ∈ W', MvPolynomial.eval (unpack x) H ≠ 0 → x ∈ projZeroLocus Q) ∨
    Nonempty (SmoothChartAlgebra n k (realVanishingIdeal W')) := by
  obtain ⟨j₀, hj₀⟩ := exists_diag_not_mem hX hWX hWne
  by_cases hcol_ind : ∃ i_sub : Fin (k + 1) → Fin (n + 1),
      AlgebraicIndependent ℂ (fun a : Fin (k + 1) =>
        fracToKC W' (entryComplexPoly (i_sub a, j₀)) / fracToKC W' (entryComplexPoly (j₀, j₀)))
  · right
    obtain ⟨i_sub, hi_sub⟩ := hcol_ind
    obtain ⟨core⟩ := exists_realParamCore hX hWX hW_shadow
    exact build_smoothChartAlgebra_of_core hk core j₀ hj₀ i_sub hi_sub
  · left
    push Not at hcol_ind
    exact caseA_homPrime hX hWX j₀ hj₀ hcol_ind

end
end HodgeH3.DerivDichotomy

/- -------------------------------------------------------------------------
   PART: H3_Mod2b_SmoothGraphAndGoodPoint
   ------------------------------------------------------------------------- -/

namespace HodgeH3.SmoothGraph

open OMA.S_wp_hodge_conjecture HodgeH3.Forms HodgeH3.PolyAlg HodgeH3.AlgChart
  HodgeH3.DerivDichotomy
open Set Filter
open scoped BigOperators Classical Topology

noncomputable section

/- =========================================================================
   SECTION 1: `GoodPoint`, SMOOTH BUMPS, AND EXTEND-BY-ZERO
   ========================================================================= -/

def GoodPoint {n k : ℕ} (hk : 1 ≤ k) (M : Set (HSpace n)) (x₀ : HSpace n) : Prop :=
  ∃ V : Set (HSpace n), IsOpen V ∧ x₀ ∈ V ∧
    ∀ (ω : AmbientForm (HSpace n) (2 * k)), ContDiff ℝ CInf ω →
      ∃ η : AmbientForm (HSpace n) (2 * k - 1),
        ContDiff ℝ CInf η ∧
        (∀ z ∈ M ∩ V, η z = 0) ∧
        (∀ z ∈ M ∩ V, ∀ v : Fin (2 * k) → HSpace n, RankLeK z v →
          extDeriv η z (v ∘ Fin.cast (by omega)) = ω z v)

def sqDist {n : ℕ} (x₀ x : HSpace n) : ℝ :=
  ∑ a : RealIdx n, (unpack x a - unpack x₀ a) ^ 2

lemma sqDist_self {n : ℕ} (x₀ : HSpace n) : sqDist x₀ x₀ = 0 := by
  simp [sqDist]

lemma sqDist_nonneg {n : ℕ} (x₀ x : HSpace n) : 0 ≤ sqDist x₀ x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma contDiff_sqDist {n : ℕ} (x₀ : HSpace n) : ContDiff ℝ CInf (sqDist x₀) := by
  unfold sqDist
  refine ContDiff.sum fun a _ => ?_
  have hcoord : ContDiff ℝ CInf (fun x : HSpace n => unpack x a) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : RealIdx n => ℝ) a).contDiff.comp unpack.contDiff
  exact (hcoord.sub contDiff_const).pow 2

lemma continuous_sqDist {n : ℕ} (x₀ : HSpace n) : Continuous (sqDist x₀) :=
  (contDiff_sqDist x₀).continuous

lemma exists_sqDist_ball_subset {n : ℕ} {U : Set (HSpace n)} {x₀ : HSpace n}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ r : ℝ, 0 < r ∧ {x : HSpace n | sqDist x₀ x < r ^ 2} ⊆ U := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let C := ‖(unpack (n := n)).symm.toContinuousLinearMap‖ + 1
  have hCpos : 0 < C := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  refine ⟨δ / C, div_pos hδ hCpos, fun x hx => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hdiff : x - x₀ = unpack.symm (unpack x - unpack x₀) := by
    rw [map_sub, unpack.symm_apply_apply, unpack.symm_apply_apply]
  rw [hdiff]
  have hnorm_u : ‖unpack x - unpack x₀‖ < δ / C := by
    rw [pi_norm_lt_iff (div_pos hδ hCpos)]
    intro a
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have hsq_le : (unpack x a - unpack x₀ a) ^ 2 ≤ sqDist x₀ x :=
      Finset.single_le_sum (fun b _ => sq_nonneg (unpack x b - unpack x₀ b)) (Finset.mem_univ a)
    have hlt : (unpack x a - unpack x₀ a) ^ 2 < (δ / C) ^ 2 := lt_of_le_of_lt hsq_le hx
    have habs : |unpack x a - unpack x₀ a| < |δ / C| := sq_lt_sq.mp hlt
    rwa [abs_of_pos (div_pos hδ hCpos)] at habs
  calc ‖unpack.symm (unpack x - unpack x₀)‖
      ≤ ‖(unpack (n := n)).symm.toContinuousLinearMap‖ * ‖unpack x - unpack x₀‖ :=
        (unpack (n := n)).symm.toContinuousLinearMap.le_opNorm _
    _ ≤ C * ‖unpack x - unpack x₀‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < C * (δ / C) := mul_lt_mul_of_pos_left hnorm_u hCpos
    _ = δ := mul_div_cancel₀ δ (ne_of_gt hCpos)

def smoothBump {n : ℕ} (x₀ : HSpace n) (r : ℝ) : HSpace n → ℝ :=
  fun x => Real.smoothTransition (2 - 2 * sqDist x₀ x / r ^ 2)

lemma contDiff_smoothBump {n : ℕ} (x₀ : HSpace n) (r : ℝ) :
    ContDiff ℝ CInf (smoothBump x₀ r) := by
  unfold smoothBump
  exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub ((contDiff_const.mul (contDiff_sqDist x₀)).div_const (r ^ 2)))

lemma smoothBump_mem_Icc {n : ℕ} (x₀ : HSpace n) (r : ℝ) (x : HSpace n) :
    0 ≤ smoothBump x₀ r x ∧ smoothBump x₀ r x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma smoothBump_eq_one {n : ℕ} {x₀ x : HSpace n} {r : ℝ} (hr : 0 < r)
    (hx : sqDist x₀ x ≤ r ^ 2 / 2) : smoothBump x₀ r x = 1 := by
  unfold smoothBump
  apply Real.smoothTransition.one_of_one_le
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have h1 : 2 * sqDist x₀ x / r ^ 2 ≤ 1 := by
    rw [div_le_one hr2]; linarith
  linarith

lemma smoothBump_eq_zero {n : ℕ} {x₀ x : HSpace n} {r : ℝ} (hr : 0 < r)
    (hx : r ^ 2 ≤ sqDist x₀ x) : smoothBump x₀ r x = 0 := by
  unfold smoothBump
  apply Real.smoothTransition.zero_of_nonpos
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have h1 : 2 ≤ 2 * sqDist x₀ x / r ^ 2 := by
    rw [le_div_iff₀ hr2]; linarith
  linarith

lemma exists_smoothBump_in_open {n : ℕ} {U : Set (HSpace n)} {x₀ : HSpace n}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ (V : Set (HSpace n)) (χ : HSpace n → ℝ),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      ContDiff ℝ CInf χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ V, χ x = 1) ∧ tsupport χ ⊆ U := by
  obtain ⟨R, hR, hball⟩ := exists_sqDist_ball_subset hU hx₀
  let r := R / 2
  have hr : 0 < r := half_pos hR
  let V : Set (HSpace n) := {x : HSpace n | sqDist x₀ x < r ^ 2 / 2}
  have hV_open : IsOpen V := isOpen_lt (continuous_sqDist x₀) continuous_const
  have hx₀V : x₀ ∈ V := by
    change sqDist x₀ x₀ < r ^ 2 / 2
    rw [sqDist_self]; exact half_pos (sq_pos_of_pos hr)
  have hV_sub : V ⊆ U := fun x hx => hball (by
    have hrR : r ^ 2 / 2 < R ^ 2 := by dsimp only [r]; nlinarith
    exact lt_trans hx hrR)
  have hsupp_sub : tsupport (smoothBump x₀ r) ⊆ U := by
    have hcl : IsClosed {x : HSpace n | sqDist x₀ x ≤ r ^ 2} :=
      isClosed_le (continuous_sqDist x₀) continuous_const
    have hsub1 : Function.support (smoothBump x₀ r) ⊆ {x : HSpace n | sqDist x₀ x ≤ r ^ 2} := by
      intro x hx
      by_contra hgt
      change ¬ sqDist x₀ x ≤ r ^ 2 at hgt
      push Not at hgt
      exact hx (smoothBump_eq_zero hr (le_of_lt hgt))
    have hsub2 : tsupport (smoothBump x₀ r) ⊆ {x : HSpace n | sqDist x₀ x ≤ r ^ 2} :=
      closure_minimal hsub1 hcl
    refine hsub2.trans fun x hx => hball ?_
    have hrR : r ^ 2 < R ^ 2 := by dsimp only [r]; nlinarith
    exact lt_of_le_of_lt hx hrR
  refine ⟨V, smoothBump x₀ r, hV_open, hx₀V, hV_sub, contDiff_smoothBump x₀ r,
    smoothBump_mem_Icc x₀ r, fun x hx => smoothBump_eq_one hr (le_of_lt hx), hsupp_sub⟩

lemma extendByZero_complex_contDiff {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    {U : Set (HSpace n)} (hU : IsOpen U)
    {f : HSpace n → F} (hf : ∀ x ∈ U, ContDiffAt ℝ CInf f x)
    {χ : HSpace n → ℝ} (hχ : ContDiff ℝ CInf χ) (hsupp : tsupport χ ⊆ U) :
    ContDiff ℝ CInf (fun x => if x ∈ U then (χ x : ℂ) • f x else 0) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  by_cases hx₀ : x₀ ∈ U
  · have hev : (fun x => if x ∈ U then (χ x : ℂ) • f x else 0) =ᶠ[𝓝 x₀]
        (fun x => (χ x : ℂ) • f x) := by
      filter_upwards [hU.mem_nhds hx₀] with x hx; simp [hx]
    have hχc : ContDiffAt ℝ CInf (fun x => (χ x : ℂ)) x₀ :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x₀ hχ.contDiffAt
    exact (hχc.smul (hf x₀ hx₀)).congr_of_eventuallyEq hev
  · have hnot : x₀ ∉ tsupport χ := fun h => hx₀ (hsupp h)
    have hopen : IsOpen (tsupport χ)ᶜ := (isClosed_tsupport χ).isOpen_compl
    have hev : (fun x => if x ∈ U then (χ x : ℂ) • f x else 0) =ᶠ[𝓝 x₀] (fun _ => (0 : F)) := by
      filter_upwards [hopen.mem_nhds hnot] with x hx
      have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hχ0]
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma contDiffOn_fderiv_cInf {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} (hU : IsOpen U) (hf : ContDiffOn ℝ CInf f U) :
    ContDiffOn ℝ CInf (fderiv ℝ f) U := by
  refine contDiffOn_infty.mpr fun r => ?_
  have hle : (((r : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) ≤ CInf := WithTop.coe_le_coe.mpr le_top
  have hr : ContDiffOn ℝ ((r : ℕ∞) + 1) f U := by simpa using hf.of_le hle
  exact (hr.fderivWithin hU.uniqueDiffOn (by simp)).congr fun u hu =>
    (fderivWithin_of_isOpen hU hu).symm

private lemma contDiffAt_form_apply {n m : ℕ} {ω : AmbientForm (HSpace n) m}
    {v : HSpace n → Fin m → HSpace n} {z : HSpace n}
    (hω : ContDiffAt ℝ CInf ω z) (hv : ∀ r : Fin m, ContDiffAt ℝ CInf (fun w => v w r) z) :
    ContDiffAt ℝ CInf (fun w => ω w (v w)) z := by
  let bH := Module.finBasis ℝ (HSpace n)
  let Idx := Fin m → Fin (Module.finrank ℝ (HSpace n))
  have hexp : (fun w => ω w (v w)) =
      fun w => ∑ idx : Idx, (∏ r : Fin m, ((bH.repr (v w r) (idx r) : ℝ) : ℂ)) *
        ω w (fun r => bH (idx r)) := by
    funext w
    have hvr : ∀ r : Fin m, v w r = ∑ a : Fin (Module.finrank ℝ (HSpace n)), (bH.repr (v w r) a) • bH a :=
      fun r => (bH.sum_repr (v w r)).symm
    have hml : (ω w) (v w) = (ω w).toMultilinearMap (fun r => ∑ a, (bH.repr (v w r) a) • bH a) := by
      change (ω w).toMultilinearMap (v w) = _
      congr 1; funext r; exact hvr r
    rw [hml, MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [MultilinearMap.map_smul_univ, Complex.real_smul, Complex.ofReal_prod]
    rfl
  rw [hexp]
  refine ContDiffAt.sum fun idx _ => ContDiffAt.mul ?_ ?_
  · have hprod_cd : ∀ s : Finset (Fin m),
        ContDiffAt ℝ CInf (fun w => ∏ r ∈ s, ((bH.repr (v w r) (idx r) : ℝ) : ℂ)) z := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using contDiffAt_const
      | @insert a s ha ih =>
        have heq_ins : (fun w => ∏ r ∈ insert a s, ((bH.repr (v w r) (idx r) : ℝ) : ℂ)) =
            fun w => ((bH.repr (v w a) (idx a) : ℝ) : ℂ) * ∏ r ∈ s, ((bH.repr (v w r) (idx r) : ℝ) : ℂ) :=
          funext fun w => Finset.prod_insert ha
        rw [heq_ins]
        have hcoord : ContDiff ℝ CInf (fun x : HSpace n => ((bH.repr x (idx a) : ℝ) : ℂ)) :=
          Complex.ofRealCLM.contDiff.comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ (HSpace n)) => ℝ) (idx a)).comp
              bH.equivFun.toContinuousLinearEquiv.toContinuousLinearMap).contDiff
        exact (hcoord.contDiffAt.comp z (hv a)).mul ih
    exact hprod_cd Finset.univ
  · let ev : (HSpace n [⋀^Fin m]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun A => A (fun r => bH (idx r))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        (∏ r : Fin m, ‖bH (idx r)‖)
        (fun A => by rw [mul_comm]; exact A.le_opNorm (fun r => bH (idx r)))
    exact ev.contDiff.contDiffAt.comp z hω

/- =========================================================================
   SECTION 2: `ContDiff` & `HasFDerivAt` FOR POLYNOMIALS + 1D IFT
   ========================================================================= -/

lemma contDiff_mvpoly_eval {S : Type*} [Fintype S] (p : MvPolynomial S ℝ) :
    ContDiff ℝ CInf (fun t : S → ℝ => MvPolynomial.eval t p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using contDiff_const
  | add p₁ p₂ h₁ h₂ =>
    have heq : (fun t : S → ℝ => MvPolynomial.eval t (p₁ + p₂)) =
        fun t => MvPolynomial.eval t p₁ + MvPolynomial.eval t p₂ :=
      funext fun t => map_add _ _ _
    rw [heq]; exact h₁.add h₂
  | mul_X p₁ i h₁ =>
    have hX : ContDiff ℝ CInf (fun t : S → ℝ => t i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i).contDiff
    have heq : (fun t : S → ℝ => MvPolynomial.eval t (p₁ * MvPolynomial.X i)) =
        fun t => MvPolynomial.eval t p₁ * t i :=
      funext fun t => by rw [map_mul, MvPolynomial.eval_X]
    rw [heq]; exact h₁.mul hX

lemma hasFDerivAt_mvpoly_eval {S : Type*} [Fintype S] (p : MvPolynomial S ℝ) (t : S → ℝ) :
    HasFDerivAt (fun s : S → ℝ => MvPolynomial.eval s p)
      (∑ i : S, (MvPolynomial.eval t (MvPolynomial.pderiv i p)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i) t := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h0 : (∑ i : S, (MvPolynomial.eval t (MvPolynomial.pderiv i (MvPolynomial.C c))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp
    rw [h0]
    have heq : (fun s : S → ℝ => MvPolynomial.eval s (MvPolynomial.C c)) = fun _ => c :=
      funext fun _ => MvPolynomial.eval_C c
    rw [heq]; exact hasFDerivAt_const c t
  | add p₁ p₂ h₁ h₂ =>
    have hsum : (∑ i : S, (MvPolynomial.eval t (MvPolynomial.pderiv i (p₁ + p₂))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i) =
        (∑ i : S, (MvPolynomial.eval t (MvPolynomial.pderiv i p₁)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i) +
        (∑ i : S, (MvPolynomial.eval t (MvPolynomial.pderiv i p₂)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [map_add, map_add, add_smul]
    have heq : (fun s : S → ℝ => MvPolynomial.eval s (p₁ + p₂)) =
        fun s => MvPolynomial.eval s p₁ + MvPolynomial.eval s p₂ :=
      funext fun s => map_add _ _ _
    rw [hsum, heq]
    exact h₁.add h₂
  | mul_X p₁ a h₁ =>
    have hX : HasFDerivAt (fun s : S → ℝ => s a)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) a) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) a).hasFDerivAt
    have hmul := h₁.mul hX
    have heqL : MvPolynomial.eval t p₁ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) a +
        t a • (∑ i : S, (MvPolynomial.eval t (MvPolynomial.pderiv i p₁)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i) =
        ∑ i : S, (MvPolynomial.eval t (MvPolynomial.pderiv i (p₁ * MvPolynomial.X a))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i := by
      ext v
      simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Finset.mul_sum]
      have hterm : ∀ i : S, MvPolynomial.eval t (MvPolynomial.pderiv i (p₁ * MvPolynomial.X a)) * v i =
          t a * (MvPolynomial.eval t (MvPolynomial.pderiv i p₁) * v i) +
          (if i = a then MvPolynomial.eval t p₁ * v a else 0) := by
        intro i
        rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          MvPolynomial.eval_X, MvPolynomial.pderiv_X]
        by_cases hia : i = a
        · subst hia; simp [Pi.single_eq_same]; ring
        · simp [hia]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq' Finset.univ a]
      simp [add_comm]
    have heq : (fun s : S → ℝ => MvPolynomial.eval s (p₁ * MvPolynomial.X a)) =
        fun s => MvPolynomial.eval s p₁ * s a :=
      funext fun s => by rw [map_mul, MvPolynomial.eval_X]
    rw [heq, ← heqL]
    exact hmul

private lemma poly_eval_map_sum_supp {S : Type*} (Q : Polynomial (MvPolynomial S ℝ))
    (t : S → ℝ) (u : ℝ) :
    polyEvalAt Q t u = ∑ m ∈ Q.support, MvPolynomial.eval t (Q.coeff m) * u ^ m := by
  unfold polyEvalAt
  conv_lhs => rw [Q.as_sum_support]
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => by rw [Polynomial.map_monomial, Polynomial.eval_monomial]

private lemma polyEvalDerivU_sum_supp {S : Type*} (Q : Polynomial (MvPolynomial S ℝ))
    (t : S → ℝ) (u : ℝ) :
    polyEvalDerivU Q t u =
      ∑ m ∈ Q.support, MvPolynomial.eval t (Q.coeff m) * ((m : ℝ) * u ^ (m - 1)) := by
  unfold polyEvalDerivU
  conv_lhs => rw [Q.as_sum_support]
  rw [Polynomial.derivative_sum, Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.derivative_monomial, Polynomial.map_monomial, Polynomial.eval_monomial,
    map_mul, map_natCast]
  ring

lemma contDiff_polyEvalAt {S : Type*} [Fintype S] (Q : Polynomial (MvPolynomial S ℝ)) :
    ContDiff ℝ CInf (fun p : (S → ℝ) × ℝ => polyEvalAt Q p.1 p.2) := by
  have heq : (fun p : (S → ℝ) × ℝ => polyEvalAt Q p.1 p.2) =
      fun p => ∑ m ∈ Q.support, MvPolynomial.eval p.1 (Q.coeff m) * p.2 ^ m :=
    funext fun p => poly_eval_map_sum_supp Q p.1 p.2
  rw [heq]
  refine ContDiff.sum fun m _ => ?_
  exact ((contDiff_mvpoly_eval (Q.coeff m)).comp contDiff_fst).mul (contDiff_snd.pow m)

lemma contDiff_polyEvalDerivU {S : Type*} [Fintype S] (Q : Polynomial (MvPolynomial S ℝ)) :
    ContDiff ℝ CInf (fun p : (S → ℝ) × ℝ => polyEvalDerivU Q p.1 p.2) :=
  contDiff_polyEvalAt (Polynomial.derivative Q)

lemma hasFDerivAt_polyEvalAt {S : Type*} [Fintype S] (Q : Polynomial (MvPolynomial S ℝ))
    (t : S → ℝ) (u : ℝ) :
    HasFDerivAt (fun p : (S → ℝ) × ℝ => polyEvalAt Q p.1 p.2)
      ((∑ i : S, (polyEvalPDeriv i Q t u) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i).comp
            (ContinuousLinearMap.fst ℝ (S → ℝ) ℝ)) +
        (polyEvalDerivU Q t u) • ContinuousLinearMap.snd ℝ (S → ℝ) ℝ) (t, u) := by
  have heq : (fun p : (S → ℝ) × ℝ => polyEvalAt Q p.1 p.2) =
      fun p => ∑ m ∈ Q.support, MvPolynomial.eval p.1 (Q.coeff m) * p.2 ^ m :=
    funext fun p => poly_eval_map_sum_supp Q p.1 p.2
  rw [heq]
  have hterm : ∀ m ∈ Q.support,
      HasFDerivAt (fun p : (S → ℝ) × ℝ => MvPolynomial.eval p.1 (Q.coeff m) * p.2 ^ m)
        ((u ^ m) • ((∑ i : S, (MvPolynomial.eval t (MvPolynomial.pderiv i (Q.coeff m))) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i).comp
            (ContinuousLinearMap.fst ℝ (S → ℝ) ℝ)) +
          (MvPolynomial.eval t (Q.coeff m) * ((m : ℝ) * u ^ (m - 1))) •
            ContinuousLinearMap.snd ℝ (S → ℝ) ℝ) (t, u) := by
    intro m _
    have h1 : HasFDerivAt (fun p : (S → ℝ) × ℝ => MvPolynomial.eval p.1 (Q.coeff m))
        ((∑ i : S, (MvPolynomial.eval t (MvPolynomial.pderiv i (Q.coeff m))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (S → ℝ) ℝ)) (t, u) := by
      change HasFDerivAt ((fun s : S → ℝ => MvPolynomial.eval s (Q.coeff m)) ∘ Prod.fst) _ (t, u)
      exact (hasFDerivAt_mvpoly_eval (Q.coeff m) t).comp (t, u)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := S → ℝ) (F := ℝ))
    have h2 : HasFDerivAt (fun p : (S → ℝ) × ℝ => p.2 ^ m)
        (((m : ℝ) * u ^ (m - 1)) • ContinuousLinearMap.snd ℝ (S → ℝ) ℝ) (t, u) := by
      have hp : HasDerivAt (fun y : ℝ => y ^ m) ((m : ℝ) * u ^ (m - 1)) u := hasDerivAt_pow m u
      have hpf_eq : ContinuousLinearMap.toSpanSingleton ℝ ((m : ℝ) * u ^ (m - 1)) =
          ((m : ℝ) * u ^ (m - 1)) • ContinuousLinearMap.id ℝ ℝ := by
        apply ContinuousLinearMap.ext; intro x
        simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
      have hpf : HasFDerivAt (fun y : ℝ => y ^ m)
          (((m : ℝ) * u ^ (m - 1)) • ContinuousLinearMap.id ℝ ℝ) u := by
        rw [← hpf_eq]; exact hp.hasFDerivAt
      have hcomp := hpf.comp (t, u) (hasFDerivAt_snd (𝕜 := ℝ) (E := S → ℝ) (F := ℝ))
      have hL2 : (((m : ℝ) * u ^ (m - 1)) • ContinuousLinearMap.id ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ (S → ℝ) ℝ) =
          ((m : ℝ) * u ^ (m - 1)) • ContinuousLinearMap.snd ℝ (S → ℝ) ℝ := by
        apply ContinuousLinearMap.ext; intro p; simp
      rw [hL2] at hcomp
      exact hcomp
    have hmul := h1.mul h2
    have hL : MvPolynomial.eval t (Q.coeff m) • (((m : ℝ) * u ^ (m - 1)) • ContinuousLinearMap.snd ℝ (S → ℝ) ℝ) +
        u ^ m • ((∑ i : S, (MvPolynomial.eval t (MvPolynomial.pderiv i (Q.coeff m))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (S → ℝ) ℝ)) =
        u ^ m • ((∑ i : S, (MvPolynomial.eval t (MvPolynomial.pderiv i (Q.coeff m))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (S → ℝ) ℝ)) +
        (MvPolynomial.eval t (Q.coeff m) * ((m : ℝ) * u ^ (m - 1))) •
          ContinuousLinearMap.snd ℝ (S → ℝ) ℝ := by
      rw [smul_smul, add_comm]
    rwa [hL] at hmul
  have hsum := HasFDerivAt.fun_sum hterm
  have hL_eq : (∑ m ∈ Q.support,
        ((u ^ m) • ((∑ i : S, (MvPolynomial.eval t (MvPolynomial.pderiv i (Q.coeff m))) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i).comp
            (ContinuousLinearMap.fst ℝ (S → ℝ) ℝ)) +
          (MvPolynomial.eval t (Q.coeff m) * ((m : ℝ) * u ^ (m - 1))) •
            ContinuousLinearMap.snd ℝ (S → ℝ) ℝ)) =
      (∑ i : S, (polyEvalPDeriv i Q t u) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i).comp
            (ContinuousLinearMap.fst ℝ (S → ℝ) ℝ)) +
        (polyEvalDerivU Q t u) • ContinuousLinearMap.snd ℝ (S → ℝ) ℝ := by
    apply ContinuousLinearMap.ext
    rintro ⟨v, w⟩
    simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, smul_eq_mul, polyEvalPDeriv, polyEvalDerivU_sum_supp,
      Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
  rwa [hL_eq] at hsum

private def iftLinearEquiv {S : Type*} [Fintype S]
    (Q : Polynomial (MvPolynomial S ℝ)) (t : S → ℝ) (u : ℝ)
    (hdU : polyEvalDerivU Q t u ≠ 0) : ((S → ℝ) × ℝ) ≃L[ℝ] ((S → ℝ) × ℝ) :=
  let L_t : (S → ℝ) →L[ℝ] ℝ :=
    ∑ i : S, (polyEvalPDeriv i Q t u) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i
  let dU : ℝ := polyEvalDerivU Q t u
  have hdU' : dU ≠ 0 := hdU
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1, L_t p.1 + dU * p.2)
      invFun := fun q => (q.1, (q.2 - L_t q.1) / dU)
      left_inv := fun ⟨v, w⟩ => by
        ext
        · rfl
        · dsimp only; field_simp [hdU']; ring
      right_inv := fun ⟨v, s⟩ => by
        ext
        · rfl
        · dsimp only; field_simp [hdU']; ring
      map_add' := fun ⟨v₁, w₁⟩ ⟨v₂, w₂⟩ => by
        ext
        · rfl
        · simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      map_smul' := fun c ⟨v, w⟩ => by
        ext
        · rfl
        · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]; ring }

private lemma hasFDerivAt_iftMap {S : Type*} [Fintype S]
    (Q : Polynomial (MvPolynomial S ℝ)) (t : S → ℝ) (u : ℝ)
    (hdU : polyEvalDerivU Q t u ≠ 0) :
    HasFDerivAt (fun p : (S → ℝ) × ℝ => (p.1, polyEvalAt Q p.1 p.2))
      ((iftLinearEquiv Q t u hdU : ((S → ℝ) × ℝ) ≃L[ℝ] ((S → ℝ) × ℝ)) :
        ((S → ℝ) × ℝ) →L[ℝ] ((S → ℝ) × ℝ)) (t, u) := by
  have hprod := (hasFDerivAt_fst (𝕜 := ℝ) (E := S → ℝ) (F := ℝ)).prodMk (hasFDerivAt_polyEvalAt Q t u)
  have hL : (ContinuousLinearMap.fst ℝ (S → ℝ) ℝ).prod
      ((∑ i : S, (polyEvalPDeriv i Q t u) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i).comp
            (ContinuousLinearMap.fst ℝ (S → ℝ) ℝ)) +
        (polyEvalDerivU Q t u) • ContinuousLinearMap.snd ℝ (S → ℝ) ℝ) =
      (iftLinearEquiv Q t u hdU : ((S → ℝ) × ℝ) →L[ℝ] ((S → ℝ) × ℝ)) := by
    apply ContinuousLinearMap.ext
    rintro ⟨v, w⟩
    apply Prod.ext
    · rfl
    · simp only [ContinuousLinearMap.prod_apply, add_apply, sum_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, smul_eq_mul]
      change _ = (∑ i : S, polyEvalPDeriv i Q t u • ContinuousLinearMap.proj i) v +
        polyEvalDerivU Q t u * w
      simp [sum_apply, smul_apply, smul_eq_mul]
  rwa [hL] at hprod

/- 1-variable smooth Implicit Function Theorem for `polyEvalAt Q t u = 0`. -/
lemma implicit_function_poly {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Polynomial (MvPolynomial S ℝ)) (t₀ : S → ℝ) (u₀ : ℝ)
    (hQ0 : polyEvalAt Q t₀ u₀ = 0) (hdU : polyEvalDerivU Q t₀ u₀ ≠ 0) :
    ∃ (U_t : Set (S → ℝ)) (ε : ℝ) (φ : (S → ℝ) → ℝ),
      IsOpen U_t ∧ t₀ ∈ U_t ∧ 0 < ε ∧
      φ t₀ = u₀ ∧ ContDiffOn ℝ CInf φ U_t ∧
      (∀ t ∈ U_t, polyEvalAt Q t (φ t) = 0) ∧
      (∀ t ∈ U_t, ∀ u : ℝ, |u - u₀| < ε → polyEvalAt Q t u = 0 → u = φ t) ∧
      (∀ t ∈ U_t, polyEvalDerivU Q t (φ t) ≠ 0 → ∀ i : S,
        fderiv ℝ φ t (Pi.single i 1) = -polyEvalPDeriv i Q t (φ t) / polyEvalDerivU Q t (φ t)) := by
  let F : (S → ℝ) × ℝ → (S → ℝ) × ℝ := fun p => (p.1, polyEvalAt Q p.1 p.2)
  have hF_cd_all : ContDiff ℝ CInf F := contDiff_fst.prodMk (contDiff_polyEvalAt Q)
  have hF_cd : ContDiffAt ℝ CInf F (t₀, u₀) := hF_cd_all.contDiffAt
  have hF_fd := hasFDerivAt_iftMap Q t₀ u₀ hdU
  let eF := hF_cd.toOpenPartialHomeomorph F hF_fd cInf_ne_zero
  let φ : (S → ℝ) → ℝ := fun t => (eF.symm (t, 0)).2
  have hFt₀ : F (t₀, u₀) = (t₀, 0) := Prod.ext rfl hQ0
  have hsrc : (t₀, u₀) ∈ eF.source := hF_cd.mem_toOpenPartialHomeomorph_source hF_fd cInf_ne_zero
  have htgt : (t₀, 0) ∈ eF.target := by
    rw [← hFt₀]; exact hF_cd.image_mem_toOpenPartialHomeomorph_target hF_fd cInf_ne_zero
  have hφ_t₀ : φ t₀ = u₀ := by
    dsimp only [φ]
    rw [← hFt₀]
    change (eF.symm (eF (t₀, u₀))).2 = u₀
    rw [eF.left_inv hsrc]
  obtain ⟨U₁, V₁, hU₁_open, hV₁_open, ht₀U₁, hu₀V₁, hprod_sub⟩ :=
    isOpen_prod_iff.mp eF.open_source t₀ u₀ hsrc
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp hV₁_open u₀ hu₀V₁
  let U₂ : Set (S → ℝ) := {t : S → ℝ | (t, (0 : ℝ)) ∈ eF.target}
  have hU₂_open : IsOpen U₂ := eF.open_target.preimage (continuous_id.prodMk continuous_const)
  have ht₀U₂ : t₀ ∈ U₂ := htgt
  have hφ_cont_U₂ : ContinuousOn φ U₂ :=
    continuous_snd.comp_continuousOn
      (eF.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const) fun t ht => ht)
  have hdU_cont : ContinuousOn (fun t : S → ℝ => polyEvalDerivU Q t (φ t)) U₂ :=
    (contDiff_polyEvalDerivU Q).continuous.comp_continuousOn (continuousOn_id.prodMk hφ_cont_U₂)
  let U₃ : Set (S → ℝ) := U₂ ∩ {t : S → ℝ | polyEvalDerivU Q t (φ t) ≠ 0}
  have hU₃_open : IsOpen U₃ := hdU_cont.isOpen_inter_preimage hU₂_open isOpen_ne
  have ht₀U₃ : t₀ ∈ U₃ := ⟨ht₀U₂, by change polyEvalDerivU Q t₀ (φ t₀) ≠ 0; rwa [hφ_t₀]⟩
  let U_t : Set (S → ℝ) := U₁ ∩ U₃
  have hUt_open : IsOpen U_t := hU₁_open.inter hU₃_open
  have ht₀Ut : t₀ ∈ U_t := ⟨ht₀U₁, ht₀U₃⟩
  have hφ_zero : ∀ t ∈ U_t, polyEvalAt Q t (φ t) = 0 := by
    intro t ht
    have hrinv := eF.right_inv ht.2.1
    have hfst : (eF.symm (t, 0)).1 = t := congrArg Prod.fst hrinv
    have hsnd : polyEvalAt Q (eF.symm (t, 0)).1 (eF.symm (t, 0)).2 = 0 := congrArg Prod.snd hrinv
    rwa [hfst] at hsnd
  have hφ_cd : ContDiffOn ℝ CInf φ U_t := by
    intro t ht
    have hrinv := eF.right_inv ht.2.1
    have hfst : (eF.symm (t, 0)).1 = t := congrArg Prod.fst hrinv
    have hsymm_eq : eF.symm (t, 0) = (t, φ t) := Prod.ext hfst rfl
    have hsymm_cd : ContDiffAt ℝ CInf eF.symm (t, 0) := by
      have hfd_t := hasFDerivAt_iftMap Q t (φ t) ht.2.2
      rw [← hsymm_eq] at hfd_t
      exact eF.contDiffAt_symm ht.2.1 hfd_t hF_cd_all.contDiffAt
    have hpair : ContDiffAt ℝ CInf (fun s : S → ℝ => (s, (0 : ℝ))) t :=
      contDiffAt_id.prodMk contDiffAt_const
    exact (contDiffAt_snd.comp t (hsymm_cd.comp t hpair)).contDiffWithinAt
  have hφ_uniq : ∀ t ∈ U_t, ∀ u : ℝ, |u - u₀| < ε → polyEvalAt Q t u = 0 → u = φ t := by
    intro t ht u hu hQu
    have hmem_V₁ : u ∈ V₁ := hball_sub (by rwa [Metric.mem_ball, Real.dist_eq])
    have hmem_src : (t, u) ∈ eF.source := hprod_sub ⟨ht.1, hmem_V₁⟩
    have hFtu : eF (t, u) = (t, 0) := Prod.ext rfl hQu
    have hinv := eF.left_inv hmem_src
    rw [hFtu] at hinv
    exact (congrArg Prod.snd hinv).symm
  have hφ_deriv : ∀ t ∈ U_t, polyEvalDerivU Q t (φ t) ≠ 0 → ∀ i : S,
      fderiv ℝ φ t (Pi.single i 1) = -polyEvalPDeriv i Q t (φ t) / polyEvalDerivU Q t (φ t) := by
    intro t ht hdUt i
    have hφ_diff : DifferentiableAt ℝ φ t :=
      (hφ_cd.contDiffAt (hUt_open.mem_nhds ht)).differentiableAt cInf_ne_zero
    have hcomp_fd := (hasFDerivAt_polyEvalAt Q t (φ t)).comp t
      ((hasFDerivAt_id t).prodMk hφ_diff.hasFDerivAt)
    have hzero_ev : (fun s : S → ℝ => polyEvalAt Q s (φ s)) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [hUt_open.mem_nhds ht] with s hs
      exact hφ_zero s hs
    have hfd0 : HasFDerivAt (fun s : S → ℝ => polyEvalAt Q s (φ s)) (0 : (S → ℝ) →L[ℝ] ℝ) t :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) t).congr_of_eventuallyEq hzero_ev
    have heq0 := hcomp_fd.unique hfd0
    have happ := congrArg (fun M : (S → ℝ) →L[ℝ] ℝ => M (Pi.single i 1)) heq0
    simp only [ContinuousLinearMap.comp_apply, add_apply, sum_apply, smul_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
      zero_apply, smul_eq_mul] at happ
    have hsum_single : ∑ j : S, polyEvalPDeriv j Q t (φ t) * Pi.single (M := fun _ : S => ℝ) i 1 j =
        polyEvalPDeriv i Q t (φ t) := by
      rw [Finset.sum_eq_single i]
      · simp [Pi.single_eq_same]
      · intro j _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum_single] at happ
    have hlin : polyEvalDerivU Q t (φ t) * fderiv ℝ φ t (Pi.single i 1) =
        -polyEvalPDeriv i Q t (φ t) := by linarith
    exact eq_div_of_mul_eq hdUt (by rw [mul_comm]; exact hlin)
  exact ⟨U_t, ε, φ, hUt_open, ht₀Ut, hε_pos, hφ_t₀, hφ_cd, hφ_zero, hφ_uniq, hφ_deriv⟩

/- =========================================================================
   SECTION 3: COORDINATE SPLIT & TANGENT-MATRIX IDENTITY ON `X`
   ========================================================================= -/

def splitEquiv {n : ℕ} (S : Finset (RealIdx n)) :
    HSpace n ≃L[ℝ] (S → ℝ) × ({a : RealIdx n // a ∉ S} → ℝ) :=
  unpack.trans
    (LinearEquiv.toContinuousLinearEquiv
      { toFun := fun v => (fun i => v i.val, fun j => v j.val)
        invFun := fun p a => if ha : a ∈ S then p.1 ⟨a, ha⟩ else p.2 ⟨a, ha⟩
        left_inv := fun v => by funext a; by_cases ha : a ∈ S <;> simp [ha]
        right_inv := fun ⟨v₁, v₂⟩ => by
          ext i
          · simp [i.property]
          · simp [i.property]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })

lemma unpack_splitEquiv_symm {n : ℕ} (S : Finset (RealIdx n))
    (t : S → ℝ) (y : {a : RealIdx n // a ∉ S} → ℝ) (a : RealIdx n) :
    unpack ((splitEquiv S).symm (t, y)) a = if ha : a ∈ S then t ⟨a, ha⟩ else y ⟨a, ha⟩ := by
  simp [splitEquiv]

lemma projPt_idempotent {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    mulRightMat (projPt z) (projPt z) = projPt z := by
  funext ⟨i, j⟩
  unfold mulRightMat projPt
  have hden := sum_mul_star_ne_zero hz
  have hsum : ∑ a : Fin (n + 1),
      (z i * star (z a) / ∑ b, z b * star (z b)) * (z a * star (z j) / ∑ b, z b * star (z b)) =
      (z i * star (z j) * ∑ a, z a * star (z a)) / (∑ b, z b * star (z b)) ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp [hden]
  rw [hsum]
  field_simp [hden]

lemma projPt_minor_zero {n : ℕ} (z : Fin (n + 1) → ℂ) (i a b j : Fin (n + 1)) :
    projPt z (i, a) * projPt z (b, j) = projPt z (i, j) * projPt z (b, a) := by
  unfold projPt
  ring

lemma tangent_mulRight_formula {n : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {X : Set (HSpace n)} (hX : ProjAlg n X)
    {γ : B → HSpace n} {U : Set B} (hU : IsOpen U) {t : B} (ht : t ∈ U)
    (hγ_X : ∀ s ∈ U, γ s ∈ X) (hγ_diff : DifferentiableAt ℝ γ t) (h : B)
    (i j₀ : Fin (n + 1)) :
    let x := γ t
    let v := fderiv ℝ γ t h
    mulRightMat x v (i, j₀) * x (j₀, j₀) - x (i, j₀) * mulRightMat x v (j₀, j₀) =
      v (i, j₀) * x (j₀, j₀) - x (i, j₀) * v (j₀, j₀) := by
  intro x v
  obtain ⟨S, _, desc⟩ := hX
  have hid_ev : (fun s : B => mulRightMat (γ s) (γ s)) =ᶠ[𝓝 t] γ := by
    filter_upwards [hU.mem_nhds ht] with s hs
    obtain ⟨z, hz, hzs, _⟩ := (desc (γ s)).mp (hγ_X s hs)
    rw [← hzs]; exact projPt_idempotent hz
  have hcoord_diff : ∀ p : Coord n,
      HasFDerivAt (fun s : B => γ s p)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord n => ℂ) p).comp (fderiv ℝ γ t)) t :=
    fun p => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord n => ℂ) p).hasFDerivAt.comp t
      hγ_diff.hasFDerivAt
  have hprod_eq : ∀ p : Coord n,
      v p = mulRightMat x v p + mulRightMat v x p := by
    intro p
    have hsum_fd : HasFDerivAt (fun s : B => mulRightMat (γ s) (γ s) p)
        (∑ a : Fin (n + 1),
          (x (p.1, a) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord n => ℂ) (a, p.2)).comp
              (fderiv ℝ γ t)) +
           x (a, p.2) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord n => ℂ) (p.1, a)).comp
              (fderiv ℝ γ t)))) t := by
      unfold mulRightMat
      refine HasFDerivAt.fun_sum fun a _ => ?_
      exact (hcoord_diff (p.1, a)).mul (hcoord_diff (a, p.2))
    have h1 := (hcoord_diff p).congr_of_eventuallyEq (hid_ev.mono fun s hs => congrFun hs p)
    have heqL := h1.unique hsum_fd
    have happ := congrArg (fun M : B →L[ℝ] ℂ => M h) heqL
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      sum_apply, add_apply, smul_apply, smul_eq_mul] at happ
    change (fderiv ℝ γ t) h p = _
    rw [happ]
    unfold mulRightMat
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  obtain ⟨z, _, hxz, _⟩ := (desc x).mp (hγ_X t ht)
  have hkill : mulRightMat v x (i, j₀) * x (j₀, j₀) - x (i, j₀) * mulRightMat v x (j₀, j₀) = 0 := by
    unfold mulRightMat
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hmin : x (i, a) * x (j₀, j₀) = x (i, j₀) * x (j₀, a) := by
      rw [← hxz]; exact projPt_minor_zero z i a j₀ j₀
    linear_combination v (a, j₀) * hmin
  rw [hprod_eq (i, j₀), hprod_eq (j₀, j₀)]
  linear_combination -hkill

/- =========================================================================
   SECTION 4: ALTERNATING-FORM KILLING LEMMAS & CHART GOOD-POINT THEOREMS
   ========================================================================= -/

private lemma alt_comp_linear_eq_zero_of_dim_lt {E B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {m : ℕ} (hdim : Module.finrank ℝ B < m)
    (A : E [⋀^Fin m]→L[ℝ] ℂ) (T : B →ₗ[ℝ] E) (b : Fin m → B) :
    A (fun r => T (b r)) = 0 := by
  have hnot_li : ¬ LinearIndependent ℝ b := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨c, hc_sum, r₀, hr₀⟩ := hnot_li
  have hb_eq : b r₀ = ∑ r ∈ Finset.univ.erase r₀, (-(c r / c r₀)) • b r := by
    have hsplit : c r₀ • b r₀ + ∑ r ∈ Finset.univ.erase r₀, c r • b r = 0 := by
      rwa [Finset.add_sum_erase Finset.univ (fun r => c r • b r) (Finset.mem_univ r₀)]
    have h1 : c r₀ • b r₀ = -(∑ r ∈ Finset.univ.erase r₀, c r • b r) :=
      eq_neg_of_add_eq_zero_left hsplit
    have h2 := congrArg ((c r₀)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hr₀, one_smul, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul, ← neg_smul]; congr 1; ring
  have hupd : (fun r => T (b r)) = Function.update (fun r => T (b r)) r₀ (T (b r₀)) :=
    (Function.update_eq_self r₀ _).symm
  change A.toAlternatingMap (fun r => T (b r)) = 0
  rw [hupd, hb_eq, map_sum, A.toAlternatingMap.map_update_sum]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
  rw [map_smul, A.toAlternatingMap.map_update_smul]
  have hzero : A.toAlternatingMap (Function.update (fun j => T (b j)) r₀ (T (b r))) = 0 :=
    A.toAlternatingMap.map_eq_zero_of_eq _ (i := r) (j := r₀)
      (by simp [hne]) hne
  rw [hzero, smul_zero]

private lemma alt_comp_linear_eq_zero_of_basis_eq_zero {E B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {m : ℕ} (basis : Module.Basis (Fin m) ℝ B)
    (A : E [⋀^Fin m]→L[ℝ] ℂ) (T : B →ₗ[ℝ] E)
    (hbasis0 : A (fun r => T (basis r)) = 0) (b : Fin m → B) :
    A (fun r => T (b r)) = 0 := by
  let A_B : B [⋀^Fin m]→ₗ[ℝ] ℂ := A.toAlternatingMap.compLinearMap T
  have hb_exp : b = fun r => ∑ a : Fin m, (basis.repr (b r) a) • basis a :=
    funext fun r => (basis.sum_repr (b r)).symm
  change A_B.toMultilinearMap b = 0
  rw [hb_exp, MultilinearMap.map_sum_finset]
  refine Finset.sum_eq_zero fun idx _ => ?_
  rw [MultilinearMap.map_smul_univ]
  have hzero : A_B (fun r => basis (idx r)) = 0 := by
    by_cases hinj : Function.Injective idx
    · let σ : Equiv.Perm (Fin m) := Equiv.ofBijective idx ((Finite.injective_iff_bijective).mp hinj)
      have hcomp : (fun r => basis (idx r)) = basis ∘ σ := rfl
      rw [hcomp, AlternatingMap.map_perm A_B basis σ]
      have h1 : A_B basis = 0 := hbasis0
      rw [h1, smul_zero]
    · rw [Function.Injective] at hinj
      push Not at hinj
      obtain ⟨r₁, r₂, heq, hne⟩ := hinj
      exact A_B.map_eq_zero_of_eq _ (i := r₁) (j := r₂) (by simp [heq]) hne
  change (∏ r : Fin m, basis.repr (b r) (idx r)) • A_B (fun r => basis (idx r)) = 0
  rw [hzero, smul_zero]

private lemma fderiv_graph_basis {n k : ℕ} {P : Ideal (MvPolynomial (RealIdx n) ℝ)}
    (chart : SmoothChartAlgebra n k P)
    {U₀ : Set (chart.S → ℝ)} (hU₀_open : IsOpen U₀)
    {φ : (chart.S → ℝ) → ℝ} (hφ_cd : ContDiffOn ℝ CInf φ U₀)
    (hB_nz : ∀ t ∈ U₀, ∀ j : RealIdx n, MvPolynomial.eval t (chart.B j) ≠ 0)
    (hφ_deriv : ∀ t ∈ U₀, ∀ i : chart.S,
      fderiv ℝ φ t (Pi.single i 1) = -polyEvalPDeriv i chart.G t (φ t) / polyEvalDerivU chart.G t (φ t))
    (t : chart.S → ℝ) (ht : t ∈ U₀) (i₀ : chart.S) :
    let Φ : (chart.S → ℝ) → ({a : RealIdx n // a ∉ chart.S} → ℝ) := fun s j =>
      polyEvalAt (chart.A j.val) s (φ s) / MvPolynomial.eval s (chart.B j.val)
    let graph : (chart.S → ℝ) → HSpace n := fun s => (splitEquiv chart.S).symm (s, Φ s)
    fderiv ℝ graph t (Pi.single i₀ 1) =
      unpack.symm fun j : RealIdx n =>
        if hj : j ∈ chart.S then (if (⟨j, hj⟩ : chart.S) = i₀ then 1 else 0)
        else
          let Bj := MvPolynomial.eval t (chart.B j)
          let Aj := polyEvalAt (chart.A j) t (φ t)
          let dB := MvPolynomial.eval t (MvPolynomial.pderiv i₀ (chart.B j))
          let dφ := -(polyEvalPDeriv i₀ chart.G t (φ t)) / polyEvalDerivU chart.G t (φ t)
          let dA := polyEvalPDeriv i₀ (chart.A j) t (φ t) + polyEvalDerivU (chart.A j) t (φ t) * dφ
          (dA * Bj - Aj * dB) / Bj ^ 2 := by
  intro Φ graph
  have hφ_diff : DifferentiableAt ℝ φ t :=
    (hφ_cd.contDiffAt (hU₀_open.mem_nhds ht)).differentiableAt cInf_ne_zero
  have hΦ_cd : ContDiffOn ℝ CInf Φ U₀ := by
    rw [contDiffOn_pi]
    intro j
    have hnum : ContDiffOn ℝ CInf (fun s : chart.S → ℝ => polyEvalAt (chart.A j.val) s (φ s)) U₀ :=
      (contDiff_polyEvalAt (chart.A j.val)).comp_contDiffOn (contDiffOn_id.prodMk hφ_cd)
    have hden : ContDiffOn ℝ CInf (fun s : chart.S → ℝ => MvPolynomial.eval s (chart.B j.val)) U₀ :=
      (contDiff_mvpoly_eval (chart.B j.val)).contDiffOn
    exact hnum.div hden fun s hs => hB_nz s hs j.val
  have hΦ_diff : DifferentiableAt ℝ Φ t :=
    (hΦ_cd.contDiffAt (hU₀_open.mem_nhds ht)).differentiableAt cInf_ne_zero
  have hgraph_fd : HasFDerivAt graph ((splitEquiv chart.S).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ (chart.S → ℝ)).prod (fderiv ℝ Φ t))) t :=
    (splitEquiv chart.S).symm.hasFDerivAt.comp t ((hasFDerivAt_id t).prodMk hΦ_diff.hasFDerivAt)
  rw [hgraph_fd.fderiv]
  apply unpack.injective
  funext j
  change unpack ((splitEquiv chart.S).symm (Pi.single i₀ 1, fderiv ℝ Φ t (Pi.single i₀ 1))) j = _
  rw [unpack_splitEquiv_symm, unpack.apply_symm_apply]
  by_cases hj : j ∈ chart.S
  · simp only [dif_pos hj]
    by_cases heq : (⟨j, hj⟩ : chart.S) = i₀
    · rw [heq, if_pos rfl, Pi.single_eq_same]
    · rw [if_neg heq, Pi.single_eq_of_ne heq]
  · simp only [dif_neg hj]
    have hproj : HasFDerivAt (fun s : chart.S → ℝ => Φ s ⟨j, hj⟩)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {a : RealIdx n // a ∉ chart.S} => ℝ) ⟨j, hj⟩).comp
          (fderiv ℝ Φ t)) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {a : RealIdx n // a ∉ chart.S} => ℝ) ⟨j, hj⟩).hasFDerivAt.comp
        t hΦ_diff.hasFDerivAt
    have hA_fd : HasFDerivAt (fun s : chart.S → ℝ => polyEvalAt (chart.A j) s (φ s))
        (((∑ i : chart.S, (polyEvalPDeriv i (chart.A j) t (φ t)) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : chart.S => ℝ) i).comp
              (ContinuousLinearMap.fst ℝ (chart.S → ℝ) ℝ)) +
          (polyEvalDerivU (chart.A j) t (φ t)) • ContinuousLinearMap.snd ℝ (chart.S → ℝ) ℝ).comp
          ((ContinuousLinearMap.id ℝ (chart.S → ℝ)).prod (fderiv ℝ φ t))) t := by
      change HasFDerivAt ((fun p : (chart.S → ℝ) × ℝ => polyEvalAt (chart.A j) p.1 p.2) ∘
        fun s => (s, φ s)) _ t
      exact (hasFDerivAt_polyEvalAt (chart.A j) t (φ t)).comp t
        ((hasFDerivAt_id t).prodMk hφ_diff.hasFDerivAt)
    have hB_fd := hasFDerivAt_mvpoly_eval (chart.B j) t
    have hB_inv_fd : HasFDerivAt (fun s : chart.S → ℝ => (MvPolynomial.eval s (chart.B j))⁻¹)
        ((-(MvPolynomial.eval t (chart.B j) ^ 2)⁻¹) •
          (∑ i : chart.S, (MvPolynomial.eval t (MvPolynomial.pderiv i (chart.B j))) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : chart.S => ℝ) i)) t := by
      have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(MvPolynomial.eval t (chart.B j) ^ 2)⁻¹)
          (MvPolynomial.eval t (chart.B j)) := hasDerivAt_inv (hB_nz t ht j)
      have hinv_eq : ContinuousLinearMap.toSpanSingleton ℝ (-(MvPolynomial.eval t (chart.B j) ^ 2)⁻¹) =
          (-(MvPolynomial.eval t (chart.B j) ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℝ := by
        apply ContinuousLinearMap.ext; intro x
        simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
      have hinv_f : HasFDerivAt (fun y : ℝ => y⁻¹)
          ((-(MvPolynomial.eval t (chart.B j) ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℝ)
          (MvPolynomial.eval t (chart.B j)) := by
        rw [← hinv_eq]; exact hinv.hasFDerivAt
      have hcomp := hinv_f.comp t hB_fd
      have hL : ((-(MvPolynomial.eval t (chart.B j) ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℝ).comp
          (∑ i : chart.S, (MvPolynomial.eval t (MvPolynomial.pderiv i (chart.B j))) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : chart.S => ℝ) i) =
          (-(MvPolynomial.eval t (chart.B j) ^ 2)⁻¹) •
            (∑ i : chart.S, (MvPolynomial.eval t (MvPolynomial.pderiv i (chart.B j))) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : chart.S => ℝ) i) := by
        apply ContinuousLinearMap.ext; intro p; simp
      rw [hL] at hcomp
      exact hcomp
    have hdiv_fd0 := hA_fd.mul hB_inv_fd
    have heq_div : (fun s : chart.S → ℝ => Φ s ⟨j, hj⟩) =
        (fun s => polyEvalAt (chart.A j) s (φ s)) * (fun s => (MvPolynomial.eval s (chart.B j))⁻¹) :=
      funext fun s => div_eq_mul_inv _ _
    rw [← heq_div] at hdiv_fd0
    have heq_fd := hproj.unique hdiv_fd0
    have happ := congrArg (fun M : (chart.S → ℝ) →L[ℝ] ℝ => M (Pi.single i₀ 1)) heq_fd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      smul_apply, add_apply, sum_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul] at happ
    have hsum1 : ∑ i : chart.S, polyEvalPDeriv i (chart.A j) t (φ t) *
        Pi.single (M := fun _ : chart.S => ℝ) i₀ 1 i = polyEvalPDeriv i₀ (chart.A j) t (φ t) := by
      rw [Finset.sum_eq_single i₀]
      · simp [Pi.single_eq_same]
      · intro i _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum2 : ∑ i : chart.S, MvPolynomial.eval t (MvPolynomial.pderiv i (chart.B j)) *
        Pi.single (M := fun _ : chart.S => ℝ) i₀ 1 i =
        MvPolynomial.eval t (MvPolynomial.pderiv i₀ (chart.B j)) := by
      rw [Finset.sum_eq_single i₀]
      · simp [Pi.single_eq_same]
      · intro i _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1, hsum2, hφ_deriv t ht i₀] at happ
    rw [happ]
    have hBne : MvPolynomial.eval t (chart.B j) ≠ 0 := hB_nz t ht j
    field_simp [hBne]
    ring

private def castAltForm {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (A : HSpace n [⋀^Fin m₂]→L[ℝ] ℂ) : HSpace n [⋀^Fin m₁]→L[ℝ] ℂ :=
  { toContinuousMultilinearMap := A.toContinuousMultilinearMap.domDomCongr (finCongr h.symm)
    map_eq_zero_of_eq' := fun v i j hv hij =>
      A.map_eq_zero_of_eq (v ∘ finCongr h.symm)
        (i := finCongr h i) (j := finCongr h j)
        (by simpa [Function.comp] using hv)
        (fun heq => hij ((finCongr h).injective heq)) }

private lemma contDiff_castAltForm {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    {ω : AmbientForm (HSpace n) m₂} (hω : ContDiff ℝ CInf ω) :
    ContDiff ℝ CInf (fun z => castAltForm h (ω z)) := by
  let Lc : (HSpace n [⋀^Fin m₂]→L[ℝ] ℂ) →L[ℝ] (HSpace n [⋀^Fin m₁]→L[ℝ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := castAltForm h
        map_add' := fun _ _ => by ext v; rfl
        map_smul' := fun _ _ => by ext v; rfl }
      1
      (fun A => by
        rw [one_mul, ContinuousAlternatingMap.opNorm_le_iff (norm_nonneg A)]
        intro v
        have h1 := A.le_opNorm (v ∘ finCongr h.symm)
        have hprod : ∏ i : Fin m₂, ‖(v ∘ finCongr h.symm) i‖ = ∏ i : Fin m₁, ‖v i‖ :=
          Equiv.prod_comp (finCongr h.symm) (fun i => ‖v i‖)
        change ‖A (v ∘ finCongr h.symm)‖ ≤ ‖A‖ * ∏ i : Fin m₁, ‖v i‖
        rwa [← hprod])
  exact Lc.contDiff.comp hω

private lemma goodPoint_lowDim {n k : ℕ} (hk : 2 ≤ k) {P : Ideal (MvPolynomial (RealIdx n) ℝ)}
    {S : Finset (RealIdx n)} (hS_lt : S.card < 2 * k)
    {U₀ : Set (S → ℝ)} (hU₀_open : IsOpen U₀)
    {Φ : (S → ℝ) → ({a : RealIdx n // a ∉ S} → ℝ)} (hΦ_cd : ContDiffOn ℝ CInf Φ U₀)
    {W_open : Set (HSpace n)} (hW_open : IsOpen W_open) {x₀ : HSpace n} (hx₀W : x₀ ∈ W_open)
    (hW_U₀ : ∀ z ∈ W_open, (splitEquiv S z).1 ∈ U₀)
    (hW_graph : ∀ z ∈ realZeroLocus P ∩ W_open, (splitEquiv S z).2 = Φ (splitEquiv S z).1) :
    GoodPoint (by omega : 1 ≤ k) (realZeroLocus P) x₀ := by
  let e := splitEquiv S
  have hlt : Module.finrank ℝ (S → ℝ) < 2 * k := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]; exact hS_lt
  obtain ⟨V, χ, hV_open, hx₀V, hV_sub, hχ_cd, _, hχ_one, hχ_supp⟩ :=
    exists_smoothBump_in_open hW_open hx₀W
  refine ⟨V, hV_open, hx₀V, fun ω hω => ?_⟩
  have h2k : (2 * k - 1) + 1 = 2 * k := by omega
  let castForm : AmbientForm (HSpace n) (2 * k) → AmbientForm (HSpace n) ((2 * k - 1) + 1) :=
    fun Ω z => castAltForm h2k (Ω z)
  have hcast_cd : ContDiff ℝ CInf (castForm ω) := contDiff_castAltForm h2k hω
  obtain ⟨hη_cd_at, hη_prop⟩ := normalKill_graph_local e hU₀_open hΦ_cd hcast_cd
  let Ψ : HSpace n → (S → ℝ) × ({a : RealIdx n // a ∉ S} → ℝ) := fun z => ((e z).1, (e z).2 - Φ (e z).1)
  let Ψinv : (S → ℝ) × ({a : RealIdx n // a ∉ S} → ℝ) → HSpace n := fun p => e.symm (p.1, p.2 + Φ p.1)
  let ω_pb := fun p => (castForm ω (Ψinv p)).compContinuousLinearMap (fderiv ℝ Ψinv p)
  let η_pb : (S → ℝ) × ({a : RealIdx n // a ∉ S} → ℝ) → _ :=
    fun p => normalKillLinear (ω_pb (p.1, 0)) p.2
  let η_loc : AmbientForm (HSpace n) (2 * k - 1) :=
    fun z => (η_pb (Ψ z)).compContinuousLinearMap (fderiv ℝ Ψ z)
  let η : AmbientForm (HSpace n) (2 * k - 1) :=
    fun z => if z ∈ W_open then (χ z : ℂ) • η_loc z else 0
  have hη_cd : ContDiff ℝ CInf η :=
    extendByZero_complex_contDiff (f := η_loc) hW_open (fun z hz => hη_cd_at z (hW_U₀ z hz)) hχ_cd hχ_supp
  refine ⟨η, hη_cd, ?_, ?_⟩
  · intro z ⟨hzP, hzV⟩
    have hzW : z ∈ W_open := hV_sub hzV
    have hloc0 : η_loc z = 0 := (hη_prop z (hW_U₀ z hzW) (hW_graph z ⟨hzP, hzW⟩)).1
    simp only [η, if_pos hzW, hloc0]
    ext v; simp
  · intro z ⟨hzP, hzV⟩ v _
    have hzW : z ∈ W_open := hV_sub hzV
    obtain ⟨hloc0, hloc_d⟩ := hη_prop z (hW_U₀ z hzW) (hW_graph z ⟨hzP, hzW⟩)
    have hloc0' : η_loc z = 0 := hloc0
    have hev_η : η =ᶠ[𝓝 z] (fun w => (χ w : ℂ) • η_loc w) := by
      filter_upwards [hW_open.mem_nhds hzW] with w hw; simp [η, hw]
    have hderiv_eq : extDeriv η z = extDeriv (fun w => (χ w : ℂ) • η_loc w) z := by
      unfold extDeriv; rw [hev_η.fderiv_eq]
    rw [hderiv_eq, extDeriv_real_smul_of_zero (hχ_cd.differentiable cInf_ne_zero).differentiableAt
      ((hη_cd_at z (hW_U₀ z hzW)).differentiableAt cInf_ne_zero) hloc0',
      hχ_one z hzV, Complex.ofReal_one, one_smul]
    change extDeriv η_loc z (v ∘ Fin.cast h2k) = ω z v
    rw [hloc_d (v ∘ Fin.cast h2k)]
    have hterm1 : castForm ω z (v ∘ Fin.cast h2k) = ω z v := by
      have hcomp : ((v ∘ Fin.cast h2k) ∘ finCongr h2k.symm) = v := by funext i; simp [Fin.cast]
      change ω z ((v ∘ Fin.cast h2k) ∘ finCongr h2k.symm) = ω z v
      rw [hcomp]
    have hterm2 : castForm ω z (fun i => fderiv ℝ (fun t => e.symm (t, Φ t)) (e z).1 ((e ((v ∘ Fin.cast h2k) i)).1)) = 0 := by
      change ω z (fun r => fderiv ℝ (fun t => e.symm (t, Φ t)) (e z).1 ((e (v r)).1)) = 0
      exact alt_comp_linear_eq_zero_of_dim_lt hlt (ω z)
        (fderiv ℝ (fun t => e.symm (t, Φ t)) (e z).1).toLinearMap (fun r => (e (v r)).1)
    rw [hterm1, hterm2, sub_zero]

private lemma build_topDim_theta {n k : ℕ} (hk : 2 ≤ k)
    (S : Finset (RealIdx n)) (eS : Fin (2 * k) ≃ S)
    (j₀ : Fin (n + 1)) (i_sub : Fin (k + 1) → Fin (n + 1)) (c_sub : Fin (k - 1) → Fin (2 * k)) :
    ∃ Θ : AmbientForm (HSpace n) (2 * k),
      ContDiff ℝ CInf Θ ∧
      (∀ z : HSpace n, ∀ v : Fin (2 * k) → HSpace n, RankLeK z v → Θ z v = 0) ∧
      (∀ z : HSpace n, ∀ v : Fin (2 * k) → HSpace n,
        Θ z v = (Matrix.of fun row col : Fin (2 * k) =>
          if hrow : row.val < k + 1 then
            mulRightMat z (v col) (i_sub ⟨row.val, hrow⟩, j₀) * z (j₀, j₀) -
              z (i_sub ⟨row.val, hrow⟩, j₀) * mulRightMat z (v col) (j₀, j₀)
          else ((unpack (v col) (eS (c_sub ⟨row.val - (k + 1), by omega⟩)).val : ℝ) : ℂ)).det) := by
  let α : Fin (2 * k) → HSpace n → (HSpace n →L[ℝ] ℂ) := fun row x =>
    if hrow : row.val < k + 1 then
      LinearMap.toContinuousLinearMap
        { toFun := fun v =>
            mulRightMat x v (i_sub ⟨row.val, hrow⟩, j₀) * x (j₀, j₀) -
            x (i_sub ⟨row.val, hrow⟩, j₀) * mulRightMat x v (j₀, j₀)
          map_add' := fun v₁ v₂ => by
            simp only [mulRightMat, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
          map_smul' := fun c v => by
            simp only [mulRightMat, Pi.smul_apply, Complex.real_smul, mul_assoc,
              ← Finset.mul_sum, RingHom.id_apply]; ring }
    else
      Complex.ofRealCLM.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : RealIdx n => ℝ)
          (eS (c_sub ⟨row.val - (k + 1), by omega⟩)).val).comp unpack.toContinuousLinearMap)
  have hα_cd : ∀ row : Fin (2 * k), ContDiff ℝ CInf (α row) := by
    intro row
    by_cases hrow : row.val < k + 1
    · let mrCLM (x : HSpace n) : HSpace n →L[ℝ] HSpace n :=
        LinearMap.toContinuousLinearMap
          { toFun := fun v => mulRightMat x v
            map_add' := fun v₁ v₂ => by funext p; simp [mulRightMat, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c v => by funext p; simp [mulRightMat, Complex.real_smul, mul_assoc, Finset.mul_sum] }
      have hmr : ContDiff ℝ CInf mrCLM := by
        let B_lin : HSpace n →ₗ[ℝ] (HSpace n →L[ℝ] HSpace n) :=
          { toFun := mrCLM
            map_add' := fun x₁ x₂ => by ext v p; simp [mrCLM, mulRightMat, mul_add, Finset.sum_add_distrib]
            map_smul' := fun c x => by ext v p; simp [mrCLM, mulRightMat, Complex.real_smul, mul_left_comm, Finset.mul_sum] }
        exact B_lin.toContinuousLinearMap.contDiff
      have hfun : α row = fun x =>
          (x (j₀, j₀)) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord n => ℂ)
              (i_sub ⟨row.val, hrow⟩, j₀)).comp (mrCLM x)) -
          (x (i_sub ⟨row.val, hrow⟩, j₀)) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord n => ℂ)
              (j₀, j₀)).comp (mrCLM x)) := by
        funext x; ext v
        simp only [α, dif_pos hrow, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, mrCLM]
        ring
      rw [hfun]
      have hcomp_cd : ∀ p : Coord n, ContDiff ℝ CInf (fun x : HSpace n =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord n => ℂ) p).comp (mrCLM x)) := by
        intro p
        let post : (HSpace n →L[ℝ] HSpace n) →L[ℝ] (HSpace n →L[ℝ] ℂ) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord n => ℂ) p).compL ℝ (HSpace n) (HSpace n) ℂ
        exact post.contDiff.comp hmr
      have hpx : ∀ p : Coord n, ContDiff ℝ CInf (fun x : HSpace n => x p) :=
        fun p => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord n => ℂ) p).contDiff
      exact ((hpx (j₀, j₀)).smul (hcomp_cd (i_sub ⟨row.val, hrow⟩, j₀))).sub
        ((hpx (i_sub ⟨row.val, hrow⟩, j₀)).smul (hcomp_cd (j₀, j₀)))
    · have hfun : α row = fun _ =>
          Complex.ofRealCLM.comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : RealIdx n => ℝ)
              (eS (c_sub ⟨row.val - (k + 1), by omega⟩)).val).comp unpack.toContinuousLinearMap) := by
        funext x; simp only [α, dif_neg hrow]
      rw [hfun]; exact contDiff_const
  let Θ : AmbientForm (HSpace n) (2 * k) := fun x => detAltMap (fun row => α row x)
  refine ⟨Θ, contDiff_detAltMap α hα_cd, ?_, ?_⟩
  · intro z v hrk
    change (Matrix.of fun row col : Fin (2 * k) => α row z (v col)).det = 0
    let lam : Fin (k + 1) → HSpace n →ₗ[ℂ] ℂ := fun a =>
      { toFun := fun w => w (i_sub a, j₀) * z (j₀, j₀) - z (i_sub a, j₀) * w (j₀, j₀)
        map_add' := fun w₁ w₂ => by simp only [Pi.add_apply]; ring
        map_smul' := fun c w => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    exact rankLeK_det_zero (by omega) hrk lam (fun row w => α row z w) fun row hrow col => by
      simp only [α, dif_pos hrow, lam, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk]
  · intro z v
    change (Matrix.of fun row col : Fin (2 * k) => α row z (v col)).det = _
    congr 1; ext row col; simp only [Matrix.of_apply]
    by_cases hrow : row.val < k + 1
    · simp only [α, dif_pos hrow, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    · simp only [α, dif_neg hrow, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearEquiv.coe_coe, Complex.ofRealCLM_apply]

private lemma goodPoint_topDim {n k : ℕ} (hk : 2 ≤ k) {P : Ideal (MvPolynomial (RealIdx n) ℝ)}
    {S : Finset (RealIdx n)} (eS : Fin (2 * k) ≃ S)
    {U₀ : Set (S → ℝ)} (hU₀_open : IsOpen U₀)
    {Φ : (S → ℝ) → ({a : RealIdx n // a ∉ S} → ℝ)} (hΦ_cd : ContDiffOn ℝ CInf Φ U₀)
    {W_open : Set (HSpace n)} (hW_open : IsOpen W_open) {x₀ : HSpace n} (hx₀W : x₀ ∈ W_open)
    (hW_U₀ : ∀ z ∈ W_open, (splitEquiv S z).1 ∈ U₀)
    (hW_graph : ∀ z ∈ realZeroLocus P ∩ W_open, (splitEquiv S z).2 = Φ (splitEquiv S z).1)
    (Θ : AmbientForm (HSpace n) (2 * k)) (hΘ_cd : ContDiff ℝ CInf Θ)
    (hΘ_rankLeK : ∀ z : HSpace n, ∀ v : Fin (2 * k) → HSpace n, RankLeK z v → Θ z v = 0)
    (hΘ_ne_x₀ : Θ x₀ (fun r => fderiv ℝ (fun t => (splitEquiv S).symm (t, Φ t)) (splitEquiv S x₀).1
      (Pi.single (eS r) 1)) ≠ 0) :
    GoodPoint (by omega : 1 ≤ k) (realZeroLocus P) x₀ := by
  let e := splitEquiv S
  let graph : (S → ℝ) → HSpace n := fun t => e.symm (t, Φ t)
  let v_tan_at (z : HSpace n) (r : Fin (2 * k)) : HSpace n :=
    fderiv ℝ graph (e z).1 (Pi.single (eS r) 1)
  have hv_tan_cd : ∀ r : Fin (2 * k), ∀ z ∈ W_open, ContDiffAt ℝ CInf (fun w => v_tan_at w r) z := by
    intro r z hz
    have hgraph_on : ContDiffOn ℝ CInf graph U₀ :=
      e.symm.contDiff.comp_contDiffOn (contDiffOn_id.prodMk hΦ_cd)
    have hfd_on : ContDiffOn ℝ CInf (fderiv ℝ graph) U₀ := contDiffOn_fderiv_cInf hU₀_open hgraph_on
    have hfst : ContDiffAt ℝ CInf (fun w : HSpace n => (e w).1) z :=
      (ContinuousLinearMap.fst ℝ _ _).contDiff.contDiffAt.comp z e.contDiff.contDiffAt
    have hfd_at : ContDiffAt ℝ CInf (fun w : HSpace n => fderiv ℝ graph (e w).1) z :=
      (hfd_on.contDiffAt (hU₀_open.mem_nhds (hW_U₀ z hz))).comp z hfst
    exact (ContinuousLinearMap.apply ℝ (HSpace n) (Pi.single (eS r) 1)).contDiff.contDiffAt.comp z hfd_at
  have hΘv_cd : ∀ z ∈ W_open, ContDiffAt ℝ CInf (fun w => Θ w (v_tan_at w)) z :=
    fun z hz => contDiffAt_form_apply hΘ_cd.contDiffAt fun r => hv_tan_cd r z hz
  let W₁ : Set (HSpace n) := W_open ∩ {z : HSpace n | Θ z (v_tan_at z) ≠ 0}
  have hW₁_open : IsOpen W₁ := by
    have hcont : ContinuousOn (fun z => Θ z (v_tan_at z)) W_open :=
      fun z hz => (hΘv_cd z hz).continuousAt.continuousWithinAt
    exact hcont.isOpen_inter_preimage hW_open isOpen_ne
  have hx₀W₁ : x₀ ∈ W₁ := ⟨hx₀W, hΘ_ne_x₀⟩
  obtain ⟨W₂, ψ, hW₂_open, hx₀W₂, hW₂_sub, hψ_cd, _, hψ_one, hψ_supp⟩ :=
    exists_smoothBump_in_open hW₁_open hx₀W₁
  obtain ⟨V, χ, hV_open, hx₀V, hV_sub, hχ_cd, _, hχ_one, hχ_supp⟩ :=
    exists_smoothBump_in_open hW₂_open hx₀W₂
  refine ⟨V, hV_open, hx₀V, fun ω hω => ?_⟩
  have hωv_cd : ∀ z ∈ W₁, ContDiffAt ℝ CInf (fun w => ω w (v_tan_at w)) z :=
    fun z hz => contDiffAt_form_apply hω.contDiffAt fun r => hv_tan_cd r z hz.1
  let g_glob : HSpace n → ℂ := fun z =>
    if z ∈ W₁ then (ψ z : ℂ) • (ω z (v_tan_at z) / Θ z (v_tan_at z)) else 0
  have hg_cd : ContDiff ℝ CInf g_glob := by
    convert extendByZero_complex_contDiff (f := fun w => ω w (v_tan_at w) / Θ w (v_tan_at w)) hW₁_open
      (fun z hz => by
        have heq_div : (fun w => ω w (v_tan_at w) / Θ w (v_tan_at w)) =
            fun w => ω w (v_tan_at w) * (Θ w (v_tan_at w))⁻¹ :=
          funext fun w => div_eq_mul_inv _ _
        rw [heq_div]
        have hinv : ContDiffAt ℝ CInf (fun w => (Θ w (v_tan_at w))⁻¹) z :=
          ((contDiffAt_inv (𝕜 := ℂ) hz.2).restrict_scalars ℝ).comp z (hΘv_cd z hz.1)
        exact (hωv_cd z hz).mul hinv)
      hψ_cd hψ_supp using 1
    funext x; dsimp only [g_glob]; by_cases hx : x ∈ W₁ <;> simp [hx]
  let ω' : AmbientForm (HSpace n) (2 * k) := fun z => ω z - g_glob z • Θ z
  have hω'_cd : ContDiff ℝ CInf ω' := hω.sub (hg_cd.smul hΘ_cd)
  have h2k : (2 * k - 1) + 1 = 2 * k := by omega
  let castForm : AmbientForm (HSpace n) (2 * k) → AmbientForm (HSpace n) ((2 * k - 1) + 1) :=
    fun Ω z => castAltForm h2k (Ω z)
  have hcast_cd : ContDiff ℝ CInf (castForm ω') := contDiff_castAltForm h2k hω'_cd
  obtain ⟨hη_cd_at, hη_prop⟩ := normalKill_graph_local e hU₀_open hΦ_cd hcast_cd
  let Ψ : HSpace n → (S → ℝ) × ({a : RealIdx n // a ∉ S} → ℝ) := fun z => ((e z).1, (e z).2 - Φ (e z).1)
  let Ψinv : (S → ℝ) × ({a : RealIdx n // a ∉ S} → ℝ) → HSpace n := fun p => e.symm (p.1, p.2 + Φ p.1)
  let ω_pb := fun p => (castForm ω' (Ψinv p)).compContinuousLinearMap (fderiv ℝ Ψinv p)
  let η_pb : (S → ℝ) × ({a : RealIdx n // a ∉ S} → ℝ) → _ :=
    fun p => normalKillLinear (ω_pb (p.1, 0)) p.2
  let η_loc : AmbientForm (HSpace n) (2 * k - 1) :=
    fun z => (η_pb (Ψ z)).compContinuousLinearMap (fderiv ℝ Ψ z)
  let η : AmbientForm (HSpace n) (2 * k - 1) :=
    fun z => if z ∈ W₂ then (χ z : ℂ) • η_loc z else 0
  have hη_cd : ContDiff ℝ CInf η :=
    extendByZero_complex_contDiff (f := η_loc) hW₂_open (fun z hz => hη_cd_at z (hW_U₀ z (hW₂_sub hz).1)) hχ_cd hχ_supp
  refine ⟨η, hη_cd, ?_, ?_⟩
  · intro z ⟨hzP, hzV⟩
    have hzW₂ : z ∈ W₂ := hV_sub hzV
    have hzW : z ∈ W_open := (hW₂_sub hzW₂).1
    have hloc0 : η_loc z = 0 := (hη_prop z (hW_U₀ z hzW) (hW_graph z ⟨hzP, hzW⟩)).1
    simp only [η, if_pos hzW₂, hloc0]
    ext v; simp
  · intro z ⟨hzP, hzV⟩ v hrk
    have hzW₂ : z ∈ W₂ := hV_sub hzV
    have hzW₁ : z ∈ W₁ := hW₂_sub hzW₂
    have hzW : z ∈ W_open := hzW₁.1
    obtain ⟨hloc0, hloc_d⟩ := hη_prop z (hW_U₀ z hzW) (hW_graph z ⟨hzP, hzW⟩)
    have hloc0' : η_loc z = 0 := hloc0
    have hev_η : η =ᶠ[𝓝 z] (fun w => (χ w : ℂ) • η_loc w) := by
      filter_upwards [hW₂_open.mem_nhds hzW₂] with w hw; simp [η, hw]
    have hderiv_eq : extDeriv η z = extDeriv (fun w => (χ w : ℂ) • η_loc w) z := by
      unfold extDeriv; rw [hev_η.fderiv_eq]
    rw [hderiv_eq, extDeriv_real_smul_of_zero (hχ_cd.differentiable cInf_ne_zero).differentiableAt
      ((hη_cd_at z (hW_U₀ z hzW)).differentiableAt cInf_ne_zero) hloc0',
      hχ_one z hzV, Complex.ofReal_one, one_smul]
    change extDeriv η_loc z (v ∘ Fin.cast h2k) = ω z v
    rw [hloc_d (v ∘ Fin.cast h2k)]
    have hterm1 : castForm ω' z (v ∘ Fin.cast h2k) = ω z v := by
      have hcomp : ((v ∘ Fin.cast h2k) ∘ finCongr h2k.symm) = v := by funext i; simp [Fin.cast]
      change ω' z ((v ∘ Fin.cast h2k) ∘ finCongr h2k.symm) = ω z v
      rw [hcomp]
      change ω z v - g_glob z * Θ z v = ω z v
      rw [hΘ_rankLeK z v hrk, mul_zero, sub_zero]
    have hterm2 : castForm ω' z (fun i => fderiv ℝ graph (e z).1 ((e ((v ∘ Fin.cast h2k) i)).1)) = 0 := by
      change ω' z (fun r => fderiv ℝ graph (e z).1 ((e (v r)).1)) = 0
      let basisS : Module.Basis (Fin (2 * k)) ℝ (S → ℝ) := (Pi.basisFun ℝ S).reindex eS.symm
      have hbasis_eq : ∀ r : Fin (2 * k), basisS r = Pi.single (eS r) 1 := by
        intro r; simp [basisS, Pi.basisFun_apply]
      have hω'_basis : ω' z (fun r => fderiv ℝ graph (e z).1 (basisS r)) = 0 := by
        have hv_eq : (fun r => fderiv ℝ graph (e z).1 (basisS r)) = v_tan_at z :=
          funext fun r => by rw [hbasis_eq r]
        rw [hv_eq]
        change ω z (v_tan_at z) - g_glob z * Θ z (v_tan_at z) = 0
        simp only [g_glob, if_pos hzW₁, hψ_one z hzW₂, Complex.ofReal_one, smul_eq_mul, one_mul]
        rw [div_mul_cancel₀ _ hzW₁.2, sub_self]
      exact alt_comp_linear_eq_zero_of_basis_eq_zero basisS (ω' z) (fderiv ℝ graph (e z).1).toLinearMap
        hω'_basis (fun r => (e (v r)).1)
    rw [hterm1, hterm2, sub_zero]

/- Core geometric step: if `chart : SmoothChartAlgebra n k P`, then every point `x₀ ∈ Z(P)`
   with `H(x₀) ≠ 0` is a `GoodPoint` for `realZeroLocus P`! -/
private lemma goodPoint_of_smoothChartAlgebra {n k : ℕ} {X : Set (HSpace n)}
    (hX : ProjAlg n X) (hk : 2 ≤ k) {P : Ideal (MvPolynomial (RealIdx n) ℝ)}
    (hPX : realZeroLocus P ⊆ X) (chart : SmoothChartAlgebra n k P)
    {x₀ : HSpace n} (hx₀ : x₀ ∈ realZeroLocus P)
    (hx₀H : MvPolynomial.eval (unpack x₀) chart.H ≠ 0) :
    GoodPoint (by omega : 1 ≤ k) (realZeroLocus P) x₀ := by
  let S := chart.S
  let t₀ : S → ℝ := fun i => unpack x₀ i.val
  let u₀ : ℝ := MvPolynomial.eval (unpack x₀) chart.numY / MvPolynomial.eval (unpack x₀) chart.denY
  have hden₀ : MvPolynomial.eval (unpack x₀) chart.denY ≠ 0 := chart.hH_denY x₀ hx₀H
  have hG₀ : polyEvalAt chart.G t₀ u₀ = 0 := chart.hG_van x₀ hx₀ hden₀
  have hdG₀ : polyEvalDerivU chart.G t₀ u₀ ≠ 0 := chart.hH_dG x₀ hx₀ hx₀H
  obtain ⟨U_t, ε, φ, hUt_open, ht₀Ut, hε_pos, hφ_t₀, hφ_cd, hφ_zero, hφ_uniq, hφ_deriv⟩ :=
    implicit_function_poly chart.G t₀ u₀ hG₀ hdG₀
  let Φ : (S → ℝ) → ({a : RealIdx n // a ∉ S} → ℝ) := fun t j =>
    polyEvalAt (chart.A j.val) t (φ t) / MvPolynomial.eval t (chart.B j.val)
  let e := splitEquiv S
  let graph : (S → ℝ) → HSpace n := fun t => e.symm (t, Φ t)
  have hgraph_t₀ : graph t₀ = x₀ := by
    apply unpack.injective; funext a
    rw [unpack_splitEquiv_symm]
    by_cases ha : a ∈ S
    · simp only [dif_pos ha]; rfl
    · simp only [dif_neg ha]; dsimp only [Φ]; rw [hφ_t₀]
      have hBne : MvPolynomial.eval t₀ (chart.B a) ≠ 0 := chart.hH_B a x₀ hx₀H
      have hBA := chart.hBA_van a x₀ hx₀ hden₀
      exact div_eq_of_eq_mul hBne (by rw [mul_comm]; exact hBA.symm)
  let U_B : Set (S → ℝ) := ⋂ j : RealIdx n, {t : S → ℝ | MvPolynomial.eval t (chart.B j) ≠ 0}
  have hUB_open : IsOpen U_B :=
    isOpen_iInter_of_finite fun j => isOpen_ne.preimage (contDiff_mvpoly_eval (chart.B j)).continuous
  have ht₀UB : t₀ ∈ U_B := Set.mem_iInter.mpr fun j => chart.hH_B j x₀ hx₀H
  have hΦ_cd_on : ContDiffOn ℝ CInf Φ (U_t ∩ U_B) := by
    rw [contDiffOn_pi]; intro j
    have hnum : ContDiffOn ℝ CInf (fun t : S → ℝ => polyEvalAt (chart.A j.val) t (φ t)) (U_t ∩ U_B) :=
      (contDiff_polyEvalAt (chart.A j.val)).comp_contDiffOn
        (contDiffOn_id.prodMk (hφ_cd.mono Set.inter_subset_left))
    have hden : ContDiffOn ℝ CInf (fun t : S → ℝ => MvPolynomial.eval t (chart.B j.val)) (U_t ∩ U_B) :=
      (contDiff_mvpoly_eval (chart.B j.val)).contDiffOn
    exact hnum.div hden fun t ht => Set.mem_iInter.mp ht.2 j.val
  have hgraph_cont : ContinuousOn graph (U_t ∩ U_B) :=
    e.symm.continuous.comp_continuousOn (continuousOn_id.prodMk hΦ_cd_on.continuousOn)
  have hdG_cont : ContinuousOn (fun t : S → ℝ => polyEvalDerivU chart.G t (φ t)) (U_t ∩ U_B) :=
    (contDiff_polyEvalDerivU chart.G).continuous.comp_continuousOn
      (continuousOn_id.prodMk (hφ_cd.continuousOn.mono Set.inter_subset_left))
  have hH_graph_cont : ContinuousOn (fun t : S → ℝ => MvPolynomial.eval (unpack (graph t)) chart.H) (U_t ∩ U_B) :=
    (contDiff_mvpoly_eval chart.H).continuous.comp_continuousOn
      (unpack.continuous.comp_continuousOn hgraph_cont)
  let U₀ : Set (S → ℝ) := (U_t ∩ U_B) ∩
    {t : S → ℝ | polyEvalDerivU chart.G t (φ t) ≠ 0} ∩
    {t : S → ℝ | MvPolynomial.eval (unpack (graph t)) chart.H ≠ 0}
  have hU₀_open : IsOpen U₀ := by
    have h1 : IsOpen ((U_t ∩ U_B) ∩ {t | polyEvalDerivU chart.G t (φ t) ≠ 0}) :=
      hdG_cont.isOpen_inter_preimage (hUt_open.inter hUB_open) isOpen_ne
    have h2 : IsOpen ((U_t ∩ U_B) ∩ {t | MvPolynomial.eval (unpack (graph t)) chart.H ≠ 0}) :=
      hH_graph_cont.isOpen_inter_preimage (hUt_open.inter hUB_open) isOpen_ne
    have heq : U₀ = ((U_t ∩ U_B) ∩ {t | polyEvalDerivU chart.G t (φ t) ≠ 0}) ∩
        ((U_t ∩ U_B) ∩ {t | MvPolynomial.eval (unpack (graph t)) chart.H ≠ 0}) := by
      ext t; simp [U₀]; tauto
    rw [heq]; exact h1.inter h2
  have ht₀U₀ : t₀ ∈ U₀ :=
    ⟨⟨⟨ht₀Ut, ht₀UB⟩, by change polyEvalDerivU chart.G t₀ (φ t₀) ≠ 0; rwa [hφ_t₀]⟩,
      by change MvPolynomial.eval (unpack (graph t₀)) chart.H ≠ 0; rwa [hgraph_t₀]⟩
  have hΦ_cd : ContDiffOn ℝ CInf Φ U₀ := hΦ_cd_on.mono fun t ht => ht.1.1
  have hgraph_in_P : ∀ t ∈ U₀, graph t ∈ realZeroLocus P := by
    intro t ht
    have hBnz : ∀ j : RealIdx n, MvPolynomial.eval t (chart.B j) ≠ 0 :=
      fun j => Set.mem_iInter.mp ht.1.1.2 j
    have hgt_eq : graph t = unpack.symm (fun j : RealIdx n =>
        if hj : j ∈ S then t ⟨j, hj⟩ else polyEvalAt (chart.A j) t (φ t) / MvPolynomial.eval t (chart.B j)) := by
      apply unpack.injective; funext a; rw [unpack_splitEquiv_symm, unpack.apply_symm_apply]
    rw [hgt_eq]
    exact chart.hH_in_P t (φ t) hBnz (hφ_zero t ht.1.1.1) (by rw [← hgt_eq]; exact ht.2)
  let W_open : Set (HSpace n) :=
    {z : HSpace n | (e z).1 ∈ U₀} ∩
    {z : HSpace n | MvPolynomial.eval (unpack z) chart.H ≠ 0} ∩
    {z : HSpace n | |MvPolynomial.eval (unpack z) chart.numY / MvPolynomial.eval (unpack z) chart.denY - u₀| < ε}
  have hW_open : IsOpen W_open := by
    have h1 : IsOpen {z : HSpace n | (e z).1 ∈ U₀} := hU₀_open.preimage (continuous_fst.comp e.continuous)
    have h2 : IsOpen {z : HSpace n | MvPolynomial.eval (unpack z) chart.H ≠ 0} :=
      isOpen_ne.preimage ((contDiff_mvpoly_eval chart.H).continuous.comp unpack.continuous)
    have hcont_u : ContinuousOn
        (fun z : HSpace n => |MvPolynomial.eval (unpack z) chart.numY / MvPolynomial.eval (unpack z) chart.denY - u₀|)
        {z : HSpace n | MvPolynomial.eval (unpack z) chart.H ≠ 0} := by
      refine ContinuousOn.abs (ContinuousOn.sub ?_ continuousOn_const)
      exact ((contDiff_mvpoly_eval chart.numY).continuous.comp unpack.continuous).continuousOn.div
        ((contDiff_mvpoly_eval chart.denY).continuous.comp unpack.continuous).continuousOn
        fun z hz => chart.hH_denY z hz
    have h3 := hcont_u.isOpen_inter_preimage h2 (isOpen_Iio (a := ε))
    have heq : W_open = {z : HSpace n | (e z).1 ∈ U₀} ∩
        ({z : HSpace n | MvPolynomial.eval (unpack z) chart.H ≠ 0} ∩
        {z : HSpace n | |MvPolynomial.eval (unpack z) chart.numY / MvPolynomial.eval (unpack z) chart.denY - u₀| < ε}) := by
      ext z; simp [W_open, and_assoc]
    rw [heq]; exact h1.inter h3
  have hx₀W : x₀ ∈ W_open := ⟨⟨ht₀U₀, hx₀H⟩, by simp [u₀, hε_pos]⟩
  have hW_graph : ∀ z ∈ realZeroLocus P ∩ W_open, (e z).2 = Φ (e z).1 := by
    intro z ⟨hzP, ⟨⟨hzt, hzH⟩, hzu⟩⟩
    have hden_z : MvPolynomial.eval (unpack z) chart.denY ≠ 0 := chart.hH_denY z hzH
    have hu_eq : MvPolynomial.eval (unpack z) chart.numY / MvPolynomial.eval (unpack z) chart.denY = φ (e z).1 :=
      hφ_uniq (e z).1 hzt.1.1.1 _ hzu (chart.hG_van z hzP hden_z)
    funext j
    have hBne : MvPolynomial.eval (e z).1 (chart.B j.val) ≠ 0 := chart.hH_B j.val z hzH
    have hBA := chart.hBA_van j.val z hzP hden_z
    change unpack z j.val = polyEvalAt (chart.A j.val) (e z).1 (φ (e z).1) / MvPolynomial.eval (e z).1 (chart.B j.val)
    rw [← hu_eq]
    exact (div_eq_of_eq_mul hBne (by rw [mul_comm]; exact hBA.symm)).symm
  by_cases hcard : chart.S.card = 2 * k
  · obtain ⟨eS, i_sub, c_sub, hdet⟩ := chart.topDimData hcard
    obtain ⟨Θ, hΘ_cd, hΘ_rankLeK, hΘ_formula⟩ := build_topDim_theta hk chart.S eS chart.j₀ i_sub c_sub
    have hΘ_ne_x₀ : Θ x₀ (fun r => fderiv ℝ graph (e x₀).1 (Pi.single (eS r) 1)) ≠ 0 := by
      rw [hΘ_formula]
      have hdet₀ := hdet x₀ hx₀ hx₀H
      have hγ_diff : DifferentiableAt ℝ graph t₀ :=
        (e.symm.contDiff.comp_contDiffOn (contDiffOn_id.prodMk hΦ_cd)).contDiffAt
          (hU₀_open.mem_nhds ht₀U₀) |>.differentiableAt cInf_ne_zero
      have hv_eq : ∀ col : Fin (2 * k),
          fderiv ℝ graph (e x₀).1 (Pi.single (eS col) 1) =
            unpack.symm fun j : RealIdx n =>
              if hj : j ∈ chart.S then (if (⟨j, hj⟩ : chart.S) = eS col then 1 else 0)
              else
                let Bj := MvPolynomial.eval t₀ (chart.B j)
                let Aj := polyEvalAt (chart.A j) t₀ u₀
                let dB := MvPolynomial.eval t₀ (MvPolynomial.pderiv (eS col) (chart.B j))
                let dφ := -(polyEvalPDeriv (eS col) chart.G t₀ u₀) / polyEvalDerivU chart.G t₀ u₀
                let dA := polyEvalPDeriv (eS col) (chart.A j) t₀ u₀ + polyEvalDerivU (chart.A j) t₀ u₀ * dφ
                (dA * Bj - Aj * dB) / Bj ^ 2 := by
        intro col
        have h1 := fderiv_graph_basis chart hU₀_open (hφ_cd.mono fun t ht => ht.1.1.1)
          (fun t ht j => Set.mem_iInter.mp ht.1.1.2 j)
          (fun t ht i => hφ_deriv t ht.1.1.1 ht.1.2 i) t₀ ht₀U₀ (eS col)
        change fderiv ℝ graph t₀ (Pi.single (eS col) 1) = _
        rw [h1, hφ_t₀]
      have hmat_eq : (Matrix.of fun row col : Fin (2 * k) =>
            if hrow : row.val < k + 1 then
              mulRightMat x₀ (fderiv ℝ graph (e x₀).1 (Pi.single (eS col) 1))
                (i_sub ⟨row.val, hrow⟩, chart.j₀) * x₀ (chart.j₀, chart.j₀) -
              x₀ (i_sub ⟨row.val, hrow⟩, chart.j₀) *
                mulRightMat x₀ (fderiv ℝ graph (e x₀).1 (Pi.single (eS col) 1)) (chart.j₀, chart.j₀)
            else ((unpack (fderiv ℝ graph (e x₀).1 (Pi.single (eS col) 1))
              (eS (c_sub ⟨row.val - (k + 1), by omega⟩)).val : ℝ) : ℂ)) =
          Matrix.of fun row col : Fin (2 * k) =>
            let u := u₀
            let t : chart.S → ℝ := t₀
            let dGdu := polyEvalDerivU chart.G t u
            let dφdt (r : Fin (2 * k)) : ℝ := -(polyEvalPDeriv (eS r) chart.G t u) / dGdu
            let v_tan (r : Fin (2 * k)) : HSpace n := unpack.symm fun j : RealIdx n =>
              if hj : j ∈ chart.S then (if (⟨j, hj⟩ : chart.S) = eS r then 1 else 0)
              else
                let Bj := MvPolynomial.eval t (chart.B j)
                let Aj := polyEvalAt (chart.A j) t u
                let dB := MvPolynomial.eval t (MvPolynomial.pderiv (eS r) (chart.B j))
                let dA := polyEvalPDeriv (eS r) (chart.A j) t u + polyEvalDerivU (chart.A j) t u * dφdt r
                (dA * Bj - Aj * dB) / Bj ^ 2
            if hrow : row.val < k + 1 then
              v_tan col (i_sub ⟨row.val, hrow⟩, chart.j₀) * x₀ (chart.j₀, chart.j₀) -
                x₀ (i_sub ⟨row.val, hrow⟩, chart.j₀) * v_tan col (chart.j₀, chart.j₀)
            else ((unpack (v_tan col) (eS (c_sub ⟨row.val - (k + 1), by omega⟩)).val : ℝ) : ℂ) := by
        ext row col; simp only [Matrix.of_apply]
        by_cases hrow : row.val < k + 1
        · simp only [dif_pos hrow]
          have htan := tangent_mulRight_formula hX hU₀_open ht₀U₀
            (fun s hs => hPX (hgraph_in_P s hs)) hγ_diff (Pi.single (eS col) 1)
            (i_sub ⟨row.val, hrow⟩) chart.j₀
          dsimp only at htan
          rw [hgraph_t₀] at htan
          change mulRightMat x₀ (fderiv ℝ graph t₀ (Pi.single (eS col) 1)) (i_sub ⟨row.val, hrow⟩, chart.j₀) *
              x₀ (chart.j₀, chart.j₀) -
            x₀ (i_sub ⟨row.val, hrow⟩, chart.j₀) *
              mulRightMat x₀ (fderiv ℝ graph t₀ (Pi.single (eS col) 1)) (chart.j₀, chart.j₀) = _
          rw [htan]
          have hv' : fderiv ℝ graph t₀ (Pi.single (eS col) 1) = _ := hv_eq col
          rw [hv']
        · simp only [dif_neg hrow]
          rw [hv_eq col]
      rw [hmat_eq]; exact hdet₀
    exact goodPoint_topDim hk eS hU₀_open hΦ_cd hW_open hx₀W (fun z hz => hz.1.1) hW_graph
      Θ hΘ_cd hΘ_rankLeK hΘ_ne_x₀
  · have hlt : chart.S.card < 2 * k := lt_of_le_of_ne chart.hS_card hcard
    exact goodPoint_lowDim hk hlt hU₀_open hΦ_cd hW_open hx₀W (fun z hz => hz.1.1) hW_graph

/- =========================================================================
   SECTION 5: MAIN PRIME DICHOTOMY THEOREM FOR STRATIFICATION
   ========================================================================= -/

theorem prime_dichotomy {n k : ℕ} {X W' : Set (HSpace n)}
    (hX : ProjAlg n X) (hk : 2 ≤ k) (hWX : W' ⊆ X) (hWne : W'.Nonempty)
    (hW_shadow : ∀ l : Fin (2 * k + 1) → HSpace n →L[ℂ] ℂ,
      ∃ (e : ℕ) (P : (Fin (2 * k + 1) → Fin (e + 1)) → ℂ),
        P ∈ Metric.sphere 0 1 ∧ ∀ x ∈ W', ∑ j, P j * ∏ a, l a x ^ (j a).val = 0)
    (hP : (realVanishingIdeal W').IsPrime) :
    (∃ (Q : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (H : MvPolynomial (RealIdx n) ℝ),
      HomPrimeTrDegLe n k Q ∧ H ∉ realVanishingIdeal W' ∧
      ∀ x ∈ W', MvPolynomial.eval (unpack x) H ≠ 0 → x ∈ projZeroLocus Q) ∨
    (∃ H : MvPolynomial (RealIdx n) ℝ,
      H ∉ realVanishingIdeal W' ∧
      ∀ x ∈ realZeroLocus (realVanishingIdeal W'), MvPolynomial.eval (unpack x) H ≠ 0 →
        GoodPoint (by omega : 1 ≤ k) (realZeroLocus (realVanishingIdeal W')) x) := by
  have hPC : (complexVanishingIdeal W').IsPrime := complexVanishingIdeal_isPrime hP
  have hPX : realZeroLocus (realVanishingIdeal W') ⊆ X :=
    realZeroLocus_vanishing_subset_of_projAlg hX hWX
  rcases @exists_homPrime_or_smoothChartAlgebra n k X W' hX hk hWX hWne hW_shadow hP hPC with hA | hB
  · exact Or.inl hA
  · obtain ⟨chart⟩ := hB
    refine Or.inr ⟨chart.H, chart.hH_not, fun x hx hxH => ?_⟩
    exact goodPoint_of_smoothChartAlgebra hX hk hPX chart hx hxH

end
end HodgeH3.SmoothGraph

/- -------------------------------------------------------------------------
   PART: H3_Mod4_StratificationAndMain
   ------------------------------------------------------------------------- -/

/-
Module 4: Noetherian Algebraic Stratification, Multiplicative Partition of Unity,
Backward Induction, and the Proof of `OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3_H1_R1.H3`.
-/

noncomputable section

open OMA.S_wp_hodge_conjecture
open HodgeH3.Forms HodgeH3.PolyAlg HodgeH3.AlgChart HodgeH3.DerivDichotomy HodgeH3.SmoothGraph
open Set Filter
open scoped Classical Topology BigOperators

namespace HodgeH3.Main

/- =========================================================================
   SECTION 1: SMOOTHNESS OF `extDeriv`, CONTINUITY OF FORM APPLICATION,
              AND OPEN TUBE LEMMA FOR `RankLeK`
   ========================================================================= -/

private def castFormBack {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (A : HSpace n [⋀^Fin m₂]→L[ℝ] ℂ) : HSpace n [⋀^Fin m₁]→L[ℝ] ℂ :=
  { toContinuousMultilinearMap := A.toContinuousMultilinearMap.domDomCongr (finCongr h.symm)
    map_eq_zero_of_eq' := fun v i j hv hij =>
      A.map_eq_zero_of_eq (v ∘ finCongr h.symm)
        (i := finCongr h i) (j := finCongr h j)
        (by simpa [Function.comp] using hv)
        (fun heq => hij ((finCongr h).injective heq)) }

private lemma contDiff_castFormBack {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    {ω : AmbientForm (HSpace n) m₂} (hω : ContDiff ℝ CInf ω) :
    ContDiff ℝ CInf (fun z => castFormBack h (ω z)) := by
  let Lc : (HSpace n [⋀^Fin m₂]→L[ℝ] ℂ) →L[ℝ] (HSpace n [⋀^Fin m₁]→L[ℝ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := castFormBack h
        map_add' := fun _ _ => by ext v; rfl
        map_smul' := fun _ _ => by ext v; rfl }
      1
      (fun A => by
        rw [one_mul, ContinuousAlternatingMap.opNorm_le_iff (norm_nonneg A)]
        intro v
        have h1 := A.le_opNorm (v ∘ finCongr h.symm)
        have hprod : ∏ i : Fin m₂, ‖(v ∘ finCongr h.symm) i‖ = ∏ i : Fin m₁, ‖v i‖ :=
          Equiv.prod_comp (finCongr h.symm) (fun i => ‖v i‖)
        change ‖A (v ∘ finCongr h.symm)‖ ≤ ‖A‖ * ∏ i : Fin m₁, ‖v i‖
        rwa [← hprod])
  exact Lc.contDiff.comp hω

private lemma contDiff_extDeriv {n q : ℕ} {η : AmbientForm (HSpace n) q}
    (hη : ContDiff ℝ CInf η) : ContDiff ℝ CInf (extDeriv η) := by
  have hfd : ContDiff ℝ CInf (fderiv ℝ η) := by
    rw [contDiff_infty]
    intro r
    have hle : (((r : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) ≤ CInf := WithTop.coe_le_coe.mpr le_top
    exact (hη.of_le hle).fderiv_right (by simp)
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (HSpace n) ℂ (n := q)).contDiff.comp hfd

private lemma continuous_form_pair_eval {n m : ℕ} {ω : AmbientForm (HSpace n) m}
    (hω : Continuous ω) :
    Continuous (fun p : HSpace n × (Fin m → HSpace n) => ω p.1 p.2) := by
  let bH := Module.finBasis ℝ (HSpace n)
  have hexp : (fun p : HSpace n × (Fin m → HSpace n) => ω p.1 p.2) =
      fun p => ∑ idx : Fin m → Fin (Module.finrank ℝ (HSpace n)),
        (∏ r : Fin m, ((bH.repr (p.2 r) (idx r) : ℝ) : ℂ)) * ω p.1 (fun r => bH (idx r)) := by
    funext ⟨z, v⟩
    have hvr : ∀ r : Fin m, v r = ∑ a : Fin (Module.finrank ℝ (HSpace n)), (bH.repr (v r) a) • bH a :=
      fun r => (bH.sum_repr (v r)).symm
    have hml : (ω z) v = (ω z).toMultilinearMap (fun r => ∑ a, (bH.repr (v r) a) • bH a) := by
      change (ω z).toMultilinearMap v = _
      congr 1; funext r; exact hvr r
    rw [hml, MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [MultilinearMap.map_smul_univ, Complex.real_smul, Complex.ofReal_prod]
    rfl
  rw [hexp]
  refine continuous_finsetSum _ fun idx _ => Continuous.mul ?_ ?_
  · refine continuous_finsetProd _ fun r _ => ?_
    have hcoord : Continuous (fun x : HSpace n => ((bH.repr x (idx r) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ (HSpace n)) => ℝ) (idx r)).comp
          bH.equivFun.toContinuousLinearEquiv.toContinuousLinearMap).continuous
    exact hcoord.comp ((continuous_apply r).comp continuous_snd)
  · let ev : (HSpace n [⋀^Fin m]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun A => A (fun r => bH (idx r))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        (∏ r : Fin m, ‖bH (idx r)‖)
        (fun A => by rw [mul_comm]; exact A.le_opNorm (fun r => bH (idx r)))
    exact ev.continuous.comp (hω.comp continuous_fst)

private lemma continuous_rankLeK_det {n k : ℕ}
    (s : Fin (k + 1) → Fin (2 * k)) (t : Fin (k + 1) → Fin (n + 1) × Fin (n + 1)) :
    Continuous (fun p : HSpace n × (Fin (2 * k) → HSpace n) =>
      (Matrix.of fun i j : Fin (k + 1) =>
        ∑ a : Fin (n + 1), p.2 (s i) ((t j).1, a) * p.1 (a, (t j).2)).det) := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine continuous_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))) fun σ _ =>
    Continuous.mul (continuous_const (y := ((Equiv.Perm.sign σ : ℤ) : ℂ))) ?_
  refine continuous_finsetProd (Finset.univ : Finset (Fin (k + 1))) fun i _ => ?_
  refine continuous_finsetSum (Finset.univ : Finset (Fin (n + 1))) fun a _ => Continuous.mul ?_ ?_
  · exact ((continuous_apply ((t i).1, a)).comp ((continuous_apply (s (σ i))).comp continuous_snd))
  · exact (continuous_apply (a, (t i).2)).comp continuous_fst

private lemma isOpen_small_on_rankLeK {n k : ℕ} {ω : AmbientForm (HSpace n) (2 * k)}
    (hω : Continuous ω) (δ : ℝ) :
    IsOpen {z : HSpace n | ∀ v : Fin (2 * k) → HSpace n,
      v ∈ Metric.closedBall 0 1 → RankLeK z v → ‖ω z v‖ < δ} := by
  rw [isOpen_iff_mem_nhds]
  intro z₀ hz₀
  let B : Set (Fin (2 * k) → HSpace n) := Metric.closedBall 0 1
  have hB_cpt : IsCompact B := isCompact_closedBall 0 1
  have hloc : ∀ v ∈ B, ∃ (U : Set (HSpace n)) (W : Set (Fin (2 * k) → HSpace n)),
      IsOpen U ∧ z₀ ∈ U ∧ IsOpen W ∧ v ∈ W ∧
      ∀ z ∈ U, ∀ w ∈ W, RankLeK z w → ‖ω z w‖ < δ := by
    intro v hv
    by_cases hrk : RankLeK z₀ v
    · have hlt : ‖ω z₀ v‖ < δ := hz₀ v hv hrk
      have hopen : IsOpen {p : HSpace n × (Fin (2 * k) → HSpace n) | ‖ω p.1 p.2‖ < δ} :=
        isOpen_lt (continuous_norm.comp (continuous_form_pair_eval hω)) continuous_const
      obtain ⟨U, W, hU, hW, hzU, hvW, hsub⟩ := isOpen_prod_iff.mp hopen z₀ v hlt
      exact ⟨U, W, hU, hzU, hW, hvW, fun z hz w hw _ => hsub (Set.mk_mem_prod hz hw)⟩
    · unfold RankLeK at hrk
      push Not at hrk
      obtain ⟨s, t, hdet⟩ := hrk
      have hopen : IsOpen {p : HSpace n × (Fin (2 * k) → HSpace n) |
          (Matrix.of fun i j : Fin (k + 1) =>
            ∑ a : Fin (n + 1), p.2 (s i) ((t j).1, a) * p.1 (a, (t j).2)).det ≠ 0} :=
        isOpen_ne.preimage (continuous_rankLeK_det s t)
      obtain ⟨U, W, hU, hW, hzU, hvW, hsub⟩ := isOpen_prod_iff.mp hopen z₀ v hdet
      exact ⟨U, W, hU, hzU, hW, hvW, fun z hz w hw hrk' => absurd (hrk' s t) (hsub (Set.mk_mem_prod hz hw))⟩
  choose U W hU_open hzU hW_open hvW hUW using hloc
  have hcover : B ⊆ ⋃ v : {v // v ∈ B}, W v.val v.property :=
    fun v hv => Set.mem_iUnion.mpr ⟨⟨v, hv⟩, hvW v hv⟩
  obtain ⟨s, hs⟩ := hB_cpt.elim_finite_subcover (fun v : {v // v ∈ B} => W v.val v.property)
    (fun v => hW_open v.val v.property) hcover
  let U_tot : Set (HSpace n) := ⋂ v ∈ s, U v.val v.property
  have hUtot_open : IsOpen U_tot := isOpen_biInter_finset fun v _ => hU_open v.val v.property
  have hzUtot : z₀ ∈ U_tot := Set.mem_iInter₂.mpr fun v _ => hzU v.val v.property
  refine Filter.mem_of_superset (hUtot_open.mem_nhds hzUtot) fun z hz => ?_
  intro w hw hrk
  have hw_cov := hs hw
  simp only [Set.mem_iUnion, exists_prop] at hw_cov
  obtain ⟨v, hvs, hwW⟩ := hw_cov
  exact hUW v.val v.property z (Set.mem_iInter₂.mp hz v hvs) w hwW hrk

/- =========================================================================
   SECTION 2: SHADOW CONDITION PASSES TO REAL ZARISKI CLOSURE
   ========================================================================= -/

private lemma shadow_of_realZeroLocus_vanishing {n k : ℕ} {W : Set (HSpace n)}
    (hW_shadow : ∀ l : Fin (2 * k + 1) → HSpace n →L[ℂ] ℂ,
      ∃ (e : ℕ) (P : (Fin (2 * k + 1) → Fin (e + 1)) → ℂ),
        P ∈ Metric.sphere 0 1 ∧ ∀ x ∈ W, ∑ j, P j * ∏ a, l a x ^ (j a).val = 0) :
    ∀ l : Fin (2 * k + 1) → HSpace n →L[ℂ] ℂ,
      ∃ (e : ℕ) (P : (Fin (2 * k + 1) → Fin (e + 1)) → ℂ),
        P ∈ Metric.sphere 0 1 ∧
        ∀ x ∈ realZeroLocus (realVanishingIdeal W), ∑ j, P j * ∏ a, l a x ^ (j a).val = 0 := by
  intro l
  obtain ⟨e, P, hP_sph, hW_van⟩ := hW_shadow l
  refine ⟨e, P, hP_sph, fun x hx => ?_⟩
  let L_poly : Fin (2 * k + 1) → MvPolynomial (RealIdx n) ℂ := fun a =>
    ∑ r : RealIdx n, MvPolynomial.C (l a (unpack.symm (Pi.single r 1))) * MvPolynomial.X r
  have hL_eval : ∀ (a : Fin (2 * k + 1)) (z : HSpace n),
      MvPolynomial.eval (fun r => (unpack z r : ℂ)) (L_poly a) = l a z := by
    intro a z
    have hz_exp : z = ∑ r : RealIdx n, (unpack z r) • unpack.symm (Pi.single r 1) := by
      have hu : unpack z = ∑ r : RealIdx n, (unpack z r) • Pi.single (M := fun _ : RealIdx n => ℝ) r 1 := by
        funext r0
        rw [Finset.sum_apply, Finset.sum_eq_single r0]
        · simp [Pi.single_eq_same]
        · intro r _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · intro h; exact absurd (Finset.mem_univ _) h
      calc z = unpack.symm (unpack z) := (unpack.symm_apply_apply z).symm
        _ = unpack.symm (∑ r : RealIdx n, (unpack z r) • Pi.single r 1) := congrArg unpack.symm hu
        _ = ∑ r : RealIdx n, (unpack z r) • unpack.symm (Pi.single r 1) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun r _ => map_smul _ _ _
    simp only [L_poly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    conv_rhs => rw [hz_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsm : l a ((unpack z r) • unpack.symm (Pi.single r 1)) =
        (unpack z r : ℂ) * l a (unpack.symm (Pi.single r 1)) := by
      have h1 : (unpack z r) • unpack.symm (Pi.single r 1) =
          ((unpack z r : ℂ)) • unpack.symm (Pi.single r 1) := by
        ext ij; simp [Complex.real_smul]
      rw [h1, map_smul, smul_eq_mul]
    rw [hsm, mul_comm]
  let F : MvPolynomial (RealIdx n) ℂ :=
    ∑ j : Fin (2 * k + 1) → Fin (e + 1), MvPolynomial.C (P j) * ∏ a : Fin (2 * k + 1), (L_poly a) ^ (j a).val
  have hF_eval : ∀ z : HSpace n,
      MvPolynomial.eval (fun r => (unpack z r : ℂ)) F =
        ∑ j, P j * ∏ a, l a z ^ (j a).val := by
    intro z
    simp only [F, map_sum, map_mul, MvPolynomial.eval_C, map_prod, map_pow, hL_eval]
  have hRe_mem : mvRe F ∈ realVanishingIdeal W := by
    intro z hz
    have h0 : MvPolynomial.eval (fun r => (unpack z r : ℂ)) F = 0 := by
      rw [hF_eval]; exact hW_van z hz
    rw [eval_complex_of_real_args] at h0
    have hre := congrArg Complex.re h0
    simpa using hre
  have hIm_mem : mvIm F ∈ realVanishingIdeal W := by
    intro z hz
    have h0 : MvPolynomial.eval (fun r => (unpack z r : ℂ)) F = 0 := by
      rw [hF_eval]; exact hW_van z hz
    rw [eval_complex_of_real_args] at h0
    have him := congrArg Complex.im h0
    simpa using him
  rw [← hF_eval x, eval_complex_of_real_args, hx (mvRe F) hRe_mem, hx (mvIm F) hIm_mem]
  simp

/- =========================================================================
   SECTION 3: COMPACT STRATIFICATION CHAINS & NOETHERIAN INDUCTION
   ========================================================================= -/

private lemma goodPoint_union_closed {n k : ℕ} {hk : 1 ≤ k} {M K : Set (HSpace n)} {x₀ : HSpace n}
    (hgood : GoodPoint hk M x₀) (hK : IsClosed K) (hx₀K : x₀ ∉ K) :
    GoodPoint hk (M ∪ K) x₀ := by
  obtain ⟨V, hV_open, hx₀V, hV_kill⟩ := hgood
  refine ⟨V ∩ Kᶜ, hV_open.inter hK.isOpen_compl, ⟨hx₀V, hx₀K⟩, fun ω hω => ?_⟩
  obtain ⟨η, hη_cd, hη0, hηd⟩ := hV_kill ω hω
  refine ⟨η, hη_cd, ?_, ?_⟩
  · intro z ⟨hzMK, ⟨hzV, hzKc⟩⟩
    exact hη0 z ⟨hzMK.resolve_right hzKc, hzV⟩
  · intro z ⟨hzMK, ⟨hzV, hzKc⟩⟩ v hrk
    exact hηd z ⟨hzMK.resolve_right hzKc, hzV⟩ v hrk

private structure StratChain (n k : ℕ) (hk : 1 ≤ k)
    (Ps : Finset (Ideal (MvPolynomial (Fin (n + 1)) ℂ))) (K : Set (HSpace n)) where
  L : List (Set (HSpace n))
  hne : L ≠ []
  hhead : L.head hne = K
  hlast : L.getLast hne ⊆ ⋃ Q ∈ Ps, projZeroLocus Q
  hcompact : ∀ S ∈ L, IsCompact S
  hanti : ∀ (i : ℕ) (hi : i + 1 < L.length), L[i + 1] ⊆ L[i]
  hgood : ∀ (i : ℕ) (hi : i + 1 < L.length) (x : HSpace n),
    x ∈ L[i] → x ∉ L[i + 1] → GoodPoint hk (L[i]) x

private def stratChain_single {n k : ℕ} {hk : 1 ≤ k}
    {Ps : Finset (Ideal (MvPolynomial (Fin (n + 1)) ℂ))} {K : Set (HSpace n)}
    (hKcpt : IsCompact K) (hKsub : K ⊆ ⋃ Q ∈ Ps, projZeroLocus Q) :
    StratChain n k hk Ps K where
  L := [K]
  hne := by simp
  hhead := rfl
  hlast := hKsub
  hcompact := fun S hS => by simp only [List.mem_singleton] at hS; rwa [hS]
  hanti := fun i hi => by simp at hi
  hgood := fun i hi => by simp at hi

private def stratChain_cons {n k : ℕ} {hk : 1 ≤ k}
    {Ps : Finset (Ideal (MvPolynomial (Fin (n + 1)) ℂ))} {K K' : Set (HSpace n)}
    (c : StratChain n k hk Ps K')
    (hKcpt : IsCompact K) (hsub : K' ⊆ K)
    (hgood0 : ∀ x ∈ K, x ∉ K' → GoodPoint hk K x) :
    StratChain n k hk Ps K where
  L := K :: c.L
  hne := List.cons_ne_nil K c.L
  hhead := rfl
  hlast := by
    have heq : (K :: c.L).getLast (List.cons_ne_nil K c.L) = c.L.getLast c.hne :=
      List.getLast_cons c.hne
    rw [heq]; exact c.hlast
  hcompact := fun S hS => by
    rcases List.mem_cons.mp hS with rfl | hS'
    · exact hKcpt
    · exact c.hcompact S hS'
  hanti := fun i hi => by
    cases i with
    | zero =>
      change c.L[0]'(List.length_pos_of_ne_nil c.hne) ⊆ K
      rw [← List.head_eq_getElem_zero c.hne, c.hhead]
      exact hsub
    | succ j =>
      exact c.hanti j (Nat.lt_of_succ_lt_succ hi)
  hgood := fun i hi x hx1 hx2 => by
    cases i with
    | zero =>
      change GoodPoint hk K x
      have h0 : c.L[0]'(List.length_pos_of_ne_nil c.hne) = K' := by
        rw [← List.head_eq_getElem_zero c.hne, c.hhead]
      exact hgood0 x hx1 (by rwa [← h0])
    | succ j =>
      exact c.hgood j (Nat.lt_of_succ_lt_succ hi) x hx1 hx2

private def stratChain_union {n k : ℕ} {hk : 1 ≤ k}
    {Ps₁ Ps₂ : Finset (Ideal (MvPolynomial (Fin (n + 1)) ℂ))} {K₁ K₂ : Set (HSpace n)}
    (c₁ : StratChain n k hk Ps₁ K₁) (c₂ : StratChain n k hk Ps₂ K₂) :
    StratChain n k hk (Ps₁ ∪ Ps₂) (K₁ ∪ K₂) := by
  let E₁ : Set (HSpace n) := c₁.L.getLast c₁.hne
  have hE₁_cpt : IsCompact E₁ := c₁.hcompact E₁ (List.getLast_mem c₁.hne)
  have hK₂_cpt : IsCompact K₂ := by rw [← c₂.hhead]; exact c₂.hcompact _ (List.head_mem c₂.hne)
  let L₁ := c₁.L.map (· ∪ K₂)
  let L₂ := c₂.L.map (· ∪ E₁)
  have hL₁_ne : L₁ ≠ [] := by simp [L₁, c₁.hne]
  have hL₂_ne : L₂ ≠ [] := by simp [L₂, c₂.hne]
  have hL_ne : L₁ ++ L₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hL₁_ne L₂
  have hlen₁ : L₁.length = c₁.L.length := List.length_map _
  have hlen₂ : L₂.length = c₂.L.length := List.length_map _
  have hlen_app : (L₁ ++ L₂).length = c₁.L.length + c₂.L.length := by
    rw [List.length_append, hlen₁, hlen₂]
  have hpos₁ : 0 < c₁.L.length := List.length_pos_of_ne_nil c₁.hne
  have hpos₂ : 0 < c₂.L.length := List.length_pos_of_ne_nil c₂.hne
  refine
    { L := L₁ ++ L₂
      hne := hL_ne
      hhead := by
        rw [List.head_append_of_ne_nil hL₁_ne]
        simp only [L₁, List.head_map, c₁.hhead]
      hlast := by
        rw [List.getLast_append_of_ne_nil hL_ne hL₂_ne]
        simp only [L₂, List.getLast_map]
        intro x hx
        rcases hx with hx2 | hx1
        · have := c₂.hlast hx2
          simp only [Set.mem_iUnion, exists_prop] at this ⊢
          obtain ⟨Q, hQ, hxQ⟩ := this
          exact ⟨Q, Finset.mem_union_right _ hQ, hxQ⟩
        · have := c₁.hlast hx1
          simp only [Set.mem_iUnion, exists_prop] at this ⊢
          obtain ⟨Q, hQ, hxQ⟩ := this
          exact ⟨Q, Finset.mem_union_left _ hQ, hxQ⟩
      hcompact := fun S hS => by
        rcases List.mem_append.mp hS with h1 | h2
        · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp h1
          exact (c₁.hcompact A hA).union hK₂_cpt
        · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp h2
          exact (c₂.hcompact B hB).union hE₁_cpt
      hanti := fun i hi => by
        by_cases h1 : i + 1 < L₁.length
        · have h0 : i < L₁.length := Nat.lt_of_succ_lt h1
          rw [List.getElem_append_left h0, List.getElem_append_left h1]
          simp only [L₁, List.getElem_map]
          exact Set.union_subset_union_left K₂ (c₁.hanti i (by omega))
        · by_cases h2 : i < L₁.length
          · have hi_eq : i = c₁.L.length - 1 := by omega
            have hi1_eq : i + 1 - L₁.length = 0 := by omega
            rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
            simp only [L₁, L₂, List.getElem_map]
            have hlast_eq : c₁.L[i]'(by omega) = E₁ := by
              have := List.getLast_eq_getElem c₁.hne
              simpa [E₁, hi_eq] using this.symm
            have hfirst_eq : c₂.L[i + 1 - L₁.length]'(by omega) = K₂ := by
              have := List.head_eq_getElem_zero c₂.hne
              simpa [c₂.hhead, hi1_eq] using this.symm
            rw [hlast_eq, hfirst_eq, Set.union_comm]
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            simp only [L₂, List.getElem_map]
            have hj : i + 1 - L₁.length = (i - L₁.length) + 1 := by omega
            simp_rw [hj]
            exact Set.union_subset_union_left E₁ (c₂.hanti (i - L₁.length) (by omega))
      hgood := fun i hi x hx1 hx2 => by
        by_cases h1 : i + 1 < L₁.length
        · have h0 : i < L₁.length := Nat.lt_of_succ_lt h1
          rw [List.getElem_append_left h0] at hx1 ⊢
          rw [List.getElem_append_left h1] at hx2
          simp only [L₁, List.getElem_map] at hx1 hx2 ⊢
          have hxK₂ : x ∉ K₂ := fun h => hx2 (Or.inr h)
          have hxc1 : x ∈ c₁.L[i]'(by omega) := hx1.resolve_right hxK₂
          have hxc2 : x ∉ c₁.L[i + 1]'(by omega) := fun h => hx2 (Or.inl h)
          exact goodPoint_union_closed (c₁.hgood i (by omega) x hxc1 hxc2) hK₂_cpt.isClosed hxK₂
        · by_cases h2 : i < L₁.length
          · have hi_eq : i = c₁.L.length - 1 := by omega
            have hi1_eq : i + 1 - L₁.length = 0 := by omega
            rw [List.getElem_append_left h2] at hx1
            rw [List.getElem_append_right (by omega)] at hx2
            simp only [L₁, L₂, List.getElem_map] at hx1 hx2
            have hlast_eq : c₁.L[i]'(by omega) = E₁ := by
              have := List.getLast_eq_getElem c₁.hne
              simpa [E₁, hi_eq] using this.symm
            have hfirst_eq : c₂.L[i + 1 - L₁.length]'(by omega) = K₂ := by
              have := List.head_eq_getElem_zero c₂.hne
              simpa [c₂.hhead, hi1_eq] using this.symm
            rw [hlast_eq] at hx1; rw [hfirst_eq, Set.union_comm] at hx2
            exact absurd hx1 hx2
          · rw [List.getElem_append_right (by omega)] at hx1 ⊢
            rw [List.getElem_append_right (by omega)] at hx2
            simp only [L₂, List.getElem_map] at hx1 hx2 ⊢
            have h_idx : c₂.L[i + 1 - L₁.length]'(by omega) = c₂.L[(i - L₁.length) + 1]'(by omega) := by
              congr 1; omega
            have hxE₁ : x ∉ E₁ := fun h => hx2 (Or.inr h)
            have hxc1 : x ∈ c₂.L[i - L₁.length]'(by omega) := hx1.resolve_right hxE₁
            have hxc2 : x ∉ c₂.L[(i - L₁.length) + 1]'(by omega) := fun h =>
              hx2 (Or.inl (by rw [h_idx]; exact h))
            exact goodPoint_union_closed (c₂.hgood (i - L₁.length) (by omega) x hxc1 hxc2)
              hE₁_cpt.isClosed hxE₁ }

private lemma stratChain_biUnion_finset {n k : ℕ} {hk : 1 ≤ k}
    {ι : Type*} (s : Finset ι) (K : ι → Set (HSpace n))
    (hK : ∀ i ∈ s, ∃ Ps : Finset (Ideal (MvPolynomial (Fin (n + 1)) ℂ)),
      (∀ Q ∈ Ps, HomPrimeTrDegLe n k Q) ∧ Nonempty (StratChain n k hk Ps (K i))) :
    ∃ Ps : Finset (Ideal (MvPolynomial (Fin (n + 1)) ℂ)),
      (∀ Q ∈ Ps, HomPrimeTrDegLe n k Q) ∧
      Nonempty (StratChain n k hk Ps (⋃ i ∈ s, K i)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact ⟨∅, fun _ h => by simp at h, ⟨stratChain_single isCompact_empty (by simp)⟩⟩
  | @insert a s ha ih =>
    obtain ⟨Ps₁, hPs₁, ⟨c₁⟩⟩ := hK a (Finset.mem_insert_self a s)
    obtain ⟨Ps₂, hPs₂, ⟨c₂⟩⟩ := ih (fun i hi => hK i (Finset.mem_insert_of_mem hi))
    refine ⟨Ps₁ ∪ Ps₂, fun Q hQ => ?_, ?_⟩
    · rcases Finset.mem_union.mp hQ with h1 | h2
      · exact hPs₁ Q h1
      · exact hPs₂ Q h2
    · have hun : (⋃ i ∈ insert a s, K i) = K a ∪ ⋃ i ∈ s, K i := by
        ext x; simp
      rw [hun]
      exact ⟨stratChain_union c₁ c₂⟩

private lemma realZeroLocus_sup_span_singleton {n : ℕ}
    (I : Ideal (MvPolynomial (RealIdx n) ℝ)) (H : MvPolynomial (RealIdx n) ℝ) :
    realZeroLocus (I ⊔ Ideal.span {H}) =
      realZeroLocus I ∩ {x : HSpace n | MvPolynomial.eval (unpack x) H = 0} := by
  ext x
  constructor
  · intro hx
    refine ⟨fun f hf => hx f (Ideal.mem_sup_left hf), ?_⟩
    exact hx H (Ideal.mem_sup_right (Ideal.subset_span rfl))
  · rintro ⟨hxI, hxH⟩ f hf
    change MvPolynomial.eval (unpack x) H = 0 at hxH
    rw [Submodule.mem_sup] at hf
    obtain ⟨a, ha, b, hb, rfl⟩ := hf
    rw [Ideal.mem_span_singleton] at hb
    obtain ⟨c, rfl⟩ := hb
    simp only [map_add, map_mul, hxI a ha, hxH, zero_mul, add_zero]

private lemma exists_stratChain {n k : ℕ} {X : Set (HSpace n)}
    (hX : ProjAlg n X) (hk : 2 ≤ k)
    (I : Ideal (MvPolynomial (RealIdx n) ℝ))
    (hIX : realZeroLocus I ⊆ X)
    (hshadow : ∀ l : Fin (2 * k + 1) → HSpace n →L[ℂ] ℂ,
      ∃ (e : ℕ) (P : (Fin (2 * k + 1) → Fin (e + 1)) → ℂ),
        P ∈ Metric.sphere 0 1 ∧ ∀ x ∈ realZeroLocus I, ∑ j, P j * ∏ a, l a x ^ (j a).val = 0) :
    ∃ Ps : Finset (Ideal (MvPolynomial (Fin (n + 1)) ℂ)),
      (∀ Q ∈ Ps, HomPrimeTrDegLe n k Q) ∧
      Nonempty (StratChain n k (by omega : 1 ≤ k) Ps (realZeroLocus I)) := by
  have hX_cpt : IsCompact X := projective_compact hX
  revert hIX hshadow
  refine WellFounded.induction (r := (· > ·))
    (C := fun I : Ideal (MvPolynomial (RealIdx n) ℝ) =>
      realZeroLocus I ⊆ X →
      (∀ l : Fin (2 * k + 1) → HSpace n →L[ℂ] ℂ,
        ∃ (e : ℕ) (P : (Fin (2 * k + 1) → Fin (e + 1)) → ℂ),
          P ∈ Metric.sphere 0 1 ∧ ∀ x ∈ realZeroLocus I, ∑ j, P j * ∏ a, l a x ^ (j a).val = 0) →
      ∃ Ps : Finset (Ideal (MvPolynomial (Fin (n + 1)) ℂ)),
        (∀ Q ∈ Ps, HomPrimeTrDegLe n k Q) ∧
        Nonempty (StratChain n k (by omega : 1 ≤ k) Ps (realZeroLocus I)))
    wellFounded_gt I ?_
  · intro I ih hIX hshadow
    let K := realZeroLocus I
    have hK_cpt : IsCompact K := hX_cpt.of_isClosed_subset (isClosed_realZeroLocus I) hIX
    by_cases hKne : K.Nonempty
    · let J := realVanishingIdeal K
      have hIJ : I ≤ J := fun f hf x hx => hx f hf
      have hJK : realZeroLocus J = K := by
        ext x; constructor
        · intro hx f hf; exact hx f (hIJ hf)
        · intro hx f hf; exact hf x hx
      by_cases hEq : I = J
      · by_cases hPrime : I.IsPrime
        · have hP_van : (realVanishingIdeal K).IsPrime := by change J.IsPrime; rwa [← hEq]
          rcases prime_dichotomy hX hk hIX hKne hshadow hP_van with
            ⟨Q, H, hQ, hHnot, hHsub⟩ | ⟨H, hHnot, hHgood⟩
          · have hHnotI : H ∉ I := by rwa [hEq]
            let I' := I ⊔ Ideal.span {H}
            have hlt : I < I' := lt_of_le_of_ne le_sup_left fun heq =>
              hHnotI (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))
            have hI'sub : realZeroLocus I' ⊆ K := fun x hx f hf => hx f (Ideal.mem_sup_left hf)
            have hI'sh : ∀ l : Fin (2 * k + 1) → HSpace n →L[ℂ] ℂ,
                ∃ (e : ℕ) (P : (Fin (2 * k + 1) → Fin (e + 1)) → ℂ),
                  P ∈ Metric.sphere 0 1 ∧ ∀ x ∈ realZeroLocus I', ∑ j, P j * ∏ a, l a x ^ (j a).val = 0 := by
              intro l
              obtain ⟨e, P, hPs, hvan⟩ := hshadow l
              exact ⟨e, P, hPs, fun x hx => hvan x (hI'sub hx)⟩
            obtain ⟨Ps', hPs', ⟨c'⟩⟩ := ih I' hlt (hI'sub.trans hIX) hI'sh
            let KQ := K ∩ projZeroLocus Q
            have hQ_cpt : IsCompact (projZeroLocus Q) :=
              projective_compact (projAlg_projZeroLocus hQ.2.1)
            have hKQ_cpt : IsCompact KQ := hK_cpt.inter_right hQ_cpt.isClosed
            let cQ : StratChain n k (by omega : 1 ≤ k) {Q} KQ :=
              stratChain_single hKQ_cpt (fun x hx => Set.mem_biUnion (Finset.mem_singleton_self Q) hx.2)
            have hun : K = realZeroLocus I' ∪ KQ := by
              ext x; rw [realZeroLocus_sup_span_singleton]
              constructor
              · intro hx
                by_cases hH0 : MvPolynomial.eval (unpack x) H = 0
                · exact Or.inl ⟨hx, hH0⟩
                · exact Or.inr ⟨hx, hHsub x hx hH0⟩
              · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
            refine ⟨Ps' ∪ {Q}, fun R hR => ?_, ?_⟩
            · rcases Finset.mem_union.mp hR with h1 | h2
              · exact hPs' R h1
              · rw [Finset.mem_singleton.mp h2]; exact hQ
            · change Nonempty (StratChain n k _ (Ps' ∪ {Q}) K)
              rw [hun]
              exact ⟨stratChain_union c' cQ⟩
          · have hHnotI : H ∉ I := by rwa [hEq]
            let I' := I ⊔ Ideal.span {H}
            have hlt : I < I' := lt_of_le_of_ne le_sup_left fun heq =>
              hHnotI (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))
            have hI'sub : realZeroLocus I' ⊆ K := fun x hx f hf => hx f (Ideal.mem_sup_left hf)
            have hI'sh : ∀ l : Fin (2 * k + 1) → HSpace n →L[ℂ] ℂ,
                ∃ (e : ℕ) (P : (Fin (2 * k + 1) → Fin (e + 1)) → ℂ),
                  P ∈ Metric.sphere 0 1 ∧ ∀ x ∈ realZeroLocus I', ∑ j, P j * ∏ a, l a x ^ (j a).val = 0 := by
              intro l
              obtain ⟨e, P, hPs, hvan⟩ := hshadow l
              exact ⟨e, P, hPs, fun x hx => hvan x (hI'sub hx)⟩
            obtain ⟨Ps', hPs', ⟨c'⟩⟩ := ih I' hlt (hI'sub.trans hIX) hI'sh
            refine ⟨Ps', hPs', ⟨stratChain_cons c' hK_cpt hI'sub fun x hx hxnot => ?_⟩⟩
            have hHne : MvPolynomial.eval (unpack x) H ≠ 0 := fun h0 =>
              hxnot (by rw [realZeroLocus_sup_span_singleton]; exact ⟨hx, h0⟩)
            have hgood_x := hHgood x (by rwa [hJK]) hHne
            rwa [hJK] at hgood_x
        · -- `I` is not prime: split along its finitely many minimal primes!
          have hMfin : I.minimalPrimes.Finite :=
            Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (RealIdx n) ℝ) I
          let Mf : Finset (Ideal (MvPolynomial (RealIdx n) ℝ)) := hMfin.toFinset
          have hM_cov : K = ⋃ P ∈ Mf, realZeroLocus P := by
            ext x; constructor
            · intro hx
              let mx : Ideal (MvPolynomial (RealIdx n) ℝ) :=
                RingHom.ker (MvPolynomial.eval (unpack x))
              have hmx_prime : mx.IsPrime := by
                rw [Ideal.isPrime_iff]
                refine ⟨fun h1 => ?_, fun {a b} hab => ?_⟩
                · have h1m : (1 : MvPolynomial (RealIdx n) ℝ) ∈ mx := h1.symm ▸ Submodule.mem_top
                  have h0 : MvPolynomial.eval (unpack x) (1 : MvPolynomial (RealIdx n) ℝ) = 0 := h1m
                  simp at h0
                · have : MvPolynomial.eval (unpack x) (a * b) = 0 := hab
                  rw [map_mul, mul_eq_zero] at this
                  exact this
              have hI_mx : I ≤ mx := fun f hf => hx f hf
              obtain ⟨P, hPmp, hPmx⟩ := @Ideal.exists_minimalPrimes_le _ _ I mx hmx_prime hI_mx
              exact Set.mem_biUnion (hMfin.mem_toFinset.mpr hPmp) fun f hf => hPmx hf
            · intro hx
              simp only [Set.mem_iUnion, exists_prop] at hx
              obtain ⟨P, hP, hxP⟩ := hx
              have hPmp := hMfin.mem_toFinset.mp hP
              exact fun f hf => hxP f (hPmp.1.2 hf)
          have hsub_each : ∀ P ∈ Mf,
              ∃ Ps : Finset (Ideal (MvPolynomial (Fin (n + 1)) ℂ)),
                (∀ Q ∈ Ps, HomPrimeTrDegLe n k Q) ∧
                Nonempty (StratChain n k (by omega : 1 ≤ k) Ps (realZeroLocus P)) := by
            intro P hP
            have hPmp := hMfin.mem_toFinset.mp hP
            have hlt : I < P := lt_of_le_of_ne hPmp.1.2 fun heq => hPrime (heq ▸ hPmp.1.1)
            have hPsub : realZeroLocus P ⊆ K := fun x hx f hf => hx f (hPmp.1.2 hf)
            have hPsh : ∀ l : Fin (2 * k + 1) → HSpace n →L[ℂ] ℂ,
                ∃ (e : ℕ) (P' : (Fin (2 * k + 1) → Fin (e + 1)) → ℂ),
                  P' ∈ Metric.sphere 0 1 ∧ ∀ x ∈ realZeroLocus P, ∑ j, P' j * ∏ a, l a x ^ (j a).val = 0 := by
              intro l
              obtain ⟨e, P', hPs, hvan⟩ := hshadow l
              exact ⟨e, P', hPs, fun x hx => hvan x (hPsub hx)⟩
            exact ih P hlt (hPsub.trans hIX) hPsh
          obtain ⟨Ps, hPs, ⟨c⟩⟩ := stratChain_biUnion_finset Mf realZeroLocus hsub_each
          refine ⟨Ps, hPs, ?_⟩
          change Nonempty (StratChain n k _ Ps K)
          rw [hM_cov]; exact ⟨c⟩
      · have hlt : I < J := lt_of_le_of_ne hIJ hEq
        obtain ⟨Ps, hPs, ⟨c⟩⟩ := ih J hlt (by rwa [hJK]) (by rwa [hJK])
        refine ⟨Ps, hPs, ?_⟩
        change Nonempty (StratChain n k _ Ps K)
        rw [← hJK]; exact ⟨c⟩
    · have hKemp : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
      refine ⟨∅, fun _ h => by simp at h, ?_⟩
      change Nonempty (StratChain n k _ ∅ K)
      rw [hKemp]
      exact ⟨stratChain_single isCompact_empty (by simp)⟩

/- =========================================================================
   SECTION 4: MULTIPLICATIVE PARTITION OF UNITY & BACKWARD INDUCTION
   ========================================================================= -/

private lemma mult_pou_sum {n : ℕ} (ψ : ℕ → HSpace n → ℝ) (m : ℕ) (x : HSpace n) :
    ∑ j ∈ Finset.range m, (ψ j x * ∏ r ∈ Finset.range j, (1 - ψ r x)) =
      1 - ∏ j ∈ Finset.range m, (1 - ψ j x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.prod_range_succ]
    ring

private lemma prod_one_sub_mem_Icc {n : ℕ} {ψ : ℕ → HSpace n → ℝ}
    (hψ : ∀ j x, 0 ≤ ψ j x ∧ ψ j x ≤ 1) (m : ℕ) (x : HSpace n) :
    0 ≤ ∏ j ∈ Finset.range m, (1 - ψ j x) ∧ ∏ j ∈ Finset.range m, (1 - ψ j x) ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg fun j _ => by linarith [(hψ j x).2]
  · exact Finset.prod_le_one (fun j _ => by linarith [(hψ j x).2]) (fun j _ => by linarith [(hψ j x).1])

private lemma extDeriv_finset_sum {n q : ℕ} {ι : Type*} (s : Finset ι)
    (η : ι → AmbientForm (HSpace n) q) (z : HSpace n)
    (hdiff : ∀ j ∈ s, DifferentiableAt ℝ (η j) z) :
    extDeriv (fun y => ∑ j ∈ s, η j y) z = ∑ j ∈ s, extDeriv (η j) z := by
  have hfd : HasFDerivAt (fun y => ∑ j ∈ s, η j y) (∑ j ∈ s, fderiv ℝ (η j) z) z :=
    HasFDerivAt.fun_sum fun j hj => (hdiff j hj).hasFDerivAt
  ext v
  rw [extDeriv, hfd.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp only [ContinuousAlternatingMap.sum_apply, extDeriv,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    sum_apply, Finset.smul_sum]
  rw [Finset.sum_comm]

private lemma extDeriv_zero_of_not_mem_tsupport {n q : ℕ}
    {χ : HSpace n → ℝ} {η : AmbientForm (HSpace n) q} {z : HSpace n}
    (hz : z ∉ tsupport χ) :
    extDeriv (fun y => (χ y : ℂ) • η y) z = 0 := by
  have hopen : IsOpen (tsupport χ)ᶜ := (isClosed_tsupport χ).isOpen_compl
  have hev : (fun y => (χ y : ℂ) • η y) =ᶠ[𝓝 z] (fun _ => (0 : HSpace n [⋀^Fin q]→L[ℝ] ℂ)) := by
    filter_upwards [hopen.mem_nhds hz] with y hy
    have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
    ext v; simp [hχ0]
  rw [extDeriv, hev.fderiv_eq, fderiv_const_apply]
  ext v
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

private lemma backward_kill_stratChain {n k : ℕ} (hk : 2 ≤ k)
    {Ps : Finset (Ideal (MvPolynomial (Fin (n + 1)) ℂ))} {K : Set (HSpace n)}
    (c : StratChain n k (by omega : 1 ≤ k) Ps K)
    {β : AmbientForm (HSpace n) (2 * k)} (hβ : ContDiff ℝ CInf β)
    {V_Y : Set (HSpace n)} (hVY_open : IsOpen V_Y)
    (hVY_sub : c.L.getLast c.hne ⊆ V_Y) (hβ0 : ∀ x ∈ V_Y, β x = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (η : AmbientForm (HSpace n) (2 * k - 1)),
      ContDiff ℝ CInf η ∧
      ∀ x ∈ K, ∀ v : Fin (2 * k) → HSpace n, v ∈ Metric.closedBall 0 1 → RankLeK x v →
        ‖β x v - extDeriv η x (v ∘ Fin.cast (by omega : (2 * k - 1) + 1 = 2 * k))‖ < δ := by
  have h2k : (2 * k - 1) + 1 = 2 * k := by omega
  have hind : ∀ (d : ℕ) (hd : d < c.L.length),
      ∃ (η : AmbientForm (HSpace n) (2 * k - 1)) (V : Set (HSpace n)),
        ContDiff ℝ CInf η ∧ IsOpen V ∧ c.L[c.L.length - 1 - d]'(by omega) ⊆ V ∧
        ∀ z ∈ V, ∀ v : Fin (2 * k) → HSpace n, v ∈ Metric.closedBall 0 1 → RankLeK z v →
          ‖β z v - extDeriv η z (v ∘ Fin.cast h2k)‖ < δ := by
    intro d
    induction d with
    | zero =>
      intro hlen
      refine ⟨0, V_Y, contDiff_const, hVY_open, ?_, ?_⟩
      · have hlast_eq : c.L[c.L.length - 1 - 0]'(by omega) = c.L.getLast c.hne := by
          simpa using (List.getLast_eq_getElem c.hne).symm
        rw [hlast_eq]; exact hVY_sub
      · intro z hz v _ _
        have hd0 : extDeriv (0 : AmbientForm (HSpace n) (2 * k - 1)) z = 0 := by
          ext w
          rw [extDeriv]
          have hfd0 : fderiv ℝ (0 : AmbientForm (HSpace n) (2 * k - 1)) z = 0 :=
            fderiv_const_apply (0 : HSpace n [⋀^Fin (2 * k - 1)]→L[ℝ] ℂ)
          rw [hfd0, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
          simp
        rw [hβ0 z hz, hd0]; simpa using hδ
    | succ d ih =>
      intro hd1
      obtain ⟨η_prev, V_prev, hηp_cd, hVp_open, hVp_sub, hVp_bd⟩ := ih (by omega)
      let i := c.L.length - 1 - (d + 1)
      have hi_lt : i + 1 < c.L.length := by omega
      have hi1_eq : i + 1 = c.L.length - 1 - d := by omega
      let L_cur : Set (HSpace n) := c.L[i]'(by omega)
      let L_nxt : Set (HSpace n) := c.L[i + 1]'hi_lt
      have hLnxt_sub : L_nxt ⊆ V_prev := by
        simpa [L_nxt, hi1_eq] using hVp_sub
      let ω_prev : AmbientForm (HSpace n) (2 * k) :=
        fun z => β z - castFormBack h2k.symm (extDeriv η_prev z)
      have hωp_cd : ContDiff ℝ CInf ω_prev :=
        hβ.sub (contDiff_castFormBack h2k.symm (contDiff_extDeriv hηp_cd))
      have hωp_eval : ∀ z v, ω_prev z v = β z v - extDeriv η_prev z (v ∘ Fin.cast h2k) := by
        intro z v; rfl
      let C_cpt : Set (HSpace n) := L_cur \ V_prev
      have hC_cpt : IsCompact C_cpt :=
        (c.hcompact L_cur (List.getElem_mem (by omega))).diff hVp_open
      have hloc_kill : ∀ x ∈ C_cpt,
          ∃ (W U : Set (HSpace n)) (ψ : HSpace n → ℝ) (η_x : AmbientForm (HSpace n) (2 * k - 1)),
            IsOpen W ∧ x ∈ W ∧ IsOpen U ∧ W ⊆ U ∧
            ContDiff ℝ CInf ψ ∧ (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) ∧
            (∀ y ∈ W, ψ y = 1) ∧ tsupport ψ ⊆ U ∧
            ContDiff ℝ CInf η_x ∧
            (∀ z ∈ L_cur ∩ U, η_x z = 0) ∧
            (∀ z ∈ L_cur ∩ U, ∀ v : Fin (2 * k) → HSpace n, RankLeK z v →
              extDeriv η_x z (v ∘ Fin.cast h2k) = ω_prev z v) := by
        intro x ⟨hxL, hxV⟩
        have hxNotNxt : x ∉ L_nxt := fun h => hxV (hLnxt_sub h)
        obtain ⟨U, hU_open, hxU, hU_kill⟩ := c.hgood i hi_lt x hxL hxNotNxt
        obtain ⟨W, ψ, hW_open, hxW, hWU, hψ_cd, hψ01, hψ1, hψ_supp⟩ :=
          exists_smoothBump_in_open hU_open hxU
        obtain ⟨η_x, hηx_cd, hηx0, hηxd⟩ := hU_kill ω_prev hωp_cd
        exact ⟨W, U, ψ, η_x, hW_open, hxW, hU_open, hWU, hψ_cd, hψ01, hψ1, hψ_supp,
          hηx_cd, hηx0, hηxd⟩
      choose W_f U_f ψ_f η_f hW_open hxW hU_open hWU hψ_cd hψ01 hψ1 hψ_supp hηf_cd hηf0 hηfd using hloc_kill
      have hcov : C_cpt ⊆ ⋃ x : {x // x ∈ C_cpt}, W_f x.val x.property :=
        fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxW x hx⟩
      obtain ⟨s, hs⟩ := hC_cpt.elim_finite_subcover (fun x : {x // x ∈ C_cpt} => W_f x.val x.property)
        (fun x => hW_open x.val x.property) hcov
      let m := s.card
      let eIdx : Fin m ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
      let ψ_seq : ℕ → HSpace n → ℝ := fun j y =>
        if hj : j < m then ψ_f (eIdx ⟨j, hj⟩).val.val (eIdx ⟨j, hj⟩).val.property y else 0
      let η_seq : ℕ → AmbientForm (HSpace n) (2 * k - 1) := fun j y =>
        if hj : j < m then η_f (eIdx ⟨j, hj⟩).val.val (eIdx ⟨j, hj⟩).val.property y else 0
      let χ_seq : ℕ → HSpace n → ℝ := fun j y =>
        ψ_seq j y * ∏ r ∈ Finset.range j, (1 - ψ_seq r y)
      have hψ_seq_cd : ∀ j, ContDiff ℝ CInf (ψ_seq j) := by
        intro j; by_cases hj : j < m
        · simp only [ψ_seq, dif_pos hj]; exact hψ_cd _ _
        · simp only [ψ_seq, dif_neg hj]; exact contDiff_const
      have hψ_seq_01 : ∀ j y, 0 ≤ ψ_seq j y ∧ ψ_seq j y ≤ 1 := by
        intro j y; by_cases hj : j < m
        · simp only [ψ_seq, dif_pos hj]; exact hψ01 _ _ y
        · simp only [ψ_seq, dif_neg hj]; exact ⟨le_rfl, zero_le_one⟩
      have hη_seq_cd : ∀ j, ContDiff ℝ CInf (η_seq j) := by
        intro j; by_cases hj : j < m
        · simp only [η_seq, dif_pos hj]; exact hηf_cd _ _
        · simp only [η_seq, dif_neg hj]; exact contDiff_const
      have hχ_seq_cd : ∀ j, ContDiff ℝ CInf (χ_seq j) := by
        intro j
        have hprod_cd : ∀ t : ℕ, ContDiff ℝ CInf (fun y => ∏ r ∈ Finset.range t, (1 - ψ_seq r y)) := by
          intro t
          induction t with
          | zero => simpa using contDiff_const
          | succ t ih =>
            have heq : (fun y => ∏ r ∈ Finset.range (t + 1), (1 - ψ_seq r y)) =
                fun y => (∏ r ∈ Finset.range t, (1 - ψ_seq r y)) * (1 - ψ_seq t y) :=
              funext fun y => Finset.prod_range_succ _ t
            rw [heq]
            exact ih.mul (contDiff_const.sub (hψ_seq_cd t))
        exact (hψ_seq_cd j).mul (hprod_cd j)
      let η_step : AmbientForm (HSpace n) (2 * k - 1) :=
        fun y => ∑ j ∈ Finset.range m, (χ_seq j y : ℂ) • η_seq j y
      let η_new : AmbientForm (HSpace n) (2 * k - 1) := fun y => η_prev y + η_step y
      have hη_step_cd : ContDiff ℝ CInf η_step :=
        ContDiff.sum fun j _ => (Complex.ofRealCLM.contDiff.comp (hχ_seq_cd j)).smul (hη_seq_cd j)
      have hη_new_cd : ContDiff ℝ CInf η_new := hηp_cd.add hη_step_cd
      let ω_new : AmbientForm (HSpace n) (2 * k) :=
        fun z => β z - castFormBack h2k.symm (extDeriv η_new z)
      have hω_new_cont : Continuous ω_new :=
        (hβ.sub (contDiff_castFormBack h2k.symm (contDiff_extDeriv hη_new_cd))).continuous
      have hL_cur_bd : ∀ z ∈ L_cur, ∀ v : Fin (2 * k) → HSpace n,
          v ∈ Metric.closedBall 0 1 → RankLeK z v → ‖ω_new z v‖ < δ := by
        intro z hzL v hv hrk
        have hd_add : extDeriv η_new z = extDeriv η_prev z + extDeriv η_step z := by
          have hfd : HasFDerivAt η_new (fderiv ℝ η_prev z + fderiv ℝ η_step z) z :=
            ((hηp_cd.differentiable cInf_ne_zero).differentiableAt.hasFDerivAt).add
              ((hη_step_cd.differentiable cInf_ne_zero).differentiableAt.hasFDerivAt)
          ext w
          rw [extDeriv, hfd.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
          simp only [ContinuousAlternatingMap.add_apply, extDeriv,
            ContinuousAlternatingMap.alternatizeUncurryFin_apply,
            add_apply, smul_add, Finset.sum_add_distrib]
        have hd_step : extDeriv η_step z (v ∘ Fin.cast h2k) =
            ((∑ j ∈ Finset.range m, χ_seq j z : ℝ) : ℂ) * ω_prev z v := by
          rw [extDeriv_finset_sum (Finset.range m) (fun j y => (χ_seq j y : ℂ) • η_seq j y) z
            (fun j _ => ((Complex.ofRealCLM.contDiff.comp (hχ_seq_cd j)).smul
              (hη_seq_cd j)).differentiable cInf_ne_zero |>.differentiableAt)]
          rw [ContinuousAlternatingMap.sum_apply, Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j < m := Finset.mem_range.mp hj
          let xj := (eIdx ⟨j, hjm⟩).val
          by_cases hzU : z ∈ U_f xj.val xj.property
          · have hη0_j : η_seq j z = 0 := by
              simp only [η_seq, dif_pos hjm]; exact hηf0 xj.val xj.property z ⟨hzL, hzU⟩
            rw [extDeriv_real_smul_of_zero
              ((hχ_seq_cd j).differentiable cInf_ne_zero).differentiableAt
              ((hη_seq_cd j).differentiable cInf_ne_zero).differentiableAt hη0_j]
            change (χ_seq j z : ℂ) * extDeriv (η_seq j) z (v ∘ Fin.cast h2k) = _
            have hηeq : η_seq j = η_f xj.val xj.property := by
              funext y; simp only [η_seq, dif_pos hjm]; rfl
            rw [hηeq, hηfd xj.val xj.property z ⟨hzL, hzU⟩ v hrk]
          · have hts : tsupport (χ_seq j) ⊆ U_f xj.val xj.property := by
              have h1 : tsupport (χ_seq j) ⊆ tsupport (ψ_seq j) := tsupport_mul_subset_left
              have h2 : ψ_seq j = ψ_f xj.val xj.property := by
                funext y; simp only [ψ_seq, dif_pos hjm]; rfl
              rw [h2] at h1
              exact h1.trans (hψ_supp xj.val xj.property)
            have hz_not : z ∉ tsupport (χ_seq j) := fun h => hzU (hts h)
            have hχ0 : χ_seq j z = 0 := image_eq_zero_of_notMem_tsupport hz_not
            rw [extDeriv_zero_of_not_mem_tsupport hz_not, hχ0]
            simp
        have hω_new_val : ω_new z v = ((∏ j ∈ Finset.range m, (1 - ψ_seq j z) : ℝ) : ℂ) * ω_prev z v := by
          change β z v - extDeriv η_new z (v ∘ Fin.cast h2k) = _
          rw [hd_add, ContinuousAlternatingMap.add_apply, hd_step, mult_pou_sum ψ_seq m z]
          have hsub : β z v - (extDeriv η_prev z (v ∘ Fin.cast h2k) +
              (((1 - ∏ j ∈ Finset.range m, (1 - ψ_seq j z) : ℝ) : ℂ) * ω_prev z v)) =
              ω_prev z v - (((1 - ∏ j ∈ Finset.range m, (1 - ψ_seq j z) : ℝ) : ℂ) * ω_prev z v) := by
            rw [hωp_eval]; ring
          rw [hsub, Complex.ofReal_sub, Complex.ofReal_one]
          ring
        rw [hω_new_val, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hprod_01 := prod_one_sub_mem_Icc hψ_seq_01 m z
        rw [abs_of_nonneg hprod_01.1]
        by_cases hzV : z ∈ V_prev
        · have hprev : ‖ω_prev z v‖ < δ := by rw [hωp_eval]; exact hVp_bd z hzV v hv hrk
          calc (∏ j ∈ Finset.range m, (1 - ψ_seq j z)) * ‖ω_prev z v‖
              ≤ 1 * ‖ω_prev z v‖ := mul_le_mul_of_nonneg_right hprod_01.2 (norm_nonneg _)
            _ = ‖ω_prev z v‖ := one_mul _
            _ < δ := hprev
        · have hzC : z ∈ C_cpt := ⟨hzL, hzV⟩
          have hz_cov := hs hzC
          simp only [Set.mem_iUnion, exists_prop] at hz_cov
          obtain ⟨x0, hx0s, hzW⟩ := hz_cov
          let j0 : Fin m := eIdx.symm ⟨x0, hx0s⟩
          have hj0_mem : j0.val ∈ Finset.range m := Finset.mem_range.mpr j0.isLt
          have hψ_one : ψ_seq j0.val z = 1 := by
            simp only [ψ_seq, dif_pos j0.isLt]
            have heq_idx : eIdx ⟨j0.val, j0.isLt⟩ = ⟨x0, hx0s⟩ := by
              change eIdx (eIdx.symm ⟨x0, hx0s⟩) = ⟨x0, hx0s⟩
              exact eIdx.apply_symm_apply _
            rw [heq_idx]
            exact hψ1 x0.val x0.property z hzW
          have hprod0 : ∏ j ∈ Finset.range m, (1 - ψ_seq j z) = 0 :=
            Finset.prod_eq_zero hj0_mem (by rw [hψ_one, sub_self])
          rw [hprod0, zero_mul]
          exact hδ
      let V_new : Set (HSpace n) :=
        {z : HSpace n | ∀ v : Fin (2 * k) → HSpace n,
          v ∈ Metric.closedBall 0 1 → RankLeK z v → ‖ω_new z v‖ < δ}
      refine ⟨η_new, V_new, hη_new_cd, isOpen_small_on_rankLeK hω_new_cont δ, hL_cur_bd, ?_⟩
      intro z hz v hv hrk
      exact hz v hv hrk
  have hpos : 0 < c.L.length := List.length_pos_of_ne_nil c.hne
  obtain ⟨η, V, hη_cd, _, hVsub, hVbd⟩ := hind (c.L.length - 1) (by omega)
  refine ⟨η, hη_cd, fun x hx v hv hrk => ?_⟩
  have h0_eq : c.L[c.L.length - 1 - (c.L.length - 1)]'(by omega) = K := by
    have hidx : c.L.length - 1 - (c.L.length - 1) = 0 := by omega
    simp only [hidx]
    rw [← List.head_eq_getElem_zero c.hne, c.hhead]
  exact hVbd x (hVsub (by rwa [h0_eq])) v hv hrk

/- =========================================================================
   SECTION 5: FINAL PROOF OF `H3`
   ========================================================================= -/

theorem h3_solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3_H1_R1.H3 := by
  intro n k X W hSmooth hk hWX hW_shadow
  have hX : ProjAlg n X := hSmooth.1
  let I₀ := realVanishingIdeal W
  have hIX : realZeroLocus I₀ ⊆ X := realZeroLocus_vanishing_subset_of_projAlg hX hWX
  have hW_sub_Z₀ : W ⊆ realZeroLocus I₀ := fun x hx f hf => hf x hx
  have hZ₀_shadow := shadow_of_realZeroLocus_vanishing hW_shadow
  obtain ⟨Ps, hPs, ⟨c⟩⟩ := exists_stratChain hX hk I₀ hIX hZ₀_shadow
  let Y : Set (HSpace n) := X ∩ ⋃ Q ∈ Ps, projZeroLocus Q
  refine ⟨Y, Set.inter_subset_left, smallSupport_of_homPrimes hX Ps hPs, ?_⟩
  intro β hβ_nat ⟨V_Y, hVY_open, hY_sub, hβ0⟩ δ hδ
  have hβ_inf : ContDiff ℝ CInf β := contDiff_infty.mpr hβ_nat
  have hlast_sub_Y : c.L.getLast c.hne ⊆ Y := by
    have hsub_head : c.L.getLast c.hne ⊆ c.L.head c.hne := by
      have hall : ∀ (i : ℕ) (hi : i < c.L.length),
          c.L[i]'hi ⊆ c.L[0]'(List.length_pos_of_ne_nil c.hne) := by
        intro i
        induction i with
        | zero => intro _; exact Subset.rfl
        | succ j ih => intro hi; exact (c.hanti j hi).trans (ih (by omega))
      have hpos : 0 < c.L.length := List.length_pos_of_ne_nil c.hne
      rw [List.getLast_eq_getElem c.hne, List.head_eq_getElem_zero c.hne]
      exact hall (c.L.length - 1) (by omega)
    rw [c.hhead] at hsub_head
    exact Set.subset_inter (hsub_head.trans hIX) c.hlast
  obtain ⟨η, hη_cd, hη_bd⟩ := backward_kill_stratChain hk c hβ_inf hVY_open
    (hlast_sub_Y.trans hY_sub) hβ0 hδ
  have h2k : (2 * k - 1) + 1 = 2 * k := by omega
  let ω : AmbientForm (HSpace n) (2 * k) :=
    fun z => β z - castFormBack h2k.symm (extDeriv η z)
  have hω_cont : Continuous ω :=
    (hβ_inf.sub (contDiff_castFormBack h2k.symm (contDiff_extDeriv hη_cd))).continuous
  refine ⟨ω, ⟨hω_cont, 2 * k - 1, h2k, η,
    fun r => hη_cd.of_le (WithTop.coe_le_coe.mpr le_top), fun x v => rfl⟩, ?_⟩
  intro x hxW v hv hdet
  exact hη_bd x (hW_sub_Z₀ hxW) v hv hdet

end HodgeH3.Main

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3_H1_R1.H3 :=
  HodgeH3.Main.h3_solution

end
