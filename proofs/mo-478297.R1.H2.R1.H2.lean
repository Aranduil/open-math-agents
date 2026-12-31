import OMAReductions.R_mo_478297_R1_H2_R1
import Mathlib

-- Credit: @s618392 (step mo-478297.R1.H2.R1.H2 has the same statement; proof copied from merged proofs/mo-478297.R2.H2.lean, credit lines of its authors kept below)

/- 
本文件改编自 lefttosolve2/open-math-agents 的 mo-478297.R1 系列（@bigdegenenergy，
Apache-2.0），合并依赖并重组归约。下列部分沿用原证明中的数学构造。
https://github.com/lefttosolve2/open-math-agents/tree/2ba9582
-/
/-
本文件改编自 OpenAI Math，Apache-2.0，版本 0364b3e06d1c3b91010358658966a9ae79491f15。
https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Analysis
已按定理依赖精简、整合源码，并适配 Lean 4.33.1。
-/
/- 从极小投影构造正交的部分等距算子族。在每个有限子族上平均带符号的置换，
弱算子聚点具有相等的对角块和零非对角块。极小角为标量，从而聚点属于交换子代数。 -/

-- KadisonSimilarity/Representation/WeakOperatorLimits
namespace OAI
noncomputable section
namespace KadisonSimilarity
open Filter ContinuousLinearMapWOT
open scoped Topology
variable {H K ι : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
theorem norm_le_of_matrix_coefficients (T : H →L[ℂ] K) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y, ‖inner ℂ y (T x)‖ ≤ c * ‖y‖ * ‖x‖) : ‖T‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  have hx := h x (T x)
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq] at hx
  by_cases hz : ‖T x‖ = 0
  · rw [hz]
    positivity
  · have hp : 0 < ‖T x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    nlinarith
variable [CompleteSpace K]
variable [CompleteSpace H]
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/WeakOperatorCompactness
namespace OAI
noncomputable section
namespace KadisonSimilarity
open scoped Topology
open ContinuousLinearMapWOT
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
def IsOperatorForm (f : H → H → ℂ) : Prop :=
  (∀ x y z, f (x + y) z = f x z + f y z) ∧
  (∀ c x y, f (c • x) y = star c * f x y) ∧
  (∀ x y z, f x (y + z) = f x y + f x z) ∧
  (∀ c x y, f x (c • y) = c * f x y)
private def operatorFormLinear (f : H → H → ℂ) (hf : IsOperatorForm f) :
    H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := f x
      map_add' := hf.2.2.1 x
      map_smul' := fun c y => hf.2.2.2 c x y }
  map_add' x y := by ext z; exact hf.1 x y z
  map_smul' c x := by ext y; exact hf.2.1 c x y
def operatorOfForm (f : H → H → ℂ) (hf : IsOperatorForm f) (R : ℝ)
    (hb : ∀ x y, ‖f x y‖ ≤ R * ‖x‖ * ‖y‖) : H →L[ℂ] H :=
  InnerProductSpace.continuousLinearMapOfBilin
    ((operatorFormLinear f hf).mkContinuous₂ R hb)
@[simp] theorem operatorOfForm_inner (f : H → H → ℂ) (hf : IsOperatorForm f) (R : ℝ)
    (hb : ∀ x y, ‖f x y‖ ≤ R * ‖x‖ * ‖y‖) (x y : H) :
    inner ℂ (operatorOfForm f hf R hb x) y = f x y := by
  apply InnerProductSpace.continuousLinearMapOfBilin_apply
theorem norm_operatorOfForm_le (f : H → H → ℂ) (hf : IsOperatorForm f) (R : ℝ)
    (hR : 0 ≤ R) (hb : ∀ x y, ‖f x y‖ ≤ R * ‖x‖ * ‖y‖) :
    ‖operatorOfForm f hf R hb‖ ≤ R := by
  apply norm_le_of_matrix_coefficients _ hR
  intro x y
  rw [← norm_inner_symm, operatorOfForm_inner]
  convert hb x y using 1
  ring
omit [CompleteSpace H] in private theorem isClosed_operatorForms : IsClosed {f : H → H → ℂ | IsOperatorForm f} := by
  have hc (x y : H) : Continuous (fun f : H → H → ℂ => f x y) :=
    (continuous_apply y).comp (continuous_apply x)
  unfold IsOperatorForm
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z => ?_
    exact isClosed_eq (hc (x + y) z) ((hc x z).add (hc y z))
  · refine isClosed_iInter fun c => isClosed_iInter fun x => isClosed_iInter fun y => ?_
    exact isClosed_eq (hc (c • x) y) (continuous_const.mul (hc x y))
  · refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z => ?_
    exact isClosed_eq (hc x (y + z)) ((hc x y).add (hc x z))
  · refine isClosed_iInter fun c => isClosed_iInter fun x => isClosed_iInter fun y => ?_
    exact isClosed_eq (hc x (c • y)) (continuous_const.mul (hc x y))
private def boundedOperatorForms (R : ℝ) : Set (H → H → ℂ) :=
  {f | IsOperatorForm f ∧ ∀ x y, ‖f x y‖ ≤ R * ‖x‖ * ‖y‖}
omit [CompleteSpace H] in private theorem isCompact_boundedOperatorForms (R : ℝ) :
    IsCompact (boundedOperatorForms (H := H) R) := by
  have hd : IsCompact {f : H → H → ℂ | ∀ x y, f x y ∈ Metric.closedBall 0 (R * ‖x‖ * ‖y‖)} :=
    isCompact_pi_infinite fun x => isCompact_pi_infinite fun y => isCompact_closedBall _ _
  have he : boundedOperatorForms (H := H) R =
      {f | IsOperatorForm f} ∩ {f : H → H → ℂ | ∀ x y,
        f x y ∈ Metric.closedBall 0 (R * ‖x‖ * ‖y‖)} := by
    ext f
    simp [boundedOperatorForms, Metric.mem_closedBall, dist_zero_right]
  rw [he]
  exact hd.inter_left isClosed_operatorForms
private def boundedFormOperator (R : ℝ) (f : boundedOperatorForms (H := H) R) :
    H →WOT[ℂ] H :=
  ofCLM (operatorOfForm f.val f.property.1 R f.property.2)
private theorem continuous_boundedFormOperator (R : ℝ) :
    Continuous (boundedFormOperator (H := H) R) := by
  apply ContinuousLinearMapWOT.continuous_iff.mpr
  intro x y
  have he : (fun f : boundedOperatorForms (H := H) R =>
      inner ℂ y (boundedFormOperator R f x)) =
      fun f => star (f.val x y) := by
    funext f
    change inner ℂ y (operatorOfForm f.val f.property.1 R f.property.2 x) = _
    rw [← inner_conj_symm, operatorOfForm_inner]
    rfl
  rw [he]
  have hc : Continuous (fun f : H → H → ℂ => f x y) :=
    (continuous_apply y).comp (continuous_apply x)
  exact (hc.comp continuous_subtype_val).star
theorem isCompact_weakOperator_ball (R : ℝ) (hR : 0 ≤ R) :
    IsCompact {T : H →WOT[ℂ] H | ‖toCLM T‖ ≤ R} := by
  let : CompactSpace (boundedOperatorForms (H := H) R) :=
    isCompact_iff_compactSpace.mp (isCompact_boundedOperatorForms R)
  have himage : Set.range (boundedFormOperator (H := H) R) =
      {T : H →WOT[ℂ] H | ‖toCLM T‖ ≤ R} := by
    ext T
    constructor
    · rintro ⟨f, rfl⟩
      exact norm_operatorOfForm_le f.val f.property.1 R hR f.property.2
    · intro hT
      let f : H → H → ℂ := fun x y => inner ℂ (T x) y
      have hf : IsOperatorForm f := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x y z; simp [f, inner_add_left]
        · intro c x y; simp [f, inner_smul_left, mul_comm]
        · intro x y z; simp [f, inner_add_right]
        · intro c x y; simp [f, inner_smul_right]
      have hb : ∀ x y, ‖f x y‖ ≤ R * ‖x‖ * ‖y‖ := by
        intro x y
        calc
          ‖f x y‖ ≤ ‖T x‖ * ‖y‖ := norm_inner_le_norm _ _
          _ ≤ (‖toCLM T‖ * ‖x‖) * ‖y‖ :=
            mul_le_mul_of_nonneg_right ((toCLM T).le_opNorm x) (norm_nonneg y)
          _ ≤ R * ‖x‖ * ‖y‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hT (norm_nonneg x)) (norm_nonneg y)
      refine ⟨⟨f, hf, hb⟩, ?_⟩
      apply ContinuousLinearMapWOT.ext_inner
      intro x y
      change inner ℂ y (operatorOfForm f hf R hb x) = inner ℂ y (T x)
      rw [← inner_conj_symm, operatorOfForm_inner]
      exact inner_conj_symm _ _
  rw [← himage]
  exact isCompact_range (continuous_boundedFormOperator R)
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/FiniteSymmetrization
namespace OAI
noncomputable section
namespace KadisonSimilarity
open scoped Topology
open Filter ContinuousLinearMapWOT
variable {Γ V H : Type*} [Fintype Γ] [Nonempty Γ]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
def finiteMean (f : Γ → V) : V := (Fintype.card Γ : ℂ)⁻¹ • ∑ g, f g
@[simp] theorem finiteMean_const (v : V) : finiteMean (fun _ : Γ => v) = v := by
  simp only [finiteMean, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
omit [Nonempty Γ] in theorem finiteMean_sub (f g : Γ → V) :
    finiteMean (fun a => f a - g a) = finiteMean f - finiteMean g := by
  simp [finiteMean, Finset.sum_sub_distrib, smul_sub]
theorem norm_finiteMean_le (f : Γ → V) {c : ℝ} (hc : ∀ g, ‖f g‖ ≤ c) :
    ‖finiteMean f‖ ≤ c := by
  have hcard : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.mpr Fintype.card_pos
  calc
    ‖finiteMean f‖ = (Fintype.card Γ : ℝ)⁻¹ * ‖∑ g, f g‖ := by
      simp [finiteMean, norm_smul]
    _ ≤ (Fintype.card Γ : ℝ)⁻¹ * ∑ g, ‖f g‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card Γ : ℝ)⁻¹ * ((Fintype.card Γ : ℝ) * c) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using Finset.sum_le_sum (fun g (_ : g ∈ (Finset.univ : Finset Γ)) => hc g)
    _ = c := by field_simp
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H]
theorem exists_weakOperator_net_cluster {J : Type*} (l : Filter J) [l.NeBot]
    (T : J → H →L[ℂ] H) {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ j, ‖T j‖ ≤ R) :
    ∃ S : H →L[ℂ] H, ‖S‖ ≤ R ∧ MapClusterPt (ofCLM S) l (fun j => ofCLM (T j)) := by
  have hev : ∀ᶠ j in l, ofCLM (T j) ∈
      {B : H →WOT[ℂ] H | ‖toCLM B‖ ≤ R} := Eventually.of_forall hbound
  obtain ⟨S, hS, hcluster⟩ :=
    (isCompact_weakOperator_ball (H := H) R hR).exists_mapClusterPt_of_frequently hev.frequently
  exact ⟨toCLM S, hS, hcluster⟩
theorem norm_sub_le_of_weakOperator_net_cluster {J : Type*} {l : Filter J}
    (T : J → H →L[ℂ] H) (S A : H →L[ℂ] H)
    (hcluster : MapClusterPt (ofCLM S) l (fun j => ofCLM (T j)))
    {c : ℝ} (hc : 0 ≤ c) (hbound : ∀ᶠ j in l, ‖T j - A‖ ≤ c) : ‖S - A‖ ≤ c := by
  have hclosed : IsClosed {B : H →WOT[ℂ] H | ‖toCLM B - A‖ ≤ c} :=
    (isCompact_weakOperator_ball (H := H) c hc).isClosed.preimage
      (continuous_id.sub continuous_const)
  exact hclosed.mem_of_mapClusterPt hcluster hbound
end KadisonSimilarity
end
end OAI
namespace OAI
noncomputable section
namespace KadisonSimilarity
section Homomorphisms
variable (A H : Type*) [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end Homomorphisms
section Commutators
variable {R : Type*} [NormedRing R]
def commutator (S T : R) : R := S * T - T * S
theorem commutator_sub_left (S T U : R) :
    commutator (S - T) U = commutator S U - commutator T U := by
  simp only [commutator, sub_mul, mul_sub]
  abel
theorem norm_commutator_le (S T : R) :
    ‖commutator S T‖ ≤ 2 * ‖S‖ * ‖T‖ := by
  calc
    ‖commutator S T‖ ≤ ‖S * T‖ + ‖T * S‖ := norm_sub_le _ _
    _ ≤ ‖S‖ * ‖T‖ + ‖T‖ * ‖S‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖S‖ * ‖T‖ := by ring
theorem norm_commutator_sub_le (S T U : R) :
    ‖commutator S U - commutator T U‖ ≤ 2 * ‖S - T‖ * ‖U‖ := by
  rw [← commutator_sub_left]
  exact norm_commutator_le _ _
theorem norm_commutator_le_of_approx (S T U : R) {a d : ℝ}
    (hT : ‖commutator T U‖ ≤ a) (hST : ‖S - T‖ ≤ d) :
    ‖commutator S U‖ ≤ a + 2 * d * ‖U‖ := by
  calc
    ‖commutator S U‖ ≤ ‖commutator T U‖ + ‖commutator S U - commutator T U‖ :=
      norm_le_insert' _ _
    _ ≤ a + 2 * ‖S - T‖ * ‖U‖ := add_le_add hT (norm_commutator_sub_le _ _ _)
    _ ≤ a + 2 * d * ‖U‖ := by gcongr
end Commutators
section Compression
variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
open ContinuousLinearMap
end Compression
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/Amplification
namespace OAI
noncomputable section
universe u v
namespace KadisonSimilarity
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev HilbertCopies (H : Type u) (n : ℕ) := PiLp 2 (fun _ : Fin n => H)
def matrixOperator {n : ℕ} (X : Matrix (Fin n) (Fin n) (H →L[ℂ] H)) :
    HilbertCopies H n →L[ℂ] HilbertCopies H n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      ∑ j : Fin n, (X i j).comp (PiLp.proj 2 (fun _ : Fin n => H) j))
@[simp] theorem matrixOperator_apply {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (H →L[ℂ] H)) (ξ : HilbertCopies H n) (i : Fin n) :
    matrixOperator X ξ i = ∑ j : Fin n, X i j (ξ j) := by
  simp [matrixOperator]
def amplify (Y : H →L[ℂ] H) (n : ℕ) :
    HilbertCopies H n →L[ℂ] HilbertCopies H n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => Y.comp (PiLp.proj 2 (fun _ : Fin n => H) i))
@[simp] theorem amplify_apply (Y : H →L[ℂ] H) (n : ℕ)
    (ξ : HilbertCopies H n) (i : Fin n) : amplify Y n ξ i = Y (ξ i) := by
  simp [amplify]
theorem norm_amplify_le (Y : H →L[ℂ] H) (n : ℕ) : ‖amplify Y n‖ ≤ ‖Y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Y)
  intro ξ
  have hs : ‖amplify Y n ξ‖ ^ 2 ≤ (‖Y‖ * ‖ξ‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i : Fin n, ‖amplify Y n ξ i‖ ^ 2 ≤
          ∑ i : Fin n, (‖Y‖ * ‖ξ i‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [amplify_apply]
        exact pow_le_pow_left₀ (norm_nonneg _) (Y.le_opNorm _) 2
      _ = ‖Y‖ ^ 2 * (∑ i : Fin n, ‖ξ i‖ ^ 2) := by
        simp_rw [mul_pow]
        rw [Finset.mul_sum]
      _ = (‖Y‖ * ‖ξ‖) ^ 2 := by rw [← PiLp.norm_sq_eq_of_L2]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg Y) (norm_nonneg ξ))).mp hs
end KadisonSimilarity
end
end OAI
namespace Atomic
open scoped InnerProductSpace ComplexOrder BigOperators
open ContinuousLinearMap
noncomputable section
private abbrev Op (L : Type) [NormedAddCommGroup L] [NormedSpace ℂ L] := L →L[ℂ] L
section MinimalInProjections

open scoped ComplexOrder

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def MinimalIn (P : StarSubalgebra ℂ (Op E)) (p : Op E) : Prop :=
  ∀ q ∈ P, IsStarProjection q → q * p = q → q = 0 ∨ q = p

private lemma kerProjection_commutes (a y : Op E) (hy : Commute a y)
    (hys : Commute a (star y)) :
    letI : CompleteSpace a.ker := a.isClosed_ker.completeSpace_coe
    Commute y a.ker.starProjection := by
  letI : CompleteSpace a.ker := a.isClosed_ker.completeSpace_coe
  have hinv (t : Op E) (ht : Commute a t) (w : E) (hw : w ∈ a.ker) :
      t w ∈ a.ker := by
    change a (t w) = 0
    have he : a (t w) = t (a w) := DFunLike.congr_fun ht.eq w
    rw [he, show a w = 0 from hw, map_zero]
  change y * a.ker.starProjection = a.ker.starProjection * y
  ext w
  change y (a.ker.starProjection w) = a.ker.starProjection (y w)
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hinv y hy _ (a.ker.starProjection_apply_mem _))
  intro v hv
  rw [← map_sub, ← adjoint_inner_right]
  exact Submodule.starProjection_inner_eq_zero _ _ (hinv (star y) hys _ hv)

private def suppOp (a : Op E) : Op E := a.kerᗮ.starProjection

private lemma suppOp_proj (a : Op E) : IsStarProjection (suppOp a) :=
  isStarProjection_starProjection

private lemma suppOp_mem (P : StarSubalgebra ℂ (Op E))
    (hP : Set.centralizer (Set.centralizer (P : Set (Op E))) = P) (a : Op E) (ha : a ∈ P) :
    suppOp a ∈ P := by
  rw [← SetLike.mem_coe, ← hP]
  intro y hy
  letI : CompleteSpace a.ker := a.isClosed_ker.completeSpace_coe
  have hys := Set.star_mem_centralizer' (fun _ hz => P.star_mem' hz) hy
  have h := kerProjection_commutes a y (hy a ha) (hys a ha)
  change y * a.kerᗮ.starProjection = a.kerᗮ.starProjection * y
  rw [Submodule.starProjection_orthogonal, ← ContinuousLinearMap.one_def, mul_sub, sub_mul, mul_one, one_mul, h.eq]

private lemma suppOp_kill (a : Op E) (w : E) (hw : a w = 0) : suppOp a w = 0 := by
  exact (Submodule.starProjection_apply_eq_zero_iff a.kerᗮ).2 (Submodule.le_orthogonal_orthogonal _ hw)

private lemma mul_suppOp (a : Op E) : a * suppOp a = a := by
  letI : CompleteSpace a.ker := a.isClosed_ker.completeSpace_coe
  have h : a * a.ker.starProjection = 0 := by
    ext w
    exact a.ker.starProjection_apply_mem w
  change a * a.kerᗮ.starProjection = a
  rw [Submodule.starProjection_orthogonal, ← ContinuousLinearMap.one_def, mul_sub, mul_one, h, sub_zero]

private lemma suppOp_ne (a : Op E) (ha : a ≠ 0) : suppOp a ≠ 0 := by
  intro h
  apply ha
  simpa [h] using (mul_suppOp a).symm

private lemma suppOp_mul (a p : Op E) (hp : a * p = a) : suppOp a * p = suppOp a := by
  ext w
  have h : a (p w - w) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun hp w
  have hk := suppOp_kill a (p w - w) h
  rw [map_sub, sub_eq_zero] at hk
  exact hk

private lemma minimal_support (P : StarSubalgebra ℂ (Op E))
    (hP : Set.centralizer (Set.centralizer (P : Set (Op E))) = P)
    (p : Op E) (hm : MinimalIn P p) (a : Op E) (ha : a ∈ P) (han : a ≠ 0) (hap : a * p = a) :
    suppOp a = p :=
  (hm _ (suppOp_mem P hP a ha) (suppOp_proj a) (suppOp_mul a p hap)).resolve_left (suppOp_ne a han)

private def supportedAlgebra (P : StarSubalgebra ℂ (Op E)) (p : Op E)
    (hp : IsSelfAdjoint p) : NonUnitalStarSubalgebra ℝ (Op E) where
  carrier := {a | a ∈ P ∧ p * a = a ∧ a * p = a}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha, hpa, hap⟩ ⟨hb, hpb, hbp⟩
    exact ⟨P.add_mem ha hb, by rw [mul_add, hpa, hpb], by rw [add_mul, hap, hbp]⟩
  mul_mem' := by
    rintro a b ⟨ha, hpa, hap⟩ ⟨hb, hpb, hbp⟩
    exact ⟨P.mul_mem ha hb, by rw [← mul_assoc, hpa], by rw [mul_assoc, hbp]⟩
  smul_mem' := by
    rintro c a ⟨ha, hpa, hap⟩
    refine ⟨?_, by rw [mul_smul_comm, hpa], by rw [smul_mul_assoc, hap]⟩
    exact P.smul_mem ha (c : ℂ)
  star_mem' := by
    rintro a ⟨ha, hpa, hap⟩
    refine ⟨P.star_mem' ha, ?_, ?_⟩
    · simpa only [star_mul, hp.star_eq] using congrArg star hap
    · simpa only [star_mul, hp.star_eq] using congrArg star hpa

private lemma cfc_supported (P : StarSubalgebra ℂ (Op E))
    (hP : Set.centralizer (Set.centralizer (P : Set (Op E))) = P)
    (p : Op E) (hp : IsSelfAdjoint p) (a : Op E) (ha : IsSelfAdjoint a)
    (haP : a ∈ P) (hal : p * a = a) (har : a * p = a) (f : ℝ → ℝ) :
    cfcₙ f a ∈ supportedAlgebra P p hp := by
  have hclosedP : IsClosed (P : Set (Op E)) := hP ▸ Set.isClosed_centralizer _
  have hcl : IsClosed (supportedAlgebra P p hp : Set (Op E)) := by
    exact hclosedP.inter ((isClosed_eq (continuous_const.mul continuous_id) continuous_id).inter
      (isClosed_eq (continuous_id.mul continuous_const) continuous_id))
  apply NonUnitalStarAlgebra.elemental.le_of_mem hcl (show a ∈ supportedAlgebra P p hp from ⟨haP, hal, har⟩)
  exact range_cfcₙ_subset ℝ ha ⟨f, rfl⟩

private lemma minimal_sign (P : StarSubalgebra ℂ (Op E))
    (hP : Set.centralizer (Set.centralizer (P : Set (Op E))) = P)
    (p : Op E) (hpp : IsStarProjection p) (hm : MinimalIn P p)
    (a : Op E) (ha : IsSelfAdjoint a) (haP : a ∈ P) (hal : p * a = a) (har : a * p = a) :
    0 ≤ a ∨ 0 ≤ -a := by
  let b := cfcₙ ((·⁺ : ℝ → ℝ)) a
  let c := cfcₙ ((·⁻ : ℝ → ℝ)) a
  have hbdef : b = a⁺ := rfl
  have hcdef : c = a⁻ := rfl
  have hb : b ∈ supportedAlgebra P p hpp.isSelfAdjoint :=
    cfc_supported P hP p hpp.isSelfAdjoint a ha haP hal har _
  have hc : c ∈ supportedAlgebra P p hpp.isSelfAdjoint :=
    cfc_supported P hP p hpp.isSelfAdjoint a ha haP hal har _
  change b ∈ P ∧ p * b = b ∧ b * p = b at hb
  change c ∈ P ∧ p * c = c ∧ c * p = c at hc
  by_cases hbz : b = 0
  · right
    rw [← CFC.posPart_sub_negPart a ha, ← hbdef, ← hcdef, hbz, zero_sub, neg_neg, hcdef]
    exact CFC.negPart_nonneg _
  · left
    have h := minimal_support P hP p hm b hb.1 hbz hb.2.2
    have hbc : b * c = 0 := by rw [hbdef, hcdef, CFC.posPart_mul_negPart]
    have hcz : c = 0 := by
      ext w
      have hk : b (c w) = 0 := DFunLike.congr_fun hbc w
      have hs := suppOp_kill b (c w) hk
      rw [h] at hs
      exact (DFunLike.congr_fun hc.2.1 w).symm.trans hs
    rw [← CFC.posPart_sub_negPart a ha, ← hbdef, ← hcdef, hcz, sub_zero, hbdef]
    exact CFC.posPart_nonneg _

private lemma positive_kill (a : Op E) (h : 0 ≤ a) (w : E)
    (hw : (⟪a w, w⟫_ℂ).re = 0) : a w = 0 := by
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  change (⟪b.adjoint (b w), w⟫_ℂ).re = 0 at hw
  rw [adjoint_inner_left] at hw
  change RCLike.re (K := ℂ) ⟪b w, b w⟫_ℂ = 0 at hw
  rw [inner_self_eq_norm_sq] at hw
  have hz : b w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (b w)])
  change b.adjoint (b w) = 0
  rw [hz, map_zero]

private lemma minimal_scalar (P : StarSubalgebra ℂ (Op E))
    (hP : Set.centralizer (Set.centralizer (P : Set (Op E))) = P)
    (p : Op E) (hpP : p ∈ P) (hpp : IsStarProjection p) (hpn : p ≠ 0) (hm : MinimalIn P p)
    (a : Op E) (ha : IsSelfAdjoint a) (haP : a ∈ P) (hal : p * a = a) (har : a * p = a) :
    ∃ r : ℝ, a = (r : ℂ) • p := by
  have hp2 : p * p = p := hpp.isIdempotentElem
  have hex : ∃ t, p t ≠ 0 := by
    by_contra! h
    exact hpn (ContinuousLinearMap.ext h)
  obtain ⟨t, ht⟩ := hex
  let w := p t
  have hw : w ≠ 0 := ht
  have hpw : p w = w := DFunLike.congr_fun hp2 t
  let r := (⟪a w, w⟫_ℂ).re / ‖w‖ ^ 2
  let b := a - (r : ℂ) • p
  have hb : IsSelfAdjoint b := by
    exact ha.sub (by
      show star ((r : ℂ) • p) = _
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, hpp.isSelfAdjoint.star_eq])
  have hbP : b ∈ P := P.sub_mem haP (P.smul_mem hpP _)
  have hbl : p * b = b := by dsimp [b]; rw [mul_sub, mul_smul_comm, hal, hp2]
  have hbr : b * p = b := by dsimp [b]; rw [sub_mul, smul_mul_assoc, har, hp2]
  have hbw : (⟪b w, w⟫_ℂ).re = 0 := by
    dsimp [b]
    rw [sub_apply, smul_apply, hpw, inner_sub_left]
    change (⟪a w, w⟫_ℂ - ⟪(r : ℂ) • w, w⟫_ℂ).re = 0
    rw [inner_smul_left, Complex.conj_ofReal, Complex.sub_re, Complex.mul_re]
    rw [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change (⟪a w, w⟫_ℂ).re - r * RCLike.re (K := ℂ) ⟪w, w⟫_ℂ = 0
    rw [inner_self_eq_norm_sq]
    apply sub_eq_zero.mpr
    symm
    exact (eq_div_iff_mul_eq (pow_ne_zero _ (norm_ne_zero_iff.mpr hw))).mp rfl
  have hk : b w = 0 := by
    rcases minimal_sign P hP p hpp hm b hb hbP hbl hbr with h | h
    · exact positive_kill b h w hbw
    · have hn : (⟪(-b) w, w⟫_ℂ).re = 0 := by simp [hbw]
      simpa using positive_kill (-b) h w hn
  refine ⟨r, sub_eq_zero.mp ?_⟩
  by_contra hn
  have hs := suppOp_kill b w hk
  rw [minimal_support P hP p hm b hbP hn hbr, hpw] at hs
  exact hw hs

end MinimalInProjections
open Complex
private def commSeminorm {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) : ℝ :=
  sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}

private def IsVNA {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : StarSubalgebra ℂ (K →L[ℂ] K)) : Prop :=
  Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M

private def IsFactor {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : StarSubalgebra ℂ (K →L[ℂ] K)) : Prop :=
  ∀ Z ∈ M, Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)) → ∃ c : ℂ, Z = c • (1 : K →L[ℂ] K)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma commSeminorm_nonneg (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    0 ≤ commSeminorm M T := by
  apply Real.sSup_nonneg
  rintro r ⟨_, _, _, rfl⟩
  exact norm_nonneg _

private lemma commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    BddAbove {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖} := by
  refine ⟨2 * ‖T‖, ?_⟩
  rintro r ⟨Y, -, hY, rfl⟩
  calc ‖T * Y - Y * T‖ ≤ ‖T * Y‖ + ‖Y * T‖ := norm_sub_le _ _
    _ ≤ ‖T‖ * ‖Y‖ + ‖Y‖ * ‖T‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖T‖ * ‖Y‖ := by ring
    _ ≤ 2 * ‖T‖ * 1 := mul_le_mul_of_nonneg_left hY (mul_nonneg (by norm_num) (norm_nonneg T))
    _ = 2 * ‖T‖ := mul_one _

private lemma norm_comm_le_commSeminorm {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T Y : K →L[ℂ] K}
    (hY : Y ∈ M) (hYn : ‖Y‖ ≤ 1) :
    ‖T * Y - Y * T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T :=
  le_csSup (commSeminorm_bddAbove _ _) ⟨Y, hY, hYn, rfl⟩

private lemma starProjection_of_sub (L : Submodule ℂ K) [L.HasOrthogonalProjection] :
    IsStarProjection L.starProjection := by
  refine ⟨Submodule.isIdempotentElem_starProjection L, ?_⟩
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  exact Submodule.inner_starProjection_left_eq_right L x y

private lemma isStarProjection_one_sub' {E : K →L[ℂ] K} (hE : IsStarProjection E) :
    IsStarProjection (1 - E) := by
  refine ⟨?_, IsSelfAdjoint.sub (IsSelfAdjoint.one _) hE.isSelfAdjoint⟩
  change (1 - E) * (1 - E) = 1 - E
  rw [sub_mul, one_mul, mul_sub, mul_one, hE.isIdempotentElem.eq, sub_self, sub_zero]

private lemma starProjection_commute_of_invariant (L : Submodule ℂ K) [L.HasOrthogonalProjection]
    (Z : K →L[ℂ] K) (hZ : ∀ x ∈ L, Z x ∈ L) (hZs : ∀ x ∈ L, (star Z) x ∈ L) :
    Commute L.starProjection Z := by
  have hL_orth : ∀ x ∈ Lᗮ, Z x ∈ Lᗮ := by
    intro x hx y hy
    have h1 : ⟪y, Z x⟫_ℂ = ⟪(star Z) y, x⟫_ℂ := by rw [star_eq_adjoint, adjoint_inner_left]
    rw [h1]; exact hx _ (hZs y hy)
  apply ContinuousLinearMap.ext; intro w
  set p := L.starProjection w
  set q := w - p
  have hp : p ∈ L := Submodule.starProjection_apply_mem L w
  have hq : q ∈ Lᗮ := Submodule.sub_starProjection_mem_orthogonal w
  have hw : w = p + q := (add_sub_cancel p w).symm
  have hZp : L.starProjection (Z p) = Z p := Submodule.starProjection_eq_self_iff.mpr (hZ p hp)
  have hZq : L.starProjection (Z q) = 0 := L.starProjection_apply_eq_zero_iff.mpr (hL_orth q hq)
  have hQp : L.starProjection p = p := Submodule.starProjection_eq_self_iff.mpr hp
  have hQq : L.starProjection q = 0 := L.starProjection_apply_eq_zero_iff.mpr hq
  change L.starProjection (Z w) = Z (L.starProjection w)
  rw [hw, map_add, map_add, map_add, hZp, hZq, add_zero, hQp, hQq, add_zero]

private lemma central_support_eq_one {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : IsVNA M) (hFac : IsFactor M) {r : K →L[ℂ] K} (hrM : r ∈ M) (hrne : r ≠ 0) :
    (Submodule.span ℂ {y : K | ∃ a ∈ M, ∃ x : K, a (r x) = y}).topologicalClosure.starProjection = 1 := by
  let L : Submodule ℂ K := (Submodule.span ℂ {y : K | ∃ a ∈ M, ∃ x : K, a (r x) = y}).topologicalClosure
  haveI : CompleteSpace L := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  haveI : L.HasOrthogonalProjection := inferInstance
  have hinv_M : ∀ b ∈ M, ∀ z ∈ L, b z ∈ L := by
    intro b hb z hz
    have hpre : (Submodule.span ℂ {y : K | ∃ a ∈ M, ∃ x : K, a (r x) = y} : Set K) ⊆ b ⁻¹' (L : Set K) := by
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv => by simp only [Set.mem_preimage, map_add]; exact L.add_mem hu hv)
        (fun c u _ hu => by simp only [Set.mem_preimage, map_smul]; exact L.smul_mem c hu) hw
      rintro _ ⟨a, ha, x, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨b * a, M.mul_mem hb ha, x, rfl⟩)
    have hcl : IsClosed (b ⁻¹' (L : Set K)) :=
      (Submodule.isClosed_topologicalClosure _).preimage b.continuous
    have := closure_mono hpre hz
    rwa [hcl.closure_eq] at this
  have hinv_M' : ∀ Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)), ∀ z ∈ L, Z z ∈ L := by
    intro Z hZ z hz
    have hpre : (Submodule.span ℂ {y : K | ∃ a ∈ M, ∃ x : K, a (r x) = y} : Set K) ⊆ Z ⁻¹' (L : Set K) := by
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv => by simp only [Set.mem_preimage, map_add]; exact L.add_mem hu hv)
        (fun c u _ hu => by simp only [Set.mem_preimage, map_smul]; exact L.smul_mem c hu) hw
      rintro _ ⟨a, ha, x, rfl⟩
      have hZa : Z * a = a * Z := (hZ a ha).symm
      have hZr : Z * r = r * Z := (hZ r hrM).symm
      have h1 : Z (a (r x)) = a (r (Z x)) := by
        calc Z (a (r x)) = (Z * a) (r x) := rfl
          _ = (a * Z) (r x) := by rw [hZa]
          _ = a ((Z * r) x) := rfl
          _ = a ((r * Z) x) := by rw [hZr]
          _ = a (r (Z x)) := rfl
      rw [Set.mem_preimage, h1]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, ha, Z x, rfl⟩)
    have hcl : IsClosed (Z ⁻¹' (L : Set K)) :=
      (Submodule.isClosed_topologicalClosure _).preimage Z.continuous
    have := closure_mono hpre hz
    rwa [hcl.closure_eq] at this
  have hPL_cent : L.starProjection ∈ Set.centralizer (M : Set (K →L[ℂ] K)) := by
    intro b hb
    exact (starProjection_commute_of_invariant L b (hinv_M b hb) (hinv_M (star b) (star_mem hb))).eq.symm
  have hPL_M : L.starProjection ∈ M := by
    change L.starProjection ∈ (M : Set (K →L[ℂ] K))
    rw [← hVNA]
    intro Z hZ
    have hZstar : star Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)) := by
      intro X hX
      have h := congrArg star (hZ (star X) (star_mem hX))
      simpa [star_mul] using h.symm
    exact (starProjection_commute_of_invariant L Z (hinv_M' Z hZ) (hinv_M' (star Z) hZstar)).eq.symm
  obtain ⟨c, hc⟩ := hFac L.starProjection hPL_M hPL_cent
  have hproj : L.starProjection * L.starProjection = L.starProjection :=
    (starProjection_of_sub L).isIdempotentElem.eq
  have hne : L.starProjection ≠ 0 := by
    intro h0; apply hrne; apply ContinuousLinearMap.ext; intro x
    have hmem : r x ∈ L :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, M.one_mem, x, by simp⟩)
    have h1 := Submodule.starProjection_eq_self_iff.mpr hmem
    rw [h0] at h1; exact h1.symm
  have hc_ne : c ≠ 0 := by intro hc0; rw [hc0, zero_smul] at hc; exact hne hc
  have h1ne : (1 : K →L[ℂ] K) ≠ 0 := by intro h0; rw [h0, smul_zero] at hc; exact hne hc
  have hcsq : (c * c - c) • (1 : K →L[ℂ] K) = 0 := by
    rw [sub_smul, ← smul_smul]
    calc c • c • (1 : K →L[ℂ] K) - c • 1
        = (c • (1 : K →L[ℂ] K)) * (c • 1) - c • 1 := by
          rw [smul_mul_assoc, mul_smul_comm, one_mul]
      _ = L.starProjection * L.starProjection - L.starProjection := by rw [hc]
      _ = 0 := by rw [hproj, sub_self]
  have hc1 : c = 1 := by
    rcases smul_eq_zero.mp hcsq with h0 | h0
    · have : c * (c - 1) = 0 := by linear_combination h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc_ne)
    · exact absurd h0 h1ne
  rw [hc, hc1, one_smul]

/-- Elementary spectral-cut link extraction: given nonzero `x = e * b * r ∈ M`,
produce a nonzero link operator `w ∈ M` with `w * star w * w = w`, `star w * w * r = star w * w`,
and `e * w = w`. -/
private lemma exists_link_below {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : IsVNA M) {e r x : K →L[ℂ] K}
    (he : IsStarProjection e) (hr : IsStarProjection r)
    (hxM : x ∈ M) (hxne : x ≠ 0) (hex : e * x = x) (hxr : x * r = x) :
    ∃ w : K →L[ℂ] K, w ∈ M ∧ w ≠ 0 ∧ w * star w * w = w ∧
      (star w * w) * r = star w * w ∧ e * w = w := by
  let y : K →L[ℂ] K := star x * x
  have hyM : y ∈ M := M.mul_mem (M.star_mem' hxM) hxM
  have hy_nonneg : 0 ≤ y := star_mul_self_nonneg x
  have hy_sa : IsSelfAdjoint y := IsSelfAdjoint.star_mul_self x
  have hy_ne : y ≠ 0 := by
    intro h0
    have : ‖x‖ * ‖x‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self]
      change ‖y‖ = 0
      rw [h0, norm_zero]
    exact hxne (norm_eq_zero.mp (mul_self_eq_zero.mp this))
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  set c : ℝ := ‖y‖ / 2
  have hc_pos : 0 < c := by positivity
  let g : ℝ → ℝ := fun s => max 0 (s - c)
  let kfun : ℝ → ℝ := fun s => max 0 (s - c) / max c s
  let hfun : ℝ → ℝ := fun s => (Real.sqrt (max c s))⁻¹
  have hg_cont : Continuous g := continuous_const.max (continuous_id.sub continuous_const)
  have hmax_pos : ∀ s : ℝ, 0 < max c s := fun s => lt_of_lt_of_le hc_pos (le_max_left c s)
  have hk_cont : Continuous kfun :=
    hg_cont.div (continuous_const.max continuous_id) (fun s => (hmax_pos s).ne')
  have hh_cont : Continuous hfun :=
    (Real.continuous_sqrt.comp (continuous_const.max continuous_id)).inv₀
      (fun s => (Real.sqrt_pos.mpr (hmax_pos s)).ne')
  let A : K →L[ℂ] K := cfc g y
  let z : K →L[ℂ] K := cfc hfun y
  have hAM : A ∈ M := by
    change A ∈ (M : Set (K →L[ℂ] K)); rw [← hVNA]
    intro Z hZ; exact (Commute.cfc_real (a := y) (b := Z) (hZ y hyM) g).eq.symm
  have hzM : z ∈ M := by
    change z ∈ (M : Set (K →L[ℂ] K)); rw [← hVNA]
    intro Z hZ; exact (Commute.cfc_real (a := y) (b := Z) (hZ y hyM) hfun).eq.symm
  have hz_sa : star z = z := (IsSelfAdjoint.cfc (a := y) (f := hfun)).star_eq
  have hA_ne : A ≠ 0 := by
    intro hA0
    have hle_spec : ∀ s ∈ spectrum ℝ y, s ≤ c := by
      intro s hs
      have h0 : cfc g y = cfc (fun _ : ℝ => (0 : ℝ)) y := by
        rw [cfc_const (0 : ℝ) y, map_zero]; exact hA0
      have hle := (cfc_le_iff g (fun _ => (0 : ℝ)) y hg_cont.continuousOn continuousOn_const).mp
        h0.le s hs
      have : s - c ≤ 0 := le_trans (le_max_right 0 (s - c)) hle
      linarith
    have hnn_spec : ∀ s ∈ spectrum ℝ y, 0 ≤ s := (StarOrderedRing.nonneg_iff_spectrum_nonneg y).mp hy_nonneg
    have hnorm_le : ‖y‖ ≤ c := by
      have hid_eq : y = cfc (id : ℝ → ℝ) y := (cfc_id ℝ y).symm
      rw [hid_eq]
      exact norm_cfc_le hc_pos.le (fun s hs => by
        dsimp only [id]; rw [Real.norm_of_nonneg (hnn_spec s hs)]; exact hle_spec s hs)
    dsimp only [c] at hnorm_le
    linarith
  let L : Submodule ℂ K := LinearMap.ker A.toLinearMap
  have hL_closed : IsClosed (L : Set K) := isClosed_singleton.preimage A.continuous
  haveI : CompleteSpace L := hL_closed.completeSpace_coe
  haveI : L.HasOrthogonalProjection := inferInstance
  let q : K →L[ℂ] K := 1 - L.starProjection
  have hq_proj : IsStarProjection q := isStarProjection_one_sub' (starProjection_of_sub L)
  have hq_ne : q ≠ 0 := by
    intro hq0
    apply hA_ne; apply ContinuousLinearMap.ext; intro u
    have h1 : L.starProjection u = u := by
      have h2 : q u = 0 := by rw [hq0]; rfl
      change u - L.starProjection u = 0 at h2
      exact (sub_eq_zero.mp h2).symm
    have huL : u ∈ L := by rw [← h1]; exact Submodule.starProjection_apply_mem L u
    exact huL
  have hL_comm : ∀ Z : K →L[ℂ] K, Commute A Z → Commute A (star Z) → Commute q Z := by
    intro Z hZ hZs
    have hinv : ∀ u ∈ L, Z u ∈ L := by
      intro u hu
      change A (Z u) = 0
      have h1 : (A * Z) u = (Z * A) u := congrArg (fun f : K →L[ℂ] K => f u) hZ.eq
      change A (Z u) = Z (A u) at h1
      rw [h1, show A u = 0 from hu, map_zero]
    have hinvs : ∀ u ∈ L, (star Z) u ∈ L := by
      intro u hu
      change A ((star Z) u) = 0
      have h1 : (A * star Z) u = (star Z * A) u := congrArg (fun f : K →L[ℂ] K => f u) hZs.eq
      change A ((star Z) u) = (star Z) (A u) at h1
      rw [h1, show A u = 0 from hu, map_zero]
    have hc := starProjection_commute_of_invariant L Z hinv hinvs
    change (1 - L.starProjection) * Z = Z * (1 - L.starProjection)
    rw [sub_mul, one_mul, mul_sub, mul_one, hc.eq]
  have hqM : q ∈ M := by
    change q ∈ (M : Set (K →L[ℂ] K)); rw [← hVNA]
    intro Z hZ
    have hZstar : star Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)) := by
      intro X hX
      have h := congrArg star (hZ (star X) (star_mem hX))
      simpa [star_mul] using h.symm
    exact (hL_comm Z (Commute.cfc_real (a := y) (b := Z) (hZ y hyM) g)
      (Commute.cfc_real (a := y) (b := star Z) (hZstar y hyM) g)).eq.symm
  have hA_fac : A = cfc kfun y * y := by
    have h1 : cfc kfun y * y = cfc (fun s => kfun s * s) y := by
      conv_lhs => arg 2; rw [← cfc_id ℝ y]
      exact (cfc_mul (f := kfun) (g := id) (a := y) hk_cont.continuousOn continuousOn_id).symm
    rw [h1]
    apply cfc_congr
    intro s _
    dsimp only [g, kfun]
    rcases le_total s c with hsc | hcs
    · rw [max_eq_left (by linarith : s - c ≤ 0), zero_div, zero_mul]
    · rw [max_eq_right (by linarith : 0 ≤ s - c), max_eq_right hcs]
      have hspos : 0 < s := lt_of_lt_of_le hc_pos hcs
      field_simp [hspos.ne']
  have hqr : q * r = q := by
    have hy_one_sub : y * (1 - r) = 0 := by
      dsimp only [y]
      calc star x * x * (1 - r) = star x * (x - x * r) := by noncomm_ring
        _ = 0 := by rw [hxr, sub_self, mul_zero]
    have hA_one_sub : A * (1 - r) = 0 := by
      rw [hA_fac, mul_assoc, hy_one_sub, mul_zero]
    have hq_one_sub : q * (1 - r) = 0 := by
      apply ContinuousLinearMap.ext; intro u
      have huL : (1 - r) u ∈ L := by
        change A ((1 - r) u) = 0
        exact congrArg (fun f : K →L[ℂ] K => f u) hA_one_sub
      have h1 : L.starProjection ((1 - r) u) = (1 - r) u :=
        Submodule.starProjection_eq_self_iff.mpr huL
      change (1 - r) u - L.starProjection ((1 - r) u) = 0
      rw [h1, sub_self]
    rw [mul_sub, mul_one] at hq_one_sub
    exact (sub_eq_zero.mp hq_one_sub).symm
  have hAzzy : A * (z * z * y - 1) = 0 := by
    have hzzy_cfc : z * z * y - 1 = cfc (fun s => hfun s * hfun s * s - 1) y := by
      have h1 : z * z = cfc (fun s => hfun s * hfun s) y :=
        (cfc_mul (f := hfun) (g := hfun) (a := y) hh_cont.continuousOn hh_cont.continuousOn).symm
      have h2 : z * z * y = cfc (fun s => (hfun s * hfun s) * s) y := by
        rw [h1]
        conv_lhs => arg 2; rw [← cfc_id ℝ y]
        exact (cfc_mul (f := fun s => hfun s * hfun s) (g := id) (a := y)
          (hh_cont.mul hh_cont).continuousOn continuousOn_id).symm
      rw [h2]
      have h1c : (1 : K →L[ℂ] K) = cfc (fun _ : ℝ => (1 : ℝ)) y := by
        rw [cfc_const (1 : ℝ) y, map_one]
      rw [h1c]
      exact (cfc_sub (f := fun s => hfun s * hfun s * s) (g := fun _ => (1 : ℝ)) (a := y)
        ((hh_cont.mul hh_cont).mul continuous_id).continuousOn continuousOn_const).symm
    rw [hzzy_cfc]
    have hmul : A * cfc (fun s => hfun s * hfun s * s - 1) y =
        cfc (fun s => g s * (hfun s * hfun s * s - 1)) y :=
      (cfc_mul (f := g) (g := fun s => hfun s * hfun s * s - 1) (a := y)
        hg_cont.continuousOn (((hh_cont.mul hh_cont).mul continuous_id).sub continuous_const).continuousOn).symm
    rw [hmul]
    have hz : ∀ s ∈ spectrum ℝ y, g s * (hfun s * hfun s * s - 1) = 0 := by
      intro s _
      dsimp only [g, hfun]
      rcases le_total s c with hsc | hcs
      · rw [max_eq_left (by linarith : s - c ≤ 0), zero_mul]
      · rw [max_eq_right hcs]
        have hspos : 0 < s := lt_of_lt_of_le hc_pos hcs
        have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hspos.le
        have hsne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hspos).ne'
        have h1 : (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ * s - 1 = 0 := by
          field_simp [hsne]; linarith
        rw [h1, mul_zero]
    rw [cfc_congr hz, cfc_const (0 : ℝ) y, map_zero]
  have hqzzy : q * (z * z * y) = q := by
    have hq_sub : q * (z * z * y - 1) = 0 := by
      apply ContinuousLinearMap.ext; intro u
      have huL : (z * z * y - 1) u ∈ L := by
        change A ((z * z * y - 1) u) = 0
        exact congrArg (fun f : K →L[ℂ] K => f u) hAzzy
      have h1 : L.starProjection ((z * z * y - 1) u) = (z * z * y - 1) u :=
        Submodule.starProjection_eq_self_iff.mpr huL
      change (z * z * y - 1) u - L.starProjection ((z * z * y - 1) u) = 0
      rw [h1, sub_self]
    rw [mul_sub, mul_one] at hq_sub
    exact sub_eq_zero.mp hq_sub
  have hcomm_zy : Commute z y := Commute.cfc_real (a := y) (b := y) (Commute.refl y) hfun
  let w : K →L[ℂ] K := x * z * q
  have hwM : w ∈ M := M.mul_mem (M.mul_mem hxM hzM) hqM
  have hw_init : star w * w = q := by
    dsimp only [w]
    rw [star_mul, star_mul, hq_proj.isSelfAdjoint.star_eq, hz_sa]
    calc q * z * star x * (x * z * q) = q * z * (star x * x) * z * q := by noncomm_ring
      _ = q * (z * (y * z)) * q := by dsimp only [y]; noncomm_ring
      _ = q * (z * (z * y)) * q := by rw [← hcomm_zy.eq]
      _ = (q * (z * z * y)) * q := by noncomm_ring
      _ = q * q := by rw [hqzzy]
      _ = q := hq_proj.isIdempotentElem.eq
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hw_init; exact hq_ne hw_init.symm
  have hw_triple : w * star w * w = w := by
    calc w * star w * w = w * (star w * w) := by noncomm_ring
      _ = (x * z * q) * q := by rw [hw_init]
      _ = x * z * (q * q) := by noncomm_ring
      _ = w := by rw [hq_proj.isIdempotentElem.eq]
  have hew : e * w = w := by
    dsimp only [w]
    calc e * (x * z * q) = (e * x) * z * q := by noncomm_ring
      _ = x * z * q := by rw [hex]
  exact ⟨w, hwM, hw_ne, hw_triple, by rw [hw_init, hqr], hew⟩

private structure LinkDecomp (M : StarSubalgebra ℂ (K →L[ℂ] K)) (r : K →L[ℂ] K) where
  S : Set (K →L[ℂ] K)
  mem : ∀ u ∈ S, u ∈ M
  nonzero : ∀ u ∈ S, u ≠ 0
  triple : ∀ u ∈ S, u * star u * u = u
  init_le : ∀ u ∈ S, (star u * u) * r = star u * u
  cross : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → star u * w = 0
  dense_span : (Submodule.span ℂ {y : K | ∃ u ∈ S, ∃ x : K, u x = y}).topologicalClosure = ⊤

private lemma exists_link_decomp {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : IsVNA M) (hFac : IsFactor M) {r : K →L[ℂ] K}
    (hrM : r ∈ M) (hr : IsStarProjection r) (hrne : r ≠ 0) :
    Nonempty (LinkDecomp M r) := by
  classical
  let IsGood (S : Set (K →L[ℂ] K)) : Prop :=
    (∀ u ∈ S, u ∈ M) ∧ (∀ u ∈ S, u ≠ 0) ∧ (∀ u ∈ S, u * star u * u = u) ∧
    (∀ u ∈ S, (star u * u) * r = star u * u) ∧
    (∀ u ∈ S, ∀ w ∈ S, u ≠ w → star u * w = 0)
  have hchain : ∀ c ⊆ {S | IsGood S}, IsChain (· ⊆ ·) c →
      ∃ ub ∈ {S | IsGood S}, ∀ S ∈ c, S ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_, ?_⟩, fun S hS => Set.subset_sUnion_of_mem hS⟩
    · rintro u ⟨S, hS, hu⟩; exact (hc hS).1 u hu
    · rintro u ⟨S, hS, hu⟩; exact (hc hS).2.1 u hu
    · rintro u ⟨S, hS, hu⟩; exact (hc hS).2.2.1 u hu
    · rintro u ⟨S, hS, hu⟩; exact (hc hS).2.2.2.1 u hu
    · rintro u ⟨S₁, hS₁, hu⟩ w ⟨S₂, hS₂, hw⟩ hne
      rcases hch.total hS₁ hS₂ with h12 | h21
      · exact (hc hS₂).2.2.2.2 u (h12 hu) w hw hne
      · exact (hc hS₁).2.2.2.2 u hu w (h21 hw) hne
  obtain ⟨S, hS_max⟩ := zorn_subset {S | IsGood S} hchain
  have hS : IsGood S := hS_max.prop
  let L : Submodule ℂ K := (Submodule.span ℂ {y : K | ∃ u ∈ S, ∃ x : K, u x = y}).topologicalClosure
  haveI : CompleteSpace L := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  haveI : L.HasOrthogonalProjection := inferInstance
  have hL_top : L = ⊤ := by
    let e : K →L[ℂ] K := 1 - L.starProjection
    have he_proj : IsStarProjection e := isStarProjection_one_sub' (starProjection_of_sub L)
    have hPL_M : L.starProjection ∈ M := by
      change L.starProjection ∈ (M : Set (K →L[ℂ] K)); rw [← hVNA]
      intro Z hZ
      have hinv : ∀ W ∈ Set.centralizer (M : Set (K →L[ℂ] K)), ∀ z ∈ L, W z ∈ L := by
        intro W hW z hz
        have hpre : (Submodule.span ℂ {y : K | ∃ u ∈ S, ∃ x : K, u x = y} : Set K) ⊆ W ⁻¹' (L : Set K) := by
          intro w hw
          refine Submodule.span_induction ?_ (by simp)
            (fun a b _ _ ha hb => by simp only [Set.mem_preimage, map_add]; exact L.add_mem ha hb)
            (fun c a _ ha => by simp only [Set.mem_preimage, map_smul]; exact L.smul_mem c ha) hw
          rintro _ ⟨u, hu, x, rfl⟩
          have hWu : W * u = u * W := (hW u (hS.1 u hu)).symm
          have h1 : W (u x) = u (W x) := congrArg (fun f : K →L[ℂ] K => f x) hWu
          rw [Set.mem_preimage, h1]
          exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, W x, rfl⟩)
        have hcl : IsClosed (W ⁻¹' (L : Set K)) :=
          (Submodule.isClosed_topologicalClosure _).preimage W.continuous
        have := closure_mono hpre hz
        rwa [hcl.closure_eq] at this
      have hZstar : star Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)) := by
        intro X hX
        have h := congrArg star (hZ (star X) (star_mem hX))
        simpa [star_mul] using h.symm
      exact (starProjection_commute_of_invariant L Z (hinv Z hZ) (hinv (star Z) hZstar)).eq.symm
    have heM : e ∈ M := M.sub_mem M.one_mem hPL_M
    have he0 : e = 0 := by
      by_contra he_ne
      have hex : ∃ b ∈ M, e * b * r ≠ 0 := by
        by_contra h; push Not at h
        have hcs := central_support_eq_one hVNA hFac hrM hrne
        apply he_ne; apply ContinuousLinearMap.ext; intro x
        let Ls : Submodule ℂ K :=
          (Submodule.span ℂ {y : K | ∃ a ∈ M, ∃ u : K, a (r u) = y}).topologicalClosure
        haveI : CompleteSpace Ls := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
        haveI : Ls.HasOrthogonalProjection := inferInstance
        have hxLs : x ∈ Ls := by
          have h1 : Ls.starProjection x = x := congrArg (fun f : K →L[ℂ] K => f x) hcs
          rw [← h1]; exact Submodule.starProjection_apply_mem Ls x
        have hpre : (Submodule.span ℂ {y : K | ∃ a ∈ M, ∃ u : K, a (r u) = y} : Set K) ⊆
            {y : K | e y = 0} := by
          intro w hw
          refine Submodule.span_induction ?_ (by simp)
            (fun a b _ _ ha hb => by simp only [Set.mem_setOf_eq, map_add]; rw [ha, hb, add_zero])
            (fun c a _ ha => by simp only [Set.mem_setOf_eq, map_smul]; rw [ha, smul_zero]) hw
          rintro _ ⟨a, ha, u, rfl⟩
          exact congrArg (fun f : K →L[ℂ] K => f u) (h a ha)
        have hcl : IsClosed {y : K | e y = 0} := isClosed_singleton.preimage e.continuous
        have := closure_mono hpre hxLs
        rwa [hcl.closure_eq] at this
      obtain ⟨b, hbM, hx_ne⟩ := hex
      set x : K →L[ℂ] K := e * b * r
      have hxM : x ∈ M := M.mul_mem (M.mul_mem heM hbM) hrM
      have hex' : e * x = x := by
        dsimp only [x]; rw [← mul_assoc, ← mul_assoc, he_proj.isIdempotentElem.eq]
      have hxr' : x * r = x := by
        dsimp only [x]; rw [mul_assoc, hr.isIdempotentElem.eq]
      obtain ⟨w, hwM, hw_ne, hw_triple, hw_init, hew⟩ :=
        exists_link_below hVNA he_proj hr hxM hx_ne hex' hxr'
      have hw_orth : ∀ u ∈ S, star u * w = 0 := by
        intro u hu
        have heu : e * u = 0 := by
          apply ContinuousLinearMap.ext; intro y
          have hmem : u y ∈ L :=
            Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, y, rfl⟩)
          have h1 : L.starProjection (u y) = u y := Submodule.starProjection_eq_self_iff.mpr hmem
          change u y - L.starProjection (u y) = 0
          rw [h1, sub_self]
        have huse : star u * e = 0 := by
          simpa only [star_mul, he_proj.isSelfAdjoint.star_eq, star_zero] using congrArg star heu
        calc star u * w = star u * (e * w) := by rw [hew]
          _ = (star u * e) * w := by noncomm_ring
          _ = 0 := by rw [huse, zero_mul]
      have hw_not_mem : w ∉ S := by
        intro hwS
        have h0 := hw_orth w hwS
        have : ‖w‖ * ‖w‖ = 0 := by rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
        exact hw_ne (norm_eq_zero.mp (mul_self_eq_zero.mp this))
      have hS'_good : IsGood (insert w S) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rintro u (rfl | hu); exact hwM; exact hS.1 u hu
        · rintro u (rfl | hu); exact hw_ne; exact hS.2.1 u hu
        · rintro u (rfl | hu); exact hw_triple; exact hS.2.2.1 u hu
        · rintro u (rfl | hu); exact hw_init; exact hS.2.2.2.1 u hu
        · rintro u (rfl | hu) z (rfl | hz) hne
          · exact absurd rfl hne
          · simpa only [star_mul, star_star, star_zero] using congrArg star (hw_orth z hz)
          · exact hw_orth u hu
          · exact hS.2.2.2.2 u hu z hz hne
      exact hw_not_mem (hS_max.2 hS'_good (Set.subset_insert w S) (Set.mem_insert w S))
    rw [Submodule.eq_top_iff']
    intro x
    have h1 : L.starProjection x = x := by
      have h2 : e x = 0 := by rw [he0]; rfl
      change x - L.starProjection x = 0 at h2
      exact (sub_eq_zero.mp h2).symm
    rw [← h1]
    exact Submodule.starProjection_apply_mem L x
  exact ⟨⟨S, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hL_top⟩⟩

end
end Atomic
namespace Atomic
open OAI.KadisonSimilarity
open ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder
noncomputable section

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : StarSubalgebra ℂ (Op K)} {p : Op K}

private lemma corner_scalar (hv : IsVNA M) (hp : p ∈ M) (he : IsStarProjection p)
    (hn : p ≠ 0) (hm : MinimalIn M p) (a : Op K) (ha : a ∈ M)
    (hl : p * a = a) (hr : a * p = a) : ∃ z : ℂ, a = z • p := by
  have hst : star p = p := he.isSelfAdjoint
  have hsl : p * star a = star a := by simpa only [star_mul, hst] using congrArg star hr
  have hsr : star a * p = star a := by simpa only [star_mul, hst] using congrArg star hl
  obtain ⟨x, hx⟩ := minimal_scalar M hv p hp he hn hm (a + star a)
    (by show star _ = _; simp [add_comm]) (M.add_mem ha (M.star_mem' ha))
    (by rw [mul_add, hl, hsl]) (by rw [add_mul, hr, hsr])
  obtain ⟨y, hy⟩ := minimal_scalar M hv p hp he hn hm (Complex.I • (a - star a))
    (by show star _ = _; rw [star_smul, star_sub, star_star, Complex.star_def,
        Complex.conj_I, neg_smul, ← smul_neg, neg_sub])
    (M.smul_mem (M.sub_mem ha (M.star_mem' ha)) _)
    (by rw [mul_smul_comm, mul_sub, hl, hsl]) (by rw [smul_mul_assoc, sub_mul, hr, hsr])
  refine ⟨(2:ℂ)⁻¹ * ((x:ℂ) - Complex.I * (y:ℂ)), ?_⟩
  rw [mul_smul, sub_smul, ← hx, mul_smul, ← hy, smul_smul, Complex.I_mul_I,
    neg_one_smul, sub_neg_eq_add, add_add_sub_cancel, ← two_smul ℂ,
    inv_smul_smul₀ (by norm_num)]

variable (D : LinkDecomp M p)
private lemma init_eq (hm : MinimalIn M p) (u : D.S) : star (u : Op K) * u.val = p := by
  have hu := D.triple u u.property
  have hpr : IsStarProjection (star u.val * u.val) := by
    refine ⟨?_, IsSelfAdjoint.star_mul_self _⟩
    change star u.val * u.val * (star u.val * u.val) = _
    rw [← mul_assoc, mul_assoc (star u.val) u.val, mul_assoc, hu]
  rcases hm _ (M.mul_mem (M.star_mem' (D.mem _ u.property)) (D.mem _ u.property)) hpr
      (D.init_le _ u.property) with hz | h
  · rw [mul_assoc, hz, mul_zero] at hu
    exact (D.nonzero _ u.property hu.symm).elim
  exact h

private lemma right_total (a : Op K) (h : ∀ i : D.S, a * i.val = 0) : a = 0 := by
  have hl : (⊤ : Submodule ℂ K) ≤ a.ker := by
    rw [← D.dense_span]
    refine Submodule.topologicalClosure_minimal _ ?_ a.isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,x,rfl⟩
    exact DFunLike.congr_fun (h ⟨u,hu⟩) x
  exact ContinuousLinearMap.ext fun x => hl (Submodule.mem_top (R := ℂ) (x := x))

private lemma left_total (a : Op K) (h : ∀ i : D.S, star i.val * a = 0) : a = 0 := by
  apply star_eq_zero.mp
  apply right_total D
  intro i
  simpa only [star_mul, star_star, star_zero] using congrArg star (h i)

private lemma blocks_commute (hv : IsVNA M) (hp : p ∈ M) (he : IsStarProjection p)
    (hn : p ≠ 0) (hm : MinimalIn M p) (Y : Op K)
    (hoff : ∀ i j : D.S, i ≠ j → star i.val * Y * j.val = 0)
    (hd : ∀ i j : D.S, star i.val * Y * i.val = star j.val * Y * j.val)
    (a : Op K) (ha : a ∈ M) : Y * a = a * Y := by
  have hi (i : D.S) : i.val * p = i.val := by
    have h := D.triple _ i.property
    rwa [mul_assoc, init_eq D hm i] at h
  have hs (i : D.S) : p * star i.val = star i.val := by
    simpa only [star_mul, he.isSelfAdjoint.star_eq] using congrArg star (hi i)
  let B (i : D.S) := star i.val * Y * i.val
  have hL (i : D.S) : star i.val * Y = B i * star i.val := by
    apply sub_eq_zero.mp
    apply right_total D
    intro j
    rw [sub_mul, mul_assoc (B i)]
    by_cases h : i = j
    · subst j
      rw [init_eq D hm i, show B i * p = B i by unfold B; rw [mul_assoc, hi], sub_self]
    · rw [D.cross _ i.property _ j.property (fun e => h (Subtype.ext e)), mul_zero, hoff i j h,
        sub_self]
  have hR (j : D.S) : Y * j.val = j.val * B j := by
    apply sub_eq_zero.mp
    apply left_total D
    intro i
    rw [mul_sub, ← mul_assoc, ← mul_assoc]
    by_cases h : i = j
    · subst i
      rw [init_eq D hm j, show p * B j = B j by unfold B; rw [← mul_assoc, ← mul_assoc, hs],
        sub_self]
    · rw [D.cross _ i.property _ j.property (fun e => h (Subtype.ext e)), zero_mul, hoff i j h,
        sub_self]
  apply sub_eq_zero.mp
  apply left_total D
  intro i
  apply right_total D
  intro j
  obtain ⟨z,hz⟩ := corner_scalar hv hp he hn hm (star i.val * a * j.val)
    (M.mul_mem (M.mul_mem (M.star_mem' (D.mem _ i.property)) ha) (D.mem _ j.property))
    (by rw [← mul_assoc, ← mul_assoc, hs]) (by rw [mul_assoc, hi])
  rw [mul_sub, sub_mul, ← mul_assoc (star i.val) Y, hL, mul_assoc (B i), mul_assoc (B i),
    ← mul_assoc (star i.val) a Y, mul_assoc _ Y, hR, ← mul_assoc _ j.val, hz,
    mul_smul_comm, smul_mul_assoc, show B i * p = B i by unfold B; rw [mul_assoc, hi],
    show p * B j = B j by unfold B; rw [← mul_assoc, ← mul_assoc, hs],
    show B i = B j from hd i j, sub_self]

section Finite
variable {I : Type} [Fintype I]
private lemma mean_block (f : I → Op K) (x y : Op K) :
    x * finiteMean f * y = finiteMean (fun i => x * f i * y) := by
  simp only [finiteMean, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]

private lemma mean_close [Nonempty I] (T : Op K) (f : I → Op K) {r : ℝ}
    (h : ∀ i, ‖f i - T‖ ≤ r) : ‖finiteMean f - T‖ ≤ r := by
  simpa only [finiteMean_sub, finiteMean_const] using
    (norm_finiteMean_le (fun i => f i - T) h)

private def eps (s : I → Bool) (i : I) : ℂ := if s i then 1 else -1

private lemma sign_cancel [DecidableEq I] (i j : I) (h : i ≠ j) (X : Op K) :
    finiteMean (fun s : I → Bool => eps s i • (eps s j • X)) = 0 := by
  classical
  let flip (s : I → Bool) := Function.update s i (!(s i))
  have hi : Function.Involutive flip := by
    intro s
    ext k
    by_cases hk : k = i
    · subst k; simp [flip]
    · simp [flip, Function.update_of_ne hk]
  let f := fun s : I → Bool => eps s i • (eps s j • X)
  have hz : (∑ s, f s) = -(∑ s, f s) := by
    conv_lhs => rw [← Equiv.sum_comp (hi.toPerm) f]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s _
    change f (flip s) = - f s
    simp only [flip, f, eps, Function.update_self, Function.update_of_ne h.symm]
    cases s i <;> cases s j <;> simp
  have h0 : (∑ s, f s) = 0 := by
    apply (smul_eq_zero.mp (show (2:ℂ) • (∑ s, f s) = 0 by
      rw [two_smul, ← sub_neg_eq_add, ← hz, sub_self])).resolve_left
    norm_num
  exact (congrArg ((Fintype.card (I → Bool) : ℂ)⁻¹ • ·) h0).trans (smul_zero _)

private lemma finite_blocks (T : Op K) (v : I → Op K) (hv : ∀ i, v i ∈ M)
    (hi : ∀ i, star (v i) * v i = p) (hr : ∀ i, v i * p = v i)
    (hl : ∀ i, p * star (v i) = star (v i))
    (hc : ∀ i j, i ≠ j → star (v i) * v j = 0) :
    ∃ Y : Op K, ‖Y - T‖ ≤ commSeminorm M T ∧
      (∀ i j, i ≠ j → star (v i) * Y * v j = 0) ∧
      (∀ i j, star (v i) * Y * v i = star (v j) * Y * v j) := by
  classical
  let W (σ : Equiv.Perm I) (s : I → Bool) : Op K :=
    ∑ i, eps s i • (v i * star (v (σ i)))
  have hW (σ s) : W σ s ∈ M :=
    M.sum_mem fun i _ => M.smul_mem (M.mul_mem (hv i) (M.star_mem' (hv (σ i)))) _
  have row (σ s i) : star (v i) * W σ s = eps s i • star (v (σ i)) := by
    unfold W
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [mul_smul_comm, ← mul_assoc, hi, hl]
    · intro j _ hj
      rw [mul_smul_comm, ← mul_assoc, hc _ _ hj.symm, zero_mul, smul_zero]
    · simp
  have col (σ s i) : star (W σ s) * v i = eps s i • v (σ i) := by
    have e := congrArg star (row σ s i)
    simpa only [star_mul, star_star, star_smul, show star (eps s i) = eps s i by
      unfold eps; split <;> simp] using e
  have prod (σ s i) : star (v i) * W σ s * star (W σ s) = star (v i) := by
    rw [row, smul_mul_assoc]
    have eq : star (v (σ i)) * star (W σ s) = eps s i • star (v i) := by
      unfold W
      rw [star_sum, Finset.mul_sum, Finset.sum_eq_single i]
      · rw [star_smul, star_mul, star_star, mul_smul_comm, ← mul_assoc, hi, hl]
        unfold eps; split <;> simp
      · intro j _ hj
        rw [star_smul, star_mul, star_star, mul_smul_comm, ← mul_assoc,
          hc _ _ (σ.injective.ne hj.symm), zero_mul, smul_zero]
      · simp
    rw [eq]
    unfold eps; split <;> simp
  have hn (σ s) : ‖W σ s‖ ≤ 1 := by
    have e : star (W σ s) * W σ s * star (W σ s) = star (W σ s) := by
      let w := W σ s
      change star (W σ s) * w * star w = star (W σ s)
      simp only [W, star_sum, star_smul, star_mul, star_star, Finset.sum_mul, smul_mul_assoc]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc (v (σ i)), mul_assoc (v (σ i)), prod]
    have hp' : IsStarProjection (star (W σ s) * W σ s) :=
      ⟨by show _ * _ = _; rw [← mul_assoc, e], IsSelfAdjoint.star_mul_self _⟩
    have := hp'.norm_le
    rw [CStarRing.norm_star_mul_self] at this
    nlinarith [norm_nonneg (W σ s)]
  let A (σ : Equiv.Perm I) (s : I → Bool) :=
    T + W σ s * (T * star (W σ s) - star (W σ s) * T)
  have close (σ s) : ‖A σ s - T‖ ≤ commSeminorm M T := by
    unfold A
    rw [add_sub_cancel_left]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hn σ s)).trans
      (norm_comm_le_commSeminorm (M.star_mem' (hW σ s)) (by rw [norm_star]; exact hn σ s)))
  have entry (σ s i j) : star (v i) * A σ s * v j =
      eps s i • (eps s j • (star (v (σ i)) * T * v (σ j))) := by
    unfold A
    rw [mul_add, ← mul_assoc, mul_sub, ← mul_assoc _ (star (W σ s)) T, prod,
        add_sub_cancel, ← mul_assoc, mul_assoc _ (star (W σ s)) (v j), col, row,
        mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_comm]
  let F := fun σ => finiteMean (A σ)
  refine ⟨finiteMean F, mean_close T _ (fun σ => mean_close T _ (close σ)), ?_, ?_⟩
  · intro i j hij
    simp only [F, mean_block, entry, sign_cancel i j hij, finiteMean_const]
  · intro i j
    have diag (k : I) (σ : Equiv.Perm I) :
        star (v k) * F σ * v k = star (v (σ k)) * T * v (σ k) := by
      unfold F
      rw [mean_block, ← finiteMean_const (Γ := I → Bool) (star (v (σ k)) * T * v (σ k))]
      congr 1
      funext s
      rw [entry]; unfold eps; split <;> simp
    simp only [mean_block, diag]
    unfold finiteMean
    congr 1
    apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j))
    intro σ
    simp
end Finite

open Filter ContinuousLinearMapWOT
open scoped Topology
private lemma close_commutant (hv : IsVNA M) (hf : IsFactor M)
    (hp : p ∈ M) (he : IsStarProjection p) (hn : p ≠ 0)
    (hm : MinimalIn M p) (T : Op K) :
    ∃ Y : Op K, ‖Y - T‖ ≤ commSeminorm M T ∧ ∀ a ∈ M, Y * a = a * Y := by
  classical
  obtain ⟨L⟩ := exists_link_decomp hv hf hp he hn
  let r := commSeminorm M T
  have hr := commSeminorm_nonneg M T
  have eht (i : L.S) : i.val * p = i.val := by
    have h := L.triple _ i.property
    rwa [mul_assoc, init_eq L hm i] at h
  have ex (F : Finset L.S) := finite_blocks (M := M) (I := F) T
    (fun i => i.val.val) (fun i => L.mem _ i.val.property)
    (fun i => init_eq L hm i.val) (fun i => eht i.val)
    (fun i => by simpa only [star_mul, he.isSelfAdjoint.star_eq] using congrArg star (eht i.val))
    (fun i j h => L.cross _ i.val.property _ j.val.property
      (fun e => h (Subtype.ext (Subtype.ext e))))
  choose A hclose hoff hdiag using ex
  have hbound : ∀ F, ‖A F‖ ≤ r + ‖T‖ := fun F =>
    (norm_le_insert' (A F) T).trans (by rw [add_comm]; exact add_le_add_left (hclose F) _)
  obtain ⟨Y, _, hc⟩ := exists_weakOperator_net_cluster atTop A
    (add_nonneg hr (norm_nonneg T)) hbound
  refine ⟨Y, norm_sub_le_of_weakOperator_net_cluster A Y T hc hr
    (Eventually.of_forall hclose), blocks_commute L hv hp he hn hm Y ?_ ?_⟩
  · intro i j hij
    have hclosed : IsClosed {B : K →WOT[ℂ] K |
        ofCLM (star i.val) * B * ofCLM j.val = 0} :=
      isClosed_eq ((continuous_id.const_mul _).mul_const _) continuous_const
    apply ofCLM_injective
    simp only [ofCLM_mul, ofCLM_zero]
    refine hclosed.mem_of_mapClusterPt hc ?_
    filter_upwards [eventually_ge_atTop ({i,j} : Finset L.S)] with F hF
    exact congrArg ofCLM (hoff F ⟨i,hF (by simp)⟩ ⟨j,hF (by simp)⟩ (fun e => hij (congrArg Subtype.val e)))
  · intro i j
    have hclosed : IsClosed {B : K →WOT[ℂ] K |
        ofCLM (star i.val) * B * ofCLM i.val = ofCLM (star j.val) * B * ofCLM j.val} :=
      isClosed_eq ((continuous_id.const_mul _).mul_const _) ((continuous_id.const_mul _).mul_const _)
    apply ofCLM_injective
    simp only [ofCLM_mul, ofCLM_zero]
    refine hclosed.mem_of_mapClusterPt hc ?_
    filter_upwards [eventually_ge_atTop ({i,j} : Finset L.S)] with F hF
    exact congrArg ofCLM (hdiag F ⟨i,hF (by simp)⟩ ⟨j,hF (by simp)⟩)
end
end Atomic

open OAI.KadisonSimilarity
theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1.H2 := by
  intro K _ _ _ _ M hM hf hp T n X D Q hX hD hQ
  obtain ⟨p, hp, he, hn, hm⟩ := hp
  obtain ⟨Y, hY, hcomm⟩ := Atomic.close_commutant hM hf hp he hn hm T
  let V := amplify Y n
  have hc : V * Q = Q * V := by
    ext w i
    change V (Q w) i = Q (V w) i
    rw [amplify_apply, hQ, hQ, map_sum]
    exact Finset.sum_congr rfl fun j _ => DFunLike.congr_fun (hcomm _ (hX i j)) (w j)
  have e : D - V = amplify (T - Y) n := by
    ext w i
    change D w i - amplify Y n w i = _
    rw [hD, amplify_apply, amplify_apply]; rfl
  have hle : ‖D - V‖ ≤ Atomic.commSeminorm M T := by
    rw [e]; exact (norm_amplify_le _ _).trans (by rw [norm_sub_rev]; exact hY)
  rw [show D * Q - Q * D = (D - V) * Q - Q * (D - V) by rw [sub_mul, mul_sub, hc]; abel]
  exact (norm_commutator_le (D - V) Q).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (by norm_num) hle (norm_nonneg _) (by norm_num)) (norm_nonneg _))
