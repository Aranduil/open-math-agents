import OMAStatements.S_arxiv_2412_20094
import Mathlib

-- Credit: @ywb10150011
/-!
# Norm convergence on thin Reissner–Mindlin domains

Buoso and Ferraresso, arXiv 2412.20094, conjecture following (6.2).
Lean statement contributed by @xdaybreakerx.

The raw field contains values and all first derivatives. The energy uses
only the symmetric part of the rotation gradient. We compare two weak
equations in this larger space of pointwise data.

* The test map averages horizontal components. Its gradient defect is
  estimated by a thin boundary layer argument and Korn estimates on
  small patches containing whole sections.
* For the reverse comparison, localized inward translations of the
  minimizer give a square root modulus for its gradient. Difference
  quotients then supply a regular approximation of its divergence.
* A transverse rotation linear in the centered transverse coordinates
  realizes the relaxed strain up to the desired error.

All estimates are uniform in the forcing. The constants may depend on
the two dimensions, the geometry and the fixed material parameters.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
noncomputable section
namespace P
open OMA.S_arxiv_2412_20094

/-! ## Pointwise jets, elastic energy and loads -/

section
abbrev V (I : Type) := I → ℝ
abbrev M (I : Type) := I → V I
abbrev Z (I : Type) := V I × ℝ
abbrev J (I : Type) := Z I × M I × V I
abbrev Field (I : Type) := V I → J I

variable {I : Type}

def fld (u : Field I) : PlateField I :=
  ⟨fun x => (u x).1.1, fun x => (u x).1.2, fun x => (u x).2.1, fun x => (u x).2.2⟩

variable [Fintype I]

def str (I : Type) [Fintype I] : J I →L[ℝ] J I := LinearMap.toContinuousLinearMap {
  toFun u := (u.1, symmetricPart u.2.1, u.2.2)
  map_add' u v := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i j
    simp [symmetricPart]
    ring
  map_smul' c u := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i j
    simp [symmetricPart]
    ring }

def tr (A : M I) := ∑ i, A i i

def work (t : ℝ) (f g : Z I) := t * dot f.1 g.1 + f.2 * g.2

def en (a b s t : ℝ) (u v : J I) :=
  a * (∑ i, dot (u.2.1 i) (v.2.1 i)) + b * tr u.2.1 * tr v.2.1 +
    s * dot (u.2.2 - u.1.1) (v.2.2 - v.1.1) + t * dot u.1.1 v.1.1 + u.1.2 * v.1.2

lemma symTr (A : M I) : tr (symmetricPart A) = tr A := by
  exact Finset.sum_congr rfl fun i _ => by unfold symmetricPart; ring

lemma pf_eq (μ : Measure (V I)) (a b s t : ℝ) (u v : Field I) :
    plateForm μ a b s t (fld u) (fld v) =
      ∫ x, en a b s t (str I (u x)) (str I (v x)) ∂μ := by
  unfold plateForm
  refine integral_congr_ae (.of_forall fun x => ?_)
  change _ = a * (∑ i, dot (symmetricPart (u x).2.1 i) (symmetricPart (v x).2.1 i)) +
    b * tr (symmetricPart (u x).2.1) * tr (symmetricPart (v x).2.1) + _
    + t * dot (u x).1.1 (v x).1.1 + (u x).1.2 * (v x).1.2
  rw [symTr,symTr]
  rfl

abbrev Bi (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := E →L[ℝ] F →L[ℝ] ℝ

def sbil {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → E → ℝ) (h : ∀ x y, f x y = f y x)
    (ha : ∀ x y z, f (x+y) z = f x z + f y z)
    (hc : ∀ (c : ℝ) x y, f (c • x) y = c * f x y) : Bi E E :=
  (LinearMap.mk₂ ℝ f ha hc
    (fun x y z => by rw [h,ha,h y x,h z x])
    (fun c x y => by rw [h,hc,h y x]; rfl)).toContinuousBilinearMap

lemma dot_comm (x y : V I) : dot x y = dot y x :=
  Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

lemma dot_add (x y z : V I) : dot (x+y) z = dot x z + dot y z := by
  simp [dot,add_mul,Finset.sum_add_distrib]

lemma dot_mul (c : ℝ) (x y : V I) : dot (c • x) y = c * dot x y := by
  simp [dot,mul_assoc,Finset.mul_sum]

def wt (I : Type) [Fintype I] (t : ℝ) : Bi (Z I) (Z I) :=
  sbil (work t)
    (fun f g => by unfold work; rw [dot_comm, mul_comm f.2])
    (fun f g u => by simp only [work, Prod.fst_add, Prod.snd_add, dot_add]; ring)
    (fun c f g => by simp only [work, Prod.smul_fst, Prod.smul_snd, dot_mul, smul_eq_mul]; ring)

lemma en_sym (a b s t : ℝ) (u v : J I) : en a b s t u v = en a b s t v u := by
  unfold en
  simp_rw [dot_comm (u.2.1 _) (v.2.1 _)]
  rw [dot_comm (u.2.2 - u.1.1),dot_comm u.1.1]
  ring

def el (I : Type) [Fintype I] (a b s t : ℝ) : Bi (J I) (J I) :=
  sbil (en a b s t) (en_sym a b s t)
    (fun u v w => by
      have e : (u.2.2 + v.2.2) - (u.1.1 + v.1.1) = (u.2.2-u.1.1)+(v.2.2-v.1.1) := by abel
      simp only [en, tr, Prod.fst_add, Prod.snd_add, e, Pi.add_apply, dot_add,
        Finset.sum_add_distrib]
      ring)
    (fun c u v => by
      simp only [en, tr, Prod.smul_fst, Prod.smul_snd, ← smul_sub, Pi.smul_apply, dot_mul,
        smul_eq_mul, ← Finset.mul_sum]
      ring)
end

/-! ## Coercivity and the material parameters -/

section
lemma finite_coercive {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B : Bi E E) (hp : ∀ x : E, x ≠ 0 → 0 < B x x) : IsCoercive B := by
  by_cases h : (Metric.sphere (0:E) 1).Nonempty
  · obtain ⟨x,hx,hmin⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn h
      (show Continuous (fun z => B z z) by fun_prop).continuousOn
    have px := hp x (by intro e; simp [e] at hx)
    refine ⟨_,px,fun y => ?_⟩
    by_cases hy : y = 0
    · simp [hy]
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have z : ‖y‖⁻¹ • y ∈ Metric.sphere (0:E) 1 := by
      simp [norm_smul,hn.ne']
    have e : B x x ≤ B (‖y‖⁻¹ • y) (‖y‖⁻¹ • y) := hmin z
    simp only [map_smul, smul_apply, smul_eq_mul] at e
    field_simp at e
    linarith only [e]
  · refine ⟨1,one_pos,fun y => ?_⟩
    by_cases hy : y = 0
    · simp [hy]
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    exact (h ⟨‖y‖⁻¹ • y, by simp [norm_smul,hn.ne']⟩).elim

variable {I : Type} [Fintype I] {a b s t : ℝ}

lemma dot_nn (v : V I) : 0 ≤ dot v v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma dot_pos {v : V I} (hv : v ≠ 0) : 0 < dot v v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

lemma wt_coe (I : Type) [Fintype I] (ht : 0 < t) : IsCoercive (wt I t) := by
  apply finite_coercive
  intro x hx
  change 0 < t * dot x.1 x.1 + x.2 * x.2
  by_cases h : x.1 = 0
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ht.le (dot_nn _))
      (mul_self_pos.mpr fun e => hx (Prod.ext h e))
  exact add_pos_of_pos_of_nonneg (mul_pos ht (dot_pos h)) (mul_self_nonneg _)

structure Good (I : Type) [Fintype I] (a b s t : ℝ) : Prop where
  bend : 0 < a
  bulk : 0 < a + Fintype.card I * b
  shear : 0 < s
  mass : 0 < t

lemma matrix_lower (a b : ℝ) (A : M I) :
    min a (a + Fintype.card I * b) * (∑ i, dot (A i) (A i)) ≤
      a * (∑ i, dot (A i) (A i)) + b * tr A * tr A := by
  have he : 0 ≤ ∑ i, dot (A i) (A i) := Finset.sum_nonneg (fun i _ => dot_nn _)
  rcases le_total 0 b with hb|hb
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) he).trans ?_
    nlinarith only [mul_nonneg hb (sq_nonneg (tr A))]
  have hm : tr A ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, dot (A i) (A i) := by
    refine (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i => A i i)).trans ?_
    rw [Finset.card_univ]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq]
    exact Finset.single_le_sum (f:=fun j => A i j * A i j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) he).trans
    (by linarith only [mul_le_mul_of_nonpos_left hm hb])

lemma Good.coe (h : Good I a b s t) : IsCoercive (el I a b s t) := by
  apply finite_coercive
  intro x hx
  change 0 < en a b s t x x
  have hc := lt_min h.bend h.bulk
  have p := matrix_lower a b x.2.1
  have p₁ := mul_nonneg hc.le (Finset.sum_nonneg
    (s:=Finset.univ) (fun i _ => dot_nn (x.2.1 i)))
  have p₂ := mul_nonneg h.shear.le (dot_nn (x.2.2 - x.1.1))
  have p₃ := mul_nonneg h.mass.le (dot_nn x.1.1)
  have p₄ := mul_self_nonneg x.1.2
  unfold en
  by_contra! hn
  apply hx
  have hz : x.1.1 = 0 := by
    by_contra hh
    linarith only [p,p₁,p₂,p₄,hn,mul_pos h.mass (dot_pos hh)]
  refine Prod.ext (Prod.ext hz ?_) (Prod.ext ?_ ?_)
  · by_contra hh
    linarith only [p,p₁,p₂,p₃,hn,mul_self_pos.mpr (show x.1.2 ≠ 0 from hh)]
  · funext i
    by_contra hh
    have hp : 0 < ∑ i, dot (x.2.1 i) (x.2.1 i) :=
      Finset.sum_pos' (fun _ _ => dot_nn _) ⟨i,Finset.mem_univ _,dot_pos hh⟩
    linarith only [p,p₂,p₃,p₄,hn,mul_pos hc hp]
  · by_contra hh
    have hp : x.2.2 - x.1.1 ≠ 0 := by rw [hz,sub_zero]; exact hh
    linarith only [p,p₁,p₃,p₄,hn,mul_pos h.shear (dot_pos hp)]
end

section
def red (a b : ℝ) (d : ℕ) := a * b / (a + d * b)

lemma coeff {m d : ℕ} {E k t σ : ℝ}
    (hd : 0 < d) (hE : 0 < E) (hk : 0 < k) (ht : 0 < t)
    (h₁ : -(1 / ((m : ℝ) + d)) < σ) (h₂ : σ < 1) :
    let D := E / (12 * (1 - σ ^ 2))
    let a := D * (1 - σ)
    let b := D * σ
    let s := E * k / (2 * (1 - σ) * t ^ 2)
    let r := t ^ 2 / 12
    Good (Fin (m+1) ⊕ Fin d) a b s r ∧ 0 < a + d * b ∧
    Good (Fin (m+1)) a (red a b d) s r ∧
    red a b d = D * ((1-σ)*σ / ((1-σ) + d*σ)) := by
  intro D a b s r
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  rw [← neg_div] at h₁
  have h₀ := (div_lt_iff₀ (by positivity : 0 < (m:ℝ) + d)).mp h₁
  have hσ : -1 < σ := by nlinarith
  have hD : 0 < D := by
    have hsq : 0 < 1 - σ^2 := by nlinarith
    unfold D
    positivity
  have he : 0 < 1 - σ := by linarith
  have hp : 0 < (1 - σ) + d*σ := by
    by_cases hh : 0 ≤ σ
    · positivity
    nlinarith
  have ha : 0 < a := mul_pos hD he
  have hs : 0 < s := by unfold s; positivity
  have hr : 0 < r := by unfold r; positivity
  have hx : 0 < a + d * b := by
    unfold a b
    linarith only [mul_pos hD hp]
  have hy : 0 < a + ((m:ℝ)+1+d)*b := by
    unfold a b
    linarith only [mul_pos hD (show 0 < 1+σ*((m:ℝ)+d) by linarith only [h₀])]
  refine ⟨⟨ha,?_,hs,hr⟩,hx,⟨ha,?_,hs,hr⟩,?_⟩
  · simpa using hy
  · simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one,red]
    rw [← mul_div_assoc,add_div' _ _ _ hx.ne',lt_div_iff₀ hx,zero_mul]
    linarith only [mul_pos ha hy]
  · unfold red
    rw [div_eq_iff hx.ne']
    unfold a b
    rw [← mul_div_assoc,div_mul_eq_mul_div _ (1-σ+d*σ) _,eq_div_iff hp.ne']
    ring
end

/-! ## Relaxation of the transverse block -/

section
variable {I K : Type} [Fintype I] [Fintype K]

section
variable [DecidableEq K]

def pad (K : Type) [Fintype K] : Z I →L[ℝ] Z (I ⊕ K) := LinearMap.toContinuousLinearMap {
  toFun f := (Sum.elim f.1 0, f.2)
  map_add' f g := by refine Prod.ext ?_ rfl; funext i; cases i <;> simp
  map_smul' c f := by refine Prod.ext ?_ rfl; funext i; cases i <;> simp }

def cut (I K : Type) [Fintype I] [Fintype K] : J (I ⊕ K) →L[ℝ] J I :=
  LinearMap.toContinuousLinearMap {
    toFun v := ((v.1.1 ∘ Sum.inl, v.1.2),fun i j => v.2.1 (.inl i) (.inl j),v.2.2 ∘ Sum.inl)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def alp (a b : ℝ) (d : ℕ) := -(b / (a+d*b))

def relax (K : Type) [Fintype K] [DecidableEq K] (a b : ℝ) :
    J I →L[ℝ] J (I ⊕ K) := LinearMap.toContinuousLinearMap {
  toFun u := (pad K u.1,Sum.elim (fun i => Sum.elim (u.2.1 i) 0)
    (fun i => Sum.elim 0 (fun j => if j = i then alp a b (Fintype.card K) * tr u.2.1 else 0)),
    Sum.elim u.2.2 0)
  map_add' u v := by
    refine Prod.ext (map_add (pad K) _ _) (Prod.ext ?_ ?_)
    · funext i j
      cases i <;> cases j <;> simp [tr,Finset.sum_add_distrib,mul_add]
      split <;> simp
    · funext i; cases i <;> simp
  map_smul' c u := by
    refine Prod.ext (map_smul (pad K) _ _) (Prod.ext ?_ ?_)
    · funext i j
      cases i <;> cases j <;> simp [tr,← Finset.mul_sum]
      split <;> ring
    · funext i; cases i <;> simp }
end

lemma cut_value (v : J (I ⊕ K)) :
    cut I K v = ((v.1.1 ∘ Sum.inl,v.1.2),fun i j => v.2.1 (.inl i) (.inl j),
      v.2.2 ∘ Sum.inl) := rfl

lemma pad_value (f : Z I) : pad K f = (Sum.elim f.1 0,f.2) := rfl

section
variable [DecidableEq K]

lemma relax_value (u : J I) (a b : ℝ) :
    relax K a b u = (pad K u.1,Sum.elim (fun i => Sum.elim (u.2.1 i) 0)
      (fun i => Sum.elim 0 (fun j => if j = i then alp a b (Fintype.card K) * tr u.2.1 else 0)),
      Sum.elim u.2.2 0) := rfl
end

lemma work_cut (f : Z I) (v : J (I ⊕ K)) (t : ℝ) :
    wt (I ⊕ K) t (pad K f) v.1 = wt I t f (cut I K v).1 := by
  change work t _ _ = work t _ _
  simp [work,dot,Fintype.sum_sum_type,pad_value,cut_value]

section
variable [DecidableEq K]

lemma relax_cut (u : J I) (v : J (I ⊕ K)) (a b s t : ℝ)
    (hn : 0 < a + Fintype.card K * b) :
    el (I ⊕ K) a b s t (relax K a b u) v =
      el I a (red a b (Fintype.card K)) s t u (cut I K v) := by
  change en a b s t _ _ = en a _ s t _ _
  have e : b * (tr u.2.1 + Fintype.card K * (alp a b (Fintype.card K) * tr u.2.1)) =
      red a b (Fintype.card K) * tr u.2.1 := by
    unfold red alp
    have hx : a + b * Fintype.card K ≠ 0 := by linarith
    field_simp [hx,hn.ne']
    ring
  have h : a * (alp a b (Fintype.card K) * tr u.2.1) =
      -(red a b (Fintype.card K) * tr u.2.1) := by
    unfold red alp
    ring
  unfold tr at e h
  simp [en,dot,tr,Fintype.sum_sum_type,pad_value,relax_value,cut_value,ite_mul,
    ← Finset.mul_sum]
  rw [e]
  linear_combination (∑ i : K, v.2.1 (.inr i) (.inr i)) * h
end
end

/-! ## Integral pairings and a variational existence lemma -/

section
variable {X E F : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedAddCommGroup F]

abbrev L (μ : Measure X) (E : Type) [NormedAddCommGroup E] := Lp E 2 μ
abbrev ML (μ : Measure X) (f : X → E) := MemLp f 2 μ
abbrev N (μ : Measure X) (f : X → E) := lpNorm f 2 μ

variable {u : X → E} {v : X → F}

lemma nn (μ : Measure X) (u : X → E) : 0 ≤ N μ u := by
  unfold N lpNorm
  split <;> positivity

lemma nm (h : ML μ u) : ‖h.toLp u‖ = N μ u :=
  (Lp.norm_toLp _ _).trans (toReal_eLpNorm h.1)

lemma nlp (u : L μ E) : N μ u = ‖u‖ := by
  rw [← nm (Lp.memLp u), Lp.toLp_coeFn]

lemma nsq (h : ML μ u) : N μ u ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have e : N μ u = N μ (fun x => ‖u x‖) := by
    rw [← nm h,← nm h.norm, Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm]
  rw [e,← nm h.norm,← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.norm.coeFn_toLp] with x hx
  rw [Real.inner_apply,hx,sq]

lemma ng {v : X → E} (h : u =ᵐ[μ] v) : N μ u = N μ v := by
  unfold N lpNorm
  rw [eLpNorm_congr_ae h, aestronglyMeasurable_congr h]

lemma nmono (hu : ML μ u) (hv : ML μ v) (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖v x‖) :
    N μ u ≤ N μ v := by
  rw [← nm hu,← nm hv,Lp.norm_toLp,Lp.norm_toLp]
  exact ENNReal.toReal_mono hv.2.ne (eLpNorm_mono_ae h)

lemma nsub {w : X → E} (hu : ML μ u) (hw : ML μ w) :
    N μ (u-w) ≤ N μ u + N μ w := by
  rw [← nm (hu.sub hw),← nm hu,← nm hw,MemLp.toLp_sub]
  exact norm_sub_le _ _

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma mc (A : E →L[ℝ] F) (h : ML μ u) : ML μ (A ∘ u) :=
  A.lipschitz.comp_memLp (map_zero A) h

lemma nc (A : E →L[ℝ] F) (h : ML μ u) : N μ (A ∘ u) ≤ ‖A‖ * N μ u := by
  rw [← nm (mc A h),← nm h]
  have e : (mc A h).toLp _ = A.compLp (h.toLp u) := by
    apply Lp.ext
    filter_upwards [(mc A h).coeFn_toLp,A.coeFn_compLp (h.toLp u),h.coeFn_toLp] with x ha hb hc
    rw [ha,hb,hc]; rfl
  rw [e]
  exact A.norm_compLp_le _

lemma ni (B : Bi E F) (hu : ML μ u) (hv : ML μ v) :
    Integrable (fun x => B (u x) (v x)) μ :=
  memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 hu hv)

lemma npair (B : Bi E F) (hu : ML μ u) (hv : ML μ v) :
    |∫ x, B (u x) (v x) ∂μ| ≤ ‖B‖ * N μ u * N μ v := by
  have e := (Lp.memLp (B.holder 1 (hu.toLp u) (hv.toLp v)))
  rw [← nm hu,← nm hv]
  refine le_trans ?_ (B.norm_holder_apply_apply_le (r:=1) (hu.toLp u) (hv.toLp v))
  rw [← Real.norm_eq_abs]
  have a : (∫ x, B (u x) (v x) ∂μ) = ∫ x, (B.holder 1 (hu.toLp u) (hv.toLp v)) x ∂μ := by
    apply integral_congr_ae
    filter_upwards [B.coeFn_holder (r:=1) (hu.toLp u) (hv.toLp v),hu.coeFn_toLp,hv.coeFn_toLp]
      with x h h' h''
    rw [h,h',h'']
  rw [a,← L1.integral_eq_integral]
  exact L1.norm_integral_le _

lemma nlower {B : Bi E E} {c : ℝ} (h : ∀ z, c * ‖z‖ * ‖z‖ ≤ B z z) (hu : ML μ u) :
    c * N μ u * N μ u ≤ ∫ x, B (u x) (u x) ∂μ := by
  rw [mul_assoc,← sq,nsq hu,← integral_const_mul]
  exact integral_mono_ae (hu.norm.integrable_sq.const_mul c) (ni B hu hu)
    (.of_forall fun x => by simpa only [sq,← mul_assoc] using h (u x))
end

section
section
variable {X E D F : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma coercive_comp {B : Bi D D} {A : E →L[ℝ] D} {K : ℝ}
    (h : ∀ x, ‖x‖ ≤ K * ‖A x‖) (hb : IsCoercive B) :
    IsCoercive (B.bilinearComp A A) := by
  obtain ⟨c,hc,he⟩ := hb
  refine ⟨c / (1+K^2),by positivity,fun x => ?_⟩
  have e : ‖x‖ ^ 2 ≤ (1+K^2) * ‖A x‖^2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (h x) 2,sq_nonneg ‖A x‖]
  refine le_trans ?_ (he (A x))
  field_simp
  linarith only [e]

lemma lp_coe {B : Bi E E} (hb : IsCoercive B) :
    IsCoercive (B.lpPairing μ 2 2) := by
  obtain ⟨c,hc,he⟩ := hb
  refine ⟨c,hc,fun u => ?_⟩
  rw [ContinuousLinearMap.lpPairing_eq_integral,← nlp u]
  exact nlower he (Lp.memLp _)

lemma lm [FiniteDimensional ℝ E] (W : Submodule ℝ (L μ E))
    (hc : IsClosed (W : Set (L μ E))) (A : L μ E →L[ℝ] L μ D)
    {K : ℝ} (hk : ∀ u ∈ W, ‖u‖ ≤ K * ‖A u‖)
    {B : Bi D D} (hb : IsCoercive B) (G : L μ E →L[ℝ] ℝ) :
    ∃ u ∈ W, ∀ v ∈ W, B.lpPairing μ 2 2 (A u) (A v) = G v := by
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  obtain ⟨T⟩ : Nonempty (H ≃L[ℝ] E) := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (by simp [H])
  let J₁ := T.toContinuousLinearMap.compLpL 2 μ
  let J₂ := T.symm.toContinuousLinearMap.compLpL 2 μ
  have l (x : L μ H) : J₂ (J₁ x) = x := by
    apply Lp.ext
    filter_upwards [T.symm.toContinuousLinearMap.coeFn_compLpL (J₁ x),
      T.toContinuousLinearMap.coeFn_compLpL x] with i h h'
    exact h.trans ((congrArg T.symm h').trans (T.symm_apply_apply _))
  have r (x : L μ E) : J₁ (J₂ x) = x := by
    apply Lp.ext
    filter_upwards [T.toContinuousLinearMap.coeFn_compLpL (J₂ x),
      T.symm.toContinuousLinearMap.coeFn_compLpL x] with i h h'
    exact h.trans ((congrArg T h').trans (T.apply_symm_apply _))
  let Y := W.comap J₁.toLinearMap
  have hi : IsClosed (Y : Set (L μ H)) := hc.preimage J₁.continuous
  let : CompleteSpace Y := hi.completeSpace_coe
  let j := J₁.comp Y.subtypeL
  have b (x : Y) : ‖x‖ ≤ ‖J₂‖ * K * ‖A (j x)‖ := by
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hk (j x) x.property) (norm_nonneg _))
    simpa only [l] using! J₂.le_opNorm (J₁ x.val)
  have co := coercive_comp (A:=A.comp j) b (lp_coe (μ:=μ) hb)
  let e := co.continuousLinearEquivOfBilin
  let z := (InnerProductSpace.toDual ℝ Y).symm (G.comp j)
  let x := e.symm z
  refine ⟨j x,x.property,fun v hv => ?_⟩
  let y : Y := ⟨J₂ v,show J₁ (J₂ v) ∈ W by rwa [r]⟩
  rw [show v = j y from (r v).symm]
  change (B.lpPairing μ 2 2).bilinearComp (A.comp j) (A.comp j) x y = (G.comp j) y
  rw [← co.continuousLinearEquivOfBilin_apply]
  change ⟪e (e.symm z),y⟫ = _
  rw [e.apply_symm_apply]
  exact InnerProductSpace.toDual_symm_apply
end
end

/-! ## Closed subspaces described by linear tests -/

section
variable {X E Y F : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def Stable (μ : Measure X) (P : (X → E) → Prop) :=
  ∀ f (hf : ML μ f), (∀ l : L μ E →L[ℝ] ℝ,
    (∀ g (hg : ML μ g), P g → l (hg.toLp g) = 0) → l (hf.toLp f) = 0) → P f

variable {P Q : (X → E) → Prop}

lemma Stable.space (s : Stable μ P) :
    ∃ W : Submodule ℝ (L μ E), IsClosed (W : Set (L μ E)) ∧
      ∀ u (hu : ML μ u), hu.toLp u ∈ W ↔ P u := by
  let A (l : L μ E →L[ℝ] ℝ) := ∀ g (hg : ML μ g), P g → l (hg.toLp g) = 0
  let W := ⨅ (l) (_ : A l), LinearMap.ker l.toLinearMap
  have hw (x : L μ E) : x ∈ W ↔ ∀ l, A l → l x = 0 := by
    simp [W,Submodule.mem_iInf]
  refine ⟨W,?_,fun u hu => (hw _).trans ⟨s u hu,fun e l h => h u hu e⟩⟩
  rw [show (W : Set (L μ E)) = ⋂ l, ⋂ (_ : A l), {x | l x = 0} by
    ext x; simp [hw]]
  exact isClosed_iInter (fun l => isClosed_iInter fun _ => isClosed_eq l.continuous continuous_const)

lemma Stable.all {ι : Sort*} {p : ι → (X → E) → Prop}
    (h : ∀ i, Stable μ (p i)) : Stable μ (fun x => ∀ i, p i x) :=
  fun f hf e i => h i f hf fun l k => e l fun g hg hg' => k g hg (hg' i)

lemma Stable.and (h : Stable μ P) (k : Stable μ Q) : Stable μ (fun f => P f ∧ Q f) :=
  fun f hf e => ⟨h f hf fun l a => e l fun g hg h' => a g hg h'.1,
    k f hf fun l a => e l fun g hg h' => a g hg h'.2⟩

lemma Stable.iff (h : Stable μ P) (e : ∀ f, ML μ f → (P f ↔ Q f)) : Stable μ Q :=
  fun f hf t => (e f hf).mp (h f hf fun l k =>
    t l fun g hg hg' => k g hg ((e g hg).mpr hg'))

lemma Stable.pull {R : (Y → F) → Prop} (h : Stable ν R) (A : L μ E →L[ℝ] L ν F)
    (a : (X → E) → Y → F) (ha : ∀ f (_ : ML μ f), ML ν (a f))
    (e : ∀ f (hf : ML μ f), A (hf.toLp f) =ᵐ[ν] a f) :
    Stable μ (fun f => R (a f)) := by
  intro f hf t
  have b (g) (hg : ML μ g) : A (hg.toLp g) = (ha g hg).toLp (a g) :=
    Lp.ext ((e g hg).trans (ha g hg).coeFn_toLp.symm)
  refine h _ (ha f hf) fun l k => ?_
  rw [← b f hf]
  apply t (l.comp A)
  intro g hg h'
  rw [ContinuousLinearMap.comp_apply,b]
  exact k _ _ h'

lemma Stable.sub (h : Stable μ P) {u v : X → E} (hu : ML μ u) (hv : ML μ v)
    (pu : P u) (pv : P v) : P (u-v) := by
  apply h _ (hu.sub hv)
  intro l hl
  rw [MemLp.toLp_sub hu hv,map_sub,hl u hu pu,hl v hv pv,sub_zero]
end

section
variable {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ ν : Measure X} {f : X → E}

def Dom (μ ν : Measure X) := ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ μ ≤ c • ν

lemma Dom.ml {Y : Type} [NormedAddCommGroup Y] {f : X → Y} (h : Dom μ ν) (hf : ML ν f) : ML μ f := by
  obtain ⟨_,a,b⟩ := h
  exact hf.of_measure_le_smul a b

lemma Dom.ac (h : Dom μ ν) : μ ≪ ν := by
  obtain ⟨_,a,b⟩ := h
  exact Measure.absolutelyContinuous_of_le_smul b

lemma Dom.st {P : (X → E) → Prop} (h : Dom μ ν) (s : Stable μ P) : Stable ν P := by
  obtain ⟨c,hc,he⟩ := h
  exact s.pull (Lp.LpToLpOfMeasureLeSMul hc he) id (fun _ hf => hf.of_measure_le_smul hc he)
    (fun _ hf => (Lp.coeFn_LpToLpOfMeasureLeSMul hc he _).trans
    ((Measure.absolutelyContinuous_of_le_smul he).ae_eq hf.coeFn_toLp))

lemma Dom.bound (h : Dom μ ν) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ f : X → E, ML ν f → N μ f ≤ c * N ν f := by
  obtain ⟨c,hc,e⟩ := h
  let A : L ν E →L[ℝ] L μ E := Lp.LpToLpOfMeasureLeSMul hc e
  refine ⟨‖A‖,norm_nonneg _,fun f hf => ?_⟩
  have h' : A (hf.toLp f) =ᵐ[μ] f := (Lp.coeFn_LpToLpOfMeasureLeSMul hc e _).trans
    ((Measure.absolutelyContinuous_of_le_smul e).ae_eq hf.coeFn_toLp)
  rw [← ng h',nlp,← nm hf]
  exact A.le_opNorm _

structure Wgt (μ ν : Measure X) : Prop where
  toVol : Dom ν μ
  ofVol : Dom μ ν

lemma Wgt.scale {a : ℝ} (ha : 0 < a) : Wgt (ENNReal.ofReal a • ν) ν := by
  refine ⟨⟨_,ENNReal.ofReal_ne_top (r:=a⁻¹),?_⟩,⟨_,ENNReal.ofReal_ne_top,le_rfl⟩⟩
  rw [smul_smul,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ ha.ne',
    ENNReal.ofReal_one,one_smul]
end

/-! ## Weak derivatives as closed constraints -/

section
section
variable {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X} {f : X → ℝ}

def test (A : E →L[ℝ] ℝ) (h : ML μ f) : L μ E →L[ℝ] ℝ :=
  (innerSL ℝ (h.toLp f)).comp (A.compLpL 2 μ)

lemma test_eq (A : E →L[ℝ] ℝ) (h : ML μ f) {u : X → E} (hu : ML μ u) :
    test A h (hu.toLp u) = ∫ x, A (u x) * f x ∂μ := by
  change ⟪h.toLp f,A.compLpL 2 μ (hu.toLp u)⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [A.coeFn_compLpL (hu.toLp u),h.coeFn_toLp,hu.coeFn_toLp] with x e a b
  rw [Real.inner_apply,e,a,b,mul_comm]
end

variable {I : Type} [Fintype I] [DecidableEq I] {U : Set (V I)}
abbrev vol (U : Set (V I)) : Measure (V I) := volume.restrict U

def pd (i : I) (f : V I → ℝ) (x : V I) := fderiv ℝ f x (Pi.single i 1)

lemma pd_m {φ : V I → ℝ} (h : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (i : I) :
    ML (vol U) (pd i φ) := by
  have c : Continuous (pd i φ) := (h.continuous_fderiv (by simp)).clm_apply continuous_const
  have k : HasCompactSupport (pd i φ) := (hc.fderiv (𝕜:=ℝ)).mono (by
    intro x hx e
    exact hx (by simp [pd,e]))
  exact (c.memLp_of_hasCompactSupport k).restrict _

lemma weak_st {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] ℝ) (B : E →L[ℝ] V I) :
    Stable (vol U) (fun u => HasH1Gradient U (A ∘ u) (B ∘ u)) := by
  intro u hu t
  refine ⟨mc A hu,mc B hu,fun i φ h hc hU => ?_⟩
  have hm : ML (vol U) φ := (h.continuous.memLp_of_hasCompactSupport hc).restrict _
  let C := (ContinuousLinearMap.proj i : V I →L[ℝ] ℝ).comp B
  have eq := t (test A (pd_m h hc i) + test C hm) (fun g hg hg' => by
    rw [add_apply,test_eq,test_eq]
    exact eq_neg_iff_add_eq_zero.mp (hg'.2.2 i φ h hc hU))
  rw [add_apply,test_eq,test_eq] at eq
  exact eq_neg_iff_add_eq_zero.mpr eq

abbrev H (U : Set (V I)) (u : Field I) := IsH1Field U (fld u)

lemma weak_all (U : Set (V I)) : Stable (vol U) (H U) := by
  let R : J I →L[ℝ] Z I := .fst ℝ _ _
  let D : J I →L[ℝ] M I × V I := .snd ℝ _ _
  let r := (ContinuousLinearMap.fst ℝ _ _).comp R
  let d := (ContinuousLinearMap.fst ℝ _ _).comp D
  exact (weak_st ((ContinuousLinearMap.snd ℝ _ _).comp R)
    ((ContinuousLinearMap.snd ℝ _ _).comp D)).and (Stable.all fun i =>
      weak_st ((ContinuousLinearMap.proj i).comp r) ((ContinuousLinearMap.proj i).comp d))

lemma hm {u : Field I} (h : H U u) : ML (vol U) u :=
  memLp_prod_iff.mpr ⟨memLp_prod_iff.mpr ⟨memLp_pi_iff.mpr (fun i => (h.2 i).1),h.1.1⟩,
    memLp_prod_iff.mpr ⟨memLp_pi_iff.mpr (fun i => (h.2 i).2.1),h.1.2.1⟩⟩

lemma hsub {u v : Field I} (h : H U u) (k : H U v) : H U (u-v) :=
  (weak_all U).sub (hm h) (hm k) h k
end

/-! ## The weak solution and a priori estimates -/

section
variable {I : Type} [Fintype I]

def val (I : Type) [Fintype I] : J I →L[ℝ] Z I := .fst ℝ _ _

def B (μ : Measure (V I)) (a b s t : ℝ) (u v : Field I) :=
  ∫ x, el I a b s t (str I (u x)) (str I (v x)) ∂μ

def R (μ : Measure (V I)) (t : ℝ) (f : V I → Z I) (v : Field I) :=
  ∫ x, wt I t (f x) (v x).1 ∂μ

variable [DecidableEq I] {U : Set (V I)} {μ : Measure (V I)}
  {a b s t : ℝ} {P : PlateField I → Prop} {f : V I → Z I} {u : Field I}

def Sol (U : Set (V I)) (μ : Measure (V I)) (a b s t : ℝ)
    (P : PlateField I → Prop) (f : V I → Z I) (u : Field I) :=
  H U u ∧ P (fld u) ∧ ∀ v, H U v → P (fld v) → B μ a b s t u v = R μ t f v

lemma Sol.out (h : Sol U μ a b s t P f u) : SolvesPlate U μ a b s t P f (fld u) := by
  refine ⟨h.1,h.2.1,fun v hv hv' => ?_⟩
  let w : Field I := fun x =>
    ((v.rotation x,v.displacement x),v.rotationDeriv x,v.displacementGrad x)
  change plateForm _ _ _ _ _ (fld u) (fld w) = _
  rw [pf_eq]
  exact h.2.2 w hv hv'

def Korn (U : Set (V I)) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ u : Field I, H U u → N (vol U) u ≤ K*N (vol U) (str I ∘ u)

lemma Korn.weight (h : Korn U) (w : Wgt μ (vol U)) :
    ∃ K : ℝ, ∀ u : Field I, H U u → N μ u ≤ K * N μ (str I ∘ u) := by
  obtain ⟨K,hK,k⟩ := h
  obtain ⟨A,hA,i⟩ := w.ofVol.bound (J I)
  obtain ⟨D,_,j⟩ := w.toVol.bound (J I)
  refine ⟨A*(K*D),fun u hu => ?_⟩
  rw [mul_assoc,mul_assoc]
  exact (i _ (hm hu)).trans (mul_le_mul_of_nonneg_left
    ((k _ hu).trans (mul_le_mul_of_nonneg_left (j _ (mc _ (w.ofVol.ml (hm hu)))) hK)) hA)

lemma exists_sol (w : Wgt μ (vol U)) (k : Korn U)
    (st : Stable μ (fun u : Field I => P (fld u))) (g : Good I a b s t)
    (hf : ML μ f) : ∃ u, Sol U μ a b s t P f u := by
  obtain ⟨W,hW,r⟩ := ((w.toVol.st (weak_all U)).and st).space
  obtain ⟨K,hK⟩ := k.weight w
  let A := (str I).compLpL 2 μ
  have h (u) (hu : u ∈ W) : ‖u‖ ≤ K * ‖A u‖ := by
    have hu' : (Lp.memLp u).toLp u ∈ W := by rwa [Lp.toLp_coeFn]
    rw [← nlp u,← nlp (A u),ng ((str I).coeFn_compLpL u)]
    exact hK _ ((r _ _).mp hu').1
  let G := ((wt I t).lpPairing μ 2 2 (hf.toLp f)).comp ((val I).compLpL 2 μ)
  obtain ⟨u,hu,e⟩ := lm W hW A h g.coe G
  have hh := (r _ (Lp.memLp u)).mp (by rwa [Lp.toLp_coeFn])
  refine ⟨⇑u,hh.1,hh.2,fun v hv pv => ?_⟩
  have m := w.ofVol.ml (hm hv)
  have eq := e _ ((r _ m).mpr ⟨hv,pv⟩)
  unfold G at eq
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral,
    ContinuousLinearMap.lpPairing_eq_integral] at eq
  refine Eq.trans ?_ (eq.trans ?_)
  · apply integral_congr_ae
    filter_upwards [(str I).coeFn_compLpL u, (str I).coeFn_compLpL (m.toLp v),m.coeFn_toLp]
      with x h1 h2 h3
    unfold A
    rw [h1,h2,h3]
  · apply integral_congr_ae
    filter_upwards [(val I).coeFn_compLpL (m.toLp v),hf.coeFn_toLp,m.coeFn_toLp] with x h1 h2 h3
    rw [h1,h2,h3]; rfl
end

section
variable {I : Type} [Fintype I] {μ : Measure (V I)} {u v : Field I}
  {a b s t c : ℝ} {f : V I → Z I}

lemma nval (h : ML μ v) : N μ (val I ∘ v) ≤ N μ (str I ∘ v) :=
  nmono (mc _ h) (mc _ h) (.of_forall fun x => norm_fst_le (str I (v x)))

lemma lowB (h : ∀ z, c * ‖z‖ * ‖z‖ ≤ el I a b s t z z) (hu : ML μ u) :
    c * N μ (str I ∘ u) * N μ (str I ∘ u) ≤ B μ a b s t u u :=
  nlower h (mc _ hu)

lemma hR (hf : ML μ f) (hv : ML μ v) :
    |R μ t f v| ≤ ‖wt I t‖ * N μ f * N μ (str I ∘ v) :=
  (npair (wt I t) hf (mc (val I) hv)).trans
    (mul_le_mul_of_nonneg_left (nval hv) (mul_nonneg (norm_nonneg (wt I t)) (nn μ f)))

lemma Bdiff {w : Field I} (hu : ML μ u) (hv : ML μ v) (hw : ML μ w) :
    B μ a b s t (u-v) w = B μ a b s t u w - B μ a b s t v w := by
  unfold B
  simp only [Pi.sub_apply,map_sub,sub_apply]
  exact integral_sub (ni _ (mc _ hu) (mc _ hw)) (ni _ (mc _ hv) (mc _ hw))

lemma isolate {u v c : ℝ} (hc : 0 < c) (hv : 0 ≤ v)
    (h : c*u*u ≤ v*u) : u ≤ c⁻¹ * v := by
  rw [le_inv_mul_iff₀ hc]
  rcases le_or_gt u 0 with hu|hu
  · exact (mul_nonpos_of_nonneg_of_nonpos hc.le hu).trans hv
  exact le_of_mul_le_mul_right h hu

lemma pair_sq (μ : Measure (V I)) (f : V I → Z I) :
    pairL2Norm μ f ^ 2 = ∫ x, wt I 1 (f x) (f x) ∂μ := by
  have h0 : 0 ≤ ∫ x, dot (f x).1 (f x).1 + (f x).2 ^ 2 ∂μ :=
    integral_nonneg fun x => add_nonneg (dot_nn _) (sq_nonneg _)
  unfold pairL2Norm
  rw [Real.sq_sqrt h0]
  exact integral_congr_ae (.of_forall fun x => by
    change _ = work 1 _ _
    simp only [work,one_mul,sq])

lemma pair_bounds (I : Type) [Fintype I] :
    ∃ A : ℝ, 0 < A ∧ ∀ (μ : Measure (V I)) (f : V I → Z I), ML μ f →
      N μ f ≤ A * pairL2Norm μ f ∧ pairL2Norm μ f ≤ A * N μ f := by
  obtain ⟨c,hc,h⟩ := wt_coe I one_pos
  let A := 1 + ‖wt I 1‖ + c⁻¹
  have hA : 0 < A := by unfold A; positivity
  have h1 : 1 ≤ A := by unfold A; have := norm_nonneg (wt I 1); have := inv_pos.mpr hc; linarith
  have h2 : ‖wt I 1‖ ≤ A := by unfold A; have := inv_pos.mpr hc; linarith
  have h3 : c⁻¹ ≤ A := by unfold A; have := norm_nonneg (wt I 1); linarith
  refine ⟨A,hA,fun μ f hf => ?_⟩
  have hp : 0 ≤ pairL2Norm μ f := Real.sqrt_nonneg _
  have hn := nn μ f
  constructor
  · have e := nlower h hf
    rw [← pair_sq μ f] at e
    apply le_of_sq_le_sq _ (mul_nonneg hA.le hp)
    rw [mul_pow]
    exact (show N μ f ^ 2 ≤ c⁻¹ * pairL2Norm μ f ^ 2 from
      (le_inv_mul_iff₀ hc).mpr (by linarith only [e])).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
  · apply le_of_sq_le_sq _ (mul_nonneg hA.le hn)
    rw [pair_sq μ f,mul_pow,sq (N μ f),← mul_assoc]
    exact (le_abs_self _).trans ((npair _ hf hf).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) hn) hn))

variable [DecidableEq I] {U : Set (V I)} {P : PlateField I → Prop}

lemma Good.priori (g : Good I a b s t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : Measure (V I)} {U : Set (V I)} {P f u}, Wgt μ (vol U) →
      ML μ f → Sol U μ a b s t P f u → N μ (str I ∘ u) ≤ C * N μ f := by
  obtain ⟨c,hc,h⟩ := g.coe
  refine ⟨c⁻¹ * ‖wt I t‖,by positivity,fun {μ U P f u} w hf hu => ?_⟩
  have m := w.ofVol.ml (hm hu.1)
  have e := lowB h m
  rw [hu.2.2 u hu.1 hu.2.1] at e
  rw [mul_assoc]
  exact isolate hc (mul_nonneg (norm_nonneg (wt I t)) (nn μ f))
    (e.trans ((le_abs_self _).trans (hR hf m)))
end

/-! ## Comparison by approximate tests and trial fields -/

section
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]

section
variable [DecidableEq I]

def upField (u : Field I) (x : V (I ⊕ K)) := u (x ∘ Sum.inl)

def target (a b : ℝ) (u : Field I) (x : V (I ⊕ K)) : J (I ⊕ K) :=
  relax K a b (str I (upField u x))

def ex (f : V I → Z I) (x : V (I ⊕ K)) := pad K (f (x ∘ Sum.inl))
end

variable {U : Set (V I)} {D : Set (V (I ⊕ K))} {μ : Measure (V (I ⊕ K))}
  {ν : Measure (V I)} {a b s t : ℝ} {P : PlateField (I ⊕ K) → Prop}
  {f : V I → Z I} {u : Field I} {v w : Field (I ⊕ K)}

section
variable [DecidableEq I]

def mixed (μ : Measure (V (I ⊕ K))) (a b s t : ℝ) (u : Field I) (v : Field (I ⊕ K)) :=
  ∫ x, el (I ⊕ K) a b s t (target a b u x) (str (I ⊕ K) (v x)) ∂μ

def Trial (D : Set (V (I ⊕ K))) (μ : Measure (V (I ⊕ K)))
    (P : PlateField (I ⊕ K) → Prop) (a b : ℝ) (u : Field I) (r : ℝ) :=
  ML μ (target a b u) ∧ ∃ w, H D w ∧ P (fld w) ∧
    N μ (str (I ⊕ K) ∘ w - target a b u) ≤ r

def Resid (D : Set (V (I ⊕ K))) (μ : Measure (V (I ⊕ K)))
    (P : PlateField (I ⊕ K) → Prop) (a b s t : ℝ) (u : Field I) (f : V I → Z I)
    (r : ℝ) := ∀ v, H D v → P (fld v) →
      |mixed μ a b s t u v - R μ t (ex f) v| ≤ r * N μ (str (I ⊕ K) ∘ v)
end

lemma goal_mem (hu : ML μ (target a b u)) : ML μ (ex (val I ∘ u)) :=
  hu.fst

lemma trial_est {r : ℝ} (hu : ML μ (target a b u)) (hw : ML μ w) (hv : ML μ v)
    (he : N μ (str (I ⊕ K) ∘ w - target a b u) ≤ r) :
    |B μ a b s t w v - mixed μ a b s t u v| ≤
      ‖el (I ⊕ K) a b s t‖ * r * N μ (str (I ⊕ K) ∘ v) := by
  have z := npair (el (I ⊕ K) a b s t) ((mc (str _) hw).sub hu) (mc (str _) hv)
  simp only [Pi.sub_apply,map_sub,sub_apply] at z
  rw [integral_sub (ni _ (mc _ hw) (mc _ hv)) (ni _ hu (mc _ hv))] at z
  exact z.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (norm_nonneg (el (I ⊕ K) a b s t))) (nn _ _))

section
variable [DecidableEq I]

lemma triangle {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    {ν : Measure X} {x y z : X → E} (hx : ML ν x) (hy : ML ν y) (hz : ML ν z) :
    N ν (x-y) ≤ N ν (z-x) + N ν (z-y) := by
  rw [show x-y = (z-y) - (z-x) by abel, add_comm]
  exact nsub (hz.sub hy) (hz.sub hx)
end
end

section
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]

variable {U : Set (V I)} {D : Set (V (I ⊕ K))} {μ : Measure (V (I ⊕ K))}
  {ν : Measure (V I)} {a b s t : ℝ} {P : PlateField (I ⊕ K) → Prop}
  {f : V I → Z I} {u : Field I} {v w : Field (I ⊕ K)}

lemma down {x : Field I} (h : ML ν x) :
    N ν (val I ∘ x) ≤ N ν x := by
  have e : val I ∘ x = fun y => (x y).1 := rfl
  rw [e]
  exact nmono h.fst h (.of_forall fun y => norm_fst_le (x y))

set_option maxHeartbeats 100000 in
lemma val_near (hu : ML μ (target a b u)) (hv : ML μ v) :
    N μ (val (I ⊕ K) ∘ v - ex (val I ∘ u)) ≤
      N μ (str (I ⊕ K) ∘ v - target a b u) :=
by
  have h := down ((mc (str _) hv).sub hu)
  have e : val (I ⊕ K) ∘ (str (I ⊕ K) ∘ v - target a b u) =
      val (I ⊕ K) ∘ v - ex (val I ∘ u) := by
    funext x
    rw [Function.comp_apply,Pi.sub_apply,map_sub,Pi.sub_apply,target,relax_value]
    rfl
  rw [e] at h
  exact h

section
variable [DecidableEq I]

lemma middle {w x y z a b : ℝ} (h : |w-x| ≤ a*z) (h' : |x-y| ≤ b*z) :
    w-y ≤ (a+b)*z := by linarith only [(le_abs_self _).trans h,(le_abs_self _).trans h']

lemma ct_bound {c t r r' : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    c⁻¹*(t*r+r') + r ≤ (c⁻¹*(t+1)+1)*(r+r') := by
  have i := inv_pos.mpr hc
  linarith only [hr',mul_nonneg i.le (mul_nonneg ht hr'),mul_nonneg i.le hr]
end
end

section
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K] [DecidableEq I]

variable {U : Set (V I)} {D : Set (V (I ⊕ K))} {μ : Measure (V (I ⊕ K))}
  {ν : Measure (V I)} {a b s t : ℝ} {P : PlateField (I ⊕ K) → Prop}
  {f : V I → Z I} {u : Field I} {v w : Field (I ⊕ K)}

set_option maxHeartbeats 60000 in
lemma compare (g : Good (I ⊕ K) a b s t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Set (V (I ⊕ K))} {μ : Measure (V (I ⊕ K))}
      {P : PlateField (I ⊕ K) → Prop} {u : Field I} {f : V I → Z I} {v : Field (I ⊕ K)} {r r' : ℝ}, Wgt μ (vol D) → Stable μ (fun x : Field (I ⊕ K) => P (fld x)) →
      0 ≤ r → 0 ≤ r' → Trial D μ P a b u r → Resid D μ P a b s t u f r' →
      Sol D μ a b s t P (ex f) v →
      pairL2Norm μ (val (I ⊕ K) ∘ v - ex (val I ∘ u)) ≤ C * (r + r') := by
  obtain ⟨c,hc,co⟩ := g.coe
  obtain ⟨A,hA,pa⟩ := pair_bounds (I ⊕ K)
  let T := ‖el (I ⊕ K) a b s t‖
  have ht : 0 ≤ T := norm_nonneg (el (I ⊕ K) a b s t)
  refine ⟨A * (c⁻¹ * (T+1) + 1),by positivity,?_⟩
  intro D μ P u f v r r' h st hr hr' trl res sol
  obtain ⟨mu,w,hw,pw,dw⟩ := trl
  have mw := h.ofVol.ml (hm hw)
  have mv := h.ofVol.ml (hm sol.1)
  let z := w-v
  have hz := hsub hw sol.1
  have pz := st.sub mw mv pw sol.2.1
  have mz := mw.sub mv
  have e := lowB co mz
  rw [Bdiff mw mv mz,sol.2.2 _ hz pz] at e
  have d1 := trial_est (s:=s) (t:=t) mu mw mz dw
  have d2 := res _ hz pz
  have r1 : N μ (str (I ⊕ K) ∘ z) ≤ c⁻¹ * (T * r + r') := by
    exact isolate hc (add_nonneg (mul_nonneg ht hr) hr') (e.trans (middle d1 d2))
  have zz : str (I ⊕ K) ∘ w - str (I ⊕ K) ∘ v = str (I ⊕ K) ∘ z := by
    ext x : 1
    exact (map_sub (str _) _ _).symm
  have h7 := goal_mem (K:=K) (I:=I) (a:=a) (b:=b) (u:=u) (μ:=μ) mu
  have h8 := (mc (val (I ⊕ K)) mv).sub h7
  have h9 := (pa μ _ h8).2
  have ea := val_near (K:=K) (I:=I) (a:=a) (b:=b) (u:=u) (μ:=μ) (v:=v) mu mv
  have eb := triangle (mc (str _) mv) mu (mc (str _) mw)
  rw [zz] at eb
  have ec := eb.trans ((add_le_add r1 dw).trans (ct_bound hc ht hr hr'))
  have ed := h9.trans (mul_le_mul_of_nonneg_left (ea.trans ec) hA.le)
  rw [mul_assoc A]
  exact ed
end

/-! ## Openness of lower Lipschitz embeddings via compact deformations -/

section
open Polynomial
section
variable {X : Type} [TopologicalSpace X]
def Tensor (f : ℝ → X → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → Polynomial ℝ) (b : ι → X → ℝ),
    (∀ i, Continuous (b i)) ∧ ∀ t x, f t x = ∑ i, (a i).eval t * b i x

variable {f g : ℝ → X → ℝ}
lemma Tensor.c {u : X → ℝ} (h : Continuous u) : Tensor (fun _ => u) :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => u,fun _ => h,by simp⟩

lemma Tensor.x : Tensor (fun t (_ : X) => t) :=
  ⟨Unit,inferInstance,fun _ => Polynomial.X,fun _ => 1,fun _ => continuous_const,by simp⟩

lemma Tensor.add (hf : Tensor f) (hg : Tensor g) : Tensor (fun t x => f t x + g t x) := by
  obtain ⟨I,i,a,b,h,e⟩ := hf
  obtain ⟨J,j,c,d,k,w⟩ := hg
  refine ⟨I ⊕ J,inferInstance,Sum.elim a c,Sum.elim b d,?_,?_⟩
  · rintro (l|l); exact h l; exact k l
  · intro t x
    simp [e,w,Fintype.sum_sum_type]

lemma Tensor.mul (hf : Tensor f) (hg : Tensor g) : Tensor (fun t x => f t x * g t x) := by
  obtain ⟨I,i,a,b,h,e⟩ := hf
  obtain ⟨J,j,c,d,k,w⟩ := hg
  refine ⟨I × J,inferInstance,fun l => a l.1 * c l.2,fun l x => b l.1 x * d l.2 x,
    fun l => (h _).mul (k _),fun t x => ?_⟩
  dsimp only
  rw [e,w,Finset.sum_mul,Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum,eval_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma Tensor.sum {ι : Type} (s : Finset ι) {u : ι → ℝ → X → ℝ}
    (h : ∀ i, Tensor (u i)) : Tensor (fun t x => ∑ i ∈ s, u i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact c continuous_const
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma Tensor.prod {ι : Type} (s : Finset ι) {u : ι → ℝ → X → ℝ}
    (h : ∀ i, Tensor (u i)) : Tensor (fun t x => ∏ i ∈ s, u i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact c continuous_const
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

lemma Tensor.integral [MeasurableSpace X] [BorelSpace X] [T2Space X] {μ : Measure X}
    [IsLocallyFiniteMeasure μ] {s : Set X} (hs : IsCompact s) (h : Tensor f) :
    ∃ p : Polynomial ℝ, ∀ t, (∫ x in s, f t x ∂μ) = p.eval t := by
  obtain ⟨I,i,a,b,k,e⟩ := h
  refine ⟨∑ j, a j * C (∫ x in s, b j x ∂μ),fun t => ?_⟩
  simp only [e,eval_finsetSum,eval_mul,eval_C]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  · exact fun i _ => ((k i).continuousOn.integrableOn_compact hs).const_mul _
end
end

section
open Metric
variable {I : Type} [Fintype I] {p : V I → V I}

section
variable [DecidableEq I]

def flow (p : V I → V I) (t : ℝ) (x : V I) := x + t • p x
def jac (p : V I → V I) (t : ℝ) (x : V I) :=
  ContinuousLinearMap.id ℝ (V I) + t • fderiv ℝ p x
end

lemma bij_flow {K : ℝ≥0} (h : LipschitzWith K p) {t : ℝ} (ht : |t| * K < 1) :
    Function.Bijective (flow p t) := by
  have e (y : V I) : ContractingWith (‖t‖₊ * K) (fun x => y - t • p x) := by
    refine ⟨by exact_mod_cast (show ‖t‖ * (K:ℝ) < 1 by rwa [Real.norm_eq_abs]),?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x z
    rw [dist_sub_left,dist_smul₀,NNReal.coe_mul,coe_nnnorm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.dist_le_mul _ _) (norm_nonneg _)
  constructor
  · intro x y hxy
    exact (e (flow p t x)).fixedPoint_unique' (x:=x) (y:=y)
      (show x + t • p x - t • p x = x by abel)
      (show flow p t x - t • p y = y by rw [hxy]; unfold flow; abel)
  · intro y
    let x := (e y).fixedPoint
    have a : y - t • p x = x := (e y).fixedPoint_isFixedPt
    exact ⟨x,(sub_eq_iff_eq_add.mp a).symm⟩

section
variable [DecidableEq I]

lemma jac_tensor (h : ContDiff ℝ 1 p) : Tensor (fun t x => (jac p t x).det) := by
  have a (t : ℝ) (x : V I) : (jac p t x).det =
      (LinearMap.toMatrix' (jac p t x).toLinearMap).det :=
    (LinearMap.det_toMatrix' _).symm
  simp_rw [a,Matrix.det_apply']
  refine Tensor.sum _ fun σ => Tensor.mul (Tensor.c continuous_const) (Tensor.prod _ fun i => ?_)
  simp only [LinearMap.toMatrix'_apply,ContinuousLinearMap.coe_coe,jac,
    add_apply,smul_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul]
  refine Tensor.add (Tensor.c continuous_const) (Tensor.mul Tensor.x (Tensor.c ?_))
  exact (continuous_apply _).comp ((h.continuous_fderiv (by simp)).clm_apply continuous_const)

lemma flow_const {s : Set (V I)} (hs : IsCompact s) (hs' : Function.support p ⊆ s)
    (h : ContDiff ℝ 1 p) (w : V I → ℝ) (hw : Tensor (fun t x => w (flow p t x))) :
    (∫ x in s, (jac p 1 x).det * w (flow p 1 x)) = ∫ x in s, w x := by
  have hp : HasCompactSupport p := hs.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal hs' hs.isClosed)
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hp h (by simp)
  have ct : Continuous fun q : ℝ × V I => (jac p q.1 q.2).det := by
    apply ContinuousLinearMap.continuous_det.comp
    exact continuous_const.add (continuous_fst.smul ((h.continuous_fderiv (by simp)).comp continuous_snd))
  obtain ⟨u,v,hu,_,hu',hv',hw'⟩ := generalized_tube_lemma (isCompact_singleton (x:=(0:ℝ))) hs
    (isOpen_lt continuous_const ct) (show {0} ×ˢ s ⊆ {q | 0 < (jac p q.1 q.2).det} from by
      rintro ⟨t,x⟩ ⟨ht,hx⟩
      change t = 0 at ht
      simp [jac,ht]
      change 0 < LinearMap.det (LinearMap.id : V I →ₗ[ℝ] V I)
      rw [LinearMap.det_id]; norm_num)
  have ht : ∀ᶠ t : ℝ in 𝓝 0, t ∈ u ∧ |t| * K < 1 :=
    (show ∀ᶠ t in 𝓝 (0:ℝ), t ∈ u from hu.mem_nhds (hu' (mem_singleton _))).and
      ((show Continuous fun y : ℝ => |y| * K by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simp)))
  obtain ⟨P,e⟩ := Tensor.integral (μ:=volume) hs ((jac_tensor h).mul hw)
  have eq : P = Polynomial.C (∫ x in s, w x) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds (x:=(0:ℝ))
    filter_upwards [ht] with t hh
    have bi := bij_flow hK hh.2
    have fixed {x} (hx : x ∉ s) : flow p t x = x := by
      have he : p x = 0 := by_contra fun hn => hx (hs' hn)
      simp [flow,he]
    have hS : flow p t '' s = s := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        by_contra hn
        exact hn ((bi.1 (fixed hn)).symm ▸ hy)
      · intro hx
        obtain ⟨y,rfl⟩ := bi.2 x
        exact ⟨y,by_contra fun hn => hn ((fixed hn) ▸ hx),rfl⟩
    have hd (x) (_ : x ∈ s) : HasFDerivWithinAt (flow p t) (jac p t x) s x :=
      ((hasFDerivAt_id x).add (((h.differentiable (by simp)) x).hasFDerivAt.const_smul t)).hasFDerivWithinAt
    have he := integral_image_eq_integral_abs_det_fderiv_smul volume hs.measurableSet hd bi.1.injOn w
    rw [hS] at he
    rw [Polynomial.eval_C,← e,he]
    apply setIntegral_congr_fun hs.measurableSet
    intro x hx
    dsimp only
    rw [abs_of_pos (show 0 < (jac p t x).det from hw' (show (t,x) ∈ u ×ˢ v from ⟨hh.1,hv' hx⟩))]
    rfl
  rw [e,eq,Polynomial.eval_C]
end
end

section
open Metric
variable {I : Type} [Fintype I] {p : V I → V I}

section
variable [DecidableEq I]

lemma Tensor.pow {X : Type} [TopologicalSpace X] {f : ℝ → X → ℝ}
    (h : Tensor f) (n : ℕ) : Tensor (fun t x => f t x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact c continuous_const
  | succ n ih => simp only [pow_succ]; exact ih.mul h
end

lemma ct_dot : Continuous (fun x : V I => dot x x) := by unfold dot; fun_prop

lemma Tensor.dot_flow (h : Continuous p) :
    Tensor (fun t x => dot (flow p t x) (flow p t x)) := by
  have a (i : I) : Tensor (fun t x => flow p t x i) :=
    (Tensor.c (continuous_apply i)).add (Tensor.x.mul (Tensor.c ((continuous_apply i).comp h)))
  exact Tensor.sum _ fun i => (a i).mul (a i)

lemma dct_power {s : Set (V I)} (hs : IsCompact s)
    {w j : V I → ℝ} (hw : Continuous w) (hj : Continuous j)
    (h : ∀ x ∈ s, 0 ≤ w x ∧ w x < 1) :
    Tendsto (fun n : ℕ => ∫ x in s, j x * w x ^ n) atTop (𝓝 0) := by
  rw [show (0:ℝ) = ∫ _x in s, (0:ℝ) by simp]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖j x‖)
    (fun n => (hj.mul (hw.pow n)).aestronglyMeasurable)
    (hj.norm.continuousOn.integrableOn_compact hs)
  · intro n
    filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    rw [Pi.mul_apply,Pi.pow_apply,norm_mul,norm_pow,Real.norm_eq_abs (w x),abs_of_nonneg (h x hx).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (h x hx).1 (h x hx).2.le)
  · filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (h x hx).1 (h x hx).2).const_mul (j x)

section
variable [DecidableEq I]

lemma no_hole (h : ContDiff ℝ 1 p) (hc : HasCompactSupport p) : ∃ x, flow p 1 x = 0 := by
  by_contra! he
  let s := tsupport p ∪ closedBall (0 : V I) 1
  have hs : IsCompact s := hc.union (isCompact_closedBall _ _)
  have h0 : s ∈ 𝓝 0 := mem_of_superset (closedBall_mem_nhds _ one_pos) subset_union_right
  let F := flow p 1
  have hF : Continuous F := by unfold F flow; simp; fun_prop
  obtain ⟨y,hy,miny⟩ := hs.exists_isMinOn (nonempty_of_mem h0) (ct_dot.comp hF).continuousOn
  let m := dot (F y) (F y)
  have hm : 0 < m := dot_pos (he y)
  obtain ⟨M,hM⟩ := ((hs.union (hs.image hF)).image ct_dot).bddAbove
  have h1 (x) (hx : x ∈ s) : dot x x ≤ M := hM ⟨x,.inl hx,rfl⟩
  have h2 (x) (hx : x ∈ s) : dot (F x) (F x) ≤ M := hM ⟨_,.inr ⟨x,hx,rfl⟩,rfl⟩
  have h3 (x) (hx : x ∈ s) : m ≤ dot (F x) (F x) := miny hx
  let d := M+1-m/2
  have hd : 0 < d := by unfold d m; linarith [h2 y hy,dot_nn (F y)]
  let w (x : V I) := (M+1-dot x x) / d
  have hw : Continuous w := ((continuous_const.sub ct_dot).div_const d)
  have cw (x) (hx : x ∈ s) : 0 ≤ w x := div_nonneg (by linarith [h1 x hx]) hd.le
  have hw0 : 1 < w 0 := by
    unfold w
    rw [lt_div_iff₀ hd,one_mul]
    simp [d,dot]
    linarith
  have q : Tensor (fun t x => w (flow p t x)) := by
    simp only [w,sub_eq_add_neg,div_eq_mul_inv,← neg_one_mul (dot _ _)]
    exact ((Tensor.c continuous_const).add ((Tensor.c continuous_const).mul
      (Tensor.dot_flow h.continuous))).mul (Tensor.c continuous_const)
  have hj : Continuous fun x => (jac p 1 x).det :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.add
      ((continuous_const (y:=(1:ℝ))).smul (h.continuous_fderiv (by simp))))
  have ht : Tendsto (fun n : ℕ => ∫ x in s, w x ^ n) atTop (𝓝 0) := by
    have a := dct_power hs (hw.comp hF) hj (fun x hx =>
      ⟨div_nonneg (by linarith [h2 x hx]) hd.le,(div_lt_iff₀ hd).mpr (by
        rw [one_mul]; unfold d; linarith [h3 x hx])⟩)
    exact a.congr (fun n => flow_const hs
      ((subset_tsupport p).trans subset_union_left) h _ (q.pow n))
  obtain ⟨r,hr,u⟩ := Metric.mem_nhds_iff.mp
    (inter_mem h0 (hw.continuousAt.preimage_mem_nhds (lt_mem_nhds hw0)))
  let T := ball (0 : V I) r
  have hp : 0 < (volume : Measure (V I)).real T :=
    ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hp)).exists
  have g := (hw.pow n).continuousOn.integrableOn_compact (μ:=volume) hs
  apply hn.not_ge
  calc
    _ = ∫ _x in T, (1 : ℝ) := by simp
    _ ≤ ∫ x in T, w x ^ n := by
      have : IsFiniteMeasure (vol T) := ⟨by simp [vol,T,measure_ball_lt_top]⟩
      exact setIntegral_mono_on (integrable_const _) (g.mono_set fun x hx => (u hx).1)
        measurableSet_ball (fun x hx => one_le_pow₀ (show 1 ≤ w x from le_of_lt (u hx).2))
    _ ≤ _ := setIntegral_mono_set g
      ((ae_restrict_mem hs.measurableSet).mono fun x hx => pow_nonneg (cw x hx) _)
      (.of_forall fun x hx => (u hx).1)
end
end

/-! ## Persistence of an interior preimage -/

section
open Metric
variable {I : Type} [Fintype I]

section
variable [DecidableEq I]

lemma root {p : V I → V I} (h : Continuous p) (hc : HasCompactSupport p) :
    ∃ x, x + p x = 0 := by
  by_contra! he
  obtain ⟨g,hg,ha,hs⟩ := h.exists_contDiff_approx 1
    (ε:=fun x => ‖x+p x‖) (continuous_id.add h).norm (fun x => norm_pos_iff.mpr (he x))
  obtain ⟨x,hx⟩ := no_hole hg (hc.mono hs)
  simp only [flow,one_smul] at hx
  have hh := ha x
  rw [dist_eq_norm,eq_neg_of_add_eq_zero_right hx,show -x-p x = -(x+p x) by abel,norm_neg] at hh
  exact lt_irrefl _ hh

def ramp (r : ℝ) (z : V I) := max 0 (min 1 (2 - ‖z‖ / r))
end

lemma ramp_c (r : ℝ) : Continuous (ramp r : V I → ℝ) := by unfold ramp; fun_prop

lemma ramp_b (r : ℝ) (z : V I) : |ramp r z| ≤ 1 := by
  unfold ramp
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

lemma ramp_e {r : ℝ} (hr : 0 < r) {z : V I} (h : ‖z‖ ≤ r) : ramp r z = 1 := by
  have := (div_le_one hr).mpr h
  unfold ramp
  rw [min_eq_left (by linarith),max_eq_right zero_le_one]

lemma ramp_z {r : ℝ} (hr : 0 < r) {z : V I} (h : 2*r ≤ ‖z‖) : ramp r z = 0 := by
  have := (le_div_iff₀ hr).mpr h
  unfold ramp
  exact max_eq_left (min_le_of_right_le (by linarith))

section
variable [DecidableEq I]

lemma touch {r : ℝ} (hr : 0 < r) {f : V I → V I} (hf : Continuous f)
    (hh : ∀ z, r ≤ ‖z‖ → ‖z‖ ≤ 2*r → ‖f z - z‖ ≤ ‖z‖/2) :
    ∃ z, ‖z‖ ≤ r ∧ f z = 0 := by
  let p := fun z => ramp r z • (f z - z)
  have hc : HasCompactSupport p := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V I) (2*r))
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun he => hz (by simp [p,ramp_z hr he.le])
  obtain ⟨z,hz⟩ := root (p:=p) ((ramp_c r).smul (hf.sub continuous_id)) hc
  by_cases h : ‖z‖ ≤ r
  · simp only [p,ramp_e hr h,one_smul] at hz
    exact ⟨z,h,by rw [← hz]; abel⟩
  have hp : 0 < ‖z‖ := hr.trans (lt_of_not_ge h)
  have e : ‖z‖ = ‖p z‖ := (congrArg norm (eq_neg_of_add_eq_zero_left hz)).trans (norm_neg _)
  by_cases h' : 2*r ≤ ‖z‖
  · have : p z = 0 := by simp [p,ramp_z hr h']
    rw [this,norm_zero] at e
    exact (hp.ne' e).elim
  have : ‖p z‖ ≤ ‖f z - z‖ := by
    unfold p
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (ramp_b _ _)
  exact False.elim (by linarith [hh z (le_of_not_ge h) (le_of_not_ge h')])
end
end

section
open Metric
variable {I : Type} [Fintype I] {U : Set (V I)}
  {f : V I → V I} {x : V I} {a : ℝ}

section
variable [DecidableEq I]

def Lower (U : Set (V I)) (f : V I → V I) (a : ℝ) :=
  ∀ x ∈ U, ∀ y ∈ U, a * ‖x-y‖ ≤ ‖f x - f y‖
end

lemma lowD (h : Lower U f a) (ha : 0 < a) (hx : U ∈ 𝓝 x) (hd : DifferentiableAt ℝ f x) :
    ∃ A : V I ≃L[ℝ] V I, ∃ r : ℝ, 0 < r ∧
      ∀ z, ‖z‖ ≤ r → ‖A (f (x+z) - f x) - z‖ ≤ ‖z‖ / 2 := by
  let D := fderiv ℝ f x
  have hD : HasFDerivAt f D x := hd.hasFDerivAt
  have H := hasFDerivAt_iff_isLittleO_nhds_zero.mp hD
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro v hv
    by_contra hn
    have e : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ U ∧
        ‖f (x+t • v) - f x - D (t • v)‖ ≤ (a/2)*‖t • v‖ := by
      have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
        simpa using! (continuous_id.smul (continuous_const (y:=v))).tendsto (0:ℝ)
      have ht' : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
        simpa using (tendsto_const_nhds (x:=x)).add ht
      exact (ht'.eventually (show ∀ᶠ y in 𝓝 x, y ∈ U from hx)).and
        (ht.eventually (H.bound (by positivity : 0 < a / 2)))
    obtain ⟨t,⟨ht,he⟩,ht'⟩ := ((e.filter_mono (nhdsWithin_le_nhds (s:={0}ᶜ))).and
      self_mem_nhdsWithin).exists
    have h' := h _ ht _ (mem_of_mem_nhds hx)
    rw [add_sub_cancel_left] at h'
    rw [map_smul,hv,smul_zero,sub_zero] at he
    have hp := norm_pos_iff.mpr (smul_ne_zero (show t ≠ 0 from ht') hn)
    nlinarith
  let A := (LinearEquiv.ofInjectiveEndo D.toLinearMap inj).toContinuousLinearEquiv.symm
  have hd' : HasFDerivAt (A ∘ f) (ContinuousLinearMap.id ℝ (V I)) x := by
    have he : A.toContinuousLinearMap.comp D = ContinuousLinearMap.id ℝ (V I) := by
      ext z : 1
      exact A.apply_symm_apply z
    rw [← he]
    exact A.toContinuousLinearMap.hasFDerivAt.comp x hD
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hd').bound (show (0:ℝ) < 1/2 by norm_num))
  refine ⟨A,r/2,by positivity,fun z hz => ?_⟩
  have h' := he (show z ∈ ball 0 r by rw [mem_ball,dist_zero_right]; linarith)
  rw [map_sub,show ‖z‖/2 = 1/2 * ‖z‖ by ring]
  exact h'
end

section
open Metric
variable {I : Type} [Fintype I] {U : Set (V I)}
  {f : V I → V I} {x : V I} {a : ℝ}

lemma ae_ball {r : ℝ} (hr : 0 < r) (x : V I) {p : V I → Prop}
    (hp : ∀ᵐ y, p y) : ∃ y ∈ ball x r, p y := by
  have : (ae (vol (ball x r))).NeBot :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (measure_ball_pos volume x hr).ne')
  exact ((ae_restrict_mem measurableSet_ball).and (ae_restrict_of_ae hp)).exists

section
variable [DecidableEq I]

lemma Lower.neigh {K : ℝ≥0} (hf : LipschitzWith K f) (h : Lower U f a)
    (ha : 0 < a) (hx : U ∈ 𝓝 x) : f '' U ∈ 𝓝 (f x) := by
  obtain ⟨R,hR,hU⟩ := Metric.mem_nhds_iff.mp hx
  obtain ⟨c,hc,hd⟩ := ae_ball (show 0 < R/4 by positivity) x hf.ae_differentiableAt
  rw [mem_ball,dist_eq_norm] at hc
  have hu : U ∈ 𝓝 c :=
    mem_of_superset (isOpen_ball.mem_nhds (show c ∈ ball x R by
      rw [mem_ball,dist_eq_norm]; linarith)) hU
  obtain ⟨A,r₀,h₀,e⟩ := lowD h ha hu hd
  let r := min (R/4) (r₀/2)
  have hr : 0 < r := by unfold r; positivity
  apply Metric.mem_nhds_iff.mpr
  refine ⟨a * (r/4),by positivity,fun y hy => ?_⟩
  rw [mem_ball,dist_eq_norm] at hy
  let b := fun z : V I => c + ramp (r/2) z • (x-c)
  let w := fun z : V I => ramp (r/4) z • (y-f x)
  let g := fun z => A (f (b z + z) - f (b z) - w z)
  have cb : Continuous b := continuous_const.add ((ramp_c _).smul continuous_const)
  have cw : Continuous w := (ramp_c _).smul continuous_const
  have cg : Continuous g := A.continuous.comp
    (((hf.continuous.comp (cb.add continuous_id)).sub (hf.continuous.comp cb)).sub cw)
  have bd (z) (l : r ≤ ‖z‖) (u : ‖z‖ ≤ 2*r) : ‖g z - z‖ ≤ ‖z‖ / 2 := by
    have h1 := ramp_z (show 0 < r/2 by positivity) (z:=z) (by linarith)
    have h2 := ramp_z (show 0 < r/4 by positivity) (z:=z) (by linarith)
    simpa [g,b,w,h1,h2] using e z (by linarith [show r ≤ r₀/2 from min_le_right _ _])
  obtain ⟨z,hz,hg⟩ := touch hr cg bd
  have hb : ‖b z - c‖ ≤ ‖c-x‖ := by
    unfold b
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,norm_sub_rev x c]
    exact mul_le_of_le_one_left (norm_nonneg _) (ramp_b _ _)
  have hbc : ‖b z - x‖ < R/2 := by linarith [norm_sub_le_norm_sub_add_norm_sub (b z) c x]
  have hbx : b z + z ∈ U := hU (by
    rw [mem_ball,dist_eq_norm,add_sub_right_comm]
    linarith [norm_add_le (b z-x) z,show r ≤ R/4 from min_le_left _ _])
  have hc' : b z ∈ U := hU (by rw [mem_ball,dist_eq_norm]; linarith)
  have he : f (b z + z) - f (b z) = w z :=
    sub_eq_zero.mp (A.injective (hg.trans (map_zero A).symm))
  have ee := h _ hbx _ hc'
  rw [add_sub_cancel_left,he] at ee
  have ev : ‖w z‖ ≤ ‖y-f x‖ := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (ramp_b _ _)
  have hv := lt_of_mul_lt_mul_left ((ee.trans ev).trans_lt hy) ha.le
  have bx : b z = x := by
    simp [b,ramp_e (show 0 < r/2 by positivity) (z:=z) (by linarith)]

  refine ⟨_,hbx,?_⟩
  have wy : w z = y-f x := by simp [w,ramp_e (show 0 < r/4 by positivity) hv.le]
  exact sub_left_injective (show f (b z+z)-f (b z) = y-f (b z) by rw [he,wy,bx])

lemma Lower.open_image {K : ℝ≥0} (hf : LipschitzOnWith K f U) (h : Lower U f a)
    (ha : 0 < a) (ho : IsOpen U) : IsOpen (f '' U) := by
  obtain ⟨g,hg,eg⟩ := hf.extend_pi
  have he : Lower U g a := fun x hx y hy => by rw [← eg hx,← eg hy]; exact h x hx y hy
  rw [eg.image_eq]
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact he.neigh hg ha (ho.mem_nhds hx)
end
end

/-! ## Bi-Lipschitz charts and volume distortion -/

section
open Metric
variable {I : Type} [Fintype I] {S T U : Set (V I)}
  {A B C D K r : ℝ} {f : V I → V I}

section
variable [DecidableEq I]

def Upper (S : Set (V I)) (f : V I → V I) (A : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ A * dist x y

structure Bip (S T : Set (V I)) (A B : ℝ) where
  f : V I → V I
  g : V I → V I
  a : 0 < A
  b : 0 < B
  F : MapsTo f S T
  G : MapsTo g T S
  inv : InvOn g f S T
  L : LipschitzWith A.toNNReal f
  R : LipschitzWith B.toNNReal g
end

lemma Upper.lip (h : Upper S f A) (ha : 0 ≤ A) : LipschitzOnWith A.toNNReal f S :=
  LipschitzOnWith.of_dist_le_mul fun x a y b => by simpa [ha] using h x a y b

lemma make_bip (h : BijOn f S T) (ha : 0 < A) (hb : 0 < B) (l : Upper S f A)
    (k : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ B * dist (f x) (f y)) :
    ∃ c : Bip S T A B, EqOn f c.f S := by
  let g := Function.invFunOn f S
  have hg : MapsTo g T S := h.surjOn.mapsTo_invFunOn
  have e : InvOn g f S T := h.invOn_invFunOn
  have j : Upper T g B := by
    intro x hx y hy
    simpa only [e.2 hx,e.2 hy] using k _ (hg hx) _ (hg hy)
  obtain ⟨u,hu,eu⟩ := (l.lip ha.le).extend_pi
  obtain ⟨v,hv,ev⟩ := (j.lip hb.le).extend_pi
  refine ⟨⟨u,v,ha,hb,h.mapsTo.congr eu,hg.congr ev,⟨?_,?_⟩,hu,hv⟩,eu⟩
  · intro x hx; rw [← eu hx,← ev (h.mapsTo hx),e.1 hx]
  · intro x hx; rw [← ev hx,← eu (hg hx),e.2 hx]

namespace Bip
variable (c : Bip S T A B)

section
variable [DecidableEq I]

def rev : Bip T S B A := ⟨c.g,c.f,c.b,c.a,c.G,c.F,c.inv.symm,c.R,c.L⟩
end

lemma bij : BijOn c.f S T := c.inv.bijOn c.F c.G
lemma image : c.f '' S = T := c.bij.image_eq

lemma dist_le (x y) : dist (c.f x) (c.f y) ≤ A * dist x y := by
  simpa [c.a.le] using c.L.dist_le_mul x y

lemma inv_le {x y} (hx : x ∈ S) (hy : y ∈ S) :
    dist x y ≤ B * dist (c.f x) (c.f y) := by
  have h : dist (c.g (c.f x)) (c.g (c.f y)) ≤ _ := c.rev.dist_le (c.f x) (c.f y)
  rwa [c.inv.1 hx,c.inv.1 hy] at h

lemma lower : Lower S c.f B⁻¹ := by
  intro x hx y hy
  rw [← dist_eq_norm,← dist_eq_norm,inv_mul_le_iff₀ c.b]
  exact c.inv_le hx hy

section
variable [DecidableEq I]

lemma op (c : Bip S T A B) (h : IsOpen S) : IsOpen T :=
  c.image ▸ c.lower.open_image c.L.lipschitzOnWith (inv_pos.mpr c.b) h
end

lemma bd (c : Bip S T A B) (h : Bornology.IsBounded S) : Bornology.IsBounded T :=
  c.image ▸ c.L.isBounded_image h

section
variable [DecidableEq I]

def join (d : Bip T U C D) : Bip S U (C*A) (B*D) where
  f := d.f ∘ c.f
  g := c.g ∘ d.g
  a := mul_pos d.a c.a
  b := mul_pos c.b d.b
  F := d.F.comp c.F
  G := c.G.comp d.G
  inv := c.inv.comp d.inv c.F d.G
  L := by simpa [Real.toNNReal_mul d.a.le] using d.L.comp c.L
  R := by simpa [Real.toNNReal_mul c.b.le] using c.R.comp d.R
end

end Bip
end

section
open Metric
variable {I : Type} [Fintype I] {S T U : Set (V I)}
  {A B C D K r : ℝ} {f : V I → V I}

lemma vimage {L : ℝ≥0} (h : LipschitzOnWith L f S) :
    volume (f '' S) ≤ (L:ℝ≥0∞)^(Fintype.card I) * volume S := by
  simpa only [hausdorffMeasure_pi_real,ENNReal.rpow_natCast] using
    h.hausdorffMeasure_image_le (d:=(Fintype.card I : ℝ)) (Nat.cast_nonneg _)

section
variable [DecidableEq I]

lemma push_le {X : Type} [MeasurableSpace X] {μ ν : Measure X} {f : X → ℝ}
    (h : μ ≤ ENNReal.ofReal A • ν) (ha : 0 ≤ A) (hf : Integrable f ν)
    (h0 : ∀ᵐ x ∂ν, 0 ≤ f x) : (∫ x, f x ∂μ) ≤ A * ∫ x, f x ∂ν := by
  have k := integral_mono_measure h (h0.filter_mono (Measure.absolutelyContinuous_of_le_smul (c:=ENNReal.ofReal A) le_rfl).ae_le)
    (hf.smul_measure ENNReal.ofReal_ne_top)
  simpa [integral_smul_measure,ENNReal.toReal_ofReal ha] using k
end

namespace Bip
variable (c : Bip S T A B)

lemma push : (vol S).map c.f ≤ ENNReal.ofReal (B ^ Fintype.card I) • vol T := by
  refine Measure.le_iff.mpr fun D hD => ?_
  have e : c.f ⁻¹' D ∩ S ⊆ c.g '' (D ∩ T) := by
    rintro x ⟨hd,hx⟩; exact ⟨c.f x,⟨hd,c.F hx⟩,c.inv.1 hx⟩
  have m := c.L.continuous.measurable
  rw [Measure.map_apply m hD,vol,vol,Measure.restrict_apply (m hD),Measure.smul_apply,
    Measure.restrict_apply hD,ENNReal.ofReal_pow c.b.le]
  exact (measure_mono e).trans (vimage c.R.lipschitzOnWith)

lemma dom : Dom ((vol S).map c.f) (vol T) := ⟨_,ENNReal.ofReal_ne_top,c.push⟩

lemma ml {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : V I → E} (c : Bip S T A B)
    (hq : ML (vol T) q) : ML (vol S) (q ∘ c.f) :=
  (c.dom.ml hq).comp_of_map c.L.continuous.aemeasurable

lemma int {q : V I → ℝ} (c : Bip S T A B) (hq : IntegrableOn q T)
    (hn : ∀ x, 0 ≤ q x) :
    (∫ x in S, q (c.f x)) ≤ B ^ Fintype.card I * ∫ x in T, q x := by
  have m := hq.1.mono_ac c.dom.ac
  exact (integral_map c.L.continuous.aemeasurable m).symm.trans_le
    (push_le c.push (pow_nonneg c.b.le _) hq (.of_forall hn))

lemma sq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : V I → E} (c : Bip S T A B)
    (hq : ML (vol T) q) :
    N (vol S) (q ∘ c.f)^2 ≤ B ^ Fintype.card I * N (vol T) q^2 := by
  rw [nsq (c.ml hq),nsq hq]
  exact c.int hq.norm.integrable_sq (fun _ => sq_nonneg _)
end Bip
end

section
open Metric
variable {I : Type} [Fintype I] {S T U : Set (V I)}
  {A B C D K r : ℝ} {f : V I → V I}

section
variable [DecidableEq I]

def box (I : Type) [Fintype I] := ball (0 : V I) 1
end

lemma bbox : Bornology.IsBounded (box I) := isBounded_ball
lemma obox : IsOpen (box I) := isOpen_ball
lemma ibox {x : V I} : x ∈ box I ↔ ‖x‖ < 1 := by simp [box,mem_ball]
lemma zbox : (0 : V I) ∈ box I := mem_ball_self one_pos

namespace Bip
variable (c : Bip S T A B)

section
variable [DecidableEq I]

lemma inner (h : IsOpen S) {x : V I} (hx : x ∈ S) (hr : 0 < r) (k : ball x r ⊆ S) :
    ball (c.f x) (r/B) ⊆ T := by
  have hi : EqOn (c.f ∘ c.g) id (closure T) :=
    (show EqOn (c.f ∘ c.g) id T from fun y hy => c.inv.2 hy).closure
      (c.L.continuous.comp c.R.continuous) continuous_id
  refine (convex_ball _ _).isPreconnected.subset_of_closure_inter_subset (c.op h)
    ⟨c.f x,mem_ball_self (div_pos hr c.b),c.F hx⟩ ?_
  rintro y ⟨hy,hb⟩
  have hm : c.g y ∈ S := by
    have e := c.rev.dist_le y (c.f x)
    change dist (c.g y) (c.g (c.f x)) ≤ B * dist y (c.f x) at e
    rw [c.inv.1 hx] at e
    exact k (mem_ball.mpr (e.trans_lt ((lt_div_iff₀' c.b).mp (mem_ball.mp hb))))
  exact (show c.f (c.g y) = y from hi hy) ▸ c.F hm

lemma core (c : Bip (box I) T A B) {x : V I} (hx : x ∈ box I) :
    ball (c.f x) ((1-‖x‖)/B) ⊆ T := by
  refine c.inner obox hx (sub_pos.mpr (ibox.mp hx)) fun y hy => ibox.mpr ?_
  rw [mem_ball,dist_eq_norm] at hy
  linarith [norm_le_norm_sub_add y x]

lemma center (c : Bip (box I) T A B) : ball (c.f 0) (1/B) ⊆ T :=
  c.inner obox zbox one_pos (Subset.refl _)
end

lemma enlarge (c : Bip S T A B) (ha : A ≤ C) (hb : B ≤ D) : Nonempty (Bip S T C D) := by
  exact ⟨⟨c.f,c.g,c.a.trans_le ha,c.b.trans_le hb,c.F,c.G,c.inv,
    c.L.weaken (Real.toNNReal_mono ha),c.R.weaken (Real.toNNReal_mono hb)⟩⟩
end Bip
end

/-! ## Charts for the reference section -/

section
open Metric
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def rad (e : E ≃L[ℝ] F) (x : E) := (‖x‖ / ‖e x‖) • e x

lemma rad_n (e : E ≃L[ℝ] F) (x : E) : ‖rad e x‖ = ‖x‖ := by
  by_cases h : x = 0
  · simp [rad,h]
  rw [rad,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (by simpa using h))]

lemma rad_inv (e : E ≃L[ℝ] F) (x : E) : rad e.symm (rad e x) = x := by
  by_cases h : x = 0
  · simp [rad,h]
  have hx := norm_pos_iff.mpr h
  have he : 0 < ‖e x‖ := norm_pos_iff.mpr (by simpa using h)
  rw [rad,rad_n,rad,map_smul,e.symm_apply_apply,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity),smul_smul]
  convert one_smul ℝ x using 2
  field_simp

lemma rad_lip (e : E ≃L[ℝ] F) : ∃ K, LipschitzWith K (rad e) := by
  let a := ‖e.symm.toContinuousLinearMap‖
  let b := ‖e.toContinuousLinearMap‖
  have ha : 0 ≤ a := norm_nonneg e.symm.toContinuousLinearMap
  have hb : 0 ≤ b := norm_nonneg e.toContinuousLinearMap
  refine ⟨⟨2*(a*b)+1,by positivity⟩,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  let r := ‖x‖ / ‖e x‖
  let s := ‖y‖ / ‖e y‖
  have hr : 0 ≤ r := by unfold r; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have he : r ≤ a := by
    by_cases h : x = 0
    · simpa [r,h] using ha
    exact (div_le_iff₀ (norm_pos_iff.mpr (by simpa using h : e x ≠ 0))).mpr
      (by simpa only [ContinuousLinearEquiv.coe_coe,e.symm_apply_apply] using
        e.symm.toContinuousLinearMap.le_opNorm (e x))
  let z := r • e y
  have dz : dist (rad e x) z ≤ a * b * dist x y := by
    change dist (r • e x) (r • e y) ≤ _
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_nonneg hr,mul_assoc]
    exact mul_le_mul he (e.toContinuousLinearMap.lipschitz.dist_le_mul _ _)
      dist_nonneg ha
  have eg : dist z (rad e y) = |‖z‖-‖rad e y‖| := by
    change dist (r • e y) (s • e y) = |‖r • e y‖ - ‖s • e y‖|
    rw [dist_eq_norm,← sub_smul,norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg hs,← sub_mul,
      abs_mul,abs_of_nonneg (norm_nonneg _)]
  have h := abs_norm_sub_norm_le z (rad e x)
  rw [← dist_eq_norm,rad_n,dist_comm] at h
  rw [rad_n] at eg
  have k := abs_norm_sub_norm_le x y
  rw [← dist_eq_norm] at k
  have i := abs_sub_le ‖z‖ ‖x‖ ‖y‖
  change _ ≤ (2*(a*b)+1)*dist x y
  linarith only [eg,h,k,i,dz,dist_triangle (rad e x) z (rad e y)]
end

variable {I : Type} [Fintype I] [DecidableEq I]

def roundB (I : Type) [Fintype I] := {x : V I | (∑ i, x i ^ 2) < 1}

lemma round_chart (I : Type) [Fintype I] [DecidableEq I] :
    ∃ K : ℝ, 1 ≤ K ∧ Nonempty (Bip (box I) (roundB I) K K) := by
  let e : V I ≃L[ℝ] EuclideanSpace ℝ I :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm
  have m (x : V I) : x ∈ roundB I ↔ ‖e x‖ < 1 := by
    rw [EuclideanSpace.norm_eq,Real.sqrt_lt' one_pos,one_pow]
    simp [roundB,e]
  let f := e.symm ∘ rad e
  let g := rad e.symm ∘ e
  have inv : InvOn g f (box I) (roundB I) :=
    ⟨fun x _ => by simp [g,f,rad_inv],fun x _ => (congrArg e.symm (rad_inv e.symm (e x))).trans (e.symm_apply_apply _)⟩
  obtain ⟨a,h⟩ := rad_lip e
  obtain ⟨b,h'⟩ := rad_lip e.symm
  have lf := e.symm.toContinuousLinearMap.lipschitz.comp h
  have lg := h'.comp e.toContinuousLinearMap.lipschitz
  let L := ‖e.symm.toContinuousLinearMap‖₊ * a
  let H := b * ‖e.toContinuousLinearMap‖₊
  let K := max 1 (max (L:ℝ) (H:ℝ))
  have hk : 1 ≤ K := le_max_left _ _
  have hp := one_pos.trans_le hk
  refine ⟨K,hk,⟨⟨f,g,hp,hp,?_,?_,inv,lf.weaken ?_,lg.weaken ?_⟩⟩⟩
  · intro x hx; simpa [m,f,rad_n] using ibox.mp hx
  · intro x hx; simpa [ibox,g,rad_n] using (m x).mp hx
  · change L ≤ K.toNNReal
    exact_mod_cast (show (L:ℝ) ≤ ↑K.toNNReal by rw [Real.coe_toNNReal _ hp.le]; unfold K; grind)
  · change H ≤ K.toNNReal
    exact_mod_cast (show (H:ℝ) ≤ ↑K.toNNReal by rw [Real.coe_toNNReal _ hp.le]; unfold K; grind)
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

structure Fib (U : Set (V I)) (S : V I → Set (V K)) (A : ℝ) where
  one : 1 ≤ A
  c : ∀ x ∈ U, Bip (box K) (S x) A A
  move : ∀ x (hx : x ∈ U) y (hy : y ∈ U) z, z ∈ box K →
    dist ((c x hx).f z) ((c y hy).f z) ≤ A * dist x y

lemma fib_intro {m d : ℕ} {U : Set (Horizontal m)} {S : Horizontal m → Set (Vertical d)}
    (h : HasSliceCharts m d U S) : ∃ A : ℝ, Nonempty (Fib U S A) := by
  obtain ⟨L,a,b,hj,hl,hr⟩ := h
  obtain ⟨B,hB,⟨R⟩⟩ := round_chart (Fin d)
  let T := 1 + (a:ℝ) + b
  have ha : (a:ℝ) ≤ T := by unfold T; linarith [b.coe_nonneg]
  have hb : (b:ℝ) ≤ T := by unfold T; linarith [a.coe_nonneg]
  have ht : 1 ≤ T := by unfold T; linarith [a.coe_nonneg,b.coe_nonneg]
  have hp : 0 < T := one_pos.trans_le ht
  let l := fun x z => L (x,z)
  have u {x y} (hx : x ∈ U) (hy : y ∈ U) {z w} (hz : z ∈ roundB (Fin d)) (hw : w ∈ roundB (Fin d)) :
      dist (l x z) (l y w) ≤ T * max (dist x y) (dist z w) := by
    have e := hl.dist_le_mul (x,z) ⟨hx,hz⟩ (y,w) ⟨hy,hw⟩
    simp only [Prod.dist_eq] at e
    exact (le_max_right _ _).trans (e.trans (mul_le_mul_of_nonneg_right ha (le_max_of_le_left dist_nonneg)))
  have localB (x) (hx : x ∈ U) :
      ∃ q : Bip (roundB (Fin d)) (S x) T T, EqOn (l x) q.f (roundB (Fin d)) := by
    refine make_bip ?_ hp hp ?_ ?_
    · refine ⟨fun z hz => (hj.mapsTo (show (x,z) ∈ U ×ˢ roundB (Fin d) from ⟨hx,hz⟩)).2,?_,?_⟩
      · intro z hz w hw e
        exact congrArg Prod.snd (hj.injOn (x₁:=(x,z)) ⟨hx,hz⟩ (x₂:=(x,w)) ⟨hx,hw⟩ (Prod.ext rfl e))
      · intro z hz
        obtain ⟨⟨y,w⟩,⟨hy,hw⟩,e⟩ := hj.surjOn (show (x,z) ∈ {p | p.1 ∈ U ∧ p.2 ∈ S p.1} from ⟨hx,hz⟩)
        have ey : y = x := congrArg Prod.fst e
        subst y
        exact ⟨w,hw,congrArg Prod.snd e⟩
    · intro z hz w hw
      simpa [dist_nonneg] using u hx hx hz hw
    · intro z hz w hw
      have e := hr (x,z) ⟨hx,hz⟩ (x,w) ⟨hx,hw⟩
      have e' := NNReal.coe_le_coe.mpr e
      simp only [NNReal.coe_mul,coe_nndist,Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at e'
      exact e'.trans (mul_le_mul_of_nonneg_right hb dist_nonneg)
  choose q e using localB
  have h1 : T ≤ T * B := le_mul_of_one_le_right hp.le hB
  let p := fun x hx => R.join (q x hx)
  have he : B*T = T*B := mul_comm _ _
  let c : ∀ x ∈ U, Bip (box (Fin d)) (S x) (T*B) (T*B) :=
    fun x hx => ⟨(p x hx).f,(p x hx).g,(p x hx).a,by rw [← he];exact (p x hx).b,
      (p x hx).F,(p x hx).G,(p x hx).inv,(p x hx).L,(p x hx).R.weaken (Real.toNNReal_mono he.le)⟩
  refine ⟨T*B,⟨⟨ht.trans h1,c,fun x hx y hy z hz => ?_⟩⟩⟩
  change dist ((q x hx).f (R.f z)) ((q y hy).f (R.f z)) ≤ _
  rw [← e x hx (R.F hz),← e y hy (R.F hz)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (dist_nonneg (x:=x) (y:=y)))
  simpa [dist_nonneg] using u hx hy (R.F hz) (R.F hz)
end

/-! ## Horizontal and vertical coordinates -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

section
variable [DecidableEq I] [DecidableEq K]

def xx (z : V (I ⊕ K)) := z ∘ Sum.inl
def yy (z : V (I ⊕ K)) := z ∘ Sum.inr
abbrev xy (x : V I) (y : V K) := Sum.elim x y
end

@[simp] lemma xy_x {I K : Type} (x : V I) (y : V K) : xx (xy x y) = x := rfl
@[simp] lemma xy_y {I K : Type} (x : V I) (y : V K) : yy (xy x y) = y := rfl
@[simp] lemma xy_xy {I K : Type} (z : V (I ⊕ K)) : xy (xx z) (yy z) = z := by funext i; cases i <;> rfl

lemma xyn (z : V (I ⊕ K)) : ‖z‖ = max ‖xx z‖ ‖yy z‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr
    rintro (i|i)
    · exact le_max_of_le_left (norm_le_pi_norm (xx z) i)
    exact le_max_of_le_right (norm_le_pi_norm (yy z) i)
  · exact max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      norm_le_pi_norm z (Sum.inl i)) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      norm_le_pi_norm z (Sum.inr i))

lemma xyd (z w : V (I ⊕ K)) :
    dist z w = max (dist (xx z) (xx w)) (dist (yy z) (yy w)) := by
  simp only [dist_eq_norm]
  exact xyn _

lemma xybox {z : V (I ⊕ K)} : z ∈ box (I ⊕ K) ↔ xx z ∈ box I ∧ yy z ∈ box K := by
  simp only [ibox,xyn z,max_lt_iff]

section
variable [DecidableEq I] [DecidableEq K]

def tube (U : Set (V I)) (S : V I → Set (V K)) (δ : ℝ) :=
  {p : V (I ⊕ K) | xx p ∈ U ∧ ∃ y ∈ S (xx p), yy p = δ • y}

def cyl (U : Set (V I)) (K : Type) [Fintype K] :=
  {p : V (I ⊕ K) | xx p ∈ U ∧ yy p ∈ box K}
end

lemma xc {I K : Type} : Continuous (xx : V (I ⊕ K) → V I) := continuous_pi fun _ => continuous_apply _
lemma yc {I K : Type} : Continuous (yy : V (I ⊕ K) → V K) := continuous_pi fun _ => continuous_apply _

lemma cyl_op {I : Type} {U : Set (V I)} (h : IsOpen U) : IsOpen (cyl U K) := (h.preimage xc).inter (obox.preimage yc)

lemma tube_iff {I K : Type} {U : Set (V I)} {S : V I → Set (V K)} {x : V I} {y : V K} :
    xy x y ∈ tube U S δ ↔ x ∈ U ∧ y ∈ (fun z => δ • z) '' S x := by
  simp [tube,eq_comm]

lemma tube_le {I K : Type} {U P : Set (V I)} {S : V I → Set (V K)} (h : P ⊆ U) : tube P S δ ⊆ tube U S δ :=
  fun _ hx => ⟨h hx.1,hx.2⟩
end

/-! ## Charts on the variable thin domain -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

namespace Fib
variable (h : Fib U S A)

section
variable [DecidableEq I] [DecidableEq K]

def L (h : Fib U S A) (x : V I) : V K → V K := by
  classical
  exact if hx : x ∈ U then (h.c x hx).f else 0
end

lemma l_eq {x : V I} (hx : x ∈ U) : h.L x = (h.c x hx).f := by simp [L,hx]
lemma bij {x : V I} (hx : x ∈ U) : BijOn (h.L x) (box K) (S x) := h.l_eq hx ▸ (h.c x hx).bij
lemma pos (h : Fib U S A) : 0 < A := one_pos.trans_le h.one

lemma lip {x x' : V I} {z z' : V K} (hx : x ∈ U) (hx' : x' ∈ U) (hz : z' ∈ box K) :
    dist (h.L x z) (h.L x' z') ≤ A * dist z z' + A * dist x x' := by
  rw [h.l_eq hx,h.l_eq hx']
  exact (dist_triangle _ _ _).trans
    (add_le_add ((h.c x hx).dist_le z z') (h.move x hx x' hx' _ hz))

lemma low {x x' : V I} {z z' : V K} (hx : x ∈ U) (hx' : x' ∈ U)
    (hz : z ∈ box K) (hz' : z' ∈ box K) :
    dist z z' ≤ A * (dist (h.L x z) (h.L x' z') + A * dist x' x) := by
  rw [h.l_eq hx,h.l_eq hx']
  exact ((h.c x hx).inv_le hz hz').trans (mul_le_mul_of_nonneg_left
    ((dist_triangle _ _ _).trans (add_le_add le_rfl (h.move x' hx' x hx _ hz'))) h.pos.le)

section
variable [DecidableEq I] [DecidableEq K]

def total (b : V I → V I) (δ : ℝ) (p : V (I ⊕ K)) :=
  xy (b (xx p)) (δ • h.L (b (xx p)) (yy p))
end

lemma totbij (b : Bip P U (B*δ) (B/δ)) (hδ : 0 < δ) :
    BijOn (h.total b.f δ) (cyl P K) (tube U S δ) := by
  refine ⟨fun z hz => ⟨b.F hz.1,_,(h.bij (b.F hz.1)).mapsTo hz.2,rfl⟩,?_,?_⟩
  · intro z hz w hw e
    have e1 : xx z = xx w := b.bij.injOn hz.1 hw.1 (congrArg xx e)
    have e2 : δ • h.L (b.f (xx z)) (yy z) = δ • h.L (b.f (xx w)) (yy w) := congrArg yy e
    rw [← e1] at e2
    have e3 := (h.bij (b.F hz.1)).injOn hz.2 hw.2 (smul_right_injective _ hδ.ne' e2)
    exact (xy_xy z).symm.trans ((congrArg₂ xy e1 e3).trans (xy_xy w))
  · rintro z ⟨hx,y,hy,ey⟩
    obtain ⟨x,hx',ex⟩ := b.bij.surjOn hx
    obtain ⟨u,hu,eu⟩ := (h.bij hx).surjOn hy
    exact ⟨xy x u,⟨hx',hu⟩,by simp only [total,xy_x,xy_y,ex,eu,← ey,xy_xy]⟩

end Fib
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

section
variable [DecidableEq I] [DecidableEq K]

lemma costs {d x y u v : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ B) (hp : 0 < δ) (h1 : δ ≤ 1)
    (hx : 0 ≤ x) (hu : 0 ≤ u)
    (h : u ≤ B*δ*x) (i : x ≤ B/δ*u) (k : v ≤ A*y + A*u)
    (l : y ≤ A*(v+A*u)) (e : d = max u (δ*v)) :
    d ≤ 2*A^2*B*δ*max x y ∧ max x y ≤ 2*A^2*B/δ*d := by
  have ap : 0 < A := by linarith
  have bp : 0 < B := by linarith
  let m := max x y
  have hm : 0 ≤ m := hx.trans (le_max_left _ _)
  have h' : u ≤ B*δ*m := h.trans (by gcongr; exact le_max_left _ _)
  have h'' : u ≤ B*m := h'.trans (by nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg bp.le hm)])
  have ky : y ≤ B*m := (le_max_right _ _).trans (le_mul_of_one_le_left hm hb)
  have ab : 1 ≤ A^2*B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) hb
  have hN : 0 ≤ d := by rw [e]; exact hu.trans (le_max_left _ _)
  constructor
  · rw [e]
    apply max_le
    · apply h'.trans
      have t : 1 ≤ 2*A^2 := by nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left bp.le t) hp.le) hm
    · have km := k.trans (add_le_add (mul_le_mul_of_nonneg_left ky ap.le)
        (mul_le_mul_of_nonneg_left h'' ap.le))
      apply (mul_le_mul_of_nonneg_left km hp.le).trans
      change _ ≤ 2*A^2*B*δ*m
      linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ A*B*δ*m by positivity)]
  · have pu : u ≤ d := e ▸ le_max_left _ _
    have pv : v ≤ d/δ := (le_div_iff₀' hp).mpr (e ▸ le_max_right _ _)
    apply max_le
    · refine i.trans (mul_le_mul (div_le_div_of_nonneg_right ?_ hp.le) pu hu (by positivity))
      nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) ha) bp.le]
    · have ud : u ≤ d/δ := pu.trans (le_div_self hN hp h1)
      have av : v ≤ A*(d/δ) := pv.trans (le_mul_of_one_le_left (by positivity) ha)
      apply (l.trans (mul_le_mul_of_nonneg_left
        (add_le_add av (mul_le_mul_of_nonneg_left ud ap.le)) ap.le)).trans
      rw [div_mul_eq_mul_div]
      have e' : A * (A*(d/δ) + A*(d/δ)) = 2*A^2*d/δ := by ring
      rw [e']
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hb) hN) hp.le

def ck (A B : ℝ) := 2*A^2*B
end

lemma Fib.total_chart (h : Fib U S A) (b : Bip P U (B*δ) (B/δ))
    (hb : 1 ≤ B) (hδ : 0 < δ) (h1 : δ ≤ 1) :
    Nonempty (Bip (cyl P K) (tube U S δ) (ck A B * δ) (ck A B / δ)) := by
  have ha := h.pos
  have hp : 0 < ck A B := by unfold ck; positivity
  have q (z) (hz : z ∈ cyl P K) (w) (hw : w ∈ cyl P K) :=
    costs (d:=dist (h.total b.f δ z) (h.total b.f δ w)) h.one hb hδ h1
      dist_nonneg dist_nonneg
      (b.dist_le _ _) (b.inv_le hz.1 hw.1) (h.lip (b.F hz.1) (b.F hw.1) hw.2)
      (by rw [dist_comm (b.f (xx z))]; exact h.low (b.F hz.1) (b.F hw.1) hz.2 hw.2)
      (by rw [xyd];simp only [Fib.total,xy_x,xy_y,dist_smul₀,Real.norm_eq_abs,abs_of_pos hδ])
  obtain ⟨c,_⟩ := make_bip (h.totbij b hδ) (mul_pos hp hδ) (div_pos hp hδ)
    (fun z hz w hw => by rw [xyd z w]; exact (q z hz w hw).1)
    (fun z hz w hw => by rw [xyd z w]; exact (q z hz w hw).2)
  exact ⟨c⟩
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

lemma cyl_bd (h : Bornology.IsBounded U) : Bornology.IsBounded (cyl U K) := by
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_closedBall 0).mp h
  refine (isBounded_closedBall (x:=(0 : V (I ⊕ K))) (r:=max r 1)).subset ?_
  intro p hp
  rw [mem_closedBall,dist_zero_right,xyn]
  exact max_le_max (by simpa [mem_closedBall] using hr hp.1) (ibox.mp hp.2).le

section
variable [DecidableEq K]

lemma scale_id (U : Set (V I)) (hd : 0 < δ) (h1 : δ ≤ 1) :
    Nonempty (Bip U U (δ⁻¹ * δ) (δ⁻¹ / δ)) := by
  obtain ⟨c,_⟩ := make_bip (Set.bijOn_id (s:=U)) (by positivity : 0 < δ⁻¹*δ)
    (by positivity : 0 < δ⁻¹/δ)
    (fun x hx y hy => by simp [hd.ne'])
    (fun x hx y hy => le_mul_of_one_le_left dist_nonneg
      ((one_le_div hd).mpr (h1.trans (one_le_inv₀ hd |>.mpr h1))))
  exact ⟨c⟩
end

section
variable [DecidableEq I] [DecidableEq K]

lemma Fib.geom (h : Fib U S A) (hd : 0 < δ) (h1 : δ ≤ 1) (o : IsOpen U)
    (b : Bornology.IsBounded U) : IsOpen (tube U S δ) ∧ Bornology.IsBounded (tube U S δ) := by
  obtain ⟨c⟩ := scale_id U hd h1
  obtain ⟨d⟩ := h.total_chart c ((one_le_inv₀ hd).mpr h1) hd h1
  exact ⟨d.op (cyl_op o),d.bd (cyl_bd b)⟩

def Fib.res (h : Fib U S A) (e : P ⊆ U) : Fib P S A :=
  ⟨h.one,fun x hx => h.c x (e hx),fun x hx y hy => h.move x (e hx) y (e hy)⟩

def Patch (P : Set (V I)) (B δ : ℝ) := Nonempty (Bip (box I) P (B*δ) (B/δ))
end

lemma Fib.patch (h : Fib U S A) (b : Patch P B δ) (e : P ⊆ U) (hb : 1 ≤ B)
    (hd : 0 < δ) (h1 : δ ≤ 1) : Patch (tube P S δ) (ck A B) δ := by
  obtain ⟨b⟩ := b
  have eq : cyl (box I) K = box (I ⊕ K) := by ext; exact xybox.symm
  unfold Patch
  rw [← eq]
  exact (h.res e).total_chart b hb hd h1
end

/-! ## Section volumes and first moments -/

section
open Metric
variable {I : Type} [Fintype I] {S T U : Set (V I)}
  {A B C D K r : ℝ} {f : V I → V I}

section
variable [DecidableEq I]

def vs (S : Set (V I)) := (volume : Measure (V I)).real S
end

lemma vol_ball (x : V I) {r : ℝ} (hr : 0 < r) :
    vs (ball x r) = (2*r)^Fintype.card I := by
  rw [vs,Measure.real,Real.volume_pi_ball _ hr, ENNReal.toReal_ofReal (by positivity)]

lemma vs_image {f : V I → V I} (ha : 0 < A) (h : LipschitzWith A.toNNReal f)
    (hb : Bornology.IsBounded S) : vs (f '' S) ≤ A^Fintype.card I * vs S := by
  have e := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (ENNReal.coe_ne_top (r:=A.toNNReal))) hb.measure_lt_top.ne)
      (vimage (S:=S) h.lipschitzOnWith)
  simpa [vs,Measure.real,ENNReal.toReal_mul,ENNReal.toReal_pow,ha.le] using e

section
variable [DecidableEq I]

def strip (I : Type) [Fintype I] (r : ℝ) := box I \ ball (0 : V I) (1-r)
def ck0 (I : Type) [Fintype I] := (2:ℝ)^Fintype.card I * (Fintype.card I + 1 : ℝ)
end

lemma vs_strip (I : Type) [Fintype I] (hr : 0 ≤ r) :
    vs (strip I r) ≤ ck0 I * r := by
  have b : vs (box I) = (2:ℝ)^Fintype.card I := by simpa only [mul_one,box] using vol_ball (0:V I) one_pos
  rcases lt_or_ge r 1 with h|h
  · have hd : vs (strip I r) = vs (box I) - vs (ball (0 : V I) (1-r)) :=
      measureReal_sdiff (ball_subset_ball (by linarith : 1-r ≤ 1)) measurableSet_ball bbox.measure_lt_top.ne
    rw [hd,b,vol_ball _ (by linarith),mul_pow,ck0]
    have := one_add_mul_le_pow (show -2 ≤ -r by linarith) (Fintype.card I)
    rw [← sub_eq_add_neg] at this
    linarith only [mul_le_mul_of_nonneg_left this (show 0 ≤ (2:ℝ)^Fintype.card I by positivity),
      mul_nonneg (show 0 ≤ (2:ℝ)^Fintype.card I by positivity) hr]
  refine (show vs (strip I r) ≤ vs (box I) from
    measureReal_mono sdiff_subset bbox.measure_lt_top.ne).trans ?_
  rw [b,ck0,mul_assoc]
  exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le
    (by simp) h)
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

section
variable [DecidableEq I] [DecidableEq K]

def gvol (S : V I → Set (V K)) (x : V I) := vs (S x)
end

namespace Fib
variable (h : Fib U S A) {x y : V I}

section
variable [DecidableEq K]

lemma sop (h : Fib U S A) (hx : x ∈ U) : IsOpen (S x) := (h.c x hx).op obox
end

lemma sbd (h : Fib U S A) (hx : x ∈ U) : Bornology.IsBounded (S x) := (h.c x hx).bd bbox
lemma sfin (h : Fib U S A) (hx : x ∈ U) : volume (S x) < ⊤ := (h.sbd hx).measure_lt_top
section
variable [DecidableEq K]

lemma sm (h : Fib U S A) (hx : x ∈ U) : MeasurableSet (S x) := (h.sop hx).measurableSet

lemma glo (h : Fib U S A) (hx : x ∈ U) : (2*(1/A))^Fintype.card K ≤ gvol S x := by
  have p := h.pos
  rw [← vol_ball ((h.c x hx).f 0) (by positivity : 0 < 1/A)]
  exact measureReal_mono (h.c x hx).center (h.sfin hx).ne

lemma gp (h : Fib U S A) (hx : x ∈ U) : 0 < gvol S x := by
  have p := h.pos
  exact lt_of_lt_of_le (by positivity) (h.glo hx)
end

lemma ghi (h : Fib U S A) (hx : x ∈ U) : gvol S x ≤ A^Fintype.card K * 2^Fintype.card K := by
  have e := vs_image h.pos (h.c x hx).L (S:=box K) bbox
  rw [(h.c x hx).image, box,vol_ball _ one_pos,mul_one] at e
  exact e

section
variable [DecidableEq K]

lemma in_strip (hx : x ∈ U) (hy : y ∈ U) :
    S x \ S y ⊆ (h.c x hx).f '' strip K (A^2 * dist x y) := by
  rintro z ⟨hz,hn⟩
  obtain ⟨w,hw,rfl⟩ := (h.c x hx).bij.surjOn hz
  refine ⟨w,⟨hw,fun hw' => hn ((h.c y hy).core hw ?_)⟩,rfl⟩
  rw [mem_ball,dist_zero_right] at hw'
  exact mem_ball.mpr ((h.move x hx y hy w hw).trans_lt ((lt_div_iff₀ h.pos).mpr (by linarith)))

lemma sd (h : Fib U S A) (hx : x ∈ U) (hy : y ∈ U) : vs (S x \ S y) ≤
    (A^Fintype.card K * ck0 K * A^2) * dist x y := by
  have hp := h.pos
  have k := h.in_strip hx hy
  have b : Bornology.IsBounded (strip K (A^2*dist x y)) := bbox.subset sdiff_subset
  refine (measureReal_mono k ((h.c x hx).L.isBounded_image b).measure_lt_top.ne).trans ?_
  refine (vs_image h.pos (h.c x hx).L b).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left (vs_strip K (by positivity : 0 ≤ A^2*dist x y))
    (pow_nonneg hp.le (Fintype.card K)))
  exact le_of_eq (by ring)
end

end Fib
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

section
variable [DecidableEq I] [DecidableEq K]

def OnLip {E F : Type} [PseudoMetricSpace E] [PseudoMetricSpace F] (U : Set E) (f : E → F) :=
  ∃ A : ℝ≥0, LipschitzOnWith A f U

def cen (S : V I → Set (V K)) (x : V I) := (gvol S x)⁻¹ • ∫ y in S x, y
end

section
variable [DecidableEq I]

lemma c_int {E : Type} [NormedAddCommGroup E] {f : V K → E} {T : Set (V K)}
    (h : Continuous f) (b : Bornology.IsBounded T) : IntegrableOn f T :=
  (h.continuousOn.integrableOn_compact b.isCompact_closure).mono_set subset_closure
end

namespace Fib
variable (h : Fib U S A)

section
variable [DecidableEq I] [DecidableEq K]

lemma sized (h : Fib U S A) (o : IsOpen U) (b : Bornology.IsBounded U) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ U, ∀ z ∈ S x, ‖z‖ ≤ R := by
  obtain ⟨R,hr⟩ := (h.geom one_pos le_rfl o b).2.exists_norm_le
  refine ⟨max 1 R,lt_max_of_lt_left one_pos,fun x hx z hz => ?_⟩
  have hw := hr (xy x z) ⟨hx,z,hz,(one_smul ℝ _).symm⟩
  rw [xyn,xy_y] at hw
  exact ((le_max_right _ _).trans hw).trans (le_max_right _ _)
end

section
variable [DecidableEq K]

lemma moment {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Fib U S A) {q : V K → E} (hq : Continuous q) {R : ℝ} (hr : 0 ≤ R)
    (hb : ∀ x ∈ U, ∀ z ∈ S x, ‖q z‖ ≤ R) :
    OnLip U (fun x => ∫ z in S x, q z) := by
  let c := A^Fintype.card K * ck0 K * A^2
  have hc : 0 ≤ c := by have := h.pos; unfold c ck0; positivity
  refine ⟨⟨R*c+R*c,by positivity⟩,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  let M := fun x => ∫ z in S x, q z
  have e {x y} (hx : x ∈ U) (hy : y ∈ U) :
      dist (M x) (∫ z in S x ∩ S y, q z) ≤ R*c * dist x y := by
    rw [dist_eq_norm,mul_assoc]
    unfold M
    rw [← setIntegral_sdiff ((h.sm hx).inter (h.sm hy)) (c_int hq (h.sbd hx))
      inter_subset_left,show S x \ (S x ∩ S y) = S x \ S y by ext; simp]
    exact (norm_setIntegral_le_of_norm_le_const ((h.sbd hx).subset sdiff_subset).measure_lt_top
      (fun z hz => hb x hx z hz.1)).trans (mul_le_mul_of_nonneg_left (h.sd hx hy) hr)
  have e' := e hy hx
  rw [inter_comm,dist_comm (M y),dist_comm y x] at e'
  change dist (M x) (M y) ≤ (R*c+R*c) * dist x y
  rw [add_mul]
  exact (dist_triangle _ _ _).trans (add_le_add (e hx hy) e')

lemma glip (h : Fib U S A) : OnLip U (gvol S) := by
  simpa [gvol,vs,setIntegral_const] using! h.moment (q:=fun _ => (1:ℝ)) continuous_const
    zero_le_one (fun _ _ _ _ => by simp)

lemma cb {R : ℝ} (h : Fib U S A) (hb : ∀ x ∈ U, ∀ z ∈ S x, ‖z‖ ≤ R) {x} (hx : x ∈ U) :
    ‖cen S x‖ ≤ R := by
  rw [cen,norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (h.gp hx)),
    inv_mul_le_iff₀ (h.gp hx),mul_comm]
  exact norm_setIntegral_le_of_norm_le_const (h.sfin hx) (hb x hx)
end

end Fib
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

section
variable [DecidableEq I] [DecidableEq K]

def base (U : Set (V I)) (S : V I → Set (V K)) := (vol U).withDensity (fun x => volume (S x))
def thin (U : Set (V I)) (S : V I → Set (V K)) (δ : ℝ) :=
  ENNReal.ofReal ((δ ^ Fintype.card K)⁻¹) • vol (tube U S δ)
end

lemma thin_w (hd : 0 < δ) : Wgt (thin U S δ) (vol (tube U S δ)) := Wgt.scale (by positivity)

section
variable [DecidableEq I] [DecidableEq K]

lemma Dom.lower {X : Type} [MeasurableSpace X] {μ ν : Measure X} {a : ℝ}
    (hp : 0 < a) (h : ENNReal.ofReal a • μ ≤ ν) : Dom μ ν := by
  refine ⟨_, ENNReal.ofReal_ne_top (r:=a⁻¹),?_⟩
  have eq : ENNReal.ofReal a⁻¹ • (ENNReal.ofReal a • μ) = μ := by
    rw [smul_smul,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hp.ne',
      ENNReal.ofReal_one,one_smul]
  rw [← eq]
  intro D
  rw [Measure.smul_apply,Measure.smul_apply (ENNReal.ofReal a⁻¹)]
  exact mul_le_mul_right (h D) _
end

namespace Fib

section
variable [DecidableEq K]

lemma wr (h : Fib U S A) (o : IsOpen U) : Wgt (base U S) (vol U) := by
  have a := h.pos
  refine ⟨Dom.lower (show 0 < (2*(1/A))^Fintype.card K by positivity) ?_,
    ⟨_,ENNReal.ofReal_ne_top (r:=A^Fintype.card K * 2^Fintype.card K),?_⟩⟩
  · rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem o.measurableSet] with x hx
    exact (ENNReal.ofReal_le_ofReal (h.glo hx)).trans_eq
      (ENNReal.ofReal_toReal (h.sfin hx).ne)
  · rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem o.measurableSet] with x hx
    exact (ENNReal.ofReal_toReal (h.sfin hx).ne).symm.trans_le
      (ENNReal.ofReal_le_ofReal (h.ghi hx))

lemma ce (h : Fib U S A) {x} (hx : x ∈ U) :
    gvol S x • cen S x = ∫ y in S x, y := by rw [cen,smul_inv_smul₀ (h.gp hx).ne']
end

section
variable [DecidableEq I] [DecidableEq K]

lemma clip (h : Fib U S A) (o : IsOpen U) (b : Bornology.IsBounded U) :
    OnLip U (cen S) := by
  obtain ⟨R,hR,hb⟩ := h.sized o b
  obtain ⟨a,ha⟩ := h.glip
  obtain ⟨d,hd⟩ := h.moment (q:=id) continuous_id hR.le hb
  let u := (2*(1/A))^Fintype.card K
  have hu : 0 < u := by have := h.pos; unfold u; positivity
  refine ⟨⟨((d:ℝ)+a*R)/u,by positivity⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have e := hd.dist_le_mul x hx y hy
  simp only [id_eq,← h.ce hx,← h.ce hy] at e
  have k : dist (gvol S y • cen S y) (gvol S x • cen S y) ≤ a * dist x y * R := by
    rw [dist_eq_norm,← sub_smul,norm_smul,← dist_eq_norm,dist_comm]
    exact mul_le_mul (ha.dist_le_mul x hx y hy) (h.cb hb hy) (norm_nonneg _) (by positivity)
  have m := (dist_triangle _ _ _).trans (add_le_add e k)
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (h.gp hx)] at m
  change _ ≤ ((d:ℝ)+a*R)/u * dist x y
  rw [div_mul_eq_mul_div,le_div_iff₀ hu,mul_comm]
  exact (mul_le_mul_of_nonneg_right (h.glo hx) dist_nonneg).trans (by linarith only [m])
end

end Fib
end

/-! ## Disintegration with the rescaled measure -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

section
variable [DecidableEq I] [DecidableEq K]

abbrev secV (S : V I → Set (V K)) (δ : ℝ) (x : V I) := (fun y => δ • y) '' S x

def stack (I K : Type) [Fintype I] [Fintype K] :
    (V I × V K) ≃ᵐ V (I ⊕ K) := (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)).symm
end

lemma stack_eq (x : V I) (y : V K) : stack I K (x,y) = xy x y := by
  funext i; cases i <;> rfl

section
variable [DecidableEq I] [DecidableEq K]

lemma stack_mp (I K : Type) [Fintype I] [Fintype K] :
    MeasurePreserving (stack I K) volume volume :=
  volume_measurePreserving_sumPiEquivProdPi_symm (fun _ => ℝ)
end

lemma sec_path {I K : Type} (x : V I) : Continuous (xy x : V K → V (I ⊕ K)) := by
  apply continuous_pi
  rintro (i|j)
  · exact continuous_const
  · exact continuous_apply j

lemma sec_pre {I K : Type} {U : Set (V I)} {S : V I → Set (V K)} {x : V I} (hx : x ∈ U) :
    (xy x) ⁻¹' tube U S δ = secV S δ x := by
  ext y; simp [tube_iff,hx,secV]

lemma sec_meas (m : MeasurableSet (tube U S δ)) {x : V I} (hx : x ∈ U) :
    MeasurableSet (secV S δ x) := by rw [← sec_pre hx]; exact (sec_path x).measurable m

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : V (I ⊕ K) → E}

section
variable [DecidableEq I] [DecidableEq K]

def slice (f : V (I ⊕ K) → E) (x : V I) (y : V K) := f (xy x y)

def rows (S : V I → Set (V K)) (δ : ℝ) (f : V (I ⊕ K) → E) (x : V I) :=
  ∫ y in secV S δ x, slice f x y
end

lemma fub (o : IsOpen U) (m : MeasurableSet (tube U S δ)) (h : IntegrableOn f (tube U S δ)) :
    (∀ᵐ x ∂vol U, IntegrableOn (slice f x) (secV S δ x)) ∧ IntegrableOn (rows S δ f) U ∧
      (∫ p in tube U S δ, f p) = ∫ x in U, rows S δ f x := by
  let F := (tube U S δ).indicator f ∘ stack I K
  have k : Integrable F (volume.prod volume) :=
    (stack_mp I K).integrable_comp_of_integrable ((integrable_indicator_iff m).mpr h)
  have e (x : V I) : (fun y => F (x,y)) =
      ((xy x) ⁻¹' tube U S δ).indicator (slice f x) := by
    funext y
    rw [show F (x,y) = (tube U S δ).indicator f (xy x y) by simp [F,stack_eq]]
    exact (Set.indicator_comp_right (xy x)).symm
  have w : (fun x => ∫ y, F (x,y)) = U.indicator (rows S δ f) := by
    funext x
    rw [e,integral_indicator ((sec_path x).measurable m)]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx,sec_pre hx]; rfl
    have he : (xy x) ⁻¹' tube U S δ = ∅ := by ext; simp [tube_iff,hx]
    rw [indicator_of_notMem hx,he,setIntegral_empty]
  have l := k.integral_prod_left
  rw [w] at l
  refine ⟨?_,(integrable_indicator_iff o.measurableSet).mp l,?_⟩
  · filter_upwards [ae_restrict_of_ae k.prod_right_ae,ae_restrict_mem o.measurableSet] with x a hx
    rw [e, sec_pre hx] at a
    exact (integrable_indicator_iff (sec_meas m hx)).mp a
  · rw [← integral_indicator m,← (stack_mp I K).integral_comp',← integral_indicator o.measurableSet]
    change (∫ z, F z ∂volume.prod volume) = _
    rw [integral_prod _ k,w]
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : V I} {f : V (I ⊕ K) → E}

section
variable [DecidableEq I] [DecidableEq K]

lemma Dom.fm {X : Type} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure ν]
    (h : Dom μ ν) : IsFiniteMeasure μ := by
  obtain ⟨c,hc,e⟩ := h
  exact ⟨(e univ).trans_lt (by rw [Measure.smul_apply]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _))⟩
end

section
variable [DecidableEq K]

lemma vfin {I : Type} [Fintype I] {U : Set (V I)} (h : Bornology.IsBounded U) :
    IsFiniteMeasure (vol U) := isFiniteMeasure_restrict.mpr h.measure_lt_top.ne
end

section
variable [DecidableEq I] [DecidableEq K]

def av (S : V I → Set (V K)) (δ : ℝ) (f : V (I ⊕ K) → E) (x : V I) :=
  (vs (secV S δ x))⁻¹ • rows S δ f x

structure Slab (U : Set (V I)) (S : V I → Set (V K)) (A δ : ℝ) extends Fib U S A where
  o : IsOpen U
  b : Bornology.IsBounded U
  hd : 0 < δ
  h1 : δ ≤ 1
end

section
variable [DecidableEq K]

lemma base_int (h : Fib U S A) (o : IsOpen U) (q : V I → E) :
    (∫ x, q x ∂base U S) = ∫ x in U, gvol S x • q x := by
  obtain ⟨c,hc⟩ := h.glip
  have m : AEMeasurable (fun x => volume (S x)) (vol U) := by
    apply ((hc.continuousOn.aemeasurable (μ:=volume) o.measurableSet).ennreal_ofReal).congr
    filter_upwards [ae_restrict_mem o.measurableSet] with x hx
    exact ENNReal.ofReal_toReal (h.sfin hx).ne
  exact integral_withDensity_eq_integral_toReal_smul₀ m
    ((ae_restrict_mem o.measurableSet).mono (fun _ hx => h.sfin hx)) q
end

namespace Slab
variable (h : Slab U S A δ)
section
variable [DecidableEq I] [DecidableEq K]

lemma tg (h : Slab U S A δ) : IsOpen (tube U S δ) := (h.geom h.hd h.h1 h.o h.b).1
lemma tb (h : Slab U S A δ) : Bornology.IsBounded (tube U S δ) := (h.geom h.hd h.h1 h.o h.b).2
lemma fm (h : Slab U S A δ) : IsFiniteMeasure (thin U S δ) := by
  let := vfin h.tb
  exact (thin_w h.hd).ofVol.fm
end

section
variable [DecidableEq K]

lemma bm (h : Slab U S A δ) : IsFiniteMeasure (base U S) := by
  let := vfin h.b
  exact (h.wr h.o).ofVol.fm
end

lemma sec_vol (h : Slab U S A δ) (x : V I) :
    vs (secV S δ x) = δ^Fintype.card K * gvol S x := by
  open scoped Pointwise in
    change (volume (δ • S x)).toReal = _
  rw [Measure.addHaar_smul_of_nonneg volume h.hd.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg h.hd.le _)]
  simp [V,gvol,vs,Measure.real]
section
variable [DecidableEq K]

lemma sec_pos (h : Slab U S A δ) (hx : x ∈ U) : 0 < vs (secV S δ x) := by
  rw [h.sec_vol]
  exact mul_pos (pow_pos h.hd _) (h.gp hx)
end

lemma sec_bd (h : Slab U S A δ) (hx : x ∈ U) : Bornology.IsBounded (secV S δ x) :=
  (δ • ContinuousLinearMap.id ℝ (V K)).lipschitz.isBounded_image (h.sbd hx)
lemma toVol {Y : Type} [NormedAddCommGroup Y] {f : V (I ⊕ K) → Y} (h : Slab U S A δ) (hf : Integrable f (thin U S δ)) :
    IntegrableOn f (tube U S δ) := by
  have hd := h.hd
  exact (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
    ENNReal.ofReal_ne_top).mp hf
section
variable [DecidableEq I] [DecidableEq K]

lemma int (h : Slab U S A δ) (hf : Integrable f (thin U S δ)) :
    (∫ p, f p ∂thin U S δ) = ∫ x, av S δ f x ∂base U S := by
  rw [base_int h.toFib h.o,thin,integral_smul_measure,ENNReal.toReal_ofReal
    (inv_nonneg.mpr (pow_nonneg h.hd.le _)),vol,
    (fub h.o h.tg.measurableSet (h.toVol hf)).2.2,← integral_smul]
  apply setIntegral_congr_fun h.o.measurableSet
  intro x hx
  simp only [av,h.sec_vol,smul_smul]
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (h.gp hx).ne',one_mul]
end

end Slab
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : V I} {f : V (I ⊕ K) → E}
namespace Slab
variable (h : Slab U S A δ)

lemma av_const (h : Slab U S A δ) [CompleteSpace E] (hx : x ∈ U) (w : V I → E) :
    av S δ (w ∘ xx) x = w x := by
  simp only [av,rows,slice,Function.comp_apply,xy_x,setIntegral_const]
  exact inv_smul_smul₀ (h.sec_pos hx).ne' (w x)

section
variable [DecidableEq I]

lemma mp (h : Slab U S A δ) : MeasurePreserving xx (thin U S δ) (base U S) := by
  let := h.fm
  let := h.bm
  refine ⟨xc.measurable,Measure.ext fun D hD => ?_⟩
  rw [Measure.map_apply xc.measurable hD,← ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top _ _) (measure_ne_top _ _)]
  change (thin U S δ).real (xx ⁻¹' D) = (base U S).real D
  rw [← integral_indicator_one (xc.measurable hD),← integral_indicator_one hD]
  have k := h.int (f:=((xx : V (I ⊕ K) → V I) ⁻¹' D).indicator (1:V (I ⊕ K) → ℝ)) ((integrable_const (1:ℝ)).indicator (xc.measurable hD))
  rw [k]
  apply integral_congr_ae
  filter_upwards [(h.wr h.o).ofVol.ac.ae_le (ae_restrict_mem h.o.measurableSet)] with x hx
  have e : ((xx : V (I ⊕ K) → V I) ⁻¹' D).indicator (1:V (I ⊕ K) → ℝ) =
      (D.indicator (1:V I → ℝ)) ∘ xx := funext fun p => indicator_comp_right (s:=D) (g:=(1:V I → ℝ)) (x:=p) xx
  rw [e]
  exact h.av_const hx _

lemma lift {Y : Type} [NormedAddCommGroup Y] (h : Slab U S A δ) {q : V I → Y} (hq : ML (base U S) q) :
    ML (thin U S δ) (q ∘ xx) :=
  (show ML ((thin U S δ).map xx) q from h.mp.map_eq.symm ▸ hq).comp_of_map
    h.mp.measurable.aemeasurable

lemma nlift {E : Type} [NormedAddCommGroup E] (h : Slab U S A δ) {q : V I → E} (hq : ML (base U S) q) :
    N (thin U S δ) (q ∘ xx) = N (base U S) q := by
  apply (sq_eq_sq₀ (nn _ _) (nn _ _)).mp
  rw [nsq (h.lift hq),nsq hq]
  have m : AEStronglyMeasurable (fun x => ‖q x‖^2) ((thin U S δ).map xx) :=
    by rw [h.mp.map_eq]; exact hq.norm.integrable_sq.1
  have a := integral_map h.mp.measurable.aemeasurable m
  rw [h.mp.map_eq] at a
  exact a.symm

lemma ex_ml (h : Slab U S A δ) {q : V I → Z I} (hq : ML (base U S) q) :
    ML (thin U S δ) (ex q) := mc (pad (I:=I) K) (h.lift hq)
end

end Slab
end

/-! ## Averaging, duality and the transverse constraint -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : V I} {f : V (I ⊕ K) → E}

lemma av_eq {I : Type} (S : V I → Set (V K)) (δ : ℝ) (f : V (I ⊕ K) → E) (x : V I) :
    av S δ f x = ⨍ y in secV S δ x, slice f x y := (setAverage_eq _ _ _).symm

section
variable [DecidableEq I]

lemma avg_sq [CompleteSpace E] {T : Set (V K)} {u : V K → E}
    (bp : Bornology.IsBounded T) (p : 0 < vs T) (i : IntegrableOn u T)
    (j : IntegrableOn (fun y => ‖u y‖^2) T) :
    ‖⨍ y in T, u y‖^2 ≤ ⨍ y in T, ‖u y‖^2 := by
  have := vfin bp
  have : NeZero (vol T) := ⟨fun he => p.ne' (by
    have := Measure.restrict_eq_zero.mp he; simp [vs,Measure.real,this])⟩
  have c : ConvexOn ℝ univ (fun v : E => ‖v‖^2) :=
    (convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2
  exact c.map_average_le (by fun_prop) isClosed_univ (.of_forall fun _ => mem_univ _) i j
end

namespace Slab
section
variable [DecidableEq K]

lemma aeu (h : Slab U S A δ) : ∀ᵐ x ∂base U S, x ∈ U :=
  (h.wr h.o).ofVol.ac.ae_le (ae_restrict_mem h.o.measurableSet)
end

section
variable [DecidableEq I] [DecidableEq K]

lemma fibers (h : Slab U S A δ) (hf : Integrable f (thin U S δ)) :
    ∀ᵐ x ∂base U S, IntegrableOn (slice f x) (secV S δ x) :=
  (h.wr h.o).ofVol.ac.ae_le (fub h.o h.tg.measurableSet (h.toVol hf)).1

lemma av_int (h : Slab U S A δ) (hf : Integrable f (thin U S δ)) :
    Integrable (av S δ f) (base U S) := by
  have hi := (fub h.o h.tg.measurableSet (h.toVol hf)).2.1
  obtain ⟨c,hc⟩ := h.glip
  have a := h.pos
  have b := h.hd
  have l : 0 < δ^Fintype.card K * (2*(1/A))^Fintype.card K := by positivity
  have hm : AEMeasurable (fun x => (vs (secV S δ x))⁻¹) (vol U) := by
    simp_rw [h.sec_vol]
    exact (aemeasurable_const.mul (hc.continuousOn.aemeasurable h.o.measurableSet)).inv
  obtain ⟨d,hd,he⟩ := (h.wr h.o).ofVol
  apply Integrable.mono_measure _ he
  refine Integrable.smul_measure ?_ hd
  refine (hi.norm.const_mul (δ^Fintype.card K * (2*(1/A))^Fintype.card K)⁻¹).mono' (hm.aestronglyMeasurable.smul hi.1) ?_
  filter_upwards [ae_restrict_mem h.o.measurableSet] with x hx
  rw [av,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (h.sec_pos hx)),h.sec_vol]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ l
    (mul_le_mul_of_nonneg_left (h.glo hx) (by positivity))) (norm_nonneg _)

lemma av_le [CompleteSpace E] (h : Slab U S A δ) (hf : ML (thin U S δ) f) :
    ML (base U S) (av S δ f) ∧ N (base U S) (av S δ f) ≤ N (thin U S δ) f := by
  let := h.fm
  have i := hf.integrable (by norm_num)
  have j := hf.norm.integrable_sq
  have hj := h.av_int j
  have e : ∀ᵐ x ∂base U S, ‖av S δ f x‖^2 ≤ av S δ (fun p => ‖f p‖^2) x := by
    filter_upwards [h.aeu,h.fibers i,h.fibers j] with x hx a b
    rw [av_eq,av_eq]
    exact avg_sq (h.sec_bd hx) (h.sec_pos hx) a b
  have m : ML (base U S) (av S δ f) := by
    refine (memLp_two_iff_integrable_sq_norm (h.av_int i).1).mpr (hj.mono' ?_ ?_)
    · have t := (h.av_int i).1.norm
      simp_rw [sq]
      exact t.mul t
    · filter_upwards [e] with x hx
      simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖av S δ f x‖)] using hx
  refine ⟨m,le_of_sq_le_sq ?_ (nn _ _)⟩
  rw [nsq m,nsq hf,h.int j]
  exact integral_mono_ae m.norm.integrable_sq hj e
end

end Slab
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : V I} {f : V (I ⊕ K) → E}
namespace Slab
variable (h : Slab U S A δ)

lemma av_cl [CompleteSpace E] [CompleteSpace F] (T : V I → E →L[ℝ] F)
    (h : Slab U S A δ) (hf : Integrable f (thin U S δ)) :
    av S δ (fun z => T (xx z) (f z)) =ᵐ[base U S] fun x => T x (av S δ f x) := by
  filter_upwards [h.fibers hf] with x hx
  simp only [av,rows,slice,xy_x,map_smul]
  rw [ContinuousLinearMap.integral_comp_comm (T x) (show Integrable
    (fun y => f (xy x y)) (vol (secV S δ x)) from hx)]

lemma ex_pair [CompleteSpace E] (W : Bi F E) {q : V I → F} (h : Slab U S A δ)
    (hq : ML (base U S) q) (hf : ML (thin U S δ) f) :
    (∫ z, W (q (xx z)) (f z) ∂thin U S δ) = ∫ x, W (q x) (av S δ f x) ∂base U S := by
  let := h.fm
  exact (h.int (ni W (h.lift hq) hf)).trans
    (integral_congr_ae (h.av_cl (fun x => W (q x)) (hf.integrable (by norm_num))))

lemma st_av (h : Slab U S A δ) (L : E →L[ℝ] ℝ) :
    Stable (thin U S δ) (fun v => av S δ (L ∘ v) =ᵐ[base U S] 0) := by
  intro u hu t
  let q := av S δ (L ∘ u)
  have hq := (h.av_le (mc L hu)).1
  have e (v : V (I ⊕ K) → E) (hv : ML (thin U S δ) v) :
      test L (h.lift hq) (hv.toLp v) = ∫ x, q x * av S δ (L ∘ v) x ∂base U S := by
    rw [test_eq]
    refine Eq.trans ?_ (h.ex_pair (ContinuousLinearMap.mul ℝ ℝ) hq (mc L hv))
    exact integral_congr_ae (.of_forall fun x => mul_comm _ _)
  have eq := t (test L (h.lift hq)) (fun v hv ha => by
    rw [e]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ha] with x hx
    rw [hx];simp)
  rw [e] at eq
  have zz : (fun x => q x^2) =ᵐ[base U S] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hq.integrable_sq).mp
      (by simpa only [sq] using! eq)
  filter_upwards [zz] with x hx
  exact sq_eq_zero_iff.mp hx
end Slab
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : V I} {f : V (I ⊕ K) → E}

def Adm (U : Set (V I)) (S : V I → Set (V K)) (δ : ℝ) (v : PlateField (I ⊕ K)) :=
  ∀ᵐ x ∂vol U, ∀ j : K, rows S δ (fun z => v.rotation z (.inr j)) x = 0

def vc (I K : Type) [Fintype I] [Fintype K] (j : K) : J (I ⊕ K) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (.inr j)).comp ((ContinuousLinearMap.fst ℝ _ _).comp (val _))

lemma Slab.st_adm (h : Slab U S A δ) : Stable (thin U S δ)
    (fun v : Field (I ⊕ K) => Adm U S δ (fld v)) := by
  refine (Stable.all (fun j => h.st_av (vc I K j))).iff fun v _ => ?_
  unfold Adm
  rw [ae_all_iff]
  apply forall_congr'
  intro j
  constructor
  · intro e
    filter_upwards [(h.wr h.o).toVol.ac.ae_le e,ae_restrict_mem h.o.measurableSet] with x hx hx'
    exact (smul_eq_zero.mp hx).resolve_left (inv_ne_zero (h.sec_pos hx').ne')
  · intro e
    filter_upwards [(h.wr h.o).ofVol.ac.ae_le e] with x hx
    exact congrArg ((vs (secV S δ x))⁻¹ • ·) hx |>.trans (smul_zero _)
end

/-! ## Reduction of the two comparison errors -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A C δ : ℝ}

variable {a b s t : ℝ} {f : V I → Z I} {u : Field I} {v : Field (I ⊕ K)}

def mid (S : V I → Set (V K)) (δ : ℝ) (v : Field (I ⊕ K)) :=
  av S δ (cut I K ∘ v)
def Approx (U : Set (V I)) (S : V I → Set (V K)) (δ C : ℝ) :=
  ∀ v, H (tube U S δ) v → Adm U S δ (fld v) → ∃ z : Field I,
    H U z ∧ val I ∘ mid S δ v =ᵐ[base U S] val I ∘ z ∧
      N (base U S) (mid S δ v - z) ≤ C*δ*N (thin U S δ) (str (I ⊕ K) ∘ v)

lemma Slab.reduceB (h : Slab U S A δ) (hn : 0 < a + Fintype.card K*b)
    (hu : ML (base U S) u) (hv : ML (thin U S δ) v) :
    mixed (thin U S δ) a b s t u v = B (base U S) a (red a b (Fintype.card K)) s t u
      (mid S δ v) := by
  let := h.fm
  let G := el I a (red a b (Fintype.card K)) s t
  have m := mc (cut I K) hv
  refine Eq.trans ?_ ((h.ex_pair G (mc (str I) hu) (mc (str I) m)).trans ?_)
  · exact integral_congr_ae (.of_forall fun x =>
      relax_cut (str I (u (xx x))) (str (I ⊕ K) (v x)) a b s t hn)
  · apply integral_congr_ae
    filter_upwards [h.av_cl (fun _ => str I) (m.integrable (by norm_num))] with x hx
    exact congrArg (G (str I (u x))) hx

lemma Slab.reduceR (h : Slab U S A δ) (hf : ML (base U S) f) (hv : ML (thin U S δ) v)
    {z : Field I} (e : val I ∘ mid S δ v =ᵐ[base U S] val I ∘ z) :
    R (thin U S δ) t (ex f) v = R (base U S) t f z := by
  let := h.fm
  have m := mc (cut I K) hv
  refine Eq.trans ?_ ((h.ex_pair (wt I t) hf (mc (val I) m)).trans ?_)
  · exact integral_congr_ae (.of_forall fun x => work_cut (f (xx x)) (v x) t)
  · apply integral_congr_ae
    filter_upwards [h.av_cl (fun _ => val I) (m.integrable (by norm_num)),e] with x hx he
    exact congrArg (wt I t (f x)) (hx.trans he)
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A C δ : ℝ}

variable {a b s t : ℝ} {f : V I → Z I} {u : Field I} {v : Field (I ⊕ K)}

lemma bdB {μ : Measure (V I)} {y z : Field I} (hu : ML μ u)
    (hy : ML μ y) (hz : ML μ z) :
    |B μ a b s t u y - B μ a b s t u z| ≤
      ‖el I a b s t‖ * N μ (str I ∘ u) * (‖str I‖ * N μ (y-z)) := by
  have e := npair (el I a b s t) (mc (str I) hu) (mc (str I) (hy.sub hz))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (nc (str I) (hy.sub hz))
    (mul_nonneg (norm_nonneg (el I a b s t)) (nn _ _)))
  simp only [Function.comp_apply,Pi.sub_apply,map_sub] at e
  erw [integral_sub (ni _ (mc _ hu) (mc _ hy)) (ni _ (mc _ hu) (mc _ hz))] at e
  exact e

section
variable [DecidableEq I]

abbrev BaseSol (U : Set (V I)) (S : V I → Set (V K)) (a b s t : ℝ) :=
  Sol U (base U S) a (red a b (Fintype.card K)) s t (fun _ => True)

lemma residual (hn : 0 < a + Fintype.card K*b)
    (g : Good I a (red a b (Fintype.card K)) s t) (hc : 0 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {U : Set (V I)} {S : V I → Set (V K)} {δ A f u}, Slab U S A δ →
      Approx U S δ C → ML (base U S) f → BaseSol U S a b s t f u →
      Resid (tube U S δ) (thin U S δ) (Adm U S δ) a b s t u f
        (M*δ*N (base U S) f) := by
  obtain ⟨D,hd,d⟩ := g.priori
  let G := el I a (red a b (Fintype.card K)) s t
  refine ⟨‖G‖*D*‖str I‖*C,by positivity,?_⟩
  intro U S δ A f u h p m sol v hv pv
  obtain ⟨z,hz,e,zv⟩ := p v hv pv
  have w := h.wr h.o
  have mv := (thin_w h.hd).ofVol.ml (hm hv)
  have mu := w.ofVol.ml (hm sol.1)
  rw [h.reduceB hn mu mv,h.reduceR m mv e,← sol.2.2 _ hz trivial]
  have mx := (h.av_le (mc (cut I K) mv)).1
  refine (bdB mu mx (w.ofVol.ml (hm hz))).trans ?_
  calc
    _ ≤ ‖G‖ * (D*N (base U S) f) * (‖str I‖ * (C*δ*N (thin U S δ) (str (I ⊕ K) ∘ v))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (d w m sol) (norm_nonneg G))
        (mul_le_mul_of_nonneg_left zv (norm_nonneg (str I)))
        (mul_nonneg (norm_nonneg (str I)) (nn _ _))
        (mul_nonneg (norm_nonneg G) (mul_nonneg hd (nn _ _)))
    _ = _ := by ring
end
end

/-! ## Uniform convergence criterion -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A C δ : ℝ}

variable {a b s t : ℝ} {f : V I → Z I} {u : Field I} {v : Field (I ⊕ K)}

def SolBound (U : Set (V I)) (S : V I → Set (V K)) (a b s t : ℝ) :=
  ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
    ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ f, ML (base U S) f →
      ∃ u v, BaseSol U S a b s t f u ∧
        Sol (tube U S δ) (thin U S δ) a b s t (Adm U S δ) (ex f) v ∧
        pairL2Norm (thin U S δ) (val (I ⊕ K) ∘ v - ex (val I ∘ u))
          ≤ C * Real.sqrt δ * pairL2Norm (base U S) f

lemma sq_rate {r L T D F G : ℝ} (hr : 0 < r) (hl : 0 ≤ L) (ht : 0 ≤ T)
    (hf : 0 ≤ F) (e : F ≤ D*G) (h : 0 < δ) (h' : δ ≤ 1) :
    r * (L*Real.sqrt δ*F + T*δ*F) ≤ (r*(L+T+1)*D)*Real.sqrt δ*G := by
  have hq : δ ≤ Real.sqrt δ := Real.le_sqrt_of_sq_le (by nlinarith)
  calc
    _ ≤ r * ((L+T+1)*Real.sqrt δ*F) := by
      apply mul_le_mul_of_nonneg_left _ hr.le
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq ht) hf,
        mul_nonneg (Real.sqrt_nonneg δ) hf]
    _ = r * (L+T+1)*Real.sqrt δ*F := by ring
    _ ≤ r * (L+T+1)*Real.sqrt δ*(D*G) := mul_le_mul_of_nonneg_left e (by positivity)
    _ = _ := by ring

def TestEst (U : Set (V I)) (S : V I → Set (V K)) :=
  ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ δ, 0 < δ → δ ≤ 1 → δ ≤ r →
    Korn (tube U S δ) ∧ Approx U S δ C

def TrialEst (U : Set (V I)) (S : V I → Set (V K)) (a b s t : ℝ) :=
  ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ δ, 0 < δ → δ ≤ 1 → δ ≤ r →
    ∀ f u, ML (base U S) f → BaseSol U S a b s t f u →
    Trial (tube U S δ) (thin U S δ) (Adm U S δ) a b u (C*Real.sqrt δ*N (base U S) f)
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A C δ : ℝ}

variable {a b s t : ℝ} {f : V I → Z I} {u : Field I} {v : Field (I ⊕ K)}

lemma converge (g : Good (I ⊕ K) a b s t) (hn : 0 < a + Fintype.card K*b)
    (g₀ : Good I a (red a b (Fintype.card K)) s t)
    (o : IsOpen U) (bd : Bornology.IsBounded U) (h : Fib U S A)
    (k : Korn U) (y : TestEst U S) (x : TrialEst U S a b s t) : SolBound U S a b s t := by
  obtain ⟨C,r,hc,hr,test⟩ := y
  obtain ⟨L,r',hl,hr',trial⟩ := x
  obtain ⟨T,ht,res⟩ := residual hn g₀ hc
  obtain ⟨D,hd,d⟩ := pair_bounds I
  obtain ⟨R,hR,p⟩ := compare g
  refine ⟨R*(L+T+1)*D,min 1 (min r r'),by positivity,by positivity,min_le_left _ _,?_⟩
  intro δ hp he f hf
  obtain ⟨le,er,er'⟩ := (and_congr_right (fun _ => le_min_iff)).mp (le_min_iff.mp he)
  have a1 : Slab U S A δ := ⟨h,o,bd,hp,le⟩
  obtain ⟨kt,z⟩ := test δ hp le er
  have st : Stable (base U S) (fun v : Field I => (fun _ : PlateField I => True) (fld v)) :=
    fun _ _ _ => trivial
  obtain ⟨u,hu⟩ := exists_sol (P:=fun _ => True) (h.wr o) k st g₀ hf
  have w := thin_w (K:=K) (S:=S) (U:=U) hp
  obtain ⟨v,hv⟩ := exists_sol (P:=Adm U S δ) w kt a1.st_adm g (a1.ex_ml hf)
  have nf := nn (base U S) f
  have trl := trial δ hp le er' f u hf hu
  have rs := res a1 z hf hu
  refine ⟨u,v,hu,hv,?_⟩
  have hi := p (P:=Adm U S δ) (r:=L*Real.sqrt δ*N (base U S) f) (r':=T*δ*N (base U S) f) w a1.st_adm (by positivity) (by positivity) trl rs hv
  exact hi.trans (sq_rate hR hl ht nf (d _ _ hf).1 hp le)
end

/-! ## Scalar estimates in L² -/

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

section
variable {X : Type} [MeasurableSpace X] {μ ν : Measure X} {f g : X → ℝ}

lemma n2_eq (hf : ML μ f) : N μ f ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← nm hf,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [Real.inner_apply,hx,sq]

lemma n2_ip (hf : ML μ f) (hg : ML μ g) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [Real.inner_apply,hx,hy]

lemma n2_mul (hf : ML μ f) (hg : ML μ g) :
    |∫ x, f x * g x ∂μ| ≤ N μ f * N μ g := by
  rw [← n2_ip hf hg, ← nm hf, ← nm hg]
  exact abs_real_inner_le_norm _ _

lemma n2_le (hf : ML μ f) (hg : ML μ g) (h : ∀ᵐ x ∂μ, |f x| ≤ |g x|) :
    N μ f ≤ N μ g := by
  unfold N
  rw [← toReal_eLpNorm hf.1,← toReal_eLpNorm hg.1]
  exact ENNReal.toReal_mono hg.2.ne (eLpNorm_mono_ae (by simpa only [Real.norm_eq_abs] using h))

lemma n2_bound (hf : ML μ f) {C : ℝ}
    (h : ∀ g, ML μ g → |∫ x, f x * g x ∂μ| ≤ C * N μ g) (hc : 0 ≤ C) :
    N μ f ≤ C := by
  have e := h f hf
  simp only [← sq,← n2_eq hf,abs_of_nonneg (sq_nonneg (N μ f))] at e
  nlinarith [nn μ f]
end
end

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} {C : ℝ}

structure Bdd (μ : Measure X) (f : X → ℝ) (C : ℝ) : Prop where
  nn : 0 ≤ C
  m : AEStronglyMeasurable f μ
  b : ∀ᵐ x ∂μ, |f x| ≤ C

lemma Bdd.mul (h : Bdd μ f C) (hg : ML μ g) : ML μ (f*g) := by
  apply ((hg.norm).const_mul C).mono' (h.m.mul hg.1)
  filter_upwards [h.b] with x hx
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (f x)]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

lemma Bdd.of_le {D : ℝ} (h : Bdd μ f C) (he : C ≤ D) : Bdd μ f D :=
  ⟨h.nn.trans he,h.m,h.b.mono (fun _ hx => hx.trans he)⟩

lemma Bdd.est (h : Bdd μ f C) (hg : ML μ g) : N μ (f*g) ≤ C*N μ g := by
  have le : N μ (f*g) ≤ N μ (C • g) := by
    refine n2_le (h.mul hg) (hg.const_smul C) ?_
    filter_upwards [h.b] with x hx
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg h.nn]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  unfold N at *
  simpa [lpNorm_const_smul,Real.norm_eq_abs,abs_of_nonneg h.nn] using le

lemma n2_add (hf : ML μ f) (g : X → ℝ) :
    N μ (f+g) ≤ N μ f + N μ g :=
  lpNorm_add_le hf (by norm_num)

lemma n2_sum {I : Type} [Fintype I] {a : I → X → ℝ} (hf : ∀ i, ML μ (a i)) :
    N μ (fun x => ∑ i, a i x) ≤ ∑ i, N μ (a i) := by
  rw [show (fun x => ∑ i, a i x) = ∑ i, a i by ext x; rw [Finset.sum_apply]]
  exact lpNorm_sum_le (fun i _ => hf i) (by norm_num)

lemma finite_bound {I : Type} [Fintype I] (a : I → ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ i, a i ≤ C := by
  refine ⟨∑ i, |a i|,by positivity,fun i => (le_abs_self _).trans ?_⟩
  exact Finset.single_le_sum (f:=fun i => |a i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)

lemma bdd_family {I : Type} [Fintype I] {a : I → X → ℝ}
    (h : ∀ i, ∃ C, Bdd μ (a i) C) : ∃ C, 0 ≤ C ∧ ∀ i, Bdd μ (a i) C := by
  choose c hc using h
  obtain ⟨C,hC,he⟩ := finite_bound c
  exact ⟨C,hC,fun i => (hc i).of_le (he i)⟩
end
end

/-! ## Translation and convolution -/

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

section
variable [DecidableEq I]

abbrev Sc (I : Type) := V I → ℝ
end

lemma n2_translate {f : Sc I} (hf : ML volume f) :
    Tendsto (fun z => N volume (fun x => f (x-z) - f x)) (𝓝 0) (𝓝 0) := by
  let s := ContinuousMap.curry (⟨fun p : V I × V I => p.2-p.1,by fun_prop⟩ :
    C(V I × V I,V I))
  have h (z : V I) : MeasurePreserving (s z) volume volume :=
    measurePreserving_sub_right volume z
  let a := hf.toLp f
  let b := fun z => Lp.compMeasurePreserving (s z) (h z) a
  have cb : Continuous b := (continuous_const (y:=a)).compMeasurePreservingLp
    s.continuous h (by norm_num)
  have e (z : V I) : ⇑(b z) =ᵐ[volume] fun x => f (x-z) :=
    (Lp.coeFn_compMeasurePreserving _ _).trans ((h z).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  have e0 : b 0 = a := by
    apply Lp.ext
    exact (e 0).trans (by simpa using hf.coeFn_toLp.symm)
  have he (z : V I) : N volume (fun x => f (x-z)-f x) = ‖b z - a‖ := by
    have hz : ML volume (fun x => f (x-z)-f x) :=
      (hf.comp_measurePreserving (h z)).sub hf
    rw [← nm hz]
    rfl
  simp_rw [he]
  simpa only [Pi.sub_apply,e0,sub_self,norm_zero] using (cb.sub (continuous_const (y:=a))).norm.tendsto 0

section
variable [DecidableEq I]

def smoothBy (f κ : Sc I) := MeasureTheory.convolution f κ
  (ContinuousLinearMap.lsmul ℝ ℝ) volume
end

lemma smoothBy_eq (f κ : Sc I) (x : V I) :
    smoothBy f κ x = ∫ z, f (x-z) * κ z := by
  rw [smoothBy, MeasureTheory.convolution_eq_swap]
  rfl

lemma smoothBy_int {f g κ : Sc I} (hf : Integrable f) (hg : Integrable g)
    (hc : Continuous κ) (hs : HasCompactSupport κ) :
    Integrable (Function.uncurry fun x z => f (x-z) * κ z * g x) (volume.prod volume) := by
  obtain ⟨c,hc'⟩ := hs.exists_bound_of_continuous hc
  have hi := hf.comp_neg
  have h := (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable (hg.mul_prod hi)
  have hg' := h.bdd_mul (show AEStronglyMeasurable (fun p : V I × V I => κ p.2) _
    from (hc.comp continuous_snd).aestronglyMeasurable) (ae_of_all _ (fun p => hc' p.2))
  refine hg'.congr (ae_of_all _ fun p => ?_)
  change κ p.2 * (g p.1 * f (-(p.2-p.1))) = f (p.1-p.2) * κ p.2 * g p.1
  rw [neg_sub]
  ring
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

section
variable [DecidableEq I]

structure Kernel (κ : Sc I) : Prop where
  sm : ContDiff ℝ ∞ κ
  cs : HasCompactSupport κ
  nn : ∀ z, 0 ≤ κ z
  mass : ∫ z, κ z = 1
end

lemma Kernel.int {κ : Sc I} (k : Kernel κ) : Integrable κ :=
  k.sm.continuous.integrable_of_hasCompactSupport k.cs

lemma Kernel.smooth {κ f : Sc I} (k : Kernel κ) (hf : Integrable f) :
    ContDiff ℝ ∞ (smoothBy f κ) :=
  k.cs.contDiff_convolution_right _ hf.locallyIntegrable k.sm

lemma smoothBy_pair {f g κ : Sc I} (k : Kernel κ)
    (hf : ML volume f) (hg : ML volume g) (fi : Integrable f) (gi : Integrable g) :
    (∫ x, (smoothBy f κ x-f x)*g x) =
    ∫ z, (∫ x, (f (x-z)-f x)*g x) * κ z := by
  have hi := (smoothBy_int fi gi k.sm.continuous k.cs).sub
    ((hf.integrable_mul hg).mul_prod k.int)
  let h := fun x z => f (x-z)*κ z*g x - f x*g x*κ z
  have hu : Integrable (Function.uncurry h) (volume.prod volume) := hi
  refine Eq.trans ?_ ((integral_integral_swap hu).trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    have hix : Integrable (fun z => f (x-z)*κ z) :=
      (hf.comp_measurePreserving (volume.measurePreserving_sub_left x)).integrable_mul
        (k.sm.continuous.memLp_of_hasCompactSupport k.cs : ML volume κ)
    unfold h
    rw [integral_sub (hix.mul_const _) (k.int.const_mul _),integral_mul_const,
      integral_const_mul,k.mass,smoothBy_eq]
    ring
  · apply integral_congr_ae
    filter_upwards with z
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    unfold h
    ring

lemma smoothBy_small {f g κ : Sc I} (k : Kernel κ)
    (hf : ML volume f) (hg : ML volume g) (fi : Integrable f) (gi : Integrable g)
    {δ : ℝ} (hs : ∀ z ∈ tsupport κ, N volume (fun x => f (x-z)-f x) ≤ δ) :
    |∫ x, (smoothBy f κ x-f x)*g x| ≤ δ * N volume g := by
  rw [smoothBy_pair k hf hg fi gi,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (k.int.const_mul (δ * N volume g)) ?_).trans_eq
    (by rw [integral_const_mul,k.mass,mul_one])
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (k.nn z)]
  by_cases hx : z ∈ tsupport κ
  · refine mul_le_mul_of_nonneg_right ((n2_mul
      (show ML volume (fun x => f (x-z)-f x) from
        (hf.comp_measurePreserving (measurePreserving_sub_right volume z)).sub hf) hg).trans ?_)
      (k.nn z)
    exact mul_le_mul_of_nonneg_right (hs z hx) (nn _ _)
  · simp only [image_eq_zero_of_notMem_tsupport hx,mul_zero,le_refl]
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

section
variable [DecidableEq I]

structure Domain (Ω : Set (V I)) : Prop where
  op : IsOpen Ω
  bd : Bornology.IsBounded Ω
end

lemma Domain.ms (h : Domain Ω) : MeasurableSet Ω := h.op.measurableSet
lemma Domain.fin (h : Domain Ω) : IsFiniteMeasure (vol Ω) :=
  isFiniteMeasure_restrict.mpr h.bd.measure_lt_top.ne
lemma Domain.ae (h : Domain Ω) : ∀ᵐ x ∂vol Ω, x ∈ Ω := ae_restrict_mem h.ms
lemma Domain.cm (h : Domain Ω) {f : Sc I} (hf : Continuous f) : ML (vol Ω) f := by
  let := h.fin
  obtain ⟨c,hc⟩ := h.bd.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable c (h.ae.mono fun x hx => hc x (subset_closure hx))

lemma Domain.zm (h : Domain Ω) {f : Sc I} (hf : ML (vol Ω) f) :
    ML volume (Ω.indicator f) := (memLp_indicator_iff_restrict h.ms).2 hf

lemma Domain.zi (h : Domain Ω) {f : Sc I} (hf : ML (vol Ω) f) :
    Integrable (Ω.indicator f) := by
  let := h.fin
  exact (integrable_indicator_iff h.ms).2 (hf.integrable (by norm_num))

lemma Domain.zn (h : Domain Ω) {f : Sc I} (hf : ML (vol Ω) f) :
    N volume (Ω.indicator f) = N (vol Ω) f := by
  unfold N
  rw [← toReal_eLpNorm (h.zm hf).1,eLpNorm_indicator_eq_eLpNorm_restrict h.ms,
    toReal_eLpNorm hf.1]

section
variable [DecidableEq I]

def moll (Ω : Set (V I)) (κ f : Sc I) := smoothBy (Ω.indicator f) κ
end

lemma moll_small (h : Domain Ω) {f : Sc I} (hf : ML (vol Ω) f) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ κ : Sc I, Kernel κ → tsupport κ ⊆ Metric.ball 0 r →
      N (vol Ω) (moll Ω κ f - f) ≤ δ := by
  obtain ⟨ε,he,hb⟩ := Metric.eventually_nhds_iff.mp ((n2_translate (h.zm hf)).eventually
    (gt_mem_nhds hd))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds he)] with r hr
  intro κ hk hs
  have H := hk.smooth (h.zi hf)
  refine n2_bound ((h.cm H.continuous).sub hf) ?_ hd.le
  intro g hg
  have E := smoothBy_small hk (h.zm hf) (h.zm hg) (h.zi hf) (h.zi hg)
    (δ:=δ) (fun z hz => le_of_lt (hb (lt_trans (hs hz) hr)))
  rw [h.zn hg] at E
  refine le_trans (le_of_eq (congrArg abs ?_)) E
  rw [← integral_indicator h.ms]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ω <;> simp [hx]
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

lemma moll_exp (h : Domain Ω) (f κ : Sc I) (x : V I) :
    moll Ω κ f x = ∫ y in Ω, f y * κ (x-y) := by
  rw [← integral_indicator h.ms]
  unfold moll smoothBy
  rw [MeasureTheory.convolution_lsmul]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ Ω <;> simp [hy]

section
variable [DecidableEq I]

lemma moll_diff (h : Domain Ω) {f κ : Sc I} (hf : ML (vol Ω) f) (k : Kernel κ)
    (i : I) (x : V I) :
    pd i (moll Ω κ f) x = moll Ω (pd i κ) f x := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hi := (h.zi hf).locallyIntegrable
  have he := (k.cs.hasFDerivAt_convolution_right L hi (k.sm.of_le (by simp)) x).fderiv
  unfold pd moll smoothBy
  rw [he]
  exact MeasureTheory.convolution_precompR_apply L hi (k.cs.fderiv ℝ)
    (k.sm.continuous_fderiv (by simp)) x _

lemma moll_weak (h : Domain Ω) {f w κ : Sc I} (hf : ML (vol Ω) f) (k : Kernel κ)
    (i : I) (hw : ∀ φ : Sc I, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in Ω, f x * pd i φ x) = -(∫ x in Ω, w x * φ x)) (x : V I)
    (hs : ∀ z ∈ tsupport κ, x-z ∈ Ω) :
    pd i (moll Ω κ f) x = moll Ω κ w x := by
  let φ := fun y => κ (x-y)
  have hh : HasCompactSupport φ := k.cs.comp_homeomorph (Homeomorph.subLeft x)
  have hs' : tsupport φ ⊆ Ω := by
    intro y hy
    have hxy : x-y ∈ tsupport κ := tsupport_comp_subset_preimage κ
      (show Continuous (fun y => x-y) by fun_prop) hy
    simpa using hs (x-y) hxy
  have hφ : ContDiff ℝ ∞ φ := k.sm.comp (contDiff_const.sub contDiff_id)
  have e := hw φ (hφ.of_le (by simp)) hh hs'
  have he (y : V I) : pd i φ y = -pd i κ (x-y) := by
    have hv := ((k.sm.differentiable (by simp)) (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)
    unfold pd φ
    simp [show fderiv ℝ (fun y => κ (x-y)) y = _ from hv.fderiv]
  simp_rw [he,mul_neg,integral_neg] at e
  rw [moll_diff h hf k,moll_exp h,moll_exp h]
  exact neg_injective e
end
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

lemma Domain.cb (h : Domain Ω) {f : Sc I} (hf : Continuous f) : ∃ C, Bdd (vol Ω) f C := by
  obtain ⟨c,hc⟩ := h.bd.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨|c|,abs_nonneg _,hf.aestronglyMeasurable,h.ae.mono fun x hx =>
    by simpa [Real.norm_eq_abs] using (hc x (subset_closure hx)).trans (le_abs_self c)⟩

lemma Domain.cm_mul (h : Domain Ω) {f g : Sc I} (hf : Continuous f) (hg : ML (vol Ω) g) :
    ML (vol Ω) (f*g) := (h.cb hf).choose_spec.mul hg

section
variable [DecidableEq I]

lemma pd_cont {f : Sc I} {n : ℕ∞ω} (hf : ContDiff ℝ n f) (hn : n ≠ 0) (i : I) :
    Continuous (pd i f) :=
  (hf.continuous_fderiv hn).clm_apply continuous_const

lemma pd_add {f g : Sc I} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : I) :
    pd i (f+g) = pd i f + pd i g := by
  ext x
  simp [pd,pd,fderiv_add (hf x) (hg x)]
end

end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

lemma bump {U : Set (V I)} {x} (hu : U ∈ 𝓝 x) :
    ∃ κ : Sc I, Kernel κ ∧ tsupport κ ⊆ U := by
  obtain ⟨f,h,hc,c,hf,hx⟩ := exists_contDiff_tsupport_subset (n:=⊤) hu
  have n : 0 ≤ f := fun x => (hf (mem_range_self x)).1
  have hp := integral_pos_of_integrable_nonneg_nonzero (μ:=volume) c.continuous
    (c.continuous.integrable_of_hasCompactSupport hc) n (hx.trans_ne one_ne_zero)
  let k := (∫ x, f x)⁻¹
  have e : Function.support (fun x => k*f x) ⊆ Function.support f := by
    intro x hx E
    exact hx (by simp [E])
  exact ⟨_,⟨contDiff_const.mul c,hc.mono e,fun x => mul_nonneg (inv_nonneg.mpr hp.le) (n x),
    by rw [integral_const_mul]; exact inv_mul_cancel₀ hp.ne'⟩,(closure_mono e).trans h⟩

lemma lmull (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (f*g) :=
  (show ContDiff ℝ 1 (fun x : ℝ × ℝ => x.1*x.2) by fun_prop).locallyLipschitz.comp
    (hf.prodMk hg)

lemma glip (hf : LocallyLipschitz f) (hc : HasCompactSupport f) :
    ∃ K, LipschitzWith K f := by
  obtain ⟨c,h⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((show IsCompact (tsupport f) from hc).cthickening (r:=1))
  obtain ⟨d,b⟩ := hc.exists_bound_of_continuous hf.continuous
  refine ⟨c+(2*|d|).toNNReal,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [NNReal.coe_add,Real.coe_toNNReal _ (by positivity)]
  rcases le_total (dist x y) 1 with hxy|hxy
  · suffices hh : dist (f x) (f y) ≤ c * dist x y from
      hh.trans (mul_le_mul_of_nonneg_right (by simp) dist_nonneg)
    by_cases hx : x ∈ tsupport f
    · exact h.dist_le_mul x (mem_cthickening_of_dist_le x x _ _ hx (by simp))
        y (mem_cthickening_of_dist_le y x _ _ hx (by rwa [dist_comm]))
    by_cases hy : y ∈ tsupport f
    · exact h.dist_le_mul x (mem_cthickening_of_dist_le x y _ _ hy hxy)
        y (mem_cthickening_of_dist_le y y _ _ hy (by simp))
    rw [image_eq_zero_of_notMem_tsupport hx,image_eq_zero_of_notMem_tsupport hy,dist_self]
    positivity
  exact (dist_le_norm_add_norm _ _).trans ((show ‖f x‖+‖f y‖ ≤ (c:ℝ)+2*|d| by
    linarith [b x,b y,c.coe_nonneg,le_abs_self d]).trans (le_mul_of_one_le_right (by positivity) hxy))
end

/-! ## Almost everywhere calculus and weak integration by parts -/

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

section
variable [DecidableEq I]

lemma pd_supp {I : Type} [DecidableEq I] (f : Sc I) (i : I) : tsupport (pd i f) ⊆ tsupport f :=
  Subset.trans (b:=tsupport (fderiv ℝ f)) (closure_mono (by
    intro x h e
    exact h (by simp [pd,e]))) (tsupport_fderiv_subset ℝ)

lemma lpd {K} (h : LipschitzWith K f) (i : I) (x : V I) :
    |pd i f x| ≤ K := by
  rw [← Real.norm_eq_abs]
  refine ((fderiv ℝ f x).le_opNorm (Pi.single i 1)).trans ?_
  rw [Pi.norm_single,norm_one,mul_one]
  exact norm_fderiv_le_of_lipschitz ℝ h

lemma mbpd (f : Sc I) (i : I) : Measurable (pd i f) :=
  ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1:ℝ) : V I)).continuous.measurable).comp
    (measurable_fderiv ℝ f)

lemma lbd {K} (h : LipschitzWith K f) (i : I) : Bdd (vol Ω) (pd i f) K :=
  ⟨K.coe_nonneg,(mbpd _ _).aestronglyMeasurable,.of_forall (lpd h i)⟩
end

lemma Domain.ext (m : Domain Ω) {K} (h : LipschitzOnWith K f Ω) :
    ∃ u : Sc I, LipschitzWith K u ∧ ∀ x ∈ Ω, f =ᶠ[𝓝 x] u := by
  obtain ⟨u,l,e⟩ := h.extend_real
  exact ⟨u,l,fun _ hx => Filter.Eventually.mono (m.op.eventually_mem hx) fun _ hy => e hy⟩

lemma Domain.loc (m : Domain Ω) (h : LocallyLipschitz f) : OnLip Ω f := by
  obtain ⟨K,k⟩ := h.locallyLipschitzOn.exists_lipschitzOnWith_of_compact m.bd.isCompact_closure
  exact ⟨K,k.mono subset_closure⟩

lemma Domain.df (m : Domain Ω) (h : OnLip Ω f) :
    ∀ᵐ x ∂vol Ω, DifferentiableAt ℝ f x := by
  obtain ⟨u,l,e⟩ := m.ext h.choose_spec
  filter_upwards [m.ae,ae_restrict_of_ae l.ae_differentiableAt] with x hx k
  exact k.congr_of_eventuallyEq (e x hx)

section
variable [DecidableEq I]

lemma Domain.dm (m : Domain Ω) (h : OnLip Ω f) (i : I) : ML (vol Ω) (pd i f) := by
  let := m.fin
  obtain ⟨u,l,e⟩ := m.ext h.choose_spec
  refine MemLp.of_bound (mbpd _ _).aestronglyMeasurable h.choose ?_
  filter_upwards [m.ae] with x hx
  rw [Real.norm_eq_abs,pd,(e x hx).fderiv_eq]
  exact lpd l _ _
end
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

section
variable [DecidableEq I]

lemma ibpg {K L} (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    (hc : HasCompactSupport g) (i : I) :
    (∫ x, f x * pd i g x) = -(∫ x, pd i f x * g x) := by
  have a := hf.integral_lineDeriv_mul_eq (μ:=volume) hg hc (Pi.single i 1)
  simp only [lineDeriv_neg,neg_mul,integral_neg] at a
  have b : (∫ x, pd i f x * g x) = ∫ x, lineDeriv ℝ f x (Pi.single i 1) * g x :=
    integral_congr_ae (hf.ae_differentiableAt.mono fun _ hx =>
      by dsimp only;rw [hx.lineDeriv_eq_fderiv];rfl)
  rw [b,a,neg_neg]
  exact integral_congr_ae (hg.ae_differentiableAt.mono fun _ hx =>
    by dsimp only;rw [hx.lineDeriv_eq_fderiv,mul_comm];rfl)

lemma ibpl (m : Domain Ω) (hf : OnLip Ω f) (hg : LocallyLipschitz g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ Ω) (i : I) :
    (∫ x in Ω, f x * pd i g x) = -(∫ x in Ω, pd i f x * g x) := by
  obtain ⟨_,l⟩ := glip hg hc
  obtain ⟨u,k,e⟩ := m.ext hf.choose_spec
  have a := ibpg k l hc i
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ω) (f:=fun x => u x * pd i g x)
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs (pd_supp g i h))),mul_zero]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ω) (f:=fun x => pd i u x * g x)
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),mul_zero])] at a
  refine Eq.trans (setIntegral_congr_fun m.ms fun x hx => ?_) (a.trans (congrArg Neg.neg
    (setIntegral_congr_fun m.ms fun x hx => ?_)))
  · rw [(e x hx).eq_of_nhds]
  · rw [pd,pd,(e x hx).fderiv_eq]
end

lemma Domain.i (m : Domain Ω) (h : OnLip Ω f) : ML (vol Ω) f := by
  obtain ⟨u,l,e⟩ := m.ext h.choose_spec
  exact (m.cm l.continuous).ae_eq (m.ae.mono fun x hx => (e x hx).eq_of_nhds.symm)
end

/-! ## Smooth interior approximations -/

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
variable {F G : ℕ → X → ℝ} {f g : X → ℝ}

structure Cvg (μ : Measure X) (F : ℕ → X → ℝ) (f : X → ℝ) : Prop where
  m : ML μ f
  seq : ∀ n, ML μ (F n)
  lim : Tendsto (fun n => N μ (F n-f)) atTop (𝓝 0)

lemma Cvg.tends (h : Cvg μ F f) : Tendsto (fun n => (h.seq n).toLp (F n)) atTop
    (𝓝 (h.m.toLp f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [← MemLp.toLp_sub,nm] using h.lim

lemma Cvg.ofLp (u : ∀ n, ML μ (F n)) (v : ML μ f)
    (h : Tendsto (fun n => (u n).toLp (F n)) atTop (𝓝 (v.toLp f))) : Cvg μ F f := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h
  exact ⟨v,u,by simpa only [← MemLp.toLp_sub,nm] using h⟩

lemma Cvg.pair (h : Cvg μ F f) (j : Cvg μ G g) :
    Tendsto (fun n => ∫ x, F n x * G n x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  simpa only [n2_ip] using h.tends.inner (𝕜:=ℝ) j.tends

lemma Cvg.const (h : ML μ f) : Cvg μ (fun _ => f) f :=
  ⟨h,fun _ => h,by simp [N]⟩

lemma Cvg.add (h : Cvg μ F f) (j : Cvg μ G g) :
    Cvg μ (fun n => F n + G n) (f+g) := by
  apply ofLp (fun n => (h.seq n).add (j.seq n)) (h.m.add j.m)
  exact h.tends.add j.tends

lemma Cvg.sub (h : Cvg μ F f) (j : Cvg μ G g) :
    Cvg μ (fun n => F n - G n) (f-g) := by
  apply ofLp (fun n => (h.seq n).sub (j.seq n)) (h.m.sub j.m)
  exact h.tends.sub j.tends

lemma Cvg.mul (h : Cvg μ F f) {C : ℝ} (hg : Bdd μ g C) :
    Cvg μ (fun n => g * F n) (g*f) := by
  refine ⟨hg.mul h.m,fun n => hg.mul (h.seq n),?_⟩
  simp_rw [← mul_sub]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h.lim.const_mul C : Tendsto (fun n => C*N μ (F n-f)) atTop (𝓝 0))
    (fun _ => nn _ _) (fun n => hg.est ((h.seq n).sub h.m))

lemma Cvg.norm (h : Cvg μ F f) : Tendsto (fun n => N μ (F n)) atTop (𝓝 (N μ f)) := by
  simpa only [nm] using h.tends.norm
end

def rad0 (n : ℕ) := ((n:ℝ)+1)⁻¹
lemma rp (n) : 0 < rad0 n := by unfold rad0;positivity
lemma rl : Tendsto rad0 atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa [rad0,one_div] using!
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ),Eventually.of_forall rp⟩

def kernel (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :=
  (bump (ball_mem_nhds (0:V I) (rp n))).choose
lemma ker (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    Kernel (kernel I n) ∧ tsupport (kernel I n) ⊆ ball (0:V I) (rad0 n) :=
  (bump (ball_mem_nhds (0:V I) (rp n))).choose_spec
def sm (Ω : Set (V I)) (f : Sc I) (n : ℕ) := moll Ω (kernel I n) f

lemma msmooth (h : Domain Ω) {f : Sc I} (hf : ML (vol Ω) f) (n) :
    ContDiff ℝ ∞ (sm Ω f n) := (ker I n).1.smooth (h.zi hf)

lemma smooth_lim (h : Domain Ω) {f : Sc I} (hf : ML (vol Ω) f) :
    Cvg (vol Ω) (sm Ω f) f := by
  refine ⟨hf,fun n => h.cm (msmooth h hf n).continuous,?_⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact .of_forall fun n => ha.trans_le (nn _ _)
  intro a ha
  filter_upwards [rl.eventually (moll_small h hf (half_pos ha))] with n hn
  exact lt_of_le_of_lt (hn _ (ker I n).1 (ker I n).2) (half_lt_self ha)
end

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

variable {f g : Sc I}

structure Part (Ω : Set (V I)) (i : I) (f g : Sc I) : Prop where
  m : ML (vol Ω) f
  d : ML (vol Ω) g
  w : ∀ φ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x in Ω, f x * pd i φ x) = -(∫ x in Ω, g x * φ x)
variable {i : I}
lemma part {w : V I → V I} (h : HasH1Gradient Ω f w) (i : I) :
    Part Ω i f (fun x => w x i) :=
  ⟨h.1,memLp_pi_iff.mp h.2.1 i,h.2.2 i⟩
lemma h1gf {w : V I → V I} (hf : ML (vol Ω) f)
    (h : ∀ i, Part Ω i f (fun x => w x i)) : HasH1Gradient Ω f w :=
  ⟨hf,memLp_pi_iff.mpr fun i => (h i).d,fun i => (h i).w⟩
lemma part_lip (m : Domain Ω) (h : OnLip Ω f) (i) : Part Ω i f (pd i f) :=
  ⟨m.i h,m.dm h i,fun _ a b c => ibpl m h a.locallyLipschitz b c _⟩

def Inset (Ω : Set (V I)) (n : ℕ) (x : V I) :=
  ∀ z ∈ tsupport (kernel I n), x-z ∈ Ω

lemma insets (o : IsOpen Ω) {T} (k : IsCompact T) (s : T ⊆ Ω) :
    ∀ᶠ n in atTop, ∀ x ∈ T, Inset Ω n x := by
  obtain ⟨d,hd,l⟩ := k.exists_cthickening_subset_open o s
  filter_upwards [rl.eventually (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd))]
    with n hn x hx z hz
  have h := mem_ball_zero_iff.mp ((ker I n).2 hz)
  exact l (mem_cthickening_of_dist_le _ _ _ _ hx (by
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact (h.trans hn).le))

lemma Part.inn (a : Part Ω i f g) (m : Domain Ω) {n x} (h : Inset Ω n x) :
    pd i (sm Ω f n) x = sm Ω g n x := moll_weak m a.m (ker I n).1 i a.w x h

lemma Part.ibp (a : Part Ω i f g) (m : Domain Ω) {φ : Sc I} (h : LocallyLipschitz φ)
    (hc : HasCompactSupport φ) (s : tsupport φ ⊆ Ω) :
    (∫ x in Ω, f x * pd i φ x) = -(∫ x in Ω, g x * φ x) := by
  have e := (smooth_lim m a.m).pair (Cvg.const (m.dm (m.loc h) i))
  have d := ((smooth_lim m a.d).pair (Cvg.const (m.i (m.loc h)))).neg
  apply tendsto_nhds_unique e
  refine d.congr' ?_
  filter_upwards [insets m.op hc s] with n hn
  have l := m.loc ((msmooth m a.m n).of_le (m:=1) (by simp)).locallyLipschitz
  rw [ibpl m l h hc s]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport φ
  · rw [a.inn m (hn x hx)]
  · simp only [image_eq_zero_of_notMem_tsupport hx,mul_zero]
end

/-! ## Change of variables with a one-sided measure bound -/

section
open Metric
variable {I : Type} [Fintype I] {S T U : Set (V I)}
  {A B C D K r : ℝ} {f : V I → V I}

section
variable [DecidableEq I]

structure Push (S T : Set (V I)) (f : V I → V I) (B : ℝ) : Prop where
  b : 0 < B
  cont : Continuous f
  into : MapsTo f S T
  le : (vol S).map f ≤ ENNReal.ofReal B • vol T
end

namespace Push
lemma of_low (hf : Continuous f) (h : MapsTo f S T) (hb : 0 < B)
    (k : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ B * dist (f x) (f y)) :
    Push S T f (B ^ Fintype.card I) := by
  let g := Function.invFunOn f S
  have j : InjOn f S := by
    intro x hx y hy e
    have a := k x hx y hy
    rw [e,dist_self,mul_zero] at a
    exact dist_eq_zero.mp (le_antisymm a dist_nonneg)
  have i : LeftInvOn g f S := j.leftInvOn_invFunOn
  have l : Upper (f '' S) g B := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [i hx,i hy]
    exact k x hx y hy
  refine ⟨pow_pos hb _,hf,h,Measure.le_iff.mpr fun D hD => ?_⟩
  have e : f ⁻¹' D ∩ S ⊆ g '' (D ∩ f '' S) := by
    rintro x ⟨hd,hx⟩; exact ⟨f x,⟨hd,mem_image_of_mem _ hx⟩,i hx⟩
  rw [Measure.map_apply hf.measurable hD,vol,vol,Measure.restrict_apply (hf.measurable hD),
    Measure.smul_apply,Measure.restrict_apply hD,ENNReal.ofReal_pow hb.le]
  exact (measure_mono e).trans ((vimage ((l.lip hb.le).mono inter_subset_right)).trans
    (mul_le_mul_right (measure_mono (inter_subset_inter_right D h.image_subset)) _))

lemma dom (p : Push S T f B) : Dom ((vol S).map f) (vol T) :=
  ⟨_,ENNReal.ofReal_ne_top,p.le⟩
lemma ae (p : Push S T f B) {P : V I → Prop} (h : ∀ᵐ x ∂vol T, P x) :
    ∀ᵐ x ∂vol S, P (f x) :=
  ae_of_ae_map p.cont.aemeasurable (p.dom.ac.ae_le h)

variable {E : Type} [NormedAddCommGroup E] {q : V I → E}
lemma ml (p : Push S T f B) (hq : ML (vol T) q) : ML (vol S) (q ∘ f) :=
  (p.dom.ml hq).comp_of_map p.cont.aemeasurable

lemma sq (p : Push S T f B) (hq : ML (vol T) q) :
    N (vol S) (q ∘ f)^2 ≤ B * N (vol T) q^2 := by
  rw [nsq (p.ml hq),nsq hq]
  have h := hq.norm.integrable_sq
  exact (integral_map p.cont.aemeasurable (h.1.mono_ac p.dom.ac)).symm.trans_le
    (push_le p.le p.b.le h (.of_forall fun _ => sq_nonneg _))

lemma n (p : Push S T f B) (hq : ML (vol T) q) :
    N (vol S) (q ∘ f) ≤ Real.sqrt B * N (vol T) q := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (nn _ _))
  rw [mul_pow,Real.sq_sqrt p.b.le]
  exact p.sq hq
end Push
end

/-! ## Scalar variation along a segment -/

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}
variable {v : V I → V I} {M t B : ℝ}

section
variable [DecidableEq I]

def path (v : V I → V I) (t : ℝ) (x : V I) := x+t • v x
end

lemma path_d (v : V I → V I) (t : ℝ) (x : V I) :
    HasDerivAt (fun s => path v s x) (v x) t := by
  simpa [path] using (((hasDerivAt_id' t).smul_const (v x)).const_add x)

section
variable [DecidableEq I]

def rate (f : Sc I) (v : V I → V I) (t : ℝ) (x : V I) :=
  fderiv ℝ f (path v t x) (v x)
end

lemma rm (h : Continuous v) (f : Sc I) (t : ℝ) : Measurable (rate f v t) := by
  have c : Continuous (fun p : (V I →L[ℝ] ℝ) × V I => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact c.measurable.comp ((((measurable_fderiv ℝ f).comp
    (show Continuous (path v t) by unfold path;fun_prop).measurable)).prodMk h.measurable)

lemma path_pair (m : Domain Ω) {K} (hf : LipschitzWith K f) (hg : ML (vol Ω) g)
    (c : Continuous v) (b : ∀ x ∈ Ω, ‖v x‖ ≤ M) (j : Push Ω Ω (path v t) B) :
    HasDerivAt (fun s => ∫ x in Ω, f (path v s x)*g x)
      (∫ x in Ω, rate f v t x*g x) t := by
  have := m.fin
  have h (s) := m.cm (hf.continuous.comp (show Continuous (path v s) by unfold path;fun_prop))
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (μ:=vol Ω)
    (F:=fun s x => f (path v s x)*g x) (F':=fun x => rate f v t x*g x)
    univ_mem (.of_forall fun s => ((h s).integrable_mul hg).1) ((h t).integrable_mul hg)
    ((rm c f t).aestronglyMeasurable.mul hg.1) ?_
    ((hg.norm.integrable (by norm_num)).const_mul ((K:ℝ)*M)) ?_).2
  · filter_upwards [m.ae] with x hx
    apply LipschitzOnWith.of_dist_le_mul
    intro a _ d _
    rw [dist_eq_norm,← sub_mul,norm_mul,← dist_eq_norm]
    refine (mul_le_mul_of_nonneg_right (hf.dist_le_mul _ _) (norm_nonneg _)).trans ?_
    rw [path,path,dist_add_left,dist_eq_norm,← sub_smul,norm_smul,← dist_eq_norm]
    simp only [Real.coe_nnabs]
    have z := b x hx
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg K.coe_nonneg ((norm_nonneg _).trans z))
      (norm_nonneg _))]
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z
      (dist_nonneg (x:=a) (y:=d))) (mul_nonneg K.coe_nonneg (norm_nonneg (g x)))]
  · filter_upwards [j.ae (ae_restrict_of_ae hf.ae_differentiableAt)] with x hx
    exact (hx.hasFDerivAt.comp_hasDerivAt t (path_d v t x)).mul_const (g x)
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}
variable {v : V I → V I} {M t B : ℝ}

lemma rate_norm (m : Domain Ω) {d : Sc I} (hd : ML (vol Ω) d)
    (q : ∀ᵐ x ∂vol Ω, ‖fderiv ℝ f x‖ ≤ d x)
    (c : Continuous v) (mb : 0 ≤ M) (b : ∀ x ∈ Ω, ‖v x‖ ≤ M) (j : Push Ω Ω (path v t) B) :
    ML (vol Ω) (rate f v t) ∧ N (vol Ω) (rate f v t) ≤ M * (Real.sqrt B * N (vol Ω) d) := by
  have u := (j.ml hd).const_smul M
  have l : ∀ᵐ x ∂vol Ω, ‖rate f v t x‖ ≤ ‖(M • (d ∘ path v t)) x‖ := by
    filter_upwards [m.ae,j.ae q] with x hx i
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs M,abs_of_nonneg mb,mul_comm]
    exact ((fderiv ℝ f _).le_opNorm _).trans (mul_le_mul (i.trans (le_abs_self _))
      (b x hx) (norm_nonneg _) (abs_nonneg _))
  have e := u.mono (rm c f t).aestronglyMeasurable l
  refine ⟨e,(nmono e u l).trans ?_⟩
  simpa [N,lpNorm_const_smul,Real.norm_eq_abs,abs_of_nonneg mb] using
    mul_le_mul_of_nonneg_left (j.n hd) mb

lemma lip_trans (m : Domain Ω) {d : Sc I} (hf : OnLip Ω f) (hd : ML (vol Ω) d)
    (q : ∀ᵐ x ∂vol Ω, ‖fderiv ℝ f x‖ ≤ d x)
    (c : Continuous v) (mb : 0 ≤ M) (b : ∀ x ∈ Ω, ‖v x‖ ≤ M)
    (ht : 0 ≤ t) (j : ∀ s ∈ Icc 0 t, Push Ω Ω (path v s) B) :
    N (vol Ω) (f ∘ path v t - f) ≤ t*(M * (Real.sqrt B * N (vol Ω) d)) := by
  obtain ⟨u,l,e⟩ := m.ext hf.choose_spec
  have eu : f =ᵐ[vol Ω] u := m.ae.mono fun x hx => (e x hx).eq_of_nhds
  have q' : ∀ᵐ x ∂vol Ω, ‖fderiv ℝ u x‖ ≤ d x := by
    filter_upwards [m.ae,q] with x hx he
    rwa [← (e x hx).fderiv_eq]
  have ju := j t (right_mem_Icc.mpr ht)
  have mi := m.cm l.continuous
  rw [ng (show f ∘ path v t - f =ᵐ[vol Ω] u ∘ path v t - u from
    (show f ∘ path v t =ᵐ[vol Ω] u ∘ path v t from ju.ae eu).sub eu)]
  refine n2_bound ((ju.ml mi).sub mi) ?_ (mul_nonneg ht
    (mul_nonneg mb (mul_nonneg (Real.sqrt_nonneg _) (nn _ _))))
  intro g hg
  let F := fun s => ∫ x in Ω, u (path v s x)*g x
  have de (s) (hs : s ∈ Icc 0 t) := path_pair m l hg c b (j s hs)
  have a : ∀ s ∈ Icc 0 t, ‖deriv F s‖ ≤ (M*(Real.sqrt B*N (vol Ω) d))*N (vol Ω) g := by
    intro s hs
    rw [show deriv F s = _ from (de s hs).deriv,Real.norm_eq_abs]
    have z := rate_norm m hd q' c mb b (j s hs)
    exact (n2_mul z.1 hg).trans (mul_le_mul_of_nonneg_right z.2 (nn _ _))
  have y := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (de s hs).differentiableAt) a (convex_Icc _ _) (left_mem_Icc.mpr ht)
    (right_mem_Icc.mpr ht)
  have y0 : path v 0 = id := by ext;simp [path]
  simp only [Pi.sub_apply,sub_mul]
  erw [integral_sub ((ju.ml mi).integrable_mul hg) (mi.integrable_mul hg)]
  simp only [y0,id_eq,Real.norm_eq_abs,sub_zero,abs_of_nonneg ht] at y
  exact y.trans_eq (by ring)
end

/-! ## Interior control on the reference cube -/

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

lemma swap_pick (m : Domain Ω) (ne : Ω.Nonempty) {p : V I → V I → ℝ}
    (c : Continuous (Function.uncurry p)) :
    ∃ y ∈ Ω, (∫ x in Ω, p y x) ≤ ∫ x in Ω, p x y := by
  let := m.fin
  have : (ae (vol Ω)).NeBot := ae_restrict_neBot.mpr (m.op.measure_pos volume ne).ne'
  have i : Integrable (Function.uncurry p) ((vol Ω).prod (vol Ω)) := by
    rw [vol, Measure.prod_restrict]
    exact (c.continuousOn.integrableOn_compact (μ:=volume.prod volume)
      (m.bd.prod m.bd).isCompact_closure).mono_set subset_closure
  by_contra! e
  have h := i.integral_prod_left.sub i.integral_prod_right
  have a := (integral_eq_zero_iff_of_nonneg_ae (m.ae.mono (fun x hx =>
    sub_nonneg.mpr (e x hx).le)) h).mp (by
      erw [integral_sub i.integral_prod_left i.integral_prod_right]
      exact sub_eq_zero.mpr (integral_integral_swap i))
  obtain ⟨x,hx,k⟩ := (m.ae.and a).exists
  exact (e x hx).ne' (sub_eq_zero.mp k)

section
variable [DecidableEq I]

def half (x y : V I) := path (fun z => y-z) (1/2) x
end

lemma half_swap {I : Type} (x y : V I) : half x y = half y x := by
  unfold half path
  module

lemma pc_core (m : Domain Ω) (ne : Ω.Nonempty) (hf : Continuous f)
    {C : ℝ} (h : ∀ y ∈ Ω, N (vol Ω) ((fun x => f (half x y)) - f) ≤ C) :
    ∃ c : ℝ, N (vol Ω) (fun x => f x-c) ≤ 2*C := by
  change V I → ℝ at f
  let p := fun x y => (f (half x y) - f x)^2
  obtain ⟨y,hy,k⟩ := swap_pick m ne (p:=p) (by unfold p Function.uncurry half path;fun_prop)
  let u := fun x => f (half x y)
  have a := m.cm (f:=u) (by unfold u half path;fun_prop)
  have b := m.cm hf
  have d := m.cm (continuous_const (y:=f y))
  have e : N (vol Ω) (u - fun _ => f y) ≤ N (vol Ω) (u-f) := by
    apply le_of_sq_le_sq _ (nn _ _)
    rw [n2_eq (a.sub d),n2_eq (a.sub b)]
    refine le_trans (le_of_eq ?_) k
    exact integral_congr_ae (.of_forall fun x => by simp only [u,p,Pi.sub_apply,half_swap y x])
  refine ⟨f y,(triangle b d a).trans ?_⟩
  rw [two_mul];exact add_le_add (h y hy) (e.trans (h y hy))
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

lemma half_move (j : Convex ℝ Ω) {y : V I} (hy : y ∈ Ω)
    (t) (ht : t ∈ Icc (0:ℝ) (1/2)) :
    Push Ω Ω (path (fun x => y-x) t) (2^Fintype.card I) := by
  apply Push.of_low (f:=path (fun x => y-x) t) (by unfold path;fun_prop)
    (fun x hx => j.add_smul_sub_mem hx hy ⟨ht.1,ht.2.trans (by norm_num)⟩)
    (by norm_num : (0:ℝ) < 2)
  intro x _ z _
  have h : path (fun x => y-x) t x - path (fun x => y-x) t z = (1-t) • (x-z) := by
    unfold path;module
  rw [dist_eq_norm,dist_eq_norm,h,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (by linarith [ht.2] : 0 ≤ 1-t)]
  nlinarith only [mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (x-z)),norm_nonneg (x-z)]

lemma pc_ball (hf : LocallyLipschitz f) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hd : ML (vol (ball (0:V I) r)) g)
    (q : ∀ᵐ x ∂vol (ball (0:V I) r), ‖fderiv ℝ f x‖ ≤ g x) :
    ∃ c : ℝ, N (vol (ball (0:V I) r)) (fun x => f x-c) ≤
      2 * (Real.sqrt (2^Fintype.card I) * N (vol (ball (0:V I) r)) g) := by
  have m : Domain (ball (0:V I) r) := ⟨isOpen_ball,isBounded_ball⟩
  refine pc_core m (nonempty_ball.mpr hr) hf.continuous ?_
  intro y hy
  have b : ∀ x ∈ ball (0:V I) r, ‖y-x‖ ≤ 2 := fun x hx => (norm_sub_le y x).trans
    (by linarith [(mem_ball_zero_iff.mp hy),(mem_ball_zero_iff.mp hx)])
  exact (lip_trans m (m.loc hf) hd q (by fun_prop) (by norm_num) b (by norm_num)
    (half_move (convex_ball _ _) hy)).trans_eq (by ring)
end

/-! ## The distance weight and radial integration by parts -/

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

section
variable [DecidableEq I]

lemma v_expand (x : V I) : ∑ i, x i • (Pi.single i 1 : V I) = x := by
  ext j
  simp [Finset.sum_apply,Pi.single_apply]

lemma fd_expand (f : Sc I) (x v : V I) : fderiv ℝ f x v = ∑ i, v i * pd i f x := by
  calc
    _ = fderiv ℝ f x (∑ i, v i • (Pi.single i 1 : V I)) := by rw [v_expand]
    _ = _ := by simp [pd,map_sum]
end

lemma dbox : Domain (box I) := ⟨obox,bbox⟩

lemma bd_box : closedBall (0 : V I) 1 =ᵐ[volume] box I := by
  filter_upwards [show ∀ᵐ x ∂(volume : Measure (V I)), x ∉ sphere 0 1 from
    by rw [ae_iff]; simp only [not_not,Set.ofPred_mem_eq]; exact Measure.addHaar_sphere_of_ne_zero volume (0:V I) one_ne_zero] with x hx
  apply propext
  change x ∈ closedBall (0:V I) 1 ↔ x ∈ ball 0 1
  rw [mem_closedBall,mem_ball]
  exact ⟨fun h => h.lt_of_ne hx,fun h => h.le⟩

section
variable [DecidableEq I]

def coor (i : I) : Sc I := fun x => x i
end

lemma coor_l (i : I) : LipschitzWith 1 (coor i) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa [coor] using dist_le_pi_dist x y i

section
variable [DecidableEq I]

lemma pd_coor {I : Type} [DecidableEq I] (i j : I) (x : V I) :
    pd i (coor j) x = if j = i then 1 else 0 := by
  have h : fderiv ℝ (coor j) x = ContinuousLinearMap.proj j :=
    (ContinuousLinearMap.proj j : V I →L[ℝ] ℝ).hasFDerivAt.fderiv
  simp [pd,h,Pi.single_apply,eq_comm]

lemma dil_eq (hf : LocallyLipschitz f)
    (hs : tsupport f ⊆ closedBall (0:V I) 1) (i : I) :
    (∫ x in box I, x i * pd i f x) = -(∫ x in box I, f x) := by
  have hc := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  obtain ⟨_,k⟩ := glip hf hc
  have a := ibpg (coor_l i) k hc i
  simp only [pd_coor,if_true,one_mul] at a
  rw [← setIntegral_congr_set bd_box,← setIntegral_congr_set bd_box (f:=f),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs (pd_supp f i h))),mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)))]
  exact a
end
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

section
variable [DecidableEq I]

def dilation (f : Sc I) (x : V I) := fderiv ℝ f x x + Fintype.card I * f x
lemma dil_int (hf : LocallyLipschitz f)
    (hs : tsupport f ⊆ closedBall (0:V I) 1) :
    IntegrableOn (dilation f) (box I) ∧ (∫ x in box I, dilation f x) = 0 := by
  have k (i : I) (_ : i ∈ Finset.univ) : Integrable (fun x => x i * pd i f x) (vol (box I)) :=
    (dbox.cm (coor_l i).continuous).integrable_mul (dbox.dm (dbox.loc hf) i)
  have e : dilation f = (fun x => ∑ i, x i * pd i f x) +
      fun x => (Fintype.card I : ℝ) * f x := funext fun x => by rw [dilation,fd_expand];rfl
  let := (dbox (I:=I)).fin
  have i := ((dbox.cm hf.continuous).integrable (by norm_num)).const_mul (Fintype.card I : ℝ)
  have j := integrable_finsetSum _ k
  rw [e]
  refine ⟨j.add i,?_⟩
  erw [integral_add j i,integral_finsetSum _ k,integral_const_mul]
  simp only [vol,dil_eq hf hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_neg,neg_add_cancel]

def gap (x : V I) := max (1-‖x‖) 0
end

lemma gapl : LipschitzWith 1 (gap : Sc I) := by
  simpa using! (((LipschitzWith.const (1:ℝ)).sub
    (lipschitzWith_one_norm (E:=V I))).max (LipschitzWith.const 0))

lemma gap_eq {x : V I} (hx : x ∈ box I) : gap x = 1-‖x‖ :=
  max_eq_left (sub_nonneg.mpr (ibox.mp hx).le)
lemma gap_n (x : V I) : 0 ≤ gap x := le_max_right _ _
lemma gap_s : tsupport (gap : Sc I) ⊆ closedBall (0:V I) 1 :=
  Subset.trans (closure_mono (show Function.support (gap : Sc I) ⊆ box I
    from fun _ h => ibox.mpr (lt_of_not_ge fun e => h (max_eq_right (sub_nonpos.mpr e))))) closure_ball_subset_closedBall

lemma gap_d {x : V I} (hx : x ∈ box I) (h : DifferentiableAt ℝ gap x) :
    fderiv ℝ gap x x = -‖x‖ := by
  have k : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const x
  have h' : HasDerivAt (fun t : ℝ => gap (t • x)) (fderiv ℝ gap x x) 1 := by
    have w : DifferentiableAt ℝ gap ((1:ℝ) • x) := by simpa
    simpa using! w.hasFDerivAt.comp_hasDerivAt 1 k
  have z : HasDerivAt (fun t : ℝ => 1-t*‖x‖) (-‖x‖) 1 := by
    simpa using ((hasDerivAt_id' (1:ℝ)).mul_const ‖x‖).const_sub 1
  apply h'.unique
  apply z.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds one_pos,k.continuousAt.eventually
    (obox.eventually_mem (by simpa using hx : (1:ℝ) • x ∈ box I))] with t ht he
  rw [gap_eq he,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

section
variable [DecidableEq I]

def radTest (f : Sc I) := gap * (f*f)
end

lemma div_id {x : V I} (hx : x ∈ box I)
    (u : DifferentiableAt ℝ gap x) (h : DifferentiableAt ℝ f x) :
    dilation (radTest f) x =
      ((Fintype.card I+1:ℝ)*gap x-1)*f x^2 +
      2*f x*(gap x*fderiv ℝ f x x) := by
  unfold dilation radTest
  rw [(u.hasFDerivAt.mul (h.hasFDerivAt.mul h.hasFDerivAt)).fderiv]
  simp only [add_apply,smul_apply,
    smul_eq_mul,Pi.mul_apply,gap_d hx u,gap_eq hx]
  ring

section
variable [DecidableEq I]

def inside (I : Type) [Fintype I] := 1-(4*((Fintype.card I:ℝ)+1))⁻¹
lemma in_pos (I : Type) [Fintype I] : 0 < inside I ∧ inside I ≤ 1 := by
  unfold inside
  have h : 1 < 4*((Fintype.card I:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]
  exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ h),sub_le_self _ (by positivity)⟩
end

lemma div_est {x : V I} {d : ℝ} (hx : x ∈ box I)
    (u : DifferentiableAt ℝ gap x) (h : DifferentiableAt ℝ f x)
    (q : gap x * ‖fderiv ℝ f x‖ ≤ d) :
    f x ^ 2 + 4 * dilation (radTest f) x ≤
      4 * (Fintype.card I+1:ℝ) * (ball (0:V I) (inside I)).indicator (fun y => f y^2) x +
      8 * d^2 := by
  rw [div_id hx u h]
  have l : |gap x * fderiv ℝ f x x| ≤ d := by
    rw [abs_mul,abs_of_nonneg (gap_n _),← Real.norm_eq_abs]
    exact le_trans (mul_le_mul_of_nonneg_left ((fderiv ℝ f _).le_opNorm _ |>.trans
      (mul_le_of_le_one_right (norm_nonneg _) (ibox.mp hx).le)) (gap_n _)) q
  have e : 8 * (f x * (gap x * fderiv ℝ f x x)) ≤ 2 * f x^2 + 8 * d^2 := by
    linarith only [sq_nonneg (f x-2*(gap x*fderiv ℝ f x x)),sq_le_sq.mpr (l.trans (le_abs_self _))]
  have hn : 0 < (Fintype.card I:ℝ)+1 := by positivity
  by_cases hy : x ∈ ball (0:V I) (inside I)
  · rw [indicator_of_mem hy]
    have b : gap x ≤ 1 := by rw [gap_eq hx];exact sub_le_self _ (norm_nonneg x)
    linarith only [e,sq_nonneg (f x), mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left b hn.le) (sq_nonneg (f x))]
  rw [indicator_of_notMem hy]
  have b : gap x ≤ (4*((Fintype.card I:ℝ)+1))⁻¹ := by
    rw [gap_eq hx]
    exact sub_le_comm.mp (le_of_not_gt (mt mem_ball_zero_iff.mpr hy))
  rw [← one_div,le_div_iff₀ (by positivity)] at b
  linarith only [e,mul_le_mul_of_nonneg_right b (sq_nonneg (f x))]
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

lemma in_box : ball (0:V I) (inside I) ⊆ box I :=
  ball_subset_ball (in_pos I).2
section
variable [DecidableEq I]

lemma pc_bound (hf : LocallyLipschitz f) (hg : ML (vol (box I)) g)
    (q : ∀ᵐ x ∂vol (box I), gap x * ‖fderiv ℝ f x‖ ≤ g x) :
    N (vol (box I)) f^2 ≤
      4*(Fintype.card I+1:ℝ)*N (vol (ball (0:V I) (inside I))) f^2 +
      8*N (vol (box I)) g^2 := by
  have h : LocallyLipschitz (radTest f) :=
    lmull gapl.locallyLipschitz (lmull hf hf)
  have s : tsupport (radTest f) ⊆ closedBall (0:V I) 1 :=
    Subset.trans (b:=tsupport (gap : Sc I)) (closure_mono (by
      intro x hx e
      exact hx (by simp [radTest,e]))) gap_s
  have di := dil_int h s
  have a := dbox.cm hf.continuous
  have b := (a.integrable_sq.indicator (measurableSet_ball (x:=(0:V I)) (ε:=inside I)))
  have e := integral_mono_ae (a.integrable_sq.add (di.1.const_mul 4))
    ((b.const_mul (4*(Fintype.card I+1:ℝ))).add (hg.integrable_sq.const_mul 8)) (by
      filter_upwards [dbox.ae,dbox.df (dbox.loc hf),ae_restrict_of_ae
        gapl.ae_differentiableAt,q] with x hx h1 h2 l
      exact div_est hx h2 h1 l)
  erw [integral_add a.integrable_sq (di.1.const_mul 4),
    integral_add (b.const_mul _) (hg.integrable_sq.const_mul 8),
    integral_const_mul,integral_const_mul,integral_const_mul] at e
  rw [n2_eq a,n2_eq (hf:=a.mono_measure (Measure.restrict_mono_set _ in_box)),n2_eq hg]
  unfold vol at *
  rw [di.2,mul_zero,add_zero,integral_indicator measurableSet_ball,
    Measure.restrict_restrict_of_subset in_box] at e
  exact e
end
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

section
variable {X F : Type} [MeasurableSpace X] [NormedAddCommGroup F]
  {μ ν : Measure X} {q : X → F}
section
variable [DecidableEq I]

lemma nmeas (h : ML μ q) (l : ν ≤ μ) : N ν q ≤ N μ q := by
  unfold N
  rw [← toReal_eLpNorm (h.mono_measure l).1,← toReal_eLpNorm h.1]
  exact ENNReal.toReal_mono h.2.ne (eLpNorm_mono_measure _ l)
end
end

lemma nres {F : Type} [NormedAddCommGroup F] {q : V I → F}
    (h : ML (vol Ω) q) (s : U ⊆ Ω) : N (vol U) q ≤ N (vol Ω) q :=
  nmeas h (Measure.restrict_mono_set _ s)

section
variable [DecidableEq I]

def wd (I : Type) [Fintype I] := 4*(Fintype.card I+1:ℝ)
def pc (I : Type) [Fintype I] :=
  Real.sqrt (wd I*(2*(Real.sqrt (2^Fintype.card I)*wd I))^2 + 8)
lemma pc_nn (I : Type) [Fintype I] : 0 ≤ pc I := Real.sqrt_nonneg _

lemma pc_ref (hf : LocallyLipschitz f) (hg : ML (vol (box I)) g)
    (q : ∀ᵐ x ∂vol (box I), gap x * ‖fderiv ℝ f x‖ ≤ g x) :
    ∃ c : ℝ, N (vol (box I)) (fun x => f x-c) ≤ pc I*N (vol (box I)) g := by
  have d : 0 < wd I := by unfold wd;positivity
  have z := Measure.restrict_mono_set (volume : Measure (V I)) in_box
  have e := hg.mono_measure z
  have h : ∀ᵐ x ∂vol (ball (0:V I) (inside I)), ‖fderiv ℝ f x‖ ≤ ((wd I) • g) x := by
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_mono z q] with x hx he
    have l : (wd I)⁻¹ ≤ gap x := by
      rw [gap_eq (in_box hx)]
      exact le_sub_comm.mp (mem_ball_zero_iff.mp hx).le
    exact (inv_mul_le_iff₀ d).mp
      ((mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans he)
  obtain ⟨c,hc⟩ := pc_ball hf (in_pos I).1 (in_pos I).2 (e.const_smul _) h
  have a : N (vol (ball (0:V I) (inside I))) (wd I • g) ≤ wd I * N (vol (box I)) g := by
    simpa [N,lpNorm_const_smul,Real.norm_eq_abs,abs_of_pos d] using
      mul_le_mul_of_nonneg_left (nres hg in_box) d.le
  have b := hc.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left a (Real.sqrt_nonneg _)) (by norm_num))
  have l : LocallyLipschitz (fun x => f x-c) := hf.sub (LipschitzWith.const c).locallyLipschitz
  refine ⟨c,le_of_sq_le_sq ?_ (mul_nonneg (pc_nn I) (nn _ _))⟩
  have y := pc_bound l hg (by
    filter_upwards [q] with x hx
    rwa [fderiv_sub_const])
  refine y.trans ?_
  rw [pc,mul_pow,Real.sq_sqrt (by have := d;positivity)]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nn _ _) b 2) d.le) _).trans_eq ?_
  ring
end
end

/-! ## Boundary distance in chart coordinates -/

section
open Metric
variable {I : Type} [Fintype I] {S T U : Set (V I)}
  {A B C D K r : ℝ} {f : V I → V I}

namespace Bip
variable (c : Bip (box I) T A B)

section
variable [DecidableEq I]

def mask (c : Bip (box I) T A B) : Sc I := T.indicator (gap ∘ c.g)
lemma domain (c : Bip (box I) T A B) : Domain T := ⟨c.op obox,c.bd bbox⟩
end

lemma ne (c : Bip (box I) T A B) : T.Nonempty := ⟨_,c.F zbox⟩
lemma maske {x : V I} (h : x ∈ T) : c.mask x = 1-‖c.g x‖ := by
  rw [mask,indicator_of_mem h,Function.comp_apply,gap_eq (c.G h)]
lemma maskf {x : V I} (h : x ∈ box I) : c.mask (c.f x) = gap x := by
  rw [c.maske (c.F h),c.inv.1 h,gap_eq h]
lemma maskz {x : V I} (h : x ∉ T) : c.mask x = 0 := indicator_of_notMem h _
lemma maskp {x : V I} (h : x ∈ T) : 0 < c.mask x := by
  rw [c.maske h]; exact sub_pos.mpr (ibox.mp (c.G h))
lemma mask0 (x : V I) : 0 ≤ c.mask x := indicator_nonneg (fun _ _ => gap_n _) _
lemma mask1 (x : V I) : c.mask x ≤ 1 := by
  by_cases h : x ∈ T
  · rw [c.maske h];exact sub_le_self _ (norm_nonneg _)
  rw [c.maskz h];norm_num
section
variable [DecidableEq I]

lemma mask_bd {x y : V I} (hx : x ∈ T) (hy : y ∉ T) : c.mask x ≤ B*dist x y := by
  have k := c.core (c.G hx)
  rw [c.inv.2 hx] at k
  rw [c.maske hx,dist_comm]
  exact (div_le_iff₀' c.b).mp (not_lt.mp fun h => hy (k (mem_ball.mpr h)))
lemma maskl : LipschitzWith B.toNNReal c.mask := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ c.b.le,Real.dist_eq]
  by_cases h : x ∈ T
  · by_cases k : y ∈ T
    · rw [c.maske h,c.maske k,sub_sub_sub_cancel_left]
      exact (abs_norm_sub_norm_le _ _).trans (by
        rw [← dist_eq_norm,dist_comm];exact c.rev.dist_le x y)
    rw [c.maskz k,sub_zero,abs_of_nonneg (c.mask0 _)]
    exact c.mask_bd h k
  rw [c.maskz h,zero_sub,abs_neg,abs_of_nonneg (c.mask0 _),dist_comm]
  by_cases k : y ∈ T
  · exact c.mask_bd k h
  rw [c.maskz k];exact mul_nonneg c.b.le dist_nonneg
end

end Bip
end

section
open Metric
variable {I : Type} [Fintype I] {S T U : Set (V I)}
  {A B C D K r : ℝ} {f : V I → V I}

namespace Bip
variable (c : Bip (box I) T A B)

lemma n {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : V I → E} (p : Bip S T A B)
    (h : ML (vol T) q) : N (vol S) (q ∘ p.f) ≤ Real.sqrt (B^Fintype.card I)*N (vol T) q := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (nn _ _))
  rw [mul_pow,Real.sq_sqrt (pow_nonneg p.b.le _)]
  exact p.sq h

section
variable [DecidableEq I]

lemma dn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : V I → E}
    (h : ML (vol T) q) :
    N (vol T) q ≤ Real.sqrt (A^Fintype.card I) * N (vol (box I)) (q ∘ c.f) := by
  have e := c.rev.n (c.ml h)
  rw [ng (show (q ∘ c.f) ∘ c.rev.f =ᵐ[vol T] q from
    c.domain.ae.mono fun x hx => congrArg q (c.inv.2 hx))] at e
  exact e
end

lemma ref_d {F g : Sc I} (hf : ContDiff ℝ 1 F)
    (q : ∀ x ∈ T, c.mask x * ‖fderiv ℝ F x‖ ≤ g x) :
    ∀ᵐ x ∂vol (box I), gap x * ‖fderiv ℝ (F ∘ c.f) x‖ ≤ (A • (g ∘ c.f)) x := by
  filter_upwards [dbox.ae,ae_restrict_of_ae c.L.ae_differentiableAt] with x hx d
  rw [fderiv_comp x ((hf.differentiable one_ne_zero) _) d,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
  have v := q _ (c.F hx)
  rw [c.maskf hx] at v
  have l : ‖fderiv ℝ c.f x‖ ≤ A := by
    simpa [c.a.le] using (norm_fderiv_le_of_lipschitz ℝ c.L (x₀:=x))
  refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left l (norm_nonneg _))) (gap_n x)).trans ?_
  rw [mul_comm _ A, mul_left_comm]
  exact mul_le_mul_of_nonneg_left v c.a.le

section
variable [DecidableEq I]

lemma refN {F g : Sc I} (hf : ContDiff ℝ 1 F)
    (hg : ML (vol T) g) (q : ∀ x ∈ T, c.mask x * ‖fderiv ℝ F x‖ ≤ g x) :
    ∃ z, N (vol T) (fun x => F x-z) ≤
      pc I * A * Real.sqrt ((A*B)^Fintype.card I) * N (vol T) g := by
  obtain ⟨z,e⟩ := pc_ref (hf.locallyLipschitz.comp c.L.locallyLipschitz)
    ((c.ml hg).const_smul A) (c.ref_d hf q)
  have k : ML (vol T) (fun x => F x-z) := c.domain.cm (hf.continuous.sub continuous_const)
  have l : N (vol (box I)) (A • (g ∘ c.f)) ≤ A * (Real.sqrt (B^Fintype.card I)* N (vol T) g) := by
    simpa [N,lpNorm_const_smul,Real.norm_eq_abs,abs_of_pos c.a] using
      mul_le_mul_of_nonneg_left (c.n hg) c.a.le
  refine ⟨z,(c.dn k).trans ((mul_le_mul_of_nonneg_left
    (e.trans (mul_le_mul_of_nonneg_left l (pc_nn _))) (Real.sqrt_nonneg _)).trans_eq ?_)⟩
  rw [mul_pow A B,Real.sqrt_mul (pow_nonneg c.a.le _)]
  ring
end

end Bip
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

section
variable [DecidableEq I]

def mean (Ω : Set (V I)) (f : Sc I) := ⨍ x in Ω, f x
def osc (Ω : Set (V I)) (f : Sc I) := N (vol Ω) (fun x => f x - mean Ω f)
end

lemma vs_pos (m : Domain Ω) (ne : Ω.Nonempty) : 0 < vs Ω :=
  ENNReal.toReal_pos (m.op.measure_pos volume ne).ne' m.bd.measure_lt_top.ne

lemma mean_eq (m : Domain Ω) (ne : Ω.Nonempty) : vs Ω * mean Ω f = ∫ x in Ω, f x := by
  rw [mean,setAverage_eq,smul_eq_mul]
  exact mul_inv_cancel_left₀ (vs_pos m ne).ne' _

lemma variance (m : Domain Ω) (ne : Ω.Nonempty) (h : ML (vol Ω) f) (c : ℝ) :
    N (vol Ω) (fun x => f x-c)^2 =
      ((∫ x in Ω, f x^2) - vs Ω * mean Ω f ^ 2) + vs Ω * (mean Ω f-c)^2 := by
  let := m.fin
  have j : ML (vol Ω) (fun _ => c) := memLp_const c
  have e : (fun x => f x-c) = f - (fun _ => c) := rfl
  rw [n2_eq (show ML (vol Ω) (fun x => f x-c) from h.sub j)]
  simp_rw [sub_sq]
  have a := (h.integrable (by norm_num)).const_mul (2*c)
  simp_rw [show ∀ x, 2*f x*c = 2*c*f x from fun x => by ring]
  erw [integral_add (h.integrable_sq.sub a) (integrable_const (c^2)),
    integral_sub h.integrable_sq a,integral_const_mul]
  have k := mean_eq (f:=f) m ne
  unfold vol
  rw [setIntegral_const,smul_eq_mul,← k]
  unfold vs
  ring

lemma osc_sq (m : Domain Ω) (ne : Ω.Nonempty) (h : ML (vol Ω) f) :
    osc Ω f ^ 2 = (∫ x in Ω, f x^2) - vs Ω * mean Ω f ^ 2 := by
  rw [osc,variance m ne h,sub_self];ring

lemma osc_min (m : Domain Ω) (ne : Ω.Nonempty) (h : ML (vol Ω) f) (c : ℝ) :
    osc Ω f ≤ N (vol Ω) (fun x => f x-c) := by
  apply le_of_sq_le_sq _ (nn _ _)
  rw [osc_sq m ne h,variance m ne h]
  exact le_add_of_nonneg_right (mul_nonneg (vs_pos m ne).le (sq_nonneg _))
end

/-! ## Exhaustion by smaller charts -/

section
open Metric
variable {I : Type} [Fintype I] {S T U : Set (V I)}
  {A B C D K r : ℝ} {f : V I → V I}

namespace Bip
variable (c : Bip (box I) T A B)

section
variable [DecidableEq I]

def level (c : Bip (box I) T A B) (r : ℝ) := {x | r < c.mask x}
end

lemma lsub (hr : 0 < r) : c.level r ⊆ T := by
  intro x hx
  by_contra h
  exact (c.maskz h).not_gt (hr.trans hx)
section
variable [DecidableEq I]

lemma lop (r) : IsOpen (c.level r) := isOpen_lt continuous_const c.maskl.continuous
lemma ld (hr : 0 < r) : Domain (c.level r) :=
  ⟨c.lop _,c.domain.bd.subset (c.lsub hr)⟩
end

lemma ln (hr : r < 1) : (c.level r).Nonempty :=
  ⟨c.f 0,show r < _ by rw [c.maskf zbox,gap_eq zbox,norm_zero,sub_zero];exact hr⟩

section
variable [DecidableEq I]

lemma limint {f : Sc I} (h : IntegrableOn f T) :
    Tendsto (fun n => ∫ x in c.level (rad0 n), f x) atTop (𝓝 (∫ x in T, f x)) := by
  have eq : (⋃ n, c.level (rad0 n)) = T := by
    refine Subset.antisymm (iUnion_subset fun n => c.lsub (rp n)) fun x hx => ?_
    obtain ⟨n,hn⟩ := ((tendsto_nhdsWithin_iff.mp rl).1.eventually (gt_mem_nhds (c.maskp hx))).exists
    exact mem_iUnion.mpr ⟨n,hn⟩
  rw [← eq] at h
  conv => rhs;rw [← eq]
  apply tendsto_setIntegral_of_monotone (fun _ => (c.lop _).measurableSet) _ h
  intro i j hij x hx
  have a : rad0 j ≤ rad0 i := by unfold rad0;gcongr
  exact a.trans_lt hx

lemma exhaust {f : Sc I} {D : ℝ} (h : ML (vol T) f) (hd : 0 ≤ D)
    (est : ∀ r, 0 < r → r ≤ 1/2 → osc (c.level r) f ≤ D) :
    osc T f ≤ D := by
  let := c.domain.fin
  have b := c.limint (f:=fun _ => 1) (integrable_const 1)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at b
  have d : Tendsto (fun n => mean (c.level (rad0 n)) f) atTop (𝓝 (mean T f)) := by
    simp only [mean,setAverage_eq,smul_eq_mul]
    exact (b.inv₀ (vs_pos c.domain c.ne).ne').mul (c.limint (h.integrable (by norm_num)))
  apply le_of_sq_le_sq _ hd
  rw [osc_sq c.domain c.ne h]
  apply le_of_tendsto ((c.limint h.integrable_sq).sub (b.mul (d.pow 2)))
  filter_upwards [(tendsto_nhdsWithin_iff.mp rl).1.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
  have k := est _ (rp n) hn.le
  have u := pow_le_pow_left₀ (show 0 ≤ osc (c.level (rad0 n)) f from nn _ _) k 2
  rw [osc_sq (c.ld (rp n)) (c.ln (by linarith)) (h.mono_measure
    (Measure.restrict_mono_set _ (c.lsub (rp n))))] at u
  exact u
end

end Bip
end

section
open Metric
variable {I : Type} [Fintype I] {S T U : Set (V I)}
  {A B C D K r : ℝ} {f : V I → V I}

namespace Bip
variable (c : Bip (box I) T A B)

section
variable [DecidableEq I]

def smaller (hr : 0 < r) (hr' : r < 1) :
    Bip (box I) (c.level r) (A*(1-r)) (B/(1-r)) where
  f x := c.f ((1-r) • x)
  g x := (1-r)⁻¹ • c.g x
  a := mul_pos c.a (sub_pos.mpr hr')
  b := div_pos c.b (sub_pos.mpr hr')
  F := by
    intro x hx
    have e := sub_pos.mpr hr'
    have k : ‖(1-r) • x‖ < 1-r := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos e]
      exact mul_lt_of_lt_one_right e (ibox.mp hx)
    have a := ibox.mpr (k.trans_le (sub_le_self _ hr.le))
    change r < c.mask _
    rw [c.maskf a,gap_eq a];linarith
  G := by
    intro x hx
    change r < c.mask x at hx
    rw [c.maske (c.lsub hr hx)] at hx
    rw [ibox,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sub_pos.mpr hr')),
      inv_mul_lt_iff₀ (sub_pos.mpr hr'),mul_one]
    linarith
  inv := by
    have e := sub_pos.mpr hr'
    constructor
    · intro x hx
      have a : (1-r) • x ∈ box I := by
        rw [ibox,norm_smul,Real.norm_eq_abs,abs_of_pos e]
        exact (mul_lt_of_lt_one_right e (ibox.mp hx)).trans_le (sub_le_self _ hr.le)
      dsimp only
      rw [c.inv.1 a,inv_smul_smul₀ e.ne']
    · intro x hx
      dsimp only
      rw [smul_inv_smul₀ e.ne',c.inv.2 (c.lsub hr hx)]
  L := by
    refine LipschitzWith.of_dist_le_mul fun x y => (c.dist_le _ _).trans_eq ?_
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hr'),Real.coe_toNNReal _
      (mul_pos c.a (sub_pos.mpr hr')).le,mul_assoc]
  R := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sub_pos.mpr hr')),
      Real.coe_toNNReal _ (div_pos c.b (sub_pos.mpr hr')).le,div_eq_inv_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (c.rev.dist_le x y) (inv_pos.mpr (sub_pos.mpr hr')).le

def trim (c : Bip (box I) T A B) (r : ℝ) : Sc I := fun x => max (c.mask x - r) 0
end

lemma small_eq (hr : 0 < r) (hr' : r < 1) {x} (hx : x ∈ c.level r) :
    (1-r)*(c.smaller hr hr').mask x = c.trim r x := by
  have e := sub_pos.mpr hr'
  rw [maske _ hx, trim,max_eq_left (sub_nonneg.mpr (le_of_lt hx)),c.maske (c.lsub hr hx)]
  change (1-r)*(1-‖(1-r)⁻¹ • c.g x‖) = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr e),mul_sub,mul_inv_cancel_left₀ e.ne']
  ring
end Bip
end

section
open Metric
variable {I : Type} [Fintype I] {S T U : Set (V I)}
  {A B C D K r : ℝ} {f : V I → V I}

section
variable [DecidableEq I]

lemma fd_sum (q : Sc I) (x : V I) : ‖fderiv ℝ q x‖ ≤ ∑ i, |pd i q x| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [Real.norm_eq_abs,fd_expand,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (abs_nonneg _)
end

lemma nab {q : Sc I} (h : ML (vol T) q) :
    N (vol T) (fun x => |q x|) = N (vol T) q := by
  apply (sq_eq_sq₀ (nn _ _) (nn _ _)).mp
  rw [n2_eq (show ML (vol T) (fun x => |q x|) from h.abs),n2_eq h]; simp only [sq_abs]

section
variable [DecidableEq I]

def pcs (I : Type) [Fintype I] (A B : ℝ) :=
  pc I * A * Real.sqrt ((A*B)^Fintype.card I) * Fintype.card I
end

namespace Bip
variable (c : Bip (box I) T A B)

section
variable [DecidableEq I]

lemma triml : LipschitzWith B.toNNReal (c.trim r) := by
  simpa using! ((c.maskl.sub (LipschitzWith.const r)).max (LipschitzWith.const 0))
end

lemma trim0 (r) (x) : 0 ≤ c.trim r x := le_max_right _ _
lemma trim1 (hr : 0 < r) (x) : c.trim r x ≤ 1 :=
  max_le ((sub_le_self _ hr.le).trans (c.mask1 _)) zero_le_one
lemma trimz {x} (hx : x ∉ c.level r) : c.trim r x = 0 :=
  max_eq_right (sub_nonpos.mpr (not_lt.mp hx))
section
variable [DecidableEq I]

lemma trimb (hr : 0 < r) : Bdd (vol T) (c.trim r) 1 :=
  ⟨zero_le_one,c.triml.continuous.aestronglyMeasurable,
    .of_forall fun x => by rw [abs_of_nonneg (c.trim0 _ _)];exact c.trim1 hr x⟩
lemma trim_s (hr : 0 < r) : tsupport (c.trim r) ⊆ T := by
  have s : tsupport (c.trim r) ⊆ {x | r ≤ c.mask x} :=
    closure_minimal (fun x hx => show r ≤ c.mask x from le_of_not_gt fun k => hx (c.trimz (x:=x) (r:=r) (not_lt.mpr k.le)))
      (isClosed_le continuous_const c.maskl.continuous)
  intro x hx
  by_contra z
  exact (c.maskz z).not_gt (hr.trans_le (s hx))
lemma trim_c (hr : 0 < r) : HasCompactSupport (c.trim r) :=
  c.domain.bd.isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
    ((c.trim_s hr).trans subset_closure)
end

end Bip
end

section
open Metric
variable {I : Type} [Fintype I] {S T U : Set (V I)}
  {A B C D K r : ℝ} {f : V I → V I}

namespace Bip
variable (c : Bip (box I) T A B)

lemma pcs0 (c : Bip (box I) T A B) : 0 ≤ pcs I A B := by unfold pcs;have := pc_nn I;have := c.a;positivity
section
variable [DecidableEq I]

lemma smooth_pc {q : Sc I} (h : ContDiff ℝ 1 q) (hr : 0 < r) (l : r < 1)
    (e : ∀ i, N (vol T) (c.trim r * pd i q) ≤ C) :
    ∃ z, N (vol (c.level r)) (fun x => q x-z) ≤ pcs I A B * C := by
  let k := 1-r
  have hk : 0 < k := sub_pos.mpr l
  let w := c.smaller hr l
  let u := fun i => c.trim r * pd i q
  have m (i) : ML (vol T) (u i) := (c.trimb hr).mul
    (c.domain.cm (pd_cont h one_ne_zero i))
  let g := fun x => ∑ i, |u i x|
  have a : ML (vol T) g := c.domain.cm (continuous_finsetSum _ fun i _ =>
    (c.triml.continuous.mul (pd_cont h one_ne_zero i)).abs)
  have b : N (vol T) g ≤ Fintype.card I * C := by
    refine (n2_sum (a:=fun i x => |u i x|) (fun i => (m i).abs)).trans ?_
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) fun i _ => (nab (m i)).trans_le (e i)
  have a' := a.mono_measure (Measure.restrict_mono_set _ (c.lsub hr))
  have z : ∀ x ∈ c.level r, w.mask x * ‖fderiv ℝ q x‖ ≤ (k⁻¹ • g) x := by
    intro x hx
    rw [Pi.smul_apply,smul_eq_mul,le_inv_mul_iff₀ hk,← mul_assoc]
    rw [show k * w.mask x = _ from c.small_eq hr l hx]
    refine (mul_le_mul_of_nonneg_left (fd_sum q x) (c.trim0 _ _)).trans_eq ?_
    simp only [g,u,Finset.mul_sum,Pi.mul_apply,abs_mul,abs_of_nonneg (c.trim0 r x)]
  obtain ⟨d,hx⟩ := w.refN h (a'.const_smul _) z
  refine ⟨d,hx.trans ?_⟩
  have b' : N (vol (c.level r)) (k⁻¹ • g) ≤ k⁻¹ * (Fintype.card I*C) := by
    simpa [N,lpNorm_const_smul,Real.norm_eq_abs,abs_of_pos hk] using
      mul_le_mul_of_nonneg_left ((nres a (c.lsub hr)).trans b) (inv_pos.mpr hk).le
  have p := pc_nn I
  have pa := c.a
  refine (mul_le_mul_of_nonneg_left b' (show 0 ≤ pc I * (A*k) * Real.sqrt ((A*k*(B/k))^Fintype.card I)
    by positivity)).trans_eq ?_
  rw [show A*k*(B/k) = A*B by field_simp]
  unfold pcs
  field_simp
end

end Bip
end

/-! ## Poincaré estimates for weak gradients -/

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {S T U : Set (V I)}
  {A B C D K r : ℝ} {f : V I → V I}

namespace Bip
variable (c : Bip (box I) T A B)

lemma pass_pc {q : Sc I} (m : ML (vol T) q) (d : ℕ → ℝ) (hc : 0 ≤ C)
    (l : Tendsto d atTop (𝓝 C))
    (h : ∀ r, 0 < r → ∀ᶠ n in atTop, ∀ i, N (vol T) (c.trim r * pd i (sm T q n)) ≤ d n) :
    osc T q ≤ pcs I A B * C := by
  refine c.exhaust m (mul_nonneg c.pcs0 hc) fun r hr hr' => ?_
  have z := c.lsub hr
  have mf := m.mono_measure (Measure.restrict_mono_set _ z)
  have lm := ((smooth_lim c.domain m).lim.add (l.const_mul (pcs I A B)))
  rw [zero_add] at lm
  apply ge_of_tendsto lm
  filter_upwards [h r hr] with n hn
  have s := (msmooth c.domain m n).of_le (m:=1) (by simp)
  have a := c.domain.cm s.continuous
  obtain ⟨k,hk⟩ := c.smooth_pc s hr (by linarith) hn
  refine (osc_min (c.ld hr) (c.ln (by linarith)) mf k).trans ?_
  have g := a.mono_measure (Measure.restrict_mono_set _ z)
  exact (triangle mf ((c.ld hr).cm (continuous_const (y:=k))) g).trans
    (add_le_add (nres (a.sub m) z) hk)

lemma poincare (c : Bip (box I) T A B) {q : Sc I} {w : V I → V I} (h : HasH1Gradient T q w) :
    osc T q ≤ pcs I A B * N (vol T) w := by
  let d := fun n => N (vol T) w + ∑ i, N (vol T)
    (sm T (fun x => w x i) n - fun x => w x i)
  have l : Tendsto d atTop (𝓝 (N (vol T) w)) := by
    simpa using! (tendsto_const_nhds (x:=N (vol T) w)).add
      (tendsto_finsetSum Finset.univ fun i _ => (smooth_lim c.domain (part h i).d).lim)
  refine c.pass_pc h.1 d (nn _ _) l fun r hr => ?_
  filter_upwards [insets c.domain.op (c.trim_c hr) (c.trim_s hr)] with n hs i
  let f := fun x => w x i
  have u := part h i
  have e : c.trim r * pd i (sm T q n) = c.trim r * sm T f n := by
    ext x
    by_cases hx : x ∈ tsupport (c.trim r)
    · simp only [Pi.mul_apply,u.inn c.domain (hs x hx),f]
    simp [image_eq_zero_of_notMem_tsupport hx]
  rw [e]
  have g := (smooth_lim c.domain u.d).seq n
  have a : N (vol T) (sm T f n) ≤ N (vol T) w + N (vol T) (sm T f n-f) := by
    have k := n2_add ((show ML (vol T) (sm T f n) from g).sub u.d) f
    rw [sub_add_cancel,add_comm] at k
    exact k.trans (add_le_add (nmono u.d h.2.1 (.of_forall fun x => norm_le_pi_norm (w x) i)) le_rfl)
  exact ((c.trimb hr).est g).trans ((one_mul _).trans_le (a.trans
    (add_le_add_right (Finset.single_le_sum
      (f:=fun j => N (vol T) (sm T (fun x => w x j) n - fun x => w x j))
      (fun _ _ => nn _ _) (Finset.mem_univ i)) _)))
end Bip
end

/-! ## Projection onto the closure of compactly supported gradients -/

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

variable {f g : Sc I}

lemma pd_inf (cf : ContDiff ℝ ∞ f) (i) : ContDiff ℝ ∞ (pd i f) :=
  (cf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

lemma pd_swap (cf : ContDiff ℝ ∞ f) (i j) : pd i (pd j f) = pd j (pd i f) := by
  funext x
  have d := (cf.fderiv_right (m:=∞) (by simp)).differentiable (by simp)
  have e (i j) : pd i (pd j f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
    unfold pd
    simp only [fderiv_clm_apply (d x) (differentiableAt_const (Pi.single j 1)),
      Pi.zero_apply,fderiv_fun_const,ContinuousLinearMap.comp_zero,zero_add]
    rfl
  rw [e,e]
  exact (cf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).eq _ _

structure Probe (Ω : Set (V I)) (φ : Sc I) : Prop where
  sm : ContDiff ℝ ∞ φ
  cp : HasCompactSupport φ
  sub : tsupport φ ⊆ Ω
def pairing (Ω : Set (V I)) (φ : Sc I) (i : I) (f : Sc I) := ∫ x in Ω, f x * pd i φ x

variable {φ : Sc I}
lemma Probe.pm (k : Probe Ω φ) (i) : ML (vol Ω) (pd i φ) :=
  pd_m (k.sm.of_le (by simp)) k.cp i
lemma Probe.der (k : Probe Ω φ) (i) : Probe Ω (pd i φ) :=
  ⟨pd_inf k.sm _,(show IsCompact (tsupport φ) from k.cp).of_isClosed_subset
    (isClosed_tsupport _) (pd_supp _ _),(pd_supp _ _).trans k.sub⟩
lemma Probe.sub_pair (k : Probe Ω φ) (i) (a : ML (vol Ω) f) (b : ML (vol Ω) g) :
    pairing Ω φ i (f-g) = pairing Ω φ i f - pairing Ω φ i g := by
  simp only [pairing,Pi.sub_apply,sub_mul]
  exact integral_sub (a.integrable_mul (k.pm i)) (b.integrable_mul (k.pm i))
lemma Probe.add_pair (k : Probe Ω φ) (i) (a : ML (vol Ω) f) (b : ML (vol Ω) g) :
    pairing Ω φ i (f+g) = pairing Ω φ i f + pairing Ω φ i g := by
  simp only [pairing,Pi.add_apply,add_mul]
  exact integral_add (a.integrable_mul (k.pm i)) (b.integrable_mul (k.pm i))

def Curl (Ω : Set (V I)) (y : I → Sc I) :=
  ∀ φ, Probe Ω φ → ∀ i j, pairing Ω φ i (y j) = pairing Ω φ j (y i)

lemma curl {y : I → Sc I} (h : ∀ i, Part Ω i f (y i)) : Curl Ω y := by
  intro φ k i j
  have a (i j) := (h j).w _ ((k.der i).sm.of_le (by simp)) (k.der i).cp (k.der i).sub
  have e := a i j
  rw [pd_swap k.sm j i] at e
  exact neg_injective (e.symm.trans (a j i))
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {φ : Sc I} {y : I → Sc I}

section
variable [DecidableEq I]

abbrev Vec (Ω : Set (V I)) := PiLp 2 (fun _ : I => L (vol Ω) ℝ)

def form (k : Probe Ω φ) (i j : I) : Vec Ω →L[ℝ] ℝ :=
  (innerSL ℝ ((k.pm i).toLp _)).comp (PiLp.proj 2 _ j)

def clSpace (Ω : Set (V I)) : Submodule ℝ (Vec Ω) :=
  ⨅ φ, ⨅ k : Probe Ω φ, ⨅ i, ⨅ j, LinearMap.ker ((form k i j - form k j i).toLinearMap)

lemma form_eq (k : Probe Ω φ) (i j : I) (u : Vec Ω)
    {q : Sc I} (e : ⇑(u j) =ᵐ[vol Ω] q) :
    form k i j u = pairing Ω φ i q := by
  change ⟪(k.pm i).toLp _,u j⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [e,(k.pm i).coeFn_toLp] with x hx ha
  rw [Real.inner_apply,hx,ha,mul_comm]

lemma cl_mem (u : Vec Ω) :
    u ∈ clSpace Ω ↔ ∀ φ (k : Probe Ω φ) i j, form k i j u = form k j i u := by
  simp only [clSpace,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe,
    sub_apply,sub_eq_zero]

lemma cl_closed (Ω : Set (V I)) : IsClosed (clSpace Ω : Set (Vec Ω)) := by
  rw [show (clSpace Ω : Set (Vec Ω)) =
    ⋂ φ, ⋂ k : Probe Ω φ, ⋂ i, ⋂ j, {u | form k i j u = form k j i u} by
      ext u; simp only [SetLike.mem_coe,cl_mem,mem_iInter,Set.mem_ofPred_eq]]
  exact isClosed_iInter fun _ => isClosed_iInter fun k => isClosed_iInter fun i =>
    isClosed_iInter fun j => isClosed_eq (form k i j).continuous (form k j i).continuous

def vec (m : ∀ i, ML (vol Ω) (y i)) : Vec Ω := WithLp.toLp 2 (fun i => (m i).toLp _)
end

lemma vec_eq (m : ∀ i, ML (vol Ω) (y i)) (i) :
    ⇑(vec m i) =ᵐ[vol Ω] y i := (m i).coeFn_toLp
section
variable [DecidableEq I]

lemma grad_mem (d : Domain Ω) (k : Probe Ω φ) : vec k.pm ∈ clSpace Ω := by
  have a : Curl Ω (fun i => pd i φ) :=
    curl (fun i => part_lip d (d.loc ((k.sm.of_le (m:=1) (by simp)).locallyLipschitz)) i)
  apply (cl_mem _).mpr
  intro ψ h i j
  rw [form_eq h _ _ _ (vec_eq k.pm j),form_eq h _ _ _ (vec_eq k.pm i)]
  exact a ψ h i j
end
end

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

variable {φ : Sc I} {y : I → Sc I}

def ncurl (I : Type) [Fintype I] := Real.sqrt (Fintype.card I)
lemma nc0 (I : Type) [Fintype I] : 0 ≤ ncurl I := Real.sqrt_nonneg _

lemma project (d : Domain Ω) (m : ∀ i, ML (vol Ω) (y i)) {C : ℝ}
    (hc : 0 ≤ C) (h : ∀ i, N (vol Ω) (y i) ≤ C) :
    ∃ w : I → Sc I, (∀ i, ML (vol Ω) (w i)) ∧ (∀ i, N (vol Ω) (w i) ≤ ncurl I * C) ∧
      Curl Ω w ∧ ∀ φ, Probe Ω φ → ∑ i, pairing Ω φ i (w i) = ∑ i, pairing Ω φ i (y i) := by
  have : CompleteSpace (clSpace Ω) := (cl_closed Ω).completeSpace_coe
  let z := vec m
  let u := (clSpace Ω).starProjection z
  have a : ‖z‖ ≤ ncurl I * C := by
    apply le_of_sq_le_sq _ (mul_nonneg (nc0 _) hc)
    rw [PiLp.norm_sq_eq_of_L2,mul_pow,ncurl,Real.sq_sqrt (by positivity)]
    refine le_trans (b:=∑ _i : I, C^2) (Finset.sum_le_sum fun i _ => ?_) (by simp)
    exact pow_le_pow_left₀ (norm_nonneg _) ((nm (m i)).trans_le (h i)) 2
  refine ⟨fun i => ⇑(u i),fun i => Lp.memLp _,fun i => ?_,?_,?_⟩
  · rw [nlp]
    exact (PiLp.norm_apply_le u i).trans (((clSpace Ω).norm_starProjection_apply_le z).trans a)
  · intro φ k i j
    rw [← form_eq k i j u EventuallyEq.rfl,← form_eq k j i u EventuallyEq.rfl]
    exact (cl_mem u).mp ((clSpace Ω).starProjection_apply_mem z) φ k i j
  intro φ k
  have g : ⟪vec k.pm,z-u⟫ = 0 :=
    ((clSpace Ω).mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal z)
      _ (grad_mem d k)
  rw [inner_sub_right,PiLp.inner_apply,PiLp.inner_apply] at g
  refine Eq.trans ?_ ((sub_eq_zero.mp g).symm.trans ?_)
  · exact Finset.sum_congr rfl fun i _ => (form_eq k i i u EventuallyEq.rfl).symm
  · exact Finset.sum_congr rfl fun i _ => form_eq k i i z (vec_eq m i)
end

/-! ## Stress potentials and the harmonic remainder -/

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

section
variable [DecidableEq I]

def rot (v : Field I) (i : I) : Sc I := fun x => (v x).1.1 i
def mat (v : Field I) (i j : I) : Sc I := fun x => (v x).2.1 i j
def energy (Ω : Set (V I)) (v : Field I) := N (vol Ω) (str I ∘ v)
def td (v : Field I) : Sc I := fun x => ∑ i, mat v i i x
def source (v : Field I) (i j : I) := (mat v i j + mat v j i) - if j = i then td v else 0
end

variable {v : Field I}

section
variable [DecidableEq I]

lemma rowp (h : H Ω v) (i j) : Part Ω j (rot v i) (mat v i j) := part (h.2 i) j
lemma mm (h : H Ω v) (i j) : ML (vol Ω) (mat v i j) := (rowp h i j).d
lemma mt (h : H Ω v) : ML (vol Ω) (td v) :=
  memLp_finsetSum _ (fun i _ => mm h i i)
lemma ms (h : H Ω v) (i j) : ML (vol Ω) (source v i j) := by
  apply ((mm h i j).add (mm h j i)).sub
  split
  · exact mt h
  · exact MemLp.zero
end

lemma mcoord (x : J I) (i j : I) : |x.2.1 i j| ≤ ‖x‖ :=
  (norm_le_pi_norm (x.2.1 i) j).trans ((norm_le_pi_norm x.2.1 i).trans
    ((norm_fst_le x.2).trans (norm_snd_le x)))

section
variable [DecidableEq I]

lemma em (h : H Ω v) (i j) :
    N (vol Ω) (mat v i j + mat v j i) ≤ 2*energy Ω v := by
  have u := mc (str I) (hm h)
  have e := nmono ((mm h i j).add (mm h j i)) (u.const_smul (2:ℝ)) (.of_forall (fun x => by
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      Real.norm_eq_abs,Pi.add_apply]
    have b : |(mat v i j x + mat v j i x)/2| ≤ ‖str I (v x)‖ := mcoord (str I (v x)) i j
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at b
    change _ ≤ 2 * ‖str I (v x)‖
    linarith))
  simpa [N,lpNorm_const_smul,energy] using e
end
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {v : Field I}

lemma e0 (Ω : Set (V I)) (v : Field I) : 0 ≤ energy Ω v := nn _ _

section
variable [DecidableEq I]

lemma tsz (h : H Ω v) : N (vol Ω) (td v) ≤ Fintype.card I * energy Ω v := by
  apply (n2_sum (fun i => mm h i i)).trans
  refine (Finset.sum_le_sum (g:=fun _ => energy Ω v) (fun i _ => ?_)).trans_eq (by simp)
  refine nmono (mm h i i) (mc (str I) (hm h)) (.of_forall fun x => ?_)
  have e : (str I (v x)).2.1 i i = mat v i i x := by
    change ((mat v i i x + mat v i i x) / 2) = _;ring
  rw [Real.norm_eq_abs,← e]
  exact mcoord _ i i

lemma ssz (h : H Ω v) (i j) :
    N (vol Ω) (source v i j) ≤ (2+Fintype.card I)*energy Ω v := by
  unfold source
  rw [add_mul]
  split
  · exact (nsub ((mm h i j).add (mm h j i)) (mt h)).trans (add_le_add (em h i j) (tsz h))
  rw [sub_zero]
  exact (em h i j).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (e0 _ _)))

lemma source_div (h : H Ω v) (i) {φ : Sc I} (k : Probe Ω φ) :
    ∑ j, pairing Ω φ j (source v i j) = ∑ j, pairing Ω φ j (mat v i j) := by
  have a (j) : pairing Ω φ j (source v i j) =
      pairing Ω φ j (mat v i j) + pairing Ω φ i (mat v j j) -
        if j = i then pairing Ω φ i (td v) else 0 := by
    unfold source
    have e := curl (rowp h j) φ k j i
    by_cases hij : j = i
    · subst j
      rw [if_pos rfl,if_pos rfl,k.sub_pair i ((mm h i i).add (mm h i i)) (mt h),
        k.add_pair i (mm h i i) (mm h i i)]
    rw [if_neg hij,if_neg hij,sub_zero,sub_zero,k.add_pair j (mm h i j) (mm h j i),e]
  simp_rw [a]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',
    if_pos (Finset.mem_univ i)]
  have b : pairing Ω φ i (td v) = ∑ j, pairing Ω φ i (mat v j j) := by
    simp only [pairing,td,Finset.sum_mul]
    exact integral_finsetSum _ fun j _ => (mm h j j).integrable_mul (k.pm i)
  rw [b,add_sub_cancel_right]
end
end

/-! ## Interior equations for the mollified remainder -/

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

variable {v : Field I}

abbrev Table (I : Type) := I → I → Sc I
structure Harm (Ω : Set (V I)) (y : Table I) : Prop where
  m : ∀ i j, ML (vol Ω) (y i j)
  curl : ∀ i, Curl Ω (y i)
  div : ∀ i φ, Probe Ω φ → ∑ j, pairing Ω φ j (y i j) = 0

def kproj (I : Type) [Fintype I] := ncurl I * (2+Fintype.card I)
lemma kproj0 (I : Type) [Fintype I] : 0 ≤ kproj I := by unfold kproj ncurl;positivity

lemma harmonic (d : Domain Ω) (hv : H Ω v) :
    ∃ y : Table I, Harm Ω y ∧
      (∀ i j, N (vol Ω) (mat v i j - y i j) ≤ kproj I*energy Ω v) ∧
      (∀ i j, N (vol Ω) (y i j + y j i) ≤ (2+2*kproj I)*energy Ω v) := by
  choose w m n cu di using fun i => project d (ms hv i)
    (mul_nonneg (by positivity) (e0 Ω v)) (ssz hv i)
  let y : Table I := fun i j => mat v i j - w i j
  have e (i j) : N (vol Ω) (w i j) ≤ kproj I*energy Ω v := by
    rw [kproj,mul_assoc]
    exact n i j
  refine ⟨y,⟨fun i j => (mm hv i j).sub (m i j),?_,?_⟩,?_,?_⟩
  · intro i φ k j l
    unfold y
    rw [k.sub_pair _ (mm hv i l) (m i l),
      k.sub_pair _ (mm hv i j) (m i j),curl (rowp hv i) _ k j l,cu i _ k j l]
  · intro i φ k
    simp only [y,k.sub_pair _ (mm hv _ _) (m i _),Finset.sum_sub_distrib,di i φ k,
      source_div hv i k,sub_self]
  · intro i j
    unfold y;rw [sub_sub_cancel]
    exact e i j
  · intro i j
    rw [show y i j + y j i = (mat v i j + mat v j i) - (w i j + w j i) by unfold y;abel]
    refine (nsub ((mm hv i j).add (mm hv j i)) ((m i j).add (m j i))).trans
      ((add_le_add (em hv i j) ((n2_add (m i j) _).trans (add_le_add (e i j) (e j i)))).trans_eq ?_)
    ring
end

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

lemma kprobe (m : Domain Ω) {n x} (h : Inset Ω n x) :
    ∃ φ, Probe Ω φ ∧ ∀ f : Sc I, ML (vol Ω) f →
      ∀ i, pd i (sm Ω f n) x = -pairing Ω φ i f := by
  let κ := kernel I n
  have k : Kernel κ := (ker I n).1
  let φ := fun y => κ (x-y)
  have hh : HasCompactSupport φ := k.cs.comp_homeomorph (Homeomorph.subLeft x)
  have hs : tsupport φ ⊆ Ω := by
    intro y hy
    have hxy : x-y ∈ tsupport κ := tsupport_comp_subset_preimage κ
      (show Continuous (fun y => x-y) by fun_prop) hy
    simpa using h (x-y) hxy
  refine ⟨φ,⟨k.sm.comp (contDiff_const.sub contDiff_id),hh,hs⟩,fun f hf i => ?_⟩
  have he (y : V I) : pd i φ y = -pd i κ (x-y) := by
    have hv := ((k.sm.differentiable (by simp)) (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)
    unfold pd φ
    simp [show fderiv ℝ (fun y => κ (x-y)) y = _ from hv.fderiv]
  simp only [pairing,he,mul_neg,integral_neg,neg_neg]
  exact (moll_diff m hf k _ _).trans (moll_exp m _ _ _)

def lap (f : Sc I) (x : V I) := ∑ i, pd i (pd i f) x
def shearM (y : Table I) (i j : I) := y i j + y j i
def my (Ω : Set (V I)) (y : Table I) (n : ℕ) : Table I := fun i j => sm Ω (y i j) n

namespace Harm
variable {y : Table I} {n : ℕ} {x : V I}

lemma curlm (a : Harm Ω y) (m : Domain Ω) (h : Inset Ω n x) (i j l) :
    pd j (my Ω y n i l) x = pd l (my Ω y n i j) x := by
  obtain ⟨φ,k,e⟩ := kprobe m h
  rw [my,my,e _ (a.m i l),e _ (a.m i j),a.curl i φ k j l]
lemma divm (a : Harm Ω y) (m : Domain Ω) (h : Inset Ω n x) (i) :
    ∑ j, pd j (my Ω y n i j) x = 0 := by
  obtain ⟨φ,k,e⟩ := kprobe m h
  simp only [my,e _ (a.m _ _),Finset.sum_neg_distrib,a.div i φ k,neg_zero]

lemma smm (a : Harm Ω y) (m : Domain Ω) (i j) : ContDiff ℝ ∞ (my Ω y n i j) :=
  msmooth m (a.m i j) _

lemma lapm (a : Harm Ω y) (m : Domain Ω)
    (h : ∀ᶠ z in 𝓝 x, Inset Ω n z) (i j) : lap (my Ω y n i j) x = 0 := by
  have e : (fun z => ∑ l, pd l (my Ω y n i l) z) =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
    h.mono fun _ hz => a.divm m hz i
  have b := e.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_fun_sum (A:=fun l => pd l (my Ω y n i l)) (fun l _ =>
    (pd_inf (a.smm m _ _) _).differentiable (by simp) x), fderiv_const_apply] at b
  have k := congrArg (fun L : V I →L[ℝ] ℝ => L (Pi.single j 1)) b
  simp only [sum_apply, zero_apply] at k
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) k
  have r : pd l (my Ω y n i j) =ᶠ[𝓝 x] pd j (my Ω y n i l) :=
    h.mono fun _ hz => a.curlm m hz _ _ _
  rw [show pd l (pd l (my Ω y n i j)) x = pd l (pd j (my Ω y n i l)) x from
    congrArg (fun L : V I →L[ℝ] ℝ => L (Pi.single l 1)) r.fderiv_eq,
    pd_swap (a.smm m i l) l j]
  rfl
end Harm
end

/-! ## A weighted Caccioppoli estimate -/

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

variable {f g : Sc I}

def bil (f g : Sc I) (x : V I) := ∑ i, pd i f x * pd i g x
lemma green (m : Domain Ω) (h : ContDiff ℝ ∞ f)
    (l : LocallyLipschitz g) (k : HasCompactSupport g) (s : tsupport g ⊆ Ω)
    (a : ∀ x ∈ tsupport g, lap f x = 0) :
    IntegrableOn (bil f g) Ω ∧ (∫ x in Ω, bil f g x) = 0 := by
  have c (i) := m.loc ((pd_inf h i).of_le (m:=1) (by simp)).locallyLipschitz
  have b (i) (_ : i ∈ Finset.univ) :
      Integrable (fun x => pd i f x * pd i g x) (vol Ω) :=
    (m.i (c i)).integrable_mul (m.dm (m.loc l) i)
  have d (i) (_ : i ∈ Finset.univ) :
      Integrable (fun x => pd i (pd i f) x * g x) (vol Ω) :=
    (m.dm (c i) i).integrable_mul (m.cm l.continuous)
  refine ⟨integrable_finsetSum _ b,?_⟩
  unfold bil
  erw [integral_finsetSum _ b]
  simp_rw [vol,ibpl m (c _) l k s,Finset.sum_neg_distrib]
  erw [← integral_finsetSum _ d]
  rw [neg_eq_zero]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  rw [← Finset.sum_mul]
  by_cases hx : x ∈ tsupport g
  · exact mul_eq_zero_of_left (a x hx) _
  exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hx)

def sqTest (g f : Sc I) := g*(g*f)

lemma ca_pt {x : V I} {B : ℝ} (h : DifferentiableAt ℝ f x)
    (k : DifferentiableAt ℝ g x) (b : ∀ j, |pd j g x| ≤ B) (i) :
    (g x * pd i f x)^2 ≤
      2 * bil f (sqTest g f) x + 4*(Fintype.card I:ℝ) * B^2 * f x^2 := by
  refine (Finset.single_le_sum (f:=fun j => (g x*pd j f x)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans ?_
  have l (j : I) : (g x*pd j f x)^2 ≤ 2 * (pd j f x * pd j (sqTest g f) x) +
      4 * B^2 * f x^2 := by
    have e : pd j (sqTest g f) x = g x*(g x*pd j f x+f x*pd j g x)+g x*f x*pd j g x := by
      unfold sqTest pd
      rw [(k.hasFDerivAt.mul (k.hasFDerivAt.mul h.hasFDerivAt)).fderiv]
      rfl
    rw [e]
    have r := sq_le_sq.mpr ((b j).trans (le_abs_self _))
    linarith only [sq_nonneg (g x*pd j f x+2*f x*pd j g x),
      mul_le_mul_of_nonneg_right r (sq_nonneg (f x))]
  refine (Finset.sum_le_sum (s:=Finset.univ) fun j _ => l j).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,bil]
  ring
end

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

variable {f g : Sc I}

def ca (I : Type) [Fintype I] (B : ℝ) := 2*ncurl I*B
lemma ca0 {B : ℝ} (I : Type) [Fintype I] (h : 0 < B) : 0 ≤ ca I B := by
  unfold ca ncurl;positivity

lemma caccioppoli (m : Domain Ω) {B : ℝ} (hb : 0 < B) (h : ContDiff ℝ ∞ f)
    (l : LipschitzWith B.toNNReal g) (k : HasCompactSupport g) (s : tsupport g ⊆ Ω)
    (a : ∀ x ∈ tsupport g, lap f x = 0) (i) :
    N (vol Ω) (g * pd i f) ≤ ca I B * N (vol Ω) f := by
  have e : tsupport (sqTest g f) ⊆ tsupport g := closure_mono (by
    intro x hx z
    exact hx (by simp [sqTest,z]))
  have ll := l.locallyLipschitz
  have b := green m h (lmull ll (lmull ll (h.of_le (m:=1) (by simp)).locallyLipschitz))
    k.mul_right (e.trans s) (fun x hx => a x (e hx))
  have d := m.cm (l.continuous.mul (pd_cont h (by simp) i))
  have u := m.cm h.continuous
  have w := integral_mono_ae d.integrable_sq ((b.1.const_mul 2).add
    (u.integrable_sq.const_mul (4*(Fintype.card I:ℝ)*B^2))) (by
      filter_upwards [ae_restrict_of_ae l.ae_differentiableAt] with x hx
      exact ca_pt (h.differentiable (by simp) x) hx
        (fun j => by simpa [hb.le] using lpd l j x) i)
  erw [integral_add (b.1.const_mul _) (u.integrable_sq.const_mul _),
    integral_const_mul,integral_const_mul,b.2,mul_zero,zero_add] at w
  apply le_of_sq_le_sq _ (mul_nonneg (ca0 _ hb) (nn _ _))
  rw [n2_eq (show ML (vol Ω) (g*pd i f) from d),mul_pow,n2_eq u,ca,ncurl,
    mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  norm_num
  exact w

lemma in_nhds (m : Domain Ω) {g : Sc I} (k : HasCompactSupport g)
    (s : tsupport g ⊆ Ω) :
    ∀ᶠ n in atTop, ∀ x ∈ tsupport g, ∀ᶠ z in 𝓝 x, Inset Ω n z := by
  obtain ⟨r,hr,l⟩ := IsCompact.exists_cthickening_subset_open k m.op s
  filter_upwards [insets m.op ((show IsCompact (tsupport g) from k).cthickening (r:=r)) l]
    with n hn x hx
  filter_upwards [ball_mem_nhds x hr] with y hy
  exact hn _ (mem_cthickening_of_dist_le _ _ _ _ hx (mem_ball.mp hy).le)
end

/-! ## From symmetric to full derivatives of the harmonic remainder -/

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

lemma lap_sum {f g : Sc I} (h : ContDiff ℝ ∞ f) (k : ContDiff ℝ ∞ g) (x) :
    lap (f+g) x = lap f x + lap g x := by
  have d {v : Sc I} (a : ContDiff ℝ ∞ v) := a.differentiable (by simp)
  simp only [lap,pd_add (d h) (d k),pd_add (d (pd_inf h _)) (d (pd_inf k _)),
    Pi.add_apply,Finset.sum_add_distrib]

namespace Harm
variable {y : Table I} {n : ℕ} {x : V I}

lemma sy (a : Harm Ω y) (m : Domain Ω) (i j) :
    ContDiff ℝ ∞ (shearM (my Ω y n) i j) :=
  (a.smm m i j).add (a.smm m j i)
lemma sy_lap (a : Harm Ω y) (m : Domain Ω)
    (h : ∀ᶠ z in 𝓝 x, Inset Ω n z) (i j) :
    lap (shearM (my Ω y n) i j) x = 0 := by
  rw [shearM,lap_sum (a.smm m i j) (a.smm m j i),a.lapm m h,a.lapm m h,add_zero]

lemma sy_d (a : Harm Ω y) (m : Domain Ω) (h : Inset Ω n x) (i j l) :
    pd l (my Ω y n i j) x + pd l (my Ω y n i j) x =
    pd j (shearM (my Ω y n) i l) x + pd l (shearM (my Ω y n) i j) x -
    pd i (shearM (my Ω y n) j l) x := by
  have d (i j) := (a.smm (n:=n) m i j).differentiable (by simp)
  simp only [shearM,pd_add (d _ _) (d _ _),Pi.add_apply]
  rw [a.curlm m h i j l,a.curlm m h l j i,a.curlm m h j l i]
  ring

lemma sy_lim (a : Harm Ω y) (m : Domain Ω) (i j) :
    Cvg (vol Ω) (fun n => shearM (my Ω y n) i j) (shearM y i j) :=
  (smooth_lim m (a.m i j)).add (smooth_lim m (a.m j i))
end Harm
end

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {S T U : Set (V I)}
  {A B C D K r : ℝ} {f : V I → V I}

namespace Bip
variable (c : Bip (box I) T A B)

lemma harm_n (hr : 0 < r) {y : Table I} (h : Harm T y) {n : ℕ}
    (e : ∀ x ∈ tsupport (c.trim r), ∀ᶠ z in 𝓝 x, Inset T n z)
    (b : ∀ i j, N (vol T) (shearM (my T y n) i j) ≤ C) (i j l) :
    N (vol T) (c.trim r * pd l (my T y n i j)) ≤ 3 * ca I B * C := by
  have m := c.domain
  let a := my T y n
  let t := fun i j l => c.trim r * pd l (shearM a i j)
  have it (i j l) : ML (vol T) (t i j l) :=
    m.cm (c.triml.continuous.mul (pd_cont (h.sy m i j) (by simp) l))
  have ip : ML (vol T) (c.trim r * pd l (a i j)) := m.cm (c.triml.continuous.mul (pd_cont (h.smm (n:=n) m i j) (by simp) l))
  have z (i j l) : N (vol T) (t i j l) ≤ ca I B * C :=
    (caccioppoli m c.b (h.sy m i j) c.triml (c.trim_c hr) (c.trim_s hr)
      (fun x hx => h.sy_lap m (e x hx) i j) l).trans
        (mul_le_mul_of_nonneg_left (b i j) (ca0 _ c.b))
  refine (nmono (show ML (vol T) (c.trim r * pd l (a i j)) from ip)
    (((it i l j).add (it i j l)).sub (it j l i)) ?_).trans ?_
  · filter_upwards with x
    by_cases hx : x ∈ tsupport (c.trim r)
    · simp only [t,a,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,← mul_add,← mul_sub,
        ← h.sy_d m (mem_of_mem_nhds (e x hx))]
      rw [mul_add]
      simp only [Real.norm_eq_abs,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    simp [t,image_eq_zero_of_notMem_tsupport hx]
  · exact (nsub ((it i l j).add (it i j l)) (it j l i)).trans
      ((add_le_add ((n2_add (it i l j) _).trans (add_le_add (z i l j) (z i j l))) (z j l i)).trans_eq (by ring))
end Bip
end

/-! ## Korn estimates modulo constant matrices -/

section
open Metric
variable {I : Type} [Fintype I] {S T U : Set (V I)}
  {A B C D K r : ℝ} {f : V I → V I}

namespace Bip
variable (c : Bip (box I) T A B)

section
variable [DecidableEq I]

lemma harm_osc (c : Bip (box I) T A B) {y : Table I} (h : Harm T y)
    (hc : 0 ≤ C) (b : ∀ i j, N (vol T) (shearM y i j) ≤ C) (i j) :
    osc T (y i j) ≤ pcs I A B * (3 * ca I B * C) := by
  have e := tendsto_nhdsWithin_iff.mp rl |>.1
  have l := ((e.const_add C).const_mul (3*ca I B)).const_mul (pcs I A B)
  rw [add_zero] at l
  apply ge_of_tendsto l
  filter_upwards with k
  have n : 0 ≤ 3*ca I B*(C+rad0 k) :=
    mul_nonneg (mul_nonneg (by norm_num) (ca0 _ c.b)) (add_nonneg hc (rp k).le)
  refine c.pass_pc (h.m i j) _ n tendsto_const_nhds fun r hr => ?_
  have u : ∀ᶠ n in atTop, ∀ i j, N (vol T) (shearM (my T y n) i j) ≤ C+rad0 k :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (h.sy_lim c.domain i j).norm.eventually_le_const ((b i j).trans_lt (lt_add_of_pos_right _ (rp k)))
  filter_upwards [u,in_nhds c.domain (c.trim_c hr) (c.trim_s hr)] with n hn e
  exact fun l => c.harm_n hr h e hn i j l
end

end Bip

section
variable [DecidableEq I]

def kk (I : Type) [Fintype I] (A B : ℝ) :=
  kproj I + pcs I A B * (3 * ca I B * (2+2*kproj I))
end

lemma kk0 (c : Bip (box I) T A B) : 0 ≤ kk I A B := by
  have := kproj0 I
  have := c.pcs0
  have := ca0 I c.b
  unfold kk;positivity

section
variable [DecidableEq I]

lemma Bip.korn (c : Bip (box I) T A B) {v : Field I} (h : H T v) :
    ∃ Q : M I, ∀ i j, N (vol T) (fun x => mat v i j x-Q i j) ≤ kk I A B * energy T v := by
  obtain ⟨y,a,b,g⟩ := harmonic c.domain h
  let := c.domain.fin
  refine ⟨fun i j => mean T (y i j),fun i j => ?_⟩
  have d := c.harm_osc a (mul_nonneg (add_nonneg (by norm_num)
    (mul_nonneg (by norm_num) (kproj0 I))) (e0 T v)) g i j
  let u := fun _ : V I => mean T (y i j)
  have e : (fun x => mat v i j x - mean T (y i j)) =
      (mat v i j-y i j)+(y i j-u) := by funext x;simp [u]
  rw [e]
  refine (n2_add ((mm h i j).sub (a.m i j)) _).trans ((add_le_add (b i j) d).trans_eq ?_)
  unfold kk;ring
end
end

/-! ## Fixing the constant matrix by local value estimates -/

section
open Metric
variable {I : Type} [Fintype I] {S T U : Set (V I)}
  {A B C D K r : ℝ} {f : V I → V I}

section
variable [DecidableEq I]

def kc (I : Type) [Fintype I] (A B : ℝ) := 4*(A*B)^Fintype.card I * 2^Fintype.card I
end

namespace Bip
variable (c : Bip (box I) T A B)
lemma kc0 (c : Bip (box I) T A B) : 0 ≤ kc I A B := by
  have := c.a;have := c.b;unfold kc;positivity

section
variable [DecidableEq I]

lemma mass : vs T ≤ kc I A B * ∫ x in T, c.trim (1/4) x := by
  let q := c.trim (1/4)
  have a := c.a
  have i : IntegrableOn q T := c_int c.triml.continuous c.domain.bd
  have k : IntegrableOn (q ∘ c.f) (box I) := c_int (c.triml.continuous.comp c.L.continuous) bbox
  let W := ball (0:V I) (1/2)
  have l : W ⊆ box I := ball_subset_ball (by norm_num)
  have h : (∫ _x in W, (1/4:ℝ)) ≤ B^Fintype.card I * ∫ x in T, q x := by
    refine le_trans ?_ ((setIntegral_mono_set k (.of_forall fun x => c.trim0 _ _)
      (.of_forall l)).trans (c.int i (c.trim0 _)))
    apply setIntegral_mono_on (c_int continuous_const isBounded_ball) (k.mono_set l)
      measurableSet_ball
    intro x hx
    rw [Function.comp_apply]
    unfold q trim
    rw [c.maskf (l hx),gap_eq (l hx)]
    exact le_max_of_le_left (by linarith [mem_ball_zero_iff.mp hx])
  rw [setIntegral_const,smul_eq_mul,show volume.real W = 1 by
    simpa [vs,W] using vol_ball (0:V I) (by norm_num : 0 < (1/2:ℝ))] at h
  have b := vs_image c.a c.L bbox
  rw [c.image,show vs (box I) = 2^Fintype.card I by simpa [box] using vol_ball (0:V I) one_pos] at b
  refine b.trans ?_
  unfold kc
  rw [mul_pow]
  change _ ≤ _ * ∫ x in T, q x
  linarith only [mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ A^Fintype.card I*2^Fintype.card I)]
end

end Bip
end

section
open Metric
variable {I : Type} [Fintype I] {S T U : Set (V I)}
  {A B C D K r : ℝ} {f : V I → V I}

lemma nv (m : Domain T) (a : ℝ) :
    N (vol T) (fun _ => a) = Real.sqrt (vs T) * |a| := by
  let := m.fin
  apply (sq_eq_sq₀ (nn _ _) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))).mp
  rw [n2_eq (memLp_const a),vol,setIntegral_const,smul_eq_mul,mul_pow,sq_abs,
    Real.sq_sqrt (show 0 ≤ vs T from measureReal_nonneg)]
  rfl

lemma nbd1 (m : Domain T) {q : Sc I} (h : Bdd (vol T) q C) :
    ML (vol T) q ∧ N (vol T) q ≤ C * Real.sqrt (vs T) := by
  let := m.fin
  have e := memLp_const (1:ℝ) (μ:=vol T) (p:=2)
  have k := h.mul e
  have l := h.est e
  rw [nv m 1,abs_one,mul_one] at l
  change ML (vol T) (q*1) at k
  change N (vol T) (q*1) ≤ _ at l
  rw [mul_one] at k l
  exact ⟨k,l⟩

section
variable [DecidableEq I]

lemma Bip.constK (c : Bip (box I) T A B) {i} {f g : Sc I} (u : Part T i f g) (z : ℝ) :
    N (vol T) (fun _ => z) ≤ kc I A B * (N (vol T) (fun x => g x-z)+ B*N (vol T) f) := by
  let := c.domain.fin
  let q := c.trim (1/4)
  have a := nbd1 c.domain (c.trimb (by norm_num : (0:ℝ)<1/4))
  have b : Bdd (vol T) (pd i q) B := by
    simpa [q,c.b.le] using! lbd (Ω:=T) (c.triml (r:=1/4)) i
  have l := nbd1 c.domain b
  have d := u.ibp c.domain c.triml.locallyLipschitz (c.trim_c (by norm_num : (0:ℝ)<1/4))
    (c.trim_s (by norm_num))
  have v : ML (vol T) (fun x => g x-z) := u.d.sub (memLp_const z)
  have j : z * (∫ x in T, q x) = -(∫ x in T, f x * pd i q x) - ∫ x in T, (g x-z)*q x := by
    simp only [sub_mul]
    erw [integral_sub (u.d.integrable_mul a.1) ((memLp_const z (p:=2)).integrable_mul a.1),
      integral_const_mul]
    unfold q;rw [d];simp only [vol,Pi.mul_apply];ring
  rw [nv c.domain]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr (vs_pos c.domain c.ne))
  rw [mul_right_comm,← _root_.sq,Real.sq_sqrt (vs_pos c.domain c.ne).le,mul_assoc]
  refine (mul_le_mul_of_nonneg_right c.mass (abs_nonneg _)).trans ?_
  rw [mul_assoc _ _ |z|,mul_comm _ |z|,← abs_of_nonneg (show 0 ≤ ∫ x in T, q x from
    integral_nonneg (fun x => c.trim0 _ x)),← abs_mul,j]
  apply mul_le_mul_of_nonneg_left _ c.kc0
  refine (abs_sub _ _).trans ?_
  rw [abs_neg,add_mul,add_comm]
  have y := (n2_mul u.m l.1).trans (mul_le_mul_of_nonneg_left l.2 (nn _ _))
  exact add_le_add ((n2_mul v a.1).trans (mul_le_mul_of_nonneg_left
    (a.2.trans_eq (one_mul _)) (nn _ _))) (y.trans_eq (by ring))
end
end

section
open Metric
variable {I : Type} [Fintype I] {S T U : Set (V I)}
  {A B C D K r : ℝ} {f : V I → V I}

lemma unscale (ha : 0 < A) (hr : 0 < r) :
    kk I (A*r) (A/r) = kk I A A ∧ kc I (A*r) (A/r) = kc I A A := by
  unfold kk pcs ca kc
  rw [show A*r*(A/r) = A*A by field_simp]
  exact ⟨by field_simp,rfl⟩

section
variable [DecidableEq I]

def ks (I : Type) [Fintype I] (A : ℝ) := kk I A A + kc I A A * (kk I A A + A)
lemma ks0 (I : Type) [Fintype I] (h : 0 < A) :
    0 ≤ kk I A A ∧ 0 ≤ ks I A := by
  unfold ks kk kc pcs ca kproj ncurl
  have := pc_nn I
  constructor <;> positivity

lemma rc (v : Field I) (T : Set (V I)) (h : H T v) (i) :
    N (vol T) (rot v i) ≤ energy T v :=
  nmono (h.2 i).1 (mc (str I) (hm h)) (.of_forall fun x =>
    (norm_le_pi_norm (v x).1.1 i).trans ((norm_fst_le (v x).1).trans
      (norm_fst_le (str I (v x)))))

lemma Bip.scaled (c : Bip (box I) T (A*r) (A/r)) (ha : 0 < A)
    (hr : 0 < r) (h1 : r ≤ 1) {v : Field I} (h : H T v) (i j) :
    r*N (vol T) (mat v i j) ≤ ks I A*energy T v := by
  obtain ⟨Q,k⟩ := c.korn h
  let z := fun _ : V I => Q i j
  have e := k i j
  have u := c.constK (rowp h i j) (Q i j)
  rw [(unscale (I:=I) ha hr).1] at e
  rw [(unscale (I:=I) ha hr).2] at u
  have b : 0 ≤ kc I A A := (unscale (I:=I) ha hr).2 ▸ c.kc0
  have l : ML (vol T) z := c.domain.cm continuous_const
  have m := n2_add ((mm h i j).sub l) z
  rw [sub_add_cancel] at m
  have t := m.trans (add_le_add e (u.trans (mul_le_mul_of_nonneg_left
    (add_le_add e (mul_le_mul_of_nonneg_left (rc _ T h i) c.b.le)) b)))
  refine (mul_le_mul_of_nonneg_left t hr.le).trans ?_
  have y := kk0 c
  rw [(unscale (I:=I) ha hr).1] at y
  have hl := mul_le_of_le_one_left (mul_nonneg y (e0 T v)) h1
  unfold ks
  rw [mul_add r, mul_left_comm r (kc I A A), mul_add r,← mul_assoc r (A/r),
    mul_div_cancel₀ A hr.ne']
  linarith only [hl,mul_le_mul_of_nonneg_left hl b]
end
end

/-! ## Boundary layer bounds on the reference cube -/

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

section
variable [DecidableEq I]

def cutrho (r : ℝ) (x : V I) := max (1-r-‖x‖) 0
def rho (r : ℝ) : Sc I := gap - cutrho r
end

lemma rhol (r : ℝ) : LipschitzWith 1 (cutrho r : Sc I) := by
  simpa using! (((LipschitzWith.const (1-r)).sub
    (lipschitzWith_one_norm (E:=V I))).max (LipschitzWith.const 0))
variable {r : ℝ}
lemma rho_est (hr : 0 < r) (x : V I) : 0 ≤ rho r x ∧ rho r x ≤ r := by
  simp only [rho,Pi.sub_apply,gap,cutrho]
  constructor
  · exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  · exact sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left (1-r-‖x‖) (0:ℝ)])
      (by linarith [le_max_right (1-r-‖x‖) (0:ℝ)]))
lemma rho_support (hr : 0 < r) :
    tsupport (rho r : Sc I) ⊆ closedBall (0:V I) 1 := by
  refine closure_minimal (fun x hx => mem_closedBall_zero_iff.mpr ?_) isClosed_closedBall
  by_contra! e
  exact hx (by simp [rho,gap,cutrho,max_eq_right (show 1-‖x‖ ≤ 0 by linarith),
    max_eq_right (show 1-r-‖x‖ ≤ 0 by linarith)])

section
variable [DecidableEq I]

def band (I : Type) [Fintype I] (r : ℝ) := {x : V I | gap x < r}
end

lemma band_m : MeasurableSet (band I r) :=
  (isOpen_lt gapl.continuous continuous_const).measurableSet

lemma rho_d {x : V I} (hx : x ∈ box I) (hl : r ≤ 1/2)
    (u : DifferentiableAt ℝ gap x) (v : DifferentiableAt ℝ (cutrho r) x) :
    fderiv ℝ (rho r) x x ≤ 0 ∧
      (x ∈ band I r → fderiv ℝ (rho r) x x ≤ -(1/2)) := by
  rw [rho,fderiv_sub u v,sub_apply,gap_d hx u]
  have e := ((fderiv ℝ (cutrho r) x).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (rhol r)) (norm_nonneg x))
  simp only [Real.norm_eq_abs,NNReal.coe_one,one_mul] at e
  refine ⟨by linarith [(abs_le.mp e).1],fun h => ?_⟩
  change gap x < r at h
  rw [gap_eq hx] at h
  have a : cutrho r =ᶠ[𝓝 x] (0:Sc I) := by
    filter_upwards [continuous_norm.continuousAt.eventually
      (lt_mem_nhds (by linarith : 1-r < ‖x‖))] with y hy
    exact max_eq_right (sub_nonpos.mpr (le_of_lt hy))
  rw [a.fderiv_eq]
  simp;linarith
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

section
variable [DecidableEq I]

def tc (I : Type) [Fintype I] := 2*((Fintype.card I:ℝ)+1)
lemma tc0 (I : Type) [Fintype I] : 0 ≤ tc I := by unfold tc;positivity
end

lemma strip_pt {x : V I} {d r : ℝ} (hx : x ∈ box I) (hr : 0 < r) (hl : r ≤ 1/2)
    (u : DifferentiableAt ℝ gap x) (v : DifferentiableAt ℝ (cutrho r) x)
    (h : DifferentiableAt ℝ f x) (q : ‖fderiv ℝ f x‖ ≤ d) :
    ((band I r).indicator f x)^2 + 2*dilation (rho r * (f*f)) x ≤
      tc I*r*(f x^2 + d^2) := by
  have a := rho_d hx hl u v
  have b := rho_est hr x
  have c : |fderiv ℝ f x x| ≤ d :=
    ((fderiv ℝ f _).le_opNorm x).trans ((mul_le_of_le_one_right
      (norm_nonneg _) (ibox.mp hx).le).trans q)
  have e : ((band I r).indicator f x)^2 + 2 * (f x^2 * fderiv ℝ (rho r) x x) ≤ 0 := by
    by_cases l : x ∈ band I r
    · rw [indicator_of_mem l]
      linarith only [mul_le_mul_of_nonneg_left (a.2 l) (sq_nonneg (f x))]
    rw [indicator_of_notMem l]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (f x)) a.1]
  have w : 2*f x*fderiv ℝ f x x ≤ f x^2 + d^2 := by
    linarith only [sq_nonneg (f x - fderiv ℝ f x x),sq_le_sq.mpr (c.trans (le_abs_self _))]
  have k : DifferentiableAt ℝ (rho r) x := u.sub v
  unfold dilation tc
  rw [(k.hasFDerivAt.mul (h.hasFDerivAt.mul h.hasFDerivAt)).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,Pi.mul_apply]
  have np := Nat.cast_nonneg (α:=ℝ) (Fintype.card I)
  linarith only [e,mul_le_mul_of_nonneg_left w b.1,
    mul_le_mul_of_nonneg_right b.2 (sq_nonneg (f x)),
    mul_le_mul_of_nonneg_right b.2 (sq_nonneg d),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b.2 (sq_nonneg (f x))) np,
    mul_nonneg np (mul_nonneg hr.le (sq_nonneg d))]
end

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

variable {f g : Sc I}

lemma strip_ref (hf : LocallyLipschitz f) (hg : ML (vol (box I)) g)
    (q : ∀ᵐ x ∂vol (box I), ‖fderiv ℝ f x‖ ≤ g x)
    {r : ℝ} (hr : 0 < r) (hl : r ≤ 1/2) :
    N (vol (box I)) ((band I r).indicator f)^2 ≤
      tc I*r*(N (vol (box I)) f^2+N (vol (box I)) g^2) := by
  have c : LocallyLipschitz (rho r : Sc I) :=
    gapl.locallyLipschitz.sub (rhol _).locallyLipschitz
  have l := dil_int (lmull c (lmull hf hf))
    (Subset.trans (b:=tsupport (rho r : Sc I)) (closure_mono (by
      intro x hx e;exact hx (by simp [e]))) (rho_support hr))
  have a := dbox.cm hf.continuous
  have b := a.indicator (band_m (r:=r))
  have e := integral_mono_ae (b.integrable_sq.add (l.1.const_mul 2))
    ((a.integrable_sq.add hg.integrable_sq).const_mul (tc I*r)) (by
      filter_upwards [dbox.ae,dbox.df (dbox.loc hf),ae_restrict_of_ae
        gapl.ae_differentiableAt,ae_restrict_of_ae (rhol r).ae_differentiableAt,q]
        with x hx h1 h2 h3 d
      exact strip_pt hx hr hl h2 h3 h1 d)
  erw [integral_add b.integrable_sq (l.1.const_mul 2),integral_const_mul,integral_const_mul,
    integral_add a.integrable_sq hg.integrable_sq,l.2,mul_zero,add_zero] at e
  rw [n2_eq b,n2_eq a,n2_eq hg]
  exact e
end

/-! ## Layer bounds on bi-Lipschitz images -/

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {S T U : Set (V I)}
  {A B C D K r : ℝ} {f : V I → V I}

namespace Bip
variable (c : Bip (box I) T A B)

def layer (c : Bip (box I) T A B) (r : ℝ) := {x | c.mask x < r}
lemma lmeas : MeasurableSet (c.layer r) :=
  (isOpen_lt c.maskl.continuous continuous_const).measurableSet

lemma trace0 {F g : Sc I} (hf : ContDiff ℝ 1 F)
    (hg : ML (vol T) g) (q : ∀ x ∈ T, ‖fderiv ℝ F x‖ ≤ g x)
    (hr : 0 < r) (hl : r ≤ 1/2) :
    N (vol T) ((c.layer r).indicator F)^2 ≤
      (A*B)^Fintype.card I*tc I*r*(N (vol T) F^2+(A*N (vol T) g)^2) := by
  have d : ∀ᵐ x ∂vol (box I), ‖fderiv ℝ (F ∘ c.f) x‖ ≤ (A • (g ∘ c.f)) x := by
    filter_upwards [dbox.ae,ae_restrict_of_ae c.L.ae_differentiableAt] with x hx k
    rw [fderiv_comp x ((hf.differentiable one_ne_zero) _) k,Pi.smul_apply,smul_eq_mul,
      Function.comp_apply,mul_comm]
    have l : ‖fderiv ℝ c.f x‖ ≤ A := by
      simpa [c.a.le] using (norm_fderiv_le_of_lipschitz ℝ c.L (x₀:=x))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      (q _ (c.F hx)) l (norm_nonneg _) ((norm_nonneg _).trans (q _ (c.F hx))))
  have a := c.domain.cm hf.continuous
  have b := a.indicator (c.lmeas (r:=r))
  have z := strip_ref (hf.locallyLipschitz.comp c.L.locallyLipschitz)
    ((c.ml hg).const_smul _) d hr hl
  have e : (c.layer r).indicator F ∘ c.f =ᵐ[vol (box I)] (band I r).indicator (F ∘ c.f) := by
    filter_upwards [dbox.ae] with x hx
    by_cases k : gap x < r <;> simp [indicator,layer,band,c.maskf hx,k]
  have t := pow_le_pow_left₀ (nn _ _) (c.dn b) 2
  rw [mul_pow,Real.sq_sqrt (pow_nonneg c.a.le _),ng e] at t
  have v : N (vol (box I)) (A • (g ∘ c.f)) ^ 2 ≤ B^Fintype.card I * (A*N (vol T) g)^2 := by
    rw [mul_pow A,mul_left_comm]
    simpa [N,lpNorm_const_smul,Real.norm_eq_abs,mul_pow] using!
      mul_le_mul_of_nonneg_left (c.sq hg) (sq_nonneg A)
  refine t.trans ((mul_le_mul_of_nonneg_left
    (z.trans (mul_le_mul_of_nonneg_left (add_le_add (c.sq a) v) (mul_nonneg (tc0 _) hr.le)))
    (pow_nonneg c.a.le _)).trans_eq ?_)
  rw [mul_pow A B];ring
end Bip
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

lemma Cvg.mono {F : ℕ → Sc I} (h : Cvg (vol Ω) F f) (l : U ⊆ Ω) :
    Cvg (vol U) F f :=
  ⟨h.m.mono_measure (Measure.restrict_mono_set _ l),fun i =>
    (h.seq i).mono_measure (Measure.restrict_mono_set _ l),
    squeeze_zero (fun _ => nn _ _) (fun i => nres ((h.seq i).sub h.m) l) h.lim⟩

lemma nind (h : ML (vol Ω) f) (l : MeasurableSet U) :
    N (vol Ω) (U.indicator f) ≤ N (vol Ω) f :=
  nmono (h.indicator l) h (.of_forall fun _ => norm_indicator_le_norm_self _ _)

lemma Cvg.ind {F : ℕ → Sc I} (h : Cvg (vol Ω) F f) (l : MeasurableSet U) :
    Cvg (vol Ω) (fun i => U.indicator (F i)) (U.indicator f) := by
  refine ⟨h.m.indicator l,fun i => (h.seq i).indicator l,
    squeeze_zero (fun _ => nn _ _) (fun i => ?_) h.lim⟩
  rw [show U.indicator (F i) - U.indicator f = U.indicator (F i-f) by
    ext x;by_cases hx : x ∈ U <;>simp [hx]]
  exact nind ((h.seq i).sub h.m) l

lemma nabs_sum {a : I → Sc I} (h : ∀ i, ML (vol Ω) (a i)) :
    ML (vol Ω) (fun x => ∑ i, |a i x|) ∧ N (vol Ω) (fun x => ∑ i, |a i x|) ≤
      ∑ i, N (vol Ω) (a i) := by
  have b (i) : ML (vol Ω) (fun x => |a i x|) := (h i).abs
  exact ⟨memLp_finsetSum _ (fun i _ => b i),
    (n2_sum b).trans_eq (Finset.sum_congr rfl fun i _ => nab (h i))⟩
end

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {S T U : Set (V I)}
  {A B C D K r : ℝ} {f : V I → V I}

namespace Bip
variable (c : Bip (box I) T A B)

lemma trace1 {F : Sc I} {g : I → Sc I} (hf : ContDiff ℝ 1 F)
    {s : ℝ} (hs : 0 < s) (ks : s < 1)
    (hg : ∀ i, ML (vol T) (g i)) (q : ∀ x ∈ c.level s, ∀ i, pd i F x = g i x)
    (hr : 0 < r) (hl : r ≤ 1/2) :
    N (vol (c.level s)) ((c.layer r).indicator F)^2 ≤
      (A*B)^Fintype.card I*tc I*r*(N (vol T) F^2+(A*∑ i, N (vol T) (g i))^2) := by
  let d := c.smaller hs ks
  have z := c.lsub hs
  have p := nabs_sum hg
  have q' : ∀ x ∈ c.level s, ‖fderiv ℝ F x‖ ≤ ∑ i, |g i x| :=
    fun x hx => (fd_sum F x).trans_eq (Finset.sum_congr rfl fun i _ => congrArg abs (q x hx i))
  have e := d.trace0 hf (p.1.mono_measure (Measure.restrict_mono_set _ z)) q' hr hl
  rw [show A*(1-s)*(B/(1-s)) = A*B by have := sub_pos.mpr ks;field_simp] at e
  have l : N (vol (c.level s)) ((c.layer r).indicator F) ≤
      N (vol (c.level s)) ((d.layer r).indicator F) := by
    have m := d.domain.cm hf.continuous
    refine nmono (m.indicator c.lmeas) (m.indicator d.lmeas) ?_
    filter_upwards [d.domain.ae] with x hx
    by_cases a : x ∈ c.layer r
    · have t : x ∈ d.layer r := by
        change d.mask x < r
        rw [← mul_lt_mul_iff_right₀ (sub_pos.mpr ks),show (1-s)*d.mask x = _ from
          c.small_eq hs ks hx,trim,max_eq_left (sub_nonneg.mpr (le_of_lt hx))]
        change c.mask x < r at a
        nlinarith
      rw [indicator_of_mem a,indicator_of_mem t]
    rw [indicator_of_notMem a,norm_zero]
    exact norm_nonneg _
  have a := c.a
  have b := c.b
  have j := tc0 I
  refine (pow_le_pow_left₀ (nn _ _) l 2).trans (e.trans
    (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (nn _ _)
      (nres (c.domain.cm hf.continuous) z) 2) ?_) (by positivity)))
  exact pow_le_pow_left₀ (mul_nonneg d.a.le (nn _ _))
    (mul_le_mul (mul_le_of_le_one_right a.le (sub_le_self _ hs.le))
      ((nres p.1 z).trans p.2) (nn _ _) a.le) 2
end Bip
end

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {S T U : Set (V I)}
  {A B C D K r : ℝ} {f : V I → V I}

namespace Bip
variable (c : Bip (box I) T A B)

lemma trace {q : Sc I} {w : V I → V I} (h : HasH1Gradient T q w)
    (hr : 0 < r) (hl : r ≤ 1/2) :
    N (vol T) ((c.layer r).indicator q)^2 ≤ (A*B)^Fintype.card I*tc I*r*
      (N (vol T) q^2+(A*(Fintype.card I*N (vol T) w))^2) := by
  let g := fun i x => w x i
  have m := c.domain
  have a := smooth_lim m h.1
  have b (i) := smooth_lim m (part h i).d
  have z := a.ind (c.lmeas (r:=r))
  rw [n2_eq z.m]
  refine le_of_tendsto (c.limint z.m.integrable_sq) ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp rl).1.eventually (gt_mem_nhds one_pos)] with l hl'
  have t := rp l
  have L := z.mono (c.lsub t)
  rw [← n2_eq L.m]
  have e : ∑ i, N (vol T) (g i) ≤ Fintype.card I * N (vol T) w := by
    refine (Finset.sum_le_sum (g:=fun _ => N (vol T) w) (fun i _ =>
      nmono (part h i).d h.2.1 (.of_forall fun x => norm_le_pi_norm (w x) i))).trans_eq (by simp)
  have i := c.a
  have j := c.b
  have p := tc0 I
  have nn' : 0 ≤ ∑ i, N (vol T) (g i) := Finset.sum_nonneg (fun _ _ => nn _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right
    (pow_le_pow_left₀ (mul_nonneg i.le nn') (mul_le_mul_of_nonneg_left e i.le) 2) _) (by positivity))
  have u := tendsto_finsetSum Finset.univ fun i _ => (b i).norm
  apply le_of_tendsto_of_tendsto (L.norm.pow 2) (((a.norm.pow 2).add ((u.const_mul A).pow 2)).const_mul _)
  filter_upwards [insets m.op (c.trim_c t) (c.trim_s t)] with n hn
  refine c.trace1 ((msmooth m h.1 n).of_le (by simp)) t hl'
    (fun i => (b i).seq n) (fun x hx i => (part h i).inn m (hn _ ?_)) hr hl
  exact subset_tsupport _ (show c.trim (rad0 l) x ≠ 0 from
    (lt_of_lt_of_le (sub_pos.mpr hx) (le_max_left _ _)).ne')
end Bip
end

/-! ## Slicing weak derivatives using a common subsequence -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : V I} {f : V (I ⊕ K) → E}

section
variable [DecidableEq I] [DecidableEq K]

def fn2 (S : V I → Set (V K)) (δ : ℝ) (f : V (I ⊕ K) → E) (x : V I) :=
  N (vol (secV S δ x)) (slice f x)
end

namespace Slab
section
variable [DecidableEq I] [DecidableEq K]

lemma td (h : Slab U S A δ) : Domain (tube U S δ) := ⟨h.tg,h.tb⟩
end

lemma bd (h : Slab U S A δ) : Domain U := ⟨h.o,h.b⟩
section
variable [DecidableEq I] [DecidableEq K]

lemma sd (h : Slab U S A δ) (hx : x ∈ U) : Domain (secV S δ x) := by
  exact ⟨by rw [← sec_pre hx]; exact h.tg.preimage (sec_path x),h.sec_bd hx⟩

lemma fml (h : Slab U S A δ) (hf : ML (vol (tube U S δ)) f) :
    ∀ᵐ x ∂vol U, ML (vol (secV S δ x)) (slice f x) := by
  let := h.td.fin
  have i := fub h.o h.tg.measurableSet (hf.integrable (by norm_num))
  have j := fub h.o h.tg.measurableSet hf.norm.integrable_sq
  filter_upwards [i.1,j.1] with x hx hy
  exact (memLp_two_iff_integrable_sq_norm hx.1).mpr hy

lemma fnorm (h : Slab U S A δ) (hf : ML (vol (tube U S δ)) f) :
    ML (vol U) (fn2 S δ f) ∧ N (vol U) (fn2 S δ f) = N (vol (tube U S δ)) f := by
  have j := fub h.o h.tg.measurableSet hf.norm.integrable_sq
  have e : (fun x => fn2 S δ f x ^ 2) =ᵐ[vol U] rows S δ (fun x => ‖f x‖^2) :=
    (h.fml hf).mono fun x hx => nsq hx
  have i := j.2.1.congr e.symm
  have a : AEStronglyMeasurable (fn2 S δ f) (vol U) := by
    have t : fn2 S δ f = fun x => Real.sqrt (fn2 S δ f x ^2) :=
      funext fun x => (Real.sqrt_sq (nn _ _)).symm
    rw [t]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable i.1
  have b := (memLp_two_iff_integrable_sq a).mpr i
  refine ⟨b,(sq_eq_sq₀ (nn _ _) (nn _ _)).mp ?_⟩
  rw [n2_eq b,integral_congr_ae e,nsq hf]
  exact j.2.2.symm
end

end Slab
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

lemma Cvg.measure {X : Type} [MeasurableSpace X] {μ : Measure X} {F : ℕ → X → ℝ} {f : X → ℝ}
    (h : Cvg μ F f) : TendstoInMeasure μ F atTop f := by
  refine tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (fun n => (h.seq n).1) h.m.1 ?_
  simpa only [N,ofReal_lpNorm ((h.seq _).sub h.m),ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal h.lim

lemma Cvg.comp {X : Type} [MeasurableSpace X] {μ : Measure X} {F : ℕ → X → ℝ} {f : X → ℝ}
    (h : Cvg μ F f) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    Cvg μ (fun n => F (s n)) f := ⟨h.m,fun _ => h.seq _,h.lim.comp hs⟩

lemma Slab.flim (h : Slab U S A δ) {F : ℕ → Sc (I ⊕ K)}
    (a : Cvg (vol (tube U S δ)) F f) :
    ∃ p : ℕ → ℕ, Tendsto p atTop atTop ∧
      ∀ᵐ x ∂vol U, Cvg (vol (secV S δ x)) (fun n => slice (F (p n)) x) (slice f x) := by
  let z := fun n => fn2 S δ (F n-f)
  have b n := h.fnorm ((a.seq n).sub a.m)
  have e : Cvg (vol U) z 0 := by
    refine ⟨MemLp.zero,fun n => (b n).1,?_⟩
    simpa only [z,sub_zero,(b _).2] using a.lim
  obtain ⟨p,hp,l⟩ := e.measure.exists_seq_tendsto_ae
  refine ⟨p,hp.tendsto_atTop,?_⟩
  filter_upwards [l,h.fml a.m,ae_all_iff.mpr (fun n => h.fml (a.seq (p n)))] with x k i j
  exact ⟨i,j,k⟩

def ylin (I K : Type) [Fintype I] [Fintype K] : V K →L[ℝ] V (I ⊕ K) :=
  LinearMap.toContinuousLinearMap {
    toFun y := xy 0 y
    map_add' a b := by ext i;cases i <;>simp [xy]
    map_smul' c a := by ext i;cases i <;>simp [xy] }
lemma slice_d (x : V I) (u : ContDiff ℝ 1 f) (i : K) :
    ContDiff ℝ 1 (slice f x) ∧ pd i (slice f x) = slice (pd (.inr i) f) x := by
  let L := ylin I K
  have e : (xy x : V K → V (I ⊕ K)) = fun y => xy x 0 + L y := by
    funext y;ext j;cases j <;> simp [L,ylin,xy]
  have d (y : V K) : HasFDerivAt (xy x) L y := by rw [e];exact L.hasFDerivAt.const_add _
  refine ⟨u.comp ((by rw [e];exact contDiff_const.add L.contDiff) : ContDiff ℝ 1 (xy x)),?_⟩
  funext y
  have l : L (Pi.single i 1) = Pi.single (Sum.inr i) 1 := by
    ext j;cases j <;>simp [L,ylin,xy,Pi.single_apply]
  change fderiv ℝ (f ∘ xy x) y _ = _
  rw [((u.differentiable one_ne_zero _).hasFDerivAt.comp y (d y)).fderiv,
    ContinuousLinearMap.comp_apply,l]
  rfl
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

lemma Slab.fpart (h : Slab U S A δ) {i : K}
    (a : Part (tube U S δ) (.inr i) f g) :
    ∀ᵐ x ∂vol U, Part (secV S δ x) i (slice f x) (slice g x) := by
  let T := tube U S δ
  obtain ⟨p,hp,l⟩ := h.flim (smooth_lim h.td a.m)
  obtain ⟨q,hq,j⟩ := h.flim ((smooth_lim h.td a.d).comp hp)
  filter_upwards [l,j,h.bd.ae] with x b r hx
  have d := h.sd hx
  refine ⟨b.m,r.m,?_⟩
  intro φ u v s
  have c := (b.comp hq).pair (Cvg.const (pd_m u v i))
  have z := (r.pair (Cvg.const ((u.continuous.memLp_of_hasCompactSupport v).restrict _))).neg
  refine tendsto_nhds_unique c (z.congr' ?_)
  have k : xy x '' tsupport φ ⊆ T := image_subset_iff.mpr (by rw [sec_pre hx];exact s)
  filter_upwards [(hp.comp hq).eventually (insets h.tg
    ((show IsCompact (tsupport φ) from v).image (sec_path x)) k)] with n he
  have m := slice_d x ((msmooth h.td a.m (p (q n))).of_le (m:=1) (by simp)) i
  rw [(part_lip d (d.loc m.1.locallyLipschitz) i).w φ u v s,m.2]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ tsupport φ
  · exact congrArg (· * φ y) (a.inn h.td (he _ (mem_image_of_mem _ hy))).symm
  simp [image_eq_zero_of_notMem_tsupport hy]

lemma Slab.fgrad (h : Slab U S A δ) {w : V (I ⊕ K) → V (I ⊕ K)}
    (a : HasH1Gradient (tube U S δ) f w) :
    ∀ᵐ x ∂vol U, HasH1Gradient (secV S δ x) (slice f x) (slice (yy ∘ w) x) := by
  filter_upwards [h.fml a.1,ae_all_iff.mpr (fun i => h.fpart (part a (.inr i)))] with x b c
  exact h1gf b c
end

/-! ## Scaled charts and the transverse depth function -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

section
variable [DecidableEq I]

def sc (h : Slab U S A δ) (hx : x ∈ U) :
    Bip (box K) (secV S δ x) (A*δ) (A/δ) where
  f v := δ • (h.c x hx).f v
  g y := (h.c x hx).g (δ⁻¹ • y)
  a := mul_pos h.pos h.hd
  b := div_pos h.pos h.hd
  F := fun _ hv => ⟨_,(h.c _ hx).F hv,rfl⟩
  G := by
    rintro _ ⟨y,hy,rfl⟩
    dsimp only
    rw [inv_smul_smul₀ h.hd.ne']
    exact (h.c _ hx).G hy
  inv := by
    constructor
    · intro v hv
      dsimp only
      rw [inv_smul_smul₀ h.hd.ne',(h.c _ hx).inv.1 hv]
    · rintro _ ⟨y,hy,rfl⟩
      dsimp only
      rw [inv_smul_smul₀ h.hd.ne',(h.c _ hx).inv.2 hy]
  L := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos h.hd,Real.coe_toNNReal _
      (mul_pos h.pos h.hd).le,mul_comm A,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h.c _ hx).dist_le _ _) h.hd.le
  R := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    refine ((h.c x hx).rev.dist_le _ _).trans_eq ?_
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.hd),
      Real.coe_toNNReal _ (div_pos h.pos h.hd).le,div_eq_mul_inv,mul_assoc]
end

lemma gapdir (hz : xx z ∈ U) (hw : xx w ∈ U) :
    (h.sc hz).mask (yy z) - (h.sc hw).mask (yy w) ≤
      A^2 * dist (xx z) (xx w) + A/δ * dist (yy z) (yy w) := by
  have a := h.pos
  have d := h.hd
  by_cases e : yy z ∈ secV S δ (xx z)
  · let p := (h.sc hz).g (yy z)
    have u : p ∈ box K := (h.sc hz).G e
    have v : (h.sc hz).f p = yy z := (h.sc hz).inv.2 e
    have k := (h.sc hw).maskl.dist_le_mul ((h.sc hw).f p) (yy w)
    rw [Real.coe_toNNReal _ (h.sc hw).b.le,(h.sc hw).maskf u,Real.dist_eq] at k
    rw [← v,(h.sc hz).maskf u,v]
    refine ((le_abs_self _).trans k).trans ?_
    have b : dist ((h.sc hw).f p) ((h.sc hz).f p) ≤ δ*(A*dist (xx z) (xx w)) := by
      change dist (δ • _) (δ • _) ≤ _
      rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos h.hd,dist_comm]
      exact mul_le_mul_of_nonneg_left (h.move _ hz _ hw p u) d.le
    rw [v] at b
    refine (mul_le_mul_of_nonneg_left ((dist_triangle _ (yy z) _).trans
      (add_le_add_left b _)) (h.sc hw).b.le).trans_eq ?_
    field_simp

  rw [(h.sc hz).maskz e]
  exact (sub_nonpos.mpr ((h.sc hw).mask0 _)).trans (by positivity)
end Slab
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

section
variable [DecidableEq I] [DecidableEq K]

def raw (h : Slab U S A δ) (z : V (I ⊕ K)) := by
  classical
  exact if hz : xx z ∈ U then (h.sc hz).mask (yy z) else 0
end

lemma raw_eq (hz : xx z ∈ U) : h.raw z = (h.sc hz).mask (yy z) := by simp [raw,hz]
section
variable [DecidableEq K]

lemma raw_d (hz : xx z ∈ U) (hw : xx w ∈ U) :
    dist (h.raw z) (h.raw w) ≤ A^2*dist (xx z) (xx w)+A/δ*dist (yy z) (yy w) := by
  rw [h.raw_eq hz,h.raw_eq hw,Real.dist_eq]
  have e := h.gapdir hw hz
  rw [dist_comm (xx w),dist_comm (yy w)] at e
  exact abs_sub_le_iff.mpr ⟨h.gapdir hz hw,e⟩

lemma raw_l (h : Slab U S A δ) :
    LipschitzOnWith (A^2+A/δ).toNNReal h.raw (xx ⁻¹' U) := by
  have a := h.pos
  have p := h.hd
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  refine (h.raw_d hz hw).trans ?_
  rw [xyd,Real.coe_toNNReal _ (by positivity),add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (div_pos a p).le)
end

section
variable [DecidableEq I] [DecidableEq K]

def depth (h : Slab U S A δ) := h.raw_l.extend_real.choose
end

section
variable [DecidableEq K]

lemma depth_l (h : Slab U S A δ) : LipschitzWith (A^2+A/δ).toNNReal h.depth :=
  h.raw_l.extend_real.choose_spec.1
lemma depth_e (hz : xx z ∈ U) : h.depth z = (h.sc hz).mask (yy z) :=
  (h.raw_l.extend_real.choose_spec.2 (show z ∈ xx ⁻¹' U from hz)).symm.trans (h.raw_eq hz)
lemma dep_h (hz : xx z ∈ U) (hw : xx w ∈ U) (e : yy z = yy w) :
    dist (h.depth z) (h.depth w) ≤ A^2*dist (xx z) (xx w) := by
  have b := h.raw_d hz hw
  rwa [h.raw_eq hz,h.raw_eq hw,← h.depth_e hz,← h.depth_e hw,e,dist_self,mul_zero,add_zero] at b
lemma depth_pos (hz : xx z ∈ U) : 0 < h.depth z ↔ z ∈ tube U S δ := by
  rw [h.depth_e hz]
  constructor
  · intro e
    have l : yy z ∈ secV S δ (xx z) := by
      by_contra a
      exact e.ne ((h.sc hz).maskz a).symm
    exact (xy_xy z) ▸ tube_iff.mpr ⟨hz,l⟩
  · intro e
    exact (h.sc hz).maskp (tube_iff.mp (show xy (xx z) (yy z) ∈ tube U S δ by simpa)).2
end

end Slab
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

def lx (I K : Type) [Fintype I] [Fintype K] : V (I ⊕ K) →L[ℝ] V I :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (.inl i)
def ly (I K : Type) [Fintype I] [Fintype K] : V (I ⊕ K) →L[ℝ] V K :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (.inr i)
def xlin (I K : Type) [Fintype I] [Fintype K] : V I →L[ℝ] V (I ⊕ K) :=
  LinearMap.toContinuousLinearMap {
    toFun x := xy x 0
    map_add' a b := by ext i;cases i <;>simp [xy]
    map_smul' c a := by ext i;cases i <;>simp [xy] }

lemma dx {q : Sc I} {z : V (I ⊕ K)} (k : DifferentiableAt ℝ q (xx z)) :
    (∀ i, pd (.inl i) (q ∘ xx) z = pd i q (xx z)) ∧
    (∀ j, pd (.inr j) (q ∘ xx) z = 0) := by
  have e : fderiv ℝ (q ∘ xx) z = (fderiv ℝ q (xx z)).comp (lx I K) :=
    (k.hasFDerivAt.comp z (lx I K).hasFDerivAt).fderiv
  have l (i : I) : lx I K (Pi.single (.inl i) 1) = Pi.single i 1 := by
    ext j;simp [lx,Pi.single_apply]
  have r (i : K) : lx I K (Pi.single (.inr i) 1) = 0 := by
    ext j;simp [lx]
  simp only [pd,e,ContinuousLinearMap.comp_apply,l,r,map_zero,and_self,implies_true]

lemma px_bd {z : V (I ⊕ K)} {M : ℝ} (h : DifferentiableAt ℝ f z) (o : IsOpen U)
    (hz : xx z ∈ U) (hm : 0 ≤ M)
    (e : ∀ w, xx w ∈ U → yy w = yy z → dist (f w) (f z) ≤ M*dist (xx w) (xx z)) (i : I) :
    |pd (.inl i) f z| ≤ M := by
  let L := xlin I K
  let P := fun x => z + L x
  have p : HasFDerivAt P L 0 := L.hasFDerivAt.const_add z
  have ez : P 0 = z := by simp [P]
  have a := (show DifferentiableAt ℝ f (P 0) from ez.symm ▸ h).hasFDerivAt.comp 0 p
  have b : ‖(fderiv ℝ f (P 0)).comp L‖ ≤ M := by
    apply a.le_of_lip' hm
    filter_upwards [(xc.continuousAt.comp p.continuousAt).eventually (o.eventually_mem (show xx (P 0) ∈ U
      from ez.symm ▸ hz))] with y hy
    have ey : yy (P y) = yy z := by ext j;simp [P,L,xlin,yy,xy]
    have ex : xx (P y) = xx z + y := by ext j;rfl
    have w := e (P y) hy ey
    rw [ex,add_comm (xx z),dist_add_self_left] at w
    simpa [Function.comp_apply,ez,dist_eq_norm] using w
  have j : L (Pi.single i 1) = Pi.single (.inl i) 1 := by
    ext j;cases j <;>simp [L,xlin,xy,Pi.single_apply]
  rw [pd,← Real.norm_eq_abs,← j,← ez]
  exact (((fderiv ℝ f (P 0)).comp L).le_opNorm (Pi.single i 1)).trans
    (by rw [Pi.norm_single,norm_one,mul_one]; exact b)
end

/-! ## Horizontal derivatives of interior cutoffs -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

section
variable [DecidableEq I]

def ramp (r : ℝ) (u : ℝ) := min (max (u-r) 0) r / r
def chi (h : Slab U S A δ) (r : ℝ) : Sc (I ⊕ K) := ramp r ∘ h.depth
end

lemma chi01 (h : Slab U S A δ) (hr : 0 < r) (z) : h.chi r z ∈ Icc 0 1 :=
  ⟨div_nonneg (le_min (le_max_right _ _) hr.le) hr.le,
    (div_le_one hr).mpr (min_le_right _ _)⟩
section
variable [DecidableEq I]

lemma ramp_l (hr : 0 < r) : LipschitzWith (r⁻¹).toNNReal (ramp r) := by
  have e : LipschitzWith 1 (fun u : ℝ => min (max (u-r) 0) r) := by
    simpa using (((LipschitzWith.id.sub (LipschitzWith.const r)).max
      (LipschitzWith.const 0)).min (LipschitzWith.const r))
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [ramp,ramp,dist_eq_norm,← sub_div,norm_div,Real.norm_eq_abs r,abs_of_pos hr,
    Real.coe_toNNReal _ (inv_pos.mpr hr).le,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (by simpa [dist_eq_norm] using e.dist_le_mul x y) hr.le
end

lemma chi_l (h : Slab U S A δ) (hr : 0 < r) :
    LocallyLipschitz (h.chi r) := ((ramp_l hr).comp h.depth_l).locallyLipschitz
lemma chi0 (hr : 0 < r) (l : h.depth z ≤ r) : h.chi r z = 0 := by
  simp [chi,ramp,max_eq_right (sub_nonpos.mpr l),min_eq_left hr.le]
lemma chi1 (hr : 0 < r) (l : 2*r ≤ h.depth z) : h.chi r z = 1 := by
  simp only [chi,Function.comp_apply,ramp,min_eq_right
    (le_max_of_le_left (by linarith : r ≤ h.depth z-r)),div_self hr.ne']
section
variable [DecidableEq I]

lemma chi_pd (h : Slab U S A δ) (hr : 0 < r) (i : I) :
    ∀ᵐ z ∂vol (tube U S δ), |pd (.inl i) (h.chi r) z| ≤ A^2/r := by
  filter_upwards [h.td.df (h.td.loc (h.chi_l hr)),h.td.ae] with z k l
  refine px_bd k h.o l.1 (by positivity) (fun w hw he => ?_) _
  have e := (ramp_l hr).dist_le_mul (h.depth w) (h.depth z)
  rw [Real.coe_toNNReal _ (inv_pos.mpr hr).le] at e
  rw [div_eq_inv_mul,mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_left (h.dep_h hw l.1 he) (inv_pos.mpr hr).le)

def collar (h : Slab U S A δ) (r : ℝ) := {z | h.depth z < r}
end

lemma col_meas : MeasurableSet (h.collar r) :=
  (isOpen_lt h.depth_l.continuous continuous_const).measurableSet
section
variable [DecidableEq I]

lemma chip0 (hr : 0 < r) (h0 : z ∉ h.collar (3*r)) (i : I) :
    pd (.inl i) (h.chi r) z = 0 := by
  have u : 2*r < h.depth z := lt_of_lt_of_le (by linarith : 2*r < 3*r) (not_lt.mp h0)
  have e : h.chi r =ᶠ[𝓝 z] fun _ => 1 :=
    (h.depth_l.continuous.continuousAt.eventually (lt_mem_nhds u)).mono fun _ hx =>
      h.chi1 hr (le_of_lt hx)
  rw [pd,e.fderiv_eq,fderiv_const_apply];rfl
end

end Slab
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

lemma norm_scale (h : Slab U S A δ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : V (I ⊕ K) → E} (m : ML (vol (tube U S δ)) u) :
    N (thin U S δ) u = Real.sqrt ((δ^Fintype.card K)⁻¹) * N (vol (tube U S δ)) u := by
  have hd := h.hd
  apply (sq_eq_sq₀ (nn _ _) (mul_nonneg (Real.sqrt_nonneg _) (nn _ _))).mp
  rw [nsq ((thin_w hd).ofVol.ml m),thin,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity),mul_pow,Real.sq_sqrt (by positivity),nsq m]

section
variable [DecidableEq K]

lemma col_eq {x} (hx : x ∈ U) :
    slice ((h.collar r).indicator f) x = ((h.sc hx).layer r).indicator (slice f x) := by
  funext y
  have l : xy x y ∈ h.collar r ↔ y ∈ (h.sc hx).layer r := by
    change h.depth (xy x y) < r ↔ _
    rw [h.depth_e (show xx (xy x y) ∈ U from hx)]
    rfl
  by_cases hy : y ∈ (h.sc hx).layer r
  · exact (indicator_of_mem (l.mpr hy) _).trans (indicator_of_mem hy (slice f x)).symm
  exact (indicator_of_notMem (fun a => hy (l.mp a)) _).trans (indicator_of_notMem hy _).symm
end

end Slab
section
variable [DecidableEq I] [DecidableEq K]

lemma nscale {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {a : ℝ} (h : 0 ≤ a) (u : X → E) :
    N μ (a • u) = a*N μ u := by simp [N,lpNorm_const_smul,Real.norm_eq_abs,abs_of_nonneg h]

def scost (K : Type) [Fintype K] (A : ℝ) :=
  Real.sqrt ((A*A)^Fintype.card K * tc K)*(1+A*Fintype.card K)

lemma sc0 (K : Type) [Fintype K] (h : 0 < A) : 0 ≤ scost K A := by unfold scost;positivity
end
end

/-! ## Control of the boundary terms -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

lemma sqrt_inc {v a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : 0 ≤ r) (h : v^2 ≤ c*r*(a^2 + b^2)) :
    v ≤ Real.sqrt c*Real.sqrt r*(a+b) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hc,Real.sq_sqrt hr]
  exact h.trans (mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hc hr))

lemma Bip.traceN {T : Set (V K)} {q : Sc K} {w : V K → V K} {r : ℝ}
    (c : Bip (box K) T (A*δ) (A/δ)) (ha : 0 < A) (hd : 0 < δ)
    (h : HasH1Gradient T q w) (hr : 0 < r) (hl : r ≤ 1/2) :
    N (vol T) ((c.layer r).indicator q) ≤
      scost K A * Real.sqrt r * (N (vol T) q + δ*N (vol T) w) := by
  have e := c.trace h hr hl
  rw [show A*δ*(A/δ) = A*A by field_simp] at e
  have a := nn (vol T) q
  have b := nn (vol T) w
  have u := sqrt_inc a (by positivity) (mul_nonneg (by positivity) (tc0 _)) hr.le e
  refine u.trans ?_
  unfold scost
  rw [mul_right_comm _ (1+_),mul_assoc _ (1+_)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mul_nonneg hd.le b,
    mul_nonneg (mul_nonneg ha.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card K))) a]

lemma Bip.pcN {T : Set (V K)} {q : Sc K} {w : V K → V K}
    (c : Bip (box K) T (A*δ) (A/δ)) (hd : 0 < δ)
    (h : HasH1Gradient T q w) :
    osc T q ≤ pcs K A A * (δ*N (vol T) w) := by
  refine (c.poincare h).trans_eq ?_
  unfold pcs
  rw [show A*δ*(A/δ) = A*A by field_simp]
  ring
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {u : V (I ⊕ K) → V (I ⊕ K)}

lemma tn (h : Slab U S A δ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : V (I ⊕ K) → E} (m : ML (vol (tube U S δ)) u) :
    N (thin U S δ) u = Real.sqrt ((δ^Fintype.card K)⁻¹) * N (vol U) (fn2 S δ u) := by
  rw [h.norm_scale m,(h.fnorm m).2]

lemma trace (h : Slab U S A δ) (a : HasH1Gradient (tube U S δ) f u)
    (hr : 0 < r) (hl : r ≤ 1/2) :
    N (thin U S δ) ((h.collar r).indicator f) ≤
      scost K A*Real.sqrt r*(N (thin U S δ) f+δ*N (thin U S δ) (yy ∘ u)) := by
  have i : ML (vol (tube U S δ)) (yy ∘ u) := mc (ly I K) a.2.1
  have j := a.1.indicator (h.col_meas (r:=r))
  have p := (h.fnorm a.1).1
  have q := (h.fnorm i).1
  have t := mul_nonneg (sc0 K h.pos) (Real.sqrt_nonneg r)
  have e := nmono (h.fnorm j).1 ((p.add (q.const_smul δ)).const_smul (scost K A*Real.sqrt r))
    (by
      filter_upwards [h.bd.ae,h.fgrad a] with x hx b
      simp only [Real.norm_eq_abs,Pi.smul_apply,Pi.add_apply,smul_eq_mul,fn2,h.col_eq hx]
      rw [abs_of_nonneg (nn _ _)]
      exact ((h.sc hx).traceN h.pos h.hd b hr hl).trans (le_abs_self _))
  rw [nscale t] at e
  have l := e.trans (mul_le_mul_of_nonneg_left (n2_add p _) t)
  rw [nscale h.hd.le] at l
  rw [h.tn j,h.tn a.1,h.tn i]
  exact (mul_le_mul_of_nonneg_left l (Real.sqrt_nonneg _)).trans_eq (by ring)

lemma pcN (h : Slab U S A δ) (a : HasH1Gradient (tube U S δ) f u) :
    N (thin U S δ) (f - av S δ f ∘ xx) ≤
      pcs K A A*(δ*N (thin U S δ) (yy ∘ u)) := by
  have i : ML (vol (tube U S δ)) (yy ∘ u) := mc (ly I K) a.2.1
  have m := thin_w (S:=S) (U:=U) h.hd
  have j := a.1.sub (m.toVol.ml (h.lift (h.av_le (m.ofVol.ml a.1)).1))
  have q := (h.fnorm i).1
  have t : 0 ≤ pcs K A A := by have := h.pos;have := pc_nn K;unfold pcs;positivity
  have e := nmono (h.fnorm j).1 ((q.const_smul δ).const_smul (pcs K A A))
    (by
      filter_upwards [h.bd.ae,h.fgrad a] with x hx b
      simp only [Real.norm_eq_abs,Pi.smul_apply,smul_eq_mul,fn2]
      rw [abs_of_nonneg (nn _ _)]
      refine le_trans ?_ (((h.sc hx).pcN h.hd b).trans (le_abs_self _))
      apply le_of_eq
      unfold osc mean
      congr 1
      ext y
      simp [slice,av_eq])
  rw [nscale t,nscale h.hd.le] at e
  rw [h.tn j,h.tn i]
  exact (mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg _)).trans_eq (by ring)
end Slab
end

/-! ## Restriction, subtraction and lifted tests -/

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

variable {f g : Sc I}

variable {p q : Sc I} {i : I}

lemma Part.cg (a : Part Ω i f g) (e : f =ᵐ[vol Ω] p) (k : g =ᵐ[vol Ω] q) :
    Part Ω i p q := by
  refine ⟨a.m.ae_eq e,a.d.ae_eq k,fun φ u v s => ?_⟩
  exact (integral_congr_ae (e.symm.mul EventuallyEq.rfl)).trans
    ((a.w _ u v s).trans (congrArg Neg.neg (integral_congr_ae (k.mul EventuallyEq.rfl))))

lemma Part.sub (a : Part Ω i f g) (b : Part Ω i p q) : Part Ω i (f-p) (g-q) := by
  refine ⟨a.m.sub b.m,a.d.sub b.d,fun φ u v s => ?_⟩
  have k := (u.continuous.memLp_of_hasCompactSupport v).restrict Ω (p:=2) (μ:=volume)
  have d := pd_m (U:=Ω) u v i
  simp only [Pi.sub_apply,sub_mul]
  erw [integral_sub (a.m.integrable_mul d) (b.m.integrable_mul d),
    integral_sub (a.d.integrable_mul k) (b.d.integrable_mul k)]
  simp only [vol,Pi.mul_apply,a.w _ u v s,b.w _ u v s]
  ring

lemma subgrad {u v : V I → V I} (a : HasH1Gradient Ω f u) (b : HasH1Gradient Ω g v) :
    HasH1Gradient Ω (f-g) (u-v) :=
  h1gf (a.1.sub b.1) fun i => (part a i).sub (part b i)

lemma Part.res (a : Part Ω i f g) (s : U ⊆ Ω) : Part U i f g := by
  have l := Measure.restrict_mono_set (volume : Measure (V I)) s
  refine ⟨a.m.mono_measure l,a.d.mono_measure l,fun φ u v b => ?_⟩
  have h (p q : Sc I) (k : tsupport q ⊆ U) :
      (∫ x in U, p x*q x) = ∫ x in Ω, p x*q x := by
    have i (T : Set (V I)) (t : U ⊆ T) :
        (∫ x in T, p x*q x) = ∫ x, p x*q x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      exact fun x hx => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun h => hx (t (k h)))
    exact (i U (Subset.rfl)).trans (i Ω s).symm
  rw [h _ _ ((pd_supp _ _).trans b),h _ _ b,a.w _ u v (b.trans s)]

lemma hres {u : Field I} (a : H Ω u) (s : U ⊆ Ω) : H U u :=
  ⟨h1gf (a.1.1.mono_measure (Measure.restrict_mono_set _ s))
    (fun i => (part a.1 i).res s),fun j => h1gf ((a.2 j).1.mono_measure
    (Measure.restrict_mono_set _ s)) fun i => (part (a.2 j) i).res s⟩
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {u : V (I ⊕ K) → V (I ⊕ K)}

variable {p q : Sc I}

lemma locx (a : LocallyLipschitz p) : LocallyLipschitz (p ∘ (xx : V (I ⊕ K) → V I)) :=
  a.comp (lx I K).lipschitz.locallyLipschitz

section
variable [DecidableEq I] [DecidableEq K]

lemma ldf (h : Slab U S A δ) (a : LocallyLipschitz p) :
    ∀ᵐ z ∂vol (tube U S δ), DifferentiableAt ℝ p (xx z) := by
  have k := (h.wr h.o).ofVol.ac.ae_le (h.bd.df (h.bd.loc a))
  exact (thin_w h.hd).toVol.ac.ae_le (h.mp.quasiMeasurePreserving.ae k)
def pdv (p : Sc I) (x : V I) (i : I) := pd i p x
def xpad (q : V I → V I) (z : V (I ⊕ K)) : V (I ⊕ K) := xy (q (xx z)) 0
lemma lip_h (h : Slab U S A δ) (a : LocallyLipschitz p) :
    HasH1Gradient (tube U S δ) (p ∘ xx) (xpad (pdv p)) := by
  have b := h.td.loc (locx a)
  refine h1gf (h.td.i b) fun i => (part_lip h.td b i).cg EventuallyEq.rfl ?_
  filter_upwards [h.ldf a] with z hz
  rcases i with i|i
  · exact (dx hz).1 i
  exact (dx hz).2 i
end

section
variable [DecidableEq K]

lemma test_s (h : Slab U S A δ) (hr : 0 < r) (s : tsupport p ⊆ U) :
    tsupport (h.chi r * (p ∘ xx)) ⊆ tube U S δ := by
  refine Subset.trans (b:= {z | r ≤ h.depth z} ∩ xx ⁻¹' tsupport p)
    (closure_minimal ?_ ((isClosed_le continuous_const h.depth_l.continuous).inter
      ((isClosed_tsupport p).preimage xc))) ?_
  · intro z hz
    refine ⟨show r ≤ h.depth z from le_of_not_gt fun e => hz (by simp [h.chi0 hr e.le]),?_⟩
    exact subset_tsupport p (show p (xx z) ≠ 0 from fun e => hz (by simp [e]))
  · intro z hz
    exact (h.depth_pos (s hz.2)).mp (hr.trans_le hz.1)
end

section
variable [DecidableEq I] [DecidableEq K]

lemma test_k (h : Slab U S A δ) (hr : 0 < r) (s : tsupport p ⊆ U) :
    HasCompactSupport (h.chi r * (p ∘ xx)) :=
  h.tb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
    ((h.test_s hr s).trans subset_closure)

lemma lift_trace (h : Slab U S A δ) (a : LocallyLipschitz p) (hr : 0 < r) (hl : r ≤ 1/2) :
    N (thin U S δ) ((h.collar r).indicator (p ∘ xx)) ≤
    scost K A*Real.sqrt r*N (base U S) p := by
  have e := h.trace (h.lip_h a) hr hl
  have v : (yy ∘ xpad (pdv p) : V (I ⊕ K) → V K) = 0 := rfl
  rw [v,h.nlift ((h.wr h.o).ofVol.ml (h.bd.cm a.continuous))] at e
  simpa [N] using e
end

end Slab
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {u : V (I ⊕ K) → V (I ⊕ K)}

variable {p q : Sc I}

def price (K : Type) [Fintype K] (A : ℝ) := 3*A^2*scost K A^2
lemma pr0 (K : Type) [Fintype K] (A : ℝ) : 0 ≤ price K A := by unfold price;positivity

lemma trace_pair (h : Slab U S A δ) (a : HasH1Gradient (tube U S δ) f u)
    (b : LocallyLipschitz p) (hr : 0 < r) (hl : 3*r ≤ 1/2) (i : I) :
    |∫ z, f z * (pd (.inl i) (h.chi r) z * p (xx z)) ∂thin U S δ| ≤
      price K A * (N (thin U S δ) f + δ*N (thin U S δ) (yy ∘ u)) * N (base U S) p := by
  let w := thin U S δ
  let z := h.collar (3*r)
  have d := (thin_w (S:=S) (U:=U) h.hd).ofVol
  have k : Bdd w (pd (.inl i) (h.chi r)) (A^2/r) :=
    ⟨by positivity,(mbpd _ _).aestronglyMeasurable,d.ac.ae_le (h.chi_pd hr i)⟩
  have rp : 0 < 3*r := by positivity
  have j : ML w (z.indicator (p ∘ xx)) :=
    (h.lift ((h.wr h.o).ofVol.ml (h.bd.cm b.continuous))).indicator h.col_meas
  have m := (d.ml a.1).indicator (h.col_meas (r:=3*r))
  have e := n2_mul m (k.mul j)
  refine le_trans (le_of_eq (congrArg abs ?_)) (e.trans ?_)
  · apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ h.collar (3*r)
    · simp [z,hy]
    simp [h.chip0 hr hy]
  · refine (mul_le_mul (h.trace a rp hl)
      ((k.est j).trans (mul_le_mul_of_nonneg_left (h.lift_trace b rp hl) k.nn))
        (nn _ _) ((nn _ _).trans (h.trace a rp hl))).trans_eq ?_
    unfold price
    have ee := Real.sq_sqrt rp.le
    generalize Real.sqrt (3*r) = t at ee ⊢
    field_simp
    ring_nf
    all_goals rw [ee]; ring
end Slab
end

/-! ## Removing the interior cutoff -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {u : V (I ⊕ K) → V (I ⊕ K)}

variable {p q : Sc I}

lemma tm (h : Slab U S A δ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : V (I ⊕ K) → E} (a : ML (vol (tube U S δ)) q) : ML (thin U S δ) q :=
  (thin_w h.hd).ofVol.ml a
section
variable [DecidableEq I] [DecidableEq K]

lemma dm (h : Slab U S A δ) (a : LocallyLipschitz p) (i) :
    ML (base U S) (pd i p) := (h.wr h.o).ofVol.ml (h.bd.dm (h.bd.loc a) i)
end

section
variable [DecidableEq K]

lemma lm (h : Slab U S A δ) (a : LocallyLipschitz p) :
    ML (base U S) p := (h.wr h.o).ofVol.ml (h.bd.cm a.continuous)
lemma bp (h : Slab U S A δ) (hr : 0 < r) : Bdd (thin U S δ) (h.chi r) 1 :=
  ⟨zero_le_one,(h.chi_l hr).continuous.aestronglyMeasurable,.of_forall fun x => by
    rw [abs_of_nonneg (h.chi01 hr x).1]; exact (h.chi01 hr x).2⟩
end

section
variable [DecidableEq I] [DecidableEq K]

lemma flux_weak (h : Slab U S A δ) (i : I) (a : Part (tube U S δ) (.inl i) f g)
    (b : LocallyLipschitz p) (s : tsupport p ⊆ U) (hr : 0 < r) :
    (∫ z, h.chi r z * (f z*pd i p (xx z) + g z*p (xx z)) ∂thin U S δ) =
      -(∫ z, f z * (pd (.inl i) (h.chi r) z * p (xx z)) ∂thin U S δ) := by
  let W := thin U S δ
  let F := h.chi r * (p ∘ xx)
  have l := lmull (h.chi_l hr) (locx b)
  have e := a.ibp h.td l (h.test_k hr s) (h.test_s hr s)
  have u := h.tm a.m
  have v := h.tm a.d
  have l1 := h.lift (h.lm b)
  have l2 := h.lift (h.dm b i)
  have k : (∫ z, f z*pd (.inl i) F z ∂W) = -(∫ z, g z*F z ∂W) := by
    unfold W thin
    rw [integral_smul_measure,integral_smul_measure,e,smul_neg]
  have j : (∫ z, f z*pd (.inl i) F z ∂W) =
      (∫ z, f z*(h.chi r z * pd i p (xx z)) ∂W) +
      ∫ z, f z*(pd (.inl i) (h.chi r) z * p (xx z)) ∂W := by
    simp_rw [mul_comm (pd (.inl i) (h.chi r) _) (p _)]
    erw [← integral_add (u.integrable_mul ((h.bp hr).mul l2))
      (u.integrable_mul (h.tm (h.td.cm_mul (locx b).continuous (h.td.dm (h.td.loc (h.chi_l hr)) (.inl i)))))]
    apply integral_congr_ae
    filter_upwards [(thin_w h.hd).ofVol.ac.ae_le (h.td.df (h.td.loc (h.chi_l hr))),
      (thin_w h.hd).ofVol.ac.ae_le (h.ldf b)] with z z1 z2
    have z3 : DifferentiableAt ℝ (p ∘ xx) z := z2.comp z (lx I K).differentiableAt
    unfold F
    simp only [Pi.mul_apply,pd,(z1.hasFDerivAt.mul z3.hasFDerivAt).fderiv,
      add_apply,smul_apply,smul_eq_mul]
    have e := (dx z2).1 i
    unfold pd at e
    rw [e];simp only [Function.comp_apply,pd];ring
  have w : (∫ z, h.chi r z * (f z*pd i p (xx z) + g z*p (xx z)) ∂W) =
      (∫ z, f z*(h.chi r z * pd i p (xx z)) ∂W) + ∫ z, g z*F z ∂W := by
    erw [← integral_add (u.integrable_mul ((h.bp hr).mul l2))
      (v.integrable_mul ((h.bp hr).mul l1))]
    exact integral_congr_ae (.of_forall fun x => by simp;ring)
  rw [w]
  linarith only [k,j]
end

end Slab
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {u : V (I ⊕ K) → V (I ⊕ K)}

variable {p q : Sc I}

lemma collar_lim (h : Slab U S A δ) (u : Integrable f (thin U S δ)) :
    Tendsto (fun r => ∫ z, h.chi r z * f z ∂thin U S δ) (𝓝[>] 0) (𝓝 (∫ z, f z ∂thin U S δ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖) ?_ ?_ u.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (h.bp hr).m.mul u.1
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (h.bp hr).b.mono (fun x hx => by
      rw [norm_mul,Real.norm_eq_abs (h.chi r x)]
      exact mul_le_of_le_one_left (norm_nonneg _) hx)
  filter_upwards [(thin_w h.hd).ofVol.ac.ae_le h.td.ae] with z hz
  have e := (h.depth_pos hz.1).mpr hz
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos e))] with r hr j
  rw [h.chi1 hr (by linarith : 2*r ≤ h.depth z),one_mul]

def co (u : V (I ⊕ K) → V (I ⊕ K)) (i : I) : Sc (I ⊕ K) := fun z => u z (.inl i)
lemma flux (h : Slab U S A δ) (i : I) (a : HasH1Gradient (tube U S δ) f u)
    (b : LocallyLipschitz p) (s : tsupport p ⊆ U) :
    |(∫ z, pd i p (xx z)*f z ∂thin U S δ) +
      (∫ z, p (xx z)*co u i z ∂thin U S δ)| ≤
      price K A * (N (thin U S δ) f + δ*N (thin U S δ) (yy ∘ u)) * N (base U S) p := by
  have l := part a (.inl i)
  have c := (h.lift (h.dm b i)).integrable_mul (h.tm a.1)
  have d := (h.lift (h.lm b)).integrable_mul (h.tm l.d)
  have z := (h.collar_lim (c.add d)).abs
  erw [integral_add c d] at z
  refine le_trans (le_of_eq rfl) (le_of_tendsto z ?_)
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/6))] with r hr he
  simp only [Pi.add_apply,Pi.mul_apply,Function.comp_apply,mul_comm (pd i p _) (f _),
    mul_comm (p _) (u _ _)]
  rw [h.flux_weak i l b s hr,abs_neg]
  exact h.trace_pair a b hr (by linarith) i
end Slab
end

/-! ## Correction for the varying section volume -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

section
variable [DecidableEq I]

def invg (S : V I → Set (V K)) (p : Sc I) := fun x => (gvol S x)⁻¹ * p x
end

lemma Fib.igl (h : Fib U S A) : OnLip U (fun x => (gvol S x)⁻¹) := by
  obtain ⟨c,l⟩ := h.glip
  let a := (2*(1/A))^Fintype.card K
  have ha : 0 < a := by have := h.pos;unfold a;positivity
  refine ⟨(a⁻¹*c*a⁻¹).toNNReal,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [Real.dist_eq,inv_sub_inv' (h.gp hx).ne' (h.gp hy).ne',abs_mul,abs_mul,
    abs_of_pos (inv_pos.mpr (h.gp hx)),abs_of_pos (inv_pos.mpr (h.gp hy)),
    Real.coe_toNNReal _ (by positivity),← Real.dist_eq,dist_comm (gvol S y)]
  exact (mul_le_mul (mul_le_mul (inv_anti₀ ha (h.glo hx)) (l.dist_le_mul _ hx _ hy)
    dist_nonneg (by positivity)) (inv_anti₀ ha (h.glo hy)) (inv_pos.mpr (h.gp hy)).le
    (by positivity)).trans_eq (by ring)

lemma Fib.divide (h : Fib U S A) {φ : Sc I} (a : LocallyLipschitz φ) (s : tsupport φ ⊆ U) :
    ∃ p, LocallyLipschitz p ∧ tsupport p ⊆ U ∧ EqOn p (invg S φ) U := by
  obtain ⟨p,l,e⟩ := h.igl.choose_spec.extend_real
  exact ⟨_,lmull l.locallyLipschitz a,tsupport_mul_subset_right.trans s,
    fun x hx => by simp only [Pi.mul_apply,invg,← e hx]⟩

lemma Fib.divnorm (h : Fib U S A) (o : IsOpen U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {φ p : Sc I}, ML (vol U) φ → EqOn p (invg S φ) U →
      N (base U S) p ≤ M*N (vol U) φ := by
  obtain ⟨m,hm,b⟩ := (h.wr o).ofVol.bound ℝ
  let a := (2*(1/A))^Fintype.card K
  have ha : 0 < a := by have := h.pos;unfold a;positivity
  have d : Bdd (vol U) (fun x => (gvol S x)⁻¹) a⁻¹ := by
    refine ⟨by positivity,h.igl.choose_spec.continuousOn.aestronglyMeasurable o.measurableSet,?_⟩
    filter_upwards [ae_restrict_mem o.measurableSet] with x hx
    rw [abs_of_pos (inv_pos.mpr (h.gp hx))]
    exact inv_anti₀ ha (h.glo hx)
  refine ⟨m*a⁻¹,by positivity,fun {φ p} u e => ?_⟩
  have k : p =ᵐ[vol U] invg S φ := (ae_restrict_mem o.measurableSet).mono fun _ hx => e hx
  rw [ng ((h.wr o).ofVol.ac.ae_eq k),mul_assoc]
  exact (b _ (d.mul u)).trans (mul_le_mul_of_nonneg_left (d.est u) hm)
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {u : V (I ⊕ K) → V (I ⊕ K)}

variable {p q : Sc I}

lemma ex_mul (h : Slab U S A δ) (b : ML (base U S) p) (a : ML (thin U S δ) f) :
    (∫ z, p (xx z)*f z ∂thin U S δ) = ∫ x, p x*av S δ f x ∂base U S :=
  h.ex_pair (ContinuousLinearMap.mul ℝ ℝ) b a

lemma ex_sub (h : Slab U S A δ) (b : ML (base U S) p) (d : ML (base U S) q)
    (a : ML (thin U S δ) f) :
    (∫ z, p (xx z)*(f-q ∘ xx : Sc (I ⊕ K)) z ∂thin U S δ) =
      ∫ x, p x*(av S δ f x-q x) ∂base U S := by
  rw [h.ex_mul b (a.sub (h.lift d))]
  let := h.fm
  apply integral_congr_ae
  filter_upwards [h.aeu,h.fibers (a.integrable (by norm_num)),
    h.fibers ((h.lift d).integrable (by norm_num))] with x hx i j
  have e := h.av_const hx q
  unfold av rows at e ⊢
  rw [show slice (f-q ∘ xx) x = slice f x - slice (q ∘ xx) x from rfl]
  simp only [Pi.sub_apply]
  rw [integral_sub i j,smul_sub,e]

lemma shifted (h : Slab U S A δ) (i : I) (a : HasH1Gradient (tube U S δ) f u)
    (b : LocallyLipschitz p) (s : tsupport p ⊆ U) (k : LocallyLipschitz q) :
    |(∫ x, pd i p x*(av S δ f x-q x) ∂base U S) +
      (∫ x, p x*(av S δ (co u i) x-pd i q x) ∂base U S)| ≤
      price K A * ((pcs K A A+1)*(δ*N (thin U S δ) (yy ∘ u)) +
        N (base U S) (av S δ f-q)) * N (base U S) p := by
  have l := h.flux i (subgrad a (h.lip_h k)) b s
  have d : ML (thin U S δ) (co u i) := h.tm (part a (.inl i)).d
  rw [← h.ex_sub (h.dm b i) (h.lm k) (h.tm a.1),← h.ex_sub (h.lm b) (h.dm k i) d]
  have e : yy ∘ (u-xpad (K:=K) (pdv q)) = yy ∘ u := by
    ext x j;change u x (.inr j) - 0 = _; exact sub_zero _
  rw [e] at l
  refine l.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (pr0 _ _)) (nn _ _))
  have j := (h.av_le (h.tm a.1)).1
  let w := av S δ f - q
  have hw := j.sub (h.lm k)
  have z : f - q ∘ xx = f - av S δ f ∘ xx + w ∘ xx := by
    ext x;simp [w]
  rw [z]
  refine (add_le_add_left ((n2_add ((h.tm a.1).sub (h.lift j)) (w ∘ xx)).trans
    (add_le_add (h.pcN a) (h.nlift hw).le)) _).trans_eq ?_
  ring
end Slab
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {u : V (I ⊕ K) → V (I ⊕ K)}

variable {p q : Sc I}

lemma subwork (h : Slab U S A δ) (i : I) {φ : Sc I}
    (l : LocallyLipschitz φ) (s : tsupport φ ⊆ U) (ep : EqOn p (invg S φ) U)
    (k : LocallyLipschitz q) (m : ML (base U S) (av S δ g)) :
    (∫ x, p x*(av S δ g x-pd i q x) ∂base U S) =
      (∫ x in U, av S δ g x*φ x) + ∫ x in U, q x*pd i φ x := by
  rw [base_int h.toFib h.o]
  have r := (h.wr h.o).toVol.ml m
  have v := h.bd.cm l.continuous
  have c := s.trans subset_closure
  have a := h.b.isCompact_closure.of_isClosed_subset (isClosed_tsupport φ) c
  have t := ibpl h.bd (h.bd.loc k) l a s i
  rw [t,← sub_eq_add_neg]
  erw [← integral_sub (r.integrable_mul v) ((h.bd.dm (h.bd.loc k) i).integrable_mul v)]
  apply integral_congr_ae
  filter_upwards [h.bd.ae] with x hx
  rw [smul_eq_mul,ep hx,invg,← mul_assoc,mul_inv_cancel_left₀ (h.gp hx).ne']
  simp only [Pi.mul_apply];ring
end Slab

lemma Cvg.dom {X : Type} [MeasurableSpace X] {μ ν : Measure X} {F : ℕ → X → ℝ} {f : X → ℝ}
    (h : Cvg μ F f) (l : Dom ν μ) : Cvg ν F f := by
  obtain ⟨c,_,b⟩ := l.bound ℝ
  refine ⟨l.ml h.m,fun n => l.ml (h.seq n),?_⟩
  exact squeeze_zero (fun _ => nn _ _) (fun n => b _ ((h.seq n).sub h.m))
    (by simpa using h.lim.const_mul c)
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {u : V (I ⊕ K) → V (I ⊕ K)}

variable {p q : Sc I}

lemma weak_mean (h : Slab U S A δ) (i : I) {φ : Sc I}
    (l : LocallyLipschitz φ) (s : tsupport φ ⊆ U) (b : LocallyLipschitz p)
    (sp : tsupport p ⊆ U) (ep : EqOn p (invg S φ) U)
    (a : HasH1Gradient (tube U S δ) f u) :
    |(∫ x in U, av S δ f x * pd i φ x) + (∫ x in U, av S δ (co u i) x*φ x)| ≤
      price K A*((pcs K A A+1)*(δ*N (thin U S δ) (yy ∘ u)))*N (base U S) p := by
  have w := h.wr h.o
  have m := (h.av_le (h.tm a.1)).1
  have d : ML (base U S) (av S δ (co u i)) := (h.av_le (h.tm (part a (.inl i)).d)).1
  let y := av S δ f
  let q := sm U y
  have e := smooth_lim h.bd (w.toVol.ml m)
  have z := e.dom w.ofVol
  have j := ((Cvg.const m).sub z)
  have a1 := (Cvg.const (h.dm b i)).pair j
  have a2 := e.pair (Cvg.const (h.bd.dm (h.bd.loc l) i))
  let v := ∫ x in U, av S δ (co u i) x*φ x
  have a3 := (a1.add (a2.const_add v)).abs
  let C := (pcs K A A+1)*(δ*N (thin U S δ) (yy ∘ u))
  have a4 := ((j.norm.const_add C).const_mul (price K A)).mul_const (N (base U S) p)
  have he : ∀ᶠ n in atTop, _ := Eventually.of_forall (fun n =>
    h.shifted i a b sp ((msmooth h.bd (w.toVol.ml m) n).of_le (m:=1) (by simp)).locallyLipschitz)
  have r := le_of_tendsto_of_tendsto a3 a4 (by
    filter_upwards [he] with n hn
    rw [h.subwork i l s ep ((msmooth h.bd (w.toVol.ml m) n).of_le
      (m:=1) (by simp)).locallyLipschitz d] at hn
    exact hn)
  simpa only [sub_self,Pi.zero_apply,mul_zero,integral_zero,zero_add,N,lpNorm_zero,add_zero,
    vol,add_comm v] using! r
end Slab
end

/-! ## Recovery of a weak derivative by Hilbert space duality -/

section
lemma dual_graph {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] H) (D : E →ₗ[ℝ] ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x, |D x| ≤ C*‖A x‖) :
    ∃ w : H, ‖w‖ ≤ C ∧ ∀ x, ⟪w,A x⟫ = D x := by
  obtain ⟨r,e⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have k (x : A.range) : A (r x) = x := congrArg Subtype.val (LinearMap.congr_fun e x)
  let F := D.comp r
  have b (x : A.range) : ‖F x‖ ≤ C * ‖x‖ := by
    simpa only [F,LinearMap.comp_apply,Real.norm_eq_abs,k,Submodule.coe_norm] using! h (r x)
  obtain ⟨g,eg,t⟩ := exists_extension_norm_eq A.range (F.mkContinuous C b)
  refine ⟨(InnerProductSpace.toDual ℝ H).symm g,?_,fun x => ?_⟩
  · rw [LinearIsometryEquiv.norm_map,t]
    exact F.mkContinuous_norm_le hc b
  rw [InnerProductSpace.toDual_symm_apply,show g (A x) = _ from eg (A.rangeRestrict x)]
  change D (r (A.rangeRestrict x)) = _
  have a := h (r (A.rangeRestrict x)-x)
  rw [map_sub,map_sub,k,show (A.rangeRestrict x : H) = A x by rfl,sub_self,norm_zero,mul_zero] at a
  exact sub_eq_zero.mp (abs_nonpos_iff.mp a)
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

section
variable [DecidableEq I]

def tests (U : Set (V I)) : Submodule ℝ (Sc I) where
  carrier := {φ | ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U}
  zero_mem' := ⟨contDiff_const,HasCompactSupport.zero,by simp⟩
  add_mem' := by
    rintro x y ⟨a,b,c⟩ ⟨d,e,f⟩
    exact ⟨a.add d,b.add e,(tsupport_add x y).trans (union_subset c f)⟩
  smul_mem' := by
    rintro r x ⟨a,b,c⟩
    have k : tsupport (r • x) ⊆ tsupport x := tsupport_smul_subset_right (fun _ => r) x
    exact ⟨a.const_smul r,(show IsCompact (tsupport x) from b).of_isClosed_subset
      (isClosed_tsupport _) k,k.trans c⟩
end

lemma ts (p : tests U) : ContDiff ℝ 1 (p:Sc I) ∧ HasCompactSupport (p:Sc I) ∧
    tsupport (p:Sc I) ⊆ U := p.2
lemma ts_m (p : tests U) : ML (vol U) (p:Sc I) :=
  ((ts p).1.continuous.memLp_of_hasCompactSupport (ts p).2.1).restrict _
section
variable [DecidableEq I]

lemma ts_d (p : tests U) (i) : ML (vol U) (pd i (p:Sc I)) :=
  pd_m (ts p).1 (ts p).2.1 i

def tval (U : Set (V I)) : tests U →ₗ[ℝ] L (vol U) ℝ where
  toFun p := (ts_m p).toLp _
  map_add' p q := MemLp.toLp_add (ts_m p) (ts_m q)
  map_smul' c p := MemLp.toLp_const_smul c (ts_m p)

def tder (U : Set (V I)) (i : I) : tests U →ₗ[ℝ] L (vol U) ℝ where
  toFun p := (ts_d p i).toLp _
  map_add' p q := by
    rw [← MemLp.toLp_add]
    apply Lp.ext
    refine (ts_d (p+q) i).coeFn_toLp.trans (EventuallyEq.trans
      (.of_forall fun x => congrFun ?_ x) (MemLp.coeFn_toLp _).symm)
    exact pd_add ((ts p).1.differentiable one_ne_zero) ((ts q).1.differentiable one_ne_zero) _
  map_smul' c p := by
    change _ = c • (ts_d p i).toLp _
    rw [← MemLp.toLp_const_smul]
    apply Lp.ext
    refine (ts_d (c • p) i).coeFn_toLp.trans (EventuallyEq.trans
      (.of_forall fun x => ?_) (MemLp.coeFn_toLp _).symm)
    simp [pd,fderiv_const_smul_field]
end
end

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

variable {f g : Sc I}

lemma weak_bound (i : I) (a : ML (vol U) f) (b : ML (vol U) g) {C : ℝ} (hc : 0 ≤ C)
    (r : ∀ φ : Sc I, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      |(∫ x in U, f x * pd i φ x) + (∫ x in U, g x*φ x)| ≤ C*N (vol U) φ) :
    ∃ w : Sc I, Part U i f w ∧ N (vol U) (g-w) ≤ C := by
  let D := (innerSL ℝ (a.toLp _)).toLinearMap.comp (tder U i) +
    (innerSL ℝ (b.toLp _)).toLinearMap.comp (tval U)
  have e (x : tests U) : D x = (∫ y in U, f y*pd i (x : Sc I) y) +
      ∫ y in U, g y*(x : Sc I) y := by
    change ⟪a.toLp _,(ts_d x i).toLp _⟫ + ⟪b.toLp _,(ts_m x).toLp _⟫ = _
    rw [n2_ip,n2_ip]
  obtain ⟨w,n,k⟩ := dual_graph (tval U) D hc (by
    intro x
    rw [e,show ‖tval U x‖ = _ from nm (ts_m x)]
    exact r _ (ts x).1 (ts x).2.1 (ts x).2.2)
  refine ⟨g-⇑w,⟨a,b.sub (Lp.memLp w),?_⟩,by rw [sub_sub_cancel,nlp];exact n⟩
  intro φ d j s
  let p : tests U := ⟨φ,d,j,s⟩
  have l := (k p).trans (e p)
  have v := n2_ip (Lp.memLp w) (ts_m p)
  rw [Lp.toLp_coeFn] at v
  have t := v.symm.trans l
  change (∫ x in U, w x*φ x) = (∫ x in U, f x*pd i φ x) + ∫ x in U, g x*φ x at t
  simp only [Pi.sub_apply,sub_mul]
  erw [integral_sub (b.integrable_mul (ts_m p)) ((Lp.memLp w).integrable_mul (ts_m p))]
  change _ = -((∫ x in U, g x*φ x) - ∫ x in U, w x*φ x)
  linarith only [t]
end

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

variable {f g : Sc I}

lemma Part.zero (m : Domain U) {i} (a : Part U i f g) (e : f =ᵐ[vol U] 0) :
    g =ᵐ[vol U] 0 := by
  have k (φ) (h : Probe U φ) : ∫ x in U, g x * φ x = 0 := by
    have z := a.w φ (h.sm.of_le (by simp)) h.cp h.sub
    apply neg_eq_zero.mp
    rw [← z]
    exact integral_eq_zero_of_ae (e.mono fun x hx => by simp [hx])
  obtain ⟨p,hp,l⟩ := (smooth_lim m a.d).measure.exists_seq_tendsto_ae
  filter_upwards [m.ae,l] with x hx r
  refine tendsto_nhds_unique r (tendsto_const_nhds.congr' ?_)
  filter_upwards [hp.tendsto_atTop.eventually (insets m.op isCompact_singleton
    (singleton_subset_iff.mpr hx))] with n hn
  rw [sm,moll_exp m]
  refine (k _ ⟨(ker I (p n)).1.sm.comp (contDiff_const.sub contDiff_id),
    (ker I (p n)).1.cs.comp_homeomorph (Homeomorph.subLeft x),?_⟩).symm
  intro y hy
  have z : x-y ∈ tsupport (kernel I (p n)) :=
    tsupport_comp_subset_preimage _ (show Continuous (fun a => x-a) by fun_prop) hy
  simpa using hn x (mem_singleton _) (x-y) z
end

/-! ## The commutator between averaging and horizontal differentiation -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {u : V (I ⊕ K) → V (I ⊕ K)} {f : Sc (I ⊕ K)}

def Comm (U : Set (V I)) (S : V I → Set (V K)) (C : ℝ) :=
  ∀ {δ}, 0 < δ → δ ≤ 1 → ∀ {f u}, HasH1Gradient (tube U S δ) f u →
    ∀ i, ∃ w : Sc I, Part U i (av S δ f) w ∧
      N (base U S) (av S δ (Slab.co u i)-w) ≤ C*δ*N (thin U S δ) (yy ∘ u)

lemma commute (h : Fib U S A) (o : IsOpen U) (b : Bornology.IsBounded U) :
    ∃ C, 0 ≤ C ∧ Comm U S C := by
  obtain ⟨M,hm,m⟩ := h.divnorm o
  have v := h.wr o
  obtain ⟨L,hl,l⟩ := v.ofVol.bound ℝ
  let D := Slab.price K A * (pcs K A A + 1) * M
  have hd : 0 ≤ D := by
    have := Slab.pr0 K A
    have := h.pos
    have := pc_nn K
    unfold D pcs;positivity
  refine ⟨L*D,mul_nonneg hl hd,?_⟩
  intro δ hp h1 f u a i
  have z : Slab U S A δ := ⟨h,o,b,hp,h1⟩
  have x := v.toVol.ml (z.av_le (z.tm a.1)).1
  have y : ML (vol U) (av S δ (Slab.co u i)) :=
    v.toVol.ml (z.av_le (z.tm (part a (.inl i)).d)).1
  let N₁ := N (thin U S δ) (yy ∘ u)
  have hn : 0 ≤ N₁ := nn _ _
  have k : 0 ≤ D*δ*N₁ := by positivity
  obtain ⟨w,hw,e⟩ := weak_bound i x y k (by
    intro φ d j s
    obtain ⟨p,l',sp,ep⟩ := h.divide d.locallyLipschitz s
    have q := z.weak_mean i d.locallyLipschitz s l' sp ep a
    have n := m (φ:=φ) ((d.continuous.memLp_of_hasCompactSupport j).restrict _) ep
    have a1 := h.pos
    have a2 := pc_nn K
    have a3 := Slab.pr0 K A
    refine q.trans ((mul_le_mul_of_nonneg_left n (by
      unfold pcs;exact mul_nonneg a3 (mul_nonneg (by positivity)
        (mul_nonneg hp.le (nn _ _))))).trans_eq ?_)
    unfold D N₁
    ring)
  exact ⟨w,hw,(l _ (y.sub hw.d)).trans ((mul_le_mul_of_nonneg_left e hl).trans_eq
    (by unfold N₁;ring))⟩
end

/-! ## Local patches and uniform density -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {d R : ℝ} {x : V I}

section
variable [DecidableEq I]

structure Regular (U : Set (V I)) (B R : ℝ) : Prop extends Domain U where
  one : 1 ≤ B
  pos : 0 < R
  patches : ∀ δ, 0 < δ → δ ≤ R → ∀ x ∈ U,
    ∃ P, P ⊆ U ∧ U ∩ ball x δ ⊆ P ∧ Patch P B δ
end

lemma patch_out (v : Patch P B δ) (hx : x ∈ P) :
    P ⊆ ball x (2*B*δ) := by
  obtain ⟨c⟩ := v
  intro y hy
  have k := c.dist_le (c.g y) (c.g x)
  rw [c.inv.2 hy,c.inv.2 hx] at k
  have b : dist (c.g y) (c.g x) < 2 := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans_lt (by linarith [ibox.mp (c.G hx),ibox.mp (c.G hy)])
  exact mem_ball.mpr (k.trans_lt ((mul_lt_mul_of_pos_left b c.a).trans_eq (by ring)))

namespace Regular
variable (h : Regular U B R)
lemma bp (h : Regular U B R) : 0 < B := one_pos.trans_le h.one
section
variable [DecidableEq I]

lemma fat (h : Regular U B R) (hd : 0 < δ) (le : δ ≤ R) (hx : x ∈ U) :
    (δ/B^2)^Fintype.card I ≤ vs (ball x δ ∩ U) := by
  have b := h.bp
  let r := δ/(2*B)
  have hr : 0 < r := by unfold r; positivity
  have l : r ≤ δ := div_le_self hd.le (by linarith [h.one])
  obtain ⟨P,sub,p,a⟩ := h.patches r hr (l.trans le) x hx
  have v := patch_out a (p ⟨hx,mem_ball_self hr⟩)
  rw [show 2*B*r = δ by unfold r;field_simp] at v
  obtain ⟨c⟩ := a
  have i := c.center.trans (subset_inter v sub)
  refine le_trans (le_of_eq ?_) (measureReal_mono i (h.bd.subset inter_subset_right).measure_lt_top.ne)
  rw [show volume.real _ = _ from vol_ball (c.f 0) (by positivity : 0 < 1/(B/r))]
  congr 1
  unfold r;field_simp
end

end Regular
end

/-! ## Integrating local estimates over their centers -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {d R : ℝ} {x : V I}

variable {X E F : Type} [MeasurableSpace X] [NormedAddCommGroup E] [NormedAddCommGroup F]
  {μ : Measure X} [IsFiniteMeasure μ] {π : X → V I} {u : X → E} {v : X → F}

section
variable [DecidableEq I]

def pn (μ : Measure X) (π : X → V I) (u : X → E) (r : ℝ) (x : V I) :=
  N (μ.restrict (π ⁻¹' ball x r)) u ^ 2
end

lemma pn_int (m : Domain U) (p : Measurable π) (a : ML μ u) (r : ℝ) :
    IntegrableOn (pn μ π u r) U ∧
    Integrable (fun z => vs (ball (π z) r ∩ U)*‖u z‖^2) μ ∧
    (∫ x in U, pn μ π u r x) = ∫ z, vs (ball (π z) r ∩ U)*‖u z‖^2 ∂μ := by
  let := m.fin
  let Z := {p : V I × X | dist (π p.2) p.1 < r}
  have hZ : MeasurableSet Z := measurableSet_lt ((p.comp measurable_snd).dist
    measurable_fst) measurable_const
  let g := Z.indicator (fun w => ‖u w.2‖^2)
  have i : Integrable g ((vol U).prod μ) :=
    (a.norm.integrable_sq.comp_snd _).indicator hZ
  have l : pn μ π u r = fun x => ∫ z, g (x,z) ∂μ := by
    funext x
    rw [pn,nsq (a.restrict _),← integral_indicator (p measurableSet_ball)]
    exact integral_congr_ae (.of_forall fun z => by
      by_cases k : dist (π z) x < r <;> simp [g,Z,mem_ball,k])
  have t : (fun z => vs (ball (π z) r ∩ U)*‖u z‖^2) = fun z => ∫ x, g (x,z) ∂vol U := by
    funext z
    have e : (fun x => g (x,z)) = (ball (π z) r).indicator (fun _ => ‖u z‖^2) := by
      funext x
      by_cases k : dist (π z) x < r <;> simp [g,Z,mem_ball,dist_comm x (π z),k]
    rw [e,integral_indicator measurableSet_ball,vol,Measure.restrict_restrict measurableSet_ball,
      setIntegral_const,smul_eq_mul];rfl
  rw [l,t]
  exact ⟨i.integral_prod_left,i.integral_prod_right,integral_integral_swap (f:=fun x z => g (x,z)) i⟩
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {d R : ℝ} {x : V I}

variable {X E F : Type} [MeasurableSpace X] [NormedAddCommGroup E] [NormedAddCommGroup F]
  {μ : Measure X} [IsFiniteMeasure μ] {π : X → V I} {u : X → E} {v : X → F}

def pack (I : Type) [Fintype I] (B : ℝ) := Real.sqrt ((4*B^3)^Fintype.card I)

lemma Regular.pack (h : Regular U B R) (hd : 0 < δ) (le : δ ≤ R)
    (p : Measurable π) (e : ∀ᵐ z ∂μ, π z ∈ U) (a : ML μ u) (b : ML μ v) (hc : 0 ≤ C)
    (q : ∀ P, P ⊆ U → Patch P B δ →
      N (μ.restrict (π ⁻¹' P)) u ≤ C*N (μ.restrict (π ⁻¹' P)) v) :
    N μ u ≤ _root_.P.pack I B * C * N μ v := by
  let t := 2*B*δ
  have bp := h.bp
  have tp : 0 < t := by unfold t;positivity
  obtain ⟨i,j,l⟩ := pn_int h.toDomain p a δ
  obtain ⟨i',j',l'⟩ := pn_int h.toDomain p b t
  have low : (δ/B^2)^Fintype.card I*N μ u^2 ≤ ∫ x in U, pn μ π u δ x := by
    rw [nsq a,← integral_const_mul,l]
    exact integral_mono_ae (a.norm.integrable_sq.const_mul _) j
      (e.mono fun z hz => mul_le_mul_of_nonneg_right (h.fat hd le hz) (sq_nonneg _))
  have high : (∫ x in U, pn μ π v t x) ≤ (2*t)^Fintype.card I*N μ v^2 := by
    rw [nsq b,← integral_const_mul,l']
    refine integral_mono_ae j' (b.norm.integrable_sq.const_mul _) (.of_forall fun z => ?_)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← vol_ball (π z) tp]
    exact measureReal_mono inter_subset_left isBounded_ball.measure_lt_top.ne
  have mid : (∫ x in U, pn μ π u δ x) ≤ C^2 * ∫ x in U, pn μ π v t x := by
    rw [← integral_const_mul]
    refine integral_mono_ae i (i'.const_mul _) ?_
    filter_upwards [h.toDomain.ae] with x hx
    obtain ⟨P,s,y,k⟩ := h.patches δ hd le _ hx
    have r := patch_out k (y ⟨hx,mem_ball_self hd⟩)
    have z : μ.restrict (π ⁻¹' ball x δ) ≤ μ.restrict (π ⁻¹' P) :=
      Measure.restrict_mono_ae (e.mono fun z hz h' => y ⟨hz,h'⟩)
    have w := (nmeas (a.restrict _) z).trans ((q P s k).trans
      (mul_le_mul_of_nonneg_left (nmeas (b.restrict _) (Measure.restrict_mono_set _
        (preimage_mono (f:=π) r))) hc))
    exact (pow_le_pow_left₀ (nn _ _) w 2).trans_eq (mul_pow _ _ _)
  have k := low.trans (mid.trans (mul_le_mul_of_nonneg_left high (sq_nonneg _)))
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hc) (nn _ _))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (δ/B^2)^Fintype.card I)
  refine k.trans_eq ?_
  rw [mul_pow (_ * C),mul_pow (Real.sqrt _) C,Real.sq_sqrt (by positivity)]
  have E : (2*t)^Fintype.card I = (δ/B^2)^Fintype.card I*(4*B^3)^Fintype.card I := by
    rw [← mul_pow]
    unfold t;congr 1;field_simp;ring
  rw [E];ring
end

section
variable {X E F : Type} [MeasurableSpace X] [NormedAddCommGroup E] [NormedAddCommGroup F]
  {μ : Measure X} {u : X → E} {v : X → F}
  {I : Type} [Fintype I]

lemma nnorm (h : ML μ u) : N μ (fun x => ‖u x‖) = N μ u := by
  rw [← nm h,← nm h.norm,Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm]

lemma nprod (a : ML μ u) (b : ML μ v) :
    N μ (fun x => (u x,v x)) ≤ N μ u + N μ v := by
  rw [← nnorm a,← nnorm b]
  refine le_trans ?_ (lpNorm_add_le a.norm (g:=fun x => ‖v x‖) (by norm_num))
  apply nmono (memLp_prod_iff.mpr ⟨a,b⟩) (a.norm.add b.norm)
  exact .of_forall fun x => by
    simp only [Prod.norm_def,Pi.add_apply,Real.norm_eq_abs]
    exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))).trans (le_abs_self _)

set_option maxHeartbeats 40000 in
lemma npi {a : I → X → E} (h : ∀ i, ML μ (a i)) :
    N μ (fun x i => a i x) ≤ ∑ i, N μ (a i) := by
  let w := fun i x => ‖a i x‖
  have b (i) : ML μ (w i) := (h i).norm
  have l := n2_sum b
  have v : ML μ (fun x i => a i x) := memLp_pi_iff.mpr h
  have z : ML μ (fun x => ∑ i, w i x) := memLp_finsetSum _ (fun i _ => b i)
  refine (nmono v z ?_).trans (l.trans_eq (Finset.sum_congr rfl fun i _ => nnorm (h i)))
  filter_upwards with x
  have nz (i : I) : 0 ≤ w i x := norm_nonneg (a i x)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (∑ i, w i x))).mpr
  intro i
  exact (Finset.single_le_sum (f:=fun j => w j x) (fun j _ => nz j) (Finset.mem_univ i)).trans
    (le_abs_self (∑ j, w j x))

lemma npi' {q : X → I → E} {C : ℝ} (h : ML μ q)
    (e : ∀ i, N μ (fun x => q x i) ≤ C) : N μ q ≤ Fintype.card I*C := by
  refine (npi (memLp_pi_iff.mp h)).trans ((Finset.sum_le_sum fun i _ => e i).trans_eq ?_)
  simp
end

/-! ## Korn inequality on the base -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {d R : ℝ} {x : V I}

def kval (I : Type) [Fintype I] (C : ℝ) := 2 + Fintype.card I*(Fintype.card I*C)
lemma buildK (hc : 0 ≤ C)
    (a : ∀ v, H U v → ∀ i j, N (vol U) (mat v i j) ≤ C*energy U v) : Korn U := by
  refine ⟨kval I C,by unfold kval;positivity,fun v h => ?_⟩
  have m := hm h
  have b := mc (str I) m
  have w : N (vol U) (fun x => (v x).2.2) ≤ energy U v := nmono m.snd.snd b
    (.of_forall fun x => (norm_snd_le (str I (v x)).2).trans (norm_snd_le (str I (v x))))
  have y := npi' m.snd.fst (C:=Fintype.card I * (C*energy U v)) fun i =>
    npi' (memLp_pi_iff.mp m.snd.fst i) (a v h i)
  refine (nprod m.fst m.snd).trans ((add_le_add (nval m)
    ((nprod m.snd.fst m.snd.snd).trans (add_le_add y w))).trans_eq ?_)
  unfold kval energy;ring

def stackK (I J : Type) [Fintype I] [Fintype J] (A B : ℝ) :=
  pack I A * ks J B

lemma pack0 (I : Type) [Fintype I] (A : ℝ) : 0 ≤ pack I A := Real.sqrt_nonneg _
lemma stackK0 (I J : Type) [Fintype I] [Fintype J] (A : ℝ) (hb : 0 < B) :
    0 ≤ stackK I J A B := mul_nonneg (pack0 _ _) (ks0 J hb).2

lemma Regular.korn (h : Regular U B R) : Korn U := by
  let r := min R 1
  have p : 0 < r := lt_min h.pos one_pos
  let := h.toDomain.fin
  refine buildK (div_nonneg (stackK0 I I B h.bp) p.le) fun v hv i j => ?_
  let f := r • mat v i j
  have k := h.pack p (min_le_left _ _) measurable_id h.toDomain.ae
    ((mm hv i j).const_smul r) (mc (str I) (hm hv)) (ks0 I h.bp).2
  rw [div_mul_eq_mul_div,le_div_iff₀ p,mul_comm,← nscale p.le]
  apply k
  rintro P s ⟨c⟩
  rw [preimage_id,vol,Measure.restrict_restrict_of_subset s,nscale p.le]
  exact c.scaled h.bp p (min_le_right _ _) (hres hv s) i j
end

/-! ## Fluctuations within the sections -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {u : V (I ⊕ K) → V (I ⊕ K)}

variable {p q : Sc I}

def fl (S : V I → Set (V K)) (δ : ℝ) (f : Sc (I ⊕ K)) :=
  f - av S δ f ∘ xx
lemma flm (h : Slab U S A δ) (a : ML (vol (tube U S δ)) f) :
    ML (vol (tube U S δ)) (fl S δ f) :=
  a.sub ((thin_w h.hd).toVol.ml (h.lift (h.av_le (h.tm a)).1))

lemma fln (h : Slab U S A δ) (a : ML (vol (tube U S δ)) f) (d : ℝ) :
    N (vol (tube U S δ)) (fl S δ f) ≤ 2*N (vol (tube U S δ)) (fun x => f x-d) := by
  let := h.fm
  have u := h.tm a
  let c := fun _ : V (I ⊕ K) => d
  have j : ML (vol (tube U S δ)) c := h.td.cm continuous_const
  have e := u.sub (h.tm j)
  have b := h.av_le e
  have r : fl S δ f =ᵐ[thin U S δ] f-c-av S δ (f-c) ∘ xx := by
    have g := h.fibers (u.integrable (by norm_num))
    have v := h.fibers ((h.tm j).integrable (by norm_num))
    filter_upwards [h.mp.quasiMeasurePreserving.ae (h.aeu.and (g.and v))] with z hz
    obtain ⟨hx,l,t⟩ := hz
    have m : av S δ c (xx z) = d := h.av_const hx (fun _ => d)
    have k : av S δ (f-c) (xx z) = av S δ f (xx z) - d := by
      rw [← m]
      unfold av rows
      simp only [slice,Pi.sub_apply]
      erw [integral_sub l t,smul_sub];rfl
    simp only [fl,Pi.sub_apply,Function.comp_apply,k]
    unfold c;ring
  have k := nsub e (h.lift b.1)
  rw [← ng r,h.nlift b.1,h.norm_scale (h.flm a),h.norm_scale (a.sub j)] at k
  rw [h.norm_scale (a.sub j)] at b
  have p := h.hd
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.sqrt ((δ^Fintype.card K)⁻¹))
  refine k.trans ((add_le_add_right b.2 _).trans_eq ?_)
  change _ = _ * (2 * N (vol (tube U S δ)) (f-c))
  ring
end Slab
end

/-! ## Thin patches at the thickness scale -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {v : Field (I ⊕ K)} {R : ℝ}

lemma tres (s : P ⊆ U) (o : IsOpen P) :
    (vol (tube U S δ)).restrict (xx ⁻¹' P) = vol (tube P S δ) := by
  rw [vol,Measure.restrict_restrict (xc.measurable o.measurableSet)]
  congr 1
  ext z
  exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,s a.1,a.2⟩⟩

section
variable [DecidableEq I] [DecidableEq K]

lemma tpack (h : Slab U S A δ) (g : Regular U B R) (l : δ ≤ R)
    (a : ML (vol (tube U S δ)) f) (b : H (tube U S δ) v) (hc : 0 ≤ C)
    (q : ∀ P, Slab P S A δ → H (tube P S δ) v →
      ∀ _ : Bip (box (I ⊕ K)) (tube P S δ) (ck A B * δ) (ck A B / δ),
        N (vol (tube P S δ)) f ≤ C*energy (tube P S δ) v) :
    N (vol (tube U S δ)) f ≤ pack I B*C*energy (tube U S δ) v := by
  let := h.td.fin
  apply g.pack h.hd l xc.measurable (h.td.ae.mono fun z hz => hz.1)
    a (mc (str _) (hm b)) hc
  intro P s w
  obtain ⟨c⟩ := h.patch w s g.one h.hd h.h1
  obtain ⟨p⟩ := w
  rw [tres s p.domain.op]
  exact q P ⟨h.res s,p.domain.op,p.domain.bd,h.hd,h.h1⟩
    (hres b (tube_le s)) c
end

end Slab
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {v : Field (I ⊕ K)} {R : ℝ}

lemma ckp (h : Slab U S A δ) (g : Regular U B R) : 0 < ck A B := by
  have := h.pos
  have := g.bp
  unfold ck;positivity

section
variable [DecidableEq I] [DecidableEq K]

lemma tscale (h : Slab U S A δ) (g : Regular U B R) (l : δ ≤ R)
    (a : H (tube U S δ) v) (i j) :
    δ*N (vol (tube U S δ)) (mat v i j) ≤
      stackK I (I ⊕ K) B (ck A B)*energy (tube U S δ) v := by
  rw [← nscale h.hd.le]
  apply h.tpack g l ((mm a i j).const_smul δ) a (ks0 _ (h.ckp g)).2
  intro P p b c
  rw [nscale h.hd.le]
  exact c.scaled (h.ckp g) h.hd h.h1 b i j

lemma tkorn (h : Slab U S A δ) (g : Regular U B R) (l : δ ≤ R) :
    Korn (tube U S δ) := by
  refine buildK (div_nonneg (stackK0 I (I ⊕ K) B (h.ckp g)) h.hd.le) fun v a i j => ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ h.hd,mul_comm]
  exact h.tscale g l a i j

abbrev en (U : Set (V I)) (S : V I → Set (V K)) (δ : ℝ) (v : Field (I ⊕ K)) :=
  N (thin U S δ) (str (I ⊕ K) ∘ v)

lemma transcale (h : Slab U S A δ) (a : ML (vol (tube U S δ)) f) (b : H (tube U S δ) v)
    (e : N (vol (tube U S δ)) f ≤ C*energy (tube U S δ) v) :
    N (thin U S δ) f ≤ C*en U S δ v := by
  unfold en
  rw [h.norm_scale a,h.norm_scale (mc (str _) (hm b)),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg _)

lemma flmat (h : Slab U S A δ) (g : Regular U B R) (l : δ ≤ R)
    (a : H (tube U S δ) v) (i j) :
    N (thin U S δ) (fl S δ (mat v i j)) ≤
    pack I B*(2*kk (I ⊕ K) (ck A B) (ck A B))*en U S δ v := by
  have d := h.flm (mm a i j)
  apply h.transcale d a
  apply h.tpack g l d a (mul_nonneg (by norm_num) (ks0 _ (h.ckp g)).1)
  intro P p b c
  obtain ⟨Q,k⟩ := c.korn b
  rw [(unscale (I:=I ⊕ K) (h.ckp g) h.hd).1] at k
  rw [mul_assoc]
  exact (p.fln (mm b i j) (Q i j)).trans (mul_le_mul_of_nonneg_left (k i j) (by norm_num))
end

end Slab
end

/-! ## Uniform control of mixed derivatives with the mean constraint -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {v : Field (I ⊕ K)} {R : ℝ}

abbrev vy (v : Field (I ⊕ K)) (i : I ⊕ K) := yy ∘ fun z => (v z).2.1 i

lemma vym (h : Slab U S A δ) (a : H (tube U S δ) v) (i) :
    ML (thin U S δ) (vy v i) :=
  mc (ly I K) (h.tm (a.2 i).2.1)

lemma vy_sc (h : Slab U S A δ) (g : Regular U B R) (l : δ ≤ R)
    (a : H (tube U S δ) v) (i) :
    δ*N (thin U S δ) (vy v i) ≤
    Fintype.card K*(stackK I (I ⊕ K) B (ck A B)*en U S δ v) := by
  rw [← nscale h.hd.le]
  apply npi' ((h.vym a i).const_smul δ)
  intro j
  apply h.transcale ((mm a i (.inr j)).const_smul δ) a
  rw [nscale h.hd.le]
  exact h.tscale g l a _ _

lemma vy_mean (h : Slab U S A δ) (g : Regular U B R) (l : δ ≤ R)
    (b : 0 ≤ C) (m : Comm U S C) (a : H (tube U S δ) v) (d : Adm U S δ (fld v))
    (i : I) (j : K) :
    N (base U S) (av S δ (mat v (.inr j) (.inl i))) ≤
    C*(Fintype.card K*stackK I (I ⊕ K) B (ck A B))*en U S δ v := by
  obtain ⟨w,p,e⟩ := m h.hd h.h1 (a.2 (.inr j)) i
  have z : av S δ (rot v (.inr j)) =ᵐ[vol U] 0 := by
    filter_upwards [d] with x hx
    unfold av
    erw [hx j,smul_zero];rfl
  have k := (h.wr h.o).ofVol.ac.ae_eq (Part.zero h.bd p z)
  have q := ng ((Filter.EventuallyEq.rfl (f:=av S δ (mat v (.inr j) (.inl i)))).sub k)
  rw [sub_zero] at q
  rw [← q]
  refine e.trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h.vy_sc g l a (.inr j)).trans_eq
    (mul_assoc _ _ _).symm) b
end Slab
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {v : Field (I ⊕ K)} {R : ℝ}

lemma mixed (g : Regular U B R) (b : 0 ≤ C) (m : Comm U S C) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {δ}, Slab U S A δ → δ ≤ R →
    ∀ {v}, H (tube U S δ) v → Adm U S δ (fld v) → ∀ i : I,
      N (thin U S δ) (vy v (.inl i)) ≤ D*en U S δ v := by
  let T := ck A B
  let L := 2 + (pack I B*(2*kk (I ⊕ K) T T) +
    C*(Fintype.card K*stackK I (I ⊕ K) B T))
  refine ⟨max 1 (Fintype.card K*L),le_max_left _ _,?_⟩
  intro δ h l v a d i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (nn _ _))
  rw [mul_assoc]
  apply npi' (h.vym a (.inl i))
  intro j
  let f := mat v (.inr j) (.inl i)
  let r := mat v (.inl i) (.inr j)
  have q : ML (thin U S δ) f := h.tm (mm a _ _)
  have u : ML (thin U S δ) r := h.tm (mm a _ _)
  have e := n2_add (h.tm (h.flm (mm a (.inr j) (.inl i)))) (av S δ f ∘ xx)
  change N _ (f - _ + _) ≤ _ at e
  rw [sub_add_cancel,h.nlift (h.av_le q).1] at e
  have k := e.trans (add_le_add (h.flmat g l a _ _) (h.vy_mean g l b m a d i j))
  have z := nsub (u.add q) q
  rw [add_sub_cancel_right] at z
  refine z.trans ((add_le_add (h.transcale ((mm a _ _).add (mm a _ _)) a
    (em a (.inl i) (.inr j))) k).trans_eq ?_)
  unfold L T;ring
end Slab
end

/-! ## Construction of the averaged test field -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {v : Field (I ⊕ K)} {R : ℝ}

lemma avgH (h : Slab U S A δ) (m : Comm U S C)
    (a : H (tube U S δ) v) (T : J I →L[ℝ] ℝ) (G : J I →L[ℝ] V I)
    {u : V (I ⊕ K) → V (I ⊕ K)}
    (b : HasH1Gradient (tube U S δ) (T ∘ cut I K ∘ v) u)
    (e : ∀ z i, G (cut I K (v z)) i = u z (.inl i)) :
    ∃ w, HasH1Gradient U (T ∘ mid S δ v) w ∧
    N (base U S) (G ∘ mid S δ v - w) ≤
    Fintype.card I * (C*δ*N (thin U S δ) (yy ∘ u)) := by
  let := h.fm
  have r := h.wr h.o
  have d := mc (cut I K) (h.tm (hm a))
  have l := d.integrable (by norm_num)
  have n := (h.av_le d).1
  choose p hp k using m h.hd h.h1 b
  let w := fun x i => p i x
  have A : HasH1Gradient U (T ∘ mid S δ v) w := by
    refine h1gf (r.toVol.ml (mc T n)) fun i => ?_
    exact (hp i).cg (r.toVol.ac.ae_eq (h.av_cl (fun _ => T) l)) .rfl
  refine ⟨w,A,npi' ((mc G n).sub (r.ofVol.ml A.2.1)) (fun i => ?_)⟩
  refine le_trans (le_of_eq (ng ?_)) (k i)
  let L := (ContinuousLinearMap.proj i).comp G
  have x := h.av_cl (fun _ => L) l
  change av S δ (fun z => G (cut I K (v z)) i) =ᵐ[base U S] _ at x
  simp only [e] at x
  filter_upwards [x] with y hy
  exact congrArg (fun t => t - p i y) hy.symm

lemma vertical_d (h : Slab U S A δ) (a : H (tube U S δ) v) :
    N (thin U S δ) (yy ∘ (fld v).displacementGrad) ≤ en U S δ v := by
  apply nmono (mc (ly I K) (h.tm a.1.2.1)) (mc (str _) (h.tm (hm a)))
  filter_upwards with z
  let x := str (I ⊕ K) (v z)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro j
  exact (norm_le_pi_norm x.2.2 (.inr j)).trans
    ((norm_snd_le x.2).trans (norm_snd_le x))
end Slab
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {v : Field (I ⊕ K)} {R : ℝ}

set_option maxHeartbeats 180000 in
lemma testEst (G : Fib U S A) (g : Regular U B R) : TestEst U S := by
  obtain ⟨C,hc,m⟩ := commute G g.op g.bd
  obtain ⟨D,hd,l⟩ := mixed (A:=A) g hc m
  let n : ℝ := Fintype.card I
  have nn' : 0 ≤ n := Nat.cast_nonneg _
  have d0 := one_pos.trans_le hd
  refine ⟨n*(n*(C*D)) + n*C,R,by positivity,g.pos,?_⟩
  intro δ p b le
  let h : Slab U S A δ := ⟨G,g.op,g.bd,p,b⟩
  refine ⟨h.tkorn g le,fun v a d => ?_⟩
  let R₁ : J I →L[ℝ] Z I := .fst ℝ _ _
  let D₁ : J I →L[ℝ] M I × V I := .snd ℝ _ _
  let r := (ContinuousLinearMap.fst ℝ _ _).comp R₁
  let r' := (ContinuousLinearMap.fst ℝ _ _).comp D₁
  obtain ⟨q,hq,k⟩ := h.avgH m a ((ContinuousLinearMap.snd ℝ _ _).comp R₁)
    ((ContinuousLinearMap.snd ℝ _ _).comp D₁) a.1 (fun _ _ => rfl)
  choose W e y using fun i : I =>
    h.avgH m a ((ContinuousLinearMap.proj i).comp r)
      ((ContinuousLinearMap.proj i).comp r') (a.2 (.inl i)) (fun _ _ => rfl)
  let z : Field I := fun x => ((mid S δ v x).1,fun i => W i x,q x)
  have hz : H U z := ⟨hq,e⟩
  refine ⟨z,hz,.rfl,?_⟩
  have M := (h.av_le (mc (cut I K) (h.tm (hm a)))).1.sub ((G.wr g.op).ofVol.ml (hm hz))
  have u := npi' M.snd.fst (C:=n*(C*δ*(D*en U S δ v))) (fun i =>
    (y i).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (l h le a d i) (by positivity)) nn'))
  have w := k.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.vertical_d a) (by positivity)) nn')
  have j : (fun x => (mid S δ v - z) x |>.1) = 0 := by
    funext x
    exact sub_self _
  have t := nprod M.fst M.snd
  unfold mid at j
  rw [j,show N (base U S) (0 : V I → Z I) = 0 by simp [N],zero_add] at t
  refine t.trans ((nprod M.snd.fst M.snd.snd).trans ((add_le_add u w).trans_eq ?_))
  unfold n en;ring
end Slab
end

/-! ## Regularity of the base from the boundary charts -/

section
open Metric
variable {I : Type} [Fintype I] {U D W : Set (V I)}
  {A B C r δ : ℝ} {x y : V I} {f g : V I → V I}

lemma boxBall (x : V I) (p : 0 < r) :
    Nonempty (Bip (box I) (ball x r) r r⁻¹) := by
  let h := fun z : V I => x + r • z
  have e (z w) : dist (h z) (h w) = r * dist z w := by
    simp only [h,dist_add_left,dist_smul₀,Real.norm_eq_abs,abs_of_pos p]
  have a : LeftInvOn (fun z => r⁻¹ • (z-x)) h (box I) := by
    intro z hz
    simp only [h,add_sub_cancel_left,inv_smul_smul₀ p.ne']
  have j : BijOn h (box I) (ball x r) := by
    refine ⟨?_,a.injOn,?_⟩
    · intro z hz
      rw [mem_ball,show x = h 0 by simp [h],e,dist_zero_right]
      exact mul_lt_of_lt_one_right p (ibox.mp hz)
    · intro z hz
      refine ⟨r⁻¹ • (z-x),?_,?_⟩
      · rw [ibox,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_lt_iff₀ p,
          mul_one,← dist_eq_norm]
        exact hz
      · simp [h,smul_inv_smul₀ p.ne']
  obtain ⟨c,_⟩ := make_bip j p (inv_pos.mpr p) (fun z _ w _ => (e z w).le)
    (fun z _ w _ => by rw [e,inv_mul_cancel_left₀ p.ne'])
  exact ⟨c⟩

lemma ballPatch (hp : 0 < δ) (a : 1 ≤ A) (l : Upper (ball x (A*δ)) g A)
    (k : ∀ z ∈ ball x (A*δ), ∀ w ∈ ball x (A*δ), dist z w ≤ A * dist (g z) (g w)) :
    Patch (g '' ball x (A*δ)) (A*A) δ := by
  have p := one_pos.trans_le a
  obtain ⟨c⟩ := boxBall x (mul_pos p hp)
  have j : InjOn g (ball x (A*δ)) := by
    intro z hz w hw e
    have h := k z hz w hw
    rw [e,dist_self,mul_zero] at h
    exact dist_le_zero.mp h
  obtain ⟨d,_⟩ := make_bip j.bijOn_image p p l k
  apply (c.join d).enlarge
  · rw [mul_assoc]
  · rw [mul_inv, mul_assoc, mul_comm δ⁻¹,← mul_assoc,inv_mul_cancel₀ p.ne',div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le a a) (by positivity)
end

section
open Metric
variable {I : Type} [Fintype I] {U D W : Set (V I)}
  {A B C r δ : ℝ} {x y : V I} {f g : V I → V I}

section
variable [DecidableEq I]

def piece (U : Set (V I)) (B δ : ℝ) (x : V I) :=
  ∃ P, P ⊆ U ∧ U ∩ ball x δ ⊆ P ∧ Patch P B δ

def nearP (U D : Set (V I)) :=
  ∃ B r : ℝ, 1 ≤ B ∧ 0 < r ∧
    ∀ x ∈ D, x ∈ U → ∀ δ, 0 < δ → δ ≤ r → piece U B δ x
end

lemma upiece (l : A ≤ B) (p : 0 < δ) (q : piece U A δ x) : piece U B δ x := by
  obtain ⟨P,h,k,⟨c⟩⟩ := q
  exact ⟨P,h,k,c.enlarge (by gcongr) (by gcongr)⟩

lemma nearReg (d : Domain U)
    (a : ∀ x ∈ closure U, ∃ D ∈ 𝓝 x, nearP U D) : ∃ B r, Regular U B r := by
  have z : nearP U (closure U) := by
    apply d.bd.isCompact_closure.induction_on (p:=nearP U)
    · exact ⟨1,1,le_rfl,one_pos,fun _ i => i.elim⟩
    · rintro S T s ⟨B,r,b,p,k⟩
      exact ⟨B,r,b,p,fun x hx => k x (s hx)⟩
    · rintro S T ⟨A,r,b,p,k⟩ ⟨B,t,c,q,h⟩
      refine ⟨max A B,min r t,b.trans (le_max_left _ _),lt_min p q,?_⟩
      rintro x (e|e) hx δ l u
      · exact upiece (le_max_left _ _) l (k x e hx δ l (u.trans (min_le_left _ _)))
      · exact upiece (le_max_right _ _) l (h x e hx δ l (u.trans (min_le_right _ _)))
    · intro x hx
      obtain ⟨D,h,k⟩ := a x hx
      exact ⟨D,mem_nhdsWithin_of_mem_nhds h,k⟩
  obtain ⟨B,r,b,p,k⟩ := z
  exact ⟨B,r,d,b,p,fun δ h l x hx => k x (subset_closure hx) hx δ h l⟩

lemma innerP (e : U ∈ 𝓝 x) : ∃ D ∈ 𝓝 x, nearP U D := by
  obtain ⟨r,p,h⟩ := Metric.mem_nhds_iff.mp e
  have q := half_pos p
  refine ⟨ball x (r/2),ball_mem_nhds _ q,1,r/2,le_rfl,q,?_⟩
  intro y hy _ δ l u
  obtain ⟨c⟩ := boxBall y l
  refine ⟨ball y δ,?_,inter_subset_right,?_⟩
  · intro z hz
    exact h (mem_ball.mpr ((dist_triangle z y x).trans_lt (by
      linarith [mem_ball.mp hz,mem_ball.mp hy])))
  · simp only [Patch,one_mul,one_div];exact ⟨c⟩
end

section
open Metric
variable {I : Type} [Fintype I] {U D W : Set (V I)}
  {A B C r δ : ℝ} {x y : V I} {f g : V I → V I}

section
variable [DecidableEq I]

structure Flat (U D W : Set (V I)) (f g : V I → V I) (i : I) : Prop where
  op : IsOpen D
  ow : IsOpen W
  bij : BijOn f D W
  inv : InvOn g f D W
  df : ContDiffOn ℝ ⊤ f D
  dg : ContDiffOn ℝ ⊤ g W
  pos : f '' (U ∩ D) = W ∩ {y | 0 < y i}
end

namespace Flat
variable {i : I}

lemma iff (h : Flat U D W f g i) (e : x ∈ D) : x ∈ U ↔ 0 < f x i := by
  constructor
  · intro hx
    have k : f x ∈ f '' (U ∩ D) := ⟨_,⟨hx,e⟩,rfl⟩
    rw [h.pos] at k
    exact k.2
  · intro p
    have k : f x ∈ f '' (U ∩ D) := by rw [h.pos];exact ⟨h.bij.mapsTo e,p⟩
    obtain ⟨z,hz,a⟩ := k
    exact h.bij.injOn hz.2 e a ▸ hz.1
end Flat

section
variable [DecidableEq I]

lemma shiftBall (i : I) (l : 0 < r) (e : 0 < y i) :
    ∃ w : V I, ball y r ∩ {z | 0 < z i} ⊆ ball w r ∧
      ball w r ⊆ ball y (2*r) ∩ {z | 0 < z i} := by
  let w := Function.update y i (max r (y i))
  have b : ball y r ∩ {z : V I | 0 < z i} ⊆ ball w r := by
    rintro z ⟨k,t⟩
    rw [mem_ball,dist_pi_lt_iff l] at k ⊢
    intro j
    by_cases a : j = i
    · subst j
      change 0 < z i at t
      have u := k i
      rw [Real.dist_eq,abs_lt] at u
      simp only [w,Function.update_self,Real.dist_eq,abs_lt]
      rcases le_total r (y i) with c|c
      · rw [max_eq_right c];exact u
      · rw [max_eq_left c];constructor <;> linarith
    · simpa [w,a] using k j
  refine ⟨w,b,fun z hz => ⟨?_,?_⟩⟩
  · have d := mem_ball.mp (b ⟨mem_ball_self l,e⟩)
    exact mem_ball.mpr ((dist_triangle z w y).trans_lt (by
      linarith [mem_ball.mp hz,dist_comm w y]))
  · have d := (dist_pi_lt_iff l).mp (mem_ball.mp hz) i
    simp only [w,Function.update_self,Real.dist_eq,abs_lt] at d
    change 0 < z i
    linarith [le_max_left r (y i)]
end
end

section
open Metric
variable {I : Type} [Fintype I] {U D W : Set (V I)}
  {A B C r δ : ℝ} {x y : V I} {f g : V I → V I}

namespace Flat
variable {i : I}

lemma lip (h : Flat U D W f g i) (e : x ∈ D) : ∃ A r t : ℝ, 1 ≤ A ∧ 0 < r ∧ 0 < t ∧
    ball x r ⊆ D ∧ ball (f x) t ⊆ W ∧ Upper (ball x r) f A ∧
    Upper (ball (f x) t) g A ∧ MapsTo g (ball (f x) t) (ball x r) := by
  have a := (h.df.contDiffAt (h.op.mem_nhds e)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)
  have u := h.ow.mem_nhds (h.bij.mapsTo e)
  have b := (h.dg.contDiffAt u).of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)
  obtain ⟨A,T,m,p⟩ := a.exists_lipschitzOnWith
  obtain ⟨B,L,n,q⟩ := b.exists_lipschitzOnWith
  obtain ⟨r,l,s⟩ := Metric.mem_nhds_iff.mp (inter_mem (h.op.mem_nhds e) m)
  have k : g ⁻¹' ball x r ∈ 𝓝 (f x) :=
    b.continuousAt.preimage_mem_nhds (by rw [h.inv.1 e];exact ball_mem_nhds _ l)
  obtain ⟨t,j,d⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem u n) k)
  refine ⟨max 1 (max (A:ℝ) B),r,t,le_max_left _ _,l,j,
    s.trans inter_subset_left,d.trans (inter_subset_left.trans inter_subset_left),?_,?_,
    fun _ hz => (d hz).2⟩
  · intro z hz w hw
    exact (p.dist_le_mul _ (s hz).2 _ (s hw).2).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) dist_nonneg)
  · intro z hz w hw
    exact (q.dist_le_mul _ (d hz).1.2 _ (d hw).1.2).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) dist_nonneg)
end Flat
end

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {U D W : Set (V I)}
  {A B C r δ : ℝ} {x y : V I} {f g : V I → V I}

lemma Flat.localP {i : I} (h : Flat U D W f g i) (e : x ∈ D) :
    ∃ T ∈ 𝓝 x, nearP U T := by
  obtain ⟨A,r,t,a,l,p,s,d,k,j,m⟩ := h.lip e
  have ap := one_pos.trans_le a
  let u := min (r/2) (t/(3*A))
  have q : 0 < u := by unfold u;positivity
  have R : u ≤ r/2 := min_le_left _ _
  have T : u*(3*A) ≤ t := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨ball x u,ball_mem_nhds _ q,A*A,u,one_le_mul_of_one_le_of_one_le a a,q,?_⟩
  intro y hy v δ hp le
  have Y : y ∈ ball x r := ball_subset_ball (by linarith) hy
  have Z : U ∩ ball y δ ⊆ ball x r := fun z hz =>
    mem_ball.mpr ((dist_triangle z y x).trans_lt (by
      linarith [mem_ball.mp hy,mem_ball.mp hz.2]))
  obtain ⟨w,b,c⟩ := shiftBall i (mul_pos ap hp) ((h.iff (s Y)).mp v)
  have M : ball w (A*δ) ⊆ ball (f x) t := by
    intro z hz
    have u₁ := (k y Y x (mem_ball_self l)).trans_lt
      (mul_lt_mul_of_pos_left (mem_ball.mp hy) ap)
    exact mem_ball.mpr ((dist_triangle z (f y) (f x)).trans_lt (by
      linarith [mem_ball.mp (c hz).1,mul_le_mul_of_nonneg_left le ap.le]))
  refine ⟨g '' ball w (A*δ),?_,?_,ballPatch hp a
    (fun z hz w hw => j _ (M hz) _ (M hw)) ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [h.iff (s (m (M hz))),h.inv.2 (d (M hz))]
    exact (c hz).2
  · intro z hz
    refine ⟨f z,b ⟨?_,(h.iff (s (Z hz))).mp hz.1⟩,h.inv.1 (s (Z hz))⟩
    exact mem_ball.mpr ((k z (Z hz) y Y).trans_lt
      (mul_lt_mul_of_pos_left (mem_ball.mp hz.2) ap))
  · intro z hz w hw
    simpa only [h.inv.2 (d (M hz)),h.inv.2 (d (M hw))] using k _ (m (M hz)) _ (m (M hw))

lemma regular {n : ℕ} {U : Set (V (Fin (n+1)))} (d : Domain U) (h : SmoothBoundary U) :
    ∃ B r, Regular U B r := by
  apply nearReg d
  intro x hx
  by_cases e : x ∈ U
  · exact innerP (d.op.mem_nhds e)
  obtain ⟨D,W,f,g,o,p,v,b,k,l,j,m⟩ := h x ⟨hx,fun a => e (interior_subset a)⟩
  exact Flat.localP (i:=0) ⟨o,p,b,k,l,j,m⟩ v
end

/-! ## Pairs of inward directions -/

section
open Metric
variable {I : Type} [Fintype I] {U D W : Set (V I)}
  {A B C r δ : ℝ} {x y : V I} {f g : V I → V I}

section
variable [DecidableEq I]

def InRay (U : Set (V I)) (x v : V I) :=
  ∃ D ∈ 𝓝 x, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ D, y ∈ U → ∀ t ∈ Icc (0:ℝ) r, y + t • v ∈ U
end

lemma rayNB (u : U ∈ 𝓝 x) (v : V I) :
    ∃ D ∈ 𝓝 x, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ D, ∀ t ∈ Icc (0:ℝ) r, y + t • v ∈ U := by
  obtain ⟨r,p,b⟩ := Metric.mem_nhds_iff.mp u
  refine ⟨ball x (r/2),ball_mem_nhds _ (half_pos p),r/2/(‖v‖+1),by positivity,?_⟩
  intro y hy t ht
  have k := (le_div_iff₀ (by positivity)).mp ht.2
  apply b
  rw [mem_ball,dist_eq_norm,add_sub_right_comm]
  rw [mem_ball,dist_eq_norm] at hy
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  linarith [ht.1]

lemma Flat.inray {i : I} (h : Flat U D W f g i) (e : x ∈ D)
    (v : V I) (p : 0 < fderiv ℝ f x v i) : InRay U x v := by
  have a := h.op.mem_nhds e
  have k := ((h.df.contDiffAt a).continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y:=v))
  have l : ∀ᶠ z in 𝓝 x, 0 < fderiv ℝ f z v i :=
    (continuousAt_const.eventually_lt ((continuous_apply i).continuousAt.comp k) p)
  obtain ⟨T,m,r,q,b⟩ := rayNB (inter_mem a l) v
  refine ⟨T,m,r,q,?_⟩
  intro y hy u t ht
  rcases ht.1.eq_or_lt with hz|hp
  · simpa [← hz] using u
  let w := fun t : ℝ => y+t • v
  have s (a : ℝ) (ha : a ∈ Icc (0:ℝ) t) :
      w a ∈ D ∧ 0 < fderiv ℝ f (w a) v i := b y hy _ ⟨ha.1,ha.2.trans ht.2⟩
  have j (a : ℝ) (ha : a ∈ Icc (0:ℝ) t) :
      HasDerivAt (fun t => f (w t) i) (fderiv ℝ f (w a) v i) a := by
    have d := (h.df.contDiffAt (h.op.mem_nhds (s a ha).1)).differentiableAt (by simp)
    have j : HasDerivAt w v a := by
      simpa [w] using ((hasDerivAt_id' a).smul_const v).const_add y
    exact (ContinuousLinearMap.proj i : V I →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt a
      (d.hasFDerivAt.comp_hasDerivAt a j)
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope _ _ hp
    (fun a ha => (j a ha).continuousAt.continuousWithinAt)
    (fun a ha => j a (Ioo_subset_Icc_self ha))
  have z := (s c (Ioo_subset_Icc_self hc)).2
  rw [he,sub_zero,lt_div_iff₀ hp,zero_mul] at z
  have v0 : w 0 = y := by simp [w]
  rw [h.iff (s t ⟨hp.le,le_rfl⟩).1]
  exact lt_trans ((h.iff (s 0 ⟨le_rfl,hp.le⟩).1).mp (v0.symm ▸ u)) (sub_pos.mp z)
end

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {U D W : Set (V I)}
  {A B C r δ : ℝ} {x y : V I} {f g : V I → V I}

def Cones (U : Set (V I)) :=
  ∀ x ∈ closure U, ∀ i : I, ∃ v, InRay U x v ∧ InRay U x (v+Pi.single i 1)

lemma Flat.cone {i : I} (h : Flat U D W f g i) (e : x ∈ D) (j : I) :
    ∃ v, InRay U x v ∧ InRay U x (v+Pi.single j 1) := by
  have a := h.op.mem_nhds e
  have b := h.ow.mem_nhds (h.bij.mapsTo e)
  have l := ((h.df.contDiffAt a).differentiableAt (by simp)).hasFDerivAt
  have k := ((h.dg.contDiffAt b).differentiableAt (by simp)).hasFDerivAt
  have m : HasFDerivAt f (fderiv ℝ f x) (g (f x)) := by rwa [h.inv.1 e]
  have u : f ∘ g =ᶠ[𝓝 (f x)] id := by
    filter_upwards [b] with z hz
    exact h.inv.2 hz
  have d := (m.comp (f x) k).unique ((hasFDerivAt_id (𝕜:=ℝ) (f x)).congr_of_eventuallyEq u)
  let w := fderiv ℝ g (f x) (Pi.single i 1)
  have w1 : fderiv ℝ f x w i = 1 := by
    change ((fderiv ℝ f x).comp (fderiv ℝ g (f x))) (Pi.single i 1) i = 1
    rw [d]
    exact Pi.single_eq_same _ _
  let E := fderiv ℝ f x (Pi.single j 1) i
  let c := |E|+1
  have p : 0 < c := by unfold c;positivity
  refine ⟨c • w,h.inray e _ ?_,h.inray e _ ?_⟩
  · simp [w1,p]
  · simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,w1,mul_one]
    change 0 < |E|+1+E
    linarith [neg_le_abs E]

lemma cones {n : ℕ} {U : Set (V (Fin (n+1)))} (d : Domain U) (h : SmoothBoundary U) :
    Cones U := by
  intro x hx i
  by_cases e : x ∈ U
  · have m (v : V (Fin (n+1))) : InRay U x v := by
      obtain ⟨T,l,r,p,k⟩ := rayNB (d.op.mem_nhds e) v
      exact ⟨T,l,r,p,fun y hy _ => k y hy⟩
    exact ⟨0,m _,m _⟩
  obtain ⟨D,W,f,g,o,p,v,b,k,l,j,m⟩ := h x ⟨hx,fun a => e (interior_subset a)⟩
  exact Flat.cone (i:=0) ⟨o,p,b,k,l,j,m⟩ v i
end

/-! ## Localization by nonnegative smooth cutoffs -/

section
open Metric
variable {I : Type} [Fintype I] {U D W : Set (V I)}
  {A B C r δ : ℝ} {x y : V I} {f g : V I → V I}

section
variable [DecidableEq I]

structure Cutoff (a : Sc I) : Prop where
  cd : ContDiff ℝ 1 a
  cs : HasCompactSupport a
  rng : ∀ x, a x ∈ Icc (0:ℝ) 1
end

lemma glue (s : Set (V I)) (hc : IsCompact s) (P : Sc I → Prop)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (loc : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ φ : Sc I, Cutoff φ → tsupport φ ⊆ U → P φ) :
    ∃ θ : Sc I, (∀ x ∈ s, θ x = 1) ∧ P θ := by
  let R := fun a : Sc I => ∀ x, a x ∈ Icc (0:ℝ) 1
  let p := fun t : Set (V I) => ∃ θ : Sc I,
      ContDiff ℝ 1 θ ∧ R θ ∧ (∀ x ∈ t, θ x = 1) ∧
      ∀ a : Sc I, ContDiff ℝ 1 a → R a → P (a*θ)
  suffices h : p s by
    obtain ⟨θ,_,_,e,f⟩ := h
    exact ⟨θ,e,by simpa using f 1 contDiff_const (fun _ => ⟨zero_le_one,le_rfl⟩)⟩
  have mul {a b : Sc I} (h : R a) (k : R b) : R (a*b) := fun x =>
    ⟨mul_nonneg (h x).1 (k x).1,mul_le_one₀ (h x).2 (k x).1 (k x).2⟩
  refine hc.induction_on (p:=p) ⟨0,contDiff_const,fun _ => ⟨le_rfl,zero_le_one⟩,
    by simp,fun a _ _ => by simpa using zero⟩ ?_ ?_ ?_
  · rintro t u h ⟨θ,hθ,k,e,f⟩
    exact ⟨θ,hθ,k,fun x hx => e x (h hx),f⟩
  · rintro t u ⟨a,ha,ka,ea,fa⟩ ⟨b,hb,kb,eb,fb⟩
    have j : R (1-a) := fun x => ⟨sub_nonneg.mpr (ka x).2,sub_le_self _ (ka x).1⟩
    refine ⟨a+(1-a)*b,ha.add ((contDiff_const.sub ha).mul hb),?_,?_,?_⟩
    · intro x
      refine ⟨add_nonneg (ka x).1 (mul j kb x).1,?_⟩
      exact (add_le_add_right (mul_le_of_le_one_right (j x).1 (kb x).2) _).trans_eq
        (add_sub_cancel _ _)
    · rintro x (hx|hx)
      · simp [ea _ hx]
      · simp [eb _ hx]
    intro c h k
    rw [mul_add,← mul_assoc]
    exact add _ _ (fa _ h k) (fb _ (h.mul (contDiff_const.sub ha)) (mul k j))
  · intro x hx
    obtain ⟨U,hU,H⟩ := loc x hx
    obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
    let b : ContDiffBump x := ⟨r/2,r,by linarith,by linarith⟩
    exact ⟨ball x b.rIn,mem_nhdsWithin_of_mem_nhds
        (ball_mem_nhds _ b.rIn_pos),b,b.contDiff,fun _ => ⟨b.nonneg,b.le_one⟩,
        fun _ h => (b.eventuallyEq_one_of_mem_ball h).self_of_nhds,
      fun a ha k => H (a*b) ⟨ha.mul b.contDiff,b.hasCompactSupport.mul_left,
        mul k (fun _ => ⟨b.nonneg,b.le_one⟩)⟩
        (tsupport_mul_subset_right.trans (by rw [b.tsupport_eq];exact hsub))⟩
end

/-! ## Pullback of weak gradients by localized translations -/

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

variable {φ : Sc I} {v x : V I} {w : V I → V I} {B C t r : ℝ}

section
variable [DecidableEq I]

def dr (v : V I) : V I →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
  toFun w := dot w v
  map_add' w u := dot_add w u v
  map_smul' c w := dot_mul c w v }

lemma sm_dr (m : Domain U) (a : HasH1Gradient U f w) (v : V I)
    {n} (h : Inset U n x) :
    fderiv ℝ (sm U f n) x v = sm U (dr v ∘ w) n x := by
  rw [fd_expand,show sm U (dr v ∘ w) n x = _ from moll_exp m _ _ _]
  have k (i : I) (_ : i ∈ Finset.univ) : Integrable
      (fun y => (v i * w y i)*kernel I n (x-y)) (vol U) :=
    ((part a i).d.const_mul (v i)).integrable_mul (m.cm
      ((ker I n).1.sm.continuous.comp (continuous_const.sub continuous_id)))
  have e (y) : (dr v ∘ w) y * kernel I n (x-y) = ∑ i, v i*w y i*kernel I n (x-y) := by
    rw [← Finset.sum_mul]
    exact congrArg (fun u => u * kernel I n (x-y)) (dot_comm (w y) v)
  simp_rw [e]
  erw [integral_finsetSum _ k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(part a i).inn m h,sm,moll_exp m,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => (mul_assoc _ _ _).symm)
end

lemma Push.cvg {T : V I → V I} (h : Push U Ω T B) {F : ℕ → Sc I}
    (e : Cvg (vol Ω) F f) : Cvg (vol U) (fun n => F n ∘ T) (f ∘ T) := by
  refine ⟨h.ml e.m,fun n => h.ml (e.seq n),?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using e.lim.const_mul (Real.sqrt B) :
      Tendsto (fun n => Real.sqrt B * N (vol Ω) (F n-f)) atTop (𝓝 0))
    (fun _ => nn _ _) fun n => h.n ((e.seq n).sub e.m)

section
variable [DecidableEq I]

def mv (φ : Sc I) (v : V I) (t : ℝ) := path (fun x => φ x • v) t
def pullG (φ : Sc I) (v : V I) (t : ℝ) (w : V I → V I) :=
  fun x i => w (mv φ v t x) i + t * pd i φ x * dr v (w (mv φ v t x))
end
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

variable {φ : Sc I} {v x : V I} {w : V I → V I} {B C t r : ℝ}

section
variable [DecidableEq I]

lemma parts_of_cvg {F G : ℕ → Sc I} (m : Domain U) (i : I)
    (a : Cvg (vol U) F f) (b : Cvg (vol U) G g)
    (d : ∀ n, ContDiff ℝ 1 (F n))
    (e : ∀ T, IsCompact T → T ⊆ U → ∀ᶠ n in atTop, EqOn (pd i (F n)) (G n) T) :
    Part U i f g := by
  refine ⟨a.m,b.m,fun p h k s => ?_⟩
  apply tendsto_nhds_unique (a.pair (Cvg.const (pd_m h k i)))
  refine (b.pair (Cvg.const (m.cm h.continuous))).neg.congr' ?_
  filter_upwards [e _ k s] with n hn
  rw [(part_lip m (m.loc (d n).locallyLipschitz) i).w _ h k s]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport p
  · rw [hn hx]
  · simp [image_eq_zero_of_notMem_tsupport hx]
end

lemma Cutoff.move (c : Cutoff φ) (v : V I) (t : ℝ) : ContDiff ℝ 1 (mv φ v t) :=
  contDiff_id.add (((c.cd.smul (contDiff_const (c:=v)))).const_smul t)

section
variable [DecidableEq I]

lemma Cutoff.movepd (c : Cutoff φ) (v : V I) (t : ℝ) (x : V I) (i : I)
    (d : Differentiable ℝ f) :
    pd i (f ∘ mv φ v t) x = pd i f (mv φ v t x) +
      t * pd i φ x * fderiv ℝ f (mv φ v t x) v := by
  have k := ((hasFDerivAt_id (𝕜:=ℝ) x).add
    ((((c.cd.differentiable one_ne_zero x).hasFDerivAt).smul_const v).const_smul t))
  have h : HasFDerivAt (mv φ v t) _ x := k
  rw [pd,((d _).hasFDerivAt.comp x h).fderiv]
  simp [ContinuousLinearMap.comp_apply,pd,mul_assoc]

lemma pull_grad (m : Domain U) (c : Cutoff φ) (h : Push U U (mv φ v t) B)
    (a : HasH1Gradient U f w) :
    HasH1Gradient U (f ∘ mv φ v t) (pullG φ v t w) := by
  refine h1gf (h.ml a.1) fun i => ?_
  obtain ⟨D,k⟩ := m.cb ((pd_cont c.cd one_ne_zero i).const_mul t)
  apply parts_of_cvg m i (h.cvg (smooth_lim m a.1))
    ((h.cvg (smooth_lim m (part a i).d)).add
      ((h.cvg (smooth_lim m (mc (dr v) a.2.1))).mul k))
    (fun n => ((msmooth m a.1 n).of_le (by simp)).comp (c.move v t))
  intro T l s
  filter_upwards [insets m.op (l.image h.cont) (h.into.mono_left s).image_subset] with n hn x hx
  have e := hn _ (mem_image_of_mem _ hx)
  rw [c.movepd _ _ _ _ ((msmooth m a.1 n).differentiable (by simp)),
    (part a i).inn m e,sm_dr m a v e]
  rfl
end
end

/-! ## Difference quotients tested on compact subsets -/

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

variable {φ : Sc I} {v x : V I} {w : V I → V I} {B C t r : ℝ}

section
variable [DecidableEq I]

lemma test_bound (m : Domain U) (i : I) (a : ML (vol U) f) (p : 0 ≤ C)
    (h : ∀ g, ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ U →
      |∫ x in U, f x*g x| ≤ C*N (vol U) g) : N (vol U) f ≤ C := by
  obtain ⟨w,b,l⟩ := weak_bound i (MemLp.zero : ML (vol U) (0:Sc I)) a p (fun g d k s => by
    simpa using h g d k s)
  have e := Part.zero m b .rfl
  rwa [ng (EventuallyEq.rfl.sub e), sub_zero] at l
end

lemma pathMV (m : Domain U) (c : Cutoff φ) (a : ContDiff ℝ 1 f)
    (p : 0 < t) (h : ∀ s ∈ Icc 0 t, Push U U (mv φ v s) B) (b : ML (vol U) g) :
    ∃ s ∈ Icc 0 t, (∫ x in U, (f (mv φ v t x)-f x)*g x) =
      t * ∫ x in U, φ x * fderiv ℝ f (mv φ v s x) v * g x := by
  let z := fun x => φ x • v
  have d : Continuous z := c.cd.continuous.smul continuous_const
  obtain ⟨M,k⟩ := m.bd.isCompact_closure.exists_bound_of_continuousOn d.continuousOn
  obtain ⟨u,l,e⟩ := m.ext (m.loc a.locallyLipschitz).choose_spec
  let F := fun s => ∫ x in U, u (mv φ v s x)*g x
  have D (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt F
      (∫ x in U, φ x * fderiv ℝ f (mv φ v s x) v * g x) s := by
    have r := path_pair m l b d (fun x hx => k x (subset_closure hx)) (h s hs)
    convert r using 1
    · rfl
    apply integral_congr_ae
    filter_upwards [m.ae] with x hx
    rw [(e _ ((h s hs).into hx)).fderiv_eq]
    simp [rate,mv,z]
  obtain ⟨s,hs,E⟩ := exists_hasDerivAt_eq_slope F _ p
    (fun s hs => (D s hs).continuousAt.continuousWithinAt)
    (fun s hs => D s (Ioo_subset_Icc_self hs))
  have ht := h t (right_mem_Icc.mpr p.le)
  refine ⟨s,Ioo_subset_Icc_self hs,?_⟩
  rw [sub_zero,eq_div_iff p.ne',mul_comm] at E
  rw [E]
  unfold F
  erw [← integral_sub ((ht.ml (m.cm l.continuous)).integrable_mul b)
    (((h _ (left_mem_Icc.mpr p.le)).ml (m.cm l.continuous)).integrable_mul b)]
  apply integral_congr_ae
  filter_upwards [m.ae] with x hx
  simp only [Pi.mul_apply,Function.comp_apply,sub_mul,(e _ (ht.into hx)).eq_of_nhds]
  simp [mv,path,(e x hx).eq_of_nhds]
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

variable {φ : Sc I} {v x : V I} {w : V I → V I} {B C t r : ℝ}

lemma Cutoff.bdd (c : Cutoff φ) : Bdd (vol U) φ 1 :=
  ⟨zero_le_one,c.cd.continuous.aestronglyMeasurable,.of_forall fun x =>
    (abs_of_nonneg (c.rng x).1).trans_le (c.rng x).2⟩

section
variable [DecidableEq I]

lemma pathRem (m : Domain U) (c : Cutoff φ) (a : HasH1Gradient U f w)
    (p : 0 < t) (h : ∀ s ∈ Icc 0 t, Push U U (mv φ v s) B)
    {q : Sc I} (hq : ML (vol U) q) (b : ML (vol U) g)
    (k : HasCompactSupport g) (l : tsupport g ⊆ U) :
    ∀ᶠ n in atTop, ∃ s ∈ Icc 0 t,
      |∫ x in U, (sm U f n ∘ mv φ v t - sm U f n - t • (φ*q)) x * g x| ≤
        t * (N (vol U) (sm U (dr v ∘ w) n ∘ mv φ v s - q) * N (vol U) g) := by
  let F := fun z : ℝ × V I => mv φ v z.1 z.2
  have d : Continuous F := by
    exact continuous_snd.add (continuous_fst.smul ((c.cd.continuous.comp continuous_snd).smul continuous_const))
  have j : F '' (Icc 0 t ×ˢ tsupport g) ⊆ U := by
    rintro _ ⟨⟨s,x⟩,⟨hs,hx⟩,rfl⟩
    exact (h _ hs).into (l hx)
  filter_upwards [insets m.op ((isCompact_Icc.prod k).image d) j] with n hn
  obtain ⟨s,hs,E⟩ := pathMV m c ((msmooth m a.1 n).of_le (by simp)) p h b
  let r := sm U (dr v ∘ w) n ∘ mv φ v s
  have u : ML (vol U) r := (h s hs).ml ((smooth_lim m (mc (dr v) a.2.1)).seq n)
  have e : (∫ x in U, (sm U f n ∘ mv φ v t - sm U f n) x * g x) =
      t * ∫ x in U, (φ*r) x*g x := by
    refine E.trans (congrArg (fun z => t*z) (integral_congr_ae ?_))
    filter_upwards with x
    by_cases hx : x ∈ tsupport g
    · have y : Inset U n (mv φ v s x) := hn _ (mem_image_of_mem F
        (show (s,x) ∈ Icc 0 t ×ˢ tsupport g from ⟨hs,hx⟩))
      rw [sm_dr m a v y];rfl
    · simp [image_eq_zero_of_notMem_tsupport hx]
  refine ⟨s,hs,?_⟩
  have z := (smooth_lim m a.1).seq n
  have a1 := ((h _ (right_mem_Icc.mpr p.le)).ml z).sub z
  have a2 := c.bdd.mul hq
  have a3 := c.bdd.mul u
  have i := (n2_mul (c.bdd.mul (u.sub hq)) b).trans (mul_le_mul_of_nonneg_right
    ((c.bdd.est (u.sub hq)).trans_eq (one_mul _)) (nn _ _))
  rw [mul_sub] at i
  simp only [Pi.sub_apply,sub_mul] at i
  let u₀ := sm U f n ∘ mv φ v t - sm U f n
  change |∫ x in U, (u₀ x-(t • (φ*q)) x)*g x| ≤ _
  simp only [sub_mul]
  erw [integral_sub (a1.integrable_mul b) ((a2.const_smul t).integrable_mul b)]
  erw [e]
  erw [integral_sub (a3.integrable_mul b) (a2.integrable_mul b)] at i
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_assoc t,integral_const_mul,← mul_sub,
    abs_mul,abs_of_pos p]
  exact mul_le_mul_of_nonneg_left i p.le
end
end

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

variable {f g : Sc I}

variable {φ : Sc I} {v x : V I} {w : V I → V I} {B C t r : ℝ}

lemma translate (m : Domain U) (i : I) (c : Cutoff φ) (a : HasH1Gradient U f w)
    (p : 0 < t) (h : ∀ s ∈ Icc 0 t, Push U U (mv φ v s) B)
    {q : Sc I} (hq : ML (vol U) q) (d : 0 ≤ C)
    (l : ∀ s ∈ Icc 0 t, N (vol U) (dr v ∘ w ∘ mv φ v s - q) ≤ C) :
    N (vol U) (f ∘ mv φ v t - f - t • (φ*q)) ≤ t*C := by
  have y := smooth_lim m a.1
  have z := smooth_lim m (mc (dr v) a.2.1)
  have j := (((h _ (right_mem_Icc.mpr p.le)).cvg y).sub y).sub
    (Cvg.const ((c.bdd.mul hq).const_smul t))
  refine test_bound m i j.m (mul_nonneg p.le d) fun g hg k s => ?_
  have b := m.cm hg.continuous
  have u := (j.pair (Cvg.const b)).abs
  have r := (((z.lim.const_mul (Real.sqrt B)).add_const C).mul_const (N (vol U) g)).const_mul t
  simp only [mul_zero,zero_add,← mul_assoc t C] at r
  refine le_of_tendsto_of_tendsto u r ?_
  filter_upwards [pathRem m c a p h hq b k s] with n hn
  obtain ⟨s,hs,e⟩ := hn
  refine e.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (nn _ _)) p.le)
  have j₁ := h s hs
  let L := mv φ v s
  let G := dr v ∘ w
  have E : sm U G n ∘ L - q = (sm U G n - G) ∘ L + (G ∘ L - q) := by
    ext x; simp
  rw [E]
  exact (n2_add (j₁.ml ((z.seq n).sub z.m)) _).trans
    (add_le_add (j₁.n ((z.seq n).sub z.m)) (l s hs))

lemma mov_val (m : Domain U) (i : I) (c : Cutoff φ) (a : HasH1Gradient U f w)
    (p : 0 < t) (h : ∀ s ∈ Icc 0 t, Push U U (mv φ v s) B) :
    N (vol U) (f ∘ mv φ v t - f) ≤ t*(Real.sqrt B*(‖dr v‖*N (vol U) w)) := by
  have j := translate m i c a p h (MemLp.zero : ML (vol U) (0:Sc I))
    (mul_nonneg (Real.sqrt_nonneg B) (mul_nonneg (norm_nonneg (dr v)) (nn (vol U) w))) (by
      intro s hs
      rw [sub_zero]
      exact ((h s hs).n (mc (dr v) a.2.1)).trans
        (mul_le_mul_of_nonneg_left (nc (dr v) a.2.1) (Real.sqrt_nonneg _)))
  simpa only [mul_zero,smul_zero,sub_zero] using j
end

/-! ## Distortion of the localized translation -/

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

variable {φ : Sc I} {v x : V I} {w : V I → V I} {B C t r : ℝ}

lemma push_inc {T : V I → V I} (a : Push U U T B) (l : B ≤ C) : Push U U T C := by
  refine ⟨a.b.trans_le l,a.cont,a.into,a.le.trans ?_⟩
  intro D
  rw [Measure.smul_apply,Measure.smul_apply]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal l) _

section
variable [DecidableEq I]

lemma step_prod {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : 0 ≤ t) (h : t ≤ 1) :
    (1+a*t)*(1+b*t) ≤ 1+(a+b+a*b)*t := by
  linarith only [mul_le_mul_of_nonneg_left (mul_le_of_le_one_right p h) (mul_nonneg ha hb)]

lemma step_pow (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1+a*t)^n ≤ 1+C*t := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ n ih =>
    obtain ⟨b,hb,k⟩ := ih
    refine ⟨b+a+b*a,by positivity,fun t p h => ?_⟩
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (k t p h) (by positivity)).trans
      (step_prod hb ha p h)

structure Motion (U : Set (V I)) (φ : Sc I) (v : V I) (C r : ℝ) : Prop where
  cut : Cutoff φ
  nn : 0 ≤ C
  pos : 0 < r
  one : r ≤ 1
  push : ∀ t ∈ Icc (0:ℝ) r, Push U U (mv φ v t) (1+C*t)
end

lemma Motion.cap (a : Motion U φ v C r) (ht : t ∈ Icc 0 r) :
    Push U U (mv φ v t) (1+C) :=
  push_inc (a.push _ ht) (add_le_add_right (mul_le_of_le_one_right a.nn
    (ht.2.trans a.one)) _)

lemma Cutoff.dist (a : Cutoff φ) (v : V I) (x : V I) (p : 0 ≤ t) :
    dist x (mv φ v t x) ≤ t*‖v‖ := by
  rw [dist_comm,mv,path,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg p,norm_smul,Real.norm_eq_abs,abs_of_nonneg (a.rng x).1]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (a.rng x).2) p
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

variable {φ : Sc I} {v x : V I} {w : V I → V I} {B C t r : ℝ}

lemma lowStep {L : ℝ≥0} (b : LipschitzWith L φ) (v : V I) (p : 0 ≤ t)
    (k : (L:ℝ)*‖v‖*t ≤ 1/2) (x y : V I) :
    dist x y ≤ (1+2*((L:ℝ)*‖v‖)*t)*dist (mv φ v t x) (mv φ v t y) := by
  let a := (L:ℝ)*‖v‖*t
  have q : 0 ≤ a := by unfold a;positivity
  have d : (1-a)*dist x y ≤ dist (mv φ v t x) (mv φ v t y) := by
    simp only [mv,path,dist_eq_norm,add_sub_add_comm,← smul_sub,← sub_smul]
    have e := norm_sub_norm_le (x-y) (-(t • ((φ x-φ y) • v)))
    rw [norm_neg,sub_neg_eq_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg p,norm_smul] at e
    have u := b.dist_le_mul x y
    simp only [dist_eq_norm] at u
    unfold a
    linarith only [e,mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right u (norm_nonneg v)) p]
  have e : 1 ≤ (1+2*a)*(1-a) := by
    change a ≤ _ at k
    nlinarith
  rw [mul_assoc 2]
  exact (one_mul (dist x y)).symm.trans_le ((mul_le_mul_of_nonneg_right e dist_nonneg).trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left d (by positivity))))

lemma motion {D : Set (V I)} (hr : 0 < r)
    (a : ∀ y ∈ D, y ∈ U → ∀ t ∈ Icc (0:ℝ) r, y + t • v ∈ U)
    (c : Cutoff φ) (s : tsupport φ ⊆ D) : ∃ C r, Motion U φ v C r := by
  obtain ⟨L,b⟩ := glip c.cd.locallyLipschitz c.cs
  let A := (L:ℝ)*‖v‖
  have u : 0 ≤ A := by unfold A;positivity
  obtain ⟨C,h,k⟩ := step_pow (2*A) (by positivity) (Fintype.card I)
  refine ⟨C,min (min r 1) ((1/2)/(A+1)),c,h,by positivity,
    (min_le_left _ _).trans (min_le_right _ _),?_⟩
  rintro t ⟨p,l⟩
  obtain ⟨⟨y,z⟩,w⟩ := (and_congr_left' le_min_iff).mp (le_min_iff.mp l)
  have j : A*t ≤ 1/2 := by linarith [(le_div_iff₀ (by positivity)).mp w]
  refine push_inc (Push.of_low (c.move v t).continuous ?_ (by positivity)
    (fun x _ y _ => lowStep b v p j x y)) (k t p z)
  intro x hx
  by_cases i : x ∈ tsupport φ
  · rw [mv,path,smul_smul]
    exact a x (s i) hx _ ⟨mul_nonneg p (c.rng x).1,
      (mul_le_of_le_one_right p (c.rng x).2).trans y⟩
  · simpa [mv,path,image_eq_zero_of_notMem_tsupport i] using hx
end

/-! ## Distortion of the weighted energy -/

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

variable {φ : Sc I} {v x : V I} {w : V I → V I} {A C δ r : ℝ}

variable {K : Type} [Fintype K] [DecidableEq K] {S : V I → Set (V K)}

lemma Push.int {T : V I → V I} (h : Push U U T C) (a : Integrable f (vol U)) :
    Integrable (f ∘ T) (vol U) ∧
    ((∀ᵐ x ∂vol U, 0 ≤ f x) → (∫ x in U, f (T x)) ≤ C*∫ x in U, f x) := by
  have b := a.1.mono_ac h.dom.ac
  exact ⟨(integrable_map_measure b h.cont.aemeasurable).mp
    ((a.smul_measure ENNReal.ofReal_ne_top).mono_measure h.le),
    fun p => (integral_map h.cont.aemeasurable b).symm.trans_le
      (push_le h.le h.b.le a p)⟩

lemma Fib.int_mul (h : Fib U S A) (m : Domain U) (a : Integrable f (vol U)) :
    Integrable (fun x => gvol S x*f x) (vol U) := by
  refine a.bdd_mul (c:=A^Fintype.card K*2^Fintype.card K) (m.i h.glip).1 (m.ae.mono fun x hx => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (h.gp hx)]
  exact h.ghi hx

lemma Motion.mass (a : Motion U φ v C r) (h : Fib U S A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ ∈ Icc (0:ℝ) r, ∀ x ∈ U,
    gvol S x ≤ (1+M*δ)*gvol S (mv φ v δ x) := by
  obtain ⟨L,k⟩ := h.glip
  let d := (2*(1/A))^Fintype.card K
  have dp : 0 < d := by have := h.pos;unfold d;positivity
  refine ⟨L*‖v‖/d,by positivity,fun t p x hx => ?_⟩
  have q := (a.push t p).into hx
  have j := (k.dist_le_mul _ hx _ q).trans
    (mul_le_mul_of_nonneg_left (a.cut.dist v x p.1) L.coe_nonneg)
  rw [Real.dist_eq] at j
  have y : d ≤ gvol S (mv φ v t x) := h.glo q
  rw [add_mul,one_mul]
  apply sub_le_iff_le_add'.mp
  refine ((le_abs_self _).trans j).trans ?_
  have z := p.1
  calc
    _ = (L*‖v‖/d*t)*d := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left y (by positivity)
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

variable {φ : Sc I} {v x : V I} {w : V I → V I} {A C δ r : ℝ}

variable {K : Type} [Fintype K] [DecidableEq K] {S : V I → Set (V K)}

lemma Motion.weight (z : Motion U φ v C r) (m : Domain U) (h : Fib U S A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ ∈ Icc (0:ℝ) r, ∀ f : Sc I,
    Integrable f (vol U) → (∀ x, 0 ≤ f x) →
      (∫ x, f (mv φ v δ x) ∂base U S) ≤ (1+D*δ)*∫ x, f x ∂base U S := by
  obtain ⟨M,k,l⟩ := z.mass h
  have hc := z.nn
  refine ⟨M+C+M*C,by positivity,fun δ p f a b => ?_⟩
  have j := z.push δ p
  have y : ∀ᵐ x ∂vol U, 0 ≤ gvol S x * f x :=
    m.ae.mono fun x hx => mul_nonneg (h.gp hx).le (b _)
  have u := j.int (h.int_mul m a)
  rw [base_int h m.op,base_int h m.op]
  simp only [smul_eq_mul]
  have d := p.1
  refine (integral_mono_ae (h.int_mul m (j.int a).1) (u.1.const_mul (1+M*δ)) ?_).trans ?_
  · filter_upwards [m.ae] with x hx
    simp only [Function.comp_apply,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (l _ p _ hx) (b _)
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (u.2 y) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (step_prod k hc d (p.2.trans z.one)) (integral_nonneg_of_ae y)
end

/-! ## Errors in the translated jet -/

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

variable {f g : Sc I}

variable {φ : Sc I} {v x : V I} {w : V I → V I} {A C δ r : ℝ}

variable {K : Type} [Fintype K] [DecidableEq K] {S : V I → Set (V K)}

lemma Motion.grad (z : Motion U φ v C r) (m : Domain U) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ ∈ Icc (0:ℝ) r, ∀ w : V I → V I, ML (vol U) w →
      N (vol U) (pullG φ v δ w - w ∘ mv φ v δ) ≤ D*δ*N (vol U) w := by
  obtain ⟨L,k,b⟩ := bdd_family (fun i => m.cb (pd_cont z.cut.cd one_ne_zero i))
  refine ⟨Fintype.card I*(L*(Real.sqrt (1+C)*‖dr v‖)),by positivity,fun δ p w a => ?_⟩
  let q := dr v ∘ w ∘ mv φ v δ
  have d : ML (vol U) q := (z.cap p).ml (mc (dr v) a)
  have u : N (vol U) q ≤ Real.sqrt (1+C) * (‖dr v‖*N (vol U) w) :=
    ((z.cap p).n (mc (dr v) a)).trans (mul_le_mul_of_nonneg_left (nc _ a) (Real.sqrt_nonneg _))
  have e : pullG φ v δ w - w ∘ mv φ v δ = fun x i => (δ • (pd i φ * q)) x := by
    ext x i
    simp [pullG,q,mul_assoc]
  rw [e]
  have j (i) : ML (vol U) (δ • (pd i φ * q)) := ((b i).mul d).const_smul δ
  refine (npi' (memLp_pi_iff.mpr j) (C:=δ*(L*(Real.sqrt (1+C)*(‖dr v‖*N (vol U) w))))
    ?_).trans_eq (by ring)
  intro i
  change N _ (δ • _) ≤ _
  rw [nscale p.1]
  exact mul_le_mul_of_nonneg_left ((b i).est d |>.trans (mul_le_mul_of_nonneg_left u k)) p.1

def pullF (φ : Sc I) (v : V I) (δ : ℝ) (u : Field I) : Field I := fun x =>
  ((u (mv φ v δ x)).1,
   fun i => pullG φ v δ (fun y => (u y).2.1 i) x,
   pullG φ v δ (fun y => (u y).2.2) x)

lemma Motion.field (z : Motion U φ v C r) (m : Domain U) (p : δ ∈ Icc 0 r)
    {u : Field I} (a : H U u) : H U (pullF φ v δ u) :=
  ⟨pull_grad m z.cut (z.cap p) a.1,fun i => pull_grad m z.cut (z.cap p) (a.2 i)⟩
end

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

variable {φ : Sc I} {v x : V I} {w : V I → V I} {A C δ r : ℝ}

variable {K : Type} [Fintype K] [DecidableEq K] {S : V I → Set (V K)}

variable {u u' : Field I} {a b s t : ℝ} {F : V I → Z I} {μ : Measure (V I)}

lemma nrot (a : ML μ u) (i : I) :
    N μ (fun y => (u y).2.1 i) ≤ N μ u :=
  nmono (memLp_pi_iff.mp a.snd.fst i) a (.of_forall fun _ =>
    (norm_le_pi_norm _ i).trans ((norm_fst_le _).trans (norm_snd_le _)))

lemma ndg (a : ML μ u) : N μ (fun y => (u y).2.2) ≤ N μ u :=
  nmono a.snd.snd a (.of_forall fun _ => (norm_snd_le _).trans (norm_snd_le _))

section
variable [DecidableEq I]

lemma Motion.jet (z : Motion U φ v C r) (m : Domain U) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ ∈ Icc (0:ℝ) r, ∀ u : Field I, H U u →
      N (vol U) (pullF φ v δ u - u ∘ mv φ v δ) ≤ D*δ*N (vol U) u := by
  obtain ⟨L,k,l⟩ := z.grad m
  refine ⟨Fintype.card I*L + L,by positivity,fun δ p u a => ?_⟩
  have g := hm a
  have d := (hm (z.field m p a)).sub ((z.cap p).ml g)
  have b := nprod d.fst d.snd
  have e : (fun x => ((pullF φ v δ u - u ∘ mv φ v δ) x).1) = 0 := by
    funext x;exact sub_self _
  rw [e,show N (vol U) (0:V I → Z I) = 0 by simp [N],zero_add] at b
  have w := mul_nonneg k p.1
  have y := npi' d.snd.fst (C:=L*δ*N (vol U) u) fun i => (l δ p _ (a.2 i).2.1).trans
    (mul_le_mul_of_nonneg_left (nrot g i) w)
  have j := (l δ p _ a.1.2.1).trans (mul_le_mul_of_nonneg_left (ndg g) w)
  exact b.trans ((nprod d.snd.fst d.snd.snd).trans ((add_le_add y j).trans_eq (by ring)))

lemma Motion.val (z : Motion U φ v C r) (m : Domain U) (i : I) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ, 0 < δ → δ ≤ r → ∀ u : Field I, H U u →
      N (vol U) (P.val I ∘ (pullF φ v δ u - u)) ≤ D*δ*N (vol U) u := by
  let L := Real.sqrt (1+C)*‖dr v‖
  have k : 0 ≤ L := by unfold L;positivity
  refine ⟨Fintype.card I*L + L,by positivity,fun δ p l u a => ?_⟩
  have g := hm a
  have d := ((hm (z.field m ⟨p.le,l⟩ a)).sub g).fst
  have j := fun s (hs : s ∈ Icc 0 δ) => z.cap (show s ∈ Icc 0 r from ⟨hs.1,hs.2.trans l⟩)
  have q (w : V I → V I) (f) (hf : HasH1Gradient U f w) (r : N (vol U) w ≤ N (vol U) u) :
      N (vol U) (f ∘ mv φ v δ - f) ≤ L*δ*N (vol U) u := by
    refine (mov_val m i z.cut hf p j).trans ?_
    rw [← mul_assoc (Real.sqrt _),← mul_assoc,mul_comm δ]
    exact mul_le_mul_of_nonneg_left r (by positivity)
  have b := npi' d.fst (C:=L*δ*N (vol U) u) fun j => q _ _ (a.2 j) (nrot g j)
  exact (nprod d.fst d.snd).trans ((add_le_add b (q _ _ a.1 (ndg g))).trans_eq (by ring))
end
end

/-! ## Quadratic form estimates -/

section
open Metric
variable {I : Type} [Fintype I] {Ω U : Set (V I)}

variable {f g : Sc I}

variable {φ : Sc I} {v x : V I} {w : V I → V I} {A C δ r : ℝ}

variable {K : Type} [Fintype K] [DecidableEq K] {S : V I → Set (V K)}

variable {u u' : Field I} {a b s t : ℝ} {F : V I → Z I} {μ : Measure (V I)}

lemma symB (μ : Measure (V I)) (a b s t : ℝ) (u u' : Field I) :
    B μ a b s t u u' = B μ a b s t u' u :=
  integral_congr_ae (.of_forall fun _ => en_sym a b s t _ _)

section
variable [DecidableEq I]

lemma nsum' {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    {ν : Measure X} {x y : X → E} (hx : ML ν x) (hy : ML ν y) :
    N ν x ≤ N ν (x-y) + N ν y := by
  simpa only [sub_add_cancel] using
    (lpNorm_add_le (g:=y) (hx.sub hy) (by norm_num : (1:ℝ≥0∞) ≤ 2))

def ebd (I : Type) [Fintype I] (a b s t : ℝ) := ‖el I a b s t‖*‖str I‖*‖str I‖
lemma ebd0 (I : Type) [Fintype I] (a b s t : ℝ) : 0 ≤ ebd I a b s t := by
  unfold ebd;positivity
end

lemma ubB (h : ML μ u) (k : ML μ u') :
    B μ a b s t u u' ≤ ebd I a b s t * N μ u * N μ u' := by
  have e := (le_abs_self _).trans (npair (el I a b s t) (mc (str I) h) (mc (str I) k))
  refine e.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (nc (str I) h) (norm_nonneg (el I a b s t)))
    (nc (str I) k) (nn _ _) (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _)
    (nn _ _)))).trans_eq ?_)
  unfold ebd;ring

lemma quad (h : ML μ u) (k : ML μ u') :
    B μ a b s t u u ≤ B μ a b s t u' u' +
      ebd I a b s t * N μ (u-u') * (N μ (u-u')+2*N μ u') := by
  have d := ebd0 I a b s t
  have y := (ubB (a:=a) (b:=b) (s:=s) (t:=t) (h.sub k) h).trans
    (mul_le_mul_of_nonneg_left (nsum' h k) (mul_nonneg d (nn _ _)))
  have z := ubB (a:=a) (b:=b) (s:=s) (t:=t) (h.sub k) k
  rw [Bdiff h k h,symB μ _ _ _ _ u' u] at y
  rw [Bdiff h k k] at z
  linarith only [y,z]
end

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

variable {f g : Sc I}

variable {φ : Sc I} {v x : V I} {w : V I → V I} {A C δ r : ℝ}

variable {K : Type} [Fintype K] [DecidableEq K] {S : V I → Set (V K)}

variable {u u' : Field I} {a b s t : ℝ} {F : V I → Z I} {μ : Measure (V I)}

lemma Motion.eChange (z : Motion U φ v C r) (m : Domain U)
    (W : Wgt μ (vol U)) (a b s t : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ ∈ Icc (0:ℝ) r, ∀ u, H U u →
      B μ a b s t (pullF φ v δ u) (pullF φ v δ u) ≤
      B μ a b s t (u ∘ mv φ v δ) (u ∘ mv φ v δ) + D*δ*N (vol U) u^2 := by
  obtain ⟨L,k,l⟩ := z.jet m
  obtain ⟨M,h,j⟩ := W.ofVol.bound (J I)
  have y := ebd0 I a b s t
  let P := M*L
  let Q := M*Real.sqrt (1+C)
  have n : 0 ≤ P := mul_nonneg h k
  have n' : 0 ≤ Q := mul_nonneg h (Real.sqrt_nonneg _)
  refine ⟨ebd I a b s t*P*(P+2*Q),by positivity,fun δ p u a' => ?_⟩
  have d := hm (z.field m p a')
  have e := (z.cap p).ml (hm a')
  have w := _root_.P.nn (vol U) u
  have f := p.1
  have x : N μ (pullF φ v δ u - u ∘ mv φ v δ) ≤ P*δ*N (vol U) u :=
    (j _ (d.sub e)).trans ((mul_le_mul_of_nonneg_left (l _ p u a') h).trans_eq
      (by unfold P;ring))
  have x' : N μ (u ∘ mv φ v δ) ≤ Q*N (vol U) u :=
    (j _ e).trans ((mul_le_mul_of_nonneg_left ((z.cap p).n (hm a')) h).trans_eq
      (mul_assoc _ _ _).symm)
  refine (quad (W.ofVol.ml d) (W.ofVol.ml e)).trans (add_le_add_right ?_ _)
  have q := x.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right n
    (p.2.trans z.one)) w)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left x y)
    (add_le_add q (mul_le_mul_of_nonneg_left x' (by norm_num : (0:ℝ) ≤ 2)))
    (add_nonneg (_root_.P.nn _ _) (mul_nonneg (by norm_num) (_root_.P.nn _ _))) (by positivity)).trans_eq
    (by ring)

lemma Motion.eStep (z : Motion U φ v C r) (m : Domain U) (h : Fib U S A)
    (g : Good I a b s t) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ ∈ Icc (0:ℝ) r, ∀ u, H U u →
      B (base U S) a b s t (pullF φ v δ u) (pullF φ v δ u) ≤
      B (base U S) a b s t u u + D*δ*N (vol U) u^2 := by
  have W := h.wr m.op
  obtain ⟨L,k,l⟩ := z.eChange m W a b s t
  obtain ⟨M,j,y⟩ := z.weight m h
  obtain ⟨T,q,u⟩ := W.ofVol.bound (J I)
  obtain ⟨c,hc,d⟩ := g.coe
  have e := ebd0 I a b s t
  refine ⟨M*ebd I a b s t*T^2+L,by positivity,fun δ p w hw => ?_⟩
  have b' := hm hw
  have i := mc (str I) b'
  let G := el I a b s t
  have r := y δ p (fun x => G (str I (w x)) (str I (w x))) (ni G i i)
    (fun x => le_trans (by positivity) (d _))
  have f := W.ofVol.ml b'
  have x := u w b'
  have n := _root_.P.nn (vol U) w
  have o := (ubB (a:=a) (b:=b) (s:=s) (t:=t) f f).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left x e) x (_root_.P.nn _ _) (by positivity))
  have a₁ : B (base U S) a b s t (w ∘ mv φ v δ) (w ∘ mv φ v δ) ≤
      (1+M*δ)*B (base U S) a b s t w w := r
  have hp := p.1
  refine (l _ p _ hw).trans ?_
  linarith only [a₁,mul_le_mul_of_nonneg_left o (mul_nonneg j hp)]
end

/-! ## Testing minimality with the translated field -/

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

variable {f g : Sc I}

variable {φ : Sc I} {v x : V I} {w : V I → V I} {A C δ r : ℝ}

variable {K : Type} [Fintype K] [DecidableEq K] {S : V I → Set (V K)}

variable {u u' : Field I} {a b s t : ℝ} {F : V I → Z I} {μ : Measure (V I)}

abbrev MinSol (U : Set (V I)) (μ : Measure (V I)) (a b s t : ℝ) :=
  Sol U μ a b s t (fun _ => True)

lemma vol_korn (W : Wgt μ (vol U)) (k : Korn U) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u, H U u → N (vol U) u ≤ D*N μ (str I ∘ u) := by
  obtain ⟨K,hK,l⟩ := k
  obtain ⟨M,p,j⟩ := W.toVol.bound (J I)
  refine ⟨K*M,mul_nonneg hK p,fun u hu => ?_⟩
  rw [mul_assoc]
  exact (l _ hu).trans (mul_le_mul_of_nonneg_left (j _ (mc _ (W.ofVol.ml (hm hu)))) hK)

lemma solN (g : Good I a b s t) (W : Wgt μ (vol U)) (k : Korn U) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {F u}, ML μ F → MinSol U μ a b s t F u →
      N (vol U) u ≤ D*N μ F := by
  obtain ⟨K,hK,l⟩ := vol_korn W k
  obtain ⟨M,p,j⟩ := g.priori
  refine ⟨K*M,mul_nonneg hK p,fun b h => ?_⟩
  rw [mul_assoc]
  exact (l _ h.1).trans (mul_le_mul_of_nonneg_left (j W b h) hK)

lemma variation (W : Wgt μ (vol U)) (b' : ML μ F)
    (h : MinSol U μ a b s t F u) (k : H U u') :
    B μ a b s t (u'-u) (u'-u) ≤ B μ a b s t u' u' - B μ a b s t u u +
      2*(‖wt I t‖ * N μ F * N μ (val I ∘ (u'-u))) := by
  have e := W.ofVol.ml (hm h.1)
  have j := W.ofVol.ml (hm k)
  have q := npair (wt I t) b' (mc (val I) (j.sub e))
  have l : -B μ a b s t u (u'-u) ≤ ‖wt I t‖ * N μ F * N μ (val I ∘ (u'-u)) := by
    rw [h.2.2 _ (hsub k h.1) trivial]
    exact (neg_le_abs _).trans q
  rw [symB,Bdiff j e e] at l
  rw [Bdiff j e (j.sub e),symB μ _ _ _ _ u',Bdiff j e j,
    symB μ _ _ _ _ u (u'-u),Bdiff j e e,symB μ _ _ _ _ u u']
  linarith only [l]
end

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

variable {f g : Sc I}

variable {φ : Sc I} {v x : V I} {w : V I → V I} {A C δ r : ℝ}

variable {K : Type} [Fintype K] [DecidableEq K] {S : V I → Set (V K)}

variable {u u' : Field I} {a b s t : ℝ} {F : V I → Z I} {μ : Measure (V I)}

lemma var_cost (z : Motion U φ v C r) (m : Domain U) (h : Fib U S A)
    (g : Good I a b s t) (k : Korn U) (i : I) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ, 0 < δ → δ ≤ r → ∀ {F u}, ML (base U S) F →
    MinSol U (base U S) a b s t F u →
      B (base U S) a b s t (pullF φ v δ u-u) (pullF φ v δ u-u) ≤
        D*δ*N (base U S) F^2 := by
  have W := h.wr m.op
  obtain ⟨M,q,l⟩ := z.eStep m h g
  obtain ⟨L,p,y⟩ := z.val m i
  obtain ⟨T,o,x⟩ := W.ofVol.bound (Z I)
  obtain ⟨D,d,j⟩ := solN g W k
  refine ⟨M*D^2 + 2*‖wt I t‖*T*L*D,by positivity,?_⟩
  intro δ hp he F u hf hu
  have e := nn (base U S) F
  have b := j hf hu
  have hu' := z.field m ⟨hp.le,he⟩ hu.1
  have a₁ := (x _ (mc (val I) (hm (hsub hu' hu.1)))).trans
    (mul_le_mul_of_nonneg_left ((y _ hp he u hu.1).trans (mul_le_mul_of_nonneg_left b
      (mul_nonneg p hp.le))) o)
  have a₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nn _ _) b 2) (mul_nonneg q hp.le)
  refine (variation W hf hu hu').trans ?_
  linarith only [l δ ⟨hp.le,he⟩ u hu.1,a₂,mul_le_mul_of_nonneg_left a₁
    (mul_nonneg (norm_nonneg (wt I t)) e)]

lemma rad_est {c x D y : ℝ} (hc : 0 < c) (hd : 0 ≤ D) (p : 0 ≤ δ) (q : 0 ≤ y)
    (e : c*x*x ≤ D*δ*y^2) :
    x ≤ Real.sqrt (D/c)*Real.sqrt δ*y := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt p,div_mul_eq_mul_div,
    div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith only [e]

lemma root_est (z : Motion U φ v C r) (m : Domain U) (h : Fib U S A)
    (g : Good I a b s t) (k : Korn U) (i : I) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ, 0 < δ → δ ≤ r → ∀ {F u}, ML (base U S) F →
    MinSol U (base U S) a b s t F u →
      N (vol U) (pullF φ v δ u-u) ≤ D*Real.sqrt δ*N (base U S) F := by
  have W := h.wr m.op
  obtain ⟨L,p,y⟩ := var_cost z m h g k i
  obtain ⟨M,q,l⟩ := vol_korn W k
  obtain ⟨c,hc,d⟩ := g.coe
  refine ⟨M*Real.sqrt (L/c),by positivity,?_⟩
  intro δ hp he F u hf hu
  have a := hsub (z.field m ⟨hp.le,he⟩ hu.1) hu.1
  have e := rad_est hc p hp.le (nn _ _)
    ((lowB d (W.ofVol.ml (hm a))).trans (y δ hp he hf hu))
  exact (l _ a).trans ((mul_le_mul_of_nonneg_left e q).trans_eq (by ring))
end

/-! ## Square root bound for translated gradients -/

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

variable {f g : Sc I}

variable {φ : Sc I} {v x : V I} {w : V I → V I} {A C δ r : ℝ}

variable {K : Type} [Fintype K] [DecidableEq K] {S : V I → Set (V K)}

variable {u u' : Field I} {a b s t : ℝ} {F : V I → Z I} {μ : Measure (V I)}

lemma osc_shift (z : Motion U φ v C r) (m : Domain U) (h : Fib U S A)
    (g : Good I a b s t) (k : Korn U) (i : I) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ ∈ Icc (0:ℝ) r, ∀ {F u}, ML (base U S) F →
    MinSol U (base U S) a b s t F u →
      N (vol U) (u ∘ mv φ v δ-u) ≤ D*Real.sqrt δ*N (base U S) F := by
  obtain ⟨L,p,l⟩ := root_est z m h g k i
  obtain ⟨M,q,y⟩ := z.jet m
  obtain ⟨T,w,x⟩ := solN g (h.wr m.op) k
  refine ⟨M*T+L,by positivity,?_⟩
  intro δ d F u hf hu
  rcases d.1.eq_or_lt with e|e
  · subst δ
    simp [show mv φ v 0 = id by ext;simp [mv,path],N]
  have b := nn (base U S) F
  have a1 := triangle ((z.cap d).ml (hm hu.1)) (hm hu.1) (hm (z.field m d hu.1))
  have r' := d.2.trans z.one
  have j : δ ≤ Real.sqrt δ := Real.le_sqrt_of_sq_le (by nlinarith)
  have a2 := (y δ d u hu.1).trans (mul_le_mul (mul_le_mul_of_nonneg_left j q)
    (x hf hu) (nn _ _) (by positivity))
  exact a1.trans ((add_le_add a2 (l δ e d.2 hf hu)).trans_eq (by ring))

abbrev row (u : Field I) (i : I) := fun x => (u x).2.1 i

lemma dir_shift (z : Motion U φ v C r) (m : Domain U) (h : Fib U S A)
    (g : Good I a b s t) (k : Korn U) (i : I) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ, 0 < δ → δ ≤ r → ∀ {F u}, ML (base U S) F →
    MinSol U (base U S) a b s t F u →
      N (vol U) (rot u i ∘ mv φ v δ - rot u i - δ • (φ*(dr v ∘ row u i))) ≤
        δ*(D*Real.sqrt δ*N (base U S) F) := by
  obtain ⟨L,p,l⟩ := osc_shift z m h g k i
  refine ⟨‖dr v‖*L,by positivity,?_⟩
  intro δ d e F u hf hu
  have b := nn (base U S) F
  refine translate m i z.cut (hu.1.2 i) d
    (fun s hs => z.cap ⟨hs.1,hs.2.trans e⟩) (mc (dr v) (hu.1.2 i).2.1) (by positivity) ?_
  intro s hs
  have j : s ∈ Icc 0 r := ⟨hs.1,hs.2.trans e⟩
  have b₁ := ((z.cap j).ml (hm hu.1)).sub (hm hu.1)
  let y := u ∘ mv φ v s-u
  have a₁ := (nrot b₁ i).trans ((l s j hf hu).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2) p) b))
  have eq : dr v ∘ row u i ∘ mv φ v s - dr v ∘ row u i = dr v ∘ row y i := by
    ext x; simp [row,y]
  erw [eq]
  exact (nc (dr v) (memLp_pi_iff.mp b₁.snd.fst i)).trans
    ((mul_le_mul_of_nonneg_left a₁ (norm_nonneg _)).trans_eq (by ring))
end

/-! ## A class of quantities admitting a controlled H¹ approximation -/

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

variable {f g : Sc I}

variable {φ : Sc I} {v x : V I} {w : V I → V I} {A C δ r : ℝ}

variable {K : Type} [Fintype K] [DecidableEq K] {S : V I → Set (V K)}

variable {u u' : Field I} {a b s t : ℝ} {F : V I → Z I} {μ : Measure (V I)}

variable {P Q : Field I → Sc I}

lemma gscale (a : HasH1Gradient U f w) (t : ℝ) :
    HasH1Gradient U (t • f) (t • w) := by
  refine ⟨a.1.const_smul _,a.2.1.const_smul _,fun i p h k s => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,a.2.2 i p h k s,mul_neg]

lemma gzero (U : Set (V I)) :
    HasH1Gradient U (0:Sc I) (0:V I → V I) :=
  ⟨MemLp.zero,MemLp.zero,by simp⟩

def AH (U : Set (V I)) (μ : Measure (V I)) (a b s t : ℝ) (P : Field I → Sc I) :=
  ∃ D r : ℝ, 0 ≤ D ∧ 0 < r ∧ ∀ δ, 0 < δ → δ ≤ r → ∀ {F u}, ML μ F →
    MinSol U μ a b s t F u →
      ∃ q w, HasH1Gradient U q w ∧ ML (vol U) (P u) ∧
        N (vol U) (q-P u) ≤ D*Real.sqrt δ*N μ F ∧
        δ*N (vol U) w ≤ D*Real.sqrt δ*N μ F

lemma AH.zero : AH U μ a b s t 0 := by
  refine ⟨0,1,le_rfl,one_pos,fun _ _ _ _ _ _ _ => ⟨_,_,gzero U,MemLp.zero,?_⟩⟩
  simp [N]

lemma AH.cg (p : AH U μ a b s t P) (e : ∀ u, P u =ᵐ[vol U] Q u) : AH U μ a b s t Q := by
  obtain ⟨D,r,h,k,l⟩ := p
  refine ⟨D,r,h,k,?_⟩
  intro δ hp he F u hf hu
  obtain ⟨x,y,z,m,i,j⟩ := l δ hp he hf hu
  exact ⟨x,y,z,m.ae_eq (e u),by rwa [← ng (EventuallyEq.rfl.sub (e u))],j⟩

lemma AH.sub (p : AH U μ a b s t P) (q : AH U μ a b s t Q) : AH U μ a b s t (P-Q) := by
  obtain ⟨D,r,h,k,l⟩ := p
  obtain ⟨D',r',h',k',l'⟩ := q
  refine ⟨D+D',min r r',by positivity,lt_min k k',?_⟩
  intro δ hp he F u hf hu
  obtain ⟨x,y,z,m,i,j⟩ := l δ hp (he.trans (min_le_left _ _)) hf hu
  obtain ⟨x',y',z',m',i',j'⟩ := l' δ hp (he.trans (min_le_right _ _)) hf hu
  refine ⟨_,_,subgrad z z',m.sub m',?_,?_⟩
  · rw [Pi.sub_apply,sub_sub_sub_comm]
    exact (nsub (z.1.sub m) (z'.1.sub m')).trans ((add_le_add i i').trans_eq (by ring))
  · refine (mul_le_mul_of_nonneg_left (nsub z.2.1 z'.2.1) hp.le).trans ?_
    linarith only [j,j']

lemma AH.add (p : AH U μ a b s t P) (q : AH U μ a b s t Q) : AH U μ a b s t (P+Q) := by
  simpa only [zero_sub,sub_neg_eq_add] using p.sub (AH.zero.sub q)
end

/-! ## Directional approximation and recovery of the divergence -/

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

variable {f g : Sc I}

variable {φ : Sc I} {v x : V I} {w : V I → V I} {A C δ r : ℝ}

variable {K : Type} [Fintype K] [DecidableEq K] {S : V I → Set (V K)}

variable {u u' : Field I} {a b s t : ℝ} {F : V I → Z I} {μ : Measure (V I)}

variable {P Q : Field I → Sc I}

def along (i : I) (φ : Sc I) (v : V I) (u : Field I) := φ*(dr v ∘ row u i)

lemma along_ah (z : Motion U φ v C r) (m : Domain U) (h : Fib U S A)
    (g : Good I a b s t) (k : Korn U) (i : I) :
    AH U (base U S) a b s t (along i φ v) := by
  obtain ⟨L,p,l⟩ := root_est z m h g k i
  obtain ⟨M,q,y⟩ := dir_shift z m h g k i
  refine ⟨max M L,r,q.trans (le_max_left _ _),z.pos,?_⟩
  intro δ d e F u hf hu
  have j := z.field m ⟨d.le,e⟩ hu.1
  have b := hsub j hu.1
  have n := nn (base U S) F
  have m' : ML (vol U) (along i φ v u) := z.cut.bdd.mul (mc _ (hu.1.2 i).2.1)
  refine ⟨_,_,gscale (b.2 i) δ⁻¹,m',?_,?_⟩
  · let f := rot u i ∘ mv φ v δ - rot u i
    change N _ (δ⁻¹ • f - along i φ v u) ≤ _
    rw [← mul_le_mul_iff_right₀ d,← nscale d.le,smul_sub,smul_inv_smul₀ d.ne']
    exact (y δ d e hf hu).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.sqrt_nonneg _)) n) d.le)
  · rw [nscale (inv_pos.mpr d).le,mul_inv_cancel_left₀ d.ne']
    exact (nrot (hm b) i).trans ((l δ d e hf hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) n))

lemma along_sub (i : I) (φ : Sc I) (v : V I) :
    along i φ (v+Pi.single i 1) - along i φ v = fun u => φ * mat u i i := by
  ext u x
  simp only [along,Pi.sub_apply,Pi.mul_apply,Function.comp_apply,← mul_sub]
  change φ x * (dot (row u i x) (v+Pi.single i 1) - dot (row u i x) v) = _
  rw [dot_comm,dot_add,dot_comm _ v,add_sub_cancel_left]
  simp [dot,Pi.single_apply,mat,row]
end

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

variable {f g : Sc I}

variable {φ : Sc I} {v x : V I} {w : V I → V I} {A C δ r : ℝ}

variable {K : Type} [Fintype K] [DecidableEq K] {S : V I → Set (V K)}

variable {u u' : Field I} {a b s t : ℝ} {F : V I → Z I} {μ : Measure (V I)}

variable {P Q : Field I → Sc I}

lemma diag_ah (c : Cones U) (m : Domain U) (h : Fib U S A)
    (g : Good I a b s t) (k : Korn U) (i : I) :
    AH U (base U S) a b s t (fun u => mat u i i) := by
  let L := fun φ : Sc I => fun u : Field I => φ * mat u i i
  let Q := fun φ => AH U (base U S) a b s t (L φ)
  have z : Q 0 := by
    rw [show Q 0 = AH U (base U S) a b s t 0 by simp [Q,L];rfl]
    exact AH.zero
  have add : ∀ f g, Q f → Q g → Q (f+g) := by
    intro f g a b
    change AH _ _ _ _ _ _ (L f) at a
    change AH _ _ _ _ _ _ (L g) at b
    exact (a.add b).cg fun u => .of_forall fun x => by simp [L,add_mul]
  have loc (x) (hx : x ∈ closure U) : ∃ D ∈ 𝓝 x, ∀ ψ : Sc I, Cutoff ψ → tsupport ψ ⊆ D → Q ψ := by
    obtain ⟨v,⟨D,l,r,p,j⟩,T,w,r',p',j'⟩ := c x hx i
    refine ⟨D ∩ T,inter_mem l w,fun ψ d e => ?_⟩
    obtain ⟨A,R,y⟩ := motion p j d (e.trans inter_subset_left)
    obtain ⟨A',R',y'⟩ := motion p' j' d (e.trans inter_subset_right)
    have u := (along_ah y' m h g k i).sub (along_ah y m h g k i)
    rw [along_sub] at u
    exact u
  obtain ⟨θ,e,b⟩ := glue _ m.bd.isCompact_closure Q z add loc
  change AH _ _ _ _ _ _ (L θ) at b
  apply b.cg
  intro u
  filter_upwards [m.ae] with x hx
  simp [L,e x (subset_closure hx)]

def divR (u : Field I) : Sc I := fun x => tr (u x).2.1

lemma div_ah (c : Cones U) (m : Domain U) (h : Fib U S A)
    (g : Good I a b s t) (k : Korn U) : AH U (base U S) a b s t divR := by
  have e (T : Finset I) : AH U (base U S) a b s t (∑ i ∈ T, fun u => mat u i i) := by
    induction T using Finset.induction_on with
    | empty => rw [Finset.sum_empty];exact AH.zero
    | @insert i T hi ih =>
      rw [Finset.sum_insert hi]
      exact (diag_ah c m h g k i).add ih
  exact (e Finset.univ).cg fun u => .of_forall fun x => by
    simp only [Finset.sum_apply,divR,tr,mat]
end

/-! ## Products with Lipschitz coefficients -/

section
open Metric
variable {I : Type} [Fintype I] [DecidableEq I] {Ω U : Set (V I)}

variable {f g : Sc I}

set_option maxHeartbeats 80000 in
lemma Part.mult {p q : Sc I} {i : I} (m : Domain U) (l : LocallyLipschitz p)
    (b : Part U i p q) (a : Part U i f g) :
    Part U i (p*f) (q*f+p*g) := by
  obtain ⟨u,k,e⟩ := m.ext (m.loc l).choose_spec
  have z := Part.zero m (b.sub (part_lip m (m.loc l) i))
    (.of_forall fun x => sub_self (p x))
  have y : q =ᵐ[vol U] pd i p := z.mono fun x hx => sub_eq_zero.mp hx
  have Q : ML (vol U) (q*f) := ((lbd k i).mul a.m).ae_eq (by
    filter_upwards [m.ae,y] with x hx h
    rw [Pi.mul_apply,Pi.mul_apply,h,pd,pd,(e x hx).fderiv_eq])
  have F := m.cm_mul l.continuous a.m
  have G := m.cm_mul l.continuous a.d
  refine ⟨F,Q.add G,fun φ d j s => ?_⟩
  have t := a.ibp m (lmull l d.locallyLipschitz) j.mul_left (tsupport_mul_subset_right.trans s)
  have r := m.cm d.continuous
  have u' : (∫ x in U, f x * pd i (p*φ) x) =
      (∫ x in U, (p*f) x * pd i φ x) + (∫ x in U, (q*f) x * φ x) := by
    erw [← integral_add (F.integrable_mul (pd_m d j i)) (Q.integrable_mul r)]
    apply integral_congr_ae
    filter_upwards [m.df (m.loc l),y] with x hx hy
    simp only [Pi.mul_apply]
    rw [hy,pd, (hx.hasFDerivAt.mul (d.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    simp [pd];ring
  have v : (∫ x in U, g x * (p*φ) x) = ∫ x in U, (p*g) x * φ x :=
    integral_congr_ae (.of_forall fun x => by simp;ring)
  rw [u',v] at t
  simp only [Pi.add_apply,add_mul]
  erw [integral_add (Q.integrable_mul r) (G.integrable_mul r)]
  simp only [Pi.mul_apply,vol] at t ⊢
  linarith only [t]
end

/-! ## Lifting weak gradients to the thin domain -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {p q : Sc I} {u : V I → V I} {a b : ℝ} {j : K}

set_option maxHeartbeats 50000 in
lemma cmap (h : Slab U S A δ) {F : ℕ → Sc I}
    (a : Cvg (vol U) F p) :
    Cvg (vol (tube U S δ)) (fun n => F n ∘ xx) (p ∘ xx) := by
  have r := (h.wr h.o).ofVol
  have d := (thin_w (U:=U) (S:=S) h.hd).toVol
  obtain ⟨M,l,b⟩ := r.bound ℝ
  obtain ⟨L,j,k⟩ := d.bound ℝ
  refine ⟨d.ml (h.lift (r.ml a.m)),fun n => d.ml (h.lift (r.ml (a.seq n))),?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using (a.lim.const_mul M).const_mul L :
      Tendsto (fun n => L*(M*N (vol U) (F n-p))) atTop (𝓝 0)) (fun _ => nn _ _)
  intro n
  have z := (a.seq n).sub a.m
  refine (k _ (h.lift (r.ml z))).trans (mul_le_mul_of_nonneg_left ?_ j)
  rw [h.nlift (r.ml z)]
  exact b _ z

set_option maxHeartbeats 50000 in
lemma liftH (h : Slab U S A δ) (a : HasH1Gradient U p u) :
    HasH1Gradient (tube U S δ) (p ∘ xx) (xpad u) := by
  have m := h.bd
  have e := h.cmap (smooth_lim m a.1)
  have d (n) : ContDiff ℝ 1 (sm U p n) := (msmooth m a.1 n).of_le (by simp)
  have k (n) : ContDiff ℝ 1 (sm U p n ∘ (xx : V (I ⊕ K) → V I)) :=
    (d n).comp (lx I K).contDiff
  refine h1gf e.m ?_
  rintro (i|i)
  · refine parts_of_cvg h.td (.inl i) e (h.cmap (smooth_lim m (part a i).d)) k ?_
    intro T l s
    filter_upwards [insets m.op (l.image xc) (show xx '' T ⊆ U by
      rintro _ ⟨z,hz,rfl⟩;exact (s hz).1)] with n hn z hz
    exact ((dx (z:=z) ((d n).differentiable one_ne_zero (xx z))).1 i).trans
      ((part a i).inn m (hn _ (mem_image_of_mem _ hz)))
  · refine parts_of_cvg h.td (.inr i) e (Cvg.const (MemLp.zero : ML (vol (tube U S δ)) (0:Sc (I ⊕ K)))) k ?_
    exact fun _ _ _ => .of_forall fun n z _ =>
      (dx (z:=z) ((d n).differentiable one_ne_zero (xx z))).2 i
end Slab
end

/-! ## Centering each section -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {p q : Sc I} {u : V I → V I} {a b : ℝ} {j : K}

lemma scaled_cen (h : Slab U S A δ) (hx : x ∈ U) :
    (∫ y in secV S δ x, y) = vs (secV S δ x) • δ • cen S x := by
  have y := Measure.setIntegral_comp_smul_of_pos (volume : Measure (V K))
    (fun z => z) (S x) h.hd
  rw [integral_smul] at y
  have d : (Module.finrank ℝ (V K)) = Fintype.card K := by simp [V]
  rw [d] at y
  have e : δ • (∫ z in S x, z) =
      (δ ^ Fintype.card K)⁻¹ • ∫ z in secV S δ x, z := y
  rw [h.sec_vol,cen,mul_smul,smul_comm (gvol S x) δ,
    smul_inv_smul₀ (h.gp hx).ne',e,smul_inv_smul₀ (pow_ne_zero _ h.hd.ne')]

lemma cenZero (h : Slab U S A δ) (hx : x ∈ U) (j : K) :
    (∫ y in secV S δ x, (y j - δ*cen S x j)) = 0 := by
  have c := h.sec_bd hx
  have e := c_int (continuous_id (X:=V K)) c
  let T : V K →L[ℝ] ℝ := .proj j
  have k : (∫ z in secV S δ x, z j) = T (∫ z in secV S δ x, z) :=
    T.integral_comp_comm e
  rw [integral_sub (c_int (continuous_apply j) c) (c_int continuous_const c),k,
    h.scaled_cen hx,setIntegral_const,sub_eq_zero]
  rfl
end Slab
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {p q : Sc I} {u : V I → V I} {a b : ℝ} {j : K}

variable {F : K → Sc I}

section
variable [DecidableEq K]

structure Ctr (U : Set (V I)) (S : V I → Set (V K)) (F : K → Sc I) (C : ℝ) : Prop where
  pos : 0 ≤ C
  lip : ∀ j, LocallyLipschitz (F j)
  eq : ∀ x ∈ U, ∀ j, F j x = cen S x j
  bd : ∀ x ∈ U, ∀ y ∈ S x, ∀ j, |y j-F j x| ≤ C
  der : ∀ x j i, |pd i (F j) x| ≤ C

lemma ctrInit (H : Fib U S A) (m : Domain U) : ∃ F C, Ctr U S F C := by
  obtain ⟨L,l⟩ := H.clip m.op m.bd
  obtain ⟨v,k,e⟩ := l.extend_pi
  obtain ⟨M,b⟩ := m.bd.isCompact_closure.exists_bound_of_continuousOn k.continuous.continuousOn
  obtain ⟨R,p,a⟩ := H.sized m.op m.bd
  let F := fun j => coor j ∘ v
  have d (j) : LipschitzWith L (F j) := by simpa [F] using (coor_l j).comp k
  refine ⟨F,max L (R+M),L.coe_nonneg.trans (le_max_left _ _),
    fun j => (d j).locallyLipschitz,fun x hx j => congrFun (e hx).symm j,?_,
    fun x j i => (lpd (d j) i x).trans (le_max_left _ _)⟩
  intro x hx y hy j
  rw [← Real.norm_eq_abs]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_le_pi_norm y j).trans (a x hx y hy))
    ((norm_le_pi_norm (v x) j).trans (b x (subset_closure hx)))).trans (le_max_right _ _))

def diffC (δ : ℝ) (F : K → Sc I) (j : K) : Sc (I ⊕ K) :=
  coor (.inr j) - δ • (F j ∘ xx)
def gradC (δ : ℝ) (F : K → Sc I) (j : K) :=
  pdv (coor (Sum.inr (α:=I) j)) - δ • xpad (pdv (F j))
end

lemma cLip (c : Ctr U S F C) (j : K) : LocallyLipschitz (diffC δ F j) :=
  (coor_l _).locallyLipschitz.sub (lmull (contDiff_const (c:=δ)
    (𝕜:=ℝ) (n:=1)).locallyLipschitz (locx (c.lip j)))

section
variable [DecidableEq K]

lemma cGrad (h : Slab U S A δ) (c : Ctr U S F C) (j : K) :
    HasH1Gradient (tube U S δ) (diffC δ F j) (gradC δ F j) := by
  have l := (coor_l (.inr j : I ⊕ K)).lipschitzOnWith (s:=tube U S δ)
  have q : OnLip (tube U S δ) (coor (.inr j)) := ⟨1,l⟩
  exact subgrad (h1gf (w:=pdv _) (h.td.i q) (part_lip h.td q)) (gscale (h.lip_h (c.lip j)) δ)
end

end Slab
end

/-! ## Construction and admissibility of the trial field -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {p q : Sc I} {u : V I → V I} {a b : ℝ} {j : K}

variable {F : K → Sc I} {y : Field I} {α : ℝ}

def corr (δ : ℝ) (F : K → Sc I) (p : Sc I) (j : K) :=
  diffC δ F j * (p ∘ xx)
def gcorr (δ : ℝ) (F : K → Sc I) (p : Sc I) (u : V I → V I) (j : K)
    (z : V (I ⊕ K)) (i : I ⊕ K) :=
  gradC δ F j z i * p (xx z) + diffC δ F j z * xpad u z i

lemma corrH (h : Slab U S A δ) (c : Ctr U S F C) (a : HasH1Gradient U p u) (j : K) :
    HasH1Gradient (tube U S δ) (corr δ F p j) (gcorr δ F p u j) := by
  have z := h.liftH a
  refine h1gf (h.td.cm_mul (cLip c j).continuous z.1) fun i => ?_
  exact Part.mult h.td (cLip c j) (part (h.cGrad c j) i) (part z i)

def candidate (δ : ℝ) (F : K → Sc I) (p : Sc I) (u : V I → V I) (y : Field I)
    (α : ℝ) : Field (I ⊕ K) := fun z =>
  ((Sum.elim (y (xx z)).1.1 (fun j => α*corr δ F p j z),(y (xx z)).1.2),
    Sum.elim (fun i => xpad (row y i) z) (fun j => α • gcorr δ F p u j z),
    xpad (fun x => (y x).2.2) z)

lemma candH (h : Slab U S A δ) (c : Ctr U S F C) (a : HasH1Gradient U p u)
    (b : H U y) (α : ℝ) : H (tube U S δ) (candidate δ F p u y α) := by
  refine ⟨h.liftH b.1,?_⟩
  rintro (i|j)
  · exact h.liftH (b.2 i)
  exact gscale (h.corrH c a j) α

lemma candA (h : Slab U S A δ) (c : Ctr U S F C) (p : Sc I) (u : V I → V I)
    (y : Field I) (α : ℝ) : Adm U S δ (fld (candidate δ F p u y α)) := by
  filter_upwards [h.bd.ae] with x hx j
  change (∫ y in secV S δ x, α*corr δ F p j (xy x y)) = 0
  have e (y) : corr δ F p j (xy x y) = (y j - δ*cen S x j)*p x := by
    simp only [corr,diffC,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      Function.comp_apply,xy_x,c.eq x hx];rfl
  simp_rw [e]
  rw [integral_const_mul,integral_mul_const,h.cenZero hx j,zero_mul,mul_zero]
end Slab
end

/-! ## Pointwise errors in the relaxed strain -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {p q : Sc I} {u : V I → V I} {a b : ℝ} {j : K}

variable {F : K → Sc I} {y : Field I} {α : ℝ}

section
variable [DecidableEq I]

lemma dc_le (h : Slab U S A δ) (c : Ctr U S F C) (hz : z ∈ tube U S δ) (j : K) :
    |diffC δ F j z| ≤ C*δ := by
  obtain ⟨x,v,hv,e⟩ := hz
  have a := congrFun e j
  change coor (.inr j) z = δ*v j at a
  simp only [diffC,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,a,
    ← mul_sub,abs_mul,abs_of_pos h.hd]
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (c.bd _ x _ hv _) h.hd.le
end

section
variable [DecidableEq I] [DecidableEq K]

lemma gci (c : Ctr U S F C) (i : I) (j : K) (h : 0 < δ) :
    |gradC δ F j z (.inl i)| ≤ C*δ := by
  simp only [gradC,Pi.sub_apply,pdv,pd_coor,reduceCtorEq,↓reduceIte,zero_sub,abs_neg,
    Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos h]
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (c.der _ _ _) h.le
end

lemma gck {I K : Type} [DecidableEq I] [DecidableEq K] {F : K → Sc I} {p : Sc I} {u : V I → V I} {z : V (I ⊕ K)} (i j : K) :
    gcorr δ F p u j z (.inr i) = if i = j then p (xx z) else 0 := by
  have e (g : V I → V I) : xpad g z (.inr i) = 0 := rfl
  simp only [gcorr,gradC,Pi.sub_apply,pdv,pd_coor,Sum.inr.injEq,Pi.smul_apply,smul_eq_mul,
    e,mul_zero,sub_zero,add_zero]
  split <;> simp_all [eq_comm]

section
variable [DecidableEq I] [DecidableEq K]

def rest (C δ : ℝ) (p : Sc I) (u : V I → V I) (y : Field I) : Sc I :=
  (C*δ) • ((fun x => ‖p x‖) + (fun x => ‖u x‖)) + fun x => ‖(p-divR y) x‖
end

section
variable [DecidableEq I]

lemma rest_up (c : Ctr U S F C) (d : 0 < δ) (p : Sc I) (u : V I → V I)
    (y : Field I) (x : V I) :
    C*δ*(|p x|+‖u x‖) ≤ rest C δ p u y x ∧
    |p x - divR y x| ≤ rest C δ p u y x := by
  have := c.pos
  simp only [rest,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Real.norm_eq_abs]
  constructor <;> simp only [le_add_iff_nonneg_right,le_add_iff_nonneg_left] <;> positivity
end

section
variable [DecidableEq I] [DecidableEq K]

lemma gc_le (h : Slab U S A δ) (c : Ctr U S F C) (hz : z ∈ tube U S δ)
    (p : Sc I) (u : V I → V I) (y : Field I) (i : I) (j : K) :
    |gcorr δ F p u j z (.inl i)| ≤ rest C δ p u y (xx z) := by
  have e : |xpad u z (.inl i)| ≤ ‖u (xx z)‖ := norm_le_pi_norm (u (xx z)) i
  refine (abs_add_le _ _).trans (le_trans ?_ (rest_up c h.hd p u y _).1)
  have := c.pos
  rw [abs_mul,abs_mul,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (gci c i j h.hd) (abs_nonneg _))
    (mul_le_mul (h.dc_le c hz j) e (abs_nonneg _) (mul_nonneg c.pos h.hd.le))
end

end Slab
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {p q : Sc I} {u : V I → V I} {a b : ℝ} {j : K}

variable {F : K → Sc I} {y : Field I} {α : ℝ}

lemma relax_str (m : J I) :
    str (I ⊕ K) (relax K a b m) = relax K a b (str I m) := by
  rw [relax_value,relax_value]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i j
  change symmetricPart _ i j =
    Sum.elim (fun i => Sum.elim (symmetricPart m.2.1 i) (0:V K))
      (fun i => Sum.elim (0:V I)
        (fun j => if j = i then alp a b (Fintype.card K) * tr (symmetricPart m.2.1) else 0)) i j
  rw [symTr]
  cases i <;> cases j <;> simp [symmetricPart]
  split <;> split <;> first | ring1 | grind

section
variable [DecidableEq I]

set_option maxHeartbeats 120000 in
lemma corr_est (h : Slab U S A δ) (c : Ctr U S F C) (hz : z ∈ tube U S δ)
    (p : Sc I) (u : V I → V I) (y : Field I) (a b : ℝ) :
    ‖candidate δ F p u y (alp a b (Fintype.card K)) z - relax K a b (y (xx z))‖ ≤
      |alp a b (Fintype.card K)| * rest C δ p u y (xx z) := by
  let α := alp a b (Fintype.card K)
  let R := rest C δ p u y (xx z)
  have d := rest_up c h.hd p u y (xx z)
  have r : 0 ≤ R := (abs_nonneg _).trans d.2
  have q : 0 ≤ |α| * R := mul_nonneg (abs_nonneg _) r
  rw [relax_value,Prod.norm_def,Prod.norm_def,Prod.norm_def]
  refine max_le (max_le ((pi_norm_le_iff_of_nonneg q).mpr ?_) ?_)
    (max_le ((pi_norm_le_iff_of_nonneg q).mpr ?_) ?_)
  · rintro (i|j)
    · exact (show ‖(y (xx z)).1.1 i - (y (xx z)).1.1 i‖ ≤ _ by simpa using q)
    change ‖α*(diffC δ F j z*p (xx z))-0‖ ≤ _
    rw [sub_zero,Real.norm_eq_abs,abs_mul,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (mul_le_mul (h.dc_le c hz j) (le_add_of_nonneg_right (norm_nonneg _))
      (abs_nonneg _) (mul_nonneg c.pos h.hd.le)).trans d.1
  · exact (show ‖(y (xx z)).1.2-(y (xx z)).1.2‖ ≤ _ by simpa using q)
  · rintro (i|i)
    · change ‖xpad (row y i) z - xpad (row y i) z‖ ≤ _
      simpa using q
    apply (pi_norm_le_iff_of_nonneg q).mpr
    rintro (j|j)
    · change ‖α*gcorr δ F p u i z (.inl j) - 0‖ ≤ _
      rw [sub_zero,Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (h.gc_le c hz p u y j i) (abs_nonneg _)
    change ‖α*gcorr δ F p u i z (.inr j) -
      (if j = i then α*divR y (xx z) else 0)‖ ≤ _
    rw [gck]
    split
    · rw [← mul_sub,Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left d.2 (abs_nonneg _)
    simpa using q
  · change ‖(xpad (fun x => (y x).2.2) z) - xpad (fun x => (y x).2.2) z‖ ≤ _
    simpa using q
end

end Slab
end

/-! ## Integral estimates for the trial field -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {p q : Sc I} {u : V I → V I} {a b : ℝ} {j : K}

variable {F : K → Sc I} {y : Field I} {α : ℝ}

set_option maxHeartbeats 80000 in
lemma divN (a : H U y) :
    N (vol U) (divR y) ≤ Fintype.card I*N (vol U) y := by
  have d := hm a
  refine (n2_sum (fun i => mm a i i)).trans
    ((Finset.sum_le_sum (g:=fun _ => N (vol U) y) ?_).trans_eq (by simp))
  intro i _
  exact (nmono (mm a i i) (a.2 i).2.1 (.of_forall fun x =>
    norm_le_pi_norm ((y x).2.1 i) i)).trans (nrot d i)

set_option maxHeartbeats 80000 in
lemma restN (hp : HasH1Gradient U p u) (m : ML (vol U) (divR y))
    (c : 0 ≤ C) (d : 0 < δ) :
    ML (vol U) (rest C δ p u y) ∧
      N (vol U) (rest C δ p u y) ≤ C*δ*(N (vol U) p + N (vol U) u) + N (vol U) (p-divR y) := by
  have a := hp.1
  have b := hp.2.1
  have g := a.sub m
  have l := (a.norm.add b.norm).const_smul (C*δ)
  refine ⟨l.add g.norm,(n2_add l _).trans ?_⟩
  rw [nscale (mul_nonneg c d.le),nnorm g]
  have j := n2_add a.norm (fun x => ‖u x‖)
  rw [nnorm a,nnorm b] at j
  exact add_le_add_left (mul_le_mul_of_nonneg_left j (mul_nonneg c d.le)) _

set_option maxHeartbeats 80000 in
lemma restAlgebra {L M n x y z r f : ℝ}
    (l : 0 ≤ L) (m : 0 ≤ M) (k : 0 ≤ n) (c : 0 ≤ C) (d : 0 < δ) (e : δ ≤ 1)
    (hf : 0 ≤ f) (h₁ : x ≤ z+n*r) (h₂ : z ≤ L*Real.sqrt δ*f)
    (h₃ : δ*y ≤ L*Real.sqrt δ*f) (h₄ : r ≤ M*f) :
    C*δ*(x+y)+z ≤ (C*(L+n*M+L)+L)*Real.sqrt δ*f := by
  have q : δ ≤ Real.sqrt δ := Real.le_sqrt_of_sq_le (by nlinarith)
  have a := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add h₂
    (mul_le_mul_of_nonneg_left h₄ k))) d.le
  have b := mul_le_of_le_one_left (mul_nonneg (mul_nonneg l (Real.sqrt_nonneg δ)) hf) e
  have j := mul_le_mul_of_nonneg_right q (mul_nonneg k (mul_nonneg m hf))
  have u : δ*(x+y) ≤ (L+n*M+L)*Real.sqrt δ*f := by linarith only [a,b,j,h₃]
  linarith only [mul_le_mul_of_nonneg_left u c,h₂]
end Slab
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {p q : Sc I} {u : V I → V I} {a b : ℝ} {j : K}

variable {F : K → Sc I} {y : Field I} {α : ℝ}

section
variable [DecidableEq I]

set_option maxHeartbeats 40000 in
lemma tGen (h : Slab U S A δ) (hy : H U y) (R : J I →L[ℝ] J (I ⊕ K)) :
    ML (thin U S δ) (fun x => R (str I (upField y x))) ∧
    ML (thin U S δ) (R ∘ upField y) := by
  have m : ML (thin U S δ) (upField y) := h.lift ((h.wr h.o).ofVol.ml (hm hy))
  exact ⟨mc R (mc (str I) m),mc R m⟩

set_option maxHeartbeats 30000 in
lemma target_m (h : Slab U S A δ) (hy : H U y) (a b : ℝ) :
    ML (thin U S δ) (target a b y) ∧
      ML (thin U S δ) (relax K a b ∘ upField y) := by
  unfold target
  exact h.tGen hy (relax K a b)
end

set_option maxHeartbeats 40000 in
lemma rawCompare (w : Field (I ⊕ K)) (a b : ℝ) (y : Field I) :
    str (I ⊕ K) ∘ w - target a b y =
    str (I ⊕ K) ∘ (w-relax K a b ∘ upField y) := by
  funext z
  change str (I ⊕ K) (w z) - target a b y z =
    str (I ⊕ K) (w z - relax K a b (y (xx z)))
  rw [map_sub]
  exact congrArg (fun x => str (I ⊕ K) (w z)-x) (relax_str (K:=K) (a:=a) (b:=b) (y (xx z))).symm
end Slab
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {p q : Sc I} {u : V I → V I} {a b : ℝ} {j : K}

variable {F : K → Sc I} {y : Field I} {α : ℝ}

set_option maxHeartbeats 55000 in
lemma errGen (G : J (I ⊕ K) →L[ℝ] J (I ⊕ K)) (h : Slab U S A δ) {w₁ w₂ : Field (I ⊕ K)} (i : ML (thin U S δ) w₁)
    (l : ML (thin U S δ) w₂) (E : ML (base U S) p)
    (k : ∀ z ∈ tube U S δ, ‖w₁ z - w₂ z‖ ≤ |α| * p (xx z)) :
    N (thin U S δ) (G ∘ (w₁-w₂)) ≤
      ‖G‖ * (|α| * N (base U S) p) := by
  have j := i.sub l
  refine (nc G j).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (nmono j ((h.lift E).const_smul |α|) ?_).trans_eq ?_
  · have u₀ := (thin_w (S:=S) h.hd).ofVol.ac.ae_le h.td.ae
    filter_upwards [u₀] with z hz
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_abs]
    exact (k z hz).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _))
  · rw [nscale (abs_nonneg _),h.nlift E]
end Slab
end

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A B C δ : ℝ}

variable {f g : Sc (I ⊕ K)} {x : V I}

namespace Slab
variable (h : Slab U S A δ) {z w : V (I ⊕ K)} {r : ℝ}

variable {p q : Sc I} {u : V I → V I} {a b : ℝ} {j : K}

variable {F : K → Sc I} {y : Field I} {α : ℝ}

set_option maxHeartbeats 80000 in
lemma trial_base (h : Slab U S A δ) (c : Ctr U S F C)
    (hy : H U y) (hp : HasH1Gradient U p u)
    (E : ML (base U S) (rest C δ p u y)) (a b : ℝ) :
    Trial (tube U S δ) (thin U S δ) (Adm U S δ) a b y
      (‖str (I ⊕ K)‖ * (|alp a b (Fintype.card K)| * N (base U S) (rest C δ p u y))) := by
  let α := alp a b (Fintype.card K)
  let w := candidate δ F p u y α
  obtain ⟨M,l⟩ := h.target_m hy a b
  have hw := h.candH c hp hy α
  refine ⟨M,w,hw,h.candA c p u y α,?_⟩
  rw [rawCompare]
  exact h.errGen (str _) (h.tm (hm hw)) l E (α:=α)
    (fun z hz => h.corr_est c hz p u y a b)
end Slab
end

/-! ## Uniform trial estimate -/

section
open Metric
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {U P : Set (V I)} {S : V I → Set (V K)} {A C δ : ℝ}

variable {a b s t : ℝ} {f : V I → Z I} {u : Field I} {v : Field (I ⊕ K)}

set_option maxHeartbeats 120000 in
lemma trialEst (a b : ℝ) (h : Fib U S A) (m : Domain U) (k : Korn U) (e : Cones U)
    (g : Good I a (red a b (Fintype.card K)) s t) : TrialEst U S a b s t := by
  obtain ⟨F,C,c⟩ := Slab.ctrInit h m
  obtain ⟨L,r,l,d,z⟩ := div_ah e m h g k
  obtain ⟨M,q,y⟩ := solN g (h.wr m.op) k
  obtain ⟨T,j,u⟩ := (h.wr m.op).ofVol.bound ℝ
  let D := C*(L+Fintype.card I*M+L)+L
  have dp : 0 ≤ D := by have := c.pos;unfold D;positivity
  let α := alp a b (Fintype.card K)
  refine ⟨‖str (I ⊕ K)‖*(|α| * (T*D)),r,by positivity,d,?_⟩
  intro δ p h1 hr f w hf hw
  let v : Slab U S A δ := ⟨h,m.op,m.bd,p,h1⟩
  obtain ⟨r',g',a',m',z',d'⟩ := z δ p hr hf hw
  obtain ⟨x,n⟩ := Slab.restN a' m' c.pos p
  have A := (u _ x).trans (mul_le_mul_of_nonneg_left (n.trans
    (Slab.restAlgebra l q (Nat.cast_nonneg _) c.pos p h1 (nn _ _)
      ((nsum' a'.1 m').trans (add_le_add_right (Slab.divN hw.1) _)) z' d' (y hf hw))) j)
  obtain ⟨target,w',b',k',e'⟩ := v.trial_base c hw.1 a' ((h.wr m.op).ofVol.ml x) a b
  refine ⟨target,w',b',k',e'.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left A (abs_nonneg α))
    (norm_nonneg (str (I ⊕ K)))).trans_eq (by unfold D;ring)
end

/-! ## The spectral convergence estimate -/

section
lemma on_smooth {m d : ℕ} {U : Set (Horizontal (m+1))}
    {S : Horizontal (m+1) → Set (Vertical d)} {a b s t : ℝ}
    (o : IsOpen U) (bd : Bornology.IsBounded U) (sm : SmoothBoundary U)
    (f : HasSliceCharts (m+1) d U S)
    (g : Good (Fin (m+1) ⊕ Fin d) a b s t) (hn : 0 < a + d*b)
    (g₀ : Good (Fin (m+1)) a (red a b d) s t) :
    SolBound U S a b s t := by
  have dom : Domain U := ⟨o,bd⟩
  obtain ⟨A,⟨h⟩⟩ := fib_intro f
  obtain ⟨B,r,l⟩ := regular dom sm
  have g₁ : Good (Fin (m+1)) a (red a b (Fintype.card (Fin d))) s t := by
    rw [Fintype.card_fin];exact g₀
  exact converge g (by rw [Fintype.card_fin];exact hn) g₁ o bd h l.korn
    (Slab.testEst h l) (trialEst a b h dom l.korn (cones dom sm) g₁)

lemma thin_eq (m d : ℕ) (U : Set (Horizontal m)) (S : Horizontal m → Set (Vertical d))
    (δ : ℝ) : thinMeasure m d U S δ = thin U S δ := by
  unfold thin
  rw [Fintype.card_fin]
  rfl

set_option maxHeartbeats 140000 in
theorem spectral :
    ∀ (m d : ℕ) (U : Set (Horizontal (m + 1)))
      (slices : Horizontal (m + 1) → Set (Vertical d))
      (E k t σ : ℝ),
      0 < d → IsOpen U → U.Nonempty → Bornology.IsBounded U → SmoothBoundary U →
      HasSliceCharts (m + 1) d U slices →
      0 < E → 0 < k → 0 < t → -(1 / ((m : ℝ) + d)) < σ → σ < 1 →
      let μ₀ := limitMeasure (m + 1) d U slices
      let stiffness := E / (12 * (1 - σ ^ 2))
      let shear := E * k / (2 * (1 - σ) * t ^ 2)
      let mass := t ^ 2 / 12
      ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
        ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
          ∀ f : Horizontal (m + 1) → Horizontal (m + 1) × ℝ,
            MemLp f 2 μ₀ →
            let μδ := thinMeasure (m + 1) d U slices δ
            ∃ (u₀ : PlateField (Fin (m + 1))) (uδ : PlateField (Fin (m + 1) ⊕ Fin d)),
              SolvesPlate U μ₀ (stiffness * (1 - σ))
                (stiffness * ((1 - σ) * σ / ((1 - σ) + d * σ))) shear mass
                (fun _ => True) f u₀ ∧
              SolvesPlate (thinDomain (m + 1) d U slices δ) μδ (stiffness * (1 - σ))
                (stiffness * σ) shear mass (HasZeroTransverseMean U slices δ)
                (extendData f) uδ ∧
              pairL2Norm μδ
                  (fun x => (uδ.rotation x, uδ.displacement x) -
                    extendData (fun y => (u₀.rotation y, u₀.displacement y)) x) ≤
                C * Real.sqrt δ * pairL2Norm μ₀ f := by
  intro m d U S E k t σ hd o _ bd sm f hE hk ht h₁ h₂ μ₀ D shear mass

  obtain ⟨g,hn,g₀,e⟩ := coeff hd hE hk ht h₁ h₂
  obtain ⟨C,r,p,q,l,y⟩ := on_smooth o bd sm f g hn g₀
  refine ⟨C,r,p,q,l,?_⟩
  intro δ hδ h f' hf μδ
  obtain ⟨u,v,x,z,n⟩ := y δ hδ h f' hf
  refine ⟨fld u,fld v,?_,?_,?_⟩
  · have b := x.out
    rw [Fintype.card_fin,e] at b
    exact b
  · dsimp only [μδ]
    rw [thin_eq]
    exact z.out
  · dsimp only [μδ]
    rw [thin_eq]
    exact n
end

end P
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_20094.main := P.spectral
