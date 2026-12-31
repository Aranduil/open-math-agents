import OMAReductions.R_minc_gyires_permanent_ratio_inequality_R1_H2_R1
import Mathlib
-- Credit: @iKzN with OpenAI Codex
-- Source: https://yair-lavi.com/mincs-list/conjecture-20/
-- Boundary tests for the one-sided Gram inequality in the parent reduction.
-- Strict block closure is known, see https://hexagonmath.org/pdf/2612.00116v1.
-- Here averaging across a tight cut rules out such a cut at a fixed-order minimum,
-- irrespective of the single-term inequality in smaller orders.

namespace OMA.R_minc_gyires_permanent_ratio_inequality_R1_H2_R1_H2_R1

open Finset Matrix Filter
open scoped Topology

variable {n : ℕ}

private lemma compact_ds (n : ℕ) :
    IsCompact {X : Matrix (Fin n) (Fin n) ℝ | (∀ i j, 0 ≤ X i j) ∧
      (∀ i, ∑ j, X i j = 1) ∧ ∀ j, ∑ i, X i j = 1} := by
  have box : IsCompact {X : Matrix (Fin n) (Fin n) ℝ | ∀ i, ∀ j, X i j ∈ Set.Icc (0:ℝ) 1} := by
    change IsCompact {X : Fin n → Fin n → ℝ | ∀ i, ∀ j, X i j ∈ Set.Icc (0:ℝ) 1}
    simpa [Set.pi] using (isCompact_univ_pi (ι := Fin n) fun _ =>
      isCompact_univ_pi (ι := Fin n) fun _ => (isCompact_Icc (a := (0:ℝ)) (b := 1)))
  refine box.of_isClosed_subset ?_ ?_
  · simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const ?_) (IsClosed.inter (isClosed_iInter fun i =>
      isClosed_eq ?_ continuous_const) (isClosed_iInter fun j => isClosed_eq ?_ continuous_const))
    all_goals fun_prop
  · intro X h i j
    exact ⟨h.1 i j, (single_le_sum (f := X i) (fun k _ => h.1 i k) (mem_univ j)).trans
      (h.2.1 i).le⟩

private lemma diag_pos {X : Matrix (Fin n) (Fin n) ℝ} (h : (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j = 1) ∧ (∀ j, ∑ i, X i j = 1)) :
    0 < (X * Xᵀ).permanent := by
  have nn (i j) : 0 ≤ (X * Xᵀ) i j := by
    rw [Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (h.1 i k) (h.1 j k)
  have diag (i) : 0 < (X * Xᵀ) i i := by
    obtain ⟨k,hk⟩ : ∃ k, X i k ≠ 0 := by
      by_contra! hz
      have := h.2.1 i
      simp [hz] at this
    simp only [Matrix.mul_apply,transpose_apply,← sq]
    exact sum_pos' (fun k _ => sq_nonneg _) ⟨k,mem_univ _,sq_pos_of_ne_zero hk⟩
  unfold Matrix.permanent
  exact sum_pos' (fun σ _ => prod_nonneg fun i _ => nn _ _)
    ⟨1,mem_univ _,prod_pos fun i _ => diag i⟩

private theorem falls {f : ℝ → ℝ} (neg : deriv f 0 < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, f t < f 0 := by
  have h := (differentiableAt_of_deriv_ne_zero neg.ne).hasDerivAt
  have low := ((hasDerivAt_iff_tendsto_slope.mp h).eventually (gt_mem_nhds neg))
  filter_upwards [low.filter_mono (nhdsGT_le_nhdsNE _), self_mem_nhdsWithin] with t ht pos
  rw [slope_def_field,sub_zero] at ht
  exact lt_of_not_ge fun h => ht.not_ge (div_nonneg (sub_nonneg.mpr h) (show 0 < t from pos).le)

private theorem test_ray {f : ℝ → ℝ} (cont : Continuous f)
    (low : ∀ᶠ t in 𝓝[>] (0:ℝ), f 0 ≤ f t) :
    0 ≤ deriv f 0 ∧ (deriv f 0 = 0 → 0 ≤ deriv (deriv f) 0) := by
  constructor
  · by_contra! h
    obtain ⟨t,a,b⟩ := (low.and (falls h)).exists
    exact b.not_ge a
  intro eq
  by_contra! h
  have neg := falls h
  rw [eq] at neg
  obtain ⟨u,hu,good⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (low.and neg)
  have up : 0 < u := hu
  have less (x) (hx : x ∈ Set.Ioo 0 u) : deriv f x < 0 :=
    (good ⟨hx.1,hx.2.le⟩).2
  obtain ⟨x,hx,line⟩ := exists_deriv_eq_slope f up cont.continuousOn
    (fun x hx => (differentiableAt_of_deriv_ne_zero (less x hx).ne).differentiableWithinAt)
  have sign := less x hx
  rw [line,sub_zero] at sign
  exact sign.not_ge (div_nonneg (sub_nonneg.mpr (good ⟨up,le_rfl⟩).1) up.le)

private theorem ray_condition {A : Matrix (Fin n) (Fin n) ℝ}
    (ds : (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)) (optimal : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      ((∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j = 1) ∧ (∀ j, ∑ i, X i j = 1)) →
      A.permanent^2 * (X * Xᵀ).permanent ≤ X.permanent^2 * (A * Aᵀ).permanent) :
    ∀ D : Matrix (Fin n) (Fin n) ℝ,
      (∀ i, ∑ j, D i j = 0) → (∀ j, ∑ i, D i j = 0) → (∀ i j, A i j = 0 → 0 ≤ D i j) →
      let X := fun t : ℝ => A + t • D
      let F := fun t : ℝ => (A * Aᵀ).permanent * (X t).permanent^2 -
        A.permanent^2 * (X t * (X t)ᵀ).permanent
      0 ≤ deriv F 0 ∧ (deriv F 0 = 0 → 0 ≤ deriv (deriv F) 0) := by
  intro D r c feasible X F
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j, 0 ≤ X t i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    rcases (ds.1 i j).eq_or_lt with z|p
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [X,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,← z,zero_add]
      exact mul_nonneg (show 0 < t from ht).le (feasible i j z.symm)
    · have h : Continuous (fun t => X t i j) := by
        simp only [X,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]; fun_prop
      have pos : 0 < X 0 i j := by simpa [X] using p
      exact ((h.continuousAt.eventually (lt_mem_nhds pos)).mono fun _ ht => ht.le).filter_mono
        nhdsWithin_le_nhds
  apply test_ray
  · simp only [F,X,Matrix.permanent,Matrix.mul_apply,Matrix.add_apply,
      Matrix.smul_apply,Matrix.transpose_apply,smul_eq_mul]
    fun_prop
  filter_upwards [ev] with t ht
  have bound := optimal (X t) ⟨ht,by
    intro i
    simp [X,sum_add_distrib,← mul_sum,r,ds.2.1],by
    intro j
    simp [X,sum_add_distrib,← mul_sum,c,ds.2.2]⟩
  have val : F 0 = 0 := by simp [F,X,mul_comm]
  rw [val]
  exact sub_nonneg.mpr (by rw [mul_comm (A * Aᵀ).permanent]; exact bound)

private theorem expansion (block : ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (U V : Finset (Fin n)),
    U.card = V.card → (∀ i j, X i j ≠ 0 → (i ∈ U ↔ j ∈ V)) →
    ∀ a ∈ U, ∀ b ∉ U,
      let Y := Matrix.of fun i j => (X i j + X (Equiv.swap a b i) j) / 2
      2 * Y.permanent = X.permanent) {A : Matrix (Fin n) (Fin n) ℝ}
    (ds : (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)) (strict : ∀ a b, A a ≠ A b →
      let Y := Matrix.of fun i j => (A i j + A (Equiv.swap a b i) j) / 2
      A.permanent * (Y * Aᵀ).permanent < (A * Aᵀ).permanent * Y.permanent) :
    ∀ U V : Finset (Fin n), U.Nonempty → U ≠ univ →
      (∀ i ∈ U, ∀ j ∉ V, A i j = 0) → U.card < V.card := by
  intro U V nonempty proper zero
  have inside (i) (hi : i ∈ U) : ∑ j ∈ V, A i j = 1 := by
    rw [← ds.2.1 i]
    exact sum_subset (subset_univ _) fun j _ hj => zero i hi j hj
  have rows : (∑ i ∈ U, ∑ j ∈ V, A i j) = (U.card : ℝ) := by
    calc
      _ = ∑ _i ∈ U, (1:ℝ) := sum_congr rfl inside
      _ = _ := by simp
  have cols : (∑ i, ∑ j ∈ V, A i j) = (V.card : ℝ) := by
    erw [sum_comm (f := fun i j => A i j)]
    simp [ds.2.2]
  have split := sum_add_sum_compl U (fun i => ∑ j ∈ V, A i j)
  rw [rows,cols] at split
  have nn (i) : 0 ≤ ∑ j ∈ V, A i j := sum_nonneg fun j _ => ds.1 i j
  have low : (U.card : ℝ) ≤ V.card := by
    linarith only [split,sum_nonneg (s := Uᶜ) fun i _ => nn i]
  by_contra! contra
  have eq : U.card = V.card := le_antisymm (by exact_mod_cast low) contra
  rw [eq] at split
  have outside (i) (hi : i ∉ U) (j) (hj : j ∈ V) : A i j = 0 := by
    have le := single_le_sum (f := fun i => ∑ j ∈ V, A i j) (fun i _ => nn i)
      (mem_compl.mpr hi : i ∈ Uᶜ)
    have val := single_le_sum (f := A i) (fun j _ => ds.1 i j) hj
    exact le_antisymm (by linarith only [val,le,split]) (ds.1 i j)
  have cut (i j) (h : A i j ≠ 0) : i ∈ U ↔ j ∈ V :=
    ⟨fun hi => Classical.byContradiction fun hj => h (zero i hi j hj),
      fun hj => Classical.byContradiction fun hi => h (outside i hi j hj)⟩
  have gramCut (i j) (h : (A * Aᵀ) i j ≠ 0) : i ∈ U ↔ j ∈ U := by
    by_contra ne
    apply h
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro k _
    rw [transpose_apply]
    by_cases h₁ : A i k = 0
    · exact mul_eq_zero_of_left h₁ _
    have h₂ : A j k = 0 := Classical.byContradiction fun hj => ne ((cut i k h₁).trans (cut j k hj).symm)
    exact mul_eq_zero_of_right _ h₂
  obtain ⟨a,ha⟩ := nonempty
  obtain ⟨b,hb⟩ : ∃ b, b ∉ U := by
    by_contra! h
    exact proper (eq_univ_of_forall h)
  have diff : A a ≠ A b := by
    intro e
    have z (j) : A a j = 0 := by
      by_cases hj : j ∈ V
      · rw [e]; exact outside b hb j hj
      · exact zero a ha j hj
    have := ds.2.1 a
    simp [z] at this
  let M := Matrix.of fun i j => (A i j + A (Equiv.swap a b i) j) / 2
  have p : 2 * M.permanent = A.permanent := block n A U V eq cut a ha b hb
  have q : 2 * (M * Aᵀ).permanent = (A * Aᵀ).permanent := by
    have e : M * Aᵀ = Matrix.of fun i j => ((A * Aᵀ) i j + (A * Aᵀ) (Equiv.swap a b i) j) / 2 := by
      ext i j
      simp only [M,Matrix.mul_apply,of_apply,add_mul,div_mul_eq_mul_div,← sum_div,sum_add_distrib]
    rw [e]
    exact block n (A * Aᵀ) U U rfl gramCut a ha b hb
  have h : A.permanent * (M * Aᵀ).permanent < (A * Aᵀ).permanent * M.permanent := strict a b diff
  rw [← p,← q] at h
  linarith only [h]

-- Averaging two rows across a tight cut halves the permanent.
def H1 : Prop :=
  ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (U V : Finset (Fin n)),
    U.card = V.card → (∀ i j, X i j ≠ 0 → (i ∈ U ↔ j ∈ V)) →
    ∀ a ∈ U, ∀ b ∉ U,
      let Y := Matrix.of fun i j => (X i j + X (Equiv.swap a b i) j) / 2
      2 * Y.permanent = X.permanent

-- Every global ratio minimizer obeys a strict polarized test for unequal rows.
def H2 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    ((∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)) →
    (∀ X : Matrix (Fin n) (Fin n) ℝ,
      ((∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j = 1) ∧ (∀ j, ∑ i, X i j = 1)) →
      A.permanent^2 * (X * Xᵀ).permanent ≤ X.permanent^2 * (A * Aᵀ).permanent) →
    (∀ i j, (∀ k, A i k = 0 ↔ A j k = 0) → A i = A j) ∧
    (∀ a b, A a ≠ A b →
      let Y := Matrix.of fun i j => (A i j + A (Equiv.swap a b i) j) / 2
      A.permanent * (Y * Aᵀ).permanent < (A * Aᵀ).permanent * Y.permanent)

-- Strict Hall expansion, pair tests and first/second order criticality.
def H3 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ,
    ((∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)) →
    (∃ i j, A i j = 0) → (∀ i j, (∀ k, A i k = 0 ↔ A j k = 0) → A i = A j) →
    (∀ U V : Finset (Fin n), U.Nonempty → U ≠ univ →
      (∀ i ∈ U, ∀ j ∉ V, A i j = 0) → U.card < V.card) →
    (∀ a b, A a ≠ A b →
      let Y := Matrix.of fun i j => (A i j + A (Equiv.swap a b i) j) / 2
      A.permanent * (Y * Aᵀ).permanent < (A * Aᵀ).permanent * Y.permanent) →
    (∀ D : Matrix (Fin n) (Fin n) ℝ,
      (∀ i, ∑ j, D i j = 0) → (∀ j, ∑ i, D i j = 0) → (∀ i j, A i j = 0 → 0 ≤ D i j) →
      let X := fun t : ℝ => A + t • D
      let F := fun t : ℝ => (A * Aᵀ).permanent * (X t).permanent^2 -
        A.permanent^2 * (X t * (X t)ᵀ).permanent
      0 ≤ deriv F 0 ∧ (deriv F 0 = 0 → 0 ≤ deriv (deriv F) 0)) →
    (n.factorial : ℝ) / (n : ℝ)^n * (A * Aᵀ).permanent < A.permanent^2

set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → H3 →
    OMA.R_minc_gyires_permanent_ratio_inequality_R1_H2_R1.H2 := by
  intro block pair residual n hn A nn rows cols zero _
  let D := {X : Matrix (Fin n) (Fin n) ℝ | (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j = 1) ∧ (∀ j, ∑ i, X i j = 1)}
  let c := (n.factorial : ℝ) / (n : ℝ)^n
  let R (X : Matrix (Fin n) (Fin n) ℝ) := X.permanent^2 / (X*Xᵀ).permanent
  have ha : A ∈ D := ⟨nn,rows,cols⟩
  have cont : ContinuousOn R D := by
    refine ContinuousOn.div ?_ ?_ (fun _ hx => (diag_pos hx).ne')
    · apply Continuous.continuousOn
      simp only [Matrix.permanent]
      fun_prop
    · apply Continuous.continuousOn
      simp only [Matrix.permanent,Matrix.mul_apply,transpose_apply]
      fun_prop
  have usable (X : Matrix (Fin n) (Fin n) ℝ) (hx : X ∈ D) (opt : ∀ Y ∈ D, R X ≤ R Y) :
      (∀ Y ∈ D, X.permanent^2 * (Y * Yᵀ).permanent ≤
        Y.permanent^2 * (X * Xᵀ).permanent) :=
    fun Y hy => (div_le_div_iff₀ (diag_pos hx) (diag_pos hy)).mp (opt Y hy)
  have improve (X : Matrix (Fin n) (Fin n) ℝ) (hx : X ∈ D) (opt : ∀ Y ∈ D, R X ≤ R Y) (z : ∃ i j, X i j = 0) :
      c < R X := by
    have low := usable X hx opt
    obtain ⟨rigid,strict⟩ := pair n X hx low
    apply (lt_div_iff₀ (diag_pos hx)).mpr
    exact residual n hn X hx z rigid (expansion block hx strict) strict (ray_condition hx low)
  obtain ⟨B,hb,minB⟩ := (compact_ds n).exists_isMinOn ⟨A,ha⟩ cont
  have minB' : ∀ Y ∈ D, R B ≤ R Y := fun _ h => minB h
  apply (lt_div_iff₀ (diag_pos ha)).mp
  change c < R A
  by_cases z : ∃ i j, B i j = 0
  · exact lt_of_lt_of_le (improve B hb minB' z) (minB' A ha)
  push Not at z
  have rigid := (pair n B hb (usable B hb minB')).1
  have same (i k) : B i = B k := rigid _ _ fun j => iff_of_false (z i j) (z k j)
  have hn' : 0 < n := by omega
  have value : B = Matrix.of (fun _ _ : Fin n => (n : ℝ)⁻¹) := by
    ext i j
    have h := hb.2.2 j
    have row : (∑ k, B k j) = ∑ _k : Fin n, B i j :=
      sum_congr rfl fun k _ => congrFun (same k i) j
    rw [row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    rw [of_apply]
    apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by positivity)
    rw [h,mul_inv_cancel₀ (by positivity)]
  have bg : B*Bᵀ = B := by
    rw [value]
    ext i j
    simp [Matrix.mul_apply]
    field_simp
  have bp : B.permanent = c := by
    rw [value]
    simp [Matrix.permanent,Fintype.card_perm,c,div_eq_mul_inv]
  have equal : R B = c := by
    unfold R
    rw [bg,bp,sq,mul_div_cancel_right₀ _ (show c ≠ 0 by unfold c; positivity)]
  by_contra! h
  exact h.not_gt (improve A ha (fun Y hy => h.trans (equal.ge.trans (minB' Y hy))) zero)

end OMA.R_minc_gyires_permanent_ratio_inequality_R1_H2_R1_H2_R1
