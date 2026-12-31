import OMAStatements.S_mo_266235_c2
import Mathlib

namespace OMA.P_mo_266235_c2

open MeasureTheory OMA.S_mo_266235_c2

universe u v

section hilbert

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma expand (B : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (hs : ∀ y z, B y z = B z y) (hB : ∀ y, B y y = ‖y‖ ^ 2) (z w : Y) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + 2 * B z w + ‖w‖ ^ 2 := by
  rw [← hB, ← hB, ← hB]
  simp only [map_add, LinearMap.add_apply]
  rw [hs w z]; ring

lemma cs (B : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (hs : ∀ y z, B y z = B z y) (hB : ∀ y, B y y = ‖y‖ ^ 2) (z w : Y) :
    ‖B w z‖ ≤ ‖w‖ * ‖z‖ := by
  have h1 := expand B hs hB w z
  have h2 := expand B hs hB w (-z)
  have h3 := norm_add_le w z
  have h4 := norm_add_le w (-z)
  rw [map_neg, norm_neg] at h2
  rw [norm_neg] at h4
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

lemma identity [CompleteSpace Y] (hY : NormFromInner Y) {X : Type v} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) (f : X → Y) (hf : Integrable f μ)
    (h2 : MemLp (fun x => ‖f x‖) 2 μ) (y : Y) :
    ∫ x, ‖f x - y‖ ^ 2 ∂μ = ∫ x, ‖f x - mean μ f‖ ^ 2 ∂μ + μ.real Set.univ * ‖mean μ f - y‖ ^ 2 := by
  obtain ⟨B, hs, hB⟩ := hY
  set m := mean μ f with hm
  have hU : μ.real Set.univ ≠ 0 := by
    rw [Ne, measureReal_eq_zero_iff, Measure.measure_univ_eq_zero]; exact hμ
  have hL : MemLp f 2 μ := (memLp_norm_iff hf.aestronglyMeasurable).1 h2
  have hi : Integrable (fun x => ‖f x - m‖ ^ 2) μ := by
    have h := (hL.sub (memLp_const m)).integrable_norm_pow (by norm_num)
    simpa using h
  have hfm : Integrable (fun x => f x - m) μ := hf.sub (integrable_const m)
  let L : Y →L[ℝ] ℝ := (B (m - y)).mkContinuous ‖m - y‖ (fun z => cs B hs hB z (m - y))
  have hL0 : ∫ x, L (f x - m) ∂μ = 0 := by
    rw [L.integral_comp_comm hfm, integral_sub hf (integrable_const m), integral_const]
    have : μ.real Set.univ • m = ∫ x, f x ∂μ := by
      rw [hm, mean, smul_smul, mul_inv_cancel₀ hU, one_smul]
    rw [this, sub_self, map_zero]
  have hLi : Integrable (fun x => L (f x - m)) μ := L.integrable_comp hfm
  have e : ∀ x, ‖f x - y‖ ^ 2 = ‖f x - m‖ ^ 2 + 2 * L (f x - m) + ‖m - y‖ ^ 2 := fun x => by
    have h := expand B hs hB (f x - m) (m - y)
    rw [sub_add_sub_cancel, hs (f x - m)] at h
    exact h
  simp_rw [e]
  have hsum : Integrable (fun x => ‖f x - m‖ ^ 2 + 2 * L (f x - m)) μ := hi.add (hLi.const_mul 2)
  rw [integral_add hsum (integrable_const _), integral_add hi (hLi.const_mul 2),
    integral_const_mul, hL0, integral_const, smul_eq_mul]
  ring

lemma unique_min [CompleteSpace Y] (hY : NormFromInner Y) (X : Type v) [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (f : X → Y) (hμ : μ ≠ 0) (hf : Integrable f μ)
    (h2 : MemLp (fun x => ‖f x‖) 2 μ) (y : Y) (hy : y ≠ mean μ f) :
    ∫ x, ‖f x - mean μ f‖ ^ 2 ∂μ < ∫ x, ‖f x - y‖ ^ 2 ∂μ := by
  rw [identity hY μ hμ f hf h2 y]
  have hU : μ.real Set.univ ≠ 0 := by
    rw [Ne, measureReal_eq_zero_iff, Measure.measure_univ_eq_zero]; exact hμ
  have h1 : 0 < μ.real Set.univ := lt_of_le_of_ne measureReal_nonneg hU.symm
  have h3 : 0 < ‖mean μ f - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hy.symm)
  have : 0 < μ.real Set.univ * ‖mean μ f - y‖ ^ 2 := by positivity
  linarith

lemma min_of_inner [CompleteSpace Y] (hY : NormFromInner Y) : MeanIsMinimum.{u, v} Y := by
  intro X _ μ _ f hf h2 y
  by_cases hμ : μ = 0
  · subst hμ; simp
  · by_cases hy : y = mean μ f
    · rw [hy]
    · exact (unique_min hY X μ f hμ hf h2 y hy).le

end hilbert

section converse

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- the property for a finite family with sum zero -/
lemma finite_family (h : MeanIsMinimum.{u, v} Y) {ι : Type} [Fintype ι] (g : ι → Y) (hg : ∑ i, g i = 0)
    (y : Y) : ∑ i, ‖g i‖ ^ 2 ≤ ∑ i, ‖g i - y‖ ^ 2 := by
  letI : MeasurableSpace (ULift.{v} ι) := ⊤
  haveI : DiscreteMeasurableSpace (ULift.{v} ι) := ⟨fun _ => trivial⟩
  have hs : ∀ {E : Type u} [AddCommMonoid E] (F : ι → E), ∑ x : ULift.{v} ι, F x.down = ∑ i, F i :=
    fun F => Fintype.sum_equiv Equiv.ulift _ _ (fun _ => rfl)
  have hs' : ∀ (F : ι → ℝ), ∑ x : ULift.{v} ι, F x.down = ∑ i, F i :=
    fun F => Fintype.sum_equiv Equiv.ulift _ _ (fun _ => rfl)
  have key := h (ULift.{v} ι) Measure.count (fun x => g x.down) Integrable.of_finite
    MemLp.of_discrete y
  by_cases hc : CompleteSpace Y
  · have hm : mean (Measure.count : Measure (ULift.{v} ι)) (fun x => g x.down) = 0 := by
      rw [mean, integral_count, hs g, hg, smul_zero]
    rw [hm, integral_count, integral_count] at key
    simp only [sub_zero] at key
    rw [hs' (fun i => ‖g i‖ ^ 2), hs' (fun i => ‖g i - y‖ ^ 2)] at key
    exact key
  · have hm : mean (Measure.count : Measure (ULift.{v} ι)) (fun x => g x.down) = 0 := by
      rw [mean, integral_of_not_completeSpace hc, smul_zero]
    rw [hm, integral_count, integral_count] at key
    simp only [sub_zero] at key
    rw [hs' (fun i => ‖g i‖ ^ 2), hs' (fun i => ‖g i - y‖ ^ 2)] at key
    exact key

/-- `n` equally spaced points on the segment from `p` to `p + b` -/
lemma tele (p b : Y) (n : ℕ) (hn : 0 < n) :
    ∑ k : Fin n, ‖p + ((k : ℕ) / n : ℝ) • b - (-(1 / n : ℝ)) • b‖ ^ 2 -
      ∑ k : Fin n, ‖p + ((k : ℕ) / n : ℝ) • b‖ ^ 2 = ‖p + b‖ ^ 2 - ‖p‖ ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Fin.sum_univ_eq_sum_range (fun k => ‖p + ((k : ℕ) / n : ℝ) • b - (-(1 / n : ℝ)) • b‖ ^ 2) n,
    Fin.sum_univ_eq_sum_range (fun k => ‖p + ((k : ℕ) / n : ℝ) • b‖ ^ 2) n, ← Finset.sum_sub_distrib]
  have e : ∀ k ∈ Finset.range n, ‖p + ((k : ℕ) / n : ℝ) • b - (-(1 / n : ℝ)) • b‖ ^ 2 -
      ‖p + ((k : ℕ) / n : ℝ) • b‖ ^ 2 =
      (fun k : ℕ => ‖p + ((k : ℕ) / n : ℝ) • b‖ ^ 2) (k + 1) -
      (fun k : ℕ => ‖p + ((k : ℕ) / n : ℝ) • b‖ ^ 2) k := by
    intro k _
    have : p + ((k : ℕ) / n : ℝ) • b - (-(1 / n : ℝ)) • b = p + (((k + 1 : ℕ) : ℝ) / n) • b := by
      push_cast; module
    simp only [this]
  rw [Finset.sum_congr rfl e, Finset.sum_range_sub (fun k : ℕ => ‖p + ((k : ℕ) / n : ℝ) • b‖ ^ 2) n]
  simp [hn']

lemma sum_pts (p b : Y) (n : ℕ) (hn : 0 < n) :
    ∑ k : Fin n, (p + ((k : ℕ) / n : ℝ) • b) = (n : ℝ) • p + (((n : ℝ) - 1) / 2) • b := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Fin.sum_univ_eq_sum_range (fun k => p + ((k : ℕ) / n : ℝ) • b) n, Finset.sum_add_distrib,
    ← Finset.sum_smul, ← Finset.sum_div]
  have h : ∀ m : ℕ, ∑ k ∈ Finset.range m, (k : ℝ) = m * ((m : ℝ) - 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [h, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  congr 2
  field_simp

lemma approx_ineq (h : MeanIsMinimum.{u, v} Y) (a b : Y) (n : ℕ) (hn : 0 < n) :
    2 * ‖a‖ ^ 2 + (2 - 3 / n) * ‖b‖ ^ 2 ≤ ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set c : ℝ := -(3 * ((n : ℝ) - 1)) / (2 * n) with hc
  let P : Fin 3 → Y := ![a, -a, c • b]
  have h0 : ∑ i : Fin 3 × Fin n, (P i.1 + ((i.2 : ℕ) / n : ℝ) • b) = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [sum_pts _ b n hn]
    rw [Fin.sum_univ_three]
    simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have : (n : ℝ) * c = -(3 * ((n : ℝ) - 1)) / 2 := by rw [hc]; field_simp
    rw [smul_smul, this]
    module
  have h1 := finite_family h _ h0 ((-(1 / n : ℝ)) • b)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_three] at h1
  have t0 := tele a b n hn
  have t1 := tele (-a) b n hn
  have t2 := tele (c • b) b n hn
  simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
  have e1 : ‖-a + b‖ = ‖a - b‖ := by rw [← norm_neg]; congr 1; abel
  have e2 : ‖c • b + b‖ ^ 2 - ‖c • b‖ ^ 2 = (-2 + 3 / n) * ‖b‖ ^ 2 := by
    have : c • b + b = (c + 1) • b := by module
    rw [this, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have : -2 + 3 / (n : ℝ) = 2 * c + 1 := by rw [hc]; field_simp; ring
    rw [this]; ring
  rw [e1, norm_neg] at t1
  rw [e2] at t2
  linarith

lemma ineq (h : MeanIsMinimum.{u, v} Y) (a b : Y) :
    2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 ≤ ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 := by
  have h1 : Filter.Tendsto (fun n : ℕ => 2 * ‖a‖ ^ 2 + (2 - 3 / (n : ℝ)) * ‖b‖ ^ 2) Filter.atTop
      (nhds (2 * ‖a‖ ^ 2 + (2 - 0) * ‖b‖ ^ 2)) :=
    ((tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat 3)).mul_const _).const_add _
  rw [sub_zero] at h1
  exact le_of_tendsto h1 (Filter.eventually_atTop.2 ⟨1, fun n hn => approx_ineq h a b n hn⟩)

lemma parallelogram (h : MeanIsMinimum.{u, v} Y) (a b : Y) :
    ‖a + b‖ * ‖a + b‖ + ‖a - b‖ * ‖a - b‖ = 2 * (‖a‖ * ‖a‖ + ‖b‖ * ‖b‖) := by
  have h1 := ineq h a b
  have h2 := ineq h (a + b) (a - b)
  have e1 : a + b + (a - b) = (2 : ℝ) • a := by module
  have e2 : a + b - (a - b) = (2 : ℝ) • b := by module
  rw [e1, e2, norm_smul, norm_smul, Real.norm_ofNat] at h2
  nlinarith

lemma inner_of_min (h : MeanIsMinimum.{u, v} Y) : NormFromInner Y := by
  letI : InnerProductSpace ℝ Y := InnerProductSpace.ofNorm (𝕜 := ℝ) (parallelogram h)
  refine ⟨LinearMap.mk₂ ℝ (fun x y : Y => inner ℝ x y) (fun x y z => inner_add_left x y z)
    (fun c x y => real_inner_smul_left x y c) (fun x y z => inner_add_right x y z)
    (fun c x y => real_inner_smul_right x y c), fun y z => real_inner_comm z y, fun y => ?_⟩
  exact real_inner_self_eq_norm_sq y

end converse

lemma max_norm : ¬ MeanIsMinimum.{0, v} (ℝ × ℝ) := by
  intro h
  have := parallelogram h ((1, 0) : ℝ × ℝ) (0, 1)
  norm_num [Prod.norm_def] at this

end OMA.P_mo_266235_c2

open OMA.P_mo_266235_c2

theorem OMA.solution : type_of% @OMA.S_mo_266235_c2.main :=
  ⟨fun _ _ _ _ => ⟨⟨inner_of_min, min_of_inner⟩, unique_min⟩, max_norm⟩
