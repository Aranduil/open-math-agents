import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R3
import Mathlib.Analysis.Fourier.AddCircleMulti

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R3.H1.R2 of step LonelyRunnerConjecture.lonely_runner_conjecture.R3.H1
-- Credit: @Pampasgras
-- Adapted from the odd-runner companion R3.H2.R1 by @Pampasgras, PR #404863.

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R3_H1_R2

/-!
For every number of runners we use strong induction on the number of distinct
positive integer speeds. A second direction annihilating the short relations
gives a positive integral projection with a collision. A discrete sine kernel
transfers its better clearance back to the original orbit. Independently a
finite interval cover bounds every upper tail of the speed list. A binomial
estimate solves the resulting recurrence. Only the last line specializes the
unrestricted reduction to the even case.
-/

/- The absolute-speed normalization and Kronecker transfer below are adapted
from the upstream R2 reduction by @paynebrowning. We use the integer
induction from two moving speeds onward, so only the singleton base case
is needed here. -/
section
open scoped ComplexConjugate
open Set Submodule MeasureTheory UnitAddTorus

private lemma unitAddCircle_dist_eq (a b : ℝ) :
    dist (a : UnitAddCircle) (b : UnitAddCircle) = dist ((a - b : ℝ) : UnitAddCircle) 0 := by
  rw [dist_eq_norm, dist_zero_right, ← QuotientAddGroup.mk_sub]

private lemma unitAddCircle_dist_mul_sub (t a b : ℝ) :
    dist (t * a : UnitAddCircle) (t * b : UnitAddCircle) =
      dist ((t * (b - a) : ℝ) : UnitAddCircle) 0 := by
  rw [dist_comm, unitAddCircle_dist_eq]
  congr 2
  ring

private lemma unitAddCircle_dist_neg (x : ℝ) :
    dist ((-x : ℝ) : UnitAddCircle) 0 = dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, dist_zero_right, QuotientAddGroup.mk_neg, norm_neg]

private lemma unitAddCircle_dist_abs (t x : ℝ) :
    dist ((t * |x| : ℝ) : UnitAddCircle) 0 = dist ((t * x : ℝ) : UnitAddCircle) 0 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, mul_neg, unitAddCircle_dist_neg]

private lemma unitAddCircle_dist_ge_of_Icc (x δ : ℝ) (k : ℤ)
    (h1 : (k : ℝ) + δ ≤ x) (h2 : x ≤ (k : ℝ) + 1 - δ) :
    dist (x : UnitAddCircle) 0 ≥ δ := by
  rw [ge_iff_le, dist_zero_right, UnitAddCircle.norm_eq]
  set m : ℤ := round x
  rcases le_or_gt m k with hmk | hkm
  · have hmk' : (m : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hmk
    have hle : δ ≤ x - (m : ℝ) := by linarith
    exact hle.trans (le_abs_self _)
  · have hkm1 : k + 1 ≤ m := Int.add_one_le_iff.mpr hkm
    have hkm' : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm1
    have hle : δ ≤ -(x - (m : ℝ)) := by linarith
    exact hle.trans (neg_le_abs _)

private lemma unitAddCircle_dist_ge_of_Icc_zero (x δ : ℝ)
    (h1 : δ ≤ x) (h2 : x ≤ 1 - δ) :
    dist (x : UnitAddCircle) 0 ≥ δ := by
  refine unitAddCircle_dist_ge_of_Icc x δ 0 ?_ ?_
  · simp [h1]
  · simp [h2]

private lemma lrc_pos_one (v : Fin 1 → ℝ) (hv : ∀ i : Fin 1, 0 < v i) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 1, dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ 1 / ((1 + 1 : ℕ) : ℝ) := by
  have hv0 : 0 < v 0 := hv 0
  refine ⟨1 / (2 * v 0), by positivity, fun i => ?_⟩
  have hi : i = 0 := Subsingleton.elim i 0
  rw [hi]
  have hmul : 1 / (2 * v 0) * v 0 = (1 : ℝ) / 2 := by field_simp [ne_of_gt hv0]
  rw [hmul]
  have hcast : (1 : ℝ) / ((1 + 1 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [hcast]
  exact unitAddCircle_dist_ge_of_Icc_zero (1 / 2) (1 / 2) (by norm_num) (by norm_num)

private lemma lrc_reduction_to_pos_strictMono
    (h_pos : ∀ (k : ℕ), 2 ≤ k → ∀ (v : Fin k → ℝ),
      (∀ i : Fin k, 0 < v i) → StrictMono v →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin k, dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) :
    ∀ (n : ℕ) (speed : Fin n ↪ ℝ) (r : Fin n),
      ∃ t : ℝ, t ≥ 0 ∧ ∀ r2 : Fin n, r2 ≠ r →
        dist (t * speed r : UnitAddCircle) (t * speed r2) ≥ 1 / (n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro speed r
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Fin.elim0 r
    rcases eq_or_ne n 1 with rfl | hn1
    · refine ⟨0, le_rfl, fun r2 hr2 => absurd (Subsingleton.elim r2 r) hr2⟩
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
    let U : Finset (Fin (k + 1)) := Finset.univ.erase r
    have hU_card : U.card = k := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]; omega
    let S : Finset ℝ := U.image (fun i => |speed i - speed r|)
    have hS_pos : ∀ x ∈ S, 0 < x := by
      intro x hx
      obtain ⟨i, hiU, rfl⟩ := Finset.mem_image.mp hx
      exact abs_pos.mpr (sub_ne_zero.mpr (speed.injective.ne (Finset.ne_of_mem_erase hiU)))
    have hS_le : S.card ≤ U.card := Finset.card_image_le
    rcases lt_or_eq_of_le hS_le with hlt_card | heq_card
    · have h0_not_mem : (0 : ℝ) ∉ S := fun h0 => (lt_irrefl (0 : ℝ)) (hS_pos 0 h0)
      let S0 : Finset ℝ := insert 0 S
      let m : ℕ := S0.card
      have hm_eq : m = S.card + 1 := Finset.card_insert_of_notMem h0_not_mem
      have hm_lt : m < k + 1 := by omega
      let emb : Fin m ↪ ℝ := (S0.orderEmbOfFin rfl).toEmbedding
      have h_range : Set.range emb = (S0 : Set ℝ) := Finset.range_orderEmbOfFin S0 rfl
      have h0_mem : (0 : ℝ) ∈ (S0 : Set ℝ) := Finset.mem_coe.mpr (Finset.mem_insert_self 0 S)
      obtain ⟨r0, hr0⟩ : ∃ r0 : Fin m, emb r0 = 0 := by rwa [← h_range] at h0_mem
      obtain ⟨t, ht0, ht_lonely⟩ := ih m hm_lt emb r0
      refine ⟨t, ht0, fun r2 hr2 => ?_⟩
      have hr2_U : r2 ∈ U := Finset.mem_erase.mpr ⟨hr2, Finset.mem_univ r2⟩
      have hx_S : |speed r2 - speed r| ∈ S := Finset.mem_image.mpr ⟨r2, hr2_U, rfl⟩
      have hx_pos : 0 < |speed r2 - speed r| := hS_pos _ hx_S
      have hx_S0 : |speed r2 - speed r| ∈ (S0 : Set ℝ) :=
        Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx_S)
      obtain ⟨j, hj⟩ : ∃ j : Fin m, emb j = |speed r2 - speed r| := by rwa [← h_range] at hx_S0
      have hj_ne : j ≠ r0 := fun h_eq => by rw [h_eq, hr0] at hj; linarith
      have h_step := ht_lonely j hj_ne
      rw [hr0, mul_zero, hj] at h_step
      have h_zero_coe : ((0 : ℝ) : UnitAddCircle) = 0 := QuotientAddGroup.mk_zero _
      rw [h_zero_coe, dist_comm] at h_step
      rw [unitAddCircle_dist_mul_sub, ← unitAddCircle_dist_abs]
      have h_mn : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (m : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm_lt.le)
      exact le_trans h_mn h_step
    · have hk_eq : S.card = k := heq_card.trans hU_card
      let emb := S.orderEmbOfFin hk_eq
      let v : Fin k → ℝ := fun i => emb i
      have hv_pos : ∀ i : Fin k, 0 < v i :=
        fun i => hS_pos (v i) (Finset.orderEmbOfFin_mem S hk_eq i)
      have hv_mono : StrictMono v := emb.strictMono
      have h_v_lonely : ∃ t : ℝ, t ≥ 0 ∧
          ∀ i : Fin k, dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
        rcases eq_or_ne k 1 with rfl | hk_ne1
        · exact lrc_pos_one v hv_pos
        · exact h_pos k (by omega) v hv_pos hv_mono
      obtain ⟨t, ht0, ht_v⟩ := h_v_lonely
      refine ⟨t, ht0, fun r2 hr2 => ?_⟩
      have hr2_U : r2 ∈ U := Finset.mem_erase.mpr ⟨hr2, Finset.mem_univ r2⟩
      have hx_S : |speed r2 - speed r| ∈ (S : Set ℝ) :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r2, hr2_U, rfl⟩)
      have h_range : Set.range v = (S : Set ℝ) := Finset.range_orderEmbOfFin S hk_eq
      obtain ⟨i, hi⟩ : ∃ i : Fin k, v i = |speed r2 - speed r| := by rwa [← h_range] at hx_S
      rw [unitAddCircle_dist_mul_sub, ← unitAddCircle_dist_abs, ← hi]
      exact ht_v i

private lemma exists_finset_of_mem_span_mFourier {d : ℕ}
    {P : C(UnitAddTorus (Fin d), ℂ)}
    (hP : P ∈ span ℂ (range (mFourier (d := Fin d)))) :
    ∃ (F : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      0 ∈ F ∧ ∀ x : UnitAddTorus (Fin d), P x = ∑ n ∈ F, c n * mFourier n x := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨n₀, rfl⟩
    refine ⟨insert 0 {n₀}, fun n => if n = n₀ then 1 else 0, Finset.mem_insert_self 0 {n₀}, fun x => ?_⟩
    rcases eq_or_ne n₀ 0 with rfl | hn0
    · simp
    · rw [Finset.sum_insert (Finset.notMem_singleton.mpr hn0.symm), Finset.sum_singleton]
      simp [hn0.symm]
  · refine ⟨{0}, fun _ => 0, Finset.mem_singleton_self 0, fun x => ?_⟩
    simp
  · rintro P₁ P₂ _ _ ⟨F₁, c₁, h0₁, h₁⟩ ⟨F₂, c₂, _, h₂⟩
    refine ⟨F₁ ∪ F₂, fun n => (if n ∈ F₁ then c₁ n else 0) + (if n ∈ F₂ then c₂ n else 0),
      Finset.mem_union_left F₂ h0₁, fun x => ?_⟩
    change P₁ x + P₂ x = _
    rw [h₁ x, h₂ x]
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · have heq1 : (∑ n ∈ F₁, c₁ n * mFourier n x) =
          ∑ n ∈ F₁, (if n ∈ F₁ then c₁ n else 0) * mFourier n x :=
        Finset.sum_congr rfl fun n hn => by simp [hn]
      rw [heq1]
      exact Finset.sum_subset (Finset.subset_union_left : F₁ ⊆ F₁ ∪ F₂) fun n _ hn1 => by simp [hn1]
    · have heq2 : (∑ n ∈ F₂, c₂ n * mFourier n x) =
          ∑ n ∈ F₂, (if n ∈ F₂ then c₂ n else 0) * mFourier n x :=
        Finset.sum_congr rfl fun n hn => by simp [hn]
      rw [heq2]
      exact Finset.sum_subset (Finset.subset_union_right : F₂ ⊆ F₁ ∪ F₂) fun n _ hn2 => by simp [hn2]
  · rintro a P₁ _ ⟨F₁, c₁, h0₁, h₁⟩
    refine ⟨F₁, fun n => a * c₁ n, h0₁, fun x => ?_⟩
    change a * P₁ x = _
    rw [h₁ x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring

private lemma exists_mFourier_approx {d : ℕ} (fC : C(UnitAddTorus (Fin d), ℂ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P : C(UnitAddTorus (Fin d), ℂ)) (F : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      0 ∈ F ∧ ‖P - fC‖ < δ ∧
      ∀ x : UnitAddTorus (Fin d), P x = ∑ n ∈ F, c n * mFourier n x := by
  have h_top : (span ℂ (range (mFourier (d := Fin d)))).topologicalClosure = ⊤ :=
    UnitAddTorus.span_mFourier_closure_eq_top
  have hfC_mem : fC ∈ (span ℂ (range (mFourier (d := Fin d)))).topologicalClosure := by
    rw [h_top]; trivial
  have hfC_cl : (fC : C(UnitAddTorus (Fin d), ℂ)) ∈
      closure ((span ℂ (range (mFourier (d := Fin d)))) : Set C(UnitAddTorus (Fin d), ℂ)) := by
    rwa [← Submodule.topologicalClosure_coe]
  rw [Metric.mem_closure_iff] at hfC_cl
  obtain ⟨P, hP_mem, hP_dist⟩ := hfC_cl δ hδ
  have hP_norm : ‖P - fC‖ < δ := by rwa [dist_comm, dist_eq_norm] at hP_dist
  obtain ⟨F, c, h0F, hP_eval⟩ := exists_finset_of_mem_span_mFourier hP_mem
  exact ⟨P, F, c, h0F, hP_norm, hP_eval⟩

private lemma mFourier_eval_add {d : ℕ} (n : Fin d → ℤ) (x y : UnitAddTorus (Fin d)) :
    mFourier n (x + y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, zsmul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private lemma mFourier_eval_nsmul {d : ℕ} (n : Fin d → ℤ) (m : ℕ) (x : UnitAddTorus (Fin d)) :
    mFourier n (m • x) = (mFourier n x) ^ m := by
  induction m with
  | zero => simp [mFourier]
  | succ m ih => rw [succ_nsmul, mFourier_eval_add, ih, pow_succ]

private lemma mFourier_ray_ne_one {d : ℕ} (e : Fin d → ℝ) (n : Fin d → ℤ)
    (tau : ℝ) (hpos : 0 < |tau * ∑ j : Fin d, (n j : ℝ) * e j|)
    (hlt : |tau * ∑ j : Fin d, (n j : ℝ) * e j| < 1 / 2) :
    mFourier n (fun j : Fin d => ((tau * e j : ℝ) : UnitAddCircle)) ≠ 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  set u : ℝ := tau * ∑ j : Fin d, (n j : ℝ) * e j
  have hsum : (∑ j : Fin d, 2 * ↑Real.pi * Complex.I * ↑(n j) * ↑(tau * e j)) =
      ↑u * (2 * ↑Real.pi * Complex.I) := by
    simp only [u, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_intCast]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨m, hm⟩ := heq
  have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hu_eq : (u : ℂ) = (m : ℂ) := mul_right_cancel₀ hpi hm
  have hu_real : u = (m : ℝ) := by exact_mod_cast hu_eq
  rw [hu_real] at hpos hlt
  rcases eq_or_ne m 0 with rfl | hm0
  · simp at hpos
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    linarith

private lemma integral_mFourier_eq_zero {d : ℕ} {n : Fin d → ℤ} (hn : n ≠ 0) :
    (∫ x : UnitAddTorus (Fin d), mFourier n x) = 0 := by
  have hj : ∃ j : Fin d, n j ≠ 0 := by
    by_contra h
    exact hn (funext fun j => Decidable.byContradiction fun hnj => h ⟨j, hnj⟩)
  obtain ⟨j₀, hj₀⟩ := hj
  let a : UnitAddCircle := ↑((1 : ℝ) / 2 / (n j₀ : ℝ))
  let δ : UnitAddTorus (Fin d) := Function.update 0 j₀ a
  have hshift : ∀ x : UnitAddTorus (Fin d), mFourier n (x + δ) = -mFourier n x := by
    intro x
    simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j₀),
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ j₀)]
    have hrest : ∏ i ∈ Finset.univ.erase j₀, fourier (n i) (x i + δ i) =
        ∏ i ∈ Finset.univ.erase j₀, fourier (n i) (x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [δ, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hmain : fourier (n j₀) (x j₀ + δ j₀) = -fourier (n j₀) (x j₀) := by
      simp only [δ, Function.update_self, a]
      exact fourier_add_half_inv_index hj₀ zero_lt_one (x j₀)
    rw [hrest, hmain, mul_neg]
  have hint : (∫ x : UnitAddTorus (Fin d), mFourier n (x + δ)) =
      ∫ x : UnitAddTorus (Fin d), mFourier n x :=
    integral_add_right_eq_self (fun x => mFourier n x) δ
  simp_rw [hshift, integral_neg] at hint
  have h2 : (2 : ℂ) * (∫ x : UnitAddTorus (Fin d), mFourier n x) = 0 := by linear_combination -hint
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma kronecker_pos {d : ℕ} (e : Fin d → ℝ) (he : LinearIndependent ℚ e)
    (θ : Fin d → UnitAddCircle) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ j : Fin d, dist ((t * e j : ℝ) : UnitAddCircle) (θ j) < ε := by
  by_contra h_no
  have h_far : ∀ t : ℝ, 0 ≤ t →
      ε ≤ dist (fun j : Fin d => ((t * e j : ℝ) : UnitAddCircle)) θ := by
    intro t ht
    by_contra hlt
    have hlt' := lt_of_not_ge hlt
    rw [dist_pi_lt_iff hε] at hlt'
    exact h_no ⟨t, ht, hlt'⟩
  let f_real : UnitAddTorus (Fin d) → ℝ := fun x => max 0 (ε - dist x θ)
  have hf_cont : Continuous f_real :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hf_int : Integrable f_real volume :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f_real)
  have hf_nonneg : 0 ≤ f_real := fun _ => le_max_left 0 _
  have hf_theta : f_real θ ≠ 0 := by
    simp only [f_real, dist_self, sub_zero, max_eq_right hε.le]; exact ne_of_gt hε
  let I : ℝ := ∫ x : UnitAddTorus (Fin d), f_real x
  have hI : 0 < I :=
    integral_pos_of_integrable_nonneg_nonzero hf_cont hf_int hf_nonneg hf_theta
  let V : ℝ := (volume : Measure (UnitAddTorus (Fin d))).real univ
  have hV_pos : 0 < V := by
    dsimp [V, Measure.real]
    exact ENNReal.toReal_pos
      (IsOpen.measure_ne_zero volume isOpen_univ ⟨0, trivial⟩) (measure_ne_top volume univ)
  let δ : ℝ := I / (3 * V)
  have hδ_pos : 0 < δ := div_pos hI (by positivity)
  let fC : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨fun x => (f_real x : ℂ), Complex.continuous_ofReal.comp hf_cont⟩
  obtain ⟨P, F, c, h0F, hP_norm, hP_eval⟩ := exists_mFourier_approx fC hδ_pos
  let S : Finset (Fin d → ℤ) := F.erase 0
  have hint_P : (∫ x : UnitAddTorus (Fin d), P x) = (V : ℂ) * c 0 := by
    have h_eq_fn : (fun x : UnitAddTorus (Fin d) => P x) =
        fun x => ∑ n ∈ F, c n * mFourier n x := funext hP_eval
    rw [h_eq_fn]
    rw [integral_finsetSum F (fun n _ => ((mFourier n).continuous.const_mul (c n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    rw [← Finset.add_sum_erase F _ h0F]
    have h0 : (∫ x : UnitAddTorus (Fin d), c 0 * mFourier 0 x) = (V : ℂ) * c 0 := by
      have hm0 : (fun x : UnitAddTorus (Fin d) => c 0 * mFourier 0 x) = fun _ => c 0 := by
        ext x; simp [mFourier_zero]
      rw [hm0, integral_const]; simp [V, Complex.real_smul]
    have hS : ∑ n ∈ S, (∫ x : UnitAddTorus (Fin d), c n * mFourier n x) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [integral_const_mul, integral_mFourier_eq_zero (Finset.ne_of_mem_erase hn), mul_zero]
    rw [h0, hS, add_zero]
  have hint_fC : (∫ x : UnitAddTorus (Fin d), fC x) = (I : ℂ) := integral_ofReal
  have hc0_diff : ‖(V : ℂ) * c 0 - (I : ℂ)‖ ≤ V * ‖P - fC‖ := by
    rw [← hint_P, ← hint_fC, ← integral_sub
      (P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fC.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    calc ‖∫ x : UnitAddTorus (Fin d), (P x - fC x)‖
        ≤ ∫ x : UnitAddTorus (Fin d), ‖P x - fC x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : UnitAddTorus (Fin d), ‖P - fC‖ := by
          refine integral_mono
            (((P - fC).continuous.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const _) (fun x => ContinuousMap.norm_coe_le_norm (P - fC) x)
      _ = V * ‖P - fC‖ := by rw [integral_const, smul_eq_mul]
  have hc0_gt : 2 * δ < ‖c 0‖ := by
    have hI_norm : ‖(I : ℂ)‖ = I := Complex.norm_of_nonneg hI.le
    have hVc_norm : ‖(V : ℂ) * c 0‖ = V * ‖c 0‖ := by
      rw [norm_mul, Complex.norm_of_nonneg hV_pos.le]
    have htri : ‖(I : ℂ)‖ - ‖(V : ℂ) * c 0‖ ≤ ‖(V : ℂ) * c 0 - (I : ℂ)‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le (I : ℂ) ((V : ℂ) * c 0)
    have hVP : V * ‖P - fC‖ < I / 3 := by
      have := mul_lt_mul_of_pos_left hP_norm hV_pos
      have hVδ : V * δ = I / 3 := by dsimp [δ]; field_simp [ne_of_gt hV_pos]
      linarith
    have hVc_gt : 2 * I / 3 < V * ‖c 0‖ := by linarith
    have h2δ : 2 * δ = (2 * I / 3) / V := by dsimp [δ]; ring
    rw [h2δ, div_lt_iff₀ hV_pos]; linarith
  let ω : (Fin d → ℤ) → ℝ := fun n => ∑ j : Fin d, (n j : ℝ) * e j
  have hω_pos : ∀ n ∈ S, 0 < |ω n| := by
    intro n hn
    have hn_ne : n ≠ 0 := Finset.ne_of_mem_erase hn
    rw [abs_pos]; intro h0
    have hlin : ∑ j : Fin d, (n j : ℚ) • e j = 0 := by simpa [ω, Rat.smul_def] using h0
    have hall := Fintype.linearIndependent_iff.mp he (fun j => (n j : ℚ)) hlin
    apply hn_ne; ext j; exact_mod_cast hall j
  let Mω : ℝ := (∑ n ∈ S, |ω n|) + 1
  have hMω_pos : 0 < Mω :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one
  let tau : ℝ := 1 / (2 * Mω)
  have htau_pos : 0 < tau := by positivity
  let γ₁ : UnitAddTorus (Fin d) := fun j => ((tau * e j : ℝ) : UnitAddCircle)
  let z : (Fin d → ℤ) → ℂ := fun n => mFourier n γ₁
  have hz_ne : ∀ n ∈ S, z n ≠ 1 := by
    intro n hn
    apply mFourier_ray_ne_one e n tau
    · rw [abs_mul, abs_of_pos htau_pos]; exact mul_pos htau_pos (hω_pos n hn)
    · rw [abs_mul, abs_of_pos htau_pos]
      have hle : |ω n| ≤ ∑ m ∈ S, |ω m| :=
        Finset.single_le_sum (f := fun m : Fin d → ℤ => |ω m|) (fun _ _ => abs_nonneg _) hn
      have hltM : |ω n| < Mω := by dsimp [Mω]; linarith
      dsimp [tau]; rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
  have hz_norm : ∀ n : Fin d → ℤ, ‖z n‖ = 1 := by
    intro n
    simp only [z, mFourier, ContinuousMap.coe_mk, fourier_apply, norm_prod, Circle.norm_coe,
      Finset.prod_const_one]
  let B : ℝ := ∑ n ∈ S, ‖c n‖ * (2 / ‖z n - 1‖)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (B / δ)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hBN : B / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]
    have hlt' := (div_lt_iff₀ hδ_pos).mp hN₀
    have hN_ge : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ N₀
    nlinarith
  let A : ℂ := ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.range N, P (m • γ₁)
  have hγ_eq : ∀ m : ℕ, (m • γ₁ : UnitAddTorus (Fin d)) =
      fun j => ((((m : ℝ) * tau) * e j : ℝ) : UnitAddCircle) := by
    intro m; ext j
    simp only [Pi.smul_apply, γ₁, mul_assoc, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  have hA_lt : ‖A‖ < δ := by
    dsimp [A]
    rw [norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
    calc (1 / (N : ℝ)) * ‖∑ m ∈ Finset.range N, P (m • γ₁)‖
        ≤ (1 / (N : ℝ)) * ∑ m ∈ Finset.range N, ‖P (m • γ₁)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (N : ℝ)) * ∑ _ ∈ Finset.range N, ‖P - fC‖ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by positivity)
          have hf0 : fC (m • γ₁) = 0 := by
            simp only [fC, ContinuousMap.coe_mk, Complex.ofReal_eq_zero, f_real, max_eq_left_iff,
              sub_nonpos, hγ_eq m]
            exact h_far ((m : ℝ) * tau) (by positivity)
          have hsub : P (m • γ₁) = (P - fC) (m • γ₁) := by simp [hf0]
          rw [hsub]; exact ContinuousMap.norm_coe_le_norm (P - fC) (m • γ₁)
      _ = ‖P - fC‖ := by simp [Finset.sum_const, Finset.card_range, ne_of_gt hN_pos]
      _ < δ := hP_norm
  have hA_decomp : A - c 0 = ((1 / (N : ℝ) : ℝ) : ℂ) *
      ∑ n ∈ S, c n * ∑ m ∈ Finset.range N, (z n) ^ m := by
    dsimp [A]
    have hsum1 : (∑ m ∈ Finset.range N, P (m • γ₁)) =
        (N : ℂ) * c 0 + ∑ n ∈ S, c n * ∑ m ∈ Finset.range N, (z n) ^ m := by
      simp_rw [hP_eval]; rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ h0F]
      congr 1
      · simp [mFourier_zero, Finset.sum_const, Finset.card_range]
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun m _ => mFourier_eval_nsmul n m γ₁
    rw [hsum1, mul_add]
    have hN_inv : ((1 / (N : ℝ) : ℝ) : ℂ) * (N : ℂ) = 1 := by
      exact_mod_cast one_div_mul_cancel (ne_of_gt hN_pos)
    linear_combination c 0 * hN_inv
  have hA_tail : ‖A - c 0‖ ≤ B / (N : ℝ) := by
    rw [hA_decomp, norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ)),
      one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    calc ‖∑ n ∈ S, c n * ∑ m ∈ Finset.range N, (z n) ^ m‖
        ≤ ∑ n ∈ S, ‖c n * ∑ m ∈ Finset.range N, (z n) ^ m‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ S, ‖c n‖ * (2 / ‖z n - 1‖) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [geom_sum_eq (hz_ne n hn), norm_div]
          refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
          calc ‖(z n) ^ N - 1‖ ≤ ‖(z n) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_pow, hz_norm n, one_pow, norm_one]; norm_num
  have hA_ge : ‖c 0‖ - ‖A‖ ≤ ‖A - c 0‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le (c 0) A
  linarith

private lemma exists_rat_li_span : ∀ (m : ℕ) (u : Fin m → ℝ),
    ∃ (d : ℕ) (b : Fin d → ℝ) (q : Fin m → Fin d → ℚ),
      LinearIndependent ℚ b ∧ ∀ i : Fin m, u i = ∑ j : Fin d, (q i j : ℝ) * b j
  | 0, u =>
    ⟨0, Fin.elim0, fun i => Fin.elim0 i, linearIndependent_empty_type, fun i => Fin.elim0 i⟩
  | m + 1, u => by
    obtain ⟨d, b, q, hb_li, hq⟩ := exists_rat_li_span m (Fin.init u)
    by_cases h_mem : ∃ r : Fin d → ℚ, u (Fin.last m) = ∑ j : Fin d, (r j : ℝ) * b j
    · obtain ⟨r, hr⟩ := h_mem
      refine ⟨d, b, Fin.snoc q r, hb_li, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun i₀ => ?_) i
      · simpa [Fin.snoc_last] using hr
      · simpa [Fin.snoc_castSucc, Fin.init] using hq i₀
    · let b' : Fin (d + 1) → ℝ := Fin.snoc b (u (Fin.last m))
      have hb'_li : LinearIndependent ℚ b' := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fin.sum_univ_castSucc] at hg
        simp only [b', Fin.snoc_castSucc, Fin.snoc_last] at hg
        have hlast : g (Fin.last d) = 0 := by
          by_contra hne
          apply h_mem
          refine ⟨fun j => -g j.castSucc / g (Fin.last d), ?_⟩
          have hne_r : (g (Fin.last d) : ℝ) ≠ 0 := by exact_mod_cast hne
          have hsum_r : (∑ j : Fin d, (g j.castSucc : ℝ) * b j) +
              (g (Fin.last d) : ℝ) * u (Fin.last m) = 0 := by simpa [Rat.smul_def] using hg
          have hu_eq : u (Fin.last m) = -(∑ j : Fin d, (g j.castSucc : ℝ) * b j) / (g (Fin.last d) : ℝ) := by
            field_simp [hne_r]; linarith
          rw [hu_eq, neg_div, Finset.sum_div]
          simp only [← Finset.sum_neg_distrib, Rat.cast_div, Rat.cast_neg]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hg_init : ∑ j : Fin d, g j.castSucc • b j = 0 := by
          rw [hlast, zero_smul, add_zero] at hg; exact hg
        have hinit := Fintype.linearIndependent_iff.mp hb_li (fun j => g j.castSucc) hg_init
        intro j; refine Fin.lastCases hlast hinit j
      let q' : Fin (m + 1) → Fin (d + 1) → ℚ :=
        Fin.snoc (fun i₀ => Fin.snoc (q i₀) 0) (Fin.snoc (fun _ => 0) 1)
      refine ⟨d + 1, b', q', hb'_li, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun i₀ => ?_) i
      · rw [Fin.sum_univ_castSucc]; simp [q', b', Fin.snoc_last, Fin.snoc_castSucc]
      · rw [Fin.sum_univ_castSucc]; simpa [q', b', Fin.snoc_last, Fin.snoc_castSucc, Fin.init] using hq i₀

private lemma exists_int_coords_over_rat_li {k : ℕ} (v : Fin k → ℝ) :
    ∃ (d : ℕ) (e : Fin d → ℝ) (c : Fin k → Fin d → ℤ),
      LinearIndependent ℚ e ∧ ∀ i : Fin k, v i = ∑ j : Fin d, (c i j : ℝ) * e j := by
  obtain ⟨d, b, q, hb_li, hq⟩ := exists_rat_li_span k v
  let D : ℕ := ∏ i : Fin k, ∏ j : Fin d, (q i j).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (q i j).pos
  have hD_ne_q : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
  have hD_ne_r : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
  let e : Fin d → ℝ := fun j => b j / (D : ℝ)
  have he_li : LinearIndependent ℚ e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ j : Fin d, (g j / (D : ℚ)) • b j = 0 := by
      rw [← hg]; refine Finset.sum_congr rfl fun j _ => ?_
      simp only [e, Rat.smul_def, Rat.cast_div, Rat.cast_natCast]; ring
    have hall := Fintype.linearIndependent_iff.mp hb_li (fun j => g j / (D : ℚ)) hg'
    intro j; exact (div_eq_zero_iff.mp (hall j)).resolve_right hD_ne_q
  let q_div : Fin k → Fin d → ℕ := fun i j => D / (q i j).den
  let c : Fin k → Fin d → ℤ := fun i j => (q i j).num * (q_div i j : ℤ)
  have hc_eq : ∀ (i : Fin k) (j : Fin d), (c i j : ℚ) = (D : ℚ) * q i j := by
    intro i j
    have hdvd1 : (q i j).den ∣ ∏ j' : Fin d, (q i j').den :=
      Finset.dvd_prod_of_mem (fun j' : Fin d => (q i j').den) (Finset.mem_univ j)
    have hdvd2 : (∏ j' : Fin d, (q i j').den) ∣ D :=
      Finset.dvd_prod_of_mem (fun i' : Fin k => ∏ j' : Fin d, (q i' j').den) (Finset.mem_univ i)
    have hdvd : (q i j).den ∣ D := dvd_trans hdvd1 hdvd2
    have hmul : (q_div i j : ℚ) * ((q i j).den : ℚ) = (D : ℚ) := by
      dsimp [q_div]; exact_mod_cast Nat.div_mul_cancel hdvd
    have hden_ne : ((q i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (q i j).pos)
    apply mul_right_cancel₀ hden_ne
    have hnum : q i j * ((q i j).den : ℚ) = ((q i j).num : ℚ) := Rat.mul_den_eq_num (q i j)
    calc (c i j : ℚ) * ((q i j).den : ℚ)
        = ((q i j).num : ℚ) * ((q_div i j : ℚ) * ((q i j).den : ℚ)) := by
          dsimp only [c]; rw [Int.cast_mul, Int.cast_natCast, mul_assoc]
      _ = ((q i j).num : ℚ) * (D : ℚ) := by rw [hmul]
      _ = (D : ℚ) * (q i j * ((q i j).den : ℚ)) := by rw [hnum, mul_comm]
      _ = ((D : ℚ) * q i j) * ((q i j).den : ℚ) := by ring
  refine ⟨d, e, c, he_li, fun i => ?_⟩
  rw [hq i]; refine Finset.sum_congr rfl fun j _ => ?_
  have hcj_r : (c i j : ℝ) = (D : ℝ) * (q i j : ℝ) := by exact_mod_cast hc_eq i j
  rw [hcj_r]; dsimp [e]; field_simp [hD_ne_r]

private lemma dist_zsmul_unitAddCircle_le (n : ℤ) (x y : UnitAddCircle) :
    dist (n • x) (n • y) ≤ |(n : ℝ)| * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← zsmul_sub]
  have hnat : ∀ (m : ℕ) (z : UnitAddCircle), ‖m • z‖ ≤ (m : ℝ) * ‖z‖ := fun _ _ => norm_nsmul_le
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    simpa [abs_of_nonneg hm0] using hnat m (x - y)
  · have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [neg_zsmul, norm_neg, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg hm0]
    exact hnat m (x - y)

private lemma dist_sum_zsmul_le {d : ℕ} (c : Fin d → ℤ) (x y : Fin d → UnitAddCircle) :
    dist (∑ j : Fin d, c j • x j) (∑ j : Fin d, c j • y j) ≤
      ∑ j : Fin d, |(c j : ℝ)| * dist (x j) (y j) := by
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  calc ‖∑ j : Fin d, (c j • x j - c j • y j)‖
      ≤ ∑ j : Fin d, ‖c j • x j - c j • y j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin d, |(c j : ℝ)| * dist (x j) (y j) :=
        Finset.sum_le_sum fun j _ => dist_eq_norm (c j • x j) (c j • y j) ▸
          dist_zsmul_unitAddCircle_le (c j) (x j) (y j)

private lemma mk_sum_int_mul {d : ℕ} (c : Fin d → ℤ) (x : Fin d → ℝ) :
    ((∑ j : Fin d, (c j : ℝ) * x j : ℝ) : UnitAddCircle) =
      ∑ j : Fin d, c j • ((x j : ℝ) : UnitAddCircle) := by
  rw [QuotientAddGroup.mk_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]

private lemma clear_pos_rat_denoms {m : ℕ} (r : Fin m → ℚ) (hr_pos : ∀ i : Fin m, 0 < r i) :
    ∃ (M : ℕ) (a : Fin m → ℕ), 0 < M ∧ (∀ i : Fin m, 0 < a i) ∧
      ∀ i : Fin m, (a i : ℚ) = (M : ℚ) * r i := by
  let M : ℕ := ∏ i : Fin m, (r i).den
  have hM_pos : 0 < M := Finset.prod_pos fun i _ => (r i).pos
  let m_div : Fin m → ℕ := fun i => M / (r i).den
  let z : Fin m → ℤ := fun i => (r i).num * (m_div i : ℤ)
  have hz_eq : ∀ i : Fin m, (z i : ℚ) = (M : ℚ) * r i := by
    intro i
    have hdvd : (r i).den ∣ M :=
      Finset.dvd_prod_of_mem (fun i' : Fin m => (r i').den) (Finset.mem_univ i)
    have hmul : (m_div i : ℚ) * ((r i).den : ℚ) = (M : ℚ) := by
      dsimp [m_div]; exact_mod_cast Nat.div_mul_cancel hdvd
    have hden_ne : ((r i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (r i).pos)
    apply mul_right_cancel₀ hden_ne
    have hnum : r i * ((r i).den : ℚ) = ((r i).num : ℚ) := Rat.mul_den_eq_num (r i)
    calc (z i : ℚ) * ((r i).den : ℚ)
        = ((r i).num : ℚ) * ((m_div i : ℚ) * ((r i).den : ℚ)) := by
          dsimp only [z]; rw [Int.cast_mul, Int.cast_natCast, mul_assoc]
      _ = ((r i).num : ℚ) * (M : ℚ) := by rw [hmul]
      _ = (M : ℚ) * (r i * ((r i).den : ℚ)) := by rw [hnum, mul_comm]
      _ = ((M : ℚ) * r i) * ((r i).den : ℚ) := by ring
  have hz_pos : ∀ i : Fin m, 0 < z i := by
    intro i
    exact Int.cast_pos.mp (hz_eq i ▸ mul_pos (Nat.cast_pos.mpr hM_pos) (hr_pos i))
  refine ⟨M, fun i => (z i).toNat, hM_pos, fun i => Int.pos_iff_toNat_pos.mp (hz_pos i), fun i => ?_⟩
  have htonat : ((z i).toNat : ℤ) = z i := Int.toNat_of_nonneg (hz_pos i).le
  calc (((z i).toNat : ℕ) : ℚ) = ((z i : ℤ) : ℚ) := by exact_mod_cast htonat
    _ = (M : ℚ) * r i := hz_eq i

private theorem real_to_nat_lrc (k : ℕ) (hk : 2 ≤ k) (v : Fin k → ℝ)
    (hv_pos : ∀ i : Fin k, 0 < v i) (hv_mono : StrictMono v)
    (h_int : ∀ (m : ℕ), 1 ≤ m → m ≤ k → ∀ (w : Fin m → ℕ),
      (∀ i : Fin m, 0 < w i) → StrictMono w →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ)) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  let i₀ : Fin k := ⟨0, by omega⟩
  have hv0 : 0 < v i₀ := hv_pos i₀
  by_cases h_prop : ∀ i : Fin k, ∃ r : ℚ, v i = (r : ℝ) * v i₀
  · choose r hr using h_prop
    have hr_pos : ∀ i : Fin k, 0 < r i := fun i =>
      Rat.cast_pos.mp (pos_of_mul_pos_left (hr i ▸ hv_pos i) hv0.le)
    obtain ⟨M, w, hM_pos, hw_pos, hw_eq⟩ := clear_pos_rat_denoms r hr_pos
    have hw_real : ∀ i : Fin k, (w i : ℝ) * v i₀ = (M : ℝ) * v i := by
      intro i
      have hw_r : (w i : ℝ) = (M : ℝ) * (r i : ℝ) := by exact_mod_cast hw_eq i
      rw [hw_r, hr i, mul_assoc]
    have hw_mono : StrictMono w := by
      intro i j hij
      have hlt_v : (M : ℝ) * v i < (M : ℝ) * v j :=
        mul_lt_mul_of_pos_left (hv_mono hij) (Nat.cast_pos.mpr hM_pos)
      rw [← hw_real i, ← hw_real j] at hlt_v
      exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right hlt_v hv0.le)
    obtain ⟨t', ht'0, ht'⟩ := h_int k (by omega) le_rfl w hw_pos hw_mono
    refine ⟨t' * (M : ℝ) / v i₀, by positivity, fun i => ?_⟩
    have hmul : t' * (M : ℝ) / v i₀ * v i = t' * (w i : ℝ) := by
      have h1 : (M : ℝ) * v i = (w i : ℝ) * v i₀ := (hw_real i).symm
      calc t' * (M : ℝ) / v i₀ * v i = t' * ((M : ℝ) * v i) / v i₀ := by ring
        _ = t' * ((w i : ℝ) * v i₀) / v i₀ := by rw [h1]
        _ = t' * (w i : ℝ) := by field_simp [ne_of_gt hv0]
    rw [hmul]; exact ht' i
  · obtain ⟨d, e, c, he_li, hve⟩ := exists_int_coords_over_rat_li v
    let Csum : ℝ := (∑ i : Fin k, ∑ j : Fin d, |(c i j : ℝ)|) + 1
    have hCsum_pos : 0 < Csum := add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * Csum / v i₀)
    let N : ℕ := N₀ + 1
    have hN_pos_r : (0 : ℝ) < (N : ℝ) := by positivity
    let r : Fin d → ℚ := fun j => (⌊(N : ℝ) * e j⌋ : ℚ) / (N : ℚ)
    have hr_approx : ∀ j : Fin d, |(r j : ℝ) - e j| ≤ 1 / (N : ℝ) := by
      intro j
      have hfl1 : (⌊(N : ℝ) * e j⌋ : ℝ) ≤ (N : ℝ) * e j := Int.floor_le _
      have hfl2 : (N : ℝ) * e j < (⌊(N : ℝ) * e j⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hr_cast : (r j : ℝ) = (⌊(N : ℝ) * e j⌋ : ℝ) / (N : ℝ) := by dsimp [r]; push_cast; rfl
      have heq : (r j : ℝ) - e j = ((⌊(N : ℝ) * e j⌋ : ℝ) - (N : ℝ) * e j) / (N : ℝ) := by
        rw [hr_cast]; field_simp [ne_of_gt hN_pos_r]
      rw [heq, abs_div, abs_of_pos hN_pos_r]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hN_pos_r.le
    let rStar : Fin k → ℚ := fun i => ∑ j : Fin d, (c i j : ℚ) * r j
    have hrStar_pos : ∀ i : Fin k, 0 < rStar i := by
      intro i
      have hvi_ge : v i₀ ≤ v i := by
        rcases eq_or_lt_of_le (Nat.zero_le i.val) with h0 | hpos
        · exact (Fin.ext h0.symm : i = i₀) ▸ le_rfl
        · exact (hv_mono (by rw [Fin.lt_def]; exact hpos)).le
      have hdiff : |(rStar i : ℝ) - v i| ≤ Csum / (N : ℝ) := by
        have hcast : (rStar i : ℝ) - v i = ∑ j : Fin d, (c i j : ℝ) * ((r j : ℝ) - e j) := by
          rw [hve i]; dsimp [rStar]; push_cast; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hcast]
        calc |∑ j : Fin d, (c i j : ℝ) * ((r j : ℝ) - e j)|
            ≤ ∑ j : Fin d, |(c i j : ℝ) * ((r j : ℝ) - e j)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin d, |(c i j : ℝ)| * |(r j : ℝ) - e j| :=
              Finset.sum_congr rfl fun j _ => abs_mul _ _
          _ ≤ ∑ j : Fin d, |(c i j : ℝ)| * (1 / (N : ℝ)) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hr_approx j) (abs_nonneg _)
          _ = (∑ j : Fin d, |(c i j : ℝ)|) / (N : ℝ) := by rw [← Finset.sum_mul, mul_one_div]
          _ ≤ Csum / (N : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hN_pos_r.le
              have hle_i := Finset.single_le_sum (f := fun i' : Fin k => ∑ j : Fin d, |(c i' j : ℝ)|)
                (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
              dsimp [Csum]; linarith
      have hCN : Csum / (N : ℝ) < v i₀ / 2 := by
        rw [div_lt_div_iff₀ hN_pos_r zero_lt_two]
        have h1 := (div_lt_iff₀ hv0).mp hN₀
        have h2 : (N₀ : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self N₀
        nlinarith
      have hpos_r : (0 : ℝ) < (rStar i : ℝ) := by
        have := (abs_le.mp hdiff).1
        linarith
      exact Rat.cast_pos.mp hpos_r
    have hex_col : ∃ (j₀ : Fin d) (i : Fin k),
        (c i j₀ : ℚ) / rStar i ≠ (c i₀ j₀ : ℚ) / rStar i₀ := by
      by_contra h_all; apply h_prop; intro i
      refine ⟨rStar i / rStar i₀, ?_⟩
      have hr0_ne : (rStar i₀ : ℝ) ≠ 0 := ne_of_gt (Rat.cast_pos.mpr (hrStar_pos i₀))
      have h_col_eq : ∀ j : Fin d, (c i j : ℝ) * (rStar i₀ : ℝ) = (c i₀ j : ℝ) * (rStar i : ℝ) := by
        intro j
        have h_eq_q : (c i j : ℚ) / rStar i = (c i₀ j : ℚ) / rStar i₀ :=
          Decidable.byContradiction fun hne => h_all ⟨j, i, hne⟩
        have h_mul_q := (div_eq_div_iff (ne_of_gt (hrStar_pos i)) (ne_of_gt (hrStar_pos i₀))).mp h_eq_q
        exact_mod_cast h_mul_q
      have hsum_eq : v i * (rStar i₀ : ℝ) = (rStar i : ℝ) * v i₀ := by
        rw [hve i, hve i₀, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        calc ((c i j : ℝ) * e j) * (rStar i₀ : ℝ)
            = ((c i j : ℝ) * (rStar i₀ : ℝ)) * e j := by ring
          _ = ((c i₀ j : ℝ) * (rStar i : ℝ)) * e j := by rw [h_col_eq j]
          _ = (rStar i : ℝ) * ((c i₀ j : ℝ) * e j) := by ring
      push_cast; field_simp [hr0_ne]; linarith
    obtain ⟨j₀, i_neq, hi_neq⟩ := hex_col
    let f : Fin k → ℚ := fun i => (c i j₀ : ℚ) / rStar i
    let Sf : Finset ℚ := Finset.univ.image f
    have hSf_ne : Sf.Nonempty := ⟨f i₀, Finset.mem_image_of_mem f (Finset.mem_univ i₀)⟩
    let q1 : ℚ := Sf.min' hSf_ne
    obtain ⟨i₁, _, hi₁_eq⟩ := Finset.mem_image.mp (Finset.min'_mem Sf hSf_ne)
    have hex_gt : ∃ x ∈ Sf, q1 < x := by
      have hf0_mem : f i₀ ∈ Sf := Finset.mem_image_of_mem f (Finset.mem_univ i₀)
      have hfi_mem : f i_neq ∈ Sf := Finset.mem_image_of_mem f (Finset.mem_univ i_neq)
      rcases lt_or_eq_of_le (Finset.min'_le Sf (f i₀) hf0_mem) with hlt0 | heq0
      · exact ⟨f i₀, hf0_mem, hlt0⟩
      · refine ⟨f i_neq, hfi_mem, lt_of_le_of_ne (Finset.min'_le Sf (f i_neq) hfi_mem) ?_⟩
        exact fun heqi => hi_neq (heqi.symm.trans heq0)
    let Sf_gt : Finset ℚ := Sf.filter (fun x => q1 < x)
    have hSf_gt_ne : Sf_gt.Nonempty := by
      obtain ⟨x, hx, hlt⟩ := hex_gt; exact ⟨x, Finset.mem_filter.mpr ⟨hx, hlt⟩⟩
    let q2 : ℚ := Sf_gt.min' hSf_gt_ne
    obtain ⟨hq2_Sf, hq1_lt_q2⟩ := Finset.mem_filter.mp (Finset.min'_mem Sf_gt hSf_gt_ne)
    obtain ⟨i₂, _, hi₂_eq⟩ := Finset.mem_image.mp hq2_Sf
    have hi₁_ne_i₂ : i₁ ≠ i₂ := fun heq => by
      rw [heq, hi₂_eq] at hi₁_eq
      linarith [hq1_lt_q2, hi₁_eq]
    have hf_gap : ∀ i : Fin k, f i ≤ f i₁ ∨ f i₂ ≤ f i := by
      intro i; rw [hi₁_eq, hi₂_eq]
      rcases le_or_gt (f i) q1 with hle | hgt
      · exact Or.inl hle
      · exact Or.inr (Finset.min'_le Sf_gt (f i)
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ i), hgt⟩))
    let η : Fin d → ℚ := fun j =>
      (if j = j₀ then rStar i₁ + rStar i₂ else 0) - ((c i₁ j₀ : ℚ) + (c i₂ j₀ : ℚ)) * r j
    let wStar : Fin k → ℚ := fun i => ∑ j : Fin d, (c i j : ℚ) * η j
    have hwStar_formula : ∀ i : Fin k,
        wStar i = (rStar i₁ + rStar i₂) * (c i j₀ : ℚ) -
          ((c i₁ j₀ : ℚ) + (c i₂ j₀ : ℚ)) * rStar i := by
      intro i; dsimp [wStar, η, rStar]; simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      · simp [mul_comm]
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have hwStar_collide : |wStar i₁| = |wStar i₂| := by
      have hsum0 : wStar i₁ + wStar i₂ = 0 := by rw [hwStar_formula i₁, hwStar_formula i₂]; ring
      rw [eq_neg_of_add_eq_zero_left hsum0, abs_neg]
    have hwStar_abs_pos : ∀ i : Fin k, 0 < |wStar i| := by
      intro i; rw [abs_pos]; intro hw0; rw [hwStar_formula i] at hw0
      have hr1 := hrStar_pos i₁; have hr2 := hrStar_pos i₂; have hri := hrStar_pos i
      have hf12 : f i₁ < f i₂ := by rwa [hi₁_eq, hi₂_eq]
      have hlt12 : (c i₁ j₀ : ℚ) * rStar i₂ < (c i₂ j₀ : ℚ) * rStar i₁ := by
        dsimp [f] at hf12; rwa [div_lt_div_iff₀ hr1 hr2] at hf12
      rcases hf_gap i with hle1 | hge2
      · dsimp [f] at hle1; have := (div_le_div_iff₀ hri hr1).mp hle1; nlinarith
      · dsimp [f] at hge2; have := (div_le_div_iff₀ hr2 hri).mp hge2; nlinarith
    obtain ⟨Mw, a, _, ha_pos, ha_eq⟩ := clear_pos_rat_denoms (fun i => |wStar i|) hwStar_abs_pos
    have ha_collide : a i₁ = a i₂ :=
      Nat.cast_injective (by rw [ha_eq i₁, ha_eq i₂, hwStar_collide] : (a i₁ : ℚ) = (a i₂ : ℚ))
    let Aset : Finset ℕ := Finset.univ.image a
    have hA_sub : Aset ⊆ (Finset.univ.erase i₂).image a := by
      intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rcases eq_or_ne i i₂ with rfl | hne
      · rw [← ha_collide]
        exact Finset.mem_image.mpr ⟨i₁, Finset.mem_erase.mpr ⟨hi₁_ne_i₂, Finset.mem_univ i₁⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩, rfl⟩
    let m : ℕ := Aset.card
    have hm_pos : 1 ≤ m :=
      Finset.card_pos.mpr ⟨a i₀, Finset.mem_image_of_mem a (Finset.mem_univ i₀)⟩
    have hm_lt : m < k := by
      have h1 := Finset.card_le_card hA_sub
      have h2 := Finset.card_image_le (s := Finset.univ.erase i₂) (f := a)
      have h3 : (Finset.univ.erase i₂).card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₂), Finset.card_fin]
      omega
    let emb := Aset.orderEmbOfFin rfl
    let w_int : Fin m → ℕ := fun l => emb l
    have hw_int_pos : ∀ l : Fin m, 0 < w_int l := by
      intro l
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem Aset rfl l)
      dsimp [w_int, emb]
      rw [← hi]
      exact ha_pos i
    obtain ⟨t₀, ht₀_nonneg, ht₀_lonely⟩ := h_int m hm_pos hm_lt.le w_int hw_int_pos emb.strictMono
    have ha_lonely : ∀ i : Fin k,
        dist ((t₀ * (Mw : ℝ) * (wStar i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (k : ℝ) := by
      intro i
      have hmem : a i ∈ (Aset : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem a (Finset.mem_univ i))
      have hrange : Set.range w_int = (Aset : Set ℕ) := Finset.range_orderEmbOfFin Aset rfl
      obtain ⟨l, hl⟩ : ∃ l : Fin m, w_int l = a i := by rwa [← hrange] at hmem
      have hstep := ht₀_lonely l; rw [hl] at hstep
      have ha_r : (a i : ℝ) = (Mw : ℝ) * |(wStar i : ℝ)| := by exact_mod_cast ha_eq i
      have hdist_eq : dist ((t₀ * (Mw : ℝ) * (wStar i : ℝ) : ℝ) : UnitAddCircle) 0 =
          dist ((t₀ * (a i : ℝ) : ℝ) : UnitAddCircle) 0 := by
        rw [ha_r, ← mul_assoc, unitAddCircle_dist_abs]
      rw [hdist_eq]
      have hmk_le : m + 1 ≤ k := by omega
      exact le_trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hmk_le)) hstep
    let θ : Fin d → UnitAddCircle := fun j => ((t₀ * (Mw : ℝ) * (η j : ℝ) : ℝ) : UnitAddCircle)
    have hθ_sum : ∀ i : Fin k,
        ∑ j : Fin d, c i j • θ j = ((t₀ * (Mw : ℝ) * (wStar i : ℝ) : ℝ) : UnitAddCircle) := by
      intro i; dsimp [θ]; rw [← mk_sum_int_mul]; congr 1
      dsimp [wStar]; push_cast; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    let gap : ℝ := 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)
    have hgap_pos : 0 < gap := sub_pos.mpr
      (one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.lt_succ_self k))
    let ε : ℝ := gap / (2 * Csum)
    have hε_pos : 0 < ε := div_pos hgap_pos (by positivity)
    obtain ⟨t, ht_nonneg, ht_approx⟩ := kronecker_pos e he_li θ hε_pos
    refine ⟨t, ht_nonneg, fun i => ?_⟩
    have htv_sum : ((t * v i : ℝ) : UnitAddCircle) =
        ∑ j : Fin d, c i j • ((t * e j : ℝ) : UnitAddCircle) := by
      rw [← mk_sum_int_mul, hve i, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have hclose : dist ((t * v i : ℝ) : UnitAddCircle)
        ((t₀ * (Mw : ℝ) * (wStar i : ℝ) : ℝ) : UnitAddCircle) ≤ gap / 2 := by
      rw [htv_sum, ← hθ_sum i]
      calc dist (∑ j : Fin d, c i j • ((t * e j : ℝ) : UnitAddCircle)) (∑ j : Fin d, c i j • θ j)
          ≤ ∑ j : Fin d, |(c i j : ℝ)| * dist ((t * e j : ℝ) : UnitAddCircle) (θ j) :=
            dist_sum_zsmul_le (c i) _ θ
        _ ≤ ∑ j : Fin d, |(c i j : ℝ)| * ε :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ht_approx j).le (abs_nonneg _)
        _ = (∑ j : Fin d, |(c i j : ℝ)|) * ε := (Finset.sum_mul _ _ _).symm
        _ ≤ Csum * ε := by
            refine mul_le_mul_of_nonneg_right ?_ hε_pos.le
            have hle_i := Finset.single_le_sum (f := fun i' : Fin k => ∑ j : Fin d, |(c i' j : ℝ)|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
            dsimp [Csum]; linarith
        _ = gap / 2 := by dsimp [ε]; field_simp [ne_of_gt hCsum_pos]
    have hbase := ha_lonely i
    have htri : dist ((t₀ * (Mw : ℝ) * (wStar i : ℝ) : ℝ) : UnitAddCircle) 0 ≤
        dist ((t * v i : ℝ) : UnitAddCircle)
          ((t₀ * (Mw : ℝ) * (wStar i : ℝ) : ℝ) : UnitAddCircle) +
        dist ((t * v i : ℝ) : UnitAddCircle) 0 := by
      rw [dist_comm ((t * v i : ℝ) : UnitAddCircle)]; exact dist_triangle _ _ _
    dsimp [gap] at hclose hgap_pos
    linarith

end

open Finset Real
open scoped BigOperators

/-- The small dimensions, up to thirteen runners counting the stationary one. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 12 → ∀ v : Fin m → ℕ, (∀ i, 0 < v i) → StrictMono v →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i, 1 / ((m:ℝ)+1) ≤ dist ((t * v i : ℝ) : UnitAddCircle) 0

/-- Larger integer instances. The unrestricted induction hypothesis for all
shorter positive increasing lists is a hypothesis. So are the consequences of
a first failure: relations up to the smaller of both cutoffs force rank one,
the open plateau with the averaged and strict-speed bounds for every residue
split, rigidity at the Dirichlet cutoff and the fastest-prefix spread. -/
def H2 : Prop :=
  ∀ m : ℕ, 13 ≤ m → ∀ v : Fin m → ℕ, (∀ i, 0 < v i) → StrictMono v →
    (∀ n : ℕ, n < m → 1 ≤ n → ∀ w : Fin n → ℕ, (∀ i, 0 < w i) → StrictMono w →
      ∃ t : ℝ, 0 ≤ t ∧ ∀ i, 1/((n:ℝ)+1) ≤ dist ((t*w i : ℝ) : UnitAddCircle) 0) →
    ((∀ t : ℝ, ∃ i, dist ((t*v i : ℝ) : UnitAddCircle) 0 < 1/((m:ℝ)+1)) →
      (∀ b B D : ℕ, B = b*(m*(m+1)-1) → m*(B+1) < 4 ^ b →
        D = ⌊π*√m/(2*sin (π*(1/((m:ℝ)*(m+1)))))⌋₊ →
        ∀ q : Fin m → ℤ, (∀ a : Fin m → ℤ, (∀ i, |a i| ≤ ((min D B : ℕ) : ℤ)) →
          ∑ i, a i*v i = 0 → ∑ i, a i*q i = 0) →
        ∀ i j, q i*v j = q j*v i) ∧
      (∀ a : ℝ, a = 1/((m:ℝ)+1) → ∀ q : ℕ, 0 < q → ∀ S : Finset (Fin m),
        1 ≤ Sᶜ.card → Sᶜ.card < m → ∀ V T : ℝ, 0 < V → 0 < T →
        a+T*V ≤ 1/((Sᶜ.card:ℝ)+1) →
        (∀ i ∉ S, q ∣ v i) → (∀ i ∉ S, (v i:ℝ) ≤ V) →
        ∀ h : Fin m → ℕ, (∀ i, h i = q/Nat.gcd q (v i)) →
        (∃ t₀ R : ℝ, T < R ∧ ∀ t ∈ Set.Icc (t₀-R) (t₀+R), ∀ r : Fin q, ∃ i ∈ S,
          dist (((t+(r.val:ℝ)/q)*v i : ℝ) : UnitAddCircle) 0 < a) ∧
        (1 ≤ ∑ i ∈ S, let L := 2*a*h i
                       let u := Int.fract L
                       let w := Int.fract ((h i:ℝ)*v i*(2*T))
                       min ((⌈L⌉:ℝ)/h i) (2*a+(min u w-u*w)/(2*T*(h i:ℝ)^2*v i))) ∧
        ((∀ i ∈ S, 2*a*h i ≤ 1) → (∑ i ∈ S, (1:ℝ)/h i ≤ 1) →
          ∀ i ∈ S, T*v i < a))) →
    ∀ B : ℕ, B = ⌊π*√m/(2*sin (π*(1/((m:ℝ)*(m+1)))))⌋₊ →
    2*(B:ℝ) < ((m:ℝ)+1)^2*√((m:ℝ)+1) →
    (∀ q : Fin m → ℤ, (∀ a : Fin m → ℤ, (∀ i, |a i| ≤ (B:ℤ)) →
        ∑ i, a i*v i = 0 → ∑ i, a i*q i = 0) →
      ∀ i j, q i*v j = q j*v i) →
    ∀ f : ℕ → Fin m, (∀ i, (f i).val = m-1-i) →
    (∀ k : ℕ, 1 ≤ k → 2*k < m+1 →
      (k:ℝ)*(m+1-2*k:ℝ)*(1/(v (f k):ℝ)) ≤
      ((m:ℝ)+1)*(m+1-k:ℝ)*∑ j ∈ range k, 1/(v (f j):ℝ)) →
    (v (f 0):ℝ) ≤ 2*((m:ℝ)+1)*(1+√2)^(√2*((m:ℝ)+1))*v (f (m/2)) →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i, 1/((m:ℝ)+1) ≤ dist ((t*v i : ℝ) : UnitAddCircle) 0

section

private lemma dist_move (s t u : ℝ) :
    dist ((s*u : ℝ) : UnitAddCircle) ((t*u : ℝ) : UnitAddCircle) ≤ |s-t| * |u| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, ← sub_mul, ← abs_mul]
  rcases le_total (|(s-t)*u|) (|(1:ℝ)|/2) with h|h
  · exact ((AddCircle.norm_coe_eq_abs_iff (p := 1) one_ne_zero).mpr h).le
  exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans h

private lemma uniform_failure {m : ℕ} (v : Fin m → ℕ) (a : ℝ)
    (bad : ∀ t : ℝ, ∃ i, dist ((t*v i:ℝ):UnitAddCircle) 0 < a) (x y : ℝ) (hxy : x ≤ y) :
    ∃ b : ℝ, 0 < b ∧ b < a ∧ ∀ t ∈ Set.Icc x y, ∃ i,
      dist ((t*v i:ℝ):UnitAddCircle) 0 < b := by
  let U (b : Set.Ioo 0 a) := {t : ℝ | ∃ i, dist ((t*v i:ℝ):UnitAddCircle) 0 < b.val}
  have ho : ∀ b, IsOpen (U b) := by
    intro b
    unfold U
    rw [Set.ofPred_exists]
    exact isOpen_iUnion fun i => isOpen_lt (by fun_prop) continuous_const
  have hc : Set.Icc x y ⊆ ⋃ b, U b := by
    intro t _
    obtain ⟨i,hi⟩ := bad t
    obtain ⟨b,hb,hb'⟩ := exists_between hi
    exact Set.mem_iUnion.mpr ⟨⟨b,lt_of_le_of_lt dist_nonneg hb,hb'⟩,i,hb⟩
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_finite_subcover U ho hc
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp (hs (Set.left_mem_Icc.mpr hxy))
  obtain ⟨hc',_⟩ := Set.mem_iUnion.mp hc
  let w := s.max' ⟨c,hc'⟩
  refine ⟨w.val,w.property.1,w.property.2,?_⟩
  intro t ht
  obtain ⟨d,hd⟩ := Set.mem_iUnion.mp (hs ht)
  obtain ⟨hd',i,hi⟩ := Set.mem_iUnion.mp hd
  exact ⟨i,lt_of_lt_of_le hi (show d.val ≤ w.val from le_max' s d hd')⟩

private lemma open_plateau {m q : ℕ} (hq : 0 < q) (v : Fin m → ℕ)
    (S : Finset (Fin m)) (a t₀ V T : ℝ) (hV : 0 < V) (hT : 0 < T)
    (bad : ∀ t : ℝ, ∃ i, dist ((t*v i:ℝ):UnitAddCircle) 0 < a)
    (hdiv : ∀ i ∉ S, q ∣ v i)
    (hs : ∀ i ∉ S, (v i:ℝ) ≤ V ∧ a+T*V ≤ dist ((t₀*v i:ℝ):UnitAddCircle) 0) :
    ∃ R b : ℝ, T < R ∧ 0 < b ∧ b < a ∧
      ∀ t ∈ Set.Icc (t₀-R) (t₀+R), ∀ r : Fin q, ∃ i ∈ S,
        dist (((t+(r.val:ℝ)/q)*v i : ℝ) : UnitAddCircle) 0 < b := by
  obtain ⟨b,hb,hba,H⟩ := uniform_failure v a bad (t₀-T-1) (t₀+T+2) (by linarith)
  let ε := min 1 ((a-b)/V)
  have he : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) hV)
  have he' : ε*V ≤ a-b := (le_div_iff₀ hV).mp (min_le_right _ _)
  have he₁ : ε ≤ 1 := min_le_left _ _
  refine ⟨T+ε,b,by linarith,hb,hba,?_⟩
  intro t ht r
  have hqr : (r.val:ℝ)/q ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast r.isLt.le)
  obtain ⟨i,hi⟩ := H (t+(r.val:ℝ)/q) ⟨by linarith [ht.1,show 0 ≤ (r.val:ℝ)/q by positivity],
    by linarith [ht.2]⟩
  refine ⟨i,?_,hi⟩
  by_contra hn
  have hd : dist ((((t+(r.val:ℝ)/q)*v i:ℝ)):UnitAddCircle) 0 =
      dist (((t*v i:ℝ)):UnitAddCircle) 0 := by
    obtain ⟨k,hk⟩ := hdiv i hn
    rw [hk,Nat.cast_mul,add_mul,show (r.val:ℝ)/q*((q:ℝ)*k) = (↑(r.val*k):ℝ) by
      push_cast; field_simp,dist_zero_right,dist_zero_right,UnitAddCircle.norm_eq,
      UnitAddCircle.norm_eq,round_add_natCast]
    push_cast
    ring_nf
  rw [hd] at hi
  have ht' : |t₀-t| ≤ T+ε := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hm := dist_move t₀ t (v i)
  rw [abs_of_nonneg (by positivity : 0 ≤ (v i:ℝ))] at hm
  have hmul := mul_le_mul ht' (hs i hn).1 (by positivity) (by positivity)
  have htri := dist_triangle (((t₀*v i:ℝ)):UnitAddCircle) (((t*v i:ℝ)):UnitAddCircle) 0
  linarith [(hs i hn).2]

private lemma ramp_control (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (P : ℝ → ℝ)
    (hP : ∀ t, P t = u * ⌊t⌋ + min u (t - ⌊t⌋)) :
    Monotone P ∧ (∀ x y, x ≤ y → P y - P x ≤ y - x) ∧
    ∀ x y, x ≤ y → P y - P x ≤ u * ⌊y-x⌋ + min u (Int.fract (y-x)) := by
  have H (x y : ℝ) (h : x ≤ y) : P x ≤ P y ∧ P y - P x ≤ y - x := by
    rw [hP,hP]
    rcases (Int.floor_mono h).eq_or_lt with he|hl
    · rw [he]
      cases min_choice u (x - ⌊y⌋) <;> cases min_choice u (y - ⌊y⌋) <;>
        constructor <;> linarith [min_le_left u (x-⌊y⌋), min_le_right u (x-⌊y⌋), min_le_left u (y-⌊y⌋), min_le_right u (y-⌊y⌋)]
    have hj : (⌊x⌋:ℝ)+1 ≤ ⌊y⌋ := by exact_mod_cast (show ⌊x⌋+1 ≤ ⌊y⌋ by omega)
    have hx : u - (1 - (x-⌊x⌋)) ≤ min u (x-⌊x⌋) := le_min
      (by linarith [Int.lt_floor_add_one x]) (by linarith)
    have hy : 0 ≤ min u (y-⌊y⌋) := le_min hu (sub_nonneg.mpr (Int.floor_le y))
    constructor
    · nlinarith [min_le_left u (x-⌊x⌋)]
    · nlinarith [min_le_right u (y-⌊y⌋), mul_nonneg (sub_nonneg.mpr hu')
        (sub_nonneg.mpr hj)]
  have he (x : ℝ) (n : ℤ) : P (x+n) = P x + u*n := by
    rw [hP,hP,Int.floor_add_intCast,Int.cast_add,add_sub_add_right_eq_sub]
    ring
  refine ⟨fun x y h => (H x y h).1, fun x y h => (H x y h).2, ?_⟩
  intro x y h
  let z := x + (⌊y-x⌋:ℝ)
  have hz : z ≤ y := by unfold z; linarith [Int.floor_le (y-x)]
  have hz' : y ≤ z+(↑(1:ℤ):ℝ) := by unfold z; push_cast; linarith [Int.lt_floor_add_one (y-x)]
  have hb := (H y _ hz').1
  rw [he, Int.cast_one] at hb
  have hc := (H z y hz).2
  have hd : P z = P x + u * ⌊y-x⌋ := he x _
  rw [← sub_le_iff_le_add']
  apply le_min
  · linarith
  · unfold z at hc
    unfold Int.fract
    linarith

private lemma ramp_lower (L x y : ℝ) (hL : 0 ≤ L) (hxy : x ≤ y)
    (P : ℝ → ℝ) (hP : ∀ t, P t = Int.fract L * ⌊t⌋ + min (Int.fract L) (t - ⌊t⌋))
    (s : Finset ℤ) (hs : ∀ n ∈ s, (n:ℝ) < x ∧ y < n + L) :
    (s.card:ℝ) * (y-x) ≤ (⌊L⌋:ℝ) * (y-x) + (P y - P x) ∧ (s.card:ℝ) ≤ ⌈L⌉ := by
  have H := (ramp_control _ (Int.fract_nonneg L) (Int.fract_lt_one L).le P hP).1 hxy
  have h₀ : (0:ℤ) ≤ ⌊L⌋ := Int.floor_nonneg.mpr hL
  have lim : (s.card:ℤ) ≤ ⌊L⌋ ∨
      ((s.card:ℤ) ≤ ⌊L⌋+1 ∧ y < (⌊x⌋:ℝ)+Int.fract L) := by
    have hc : s ⊆ Icc (⌊y-L⌋+1) ⌊x⌋ := by
      intro n hn
      obtain ⟨hl,hu⟩ := hs n hn
      exact mem_Icc.mpr ⟨Int.add_one_le_of_lt (Int.floor_lt.mpr (by linarith)),
        Int.le_floor.mpr hl.le⟩
    have hc' := card_le_card hc
    rw [Int.card_Icc] at hc'
    by_cases h : (s.card:ℤ) ≤ ⌊L⌋
    · exact Or.inl h
    right
    have hz : y < (⌊x⌋:ℝ)+Int.fract L := by
      have hh : (⌊y-L⌋:ℝ)+1 ≤ (⌊x⌋:ℝ) - ⌊L⌋ := by
        exact_mod_cast (show ⌊y-L⌋+1 ≤ ⌊x⌋ - ⌊L⌋ by omega)
      unfold Int.fract
      linarith [Int.lt_floor_add_one (y-L)]
    refine ⟨?_,hz⟩
    have hh : ⌊x⌋ - ⌊L⌋ - 1 ≤ ⌊y-L⌋ := by
      rw [Int.le_floor]
      push_cast
      linarith [Int.floor_le x,Int.lt_floor_add_one L]
    omega
  rcases lim with h|⟨h,h'⟩
  · have hh : (s.card:ℝ) ≤ ⌊L⌋ := by exact_mod_cast h
    exact ⟨by nlinarith,hh.trans ((Int.floor_le L).trans (Int.le_ceil L))⟩
  have hh : (s.card:ℝ) ≤ (⌊L⌋:ℝ)+1 := by exact_mod_cast h
  have hy : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨by linarith [Int.floor_le x],
    by linarith [Int.fract_lt_one L]⟩
  constructor
  · rw [hP,hP,hy,min_eq_right (by linarith : y-(⌊x⌋:ℝ) ≤ Int.fract L),
      min_eq_right (by linarith : x-(⌊x⌋:ℝ) ≤ Int.fract L)]
    nlinarith
  · have hl : ⌊L⌋ < ⌈L⌉ := by
      have hfr : 0 < Int.fract L := by linarith [Int.floor_le x]
      unfold Int.fract at hfr
      exact_mod_cast (show (⌊L⌋:ℝ) < ⌈L⌉ by linarith [Int.le_ceil L])
    exact_mod_cast (show (s.card:ℤ) ≤ ⌈L⌉ by omega)

private lemma ord_fibers {q d h k : ℕ} (hd : q = h*d) (hh : 0 < h)
    (cop : Nat.Coprime h k) (z : Fin q → ℤ) (A : Finset (Fin q)) :
    A.card ≤ (A.image (fun r => z r * (h:ℤ) - r.val * k)).card * d := by
  let n (r : Fin q) := z r * (h:ℤ) - r.val * k
  have aux (r s : Fin q) (hrs : r.val ≤ s.val) (hn : n r = n s)
      (he : r.val / h = s.val / h) : r = s := by
    have H : (h:ℤ) ∣ (↑(s.val - r.val):ℤ) * k := by
      refine ⟨z s - z r, ?_⟩
      rw [Int.natCast_sub hrs]
      dsimp [n] at hn
      linarith
    have hdv := cop.dvd_of_dvd_mul_right
      (show h ∣ (s.val - r.val) * k by exact_mod_cast H)
    have h₁ := Nat.mod_add_div s.val h
    have h₂ := Nat.mod_add_div r.val h
    rw [he] at h₂
    have h₃ := Nat.mod_lt s.val hh
    by_contra heq
    have : r.val ≠ s.val := fun e => heq (Fin.ext e)
    have := Nat.le_of_dvd (show 0 < s.val - r.val by omega) hdv
    omega
  have hc : A.card ≤ ((A.image n) ×ˢ range d).card := by
    apply card_le_card_of_injOn (fun r => (n r, r.val / h))
    · intro r hr
      have h' : r.val < h*d := hd ▸ r.isLt
      exact mem_product.mpr ⟨mem_image_of_mem n hr,
        mem_range.mpr ((Nat.div_lt_iff_lt_mul hh).mpr (by rwa [mul_comm]))⟩
    intro r _ s _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    rcases le_total r.val s.val with hl|hl
    · exact aux r s hl h₁ h₂
    exact (aux s r hl h₁.symm h₂.symm).symm
  rw [card_product,card_range] at hc
  exact hc

private lemma ord_scale {q : ℕ} (hq : 0 < q) (v : ℕ)
    (h : ℕ) (eh : h = q / Nat.gcd q v)
    (z : Fin q → ℤ) (A : Finset (Fin q)) :
    0 < h ∧ ∃ n : Fin q → ℤ, (A.card:ℝ) * h ≤ (A.image n).card * (q:ℝ) ∧
    ∀ r t, (h:ℝ)*((t+(r.val:ℝ)/q)*v-z r) = (h:ℝ)*v*t - n r := by
  let d := Nat.gcd q v
  let k := v / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hq
  have he : h*d = q := by rw [eh]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left q v)
  have he' : k*d = v := Nat.div_mul_cancel (Nat.gcd_dvd_right q v)
  have hh : 0 < h := Nat.pos_of_ne_zero (fun e => by rw [e,zero_mul] at he; omega)
  have cop : Nat.Coprime h k := by rw [eh]; exact Nat.coprime_div_gcd_div_gcd hd
  refine ⟨hh,fun r => z r * (h:ℤ) - r.val * k,?_,?_⟩
  · have H := Nat.mul_le_mul_right h (ord_fibers he.symm hh cop z A)
    rw [mul_assoc, mul_comm d h, he] at H
    exact_mod_cast H
  intro r t
  have e : (h:ℝ) * v = q * (k:ℝ) := by
    exact_mod_cast (show h*v=q*k by rw [← he', ← he]; ring)
  push_cast
  field_simp
  linear_combination (r.val:ℝ) * e

private lemma row_step {q : ℕ} (hq : 0 < q) (v : ℕ) (hv : 0 < v)
    (h : ℕ) (eh : h = q / Nat.gcd q v)
    (z : Fin q → ℤ) (A : Finset (Fin q)) (a x y : ℝ) (ha : 0 < a) (hxy : x ≤ y)
    (h₁ : ∀ r ∈ A, |(x+(r.val:ℝ)/q)*v-z r| < a)
    (h₂ : ∀ r ∈ A, |(y+(r.val:ℝ)/q)*v-z r| < a)
    (L : ℝ) (hL : L = 2*a*h)
    (P : ℝ → ℝ) (hP : ∀ t, P t = Int.fract L * ⌊t⌋ + min (Int.fract L) (t - ⌊t⌋))
    (X : ℝ → ℝ) (hX : ∀ t, X t = (h:ℝ)*v*t+h*a)
    (F : ℝ → ℝ) (hF : ∀ t, F t = ((⌊L⌋:ℝ)*X t + P (X t))/((h:ℝ)^2*v)) :
    (A.card:ℝ)/q * (y-x) ≤ min ((⌈L⌉:ℝ)/h * (y-x)) (F y-F x) := by
  obtain ⟨hh,n,hc,hn⟩ := ord_scale hq v h eh z A
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have eq : X y-X x = h*(v:ℝ)*(y-x) := by rw [hX,hX]; ring
  have hs : ∀ k ∈ A.image n, (k:ℝ) < X x ∧ X y < k + L := by
    intro k hk
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hk
    rw [hX,hX,hL]
    have hl := mul_lt_mul_of_pos_left (abs_lt.mp (h₁ r hr)).1 hp
    have hu := mul_lt_mul_of_pos_left (abs_lt.mp (h₂ r hr)).2 hp
    rw [hn] at hl hu
    constructor <;> linarith
  obtain ⟨hm,hk⟩ := ramp_lower L (X x) (X y) (by rw [hL]; positivity)
    (by rw [← sub_nonneg,eq]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hxy)) P hP _ hs
  have H : (A.card:ℝ)/q ≤ (↑(A.image n).card:ℝ)/h := (div_le_div_iff₀ (by positivity) hp).mpr hc
  apply le_min
  · exact mul_le_mul_of_nonneg_right (H.trans (div_le_div_of_nonneg_right hk hp.le)) (sub_nonneg.mpr hxy)
  apply (mul_le_mul_of_nonneg_right H (sub_nonneg.mpr hxy)).trans
  rw [hF,hF,← sub_div,div_mul_eq_mul_div,div_le_div_iff₀ hp (by positivity)]
  rw [eq] at hm
  linear_combination (h:ℝ)*hm - (h:ℝ)*(⌊L⌋:ℝ)*eq

private lemma piece_step {m q : ℕ} (hq : 0 < q) (v : Fin m → ℕ) (hv : ∀ i, 0 < v i)
    (S : Finset (Fin m)) (a x y : ℝ) (ha : 0 < a) (hxy : x ≤ y)
    (f : Fin q → ↥S) (z : Fin q → ℤ)
    (h₁ : ∀ r : Fin q, |(x+(r.val:ℝ)/q)*v (f r)-z r| < a)
    (h₂ : ∀ r : Fin q, |(y+(r.val:ℝ)/q)*v (f r)-z r| < a)
    (h : Fin m → ℕ) (eh : ∀ i, h i = q / Nat.gcd q (v i))
    (L : Fin m → ℝ) (hL : ∀ i, L i = 2*a*h i)
    (P : Fin m → ℝ → ℝ) (hP : ∀ i t, P i t = Int.fract (L i) * ⌊t⌋ + min (Int.fract (L i)) (t - ⌊t⌋))
    (X : Fin m → ℝ → ℝ) (hX : ∀ i t, X i t = (h i:ℝ)*v i*t+h i*a)
    (F : Fin m → ℝ → ℝ) (hF : ∀ i t, F i t = ((⌊L i⌋:ℝ)*X i t + P i (X i t))/((h i:ℝ)^2*v i)) :
    y-x ≤ ∑ i ∈ S, min ((⌈L i⌉:ℝ)/h i * (y-x)) (F i y-F i x) := by
  let g (r : Fin q) := (f r).val
  let R (i : Fin m) := univ.filter (fun r => g r = i)
  have he : ∑ i ∈ S, (R i).card = q := by
    dsimp [R]
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (by intro r _; exact (f r).property),card_univ,Fintype.card_fin]
  calc
    _ = ∑ i ∈ S, ((R i).card:ℝ)/q*(y-x) := by
      rw [← sum_mul,← sum_div,← Nat.cast_sum,he,div_self (by positivity),one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => row_step hq (v i) (hv i) (h i) (eh i) z (R i)
        a x y ha hxy ?_ ?_ (L i) (hL i) (P i) (hP i) (X i) (hX i) (F i) (hF i)
      · intro r hr
        rw [← (mem_filter.mp hr).2]
        exact h₁ r
      · intro r hr
        rw [← (mem_filter.mp hr).2]
        exact h₂ r

private lemma modular_average {m q : ℕ} (hq : 0 < q) (v : Fin m → ℕ) (hv : ∀ i, 0 < v i)
    (S : Finset (Fin m)) (a x y : ℝ) (ha : 0 < a) (hxy : x < y)
    (hit : ∀ t ∈ Set.Icc x y, ∀ r : Fin q, ∃ i ∈ S,
      dist (((t+(r.val:ℝ)/q)*v i : ℝ) : UnitAddCircle) 0 < a)
    (h : Fin m → ℕ) (eh : ∀ i, h i = q / Nat.gcd q (v i))
    (L : Fin m → ℝ) (hL : ∀ i, L i = 2*a*h i)
    (u : Fin m → ℝ) (hu : ∀ i, u i = Int.fract (L i))
    (w : Fin m → ℝ) (hw : ∀ i, w i = Int.fract ((h i:ℝ)*v i*(y-x))) :
    1 ≤ ∑ i ∈ S, min ((⌈L i⌉:ℝ)/h i)
      (2*a+(min (u i) (w i)-u i*w i)/((y-x)*(h i:ℝ)^2*v i)) := by
  let P (i : Fin m) (t : ℝ) := Int.fract (L i)*⌊t⌋ + min (Int.fract (L i)) (t-⌊t⌋)
  let X (i : Fin m) (t : ℝ) := (h i:ℝ)*v i*t+h i*a
  let F (i : Fin m) (t : ℝ) := ((⌊L i⌋:ℝ)*X i t+P i (X i t))/((h i:ℝ)^2*v i)
  let c (p : (Fin q → ↥S) × (Fin q → ℤ)) := {t : Set.Icc x y |
      ∀ r : Fin q, |((t:ℝ)+(r.val:ℝ)/q)*v (p.1 r)-p.2 r| < a}
  have hc : ∀ p, IsOpen (c p) := by
    intro p
    unfold c
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun r => isOpen_lt (by fun_prop) continuous_const
  have hh : Set.univ ⊆ ⋃ p, c p := by
    intro t _
    have H (r : Fin q) : ∃ i : ↥S, ∃ z : ℤ, |((t:ℝ)+(r.val:ℝ)/q)*v i-z| < a := by
      obtain ⟨i,hi,ht⟩ := hit t t.property r
      rw [dist_zero_right, UnitAddCircle.norm_eq] at ht
      exact ⟨⟨i,hi⟩,_,ht⟩
    choose f z hz using H
    exact Set.mem_iUnion.mpr ⟨(f,z),hz⟩
  obtain ⟨t,h₀,hm,⟨n,hn⟩,ht⟩ := exists_monotone_Icc_subset_open_cover_Icc hxy.le hc hh
  let B (i : Fin m) (j : ℕ) := min ((⌈L i⌉:ℝ)/h i * ((t (j+1):ℝ)-t j))
    (F i (t (j+1))-F i (t j))
  have step (j : ℕ) : (t (j+1):ℝ)-t j ≤ ∑ i ∈ S, B i j := by
    have H := hm (Nat.le_succ j)
    obtain ⟨⟨f,z⟩,hf⟩ := ht j
    exact piece_step hq v hv S a _ _ ha H f z (hf (Set.left_mem_Icc.mpr H))
      (hf (Set.right_mem_Icc.mpr H)) h eh L hL P (fun _ _ => rfl) X (fun _ _ => rfl) F
        (fun _ _ => rfl)
  have he := sum_le_sum (s := range n) fun j _ => step j
  rw [sum_range_sub (fun j => (t j:ℝ)), h₀, hn n le_rfl,sum_comm] at he
  have hp := sub_pos.mpr hxy
  rw [← mul_le_mul_iff_right₀ hp, mul_one, mul_sum]
  apply he.trans
  apply sum_le_sum
  intro i _
  rw [mul_min_of_nonneg _ _ hp.le]
  apply le_min
  · have H := sum_le_sum (s := range n) (fun j _ => min_le_left
      ((⌈L i⌉:ℝ)/h i * ((t (j+1):ℝ)-t j)) (F i (t (j+1))-F i (t j)))
    rw [← mul_sum,sum_range_sub (fun j => (t j:ℝ)),h₀,hn n le_rfl,mul_comm] at H
    exact H
  have H := sum_le_sum (s := range n) (fun j _ => min_le_right
      ((⌈L i⌉:ℝ)/h i * ((t (j+1):ℝ)-t j)) (F i (t (j+1))-F i (t j)))
  rw [sum_range_sub (fun j => F i (t j)),h₀,hn n le_rfl] at H
  apply H.trans
  have hh' : 0 < h i := by
    rw [eh]
    exact Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left q (v i))) (Nat.gcd_pos_of_pos_left _ hq)
  have vi := hv i
  have hX : X i y-X i x = (h i:ℝ)*v i*(y-x) := by unfold X; ring
  have hx : X i x ≤ X i y := by rw [← sub_nonneg,hX]; positivity
  have D := (ramp_control _ (Int.fract_nonneg (L i)) (Int.fract_lt_one (L i)).le
    (P i) (fun _ => rfl)).2.2 _ _ hx
  let M := (h i:ℝ)*v i*(y-x)
  rw [hX] at D
  have E : (⌊L i⌋:ℝ) * (X i y-X i x)+(P i (X i y)-P i (X i x)) ≤
      L i*M+(min (u i) (w i)-u i*w i) := by
    rw [hu,hw,hX]
    change (⌊L i⌋:ℝ) * M + _ ≤ L i * M + (min _ (Int.fract M) - _ * Int.fract M)
    change P i (X i y)-P i (X i x) ≤ Int.fract (L i)*⌊M⌋+min _ (Int.fract M) at D
    linear_combination D + M * (Int.fract_add_floor (L i)) +
      Int.fract (L i) * (Int.fract_add_floor M)
  change F i y-F i x ≤ _
  unfold F
  rw [← sub_div,div_le_iff₀ (by positivity)]
  have he' : (y-x)*(2*a+(min (u i) (w i)-u i*w i)/((y-x)*(h i:ℝ)^2*v i))*((h i:ℝ)^2*v i) =
      L i*M+(min (u i) (w i)-u i*w i) := by
    rw [hL]
    unfold M
    field_simp
  rw [he']
  linarith

private lemma cap_strict (b h v d : ℝ) (hh : 0 < h) (hv : 0 < v) (hd : 0 < d)
    (hl : 2*b*h < 1) (hm : 2*b < d*v) :
    2*b+(min (2*b*h) (Int.fract (h*v*d))-(2*b*h)*Int.fract (h*v*d))/(d*h^2*v) < 1/h := by
  let L := 2*b*h
  let M := h*v*d
  have hM : L < M := by unfold L M; nlinarith [mul_lt_mul_of_pos_right hm hh]
  have hw : Int.fract M ≤ M := by
    have H : 0 ≤ (⌊M⌋:ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (show 0 ≤ M by unfold M; positivity)
    linarith [Int.fract_add_floor M]
  have he : min L (Int.fract M)-L*Int.fract M < (1-L)*M := by
    rcases hw.eq_or_lt with h|h
    · rw [h]; linarith [min_le_left L M]
    have H : 0 < 1-L := sub_pos.mpr hl
    linarith [mul_lt_mul_of_pos_left h H,min_le_right L (Int.fract M)]
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
  have hid : (1/h-2*b)*(d*h^2*v) = (1-L)*M := by unfold L M; field_simp
  rw [hid]
  exact he

private lemma strict_speed {m q : ℕ} (hq : 0 < q) (v : Fin m → ℕ) (hv : ∀ i, 0 < v i)
    (S : Finset (Fin m)) (b x y : ℝ) (hb : 0 < b) (hxy : x < y)
    (hit : ∀ t ∈ Set.Icc x y, ∀ r : Fin q, ∃ i ∈ S,
      dist (((t+(r.val:ℝ)/q)*v i : ℝ) : UnitAddCircle) 0 < b)
    (h : Fin m → ℕ) (eh : ∀ i, h i = q / Nat.gcd q (v i))
    (small : ∀ i ∈ S, 2*b*h i < 1) (mass : ∑ i ∈ S, (1:ℝ)/h i ≤ 1) :
    ∀ i ∈ S, (y-x)*v i ≤ 2*b := by
  let L (i : Fin m) := 2*b*h i
  let u (i : Fin m) := Int.fract (L i)
  let w (i : Fin m) := Int.fract ((h i:ℝ)*v i*(y-x))
  have A := modular_average hq v hv S b x y hb hxy hit h eh L (fun _ => rfl)
    u (fun _ => rfl) w (fun _ => rfl)
  have pos : ∀ i, 0 < h i := by
    intro i
    rw [eh]
    exact Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left q (v i))) (Nat.gcd_pos_of_pos_left _ hq)
  intro i hi
  by_contra! hfast
  apply (not_lt_of_ge (mass.trans A))
  apply sum_lt_sum
  · intro j hj
    apply (min_le_left _ _).trans
    have hc : ⌈L j⌉ ≤ 1 := Int.ceil_le.mpr (by push_cast; exact (small j hj).le)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  refine ⟨i,hi,lt_of_le_of_lt (min_le_right _ _) ?_⟩
  have hp := pos i
  have vi := hv i
  have he : u i = 2*b*h i := Int.fract_eq_self.mpr ⟨by positivity,small i hi⟩
  rw [he]
  exact cap_strict _ _ _ _ (by positivity) (by positivity) (sub_pos.mpr hxy) (small i hi) hfast

/-- The plateau and the speed bound, with a prescribed protected time t₀.
Use T = (1/(N - #S) - a)/V when the complementary list satisfies LRC. -/
private theorem first_failure_bound {m q : ℕ} (hq : 0 < q) (v : Fin m → ℕ) (hv : ∀ i, 0 < v i)
    (S : Finset (Fin m)) (a t₀ V T : ℝ) (hV : 0 < V) (hT : 0 < T)
    (bad : ∀ t : ℝ, ∃ i, dist ((t*v i:ℝ):UnitAddCircle) 0 < a)
    (hdiv : ∀ i ∉ S, q ∣ v i)
    (hs : ∀ i ∉ S, (v i:ℝ) ≤ V ∧ a+T*V ≤ dist ((t₀*v i:ℝ):UnitAddCircle) 0)
    (h : Fin m → ℕ) (eh : ∀ i, h i = q / Nat.gcd q (v i)) :
    (∃ R : ℝ, T < R ∧ ∀ t ∈ Set.Icc (t₀-R) (t₀+R), ∀ r : Fin q, ∃ i ∈ S,
      dist (((t+(r.val:ℝ)/q)*v i : ℝ) : UnitAddCircle) 0 < a) ∧
    (1 ≤ ∑ i ∈ S, let L := 2*a*h i
                   let u := Int.fract L
                   let w := Int.fract ((h i:ℝ)*v i*(2*T))
                   min ((⌈L⌉:ℝ)/h i) (2*a+(min u w-u*w)/(2*T*(h i:ℝ)^2*v i))) ∧
    ((∀ i ∈ S, 2*a*h i ≤ 1) → (∑ i ∈ S, (1:ℝ)/h i ≤ 1) → ∀ i ∈ S, T*v i < a) := by
  obtain ⟨R,b,hR,hb,ha,H⟩ := open_plateau hq v S a t₀ V T hV hT bad hdiv hs
  have H' : ∀ t ∈ Set.Icc (t₀-T) (t₀+T), ∀ r : Fin q, ∃ i ∈ S,
      dist (((t+(r.val:ℝ)/q)*v i : ℝ) : UnitAddCircle) 0 < b :=
    fun t ht => H t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨⟨R,hR,?_⟩,?_,?_⟩
  · intro t ht r
    obtain ⟨i,hi,he⟩ := H t ht r
    exact ⟨i,hi,he.trans ha⟩
  · have H'' : ∀ t ∈ Set.Icc (t₀-T) (t₀+T), ∀ r : Fin q, ∃ i ∈ S,
        dist (((t+(r.val:ℝ)/q)*v i : ℝ) : UnitAddCircle) 0 < a := by
      intro t ht r
      obtain ⟨i,hi,he⟩ := H' t ht r
      exact ⟨i,hi,he.trans ha⟩
    have H₁ := modular_average hq v hv S a (t₀-T) (t₀+T) (hb.trans ha) (by linarith) H''
      h eh (fun i => 2*a*h i) (fun _ => rfl) (fun i => Int.fract (2*a*h i)) (fun _ => rfl)
      (fun i => Int.fract ((h i:ℝ)*v i*(t₀+T-(t₀-T)))) (fun _ => rfl)
    rw [show t₀+T-(t₀-T)=2*T by ring] at H₁
    exact H₁
  intro small mass i hi
  have hsmall (j) (hj : j ∈ S) : 2*b*h j < 1 := by
    by_cases hz : h j = 0
    · simp [hz]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith : 2*b < 2*a)
      (by positivity)) (small j hj)
  have he := strict_speed hq v hv S b _ _ hb (by linarith : t₀-T<t₀+T)
    H' h eh hsmall mass i hi
  linarith

private lemma cancel_grid (Q : ℕ) (k : ℤ) (hk : k ≠ 0) (hQ : |k| < Q) (z : ℝ) :
    ∑ t ∈ range Q, cos (2 * π * ((t:ℝ) / Q * k - z)) = 0 := by
  have hp : (0:ℝ) < Q := by exact_mod_cast (lt_of_le_of_lt (abs_nonneg k) hQ)
  let d := π * (k:ℝ) / Q
  have hd : sin d ≠ 0 := by
    have h₁ : 0 < |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
    have h₂ : |(k:ℝ)| < Q := by exact_mod_cast hQ
    have ht : |d| < π := by
      rw [show |d| = π * |(k:ℝ)| / Q by simp [d, abs_div, abs_mul, abs_of_pos pi_pos],
        div_lt_iff₀ hp]
      gcongr
    have h₃ : d ≠ 0 := div_ne_zero (mul_ne_zero pi_ne_zero (by exact_mod_cast hk)) hp.ne'
    have h₄ := sin_pos_of_pos_of_lt_pi (abs_pos.mpr h₃) ht
    rcases abs_cases d with h | h <;> rw [h.1] at h₄
    · exact h₄.ne'
    · rw [sin_neg] at h₄
      linarith
  let f (t : ℕ) := sin (2 * π * ((t:ℝ) / Q * k - z) - d)
  refine (mul_eq_zero.mp (show 2 * sin d *
    (∑ t ∈ range Q, cos (2 * π * ((t:ℝ) / Q * k - z))) = 0 from ?_)).resolve_left (mul_ne_zero two_ne_zero hd)
  rw [mul_sum]
  calc
    _ = ∑ t ∈ range Q, (f (t+1) - f t) := by
      apply sum_congr rfl
      intro t _
      dsimp [f]
      push_cast
      rw [show 2 * π * (((t:ℝ) + 1) / Q * k - z) - d =
        2 * π * ((t:ℝ) / Q * k - z) + d by dsimp [d]; ring,
        sin_add, sin_sub]
      ring
    _ = 0 := by
      rw [sum_range_sub]
      dsimp [f]
      rw [div_self hp.ne', show 2 * π * (1 * (k:ℝ) - z) - d =
        (2 * π * ((↑(0:ℕ):ℝ) / Q * k - z) - d) + (k:ℝ) * (2 * π) by push_cast; ring,
        sin_add_int_mul_two_pi, sub_self]

private lemma grid_base {m : ℕ} (B : ℕ) (v u : Fin m → ℕ)
    (hu : ∀ a : Fin m → ℤ, (∀ i, |a i| ≤ (B:ℤ)) →
      ∑ i, a i * v i = 0 → ∑ i, a i * u i = 0)
    (s : ℝ) (Q : ℕ) (hQ : Q = B * ∑ i, v i + 1)
    (a : Fin m → ℤ) (ha : ∀ i, |a i| ≤ (B:ℤ)) :
    0 ≤ ∑ t ∈ range Q, cos (∑ i, (a i:ℝ) *
      (2 * π * ((t:ℝ) / Q * v i - s * u i))) := by
  let k := ∑ i, a i * (v i:ℤ)
  let l := ∑ i, a i * (u i:ℤ)
  have he (t : ℕ) : ∑ i, (a i:ℝ) * (2 * π * ((t:ℝ) / Q * v i - s * u i)) =
      2 * π * ((t:ℝ) / Q * (k:ℝ) - s * (l:ℝ)) := by
    dsimp [k, l]
    push_cast
    simp only [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  simp_rw [he]
  by_cases hk : k = 0
  · have hl : l = 0 := hu a ha hk
    simp [hk, hl]
  have h : |k| < Q := by
    calc
      _ ≤ ∑ i, |a i * (v i:ℤ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (B:ℤ) * v i := by
        apply sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        exact mul_le_mul_of_nonneg_right (ha i) (by positivity)
      _ < Q := by rw [← mul_sum, hQ]; push_cast; omega
  rw [cancel_grid Q k hk h]

private lemma kernel_expand (B : ℕ) (x y : ℝ) (w : ℕ → ℝ) :
    cos y * ((∑ j ∈ range B, w j * cos ((j:ℝ)*x)) ^ 2 +
      (∑ j ∈ range B, w j * sin ((j:ℝ)*x)) ^ 2) =
    ∑ l ∈ range B, w l * ∑ j ∈ range B,
      w j * cos (y + ((j:ℝ) - l)*x) := by
  have he : ∀ a b : ℝ, cos (y + (a-b)*x) =
      cos y * (cos (b*x) * cos (a*x) + sin (b*x) * sin (a*x)) -
      sin y * (cos (b*x) * sin (a*x) - sin (b*x) * cos (a*x)) := by
    intro a b
    rw [sub_mul, cos_add, cos_sub, sin_sub]
    ring
  let C := ∑ j ∈ range B, w j * cos ((j:ℝ)*x)
  let S := ∑ j ∈ range B, w j * sin ((j:ℝ)*x)
  have aux (l : ℕ) : (∑ j ∈ range B, w j * cos (y + ((j:ℝ) - l)*x)) =
      cos y * (cos ((l:ℝ)*x) * C + sin ((l:ℝ)*x) * S) -
      sin y * (cos ((l:ℝ)*x) * S - sin ((l:ℝ)*x) * C) := by
    dsimp [C, S]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [he]
    ring
  simp_rw [aux]
  calc
    _ = cos y * (C * C + S * S) - sin y * (C * S - S * C) := by
      change cos y * (C^2+S^2) = _
      ring
    _ = _ := by
      have t (r : ℝ) : C * r = ∑ j ∈ range B, w j * cos ((j:ℝ)*x) * r := by
        simp [C, sum_mul]
      have s (r : ℝ) : S * r = ∑ j ∈ range B, w j * sin ((j:ℝ)*x) * r := by
        simp [S, sum_mul]
      rw [t C, s S, t S, s C]
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      ring

private lemma power_step (B Q : ℕ)
    (w : ℕ → ℝ) (hw : ∀ j ∈ range (B+1), 0 ≤ w j)
    (G : ℝ → ℝ) (hG : ∀ x, G x = (∑ j ∈ range (B+1), w j * cos ((j:ℝ)*x)) ^ 2 +
      (∑ j ∈ range (B+1), w j * sin ((j:ℝ)*x)) ^ 2)
    (X Y W : ℕ → ℝ) (h : ∀ k : ℤ, |k| ≤ (B:ℤ) →
      0 ≤ ∑ t ∈ range Q, W t * cos (Y t + (k:ℝ) * X t)) :
    (∑ j ∈ range (B+1), (w j)^2) * (∑ t ∈ range Q, W t * cos (Y t)) ≤
      ∑ t ∈ range Q, (G (X t) * W t) * cos (Y t) := by
  let c (l j : ℕ) := ∑ t ∈ range Q, W t * cos (Y t + ((j:ℝ)-l) * X t)
  have hc (l j : ℕ) (hl : l ∈ range (B+1)) (hj : j ∈ range (B+1)) : 0 ≤ c l j := by
    have H := h ((j:ℤ)-l) (by rw [mem_range] at hl hj; rw [abs_le]; omega)
    simpa [c] using H
  have E : (∑ t ∈ range Q, (G (X t) * W t) * cos (Y t)) =
      ∑ l ∈ range (B+1), w l * ∑ j ∈ range (B+1), w j * c l j := by
    have e (t : ℕ) : G (X t) * W t * cos (Y t) =
        ∑ l ∈ range (B+1), w l * ∑ j ∈ range (B+1), w j *
          (W t * cos (Y t + ((j:ℝ)-l) * X t)) := by
      rw [show G (X t) * W t * cos (Y t) = W t * (cos (Y t) * G (X t)) by ring,
        hG, kernel_expand]
      simp only [mul_sum]
      apply sum_congr rfl
      intro l _
      apply sum_congr rfl
      intro j _
      ring
    simp_rw [e]
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    simp only [mul_sum, c]
    rw [sum_comm]
  rw [E,sum_mul]
  apply sum_le_sum
  intro l hl
  have H := single_le_sum (f := fun j => w j * c l j)
    (fun j hj => mul_nonneg (hw j hj) (hc l j hl hj)) hl
  rw [sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw l hl)
  simpa [c] using H

private lemma phase_shift {m B : ℕ} (X : Fin m → ℕ → ℝ)
    (a : Fin m → ℤ) (ha : ∀ i, |a i| ≤ (B:ℤ)) (i : Fin m) (hi : a i = 0)
    (k : ℤ) (hk : |k| ≤ (B:ℤ)) :
    ∃ b : Fin m → ℤ, (∀ j, |b j| ≤ (B:ℤ)) ∧ (∀ j, j ≠ i → b j = a j) ∧
      ∀ t, ∑ j, (b j:ℝ) * X j t = (∑ j, (a j:ℝ) * X j t) + (k:ℝ) * X i t := by
  refine ⟨fun j => a j + if i = j then k else 0, ?_, ?_, ?_⟩
  · intro j
    by_cases h : i = j
    · subst j
      simpa [hi] using hk
    simpa [h] using ha j
  · intro j hj
    simp [Ne.symm hj]
  intro t
  simp [add_mul, sum_add_distrib, ite_mul]

private lemma power_product {m : ℕ} (B Q : ℕ) (hQ : 0 < Q)
    (w : ℕ → ℝ) (hw : ∀ j ∈ range (B+1), 0 ≤ w j)
    (e : ℝ) (he : e = ∑ j ∈ range (B+1), (w j)^2) (hep : 0 < e)
    (G : ℝ → ℝ) (hG : ∀ x, G x = (∑ j ∈ range (B+1), w j * cos ((j:ℝ)*x)) ^ 2 +
      (∑ j ∈ range (B+1), w j * sin ((j:ℝ)*x)) ^ 2)
    (X : Fin m → ℕ → ℝ)
    (hbase : ∀ a : Fin m → ℤ, (∀ i, |a i| ≤ (B:ℤ)) →
      0 ≤ ∑ t ∈ range Q, cos (∑ i, (a i:ℝ) * X i t))
    (S : Finset (Fin m)) (a : Fin m → ℤ) (ha : ∀ i, |a i| ≤ (B:ℤ))
    (hz : ∀ i ∈ S, a i = 0) :
    0 ≤ ∑ t ∈ range Q, (∏ i ∈ S, G (X i t)) * cos (∑ i, (a i:ℝ) * X i t) ∧
    (a = 0 → 0 < ∑ t ∈ range Q, (∏ i ∈ S, G (X i t)) * cos (∑ i, (a i:ℝ) * X i t)) := by
  induction S using Finset.induction_on generalizing a with
  | empty =>
    refine ⟨by simpa using hbase a ha, ?_⟩
    rintro rfl
    simp [hQ]
  | @insert i S hi ih =>
    let W t := ∏ j ∈ S, G (X j t)
    let Y t := ∑ j, (a j:ℝ) * X j t
    have H (k : ℤ) (hk : |k| ≤ (B:ℤ)) :
        0 ≤ ∑ t ∈ range Q, W t * cos (Y t + (k:ℝ)*X i t) := by
      obtain ⟨b, hb, he, he'⟩ := phase_shift X a ha i (hz i (mem_insert_self _ _)) k hk
      have hh := (ih b hb (fun j hj => by
        rw [he j (by rintro rfl; contradiction)]
        exact hz j (mem_insert_of_mem hj))).1
      simp_rw [he'] at hh
      exact hh
    have H' := power_step B Q w hw G hG (X i) Y W H
    rw [← he] at H'
    have prev := ih a ha (fun j hj => hz j (mem_insert_of_mem hj))
    simp only [prod_insert hi]
    refine ⟨le_trans (mul_nonneg hep.le prev.1) H', fun e =>
      lt_of_lt_of_le (mul_pos hep (prev.2 e)) H'⟩

private lemma power_grid {m : ℕ} (B Q : ℕ) (hQ : 0 < Q)
    (w : ℕ → ℝ) (hw : ∀ j ∈ range (B+1), 0 ≤ w j)
    (e : ℝ) (he : e = ∑ j ∈ range (B+1), (w j)^2) (hep : 0 < e)
    (G : ℝ → ℝ) (hG : ∀ x, G x = (∑ j ∈ range (B+1), w j * cos ((j:ℝ)*x)) ^ 2 +
      (∑ j ∈ range (B+1), w j * sin ((j:ℝ)*x)) ^ 2)
    (X : Fin m → ℕ → ℝ)
    (hbase : ∀ a : Fin m → ℤ, (∀ i, |a i| ≤ (B:ℤ)) →
      0 ≤ ∑ t ∈ range Q, cos (∑ i, (a i:ℝ) * X i t))
    (d : ℝ) (hd : 0 ≤ d) (hgap : m*d < e) :
    ∃ t ∈ range Q, ∀ i, d < G (X i t) := by
  let P (t : ℕ) := ∏ i, G (X i t)
  let W (i : Fin m) (t : ℕ) := ∏ j ∈ univ.erase i, G (X j t)
  have hn (x) : 0 ≤ G x := by rw [hG]; positivity
  have hW (i t) : 0 ≤ W i t := prod_nonneg fun _ _ => hn _
  have aux := power_product B Q hQ w hw e he hep G hG X hbase
  have hp : 0 < ∑ t ∈ range Q, P t := by
    simpa [P] using (aux univ 0 (by simp) (by simp)).2 rfl
  have hx (i : Fin m) (t : ℕ) : P t = G (X i t) * W i t :=
    (mul_prod_erase _ (fun j => G (X j t)) (mem_univ i)).symm
  have hb (i : Fin m) : e * ∑ t ∈ range Q, W i t ≤ ∑ t ∈ range Q, P t := by
    have H (k : ℤ) (hk : |k| ≤ (B:ℤ)) :
        0 ≤ ∑ t ∈ range Q, W i t * cos (0+(k:ℝ)*X i t) := by
      obtain ⟨b, hh, hf, hf'⟩ := phase_shift X 0 (by simp) i rfl k hk
      have H' := (aux (univ.erase i) b hh (fun j hj => hf j (ne_of_mem_erase hj))).1
      simpa [hf', W] using H'
    simpa only [← he,cos_zero,mul_one,← hx i] using
      power_step B Q w hw G hG (X i) (fun _ => 0) (W i) H
  by_contra! h
  have U : (∑ t ∈ range Q, P t) ≤ ∑ t ∈ range Q, ∑ i, d*W i t := by
    apply sum_le_sum
    intro t ht
    obtain ⟨i,hi⟩ := h t ht
    rw [hx i]
    exact (mul_le_mul_of_nonneg_right hi (hW i t)).trans
      (single_le_sum (f := fun j => d*W j t) (fun j _ => mul_nonneg hd (hW j t)) (mem_univ i))
  have C := mul_le_mul_of_nonneg_left U hep.le
  rw [sum_comm (s := range Q),mul_sum (s := univ)] at C
  have D (i : Fin m) : e * (∑ t ∈ range Q, d*W i t) ≤ d * ∑ t ∈ range Q, P t := by
    rw [← mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hb i) hd
  have Z := C.trans (sum_le_sum fun i _ => D i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] at Z
  exact (mul_lt_mul_of_pos_right hgap hp).not_ge Z

private lemma circle_cos (x : ℝ) :
    cos (2 * π * dist (x : UnitAddCircle) 0) = cos (2 * π * x) := by
  rw [dist_zero_right, AddCircle.norm_eq]
  simp only [inv_one, one_mul, mul_one]
  rw [← abs_of_pos (show (0:ℝ) < 2*π by positivity), ← abs_mul, cos_abs]
  rw [mul_sub, mul_comm _ (↑(round x):ℝ), cos_sub_int_mul_two_pi, abs_of_pos (show (0:ℝ) < 2*π by positivity)]

private lemma dirichlet_weights (H b B : ℕ) (hB : B = b*(H-1)) :
    ∃ w : ℕ → ℝ, (∀ j ∈ range (B+1), 0 ≤ w j) ∧ (∑ j ∈ range (B+1), w j) = (H:ℝ)^b ∧
      ∀ x : ℝ, ‖(∑ k ∈ range H, Complex.exp ((x:ℂ)*Complex.I)^k)^b‖^2 =
        (∑ j ∈ range (B+1), w j * cos ((j:ℝ)*x)) ^ 2 +
        (∑ j ∈ range (B+1), w j * sin ((j:ℝ)*x)) ^ 2 := by
  let d (f : Fin b → Fin H) := ∑ i, (f i).val
  have hd (f : Fin b → Fin H) (_ : f ∈ (univ : Finset (Fin b → Fin H))) :
      d f ∈ range (B+1) := by
    have H₀ := sum_le_sum (s := univ) (fun i (_ : i ∈ (univ : Finset (Fin b))) =>
      show (f i).val ≤ H-1 by have := (f i).isLt; omega)
    rw [mem_range,hB]
    exact Nat.lt_succ_of_le (by simpa [d] using H₀)
  let w (j : ℕ) := ((univ.filter fun f => d f = j).card:ℝ)
  refine ⟨w,fun j _ => by unfold w; positivity,?_,?_⟩
  · simpa [w,Fintype.card_fun] using sum_fiberwise_of_maps_to hd (fun _ => (1:ℝ))
  intro x
  let z := Complex.exp ((x:ℂ)*Complex.I)
  have he : (∑ k ∈ range H, z^k)^b =
      ∑ j ∈ range (B+1), (w j:ℂ)*Complex.exp (((j:ℝ)*x:ℝ) * Complex.I) := by
    calc
      _ = ∏ _i : Fin b, ∑ k : Fin H, z ^ k.val := by
        rw [Fin.sum_univ_eq_sum_range (fun k => z^k)]; simp
      _ = ∑ f : Fin b → Fin H, z ^ d f := by
        rw [Fintype.prod_sum (κ := fun _ : Fin b => Fin H) (fun _ k => z ^ k.val)]
        apply sum_congr rfl
        intro f _
        simp [d,Finset.prod_pow_eq_pow_sum]
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to hd (fun f => z ^ d f)]
        apply sum_congr rfl
        intro j _
        have hh : z^j = Complex.exp (((j:ℝ)*x:ℝ) * Complex.I) := by
          unfold z
          rw [← Complex.exp_nat_mul]
          push_cast
          rw [mul_assoc]
        have hr : (∑ f ∈ univ.filter (fun f => d f = j), z ^ d f) =
            ∑ _f ∈ univ.filter (fun f => d f = j), z^j := by
          apply sum_congr rfl
          intro f hf
          rw [(mem_filter.mp hf).2]
        rw [hr,sum_const,nsmul_eq_mul,hh]
        simp [w]
  rw [← Complex.normSq_eq_norm_sq,he,Complex.normSq_apply]
  simp only [Complex.re_sum,Complex.im_sum,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,sq]

private lemma tail_bound (H : ℕ) (hp : 0 < H) (x : ℝ)
    (hx : 1/(H:ℝ) ≤ dist (x : UnitAddCircle) 0) :
    ‖∑ j ∈ range H, Complex.exp (((2*π*x:ℝ):ℂ)*Complex.I)^j‖ ≤ (H:ℝ)/2 := by
  let z := Complex.exp (((2*π*x:ℝ):ℂ)*Complex.I)
  let d := dist (x : UnitAddCircle) 0
  have hn : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hd : d ≤ 1/2 := by
    unfold d
    rw [dist_zero_right]
    simpa only [abs_one] using (show ‖(x : UnitAddCircle)‖ ≤ |(1 : ℝ)|/2 from
      AddCircle.norm_le_half_period 1 one_ne_zero)
  have hsin : 2*d ≤ sin (π*d) := by
    have h₀ : 0 ≤ d := dist_nonneg
    convert Real.mul_le_sin (show 0 ≤ π*d by positivity) (show π*d ≤ π/2 by nlinarith [pi_pos]) using 1
    field_simp
  have hlow : 4*d ≤ ‖z-1‖ := by
    have hc : ‖z-1‖^2 = (2*sin (π*d))^2 := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,hn]
      have hcos : z.re = cos (2*π*d) :=
        (Complex.exp_ofReal_mul_I_re _).trans (circle_cos x).symm
      simp only [map_one,mul_one,hcos,mul_assoc,cos_two_mul]
      nlinarith [sin_sq_add_cos_sq (π*d)]
    have hs : 0 ≤ 2*sin (π*d) := by linarith [show 0 ≤ d from dist_nonneg]
    nlinarith [norm_nonneg (z-1)]
  have he : ‖∑ j ∈ range H, z^j‖ * ‖z-1‖ ≤ 2 := by
    rw [← norm_mul,geom_sum_mul]
    exact (norm_sub_le _ _).trans (by rw [norm_pow,hn,one_pow,norm_one]; norm_num)
  have hh : 4 ≤ (H:ℝ)*‖z-1‖ := by
    have h := (div_le_iff₀ (by positivity : 0 < (H:ℝ))).mp hx
    change 1 ≤ d * H at h
    nlinarith [mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ (H:ℝ))]
  have e := mul_le_mul_of_nonneg_left hh (norm_nonneg (∑ j ∈ range H, z^j))
  change ‖∑ j ∈ range H, z^j‖ ≤ (H:ℝ)/2
  nlinarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (H:ℝ))]

private lemma signed_grid {m : ℕ} (H b B Q : ℕ) (hp : 0 < H) (hQ : 0 < Q)
    (hB : B = b*(H-1)) (hgap : m*(B+1) < 4^b)
    (x : Fin m → ℕ → ℝ)
    (base : ∀ a : Fin m → ℤ, (∀ i, |a i| ≤ (B:ℤ)) →
      0 ≤ ∑ t ∈ range Q, cos (∑ i, (a i:ℝ) * (2*π*x i t))) :
    ∃ t ∈ range Q, ∀ i, dist ((x i t : ℝ) : UnitAddCircle) 0 < 1 / (H:ℝ) := by
  obtain ⟨w,hw,hw',hG⟩ := dirichlet_weights H b B hB
  let G (z : ℝ) := ‖(∑ k ∈ range H, Complex.exp ((z:ℂ)*Complex.I)^k)^b‖^2
  let e := ∑ j ∈ range (B+1), (w j)^2
  let d := (((H:ℝ)/2)^b)^2
  have hc : ((H:ℝ)^b)^2 ≤ ((B:ℝ)+1)*e := by
    have hc := sum_mul_sq_le_sq_mul_sq (range (B+1)) (fun _ => (1:ℝ)) w
    simpa [e,hw'] using hc
  have hd : 0 < d := by unfold d; positivity
  have he : (m:ℝ)*d < e := by
    have A : (m:ℝ)*((B:ℝ)+1) < 4^b := by exact_mod_cast hgap
    have D : (4:ℝ)^b*d = ((H:ℝ)^b)^2 := by
      unfold d
      rw [← pow_mul,mul_comm b, pow_mul,← mul_pow,← pow_mul,mul_comm b 2,pow_mul]
      congr 1
      field_simp
      ring
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (B:ℝ)+1)
    rw [← mul_assoc,mul_comm _ (m:ℝ)]
    exact (mul_lt_mul_of_pos_right A hd).trans_le (D.le.trans hc)
  have he' : 0 < e := lt_of_le_of_lt (by positivity) he
  obtain ⟨t,ht,good⟩ := power_grid B Q hQ w hw e rfl he' G hG
    (fun i t => 2*π*x i t) base d hd.le he
  refine ⟨t,ht,fun i => ?_⟩
  by_contra! h
  have E := tail_bound H hp (x i t) h
  have F := good i
  unfold G at F
  rw [norm_pow] at F
  exact F.not_ge (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (norm_nonneg _) E b) 2)

private theorem signed_transfer {m : ℕ} (hm : 2 ≤ m)
    (v u : Fin m → ℕ) (b B : ℕ)
    (hB : B = b*(m*(m+1)-1)) (hgap : m*(B+1) < 4^b)
    (hu : ∀ a : Fin m → ℤ, (∀ i, |a i| ≤ (B:ℤ)) →
      ∑ i, a i * v i = 0 → ∑ i, a i * u i = 0)
    (s : ℝ) (hs : ∀ i, 1 / (m:ℝ) ≤ dist ((s * u i : ℝ) : UnitAddCircle) 0) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i, 1 / ((m:ℝ)+1) < dist ((t * v i : ℝ) : UnitAddCircle) 0 := by
  let Q := B * (∑ i, v i) + 1
  have hq : 0 < Q := by unfold Q; omega
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨t,_,ht⟩ := signed_grid (m*(m+1)) b B Q (Nat.mul_pos (by omega) (by omega)) hq hB hgap
    (fun i t => (t:ℝ) / Q * v i - s * u i) (grid_base B v u hu s Q rfl)
  refine ⟨(t:ℝ)/Q,by positivity,fun i => ?_⟩
  have hc := ht i
  push_cast at hc
  have htri := dist_triangle (((s*u i:ℝ)) : UnitAddCircle)
    ((((t:ℝ) / Q * v i):ℝ) : UnitAddCircle) 0
  have hd : dist (((s*u i:ℝ)) : UnitAddCircle) ((((t:ℝ) / Q * v i):ℝ) : UnitAddCircle) =
      dist ((((t:ℝ) / Q * v i - s * u i):ℝ) : UnitAddCircle) 0 := by
    rw [dist_comm, dist_eq_norm, ← QuotientAddGroup.mk_sub, dist_zero_right]
  rw [hd] at htri
  have heq : 1 / ((m:ℝ)*(m+1)) + 1 / ((m:ℝ)+1) = 1 / (m:ℝ) := by
    field_simp
    ring
  linarith [hs i]

private lemma wronskian (B : ℕ) (x y θ : ℝ) (hθ : ((B : ℝ) + 1) * θ = π) :
    2 * (cos x - cos θ) * (∑ j ∈ range B,
      sin (((j : ℝ)+1)*θ) * cos (y + ((j : ℝ)+1)*x)) =
      sin θ * cos y + sin (B*θ) * cos (y+((B:ℝ)+1)*x) := by
  let D (j : ℕ) := sin (((j : ℝ)+1)*θ) * cos (y+(j:ℝ)*x) -
    sin ((j : ℝ)*θ) * cos (y+((j : ℝ)+1)*x)
  rw [mul_sum]
  calc
    _ = ∑ j ∈ range B, (D j - D (j+1)) := by
      apply sum_congr rfl
      intro j _
      dsimp [D]
      push_cast
      have h₁ : sin (((j:ℝ)+1+1)*θ) + sin ((j:ℝ)*θ) =
          2 * sin (((j:ℝ)+1)*θ) * cos θ := by
        rw [sin_add_sin]
        ring_nf
      have h₂ : cos (y+((j:ℝ)+1+1)*x) + cos (y+(j:ℝ)*x) =
          2 * cos (y+((j:ℝ)+1)*x) * cos x := by
        rw [cos_add_cos]
        ring_nf
      linear_combination cos (y+((j:ℝ)+1)*x) * h₁ - sin (((j:ℝ)+1)*θ) * h₂
    _ = D 0 - D B := by rw [← neg_sub (D B), ← sum_range_sub, ← sum_neg_distrib]; simp
    _ = _ := by simp [D, hθ, sin_pi, sub_eq_add_neg]

private lemma kernel_sign (B : ℕ) (hB : 0 < B) (θ : ℝ)
    (hθ : ((B : ℝ)+1)*θ = π) (w : ℕ → ℝ) (hw : ∀ j, w j = sin (((j:ℝ)+1)*θ)) :
    0 < w 0 ∧ ∀ j ∈ range B, 0 ≤ w j := by
  have hp : (0:ℝ) < B := by exact_mod_cast hB
  have ht : 0 < θ := pos_of_mul_pos_right (hθ.symm ▸ pi_pos : 0 < ((B:ℝ)+1)*θ) (by positivity)
  have he : θ < π := by nlinarith
  constructor
  · simpa [hw] using sin_pos_of_pos_of_lt_pi ht he
  intro j hj
  rw [hw]
  have hj' : (j:ℝ) < B := by exact_mod_cast mem_range.mp hj
  exact sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)

private lemma kernel_step (B Q : ℕ) (hB : 0 < B) (θ : ℝ)
    (hθ : ((B : ℝ)+1)*θ = π) (w : ℕ → ℝ) (hw : ∀ j, w j = sin (((j:ℝ)+1)*θ))
    (G : ℝ → ℝ) (hG : ∀ x, G x = (∑ j ∈ range B, w j * cos ((j:ℝ)*x)) ^ 2 +
      (∑ j ∈ range B, w j * sin ((j:ℝ)*x)) ^ 2)
    (X Y W : ℕ → ℝ) (h : ∀ k : ℤ, |k| ≤ (B:ℤ) →
      0 ≤ ∑ t ∈ range Q, W t * cos (Y t + (k:ℝ) * X t)) :
    w 0 * (w 0 * ∑ t ∈ range Q, W t * cos (Y t)) ≤
      ∑ t ∈ range Q, (G (X t) * W t) * cos (Y t) := by
  obtain ⟨hw0, hw'⟩ := kernel_sign B hB θ hθ w hw
  let c (l j : ℕ) := ∑ t ∈ range Q, W t * cos (Y t + ((j:ℝ)-l) * X t)
  have hc (l j : ℕ) (hl : l ∈ range B) (hj : j ∈ range B) : 0 ≤ c l j := by
    have H := h ((j:ℤ)-l) (by rw [mem_range] at hl hj; rw [abs_le]; omega)
    simpa [c] using H
  have E : (∑ t ∈ range Q, (G (X t) * W t) * cos (Y t)) =
      ∑ l ∈ range B, w l * ∑ j ∈ range B, w j * c l j := by
    have e (t : ℕ) : G (X t) * W t * cos (Y t) =
        ∑ l ∈ range B, w l * ∑ j ∈ range B, w j *
          (W t * cos (Y t + ((j:ℝ)-l) * X t)) := by
      rw [show G (X t) * W t * cos (Y t) = W t * (cos (Y t) * G (X t)) by ring,
        hG, kernel_expand]
      simp only [mul_sum]
      apply sum_congr rfl
      intro l _
      apply sum_congr rfl
      intro j _
      ring
    simp_rw [e]
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    simp only [mul_sum, c]
    rw [sum_comm]
  rw [E]
  have h0 := mem_range.mpr hB
  apply le_trans _ (single_le_sum (f := fun l => w l * ∑ j ∈ range B, w j * c l j)
    (fun l hl => mul_nonneg (hw' l hl) (sum_nonneg fun j hj =>
      mul_nonneg (hw' j hj) (hc l j hl hj))) h0)
  apply mul_le_mul_of_nonneg_left _ hw0.le
  simpa [c] using single_le_sum (f := fun j => w j * c 0 j)
    (fun j hj => mul_nonneg (hw' j hj) (hc 0 j h0 hj)) h0

private lemma kernel_boundary (B Q : ℕ) (hB : 0 < B) (θ : ℝ)
    (hθ : ((B : ℝ)+1)*θ = π) (w : ℕ → ℝ) (hw : ∀ j, w j = sin (((j:ℝ)+1)*θ))
    (G : ℝ → ℝ) (hG : ∀ x, G x = (∑ j ∈ range B, w j * cos ((j:ℝ)*x)) ^ 2 +
      (∑ j ∈ range B, w j * sin ((j:ℝ)*x)) ^ 2)
    (X W : ℕ → ℝ) (h : ∀ k : ℤ, |k| ≤ (B:ℤ) →
      0 ≤ ∑ t ∈ range Q, W t * cos ((k:ℝ) * X t)) :
    0 ≤ ∑ t ∈ range Q, (cos (X t) - cos θ) * (G (X t) * W t) := by
  obtain ⟨hw0, hw'⟩ := kernel_sign B hB θ hθ w hw
  have E (x : ℝ) : 2 * (cos x - cos θ) * G x =
      ∑ l ∈ range B, w l * (sin θ * cos ((-(l:ℝ)-1)*x) +
        sin (B*θ) * cos (((B:ℝ)-l)*x)) := by
    have ex := kernel_expand B x 0 w
    rw [cos_zero, one_mul, ← hG x] at ex
    rw [ex, mul_sum]
    apply sum_congr rfl
    intro l _
    rw [mul_left_comm]
    congr 1
    have eq := wronskian B x ((-(l:ℝ)-1)*x) θ hθ
    rw [show (-(l:ℝ)-1)*x+((B:ℝ)+1)*x = ((B:ℝ)-l)*x by ring] at eq
    rw [← eq]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [hw, show (-(l:ℝ)-1)*x+((j:ℝ)+1)*x = 0+((j:ℝ)-l)*x by ring]
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<2)
  rw [mul_sum]
  have e (t : ℕ) : 2 * ((cos (X t) - cos θ) * (G (X t) * W t)) =
      ∑ l ∈ range B, w l * (sin θ * (W t * cos ((-(l:ℝ)-1)*X t)) +
        sin (B*θ) * (W t * cos (((B:ℝ)-l)*X t))) := by
    rw [show 2 * ((cos (X t) - cos θ) * (G (X t) * W t)) =
      2 * (cos (X t) - cos θ) * G (X t) * W t by ring, E, sum_mul]
    apply sum_congr rfl
    intro l _
    ring
  simp_rw [e]
  rw [sum_comm]
  apply sum_nonneg
  intro l hl
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  apply mul_nonneg (hw' l hl)
  have hs : 0 < sin θ := by simpa [hw] using hw0
  have hb : 0 ≤ sin (B * θ) := by
    rw [show (B:ℝ)*θ = π-θ by linarith, sin_pi_sub]
    exact hs.le
  apply add_nonneg (mul_nonneg hs.le _) (mul_nonneg hb _)
  · simpa using h (-(l:ℤ)-1) (by rw [mem_range] at hl; rw [abs_le]; omega)
  · simpa using h ((B:ℤ)-l) (by rw [mem_range] at hl; rw [abs_le]; omega)

private lemma kernel_product {m : ℕ} (B Q : ℕ) (hB : 0 < B) (hQ : 0 < Q) (θ : ℝ)
    (hθ : ((B : ℝ)+1)*θ = π) (w : ℕ → ℝ) (hw : ∀ j, w j = sin (((j:ℝ)+1)*θ))
    (G : ℝ → ℝ) (hG : ∀ x, G x = (∑ j ∈ range B, w j * cos ((j:ℝ)*x)) ^ 2 +
      (∑ j ∈ range B, w j * sin ((j:ℝ)*x)) ^ 2)
    (X : Fin m → ℕ → ℝ)
    (hbase : ∀ a : Fin m → ℤ, (∀ i, |a i| ≤ (B:ℤ)) →
      0 ≤ ∑ t ∈ range Q, cos (∑ i, (a i:ℝ) * X i t))
    (S : Finset (Fin m)) (a : Fin m → ℤ) (ha : ∀ i, |a i| ≤ (B:ℤ))
    (hz : ∀ i ∈ S, a i = 0) :
    0 ≤ ∑ t ∈ range Q, (∏ i ∈ S, G (X i t)) * cos (∑ i, (a i:ℝ) * X i t) ∧
    (a = 0 → 0 < ∑ t ∈ range Q, (∏ i ∈ S, G (X i t)) * cos (∑ i, (a i:ℝ) * X i t)) := by
  induction S using Finset.induction_on generalizing a with
  | empty =>
    refine ⟨by simpa using hbase a ha, ?_⟩
    rintro rfl
    simp [hQ]
  | @insert i S hi ih =>
    let W t := ∏ j ∈ S, G (X j t)
    let Y t := ∑ j, (a j:ℝ) * X j t
    have H (k : ℤ) (hk : |k| ≤ (B:ℤ)) :
        0 ≤ ∑ t ∈ range Q, W t * cos (Y t + (k:ℝ)*X i t) := by
      obtain ⟨b, hb, he, he'⟩ := phase_shift X a ha i (hz i (mem_insert_self _ _)) k hk
      have hh := (ih b hb (fun j hj => by
        rw [he j (by rintro rfl; contradiction)]
        exact hz j (mem_insert_of_mem hj))).1
      simp_rw [he'] at hh
      exact hh
    have H' := kernel_step B Q hB θ hθ w hw G hG (X i) Y W H
    have hw0 := (kernel_sign B hB θ hθ w hw).1
    have prev := ih a ha (fun j hj => hz j (mem_insert_of_mem hj))
    simp only [prod_insert hi]
    refine ⟨le_trans (mul_nonneg hw0.le (mul_nonneg hw0.le prev.1)) H', fun e =>
      lt_of_lt_of_le (mul_pos hw0 (mul_pos hw0 (prev.2 e))) H'⟩

private lemma kernel_grid {m : ℕ} (B Q : ℕ) (hB : 0 < B) (hQ : 0 < Q) (θ : ℝ)
    (hθ : ((B : ℝ)+1)*θ = π)
    (X : Fin m → ℕ → ℝ)
    (hbase : ∀ a : Fin m → ℤ, (∀ i, |a i| ≤ (B:ℤ)) →
      0 ≤ ∑ t ∈ range Q, cos (∑ i, (a i:ℝ) * X i t)) :
    ∃ t ∈ range Q, 0 ≤ ∑ i, (cos (X i t) - cos θ) := by
  let w (j : ℕ) := sin (((j:ℝ)+1)*θ)
  let G (x : ℝ) := (∑ j ∈ range B, w j * cos ((j:ℝ)*x)) ^ 2 +
      (∑ j ∈ range B, w j * sin ((j:ℝ)*x)) ^ 2
  let P (t : ℕ) := ∏ i, G (X i t)
  have hp (t : ℕ) : 0 ≤ P t := prod_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have aux := kernel_product B Q hB hQ θ hθ w (fun _ => rfl) G (fun _ => rfl) X hbase
  have hp' : 0 < ∑ t ∈ range Q, P t := by
    simpa [P] using (aux univ 0 (by simp) (by simp)).2 rfl
  have hb (i : Fin m) : 0 ≤ ∑ t ∈ range Q, (cos (X i t) - cos θ) * P t := by
    let W t := ∏ j ∈ univ.erase i, G (X j t)
    have h (k : ℤ) (hk : |k| ≤ (B:ℤ)) :
        0 ≤ ∑ t ∈ range Q, W t * cos ((k:ℝ)*X i t) := by
      obtain ⟨b, hh, he, he'⟩ := phase_shift X 0 (by simp) i rfl k hk
      have H := (aux (univ.erase i) b hh (fun j hj => he j (ne_of_mem_erase hj))).1
      simpa [he', W] using H
    have hx (t : ℕ) : P t = G (X i t) * W t :=
      (mul_prod_erase _ (fun j => G (X j t)) (mem_univ i)).symm
    simp_rw [hx]
    exact kernel_boundary B Q hB θ hθ w (fun _ => rfl) G (fun _ => rfl) (X i) W h
  have hs : 0 ≤ ∑ t ∈ range Q, (∑ i, (cos (X i t) - cos θ)) * P t := by
    simp_rw [sum_mul]
    rw [sum_comm]
    exact sum_nonneg fun i _ => hb i
  by_contra! h
  have hh : ∃ t ∈ range Q, 0 < P t := by
    by_contra! h'
    exact hp'.not_ge (sum_nonpos h')
  obtain ⟨t, ht, hpt⟩ := hh
  exact hs.not_gt (sum_neg' (fun s hs => mul_nonpos_of_nonpos_of_nonneg (h s hs).le (hp s))
    ⟨t, ht, mul_neg_of_neg_of_pos (h t ht) hpt⟩)

private lemma dl_gap {m : ℕ} (hm : 2 ≤ m)
    (δ : ℝ) (hd : δ = 1 / ((m:ℝ) * (m + 1))) (B : ℕ)
    (hB : B = ⌊π * √m / (2 * sin (π * δ))⌋₊) :
    0 < B ∧ (m:ℝ) * (1 - cos (π / ((B:ℝ) + 1))) < 1 - cos (2 * π * δ) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hd0 : 0 < δ := by rw [hd]; positivity
  have hd1 : δ < 1 := by rw [hd, div_lt_iff₀ (by positivity)]; nlinarith
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hd0)
    (show π * δ < π by nlinarith [pi_pos])
  have hr : 1 ≤ √(m:ℝ) := by
    exact Real.one_le_sqrt.mpr (by linarith)
  constructor
  · rw [hB, Nat.floor_pos]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pi_gt_three, sin_le_one (π*δ)]
  have he : π * √m < ((B:ℝ) + 1) * (2 * sin (π * δ)) := by
    rw [← div_lt_iff₀ (by positivity), hB]
    exact Nat.lt_floor_add_one _
  have hx : π / ((B:ℝ)+1) * √m < 2 * sin (π * δ) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity), mul_comm (2 * _)]
    exact he
  have hy := pow_lt_pow_left₀ hx (by positivity) (show (2:ℕ) ≠ 0 by decide)
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hy
  rw [mul_assoc, cos_two_mul]
  have hz : 1 - (π / ((B:ℝ) + 1))^2 / 2 ≤ cos (π / ((B:ℝ) + 1)) :=
    one_sub_sq_div_two_le_cos
  nlinarith [sin_sq_add_cos_sq (π*δ), mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg m)]

private lemma grid_close {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ)
    (δ : ℝ) (hd : δ = 1 / ((m:ℝ) * (m + 1))) (θ : ℝ)
    (hgap : (m:ℝ) * (1 - cos θ) < 1 - cos (2 * π * δ))
    (h : 0 ≤ ∑ j, (cos (2 * π * x j) - cos θ)) (i : Fin m) :
    dist (x i : UnitAddCircle) 0 < δ := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  by_contra! hi
  have hsmall : 2 * π * dist (x i : UnitAddCircle) 0 ≤ π := by
    rw [dist_zero_right]
    have hn := AddCircle.norm_le_half_period 1 (x := (x i : UnitAddCircle)) one_ne_zero
    rw [abs_one] at hn
    nlinarith [pi_pos]
  have hle := cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ 2 * π * δ by rw [hd]; positivity) hsmall (by gcongr)
  rw [circle_cos] at hle
  have hb := single_le_sum (s := univ) (f := fun j => 1 - cos (2 * π * x j))
    (fun j _ => sub_nonneg.mpr (cos_le_one _)) (mem_univ i)
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h hb
  linarith

private lemma dl_transfer {m : ℕ} (hm : 2 ≤ m)
    (v u : Fin m → ℕ) (B : ℕ)
    (hB : B = ⌊π * √m / (2 * sin (π * (1 / ((m:ℝ) * (m + 1)))))⌋₊)
    (hu : ∀ a : Fin m → ℤ, (∀ i, |a i| ≤ (B:ℤ)) →
      ∑ i, a i * v i = 0 → ∑ i, a i * u i = 0)
    (s : ℝ) (hs : ∀ i, 1 / (m:ℝ) ≤ dist ((s * u i : ℝ) : UnitAddCircle) 0) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i, 1 / ((m:ℝ)+1) ≤ dist ((t * v i : ℝ) : UnitAddCircle) 0 := by
  let δ := 1 / ((m:ℝ) * (m + 1))
  let θ := π / ((B:ℝ)+1)
  let Q := B * (∑ i, v i) + 1
  let X (i : Fin m) (t : ℕ) := 2 * π * ((t:ℝ) / Q * v i - s * u i)
  obtain ⟨hb, hgap⟩ := dl_gap hm δ rfl B hB
  have he : ((B:ℝ)+1)*θ = π := by unfold θ; field_simp
  have hq : 0 < Q := by unfold Q; omega
  obtain ⟨t, _, ht⟩ := kernel_grid B Q hb hq θ he X (grid_base B v u hu s Q rfl)
  refine ⟨(t:ℝ) / Q, by positivity, fun i => ?_⟩
  have hc := grid_close hm (fun j => (t:ℝ) / Q * v j - s * u j) δ rfl θ hgap ht i
  have htri := dist_triangle (((s*u i:ℝ)) : UnitAddCircle)
    ((((t:ℝ) / Q * v i):ℝ) : UnitAddCircle) 0
  have hd : dist (((s*u i:ℝ)) : UnitAddCircle) ((((t:ℝ) / Q * v i):ℝ) : UnitAddCircle) =
      dist ((((t:ℝ) / Q * v i - s * u i):ℝ) : UnitAddCircle) 0 := by
    rw [dist_comm, dist_eq_norm, ← QuotientAddGroup.mk_sub, dist_zero_right]
  rw [hd] at htri
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have heq : δ + 1 / ((m:ℝ)+1) = 1 / (m:ℝ) := by
    unfold δ
    field_simp
    <;> ring
  linarith [hs i]

/-- Both cutoffs are available, so only relations up to their minimum are needed. -/
private theorem shorter_transfer {m : ℕ} (hm : 2 ≤ m)
    (v u : Fin m → ℕ) (b B D : ℕ)
    (hB : B = b*(m*(m+1)-1)) (hgap : m*(B+1) < 4^b)
    (hD : D = ⌊π * √m / (2 * sin (π * (1 / ((m:ℝ) * (m + 1)))))⌋₊)
    (hu : ∀ a : Fin m → ℤ, (∀ i, |a i| ≤ (↑(min D B):ℤ)) →
      ∑ i, a i * v i = 0 → ∑ i, a i * u i = 0)
    (s : ℝ) (hs : ∀ i, 1 / (m:ℝ) ≤ dist ((s * u i : ℝ) : UnitAddCircle) 0) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i, 1 / ((m:ℝ)+1) ≤ dist ((t * v i : ℝ) : UnitAddCircle) 0 := by
  rcases le_total D B with h|h
  · rw [min_eq_left h] at hu
    exact dl_transfer hm v u D hD hu s hs
  rw [min_eq_right h] at hu
  obtain ⟨t,ht,H⟩ := signed_transfer hm v u b B hB hgap hu s hs
  exact ⟨t,ht,fun i => (H i).le⟩

private lemma collision {m : ℕ} (v : Fin m → ℕ) (hv : ∀ i, 0 < v i)
    (q : Fin m → ℤ) (hne : ∃ i j, q i * v j ≠ q j * v i) :
    ∃ u : Fin m → ℕ, (∀ k, 0 < u k) ∧ (∃ i j, i ≠ j ∧ u i = u j) ∧
      ∀ a : Fin m → ℤ, ∑ k, a k * v k = 0 → ∑ k, a k * q k = 0 →
        ∑ k, a k * u k = 0 := by
  obtain ⟨x, y, hxy⟩ := hne
  let f (k : Fin m) : ℚ := q k / (v k : ℚ)
  have hc (i j : Fin m) : f i ≤ f j ↔ q i * v j ≤ q j * v i := by
    unfold f
    rw [div_le_div_iff₀ (by exact_mod_cast hv i) (by exact_mod_cast hv j)]
    norm_cast
  have hn : (univ : Finset (Fin m)).Nonempty := ⟨x, mem_univ x⟩
  obtain ⟨i, _, hi⟩ := exists_min_image univ f hn
  obtain ⟨j, _, hj⟩ := exists_max_image univ f hn
  have hlt : f i < f j := by
    by_contra! h
    have he (r s : Fin m) := (hc r s).mp
      ((hj r (mem_univ r)).trans (h.trans (hi s (mem_univ s))))
    exact hxy (le_antisymm (he x y) (he y x))
  let A := q j - q i
  let C := (v i : ℤ) - v j
  let z k := A * v k + C * q k
  have hz (k : Fin m) : 0 < z k := by
    have h₁ := (hc i k).mp (hi k (mem_univ k))
    have h₂ := (hc k j).mp (hj k (mem_univ k))
    rcases (hi k (mem_univ k)).eq_or_lt with he|he
    · have h₃ := mt (hc j k).mpr (not_le.mpr (he ▸ hlt : f k < f j))
      dsimp [z, A, C]
      linarith
    · have h₃ := mt (hc k i).mpr (not_le.mpr he)
      dsimp [z, A, C]
      linarith
  refine ⟨fun k => (z k).toNat, fun k => by
      have h : (0:ℤ) < ((z k).toNat : ℤ) := by rw [Int.toNat_of_nonneg (hz k).le]; exact hz k
      exact_mod_cast h,
    ⟨i, j, fun hij => hlt.ne (congrArg f hij), ?_⟩, ?_⟩
  · apply congrArg Int.toNat
    dsimp [z, A, C]
    ring
  intro a ha hb
  calc
    _ = ∑ k, (A * (a k * v k) + C * (a k * q k)) := by
      apply sum_congr rfl
      intro k _
      rw [Int.toNat_of_nonneg (hz k).le]
      unfold z
      ring
    _ = 0 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, ha, hb]; ring

private lemma shrink_image {m : ℕ} (hm : 2 ≤ m)
    (ih : ∀ n : ℕ, n < m → 1 ≤ n → ∀ w : Fin n → ℕ, (∀ i, 0 < w i) →
      StrictMono w → ∃ t : ℝ, 0 ≤ t ∧ ∀ i,
        1 / ((n:ℝ)+1) ≤ dist ((t * w i : ℝ) : UnitAddCircle) 0)
    (u : Fin m → ℕ) (hu : ∀ k, 0 < u k)
    (hc : ∃ i j, i ≠ j ∧ u i = u j) :
    ∃ s : ℝ, ∀ i, 1 / (m:ℝ) ≤ dist ((s * u i : ℝ) : UnitAddCircle) 0 := by
  let S := univ.image u
  obtain ⟨i,j,hij,he⟩ := hc
  have hcard : S.card < m := by
    rw [← show (univ : Finset (Fin m)).card = m by simp]
    apply lt_of_le_of_ne card_image_le
    exact fun h => hij (card_image_iff.mp h (mem_univ i) (mem_univ j) he)
  have hpos : 1 ≤ S.card := card_pos.mpr ⟨u i, mem_image_of_mem u (mem_univ i)⟩
  let w := S.orderEmbOfFin rfl
  have hw (k : Fin S.card) : 0 < w k := by
    obtain ⟨l,_,hl⟩ := mem_image.mp (orderEmbOfFin_mem S rfl k)
    change u l = w k at hl
    rw [← hl]
    exact hu l
  obtain ⟨s,_,hs⟩ := ih S.card hcard hpos w hw w.strictMono
  refine ⟨s, fun k => ?_⟩
  have hh : u k ∈ Set.range w := by
    rw [show Set.range w = (S:Set ℕ) from range_orderEmbOfFin S rfl]
    exact mem_image_of_mem u (mem_univ k)
  obtain ⟨l,hl⟩ := hh
  rw [← hl]
  exact le_trans (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast (show S.card + 1 ≤ m by omega))) (hs l)

private theorem rank_at_min {m : ℕ} (hm : 2 ≤ m)
    (ih : ∀ n : ℕ, n < m → 1 ≤ n → ∀ w : Fin n → ℕ, (∀ i, 0 < w i) →
      StrictMono w → ∃ t : ℝ, 0 ≤ t ∧ ∀ i,
        1 / ((n:ℝ)+1) ≤ dist ((t * w i : ℝ) : UnitAddCircle) 0)
    (v : Fin m → ℕ) (hv : ∀ i, 0 < v i)
    (bad : ∀ t : ℝ, ∃ i, dist ((t*v i:ℝ):UnitAddCircle) 0 < 1 / ((m:ℝ)+1))
    (b B D : ℕ) (hB : B = b*(m*(m+1)-1)) (hgap : m*(B+1) < 4^b)
    (hD : D = ⌊π * √m / (2 * sin (π * (1 / ((m:ℝ) * (m + 1)))))⌋₊)
    (q : Fin m → ℤ)
    (hq : ∀ a : Fin m → ℤ, (∀ i, |a i| ≤ (↑(min D B):ℤ)) →
      ∑ i, a i * v i = 0 → ∑ i, a i * q i = 0) :
    ∀ i j, q i * v j = q j * v i := by
  by_contra! h
  obtain ⟨u,hu,hc,he⟩ := collision v hv q h
  obtain ⟨s,hs⟩ := shrink_image hm ih u hu hc
  obtain ⟨t,_,ht⟩ := shorter_transfer hm v u b B D hB hgap hD
    (fun a ha hzero => he a hzero (hq a ha hzero)) s hs
  obtain ⟨i,hi⟩ := bad t
  exact hi.not_ge (ht i)

private theorem minimal_plateau {m q : ℕ} (hq : 0 < q)
    (ih : ∀ n : ℕ, n < m → 1 ≤ n → ∀ w : Fin n → ℕ, (∀ i, 0 < w i) →
      StrictMono w → ∃ t : ℝ, 0 ≤ t ∧ ∀ i,
        1 / ((n:ℝ)+1) ≤ dist ((t * w i : ℝ) : UnitAddCircle) 0)
    (v : Fin m → ℕ) (hv : ∀ i, 0 < v i) (mono : StrictMono v)
    (S : Finset (Fin m)) (h₁ : 1 ≤ Sᶜ.card) (h₂ : Sᶜ.card < m)
    (a V T : ℝ) (hV : 0 < V) (hT : 0 < T)
    (hTV : a+T*V ≤ 1/((Sᶜ.card:ℝ)+1))
    (bad : ∀ t : ℝ, ∃ i, dist ((t*v i:ℝ):UnitAddCircle) 0 < a)
    (hdiv : ∀ i ∉ S, q ∣ v i) (hvV : ∀ i ∉ S, (v i:ℝ) ≤ V)
    (h : Fin m → ℕ) (eh : ∀ i, h i = q / Nat.gcd q (v i)) :
    (∃ t₀ R : ℝ, T < R ∧ ∀ t ∈ Set.Icc (t₀-R) (t₀+R), ∀ r : Fin q, ∃ i ∈ S,
      dist (((t+(r.val:ℝ)/q)*v i : ℝ) : UnitAddCircle) 0 < a) ∧
    (1 ≤ ∑ i ∈ S, let L := 2*a*h i
                   let u := Int.fract L
                   let w := Int.fract ((h i:ℝ)*v i*(2*T))
                   min ((⌈L⌉:ℝ)/h i) (2*a+(min u w-u*w)/(2*T*(h i:ℝ)^2*v i))) ∧
    ((∀ i ∈ S, 2*a*h i ≤ 1) → (∑ i ∈ S, (1:ℝ)/h i ≤ 1) → ∀ i ∈ S, T*v i < a) := by
  let w := Sᶜ.orderEmbOfFin rfl
  obtain ⟨t,_,ht⟩ := ih _ h₂ h₁ (fun i => v (w i)) (fun _ => hv _) (mono.comp w.strictMono)
  have he (i) (hi : i ∉ S) : (v i:ℝ) ≤ V ∧ a+T*V ≤ dist ((t*v i:ℝ):UnitAddCircle) 0 := by
    refine ⟨hvV i hi, hTV.trans ?_⟩
    have H : i ∈ Set.range w := by
      rw [show Set.range w = (↑(Sᶜ : Finset (Fin m)) : Set (Fin m)) from range_orderEmbOfFin Sᶜ rfl]
      exact mem_compl.mpr hi
    obtain ⟨j,rfl⟩ := H
    exact ht j
  obtain ⟨hR,H⟩ := first_failure_bound hq v hv S a t V T hV hT bad hdiv he h eh
  exact ⟨⟨t,hR⟩,H⟩

private lemma interval_cover {m : ℕ} (v : Fin m → ℕ) (hv : ∀ i, 0 < v i)
    (S : Finset (Fin m)) (δ a b : ℝ) (hd : 0 < δ) (hd' : 2*δ ≤ 1) (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, ∃ i ∈ S, dist ((t * v i : ℝ) : UnitAddCircle) 0 < δ) :
    b - a ≤ ∑ i ∈ S, 2 * δ * (b - a + 1 / (v i:ℝ)) := by
  let c (p : S × ℤ) := {t : Set.Icc a b | |(t:ℝ) * v p.1 - p.2| < δ}
  have hc : ∀ p, IsOpen (c p) := by
    intro p
    exact isOpen_lt (by fun_prop) continuous_const
  have hh : Set.univ ⊆ ⋃ p, c p := by
    intro t _
    obtain ⟨i,hi,ht⟩ := h t t.property
    rw [dist_zero_right, AddCircle.norm_eq] at ht
    simp only [inv_one, one_mul, mul_one] at ht
    exact Set.mem_iUnion.mpr ⟨(⟨i,hi⟩, round ((t:ℝ) * v i)),ht⟩
  let F (x : ℝ) := 2*δ*⌊x⌋ + min (2*δ) (x - ⌊x⌋)
  have fmono : Monotone F := by
    intro x y hxy
    have h₁ := Int.floor_mono hxy
    rcases h₁.eq_or_lt with he|hl
    · unfold F
      rw [he]
      gcongr
    have h₂ : (⌊x⌋:ℝ)+1 ≤ ⌊y⌋ := by exact_mod_cast (show ⌊x⌋+1 ≤ ⌊y⌋ by omega)
    have h₃ : 0 ≤ min (2*δ) (y-⌊y⌋) := le_min (by positivity) (sub_nonneg.mpr (Int.floor_le y))
    unfold F
    nlinarith [min_le_left (2*δ) (x-⌊x⌋)]
  have ferr (x : ℝ) : 2*δ*x ≤ F x ∧ F x ≤ 2*δ*x + 2*δ := by
    have h₁ := Int.floor_le x
    have h₂ := Int.lt_floor_add_one x
    unfold F
    constructor
    · rcases min_choice (2*δ) (x - ⌊x⌋) with e | e <;> rw [e] <;> nlinarith
    · nlinarith [min_le_left (2*δ) (x-⌊x⌋)]
  have fstep (x : ℝ) (z : ℤ) (hx : |x - z| < δ) :
      F (x+δ) = 2*δ*z + (x+δ-z) := by
    rw [abs_lt] at hx
    unfold F
    rw [Int.floor_eq_iff.mpr (show (z:ℝ) ≤ x+δ ∧ x+δ < z+1 by constructor <;> linarith),
      min_eq_right (by linarith : x+δ-z ≤ 2*δ)]
  let A (t : ℝ) (i : Fin m) := F (t * v i + δ) / v i
  have hp (i : Fin m) : (0:ℝ) < v i := by exact_mod_cast hv i
  obtain ⟨t, h₀, hmono, ⟨N, hN⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc hab hc hh
  have step (n : ℕ) : (t (n+1):ℝ) - t n ≤
      (∑ i ∈ S, A (t (n+1)) i) - ∑ i ∈ S, A (t n) i := by
    have hle : t n ≤ t (n+1) := hmono (Nat.le_succ n)
    obtain ⟨⟨i,z⟩, hi⟩ := ht n
    have h₁ := hi (Set.left_mem_Icc.mpr hle)
    have h₂ := hi (Set.right_mem_Icc.mpr hle)
    rw [← sum_sub_distrib]
    apply le_trans _ (single_le_sum (f := fun j => A (t (n+1)) j - A (t n) j) _ i.property)
    · dsimp [A]
      rw [fstep _ z h₁, fstep _ z h₂]
      have := hp i
      field_simp
      <;> linarith
    · intro j _
      apply sub_nonneg.mpr
      exact div_le_div_of_nonneg_right (fmono (add_le_add_left
        (mul_le_mul_of_nonneg_right (show (t n:ℝ) ≤ t (n+1) from hle) (hp j).le) _)) (hp j).le
  have hsum := sum_le_sum (s := range N) (fun n _ => step n)
  rw [sum_range_sub (fun n => (t n:ℝ)), sum_range_sub (fun n => ∑ i ∈ S, A (t n) i),
    h₀, hN N le_rfl, ← sum_sub_distrib] at hsum
  apply hsum.trans
  apply sum_le_sum
  intro i _
  dsimp [A]
  rw [← sub_div, div_le_iff₀ (hp i)]
  have hz : (1 / (v i:ℝ)) * v i = 1 := one_div_mul_cancel (hp i).ne'
  linear_combination (ferr (b * v i + δ)).2 + (ferr (a * v i + δ)).1 - 2*δ * hz

private lemma spread_rec {m : ℕ} (hm : 2 ≤ m)
    (ih : ∀ n : ℕ, n < m → 1 ≤ n → ∀ w : Fin n → ℕ, (∀ i, 0 < w i) →
      StrictMono w → ∃ t : ℝ, 0 ≤ t ∧ ∀ i,
        1 / ((n:ℝ)+1) ≤ dist ((t * w i : ℝ) : UnitAddCircle) 0)
    (v : Fin m → ℕ) (hv : ∀ i, 0 < v i) (hmono : StrictMono v)
    (bad : ∀ t : ℝ, ∃ i, dist ((t * v i : ℝ) : UnitAddCircle) 0 < 1 / ((m:ℝ)+1))
    (k : ℕ) (hk : 1 ≤ k) (hk' : 2 * k < m + 1)
    (f : ℕ → Fin m) (hf : ∀ i, (f i).val = m - 1 - i)
    (N : ℝ) (hN : N = (m:ℝ)+1) :
    (k:ℝ) * (N-2*k) * (1 / (v (f k):ℝ)) ≤
      N * (N-k) * ∑ j ∈ range k, 1 / (v (f j):ℝ) := by
  let w (i : Fin (m-k)) := v ⟨i.val, by omega⟩
  have hw : StrictMono w := by
    intro i j hij
    exact hmono (show (⟨i.val, by omega⟩:Fin m) < ⟨j.val, by omega⟩ from hij)
  obtain ⟨s,_,hs⟩ := ih (m-k) (by omega) (by omega) w (fun _ => hv _) hw
  have he : N - k = ((m-k:ℕ):ℝ) + 1 := by rw [hN,Nat.cast_sub (by omega : k ≤ m)]; ring
  have h₀ : 0 < N := by rw [hN]; positivity
  have h₁ : 0 < N - k := by rw [he]; positivity
  have h₂ : (0:ℝ) < k := by exact_mod_cast hk
  have hp (i : Fin m) : (0:ℝ) < v i := by exact_mod_cast hv i
  let D := 1 / (v (f k):ℝ)
  let T := (k:ℝ) * D / (N * (N - k))
  have hD : 0 < D := one_div_pos.mpr (hp _)
  have ht : 0 < T := by unfold T; positivity
  let S := (range k).image f
  have inj : Set.InjOn f (↑(range k) : Set ℕ) := by
    intro a ha b hb e
    have := congrArg Fin.val e
    rw [hf,hf] at this
    simp only [mem_coe,mem_range] at ha hb
    omega
  have hh : ∀ t ∈ Set.Icc (s-T) (s+T), ∃ i ∈ S,
      dist ((t*v i:ℝ) : UnitAddCircle) 0 < 1 / N := by
    intro t ht'
    obtain ⟨i,hi⟩ := bad t
    rw [← hN] at hi
    refine ⟨i,?_,hi⟩
    by_contra hn
    have hfast : i.val < m-k := by
      by_contra! h
      apply hn
      refine mem_image.mpr ⟨m-1-i.val,mem_range.mpr (by omega),Fin.ext ?_⟩
      rw [hf]
      omega
    have hle : i ≤ f k := by rw [Fin.le_def, hf]; omega
    have hgap := hs ⟨i.val,hfast⟩
    change 1 / (((m-k:ℕ):ℝ)+1) ≤ dist ((s*v i:ℝ):UnitAddCircle) 0 at hgap
    rw [← he] at hgap
    have hl := dist_move s t (v i)
    rw [abs_of_pos (hp i)] at hl
    have hst : |s-t| ≤ T := abs_le.mpr ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
    have hlim : |s-t| * v i ≤ T * v (f k) :=
      mul_le_mul hst (by exact_mod_cast hmono.monotone hle) (hp _).le ht.le
    have heq : T * v (f k) + 1 / N = 1 / (N - k) := by
      unfold T D
      have := hp (f k)
      field_simp
      <;> ring
    linarith [dist_triangle (((s*v i:ℝ)):UnitAddCircle) (((t*v i:ℝ)):UnitAddCircle) 0]
  have hi := interval_cover v hv S (1/N) (s-T) (s+T) (by positivity)
    (by rw [← mul_div_assoc, div_le_iff₀ h₀, hN]; have : (2:ℝ) ≤ m := by exact_mod_cast hm
        linarith) (by linarith) hh
  unfold S at hi
  rw [sum_image inj, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hi
  rw [show s + T - (s-T) = 2*T by ring] at hi
  have ht' : T * (N * (N - k)) = k * D := div_mul_cancel₀ _ (by positivity)
  change (k:ℝ) * (N-2*k) * D ≤ _
  rw [show 2*(1/N) = 2/N by ring, div_mul_eq_mul_div,
    le_div_iff₀ h₀] at hi
  have hmul := mul_le_mul_of_nonneg_right hi (mul_pos h₀ h₁).le
  linear_combination hmul / 2 - (N-2*k) * ht'

private lemma binom_term (L t : ℕ) (ht : t ≤ L) (x : ℝ) (hx : 0 ≤ x) :
    (L.choose t : ℝ) * x^t ≤ (1+x)^L := by
  rw [add_comm, add_pow]
  simpa [mul_comm] using single_le_sum (f := fun i => x^i * (1:ℝ)^(L-i) * L.choose i)
    (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le ht))

private lemma binom_major (L t : ℕ) (ht : t ≤ L) :
    ((L+1+t).choose t : ℝ) * L.choose t ≤ 2 * (1+√2)^(2*L) := by
  let x := √2 / 2
  let y := 1 + √2
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hs : (√2)^2 = (2:ℝ) := sq_sqrt (by norm_num)
  have he : x*y = 1+x := by unfold x y; nlinarith
  have he' : (1+x)*(1+y) = y^2 := by unfold x y; nlinarith
  have h₁ := binom_term (L+1+t) t (by omega) x hx.le
  have h₂ := binom_term L t ht y hy.le
  apply le_of_mul_le_mul_right _ (show 0 < x^t*y^t by positivity)
  calc
    _ = ((↑((L+1+t).choose t):ℝ)*x^t) * ((L.choose t:ℝ)*y^t) := by ring
    _ ≤ (1+x)^(L+1+t) * (1+y)^L := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ = (1+x) * y^(2*L) * (x^t*y^t) := by
      rw [← mul_pow, he, pow_mul, ← he', mul_pow, pow_add, pow_succ]
      ring
    _ ≤ _ := by
      change _ ≤ 2 * y^(2*L) * _
      have hx' : 1 + x ≤ 2 := by unfold x; nlinarith
      gcongr

private lemma spread_binomial (t L : ℕ) (N : ℝ)
    (ht : 2 * (t:ℝ) + 1 ≤ N) (hL : N^2 ≤ 2 * ((L:ℝ)+1)^2) (htL : t ≤ L)
    (S : ℕ → ℝ) (hs : ∀ i, 0 ≤ S i)
    (hrec : ∀ i < t, ((i:ℝ)+1) * (N-2*(i+1:ℝ)) * S (i+1) ≤
      (N^2-2*(i+1:ℝ)^2) * S i) :
    S t ≤ ((t:ℝ)+1) * S 0 * (((L+1+t).choose t:ℝ) * L.choose t) := by
  let W (k : ℕ) := ((t:ℝ)+1-k) * t.choose k
  let C (k : ℕ) : ℝ := ((L+1+k).choose k:ℝ) * L.choose k
  suffices hh : ∀ k ≤ t, W k * S k ≤ ((t:ℝ)+1) * S 0 * C k by
    simpa [W,C] using hh t le_rfl
  intro k hk
  induction k with
  | zero => simp [W,C]
  | succ k ih =>
    have hk' : (k:ℝ)+1 ≤ t := by exact_mod_cast hk
    have hl : (k:ℝ) < L := by exact_mod_cast (show k < L by omega)
    have h₁ : W (k+1) * ((k:ℝ)+1) ≤ W k * ((N - 2*(k+1:ℝ))/2) := by
      have hw : (t.choose (k+1):ℝ) * ((k:ℝ)+1) = t.choose k * ((t:ℝ)-k) := by
        have h := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq t k)
        push_cast [Nat.cast_sub (show k ≤ t by omega)] at h
        exact h
      dsimp [W]
      push_cast
      rw [mul_assoc, hw]
      have haux : ((t:ℝ)-k)*((t:ℝ)-k) ≤ ((t:ℝ)+1-k)*((N-2*(k+1:ℝ))/2) := by
        nlinarith [mul_nonneg (show 0 ≤ (t:ℝ)+1-k by linarith)
          (show 0 ≤ N-(2*(t:ℝ)+1) by linarith)]
      linear_combination (t.choose k:ℝ) * haux
    have h₂ : C (k+1) * ((k:ℝ)+1)^2 =
        C k * (((L:ℝ)+1)^2 - ((k:ℝ)+1)^2) := by
      have hw : (L.choose (k+1):ℝ) * ((k:ℝ)+1) = L.choose k * ((L:ℝ)-k) := by
        have h := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq L k)
        push_cast [Nat.cast_sub (show k ≤ L by omega)] at h
        exact h
      have hu : (↑((L+1+(k+1)).choose (k+1)):ℝ) * ((k:ℝ)+1) =
          ((L:ℝ)+1+k+1) * (L+1+k).choose k := by
        rw [← Nat.add_assoc]
        exact_mod_cast (Nat.add_one_mul_choose_eq (L+1+k) k).symm
      dsimp [C]
      rw [show (↑((L+1+(k+1)).choose (k+1)):ℝ) * L.choose (k+1) * ((k:ℝ)+1)^2 =
          ((↑((L+1+(k+1)).choose (k+1)):ℝ) * ((k:ℝ)+1)) * (L.choose (k+1) * ((k:ℝ)+1)) by ring,
        hu, hw]
      ring
    have h₃ : ((k:ℝ)+1) * ((N-2*(k+1:ℝ))/2) * S (k+1) ≤
        S k * (((L:ℝ)+1)^2-((k:ℝ)+1)^2) := by
      have := hs k
      linear_combination (hrec k hk) / 2 + S k * hL / 2
    have hw : 0 ≤ W k := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hd : 0 ≤ ((L:ℝ)+1)^2-((k:ℝ)+1)^2 := by nlinarith
    apply le_of_mul_le_mul_right _ (show 0 < ((k:ℝ)+1)^2 by positivity)
    rw [mul_assoc (((t:ℝ)+1) * S 0), h₂]
    have := hs (k+1)
    linear_combination (((k:ℝ)+1) * S (k+1)) * h₁ + W k * h₃ +
      (((L:ℝ)+1)^2-((k:ℝ)+1)^2) * ih (by omega)

private lemma spread_closed {m : ℕ} (hm : 2 ≤ m)
    (D : ℕ → ℝ) (hd : ∀ i, 0 < D i)
    (hrec : ∀ k : ℕ, 1 ≤ k → 2*k < m+1 →
      (k:ℝ) * (m+1-2*k:ℝ) * D k ≤
      ((m:ℝ)+1) * (m+1-k:ℝ) * ∑ j ∈ range k, D j) :
    D (m/2) ≤ 2 * ((m:ℝ)+1) * (1+√2)^(√2*((m:ℝ)+1)) * D 0 := by
  let t := m/2
  let N := (m:ℝ)+1
  let L := ⌊√2*N/2⌋₊
  let S k := ∑ j ∈ range (k+1), D j
  have ht : 2 * (t:ℝ)+1 ≤ N := by
    unfold N
    exact_mod_cast (show 2*t+1 ≤ m+1 by unfold t; omega)
  have hn : 0 < N := by unfold N; positivity
  have hs : ∀ i, 0 ≤ S i := fun i => sum_nonneg (fun j _ => (hd j).le)
  have hL : √2*N/2 < (L:ℝ)+1 := Nat.lt_floor_add_one _
  have hL' : N^2 ≤ 2*((L:ℝ)+1)^2 := by
    have := pow_lt_pow_left₀ hL (by positivity) (show (2:ℕ) ≠ 0 by decide)
    rw [div_pow, mul_pow, sq_sqrt (by norm_num)] at this
    linarith
  have htL : t ≤ L := by
    apply Nat.le_floor
    have hrt : 1 ≤ √(2:ℝ) := one_le_sqrt.mpr (by norm_num)
    nlinarith
  have hrec' (i : ℕ) (hi : i < t) : ((i:ℝ)+1) * (N-2*(i+1:ℝ)) * S (i+1) ≤
      (N^2-2*(i+1:ℝ)^2) * S i := by
    have hh := hrec (i+1) (by omega) (by dsimp [t] at hi; omega)
    push_cast at hh
    dsimp [N,S]
    rw [sum_range_succ _ (i+1)]
    linear_combination hh
  have hpow : (1+√2)^(2*L) ≤ (1+√2)^(√2*N) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by simp)
    have hle : (L:ℝ) ≤ √2*N/2 := Nat.floor_le (by positivity)
    push_cast
    linarith
  have hw : (t:ℝ)+1 ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have hS0 : S 0 = D 0 := by simp [S]
  calc
    _ ≤ S t := single_le_sum (f := D) (fun j _ => (hd j).le) (mem_range.mpr (by omega : t < t+1))
    _ ≤ _ := spread_binomial t L N ht hL' htL S hs hrec'
    _ ≤ N * S 0 * (2 * (1+√2)^(√2*N)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hw (hs _))
        ((binom_major L t htL).trans (mul_le_mul_of_nonneg_left hpow (by norm_num)))
        (by positivity) (mul_nonneg hn.le (hs _))
    _ = _ := by rw [hS0]; unfold N; ring

private lemma height_cutoff {m : ℕ} (hm : 2 ≤ m)
    (B : ℕ) (hb : B = ⌊π * √m / (2 * sin (π * (1 / ((m:ℝ) * (m + 1)))))⌋₊) :
    2 * (B:ℝ) < ((m:ℝ)+1)^2 * √((m:ℝ)+1) := by
  let N := (m:ℝ)+1
  let x := π * (1 / ((m:ℝ) * N))
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hn : 3 ≤ N := by unfold N; linarith
  have hn' : 0 < N := by linarith
  have hx : 0 < x := by unfold x; positivity
  have hxN : x * (m * N) = π := by unfold x; field_simp
  have hx' : x^2 * N < 6 := by
    have hh : π^2 < 6 * (m:ℝ)^2 * N := by
      have hh' : 4 ≤ (m:ℝ)^2 := by nlinarith
      nlinarith [pi_lt_four, pi_pos, mul_le_mul_of_nonneg_right hh' hn'.le]
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (m:ℝ)^2 * N by positivity)
    rw [← hxN, mul_pow, mul_pow] at hh
    linarith
  have hs : π < N^2 * sin x := by
    have h₀ : (m:ℝ) = N-1 := by unfold N; ring
    have hh : π = x * ((N-1) * N) := by rw [← h₀, hxN]
    linear_combination N^2 * sin_ge_sub_cube hx.le + (x*N/6) * hx' + hh
  have hp : 0 < sin x := pos_of_mul_pos_right (pi_pos.trans hs) (by positivity)
  have he : π * √m / (2 * sin x) < N^2 * √N / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    calc
      _ ≤ π * √N := by gcongr; unfold N; linarith
      _ < N^2 * sin x * √N := mul_lt_mul_of_pos_right hs (by positivity)
      _ = _ := by ring
  have hl : (B:ℝ) ≤ π * √m / (2 * sin x) := by
    rw [hb]
    exact Nat.floor_le (show 0 ≤ π * √m / (2 * sin x) by positivity)
  change 2 * (B:ℝ) < N^2 * √N
  linarith

end

private lemma integer_induction (h₁ : H1) (h₂ : H2) :
    ∀ m : ℕ, 1 ≤ m → ∀ v : Fin m → ℕ, (∀ i, 0 < v i) → StrictMono v →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i, 1 / ((m:ℝ)+1) ≤ dist ((t * v i : ℝ) : UnitAddCircle) 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm v hv hmono
    by_cases small : m ≤ 12
    · exact h₁ m hm small v hv hmono
    have hm' : 2 ≤ m := by omega
    by_contra hn
    have bad : ∀ t : ℝ, ∃ i, dist ((t * v i : ℝ) : UnitAddCircle) 0 < 1 / ((m:ℝ)+1) := by
      intro t
      by_contra! h
      refine hn ⟨|t|, abs_nonneg _, fun i => ?_⟩
      rcases le_total 0 t with ht|ht
      · rw [abs_of_nonneg ht]
        exact h i
      rw [abs_of_nonpos ht, neg_mul, QuotientAddGroup.mk_neg, dist_zero_right, norm_neg,
        ← dist_zero_right]
      exact h i
    let B := ⌊π * √m / (2 * sin (π * (1 / ((m:ℝ) * (m + 1)))))⌋₊
    let f (i : ℕ) : Fin m := ⟨m - 1 - i, by omega⟩
    have hrec := fun k hk hk' => spread_rec hm' ih v hv hmono bad k hk hk' f
      (fun _ => rfl) ((m:ℝ)+1) rfl
    apply hn
    refine h₂ m (by omega) v hv hmono ih ?_ B rfl (height_cutoff hm' B rfl) ?_ f (fun _ => rfl)
      hrec ?_
    · intro hb
      refine ⟨?_, ?_⟩
      · intro b B' D hB' hgap hD q hq
        exact rank_at_min hm' ih v hv hb b B' D hB' hgap hD q hq
      · intro a ha q hq S hS₁ hS₂ V T hV hT hTV hdiv hvV h eh
        subst ha
        exact minimal_plateau hq ih v hv hmono S hS₁ hS₂ _ V T hV hT hTV hb hdiv hvV h eh
    · intro q hq
      by_contra! h
      obtain ⟨u,hu,hc,he⟩ := collision v hv q h
      obtain ⟨s,hs⟩ := shrink_image hm' ih u hu hc
      exact hn (dl_transfer hm' v u B rfl (fun a ha h₀ => he a h₀ (hq a ha h₀)) s hs)
    · have hp (i : ℕ) : (0:ℝ) < v (f i) := by exact_mod_cast hv (f i)
      have hh := spread_closed hm' (fun i => 1 / (v (f i):ℝ))
        (fun i => one_div_pos.mpr (hp i)) hrec
      have ha := hp 0
      have hb := hp (m/2)
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hb ha, one_mul] at hh
      exact hh

private lemma all_runners (h₁ : H1) (h₂ : H2) :
    ∀ (n : ℕ) (speed : Fin n ↪ ℝ) (r : Fin n),
      ∃ t : ℝ, t ≥ 0 ∧ ∀ r2 : Fin n, r2 ≠ r →
        dist (t * speed r : UnitAddCircle) (t * speed r2) ≥ 1 / (n : ℝ) := by
  apply lrc_reduction_to_pos_strictMono
  intro k hk v hv hmono
  refine real_to_nat_lrc k hk v hv hmono ?_
  intro m hm _ w hw hmw
  simpa only [Nat.cast_add, Nat.cast_one, ge_iff_le] using integer_induction h₁ h₂ m hm w hw hmw

theorem main : H1 → H2 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R3.H1 := by
  intro h₁ h₂ n speed lonely lonely_def r _
  obtain ⟨t, ht, hd⟩ := all_runners h₁ h₂ n speed r
  exact ⟨t, ht, (lonely_def r t).mpr hd⟩

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R3_H1_R2
