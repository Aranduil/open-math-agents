import OMAStatements.S_mse_2378141
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Completion

open OMA.S_mse_2378141
open MeasureTheory Filter ENNReal

namespace OMA.P_mse_2378141

section MeasurableField

variable {𝕜 : Type} [RCLike 𝕜] {X : Type} [MeasurableSpace X] {H : X → Type}
  [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace 𝕜 (H x)]

noncomputable def gsOrtho (u : ℕ → ∀ x, H x) (x : X) (n : ℕ) : H x :=
  InnerProductSpace.gramSchmidt 𝕜 (fun m => u m x) n

noncomputable def gsNormed (u : ℕ → ∀ x, H x) (x : X) (n : ℕ) : H x :=
  InnerProductSpace.gramSchmidtNormed 𝕜 (fun m => u m x) n

lemma gsNormed_def (u : ℕ → ∀ x, H x) (x : X) (n : ℕ) :
    gsNormed (𝕜 := 𝕜) u x n = (‖gsOrtho (𝕜 := 𝕜) u x n‖ : 𝕜)⁻¹ • gsOrtho (𝕜 := 𝕜) u x n :=
  rfl

lemma gsOrtho_orthogonal (u : ℕ → ∀ x, H x) (x : X) {a b : ℕ} (hab : a ≠ b) :
    inner 𝕜 (gsOrtho (𝕜 := 𝕜) u x a) (gsOrtho (𝕜 := 𝕜) u x b) = 0 :=
  InnerProductSpace.gramSchmidt_orthogonal 𝕜 (fun m => u m x) hab

lemma gsNormed_orthogonal (u : ℕ → ∀ x, H x) (x : X) {a b : ℕ} (hab : a ≠ b) :
    inner 𝕜 (gsNormed (𝕜 := 𝕜) u x a) (gsNormed (𝕜 := 𝕜) u x b) = 0 := by
  simp only [gsNormed_def, inner_smul_left, inner_smul_right,
    gsOrtho_orthogonal (𝕜 := 𝕜) u x hab, mul_zero]

lemma gsNormed_norm_sq_eq (u : ℕ → ∀ x, H x) (x : X) (n : ℕ)
    (h : gsNormed (𝕜 := 𝕜) u x n ≠ 0) :
    inner 𝕜 (gsNormed (𝕜 := 𝕜) u x n) (gsNormed (𝕜 := 𝕜) u x n) = 1 := by
  have hnorm : ‖gsNormed (𝕜 := 𝕜) u x n‖ = 1 :=
    InnerProductSpace.gramSchmidtNormed_unit_length' h
  rw [inner_self_eq_norm_sq_to_K, hnorm]
  simp

lemma starProjection_gsOrtho_eq_gsNormed (u : ℕ → ∀ x, H x) (x : X) (i : ℕ) (v : H x) :
    (Submodule.span 𝕜 {gsOrtho (𝕜 := 𝕜) u x i}).starProjection v =
      inner 𝕜 (gsNormed (𝕜 := 𝕜) u x i) v • gsNormed (𝕜 := 𝕜) u x i := by
  rw [Submodule.starProjection_singleton]
  by_cases h0 : gsOrtho (𝕜 := 𝕜) u x i = 0
  · have hn0 : gsNormed (𝕜 := 𝕜) u x i = 0 := by
      simp [gsNormed_def, h0]
    simp [h0, hn0]
  · have hnorm : ‖gsOrtho (𝕜 := 𝕜) u x i‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hnormK : (‖gsOrtho (𝕜 := 𝕜) u x i‖ : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr hnorm
    rw [gsNormed_def, inner_smul_left, smul_smul]
    congr 1
    simp only [map_inv₀, RCLike.conj_ofReal]
    rw [mul_comm, ← mul_assoc, inv_mul_eq_div, div_eq_mul_inv, mul_comm]
    push_cast
    ring

lemma gsOrtho_eq_sub_sum_gsNormed (u : ℕ → ∀ x, H x) (x : X) (n : ℕ) :
    gsOrtho (𝕜 := 𝕜) u x n =
      u n x - ∑ i ∈ Finset.range n,
        inner 𝕜 (gsNormed (𝕜 := 𝕜) u x i) (u n x) • gsNormed (𝕜 := 𝕜) u x i := by
  change InnerProductSpace.gramSchmidt 𝕜 (fun m => u m x) n = _
  rw [InnerProductSpace.gramSchmidt_def, Nat.Iio_eq_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact starProjection_gsOrtho_eq_gsNormed (𝕜 := 𝕜) u x i (u n x)

lemma inner_gsOrtho_self_eq (u : ℕ → ∀ x, H x) (x : X) (n : ℕ) :
    inner 𝕜 (gsOrtho (𝕜 := 𝕜) u x n) (gsOrtho (𝕜 := 𝕜) u x n) =
      inner 𝕜 (gsOrtho (𝕜 := 𝕜) u x n) (u n x) := by
  have hdef := gsOrtho_eq_sub_sum_gsNormed (𝕜 := 𝕜) u x n
  conv_lhs => rhs; rw [hdef]
  rw [inner_sub_right, inner_sum]
  have hzero : ∑ i ∈ Finset.range n,
      inner 𝕜 (gsOrtho (𝕜 := 𝕜) u x n)
        (inner 𝕜 (gsNormed (𝕜 := 𝕜) u x i) (u n x) • gsNormed (𝕜 := 𝕜) u x i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hne : n ≠ i := (Finset.mem_range.mp hi).ne'
    rw [inner_smul_right, gsNormed_def, inner_smul_right,
      gsOrtho_orthogonal (𝕜 := 𝕜) u x hne, mul_zero, mul_zero]
  rw [hzero, sub_zero]

lemma gsNormed_measurable_inner (S : Submodule 𝕜 (∀ x, H x))
    (u : ℕ → S)
    (hu_meas : ∀ s : ∀ x, H x, s ∈ S → ∀ n, Measurable fun x => inner 𝕜 ((u n).val x) (s x)) :
    ∀ n : ℕ, ∀ s : ∀ x, H x, s ∈ S →
      Measurable fun x => inner 𝕜 (gsNormed (𝕜 := 𝕜) (fun m => (u m).val) x n) (s x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs
    have hgs : ∀ t : ∀ x, H x, t ∈ S →
        Measurable fun x => inner 𝕜 (gsOrtho (𝕜 := 𝕜) (fun m => (u m).val) x n) (t x) := by
      intro t ht
      have hfun : (fun x => inner 𝕜 (gsOrtho (𝕜 := 𝕜) (fun m => (u m).val) x n) (t x)) =
          fun x => inner 𝕜 ((u n).val x) (t x) -
            ∑ i ∈ Finset.range n,
              star (inner 𝕜 (gsNormed (𝕜 := 𝕜) (fun m => (u m).val) x i) ((u n).val x)) *
                inner 𝕜 (gsNormed (𝕜 := 𝕜) (fun m => (u m).val) x i) (t x) := by
        ext x
        rw [gsOrtho_eq_sub_sum_gsNormed, inner_sub_left, sum_inner]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_smul_left, starRingEnd_apply]
      rw [hfun]
      refine (hu_meas t ht n).sub ?_
      refine Finset.measurable_sum _ fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have h1 := ih i hi' ((u n).val) (u n).prop
      have h2 := ih i hi' t ht
      exact (continuous_star.measurable.comp h1).mul h2
    have hnorm_sq : Measurable fun x => ‖gsOrtho (𝕜 := 𝕜) (fun m => (u m).val) x n‖ ^ 2 := by
      have hfun : (fun x => ‖gsOrtho (𝕜 := 𝕜) (fun m => (u m).val) x n‖ ^ 2) =
          fun x => RCLike.re (inner 𝕜 (gsOrtho (𝕜 := 𝕜) (fun m => (u m).val) x n) ((u n).val x)) := by
        ext x
        rw [← inner_gsOrtho_self_eq, inner_self_eq_norm_sq_to_K]
        simp
      rw [hfun]
      exact RCLike.continuous_re.measurable.comp (hgs ((u n).val) (u n).prop)
    have hnorm_inv : Measurable fun x => (‖gsOrtho (𝕜 := 𝕜) (fun m => (u m).val) x n‖ : 𝕜)⁻¹ := by
      have hsqrt : Measurable fun x => ‖gsOrtho (𝕜 := 𝕜) (fun m => (u m).val) x n‖ := by
        have hfun : (fun x => ‖gsOrtho (𝕜 := 𝕜) (fun m => (u m).val) x n‖) =
            fun x => Real.sqrt (‖gsOrtho (𝕜 := 𝕜) (fun m => (u m).val) x n‖ ^ 2) := by
          ext x
          rw [Real.sqrt_sq (norm_nonneg _)]
        rw [hfun]
        exact hnorm_sq.sqrt
      exact (RCLike.continuous_ofReal.measurable.comp hsqrt).inv
    have hfun : (fun x => inner 𝕜 (gsNormed (𝕜 := 𝕜) (fun m => (u m).val) x n) (s x)) =
        fun x => (‖gsOrtho (𝕜 := 𝕜) (fun m => (u m).val) x n‖ : 𝕜)⁻¹ *
          inner 𝕜 (gsOrtho (𝕜 := 𝕜) (fun m => (u m).val) x n) (s x) := by
      ext x
      rw [gsNormed_def, inner_smul_left, map_inv₀, RCLike.conj_ofReal]
    rw [hfun]
    exact hnorm_inv.mul (hgs s hs)

lemma span_gsNormed_eq (u : ℕ → ∀ x, H x) (x : X) :
    Submodule.span 𝕜 (Set.range (gsNormed (𝕜 := 𝕜) u x)) =
      Submodule.span 𝕜 (Set.range fun m => u m x) := by
  rw [← InnerProductSpace.span_gramSchmidt 𝕜 (fun m => u m x)]
  refine Submodule.span_eq_span ?_ ?_
  · rintro _ ⟨n, rfl⟩
    rw [gsNormed_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  · rintro _ ⟨n, rfl⟩
    change InnerProductSpace.gramSchmidt 𝕜 (fun m => u m x) n ∈
      Submodule.span 𝕜 (Set.range (gsNormed (𝕜 := 𝕜) u x))
    change gsOrtho (𝕜 := 𝕜) u x n ∈ Submodule.span 𝕜 (Set.range (gsNormed (𝕜 := 𝕜) u x))
    by_cases h0 : gsOrtho (𝕜 := 𝕜) u x n = 0
    · rw [h0]
      exact Submodule.zero_mem _
    · have hnormK : (‖gsOrtho (𝕜 := 𝕜) u x n‖ : 𝕜) ≠ 0 :=
        RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      have heq : gsOrtho (𝕜 := 𝕜) u x n =
          (‖gsOrtho (𝕜 := 𝕜) u x n‖ : 𝕜) • gsNormed (𝕜 := 𝕜) u x n := by
        rw [gsNormed_def, smul_smul, mul_inv_cancel₀ hnormK, one_smul]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

lemma tendsto_partial_sum_gsNormed (u : ℕ → ∀ x, H x) (x : X)
    (hdense : Dense (Submodule.span 𝕜 (Set.range fun n => u n x) : Set (H x)))
    (v : H x) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, inner 𝕜 (gsNormed (𝕜 := 𝕜) u x n) v •
      gsNormed (𝕜 := 𝕜) u x n) atTop (nhds v) := by
  let p : ℕ → H x := fun N =>
    ∑ n ∈ Finset.range N, inner 𝕜 (gsNormed (𝕜 := 𝕜) u x n) v • gsNormed (𝕜 := 𝕜) u x n
  have hortho_elem : ∀ N m, m < N →
      inner 𝕜 (gsNormed (𝕜 := 𝕜) u x m) (v - p N) = 0 := by
    intro N m hm
    rw [inner_sub_right, inner_sum]
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr hm)]
    · rw [inner_smul_right]
      by_cases h0 : gsNormed (𝕜 := 𝕜) u x m = 0
      · simp [h0]
      · rw [gsNormed_norm_sq_eq (𝕜 := 𝕜) u x m h0, mul_one, sub_self]
    · intro n _ hnm
      rw [inner_smul_right, gsNormed_orthogonal (𝕜 := 𝕜) u x hnm.symm, mul_zero]
  have hortho_proj : ∀ N (w : H x),
      w ∈ Submodule.span 𝕜 (gsNormed (𝕜 := 𝕜) u x '' Finset.range N) →
      inner 𝕜 w (v - p N) = 0 := by
    intro N w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨m, hm, rfl⟩
      exact hortho_elem N m (Finset.mem_range.mp hm)
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul a _ _ h1 => rw [inner_smul_left, h1, mul_zero]
  have hp_mem : ∀ N, p N ∈ Submodule.span 𝕜 (gsNormed (𝕜 := 𝕜) u x '' Finset.range N) := by
    intro N
    refine Submodule.sum_mem _ fun n hn => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hn, rfl⟩)
  have hbest : ∀ N (w : H x),
      w ∈ Submodule.span 𝕜 (gsNormed (𝕜 := 𝕜) u x '' Finset.range N) →
      ‖v - p N‖ ≤ ‖v - w‖ := by
    intro N w hw
    have hdiff : p N - w ∈ Submodule.span 𝕜 (gsNormed (𝕜 := 𝕜) u x '' Finset.range N) :=
      Submodule.sub_mem _ (hp_mem N) hw
    have horth : inner 𝕜 (p N - w) (v - p N) = 0 := hortho_proj N (p N - w) hdiff
    have horth' : inner 𝕜 (v - p N) (p N - w) = 0 := by
      rw [← inner_conj_symm, horth, map_zero]
    have hsq : ‖v - w‖ ^ 2 = ‖v - p N‖ ^ 2 + ‖p N - w‖ ^ 2 := by
      have hdecomp : v - w = (v - p N) + (p N - w) := by abel
      rw [hdecomp, norm_add_sq (𝕜 := 𝕜), horth', map_zero, mul_zero, add_zero]
    have hle : ‖v - p N‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by
      rw [hsq]
      linarith [sq_nonneg ‖p N - w‖]
    nlinarith [norm_nonneg (v - p N), norm_nonneg (v - w)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdense' : Dense (Submodule.span 𝕜 (Set.range (gsNormed (𝕜 := 𝕜) u x)) : Set (H x)) := by
    rwa [span_gsNormed_eq]
  rcases Metric.dense_iff.mp hdense' v ε hε with ⟨w, hw_ball, hw_mem⟩
  have hw_dist : dist w v < ε := Metric.mem_ball.mp hw_ball
  rw [SetLike.mem_coe, Submodule.span_range_eq_iSup] at hw_mem
  have hsup : ⨆ N : ℕ, Submodule.span 𝕜 (gsNormed (𝕜 := 𝕜) u x '' Finset.range N) =
      ⨆ n : ℕ, 𝕜 ∙ gsNormed (𝕜 := 𝕜) u x n := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun N => ?_
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨n, _, rfl⟩
      exact le_iSup (fun n => 𝕜 ∙ gsNormed (𝕜 := 𝕜) u x n) n (Submodule.subset_span rfl)
    · refine iSup_le fun n => ?_
      refine Submodule.span_le.mpr ?_
      rintro _ rfl
      exact le_iSup (fun N => Submodule.span 𝕜 (gsNormed (𝕜 := 𝕜) u x '' Finset.range N))
        (n + 1) (Submodule.subset_span ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩)
  rw [← hsup] at hw_mem
  have hdir : Directed (· ≤ ·)
      (fun N : ℕ => Submodule.span 𝕜 (gsNormed (𝕜 := 𝕜) u x '' Finset.range N)) := by
    intro a b
    refine ⟨max a b, Submodule.span_mono (Set.image_mono ?_), Submodule.span_mono (Set.image_mono ?_)⟩
    · intro k hk
      exact Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (le_max_left a b))
    · intro k hk
      exact Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (le_max_right a b))
  rw [Submodule.mem_iSup_of_directed _ hdir] at hw_mem
  rcases hw_mem with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  have hN_mem : w ∈ Submodule.span 𝕜 (gsNormed (𝕜 := 𝕜) u x '' Finset.range N) := by
    refine Submodule.span_mono (Set.image_mono ?_) hN₀
    intro k hk
    exact Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hN)
  rw [dist_comm, dist_eq_norm]
  calc ‖v - p N‖ ≤ ‖v - w‖ := hbest N w hN_mem
    _ = dist v w := (dist_eq_norm v w).symm
    _ = dist w v := dist_comm v w
    _ < ε := hw_dist

lemma tendsto_inner_gsNormed (u : ℕ → ∀ x, H x) (x : X)
    (hdense : Dense (Submodule.span 𝕜 (Set.range fun n => u n x) : Set (H x)))
    (v w : H x) :
    Tendsto (fun N => ∑ n ∈ Finset.range N,
      star (inner 𝕜 (gsNormed (𝕜 := 𝕜) u x n) v) * inner 𝕜 (gsNormed (𝕜 := 𝕜) u x n) w)
      atTop (nhds (inner 𝕜 v w)) := by
  have h1 := tendsto_partial_sum_gsNormed (𝕜 := 𝕜) u x hdense v
  have h2 : Tendsto (fun N => inner 𝕜
      (∑ n ∈ Finset.range N, inner 𝕜 (gsNormed (𝕜 := 𝕜) u x n) v • gsNormed (𝕜 := 𝕜) u x n) w)
      atTop (nhds (inner 𝕜 v w)) :=
    (continuous_id.inner continuous_const).continuousAt.tendsto.comp h1
  convert h2 using 2 with N
  rw [sum_inner]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [inner_smul_left, starRingEnd_apply]

lemma measurable_inner_of_field (S : Submodule 𝕜 (∀ x, H x))
    (hS : IsMeasurableField S) {s t : ∀ x, H x} (hs : s ∈ S) (ht : t ∈ S) :
    Measurable fun x => inner 𝕜 (s x) (t x) := by
  rcases hS with ⟨u, hu_dense, hu_meas⟩
  have hm := gsNormed_measurable_inner (𝕜 := 𝕜) S u (fun s hs => (hu_meas s).mp hs)
  let f : ℕ → X → 𝕜 := fun N x => ∑ n ∈ Finset.range N,
    star (inner 𝕜 (gsNormed (𝕜 := 𝕜) (fun m => (u m).val) x n) (s x)) *
      inner 𝕜 (gsNormed (𝕜 := 𝕜) (fun m => (u m).val) x n) (t x)
  change Measurable fun x => inner 𝕜 (s x) (t x)
  refine measurable_of_tendsto_metrizable (f := f) (fun N => ?_) (tendsto_pi_nhds.mpr fun x => ?_)
  · refine Finset.measurable_sum _ fun n _ => ?_
    exact (continuous_star.measurable.comp (hm n s hs)).mul (hm n t ht)
  · exact tendsto_inner_gsNormed (𝕜 := 𝕜) (fun m => (u m).val) x (hu_dense x) (s x) (t x)

lemma measurable_norm_sq_of_field (S : Submodule 𝕜 (∀ x, H x))
    (hS : IsMeasurableField S) {s : ∀ x, H x} (hs : s ∈ S) :
    Measurable fun x => ‖s x‖ ^ 2 := by
  have hfun : (fun x => ‖s x‖ ^ 2) = fun x => RCLike.re (inner 𝕜 (s x) (s x)) := by
    ext x
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [hfun]
  exact RCLike.continuous_re.measurable.comp (measurable_inner_of_field S hS hs hs)

lemma measurable_norm_of_field (S : Submodule 𝕜 (∀ x, H x))
    (hS : IsMeasurableField S) {s : ∀ x, H x} (hs : s ∈ S) :
    Measurable fun x => ‖s x‖ := by
  have hfun : (fun x => ‖s x‖) = fun x => Real.sqrt (‖s x‖ ^ 2) := by
    ext x
    rw [Real.sqrt_sq (norm_nonneg _)]
  rw [hfun]
  exact (measurable_norm_sq_of_field S hS hs).sqrt

end MeasurableField

section SubmoduleD

variable {𝕜 : Type} [RCLike 𝕜] {X : Type} [MeasurableSpace X] (μ : Measure X)
  {H : X → Type} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace 𝕜 (H x)]

def l2Submodule (S : Submodule 𝕜 (∀ x, H x)) (hS : IsMeasurableField S) :
    Submodule 𝕜 (∀ x, H x) where
  carrier := { s | s ∈ S ∧ Integrable (fun x => ‖s x‖ ^ 2) μ }
  zero_mem' := ⟨S.zero_mem, by simp [integrable_zero]⟩
  add_mem' := by
    intro s t hs ht
    refine ⟨S.add_mem hs.1 ht.1, ?_⟩
    have hm : AEStronglyMeasurable (fun x => ‖s x + t x‖ ^ 2) μ :=
      (measurable_norm_sq_of_field S hS (S.add_mem hs.1 ht.1)).aestronglyMeasurable
    refine Integrable.mono' ((hs.2.const_mul 2).add (ht.2.const_mul 2)) hm ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖s x + t x‖ ≤ ‖s x‖ + ‖t x‖ := norm_add_le _ _
    have h2 : (‖s x‖ + ‖t x‖) ^ 2 ≤ 2 * ‖s x‖ ^ 2 + 2 * ‖t x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖s x‖ - ‖t x‖)]
    exact (sq_le_sq' (by linarith [norm_nonneg (s x + t x), norm_nonneg (s x), norm_nonneg (t x)]) h1).trans h2
  smul_mem' := by
    intro c s hs
    refine ⟨S.smul_mem c hs.1, ?_⟩
    have hfun : (fun x => ‖(c • s) x‖ ^ 2) = fun x => ‖c‖ ^ 2 * ‖s x‖ ^ 2 := by
      ext x
      simp [norm_smul, mul_pow]
    rw [hfun]
    exact hs.2.const_mul (‖c‖ ^ 2)

lemma integrable_inner_of_l2 {S : Submodule 𝕜 (∀ x, H x)} (hS : IsMeasurableField S)
    {s t : ∀ x, H x} (hs : s ∈ l2Submodule μ S hS) (ht : t ∈ l2Submodule μ S hS) :
    Integrable (fun x => inner 𝕜 (s x) (t x)) μ := by
  have hm : AEStronglyMeasurable (fun x => inner 𝕜 (s x) (t x)) μ :=
    (measurable_inner_of_field S hS hs.1 ht.1).aestronglyMeasurable
  refine Integrable.mono' ((hs.2.add ht.2).div_const 2) hm ?_
  refine Eventually.of_forall fun x => ?_
  have hcs : ‖inner 𝕜 (s x) (t x)‖ ≤ ‖s x‖ * ‖t x‖ := norm_inner_le_norm _ _
  have ham : ‖s x‖ * ‖t x‖ ≤ (‖s x‖ ^ 2 + ‖t x‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖s x‖ - ‖t x‖)]
  exact hcs.trans ham

end SubmoduleD

section Construction

variable (𝕜 : Type) [RCLike 𝕜] (X : Type) [MeasurableSpace X] (μ : Measure X)
  (H : X → Type) [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace 𝕜 (H x)]
  (S : Submodule 𝕜 (∀ x, H x)) (hS : IsMeasurableField S)

structure SectionL2 where
  val : l2Submodule μ S hS

namespace SectionL2

variable {𝕜 X μ H S hS}

lemma ext {a b : SectionL2 𝕜 X μ H S hS} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only [mk.injEq]; exact h

def addCommGroupAux : AddCommGroup (SectionL2 𝕜 X μ H S hS) where
  add a b := ⟨a.val + b.val⟩
  add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero := ⟨0⟩
  zero_add a := ext (zero_add a.val)
  add_zero a := ext (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := ext (zero_nsmul a.val)
  nsmul_succ n a := ext (succ_nsmul a.val n)
  neg a := ⟨-a.val⟩
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := ext (zero_zsmul a.val)
  zsmul_succ' n a := ext (by
    change ((n + 1 : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := ext (by
    change (Int.negSucc n) • a.val = -(((n + 1 : ℕ) : ℤ) • a.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
  neg_add_cancel a := ext (neg_add_cancel a.val)
  add_comm a b := ext (add_comm a.val b.val)

def moduleAux :
    @Module 𝕜 (SectionL2 𝕜 X μ H S hS) _ (@addCommGroupAux 𝕜 _ X _ μ H _ _ S hS).toAddCommMonoid :=
  letI : AddCommGroup (SectionL2 𝕜 X μ H S hS) := addCommGroupAux
  { smul := fun c a => ⟨c • a.val⟩
    one_smul := fun a => ext (one_smul 𝕜 a.val)
    mul_smul := fun c d a => ext (mul_smul c d a.val)
    smul_zero := fun c => ext (smul_zero c)
    smul_add := fun c a b => ext (smul_add c a.val b.val)
    add_smul := fun c d a => ext (add_smul c d a.val)
    zero_smul := fun a => ext (zero_smul 𝕜 a.val) }

noncomputable def preInnerCoreAux :
    @PreInnerProductSpace.Core 𝕜 (SectionL2 𝕜 X μ H S hS) _
      (@addCommGroupAux 𝕜 _ X _ μ H _ _ S hS) (@moduleAux 𝕜 _ X _ μ H _ _ S hS) :=
  letI : AddCommGroup (SectionL2 𝕜 X μ H S hS) := addCommGroupAux
  letI : Module 𝕜 (SectionL2 𝕜 X μ H S hS) := moduleAux
  { inner := fun a b => ∫ x, inner 𝕜 (a.val.val x) (b.val.val x) ∂μ
    conj_inner_symm := fun a b => by
      have hint : Integrable (fun x => inner 𝕜 (b.val.val x) (a.val.val x)) μ :=
        integrable_inner_of_l2 μ hS b.val.prop a.val.prop
      change ((RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜) : 𝕜 →L[ℝ] 𝕜)
        (∫ x, inner 𝕜 (b.val.val x) (a.val.val x) ∂μ) = _
      rw [← ContinuousLinearMap.integral_comp_comm ((RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜) : 𝕜 →L[ℝ] 𝕜) hint]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      exact inner_conj_symm _ _
    re_inner_nonneg := fun a => by
      have hint : Integrable (fun x => inner 𝕜 (a.val.val x) (a.val.val x)) μ :=
        integrable_inner_of_l2 μ hS a.val.prop a.val.prop
      have heq : RCLike.re (∫ x, inner 𝕜 (a.val.val x) (a.val.val x) ∂μ) =
          ∫ x, RCLike.re (inner 𝕜 (a.val.val x) (a.val.val x)) ∂μ :=
        (ContinuousLinearMap.integral_comp_comm (RCLike.reCLM : 𝕜 →L[ℝ] ℝ) hint).symm
      rw [heq]
      refine integral_nonneg fun x => ?_
      exact inner_self_nonneg
    add_left := fun a b c => by
      have ha : Integrable (fun x => inner 𝕜 (a.val.val x) (c.val.val x)) μ :=
        integrable_inner_of_l2 μ hS a.val.prop c.val.prop
      have hb : Integrable (fun x => inner 𝕜 (b.val.val x) (c.val.val x)) μ :=
        integrable_inner_of_l2 μ hS b.val.prop c.val.prop
      have hadd : (a + b).val = a.val + b.val := rfl
      have hfun : (fun x => inner 𝕜 ((a + b).val.val x) (c.val.val x)) =
          fun x => inner 𝕜 (a.val.val x) (c.val.val x) + inner 𝕜 (b.val.val x) (c.val.val x) := by
        ext x
        rw [hadd]
        simp [inner_add_left]
      rw [hfun, integral_add ha hb]
    smul_left := fun a b r => by
      have hsmul : (r • a).val = r • a.val := rfl
      have hfun : (fun x => inner 𝕜 ((r • a).val.val x) (b.val.val x)) =
          fun x => star r * inner 𝕜 (a.val.val x) (b.val.val x) := by
        ext x
        rw [hsmul]
        change inner 𝕜 (r • a.val.val x) (b.val.val x) = _
        rw [inner_smul_left, starRingEnd_apply]
      rw [hfun, integral_const_mul, starRingEnd_apply] }

noncomputable def seminormedAux : SeminormedAddCommGroup (SectionL2 𝕜 X μ H S hS) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup 𝕜 (SectionL2 𝕜 X μ H S hS) _
    addCommGroupAux moduleAux preInnerCoreAux

noncomputable def innerAux :
    @InnerProductSpace 𝕜 (SectionL2 𝕜 X μ H S hS) _
      (seminormedAux (𝕜 := 𝕜) (X := X) (μ := μ) (H := H) (S := S) (hS := hS)) :=
  @InnerProductSpace.ofCore 𝕜 (SectionL2 𝕜 X μ H S hS) _
    addCommGroupAux moduleAux preInnerCoreAux

noncomputable instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (SectionL2 𝕜 X μ H S hS) :=
  { (addCommGroupAux (𝕜 := 𝕜) (X := X) (μ := μ) (H := H) (S := S) (hS := hS)) with
    norm := (seminormedAux (𝕜 := 𝕜) (X := X) (μ := μ) (H := H) (S := S) (hS := hS)).norm
    dist := fun x y =>
      (seminormedAux (𝕜 := 𝕜) (X := X) (μ := μ) (H := H) (S := S) (hS := hS)).norm
        (@HAdd.hAdd _ _ _ (@instHAdd _ addCommGroupAux.toAdd)
          (@Neg.neg _ addCommGroupAux.toNeg x) y)
    dist_self := fun x =>
      @dist_self _
        (seminormedAux (𝕜 := 𝕜) (X := X) (μ := μ) (H := H) (S := S) (hS := hS)).toPseudoMetricSpace x
    dist_comm := fun x y =>
      @dist_comm _
        (seminormedAux (𝕜 := 𝕜) (X := X) (μ := μ) (H := H) (S := S) (hS := hS)).toPseudoMetricSpace x y
    dist_triangle := fun x y z =>
      @dist_triangle _
        (seminormedAux (𝕜 := 𝕜) (X := X) (μ := μ) (H := H) (S := S) (hS := hS)).toPseudoMetricSpace x y z
    edist_dist := fun x y =>
      @edist_dist _
        (seminormedAux (𝕜 := 𝕜) (X := X) (μ := μ) (H := H) (S := S) (hS := hS)).toPseudoMetricSpace x y
    dist_eq := fun _ _ => rfl }

noncomputable instance instInnerProductSpace :
    InnerProductSpace 𝕜 (SectionL2 𝕜 X μ H S hS) :=
  { smul := fun c a => ⟨c • a.val⟩
    one_smul := fun a => ext (one_smul 𝕜 a.val)
    mul_smul := fun c d a => ext (mul_smul c d a.val)
    smul_zero := fun c => ext (smul_zero c)
    smul_add := fun c a b => ext (smul_add c a.val b.val)
    add_smul := fun c d a => ext (add_smul c d a.val)
    zero_smul := fun a => ext (zero_smul 𝕜 a.val)
    norm_smul_le := fun c a =>
      @NormedSpace.norm_smul_le 𝕜 (SectionL2 𝕜 X μ H S hS) _
        (seminormedAux (𝕜 := 𝕜) (X := X) (μ := μ) (H := H) (S := S) (hS := hS))
        (@InnerProductSpace.toNormedSpace 𝕜 (SectionL2 𝕜 X μ H S hS) _
          (seminormedAux (𝕜 := 𝕜) (X := X) (μ := μ) (H := H) (S := S) (hS := hS))
          (innerAux (𝕜 := 𝕜) (X := X) (μ := μ) (H := H) (S := S) (hS := hS))) c a
    inner := fun a b => ∫ x, inner 𝕜 (a.val.val x) (b.val.val x) ∂μ
    norm_sq_eq_re_inner := fun a => by
      have h : (seminormedAux (𝕜 := 𝕜) (X := X) (μ := μ) (H := H) (S := S) (hS := hS)).norm a ^ 2 =
          RCLike.re (@Inner.inner 𝕜 (SectionL2 𝕜 X μ H S hS)
            (innerAux (𝕜 := 𝕜) (X := X) (μ := μ) (H := H) (S := S) (hS := hS)).toInner a a) :=
        @InnerProductSpace.norm_sq_eq_re_inner 𝕜 (SectionL2 𝕜 X μ H S hS) _
          (seminormedAux (𝕜 := 𝕜) (X := X) (μ := μ) (H := H) (S := S) (hS := hS))
          (innerAux (𝕜 := 𝕜) (X := X) (μ := μ) (H := H) (S := S) (hS := hS)) a
      exact h
    conj_inner_symm := fun a b => by
      have hint : Integrable (fun x => inner 𝕜 (b.val.val x) (a.val.val x)) μ :=
        integrable_inner_of_l2 μ hS b.val.prop a.val.prop
      change ((RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜) : 𝕜 →L[ℝ] 𝕜)
        (∫ x, inner 𝕜 (b.val.val x) (a.val.val x) ∂μ) = _
      rw [← ContinuousLinearMap.integral_comp_comm ((RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜) : 𝕜 →L[ℝ] 𝕜) hint]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      exact inner_conj_symm _ _
    add_left := fun a b c => by
      have ha : Integrable (fun x => inner 𝕜 (a.val.val x) (c.val.val x)) μ :=
        integrable_inner_of_l2 μ hS a.val.prop c.val.prop
      have hb : Integrable (fun x => inner 𝕜 (b.val.val x) (c.val.val x)) μ :=
        integrable_inner_of_l2 μ hS b.val.prop c.val.prop
      have hadd : (a + b).val = a.val + b.val := rfl
      have hfun : (fun x => inner 𝕜 ((a + b).val.val x) (c.val.val x)) =
          fun x => inner 𝕜 (a.val.val x) (c.val.val x) + inner 𝕜 (b.val.val x) (c.val.val x) := by
        ext x
        rw [hadd]
        simp [inner_add_left]
      rw [hfun, integral_add ha hb]
    smul_left := fun a b r => by
      have hfun : (fun x => inner 𝕜 ((r • a.val).val x) (b.val.val x)) =
          fun x => star r * inner 𝕜 (a.val.val x) (b.val.val x) := by
        ext x
        change inner 𝕜 (r • a.val.val x) (b.val.val x) = _
        rw [inner_smul_left, starRingEnd_apply]
      change ∫ x, inner 𝕜 ((r • a.val).val x) (b.val.val x) ∂μ = _
      rw [hfun, integral_const_mul, starRingEnd_apply] }

@[simp] lemma val_add (a b : SectionL2 𝕜 X μ H S hS) : (a + b).val = a.val + b.val := rfl
@[simp] lemma val_zero : (0 : SectionL2 𝕜 X μ H S hS).val = 0 := rfl
@[simp] lemma val_neg (a : SectionL2 𝕜 X μ H S hS) : (-a).val = -a.val := rfl
@[simp] lemma val_sub (a b : SectionL2 𝕜 X μ H S hS) : (a - b).val = a.val - b.val := by
  rw [sub_eq_add_neg, val_add, val_neg, ← sub_eq_add_neg]
@[simp] lemma val_smul (c : 𝕜) (a : SectionL2 𝕜 X μ H S hS) : (c • a).val = c • a.val := rfl

lemma inner_eq (a b : SectionL2 𝕜 X μ H S hS) :
    inner 𝕜 a b = ∫ x, inner 𝕜 (a.val.val x) (b.val.val x) ∂μ := rfl

lemma norm_sq_eq_integral (a : SectionL2 𝕜 X μ H S hS) :
    ‖a‖ ^ 2 = ∫ x, ‖a.val.val x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), inner_eq]
  have hint : Integrable (fun x => inner 𝕜 (a.val.val x) (a.val.val x)) μ :=
    integrable_inner_of_l2 μ hS a.val.prop a.val.prop
  have heq : RCLike.re (∫ x, inner 𝕜 (a.val.val x) (a.val.val x) ∂μ) =
      ∫ x, RCLike.re (inner 𝕜 (a.val.val x) (a.val.val x)) ∂μ :=
    (ContinuousLinearMap.integral_comp_comm (RCLike.reCLM : 𝕜 →L[ℝ] ℝ) hint).symm
  rw [heq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change RCLike.re (inner 𝕜 (a.val.val x) (a.val.val x)) = ‖a.val.val x‖ ^ 2
  rw [inner_self_eq_norm_sq_to_K]
  simp

lemma norm_eq_zero_iff_ae_eq_zero (a : SectionL2 𝕜 X μ H S hS) :
    ‖a‖ = 0 ↔ ∀ᵐ x ∂μ, a.val.val x = 0 := by
  rw [← sq_eq_zero_iff, norm_sq_eq_integral]
  rw [integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) a.val.prop.2]
  exact eventually_congr (Eventually.of_forall fun x => by simp [sq_eq_zero_iff, norm_eq_zero])

lemma complete_quotient [∀ x, CompleteSpace (H x)] :
    CompleteSpace (SeparationQuotient (SectionL2 𝕜 X μ H S hS)) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hsub : ∀ n : ℕ, ∃ N : ℕ, ∀ p q, N ≤ p → N ≤ q → dist (u p) (u q) < (1 / 4 : ℝ) ^ n := by
    intro n
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ((1 / 4 : ℝ) ^ n) (by positivity)
    exact ⟨N, fun p q hp hq => hN p hp q hq⟩
  choose N hN using hsub
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun n acc => max (acc + 1) (N (n + 1)))
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_le_φ : ∀ n, N n ≤ φ n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hstep : ∀ n, dist (u (φ (n + 1))) (u (φ n)) < (1 / 4 : ℝ) ^ n := by
    intro n
    exact hN n (φ (n + 1)) (φ n) ((hN_le_φ n).trans (hφ_strict.monotone (Nat.le_succ n)))
      (hN_le_φ n)
  classical
  let t : ℕ → SectionL2 𝕜 X μ H S hS :=
    fun n => Classical.choose (SeparationQuotient.surjective_mk (u (φ n)))
  have ht_mk : ∀ n, SeparationQuotient.mk (t n) = u (φ n) :=
    fun n => Classical.choose_spec (SeparationQuotient.surjective_mk (u (φ n)))
  have ht_dist : ∀ n, ‖t (n + 1) - t n‖ < (1 / 4 : ℝ) ^ n := by
    intro n
    have h1 := hstep n
    rwa [← ht_mk (n + 1), ← ht_mk n, dist_eq_norm,
      ← SeparationQuotient.mk_sub, SeparationQuotient.norm_mk] at h1
  let A : ℕ → Set X := fun n => { x | (1 / 2 : ℝ) ^ n ≤ ‖(t (n + 1) - t n).val.val x‖ }
  have hA_meas : ∀ n, MeasurableSet (A n) := by
    intro n
    exact measurableSet_le measurable_const
      (measurable_norm_of_field S hS (t (n + 1) - t n).val.prop.1)
  have hA_bound : ∀ n, μ (A n) ≤ (1 / 4 : ℝ≥0∞) ^ n := by
    intro n
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ)
      (ENNReal.measurable_ofReal.comp
        (measurable_norm_sq_of_field S hS (t (n + 1) - t n).val.prop.1)).aemeasurable
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ n))
    have hsub_set : A n ⊆ { x | ENNReal.ofReal ((1 / 4 : ℝ) ^ n) ≤
        ENNReal.ofReal (‖(t (n + 1) - t n).val.val x‖ ^ 2) } := by
      intro x hx
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : ((1 / 2 : ℝ) ^ n) ^ 2 ≤ ‖(t (n + 1) - t n).val.val x‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hx 2
      have hpow : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm n 2, pow_mul]
        norm_num
      rwa [hpow] at hsq
    have hint_eq : ∫⁻ x, ENNReal.ofReal (‖(t (n + 1) - t n).val.val x‖ ^ 2) ∂μ =
        ENNReal.ofReal (∫ x, ‖(t (n + 1) - t n).val.val x‖ ^ 2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (t (n + 1) - t n).val.prop.2
        (Eventually.of_forall fun x => sq_nonneg _)]
    have hnorm_sq : ∫ x, ‖(t (n + 1) - t n).val.val x‖ ^ 2 ∂μ ≤ ((1 / 4 : ℝ) ^ n) ^ 2 := by
      rw [← norm_sq_eq_integral]
      exact pow_le_pow_left₀ (norm_nonneg _) (ht_dist n).le 2
    have hle1 : ENNReal.ofReal ((1 / 4 : ℝ) ^ n) * μ (A n) ≤
        ENNReal.ofReal ((1 / 4 : ℝ) ^ n) * ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by
      calc ENNReal.ofReal ((1 / 4 : ℝ) ^ n) * μ (A n)
        _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ n) * μ { x | ENNReal.ofReal ((1 / 4 : ℝ) ^ n) ≤
            ENNReal.ofReal (‖(t (n + 1) - t n).val.val x‖ ^ 2) } :=
          mul_le_mul_of_nonneg_left (measure_mono hsub_set) (by positivity)
        _ ≤ ∫⁻ x, ENNReal.ofReal (‖(t (n + 1) - t n).val.val x‖ ^ 2) ∂μ := hmarkov
        _ = ENNReal.ofReal (∫ x, ‖(t (n + 1) - t n).val.val x‖ ^ 2 ∂μ) := hint_eq
        _ ≤ ENNReal.ofReal (((1 / 4 : ℝ) ^ n) ^ 2) := ENNReal.ofReal_le_ofReal hnorm_sq
        _ = ENNReal.ofReal ((1 / 4 : ℝ) ^ n) * ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by
          rw [sq, ENNReal.ofReal_mul (by positivity)]
    have hpos : ENNReal.ofReal ((1 / 4 : ℝ) ^ n) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    have htop : ENNReal.ofReal ((1 / 4 : ℝ) ^ n) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hle2 := (ENNReal.mul_le_mul_iff_right hpos htop).1 hle1
    refine hle2.trans_eq ?_
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have htsum_ne_top : ∑' n, μ (A n) ≠ ⊤ := by
    have hle : ∑' n, μ (A n) ≤ ∑' n : ℕ, (1 / 4 : ℝ≥0∞) ^ n :=
      ENNReal.tsum_le_tsum hA_bound
    have hgeom : ∑' n : ℕ, (1 / 4 : ℝ≥0∞) ^ n < ⊤ := by
      rw [ENNReal.tsum_geometric]
      norm_num
    exact (hle.trans_lt hgeom).ne
  have hlimsup : μ (Filter.limsup A Filter.atTop) = 0 :=
    measure_limsup_atTop_eq_zero htsum_ne_top
  let E : Set X := (Filter.limsup A Filter.atTop)ᶜ
  have hE_meas : MeasurableSet E := by
    have hlim_meas : MeasurableSet (Filter.limsup A Filter.atTop) := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
      exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i =>
        MeasurableSet.iUnion fun _ => hA_meas i
    exact hlim_meas.compl
  have hE_ae : μ Eᶜ = 0 := by simpa [E] using hlimsup
  have hcov : ∀ x ∈ E, ∃ v : H x, Tendsto (fun n => (t n).val.val x) atTop (nhds v) := by
    intro x hx
    have hx_not : ¬ x ∈ Filter.limsup A Filter.atTop := by simpa [E] using hx
    rw [mem_limsup_iff_frequently_mem, Filter.not_frequently, Filter.eventually_atTop] at hx_not
    rcases hx_not with ⟨M, hM⟩
    have hsumbd : ∀ n, ‖(t (n + M + 1)).val.val x - (t (n + M)).val.val x‖ ≤ (1 / 2 : ℝ) ^ (n + M) := by
      intro n
      have hnot : ¬ (1 / 2 : ℝ) ^ (n + M) ≤ ‖(t (n + M + 1) - t (n + M)).val.val x‖ :=
        hM (n + M) (Nat.le_add_left M n)
      rw [val_sub] at hnot
      exact (lt_of_not_ge hnot).le
    have hsum_shift : Summable (fun n => dist ((t (n + M)).val.val x) ((t (n + M + 1)).val.val x)) := by
      refine Summable.of_nonneg_of_le (fun _ => dist_nonneg) (fun n => ?_)
        ((summable_geometric_two).mul_right ((1 / 2 : ℝ) ^ M))
      rw [dist_comm, dist_eq_norm]
      refine (hsumbd n).trans_eq ?_
      rw [pow_add, one_div]
    have hsum : Summable (fun n => dist ((t n).val.val x) ((t (n + 1)).val.val x)) := by
      rw [← summable_nat_add_iff M]
      exact hsum_shift
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum)
  let s_fun : ∀ x, H x := fun x => if hx : x ∈ E then Classical.choose (hcov x hx) else 0
  have hs_tendsto : ∀ x ∈ E, Tendsto (fun n => (t n).val.val x) atTop (nhds (s_fun x)) := by
    intro x hx
    simp only [s_fun, dif_pos hx]
    exact Classical.choose_spec (hcov x hx)
  have hs_mem_S : s_fun ∈ S := by
    rcases hS with ⟨u_field, _, hu_meas⟩
    rw [hu_meas]
    intro m
    let g : ℕ → X → 𝕜 := fun n x => if x ∈ E then inner 𝕜 ((u_field m).val x) ((t n).val.val x) else 0
    refine measurable_of_tendsto_metrizable (f := g) (fun n => ?_) ?_
    · exact Measurable.ite hE_meas ((hu_meas (t n).val.val).mp (t n).val.prop.1 m) measurable_const
    · refine tendsto_pi_nhds.mpr fun x => ?_
      by_cases hx : x ∈ E
      · have h1 : Tendsto (fun n => inner 𝕜 ((u_field m).val x) ((t n).val.val x)) atTop
            (nhds (inner 𝕜 ((u_field m).val x) (s_fun x))) :=
          (continuous_const.inner continuous_id).continuousAt.tendsto.comp (hs_tendsto x hx)
        simpa [g, hx] using h1
      · have h0 : s_fun x = 0 := by simp [s_fun, hx]
        simp [g, hx, h0]
  have htail_bound : ∀ m k, m ≤ k → ‖t k - t m‖ ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ m := by
    intro m k hmk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    clear hmk
    have htri : ‖t (m + d) - t m‖ ≤ ∑ i ∈ Finset.range d, ‖t (m + i + 1) - t (m + i)‖ := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ]
        calc ‖t (m + (d + 1)) - t m‖
          _ = ‖(t (m + d) - t m) + (t (m + d + 1) - t (m + d))‖ := by congr 1; abel
          _ ≤ ‖t (m + d) - t m‖ + ‖t (m + d + 1) - t (m + d)‖ := norm_add_le _ _
          _ ≤ (∑ i ∈ Finset.range d, ‖t (m + i + 1) - t (m + i)‖) +
              ‖t (m + d + 1) - t (m + d)‖ := add_le_add ih le_rfl
    refine htri.trans ?_
    have hsum_le : ∑ i ∈ Finset.range d, ‖t (m + i + 1) - t (m + i)‖ ≤
        ∑ i ∈ Finset.range d, (1 / 4 : ℝ) ^ (m + i) :=
      Finset.sum_le_sum fun i _ => (ht_dist (m + i)).le
    refine hsum_le.trans ?_
    have hfactor : ∑ i ∈ Finset.range d, (1 / 4 : ℝ) ^ (m + i) =
        (1 / 4 : ℝ) ^ m * ∑ i ∈ Finset.range d, (1 / 4 : ℝ) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add]
    rw [hfactor, mul_comm ((4 / 3 : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [geom_sum_eq (by norm_num)]
    have hpos : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ d := by positivity
    have hring : ((1 / 4 : ℝ) ^ d - 1) / (1 / 4 - 1) = 4 / 3 * (1 - (1 / 4 : ℝ) ^ d) := by ring
    rw [hring]
    linarith
  have hs_diff_lintegral : ∀ m : ℕ,
      ∫⁻ x, ENNReal.ofReal (‖s_fun x - (t m).val.val x‖ ^ 2) ∂μ ≤
        ENNReal.ofReal (((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ m) ^ 2) := by
    intro m
    have hae : (fun x => ENNReal.ofReal (‖s_fun x - (t m).val.val x‖ ^ 2)) =ᵐ[μ]
        fun x => Filter.liminf (fun k => ENNReal.ofReal (‖(t k).val.val x - (t m).val.val x‖ ^ 2)) atTop := by
      have hE_ev : ∀ᵐ x ∂μ, x ∈ E := by
        rw [ae_iff]
        change μ Eᶜ = 0
        exact hE_ae
      filter_upwards [hE_ev] with x hx
      have htend : Tendsto (fun k => ENNReal.ofReal (‖(t k).val.val x - (t m).val.val x‖ ^ 2))
          atTop (nhds (ENNReal.ofReal (‖s_fun x - (t m).val.val x‖ ^ 2))) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        exact ((hs_tendsto x hx).sub tendsto_const_nhds).norm.pow 2
      exact htend.liminf_eq.symm
    rw [lintegral_congr_ae hae]
    have hmeas : ∀ k, Measurable fun x => ENNReal.ofReal (‖(t k).val.val x - (t m).val.val x‖ ^ 2) := by
      intro k
      exact ENNReal.measurable_ofReal.comp
        (measurable_norm_sq_of_field S hS (S.sub_mem (t k).val.prop.1 (t m).val.prop.1))
    refine (lintegral_liminf_le hmeas).trans ?_
    refine liminf_le_of_frequently_le' ?_
    refine (Filter.eventually_ge_atTop m).frequently.mono fun k hk => ?_
    have hfun : (fun a => ENNReal.ofReal (‖(t k).val.val a - (t m).val.val a‖ ^ 2)) =
        fun a => ENNReal.ofReal (‖(t k - t m).val.val a‖ ^ 2) := by
      ext a
      rw [val_sub]
      rfl
    rw [hfun, ← ofReal_integral_eq_lintegral_ofReal (t k - t m).val.prop.2
      (Eventually.of_forall fun x => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← norm_sq_eq_integral]
    exact sq_le_sq' (by
      have hnn : (0 : ℝ) ≤ 4 / 3 * (1 / 4 : ℝ) ^ m := by positivity
      linarith [norm_nonneg (t k - t m)]) (htail_bound m k hk)
  have hs_diff_int : ∀ m : ℕ, Integrable (fun x => ‖s_fun x - (t m).val.val x‖ ^ 2) μ := by
    intro m
    refine ⟨(measurable_norm_sq_of_field S hS (S.sub_mem hs_mem_S (t m).val.prop.1)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hfun : (fun x => ENNReal.ofReal ‖‖s_fun x - (t m).val.val x‖ ^ 2‖) =
        fun x => ENNReal.ofReal (‖s_fun x - (t m).val.val x‖ ^ 2) := by
      ext x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ∫⁻ x, ENNReal.ofReal ‖‖s_fun x - (t m).val.val x‖ ^ 2‖ ∂μ < ⊤
    rw [hfun]
    exact (hs_diff_lintegral m).trans_lt ENNReal.ofReal_lt_top
  have hs_mem_D : s_fun ∈ l2Submodule μ S hS := by
    have h0 : s_fun - (t 0).val.val ∈ l2Submodule μ S hS :=
      ⟨S.sub_mem hs_mem_S (t 0).val.prop.1, hs_diff_int 0⟩
    have hsum : (s_fun - (t 0).val.val) + (t 0).val.val ∈ l2Submodule μ S hS :=
      (l2Submodule μ S hS).add_mem h0 (t 0).val.prop
    simpa using hsum
  let sL2 : SectionL2 𝕜 X μ H S hS := ⟨⟨s_fun, hs_mem_D⟩⟩
  refine ⟨SeparationQuotient.mk sL2, ?_⟩
  refine tendsto_nhds_of_cauchySeq_of_subseq hu hφ_strict.tendsto_atTop ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow : Tendsto (fun m : ℕ => (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ m) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (4 / 3 : ℝ)
  rcases (Metric.tendsto_atTop.mp hpow) ε hε with ⟨M, hM⟩
  refine ⟨M, fun m hm => ?_⟩
  dsimp only [Function.comp_apply]
  rw [← ht_mk m, dist_eq_norm, ← SeparationQuotient.mk_sub, SeparationQuotient.norm_mk]
  have hnorm_sq : ‖t m - sL2‖ ^ 2 ≤ ((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ m) ^ 2 := by
    rw [norm_sq_eq_integral]
    have hfun : (fun x => ‖(t m - sL2).val.val x‖ ^ 2) = fun x => ‖s_fun x - (t m).val.val x‖ ^ 2 := by
      ext x
      rw [val_sub]
      exact congrArg (fun r : ℝ => r ^ 2) (norm_sub_rev _ _)
    rw [hfun]
    have hle_ofReal : ENNReal.ofReal (∫ x, ‖s_fun x - (t m).val.val x‖ ^ 2 ∂μ) ≤
        ENNReal.ofReal (((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ m) ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hs_diff_int m) (Eventually.of_forall fun _ => sq_nonneg _)]
      exact hs_diff_lintegral m
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hle_ofReal
  have hnorm_le : ‖t m - sL2‖ ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ m := by
    nlinarith [norm_nonneg (t m - sL2), show (0 : ℝ) ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ m by positivity]
  have hlt : (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ m < ε := by
    have := hM m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  exact hnorm_le.trans_lt hlt

end SectionL2

end Construction

section MainEquiv

variable {𝕜 : Type} [RCLike 𝕜] {X : Type} [MeasurableSpace X] (μ : Measure X)
  {H : X → Type} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace 𝕜 (H x)]
  {S : Submodule 𝕜 (∀ x, H x)} {hS : IsMeasurableField S}

lemma exists_concrete_directIntegral [∀ x, CompleteSpace (H x)] :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace 𝕜 K)
      (_ : CompleteSpace K) (j : l2Submodule μ S hS →ₗ[𝕜] K),
      IsDirectIntegral μ j := by
  let K := SeparationQuotient (SectionL2 𝕜 X μ H S hS)
  haveI : CompleteSpace K := SectionL2.complete_quotient
  let j : l2Submodule μ S hS →ₗ[𝕜] K :=
    { toFun := fun s => SeparationQuotient.mk ⟨s⟩
      map_add' := fun s t => by
        rw [show (⟨s + t⟩ : SectionL2 𝕜 X μ H S hS) = ⟨s⟩ + ⟨t⟩ from
          SectionL2.ext (SectionL2.val_add ⟨s⟩ ⟨t⟩).symm, SeparationQuotient.mk_add]
      map_smul' := fun c s => by
        rw [show (⟨c • s⟩ : SectionL2 𝕜 X μ H S hS) = c • ⟨s⟩ from
          SectionL2.ext (SectionL2.val_smul c ⟨s⟩).symm,
          SeparationQuotient.mk_smul, RingHom.id_apply] }
  refine ⟨K, inferInstance, inferInstance, inferInstance, j, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨w, hw⟩ := SeparationQuotient.surjective_mk v
    exact ⟨w.val, hw⟩
  · intro s t
    change SeparationQuotient.mk (⟨s⟩ : SectionL2 𝕜 X μ H S hS) =
      SeparationQuotient.mk ⟨t⟩ ↔ _
    rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, dist_eq_norm]
    have hsub : (⟨s⟩ : SectionL2 𝕜 X μ H S hS) - ⟨t⟩ = ⟨s - t⟩ := SectionL2.ext (SectionL2.val_sub _ _)
    rw [hsub, SectionL2.norm_eq_zero_iff_ae_eq_zero]
    exact eventually_congr (Eventually.of_forall fun x => by
      change (s - t).val x = 0 ↔ s.val x = t.val x
      simp [sub_eq_zero])
  · intro s t
    change inner 𝕜 (SeparationQuotient.mk (⟨s⟩ : SectionL2 𝕜 X μ H S hS))
      (SeparationQuotient.mk ⟨t⟩) = _
    rw [SeparationQuotient.inner_mk_mk (𝕜 := 𝕜)]
    exact SectionL2.inner_eq _ _

lemma directIntegral_norm_sq {D : Submodule 𝕜 (∀ x, H x)}
    (hD : ∀ s, s ∈ D ↔ s ∈ S ∧ Integrable (fun x => ‖s x‖ ^ 2) μ)
    {hS : IsMeasurableField S}
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    {j : D →ₗ[𝕜] K} (hj : IsDirectIntegral μ j) (s : D) :
    ‖j s‖ ^ 2 = ∫ x, ‖s.val x‖ ^ 2 ∂μ := by
  have hs_int : Integrable (fun x => inner 𝕜 (s.val x) (s.val x)) μ := by
    have hs1 : s.val ∈ l2Submodule μ S hS := (hD s.val).mp s.prop
    exact integrable_inner_of_l2 μ hS hs1 hs1
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), hj.2.2 s s]
  have heq : RCLike.re (∫ x, inner 𝕜 (s.val x) (s.val x) ∂μ) =
      ∫ x, RCLike.re (inner 𝕜 (s.val x) (s.val x)) ∂μ :=
    (ContinuousLinearMap.integral_comp_comm (RCLike.reCLM : 𝕜 →L[ℝ] ℝ) hs_int).symm
  rw [heq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change RCLike.re (inner 𝕜 (s.val x) (s.val x)) = ‖s.val x‖ ^ 2
  rw [inner_self_eq_norm_sq_to_K]
  simp

lemma directIntegral_implies_universal {D : Submodule 𝕜 (∀ x, H x)}
    (hD : ∀ s, s ∈ D ↔ s ∈ S ∧ Integrable (fun x => ‖s x‖ ^ 2) μ)
    (hS : IsMeasurableField S)
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    {j : D →ₗ[𝕜] K} (hj : IsDirectIntegral μ j) :
    HasUniversalProperty μ j := by
  refine ⟨fun s => (directIntegral_norm_sq (hS := hS) μ hD hj s).le, ?_⟩
  intro L _ _ _ f hf
  classical
  have hj_surj := hj.1
  let pick : K → D := fun v => Classical.choose (hj_surj v)
  have hpick : ∀ v, j (pick v) = v := fun v => Classical.choose_spec (hj_surj v)
  have hf_wd : ∀ s t : D, j s = j t → f s = f t := by
    intro s t hst
    have hsub : j (s - t) = 0 := by rw [map_sub, hst, sub_self]
    have hint0 : ∫ x, ‖(s - t).val x‖ ^ 2 ∂μ = 0 := by
      rw [← directIntegral_norm_sq (hS := hS) μ hD hj (s - t), hsub, norm_zero, sq, mul_zero]
    have hfn : ‖f (s - t)‖ ^ 2 ≤ 0 := (hf (s - t)).trans hint0.le
    have hfz : ‖f (s - t)‖ = 0 := by nlinarith [norm_nonneg (f (s - t))]
    rw [norm_eq_zero, map_sub, sub_eq_zero] at hfz
    exact hfz
  let A_lin : K →ₗ[𝕜] L :=
    { toFun := fun v => f (pick v)
      map_add' := fun v w => by
        rw [← map_add]
        refine hf_wd (pick (v + w)) (pick v + pick w) ?_
        rw [map_add, hpick, hpick, hpick]
      map_smul' := fun c v => by
        rw [← map_smul]
        exact hf_wd (pick (c • v)) (c • pick v) (by rw [map_smul, hpick, hpick]) }
  have hA_apply : ∀ s : D, A_lin (j s) = f s := fun s => hf_wd (pick (j s)) s (hpick (j s))
  have hA_bound : ∀ v : K, ‖A_lin v‖ ≤ 1 * ‖v‖ := by
    intro v
    rw [one_mul, ← hpick v, hA_apply]
    have hsq : ‖f (pick v)‖ ^ 2 ≤ ‖j (pick v)‖ ^ 2 := by
      rw [directIntegral_norm_sq (hS := hS) μ hD hj (pick v)]
      exact hf (pick v)
    nlinarith [norm_nonneg (f (pick v)), norm_nonneg (j (pick v))]
  let A : K →L[𝕜] L := A_lin.mkContinuous 1 hA_bound
  refine ⟨A, ⟨LinearMap.mkContinuous_norm_le _ zero_le_one _, fun s => hA_apply s⟩, ?_⟩
  rintro A' ⟨_, hA'⟩
  ext v
  obtain ⟨s, rfl⟩ := hj_surj v
  change A' (j s) = A (j s)
  rw [hA' s]
  simp only [A, LinearMap.mkContinuous_apply, hA_apply s]

lemma universal_implies_directIntegral {D : Submodule 𝕜 (∀ x, H x)}
    (hD : ∀ s, s ∈ D ↔ s ∈ S ∧ Integrable (fun x => ‖s x‖ ^ 2) μ)
    (hS : IsMeasurableField S)
    {K₀ : Type} [NormedAddCommGroup K₀] [InnerProductSpace 𝕜 K₀] [CompleteSpace K₀]
    {j₀ : D →ₗ[𝕜] K₀} (hj₀ : IsDirectIntegral μ j₀)
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    {j : D →ₗ[𝕜] K} (hj : HasUniversalProperty μ j) :
    IsDirectIntegral μ j := by
  have hj₀_univ := directIntegral_implies_universal μ hD hS hj₀
  rcases hj.2 K₀ j₀ (fun s => (directIntegral_norm_sq (hS := hS) μ hD hj₀ s).le) with ⟨A, ⟨hAnorm, hAeq⟩, _⟩
  rcases hj₀_univ.2 K j hj.1 with ⟨B, ⟨hBnorm, hBeq⟩, _⟩
  have hBA_id : B.comp A = ContinuousLinearMap.id 𝕜 K := by
    have huniq := hj.2 K j hj.1
    have h1 : B.comp A = ContinuousLinearMap.id 𝕜 K := by
      have hcomp_norm : ‖B.comp A‖ ≤ 1 :=
        (B.opNorm_comp_le A).trans (mul_le_one₀ hBnorm (norm_nonneg _) hAnorm)
      have hid_norm : ‖ContinuousLinearMap.id 𝕜 K‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hBA_eq := huniq.unique ⟨hcomp_norm, fun s => by simp [hAeq, hBeq]⟩
        ⟨hid_norm, fun s => rfl⟩
      exact hBA_eq
    exact h1
  have hAB_id : A.comp B = ContinuousLinearMap.id 𝕜 K₀ := by
    have huniq := hj₀_univ.2 K₀ j₀ (fun s => (directIntegral_norm_sq (hS := hS) μ hD hj₀ s).le)
    have hcomp_norm : ‖A.comp B‖ ≤ 1 :=
      (A.opNorm_comp_le B).trans (mul_le_one₀ hAnorm (norm_nonneg _) hBnorm)
    have hid_norm : ‖ContinuousLinearMap.id 𝕜 K₀‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact huniq.unique ⟨hcomp_norm, fun s => by simp [hAeq, hBeq]⟩ ⟨hid_norm, fun s => rfl⟩
  have hA_iso : ∀ v : K, ‖A v‖ = ‖v‖ := by
    intro v
    refine le_antisymm ?_ ?_
    · exact (A.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hAnorm)
    · have h1 : B (A v) = v := by
        have := congrArg (fun T : K →L[𝕜] K => T v) hBA_id
        simpa using this
      calc ‖v‖ = ‖B (A v)‖ := by rw [h1]
        _ ≤ ‖B‖ * ‖A v‖ := B.le_opNorm (A v)
        _ ≤ 1 * ‖A v‖ := mul_le_mul_of_nonneg_right hBnorm (norm_nonneg _)
        _ = ‖A v‖ := one_mul _
  let A_li : K →ₗᵢ[𝕜] K₀ := ⟨A.toLinearMap, hA_iso⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v
    obtain ⟨s, hs⟩ := hj₀.1 (A v)
    refine ⟨s, ?_⟩
    have h1 := congrArg B hs
    rw [hBeq s] at h1
    have h2 : B (A v) = v := by
      have := congrArg (fun T : K →L[𝕜] K => T v) hBA_id
      simpa using this
    rwa [h2] at h1
  · intro s t
    rw [← hj₀.2.1 s t]
    constructor
    · intro hst
      rw [← hAeq s, ← hAeq t, hst]
    · intro hst
      have h1 := congrArg B hst
      simpa [hBeq] using h1
  · intro s t
    calc inner 𝕜 (j s) (j t)
      _ = inner 𝕜 (A_li (j s)) (A_li (j t)) := (A_li.inner_map_map (j s) (j t)).symm
      _ = inner 𝕜 (j₀ s) (j₀ t) := by simp [A_li, hAeq]
      _ = ∫ x, inner 𝕜 (s.val x) (t.val x) ∂μ := hj₀.2.2 s t

lemma directIntegral_unique {D : Submodule 𝕜 (∀ x, H x)}
    (hD : ∀ s, s ∈ D ↔ s ∈ S ∧ Integrable (fun x => ‖s x‖ ^ 2) μ)
    (hS : IsMeasurableField S)
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    {j : D →ₗ[𝕜] K} (hj : IsDirectIntegral μ j)
    {L : Type} [NormedAddCommGroup L] [InnerProductSpace 𝕜 L]
    {k : D →ₗ[𝕜] L} (hk : IsDirectIntegral μ k) :
    ∃! U : K ≃ₗᵢ[𝕜] L, ∀ s, U (j s) = k s := by
  classical
  have hj_surj := hj.1
  let pick : K → D := fun v => Classical.choose (hj_surj v)
  have hpick : ∀ v, j (pick v) = v := fun v => Classical.choose_spec (hj_surj v)
  have hk_wd : ∀ s t : D, j s = j t → k s = k t := by
    intro s t hst
    rw [hk.2.1]
    exact (hj.2.1 s t).mp hst
  let U_li : K →ₗᵢ[𝕜] L :=
    { toFun := fun v => k (pick v)
      map_add' := fun v w => by
        rw [← map_add]
        exact hk_wd (pick (v + w)) (pick v + pick w) (by rw [map_add, hpick, hpick, hpick])
      map_smul' := fun c v => by
        rw [← map_smul]
        exact hk_wd (pick (c • v)) (c • pick v) (by rw [map_smul, hpick, hpick])
      norm_map' := fun v => by
        change ‖k (pick v)‖ = ‖v‖
        have hsq : ‖k (pick v)‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [directIntegral_norm_sq (hS := hS) μ hD hk (pick v),
            ← directIntegral_norm_sq (hS := hS) μ hD hj (pick v), hpick v]
        nlinarith [norm_nonneg (k (pick v)), norm_nonneg v] }
  have hU_apply : ∀ s : D, U_li (j s) = k s := fun s => hk_wd (pick (j s)) s (hpick (j s))
  have hU_surj : Function.Surjective U_li := by
    intro w
    obtain ⟨s, rfl⟩ := hk.1 w
    exact ⟨j s, hU_apply s⟩
  let U : K ≃ₗᵢ[𝕜] L := LinearIsometryEquiv.ofSurjective U_li hU_surj
  refine ⟨U, fun s => hU_apply s, ?_⟩
  intro U' hU'
  ext v
  obtain ⟨s, rfl⟩ := hj_surj v
  change U' (j s) = U (j s)
  rw [hU' s]
  exact (hU_apply s).symm

lemma directIntegral_integratesOperators {D : Submodule 𝕜 (∀ x, H x)}
    (hD : ∀ s, s ∈ D ↔ s ∈ S ∧ Integrable (fun x => ‖s x‖ ^ 2) μ)
    (hS : IsMeasurableField S)
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    {j : D →ₗ[𝕜] K} (hj : IsDirectIntegral μ j) :
    IntegratesOperators μ S j := by
  intro T hT_S ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  have hT_ae : ∀ᵐ x ∂μ, ‖T x‖ ≤ C' := hC.mono fun x hx => hx.trans (le_max_left C 0)
  have ht_mem : ∀ s : D, (fun x => T x (s.val x)) ∈ D := by
    intro s
    rw [hD]
    have h1 : (fun x => T x (s.val x)) ∈ S := hT_S s.val ((hD s.val).mp s.prop).1
    refine ⟨h1, ?_⟩
    have hm : AEStronglyMeasurable (fun x => ‖T x (s.val x)‖ ^ 2) μ :=
      (measurable_norm_sq_of_field S hS h1).aestronglyMeasurable
    refine Integrable.mono' ((((hD s.val).mp s.prop).2).const_mul (C' ^ 2)) hm ?_
    filter_upwards [hT_ae] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle1 : ‖T x (s.val x)‖ ≤ C' * ‖s.val x‖ :=
      (ContinuousLinearMap.le_opNorm (T x) (s.val x)).trans
        (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    have hsq : ‖T x (s.val x)‖ ^ 2 ≤ (C' * ‖s.val x‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (T x (s.val x)), mul_nonneg hC'_nonneg (norm_nonneg (s.val x))]) hle1
    simpa [mul_pow] using hsq
  let t_of : D → D := fun s => ⟨fun x => T x (s.val x), ht_mem s⟩
  have ht_add : ∀ s₁ s₂ : D, t_of (s₁ + s₂) = t_of s₁ + t_of s₂ := by
    intro s₁ s₂
    ext x
    simp [t_of]
  have ht_smul : ∀ (c : 𝕜) (s : D), t_of (c • s) = c • t_of s := by
    intro c s
    ext x
    simp [t_of]
  classical
  have hj_surj := hj.1
  let pick : K → D := fun v => Classical.choose (hj_surj v)
  have hpick : ∀ v, j (pick v) = v := fun v => Classical.choose_spec (hj_surj v)
  have hwd : ∀ s₁ s₂ : D, j s₁ = j s₂ → j (t_of s₁) = j (t_of s₂) := by
    intro s₁ s₂ h12
    rw [hj.2.1]
    have hae := (hj.2.1 s₁ s₂).mp h12
    filter_upwards [hae] with x hx
    simp [t_of, hx]
  let A_lin : K →ₗ[𝕜] K :=
    { toFun := fun v => j (t_of (pick v))
      map_add' := fun v w => by
        rw [← map_add, ← ht_add]
        exact hwd (pick (v + w)) (pick v + pick w) (by rw [map_add, hpick, hpick, hpick])
      map_smul' := fun c v => by
        simp only [RingHom.id_apply]
        rw [← map_smul, ← ht_smul]
        exact hwd (pick (c • v)) (c • pick v) (by rw [map_smul, hpick, hpick]) }
  have hA_apply : ∀ s : D, A_lin (j s) = j (t_of s) := fun s => hwd (pick (j s)) s (hpick (j s))
  have hA_bound : ∀ v : K, ‖A_lin v‖ ≤ C' * ‖v‖ := by
    intro v
    rw [← hpick v, hA_apply]
    have hsq : ‖j (t_of (pick v))‖ ^ 2 ≤ (C' * ‖j (pick v)‖) ^ 2 := by
      rw [directIntegral_norm_sq (hS := hS) μ hD hj (t_of (pick v)),
        mul_pow, directIntegral_norm_sq (hS := hS) μ hD hj (pick v), ← integral_const_mul]
      refine integral_mono_ae (((hD _).mp (ht_mem (pick v))).2)
        ((((hD (pick v).val).mp (pick v).prop).2).const_mul (C' ^ 2)) ?_
      filter_upwards [hT_ae] with x hx
      have hle1 : ‖(t_of (pick v)).val x‖ ≤ C' * ‖(pick v).val x‖ :=
        (ContinuousLinearMap.le_opNorm (T x) ((pick v).val x)).trans
          (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      have hsq' := sq_le_sq'
        (by linarith [norm_nonneg ((t_of (pick v)).val x), mul_nonneg hC'_nonneg (norm_nonneg ((pick v).val x))])
        hle1
      simpa [mul_pow] using hsq'
    nlinarith [norm_nonneg (j (t_of (pick v))), mul_nonneg hC'_nonneg (norm_nonneg (j (pick v)))]
  let A : K →L[𝕜] K := A_lin.mkContinuous C' hA_bound
  refine ⟨A, fun s => ⟨t_of s, fun x => rfl, hA_apply s⟩, ?_⟩
  intro A' hA'
  ext v
  obtain ⟨s, rfl⟩ := hj_surj v
  rcases hA' s with ⟨t, ht_eq, hA's⟩
  have hteq : t = t_of s := by
    ext x
    exact ht_eq x
  change A' (j s) = A (j s)
  rw [hA's, hteq]
  simp only [A, LinearMap.mkContinuous_apply, hA_apply s]

end MainEquiv

end OMA.P_mse_2378141

theorem OMA.solution : type_of% @OMA.S_mse_2378141.main := by
  intro 𝕜 _ X _ μ H _ _ _ S hS
  let D := OMA.P_mse_2378141.l2Submodule μ S hS
  have hD : ∀ s, s ∈ D ↔ s ∈ S ∧ MeasureTheory.Integrable (fun x => ‖s x‖ ^ 2) μ :=
    fun s => Iff.rfl
  obtain ⟨K₀, instN₀, instI₀, instC₀, j₀, hj₀⟩ :=
    OMA.P_mse_2378141.exists_concrete_directIntegral μ (hS := hS)
  refine ⟨D, hD, ⟨K₀, instN₀, instI₀, instC₀, j₀, hj₀⟩, ?_⟩
  intro K _ _ _ j
  refine ⟨?_, ?_⟩
  · constructor
    · exact OMA.P_mse_2378141.directIntegral_implies_universal μ hD hS
    · exact OMA.P_mse_2378141.universal_implies_directIntegral μ hD hS hj₀
  · intro hj
    refine ⟨?_, OMA.P_mse_2378141.directIntegral_integratesOperators μ hD hS hj⟩
    intro L _ _ _ k hk
    exact OMA.P_mse_2378141.directIntegral_unique μ hD hS hj hk
