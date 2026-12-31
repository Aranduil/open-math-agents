import OMAReductions.R_pointwise_multiple_ergodic_averages_arithmetic_progressions_R1
import Mathlib

/-!
Proof of `OMA.R_pointwise_multiple_ergodic_averages_arithmetic_progressions_R1.H1`:
for any globally periodic transformation `T` (`T^[m] = id`, `m > 0`) and any bounded
functions `f_1, ..., f_k`, the multiple ergodic averages along arithmetic progressions
converge pointwise everywhere to the finite cycle mean `(1 / m) * sum_{r=1}^m g(r)`.
-/


open OMA.S_pointwise_multiple_ergodic_averages_arithmetic_progressions
open OMA.R_pointwise_multiple_ergodic_averages_arithmetic_progressions_R1
open MeasureTheory Filter Topology Finset

private lemma sum_Icc_periodic {g : ℕ → ℂ} {m : ℕ} (hm : 0 < m)
    (hg : ∀ n, g (n + m) = g n) :
    ∀ q r : ℕ,
      ∑ n ∈ Finset.Icc 1 (q * m + r), g n =
        (q : ℂ) * (∑ j ∈ Finset.Icc 1 m, g j) + ∑ j ∈ Finset.Icc 1 r, g j := by
  intro q r
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Icc 1 ((q + 1) * m + r) =
        Finset.Icc 1 (q * m + r) ∪ Finset.Icc (q * m + r + 1) ((q + 1) * m + r) := by
      ext n
      simp only [mem_Icc, mem_union]
      have hle : q * m + r ≤ (q + 1) * m + r := by nlinarith
      omega
    have hdisj : Disjoint (Finset.Icc 1 (q * m + r)) (Finset.Icc (q * m + r + 1) ((q + 1) * m + r)) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [mem_Icc] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj, ih]
    have hblock : ∑ n ∈ Finset.Icc (q * m + r + 1) ((q + 1) * m + r), g n =
        ∑ j ∈ Finset.Icc 1 m, g j := by
      -- Every block of `m` consecutive integers has the same sum of an `m`-periodic function
      have hshift : ∀ a : ℕ, ∑ n ∈ Finset.Icc (a + 1) (a + m), g n = ∑ j ∈ Finset.Icc 1 m, g j := by
        intro a
        induction a with
        | zero => simp
        | succ a iha =>
          have h1 : Finset.Icc (a + 1) (a + 1 + m) =
              insert (a + 1) (Finset.Icc (a + 2) (a + 1 + m)) := by
            ext n; simp only [mem_Icc, mem_insert]; omega
          have h2 : Finset.Icc (a + 1) (a + 1 + m) =
              insert (a + 1 + m) (Finset.Icc (a + 1) (a + m)) := by
            ext n; simp only [mem_Icc, mem_insert]; omega
          have hm1 : a + 1 ∉ Finset.Icc (a + 2) (a + 1 + m) := by simp
          have hm2 : a + 1 + m ∉ Finset.Icc (a + 1) (a + m) := by simp
          have heq : g (a + 1) + ∑ n ∈ Finset.Icc (a + 2) (a + 1 + m), g n =
              g (a + 1 + m) + ∑ n ∈ Finset.Icc (a + 1) (a + m), g n := by
            rw [← Finset.sum_insert hm1, ← h1, h2, Finset.sum_insert hm2]
          rw [hg (a + 1)] at heq
          have hsub : ∑ n ∈ Finset.Icc (a + 2) (a + 1 + m), g n =
              ∑ n ∈ Finset.Icc (a + 1) (a + m), g n := add_left_cancel heq
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsub.trans iha
      have heq_idx : (q + 1) * m + r = (q * m + r) + m := by ring
      rw [heq_idx]
      exact hshift (q * m + r)
    rw [hblock]
    push_cast
    ring

theorem OMA.solution :
    OMA.R_pointwise_multiple_ergodic_averages_arithmetic_progressions_R1.H1 := by
  intro X _ μ _ T _ hper k hk f _ hbdd
  obtain ⟨m, hm, hTm⟩ := hper
  refine Filter.Eventually.of_forall fun x => ?_
  let g : ℕ → ℂ := fun n => ∏ j ∈ Finset.Icc 1 k, f j ((⇑T)^[j * n] x)
  have hg_per : ∀ n, g (n + m) = g n := by
    intro n
    dsimp only [g]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    rw [iterate_mod_period hm hTm x (j * (n + m)), iterate_mod_period hm hTm x (j * n)]
    have hmod : (j * (n + m)) % m = (j * n) % m := by
      rw [mul_add, Nat.add_mul_mod_self_right]
    rw [hmod]
  let S : ℂ := ∑ j ∈ Finset.Icc 1 m, g j
  let L : ℂ := S / (m : ℂ)
  refine ⟨L, ?_⟩
  let M : ℝ := ∑ j ∈ Finset.Icc 1 m, ‖g j‖
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : ℝ := M + ‖S‖
  have hB_nonneg : 0 ≤ B := add_nonneg hM_nonneg (norm_nonneg S)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (B / ε)
  refine ⟨max 1 N₀, fun N hN => ?_⟩
  have hN_pos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_cne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  set q := N / m
  set r := N % m
  have hqr : q * m + r = N := by
    dsimp only [q, r]
    rw [mul_comm]
    exact Nat.div_add_mod N m
  have hr_lt : r < m := Nat.mod_lt N hm
  have hsum : ∑ n ∈ Finset.Icc 1 N, g n = (q : ℂ) * S + ∑ j ∈ Finset.Icc 1 r, g j := by
    rw [← hqr]
    exact sum_Icc_periodic hm hg_per q r
  have hdiff : (∑ n ∈ Finset.Icc 1 N, g n) / (N : ℂ) - L =
      ((∑ j ∈ Finset.Icc 1 r, g j) - (r : ℂ) / (m : ℂ) * S) / (N : ℂ) := by
    rw [hsum]
    dsimp only [L]
    have hN_eq : (N : ℂ) = (q : ℂ) * (m : ℂ) + (r : ℂ) := by exact_mod_cast hqr.symm
    field_simp [hN_cne, hm_ne]
    rw [hN_eq]
    ring
  rw [Complex.dist_eq, hdiff, norm_div, Complex.norm_natCast]
  have hrem_le : ‖∑ j ∈ Finset.Icc 1 r, g j‖ ≤ M := by
    calc
      ‖∑ j ∈ Finset.Icc 1 r, g j‖ ≤ ∑ j ∈ Finset.Icc 1 r, ‖g j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 m, ‖g j‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hr_lt.le)
          (fun _ _ _ => norm_nonneg _)
  have hrm_le : ‖(r : ℂ) / (m : ℂ) * S‖ ≤ ‖S‖ := by
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hr_le : (r : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hr_lt.le)
    calc
      (r : ℝ) / (m : ℝ) * ‖S‖ ≤ 1 * ‖S‖ := mul_le_mul_of_nonneg_right hr_le (norm_nonneg S)
      _ = ‖S‖ := one_mul _
  have hnum_le : ‖(∑ j ∈ Finset.Icc 1 r, g j) - (r : ℂ) / (m : ℂ) * S‖ ≤ B := by
    calc
      ‖(∑ j ∈ Finset.Icc 1 r, g j) - (r : ℂ) / (m : ℂ) * S‖
          ≤ ‖∑ j ∈ Finset.Icc 1 r, g j‖ + ‖(r : ℂ) / (m : ℂ) * S‖ := norm_sub_le _ _
      _ ≤ M + ‖S‖ := add_le_add hrem_le hrm_le
  have hN_gt : B / ε < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast (le_of_max_le_right hN))
  rw [div_lt_iff₀ hN_rpos]
  have hB_lt : B < ε * (N : ℝ) := by
    have := (div_lt_iff₀ hε).mp hN_gt
    linarith
  exact lt_of_le_of_lt hnum_le hB_lt

