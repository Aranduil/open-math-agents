import OMAStatements.S_mo_166285
import Mathlib

open Filter
open scoped Topology

open OMA.S_mo_166285 in
theorem OMA.solution : type_of% @OMA.S_mo_166285.main := by
  intro a L hs hlim
  classical
  -- property of the radius
  have hprop : ∀ n : ℕ, ∀ k > n, |a k| * (2 * (radius a n : ℝ)) ^ k ≤ 1 := by
    intro n
    have hne : ((Finset.range (n + 1)).filter fun (r : ℕ) =>
        ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1).Nonempty := by
      refine ⟨0, Finset.mem_filter.mpr ⟨by simp, fun k hk => ?_⟩⟩
      have : k ≠ 0 := by omega
      simp [this]
    obtain ⟨r, hr, hr'⟩ := Finset.exists_mem_eq_sup _ hne id
    have : radius a n = r := by
      unfold radius; rw [hr']; rfl
    rw [this]
    exact (Finset.mem_filter.mp hr).2
  have hge : ∀ R : ℕ, ∃ N, ∀ n ≥ N, R ≤ radius a n := by
    intro R
    have hsum : Summable fun k => a k * (2 * (R : ℝ)) ^ k := hs _
    have ht := hsum.tendsto_atTop_zero
    have hev : ∀ᶠ k in atTop, |a k * (2 * (R : ℝ)) ^ k| < 1 :=
      by
        have h0 := ht.abs
        rw [abs_zero] at h0
        exact h0.eventually (gt_mem_nhds one_pos)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨max N R, fun n hn => ?_⟩
    have hmem : R ∈ ((Finset.range (n + 1)).filter fun (r : ℕ) =>
        ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1) := by
      refine Finset.mem_filter.mpr ⟨by simp; omega, fun k hk => ?_⟩
      have := hN k (by omega)
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (2 * (R:ℝ)) ^ k)] at this
      exact this.le
    unfold radius
    exact Finset.le_sup (f := id) hmem
  have hr : Tendsto (fun n => (radius a n : ℝ)) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    obtain ⟨N, hN⟩ := hge ⌈b⌉₊
    filter_upwards [eventually_ge_atTop N] with n hn
    calc b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
      _ ≤ _ := by exact_mod_cast hN n hn
  have h1 : Tendsto (fun n => ∑' k, a k * (radius a n : ℝ) ^ k) atTop (𝓝 L) := hlim.comp hr
  -- tail
  have htail : ∀ n : ℕ, ‖∑' k, a (k + (n + 1)) * (radius a n : ℝ) ^ (k + (n + 1))‖ ≤ (1/2) ^ n := by
    intro n
    have hg : HasSum (fun k : ℕ => (1/2 : ℝ) ^ (n + 1) * (1/2) ^ k) ((1/2) ^ (n+1) * 2) :=
      hasSum_geometric_two.mul_left _
    refine (tsum_of_norm_bounded hg fun k => ?_).trans (by
      rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n])
    have h0 := hprop n (k + (n + 1)) (by omega)
    rw [mul_pow, ← mul_assoc] at h0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (radius a n : ℝ) ^ (k + (n + 1)))]
    have h2 : (0:ℝ) < 2 ^ (k + (n+1)) := by positivity
    have : |a (k + (n + 1))| * (radius a n : ℝ) ^ (k + (n + 1)) ≤ (1/2) ^ (k + (n+1)) := by
      refine le_of_mul_le_mul_left ?_ h2
      have e : (2:ℝ) ^ (k + (n+1)) * (1/2) ^ (k + (n+1)) = 1 := by
        rw [← mul_pow]; norm_num
      rw [e]
      calc _ = |a (k + (n + 1))| * 2 ^ (k + (n + 1)) * (radius a n : ℝ) ^ (k + (n + 1)) := by ring
        _ ≤ 1 := h0
    calc _ ≤ (1/2:ℝ) ^ (k + (n+1)) := this
      _ = _ := by rw [pow_add]; ring
  have h2 : Tendsto (fun n : ℕ => ∑' k, a (k + (n + 1)) * (radius a n : ℝ) ^ (k + (n + 1))) atTop (𝓝 0) := by
    refine squeeze_zero_norm htail ?_
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h3 := h1.sub h2
  simp only [sub_zero] at h3
  refine h3.congr fun n => ?_
  unfold approximation
  have := hs (radius a n : ℝ)
  rw [← Summable.sum_add_tsum_nat_add (n + 1) this]
  ring
