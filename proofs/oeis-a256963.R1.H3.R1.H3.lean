import OMAReductions.R_oeis_a256963_R1_H3_R1

-- Step oeis-a256963.R1.H3.R1.H3: hypothesis H3 of reduction oeis-a256963.R1.H3.R1
-- Credit: @benfavre

open Filter Finset
open scoped Topology

theorem OMA.solution : OMA.R_oeis_a256963_R1_H3_R1.H3 := by
  intro v A B hlim
  let S : ℕ → ℝ := fun m => ∑ i ∈ range m, v i
  have hS_lim : Tendsto (fun n : ℕ => S n / (n : ℝ)) atTop (𝓝 0) := hlim
  have hpart : ∀ n : ℕ,
      ∑ i ∈ range n, v i * (i : ℝ) = (n : ℝ) * S n - ∑ m ∈ range n, S (m + 1) := by
    intro n
    induction n with
    | zero => simp [S]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hSn : S (n + 1) = S n + v n := Finset.sum_range_succ v n
      rw [hSn]
      push_cast
      ring
  have havg : Tendsto (fun n : ℕ => (∑ m ∈ range n, S (m + 1)) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε' : 0 < ε / 2 := half_pos hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hS_lim) (ε / 2) hε'
    let C : ℝ := ∑ m ∈ range N, |S (m + 1)|
    have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * C / ε)
    refine ⟨max (max N K) 2, fun n hn => ?_⟩
    have hnN : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hnK : K ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
    have hsum_le : |∑ m ∈ range n, S (m + 1)| ≤ C + (ε / 2) * ((n : ℝ) ^ 2) := by
      calc |∑ m ∈ range n, S (m + 1)|
          ≤ ∑ m ∈ range n, |S (m + 1)| := Finset.abs_sum_le_sum_abs _ _
        _ = (∑ m ∈ range N, |S (m + 1)|) + ∑ m ∈ Finset.Ico N n, |S (m + 1)| := by
            rw [← Finset.sum_range_add_sum_Ico _ hnN]
        _ ≤ C + ∑ m ∈ Finset.Ico N n, (ε / 2) * ((m + 1 : ℕ) : ℝ) := by
            gcongr with m hm
            have hmN : N ≤ m + 1 := by
              have := (Finset.mem_Ico.mp hm).1
              omega
            have hdist := hN (m + 1) hmN
            rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))] at hdist
            have hmul := mul_le_mul_of_nonneg_right hdist.le (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
            rwa [div_mul_cancel₀ _ (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)] at hmul
        _ ≤ C + ∑ _m ∈ Finset.Ico N n, (ε / 2) * (n : ℝ) := by
            gcongr with m hm
            have hmn : m + 1 ≤ n := (Finset.mem_Ico.mp hm).2
            exact_mod_cast hmn
        _ = C + ((n - N : ℕ) : ℝ) * ((ε / 2) * (n : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ C + (n : ℝ) * ((ε / 2) * (n : ℝ)) := by
            gcongr
            exact_mod_cast Nat.sub_le n N
        _ = C + (ε / 2) * (n : ℝ) ^ 2 := by ring
    have hC_lt : C / (n : ℝ) ^ 2 < ε / 2 := by
      have hK_lt : 2 * C / ε < (n : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hnK)
      have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith
      have h2C : 2 * C < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hK_lt
      have h2C2 : 2 * C < ε * (n : ℝ) ^ 2 := by nlinarith
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
      linarith
    calc |∑ m ∈ range n, S (m + 1)| / (n : ℝ) ^ 2
        ≤ (C + (ε / 2) * (n : ℝ) ^ 2) / (n : ℝ) ^ 2 := by gcongr
      _ = C / (n : ℝ) ^ 2 + ε / 2 := by
          rw [add_div, mul_div_cancel_right₀ _ (by positivity : (n : ℝ) ^ 2 ≠ 0)]
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  have hB : Tendsto (fun n : ℕ => B * (S n / (n : ℝ)) * (1 / (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => B * (S n / (n : ℝ))) atTop (𝓝 (B * 0)) :=
      hS_lim.const_mul B
    have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa using h1.mul h2
  have hcomb : Tendsto (fun n : ℕ =>
      A * (S n / (n : ℝ) - (∑ m ∈ range n, S (m + 1)) / (n : ℝ) ^ 2) +
      B * (S n / (n : ℝ)) * (1 / (n : ℝ))) atTop (𝓝 0) := by
    have hA : Tendsto (fun n : ℕ =>
        A * (S n / (n : ℝ) - (∑ m ∈ range n, S (m + 1)) / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
      simpa using (hS_lim.sub havg).const_mul A
    simpa using hA.add hB
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hsplit : ∑ i ∈ range n, v i * (A * (i : ℝ) + B) =
      A * (∑ i ∈ range n, v i * (i : ℝ)) + B * S n := by
    simp only [S, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, hpart n]
  field_simp [hn0]
