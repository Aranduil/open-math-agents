import OMAStatements.S_arxiv_2010_03340
import Mathlib

open OMA.S_arxiv_2010_03340 Filter in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_03340.main := by
  intro mean L η δ hL hη _ _ hmono ⟨c, hc0, hc⟩
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hg : Monotone (timeGrid L η) := fun a b hab => by unfold timeGrid; gcongr
  have hstep : ∀ n : ℕ, timeGrid L η n + 1 / (L : ℝ) = timeGrid L η (n + 1) := fun n => by
    unfold timeGrid; push_cast; ring
  obtain ⟨k, hk, hP⟩ : ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ j, mean (timeGrid L η (k j + 1)) - mean (timeGrid L η (k j)) ≤ c + 1 := by
    refine extraction_of_frequently_atTop
      (P := fun n => mean (timeGrid L η (n + 1)) - mean (timeGrid L η n) ≤ c + 1) fun hev => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    have hgrow : ∀ n, N ≤ n → mean (timeGrid L η N) + n * (c + 1) ≤
        mean (timeGrid L η n) + N * (c + 1) := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => linarith
      | succ n hn ih => push_cast; linarith [not_le.1 (hN n hn)]
    obtain ⟨m, hm⟩ := exists_nat_gt (c * N)
    have h1 := hgrow (m + N) (by omega)
    have h2 := hc (m + N)
    have h3 := hmono (hg (Nat.zero_le N))
    push_cast at h1 h2
    nlinarith
  refine ⟨fun j => k (j ^ 2), hk.comp (Nat.pow_left_strictMono two_ne_zero), ?_, c + 1,
    fun j => ?_⟩
  · refine (Real.limsup_of_not_isBoundedUnder (not_isBoundedUnder_of_tendsto_atTop
      (tendsto_atTop_mono' _ ((eventually_ge_atTop 1).mono fun j hj => ?_)
        (tendsto_natCast_atTop_atTop.atTop_div_const hLr)))).trans_le (by positivity)
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have h : (j : ℝ) ^ 2 ≤ k (j ^ 2) := by exact_mod_cast hk.id_le (j ^ 2)
    rw [le_div_iff₀ hj']
    unfold timeGrid
    beta_reduce
    have := div_le_div_of_nonneg_right h hLr.le
    linarith [show (j : ℝ) / L * j = j ^ 2 / L by ring]
  · simp only [hstep]
    exact ⟨sub_nonneg.2 (hmono (hg (Nat.le_succ _))), hP _⟩
