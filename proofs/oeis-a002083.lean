import OMAStatements.S_oeis_a002083
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.MonotoneConvergence

open OMA.S_oeis_a002083 Filter Set in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a002083.main := by
  have un (n : ℕ) : u (n + 2) = 2 * u (n + 1) - u (n / 2) := by rw [u]
  have ad (n : ℕ) : a (n + 2) = u (n + 1) - u n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | n
      · norm_num [a, u]
      · norm_num [a, u]
      · change a ((n + 1) + 3) = u ((n + 1) + 2) - u (n + 2)
        rw [a, un (n + 1), ih (n + 1) (by omega)]
        have := un n
        by_cases he : (n + 1 + 2) % 2 = 0
        · rw [if_pos he, show (n + 1 + 2) / 2 = n / 2 + 2 by omega, show (n + 1) / 2 = n / 2 + 1 by omega, ih (n / 2) (by omega)]; omega
        · rw [if_neg he, show (n + 1) / 2 = n / 2 by omega]; omega
  have um : ∀ n m, m ≤ n → u m ≤ u n := fun n => by
    induction n with
    | zero => intro m hm; simp [show m = 0 by omega]
    | succ n ih =>
      intro m hm
      by_cases he : m = n + 1
      · simp [he]
      · refine (ih m (by omega)).trans ?_
        cases n with
        | zero => norm_num [u]
        | succ n => rw [un n]; have := ih (n / 2) (by omega); omega
  have up (n : ℕ) : 0 ≤ u n := by simpa [u] using um n 0 (Nat.zero_le n)
  have na : Antitone normalizedU := antitone_nat_of_succ_le fun n => by
    have h0 : (0 : ℝ) ≤ (u (n / 2) : ℝ) := by exact_mod_cast up (n / 2)
    unfold normalizedU
    rw [un n, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, pow_succ]
    have hpow : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    exact (div_le_div_iff₀ (by positivity) hpow).2 (by nlinarith)
  have nl : Tendsto normalizedU atTop (𝓝 atkinsonNegroSantoro) :=
    tendsto_atTop_ciInf na ⟨0, fun _ ⟨n, e⟩ => e ▸ div_nonneg (by exact_mod_cast up (n + 1)) (by positivity)⟩
  have sd (n : ℕ) : (a (n + 3) : ℝ) / (2 : ℝ) ^ (n + 3 - 3) = 4 * normalizedU (n + 1) - 2 * normalizedU n := by
    rw [show n + 3 = n + 1 + 2 by omega, ad (n + 1), Int.cast_sub]; unfold normalizedU
    rw [show n + 1 + 2 - 3 = n by omega, pow_succ (2 : ℝ) (n + 1), pow_succ (2 : ℝ) n]
    have : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp; ring
  apply (tendsto_add_atTop_iff_nat 3).1
  simpa only [sd, show 4 * atkinsonNegroSantoro - 2 * atkinsonNegroSantoro = 2 * atkinsonNegroSantoro by ring] using
    ((tendsto_const_nhds (x := (4 : ℝ))).mul ((tendsto_add_atTop_iff_nat 1).2 nl)).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul nl)
