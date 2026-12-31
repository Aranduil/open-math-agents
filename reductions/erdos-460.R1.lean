import OMAStatements.S_erdos_460

/-!
# Unconditional `M ≤ 1` Discharge (`1 ≤ partialSum n` for `n ≥ 2`) and Dyadic Divergence Reduction of `erdos-460`

Unconditionally proves:
1. `a n 1 = 1` for every `n : ℕ`, and every summand in `partialSum n` is nonnegative.
2. Consequently, `0 ≤ partialSum n` for all `n` and `1 ≤ partialSum n` for all `n ≥ 2` (from the
   `i = 1` term `1 / 1 = 1`), discharging all thresholds `M ≤ 1` unconditionally.
3. Eliminating `Filter.Tendsto` via `Filter.tendsto_atTop_atTop` and dominating arbitrary real
   thresholds `C : ℝ` by dyadic powers `2 ^ r` splits `OMA.S_erdos_460.main` cleanly into:
   - `H1`: eventual exceedance `2 ≤ partialSum n` (`M = 2`);
   - `H2`: eventual dyadic exceedances `(2 ^ r : ℝ) ≤ partialSum n` (`2 ≤ r`).
-/

namespace OMA.R_erdos_460_R1

open OMA.S_erdos_460 Filter

private lemma a_one (n : ℕ) : a n 1 = 1 := by
  unfold a
  rw [Nat.strongRec]
  simp

private lemma partialSum_ge_one {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) ≤ partialSum n := by
  unfold partialSum
  have h1mem : (1 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hnonneg : ∀ i ∈ Finset.range n,
      (0 : ℝ) ≤ if 0 < a n i ∧ a n i < n then (1 : ℝ) / (a n i : ℝ) else 0 := by
    intro i _
    split_ifs
    · positivity
    · exact le_rfl
  have hsingle := Finset.single_le_sum hnonneg h1mem
  rw [a_one n, if_pos (by omega)] at hsingle
  simpa using hsingle

/-- Eventual exceedance `2 ≤ partialSum n` (`M = 2`). -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (2 : ℝ) ≤ partialSum n

/-- Eventual dyadic exceedances `(2 ^ r : ℝ) ≤ partialSum n` (`2 ≤ r`). -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ((2 ^ r : ℕ) : ℝ) ≤ partialSum n

theorem main : H1 → H2 → type_of% @OMA.S_erdos_460.main := by
  intro h2 hdyad
  rw [tendsto_atTop_atTop]
  intro b
  by_cases hb1 : b ≤ 1
  · exact ⟨2, fun n hn => le_trans hb1 (partialSum_ge_one hn)⟩
  · by_cases hb2 : b ≤ 2
    · obtain ⟨N, hN⟩ := h2
      exact ⟨N, fun n hn => le_trans hb2 (hN n hn)⟩
    · obtain ⟨m, hm⟩ := exists_nat_gt b
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm1 : m ≤ 1 := by omega
        have hm1R : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
        linarith
      obtain ⟨N, hN⟩ := hdyad m hm2
      have hpow : (m : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
      exact ⟨N, fun n hn => le_trans (le_trans hm.le hpow) (hN n hn)⟩

end OMA.R_erdos_460_R1
