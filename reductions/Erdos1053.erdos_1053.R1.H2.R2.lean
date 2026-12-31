import OMAReductions.R_Erdos1053_erdos_1053_R1

/-!
# Unconditional `2 ≤ k` Multiperfect Lower Bound, Dyadic Constant Reduction (`C = 2^m`), and `C = 1` vs. `2 ≤ C` Split for `Erdos1053.erdos_1053.R1.H2`

Unconditionally proves:
1. For every `n ≥ 2` satisfying `σ 1 n = k * n`, since `1` and `n` are distinct divisors of `n`,
   `n + 1 ≤ σ 1 n = k * n`, forcing `2 ≤ k`.
2. Since `C ≤ 2 ^ C` implies `2 ^ (2 ^ (C * k)) ≤ 2 ^ (2 ^ (2 ^ C * k))`, every constant `C ≥ 2`
   follows from the dyadic constant `2 ^ C`.

Splits `Erdos1053.erdos_1053.R1.H2` cleanly into:
- `H1`: base constant `C = 1` (`2 ≤ n`, `2 ≤ k`);
- `H2`: dyadic constants `C = 2 ^ m` (`1 ≤ m`, `2 ≤ n`, `2 ≤ k`).
-/

namespace OMA.R_Erdos1053_erdos_1053_R1_H2_R2

open scoped ArithmeticFunction.sigma

private lemma two_le_k_of_sigma_eq {n k : ℕ} (hn2 : 2 ≤ n) (h : σ 1 n = k * n) : 2 ≤ k := by
  have h1 : (1 : ℕ) ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hn : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
  have hne : (1 : ℕ) ≠ n := by omega
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact hn
  have hsum : 1 + n ≤ σ 1 n := by
    rw [ArithmeticFunction.sigma_apply]
    have hle := Finset.sum_le_sum_of_subset (f := fun d => d ^ 1) hsub
    rw [Finset.sum_pair hne] at hle
    simpa only [pow_one] using hle
  rw [h] at hsum
  nlinarith

/-- Base double-exponential lower bound (`C = 1`, `2 ≤ n`, `2 ≤ k`). -/
def H1 : Prop :=
  ∃ N : ℕ, 2 ≤ N ∧ ∀ n k : ℕ, N ≤ n → 2 ≤ k → σ 1 n = k * n → 2 ^ (2 ^ k) ≤ n

/-- Dyadic double-exponential lower bounds (`C = 2 ^ m`, `1 ≤ m`, `2 ≤ n`, `2 ≤ k`). -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, 2 ≤ N ∧ ∀ n k : ℕ, N ≤ n → 2 ≤ k → σ 1 n = k * n →
    2 ^ (2 ^ (2 ^ m * k)) ≤ n

theorem main : H1 → H2 → OMA.R_Erdos1053_erdos_1053_R1.H2 := by
  intro h1 hdyad C hC
  by_cases hC1 : C = 1
  · subst hC1
    obtain ⟨N, hN2, hN⟩ := h1
    refine ⟨N, fun n k hn _ hsig => ?_⟩
    simpa only [one_mul] using hN n k hn (two_le_k_of_sigma_eq (by omega) hsig) hsig
  · obtain ⟨N, hN2, hN⟩ := hdyad C (by omega)
    have hle : C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
    refine ⟨N, fun n k hn _ hsig => ?_⟩
    have h2k : 2 ≤ k := two_le_k_of_sigma_eq (by omega) hsig
    have hpow : 2 ^ (2 ^ (C * k)) ≤ 2 ^ (2 ^ (2 ^ C * k)) :=
      Nat.pow_le_pow_right (by norm_num)
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right k hle))
    exact hpow.trans (hN n k hn h2k hsig)

end OMA.R_Erdos1053_erdos_1053_R1_H2_R2
