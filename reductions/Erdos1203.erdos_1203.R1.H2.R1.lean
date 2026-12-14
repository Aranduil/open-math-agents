import OMAReductions.R_Erdos1203_erdos_1203_R1

/-!
# Exact `M = 0` Discharge and Dyadic Growth Split (`M = 1` vs. `M = 2^r`) for `Erdos1203.erdos_1203.R1.H2`

Unconditionally proves:
1. `M = 0`: `0 * Nat.log 2 3 = 0 ≤ ...` holds for every `n : ℕ` with witness `k = 3`.
2. Monotonicity in `M`: `M ≤ 2 ^ M` transfers the bound from `2 ^ M` down to `M`.

Splits `OMA.R_Erdos1203_erdos_1203_R1.H2` cleanly into:
- `H1`: unit-constant bound `M = 1`;
- `H2`: dyadic bounds `M = 2 ^ r` (`1 ≤ r`).
-/

namespace OMA.R_Erdos1203_erdos_1203_R1_H2_R1

/-- Unit-constant bound (`M = 1`) for the pure-`ℕ` prime-factor count core. -/
def H1 : Prop :=
  ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ k : ℕ, 3 ≤ k ∧ Nat.log 2 k ≤ (n + k).primeFactors.card * (Nat.log 2 (Nat.log 2 k) + 1)

/-- Dyadic bounds (`M = 2 ^ r`, `1 ≤ r`) for the pure-`ℕ` prime-factor count core. -/
def H2 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ k : ℕ, 3 ≤ k ∧ 2 ^ r * Nat.log 2 k ≤ (n + k).primeFactors.card * (Nat.log 2 (Nat.log 2 k) + 1)

theorem main : H1 → H2 → OMA.R_Erdos1203_erdos_1203_R1.H2 := by
  intro h1 hdyad M
  by_cases hM0 : M = 0
  · subst hM0
    exact ⟨0, fun n _ => ⟨3, le_rfl, by simp⟩⟩
  · by_cases hM1 : M = 1
    · subst hM1
      obtain ⟨N₀, hN₀⟩ := h1
      refine ⟨N₀, fun n hn => ?_⟩
      obtain ⟨k, hk, hle⟩ := hN₀ n hn
      exact ⟨k, hk, by simpa only [one_mul] using hle⟩
    · obtain ⟨N₀, hN₀⟩ := hdyad M (by omega)
      have hMle : M ≤ 2 ^ M := Nat.le_of_lt Nat.lt_two_pow_self
      refine ⟨N₀, fun n hn => ?_⟩
      obtain ⟨k, hk, hle⟩ := hN₀ n hn
      exact ⟨k, hk, le_trans (Nat.mul_le_mul_right _ hMle) hle⟩

end OMA.R_Erdos1203_erdos_1203_R1_H2_R1
