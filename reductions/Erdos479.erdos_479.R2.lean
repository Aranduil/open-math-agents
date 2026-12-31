import FormalConjectures.ErdosProblems.«479»

/-!
# Reduction for Erdős Problem 479

We unconditionally prove the case `k = 0`: every power of two `n = 2 ^ m` satisfies
`2 ^ m ∣ 2 ^ (2 ^ m)` (since `m ≤ 2 ^ m`), giving an infinite witness family.
The remaining integers `k ≠ 0, 1` are split by sign into:
* `H1`: negative integers `k < 0`,
* `H2`: integers `2 ≤ k`.
-/

namespace OMA.R_Erdos479_erdos_479_R2

private lemma case_zero : { n : ℕ | (2 : ℤ) ^ n ≡ (0 : ℤ) [ZMOD (n : ℤ)] }.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => 2 ^ m)
    (Nat.pow_right_injective (by norm_num)) fun m => ?_
  change (2 : ℤ) ^ (2 ^ m) ≡ (0 : ℤ) [ZMOD ((2 ^ m : ℕ) : ℤ)]
  rw [Int.modEq_zero_iff_dvd]
  have hle : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self (n := m))
  have hdvd_nat : 2 ^ m ∣ 2 ^ (2 ^ m) := Nat.pow_dvd_pow 2 hle
  exact_mod_cast hdvd_nat

def H1 : Prop :=
  ∀ k : ℤ, k < 0 → { n : ℕ | (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] }.Infinite

def H2 : Prop :=
  ∀ k : ℤ, 2 ≤ k → { n : ℕ | (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] }.Infinite

theorem main : H1 → H2 → type_of% @Erdos479.erdos_479 := by
  intro h1 h2 _ k hk1
  by_cases hk0 : k = 0
  · subst hk0
    exact case_zero
  · by_cases hneg : k < 0
    · exact h1 k hneg
    · exact h2 k (by omega)

end OMA.R_Erdos479_erdos_479_R2
