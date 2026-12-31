import FormalConjectures.ErdosProblems.«365»

/-!
# Reduction for Erdős Problem 365, Part (ii)

We decompose the counting function of consecutive positive powerful pairs `(n, n + 1)`
with `n ≤ x` into its two classical structural classes:
* `H1`: Pell-type pairs where at least one of `n` or `n + 1` is a square,
* `H2`: Golomb-type pairs where neither `n` nor `n + 1` is a square.
We unconditionally prove subadditivity of `Set.ncard` over this partition and combine
the polylogarithmic exponents via `Real.log x ≥ 1` for `x ≥ 3`.
-/

namespace OMA.R_Erdos365_erdos_365_parts_ii_R4

private lemma one_le_log_of_three_le {x : ℕ} (hx : 3 ≤ x) : 1 ≤ Real.log (x : ℝ) := by
  have hx3 : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hexp : Real.exp 1 ≤ (x : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  exact (Real.le_log_iff_exp_le (by linarith)).mpr hexp

def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ x : ℕ in Filter.atTop,
    ({n : ℕ | 0 < n ∧ n ≤ x ∧ Nat.Powerful n ∧ Nat.Powerful (n + 1) ∧
      (IsSquare n ∨ IsSquare (n + 1))}.ncard : ℝ) ≤ C * (Real.log x) ^ k

def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ x : ℕ in Filter.atTop,
    ({n : ℕ | 0 < n ∧ n ≤ x ∧ Nat.Powerful n ∧ Nat.Powerful (n + 1) ∧
      (¬ IsSquare n ∧ ¬ IsSquare (n + 1))}.ncard : ℝ) ≤ C * (Real.log x) ^ k

theorem main : H1 → H2 → type_of% @Erdos365.erdos_365.parts.ii := by
  rintro ⟨C1, hC1, k1, h1⟩ ⟨C2, hC2, k2, h2⟩
  refine ⟨C1 + C2, by linarith, max k1 k2, ?_⟩
  filter_upwards [h1, h2, Filter.eventually_ge_atTop 3] with x hx1 hx2 hx3
  let S : Set ℕ := {n : ℕ | 0 < n ∧ n ≤ x ∧ Nat.Powerful n ∧ Nat.Powerful (n + 1)}
  let S1 : Set ℕ := {n : ℕ | 0 < n ∧ n ≤ x ∧ Nat.Powerful n ∧ Nat.Powerful (n + 1) ∧
    (IsSquare n ∨ IsSquare (n + 1))}
  let S2 : Set ℕ := {n : ℕ | 0 < n ∧ n ≤ x ∧ Nat.Powerful n ∧ Nat.Powerful (n + 1) ∧
    (¬ IsSquare n ∧ ¬ IsSquare (n + 1))}
  have hfin1 : S1.Finite := (Set.finite_Iic x).subset (fun n hn => hn.2.1)
  have hfin2 : S2.Finite := (Set.finite_Iic x).subset (fun n hn => hn.2.1)
  have hsub : S ⊆ S1 ∪ S2 := by
    intro n hn
    by_cases hs : IsSquare n ∨ IsSquare (n + 1)
    · exact Or.inl ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, hs⟩
    · push Not at hs
      exact Or.inr ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, hs⟩
  have hcard : S.ncard ≤ S1.ncard + S2.ncard := by
    calc S.ncard ≤ (S1 ∪ S2).ncard := Set.ncard_le_ncard hsub (hfin1.union hfin2)
      _ ≤ S1.ncard + S2.ncard := Set.ncard_union_le S1 S2
  have hcard_r : (S.ncard : ℝ) ≤ (S1.ncard : ℝ) + (S2.ncard : ℝ) := by exact_mod_cast hcard
  have hlog1 : 1 ≤ Real.log (x : ℝ) := one_le_log_of_three_le hx3
  have hpow1 : (Real.log (x : ℝ)) ^ k1 ≤ (Real.log (x : ℝ)) ^ max k1 k2 :=
    pow_le_pow_right₀ hlog1 (le_max_left k1 k2)
  have hpow2 : (Real.log (x : ℝ)) ^ k2 ≤ (Real.log (x : ℝ)) ^ max k1 k2 :=
    pow_le_pow_right₀ hlog1 (le_max_right k1 k2)
  calc (S.ncard : ℝ) ≤ (S1.ncard : ℝ) + (S2.ncard : ℝ) := hcard_r
    _ ≤ C1 * (Real.log (x : ℝ)) ^ k1 + C2 * (Real.log (x : ℝ)) ^ k2 := add_le_add hx1 hx2
    _ ≤ C1 * (Real.log (x : ℝ)) ^ max k1 k2 + C2 * (Real.log (x : ℝ)) ^ max k1 k2 :=
        add_le_add (mul_le_mul_of_nonneg_left hpow1 hC1.le)
                   (mul_le_mul_of_nonneg_left hpow2 hC2.le)
    _ = (C1 + C2) * (Real.log (x : ℝ)) ^ max k1 k2 := by ring

end OMA.R_Erdos365_erdos_365_parts_ii_R4
