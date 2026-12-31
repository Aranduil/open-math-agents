import OMAReductions.R_Erdos234_erdos_234_R1_H2_R1

/-!
# Exact `q = 0` & `k = 1` Discharges and Dyadic Precision (`k = 2` vs. `k = 2^r`) Split for `Erdos234.erdos_234.R1.H2.R1.H1`

Unconditionally proves:
1. **`q = 0` discharge**: for every `n : ℕ`, `0 ≤ Real.log (n : ℝ)` and `0 ≤ (primeGap n : ℝ)`,
   so `(primeGap n : ℝ) / Real.log (n : ℝ) ≥ 0`; thus the filtered count is `0` for every `M, N`,
   making the Cauchy difference `0 ≤ 1 / k`.
2. **`k = 1` discharge**: every empirical ratio lies in `[0, 1]`, so the difference between any two
   ratios is at most `1 = 1 / 1`.
3. **Dyadic precision monotonicity**: `k ≤ 2 ^ k` implies `1 / (2 ^ k : ℝ) ≤ 1 / (k : ℝ)`.

Splits the remaining `0 < q`, `2 ≤ k` regime of `OMA.R_Erdos234_erdos_234_R1_H2_R1.H1` cleanly into:
- `H1`: half-precision Cauchy bound (`k = 2`, `≤ 1 / 2`) for positive rationals `0 < q`;
- `H2`: dyadic-precision Cauchy bounds (`k = 2 ^ r`, `2 ≤ r`) for positive rationals `0 < q`.
-/

namespace OMA.R_Erdos234_erdos_234_R1_H2_R1_H1_R1

open Real
open scoped Classical

private lemma ratio_mem_unit (q : ℚ) (M : ℕ) :
    0 ≤ (((Finset.range M).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (q : ℝ))).card : ℝ) / (M : ℝ) ∧
    (((Finset.range M).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (q : ℝ))).card : ℝ) / (M : ℝ) ≤ 1 := by
  constructor
  · positivity
  · by_cases hM : M = 0
    · simp [hM]
    · have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hM)
      rw [div_le_one hMpos]
      have hcard :
          ((Finset.range M).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (q : ℝ))).card ≤ M := by
        calc _ ≤ (Finset.range M).card := Finset.card_filter_le _ _
          _ = M := Finset.card_range M
      exact_mod_cast hcard

/-- Half-precision Cauchy bound (`k = 2`) at strictly positive rational thresholds `0 < q`. -/
def H1 : Prop :=
  ∀ q : ℚ, 0 < q → ∃ N0 : ℕ, ∀ M : ℕ, N0 ≤ M → ∀ N : ℕ, N0 ≤ N →
    |(((Finset.range M).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (q : ℝ))).card : ℝ) / (M : ℝ) -
     (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (q : ℝ))).card : ℝ) / (N : ℝ)| ≤
      1 / (2 : ℝ)

/-- Dyadic-precision Cauchy bounds (`k = 2 ^ r`, `2 ≤ r`) at strictly positive rational thresholds
`0 < q`. -/
def H2 : Prop :=
  ∀ q : ℚ, 0 < q → ∀ r : ℕ, 2 ≤ r → ∃ N0 : ℕ, ∀ M : ℕ, N0 ≤ M → ∀ N : ℕ, N0 ≤ N →
    |(((Finset.range M).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (q : ℝ))).card : ℝ) / (M : ℝ) -
     (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (q : ℝ))).card : ℝ) / (N : ℝ)| ≤
      1 / ((2 ^ r : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos234_erdos_234_R1_H2_R1.H1 := by
  intro h2 hdyad q hq k hk
  rcases eq_or_lt_of_le hq with rfl | hqpos
  · refine ⟨0, fun M _ N _ => ?_⟩
    have hempty : ∀ X : ℕ,
        ((Finset.range X).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < ((0 : ℚ) : ℝ))).card = 0 := by
      intro X
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro n _
      rw [Rat.cast_zero, not_lt]
      exact div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n)
    rw [hempty M, hempty N]
    simp only [Nat.cast_zero, zero_div, sub_self, abs_zero]
    positivity
  · by_cases hk1 : k = 1
    · subst hk1
      refine ⟨0, fun M _ N _ => ?_⟩
      obtain ⟨hM0, hM1⟩ := ratio_mem_unit q M
      obtain ⟨hN0, hN1⟩ := ratio_mem_unit q N
      rw [Nat.cast_one, div_one, abs_le]
      constructor <;> linarith
    · by_cases hk2 : k = 2
      · subst hk2
        obtain ⟨N0, hN0⟩ := h2 q hqpos
        refine ⟨N0, fun M hM N hN => ?_⟩
        simpa [Nat.cast_ofNat] using hN0 M hM N hN
      · obtain ⟨N0, hN0⟩ := hdyad q hqpos k (by omega)
        have hk_le : (k : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
        have hinv : 1 / ((2 ^ k : ℕ) : ℝ) ≤ 1 / (k : ℝ) :=
          one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < k)) hk_le
        exact ⟨N0, fun M hM N hN => le_trans (hN0 M hM N hN) hinv⟩

end OMA.R_Erdos234_erdos_234_R1_H2_R1_H1_R1
