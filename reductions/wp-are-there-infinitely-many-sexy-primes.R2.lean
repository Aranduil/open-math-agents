import OMAStatements.S_wp_are_there_infinitely_many_sexy_primes

/-!
# Von Mangoldt Correlation Reduction for Infinitely Many Sexy Primes

Reduces the infinitude of sexy primes (`p` and `p + 6` both prime) to the classical analytic
number theory decomposition of the weighted correlation sum
`Ψ_6(x) = ∑ n ∈ Finset.Icc 1 x, Λ(n) * Λ(n + 6)`:
- `H1`: the prime-power error term (summing over `n ∈ [1, x]` where `n` and `n + 6` are not
  both prime) is `o(x)`;
- `H2`: the Hardy–Littlewood linear lower bound `c * x ≤ Ψ_6(x)` for some `c > 0` and all
  sufficiently large `x`.
-/

namespace OMA.R_wp_are_there_infinitely_many_sexy_primes_R2

open Classical
open OMA.S_wp_are_there_infinitely_many_sexy_primes

private noncomputable def sexyWeight (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 6)

private lemma sexyWeight_nonneg (n : ℕ) : 0 ≤ sexyWeight n :=
  mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg

/-- Prime-power error term: the non-(prime, prime) contribution to `∑_{1 ≤ n ≤ x} Λ(n) Λ(n+6)`
is `o(x)`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₁ : ℕ, ∀ x : ℕ, X₁ ≤ x →
    (∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ IsSexyPrime n),
      ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 6)) ≤
      ε * (x : ℝ)

/-- Hardy–Littlewood linear lower bound for the sexy-prime von Mangoldt correlation sum. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
    c * (x : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 x,
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 6)

theorem main :
    H1 → H2 → type_of% @OMA.S_wp_are_there_infinitely_many_sexy_primes.main := by
  intro h1 h2 hfin
  obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
  obtain ⟨c, hc_pos, X₀, hX₀⟩ := h2
  have hc2_pos : 0 < c / 2 := half_pos hc_pos
  obtain ⟨X₁, hX₁⟩ := h1 (c / 2) hc2_pos
  let K : ℝ := ∑ n ∈ Finset.Icc 1 N₀, sexyWeight n
  obtain ⟨m, hm⟩ := exists_nat_gt (K / (c / 2))
  let x : ℕ := max N₀ (max X₀ (max X₁ m))
  have hx0 : X₀ ≤ x := le_trans (le_max_left _ _) (le_max_right _ _)
  have hx1 : X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hxm : m ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hlower : c * (x : ℝ) ≤ ∑ n ∈ Finset.Icc 1 x, sexyWeight n := hX₀ x hx0
  have hsplit :
      (∑ n ∈ (Finset.Icc 1 x).filter IsSexyPrime, sexyWeight n) +
      (∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ IsSexyPrime n), sexyWeight n) =
      ∑ n ∈ Finset.Icc 1 x, sexyWeight n :=
    Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 x) IsSexyPrime sexyWeight
  have hsub : (Finset.Icc 1 x).filter IsSexyPrime ⊆ Finset.Icc 1 N₀ := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_Icc]
    exact ⟨hn.1.1, hN₀ hn.2⟩
  have hsexy_le : ∑ n ∈ (Finset.Icc 1 x).filter IsSexyPrime, sexyWeight n ≤ K :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => sexyWeight_nonneg n)
  have herr_le :
      ∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ IsSexyPrime n), sexyWeight n ≤
        (c / 2) * (x : ℝ) := hX₁ x hx1
  have hx_gt : K / (c / 2) < (x : ℝ) := lt_of_lt_of_le hm (Nat.cast_le.mpr hxm)
  have hK_lt : K < (c / 2) * (x : ℝ) := by
    rwa [div_lt_iff₀ hc2_pos, mul_comm] at hx_gt
  linarith

end OMA.R_wp_are_there_infinitely_many_sexy_primes_R2
