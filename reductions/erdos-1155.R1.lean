import OMAStatements.S_erdos_1155

/-!
# Two-Sided Normalized Ratio Reduction for Erdős Problem 1155

Reduces `𝔼 f(n) ≍ n^{3/2}` for the random triangle-removal process on `K_n` into:
- `H1`: eventual positive lower bound on the normalized ratio `expectedF n / n^{3/2}`,
- `H2`: eventual finite upper bound on the normalized ratio `expectedF n / n^{3/2}`.
-/

open Filter OMA.S_erdos_1155

namespace OMA.R_erdos_1155_R1

/-- Lower bound: the normalized expected remaining edge count `expectedF n / n^{3/2}` is
eventually bounded below by a positive constant. -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    c ≤ (expectedF n : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)

/-- Upper bound: the normalized expected remaining edge count `expectedF n / n^{3/2}` is
eventually bounded above by a positive constant. -/
def H2 : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (expectedF n : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) ≤ C

theorem main : H1 → H2 → type_of% @OMA.S_erdos_1155.main := by
  rintro ⟨c, hc, h1⟩ ⟨C, hC, h2⟩
  refine ⟨c, hc, C, hC, ?_⟩
  filter_upwards [h1, h2, eventually_ge_atTop 1] with n hn1 hn2 hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge
  have hpow : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  exact ⟨(le_div_iff₀ hpow).mp hn1, (div_le_iff₀ hpow).mp hn2⟩

end OMA.R_erdos_1155_R1
