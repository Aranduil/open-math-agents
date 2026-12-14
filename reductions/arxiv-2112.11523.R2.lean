import OMAStatements.S_arxiv_2112_11523

/-!
# Reduction for arXiv:2112.11523

We split the polynomial lower bound `n ^ c ≤ extModulus X` for finite-dimensional real
normed spaces `X` by dimension parity (`H1`: even `n`, `H2`: odd `n`), combining exponents
via `min c1 c2` (handling both `n = 0` via `Real.zero_rpow` and `n ≥ 1` via `rpow` monotonicity).
-/

namespace OMA.R_arxiv_2112_11523_R2

private lemma rpow_mono_nat {c1 c2 : ℝ} (hc1 : 0 < c1) (hle : c1 ≤ c2) (n : ℕ) :
    (n : ℝ) ^ c1 ≤ (n : ℝ) ^ c2 := by
  by_cases hn : n = 0
  · subst hn
    have hc2 : 0 < c2 := lt_of_lt_of_le hc1 hle
    simp [Real.zero_rpow hc1.ne', Real.zero_rpow hc2.ne']
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    exact Real.rpow_le_rpow_of_exponent_le hn1 hle

def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ), Even n → ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
      Module.finrank ℝ X = n → (n : ℝ) ^ c ≤ OMA.S_arxiv_2112_11523.extModulus X

def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ), Odd n → ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
      Module.finrank ℝ X = n → (n : ℝ) ^ c ≤ OMA.S_arxiv_2112_11523.extModulus X

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2112_11523.main := by
  rintro ⟨c1, hc1, h1⟩ ⟨c2, hc2, h2⟩
  refine ⟨min c1 c2, lt_min hc1 hc2, fun n X _ _ _ hdim => ?_⟩
  rcases Nat.even_or_odd n with hev | hodd
  · exact le_trans (rpow_mono_nat (lt_min hc1 hc2) (min_le_left c1 c2) n) (h1 n hev X hdim)
  · exact le_trans (rpow_mono_nat (lt_min hc1 hc2) (min_le_right c1 c2) n) (h2 n hodd X hdim)

end OMA.R_arxiv_2112_11523_R2
