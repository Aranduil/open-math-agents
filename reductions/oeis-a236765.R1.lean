import OMAStatements.S_oeis_a236765

-- Reduction oeis-a236765.R1 of A236765.
-- Credit: @ToshikiShimizu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 は有限範囲 6 < n ≤ 2000, n ≠ 18 (各 n に (k, m) を与えれば計算で確認できる)、H2 は n > 2000 の未解決の残り。
-- Python での全数探索で、その範囲のすべての n に (k, m) がある。

namespace OMA.R_oeis_a236765_R1

open OMA.S_oeis_a236765

/-- 有限範囲: `6 < n ≤ 2000`, `n ≠ 18` での主張。 -/
def H1 : Prop := ∀ n : ℕ, 6 < n → n ≠ 18 → n ≤ 2000 → 0 < a n

/-- 残りの範囲: `n > 2000` での主張。 -/
def H2 : Prop := ∀ n : ℕ, 2000 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236765.main := by
  intro h1 h2 n hn h18
  by_cases h : n ≤ 2000
  · exact h1 n hn h18 h
  · exact h2 n (by omega)

end OMA.R_oeis_a236765_R1
