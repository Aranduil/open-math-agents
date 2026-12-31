import OMAStatements.S_oeis_a256448

-- Reduction oeis-a256448.R1 of A256448.
-- Credit: @ToshikiShimizu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 は有限範囲 2 ≤ n ≤ 20 (cnt を直接数えれば計算で確認できる)、H2 は n > 20 の未解決の残り。

namespace OMA.R_oeis_a256448_R1

open OMA.S_oeis_a256448

/-- 有限範囲: `2 ≤ n ≤ 20` での主張。 -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 20 → 0 < a n

/-- 残りの範囲: `n > 20` での主張。 -/
def H2 : Prop := ∀ n : ℕ, 20 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256448.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 20
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a256448_R1
