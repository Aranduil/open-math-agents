import FormalConjectures.ErdosProblems.«812»

/-!
# Reduction for Erdős Problem 812, Part (i)

We split the diagonal Ramsey ratio lower bound `R(n + 1) / R(n) ≥ 1 + c` into even (`H1`)
and odd (`H2`) indices `n`, combining the constants via `min`.
-/

namespace OMA.R_Erdos812_erdos_812_parts_i_R2

open Filter

def H1 : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Even n → (Combinatorics.hypergraphRamsey 2 (n + 1) : ℝ) / (Combinatorics.hypergraphRamsey 2 n : ℝ) ≥ 1 + c

def H2 : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Odd n → (Combinatorics.hypergraphRamsey 2 (n + 1) : ℝ) / (Combinatorics.hypergraphRamsey 2 n : ℝ) ≥ 1 + c

theorem main : H1 → H2 → type_of% @Erdos812.erdos_812.parts.i := by
  rintro ⟨c1, hc1, h1⟩ ⟨c2, hc2, h2⟩
  refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
  filter_upwards [h1, h2] with n hn1 hn2
  rcases Nat.even_or_odd n with hev | hodd
  · have := hn1 hev
    have := min_le_left c1 c2
    linarith
  · have := hn2 hodd
    have := min_le_right c1 c2
    linarith

end OMA.R_Erdos812_erdos_812_parts_i_R2
