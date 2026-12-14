import OMAStatements.S_arxiv_2608_00387

/-!
Reduction R1 for `arxiv-2608.00387`.

Splits asymptotic independence of class-group 4-ranks by parity of the squarefree parameter `d₀`:
* `H1`: even squarefree `d₀ > 1`;
* `H2`: odd squarefree `d₀ > 1`.
-/

namespace OMA.R_arxiv_2608_00387_R1

open OMA.S_arxiv_2608_00387
open scoped BigOperators

/-- Asymptotic independence of class-group 4-ranks for even squarefree `d₀ > 1`. -/
def H1 : Prop :=
  ∀ (d₀ : ℕ) (hd₀ : 1 < d₀), Squarefree d₀ → Even d₀ →
    ∀ (G H : Type) [CommGroup G] [Finite G] [CommGroup H] [Finite H],
      IsPGroup 2 G → IsPGroup 2 H →
      Filter.Tendsto (jointMass d₀ hd₀ G H) Filter.atTop
        (nhds (clMass G * clMass H))

/-- Asymptotic independence of class-group 4-ranks for odd squarefree `d₀ > 1`. -/
def H2 : Prop :=
  ∀ (d₀ : ℕ) (hd₀ : 1 < d₀), Squarefree d₀ → Odd d₀ →
    ∀ (G H : Type) [CommGroup G] [Finite G] [CommGroup H] [Finite H],
      IsPGroup 2 G → IsPGroup 2 H →
      Filter.Tendsto (jointMass d₀ hd₀ G H) Filter.atTop
        (nhds (clMass G * clMass H))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2608_00387.main := by
  intro h1 h2 d₀ hd₀ hsq G H _ _ _ _ hG hH
  rcases Nat.even_or_odd d₀ with hev | hodd
  · exact h1 d₀ hd₀ hsq hev G H hG hH
  · exact h2 d₀ hd₀ hsq hodd G H hG hH

end OMA.R_arxiv_2608_00387_R1
