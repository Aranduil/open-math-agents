import OMAStatements.S_arxiv_2107_00735_c2

/-!
# Reduction of derived length <= number of codegrees

Separates the trivial group base case (dl G = 0) and the universal lower
bound 1 <= |cod G| (from the trivial character) from the general case.
-/

namespace OMA.R_arxiv_2107_00735_c2_R1

open OMA.S_arxiv_2107_00735_c2

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Subsingleton G → dl G = 0

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], 1 ≤ (codegrees G).ncard

def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Nontrivial G →
    (∃ n : ℕ, derivedSeries G n = ⊥) →
    1 ≤ (codegrees G).ncard →
    dl G ≤ (codegrees G).ncard

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2107_00735_c2.main := by
  intro h1 h2 h3 G _ _ hsolv
  by_cases hsub : Subsingleton G
  · rw [h1 G hsub]
    exact Nat.zero_le _
  · have hnt : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
    exact h3 G hnt hsolv (h2 G)

end OMA.R_arxiv_2107_00735_c2_R1
