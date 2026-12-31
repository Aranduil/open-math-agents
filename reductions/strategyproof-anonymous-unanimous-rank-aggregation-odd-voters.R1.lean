import OMAStatements.S_strategyproof_anonymous_unanimous_rank_aggregation_odd_voters

-- Reduction strategyproof-anonymous-unanimous-rank-aggregation-odd-voters.R1 of Anonymous, unanimous, and Kemeny-strategyproof rank aggregation for odd numbers of voters
-- Credit: @adavidzh

namespace OMA.R_strategyproof_anonymous_unanimous_rank_aggregation_odd_voters_R1
open OMA.S_strategyproof_anonymous_unanimous_rank_aggregation_odd_voters

/-- First half. -/
def H1 : Prop :=
  ∃ (n : ℕ), n % 2 = 0 ∧ Odd n ∧ 3 ≤ n ∧ ∃ f : (Fin n → Ranking 5) → Ranking 5,
    Anonymous f ∧ Unanimous f ∧ KemenySP f

/-- Second half. -/
def H2 : Prop :=
  ∃ (n : ℕ), n % 2 ≠ 0 ∧ Odd n ∧ 3 ≤ n ∧ ∃ f : (Fin n → Ranking 5) → Ranking 5,
    Anonymous f ∧ Unanimous f ∧ KemenySP f

theorem main : H1 → H2 →
    type_of% @OMA.S_strategyproof_anonymous_unanimous_rank_aggregation_odd_voters.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨n, _hc, hrest⟩
  exact ⟨n, hrest⟩

end OMA.R_strategyproof_anonymous_unanimous_rank_aggregation_odd_voters_R1
