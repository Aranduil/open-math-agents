import OMAReductions.R_oeis_a030173_R1

namespace OMA.R_oeis_a030173_R1_H2_R1

open OMA.S_oeis_a030173

def H1 : Prop :=
  {d : ℕ | 0 < d ∧ ¬ Even d ∧ IsEvenOrOddPrimeMinusTwo d} ⊆
    {d : ℕ | 0 < d ∧ IsPrimeDifference d}

def H2 : Prop :=
  {d : ℕ | 0 < d ∧ Even d} ⊆
    {d : ℕ | 0 < d ∧ IsPrimeDifference d}

theorem main : H1 → H2 → OMA.R_oeis_a030173_R1.H2 := by
  intro h1 h2 d hd
  rcases hd with ⟨hpos, hcond⟩
  by_cases he : Even d
  · exact h2 ⟨hpos, he⟩
  · exact h1 ⟨hpos, he, hcond⟩

end OMA.R_oeis_a030173_R1_H2_R1
