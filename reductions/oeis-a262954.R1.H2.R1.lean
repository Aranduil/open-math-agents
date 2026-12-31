import OMAReductions.R_oeis_a262954_R1

-- Reduction oeis-a262954.R1.H2.R1 of step oeis-a262954.R1.H2
-- Credit: @theopavlove
-- H1 is the finite middle band 3000 < n ≤ 51334 (covers the two remaining a(n)=1 values
-- 14969 and 51334, and is in principle a finite search). H2 is the open tail n > 51334,
-- where the claim simplifies to a(n) ≥ 2.

namespace OMA.R_oeis_a262954_R1_H2_R1

open OMA.S_oeis_a262954

/-- Finite middle band after the already-proved range n ≤ 3000: up through the last
    claimed singleton 51334. -/
def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 51334 →
    ((0 < n → 0 < a n) ∧
      (a n = 1 → n ∈ ({1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334} : Finset ℕ)))

/-- Open tail past every claimed a(n)=1 value: positivity and no further singletons. -/
def H2 : Prop :=
  ∀ n : ℕ, 51334 < n → 0 < a n ∧ a n ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a262954_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 51334
  · exact h1 n hn hle
  · have ht : 51334 < n := Nat.lt_of_not_ge hle
    obtain ⟨hpos, hne⟩ := h2 n ht
    refine ⟨fun _ => hpos, ?_⟩
    intro ha1
    exact (hne ha1).elim

end OMA.R_oeis_a262954_R1_H2_R1
