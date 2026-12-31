import OMAStatements.S_oeis_a179785

-- Reduction oeis-a179785.R1 of A179785: Values x for records of minima of the positive distance d between the seventh power of a positive integer x and the square of an i
-- Credit: @thatoneguy006
-- Source: Artur Jasinski, https://oeis.org/A179785 and https://oeis.org/A179784
-- Credit for the finite and last-record split: @MBimrose's A179785 desk notes.
-- Credit for exact integer square-root scans: @mjkang-estrella and @CainMinami.

namespace OMA.R_oeis_a179785_R1

open OMA.S_oeis_a179785

/-- Below the last record, compare one square per input with the largest
distance threshold active at that input. -/
def H1 : Prop :=
  ∀ x : ℕ, 2 ≤ x → x < 96569 → ¬ IsSquare x →
    (records.toFinset.filter (fun p => p.1 ≤ x)).sup Prod.snd ≤
      x ^ 7 - (Nat.sqrt (x ^ 7 - 1)) ^ 2

/-- From the final starting point on, a single constant suffices. -/
def H2 : Prop :=
  ∀ x : ℕ, 96569 ≤ x → ¬ IsSquare x →
    929051699593 ≤ x ^ 7 - (Nat.sqrt (x ^ 7 - 1)) ^ 2

lemma table_bounds : ∀ p ∈ records, 2 ≤ p.1 ∧ p.2 ≤ 929051699593 := by
  decide

/-- Subtracting one before taking the square root enforces strict inequality. -/
private lemma gap_le {x y : ℕ} (hy : y ^ 2 < x ^ 7) :
    x ^ 7 - (Nat.sqrt (x ^ 7 - 1)) ^ 2 ≤ x ^ 7 - y ^ 2 := by
  have h : y ≤ Nat.sqrt (x ^ 7 - 1) := Nat.le_sqrt'.mpr (by omega)
  exact Nat.sub_le_sub_left (Nat.pow_le_pow_left h 2) _

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179785.main := by
  intro small large p hp x y hx ns hy
  obtain ⟨lo, hi⟩ := table_bounds p hp
  apply le_trans _ (gap_le hy)
  rcases lt_or_ge x 96569 with h | h
  · have active : p ∈ records.toFinset.filter (fun q => q.1 ≤ x) :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp, hx⟩
    exact (Finset.le_sup (f := Prod.snd) active).trans (small x (lo.trans hx) h ns)
  · exact hi.trans (large x h ns)

end OMA.R_oeis_a179785_R1
