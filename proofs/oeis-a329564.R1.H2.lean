import OMAReductions.R_oeis_a329564_R1

-- Step oeis-a329564.R1.H2
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A329564
-- Parent R1 by @adavidzh

namespace PrimeWindows329564
open OMA.S_oeis_a329564

/-- At each index the earliest sequence minimizes the value among all
good infinite extensions of the already chosen prefix. -/
theorem least_extension {a : ℕ → ℕ} (ha : IsEarliest a) (n : ℕ) :
    IsLeast {x | ∃ b : ℕ → ℕ, Good b ∧ (∀ i < n, b i = a i) ∧ b n = x} (a n) := by
  refine ⟨⟨a,ha.1,fun _ _ => rfl,rfl⟩,?_⟩
  rintro x ⟨b,hb,h,rfl⟩
  exact le_of_not_gt fun lt => ha.2 b hb ⟨n,h,lt⟩

theorem unique {a b : ℕ → ℕ} (ha : IsEarliest a) (hb : IsEarliest b) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    exact le_antisymm
      ((least_extension ha n).2 ⟨b,hb.1,fun i hi => (ih i hi).symm,rfl⟩)
      ((least_extension hb n).2 ⟨a,ha.1,ih,rfl⟩)

end PrimeWindows329564

theorem OMA.solution : OMA.R_oeis_a329564_R1.H2 := by
  intro a hn ha
  exact (hn ha.1.1).elim
