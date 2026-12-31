import OMAStatements.S_oeis_a090072

/-!
OEIS A090072, statement #15887, first disproof #20253, desk note #95922,
and the block-duplication argument in #175486.
Use the width-24 witness. It is enough to check the twelve palindromic
positions directly, since the first conjunct already bounds their number.
-/

open OMA.S_oeis_a090072

set_option maxRecDepth 16384 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a090072.main) := by
  rintro ⟨bounds, classify⟩
  let n := 10001000000000000000000010001
  let s : Finset ℕ := {0, 1, 2, 3, 5, 8, 9, 10, 11, 15, 17, 52}
  have hs : (s : Set ℕ) ⊆ palindromeSteps n := by
    change ∀ i ∈ s, isPalindrome (revAdd^[i] n)
    unfold isPalindrome
    decide +kernel
  have hn : 1 ≤ n := by decide
  obtain ⟨hf,hu⟩ := bounds n hn
  have hl := Set.ncard_le_ncard hs hf
  rw [Set.ncard_coe_finset, show s.card = 12 by decide] at hl
  exact absurd ((classify n hn).mp (le_antisymm hu hl)) (by decide)
