import OMAStatements.S_oeis_a090072

/-!
OEIS A090072, statement #15887, first disproof #20253, desk note #95922,
and the block-duplication argument in #175486.
The first witness separated the two copies of 10001 by 26 decimal places.
For shift k, the first 53 terms contain at least twelve palindromes exactly
when k = 24 or k ≥ 26. At width 24 the two blocks overlap and the orbit
diverges from simple duplication at step 51, then hits a palindrome at
step 52. At width 25 that last term is no longer palindromic.
-/

open OMA.S_oeis_a090072 Finset Function

private instance (n : ℕ) : Decidable (isPalindrome n) := by unfold isPalindrome; infer_instance

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a090072.main) := by
  rintro ⟨bounds, classify⟩
  let n := 10001 + 10 ^ 24 * 10001
  let hits := (range 53).filter fun i => isPalindrome (revAdd^[i] n)
  obtain ⟨hf, hu⟩ := bounds n (by decide)
  have hl := Set.ncard_le_ncard (show (hits : Set ℕ) ⊆ palindromeSteps n from fun _ hi => (mem_filter.1 hi).2) hf
  rw [Set.ncard_coe_finset] at hl
  have hc : 12 ≤ hits.card := by decide +kernel
  have := (classify n (by decide)).1 (by omega)
  norm_num [n] at this
