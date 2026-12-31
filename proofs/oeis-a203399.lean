import OMAStatements.S_oeis_a203399

/-!
# Refuting the vanishing part of the A203399 conjecture
For n = 18 the word (BBWBWW)^3 has period 6 and no reflection symmetry, so its dihedral orbit has
12 elements, although 12 does not divide 18. Hence T(18, 12) is not 0.
-/

open OMA.S_oeis_a203399

/-- The word (BBWBWW)^3 of length 18. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a203399.main) := fun h => by
  have := (h 18 12 (by decide) (by decide)).2 (by decide)
  rw [T, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
  exact this (Finset.mem_image_of_mem _ (Finset.mem_univ (fun x : Fin 18 => [0,1,3].contains (x.val % 6)))) (by decide +kernel)
