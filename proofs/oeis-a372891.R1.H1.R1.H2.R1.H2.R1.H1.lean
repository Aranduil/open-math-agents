import OMAReductions.R_oeis_a372891_R1_H1_R1_H2_R1_H2_R1

-- Credit: @deetilya
-- The residue split follows @vavo's proof of oeis-a372891.R1.H1.R1.H1.R1.H2.R1.H1.

private theorem nonsquare_of_residues {p : ℕ} [NeZero p] (n r : ℕ)
    (hr : n % p = r) (ht : ∀ x : Fin p, x.val * x.val % p ≠ r) :
    ¬ IsSquare (n : ZMod p) := by
  rintro ⟨x, hx⟩
  apply ht ⟨x.val, x.val_lt⟩
  change x.val * x.val % p = r
  rw [← ZMod.val_mul, ← hx, ZMod.val_natCast, hr]

-- For each remaining modulus, one of F₅, F₇ and F₃ is a nonsquare.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a372891_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi _ _ h24 h17 _ _ _ hs
  have cases_p : p = 349 ∨ p = 373 ∨ p = 421 := by omega
  rcases cases_p with rfl | rfl | rfl
  · exact nonsquare_of_residues (p := 349) (Nat.fermatNumber 5) 193
      (by decide +kernel) (by decide +kernel) (hs 5 (by decide))
  · exact nonsquare_of_residues (p := 373) (Nat.fermatNumber 7) 69
      (by decide +kernel) (by decide +kernel) (hs 7 (by decide))
  · exact nonsquare_of_residues (p := 421) (Nat.fermatNumber 3) 257
      (by decide +kernel) (by decide +kernel) (hs 3 (by decide))
