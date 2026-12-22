import OMAReductions.R_oeis_a030173_R1_H2_R1
import Mathlib

open OMA.S_oeis_a030173

theorem OMA.solution :
    OMA.R_oeis_a030173_R1_H2_R1.H1 := by
  rintro d ⟨hpos, hne, he | ⟨p, hp, _, hp2⟩⟩
  · exact absurd he hne
  · exact ⟨hpos, p, 2, hp, Nat.prime_two, hp2⟩
