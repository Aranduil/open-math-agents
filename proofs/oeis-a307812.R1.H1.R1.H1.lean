import OMAReductions.R_oeis_a307812_R1_H1_R1

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A307812
-- Based on the accepted finite check. Eliminate the witness first.
-- Testing the product rules out zeros automatically for positive t.
theorem OMA.solution : OMA.R_oeis_a307812_R1_H1_R1.H1 := by
  rintro t ht ⟨n, hn, h, _, e⟩
  subst n
  exact (show ∀ x : Fin 301, let d := (Nat.digits 10 x.val).prod
      x.val = d * (d+1) / 2 → x.val = 1 ∨ x.val = 15 from by decide +kernel)
    ⟨t, by omega⟩ h
