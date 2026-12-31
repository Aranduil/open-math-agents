import OMAReductions.R_mo_120886_R1

open OMA.S_mo_120886

theorem OMA.solution : OMA.R_mo_120886_R1.H1 := by
  intro n r a hn
  have : Fact n.Prime := ⟨hn⟩
  unfold PolynomialCongruence
  dsimp only
  have hzero : (Polynomial.X + Polynomial.C (a : ZMod n)) ^ n -
      (Polynomial.X ^ n + Polynomial.C (a : ZMod n)) = 0 := by
    rw [add_pow_char, ← map_pow, ZMod.pow_card]
    ring
  rw [hzero]
  exact dvd_zero _
