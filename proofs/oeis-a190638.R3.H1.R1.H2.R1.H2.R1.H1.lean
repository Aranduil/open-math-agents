import OMAReductions.R_oeis_a190638_R3_H1_R1_H2_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A190638
-- The divisibility premise already fails for all exponents at least two,
-- even without primality. The upper bound in this larger interval is sharp.
namespace OMA.A190638PowerRange

theorem obstruction (p e : ℕ) (lo : 2 ≤ p) (hi : p ≤ 1092) (he : 2 ≤ e) :
    ¬ p ^ e ∣ 2 ^ (p - 1) - 1 := by
  have check : ∀ i : Fin 1091, ¬ (i.val + 2) ^ 2 ∣ 2 ^ (i.val + 1) - 1 := by
    decide +kernel
  intro hd
  have h := check ⟨p - 2, by omega⟩
  change ¬ (p - 2 + 2) ^ 2 ∣ 2 ^ (p - 2 + 1) - 1 at h
  rw [show p - 2 + 2 = p by omega, show p - 2 + 1 = p - 1 by omega] at h
  exact h (dvd_trans (pow_dvd_pow p he) hd)

theorem endpoint : Nat.Prime 1093 ∧ (1093 : ℕ) ^ 2 ∣ 2 ^ (1093 - 1) - 1 := by
  decide +kernel

end OMA.A190638PowerRange

theorem OMA.solution : OMA.R_oeis_a190638_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro p e lo hi _ he hd _ _
  exact (OMA.A190638PowerRange.obstruction p e (by omega) (by omega) (by omega) hd).elim
