import OMAReductions.R_oeis_a349246_R1_H2_R1

namespace OMA.R_oeis_a349246_R1_H2_R1_H2_R1

/-- The extension from 351 through 65000. -/
def H1 : Prop := ∀ n : ℕ, 350 < n → n ≤ 65000 →
  ∃ w x y z t : ℕ, w^8 + x^4 + 2*y^4 + 4*z^4 + t*(t+1) = n

/-- Remaining inputs beyond the verified range. -/
def H2 : Prop := ∀ n : ℕ, 65000 < n →
  ∃ w x y z t : ℕ, w^8 + x^4 + 2*y^4 + 4*z^4 + t*(t+1) = n

theorem main : H1 → H2 → OMA.R_oeis_a349246_R1_H2_R1.H2 := by
  intro first rest n hlo
  exact (le_or_gt n 65000).elim (first n hlo) (rest n)

end OMA.R_oeis_a349246_R1_H2_R1_H2_R1
