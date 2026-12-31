import OMAReductions.R_oeis_a236674_R1

/-!
Split tail 10106 < n at n = 11106.
-/

namespace OMA.R_oeis_a236674_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 10106 < n → n ≤ 11106 → OMA.S_oeis_a236674.AllDigits n

def H2 : Prop :=
  ∀ n : ℕ, 11106 < n → OMA.S_oeis_a236674.AllDigits n

theorem main : H1 → H2 → OMA.R_oeis_a236674_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 11106
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a236674_R1_H2_R1
