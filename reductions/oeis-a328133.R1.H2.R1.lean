import OMAReductions.R_oeis_a328133_R1

/-!
Split tail 540 ≤ m at m = 840.
-/

namespace OMA.R_oeis_a328133_R1_H2_R1

open OMA.S_oeis_a328133

def H1 : Prop :=
  ∀ m : ℕ, 540 ≤ m → m ≤ 840 → esigma (esigma m) = 4 * m → IsZumkeller m

def H2 : Prop :=
  ∀ m : ℕ, 840 < m → esigma (esigma m) = 4 * m → IsZumkeller m

theorem main : H1 → H2 → OMA.R_oeis_a328133_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 840
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a328133_R1_H2_R1
