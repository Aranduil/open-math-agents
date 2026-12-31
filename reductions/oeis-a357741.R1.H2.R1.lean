import OMAReductions.R_oeis_a357741_R1

/-!
Split H2 at x = 300.
-/

namespace OMA.R_oeis_a357741_R1_H2_R1

open OMA.S_oeis_a357741

def H1 : Prop :=
  ∀ x : ℕ, x ≤ 300 → x ≤ 10 ^ 12 → IsSemiprime x → semiprimeIndex x ∣ x →
    x ∈ ({4, 6, 9, 21, 33, 129, 159, 3066835, 3067195, 3067255, 3067615,
      3067745, 3068045, 44690978227, 44690978647, 44690978983, 44690979529} : Finset ℕ)

def H2 : Prop :=
  ∀ x : ℕ, 300 < x → x ≤ 10 ^ 12 → IsSemiprime x → semiprimeIndex x ∣ x →
    x ∈ ({4, 6, 9, 21, 33, 129, 159, 3066835, 3067195, 3067255, 3067615,
      3067745, 3068045, 44690978227, 44690978647, 44690978983, 44690979529} : Finset ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a357741_R1.H2 := by
  intro h1 h2 x
  by_cases hle : x ≤ 300
  · exact h1 x hle
  · exact h2 x (by omega)

end OMA.R_oeis_a357741_R1_H2_R1
