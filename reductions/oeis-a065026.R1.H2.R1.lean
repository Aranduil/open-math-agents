import OMAReductions.R_oeis_a065026_R1

/-!
Split tail 17 < n at n = 317.
-/

namespace OMA.R_oeis_a065026_R1_H2_R1

open OMA.S_oeis_a065026
open PowerSeries in

def H1 : Prop :=
  ∀ n : ℕ, 17 < n → n ≤ 317 → Odd n →
    ∀ t ⊆ (OMA.S_oeis_a065026.terms (n - 1)).toFinset, t.Nonempty →
      (∏ x ∈ t, x) ≠
        OMA.S_oeis_a065026.a (n - 1) + OMA.S_oeis_a065026.a (n - 2) +
          2 * OMA.S_oeis_a065026.a (n - 3)

def H2 : Prop :=
  ∀ n : ℕ, 317 < n → Odd n →
    ∀ t ⊆ (OMA.S_oeis_a065026.terms (n - 1)).toFinset, t.Nonempty →
      (∏ x ∈ t, x) ≠
        OMA.S_oeis_a065026.a (n - 1) + OMA.S_oeis_a065026.a (n - 2) +
          2 * OMA.S_oeis_a065026.a (n - 3)

theorem main : H1 → H2 → OMA.R_oeis_a065026_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 317
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a065026_R1_H2_R1
