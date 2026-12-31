import OMAReductions.R_oeis_a352628_R1_H2_R1

import Mathlib.Tactic.Ring

namespace OMA.R_oeis_a352628_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 350 < n → n ≤ 5600 →
    ∃ a b c d : ℕ, n = a^2 + 2*b^2 + c^4 + 2*d^4 + 3*c^2*d^2

/-- Primitive inputs for which no quartic shift leaves a square or twice a square. -/
def H2 : Prop :=
  ∀ n : ℕ, 5600 < n → ¬ 16 ∣ n →
    (∀ c d : ℕ,
      let q := (c^2+d^2)*(c^2+2*d^2)
      q ≤ n → ¬ (IsSquare (n-q) ∨ ∃ z : ℕ, n-q = 2*z^2)) →
    ∃ a b c d : ℕ, n = a^2 + 2*b^2 + (c^2+d^2)*(c^2+2*d^2)

private theorem scale16 {m : ℕ}
    (h : ∃ a b c d : ℕ, m = a^2 + 2*b^2 + c^4 + 2*d^4 + 3*c^2*d^2) :
    ∃ a b c d : ℕ, 16*m = a^2 + 2*b^2 + c^4 + 2*d^4 + 3*c^2*d^2 := by
  obtain ⟨a, b, c, d, hm⟩ := h
  exact ⟨4*a, 4*b, 2*c, 2*d, by rw [hm]; ring⟩

private theorem quartic_factor (c d : ℕ) :
    c^4 + 2*d^4 + 3*c^2*d^2 = (c^2+d^2)*(c^2+2*d^2) := by ring

private theorem add_residual {n a b c d : ℕ} (hle : (c^2+d^2)*(c^2+2*d^2) ≤ n)
    (h : n - (c^2+d^2)*(c^2+2*d^2) = a^2 + 2*b^2) :
    n = a^2 + 2*b^2 + c^4 + 2*d^4 + 3*c^2*d^2 := by
  calc
    n = (n - (c^2+d^2)*(c^2+2*d^2)) + (c^2+d^2)*(c^2+2*d^2) :=
      (Nat.sub_add_cancel hle).symm
    _ = _ := by rw [h]; ring

theorem main : H1 → H2 → OMA.R_oeis_a352628_R1_H2_R1.H2 := by
  intro finite primitive n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hsmall : n ≤ 5600
    · exact finite n hn hsmall
    · by_cases hdiv : 16 ∣ n
      · obtain ⟨m, rfl⟩ := hdiv
        exact scale16 (ih m (by omega) (by omega))
      · by_cases he : ∃ c d : ℕ,
            let q := (c^2+d^2)*(c^2+2*d^2)
            q ≤ n ∧ (IsSquare (n-q) ∨ ∃ z : ℕ, n-q = 2*z^2)
        · obtain ⟨c, d, hle, ⟨z, hz⟩ | ⟨z, hz⟩⟩ := he
          · exact ⟨z, 0, c, d, add_residual hle (by simpa [pow_two] using hz)⟩
          · exact ⟨0, z, c, d, add_residual hle (by simpa using hz)⟩
        · obtain ⟨a, b, c, d, heq⟩ := primitive n (by omega) hdiv
            (fun c d hle h => he ⟨c, d, hle, h⟩)
          exact ⟨a, b, c, d, heq.trans (by rw [← quartic_factor]; ring)⟩

end OMA.R_oeis_a352628_R1_H2_R1_H2_R1

