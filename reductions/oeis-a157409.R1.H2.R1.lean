import OMAReductions.R_oeis_a157409_R1
import Mathlib

/-!
# Splitting the adjacent-digit step at exponent 1000

Source: https://oeis.org/A157409

Step `oeis-a157409.R1.H2` asks that for every `m > 25` whose power `2^m` has a ternary digit `2`,
the adjacent ternary digits `12` occur in `2^m`. The range `25 < m < 1000` is a finite kernel
computation: for each exponent the kernel finds the pair among the lowest 64 positions (position 57
is the deepest needed), so the hypothesis is not even used there. It is proved in this file as
`H1_holds`. The tail `m ≥ 1000` is the open part `H2`.
-/

namespace OMA.R_oeis_a157409_R1_H2_R1

/-- The finite range `25 < m < 1000`. -/
def H1 : Prop := ∀ m : ℕ, 25 < m → m < 1000 → (∃ j : ℕ, 2^m/3^j%3=2) →
    ∃ j : ℕ, 2^m/3^j%9=5

/-- The tail `m ≥ 1000`. -/
def H2 : Prop := ∀ m : ℕ, 1000 ≤ m → (∃ j : ℕ, 2^m/3^j%3=2) →
    ∃ j : ℕ, 2^m/3^j%9=5

/-- The kernel table of adjacent pairs. -/
lemma table : ∀ k < 974, ∃ j < 64, 2 ^ (k + 26) / 3 ^ j % 9 = 5 := by
  set_option maxRecDepth 100000 in decide +kernel

theorem H1_holds : H1 := by
  intro m h1 h2 _
  obtain ⟨j, -, pair⟩ := table (m - 26) (by omega)
  rw [show m - 26 + 26 = m by omega] at pair
  exact ⟨j, pair⟩

theorem main : H1 → H2 → OMA.R_oeis_a157409_R1.H2 := by
  intro h1 h2 m hm two
  by_cases hlt : m < 1000
  · exact h1 m hm hlt two
  · exact h2 m (by omega) two

end OMA.R_oeis_a157409_R1_H2_R1
