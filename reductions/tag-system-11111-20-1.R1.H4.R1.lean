import OMAReductions.R_tag_system_11111_20_1_R1

-- Reduction tag-system-11111-20-1.R1.H4.R1 of step tag-system-11111-20-1.R1.H4
-- Credit: @Gonhog-Creator

/-!
Case split on the history list L of the encoded tag-system
non-equality 5 * foldl(...) + 3 * 2^t =/= 2^(t + 20r + 23). The
empty-history case L = [] collapses the foldl to its seed 7,
leaving 35 + 3 * 2^t =/= 2^(t + 20r + 23), which is decidable by
the 2-adic valuation (2^t must divide 35, forcing t = 0 and
2^(20r + 23) = 38). H2 keeps nonempty histories.
-/

namespace OMA.R_tag_system_11111_20_1_R1_H4_R1

open OMA.S_tag_system_11111_20_1
open OMA.S_tag_system_11111_20_1.Letter

/-- The empty-history case: 35 + 3 * 2^t =/= 2^(t + 20r + 23). -/
def H1 : Prop := ∀ (t r : ℕ), 5 * 7 + 3 * 2 ^ t ≠ 2 ^ (t + (20 * r + 23))

/-- Nonempty histories. -/
def H2 : Prop := ∀ (L : List ℕ) (t r : ℕ), L ≠ [] → (L ++ [t]).Pairwise (· < ·) →
    5 * L.foldl (fun b j => 5*b + 3*2^j) 7 + 3*2^t ≠ 2^(t + (20*r + 23))

theorem main : H1 → H2 → OMA.R_tag_system_11111_20_1_R1.H4 := by
  intro h1 h2 L t r hpw
  by_cases hL : L = []
  · subst hL
    simpa using h1 t r
  · exact h2 L t r hL hpw

end OMA.R_tag_system_11111_20_1_R1_H4_R1
