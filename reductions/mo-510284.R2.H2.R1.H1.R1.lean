import OMAReductions.R_mo_510284_R2_H2_R1

/-!
Bisect H1 band [3, 303] at n = 153.
-/

namespace OMA.R_mo_510284_R2_H2_R1_H1_R1

open OMA.S_mo_510284

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 153 → ∃ (p : Finset Cell) (rects : Finset (ℕ × ℕ)),
      IsPolyomino p ∧ rects.card = n ∧ ∀ r ∈ rects, Irreducible p r

def H2 : Prop :=
  ∀ n : ℕ, 153 < n → n ≤ 303 → ∃ (p : Finset Cell) (rects : Finset (ℕ × ℕ)),
      IsPolyomino p ∧ rects.card = n ∧ ∀ r ∈ rects, Irreducible p r

theorem main : H1 → H2 → OMA.R_mo_510284_R2_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 153
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_510284_R2_H2_R1_H1_R1
