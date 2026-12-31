import OMAReductions.R_OeisA160324_conjecture3_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at r = 75.
-/

namespace OMA.R_OeisA160324_conjecture3_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ r s : ℕ, r ≤ 75 → 1 < r → 1 < s → r.Coprime s →
    (∃ i : ℕ, OeisA160324.a i = r) →
    (∃ j : ℕ, OeisA160324.a j = s) →
    ∃ n : ℕ, OeisA160324.a n = r * s

def H2 : Prop :=
  ∀ r s : ℕ, 75 < r → r ≤ 150 → 1 < r → 1 < s → r.Coprime s →
    (∃ i : ℕ, OeisA160324.a i = r) →
    (∃ j : ℕ, OeisA160324.a j = s) →
    ∃ n : ℕ, OeisA160324.a n = r * s

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 r s hhi
  by_cases h : r ≤ 75
  · exact h1 r s h
  · exact h2 r s (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA160324_conjecture3_R1_H2_R1_H2_R1_H1_R1_H1_R1
