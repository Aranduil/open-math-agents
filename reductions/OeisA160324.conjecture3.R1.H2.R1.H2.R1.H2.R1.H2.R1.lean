import OMAReductions.R_OeisA160324_conjecture3_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at r = 1200.
-/

namespace OMA.R_OeisA160324_conjecture3_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ r s : ℕ, 600 < r → r ≤ 1200 → 1 < r → 1 < s → r.Coprime s →
    (∃ i : ℕ, OeisA160324.a i = r) →
    (∃ j : ℕ, OeisA160324.a j = s) →
    ∃ n : ℕ, OeisA160324.a n = r * s

def H2 : Prop :=
  ∀ r s : ℕ, 1200 < r → 1 < r → 1 < s → r.Coprime s →
    (∃ i : ℕ, OeisA160324.a i = r) →
    (∃ j : ℕ, OeisA160324.a j = s) →
    ∃ n : ℕ, OeisA160324.a n = r * s

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r s hlo
  by_cases h : r ≤ 1200
  · exact h1 r s hlo h
  · exact h2 r s (Nat.lt_of_not_ge h)

end OMA.R_OeisA160324_conjecture3_R1_H2_R1_H2_R1_H2_R1_H2_R1
