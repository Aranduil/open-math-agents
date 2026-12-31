import OMAReductions.R_OeisA160324_conjecture3_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at r = 450.
-/

namespace OMA.R_OeisA160324_conjecture3_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ r s : ℕ, 300 < r → r ≤ 450 → 1 < r → 1 < s → r.Coprime s →
    (∃ i : ℕ, OeisA160324.a i = r) →
    (∃ j : ℕ, OeisA160324.a j = s) →
    ∃ n : ℕ, OeisA160324.a n = r * s

def H2 : Prop :=
  ∀ r s : ℕ, 450 < r → r ≤ 600 → 1 < r → 1 < s → r.Coprime s →
    (∃ i : ℕ, OeisA160324.a i = r) →
    (∃ j : ℕ, OeisA160324.a j = s) →
    ∃ n : ℕ, OeisA160324.a n = r * s

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 r s hlo hhi
  by_cases h : r ≤ 450
  · exact h1 r s hlo h
  · exact h2 r s (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA160324_conjecture3_R1_H2_R1_H2_R1_H2_R1_H1_R1
