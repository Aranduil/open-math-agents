import OMAReductions.R_mo_329937_R2_H2_R1_H2_R1

/-!
Bisect H1 band (301, 602] at n = 451.
-/

namespace OMA.R_mo_329937_R2_H2_R1_H2_R1_H1_R1

open OMA.S_mo_329937

def H1 : Prop :=
  ∀ n : ℕ, 301 < n → n ≤ 451 → ∀ T : Finset (Finset (Fin n)),
    IsLinear T → (∀ L ∈ T, 2 < L.card) →
    (∃ A ∈ T, ∃ B ∈ T, A.card ≠ B.card) →
    (∀ W : Finset (Fin n), W.card = 3 → ∃ A ∈ T, 2 ≤ (W ∩ A).card) →
    2 ≤ (T.filter (fun L => 3 < L.card)).card →
    (∀ L ∈ T, 3 < L.card → ∀ P : Finset (Finset (Fin n)),
      P.Nonempty → (∀ A ∈ P, A.card = 3) →
      IsLinear (T.erase L ∪ P) →
      ∃ c : Finset (Fin n) → Fin (n - 1),
      (∀ A ∈ (T.erase L ∪ P), ∀ B ∈ (T.erase L ∪ P), A ≠ B →
        (A ∩ B).Nonempty → c A ≠ c B) ∧
      ∀ i : Fin (n - 1), ∃ B ∈ T.erase L, (L ∩ B).Nonempty ∧ c B = i) →
    IsColorable T (n - 1)

def H2 : Prop :=
  ∀ n : ℕ, 451 < n → n ≤ 602 → ∀ T : Finset (Finset (Fin n)),
    IsLinear T → (∀ L ∈ T, 2 < L.card) →
    (∃ A ∈ T, ∃ B ∈ T, A.card ≠ B.card) →
    (∀ W : Finset (Fin n), W.card = 3 → ∃ A ∈ T, 2 ≤ (W ∩ A).card) →
    2 ≤ (T.filter (fun L => 3 < L.card)).card →
    (∀ L ∈ T, 3 < L.card → ∀ P : Finset (Finset (Fin n)),
      P.Nonempty → (∀ A ∈ P, A.card = 3) →
      IsLinear (T.erase L ∪ P) →
      ∃ c : Finset (Fin n) → Fin (n - 1),
      (∀ A ∈ (T.erase L ∪ P), ∀ B ∈ (T.erase L ∪ P), A ≠ B →
        (A ∩ B).Nonempty → c A ≠ c B) ∧
      ∀ i : Fin (n - 1), ∃ B ∈ T.erase L, (L ∩ B).Nonempty ∧ c B = i) →
    IsColorable T (n - 1)

theorem main : H1 → H2 → OMA.R_mo_329937_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 451
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_329937_R2_H2_R1_H2_R1_H1_R1
