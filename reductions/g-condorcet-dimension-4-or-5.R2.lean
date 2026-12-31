import OMAStatements.S_g_condorcet_dimension_4_or_5

/-!
A split by whether there is a nonempty set of at most 36 candidates in which
each member strictly beats every outsider head to head and ties with at most
one other member. It proves nothing by itself.
-/

namespace OMA.R_g_condorcet_dimension_4_or_5_R2

open Finset OMA.S_g_condorcet_dimension_4_or_5

/-- With at least one voter and such a set, at most four candidates suffice to win. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (P : Fin n → (Fin m ≃ Fin m)), 0 < n →
    (∃ C : Finset (Fin m), C.Nonempty ∧ C.card ≤ 36 ∧
      (∀ x ∈ C, ∀ y ∉ C, 2 * (univ.filter fun v => P v y < P v x).card < n) ∧
      (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C,
        2 * (univ.filter fun v => P v x < P v y).card = n →
        2 * (univ.filter fun v => P v x < P v z).card = n → y = z)) →
    ∃ S : Finset (Fin m), S.card ≤ 4 ∧ winning P S

/-- With at least one voter and no such set, at most four candidates suffice to win. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (P : Fin n → (Fin m ≃ Fin m)), 0 < n →
    ¬ (∃ C : Finset (Fin m), C.Nonempty ∧ C.card ≤ 36 ∧
      (∀ x ∈ C, ∀ y ∉ C, 2 * (univ.filter fun v => P v y < P v x).card < n) ∧
      (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C,
        2 * (univ.filter fun v => P v x < P v y).card = n →
        2 * (univ.filter fun v => P v x < P v z).card = n → y = z)) →
    ∃ S : Finset (Fin m), S.card ≤ 4 ∧ winning P S

theorem main : H1 → H2 → type_of% @OMA.S_g_condorcet_dimension_4_or_5.main := by
  intro h₁ h₂ n m P hn
  apply Classical.byContradiction
  intro h
  exact h (h₂ n m P hn (fun hC => h (h₁ n m P hn hC)))

end OMA.R_g_condorcet_dimension_4_or_5_R2
