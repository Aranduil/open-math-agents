import OMAReductions.R_opg_adams_conjecture_R1_H2_R1_H2_R2_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_opg_adams_conjecture_R1_H2_R1_H2_R2_H2_R1_H1_R1

open OMA.S_opg_adams_conjecture

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (adj : Fin n → Fin n → Prop), 5 ≤ n →
    (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    ¬ (∀ x y z, adj x y → adj y z → adj x z) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ x ∈ S, ∀ y ∉ S, adj x y) →
    ¬ (∃ b, (∃ C ∈ cycles adj, ∃ p ∈ C, p.1 = b) ∧
      ((∃ a, ∀ x, adj x b ↔ x = a) ∨ (∃ c, ∀ y, adj b y ↔ y = c))) →
    (¬ ∃ (S : Finset (Fin n)) (a b : Fin n), a ∈ S ∧ b ∉ S ∧ adj a b ∧
      (∀ x ∈ S, ∀ y ∉ S, adj x y → x = a ∧ y = b) ∧ ∃ C ∈ cycles adj, (a, b) ∈ C) →
    (¬ ∃ v, (∀ w ≠ v, adj v w) ∨ (∀ w ≠ v, adj w v)) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (adj : Fin n → Fin n → Prop), 5 ≤ n →
    (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    ¬ (∀ x y z, adj x y → adj y z → adj x z) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ x ∈ S, ∀ y ∉ S, adj x y) →
    ¬ (∃ b, (∃ C ∈ cycles adj, ∃ p ∈ C, p.1 = b) ∧
      ((∃ a, ∀ x, adj x b ↔ x = a) ∨ (∃ c, ∀ y, adj b y ↔ y = c))) →
    (¬ ∃ (S : Finset (Fin n)) (a b : Fin n), a ∈ S ∧ b ∉ S ∧ adj a b ∧
      (∀ x ∈ S, ∀ y ∉ S, adj x y → x = a ∧ y = b) ∧ ∃ C ∈ cycles adj, (a, b) ∈ C) →
    (¬ ∃ v, (∀ w ≠ v, adj v w) ∨ (∀ w ≠ v, adj w v)) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

theorem main : H1 → H2 → OMA.R_opg_adams_conjecture_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_adams_conjecture_R1_H2_R1_H2_R2_H2_R1_H1_R1
