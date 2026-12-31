import OMAReductions.R_opg_3_flow_conjecture_R2_H2_R1_H2_R1_H2_R2_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_opg_3_flow_conjecture_R2_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1

open OMA.S_opg_3_flow_conjecture
open scoped BigOperators

def H1 : Prop :=
  ∀ n m : ℕ, n ≤ 150 → ∀ (tail head : Fin m → Fin n), EdgeConnected tail head 4 →
    (∀ v, (Finset.univ.filter (fun e => tail e = v)).card +
        (Finset.univ.filter (fun e => head e = v)).card = 5) →
    ¬ EdgeConnected tail head 5 →
    (¬ ∃ (d : ℕ) (F : Finset (Fin m)) (X : Finset (Fin n)), 3 ≤ d ∧
      (∀ e ∈ F, tail e ∈ X ↔ head e ∉ X) ∧
      (∀ v, (F.filter (fun e => tail e = v)).card +
        (F.filter (fun e => head e = v)).card = d)) →
    ∃ X : Finset (Fin n), 2 * X.card = n ∧
      ∀ S : Finset (Fin n), 3 * Int.natAbs (2 * ((S ∩ X).card : ℤ) - (S.card : ℤ)) ≤
        (Finset.univ.filter (fun e =>
          (tail e ∈ S ∧ head e ∉ S) ∨ (tail e ∉ S ∧ head e ∈ S))).card

def H2 : Prop :=
  ∀ n m : ℕ, 150 < n → n ≤ 300 → ∀ (tail head : Fin m → Fin n), EdgeConnected tail head 4 →
    (∀ v, (Finset.univ.filter (fun e => tail e = v)).card +
        (Finset.univ.filter (fun e => head e = v)).card = 5) →
    ¬ EdgeConnected tail head 5 →
    (¬ ∃ (d : ℕ) (F : Finset (Fin m)) (X : Finset (Fin n)), 3 ≤ d ∧
      (∀ e ∈ F, tail e ∈ X ↔ head e ∉ X) ∧
      (∀ v, (F.filter (fun e => tail e = v)).card +
        (F.filter (fun e => head e = v)).card = d)) →
    ∃ X : Finset (Fin n), 2 * X.card = n ∧
      ∀ S : Finset (Fin n), 3 * Int.natAbs (2 * ((S ∩ X).card : ℤ) - (S.card : ℤ)) ≤
        (Finset.univ.filter (fun e =>
          (tail e ∈ S ∧ head e ∉ S) ∨ (tail e ∉ S ∧ head e ∈ S))).card

theorem main : H1 → H2 → OMA.R_opg_3_flow_conjecture_R2_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 n m hhi
  by_cases h : n ≤ 150
  · exact h1 n m h
  · exact h2 n m (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_3_flow_conjecture_R2_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1
