import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → n % 6 = 1 →
    ∃ (σ : Fin n ≃ Fin n) (y : ℕ → ℤ),
      let a := fun i => ((σ i).val : ℤ)
      let b := fun i => (σ i).val / 2
      let d := fun i => 1 - 2 * (((σ i).val % 2 : ℕ) : ℤ)
      let u := fun j i => if b i = j then d i else 0
      let c := fun i k => if b i < b k then (-1 : ℤ) else if b k < b i then 1 else 0
      let K := ((n : ℤ) - 1) * (n + 2) / 3
      (∀ i, (σ i).val = n - 1 → i.val = 0) ∧
      (∀ i k, i < k → b i = b k → σ i < σ k) ∧
      (∀ j, y j = 0 ∨ y j = 1) ∧ y (n / 2) = 0 ∧
      ∀ t : Fin n, t.val ≠ 0 → 2 * t.val ≤ n →
        let D := ∑ i, |a i - a (i + t)|
        let A := fun j => ∑ i, c i (i + t) * (u j i - u j (i + t))
        |D + (∑ j ∈ range (n / 2), A j * y j) - (K + 1)| ≤ 1

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → n % 6 = 1 →
    ∃ (σ : Fin n ≃ Fin n) (y : ℕ → ℤ),
      let a := fun i => ((σ i).val : ℤ)
      let b := fun i => (σ i).val / 2
      let d := fun i => 1 - 2 * (((σ i).val % 2 : ℕ) : ℤ)
      let u := fun j i => if b i = j then d i else 0
      let c := fun i k => if b i < b k then (-1 : ℤ) else if b k < b i then 1 else 0
      let K := ((n : ℤ) - 1) * (n + 2) / 3
      (∀ i, (σ i).val = n - 1 → i.val = 0) ∧
      (∀ i k, i < k → b i = b k → σ i < σ k) ∧
      (∀ j, y j = 0 ∨ y j = 1) ∧ y (n / 2) = 0 ∧
      ∀ t : Fin n, t.val ≠ 0 → 2 * t.val ≤ n →
        let D := ∑ i, |a i - a (i + t)|
        let A := fun j => ∑ i, c i (i + t) * (u j i - u j (i + t))
        |D + (∑ j ∈ range (n / 2), A j * y j) - (K + 1)| ≤ 1

theorem main : H1 → H2 → OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1
