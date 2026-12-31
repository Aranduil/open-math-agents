import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at g = 1212.
-/

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Filter Real Set AdditiveCombinatorics

def H1 : Prop :=
  ∀ g : ℕ, 606 < g → g ≤ 1212 → ∀ A : Set ℕ, (∀ n, sumRep A n ≤ 2 * g) →
    ((fun n : ℕ ↦ √(n : ℝ)) =O[atTop]
      (fun n ↦ ((A ∩ Icc 1 n).ncard : ℝ))) →
    (∀ d : ℕ, 0 < d →
      ¬ ((fun n : ℕ ↦ √(n : ℝ)) =O[atTop]
        (fun n ↦ (({x : ℕ | x ∈ A ∧ x + d ∈ A} ∩ Icc 1 n).ncard : ℝ)))) →
    (fun n : ℕ ↦ ((({x : ℕ | ∃ m : ℕ, Even m ∧ sumRep A m = 2 * g ∧
      ∃ y : ℕ, x + y = m ∧ x ∈ A ∧ y ∈ A ∧
        ∀ z w : ℕ, z + w = m → z ∈ A → w ∈ A → x ≤ z} ∩ Icc 1 n).ncard : ℝ))) =o[atTop]
      (fun n : ℕ ↦ √(n : ℝ))

def H2 : Prop :=
  ∀ g : ℕ, 1212 < g → ∀ A : Set ℕ, (∀ n, sumRep A n ≤ 2 * g) →
    ((fun n : ℕ ↦ √(n : ℝ)) =O[atTop]
      (fun n ↦ ((A ∩ Icc 1 n).ncard : ℝ))) →
    (∀ d : ℕ, 0 < d →
      ¬ ((fun n : ℕ ↦ √(n : ℝ)) =O[atTop]
        (fun n ↦ (({x : ℕ | x ∈ A ∧ x + d ∈ A} ∩ Icc 1 n).ncard : ℝ)))) →
    (fun n : ℕ ↦ ((({x : ℕ | ∃ m : ℕ, Even m ∧ sumRep A m = 2 * g ∧
      ∃ y : ℕ, x + y = m ∧ x ∈ A ∧ y ∈ A ∧
        ∀ z w : ℕ, z + w = m → z ∈ A → w ∈ A → x ≤ z} ∩ Icc 1 n).ncard : ℝ))) =o[atTop]
      (fun n : ℕ ↦ √(n : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 g hlo
  by_cases h : g ≤ 1212
  · exact h1 g hlo h
  · exact h2 g (Nat.lt_of_not_ge h)

end OMA.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
