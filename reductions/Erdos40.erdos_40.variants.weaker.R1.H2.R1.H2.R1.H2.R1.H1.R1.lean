import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band [3, 303] at g = 153.
-/

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Filter Real Set AdditiveCombinatorics

def H1 : Prop :=
  ∀ g : ℕ, 3 ≤ g → g ≤ 153 → ∀ A : Set ℕ, (∀ n, sumRep A n ≤ 2 * g) →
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
  ∀ g : ℕ, 153 < g → g ≤ 303 → ∀ A : Set ℕ, (∀ n, sumRep A n ≤ 2 * g) →
    ((fun n : ℕ ↦ √(n : ℝ)) =O[atTop]
      (fun n ↦ ((A ∩ Icc 1 n).ncard : ℝ))) →
    (∀ d : ℕ, 0 < d →
      ¬ ((fun n : ℕ ↦ √(n : ℝ)) =O[atTop]
        (fun n ↦ (({x : ℕ | x ∈ A ∧ x + d ∈ A} ∩ Icc 1 n).ncard : ℝ)))) →
    (fun n : ℕ ↦ ((({x : ℕ | ∃ m : ℕ, Even m ∧ sumRep A m = 2 * g ∧
      ∃ y : ℕ, x + y = m ∧ x ∈ A ∧ y ∈ A ∧
        ∀ z w : ℕ, z + w = m → z ∈ A → w ∈ A → x ≤ z} ∩ Icc 1 n).ncard : ℝ))) =o[atTop]
      (fun n : ℕ ↦ √(n : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 g hlo hhi
  by_cases h : g ≤ 153
  · exact h1 g hlo h
  · exact h2 g (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1_H2_R1_H2_R1_H1_R1
