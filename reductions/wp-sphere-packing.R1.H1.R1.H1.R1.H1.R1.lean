import OMAReductions.R_wp_sphere_packing_R1_H1_R1_H1_R1

/-!
Bisect H1 at q = 150.
-/

namespace OMA.R_wp_sphere_packing_R1_H1_R1_H1_R1_H1_R1

open MeasureTheory OMA.S_wp_sphere_packing
open Classical in

def H1 : Prop :=
  ∀ q m : ℕ, q ≤ 150 → ∀ (F : Finset (Fin 4 → ℤ)), 2 ≤ q → 0 < m →
    (∀ x ∈ F, ∀ y ∈ F, ∀ k : Fin 4 → ℤ, (x ≠ y ∨ k ≠ 0) →
      4 * (q : ℤ) ^ 2 ≤ ∑ i : Fin 4, (x i - y i + (m : ℤ) * k i) ^ 2) →
    8 * F.card * q ^ 4 ≤ m ^ 4

def H2 : Prop :=
  ∀ q m : ℕ, 150 < q → q ≤ 300 → ∀ (F : Finset (Fin 4 → ℤ)), 2 ≤ q → 0 < m →
    (∀ x ∈ F, ∀ y ∈ F, ∀ k : Fin 4 → ℤ, (x ≠ y ∨ k ≠ 0) →
      4 * (q : ℤ) ^ 2 ≤ ∑ i : Fin 4, (x i - y i + (m : ℤ) * k i) ^ 2) →
    8 * F.card * q ^ 4 ≤ m ^ 4

theorem main : H1 → H2 → OMA.R_wp_sphere_packing_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 q m hhi
  by_cases h : q ≤ 150
  · exact h1 q m h
  · exact h2 q m (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_sphere_packing_R1_H1_R1_H1_R1_H1_R1
