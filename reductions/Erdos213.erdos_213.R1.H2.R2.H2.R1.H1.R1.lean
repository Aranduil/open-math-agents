import OMAReductions.R_Erdos213_erdos_213_R1_H2_R2_H2_R1

/-!
Bisect H1 band [4, 304] at n = 154.
-/

namespace OMA.R_Erdos213_erdos_213_R1_H2_R2_H2_R1_H1_R1

open Finset EuclideanGeometry
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 154 → ∃ L : ℕ,
    ∀ (m : ℕ) (P : Fin m → Fin m → Prop) (T : Fin m → Fin m → Fin m → Prop)
      (G : Fin m → Fin m → Fin m → Fin m → Prop),
    (∀ i j k l, T i j k → T i j l → ¬ G i j k l) →
    L * (∑ i, ∑ j, ∑ k, ∑ l,
      @ite ℕ (P i j ∧ G i j k l) (Classical.propDecidable _) 0 1) < m^4 →
    ∃ f : Fin n → Fin m,
      (∀ i j, i ≠ j → P (f i) (f j)) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ T (f i) (f j) (f k)) ∧
      ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        G (f i) (f j) (f k) (f l)

def H2 : Prop :=
  ∀ n : ℕ, 154 < n → n ≤ 304 → ∃ L : ℕ,
    ∀ (m : ℕ) (P : Fin m → Fin m → Prop) (T : Fin m → Fin m → Fin m → Prop)
      (G : Fin m → Fin m → Fin m → Fin m → Prop),
    (∀ i j k l, T i j k → T i j l → ¬ G i j k l) →
    L * (∑ i, ∑ j, ∑ k, ∑ l,
      @ite ℕ (P i j ∧ G i j k l) (Classical.propDecidable _) 0 1) < m^4 →
    ∃ f : Fin n → Fin m,
      (∀ i j, i ≠ j → P (f i) (f j)) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ T (f i) (f j) (f k)) ∧
      ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        G (f i) (f j) (f k) (f l)

theorem main : H1 → H2 → OMA.R_Erdos213_erdos_213_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 154
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos213_erdos_213_R1_H2_R2_H2_R1_H1_R1
