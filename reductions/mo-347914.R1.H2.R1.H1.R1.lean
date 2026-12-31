import OMAReductions.R_mo_347914_R1_H2_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_mo_347914_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 150 → ∀ (hm : 0 < m), 3 ≤ m → ∀ (q : Fin m → ℕ), Function.Injective q → (∀ i, 2 ≤ q i) →
    ∃ A : Fin m → ℤ, (∀ i, A i ≠ 0) ∧
      {p : ℕ | p.Prime ∧ ∀ n : ℕ, ¬ (p : ℤ) ∣ ∑ i, A i * (q i : ℤ) ^ n}.Infinite

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → ∀ (hm : 0 < m), 3 ≤ m → ∀ (q : Fin m → ℕ), Function.Injective q → (∀ i, 2 ≤ q i) →
    ∃ A : Fin m → ℤ, (∀ i, A i ≠ 0) ∧
      {p : ℕ | p.Prime ∧ ∀ n : ℕ, ¬ (p : ℤ) ∣ ∑ i, A i * (q i : ℤ) ^ n}.Infinite

theorem main : H1 → H2 → OMA.R_mo_347914_R1_H2_R1.H1 := by
  intro h1 h2 m hhi
  by_cases h : m ≤ 150
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_347914_R1_H2_R1_H1_R1
