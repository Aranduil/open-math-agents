import OMAReductions.R_mo_432432_R2_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at z = 1200.
-/

namespace OMA.R_mo_432432_R2_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ z d a b M : ℕ, 600 < z → z ≤ 1200 → 24 < z → (d = 1 ∨ d = 3) →
    0 < a → 0 < b → Squarefree b → (z+1)*d = a^2*b^3 →
    M*d+z = z^2+1 → Nat.Coprime ((z+1)*d) M →
    ∀ s t : ℕ, 1 < t → M = s*t^2 → (d = 3 ∨ 1 < s) →
    (∀ q : ℕ, q.Prime → q ∣ s → q^5 ≤ M) →
    (∀ q : ℕ, q.Prime → q ∣ t → M < q^5) →
    ∃ q : ℕ, q.Prime ∧ q ∣ s ∧ ¬ q^2 ∣ s

def H2 : Prop :=
  ∀ z d a b M : ℕ, 1200 < z → 24 < z → (d = 1 ∨ d = 3) →
    0 < a → 0 < b → Squarefree b → (z+1)*d = a^2*b^3 →
    M*d+z = z^2+1 → Nat.Coprime ((z+1)*d) M →
    ∀ s t : ℕ, 1 < t → M = s*t^2 → (d = 3 ∨ 1 < s) →
    (∀ q : ℕ, q.Prime → q ∣ s → q^5 ≤ M) →
    (∀ q : ℕ, q.Prime → q ∣ t → M < q^5) →
    ∃ q : ℕ, q.Prime ∧ q ∣ s ∧ ¬ q^2 ∣ s

theorem main : H1 → H2 → OMA.R_mo_432432_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 z d a b M hlo
  by_cases h : z ≤ 1200
  · exact h1 z d a b M hlo h
  · exact h2 z d a b M (Nat.lt_of_not_ge h)

end OMA.R_mo_432432_R2_H1_R1_H2_R1_H2_R1_H2_R1
