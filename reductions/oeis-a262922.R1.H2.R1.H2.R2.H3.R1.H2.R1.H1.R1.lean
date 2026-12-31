import OMAReductions.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1_H2_R1

/-!
Bisect H1 at R = 150.
-/

namespace OMA.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1

open OMA.S_oeis_a262922 OMA.R_oeis_a262922_R1_H2_R1

def H1 : Prop :=
  ∀ R u T N : ℕ, R ≤ 150 → ∀ (d : ℕ → Fin (6*T+1)), 4 ≤ R → 0 < u → 0 < T →
    (∀ n, d (n+T) = d n) →
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) →
    (∃ x, 0 < (d x).val ∧ ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) →
    (∀ x, 0 < (d x).val → (d (x+1)).val = 0 →
        T * sequence R u (N+x) = (d x).val * (N+x+2) →
      2 ≤ (sequence R u (N+x)).gcd (N+x+2)) ∧
    (∃ x, 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2) ∧ R ≤ x ∧
      ¬ (∀ i, 1 ≤ i → i ≤ R → ∃ g, 2 ≤ g ∧
          ∀ k, (sequence R u (N+(x-i)+k*T)).gcd (N+(x-i)+k*T+2) = g) ∧
      ¬ (R + 1 ≤ x ∧ (d (x-R-1)).val = 0 ∧
          (∀ k, (sequence R u (N+(x-R-1)+k*T)).gcd (N+(x-R-1)+k*T+2) = 1) ∧
          (∀ k, (sequence R u (N+(x-R)+k*T)).gcd (N+(x-R)+k*T+2) = 1) ∧
          (∀ j, 2 ≤ j → j ≤ R → ∃ g, 2 ≤ g ∧
            ∀ k, (sequence R u (N+(x-R-1+j)+k*T)).gcd (N+(x-R-1+j)+k*T+2) = g)) ∧
      (∀ k, (sequence R u (N+(x-R)+k*T)).gcd (N+(x-R)+k*T+2) = 1)) →
    (∃ x0, (d x0).val = 0 ∧
      (∀ y, (d y).val = 0 → sequence R u (N+x0) ≤ sequence R u (N+y)) ∧
      2 ≤ sequence R u (N+x0)) →
    Even T → False

def H2 : Prop :=
  ∀ R u T N : ℕ, 150 < R → R ≤ 300 → ∀ (d : ℕ → Fin (6*T+1)), 4 ≤ R → 0 < u → 0 < T →
    (∀ n, d (n+T) = d n) →
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) →
    (∃ x, 0 < (d x).val ∧ ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) →
    (∀ x, 0 < (d x).val → (d (x+1)).val = 0 →
        T * sequence R u (N+x) = (d x).val * (N+x+2) →
      2 ≤ (sequence R u (N+x)).gcd (N+x+2)) ∧
    (∃ x, 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2) ∧ R ≤ x ∧
      ¬ (∀ i, 1 ≤ i → i ≤ R → ∃ g, 2 ≤ g ∧
          ∀ k, (sequence R u (N+(x-i)+k*T)).gcd (N+(x-i)+k*T+2) = g) ∧
      ¬ (R + 1 ≤ x ∧ (d (x-R-1)).val = 0 ∧
          (∀ k, (sequence R u (N+(x-R-1)+k*T)).gcd (N+(x-R-1)+k*T+2) = 1) ∧
          (∀ k, (sequence R u (N+(x-R)+k*T)).gcd (N+(x-R)+k*T+2) = 1) ∧
          (∀ j, 2 ≤ j → j ≤ R → ∃ g, 2 ≤ g ∧
            ∀ k, (sequence R u (N+(x-R-1+j)+k*T)).gcd (N+(x-R-1+j)+k*T+2) = g)) ∧
      (∀ k, (sequence R u (N+(x-R)+k*T)).gcd (N+(x-R)+k*T+2) = 1)) →
    (∃ x0, (d x0).val = 0 ∧
      (∀ y, (d y).val = 0 → sequence R u (N+x0) ≤ sequence R u (N+y)) ∧
      2 ≤ sequence R u (N+x0)) →
    Even T → False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 R u T N hhi
  by_cases h : R ≤ 150
  · exact h1 R u T N h
  · exact h2 R u T N (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1
