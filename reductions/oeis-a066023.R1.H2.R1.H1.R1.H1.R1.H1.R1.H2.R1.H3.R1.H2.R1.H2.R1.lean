import OMAReductions.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n m A B : ℕ, 600 < n → n ≤ 1200 → 5000 ≤ n → n < m → n^3≤2*m → 4*m<3*n^3 →
    n+1∣m^7+1 → (n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-n+1=(A:ℤ)*B → A.Coprime B → (n+1).Coprime (A*B) →
    (A:ℤ) ∣ (m:ℤ)-(n:ℤ)^5 → (B:ℤ) ∣ (m:ℤ)+(n:ℤ)^6 → False

def H2 : Prop :=
  ∀ n m A B : ℕ, 1200 < n → 5000 ≤ n → n < m → n^3≤2*m → 4*m<3*n^3 →
    n+1∣m^7+1 → (n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-n+1=(A:ℤ)*B → A.Coprime B → (n+1).Coprime (A*B) →
    (A:ℤ) ∣ (m:ℤ)-(n:ℤ)^5 → (B:ℤ) ∣ (m:ℤ)+(n:ℤ)^6 → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n m A B hlo
  by_cases h : n ≤ 1200
  · exact h1 n m A B hlo h
  · exact h2 n m A B (Nat.lt_of_not_ge h)

end OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
