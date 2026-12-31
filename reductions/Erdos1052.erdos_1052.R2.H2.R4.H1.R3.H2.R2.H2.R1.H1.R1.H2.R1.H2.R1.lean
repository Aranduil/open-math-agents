import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H2_R2_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at A = 1200.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ A Q x e : ℕ, 600 < A → A ≤ 1200 → 0 < A → 0 < Q → ∀ T : Finset ℕ,
    (∀ p ∈ T, Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ x) →
    A * (∏ p ∈ T, (1+p)) = Q * 2^e * ∏ p ∈ T, p →
    ((List.range (A+1)).reverse.foldl (fun (n p : ℕ) =>
      if Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ x ∧ Q.factorization p < n.factorization p
      then n / p * (1+p) else n) A) = Q * 2^e

/- Near the Fermat scale, the terminal values of the descending sweep
escape every bounded collection of odd parts. The sweep only uses Q
for its odd valuation thresholds. Its output can have arbitrary residual
prime factors, and the dyadic exponent is free. -/

def H2 : Prop :=
  ∀ A Q x e : ℕ, 1200 < A → 0 < A → 0 < Q → ∀ T : Finset ℕ,
    (∀ p ∈ T, Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ x) →
    A * (∏ p ∈ T, (1+p)) = Q * 2^e * ∏ p ∈ T, p →
    ((List.range (A+1)).reverse.foldl (fun (n p : ℕ) =>
      if Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ x ∧ Q.factorization p < n.factorization p
      then n / p * (1+p) else n) A) = Q * 2^e

/- Near the Fermat scale, the terminal values of the descending sweep
escape every bounded collection of odd parts. The sweep only uses Q
for its odd valuation thresholds. Its output can have arbitrary residual
prime factors, and the dyadic exponent is free. -/

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 A Q x e hlo
  by_cases h : A ≤ 1200
  · exact h1 A Q x e hlo h
  · exact h2 A Q x e (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1
