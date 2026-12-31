import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at e = 75.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)

def H1 : Prop :=
  ∀ e : ℕ, e ≤ 75 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({11,17,19} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 8 = 0 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → (¬ 13 ∣ n → z < 211) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d*w →
      Nat.Coprime w (1+z^d) ∧ ∀ b : ℕ, b ∣ 2^(n.factorization 2)+1 → ∀ T : Finset ℕ,
      (∀ p ∈ T, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ b*(1+z^d) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x+1) r p) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q*q ∣ b*(1+z^d)*∏ p ∈ T, (p+1)) →
    n.factorization z = e → ∀ k : ℕ, padicValNat 2 n = 4*k+2 →
    (∃ p r : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ z ∧ z ∣ p+1 ∧ r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧
      r ∣ 2*2^k*(2^k+1)+1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x+1) r p) →
    (∀ p, p.Prime → p ∣ 2*2^k*(2^k-1)+1 → p ≤ B) ∨
    (∀ p, p.Prime → p ∣ 2*2^k*(2^k+1)+1 → p ≤ B)

def H2 : Prop :=
  ∀ e : ℕ, 75 < e → e ≤ 150 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({11,17,19} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 8 = 0 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → (¬ 13 ∣ n → z < 211) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d*w →
      Nat.Coprime w (1+z^d) ∧ ∀ b : ℕ, b ∣ 2^(n.factorization 2)+1 → ∀ T : Finset ℕ,
      (∀ p ∈ T, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ b*(1+z^d) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x+1) r p) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q*q ∣ b*(1+z^d)*∏ p ∈ T, (p+1)) →
    n.factorization z = e → ∀ k : ℕ, padicValNat 2 n = 4*k+2 →
    (∃ p r : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ z ∧ z ∣ p+1 ∧ r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧
      r ∣ 2*2^k*(2^k+1)+1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x+1) r p) →
    (∀ p, p.Prime → p ∣ 2*2^k*(2^k-1)+1 → p ≤ B) ∨
    (∀ p, p.Prime → p ∣ 2*2^k*(2^k+1)+1 → p ≤ B)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 e hhi
  by_cases h : e ≤ 75
  · exact h1 e h
  · exact h2 e (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
