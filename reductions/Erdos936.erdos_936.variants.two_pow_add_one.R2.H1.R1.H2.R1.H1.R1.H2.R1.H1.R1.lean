import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 150 → p.Prime → 5 ≤ p → p%4 = 3 →
    (∃ q : ℕ, q.Prime ∧ 3 < q ∧ q%8 = 3 ∧ q^3 ∣ 2^(2*p)-2^p+1) →
    ∃ t : ℕ, t.Prime ∧ 3 < t ∧ t ∣ 2^(2*p)-2^p+1 ∧ ¬ t^2 ∣ 2^(2*p)-2^p+1

def H2 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → p.Prime → 5 ≤ p → p%4 = 3 →
    (∃ q : ℕ, q.Prime ∧ 3 < q ∧ q%8 = 3 ∧ q^3 ∣ 2^(2*p)-2^p+1) →
    ∃ t : ℕ, t.Prime ∧ 3 < t ∧ t ∣ 2^(2*p)-2^p+1 ∧ ¬ t^2 ∣ 2^(2*p)-2^p+1

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 150
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
