import OMAReductions.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 450 → p.Prime → 3 ≤ p →
    Set.Finite { a : ℕ | ∃ S : Finset ℕ, (∀ n ∈ S, 0 < n) ∧ 1 ∈ S ∧
      a = ∑ n ∈ S, n.factorial ∧ (∃ m : ℕ, m ^ p = a) ∧
      (p ∣ a → p ^ p ∣ a) ∧
      (¬ p ∣ a → (∑ n ∈ S.filter (· < 2 * p), n.factorial) ^ (p - 1) ≡ 1 [MOD p ^ 2]) }

def H2 : Prop :=
  ∀ p : ℕ, 450 < p → p ≤ 600 → p.Prime → 3 ≤ p →
    Set.Finite { a : ℕ | ∃ S : Finset ℕ, (∀ n ∈ S, 0 < n) ∧ 1 ∈ S ∧
      a = ∑ n ∈ S, n.factorial ∧ (∃ m : ℕ, m ^ p = a) ∧
      (p ∣ a → p ^ p ∣ a) ∧
      (¬ p ∣ a → (∑ n ∈ S.filter (· < 2 * p), n.factorial) ^ (p - 1) ≡ 1 [MOD p ^ 2]) }

theorem main : H1 → H2 → OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 p hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H1_R1_H2_R1_H1_R1
