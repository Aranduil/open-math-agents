import OMAReductions.R_Erdos1055_erdos_1055_R1_H2_R1
import Mathlib

/-!
Threshold split for H1 of Erdos1055.erdos_1055.R1.H2.R1 at B = 2519422.
For smaller B the prime q = 2519423 = 2 ^ 7 * 3 ^ 9 - 1 works. The leftover is
the same statement for larger B.
-/

namespace OMA.R_Erdos1055_erdos_1055_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 2519422 → ∃ q : ℕ, B < q ∧ q.Prime ∧ (q + 1).primeFactors ⊆ {2, 3}

def H2 : Prop :=
  ∀ B : ℕ, 2519422 < B → ∃ q : ℕ, B < q ∧ q.Prime ∧ (q + 1).primeFactors ⊆ {2, 3}

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨2519423, by omega, by norm_num, ?_⟩
  have h : 2519423 + 1 = 2 ^ 7 * 3 ^ 9 := by norm_num
  rw [h, Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
  intro x hx
  simp only [Finset.mem_union, Finset.mem_singleton] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact hx

theorem main : H1 → H2 → OMA.R_Erdos1055_erdos_1055_R1_H2_R1.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 2519422 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_Erdos1055_erdos_1055_R1_H2_R1_H1_R1
