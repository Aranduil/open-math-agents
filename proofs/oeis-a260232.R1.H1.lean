import OMAReductions.R_oeis_a260232_R1
import Mathlib

-- Target step: oeis-a260232.R1.H1 (OMA.R_oeis_a260232_R1.H1)
namespace OMA.P_oeis_a260232_R1_H1

lemma pc_nth (k : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime k) = k + 1 := by
  have h2 : Nat.Prime (Nat.nth Nat.Prime k) := Nat.prime_nth_prime k
  first
    | rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ,
        Nat.count_nth_of_infinite Nat.infinite_setOf_prime, if_pos h2]
    | simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ,
        Nat.count_nth_of_infinite Nat.infinite_setOf_prime, h2]

end OMA.P_oeis_a260232_R1_H1

open OMA.P_oeis_a260232_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a260232_R1.H1 := by
  unfold OMA.R_oeis_a260232_R1.H1
  intro r hr
  have hnum : 0 < r.num := Rat.num_pos.mpr hr
  have hden : 0 < r.den := r.den_pos
  obtain ⟨a, ha'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r.num - 1 by omega)
  have ha : r.num = (a : ℤ) + 1 := by omega
  obtain ⟨b, hb⟩ : ∃ b : ℕ, r.den = b + 1 := ⟨r.den - 1, by omega⟩
  refine ⟨Nat.nth Nat.Prime a, Nat.nth Nat.Prime b, Nat.prime_nth_prime a,
    Nat.prime_nth_prime b, ?_⟩
  rw [mul_one, mul_one, pc_nth, pc_nth]
  have h := (Rat.num_div_den r).symm
  rw [ha, hb] at h
  push_cast at h ⊢
  exact h
