import OMAReductions.R_oeis_a002385_R3_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- Only 919 and 929 are palindromic primes in this interval.
   Their prime indices are 157 and 158, neither a palindrome. -/

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma candidates (p : ℕ) (lo : 800 < p) (hi : p ≤ 1600)
    (pal : (Nat.digits 10 p).Palindrome) (hp : p.Prime) :
    p = 919 ∨ p = 929 := by
  have check : (List.range 800).all (fun i =>
      let x := i + 801
      decide ((Nat.digits 10 x).reverse = Nat.digits 10 x → x.Prime →
        x = 919 ∨ x = 929)) = true := by decide +kernel
  have h := of_decide_eq_true
    (List.all_eq_true.mp check (p - 801) (List.mem_range.mpr (by omega)))
  rw [show p - 801 + 801 = p by omega] at h
  exact h pal.reverse_eq hp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a002385_R3_H1_R1_H2_R1_H2_R1.H1 := by
  rintro p lo hi _ _ ⟨⟨hp, pal⟩, _, hindex⟩
  have h := hindex.reverse_eq
  rcases candidates p lo hi pal hp with rfl | rfl
  · rw [show Nat.primeCounting 919 = 157 by decide +kernel] at h
    exact (by decide : (Nat.digits 10 157).reverse ≠ Nat.digits 10 157) h
  · rw [show Nat.primeCounting 929 = 158 by decide +kernel] at h
    exact (by decide : (Nat.digits 10 158).reverse ≠ Nat.digits 10 158) h
