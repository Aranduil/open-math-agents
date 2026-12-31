import OMAReductions.R_oeis_a367857_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.PowModTotient

namespace OMA.P_a367857_binary_prefix

private theorem mirror {xs : List ℕ} (pal : xs.Palindrome) {i j : ℕ}
    (eq : i+j+1=xs.length) : xs.getD i 0 = xs.getD j 0 := by
  have h := List.getElem?_reverse' (l := xs) eq
  rw [pal.reverse_eq] at h
  simpa only [List.getD_eq_getElem?_getD] using
    congrArg (fun v : Option ℕ => v.getD 0) h

private theorem lowBit (n w j : ℕ) (hw : 0 < w) (hj : j < w) :
    3^n/2^j%2 = 3^(n % 2^(w-1))/2^j%2 := by
  have hn : 1 < (2:ℕ)^w := one_lt_pow₀ (by decide) (by omega)
  have hc : (3:ℕ).Coprime (2^w) := (show (3:ℕ).Coprime 2 by decide).pow_right w
  have h := Nat.pow_totient_mod (k := n) hn hc
  have tot : Nat.totient (2^w) = 2^(w-1) := by
    simpa using (Nat.totient_prime_pow Nat.prime_two hw)
  rw [tot] at h
  have hm : 3^n ≡ 3^(n % 2^(w-1)) [MOD 2^w] := h
  have small : (2:ℕ)^(j+1) ∣ 2^w := pow_dvd_pow _ (by omega)
  have reduced := hm.of_dvd small
  have eq := congrArg (fun a : ℕ => a / 2^j)
    (show 3^n%2^(j+1) = 3^(n % 2^(w-1))%2^(j+1) from reduced)
  simpa only [pow_succ, Nat.mod_mul_right_div_self] using eq

theorem every_width : OMA.R_oeis_a367857_R1_H1_R1_H1_R1.H1 := by
  intro n w i hw hlen hi pal
  let j := w-1-i
  let k := (Nat.digits 2 (3^n)).length-w+i
  have hk : j+k+1 = (Nat.digits 2 (3^n)).length := by dsimp [j,k]; omega
  have h := mirror pal hk
  simp only [Nat.getD_digits _ _ (by decide : 2≤2)] at h
  exact h.symm.trans (lowBit n w j hw (by dsimp [j]; omega))

end OMA.P_a367857_binary_prefix

theorem OMA.solution : OMA.R_oeis_a367857_R1_H1_R1_H1_R1.H1 :=
  OMA.P_a367857_binary_prefix.every_width
