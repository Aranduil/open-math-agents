import OMAReductions.R_oeis_a367857_R1_H1_R1

/-! A palindrome matches each leading bit to the corresponding trailing
bit. The low block of width w is determined by the exponent modulo 2^(w-1). -/

namespace OMA.R_oeis_a367857_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n w i : ℕ, 0 < w → w ≤ (Nat.digits 2 (3^n)).length → i < w →
    (Nat.digits 2 (3^n)).Palindrome →
    3^n / 2^((Nat.digits 2 (3^n)).length-w+i) % 2 =
      3^(n % 2^(w-1)) / 2^(w-1-i) % 2

def H2 : Prop :=
  ∀ n : ℕ, 33 ≤ n → Even n →
    (∀ i < 32, 3^n / 2^((Nat.digits 2 (3^n)).length-32+i) % 2 =
      3^(n % 2^31) / 2^(31-i) % 2) →
    ¬ (Nat.digits 2 (3^n)).Palindrome

theorem main : H1 → H2 → OMA.R_oeis_a367857_R1_H1_R1.H1 := by
  intro test residual n hn even _ pal
  have long : 32 ≤ (Nat.digits 2 (3^n)).length := by
    have hu := Nat.lt_base_pow_length_digits (b := 2) (m := 3^n) (by decide)
    have hl : (2 : ℕ)^32 ≤ 3^n := by
      exact (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) 32).trans
        (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega))
    by_contra h
    have hle : (2 : ℕ)^(Nat.digits 2 (3^n)).length ≤ 2^32 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact residual n hn even (fun i hi => test n 32 i (by decide) long hi pal) pal

end OMA.R_oeis_a367857_R1_H1_R1_H1_R1
