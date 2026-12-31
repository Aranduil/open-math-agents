import OMAReductions.R_OeisA83753_conjecture_R1_H1_R1_H3_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
# Reducing palindromic powers to a restricted approximation problem

Credit: @retiredrats
Source: https://oeis.org/A083753

For the infinite range use just w digits at either end, where w is
the number of digits of p^4. The allowed leading integer f is
less than 10*p^4. Its reversal (including any leading zeros in
the reversed block) is prescribed by modular exponentiation.
Thus we only ask for separation from one short interval per scale.
This is a sufficient condition, stronger than non-palindromicity.
-/

namespace OMA.R_OeisA83753_conjecture_R1_H1_R1_H3_R1_H1_R2
open OeisA83753

/-- Odd exponents from 5 to 2047, including the composites. -/
def H1 : Prop :=
  ∀ x j : ℕ, 2 ≤ x → x ≤ 300 → j < 1022 → ¬ IsDecimalPalindrome (x^(2*j+5))

/-- Any prescribed length of the two end blocks. -/
def H2 : Prop :=
  ∀ n w : ℕ, w ≤ (Nat.digits 10 n).length → IsDecimalPalindrome n →
    ∃ f k : ℕ, (Nat.digits 10 f).length = w ∧ k+w = (Nat.digits 10 n).length ∧
      n % 10^w = Nat.ofDigits 10 (Nat.digits 10 f).reverse ∧
      f*10^k ≤ n ∧ n < (f+1)*10^k

/-- The remaining separation question only uses a logarithmic number
of digits at each end. The parity fixes the allowed scales. -/
def H3 : Prop :=
  ∀ x p : ℕ, 2 ≤ x → x ≤ 300 → p.Prime → 2047 < p →
    let w := (Nat.digits 10 (p^4)).length
    ∀ f k : ℕ, (Nat.digits 10 f).length = w → Odd (k+w) →
      x^p % 10^w = Nat.ofDigits 10 (Nat.digits 10 f).reverse →
      f*10^k ≤ x^p → (f+1)*10^k ≤ x^p

lemma size (p : ℕ) (h : 16 ≤ p) : p^4 ≤ 2^p := by
  induction p, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have b := Nat.pow_le_pow_left (show 16*(n+1) ≤ 17*n by omega) 4
    rw [mul_pow,mul_pow] at b
    have c := Nat.mul_le_mul_left (17^4) ih
    rw [pow_succ (2 : ℕ) n]
    omega

theorem main : H1 → H2 → H3 → OMA.R_OeisA83753_conjecture_R1_H1_R1_H3_R1.H1 := by
  intro finitePart mirror avoid x p hx lx prime hp _ odd pal
  by_cases low : p ≤ 2047
  · obtain ⟨t,ht⟩ := prime.odd_of_ne_two (by omega)
    have e : p = 2*(t-2)+5 := by omega
    exact finitePart x (t-2) lx hx (by omega) (e ▸ pal)
  have small := (size p (by omega)).trans (Nat.pow_le_pow_left (show 2 ≤ x from lx) p)
  let w := (Nat.digits 10 (p^4)).length
  have hl : w ≤ (Nat.digits 10 (x^p)).length :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
      (small.trans_lt (Nat.lt_base_pow_length_digits (by decide)))
  obtain ⟨f,k,len,total,rev,le,lt⟩ := mirror _ w hl pal
  exact Nat.not_le_of_lt lt (avoid x p lx hx prime (by omega) f k len
    (by change Odd (k+w);rw [total];exact odd) rev le)

end OMA.R_OeisA83753_conjecture_R1_H1_R1_H3_R1_H1_R2
