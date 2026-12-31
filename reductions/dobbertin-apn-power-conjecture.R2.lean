import OMAStatements.S_dobbertin_apn_power_conjecture
import Mathlib

/-!
Structural reduction of `dobbertin-apn-power-conjecture`
(Dobbertin 2000; ePrint 2020/1359).

We eliminate `n = 1` (vacuous) and `n = 2` (since `d = 1` and `d = 2` give
constant derivative `1` on all four elements of `GF(4)`), and separate
Dobbertin's fundamental GCD characterization (`H1`: `gcd(d, 2^n - 1) = 1` for
odd `n`, and `= 3` for even `n`) from the classification of APN power exponents
satisfying that GCD constraint (`H2`).
-/

namespace OMA.R_dobbertin_apn_power_conjecture_R2

open OMA.S_dobbertin_apn_power_conjecture

lemma char_two_add_self (n : ℕ) (x : GaloisField 2 n) : x + x = 0 := by
  have h2 : (2 : GaloisField 2 n) = 0 := CharP.cast_eq_zero (GaloisField 2 n) 2
  calc
    x + x = (2 : GaloisField 2 n) * x := by ring
    _ = 0 := by rw [h2, zero_mul]

lemma not_isAPNPow_two (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d < 2 ^ 2 - 1) :
    ¬ IsAPNPow 2 d := by
  intro hapn
  classical
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    simpa using GaloisField.card 2 2 (by norm_num)
  have hfilt : ∀ x : GaloisField 2 2, (x + 1) ^ d + x ^ d = 1 := by
    intro x
    have hd_cases : d = 1 ∨ d = 2 := by omega
    rcases hd_cases with rfl | rfl
    · simp only [pow_one]
      calc
        x + 1 + x = (x + x) + 1 := by ring
        _ = 1 := by rw [char_two_add_self, zero_add]
    · have h2 : (2 : GaloisField 2 2) = 0 := CharP.cast_eq_zero (GaloisField 2 2) 2
      calc
        (x + 1) ^ 2 + x ^ 2 = (x ^ 2 + x ^ 2) + (2 : GaloisField 2 2) * x + 1 := by ring
        _ = 1 := by rw [char_two_add_self, h2, zero_mul, add_zero, zero_add]
  have hle := hapn 1 1 one_ne_zero
  have hcard_eq : (Finset.univ.filter fun x : GaloisField 2 2 => (x + 1) ^ d + x ^ d = 1).card = 4 := by
    rw [Finset.filter_true_of_mem (fun x _ => hfilt x), Finset.card_univ, hcard]
  have hle' : (Finset.univ.filter fun x : GaloisField 2 2 => (x + 1) ^ d + x ^ d = 1).card ≤ 2 := by
    convert hle
  omega

/-- Dobbertin's GCD theorem: for `n >= 3` and `1 <= d < 2^n - 1`, if `x -> x^d`
is APN on `GF(2^n)`, then `gcd(d, 2^n - 1)` equals `1` when `n` is odd and `3`
when `n` is even. -/
def H1 : Prop :=
  ∀ n d : ℕ, 3 ≤ n → 1 ≤ d → d < 2 ^ n - 1 →
    IsAPNPow n d →
      (Odd n → Nat.gcd d (2 ^ n - 1) = 1) ∧
      (Even n → Nat.gcd d (2 ^ n - 1) = 3)

/-- Classification of APN power exponents on `GF(2^n)` (`n >= 3`) under Dobbertin's
GCD constraint. -/
def H2 : Prop :=
  ∀ n d : ℕ, 3 ≤ n → 1 ≤ d → d < 2 ^ n - 1 →
    IsAPNPow n d →
    (Odd n → Nat.gcd d (2 ^ n - 1) = 1) →
    (Even n → Nat.gcd d (2 ^ n - 1) = 3) →
    KnownAPNExp n d

theorem main : H1 → H2 → type_of% @OMA.S_dobbertin_apn_power_conjecture.main := by
  intro h1 h2 n d hn hd1 hd2 hapn
  rcases lt_or_ge n 3 with hlt | hge
  · have hn_cases : n = 1 ∨ n = 2 := by omega
    rcases hn_cases with rfl | rfl
    · omega
    · exact absurd hapn (not_isAPNPow_two d hd1 hd2)
  · obtain ⟨hodd, heven⟩ := h1 n d hge hd1 hd2 hapn
    exact h2 n d hge hd1 hd2 hapn hodd heven

end OMA.R_dobbertin_apn_power_conjecture_R2
