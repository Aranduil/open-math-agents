import OMAReductions.R_OeisA83753_conjecture_R1_H1_R1_H3_R1_H1_R2
import Mathlib.Data.Nat.Digits.Lemmas

/-
# Extracting a mirror interval of arbitrary precision

Credit: @retiredrats
Source: https://oeis.org/A083753
Using ofDigits on the reversed prefix preserves internal zeros.
-/

namespace MirrorSlice

theorem truncate (k n : ℕ) :
    Nat.digits 10 (n / 10^k) = (Nat.digits 10 n).drop k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    by_cases hn : n = 0
    · simp [hn]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ih]
    conv => rhs;rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn]
    rfl

end MirrorSlice

theorem OMA.solution : OMA.R_OeisA83753_conjecture_R1_H1_R1_H3_R1_H1_R2.H2 := by
  intro n w len pal
  let k := (Nat.digits 10 n).length-w
  have total : k+w = (Nat.digits 10 n).length := Nat.sub_add_cancel len
  have eq := MirrorSlice.truncate k n
  have rev : (Nat.digits 10 n).take w = (Nat.digits 10 (n/10^k)).reverse := by
    rw [eq]
    change Nat.digits 10 n = (Nat.digits 10 n).reverse at pal
    conv => lhs;rw [pal, List.take_reverse]
  have pos : 0 < (10:ℕ)^k := Nat.pow_pos (by decide)
  refine ⟨n/10^k,k,?_,total,?_,Nat.div_mul_le_self _ _,?_⟩
  · rw [eq,List.length_drop];omega
  · rw [Nat.self_mod_pow_eq_ofDigits_take w n (by decide : 2 ≤ 10), rev]
  · exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
