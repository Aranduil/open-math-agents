import OMAReductions.R_oeis_a333512_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
OEIS A333512. Source https://oeis.org/A333512.
Credit: @Aranduil
The two-digit drop branch is singled out in the reduction by @mikkolaaks0
at https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a333512.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean.

DigitBands.no_two excludes a two-digit decrease across four consecutive
bases when all digit lengths are odd, the final length is at least three
and the number is at least 65536. The proof does not require the digits
to be palindromic or the number to be prime. Other decreases are outside
the scope of this result.
-/

namespace DigitBands

/-- Two strict upper bounds at nonadjacent bases dominate the middle one. -/
lemma middle (n c t : ℕ) (hl : n < c^(t+3))
    (hm : (c+1)^(t+2) ≤ n) (hr : n < (c+2)^(t+1)) : False := by
  have cmp : c*(c+2) ≤ (c+1)^2 := by nlinarith
  have contra : n*n < n*n := calc
    _ < c^(t+3)*(c+2)^(t+1) := Nat.mul_lt_mul_of_lt_of_lt hl hr
    _ = c^2*(c*(c+2))^(t+1) := by
      rw [mul_pow, show t+3 = (t+1)+2 by omega, pow_add]
      ring
    _ ≤ (c+1)^2*((c+1)^2)^(t+1) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left cmp _)
    _ = (c+1)^(t+2)*(c+1)^(t+2) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ n*n := Nat.mul_le_mul hm hm
  exact lt_irrefl _ contra

/-- To rule out a drop at the first base, interpolate with weights 3 and 2. -/
lemma interpolate (b t : ℕ) (hb : 4 ≤ b) :
    ((b+1)^(t+1))^3 * ((b+1)^(t+1))^2 ≤
      (b^(t+2))^3 * ((b+3)^t)^2 := by
  have h : (b+1)^5 ≤ b^6 ∧ (b+1)^5 ≤ b^3*(b+3)^2 := by
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hb
    constructor <;> ring_nf <;> omega
  calc
    _ = (b+1)^5 * ((b+1)^5)^t := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      omega
    _ ≤ b^6 * (b^3*(b+3)^2)^t := Nat.mul_le_mul h.1 (Nat.pow_le_pow_left h.2 _)
    _ = _ := by
      rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_mul, ← pow_add, ← pow_mul, ← pow_mul]
      rw [show 6+3*t=(t+2)*3 by omega, show 2*t=t*2 by omega]

lemma first (n b t : ℕ) (hb : 2 ≤ b) (hn : 65536 ≤ n)
    (hl : b^(t+2) ≤ n) (hm : n < (b+1)^(t+1)) (hr : (b+3)^t ≤ n) : False := by
  by_cases hb4 : 4 ≤ b
  · have h1 := Nat.pow_lt_pow_left (lt_of_le_of_lt hl hm) (by decide : 3 ≠ 0)
    have h2 := Nat.pow_lt_pow_left (lt_of_le_of_lt hr hm) (by decide : 2 ≠ 0)
    exact (not_lt.mpr (interpolate b t hb4)) (Nat.mul_lt_mul_of_lt_of_lt h1 h2)
  · have ht : 8 ≤ t := by
      by_contra! h
      have hh := Nat.pow_le_pow_left (by omega : b+1 ≤ 4) (t+1)
      have h4 := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : t+1 ≤ 8)
      exact (not_lt.mpr hn) (lt_of_lt_of_le hm (hh.trans h4))
    have hh : (b+1)^(t+1) ≤ (b+3)^t := by
      clear hm hl hr
      induction t, ht using Nat.le_induction with
      | base => interval_cases b <;> decide
      | succ t ht ih =>
        rw [pow_succ _ (t+1), pow_succ (b+3) t]
        exact Nat.mul_le_mul ih (by omega)
    exact (not_lt.mpr (hh.trans hr)) hm

/-- At four consecutive bases, all odd lengths cannot drop by exactly two in total. -/
lemma no_two (n b : ℕ) (hb : 2 ≤ b) (hn : 65536 ≤ n)
    (last : 3 ≤ (Nat.digits (b+3) n).length)
    (odd : ∀ i < 4, Odd (Nat.digits (b+i) n).length)
    (gap : (Nat.digits b n).length = (Nat.digits (b+3) n).length + 2) : False := by
  let t := (Nat.digits (b+3) n).length - 1
  have top : (Nat.digits b n).length = t+3 := by omega
  have bot : (Nat.digits (b+3) n).length = t+1 := by omega
  have h0 := (Nat.lt_digits_length_iff hb n).mp (by omega : t+2 < (Nat.digits b n).length)
  have h3 := (Nat.lt_digits_length_iff (by omega : 1 < b+3) n).mp
    (by omega : t < (Nat.digits (b+3) n).length)
  have low := (Nat.digits_length_le_iff hb n).mp top.le
  have high := (Nat.digits_length_le_iff (by omega : 1 < b+3) n).mp bot.le
  obtain ⟨x, hx⟩ := odd 1 (by decide)
  obtain ⟨y, hy⟩ := odd 2 (by decide)
  obtain ⟨z, hz⟩ := odd 3 (by decide)
  by_cases h1 : t+2 < (Nat.digits (b+1) n).length
  · by_cases h2 : t+2 < (Nat.digits (b+2) n).length
    · exact middle n (b+1) t
        (low.trans_le (Nat.pow_le_pow_left (by omega) _))
        ((Nat.lt_digits_length_iff (by omega : 1 < b+2) n).mp h2) high
    · exact middle n b t low
        ((Nat.lt_digits_length_iff (by omega : 1 < b+1) n).mp h1)
        ((Nat.digits_length_le_iff (by omega : 1 < b+2) n).mp (by omega))
  · exact first n b t hb hn h0
      ((Nat.digits_length_le_iff (by omega : 1 < b+1) n).mp (by omega)) h3

end DigitBands

theorem OMA.solution : OMA.R_oeis_a333512_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n b _ hb hn _ _ hlast hodd hgap _
  exact DigitBands.no_two n b hb hn hlast hodd hgap
