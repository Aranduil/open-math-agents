import OMAStatements.S_oeis_a269496

open Finset PowerSeries
open OMA.S_oeis_a269496

def B (x y : ℕ) : ℚ := if x ≠ y + 1 ∧ y ≠ x + 1 then 0 else 1

theorem A {n} (a b c d e : Fin (n + 1)) : (if allowed (repeats a b c d e) then 1 else 0 : ℚ) = 1 - (if b = a then if d = c then B a c else 0 else 0) - (if c = b then if e = d then B b d else 0 else 0) - if b = a then if e = d then B a d - (if c = a then B a d else 0) - (if c = d then B a d else 0) else 0 else 0 := by
  by_cases b = a <;> by_cases c = b <;> by_cases d = c <;> by_cases e = d <;> simp_all [repeats, allowed, B] <;> grind

theorem V (k : ℕ) : ∑ x ∈ range (k + 2), ∑ y ∈ range (k + 2), B x y = 2 * k + 2 := by
  have h x : ∑ y ∈ range (k + 2), B x y = (if x ≤ k then 1 else 0) + if 0 < x ∧ x ≤ k + 2 then 1 else 0 := by
    rw [sum_congr rfl fun y _ => (show _ = (if y = x + 1 then 1 else 0 : ℚ) + if y = x - 1 then if 0 < x then 1 else 0 else 0 by grind [B])]
    simp [sum_add_distrib, sum_sub_distrib, -sum_boole]
    grind
  simp only [h]
  rw [sum_range_succ, sum_range_succ', sum_eq_card_nsmul (b := 2)] <;> simp <;> grind

theorem J (k) : count (k + 1) = (k + 2) ^ 5 - (3 * k + 4) * (2 * k + 2) := by
  have V := V k
  simp only [sum_range] at V
  simp [count, A, sum_sub_distrib, sum_ite_irrel, ← mul_sum, V]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a269496.main := by
  refine ⟨by rintro (_ | n) <;> [decide +kernel; (rw [J]; push_cast; ring)], fun n => by simp [terms, J]; ring, ?_⟩
  ring_nf
  ext (_|_|_|_|_|_|_|_|n) <;> simp [← map_ofNat C,coeff_X,coeff_X_pow_mul',coeff_X_pow,terms,J] <;> ring
