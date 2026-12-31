import OMAReductions.R_oeis_a393331_R1
import Mathlib

/-!
# Within-row collisions in square-length decimal words
Credit: @Zihanbubu. Source: https://oeis.org/A393331.
Cut a word of length h^2 into h consecutive rows. Only count ordered
pairs of DISTINCT positions in the same row carrying equal digits. The
budget h^3/10 is slightly above the independent fair mean h^2*(h-1)/10.
H1, proved below, pools these local statistics by Cauchy-Schwarz. H2 is
an open digit problem, asking for such squares for unbounded side lengths.
This concerns the approximation part only.
-/

namespace OMA.R_oeis_a393331_R1_H2_R1
open OMA.S_oeis_a393331
open Finset

def H1 : Prop :=
  ∀ (h : ℕ) (c : Fin h → ℕ → ℝ),
    (∑ i, ∑ d ∈ range 10, c i d) = (h:ℝ)^2 →
    (∑ i, ∑ d ∈ range 10, c i d * (c i d - 1)) ≤ (h:ℝ)^3/10 →
    (∑ d ∈ range 10, ((∑ i, c i d) - (h:ℝ)^2/10)^2) ≤ (h:ℝ)^3

def H2 : Prop :=
  ∀ B : ℕ, ∃ h k : ℕ, B < h ∧ ∃ w : Fin h → List ℕ,
    (List.ofFn w).flatten = Nat.digits 10 (2^k) ∧
    (∀ i, (w i).length = h) ∧
    (∑ i, ∑ d ∈ range 10,
      ((w i).count d : ℝ) * (((w i).count d : ℝ) - 1)) ≤ (h:ℝ)^3/10

theorem pooling : H1 := by
  intro h c mass pairs
  have second : (∑ i, ∑ d ∈ range 10, (c i d)^2) ≤ (h:ℝ)^3/10 + (h:ℝ)^2 := by
    simp_rw [mul_sub, mul_one, ← sq, sum_sub_distrib] at pairs
    linarith
  have global : (∑ d ∈ range 10, (∑ i, c i d)^2) ≤
      (h:ℝ) * ((h:ℝ)^3/10 + (h:ℝ)^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left second (Nat.cast_nonneg h))
    rw [sum_comm (s := univ) (t := range 10), mul_sum]
    refine sum_le_sum fun d _ => ?_
    simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin h))) (f := fun i => c i d)
  rw [sum_comm] at mass
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
  rw [mass, sum_const, card_range, nsmul_eq_mul]
  push_cast
  linarith

private theorem tally (l : List ℕ) (hl : ∀ d ∈ l, d < 10) :
    ∑ d ∈ range 10, l.count d = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a ∈ range 10 := mem_range.mpr (hl _ (by simp))
    have ht := ih fun d hd => hl _ (by simp [hd])
    simp only [List.count_cons, beq_iff_eq, sum_add_distrib, ht, List.length_cons]
    simp [ha]

theorem main : H1 → H2 → OMA.R_oeis_a393331_R1.H2 := by
  intro pool localPairs ε hε
  obtain ⟨B,hB⟩ := exists_nat_gt (1 / ε^2)
  obtain ⟨h,k,hbig,w,hw,hwlen,hcol⟩ := localPairs B
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have len : ((Nat.digits 10 (2^k)).length : ℝ) = (h:ℝ)^2 := by
    rw [← hw, List.length_flatten, List.map_ofFn, List.sum_ofFn]
    simp [hwlen, sq]
  let c := fun (i : Fin h) (d : ℕ) => ((w i).count d : ℝ)
  have cols (d : ℕ) : ∑ i, c i d = ((Nat.digits 10 (2^k)).count d : ℝ) := by
    rw [← hw, List.count_flatten, List.map_ofFn, List.sum_ofFn]
    simp [c]
  have mass : (∑ i, ∑ d ∈ range 10, c i d) = (h:ℝ)^2 := by
    rw [sum_comm]
    simp_rw [cols]
    have t := tally (Nat.digits 10 (2^k)) (fun d hd =>
      Nat.digits_lt_base (by decide : 1 < 10) hd)
    rw [← Nat.cast_sum, t, len]
  have hpool := pool h c mass hcol
  refine ⟨k, (Real.sqrt_lt' hε).mpr ?_⟩
  have eqn (d : ℕ) : (proportion k d - 1/10)^2 =
      ((∑ i, c i d) - (h:ℝ)^2/10)^2 / ((h:ℝ)^2)^2 := by
    rw [proportion, cols, len]
    field_simp
  simp_rw [eqn]
  rw [← sum_div]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right hpool (by positivity))
  have tiny : 1 / (h:ℝ) < ε^2 := by
    have small : 1 / ε^2 < (h:ℝ) := hB.trans (by exact_mod_cast hbig)
    rw [div_lt_iff₀ hp, mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < ε^2)).mp small
  calc
    _ = 1 / (h:ℝ) := by field_simp
    _ < _ := tiny

end OMA.R_oeis_a393331_R1_H2_R1
