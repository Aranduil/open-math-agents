import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1_H2_R1

-- Credit: @mikkolaaks0
-- Source: https://arxiv.org/abs/2604.14639
-- Finite geometric comparison for the powered binomial sums in row 3k+1.

namespace SmallPower

-- Clear all positive denominators and expand the two subtractions.
-- Only powers of nonnegative integers remain.
private def passes (k l : ℕ) : Bool :=
  if l < 32 ∨ l < k then true else
    let a := (k+4)^l
    let b := k^l
    let c := 2^l
    let d := (k+2)^l
    let e := (2*k+1)^l
    decide (2*(4*(k+1)^2*(k+4))^l + (a+b*c)*(d+2*b)*e <
      (a*c+b)*(d+2*b)*e)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem table :
    (List.range 32).all (fun m => (List.range (4*m)).all (passes (2*m))) = true := by
  decide +kernel

theorem compare_small (k l : ℕ) (he : Even k) (hk : k < 64)
    (hl : 32 ≤ l) (hkl : k ≤ l) (hlt : l < 2*k) :
    (2:ℝ) * (2*((k:ℝ)+1)^2/(((k:ℝ)+2)*(2*(k:ℝ)+1)))^l <
      (1-((k:ℝ)/(k+4))^l) * (1-(1/(2:ℝ))^l) * (1+2*((k:ℝ)/(k+2))^l) := by
  obtain ⟨m, hm⟩ := he
  rw [← two_mul] at hm
  have t := List.all_eq_true.mp table m (List.mem_range.mpr (by omega))
  have p := List.all_eq_true.mp t l (List.mem_range.mpr (by omega))
  rw [← hm] at p
  unfold passes at p
  simp only [not_lt.mpr hl, not_lt.mpr hkl, or_self, if_false, decide_eq_true_eq] at p
  have r : 2*(4*((k:ℝ)+1)^2*(k+4))^l +
      (((k:ℝ)+4)^l + (k:ℝ)^l*2^l)*((k+2:ℝ)^l+2*k^l)*(2*k+1:ℝ)^l <
      ((k+4:ℝ)^l*2^l+k^l)*((k+2:ℝ)^l+2*k^l)*(2*k+1:ℝ)^l := by exact_mod_cast p
  simp only [div_pow, one_pow, mul_pow] at r ⊢
  field_simp
  rw [show (4:ℝ)^l = (2^l)^2 by rw [← pow_mul, Nat.mul_comm l 2, pow_mul]; norm_num] at r
  linarith only [r]

end SmallPower

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1_H2_R1.H1 := by
  exact SmallPower.compare_small
