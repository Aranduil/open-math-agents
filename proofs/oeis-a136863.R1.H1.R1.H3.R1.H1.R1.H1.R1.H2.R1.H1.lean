import OMAReductions.R_oeis_a136863_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

/-!
The stated window contains no number that is 1 mod 1000. We instead
give an obstruction for arbitrary lengths in this trailing-17 branch.
If v starts with 10 and v = 1000 * 10^k * t + 1, the position j of the
prefix must be at least 2*k+8. Also k is positive and t ends in 017.

We reuse the digit projections and polynomial identity of R1 and the
earlier split R1.H1.R1.H3.R1.H1.R1. The new step compares the leading
digit of 2142*w+1 to the last digits of t^2 as the two blocks overlap.
-/

namespace PrefixSpacing
open OMA.S_oeis_a136863
open OMA.R_oeis_a136863_R1
open OMA.R_oeis_a136863_R1_H1_R1_H3_R1_H1_R1

private lemma ending (k t : ℕ) (ht : UsesDigits t) (hm : t%100 = 17)
    (hu : UsesDigits (10^(2*k+6)*t^2 + (2142*(10^k*t)+1))) :
    1 ≤ k ∧ t^2 % 1000 = 289 := by
  have hk : 1 ≤ k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hz] at hu
    have hl := last_ok hu
    norm_num at hl
    omega
  have hp : 1 < 10^k := one_lt_pow₀ (by decide) (by omega)
  have hd := div_ok hu k
  have eq : 10^(2*k+6)*t^2 + (2142*(10^k*t)+1) =
      (1000*(10^(k+3)*t^2)+2142*t)*10^k+1 := by
    rw [show 2*k+6 = k+3+3+k by omega, pow_add, pow_add 10 (k+3)]
    ring
  rw [eq, div_mul_add _ _ _ (by omega) hp] at hd
  have a := last_ok (div_ok ht 2)
  have b := last_ok (div_ok hd 2)
  norm_num at a b
  have ht3 : t%1000 = 17 := by omega
  refine ⟨hk,?_⟩
  rw [sq,Nat.mul_mod,ht3]

private lemma overlap (j k t b : ℕ) (hh : t^2%1000 = 289)
    (lo : 20 * 10^j ≤ b) (hi : b < 24 * 10^j) (mid : 211 * 10^j ≤ 10*b)
    (hu : UsesDigits (10^(2*k+6)*t^2+b)) : 2*k+8 ≤ j := by
  let C := 10^(2*k+6)
  have hC : 0 < C := by unfold C; positivity
  have hX : 0 < 10^j := by positivity
  change UsesDigits (C*t^2+b) at hu
  by_cases early : j+2 ≤ 2*k+6
  · obtain ⟨z,hz⟩ := pow_dvd_pow 10 early
    have hc : C = z*10*10^(j+1) := by
      unfold C
      rw [hz,show j+2 = j+1+1 by omega,pow_succ 10 (j+1)]
      ring
    have eq : b/10^(j+1) = 2 := by
      rw [pow_succ]
      exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)))
        ((Nat.le_div_iff_mul_le (by omega)).2 (by omega))
    have h := last_ok (div_ok hu (j+1))
    rw [show C*t^2+b = b+(z*t^2*10)*10^(j+1) by rw [hc]; ring,
      Nat.add_mul_div_right _ _ (by positivity),eq] at h
    omega
  have h := div_ok hu (2*k+6)
  change UsesDigits ((C*t^2+b)/C) at h
  rw [show C*t^2+b = b+t^2*C by ring,Nat.add_mul_div_right _ _ hC] at h
  by_cases e : j+1 = 2*k+6
  · have eq : C = 10^j*10 := by unfold C; rw [← e,pow_succ]
    have q : b/C = 2 := by
      exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hC).2 (by omega)))
        ((Nat.le_div_iff_mul_le hC).2 (by omega))
    have bad := last_ok (div_ok h 1)
    norm_num at bad
    omega
  have bad := last_ok (div_ok h 2)
  norm_num at bad
  by_cases e' : j = 2*k+6
  · have eq : 10^j = C := by rw [e']
    have q₁ : 20 ≤ b/C := (Nat.le_div_iff_mul_le hC).2 (by omega)
    have q₂ : b/C < 24 := (Nat.div_lt_iff_lt_mul hC).2 (by omega)
    omega
  by_cases e'' : j = 2*k+6+1
  · have eq : 10^j = C*10 := by rw [e'',pow_succ]
    have q₁ : 211 ≤ b/C := (Nat.le_div_iff_mul_le hC).2 (by omega)
    have q₂ : b/C < 240 := (Nat.div_lt_iff_lt_mul hC).2 (by omega)
    omega
  omega

theorem spacing (v j k t : ℕ) (hm : v%1000=1) (hv : UsesDigits v)
    (htop : v / 10^j = 10) (hw : v/1000 = 10^k*t) (ht : t%100=17)
    (hz : UsesDigits (2*(7+100*v) + 10*(7+100*v)^2)) :
    1 ≤ k ∧ 2*k+8 ≤ j ∧ 10^(2*k+9) ≤ v := by
  let w := v/1000
  have splitv : v = 1000*w+1 := by unfold w; omega
  have dt : UsesDigits t := by
    have dw : UsesDigits (v/1000) := div_ok hv 3
    have h := div_ok dw k
    rw [hw,Nat.mul_div_cancel_left _ (by positivity)] at h
    exact h
  have hu := div_ok hz 5
  rw [splitv, z_formula, div_mul_add _ _ _ (by decide) (by decide)] at hu
  have u : UsesDigits (10^(2*k+6)*t^2 + (2142*w+1)) := by
    change w = 10^k*t at hw
    rw [hw,u_of_split] at hu
    rw [hw,show 10^(2*k+6)*t^2 + (2142*(10^k*t)+1) =
        10^(2*k+6)*t^2 + 2142*t*10^k + 1 by ring]
    exact hu
  have ut := u
  change w = 10^k*t at hw
  rw [hw] at ut
  obtain ⟨hk,hh⟩ := ending k t dt ht ut
  have hp : 0 < 10^j := by positivity
  have lo : 10*10^j ≤ v := (Nat.le_div_iff_mul_le hp).1 htop.ge
  have hi : v < 11*10^j := (Nat.div_lt_iff_lt_mul hp).1 (by omega)
  have hj := overlap j k t (2142*w+1) hh (by omega) (by omega) (by omega) u
  refine ⟨hk,hj,?_⟩
  rw [show 2*k+9 = (2*k+8)+1 by omega, pow_succ', Nat.mul_comm 10 (10^(2*k+8))]
  calc
    _ ≤ 10^j*10 := Nat.mul_le_mul_right 10 (Nat.pow_le_pow_right (by decide) hj)
    _ ≤ v := by omega

end PrefixSpacing

theorem OMA.solution : OMA.R_oeis_a136863_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro v j k t _ hi hm hv htop hw _ ht hz
  obtain ⟨hk,_,h⟩ := PrefixSpacing.spacing v j k t hm hv htop hw ht hz
  have hb := Nat.pow_le_pow_right (by decide : 0 < 10) (show 11 ≤ 2*k+9 by omega)
  omega
