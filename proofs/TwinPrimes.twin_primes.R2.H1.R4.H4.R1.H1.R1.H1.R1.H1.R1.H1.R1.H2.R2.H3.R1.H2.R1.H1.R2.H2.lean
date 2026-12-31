import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2
import Mathlib
open Finset Filter Real
open scoped Classical BigOperators Topology ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2.H2 := by
  classical
  intro w hw
  let u:ArithmeticFunction ℝ:=⟨fun d=>if d.Coprime 2 then w d else 0,by simp⟩
  refine ⟨u,?_,?_,?_⟩
  · intro d
    change |if d.Coprime 2 then w d else 0|≤1
    split
    · exact hw d
    · norm_num
  · intro d hd
    by_contra hn
    exact hd (by change (if d.Coprime 2 then w d else 0)=0;simp [hn])
  · intro x k D Q hx hxl hxu hm
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨he,hs⟩:=hm q hq
    have hpow:(q:ℝ)^5≤(k:ℝ)^2 := hs.trans (pow_le_pow_left₀ hx hxl.le 2)
    have hint:q^5≤k^2 := by exact_mod_cast hpow
    have htop:k<q^3 := by exact_mod_cast (hxu.trans_lt he)
    rw [if_pos ⟨hint,htop⟩,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : Odd d <;> simp [u, Nat.coprime_two_right, h, one_div]
