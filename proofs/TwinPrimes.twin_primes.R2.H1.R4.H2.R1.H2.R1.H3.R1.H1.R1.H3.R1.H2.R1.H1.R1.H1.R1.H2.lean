import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Restrict one smooth band using the support of its autocorrelation. -/
open Filter Finset Real
open scoped BigOperators Classical ComplexConjugate Topology ContDiff

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro P Q S T A M i I K W U b hA
  have hW : 0 < W := by unfold W; positivity
  have hU (h : ℤ) : h ∈ U ↔ (h.natAbs:ℝ)/W ∈ Set.Icc (4/5:ℝ) (5/4) := by
    unfold U
    rw [mem_filter]
    refine and_iff_right_of_imp fun hh => ?_
    have hcap : h.natAbs ≤ ⌊5/4*W⌋₊ := Nat.le_floor ((div_le_iff₀ hW).mp hh.2)
    rw [mem_Icc]
    omega
  have hUzero (h : ℤ) (hh : h ∉ U) : b h = 0 := by
    have hout := mt (hU h).mpr hh
    rw [Set.mem_Icc,not_and_or] at hout
    let z : ℝ := (h.natAbs:ℝ)/W
    change ¬ (4/5:ℝ) ≤ z ∨ ¬ z ≤ 5/4 at hout
    change ((smoothTransition (5*z-4)-smoothTransition (5*(z/(5/4))-4):ℝ):ℂ)=0
    rcases hout with hl | hu
    · have hz : z < 4/5 := lt_of_not_ge hl
      rw [smoothTransition.zero_of_nonpos (by linarith only [hz] : 5*z-4 ≤ 0),
        smoothTransition.zero_of_nonpos (by linarith only [hz] : 5*(z/(5/4))-4 ≤ 0),sub_self,Complex.ofReal_zero]
    · have hz : 5/4 < z := lt_of_not_ge hu
      rw [smoothTransition.one_of_one_le (by linarith only [hz] : 1 ≤ 5*z-4),
        smoothTransition.one_of_one_le (by linarith only [hz] : 1 ≤ 5*(z/(5/4))-4),sub_self,Complex.ofReal_zero]
  have hUne (h : ℤ) (hh : h ∈ U) : h ≠ 0 := by
    have hz := ((hU h).mp hh).1
    rintro rfl
    norm_num at hz
  refine sum_congr rfl fun f hf => sum_congr rfl fun p hp => ?_
  have hK : K ∩ U ⊆ K := inter_subset_left
  have hUb : K ∩ U ⊆ U := inter_subset_right
  refine (sum_subset hK (fun h hh hn => ?_)).symm.trans (sum_subset hUb (fun h hh hn => ?_))
  · have hnot : h ∉ U := fun hm => hn (mem_inter.mpr ⟨hh,hm⟩)
    rw [hUzero h hnot,mul_zero]
  · have hnot : h ∉ I := fun hm => hn (mem_inter.mpr ⟨mem_erase.mpr ⟨hUne h hh,hm⟩,hh⟩)
    rw [hA f hf p hp h hnot,zero_mul]
