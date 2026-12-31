import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Bound the logarithmic cost of all relevant primes by counting
their multiples. The product of distinct primes dividing a number
divides the number itself. -/

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro X s hx hs
  have point (a : ℕ) (ha : a ∈ range X) :
      ∑ p ∈ s.filter (fun p => p ∣ a+1), Real.log (p : ℝ) ≤ Real.log (X : ℝ) := by
    have le : a+1 ≤ X := mem_range.mp ha
    let u := s.filter (fun p => p ∣ a+1)
    have sub : u ⊆ (a+1).primeFactors := by
      intro p hp
      obtain ⟨hm,h⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hs p hm,h,by omega⟩
    have dvd : (∏ p ∈ u, p) ∣ a+1 :=
      (prod_dvd_prod_of_subset _ _ id sub).trans (a+1).prod_primeFactors_dvd
    have pos : ∀ p ∈ u, 0 < (p : ℝ) := fun p hp => by
      exact_mod_cast (hs p (mem_filter.mp hp).1).pos
    change (∑ p ∈ u, Real.log (p : ℝ)) ≤ _
    rw [← Real.log_prod (f := fun p : ℕ => (p : ℝ)) (fun p hp => (pos p hp).ne')]
    apply Real.log_le_log (prod_pos pos)
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.le_of_dvd (by omega) dvd).trans le
  calc
    _ = ∑ a ∈ range X, ∑ p ∈ s.filter (fun p => p ∣ a+1), Real.log (p : ℝ) := by
      simp_rw [← Nat.card_multiples X,card_filter,sum_filter]
      push_cast
      simp_rw [sum_mul,ite_mul,one_mul,zero_mul]
      rw [sum_comm]
    _ ≤ ∑ _a ∈ range X, Real.log (X : ℝ) := sum_le_sum point
    _ = _ := by simp

