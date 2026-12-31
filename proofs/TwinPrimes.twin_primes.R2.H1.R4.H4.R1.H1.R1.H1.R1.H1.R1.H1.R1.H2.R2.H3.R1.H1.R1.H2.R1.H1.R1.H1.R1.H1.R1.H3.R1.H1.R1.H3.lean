import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib
open Finset
open scoped BigOperators
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  classical
  intro U V G E B hG hB
  have swap (S T:Finset ℕ) (f:ℕ→ℕ→ℂ) :
      (∑ s∈S,∑ t∈T,f s t)=∑ t∈T,∑ s∈S,f s t := sum_comm
  let K (q i j g:ℕ) : ℂ := if i.gcd j=g then E q i j g else 0
  have pick (q i j:ℕ) (hi:i∈U) (hj:j∈U) : E q i j (i.gcd j)=∑ g∈G,K q i j g := by
    rw [sum_eq_single_of_mem (i.gcd j) (hG i hi j hj) (fun u _ hn => if_neg hn.symm)] <;> simp [K]
  have eqn : (∑ q∈V,∑ i∈U,∑ j∈U,E q i j (i.gcd j)) =
      ∑ g∈G,∑ q∈V,∑ i∈U,∑ j∈U,K q i j g := calc
    _ = ∑ q∈V,∑ i∈U,∑ j∈U,∑ g∈G,K q i j g := by
      exact sum_congr rfl fun q _=>sum_congr rfl fun i hi=>sum_congr rfl fun j hj=>pick q i j hi hj
    _ = ∑ q∈V,∑ i∈U,∑ g∈G,∑ j∈U,K q i j g :=
      sum_congr rfl fun q _=>sum_congr rfl fun i _=>swap U G _
    _ = ∑ q∈V,∑ g∈G,∑ i∈U,∑ j∈U,K q i j g :=
      sum_congr rfl fun q _=>swap U G _
    _ = _ := swap V G _
  rw [eqn]
  exact (norm_sum_le G _).trans (sum_le_sum fun g hg=>hB g hg)
