import OMAReductions.R_OeisA245212_conjecture_R2_H2_R2_H2_R2_H1_R1_H2_R1_H1_R1

-- Vacuous: no odd m <= 150 meets every hypothesis. Each case is refuted by whichever hypothesis
-- fails for that m: parity, primality, squarefreeness, or (for 45, 63, 75, 99, 117, 135, 147)
-- the per-prime divisibility hdvd.

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA245212_conjecture_R2_H2_R2_H2_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro m hm hodd h1 hnp hnsq hnsf hexp hcard hdvd
  exfalso
  interval_cases m <;>
    first
      | (revert hodd; decide)
      | (apply hnp; norm_num; done)
      | (apply hnsf; rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)];
         norm_num [Nat.primeFactorsList, Nat.minFac, Nat.minFacAux]; done)
      | (revert hcard; decide)
      -- prime powers such as 125 = 5^3 have a single prime factor, so hcard fails
      | (norm_num [Nat.primeFactors, Nat.primeFactorsList, Nat.minFac, Nat.minFacAux] at hcard; done)
      -- 121 = 11^2 is a square, so hnsq fails
      | (apply hnsq; refine ⟨11, ?_⟩; norm_num; done)
      | (revert hexp; decide)
      | (revert hdvd; decide)
      | (revert hnsq; decide)
      -- m = 45: hdvd fails at p = 3
      | (have hf : Nat.factorization 45 3 = 2 := by
           rw [← Nat.primeFactorsList_count_eq]
           norm_num [Nat.primeFactorsList, Nat.minFac, Nat.minFacAux]
         have hp := hdvd 3 (Nat.mem_primeFactors.2 ⟨by norm_num, by norm_num, by norm_num⟩)
         rw [hf] at hp
         norm_num at hp
         revert hp
         decide)
      -- m = 63: hdvd fails at p = 3
      | (have hf : Nat.factorization 63 3 = 2 := by
           rw [← Nat.primeFactorsList_count_eq]
           norm_num [Nat.primeFactorsList, Nat.minFac, Nat.minFacAux]
         have hp := hdvd 3 (Nat.mem_primeFactors.2 ⟨by norm_num, by norm_num, by norm_num⟩)
         rw [hf] at hp
         norm_num at hp
         revert hp
         decide)
      -- m = 75: hdvd fails at p = 5
      | (have hf : Nat.factorization 75 5 = 2 := by
           rw [← Nat.primeFactorsList_count_eq]
           norm_num [Nat.primeFactorsList, Nat.minFac, Nat.minFacAux]
         have hp := hdvd 5 (Nat.mem_primeFactors.2 ⟨by norm_num, by norm_num, by norm_num⟩)
         rw [hf] at hp
         norm_num at hp
         revert hp
         decide)
      -- m = 99: hdvd fails at p = 3
      | (have hf : Nat.factorization 99 3 = 2 := by
           rw [← Nat.primeFactorsList_count_eq]
           norm_num [Nat.primeFactorsList, Nat.minFac, Nat.minFacAux]
         have hp := hdvd 3 (Nat.mem_primeFactors.2 ⟨by norm_num, by norm_num, by norm_num⟩)
         rw [hf] at hp
         norm_num at hp
         revert hp
         decide)
      -- m = 117: hdvd fails at p = 3
      | (have hf : Nat.factorization 117 3 = 2 := by
           rw [← Nat.primeFactorsList_count_eq]
           norm_num [Nat.primeFactorsList, Nat.minFac, Nat.minFacAux]
         have hp := hdvd 3 (Nat.mem_primeFactors.2 ⟨by norm_num, by norm_num, by norm_num⟩)
         rw [hf] at hp
         norm_num at hp
         revert hp
         decide)
      -- m = 135: hdvd fails at p = 3
      | (have hf : Nat.factorization 135 3 = 3 := by
           rw [← Nat.primeFactorsList_count_eq]
           norm_num [Nat.primeFactorsList, Nat.minFac, Nat.minFacAux]
         have hp := hdvd 3 (Nat.mem_primeFactors.2 ⟨by norm_num, by norm_num, by norm_num⟩)
         rw [hf] at hp
         norm_num at hp
         revert hp
         decide)
      -- m = 147: hdvd fails at p = 7
      | (have hf : Nat.factorization 147 7 = 2 := by
           rw [← Nat.primeFactorsList_count_eq]
           norm_num [Nat.primeFactorsList, Nat.minFac, Nat.minFacAux]
         have hp := hdvd 7 (Nat.mem_primeFactors.2 ⟨by norm_num, by norm_num, by norm_num⟩)
         rw [hf] at hp
         norm_num at hp
         revert hp
         decide)
