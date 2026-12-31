import OMAReductions.R_Erdos386_erdos_386_variants_forall_R1
import Mathlib
open Nat Finset

theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_forall_R1.H1 := fun h k hk => Filter.frequently_atTop.2 fun N => by
  obtain ⟨n, hn, hsq, a, b, hab⟩ := h k hk N
  have hi := infinite_setOfPred_prime
  refine ⟨n, by omega, by omega, count Nat.Prime a, count Nat.Prime (b + 1), ?_⟩
  rw [← prod_primeFactors_of_squarefree hsq, ← prod_image (f := fun r => r) fun i _ j _ e => nth_injective hi e]
  congr 1
  ext r
  simp only [mem_image, mem_Ico, mem_primeFactors, count_le_iff_le_nth hi, lt_nth_iff_count_lt hi]
  constructor
  · rintro ⟨hp, hd, -⟩
    have := (hab r hp).1 hd
    exact ⟨_, by rw [nth_count hp]; omega, nth_count hp⟩
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    have := nth_mem_of_infinite hi i
    exact ⟨this, (hab _ this).2 ⟨h1, by omega⟩, hsq.ne_zero⟩
