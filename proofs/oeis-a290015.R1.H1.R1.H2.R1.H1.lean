import OMAReductions.R_oeis_a290015_R1_H1_R1_H2_R1

-- Step oeis-a290015.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a290015.R1.H1.R1.H2.R1
-- Credit: @benfavre

theorem OMA.solution : OMA.R_oeis_a290015_R1_H1_R1_H2_R1.H1 := by
  intro p b c l h300 h600 hp _ hc hl hl5 _ hpc
  exfalso
  have h1 : c ^ 4 ≤ p := by
    rw [hpc]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le (c ^ i)) (Finset.mem_range.mpr (by omega))
  have hc4 : c ≤ 4 := by
    by_contra h
    have h5 : 5 ≤ c := by omega
    have hpow : 5 ^ 4 ≤ c ^ 4 := Nat.pow_le_pow_left h5 4
    omega
  have hl9 : l ≤ 9 := by
    by_contra h
    have h10 : 10 ≤ l := by omega
    have hsub : ({8, 9} : Finset ℕ) ⊆ Finset.range l := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact Finset.mem_range.mpr (by omega)
    have hsum : c ^ 8 + c ^ 9 ≤ p := by
      rw [hpc]
      have hs := Finset.sum_le_sum_of_subset (f := fun i => c ^ i) hsub
      rw [Finset.sum_pair (by decide : (8 : ℕ) ≠ 9)] at hs
      exact hs
    have hpow8 : 2 ^ 8 ≤ c ^ 8 := Nat.pow_le_pow_left hc 8
    have hpow9 : 2 ^ 9 ≤ c ^ 9 := Nat.pow_le_pow_left hc 9
    omega
  have hl_cases : l = 5 ∨ l = 7 := by
    interval_cases l
    · exact Or.inl rfl
    · exact absurd hl (by decide)
    · exact Or.inr rfl
    · exact absurd hl (by decide)
    · exact absurd hl (by decide)
  rcases hl_cases with rfl | rfl <;> interval_cases c <;>
    (simp [Finset.sum_range_succ] at hpc; subst hpc)
  · omega
  · omega
  · exact absurd (hp.eq_one_or_self_of_dvd 11 ⟨31, by norm_num⟩) (by omega)
  · omega
  · omega
  · omega
