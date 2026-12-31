import OMAReductions.R_mo_441440_R1_H2_R1

-- Step mo-441440.R1.H2.R1.H1: X = 300 works for every M <= 300: 10 of the 19 twin-prime pairs up to 300 have p % 4 = 1, and 30 <= 38.

theorem OMA.solution : OMA.R_mo_441440_R1_H2_R1.H1 := by
  intro M hM
  refine ⟨300, hM, ?_⟩
  have e1 : {p : ℕ | p ≤ 300 ∧ p.Prime ∧ (p + 2).Prime ∧ p % 4 = 1} =
      ↑((Finset.range 301).filter (fun p => p.Prime ∧ (p + 2).Prime ∧ p % 4 = 1)) := by
    ext p
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
  have e2 : {p : ℕ | p ≤ 300 ∧ p.Prime ∧ (p + 2).Prime} =
      ↑((Finset.range 301).filter (fun p => p.Prime ∧ (p + 2).Prime)) := by
    ext p
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
  rw [e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset]
  decide +kernel
