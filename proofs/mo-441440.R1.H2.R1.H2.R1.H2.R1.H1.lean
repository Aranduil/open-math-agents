import OMAReductions.R_mo_441440_R1_H2_R1_H2_R1_H2_R1

-- Step mo-441440.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-441440.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ M : ℕ, 600 < M → M ≤ 1200 → ∃ X : ℕ, M ≤ X ∧     3 * {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime ∧ p % 4 = 1}.ncard ≤       2 * {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime}.ncard

private def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 35).all fun d => decide (2 ≤ d → d < n → ¬d ∣ n)

private theorem trialPrime_iff (n : ℕ) (hn : n ≤ 1202) :
    trialPrime n = true ↔ n.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨h, test⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨h, ?_⟩
    intro d hd hds
    have hs : Nat.sqrt n < 35 := Nat.sqrt_lt.mpr (by omega)
    exact test d (lt_of_le_of_lt hds hs) hd (lt_of_le_of_lt hds (Nat.sqrt_lt_self h))
  · intro hp
    obtain ⟨h, test⟩ := Nat.prime_def_lt'.mp hp
    exact ⟨h, fun d _ => test d⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_441440_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro M _ hM
  refine ⟨1200, hM, ?_⟩
  have count (P : ℕ → Prop) [DecidablePred P] :
      {p : ℕ | p ≤ 1200 ∧ p.Prime ∧ (p + 2).Prime ∧ P p}.ncard =
      ((Finset.range 1201).filter fun p =>
        P p ∧ trialPrime p = true ∧ trialPrime (p + 2) = true).card := by
    rw [← Set.ncard_coe_finset]
    apply congrArg Set.ncard
    ext p
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    rw [show p < 1201 ↔ p ≤ 1200 from Nat.lt_succ_iff]
    by_cases h : p ≤ 1200
    · rw [trialPrime_iff p (by omega), trialPrime_iff (p + 2) (by omega)]
      exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,d,b,c⟩, fun ⟨a,d,b,c⟩ => ⟨a,b,c,d⟩⟩
    · simp [h]
  have total := count (fun _ => True)
  simp only [and_true] at total
  rw [count (fun p => p % 4 = 1), total]
  decide +kernel
