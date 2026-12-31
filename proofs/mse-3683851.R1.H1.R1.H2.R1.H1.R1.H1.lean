import OMAReductions.R_mse_3683851_R1_H1_R1_H2_R1_H1_R1

private def isPrimeB (p : ℕ) : Bool := 2 ≤ p && Nat.minFac p == p

private lemma isPrimeB_iff (p : ℕ) : isPrimeB p = true ↔ p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hp, hm⟩
    have h1 : p ≠ 1 := by omega
    rw [← hm]
    exact Nat.minFac_prime h1
  · intro hp
    exact ⟨hp.two_le, Nat.Prime.minFac_eq hp⟩

private def nextPrimeAux : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x => if isPrimeB x then x else nextPrimeAux fuel (x + 1)

private def checkN (n : ℕ) : Bool :=
  let p := nextPrimeAux 20 n
  isPrimeB p && n ≤ p && (p - n) * (p - n) < n

private lemma checkAll_ok : (List.range 301).all (fun n => !(126 < n) || checkN n) = true := by
  decide +kernel

private lemma solve_le_300 {n k : ℕ} (hlo : 126 < n) (hhi : n ≤ 300) (hk : n ≤ k ^ 2) :
    ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p < n + k := by
  have hmem : n ∈ List.range 301 := List.mem_range.mpr (by omega)
  have hok := List.all_eq_true.mp checkAll_ok n hmem
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hok
  rcases hok with hbad | hchk
  · omega
  · simp only [checkN, Bool.and_eq_true, decide_eq_true_eq, isPrimeB_iff] at hchk
    rcases hchk with ⟨⟨hpr, hle⟩, hsq⟩
    refine ⟨nextPrimeAux 20 n, hpr, hle, ?_⟩
    have hlt : nextPrimeAux 20 n - n < k := by nlinarith
    omega

theorem OMA.solution : OMA.R_mse_3683851_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n k hhi hlo hk
  exact solve_le_300 hlo (by omega) hk
