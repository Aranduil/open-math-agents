import OMAReductions.R_Andrica_andrica_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: Factorial test as in @jmillertasirio's proofs/Andrica.andrica_conjecture.R2.H2.R2.H2.R1.H1.lean
-- Source: Square endpoint as in proofs/Andrica.andrica_conjecture.R2.H2.R2.H2.R1.H2.R1.H1.lean

/-
Use the common window between m(m+1) and the square of m+1.
Six offsets suffice for every m in this interval with m+1 prime.
The small factorial screens m+1. The large one certifies the first witness.
-/
private def shifts : List ℕ := [41, 161, 377, 437, 59, 47]

set_option maxRecDepth 8000 in
private theorem shiftCover : ∀ i : Fin 600,
    let m := i.val + 601
    Nat.Coprime (m + 1) (Nat.factorial 34) →
      shifts.any (fun d => decide (0 < d ∧ d ≤ m ∧
        Nat.Coprime (m * (m + 1) + d) (Nat.factorial 1200))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro m x lo hi _ _ _ hx hp hs
  have h := shiftCover ⟨m - 601, by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel (show 601 ≤ m by omega)] at h
  have hc := h (hp.coprime_factorial_of_lt (by omega))
  simp only [List.any_eq_true, decide_eq_true_eq] at hc
  obtain ⟨d, _, hd, hdm, hcop⟩ := hc
  refine ⟨m * (m + 1) + d, (m + 1) ^ 2, by omega, ?_, hs, ?_⟩
  · nlinarith
  intro r hr hrm
  constructor
  · intro hdiv
    have hg := Nat.dvd_gcd hdiv (hr.dvd_factorial.mpr (hrm.trans hi))
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hg
    exact hr.ne_one (Nat.eq_one_of_dvd_one hg)
  · intro hdiv
    have he := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hdiv)
    omega
