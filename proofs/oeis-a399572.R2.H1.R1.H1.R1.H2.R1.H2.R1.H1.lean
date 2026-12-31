import OMAReductions.R_oeis_a399572_R2_H1_R1_H1_R1_H2_R1_H2_R1

-- Proof oeis-a399572.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @PythonProgrammer77
-- Uses OMA.R_oeis_a399572_R2.norm_one_orbit (by @icypeppers) to reduce positive
-- solutions with 600 < a ≤ 1200 to Padovan triples at indices j ∈ {29, 30, 31},
-- none of which yields a triangular value of a^2 + 2*b*c.

namespace OMA.P_oeis_a399572_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1

open OMA.S_oeis_a399572 OMA.R_oeis_a399572_R2

private lemma padovan_pos_from5 : ∀ n : ℕ, 5 ≤ n → 0 < padovan n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 | 1 | 2 | 3 | 4 => omega
    | 5 => decide
    | 6 => decide
    | 7 => decide
    | m + 8 =>
      change 0 < padovan (m + 6) + padovan (m + 5)
      have h1 := ih (m + 5) (by omega) (by omega)
      omega

private lemma padovan_mono_from10 : ∀ n : ℕ, 10 ≤ n → padovan n < padovan (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => omega
    | 10 => decide
    | 11 => decide
    | m + 12 =>
      change padovan (m + 10) + padovan (m + 9) < padovan (m + 11) + padovan (m + 10)
      have h1 : padovan (m + 11) = padovan (m + 9) + padovan (m + 8) := rfl
      have hp : 0 < padovan (m + 8) := padovan_pos_from5 (m + 8) (by omega)
      omega

private lemma padovan_range_600_1200 {j : ℕ} (hlo : 600 < padovan j) (hhi : padovan j ≤ 1200) :
    j = 29 ∨ j = 30 ∨ j = 31 := by
  have hsmall : ∀ t : Fin 29, padovan t.val ≤ 600 := by decide +kernel
  have hge29 : 29 ≤ j := by
    by_contra! hlt
    exact (not_lt.mpr (hsmall ⟨j, hlt⟩)) hlo
  have hlt32 : j < 32 := by
    by_contra! hge
    have h32 : 1200 < padovan 32 := by decide +kernel
    have hmono : ∀ m, 32 ≤ m → padovan 32 ≤ padovan m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => exact ih.trans (padovan_mono_from10 k (by omega)).le
    have := hmono j hge
    omega
  omega

end OMA.P_oeis_a399572_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1

open OMA.S_oeis_a399572 OMA.R_oeis_a399572_R2 OMA.P_oeis_a399572_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a399572_R2_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro a b c k hlo hhi _ _ _ _ _ _ hEq htri
  obtain ⟨j, rfl, rfl, rfl⟩ := norm_one_orbit a b c hEq
  rcases padovan_range_600_1200 hlo hhi with rfl | rfl | rfl
  · have hv : padovan 29 ^ 2 + 2 * padovan 31 * padovan 30 = 2143648 := by decide +kernel
    rw [hv] at htri
    by_cases hk : k ≤ 2070 <;> nlinarith
  · have hv : padovan 30 ^ 2 + 2 * padovan 32 * padovan 31 = 3761840 := by decide +kernel
    rw [hv] at htri
    by_cases hk : k ≤ 2742 <;> nlinarith
  · have hv : padovan 31 ^ 2 + 2 * padovan 33 * padovan 32 = 6601569 := by decide +kernel
    rw [hv] at htri
    by_cases hk : k ≤ 3633 <;> nlinarith
