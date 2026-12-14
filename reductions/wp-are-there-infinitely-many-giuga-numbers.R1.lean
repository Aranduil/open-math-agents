import OMAStatements.S_wp_are_there_infinitely_many_giuga_numbers

/-!
# Division-Free (`p ^ 2 ∣ n - p`) Squarefree Reduction, `n = 30` Discharge, and Dyadic Unboundedness for `wp-are-there-infinitely-many-giuga-numbers`

Unconditionally proves:
1. **Division-free equivalence**: for any composite `n > 1` and prime `p ∣ n`, `p ^ 2 ∣ n - p`
   implies `p ∣ n / p - 1`, eliminating truncated natural-number division `n / p`.
2. **Base witness `n = 30`**: `IsGiuga 30` holds unconditionally, discharging all `N < 30`.
3. Eliminates `Set.Infinite` via `Set.infinite_of_forall_exists_gt` and splits remaining thresholds
   into:
   - `H1`: existence of a squarefree division-free Giuga number strictly above `30`;
   - `H2`: dyadic unboundedness `2 ^ r < n` (`31 ≤ r`) of squarefree division-free Giuga numbers.
-/

namespace OMA.R_wp_are_there_infinitely_many_giuga_numbers_R1

open OMA.S_wp_are_there_infinitely_many_giuga_numbers

private lemma isGiuga_of_sq_dvd {n : ℕ} (h1 : 1 < n) (hnp : ¬ n.Prime)
    (hsq : ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n - p) : IsGiuga n := by
  refine ⟨⟨h1, hnp⟩, fun p hp hdvd => ?_⟩
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' hdvd
  have hsub : n - p = p * (n / p - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, hmul]
  have hd : p * p ∣ p * (n / p - 1) := by
    simpa [pow_two, hsub] using hsq p hp hdvd
  exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hd

private lemma isGiuga_thirty : IsGiuga 30 := by
  refine ⟨⟨by decide, by decide⟩, fun p hp hdvd => ?_⟩
  have hle : p ≤ 30 := Nat.le_of_dvd (by decide) hdvd
  have hdec : ∀ q ∈ Finset.range 31, q.Prime → q ∣ 30 → q ∣ 30 / q - 1 := by decide
  exact hdec p (Finset.mem_range.mpr (by omega)) hp hdvd

/-- Existence of a squarefree division-free Giuga number strictly exceeding `30`. -/
def H1 : Prop :=
  ∃ n : ℕ, 30 < n ∧ ¬ n.Prime ∧ Squarefree n ∧
    ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n - p

/-- Dyadic unboundedness (`2 ^ r < n`, `31 ≤ r`) of squarefree division-free Giuga numbers. -/
def H2 : Prop :=
  ∀ r : ℕ, 31 ≤ r → ∃ n : ℕ, 2 ^ r < n ∧ ¬ n.Prime ∧ Squarefree n ∧
    ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n - p

theorem main : H1 → H2 → type_of% @OMA.S_wp_are_there_infinitely_many_giuga_numbers.main := by
  intro h30 hdyad
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  by_cases hlt30 : N < 30
  · exact ⟨30, isGiuga_thirty, hlt30⟩
  · by_cases heq30 : N = 30
    · subst heq30
      obtain ⟨n, hn30, hnp, _, hsq⟩ := h30
      exact ⟨n, isGiuga_of_sq_dvd (by omega) hnp hsq, hn30⟩
    · obtain ⟨n, hpow, hnp, _, hsq⟩ := hdyad N (by omega)
      have hNlt : N < 2 ^ N := Nat.lt_two_pow_self
      exact ⟨n, isGiuga_of_sq_dvd (by omega) hnp hsq, lt_trans hNlt hpow⟩

end OMA.R_wp_are_there_infinitely_many_giuga_numbers_R1
