import OMAReductions.R_oeis_a107926_R2

-- Credit: @manolosake
-- An endpoint equal to 2 is impossible. If the endpoint 3 works and
-- there is no closer pair then its center is automatically minimal.

open OMA.S_oeis_a107926

theorem OMA.solution : OMA.R_oeis_a107926_R2.H1 := by
  intro i hi hmod
  let S := {c : ℕ | i ≤ c ∧ (c - i).Prime ∧ (c + i).Prime ∧
    ∀ m < i, ¬ ((c - m).Prime ∧ (c + m).Prime)}
  have lower : ∀ c ∈ S, i + 3 ≤ c := by
    rintro c ⟨hc, hq, hp, _⟩
    have hq2 := hq.two_le
    by_contra h
    have dvd : 2 ∣ c + i := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp dvd
    omega
  change 3 ∣ sInf S ↔ _
  constructor
  · intro hd hp
    by_contra hnone
    have hmem : i + 3 ∈ S := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · simpa using Nat.prime_three
      · rwa [show i + 3 + i = 2 * i + 3 by omega]
      · rintro m hm ⟨hx, hy⟩
        exact hnone ⟨_, _, hx, hy, by omega, by omega, by omega⟩
    have heq := le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ lower)
    omega
  · intro hrep
    by_cases hne : S.Nonempty
    · obtain ⟨hc, hq, hp, hnear⟩ := Nat.sInf_mem hne
      have hlarge := lower (sInf S) (Nat.sInf_mem hne)
      have hright : ¬ 3 ∣ sInf S + i := by
        intro hd
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
        omega
      by_contra hbad
      have hd : 3 ∣ sInf S - i := by
        have ri : i % 3 = 1 ∨ i % 3 = 2 := by omega
        have rc : sInf S % 3 = 1 ∨ sInf S % 3 = 2 := by omega
        rcases ri with h | h <;> rcases rc with h' | h' <;> omega
      have hleft := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      have hr : (2 * i + 3).Prime := by
        rwa [show 2 * i + 3 = sInf S + i by omega]
      obtain ⟨x, y, hx, hy, hx3, hxy, hsum⟩ := hrep hr
      apply hnear (sInf S - x) (by omega)
      rwa [show sInf S - (sInf S - x) = x by omega,
        show sInf S + (sInf S - x) = y by omega, and_iff_right hx]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp
