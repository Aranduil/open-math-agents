import OMAReductions.R_oeis_a107926_R2

-- Credit: @manolosake
-- For a gap of 6n the two outer primes agree modulo 6. Every inner
-- prime pair also lies in that residue class, by parity and reduction
-- modulo 3. This leaves only the shifts 6, 12, ..., 6 * (n / 2).

open OMA.S_oeis_a107926

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a107926_R2.H2 := by
  intro n hn
  let S := {c : ℕ | 3 * n ≤ c ∧ (c - 3 * n).Prime ∧ (c + 3 * n).Prime ∧
    ∀ m < 3 * n, ¬ ((c - m).Prime ∧ (c + m).Prime)}
  have avoids : ∀ p : ℕ, p.Prime → 3 < p → ¬ 2 ∣ p ∧ ¬ 3 ∣ p := by
    intro p hp h
    constructor
    · intro hd
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
      omega
    · intro hd
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
      omega
  change ¬ 3 ∣ sInf S ↔ _
  constructor
  · intro h
    have hne : S.Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty.mp he] at h
      simp at h
    obtain ⟨hc, hq, hp, hnear⟩ := Nat.sInf_mem hne
    refine ⟨sInf S - 3 * n, hq, ?_, ?_⟩
    · rwa [show sInf S - 3 * n + 6 * n = sInf S + 3 * n by omega]
    · rintro j hj hjn ⟨hx, hy⟩
      apply hnear (3 * n - 6 * j) (by omega)
      rw [show sInf S - (3 * n - 6 * j) = sInf S - 3 * n + 6 * j by omega,
        show sInf S + (3 * n - 6 * j) = sInf S - 3 * n + 6 * (n - j) by omega]
      exact ⟨hx, hy⟩
  · rintro ⟨q, hq, hp, hsieve⟩
    obtain ⟨hp2, hp3⟩ := avoids _ hp (by omega)
    have hq2 := hq.two_le
    have hq3 : 3 < q := by omega
    have hmem : q + 3 * n ∈ S := by
      refine ⟨by omega, by simpa using hq, ?_, ?_⟩
      · rwa [show q + 3 * n + 3 * n = q + 6 * n by omega]
      · rintro m hm ⟨hx, hy⟩
        obtain ⟨hx2, hx3⟩ := avoids _ hx (by omega)
        have hy3 := (avoids _ hy (by omega)).2
        have hd2 : 2 ∣ 3 * n - m := by omega
        have hd3 : 3 ∣ 3 * n - m := by
          have rq : q % 3 = 1 ∨ q % 3 = 2 := by omega
          have rm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
          rcases rq with r | r <;> rcases rm with t | t | t <;> omega
        have hd : 6 ∣ 3 * n - m :=
          (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd hd2 hd3
        obtain ⟨j, hj⟩ := hd
        apply hsieve j (by omega) (by omega)
        rw [show q + 6 * j = q + 3 * n - m by omega,
          show q + 6 * (n - j) = q + 3 * n + m by omega]
        exact ⟨hx, hy⟩
    obtain ⟨hc, _, hr, _⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_, hmem⟩)
    have := (avoids _ hr (by omega)).2
    omega
