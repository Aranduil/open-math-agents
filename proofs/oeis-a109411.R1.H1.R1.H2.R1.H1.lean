import OMAReductions.R_oeis_a109411_R1_H1_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
A dozen prime shifts suffice for every even start from 304 to 604.
Below 36², a composite number has a prime divisor dividing 35!.
-/

namespace ShiftCover

private def shifts : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 37, 61]

private def check (n : ℕ) : Bool :=
  (1 < n) && (n < 36 * 36) && (n.gcd (Nat.factorial 35) == 1)

private theorem sound {n : ℕ} (h : check n = true) : n.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨lo, hi⟩, hg⟩ := h
  by_contra hn
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hl := Nat.minFac_le_div (show 0 < n by omega) hn
  have hb : n.minFac ≤ 35 := by
    by_contra hc
    have h36 : 36 ≤ n.minFac := by omega
    have hm := Nat.mul_le_mul h36 (h36.trans hl)
    rw [Nat.mul_div_cancel' (Nat.minFac_dvd n)] at hm
    exact (not_lt_of_ge hm) hi
  have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hp.pos hb)
  rw [hg] at hd
  exact hp.not_dvd_one hd

private theorem cover : ∀ i : Fin 151,
    shifts.any (fun p => check (2 * (304 + 2 * i.val) + 2 * p - 1)) = true := by
  decide +kernel

theorem pair (s : ℕ) (lo : 302 < s) (hi : s ≤ 604) (he : Even s) :
    ∃ p : ℕ, p.Prime ∧ (2 * s + 2 * p - 1).Prime := by
  obtain ⟨k, hk⟩ := he
  let i : Fin 151 := ⟨k - 152, by omega⟩
  have hs : s = 304 + 2 * i.val := by dsimp [i]; omega
  have primes : ∀ p ∈ shifts, Nat.Prime p := by decide
  obtain ⟨p, hp, hq⟩ := List.any_eq_true.mp (cover i)
  rw [hs]
  exact ⟨p, primes p hp, sound hq⟩

end ShiftCover

theorem OMA.solution : OMA.R_oeis_a109411_R1_H1_R1_H2_R1.H1 := by
  intro s lo hi he _ _ _ _
  exact ShiftCover.pair s lo hi he
