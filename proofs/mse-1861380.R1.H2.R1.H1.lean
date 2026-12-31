import OMAReductions.R_mse_1861380_R1_H2_R1
import Mathlib

/-! The range `4 ≤ n ≤ 26` (n % 2 = 0): a witness table gives `q` with `q` and `q + 2^n` prime.
Primality of `x ≤ 8200^2` is certified by `gcd(x, (min (x-1) 8200)!) = 1`. -/

namespace OMA.P_mse_1861380_R1_H2_R1_H1

private theorem smallPrimeB {p k : ℕ} (hb : p ≤ k^2) :
    (2 ≤ p ∧ p.gcd (Nat.factorial (min (p-1) k)) = 1) → p.Prime := by
  rintro ⟨hp, hg⟩
  by_contra he
  have hlt := (Nat.not_prime_iff_minFac_lt hp).mp he
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) he
  have hle : p.minFac ≤ k := by nlinarith [Nat.zero_le k]
  have hq := Nat.minFac_prime (by omega : p ≠ 1)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd p)
    (Nat.dvd_factorial hq.pos (le_min (show p.minFac ≤ p-1 by omega) hle))
  rw [hg] at hd
  exact hq.not_dvd_one hd

private def testB (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 8200^2 ∧ p.gcd (Nat.factorial (min (p-1) 8200)) = 1)

private theorem testB_sound {p : ℕ} (h : testB p = true) : p.Prime := by
  unfold testB at h
  obtain ⟨hl, hb, hg⟩ := of_decide_eq_true h
  exact smallPrimeB hb ⟨hl, hg⟩

private def sweep : List ℕ → ℕ → Bool
  | [], _ => true
  | q :: qs, n => testB q && testB (q + 2^n) && sweep qs (n+2)

private theorem sweep_ok : ∀ (qs : List ℕ) (n0 : ℕ), sweep qs n0 = true →
    ∀ n, n0 ≤ n → n < n0 + 2*qs.length → n % 2 = n0 % 2 →
      ∃ q, testB q = true ∧ testB (q + 2^n) = true := by
  intro qs
  induction qs with
  | nil => intro n0 _ n h1 h2 _; simp at h2; omega
  | cons q qs ih =>
    intro n0 h n h1 h2 h3
    simp only [sweep, Bool.and_eq_true] at h
    simp only [List.length_cons] at h2
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; exact ⟨q, h.1.1, h.1.2⟩
    · exact ih (n0+2) h.2 n (by omega) (by omega) (by omega)

private def T : List ℕ := [3, 3, 7, 7, 3, 37, 3, 3, 7, 67, 43, 97]

private theorem checked : sweep T 4 = true := by decide +kernel

end OMA.P_mse_1861380_R1_H2_R1_H1

open OMA.P_mse_1861380_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_1861380_R1_H2_R1.H1 := by
  intro n h1 h2 hpar
  obtain ⟨q, hq, hp⟩ := sweep_ok T 4 checked n (by omega) (by simp [T]; omega) (by omega)
  have hpos : 0 < 2^n := Nat.two_pow_pos n
  exact ⟨q + 2^n, q, testB_sound hp, testB_sound hq, by omega, by omega⟩
