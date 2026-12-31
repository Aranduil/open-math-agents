import OMAReductions.R_Erdos375_erdos_375_R1_H1_R2_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

namespace GapWindow

-- Every composite below 35² has a prime factor dividing 34!.
private def test (q : ℕ) : Bool :=
  decide (2 ≤ q ∧ q < 1225) && (Nat.gcd q (Nat.factorial 34) == 1)

private theorem sound {q : ℕ} (h : test q) : q.Prime := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨lo, hi⟩, hg⟩ := h
  by_contra bad
  have small : q.minFac ≤ 34 := by
    by_contra! big
    have := (Nat.pow_le_pow_left (show 35 ≤ q.minFac by omega) 2).trans
      (Nat.minFac_sq_le_self (by omega) bad)
    omega
  have hp := Nat.minFac_prime (show q ≠ 1 by omega)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd q) (hp.dvd_factorial.mpr small)
  rw [hg] at hd
  exact hp.ne_one (Nat.dvd_one.mp hd)

-- Each prime covers the integers from the previous endpoint up to itself
-- (excluding itself). There is no need to list every prime in the interval.
private def cover (width stop : ℕ) : ℕ → List ℕ → Bool
  | start, [] => decide (stop ≤ start)
  | start, q :: qs =>
      decide (q ≤ start + width) && test q && cover width stop q qs

private theorem between {width stop p : ℕ} (hp : p < stop)
    {start : ℕ} {qs : List ℕ} (lo : start ≤ p) (ok : cover width stop start qs) :
    ∃ r : ℕ, p < r ∧ r ≤ p + width ∧ r.Prime := by
  induction qs generalizing start with
  | nil =>
    simp only [cover, decide_eq_true_eq] at ok
    omega
  | cons q qs ih =>
    simp only [cover, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with ⟨⟨gap, prime⟩, tail⟩
    by_cases h : p < q
    · exact ⟨q, h, by omega, sound prime⟩
    · exact ih (start := q) (by omega) tail

theorem next_prime {p : ℕ} (lo : 601 ≤ p) (hi : p < 1201) :
    ∃ r : ℕ, p < r ∧ r ≤ p + 22 ∧ r.Prime := by
  have ok : cover 22 1201 601
      [619, 641, 661, 683, 701, 719, 739, 761, 773, 787, 809,
       829, 839, 859, 881, 887, 907, 929, 947, 967, 983, 997,
       1019, 1039, 1061, 1069, 1091, 1109, 1129, 1151, 1171, 1193, 1213] := by
    decide +kernel
  exact between hi lo ok

end GapWindow

theorem OMA.solution : OMA.R_Erdos375_erdos_375_R1_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro p q lo hi _ _ _ _ _ gap
  obtain ⟨r, hr, bound, prime⟩ := GapWindow.next_prime lo (by omega)
  have hqr : q ≤ r := le_of_not_gt fun h => gap r hr h prime
  have hroot : 21 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
  omega
