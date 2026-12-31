import OMAReductions.R_oeis_a005843_R2_H2_R2_H2_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

namespace EvenPartners

-- A composite at most 2400 has a prime factor at most 48.
private theorem small_factor {m : ℕ} (lo : 0 < m) (hi : m ≤ 2400) (h : ¬m.Prime) :
    m.minFac ≤ 48 := by
  by_contra! bad
  have := (Nat.pow_le_pow_left (show 49 ≤ m.minFac by omega) 2).trans (Nat.minFac_sq_le_self lo h)
  omega

private def candidates : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 61, 67]

private theorem valid : candidates.all (fun p => decide (p.Prime ∧ p ≤ 67)) = true := by
  decide

-- Check only a gcd for each candidate, stopping at the first success.
private def found (n : ℕ) : Bool :=
  candidates.any fun p => Nat.gcd (2 * n - p) (Nat.factorial 48) == 1

private theorem blocks (b : Fin 12) : ∀ i : Fin 50,
    found (601 + 50 * b.val + i.val) = true := by
  fin_cases b <;> decide +kernel

theorem partner {n : ℕ} (lo : 600 < n) (hi : n ≤ 1200) :
    ∃ p ≤ 67, p.Prime ∧ (2 * n - p).Prime := by
  let b : Fin 12 := ⟨(n - 601) / 50, by omega⟩
  let i : Fin 50 := ⟨(n - 601) % 50, by omega⟩
  have ok := blocks b i
  rw [show 601 + 50 * b.val + i.val = n by dsimp [b, i]; omega] at ok
  obtain ⟨p, hp, hg⟩ := List.any_eq_true.mp ok
  have ⟨prime, bound⟩ := of_decide_eq_true (List.all_eq_true.mp valid p hp)
  refine ⟨p, bound, prime, ?_⟩
  by_contra bad
  have h := small_factor (by omega) (by omega) bad
  have hprime := Nat.minFac_prime (show 2 * n - p ≠ 1 by omega)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd (2 * n - p)) (hprime.dvd_factorial.mpr h)
  rw [eq_of_beq hg] at hd
  exact hprime.ne_one (Nat.dvd_one.mp hd)

end EvenPartners

theorem OMA.solution : OMA.R_oeis_a005843_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p lo hi _ hp _ semi _
  have bad : ¬ (2 * n - p).Prime := by
    intro prime
    exact absurd (prime.isAlmostPrime_one.2.symm.trans semi.2) (by decide)
  have h := EvenPartners.small_factor (by omega) (by omega) bad
  obtain ⟨q, hq, pq, prime⟩ := EvenPartners.partner lo hi
  exact ⟨q, by omega, pq, by rw [prime.minFac_eq]; omega⟩
