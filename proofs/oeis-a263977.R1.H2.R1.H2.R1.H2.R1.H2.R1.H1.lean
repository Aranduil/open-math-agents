import OMAReductions.R_oeis_a263977_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

namespace SquarePrime

-- For d ≤ 1200 and p ≤ 89, d² + p² < 1204².
private theorem prime_of_test {m : ℕ} (lo : 2 ≤ m) (hi : m < 1204 ^ 2)
    (hg : Nat.gcd m (Nat.factorial 1203) = 1) : m.Prime := by
  by_contra bad
  have small : m.minFac ≤ 1203 := by
    by_contra! big
    have := (Nat.pow_le_pow_left (show 1204 ≤ m.minFac by omega) 2).trans
      (Nat.minFac_sq_le_self (by omega) bad)
    omega
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd m) (hp.dvd_factorial.mpr small)
  rw [hg] at hd
  exact hp.ne_one (Nat.dvd_one.mp hd)

private def candidates : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 61, 89]

private theorem valid : candidates.all (fun p => decide (p.Prime ∧ p ≤ 89)) = true := by
  decide

private def found (d : ℕ) : Bool :=
  candidates.any fun p => Nat.gcd (d ^ 2 + p ^ 2) (Nat.factorial 1203) == 1

private theorem blocks (b : Fin 10) : ∀ i : Fin 30,
    found (602 + 2 * (30 * b.val + i.val)) = true := by
  fin_cases b <;> decide +kernel

theorem bounded {d : ℕ} (lo : 600 < d) (hi : d ≤ 1200) (even : Even d) :
    ∃ p ≤ 89, p.Prime ∧ (d ^ 2 + p ^ 2).Prime := by
  obtain ⟨j, hj⟩ := even
  let b : Fin 10 := ⟨(j - 301) / 30, by omega⟩
  let i : Fin 30 := ⟨(j - 301) % 30, by omega⟩
  have ok := blocks b i
  rw [show 602 + 2 * (30 * b.val + i.val) = d by dsimp [b, i]; omega] at ok
  obtain ⟨p, hp, hg⟩ := List.any_eq_true.mp ok
  have ⟨prime, bound⟩ := of_decide_eq_true (List.all_eq_true.mp valid p hp)
  have h₁ := Nat.pow_le_pow_left (show 601 ≤ d by omega) 2
  have h₂ := Nat.pow_le_pow_left hi 2
  have h₃ := Nat.pow_le_pow_left bound 2
  exact ⟨p, bound, prime, prime_of_test (by omega) (by omega) (eq_of_beq hg)⟩

end SquarePrime

theorem OMA.solution : OMA.R_oeis_a263977_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro d q lo hi _ even _ _
  obtain ⟨p, _, hp, h⟩ := SquarePrime.bounded lo hi even
  exact ⟨p, hp, h⟩
