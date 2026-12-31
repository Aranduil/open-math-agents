import OMAReductions.R_oeis_a285796_R1_H2_R1_H1_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Credit: @kimihiro64 for the distinct-prime product idea in R1.H2.R1.

/-!
For every even n in (3024, 6048], one of eleven odd numbers a ≤ 91
makes both a and n - a products of two distinct primes. We recover
the factors using minFac instead of storing a witness for each n.
-/

open ArithmeticFunction

namespace OddPairs

private def test (m : ℕ) : Bool :=
  let p := m.minFac
  let q := m / p
  decide (1 < m ∧ p < q ∧ 2 ≤ q ∧ q.minFac = q)

private theorem sound {m : ℕ} (h : test m = true) : 0 < m ∧ moebius m = 1 := by
  unfold test at h
  obtain ⟨hm, hlt, hq⟩ := of_decide_eq_true h
  have hp := Nat.minFac_prime hm.ne'
  have hprime := Nat.prime_def_minFac.mpr hq
  have hc := (Nat.coprime_primes hp hprime).mpr hlt.ne
  refine ⟨by omega, ?_⟩
  have he := isMultiplicative_moebius.map_mul_of_coprime hc
  rw [Nat.mul_div_cancel' (Nat.minFac_dvd m), moebius_apply_prime hp,
    moebius_apply_prime hprime] at he
  simpa using he

private def cover (n : ℕ) : Bool :=
  [15, 35, 91, 77, 69, 85, 57, 55, 21, 65, 87].any
    (fun a => test (n - a) && test a)

private theorem checked (j : Fin 18) :
    (List.range 84).all (fun i => cover (3026 + 2 * (84 * j.val + i))) = true := by
  fin_cases j <;> decide +kernel

private theorem pair (n : ℕ) (lo : 3024 < n) (hi : n ≤ 6048) (even : n % 2 = 0) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧ moebius a = 1 ∧ moebius b = 1 := by
  let k := (n - 3026) / 2
  let j : Fin 18 := ⟨k / 84, by dsimp [k]; omega⟩
  have h := List.all_eq_true.mp (checked j) (k % 84)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : 3026 + 2 * (84 * j.val + k % 84) = n := by
    dsimp [j, k]
    omega
  change cover (3026 + 2 * (84 * j.val + k % 84)) = true at h
  rw [he, cover] at h
  obtain ⟨a, _, hab⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hab
  obtain ⟨pa, ma⟩ := sound hab.2
  obtain ⟨pb, mb⟩ := sound hab.1
  exact ⟨a, n - a, pa, pb, by omega, ma, mb⟩

end OddPairs

theorem OMA.solution : OMA.R_oeis_a285796_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi even _ _
  exact OddPairs.pair n lo hi even
