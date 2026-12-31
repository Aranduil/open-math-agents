import OMAReductions.R_oeis_a285797_R1_H4_R1_H2_R1_H2_R1

-- Step oeis-a285797.R1.H4.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a285797.R1.H4.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 1200 < n → n ≤ 2400 → 4 ∣ n →     ∃ u v : ℕ, Odd u ∧ Odd v ∧ Squarefree u ∧ Squarefree v ∧       ((Odd u.primeFactors.card ∧ Odd v.primeFactors.card ∧ n = u + v) ∨        (Even u.primeFactors.card ∧ Even v.primeFactors.card ∧ n = 2 * (u + v)))

-- Source: https://lefttosolve.com/r/194210#proofs/oeis-a285797.R1.H3.R1.H2.R1.H2.R1.H1.lean
-- @huurouの4で割って2余る場合の証明を、4の倍数の場合に適用する。
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/97a4f2f4ada544c99342cbdab508cef8b22a0210/proofs/oeis-a285797.R1.H3.R1.H2.R1.H1.lean
-- The witness table method and the final step are adapted from @vavo.

-- 49!と互いに素な合成数は最小の素因数が50以上になる。
private theorem prime_of_gcd {p : ℕ} (hp : 2 < p) (hb : p < 2401)
    (hc : p.gcd (Nat.factorial 49) = 1) : p.Prime := by
  by_contra h
  have hlo := (Nat.minFac_prime (show p ≠ 1 by omega)).two_le
  have hsq := Nat.minFac_sq_le_self (show 0 < p by omega) h
  have hle : p.minFac ≤ 49 := by nlinarith
  have hd : p.minFac ∣ p.gcd (Nat.factorial 49) :=
    Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (by omega) hle)
  rw [hc] at hd
  exact (by omega : p.minFac ≠ 1) (Nat.eq_one_of_dvd_one hd)

private def leftPrime : Array ℕ := #[
  53, 79, 59, 53, 67, 53, 131, 61, 73, 53, 73, 61, 59, 103, 59,
  71, 67, 59, 53, 67, 53, 59, 61, 59, 71, 67, 59, 53, 67, 61,
  101, 79, 53, 53, 61, 53, 59, 61, 53, 53, 61, 61, 53, 73, 53,
  83, 61, 71, 89, 73, 83, 89, 109, 89, 53, 97, 61, 59, 109, 59,
  71, 67, 53, 83, 61, 83, 59, 73, 53, 53, 61, 59, 53, 67, 53,
  53, 61, 53, 83, 61, 53, 89, 61, 53, 53, 61, 59, 53, 67, 61,
  53, 79, 61, 53, 97, 53, 89, 61, 53, 89, 61, 59, 53, 67, 53,
  53, 61, 53, 53, 61, 61, 89, 73, 59, 53, 67, 59, 53, 67, 53,
  71, 61, 71, 59, 73, 67, 71, 103, 53, 53, 61, 59, 113, 67, 71,
  107, 79, 53, 59, 61, 67, 59, 73, 53, 59, 61, 67, 59, 73, 53,
  71, 61, 53, 83, 61, 71, 107, 73, 53, 53, 61, 59, 131, 67, 59,
  53, 67, 61, 53, 79, 53, 101, 61, 73, 53, 73, 61, 89, 127, 53,
  53, 61, 53, 59, 61, 67, 59, 73, 67, 53, 97, 61, 59, 97, 67,
  53, 109, 59, 83, 67, 53, 59, 61, 67, 71, 73, 79, 53, 103, 53,
  71, 61, 53, 53, 61, 53, 71, 61, 59, 53, 67, 59, 53, 67, 61,
  101, 79, 59, 53, 67, 61, 59, 79, 53, 53, 61, 59, 53, 67, 61,
  53, 79, 59, 89, 67, 53, 59, 61, 53, 59, 61, 67, 59, 73, 59,
  71, 67, 53, 83, 61, 83, 107, 73, 53, 53, 61, 61, 59, 73, 59,
  71, 67, 53, 53, 61, 53, 71, 61, 73, 53, 73, 59, 59, 67, 53,
  71, 61, 59, 59, 67, 53, 59, 61, 67, 71, 73, 79, 53, 103, 53]

private def good (i : ℕ) : Prop :=
  let u := leftPrime.getD i 0
  let v := 1204 + 4 * i - u
  (2 < u ∧ u < 2401 ∧ u.gcd (Nat.factorial 49) = 1) ∧
  (2 < v ∧ v < 2401 ∧ v.gcd (Nat.factorial 49) = 1) ∧
  1204 + 4 * i = u + v

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem pairs : ∀ i : Fin 300, good i.val := by
  unfold good
  decide +kernel

private theorem oneFactor {p : ℕ} (hp : p.Prime) : Odd p.primeFactors.card := by
  rw [hp.primeFactors, Finset.card_singleton]
  exact ⟨0, rfl⟩

theorem OMA.solution : OMA.R_oeis_a285797_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi hm
  let i : Fin 300 := ⟨(n - 1204) / 4, by omega⟩
  have eq : 1204 + 4 * i.val = n := by dsimp [i]; omega
  have h := pairs i
  unfold good at h
  dsimp only at h
  rw [eq] at h
  obtain ⟨⟨hu, bu, cu⟩, ⟨hv, bv, cv⟩, sum⟩ := h
  have pu := prime_of_gcd hu bu cu
  have pv := prime_of_gcd hv bv cv
  exact ⟨_, _, pu.odd_of_ne_two hu.ne', pv.odd_of_ne_two hv.ne', pu.squarefree, pv.squarefree,
    Or.inl ⟨oneFactor pu, oneFactor pv, sum⟩⟩
