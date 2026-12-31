import OMAReductions.R_oeis_a178307_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# A178307. Binary digit sums for bases with odd part from 601 to 1199

Credit: @yi908478-oss. Source: Vladimir Shevelev, https://oeis.org/A178307.
See @DevinWatson for the binary shift lemma, @science-prince for the
dense-complement split and @sturdy4days and @parton69 for earlier windows.

Here the complement and weight restrictions can all be dropped. The
three hundred exponents below are positive witnesses for the odd bases
in ascending order. Six suffices except for 949, which first works at
nine. The same witnesses hold after multiplying the base by any power
of two.
-/

private def exponents : List ℕ :=
  [4, 1, 1, 2, 1, 5, 3, 1, 2, 1, 1, 4, 2, 1, 1, 2, 1, 5, 6, 1, 2, 1, 1, 3, 1, 5, 2, 1, 1, 2,
   4, 1, 3, 1, 1, 3, 1, 2, 3, 1, 3, 1, 1, 2, 3, 1, 1, 2, 1, 3, 4, 1, 1, 2, 2, 1, 2, 1, 1, 3,
   2, 1, 1, 4, 1, 3, 2, 1, 6, 1, 1, 5, 1, 5, 2, 1, 1, 3, 2, 1, 5, 1, 1, 2, 4, 1, 1, 2, 1, 3,
   2, 1, 1, 5, 2, 1, 6, 1, 1, 3, 1, 5, 3, 1, 4, 1, 1, 5, 2, 1, 1, 2, 1, 2, 2, 1, 1, 3, 3, 1,
   2, 1, 1, 2, 6, 1, 1, 2, 1, 3, 2, 1, 2, 1, 1, 4, 1, 4, 2, 1, 1, 2, 2, 1, 3, 1, 1, 4, 1, 2,
   3, 1, 2, 1, 1, 2, 2, 1, 1, 3, 1, 4, 6, 1, 5, 1, 1, 2, 1, 3, 2, 1, 1, 2, 9, 1, 3, 1, 1, 2,
   4, 1, 1, 3, 1, 2, 2, 1, 1, 2, 3, 1, 6, 1, 1, 3, 1, 3, 2, 1, 6, 1, 1, 3, 2, 1, 1, 4, 1, 6,
   2, 1, 1, 4, 2, 1, 2, 1, 1, 3, 2, 1, 1, 2, 1, 4, 2, 1, 2, 1, 1, 2, 1, 2, 3, 1, 1, 2, 2, 1,
   2, 1, 1, 6, 2, 1, 1, 2, 1, 4, 2, 1, 1, 3, 3, 1, 2, 1, 1, 4, 1, 3, 3, 1, 2, 1, 1, 2, 2, 1,
   1, 3, 1, 2, 3, 1, 2, 1, 1, 2, 1, 5, 5, 1, 1, 3, 2, 1, 2, 1, 1, 2, 1, 2, 2, 1, 2, 1, 1, 3]

private def bound (b : ℕ) := if b = 949 then 9 else 6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem entries : ∀ i : Fin 300,
    let b := 601 + 2 * i.val
    let m := exponents.getD i.val 0
    1 ≤ m ∧ m ≤ bound b ∧ Even (Nat.digits 2 (b ^ m)).sum := by
  decide +kernel

private theorem ninth_is_needed :
    (∀ j : Fin 8, Odd (Nat.digits 2 (949 ^ (j.val + 1))).sum) ∧
    Even (Nat.digits 2 (949 ^ 9)).sum := by
  decide +kernel

private theorem witness (b : ℕ) (lo : 600 < b) (hi : b ≤ 1200) (odd : Odd b) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ bound b ∧
      ∀ t : ℕ, Even (Nat.digits 2 ((2 ^ t * b) ^ m)).sum := by
  obtain ⟨a, ha⟩ := odd
  let i : Fin 300 := ⟨a - 300, by omega⟩
  have eq : 601 + 2 * i.val = b := by dsimp [i]; omega
  have h := entries i
  dsimp only at h
  rw [eq] at h
  refine ⟨exponents.getD i.val 0, h.1, h.2.1, ?_⟩
  intro t
  rw [mul_pow, ← pow_mul, OMA.R_oeis_a178307_R1.InfFam.digits_sum_two_pow_mul]
  exact h.2.2

theorem OMA.solution : OMA.R_oeis_a178307_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro b lo hi odd _ _ _ _ _ _
  obtain ⟨m, hp, _, h⟩ := witness b lo hi odd
  exact ⟨m, hp, by simpa only [pow_zero, one_mul] using h 0⟩
