import OMAReductions.R_oeis_a059965_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a059965.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a059965.R2.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @sashaMSU

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405185
-- Adapt the table method to every even remainder, using a factorial gcd test.
-- For the even number 4 + 2i the i-th entry gives the smaller prime.
private def firstPrime (i : Nat) : Nat :=
  let ps : List Nat :=
    [2, 3, 3, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5,
     7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5,
     3, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3,
     3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3,
     5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11,
     3, 5, 7, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19,
     11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 7, 29, 11, 3, 3,
     5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5,
     3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3,
     5, 7, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 3, 5, 7, 31, 3, 5, 3, 5, 7, 13, 3,
     5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 3, 5, 7, 3, 5,
     7, 47, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3,
     3, 5, 7, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 3, 3, 5, 3, 5,
     7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 17, 11,
     3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 13,
     3, 5, 7, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 23, 11, 3, 5,
     7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13,
     31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19,
     17, 19, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 3, 5,
     7, 3, 5, 7, 43, 11, 13, 31, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 73, 3, 5, 7, 3, 5]
  ps.getD i 0

-- Every potential small divisor divides the factorial of the square root.
private abbrev checkedPrime (n : Nat) : Prop :=
  2 ≤ n ∧ Nat.gcd n n.sqrt.factorial = 1

private theorem ofCheckedPrime {n : Nat} (h : checkedPrime n) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hs hdiv
  have hdvd := Nat.dvd_factorial (show 0 < d by omega) hs
  have := Nat.gcd_eq_one_iff.mp h.2 d hdiv hdvd
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.smallPair (n : Nat) (lo : 2 < n) (hi : n ≤ 1002) (he : Even n) :
    ∃ p q : Nat, p ≤ 73 ∧ p.Prime ∧ q.Prime ∧ p + q = n := by
  have check : ∀ i : Fin 500, firstPrime i.val ≤ 73 ∧ checkedPrime (firstPrime i.val) ∧
      checkedPrime (4 + 2 * i.val - firstPrime i.val) := by
    decide +kernel
  obtain ⟨j, hj⟩ := he
  let i : Fin 500 := ⟨j - 2, by omega⟩
  have heq : 4 + 2 * i.val = n := by dsimp [i]; omega
  obtain ⟨hle, hp, hq⟩ := check i
  rw [heq] at hq
  exact ⟨_, _, hle, ofCheckedPrime hp, ofCheckedPrime hq, by omega⟩

-- The first summand may be any prescribed odd prime with room for two more.
theorem OMA.prescribed_prime (n r : Nat) (hi : n ≤ 1005) (ho : n % 2 = 1)
    (hr : 3 ≤ r) (hro : r % 2 = 1) (hp : r.Prime) (hle : r + 4 ≤ n) :
    ∃ p q : Nat, p ≤ 73 ∧ r.Prime ∧ p.Prime ∧ q.Prime ∧ r + p + q = n := by
  have hh : Even (n - r) := ⟨(n - r) / 2, by omega⟩
  obtain ⟨p, q, hs, hp', hq, heq⟩ := OMA.smallPair (n - r) (by omega) (by omega) hh
  exact ⟨p, q, hs, hp, hp', hq, by omega⟩

theorem OMA.solution : OMA.R_oeis_a059965_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi he
  obtain ⟨p, q, _, h3, hp, hq, heq⟩ :=
    OMA.prescribed_prime n 3 hi he (by decide) (by decide) (by decide) (by omega)
  exact ⟨3, p, q, h3, hp, hq, heq⟩
