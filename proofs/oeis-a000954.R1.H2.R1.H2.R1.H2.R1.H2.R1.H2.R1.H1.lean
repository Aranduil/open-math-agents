import OMAReductions.R_oeis_a000954_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a000954.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a000954.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @sashaMSU

-- For the even number 1754 + 2i the i-th entry gives the smaller prime.
private def firstPrime (i : Nat) : Nat :=
  let ps : List Nat :=
    [7, 3, 5, 7, 3, 5, 7, 47, 11, 13, 41, 17, 19, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13,
     3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 13, 3, 5, 7, 31, 3, 5, 7, 17, 11, 13, 23, 17, 3, 5,
     7, 67, 11, 13, 31, 3, 5, 7, 3, 5, 3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13,
     3, 5, 7, 3, 5, 7, 3, 5, 7, 43, 11, 13, 61, 17, 19, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3,
     3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 3, 5, 7, 3, 5, 7, 37, 3, 5, 7, 3, 5, 3, 3]
  ps.getD i 0

private abbrev checkedPrime (n : Nat) : Prop :=
  2 ≤ n ∧ n < 45 * 45 ∧
    ∀ d : Fin 45, 2 ≤ d.val → d.val * d.val ≤ n → ¬ d.val ∣ n

private theorem ofCheckedPrime {n : Nat} (h : checkedPrime n) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hsq
  have hlt : d < 45 := Nat.lt_of_le_of_lt hsq (Nat.sqrt_lt.mpr h.2.1)
  exact h.2.2 ⟨d, hlt⟩ hd (Nat.le_sqrt.mp hsq)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.smallPair (n : Nat) (lo : 1752 < n) (hi : n ≤ 2002) (he : Even n) :
    ∃ p q : Nat, p ≤ 67 ∧ p.Prime ∧ q.Prime ∧ p + q = n := by
  have check : ∀ i : Fin 125, firstPrime i.val ≤ 67 ∧ checkedPrime (firstPrime i.val) ∧
      checkedPrime (1754 + 2 * i.val - firstPrime i.val) := by
    decide +kernel
  obtain ⟨j, hj⟩ := he
  let i : Fin 125 := ⟨j - 877, by omega⟩
  have heq : 1754 + 2 * i.val = n := by dsimp [i]; omega
  obtain ⟨hle, hp, hq⟩ := check i
  rw [heq] at hq
  exact ⟨_, _, hle, ofCheckedPrime hp, ofCheckedPrime hq, by omega⟩

theorem OMA.solution : OMA.R_oeis_a000954_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ he
  obtain ⟨p, q, _, hp, hq, heq⟩ := OMA.smallPair n lo hi he
  exact ⟨p, q, hp, hq, heq⟩
