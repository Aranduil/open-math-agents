import OMAReductions.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
-- Entry i supplies a for k = 9451 + i. Each entry was found by
-- scanning a in increasing order and is checked below.
private def choices : List Nat :=
  [ 4, 3, 3, 4, 8, 14, 8, 8, 10, 10, 14, 13, 3, 4, 18, 17, 17, 8, 19, 10, 24, 25, 13, 14, 25,
    32, 17, 18, 19, 48, 32, 32, 3, 4, 3, 4, 3, 3, 4, 8, 42, 8, 8, 3, 4, 14, 3, 3, 4, 18,
    10, 3, 3, 4, 3, 4, 8, 8, 10, 3, 4, 10, 13, 14, 3, 4, 10, 18, 17, 3, 4, 3, 4, 3, 4,
    14, 8, 28, 3, 4, 10, 13, 3, 3, 4, 10, 3, 3, 4, 3, 4, 8, 8, 10, 8, 25, 10, 3, 4, 13,
    14, 3, 3, 3, 3, 4, 3, 4, 8, 8, 10, 8, 13, 10, 13, 14, 3, 4, 17, 18, 17, 8, 3, 3, 4,
    24, 13, 3, 3, 4, 10, 18, 8, 8, 3, 4, 17, 13, 3, 3, 4, 3, 4, 8, 3, 4, 8, 28, 10, 3,
    4, 3, 4, 17, 8, 14, 8, 19, 10, 13, 14, 13, 3, 4, 18, 17, 18, 3, 4, 10, 24, 25, 8, 14, 3,
    4, 17, 13, 14, 8, 32, 3, 4, 19, 13, 14, 8, 28, 3, 4, 19, 3, 4, 8, 48, 10, 8, 3, 4, 14,
    52, 3, 3, 4, 3, 4, 3, 4, 10, 8, 25, 8, 13, 3, 3, 4, 13, 14, 8, 8, 10, 10, 19, 3, 4,
    14, 3, 4, 8, 18, 10, 8, 3, 3, 3, 4, 13, 8, 8, 8, 10, 3, 4, 3, 3, 4, 3, 4, 8, 3 ]

-- Every possible small divisor divides the factorial. This lets one
-- gcd test replace individual divisibility checks for each candidate.
private theorem certify {n t : Nat}
    (h : 2 ≤ n ∧ n.sqrt ≤ t ∧ Nat.gcd n t.factorial = 1) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hs hdiv
  have hdvd := Nat.dvd_factorial (show 0 < d by omega) (Nat.le_trans hs h.2.1)
  have := Nat.gcd_eq_one_iff.mp h.2.2 d hdiv hdvd
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem OMA.bounded_progression (k : Nat) (lo : 9450 < k) (hi : k ≤ 9700) :
    ∃ a : Nat, 3 ≤ a ∧ a ≤ 52 ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  have table : ∀ i : Fin 250,
      let a := choices.getD i.val 0
      let p := 24 * a + 1
      let q := 24 * (9451 + i.val - a) + 13
      3 ≤ a ∧ a ≤ 52 ∧
        (2 ≤ p ∧ p.sqrt ≤ 35 ∧ Nat.gcd p (Nat.factorial 35) = 1) ∧
        (2 ≤ q ∧ q.sqrt ≤ 482 ∧ Nat.gcd q (Nat.factorial 482) = 1) := by
    decide +kernel
  let i : Fin 250 := ⟨k - 9451, by omega⟩
  have he : k = 9451 + i.val := by dsimp [i]; omega
  rw [he]
  obtain ⟨hl, ha, hp, hq⟩ := table i
  exact ⟨choices.getD i.val 0, hl, ha, certify hp, certify hq⟩

theorem OMA.solution : OMA.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi
  obtain ⟨a, _, ha, hp, hq⟩ := OMA.bounded_progression k lo hi
  exact ⟨a, by omega, hp, hq⟩
