import OMAReductions.R_oeis_a307368_R1_H2_R1_H2_R1

-- Credit: @vavo

-- Factorial test adapted from @yidakra in proofs/OeisA233566.conjecture_2.R1.H2.R1.H2.R1.H1.lean.
private def g (K n : ℕ) : Bool :=
  Nat.blt n ((K + 1) ^ 2) && Nat.beq (n.gcd K.factorial) 1
private lemma G {K n : ℕ} (h1 : 1 < n) (h : g K n = true) : n.Prime := by
  simp only [g, Bool.and_eq_true, Nat.blt_eq] at h
  refine Nat.prime_def_le_sqrt.2 ⟨h1, fun m a b d => ?_⟩
  have hb := Nat.le_sqrt.1 b
  have h3 := Nat.dvd_gcd d (Nat.dvd_factorial (by omega) (by nlinarith [h.1] : m ≤ K))
  rw [Nat.eq_of_beq_eq_true h.2, Nat.dvd_one] at h3
  omega

private def w (i : Fin 300) : ℕ :=
  ([19, 3, 2, 43, 3, 2, 3, 2, 3, 13, 11, 2, 3, 5, 3, 19, 2, 2, 31, 2,
    31, 7, 3, 3, 19, 5, 2, 7, 5, 3, 7, 23, 2, 3, 3, 7, 37, 2, 5, 3,
    5, 5, 3, 3, 2, 67, 2, 7, 13, 2, 2, 3, 2, 3, 7, 5, 2, 37, 11, 2,
    19, 5, 13, 3, 3, 2, 7, 5, 5, 3, 2, 2, 3, 11, 2, 31, 11, 2, 19, 23,
    5, 3, 2, 3, 3, 2, 3, 19, 23, 5, 7, 3, 3, 13, 2, 7, 13, 5, 23, 3,
    2, 2, 7, 3, 3, 31, 5, 3, 13, 2, 2, 3, 2, 5, 3, 5, 2, 3, 3, 11,
    7, 2, 13, 13, 3, 11, 3, 2, 13, 19, 11, 3, 7, 5, 2, 97, 2, 2, 3, 3,
    7, 7, 2, 5, 7, 2, 3, 43, 3, 2, 97, 23, 2, 3, 11, 2, 31, 5, 5, 3,
    11, 2, 3, 71, 2, 7, 2, 13, 31, 3, 7, 7, 5, 13, 13, 2, 3, 3, 23, 3,
    19, 11, 2, 3, 2, 2, 3, 2, 3, 31, 41, 3, 7, 3, 2, 7, 3, 2, 31, 29,
    11, 3, 3, 3, 3, 11, 5, 3, 23, 5, 19, 2, 7, 79, 2, 2, 3, 2, 3, 3,
    2, 2, 7, 11, 2, 7, 2, 2, 3, 2, 7, 3, 2, 13, 19, 11, 5, 3, 3, 3,
    31, 2, 3, 13, 5, 5, 13, 2, 11, 13, 2, 3, 3, 5, 2, 7, 3, 5, 3, 3,
    2, 3, 2, 3, 3, 5, 7, 19, 11, 2, 7, 2, 3, 31, 3, 2, 7, 23, 3, 13,
    5, 2, 3, 29, 2, 7, 3, 7, 13, 23, 2, 3, 2, 3, 7, 5, 3, 13, 3, 2] : List ℕ).getD i.val 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀ i : Fin 300, (w i).Prime ∧
    1 < 2 * (i.val + 451) * w i - 1 ∧ g 624 (2 * (i.val + 451) * w i - 1) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a307368_R1_H2_R1_H2_R1.H1 := by
  intro a ha hb _
  let i : Fin 300 := ⟨a - 451, by omega⟩
  have h := checked i
  rw [show i.val + 451 = a by dsimp [i]; omega] at h
  exact ⟨w i, 2 * a * w i - 1, h.1, G h.2.1 h.2.2, by omega⟩
