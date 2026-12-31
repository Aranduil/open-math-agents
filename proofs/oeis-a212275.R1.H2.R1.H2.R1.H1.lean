import OMAReductions.R_oeis_a212275_R1_H2_R1_H2_R1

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

private def w (i : Fin 150) : ℕ :=
  ([2, 9, 5, 4, 2, 3, 6, 2, 4, 3, 7, 5, 7, 5, 3, 2, 20, 1, 11, 2, 12, 6, 4, 1, 3,
    18, 10, 6, 4, 8, 2, 6, 7, 1, 2, 10, 1, 4, 1, 2, 2, 4, 2, 1, 3, 12, 1, 1, 4, 3,
    3, 4, 2, 1, 3, 7, 10, 2, 5, 17, 7, 5, 1, 4, 5, 2, 16, 3, 5, 2, 2, 6, 2, 14, 7,
    3, 15, 3, 5, 3, 2, 1, 2, 5, 2, 2, 6, 2, 10, 2, 5, 5, 4, 5, 2, 3, 14, 1, 10, 13,
    3, 1, 1, 9, 3, 3, 10, 1, 10, 2, 2, 1, 1, 6, 13, 7, 1, 2, 16, 3, 2, 1, 2, 6, 5,
    7, 4, 1, 4, 3, 8, 6, 4, 4, 8, 2, 4, 13, 1, 2, 7, 1, 1, 5, 10, 3, 5, 6, 1, 5] : List ℕ).getD i.val 0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀ i : Fin 150, 0 < w i ∧
    1 < 4 * (251 + 2 * i.val) ^ 2 * w i ^ 2 + 1 ∧
    g 15600 (4 * (251 + 2 * i.val) ^ 2 * w i ^ 2 + 1) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a212275_R1_H2_R1_H2_R1.H1 := by
  intro c ha hb ho
  let i : Fin 150 := ⟨(c - 251) / 2, by omega⟩
  have h := checked i
  rw [show 251 + 2 * i.val = c by dsimp [i]; omega] at h
  exact ⟨w i, h.1, G h.2.1 h.2.2⟩
