import OMAReductions.R_OeisA103151_conjecture_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-
For every prime p in this range we can choose 2 ≤ i ≤ 21, regardless
of the two additional compositeness conditions on t. The larger candidate
12(t-i)+5 lies below 1201², so it suffices to sieve against 1200!.
-/

namespace OMA.SquareSumBand

private theorem prime_of_sieve {n : ℕ} (lo : 2 ≤ n) (hi : n < 1201 ^ 2)
    (h : Nat.gcd n (Nat.factorial 1200) = 1) : Nat.Prime n := by
  refine Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩
  intro d hd hs hdn
  have hbound : n.sqrt < 1201 := Nat.sqrt_lt.mpr hi
  have dvd := Nat.dvd_gcd hdn (Nat.dvd_factorial (by omega) (show d ≤ 1200 by omega))
  rw [h] at dvd
  have := Nat.eq_one_of_dvd_one dvd
  omega

private def choices : List ℕ := [2, 3, 5, 6, 7, 11, 13, 17, 18, 21]

private theorem good : ∀ i ∈ choices, 2 ≤ i ∧ i ≤ 21 ∧ (6 * i + 1).Prime := by
  decide +kernel

private def test (p : ℕ) : Bool :=
  decide (p.gcd (Nat.factorial 35) ≠ 1) ||
    choices.any fun i =>
      decide (Nat.gcd (12 * (p ^ 2 / 12 - i) + 5) (Nat.factorial 1200) = 1)

set_option maxRecDepth 8192 in
private theorem pairs : ∀ x : Fin 600, test (601 + x.val) = true := by
  decide +kernel

end OMA.SquareSumBand

open OMA.SquareSumBand in
theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p t lo hi hp hpt _ _
  have h := pairs ⟨p - 601, by omega⟩
  dsimp only at h
  rw [show 601 + (p - 601) = p by omega] at h
  have hg : p.gcd (Nat.factorial 35) = 1 := hp.coprime_factorial_of_lt (by omega)
  simp only [test, hg, ne_eq, not_true_eq_false, decide_false, Bool.false_or,
    List.any_eq_true, decide_eq_true_eq, show p ^ 2 / 12 = t by omega] at h
  obtain ⟨i, hi', hbig⟩ := h
  obtain ⟨hlo, hup, hsmall⟩ := good i hi'
  have lower : 601 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left lo 2
  have upper : p ^ 2 ≤ 1200 ^ 2 := Nat.pow_le_pow_left hi 2
  exact ⟨i, t - i, by omega, hlo, by omega, hsmall,
    prime_of_sieve (by omega) (by omega) hbig⟩
