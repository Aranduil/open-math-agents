import OMAReductions.R_oeis_a190638_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
In the entire band only 1093 passes the square divisibility test, even
without testing primality. Its cube fails, and its square gives a prime
companion, contrary to the prime-power exclusion in the reduction.
-/

namespace OMA.P_oeis_a190638_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1

private theorem square_filter (p : ℕ) (lo : 600 < p) (hi : p ≤ 1200)
    (h : p ^ 2 ∣ 2 ^ (p - 1) - 1) : p = 1093 := by
  let test := fun q : ℕ => decide (q ^ 2 ∣ 2 ^ (q - 1) - 1 → q = 1093)
  have cert : (List.range 600).all (fun i => test (601 + i)) = true := by
    decide +kernel
  have hp : test (601 + (p - 601)) = true :=
    List.all_eq_true.mp cert _ (List.mem_range.mpr (by omega))
  rw [show 601 + (p - 601) = p by omega] at hp
  exact (of_decide_eq_true hp) h

private theorem companion : Nat.Prime (2 * 1093 ^ 2 - 1) := by
  change Nat.Prime 2389297
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro d hd hs
  have bound : Nat.sqrt 2389297 < 1600 := by decide +kernel
  have cert : (List.range 16).all (fun j => (List.range 100).all (fun i =>
      decide (¬ (2 + 100 * j + i) ∣ 2389297))) = true := by decide +kernel
  have row := List.all_eq_true.mp cert ((d - 2) / 100) (List.mem_range.mpr (by omega))
  have hit : decide (¬ (2 + 100 * ((d - 2) / 100) + (d - 2) % 100) ∣ 2389297) = true :=
    List.all_eq_true.mp row _ (List.mem_range.mpr (by omega))
  rw [show 2 + 100 * ((d - 2) / 100) + (d - 2) % 100 = d by omega] at hit
  exact of_decide_eq_true hit

theorem main : OMA.R_oeis_a190638_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p e lo hi _ he _ hd _ hn _
  have hp := square_filter p lo hi ((pow_dvd_pow p he).trans hd)
  subst p
  have hcube : ¬ (1093 : ℕ) ^ 3 ∣ 2 ^ (1093 - 1) - 1 := by decide +kernel
  have heq : e = 2 := by
    by_contra h
    exact hcube ((pow_dvd_pow 1093 (show 3 ≤ e by omega)).trans hd)
  subst e
  exact hn companion.isPrimePow

end OMA.P_oeis_a190638_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a190638_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.P_oeis_a190638_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1.main
