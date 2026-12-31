import OMAReductions.R_oeis_a006521_R1_H1_R1_H3_R1_H1_R1

/-!
No Wieferich prime lies in (50500, 51000]: for every p there with p % 8 = 3,
p² does not divide 2^(p-1) - 1. The hypothesis `p ^ 2 ∣ 2 ^ (p - 1) - 1` is therefore
never met, which the kernel checks directly for all 500 candidates.
-/

theorem OMA.solution : OMA.R_oeis_a006521_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro p h1 h2 _ h8 hw
  exfalso
  have tab : (List.range 500).all (fun i =>
      decide ((50501 + i) % 8 = 3 → ¬ (50501 + i) ^ 2 ∣ 2 ^ (50501 + i - 1) - 1)) = true := by
    decide +kernel
  have h := List.all_eq_true.mp tab (p - 50501) (List.mem_range.mpr (by omega))
  rw [show 50501 + (p - 50501) = p by omega] at h
  exact (of_decide_eq_true h) h8 hw
