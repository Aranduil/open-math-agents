import OMAReductions.R_oeis_a005259_R3_H2_R1_H2_R1_H2_R1

-- Step oeis-a005259.R3.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a005259.R3.H2.R1.H2.R1.H2.R1
-- Credit: @damred

-- In this interval the Wieferich congruence singles out 1093,
-- even before imposing the primality condition.
set_option maxRecDepth 4096 in
private theorem only_exception (p : ℕ) (lo : 600 < p) (hi : p ≤ 1200)
    (h : 2^(p-1) ≡ 1 [MOD p^2]) : p = 1093 := by
  have check : (List.range' 601 600).all
      (fun q => (q == 1093) || (2^(q-1) % (q^2) != 1 % (q^2))) = true := by
    decide +kernel
  have hp : p ∈ List.range' 601 600 :=
    List.mem_range'.mpr ⟨p-601, by omega, by omega⟩
  have ht := List.all_eq_true.mp check p hp
  change 2^(p-1) % (p^2) = 1 % (p^2) at h
  simpa only [h, bne_self_eq_false, Bool.or_false, beq_iff_eq] using ht

theorem OMA.solution : OMA.R_oeis_a005259_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro p lo hi _ _ h ne
  exact (ne (only_exception p lo hi h)).elim
