import OMAReductions.R_oeis_a137998_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# A137998: a sharp uniform search window for exponents 605 to 1208

Credit: @yi908478-oss. Source: https://oeis.org/A137998.
The statement by @bear20252026 reports a numerical test to 20000.
Here the kernel checks a bound on the digit position for this block.
The proof drops both filters in the target, so it also covers exponents
outside the residual classes of the congruence-tree reduction.
-/

private def hit (x k : Nat) : Prop :=
  x / 10 ^ k % 10 = 1 ∨ x / 10 ^ k % 10 = 2 ∨
  x / 10 ^ k % 10 = 4 ∨ x / 10 ^ k % 10 = 8

private instance (x k : Nat) : Decidable (hit x k) := by
  unfold hit
  infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
private theorem block :
    (List.range 604).all (fun i =>
      (List.range 19).any (fun k => decide (hit (16 ^ (605 + i)) k))) = true := by
  decide +kernel

private theorem interval (n : Nat) (lo : 604 < n) (hi : n ≤ 1208) :
    ∃ k : Nat, k ≤ 18 ∧ hit (16 ^ n) k := by
  have h := List.all_eq_true.mp block (n - 605)
    (List.mem_range.mpr (show n - 605 < 604 by omega))
  rw [Nat.add_sub_of_le lo] at h
  obtain ⟨k, hk, ok⟩ := List.any_eq_true.mp h
  exact ⟨k, Nat.le_of_lt_succ (List.mem_range.mp hk), of_decide_eq_true ok⟩

-- The largest necessary index is attained, with the units indexed by zero.
private theorem sharp : hit (16 ^ 679) 18 ∧ (∀ k : Fin 18, ¬ hit (16 ^ 679) k.val) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a137998_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _
  obtain ⟨k, _, hk⟩ := interval n lo hi
  exact ⟨k, hk⟩
