import OMAReductions.R_oeis_a325638_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a325638.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a325638.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Falcury

open OMA.S_oeis_a325638

private theorem cl_nil (f a : ℕ) : cl f a 0 = 0 := by
  induction f generalizing a with
  | zero => rfl
  | succ f ih => simp [cl, ih]

-- Halving the multiplier doubles the first argument. Its leading bit
-- then lies above every bit in the possible low summand.
private theorem cl_lower {f a b j : ℕ} (le : b ≤ f) (pos : 0 < b)
    (lo : 2^j ≤ a) (hi : a < 2^(j+1)) :
    2^j ≤ cl f a b ∧ (2 ≤ b → 2^(j+1) ≤ cl f a b) := by
  induction f generalizing a b j with
  | zero => omega
  | succ f ih =>
    by_cases h : b = 1
    · subst b
      simp [cl, cl_nil, lo]
    have h' := (ih (a := 2*a) (b := b/2) (j := j+1) (by omega) (by omega)
      (by rw [pow_succ]; omega) (by rw [pow_succ 2 (j+1)]; omega)).1
    have big : 2^(j+1) ≤ cl (f+1) a b := by
      rw [cl]
      by_contra! hsmall
      have low : (if b % 2 = 1 then a else 0) < 2^(j+1) := by split <;> omega
      have bad := Nat.xor_lt_two_pow low hsmall
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at bad
      exact (not_lt.mpr h') bad
    exact ⟨le_trans (lo.trans hi.le) big, fun _ => big⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private theorem sum_low : ∀ i : Fin 106, sigma (301 + 2*i.val) < 1024 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private theorem sum_high : ∀ i : Fin 44, sigma (513 + 2*i.val) < 2048 := by
  decide +kernel

private theorem no_match (m k : ℕ) (hl : 300 < m) (hu : m ≤ 600)
    (ho : Odd m) (hk : 2 ≤ k) : clmul (2*m) k ≠ sigma m := by
  obtain ⟨t, ht⟩ := ho
  by_cases h : m < 512
  · have hs := sum_low ⟨t - 150, by omega⟩
    change sigma (301 + 2*(t-150)) < 1024 at hs
    rw [show 301 + 2*(t-150) = m by omega] at hs
    exact ne_of_gt (lt_of_lt_of_le hs ((cl_lower (a := 2*m) (j := 9) (le_refl k)
      (by omega) (by norm_num; omega) (by norm_num; omega)).2 hk))
  · have hs := sum_high ⟨t - 256, by omega⟩
    change sigma (513 + 2*(t-256)) < 2048 at hs
    rw [show 513 + 2*(t-256) = m by omega] at hs
    exact ne_of_gt (lt_of_lt_of_le hs ((cl_lower (a := 2*m) (j := 10) (le_refl k)
      (by omega) (by norm_num; omega) (by norm_num; omega)).2 hk))

theorem OMA.solution : OMA.R_oeis_a325638_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m k hl hu _ ho _ hk
  exact no_match m k hl hu ho hk
