import OMAReductions.R_oeis_a186253_R1_H1_R1_H1_R1_H1_R1

namespace OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H1

open OMA.S_oeis_a186253 (v)

private def vStep (k val : ℕ) : ℕ :=
  if val = 0 then k + 1 else val - Nat.gcd val (k + 1)

private lemma v_succ_eq (k : ℕ) : v (k + 1) = vStep k (v k) := by
  simp only [v, vStep]
  split_ifs with h
  · simp [h]; omega
  · have hle : Nat.gcd (v k) (k + 1) ≤ v k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.gcd_dvd_left _ _)
    omega

private def vStepPow2 : ℕ → ℕ → ℕ → ℕ
  | 0, i, val => vStep i val
  | d + 1, i, val => vStepPow2 d (i + 2 ^ d) (vStepPow2 d i val)

private lemma vStepPow2_eq : ∀ d i, vStepPow2 d i (v i) = v (i + 2 ^ d) := by
  intro d
  induction d with
  | zero => intro i; simp [vStepPow2, v_succ_eq]
  | succ d ih =>
    intro i
    simp only [vStepPow2, ih]
    congr 1; omega

private lemma v_16 : v 16 = 6 := by
  rw [← (vStepPow2_eq 4 0).trans (congrArg v (by norm_num))]; decide
private lemma v_32 : v 32 = 14 := by
  rw [← (vStepPow2_eq 4 16).trans (congrArg v (by norm_num)), v_16]; decide
private lemma v_48 : v 48 = 46 := by
  rw [← (vStepPow2_eq 4 32).trans (congrArg v (by norm_num)), v_32]; decide
private lemma v_64 : v 64 = 14 := by
  rw [← (vStepPow2_eq 4 48).trans (congrArg v (by norm_num)), v_48]; decide
private lemma v_80 : v 80 = 78 := by
  rw [← (vStepPow2_eq 4 64).trans (congrArg v (by norm_num)), v_64]; decide

private lemma v_50 : v (49 + 1) = 40 := by
  rw [← (vStepPow2_eq 1 48).trans (congrArg v (by norm_num)), v_48]; decide

private lemma v_52 : v (51 + 1) = 26 := by
  rw [← (vStepPow2_eq 2 48).trans (congrArg v (by norm_num)), v_48]; decide

private lemma v_81 : v (80 + 1) = 75 := by
  rw [← (vStepPow2_eq 0 80).trans (congrArg v (by norm_num)), v_80]; decide

private def okAt (i val : ℕ) : Bool :=
  if i ≤ 150 && 0 < val && 1 < Nat.gcd val (i + 1) then
    i == 49 || i == 51 || i == 80
  else true

private def checkPow2 : ℕ → ℕ → ℕ → Bool × ℕ
  | 0, i, val => (okAt i val, vStep i val)
  | d + 1, i, val =>
    let r1 := checkPow2 d i val
    let r2 := checkPow2 d (i + 2 ^ d) r1.2
    (r1.1 && r2.1, r2.2)

private lemma checkPow2_spec : ∀ d i,
    (checkPow2 d i (v i)).2 = v (i + 2 ^ d) ∧
    ((checkPow2 d i (v i)).1 = true → ∀ j, i ≤ j → j < i + 2 ^ d → okAt j (v j) = true) := by
  intro d
  induction d with
  | zero =>
    intro i
    refine ⟨by simp [checkPow2, v_succ_eq], ?_⟩
    intro h j h1 h2
    have hj : j = i := by omega
    subst hj; exact h
  | succ d ih =>
    intro i
    have h1 := ih i
    have h2 := ih (i + 2 ^ d)
    simp only [checkPow2, h1.1, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [h2.1]; congr 1; omega
    · rintro ⟨ha, hb⟩ j hj1 hj2
      by_cases hlt : j < i + 2 ^ d
      · exact h1.2 ha j hj1 hlt
      · exact h2.2 hb j (by omega) (by omega)

private def allPow2 (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => P lo
  | d + 1, lo => allPow2 P d lo && allPow2 P d (lo + 2 ^ d)

private lemma allPow2_spec (P : ℕ → Bool) : ∀ d lo,
    allPow2 P d lo = true → ∀ x, lo ≤ x → x < lo + 2 ^ d → P x = true := by
  intro d
  induction d with
  | zero =>
    intro lo h x h1 h2
    have hx : x = lo := by omega
    subst hx; exact h
  | succ d ih =>
    intro lo h x h1 h2
    simp only [allPow2, Bool.and_eq_true] at h
    by_cases hx : x < lo + 2 ^ d
    · exact ih lo h.1 x h1 hx
    · exact ih (lo + 2 ^ d) h.2 x (by omega) (by omega)

private lemma check_256 : (checkPow2 8 0 (v 0)).1 = true := by decide
private lemma check_d49 : allPow2 (fun x => !(decide (x < 40) && (91 % x == 0)) || decide (¬ (40 < 2 * x))) 6 0 = true := by decide
private lemma check_d51 : allPow2 (fun x => !(decide (x < 26) && (79 % x == 0)) || (x == 1)) 5 0 = true := by decide
private lemma check_d80 : allPow2 (fun x => !(decide (x < 75) && (157 % x == 0)) || (x == 1)) 7 0 = true := by decide

end OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a186253_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro i d hle hv hg hd_prime _ _ _ hd_lt hd_hi hd_dvd _
  exfalso
  have hok := (OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H1.checkPow2_spec 8 0).2
    OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H1.check_256 i (Nat.zero_le i) (by omega)
  simp only [OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H1.okAt] at hok
  have hcond : (decide (i ≤ 150) && decide (0 < OMA.S_oeis_a186253.v i) &&
      decide (1 < Nat.gcd (OMA.S_oeis_a186253.v i) (i + 1))) = true := by
    simp [hle, hv, hg]
  rw [if_pos hcond] at hok
  simp only [Bool.or_eq_true, beq_iff_eq] at hok
  rcases hok with (rfl | rfl) | rfl
  · rw [OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H1.v_50] at hd_lt hd_hi hd_dvd
    have h49 := OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H1.allPow2_spec _ 6 0
      OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H1.check_d49 d (Nat.zero_le d) (by omega)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, decide_eq_true_eq, beq_eq_false_iff_ne] at h49
    rcases h49 with (h | h) | h
    · exact h hd_lt
    · exact h (Nat.mod_eq_zero_of_dvd hd_dvd)
    · exact h hd_hi
  · rw [OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H1.v_52] at hd_lt hd_dvd
    have h51 := OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H1.allPow2_spec _ 5 0
      OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H1.check_d51 d (Nat.zero_le d) (by omega)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne, beq_iff_eq] at h51
    rcases h51 with (h | h) | rfl
    · exact h hd_lt
    · exact h (Nat.mod_eq_zero_of_dvd hd_dvd)
    · exact Nat.not_prime_one hd_prime
  · rw [OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H1.v_81] at hd_lt hd_dvd
    have h80 := OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H1.allPow2_spec _ 7 0
      OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H1.check_d80 d (Nat.zero_le d) (by omega)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne, beq_iff_eq] at h80
    rcases h80 with (h | h) | rfl
    · exact h hd_lt
    · exact h (Nat.mod_eq_zero_of_dvd hd_dvd)
    · exact Nat.not_prime_one hd_prime
