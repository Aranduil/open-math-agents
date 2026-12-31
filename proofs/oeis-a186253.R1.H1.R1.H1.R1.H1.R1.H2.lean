import OMAReductions.R_oeis_a186253_R1_H1_R1_H1_R1_H1_R1

namespace OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H2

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
private lemma v_96 : v 96 = 60 := by
  rw [← (vStepPow2_eq 4 80).trans (congrArg v (by norm_num)), v_80]; decide
private lemma v_112 : v 112 = 44 := by
  rw [← (vStepPow2_eq 4 96).trans (congrArg v (by norm_num)), v_96]; decide
private lemma v_128 : v 128 = 28 := by
  rw [← (vStepPow2_eq 4 112).trans (congrArg v (by norm_num)), v_112]; decide
private lemma v_144 : v 144 = 12 := by
  rw [← (vStepPow2_eq 4 128).trans (congrArg v (by norm_num)), v_128]; decide
private lemma v_160 : v 160 = 152 := by
  rw [← (vStepPow2_eq 4 144).trans (congrArg v (by norm_num)), v_144]; decide
private lemma v_176 : v 176 = 136 := by
  rw [← (vStepPow2_eq 4 160).trans (congrArg v (by norm_num)), v_160]; decide
private lemma v_192 : v 192 = 120 := by
  rw [← (vStepPow2_eq 4 176).trans (congrArg v (by norm_num)), v_176]; decide
private lemma v_208 : v 208 = 104 := by
  rw [← (vStepPow2_eq 4 192).trans (congrArg v (by norm_num)), v_192]; decide
private lemma v_224 : v 224 = 88 := by
  rw [← (vStepPow2_eq 4 208).trans (congrArg v (by norm_num)), v_208]; decide
private lemma v_240 : v 240 = 72 := by
  rw [← (vStepPow2_eq 4 224).trans (congrArg v (by norm_num)), v_224]; decide
private lemma v_256 : v 256 = 56 := by
  rw [← (vStepPow2_eq 4 240).trans (congrArg v (by norm_num)), v_240]; decide

private lemma v_159 : v (158 + 1) = 153 := by
  have h2 : vStepPow2 3 144 (v 144) = v 152 := (vStepPow2_eq 3 144).trans (congrArg v (by norm_num))
  have h3 : vStepPow2 2 152 (v 152) = v 156 := (vStepPow2_eq 2 152).trans (congrArg v (by norm_num))
  have h4 : vStepPow2 1 156 (v 156) = v 158 := (vStepPow2_eq 1 156).trans (congrArg v (by norm_num))
  have h5 : vStepPow2 0 158 (v 158) = v (158 + 1) := (vStepPow2_eq 0 158).trans (congrArg v (by norm_num))
  rw [← h5, ← h4, ← h3, ← h2, v_144]
  decide

private def okAt (i val : ℕ) : Bool :=
  if 150 < i && i ≤ 300 && 0 < val && 1 < Nat.gcd val (i + 1) then
    i == 158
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

private lemma check_part1 : (checkPow2 7 128 (v 128)).1 = true := by
  rw [v_128]; decide

private lemma check_part2 : (checkPow2 6 256 (v 256)).1 = true := by
  rw [v_256]; decide

private lemma check_d158 : allPow2 (fun x => !(decide (x < 153) && (313 % x == 0)) || (x == 1)) 8 0 = true := by decide

end OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a186253_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro i d hlo hle hv hg hd_prime _ _ _ hd_lt _ hd_dvd _
  exfalso
  have hok : OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H2.okAt i (OMA.S_oeis_a186253.v i) = true := by
    by_cases h256 : i < 256
    · exact (OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H2.checkPow2_spec 7 128).2
        OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H2.check_part1 i (by omega) (by omega)
    · exact (OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H2.checkPow2_spec 6 256).2
        OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H2.check_part2 i (by omega) (by omega)
  simp only [OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H2.okAt] at hok
  have hcond : (decide (150 < i) && decide (i ≤ 300) && decide (0 < OMA.S_oeis_a186253.v i) &&
      decide (1 < Nat.gcd (OMA.S_oeis_a186253.v i) (i + 1))) = true := by
    simp [hlo, hle, hv, hg]
  rw [if_pos hcond] at hok
  simp only [beq_iff_eq] at hok
  subst hok
  rw [OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H2.v_159] at hd_lt hd_dvd
  have hdiv := OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H2.allPow2_spec _ 8 0
    OMA.P_oeis_a186253_R1_H1_R1_H1_R1_H1_R1_H2.check_d158 d (Nat.zero_le d) (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, beq_eq_false_iff_ne, beq_iff_eq] at hdiv
  rcases hdiv with (h | h) | rfl
  · exact h hd_lt
  · exact h (Nat.mod_eq_zero_of_dvd hd_dvd)
  · exact Nat.not_prime_one hd_prime
