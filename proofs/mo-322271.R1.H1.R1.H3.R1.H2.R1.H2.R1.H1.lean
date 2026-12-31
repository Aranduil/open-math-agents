import OMAReductions.R_mo_322271_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Step mo-322271.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (new interval proof and verification)
-- Credit: @walterreade (interval split)
-- Credit: Zhi-Wei Sun (MathOverflow question, CC BY-SA 4.0)
-- Credit: @xyzzyy (R1), @dzako (R1.H1.R1 parity reductions)
-- Credit: @yidakra (first interval), @SultanovIlnur (previous interval and bitset verifier)
-- Source: https://mathoverflow.net/questions/322271
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/136420
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/304524
-- Source: https://lefttosolve.com/r/158664
-- Source: https://lefttosolve.com/r/172860
-- Source: https://lefttosolve.com/r/177470
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ea4ac291765ccc5f3be1d36264d2ae309b83301/reductions/mo-322271.R1.H1.R1.H3.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ea4ac291765ccc5f3be1d36264d2ae309b83301/proofs/mo-322271.R1.H1.R1.H3.R1.H2.R1.H1.lean


private def rep4 : ℕ → ℕ
  | 0 => 1
  | d + 1 => let x := rep4 d; x ||| (x <<< (4 * 2 ^ d))

private lemma testBit_rep4 : ∀ d k : ℕ, k < 2 ^ d → (rep4 d).testBit (4 * k) = true
  | 0, k, hk => by
    have : k = 0 := by omega
    subst this; rfl
  | d + 1, k, hk => by
    simp only [rep4, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : k < 2 ^ d
    · exact Or.inl (testBit_rep4 d k h)
    · right
      rw [Nat.testBit_shiftLeft]
      have hge : 4 * 2 ^ d ≤ 4 * k := by omega
      have hsub : 4 * k - 4 * 2 ^ d = 4 * (k - 2 ^ d) := by omega
      simp only [decide_eq_true hge, Bool.true_and, hsub]
      exact testBit_rep4 d (k - 2 ^ d) (by omega)

private lemma eq_zero_of_testBit_one {j : ℕ} (h : (1 : ℕ).testBit j = true) : j = 0 := by
  cases j with
  | zero => rfl
  | succ k =>
    exfalso
    have hf : (1 : ℕ).testBit (k + 1) = false := by
      rw [Nat.testBit_succ]; simp
    rw [hf] at h
    exact Bool.noConfusion h

private def mkA (x2 : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => mkA x2 k ||| (1 <<< (k * k + x2 * x2))

private lemma mkA_spec (x2 : ℕ) : ∀ k n : ℕ, (mkA x2 k).testBit n = true →
    ∃ x1, x1 < k ∧ x1 ^ 2 + x2 ^ 2 = n
  | 0, n, h => by simp [mkA] at h
  | k + 1, n, h => by
    simp only [mkA, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨x1, hx1, heq⟩ := mkA_spec x2 k n h
      exact ⟨x1, by omega, heq⟩
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      have hz := eq_zero_of_testBit_one h.2
      exact ⟨k, by omega, by simp only [sq]; omega⟩

private def mkB3 (A x2 : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 =>
    let x3 := x2 + 1 + 2 * c
    mkB3 A x2 c ||| (A <<< (x3 * x3))

private lemma mkB3_spec (A x2 : ℕ) : ∀ c n : ℕ, (mkB3 A x2 c).testBit n = true →
    ∃ x3, x2 ≤ x3 ∧ x3 % 2 = (x2 + 1) % 2 ∧ x3 ^ 2 ≤ n ∧ A.testBit (n - x3 ^ 2) = true
  | 0, n, h => by simp [mkB3] at h
  | c + 1, n, h => by
    simp only [mkB3, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact mkB3_spec A x2 c n h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨x2 + 1 + 2 * c, by omega, by omega, ?_, ?_⟩
      · simp only [sq]; exact h.1
      · simp only [sq]; exact h.2

private def coverAll3 (p cap : ℕ) : List ℕ → ℕ
  | [] => 0
  | x2 :: xs =>
    if (x2 + 1) % 2 = p then
      coverAll3 p cap xs ||| mkB3 (mkA x2 (x2 + 1)) x2 ((cap - x2) / 2 + 1)
    else
      coverAll3 p cap xs

private lemma coverAll3_spec (p cap : ℕ) : ∀ L : List ℕ, ∀ n : ℕ,
    (coverAll3 p cap L).testBit n = true →
    OMA.S_mo_322271.Rep n (fun _ _ z => z % 2 = p)
  | [], n, h => by simp [coverAll3] at h
  | x2 :: xs, n, h => by
    simp only [coverAll3] at h
    split_ifs at h with hp
    · simp only [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact coverAll3_spec p cap xs n h
      · obtain ⟨x3, hx23, hp3, hle, hA⟩ :=
          mkB3_spec (mkA x2 (x2 + 1)) x2 ((cap - x2) / 2 + 1) n h
        obtain ⟨x1, hx1, heq⟩ := mkA_spec x2 (x2 + 1) (n - x3 ^ 2) hA
        exact ⟨x1, x2, x3, by omega, hx23, by omega, hp3.trans hp⟩
    · exact coverAll3_spec p cap xs n h

private lemma testBit_of_mask {R s d k : ℕ} (hm : ((R >>> s) &&& rep4 d) = rep4 d)
    (hk : k < 2 ^ d) : R.testBit (s + 4 * k) = true := by
  have h1 := congr_arg (fun x => x.testBit (4 * k)) hm
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_rep4 d k hk, Bool.and_true] at h1
  exact h1

-- New middle-coordinate sets. For every selected y, the verifier builds
-- the sums x² + y² with 0 ≤ x ≤ y, then shifts by each eligible z².
private def L_odd : List ℕ :=
  [20, 30, 42, 78, 94, 96, 104, 112, 118, 120, 124, 126, 130, 132, 136, 138, 140, 142, 144, 146, 148, 150, 152, 154, 156, 158, 160, 162, 168, 180, 196, 222]

private def L_even : List ℕ :=
  [27, 67, 69, 85, 93, 97, 107, 117, 123, 127, 129, 135, 137, 139, 141, 143, 145, 147, 149, 151, 153, 155, 157, 159, 161, 163, 165, 169, 171, 175, 177, 187, 195]

private theorem ok_odd :
    (((coverAll3 1 343 L_odd) >>> 51765) &&& rep4 14) = rep4 14 := by
  decide +kernel

private theorem ok_even :
    (((coverAll3 0 343 L_even) >>> 51766) &&& rep4 14) = rep4 14 := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_322271_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod _ _
  rcases hmod with h1 | h2
  · have hpar : n % 2 = 1 := by omega
    have hk : (n - 51765) / 4 < 2 ^ 14 := by omega
    have hn : 51765 + 4 * ((n - 51765) / 4) = n := by omega
    have hb := testBit_of_mask ok_odd hk
    rw [hn] at hb
    simpa [hpar] using coverAll3_spec 1 343 L_odd n hb
  · have hpar : n % 2 = 0 := by omega
    have hk : (n - 51766) / 4 < 2 ^ 14 := by omega
    have hn : 51766 + 4 * ((n - 51766) / 4) = n := by omega
    have hb := testBit_of_mask ok_even hk
    rw [hn] at hb
    simpa [hpar] using coverAll3_spec 0 343 L_even n hb
