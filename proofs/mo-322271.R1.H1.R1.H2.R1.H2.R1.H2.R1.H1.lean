import OMAReductions.R_mo_322271_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# A sharp gap bound for the middle square

We may drop squarefreeness, take all three roots positive, and require both
successive differences to be at least five. For each selected middle root y
we mark x² + y² for 1 ≤ x ≤ y - 5, then shift this mask by z² for z ≥ y + 5.
The two blocks per residue overlap so that each has exactly 2^13 entries.

The mask construction adapts @SultanovIlnur's proof of
mo-322271.R1.H1.R1.H2.R1.H2.R1.H1 in this repository.
-/

namespace MiddleGap

def Separated (n p g : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ x + g ≤ y ∧ y + g ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 = n ∧ y % 2 = p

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
  | k + 1 => mkA x2 k ||| (1 <<< ((k + 1) * (k + 1) + x2 * x2))

private lemma mkA_spec (x2 : ℕ) : ∀ k n : ℕ, (mkA x2 k).testBit n = true →
    ∃ x1, 0 < x1 ∧ x1 ≤ k ∧ x1 ^ 2 + x2 ^ 2 = n
  | 0, n, h => by simp [mkA] at h
  | k + 1, n, h => by
    simp only [mkA, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨x1, hpos, hx1, heq⟩ := mkA_spec x2 k n h
      exact ⟨x1, hpos, by omega, heq⟩
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      have hz := eq_zero_of_testBit_one h.2
      exact ⟨k + 1, by omega, le_rfl, by simp only [sq]; omega⟩

private def mkB (A x2 : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 =>
    let x3 := x2 + c
    mkB A x2 c ||| (A <<< (x3 * x3))

private lemma mkB_spec (A x2 : ℕ) : ∀ c n : ℕ, (mkB A x2 c).testBit n = true →
    ∃ x3, x2 ≤ x3 ∧ x3 ^ 2 ≤ n ∧ A.testBit (n - x3 ^ 2) = true
  | 0, n, h => by simp [mkB] at h
  | c + 1, n, h => by
    simp only [mkB, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact mkB_spec A x2 c n h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨x2 + c, by omega, ?_, ?_⟩
      · simp only [sq]; exact h.1
      · simp only [sq]; exact h.2

private def coverAll (p cap : ℕ) : List ℕ → ℕ
  | [] => 0
  | x2 :: xs =>
    if x2 % 2 = p then
      coverAll p cap xs ||| mkB (mkA x2 (x2 - 5)) (x2 + 5) (cap - (x2 + 5))
    else
      coverAll p cap xs

private lemma coverAll_spec (p cap : ℕ) : ∀ L : List ℕ, ∀ n : ℕ,
    (coverAll p cap L).testBit n = true →
    Separated n p 5
  | [], n, h => by simp [coverAll] at h
  | x2 :: xs, n, h => by
    simp only [coverAll] at h
    split_ifs at h with hp
    · simp only [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact coverAll_spec p cap xs n h
      · obtain ⟨x3, hx23, hle, hA⟩ := mkB_spec (mkA x2 (x2 - 5)) (x2 + 5) (cap - (x2 + 5)) n h
        obtain ⟨x1, hpos, hx1, heq⟩ := mkA_spec x2 (x2 - 5) (n - x3 ^ 2) hA
        exact ⟨x1, x2, x3, hpos, by omega, hx23, by omega, hp⟩
    · exact coverAll_spec p cap xs n h

private lemma testBit_of_mask {R s d k : ℕ} (hm : ((R >>> s) &&& rep4 d) = rep4 d)
    (hk : k < 2 ^ d) : R.testBit (s + 4 * k) = true := by
  have h1 := congr_arg (fun x => x.testBit (4 * k)) hm
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_rep4 d k hk, Bool.and_true] at h1
  exact h1

private def oddMids : List ℕ :=
  [29, 31, 33, 35, 43, 45, 47, 51, 57, 59, 67, 75, 77, 79, 81, 85, 87, 89, 91, 93, 95, 97, 99,
   101, 103, 105, 107, 109, 111, 113, 115, 117, 119, 121, 123, 125, 129, 133, 135, 137, 145,
   147]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem oddCover :
    (((coverAll 1 272 oddMids) >>> 28441) &&& rep4 13) = rep4 13 ∧
    (((coverAll 1 272 oddMids) >>> 40349) &&& rep4 13) = rep4 13 := by
  decide +kernel

private def evenMids : List ℕ :=
  [48, 52, 56, 70, 72, 74, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108,
   110, 112, 114, 116, 118, 120, 122, 126, 128, 130, 132, 134, 136, 138, 140, 148, 150]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem evenCover :
    (((coverAll 0 272 evenMids) >>> 28442) &&& rep4 13) = rep4 13 ∧
    (((coverAll 0 272 evenMids) >>> 40350) &&& rep4 13) = rep4 13 := by
  decide +kernel

/-- Uniform positive gaps on the larger interval, without squarefreeness. -/
theorem separated (n : ℕ) (lo : 28438 < n) (hi : n < 73117)
    (res : n % 4 = 1 ∨ n % 4 = 2) : Separated n (n % 2) 5 := by
  rcases res with hmod | hmod
  · rw [show n % 2 = 1 by omega]
    apply coverAll_spec 1 272 oddMids
    by_cases h : n < 40349
    · have hk : (n - 28441) / 4 < 2 ^ 13 := by omega
      have hb := testBit_of_mask oddCover.1 hk
      rwa [show 28441 + 4 * ((n - 28441) / 4) = n by omega] at hb
    · have hk : (n - 40349) / 4 < 2 ^ 13 := by omega
      have hb := testBit_of_mask oddCover.2 hk
      rwa [show 40349 + 4 * ((n - 40349) / 4) = n by omega] at hb
  · rw [show n % 2 = 0 by omega]
    apply coverAll_spec 0 272 evenMids
    by_cases h : n < 40350
    · have hk : (n - 28442) / 4 < 2 ^ 13 := by omega
      have hb := testBit_of_mask evenCover.1 hk
      rwa [show 28442 + 4 * ((n - 28442) / 4) = n by omega] at hb
    · have hk : (n - 40350) / 4 < 2 ^ 13 := by omega
      have hb := testBit_of_mask evenCover.2 hk
      rwa [show 40350 + 4 * ((n - 40350) / 4) = n by omega] at hb

-- At 45658, once x and y are fixed the only possible z is the square root
-- of the difference. Checking y first discards all the odd middle roots.
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem obstruction :
    ∀ y : Fin 152, y.val % 2 = 0 →
      ∀ x : Fin y.val, 0 < x.val → x.val + 6 ≤ y.val →
        let z := Nat.sqrt (45658 - (x.val ^ 2 + y.val ^ 2))
        y.val + 6 ≤ z → x.val ^ 2 + y.val ^ 2 + z ^ 2 ≠ 45658 := by
  decide +kernel

/-- The lower bound five on the smaller of the two gaps is best possible. -/
theorem sharp : ¬ Separated 45658 (45658 % 2) 6 := by
  rintro ⟨x, y, z, hx, hxy, hyz, heq, par⟩
  have hy : y < 152 := by
    nlinarith [Nat.mul_self_le_mul_self (show y ≤ z by omega)]
  have bad := obstruction ⟨y, hy⟩ par ⟨x, by change x < y; omega⟩ hx hxy
  have hs : Nat.sqrt (45658 - (x ^ 2 + y ^ 2)) = z := by
    rw [show 45658 - (x ^ 2 + y ^ 2) = z ^ 2 by omega, Nat.sqrt_eq']
  change y + 6 ≤ Nat.sqrt (45658 - (x ^ 2 + y ^ 2)) →
    x ^ 2 + y ^ 2 + (Nat.sqrt (45658 - (x ^ 2 + y ^ 2))) ^ 2 ≠ 45658 at bad
  rw [hs] at bad
  exact bad hyz heq

end MiddleGap

theorem OMA.solution : OMA.R_mo_322271_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod _
  obtain ⟨x, y, z, _, hxy, hyz, heq, hp⟩ :=
    MiddleGap.separated n (by omega) (by omega) hmod
  exact ⟨x, y, z, by omega, by omega, heq, hp⟩
