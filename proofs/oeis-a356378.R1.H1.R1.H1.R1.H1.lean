import OMAReductions.R_oeis_a356378_R1_H1_R1_H1_R1

-- Step oeis-a356378.R1.H1.R1.H1.R1.H1
-- Credit: @charlesbreeze
-- Credit: @jarrettbranch (statement), @thehalvo (R1)
-- Source: https://oeis.org/A356378
-- Credit: @walterreade (R1.H1.R1 and R1.H1.R1.H1.R1)
-- Source: https://lefttosolve.com/r/146495
-- Source: https://lefttosolve.com/r/170259
-- Credit: Gemini Neon (checkpoint method and initial Lean lemmas)
-- Credit: GPT-6 (block evaluator, certificates, assembly and verification)

-- Each input has a particular time at which the column meets the diagonal.
-- Check long trajectories in bounded blocks and compose the equalities.

namespace A356378Cert

def iterStep : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, m, x => iterStep k (m + 2) ((2 * x + 1) % m)

lemma iterStep_add (k₁ k₂ m x : ℕ) :
    iterStep (k₁ + k₂) m x = iterStep k₂ (m + 2 * k₁) (iterStep k₁ m x) := by
  induction k₁ generalizing m x with
  | zero => simp [iterStep]
  | succ k ih =>
    rw [Nat.succ_add, iterStep, ih]
    congr 1
    omega

lemma iterStep_eq_state {n : ℕ} {x : ℕ → ℕ}
    (hstep : ∀ j, x (j + 1) = (2 * x j + 1) % (2 * (n + j) + 3)) :
    ∀ (k j : ℕ), iterStep k (2 * (n + j) + 3) (x j) = x (j + k)
  | 0, j => by simp [iterStep]
  | k + 1, j => by
    rw [iterStep, ← hstep j]
    have hm : 2 * (n + j) + 3 + 2 = 2 * (n + (j + 1)) + 3 := by omega
    rw [hm, iterStep_eq_state hstep k (j + 1)]
    congr 1
    omega

-- This is the literal expansion of 32 successive recurrence steps.
def blocks : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | k + 1, m, x => blocks k (Nat.add m 64)
      (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2
      (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2
      (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2
      (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2
      (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2
      (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2
      (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2
      (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.mul 2
      x) 1) m)) 1) (Nat.add m 2))) 1) (Nat.add m 4))) 1) (Nat.add m 6))) 1) (Nat.add m 8))
      ) 1) (Nat.add m 10))) 1) (Nat.add m 12))) 1) (Nat.add m 14))) 1) (Nat.add m 16))
      ) 1) (Nat.add m 18))) 1) (Nat.add m 20))) 1) (Nat.add m 22))) 1) (Nat.add m 24))
      ) 1) (Nat.add m 26))) 1) (Nat.add m 28))) 1) (Nat.add m 30))) 1) (Nat.add m 32))
      ) 1) (Nat.add m 34))) 1) (Nat.add m 36))) 1) (Nat.add m 38))) 1) (Nat.add m 40))
      ) 1) (Nat.add m 42))) 1) (Nat.add m 44))) 1) (Nat.add m 46))) 1) (Nat.add m 48))
      ) 1) (Nat.add m 50))) 1) (Nat.add m 52))) 1) (Nat.add m 54))) 1) (Nat.add m 56))
      ) 1) (Nat.add m 58))) 1) (Nat.add m 60))) 1) (Nat.add m 62))

theorem blocks_eq (k m a : ℕ) : blocks k m a = iterStep (k * 32) m a := by
  induction k generalizing m a with
  | zero => rfl
  | succ k ih =>
    rw [blocks, ih, Nat.succ_mul, Nat.add_comm (k * 32), iterStep_add]
    rfl

structure Segment (k m a b : ℕ) : Prop where
  eq : blocks k m a = b

theorem chain {i j m a b c : ℕ} (h : Segment i m a b)
    (h' : Segment j (m + 64 * i) b c) : Segment (i + j) m a c := by
  constructor
  rw [blocks_eq, Nat.add_mul, iterStep_add, ← blocks_eq, ← blocks_eq, h.eq]
  rw [show 2 * (i * 32) = 64 * i by omega]
  exact h'.eq

def Hit (n a : ℕ) : Prop := ∃ k, iterStep k (2 * n + 3) a = n + k

theorem cert {n a k r b : ℕ} (h : Segment k (2 * n + 3) a b)
    (hr : iterStep r (2 * n + 3 + 64 * k) b = n + (k * 32 + r)) : Hit n a := by
  refine ⟨k * 32 + r, ?_⟩
  rw [iterStep_add, ← blocks_eq, h.eq]
  rwa [show 2 * (k * 32) = 64 * k by omega]

theorem transfer {n : ℕ} {x : ℕ → ℕ} (h : Hit n (x 0))
    (hs : ∀ j, x (j + 1) = (2 * x j + 1) % (2 * (n + j) + 3)) :
    ∃ j, x j = n + j := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k, (show iterStep k (2 * n + 3) (x 0) = x k by
    simpa using iterStep_eq_state hs k 0).symm.trans hk⟩

private def Row (n : ℕ) : Prop :=
  Hit n (2 * n) ∧ (0 < n → Hit n (2 * n - 2))

private def Cover (l u : ℕ) : Prop :=
  ∀ n, l ≤ n → n ≤ u → Row n

private theorem single {i : ℕ} (h : Row i) : Cover i i :=
  fun _ hl hu => (le_antisymm hl hu) ▸ h

private theorem join {i j k : ℕ} (h : Cover i j) (h' : Cover (j + 1) k) :
    Cover i k := by
  intro n hl hu
  by_cases hn : n ≤ j
  · exact h n hl hn
  · exact h' n (Nat.lt_of_not_le hn) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem allRows : Cover 0 150 := by
  have at_0_0 : Hit 0 0 :=
    cert (k := 0) (r := 0) (b := 0)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_1_2 : Hit 1 2 :=
    cert (k := 4) (r := 4) (b := 171)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_1_0 : Hit 1 0 :=
    cert (k := 0) (r := 2) (b := 0)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_2_4 : Hit 2 4 :=
    cert (k := 0) (r := 8) (b := 4)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_2_2 : Hit 2 2 :=
    cert (k := 0) (r := 0) (b := 2)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_3_6 : Hit 3 6 :=
    cert (k := 0) (r := 1) (b := 6)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_3_4 : Hit 3 4 :=
    cert (k := 0) (r := 4) (b := 4)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_4_8 : Hit 4 8 :=
    cert (k := 1) (r := 22) (b := 61)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_4_6 : Hit 4 6 :=
    cert (k := 2) (r := 12) (b := 29)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_5_10 : Hit 5 10 :=
    cert (k := 0) (r := 13) (b := 10)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_5_8 : Hit 5 8 :=
    cert (k := 0) (r := 10) (b := 8)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_6_12 : Hit 6 12 :=
    cert (k := 0) (r := 3) (b := 12)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_6_10 : Hit 6 10 :=
    cert (k := 700) (r := 5) (b := 17506)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_7_14 : Hit 7 14 :=
    cert (k := 434) (r := 17) (b := 2024)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_7_12 : Hit 7 12 :=
    cert (k := 0) (r := 1) (b := 12)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_8_16 : Hit 8 16 :=
    cert (k := 0) (r := 6) (b := 16)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_8_14 : Hit 8 14 :=
    cert (k := 0) (r := 16) (b := 14)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_9_18 : Hit 9 18 :=
    cert (k := 0) (r := 10) (b := 18)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_9_16 : Hit 9 16 :=
    cert (k := 18) (r := 6) (b := 302)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_10_20 : Hit 10 20 :=
    cert (k := 0) (r := 2) (b := 20)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_10_18 : Hit 10 18 :=
    cert (k := 34) (r := 23) (b := 2132)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_11_22 : Hit 11 22 :=
    cert (k := 4) (r := 6) (b := 99)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_11_20 : Hit 11 20 :=
    cert (k := 2) (r := 21) (b := 112)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_12_24 : Hit 12 24 :=
    cert (k := 78) (r := 30) (b := 2934)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_12_22 : Hit 12 22 :=
    cert (k := 44) (r := 1) (b := 710)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_13_26 : Hit 13 26 :=
    cert (k := 3) (r := 28) (b := 0)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_13_24 : Hit 13 24 :=
    cert (k := 1) (r := 30) (b := 87)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_14_28 : Hit 14 28 :=
    cert (k := 1) (r := 17) (b := 26)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_14_26 : Hit 14 26 :=
    cert (k := 0) (r := 15) (b := 26)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_15_30 : Hit 15 30 :=
    cert (k := 2) (r := 0) (b := 79)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_15_28 : Hit 15 28 :=
    cert (k := 6) (r := 29) (b := 189)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_16_32 : Hit 16 32 :=
    cert (k := 1) (r := 4) (b := 47)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_16_30 : Hit 16 30 :=
    cert (k := 0) (r := 15) (b := 30)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_17_34 : Hit 17 34 :=
    cert (k := 8) (r := 24) (b := 314)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_17_32 : Hit 17 32 :=
    cert (k := 0) (r := 25) (b := 32)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_18_36 : Hit 18 36 :=
    cert (k := 2) (r := 0) (b := 82)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_18_34 : Hit 18 34 :=
    cert (k := 0) (r := 2) (b := 34)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_19_38 : Hit 19 38 :=
    cert (k := 0) (r := 18) (b := 38)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_19_36 : Hit 19 36 :=
    cert (k := 1) (r := 3) (b := 72)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_20_40 : Hit 20 40 :=
    cert (k := 255) (r := 1) (b := 4090)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_20_38 : Hit 20 38 :=
    cert (k := 0) (r := 14) (b := 38)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_21_42 : Hit 21 42 :=
    cert (k := 0) (r := 11) (b := 42)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_21_40 : Hit 21 40 :=
    cert (k := 0) (r := 9) (b := 40)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_22_44 : Hit 22 44 :=
    cert (k := 2) (r := 18) (b := 62)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_22_42 : Hit 22 42 :=
    cert (k := 0) (r := 5) (b := 42)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_23_46 : Hit 23 46 :=
    cert (k := 1) (r := 2) (b := 70)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_23_44 : Hit 23 44 :=
    cert (k := 2) (r := 1) (b := 132)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_24_48 : Hit 24 48 :=
    cert (k := 1) (r := 28) (b := 14)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_24_46 : Hit 24 46 :=
    cert (k := 1) (r := 0) (b := 56)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_25_50 : Hit 25 50 :=
    cert (k := 0) (r := 3) (b := 50)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_25_48 : Hit 25 48 :=
    cert (k := 0) (r := 8) (b := 48)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_26_52 : Hit 26 52 :=
    cert (k := 562) (r := 14) (b := 28907)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_26_50 : Hit 26 50 :=
    cert (k := 11) (r := 22) (b := 654)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_27_54 : Hit 27 54 :=
    cert (k := 27) (r := 2) (b := 1115)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_27_52 : Hit 27 52 :=
    cert (k := 86) (r := 2) (b := 3475)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_28_56 : Hit 28 56 :=
    cert (k := 95) (r := 11) (b := 2184)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_28_54 : Hit 28 54 :=
    cert (k := 0) (r := 7) (b := 54)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_29_58 : Hit 29 58 :=
    cert (k := 1) (r := 7) (b := 23)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_29_56 : Hit 29 56 :=
    cert (k := 2) (r := 16) (b := 106)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_30_60 : Hit 30 60 :=
    cert (k := 0) (r := 16) (b := 60)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_30_58 : Hit 30 58 :=
    cert (k := 939) (r := 13) (b := 52966)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_31_62 : Hit 31 62 :=
    cert (k := 41) (r := 15) (b := 1811)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_31_60 : Hit 31 60 :=
    cert (k := 2) (r := 0) (b := 95)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_32_64 : Hit 32 64 :=
    cert (k := 2) (r := 30) (b := 37)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_32_62 : Hit 32 62 :=
    cert (k := 7) (r := 17) (b := 14)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_33_66 : Hit 33 66 :=
    cert (k := 0) (r := 15) (b := 66)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_33_64 : Hit 33 64 :=
    cert (k := 0) (r := 5) (b := 64)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_34_68 : Hit 34 68 :=
    cert (k := 0) (r := 31) (b := 68)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_34_66 : Hit 34 66 :=
    cert (k := 1) (r := 19) (b := 55)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_35_70 : Hit 35 70 :=
    cert (k := 14) (r := 19) (b := 880)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_35_68 : Hit 35 68 :=
    cert (k := 186) (r := 19) (b := 6361)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_36_72 : Hit 36 72 :=
    cert (k := 0) (r := 5) (b := 72)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_36_70 : Hit 36 70 :=
    cert (k := 3) (r := 10) (b := 164)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_37_74 : Hit 37 74 :=
    cert (k := 20) (r := 25) (b := 189)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_37_72 : Hit 37 72 :=
    cert (k := 223) (r := 15) (b := 2147)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_38_76 : Hit 38 76 :=
    cert (k := 1) (r := 3) (b := 116)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_38_74 : Hit 38 74 :=
    cert (k := 0) (r := 13) (b := 74)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_39_78 : Hit 39 78 :=
    cert (k := 4) (r := 29) (b := 216)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_39_76 : Hit 39 76 :=
    cert (k := 2) (r := 25) (b := 134)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_40_80 : Hit 40 80 :=
    cert (k := 26) (r := 13) (b := 1200)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_40_78 : Hit 40 78 :=
    cert (k := 5) (r := 11) (b := 360)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_41_82 : Hit 41 82 :=
    cert (k := 3) (r := 24) (b := 66)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_41_80 : Hit 41 80 :=
    cert (k := 0) (r := 3) (b := 80)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_42_84 : Hit 42 84 :=
    cert (k := 1) (r := 27) (b := 30)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_42_82 : Hit 42 82 :=
    cert (k := 2) (r := 7) (b := 92)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_43_86 : Hit 43 86 :=
    cert (k := 6) (r := 12) (b := 274)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_43_84 : Hit 43 84 :=
    cert (k := 6) (r := 0) (b := 235)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_44_88 : Hit 44 88 :=
    cert (k := 100) (r := 31) (b := 5294)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_44_86 : Hit 44 86 :=
    cert (k := 10) (r := 5) (b := 514)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_45_90 : Hit 45 90 :=
    cert (k := 2) (r := 10) (b := 99)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_45_88 : Hit 45 88 :=
    cert (k := 0) (r := 25) (b := 88)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_46_92 : Hit 46 92 :=
    cert (k := 68) (r := 21) (b := 4282)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_46_90 : Hit 46 90 :=
    cert (k := 7) (r := 9) (b := 314)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_47_94 : Hit 47 94 :=
    cert (k := 6) (r := 31) (b := 62)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_47_92 : Hit 47 92 :=
    cert (k := 0) (r := 22) (b := 92)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_48_96 : Hit 48 96 :=
    cert (k := 60) (r := 25) (b := 1600)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_48_94 : Hit 48 94 :=
    cert (k := 1) (r := 28) (b := 119)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_49_98 : Hit 49 98 :=
    cert (k := 121) (r := 30) (b := 1748)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_49_96 : Hit 49 96 :=
    cert (k := 1) (r := 2) (b := 20)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_50_100 : Hit 50 100 :=
    cert (k := 0) (r := 24) (b := 100)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_50_98 : Hit 50 98 :=
    cert (k := 0) (r := 12) (b := 98)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_51_102 : Hit 51 102 :=
    cert (k := 6) (r := 18) (b := 100)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_51_100 : Hit 51 100 :=
    cert (k := 0) (r := 15) (b := 100)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_52_104 : Hit 52 104 :=
    cert (k := 63) (r := 7) (b := 1957)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_52_102 : Hit 52 102 :=
    cert (k := 29) (r := 14) (b := 1201)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_53_106 : Hit 53 106 :=
    cert (k := 2) (r := 29) (b := 19)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_53_104 : Hit 53 104 :=
    cert (k := 34) (r := 2) (b := 285)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_54_108 : Hit 54 108 :=
    cert (k := 25) (r := 8) (b := 36)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_54_106 : Hit 54 106 :=
    cert (k := 2) (r := 21) (b := 107)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_55_110 : Hit 55 110 :=
    cert (k := 7) (r := 5) (b := 553)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_55_108 : Hit 55 108 :=
    cert (k := 0) (r := 23) (b := 108)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_56_112 : Hit 56 112 :=
    cert (k := 0) (r := 4) (b := 112)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_56_110 : Hit 56 110 :=
    cert (k := 16) (r := 31) (b := 133)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_57_114 : Hit 57 114 :=
    cert (k := 2) (r := 30) (b := 96)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_57_112 : Hit 57 112 :=
    cert (k := 14) (r := 22) (b := 582)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_58_116 : Hit 58 116 :=
    cert (k := 2) (r := 16) (b := 163)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_58_114 : Hit 58 114 :=
    cert (k := 23) (r := 8) (b := 656)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_59_118 : Hit 59 118 := by
    have at_59_118_seg0 : Segment 3125 121 118 53503 := by constructor; decide +kernel
    have at_59_118_seg1 : Segment 1845 200121 53503 120183 := by constructor; decide +kernel
    have at_59_118_seg0_total : Segment 4970 121 118 120183 :=
      (chain at_59_118_seg0 at_59_118_seg1)
    exact cert (k := 4970) (r := 18) (b := 120183)
      at_59_118_seg0_total
      (by decide +kernel)
  have at_59_116 : Hit 59 116 :=
    cert (k := 5) (r := 27) (b := 159)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_60_120 : Hit 60 120 :=
    cert (k := 25) (r := 31) (b := 935)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_60_118 : Hit 60 118 :=
    cert (k := 3) (r := 15) (b := 73)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_61_122 : Hit 61 122 :=
    cert (k := 0) (r := 16) (b := 122)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_61_120 : Hit 61 120 :=
    cert (k := 4) (r := 17) (b := 337)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_62_124 : Hit 62 124 :=
    cert (k := 4) (r := 5) (b := 245)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_62_122 : Hit 62 122 :=
    cert (k := 1478) (r := 6) (b := 34780)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_63_126 : Hit 63 126 :=
    cert (k := 0) (r := 18) (b := 126)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_63_124 : Hit 63 124 :=
    cert (k := 32) (r := 13) (b := 1569)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_64_128 : Hit 64 128 :=
    cert (k := 1) (r := 20) (b := 83)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_64_126 : Hit 64 126 :=
    cert (k := 171) (r := 6) (b := 10643)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_65_130 : Hit 65 130 :=
    cert (k := 0) (r := 29) (b := 130)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_65_128 : Hit 65 128 :=
    cert (k := 9) (r := 8) (b := 528)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_66_132 : Hit 66 132 :=
    cert (k := 529) (r := 9) (b := 22074)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_66_130 : Hit 66 130 :=
    cert (k := 3) (r := 25) (b := 176)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_67_134 : Hit 67 134 :=
    cert (k := 5) (r := 7) (b := 233)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_67_132 : Hit 67 132 :=
    cert (k := 7) (r := 7) (b := 6)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_68_136 : Hit 68 136 :=
    cert (k := 30) (r := 26) (b := 839)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_68_134 : Hit 68 134 :=
    cert (k := 17) (r := 8) (b := 535)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_69_138 : Hit 69 138 :=
    cert (k := 2) (r := 1) (b := 201)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_69_136 : Hit 69 136 :=
    cert (k := 19) (r := 27) (b := 818)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_70_140 : Hit 70 140 :=
    cert (k := 22) (r := 13) (b := 891)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_70_138 : Hit 70 138 :=
    cert (k := 8) (r := 8) (b := 137)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_71_142 : Hit 71 142 :=
    cert (k := 14) (r := 0) (b := 519)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_71_140 : Hit 71 140 :=
    cert (k := 50) (r := 1) (b := 2508)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_72_144 : Hit 72 144 :=
    cert (k := 0) (r := 28) (b := 144)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_72_142 : Hit 72 142 :=
    cert (k := 1) (r := 11) (b := 105)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_73_146 : Hit 73 146 :=
    cert (k := 16) (r := 3) (b := 1100)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_73_144 : Hit 73 144 :=
    cert (k := 0) (r := 24) (b := 144)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_74_148 : Hit 74 148 :=
    cert (k := 14) (r := 24) (b := 738)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_74_146 : Hit 74 146 :=
    cert (k := 41) (r := 27) (b := 1731)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_75_150 : Hit 75 150 :=
    cert (k := 2) (r := 28) (b := 45)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_75_148 : Hit 75 148 :=
    cert (k := 0) (r := 12) (b := 148)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_76_152 : Hit 76 152 :=
    cert (k := 188) (r := 17) (b := 5084)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_76_150 : Hit 76 150 :=
    cert (k := 1) (r := 10) (b := 44)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_77_154 : Hit 77 154 :=
    cert (k := 1057) (r := 18) (b := 45391)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_77_152 : Hit 77 152 :=
    cert (k := 0) (r := 9) (b := 152)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_78_156 : Hit 78 156 :=
    cert (k := 355) (r := 21) (b := 7113)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_78_154 : Hit 78 154 :=
    cert (k := 0) (r := 21) (b := 154)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_79_158 : Hit 79 158 :=
    cert (k := 5) (r := 1) (b := 360)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_79_156 : Hit 79 156 :=
    cert (k := 2) (r := 21) (b := 91)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_80_160 : Hit 80 160 :=
    cert (k := 1) (r := 29) (b := 32)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_80_158 : Hit 80 158 :=
    cert (k := 1) (r := 23) (b := 27)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_81_162 : Hit 81 162 :=
    cert (k := 14) (r := 9) (b := 368)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_81_160 : Hit 81 160 :=
    cert (k := 334) (r := 15) (b := 6292)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_82_164 : Hit 82 164 :=
    cert (k := 7) (r := 14) (b := 599)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_82_162 : Hit 82 162 :=
    cert (k := 9) (r := 20) (b := 62)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_83_166 : Hit 83 166 :=
    cert (k := 12) (r := 26) (b := 629)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_83_164 : Hit 83 164 :=
    cert (k := 40) (r := 0) (b := 1363)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_84_168 : Hit 84 168 :=
    cert (k := 449) (r := 31) (b := 20675)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_84_166 : Hit 84 166 :=
    cert (k := 11) (r := 21) (b := 1)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_85_170 : Hit 85 170 :=
    cert (k := 3) (r := 12) (b := 155)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_85_168 : Hit 85 168 :=
    cert (k := 8) (r := 0) (b := 341)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_86_172 : Hit 86 172 :=
    cert (k := 22) (r := 26) (b := 256)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_86_170 : Hit 86 170 :=
    cert (k := 2) (r := 3) (b := 246)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_87_174 : Hit 87 174 :=
    cert (k := 1) (r := 6) (b := 190)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_87_172 : Hit 87 172 :=
    cert (k := 7) (r := 29) (b := 144)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_88_176 : Hit 88 176 :=
    cert (k := 0) (r := 26) (b := 176)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_88_174 : Hit 88 174 :=
    cert (k := 0) (r := 4) (b := 174)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_89_178 : Hit 89 178 :=
    cert (k := 1) (r := 9) (b := 188)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_89_176 : Hit 89 176 :=
    cert (k := 12) (r := 6) (b := 481)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_90_180 : Hit 90 180 :=
    cert (k := 2) (r := 0) (b := 154)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_90_178 : Hit 90 178 :=
    cert (k := 3) (r := 3) (b := 117)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_91_182 : Hit 91 182 :=
    cert (k := 2) (r := 11) (b := 244)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_91_180 : Hit 91 180 :=
    cert (k := 7) (r := 30) (b := 311)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_92_184 : Hit 92 184 :=
    cert (k := 1304) (r := 4) (b := 18297)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_92_182 : Hit 92 182 :=
    cert (k := 23) (r := 8) (b := 152)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_93_186 : Hit 93 186 :=
    cert (k := 5) (r := 5) (b := 151)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_93_184 : Hit 93 184 :=
    cert (k := 0) (r := 29) (b := 184)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_94_188 : Hit 94 188 :=
    cert (k := 124) (r := 26) (b := 4312)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_94_186 : Hit 94 186 :=
    cert (k := 5) (r := 15) (b := 213)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_95_190 : Hit 95 190 :=
    cert (k := 0) (r := 7) (b := 190)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_95_188 : Hit 95 188 :=
    cert (k := 0) (r := 8) (b := 188)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_96_192 : Hit 96 192 :=
    cert (k := 5) (r := 25) (b := 290)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_96_190 : Hit 96 190 :=
    cert (k := 520) (r := 6) (b := 32168)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_97_194 : Hit 97 194 :=
    cert (k := 7) (r := 4) (b := 423)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_97_192 : Hit 97 192 :=
    cert (k := 15) (r := 19) (b := 130)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_98_196 : Hit 98 196 :=
    cert (k := 47) (r := 27) (b := 2083)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_98_194 : Hit 98 194 := by
    have at_98_194_seg0 : Segment 3125 199 194 113574 := by constructor; decide +kernel
    have at_98_194_seg1 : Segment 3125 200199 113574 154371 := by constructor; decide +kernel
    have at_98_194_seg2 : Segment 737 400199 154371 223682 := by constructor; decide +kernel
    have at_98_194_seg0_total : Segment 6987 199 194 223682 :=
      (chain at_98_194_seg0 (chain at_98_194_seg1 at_98_194_seg2))
    exact cert (k := 6987) (r := 0) (b := 223682)
      at_98_194_seg0_total
      (by decide +kernel)
  have at_99_198 : Hit 99 198 :=
    cert (k := 120) (r := 6) (b := 7697)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_99_196 : Hit 99 196 :=
    cert (k := 18) (r := 10) (b := 891)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_100_200 : Hit 100 200 :=
    cert (k := 0) (r := 12) (b := 200)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_100_198 : Hit 100 198 :=
    cert (k := 203) (r := 20) (b := 10643)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_101_202 : Hit 101 202 :=
    cert (k := 953) (r := 18) (b := 51794)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_101_200 : Hit 101 200 :=
    cert (k := 38) (r := 20) (b := 302)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_102_204 : Hit 102 204 :=
    cert (k := 56) (r := 4) (b := 355)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_102_202 : Hit 102 202 :=
    cert (k := 4) (r := 20) (b := 395)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_103_206 : Hit 103 206 :=
    cert (k := 21) (r := 13) (b := 104)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_103_204 : Hit 103 204 :=
    cert (k := 1) (r := 5) (b := 133)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_104_208 : Hit 104 208 :=
    cert (k := 7) (r := 4) (b := 639)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_104_206 : Hit 104 206 :=
    cert (k := 47) (r := 9) (b := 1349)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_105_210 : Hit 105 210 :=
    cert (k := 4) (r := 22) (b := 449)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_105_208 : Hit 105 208 :=
    cert (k := 2) (r := 1) (b := 255)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_106_212 : Hit 106 212 :=
    cert (k := 8) (r := 0) (b := 362)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_106_210 : Hit 106 210 :=
    cert (k := 2) (r := 11) (b := 224)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_107_214 : Hit 107 214 := by
    have at_107_214_seg0 : Segment 3125 217 214 119907 := by constructor; decide +kernel
    have at_107_214_seg1 : Segment 3125 200217 119907 382835 := by constructor; decide +kernel
    have at_107_214_seg2 : Segment 3125 400217 382835 574813 := by constructor; decide +kernel
    have at_107_214_seg3 : Segment 3125 600217 574813 315685 := by constructor; decide +kernel
    have at_107_214_seg4 : Segment 3125 800217 315685 603804 := by constructor; decide +kernel
    have at_107_214_seg5 : Segment 3125 1000217 603804 569355 := by constructor; decide +kernel
    have at_107_214_seg6 : Segment 3125 1200217 569355 1182612 := by constructor; decide +kernel
    have at_107_214_seg7 : Segment 3125 1400217 1182612 624535 := by constructor; decide +kernel
    have at_107_214_seg8 : Segment 3125 1600217 624535 756838 := by constructor; decide +kernel
    have at_107_214_seg9 : Segment 3125 1800217 756838 1641106 := by constructor; decide +kernel
    have at_107_214_seg10 : Segment 3125 2000217 1641106 461405 := by constructor; decide +kernel
    have at_107_214_seg11 : Segment 3125 2200217 461405 783478 := by constructor; decide +kernel
    have at_107_214_seg12 : Segment 3125 2400217 783478 1897035 := by constructor; decide +kernel
    have at_107_214_seg13 : Segment 3125 2600217 1897035 2325652 := by constructor; decide +kernel
    have at_107_214_seg14 : Segment 3125 2800217 2325652 1590095 := by constructor; decide +kernel
    have at_107_214_seg15 : Segment 3125 3000217 1590095 1917326 := by constructor; decide +kernel
    have at_107_214_seg16 : Segment 3125 3200217 1917326 693365 := by constructor; decide +kernel
    have at_107_214_seg17 : Segment 3125 3400217 693365 2643703 := by constructor; decide +kernel
    have at_107_214_seg18 : Segment 3125 3600217 2643703 1206898 := by constructor; decide +kernel
    have at_107_214_seg19 : Segment 3125 3800217 1206898 2781041 := by constructor; decide +kernel
    have at_107_214_seg20 : Segment 3125 4000217 2781041 759134 := by constructor; decide +kernel
    have at_107_214_seg21 : Segment 3125 4200217 759134 1332614 := by constructor; decide +kernel
    have at_107_214_seg22 : Segment 3125 4400217 1332614 58253 := by constructor; decide +kernel
    have at_107_214_seg23 : Segment 3125 4600217 58253 2980118 := by constructor; decide +kernel
    have at_107_214_seg24 : Segment 3125 4800217 2980118 1619227 := by constructor; decide +kernel
    have at_107_214_seg25 : Segment 3125 5000217 1619227 594748 := by constructor; decide +kernel
    have at_107_214_seg26 : Segment 3125 5200217 594748 3523841 := by constructor; decide +kernel
    have at_107_214_seg27 : Segment 3125 5400217 3523841 2605095 := by constructor; decide +kernel
    have at_107_214_seg28 : Segment 3125 5600217 2605095 1470886 := by constructor; decide +kernel
    have at_107_214_seg29 : Segment 3125 5800217 1470886 5030609 := by constructor; decide +kernel
    have at_107_214_seg30 : Segment 3125 6000217 5030609 5024307 := by constructor; decide +kernel
    have at_107_214_seg31 : Segment 3125 6200217 5024307 5092981 := by constructor; decide +kernel
    have at_107_214_seg32 : Segment 3125 6400217 5092981 3542602 := by constructor; decide +kernel
    have at_107_214_seg33 : Segment 3125 6600217 3542602 5269927 := by constructor; decide +kernel
    have at_107_214_seg34 : Segment 3125 6800217 5269927 6371358 := by constructor; decide +kernel
    have at_107_214_seg35 : Segment 3125 7000217 6371358 3215867 := by constructor; decide +kernel
    have at_107_214_seg36 : Segment 3125 7200217 3215867 2291225 := by constructor; decide +kernel
    have at_107_214_seg37 : Segment 3125 7400217 2291225 6564842 := by constructor; decide +kernel
    have at_107_214_seg38 : Segment 3125 7600217 6564842 7159100 := by constructor; decide +kernel
    have at_107_214_seg39 : Segment 3125 7800217 7159100 2451802 := by constructor; decide +kernel
    have at_107_214_seg40 : Segment 3125 8000217 2451802 844237 := by constructor; decide +kernel
    have at_107_214_seg41 : Segment 3125 8200217 844237 5210022 := by constructor; decide +kernel
    have at_107_214_seg42 : Segment 3125 8400217 5210022 4449603 := by constructor; decide +kernel
    have at_107_214_seg43 : Segment 3125 8600217 4449603 4988827 := by constructor; decide +kernel
    have at_107_214_seg44 : Segment 3125 8800217 4988827 3107904 := by constructor; decide +kernel
    have at_107_214_seg45 : Segment 3125 9000217 3107904 6973729 := by constructor; decide +kernel
    have at_107_214_seg46 : Segment 3125 9200217 6973729 126871 := by constructor; decide +kernel
    have at_107_214_seg47 : Segment 3125 9400217 126871 2527313 := by constructor; decide +kernel
    have at_107_214_seg48 : Segment 3125 9600217 2527313 3551610 := by constructor; decide +kernel
    have at_107_214_seg49 : Segment 3125 9800217 3551610 7524206 := by constructor; decide +kernel
    have at_107_214_seg50 : Segment 3125 10000217 7524206 5069639 := by constructor; decide +kernel
    have at_107_214_seg51 : Segment 3125 10200217 5069639 7677765 := by constructor; decide +kernel
    have at_107_214_seg52 : Segment 3125 10400217 7677765 812502 := by constructor; decide +kernel
    have at_107_214_seg53 : Segment 3125 10600217 812502 8135525 := by constructor; decide +kernel
    have at_107_214_seg54 : Segment 3125 10800217 8135525 346428 := by constructor; decide +kernel
    have at_107_214_seg55 : Segment 3125 11000217 346428 8390210 := by constructor; decide +kernel
    have at_107_214_seg56 : Segment 3125 11200217 8390210 657919 := by constructor; decide +kernel
    have at_107_214_seg57 : Segment 3125 11400217 657919 8467115 := by constructor; decide +kernel
    have at_107_214_seg58 : Segment 3125 11600217 8467115 11783200 := by constructor; decide +kernel
    have at_107_214_seg59 : Segment 3125 11800217 11783200 2724660 := by constructor; decide +kernel
    have at_107_214_seg60 : Segment 3125 12000217 2724660 7505587 := by constructor; decide +kernel
    have at_107_214_seg61 : Segment 3125 12200217 7505587 2722189 := by constructor; decide +kernel
    have at_107_214_seg62 : Segment 3125 12400217 2722189 9822523 := by constructor; decide +kernel
    have at_107_214_seg63 : Segment 3125 12600217 9822523 8314744 := by constructor; decide +kernel
    have at_107_214_seg64 : Segment 3125 12800217 8314744 9794982 := by constructor; decide +kernel
    have at_107_214_seg65 : Segment 3125 13000217 9794982 2042981 := by constructor; decide +kernel
    have at_107_214_seg66 : Segment 3125 13200217 2042981 11696252 := by constructor; decide +kernel
    have at_107_214_seg67 : Segment 3125 13400217 11696252 11296965 := by constructor; decide +kernel
    have at_107_214_seg68 : Segment 3125 13600217 11296965 1573786 := by constructor; decide +kernel
    have at_107_214_seg69 : Segment 3125 13800217 1573786 6492621 := by constructor; decide +kernel
    have at_107_214_seg70 : Segment 3125 14000217 6492621 7410898 := by constructor; decide +kernel
    have at_107_214_seg71 : Segment 3125 14200217 7410898 240068 := by constructor; decide +kernel
    have at_107_214_seg72 : Segment 3125 14400217 240068 13124906 := by constructor; decide +kernel
    have at_107_214_seg73 : Segment 3125 14600217 13124906 14015778 := by constructor; decide +kernel
    have at_107_214_seg74 : Segment 3125 14800217 14015778 11075103 := by constructor; decide +kernel
    have at_107_214_seg75 : Segment 3125 15000217 11075103 6113222 := by constructor; decide +kernel
    have at_107_214_seg76 : Segment 3125 15200217 6113222 14325450 := by constructor; decide +kernel
    have at_107_214_seg77 : Segment 3125 15400217 14325450 4784126 := by constructor; decide +kernel
    have at_107_214_seg78 : Segment 3125 15600217 4784126 934072 := by constructor; decide +kernel
    have at_107_214_seg79 : Segment 3125 15800217 934072 2863715 := by constructor; decide +kernel
    have at_107_214_seg80 : Segment 3125 16000217 2863715 1270136 := by constructor; decide +kernel
    have at_107_214_seg81 : Segment 3125 16200217 1270136 1587428 := by constructor; decide +kernel
    have at_107_214_seg82 : Segment 3125 16400217 1587428 8051193 := by constructor; decide +kernel
    have at_107_214_seg83 : Segment 3125 16600217 8051193 1710980 := by constructor; decide +kernel
    have at_107_214_seg84 : Segment 3125 16800217 1710980 1191588 := by constructor; decide +kernel
    have at_107_214_seg85 : Segment 3125 17000217 1191588 10187398 := by constructor; decide +kernel
    have at_107_214_seg86 : Segment 3125 17200217 10187398 13115712 := by constructor; decide +kernel
    have at_107_214_seg87 : Segment 3125 17400217 13115712 5239018 := by constructor; decide +kernel
    have at_107_214_seg88 : Segment 3125 17600217 5239018 16846188 := by constructor; decide +kernel
    have at_107_214_seg89 : Segment 3125 17800217 16846188 3017098 := by constructor; decide +kernel
    have at_107_214_seg90 : Segment 3125 18000217 3017098 9285836 := by constructor; decide +kernel
    have at_107_214_seg91 : Segment 3125 18200217 9285836 16012578 := by constructor; decide +kernel
    have at_107_214_seg92 : Segment 3125 18400217 16012578 18176293 := by constructor; decide +kernel
    have at_107_214_seg93 : Segment 3125 18600217 18176293 16761446 := by constructor; decide +kernel
    have at_107_214_seg94 : Segment 3125 18800217 16761446 13392785 := by constructor; decide +kernel
    have at_107_214_seg95 : Segment 3125 19000217 13392785 11409471 := by constructor; decide +kernel
    have at_107_214_seg96 : Segment 3125 19200217 11409471 8866029 := by constructor; decide +kernel
    have at_107_214_seg97 : Segment 3125 19400217 8866029 9832726 := by constructor; decide +kernel
    have at_107_214_seg98 : Segment 3125 19600217 9832726 3339884 := by constructor; decide +kernel
    have at_107_214_seg99 : Segment 3125 19800217 3339884 13325833 := by constructor; decide +kernel
    have at_107_214_seg100 : Segment 3125 20000217 13325833 5991256 := by constructor; decide +kernel
    have at_107_214_seg101 : Segment 3125 20200217 5991256 6120056 := by constructor; decide +kernel
    have at_107_214_seg102 : Segment 3125 20400217 6120056 4990927 := by constructor; decide +kernel
    have at_107_214_seg103 : Segment 3125 20600217 4990927 11773009 := by constructor; decide +kernel
    have at_107_214_seg104 : Segment 3125 20800217 11773009 7813320 := by constructor; decide +kernel
    have at_107_214_seg105 : Segment 3125 21000217 7813320 5402632 := by constructor; decide +kernel
    have at_107_214_seg106 : Segment 3125 21200217 5402632 10628409 := by constructor; decide +kernel
    have at_107_214_seg107 : Segment 3125 21400217 10628409 9207637 := by constructor; decide +kernel
    have at_107_214_seg108 : Segment 3125 21600217 9207637 20728645 := by constructor; decide +kernel
    have at_107_214_seg109 : Segment 3125 21800217 20728645 20248543 := by constructor; decide +kernel
    have at_107_214_seg110 : Segment 3125 22000217 20248543 10256820 := by constructor; decide +kernel
    have at_107_214_seg111 : Segment 3125 22200217 10256820 2119551 := by constructor; decide +kernel
    have at_107_214_seg112 : Segment 3125 22400217 2119551 12498637 := by constructor; decide +kernel
    have at_107_214_seg113 : Segment 3125 22600217 12498637 12239840 := by constructor; decide +kernel
    have at_107_214_seg114 : Segment 3125 22800217 12239840 8600293 := by constructor; decide +kernel
    have at_107_214_seg115 : Segment 3125 23000217 8600293 5720573 := by constructor; decide +kernel
    have at_107_214_seg116 : Segment 3125 23200217 5720573 4194595 := by constructor; decide +kernel
    have at_107_214_seg117 : Segment 3125 23400217 4194595 21255266 := by constructor; decide +kernel
    have at_107_214_seg118 : Segment 3125 23600217 21255266 7372101 := by constructor; decide +kernel
    have at_107_214_seg119 : Segment 3125 23800217 7372101 16054378 := by constructor; decide +kernel
    have at_107_214_seg120 : Segment 3125 24000217 16054378 7745001 := by constructor; decide +kernel
    have at_107_214_seg121 : Segment 3125 24200217 7745001 4282817 := by constructor; decide +kernel
    have at_107_214_seg122 : Segment 3125 24400217 4282817 24349120 := by constructor; decide +kernel
    have at_107_214_seg123 : Segment 3125 24600217 24349120 24251423 := by constructor; decide +kernel
    have at_107_214_seg124 : Segment 3125 24800217 24251423 11718908 := by constructor; decide +kernel
    have at_107_214_seg125 : Segment 3125 25000217 11718908 23612471 := by constructor; decide +kernel
    have at_107_214_seg126 : Segment 3125 25200217 23612471 6640197 := by constructor; decide +kernel
    have at_107_214_seg127 : Segment 3125 25400217 6640197 17647967 := by constructor; decide +kernel
    have at_107_214_seg128 : Segment 3125 25600217 17647967 14816962 := by constructor; decide +kernel
    have at_107_214_seg129 : Segment 3125 25800217 14816962 20578551 := by constructor; decide +kernel
    have at_107_214_seg130 : Segment 3125 26000217 20578551 21408811 := by constructor; decide +kernel
    have at_107_214_seg131 : Segment 3125 26200217 21408811 24997833 := by constructor; decide +kernel
    have at_107_214_seg132 : Segment 3125 26400217 24997833 18973827 := by constructor; decide +kernel
    have at_107_214_seg133 : Segment 3125 26600217 18973827 11169200 := by constructor; decide +kernel
    have at_107_214_seg134 : Segment 3125 26800217 11169200 13059048 := by constructor; decide +kernel
    have at_107_214_seg135 : Segment 3125 27000217 13059048 27019344 := by constructor; decide +kernel
    have at_107_214_seg136 : Segment 3125 27200217 27019344 944728 := by constructor; decide +kernel
    have at_107_214_seg137 : Segment 3125 27400217 944728 2930336 := by constructor; decide +kernel
    have at_107_214_seg138 : Segment 3125 27600217 2930336 26802374 := by constructor; decide +kernel
    have at_107_214_seg139 : Segment 3125 27800217 26802374 13252407 := by constructor; decide +kernel
    have at_107_214_seg140 : Segment 3125 28000217 13252407 629507 := by constructor; decide +kernel
    have at_107_214_seg141 : Segment 3125 28200217 629507 21536083 := by constructor; decide +kernel
    have at_107_214_seg142 : Segment 3125 28400217 21536083 17943091 := by constructor; decide +kernel
    have at_107_214_seg143 : Segment 3125 28600217 17943091 20827006 := by constructor; decide +kernel
    have at_107_214_seg144 : Segment 3125 28800217 20827006 24215566 := by constructor; decide +kernel
    have at_107_214_seg145 : Segment 3125 29000217 24215566 22675813 := by constructor; decide +kernel
    have at_107_214_seg146 : Segment 3125 29200217 22675813 11013150 := by constructor; decide +kernel
    have at_107_214_seg147 : Segment 3125 29400217 11013150 16922871 := by constructor; decide +kernel
    have at_107_214_seg148 : Segment 3125 29600217 16922871 15517923 := by constructor; decide +kernel
    have at_107_214_seg149 : Segment 3125 29800217 15517923 15721989 := by constructor; decide +kernel
    have at_107_214_seg150 : Segment 3125 30000217 15721989 7006737 := by constructor; decide +kernel
    have at_107_214_seg151 : Segment 3125 30200217 7006737 12227277 := by constructor; decide +kernel
    have at_107_214_seg152 : Segment 3125 30400217 12227277 101899 := by constructor; decide +kernel
    have at_107_214_seg153 : Segment 3125 30600217 101899 11678622 := by constructor; decide +kernel
    have at_107_214_seg154 : Segment 3125 30800217 11678622 7112060 := by constructor; decide +kernel
    have at_107_214_seg155 : Segment 3125 31000217 7112060 23106353 := by constructor; decide +kernel
    have at_107_214_seg156 : Segment 3125 31200217 23106353 27228077 := by constructor; decide +kernel
    have at_107_214_seg157 : Segment 3125 31400217 27228077 25178906 := by constructor; decide +kernel
    have at_107_214_seg158 : Segment 3125 31600217 25178906 1059987 := by constructor; decide +kernel
    have at_107_214_seg159 : Segment 3125 31800217 1059987 13346057 := by constructor; decide +kernel
    have at_107_214_seg160 : Segment 3125 32000217 13346057 2144545 := by constructor; decide +kernel
    have at_107_214_seg161 : Segment 3125 32200217 2144545 16014126 := by constructor; decide +kernel
    have at_107_214_seg162 : Segment 3125 32400217 16014126 18884229 := by constructor; decide +kernel
    have at_107_214_seg163 : Segment 3125 32600217 18884229 10688375 := by constructor; decide +kernel
    have at_107_214_seg164 : Segment 3125 32800217 10688375 29458259 := by constructor; decide +kernel
    have at_107_214_seg165 : Segment 3125 33000217 29458259 1146782 := by constructor; decide +kernel
    have at_107_214_seg166 : Segment 3125 33200217 1146782 29945089 := by constructor; decide +kernel
    have at_107_214_seg167 : Segment 3125 33400217 29945089 28850876 := by constructor; decide +kernel
    have at_107_214_seg168 : Segment 3125 33600217 28850876 2354929 := by constructor; decide +kernel
    have at_107_214_seg169 : Segment 3125 33800217 2354929 22472247 := by constructor; decide +kernel
    have at_107_214_seg170 : Segment 3125 34000217 22472247 1436065 := by constructor; decide +kernel
    have at_107_214_seg171 : Segment 3125 34200217 1436065 19311910 := by constructor; decide +kernel
    have at_107_214_seg172 : Segment 3125 34400217 19311910 1220103 := by constructor; decide +kernel
    have at_107_214_seg173 : Segment 3125 34600217 1220103 7376631 := by constructor; decide +kernel
    have at_107_214_seg174 : Segment 3125 34800217 7376631 21542279 := by constructor; decide +kernel
    have at_107_214_seg175 : Segment 3125 35000217 21542279 943721 := by constructor; decide +kernel
    have at_107_214_seg176 : Segment 3125 35200217 943721 23573403 := by constructor; decide +kernel
    have at_107_214_seg177 : Segment 3125 35400217 23573403 30078777 := by constructor; decide +kernel
    have at_107_214_seg178 : Segment 3125 35600217 30078777 27955886 := by constructor; decide +kernel
    have at_107_214_seg179 : Segment 3125 35800217 27955886 33392234 := by constructor; decide +kernel
    have at_107_214_seg180 : Segment 3125 36000217 33392234 15273391 := by constructor; decide +kernel
    have at_107_214_seg181 : Segment 3125 36200217 15273391 6051636 := by constructor; decide +kernel
    have at_107_214_seg182 : Segment 3125 36400217 6051636 17123280 := by constructor; decide +kernel
    have at_107_214_seg183 : Segment 3125 36600217 17123280 16433804 := by constructor; decide +kernel
    have at_107_214_seg184 : Segment 3125 36800217 16433804 9882229 := by constructor; decide +kernel
    have at_107_214_seg185 : Segment 3125 37000217 9882229 15598036 := by constructor; decide +kernel
    have at_107_214_seg186 : Segment 3125 37200217 15598036 35347064 := by constructor; decide +kernel
    have at_107_214_seg187 : Segment 3125 37400217 35347064 35956932 := by constructor; decide +kernel
    have at_107_214_seg188 : Segment 3125 37600217 35956932 4038182 := by constructor; decide +kernel
    have at_107_214_seg189 : Segment 3125 37800217 4038182 35329180 := by constructor; decide +kernel
    have at_107_214_seg190 : Segment 3125 38000217 35329180 2415897 := by constructor; decide +kernel
    have at_107_214_seg191 : Segment 3125 38200217 2415897 31643902 := by constructor; decide +kernel
    have at_107_214_seg192 : Segment 3125 38400217 31643902 12572941 := by constructor; decide +kernel
    have at_107_214_seg193 : Segment 3125 38600217 12572941 17768586 := by constructor; decide +kernel
    have at_107_214_seg194 : Segment 3125 38800217 17768586 12000415 := by constructor; decide +kernel
    have at_107_214_seg195 : Segment 3125 39000217 12000415 4998877 := by constructor; decide +kernel
    have at_107_214_seg196 : Segment 3125 39200217 4998877 15466809 := by constructor; decide +kernel
    have at_107_214_seg197 : Segment 3125 39400217 15466809 38839165 := by constructor; decide +kernel
    have at_107_214_seg198 : Segment 3125 39600217 38839165 11747035 := by constructor; decide +kernel
    have at_107_214_seg199 : Segment 3125 39800217 11747035 12009529 := by constructor; decide +kernel
    have at_107_214_seg200 : Segment 3125 40000217 12009529 6399463 := by constructor; decide +kernel
    have at_107_214_seg201 : Segment 3125 40200217 6399463 37103470 := by constructor; decide +kernel
    have at_107_214_seg202 : Segment 3125 40400217 37103470 10669608 := by constructor; decide +kernel
    have at_107_214_seg203 : Segment 3125 40600217 10669608 28437776 := by constructor; decide +kernel
    have at_107_214_seg204 : Segment 3125 40800217 28437776 15329297 := by constructor; decide +kernel
    have at_107_214_seg205 : Segment 3125 41000217 15329297 30314684 := by constructor; decide +kernel
    have at_107_214_seg206 : Segment 3125 41200217 30314684 11218827 := by constructor; decide +kernel
    have at_107_214_seg207 : Segment 3125 41400217 11218827 33491316 := by constructor; decide +kernel
    have at_107_214_seg208 : Segment 3125 41600217 33491316 23312388 := by constructor; decide +kernel
    have at_107_214_seg209 : Segment 3125 41800217 23312388 2175905 := by constructor; decide +kernel
    have at_107_214_seg210 : Segment 3125 42000217 2175905 8107536 := by constructor; decide +kernel
    have at_107_214_seg211 : Segment 3125 42200217 8107536 38894855 := by constructor; decide +kernel
    have at_107_214_seg212 : Segment 3125 42400217 38894855 39101052 := by constructor; decide +kernel
    have at_107_214_seg213 : Segment 3125 42600217 39101052 26587688 := by constructor; decide +kernel
    have at_107_214_seg214 : Segment 3125 42800217 26587688 8366455 := by constructor; decide +kernel
    have at_107_214_seg215 : Segment 3125 43000217 8366455 9225084 := by constructor; decide +kernel
    have at_107_214_seg216 : Segment 3125 43200217 9225084 38510756 := by constructor; decide +kernel
    have at_107_214_seg217 : Segment 3125 43400217 38510756 25951499 := by constructor; decide +kernel
    have at_107_214_seg218 : Segment 3125 43600217 25951499 30314007 := by constructor; decide +kernel
    have at_107_214_seg219 : Segment 3125 43800217 30314007 2947168 := by constructor; decide +kernel
    have at_107_214_seg220 : Segment 3125 44000217 2947168 13789379 := by constructor; decide +kernel
    have at_107_214_seg221 : Segment 3125 44200217 13789379 3011815 := by constructor; decide +kernel
    have at_107_214_seg222 : Segment 3125 44400217 3011815 67253 := by constructor; decide +kernel
    have at_107_214_seg223 : Segment 3125 44600217 67253 533231 := by constructor; decide +kernel
    have at_107_214_seg224 : Segment 3125 44800217 533231 27452166 := by constructor; decide +kernel
    have at_107_214_seg225 : Segment 3125 45000217 27452166 43958751 := by constructor; decide +kernel
    have at_107_214_seg226 : Segment 3125 45200217 43958751 36787057 := by constructor; decide +kernel
    have at_107_214_seg227 : Segment 3125 45400217 36787057 31866289 := by constructor; decide +kernel
    have at_107_214_seg228 : Segment 3125 45600217 31866289 23358386 := by constructor; decide +kernel
    have at_107_214_seg229 : Segment 3125 45800217 23358386 44274842 := by constructor; decide +kernel
    have at_107_214_seg230 : Segment 3125 46000217 44274842 13152606 := by constructor; decide +kernel
    have at_107_214_seg231 : Segment 3125 46200217 13152606 36623014 := by constructor; decide +kernel
    have at_107_214_seg232 : Segment 3125 46400217 36623014 38643556 := by constructor; decide +kernel
    have at_107_214_seg233 : Segment 3125 46600217 38643556 22489366 := by constructor; decide +kernel
    have at_107_214_seg234 : Segment 3125 46800217 22489366 8569212 := by constructor; decide +kernel
    have at_107_214_seg235 : Segment 3125 47000217 8569212 38240386 := by constructor; decide +kernel
    have at_107_214_seg236 : Segment 3125 47200217 38240386 29756958 := by constructor; decide +kernel
    have at_107_214_seg237 : Segment 3125 47400217 29756958 40420948 := by constructor; decide +kernel
    have at_107_214_seg238 : Segment 3125 47600217 40420948 37994730 := by constructor; decide +kernel
    have at_107_214_seg239 : Segment 3125 47800217 37994730 33094095 := by constructor; decide +kernel
    have at_107_214_seg240 : Segment 3125 48000217 33094095 20982649 := by constructor; decide +kernel
    have at_107_214_seg241 : Segment 3125 48200217 20982649 22774726 := by constructor; decide +kernel
    have at_107_214_seg242 : Segment 3125 48400217 22774726 32826989 := by constructor; decide +kernel
    have at_107_214_seg243 : Segment 3125 48600217 32826989 27097255 := by constructor; decide +kernel
    have at_107_214_seg244 : Segment 3125 48800217 27097255 6885082 := by constructor; decide +kernel
    have at_107_214_seg245 : Segment 3125 49000217 6885082 25033935 := by constructor; decide +kernel
    have at_107_214_seg246 : Segment 3125 49200217 25033935 41879353 := by constructor; decide +kernel
    have at_107_214_seg247 : Segment 3125 49400217 41879353 23323406 := by constructor; decide +kernel
    have at_107_214_seg248 : Segment 3125 49600217 23323406 46912367 := by constructor; decide +kernel
    have at_107_214_seg249 : Segment 3125 49800217 46912367 9122431 := by constructor; decide +kernel
    have at_107_214_seg250 : Segment 3125 50000217 9122431 49722469 := by constructor; decide +kernel
    have at_107_214_seg251 : Segment 3125 50200217 49722469 24613527 := by constructor; decide +kernel
    have at_107_214_seg252 : Segment 3125 50400217 24613527 9168513 := by constructor; decide +kernel
    have at_107_214_seg253 : Segment 3125 50600217 9168513 34437033 := by constructor; decide +kernel
    have at_107_214_seg254 : Segment 3125 50800217 34437033 45219769 := by constructor; decide +kernel
    have at_107_214_seg255 : Segment 3125 51000217 45219769 12268311 := by constructor; decide +kernel
    have at_107_214_seg256 : Segment 3125 51200217 12268311 29850095 := by constructor; decide +kernel
    have at_107_214_seg257 : Segment 3125 51400217 29850095 2938622 := by constructor; decide +kernel
    have at_107_214_seg258 : Segment 3125 51600217 2938622 29677970 := by constructor; decide +kernel
    have at_107_214_seg259 : Segment 3125 51800217 29677970 21422357 := by constructor; decide +kernel
    have at_107_214_seg260 : Segment 3125 52000217 21422357 10357283 := by constructor; decide +kernel
    have at_107_214_seg261 : Segment 3125 52200217 10357283 37085560 := by constructor; decide +kernel
    have at_107_214_seg262 : Segment 3125 52400217 37085560 37197115 := by constructor; decide +kernel
    have at_107_214_seg263 : Segment 3125 52600217 37197115 7367491 := by constructor; decide +kernel
    have at_107_214_seg264 : Segment 3125 52800217 7367491 7473756 := by constructor; decide +kernel
    have at_107_214_seg265 : Segment 3125 53000217 7473756 33516115 := by constructor; decide +kernel
    have at_107_214_seg266 : Segment 3125 53200217 33516115 30946121 := by constructor; decide +kernel
    have at_107_214_seg267 : Segment 3125 53400217 30946121 26797530 := by constructor; decide +kernel
    have at_107_214_seg268 : Segment 3125 53600217 26797530 24101700 := by constructor; decide +kernel
    have at_107_214_seg269 : Segment 3125 53800217 24101700 47613865 := by constructor; decide +kernel
    have at_107_214_seg270 : Segment 3125 54000217 47613865 52736158 := by constructor; decide +kernel
    have at_107_214_seg271 : Segment 3125 54200217 52736158 24359380 := by constructor; decide +kernel
    have at_107_214_seg272 : Segment 3125 54400217 24359380 7816976 := by constructor; decide +kernel
    have at_107_214_seg273 : Segment 3125 54600217 7816976 53154903 := by constructor; decide +kernel
    have at_107_214_seg274 : Segment 3125 54800217 53154903 28070236 := by constructor; decide +kernel
    have at_107_214_seg275 : Segment 3125 55000217 28070236 27266226 := by constructor; decide +kernel
    have at_107_214_seg276 : Segment 3125 55200217 27266226 2455972 := by constructor; decide +kernel
    have at_107_214_seg277 : Segment 3125 55400217 2455972 38378298 := by constructor; decide +kernel
    have at_107_214_seg278 : Segment 3125 55600217 38378298 11721912 := by constructor; decide +kernel
    have at_107_214_seg279 : Segment 3125 55800217 11721912 37112615 := by constructor; decide +kernel
    have at_107_214_seg280 : Segment 3125 56000217 37112615 39504709 := by constructor; decide +kernel
    have at_107_214_seg281 : Segment 3125 56200217 39504709 7224713 := by constructor; decide +kernel
    have at_107_214_seg282 : Segment 3125 56400217 7224713 42860180 := by constructor; decide +kernel
    have at_107_214_seg283 : Segment 3125 56600217 42860180 44236877 := by constructor; decide +kernel
    have at_107_214_seg284 : Segment 3125 56800217 44236877 56264805 := by constructor; decide +kernel
    have at_107_214_seg285 : Segment 3125 57000217 56264805 55788911 := by constructor; decide +kernel
    have at_107_214_seg286 : Segment 3125 57200217 55788911 54254979 := by constructor; decide +kernel
    have at_107_214_seg287 : Segment 3125 57400217 54254979 50609287 := by constructor; decide +kernel
    have at_107_214_seg288 : Segment 3125 57600217 50609287 49983957 := by constructor; decide +kernel
    have at_107_214_seg289 : Segment 3125 57800217 49983957 45142087 := by constructor; decide +kernel
    have at_107_214_seg290 : Segment 3125 58000217 45142087 36828164 := by constructor; decide +kernel
    have at_107_214_seg291 : Segment 3125 58200217 36828164 32352218 := by constructor; decide +kernel
    have at_107_214_seg292 : Segment 3125 58400217 32352218 11249272 := by constructor; decide +kernel
    have at_107_214_seg293 : Segment 3125 58600217 11249272 1657767 := by constructor; decide +kernel
    have at_107_214_seg294 : Segment 3125 58800217 1657767 36597474 := by constructor; decide +kernel
    have at_107_214_seg295 : Segment 3125 59000217 36597474 15479573 := by constructor; decide +kernel
    have at_107_214_seg296 : Segment 3125 59200217 15479573 53270626 := by constructor; decide +kernel
    have at_107_214_seg297 : Segment 3125 59400217 53270626 41194586 := by constructor; decide +kernel
    have at_107_214_seg298 : Segment 3125 59600217 41194586 45420041 := by constructor; decide +kernel
    have at_107_214_seg299 : Segment 3125 59800217 45420041 11165523 := by constructor; decide +kernel
    have at_107_214_seg300 : Segment 3125 60000217 11165523 5591677 := by constructor; decide +kernel
    have at_107_214_seg301 : Segment 3125 60200217 5591677 53236131 := by constructor; decide +kernel
    have at_107_214_seg302 : Segment 3125 60400217 53236131 48054318 := by constructor; decide +kernel
    have at_107_214_seg303 : Segment 3125 60600217 48054318 52831425 := by constructor; decide +kernel
    have at_107_214_seg304 : Segment 3125 60800217 52831425 59262898 := by constructor; decide +kernel
    have at_107_214_seg305 : Segment 3125 61000217 59262898 3191068 := by constructor; decide +kernel
    have at_107_214_seg306 : Segment 3125 61200217 3191068 37726680 := by constructor; decide +kernel
    have at_107_214_seg307 : Segment 3125 61400217 37726680 19852542 := by constructor; decide +kernel
    have at_107_214_seg308 : Segment 3125 61600217 19852542 36158680 := by constructor; decide +kernel
    have at_107_214_seg309 : Segment 3125 61800217 36158680 9360192 := by constructor; decide +kernel
    have at_107_214_seg310 : Segment 3125 62000217 9360192 11193073 := by constructor; decide +kernel
    have at_107_214_seg311 : Segment 3125 62200217 11193073 12990282 := by constructor; decide +kernel
    have at_107_214_seg312 : Segment 3125 62400217 12990282 13864757 := by constructor; decide +kernel
    have at_107_214_seg313 : Segment 3125 62600217 13864757 13586082 := by constructor; decide +kernel
    have at_107_214_seg314 : Segment 3125 62800217 13586082 15493529 := by constructor; decide +kernel
    have at_107_214_seg315 : Segment 3125 63000217 15493529 28918664 := by constructor; decide +kernel
    have at_107_214_seg316 : Segment 3125 63200217 28918664 6239329 := by constructor; decide +kernel
    have at_107_214_seg317 : Segment 3125 63400217 6239329 39949538 := by constructor; decide +kernel
    have at_107_214_seg318 : Segment 3125 63600217 39949538 49866692 := by constructor; decide +kernel
    have at_107_214_seg319 : Segment 3125 63800217 49866692 55588533 := by constructor; decide +kernel
    have at_107_214_seg320 : Segment 3125 64000217 55588533 46234244 := by constructor; decide +kernel
    have at_107_214_seg321 : Segment 3125 64200217 46234244 35318674 := by constructor; decide +kernel
    have at_107_214_seg322 : Segment 3125 64400217 35318674 41836030 := by constructor; decide +kernel
    have at_107_214_seg323 : Segment 3125 64600217 41836030 25052944 := by constructor; decide +kernel
    have at_107_214_seg324 : Segment 3125 64800217 25052944 47928952 := by constructor; decide +kernel
    have at_107_214_seg325 : Segment 3125 65000217 47928952 1826434 := by constructor; decide +kernel
    have at_107_214_seg326 : Segment 3125 65200217 1826434 7868168 := by constructor; decide +kernel
    have at_107_214_seg327 : Segment 3125 65400217 7868168 45031618 := by constructor; decide +kernel
    have at_107_214_seg328 : Segment 3125 65600217 45031618 53812236 := by constructor; decide +kernel
    have at_107_214_seg329 : Segment 3125 65800217 53812236 2591703 := by constructor; decide +kernel
    have at_107_214_seg330 : Segment 3125 66000217 2591703 10030416 := by constructor; decide +kernel
    have at_107_214_seg331 : Segment 3125 66200217 10030416 62483345 := by constructor; decide +kernel
    have at_107_214_seg332 : Segment 3125 66400217 62483345 14652613 := by constructor; decide +kernel
    have at_107_214_seg333 : Segment 3125 66600217 14652613 20533951 := by constructor; decide +kernel
    have at_107_214_seg334 : Segment 3125 66800217 20533951 60719188 := by constructor; decide +kernel
    have at_107_214_seg335 : Segment 3125 67000217 60719188 9761194 := by constructor; decide +kernel
    have at_107_214_seg336 : Segment 3125 67200217 9761194 64761694 := by constructor; decide +kernel
    have at_107_214_seg337 : Segment 3125 67400217 64761694 17944927 := by constructor; decide +kernel
    have at_107_214_seg338 : Segment 3125 67600217 17944927 12195409 := by constructor; decide +kernel
    have at_107_214_seg339 : Segment 3125 67800217 12195409 58882495 := by constructor; decide +kernel
    have at_107_214_seg340 : Segment 3125 68000217 58882495 64631721 := by constructor; decide +kernel
    have at_107_214_seg341 : Segment 3125 68200217 64631721 58055331 := by constructor; decide +kernel
    have at_107_214_seg342 : Segment 3125 68400217 58055331 36725888 := by constructor; decide +kernel
    have at_107_214_seg343 : Segment 3125 68600217 36725888 18309375 := by constructor; decide +kernel
    have at_107_214_seg344 : Segment 3125 68800217 18309375 5654169 := by constructor; decide +kernel
    have at_107_214_seg345 : Segment 3125 69000217 5654169 59175042 := by constructor; decide +kernel
    have at_107_214_seg346 : Segment 3125 69200217 59175042 2349373 := by constructor; decide +kernel
    have at_107_214_seg347 : Segment 3125 69400217 2349373 27717114 := by constructor; decide +kernel
    have at_107_214_seg348 : Segment 3125 69600217 27717114 22860860 := by constructor; decide +kernel
    have at_107_214_seg349 : Segment 3125 69800217 22860860 31697097 := by constructor; decide +kernel
    have at_107_214_seg350 : Segment 3125 70000217 31697097 53452460 := by constructor; decide +kernel
    have at_107_214_seg351 : Segment 3125 70200217 53452460 15303596 := by constructor; decide +kernel
    have at_107_214_seg352 : Segment 3125 70400217 15303596 34490820 := by constructor; decide +kernel
    have at_107_214_seg353 : Segment 3125 70600217 34490820 29687912 := by constructor; decide +kernel
    have at_107_214_seg354 : Segment 3125 70800217 29687912 63260994 := by constructor; decide +kernel
    have at_107_214_seg355 : Segment 3125 71000217 63260994 11078549 := by constructor; decide +kernel
    have at_107_214_seg356 : Segment 3125 71200217 11078549 64968236 := by constructor; decide +kernel
    have at_107_214_seg357 : Segment 3125 71400217 64968236 27410651 := by constructor; decide +kernel
    have at_107_214_seg358 : Segment 3125 71600217 27410651 2620030 := by constructor; decide +kernel
    have at_107_214_seg359 : Segment 3125 71800217 2620030 66121923 := by constructor; decide +kernel
    have at_107_214_seg360 : Segment 3125 72000217 66121923 2501931 := by constructor; decide +kernel
    have at_107_214_seg361 : Segment 3125 72200217 2501931 12373248 := by constructor; decide +kernel
    have at_107_214_seg362 : Segment 3125 72400217 12373248 27232576 := by constructor; decide +kernel
    have at_107_214_seg363 : Segment 3125 72600217 27232576 67086250 := by constructor; decide +kernel
    have at_107_214_seg364 : Segment 3125 72800217 67086250 64841939 := by constructor; decide +kernel
    have at_107_214_seg365 : Segment 3125 73000217 64841939 18835807 := by constructor; decide +kernel
    have at_107_214_seg366 : Segment 3125 73200217 18835807 2007291 := by constructor; decide +kernel
    have at_107_214_seg367 : Segment 3125 73400217 2007291 30604641 := by constructor; decide +kernel
    have at_107_214_seg368 : Segment 3125 73600217 30604641 13165428 := by constructor; decide +kernel
    have at_107_214_seg369 : Segment 3125 73800217 13165428 27323977 := by constructor; decide +kernel
    have at_107_214_seg370 : Segment 3125 74000217 27323977 71167199 := by constructor; decide +kernel
    have at_107_214_seg371 : Segment 3125 74200217 71167199 50666574 := by constructor; decide +kernel
    have at_107_214_seg372 : Segment 3125 74400217 50666574 45027160 := by constructor; decide +kernel
    have at_107_214_seg373 : Segment 3125 74600217 45027160 13627193 := by constructor; decide +kernel
    have at_107_214_seg374 : Segment 3125 74800217 13627193 65818708 := by constructor; decide +kernel
    have at_107_214_seg375 : Segment 3125 75000217 65818708 55198373 := by constructor; decide +kernel
    have at_107_214_seg376 : Segment 3125 75200217 55198373 42397388 := by constructor; decide +kernel
    have at_107_214_seg377 : Segment 3125 75400217 42397388 47210968 := by constructor; decide +kernel
    have at_107_214_seg378 : Segment 3125 75600217 47210968 554509 := by constructor; decide +kernel
    have at_107_214_seg379 : Segment 3125 75800217 554509 47045418 := by constructor; decide +kernel
    have at_107_214_seg380 : Segment 3125 76000217 47045418 38587725 := by constructor; decide +kernel
    have at_107_214_seg381 : Segment 3125 76200217 38587725 20522357 := by constructor; decide +kernel
    have at_107_214_seg382 : Segment 3125 76400217 20522357 68540406 := by constructor; decide +kernel
    have at_107_214_seg383 : Segment 3125 76600217 68540406 60995615 := by constructor; decide +kernel
    have at_107_214_seg384 : Segment 3022 76800217 60995615 59098622 := by constructor; decide +kernel
    have at_107_214_seg0_total : Segment 25000 217 214 624535 :=
      (chain (chain (chain at_107_214_seg0 at_107_214_seg1) (chain at_107_214_seg2 at_107_214_seg3)) (chain (chain at_107_214_seg4 at_107_214_seg5) (chain at_107_214_seg6 at_107_214_seg7)))
    have at_107_214_seg8_total : Segment 25000 1600217 624535 1917326 :=
      (chain (chain (chain at_107_214_seg8 at_107_214_seg9) (chain at_107_214_seg10 at_107_214_seg11)) (chain (chain at_107_214_seg12 at_107_214_seg13) (chain at_107_214_seg14 at_107_214_seg15)))
    have at_107_214_seg16_total : Segment 25000 3200217 1917326 2980118 :=
      (chain (chain (chain at_107_214_seg16 at_107_214_seg17) (chain at_107_214_seg18 at_107_214_seg19)) (chain (chain at_107_214_seg20 at_107_214_seg21) (chain at_107_214_seg22 at_107_214_seg23)))
    have at_107_214_seg24_total : Segment 25000 4800217 2980118 5092981 :=
      (chain (chain (chain at_107_214_seg24 at_107_214_seg25) (chain at_107_214_seg26 at_107_214_seg27)) (chain (chain at_107_214_seg28 at_107_214_seg29) (chain at_107_214_seg30 at_107_214_seg31)))
    have at_107_214_seg32_total : Segment 25000 6400217 5092981 2451802 :=
      (chain (chain (chain at_107_214_seg32 at_107_214_seg33) (chain at_107_214_seg34 at_107_214_seg35)) (chain (chain at_107_214_seg36 at_107_214_seg37) (chain at_107_214_seg38 at_107_214_seg39)))
    have at_107_214_seg40_total : Segment 25000 8000217 2451802 2527313 :=
      (chain (chain (chain at_107_214_seg40 at_107_214_seg41) (chain at_107_214_seg42 at_107_214_seg43)) (chain (chain at_107_214_seg44 at_107_214_seg45) (chain at_107_214_seg46 at_107_214_seg47)))
    have at_107_214_seg48_total : Segment 25000 9600217 2527313 8390210 :=
      (chain (chain (chain at_107_214_seg48 at_107_214_seg49) (chain at_107_214_seg50 at_107_214_seg51)) (chain (chain at_107_214_seg52 at_107_214_seg53) (chain at_107_214_seg54 at_107_214_seg55)))
    have at_107_214_seg56_total : Segment 25000 11200217 8390210 8314744 :=
      (chain (chain (chain at_107_214_seg56 at_107_214_seg57) (chain at_107_214_seg58 at_107_214_seg59)) (chain (chain at_107_214_seg60 at_107_214_seg61) (chain at_107_214_seg62 at_107_214_seg63)))
    have at_107_214_seg64_total : Segment 25000 12800217 8314744 240068 :=
      (chain (chain (chain at_107_214_seg64 at_107_214_seg65) (chain at_107_214_seg66 at_107_214_seg67)) (chain (chain at_107_214_seg68 at_107_214_seg69) (chain at_107_214_seg70 at_107_214_seg71)))
    have at_107_214_seg72_total : Segment 25000 14400217 240068 2863715 :=
      (chain (chain (chain at_107_214_seg72 at_107_214_seg73) (chain at_107_214_seg74 at_107_214_seg75)) (chain (chain at_107_214_seg76 at_107_214_seg77) (chain at_107_214_seg78 at_107_214_seg79)))
    have at_107_214_seg80_total : Segment 25000 16000217 2863715 5239018 :=
      (chain (chain (chain at_107_214_seg80 at_107_214_seg81) (chain at_107_214_seg82 at_107_214_seg83)) (chain (chain at_107_214_seg84 at_107_214_seg85) (chain at_107_214_seg86 at_107_214_seg87)))
    have at_107_214_seg88_total : Segment 25000 17600217 5239018 11409471 :=
      (chain (chain (chain at_107_214_seg88 at_107_214_seg89) (chain at_107_214_seg90 at_107_214_seg91)) (chain (chain at_107_214_seg92 at_107_214_seg93) (chain at_107_214_seg94 at_107_214_seg95)))
    have at_107_214_seg96_total : Segment 25000 19200217 11409471 11773009 :=
      (chain (chain (chain at_107_214_seg96 at_107_214_seg97) (chain at_107_214_seg98 at_107_214_seg99)) (chain (chain at_107_214_seg100 at_107_214_seg101) (chain at_107_214_seg102 at_107_214_seg103)))
    have at_107_214_seg104_total : Segment 25000 20800217 11773009 2119551 :=
      (chain (chain (chain at_107_214_seg104 at_107_214_seg105) (chain at_107_214_seg106 at_107_214_seg107)) (chain (chain at_107_214_seg108 at_107_214_seg109) (chain at_107_214_seg110 at_107_214_seg111)))
    have at_107_214_seg112_total : Segment 25000 22400217 2119551 16054378 :=
      (chain (chain (chain at_107_214_seg112 at_107_214_seg113) (chain at_107_214_seg114 at_107_214_seg115)) (chain (chain at_107_214_seg116 at_107_214_seg117) (chain at_107_214_seg118 at_107_214_seg119)))
    have at_107_214_seg120_total : Segment 25000 24000217 16054378 17647967 :=
      (chain (chain (chain at_107_214_seg120 at_107_214_seg121) (chain at_107_214_seg122 at_107_214_seg123)) (chain (chain at_107_214_seg124 at_107_214_seg125) (chain at_107_214_seg126 at_107_214_seg127)))
    have at_107_214_seg128_total : Segment 25000 25600217 17647967 27019344 :=
      (chain (chain (chain at_107_214_seg128 at_107_214_seg129) (chain at_107_214_seg130 at_107_214_seg131)) (chain (chain at_107_214_seg132 at_107_214_seg133) (chain at_107_214_seg134 at_107_214_seg135)))
    have at_107_214_seg136_total : Segment 25000 27200217 27019344 20827006 :=
      (chain (chain (chain at_107_214_seg136 at_107_214_seg137) (chain at_107_214_seg138 at_107_214_seg139)) (chain (chain at_107_214_seg140 at_107_214_seg141) (chain at_107_214_seg142 at_107_214_seg143)))
    have at_107_214_seg144_total : Segment 25000 28800217 20827006 12227277 :=
      (chain (chain (chain at_107_214_seg144 at_107_214_seg145) (chain at_107_214_seg146 at_107_214_seg147)) (chain (chain at_107_214_seg148 at_107_214_seg149) (chain at_107_214_seg150 at_107_214_seg151)))
    have at_107_214_seg152_total : Segment 25000 30400217 12227277 13346057 :=
      (chain (chain (chain at_107_214_seg152 at_107_214_seg153) (chain at_107_214_seg154 at_107_214_seg155)) (chain (chain at_107_214_seg156 at_107_214_seg157) (chain at_107_214_seg158 at_107_214_seg159)))
    have at_107_214_seg160_total : Segment 25000 32000217 13346057 28850876 :=
      (chain (chain (chain at_107_214_seg160 at_107_214_seg161) (chain at_107_214_seg162 at_107_214_seg163)) (chain (chain at_107_214_seg164 at_107_214_seg165) (chain at_107_214_seg166 at_107_214_seg167)))
    have at_107_214_seg168_total : Segment 25000 33600217 28850876 943721 :=
      (chain (chain (chain at_107_214_seg168 at_107_214_seg169) (chain at_107_214_seg170 at_107_214_seg171)) (chain (chain at_107_214_seg172 at_107_214_seg173) (chain at_107_214_seg174 at_107_214_seg175)))
    have at_107_214_seg176_total : Segment 25000 35200217 943721 16433804 :=
      (chain (chain (chain at_107_214_seg176 at_107_214_seg177) (chain at_107_214_seg178 at_107_214_seg179)) (chain (chain at_107_214_seg180 at_107_214_seg181) (chain at_107_214_seg182 at_107_214_seg183)))
    have at_107_214_seg184_total : Segment 25000 36800217 16433804 31643902 :=
      (chain (chain (chain at_107_214_seg184 at_107_214_seg185) (chain at_107_214_seg186 at_107_214_seg187)) (chain (chain at_107_214_seg188 at_107_214_seg189) (chain at_107_214_seg190 at_107_214_seg191)))
    have at_107_214_seg192_total : Segment 25000 38400217 31643902 12009529 :=
      (chain (chain (chain at_107_214_seg192 at_107_214_seg193) (chain at_107_214_seg194 at_107_214_seg195)) (chain (chain at_107_214_seg196 at_107_214_seg197) (chain at_107_214_seg198 at_107_214_seg199)))
    have at_107_214_seg200_total : Segment 25000 40000217 12009529 33491316 :=
      (chain (chain (chain at_107_214_seg200 at_107_214_seg201) (chain at_107_214_seg202 at_107_214_seg203)) (chain (chain at_107_214_seg204 at_107_214_seg205) (chain at_107_214_seg206 at_107_214_seg207)))
    have at_107_214_seg208_total : Segment 25000 41600217 33491316 9225084 :=
      (chain (chain (chain at_107_214_seg208 at_107_214_seg209) (chain at_107_214_seg210 at_107_214_seg211)) (chain (chain at_107_214_seg212 at_107_214_seg213) (chain at_107_214_seg214 at_107_214_seg215)))
    have at_107_214_seg216_total : Segment 25000 43200217 9225084 533231 :=
      (chain (chain (chain at_107_214_seg216 at_107_214_seg217) (chain at_107_214_seg218 at_107_214_seg219)) (chain (chain at_107_214_seg220 at_107_214_seg221) (chain at_107_214_seg222 at_107_214_seg223)))
    have at_107_214_seg224_total : Segment 25000 44800217 533231 36623014 :=
      (chain (chain (chain at_107_214_seg224 at_107_214_seg225) (chain at_107_214_seg226 at_107_214_seg227)) (chain (chain at_107_214_seg228 at_107_214_seg229) (chain at_107_214_seg230 at_107_214_seg231)))
    have at_107_214_seg232_total : Segment 25000 46400217 36623014 33094095 :=
      (chain (chain (chain at_107_214_seg232 at_107_214_seg233) (chain at_107_214_seg234 at_107_214_seg235)) (chain (chain at_107_214_seg236 at_107_214_seg237) (chain at_107_214_seg238 at_107_214_seg239)))
    have at_107_214_seg240_total : Segment 25000 48000217 33094095 23323406 :=
      (chain (chain (chain at_107_214_seg240 at_107_214_seg241) (chain at_107_214_seg242 at_107_214_seg243)) (chain (chain at_107_214_seg244 at_107_214_seg245) (chain at_107_214_seg246 at_107_214_seg247)))
    have at_107_214_seg248_total : Segment 25000 49600217 23323406 12268311 :=
      (chain (chain (chain at_107_214_seg248 at_107_214_seg249) (chain at_107_214_seg250 at_107_214_seg251)) (chain (chain at_107_214_seg252 at_107_214_seg253) (chain at_107_214_seg254 at_107_214_seg255)))
    have at_107_214_seg256_total : Segment 25000 51200217 12268311 7367491 :=
      (chain (chain (chain at_107_214_seg256 at_107_214_seg257) (chain at_107_214_seg258 at_107_214_seg259)) (chain (chain at_107_214_seg260 at_107_214_seg261) (chain at_107_214_seg262 at_107_214_seg263)))
    have at_107_214_seg264_total : Segment 25000 52800217 7367491 24359380 :=
      (chain (chain (chain at_107_214_seg264 at_107_214_seg265) (chain at_107_214_seg266 at_107_214_seg267)) (chain (chain at_107_214_seg268 at_107_214_seg269) (chain at_107_214_seg270 at_107_214_seg271)))
    have at_107_214_seg272_total : Segment 25000 54400217 24359380 37112615 :=
      (chain (chain (chain at_107_214_seg272 at_107_214_seg273) (chain at_107_214_seg274 at_107_214_seg275)) (chain (chain at_107_214_seg276 at_107_214_seg277) (chain at_107_214_seg278 at_107_214_seg279)))
    have at_107_214_seg280_total : Segment 25000 56000217 37112615 50609287 :=
      (chain (chain (chain at_107_214_seg280 at_107_214_seg281) (chain at_107_214_seg282 at_107_214_seg283)) (chain (chain at_107_214_seg284 at_107_214_seg285) (chain at_107_214_seg286 at_107_214_seg287)))
    have at_107_214_seg288_total : Segment 25000 57600217 50609287 15479573 :=
      (chain (chain (chain at_107_214_seg288 at_107_214_seg289) (chain at_107_214_seg290 at_107_214_seg291)) (chain (chain at_107_214_seg292 at_107_214_seg293) (chain at_107_214_seg294 at_107_214_seg295)))
    have at_107_214_seg296_total : Segment 25000 59200217 15479573 52831425 :=
      (chain (chain (chain at_107_214_seg296 at_107_214_seg297) (chain at_107_214_seg298 at_107_214_seg299)) (chain (chain at_107_214_seg300 at_107_214_seg301) (chain at_107_214_seg302 at_107_214_seg303)))
    have at_107_214_seg304_total : Segment 25000 60800217 52831425 12990282 :=
      (chain (chain (chain at_107_214_seg304 at_107_214_seg305) (chain at_107_214_seg306 at_107_214_seg307)) (chain (chain at_107_214_seg308 at_107_214_seg309) (chain at_107_214_seg310 at_107_214_seg311)))
    have at_107_214_seg312_total : Segment 25000 62400217 12990282 55588533 :=
      (chain (chain (chain at_107_214_seg312 at_107_214_seg313) (chain at_107_214_seg314 at_107_214_seg315)) (chain (chain at_107_214_seg316 at_107_214_seg317) (chain at_107_214_seg318 at_107_214_seg319)))
    have at_107_214_seg320_total : Segment 25000 64000217 55588533 45031618 :=
      (chain (chain (chain at_107_214_seg320 at_107_214_seg321) (chain at_107_214_seg322 at_107_214_seg323)) (chain (chain at_107_214_seg324 at_107_214_seg325) (chain at_107_214_seg326 at_107_214_seg327)))
    have at_107_214_seg328_total : Segment 25000 65600217 45031618 9761194 :=
      (chain (chain (chain at_107_214_seg328 at_107_214_seg329) (chain at_107_214_seg330 at_107_214_seg331)) (chain (chain at_107_214_seg332 at_107_214_seg333) (chain at_107_214_seg334 at_107_214_seg335)))
    have at_107_214_seg336_total : Segment 25000 67200217 9761194 18309375 :=
      (chain (chain (chain at_107_214_seg336 at_107_214_seg337) (chain at_107_214_seg338 at_107_214_seg339)) (chain (chain at_107_214_seg340 at_107_214_seg341) (chain at_107_214_seg342 at_107_214_seg343)))
    have at_107_214_seg344_total : Segment 25000 68800217 18309375 15303596 :=
      (chain (chain (chain at_107_214_seg344 at_107_214_seg345) (chain at_107_214_seg346 at_107_214_seg347)) (chain (chain at_107_214_seg348 at_107_214_seg349) (chain at_107_214_seg350 at_107_214_seg351)))
    have at_107_214_seg352_total : Segment 25000 70400217 15303596 66121923 :=
      (chain (chain (chain at_107_214_seg352 at_107_214_seg353) (chain at_107_214_seg354 at_107_214_seg355)) (chain (chain at_107_214_seg356 at_107_214_seg357) (chain at_107_214_seg358 at_107_214_seg359)))
    have at_107_214_seg360_total : Segment 25000 72000217 66121923 30604641 :=
      (chain (chain (chain at_107_214_seg360 at_107_214_seg361) (chain at_107_214_seg362 at_107_214_seg363)) (chain (chain at_107_214_seg364 at_107_214_seg365) (chain at_107_214_seg366 at_107_214_seg367)))
    have at_107_214_seg368_total : Segment 25000 73600217 30604641 55198373 :=
      (chain (chain (chain at_107_214_seg368 at_107_214_seg369) (chain at_107_214_seg370 at_107_214_seg371)) (chain (chain at_107_214_seg372 at_107_214_seg373) (chain at_107_214_seg374 at_107_214_seg375)))
    have at_107_214_seg376_total : Segment 25000 75200217 55198373 60995615 :=
      (chain (chain (chain at_107_214_seg376 at_107_214_seg377) (chain at_107_214_seg378 at_107_214_seg379)) (chain (chain at_107_214_seg380 at_107_214_seg381) (chain at_107_214_seg382 at_107_214_seg383)))
    have at_107_214_seg384_total : Segment 3022 76800217 60995615 59098622 :=
      at_107_214_seg384
    exact cert (k := 1203022) (r := 8) (b := 59098622)
      (chain (chain (chain (chain (chain at_107_214_seg0_total (chain at_107_214_seg8_total at_107_214_seg16_total)) (chain at_107_214_seg24_total (chain at_107_214_seg32_total at_107_214_seg40_total))) (chain (chain at_107_214_seg48_total (chain at_107_214_seg56_total at_107_214_seg64_total)) (chain at_107_214_seg72_total (chain at_107_214_seg80_total at_107_214_seg88_total)))) (chain (chain (chain at_107_214_seg96_total (chain at_107_214_seg104_total at_107_214_seg112_total)) (chain at_107_214_seg120_total (chain at_107_214_seg128_total at_107_214_seg136_total))) (chain (chain at_107_214_seg144_total (chain at_107_214_seg152_total at_107_214_seg160_total)) (chain at_107_214_seg168_total (chain at_107_214_seg176_total at_107_214_seg184_total))))) (chain (chain (chain (chain at_107_214_seg192_total (chain at_107_214_seg200_total at_107_214_seg208_total)) (chain at_107_214_seg216_total (chain at_107_214_seg224_total at_107_214_seg232_total))) (chain (chain at_107_214_seg240_total (chain at_107_214_seg248_total at_107_214_seg256_total)) (chain at_107_214_seg264_total (chain at_107_214_seg272_total at_107_214_seg280_total)))) (chain (chain (chain at_107_214_seg288_total (chain at_107_214_seg296_total at_107_214_seg304_total)) (chain at_107_214_seg312_total (chain at_107_214_seg320_total at_107_214_seg328_total))) (chain (chain at_107_214_seg336_total (chain at_107_214_seg344_total at_107_214_seg352_total)) (chain (chain at_107_214_seg360_total at_107_214_seg368_total) (chain at_107_214_seg376_total at_107_214_seg384_total))))))
      (by decide +kernel)
  have at_107_212 : Hit 107 212 :=
    cert (k := 8) (r := 31) (b := 391)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_108_216 : Hit 108 216 :=
    cert (k := 1) (r := 10) (b := 12)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_108_214 : Hit 108 214 :=
    cert (k := 1089) (r := 9) (b := 12358)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_109_218 : Hit 109 218 :=
    cert (k := 49) (r := 14) (b := 1613)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_109_216 : Hit 109 216 :=
    cert (k := 1) (r := 19) (b := 216)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_110_220 : Hit 110 220 :=
    cert (k := 121) (r := 11) (b := 3418)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_110_218 : Hit 110 218 :=
    cert (k := 2) (r := 30) (b := 20)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_111_222 : Hit 111 222 :=
    cert (k := 219) (r := 7) (b := 12183)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_111_220 : Hit 111 220 :=
    cert (k := 0) (r := 16) (b := 220)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_112_224 : Hit 112 224 :=
    cert (k := 1) (r := 19) (b := 20)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_112_222 : Hit 112 222 :=
    cert (k := 8) (r := 29) (b := 682)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_113_226 : Hit 113 226 :=
    cert (k := 31) (r := 17) (b := 1481)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_113_224 : Hit 113 224 :=
    cert (k := 930) (r := 31) (b := 25665)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_114_228 : Hit 114 228 := by
    have at_114_228_seg0 : Segment 3125 231 228 45382 := by constructor; decide +kernel
    have at_114_228_seg1 : Segment 716 200231 45382 123026 := by constructor; decide +kernel
    have at_114_228_seg0_total : Segment 3841 231 228 123026 :=
      (chain at_114_228_seg0 at_114_228_seg1)
    exact cert (k := 3841) (r := 0) (b := 123026)
      at_114_228_seg0_total
      (by decide +kernel)
  have at_114_226 : Hit 114 226 :=
    cert (k := 141) (r := 3) (b := 2892)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_115_230 : Hit 115 230 := by
    have at_115_230_seg0 : Segment 3125 233 230 113358 := by constructor; decide +kernel
    have at_115_230_seg1 : Segment 21 200233 113358 132296 := by constructor; decide +kernel
    have at_115_230_seg0_total : Segment 3146 233 230 132296 :=
      (chain at_115_230_seg0 at_115_230_seg1)
    exact cert (k := 3146) (r := 19) (b := 132296)
      at_115_230_seg0_total
      (by decide +kernel)
  have at_115_228 : Hit 115 228 :=
    cert (k := 114) (r := 19) (b := 2401)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_116_232 : Hit 116 232 :=
    cert (k := 63) (r := 24) (b := 2406)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_116_230 : Hit 116 230 :=
    cert (k := 25) (r := 9) (b := 1213)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_117_234 : Hit 117 234 :=
    cert (k := 40) (r := 25) (b := 991)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_117_232 : Hit 117 232 :=
    cert (k := 13) (r := 17) (b := 281)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_118_236 : Hit 118 236 :=
    cert (k := 1296) (r := 7) (b := 74410)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_118_234 : Hit 118 234 :=
    cert (k := 4) (r := 26) (b := 28)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_119_238 : Hit 119 238 :=
    cert (k := 0) (r := 5) (b := 238)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_119_236 : Hit 119 236 :=
    cert (k := 26) (r := 9) (b := 1680)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_120_240 : Hit 120 240 :=
    cert (k := 3) (r := 2) (b := 163)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_120_238 : Hit 120 238 :=
    cert (k := 4) (r := 9) (b := 255)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_121_242 : Hit 121 242 :=
    cert (k := 19) (r := 17) (b := 1282)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_121_240 : Hit 121 240 :=
    cert (k := 3) (r := 12) (b := 162)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_122_244 : Hit 122 244 :=
    cert (k := 2) (r := 11) (b := 1)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_122_242 : Hit 122 242 :=
    cert (k := 2) (r := 28) (b := 148)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_123_246 : Hit 123 246 :=
    cert (k := 2) (r := 29) (b := 153)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_123_244 : Hit 123 244 :=
    cert (k := 909) (r := 21) (b := 21107)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_124_248 : Hit 124 248 :=
    cert (k := 24) (r := 26) (b := 1370)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_124_246 : Hit 124 246 :=
    cert (k := 52) (r := 7) (b := 573)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_125_250 : Hit 125 250 :=
    cert (k := 2) (r := 9) (b := 212)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_125_248 : Hit 125 248 :=
    cert (k := 0) (r := 19) (b := 248)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_126_252 : Hit 126 252 :=
    cert (k := 223) (r := 27) (b := 6646)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_126_250 : Hit 126 250 :=
    cert (k := 2) (r := 20) (b := 343)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_127_254 : Hit 127 254 :=
    cert (k := 31) (r := 13) (b := 2132)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_127_252 : Hit 127 252 :=
    cert (k := 1) (r := 13) (b := 288)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_128_256 : Hit 128 256 :=
    cert (k := 0) (r := 30) (b := 256)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_128_254 : Hit 128 254 :=
    cert (k := 0) (r := 21) (b := 254)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_129_258 : Hit 129 258 :=
    cert (k := 160) (r := 22) (b := 1220)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_129_256 : Hit 129 256 :=
    cert (k := 10) (r := 29) (b := 45)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_130_260 : Hit 130 260 :=
    cert (k := 22) (r := 27) (b := 817)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_130_258 : Hit 130 258 :=
    cert (k := 25) (r := 9) (b := 511)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_131_262 : Hit 131 262 :=
    cert (k := 2) (r := 25) (b := 69)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_131_260 : Hit 131 260 :=
    cert (k := 1) (r := 14) (b := 160)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_132_264 : Hit 132 264 :=
    cert (k := 6) (r := 5) (b := 621)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_132_262 : Hit 132 262 :=
    cert (k := 1) (r := 14) (b := 253)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_133_266 : Hit 133 266 :=
    cert (k := 41) (r := 18) (b := 1269)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_133_264 : Hit 133 264 :=
    cert (k := 1) (r := 14) (b := 27)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_134_268 : Hit 134 268 :=
    cert (k := 477) (r := 16) (b := 908)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_134_266 : Hit 134 266 :=
    cert (k := 3) (r := 26) (b := 303)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_135_270 : Hit 135 270 :=
    cert (k := 133) (r := 5) (b := 4256)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_135_268 : Hit 135 268 :=
    cert (k := 26) (r := 14) (b := 654)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_136_272 : Hit 136 272 :=
    cert (k := 7) (r := 5) (b := 56)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_136_270 : Hit 136 270 :=
    cert (k := 32) (r := 22) (b := 1641)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_137_274 : Hit 137 274 :=
    cert (k := 7) (r := 2) (b := 90)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_137_272 : Hit 137 272 :=
    cert (k := 14) (r := 13) (b := 364)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_138_276 : Hit 138 276 :=
    cert (k := 48) (r := 15) (b := 2996)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_138_274 : Hit 138 274 :=
    cert (k := 586) (r := 19) (b := 11873)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_139_278 : Hit 139 278 :=
    cert (k := 992) (r := 3) (b := 43841)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_139_276 : Hit 139 276 :=
    cert (k := 1) (r := 30) (b := 318)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_140_280 : Hit 140 280 :=
    cert (k := 0) (r := 19) (b := 280)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_140_278 : Hit 140 278 :=
    cert (k := 530) (r := 19) (b := 8261)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_141_282 : Hit 141 282 := by
    have at_141_282_seg0 : Segment 3125 285 282 7069 := by constructor; decide +kernel
    have at_141_282_seg1 : Segment 3125 200285 7069 142371 := by constructor; decide +kernel
    have at_141_282_seg2 : Segment 3125 400285 142371 112150 := by constructor; decide +kernel
    have at_141_282_seg3 : Segment 1969 600285 112150 76917 := by constructor; decide +kernel
    have at_141_282_seg0_total : Segment 11344 285 282 76917 :=
      (chain (chain at_141_282_seg0 at_141_282_seg1) (chain at_141_282_seg2 at_141_282_seg3))
    exact cert (k := 11344) (r := 19) (b := 76917)
      at_141_282_seg0_total
      (by decide +kernel)
  have at_141_280 : Hit 141 280 :=
    cert (k := 6) (r := 20) (b := 54)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_142_284 : Hit 142 284 :=
    cert (k := 6) (r := 26) (b := 172)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_142_282 : Hit 142 282 :=
    cert (k := 74) (r := 6) (b := 3100)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_143_286 : Hit 143 286 :=
    cert (k := 5) (r := 2) (b := 380)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_143_284 : Hit 143 284 :=
    cert (k := 1) (r := 7) (b := 37)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_144_288 : Hit 144 288 :=
    cert (k := 40) (r := 24) (b := 2560)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_144_286 : Hit 144 286 :=
    cert (k := 52) (r := 20) (b := 3154)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_145_290 : Hit 145 290 :=
    cert (k := 5) (r := 9) (b := 174)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_145_288 : Hit 145 288 := by
    have at_145_288_seg0 : Segment 3125 293 288 76954 := by constructor; decide +kernel
    have at_145_288_seg1 : Segment 3125 200293 76954 135036 := by constructor; decide +kernel
    have at_145_288_seg2 : Segment 3125 400293 135036 330215 := by constructor; decide +kernel
    have at_145_288_seg3 : Segment 3125 600293 330215 720327 := by constructor; decide +kernel
    have at_145_288_seg4 : Segment 3125 800293 720327 159494 := by constructor; decide +kernel
    have at_145_288_seg5 : Segment 3125 1000293 159494 1188840 := by constructor; decide +kernel
    have at_145_288_seg6 : Segment 3125 1200293 1188840 160009 := by constructor; decide +kernel
    have at_145_288_seg7 : Segment 3125 1400293 160009 319219 := by constructor; decide +kernel
    have at_145_288_seg8 : Segment 3125 1600293 319219 1652682 := by constructor; decide +kernel
    have at_145_288_seg9 : Segment 3125 1800293 1652682 531021 := by constructor; decide +kernel
    have at_145_288_seg10 : Segment 3125 2000293 531021 1698494 := by constructor; decide +kernel
    have at_145_288_seg11 : Segment 3125 2200293 1698494 459196 := by constructor; decide +kernel
    have at_145_288_seg12 : Segment 3125 2400293 459196 755528 := by constructor; decide +kernel
    have at_145_288_seg13 : Segment 3125 2600293 755528 504094 := by constructor; decide +kernel
    have at_145_288_seg14 : Segment 3125 2800293 504094 1854575 := by constructor; decide +kernel
    have at_145_288_seg15 : Segment 3125 3000293 1854575 2687581 := by constructor; decide +kernel
    have at_145_288_seg16 : Segment 3125 3200293 2687581 2602139 := by constructor; decide +kernel
    have at_145_288_seg17 : Segment 1344 3400293 2602139 3149700 := by constructor; decide +kernel
    have at_145_288_seg0_total : Segment 25000 293 288 319219 :=
      (chain (chain (chain at_145_288_seg0 at_145_288_seg1) (chain at_145_288_seg2 at_145_288_seg3)) (chain (chain at_145_288_seg4 at_145_288_seg5) (chain at_145_288_seg6 at_145_288_seg7)))
    have at_145_288_seg8_total : Segment 25000 1600293 319219 2687581 :=
      (chain (chain (chain at_145_288_seg8 at_145_288_seg9) (chain at_145_288_seg10 at_145_288_seg11)) (chain (chain at_145_288_seg12 at_145_288_seg13) (chain at_145_288_seg14 at_145_288_seg15)))
    have at_145_288_seg16_total : Segment 4469 3200293 2687581 3149700 :=
      (chain at_145_288_seg16 at_145_288_seg17)
    exact cert (k := 54469) (r := 22) (b := 3149700)
      (chain at_145_288_seg0_total (chain at_145_288_seg8_total at_145_288_seg16_total))
      (by decide +kernel)
  have at_146_292 : Hit 146 292 :=
    cert (k := 11) (r := 19) (b := 741)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_146_290 : Hit 146 290 :=
    cert (k := 1515) (r := 28) (b := 13580)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_147_294 : Hit 147 294 :=
    cert (k := 16) (r := 3) (b := 908)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_147_292 : Hit 147 292 :=
    cert (k := 283) (r := 21) (b := 5659)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_148_296 : Hit 148 296 :=
    cert (k := 9) (r := 11) (b := 411)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_148_294 : Hit 148 294 :=
    cert (k := 37) (r := 8) (b := 662)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_149_298 : Hit 149 298 :=
    cert (k := 5) (r := 3) (b := 272)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_149_296 : Hit 149 296 :=
    cert (k := 15) (r := 18) (b := 232)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_150_300 : Hit 150 300 :=
    cert (k := 13) (r := 21) (b := 226)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have at_150_298 : Hit 150 298 :=
    cert (k := 1) (r := 21) (b := 86)
      (by constructor; decide +kernel)
      (by decide +kernel)
  have row_0 : Cover 0 0 :=
    single ⟨at_0_0, fun h => False.elim (Nat.lt_irrefl 0 h)⟩
  have row_1 : Cover 1 1 :=
    single ⟨at_1_2, fun _ => at_1_0⟩
  have row_2 : Cover 2 2 :=
    single ⟨at_2_4, fun _ => at_2_2⟩
  have row_3 : Cover 3 3 :=
    single ⟨at_3_6, fun _ => at_3_4⟩
  have row_4 : Cover 4 4 :=
    single ⟨at_4_8, fun _ => at_4_6⟩
  have row_5 : Cover 5 5 :=
    single ⟨at_5_10, fun _ => at_5_8⟩
  have row_6 : Cover 6 6 :=
    single ⟨at_6_12, fun _ => at_6_10⟩
  have row_7 : Cover 7 7 :=
    single ⟨at_7_14, fun _ => at_7_12⟩
  have row_8 : Cover 8 8 :=
    single ⟨at_8_16, fun _ => at_8_14⟩
  have row_9 : Cover 9 9 :=
    single ⟨at_9_18, fun _ => at_9_16⟩
  have row_10 : Cover 10 10 :=
    single ⟨at_10_20, fun _ => at_10_18⟩
  have row_11 : Cover 11 11 :=
    single ⟨at_11_22, fun _ => at_11_20⟩
  have row_12 : Cover 12 12 :=
    single ⟨at_12_24, fun _ => at_12_22⟩
  have row_13 : Cover 13 13 :=
    single ⟨at_13_26, fun _ => at_13_24⟩
  have row_14 : Cover 14 14 :=
    single ⟨at_14_28, fun _ => at_14_26⟩
  have row_15 : Cover 15 15 :=
    single ⟨at_15_30, fun _ => at_15_28⟩
  have row_16 : Cover 16 16 :=
    single ⟨at_16_32, fun _ => at_16_30⟩
  have row_17 : Cover 17 17 :=
    single ⟨at_17_34, fun _ => at_17_32⟩
  have row_18 : Cover 18 18 :=
    single ⟨at_18_36, fun _ => at_18_34⟩
  have row_19 : Cover 19 19 :=
    single ⟨at_19_38, fun _ => at_19_36⟩
  have row_20 : Cover 20 20 :=
    single ⟨at_20_40, fun _ => at_20_38⟩
  have row_21 : Cover 21 21 :=
    single ⟨at_21_42, fun _ => at_21_40⟩
  have row_22 : Cover 22 22 :=
    single ⟨at_22_44, fun _ => at_22_42⟩
  have row_23 : Cover 23 23 :=
    single ⟨at_23_46, fun _ => at_23_44⟩
  have row_24 : Cover 24 24 :=
    single ⟨at_24_48, fun _ => at_24_46⟩
  have row_25 : Cover 25 25 :=
    single ⟨at_25_50, fun _ => at_25_48⟩
  have row_26 : Cover 26 26 :=
    single ⟨at_26_52, fun _ => at_26_50⟩
  have row_27 : Cover 27 27 :=
    single ⟨at_27_54, fun _ => at_27_52⟩
  have row_28 : Cover 28 28 :=
    single ⟨at_28_56, fun _ => at_28_54⟩
  have row_29 : Cover 29 29 :=
    single ⟨at_29_58, fun _ => at_29_56⟩
  have row_30 : Cover 30 30 :=
    single ⟨at_30_60, fun _ => at_30_58⟩
  have row_31 : Cover 31 31 :=
    single ⟨at_31_62, fun _ => at_31_60⟩
  have row_32 : Cover 32 32 :=
    single ⟨at_32_64, fun _ => at_32_62⟩
  have row_33 : Cover 33 33 :=
    single ⟨at_33_66, fun _ => at_33_64⟩
  have row_34 : Cover 34 34 :=
    single ⟨at_34_68, fun _ => at_34_66⟩
  have row_35 : Cover 35 35 :=
    single ⟨at_35_70, fun _ => at_35_68⟩
  have row_36 : Cover 36 36 :=
    single ⟨at_36_72, fun _ => at_36_70⟩
  have row_37 : Cover 37 37 :=
    single ⟨at_37_74, fun _ => at_37_72⟩
  have row_38 : Cover 38 38 :=
    single ⟨at_38_76, fun _ => at_38_74⟩
  have row_39 : Cover 39 39 :=
    single ⟨at_39_78, fun _ => at_39_76⟩
  have row_40 : Cover 40 40 :=
    single ⟨at_40_80, fun _ => at_40_78⟩
  have row_41 : Cover 41 41 :=
    single ⟨at_41_82, fun _ => at_41_80⟩
  have row_42 : Cover 42 42 :=
    single ⟨at_42_84, fun _ => at_42_82⟩
  have row_43 : Cover 43 43 :=
    single ⟨at_43_86, fun _ => at_43_84⟩
  have row_44 : Cover 44 44 :=
    single ⟨at_44_88, fun _ => at_44_86⟩
  have row_45 : Cover 45 45 :=
    single ⟨at_45_90, fun _ => at_45_88⟩
  have row_46 : Cover 46 46 :=
    single ⟨at_46_92, fun _ => at_46_90⟩
  have row_47 : Cover 47 47 :=
    single ⟨at_47_94, fun _ => at_47_92⟩
  have row_48 : Cover 48 48 :=
    single ⟨at_48_96, fun _ => at_48_94⟩
  have row_49 : Cover 49 49 :=
    single ⟨at_49_98, fun _ => at_49_96⟩
  have row_50 : Cover 50 50 :=
    single ⟨at_50_100, fun _ => at_50_98⟩
  have row_51 : Cover 51 51 :=
    single ⟨at_51_102, fun _ => at_51_100⟩
  have row_52 : Cover 52 52 :=
    single ⟨at_52_104, fun _ => at_52_102⟩
  have row_53 : Cover 53 53 :=
    single ⟨at_53_106, fun _ => at_53_104⟩
  have row_54 : Cover 54 54 :=
    single ⟨at_54_108, fun _ => at_54_106⟩
  have row_55 : Cover 55 55 :=
    single ⟨at_55_110, fun _ => at_55_108⟩
  have row_56 : Cover 56 56 :=
    single ⟨at_56_112, fun _ => at_56_110⟩
  have row_57 : Cover 57 57 :=
    single ⟨at_57_114, fun _ => at_57_112⟩
  have row_58 : Cover 58 58 :=
    single ⟨at_58_116, fun _ => at_58_114⟩
  have row_59 : Cover 59 59 :=
    single ⟨at_59_118, fun _ => at_59_116⟩
  have row_60 : Cover 60 60 :=
    single ⟨at_60_120, fun _ => at_60_118⟩
  have row_61 : Cover 61 61 :=
    single ⟨at_61_122, fun _ => at_61_120⟩
  have row_62 : Cover 62 62 :=
    single ⟨at_62_124, fun _ => at_62_122⟩
  have row_63 : Cover 63 63 :=
    single ⟨at_63_126, fun _ => at_63_124⟩
  have row_64 : Cover 64 64 :=
    single ⟨at_64_128, fun _ => at_64_126⟩
  have row_65 : Cover 65 65 :=
    single ⟨at_65_130, fun _ => at_65_128⟩
  have row_66 : Cover 66 66 :=
    single ⟨at_66_132, fun _ => at_66_130⟩
  have row_67 : Cover 67 67 :=
    single ⟨at_67_134, fun _ => at_67_132⟩
  have row_68 : Cover 68 68 :=
    single ⟨at_68_136, fun _ => at_68_134⟩
  have row_69 : Cover 69 69 :=
    single ⟨at_69_138, fun _ => at_69_136⟩
  have row_70 : Cover 70 70 :=
    single ⟨at_70_140, fun _ => at_70_138⟩
  have row_71 : Cover 71 71 :=
    single ⟨at_71_142, fun _ => at_71_140⟩
  have row_72 : Cover 72 72 :=
    single ⟨at_72_144, fun _ => at_72_142⟩
  have row_73 : Cover 73 73 :=
    single ⟨at_73_146, fun _ => at_73_144⟩
  have row_74 : Cover 74 74 :=
    single ⟨at_74_148, fun _ => at_74_146⟩
  have row_75 : Cover 75 75 :=
    single ⟨at_75_150, fun _ => at_75_148⟩
  have row_76 : Cover 76 76 :=
    single ⟨at_76_152, fun _ => at_76_150⟩
  have row_77 : Cover 77 77 :=
    single ⟨at_77_154, fun _ => at_77_152⟩
  have row_78 : Cover 78 78 :=
    single ⟨at_78_156, fun _ => at_78_154⟩
  have row_79 : Cover 79 79 :=
    single ⟨at_79_158, fun _ => at_79_156⟩
  have row_80 : Cover 80 80 :=
    single ⟨at_80_160, fun _ => at_80_158⟩
  have row_81 : Cover 81 81 :=
    single ⟨at_81_162, fun _ => at_81_160⟩
  have row_82 : Cover 82 82 :=
    single ⟨at_82_164, fun _ => at_82_162⟩
  have row_83 : Cover 83 83 :=
    single ⟨at_83_166, fun _ => at_83_164⟩
  have row_84 : Cover 84 84 :=
    single ⟨at_84_168, fun _ => at_84_166⟩
  have row_85 : Cover 85 85 :=
    single ⟨at_85_170, fun _ => at_85_168⟩
  have row_86 : Cover 86 86 :=
    single ⟨at_86_172, fun _ => at_86_170⟩
  have row_87 : Cover 87 87 :=
    single ⟨at_87_174, fun _ => at_87_172⟩
  have row_88 : Cover 88 88 :=
    single ⟨at_88_176, fun _ => at_88_174⟩
  have row_89 : Cover 89 89 :=
    single ⟨at_89_178, fun _ => at_89_176⟩
  have row_90 : Cover 90 90 :=
    single ⟨at_90_180, fun _ => at_90_178⟩
  have row_91 : Cover 91 91 :=
    single ⟨at_91_182, fun _ => at_91_180⟩
  have row_92 : Cover 92 92 :=
    single ⟨at_92_184, fun _ => at_92_182⟩
  have row_93 : Cover 93 93 :=
    single ⟨at_93_186, fun _ => at_93_184⟩
  have row_94 : Cover 94 94 :=
    single ⟨at_94_188, fun _ => at_94_186⟩
  have row_95 : Cover 95 95 :=
    single ⟨at_95_190, fun _ => at_95_188⟩
  have row_96 : Cover 96 96 :=
    single ⟨at_96_192, fun _ => at_96_190⟩
  have row_97 : Cover 97 97 :=
    single ⟨at_97_194, fun _ => at_97_192⟩
  have row_98 : Cover 98 98 :=
    single ⟨at_98_196, fun _ => at_98_194⟩
  have row_99 : Cover 99 99 :=
    single ⟨at_99_198, fun _ => at_99_196⟩
  have row_100 : Cover 100 100 :=
    single ⟨at_100_200, fun _ => at_100_198⟩
  have row_101 : Cover 101 101 :=
    single ⟨at_101_202, fun _ => at_101_200⟩
  have row_102 : Cover 102 102 :=
    single ⟨at_102_204, fun _ => at_102_202⟩
  have row_103 : Cover 103 103 :=
    single ⟨at_103_206, fun _ => at_103_204⟩
  have row_104 : Cover 104 104 :=
    single ⟨at_104_208, fun _ => at_104_206⟩
  have row_105 : Cover 105 105 :=
    single ⟨at_105_210, fun _ => at_105_208⟩
  have row_106 : Cover 106 106 :=
    single ⟨at_106_212, fun _ => at_106_210⟩
  have row_107 : Cover 107 107 :=
    single ⟨at_107_214, fun _ => at_107_212⟩
  have row_108 : Cover 108 108 :=
    single ⟨at_108_216, fun _ => at_108_214⟩
  have row_109 : Cover 109 109 :=
    single ⟨at_109_218, fun _ => at_109_216⟩
  have row_110 : Cover 110 110 :=
    single ⟨at_110_220, fun _ => at_110_218⟩
  have row_111 : Cover 111 111 :=
    single ⟨at_111_222, fun _ => at_111_220⟩
  have row_112 : Cover 112 112 :=
    single ⟨at_112_224, fun _ => at_112_222⟩
  have row_113 : Cover 113 113 :=
    single ⟨at_113_226, fun _ => at_113_224⟩
  have row_114 : Cover 114 114 :=
    single ⟨at_114_228, fun _ => at_114_226⟩
  have row_115 : Cover 115 115 :=
    single ⟨at_115_230, fun _ => at_115_228⟩
  have row_116 : Cover 116 116 :=
    single ⟨at_116_232, fun _ => at_116_230⟩
  have row_117 : Cover 117 117 :=
    single ⟨at_117_234, fun _ => at_117_232⟩
  have row_118 : Cover 118 118 :=
    single ⟨at_118_236, fun _ => at_118_234⟩
  have row_119 : Cover 119 119 :=
    single ⟨at_119_238, fun _ => at_119_236⟩
  have row_120 : Cover 120 120 :=
    single ⟨at_120_240, fun _ => at_120_238⟩
  have row_121 : Cover 121 121 :=
    single ⟨at_121_242, fun _ => at_121_240⟩
  have row_122 : Cover 122 122 :=
    single ⟨at_122_244, fun _ => at_122_242⟩
  have row_123 : Cover 123 123 :=
    single ⟨at_123_246, fun _ => at_123_244⟩
  have row_124 : Cover 124 124 :=
    single ⟨at_124_248, fun _ => at_124_246⟩
  have row_125 : Cover 125 125 :=
    single ⟨at_125_250, fun _ => at_125_248⟩
  have row_126 : Cover 126 126 :=
    single ⟨at_126_252, fun _ => at_126_250⟩
  have row_127 : Cover 127 127 :=
    single ⟨at_127_254, fun _ => at_127_252⟩
  have row_128 : Cover 128 128 :=
    single ⟨at_128_256, fun _ => at_128_254⟩
  have row_129 : Cover 129 129 :=
    single ⟨at_129_258, fun _ => at_129_256⟩
  have row_130 : Cover 130 130 :=
    single ⟨at_130_260, fun _ => at_130_258⟩
  have row_131 : Cover 131 131 :=
    single ⟨at_131_262, fun _ => at_131_260⟩
  have row_132 : Cover 132 132 :=
    single ⟨at_132_264, fun _ => at_132_262⟩
  have row_133 : Cover 133 133 :=
    single ⟨at_133_266, fun _ => at_133_264⟩
  have row_134 : Cover 134 134 :=
    single ⟨at_134_268, fun _ => at_134_266⟩
  have row_135 : Cover 135 135 :=
    single ⟨at_135_270, fun _ => at_135_268⟩
  have row_136 : Cover 136 136 :=
    single ⟨at_136_272, fun _ => at_136_270⟩
  have row_137 : Cover 137 137 :=
    single ⟨at_137_274, fun _ => at_137_272⟩
  have row_138 : Cover 138 138 :=
    single ⟨at_138_276, fun _ => at_138_274⟩
  have row_139 : Cover 139 139 :=
    single ⟨at_139_278, fun _ => at_139_276⟩
  have row_140 : Cover 140 140 :=
    single ⟨at_140_280, fun _ => at_140_278⟩
  have row_141 : Cover 141 141 :=
    single ⟨at_141_282, fun _ => at_141_280⟩
  have row_142 : Cover 142 142 :=
    single ⟨at_142_284, fun _ => at_142_282⟩
  have row_143 : Cover 143 143 :=
    single ⟨at_143_286, fun _ => at_143_284⟩
  have row_144 : Cover 144 144 :=
    single ⟨at_144_288, fun _ => at_144_286⟩
  have row_145 : Cover 145 145 :=
    single ⟨at_145_290, fun _ => at_145_288⟩
  have row_146 : Cover 146 146 :=
    single ⟨at_146_292, fun _ => at_146_290⟩
  have row_147 : Cover 147 147 :=
    single ⟨at_147_294, fun _ => at_147_292⟩
  have row_148 : Cover 148 148 :=
    single ⟨at_148_296, fun _ => at_148_294⟩
  have row_149 : Cover 149 149 :=
    single ⟨at_149_298, fun _ => at_149_296⟩
  have row_150 : Cover 150 150 :=
    single ⟨at_150_300, fun _ => at_150_298⟩
  have range_0 : Cover 0 9 :=
    (join (join (join row_0 row_1) (join row_2 (join row_3 row_4))) (join (join row_5 row_6) (join row_7 (join row_8 row_9))))
  have range_10 : Cover 10 19 :=
    (join (join (join row_10 row_11) (join row_12 (join row_13 row_14))) (join (join row_15 row_16) (join row_17 (join row_18 row_19))))
  have range_20 : Cover 20 29 :=
    (join (join (join row_20 row_21) (join row_22 (join row_23 row_24))) (join (join row_25 row_26) (join row_27 (join row_28 row_29))))
  have range_30 : Cover 30 39 :=
    (join (join (join row_30 row_31) (join row_32 (join row_33 row_34))) (join (join row_35 row_36) (join row_37 (join row_38 row_39))))
  have range_40 : Cover 40 49 :=
    (join (join (join row_40 row_41) (join row_42 (join row_43 row_44))) (join (join row_45 row_46) (join row_47 (join row_48 row_49))))
  have range_50 : Cover 50 59 :=
    (join (join (join row_50 row_51) (join row_52 (join row_53 row_54))) (join (join row_55 row_56) (join row_57 (join row_58 row_59))))
  have range_60 : Cover 60 69 :=
    (join (join (join row_60 row_61) (join row_62 (join row_63 row_64))) (join (join row_65 row_66) (join row_67 (join row_68 row_69))))
  have range_70 : Cover 70 79 :=
    (join (join (join row_70 row_71) (join row_72 (join row_73 row_74))) (join (join row_75 row_76) (join row_77 (join row_78 row_79))))
  have range_80 : Cover 80 89 :=
    (join (join (join row_80 row_81) (join row_82 (join row_83 row_84))) (join (join row_85 row_86) (join row_87 (join row_88 row_89))))
  have range_90 : Cover 90 99 :=
    (join (join (join row_90 row_91) (join row_92 (join row_93 row_94))) (join (join row_95 row_96) (join row_97 (join row_98 row_99))))
  have range_100 : Cover 100 109 :=
    (join (join (join row_100 row_101) (join row_102 (join row_103 row_104))) (join (join row_105 row_106) (join row_107 (join row_108 row_109))))
  have range_110 : Cover 110 119 :=
    (join (join (join row_110 row_111) (join row_112 (join row_113 row_114))) (join (join row_115 row_116) (join row_117 (join row_118 row_119))))
  have range_120 : Cover 120 129 :=
    (join (join (join row_120 row_121) (join row_122 (join row_123 row_124))) (join (join row_125 row_126) (join row_127 (join row_128 row_129))))
  have range_130 : Cover 130 139 :=
    (join (join (join row_130 row_131) (join row_132 (join row_133 row_134))) (join (join row_135 row_136) (join row_137 (join row_138 row_139))))
  have range_140 : Cover 140 149 :=
    (join (join (join row_140 row_141) (join row_142 (join row_143 row_144))) (join (join row_145 row_146) (join row_147 (join row_148 row_149))))
  have range_150 : Cover 150 150 :=
    row_150
  exact (join (join (join (join range_0 range_10) (join range_20 range_30)) (join (join range_40 range_50) (join range_60 range_70))) (join (join (join range_80 range_90) (join range_100 range_110)) (join (join range_120 range_130) (join range_140 range_150))))

end A356378Cert

open A356378Cert

theorem OMA.solution : OMA.R_oeis_a356378_R1_H1_R1_H1_R1.H1 := by
  intro n hn x hx hs
  have row := allRows n (Nat.zero_le n) hn
  refine transfer ?_ hs
  rcases hx with h | h
  · rw [h]
    exact row.1
  · rw [show x 0 = 2 * n - 2 by omega]
    exact row.2 (by omega)
