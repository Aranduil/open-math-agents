import OMAReductions.R_oeis_a071824_R1_H2_R1

-- Step oeis-a071824.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a071824.R1.H2.R1
-- Credit: @huurou
-- Source: proofs/oeis-a071824.R1.H1.lean (https://github.com/lefttosolve2/open-math-agents/pull/184820)
-- Credit: @AlexZander-666
-- License: Apache-2.0

open OMA.S_oeis_a071824

namespace LargestFactor10001

-- 境界付き試し割りにより、カーネル内での最小素因数計算を可能にする
private def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, k => Nat.minFacAux n k
  | fuel + 1, k =>
    if n < k * k then n else if n % k = 0 then k else trial n fuel (k + 2)

private theorem trial_eq (n fuel k : ℕ) : trial n fuel k = Nat.minFacAux n k := by
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih =>
    rw [trial, Nat.minFacAux]
    simp only [Nat.dvd_iff_mod_eq_zero, ih]

private def factor (n : ℕ) := if n % 2 = 0 then 2 else trial n 51 3

private theorem factor_eq (n : ℕ) : factor n = n.minFac := by
  simp only [factor, Nat.minFac, trial_eq, Nat.dvd_iff_mod_eq_zero]

private def largest : ℕ → ℕ → ℕ
  | 0, n => gpf n
  | fuel + 1, n =>
    if n < 2 then 0 else
      let p := factor n
      if p = n then n else max p (largest fuel (n / p))

private theorem largest_eq (fuel n : ℕ) : largest fuel n = gpf n := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    rw [largest]
    split
    · interval_cases n <;> simp [gpf]
    · rename_i h
      have hp : Nat.Prime (factor n) := factor_eq n ▸ Nat.minFac_prime (by omega)
      dsimp only
      split
      · rename_i he
        have hn : n.Prime := he ▸ hp
        simp [gpf, hn.primeFactors]
      · rw [ih]
        have hd : factor n ∣ n := factor_eq n ▸ Nat.minFac_dvd n
        have he := Nat.mul_div_cancel' hd
        have hq : n / factor n ≠ 0 := by
          intro hz
          rw [hz, Nat.mul_zero] at he
          omega
        conv_rhs => rw [← he]
        simp [gpf, Nat.primeFactors_mul hp.ne_zero hq, hp.primeFactors]

private theorem next_count (n : ℕ) :
    bSeq (n + 1) = bSeq n + (if largest 16 (n + 1) % 4 = 3 then 1 else 0) := by
  have h : insert (n + 1) (Finset.Icc 1 n) = Finset.Icc 1 (n + 1) :=
    Finset.insert_Icc_right_eq_Icc_succ (by omega : 1 ≤ n + 1)
  simp only [bSeq, ← h, Finset.filter_insert, largest_eq]
  split <;> simp_all

-- 100個単位のブロックと1000個単位のチャンクに分割してbSeq 10000をカーネル評価する
private def countBlock : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | len + 1, n, b =>
    countBlock len (n + 1) (b + if largest 16 (n + 1) % 4 = 3 then 1 else 0)

private theorem countBlock_eq (len n : ℕ) :
    countBlock len n (bSeq n) = bSeq (n + len) := by
  induction len generalizing n with
  | zero => rfl
  | succ len ih =>
    rw [countBlock, ← next_count, ih]
    congr 1
    omega

private def countChunk : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | k + 1, n, b => countChunk k (n + 100) (countBlock 100 n b)

private theorem countChunk_eq (k n : ℕ) :
    countChunk k n (bSeq n) = bSeq (n + 100 * k) := by
  induction k generalizing n with
  | zero => simp [countChunk]
  | succ k ih =>
    rw [countChunk, countBlock_eq, ih]
    congr 1
    omega

private theorem step_chunk {n b stop : ℕ} (hb : bSeq n = b)
    (hc : countChunk 10 n b = stop) : bSeq (n + 1000) = stop := by
  have h := countChunk_eq 10 n
  rw [hb, hc] at h
  exact h.symm

set_option maxHeartbeats 2000000 in
private theorem chunk_1 : countChunk 10 0 0 = 537 := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk_2 : countChunk 10 1000 537 = 1066 := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk_3 : countChunk 10 2000 1066 = 1585 := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk_4 : countChunk 10 3000 1585 = 2111 := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk_5 : countChunk 10 4000 2111 = 2625 := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk_6 : countChunk 10 5000 2625 = 3148 := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk_7 : countChunk 10 6000 3148 = 3666 := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk_8 : countChunk 10 7000 3666 = 4187 := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk_9 : countChunk 10 8000 4187 = 4697 := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk_10 : countChunk 10 9000 4697 = 5214 := by decide +kernel

private theorem bSeq_10001_ge : 5214 ≤ bSeq 10001 := by
  have h0 : bSeq 0 = 0 := by simp [bSeq]
  have h1 : bSeq 1000 = 537 := step_chunk h0 chunk_1
  have h2 : bSeq 2000 = 1066 := step_chunk h1 chunk_2
  have h3 : bSeq 3000 = 1585 := step_chunk h2 chunk_3
  have h4 : bSeq 4000 = 2111 := step_chunk h3 chunk_4
  have h5 : bSeq 5000 = 2625 := step_chunk h4 chunk_5
  have h6 : bSeq 6000 = 3148 := step_chunk h5 chunk_6
  have h7 : bSeq 7000 = 3666 := step_chunk h6 chunk_7
  have h8 : bSeq 8000 = 4187 := step_chunk h7 chunk_8
  have h9 : bSeq 9000 = 4697 := step_chunk h8 chunk_9
  have h10 : bSeq 10000 = 5214 := step_chunk h9 chunk_10
  have hnext : bSeq 10001 = bSeq 10000 + (if largest 16 10001 % 4 = 3 then 1 else 0) :=
    next_count 10000
  omega

private theorem counts_le (n : ℕ) : aSeq n + bSeq n ≤ n := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 n)
    (fun m => gpf m % 4 = 1)
  have hs : (Finset.Icc 1 n).filter (fun m => gpf m % 4 = 3) ⊆
      (Finset.Icc 1 n).filter (fun m => ¬ gpf m % 4 = 1) := by
    intro m hm
    simp only [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, by omega⟩
  unfold aSeq bSeq
  calc
    _ ≤ _ := Nat.add_le_add_left (Finset.card_le_card hs) _
    _ = n := by simpa using h

theorem target_result : OMA.R_oeis_a071824_R1_H2_R1.H1 := by
  rintro n _ rfl
  have hsqrt : Real.sqrt (10001 : ℝ) < 101 :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hb : (5214 : ℝ) ≤ (bSeq 10001 : ℝ) := by exact_mod_cast bSeq_10001_ge
  have ha : (aSeq 10001 : ℝ) + (bSeq 10001 : ℝ) ≤ (10001 : ℝ) := by
    exact_mod_cast counts_le 10001
  simp only [Nat.cast_ofNat]
  exact ⟨by linarith, by linarith⟩

end LargestFactor10001

theorem OMA.solution : OMA.R_oeis_a071824_R1_H2_R1.H1 := LargestFactor10001.target_result
