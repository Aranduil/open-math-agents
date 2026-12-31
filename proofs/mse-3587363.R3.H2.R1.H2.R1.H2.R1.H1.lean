import OMAReductions.R_mse_3587363_R3_H2_R1_H2_R1_H2_R1

-- Step mse-3587363.R3.H2.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze, GPT-6 (OpenAI Codex), proof for 601 through 1200.
-- Credit: @bigdegenenergy for R3, @walterreade for the interval splits.
-- Credit: @longvvy for n ≤ 300 and @BAIPIAOKER for the 301–600 power-gap method.
-- Credit: @qwe75983 for related square gaps, @Rahpaka and @s618392 for related prime-shift cube tests.
-- Credit: @Whiteoak789 for the related fifth-power exclusion for prime shifts.
-- Credit: @marcusbuffett and @lettucrisp for related factorial divisibility arguments in R1.
-- Credit: @perturbedmuffin for the prime-exponent reduction in R2.
-- Source: https://math.stackexchange.com/questions/3587363
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/301673
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378761
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/329269
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/30572
-- Source: https://lefttosolve.com/r/147706
-- Source: https://lefttosolve.com/r/157017
-- Source: https://lefttosolve.com/r/175003
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4d557c39d4e6cf59bd66b1ca5787f4c7c4cefce/proofs/mse-3587363.R3.H2.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4d557c39d4e6cf59bd66b1ca5787f4c7c4cefce/proofs/mse-3587363.R2.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4d557c39d4e6cf59bd66b1ca5787f4c7c4cefce/proofs/mse-3587363.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1.H1.lean
-- Source: https://lefttosolve.com/r/175905
-- Source: https://lefttosolve.com/r/175905#reductions/mse-3587363.R3.H2.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4d557c39d4e6cf59bd66b1ca5787f4c7c4cefce/reductions/mse-3587363.R3.H2.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4d557c39d4e6cf59bd66b1ca5787f4c7c4cefce/reductions/mse-3587363.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4d557c39d4e6cf59bd66b1ca5787f4c7c4cefce/reductions/mse-3587363.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4d557c39d4e6cf59bd66b1ca5787f4c7c4cefce/reductions/mse-3587363.R2.lean

/- Choose a prime exponent e dividing b. For e = 2, 3, 5, 7 a single
   pair of consecutive e-th powers brackets the open interval (n!+3,n!+n).
   For e ≥ 11, if the least prime factor p of k were at most 54 then
   p^11 would divide both n! and n!+k. But k < 1200 < 2^11.
   Hence k is prime. We exclude k^3 dividing n!+k directly when k > n/2,
   and use k^2 dividing n! for smaller k. -/

namespace FactorialBlock

-- The guesses need no convergence theorem. Only the two inequalities are used.
private def bits (x : Nat) : Nat → Nat → Nat
  | 0, lo => lo
  | r+1, lo =>
    let m := lo + 2^r
    bits x r (if 2^m ≤ x then m else lo)

private def improve (x e : Nat) : Nat → Nat → Nat
  | 0, z => z
  | r+1, z => improve x e r (((e-1)*z + x / z^(e-1))/e)

private def gap (x n e : Nat) : Bool :=
  let z := improve x e 15 (2^(bits x 14 0 / e + 1))
  decide (z^e ≤ x+3) && decide (x+n ≤ (z+1)^e)

private def scan (x start : Nat) : Nat → Bool
  | 0 => true
  | j+1 =>
    let k := start + j
    (decide ((x + k) % (k^3) ≠ 0)) && scan x start j

private def row (n : Nat) : Bool :=
  let x := n.factorial
  gap x n 2 && gap x n 3 && gap x n 5 && gap x n 7 &&
    scan x (n/2+1) (n-(n/2+1))

private def run (start : Nat) : Nat → Bool
  | 0 => true
  | i+1 => row (start+i) && run start i

private lemma gap_ne {x n e k a : ℕ} (h : gap x n e = true)
    (hk : 3 < k) (hkn : k < n) : x + k ≠ a^e := by
  unfold gap at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, hu⟩ := h
  let z := improve x e 15 (2^(bits x 14 0 / e + 1))
  rcases le_or_gt a z with ha | ha
  · have := (Nat.pow_le_pow_left ha e).trans hl
    omega
  · have := hu.trans (Nat.pow_le_pow_left (Nat.succ_le_of_lt ha) e)
    omega

private lemma scan_sound {x s len k : ℕ} (h : scan x s len = true)
    (h₀ : s ≤ k) (h₁ : k < s + len) : ¬ k^3 ∣ x+k := by
  induction len with
  | zero => omega
  | succ j ih =>
    rw [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases he : k = s+j
    · subst k
      exact fun hd => h.1 (Nat.mod_eq_zero_of_dvd hd)
    · exact ih h.2 (by omega)

private lemma run_sound {s len n : ℕ} (h : run s len = true)
    (h₀ : s ≤ n) (h₁ : n < s + len) : row n = true := by
  induction len with
  | zero => omega
  | succ j ih =>
    rw [run, Bool.and_eq_true] at h
    by_cases he : n = s+j
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

-- Each consecutive block of p integers in the factorial supplies a factor p.
private lemma factorial_power {p : ℕ} (hp : 0 < p) (e : ℕ) :
    p^e ∣ (p*e).factorial := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (Nat.mul_dvd_mul ih (Nat.dvd_factorial hp le_rfl)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private lemma exclude_large {n k a e : ℕ} (hn : 600 < n) (hn' : n ≤ 1200)
    (hk : 3 < k) (hkn : k < n) (he : 11 ≤ e)
    (hs : ¬ k^3 ∣ n.factorial + k) (ha : n.factorial + k = a^e) : False := by
  let p := k.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ k := Nat.minFac_dvd _
  have hpa : p ∣ a := hp.dvd_of_dvd_pow (n := e)
    (ha ▸ dvd_add (Nat.dvd_factorial hp.pos ((Nat.le_of_dvd (by omega) hd).trans hkn.le)) hd)
  have hpow (d : ℕ) (hde : d ≤ e) : p^d ∣ n.factorial + k := by
    rw [ha]
    exact pow_dvd_pow_of_dvd_of_le hpa hde
  have hkpow (d : ℕ) (hde : d ≤ e) (hnd : p*d ≤ n) : p^d ≤ k :=
    Nat.le_of_dvd (by omega) ((Nat.dvd_add_right
      ((factorial_power hp.pos d).trans (Nat.factorial_dvd_factorial hnd))).mp (hpow d hde))
  have hbig : 54 < p := by
    by_contra! hl
    have := (Nat.pow_le_pow_left hp.two_le 11).trans (hkpow 11 he (by omega))
    norm_num at this
    omega
  have hprime : k.Prime := by
    by_contra h
    have hh : p^2 ≤ k := Nat.minFac_sq_le_self (by omega) h
    nlinarith
  have heq : p = k := hprime.minFac_eq
  exact hs (heq ▸ hpow 3 (by omega))

private lemma row_sound {n k a b : ℕ} (hn : 600 < n) (hn' : n ≤ 1200)
    (hk : 3 < k) (hkn : k < n) (hb : 2 ≤ b) (hr : row n = true)
    (heq : n.factorial + k = a^b) : False := by
  simp only [row, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨h2,h3⟩,h5⟩,h7⟩,hscan⟩ := hr
  obtain ⟨e, he, t, ht⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  have ha : n.factorial + k = (a^t)^e := by rw [heq, ht, mul_comm e t, pow_mul]
  by_cases hel : 11 ≤ e
  · apply exclude_large hn hn' hk hkn hel _ ha
    by_cases hhalf : n/2 < k
    · exact scan_sound hscan (by omega) (by omega)
    · intro hd
      have hf : k^2 ∣ n.factorial :=
        (factorial_power (p := k) (by omega) 2).trans (Nat.factorial_dvd_factorial (by omega))
      have hk2 : k^2 ∣ k := (Nat.dvd_add_right hf).mp ((pow_dvd_pow k (by decide : 2 ≤ 3)).trans hd)
      have := Nat.le_of_dvd (by omega) hk2
      nlinarith
  have hcases : e = 2 ∨ e = 3 ∨ e = 5 ∨ e = 7 := by
    have h : ∀ i : Fin 11, i.val.Prime → i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 := by decide
    exact h ⟨e, by omega⟩ he
  rcases hcases with rfl | rfl | rfl | rfl
  · exact gap_ne h2 hk hkn ha
  · exact gap_ne h3 hk hkn ha
  · exact gap_ne h5 hk hkn ha
  · exact gap_ne h7 hk hkn ha

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem rows601 : run 601 50 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem rows651 : run 651 50 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem rows701 : run 701 50 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem rows751 : run 751 50 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem rows801 : run 801 50 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem rows851 : run 851 50 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem rows901 : run 901 50 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem rows951 : run 951 50 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem rows1001 : run 1001 50 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem rows1051 : run 1051 50 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem rows1101 : run 1101 50 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem rows1151 : run 1151 50 = true := by decide +kernel

private lemma rows {n : ℕ} (hn : 600 < n) (hu : n ≤ 1200) : row n = true := by
  by_cases h601 : n < 651
  · exact run_sound rows601 (by omega) h601
  by_cases h651 : n < 701
  · exact run_sound rows651 (by omega) h651
  by_cases h701 : n < 751
  · exact run_sound rows701 (by omega) h701
  by_cases h751 : n < 801
  · exact run_sound rows751 (by omega) h751
  by_cases h801 : n < 851
  · exact run_sound rows801 (by omega) h801
  by_cases h851 : n < 901
  · exact run_sound rows851 (by omega) h851
  by_cases h901 : n < 951
  · exact run_sound rows901 (by omega) h901
  by_cases h951 : n < 1001
  · exact run_sound rows951 (by omega) h951
  by_cases h1001 : n < 1051
  · exact run_sound rows1001 (by omega) h1001
  by_cases h1051 : n < 1101
  · exact run_sound rows1051 (by omega) h1051
  by_cases h1101 : n < 1151
  · exact run_sound rows1101 (by omega) h1101
  exact run_sound rows1151 (by omega) (by omega)

end FactorialBlock

theorem OMA.solution : OMA.R_mse_3587363_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k a b hn hu hk hb heq _
  by_contra! hkn
  exact FactorialBlock.row_sound hn hu hk hkn hb (FactorialBlock.rows hn hu) heq
