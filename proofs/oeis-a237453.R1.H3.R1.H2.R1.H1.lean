import OMAReductions.R_oeis_a237453_R1_H3_R1_H2_R1

namespace OMA_P1_a237453

private def piPacked : ℕ :=
  0x292828282828282727272727272626262625252525252524242424242423232222222222222222222221212020202020201f1f1f1f1e1e1e1e1e1e1e1e1e1e1e1e1e1e1d1d1d1d1c1c1b1b1b1b1a1a1919191918181818181818181717171717171616161615151515151514141313131312121212121211111010101010100f0f0f0f0f0f0e0e0e0e0d0d0c0c0c0c0b0b0b0b0b0b0a0a0909090909090808080807070606060605050404040403030202010000

private def witsPacked : ℕ :=
  0x20d17130203b302054702070b130b02174711020507110302022f034907110305130503022b49020507020d0b03023d11020507020702022f02050d11030503050302030502020d0b03050202031f0d1702050302020b1d490702020503020702030b07050302032f0205030b02173502070b0205022f0711030503020329020b070203021d0507024f0ba3170205030b020502110d430d051311070b020502020302130b03290311020502020302033b1d050d53020b6b05070202050202030b033b020225112b05070203290305021f07112b0b030207020305070207023553020565430243021103020305022f071f020b07050d02030b2b02030b0d050205030b021703020302131747054f02020b030203290205020207110305024903530d05020207029705024907

private def piAt (m : ℕ) : ℕ := (piPacked >>> (8 * m)) &&& 255

private def witAt (i : ℕ) : ℕ := (witsPacked >>> (8 * i)) &&& 255

private def allRange (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => P lo
  | d + 1, lo => allRange P d lo && allRange P d (lo + (1 <<< d))

private theorem allRange_spec (P : ℕ → Bool) :
    ∀ d lo k, lo ≤ k → k < lo + 2 ^ d → allRange P d lo = true → P k = true
  | 0, lo, k, h1, h2, h => by
    have : k = lo := by omega
    subst this; exact h
  | d + 1, lo, k, h1, h2, h => by
    simp only [allRange, Bool.and_eq_true, Nat.shiftLeft_eq, one_mul] at h
    by_cases hk : k < lo + 2 ^ d
    · exact allRange_spec P d lo k h1 hk h.1
    · exact allRange_spec P d (lo + 2 ^ d) k (by omega) (by rw [pow_succ'] at h2; omega) h.2

private def piStepCheck (m : ℕ) : Bool :=
  if m < 179 then
    decide (piAt (m + 1) = piAt m + if (m + 1).Prime then 1 else 0)
  else true

private theorem piStepCheck_ok : allRange piStepCheck 8 0 = true := by
  decide +kernel

private theorem primeCounting_eq_piAt :
    ∀ m : ℕ, m ≤ 179 → Nat.primeCounting m = piAt m := by
  intro m
  induction m with
  | zero =>
    intro _
    decide
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have hstep := allRange_spec piStepCheck 8 0 m (by omega) (by omega) piStepCheck_ok
    simp only [piStepCheck, show m < 179 by omega, ↓reduceIte, decide_eq_true_eq] at hstep
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
    change Nat.primeCounting m + (if (m + 1).Prime then 1 else 0) = _
    rw [hprev, hstep]

private def fact327 : ℕ := Nat.factorial 327

private theorem prime_of_gcd_fact327 {v : ℕ} (hlo : 327 < v) (hhi : v ≤ 107583)
    (hg : Nat.gcd v fact327 = 1) : v.Prime := by
  refine Nat.prime_def_le_sqrt.2 ⟨by omega, ?_⟩
  intro d hd hs hv
  have hsq : v.sqrt < 328 := Nat.sqrt_lt.mpr (by omega)
  have hdiv := Nat.dvd_gcd hv (Nat.dvd_factorial (by omega) (by omega : d ≤ 327))
  rw [show Nat.factorial 327 = fact327 from rfl, hg, Nat.dvd_one] at hdiv
  omega

private def witCheck (F i : ℕ) : Bool :=
  if i < 300 then
    let n := 301 + i
    let p := witAt i
    let v := p * n + piAt p
    decide (p ≤ 179 ∧ p.Prime ∧ 327 < v ∧ v ≤ 107583 ∧ Nat.gcd v F = 1)
  else true

private theorem witCheck_ok : allRange (witCheck fact327) 9 0 = true := by
  decide +kernel

private theorem exp_73_div_10_lt : Real.exp ((73 : ℝ) / 10) < 1505 := by
  have he : Real.exp 1 < (272 : ℝ) / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : (Real.exp ((73 : ℝ) / 10)) ^ 10 < (1505 : ℝ) ^ 10 := by
    rw [← Real.exp_nat_mul]
    have h73 : (10 : ℕ) * ((73 : ℝ) / 10) = (73 : ℕ) * (1 : ℝ) := by norm_num
    rw [h73, Real.exp_nat_mul]
    have h1 : (Real.exp 1) ^ 73 < ((272 : ℝ) / 100) ^ 73 :=
      pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by decide)
    have h2 : ((272 : ℝ) / 100) ^ 73 < (1505 : ℝ) ^ 10 := by norm_num
    exact lt_trans h1 h2
  by_contra hge
  have hge' : (1505 : ℝ) ≤ Real.exp ((73 : ℝ) / 10) := le_of_not_gt hge
  have hle : (1505 : ℝ) ^ 10 ≤ (Real.exp ((73 : ℝ) / 10)) ^ 10 :=
    pow_le_pow_left₀ (by norm_num) hge' 10
  linarith

private theorem bound_179 (n : ℕ) (hn : 300 < n) :
    (179 : ℝ) < Real.sqrt (2 * (n : ℝ)) * Real.log (5 * (n : ℝ)) := by
  have hn301 : (301 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 301 ≤ n by omega)
  have hsq : (2453 : ℝ) / 100 < Real.sqrt (2 * (n : ℝ)) := by
    have h1 : ((2453 : ℝ) / 100) ^ 2 < 2 * (n : ℝ) := by nlinarith
    have h2 : Real.sqrt (((2453 : ℝ) / 100) ^ 2) < Real.sqrt (2 * (n : ℝ)) :=
      Real.sqrt_lt_sqrt (by positivity) h1
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have hlog : (73 : ℝ) / 10 < Real.log (5 * (n : ℝ)) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact lt_of_lt_of_le exp_73_div_10_lt (by linarith)
  have hprod : ((2453 : ℝ) / 100) * ((73 : ℝ) / 10) <
      Real.sqrt (2 * (n : ℝ)) * Real.log (5 * (n : ℝ)) :=
    mul_lt_mul'' hsq hlog (by norm_num) (by norm_num)
  linarith

end OMA_P1_a237453

open OMA_P1_a237453 in
theorem OMA.solution : OMA.R_oeis_a237453_R1_H3_R1_H2_R1.H1 := by
  intro n hlo hhi
  have hok := allRange_spec (witCheck fact327) 9 0 (n - 301) (by omega) (by omega) witCheck_ok
  simp only [witCheck, show n - 301 < 300 by omega, ↓reduceIte, decide_eq_true_eq] at hok
  have hneq : 301 + (n - 301) = n := by omega
  rw [hneq] at hok
  obtain ⟨hple, hpp, hvlo, hvhi, hgcd⟩ := hok
  refine ⟨witAt (n - 301), hpp, ?_, ?_⟩
  · have hp_real : (witAt (n - 301) : ℝ) ≤ (179 : ℝ) := by exact_mod_cast hple
    exact lt_of_le_of_lt hp_real (bound_179 n hlo)
  · rw [primeCounting_eq_piAt _ hple]
    exact prime_of_gcd_fact327 hvlo hvhi hgcd
