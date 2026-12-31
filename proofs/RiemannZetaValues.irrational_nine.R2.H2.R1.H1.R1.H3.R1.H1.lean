import OMAReductions.R_RiemannZetaValues_irrational_nine_R2_H2_R1_H1_R1_H3_R1

-- Proof of RiemannZetaValues.irrational_nine.R2.H2.R1.H1.R1.H3.R1.H1 (pre-merge on PR #404782)
-- Credit: @GusEllerm
--
-- Original elementary real/natural inequality proof of LoopD.Engine.EngineScales
-- and LoopD.WorldScales (no custom tactics, no set_option).

section LoopDScalesProof

open Real Filter Fintype
open OAI.NumberTheory.Transcendence.Mobile
open OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.Transcendence.MixedTate.Kalman
open OAI.NumberTheory.Transcendence.LoopD
open OAI.NumberTheory.Transcendence.LoopD.Engine

private lemma exists_pow_le_exp (m : ℕ) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → (s : ℝ) ^ m ≤ exp (s : ℝ) := by
  have h := (isLittleO_pow_exp_atTop (n := m)).bound (show (0 : ℝ) < 1 by positivity)
  rw [Filter.eventually_atTop] at h
  obtain ⟨R, hR⟩ := h
  refine ⟨⌈max R 0⌉₊ + 1, fun s hs => ?_⟩
  have hRs : R ≤ (s : ℝ) := by
    have h1 : R ≤ max R 0 := le_max_left _ _
    have h2 : max R 0 ≤ (⌈max R 0⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈max R 0⌉₊ : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hs)
    linarith
  have hsp : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have h1 := hR (s : ℝ) hRs
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hsp _), abs_of_pos (exp_pos _)] at h1
  exact h1

private lemma two_le_exp_one : (2 : ℝ) ≤ exp 1 := by
  linarith [add_one_le_exp (1 : ℝ)]

private lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ exp (n : ℝ) := by
  calc (2 : ℝ) ^ n ≤ (exp 1) ^ n := pow_le_pow_left₀ (by positivity) two_le_exp_one n
    _ = exp (n : ℝ) := by rw [← exp_nat_mul, mul_one]

private lemma two_pow_pow_le_exp (s a : ℕ) : (2 : ℝ) ^ (s ^ a) ≤ exp ((s : ℝ) ^ a) := by
  have h := two_pow_le_exp (s ^ a)
  push_cast at h
  exact h

private lemma exp_half_le_two : exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : exp 1 < 4 := by linarith [exp_one_lt_d9]
  have hsq : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by
    rw [← exp_nat_mul]; norm_num
  nlinarith only [h1, hsq, exp_pos (1 / 2 : ℝ)]

private lemma exp_le_two_pow {x : ℝ} {n : ℕ} (h : 2 * x ≤ (n : ℝ)) : exp x ≤ (2 : ℝ) ^ n := by
  calc exp x ≤ exp ((n : ℝ) * (1 / 2)) := exp_le_exp.mpr (by linarith)
    _ = (exp (1 / 2 : ℝ)) ^ n := by rw [exp_nat_mul]
    _ ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (exp_pos _).le exp_half_le_two n

private lemma exp_le_two_pow_pow {x : ℝ} {s a : ℕ} (h : 2 * x ≤ (s : ℝ) ^ a) :
    exp x ≤ (2 : ℝ) ^ (s ^ a) := by
  apply exp_le_two_pow
  push_cast
  exact h

private lemma nat_mul_pow_le_succ {s a c : ℕ} (hc : c ≤ s) : c * s ^ a ≤ s ^ (a + 1) := by
  calc c * s ^ a ≤ s * s ^ a := Nat.mul_le_mul_right (s ^ a) hc
    _ = s ^ (a + 1) := (pow_succ' s a).symm

private lemma real_mul_pow_le_succ {s a : ℕ} {c : ℝ} (hc : c ≤ (s : ℝ)) :
    c * (s : ℝ) ^ a ≤ (s : ℝ) ^ (a + 1) := by
  calc c * (s : ℝ) ^ a ≤ (s : ℝ) * (s : ℝ) ^ a :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg s) a)
    _ = (s : ℝ) ^ (a + 1) := (pow_succ' (s : ℝ) a).symm

private lemma sq_le_exp_of_six_le {x : ℝ} (hx : 6 ≤ x) : x ^ 2 ≤ exp x := by
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ x by linarith) 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith only [hx, h]

private lemma nat_pow_le_exp_mul {p n : ℕ} :
    (p : ℝ) ^ n ≤ exp ((n : ℝ) * (p : ℝ)) := by
  calc (p : ℝ) ^ n ≤ (exp (p : ℝ)) ^ n :=
        pow_le_pow_left₀ (by positivity)
          (le_trans (by linarith) (add_one_le_exp (p : ℝ))) n
    _ = exp ((n : ℝ) * (p : ℝ)) := by rw [← exp_nat_mul]

private lemma log_two_le_one : log 2 ≤ 1 := by
  have h := log_le_log (by positivity) two_le_exp_one
  rwa [log_exp] at h

private lemma log_nat_le_self (n : ℕ) : log (n : ℝ) ≤ (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpos : (0 : ℝ) < (n : ℝ) := by positivity
    linarith [log_le_sub_one_of_pos hpos]

private lemma s4_1600_le_two_pow {s : ℕ} (hs : 10000 ≤ s) :
    (1600 : ℝ) * (s : ℝ) ^ 4 ≤ (2 : ℝ) ^ s := by
  have h6 := Real.sum_le_exp_of_nonneg (show 0 ≤ (s : ℝ) / 2 by positivity) 7
  simp [Finset.sum_range_succ, Nat.factorial] at h6
  have hsR : (10000 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hpos : (0 : ℝ) ≤ (s : ℝ) / 2 := by positivity
  have hterm : ((s : ℝ) / 2) ^ 6 / 720 ≤ exp ((s : ℝ) / 2) := by
    have h2 : 0 ≤ ((s : ℝ) / 2) ^ 2 := by positivity
    have h3 : 0 ≤ ((s : ℝ) / 2) ^ 3 := by positivity
    have h4 : 0 ≤ ((s : ℝ) / 2) ^ 4 := by positivity
    have h5 : 0 ≤ ((s : ℝ) / 2) ^ 5 := by positivity
    linarith
  have hcmp : (1600 : ℝ) * (s : ℝ) ^ 4 ≤ ((s : ℝ) / 2) ^ 6 / 720 := by
    have hs4nn : (0 : ℝ) ≤ (s : ℝ) ^ 4 := by positivity
    have hsq : (1600 * 720 * 64 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith only [hsR]
    have hmul := mul_le_mul_of_nonneg_left hsq hs4nn
    have heq : ((s : ℝ) / 2) ^ 6 / 720 = (s : ℝ) ^ 4 * (s : ℝ) ^ 2 / (720 * 64) := by ring
    linarith
  exact (hcmp.trans hterm).trans (exp_le_two_pow (by linarith))

private lemma level_ge_two_pow (s : ℕ) (p : Nat.Primes) :
    (2 : ℝ) ^ (s ^ 20000) ≤ (level s p : ℝ) := by
  rw [level, primary, digits_def, extra_def]
  push_cast
  have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.prop.two_le
  have h1 : (2 : ℝ) ^ (s ^ 20000) ≤ (p.val : ℝ) ^ (s ^ 20000) :=
    pow_le_pow_left₀ (by positivity) hp2 _
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (s ^ 5000) + 1 := by
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (s ^ 5000) := by positivity
    linarith
  calc (2 : ℝ) ^ (s ^ 20000) = (2 : ℝ) ^ (s ^ 20000) * 1 := (mul_one _).symm
    _ ≤ (p.val : ℝ) ^ (s ^ 20000) * ((2 : ℝ) ^ (s ^ 5000) + 1) :=
      mul_le_mul h1 h2 zero_le_one (by positivity)

private lemma level_le_exp {s : ℕ} {p : Nat.Primes} (hs : 10 ≤ s) (hp : p.val ≤ s) :
    (level s p : ℝ) ≤ exp ((s : ℝ) ^ 20002) := by
  rw [level, primary, digits_def, extra_def]
  push_cast
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
  have h1 : (p.val : ℝ) ^ (s ^ 20000) ≤ exp ((s : ℝ) ^ 20001) := by
    calc (p.val : ℝ) ^ (s ^ 20000) ≤ (s : ℝ) ^ (s ^ 20000) :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp) _
      _ ≤ exp (((s ^ 20000 : ℕ) : ℝ) * (s : ℝ)) := nat_pow_le_exp_mul
      _ = exp ((s : ℝ) ^ 20001) := by push_cast; rw [← pow_succ]
  have h2 : (2 : ℝ) ^ (s ^ 5000) + 1 ≤ exp ((s : ℝ) ^ 5001) := by
    have ha : (2 : ℝ) ^ (s ^ 5000) + 1 ≤ (2 : ℝ) ^ (s ^ 5000 + 1) := by
      have hpow : (2 : ℝ) ^ (s ^ 5000 + 1) = (2 : ℝ) ^ (s ^ 5000) * 2 := pow_succ 2 (s ^ 5000)
      have h1' : (1 : ℝ) ≤ (2 : ℝ) ^ (s ^ 5000) := one_le_pow₀ (by linarith)
      linarith
    calc (2 : ℝ) ^ (s ^ 5000) + 1 ≤ (2 : ℝ) ^ (s ^ 5000 + 1) := ha
      _ ≤ exp (((s ^ 5000 + 1 : ℕ) : ℝ)) := two_pow_le_exp _
      _ ≤ exp ((s : ℝ) ^ 5001) := exp_le_exp.mpr <| by
        push_cast
        have hge : (1 : ℝ) ≤ (s : ℝ) ^ 5000 := one_le_pow₀ hs1
        have hm : 2 * (s : ℝ) ^ 5000 ≤ (s : ℝ) ^ 5001 := real_mul_pow_le_succ hs2
        linarith
  calc (p.val : ℝ) ^ (s ^ 20000) * ((2 : ℝ) ^ (s ^ 5000) + 1)
      ≤ exp ((s : ℝ) ^ 20001) * exp ((s : ℝ) ^ 5001) :=
        mul_le_mul h1 h2 (by positivity) (exp_pos _).le
    _ = exp ((s : ℝ) ^ 20001 + (s : ℝ) ^ 5001) := (exp_add _ _).symm
    _ ≤ exp ((s : ℝ) ^ 20002) := exp_le_exp.mpr <| by
        have h5 : (s : ℝ) ^ 5001 ≤ (s : ℝ) ^ 20001 := pow_le_pow_right₀ hs1 (by decide)
        have hm : 2 * (s : ℝ) ^ 20001 ≤ (s : ℝ) ^ 20002 := real_mul_pow_le_succ hs2
        linarith

private lemma level_pos (s : ℕ) (p : Nat.Primes) : (0 : ℝ) < (level s p : ℝ) := by
  have h := level_ge_two_pow s p
  linarith [show (0 : ℝ) < (2 : ℝ) ^ (s ^ 20000) by positivity]

private lemma log_level_le {s : ℕ} {p : Nat.Primes} (hs : 10 ≤ s) (hp : p.val ≤ s) :
    log (level s p : ℝ) ≤ (s : ℝ) ^ 20002 := by
  have h := log_le_log (level_pos s p) (level_le_exp hs hp)
  rwa [log_exp] at h

private lemma alphabet_le_exp (s : ℕ) : (alphabet s : ℝ) ≤ exp ((s : ℝ) ^ 10000) := by
  rw [alphabet_def]; push_cast
  exact two_pow_pow_le_exp s 10000

private lemma goodPrec_le_exp {s : ℕ} {p : Nat.Primes} {B : ℝ} (hs : 10000 ≤ s) (hB : 1 ≤ B) :
    (cfg s p B).goodPrec ≤ exp ((s : ℝ) ^ 26000) * B := by
  rw [Config.goodPrec, cfg_k, cfg_ell, overhead_def]
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have h1 : (alphabet s : ℝ) ^ 1000 ≤ exp (1000 * (s : ℝ) ^ 10000) := by
    calc (alphabet s : ℝ) ^ 1000 ≤ (exp ((s : ℝ) ^ 10000)) ^ 1000 :=
          pow_le_pow_left₀ (by positivity) (alphabet_le_exp s) 1000
      _ = exp (1000 * (s : ℝ) ^ 10000) := by rw [← exp_nat_mul]; norm_num
  have h2 : 1000 * (s : ℝ) ^ 10000 + (s : ℝ) ^ 25000 ≤ (s : ℝ) ^ 26000 := by
    have ha : (1000 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1000 ≤ s by omega)
    have h10 : 1000 * (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 10001 := real_mul_pow_le_succ ha
    have h11 : (s : ℝ) ^ 10001 ≤ (s : ℝ) ^ 25000 := pow_le_pow_right₀ hs1 (by decide)
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
    have h25 : 2 * (s : ℝ) ^ 25000 ≤ (s : ℝ) ^ 25001 := real_mul_pow_le_succ hs2
    have h26 : (s : ℝ) ^ 25001 ≤ (s : ℝ) ^ 26000 := pow_le_pow_right₀ hs1 (by decide)
    linarith
  have hBnn : 0 ≤ B := by linarith
  calc (alphabet s : ℝ) ^ 1000 * (exp ((s : ℝ) ^ 25000) * B)
      = ((alphabet s : ℝ) ^ 1000 * exp ((s : ℝ) ^ 25000)) * B := by ring
    _ ≤ (exp (1000 * (s : ℝ) ^ 10000) * exp ((s : ℝ) ^ 25000)) * B :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (exp_pos _).le) hBnn
    _ = exp (1000 * (s : ℝ) ^ 10000 + (s : ℝ) ^ 25000) * B := by rw [← exp_add]
    _ ≤ exp ((s : ℝ) ^ 26000) * B :=
        mul_le_mul_of_nonneg_right (exp_le_exp.mpr h2) hBnn

private lemma world_valid {s : ℕ} (hs : 10000 ≤ s) (p : Nat.Primes) (hp : p.val ≤ s)
    (B : ℝ) (hB : 1 ≤ B) (b : Type) [Fintype b] [Nonempty b] (hb : Fintype.card b ≤ s) :
    (cfg s p B).Valid b := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
  refine ⟨Fintype.card_pos, hb, ?_, ?_, ?_, ?_⟩
  · rw [cfg_s, cfg_k, alphabet_def]; push_cast
    apply exp_le_two_pow_pow
    have h1 : (s : ℝ) ^ 1000 ≤ (s : ℝ) ^ 9999 := pow_le_pow_right₀ hs1 (by decide)
    have h2 : 2 * (s : ℝ) ^ 9999 ≤ (s : ℝ) ^ 10000 := real_mul_pow_le_succ hs2
    linarith
  · rw [cfg_s, cfg_n]
    refine le_trans ?_ (level_ge_two_pow s p)
    apply exp_le_two_pow_pow
    have h1 : (s : ℝ) ^ 250 ≤ (s : ℝ) ^ 19999 := pow_le_pow_right₀ hs1 (by decide)
    have h2 : 2 * (s : ℝ) ^ 19999 ≤ (s : ℝ) ^ 20000 := real_mul_pow_le_succ hs2
    linarith
  · rw [cfg_n, cfg_ell, overhead_def]
    refine (level_le_exp (by omega) hp).trans (exp_le_exp.mpr ?_)
    have h1 : (s : ℝ) ^ 20002 ≤ exp ((s : ℝ) ^ 25000) := by
      calc (s : ℝ) ^ 20002 ≤ (s : ℝ) ^ 25000 := pow_le_pow_right₀ hs1 (by decide)
        _ ≤ exp ((s : ℝ) ^ 25000) := le_trans (by linarith) (add_one_le_exp _)
    exact h1.trans (le_mul_of_one_le_right (exp_pos _).le hB)
  · rw [cfg_k, cfg_ell, overhead_def]
    have hcb : Fintype.card b + 10 ≤ s ^ 2 := by
      have hss : s + 10 ≤ s * s := by nlinarith only [hs]
      rw [sq]; omega
    calc (alphabet s : ℝ) ^ (Fintype.card b + 10)
        ≤ (exp ((s : ℝ) ^ 10000)) ^ (Fintype.card b + 10) :=
          pow_le_pow_left₀ (by positivity) (alphabet_le_exp s) _
      _ = exp (((Fintype.card b + 10 : ℕ) : ℝ) * (s : ℝ) ^ 10000) := by rw [← exp_nat_mul]
      _ ≤ exp ((s : ℝ) ^ 25000) := exp_le_exp.mpr <| by
          have hcb' : ((Fintype.card b + 10 : ℕ) : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast hcb
          calc ((Fintype.card b + 10 : ℕ) : ℝ) * (s : ℝ) ^ 10000
              ≤ (s : ℝ) ^ 2 * (s : ℝ) ^ 10000 :=
                mul_le_mul_of_nonneg_right hcb' (by positivity)
            _ = (s : ℝ) ^ 10002 := by rw [← pow_add]
            _ ≤ (s : ℝ) ^ 25000 := pow_le_pow_right₀ hs1 (by decide)
      _ ≤ exp ((s : ℝ) ^ 25000) * B := le_mul_of_one_le_right (exp_pos _).le hB

private lemma world_validAmp {s : ℕ} (hs : 10000 ≤ s) (p : Nat.Primes) (B : ℝ) (hB : 1 ≤ B) :
    (cfg s p B).ValidAmp (ampFrame s) (ampU s B) := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hgp := goodPrec_le_exp (p := p) hs hB
  refine ⟨?_, ?_, ?_⟩
  · rw [cfg_s, ampFrame_def]
    exact pow_le_pow_right₀ hs1 (by decide)
  · rw [cfg_n, ampFrame_def]
    refine le_trans ?_ (level_ge_two_pow s p)
    apply exp_le_two_pow_pow
    have h200 : (200 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 200 ≤ s by omega)
    have h1 : (s : ℝ) ^ 12000 ≤ (s : ℝ) ^ 19999 := pow_le_pow_right₀ hs1 (by decide)
    have h2 : 200 * (s : ℝ) ^ 19999 ≤ (s : ℝ) ^ 20000 := real_mul_pow_le_succ h200
    linarith
  · rw [ampU, precision_def]
    refine hgp.trans ?_
    have h1 : exp ((s : ℝ) ^ 26000) ≤ exp ((s : ℝ) ^ 30000) :=
      exp_le_exp.mpr (pow_le_pow_right₀ hs1 (by decide))
    have hBnn : 0 ≤ B := by linarith
    have h2 : exp ((s : ℝ) ^ 26000) * B ≤ exp ((s : ℝ) ^ 30000) * B :=
      mul_le_mul_of_nonneg_right h1 hBnn
    have hpos : 0 ≤ exp ((s : ℝ) ^ 30000) * B := by positivity
    linarith

private lemma worldBounds_of_large {s : ℕ} (hs : 10000 ≤ s)
    (hexp : (s : ℝ) ^ 20002 ≤ exp (s : ℝ))
    (p : Nat.Primes) (hp : p.val ≤ s) (B : ℝ) (hB : 1 ≤ B)
    (b : Type) [Fintype b] [Nonempty b] (hb : Fintype.card b ≤ s) :
    WorldBounds s p B b := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
  have hs10 : 10 ≤ s := by omega
  have hBnn : 0 ≤ B := by linarith
  have hgp := goodPrec_le_exp (p := p) hs hB
  refine ⟨world_valid hs p hp B hB b hb, world_validAmp hs p B hB,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- cap_margin
    rw [hcap_def, precision_def, le_div_iff₀ (exp_pos _)]
    have hsum : (s : ℝ) ^ 40 + (s : ℝ) ^ 26000 + (s : ℝ) ^ 90 ≤ (s : ℝ) ^ 30000 := by
      have h40 : (s : ℝ) ^ 40 ≤ (s : ℝ) ^ 26000 := pow_le_pow_right₀ hs1 (by decide)
      have h90 : (s : ℝ) ^ 90 ≤ (s : ℝ) ^ 26000 := pow_le_pow_right₀ hs1 (by decide)
      have hs3 : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 3 ≤ s by omega)
      have h3 : 3 * (s : ℝ) ^ 26000 ≤ (s : ℝ) ^ 26001 := real_mul_pow_le_succ hs3
      have h26 : (s : ℝ) ^ 26001 ≤ (s : ℝ) ^ 30000 := pow_le_pow_right₀ hs1 (by decide)
      linarith
    calc exp ((s : ℝ) ^ 40) * (cfg s p B).goodPrec * exp ((s : ℝ) ^ 90)
        ≤ exp ((s : ℝ) ^ 40) * (exp ((s : ℝ) ^ 26000) * B) * exp ((s : ℝ) ^ 90) := by
          gcongr
      _ = exp ((s : ℝ) ^ 40 + (s : ℝ) ^ 26000 + (s : ℝ) ^ 90) * B := by
          rw [exp_add, exp_add]; ring
      _ ≤ exp ((s : ℝ) ^ 30000) * B :=
          mul_le_mul_of_nonneg_right (exp_le_exp.mpr hsum) hBnn
  · -- log_alphabet
    rw [alphabet_def]; push_cast
    rw [log_pow]
    have h1 : ((s ^ 10000 : ℕ) : ℝ) * log 2 ≤ (s : ℝ) ^ 10000 := by
      push_cast
      have hnn : (0 : ℝ) ≤ (s : ℝ) ^ 10000 := by positivity
      nlinarith only [log_two_le_one, hnn]
    exact h1.trans ((pow_le_pow_right₀ hs1 (by decide)).trans hexp)
  · -- log_level
    exact (log_level_le hs10 hp).trans hexp
  · -- fixed_lift
    refine le_trans ?_ (level_ge_two_pow s p)
    rw [alphabet_def]; push_cast
    rw [← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have h1 : s ^ 10000 * 100 ≤ s ^ 10001 := by
      rw [mul_comm]; exact nat_mul_pow_le_succ (show 100 ≤ s by omega)
    have h2 : s ≤ s ^ 10001 := Nat.le_self_pow (by decide) s
    have h3 : 2 * s ^ 10001 ≤ s ^ 10002 := nat_mul_pow_le_succ (by omega)
    have h4 : s ^ 10002 ≤ s ^ 20000 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  · -- ell
    rw [bits, overhead_def]
    have h1 : 10 * ((2 : ℝ) ^ s * B) ≤ (1 / 2) * (exp ((s : ℝ) ^ 25000) * B) := by
      have ha : (20 : ℝ) * (2 : ℝ) ^ s ≤ exp ((s : ℝ) ^ 25000) := by
        calc (20 : ℝ) * (2 : ℝ) ^ s ≤ (2 : ℝ) ^ 5 * (2 : ℝ) ^ s := by
              have h2s : (0 : ℝ) ≤ (2 : ℝ) ^ s := by positivity
              nlinarith only [h2s]
          _ = (2 : ℝ) ^ (5 + s) := (pow_add 2 5 s).symm
          _ ≤ exp (((5 + s : ℕ) : ℝ)) := two_pow_le_exp _
          _ ≤ exp ((s : ℝ) ^ 25000) := exp_le_exp.mpr <| by
              push_cast
              have h10 : (10 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs10
              have hsq : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 25000 := pow_le_pow_right₀ hs1 (by decide)
              nlinarith only [h10, hsq]
      nlinarith only [ha, hBnn]
    have h2 : log (level s p : ℝ) ≤ (1 / 2) * (exp ((s : ℝ) ^ 25000) * B) := by
      have hl := log_level_le hs10 hp
      have ha : (2 : ℝ) * (s : ℝ) ^ 20002 ≤ exp ((s : ℝ) ^ 25000) := by
        calc (2 : ℝ) * (s : ℝ) ^ 20002 ≤ (s : ℝ) ^ 20003 := real_mul_pow_le_succ hs2
          _ ≤ (s : ℝ) ^ 25000 := pow_le_pow_right₀ hs1 (by decide)
          _ ≤ exp ((s : ℝ) ^ 25000) := le_trans (by linarith) (add_one_le_exp _)
      have hb2 : exp ((s : ℝ) ^ 25000) ≤ exp ((s : ℝ) ^ 25000) * B :=
        le_mul_of_one_le_right (exp_pos _).le hB
      linarith
    linarith
  · -- ample
    rw [overhead_def, precision_def]
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (pow_le_pow_right₀ hs1 (by decide))) hBnn
  · -- plane
    rw [lastWidth_def, Config.planeCount, cfg_k, cfg_s, alphabet_def]
    push_cast
    rw [← rpow_natCast (2 : ℝ) (s ^ 6000), ← rpow_natCast (2 : ℝ) (s ^ 10000),
      ← rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
    refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    have hinv : (s : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      linarith
    have h1 : (s : ℝ) ^ 6000 ≤ (s : ℝ) ^ 9999 := pow_le_pow_right₀ hs1 (by decide)
    have h2 : 2 * (s : ℝ) ^ 9999 ≤ (s : ℝ) ^ 10000 := real_mul_pow_le_succ hs2
    have hnn : (0 : ℝ) ≤ (s : ℝ) ^ 10000 := by positivity
    nlinarith only [hinv, h1, h2, hnn]
  · -- tiny
    rw [Config.tiny, cfg_s, level, div_le_iff₀ (by
      have := level_pos s p; rw [level] at this; exact_mod_cast this)]
    push_cast
    rw [extra_def]; push_cast
    have hppos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.prop.pos
    have hprim : (0 : ℝ) < (primary s p : ℝ) := by
      rw [primary]; push_cast; exact pow_pos hppos _
    have h2 : (2 : ℝ) ^ s * exp ((s : ℝ) ^ 250) ≤ (2 : ℝ) ^ (s ^ 5000) + 1 := by
      have hex : exp ((s : ℝ) ^ 250) ≤ (2 : ℝ) ^ (s ^ 251) :=
        exp_le_two_pow_pow (real_mul_pow_le_succ hs2)
      calc (2 : ℝ) ^ s * exp ((s : ℝ) ^ 250)
          ≤ (2 : ℝ) ^ s * (2 : ℝ) ^ (s ^ 251) :=
            mul_le_mul_of_nonneg_left hex (by positivity)
        _ = (2 : ℝ) ^ (s + s ^ 251) := (pow_add 2 _ _).symm
        _ ≤ (2 : ℝ) ^ (s ^ 5000) := pow_le_pow_right₀ (by norm_num) <| by
            have h1 : s ≤ s ^ 251 := Nat.le_self_pow (by decide) s
            have h2' : 2 * s ^ 251 ≤ s ^ 252 := nat_mul_pow_le_succ (by omega)
            have h3 : s ^ 252 ≤ s ^ 5000 := Nat.pow_le_pow_right (by omega) (by decide)
            omega
        _ ≤ (2 : ℝ) ^ (s ^ 5000) + 1 := by linarith
    calc (primary s p : ℝ) * (2 : ℝ) ^ s
        = (primary s p : ℝ) * ((2 : ℝ) ^ s * exp ((s : ℝ) ^ 250)) * exp (-((s : ℝ) ^ 250)) := by
          rw [mul_assoc, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
      _ ≤ (primary s p : ℝ) * ((2 : ℝ) ^ (s ^ 5000) + 1) * exp (-((s : ℝ) ^ 250)) := by
          gcongr
      _ = exp (-((s : ℝ) ^ 250)) * ((primary s p : ℝ) * ((2 : ℝ) ^ (s ^ 5000) + 1)) := by ring
  · -- step
    rw [Config.stepPrec, cfg_s, hcap_def, bits, precision_def]
    have h1 : exp ((s : ℝ) ^ 10) * (exp ((s : ℝ) ^ 30000) * B / exp ((s : ℝ) ^ 90))
        ≤ (1 / 2) * (exp ((s : ℝ) ^ 30000) * B) := by
      rw [mul_div_assoc', div_le_iff₀ (exp_pos _)]
      have hsub : 2 * exp ((s : ℝ) ^ 10) ≤ exp ((s : ℝ) ^ 90) := by
        calc 2 * exp ((s : ℝ) ^ 10) ≤ exp 1 * exp ((s : ℝ) ^ 10) :=
              mul_le_mul_of_nonneg_right two_le_exp_one (exp_pos _).le
          _ = exp (1 + (s : ℝ) ^ 10) := (exp_add _ _).symm
          _ ≤ exp ((s : ℝ) ^ 90) := exp_le_exp.mpr <| by
              have h10' : (s : ℝ) ^ 10 ≤ (s : ℝ) ^ 89 := pow_le_pow_right₀ hs1 (by decide)
              have hge : (1 : ℝ) ≤ (s : ℝ) ^ 89 := one_le_pow₀ hs1
              have h89 : 2 * (s : ℝ) ^ 89 ≤ (s : ℝ) ^ 90 := real_mul_pow_le_succ hs2
              linarith
      have hpb : 0 ≤ exp ((s : ℝ) ^ 30000) * B := by positivity
      nlinarith only [hsub, hpb]
    have h2 : (2 : ℝ) ^ s * B ≤ (1 / 2) * (exp ((s : ℝ) ^ 30000) * B) := by
      have ha : 2 * (2 : ℝ) ^ s ≤ exp ((s : ℝ) ^ 30000) := by
        calc 2 * (2 : ℝ) ^ s = (2 : ℝ) ^ (s + 1) := (pow_succ' 2 s).symm
          _ ≤ exp (((s + 1 : ℕ) : ℝ)) := two_pow_le_exp _
          _ ≤ exp ((s : ℝ) ^ 30000) := exp_le_exp.mpr <| by
              push_cast
              have h10' : (10 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs10
              have hsq : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 30000 := pow_le_pow_right₀ hs1 (by decide)
              nlinarith only [h10', hsq]
      nlinarith only [ha, hBnn]
    linarith
  · -- grid
    rw [Config.D, cfg_k, alphabet_def]; push_cast
    rw [← pow_mul]
    have h1 : (200 : ℝ) * (Fintype.card b : ℝ) ≤ (2 : ℝ) ^ (s ^ 10000) := by
      have hb' : (Fintype.card b : ℝ) ≤ (s : ℝ) := by exact_mod_cast hb
      have hs4 : (s : ℝ) ≤ (s : ℝ) ^ 4 := by
        simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 4 by decide)
      have h200 : (200 : ℝ) * (Fintype.card b : ℝ) ≤ (2 : ℝ) ^ s := by
        have := s4_1600_le_two_pow hs
        nlinarith only [hb', hs4, this]
      exact h200.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_self_pow (by decide) s))
    calc (200 : ℝ) * (Fintype.card b : ℝ) * (2 : ℝ) ^ (s ^ 10000)
        ≤ (2 : ℝ) ^ (s ^ 10000) * (2 : ℝ) ^ (s ^ 10000) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 : ℝ) ^ (s ^ 10000 + s ^ 10000) := (pow_add 2 _ _).symm
      _ ≤ (2 : ℝ) ^ (s ^ 10000 * 100) := pow_le_pow_right₀ (by norm_num) (by omega)
  · -- ampLift
    rw [Config.D, cfg_k, ampFrame_def, div_le_iff₀ (level_pos s p)]
    have hD : (200 : ℝ) * (Fintype.card b : ℝ) * (alphabet s : ℝ) ≤ (2 : ℝ) ^ (s ^ 10001) := by
      rw [alphabet_def]; push_cast
      have hb' : (Fintype.card b : ℝ) ≤ (s : ℝ) := by exact_mod_cast hb
      have hs4 : (s : ℝ) ≤ (s : ℝ) ^ 4 := by
        simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 4 by decide)
      have h1 : (200 : ℝ) * (Fintype.card b : ℝ) ≤ (2 : ℝ) ^ s := by
        have := s4_1600_le_two_pow hs
        nlinarith only [hb', hs4, this]
      calc (200 : ℝ) * (Fintype.card b : ℝ) * (2 : ℝ) ^ (s ^ 10000)
          ≤ (2 : ℝ) ^ s * (2 : ℝ) ^ (s ^ 10000) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 : ℝ) ^ (s + s ^ 10000) := (pow_add 2 _ _).symm
        _ ≤ (2 : ℝ) ^ (s ^ 10001) := pow_le_pow_right₀ (by norm_num) <| by
            have h1' : s ≤ s ^ 10000 := Nat.le_self_pow (by decide) s
            have h2' : 2 * s ^ 10000 ≤ s ^ 10001 := nat_mul_pow_le_succ (by omega)
            omega
    have hex : exp (100 * (s : ℝ) ^ 12000) ≤ (2 : ℝ) ^ (s ^ 12001) := by
      apply exp_le_two_pow_pow
      have h200 : (200 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 200 ≤ s by omega)
      have hm : 200 * (s : ℝ) ^ 12000 ≤ (s : ℝ) ^ 12001 := real_mul_pow_le_succ h200
      linarith
    have hprod : ((200 * Fintype.card b * alphabet s : ℕ) : ℝ) * (2 : ℝ) ^ s *
        exp (100 * (s : ℝ) ^ 12000) ≤ (level s p : ℝ) := by
      push_cast
      calc (200 : ℝ) * (Fintype.card b : ℝ) * (alphabet s : ℝ) * (2 : ℝ) ^ s *
            exp (100 * (s : ℝ) ^ 12000)
          ≤ (2 : ℝ) ^ (s ^ 10001) * (2 : ℝ) ^ s * (2 : ℝ) ^ (s ^ 12001) := by gcongr
        _ = (2 : ℝ) ^ (s ^ 10001 + s + s ^ 12001) := by rw [← pow_add, ← pow_add]
        _ ≤ (2 : ℝ) ^ (s ^ 20000) := pow_le_pow_right₀ (by norm_num) <| by
            have ha : s ^ 10001 ≤ s ^ 12001 := Nat.pow_le_pow_right (by omega) (by decide)
            have hb' : s ≤ s ^ 12001 := Nat.le_self_pow (by decide) s
            have hc : 3 * s ^ 12001 ≤ s ^ 12002 := nat_mul_pow_le_succ (by omega)
            have hd : s ^ 12002 ≤ s ^ 20000 := Nat.pow_le_pow_right (by omega) (by decide)
            omega
        _ ≤ (level s p : ℝ) := level_ge_two_pow s p
    have hmul := mul_le_mul_of_nonneg_left hprod (exp_pos (-100 * (s : ℝ) ^ 12000)).le
    have hcancel : exp (-100 * (s : ℝ) ^ 12000) *
        (((200 * Fintype.card b * alphabet s : ℕ) : ℝ) * (2 : ℝ) ^ s *
          exp (100 * (s : ℝ) ^ 12000)) =
        ((200 * Fintype.card b * alphabet s : ℕ) : ℝ) * (2 : ℝ) ^ s := by
      have : exp (-100 * (s : ℝ) ^ 12000) * exp (100 * (s : ℝ) ^ 12000) = 1 := by
        rw [← exp_add]; simp
      calc _ = ((200 * Fintype.card b * alphabet s : ℕ) : ℝ) * (2 : ℝ) ^ s *
            (exp (-100 * (s : ℝ) ^ 12000) * exp (100 * (s : ℝ) ^ 12000)) := by ring
        _ = _ := by rw [this, mul_one]
    linarith

private theorem worldScales_proof : WorldScales := by
  obtain ⟨N, hN⟩ := exists_pow_le_exp 20002
  rw [WorldScales, Filter.eventually_atTop]
  refine ⟨max N 10000, fun s hs p hp B hB b _ _ hb => ?_⟩
  exact worldBounds_of_large (le_trans (le_max_right _ _) hs)
    (hN s (le_trans (le_max_left _ _) hs)) p hp B hB b hb

-- Modular helpers for Engine.Bounds so every lemma stays tiny and fast (<10k heartbeats)

private lemma engine_degree {ι : Type} [Fintype ι] {d s : ℕ} {p : Nat.Primes} {B : ℝ}
    (hs : 10000 ≤ s) (hd : d ≤ s) (hM : Fintype.card (Mon ι d) ≤ s) :
    (cfg s p B).D (Mon ι d) * d ≤ large s := by
  rw [Config.D, cfg_k, alphabet_def, large_def]
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have h_nat : 200 * Fintype.card (Mon ι d) * d ≤ 2 ^ s := by
    have hreal : ((200 * Fintype.card (Mon ι d) * d : ℕ) : ℝ) ≤ (2 : ℝ) ^ s := by
      push_cast
      have hM' : (Fintype.card (Mon ι d) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hM
      have hd' : (d : ℝ) ≤ (s : ℝ) := by exact_mod_cast hd
      have hs4 : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 4 := pow_le_pow_right₀ hs1 (by decide)
      have hmul : (Fintype.card (Mon ι d) : ℝ) * (d : ℝ) ≤ (s : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul hM' hd' (by positivity) (by positivity)
      have h1600 := s4_1600_le_two_pow hs
      nlinarith only [hmul, hs4, h1600]
    exact_mod_cast hreal
  calc 200 * Fintype.card (Mon ι d) * 2 ^ (s ^ 10000) * d
      = (200 * Fintype.card (Mon ι d) * d) * 2 ^ (s ^ 10000) := by ring
    _ ≤ 2 ^ s * 2 ^ (s ^ 10000) := Nat.mul_le_mul_right _ h_nat
    _ = 2 ^ (s + s ^ 10000) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (s ^ 11000) := Nat.pow_le_pow_right (by norm_num) <| by
        have ha : s ≤ s ^ 10000 := Nat.le_self_pow (Nat.succ_ne_zero 9999) s
        have hb : 2 * s ^ 10000 ≤ s ^ 10001 := nat_mul_pow_le_succ (by omega)
        have hc : s ^ 10001 ≤ s ^ 11000 := Nat.pow_le_pow_right (by omega) (by decide)
        omega

private lemma engine_complexity {ι : Type} [Fintype ι] {d s : ℕ} {p : Nat.Primes} {B : ℝ}
    (hs : 10000 ≤ s) (hd : d ≤ s) (hι : Fintype.card ι ≤ s) (hM : Fintype.card (Mon ι d) ≤ s) :
    regCost (Mon ι d) (cfg s p B) (cost ι d 0) ≤ large s := by
  rw [regCost, cost, cost, Config.D, cfg_k, alphabet_def, large_def, Fintype.card_sum, Fintype.card_sum]
  push_cast
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hM' : (Fintype.card (Mon ι d) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hM
  have hι' : (Fintype.card ι : ℝ) ≤ (s : ℝ) := by exact_mod_cast hι
  have hd' : (d : ℝ) ≤ (s : ℝ) := by exact_mod_cast hd
  have hdi : (d : ℝ) * (Fintype.card ι : ℝ) ≤ (s : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul hd' hι' (by positivity) (by positivity)
  have h1 : (Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) +
      (Fintype.card (Mon ι d) : ℝ)) + (d : ℝ) * ((Fintype.card ι : ℝ) + 0) ≤ 4 * (s : ℝ) ^ 2 := by
    have hs2 : (s : ℝ) ≤ (s : ℝ) ^ 2 := by
      simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 2 by decide)
    linarith
  have h2 : (200 : ℝ) * (Fintype.card (Mon ι d) : ℝ) * (4 * (s : ℝ) ^ 2) ≤ (2 : ℝ) ^ s := by
    have hmul : (200 : ℝ) * (Fintype.card (Mon ι d) : ℝ) * (4 * (s : ℝ) ^ 2) ≤ 800 * (s : ℝ) ^ 3 := by
      have h3 : (Fintype.card (Mon ι d) : ℝ) * (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 3 := by
        calc (Fintype.card (Mon ι d) : ℝ) * (s : ℝ) ^ 2
            ≤ (s : ℝ) * (s : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hM' (by positivity)
          _ = (s : ℝ) ^ 3 := by ring
      linarith
    have hs4 : (s : ℝ) ^ 3 ≤ (s : ℝ) ^ 4 := pow_le_pow_right₀ hs1 (by decide)
    have h1600 := s4_1600_le_two_pow hs
    have hnn : (0 : ℝ) ≤ (s : ℝ) ^ 4 := by positivity
    linarith
  have hfac : (200 : ℝ) * (Fintype.card (Mon ι d) : ℝ) *
      (((Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) +
        (Fintype.card (Mon ι d) : ℝ))) + (d : ℝ) * ((Fintype.card ι : ℝ) + 0)) ≤ (2 : ℝ) ^ s :=
    (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
  calc (200 : ℝ) * (Fintype.card (Mon ι d) : ℝ) * (2 : ℝ) ^ (s ^ 10000) *
        (((Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) +
          (Fintype.card (Mon ι d) : ℝ))) + (d : ℝ) * ((Fintype.card ι : ℝ) + 0))
      = ((200 : ℝ) * (Fintype.card (Mon ι d) : ℝ) *
          (((Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) +
            (Fintype.card (Mon ι d) : ℝ))) + (d : ℝ) * ((Fintype.card ι : ℝ) + 0))) *
          (2 : ℝ) ^ (s ^ 10000) := by ring
    _ ≤ (2 : ℝ) ^ s * (2 : ℝ) ^ (s ^ 10000) := mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = (2 : ℝ) ^ (s + s ^ 10000) := (pow_add 2 _ _).symm
    _ ≤ (2 : ℝ) ^ (s ^ 11000) := pow_le_pow_right₀ (by norm_num) <| by
        have ha : s ≤ s ^ 10000 := Nat.le_self_pow (Nat.succ_ne_zero 9999) s
        have hb : 2 * s ^ 10000 ≤ s ^ 10001 := nat_mul_pow_le_succ (by omega)
        have hc : s ^ 10001 ≤ s ^ 11000 := Nat.pow_le_pow_right (by omega) (by decide)
        omega

private lemma lvl_large2_le_exp {s : ℕ} {p : Nat.Primes} (hs : 10000 ≤ s) (hp : p.val ≤ s) :
    (level s p : ℝ) * (large s : ℝ) * (large s : ℝ) ≤ exp ((s : ℝ) ^ 20003) := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hs3 : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 3 ≤ s by omega)
  have h1 := level_le_exp (by omega) hp
  have hlg : (large s : ℝ) ≤ exp ((s : ℝ) ^ 11000) := by
    rw [large_def]; push_cast; exact two_pow_pow_le_exp s 11000
  calc (level s p : ℝ) * (large s : ℝ) * (large s : ℝ)
      ≤ exp ((s : ℝ) ^ 20002) * exp ((s : ℝ) ^ 11000) * exp ((s : ℝ) ^ 11000) := by gcongr
    _ = exp ((s : ℝ) ^ 20002 + (s : ℝ) ^ 11000 + (s : ℝ) ^ 11000) := by rw [exp_add, exp_add]
    _ ≤ exp ((s : ℝ) ^ 20003) := exp_le_exp.mpr <| by
        have ha : (s : ℝ) ^ 11000 ≤ (s : ℝ) ^ 20002 := pow_le_pow_right₀ hs1 (by decide)
        have hb : 3 * (s : ℝ) ^ 20002 ≤ (s : ℝ) ^ 20003 := real_mul_pow_le_succ hs3
        linarith

private lemma jets_bounds {s : ℕ} {B : ℝ} (hs : 10000 ≤ s) (hB : 1 ≤ B) :
    precision s * B / exp ((s : ℝ) ^ 100) ≤ (jets s B : ℝ) ∧
    (jets s B : ℝ) ≤ 2 * (precision s * B / exp ((s : ℝ) ^ 100)) := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have h1 : (1 : ℝ) ≤ precision s * B / exp ((s : ℝ) ^ 100) := by
    rw [precision_def, one_le_div (exp_pos _)]
    have he : exp ((s : ℝ) ^ 100) ≤ exp ((s : ℝ) ^ 30000) :=
      exp_le_exp.mpr (pow_le_pow_right₀ hs1 (by decide))
    exact he.trans (le_mul_of_one_le_right (exp_pos _).le hB)
  constructor
  · rw [jets_def]; exact Nat.le_ceil _
  · rw [jets_def]
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ precision s * B / exp ((s : ℝ) ^ 100) by linarith)
    linarith

private lemma engine_aux {c s : ℕ} {p : Nat.Primes} {B : ℝ}
    (hs : 10000 ≤ s) (hc : c ≤ s) (hp : p.val ≤ s) (hB : 1 ≤ B) :
    ((level s p : ℝ) * (large s : ℝ)) ^ c * (jets s B : ℝ) ≤ exp (overhead s B) := by
  rw [overhead_def]
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hll : (level s p : ℝ) * (large s : ℝ) ≤ exp ((s : ℝ) ^ 20003) := by
    have hlg1 : (1 : ℝ) ≤ (large s : ℝ) := by
      rw [large_def]; push_cast; exact one_le_pow₀ (by norm_num)
    exact (le_mul_of_one_le_right (by positivity) hlg1).trans (lvl_large2_le_exp hs hp)
  have h1 : ((level s p : ℝ) * (large s : ℝ)) ^ c ≤ exp ((s : ℝ) ^ 20004) := by
    calc ((level s p : ℝ) * (large s : ℝ)) ^ c
        ≤ (exp ((s : ℝ) ^ 20003)) ^ c := pow_le_pow_left₀ (by positivity) hll c
      _ = exp ((c : ℝ) * (s : ℝ) ^ 20003) := by rw [← exp_nat_mul]
      _ ≤ exp ((s : ℝ) ^ 20004) := exp_le_exp.mpr (real_mul_pow_le_succ (by exact_mod_cast hc))
  have h2 : (jets s B : ℝ) ≤ 2 * exp ((s : ℝ) ^ 30000) * B := by
    refine (jets_bounds hs hB).2.trans ?_
    rw [precision_def]
    have hdiv : exp ((s : ℝ) ^ 30000) * B / exp ((s : ℝ) ^ 100) ≤ exp ((s : ℝ) ^ 30000) * B :=
      div_le_self (by positivity) (one_le_exp (by positivity))
    linarith
  have hBexp : B ≤ exp B := le_trans (by linarith) (add_one_le_exp B)
  have h3 : (2 : ℝ) * exp ((s : ℝ) ^ 20004) * exp ((s : ℝ) ^ 30000) * B
      ≤ exp (1 + (s : ℝ) ^ 20004 + (s : ℝ) ^ 30000 + B) := by
    calc (2 : ℝ) * exp ((s : ℝ) ^ 20004) * exp ((s : ℝ) ^ 30000) * B
        ≤ exp 1 * exp ((s : ℝ) ^ 20004) * exp ((s : ℝ) ^ 30000) * exp B := by
          gcongr; exact two_le_exp_one
      _ = exp (1 + (s : ℝ) ^ 20004 + (s : ℝ) ^ 30000 + B) := by
          rw [exp_add, exp_add, exp_add]
  have h4 : 1 + (s : ℝ) ^ 20004 + (s : ℝ) ^ 30000 + B ≤ exp ((s : ℝ) ^ 25000) * B := by
    have ha : 1 + (s : ℝ) ^ 20004 + (s : ℝ) ^ 30000 + 1 ≤ ((s : ℝ) ^ 25000) ^ 2 := by
      have hsq : ((s : ℝ) ^ 25000) ^ 2 = (s : ℝ) ^ 50000 := by rw [← pow_mul]
      rw [hsq]
      have h20 : (s : ℝ) ^ 20004 ≤ (s : ℝ) ^ 30000 := pow_le_pow_right₀ hs1 (by decide)
      have h1' : (1 : ℝ) ≤ (s : ℝ) ^ 30000 := one_le_pow₀ hs1
      have hs4 : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 4 ≤ s by omega)
      have h30 : 4 * (s : ℝ) ^ 30000 ≤ (s : ℝ) ^ 30001 := real_mul_pow_le_succ hs4
      have h50 : (s : ℝ) ^ 30001 ≤ (s : ℝ) ^ 50000 := pow_le_pow_right₀ hs1 (by decide)
      linarith
    have hsix : (6 : ℝ) ≤ (s : ℝ) ^ 25000 := by
      have : (6 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 6 ≤ s by omega)
      exact this.trans (by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 25000 by decide))
    have hc' : 1 + (s : ℝ) ^ 20004 + (s : ℝ) ^ 30000 + 1 ≤ exp ((s : ℝ) ^ 25000) :=
      ha.trans (sq_le_exp_of_six_le hsix)
    have hnn : 0 ≤ 1 + (s : ℝ) ^ 20004 + (s : ℝ) ^ 30000 := by positivity
    nlinarith only [hc', hB, hnn]
  calc ((level s p : ℝ) * (large s : ℝ)) ^ c * (jets s B : ℝ)
      ≤ exp ((s : ℝ) ^ 20004) * (2 * exp ((s : ℝ) ^ 30000) * B) :=
        mul_le_mul h1 h2 (by positivity) (exp_pos _).le
    _ = 2 * exp ((s : ℝ) ^ 20004) * exp ((s : ℝ) ^ 30000) * B := by ring
    _ ≤ exp (1 + (s : ℝ) ^ 20004 + (s : ℝ) ^ 30000 + B) := h3
    _ ≤ exp (exp ((s : ℝ) ^ 25000) * B) := exp_le_exp.mpr h4

private lemma engine_height {c s : ℕ} {p : Nat.Primes} {B : ℝ}
    (hs : 10000 ≤ s) (hc : c ≤ s) (hp : p.val ≤ s) (hB : 1 ≤ B)
    (hpow_exp : (s : ℝ) ^ 25000 ≤ exp (s : ℝ)) :
    (c : ℝ) * (jets s B : ℝ) * log ((level s p : ℝ) * (large s : ℝ) * (large s : ℝ)) ≤ hcap s B := by
  rw [hcap_def]
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
  have hpos : (0 : ℝ) < (level s p : ℝ) * (large s : ℝ) * (large s : ℝ) := by
    have := level_pos s p
    rw [large_def]; positivity
  have hlog : log ((level s p : ℝ) * (large s : ℝ) * (large s : ℝ)) ≤ (s : ℝ) ^ 20003 := by
    have h := log_le_log hpos (lvl_large2_le_exp hs hp)
    rwa [log_exp] at h
  have hlog_nn : 0 ≤ log ((level s p : ℝ) * (large s : ℝ) * (large s : ℝ)) := by
    apply log_nonneg
    have hl : (1 : ℝ) ≤ (level s p : ℝ) :=
      le_trans (one_le_pow₀ (by linarith)) (level_ge_two_pow s p)
    have hlg : (1 : ℝ) ≤ (large s : ℝ) := by rw [large_def]; push_cast; exact one_le_pow₀ (by linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hl hlg) hlg
  have hcsR : (c : ℝ) ≤ (s : ℝ) := by exact_mod_cast hc
  have hfactor : (c : ℝ) * 2 * (s : ℝ) ^ 20003 ≤ exp ((s : ℝ) ^ 100 - (s : ℝ) ^ 90) := by
    have h1 : (c : ℝ) * 2 * (s : ℝ) ^ 20003 ≤ (s : ℝ) ^ 25000 := by
      have ha : (c : ℝ) * 2 ≤ (s : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul hcsR hs2 (by positivity) (by positivity)
      calc (c : ℝ) * 2 * (s : ℝ) ^ 20003
          ≤ (s : ℝ) ^ 2 * (s : ℝ) ^ 20003 := mul_le_mul_of_nonneg_right ha (by positivity)
        _ = (s : ℝ) ^ 20005 := by rw [← pow_add]
        _ ≤ (s : ℝ) ^ 25000 := pow_le_pow_right₀ hs1 (by decide)
    have h2 : (s : ℝ) ≤ (s : ℝ) ^ 100 - (s : ℝ) ^ 90 := by
      have h90 : (s : ℝ) ^ 90 ≤ (s : ℝ) ^ 99 := pow_le_pow_right₀ hs1 (by decide)
      have h1' : (s : ℝ) ≤ (s : ℝ) ^ 99 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 99 by decide)
      have h2' : 2 * (s : ℝ) ^ 99 ≤ (s : ℝ) ^ 100 := real_mul_pow_le_succ hs2
      linarith
    exact h1.trans (hpow_exp.trans (exp_le_exp.mpr h2))
  have hj2 := (jets_bounds hs hB).2
  have hprec_nn : 0 ≤ precision s * B / exp ((s : ℝ) ^ 100) := by
    rw [precision_def]; positivity
  calc (c : ℝ) * (jets s B : ℝ) * log ((level s p : ℝ) * (large s : ℝ) * (large s : ℝ))
      ≤ (c : ℝ) * (2 * (precision s * B / exp ((s : ℝ) ^ 100))) * (s : ℝ) ^ 20003 := by
        gcongr
    _ = ((c : ℝ) * 2 * (s : ℝ) ^ 20003) * (precision s * B / exp ((s : ℝ) ^ 100)) := by ring
    _ ≤ exp ((s : ℝ) ^ 100 - (s : ℝ) ^ 90) * (precision s * B / exp ((s : ℝ) ^ 100)) :=
        mul_le_mul_of_nonneg_right hfactor hprec_nn
    _ = precision s * B / exp ((s : ℝ) ^ 90) := by
        rw [exp_sub]
        have h100 : exp ((s : ℝ) ^ 100) ≠ 0 := (exp_pos _).ne'
        field_simp

private lemma engine_action {ι : Type} [Fintype ι] {d s : ℕ} {p : Nat.Primes} {B : ℝ}
    (hs : 10000 ≤ s) (hB : 1 ≤ B) (hM : Fintype.card (Mon ι d) ≤ s) :
    regCost (Mon ι d) (cfg s p B) (actionCost (Mon ι d) s) + 1 ≤ ampU s B := by
  rw [regCost, cost, actionCost, Config.D, cfg_k, ampU, precision_def,
    Fintype.card_sum, Fintype.card_sum]
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
  have hM' : (Fintype.card (Mon ι d) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hM
  have hlogM : log (Fintype.card (Mon ι d) : ℝ) ≤ (s : ℝ) :=
    (log_nat_le_self _).trans hM'
  have hsum : (((Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) +
      (Fintype.card (Mon ι d) : ℝ))) +
      ((s : ℝ) + (s : ℝ) + log (Fintype.card (Mon ι d) : ℝ) + (s : ℝ) +
      log (Fintype.card (Mon ι d) : ℝ))) ≤ 8 * (s : ℝ) := by linarith
  have hprod : ((200 * Fintype.card (Mon ι d) * alphabet s : ℕ) : ℝ) * (8 * (s : ℝ)) ≤
      exp ((s : ℝ) ^ 30000) := by
    push_cast
    have h1600 : (200 : ℝ) * (Fintype.card (Mon ι d) : ℝ) * (8 * (s : ℝ)) ≤ (2 : ℝ) ^ s := by
      have hmul : (Fintype.card (Mon ι d) : ℝ) * (s : ℝ) ≤ (s : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hM' (by positivity)
      have hs4 : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 4 := pow_le_pow_right₀ hs1 (by decide)
      have h2s := s4_1600_le_two_pow hs
      linarith
    calc (200 : ℝ) * (Fintype.card (Mon ι d) : ℝ) * (alphabet s : ℝ) * (8 * (s : ℝ))
        = ((200 : ℝ) * (Fintype.card (Mon ι d) : ℝ) * (8 * (s : ℝ))) * (alphabet s : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ s * exp ((s : ℝ) ^ 10000) :=
          mul_le_mul h1600 (alphabet_le_exp s) (by positivity) (by positivity)
      _ ≤ exp (s : ℝ) * exp ((s : ℝ) ^ 10000) :=
          mul_le_mul_of_nonneg_right (two_pow_le_exp s) (exp_pos _).le
      _ = exp ((s : ℝ) + (s : ℝ) ^ 10000) := (exp_add _ _).symm
      _ ≤ exp ((s : ℝ) ^ 30000) := exp_le_exp.mpr <| by
          have ha : (s : ℝ) ≤ (s : ℝ) ^ 10000 := by
            simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 10000 by decide)
          have hb : 2 * (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 10001 := real_mul_pow_le_succ hs2
          have hc : (s : ℝ) ^ 10001 ≤ (s : ℝ) ^ 30000 := pow_le_pow_right₀ hs1 (by decide)
          linarith
  have hDnn : (0 : ℝ) ≤ ((200 * Fintype.card (Mon ι d) * alphabet s : ℕ) : ℝ) := by positivity
  have hstep : ((200 * Fintype.card (Mon ι d) * alphabet s : ℕ) : ℝ) *
      (((Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) +
        (Fintype.card (Mon ι d) : ℝ))) +
        ((s : ℝ) + (s : ℝ) + log (Fintype.card (Mon ι d) : ℝ) + (s : ℝ) +
        log (Fintype.card (Mon ι d) : ℝ))) ≤ exp ((s : ℝ) ^ 30000) :=
    (mul_le_mul_of_nonneg_left hsum hDnn).trans hprod
  have hge1 : (1 : ℝ) ≤ exp ((s : ℝ) ^ 30000) := one_le_exp (by positivity)
  have hpush : ((Fintype.card (Mon ι d) + (Fintype.card (Mon ι d) + Fintype.card (Mon ι d)) : ℕ) : ℝ) =
      (Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) + (Fintype.card (Mon ι d) : ℝ)) := by
    push_cast; ring
  rw [hpush]
  nlinarith only [hstep, hge1, hB]

private lemma engine_frames_and_locs {ι : Type} [Fintype ι] {c d s : ℕ} {p : Nat.Primes} {B : ℝ}
    (hs : 10000 ≤ s) (hc : c ≤ s) (hd : d ≤ s) (hι : Fintype.card ι ≤ s) (hB : 1 ≤ B) :
    (small s : ℝ)⁻¹ ≤ (cfg s p B).rankRatio ∧
    cost ι d (c * log (small s)) ≤ (cfg s p B).frameBound ∧
    (cfg s p B).stepPrec (hcap s B) ≤ (small s : ℝ) * jets s B ∧
    cost ι d (c * log (large s)) ≤ ampFrame s ∧
    (alphabet s : ℝ) ^ 100 * ampU s B ≤ (large s : ℝ) * jets s B := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
  have hd' : (d : ℝ) ≤ (s : ℝ) := by exact_mod_cast hd
  have hι' : (Fintype.card ι : ℝ) ≤ (s : ℝ) := by exact_mod_cast hι
  have hcs' : (c : ℝ) ≤ (s : ℝ) := by exact_mod_cast hc
  have hj1 := (jets_bounds hs hB).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- rank
    rw [Config.rankRatio, cfg_s, small_def, exp_neg]
    push_cast
    refine inv_anti₀ (exp_pos _) ?_
    apply exp_le_two_pow_pow
    have h1 : (s : ℝ) ^ 50 ≤ (s : ℝ) ^ 119 := pow_le_pow_right₀ hs1 (by decide)
    have h2 : 2 * (s : ℝ) ^ 119 ≤ (s : ℝ) ^ 120 := real_mul_pow_le_succ hs2
    linarith
  · -- lo_frame
    rw [cost, Config.frameBound, cfg_s, small_def]; push_cast
    rw [log_pow]; push_cast
    have hlog : (s : ℝ) ^ 120 * log 2 ≤ (s : ℝ) ^ 120 := by
      have hnn : (0 : ℝ) ≤ (s : ℝ) ^ 120 := by positivity
      nlinarith only [log_two_le_one, hnn]
    have h1 : (d : ℝ) * ((Fintype.card ι : ℝ) + (c : ℝ) * ((s : ℝ) ^ 120 * log 2))
        ≤ (s : ℝ) * ((s : ℝ) + (s : ℝ) * (s : ℝ) ^ 120) := by gcongr
    have h2 : (s : ℝ) * ((s : ℝ) + (s : ℝ) * (s : ℝ) ^ 120) ≤ (s : ℝ) ^ 200 := by
      have ha : (s : ℝ) ≤ (s : ℝ) ^ 121 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 121 by decide)
      have hb : (s : ℝ) * (s : ℝ) ^ 120 = (s : ℝ) ^ 121 := (pow_succ' (s : ℝ) 120).symm
      have hc' : 2 * (s : ℝ) ^ 121 ≤ (s : ℝ) ^ 122 := real_mul_pow_le_succ hs2
      have hinner : (s : ℝ) + (s : ℝ) * (s : ℝ) ^ 120 ≤ (s : ℝ) ^ 122 := by linarith
      calc (s : ℝ) * ((s : ℝ) + (s : ℝ) * (s : ℝ) ^ 120)
          ≤ (s : ℝ) * (s : ℝ) ^ 122 := mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = (s : ℝ) ^ 123 := (pow_succ' (s : ℝ) 122).symm
        _ ≤ (s : ℝ) ^ 200 := pow_le_pow_right₀ hs1 (by decide)
    exact h1.trans h2
  · -- lo_loc
    rw [Config.stepPrec, cfg_s, hcap_def]
    have hsmall : exp ((s : ℝ) ^ 10 + (s : ℝ) ^ 100 - (s : ℝ) ^ 90) ≤ (small s : ℝ) := by
      rw [small_def]; push_cast
      apply exp_le_two_pow_pow
      have h10 : (s : ℝ) ^ 10 ≤ (s : ℝ) ^ 100 := pow_le_pow_right₀ hs1 (by decide)
      have h90 : (0 : ℝ) ≤ (s : ℝ) ^ 90 := by positivity
      have h4 : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 4 ≤ s by omega)
      have h101 : 4 * (s : ℝ) ^ 100 ≤ (s : ℝ) ^ 101 := real_mul_pow_le_succ h4
      have h120 : (s : ℝ) ^ 101 ≤ (s : ℝ) ^ 120 := pow_le_pow_right₀ hs1 (by decide)
      linarith
    have hstep : exp ((s : ℝ) ^ 10) * (precision s * B / exp ((s : ℝ) ^ 90))
        = exp ((s : ℝ) ^ 10 + (s : ℝ) ^ 100 - (s : ℝ) ^ 90) *
          (precision s * B / exp ((s : ℝ) ^ 100)) := by
      rw [exp_sub, exp_add]
      have h100 : exp ((s : ℝ) ^ 100) ≠ 0 := (exp_pos _).ne'
      have h90 : exp ((s : ℝ) ^ 90) ≠ 0 := (exp_pos _).ne'
      field_simp
    rw [hstep]
    exact mul_le_mul hsmall hj1
      (by rw [precision_def]; positivity) (by rw [small_def]; positivity)
  · -- hi_frame
    rw [cost, ampFrame_def, large_def]; push_cast
    rw [log_pow]; push_cast
    have hlog : (s : ℝ) ^ 11000 * log 2 ≤ (s : ℝ) ^ 11000 := by
      have hnn : (0 : ℝ) ≤ (s : ℝ) ^ 11000 := by positivity
      nlinarith only [log_two_le_one, hnn]
    have h1 : (d : ℝ) * ((Fintype.card ι : ℝ) + (c : ℝ) * ((s : ℝ) ^ 11000 * log 2))
        ≤ (s : ℝ) * ((s : ℝ) + (s : ℝ) * (s : ℝ) ^ 11000) := by gcongr
    have h2 : (s : ℝ) * ((s : ℝ) + (s : ℝ) * (s : ℝ) ^ 11000) ≤ (s : ℝ) ^ 12000 := by
      have ha : (s : ℝ) ≤ (s : ℝ) ^ 11001 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 11001 by decide)
      have hb : (s : ℝ) * (s : ℝ) ^ 11000 = (s : ℝ) ^ 11001 := (pow_succ' (s : ℝ) 11000).symm
      have hc' : 2 * (s : ℝ) ^ 11001 ≤ (s : ℝ) ^ 11002 := real_mul_pow_le_succ hs2
      have hinner : (s : ℝ) + (s : ℝ) * (s : ℝ) ^ 11000 ≤ (s : ℝ) ^ 11002 := by linarith
      calc (s : ℝ) * ((s : ℝ) + (s : ℝ) * (s : ℝ) ^ 11000)
          ≤ (s : ℝ) * (s : ℝ) ^ 11002 := mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = (s : ℝ) ^ 11003 := (pow_succ' (s : ℝ) 11002).symm
        _ ≤ (s : ℝ) ^ 12000 := pow_le_pow_right₀ hs1 (by decide)
    exact h1.trans h2
  · -- hi_loc
    rw [ampU]
    have hfac : (alphabet s : ℝ) ^ 100 * 2 * exp ((s : ℝ) ^ 100) ≤ (large s : ℝ) := by
      rw [alphabet_def, large_def]; push_cast
      rw [← pow_mul]
      have hex : exp ((s : ℝ) ^ 100) ≤ (2 : ℝ) ^ (s ^ 101) :=
        exp_le_two_pow_pow (real_mul_pow_le_succ hs2)
      calc (2 : ℝ) ^ (s ^ 10000 * 100) * 2 * exp ((s : ℝ) ^ 100)
          ≤ (2 : ℝ) ^ (s ^ 10000 * 100) * (2 : ℝ) ^ 1 * (2 : ℝ) ^ (s ^ 101) := by
            rw [pow_one]; gcongr
        _ = (2 : ℝ) ^ (s ^ 10000 * 100 + 1 + s ^ 101) := by rw [← pow_add, ← pow_add]
        _ ≤ (2 : ℝ) ^ (s ^ 11000) := pow_le_pow_right₀ (by norm_num) <| by
            have ha : s ^ 10000 * 100 ≤ s ^ 10001 := by
              rw [mul_comm]; exact nat_mul_pow_le_succ (show 100 ≤ s by omega)
            have hb : 1 ≤ s ^ 10001 := Nat.one_le_pow _ _ (by omega)
            have hc' : s ^ 101 ≤ s ^ 10001 := Nat.pow_le_pow_right (by omega) (by decide)
            have hd' : 3 * s ^ 10001 ≤ s ^ 10002 := nat_mul_pow_le_succ (by omega)
            have he : s ^ 10002 ≤ s ^ 11000 := Nat.pow_le_pow_right (by omega) (by decide)
            omega
    calc (alphabet s : ℝ) ^ 100 * (2 * (precision s * B))
        = ((alphabet s : ℝ) ^ 100 * 2 * exp ((s : ℝ) ^ 100)) *
          (precision s * B / exp ((s : ℝ) ^ 100)) := by
            have h100 : exp ((s : ℝ) ^ 100) ≠ 0 := (exp_pos _).ne'
            field_simp
      _ ≤ (large s : ℝ) * (jets s B : ℝ) :=
          mul_le_mul hfac hj1
            (by rw [precision_def]; positivity) (by rw [large_def]; positivity)

private lemma engine_jets_and_good {c s : ℕ} {p : Nat.Primes} {B : ℝ}
    (hs : 10000 ≤ s) (hc : c ≤ s) (hp : p.val ≤ s) (hB : 1 ≤ B) :
    B ≤ jets s B ∧
    (level s p * large s * large s) ^ c ≤ jets s B ∧
    (cfg s p B).goodPrec ≤ hcap s B ∧
    (cfg s p B).goodPrec ≤ jets s B := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
  have hBnn : 0 ≤ B := by linarith
  have hgp := goodPrec_le_exp (p := p) hs hB
  have hj1 := (jets_bounds hs hB).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : B ≤ precision s * B / exp ((s : ℝ) ^ 100) := by
      rw [precision_def, le_div_iff₀ (exp_pos _), mul_comm B]
      have he : exp ((s : ℝ) ^ 100) ≤ exp ((s : ℝ) ^ 30000) :=
        exp_le_exp.mpr (pow_le_pow_right₀ hs1 (by decide))
      exact mul_le_mul_of_nonneg_right he hBnn
    exact h1.trans hj1
  · have hreal : (((level s p * large s * large s) ^ c : ℕ) : ℝ) ≤ (jets s B : ℝ) := by
      push_cast
      have h1 : ((level s p : ℝ) * (large s : ℝ) * (large s : ℝ)) ^ c
          ≤ exp ((s : ℝ) ^ 20004) := by
        calc ((level s p : ℝ) * (large s : ℝ) * (large s : ℝ)) ^ c
            ≤ (exp ((s : ℝ) ^ 20003)) ^ c := pow_le_pow_left₀ (by positivity) (lvl_large2_le_exp hs hp) c
          _ = exp ((c : ℝ) * (s : ℝ) ^ 20003) := by rw [← exp_nat_mul]
          _ ≤ exp ((s : ℝ) ^ 20004) := exp_le_exp.mpr (real_mul_pow_le_succ (by exact_mod_cast hc))
      have h2 : exp ((s : ℝ) ^ 20004) ≤ precision s * B / exp ((s : ℝ) ^ 100) := by
        rw [precision_def, le_div_iff₀ (exp_pos _), ← exp_add]
        have hsum : (s : ℝ) ^ 20004 + (s : ℝ) ^ 100 ≤ (s : ℝ) ^ 30000 := by
          have ha : (s : ℝ) ^ 100 ≤ (s : ℝ) ^ 20004 := pow_le_pow_right₀ hs1 (by decide)
          have hb : 2 * (s : ℝ) ^ 20004 ≤ (s : ℝ) ^ 20005 := real_mul_pow_le_succ hs2
          have hc' : (s : ℝ) ^ 20005 ≤ (s : ℝ) ^ 30000 := pow_le_pow_right₀ hs1 (by decide)
          linarith
        exact (exp_le_exp.mpr hsum).trans (le_mul_of_one_le_right (exp_pos _).le hB)
      exact h1.trans (h2.trans hj1)
    exact_mod_cast hreal
  · rw [hcap_def, precision_def, le_div_iff₀ (exp_pos _)]
    have hsum : (s : ℝ) ^ 26000 + (s : ℝ) ^ 90 ≤ (s : ℝ) ^ 30000 := by
      have h90 : (s : ℝ) ^ 90 ≤ (s : ℝ) ^ 26000 := pow_le_pow_right₀ hs1 (by decide)
      have h26 : 2 * (s : ℝ) ^ 26000 ≤ (s : ℝ) ^ 26001 := real_mul_pow_le_succ hs2
      have h30 : (s : ℝ) ^ 26001 ≤ (s : ℝ) ^ 30000 := pow_le_pow_right₀ hs1 (by decide)
      linarith
    calc (cfg s p B).goodPrec * exp ((s : ℝ) ^ 90)
        ≤ (exp ((s : ℝ) ^ 26000) * B) * exp ((s : ℝ) ^ 90) := by gcongr
      _ = exp ((s : ℝ) ^ 26000 + (s : ℝ) ^ 90) * B := by rw [exp_add]; ring
      _ ≤ exp ((s : ℝ) ^ 30000) * B := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hsum) hBnn
  · refine le_trans ?_ hj1
    rw [precision_def, le_div_iff₀ (exp_pos _)]
    have hsum : (s : ℝ) ^ 26000 + (s : ℝ) ^ 100 ≤ (s : ℝ) ^ 30000 := by
      have h100 : (s : ℝ) ^ 100 ≤ (s : ℝ) ^ 26000 := pow_le_pow_right₀ hs1 (by decide)
      have h26 : 2 * (s : ℝ) ^ 26000 ≤ (s : ℝ) ^ 26001 := real_mul_pow_le_succ hs2
      have h30 : (s : ℝ) ^ 26001 ≤ (s : ℝ) ^ 30000 := pow_le_pow_right₀ hs1 (by decide)
      linarith
    calc (cfg s p B).goodPrec * exp ((s : ℝ) ^ 100)
        ≤ (exp ((s : ℝ) ^ 26000) * B) * exp ((s : ℝ) ^ 100) := by gcongr
      _ = exp ((s : ℝ) ^ 26000 + (s : ℝ) ^ 100) * B := by rw [exp_add]; ring
      _ ≤ exp ((s : ℝ) ^ 30000) * B := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hsum) hBnn

private lemma engine_poly_bounds {ι : Type} [Fintype ι] {C d s k : ℕ}
    (hk1 : 4 * Fintype.card ι + 20 ≤ k)
    (hk2 : C + Fintype.card ι + 20 ≤ k)
    (hds : (d + 2) ^ k ≤ s) :
    d ≤ s ∧
    Fintype.card (Mon ι d) ≤ s ∧
    d * (Fintype.card ι + C) ≤ s ∧
    d * (Fintype.card ι + d) ≤ s ∧
    Fintype.card (Mon ι d) * (Fintype.card (Mon ι d) + d * (Fintype.card ι + d)) ≤ s := by
  have hM_le : Fintype.card (Mon ι d) ≤ (d + 2) ^ Fintype.card ι :=
    (Mon.card_le ι d).trans (Nat.pow_le_pow_left (by omega) _)
  have h_small_poly : (d + 2) ^ (2 * Fintype.card ι + 10) ≤ s :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans hds
  have hd_le_s : d ≤ s :=
    le_trans (by omega : d ≤ d + 2)
      ((Nat.le_self_pow (by omega : 2 * Fintype.card ι + 10 ≠ 0) (d + 2)).trans h_small_poly)
  have hM_le_s : Fintype.card (Mon ι d) ≤ s :=
    hM_le.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans h_small_poly)
  have h2km1 : (d + 2) * 2 ^ (k - 1) ≤ s := by
    have hk' : 1 + (k - 1) = k := by omega
    calc (d + 2) * 2 ^ (k - 1)
        ≤ (d + 2) ^ 1 * (d + 2) ^ (k - 1) := by
          rw [pow_one]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (d + 2) ^ k := by rw [← pow_add, hk']
      _ ≤ s := hds
  have h_comp : d * (Fintype.card ι + C) ≤ s := by
    have h1 : Fintype.card ι + C ≤ 2 ^ (k - 1) :=
      le_trans (by omega : Fintype.card ι + C ≤ k - 1) Nat.lt_two_pow_self.le
    exact (Nat.mul_le_mul (by omega : d ≤ d + 2) h1).trans h2km1
  have h_probe : d * (Fintype.card ι + d) ≤ s := by
    have h2km2 : (d + 2) ^ 2 * 2 ^ (k - 2) ≤ s := by
      have hk' : 2 + (k - 2) = k := by omega
      calc (d + 2) ^ 2 * 2 ^ (k - 2)
          ≤ (d + 2) ^ 2 * (d + 2) ^ (k - 2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = (d + 2) ^ k := by rw [← pow_add, hk']
        _ ≤ s := hds
    have hιk : Fintype.card ι + 1 ≤ 2 ^ (k - 2) :=
      le_trans (by omega : Fintype.card ι + 1 ≤ k - 2) Nat.lt_two_pow_self.le
    have h1 : Fintype.card ι + d ≤ (d + 2) * 2 ^ (k - 2) := by
      have h2 : (d + 2) * (Fintype.card ι + 1) ≤ (d + 2) * 2 ^ (k - 2) :=
        Nat.mul_le_mul_left _ hιk
      have h3 : 2 * Fintype.card ι ≤ (d + 2) * Fintype.card ι :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : (d + 2) * Fintype.card ι + (d + 2) = (d + 2) * (Fintype.card ι + 1) := by ring
      omega
    calc d * (Fintype.card ι + d) ≤ (d + 2) * ((d + 2) * 2 ^ (k - 2)) :=
          Nat.mul_le_mul (by omega) h1
      _ = (d + 2) ^ 2 * 2 ^ (k - 2) := by ring
      _ ≤ s := h2km2
  have h_reads : Fintype.card (Mon ι d) *
      (Fintype.card (Mon ι d) + d * (Fintype.card ι + d)) ≤ s := by
    let a := 2 * Fintype.card ι + 2
    have hka : a + (k - a) = k := by omega
    have h_split : (d + 2) ^ a * 2 ^ (k - a) ≤ s := by
      calc (d + 2) ^ a * 2 ^ (k - a)
          ≤ (d + 2) ^ a * (d + 2) ^ (k - a) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = (d + 2) ^ k := by rw [← pow_add, hka]
        _ ≤ s := hds
    have h_2ka : Fintype.card ι + 2 ≤ 2 ^ (k - a) :=
      le_trans (by omega : Fintype.card ι + 2 ≤ k - a) Nat.lt_two_pow_self.le
    have hm1 : Fintype.card (Mon ι d) ≤ (d + 2) ^ (Fintype.card ι + 2) :=
      hM_le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hd1 : d * (Fintype.card ι + d) ≤ (d + 2) ^ 2 * (Fintype.card ι + 1) := by
      have h3 : 2 * Fintype.card ι ≤ (d + 2) * Fintype.card ι :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : (d + 2) * Fintype.card ι + (d + 2) = (d + 2) * (Fintype.card ι + 1) := by ring
      have h5 : Fintype.card ι + d ≤ (d + 2) * (Fintype.card ι + 1) := by omega
      calc d * (Fintype.card ι + d)
          ≤ (d + 2) * ((d + 2) * (Fintype.card ι + 1)) := Nat.mul_le_mul (by omega) h5
        _ = (d + 2) ^ 2 * (Fintype.card ι + 1) := by ring
    have hd2 : (d + 2) ^ 2 ≤ (d + 2) ^ (Fintype.card ι + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hd3 : d * (Fintype.card ι + d) ≤
        (d + 2) ^ (Fintype.card ι + 2) * (Fintype.card ι + 1) :=
      hd1.trans (Nat.mul_le_mul_right _ hd2)
    have h_inner : Fintype.card (Mon ι d) + d * (Fintype.card ι + d) ≤
        (d + 2) ^ (Fintype.card ι + 2) * 2 ^ (k - a) := by
      calc Fintype.card (Mon ι d) + d * (Fintype.card ι + d)
          ≤ (d + 2) ^ (Fintype.card ι + 2) * 1 +
              (d + 2) ^ (Fintype.card ι + 2) * (Fintype.card ι + 1) := by
            rw [mul_one]; exact Nat.add_le_add hm1 hd3
        _ = (d + 2) ^ (Fintype.card ι + 2) * (Fintype.card ι + 2) := by ring
        _ ≤ (d + 2) ^ (Fintype.card ι + 2) * 2 ^ (k - a) := Nat.mul_le_mul_left _ h_2ka
    calc Fintype.card (Mon ι d) * (Fintype.card (Mon ι d) + d * (Fintype.card ι + d))
        ≤ (d + 2) ^ Fintype.card ι * ((d + 2) ^ (Fintype.card ι + 2) * 2 ^ (k - a)) :=
          Nat.mul_le_mul hM_le h_inner
      _ = (d + 2) ^ a * 2 ^ (k - a) := by
          rw [← mul_assoc, ← pow_add]
          congr 2; omega
      _ ≤ s := h_split
  exact ⟨hd_le_s, hM_le_s, h_comp, h_probe, h_reads⟩

private theorem engineScales_proof : EngineScales := by
  obtain ⟨N0, hN0⟩ := exists_pow_le_exp 25000
  intro ι _ C c S
  let k : ℕ := max (4 * Fintype.card ι + 20) (N0 + C + c + S + Fintype.card ι + 20000)
  refine ⟨k, fun d s hds => ?_⟩
  have h2k_le_s : 2 ^ k ≤ s :=
    (Nat.pow_le_pow_left (by omega : 2 ≤ d + 2) k).trans hds
  have hk_le_s : k ≤ s := Nat.lt_two_pow_self.le.trans h2k_le_s
  have hs10000 : 10000 ≤ s := by omega
  have hsS : S ≤ s := by omega
  have hN0s : N0 ≤ s := by omega
  have hcs : c ≤ s := by omega
  have hιs : Fintype.card ι ≤ s := by omega
  have hpow_exp : (s : ℝ) ^ 25000 ≤ exp (s : ℝ) := hN0 s hN0s
  obtain ⟨hd_le_s, hM_le_s, h_comp, h_probe, h_reads⟩ :=
    engine_poly_bounds (ι := ι) (C := C) (by omega) (by omega) hds
  refine ⟨hsS, fun p hp B hB => ?_⟩
  obtain ⟨h_jets_ge, h_jets_poly, h_hge, h_good⟩ :=
    engine_jets_and_good hs10000 hcs hp hB
  obtain ⟨h_rank, h_lo_frame, h_lo_loc, h_hi_frame, h_hi_loc⟩ :=
    engine_frames_and_locs (ι := ι) (p := p) hs10000 hcs hd_le_s hιs hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    engine_degree hs10000 hd_le_s hM_le_s,
    engine_complexity hs10000 hd_le_s hιs hM_le_s,
    h_jets_ge, h_jets_poly,
    engine_aux hs10000 hcs hp hB,
    h_hge,
    engine_height hs10000 hcs hp hB hpow_exp,
    h_good,
    engine_action hs10000 hB hM_le_s,
    h_rank, h_lo_frame, h_lo_loc, h_hi_frame, h_hi_loc⟩
  · -- n_ge
    rw [level, primary, digits_def, extra_def]
    have hs_pos : 0 < s := by omega
    have h2 : 2 ≤ p.val ^ (s ^ 20000) :=
      p.prop.two_le.trans (Nat.le_self_pow (Nat.ne_of_gt (Nat.pow_pos hs_pos)) p.val)
    exact h2.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · -- lo_ge
    rw [small_def]
    exact Nat.le_self_pow (Nat.ne_of_gt (Nat.pow_pos (by omega : 0 < s))) 2
  · -- lo_ge'
    rw [small_def]
    have h2 : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
    have h3 : 2 ^ s ≤ 2 ^ (s ^ 120) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by decide) s)
    exact hd_le_s.trans (h2.trans h3)
  · -- hi_ge
    rw [small_def, large_def]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by decide))
  · -- comparison
    rw [cost]; exact_mod_cast h_comp
  · -- probe
    rw [cost]; exact_mod_cast h_probe
  · -- reads_inv
    rw [cost]
    have hlog := log_nat_le_self (Fintype.card (Mon ι d))
    have hcast : ((Fintype.card (Mon ι d) : ℝ) *
        ((Fintype.card (Mon ι d) : ℝ) + (d : ℝ) * ((Fintype.card ι : ℝ) + (d : ℝ)))) ≤ (s : ℝ) := by
      exact_mod_cast h_reads
    have hM0 : (0 : ℝ) ≤ (Fintype.card (Mon ι d) : ℝ) := by positivity
    nlinarith only [hlog, hcast, hM0]

end LoopDScalesProof

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_nine_R2_H2_R1_H1_R1_H3_R1.H1 :=
  ⟨engineScales_proof, worldScales_proof⟩
