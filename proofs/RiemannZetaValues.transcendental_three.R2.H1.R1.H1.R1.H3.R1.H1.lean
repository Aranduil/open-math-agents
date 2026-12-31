import OMAReductions.R_RiemannZetaValues_transcendental_three_R2_H1_R1_H1_R1_H3_R1

/-!
-- Source: https://github.com/openai/math/tree/0a7d702/lean/OAI/NumberTheory/Transcendence
-- Credit: OpenAI (openai/math, commit 0a7d702, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (<= 4 levels below H1).
-/

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.LoopD.Scales ===
section
namespace OAI.NumberTheory.Transcendence.LoopD
open Mobile PolyAction MixedTate.Kalman Filter Real
private lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith
private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
private lemma log_le_self {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  linarith [Real.log_le_sub_one_of_pos hx]
private lemma two_pow_ge_exp_half (n : ℕ) : Real.exp ((n : ℝ) / 2) ≤ (2 : ℝ) ^ n := by
  have h : (n : ℝ) / 2 ≤ (n : ℝ) * Real.log 2 := by
    have := mul_le_mul_of_nonneg_left log_two_ge_half (Nat.cast_nonneg n)
    linarith
  calc Real.exp ((n : ℝ) / 2) ≤ Real.exp ((n : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h
    _ = (2 : ℝ) ^ n := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
private lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  calc (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (n : ℝ) := Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg n); linarith)
private lemma two_pow_pow_le_exp (s k : ℕ) : (2 : ℝ) ^ (s ^ k) ≤ Real.exp ((s : ℝ) ^ k) := by
  simpa [Nat.cast_pow] using two_pow_le_exp (s ^ k)
private lemma two_pow_pow_ge_exp_half (s k : ℕ) : Real.exp ((s : ℝ) ^ k / 2) ≤ (2 : ℝ) ^ (s ^ k) := by
  simpa [Nat.cast_pow] using two_pow_ge_exp_half (s ^ k)
private lemma s_pow_mul_le {s : ℕ} (hs : 100 ≤ s) {a b : ℕ} (hab : a + 1 ≤ b) (c : ℝ) (hc : c ≤ s) :
    c * (s : ℝ) ^ a ≤ (s : ℝ) ^ b := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have h1 : c * (s : ℝ) ^ a ≤ (s : ℝ) * (s : ℝ) ^ a :=
    mul_le_mul_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg s) a)
  rw [← pow_succ'] at h1
  exact h1.trans (pow_le_pow_right₀ hs1 hab)
private lemma s_pow_mul_le_half {s : ℕ} (hs : 100 ≤ s) {a b : ℕ} (hab : a + 1 ≤ b) (c : ℝ) (hc : 2 * c ≤ s) :
    c * (s : ℝ) ^ a ≤ (s : ℝ) ^ b / 2 := by
  have h := s_pow_mul_le hs hab (2 * c) hc
  linarith
private lemma s_pow_le_half {s : ℕ} (hs : 100 ≤ s) {a b : ℕ} (hab : a + 1 ≤ b) :
    (s : ℝ) ^ a ≤ (s : ℝ) ^ b / 2 := by
  have hsR : (100 : ℝ) ≤ s := by exact_mod_cast hs
  simpa using s_pow_mul_le_half hs hab 1 (by linarith)
private lemma level_le_exp_s21000 {s : ℕ} (hs : 100 ≤ s) {p : Nat.Primes} (hp : p.val ≤ s) :
    (level s p : ℝ) ≤ Real.exp ((s : ℝ) ^ 21000) := by
  rw [level, primary, digits_def, extra_def]
  push_cast
  have hsR : (100 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hpR : (p.val : ℝ) ≤ s := by exact_mod_cast hp
  have h1 : (p.val : ℝ) ^ (s ^ 20000) ≤ Real.exp ((s : ℝ) ^ 20001) := by
    have hlogp : Real.log (p.val : ℝ) ≤ s := (log_le_self hp_pos).trans hpR
    have heq : (p.val : ℝ) ^ (s ^ 20000) = Real.exp (((s ^ 20000 : ℕ) : ℝ) * Real.log (p.val : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log hp_pos]
    rw [heq]
    apply Real.exp_le_exp.mpr
    push_cast
    have hmul : (s : ℝ) ^ 20000 * Real.log (p.val : ℝ) ≤ (s : ℝ) ^ 20000 * (s : ℝ) :=
      mul_le_mul_of_nonneg_left hlogp (pow_nonneg (Nat.cast_nonneg s) 20000)
    have hpow : (s : ℝ) ^ 20000 * (s : ℝ) ≤ (s : ℝ) ^ 20001 := by
      rw [mul_comm]; exact s_pow_mul_le hs (by omega) s le_rfl
    linarith
  have h2 : (2 : ℝ) ^ (s ^ 5000) + 1 ≤ Real.exp (2 * (s : ℝ) ^ 5000) := by
    have h2e : (2 : ℝ) ^ (s ^ 5000) ≤ Real.exp ((s : ℝ) ^ 5000) := two_pow_pow_le_exp s 5000
    have h1e : (1 : ℝ) ≤ Real.exp ((s : ℝ) ^ 5000) := Real.one_le_exp (pow_nonneg (Nat.cast_nonneg s) _)
    have h2s : (2 : ℝ) ≤ Real.exp ((s : ℝ) ^ 5000) := by
      have : (2 : ℝ) ≤ (s : ℝ) ^ 5000 := by
        have := pow_le_pow_right₀ hs1 (show 1 ≤ 5000 by omega); linarith
      linarith [Real.add_one_le_exp ((s : ℝ) ^ 5000)]
    have he : Real.exp (2 * (s : ℝ) ^ 5000) = Real.exp ((s : ℝ) ^ 5000) * Real.exp ((s : ℝ) ^ 5000) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul : Real.exp ((s : ℝ) ^ 5000) + 1 ≤ Real.exp ((s : ℝ) ^ 5000) * 2 := by linarith
    have hmul2 : Real.exp ((s : ℝ) ^ 5000) * 2 ≤ Real.exp ((s : ℝ) ^ 5000) * Real.exp ((s : ℝ) ^ 5000) :=
      mul_le_mul_of_nonneg_left h2s (Real.exp_nonneg _)
    linarith
  refine (mul_le_mul h1 h2 (by positivity) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ha : (s : ℝ) ^ 20001 ≤ (s : ℝ) ^ 21000 / 2 := s_pow_le_half hs (by omega)
  have hb : 2 * (s : ℝ) ^ 5000 ≤ (s : ℝ) ^ 21000 / 2 := s_pow_mul_le_half hs (by omega) 2 (by linarith)
  linarith
private lemma level_ge_two_pow_s20000 {s : ℕ} {p : Nat.Primes} :
    (2 : ℝ) ^ (s ^ 20000) ≤ (level s p : ℝ) := by
  rw [level, primary, digits_def, extra_def]
  push_cast
  have hp2 : (2 : ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
  have h1 : (2 : ℝ) ^ (s ^ 20000) ≤ (p.val : ℝ) ^ (s ^ 20000) :=
    pow_le_pow_left₀ (by norm_num) hp2 _
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (s ^ 5000) + 1 := by
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (s ^ 5000) := pow_nonneg (by norm_num) _
    linarith
  calc (2 : ℝ) ^ (s ^ 20000) = (2 : ℝ) ^ (s ^ 20000) * 1 := (mul_one _).symm
    _ ≤ (p.val : ℝ) ^ (s ^ 20000) * ((2 : ℝ) ^ (s ^ 5000) + 1) :=
      mul_le_mul h1 h2 (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)
private lemma alphabet_le_exp {s : ℕ} :
    (alphabet s : ℝ) ≤ Real.exp ((s : ℝ) ^ 10000) := by
  rw [alphabet_def]; push_cast
  exact two_pow_pow_le_exp s 10000
private lemma alphabet_ge_exp_half {s : ℕ} :
    Real.exp ((s : ℝ) ^ 10000 / 2) ≤ (alphabet s : ℝ) := by
  rw [alphabet_def]; push_cast
  exact two_pow_pow_ge_exp_half s 10000
theorem WorldScales.assemblyStep : WorldScales := by
  unfold WorldScales
  rw [Filter.eventually_atTop]
  refine ⟨1000000, fun s hs p hp B hB b _ _ hb => ?_⟩
  have hsR : (1000000 : ℝ) ≤ s := by exact_mod_cast hs
  have hs100 : 100 ≤ s := by omega
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  have hB_pos : (0 : ℝ) < B := by linarith
  have hb' : 0 < Fintype.card b := Fintype.card_pos
  have hbR : (Fintype.card b : ℝ) ≤ s := by exact_mod_cast hb
  have h21000_exp : (s : ℝ) ^ 21000 ≤ Real.exp (s : ℝ) := by
    have hlog : Real.log (s : ℝ) ≤ (s : ℝ) / 65536 + 16 := by
      have hdiv : (s : ℝ) = ((s : ℝ) / (2 : ℝ) ^ 16) * (2 : ℝ) ^ 16 := by ring
      rw [hdiv, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h1 : Real.log ((s : ℝ) / (2 : ℝ) ^ 16) ≤ (s : ℝ) / (2 : ℝ) ^ 16 := log_le_self (by positivity)
      have h2 : (16 : ℕ) * Real.log 2 ≤ 16 := by push_cast; linarith [log_two_le_one]
      norm_num at h1 h2 ⊢
      linarith
    have hmul : (21000 : ℝ) * Real.log (s : ℝ) ≤ s := by linarith
    have heq : (s : ℝ) ^ 21000 = Real.exp ((21000 : ℝ) * Real.log (s : ℝ)) := by
      rw [show (21000 : ℝ) = ((21000 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hs_pos]
    rw [heq]
    exact Real.exp_le_exp.mpr hmul
  have hlev_le : (level s p : ℝ) ≤ Real.exp ((s : ℝ) ^ 21000) := level_le_exp_s21000 hs100 hp
  have hlev_ge : (2 : ℝ) ^ (s ^ 20000) ≤ (level s p : ℝ) := level_ge_two_pow_s20000
  have hlev_ge_exp : Real.exp ((s : ℝ) ^ 20000 / 2) ≤ (level s p : ℝ) :=
    (two_pow_pow_ge_exp_half s 20000).trans hlev_ge
  have halb_le : (alphabet s : ℝ) ≤ Real.exp ((s : ℝ) ^ 10000) := alphabet_le_exp
  have halb_ge : Real.exp ((s : ℝ) ^ 10000 / 2) ≤ (alphabet s : ℝ) := alphabet_ge_exp_half
  have hover : overhead s B = Real.exp ((s : ℝ) ^ 25000) * B := overhead_def s B
  have hprec : precision s = Real.exp ((s : ℝ) ^ 30000) := precision_def s
  have hhcap : hcap s B = precision s * B / Real.exp ((s : ℝ) ^ 90) := hcap_def s B
  have hampF : ampFrame s = (s : ℝ) ^ 12000 := ampFrame_def s
  refine ⟨⟨hb', hb, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    change Real.exp ((s : ℝ) ^ 1000) ≤ (alphabet s : ℝ)
    exact (Real.exp_le_exp.mpr (s_pow_le_half hs100 (by omega))).trans halb_ge
  ·
    change Real.exp ((s : ℝ) ^ 250) ≤ (level s p : ℝ)
    exact (Real.exp_le_exp.mpr (s_pow_le_half hs100 (by omega))).trans hlev_ge_exp
  ·
    change (level s p : ℝ) ≤ Real.exp (overhead s B)
    rw [hover]
    refine hlev_le.trans (Real.exp_le_exp.mpr ?_)
    have h1 : (s : ℝ) ^ 21000 ≤ Real.exp ((s : ℝ) ^ 25000) := by
      have : (s : ℝ) ^ 21000 ≤ (s : ℝ) ^ 25000 := pow_le_pow_right₀ hs1 (by omega)
      linarith [Real.add_one_le_exp ((s : ℝ) ^ 25000)]
    exact h1.trans (le_mul_of_one_le_right (Real.exp_nonneg _) hB)
  ·
    change (alphabet s : ℝ) ^ (Fintype.card b + 10) ≤ overhead s B
    rw [hover]
    have h1 : (alphabet s : ℝ) ^ (Fintype.card b + 10) ≤ Real.exp (((Fintype.card b + 10 : ℕ) : ℝ) * (s : ℝ) ^ 10000) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) halb_le _
    refine h1.trans ((Real.exp_le_exp.mpr ?_).trans (le_mul_of_one_le_right (Real.exp_nonneg _) hB))
    push_cast
    have h2 : (Fintype.card b : ℝ) + 10 ≤ 2 * s := by linarith
    have h3 : ((Fintype.card b : ℝ) + 10) * (s : ℝ) ^ 10000 ≤ 2 * ((s : ℝ) * (s : ℝ) ^ 10000) := by
      have := mul_le_mul_of_nonneg_right h2 (pow_nonneg hs_pos.le 10000)
      linarith
    have h4 : (s : ℝ) * (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 10001 := s_pow_mul_le hs100 (by omega) s le_rfl
    have h5 : 2 * (s : ℝ) ^ 10001 ≤ (s : ℝ) ^ 25000 := s_pow_mul_le hs100 (by omega) 2 (by linarith)
    linarith
  ·
    rw [hampF]
    exact pow_le_pow_right₀ hs1 (by omega)
  ·
    change Real.exp (100 * ampFrame s) ≤ (level s p : ℝ)
    rw [hampF]
    exact (Real.exp_le_exp.mpr (s_pow_mul_le_half hs100 (by omega) 100 (by linarith))).trans hlev_ge_exp
  ·
    change (alphabet s : ℝ) ^ 1000 * overhead s B ≤ 2 * (precision s * B)
    rw [hover, hprec]
    have h1 : (alphabet s : ℝ) ^ 1000 ≤ Real.exp ((1000 : ℝ) * (s : ℝ) ^ 10000) := by
      rw [show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) halb_le 1000
    have h2 : (alphabet s : ℝ) ^ 1000 * Real.exp ((s : ℝ) ^ 25000) ≤ Real.exp ((s : ℝ) ^ 30000) := by
      refine (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha : (1000 : ℝ) * (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 30000 / 2 := s_pow_mul_le_half hs100 (by omega) 1000 (by linarith)
      have hb' : (s : ℝ) ^ 25000 ≤ (s : ℝ) ^ 30000 / 2 := s_pow_le_half hs100 (by omega)
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hB_pos.le
    have h4 : 0 ≤ Real.exp ((s : ℝ) ^ 30000) * B := mul_nonneg (Real.exp_nonneg _) hB_pos.le
    linarith
  ·
    change Real.exp ((s : ℝ) ^ 40) * ((alphabet s : ℝ) ^ 1000 * overhead s B) ≤ hcap s B
    rw [hover, hhcap, hprec, le_div_iff₀ (Real.exp_pos _)]
    have h1 : (alphabet s : ℝ) ^ 1000 ≤ Real.exp ((1000 : ℝ) * (s : ℝ) ^ 10000) := by
      rw [show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) halb_le 1000
    have h2 : Real.exp ((s : ℝ) ^ 40) * (alphabet s : ℝ) ^ 1000 * Real.exp ((s : ℝ) ^ 25000) * Real.exp ((s : ℝ) ^ 90) ≤
        Real.exp ((s : ℝ) ^ 30000) := by
      have hmul : Real.exp ((s : ℝ) ^ 40) * (alphabet s : ℝ) ^ 1000 ≤
          Real.exp ((s : ℝ) ^ 40) * Real.exp ((1000 : ℝ) * (s : ℝ) ^ 10000) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      have hmul2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg ((s : ℝ) ^ 25000))) (Real.exp_nonneg ((s : ℝ) ^ 90))
      refine hmul2.trans ?_
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha : (s : ℝ) ^ 40 ≤ (s : ℝ) ^ 29999 := pow_le_pow_right₀ hs1 (by omega)
      have hb' : (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 29999 := pow_le_pow_right₀ hs1 (by omega)
      have hc : (s : ℝ) ^ 25000 ≤ (s : ℝ) ^ 29999 := pow_le_pow_right₀ hs1 (by omega)
      have hd : (s : ℝ) ^ 90 ≤ (s : ℝ) ^ 29999 := pow_le_pow_right₀ hs1 (by omega)
      have he : (1003 : ℝ) * (s : ℝ) ^ 29999 ≤ (s : ℝ) ^ 30000 := s_pow_mul_le hs100 (by omega) 1003 (by linarith)
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hB_pos.le
    have heq : Real.exp ((s : ℝ) ^ 40) * ((alphabet s : ℝ) ^ 1000 * (Real.exp ((s : ℝ) ^ 25000) * B)) * Real.exp ((s : ℝ) ^ 90) =
        Real.exp ((s : ℝ) ^ 40) * (alphabet s : ℝ) ^ 1000 * Real.exp ((s : ℝ) ^ 25000) * Real.exp ((s : ℝ) ^ 90) * B := by ring
    linarith
  ·
    have hpos : (0 : ℝ) < alphabet s := lt_of_lt_of_le (Real.exp_pos _) halb_ge
    have h1 : Real.log (alphabet s) ≤ (s : ℝ) ^ 10000 := by
      simpa [Real.log_exp] using Real.log_le_log hpos halb_le
    exact h1.trans ((pow_le_pow_right₀ hs1 (by omega)).trans h21000_exp)
  ·
    have hpos : (0 : ℝ) < level s p := lt_of_lt_of_le (Real.exp_pos _) hlev_ge_exp
    have h1 : Real.log (level s p) ≤ (s : ℝ) ^ 21000 := by
      simpa [Real.log_exp] using Real.log_le_log hpos hlev_le
    exact h1.trans h21000_exp
  ·
    have h1 : (2 : ℝ) ^ s * (alphabet s : ℝ) ^ 100 ≤ Real.exp (s : ℝ) * Real.exp ((100 : ℝ) * (s : ℝ) ^ 10000) := by
      have ha : (alphabet s : ℝ) ^ 100 ≤ Real.exp ((100 : ℝ) * (s : ℝ) ^ 10000) := by
        rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) halb_le 100
      exact mul_le_mul (two_pow_le_exp s) ha (pow_nonneg (Nat.cast_nonneg _) 100) (Real.exp_nonneg _)
    refine h1.trans ?_
    rw [← Real.exp_add]
    refine (Real.exp_le_exp.mpr ?_).trans hlev_ge_exp
    have ha : (s : ℝ) ≤ (s : ℝ) ^ 10000 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 10000 by omega)
    have hb' : (101 : ℝ) * (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 20000 / 2 := s_pow_mul_le_half hs100 (by omega) 101 (by linarith)
    linarith
  ·
    unfold bits
    rw [hover]
    have hpos : (0 : ℝ) < level s p := lt_of_lt_of_le (Real.exp_pos _) hlev_ge_exp
    have hl : Real.log (level s p) ≤ (s : ℝ) ^ 21000 := by
      simpa [Real.log_exp] using Real.log_le_log hpos hlev_le
    have h1 : 10 * (2 : ℝ) ^ s ≤ Real.exp ((s : ℝ) ^ 25000) / 2 := by
      have h2s : (2 : ℝ) ^ s ≤ Real.exp (s : ℝ) := two_pow_le_exp s
      have h20 : (20 : ℝ) ≤ Real.exp (s : ℝ) := by linarith [Real.add_one_le_exp (s : ℝ)]
      have hprod : 20 * (2 : ℝ) ^ s ≤ Real.exp (2 * (s : ℝ)) := by
        rw [show 2 * (s : ℝ) = (s : ℝ) + (s : ℝ) by ring, Real.exp_add]
        exact mul_le_mul h20 h2s (pow_nonneg (by norm_num) _) (Real.exp_nonneg _)
      have h2s_le : 2 * (s : ℝ) ≤ (s : ℝ) ^ 25000 := by
        simpa using s_pow_mul_le hs100 (show 1 + 1 ≤ 25000 by omega) 2 (by linarith)
      linarith [hprod.trans (Real.exp_le_exp.mpr h2s_le)]
    have h2 : (s : ℝ) ^ 21000 ≤ Real.exp ((s : ℝ) ^ 25000) / 2 := by
      have h21 : (s : ℝ) ^ 21000 ≤ (s : ℝ) ^ 25000 / 2 := s_pow_le_half hs100 (by omega)
      linarith [Real.add_one_le_exp ((s : ℝ) ^ 25000)]
    have hm1 := mul_le_mul_of_nonneg_right h1 hB_pos.le
    have hm2 := h2.trans (le_mul_of_one_le_right (by positivity) hB)
    linarith
  ·
    rw [hover, hprec]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (pow_le_pow_right₀ hs1 (by omega))) hB_pos.le
  ·
    change (lastWidth s : ℝ) ≤ (alphabet s : ℝ) ^ (1 - (s : ℝ)⁻¹)
    rw [lastWidth_def, alphabet_def]
    push_cast
    have h1 : (2 : ℝ) ^ (s ^ 6000) = (2 : ℝ) ^ (((s ^ 6000 : ℕ) : ℝ)) := (Real.rpow_natCast 2 _).symm
    have h2 : ((2 : ℝ) ^ (s ^ 10000)) ^ (1 - (s : ℝ)⁻¹) = (2 : ℝ) ^ (((s ^ 10000 : ℕ) : ℝ) * (1 - (s : ℝ)⁻¹)) := by
      rw [← Real.rpow_natCast 2, ← Real.rpow_mul (by norm_num)]
    rw [h1, h2]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    have hinv : (s : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hs_pos (by norm_num)]; linarith
    have hhalf : (s : ℝ) ^ 6000 ≤ (s : ℝ) ^ 10000 / 2 := s_pow_le_half hs100 (by omega)
    have hmul : (s : ℝ) ^ 10000 * (1 / 2 : ℝ) ≤ (s : ℝ) ^ 10000 * (1 - (s : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hs_pos.le 10000)
    linarith
  ·
    change (primary s p : ℝ) * 2 ^ s / (level s p : ℝ) ≤ Real.exp (-(s : ℝ) ^ 250)
    rw [level]
    push_cast
    have hprim_pos : (0 : ℝ) < primary s p := by
      rw [primary]; exact_mod_cast Nat.pow_pos p.prop.pos
    have heq : (primary s p : ℝ) * 2 ^ s / ((primary s p : ℝ) * (extra s : ℝ)) = 2 ^ s / (extra s : ℝ) := by
      field_simp [hprim_pos.ne']
    rw [heq, extra_def]
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have h1 : (2 : ℝ) ^ s * Real.exp ((s : ℝ) ^ 250) ≤ Real.exp ((s : ℝ) ^ 5000 / 2) := by
      refine (mul_le_mul_of_nonneg_right (two_pow_le_exp s) (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha : (s : ℝ) ≤ (s : ℝ) ^ 250 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 250 by omega)
      have hb' : 2 * (s : ℝ) ^ 250 ≤ (s : ℝ) ^ 5000 / 2 := s_pow_mul_le_half hs100 (by omega) 2 (by linarith)
      linarith
    have h2 : Real.exp ((s : ℝ) ^ 5000 / 2) ≤ (2 : ℝ) ^ (s ^ 5000) := two_pow_pow_ge_exp_half s 5000
    have h3 : (2 : ℝ) ^ s ≤ ((2 : ℝ) ^ (s ^ 5000) + 1) * Real.exp (-(s : ℝ) ^ 250) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      linarith
    simpa [mul_comm] using h3
  ·
    change Real.exp ((s : ℝ) ^ 10) * hcap s B + bits s B ≤ precision s * B
    rw [hhcap, hprec]; unfold bits
    have h1 : Real.exp ((s : ℝ) ^ 10) * (Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 90)) ≤
        Real.exp ((s : ℝ) ^ 30000) * B / 2 := by
      have hdiv : Real.exp ((s : ℝ) ^ 10) / Real.exp ((s : ℝ) ^ 90) ≤ 1 / 2 := by
        rw [div_le_iff₀ (Real.exp_pos _)]
        have : Real.exp ((s : ℝ) ^ 10) * 2 ≤ Real.exp ((s : ℝ) ^ 90) := by
          have h2 : (2 : ℝ) ≤ Real.exp (1 : ℝ) := by linarith [Real.add_one_le_exp (1 : ℝ)]
          refine (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)).trans ?_
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have ha : (s : ℝ) ^ 10 ≤ (s : ℝ) ^ 90 / 2 := s_pow_le_half hs100 (by omega)
          have hb' : (1 : ℝ) ≤ (s : ℝ) ^ 90 / 2 := by
            have := pow_le_pow_right₀ hs1 (show 1 ≤ 90 by omega); linarith
          linarith
        linarith
      have hmul := mul_le_mul_of_nonneg_right hdiv (mul_nonneg (Real.exp_nonneg ((s : ℝ) ^ 30000)) hB_pos.le)
      have heq1 : Real.exp ((s : ℝ) ^ 10) * (Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 90)) =
          Real.exp ((s : ℝ) ^ 10) / Real.exp ((s : ℝ) ^ 90) * (Real.exp ((s : ℝ) ^ 30000) * B) := by ring
      linarith
    have h2 : (2 : ℝ) ^ s * B ≤ Real.exp ((s : ℝ) ^ 30000) * B / 2 := by
      have h2s : (2 : ℝ) ^ s * 2 ≤ Real.exp ((s : ℝ) ^ 30000) := by
        have h2e : (2 : ℝ) ^ s ≤ Real.exp (s : ℝ) := two_pow_le_exp s
        have h21 : (2 : ℝ) ≤ Real.exp (1 : ℝ) := by linarith [Real.add_one_le_exp (1 : ℝ)]
        refine (mul_le_mul h2e h21 (by norm_num) (Real.exp_nonneg _)).trans ?_
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have ha : (s : ℝ) ≤ (s : ℝ) ^ 30000 / 2 := by simpa using s_pow_le_half hs100 (show 1 + 1 ≤ 30000 by omega)
        have hb' : (1 : ℝ) ≤ (s : ℝ) ^ 30000 / 2 := by
          have := pow_le_pow_right₀ hs1 (show 1 ≤ 30000 by omega); linarith
        linarith
      have := mul_le_mul_of_nonneg_right h2s hB_pos.le
      linarith
    linarith
  ·
    change ((200 * Fintype.card b * alphabet s : ℕ) : ℝ) ≤ (alphabet s : ℝ) ^ 100
    push_cast
    have ha1 : (1 : ℝ) ≤ alphabet s := (Real.one_le_exp (by positivity)).trans halb_ge
    have h200 : 200 * (Fintype.card b : ℝ) ≤ alphabet s := by
      have h1 : 200 * (Fintype.card b : ℝ) ≤ 200 * (s : ℝ) := by linarith
      have h2 : 200 * (s : ℝ) ≤ (s : ℝ) ^ 10000 / 2 := by
        simpa using s_pow_mul_le_half hs100 (show 1 + 1 ≤ 10000 by omega) 200 (by linarith)
      have h3 : (s : ℝ) ^ 10000 / 2 ≤ Real.exp ((s : ℝ) ^ 10000 / 2) := by
        linarith [Real.add_one_le_exp ((s : ℝ) ^ 10000 / 2)]
      exact ((h1.trans h2).trans h3).trans halb_ge
    have h2 : 200 * (Fintype.card b : ℝ) * (alphabet s : ℝ) ≤ (alphabet s : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right h200 (Nat.cast_nonneg _)
    exact h2.trans (pow_le_pow_right₀ ha1 (by omega))
  ·
    change ((200 * Fintype.card b * alphabet s : ℕ) : ℝ) * 2 ^ s / (level s p : ℝ) ≤
      Real.exp (-100 * ampFrame s)
    rw [hampF]
    have hlev_pos : (0 : ℝ) < level s p := lt_of_lt_of_le (Real.exp_pos _) hlev_ge_exp
    rw [div_le_iff₀ hlev_pos, show (-100 : ℝ) * (s : ℝ) ^ 12000 = -(100 * (s : ℝ) ^ 12000) by ring,
        mul_comm (Real.exp _), Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    push_cast
    have h1 : 200 * (Fintype.card b : ℝ) * (alphabet s : ℝ) * (2 : ℝ) ^ s * Real.exp (100 * (s : ℝ) ^ 12000) ≤
        Real.exp (2 * (s : ℝ) ^ 12000 + 100 * (s : ℝ) ^ 12000) := by
      have h200 : 200 * (Fintype.card b : ℝ) ≤ Real.exp (s : ℝ) := by
        have h1' : 200 * (Fintype.card b : ℝ) ≤ 200 * (s : ℝ) := by linarith
        have h2' : 200 * (s : ℝ) ≤ (s : ℝ) ^ 2 := by
          simpa using s_pow_mul_le hs100 (show 1 + 1 ≤ 2 by omega) 200 (by linarith)
        have hsq : (s : ℝ) ^ 2 ≤ Real.exp (s : ℝ) := (pow_le_pow_right₀ hs1 (by omega)).trans h21000_exp
        exact (h1'.trans h2').trans hsq
      have hprod : 200 * (Fintype.card b : ℝ) * (alphabet s : ℝ) * (2 : ℝ) ^ s ≤
          Real.exp (s : ℝ) * Real.exp ((s : ℝ) ^ 10000) * Real.exp (s : ℝ) := by
        exact mul_le_mul (mul_le_mul h200 halb_le (Nat.cast_nonneg _) (Real.exp_nonneg _))
          (two_pow_le_exp s) (pow_nonneg (by norm_num) _) (by positivity)
      refine (mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha : (s : ℝ) ≤ (s : ℝ) ^ 12000 / 2 := by simpa using s_pow_le_half hs100 (show 1 + 1 ≤ 12000 by omega)
      have hb' : (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 12000 := pow_le_pow_right₀ hs1 (by omega)
      linarith
    refine h1.trans ((Real.exp_le_exp.mpr ?_).trans hlev_ge_exp)
    have ha : (102 : ℝ) * (s : ℝ) ^ 12000 ≤ (s : ℝ) ^ 20000 / 2 := s_pow_mul_le_half hs100 (by omega) 102 (by linarith)
    linarith
namespace Engine
set_option maxHeartbeats 800000 in
theorem EngineScales.assemblyStep : EngineScales := by
  intro ι _ C c S
  refine ⟨20 * (Fintype.card ι + 1) + C + c + S + 2000, fun d s hs => ?_⟩
  set k := 20 * (Fintype.card ι + 1) + C + c + S + 2000
  have h2k : 2 ^ k ≤ s := (Nat.pow_le_pow_left (by omega : 2 ≤ d + 2) k).trans hs
  have hks : k ≤ s := (Nat.lt_two_pow_self (n := k)).le.trans h2k
  have hs100 : 100 ≤ s := by omega
  have hs2000 : 2000 ≤ s := by omega
  have hsR : (2000 : ℝ) ≤ s := by exact_mod_cast hs2000
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  have hS : S ≤ s := by omega
  have hC : C ≤ s := by omega
  have hc : c ≤ s := by omega
  have hi : Fintype.card ι ≤ s := by omega
  have hdk : (d + 2) ^ (20 * (Fintype.card ι + 1)) ≤ s :=
    (Nat.pow_le_pow_right (by omega : 0 < d + 2) (by omega)).trans hs
  have hm := Mon.card_le ι d
  have hm_le_d2 : Fintype.card (Mon ι d) ≤ (d + 2) ^ Fintype.card ι :=
    hm.trans (Nat.pow_le_pow_left (by omega) _)
  have hm10 : (Fintype.card (Mon ι d)) ^ 10 ≤ s := by
    have h1 : (Fintype.card (Mon ι d)) ^ 10 ≤ ((d + 2) ^ Fintype.card ι) ^ 10 :=
      Nat.pow_le_pow_left hm_le_d2 10
    rw [← pow_mul] at h1
    exact h1.trans ((Nat.pow_le_pow_right (by omega : 0 < d + 2) (by omega)).trans hdk)
  have hd10 : (d + 2) ^ 10 ≤ s :=
    (Nat.pow_le_pow_right (by omega : 0 < d + 2) (by omega)).trans hdk
  have hds : d ≤ s := by
    have : d + 2 ≤ (d + 2) ^ 10 := Nat.le_self_pow (by omega) _
    omega
  have hm_pos : 0 < Fintype.card (Mon ι d) := Fintype.card_pos
  have hms : Fintype.card (Mon ι d) ≤ s := by
    have : Fintype.card (Mon ι d) ≤ (Fintype.card (Mon ι d)) ^ 10 := Nat.le_self_pow (by omega) _
    omega
  have hmsR : (Fintype.card (Mon ι d) : ℝ) ≤ s := by exact_mod_cast hms
  have hdR : (d : ℝ) ≤ s := by exact_mod_cast hds
  have hCR : (C : ℝ) ≤ s := by exact_mod_cast hC
  have hcR : (c : ℝ) ≤ s := by exact_mod_cast hc
  have hiR : (Fintype.card ι : ℝ) ≤ s := by exact_mod_cast hi
  refine ⟨hS, fun p hp B hB => ?_⟩
  have hB_pos : (0 : ℝ) < B := by linarith
  have hlev_le : (level s p : ℝ) ≤ Real.exp ((s : ℝ) ^ 21000) := level_le_exp_s21000 hs100 hp
  have hlev_ge : (2 : ℝ) ^ (s ^ 20000) ≤ (level s p : ℝ) := level_ge_two_pow_s20000
  have hlev_ge_exp : Real.exp ((s : ℝ) ^ 20000 / 2) ≤ (level s p : ℝ) :=
    (two_pow_pow_ge_exp_half s 20000).trans hlev_ge
  have halb_le : (alphabet s : ℝ) ≤ Real.exp ((s : ℝ) ^ 10000) := alphabet_le_exp
  have hsm_def : small s = 2 ^ (s ^ 120) := small_def s
  have hlg_def : large s = 2 ^ (s ^ 11000) := large_def s
  have hjt_def : jets s B = ⌈precision s * B / Real.exp ((s : ℝ) ^ 100)⌉₊ := jets_def s B
  have hover : overhead s B = Real.exp ((s : ℝ) ^ 25000) * B := overhead_def s B
  have hprec : precision s = Real.exp ((s : ℝ) ^ 30000) := precision_def s
  have hhcap : hcap s B = precision s * B / Real.exp ((s : ℝ) ^ 90) := hcap_def s B
  have hampF : ampFrame s = (s : ℝ) ^ 12000 := ampFrame_def s
  have hlg_ge_exp : Real.exp ((s : ℝ) ^ 11000 / 2) ≤ (large s : ℝ) := by
    rw [hlg_def]; push_cast; exact two_pow_pow_ge_exp_half s 11000
  have hlg_le_exp : (large s : ℝ) ≤ Real.exp ((s : ℝ) ^ 11000) := by
    rw [hlg_def]; push_cast; exact two_pow_pow_le_exp s 11000
  have hsm_ge_exp : Real.exp ((s : ℝ) ^ 120 / 2) ≤ (small s : ℝ) := by
    rw [hsm_def]; push_cast; exact two_pow_pow_ge_exp_half s 120
  have hsm_le_exp : (small s : ℝ) ≤ Real.exp ((s : ℝ) ^ 120) := by
    rw [hsm_def]; push_cast; exact two_pow_pow_le_exp s 120
  have hjt_ge : precision s * B / Real.exp ((s : ℝ) ^ 100) ≤ (jets s B : ℝ) := by
    rw [hjt_def]; exact Nat.le_ceil _
  have hjt_le : (jets s B : ℝ) ≤ 2 * (precision s * B / Real.exp ((s : ℝ) ^ 100)) := by
    rw [hjt_def]
    have hlt : (⌈precision s * B / Real.exp ((s : ℝ) ^ 100)⌉₊ : ℝ) <
        precision s * B / Real.exp ((s : ℝ) ^ 100) + 1 := Nat.ceil_lt_add_one (by rw [hprec]; positivity)
    have hge1 : (1 : ℝ) ≤ precision s * B / Real.exp ((s : ℝ) ^ 100) := by
      rw [hprec, one_le_div (Real.exp_pos _)]
      exact (Real.exp_le_exp.mpr (pow_le_pow_right₀ hs1 (by omega))).trans
        (le_mul_of_one_le_right (Real.exp_nonneg _) hB)
    linarith
  have hC2 : Fintype.card ι + C ≤ 2 ^ (Fintype.card ι + C + 1) := by
    have := Nat.lt_two_pow_self (n := Fintype.card ι + C + 1); omega
  have hcost_C : cost ι d C ≤ s := by
    unfold cost
    have h1 : d * (Fintype.card ι + C) ≤ (d + 2) * (Fintype.card ι + C) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (d + 2) * (Fintype.card ι + C) ≤ (d + 2) ^ 1 * (d + 2) ^ (Fintype.card ι + C + 1) := by
      rw [pow_one]
      exact Nat.mul_le_mul_left _ (hC2.trans (Nat.pow_le_pow_left (by omega : 2 ≤ d + 2) _))
    rw [← pow_add] at h2
    have h3 : (d + 2) ^ (1 + (Fintype.card ι + C + 1)) ≤ s :=
      (Nat.pow_le_pow_right (by omega : 0 < d + 2) (by omega)).trans hs
    exact_mod_cast h1.trans (h2.trans h3)
  have hcost_d : cost ι d d ≤ s := by
    unfold cost
    have h1 : d * (Fintype.card ι + d) ≤ (d + 2) ^ 2 * (Fintype.card ι + 1) := by
      have hd_le : d ≤ (d + 2) * (d + 2) :=
        (show d ≤ (d + 2) * 1 by omega).trans (Nat.mul_le_mul_left _ (by omega))
      have ha : d * Fintype.card ι ≤ (d + 2) * (d + 2) * Fintype.card ι :=
        Nat.mul_le_mul_right _ hd_le
      have hb : d * d ≤ (d + 2) * (d + 2) * 1 := by
        rw [mul_one]; exact Nat.mul_le_mul (by omega) (by omega)
      rw [mul_add, sq, mul_add]; omega
    have h2 : Fintype.card ι + 1 ≤ 2 ^ (Fintype.card ι + 1) := (Nat.lt_two_pow_self).le
    have h3 : (d + 2) ^ 2 * (Fintype.card ι + 1) ≤ (d + 2) ^ 2 * (d + 2) ^ (Fintype.card ι + 1) :=
      Nat.mul_le_mul_left _ (h2.trans (Nat.pow_le_pow_left (by omega : 2 ≤ d + 2) _))
    rw [← pow_add] at h3
    have h4 : (d + 2) ^ (2 + (Fintype.card ι + 1)) ≤ s :=
      (Nat.pow_le_pow_right (by omega : 0 < d + 2) (by omega)).trans hs
    exact_mod_cast h1.trans (h3.trans h4)
  have hreads : (Fintype.card (Mon ι d) : ℝ) * (Real.log (Fintype.card (Mon ι d)) + cost ι d d) ≤ s := by
    have hlogm : Real.log (Fintype.card (Mon ι d)) ≤ Fintype.card (Mon ι d) :=
      log_le_self (by exact_mod_cast hm_pos)
    have h1 : (Fintype.card (Mon ι d) : ℝ) * (Real.log (Fintype.card (Mon ι d)) + cost ι d d) ≤
        ((Fintype.card (Mon ι d) * (Fintype.card (Mon ι d) + d * (Fintype.card ι + d)) : ℕ) : ℝ) := by
      unfold cost; push_cast; gcongr
    refine h1.trans ?_
    exact_mod_cast (show Fintype.card (Mon ι d) * (Fintype.card (Mon ι d) + d * (Fintype.card ι + d)) ≤ s by
      have ha : Fintype.card (Mon ι d) ≤ (d + 2) ^ Fintype.card ι := hm_le_d2
      have hb1 : d * (Fintype.card ι + d) ≤ (d + 2) ^ (Fintype.card ι + 3) := by
        have h1' : d * (Fintype.card ι + d) ≤ (d + 2) ^ 2 * (Fintype.card ι + 1) := by
          have hd_le : d ≤ (d + 2) * (d + 2) :=
            (show d ≤ (d + 2) * 1 by omega).trans (Nat.mul_le_mul_left _ (by omega))
          have ha : d * Fintype.card ι ≤ (d + 2) * (d + 2) * Fintype.card ι :=
            Nat.mul_le_mul_right _ hd_le
          have hb : d * d ≤ (d + 2) * (d + 2) * 1 := by
            rw [mul_one]; exact Nat.mul_le_mul (by omega) (by omega)
          rw [mul_add, sq, mul_add]; omega
        have h2' : Fintype.card ι + 1 ≤ (d + 2) ^ (Fintype.card ι + 1) :=
          (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ d + 2) _)
        exact h1'.trans ((Nat.mul_le_mul_left _ h2').trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)))
      have hb2 : Fintype.card (Mon ι d) + d * (Fintype.card ι + d) ≤ 2 * (d + 2) ^ (Fintype.card ι + 3) := by
        have := ha.trans (Nat.pow_le_pow_right (by omega : 0 < d + 2) (show Fintype.card ι ≤ Fintype.card ι + 3 by omega))
        omega
      have hc' : Fintype.card (Mon ι d) * (Fintype.card (Mon ι d) + d * (Fintype.card ι + d)) ≤
          (d + 2) ^ Fintype.card ι * ((d + 2) * (d + 2) ^ (Fintype.card ι + 3)) := by
        refine Nat.mul_le_mul ha (hb2.trans (Nat.mul_le_mul_right _ (by omega)))
      rw [← pow_succ', ← pow_add] at hc'
      exact hc'.trans ((Nat.pow_le_pow_right (by omega : 0 < d + 2) (by omega)).trans hs))
  constructor
  ·
    rw [level, primary, digits_def, extra_def]
    have h1 : 1 ≤ p.val ^ (s ^ 20000) := Nat.one_le_pow _ _ p.prop.pos
    have h2 : 2 ≤ 2 ^ (s ^ 5000) + 1 := by
      have : 1 ≤ 2 ^ (s ^ 5000) := Nat.one_le_pow _ _ (by omega)
      omega
    exact (Nat.le_mul_of_pos_left 2 (by omega)).trans (Nat.mul_le_mul h1 h2)
  ·
    rw [hsm_def]
    have h1 : 1 ≤ s ^ 120 := Nat.one_le_pow _ _ (by omega)
    exact (show 2 = 2 ^ 1 by norm_num).le.trans (Nat.pow_le_pow_right (by omega) h1)
  ·
    rw [hsm_def]
    have h1 : s ≤ 2 ^ s := (Nat.lt_two_pow_self).le
    have h2 : s ≤ s ^ 120 := Nat.le_self_pow (by omega) _
    exact hds.trans (h1.trans (Nat.pow_le_pow_right (by omega) h2))
  ·
    rw [hsm_def, hlg_def]
    exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  · exact hcost_C
  · exact hcost_d
  · exact hreads
  ·
    change 200 * Fintype.card (Mon ι d) * alphabet s * d ≤ large s
    suffices hR : ((200 * Fintype.card (Mon ι d) * alphabet s * d : ℕ) : ℝ) ≤ (large s : ℝ) by exact_mod_cast hR
    push_cast
    have h1 : 200 * (Fintype.card (Mon ι d) : ℝ) * (d : ℝ) ≤ Real.exp ((s : ℝ) ^ 10000) := by
      have h2 : 200 * (Fintype.card (Mon ι d) : ℝ) * (d : ℝ) ≤ 200 * (s : ℝ) ^ 2 := by
        have hmul := mul_le_mul hmsR hdR (Nat.cast_nonneg _) hs_pos.le
        have hsq : (s : ℝ) * (s : ℝ) = (s : ℝ) ^ 2 := (sq _).symm
        linarith
      have h3 : 200 * (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 10000 := s_pow_mul_le hs100 (by omega) 200 (by linarith)
      linarith [Real.add_one_le_exp ((s : ℝ) ^ 10000)]
    have h2 : 200 * (Fintype.card (Mon ι d) : ℝ) * (alphabet s : ℝ) * (d : ℝ) ≤
        Real.exp (2 * (s : ℝ) ^ 10000) := by
      have heq : 200 * (Fintype.card (Mon ι d) : ℝ) * (alphabet s : ℝ) * (d : ℝ) =
          (200 * (Fintype.card (Mon ι d) : ℝ) * (d : ℝ)) * (alphabet s : ℝ) := by ring
      rw [heq, show 2 * (s : ℝ) ^ 10000 = (s : ℝ) ^ 10000 + (s : ℝ) ^ 10000 by ring, Real.exp_add]
      exact mul_le_mul h1 halb_le (Nat.cast_nonneg _) (Real.exp_nonneg _)
    exact h2.trans ((Real.exp_le_exp.mpr (s_pow_mul_le_half hs100 (by omega) 2 (by linarith))).trans hlg_ge_exp)
  ·
    unfold regCost cost Config.D
    simp only [Fintype.card_sum, cfg_k, Nat.cast_add, add_zero]
    push_cast
    have h1 : (200 * (Fintype.card (Mon ι d) : ℝ) * (alphabet s : ℝ)) *
        ((Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) + (Fintype.card (Mon ι d) : ℝ)) +
          (d : ℝ) * (Fintype.card ι : ℝ)) ≤
        Real.exp ((s : ℝ) ^ 10000) * Real.exp ((s : ℝ) ^ 10000) := by
      have hfac1 : 200 * (Fintype.card (Mon ι d) : ℝ) *
          (3 * (Fintype.card (Mon ι d) : ℝ) + (d : ℝ) * (Fintype.card ι : ℝ)) ≤
          Real.exp ((s : ℝ) ^ 10000) := by
        have ha : 3 * (Fintype.card (Mon ι d) : ℝ) + (d : ℝ) * (Fintype.card ι : ℝ) ≤ 4 * (s : ℝ) ^ 2 := by
          have hdi : (d : ℝ) * (Fintype.card ι : ℝ) ≤ (s : ℝ) ^ 2 := by
            rw [sq]; exact mul_le_mul hdR hiR (Nat.cast_nonneg _) hs_pos.le
          have hs_sq : (s : ℝ) ≤ (s : ℝ) ^ 2 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 2 by omega)
          linarith
        have hb' : 200 * (Fintype.card (Mon ι d) : ℝ) ≤ 200 * s := by linarith
        have hmul := mul_le_mul hb' ha (by positivity) (by positivity)
        have h3 : 800 * (s : ℝ) ^ 3 ≤ (s : ℝ) ^ 10000 := s_pow_mul_le hs100 (by omega) 800 (by linarith)
        have heq3 : 200 * (s : ℝ) * (4 * (s : ℝ) ^ 2) = 800 * (s : ℝ) ^ 3 := by ring
        linarith [Real.add_one_le_exp ((s : ℝ) ^ 10000)]
      have heq : 200 * (Fintype.card (Mon ι d) : ℝ) * (alphabet s : ℝ) *
          ((Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) + (Fintype.card (Mon ι d) : ℝ)) +
            (d : ℝ) * (Fintype.card ι : ℝ)) =
          (200 * (Fintype.card (Mon ι d) : ℝ) *
            (3 * (Fintype.card (Mon ι d) : ℝ) + (d : ℝ) * (Fintype.card ι : ℝ))) * (alphabet s : ℝ) := by ring
      rw [heq]
      exact mul_le_mul hfac1 halb_le (Nat.cast_nonneg _) (Real.exp_nonneg _)
    refine h1.trans ?_
    rw [← Real.exp_add]
    have h2 : (s : ℝ) ^ 10000 + (s : ℝ) ^ 10000 = 2 * (s : ℝ) ^ 10000 := by ring
    rw [h2]
    exact (Real.exp_le_exp.mpr (s_pow_mul_le_half hs100 (by omega) 2 (by linarith))).trans hlg_ge_exp
  ·
    refine le_trans ?_ hjt_ge
    rw [hprec, le_div_iff₀ (Real.exp_pos _)]
    have h1 : Real.exp ((s : ℝ) ^ 100) ≤ Real.exp ((s : ℝ) ^ 30000) :=
      Real.exp_le_exp.mpr (pow_le_pow_right₀ hs1 (by omega))
    have h2 := mul_le_mul_of_nonneg_right h1 hB_pos.le
    linarith
  ·
    suffices hR : (((level s p * large s * large s) ^ c : ℕ) : ℝ) ≤ (jets s B : ℝ) by exact_mod_cast hR
    push_cast
    have hbase : (level s p : ℝ) * (large s : ℝ) * (large s : ℝ) ≤ Real.exp (3 * (s : ℝ) ^ 21000) := by
      have h1 : (level s p : ℝ) * (large s : ℝ) * (large s : ℝ) ≤
          Real.exp ((s : ℝ) ^ 21000) * Real.exp ((s : ℝ) ^ 11000) * Real.exp ((s : ℝ) ^ 11000) :=
        mul_le_mul (mul_le_mul hlev_le hlg_le_exp (Nat.cast_nonneg _) (Real.exp_nonneg _))
          hlg_le_exp (Nat.cast_nonneg _) (by positivity)
      refine h1.trans ?_
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : (s : ℝ) ^ 11000 ≤ (s : ℝ) ^ 21000 := pow_le_pow_right₀ hs1 (by omega)
      linarith
    have hpow : ((level s p : ℝ) * (large s : ℝ) * (large s : ℝ)) ^ c ≤
        Real.exp ((c : ℝ) * (3 * (s : ℝ) ^ 21000)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) hbase c
    refine hpow.trans (le_trans ?_ hjt_ge)
    rw [hprec, le_div_iff₀ (Real.exp_pos _)]
    have h1 : Real.exp ((c : ℝ) * (3 * (s : ℝ) ^ 21000)) * Real.exp ((s : ℝ) ^ 100) ≤
        Real.exp ((s : ℝ) ^ 30000) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hc1 : (c : ℝ) * (3 * (s : ℝ) ^ 21000) ≤ 3 * ((s : ℝ) * (s : ℝ) ^ 21000) := by
        have := mul_le_mul_of_nonneg_right hcR (by positivity : (0 : ℝ) ≤ 3 * (s : ℝ) ^ 21000)
        linarith
      have hc2 : (s : ℝ) * (s : ℝ) ^ 21000 ≤ (s : ℝ) ^ 21001 := s_pow_mul_le hs100 (by omega) s le_rfl
      have ha : 3 * (s : ℝ) ^ 21001 ≤ (s : ℝ) ^ 30000 / 2 := s_pow_mul_le_half hs100 (by omega) 3 (by linarith)
      have hb' : (s : ℝ) ^ 100 ≤ (s : ℝ) ^ 30000 / 2 := s_pow_le_half hs100 (by omega)
      linarith
    exact h1.trans (le_mul_of_one_le_right (Real.exp_nonneg _) hB)
  ·
    rw [hover]
    have hbase : (level s p : ℝ) * (large s : ℝ) ≤ Real.exp (2 * (s : ℝ) ^ 21000) := by
      refine (mul_le_mul hlev_le hlg_le_exp (Nat.cast_nonneg _) (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : (s : ℝ) ^ 11000 ≤ (s : ℝ) ^ 21000 := pow_le_pow_right₀ hs1 (by omega)
      linarith
    have hpow : ((level s p : ℝ) * (large s : ℝ)) ^ c ≤ Real.exp ((c : ℝ) * (2 * (s : ℝ) ^ 21000)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) hbase c
    have hj : (jets s B : ℝ) ≤ 2 * (Real.exp ((s : ℝ) ^ 30000) * B) := by
      refine hjt_le.trans ?_
      rw [hprec]
      have h1 : Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 100) ≤ Real.exp ((s : ℝ) ^ 30000) * B :=
        div_le_self (by positivity) (Real.one_le_exp (by positivity))
      linarith
    have hBexp : B ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
    have h2exp : (2 : ℝ) ≤ Real.exp (1 : ℝ) := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hprod : ((level s p : ℝ) * (large s : ℝ)) ^ c * (jets s B : ℝ) ≤
        Real.exp ((c : ℝ) * (2 * (s : ℝ) ^ 21000)) * (Real.exp (1 : ℝ) * (Real.exp ((s : ℝ) ^ 30000) * Real.exp B)) := by
      refine mul_le_mul hpow (hj.trans ?_) (Nat.cast_nonneg _) (Real.exp_nonneg _)
      exact mul_le_mul h2exp (mul_le_mul_of_nonneg_left hBexp (Real.exp_nonneg _)) (by positivity) (Real.exp_nonneg _)
    refine hprod.trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hint : (s : ℝ) ^ 30001 ≤ Real.exp ((s : ℝ) ^ 25000) := by
      have hsq := Real.pow_div_factorial_le_exp ((s : ℝ) ^ 25000) (pow_nonneg hs_pos.le 25000) 2
      norm_num [Nat.factorial] at hsq
      rw [← pow_mul] at hsq
      have ha : (s : ℝ) ^ 30001 ≤ (s : ℝ) ^ 50000 / 2 := s_pow_le_half hs100 (by omega)
      linarith
    have hc1 : (c : ℝ) * (2 * (s : ℝ) ^ 21000) ≤ 2 * ((s : ℝ) * (s : ℝ) ^ 21000) := by
      have := mul_le_mul_of_nonneg_right hcR (by positivity : (0 : ℝ) ≤ 2 * (s : ℝ) ^ 21000)
      linarith
    have hc2 : (s : ℝ) * (s : ℝ) ^ 21000 ≤ (s : ℝ) ^ 21001 := s_pow_mul_le hs100 (by omega) s le_rfl
    have hsum : (c : ℝ) * (2 * (s : ℝ) ^ 21000) + (1 + (s : ℝ) ^ 30000) ≤ (s : ℝ) ^ 30001 / 2 := by
      have ha : (s : ℝ) ^ 21001 ≤ (s : ℝ) ^ 30000 := pow_le_pow_right₀ hs1 (by omega)
      have hb' : (1 : ℝ) ≤ (s : ℝ) ^ 30000 := one_le_pow₀ hs1
      have hc' : 4 * (s : ℝ) ^ 30000 ≤ (s : ℝ) ^ 30001 / 2 := s_pow_mul_le_half hs100 (by omega) 4 (by linarith)
      linarith
    have hge2 : (2 : ℝ) ≤ (s : ℝ) ^ 30001 / 2 := by
      have : (4 : ℝ) ≤ (s : ℝ) ^ 30001 := by
        have := pow_le_pow_right₀ hs1 (show 1 ≤ 30001 by omega); linarith
      linarith
    have hB1 : B ≤ (Real.exp ((s : ℝ) ^ 25000) / 2) * B := by
      have h1' : (1 : ℝ) ≤ Real.exp ((s : ℝ) ^ 25000) / 2 := by linarith
      have := mul_le_mul_of_nonneg_right h1' hB_pos.le
      linarith
    have hB2 : (s : ℝ) ^ 30001 / 2 ≤ (Real.exp ((s : ℝ) ^ 25000) / 2) * B := by
      have : (s : ℝ) ^ 30001 / 2 ≤ Real.exp ((s : ℝ) ^ 25000) / 2 := by linarith
      exact this.trans (le_mul_of_one_le_right (by positivity) hB)
    linarith
  ·
    change (alphabet s : ℝ) ^ 1000 * overhead s B ≤ hcap s B
    rw [hover, hhcap, hprec, le_div_iff₀ (Real.exp_pos _)]
    have h1 : (alphabet s : ℝ) ^ 1000 ≤ Real.exp ((1000 : ℝ) * (s : ℝ) ^ 10000) := by
      rw [show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) halb_le 1000
    have h2 : (alphabet s : ℝ) ^ 1000 * Real.exp ((s : ℝ) ^ 25000) * Real.exp ((s : ℝ) ^ 90) ≤
        Real.exp ((s : ℝ) ^ 30000) := by
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg ((s : ℝ) ^ 25000))) (Real.exp_nonneg ((s : ℝ) ^ 90))
      refine hmul.trans ?_
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha : (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 29999 := pow_le_pow_right₀ hs1 (by omega)
      have hb' : (s : ℝ) ^ 25000 ≤ (s : ℝ) ^ 29999 := pow_le_pow_right₀ hs1 (by omega)
      have hc' : (s : ℝ) ^ 90 ≤ (s : ℝ) ^ 29999 := pow_le_pow_right₀ hs1 (by omega)
      have hd' : (1002 : ℝ) * (s : ℝ) ^ 29999 ≤ (s : ℝ) ^ 30000 := s_pow_mul_le hs100 (by omega) 1002 (by linarith)
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hB_pos.le
    have heq : (alphabet s : ℝ) ^ 1000 * (Real.exp ((s : ℝ) ^ 25000) * B) * Real.exp ((s : ℝ) ^ 90) =
        (alphabet s : ℝ) ^ 1000 * Real.exp ((s : ℝ) ^ 25000) * Real.exp ((s : ℝ) ^ 90) * B := by ring
    linarith
  ·
    rw [hhcap, hprec]
    have hbase : (level s p : ℝ) * (large s : ℝ) * (large s : ℝ) ≤ Real.exp (3 * (s : ℝ) ^ 21000) := by
      have h1 : (level s p : ℝ) * (large s : ℝ) * (large s : ℝ) ≤
          Real.exp ((s : ℝ) ^ 21000) * Real.exp ((s : ℝ) ^ 11000) * Real.exp ((s : ℝ) ^ 11000) :=
        mul_le_mul (mul_le_mul hlev_le hlg_le_exp (Nat.cast_nonneg _) (Real.exp_nonneg _))
          hlg_le_exp (Nat.cast_nonneg _) (by positivity)
      refine h1.trans ?_
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : (s : ℝ) ^ 11000 ≤ (s : ℝ) ^ 21000 := pow_le_pow_right₀ hs1 (by omega)
      linarith
    have hpos_prod : 0 < (level s p : ℝ) * (large s : ℝ) * (large s : ℝ) := by
      have h1 : (0 : ℝ) < level s p := lt_of_lt_of_le (Real.exp_pos _) hlev_ge_exp
      have h2 : (0 : ℝ) < large s := lt_of_lt_of_le (Real.exp_pos _) hlg_ge_exp
      positivity
    have hlog : Real.log ((level s p : ℝ) * (large s : ℝ) * (large s : ℝ)) ≤ 3 * (s : ℝ) ^ 21000 := by
      simpa [Real.log_exp] using Real.log_le_log hpos_prod hbase
    have hlog_nn : 0 ≤ Real.log ((level s p : ℝ) * (large s : ℝ) * (large s : ℝ)) := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ level s p := (Real.one_le_exp (by positivity)).trans hlev_ge_exp
      have h2 : (1 : ℝ) ≤ large s := (Real.one_le_exp (by positivity)).trans hlg_ge_exp
      have h3 : (1 : ℝ) ≤ (level s p : ℝ) * (large s : ℝ) := by
        simpa using mul_le_mul h1 h2 (by norm_num) (by linarith)
      simpa using mul_le_mul h3 h2 (by norm_num) (by linarith)
    have h1 : (c : ℝ) * (jets s B : ℝ) * Real.log ((level s p : ℝ) * (large s : ℝ) * (large s : ℝ)) ≤
        (s : ℝ) * (2 * (Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 100))) * (3 * (s : ℝ) ^ 21000) := by
      rw [hprec] at hjt_le
      have h1' := mul_le_mul hcR hjt_le (Nat.cast_nonneg _) hs_pos.le
      exact mul_le_mul h1' hlog hlog_nn (by positivity)
    refine h1.trans ?_
    have hcoeff : (s : ℝ) * 2 * (3 * (s : ℝ) ^ 21000) * Real.exp ((s : ℝ) ^ 90) ≤ Real.exp ((s : ℝ) ^ 100) := by
      have hpoly : (s : ℝ) * 2 * (3 * (s : ℝ) ^ 21000) ≤ Real.exp ((s : ℝ) ^ 90) := by
        have h21a : (s : ℝ) * (s : ℝ) ^ 21000 ≤ (s : ℝ) ^ 21001 := s_pow_mul_le hs100 (by omega) s le_rfl
        have h21b : 6 * (s : ℝ) ^ 21001 ≤ (s : ℝ) ^ 21002 := s_pow_mul_le hs100 (by omega) 6 (by linarith)
        have h21 : (s : ℝ) * 2 * (3 * (s : ℝ) ^ 21000) ≤ (s : ℝ) ^ 21002 := by linarith
        have hlog' : (21002 : ℝ) * Real.log (s : ℝ) ≤ (s : ℝ) ^ 90 := by
          have hls := log_le_self hs_pos
          have h1' : (21002 : ℝ) * Real.log (s : ℝ) ≤ 21002 * (s : ℝ) := by linarith
          have h2' : 21002 * (s : ℝ) ≤ (s : ℝ) ^ 90 := by
            have h89 : (s : ℝ) ≤ (s : ℝ) ^ 2 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 2 by omega)
            have h3' : 21002 * (s : ℝ) ≤ 1000 * (s : ℝ) ^ 2 := by
              have : (21002 : ℝ) ≤ 1000 * (s : ℝ) := by linarith
              have := mul_le_mul_of_nonneg_right this hs_pos.le
              linarith [show (1000 : ℝ) * (s : ℝ) * (s : ℝ) = 1000 * (s : ℝ) ^ 2 by ring]
            exact h3'.trans (s_pow_mul_le hs100 (by omega) 1000 (by linarith))
          linarith
        have hpow' : (s : ℝ) ^ 21002 = Real.exp ((21002 : ℝ) * Real.log (s : ℝ)) := by
          rw [show (21002 : ℝ) = ((21002 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hs_pos]
        exact h21.trans (by rw [hpow']; exact Real.exp_le_exp.mpr hlog')
      refine (mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha : 2 * (s : ℝ) ^ 90 ≤ (s : ℝ) ^ 100 := s_pow_mul_le hs100 (by omega) 2 (by linarith)
      linarith
    have hdiv : (s : ℝ) * 2 * (3 * (s : ℝ) ^ 21000) / Real.exp ((s : ℝ) ^ 100) ≤ 1 / Real.exp ((s : ℝ) ^ 90) := by
      rw [div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _), one_mul]
      exact hcoeff
    have hmul := mul_le_mul_of_nonneg_right hdiv (mul_nonneg (Real.exp_nonneg ((s : ℝ) ^ 30000)) hB_pos.le)
    have heq1 : (s : ℝ) * (2 * (Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 100))) * (3 * (s : ℝ) ^ 21000) =
        (s : ℝ) * 2 * (3 * (s : ℝ) ^ 21000) / Real.exp ((s : ℝ) ^ 100) * (Real.exp ((s : ℝ) ^ 30000) * B) := by ring
    have heq2 : 1 / Real.exp ((s : ℝ) ^ 90) * (Real.exp ((s : ℝ) ^ 30000) * B) =
        Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 90) := by ring
    linarith
  ·
    change (alphabet s : ℝ) ^ 1000 * overhead s B ≤ (jets s B : ℝ)
    refine le_trans ?_ hjt_ge
    rw [hover, hprec, le_div_iff₀ (Real.exp_pos _)]
    have h1 : (alphabet s : ℝ) ^ 1000 ≤ Real.exp ((1000 : ℝ) * (s : ℝ) ^ 10000) := by
      rw [show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) halb_le 1000
    have h2 : (alphabet s : ℝ) ^ 1000 * Real.exp ((s : ℝ) ^ 25000) * Real.exp ((s : ℝ) ^ 100) ≤
        Real.exp ((s : ℝ) ^ 30000) := by
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg ((s : ℝ) ^ 25000))) (Real.exp_nonneg ((s : ℝ) ^ 100))
      refine hmul.trans ?_
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha : (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 29999 := pow_le_pow_right₀ hs1 (by omega)
      have hb' : (s : ℝ) ^ 25000 ≤ (s : ℝ) ^ 29999 := pow_le_pow_right₀ hs1 (by omega)
      have hc' : (s : ℝ) ^ 100 ≤ (s : ℝ) ^ 29999 := pow_le_pow_right₀ hs1 (by omega)
      have hd' : (1002 : ℝ) * (s : ℝ) ^ 29999 ≤ (s : ℝ) ^ 30000 := s_pow_mul_le hs100 (by omega) 1002 (by linarith)
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hB_pos.le
    have heq : (alphabet s : ℝ) ^ 1000 * (Real.exp ((s : ℝ) ^ 25000) * B) * Real.exp ((s : ℝ) ^ 100) =
        (alphabet s : ℝ) ^ 1000 * Real.exp ((s : ℝ) ^ 25000) * Real.exp ((s : ℝ) ^ 100) * B := by ring
    linarith
  ·
    unfold regCost cost actionCost ampU Config.D
    simp only [Fintype.card_sum, cfg_k, Nat.cast_add]
    rw [hprec]
    push_cast
    have hlogm : Real.log (Fintype.card (Mon ι d)) ≤ s := (log_le_self (by exact_mod_cast hm_pos)).trans hmsR
    have hinner : ((Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) + (Fintype.card (Mon ι d) : ℝ)) +
        ((s : ℝ) + s + Real.log (Fintype.card (Mon ι d)) + s + Real.log (Fintype.card (Mon ι d)))) ≤ 8 * s := by
      linarith
    have hfac : 200 * (Fintype.card (Mon ι d) : ℝ) * (alphabet s : ℝ) *
        ((Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) + (Fintype.card (Mon ι d) : ℝ)) +
          ((s : ℝ) + s + Real.log (Fintype.card (Mon ι d)) + s + Real.log (Fintype.card (Mon ι d)))) ≤
        (1600 * (s : ℝ) ^ 2) * Real.exp ((s : ℝ) ^ 10000) := by
      have h1 : 200 * (Fintype.card (Mon ι d) : ℝ) *
          ((Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) + (Fintype.card (Mon ι d) : ℝ)) +
            ((s : ℝ) + s + Real.log (Fintype.card (Mon ι d)) + s + Real.log (Fintype.card (Mon ι d)))) ≤
          (200 * s) * (8 * s) :=
        mul_le_mul (by linarith) hinner (by have := Real.log_natCast_nonneg (Fintype.card (Mon ι d)); positivity) (by positivity)
      have heq : 200 * (Fintype.card (Mon ι d) : ℝ) * (alphabet s : ℝ) *
          ((Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) + (Fintype.card (Mon ι d) : ℝ)) +
            ((s : ℝ) + s + Real.log (Fintype.card (Mon ι d)) + s + Real.log (Fintype.card (Mon ι d)))) =
          (200 * (Fintype.card (Mon ι d) : ℝ) *
            ((Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) + (Fintype.card (Mon ι d) : ℝ)) +
              ((s : ℝ) + s + Real.log (Fintype.card (Mon ι d)) + s + Real.log (Fintype.card (Mon ι d))))) * (alphabet s : ℝ) := by ring
      rw [heq]
      have h2 := mul_le_mul h1 halb_le (Nat.cast_nonneg _) (by positivity)
      have heq2 : (200 * (s : ℝ)) * (8 * s) = 1600 * (s : ℝ) ^ 2 := by ring
      linarith
    have hbound : 1600 * (s : ℝ) ^ 2 * Real.exp ((s : ℝ) ^ 10000) + 1 ≤ Real.exp ((s : ℝ) ^ 30000) := by
      have h1 : 1600 * (s : ℝ) ^ 2 ≤ Real.exp ((s : ℝ) ^ 10000) := by
        have h2b : 1600 * (s : ℝ) ^ 2 ≤ 2 * (s : ℝ) ^ 3 := by
          have h1600 : (1600 : ℝ) ≤ 2 * (s : ℝ) := by linarith
          have := mul_le_mul_of_nonneg_right h1600 (pow_nonneg hs_pos.le 2)
          linarith [show 2 * (s : ℝ) * (s : ℝ) ^ 2 = 2 * (s : ℝ) ^ 3 by ring]
        have h2 : 1600 * (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 10000 :=
          h2b.trans (s_pow_mul_le hs100 (by omega) 2 (by linarith))
        linarith [Real.add_one_le_exp ((s : ℝ) ^ 10000)]
      have h2 : 1600 * (s : ℝ) ^ 2 * Real.exp ((s : ℝ) ^ 10000) ≤ Real.exp (2 * (s : ℝ) ^ 10000) := by
        rw [show 2 * (s : ℝ) ^ 10000 = (s : ℝ) ^ 10000 + (s : ℝ) ^ 10000 by ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      have h3 : Real.exp (2 * (s : ℝ) ^ 10000) + 1 ≤ Real.exp ((s : ℝ) ^ 30000) := by
        have ha : 2 * (s : ℝ) ^ 10000 + 1 ≤ (s : ℝ) ^ 30000 := by
          have h1' : 2 * (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 30000 / 2 := s_pow_mul_le_half hs100 (by omega) 2 (by linarith)
          have h2' : (1 : ℝ) ≤ (s : ℝ) ^ 30000 / 2 := by
            have := pow_le_pow_right₀ hs1 (show 1 ≤ 30000 by omega); linarith
          linarith
        have he1 : (1 : ℝ) ≤ Real.exp (2 * (s : ℝ) ^ 10000) := Real.one_le_exp (by positivity)
        have h2e : Real.exp (2 * (s : ℝ) ^ 10000) * 2 ≤ Real.exp (2 * (s : ℝ) ^ 10000 + 1) := by
          rw [Real.exp_add]
          exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_nonneg _)
        linarith [Real.exp_le_exp.mpr ha]
      linarith
    have hB1 : Real.exp ((s : ℝ) ^ 30000) ≤ 2 * (Real.exp ((s : ℝ) ^ 30000) * B) := by
      have := le_mul_of_one_le_right (Real.exp_nonneg ((s : ℝ) ^ 30000)) hB
      linarith [Real.exp_pos ((s : ℝ) ^ 30000)]
    linarith
  ·
    change (small s : ℝ)⁻¹ ≤ Real.exp (-(s : ℝ) ^ 50)
    rw [Real.exp_neg, inv_le_inv₀ (lt_of_lt_of_le (Real.exp_pos _) hsm_ge_exp) (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr (s_pow_le_half hs100 (by omega))).trans hsm_ge_exp
  ·
    change (d : ℝ) * ((Fintype.card ι : ℝ) + (c : ℝ) * Real.log (small s)) ≤ (s : ℝ) ^ 200
    have hlog : Real.log (small s) ≤ (s : ℝ) ^ 120 := by
      have hpos : (0 : ℝ) < small s := lt_of_lt_of_le (Real.exp_pos _) hsm_ge_exp
      simpa [Real.log_exp] using Real.log_le_log hpos hsm_le_exp
    have h1 : (Fintype.card ι : ℝ) + (c : ℝ) * Real.log (small s) ≤ 2 * (s : ℝ) ^ 121 := by
      have hmul : (c : ℝ) * Real.log (small s) ≤ (s : ℝ) * (s : ℝ) ^ 120 :=
        mul_le_mul hcR hlog (Real.log_natCast_nonneg _) hs_pos.le
      have hpow : (s : ℝ) * (s : ℝ) ^ 120 ≤ (s : ℝ) ^ 121 := s_pow_mul_le hs100 (by omega) s le_rfl
      have hi1 : (Fintype.card ι : ℝ) ≤ (s : ℝ) ^ 121 := hiR.trans (by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 121 by omega))
      linarith
    have h2 : (d : ℝ) * ((Fintype.card ι : ℝ) + (c : ℝ) * Real.log (small s)) ≤ (s : ℝ) * (2 * (s : ℝ) ^ 121) :=
      mul_le_mul hdR h1 (by have := Real.log_natCast_nonneg (small s); positivity) hs_pos.le
    have h3 : (s : ℝ) * (s : ℝ) ^ 121 ≤ (s : ℝ) ^ 122 := s_pow_mul_le hs100 (by omega) s le_rfl
    have h4 : 2 * (s : ℝ) ^ 122 ≤ (s : ℝ) ^ 200 := s_pow_mul_le hs100 (by omega) 2 (by linarith)
    linarith
  ·
    change Real.exp ((s : ℝ) ^ 10) * hcap s B ≤ (small s : ℝ) * (jets s B : ℝ)
    rw [hhcap, hprec]
    have h1 : Real.exp ((s : ℝ) ^ 10) * (Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 90)) ≤
        Real.exp ((s : ℝ) ^ 120 / 2) * (Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 100)) := by
      have hfac : Real.exp ((s : ℝ) ^ 10) / Real.exp ((s : ℝ) ^ 90) ≤
          Real.exp ((s : ℝ) ^ 120 / 2) / Real.exp ((s : ℝ) ^ 100) := by
        rw [div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _), ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have ha : (s : ℝ) ^ 10 ≤ (s : ℝ) ^ 100 := pow_le_pow_right₀ hs1 (by omega)
        have hb' : 2 * (s : ℝ) ^ 100 ≤ (s : ℝ) ^ 120 / 2 := s_pow_mul_le_half hs100 (by omega) 2 (by linarith)
        have hc' : (0 : ℝ) ≤ (s : ℝ) ^ 90 := pow_nonneg hs_pos.le 90
        linarith
      have hmul := mul_le_mul_of_nonneg_right hfac (mul_nonneg (Real.exp_nonneg ((s : ℝ) ^ 30000)) hB_pos.le)
      have heq1 : Real.exp ((s : ℝ) ^ 10) * (Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 90)) =
          Real.exp ((s : ℝ) ^ 10) / Real.exp ((s : ℝ) ^ 90) * (Real.exp ((s : ℝ) ^ 30000) * B) := by ring
      have heq2 : Real.exp ((s : ℝ) ^ 120 / 2) * (Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 100)) =
          Real.exp ((s : ℝ) ^ 120 / 2) / Real.exp ((s : ℝ) ^ 100) * (Real.exp ((s : ℝ) ^ 30000) * B) := by ring
      linarith
    rw [hprec] at hjt_ge
    exact h1.trans (mul_le_mul hsm_ge_exp hjt_ge (by positivity) (Nat.cast_nonneg _))
  ·
    change (d : ℝ) * ((Fintype.card ι : ℝ) + (c : ℝ) * Real.log (large s)) ≤ ampFrame s
    rw [hampF]
    have hlog : Real.log (large s) ≤ (s : ℝ) ^ 11000 := by
      have hpos : (0 : ℝ) < large s := lt_of_lt_of_le (Real.exp_pos _) hlg_ge_exp
      simpa [Real.log_exp] using Real.log_le_log hpos hlg_le_exp
    have h1 : (Fintype.card ι : ℝ) + (c : ℝ) * Real.log (large s) ≤ 2 * (s : ℝ) ^ 11001 := by
      have hmul : (c : ℝ) * Real.log (large s) ≤ (s : ℝ) * (s : ℝ) ^ 11000 :=
        mul_le_mul hcR hlog (Real.log_natCast_nonneg _) hs_pos.le
      have hpow : (s : ℝ) * (s : ℝ) ^ 11000 ≤ (s : ℝ) ^ 11001 := s_pow_mul_le hs100 (by omega) s le_rfl
      have hi1 : (Fintype.card ι : ℝ) ≤ (s : ℝ) ^ 11001 := hiR.trans (by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 11001 by omega))
      linarith
    have h2 : (d : ℝ) * ((Fintype.card ι : ℝ) + (c : ℝ) * Real.log (large s)) ≤ (s : ℝ) * (2 * (s : ℝ) ^ 11001) :=
      mul_le_mul hdR h1 (by have := Real.log_natCast_nonneg (large s); positivity) hs_pos.le
    have h3 : (s : ℝ) * (s : ℝ) ^ 11001 ≤ (s : ℝ) ^ 11002 := s_pow_mul_le hs100 (by omega) s le_rfl
    have h4 : 2 * (s : ℝ) ^ 11002 ≤ (s : ℝ) ^ 12000 := s_pow_mul_le hs100 (by omega) 2 (by linarith)
    linarith
  ·
    unfold ampU
    rw [hprec]
    have h1 : (alphabet s : ℝ) ^ 100 * (2 * (Real.exp ((s : ℝ) ^ 30000) * B)) ≤
        Real.exp ((s : ℝ) ^ 11000 / 2) * (Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 100)) := by
      have ha100 : (alphabet s : ℝ) ^ 100 ≤ Real.exp ((100 : ℝ) * (s : ℝ) ^ 10000) := by
        rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) halb_le 100
      have hfac : (alphabet s : ℝ) ^ 100 * 2 * Real.exp ((s : ℝ) ^ 100) ≤ Real.exp ((s : ℝ) ^ 11000 / 2) := by
        have h2 : (2 : ℝ) ≤ Real.exp (1 : ℝ) := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul ha100 h2 (by norm_num) (Real.exp_nonneg _)) (Real.exp_nonneg ((s : ℝ) ^ 100))
        refine hmul.trans ?_
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have ha : (s : ℝ) ^ 100 ≤ (s : ℝ) ^ 10000 := pow_le_pow_right₀ hs1 (by omega)
        have hb' : (1 : ℝ) ≤ (s : ℝ) ^ 10000 := one_le_pow₀ hs1
        have hc' : (102 : ℝ) * (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 11000 / 2 := s_pow_mul_le_half hs100 (by omega) 102 (by linarith)
        linarith
      have hdiv : (alphabet s : ℝ) ^ 100 * 2 ≤ Real.exp ((s : ℝ) ^ 11000 / 2) / Real.exp ((s : ℝ) ^ 100) := by
        rw [le_div_iff₀ (Real.exp_pos _)]; exact hfac
      have hmul := mul_le_mul_of_nonneg_right hdiv (mul_nonneg (Real.exp_nonneg ((s : ℝ) ^ 30000)) hB_pos.le)
      have heq1 : (alphabet s : ℝ) ^ 100 * (2 * (Real.exp ((s : ℝ) ^ 30000) * B)) =
          (alphabet s : ℝ) ^ 100 * 2 * (Real.exp ((s : ℝ) ^ 30000) * B) := by ring
      have heq2 : Real.exp ((s : ℝ) ^ 11000 / 2) * (Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 100)) =
          Real.exp ((s : ℝ) ^ 11000 / 2) / Real.exp ((s : ℝ) ^ 100) * (Real.exp ((s : ℝ) ^ 30000) * B) := by ring
      linarith
    rw [hprec] at hjt_ge
    exact h1.trans (mul_le_mul hlg_ge_exp hjt_ge (by positivity) (Nat.cast_nonneg _))
end Engine
end OAI.NumberTheory.Transcendence.LoopD
end

theorem OMA.solution : OMA.R_RiemannZetaValues_transcendental_three_R2_H1_R1_H1_R1_H3_R1.H1 :=
  ⟨OAI.NumberTheory.Transcendence.LoopD.Engine.EngineScales.assemblyStep,
   OAI.NumberTheory.Transcendence.LoopD.WorldScales.assemblyStep⟩
