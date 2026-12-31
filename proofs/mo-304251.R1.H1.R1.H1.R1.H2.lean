import OMAReductions.R_mo_304251_R1_H1_R1_H1_R1
import Mathlib

/-! A modular nonvanishing certificate for the even Racah sum with 150 < k ≤ 300.

For every admissible k in (150, 300] the scaled residual polynomial has no zero
modulo the listed modulus. Its shifted factors depend only on the square of
m + 1, so Horner evaluation up to half the modulus suffices for all m at least k.
Each (k, p) witness is verified in its own kernel check to bound memory usage.
-/

-- Step mo-304251.R1.H1.R1.H1.R1.H2
-- Credit: @charlesbreeze
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/413229
-- Credit: Gemini Neon (Lean certificate and proof), GPT-6 (moduli, repairs and verification)
-- Credit: @walterreade (bounded reductions)
-- Source: https://lefttosolve.com/r/167830
-- Source: https://lefttosolve.com/r/142942
-- Credit: @ygurski-hash (residual polynomial and shifted-square expansion)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/116416
-- Credit: Abdelmalek Abdesselam (problem), Left to Solve (statement rewrite)
-- Source: https://mathoverflow.net/questions/304251

namespace OMA.Solution_mo_304251_R1_H1_R1_H1_R1_H2

open OMA.S_mo_304251
open OMA.R_mo_304251_R1
open scoped BigOperators

/-- Modular falling factorial n.descFactorial m % p. -/
def descFactorialMod (n : ℕ) : ℕ → ℕ → ℕ
  | 0, p => 1 % p
  | m + 1, p => (descFactorialMod n m p * ((n - m) % p)) % p

/-- Modular power a ^ e % p. -/
def powMod (a : ℕ) : ℕ → ℕ → ℕ
  | 0, p => 1 % p
  | e + 1, p => (powMod a e p * (a % p)) % p

/-- Modular product (∏ i ∈ Finset.range n, (2 * k + 2 * (r + i) + 3)) % p. -/
def oddProdMod (k r : ℕ) : ℕ → ℕ → ℕ
  | 0, p => 1 % p
  | n + 1, p => (oddProdMod k r n p * ((2 * k + 2 * (r + n) + 3) % p)) % p

/-- Modular additive inverse in [0, p). -/
def negMod (a p : ℕ) : ℕ :=
  (p - a % p) % p

/-- Modular r-th coefficient of the RHS of scaled_residual_eq_basis_sum. -/
def coeffMod (k r p : ℕ) : ℕ :=
  let d := k / 2
  let c1 := descFactorialMod (3 * k + 1) k p
  let c2 := descFactorialMod k (2 * r) p
  let df := descFactorialMod d (d - r) p
  let c3 := (((df * df) % p) * df) % p
  let c4 := powMod 2 (d - r) p
  let c5 := oddProdMod k r (d - r) p
  let c := (((((c1 * c2) % p * c3) % p) * c4) % p * c5) % p
  if r % 2 == 0 then c else negMod c p

/-- Horner evaluation in the shifted-square basis x^2 - (k + 1 + i)^2 modulo p. -/
def evalHorner (k p x2 : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, c :: cs =>
    let s := ((k + 1 + i) * (k + 1 + i)) % p
    let bi := (x2 + (p - s)) % p
    (c + bi * evalHorner k p x2 (i + 1) cs) % p

/-- Check nonvanishing of evalHorner for all x ∈ {0, ..., bound}. -/
def checkAllX (k p : ℕ) (cs : List ℕ) : ℕ → Bool
  | 0 => evalHorner k p 0 0 cs != 0
  | x + 1 =>
    (evalHorner k p (((x + 1) * (x + 1)) % p) 0 cs != 0) && checkAllX k p cs x

/-- Check a single (k, p) witness entry. -/
def checkEntry (kp : ℕ × ℕ) : Bool :=
  let k := kp.1
  let p := kp.2
  if p < 2 then false
  else
    let cs := (List.range' 0 (k / 2 + 1)).map (fun r => coeffMod k r p)
    checkAllX k p cs (p / 2)

def witnessTable : List (ℕ × ℕ) :=
  [ (154, 467), (156, 487), (160, 491), (162, 491), (166, 509), (170, 521)
  , (172, 563), (176, 541), (178, 541), (184, 557), (186, 563), (188, 593)
  , (190, 577), (196, 601), (202, 613), (204, 617), (206, 643), (208, 631)
  , (210, 641), (214, 647), (216, 659), (218, 661), (220, 673), (222, 673)
  , (226, 743), (232, 701), (236, 719), (238, 727), (244, 739), (246, 743)
  , (248, 751), (250, 757), (254, 769), (256, 773), (260, 787), (262, 797)
  , (266, 809), (268, 827), (274, 839), (276, 857), (280, 853), (286, 863)
  , (288, 881), (290, 907), (292, 881), (296, 911), (298, 911), (300, 907)
  ]

private lemma descFactorialMod_eq (n m p : ℕ) :
    descFactorialMod n m p = n.descFactorial m % p := by
  induction m with
  | zero => simp [descFactorialMod]
  | succ m ih =>
    simp [descFactorialMod, ih, Nat.descFactorial_succ, Nat.mul_comm, Nat.mul_mod]

private lemma powMod_eq (a e p : ℕ) :
    powMod a e p = a ^ e % p := by
  induction e with
  | zero => simp [powMod]
  | succ e ih =>
    simp [powMod, ih, Nat.pow_succ, Nat.mul_mod]

private lemma oddProdMod_eq (k r n p : ℕ) :
    oddProdMod k r n p = (∏ i ∈ Finset.range n, (2 * k + 2 * (r + i) + 3)) % p := by
  induction n with
  | zero => simp [oddProdMod]
  | succ n ih =>
    simp [oddProdMod, ih, Finset.prod_range_succ, Nat.mul_mod]

private lemma negMod_cast (a p : ℕ) (hp : 0 < p) :
    ((negMod a p : ℕ) : ZMod p) = -(a : ZMod p) := by
  unfold negMod
  rw [ZMod.natCast_mod, Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt a hp)),
    ZMod.natCast_self, ZMod.natCast_mod, zero_sub]

private lemma coeffMod_cast (k r p : ℕ) (hp : 0 < p) :
    ((coeffMod k r p : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ r *
        ((Nat.descFactorial (3 * k + 1) k : ZMod p) * (k.descFactorial (2 * r) : ZMod p) *
          (((k / 2).descFactorial (k / 2 - r) : ZMod p) ^ 3) * (2 : ZMod p) ^ (k / 2 - r) *
          (∏ i ∈ Finset.range (k / 2 - r), (2 * (k : ZMod p) + 2 * ((r : ZMod p) + (i : ZMod p)) + 3))) := by
  unfold coeffMod
  simp only [descFactorialMod_eq, powMod_eq, oddProdMod_eq]
  by_cases hpar : r % 2 = 0
  · have hsign : (-1 : ZMod p) ^ r = 1 := by
      rw [← Nat.div_add_mod r 2, hpar, add_zero, pow_mul]
      norm_num
    simp [hpar, hsign, pow_three, mul_assoc]
  · have hmod1 : r % 2 = 1 := by omega
    have hsign : (-1 : ZMod p) ^ r = -1 := by
      rw [← Nat.div_add_mod r 2, hmod1, pow_add, pow_mul]
      norm_num
    simp [hpar, negMod_cast _ p hp, hsign, pow_three, mul_assoc]

private lemma evalHorner_lt (k p x2 i : ℕ) (c : ℕ) (cs : List ℕ) (hp : 0 < p) :
    evalHorner k p x2 i (c :: cs) < p := by
  simp only [evalHorner]
  exact Nat.mod_lt _ hp

private lemma evalHorner_cast (k p x : ℕ) (hp : 0 < p) (f : ℕ → ℕ) :
    ∀ (n i : ℕ),
      ((evalHorner k p ((x * x) % p) i ((List.range' i n).map f) : ℕ) : ZMod p) =
        ∑ j ∈ Finset.range n, (f (i + j) : ZMod p) *
          ∏ t ∈ Finset.range j, ((x : ZMod p) ^ 2 - ((k + 1 + (i + t) : ℕ) : ZMod p) ^ 2)
  | 0, i => by simp [evalHorner]
  | n + 1, i => by
    simp only [List.range'_succ, List.map_cons, evalHorner]
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add,
      ZMod.natCast_mod, Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt _ hp)), ZMod.natCast_self,
      ZMod.natCast_mod, evalHorner_cast k p x hp f n (i + 1)]
    have hbi :
        ((x * x : ℕ) : ZMod p) + (0 - (((k + 1 + i) * (k + 1 + i) : ℕ) : ZMod p)) =
          (x : ZMod p) ^ 2 - ((k + 1 + i : ℕ) : ZMod p) ^ 2 := by
      push_cast
      ring
    rw [hbi, Finset.mul_sum, Finset.sum_range_succ']
    simp only [add_zero, Finset.range_zero, Finset.prod_empty, mul_one]
    rw [add_comm (f i : ZMod p)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.prod_range_succ']
    have h1 : i + (j + 1) = i + 1 + j := by omega
    rw [h1]
    have hprod :
        ∏ t ∈ Finset.range j, ((x : ZMod p) ^ 2 - ((k + 1 + (i + (t + 1)) : ℕ) : ZMod p) ^ 2) =
          ∏ t ∈ Finset.range j, ((x : ZMod p) ^ 2 - ((k + 1 + (i + 1 + t) : ℕ) : ZMod p) ^ 2) := by
      apply Finset.prod_congr rfl
      intro t _
      have h2 : i + (t + 1) = i + 1 + t := by omega
      rw [h2]
    rw [hprod]
    simp only [add_zero]
    ring

private lemma checkAllX_sound (k p : ℕ) (cs : List ℕ) :
    ∀ (bound : ℕ), checkAllX k p cs bound = true →
      ∀ x ≤ bound, evalHorner k p ((x * x) % p) 0 cs ≠ 0
  | 0, h, x, hx => by
    have hx0 : x = 0 := Nat.eq_zero_of_le_zero hx
    subst hx0
    simpa [checkAllX] using h
  | bound + 1, h, x, hx => by
    simp only [checkAllX, Bool.and_eq_true, bne_iff_ne] at h
    rcases Nat.lt_or_eq_of_le hx with hlt | rfl
    · exact checkAllX_sound k p cs bound h.2 x (Nat.lt_succ_iff.mp hlt)
    · exact h.1

private lemma checkEntry_sound (k p m : ℕ) (hk : 1 ≤ k) (hm : k ≤ m)
    (hcheck : checkEntry (k, p) = true) :
    racahSum k m ≠ 0 := by
  intro hz
  unfold checkEntry at hcheck
  by_cases hp2 : p < 2
  · simp [hp2] at hcheck
  · simp only [hp2, ↓reduceIte] at hcheck
    have hp : 0 < p := by omega
    set cs := (List.range' 0 (k / 2 + 1)).map (fun r => coeffMod k r p) with hcs_def
    have hall := checkAllX_sound k p cs (p / 2) hcheck
    set r := (m + 1) % p
    have hr_lt : r < p := Nat.mod_lt _ hp
    obtain ⟨x, hx_le, hx_sq⟩ :
        ∃ x ≤ p / 2, (x : ZMod p) ^ 2 = ((m + 1 : ℕ) : ZMod p) ^ 2 := by
      by_cases hle : r ≤ p / 2
      · refine ⟨r, hle, ?_⟩
        simp [r, ZMod.natCast_mod]
      · refine ⟨p - r, by omega, ?_⟩
        rw [Nat.cast_sub (Nat.le_of_lt hr_lt), ZMod.natCast_self, zero_sub, neg_sq]
        simp [r, ZMod.natCast_mod]
    have hne_nat : evalHorner k p ((x * x) % p) 0 cs ≠ 0 := hall x hx_le
    have hlt_p : evalHorner k p ((x * x) % p) 0 cs < p := by
      rw [hcs_def, List.range'_succ, List.map_cons]
      exact evalHorner_lt k p ((x * x) % p) 0 _ _ hp
    have hne_zmod : ((evalHorner k p ((x * x) % p) 0 cs : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ evalHorner k p ((x * x) % p) 0 cs :=
        (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hle_p : p ≤ evalHorner k p ((x * x) % p) 0 cs :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hne_nat) hdvd
      omega
    have hres := residual_eq_zero_of_racahSum_eq_zero k m hm hz
    have hscaled := scaled_residual_eq_basis_sum k m hk hm
    rw [hres, mul_zero] at hscaled
    have hzero_zmod :
        ((∑ r ∈ Finset.range (k / 2 + 1),
          (-1 : ℤ) ^ r *
            ((Nat.descFactorial (3 * k + 1) k : ℤ) * (k.descFactorial (2 * r) : ℤ) *
              (((k / 2).descFactorial (k / 2 - r) : ℤ) ^ 3) * (2 : ℤ) ^ (k / 2 - r) *
              (∏ i ∈ Finset.range (k / 2 - r), (2 * (k : ℤ) + 2 * ((r : ℤ) + (i : ℤ)) + 3))) *
            (∏ i ∈ Finset.range r, (((m : ℤ) + 1) ^ 2 - ((k : ℤ) + 1 + (i : ℤ)) ^ 2)) : ℤ) : ZMod p) = 0 := by
      rw [← hscaled]
      simp
    have heval := evalHorner_cast k p x hp (fun r => coeffMod k r p) (k / 2 + 1) 0
    rw [← hcs_def] at heval
    apply hne_zmod
    rw [heval, ← hzero_zmod]
    push_cast
    apply Finset.sum_congr rfl
    intro r _
    simp only [zero_add]
    rw [coeffMod_cast k r p hp]
    congr 1
    apply Finset.prod_congr rfl
    intro t _
    rw [hx_sq]
    push_cast
    ring

set_option maxHeartbeats 9500000 in
private lemma check_154 : checkEntry (154, 467) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_156 : checkEntry (156, 487) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_160 : checkEntry (160, 491) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_162 : checkEntry (162, 491) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_166 : checkEntry (166, 509) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_170 : checkEntry (170, 521) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_172 : checkEntry (172, 563) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_176 : checkEntry (176, 541) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_178 : checkEntry (178, 541) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_184 : checkEntry (184, 557) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_186 : checkEntry (186, 563) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_188 : checkEntry (188, 593) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_190 : checkEntry (190, 577) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_196 : checkEntry (196, 601) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_202 : checkEntry (202, 613) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_204 : checkEntry (204, 617) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_206 : checkEntry (206, 643) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_208 : checkEntry (208, 631) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_210 : checkEntry (210, 641) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_214 : checkEntry (214, 647) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_216 : checkEntry (216, 659) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_218 : checkEntry (218, 661) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_220 : checkEntry (220, 673) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_222 : checkEntry (222, 673) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_226 : checkEntry (226, 743) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_232 : checkEntry (232, 701) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_236 : checkEntry (236, 719) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_238 : checkEntry (238, 727) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_244 : checkEntry (244, 739) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_246 : checkEntry (246, 743) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_248 : checkEntry (248, 751) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_250 : checkEntry (250, 757) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_254 : checkEntry (254, 769) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_256 : checkEntry (256, 773) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_260 : checkEntry (260, 787) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_262 : checkEntry (262, 797) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_266 : checkEntry (266, 809) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_268 : checkEntry (268, 827) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_274 : checkEntry (274, 839) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_276 : checkEntry (276, 857) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_280 : checkEntry (280, 853) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_286 : checkEntry (286, 863) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_288 : checkEntry (288, 881) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_290 : checkEntry (290, 907) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_292 : checkEntry (292, 881) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_296 : checkEntry (296, 911) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_298 : checkEntry (298, 911) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
private lemma check_300 : checkEntry (300, 907) = true := by decide +kernel

private lemma check_witnessTable : witnessTable.all checkEntry = true := by
  simp only [witnessTable, List.all_cons, List.all_nil, Bool.and_true,
    check_154, check_156, check_160, check_162, check_166, check_170,
    check_172, check_176, check_178, check_184, check_186, check_188,
    check_190, check_196, check_202, check_204, check_206, check_208,
    check_210, check_214, check_216, check_218, check_220, check_222,
    check_226, check_232, check_236, check_238, check_244, check_246,
    check_248, check_250, check_254, check_256, check_260, check_262,
    check_266, check_268, check_274, check_276, check_280, check_286,
    check_288, check_290, check_292, check_296, check_298, check_300]

set_option maxHeartbeats 2000000 in
private lemma mem_witness_or_prime :
    ∀ k : Fin 301, 150 < k.1 → k.1 % 2 = 0 →
      (witnessTable.any (fun kp => kp.1 == k.1) = true) ∨ Nat.Prime (k.1 - 1) := by
  decide +kernel

end OMA.Solution_mo_304251_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_304251_R1_H1_R1_H1_R1.H2 := by
  intro k m hk150 hk300 _hk10 heven hnotprime hm _ _ _
  have hmod2 : k % 2 = 0 := Nat.even_iff.mp heven
  have hlt301 : k < 301 := Nat.lt_succ_of_le hk300
  have hcov := OMA.Solution_mo_304251_R1_H1_R1_H1_R1_H2.mem_witness_or_prime ⟨k, hlt301⟩ hk150 hmod2
  rcases hcov with hmem | hprime
  · rw [List.any_eq_true] at hmem
    rcases hmem with ⟨⟨k', p⟩, hkp_mem, hk_eq⟩
    have hk' : k' = k := beq_iff_eq.mp hk_eq
    subst k'
    have hcheck :
        OMA.Solution_mo_304251_R1_H1_R1_H1_R1_H2.checkEntry (k, p) = true :=
      List.all_eq_true.mp OMA.Solution_mo_304251_R1_H1_R1_H1_R1_H2.check_witnessTable (k, p) hkp_mem
    exact OMA.Solution_mo_304251_R1_H1_R1_H1_R1_H2.checkEntry_sound k p m
      (by omega) (by omega) hcheck
  · exact False.elim (hnotprime hprime)
