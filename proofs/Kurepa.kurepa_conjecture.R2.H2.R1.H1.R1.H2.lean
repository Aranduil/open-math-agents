import OMAReductions.R_Kurepa_kurepa_conjecture_R2_H2_R1_H1_R1
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace OMA_Kurepa_H2

open Finset

private noncomputable def T (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), x ^ j / (j.factorial : ℝ)

private lemma T_zero (x : ℝ) : T 0 x = 1 := by
  simp [T]

private lemma T_succ (n : ℕ) (x : ℝ) :
    T (n + 1) x = T n x + x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simp [T, sum_range_succ]

private lemma T_eval_zero (n : ℕ) : T n 0 = 1 := by
  induction n with
  | zero => exact T_zero 0
  | succ n ih =>
    rw [T_succ, ih, zero_pow (Nat.succ_ne_zero n), zero_div, add_zero]

private lemma T_continuous (n : ℕ) : Continuous (T n) := by
  induction n with
  | zero =>
    have : T 0 = fun _ => (1 : ℝ) := funext T_zero
    rw [this]; exact continuous_const
  | succ n ih =>
    have : T (n + 1) = fun x => T n x + x ^ (n + 1) / ((n + 1).factorial : ℝ) := funext (T_succ n)
    rw [this]
    exact ih.add ((continuous_pow (n + 1)).div_const _)

private lemma T_hasDerivAt (n : ℕ) (x : ℝ) : HasDerivAt (T (n + 1)) (T n x) x := by
  induction n with
  | zero =>
    have hfun : T 1 = fun y => 1 + y := by
      ext y; rw [T_succ, T_zero]; simp
    rw [hfun, T_zero]
    have h1 : HasDerivAt (fun y : ℝ => (1 : ℝ) + y) (0 + 1) x :=
      (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
    exact h1.congr_deriv (by norm_num)
  | succ n ih =>
    have hfun : T (n + 2) = fun y => T (n + 1) y + y ^ (n + 2) / ((n + 2).factorial : ℝ) :=
      funext (T_succ (n + 1))
    rw [hfun, T_succ]
    have hterm : HasDerivAt (fun y : ℝ => y ^ (n + 2) / ((n + 2).factorial : ℝ))
        (x ^ (n + 1) / ((n + 1).factorial : ℝ)) x := by
      have h1 : HasDerivAt (fun y : ℝ => y ^ (n + 2) / ((n + 2).factorial : ℝ))
          (((n + 2 : ℕ) : ℝ) * x ^ (n + 2 - 1) / ((n + 2).factorial : ℝ)) x :=
        (hasDerivAt_pow (n + 2) x).div_const ((n + 2).factorial : ℝ)
      refine h1.congr_deriv ?_
      have hsub : n + 2 - 1 = n + 1 := by omega
      rw [hsub, Nat.factorial_succ, Nat.cast_mul]
      have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hfne : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
    exact ih.add hterm

private noncomputable def g (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * (Real.exp x - T k x)

private lemma g_eval_zero (k : ℕ) : g k 0 = 0 := by
  simp [g, T_eval_zero]

private lemma g_continuous (k : ℕ) : Continuous (g k) :=
  continuous_const.mul (Real.continuous_exp.sub (T_continuous k))

private lemma g_hasDerivAt (k : ℕ) (x : ℝ) : HasDerivAt (g (k + 1)) (- g k x) x := by
  have h1 : HasDerivAt (fun y => Real.exp y - T (k + 1) y) (Real.exp x - T k x) x :=
    (Real.hasDerivAt_exp x).sub (T_hasDerivAt k x)
  have h2 : HasDerivAt (g (k + 1)) ((-1 : ℝ) ^ (k + 2) * (Real.exp x - T k x)) x :=
    h1.const_mul ((-1 : ℝ) ^ (k + 2))
  exact h2.congr_deriv (by simp only [g, pow_succ]; ring)

private lemma g_pos (k : ℕ) : ∀ x : ℝ, x < 0 → 0 < g k x := by
  induction k with
  | zero =>
    intro x hx
    simp only [g, T_zero, zero_add, pow_one]
    have hlt : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx
    linarith
  | succ k ih =>
    have hanti : StrictAntiOn (g (k + 1)) (Set.Iic 0) := by
      apply strictAntiOn_of_deriv_neg (convex_Iic 0) (g_continuous (k + 1)).continuousOn
      intro y hy
      rw [interior_Iic] at hy
      rw [(g_hasDerivAt k y).deriv]
      linarith [ih y hy]
    intro x hx
    have hlt := hanti (Set.mem_Iic.mpr (le_of_lt hx)) (Set.mem_Iic.mpr le_rfl) hx
    rw [g_eval_zero] at hlt
    exact hlt

private def derang : ℕ → ℤ
  | 0 => 1
  | n + 1 => (n + 1 : ℤ) * derang n + (-1 : ℤ) ^ (n + 1)

private lemma derang_eq_factorial_mul_T (n : ℕ) :
    (derang n : ℝ) = (n.factorial : ℝ) * T n (-1) := by
  induction n with
  | zero =>
    simp [derang, T_zero]
  | succ n ih =>
    rw [derang, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_add, Int.cast_natCast, Int.cast_one, ih, T_succ, mul_add]
    have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hne : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [mul_div_cancel₀ _ hne, hfac]
    ring

private lemma kurepa_bounds {p : ℕ} (hp2 : 2 < p) (hodd : p % 2 = 1) :
    (derang (p - 1) : ℝ) - 1 / (p : ℝ) < ((p - 1).factorial : ℝ) * Real.exp (-1) ∧
    ((p - 1).factorial : ℝ) * Real.exp (-1) < (derang (p - 1) : ℝ) - 1 / ((p : ℝ) + 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hfac_pos : (0 : ℝ) < ((p - 1).factorial : ℝ) := by positivity
  have hsub : p - 1 + 1 = p := by omega
  have hfac_p : (p.factorial : ℝ) = (p : ℝ) * ((p - 1).factorial : ℝ) := by
    conv_lhs => rw [← hsub, Nat.factorial_succ, Nat.cast_mul, hsub]
  have hfac_p1 : ((p + 1).factorial : ℝ) = ((p : ℝ) + 1) * (p : ℝ) * ((p - 1).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hfac_p]
    ring
  have hneg_p : (-1 : ℝ) ^ p = -1 := by
    have : Odd p := Nat.odd_iff.mpr hodd
    exact this.neg_one_pow
  have hneg_p1 : (-1 : ℝ) ^ (p + 1) = 1 := by
    rw [pow_succ, hneg_p]; ring
  have hneg_p2 : (-1 : ℝ) ^ (p + 2) = -1 := by
    rw [pow_succ, hneg_p1]; ring
  have hlo_g := g_pos p (-1) (by norm_num)
  simp only [g, hneg_p1, one_mul] at hlo_g
  have hTp : T p (-1) = T (p - 1) (-1) - 1 / (p.factorial : ℝ) := by
    conv_lhs => rw [← hsub, T_succ, hsub, hneg_p]
    ring
  have hlo : (derang (p - 1) : ℝ) - 1 / (p : ℝ) < ((p - 1).factorial : ℝ) * Real.exp (-1) := by
    have h1 : ((p - 1).factorial : ℝ) * T p (-1) < ((p - 1).factorial : ℝ) * Real.exp (-1) :=
      mul_lt_mul_of_pos_left (by linarith) hfac_pos
    rw [hTp, mul_sub, ← derang_eq_factorial_mul_T] at h1
    have hsimp : ((p - 1).factorial : ℝ) * (1 / (p.factorial : ℝ)) = 1 / (p : ℝ) := by
      rw [hfac_p]; field_simp
    linarith
  have hhi_g := g_pos (p + 1) (-1) (by norm_num)
  simp only [g, hneg_p2] at hhi_g
  have hTp1 : T (p + 1) (-1) = T (p - 1) (-1) - 1 / (p.factorial : ℝ) + 1 / ((p + 1).factorial : ℝ) := by
    rw [T_succ, hTp, hneg_p1]
  have hhi : ((p - 1).factorial : ℝ) * Real.exp (-1) < (derang (p - 1) : ℝ) - 1 / ((p : ℝ) + 1) := by
    have h1 : ((p - 1).factorial : ℝ) * Real.exp (-1) < ((p - 1).factorial : ℝ) * T (p + 1) (-1) :=
      mul_lt_mul_of_pos_left (by linarith) hfac_pos
    rw [hTp1, mul_add, mul_sub, ← derang_eq_factorial_mul_T] at h1
    have hsimp : ((p - 1).factorial : ℝ) * (1 / (p.factorial : ℝ)) -
        ((p - 1).factorial : ℝ) * (1 / ((p + 1).factorial : ℝ)) = 1 / ((p : ℝ) + 1) := by
      rw [hfac_p, hfac_p1]; field_simp; ring
    linarith
  exact ⟨hlo, hhi⟩

private def derangMod : ℕ → ℕ → ℕ
  | 0, p => 1 % p
  | n + 1, p => ((n + 1) * derangMod n p + if (n + 1) % 2 = 0 then 1 else p - 1) % p

private lemma derangMod_lt (n p : ℕ) (hp : 0 < p) : derangMod n p < p := by
  cases n with
  | zero => exact Nat.mod_lt 1 hp
  | succ n => exact Nat.mod_lt _ hp

private lemma derang_modEq (n p : ℕ) (hp : 1 ≤ p) :
    derang n ≡ (derangMod n p : ℤ) [ZMOD (p : ℤ)] := by
  induction n with
  | zero =>
    simp only [derang, derangMod, Int.ModEq]
    rw [Int.natCast_mod, Int.emod_emod]
    norm_cast
  | succ n ih =>
    simp only [derang, derangMod]
    have hmod : (((((n + 1) * derangMod n p + if (n + 1) % 2 = 0 then 1 else p - 1) % p : ℕ) : ℤ)) ≡
        ((((n + 1) * derangMod n p + if (n + 1) % 2 = 0 then 1 else p - 1 : ℕ) : ℤ)) [ZMOD (p : ℤ)] := by
      rw [Int.ModEq, Int.natCast_mod, Int.emod_emod]
    apply Int.ModEq.trans _ hmod.symm
    push_cast
    apply Int.ModEq.add
    · exact ih.mul_left _
    · split_ifs with hev
      · have hpow : (-1 : ℤ) ^ (n + 1) = 1 := (Nat.even_iff.mpr hev).neg_one_pow
        rw [hpow]
      · have hodd : Odd (n + 1) := Nat.odd_iff.mpr (by omega)
        have hpow : (-1 : ℤ) ^ (n + 1) = -1 := hodd.neg_one_pow
        rw [hpow, Nat.cast_sub hp, Nat.cast_one, Int.modEq_iff_dvd]
        exact ⟨1, by ring⟩

private def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, f => f lo
  | k + 1, lo, f => allPow2 k lo f && allPow2 k (lo + 2 ^ k) f

private lemma allPow2_spec (k lo : ℕ) (f : ℕ → Bool) (h : allPow2 k lo f = true) :
    ∀ n, lo ≤ n → n < lo + 2 ^ k → f n = true := by
  induction k generalizing lo with
  | zero =>
    intro n h1 h2
    have : n = lo := by omega
    subst this; exact h
  | succ k ih =>
    unfold allPow2 at h
    rw [Bool.and_eq_true] at h
    intro n h1 h2
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hlt : n < lo + 2 ^ k
    · exact ih lo h.1 n h1 hlt
    · exact ih (lo + 2 ^ k) h.2 n (by omega) (by omega)

private lemma allPow2_of_forall (k lo : ℕ) (f : ℕ → Bool)
    (h : ∀ n, lo ≤ n → n < lo + 2 ^ k → f n = true) : allPow2 k lo f = true := by
  induction k generalizing lo with
  | zero => exact h lo le_rfl (by omega)
  | succ k ih =>
    unfold allPow2
    rw [Bool.and_eq_true]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    exact ⟨ih lo (fun n h1 h2 => h n h1 (by omega)),
           ih (lo + 2 ^ k) (fun n h1 h2 => h n (by omega) (by omega))⟩

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && allPow2 5 2 fun d => decide (n < d * d) || n % d != 0

private lemma isPrimeB_of_prime {n : ℕ} (hp : n.Prime) : isPrimeB n = true := by
  unfold isPrimeB
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hp.two_le, allPow2_of_forall 5 2 _ fun d hd1 _ => ?_⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
  by_cases hlt : n < d * d
  · exact Or.inl hlt
  · right
    intro hmod
    have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
    · omega
    · nlinarith

private def derangStepN : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, s, p, acc =>
    derangStepN k (s + 1) p ((s * acc + if s % 2 = 0 then 1 else p - 1) % p)

private lemma derangStepN_eq (k s p : ℕ) (hs : 1 ≤ s) :
    derangStepN k s p (derangMod (s - 1) p) = derangMod (s + k - 1) p := by
  induction k generalizing s with
  | zero =>
    have : s + 0 - 1 = s - 1 := by omega
    rw [this]; rfl
  | succ k ih =>
    unfold derangStepN
    have h1 : (s * derangMod (s - 1) p + if s % 2 = 0 then 1 else p - 1) % p = derangMod s p := by
      have hs_eq : s = (s - 1) + 1 := by omega
      conv_rhs => rw [hs_eq]
      simp only [derangMod, ← hs_eq]
    rw [h1]
    have h2 : s + 1 - 1 = s := by omega
    have h3 : s + 1 + k - 1 = s + (k + 1) - 1 := by omega
    have hih := ih (s + 1) (by omega)
    rw [h2, h3] at hih
    exact hih

private def checkChain (p : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, acc, [] => acc != 0
  | s, acc, (len, next) :: rest =>
    derangStepN len s p acc == next && checkChain p (s + len) next rest

private lemma checkChain_spec (p s : ℕ) (hs : 1 ≤ s) (chain : List (ℕ × ℕ))
    (h : checkChain p s (derangMod (s - 1) p) chain = true) :
    derangMod (s + (chain.map Prod.fst).sum - 1) p ≠ 0 := by
  induction chain generalizing s with
  | nil =>
    have : s + 0 - 1 = s - 1 := by omega
    simpa [checkChain, this] using h
  | cons hd tl ih =>
    rcases hd with ⟨len, next⟩
    simp only [checkChain, Bool.and_eq_true, beq_iff_eq] at h
    rw [derangStepN_eq len s p hs] at h
    have hnext : next = derangMod (s + len - 1) p := h.1.symm
    rw [hnext] at h
    have hres := ih (s + len) (by omega) h.2
    have heq : s + len + (tl.map Prod.fst).sum - 1 =
        s + (((len, next) :: tl).map Prod.fst).sum - 1 := by
      simp [List.map_cons, List.sum_cons]; omega
    rw [← heq]
    exact hres

private def primeTable : List (ℕ × List (ℕ × ℕ)) := [
  (151, [(40, 114), (40, 28), (40, 94), (30, 10)]),
  (157, [(40, 90), (40, 37), (40, 33), (36, 131)]),
  (163, [(40, 7), (40, 56), (40, 40), (40, 1), (2, 4)]),
  (167, [(40, 45), (40, 94), (40, 9), (40, 49), (6, 30)]),
  (173, [(40, 44), (40, 151), (40, 30), (40, 152), (12, 104)]),
  (179, [(40, 123), (40, 21), (40, 149), (40, 13), (18, 29)]),
  (181, [(40, 169), (40, 6), (40, 115), (40, 136), (20, 170)]),
  (191, [(40, 48), (40, 109), (40, 90), (40, 102), (30, 104)]),
  (193, [(40, 75), (40, 155), (40, 114), (40, 9), (32, 165)]),
  (197, [(40, 88), (40, 39), (40, 3), (40, 121), (36, 9)]),
  (199, [(40, 55), (40, 18), (40, 45), (40, 10), (38, 122)]),
  (211, [(40, 174), (40, 166), (40, 5), (40, 77), (40, 208), (10, 130)]),
  (223, [(40, 109), (40, 148), (40, 77), (40, 39), (40, 147), (22, 42)]),
  (227, [(40, 29), (40, 153), (40, 194), (40, 103), (40, 19), (26, 225)]),
  (229, [(40, 116), (40, 126), (40, 9), (40, 140), (40, 113), (28, 50)]),
  (233, [(40, 120), (40, 122), (40, 32), (40, 218), (40, 227), (32, 69)]),
  (239, [(40, 7), (40, 40), (40, 156), (40, 18), (40, 187), (38, 12)]),
  (241, [(40, 118), (40, 177), (40, 206), (40, 8), (40, 116), (40, 128)]),
  (251, [(40, 221), (40, 141), (40, 68), (40, 38), (40, 135), (40, 44), (10, 60)]),
  (257, [(40, 171), (40, 41), (40, 211), (40, 148), (40, 100), (40, 124), (16, 147)]),
  (263, [(40, 167), (40, 113), (40, 79), (40, 226), (40, 128), (40, 159), (22, 52)]),
  (269, [(40, 254), (40, 111), (40, 179), (40, 99), (40, 189), (40, 147), (28, 16)]),
  (271, [(40, 251), (40, 39), (40, 236), (40, 162), (40, 239), (40, 114), (30, 56)]),
  (277, [(40, 93), (40, 69), (40, 201), (40, 189), (40, 1), (40, 207), (36, 7)]),
  (281, [(40, 227), (40, 51), (40, 223), (40, 199), (40, 45), (40, 271), (40, 218)]),
  (283, [(40, 239), (40, 188), (40, 234), (40, 269), (40, 147), (40, 179), (40, 76), (2, 154)]),
  (293, [(40, 179), (40, 263), (40, 63), (40, 75), (40, 12), (40, 243), (40, 171), (12, 264)])
]

private lemma all_primes_covered :
    allPow2 8 151 (fun p =>
      decide (300 < p) || !isPrimeB p || primeTable.any (fun e => e.1 == p)) = true := by decide

private lemma table_valid :
    primeTable.all (fun e =>
      (e.2.map Prod.fst).sum == e.1 - 1 &&
      checkChain e.1 1 (1 % e.1) e.2) = true := by decide

end OMA_Kurepa_H2

theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_R2_H2_R1_H1_R1.H2 := by
  intro p q hlo150 hhi hlo hp ⟨h1, h2⟩
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have ⟨hb1, hb2⟩ := OMA_Kurepa_H2.kurepa_bounds hlo hodd
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hdiff_lt : (1 : ℝ) / (p : ℝ) - 1 / ((p : ℝ) + 1) < 1 := by
    have hge : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
    have h1p : (1 : ℝ) / (p : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hge
    have h2p : (0 : ℝ) < 1 / ((p : ℝ) + 1) := by positivity
    linarith
  have hlt1 : ((p : ℤ) * (q : ℤ) - OMA_Kurepa_H2.derang (p - 1) : ℝ) < 1 := by
    push_cast; linarith
  have hlt2 : (OMA_Kurepa_H2.derang (p - 1) - (p : ℤ) * (q : ℤ) : ℝ) < 1 := by
    push_cast; linarith
  have hlt1z : (p : ℤ) * (q : ℤ) - OMA_Kurepa_H2.derang (p - 1) < 1 := by
    exact_mod_cast hlt1
  have hlt2z : OMA_Kurepa_H2.derang (p - 1) - (p : ℤ) * (q : ℤ) < 1 := by
    exact_mod_cast hlt2
  have heq : OMA_Kurepa_H2.derang (p - 1) = (p : ℤ) * (q : ℤ) := by omega
  have hmodEq := OMA_Kurepa_H2.derang_modEq (p - 1) p (by omega)
  rw [heq] at hmodEq
  have hzero : OMA_Kurepa_H2.derangMod (p - 1) p = 0 := by
    rw [Int.ModEq, Int.mul_emod_right] at hmodEq
    have hlt := OMA_Kurepa_H2.derangMod_lt (p - 1) p (by omega)
    have hmod_nat : (OMA_Kurepa_H2.derangMod (p - 1) p : ℤ) % (p : ℤ) =
        (OMA_Kurepa_H2.derangMod (p - 1) p : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod_nat] at hmodEq
    omega
  have hcov := OMA_Kurepa_H2.allPow2_spec 8 151 _ OMA_Kurepa_H2.all_primes_covered p (by omega) (by omega)
  have hpb := OMA_Kurepa_H2.isPrimeB_of_prime hp
  simp only [decide_eq_false (by omega : ¬ 300 < p), hpb, Bool.not_true, Bool.false_or] at hcov
  rw [List.any_eq_true] at hcov
  rcases hcov with ⟨e, hmem, heq_p⟩
  simp only [beq_iff_eq] at heq_p
  have hval := OMA_Kurepa_H2.table_valid
  rw [List.all_eq_true] at hval
  have he := hval e hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  have hneq := OMA_Kurepa_H2.checkChain_spec e.1 1 (by omega) e.2 he.2
  have hidx : 1 + (e.2.map Prod.fst).sum - 1 = p - 1 := by omega
  rw [hidx, heq_p] at hneq
  exact hneq hzero
