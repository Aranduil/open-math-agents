import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H4_R1
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Bitwise

-- Scott Patterson (@scottypotty62-sketch) with OpenAI Codex.
-- Adapted from sun-consecutive-lcm, including the slot cap and lifting
-- arguments credited in SunReduction.lean.
-- SunReduction
section

namespace OMA.R_mo_507228_c2_R2
open Finset

private theorem lcm_full_iff {k W : ℕ} (hk : 0 < k) (hW : 0 < W) (x : Fin k → ℕ)
    (hx : ∀ i, x i ∣ W) :
    univ.lcm x = W ↔ ∀ p : ℕ, p.Prime → ¬ ∀ i, p * x i ∣ W := by
  constructor
  · intro he p hp hall
    have hpw : p ∣ W := (dvd_mul_right p _).trans (hall ⟨0,hk⟩)
    have hd : univ.lcm x ∣ W / p := by
      apply Finset.lcm_dvd
      intro i _
      apply Nat.dvd_of_mul_dvd_mul_left hp.pos
      rw [Nat.mul_div_cancel' hpw]
      exact hall i
    rw [he] at hd
    exact (Nat.not_le_of_gt (Nat.div_lt_self hW hp.one_lt))
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hW hpw) hp.pos) hd)
  · intro h
    have hL : univ.lcm x ∣ W := Finset.lcm_dvd (fun i _ => hx i)
    obtain ⟨d,hd⟩ := hL
    have h1 : d = 1 := by
      by_contra hne
      obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
      apply h p hp
      intro i
      exact (mul_dvd_mul hpd (dvd_lcm (mem_univ i))).trans (dvd_of_eq ((mul_comm _ _).trans hd.symm))
    rw [h1,mul_one] at hd
    exact hd.symm

private theorem prime_short {p k r : ℕ} (hp : p.Prime) (hk : 0 < k)
    (h : ∀ i : Fin k, p ∣ ∏ j ∈ univ.erase i, (r + j.val)) : p ≤ k-1 := by
  obtain ⟨i,_,hi⟩ := hp.prime.exists_mem_finset_dvd (h ⟨0,hk⟩)
  obtain ⟨j,hj,hh⟩ := hp.prime.exists_mem_finset_dvd (h i)
  have hne : j.val ≠ i.val := fun hji => (mem_erase.mp hj).1 (Fin.ext hji)
  rcases lt_or_gt_of_ne hne with ht|ht
  · have hd := Nat.dvd_sub hi hh
    exact (Nat.le_of_dvd (show 0 < r+i.val-(r+j.val) by omega) hd).trans (by omega)
  · have hd := Nat.dvd_sub hh hi
    exact (Nat.le_of_dvd (show 0 < r+j.val-(r+i.val) by omega) hd).trans (by omega)

lemma slotCap_dvd_W {k t : ℕ} (i : Fin k) :
    (i.val.factorial * (k-1-i.val).factorial) ∣ ∏ j ∈ univ.erase i, (t + j.val) := by
  classical
  let s1 : Finset (Fin k) := univ.filter (fun j : Fin k => j.val < i.val)
  let s2 : Finset (Fin k) := univ.filter (fun j : Fin k => i.val < j.val)
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2; omega
  have hunion : s1 ∪ s2 = univ.erase i := by
    ext j
    simp only [s1, s2, mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · intro h heq
      rcases h with h | h <;> rw [heq] at h <;> omega
    · intro h
      have hne : j.val ≠ i.val := fun hv => h (Fin.ext hv)
      omega
  rw [← hunion, Finset.prod_union hdisj]
  apply mul_dvd_mul
  · have hprod1 : ∏ j ∈ s1, (t + j.val) = t.ascFactorial i.val := by
      rw [Nat.ascFactorial_eq_prod_range]
      symm
      apply Finset.prod_nbij (fun m => if h : m < k then ⟨m, h⟩ else i)
      · intro m hm
        have hmi : m < i.val := Finset.mem_range.mp hm
        have hmk : m < k := hmi.trans i.isLt
        simp only [s1, mem_filter, mem_univ, true_and, dif_pos hmk]
        exact hmi
      · intro m1 hm1 m2 hm2 heq
        have h1 : m1 < k := (Finset.mem_range.mp hm1).trans i.isLt
        have h2 : m2 < k := (Finset.mem_range.mp hm2).trans i.isLt
        simp only [dif_pos h1, dif_pos h2, Fin.mk.injEq] at heq
        exact heq
      · intro j hj
        have hji : j.val < i.val := (Finset.mem_filter.mp hj).2
        refine ⟨j.val, Finset.mem_range.mpr hji, ?_⟩
        simp [j.isLt]
      · intro m hm
        have hmk : m < k := (Finset.mem_range.mp hm).trans i.isLt
        simp [hmk]
    rw [hprod1]
    exact t.factorial_dvd_ascFactorial i.val
  · have hprod2 : ∏ j ∈ s2, (t + j.val) = (t + i.val + 1).ascFactorial (k - 1 - i.val) := by
      rw [Nat.ascFactorial_eq_prod_range]
      symm
      apply Finset.prod_nbij (fun m => if h : i.val + 1 + m < k then ⟨i.val + 1 + m, h⟩ else i)
      · intro m hm
        have hmr : m < k - 1 - i.val := Finset.mem_range.mp hm
        have hmk : i.val + 1 + m < k := by omega
        simp only [s2, mem_filter, mem_univ, true_and, dif_pos hmk]
        omega
      · intro m1 hm1 m2 hm2 heq
        have h1 : i.val + 1 + m1 < k := by have := Finset.mem_range.mp hm1; omega
        have h2 : i.val + 1 + m2 < k := by have := Finset.mem_range.mp hm2; omega
        simp only [dif_pos h1, dif_pos h2, Fin.mk.injEq] at heq
        omega
      · intro j hj
        have hij : i.val < j.val := (Finset.mem_filter.mp hj).2
        refine ⟨j.val - i.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hmk : i.val + 1 + (j.val - i.val - 1) < k := by omega
        simp only [dif_pos hmk]
        ext; dsimp only; omega
      · intro m hm
        have hmk : i.val + 1 + m < k := by have := Finset.mem_range.mp hm; omega
        simp only [dif_pos hmk]
        omega
    rw [hprod2]
    exact (t + i.val + 1).factorial_dvd_ascFactorial (k - 1 - i.val)

private lemma factorization_le_of_sub_dvd {p a b d : ℕ} (hp : p.Prime)
    (hd : d ≠ 0) (hle : a.factorization p ≤ b.factorization p)
    (hsub : a + d = b ∨ b + d = a) : a.factorization p ≤ d.factorization p := by
  rw [← hp.pow_dvd_iff_le_factorization hd]
  have hpa : p ^ a.factorization p ∣ a := Nat.ordProj_dvd a p
  have hpb : p ^ a.factorization p ∣ b :=
    (Nat.pow_dvd_pow p hle).trans (Nat.ordProj_dvd b p)
  rcases hsub with h | h
  · exact (Nat.dvd_add_right hpa).mp (h ▸ hpb)
  · exact (Nat.dvd_add_right hpb).mp (h ▸ hpa)

private lemma factorization_W_le_slotCap {k t p : ℕ} (hp : p.Prime) (ht : 0 < t)
    (j : Fin k) (hmax : ∀ i : Fin k, (t + i.val).factorization p ≤ (t + j.val).factorization p) :
    (∏ i ∈ univ.erase j, (t + i.val)).factorization p ≤ ((j.val.factorial * (k-1-j.val).factorial)).factorization p := by
  classical
  have hnz : ∀ i ∈ univ.erase j, t + i.val ≠ 0 := fun i _ => by omega
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply]
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), Finsupp.add_apply]
  let s1 : Finset (Fin k) := univ.filter (fun i : Fin k => i.val < j.val)
  let s2 : Finset (Fin k) := univ.filter (fun i : Fin k => j.val < i.val)
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hunion : s1 ∪ s2 = univ.erase j := by
    ext i
    simp only [s1, s2, mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · intro h heq; rcases h with h | h <;> rw [heq] at h <;> omega
    · intro h; have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv); omega
  rw [← hunion, Finset.sum_union hdisj]
  apply Nat.add_le_add
  · have hfac1 : j.val.factorial = ∏ i ∈ s1, (j.val - i.val) := by
      rw [Nat.factorial_eq_prod_range_add_one]
      apply Finset.prod_nbij (fun m => if h : j.val - 1 - m < k then ⟨j.val - 1 - m, h⟩ else j)
      · intro m hm
        have hm' : m < j.val := Finset.mem_range.mp hm
        have hmk : j.val - 1 - m < k := by omega
        simp only [s1, mem_filter, mem_univ, true_and, dif_pos hmk]; omega
      · intro m1 hm1 m2 hm2 heq
        have h1 : m1 < j.val := Finset.mem_range.mp hm1
        have h2 : m2 < j.val := Finset.mem_range.mp hm2
        have hk1 : j.val - 1 - m1 < k := by omega
        have hk2 : j.val - 1 - m2 < k := by omega
        simp only [dif_pos hk1, dif_pos hk2, Fin.mk.injEq] at heq; omega
      · intro i hi
        have hij : i.val < j.val := (Finset.mem_filter.mp hi).2
        refine ⟨j.val - 1 - i.val, Finset.mem_range.mpr (by omega), ?_⟩
        have hmk : j.val - 1 - (j.val - 1 - i.val) < k := by omega
        simp only [dif_pos hmk]; ext; dsimp only; omega
      · intro m hm
        have hm' : m < j.val := Finset.mem_range.mp hm
        have hmk : j.val - 1 - m < k := by omega
        simp only [dif_pos hmk]; omega
    rw [hfac1, Nat.factorization_prod (fun i hi => by have := (Finset.mem_filter.mp hi).2; omega),
      Finsupp.finsetSum_apply]
    apply Finset.sum_le_sum
    intro i hi
    have hij : i.val < j.val := (Finset.mem_filter.mp hi).2
    exact factorization_le_of_sub_dvd hp (by omega) (hmax i) (Or.inl (by omega))
  · have hfac2 : (k - 1 - j.val).factorial = ∏ i ∈ s2, (i.val - j.val) := by
      rw [Nat.factorial_eq_prod_range_add_one]
      apply Finset.prod_nbij (fun m => if h : j.val + 1 + m < k then ⟨j.val + 1 + m, h⟩ else j)
      · intro m hm
        have hm' : m < k - 1 - j.val := Finset.mem_range.mp hm
        have hmk : j.val + 1 + m < k := by omega
        simp only [s2, mem_filter, mem_univ, true_and, dif_pos hmk]; omega
      · intro m1 hm1 m2 hm2 heq
        have h1 : m1 < k - 1 - j.val := Finset.mem_range.mp hm1
        have h2 : m2 < k - 1 - j.val := Finset.mem_range.mp hm2
        have hk1 : j.val + 1 + m1 < k := by omega
        have hk2 : j.val + 1 + m2 < k := by omega
        simp only [dif_pos hk1, dif_pos hk2, Fin.mk.injEq] at heq; omega
      · intro i hi
        have hji : j.val < i.val := (Finset.mem_filter.mp hi).2
        refine ⟨i.val - j.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hmk : j.val + 1 + (i.val - j.val - 1) < k := by omega
        simp only [dif_pos hmk]; ext; dsimp only; omega
      · intro m hm
        have hm' : m < k - 1 - j.val := Finset.mem_range.mp hm
        have hmk : j.val + 1 + m < k := by omega
        simp only [dif_pos hmk]; omega
    rw [hfac2, Nat.factorization_prod (fun i hi => by have := (Finset.mem_filter.mp hi).2; omega),
      Finsupp.finsetSum_apply]
    apply Finset.sum_le_sum
    intro i hi
    have hji : j.val < i.val := (Finset.mem_filter.mp hi).2
    exact factorization_le_of_sub_dvd hp (by omega) (hmax i) (Or.inr (by omega))

theorem product_identity {k r : ℕ} (hr : 0 < r) (i : Fin k) :
    (r + i.val) * (∏ j ∈ univ.erase i, (r+j.val)) = k.factorial * ((r - 1) + k).choose k := by
  rw [Finset.mul_prod_erase _ (fun j : Fin k => r + j.val) (mem_univ i)]
  rw [Fin.prod_univ_eq_prod_range (fun j => r + j),
    ← Nat.ascFactorial_eq_prod_range, ← Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.sub_add_cancel hr]

private lemma two_multiples {k r q : ℕ} {i j : Fin k} (hij : i ≠ j)
    (hi : q ∣ r + i.val) (hj : q ∣ r + j.val) :
    ∃ s : ℕ, 0 < s ∧ s + q ≤ k ∧ q ∣ r + s - 1 := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h|h
  · have hq := Nat.le_of_dvd (show 0 < r + j.val - (r + i.val) by omega) (Nat.dvd_sub hj hi)
    exact ⟨i.val + 1, by omega, by omega, by rw [show r + (i.val + 1) - 1 = r + i.val by omega]; exact hi⟩
  · have hq := Nat.le_of_dvd (show 0 < r + i.val - (r + j.val) by omega) (Nat.dvd_sub hi hj)
    exact ⟨j.val + 1, by omega, by omega, by rw [show r + (j.val + 1) - 1 = r + j.val by omega]; exact hj⟩

private lemma carry {n k s q : ℕ} (hs : 0 < s) (ht : s + q ≤ k)
    (hd : q ∣ n + s) (hq : k < 2*q) : q ≤ k % q + n % q := by
  have h : q ≤ n % q + s := by
    by_contra! h'
    have e := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show s < q by omega), Nat.mod_eq_of_lt h'] at e
    omega
  rw [Nat.mod_eq_sub_mod (show q ≤ k by omega),
    Nat.mod_eq_of_lt (show k - q < q by omega)]
  omega

private lemma carry_factor {r k s p e : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hs : 0 < s) (ht : s + p^e ≤ k) (hd : p^e ∣ r + s - 1)
    (hq : k < 2*p^e) :
    0 < (((r-1)+k).choose k).factorization p := by
  have he : 0 < e := by
    by_contra! h
    rw [show e = 0 by omega, pow_zero] at ht hq
    omega
  have hde : p^e ∣ (r - 1) + s := by rw [show r - 1 + s = r + s - 1 by omega]; exact hd
  let b := Nat.log p (r - 1 + k) + e + 1
  rw [Nat.factorization_choose' hp (show Nat.log p (r - 1 + k) < b by dsimp [b]; omega)]
  apply Finset.card_pos.mpr
  exact ⟨e, mem_filter.mpr ⟨mem_Ico.mpr ⟨he, by dsimp [b]; omega⟩, carry hs ht hde hq⟩⟩

theorem short_bound {k d r p : ℕ} {i : Fin k} (hr : 0 < r) (h : ∀ p : ℕ, p.Prime → p < k →
      ∃ j : Fin k, j ≠ i ∧ (r+i.val).factorization p ≤ (r+j.val).factorization p)
    (hD : ∀ h : ℕ, 0 < h → h ≤ k/2 → h * d ∣ k.factorial)
    (hp : p.Prime) (hlt : p < k) :
    d.factorization p ≤ ((∏ j ∈ univ.erase i, (r+j.val))).factorization p := by
  obtain ⟨j,hji,hmax⟩ := h p hp hlt
  let e := (r + i.val).factorization p
  have hi : p^e ∣ r + i.val := Nat.ordProj_dvd _ _
  have hj : p^e ∣ r + j.val := (Nat.pow_dvd_pow p hmax).trans (Nat.ordProj_dvd _ _)
  obtain ⟨s,hs,ht,hd⟩ := two_multiples hji hj hi
  have lower (a : ℕ) (ha : p^a ≤ k/2) :
      a + d.factorization p ≤ k.factorial.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _), pow_add]
    exact (mul_dvd_mul (dvd_refl _) (Nat.ordProj_dvd _ _)).trans
      (hD _ (pow_pos hp.pos _) ha)
  have hco : 0 < (∏ j ∈ univ.erase i, (r+j.val)) := Finset.prod_pos (fun _ _ => by omega)
  have heq : e + ((∏ j ∈ univ.erase i, (r+j.val))).factorization p =
      k.factorial.factorization p + (((r-1)+k).choose k).factorization p := by
    have eq := congrArg (fun a : ℕ => a.factorization p) (product_identity hr i)
    change ((r + i.val) * (∏ j ∈ univ.erase i, (r+j.val))).factorization p = (k.factorial * ((r-1+k).choose k)).factorization p at eq
    rw [Nat.factorization_mul (by omega) hco.ne', Nat.factorization_mul
      (Nat.factorial_ne_zero _) (Nat.choose_pos (by omega)).ne', Finsupp.add_apply,
      Finsupp.add_apply] at eq
    exact eq
  by_cases hb : p^e ≤ k/2
  · have := lower e hb
    omega
  have hc := carry_factor hp hr hs ht hd (by omega)
  have h1 : 0 < e := by
    by_contra! he
    rw [show e = 0 by omega, pow_zero] at ht hb
    omega
  have h2 : p^(e-1) ≤ k/2 := by
    have hmul := Nat.mul_le_mul_left (p^(e-1)) hp.two_le
    rw [← pow_succ, Nat.sub_add_cancel h1] at hmul
    omega
  have := lower _ h2
  omega

theorem universal_of_multiples {k d : ℕ} (hm : d ∣ (k-1).factorial)
    (hD : ∀ h : ℕ, 0 < h → h ≤ k/2 → h * d ∣ k.factorial) :
    ∀ r : ℕ, 0 < r → ∀ i : Fin k,
      (∀ p : ℕ, p.Prime → p < k →
        ∃ j : Fin k, j ≠ i ∧ (r+i.val).factorization p ≤ (r+j.val).factorization p) →
      d ∣ (∏ j ∈ univ.erase i, (r+j.val)) := by
  intro r hr i hi
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hm (Nat.factorial_pos _)
  have hco : 0 < (∏ j ∈ univ.erase i, (r+j.val)) := Finset.prod_pos (fun _ _ => by omega)
  rw [← Nat.factorization_le_iff_dvd hd.ne' hco.ne']
  intro p
  by_cases hp : p.Prime
  · by_cases hlt : p < k
    · exact short_bound hr hi hD hp hlt
    have hle := (Nat.factorization_le_iff_dvd hd.ne' (Nat.factorial_ne_zero _)).mpr hm p
    have hzero : (k - 1).factorial.factorization p = 0 :=
      Nat.factorization_factorial_eq_zero_of_lt (by have := hp.pos; omega)
    exact hle.trans (hzero.le.trans (Nat.zero_le _))
  · exact (Nat.factorization_eq_zero_of_not_prime d hp).le.trans (Nat.zero_le _)

private lemma half_dvd (k : ℕ) : (Icc 1 (k/2)).lcm (id : ℕ → ℕ) ∣ k.factorial := by
  apply Finset.lcm_dvd
  intro h hh
  obtain ⟨ha,hb⟩ := mem_Icc.mp hh
  exact Nat.dvd_factorial (m := h) ha (by omega)

theorem free_divisor {r k : ℕ} (hr : 0 < r) (i : Fin k)
    (h : ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
         (r+i.val).factorization p ≤ (r+j.val).factorization p) :
    Nat.gcd (k-1).factorial (k.factorial / (Icc 1 (k/2)).lcm id) ∣
      (∏ j ∈ univ.erase i, (r+j.val)) := by
  refine universal_of_multiples (Nat.gcd_dvd_left _ _) ?_ r hr i h
  intro x hx hy
  have hv : x ∣ (Icc 1 (k/2)).lcm (id : ℕ → ℕ) :=
    Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hx,hy⟩)
  exact (mul_dvd_mul hv (dvd_refl _)).trans
    ((Nat.dvd_div_iff_mul_dvd (half_dvd k)).mp (Nat.gcd_dvd_right _ _))

theorem lift_coefficients {k r : ℕ} (hk : 0 < k) (hr : 0 < r) (a : Fin k → ℕ)
    (hd : ∀ i, 0 < a i ∧ a i ∣ ∏ j ∈ univ.erase i, (r+j.val))
    (hm : ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) :
    univ.lcm (fun i : Fin k => a i * (r + i.val)) = ∏ j : Fin k, (r + j.val) := by
  have divide (i : Fin k) (w : ℕ) :
      w * (r + i.val) ∣ ∏ j : Fin k, (r + j.val) ↔
        w ∣ ∏ j ∈ univ.erase i, (r + j.val) := by
    rw [← prod_erase_mul _ (fun j : Fin k => r + j.val) (mem_univ i)]
    exact Nat.mul_dvd_mul_iff_right (Nat.add_pos_left hr _)
  have hdv (i : Fin k) : a i * (r + i.val) ∣ ∏ j : Fin k, (r + j.val) :=
    (divide i _).mpr (hd i).2
  have hpos : 0 < ∏ j : Fin k, (r + j.val) := prod_pos (fun _ _ => Nat.add_pos_left hr _)
  refine (lcm_full_iff hk hpos _ hdv).mpr ?_
  intro p hp bad
  have hbad (i : Fin k) : p * a i ∣ ∏ j ∈ univ.erase i, (r + j.val) :=
    (divide i _).mp (by rw [mul_assoc]; exact bad i)
  have hpk := prime_short hp hk fun i => (dvd_mul_right _ _).trans (hbad i)
  obtain ⟨j,hmax,hcap⟩ := hm p hp (by omega)
  have hW_le := factorization_W_le_slotCap hp hr j hmax
  have ha := (hd j).1.ne'
  have hpa := (hp.pow_dvd_iff_le_factorization ha).mp hcap
  have hw : ∏ i ∈ univ.erase j, (r+i.val) ≠ 0 :=
    (prod_pos (fun _ _ => Nat.add_pos_left hr _)).ne'
  have hfac := (Nat.factorization_le_iff_dvd (mul_ne_zero hp.ne_zero ha) hw).mpr (hbad j) p
  rw [Nat.factorization_mul hp.ne_zero ha, Finsupp.add_apply, hp.factorization_self] at hfac
  omega
end OMA.R_mo_507228_c2_R2
end

-- DivisorNets
section
namespace SunNets

def Cover (X V W D : ℕ) : Prop :=
  ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ W*q →
    ∃ d : ℕ, 0 < d ∧ d ∣ D ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q)

variable {X V W D : ℕ}

theorem one (X : ℕ) : Cover X 1 (X+1) 1 := by
  intro n q hq lo hi
  exact ⟨1, Nat.zero_lt_one, dvd_refl _, lo, by simpa using hi⟩

theorem stretch {u v : ℕ} (hx : 0 < X) (hu : 0 < u) (hv : 0 < v)
    (net : Cover X V W D) (join : X*(V*u) ≤ W*v) :
    Cover X (V*v) (W*u) (D*(u*v)) := by
  intro n q hq lo hi
  by_cases small : X*n ≤ W*(v*q)
  · rw [Nat.mul_assoc] at lo
    obtain ⟨d, hd, hdv, hlo, hhi⟩ := net n (v*q) (Nat.mul_pos hv hq) lo small
    refine ⟨d*v, Nat.mul_pos hd hv, Nat.mul_dvd_mul hdv (Nat.dvd_mul_left _ _), ?_, ?_⟩
    · rw [Nat.mul_assoc]; exact hlo
    · rw [Nat.mul_assoc d v q]; exact hhi
  · have lower : V*(u*q) ≤ n := by
      apply Nat.le_of_mul_le_mul_left _ hx
      calc
        X*(V*(u*q)) = X*(V*u)*q := by ac_rfl
        _ ≤ W*v*q := Nat.mul_le_mul_right q join
        _ = W*(v*q) := by ac_rfl
        _ ≤ X*n := by omega
    rw [Nat.mul_assoc W] at hi
    obtain ⟨d, hd, hdv, hlo, hhi⟩ := net n (u*q) (Nat.mul_pos hu hq) lower hi
    refine ⟨d*u, Nat.mul_pos hd hu, Nat.mul_dvd_mul hdv (Nat.dvd_mul_right _ _), ?_, ?_⟩
    · rw [Nat.mul_assoc]; exact hlo
    · rw [Nat.mul_assoc d u q]; exact hhi

def Chain (X : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Prop
  | [], U, V => U = 1 ∧ V = 1
  | (u,v)::ps, U, V =>
      ∃ a b, Chain X ps a b ∧ 0 < v ∧ v ≤ u ∧ X*(b*u) ≤ ((X+1)*a)*v ∧
        U = a*u ∧ V = b*v

theorem pairs {ps : List (ℕ × ℕ)} {U : ℕ} (hx : 0 < X) (c : Chain X ps U V) :
    Cover X V ((X+1)*U) (U*V) := by
  induction ps generalizing U V with
  | nil =>
    obtain ⟨rfl,rfl⟩ := c
    simpa using one X
  | cons d ps ih =>
    obtain ⟨u,v⟩ := d
    obtain ⟨a,b,cert,hv,hvu,join,rfl,rfl⟩ := c
    have h := stretch hx (Nat.lt_of_lt_of_le hv hvu) hv (ih cert) join
    rw [show (a*b)*(u*v) = a*u*(b*v) by ac_rfl, Nat.mul_assoc (X+1)] at h
    exact h

theorem factor {p : ℕ} (hx : 0 < X) (net : Cover X V W D)
    (hp : 0 < p) (join : X*(V*p) ≤ W) :
    Cover X V (W*p) (D*p) := by
  simpa only [Nat.mul_one] using
    stretch hx hp Nat.zero_lt_one net (by simpa only [Nat.mul_one] using join)

theorem powers (hx : 0 < X) (net : Cover X V W D) (join : X*(V*2) ≤ W)
    (t : ℕ) : Cover X V (W*2^t) (D*2^t) := by
  induction t with
  | zero => simpa using net
  | succ t ih =>
    have h1 : W ≤ W*2^t := Nat.le_mul_of_pos_right W (Nat.pow_pos (by decide))
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact factor hx ih (by decide) (join.trans h1)

theorem extend {m : ℕ} (hx : 0 < X) (net : Cover X V W D) (hm : 0 < m)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ m → X*(V*p) ≤ W) :
    Cover X V (W*m) (D*m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases eq : m = 1
    · simpa [eq] using net
    obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd eq
    have cap := smooth p hp dvd
    obtain ⟨r,rfl⟩ := dvd
    have hr : 0 < r := Nat.pos_of_ne_zero (by intro z; rw [z,Nat.mul_zero] at hm; omega)
    have lt : r < p*r := by
      simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hr
    have small := ih r lt hr (fun g hg hd => smooth g hg (hd.trans (Nat.dvd_mul_left _ _)))
    have wide : W ≤ W*r := Nat.le_mul_of_pos_right _ hr
    have h := factor hx small hp.pos (cap.trans wide)
    rw [show W*(p*r) = W*r*p by ac_rfl, show D*(p*r) = D*r*p by ac_rfl]
    exact h

theorem ratio {ps : List (ℕ × ℕ)} {U m t : ℕ}
    (hx : 0 < X) (chain : Chain X ps U V) (wide : X*(V*2) ≤ (X+1)*U)
    (hm : 0 < m) (smooth : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^t) :
    Cover X V ((X+1)*U*2^t*m) (U*V*2^t*m) := by
  apply extend hx (powers hx (pairs hx chain) wide t) hm
  intro p hp hd
  have v : X*V ≤ (X+1)*U := (Nat.mul_le_mul_left X
    (Nat.le_mul_of_pos_right V (by decide : 0 < 2))).trans wide
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul v (smooth p hp hd)

theorem addPoint {d : ℕ} (net : Cover X V W D) (hx : 0 < X)
    (hd : 0 < d) (dvd : d ∣ D) (join : X*d ≤ W) :
    Cover X V ((X+1)*d) D := by
  intro n q hq lo hi
  by_cases ok : X*n ≤ W*q
  · exact net _ _ hq lo ok
  refine ⟨d,hd,dvd,?_,by rwa [← Nat.mul_assoc]⟩
  apply Nat.le_of_mul_le_mul_left _ hx
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right q join).trans (by omega)

theorem start {d : ℕ} (X : ℕ) (hd : 0 < d) (dvd : d ∣ D) (low : d ≤ V) :
    Cover X V ((X+1)*d) D := by
  intro n q hq lo hi
  exact ⟨d,hd,dvd,(Nat.mul_le_mul_right q low).trans lo,by rwa [← Nat.mul_assoc]⟩

theorem cyclic {m t : ℕ} (hx : 0 < X) (net : Cover X V W D)
    (join : X*(V*2) ≤ W) (hm : 0 < m)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^t) :
    Cover X V (W*2^t*m) (D*2^t*m) := by
  apply extend hx (powers hx net join t) hm
  intro p hp hd
  have v : X*V ≤ W := (Nat.mul_le_mul_left X
    (Nat.le_mul_of_pos_right V (by decide : 0 < 2))).trans join
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul v (smooth p hp hd)

theorem reciprocal {n q : ℕ} (net : Cover X V W D)
    (hx : 0 < X) (hD : 0 < D) (hn : 0 < n)
    (lo : (X+1)*D*q ≤ W*n) (hi : V*(X*n) ≤ (X+1)*D*q) :
    ∃ a : ℕ, 0 < a ∧ a ∣ D ∧ a*q ≤ n ∧ X*n ≤ (X+1)*(a*q) := by
  have top : X*((X+1)*D*q) ≤ W*(X*n) := by
    rw [show W*(X*n) = X*(W*n) by ac_rfl]
    exact Nat.mul_le_mul_left _ lo
  obtain ⟨d,hd,dvd,h₁,h₂⟩ := net _ _ (Nat.mul_pos hx hn) hi top
  obtain ⟨a,rfl⟩ := dvd
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h,Nat.mul_zero] at hD; omega)
  refine ⟨a,ha,Nat.dvd_mul_left _ _,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hx (Nat.mul_pos (Nat.succ_pos X) hd))
    exact (show X*((X+1)*d)*(a*q) = X*((X+1)*(d*a)*q) by ac_rfl).le.trans
      (h₂.trans (show (X+1)*(d*(X*n)) = X*((X+1)*d)*n by ac_rfl).le)
  · apply Nat.le_of_mul_le_mul_left _ hd
    exact h₁.trans (show (X+1)*(d*a)*q = d*((X+1)*(a*q)) by ac_rfl).le

end SunNets
end

-- SunDescent
section
namespace SunDescent
open SunNets

theorem approximate {X V W D : ℕ} {z : ℚ} (net : Cover X V W D)
    (lo : (V : ℚ) ≤ z) (hi : (X : ℚ)*z ≤ W) :
    ∃ d : ℕ, 0 < d ∧ d ∣ D ∧ (d : ℚ) ≤ z ∧ (X : ℚ)*(z-d) ≤ z := by
  have hz : 0 ≤ z := le_trans (Nat.cast_nonneg V) lo
  let n := z.num.toNat
  let q := z.den
  have hq : 0 < q := z.den_pos
  have hqr : 0 < (q : ℚ) := by exact_mod_cast hq
  have h : (n : ℚ)/(q : ℚ) = z := by
    have he : (n : ℤ) = z.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hz)
    rw [← Int.cast_natCast, he]
    exact Rat.num_div_den z
  rw [← h] at lo hi ⊢
  rw [le_div_iff₀ hqr] at lo
  rw [← mul_div_assoc, div_le_iff₀ hqr] at hi
  obtain ⟨d,hd,dvd,low,high⟩ := net n q hq (by exact_mod_cast lo) (by exact_mod_cast hi)
  have dl : (d : ℚ) ≤ (n : ℚ)/q := (le_div_iff₀ hqr).2 (by exact_mod_cast low)
  have du : (X : ℚ)*((n : ℚ)/q) ≤ ((X : ℚ)+1)*d := by
    rw [← mul_div_assoc, div_le_iff₀ hqr, mul_assoc ((X : ℚ)+1)]
    exact_mod_cast high
  exact ⟨d,hd,dvd,dl,by linarith⟩

theorem solve {p q c R B ρ V : ℚ} (order : p < q)
    (lo : (q-p)*V ≤ B-p*R-(c-p)*ρ)
    (hi : (q-p)*V ≤ q*R-B-(q-c)*ρ) :
    ∃ u v : ℚ, V ≤ u ∧ V ≤ v ∧ u + v = R-ρ ∧ p*u + q*v = B-c*ρ := by
  have gap : 0 < q-p := sub_pos.mpr order
  let v := (B-p*R-(c-p)*ρ)/(q-p)
  have hv : (q-p)*v = B-p*R-(c-p)*ρ := by
    unfold v
    rw [mul_div_cancel₀ _ gap.ne']
  refine ⟨R-ρ-v,v,?_,?_,by ring,by linarith⟩
  · apply le_of_mul_le_mul_left _ gap
    linarith
  · apply le_of_mul_le_mul_left _ gap
    linarith

theorem step {X V W₁ W₂ D₁ D₂ R Z : ℕ} {p q c B A f ρ L : ℚ}
    (hx : 0 < X) (ha : 0 ≤ A) (hf : 2 ≤ f)
    (rle : (R : ℚ) ≤ A) (base : 2 ≤ ρ)
    (target : (X : ℚ)*ρ = (f-1)*A)
    (floorlo : (Z : ℚ)*X ≤ f*A) (floorhi : f*A < ((Z : ℚ)+1)*X)
    (order : p < q) (lp : |p-c| ≤ L) (lq : |q-c| ≤ L)
    (lo : (q-p)*(V : ℚ) ≤ B-p*R-(c-p)*ρ)
    (hi : (q-p)*(V : ℚ) ≤ q*R-B-(q-c)*ρ)
    (left : Cover X V W₁ D₁) (right : Cover X V W₂ D₂)
    (wide₁ : (X : ℚ)*A ≤ W₁) (wide₂ : (X : ℚ)*A ≤ W₂) :
    ∃ x y r : ℕ, 0 < x ∧ x ∣ D₁ ∧ 0 < y ∧ y ∣ D₂ ∧
      R + 2 = x + y + r ∧ Z ≤ 2*r ∧ r ≤ Z ∧
      f * |(B-p*((x : ℚ)-1)-q*((y : ℚ)-1))-c*r| ≤ L*(r : ℚ) := by
  have xpos : 0 < (X : ℚ) := by exact_mod_cast hx
  have vpos : 0 ≤ (V : ℚ) := Nat.cast_nonneg _
  obtain ⟨u,v,hu,hv,mass,moment⟩ := solve order lo hi
  obtain ⟨x,px,dx,sx,ex⟩ := approximate (z := 1+u) left (by linarith)
    ((mul_le_mul_of_nonneg_left (by linarith : 1+u ≤ A) xpos.le).trans wide₁)
  obtain ⟨y,py,dy,sy,ey⟩ := approximate (z := 1+v) right (by linarith)
    ((mul_le_mul_of_nonneg_left (by linarith : 1+v ≤ A) xpos.le).trans wide₂)
  let a : ℚ := 1+u-x
  let b : ℚ := 1+v-y
  have pa : 0 ≤ a := sub_nonneg.mpr sx
  have pb : 0 ≤ b := sub_nonneg.mpr sy
  have err : (X : ℚ)*(a+b) ≤ A := by unfold a b; linarith
  have sub : x+y ≤ R+2 := by
    have h : (x : ℚ)+y ≤ (R : ℚ)+2 := by linarith
    exact_mod_cast h
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le sub
  have hrq : (R : ℚ)+2 = (x : ℚ)+y+r := by exact_mod_cast hr
  have re : (r : ℚ) = ρ+a+b := by unfold a b; linarith
  have reX : (X : ℚ)*r = (f-1)*A + (X : ℚ)*(a+b) := by
    rw [re,← target]; ring
  have size : f*(a+b) ≤ (r : ℚ) := by
    have aux := mul_le_mul_of_nonneg_left err (by linarith : 0 ≤ f-1)
    apply le_of_mul_le_mul_left _ xpos
    linarith
  refine ⟨x,y,r,px,dx,py,dy,hr,?_,?_,?_⟩
  · have lower : (Z : ℚ) ≤ 2*r := by
      apply le_of_mul_le_mul_left _ xpos
      have h1 := mul_nonneg (by linarith : 0 ≤ f-2) ha
      have h2 := mul_nonneg xpos.le (add_nonneg pa pb)
      linarith
    exact_mod_cast lower
  · have upper : (r : ℚ) < (Z : ℚ)+1 := by
      apply lt_of_mul_lt_mul_left _ xpos.le
      linarith
    have : r < Z+1 := by exact_mod_cast upper
    omega
  · have iden : (B-p*((x : ℚ)-1)-q*((y : ℚ)-1))-c*r =
        (p-c)*a+(q-c)*b := by
      rw [re]; unfold a b; linarith
    rw [iden]
    have bound : |(p-c)*a+(q-c)*b| ≤ L*(a+b) := by
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg pa, abs_of_nonneg pb, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right lp pa) (mul_le_mul_of_nonneg_right lq pb)
    calc
      _ ≤ f*(L*(a+b)) := mul_le_mul_of_nonneg_left bound (by linarith)
      _ = L*(f*(a+b)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left size ((abs_nonneg _).trans lp)

end SunDescent
end

-- SunDigits
section
namespace SunDigits

abbrev Digit := ℕ × ℕ

def width : List Digit → ℕ
  | [] => 1
  | (b, _) :: ds => b * width ds

def Ready (k G z j : ℕ) : ℕ → List Digit → Prop
  | P, [] => 2 ≤ z ∧ z < k ∧ j + 1 ≤ k ∧
      ∀ a : ℕ, 0 < a → a ≤ z → a * P ∣ G
  | P, (b, i) :: ds => 2 ≤ b ∧ i + 1 ≤ k ∧
      (∀ a : ℕ, 0 < a → a < 2*b → a * P ∣ G) ∧
      Ready k G z j (b*P) ds

def Place (G P b i e v : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ∣ G ∧ y ∣ G ∧
    x + y = (b+1)*P + e ∧ i*x + (i+1)*y = (i*b+(i+1))*P + v

def Reach (G z j : ℕ) : ℕ → List Digit → ℕ → ℕ → Prop
  | P, [], R, V => Place G P z j R V
  | P, (b, i) :: ds, R, V =>
      ∃ a v r w : ℕ, Place G P b i a v ∧ Reach G z j (b*P) ds r w ∧
        R = a + r ∧ V = v + w

private theorem place {G P b e u : ℕ} (i : ℕ) (hP : 0 < P)
    (hu : u < b) (h₁ : (b-u)*P ∣ G) (h₂ : (1+u+e)*P ∣ G) :
    Place G P b i (e*P) (((i+1)*e+u)*P) := by
  refine ⟨(b-u)*P, (1+u+e)*P, Nat.mul_pos (by omega) hP, Nat.mul_pos (by omega) hP,
    h₁, h₂, ?_, ?_⟩
  · conv => rhs; rw [show b = (b-u)+u by omega]
    ring
  · conv => rhs; rw [show b = (b-u)+u by omega]
    ring

private theorem last_lt {G k z j P : ℕ} {ds : List Digit}
    (h : Ready k G z j P ds) : z < k := by
  induction ds generalizing P with
  | nil => exact h.2.1
  | cons d ds ih =>
    obtain ⟨b,i⟩ := d
    exact ih (P := b*P) h.2.2.2

theorem window {k G z j P R : ℕ} {ds : List Digit} (hP : 0 < P)
    (h : Ready k G z j P ds) (hr : R < width ds) :
    ∃ Y : ℕ, Y ≤ k*R ∧ ∀ u : ℕ, u < width ds * z →
      Reach G z j P ds (R*P) ((Y+u)*P) := by
  induction ds generalizing P R with
  | nil =>
    simp only [width, Nat.one_mul] at hr ⊢
    obtain rfl : R = 0 := by omega
    obtain ⟨_, _, _, hdiv⟩ := h
    refine ⟨0, Nat.zero_le _, ?_⟩
    intro u hu
    simpa only [Reach, Nat.mul_zero, Nat.zero_add, Nat.add_zero] using
      place (G := G) (P := P) (e := 0) j hP hu
        (hdiv _ (by omega) (by omega)) (hdiv _ (by omega) (by omega))
  | cons d ds ih =>
    obtain ⟨b,i⟩ := d
    obtain ⟨hb, hi, hdiv, htail⟩ := h
    have bp : 0 < b := by omega
    simp only [width] at hr ⊢
    have hr' : R / b < width ds := (Nat.div_lt_iff_lt_mul bp).2 (by
      rw [Nat.mul_comm]; exact hr)
    obtain ⟨Y, hy, fill⟩ := ih (Nat.mul_pos bp hP) htail hr'
    refine ⟨(i+1)*(R%b)+b*Y, ?_, ?_⟩
    · calc
        _ ≤ k*(R%b)+b*(k*(R/b)) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hi) (Nat.mul_le_mul_left _ hy)
        _ = k * (R%b + b*(R/b)) := by ring
        _ = k * R := by rw [Nat.mod_add_div]
    intro u hu
    have hu' : u / b < width ds * z := (Nat.div_lt_iff_lt_mul bp).2 (by
      rw [Nat.mul_comm _ b, ← Nat.mul_assoc]; exact hu)
    have eur := Nat.mod_lt R bp
    have eu := Nat.mod_lt u bp
    have top := place (G := G) (P := P) (e := R % b) i hP eu
      (hdiv _ (by omega) (by omega)) (hdiv _ (by omega) (by omega))
    refine ⟨_, _, _, _, top, fill _ hu', ?_, ?_⟩
    · calc
        R*P = (R%b + b*(R/b))*P := by rw [Nat.mod_add_div]
        _ = _ := by ring
    · calc
        _ = ((i+1)*(R%b)+b*Y+(u%b+b*(u/b)))*P := by rw [Nat.mod_add_div]
        _ = _ := by ring

theorem interval {k G z j R V : ℕ} {ds : List Digit}
    (h : Ready k G z j 1 ds) (hr : R < width ds)
    (lo : k*R ≤ V) (hi : V < width ds * z) :
    Reach G z j 1 ds R V := by
  obtain ⟨Y, hy, fill⟩ := window (by decide : 0 < 1) h hr
  have good := fill (V-Y) (by omega)
  rw [Nat.mul_one, Nat.mul_one, Nat.add_sub_of_le (hy.trans lo)] at good
  exact good

theorem correction {k G z j R B T : ℕ} {ds : List Digit}
    (h : Ready k G z j 1 ds) (ht : T = width ds * z)
    (stop : 2*k*R + 2 ≤ T) (moment : B ≤ k*R) :
    Reach G z j 1 ds R (T/2+B) := by
  rw [Nat.mul_assoc] at stop
  apply interval h
  · by_contra hn
    have lower := Nat.mul_le_mul (Nat.le_of_not_lt hn) (Nat.le_of_lt (last_lt h))
    rw [Nat.mul_comm R k] at lower
    omega
  · omega
  · omega

end SunDigits
end

-- SunSchedule
section
namespace SunSchedule

open SunNets SunDigits

set_option maxHeartbeats 1200000 in
structure Region where
  cap : ℕ
  center : ℚ
  radius : ℚ

set_option maxHeartbeats 1200000 in
structure Pair where
  p : ℕ
  q : ℕ
  X : ℕ
  V : ℕ
  W₁ : ℕ
  W₂ : ℕ
  D₁ : ℕ
  D₂ : ℕ
  f : ℚ
  ρ : ℚ
  L : ℚ
  dest : Region

set_option maxHeartbeats 1200000 in
def Inside (a : Region) (R : ℕ) (B : ℤ) : Prop :=
  a.cap ≤ 2*R ∧ R ≤ a.cap ∧ |(B : ℚ)-a.center*R| ≤ a.radius*R

set_option maxHeartbeats 1200000 in
structure Legal (a : Region) (m : Pair) : Prop where
  xpos : 0 < m.X
  shrink : 2 ≤ m.f
  reserve : 2 ≤ m.ρ
  goal : (m.X : ℚ)*m.ρ = (m.f-1)*a.cap
  capLow : (m.dest.cap : ℚ)*m.X ≤ m.f*a.cap
  capHigh : m.f*a.cap < ((m.dest.cap : ℚ)+1)*m.X
  order : m.p < m.q
  distLow : |(m.p : ℚ)-m.dest.center| ≤ m.L
  distHigh : |(m.q : ℚ)-m.dest.center| ≤ m.L
  fits : m.L ≤ m.f*m.dest.radius
  gapLow : 0 ≤ a.center-a.radius-m.p
  gapHigh : 0 ≤ (m.q : ℚ)-a.center-a.radius
  shareLow : ((m.q : ℚ)-m.p)*m.V ≤
    (a.center-a.radius-m.p)*(a.cap/2:ℚ)-(m.dest.center-m.p)*m.ρ
  shareHigh : ((m.q : ℚ)-m.p)*m.V ≤
    ((m.q : ℚ)-a.center-a.radius)*(a.cap/2:ℚ)-((m.q : ℚ)-m.dest.center)*m.ρ
  netLow : Cover m.X m.V m.W₁ m.D₁
  netHigh : Cover m.X m.V m.W₂ m.D₂
  wideLow : (m.X : ℚ)*a.cap ≤ m.W₁
  wideHigh : (m.X : ℚ)*a.cap ≤ m.W₂

set_option maxHeartbeats 1200000 in
def remainder (B : ℤ) (m : Pair) (x y : ℕ) :=
  B - (m.p : ℤ)*((x : ℤ)-1) - (m.q : ℤ)*((y : ℤ)-1)

set_option maxHeartbeats 1200000 in
theorem advance {a : Region} {m : Pair} {R : ℕ} {B : ℤ}
    (h : Legal a m) (state : Inside a R B) :
    ∃ x y r : ℕ, 0 < x ∧ x ∣ m.D₁ ∧ 0 < y ∧ y ∣ m.D₂ ∧
       R+2=x+y+r ∧ Inside m.dest r (remainder B m x y) := by
  obtain ⟨hR,hA,moment⟩ := state
  have bound : (a.cap : ℚ) ≤ 2*(R : ℚ) := by exact_mod_cast hR
  have half : (a.cap : ℚ)/2 ≤ (R : ℚ) := by linarith
  obtain ⟨below,above⟩ := abs_le.mp moment
  have lo : ((m.q : ℚ)-m.p)*m.V ≤ (B : ℚ)-(m.p : ℚ)*R-(m.dest.center-m.p)*m.ρ := by
    have g := mul_le_mul_of_nonneg_left half h.gapLow
    linarith only [below,g,h.shareLow]
  have hi : ((m.q : ℚ)-m.p)*m.V ≤ (m.q : ℚ)*R-(B : ℚ)-((m.q : ℚ)-m.dest.center)*m.ρ := by
    have g := mul_le_mul_of_nonneg_left half h.gapHigh
    linarith only [above,g,h.shareHigh]
  obtain ⟨x,y,r,px,dx,py,dy,mass,lower,upper,err⟩ :=
    SunDescent.step (R := R) (Z := m.dest.cap) (A := a.cap) h.xpos (Nat.cast_nonneg _)
      h.shrink (by exact_mod_cast hA) h.reserve h.goal h.capLow h.capHigh
      (by exact_mod_cast h.order) h.distLow h.distHigh lo hi h.netLow h.netHigh
      h.wideLow h.wideHigh
  refine ⟨x,y,r,px,dx,py,dy,mass,lower,upper,?_⟩
  have fp : 0 < m.f := by linarith only [h.shrink]
  apply le_of_mul_le_mul_left _ fp
  unfold remainder
  push_cast
  refine err.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.fits (Nat.cast_nonneg _)

set_option maxHeartbeats 1200000 in
def Valid (k T : ℕ) : Region → List Pair → Prop
  | a, [] => 2*k*a.cap+2 ≤ T ∧ 0 ≤ a.center-a.radius ∧ a.center+a.radius ≤ k
  | a, m::ms => Legal a m ∧ Valid k T m.dest ms

set_option maxHeartbeats 1200000 in
def Realizes (G T z j : ℕ) (ds : List Digit) : List Pair → ℕ → ℤ → Prop
  | [], R, B => ∃ b : ℕ, B = (b : ℤ) ∧ Reach G z j 1 ds R (T/2+b)
  | m::ms, R, B => ∃ x y r : ℕ, 0 < x ∧ x ∣ m.D₁ ∧ 0 < y ∧ y ∣ m.D₂ ∧
      R+2=x+y+r ∧ Realizes G T z j ds ms r (remainder B m x y)

set_option maxHeartbeats 1200000 in
theorem realize {k G z j T R : ℕ} {ds : List Digit} {a : Region} {B : ℤ}
    {ms : List Pair} (digits : Ready k G z j 1 ds) (period : T = width ds * z)
    (plan : Valid k T a ms) (initial : Inside a R B) :
    Realizes G T z j ds ms R B := by
  induction ms generalizing a R B with
  | nil =>
    obtain ⟨small,left,right⟩ := plan
    obtain ⟨_,cap,moment⟩ := initial
    obtain ⟨l,r⟩ := abs_le.mp moment
    have nonneg : (0 : ℚ) ≤ B := by
      linarith only [l,mul_nonneg left (Nat.cast_nonneg R)]
    have high : (B : ℚ) ≤ (k : ℚ)*R := by
      linarith only [r,mul_le_mul_of_nonneg_right right (Nat.cast_nonneg R)]
    have hb : 0 ≤ B := by exact_mod_cast nonneg
    have htop : B ≤ ((k*R : ℕ) : ℤ) := by
      have h' : B ≤ (k : ℤ)*(R : ℤ) := by exact_mod_cast high
      simpa using h'
    have enough : 2*k*R + 2 ≤ T :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left (2*k) cap) 2).trans small
    exact ⟨B.toNat,(Int.toNat_of_nonneg hb).symm,
      SunDigits.correction digits period enough (by omega)⟩
  | cons m ms ih =>
    obtain ⟨h,tail⟩ := plan
    obtain ⟨x,y,r,px,dx,py,dy,mass,next⟩ := advance h initial
    exact ⟨x,y,r,px,dx,py,dy,mass,ih tail next⟩

end SunSchedule
end

-- SunTotals
section
namespace SunTotals

open SunDigits SunSchedule

structure Slot where
  site : ℕ
  modulus : ℕ
  base : ℕ

abbrev Row := ℕ × ℕ

def mass : List Row → ℕ
  | [] => 0
  | (_,x)::xs => x + mass xs

def moment : List Row → ℕ
  | [] => 0
  | (i,x)::xs => i*x + moment xs

def base : List Slot → List Row
  | [] => []
  | s::ss => (s.site,s.base)::base ss

def Accepts : List Slot → List Row → Prop
  | [], [] => True
  | s::ss, (i,x)::xs =>
    i = s.site ∧ 0 < x ∧ x ∣ s.modulus ∧ Accepts ss xs
  | _,_ => False

def digitsAt (G z j : ℕ) : ℕ → List Digit → List Slot
  | P, [] => [⟨j,G,z*P⟩, ⟨j+1,G,P⟩]
  | P, (b,i)::ds => ⟨i,G,b*P⟩ :: ⟨i+1,G,P⟩ :: digitsAt G z j (b*P) ds

def layout (G z j : ℕ) (ds : List Digit) : List Pair → List Slot
  | [] => digitsAt G z j 1 ds
  | m::ms => ⟨m.p,m.D₁,1⟩ :: ⟨m.q,m.D₂,1⟩ :: layout G z j ds ms

theorem reserved {G z j P R V : ℕ} {ds : List Digit}
    (h : Reach G z j P ds R V) :
    let slots := digitsAt G z j P ds
    ∃ xs, Accepts slots xs ∧ mass xs = mass (base slots) + R ∧
      moment xs = moment (base slots) + V := by
  induction ds generalizing P R V with
  | nil =>
    obtain ⟨x,y,px,py,dx,dy,a,b⟩ := h
    refine ⟨[(j,x), (j+1,y)], ⟨rfl,px,dx,rfl,py,dy,trivial⟩, ?_, ?_⟩
    · simp only [digitsAt,base,mass,Nat.add_zero]
      rw [a]
      ring
    · simp only [digitsAt,base,moment,Nat.add_zero]
      rw [b]
      ring
  | cons d ds ih =>
    obtain ⟨b,i⟩ := d
    obtain ⟨a,v,r,w,⟨x,y,px,py,dx,dy,e,f⟩,tail,rfl,rfl⟩ := h
    obtain ⟨xs,fit,me,mo⟩ := ih tail
    refine ⟨(i,x)::(i+1,y)::xs, ⟨rfl,px,dx,rfl,py,dy,fit⟩, ?_, ?_⟩
    · simp only [digitsAt,base,mass]
      rw [← Nat.add_assoc,e,me]
      ring
    · simp only [digitsAt,base,moment]
      rw [← Nat.add_assoc,f,mo]
      ring

theorem assemble {G T z j R : ℕ} {B : ℤ} {ds : List Digit} {ms : List Pair}
    (h : Realizes G T z j ds ms R B) :
    let slots := layout G z j ds ms
    ∃ xs, Accepts slots xs ∧ mass xs = mass (base slots) + R ∧
      (moment xs : ℤ) = (moment (base slots) : ℤ) + ((T/2 : ℕ) : ℤ) + B := by
  induction ms generalizing R B with
  | nil =>
    obtain ⟨b,rfl,g⟩ := h
    obtain ⟨xs,fit,me,mo⟩ := reserved g
    refine ⟨xs,fit,me,?_⟩
    rw [mo,layout]
    simp only [Nat.cast_add]
    ring
  | cons m ms ih =>
    obtain ⟨x,y,r,px,dx,py,dy,eqn,g⟩ := h
    obtain ⟨xs,fit,me,mo⟩ := ih g
    refine ⟨(m.p,x)::(m.q,y)::xs,⟨rfl,px,dx,rfl,py,dy,fit⟩,?_,?_⟩
    · simp only [layout,base,mass]
      omega
    · simp only [layout,base,moment]
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
      rw [mo]
      unfold remainder
      ring

def atStart (s : ℕ) : List Row → ℕ
  | [] => 0
  | (i,x)::xs => (s+i)*x + atStart s xs

theorem split (s : ℕ) (xs : List Row) :
    atStart s xs = mass xs * s + moment xs := by
  induction xs with
  | nil => simp [atStart,mass,moment]
  | cons d xs ih =>
    obtain ⟨i,x⟩ := d
    simp only [atStart,mass,moment,ih]
    ring

theorem totals {k G z j T R : ℕ} {ds : List Digit} {a : Region} {B : ℤ}
    {ms : List Pair} (digits : Ready k G z j 1 ds) (period : T = width ds * z)
    (plan : Valid k T a ms) (initial : Inside a R B) :
    let slots := layout G z j ds ms
    ∃ xs, Accepts slots xs ∧ mass xs = mass (base slots) + R ∧
      (moment xs : ℤ) = (moment (base slots) : ℤ) + ((T/2 : ℕ) : ℤ) + B ∧
      ∀ s : ℕ, (atStart s xs : ℤ) =
        (atStart s (base slots) : ℤ) + R * (s : ℤ) + ((T/2 : ℕ) : ℤ) + B := by
  obtain ⟨xs,fit,me,mo⟩ := assemble (realize digits period plan initial)
  refine ⟨xs,fit,me,mo,?_⟩
  intro s
  rw [split,split,me]
  simp only [Nat.cast_add,Nat.cast_mul]
  rw [mo]
  ring

end SunTotals
end

-- SunLayout
section
namespace SunLayout
open SunTotals SunDigits SunSchedule

private theorem graph {rs : List Row} (nd : (rs.map Prod.fst).Nodup) :
    ∃ f : ℕ → ℕ, ∀ x ∈ rs, f x.1 = x.2 := by
  induction rs with
  | nil => exact ⟨fun _ => 0, by simp⟩
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    obtain ⟨g,hg⟩ := ih nd.2
    refine ⟨fun i => if i = x.1 then x.2 else g i, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · simp
    · have ne : y.1 ≠ x.1 := by
        intro e
        exact nd.1 (List.mem_map.mpr ⟨y,h,e⟩)
      simpa only [if_neg ne] using hg y h

private theorem transport {k : ℕ} {rs : List Row}
    (p : (rs.map Prod.fst).Perm (List.range k)) (f : ℕ → ℕ) :
    (∑ i : Fin k, f i.val) = ((rs.map Prod.fst).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range, ← List.toFinset_range, List.sum_toFinset f List.nodup_range]
  exact (p.map f).sum_eq.symm

private theorem recover {rs : List Row} {f : ℕ → ℕ}
    (hg : ∀ x ∈ rs, f x.1 = x.2) :
    ((rs.map Prod.fst).map f).sum = mass rs ∧
    ((rs.map Prod.fst).map (fun i => f i * i)).sum = moment rs := by
  induction rs with
  | nil => simp [mass,moment]
  | cons x xs ih =>
    obtain ⟨i,y⟩ := x
    obtain ⟨a,b⟩ := ih (fun t ht => hg t (List.mem_cons_of_mem _ ht))
    have eq : f i = y := hg (i,y) (by simp)
    simp only [List.map_cons,List.sum_cons,eq,a,b,mass,moment,Nat.mul_comm y i,and_self]

theorem vector {k : ℕ} {rs : List Row}
    (p : (rs.map Prod.fst).Perm (List.range k)) :
    ∃ a : Fin k → ℕ, (∀ i, (i.val, a i) ∈ rs) ∧
      (∀ i x, (Fin.val i, x) ∈ rs → a i = x) ∧
      (∑ i, a i) = mass rs ∧ (∑ i, a i * i.val) = moment rs := by
  obtain ⟨f,hf⟩ := graph (p.nodup_iff.mpr List.nodup_range)
  obtain ⟨m,b⟩ := recover hf
  refine ⟨fun i => f i.val,?_,fun i x hx => hf (i.val,x) hx,
    (transport p f).trans m,(transport p (fun i => f i*i)).trans b⟩
  intro i
  have mem := p.mem_iff.mpr (List.mem_range.mpr i.isLt)
  obtain ⟨⟨u,x⟩,h,e⟩ := List.mem_map.mp mem
  change u = i.val at e
  subst u
  have q : f i.val = x := hf (i.val,x) h
  simpa only [q] using h

private theorem validSites {ss : List Slot} {rs : List Row} (h : Accepts ss rs) :
    rs.map Prod.fst = ss.map Slot.site ∧
    ∀ row ∈ rs, ∃ s ∈ ss, row.1 = s.site ∧ 0 < row.2 ∧ row.2 ∣ s.modulus := by
  induction ss generalizing rs with
  | nil =>
    cases rs with
    | nil => simp
    | cons => contradiction
  | cons s ss ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨i,x⟩ := r
      obtain ⟨e,px,dx,h'⟩ := h
      obtain ⟨left,right⟩ := ih h'
      refine ⟨by simp only [List.map_cons,e,left],?_⟩
      intro row hr
      rcases List.mem_cons.mp hr with rfl | hm
      · exact ⟨s,List.mem_cons_self,e,px,dx⟩
      · obtain ⟨t,ht,g⟩ := right row hm
        exact ⟨t,List.mem_cons_of_mem _ ht,g⟩

private theorem add (xs ys : List Row) :
    mass (xs++ys) = mass xs + mass ys ∧
    moment (xs++ys) = moment xs + moment ys := by
  induction xs with
  | nil => simp [mass,moment]
  | cons x xs ih =>
    obtain ⟨i,t⟩ := x
    simp [mass,moment,ih.1,ih.2,Nat.add_assoc]

theorem fill {k G z j T R : ℕ} {ds : List Digit} {a : Region} {B : ℤ}
    {ms : List Pair} (fixed : List Row)
    (digits : Ready k G z j 1 ds) (period : T = width ds * z)
    (plan : Valid k T a ms) (initial : Inside a R B)
    (perm : (fixed.map Prod.fst ++ (layout G z j ds ms).map Slot.site).Perm
      (List.range k)) :
    let ss := layout G z j ds ms
    ∃ c : Fin k → ℕ,
      (∀ i x, (Fin.val i,x) ∈ fixed → c i = x) ∧
      (∀ i, (i.val,c i) ∈ fixed ∨
        ∃ s ∈ ss, i.val = s.site ∧ 0 < c i ∧ c i ∣ s.modulus) ∧
      (∑ i, c i) = mass fixed + mass (base ss) + R ∧
      ((∑ i, c i * i.val : ℕ) : ℤ) =
        (moment fixed : ℤ) + (moment (base ss) : ℤ) + ((T/2 : ℕ) : ℤ) + B := by
  obtain ⟨xs,fit,me,mo,_⟩ := totals digits period plan initial
  obtain ⟨sites,spec⟩ := validSites fit
  have p : ((fixed ++ xs).map Prod.fst).Perm (List.range k) := by
    rw [List.map_append,sites]
    exact perm
  obtain ⟨c,m,e,a₀,b₀⟩ := vector p
  refine ⟨c,fun i x hx => e i x (List.mem_append_left _ hx),?_,?_,?_⟩
  · intro i
    exact (List.mem_append.mp (m i)).imp_right (spec _)
  · rw [a₀,(add fixed xs).1,me,Nat.add_assoc]
  · rw [b₀,(add fixed xs).2,Nat.cast_add,mo]
    ring

end SunLayout
end

-- SunBlock
section
namespace SunBlock
open Finset SunDigits SunSchedule SunTotals SunLayout

def available {k : ℕ} (r : ℕ) (i : Fin k) : ℕ :=
  Nat.gcd (k-1).factorial (∏ t ∈ univ.erase i, (r+t.val))

def cap {k : ℕ} (i : Fin k) : ℕ :=
  i.val.factorial * (k-1-i.val).factorial

def Protected (k r : ℕ) (fixed : List Row) : Prop :=
  ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
    (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      ∃ x : ℕ, (j.val,x) ∈ fixed ∧ p ^ (cap j).factorization p ∣ x

def Block (k n G₀ : ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∃ c : Fin k → ℕ,
    (∀ i, 0 < c i ∧ (c i ∣ cap i ∨
      (c i ∣ Nat.lcm G₀ (cap i) ∧
        ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
          (r+i.val).factorization p ≤ (r+j.val).factorization p) ∨
      (50 ≤ k ∧ c i ∣ available r i))) ∧
    (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (cap j).factorization p ∣ c j) ∧
    (∑ i, c i) ≤ (k-1).factorial ∧
    (∑ i, c i) * r + (∑ i, c i * i.val) = n

theorem build {k n r G z j T R : ℕ} {ds : List Digit} {a : Region} {B : ℤ}
    {ms : List Pair} (fixed : List Row) (hk : 50 ≤ k) (hr : 0 < r)
    (digits : Ready k G z j 1 ds) (period : T = width ds * z)
    (plan : Valid k T a ms) (initial : Inside a R B)
    (perm : (fixed.map Prod.fst ++ (layout G z j ds ms).map Slot.site).Perm
      (List.range k))
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed →
      0 < x ∧ (x ∣ cap i ∨ x ∣ available r i))
    (flex : ∀ s ∈ layout G z j ds ms, ∀ i : Fin k, i.val = s.site →
      s.modulus ∣ available r i)
    (guarded : Protected k r fixed)
    (small : mass fixed + mass (base (layout G z j ds ms)) + R ≤ (k-1).factorial)
    (target : (n : ℤ) = ↑((mass fixed + mass (base (layout G z j ds ms)) + R) * r) +
      (moment fixed : ℤ) + (moment (base (layout G z j ds ms)) : ℤ) +
      ((T/2 : ℕ) : ℤ) + B) : ∀ G₀, Block k n G₀ := by
  obtain ⟨c,pin,member,me,mo⟩ := fill fixed digits period plan initial perm
  intro G₀
  refine ⟨r,hr,c,?_,?_,me.trans_le small,?_⟩
  · intro i
    rcases member i with h | ⟨s,hs,e,pos,dvd⟩
    · obtain ⟨pos,allowed⟩ := already i (c i) h
      exact ⟨pos,allowed.imp_right (fun d => Or.inr ⟨hk,d⟩)⟩
    · exact ⟨pos,Or.inr (Or.inr ⟨hk,dvd_trans dvd (flex s hs i e)⟩)⟩
  · intro p hp pk
    obtain ⟨i,hmax,x,hx,dvd⟩ := guarded p hp pk
    refine ⟨i,hmax,?_⟩
    rw [pin i x hx]
    exact dvd
  · apply (Nat.cast_injective (R := ℤ))
    rw [Nat.cast_add,mo,me,target]
    ring

def HypothesisFour : Prop := ∀ k : ℕ, 23 ≤ k →
    let M := (k-1).factorial
    let L := (Icc 1 M).lcm id
    let A := fun i : Fin k => i.val.factorial * (k-1-i.val).factorial
    let G := Nat.gcd M (k.factorial / (Icc 1 (k/2)).lcm id)
    ∀ n : ℕ, k.factorial ≤ n →
    n < k.factorial + L * (L * (Icc 1 (k-1)).lcm id) →
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
      (∀ i, 0 < a i ∧ (a i ∣ A i ∨
        (a i ∣ Nat.lcm G (A i) ∧
          ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
            (r+i.val).factorization p ≤ (r+j.val).factorization p) ∨
        (50 ≤ k ∧ a i ∣ Nat.gcd M (∏ j ∈ univ.erase i, (r+j.val))))) ∧
      (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
        (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (A j).factorization p ∣ a j) ∧
      (∑ i, a i) ≤ M ∧
      (∑ i, a i) * r + (∑ i, a i * i.val) = n

def ByBlocks : Prop := ∀ k : ℕ, 23 ≤ k →
    let M := (k-1).factorial
    let L := (Icc 1 M).lcm id
    let G := Nat.gcd M (k.factorial / (Icc 1 (k/2)).lcm id)
    ∀ n : ℕ, k.factorial ≤ n →
    n < k.factorial + L * (L * (Icc 1 (k-1)).lcm id) →
    Block k n G

theorem same : HypothesisFour = ByBlocks := rfl

end SunBlock
end

-- SunBase
section
open Finset
namespace SunExact
def G (k : ℕ) : ℕ :=
  Nat.gcd (k-1).factorial (k.factorial / (Icc 1 (k/2)).lcm id)

def BlockAt (k : ℕ) : Prop := ∀ n : ℕ, k.factorial ≤ n →
    SunBlock.Block k n (G k)

end SunExact
end

-- SunDefects
section
open Finset
namespace SunDefects

theorem truncated {α : Type*} (s : Finset α) (f : α → ℕ) (b : ℕ) :
    (∑ i ∈ s, (f i-b)) ≤ (∑ i ∈ s, f i)-b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    omega

theorem generic {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ} (x : α → ℕ)
    (hm : M ≠ 0) (hx : ∀ i, x i ≠ 0) (hd : M ∣ ∏ i, x i) :
    (∏ i, M / Nat.gcd M (∏ j ∈ univ.erase i, x j)) ∣ M := by
  let W := ∏ i, x i
  let w := fun i => ∏ j ∈ univ.erase i, x j
  let g := fun i => Nat.gcd M (w i)
  let d := fun i => M / g i
  have hw (i) : w i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hx j)
  have hp : W ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hx j)
  have hg (i) : g i ≠ 0 := Nat.gcd_ne_zero_left hm
  have eq (i) : d i * g i = M := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hn (i) : d i ≠ 0 := by
    intro h
    exact hm ((eq i).symm.trans (by rw [h,zero_mul]))
  change (∏ i, d i) ∣ M
  apply (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)) hm).mp
  intro p
  have low : M.factorization p ≤ W.factorization p :=
    (Nat.factorization_le_iff_dvd hm hp).mpr hd p
  let excess := W.factorization p-M.factorization p
  have each (i) : (d i).factorization p = (x i).factorization p - excess := by
    have e : x i * w i = W := Finset.mul_prod_erase _ x (mem_univ i)
    have e1 := congrArg (fun a : ℕ => a.factorization p) e
    have e2 := congrArg (fun a : ℕ => a.factorization p) (eq i)
    rw [Nat.factorization_mul (hx _) (hw _),Finsupp.add_apply] at e1
    rw [Nat.factorization_mul (hn _) (hg _),Finsupp.add_apply] at e2
    have e3 : (g i).factorization p = min (M.factorization p) ((w i).factorization p) := by
      dsimp only [g]
      rw [Nat.factorization_gcd hm (hw i), Finsupp.inf_apply]
    dsimp only [excess]
    omega
  rw [Nat.factorization_prod_apply (fun i _ => hn i)]
  simp_rw [each]
  refine (truncated univ (fun i => (x i).factorization p) excess).trans ?_
  rw [← Nat.factorization_prod_apply (fun i _ => hx i)]
  change W.factorization p - (W.factorization p - M.factorization p) ≤ M.factorization p
  omega

def loss {k : ℕ} (r : ℕ) (i : Fin k) : ℕ :=
  (k-1).factorial / SunBlock.available r i

theorem product {k r : ℕ} (hr : 0 < r) :
    (∏ i : Fin k, loss r i) ∣ (k-1).factorial := by
  apply generic (fun i : Fin k => r+i.val) (Nat.factorial_ne_zero _)
    (fun i => (Nat.add_pos_left hr _).ne')
  rw [Fin.prod_univ_eq_prod_range (fun i => r + i), ← Nat.ascFactorial_eq_prod_range]
  exact dvd_trans (Nat.factorial_dvd_factorial (Nat.sub_le k 1))
    (r.factorial_dvd_ascFactorial k)

theorem cap_dvd {k r : ℕ} (i : Fin k) : SunBlock.cap i ∣ SunBlock.available r i := by
  refine Nat.dvd_gcd ?_ (OMA.R_mo_507228_c2_R2.slotCap_dvd_W i)
  have e : Nat.choose (k-1) i.val * i.val.factorial * (k-1-i.val).factorial = (k-1).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  rw [mul_assoc] at e
  exact ⟨Nat.choose (k-1) i.val,by rw [mul_comm]; exact e.symm⟩

end SunDefects
end

-- PrimeBound
section
namespace SunPrimeBound
open Nat Finset

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
def over (n : ℕ) : ℕ :=
  if n ≤ 60 ∨ n.gcd (Nat.factorial 60) = 1 then 1 else 0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
private theorem bound_next (n : ℕ) :
    (n+1).primeCounting ≤ n.primeCounting + over (n+1) := by
  simp only [← primesLE_card_eq_primeCounting, primesLE_succ]
  split
  next hp =>
    rw [Finset.card_insert_of_notMem (Nat.notMem_primesLE n)]
    have h : n+1 ≤ 60 ∨ (n+1).gcd (Nat.factorial 60) = 1 := by
      by_cases hn : n+1 ≤ 60
      · exact Or.inl hn
      · exact Or.inr (hp.coprime_factorial_of_lt (by omega)).gcd_eq_one
    simp only [over, if_pos h, le_refl]
  next => exact Nat.le_add_right _ _

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, b, c => decide (b ≤ c)
  | r+1, a, b, c =>
    let b' := b + over (a+1)
    decide (a+1 < 4096 ∨ 25*b' ≤ 4*(a+1)) && scan r (a+1) b' c

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem scan_ok {r a b c : ℕ} (test : scan r a b c = true)
    (hb : a.primeCounting ≤ b) :
    (a+r).primeCounting ≤ c ∧
      ∀ n, a < n → n ≤ a+r → 4096 ≤ n → 25*n.primeCounting ≤ 4*n := by
  induction r generalizing a b with
  | zero =>
    simp only [scan, decide_eq_true_eq] at test
    exact ⟨hb.trans test,by intros; omega⟩
  | succ r ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at test
    have step := (bound_next a).trans (Nat.add_le_add_right hb (over (a+1)))
    obtain ⟨endpt,rest⟩ := ih test.2 step
    rw [show a+r.succ = a+1+r by omega]
    refine ⟨endpt,?_⟩
    intro n hlo hhi hn
    by_cases he : n = a+1
    · subst n
      omega
    · exact rest n (by omega) hhi hn

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
def boxes : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | c :: cs, a, b => scan 256 a b c && boxes cs (a+256) c

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem boxes_ok {cs : List ℕ} {a b : ℕ} (h : boxes cs a b = true)
    (hb : a.primeCounting ≤ b) :
    ∀ n, a < n → n ≤ a+256*cs.length → 4096 ≤ n → 25*n.primeCounting ≤ 4*n := by
  induction cs generalizing a b with
  | nil => simp only [List.length_nil]; intros; omega
  | cons c cs ih =>
    simp only [boxes, Bool.and_eq_true] at h
    obtain ⟨endpt,before⟩ := scan_ok h.1 hb
    intro n hlo hhi hn
    rw [List.length_cons] at hhi
    by_cases le : n ≤ a+256
    · exact before n hlo le hn
    · exact ih h.2 endpt n (by omega) (by omega) hn

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
def cs : List ℕ := [97, 140, 178, 215, 250, 285, 321, 352, 385, 418, 452, 482, 511, 545, 576, 609, 640, 671, 701, 738, 764, 798, 835, 865, 902, 930, 967, 996, 1027, 1063, 1096, 1128, 1160, 1193, 1225, 1261, 1297, 1328, 1362, 1395, 1427, 1461, 1495, 1528, 1560, 1589, 1626, 1661, 1696, 1729, 1764, 1797, 1828, 1860, 1896, 1927, 1962, 1996, 2030, 2068, 2100, 2135, 2171, 2203]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem range_check : boxes cs 0 0 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem base {n : ℕ} (lo : 4096 ≤ n) (hi : n ≤ 16384) :
    25*n.primeCounting ≤ 4*n := by
  have h : cs.length = 64 := by decide
  exact boxes_ok range_check (by simp) n (by omega) (by rw [h]; omega) lo

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem upper_half {n : ℕ} (h : 16384 ≤ n) :
    13*(n.primeCounting - ((n+1)/2).primeCounting) ≤ n := by
  let m := (n+1)/2
  let s := primesLE n \ primesLE m
  have hm : m ≤ n := by unfold m; omega
  have lower : (2^13)^s.card ≤ ∏ p ∈ s, p := by
    calc
      _ = ∏ _p ∈ s, (2^13 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ s, p := by
        refine Finset.prod_le_prod (by intros; omega) ?_
        intro p hp
        simp only [s, Finset.mem_sdiff, Nat.mem_primesLE, m] at hp
        by_contra small
        exact hp.2 ⟨by omega,hp.1.2⟩
  have dvd : (∏ p ∈ s, p) ∣ Nat.choose n m := by
    refine Finset.prod_primes_dvd _ (fun _ hp =>
      (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1).prime) ?_
    intro p hp
    simp only [s, Finset.mem_sdiff, Nat.mem_primesLE] at hp
    have pgt : m < p := by
      by_contra hn
      exact hp.2 ⟨by omega,hp.1.2⟩
    exact hp.1.2.dvd_choose pgt (by unfold m at *; omega) hp.1.1
  have pow := lower.trans ((Nat.le_of_dvd (Nat.choose_pos hm) dvd).trans
    (Nat.choose_le_two_pow n m))
  have card : s.card = n.primeCounting - m.primeCounting := by
    rw [show s = primesLE n \ primesLE m from rfl, Finset.card_sdiff_of_subset
      (Nat.primesLE_mono hm), primesLE_card_eq_primeCounting, primesLE_card_eq_primeCounting]
  rw [← pow_mul, card] at pow
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp pow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem prime_limit (n : ℕ) (h : 4096 ≤ n) : 25*n.primeCounting ≤ 4*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 16384
    · exact base h small
    have a := upper_half (n := n) (by omega)
    have b := ih ((n+1)/2) (by omega) (by omega)
    omega

end SunPrimeBound
end

-- SunOwners
section
open Finset
namespace SunStart

def owners {k : ℕ} (J : ℕ → Fin k) : Finset (Fin k) := k.primesBelow.image J

def payment {k : ℕ} (J : ℕ → Fin k) (i : Fin k) : ℕ :=
  ∏ p ∈ k.primesBelow with J p = i, p ^ (SunBlock.cap i).factorization p

theorem cap_pos {k : ℕ} (i : Fin k) : 0 < SunBlock.cap i :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

theorem partial_prod (s : Finset ℕ) {m : ℕ} (h : 0 < m) :
    (∏ p ∈ s, p^m.factorization p) ∣ m := by
  let t := s ∪ m.primeFactors
  have sub : m.primeFactors ⊆ t := subset_union_right
  have hprod : ∏ p ∈ t, p ^ m.factorization p = m := by
    calc
      _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
        apply (Finset.prod_subset sub _).symm
        intro p _ hout
        have hz : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hout
        simp [hz]
      _ = m := (Nat.prod_primeFactors_pow_factorization h.ne').symm
  exact (Finset.prod_dvd_prod_of_subset s t (fun p => p ^ m.factorization p)
    subset_union_left).trans hprod.dvd

theorem pay_cap {k : ℕ} (J : ℕ → Fin k) (i : Fin k) :
    payment J i ∣ SunBlock.cap i := partial_prod _ (cap_pos i)

theorem pay_pos {k : ℕ} (J : ℕ → Fin k) (i : Fin k) : 0 < payment J i := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1).pos _

theorem pay_max {k : ℕ} (J : ℕ → Fin k) {p : ℕ} (hp : p.Prime) (h : p < k) :
    p ^ (SunBlock.cap (J p)).factorization p ∣ payment J (J p) :=
  Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨h,hp⟩, rfl⟩)

theorem cap_budget {k : ℕ} (i : Fin k) : SunBlock.cap i ∣ (k-1).factorial :=
  (SunDefects.cap_dvd (r := 1) i).trans (Nat.gcd_dvd_left _ _)

theorem pay_product {k : ℕ} (J : ℕ → Fin k) :
    (∏ i ∈ owners J, payment J i) ∣ (k-1).factorial := by
  let f := fun p : ℕ => p ^ (SunBlock.cap (J p)).factorization p
  have e : (∏ i ∈ owners J, payment J i) = ∏ p ∈ k.primesBelow, f p := by
    rw [← Finset.prod_fiberwise_of_maps_to
      (show ∀ p ∈ k.primesBelow, J p ∈ owners J from fun p hp => mem_image_of_mem J hp) f]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro p hp
    dsimp only [f]
    rw [(mem_filter.mp hp).2]
  rw [e]
  apply dvd_trans _ (partial_prod k.primesBelow (Nat.factorial_pos (k-1)))
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  exact pow_dvd_pow p
    ((Nat.factorization_le_iff_dvd (cap_pos (J p)).ne' (Nat.factorial_ne_zero _)).mpr
      (cap_budget (J p)) p)

theorem pay_odd {k : ℕ} (J : ℕ → Fin k) {i : Fin k} (ne : J 2 ≠ i) :
    ¬2 ∣ payment J i := by
  intro hd
  obtain ⟨p,hp,d⟩ := Nat.prime_two.prime.exists_mem_finset_dvd hd
  obtain ⟨prime,pay⟩ := mem_filter.mp hp
  have e : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow d
  have t := (Nat.dvd_prime (Nat.prime_of_mem_primesBelow prime)).mp e
  rcases t with h|h
  · omega
  · exact ne (by rw [h]; exact pay)

theorem pay_small {k : ℕ} (J : ℕ → Fin k) {i : Fin k} (ne : J 2 ≠ i) :
    payment J i ≤ (k-1).factorial / 2^((k-1).factorial.factorization 2) := by
  apply (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < (2:ℕ)) _)).mpr
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  exact (Nat.prime_two.coprime_pow_of_not_dvd (pay_odd J ne)).mul_dvd_of_dvd_of_dvd
    ((pay_cap J i).trans (cap_budget i)) (Nat.ordProj_dvd _ _)

theorem owner_count {k : ℕ} (J : ℕ → Fin k) : (owners J).card ≤ k.primeCounting := by
  refine Finset.card_image_le.trans ?_
  rw [Nat.primesBelow_card_eq_primeCounting',← Nat.primeCounting_sub_one]
  exact Nat.monotone_primeCounting (Nat.sub_le _ _)

end SunStart
end

-- SunStartAPI
section
namespace SunStart

def Selection (k n : ℕ) : Prop :=
  ∀ ell : ℕ, 2^ell ≤ k → k < 2^(ell+1) → ∀ s : ℕ, 0 < s →
    (31 : ℕ).factorial ∣ s → s ≤ (k-1).factorial →
    ∃ r q : ℕ, ∃ fixed : List SunTotals.Row,
      0 < r ∧ 1 ≤ q ∧ q ≤ 31 ∧
      (let S := s/q
       (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S) ∧
      (fixed.map Prod.fst).Nodup ∧ (∀ x ∈ fixed, x.1 < k) ∧ 25*fixed.length ≤ 4*k ∧
      (∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ SunBlock.cap i) ∧
      SunBlock.Protected k r fixed ∧
      (let h := k/2-1-2^(ell+1)/32
       let M := (k-1).factorial
       SunTotals.mass fixed ≤ max (h.factorial*(k-1-h).factorial)
         (M / 2^(M.factorization 2)) + k*Nat.sqrt M)

end SunStart
end

-- SunCircle
section
namespace SunStart
open Finset

theorem circle (n L : ℕ) (hl : 0 < L) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 31 ∧ ∃ b : ℕ,
      q*n ≤ b*(32*L)+L ∧ b*(32*L) ≤ q*n+L := by
  let D := 32*L
  let v := fun i : ℕ => i*n % D
  let a := fun i : ℕ => i*n / D
  have decomp (i) : v i + a i * D = i*n := by
    rw [Nat.mul_comm (a i) D]
    exact Nat.mod_add_div _ _
  have inside (i j : ℕ) (e : v i / L = v j / L) : v i ≤ v j + L := by
    have a1 := Nat.mod_add_div (v i) L
    have a2 := Nat.mod_add_div (v j) L
    have a3 := Nat.mod_lt (v i) hl
    rw [e] at a1
    omega
  by_contra! no
  let bin := fun i : ℕ => v i / L
  have map : Set.MapsTo bin (↑(Icc (1:ℕ) 31)) (↑(Icc (1:ℕ) 30)) := by
    intro i h
    obtain ⟨ih,iu⟩ := Finset.mem_Icc.mp h
    have l : L < v i := by
      by_contra! e
      have j := no i ih iu (a i)
      have := decomp i
      change (i*n ≤ a i*D+L → i*n+L < a i*D) at j
      omega
    have u : v i < 31 * L := by
      by_contra! e
      have j := no i ih iu (a i + 1)
      have := decomp i
      have sub : v i < D := Nat.mod_lt _ (by dsimp [D]; omega)
      change (i*n ≤ (a i+1)*D+L → i*n+L < (a i+1)*D) at j
      rw [Nat.add_mul, Nat.one_mul] at j
      have hd : D = 32*L := rfl
      omega
    apply Finset.mem_Icc.mpr
    constructor
    · exact (Nat.le_div_iff_mul_le hl).mpr (by omega)
    · have h' := (Nat.div_lt_iff_lt_mul hl).mpr u
      exact Nat.le_of_lt_succ h'
  have clash (i j : ℕ) (hij : j < i) (hu : i ≤ 31) (e : bin i = bin j) : False := by
    have left := inside i j e
    have right := inside j i e.symm
    have e1 := decomp i
    have e2 := decomp j
    have le : a j ≤ a i := Nat.div_le_div_right (Nat.mul_le_mul_right n hij.le)
    have t := no (i-j) (by omega) (by omega) (a i - a j)
    change ((i-j)*n ≤ (a i-a j)*D+L → (i-j)*n+L < (a i-a j)*D) at t
    rw [Nat.sub_mul,Nat.sub_mul] at t
    omega
  obtain ⟨i,hi,j,hj,ne,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (show (Icc (1:ℕ) 30).card < (Icc (1:ℕ) 31).card by decide) map
  rcases lt_or_gt_of_ne ne with h|h
  · exact clash j i h (Finset.mem_Icc.mp hj).2 e.symm
  · exact clash i j h (Finset.mem_Icc.mp hi).2 e

end SunStart
end

-- SunPosition
section
namespace SunStart

theorem scale {B s : ℕ} (n : ℕ) (hb : 32 ∣ B) (pb : 0 < B)
    (ps : 0 < s) (div : (31 : ℕ).factorial ∣ s) :
    ∃ q b : ℕ, 1 ≤ q ∧ q ≤ 31 ∧ 0 < s/q ∧ s/q ≤ s ∧
      n ≤ b*B*(s/q)+(B/32)*(s/q) ∧ b*B*(s/q) ≤ n+(B/32)*(s/q) := by
  have fac := Nat.mul_div_cancel' hb
  have pos : 0 < B/32 := by omega
  obtain ⟨q,hl,hu,b,left,right⟩ := circle n ((B/32)*s) (Nat.mul_pos pos ps)
  have qd : q ∣ s := (Nat.dvd_factorial hl hu).trans div
  have qs := Nat.mul_div_cancel' qd
  have h : 0 < s/q := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at qs
    omega
  rw [← Nat.mul_assoc 32, fac] at left right
  refine ⟨q,b,hl,hu,h,Nat.div_le_self _ _,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hl
    calc
      q*n ≤ b*(B*s)+(B/32)*s := left
      _ = b*(B*(q*(s/q)))+(B/32)*(q*(s/q)) := by rw [qs]
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ hl
    calc
      q * (b*B*(s/q)) = b*(B*(q*(s/q))) := by ring
      _ = b*(B*s) := by rw [qs]
      _ ≤ q*n+(B/32)*s := right
      _ = q*n+(B/32)*(q*(s/q)) := by rw [qs]
      _ = _ := by ring

theorem round_start {n k S : ℕ} (hs : 0 < S) (hk : 3 ≤ k) (target : k*S ≤ n) :
    ∃ r : ℕ, 0 < r ∧ (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S := by
  let x := 2*n+S-k*S
  let r := x/(2*S)
  have e := Nat.mod_add_div x (2*S)
  have v := Nat.mod_lt x (show 0 < 2*S by omega)
  have u : 3*S ≤ k*S := Nat.mul_le_mul_right _ hk
  have b : 0 < r := (Nat.le_div_iff_mul_le (show 0 < 2*S by omega)).mpr
    (by dsimp [x]; omega)
  have h : x = 2*n+S-k*S := rfl
  change x % (2*S) + 2*S*r = x at e
  rw [show 2*S*r=2*r*S by ring] at e
  refine ⟨r,b,?_,?_⟩
  · rw [Nat.sub_mul,Nat.add_mul,Nat.one_mul]
    omega
  · rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega

def Central {k : ℕ} (r B : ℕ) (h : ℕ) (j : Fin k) : Prop :=
  h ≤ j.val ∧ h ≤ k-1-j.val ∧ B ∣ r+j.val

theorem central {n k S B r b : ℕ} (hs : 0 < S) (hk : 50 ≤ k) (hb : B ≤ 2*k)
    (lo : (2*r+k-1)*S ≤ 2*n) (hi : 2*n ≤ (2*r+k+1)*S)
    (left : n ≤ b*B*S+(B/32)*S) (right : b*B*S ≤ n+(B/32)*S) :
    ∃ j : Fin k, Central r B (k/2-1-B/32) j := by
  have a : 2*r+k-1 ≤ 2*(b*B)+2*(B/32) := by
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 2]
    omega
  have c : 2*(b*B) ≤ 2*r+k+1+2*(B/32) := by
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 2]
    omega
  refine ⟨⟨b*B-r,by omega⟩,?_,?_,?_⟩
  · dsimp; omega
  · dsimp; omega
  · dsimp
    rw [Nat.add_sub_of_le (show r ≤ b*B by omega)]
    exact dvd_mul_left _ _

theorem position {k n s ell : ℕ} (hk : 50 ≤ k) (hn : k.factorial ≤ n)
    (low : 2^ell ≤ k) (high : k < 2^(ell+1)) (ps : 0 < s)
    (div : (31 : ℕ).factorial ∣ s) (lim : s ≤ (k-1).factorial) :
    ∃ r q : ℕ, 0 < r ∧ 1 ≤ q ∧ q ≤ 31 ∧
      (let S := s/q
       (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S) ∧
      ∃ j : Fin k, Central r (2^(ell+1)) (k/2-1-2^(ell+1)/32) j := by
  have he : 5 ≤ ell+1 := by
    by_contra! f
    have h : 2^(ell+1) ≤ (2:ℕ)^5 := Nat.pow_le_pow_right (by decide) f.le
    omega
  have hb : 32 ∣ (2:ℕ)^(ell+1) := pow_dvd_pow 2 he
  obtain ⟨q,b,ql,qu,h,p,left,right⟩ := scale n hb (pow_pos (by decide) _) ps div
  have hl : k*(s/q) ≤ n := by
    apply (Nat.mul_le_mul_left k (p.trans lim)).trans
    rwa [Nat.mul_factorial_pred (by omega)]
  obtain ⟨r,pr,back,ahead⟩ := round_start h (by omega) hl
  have hu : 2^(ell+1) ≤ 2*k := by rw [pow_succ]; omega
  exact ⟨r,q,pr,ql,qu,⟨back,ahead⟩,central h hk hu back ahead left right⟩

theorem top_two {k ell r h : ℕ} {j : Fin k}
    (hr : 0 < r) (hu : k < 2^(ell+1)) (c : Central r (2^(ell+1)) h j)
    (i : Fin k) (le : (r+j.val).factorization 2 ≤ (r+i.val).factorization 2) : i = j := by
  have d : 2^(ell+1) ∣ r+i.val :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr
    (((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp c.2.2).trans le)
  ext
  by_contra ne
  rcases lt_or_gt_of_ne ne with e|e
  · have := Nat.le_of_dvd (show 0 < r+j.val-(r+i.val) by omega) (Nat.dvd_sub c.2.2 d)
    omega
  · have := Nat.le_of_dvd (show 0 < r+i.val-(r+j.val) by omega) (Nat.dvd_sub d c.2.2)
    omega

end SunStart
end

-- SunCost
section
namespace SunStart
open Finset

theorem sum_budget {α : Type*} {M C : ℕ} (s : Finset α) (f : α → ℕ)
    (hm : 0 < M) (all : (∏ i ∈ s, f i) ∣ M)
    (bound : ∀ i ∈ s, f i ≤ C) :
    ∑ i ∈ s, f i ≤ C + s.card * Nat.sqrt M := by
  classical
  rcases s.eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨j,hj,h⟩ := Finset.exists_max_image s f ne
  have each (i) (hi : i ∈ s.erase j) : f i ≤ Nat.sqrt M := by
    obtain ⟨e,mem⟩ := Finset.mem_erase.mp hi
    apply Nat.le_sqrt.mpr
    refine (Nat.mul_le_mul_left (f i) (h i mem)).trans (Nat.le_of_dvd hm ?_)
    have sub : ({i,j} : Finset α) ⊆ s := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact mem
      · exact hj
    have d := (Finset.prod_dvd_prod_of_subset _ _ f sub).trans all
    simpa [Finset.prod_insert,e] using d
  rw [← Finset.add_sum_erase _ f hj]
  apply Nat.add_le_add (bound j hj)
  calc
    _ ≤ ∑ _i ∈ s.erase j, Nat.sqrt M := Finset.sum_le_sum each
    _ = (s.erase j).card * Nat.sqrt M := by simp
    _ ≤ s.card * Nat.sqrt M := Nat.mul_le_mul_right _ (Finset.card_le_card (erase_subset _ _))

theorem opposite_bound {h n i : ℕ} (lo : h ≤ i) (hi : h+i ≤ n) :
    i.factorial*(n-i).factorial ≤ h.factorial*(n-h).factorial := by
  have step (j : ℕ) (hj : j ≤ n/2) (le : h ≤ j) : n.choose h ≤ n.choose j := by
    induction j, le using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have c : n.choose h ≤ n.choose i := by
    rcases le_or_gt i (n/2) with l|l
    · exact step i l lo
    · rw [← Nat.choose_symm (show i ≤ n by omega)]
      exact step _ (by omega) (by omega)
  have e1 := Nat.choose_mul_factorial_mul_factorial (show h ≤ n by omega)
  have e2 := Nat.choose_mul_factorial_mul_factorial (show i ≤ n by omega)
  rw [Nat.mul_assoc] at e1 e2
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (show h ≤ n by omega))
  exact (Nat.mul_le_mul_right _ c).trans (e2.trans e1.symm).le

noncomputable def rows {k : ℕ} (J : ℕ → Fin k) : List SunTotals.Row :=
  (owners J).toList.map (fun i => (i.val,payment J i))

theorem rows_mass {k : ℕ} (J : ℕ → Fin k) :
    SunTotals.mass (rows J) = ∑ i ∈ owners J, payment J i := by
  have e (is : List (Fin k)) :
      SunTotals.mass (is.map (fun i => (i.val,payment J i))) = (is.map (payment J)).sum := by
    induction is with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons,SunTotals.mass,List.sum_cons,ih]
  exact (e _).trans (Finset.sum_map_toList _ _)

theorem cost {k h : ℕ} (J : ℕ → Fin k) (lo : h ≤ (J 2).val)
    (hi : h ≤ k-1-(J 2).val) :
    let M := (k-1).factorial
    SunTotals.mass (rows J) ≤ max (h.factorial*(k-1-h).factorial)
      (M/2^(M.factorization 2)) + k*Nat.sqrt M := by
  dsimp only
  rw [rows_mass]
  have count : (owners J).card ≤ k :=
    (Finset.card_le_univ _).trans (Fintype.card_fin k).le
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _)
  apply sum_budget _ _ (Nat.factorial_pos _) (pay_product J)
  intro i _
  by_cases e : J 2 = i
  · subst i
    apply le_trans _ (le_max_left _ _)
    apply (Nat.le_of_dvd (cap_pos _) (pay_cap _ _)).trans
    exact opposite_bound lo (by omega)
  · exact (pay_small J e).trans (le_max_right _ _)

end SunStart
end

-- SunSelection
section
namespace SunStart
open Finset

def Maxima {k : ℕ} (r : ℕ) (J : ℕ → Fin k) : Prop :=
  ∀ p : ℕ, ∀ i : Fin k,
    (r+i.val).factorization p ≤ (r+(J p).val).factorization p

theorem choose_max {k : ℕ} (r : ℕ) (hk : 0 < k) : ∃ J : ℕ → Fin k, Maxima r J := by
  have n : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,mem_univ _⟩
  have ex (p : ℕ) : ∃ j : Fin k, ∀ i : Fin k,
      (r+i.val).factorization p ≤ (r+j.val).factorization p := by
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i : Fin k => (r+i.val).factorization p) n
    exact ⟨j,fun i => hj i (mem_univ _)⟩
  exact ⟨fun p => (ex p).choose, fun p => (ex p).choose_spec⟩

theorem distinct {k : ℕ} (J : ℕ → Fin k) : ((rows J).map Prod.fst).Nodup := by
  simp only [rows, List.map_map,Function.comp_def]
  exact (owners J).nodup_toList.map Fin.val_injective

theorem all_lt {k : ℕ} (J : ℕ → Fin k) : ∀ x ∈ rows J, x.1 < k := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact i.isLt

theorem fixed_goods {k : ℕ} (J : ℕ → Fin k) (i : Fin k) (x : ℕ)
    (h : (i.val,x) ∈ rows J) : 0 < x ∧ x ∣ SunBlock.cap i := by
  obtain ⟨j,_,e⟩ := List.mem_map.mp h
  obtain ⟨eq,ex⟩ := Prod.mk.inj e
  have ji : j = i := Fin.ext eq
  subst j
  subst x
  exact ⟨pay_pos J i,pay_cap J i⟩

theorem protected_rows {k r : ℕ} {J : ℕ → Fin k} (mx : Maxima r J) :
    SunBlock.Protected k r (rows J) := by
  intro p hp lt
  have mem : J p ∈ owners J := mem_image_of_mem J (Nat.mem_primesBelow.mpr ⟨lt,hp⟩)
  exact ⟨J p,mx p,payment J (J p),List.mem_map.mpr
    ⟨J p,Finset.mem_toList.mpr mem,rfl⟩,pay_max J hp lt⟩

theorem selection {k n : ℕ} (hk : 4096 ≤ k) (hn : k.factorial ≤ n) : Selection k n := by
  intro ell low high s ps div lim
  obtain ⟨r,q,pr,ql,qu,center,j,central⟩ :=
    position (by omega) hn low high ps div lim
  obtain ⟨J,mx⟩ := choose_max (k := k) r (by omega)
  have align : J 2 = j := top_two pr high central (J 2) (mx 2 j)
  have count : 25*(rows J).length ≤ 4*k := by
    rw [rows,List.length_map,Finset.length_toList]
    exact (Nat.mul_le_mul_left 25 (owner_count J)).trans (SunPrimeBound.prime_limit k hk)
  refine ⟨r,q,rows J,pr,ql,qu,center,distinct J,all_lt J,count,fixed_goods J,
    protected_rows mx,?_⟩
  dsimp only
  apply cost
  · rw [align]
    exact central.1
  · rw [align]
    exact central.2.1

end SunStart
end

-- SunSmaller
section
namespace SunStart
open Finset

def SmallSelection (k n : ℕ) : Prop :=
  ∀ ell : ℕ, 2^ell ≤ k → k < 2^(ell+1) → ∀ s : ℕ, 0 < s →
    (Finset.Icc 1 31).lcm id ∣ s → s ≤ (k-1).factorial →
    ∃ r q : ℕ, ∃ fixed : List SunTotals.Row,
      0 < r ∧ 1 ≤ q ∧ q ≤ 31 ∧
      (let S := s/q
       (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S) ∧
      (fixed.map Prod.fst).Nodup ∧ (∀ x ∈ fixed, x.1 < k) ∧ fixed.length ≤ k.primeCounting' ∧
      (∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ SunBlock.cap i) ∧
      SunBlock.Protected k r fixed ∧
      (let h := k/2-1-2^(ell+1)/32
       let M := (k-1).factorial
       SunTotals.mass fixed ≤ max (h.factorial*(k-1-h).factorial)
         (M / 2^(M.factorization 2)) + k.primeCounting'*Nat.sqrt M)

theorem scale_lcm {B s : ℕ} (n : ℕ) (hb : 32 ∣ B) (pb : 0 < B)
    (ps : 0 < s) (div : (Finset.Icc 1 31).lcm id ∣ s) :
    ∃ q b : ℕ, 1 ≤ q ∧ q ≤ 31 ∧ 0 < s/q ∧ s/q ≤ s ∧
      n ≤ b*B*(s/q)+(B/32)*(s/q) ∧ b*B*(s/q) ≤ n+(B/32)*(s/q) := by
  have fac := Nat.mul_div_cancel' hb
  have pos : 0 < B/32 := by omega
  obtain ⟨q,hl,hu,b,left,right⟩ := circle n ((B/32)*s) (Nat.mul_pos pos ps)
  have qd : q ∣ s := (Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨hl,hu⟩)).trans div
  have qs := Nat.mul_div_cancel' qd
  have h : 0 < s/q := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at qs
    omega
  rw [← Nat.mul_assoc 32, fac] at left right
  refine ⟨q,b,hl,hu,h,Nat.div_le_self _ _,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hl
    calc
      q*n ≤ b*(B*s)+(B/32)*s := left
      _ = b*(B*(q*(s/q)))+(B/32)*(q*(s/q)) := by rw [qs]
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ hl
    calc
      q * (b*B*(s/q)) = b*(B*(q*(s/q))) := by ring
      _ = b*(B*s) := by rw [qs]
      _ ≤ q*n+(B/32)*s := right
      _ = q*n+(B/32)*(q*(s/q)) := by rw [qs]
      _ = _ := by ring

theorem position_lcm {k n s ell : ℕ} (hk : 50 ≤ k) (hn : k.factorial ≤ n)
    (low : 2^ell ≤ k) (high : k < 2^(ell+1)) (ps : 0 < s)
    (div : (Finset.Icc 1 31).lcm id ∣ s) (lim : s ≤ (k-1).factorial) :
    ∃ r q : ℕ, 0 < r ∧ 1 ≤ q ∧ q ≤ 31 ∧
      (let S := s/q
       (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S) ∧
      ∃ j : Fin k, Central r (2^(ell+1)) (k/2-1-2^(ell+1)/32) j := by
  have he : 5 ≤ ell+1 := by
    by_contra! f
    have h : 2^(ell+1) ≤ (2:ℕ)^5 := Nat.pow_le_pow_right (by decide) f.le
    omega
  have hb : 32 ∣ (2:ℕ)^(ell+1) := pow_dvd_pow 2 he
  obtain ⟨q,b,ql,qu,h,p,left,right⟩ := scale_lcm n hb (pow_pos (by decide) _) ps div
  have hl : k*(s/q) ≤ n := by
    apply (Nat.mul_le_mul_left k (p.trans lim)).trans
    rwa [Nat.mul_factorial_pred (by omega)]
  obtain ⟨r,pr,back,ahead⟩ := round_start h (by omega) hl
  have hu : 2^(ell+1) ≤ 2*k := by rw [pow_succ]; omega
  exact ⟨r,q,pr,ql,qu,⟨back,ahead⟩,central h hk hu back ahead left right⟩

theorem owner_exact {k : ℕ} (J : ℕ → Fin k) :
    (owners J).card ≤ k.primeCounting' := by
  rw [← Nat.primesBelow_card_eq_primeCounting']
  exact Finset.card_image_le

theorem cost_exact {k h : ℕ} (J : ℕ → Fin k) (lo : h ≤ (J 2).val)
    (hi : h ≤ k-1-(J 2).val) :
    let M := (k-1).factorial
    SunTotals.mass (rows J) ≤ max (h.factorial*(k-1-h).factorial)
      (M/2^(M.factorization 2)) + k.primeCounting'*Nat.sqrt M := by
  dsimp only
  rw [rows_mass]
  have count : (owners J).card ≤ k.primeCounting' := owner_exact J
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _)
  apply sum_budget _ _ (Nat.factorial_pos _) (pay_product J)
  intro i _
  by_cases e : J 2 = i
  · subst i
    apply le_trans _ (le_max_left _ _)
    apply (Nat.le_of_dvd (cap_pos _) (pay_cap _ _)).trans
    exact opposite_bound lo (by omega)
  · exact (pay_small J e).trans (le_max_right _ _)

theorem small_selection {k n : ℕ} (hk : 50 ≤ k) (hn : k.factorial ≤ n) : SmallSelection k n := by
  intro ell low high s ps div lim
  obtain ⟨r,q,pr,ql,qu,center,j,central⟩ :=
    position_lcm hk hn low high ps div lim
  obtain ⟨J,mx⟩ := choose_max (k := k) r (by omega)
  have align : J 2 = j := top_two pr high central (J 2) (mx 2 j)
  have count : (rows J).length ≤ k.primeCounting' := by
    rw [rows,List.length_map,Finset.length_toList]
    exact owner_exact J
  refine ⟨r,q,rows J,pr,ql,qu,center,distinct J,all_lt J,count,fixed_goods J,
    protected_rows mx,?_⟩
  dsimp only
  apply cost_exact
  · rw [align]
    exact central.1
  · rw [align]
    exact central.2.1

end SunStart
end

-- SunRankStart
section
namespace SunStart
open Finset

def occupied {k : ℕ} (J : ℕ → Fin k) := k.primesBelow.image (fun p => (J p).val)

theorem occupied_rows {k : ℕ} (J : ℕ → Fin k) :
    ((rows J).map Prod.fst).toFinset = occupied J := by
  ext i
  simp [rows, Function.comp_def, owners, occupied]

theorem free_modulus {k r : ℕ} (pr : 0 < r) {J : ℕ → Fin k} (mx : Maxima r J)
    (i : Fin k) (free : i.val ∉ occupied J) :
    SunExact.G k ∣ SunBlock.available r i := by
  refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
  apply OMA.R_mo_507228_c2_R2.free_divisor pr
  intro p hp pk
  refine ⟨J p,?_,mx p i⟩
  rintro h
  apply free
  rw [← h]
  exact mem_image_of_mem (fun p => (J p).val) (Nat.mem_primesBelow.mpr ⟨pk,hp⟩)

def RankedSelection (k n : ℕ) : Prop :=
  ∀ ell : ℕ, 2^ell ≤ k → k < 2^(ell+1) → ∀ s : ℕ, 0 < s →
    (Finset.Icc 1 31).lcm id ∣ s → s ≤ (k-1).factorial →
    ∃ r q : ℕ, ∃ J : ℕ → Fin k, Maxima r J ∧
      let fixed := rows J
      0 < r ∧ 1 ≤ q ∧ q ≤ 31 ∧
      (let S := s/q
       (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S) ∧
      (fixed.map Prod.fst).Nodup ∧ (∀ x ∈ fixed, x.1 < k) ∧ fixed.length ≤ k.primeCounting' ∧
      (∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ SunBlock.cap i) ∧
      SunBlock.Protected k r fixed ∧
      (let h := k/2-1-2^(ell+1)/32
       let M := (k-1).factorial
       SunTotals.mass fixed ≤ max (h.factorial*(k-1-h).factorial)
         (M / 2^(M.factorization 2)) + k.primeCounting'*Nat.sqrt M)

theorem ranked_selection {k n : ℕ} (hk : 50 ≤ k) (hn : k.factorial ≤ n) : RankedSelection k n := by
  intro ell low high s ps div lim
  obtain ⟨r,q,pr,ql,qu,center,j,central⟩ :=
    position_lcm hk hn low high ps div lim
  obtain ⟨J,mx⟩ := choose_max (k := k) r (by omega)
  have align : J 2 = j := top_two pr high central (J 2) (mx 2 j)
  have count : (rows J).length ≤ k.primeCounting' := by
    rw [rows,List.length_map,Finset.length_toList]
    exact owner_exact J
  refine ⟨r,q,J,mx,pr,ql,qu,center,distinct J,all_lt J,count,fixed_goods J,
    protected_rows mx,?_⟩
  dsimp only
  apply cost_exact
  · rw [align]
    exact central.1
  · rw [align]
    exact central.2.1

end SunStart
end

-- SunCensus
section
namespace SunTail
open Finset

theorem common_le_G {k : ℕ} (_hk : 50 ≤ k) : ((k-1)/2).factorial ∣ SunExact.G k := by
  apply Nat.dvd_gcd (Nat.factorial_dvd_factorial (Nat.div_le_self _ _))
  have hv : (Icc 1 (k/2)).lcm (id : ℕ → ℕ) ∣ (k/2).factorial := by
    apply Finset.lcm_dvd
    intro j hj
    exact Nat.dvd_factorial (m := j) (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  have hk : k/2 ≤ k := Nat.div_le_self _ _
  have dv := hv.trans (Nat.factorial_dvd_factorial hk)
  apply (Nat.dvd_div_iff_mul_dvd dv).mpr
  exact (mul_dvd_mul hv (Nat.factorial_dvd_factorial (by omega : (k-1)/2 ≤ k-k/2))).trans
    (Nat.factorial_mul_factorial_dvd_factorial hk)

def mark (n : ℕ) : ℕ :=
  if 2 ≤ n ∧ n.gcd (min (n-1) 64).factorial = 1 then 1 else 0

theorem count_step (n : ℕ) :
    (n+1).primeCounting' ≤ n.primeCounting' + mark n := by
  rw [← Nat.primesBelow_card_eq_primeCounting',← Nat.primesBelow_card_eq_primeCounting',
      Nat.primesBelow_succ]
  split
  next hp =>
    have h := hp.two_le
    have e := (hp.coprime_factorial_of_lt (by omega : min (n-1) 64 < n)).gcd_eq_one
    rw [card_insert_of_notMem (by simp [Nat.mem_primesBelow])]
    simp only [mark,if_pos (And.intro h e),le_refl]
  next => exact Nat.le_add_right _ _

def tally : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | n+1, a, b => tally n (a+1) (b+mark a)

theorem tally_ok {n a b : ℕ} (hb : a.primeCounting' ≤ b) :
    (a+n).primeCounting' ≤ tally n a b := by
  induction n generalizing a b with
  | zero => exact hb
  | succ n ih =>
    rw [show a+(n+1) = a+1+n by omega, tally]
    exact ih ((count_step a).trans (Nat.add_le_add_right hb _))

def census (n : ℕ) := tally n 0 0

theorem census_ok (k : ℕ) : k.primeCounting' ≤ census k := by
  simpa only [Nat.zero_add,census] using tally_ok (n := k) (a := 0) (b := 0) (by decide)

theorem count_bound {k n b : ℕ} (h : k ≤ n) (hb : census n ≤ b) :
    k.primeCounting' ≤ b := (Nat.monotone_primeCounting' h).trans ((census_ok n).trans hb)

end SunTail
end

-- SunStrip
section
open Finset
namespace SunRank

def E (k L : ℕ) : ℕ :=
  ∏ p ∈ k.primesBelow, p ^ (((L-1) / p^(k.factorization p)).factorial.factorization p)

theorem E_dvd (k L : ℕ) : E k L ∣ (L-1).factorial := by
  apply dvd_trans _ (SunStart.partial_prod k.primesBelow (Nat.factorial_pos (L-1)))
  apply prod_dvd_prod_of_dvd
  intro p _
  exact pow_dvd_pow p ((Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _)).mpr (Nat.factorial_dvd_factorial (Nat.div_le_self _ _)) p)

theorem strip {p : ℕ} (hp : p.Prime) (n b : ℕ) :
    ∑ d ∈ Icc 1 n, (d.factorization p - b) = (n / p^b).factorial.factorization p := by
  let q := p ^ b
  have pos : 0 < q := pow_pos hp.pos _
  have r : (Icc 1 n).filter (fun d => q ∣ d) =
      (range (n/q)).image (fun i => (i+1)*q) := by
    ext d
    constructor
    · intro h
      obtain ⟨hd,dv⟩ := mem_filter.mp h
      obtain ⟨lb,ub⟩ := mem_Icc.mp hd
      have e := Nat.div_mul_cancel dv
      have nz : d/q ≠ 0 := by intro eq; rw [eq, zero_mul] at e; omega
      have hi := Nat.div_le_div_right (c := q) ub
      exact mem_image.mpr ⟨d/q-1,mem_range.mpr ((Nat.sub_lt (Nat.pos_of_ne_zero nz) Nat.one_pos).trans_le hi),by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero nz),e]⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have ub : i+1 ≤ n/q := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (Nat.succ_pos _) pos,
        (Nat.le_div_iff_mul_le pos).mp ub⟩,Nat.dvd_mul_left ..⟩
  have eq : ∑ d ∈ (Icc 1 n).filter (fun d => q ∣ d), (d.factorization p - b) =
      ∑ d ∈ Icc 1 n, (d.factorization p - b) := by
    apply sum_filter_of_ne
    intro d hd ne
    exact (hp.pow_dvd_iff_le_factorization (show d ≠ 0 from
      (show 0 < d from (mem_Icc.mp hd).1).ne')).mpr (by omega)
  rw [← eq, r, sum_image, Nat.factorial_eq_prod_range_add_one,
    Nat.factorization_prod_apply (fun i _ => Nat.succ_ne_zero i)]
  · apply sum_congr rfl
    intro i _
    have eq1 : q.factorization p = b := by simp [q, hp.factorization_pow]
    rw [Nat.factorization_mul (Nat.succ_ne_zero _) pos.ne',Finsupp.add_apply,eq1]
    omega
  · intro i _ j _ e
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right pos e)

theorem sum_distances {p : ℕ} (hp : p.Prime) (x y b : ℕ) :
    (∑ d ∈ Icc 1 x, (d.factorization p - b)) +
    (∑ d ∈ Icc 1 y, (d.factorization p - b)) ≤
    ((x+y)/p^b).factorial.factorization p := by
  rw [strip hp, strip hp, ← Finsupp.add_apply, ← Nat.factorization_mul
    (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
  exact (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _)).mpr
    ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans
      (Nat.factorial_dvd_factorial Nat.div_add_div_le_add_div)) p

end SunRank
end

-- LongCore
section
namespace SunLong

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
structure Scale (k l : ℕ) : Prop where
  big : 12 ≤ l
  lo : 2^l ≤ k
  hi : k < 2^(l+1)

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def costExponent (k : ℕ) := 2*((k-1)/4)
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def maxExponent (k : ℕ) := (7*k+19)/20
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def radix (l : ℕ) := 2^(l-4)
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def nd (k l : ℕ) := (maxExponent k+11+(l+1)+(l-4)-1)/(l-4)
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def timeExponent (k l : ℕ) := (l-4)*nd k l
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def period (k l : ℕ) := radix l ^ nd k l
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def reserve (k : ℕ) := (13*k+49)/50
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def edge (k : ℕ) := 49*k/100
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def delay (l : ℕ) := 2^(4*l-3)
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def precision (l : ℕ) := 2^(4*(l+1))
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def cutoff (l : ℕ) := 2^(42*l)
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def common (k : ℕ) := ((k-1)/2).factorial
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def index (k l : ℕ) := k/2-1-2^(l+1)/32

variable {k l : ℕ}

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem find_scale (h : 4096 ≤ k) : ∃ l, Scale k l := by
  let l := Nat.log 2 k
  have a : 2^l ≤ k := Nat.pow_log_le_self _ (by omega)
  have b : k < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
  have c : 12 ≤ l := by
    by_contra hc
    have e : 2^(l+1) ≤ 2^12 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact ⟨l,c,a,b⟩

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.hk (h : Scale k l) : 4096 ≤ k :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) h.big).trans h.lo

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.room (h : Scale k l) : 300*l+400 ≤ k := by
  refine le_trans ?_ h.lo
  have big := h.big
  clear h
  induction l,big using Nat.le_induction with
  | base => decide
  | succ l hl ih => rw [pow_succ]; omega

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.index_bounds (h : Scale k l) :
    (k-1)/4 ≤ index k l ∧ index k l ≤ (k-1)/2 := by
  have a := h.lo
  unfold index
  rw [pow_succ]
  have := h.hk
  omega

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.saving (h : Scale k l) :
    maxExponent k + 42*l + 14 ≤ costExponent k ∧ 2*costExponent k ≤ k := by
  have := h.room
  unfold costExponent maxExponent
  omega

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.radix_size (h : Scale k l) :
    2 ≤ radix l ∧ 2 * radix l ≤ (k-1)/4/2 + 1 ∧ radix l < k := by
  have b := h.big
  have c : 2 ≤ radix l :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ l-4 by omega)
  have e : 16 * radix l ≤ k := by
    calc
      _ = 2^(4+(l-4)) := (pow_add 2 4 (l-4)).symm
      _ = 2^l := by rw [Nat.add_sub_cancel' (by omega : 4 ≤ l)]
      _ ≤ _ := h.lo
  omega

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.time_bounds (h : Scale k l) :
    maxExponent k + 11+(l+1) ≤ timeExponent k l ∧
    100 * timeExponent k l ≤ 36*k := by
  have b := h.big
  have r := h.room
  have pos : 0 < l-4 := by omega
  have eq := Nat.div_add_mod (maxExponent k+11+(l+1)+(l-4)-1) (l-4)
  have md := Nat.mod_lt (maxExponent k+11+(l+1)+(l-4)-1) pos
  have e : maxExponent k+11+(l+1) ≤ timeExponent k l ∧
      timeExponent k l ≤ maxExponent k+11+(l+1)+(l-4)-1 := by
    unfold timeExponent nd
    omega
  unfold maxExponent at e ⊢
  omega

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.count (h : Scale k l) :
    0 < nd k l ∧ 200*nd k l ≤ 9*k ∧ timeExponent k l ≤ (k-1)/4 + (k-1)/4/2 := by
  obtain ⟨a,b⟩ := h.time_bounds
  have c := h.big
  have d := h.hk
  have e : 8*nd k l ≤ timeExponent k l :=
    Nat.mul_le_mul_right _ (by omega : 8 ≤ l-4)
  have pos : 0 < nd k l := by
    by_contra hn
    have z : nd k l = 0 := by omega
    unfold timeExponent at a
    rw [z,Nat.mul_zero] at a
    omega
  omega

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.free (h : Scale k l) (f : ℕ) (hf : 25*f ≤ 4*k) :
    2*(f + nd k l + 1) + 1 < k/2 ∧
    f + nd k l + 1 + k/42 + reserve k ≤ edge k := by
  have a := h.count.2.1
  have c := h.hk
  unfold reserve edge
  omega

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.period_pow (_h : Scale k l) : period k l = 2^timeExponent k l := by
  unfold period radix timeExponent
  rw [pow_mul]

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.time_lower (h : Scale k l) {V : ℕ} (hv : V ≤ 2^maxExponent k) :
    2000*k*V ≤ period k l := by
  calc
    _ ≤ (2^11 * 2^(l+1)) * 2^maxExponent k :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide) h.hi.le) hv
    _ = 2^(maxExponent k+11+(l+1)) := by rw [← pow_add,← pow_add]; congr 1; omega
    _ ≤ _ := by rw [h.period_pow]; exact Nat.pow_le_pow_right (by decide) h.time_bounds.1

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.shrink (h : Scale k l) : 128 * delay l = precision l ∧ 127000 ≤ precision l := by
  have a := h.big
  constructor
  · change 2^7 * 2^(4*l-3) = 2^(4*(l+1))
    rw [← pow_add]
    congr 1
    omega
  · exact (show 127000 ≤ 2^17 by decide).trans
      (Nat.pow_le_pow_right (by decide) (show 17 ≤ 4*(l+1) by omega))

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.exhaust (h : Scale k l) :
    l*(k-1) < costExponent k - 14 + (4*l-3) * reserve k := by
  have a := h.big
  have b := h.hk
  have c : k ≤ 4*reserve k := by unfold reserve; omega
  have d := Nat.mul_le_mul_right (4*reserve k-k) a
  have e : l*(4*reserve k-k) = 4*l*reserve k - l*k := by
    rw [Nat.mul_sub, Nat.mul_left_comm, ← Nat.mul_assoc]
  rw [e] at d
  have f := Nat.mul_le_mul_left l c
  rw [Nat.mul_left_comm l 4, ← Nat.mul_assoc] at f
  rw [Nat.sub_mul]
  have g := Nat.mul_le_mul_left l (Nat.sub_le k 1)
  have j : 12*(4*reserve k-k) + 3*reserve k + 14 < costExponent k + 12*(4*reserve k-k)*2 := by
    unfold reserve costExponent
    omega
  omega

end SunLong
end

-- LongFactor
section
namespace SunLong
open Finset

variable {k l : ℕ}

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem even_factorial (n : ℕ) : 2^n * n.factorial ∣ (2*n).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    have a := ih.trans (Nat.factorial_dvd_factorial (Nat.le_succ _))
    rw [pow_succ,Nat.factorial_succ,
      show 2^n*2*((n+1)*n.factorial) = (2*n+2)*(2^n*n.factorial) by ring,
      Nat.mul_succ, Nat.factorial_succ (2*n+1)]
    exact Nat.mul_dvd_mul_left _ a

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem two_layers (w : ℕ) :
    2^(w+w/2)*(w/2).factorial ∣ (2*w).factorial := by
  have h := (even_factorial (w/2)).trans
    (Nat.factorial_dvd_factorial (by omega : 2*(w/2) ≤ w))
  rw [pow_add,Nat.mul_assoc]
  exact (Nat.mul_dvd_mul_left _ h).trans (even_factorial w)

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.digit (h : Scale k l) {j a : ℕ} (hj : j ≤ nd k l)
    (ha : 0 < a) (ha' : a < 2*radix l) : a*(radix l)^j ∣ common k := by
  let w := (k-1)/4
  have ar := h.radix_size.2.1
  have one : a ∣ (w/2).factorial := Nat.dvd_factorial ha (by unfold w; omega)
  have up : radix l ^ j ∣ 2^(w+w/2) := by
    unfold radix
    rw [← pow_mul]
    exact pow_dvd_pow _ ((Nat.mul_le_mul_left _ hj).trans h.count.2.2)
  rw [Nat.mul_comm]
  exact (Nat.mul_dvd_mul up one).trans ((two_layers w).trans
    (Nat.factorial_dvd_factorial (by unfold w; omega : 2*w ≤ (k-1)/2)))

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem factorial_tail (n m x : ℕ) (h : x ≤ n+1) : x^m ≤ (n+m).factorial := by
  induction m with
  | zero => rw [Nat.add_zero,pow_zero]; exact Nat.factorial_pos n
  | succ m ih =>
    rw [pow_succ', ← Nat.add_assoc, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.mass_low (h : Scale k l) : 2^(4*k) ≤ (k-1).factorial := by
  have a := h.hk
  let n := k-1-k/2
  calc
    _ ≤ 2^(10*(k/2)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^10)^(k/2) := pow_mul _ _ _
    _ ≤ (n+k/2).factorial := factorial_tail _ _ _ (by unfold n; omega)
    _ = _ := by rw [show n+k/2=k-1 by unfold n; omega]

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem square_pair (i j x : ℕ) (h : i+j ≤ 2*x) : i*j ≤ x*x := by
  have t := Nat.pow_le_pow_left h 2
  have ord (a b : ℕ) (ab : a ≤ b) : 4*(a*b) ≤ (a+b)^2 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ab
    rw [show (a+(a+d))^2 = 4*(a*(a+d))+d^2 by ring]
    exact Nat.le_add_right .. 
  have h₁ : 4*(i*j) ≤ (i+j)^2 := by
    rcases le_total i j with e|e
    · exact ord _ _ e
    · rw [Nat.mul_comm i j, Nat.add_comm]
      exact ord _ _ e
  rw [show (2*x)^2 = 4*(x*x) by ring] at t
  exact Nat.le_of_mul_le_mul_left (h₁.trans t) (by decide)

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.mass_high (h : Scale k l) : (k-1).factorial ≤ 2^(l*(k-1)) := by
  have hi := h.hi
  rw [pow_succ] at hi
  let n := k-1
  let f := fun i : ℕ => i+1
  have r : (∏ i ∈ range n, f i) = n.factorial :=
    (Nat.factorial_eq_prod_range_add_one _).symm
  have s : (∏ i ∈ range n, f (n-1-i)) = n.factorial :=
    (prod_range_reflect f n).trans r
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  change n.factorial^2 ≤ (2^(l*n))^2
  rw [pow_two,← r]
  conv_lhs => rhs; rw [r, ← s]
  rw [← prod_mul_distrib]
  calc
    _ ≤ ∏ _i ∈ range n, (2^l)*(2^l) := by
      apply prod_le_prod'
      intro i hi'
      have t := mem_range.mp hi'
      apply square_pair
      unfold f
      unfold n at *
      omega
    _ = _ := by rw [prod_const,card_range,mul_pow, ← pow_mul,pow_two]

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem four_choose (d n : ℕ) (h : 4*d ≤ n) : 4^d ≤ n.choose d := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
      rw [← Nat.add_one_mul_choose_eq, pow_succ,
          show 4^d*4*(d+1) = (4*(d+1))*4^d by ring]
      exact Nat.mul_le_mul h (ih n (by omega))

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem choose_toward {d n e : ℕ} (a : d ≤ e) (b : e ≤ n/2) :
    n.choose d ≤ n.choose e := by
  induction e, a using Nat.le_induction with
  | base => exact le_rfl
  | succ e _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def charge (k l : ℕ) :=
  let M := (k-1).factorial
  let j := index k l
  max (j.factorial*(k-1-j).factorial) (M/2^(M.factorization 2))

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.charge_bound (h : Scale k l) : charge k l * 2^costExponent k ≤ (k-1).factorial := by
  let d := (k-1)/4
  let M := (k-1).factorial
  let j := index k l
  obtain ⟨left,right⟩ := h.index_bounds
  have hc : 2^costExponent k ≤ (k-1).choose j := by
    change 2^(2*d) ≤ _
    rw [pow_mul]
    exact (four_choose d (k-1) (by unfold d; omega)).trans (choose_toward left right)
  have f : 2^costExponent k ∣ M := by
    have b := even_factorial (costExponent k)
    exact (Nat.dvd_mul_right ..).trans (b.trans (Nat.factorial_dvd_factorial
      (by unfold costExponent; omega : 2*costExponent k ≤ k-1)))
  have r : costExponent k ≤ M.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp f
  change max (j.factorial*(k-1-j).factorial) (M/2^(M.factorization 2))*2^costExponent k ≤ M
  rw [Nat.mul_comm]
  rcases le_total (M/2^(M.factorization 2)) (j.factorial*(k-1-j).factorial) with t|t
  · rw [max_eq_left t]
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [← Nat.mul_assoc,Nat.choose_mul_factorial_mul_factorial
      (show j ≤ k-1 by unfold j; omega)]
  · rw [max_eq_right t]
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) r)).trans ?_
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _

end SunLong
end

-- UnboundedNets
section
namespace SunLadder
open SunNets

theorem gap (z : ℤ) :
    (z^2-5^2)*(z^2-14^2)*(z^2-23^2)*(z^2-24^2) =
    (z^2-2^2)*(z^2-16^2)*(z^2-21^2)*(z^2-25^2) + 1210809600 := by
  ring

def Band (p u v : ℕ) : Prop :=
  0 < v ∧ ∃ d, u = v+d ∧ p*d ≤ v ∧ v ≤ 2*p*d

private lemma join {p u v X V W : ℕ} (hp : 0 < p) (g : Band p u v)
    (ready : (p+1)*(X*V) ≤ p*W) : X*(V*u) ≤ W*v := by
  obtain ⟨hv,d,rfl,lo,hi⟩ := g
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    p*(X*(V*(v+d))) = (p*v+p*d)*(X*V) := by ring
    _ ≤ (p*v+v)*(X*V) := Nat.mul_le_mul_right _ (Nat.add_le_add_left lo _)
    _ = v*((p+1)*(X*V)) := by ring
    _ ≤ v*(p*W) := Nat.mul_le_mul_left _ ready
    _ = p*(W*v) := by ac_rfl

private lemma twice {p u v X V W : ℕ} (g : Band p u v)
    (ready : (p+1)*(X*V) ≤ p*W) :
    (p+2)*(X*(V*v*v)) ≤ p*(W*u*u) := by
  obtain ⟨hv,d,rfl,lo,hi⟩ := g
  have gain : (p+1)*(v*v) ≤ p*((v+d)*(v+d)) := by
    calc
      (p+1)*(v*v) = p*(v*v)+v*v := by ring
      _ ≤ p*(v*v)+(2*p*d)*v := Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
      _ ≤ p*(v*v)+(2*p*d)*v+p*(d*d) := Nat.le_add_right _ _
      _ = p*((v+d)*(v+d)) := by ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p+1 by omega)
  calc
    (p+1)*((p+2)*(X*(V*v*v))) = ((p+1)*(X*V))*((p+2)*(v*v)) := by ac_rfl
    _ ≤ (p*W)*((p+2)*(v*v)) := Nat.mul_le_mul_right _ ready
    _ = W*((p*(p+2))*(v*v)) := by ac_rfl
    _ ≤ W*((p*(p+2)+1)*(v*v)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    _ = (W*(p+1))*((p+1)*(v*v)) := by ring
    _ ≤ (W*(p+1))*(p*((v+d)*(v+d))) := Nat.mul_le_mul_left _ gain
    _ = (p+1)*(p*(W*(v+d)*(v+d))) := by ac_rfl

def prod (w : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | s, n+1 => prod w (s+1) n * w (s+1) * w (s+1)

def ladder (u v : ℕ → ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | s, n+1 => (u (s+1),v (s+1)) :: (u (s+1),v (s+1)) :: ladder u v (s+1) n

theorem build {e : ℕ} {u v : ℕ → ℕ}
    (bands : ∀ i, 0 < i → i ≤ e → Band (2^i) (u i) (v i))
    (s n : ℕ) (total : s+n=e) :
    Chain (2^e) (ladder u v s n) (prod u s n) (prod v s n) ∧
      (2^s+1)*(2^e*prod v s n) ≤ 2^s*((2^e+1)*prod u s n) := by
  induction n generalizing s with
  | zero =>
    rw [Nat.add_zero] at total
    subst s
    exact ⟨⟨rfl,rfl⟩,by simp only [prod, Nat.mul_one]; exact le_of_eq (Nat.mul_comm _ _)⟩
  | succ n ih =>
    obtain ⟨hchain,ready⟩ := ih (s+1) (by omega)
    have g := bands (s+1) (by omega) (by omega)
    have first := join (Nat.pow_pos (by decide)) g ready
    have le : v (s+1) ≤ u (s+1) := by
      obtain ⟨_,d,eq,_⟩ := g
      exact eq ▸ Nat.le_add_right _ _
    have second : 2^e*(prod v (s+1) n*v (s+1)*u (s+1)) ≤
        ((2^e+1)*(prod u (s+1) n*u (s+1)))*v (s+1) := by
      calc
        _ = 2^e*(prod v (s+1) n*u (s+1))*v (s+1) := by ac_rfl
        _ ≤ ((2^e+1)*prod u (s+1) n*v (s+1))*u (s+1) := Nat.mul_le_mul first le
        _ = _ := by ac_rfl
    refine ⟨⟨_,_,⟨_,_,hchain,g.1,le,first,rfl,rfl⟩,g.1,le,second,rfl,rfl⟩,?_⟩
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    have gain := twice g ready
    rw [Nat.pow_succ] at gain
    simp only [prod]
    convert gain using 1 <;> ring

theorem universal {e t m : ℕ} {u v : ℕ → ℕ}
    (bands : ∀ i, 0 < i → i ≤ e → Band (2^i) (u i) (v i))
    (pos : 0 < m) (small : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^t) :
    let U := prod u 0 e
    let V := prod v 0 e
    Cover (2^e) V ((2^e+1)*U*2^t*m) (U*V*2^t*m) := by
  obtain ⟨list,wide⟩ := build bands 0 e (Nat.zero_add _)
  refine ratio (Nat.pow_pos (by decide)) list ?_ pos small
  rw [Nat.pow_zero, Nat.one_mul] at wide
  calc
    _ = (1+1)*(2^e*prod v 0 e) := by ring
    _ ≤ _ := wide

end SunLadder
end

-- TowerBands
section
namespace SunTower

set_option maxHeartbeats 2000000 in
theorem byEight (b : ℕ) (P : ℕ → Prop)
    (init : ∀ n, b ≤ n → n < b+8 → P n)
    (next : ∀ n, b ≤ n → P n → P (n+8)) (n : ℕ) (hn : b ≤ n) : P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn' : n < b+8
    · exact init n hn hn'
    · have h₁ : b ≤ n-8 := by omega
      have h₂ := next (n-8) h₁ (ih (n-8) (by omega) h₁)
      rwa [Nat.sub_add_cancel (by omega : 8 ≤ n)] at h₂

set_option maxHeartbeats 2000000 in
def seat : ℕ → ℕ
  | 0 => 76
  | 1 => 83
  | 2 => 90
  | 3 => 98
  | 4 => 107
  | 5 => 117
  | 6 => 127
  | 7 => 139
  | n+8 => 2 * seat n

set_option maxHeartbeats 2000000 in
def q (s : ℕ) := seat (s-19)

set_option maxHeartbeats 2000000 in
theorem q_double {s : ℕ} (hs : 19 ≤ s) : q (s+8) = 2*q s := by
  unfold q
  rw [show s+8-19 = s-19+8 by omega, seat]

set_option maxHeartbeats 2000000 in
theorem spaced (s : ℕ) (hs : 44 ≤ s) : q s + 51 ≤ q (s+1) := by
  refine byEight 44 (fun n => q n + 51 ≤ q (n+1)) ?_ ?_ s hs
  · have base : ∀ i : Fin 8, q (44+i.val) + 51 ≤ q (44+i.val+1) := by decide +kernel
    intro n h₁ h₂
    have h := base ⟨n-44, by omega⟩
    simpa only [Nat.add_sub_cancel' h₁] using h
  · intro n hn ih
    rw [show n+8+1 = n+1+8 by omega, q_double (s:=n) (by omega),
      q_double (s:=n+1) (by omega)]
    omega

set_option maxHeartbeats 2000000 in
def C : ℕ := 1210809600

set_option maxHeartbeats 2000000 in
def up (z : ℕ) : ℕ := (z^2-5^2)*(z^2-14^2)*(z^2-23^2)*(z^2-24^2)
set_option maxHeartbeats 2000000 in
def dn (z : ℕ) : ℕ := (z^2-2^2)*(z^2-16^2)*(z^2-21^2)*(z^2-25^2)

set_option maxHeartbeats 2000000 in
theorem offset (z : ℕ) (hz : 25 ≤ z) : up z = dn z + C := by
  have e (a : ℕ) (ha : a ≤ 25) : ((z^2-a^2 : ℕ) : ℤ) = (z : ℤ)^2 - (a : ℤ)^2 := by
    rw [Nat.cast_sub (Nat.pow_le_pow_left (le_trans ha hz) _)]
    push_cast
    rfl
  apply Int.ofNat_injective
  change ((up z : ℕ) : ℤ) = ((dn z + C : ℕ) : ℤ)
  unfold up dn C
  simp only [Nat.cast_mul,Nat.cast_add]
  rw [e 5 (by decide), e 14 (by decide), e 23 (by decide), e 24 (by decide),
      e 2 (by decide), e 16 (by decide), e 21 (by decide), e 25 (by decide)]
  exact SunLadder.gap z

set_option maxHeartbeats 2000000 in
theorem up_le (z : ℕ) : up z ≤ z^8 := by
  calc
    up z ≤ z^2*z^2*z^2*z^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le ..)
        (Nat.sub_le ..)) (Nat.sub_le ..)) (Nat.sub_le ..)
    _ = z^8 := by ring

set_option maxHeartbeats 2000000 in
theorem dn_double (z : ℕ) : 256*dn z ≤ dn (2*z) := by
  have e (a : ℕ) : 4*(z^2-a^2) ≤ (2*z)^2-a^2 := by
    rw [mul_pow]
    omega
  calc
    256*dn z = (4*(z^2-2^2))*(4*(z^2-16^2))*(4*(z^2-21^2))*(4*(z^2-25^2)) := by
      unfold dn
      ring
    _ ≤ dn (2*z) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (e 2) (e 16)) (e 21)) (e 25)

set_option maxHeartbeats 2000000 in
theorem seed_bounds (s : ℕ) (hs : 19 ≤ s) :
    25 ≤ q s ∧ 2^s*C ≤ dn (q s) ∧ q s ^ 8 ≤ 2*2^s*C := by
  refine byEight 19 (fun n => 25 ≤ q n ∧ 2^n*C ≤ dn (q n) ∧ q n ^ 8 ≤ 2*2^n*C) ?_ ?_ s hs
  · have base : ∀ i : Fin 8, 25 ≤ q (19+i.val) ∧ 2^(19+i.val)*C ≤ dn (q (19+i.val)) ∧
        q (19+i.val) ^ 8 ≤ 2*2^(19+i.val)*C := by decide +kernel
    intro n h₁ h₂
    have h := base ⟨n-19, by omega⟩
    simpa only [Nat.add_sub_cancel' h₁] using h
  · intro n hn ih
    obtain ⟨a,b,c⟩ := ih
    rw [q_double hn, pow_add, mul_pow]
    refine ⟨by omega, ?_, ?_⟩
    · calc
        _ = 256*(2^n*C) := by ring
        _ ≤ 256*dn (q n) := Nat.mul_le_mul_left _ b
        _ ≤ _ := dn_double _
    · calc
        _ ≤ 2^8*(2*2^n*C) := Nat.mul_le_mul_left _ c
        _ = _ := by ring

set_option maxHeartbeats 2000000 in
def x (s : ℕ) : ℕ :=
  [2,2,3,3,5,6,9,12,17,23,33,46,65,91,129,182,257,363,513].getD s 0

set_option maxHeartbeats 2000000 in
def u (s : ℕ) := if s ≤ 18 then (x s)^2 else up (q s)
set_option maxHeartbeats 2000000 in
def v (s : ℕ) := if s ≤ 18 then (x s)^2 - 1 else dn (q s)

set_option maxHeartbeats 2000000 in
theorem all_bounds (s : ℕ) (hs : 0 < s) :
    SunLadder.Band (2^s) (u s) (v s) ∧ 2^s ≤ v s ∧ v s ≤ u s ∧ u s ≤ 2^(s+33) := by
  have hp : 0 < 2^s := Nat.pow_pos (by decide)
  by_cases h : s ≤ 18
  · have init : ∀ i : Fin 19, 0 < i.val →
        u i.val = v i.val + 1 ∧ 2^i.val ≤ v i.val ∧ v i.val ≤ 2*2^i.val ∧
        u i.val ≤ 2^(i.val+33) := by decide +kernel
    obtain ⟨a,b,c,d⟩ := init ⟨s,by omega⟩ hs
    exact ⟨⟨hp.trans_le b, 1, a, by rw [Nat.mul_one]; exact b,
      by rw [Nat.mul_one]; exact c⟩, b, a ▸ (Nat.le_succ _), d⟩
  · simp only [u,v,if_neg h]
    obtain ⟨ql,b,ub⟩ := seed_bounds s (by omega)
    have a := offset _ ql
    have c := (up_le _).trans ub
    have e : 2^s ≤ dn (q s) := le_trans (by unfold C; omega : 2^s ≤ 2^s*C) b
    have d : dn (q s) ≤ up (q s) := by omega
    refine ⟨⟨hp.trans_le e, C, a, b, d.trans c⟩, e, d, c.trans ?_⟩
    rw [pow_add]
    calc
      _ = 2^s*(2*C) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (by decide)

set_option maxHeartbeats 2000000 in
theorem prod_right (w : ℕ → ℕ) (s n : ℕ) :
    SunLadder.prod w s (n+1) = SunLadder.prod w s n * w (s+n+1) * w (s+n+1) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change SunLadder.prod w (s+1) (n+1) * w (s+1) * w (s+1) =
      SunLadder.prod w (s+1) n * w (s+1) * w (s+1) * w (s+(n+1)+1) * w (s+(n+1)+1)
    rw [ih,show s+1+n+1 = s+(n+1)+1 by omega]
    ac_rfl

set_option maxHeartbeats 2000000 in
def U (e : ℕ) := SunLadder.prod u 0 e
set_option maxHeartbeats 2000000 in
def V (e : ℕ) := SunLadder.prod v 0 e

set_option maxHeartbeats 2000000 in
theorem U_right (e : ℕ) : U (e+1) = U e * u (e+1) * u (e+1) := by
  simp only [U,prod_right,Nat.zero_add]

set_option maxHeartbeats 2000000 in
theorem V_right (e : ℕ) : V (e+1) = V e * v (e+1) * v (e+1) := by
  simp only [V,prod_right,Nat.zero_add]

set_option maxHeartbeats 2000000 in
theorem size (e : ℕ) : 2^e ≤ V e ∧ V e ≤ U e ∧ U e ≤ 2^(e*(e+67)) := by
  induction e with
  | zero => decide +kernel
  | succ e ih =>
    obtain ⟨a,b,c⟩ := ih
    obtain ⟨_,d,f,g⟩ := all_bounds (e+1) (by omega)
    have epos : 1 ≤ V e := le_trans (Nat.pow_pos (by decide : 0 < 2)) a
    have vpos : 1 ≤ v (e+1) := le_trans (Nat.pow_pos (by decide : 0 < 2)) d
    rw [V_right,U_right]
    refine ⟨?_, Nat.mul_le_mul (Nat.mul_le_mul b f) f, ?_⟩
    · have lo := Nat.mul_le_mul (Nat.mul_le_mul epos vpos) d
      simpa only [Nat.one_mul] using lo
    · calc
        _ ≤ 2^(e*(e+67)) * 2^(e+1+33) * 2^(e+1+33) := Nat.mul_le_mul (Nat.mul_le_mul c g) g
        _ = _ := by rw [← pow_add,← pow_add]; congr 1; ring

end SunTower
end

-- TowerPrefix
section
namespace SunTower

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem start_packed : U 44 * V 44 ∣ Nat.factorial 2570 := by
  apply Nat.dvd_of_mod_eq_zero
  decide +kernel

end SunTower
end

-- TowerPack
section
namespace SunTower

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem grow {A n m : ℕ} (h : A ∣ n.factorial) (lt : n < m) :
    A*m ∣ m.factorial := by
  cases m with
  | zero => omega
  | succ b =>
    rw [Nat.factorial_succ, Nat.mul_comm]
    exact Nat.mul_dvd_mul_left _ (h.trans (Nat.factorial_dvd_factorial (by omega)))

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem split_square {z a : ℕ} (h : a ≤ z) : z^2-a^2 = (z-a)*(z+a) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  apply Nat.sub_eq_of_eq_add
  ring

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem rearrange (A a b c d e f g h i j k l m n o p : ℕ) :
    A * ((g*j)*(f*k)*(c*n)*(b*o) * ((h*i)*(e*l)*(d*m)*(a*p))) =
    A*a*b*c*d*e*f*g*h*i*j*k*l*m*n*o*p := by ring

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem interval {z n : ℕ} (h : n+26 ≤ z) :
    n.factorial * (up z * dn z) ∣ (z+25).factorial := by
  unfold up dn
  rw [split_square (show 5 ≤ z by omega), split_square (show 14 ≤ z by omega),
    split_square (show 23 ≤ z by omega), split_square (show 24 ≤ z by omega),
    split_square (show 2 ≤ z by omega), split_square (show 16 ≤ z by omega),
    split_square (show 21 ≤ z by omega), split_square (show 25 ≤ z by omega)]
  rw [rearrange]
  refine grow (n:=z+24) ?_ (by omega)
  refine grow (n:=z+23) ?_ (by omega)
  refine grow (n:=z+21) ?_ (by omega)
  refine grow (n:=z+16) ?_ (by omega)
  refine grow (n:=z+14) ?_ (by omega)
  refine grow (n:=z+5) ?_ (by omega)
  refine grow (n:=z+2) ?_ (by omega)
  refine grow (n:=z-2) ?_ (by omega)
  refine grow (n:=z-5) ?_ (by omega)
  refine grow (n:=z-14) ?_ (by omega)
  refine grow (n:=z-16) ?_ (by omega)
  refine grow (n:=z-21) ?_ (by omega)
  refine grow (n:=z-23) ?_ (by omega)
  refine grow (n:=z-24) ?_ (by omega)
  refine grow (n:=z-25) ?_ (by omega)
  refine grow (n:=n) ?_ (by omega)
  exact dvd_refl _

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem step_rearrange {A B c d : ℕ} (a b : ℕ) (h : A*B ∣ c*(d*d)) :
    A*a*a*(B*b*b) ∣ c*(d*(a*b)*(d*(a*b))) := by
  rw [show A*a*a*(B*b*b) = A*B*((a*b)*(a*b)) by ring,
      show c*(d*(a*b)*(d*(a*b))) = c*(d*d)*((a*b)*(a*b)) by ring]
  exact Nat.mul_dvd_mul_right h _

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem packed (e : ℕ) (he : 44 ≤ e) :
    U e * V e ∣ (Nat.factorial 2570) * ((q e + 25).factorial * (q e + 25).factorial) := by
  induction e, he using Nat.le_induction with
  | base => exact start_packed.trans (Nat.dvd_mul_right ..)
  | succ n hn ih =>
    have sep := spaced n hn
    have grow₁ : (q n+25).factorial * (u (n+1)*v (n+1)) ∣ (q (n+1)+25).factorial := by
      simp only [u,v,if_neg (show ¬ n+1 ≤ 18 by omega)]
      exact interval (by omega)
    rw [U_right,V_right]
    refine dvd_trans ?_ (Nat.mul_dvd_mul_left (Nat.factorial 2570) (Nat.mul_dvd_mul grow₁ grow₁))
    exact step_rearrange _ _ ih

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem twos (t : ℕ) : 2^t ∣ (2*t).factorial := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ, Nat.mul_succ]
    have dd : 2 ∣ 2*t+2 := ⟨t+1, by omega⟩
    exact (Nat.mul_dvd_mul_left _ dd).trans (grow ih (by omega))

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem budget (e t : ℕ) (he : 44 ≤ e) :
    U e * V e * 2^t ∣ (2570+((q e+25)+(q e+25))+2*t).factorial := by
  have pair := Nat.factorial_mul_factorial_dvd_factorial_add (q e+25) (q e+25)
  have full := (packed e he).trans ((Nat.mul_dvd_mul_left _ pair).trans
    (Nat.factorial_mul_factorial_dvd_factorial_add ..))
  exact (Nat.mul_dvd_mul full (twos t)).trans (Nat.factorial_mul_factorial_dvd_factorial_add ..)

end SunTower
end

-- TowerBounds
section
namespace SunTower

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem q_four {s : ℕ} (h : 44 ≤ s) : q (s+4) ≤ 2 * q s := by
  have a := spaced (s+4) (by omega)
  have b := spaced (s+5) (by omega)
  have c := spaced (s+6) (by omega)
  have d := spaced (s+7) (by omega)
  rw [← q_double (by omega : 19 ≤ s)]
  have move (j : ℕ) (h : q j+51 ≤ q (j+1)) : q j ≤ q (j+1) :=
    (Nat.le_add_right (q j) _).trans h
  exact (move _ a).trans ((move _ b).trans ((move _ c).trans (move _ d)))

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
def cost (l : ℕ) := 2570+((q (4*(l+1))+25)+(q (4*(l+1))+25))+2*(l+1)

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem cost_bound (l : ℕ) (hl : 15 ≤ l) : 2*(cost l+1) ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have h := q_four (s:=4*(n+1)) (by omega)
    rw [pow_succ]
    unfold cost at *
    rw [show 4*(n+1+1) = 4*(n+1)+4 by omega]
    omega

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem exponent_bound (l : ℕ) (hl : 15 ≤ l) :
    4*(l+1)*(4*(l+1)+67)*20 ≤ 7*2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have twice (e : ℕ) (he : 64 ≤ e) : (e+4)*(e+4+67) ≤ e*(e+67)*2 := by
      rw [show (e+4)*(e+4+67) = e*e + 75*e + 284 by ring,
          show e*(e+67)*2 = 2*(e*e) + 134*e by ring]
      omega
    have d := twice (4*(n+1)) (by omega)
    rw [pow_succ, show 4*(n+1+1) = 4*(n+1)+4 by omega]
    refine (Nat.mul_le_mul_right 20 d).trans ?_
    rw [Nat.mul_right_comm _ 2 20, ← Nat.mul_assoc 7]
    exact Nat.mul_le_mul_right _ ih

end SunTower
end

-- DyadicNets
section
namespace SunDyadic
open SunNets

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def embed : ℕ → List ℕ → Bool
  | _, [] => true
  | k, a :: as => decide (0 < a ∧ a ≤ k) && embed (a-1) as

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def volume : List ℕ → ℕ
  | [] => 1
  | a :: as => a * volume as

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem embeds {ds : List ℕ} {k : ℕ} (h : embed k ds = true) :
    volume ds ∣ k.factorial := by
  induction ds generalizing k with
  | nil => exact one_dvd _
  | cons a ds ih =>
    simp only [embed, Bool.and_eq_true, decide_eq_true_eq] at h
    have hd := Nat.mul_dvd_mul (dvd_refl a) (ih h.2)
    rw [Nat.mul_factorial_pred (Nat.ne_of_gt h.1.1)] at hd
    exact hd.trans (Nat.factorial_dvd_factorial h.1.2)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def upper : List ℕ → ℕ
  | [] => 1
  | x :: ds => upper ds * (x*x)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def lower : List ℕ → ℕ
  | [] => 1
  | x :: ds => lower ds * (x*x-1)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def valid (X : ℕ) : List ℕ → Bool
  | [] => true
  | x :: ds => decide (0 < x*x-1 ∧
      X*(lower ds*(x*x)) ≤ ((X+1)*upper ds)*(x*x-1)) && valid X ds

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem chain {ds : List ℕ} {X : ℕ} (h : valid X ds = true) :
    Chain X (ds.map (fun x => (x*x,x*x-1))) (upper ds) (lower ds) := by
  induction ds with
  | nil => exact ⟨rfl,rfl⟩
  | cons x ds ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_,_,ih h.2,h.1.1,Nat.sub_le _ _,h.1.2,rfl,rfl⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def Certified (K t : ℕ) (xs : List ℕ) : Prop :=
  let X := 2^(4*t)
  let U := upper xs
  let V := lower xs
  X ≤ V ∧ V ≤ U ∧ U^20 ≤ 2^(7*K) ∧
    U*V*2^t ∣ ((K-1)/2).factorial ∧
    ∀ m : ℕ, 0 < m → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^t) →
      Cover X V ((X+1)*U*2^t*m) (U*V*2^t*m)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def dataCheck (K t : ℕ) (xs ys : List ℕ) : Bool :=
  let X := 2^(4*t)
  let U := upper xs
  let V := lower xs
  valid X xs && embed ((K-1)/2) ys &&
    decide (X ≤ V ∧ V ≤ U ∧ U^20 ≤ 2^(7*K) ∧ X*(V*2) ≤ (X+1)*U ∧
      volume ys % (U*V*2^t) = 0)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem certify {K t : ℕ} {xs ys : List ℕ} (h : dataCheck K t xs ys = true) :
    Certified K t xs := by
  simp only [dataCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨c,e⟩,a,b,d,w,r⟩ := h
  refine ⟨a,b,d,(Nat.dvd_of_mod_eq_zero r).trans (embeds e),?_⟩
  intro m hm smooth
  exact ratio (Nat.pow_pos (by decide)) (chain c) w hm smooth

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def xs4096 : List ℕ := [
    2, 2, 3, 3, 4, 5, 7, 9, 12, 17, 24, 33, 46, 65, 92, 130, 183, 259, 366, 517, 730, 1035, 1456,
    2059, 2911, 4117, 5823, 8225, 11628, 16435, 23218, 32829, 46435, 65649, 92825, 131236,
    185628, 262449, 371219, 524636, 741855, 1049257, 1483459, 2097971, 2966925, 4195541,
    5933186, 8390625, 11867379, 16778874, 23728537, 33555599, 47455330, 67109824]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def ys4096 : List ℕ := [
    2047, 2046, 2044, 2043, 2041, 2040, 2037, 2035, 2033, 2032, 2030, 2028, 2025, 2024, 2023,
    2022, 2021, 2020, 2019, 2016, 2015, 2013, 2012, 2010, 2009, 2008, 2007, 2006, 2005, 2004,
    2002, 2001, 2000, 1998, 1996, 1995, 1992, 1991, 1990, 1989, 1988, 1986, 1984, 1981, 1980,
    1978, 1976, 1975, 1974, 1972, 1971, 1970, 1969, 1968, 1967, 1965, 1963, 1962, 1960, 1958,
    1957, 1956, 1955, 1953, 1952, 1950, 1947, 1944, 1943, 1941, 1940, 1939, 1938, 1937, 1936,
    1935, 1932, 1929, 1928, 1927, 1925, 1924, 1923, 1922, 1920, 1919, 1918, 1917, 1916, 1914,
    1912, 1911, 1910, 1909, 1905, 1904, 1903, 1902, 1900, 1899, 1898, 1896, 1892, 1891, 1890,
    1888, 1887, 1886, 1885, 1883, 1881, 1880, 1878, 1876, 1875, 1872, 1870, 1869, 1865, 1864,
    1863, 1862, 1860, 1859, 1856, 1853, 1851, 1850, 1849, 1848, 1846, 1845, 1843, 1841, 1840,
    1839, 1837, 1836, 1835, 1834, 1833, 1832, 1830, 1828, 1827, 1826, 1825, 1824, 1820, 1818,
    1817, 1816, 1815, 1813, 1810, 1809, 1806, 1805, 1804, 1800, 1799, 1794, 1793, 1792, 1791,
    1790, 1788, 1786, 1785, 1781, 1779, 1778, 1775, 1773, 1771, 1769, 1768, 1765, 1763, 1761,
    1758, 1757, 1750, 1746, 1745, 1744, 1743, 1742, 1739, 1738, 1736, 1732, 1731, 1730, 1729,
    1720, 1717, 1713, 1704, 1703, 1698, 1692, 1687, 1685, 1681, 1673, 1662, 1659, 1649, 1645,
    1644, 1635, 1633, 1630, 1629, 1625, 1614, 1611, 1603, 1598, 1578, 1577, 1576, 1562, 1557,
    1552, 1551, 1526, 1517, 1507, 1506, 1504, 1501, 1497, 1491, 1468, 1465, 1457, 1455, 1448,
    1446, 1432, 1420, 1417, 1412, 1410, 1396, 1384, 1379, 1374, 1371, 1369, 1363, 1358, 1349,
    1345, 1315, 1308, 1294, 1286, 1267, 1253, 1211, 1205, 1199, 1174, 1172, 1159, 1147, 1145,
    1090, 1074, 1038, 998, 981, 961, 916, 914, 879, 865, 587, 499]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem block4096 : Certified 4096 13 xs4096 :=
  certify (ys := ys4096) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def xs8192 : List ℕ := [
    2, 2, 3, 3, 4, 5, 7, 9, 12, 17, 24, 33, 46, 65, 92, 130, 183, 258, 365, 515, 728, 1029, 1455,
    2056, 2911, 4108, 5809, 8205, 11604, 16409, 23206, 32806, 46413, 65591, 92746, 131165,
    185459, 262255, 370904, 524437, 741614, 1048761, 1483147, 2097489, 2966327, 4194882,
    5932388, 8389535, 11864369, 16778874, 23728537, 33555977, 47455330, 67112735, 94909386,
    134224759, 189815200, 268438849]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def ys8192 : List ℕ := [
    4095, 4092, 4089, 4088, 4087, 4086, 4085, 4082, 4081, 4080, 4076, 4075, 4074, 4072, 4071,
    4070, 4069, 4068, 4067, 4066, 4065, 4064, 4061, 4060, 4059, 4056, 4053, 4050, 4048, 4047,
    4046, 4044, 4043, 4042, 4041, 4040, 4037, 4036, 4035, 4033, 4032, 4031, 4030, 4029, 4028,
    4026, 4025, 4023, 4020, 4018, 4017, 4016, 4015, 4014, 4012, 4011, 4010, 4009, 4008, 4004,
    4002, 4000, 3999, 3996, 3995, 3993, 3992, 3990, 3987, 3984, 3983, 3982, 3980, 3978, 3977,
    3976, 3975, 3973, 3971, 3970, 3969, 3968, 3965, 3963, 3962, 3960, 3959, 3956, 3955, 3953,
    3952, 3950, 3948, 3945, 3942, 3940, 3939, 3938, 3937, 3936, 3934, 3930, 3928, 3927, 3925,
    3924, 3922, 3920, 3918, 3914, 3913, 3912, 3910, 3909, 3906, 3905, 3904, 3901, 3900, 3899,
    3894, 3893, 3890, 3888, 3887, 3885, 3883, 3880, 3879, 3878, 3875, 3872, 3871, 3870, 3868,
    3864, 3861, 3859, 3858, 3855, 3852, 3850, 3849, 3848, 3846, 3843, 3841, 3840, 3839, 3838,
    3836, 3835, 3834, 3831, 3829, 3825, 3822, 3820, 3818, 3817, 3815, 3811, 3810, 3809, 3808,
    3801, 3799, 3792, 3784, 3781, 3776, 3774, 3773, 3772, 3768, 3766, 3765, 3764, 3759, 3757,
    3748, 3744, 3737, 3731, 3730, 3721, 3718, 3717, 3715, 3714, 3711, 3708, 3707, 3706, 3699,
    3698, 3688, 3683, 3682, 3679, 3678, 3668, 3661, 3656, 3653, 3644, 3638, 3636, 3635, 3632,
    3629, 3628, 3606, 3605, 3598, 3597, 3582, 3558, 3545, 3544, 3537, 3524, 3522, 3516, 3502,
    3497, 3490, 3488, 3470, 3459, 3436, 3405, 3399, 3396, 3387, 3383, 3379, 3362, 3357, 3351,
    3349, 3341, 3296, 3292, 3284, 3282, 3270, 3265, 3261, 3247, 3239, 3228, 3223, 3205, 3199,
    3193, 3184, 3178, 3141, 3138, 3113, 3101, 3084, 3065, 3034, 3027, 2985, 2972, 2965, 2935,
    2923, 2908, 2901, 2836, 2830, 2827, 2823, 2792, 2779, 2735, 2723, 2669, 2643, 2642, 2615,
    2570, 2564, 2554, 2547, 2463, 2348, 2329, 2313, 2127, 2056, 2018, 1418]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem block8192 : Certified 8192 14 xs8192 :=
  certify (ys := ys8192) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def xs16384 : List ℕ := [
    2, 2, 3, 3, 4, 5, 7, 9, 12, 17, 24, 33, 46, 65, 92, 130, 183, 258, 364, 514, 726, 1026, 1450,
    2050, 2899, 4101, 5796, 8196, 11591, 16392, 23183, 32781, 46358, 65555, 92714, 131104,
    185416, 262183, 370786, 524364, 741573, 1048711, 1483028, 2097278, 2965988, 4194406,
    5931760, 8388785, 11863450, 16777517, 23726781, 33554768, 47453511, 67109184, 94906614,
    134218157, 189813212, 268436224, 379626559, 536871100, 759250469, 1073742201]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def ys16384 : List ℕ := [
    8190, 8188, 8184, 8183, 8181, 8180, 8178, 8177, 8176, 8175, 8174, 8173, 8172, 8170, 8169,
    8166, 8165, 8164, 8162, 8160, 8159, 8154, 8153, 8151, 8150, 8148, 8144, 8142, 8141, 8140,
    8138, 8137, 8135, 8134, 8132, 8131, 8129, 8128, 8127, 8126, 8125, 8122, 8120, 8119, 8118,
    8113, 8112, 8109, 8107, 8103, 8100, 8099, 8096, 8092, 8091, 8088, 8086, 8085, 8084, 8083,
    8082, 8075, 8073, 8068, 8067, 8064, 8062, 8061, 8060, 8058, 8056, 8055, 8052, 8051, 8050,
    8046, 8041, 8040, 8037, 8036, 8034, 8032, 8030, 8029, 8028, 8024, 8019, 8018, 8016, 8013,
    8012, 8008, 8007, 8004, 8003, 8001, 8000, 7999, 7998, 7997, 7995, 7992, 7990, 7988, 7987,
    7986, 7984, 7982, 7980, 7976, 7975, 7974, 7973, 7968, 7967, 7966, 7959, 7958, 7957, 7956,
    7955, 7954, 7953, 7950, 7947, 7946, 7945, 7943, 7940, 7939, 7938, 7936, 7935, 7930, 7929,
    7925, 7917, 7912, 7911, 7904, 7902, 7900, 7898, 7897, 7896, 7895, 7891, 7890, 7889, 7888,
    7887, 7885, 7884, 7875, 7874, 7872, 7871, 7869, 7866, 7861, 7857, 7852, 7840, 7839, 7836,
    7830, 7828, 7825, 7820, 7819, 7813, 7808, 7807, 7806, 7805, 7803, 7787, 7785, 7782, 7781,
    7780, 7775, 7774, 7772, 7769, 7766, 7751, 7748, 7747, 7742, 7735, 7734, 7731, 7713, 7712,
    7711, 7710, 7701, 7698, 7679, 7675, 7672, 7662, 7648, 7647, 7633, 7627, 7620, 7618, 7612,
    7609, 7601, 7599, 7592, 7582, 7563, 7550, 7544, 7531, 7514, 7513, 7492, 7471, 7465, 7453,
    7450, 7444, 7442, 7439, 7432, 7430, 7409, 7399, 7390, 7389, 7368, 7361, 7359, 7352, 7323,
    7312, 7311, 7301, 7295, 7278, 7268, 7255, 7199, 7184, 7157, 7136, 7132, 7088, 7086, 7064,
    7061, 7048, 7026, 6995, 6835, 6830, 6807, 6749, 6702, 6609, 6582, 6568, 6508, 6487, 6485,
    6445, 6443, 6433, 6415, 6243, 6181, 6147, 6103, 6009, 5941, 5905, 5837, 5836, 5767, 5759,
    5619, 5596, 5485, 5468, 5464, 5349, 5342, 5161, 5156, 4927, 4874, 4781, 4724, 4667, 4589,
    4538, 4406, 4388, 4098, 3746, 3543, 3291, 2437, 2203, 2194, 1873]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem block16384 : Certified 16384 15 xs16384 :=
  certify (ys := ys16384) (by decide +kernel)

end SunDyadic
end

-- SunTower
section
namespace SunTower

open SunNets

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
def Good (k t A B : ℕ) : Prop :=
  let X := 2^(4*t)
  X ≤ B ∧ B ≤ A ∧ A^20 ≤ 2^(7*k) ∧ A*B*2^t ∣ ((k-1)/2).factorial ∧
    ∀ m : ℕ, 0 < m → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^t) →
      Cover X B ((X+1)*A*2^t*m) (A*B*2^t*m)

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem good_mono {k K t A B : ℕ} (hk : K ≤ k) (h : Good K t A B) : Good k t A B := by
  obtain ⟨a,b,c,d,f⟩ := h
  exact ⟨a,b,c.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    d.trans (Nat.factorial_dvd_factorial (by omega)), f⟩

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem good_large {k l : ℕ} (hl : 15 ≤ l) (hk : 2^l ≤ k) :
    Good k (l+1) (U (4*(l+1))) (V (4*(l+1))) := by
  let e := 4*(l+1)
  obtain ⟨a,b,c⟩ := size e
  refine ⟨a, b, ?_, ?_, ?_⟩
  · refine (Nat.pow_le_pow_left c 20).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      ((exponent_bound l hl).trans (Nat.mul_le_mul_left 7 hk))
  · have le : cost l ≤ (k-1)/2 := by
      have h := cost_bound l hl
      omega
    exact (budget e (l+1) (by unfold e; omega)).trans (Nat.factorial_dvd_factorial le)
  · intro m hm smooth
    exact SunLadder.universal (u:=u) (v:=v) (e:=e) (fun i hi _ =>
      (all_bounds i hi).1) hm smooth

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem good_dyadic {K t : ℕ} {xs : List ℕ} (h : SunDyadic.Certified K t xs) :
    ∃ A B, Good K t A B := ⟨SunDyadic.upper xs, SunDyadic.lower xs, h⟩

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem blocks (l : ℕ) (hl : 12 ≤ l) : ∃ A B, Good (2^l) (l+1) A B := by
  by_cases h : 15 ≤ l
  · exact ⟨_,_,good_large h le_rfl⟩
  · have cases : l = 12 ∨ l = 13 ∨ l = 14 := by omega
    rcases cases with rfl|rfl|rfl
    · exact good_dyadic SunDyadic.block4096
    · exact good_dyadic SunDyadic.block8192
    · exact good_dyadic SunDyadic.block16384

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem certified {k ell : ℕ} (he : 12 ≤ ell) (hk : 2^ell ≤ k) :
    let t := ell+1
    let X := 2^(4*t)
    ∃ U V : ℕ, X ≤ V ∧ V ≤ U ∧ U^20 ≤ 2^(7*k) ∧ U*V*2^t ∣ ((k-1)/2).factorial ∧
      ∀ m : ℕ, 0 < m → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^t) →
        Cover X V ((X+1)*U*2^t*m) (U*V*2^t*m) := by
  obtain ⟨A,B,h⟩ := blocks ell he
  exact ⟨A,B,good_mono hk h⟩

end SunTower
end

-- LongSlope
section
namespace SunLong

variable {k l : ℕ}

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def rest (k l : ℕ) := k+3*period k l+k*Nat.sqrt ((k-1).factorial)
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def total (k l : ℕ) := 256*31*(charge k l + rest k l)
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def grid := (31 : ℕ).factorial
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def star (k l : ℕ) := grid*(total k l/grid+1)

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.sqrt_budget (h : Scale k l) :
    2^(2*k) ≤ Nat.sqrt ((k-1).factorial) := by
  apply Nat.le_sqrt.mpr
  rw [← pow_add,show 2*k+2*k=4*k by omega]
  exact h.mass_low

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem plus_four (n : ℕ) (hn : 4 ≤ n) : n+4 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ]; omega

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.rest_budget (h : Scale k l) : rest k l * 2^costExponent k ≤ (k-1).factorial := by
  let Z := Nat.sqrt ((k-1).factorial)
  have a := h.hk
  have b := h.time_bounds.2
  have c := h.saving.2
  have kap : k+4 ≤ 2^k := plus_four k (by omega)
  have kZ : k ≤ Z :=
    (le_trans (Nat.le_add_right k 4) kap).trans
      ((Nat.pow_le_pow_right (by decide) (by omega : k ≤ 2*k)).trans h.sqrt_budget)
  have tZ : period k l ≤ Z := by
    rw [h.period_pow]
    exact (Nat.pow_le_pow_right (by decide) (by omega : timeExponent k l ≤ 2*k)).trans h.sqrt_budget
  have rZ : rest k l ≤ (k+4)*Z := by
    change k+3*period k l+k*Z ≤ (k+4)*Z
    rw [Nat.add_mul]
    omega
  have pZ : (k+4)*2^costExponent k ≤ Z := by
    calc
      _ ≤ 2^k * 2^k := Nat.mul_le_mul kap (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 2^(2*k) := by rw [← pow_add, Nat.two_mul]
      _ ≤ Z := h.sqrt_budget
  calc
    _ ≤ (k+4)*Z*2^costExponent k := Nat.mul_le_mul_right _ rZ
    _ = (k+4)*2^costExponent k*Z := by rw [Nat.mul_right_comm]
    _ ≤ Z*Z := Nat.mul_le_mul_right _ pZ
    _ ≤ _ := Nat.sqrt_le _

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.grid_budget (h : Scale k l) : grid * 2^costExponent k ≤ (k-1).factorial := by
  have a := h.hk
  have c := h.saving.2
  calc
    _ ≤ 2^113 * 2^costExponent k := Nat.mul_le_mul_right _ (by decide +kernel : grid ≤ 2^113)
    _ ≤ 2^(4*k) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := h.mass_low

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem round_star (k l : ℕ) :
    total k l < star k l ∧ star k l ≤ total k l + grid ∧ grid ∣ star k l := by
  have pg : 0 < grid := Nat.factorial_pos _
  refine ⟨?_,?_,Nat.dvd_mul_right ..⟩
  · unfold star
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul pg).mp (Nat.lt_succ_self _)
  · unfold star
    rw [Nat.mul_succ, Nat.mul_comm grid]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.star_budget (h : Scale k l) :
    star k l * 2^(costExponent k - 14) ≤ (k-1).factorial := by
  let M := (k-1).factorial
  let A := 2^costExponent k
  have large : 14 ≤ costExponent k := by have := h.saving.1; omega
  have q : star k l * A ≤ M * 2^14 := by
    calc
      _ ≤ (total k l + grid)*A := Nat.mul_le_mul_right _ (round_star k l).2.1
      _ = 256*31*(charge k l*A + rest k l*A) + grid*A := by unfold total; ring
      _ ≤ 256*31*(M+M) + M := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.add_le_add h.charge_bound h.rest_budget)) h.grid_budget
      _ ≤ M*2^14 := by omega
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2^14)
  rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel large]
  exact q

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.star_pos (_h : Scale k l) : 0 < star k l :=
  lt_of_le_of_lt (Nat.zero_le _) (round_star k l).1

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.star_le (h : Scale k l) : star k l ≤ (k-1).factorial := by
  have pos : 1 ≤ 2^(costExponent k-14) := Nat.pow_pos (by decide)
  exact (Nat.mul_one _).symm.le.trans ((Nat.mul_le_mul_left _ pos).trans h.star_budget)

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.star_cutoff (h : Scale k l) {U : ℕ} (hu : U ≤ 2^maxExponent k) :
    star k l * U * cutoff l ≤ (k-1).factorial := by
  have a := h.saving.1
  calc
    _ ≤ star k l * 2^maxExponent k * cutoff l :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
    _ ≤ star k l * 2^(costExponent k-14) := by
      unfold cutoff
      rw [Nat.mul_assoc,← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := h.star_budget

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.start_small (h : Scale k l) : star k l < delay l ^ reserve k := by
  have a := h.star_budget.trans h.mass_high
  have d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr h.exhaust
  have z := lt_of_le_of_lt a d
  rw [pow_add, Nat.mul_comm (2^(costExponent k-14)), pow_mul] at z
  exact Nat.lt_of_mul_lt_mul_right z

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem bound_U {U : ℕ} (h : U^20 ≤ 2^(7*k)) : U ≤ 2^maxExponent k := by
  apply (Nat.pow_le_pow_iff_left (by decide : 20 ≠ 0)).mp
  rw [← pow_mul]
  exact h.trans (Nat.pow_le_pow_right (by decide) (by unfold maxExponent; omega))

end SunLong
end

-- LongSites
section
namespace SunLong
open Finset SunNets

variable {k l r i A : ℕ}

set_option maxHeartbeats 600000 in
def available (k r i : ℕ) : ℕ :=
  if hi : i < k then SunBlock.available r ⟨i,hi⟩ else 1

set_option maxHeartbeats 600000 in
theorem avail_eq (r : ℕ) (i : Fin k) :
    available k r i.val = SunBlock.available r i := by
  simp only [available,dif_pos i.isLt]

set_option maxHeartbeats 600000 in
theorem common_dvd (r : ℕ) (i : Fin k) : common k ∣ SunBlock.available r i := by
  refine dvd_trans ?_ (SunDefects.cap_dvd i)
  unfold SunBlock.cap common
  by_cases h : (k-1)/2 ≤ i.val
  · exact (Nat.factorial_dvd_factorial h).trans (Nat.dvd_mul_right ..)
  · exact (Nat.factorial_dvd_factorial (by omega : (k-1)/2 ≤ k-1-i.val)).trans (Nat.dvd_mul_left ..)

set_option maxHeartbeats 600000 in
theorem avail_dvd (r : ℕ) (hi : i < k) : available k r i ∣ (k-1).factorial := by
  rw [avail_eq r ⟨i,hi⟩]
  exact Nat.gcd_dvd_left _ _

set_option maxHeartbeats 600000 in
def loss (k r i : ℕ) := (k-1).factorial / available k r i
set_option maxHeartbeats 600000 in
def expensive (k l r : ℕ) := (range k).filter (fun i => cutoff l < loss k r i)

set_option maxHeartbeats 600000 in
theorem all_losses (k : ℕ) (hr : 0 < r) :
    (∏ i ∈ range k, loss k r i) ∣ (k-1).factorial := by
  rw [← Fin.prod_univ_eq_prod_range]
  have eq (i : Fin k) : loss k r i.val = SunDefects.loss r i := by
    rw [loss,avail_eq]
    rfl
  simp_rw [eq]
  exact SunDefects.product hr

set_option maxHeartbeats 600000 in
theorem Scale.few (h : Scale k l) (hr : 0 < r) :
    (expensive k l r).card ≤ k/42 := by
  let E := expensive k l r
  have dvd := (prod_dvd_prod_of_subset E (range k) (loss k r) (filter_subset ..)).trans
    (all_losses k hr)
  have a : cutoff l ^ E.card ≤ 2^(l*(k-1)) := by
    calc
      _ = ∏ _i ∈ E, cutoff l := by rw [prod_const]
      _ ≤ ∏ i ∈ E, loss k r i := prod_le_prod' (fun i hi => (mem_filter.mp hi).2.le)
      _ ≤ (k-1).factorial := Nat.le_of_dvd (Nat.factorial_pos _) dvd
      _ ≤ _ := h.mass_high
  unfold cutoff at a
  rw [← pow_mul] at a
  have b := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a
  rw [Nat.mul_comm 42 l, Nat.mul_assoc] at b
  have pos := h.big
  have c := Nat.le_of_mul_le_mul_left b (by omega)
  change E.card ≤ _
  omega

set_option maxHeartbeats 600000 in
structure Net (k l : ℕ) where
  U : ℕ
  V : ℕ
  lower : precision l ≤ V
  order : V ≤ U
  upper : U ≤ 2^maxExponent k
  divide : U*V*2^(l+1) ∣ common k
  covers : ∀ m : ℕ, 0 < m → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^(l+1)) →
    Cover (precision l) V ((precision l+1)*U*2^(l+1)*m) (U*V*2^(l+1)*m)

set_option maxHeartbeats 600000 in
theorem Scale.has_net (h : Scale k l) : Nonempty (Net k l) := by
  obtain ⟨U,V,lo,ord,up,dvd,cov⟩ := SunTower.certified h.big h.lo
  exact ⟨⟨U,V,lo,ord,bound_U up,dvd,cov⟩⟩

set_option maxHeartbeats 600000 in
theorem Scale.capacity (h : Scale k l) (g : Net k l) (hi : i < k)
    (cheap : i ∉ expensive k l r) (ha : A ≤ star k l) :
    A*g.U ≤ available k r i := by
  have e : loss k r i ≤ cutoff l :=
    le_of_not_gt (fun t => cheap (mem_filter.mpr ⟨mem_range.mpr hi,t⟩))
  have dv := avail_dvd r hi
  have hp : 0 < loss k r i := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) dv)
    (Nat.pos_of_dvd_of_pos dv (Nat.factorial_pos _))
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ ≤ star k l*g.U*cutoff l := Nat.mul_le_mul (Nat.mul_le_mul_right _ ha) e
    _ ≤ _ := h.star_cutoff g.upper
    _ = _ := (Nat.mul_div_cancel' dv).symm

set_option maxHeartbeats 600000 in
theorem Scale.site (h : Scale k l) (g : Net k l) (hi : i < k)
    (cheap : i ∉ expensive k l r) (ha : A ≤ star k l) :
    ∃ W : ℕ, Cover (precision l) g.V W (available k r i) ∧ precision l*A ≤ W := by
  have full : g.U*g.V*2^(l+1) ∣ available k r i := by
    rw [avail_eq r ⟨i,hi⟩]
    exact g.divide.trans (common_dvd ..)
  obtain ⟨m,hm⟩ := full
  have dv := avail_dvd r hi
  have pos : 0 < m := Nat.pos_of_dvd_of_pos
    ((Nat.dvd_mul_left ..).trans (dvd_of_eq hm.symm)) (Nat.pos_of_dvd_of_pos dv (Nat.factorial_pos _))
  have smooth (p : ℕ) (prime : p.Prime) (div : p ∣ m) : p ≤ 2^(l+1) := by
    have md : m ∣ available k r i := (Nat.dvd_mul_left ..).trans (dvd_of_eq hm.symm)
    exact ((prime.dvd_factorial.mp (div.trans (md.trans dv))).trans (Nat.sub_le _ _)).trans h.hi.le
  have au := h.capacity g hi cheap ha
  have low : A*g.V ≤ g.U*2^(l+1)*m*g.V := by
    calc
      _ ≤ A*g.U := Nat.mul_le_mul_left _ g.order
      _ ≤ _ := au
      _ = _ := by rw [hm]; ring
  have pp : 0 < precision l := Nat.pow_pos (by decide)
  have size := Nat.le_of_mul_le_mul_right low (pp.trans_le g.lower)
  rw [hm]
  refine ⟨_,g.covers m pos smooth,?_⟩
  calc
    _ ≤ (precision l+1)*(g.U*2^(l+1)*m) := Nat.mul_le_mul (Nat.le_succ _) size
    _ = _ := by ring

end SunLong
end

-- SunLose
section
open Finset SunLong
namespace SunRank
variable {k r p i j : ℕ}

theorem loss_ne (r : ℕ) (hi : i < k) : loss k r i ≠ 0 := by
  intro eq
  have e : loss k r i * available k r i = (k-1).factorial := Nat.div_mul_cancel (avail_dvd r hi)
  rw [eq, zero_mul] at e
  exact Nat.factorial_ne_zero _ e.symm

theorem loss_le (hr : 0 < r) (hi : i < k) (p : ℕ) :
    (loss k r i).factorization p ≤ (r+i).factorization p - k.factorization p := by
  let x := fun a : Fin k => r + a.val
  let W := ∏ a, x a
  let m := (k-1).factorial
  let w := ∏ a ∈ univ.erase (⟨i,hi⟩ : Fin k), x a
  have hx (a) : x a ≠ 0 := (Nat.add_pos_left hr _).ne'
  have hw : w ≠ 0 := prod_ne_zero_iff.mpr (fun a _ => hx a)
  have hW : W ≠ 0 := prod_ne_zero_iff.mpr (fun a _ => hx a)
  have mk : k*m ∣ W := by
    have e : k*m = k.factorial := by
      dsimp only [m]
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using
        (Nat.factorial_succ (k-1)).symm
    rw [e]
    unfold W x
    rw [Fin.prod_univ_eq_prod_range (fun a => r + a), ← Nat.ascFactorial_eq_prod_range]
    exact r.factorial_dvd_ascFactorial _
  have hm : m ≠ 0 := Nat.factorial_ne_zero _
  have hk : k ≠ 0 := by omega
  have low := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero hk hm) hW).mpr mk p
  rw [Nat.factorization_mul hk hm, Finsupp.add_apply] at low
  have e : (r+i)*w = W := Finset.mul_prod_erase _ x (mem_univ (⟨i,hi⟩ : Fin k))
  rw [← e,Nat.factorization_mul (Nat.add_pos_left hr i).ne' hw,Finsupp.add_apply] at low
  rw [loss,avail_eq r ⟨i,hi⟩]
  change (m / Nat.gcd m w).factorization p ≤ _
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,
    Nat.factorization_gcd hm hw,Finsupp.inf_apply]
  omega

theorem distance (hr : 0 < r) (hp : p.Prime)
    (cmp : (r+i).factorization p ≤ (r+j).factorization p) :
    p^((r+i).factorization p) ∣ j-i ∧ p^((r+i).factorization p) ∣ i-j := by
  have a := Nat.ordProj_dvd (r+i) p
  have b := (hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr j).ne').mpr cmp
  exact ⟨by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub b a,
    by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub a b⟩

end SunRank
end

-- SunRankBand
section
open Finset SunLong
namespace SunRank
variable {k r p a L j : ℕ}

private theorem via_image {s t : Finset ℕ} {f g : ℕ → ℕ} (m : ℕ → ℕ)
    (inside : ∀ i ∈ s, m i ∈ t) (one : ∀ i ∈ s, ∀ j ∈ s, m i = m j → i = j)
    (bound : ∀ i ∈ s, f i ≤ g (m i)) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ t, g i := by
  have sub : s.image m ⊆ t := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact inside i hi
  apply le_trans _ (Finset.sum_le_sum_of_subset (f := g) sub)
  rw [Finset.sum_image (show Set.InjOn m ↑s from fun x hx y hy => one x hx y hy)]
  exact sum_le_sum bound

theorem band (hr : 0 < r) (hp : p.Prime) (endAt : a+L ≤ k) (pos : j ∈ Ico a (a+L))
    (maxj : ∀ i ∈ Ico a (a+L), (r+i).factorization p ≤ (r+j).factorization p)
    (s : Finset ℕ) (inc : s ⊆ Ico a (a+L)) :
    ∑ i ∈ s.erase j, (loss k r i).factorization p ≤
      ((L-1)/p^(k.factorization p)).factorial.factorization p := by
  obtain ⟨jl,ju⟩ := mem_Ico.mp pos
  have h1 (i) (hi : i ∈ (s.erase j).filter (fun i => i < j)) :
      a ≤ i ∧ i < j ∧ i ∈ Ico a (a+L) := by
    obtain ⟨hm,h⟩ := mem_filter.mp hi
    exact ⟨(mem_Ico.mp (inc (mem_erase.mp hm).2)).1,h,inc (mem_erase.mp hm).2⟩
  have h2 (i) (hi : i ∈ (s.erase j).filter (fun i => ¬i < j)) :
      j < i ∧ i < a+L ∧ i ∈ Ico a (a+L) := by
    obtain ⟨hm,h⟩ := mem_filter.mp hi
    obtain ⟨ne,ht⟩ := mem_erase.mp hm
    exact ⟨by omega,(mem_Ico.mp (inc ht)).2,inc ht⟩
  have e := sum_distances hp (j-a) (a+L-1-j) (k.factorization p)
  rw [show j-a+(a+L-1-j) = L-1 by omega] at e
  rw [← sum_filter_add_sum_filter_not _ (fun i => i < j)]
  apply le_trans _ e
  apply Nat.add_le_add
  · apply via_image (fun i => j-i)
    · intro i hi
      obtain ⟨u,v,_⟩ := h1 i hi
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro i hi y hy eq
      have t := (h1 i hi).2.1
      have u := (h1 y hy).2.1
      omega
    · intro i hi
      obtain ⟨_,v,h⟩ := h1 i hi
      have d := (distance hr hp (maxj i h)).1
      exact (loss_le hr (by omega : i < k) p).trans (Nat.sub_le_sub_right
        ((hp.pow_dvd_iff_le_factorization (by omega : j-i ≠ 0)).mp d) _)
  · apply via_image (fun i => i-j)
    · intro i hi
      obtain ⟨u,v,_⟩ := h2 i hi
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro i hi y hy eq
      have t := (h2 i hi).1
      have u := (h2 y hy).1
      omega
    · intro i hi
      obtain ⟨u,v,h⟩ := h2 i hi
      have d := (distance hr hp (maxj i h)).2
      exact (loss_le hr (by omega : i < k) p).trans (Nat.sub_le_sub_right
        ((hp.pow_dvd_iff_le_factorization (by omega : i-j ≠ 0)).mp d) _)

end SunRank
end

-- SunRankPrime
section
open Finset SunLong SunStart
namespace SunRank

variable {k r p a L : ℕ} {J : ℕ → Fin k}

theorem prime_part (hr : 0 < r) (hp : p ∈ k.primesBelow) (mx : Maxima r J)
    (pos : 0 < L) (stop : a+L ≤ k) :
    p ^ (∏ i ∈ Ico a (a+L) \ occupied J, loss k r i).factorization p ≤
      p ^ (((L-1) / p^(k.factorization p)).factorial.factorization p) *
        (if (J p).val ∈ Ico a (a+L) then 1 else k) := by
  let I := Ico a (a+L)
  let S := I \ occupied J
  let g := fun i : ℕ => (loss k r i).factorization p
  have hk : 0 < k := by omega
  have prime := Nat.prime_of_mem_primesBelow hp
  have sub : S ⊆ I := sdiff_subset
  have valid (i : ℕ) (hi : i ∈ I) : i < k := (mem_Ico.mp hi).2.trans_le stop
  have maxo (i : ℕ) (hi : i ∈ I) :
      (r+i).factorization p ≤ (r+(J p).val).factorization p := mx p ⟨i,valid i hi⟩
  have hv : (∏ i ∈ S, loss k r i).factorization p = ∑ i ∈ S, g i :=
    Nat.factorization_prod_apply (fun i hi => loss_ne _ (valid i (sub hi)))
  rw [hv]
  split
  next own =>
    rw [Nat.mul_one]
    have hm := band hr prime stop own maxo S sub
    have hn : (J p).val ∉ S := fun h => (mem_sdiff.mp h).2
      (mem_image_of_mem (fun q => (J q).val) hp)
    rw [erase_eq_of_notMem hn] at hm
    exact Nat.pow_le_pow_right prime.pos hm
  next outside =>
    have ne : I.Nonempty := ⟨a,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
    obtain ⟨j,hj,mj⟩ := exists_max_image I (fun i => (r+i).factorization p) ne
    have b := band hr prime stop hj mj S sub
    have e : (∑ i ∈ S, g i) ≤ (∑ i ∈ S.erase j, g i) + g j := by
      by_cases t : j ∈ S
      · exact (sum_erase_add S g t).symm.le
      · rw [erase_eq_of_notMem t]
        omega
    have last : p^(g j) ≤ k := by
      have le := loss_le hr (valid j hj) p
      refine (Nat.pow_le_pow_right prime.pos (le.trans (Nat.sub_le _ _))).trans ?_
      have cmp := distance hr prime (maxo j hj)
      have not : j ≠ (J p).val := fun eq => outside (eq ▸ hj)
      have v := valid j hj
      rcases lt_or_gt_of_ne not with t|t
      · exact (Nat.le_of_dvd (by omega : 0 < (J p).val-j) cmp.1).trans (by omega)
      · exact (Nat.le_of_dvd (by omega : 0 < j-(J p).val) cmp.2).trans (by omega)
    refine (Nat.pow_le_pow_right prime.pos e).trans ?_
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right prime.pos b) last

end SunRank
end

-- SunRankProduct
section
open Finset SunLong SunStart
namespace SunRank

variable {k r a L : ℕ} {J : ℕ → Fin k}

theorem missing (I : Finset ℕ) (J : ℕ → Fin k) :
    (k.primesBelow.filter (fun p => (J p).val ∉ I)).card + (I ∩ occupied J).card ≤
      k.primeCounting' := by
  let inside := fun p => (J p).val ∈ I
  have sub : I ∩ occupied J ⊆ (k.primesBelow.filter inside).image (fun p => (J p).val) := by
    intro i hi
    obtain ⟨hm,h⟩ := mem_inter.mp hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hp,hm⟩)
  have bd := (card_le_card sub).trans card_image_le
  have e := card_filter_add_card_filter_not (s := k.primesBelow) inside
  rw [Nat.primesBelow_card_eq_primeCounting'] at e
  exact (Nat.add_le_add_left bd _).trans (by rw [Nat.add_comm];exact e.le)

theorem product (hr : 0 < r) (mx : Maxima r J) (pos : 0 < L) (stop : a+L ≤ k) :
    ∏ i ∈ Ico a (a+L) \ occupied J, loss k r i ≤
      E k L * k^(k.primeCounting' - (Ico a (a+L) ∩ occupied J).card) := by
  let I := Ico a (a+L)
  let S := I \ occupied J
  let W := ∏ i ∈ S, loss k r i
  let R := fun p : ℕ => p ^ (((L-1) / p^(k.factorization p)).factorial.factorization p)
  have hk : 0 < k := by omega
  have sub : S ⊆ range k := by
    intro i hi
    exact mem_range.mpr ((mem_Ico.mp (mem_sdiff.mp hi).1).2.trans_le stop)
  have hd : W ∣ (k-1).factorial :=
    (prod_dvd_prod_of_subset S (range k) (loss k r) sub).trans (all_losses k hr)
  have nz : W ≠ 0 := prod_ne_zero_iff.mpr (fun i hi => loss_ne r (mem_range.mp (sub hi)))
  have ps : W.primeFactors ⊆ k.primesBelow := by
    intro p hp
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
    have b := prime.dvd_factorial.mp (dvd.trans hd)
    exact Nat.mem_primesBelow.mpr ⟨by omega,prime⟩
  have eq : W = ∏ p ∈ k.primesBelow, p^W.factorization p := by
    refine (Nat.prod_primeFactors_pow_factorization nz).trans (Finset.prod_subset ps ?_)
    intro p _ out
    have hz : W.factorization p = 0 := Finsupp.notMem_support_iff.mp out
    rw [hz,pow_zero]
  have pr : W ≤ ∏ p ∈ k.primesBelow, R p * (if (J p).val ∈ I then 1 else k) := by
    apply le_trans eq.le
    exact prod_le_prod' (fun _ hp => prime_part hr hp mx pos stop)
  rw [prod_mul_distrib, prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const] at pr
  have left := missing I J
  exact pr.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk
    (Nat.le_sub_of_add_le left)))

end SunRank
end

-- SunRankCount
section
open Finset SunLong SunStart

namespace SunRank
variable {k r a L j D t : ℕ} {J : ℕ → Fin k}

theorem rank (hr : 0 < r) (mx : Maxima r J) (stop : a+L ≤ k)
    (abund : j + k.primeCounting' < L) (big : k ≤ t)
    (cut : E k L ≤ t^(L-k.primeCounting'-j)) (suff : D*t ≤ (k-1).factorial) :
    j < ((Ico a (a+L) \ occupied J).filter (fun i => D ≤ available k r i)).card := by
  let I := Ico a (a+L)
  let H := I ∩ occupied J
  let S := I \ occupied J
  let good := fun i => D ≤ available k r i
  let bad := S.filter (fun i => ¬good i)
  have pos : 0 < k := by omega
  have pt := pos.trans_le big
  have count : S.card + H.card = L := by
    rw [show S.card + H.card = I.card from card_sdiff_add_card_inter I (occupied J)]
    dsimp only [I]
    rw [Nat.card_Ico]
    omega
  have nb : H.card ≤ k.primeCounting' := le_trans (Nat.le_add_left _ _) (missing I J)
  have free : ∀ i ∈ S, i < k :=
    fun _ hi => (mem_Ico.mp (mem_sdiff.mp hi).1).2.trans_le stop
  have high : ∏ i ∈ S, loss k r i ≤ t^(S.card-j) := by
    have pt1 := product hr mx (by omega : 0 < L) stop
    have ex : L-k.primeCounting'-j+(k.primeCounting'-H.card) = S.card-j := by omega
    rw [← ex, pow_add]
    exact pt1.trans (Nat.mul_le_mul cut (Nat.pow_le_pow_left big _))
  change j < (S.filter good).card
  by_contra small
  have bec : (S.filter good).card + bad.card = S.card := card_filter_add_card_filter_not good
  have someBad : bad.Nonempty := card_pos.mp (by omega)
  have fail (i : ℕ) (hi : i ∈ bad) : t < loss k r i := by
    obtain ⟨u,v⟩ := mem_filter.mp hi
    have lt : available k r i < D := Nat.lt_of_not_le v
    have e : loss k r i * available k r i = (k-1).factorial :=
      Nat.div_mul_cancel (avail_dvd r (free i u))
    by_contra h
    have x := (Nat.mul_le_mul_right (available k r i) (Nat.le_of_not_lt h)).trans_lt
      (Nat.mul_lt_mul_of_pos_left lt pt)
    rw [e,mul_comm t D] at x
    exact x.not_ge suff
  have lt : t^bad.card < ∏ i ∈ bad, loss k r i := by
    rw [← prod_const]
    apply prod_lt_prod_of_nonempty (fun _ _ => pt) fail someBad
  have pn : 0 < ∏ i ∈ S, loss k r i :=
    prod_pos (fun i hi => Nat.pos_of_ne_zero (loss_ne r (free i hi)))
  have bd := Nat.le_of_dvd pn (prod_dvd_prod_of_subset bad S (loss k r) (filter_subset ..))
  exact lt.not_ge ((bd.trans high).trans (Nat.pow_le_pow_right pt (by omega)))

end SunRank
end

-- TailAPI
section
namespace SunTail

def Enough (k L s r : ℕ) (F : Finset ℕ) (D : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, j < s →
    j < ((Finset.range L \ F).filter (fun i => D j ≤ SunLong.available k r i)).card ∧
    j < ((Finset.Ico (k-L) k \ F).filter (fun i => D j ≤ SunLong.available k r i)).card

theorem enough_zero (k L r : ℕ) (F : Finset ℕ) (D : ℕ → ℕ) : Enough k L 0 r F D :=
  fun _ hj => False.elim (Nat.not_lt_zero _ hj)

end SunTail
end

-- SunRank
section
open Finset SunLong SunStart
namespace SunRank
variable {k r a L s : ℕ} {J : ℕ → Fin k} {D : ℕ → ℕ}

def Tests (k L s : ℕ) (D : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, j < s → D j ≤ (L-1).factorial*(k-L).factorial ∨
    ∃ t : ℕ, k ≤ t ∧ E k L ≤ t^(L-k.primeCounting'-j) ∧ D j*t ≤ (k-1).factorial

theorem one_end (hr : 0 < r) (mx : Maxima r J) (half : 2*L ≤ k)
    (wide : s + k.primeCounting' ≤ L) (tests : Tests k L s D)
    (ed : a = 0 ∨ a = k-L) (j : ℕ) (hj : j < s) :
    j < ((Ico a (a+L) \ occupied J).filter (fun i => D j ≤ available k r i)).card := by
  have stop : a+L ≤ k := by omega
  rcases tests j hj with low|⟨t,ht,he,hd⟩
  · let I := Ico a (a+L)
    let S := I \ occupied J
    have hc : S.card + (I ∩ occupied J).card = L := by
      rw [show S.card + (I ∩ occupied J).card = I.card from card_sdiff_add_card_inter I (occupied J)]
      dsimp only [I]
      rw [Nat.card_Ico]
      omega
    have nb : (I ∩ occupied J).card ≤ k.primeCounting' :=
      le_trans (Nat.le_add_left _ _) (missing I J)
    apply lt_of_lt_of_le (show j < S.card by omega)
    apply card_le_card
    intro i hi
    obtain ⟨l,u⟩ := mem_Ico.mp (mem_sdiff.mp hi).1
    refine mem_filter.mpr ⟨hi,low.trans ?_⟩
    let x : Fin k := ⟨i, by omega⟩
    have bound : SunBlock.cap x ≤ available k r i := by
      rw [avail_eq r x]
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.factorial_pos _))
        (SunDefects.cap_dvd x)
    apply le_trans _ bound
    change _ ≤ i.factorial*(k-1-i).factorial
    rw [show k-L = k-1-(L-1) by omega]
    rcases ed with h|h
    · exact opposite_bound (by omega) (by omega)
    · have b := opposite_bound (n := k-1) (h := k-1-i) (i := L-1) (by omega) (by omega)
      rw [show k-1-(k-1-i) = i by omega,Nat.mul_comm (k-1-i).factorial] at b
      exact b
  · exact rank hr mx stop (by omega) ht he hd

theorem enough (hr : 0 < r) (mx : Maxima r J) (half : 2*L ≤ k)
    (wide : s + k.primeCounting' ≤ L) (tests : Tests k L s D) :
    SunTail.Enough k L s r (occupied J) D := by
  intro j hj
  have a := one_end hr mx half wide tests (a := 0) (Or.inl rfl) j hj
  have b := one_end hr mx half wide tests (a := k-L) (Or.inr rfl) j hj
  rw [Nat.zero_add,Nat.Ico_zero_eq_range] at a
  rw [Nat.sub_add_cancel (by omega : L ≤ k)] at b
  exact ⟨a,b⟩
end SunRank
end

-- SunFold
section
namespace SunTail
open Finset

def multiple : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.lcm (n+1) (multiple n)

theorem multiple_eq (n : ℕ) : multiple n = (Icc 1 n).lcm id := by
  induction n with
  | zero => simp [multiple]
  | succ n ih =>
    have e : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_insert,mem_Icc]
      omega
    rw [multiple,ih,e,Finset.lcm_insert]
    rfl

theorem multiple_div {i n : ℕ} (h : 0 < i) (hi : i ≤ n) : i ∣ multiple n := by
  rw [multiple_eq]
  exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨h,hi⟩)

def modulus (k : ℕ) := Nat.gcd (k-1).factorial (k.factorial / multiple (k/2))

theorem modulus_eq (k : ℕ) : modulus k = SunExact.G k := by
  rw [modulus,multiple_eq]
  rfl

def tax (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => tax k n * ((n+1) / Nat.gcd (n+1) k)

theorem tax_eq (k n : ℕ) : tax k n = ∏ d ∈ Icc 1 n, d / d.gcd k := by
  induction n with
  | zero => simp [tax]
  | succ n ih => rw [prod_Icc_succ_top (by omega : 1 ≤ n+1),tax,ih]

theorem tax_ne (k n : ℕ) : tax k n ≠ 0 := by
  rw [tax_eq]
  apply prod_ne_zero_iff.mpr
  intro d hd
  have pos : 0 < d := (mem_Icc.mp hd).1
  exact (Nat.div_pos (Nat.le_of_dvd pos (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ pos)).ne'

theorem tax_bound {k : ℕ} (hk : 0 < k) (L : ℕ) :
    SunRank.E k L ≤ tax k (L-1) := by
  have ht := Nat.pos_of_ne_zero (tax_ne k (L-1))
  apply Nat.le_of_dvd ht
  apply dvd_trans _ (SunStart.partial_prod k.primesBelow ht)
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  apply pow_dvd_pow
  rw [tax_eq]
  have nn (d : ℕ) (hd : d ∈ Icc 1 (L-1)) : d / d.gcd k ≠ 0 := by
    have pos : 0 < d := (mem_Icc.mp hd).1
    exact (Nat.div_pos (Nat.le_of_dvd pos (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ pos)).ne'
  rw [Nat.factorization_prod_apply nn,← SunRank.strip (Nat.prime_of_mem_primesBelow hp)]
  apply sum_le_sum
  intro i hi
  have pos : 0 < i := (mem_Icc.mp hi).1
  rw [Nat.factorization_div (Nat.gcd_dvd_left i k),Finsupp.tsub_apply,
    Nat.factorization_gcd pos.ne' hk.ne',Finsupp.inf_apply]
  omega

theorem charge_le {k l w u : ℕ} (w2 : 2^w ∣ (k-1).factorial)
    (up : (k-1).factorial < (u+1)*(u+1)) :
    SunLong.charge k l + k.primeCounting' * Nat.sqrt (k-1).factorial ≤
      max ((SunLong.index k l).factorial * (k-1-SunLong.index k l).factorial)
        ((k-1).factorial / 2^w) + census k * u := by
  have v := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp w2
  exact Nat.add_le_add (max_le_max le_rfl (Nat.div_le_div_left
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) v) (by positivity)))
    (Nat.mul_le_mul (census_ok k) (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr up)))

end SunTail
end

-- TailScalar
section
namespace SunTail

def Net (k G X U V : ℕ) : Prop :=
  ∀ D : ℕ, G ∣ D → D ∣ (k-1).factorial →
    ∃ W : ℕ, SunNets.Cover X V W D ∧ ∀ A : ℕ, A*U ≤ D → X*A ≤ W

def Step (k s g i A X V f : ℕ) : Prop :=
  0 < X ∧ 2 ≤ f ∧ 2*X ≤ (f-1)*A ∧
  if i < s then
    32*V ≤ A ∧ 60*(f-1) ≤ X ∧
      (if i+1 < s then 10 ≤ f else 4*k ≤ g*f)
  else
    f = 2 ∧ 16*V ≤ A ∧ 16*k ≤ X*(g+2*(i-s))

inductive Scalar (k G T s g J : ℕ) (D : ℕ → ℕ) : ℕ → ℕ → Prop
  | done {i A : ℕ} (cap : 2*k*A+2 ≤ T) : Scalar k G T s g J D i A
  | step {i A X U V f : ℕ} (room : i < s+J) (net : Net k G X U V)
      (legal : Step k s g i A X V f) (fits : A*U ≤ D i)
      (tail : Scalar k G T s g J D (i+1) (f*A/X)) : Scalar k G T s g J D i A

def Radices (k G z : ℕ) : ℕ → List ℕ → Prop
  | P, [] => 2 ≤ z ∧ z < k ∧ ∀ a : ℕ, 0 < a → a ≤ z → a*P ∣ G
  | P, b::bs => 2 ≤ b ∧ (∀ a : ℕ, 0 < a → a < 2*b → a*P ∣ G) ∧
      Radices k G z (b*P) bs

theorem net_strengthen {k G G' X U V : ℕ} (h : Net k G X U V) (div : G ∣ G') :
    Net k G' X U V := fun D g => h D (div.trans g)

end SunTail
end

-- SunGuards
section
namespace SunTail

def radixCheck (k G z : ℕ) : ℕ → List ℕ → Bool
  | P, [] => decide (2 ≤ z ∧ z < k ∧ multiple z * P ∣ G)
  | P, b::bs => decide (2 ≤ b ∧ multiple (2*b-1)*P ∣ G) && radixCheck k G z (b*P) bs

theorem radix_ok {k G z P : ℕ} {bs : List ℕ}
    (h : radixCheck k G z P bs = true) : Radices k G z P bs := by
  induction bs generalizing P with
  | nil =>
    simp only [radixCheck,decide_eq_true_eq] at h
    exact ⟨h.1,h.2.1,fun _ a b => (mul_dvd_mul (multiple_div a b) (dvd_refl P)).trans h.2.2⟩
  | cons b bs ih =>
    simp only [radixCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [Radices]
    exact ⟨h.1.1,fun i a c => (mul_dvd_mul
      (multiple_div a (by omega : i ≤ 2*b-1)) (dvd_refl P)).trans h.1.2,ih h.2⟩

def caps (cs : List ℕ) (B i : ℕ) : ℕ := cs.getD i B

def rankCheck (k L pi : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, D::ds =>
    let M := (k-1).factorial
    let t := M / D
    decide (D ≤ (L-1).factorial * (k-L).factorial ∨
      k ≤ t ∧ tax k (L-1) ≤ t^(L-pi-j) ∧ D*t ≤ M) &&
      rankCheck k L pi (j+1) ds

theorem rank_ok {k L pi j : ℕ} {cs : List ℕ} (hk : 0 < k) (B : ℕ) (hn : k.primeCounting' ≤ pi)
    (h : rankCheck k L pi j cs = true) :
    ∀ i, i < cs.length → caps cs B i ≤ (L-1).factorial*(k-L).factorial ∨
      ∃ t : ℕ, k ≤ t ∧ SunRank.E k L ≤ t^(L-k.primeCounting'-(j+i)) ∧
        caps cs B i * t ≤ (k-1).factorial := by
  induction cs generalizing j with
  | nil => simp
  | cons C cs ih =>
    simp only [rankCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    intro i hi
    cases i with
    | zero =>
      rcases h.1 with low | ⟨big,cut,dv⟩
      · exact Or.inl low
      · exact Or.inr ⟨_,big,(tax_bound hk L).trans (cut.trans
          (Nat.pow_le_pow_right (hk.trans_le big) (by omega))),dv⟩
    | succ i =>
      rw [show j+(i+1) = j+1+i by omega]
      have le : i < cs.length := Nat.lt_of_succ_lt_succ hi
      simpa only [caps,List.getD_cons_succ] using ih h.2 i le

theorem cap_tests {k L : ℕ} {cs : List ℕ} (B : ℕ) (hk : 0 < k)
    (h : rankCheck k L (census k) 0 cs = true) :
    SunRank.Tests k L cs.length (caps cs B) := by
  simpa only [SunRank.Tests,Nat.zero_add] using rank_ok hk B (census_ok k) h

theorem cap_after {cs : List ℕ} {i : ℕ} (B : ℕ) (h : cs.length ≤ i) :
    caps cs B i = B := by
  simp only [caps,List.getD,List.getElem?_eq_none h,Option.getD_none]

end SunTail
end

-- SunCycle
section
namespace SunCycle
open SunNets SunTail

variable {X U V B D W k t G : ℕ}

structure Base (X U V B : ℕ) : Prop where
  hx : 0 < X
  hu : 0 < U
  hv : 0 < V
  room : B ≤ (2*V)*U
  net : Cover X V (X*(V*2)) B

theorem Base.lift (c : Base X U V B) (kt : k ≤ 2^t)
    (g : B*2^t ∣ G) (gd : G ∣ D) (dm : D ∣ (k-1).factorial) :
    ∃ W, Cover X V W D ∧ X*D ≤ W*U := by
  obtain ⟨m,rfl⟩ := g.trans gd
  have hm : 0 < m := Nat.pos_of_ne_zero (by
    intro z
    rw [z,Nat.mul_zero] at dm
    exact Nat.lt_irrefl _ (Nat.pos_of_dvd_of_pos dm (Nat.factorial_pos _)))
  have smooth : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^t := by
    intro p hp h
    have fd : p ∣ (k-1).factorial := (h.trans (Nat.dvd_mul_left _ _)).trans dm
    exact ((hp.dvd_factorial.mp fd).trans (Nat.sub_le _ _)).trans kt
  refine ⟨_,cyclic (t:=t) c.hx c.net le_rfl hm smooth,?_⟩
  exact (Nat.mul_le_mul_left X (Nat.mul_le_mul_right m
    (Nat.mul_le_mul_right (2^t) c.room))).trans (by exact (show
    X*((2*V*U)*2^t*m) = X*(V*2)*2^t*m*U by ac_rfl).le)

theorem Base.direct (c : Base X U V B) (kt : k ≤ 2^t) (g : B*2^t ∣ G) :
    Net k G X U V := by
  intro D gd dm
  obtain ⟨w,cover,room⟩ := c.lift kt g gd dm
  refine ⟨w,cover,?_⟩
  intro A h
  apply Nat.le_of_mul_le_mul_right _ c.hu
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left X h).trans room

theorem Base.reflected (c : Base X U V B) (kt : k ≤ 2^t) (g : B*2^t ∣ G) :
    Net k G X V (2*U) := by
  intro D gd dm
  obtain ⟨w,cover,room⟩ := c.lift kt g gd dm
  refine ⟨X*(D/V),?_,fun _ h => Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le c.hv).mpr h)⟩
  intro n q hq lo hi
  have hd : 0 < D := Nat.pos_of_dvd_of_pos dm (Nat.factorial_pos _)
  have hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide) c.hu) hq) lo
  apply reciprocal cover c.hx hd hn
  · have bound : X+1 ≤ 2*X := by have := c.hx; omega
    calc
      _ ≤ (2*X)*D*q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bound)
      _ = 2*(X*D)*q := by ac_rfl
      _ ≤ 2*(w*U)*q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ room)
      _ = w*(2*U*q) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ lo
  · calc
      _ ≤ V*(X*(D/V)*q) := Nat.mul_le_mul_left _ hi
      _ = X*(D/V*V)*q := by ac_rfl
      _ ≤ X*D*q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ X))

end SunCycle
end

-- SunCycles
section

end

-- SunTokens
section
namespace SunTail

structure Token where
  X : ℕ
  U : ℕ
  V : ℕ
  B : ℕ

def token : ℕ → Token
  | 0 => ⟨12239,7557839575607524898154147188,536870912,8115168451412209692269448234270720000⟩
  | 1 => ⟨20537,1668613932276986016475590938,4294967296,14333284537559227508423960517672960000⟩
  | 2 => ⟨212497,202717054428064000855051,576460752303423488,233716851400671639137360109146996736000000⟩
  | 3 => ⟨29181,7557839575607524898154147188,34359738368,519370780890381420305244686993326080000⟩
  | 4 => ⟨6577,7557839575607524898154147188,67108864,1014396056426526211533681029283840000⟩
  | 5 => ⟨76541,5071080120493042583023606419540,17592186044416,178422769851706222916581411781817139200000000⟩
  | _ => ⟨781,7557839575607524898154147188,131072,1981242297708059006901720760320000⟩

def RowsValid : Prop := ∀ c, SunCycle.Base (token c).X (token c).U (token c).V (token c).B
def tile (c : ℕ) : Token :=
  let r := token (c/2)
  if c%2 = 0 then r else ⟨r.X,r.V,2*r.U,r.B⟩

theorem tile_ok (valid : RowsValid) {k G c t : ℕ} (kt : k ≤ 2^t) (dv : (tile c).B * 2^t ∣ G) :
    Net k G (tile c).X (tile c).U (tile c).V := by
  have h := valid (c/2)
  by_cases b : c%2 = 0 <;> simp only [tile,b,↓reduceIte] at dv ⊢
  · exact h.direct kt dv
  · exact h.reflected kt dv

end SunTail
end

-- SunPaths
section
namespace SunTail

instance stepDec (k s g i A X V f : ℕ) : Decidable (Step k s g i A X V f) := by
  unfold Step
  by_cases a : i < s
  · rw [if_pos a]
    by_cases b : i+1 < s
    · rw [if_pos b]; infer_instance
    · rw [if_neg b]; infer_instance
  · rw [if_neg a]
    infer_instance

def shrink (k s g i : ℕ) : ℕ :=
  if i < s then (if i+1 < s then 10 else (4*k+g-1)/g) else 2

def path (k G T s g J t : ℕ) (D : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, A => decide (2*k*A+2 ≤ T)
  | n+1, c, i, A =>
    let f := shrink k s g i
    let R := tile (c%16)
    decide (i < s+J ∧ R.B * 2^t ∣ G ∧ Step k s g i A R.X R.V f ∧ A*R.U ≤ D i) &&
      path k G T s g J t D n (c/16) (i+1) (f*A/R.X)

theorem path_ok (valid : RowsValid) {k G T s g J t n c i A : ℕ} {D : ℕ → ℕ} (kt : k ≤ 2^t)
    (h : path k G T s g J t D n c i A = true) :
    Scalar k G T s g J D i A := by
  induction n generalizing c i A with
  | zero =>
    simp only [path,decide_eq_true_eq] at h
    exact Scalar.done h
  | succ n ih =>
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨room,dv,leg,fit⟩,ok⟩ := h
    exact Scalar.step room (tile_ok valid kt dv) leg fit (ih ok)

def routes (k G T s g J t S : ℕ) (D : ℕ → ℕ) : List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => true
  | _::_, [] => false
  | d::ds, row::rest =>
    path k G T s g J t D row.1 row.2 0 (S/d) && routes k G T s g J t S D ds rest

theorem routes_ok (valid : RowsValid) {k G T s g J t S : ℕ} {D : ℕ → ℕ} {ds : List ℕ} {rows : List (ℕ × ℕ)}
    (kt : k ≤ 2^t) (h : routes k G T s g J t S D ds rows = true) :
    ∀ d : ℕ, d ∈ ds → Scalar k G T s g J D 0 (S/d) := by
  induction ds generalizing rows with
  | nil => simp
  | cons d ds ih =>
    cases rows with
    | nil => simp [routes] at h
    | cons x xs =>
      simp only [routes,Bool.and_eq_true] at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hm
      · exact path_ok valid kt h.1
      · exact ih h.2 y hm

end SunTail
end

-- LongAdjacent
section
namespace SunLong

open Finset SunDigits SunTotals

variable {k l : ℕ}

set_option maxHeartbeats 650000 in
def span : List ℕ → List ℕ
  | [] => []
  | i::xs => i::(i+1)::span xs

set_option maxHeartbeats 650000 in
theorem span_length (xs : List ℕ) : (span xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [span,List.length_cons,List.length_cons,List.length_cons,ih]
    omega

set_option maxHeartbeats 650000 in
theorem span_append (xs ys : List ℕ) : span (xs++ys) = span xs ++ span ys := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.cons_append,span,ih]

set_option maxHeartbeats 650000 in
theorem vacant (F : Finset ℕ) (u v : ℕ) (h : 2*F.card+1 < v-u) :
    ∃ i : ℕ, u ≤ i ∧ i+1 < v ∧ i ∉ F ∧ i+1 ∉ F := by
  let P := F.image (fun i => i-1)
  have a : P.card ≤ F.card := card_image_le
  have b := card_union_le F P
  have c : (F ∪ P).card < (Ico u (v-1)).card := by rw [Nat.card_Ico]; omega
  obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card c
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  refine ⟨i,lo,by omega,fun d => out (mem_union_left _ d),?_⟩
  intro d
  exact out (mem_union_right _ (mem_image.mpr ⟨i+1,d,by simp⟩))

set_option maxHeartbeats 650000 in
theorem disjoint_starts (F : Finset ℕ) (u v m : ℕ) (h : 2*(F.card+2*m)+1 < v-u) :
    ∃ xs : List ℕ, xs.length=m ∧ (span xs).Nodup ∧
      ∀ i ∈ span xs, u ≤ i ∧ i < v ∧ i ∉ F := by
  induction m with
  | zero => exact ⟨[],rfl,List.nodup_nil,by simp [span]⟩
  | succ m ih =>
    obtain ⟨xs,len,ndp,allowed⟩ := ih (by omega)
    have a := List.toFinset_card_le (span xs)
    rw [span_length,len] at a
    have b := card_union_le F (span xs).toFinset
    obtain ⟨i,lo,hi,f,g⟩ := vacant (F ∪ (span xs).toFinset) u v (by omega)
    simp only [mem_union,List.mem_toFinset,not_or] at f g
    refine ⟨i::xs,by simp only [List.length_cons,len],?_,?_⟩
    · rw [span,List.nodup_cons,List.nodup_cons]
      refine ⟨?_,g.2,ndp⟩
      intro d
      rcases List.mem_cons.mp d with a|a
      · omega
      · exact f.2 a
    · intro j hj
      simp only [span,List.mem_cons] at hj
      rcases hj with rfl|rfl|mem
      · exact ⟨lo,by omega,f.1⟩
      · exact ⟨by omega,hi,g.1⟩
      · exact allowed j mem

set_option maxHeartbeats 650000 in
theorem Scale.make_digits (h : Scale k l) (xs : List ℕ) (j : ℕ)
    (pos : 0 < xs.length) (total : j + xs.length = nd k l)
    (hi : ∀ i ∈ span xs, i < k) :
    ∃ ds : List Digit, ∃ z : ℕ,
      Ready k (common k) (radix l) z (radix l ^ j) ds ∧
      width ds * radix l = radix l ^ xs.length ∧
      (digitsAt (common k) (radix l) z (radix l ^ j) ds).map Slot.site = span xs := by
  induction xs generalizing j with
  | nil => simp at pos
  | cons i xs ih =>
    obtain ⟨lo,_,bound⟩ := h.radix_size
    have site := hi (i+1) (by simp [span])
    have div (a : ℕ) (ha : 0 < a) (hb : a < 2*radix l) :
        a * radix l ^ j ∣ common k := h.digit (by omega) ha hb
    by_cases tail : xs = []
    · subst xs
      exact ⟨[],i,⟨lo,bound,site.le,fun a ha hb => div a ha (by omega)⟩,
        by simp [width],rfl⟩
    · have live : 0 < xs.length := by
        by_contra hp
        exact tail (List.length_eq_zero_iff.mp (by omega))
      rw [List.length_cons] at total
      obtain ⟨ds,z,ready,size,sites⟩ := ih (j+1) live (by omega)
        (fun a ha => hi a (by simp only [span,List.mem_cons]; exact Or.inr (Or.inr ha)))
      rw [pow_succ'] at ready sites
      refine ⟨(radix l,i)::ds,z,⟨lo,site.le,div,ready⟩,?_,?_⟩
      · rw [width,List.length_cons,pow_succ',Nat.mul_assoc,size]
      · simp only [digitsAt,List.map_cons,sites,span]

set_option maxHeartbeats 650000 in
def digitSlots (k l z : ℕ) (ds : List Digit) :=
  digitsAt (common k) (radix l) z 1 ds

set_option maxHeartbeats 650000 in
def digitSites (k l z : ℕ) (ds : List Digit) :=
  (digitSlots k l z ds).map Slot.site

set_option maxHeartbeats 650000 in
structure Reserved (k l : ℕ) (F : Finset ℕ) where
  ds : List Digit
  z : ℕ
  ready : Ready k (common k) (radix l) z 1 ds
  size : period k l = width ds * radix l
  unique : (digitSites k l z ds).Nodup
  free : ∀ i ∈ digitSites k l z ds, i < k ∧ i ∉ F
  P : Finset ℕ
  Q : Finset ℕ
  left_count : P.card ≤ nd k l + 1
  right_count : Q.card ≤ nd k l + 1
  left : ∀ i ∈ digitSites k l z ds, i < k/2 → i ∈ P
  right : ∀ i ∈ digitSites k l z ds, k/2 ≤ i → i ∈ Q

set_option maxHeartbeats 650000 in
theorem Scale.has_reserved (h : Scale k l) (F : Finset ℕ) (hf : 25*F.card ≤ 4*k) :
    Nonempty (Reserved k l F) := by
  have a := (h.free F.card hf).1
  obtain ⟨xs,ax,nx,fx⟩ := disjoint_starts F 0 (k/2) ((nd k l+1)/2) (by omega)
  obtain ⟨ys,ay,ny,fy⟩ := disjoint_starts F (k/2) k (nd k l/2) (by omega)
  have len : (xs++ys).length = nd k l := by rw [List.length_append]; omega
  have fs (i) (hi : i ∈ span (xs++ys)) : i < k ∧ i ∉ F := by
    rw [span_append,List.mem_append] at hi
    rcases hi with u|u
    · obtain ⟨_,b,c⟩ := fx i u
      exact ⟨by omega,c⟩
    · exact (fy i u).2
  obtain ⟨ds,z,ready,size,sites⟩ := h.make_digits (xs++ys) 0
    (len.symm ▸ h.count.1) (by omega) (fun i u => (fs i u).1)
  rw [len] at size
  rw [pow_zero] at ready sites
  change digitSites k l z ds = span (xs++ys) at sites
  refine ⟨⟨ds,z,ready,size.symm,?_,sites.symm ▸ fs,(span xs).toFinset,(span ys).toFinset,
    ?_,?_,?_,?_⟩⟩
  · rw [sites,span_append,List.nodup_append]
    refine ⟨nx,ny,?_⟩
    intro x hx y hy
    have l₁ := (fx x hx).2.1
    have l₂ := (fy y hy).1
    omega
  · have e := List.toFinset_card_le (span xs)
    rw [span_length,ax] at e
    omega
  · have e := List.toFinset_card_le (span ys)
    rw [span_length,ay] at e
    omega
  · intro i hi lo
    rw [sites,span_append,List.mem_append] at hi
    exact List.mem_toFinset.mpr (hi.resolve_right (fun e => lo.not_ge (fy i e).1))
  · intro i hi lo
    rw [sites,span_append,List.mem_append] at hi
    exact List.mem_toFinset.mpr (hi.resolve_left (fun e => lo.not_gt (fx i e).2.1))

end SunLong
end

-- LongEdges
section
namespace SunLong

open Finset

variable {k l r : ℕ} {F P Q : Finset ℕ}

set_option maxHeartbeats 600000 in
def Safe (r : ℕ) (d : Reserved k l F) (i : ℕ) :=
  i < k ∧ i ∉ F ∧ i ∉ digitSites k l d.z d.ds ∧ i ∉ expensive k l r

set_option maxHeartbeats 600000 in
structure Sides (r : ℕ) (d : Reserved k l F) (P Q : Finset ℕ) : Prop where
  low : ∀ i ∈ P, Safe r d i ∧ 100*i ≤ 49*k
  high : ∀ i ∈ Q, Safe r d i ∧ 51*k ≤ 100*i

set_option maxHeartbeats 600000 in
theorem Sides.reduce {d : Reserved k l F} (s : Sides r d P Q) (i j : ℕ) :
    Sides r d (P.erase i) (Q.erase j) :=
  ⟨fun x hx => s.low x (mem_of_mem_erase hx),
   fun y hy => s.high y (mem_of_mem_erase hy)⟩

set_option maxHeartbeats 600000 in
theorem Scale.has_sides (h : Scale k l) (hr : 0 < r) (hf : 25*F.card ≤ 4*k)
    (d : Reserved k l F) :
    ∃ P Q : Finset ℕ, reserve k ≤ P.card ∧ reserve k ≤ Q.card ∧ Sides r d P Q := by
  let B := F ∪ expensive k l r
  let P := range (edge k) \ (B ∪ d.P)
  let Q := Ico (k-edge k) k \ (B ∪ d.Q)
  have n := h.few hr
  have v := (h.free F.card hf).2
  have b : B.card ≤ F.card + k/42 := (card_union_le ..).trans (Nat.add_le_add_left n _)
  have bound {E : Finset ℕ} (e : E.card ≤ nd k l+1) :
      (B ∪ E).card + reserve k ≤ edge k := by
    have w := card_union_le B E
    omega
  have small : edge k ≤ k/2 := by unfold edge; omega
  refine ⟨P,Q,?_,?_,⟨?_,?_⟩⟩
  · refine le_trans ?_ (le_card_sdiff ..)
    rw [card_range]
    have z := bound d.left_count
    omega
  · refine le_trans ?_ (le_card_sdiff ..)
    rw [Nat.card_Ico]
    have z := bound d.right_count
    omega
  · intro i hi
    simp only [P,B,mem_sdiff,mem_range,mem_union,not_or] at hi
    obtain ⟨a,⟨c,e⟩,f⟩ := hi
    have a' : i < k/2 := a.trans_le small
    refine ⟨⟨by omega,c,fun g => f (d.left i g a'),e⟩,?_⟩
    unfold edge at a
    omega
  · intro i hi
    simp only [Q,B,mem_sdiff,mem_Ico,mem_union,not_or] at hi
    obtain ⟨⟨a,t⟩,⟨c,e⟩,f⟩ := hi
    have a' : k/2 ≤ i := by omega
    refine ⟨⟨t,c,fun g => f (d.right i g a'),e⟩,?_⟩
    unfold edge at a
    omega

end SunLong
end

-- LongGeometry
section
namespace SunLong
open SunSchedule SunNets

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def region (k A : ℕ) : Region := ⟨A,(k:ℚ)/2,(k:ℚ)/200⟩
set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def nextCap (X A : ℕ) := 128*A/X
set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def residual (X A : ℕ) : ℚ := 127*(A:ℚ)/X
set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def pairAt (k A p q X V W₁ W₂ D₁ D₂ : ℕ) : Pair :=
  ⟨p,q,X,V,W₁,W₂,D₁,D₂,128,residual X A,(k:ℚ)/2,region k (nextCap X A)⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem shares {k gap d V A ρ : ℚ} (k0 : 0 ≤ k) (a0 : 0 ≤ A)
    (v0 : 0 ≤ V) (r0 : 0 ≤ ρ) (low : k/100 ≤ gap) (high : gap ≤ k/2)
    (wide : d ≤ k) (rv : 1000*ρ ≤ A) (av : 1000*V ≤ A) :
    d*V ≤ (gap - k/200)*(A/2)-gap*ρ := by
  have a := mul_le_mul_of_nonneg_right low a0
  have b := mul_le_mul_of_nonneg_right high r0
  have c := mul_le_mul_of_nonneg_right wide v0
  have e := mul_le_mul_of_nonneg_left rv k0
  have f := mul_le_mul_of_nonneg_left av k0
  linarith only [a,b,c,e,f,mul_nonneg k0 a0]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem residual_ok {X A V : ℕ} (hx : 127000 ≤ X) (lo : X ≤ V) (am : 1000*V ≤ A) :
    2 ≤ residual X A ∧ (X:ℚ) * residual X A = (128-1)*(A:ℚ) ∧
    1000*residual X A ≤ (A:ℚ) := by
  have xp : 0 < (X:ℚ) := by exact_mod_cast (show 0 < X by omega)
  have res : 2 ≤ residual X A := by
    apply (le_div_iff₀ xp).mpr
    exact_mod_cast (show 2*X ≤ 127*A by omega)
  have eq : (X:ℚ) * residual X A = (128-1)*(A:ℚ) := by
    unfold residual
    field_simp
    ring
  refine ⟨res,eq,?_⟩
  have size : (127000:ℚ) ≤ X := by exact_mod_cast hx
  have d := mul_le_mul_of_nonneg_right size (show 0 ≤ residual X A by linarith only [res])
  linarith only [eq,d]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem legal {k A p q X V W₁ W₂ D₁ D₂ : ℕ}
    (hk : 0 < k) (xp : 127000 ≤ X) (xv : X ≤ V) (av : 1000*V ≤ A)
    (pl : 100*p ≤ 49*k) (qr : 51*k ≤ 100*q) (qk : q < k)
    (net₁ : Cover X V W₁ D₁) (net₂ : Cover X V W₂ D₂)
    (w₁ : X*A ≤ W₁) (w₂ : X*A ≤ W₂) :
    Legal (region k A) (pairAt k A p q X V W₁ W₂ D₁ D₂) := by
  obtain ⟨res,goal,rv⟩ := residual_ok xp xv av
  have a0 : (0:ℚ) ≤ A := Nat.cast_nonneg _
  have k0 : (0:ℚ) ≤ k := Nat.cast_nonneg _
  have v0 : (0:ℚ) ≤ V := Nat.cast_nonneg _
  have p0 : (0:ℚ) ≤ p := Nat.cast_nonneg _
  have p1 : 100*(p:ℚ) ≤ 49*(k:ℚ) := by exact_mod_cast pl
  have q1 : 51*(k:ℚ) ≤ 100*(q:ℚ) := by exact_mod_cast qr
  have q2 : (q:ℚ) ≤ k := by exact_mod_cast qk.le
  have r0 : 0 ≤ residual X A := by linarith only [res]
  have av' : 1000*(V:ℚ) ≤ A := by exact_mod_cast av
  have wide : (q:ℚ)-p ≤ k := by linarith only [q2,p0]
  have xpos : 0 < X := by omega
  have low : nextCap X A * X ≤ 128*A := Nat.div_mul_le_self .. 
  have high : 128*A < (nextCap X A+1)*X := (Nat.div_lt_iff_lt_mul xpos).mp (Nat.lt_succ_self _)
  refine ⟨xpos,by norm_num [pairAt],res,goal,?_,?_,(show p < q by omega),?_,?_,?_,?_,?_,?_,?_,
    net₁,net₂,?_,?_⟩
  · simp only [pairAt,region]
    exact_mod_cast low
  · simp only [pairAt,region]
    exact_mod_cast high
  · simp only [pairAt,region]
    exact abs_le.mpr ⟨by linarith only [p0],by linarith only [p1,k0]⟩
  · simp only [pairAt,region]
    exact abs_le.mpr ⟨by linarith only [q1,k0],by linarith only [q2]⟩
  · simp only [pairAt,region]
    linarith only [k0]
  · simp only [pairAt,region]
    linarith only [k0,p1]
  · simp only [pairAt,region]
    linarith only [k0,q1]
  · simp only [pairAt,region]
    rw [sub_right_comm ((k:ℚ)/2)]
    exact shares k0 a0 v0 r0 (by linarith only [p1]) (by linarith only [p0]) wide rv av'
  · simp only [pairAt,region]
    exact shares k0 a0 v0 r0 (by linarith only [q1]) (by linarith only [q2]) wide rv av'
  · simp only [pairAt,region]
    exact_mod_cast w₁
  · simp only [pairAt,region]
    exact_mod_cast w₂

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem terminal {k T A : ℕ} (a : 2*k*A+2 ≤ T) : Valid k T (region k A) [] := by
  have k0 : (0:ℚ) ≤ k := Nat.cast_nonneg _
  exact ⟨a,by simp only [region]; linarith only [k0],by simp only [region]; linarith only [k0]⟩

end SunLong
end

-- LongPlan
section
namespace SunLong
open Finset SunSchedule SunTotals

variable {k l A r : ℕ} {F P Q : Finset ℕ}

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
def ordinary : List Pair → List Slot
  | [] => []
  | b::bs => ⟨b.p,b.D₁,1⟩ :: ⟨b.q,b.D₂,1⟩ :: ordinary bs

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
theorem layout_split (d : Reserved k l F) (ms : List Pair) :
    layout (common k) (radix l) d.z d.ds ms =
      ordinary ms ++ digitSlots k l d.z d.ds := by
  induction ms with
  | nil => rfl
  | cons b bs ih => simp only [layout,ordinary,ih,List.cons_append]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
theorem Scale.nonterminal (h : Scale k l) (g : Net k l)
    (live : ¬2*k*A+2 ≤ period k l) : 1000*g.V ≤ A := by
  have a := h.hk
  have b := h.time_lower (g.order.trans g.upper)
  by_contra small
  have e : A+1 ≤ 1000*g.V := by omega
  have h₁ := Nat.mul_le_mul_left (2*k) e
  rw [Nat.mul_add,Nat.mul_one,show 2*k*(1000*g.V) = 2000*k*g.V by ring] at h₁
  omega

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
theorem Scale.shrunk (h : Scale k l) (A : ℕ) :
    nextCap (precision l) A * delay l ≤ A ∧ nextCap (precision l) A ≤ A := by
  have lo := h.shrink.1
  have e : nextCap (precision l) A * precision l ≤ 128*A := Nat.div_mul_le_self ..
  have reduced : nextCap (precision l) A * delay l ≤ A := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 128)
    rw [Nat.mul_left_comm,lo]
    exact e
  have pos : 1 ≤ delay l := Nat.pow_pos (by decide)
  exact ⟨reduced,(Nat.mul_one _).symm.le.trans ((Nat.mul_le_mul_left _ pos).trans reduced)⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
structure Chosen (k l r A : ℕ) (P Q : Finset ℕ) where
  ms : List Pair
  valid : Valid k (period k l) (region k A) ms
  unique : ((ordinary ms).map Slot.site).Nodup
  used : ∀ z ∈ ordinary ms, (z.site ∈ P ∨ z.site ∈ Q) ∧
    z.modulus = available k r z.site

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
theorem Sides.separate {d : Reserved k l F} (s : Sides r d P Q) (hk : 0 < k)
    {p q : ℕ} (hp : p ∈ P) (hq : q ∈ Q) :
    p < q ∧ p ∉ Q ∧ q ∉ P := by
  have a := (s.low p hp).2
  have b := (s.high q hq).2
  exact ⟨by omega,fun h => by have c := (s.high p h).2; omega,
    fun h => by have c := (s.low q h).2; omega⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
theorem Chosen.avoids {p q : ℕ} (m : Chosen k l r A (P.erase p) (Q.erase q))
    (left : p ∉ Q) (right : q ∉ P) (i : ℕ) (hi : i ∈ (ordinary m.ms).map Slot.site) :
    i ≠ p ∧ i ≠ q := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
  rcases (m.used z hz).1 with he|he
  · obtain ⟨a,b⟩ := mem_erase.mp he
    exact ⟨a,fun e => right (e ▸ b)⟩
  · obtain ⟨a,b⟩ := mem_erase.mp he
    exact ⟨fun e => left (e ▸ b),a⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
theorem Scale.run (h : Scale k l) (g : Net k l) {d : Reserved k l F}
    (n : ℕ) (pcount : n ≤ P.card) (qcount : n ≤ Q.card) (s : Sides r d P Q)
    (starMax : A ≤ star k l) (budget : A < delay l ^ n) :
    Nonempty (Chosen k l r A P Q) := by
  have large := h.hk
  have enough := h.shrink.2
  induction n generalizing P Q A with
  | zero =>
    have z : A = 0 := by rw [pow_zero] at budget; omega
    have stop : 2*k*A+2 ≤ period k l := by
      by_contra live
      have av := h.nonterminal g live
      have lo := g.lower
      omega
    exact ⟨⟨[],terminal stop,List.nodup_nil,by simp [ordinary]⟩⟩
  | succ n ih =>
    by_cases stop : 2*k*A+2 ≤ period k l
    · exact ⟨⟨[],terminal stop,List.nodup_nil,by simp [ordinary]⟩⟩
    obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < P.card)
    obtain ⟨q,hq⟩ := card_pos.mp (by omega : 0 < Q.card)
    obtain ⟨sep,left,right⟩ := s.separate (by omega) hp hq
    obtain ⟨⟨pk,_,_,cheapP⟩,pl⟩ := s.low p hp
    obtain ⟨⟨qk,_,_,cheapQ⟩,qr⟩ := s.high q hq
    obtain ⟨W₁,net₁,w₁⟩ := h.site g pk cheapP starMax
    obtain ⟨W₂,net₂,w₂⟩ := h.site g qk cheapQ starMax
    let b := pairAt k A p q (precision l) g.V W₁ W₂ (available k r p) (available k r q)
    have step : Legal (region k A) b :=
      legal (by omega) enough g.lower (h.nonterminal g stop) pl qr qk net₁ net₂ w₁ w₂
    obtain ⟨div,small⟩ := h.shrunk A
    rw [pow_succ] at budget
    have smaller := Nat.lt_of_mul_lt_mul_right (div.trans_lt budget)
    obtain ⟨m⟩ := ih (P:=P.erase p) (Q:=Q.erase q)
      (by rw [card_erase_of_mem hp]; omega) (by rw [card_erase_of_mem hq]; omega)
      (s.reduce p q) (small.trans starMax) smaller
    refine ⟨⟨b::m.ms,⟨step,m.valid⟩,?_,?_⟩⟩
    · change (p::q::(ordinary m.ms).map Slot.site).Nodup
      rw [List.nodup_cons,List.nodup_cons]
      have skip := m.avoids left right
      exact ⟨fun e => (List.mem_cons.mp e).elim sep.ne (fun e => (skip _ e).1 rfl),
        fun e => (skip _ e).2 rfl,m.unique⟩
    · intro z hz
      rw [ordinary,List.mem_cons,List.mem_cons] at hz
      rcases hz with rfl|rfl|mem
      · exact ⟨Or.inl hp,rfl⟩
      · exact ⟨Or.inr hq,rfl⟩
      · obtain ⟨u,v⟩ := m.used z mem
        exact ⟨u.imp mem_of_mem_erase mem_of_mem_erase,v⟩

end SunLong
end

-- LongLayout
section
namespace SunLong

open Finset SunDigits SunSchedule SunTotals

variable {k l A r T G z j P : ℕ} {ds : List Digit}

set_option maxHeartbeats 700000 in
theorem digit_cost (rd : Ready k G z j P ds) :
    mass (base (digitsAt G z j P ds)) + 3*P ≤ 3*(width ds*z*P) := by
  induction ds generalizing P with
  | nil =>
    have lo := Nat.mul_le_mul_right P (show 2 ≤ z from rd.1)
    simp only [digitsAt,base,mass,width,Nat.one_mul]
    omega
  | cons u ds ih =>
    obtain ⟨b,i⟩ := u
    obtain ⟨hb,_,_,tail⟩ := rd
    have lo := Nat.mul_le_mul_right P hb
    have cost := ih tail
    simp only [digitsAt,base,mass,width]
    rw [show b*width ds*z*P = width ds*z*(b*P) by ring]
    omega

set_option maxHeartbeats 700000 in
theorem digits_common (v : Slot) (hv : v ∈ digitsAt G z j P ds) : v.modulus = G := by
  induction ds generalizing P with
  | nil =>
    simp only [digitsAt,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl <;> rfl
  | cons u ds ih =>
    obtain ⟨b,i⟩ := u
    rw [digitsAt,List.mem_cons,List.mem_cons] at hv
    rcases hv with rfl|rfl|a
    · rfl
    · rfl
    · exact ih a

set_option maxHeartbeats 700000 in
theorem layout_cost (rd : Ready k G z j 1 ds) (per : T = width ds*z) (ms : List Pair) :
    mass (base (layout G z j ds ms)) ≤ (layout G z j ds ms).length + 3*T := by
  induction ms with
  | nil =>
    have c := digit_cost rd
    rw [Nat.mul_one,← per] at c
    rw [layout]
    omega
  | cons b bs ih =>
    simp only [layout,base,mass,List.length_cons]
    omega

set_option maxHeartbeats 700000 in
structure ReadyPlan (k l r A : ℕ) (fixed : List Row) where
  z : ℕ
  ds : List Digit
  ms : List Pair
  ready : Ready k (common k) (radix l) z 1 ds
  size : period k l = width ds * radix l
  valid : Valid k (period k l) (region k A) ms
  fresh : (fixed.map Prod.fst ++
    (layout (common k) (radix l) z ds ms).map Slot.site).Nodup
  bound : ∀ i ∈ fixed.map Prod.fst ++ (layout (common k) (radix l) z ds ms).map Slot.site,
    i < k
  flex : ∀ s ∈ layout (common k) (radix l) z ds ms, ∀ i : Fin k, i.val = s.site →
    s.modulus ∣ SunBlock.available r i

set_option maxHeartbeats 700000 in
theorem Scale.plan (h : Scale k l) (hr : 0 < r) (fixed : List Row)
    (unique : (fixed.map Prod.fst).Nodup)
    (bound : ∀ x ∈ fixed, x.1 < k) (size : 25*fixed.length ≤ 4*k) (ha : A ≤ star k l) :
    Nonempty (ReadyPlan k l r A fixed) := by
  let F := (fixed.map Prod.fst).toFinset
  have card : 25*F.card ≤ 4*k := by
    have a := List.toFinset_card_le (fixed.map Prod.fst)
    rw [List.length_map] at a
    exact (Nat.mul_le_mul_left _ a).trans size
  obtain ⟨d⟩ := h.has_reserved F card
  obtain ⟨u,v,uc,vc,sides⟩ := h.has_sides hr card d
  obtain ⟨g⟩ := h.has_net
  obtain ⟨m⟩ := h.run g (reserve k) uc vc sides ha (ha.trans_lt h.start_small)
  have good (i : ℕ) (mem : i ∈ (ordinary m.ms).map Slot.site) : Safe r d i := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    rcases (m.used x hx).1 with a|a
    · exact (sides.low _ a).1
    · exact (sides.high _ a).1
  have usable (i : ℕ) (mem : i ∈ (layout (common k) (radix l) d.z d.ds m.ms).map Slot.site) :
      i < k ∧ i ∉ F := by
    rw [layout_split d,List.map_append,List.mem_append] at mem
    rcases mem with a|a
    · exact ⟨(good i a).1,(good i a).2.1⟩
    · exact d.free _ a
  refine ⟨⟨d.z,d.ds,m.ms,d.ready,d.size,m.valid,?_,?_,?_⟩⟩
  · refine List.nodup_append.mpr ⟨unique,?_,?_⟩
    · rw [layout_split d,List.map_append]
      refine List.nodup_append.mpr ⟨m.unique,d.unique,?_⟩
      intro i hi j hj eq
      subst j
      exact (good _ hi).2.2.1 hj
    · intro i hi j hj eq
      subst j
      exact (usable _ hj).2 (List.mem_toFinset.mpr hi)
  · intro i mem
    rcases List.mem_append.mp mem with a|a
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp a
      exact bound x hx
    · exact (usable _ a).1
  · intro s hs i eq
    rw [layout_split d,List.mem_append] at hs
    rcases hs with a|a
    · rw [(m.used _ a).2,← eq,avail_eq]
    · rw [digits_common s a]
      exact common_dvd r i

end SunLong
end

-- TailDigits
section
namespace SunTail
open Finset SunDigits SunTotals SunLong

variable {k G z P : ℕ} {bs : List ℕ}

set_option maxHeartbeats 550000 in
theorem span_even (xs : List ℕ) (i : ℕ) (hi : i ∈ span (xs.map (2*·))) :
    i/2 ∈ xs := by
  induction xs with
  | nil => simp [span] at hi
  | cons x xs ih =>
    rw [List.map_cons,span,List.mem_cons,List.mem_cons] at hi
    rw [List.mem_cons]
    rcases hi with h|h|h
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr (ih h)

set_option maxHeartbeats 550000 in
theorem span_even_unique (xs : List ℕ) (hx : xs.Nodup) :
    (span (xs.map (2*·))).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp hx
    have a : 2*x ∉ span (xs.map (2*·)) := fun h => out (by
      have e := span_even xs _ h
      rwa [show 2*x/2=x by omega] at e)
    have b : 2*x+1 ∉ span (xs.map (2*·)) := fun h => out (by
      have e := span_even xs _ h
      rwa [show (2*x+1)/2=x by omega] at e)
    rw [List.map_cons,span,List.nodup_cons,List.nodup_cons]
    exact ⟨fun h => (List.mem_cons.mp h).elim (by omega) a,b,ih rest⟩

set_option maxHeartbeats 550000 in
theorem choose_digits (B : Finset ℕ) (m : ℕ) (h : m+B.card ≤ k/2) :
    ∃ is : List ℕ, is.length=m ∧ (span is).Nodup ∧
      ∀ i ∈ span is, i < k ∧ i ∉ B := by
  let U := B.image (fun i => i/2)
  let Z := range (k/2) \ U
  have ub : U.card ≤ B.card := card_image_le
  have zb : m ≤ Z.card := by
    refine le_trans ?_ (le_card_sdiff ..)
    rw [card_range]
    omega
  let xs := Z.toList.take m
  have nodup : xs.Nodup := Z.nodup_toList.sublist (List.take_sublist _ _)
  refine ⟨xs.map (2*·),?_,span_even_unique xs nodup,?_⟩
  · simp only [List.length_map,xs,List.length_take,length_toList,min_eq_left zb]
  · intro i hi
    have a := mem_toList.mp (List.mem_of_mem_take (span_even xs i hi))
    obtain ⟨b,c⟩ := mem_sdiff.mp a
    have d := mem_range.mp b
    exact ⟨by omega,fun h => c (mem_image_of_mem _ h)⟩

set_option maxHeartbeats 550000 in
theorem Radices.place (rad : Radices k G z P bs) (xs : List ℕ)
    (len : xs.length=bs.length+1) (ok : ∀ i ∈ span xs, i < k) :
    ∃ ds : List Digit, ∃ j : ℕ, Ready k G z j P ds ∧
      width ds = bs.prod ∧ ds.length = bs.length ∧
      (digitsAt G z j P ds).map Slot.site = span xs := by
  induction bs generalizing P xs with
  | nil =>
    rcases xs with _|⟨j,_|⟨i,xs⟩⟩
    · simp at len
    · obtain ⟨lo,hi,all⟩ := rad
      exact ⟨[],j,⟨lo,hi,(ok (j+1) (by simp [span])).le,all⟩,rfl,rfl,rfl⟩
    · simp at len
  | cons b bs ih =>
    cases xs with
    | nil => simp at len
    | cons i xs =>
      obtain ⟨lo,all,rest⟩ := rad
      rw [List.length_cons,List.length_cons] at len
      obtain ⟨ds,j,a,c,d,e⟩ := ih rest xs (by omega)
        (fun x hx => ok x (by rw [span,List.mem_cons,List.mem_cons]; exact Or.inr (Or.inr hx)))
      refine ⟨(b,i)::ds,j,⟨lo,(ok (i+1) (by simp [span])).le,all,a⟩,?_,?_,?_⟩
      · rw [width,List.prod_cons,c]
      · rw [List.length_cons,List.length_cons,d]
      · simp only [digitsAt,List.map_cons,e,span]

set_option maxHeartbeats 550000 in
structure Digits (k G z : ℕ) (bs : List ℕ) (B : Finset ℕ) where
  ds : List Digit
  j : ℕ
  ready : Ready k G z j 1 ds
  size : width ds = bs.prod
  len : ((digitsAt G z j 1 ds).map Slot.site).length = 2*(bs.length+1)
  unique : ((digitsAt G z j 1 ds).map Slot.site).Nodup
  free : ∀ i ∈ (digitsAt G z j 1 ds).map Slot.site, i < k ∧ i ∉ B

set_option maxHeartbeats 550000 in
theorem Radices.reserve (rad : Radices k G z 1 bs) (B : Finset ℕ)
    (slots : bs.length+1+B.card ≤ k/2) : Nonempty (Digits k G z bs B) := by
  obtain ⟨xs,len,unique,free⟩ := choose_digits B (bs.length+1) slots
  obtain ⟨ds,j,a,b,_,e⟩ := rad.place xs len (fun i h => (free i h).1)
  refine ⟨⟨ds,j,a,b,?_,?_,?_⟩⟩
  · rw [e,span_length,len]
  · rwa [e]
  · rwa [e]

end SunTail
end

-- TailRank
section
namespace SunTail
open Finset SunLong

variable {k L s r : ℕ} {F : Finset ℕ} {D : ℕ → ℕ}

set_option maxHeartbeats 500000 in
theorem distinct_choice (n : ℕ) (E : ℕ → Finset ℕ)
    (h : ∀ i, i < n → i < (E i).card) :
    ∃ f : ℕ → ℕ, (∀ i, i < n → f i ∈ E i) ∧
      (∀ i j, i < j → j < n → f i ≠ f j) := by
  induction n with
  | zero => exact ⟨id,by intros; omega,by intros; omega⟩
  | succ n ih =>
    obtain ⟨f,mem,uniq⟩ := ih (fun i hi => h i (by omega))
    have c : ((range n).image f).card ≤ n := by
      exact card_image_le.trans (card_range n).le
    obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card (c.trans_lt (h n (by omega)))
    refine ⟨fun i => if i=n then x else f i,?_,?_⟩
    · intro i hi
      change (if i=n then x else f i) ∈ E i
      by_cases a : i=n
      · subst i
        simpa using hx
      · rw [if_neg a]
        exact mem i (by omega)
    · intro i j ij jn
      change (if i=n then x else f i) ≠ (if j=n then x else f j)
      rw [if_neg (show i ≠ n by omega)]
      by_cases a : j=n
      · subst j
        rw [if_pos rfl]
        exact fun e => out (mem_image.mpr ⟨i,mem_range.mpr ij,e⟩)
      · rw [if_neg a]
        exact uniq i j ij (by omega)

set_option maxHeartbeats 500000 in
structure Exterior (k L s r : ℕ) (F : Finset ℕ) (D : ℕ → ℕ) where
  p : ℕ → ℕ
  q : ℕ → ℕ
  low : ∀ i, i < s → p i < L ∧ p i ∉ F ∧ D i ≤ available k r (p i)
  high : ∀ i, i < s → k-L ≤ q i ∧ q i < k ∧ q i ∉ F ∧ D i ≤ available k r (q i)
  left : ∀ i j, i < j → j < s → p i ≠ p j
  right : ∀ i j, i < j → j < s → q i ≠ q j

set_option maxHeartbeats 500000 in
theorem Enough.pick (h : Enough k L s r F D) : Nonempty (Exterior k L s r F D) := by
  obtain ⟨p,a,b⟩ := distinct_choice s
    (fun j => (range L \ F).filter (fun i => D j ≤ available k r i))
    (fun i hi => (h i hi).1)
  obtain ⟨q,c,d⟩ := distinct_choice s
    (fun j => (Ico (k-L) k \ F).filter (fun i => D j ≤ available k r i))
    (fun i hi => (h i hi).2)
  refine ⟨⟨p,q,?_,?_,b,d⟩⟩
  · intro i hi
    obtain ⟨u,v⟩ := mem_filter.mp (a i hi)
    obtain ⟨w,z⟩ := mem_sdiff.mp u
    exact ⟨mem_range.mp w,z,v⟩
  · intro i hi
    obtain ⟨u,v⟩ := mem_filter.mp (c i hi)
    obtain ⟨w,z⟩ := mem_sdiff.mp u
    obtain ⟨m,n⟩ := mem_Ico.mp w
    exact ⟨m,n,z,v⟩

set_option maxHeartbeats 500000 in
def Exterior.used (e : Exterior k L s r F D) :=
  F ∪ (range s).image e.p ∪ (range s).image e.q

set_option maxHeartbeats 500000 in
theorem Exterior.count (e : Exterior k L s r F D) : e.used.card ≤ F.card + 2*s := by
  have a := card_union_le F ((range s).image e.p)
  have b := card_union_le (F ∪ (range s).image e.p) ((range s).image e.q)
  have c : ((range s).image e.p).card ≤ s := card_image_le.trans (card_range s).le
  have d : ((range s).image e.q).card ≤ s := card_image_le.trans (card_range s).le
  unfold used
  omega

set_option maxHeartbeats 500000 in
theorem Exterior.includes (e : Exterior k L s r F D) : F ⊆ e.used :=
  fun _ hi => mem_union_left _ (mem_union_left _ hi)

set_option maxHeartbeats 500000 in
theorem Exterior.mem_left (e : Exterior k L s r F D) {i : ℕ} (hi : i < s) :
    e.p i ∈ e.used :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem e.p (mem_range.mpr hi)))

set_option maxHeartbeats 500000 in
theorem Exterior.mem_right (e : Exterior k L s r F D) {i : ℕ} (hi : i < s) :
    e.q i ∈ e.used :=
  mem_union_right _ (mem_image_of_mem e.q (mem_range.mpr hi))

end SunTail
end

-- TailNested
section
namespace SunTail
open Finset SunLong

variable {k r g J : ℕ} {Z : Finset ℕ}

set_option maxHeartbeats 650000 in
def ranked (Z : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < Z.card then Z.orderEmbOfFin rfl ⟨i,h⟩ else 0

set_option maxHeartbeats 650000 in
theorem ranked_mem {i : ℕ} (hi : i < Z.card) : ranked Z i ∈ Z := by
  rw [ranked,dif_pos hi]
  exact orderEmbOfFin_mem .. 

set_option maxHeartbeats 650000 in
theorem ranked_lt {i j : ℕ} (lt : i < j) (hi : j < Z.card) :
    ranked Z i < ranked Z j := by
  rw [ranked,ranked,dif_pos (lt.trans hi),dif_pos hi]
  exact (Z.orderEmbOfFin rfl).strictMono lt

set_option maxHeartbeats 650000 in
theorem ranked_gap {i j : ℕ} (le : i ≤ j) (hi : j < Z.card) :
    ranked Z i + (j-i) ≤ ranked Z j := by
  induction j,le using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have a := ranked_lt (Nat.lt_succ_self _) hi
    change ranked Z j < ranked Z (j+1) at a
    have b := ih (by omega)
    omega

set_option maxHeartbeats 650000 in
structure Nested (k g J : ℕ) (Z : Finset ℕ) where
  p : ℕ → ℕ
  q : ℕ → ℕ
  loc : ∀ i, i ≤ J → p i ∈ Z ∧ q i ∈ Z
  bound : ∀ i, i ≤ J → p i < q i ∧ q i < k
  width : ∀ i, i < J → p i + (g+2*i) ≤ q i
  next : ∀ i, i < J → p (i+1) ≤ p i ∧ q i ≤ q (i+1)
  out : ∀ i j, i < j → j < J → p j < p i ∧ q i < q j

set_option maxHeartbeats 650000 in
theorem nest (gp : 0 < g) (jp : 0 < J) (sites : 2*J+g-1 ≤ Z.card)
    (zk : ∀ i ∈ Z, i < k) : Nonempty (Nested k g J Z) := by
  let u (i : ℕ) := J-1-i
  let v (i : ℕ) := Z.card-1-u i
  have uv (i : ℕ) : u i < v i ∧ v i < Z.card := by unfold v u; omega
  have mono (i j : ℕ) (a : i < j) (b : j < J) :
      ranked Z (u j) < ranked Z (u i) ∧ ranked Z (v i) < ranked Z (v j) := by
    exact ⟨ranked_lt (by unfold u; omega) ((uv i).1.trans (uv i).2),
      ranked_lt (by unfold v u; omega) (uv j).2⟩
  refine ⟨⟨fun i => ranked Z (u i), fun i => ranked Z (v i),?_,?_,?_,?_,mono⟩⟩
  · intro i _
    exact ⟨ranked_mem ((uv i).1.trans (uv i).2),ranked_mem (uv i).2⟩
  · intro i _
    exact ⟨ranked_lt (uv i).1 (uv i).2,zk _ (ranked_mem (uv i).2)⟩
  · intro i hi
    exact le_trans (Nat.add_le_add_left (by unfold v u; omega : g+2*i ≤ v i-u i) _)
      (ranked_gap (uv i).1.le (uv i).2)
  · intro i hi
    by_cases last : i+1=J
    · have a : u (i+1) = u i := by unfold u; omega
      have b : v (i+1) = v i := by unfold v; rw [a]
      exact ⟨le_of_eq (congrArg (ranked Z) a),le_of_eq (congrArg (ranked Z) b.symm)⟩
    · obtain ⟨a,b⟩ := mono i (i+1) (by omega) (by omega)
      exact ⟨a.le,b.le⟩

set_option maxHeartbeats 650000 in
theorem middle {i : ℕ} (hi : i < k) :
    (k/2).factorial*(k-1-k/2).factorial ≤ available k r i := by
  let j : Fin k := ⟨i,hi⟩
  have av := avail_dvd r hi
  have use : SunBlock.cap j ≤ available k r i := by
    refine Nat.le_of_dvd (Nat.pos_of_dvd_of_pos av (Nat.factorial_pos _)) ?_
    rw [avail_eq r j]
    exact SunDefects.cap_dvd j
  refine le_trans ?_ use
  change _ ≤ i.factorial*(k-1-i).factorial
  by_cases h : i ≤ k-1-i
  · exact SunStart.opposite_bound (by omega) (by omega)
  · have a := SunStart.opposite_bound (n:=k-1) (i:=k/2) (h:=k-1-i) (by omega) (by omega)
    rw [show k-1-(k-1-i)=i by omega,Nat.mul_comm (k-1-i).factorial] at a
    exact a

end SunTail
end

-- TailPlace
section
namespace SunTail
open Finset SunLong SunDigits SunTotals

variable {k L r s g J z G : ℕ} {D : ℕ → ℕ} {F : Finset ℕ} {bs : List ℕ}

set_option maxHeartbeats 750000 in
set_option maxRecDepth 5000 in
structure Frame (k s g J : ℕ) where
  p : ℕ → ℕ
  q : ℕ → ℕ
  order : ∀ i, i ≤ s+J → p i < q i ∧ q i < k
  outer : ∀ i, i < s → 100*p i ≤ 39*k ∧ 61*k ≤ 100*q i
  wide : ∀ i, s ≤ i → i < s+J → p i + (g+2*(i-s)) ≤ q i
  nested : ∀ i, s ≤ i → i < s+J → p (i+1) ≤ p i ∧ q i ≤ q (i+1)
  apart : ∀ i j, i < j → j < s+J →
    p i ≠ p j ∧ p i ≠ q j ∧ q i ≠ p j ∧ q i ≠ q j

set_option maxHeartbeats 750000 in
set_option maxRecDepth 5000 in
structure Placement (k s g J r G z : ℕ) (F : Finset ℕ) (D : ℕ → ℕ) (bs : List ℕ) where
  board : Frame k s g J
  ds : List Digit
  j : ℕ
  ready : Ready k G z j 1 ds
  size : width ds = bs.prod
  distinct : ((digitsAt G z j 1 ds).map Slot.site).Nodup
  fixed : ∀ i ∈ (digitsAt G z j 1 ds).map Slot.site, i < k ∧ i ∉ F
  low : ∀ i, i < s+J → board.p i ∉ F ∧ board.p i ∉ (digitsAt G z j 1 ds).map Slot.site ∧
    D i ≤ available k r (board.p i)
  high : ∀ i, i < s+J → board.q i ∉ F ∧ board.q i ∉ (digitsAt G z j 1 ds).map Slot.site ∧
    D i ≤ available k r (board.q i)

set_option maxHeartbeats 750000 in
set_option maxRecDepth 5000 in
theorem combine (ls : 100*L ≤ 39*k) (e : Exterior k L s r F D)
    (d : Digits k G z bs e.used)
    (nestBound : ∀ i, s ≤ i → i < s+J → D i ≤ (k/2).factorial*(k-1-k/2).factorial)
    (u : Nested k g J (range k \ (e.used ∪ ((digitsAt G z d.j 1 d.ds).map Slot.site).toFinset))) :
    Nonempty (Placement k s g J r G z F D bs) := by
  let p (i : ℕ) := if i < s then e.p i else u.p (i-s)
  let q (i : ℕ) := if i < s then e.q i else u.q (i-s)
  have out (i) (hi : i ≤ J) : u.p i ∉ e.used ∧ u.q i ∉ e.used := by
    obtain ⟨a,b⟩ := u.loc i hi
    exact ⟨fun v => (mem_sdiff.mp a).2 (mem_union_left _ v),
      fun v => (mem_sdiff.mp b).2 (mem_union_left _ v)⟩
  have board : ∃ b : Frame k s g J, b.p=p ∧ b.q=q := by
    refine ⟨⟨p,q,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
    · intro i hi
      by_cases a : i < s
      · obtain ⟨b,_,_⟩ := e.low i a
        obtain ⟨c,t,_,_⟩ := e.high i a
        simp only [p,q,if_pos a]
        exact ⟨by omega,t⟩
      · simp only [p,q,if_neg a]
        exact u.bound _ (by omega)
    · intro i hi
      have a := (e.low i hi).1
      have b := (e.high i hi).1
      simp only [p,q,if_pos hi]
      omega
    · intro i si hi
      simp only [p,q,if_neg si.not_gt]
      exact u.width _ (by omega)
    · intro i si hi
      simp only [p,q,if_neg si.not_gt,if_neg (show ¬ i+1 < s by omega)]
      rw [show i+1-s=i-s+1 by omega]
      exact u.next _ (by omega)
    · intro i j ij hj
      by_cases a : j < s
      · have b : i < s := by omega
        simp only [p,q,if_pos a,if_pos b]
        have c := (e.low i b).1
        have f := (e.low j a).1
        have v := (e.high i b).1
        have w := (e.high j a).1
        exact ⟨e.left _ _ ij a,by omega,by omega,e.right _ _ ij a⟩
      by_cases b : i < s
      · simp only [p,q,if_pos b,if_neg a]
        obtain ⟨c,f⟩ := out (j-s) (by omega)
        have v := e.mem_left b
        have w := e.mem_right b
        exact ⟨fun h => c (h ▸ v),fun h => f (h ▸ v),fun h => c (h ▸ w),fun h => f (h ▸ w)⟩
      · simp only [p,q,if_neg a,if_neg b]
        obtain ⟨c,f⟩ := u.out (i-s) (j-s) (by omega) (by omega)
        have v := (u.bound (i-s) (by omega)).1
        omega
  obtain ⟨b,bp,bq⟩ := board
  refine ⟨⟨b,d.ds,d.j,d.ready,d.size,d.unique,?_,?_,?_⟩⟩
  · intro i hi
    obtain ⟨a,c⟩ := d.free i hi
    exact ⟨a,fun z => c (e.includes z)⟩
  · intro i hi
    rw [bp]
    by_cases a : i < s
    · simp only [p,if_pos a]
      obtain ⟨_,f,v⟩ := e.low i a
      exact ⟨f,fun t => (d.free _ t).2 (e.mem_left a),v⟩
    · simp only [p,if_neg a]
      have c := (u.loc (i-s) (by omega)).1
      obtain ⟨t,v⟩ := mem_sdiff.mp c
      exact ⟨fun z => v (mem_union_left _ (e.includes z)),
        fun z => v (mem_union_right _ (List.mem_toFinset.mpr z)),
        (nestBound i (by omega) hi).trans (middle (mem_range.mp t))⟩
  · intro i hi
    rw [bq]
    by_cases a : i < s
    · simp only [q,if_pos a]
      obtain ⟨_,_,f,v⟩ := e.high i a
      exact ⟨f,fun t => (d.free _ t).2 (e.mem_right a),v⟩
    · simp only [q,if_neg a]
      have c := (u.loc (i-s) (by omega)).2
      obtain ⟨t,v⟩ := mem_sdiff.mp c
      exact ⟨fun z => v (mem_union_left _ (e.includes z)),
        fun z => v (mem_union_right _ (List.mem_toFinset.mpr z)),
        (nestBound i (by omega) hi).trans (middle (mem_range.mp t))⟩

set_option maxHeartbeats 750000 in
set_option maxRecDepth 5000 in
theorem place (ls : 100*L ≤ 39*k) (gp : 0 < g) (jp : 0 < J)
    (slots : bs.length+1+F.card+2*s ≤ k/2)
    (pairs : 2*J+g-1+F.card+2*s+2*(bs.length+1) ≤ k)
    (rad : Radices k G z 1 bs) (rank : Enough k L s r F D)
    (nestBound : ∀ i, s ≤ i → i < s+J → D i ≤ (k/2).factorial*(k-1-k/2).factorial) :
    Nonempty (Placement k s g J r G z F D bs) := by
  obtain ⟨e⟩ := rank.pick
  have c := e.count
  obtain ⟨d⟩ := rad.reserve e.used (by omega)
  let A := (digitsAt G z d.j 1 d.ds).map Slot.site
  have b : A.toFinset.card ≤ 2*(bs.length+1) := A.toFinset_card_le.trans d.len.le
  have w := card_union_le e.used A.toFinset
  let Z := range k \ (e.used ∪ A.toFinset)
  have n : 2*J+g-1 ≤ Z.card := by
    refine le_trans ?_ (le_card_sdiff ..)
    rw [card_range]
    omega
  obtain ⟨u⟩ := nest gp jp n (fun _ h => mem_range.mp (mem_sdiff.mp h).1)
  exact combine ls e d nestBound u

end SunTail
end

-- TailShares
section
namespace SunTail

set_option maxHeartbeats 800000 in
def rho (X f A : ℕ) : ℚ := ((f:ℚ)-1)*A/X

set_option maxHeartbeats 800000 in
theorem rho_bounds {A X f : ℕ} (xp : 0 < X) (fp : 2 ≤ f) (r : 2*X ≤ (f-1)*A) :
    2 ≤ rho X f A ∧ (X:ℚ) * rho X f A = ((f:ℚ)-1)*A := by
  have x : 0 < (X:ℚ) := by exact_mod_cast xp
  have e : (X:ℚ) * rho X f A = ((f:ℚ)-1)*A := by
    unfold rho
    field_simp
  refine ⟨?_,e⟩
  apply (mul_le_mul_iff_right₀ x).mp
  rw [e,mul_comm (X:ℚ)]
  have cast : ((f-1:ℕ):ℚ) = (f:ℚ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ f), Nat.cast_one]
  rw [← cast]
  exact_mod_cast r

set_option maxHeartbeats 800000 in
theorem outer_reserve {A X f : ℕ} (xp : 0 < X) (fp : 2 ≤ f)
    (r : 2*X ≤ (f-1)*A) (xs : 60*(f-1) ≤ X) :
    60*rho X f A ≤ (A:ℚ) := by
  obtain ⟨_,e⟩ := rho_bounds xp fp r
  have x : 0 < (X:ℚ) := by exact_mod_cast xp
  have t : (60:ℚ)*((f:ℚ)-1) ≤ X := by
    rw [← Nat.cast_one (R:=ℚ),← Nat.cast_sub (by omega : 1 ≤ f)]
    exact_mod_cast xs
  apply (mul_le_mul_iff_right₀ x).mp
  rw [mul_left_comm,e,← mul_assoc]
  exact mul_le_mul_of_nonneg_right t (Nat.cast_nonneg _)

set_option maxHeartbeats 800000 in
theorem one_side {A V R d H x y : ℚ} (a : 0 ≤ A) (v : 0 ≤ V) (r : 0 ≤ R)
    (h : 0 ≤ H) (hi : d ≤ H) (gap : 6*H ≤ 61*x) (reach : y ≤ H)
    (need : 32*V ≤ A) (safe : 60*R ≤ A) :
    d*V ≤ x*(A/2) - y*R := by
  have aa := mul_le_mul_of_nonneg_right hi v
  have bb := mul_le_mul_of_nonneg_right gap a
  have cc := mul_le_mul_of_nonneg_right reach r
  have dd := mul_le_mul_of_nonneg_left need h
  have ee := mul_le_mul_of_nonneg_left safe h
  linarith only [aa,bb,cc,dd,ee,mul_nonneg h a]

set_option maxHeartbeats 800000 in
theorem outer_shares {A V R k p q c : ℚ} (a : 0 ≤ A) (v : 0 ≤ V) (r : 0 ≤ R)
    (p0 : 0 ≤ p) (pk : 100*p ≤ 39*k) (qk : 61*k ≤ 100*q) (bound : q ≤ k)
    (c0 : 0 ≤ c) (ck : c ≤ k) (need : 32*V ≤ A) (safe : 60*R ≤ A) :
    (q-p)*V ≤ (k/2-k/20-p)*(A/2) - (c-p)*R ∧
    (q-p)*V ≤ (q-k/2-k/20)*(A/2) - (q-c)*R := by
  constructor
  · apply one_side (H:=k-p) a v r _ _ _ _ need safe
    · linarith only [p0,pk]
    · linarith only [bound]
    · linarith only [pk]
    · linarith only [ck]
  · apply one_side (H:=q) a v r _ _ _ _ need safe
    · linarith only [p0,pk,qk]
    · linarith only [p0]
    · linarith only [qk]
    · linarith only [c0]

set_option maxHeartbeats 800000 in
theorem inner_shares {A V R k p q c X : ℚ}
    (res : X*R = (2-1)*A) (v : 16*V ≤ A) (safe : 16*k ≤ X*(q-p))
    (r : 0 ≤ R) (p0 : 0 ≤ p) (pq : p ≤ q) (qk : q ≤ k)
    (c0 : 0 ≤ c) (ck : c ≤ k) :
    (q-p)*V ≤ ((p+q)/2-(q-p)/4-p)*(A/2) - (c-p)*R ∧
    (q-p)*V ≤ (q-(p+q)/2-(q-p)/4)*(A/2) - (q-c)*R := by
  have e := mul_le_mul_of_nonneg_right safe r
  rw [show X*(q-p)*R = (q-p)*(X*R) by ring,res] at e
  have t := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr pq)
  have l := mul_le_mul_of_nonneg_right (show c-p ≤ k by linarith only [ck,p0]) r
  have u := mul_le_mul_of_nonneg_right (show q-c ≤ k by linarith only [qk,c0]) r
  constructor
  · linarith only [e,t,l]
  · linarith only [e,t,u]

end SunTail
end

-- TailGeometry
section
namespace SunTail.Frame
open SunSchedule

variable {k s g J i A X V f : ℕ}

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def center (b : Frame k s g J) (i : ℕ) : ℚ :=
  if i < s then (k:ℚ)/2 else ((b.p i:ℚ)+b.q i)/2

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def radius (b : Frame k s g J) (i : ℕ) : ℚ :=
  if i < s then (k:ℚ)/20 else ((b.q i:ℚ)-b.p i)/4

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def reach (b : Frame k s g J) (i : ℕ) : ℚ :=
  if i < s then (if i+1 < s then (k:ℚ)/2 else k)
  else ((b.q (i+1):ℚ)-b.p (i+1))/2

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def stage (b : Frame k s g J) (i A : ℕ) : Region :=
  ⟨A,b.center i,b.radius i⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem stage_first (b : Frame k s g J) (sp : 0 < s) (A : ℕ) :
    b.stage 0 A = ⟨A,(k:ℚ)/2,(k:ℚ)/20⟩ := by
  simp only [stage,center,radius,if_pos sp]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem coordinates (b : Frame k s g J) (hi : i ≤ s+J) :
    0 ≤ (b.p i:ℚ) ∧ (b.p i:ℚ) ≤ b.q i ∧ (b.q i:ℚ) ≤ k := by
  obtain ⟨p,q⟩ := b.order i hi
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast p.le,by exact_mod_cast q.le⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem within (b : Frame k s g J) (hi : i ≤ s+J) :
    0 ≤ b.center i - b.radius i ∧ b.center i + b.radius i ≤ k ∧ 0 ≤ b.radius i := by
  by_cases a : i < s
  · have z : (0:ℚ) ≤ k := Nat.cast_nonneg _
    simp only [center,radius,if_pos a]
    exact ⟨by linarith,by linarith,by linarith⟩
  · obtain ⟨p,q,w⟩ := b.coordinates hi
    simp only [center,radius,if_neg a]
    exact ⟨by linarith,by linarith,by linarith⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem in_block (b : Frame k s g J) (hi : i ≤ s+J) :
    0 ≤ b.center i ∧ b.center i ≤ k := by
  obtain ⟨a,c,d⟩ := b.within hi
  exact ⟨by linarith only [a,d],by linarith only [c,d]⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem outer_cast (b : Frame k s g J) (a : i < s) :
    100*(b.p i:ℚ) ≤ 39*(k:ℚ) ∧ 61*(k:ℚ) ≤ 100*(b.q i:ℚ) := by
  obtain ⟨p,q⟩ := b.outer i a
  exact ⟨by exact_mod_cast p, by exact_mod_cast q⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem gaps (b : Frame k s g J) (hi : i < s+J) :
    0 ≤ b.center i - b.radius i - b.p i ∧ 0 ≤ (b.q i:ℚ)-b.center i - b.radius i := by
  by_cases a : i < s
  · have z : (0:ℚ) ≤ k := Nat.cast_nonneg _
    obtain ⟨p,q⟩ := b.outer_cast a
    simp only [center,radius,if_pos a]
    exact ⟨by linarith,by linarith⟩
  · have e := (b.coordinates hi.le).2.1
    simp only [center,radius,if_neg a]
    exact ⟨by linarith,by linarith⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem distances (b : Frame k s g J) (hi : i < s+J) :
    |(b.p i:ℚ)-b.center (i+1)| ≤ b.reach i ∧
    |(b.q i:ℚ)-b.center (i+1)| ≤ b.reach i := by
  obtain ⟨p,q,w⟩ := b.coordinates hi.le
  rw [abs_le,abs_le]
  by_cases a : i < s
  · by_cases next : i+1 < s
    · simp only [center,reach,if_pos a,if_pos next]
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    · obtain ⟨z,t⟩ := b.in_block (show i+1 ≤ s+J from hi)
      simp only [reach,if_pos a,if_neg next]
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · obtain ⟨l,r⟩ := b.nested i (by omega) hi
    have c : (b.p (i+1):ℚ) ≤ b.p i := by exact_mod_cast l
    have d : (b.q i:ℚ) ≤ b.q (i+1) := by exact_mod_cast r
    simp only [center,reach,if_neg a,if_neg (show ¬ i+1 < s by omega)]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem reaches (b : Frame k s g J) (hi : i < s+J) (jp : 0 < J)
    (h : Step k s g i A X V f) :
    b.reach i ≤ f * b.radius (i+1) := by
  obtain ⟨_,_,_,e⟩ := h
  by_cases a : i < s
  · rw [if_pos a] at e
    obtain ⟨_,_,shrink⟩ := e
    by_cases next : i+1 < s
    · rw [if_pos next] at shrink
      have lower : (10:ℚ) ≤ f := by exact_mod_cast shrink
      have m := mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg (α:=ℚ) k)
      simp only [reach,radius,if_pos a,if_pos next]
      linarith only [m]
    · rw [if_neg next] at shrink
      have w := b.wide (i+1) (by omega) (by omega)
      have gw : b.p (i+1)+g ≤ b.q (i+1) := by omega
      have gap : (b.p (i+1):ℚ)+g ≤ b.q (i+1) := by exact_mod_cast gw
      have low : 4*(k:ℚ) ≤ (g:ℚ)*f := by exact_mod_cast shrink
      have m := mul_le_mul_of_nonneg_right gap (Nat.cast_nonneg (α:=ℚ) f)
      simp only [reach,radius,if_pos a,if_neg next]
      linarith only [m,low]
  · rw [if_neg a] at e
    obtain ⟨rfl,_⟩ := e
    simp only [reach,radius,if_neg a,if_neg (show ¬ i+1 < s by omega)]
    norm_num
    linarith

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem shares (b : Frame k s g J) (hi : i < s+J) (h : Step k s g i A X V f) :
    ((b.q i:ℚ)-b.p i)*V ≤ (b.center i-b.radius i-b.p i)*((A:ℚ)/2) -
      (b.center (i+1)-b.p i)*rho X f A ∧
    ((b.q i:ℚ)-b.p i)*V ≤ ((b.q i:ℚ)-b.center i-b.radius i)*((A:ℚ)/2) -
      ((b.q i:ℚ)-b.center (i+1))*rho X f A := by
  obtain ⟨xp,fp,res,e⟩ := h
  obtain ⟨pr,eq⟩ := rho_bounds xp fp res
  have r0 : 0 ≤ rho X f A := by linarith only [pr]
  obtain ⟨p,q,w⟩ := b.coordinates hi.le
  obtain ⟨z,t⟩ := b.in_block (show i+1 ≤ s+J from hi)
  by_cases a : i < s
  · rw [if_pos a] at e
    obtain ⟨v,x,_⟩ := e
    obtain ⟨pk,qk⟩ := b.outer_cast a
    simp only [center,radius,if_pos a]
    exact outer_shares (Nat.cast_nonneg _) (Nat.cast_nonneg _) r0 p pk qk w z t
      (by exact_mod_cast v) (outer_reserve xp fp res x)
  · rw [if_neg a] at e
    obtain ⟨rfl,v,x⟩ := e
    have c := b.wide i (by omega) hi
    have d := Nat.mul_le_mul_left X c
    rw [Nat.mul_add] at d
    have l : 16*k + X*b.p i ≤ X*b.q i := by omega
    have m : 16*(k:ℚ)+(X:ℚ)*b.p i ≤ (X:ℚ)*b.q i := by exact_mod_cast l
    have safe : 16*(k:ℚ) ≤ (X:ℚ)*((b.q i:ℚ)-b.p i) := by rw [mul_sub]; linarith only [m]
    have eq' : (X:ℚ)*rho X 2 A = (2-1)*(A:ℚ) := by simpa only [Nat.cast_ofNat] using eq
    simp only [center,radius,if_neg a]
    exact inner_shares eq' (by exact_mod_cast v) safe r0 p q w z t

end SunTail.Frame
end

-- TailRun
section
namespace SunTail
open SunLong SunSchedule SunTotals SunNets

variable {k r G s g J z i A T X U V f W₁ W₂ : ℕ}
variable {bs : List ℕ} {D : ℕ → ℕ} {F : Finset ℕ}

set_option maxHeartbeats 700000 in
def Frame.move (b : Frame k s g J) (r i A X V f W₁ W₂ : ℕ) : Pair :=
  ⟨b.p i,b.q i,X,V,W₁,W₂,available k r (b.p i),available k r (b.q i),
    f,rho X f A,b.reach i,b.stage (i+1) (f*A/X)⟩

set_option maxHeartbeats 700000 in
theorem Frame.move_ok (b : Frame k s g J) (jp : 0 < J) (hi : i < s+J)
    (leg : Step k s g i A X V f)
    (n₁ : Cover X V W₁ (available k r (b.p i))) (m₁ : X*A ≤ W₁)
    (n₂ : Cover X V W₂ (available k r (b.q i))) (m₂ : X*A ≤ W₂) :
    Legal (b.stage i A) (b.move r i A X V f W₁ W₂) := by
  have xpos := leg.1
  have fp := leg.2.1
  have two : (2:ℚ) ≤ f := by exact_mod_cast fp
  obtain ⟨r₁,r₂⟩ := rho_bounds xpos fp leg.2.2.1
  obtain ⟨d₁,d₂⟩ := b.distances hi
  obtain ⟨a₁,a₂⟩ := b.gaps hi
  obtain ⟨s₁,s₂⟩ := b.shares hi leg
  refine ⟨xpos,two,r₁,r₂,?_,?_,(b.order i hi.le).1,d₁,d₂,b.reaches hi jp leg,
    a₁,a₂,s₁,s₂,n₁,n₂,?_,?_⟩
  · simp only [move,stage]
    exact_mod_cast Nat.div_mul_le_self (f*A) X
  · simp only [move,stage]
    have e : f*A < (f*A/X+1)*X := (Nat.div_lt_iff_lt_mul xpos).mp (Nat.lt_succ_self _)
    exact_mod_cast e
  · simp only [move,stage]
    exact_mod_cast m₁
  · simp only [move,stage]
    exact_mod_cast m₂

set_option maxHeartbeats 700000 in
def Common (k r G : ℕ) (F : Finset ℕ) : Prop :=
  ∀ t : Fin k, t.val ∉ F → G ∣ SunBlock.available r t

set_option maxHeartbeats 700000 in
theorem Net.apply_site {x : ℕ} (net : Net k G X U V)
    (cm : Common k r G F) (hx : x < k) (fr : x ∉ F)
    (fits : A*U ≤ available k r x) :
    ∃ W : ℕ, Cover X V W (available k r x) ∧ X*A ≤ W := by
  have dv : G ∣ available k r x := by
    rw [avail_eq r ⟨x,hx⟩]
    exact cm ⟨x,hx⟩ fr
  obtain ⟨W,a,d⟩ := net (available k r x) dv (avail_dvd _ hx)
  exact ⟨W,a,d _ fits⟩

set_option maxHeartbeats 700000 in
structure Work (b : Frame k s g J) (r T i A : ℕ) where
  ms : List Pair
  valid : Valid k T (b.stage i A) ms
  unique : ((ordinary ms).map Slot.site).Nodup
  site : ∀ x ∈ ordinary ms, ∃ n : ℕ, i ≤ n ∧ n < s+J ∧
    (x.site = b.p n ∨ x.site = b.q n) ∧ x.modulus = available k r x.site

set_option maxHeartbeats 700000 in
theorem Work.after {b : Frame k s g J} (w : Work b r T (i+1) A)
    (x : ℕ) (h : x ∈ (ordinary w.ms).map Slot.site) : b.p i ≠ x ∧ b.q i ≠ x := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  obtain ⟨j,lo,hi,a,_⟩ := w.site v hv
  obtain ⟨pp,pq,qp,qq⟩ := b.apart i j lo hi
  rcases a with eq|eq
  · rw [eq]
    exact ⟨pp,qp⟩
  · rw [eq]
    exact ⟨pq,qq⟩

set_option maxHeartbeats 700000 in
theorem Scalar.run (cert : Scalar k G T s g J D i A) (jp : 0 < J)
    (cm : Common k r G F) (p : Placement k s g J r G z F D bs)
    (start : i ≤ s+J) : Nonempty (Work p.board r T i A) := by
  induction cert with
  | @done i A cap =>
    obtain ⟨a,b,_⟩ := p.board.within start
    exact ⟨⟨[],⟨cap,a,b⟩,List.nodup_nil,by simp [ordinary]⟩⟩
  | @step i A X U V f room net leg fits _ ih =>
    obtain ⟨w⟩ := ih room
    obtain ⟨ord,lt⟩ := p.board.order i room.le
    obtain ⟨l,_,dl⟩ := p.low i room
    obtain ⟨h,_,dh⟩ := p.high i room
    obtain ⟨W₁,n₁,m₁⟩ := net.apply_site cm (ord.trans lt) l (fits.trans dl)
    obtain ⟨W₂,n₂,m₂⟩ := net.apply_site cm lt h (fits.trans dh)
    let pair := p.board.move r i A X V f W₁ W₂
    refine ⟨⟨pair::w.ms,⟨p.board.move_ok jp room leg n₁ m₁ n₂ m₂,w.valid⟩,?_,?_⟩⟩
    · change (p.board.p i::p.board.q i::(ordinary w.ms).map Slot.site).Nodup
      rw [List.nodup_cons,List.nodup_cons]
      exact ⟨fun mem => (List.mem_cons.mp mem).elim ord.ne (fun t => (w.after _ t).1 rfl),
        fun mem => (w.after _ mem).2 rfl,w.unique⟩
    · intro x hx
      rw [ordinary,List.mem_cons,List.mem_cons] at hx
      rcases hx with rfl|rfl|h
      · exact ⟨i,le_rfl,room,Or.inl rfl,rfl⟩
      · exact ⟨i,le_rfl,room,Or.inr rfl,rfl⟩
      · obtain ⟨n,lo,rest⟩ := w.site x h
        exact ⟨n,by omega,rest⟩

end SunTail
end

-- TailLayout
section
namespace SunTail
open Finset SunLong SunSchedule SunTotals SunDigits

variable {k r G s g J z A P T : ℕ}
variable {bs : List ℕ} {ds : List Digit} {D : ℕ → ℕ} {F : Finset ℕ}

set_option maxHeartbeats 700000 in
theorem assemble (G z j : ℕ) (ds : List Digit) (ms : List Pair) :
    layout G z j ds ms = ordinary ms ++ digitsAt G z j 1 ds := by
  induction ms with
  | nil => rfl
  | cons b bs ih => simp only [layout,ordinary,ih,List.cons_append]

set_option maxHeartbeats 700000 in
structure Certificate (k r G z A T : ℕ) (fixed : List Row) where
  ds : List Digit
  j : ℕ
  ms : List Pair
  ready : Ready k G z j 1 ds
  period : T = width ds * z
  valid : Valid k T ⟨A,(k:ℚ)/2,(k:ℚ)/20⟩ ms
  fresh : (fixed.map Prod.fst ++ (layout G z j ds ms).map Slot.site).Nodup
  bound : ∀ i ∈ fixed.map Prod.fst ++ (layout G z j ds ms).map Slot.site, i < k
  flex : ∀ x ∈ layout G z j ds ms, ∀ i : Fin k, i.val=x.site →
    x.modulus ∣ SunBlock.available r i

set_option maxHeartbeats 700000 in
theorem Placement.certify (p : Placement k s g J r G z F D bs)
    (fixed : List Row) (unique : (fixed.map Prod.fst).Nodup)
    (bound : ∀ v ∈ fixed, v.1 < k) (eq : (fixed.map Prod.fst).toFinset=F)
    (sp : 0 < s) (jp : 0 < J) (cm : Common k r G F)
    (path : Scalar k G (bs.prod*z) s g J D 0 A) :
    Nonempty (Certificate k r G z A (bs.prod*z) fixed) := by
  obtain ⟨w⟩ := path.run jp cm p (Nat.zero_le _)
  have ordinary_free (t : ℕ) (mem : t ∈ (ordinary w.ms).map Slot.site) :
      t < k ∧ t ∉ F ∧ t ∉ (digitsAt G z p.j 1 p.ds).map Slot.site := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    obtain ⟨n,_,hi,a,_⟩ := w.site x hx
    obtain ⟨pn,qn⟩ := p.board.order n hi.le
    rcases a with h|h
    · rw [h]
      obtain ⟨f,v,_⟩ := p.low n hi
      exact ⟨pn.trans qn,f,v⟩
    · rw [h]
      obtain ⟨f,v,_⟩ := p.high n hi
      exact ⟨qn,f,v⟩
  have usable (i : ℕ) (mem : i ∈ (layout G z p.j p.ds w.ms).map Slot.site) :
      i < k ∧ i ∉ F := by
    rw [assemble,List.map_append,List.mem_append] at mem
    rcases mem with a|a
    · obtain ⟨x,y,_⟩ := ordinary_free i a
      exact ⟨x,y⟩
    · exact p.fixed _ a
  refine ⟨⟨p.ds,p.j,w.ms,p.ready,by rw [p.size],?_,?_,?_,?_⟩⟩
  · rw [← p.board.stage_first sp A]
    exact w.valid
  · refine List.nodup_append.mpr ⟨unique,?_,?_⟩
    · rw [assemble,List.map_append]
      refine List.nodup_append.mpr ⟨w.unique,p.distinct,?_⟩
      intro i hi j hj e
      subst j
      exact (ordinary_free _ hi).2.2 hj
    · intro i hi j hj e
      subst j
      exact (usable _ hj).2 (eq ▸ List.mem_toFinset.mpr hi)
  · intro i mem
    rcases List.mem_append.mp mem with a|a
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp a
      exact bound x hx
    · exact (usable _ a).1
  · intro x hx i e
    rw [assemble,List.mem_append] at hx
    rcases hx with a|a
    · obtain ⟨_,_,_,_,b⟩ := w.site x a
      rw [b,← e,avail_eq]
    · rw [digits_common x a]
      exact cm i (e.symm ▸ (p.fixed x.site (List.mem_map.mpr ⟨x,a,rfl⟩)).2)

end SunTail
end

-- SunInitial
section
namespace SunInitial

theorem bounds {k n r s T b c : ℕ} (hk : 4096 ≤ k) (small : 256*b ≤ s)
    (t : T ≤ s) (c0 : c ≤ k*b) (lo : (2*r+k-1)*s ≤ 2*n)
    (hi : 2*n ≤ (2*r+k+1)*s) :
    200*(s*r)+200*c+200*(T/2)+100*(k*(s-b)) ≤ 200*n+k*(s-b) ∧
    200*n ≤ 200*(s*r)+200*c+200*(T/2)+101*(k*(s-b)) := by
  have k₁ : 4096*s ≤ k*s := Nat.mul_le_mul_right _ hk
  have k₂ : 256*(k*b) ≤ k*s := by
    rw [← Nat.mul_assoc,Nat.mul_comm 256,Nat.mul_assoc]
    exact Nat.mul_le_mul_left k small
  have k₃ : k*(s-b) = k*s-k*b := Nat.mul_sub k s b
  rw [Nat.sub_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc, Nat.mul_comm r s] at lo
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc, Nat.mul_comm r s] at hi
  omega

theorem inside {k n r s T b c : ℕ} (hk : 4096 ≤ k) (small : 256*b ≤ s)
    (t : T ≤ s) (c0 : c ≤ k*b) (lo : (2*r+k-1)*s ≤ 2*n)
    (hi : 2*n ≤ (2*r+k+1)*s) :
    SunSchedule.Inside ⟨s,(k:ℚ)/2,(k:ℚ)/200⟩ (s-b)
      ((n:ℤ) - ↑(s*r) - ↑c - ↑(T/2 : ℕ)) := by
  obtain ⟨u,v⟩ := bounds hk small t c0 lo hi
  refine ⟨show s ≤ 2*(s-b) by omega, Nat.sub_le _ _, ?_⟩
  have hu : 200*(↑(s*r) : ℚ)+200*c+200*↑(T/2 : ℕ)+100*(k*↑(s-b : ℕ)) ≤
      200*(n:ℚ)+k*↑(s-b : ℕ) := by exact_mod_cast u
  have hv : 200*(n:ℚ) ≤ 200*(↑(s*r) : ℚ)+200*c+200*↑(T/2 : ℕ)+101*(k*↑(s-b : ℕ)) := by
    exact_mod_cast v
  dsimp only
  rw [Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast]
  exact abs_le.mpr ⟨by linarith only [hu],by linarith only [hv]⟩

end SunInitial
end

-- SunShortInit
section
namespace SunInitial
open Finset

theorem cap {S q : ℕ} (q1 : 1 ≤ q) (q2 : q ≤ 31) (dvd : (Icc 1 31).lcm id ∣ S) :
    ∃ d : ℕ, d ∈ [1,2,4,8,16] ∧ S/q ≤ S/d ∧ 16*(S/d) ≤ 31*(S/q) := by
  have table : ∀ a : Fin 32, 1 ≤ a.val →
      ∃ d ∈ ([1,2,4,8,16] : List ℕ), 1 ≤ d ∧ d ≤ a.val ∧ 16*a.val ≤ 31*d := by
    decide +kernel
  obtain ⟨d,mem,dl,dh,quot⟩ := table ⟨q, by omega⟩ q1
  change d ≤ q at dh
  change 16*q ≤ 31*d at quot
  have sq := Nat.mul_div_cancel' ((Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨q1,q2⟩)).trans dvd)
  have le := dh.trans q2
  have sd := Nat.mul_div_cancel' ((Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨dl,le⟩)).trans dvd)
  change q * (S / q) = S at sq
  change d * (S / d) = S at sd
  refine ⟨d,mem,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le dl).mpr
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ dh).trans sq.le
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos q1 dl)
    calc
      (q*d)*(16*(S/d)) = 16*q*(d*(S/d)) := by ring
      _ ≤ 31*d*(q*(S/q)) := by rw [sd,sq]; exact Nat.mul_le_mul_right _ quot
      _ = _ := by ring

theorem short_bounds {k n r s T b c : ℕ} (hk : 50 ≤ k) (small : 32*b ≤ s)
    (t : 96*T ≤ s) (c0 : c ≤ k*b) (lo : (2*r+k-1)*s ≤ 2*n)
    (hi : 2*n ≤ (2*r+k+1)*s) :
    20*(s*r)+20*c+20*(T/2)+10*(k*(s-b)) ≤ 20*n+k*(s-b) ∧
    20*n ≤ 20*(s*r)+20*c+20*(T/2)+11*(k*(s-b)) := by
  have k₁ : 50*s ≤ k*s := Nat.mul_le_mul_right _ hk
  have k₂ : 32*(k*b) ≤ k*s := by
    rw [← Nat.mul_assoc,Nat.mul_comm 32,Nat.mul_assoc]
    exact Nat.mul_le_mul_left k small
  have k₃ : k*(s-b) = k*s-k*b := Nat.mul_sub k s b
  rw [Nat.sub_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc, Nat.mul_comm r s] at lo
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc, Nat.mul_comm r s] at hi
  omega

theorem short {k n r s A T b c : ℕ} (hk : 50 ≤ k) (small : 32*b ≤ s)
    (t : 96*T ≤ s) (c0 : c ≤ k*b) (lo : (2*r+k-1)*s ≤ 2*n)
    (hi : 2*n ≤ (2*r+k+1)*s) (sA : s ≤ A) (As : 16*A ≤ 31*s) :
    SunSchedule.Inside ⟨A,(k:ℚ)/2,(k:ℚ)/20⟩ (s-b)
      ((n:ℤ) - ↑(s*r) - ↑c - ↑(T/2 : ℕ)) := by
  obtain ⟨u,v⟩ := short_bounds hk small t c0 lo hi
  refine ⟨show A ≤ 2*(s-b) by omega, (Nat.sub_le _ _).trans sA, ?_⟩
  have hu : 20*(↑(s*r) : ℚ)+20*c+20*↑(T/2 : ℕ)+10*(k*↑(s-b : ℕ)) ≤
      20*(n:ℚ)+k*↑(s-b : ℕ) := by exact_mod_cast u
  have hv : 20*(n:ℚ) ≤ 20*(↑(s*r) : ℚ)+20*c+20*↑(T/2 : ℕ)+11*(k*↑(s-b : ℕ)) := by
    exact_mod_cast v
  dsimp only
  rw [Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast]
  exact abs_le.mpr ⟨by linarith only [hu],by linarith only [hv]⟩

end SunInitial
end

-- SunFill
section
namespace SunFill
open SunTotals

def vacant (k : ℕ) (used : List ℕ) : List ℕ :=
  (List.range k).filter fun i => decide (i ∉ used)

def pad (k : ℕ) (used : List ℕ) : List Row := (vacant k used).map fun i => (i,1)

theorem pad_sites {k : ℕ} {used : List ℕ} :
    (pad k used).map Prod.fst = vacant k used := by
  simp [pad,Function.comp_def]

theorem complete {k : ℕ} {used : List ℕ}
    (fresh : used.Nodup) (bound : ∀ i ∈ used, i < k) :
    (vacant k used ++ used).Perm (List.range k) := by
  have dis : (vacant k used).Disjoint used := by
    apply List.disjoint_left.mpr
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have nd : (vacant k used).Nodup := List.nodup_range.filter _
  apply (List.perm_ext_iff_of_nodup (nd.append fresh dis) List.nodup_range).mpr
  intro a
  constructor
  · intro ha
    rcases List.mem_append.mp ha with l|u
    · exact (List.mem_filter.mp l).1
    · exact List.mem_range.mpr (bound a u)
  · intro ha
    apply List.mem_append.mpr
    by_cases mem : a ∈ used
    · exact Or.inr mem
    · exact Or.inl (List.mem_filter.mpr ⟨ha,decide_eq_true mem⟩)

theorem mass_append (a b : List Row) : mass (a ++ b) = mass a + mass b := by
  induction a with
  | nil => simp [mass]
  | cons j js ih =>
    obtain ⟨i,x⟩ := j
    simp only [List.cons_append,mass,ih,Nat.add_assoc]

theorem mass_pad (k : ℕ) (used : List ℕ) : mass (pad k used) = (pad k used).length := by
  unfold pad
  induction vacant k used with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,mass,List.length_cons,ih,Nat.add_comm]

theorem moment_bound {k : ℕ} (a : List Row) (h : ∀ i ∈ a.map Prod.fst, i < k) :
    moment a ≤ k * mass a := by
  induction a with
  | nil => simp [mass,moment]
  | cons j js ih =>
    obtain ⟨i,x⟩ := j
    have l : i < k := h i (List.mem_cons_self ..)
    have t : ∀ i ∈ js.map Prod.fst, i < k := fun j hj => h j (List.mem_cons_of_mem _ hj)
    rw [moment,mass,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right x l.le) (ih t)

theorem base_sites (ss : List Slot) : (base ss).map Prod.fst = ss.map Slot.site := by
  induction ss with
  | nil => rfl
  | cons a ss ih => simp only [base,List.map_cons,ih]

theorem extend {k r : ℕ} {fixed : List Row} {ss : List Slot}
    (fresh : (fixed.map Prod.fst ++ ss.map Slot.site).Nodup)
    (bound : ∀ i ∈ fixed.map Prod.fst ++ ss.map Slot.site, i < k)
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ SunBlock.cap i)
    (protect : SunBlock.Protected k r fixed) :
    ∃ ext : List Row, (ext.map Prod.fst ++ ss.map Slot.site).Perm (List.range k) ∧
      (∀ i : Fin k, ∀ x, (i.val,x) ∈ ext → 0 < x ∧
        (x ∣ SunBlock.cap i ∨ x ∣ SunBlock.available r i)) ∧
      SunBlock.Protected k r ext ∧ mass ext + ss.length ≤ mass fixed + k ∧
      moment ext + moment (base ss) ≤ k * (mass ext + mass (base ss)) := by
  let used := fixed.map Prod.fst ++ ss.map Slot.site
  let e := pad k used ++ fixed
  have perm : (e.map Prod.fst ++ ss.map Slot.site).Perm (List.range k) := by
    dsimp only [e]
    rw [List.map_append,pad_sites,List.append_assoc]
    exact complete fresh bound
  refine ⟨e,perm,?_,?_,?_,?_⟩
  · intro i x hx
    rcases List.mem_append.mp hx with p | f
    · obtain ⟨_,_,h⟩ := List.mem_map.mp p
      have x1 := (Prod.mk.inj h).2
      subst x
      exact ⟨Nat.zero_lt_one,Or.inl (one_dvd _)⟩
    · exact ⟨(already i x f).1,Or.inl (already i x f).2⟩
  · intro p hp lt
    obtain ⟨j,m,x,u,v⟩ := protect p hp lt
    exact ⟨j,m,x,List.mem_append.mpr (Or.inr u),v⟩
  · have h := perm.length_eq
    rw [List.length_append,List.length_map,List.length_map,List.length_range] at h
    dsimp only [e] at h ⊢
    rw [List.length_append] at h
    rw [mass_append,mass_pad]
    omega
  · have cap (i : ℕ) (hi : i ∈ e.map Prod.fst ++ ss.map Slot.site) : i < k :=
      List.mem_range.mp (perm.mem_iff.mp hi)
    rw [Nat.mul_add]
    apply Nat.add_le_add
    · exact moment_bound e (fun i hi => cap i (List.mem_append.mpr (Or.inl hi)))
    · apply moment_bound
      rw [base_sites]
      exact fun i hi => cap i (List.mem_append.mpr (Or.inr hi))

end SunFill
end

-- TailBridge
section
namespace SunTail
open SunLong SunSchedule SunTotals SunStart

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5500 in
theorem split_cost {q S A : ℕ} (lo : 1 ≤ q) (hi : q ≤ 31) (cost : 992*A ≤ S) :
    32*A ≤ S/q := by
  refine (Nat.le_div_iff_mul_le lo).mpr ?_
  calc
    _ ≤ 32*A*31 := Nat.mul_le_mul_left _ hi
    _ = 992*A := by ring
    _ ≤ S := cost

end SunTail
end

-- SunSheet
section
namespace SunTail

set_option maxHeartbeats 1200000 in
structure Sheet where
  l : ℕ
  g : ℕ
  J : ℕ
  z : ℕ
  S : ℕ
  w : ℕ
  u : ℕ
  bs : List ℕ
  cs : List ℕ
  routes : List (ℕ × ℕ)

set_option maxHeartbeats 1200000 in
def reach (k : ℕ) := 39*k/100

set_option maxHeartbeats 1200000 in
def nested (k : ℕ) := (k/2).factorial * (k-1-k/2).factorial

set_option maxHeartbeats 1200000 in
def guard (k : ℕ) (p : Sheet) : Prop :=
  let L := reach k
  let s := p.cs.length
  let i := SunLong.index k p.l
  let M := (k-1).factorial
  let T := p.bs.prod*p.z
  let count := census k
  50 ≤ k ∧ 2^p.l ≤ k ∧ k < 2^(p.l+1) ∧
  100*L ≤ 39*k ∧ 0 < s ∧ 0 < p.g ∧ 0 < p.J ∧
  s+count ≤ L ∧
  p.bs.length+1+count+2*s ≤ k/2 ∧
  2*p.J+p.g-1+count+2*s+2*(p.bs.length+1) ≤ k ∧
  0 < p.S ∧ multiple 31 ∣ p.S ∧ p.S ≤ M ∧
  2^p.w ∣ M ∧ M < (p.u+1)*(p.u+1) ∧
  992*(k+3*T+max (i.factorial*(k-1-i).factorial) (M / 2^p.w) + count*p.u) ≤ p.S

set_option maxHeartbeats 1200000 in
instance (k : ℕ) (p : Sheet) : Decidable (guard k p) := by
  unfold guard
  dsimp only
  infer_instance

set_option maxHeartbeats 1200000 in
def check (k : ℕ) (p : Sheet) : Bool :=
  decide (guard k p) &&
  radixCheck k (modulus k) p.z 1 p.bs &&
  rankCheck k (reach k) (census k) 0 p.cs &&
  routes k (modulus k) (p.bs.prod*p.z) p.cs.length p.g p.J (p.l+1) p.S
    (caps p.cs (nested k)) [1,2,4,8,16] p.routes

set_option maxHeartbeats 1200000 in
def batch : ℕ → List Sheet → Bool
  | _, [] => true
  | k, p::ps => check k p && batch (k+1) ps

end SunTail
end
-- SunKeep
section
namespace SunTail
open SunLong SunSchedule SunTotals SunStart

set_option maxHeartbeats 1400000 in
def FinishBlocks : Prop :=
  ∀ {k ell L s g J z S : ℕ} {bs : List ℕ} {D : ℕ → ℕ},
    50 ≤ k → 2^ell ≤ k → k < 2^(ell+1) →
    100*L ≤ 39*k → 0 < s → 0 < g → 0 < J →
    bs.length+1+k.primeCounting'+2*s ≤ k/2 →
    2*J+g-1+k.primeCounting'+2*s+2*(bs.length+1) ≤ k →
    Radices k (SunExact.G k) z 1 bs →
    0 < S → (Finset.Icc 1 31).lcm id ∣ S → S ≤ (k-1).factorial →
    992*(k+3*(bs.prod*z)+SunLong.charge k ell+k.primeCounting'*Nat.sqrt ((k-1).factorial)) ≤ S →
    (∀ {r : ℕ}, 0 < r → ∀ H : ℕ → Fin k, SunStart.Maxima r H →
      Enough k L s r (SunStart.occupied H) D) →
    (∀ i : ℕ, s ≤ i → i < s+J → D i ≤ (k/2).factorial*(k-1-k/2).factorial) →
    (∀ d : ℕ, d ∈ [1,2,4,8,16] →
      Scalar k (SunExact.G k) (bs.prod*z) s g J D 0 (S/d)) →
    SunExact.BlockAt k

set_option maxHeartbeats 1400000 in
theorem finish_blocks : FinishBlocks := by
  intro k ell L s g J z S bs D hk lo hi ls sp gp jp slots pairs rad pos div lim start rank nest plan n hn
  obtain ⟨r,q,H,mx,hr,q1,q2,round,unique,bound,size,already,guarded,cost⟩ :=
    ranked_selection hk hn ell lo hi S pos div lim
  let F := occupied H
  have count : F.card ≤ k.primeCounting' := by
    unfold F
    rw [← occupied_rows]
    exact (List.toFinset_card_le _).trans (by rw [List.length_map]; exact size)
  obtain ⟨p⟩ := place ls gp jp (by omega : bs.length+1+F.card+2*s ≤ k/2)
    (by omega) rad (rank hr H mx) nest
  obtain ⟨d,hd,sd,ds⟩ := SunInitial.cap q1 q2 div
  have cm : Common k r (SunExact.G k) F := free_modulus hr mx
  obtain ⟨w⟩ := p.certify (rows H) unique bound (occupied_rows H) sp jp cm (plan d hd)
  let ss := layout (SunExact.G k) z w.j w.ds w.ms
  obtain ⟨ext,perm,allow,guard,extSize,extMoment⟩ :=
    SunFill.extend (k:=k) (r:=r) (fixed:=rows H) (ss:=ss) w.fresh w.bound already guarded
  let b := mass ext + mass (base ss)
  let c := moment ext + moment (base ss)
  have extra : mass (base ss) ≤ ss.length + 3*(bs.prod*z) := layout_cost w.ready w.period w.ms
  change mass (rows H) ≤ charge k ell + k.primeCounting'*Nat.sqrt ((k-1).factorial) at cost
  have budget := split_cost q1 q2 start
  have sb : 32*b ≤ S/q := by unfold b; omega
  have st : 96*(bs.prod*z) ≤ S/q := by omega
  have initial := SunInitial.short hk sb st (show c ≤ k*b from extMoment) round.1 round.2 sd ds
  have sum : b + (S/q-b) = S/q := Nat.add_sub_of_le (by omega)
  refine SunBlock.build ext hk hr w.ready w.period w.valid initial perm allow w.flex guard ?_ ?_ _
  · exact sum.le.trans ((Nat.div_le_self _ _).trans lim)
  · change (n:ℤ) = ↑((b+(S/q-b))*r) + ↑(moment ext) + ↑(moment (base ss)) +
      ↑(bs.prod*z/2 : ℕ) + ((n:ℤ) - ↑(S/q*r) - ↑c - ↑(bs.prod*z/2 : ℕ))
    rw [sum]
    unfold c
    rw [Nat.cast_add]
    ring

set_option maxHeartbeats 1400000 in
theorem check_blocks (valid : RowsValid) {k : ℕ} {p : Sheet} (h : check k p = true) : SunExact.BlockAt k := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,modulus_eq] at h
  obtain ⟨⟨⟨a,rad⟩,rank⟩,paths⟩ := h
  obtain ⟨hk,lo,hi,ext,ps,g,J,wide,slots,pairs,positive,div,lim,w,sq,cost⟩ := a
  have count := census_ok k
  have start := charge_le (l := p.l) w sq
  rw [multiple_eq] at div
  refine finish_blocks hk lo hi ext ps g J ?_ ?_ (radix_ok rad) positive div lim ?_ ?_ ?_
    (routes_ok valid hi.le paths)
  · exact (Nat.add_le_add_right (Nat.add_le_add_left count _) _).trans slots
  · exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left count _) _) _).trans pairs
  · rw [Nat.add_assoc (k+3*(p.bs.prod*p.z))] at cost ⊢
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left start _)).trans cost
  · intro r hr H mx
    exact SunRank.enough hr mx (by omega) ((Nat.add_le_add_left count _).trans wide)
      (cap_tests _ (by omega) rank)
  · intro i si _
    exact (cap_after (nested k) si).le

set_option maxHeartbeats 1400000 in
theorem batch_blocks (valid : RowsValid) {k : ℕ} {ps : List Sheet} (h : batch k ps = true) :
    ∀ n : ℕ, k ≤ n → n < k+ps.length → SunExact.BlockAt n := by
  induction ps generalizing k with
  | nil => simp; intro n a b; omega
  | cons p ps ih =>
    simp only [batch,Bool.and_eq_true] at h
    intro n l u
    rw [List.length_cons] at u
    rcases l.eq_or_lt with rfl|low
    · exact check_blocks valid h.1
    · exact ih h.2 n low (by omega)

end SunTail
end

open SunTail Finset OMA.R_mo_507228_c2_R2
-- Scott Patterson with OpenAI Codex, adapted from sun-consecutive-lcm 5cb1ddc.
open SunTail
section

namespace SunTail

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
def sheets50_69 : List Sheet := [
  ⟨5,2,10,49,12141184409450022466646838146438120755472189116341600,46,24663370897634158574541304037050,[25, 25, 25],[814781093332701872511147197199327930194560395190848611942400, 9910671653735160377207203250105858965419618612629521563648, 518247394263461282899959970591367737386106374029632864256],[(13, 3388992659248921), (13, 3388992659249049), (13, 3388988423264153), (13, 3388992718229913), (13, 3388992659249053)]⟩,
  ⟨5,3,10,50,339953163464600621385382574435017454694757364633562000,47,174396368086360611696209329639024,[25, 25, 25],[22813870613315651914867130775729463204736633496192122093568000, 2219990450436675874337078257027042185043552598078600498905088, 8647769198759997562787469472764443433972060566086523813888],[(13, 3388992724260665), (13, 3388988429293337), (13, 3388988429293465), (13, 3388992724259225), (13, 3388992724260637)]⟩,
  ⟨5,2,11,51,10933190731500156009237053977264816450251551667162824400,47,1245439180886558699493562057691804,[26, 26, 25],[733714009886304485602672199120923659144894146620603248515481600, 1202501834384724381013342400607915856216984004704701850027294720, 457085994520573354498001520681129639735815723241851884404736],[(14, 54223814902272825), (14, 54223883621750681), (14, 54223814902273917), (14, 54223814902272829), (14, 54223883621750685)]⟩,
  ⟨5,2,11,52,226748760030888612866810325801983753584801801457907927600,49,8980989654316715588967781706572076,[26, 26, 25],[15216851699081539720027424268041018649531976560993744837830246400, 194838049924219458643116828015890123553546434839868691489751040, 10188442842675092207827009553898985135572327665455982369046528],[(14, 54223881969194777), (14, 56475613138900889), (14, 54223881969193369), (14, 54223881969194781), (14, 54223881969194909)]⟩,
  ⟨5,2,11,53,7532968414003607478633441661190715963954856873487471466000,49,65382591597917144387816492317568177,[27, 27, 27],[505528952811663789792994542292781835687675392062335928315674624000, 1657047527782150194455910407515392444763699108424558228529223827456, 306358738055262296848430366600456083080955603613906534116918034432],[(14, 54223882036042649), (14, 54223882036042621), (14, 54223882044431165), (14, 54223882044431133), (14, 54223882044431261)]⟩,
  ⟨5,2,12,54,203390147178097401902709499786053488396978069041502804505600,50,480461962427038942460267525096444474,[27, 27, 27],[13649281725914922323042273052650292649558379246288822063184897638400, 22370141625059027622911791942883962344986844347310745506851915300864, 8077818288566486341873279773232341385785720218487859934127980544],[(15, 867582112715100985), (15, 867581013069256601), (15, 867582112715102077), (15, 867582111540695869), (15, 867582112715100957)]⟩,
  ⟨5,2,12,55,11186458094795357104286153544210674780309200007570339175660000,50,3563201278858419461033351267854721464,[28, 28, 28],[750710494925320727742973295281552161179999981256836862173239050240000, 1230357789378246519220237923124694963265556947514406124944613749817344, 257350759114985790440706682179852856112413251543171801600467679576064],[(15, 867582112610245401), (15, 867582112610245529), (15, 867582112610245501), (15, 867582112610245405), (15, 867582112610245533)]⟩,
  ⟨5,2,13,56,126525808097235845905533865303201652651103029110465760597553600,53,26664556771205919519070097139612996000,[28, 28, 28],[8491003248087499158799429014026878472338112630562287704597783275110400, 3479028219446862651492723795760052639114207479871872042856966258688000, 6938744503507985304822611222395274679754488892026677648886270357667840],[(16, 14457756937789234073), (16, 13881296185485810493), (16, 14457756937789233949), (16, 14457756937789234077), (16, 13881313777671853981)]⟩,
  ⟨5,2,13,57,4463396779823347484590805006751559863583279769545634029946096400,53,201312988912482288333668455069536465757,[28, 28, 28],[299533487475202970368146428848609512673068874728389295909424510638489600, 981825515923840722333488934510166904536563789122505246514886969328140288, 205365905773758660770792685051558728295906797953559394646453635835232256],[(16, 13881313775457262489), (16, 13881313775457262461), (16, 13881313775994133277), (16, 13881313775994133405), (16, 13881313778208725917)]⟩,
  ⟨5,2,14,58,129438506614877077053065017463785826527186711481183472722686999200,54,1533154046820761769413164705689608744377,[28, 28, 28],[8686471136780886140671661040134827957540565323397980229994511543880908800, 28472939961791380947656148863950268337136808230344211765410946918392004608, 5955611267439001162349844030697988965035560835826552996115027489917501440],[(17, 222101020408389950361), (17, 222101020408389950333), (17, 222101020408389950237), (17, 222101020408389950365), (17, 222101020442749688733)]⟩,
  ⟨5,2,14,59,7636871890277747546129598908189577649903582580768277845934396548400,54,11776379687564843276211019969710858039009,[30, 30, 30],[512501797070072282299544979504242852724819136525547373477024370888645017600, 860110570365794035666657612721896532552464710149507622744949274533646311620608, 175690532389450534289291938214293760223969423594555850711853341646488862720],[(17, 222101020425569819417), (17, 222101020425569819581), (17, 222101020425569819517), (17, 222101020425569819421), (17, 222101020425569819549)]⟩,
  ⟨5,2,14,60,114553078354166213191942542994555294053130665339718012302882043716000,56,91219444817107882594696857529818207676198,[30, 30, 30],[7687526956051084234493078013635763969091554594512649885984437879779098624000, 25198551866185372138671292848793285225191267300835318448297261168016983326720, 5270715971683516028678691861501005815547809812087459369853826978007803232256],[(17, 222101020423959206809), (17, 222101020422885464957), (17, 222101020423959206685), (17, 222101020423959206813), (17, 222101020422348594077)]⟩,
  ⟨5,2,14,61,6987737779604139004708414006307303482760785934208048575159892393602400,56,712446639319201784948673912308403605115342,[30, 30, 30],[468939144319116138304072315204971971631319927791880879535798996896897931673600, 768555831918653850229465510195088506642880291387461620750093106309878832431104, 160756837136347238874698235648290430346088205405008722045938259014994848907264],[(17, 222101020424831621913), (17, 222101020424965839769), (17, 222101020424965839741), (17, 222101020424831621917), (17, 222101020424831622045)]⟩,
  ⟨5,2,15,62,216619871167728309145960539999438821914540236279601383575768513192461200,57,5609810447812647575362248801595614968784558,[30, 30, 30],[14537113473892600287426222028188899976183100339015635224598082847315084496076800, 23825230789478269357113398458491410972489588263687596782952043590990151286784000, 4983461951226764405115638536950568844641992479372517996924359146410688330596352],[(18, 3553616326800527186713), (18, 3553616326800527186841), (18, 3553616326800527186813), (18, 3553616326800527186717), (18, 3553616326800527186845)]⟩,
  ⟨6,2,15,63,13647051883566883476195508504396804522376510480191613947567847389096383600,57,44526490041372451122965980435912297622389065,[32, 32, 32],[915838148855233818107851617632408556726750198609753714347833801207624289904230400, 768506644345411056383049470078841577127327797901265293514720051164441292949789081600, 156979051463643078761142550469572999658331521754486741873257629537627179096997888],[(18, 3553616326773683641209), (18, 3553616326773683641113), (18, 3553616326773683641277), (18, 3553616326773683641213), (18, 3553616326773683641117)]⟩,
  ⟨6,2,16,64,148672736873690461796332846858427195421261856113468143816054342194941728400,63,356211920330979608983727843487298380979112523,[32, 32, 32],[19486832967508356208568938903427769358255634004504496546257874740175402224844800, 33488840548200632411380500780907639121294356456903140745487565297502340680622219984896, 4375281293450651599976548618506112948784880842542315980387970538339218344187527168],[(19, 59219044469830940744637), (19, 56857861228808434998205), (19, 59219044469830940744509), (19, 59219044469830940744477), (19, 59218972412236902816669)]⟩,
  ⟨6,2,16,65,4162836632463332930297319585221552139481183794610014991326141783370717868400,63,2871872314724746021942727901945240734448707786,[33, 33, 33],[545631323090233973839930272674159282026077722327123884943100055829966732446924800, 1831420967479722084997371080664466207777773603607190316191088617611918042381074563072, 10529503840970588067568367791529136456114796527472057533273770951241065242633597876174848],[(19, 56857861228344578528637), (19, 57448157039115601040701), (19, 56857861228378938266909), (19, 56857861228378938267037), (19, 57374370062408445975453)]⟩,
  ⟨6,2,17,66,158187792033606651351298142706375127998518481649556180479070343982867879333200,64,23331200978034608323876057832648816217523382535,[33, 33, 33],[20733990277428891005917350160810000777021814426770627687752708126522458679961190400, 35632126343285472885708851400311817464405922391789705830781842645185415428904207962341376, 4655299296231493302375047543187548825388474463593329827253608215882391837515366531072],[(20, 919170512617603279477693), (20, 909725779654337890212797), (20, 947504711523617243781949), (20, 909725779656262035561245), (20, 909725779654337890212765)]⟩,
  ⟨6,2,17,67,4587445968974592889187646130002902933233256432425056920708614843141456998952800,64,190974110596668796970008672429388554580114244205,[34, 34, 33],[601285718045437839171603153551740493264749387110817060711119564720237051766741401600, 1033331663955278713685556688698460172235518120709428298492759696710616808060817118985191424, 6916458036703687574566615241292414193114931321882209838428537818002592443290454798534443008],[(20, 947504711517157612968893), (20, 947504711517157612968829), (20, 909725779653650695443741), (20, 909725779653650695443869), (20, 909725779653925573352349)]⟩,
  ⟨6,2,17,68,178910392790009122678318198959415565747380211895158770188180313106149691530282800,66,1574812859496908794403637793960093262759360945119,[34, 34, 33],[23450143003772075727692522974008517033640619133522250326105169999449252368257227161600, 40299934894255869833736710834305073097369314578933227608413508404351343203151143292645670912, 226268508038616966983976652722406469150234347712978308192401535827042393009054243275369611264],[(20, 909725779653770954529725), (20, 909725779654183271388541), (20, 919170512619922561817405), (20, 947504711516728116239133), (20, 947504711516728116239261)]⟩]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem tested50_69 : batch 50 sheets50_69 = true := by decide +kernel

end SunTail
end
section

namespace SunTail

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
def sheets70_89 : List Sheet := [
  ⟨6,2,18,69,5367311783700273680349545968138562603167786670627155004417814961765206448158811200,66,13081378078327271990661335578798848847474255303826,[35, 35, 35],[703504290113162271830775689135857677522408134492442460739051842668489139573071701606400, 295165538776288109133813800020535011229888217042872657535176066332407837714858046822285312, 19290279981715581770149747389493383917675455122688438763058582900673454130340541056461580533760],[(21, 14706728201919035866993981), (21, 14668949270049481635517725), (21, 14668949270049481635517853), (21, 14706728201914637820482973), (21, 14555612474467207220157341)]⟩,
  ⟨6,2,18,70,214692471348010947213981838717743042238103152481401062998563173840304027279797364800,67,109446661301155695857080695109221322834464193656741,[35, 35, 35],[28140171604526490873231027564412016032232656402042200129347672321596329463617600199065600, 48359921873107043800484052993607611366784147371149278636137653022959598895598117271844289511424, 385805599634311635402994947775851928048591065164780533268967866352519875495680399857358999650304],[(21, 14555612474459785516669885), (21, 14555612474459785516668221), (21, 14706728201918211233273117), (21, 14555612474460335272482205), (21, 14555612474459785516669853)]⟩,
  ⟨6,2,18,71,6655466611788339363633437000204382663515173301144122209532260885737329029884909401200,67,922213960297642814598347871007016379244405330655250,[36, 36, 36],[872345319740321217070161854490788844472260794927562386247812498815363190605074845034086400, 366005268082597255325929112009656451416991571423641027817776183881969539433381466349034799104, 23919947177327321394985686761938746150718697624595035419626390131542178384357436228208977602674688],[(21, 14555612474460455531566397), (21, 14706728201912009300497693), (21, 14706728201912009300497821), (21, 14555612474460060394575261), (21, 14706728201911734422592413)]⟩,
  ⟨6,2,19,72,272874131083321913908970917007784776339874658094001235140982008011115433564292500315200,70,7825244940376376925358096892704591704511772131306815,[36, 36, 36],[35766158109353169899876636034044366204420051185696929892398793754032922108138946601313894400, 120049727931091899746904748738905586866728423790311600380448007552589069566145659639622143049728, 822820580211276214520862121504349470736933564535336394676222893814616463497937747568277944348442624],[(22, 235307651230702374848681341), (22, 235307651230592423685903645), (22, 235307651230592423685903773), (22, 235307651230585826616137117), (22, 235307651230588025639394205)]⟩,
  ⟨6,2,19,73,8731972194666301245087069344245537556432984358882830046988664000910275197480663787238000,70,66858922078602825324590583356376523422703411874063526,[36, 36, 36],[1144517059499301436796052353088951098596784125887490299918898167927311590684185563920859136000, 480198911724367598987618994955425731098840233509363407781593536064560130647111300365666714910720, 31382970696653445670221221031582364951465783501298253551532845415626100236080463795728729284450189312],[(22, 232889799591360691435328829), (22, 232889799591360691435328797), (22, 232889799591360691435328925), (22, 232889799591367288505095581), (22, 235307651230596546854509469)]⟩,
  ⟨6,2,19,74,366742832175984652293656912458266060919666692354519865004221938680143384867086745933053600,71,575142194723999224356836312510183507170717503745407529,[36, 36, 36],[48069716498970660345434198829729849136862552700291627745833377946683753741298793962937201459200, 161346834339387513259839982305002580949215070615432118614644622643475876322138681749298433553858560, 1105870859803955232316038691301252627315330611230638772504090856004610575964460432086978427005314269184],[(22, 232889799591360416557421949), (22, 232889799591360416557421853), (22, 232889799591360416557421981), (22, 235307651230590087223694749), (22, 235005419775686017613159325)]⟩,
  ⟨6,2,20,75,12102513461807493525690678111122488387036760338761399558986559196437476323428483269815465200,71,4980877514193196669713282991946078429827937232372941867,[38, 38, 36],[1586300644466031791399328561381046797865682251122134162995486286995452896664418159141252654694400, 665555691649973492196839927008119609122441434119975573022229124868975678846346405105513018662322176, 43496797385561675698926612349766592729542855870207333508565850238760390174813398059224582101670605881344],[(23, 3764922419689430400462869821), (23, 3764922419689430400462869789), (23, 3764922419689430400462869917), (23, 3764922419689439196555892125), (23, 3764922419689439196555893661)]⟩,
  ⟨6,2,20,76,520408078857722221604699158778263443465053767775624259603843626308562710573799087499107908800,73,43422283469044442400520987277954690033900570230313299933,[38, 38, 36],[68210927712039367030171128139384546061851527449886622954794991787515931600328993996683071822233600, 228951157927590881315712934890791580574110202456121368602583589336063717969739357263335303193693257728, 1569230750061812474656458902956428939567469104669531302909209509088339564564669768979550819648508155396096],[(23, 3726236793461772987110643069), (23, 3755251013132517490233824541), (23, 3755251013132517490233824669), (23, 3764922419689434798509381021), (23, 3726236793461772987110644637)]⟩,
  ⟨6,2,21,77,17693874681162555534559771398460934259925456146045938464751920924020243345081993121007168989200,73,381028991060110634246276414878912279469899189376847948137,[39, 39, 39],[2319171542209338479025818356739071575316949387974533246451963779353181335726587002356651653752422400, 973042421192261245591779973285862962611854001858508392058104342149104302293070459580317047246800551936, 63592317777691169871830707255358241885919068022182779301247508784236946335297807483462037527671713459863552],[(24, 59619788695388372191816832317), (24, 59619788695388372191816832285), (24, 59619788695388372191816832413), (24, 60238758715030921591778039197), (24, 60238758715030991960522218397)]⟩,
  ⟨6,2,21,78,778530485971152443520629941532280828285447843996143913502149379463974973284641625805714418031200,74,3365156932181068109459677272856044111292549448241189337343,[39, 39, 39],[102043547857210893077136007696519112725030219808262575030553723465102127698364547177606600200185446400, 342510932259675958448306550596623640028045095280629762724833230269343561630730804805717088385103000764416, 2347569202092471462086062518822813824436946899772737211072504154018512587502280803202611988718167274941317120],[(24, 60238758715030952378103616893), (24, 60238758715030952378103616797), (24, 60238758715030952378103616925), (24, 60161387462575616110922421661), (24, 59619788695388262240654056349)]⟩,
  ⟨6,2,21,79,46981808304847332768025158180464442597263030174549481363118419053879999799131460153744744787935600,74,29910169058002623210200515287548862104836069367192860122492,[40, 40, 40],[6157999578132949600570593533029835420108459891038549621226657422230159333671758745271631188844294963200, 10582749198488642475378906115425831834838450706201302056034603485865155939096252964846211024591797733208096768, 84427016052996016125338655984387607139306216278133190283912423193462879147953940972897853350865339992135172096],[(24, 59619788695388257842607543741), (24, 60238758715030947980057105725), (24, 60238758715030947980057105693), (24, 60238758715030947980057105821), (24, 60238758715030947980057107357)]⟩,
  ⟨6,2,22,80,1226185515404565098544992157913342199975894070546752423001488102157622475190217452848513029123881600,78,267524684928818862621490012042605003730753817304274266583374,[40, 40, 40],[160718587875107156596489212122017588835240387614703933587651048526003893068132181979760299753325409075200, 539454718308989634556082817189682187037455264671817515574919288921904795703616423980823098828882661301288960, 3697421493295642552785548467145931458158259280062199351002445090615738168541320666015952686837752407250111037440],[(25, 963820139440495132496541635965), (25, 963820139440495132496541635869), (25, 963820139440495132496541635997), (25, 963820139440495097312169547165), (25, 963820139440495132496541637533)]⟩,
  ⟨6,2,22,81,44142678554564343547619717684880319041493800994746430066065825061593495868508602963636400656785594000,78,2407722164359369763593410108383445033576784355738468399250368,[40, 40, 40],[5785869163503857637473611636392633177406675483983404081619379822473182690477159607649750306886201376768000, 19420369859123626844018981418828558663996101639863578483636756775703073024487125841072165741976650108154937344, 133107173758643131900279744817253532018356900224669281294601819578982763295854971588712066443721391775902540496896],[(25, 963820139440495268835983480189), (25, 953916619126212121083674219805), (25, 953916619126212121083674219933), (25, 953916619126212226636790486429), (25, 963820139440495268835983481757)]⟩,
  ⟨6,2,23,82,2030563213509959803190507013504494673967418365290505563747279724424112020160885569820697282898369268000,79,21802851503903891305843592056331800458090082265244558375673041,[40, 40, 40],[266149981521177451323786135274061125906257459975357145251483448039717210706527593407538434264055056695296000, 893337013519686834824873145266113697689756153492701965234377426413874884551241606225681886193552481192345862144, 6122929992897584067412868261593662466990660991288591916971010992920044258146598372348725284727774645345662778998784],[(26, 15421122231047924371744479892861), (26, 15262665906019394007707531728157), (26, 15262665906019394007707531728285), (26, 15262665906019395696557391992221), (26, 15421122231047924371744479894429)]⟩,
  ⟨6,2,23,83,75130838899868512718048759499666302923720958909991348247723114539987383655981727051026243767186770813200,79,198633430462262788036763464177703883166690275063913206990548481,[42, 42, 42],[9847549316283565698980087005140261656817953526250385997525564068985226350556836928032111823052704424027750400, 33053469500228412888520306374846206808769341987008721983807189081947031708583501404123558537033651069522697781248, 226548409737210610494276125678965511239232757861718491137462911014244240352052642002322180024698734616724259687366656],[(26, 15421122231047922471788387095933), (26, 15421122231047922471788387095837), (26, 15421122231047922471788387095965), (26, 15421122231047922612525875451293), (26, 15262665906019393796601299196829)]⟩,
  ⟨6,2,23,84,3531149428293820097748291696484316237243416764951183717069294603253643304096993590854113099114090393224400,81,1820505461284132832359203813645046756110583331925714370170257092,[42, 42, 42],[462834817865327587852064089241592297847969122215681552163706582237661535154601143940430312127082056020708556800, 1553513066510735405760454399617771719936722376108932455959061437824706087984222308285789548556233015281563272740864, 10647775257648898693230977906911379027726896656594819569832364122745185135479329299015148699514016440545978152453668864],[(26, 15421122231047922643312201028989), (26, 15421122231047922643312201028893), (26, 15421122231047922643312201029021), (26, 15421122231047922572943456851357), (26, 15262665906019393968125113129885)]⟩,
  ⟨6,2,24,85,134183678275165163714435084466404017014054393284463729787053431252512882231962685264116928078830436584235200,81,16784231035053557904028966906346483792025484094796637394973403970,[42, 42, 42],[17587723078882448338378435391180507318066137436581229990648667341129368499907813082938333997148462983968876134400, 59033496527407945418897267185475325357069520258324583286409785550230693675285963544350661041593939570672661145059328, 404615459790658150342777160462632403050017349616099081585949357255453549154386172134854408055235929597098339989782003712],[(27, 244202654496310303560370554262909), (27, 246737955696766762363363960673565), (27, 246737955696766762363363960673693), (27, 246737955696766761237464053831069), (27, 244202654496310303560370554264477)]⟩,
  ⟨6,2,24,86,6440816557207927858292884054387392816659780647991140325778507327083408252333534481961187412080926639901702400,82,155650555359345674201535001388480503193835670087005087695666582899,[42, 42, 42],[844210707786357520242164898776664351265230769093494744780440512375476486449861031619616756476271216545195936972800, 2833607833315581380107068824902815617132812480579322488805682428631970653827303076477500832390725246991342401375698944, 19421542069951591216453303702206355346356113928497057982004459568822271494779757501236845577742868643445670947547225522176],[(27, 246737955696766760463407867876733), (27, 246737955696766760463407867876637), (27, 246737955696766760463407867876765), (27, 246737955696766760604145356232093), (27, 246737955696766760604145356233629)]⟩,
  ⟨6,2,25,87,432387001350299730901321743808002580134408055001861065476005964475465835141507026254534104523554143396504023600,82,1451811729660401840498379775717372701145990271033308799231637667601,[44, 44, 44],[56673829040986486328698043604402514183377132585203933574071053775728257943667608945234294148111288683266575381299200, 97396063648420295438423977088704689515757414887846842266001748378285125820704461713467649017198369503459044377258656530432, 777005943816389015174143468189773400704177574875825419333969248395492769852666845553612485512868523126392275280704296714240],[(28, 3907242471940964829944331104015805), (28, 3947807291148268178673524954486077), (28, 3947807291148268170792225606587677), (28, 3947807291148268170792225606587805), (28, 3947807291148268178673524954487709)]⟩,
  ⟨6,2,25,88,12308400440824350137197701427934307672630364975617596825919625874092999812390696263627450717813026718880058353600,85,13619201234191322393627253212934023042404388731461906952430812397994,[44, 44, 44],[1613286662579729221182777121562205575267007198084149651166937202569117671409673340666177220485189038097047008523059200, 5415024569466076017384608524389280644337955632965061794564732215496527309270389349751528313532258581343307183112639741952, 34532855727246222447955501098190751655267241391467067880781563920307049535323142969773809049052161010738267521142189581139968],[(28, 3907242471940964829381381150594429), (28, 3947807291148268169103375746323773), (28, 3907242471940964829381381150594461), (28, 3947807291148268167977475839481245), (28, 3947807291148268169103375746325405)]⟩]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem tested70_89 : batch 70 sheets70_89 = true := by decide +kernel

end SunTail
end
section

namespace SunTail

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
def sheets90_109 : List Sheet := [
  ⟨6,2,25,89,492336017632974005487908057117372306905205228526997754106808285723337607221757844385435278698887629958827199079600,85,128483287477042947436606854413089420338280480054241478815100633956558,[45, 45, 45],[64531466503189168847311084862488223010679059713490649626287575626329306853770244179287772849620599433963398637761331200, 216600982778643040695384340975571225773514102810925644758431885083078998922852072857044992649051759513660706433998277050368, 1484582675827099632585690534996653802674652006661127012848876361355500576024371501907991242500021882727649571732032428374491136],[(28, 3947807291148268168470057048724861), (28, 3947807291148268168470057048724765), (28, 3947807291148268168470057048724893), (28, 3942736688747355250864070235903389), (28, 3907242471940964827622162546154397)]⟩,
  ⟨6,2,26,90,24616800881648700274395402855868615345260137499403511072288100247961828062894989700819192423248716422336187995436400,86,1218899489080933816973227253068021382231629321448981884930371490328689,[45, 45, 45],[3226573325159458442365554243124411150533936742321817003266945875700852727859772090065773189300055758908448832937839820800, 10830049138932152034769217048778561288675650619452117752937391288600823783509245771807964749499024543704179396436041639395328, 69065711454492444895911002196381503310532820580462969894505567935751238556283964691618114308473098129476378985589499480391024640],[(29, 63164916658372290696646812686472573), (29, 62515879551055437243080500645319997), (29, 63164916658372290696646812686472605), (29, 62515879551055437243080500645320093), (29, 62515879551055437243080500645321629)]⟩,
  ⟨6,2,26,91,1733441650348358372682053377535001383771610044939539519488159280595392299224158179790392564768549472798849181884588800,86,11627560052213890684239693812535151882288553865765313903995958273943586,[46, 46, 45],[227205663994460028624182100300267701373712471810315323898352013226199259443908860941486334249343316498690759967976823193600, 390461306146835206514118916268502543792089204758573236071970680658724899844353274707224541946164474166955041965367494585228460032, 3115020713789622643778217034690142512289813278845237327654071983207162077737685179336401078660933312923694506286409877276176941056],[(29, 63164916658372290693832062919366077), (29, 63164916658372290694957962826208573), (29, 63164916658372290694957962826208541), (29, 63164916658372290694957962826208669), (29, 63164916658372290693269112965944733)]⟩,
  ⟨6,2,27,92,51473730643527432273760787371621274686938889486604804590141956145611282144916494405119112649315022121372858993270630000,88,111527638075238136262755547542307772029800712447380847367329167783382104,[46, 46, 45],[6746764822908427602986373922373143715766454122788264947239086475917561973298494754667772333171018579492583373965968015360000, 22645632749507129904702432848995971654620759917595479210359066391074690984998215223657215243364705435371367170101596901181751296, 144416402651343702277349905592633723422323965037875002028167665501520663976192723286371221718269054989204602108902892296891434795008],[(30, 1000254072816886995871273611815671165), (30, 1010638666533956651560680168701678909), (30, 1000254072816886995871273611815671197), (30, 1010638666533956651560680168701679005), (30, 1010638666533956651560680168701680541)]⟩,
  ⟨6,2,27,93,3707831690095138559166912174547367959887473319594855327936074354490046249789333843125608111292293176649524501850281486800,88,1075533591796017115343430456551200439746548977577162936545074776552498754,[46, 46, 45],[485992915284150001227125512542272613238370902945936877543237137791719342052387565486159706363303451249806475506520095037849600, 835196733848080506733700361898326941171278681366352810950928430212900221561156415044860067006782737532750135495169991572117899968512, 6663029306796002835041606237202214833787909585385559942844627453186033612532495838776348706159189936084422369359139295257700329324544],[(30, 1000254072816886995853259213306189245), (30, 1010638666533956651110320205964629309), (30, 1010638666533956651110320205964629277), (30, 1000254072816886995853259213306189213), (30, 1010638666533956651137341803728852381)]⟩,
  ⟨6,2,28,94,174268089434471512280844872203726294114711245065724249856709604844994822884128762700688792386193897003776734899655755233200,89,10427685057848376925507942191442630012584828624363222101172323570579332599,[46, 46, 45],[22841667018355050057674899089486812822203432313254608877218641326243161425068525184704681395643206468079024196767679149925990400, 39254246490859783816483917009221366235050097809050165032380499334894544199871186870702211112510886949813971218273787955637179813724160, 313162377419412133246955493148504097188031748796551543015300239130794279676043008077900874941509651743561427881481102895699253568471040],[(31, 16170218664543306417476892919282390461), (31, 16170218664543306417621008107358246205), (31, 16170218664543306417621008107358246173), (31, 16170218664543306417621008107358246301), (31, 16170218664543306417476892919282390429)]⟩,
  ⟨6,2,28,95,16555468496274793666680262859353997940897568260078644613642872503313635246068121530188850509716991288661996946097163992847600,89,101636501751285493870798488028947073709983082260934656117721845292980988580,[48, 48, 48],[2169958366743729755479115413501247218109326066985028106799398584754324798972640825204913014009625482187505263718847478870520627200, 122196899156186872629361774293025744235061552319439501476472128625918481781009592123454330181111887654397582881438061290837301689433425182720, 14875212927422076329230385924553944616431508048819143676835970276320602057385400998618874492514959299605295671402597907153999252611399680],[(31, 16004065165070191934066478578617144669), (31, 16170218664543306418179454461152187837), (31, 16004065165070191933634133014389577021), (31, 16149449477109167107232986911607739677), (31, 16170218664543306418179454461152187805)]⟩,
  ⟨6,2,29,96,256202052586332255643751422373115948865189651249336888514923649644728043004753872786294461799411903355735099518239434121355200,94,995830274128553338795685900500337369492022050359737013283228306377142743139,[48, 48, 48],[33580915436595741411737786433289053649658137968553084651428072606233794052719099613845187696972516996642910964054679109154268774400, 112714923126900819931351988306890213571523468881285273020025104549149189605070366826784031800706318765274766347774005126634244776394752, 718808959907028457718335669702817166403976237832827042373397257276744172962300531949289298643499643640667498238610157820402354299265351680],[(32, 256065042641123070938434358606384977277), (32, 258723498632692902691159501754586748221), (32, 256065042641123070938434358606384977309), (32, 258723498632692902691159501754586748317), (32, 258723498632692902691159501754586749853)]⟩,
  ⟨6,2,29,97,11272890313798619248325062584417101750068344654170872310295197031237100035736607361389841857359049991031894853596677101885905200,94,9807790764615756210934052418079289148346460527555220609613824741800936687334,[49, 49, 49],[198314783658640372537394161980312335317597823199315257624616285614242345268712078897816469028737092161990990598588154375667805214131565363200, 1327391704985359859323746200623187066689894082562946801585796725019914447619322943321278302380434887646891245186399346879214500645976592613376, 62466373877530499692877838304690751713666267409090330761648245623228301934583685573032951165448683400089942219720718263083124281038602240],[(32, 258723498632692902693465344763800425819), (32, 258723498632692902725747146892792141143), (32, 256065042641123071053726509067069658449), (32, 258723498632692902725747146892792141145), (32, 256065042641123070947657730643239736665)]⟩,
  ⟨6,2,29,98,608736076945125439409553379558523494503690611314500397304305995209774833300332994818327651762257374263594813879500241232127866800,95,97092175013660332284448160034192795594426266264944604365617979012105653222056,[49, 49, 49],[10708998317566580117019284746936866107150282452574317678596099315313522968775810902648646556595700488589196529695377084072345323095016131788800, 71679152069209432403482294833652101601254280457136049042453832495341433254523607250999029815860755292526103416344904871901832444516811847761920, 3373184189386646983415403268453300592537978440031438045829062645371060921072937841522422896128451474257335558447644196007295067931300331520],[(32, 256065042641123070945351887634026042715), (32, 256065042641123070945351887634026042711), (32, 258723498632692902691159501754586731857), (32, 258723498632692902691159501754586731865), (32, 258723498632692902686547815736159343961)]⟩,
  ⟨6,2,30,99,27393123462530644773429902080133557252666077509068121173984752279344121773501810871844503973095740900240606417612760368925396462000,95,966054943799492973133000870362309068674974070396662776244736194062917963496762,[50, 50, 50],[481904924290496105265867813612158974821762710364359573006047793325852505485442240886167108656284758193860620676524131028252559229436341256192000, 3225561843114424458156703267514344572056442620561184428519930977143053946349164831554441501848422860629223142889194935357010347990986866791809024, 151793288522399114253693147080398526664209029800947045300400992820748243332807749359023492183344840662655150091022223154067997101634436988928],[(33, 4097040682257969135088736713996997858651), (33, 4139575978123086443021658539925968885079), (33, 4139575978123086443021658539925968885073), (33, 4139575978123086443021658539925968885081), (33, 4097040682257969135088736713996997858649)]⟩,
  ⟨6,2,30,100,1506621790439185462538644614407345648896634262997668547251881141205910268571275261030806447457703073854944227376127603689253964620000,97,9660549437994929731330008703623090686749740703966627762447361940629179634967623,[50, 50, 50],[26504770835977285789622729748668743615196949070020810074909328080726190511817539138114260747619438778309255595968331566973725592294363412561920000, 177405901371293345198618679713288951463104344130738194406125676638049638592049416308057867509190654850812502526491193885651409471359421381724864512, 8348630868731951283953123089421918966531496639046113328947028741019856214066524059542387304723862212210643092678541056374979508553834504912896],[(33, 4139575978123086442947871563631130678619), (33, 4097040682257969135121018516125989573975), (33, 4097040682257969135121018516125989573969), (33, 4097040682257969135121018516125989573977), (33, 4139575978123086442947871563631130678617)]⟩,
  ⟨6,2,30,101,69304602360202531276777652262737899849245176097884236494952420901063477800708966964784229468395756649140399274698305764212067335751200,97,97087320283538361860527309219842556706614048406497393159303888737041105661341886,[51, 51, 51],[1219219458454955146322645568438762206299059657220807436450817297801603026018578508708629091382555608650680571482977663073890780838302742907925299200, 8160671463079493879136459266811291767302799830012954097070916989615762716843038764066581842148783026445277589336181890596709924525741655238983548928, 384037019961669759061843662113408272460448845396074019730674644329838196155382841360893652246797979568901094572449582375125762360655763359137792],[(33, 4097040682257969135012643894692945958235), (33, 4097040682257969135012643894692945958231), (33, 4139575978123086442945565720621916984657), (33, 4139575978123086442945565720621916984665), (33, 4139575978123086442940954034603489596761)]⟩,
  ⟨6,2,31,102,3881057732171341751499548526713322391557729861481402305381701359171771263449537736038396448132409894713203413775958465065584767216248400,98,980533870655936423948625541326149462775640364901662691744776797397063645922018558,[51, 51, 51],[68276289673477488194068151832570683552747340804363194424661656102836253585032661903781041541166124136284208994563266471981240607987957095679288934400, 425208579143323387019770639966868663269048362375964184831099503416781655290092417755644132815290321517743834638484323352949918702019973403368100986880, 20010097984598530191944857572900730987686807925569028495983449338898038809493424272137683488015845942189481952144469020877937979843586144895762432],[(34, 66233215649969383087092158041803252929883), (34, 66233215649969383087092158041803252929879), (34, 66233215649969383087092158041803252929875), (34, 65552650916127506160017834874350040094041), (34, 65552650916127506160165408826939716506969)]⟩,
  ⟨6,2,31,103,309980605349317036206185898612735261830672977050643281654596559202017720617769651145639585716232239617162064813584042122888993446138433200,98,9951331929187258502732236960185323062286269196016882430577798916700031964531492841,[52, 52, 52],[178691652959137917865270383709596338345317135381948628310406673937611754370520111089846239434100854545247600351002495104380005416549935726810229932399001600, 21752404557522753793795391696644633873656952741630791779520703357064293028499794406418444689353466249360617464941629145491065566605387179006193324523520, 1023657019041339585678639778286029161524960481401186453433258039269462299632455724382859272806367442804398060440459354508113788269802863446007480320],[(34, 66233215649969383087018371065508414723413), (34, 66233215649969383087018371065508414723419), (34, 65552650916127506160197690629068708222291), (34, 65552650916127506160197690629068708222289), (34, 65552650916127506160197690629068708222297)]⟩,
  ⟨6,2,31,104,10397353664487024552267290503064990686983158298908611742545569097424341764398824243867458569570076533767192685913316683228536467912674722400,101,101484071386329527885209097242248445236636861390059750092770501250120539741035912275,[52, 52, 52],[182912180035246190871908578759456861237810126014887853780970664194645138278071858086963868118787766242292253752230277305785367853581481232768526870118400, 1139133783524963353825965544471241148897780562805200926086142375765951781035399620988602712200934606246661200196343645802792864114747980543807077593645056, 53607052500739462384220273437801058316012958432599092038294299484978695277363897889786806976142468187629058301827491484717095493806684311082193911808],[(34, 65552650916127506160089316007635664606555), (34, 66233215649969383087016065222499201029463), (34, 65552650916127506160089316007635664606547), (34, 66233215649969383087016065222499201029465), (34, 65552650916127506160089316007635664606553)]⟩,
  ⟨6,2,32,105,499072975895377178508829944147119552975191598347613261023760400664291422995772833396523448363603190008101538291870272480820709722793692188000,101,1039902283024847917130442479668355681880681037149513624575745076720460749316250325718,[52, 52, 52],[8779784641691817161851611780453929339414886048714615176204133989552080227451480742638898425113888431333663055916542046124989380603527715645647600222208000, 58766235627697823506731271922116667332696091601495324392078001178536352008564858439168114959173930900796934189123549670607004662067243276770615870498013184, 2765508954371018108807713611115294208045106123921529451807696164112262855878664566519438625447603067374924549011211907490788324638335473593814840508416],[(35, 1059731450399510129392220150071839797646683), (35, 1059731450399510129392072576119250121233751), (35, 1059731450399510129392072576119250121233745), (35, 1059731450399510129392072576119250121233753), (35, 1059731450399510129392220150071839797646681)]⟩,
  ⟨6,2,32,106,28946232601931876353512136760532934072561112704161567810680561574352424813823203444394145777040256606835491953208240956209528414756870042932000,102,10706449288791818466268336278478032542357250736600016133856467330324429824323778312632,[52, 52, 52],[509227509218125395387393483266327901686063390825447656845145421679648509762230466640393874007017102548198883291547882228153109155690416642928869178867712000, 3171348453333497977051488075807935358531421086849678580565175075566124822846428449686868341086729591055834918598418922923088239473480228933205679165042327552, 149242034162058663277669241250838146351780076276355834697203964082604687258946170990031310610819427618076251363474257185893835652902404131300394724753408],[(35, 1048842414658040098561424444436152206595419), (35, 1059731450399510129392252431873968789362007), (35, 1048842414658040098561424444436152206595411), (35, 1059731450399510129392252431873968789362009), (35, 1059731450399510129392178644897673951155545)]⟩,
  ⟨6,2,32,107,2399533517657608485324007515359801579333983908145978278449245458084926257171693976550053802258944676151176580368953339462744200548848243477707200,102,110748372592834877256996271322478239333596957884433122790811629506376644324689283182593,[54, 54, 54],[1383236896766185095472039492313369939442340593035155678516041773019526357934026228009734781724058078009574990041095692839064947001061762551341236166493568866713600, 168383514725396247683697654515431896022099210331980775979456806376238783407268129231354966855438729854600841169729718658891871622079875657512892773765616762880, 7924041973552391218873567839330997426885989464885658431858181827331152129548564414149609964161316623510018549425625710428470595918054167729096849646157824],[(35, 1048842414658040098561316069814719162979669), (35, 1048842414658040098561316069814719162979675), (35, 1048842414658040098561309152285691521897811), (35, 1059731450399510129392144057252535745746257), (35, 1059731450399510129392144057252535745746265)]⟩,
  ⟨6,2,33,108,83683558452185054538003587374700712403774176827731091743618153138417443088374297831784953771320878487379232832316381795416911091680858704225703200,104,1150930849118151396203444749571140056142251512738730748889046422484306994948185555067062,[54, 54, 54],[1472176729149600518064954560122953963774409262876369161917299033872067294251044237289390431243038866740362255418852604872152661295550242012554576882084033331200, 9168368378587142651655852027160741121514338362082420689088120484628231165048315639253980852016857531045345595553626683223866961633835778141133410473495498850304, 431458720762511595535741776456173081102996200514944714000109200818281254090566720436240551726229430582330366807702070298586189999568736412233288461922074624],[(36, 16955703206392162070274120448599834836702555), (36, 16955703206392162070274120448599834836702551), (36, 16955703206392162070274120448599834836702547), (36, 16955703206392162070274120448599834836702553), (36, 16955703206392162070274268022552424513115481)]⟩]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem tested90_109 : batch 90 sheets90_109 = true := by decide +kernel

end SunTail
end
section

namespace SunTail

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
def sheets110_129 : List Sheet := [
  ⟨6,2,33,109,7061827142466341772308554117703896047979914641673614064768707684956561589717525477052406379723512134495451607317216427310289822195905203048120623200,104,12016070835354182374265387937522069627669489723001090285796577272391092565383658077767525,[55, 55, 55],[4070866187182882735974212225878247731778808365302463156853224075236217780364805250119705440041118459661533701592626331061439139066384400811413682662789637736077721600, 495552683836841156933122197238916069993037976007019423096511671037178967274286075147259268642099437559226481666337139195286451169399668989070175560403748999135232, 23320455528164687357144910151151125427325466995158492736203883868345386865428033108573733682927261917073016638650763972916627113295701538800992923568645865472],[(36, 16955703206392162070274226517378258666624341), (36, 16781478634528641576981052505349488180565339), (36, 16955703206392162070274300304354553504830803), (36, 16955703206392162070274300304354553504830801), (36, 16955703206392162070274300304354553504830809)]⟩,
  ⟨6,2,33,110,388400492835648797476970476473714282638895305292048773546892119621187457078019769590661484037784895500359981828876358419932028506502316670696405270800,105,126025614123587707293295876079117512537385342131235696615275004912895251195083773777278713,[55, 55, 55],[223897640295058550478581672423303625247834460091635473618057436075423815135336935977562497888012316988379948182215131831909832734257707170090149750405382317927720550400, 27255397611026263631321720848140383849617088680386068269228397048671156344078606414953802635245205846567165138800108564044143829948106730546105778515942565153341440, 1282625054049057804642970058313311898502900684733717100440401372662727301753841532584168371094425137605103372697031419928005752078763781632027718379135884591104],[(36, 16955703206392162070274191929733120461215061), (36, 16955703206392162070274191929733120461215067), (36, 16781478634528641576980937213199027495867731), (36, 16781478634528641576980937213199027495867729), (36, 16781478634528641576980937213199027495867737)]⟩,
  ⟨6,2,34,111,43112454704757016519943722888582285372917378887417413863340791301662015181751217205388630656665098105629640789842262366405016809772468960919380455482800,105,1327762234396747957102518441431304475318248542810307723245281586507737091174592866966317021,[56, 56, 56],[24852638072751499103122565638986702402509625070171537571394408812385562350938072190689576753296046975514092678274682569760149743759822627228039687235611515667219900006400, 1512674567411957631538355507071791303653748421761426788929396261161900615409874384689193696334423660680363044643489955309937536139639591178606885574354865006516895744, 71185690499722708157684838236388810366910988002721299073840866513969637943588586412476114784416893446983394807620340772337375875407162980117690091240323264020480],[(37, 271291251302274593124386923301777337703306581), (37, 271291251302274593124387033982241779960616277), (37, 271291251302274593124386886408289190284203355), (37, 271291251302274593124386923301777337703306579), (37, 271291251302274593124386923301777337703306577)]⟩,
  ⟨6,2,34,112,781018651034243114003187480968081748864424392333214278945232736579812514034809452046366516198323203259340449396714570890244542393528447076788272357136000,109,14051714689748984593623962505239079868348052594780832925663847484470244491394851109614402124,[56, 56, 56],[13739825413153221635100220909627529343906561650425153382932463528832522819956930978327856999224329863318846819077455920415841955932939232216975075288022844310552576000, 85568382077353802367904066969491196887093319933315232258615433501745497142380400315084236382579983457737565107102416679372493008212435905672388487729226915674522124288, 4026804240876520721135077999665463365934263539405979014226809484451333296111493353557190754814420131001264258182582186071920686325568638883014276954496767941935104],[(37, 270942802158547552137800459985569336046490971), (37, 268503658152458265231694990799498421506774359), (37, 271291251302274593124387066264043908952331603), (37, 268503658152458265231694990799498421506774361), (37, 271291251302274593124387066264043908952331609)]⟩,
  ⟨6,2,34,113,40612969853780641928165749010340250940950068401327142505135527140339998672235035912116194932096396792131750947142537174086891755493378694604537751412568800,109,149371776070977131787360943527332592927665828376130329195744662120431138890413125151274108025,[57, 57, 57],[714470921483967525025211487300631525883141205822107975912196510169008933347053168508619109930250096400978659087131532546733911048749423975914132666426821834137455820800, 4782209158261836722776805706321409804750954128682660788195697206719929064448941544589106747731521194310660327838697209431198790188214136130965417765641133708934656294912, 225048314012048957057125780896737827110545284342021806811187791202695994035160098476171745847307077008647666924177621774952060037940024382977896994401799074937307136],[(37, 268503658152458265231694986187812403079386459), (37, 271291251302274593124386950971893448267634007), (37, 271291251302274593124386950971893448267634001), (37, 271291251302274593124386950971893448267634009), (37, 268503658152458265231694986187812403079386457)]⟩,
  ⟨6,2,35,114,2518004130934399799546276438641095558338904240882282835318174536708874456848740903868431251052669370240090531927678377073833062540047649480605952615802410800,110,1594854141754720953366019534553668567051878399708964981408759120209126426332307816057926729278,[57, 57, 57],[44297197132005986551563112212639154604754754760970694506552170043738387517993391722055238082951497804521900043094517623760769765265520004304379710454976541425488678092800, 275872463817388658834122711909639618763988863465008308801638571535886323967919921686997499145156355492354724914877822999732572538433282556835547048842304325424940423577600, 12982416872585902804939491470921453891772065651044876341860759047698853347008189371473361936646463502654377469558526614480796083635688153566193736798096397743211675648],[(38, 4340660020836393489990191178656807024863319387), (38, 4340660020836393489990191252443783319701525847), (38, 4340660020836393489990191178656807024863319379), (38, 4340660020836393489990191252443783319701525849), (38, 4340660020836393489990191178656807024863319385)]⟩,
  ⟨6,2,35,115,223538293206438654440990802895913592570003474118153727968293776617922092975729635270280263316022846266527177513164502609671421352450142114161693615261396335600,110,17102905289724946876810411380732062891250259623212799140339105513258487281478468744088870539836,[58, 58, 57],[128861052670406886607186018450974246890524418536964773165253990886430237504305788059547669120588803840888747479553752921916689325353871166314619217421818480919963279098170572800, 15686450390807674758629061991889546536802407671150213415451866251939211849869234559520337576153869094912687768363654979052038920649787111836516922800532998640811023697707008, 738196322339029480822273349359734327392970614698099898608068172818402699796666991040830580015429351704385839252490857708675365800448341004179678903726833418429607706624],[(38, 4340660020836393489990191321619073596112344405), (38, 4296058530439332243707119774393312430843073883), (38, 4340660020836393489990191210938609153855034707), (38, 4340660020836393489990191210938609153855034705), (38, 4340660020836393489990191210938609153855034713)]⟩,
  ⟨6,2,36,116,8407615793189960930685017028622618069293601260305942387127231781492744676792131181413871380346200959910126727855835088280188436354972854506653437539316192950000,112,184203927331962664677022195613714175289873806750604681693578915410549137313659497763356116645156,[58, 58, 57],[147908341223767989095669231678002137225276126146881148957375004231774848811418802644231866856805622909574354515379420802796266368458694070574459816498551860934556726067200000, 830447984171280879114302008777076527980166564130941621095107113989719037362080004976901033748638951972333444494697382006447355532993126915558736723728547235662483319079043072, 39080456861568910578234140189135683232241705253765541212116270535100214937720532759375475124290646549002265655265598196983832973312240968839971233651700322996667142897664],[(39, 69450560333382295839843059448804722756519040347), (39, 69450560333382295839843059965313556820386485591), (39, 69450560333382295839843059448804722756519040339), (39, 69450560333382295839843059448804722756519040337), (39, 68736936487029315899313916464079975188327667033)]⟩,
  ⟨6,2,36,117,758465428849446354518281794225834819590021787682895598996419116383028690545376886254387476362848711239712489265289742028953275048483939588950308200139073244864000,112,1992470115411701951733529798121321620988521552635057139913674325787109866466242825099576545023806,[58, 58, 57],[437225551710690566258182160604155619699549352095921475349705829724679026792179759262973545025395496325008623406319219797933181564357087979603231617744525440078581266772112965632000, 53224126176010440456028407338481231399370569228212674118628065165880974191968125731968343115522653786459636680907535155808197590246517015582026539629026323231010113698507259904, 2504700121696327028429973474377578572844349295670652955977169803144560826363107513610467117913318954453928134557548349191197879981671130208051244941294527380521166259093504],[(39, 69450560333382295839843059264337282019423524181), (39, 69450560333382295839843059338124258314261730651), (39, 69450560333382295839843059411911234609099937107), (39, 68736936487029315899313916427186487040908563793), (39, 68736936487029315899313916427186487040908563801)]⟩,
  ⟨6,2,37,118,44749460302117334916578625859324254355811285473290840340788725012258426547746345806003007934743513049205697308752850264505771210031930976478398840378595146363176000,113,21643765498993678240886932377778118080730791109571219221465841941270509626237168436808252299687104,[58, 58, 57],[25796307550930743409232747475645181562273411773659367045632642308340925400342916949089534852035816465518482388051552552514398537273020571390701195538894655578895081917737376677888000, 2634642081760227899464084839002898680679938288836850135390211854352982821343953442794502701613266654293496444567729446085709467406755103704418375228663969235527262649056130760704, 123984907163876567643970730833983476504606572743937567842850103971019958933253337355092199024610542939123679137480973664838066768319322329464339507318407753003210898164154368],[(40, 1099790983792469054389022662244687982295831647573), (40, 1111208965334116733437488950000283943386893620571), (40, 1111208965334116733437488950000283943386893620567), (40, 1111208965334116733437488950000283943386893620561), (40, 1111208965334116733437488950000283943386893620569)]⟩,
  ⟨6,2,37,119,5325185775951962855072856477259586268341542971321610000553858206835158731924599026879847287292804689595275993297299484711986193662190350486413852424542708985220554000,113,236105606905206846282664890558362403647951978515981481952412322048434952117837438819546766063940584,[60, 60, 60],[3069760598560758465698696949601776605910536001065464678430284394557300731619970065807843770615259256370940250963464170735215295244037409697366985016399100991909403009961168943972352000, 156761203864733560018113047920672471500456328185792583055717603284444232148254047808636519048495549900468801115464098922257501391251195445776155375051020354599507710358024515223552, 7377101976250655774816258484622016852024091078264285286649581089824526094403876186893768808430027242759606070460481744319096335065963069868099567290409763648129155692345950208],[(40, 1134044928417412091534421524847393078915473708373), (40, 1111208965334116733437488948819692322669482317141), (40, 1111208965334116733437488949336201156733349762395), (40, 1134044928417412091534421524330884244851606263127), (40, 1134044928417412091534421524847393078915473708369)]⟩,
  ⟨6,2,38,120,103877774648020605290799522392038170769736302291331979381434306453590079340347848862931552876150749796217868883449962242513013768329380751932414652502232469423162638400,116,2586407337108586045310991770677553531245102834944805618026162911581903627374073073000747058630903971,[60, 60, 60],[1827437137487898258874812491228052005845731593769945971598158462118343198952813625877470438562046807001638548870076921790579568596469394986932673473774768222870747204882734147174400, 10260350934033009517633024178842535918500553933150609916954260732444719156863335199745202585723784272613976897531729648270057795101111876723177725984142353779347630736288412411625472, 482846860616056203976198448864809193470992716751324014783938631248663235568659096351722734237367316838071920899199972153491945538106979238444671029903591757970542516904895971328],[(41, 17596655740679504870224362605359740682472597067099), (41, 17779343445345867734999823209449276059929588634967), (41, 18144718854678593464550744398738880883364990915923), (41, 17596655740679504870224362605359740682472597067089), (41, 17596655740679504870224362605359740682472597067097)]⟩,
  ⟨6,2,38,121,9665212183352812581957234506226149077039900492948722151005252633499396710698409283729554627909834220001885443528499973098919504179342579916299147953542699863850101522400,116,28450480708194446498420909477453088843696131184392861798287792027400939901114803803008217644939943684,[60, 60, 60],[5571615486387776615243134963527224539727622841933818391350966169257919079773104056758358686350786336544564372729024075776427397012271291473496607031380721351117315088505571757880718131200, 569043170028982822865750363952041071546656471314427076492254899221537613343931699562705152213292174252856072057462218704186146438870750416036502883342258492433748170289676168093237248, 26778880173789880462583018299177921172847450614099355590537979323074566386534007518351089766598689593399251380370650818796789904745514073894525705461359854135999226093974910402560],[(41, 17779343445345867734999823179934485541994306049365), (41, 17779343445345867734999823177573302300559483442523), (41, 17779343445345867734999823177573302300559483442519), (41, 17779343445345867734999823177573302300559483442513), (41, 17779343445345867734999823177573302300559483442521)]⟩,
  ⟨6,2,39,122,589577943184521567499391304879795093699433930069872051211320410601167290610882683441533765344011693348509170127625120340173801378939480903083129582137269948178418291080400,117,314245830534529150853639626024900715446450496615794609384389709639185275103382116559145270275525398121,[60, 60, 60],[339868544669654373529831232775160696923384993357962921872408936300351132493550327269148176972230538594928542199257764845496504523637371464497967033955169533322004980720637200663414256435200, 34711633371767952194810772201074505364346044750180051666027548850023606145676763549835380440827532743170249019451932842296807799211268431295241342629623491841858503627447746157707526144, 1633511690601182708217564116249853191543694487460060691022816738590361564900999239981523524606348924604594371659455561363069022113783650183072765386317147622877429009630386884444160],[(42, 290315501674857495432811910058701173298703980402005), (42, 290315501674857495432811910360932628202361274078555), (42, 284469495125533883759997171332298951027394837583191), (42, 284469495125533883759997171332298951027394837583185), (42, 284469495125533883759997171332298951027394837583193)]⟩,
  ⟨6,2,39,123,72518087011696152802425130500214796525030373398594262298992410502897004375884113843265021356738295805802723174545244756671155185889160872617652979751877127990599664464147600,117,3485154855530142677187466320446441357981127778882352371947192897165646416292211396888877799429663403919,[62, 62, 60],[41803830994367487944169241631344765721576354183029439390306299164339881401386290103424185252713976355867509781418611955973662113049238640769926018545579820102969264230280383938336515738828800, 2134765452363729059980862490366082079907281752136073177460694254245643097954606692919365616712659140650150634315436920702960929868108027655952591027942428921019347180645344884654191149056, 100460968971972736555380193149365971279937210978793732497903229421857395537565551180457400185068925238951638579153443140513086296188088662708301342039766628282721505580565043739623424],[(42, 290315501674857495432811910219261633716271917667669), (42, 284469495125533883759997170888396501637648187495765), (42, 284469495125533883759997170888396501637648187495771), (42, 281546491850872077923589801194629736701118451127639), (42, 289950126265524769703260988982748364064140063249745)]⟩,
  ⟨6,2,40,124,2248060697362580736875179045506658692275941575356422131268764725587746828279021814153628532516804421916708961387073637557190816568502955027846904656924606688706363486815684000,119,38809042007129483893781565406865620834798797710240359699213981355783156401686990286633697030906986434922,[62, 62, 60],[1295918760825392126269246490571687737368866979673912621099495274093348637104536773508762783461875266887601545558122910730516862347023910014358165152259505720083407717310526300999824852385792000, 132355458046551201718813474402697088954251468632436537002563043763108570665958899165450892991857511529496031697659419757590168962642363552410140243510448741735783940406745407806707880427520, 6228580076262309666433571975260690219356107080685211414870000224149450141223588999630625043735088567344293411090952802043801510733909822369734172412337526729120125950143208801779580928],[(43, 4645048026797719926924990563357070412008522036122965), (43, 4551511922008542140159954733458765388943227766019419), (43, 4645048026797719926924990562752607502201207448769879), (43, 4551511922008542140159954733609881116395056412857681), (43, 4645048026797719926924990562752607502201207448769881)]⟩,
  ⟨6,2,40,125,281007587170322592109397380688332336534492696919552766408595590698336896711434359546026473476757152950028414729482138402107351812582098628686839291361868211088361368906882897200,119,433898280347932019750481702625682793859075389113838895819077693640544086702009849212692471607705240138022,[63, 63, 63],[161989845103174015783655811321460967171108372459239077637436909261592799938729514901819942368820932033609540653372261370176929278275798874647766802677787290569357855972562015654031850275969433600, 8272216127909450107425842150168568059640716789527283562660190235190415880521770309145964864818455962170599142769643218919893847448514935587454387750111696756748807907741748419134321055498240, 389286254766394354152098248453793138709756692542825713429375014009158523674299887017038587124451449299077123101485819513682256570611111478630493030495098601709615096106281980926636326912],[(43, 4639202020248396315252175823705084359094762431419733), (43, 4551511922008542140159954734195454560270892419355989), (43, 4633356013699072703579361084374219227016138701247835), (43, 4645048026797719926924990563489296673528872102106455), (43, 4504743869613953246777436819095186321286416637465937)]⟩,
  ⟨6,2,41,126,17703477991730323302892034983364937201673039905931824283741522213994555931576957276051745830866173921575390682035037033836880100904773154955920540169633624653871605922181532548400,120,4870496117317050983460516300138638445936066639921665763111864864036446435669658599725141682550247577916338,[63, 63, 63],[10205360241499962994370316113252040931779827464932061891158525283479960996822623910994830709700579018685011289758753834579227223317361596549620707963923103381570911735908935106432917571821056819200, 521149616058295356767828055460619787757365157740218864447591984816976519569747523847681117212424371817806361312135072033010622973555927595678808928625863192538754786742632930814582702081048576, 24525034050282844311582189652588967738714671630198019946050625882576060818258494183338170290047594639821096830173370543255228213742120010902686105150936869345861578598409624876937188999168],[(44, 72824190752136674242559275740175949501550160955413845), (44, 72824190752136674242559275747429504419237936003650901), (44, 74320768428763518830799849016130978231365610927658331), (44, 72824190752136674242559275740175949501550160955413847), (44, 72824190752136674242559275740175949501550160955413841)]⟩,
  ⟨7,3,40,127,2248341704949751059467288442887347024612476068053341684035173321177291883079452714079900607423022827805668102208218462506006358482087885904739414443959227179184932542405954675130800,120,54887703709097355030423828870959689537912082325570463956237729988887076289282989288176887203138202686949856,[64, 64, 64],[294694643951173770866496430786130349210006463191887601209858237553350001698990026139880732416150448086144529492635610317587265418964223381306004529998623824830127478198233291178744217600, 16595144054679837391613702258425213807119565788045734445289791434083808041480608922727224275000290325577902970266090617398903688693157893464145647607765260162810169026341891810055122971715843391488, 1084068933949114683085777704656668570251209533978242670287152730829477537625626064640338137403502065924008242005336396009909962549036326508939368940029870276244768753108914947858996794742538240],[(43, 4551511922008542140159954733720815223568327228904797), (43, 4645048026797719926924990563014657336826306911655357), (43, 4504743869613953246777436819073894166939337387529661), (43, 4645048026797719926924990563014657336826306911655229), (43, 4551511922008542140159954733720815223568327228904733)]⟩,
  ⟨7,2,41,128,56300353825295042453821964312905491447609287669215280113820330748048450307966367621204999809476734090180197963618906048699592137737671932552329529235888509752356701309743757771441200,127,620983479943372102050500882162988260350351194250463657930138001878476335551284905635722956448403671923272107,[64, 64, 64],[32454944321078506528107299232381402247651726201367946950092203970941133957851433855066114786647098665360078846107605436902461081854274051578150006549854844006154144217436358063807457645020195690905600, 2120101927142218322736004182881161877141122156841950519988777516033311163810992399829249342616839253822139692851387193589217614210310425234720607684107526946744499302167227895101998008644348674048, 99770910984259463556473935297023575727710139759241331406503504333393467381233259755631813278156362387334394972700188406858337492308617309172393383629299564075939862782402946472824677966282752],[(44, 72824190752136674242559275739552597125811367787205973), (44, 74320768428763518830799849008254070937939042711213403), (44, 72824190752136674242559275739552597125811367787205979), (44, 74320768428763518830799849008254070937939042711213395), (44, 72075901913823251948438989105164081287884573163492689)]⟩]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem tested110_129 : batch 110 sheets110_129 = true := by decide +kernel

end SunTail
end
section

namespace SunTail

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
def sheets130_149 : List Sheet := [
  ⟨7,2,42,129,3152819814216522377414030001522707521066120109476055686373938521890712364737378419167008582310338271224786295680437395425913430211320912231129994537194346283235932379242600043219456400,127,7053016533709025299147106410823449994087596725083025726973329408654878990302885536026379940569044048063893445,[65, 65, 65],[1817476881980396365574008757013358525868496667276605029205163422372703010201851746534928544868651295775158205762153982546101064152283470558846762737178269952479044855898620940791448840677811010351923200, 155707213767553919123231619633782129285193847647150974024636186420333694030520865163542077453535802043723502087158937540360257029598323443237617177031139264631013746607263368355389074978529978875904, 7327501742027130694703060261264023929052826517416762308391939011860576574282030577539545379630573704274578092262899595775952461898206724953181323831919474845810234808362629512557468547830251520],[(45, 1189132294860216301292797584132367366461928340673369429), (45, 1189132294860216301292797584134482986646253941729105243), (45, 1165187052034186787880948411840095108930669659643811159), (45, 1189132294860216301292797584134482986646253941729105235), (45, 1189132294860216301292797584132367366461928340673369425)]⟩,
  ⟨7,2,42,130,233308666252022655928638220112680356558892888101228120791671450619912701413359275939001679840932184873002565850327507643276615590862200261620350631913211655974861219942265622248060398400,128,80416761245529365527558583584154874873680620857944080101802405531450793299978593077470566506891983141786013456,[65, 65, 65],[134493289266549331052476648018988530914268753378468772161182093255580014928210225172316415792933372608089012313636590065585043878992998742602853794511724510456544585881704268855682221528080484117197619200, 8785702386077352729418001333859534818872810217953042954833494026442038575940360406338852104945935682058570721158371987927061566937523597980353914536766210949461372720614067549135902094732166588006400, 413450655118771216978027987870865697815630819162296077348550521957582392972153037752949552461725844697034345009970587251917041978829046903267053866020047857120871010913757255355496153200969383936],[(45, 1165187052034186787880948411832992669740433713242412373), (45, 1189132294860216301292797584132216250734476512026531163), (45, 1153214430621172031175023825683380879243412313850352987), (45, 1189132294860216301292797584132216250734476512026531155), (45, 1165187052034186787880948411832992669740433713242412369)]⟩,
  ⟨7,2,42,131,13298593976365291387932378546422780323856894621770002885125272685335023868819388357323698195400785290656401876379099844754697323100290552121309935813408097583779012415126654355207272661600,128,920411901861271050295051027235109192713260449490524894719849952957721563028226802209569651348762810430819566655,[66, 66, 66],[7666117488193311869991168937082346262113318942572720013187379315568060786493053355483297026547526481550139830101766200451067359602509229253698653962162623469595034634955847513039892940602359157149715660800, 656773027671542430861790971615293021324947649375682808435915434320967477681800945433955058646681614882127054427689781060541736027081768038595203553867467142112593351406381507919527512498157666965651456, 30907402347870437270257508182011652932744822250463903416797198752027909931989672580504904005547448429019094595579691998500766412094371592944615855935258716222468710212679779381333412009227675762688],[(45, 1189132294860216301292797584131706235154326590343451989), (45, 1165187052034186787880948411832492098893249530849760603), (45, 1189132294860216301292797584131715679887292329633879383), (45, 1189132294860216301292797584131706235154326590343451987), (45, 1189132294860216301292797584131706235154326590343451985)]⟩,
  ⟨7,2,43,132,997394548227396854094928390981708524289267096632750216384395451400126788305821625741684416971590769198437339913945331972442063318635667857572038438626564525415332751027735969605326937281600,130,10574727661722567063350219192305795274610739722873029027064410422448881379480321569656480996441145916379536351532,[66, 66, 66],[574958811614498390249337670281175969658498920692954000989053448667604557917279694102903965142497250241156094290465363181854507565488623437255495915057570347815591967746262361893607142111918254453540310220800, 37558877700480682918261955702249511350681263681749258631913186963039714526677185698050976936706944659800374589466126858928842552716101399070791857635618188148547312404218808344129756738542961992210055168, 1767501550632746952581069648147950858161821751918815730665053481368664711816034376864189938526517770123831140649803378820823002334908323367896575369799017781359139771583542748562556408296368836182016],[(46, 19026116717763460820684761346115157780296720535131100501), (46, 19002171474937431307272912173808680644384989961298744667), (46, 18642992832546988606095174589327580484392035754585199963), (46, 19026116717763460820684761346115157780296720535131100499), (46, 19026116717763460820684761346115157780296720535131100497)]⟩,
  ⟨7,2,43,133,57848883797189017537505846676939094408777491604699512550294936181207353706139271837532874739204061271522729197408952614215242486155868804953314265737666375767807648720271360234889984818878000,130,121953708680412246366972638116354683210692919041731538335203296601774788492007266000185472804948064523527708686363,[66, 66, 66],[33347611073640906634461584876308206240192937400191332057365100022721064350210366972963127671607771210072455273001862839880149538063668978431934290988789285370506599288426340852851049714933814166267011006464000, 2856962670371209574248790726526524642763522274784220216696232139296208521830160633028608312909750454925504204191242832654822447659750263735986968488810294829727099764266675306950674215665221701671550189568, 134447200213236402125620160591750690257439976789517979863067814571321407917766398256380481273135642146736387063875858607642576020355593901842706884747092656824665748893710278589847113717173332742242304],[(46, 18642992832546988606095174589320024698019444322243286357), (46, 18642992832546988606095174589320024698019444322243286363), (46, 19026116717763460820684761346107601993924129102789186903), (46, 18642992832546988606095174589320024698019444322243286355), (46, 18642992832546988606095174589320024698019444322243286353)]⟩,
  ⟨7,2,44,134,4396515168586365332850444347447371175067089361957162953822415149771758881417179491864025068892996374272542328683074352348724077236599911253748574628897378731713089328549564772614803876445375200,131,1411716241374844733261383376026893350927793956180091378216941282577143578644654477019631090239086591879244668169946,[66, 66, 66],[2534418441596708904219080450599423674254663242414541236359747601726800890472215599293492757504358605569376462397604466823519314357307318629179712482605149463440481971412258957418325773136926747341127184652697600, 165559532903718850303698700735515846033803010309150732049473328133079061579559686919003720718592558600578543682314345698613770028958814140733705627219735139561834962400037820084551140770104973105843960545280, 7791146835189148566977355009036167382777310282458139740771555745873074047142297863922959887367471474918636201090572840963108657014396162803884554945233821633332939401499212698746388925959667372479479808],[(47, 304417867484215373130956181537719214051146836386277856597), (47, 304417867484215373130956181537724049754425294902976681307), (47, 298287885320751817697522793429117977316671879897543447899), (47, 304417867484215373130956181537724049754425294902976681299), (47, 304417867484215373130956181537724049754425294902976681297)]⟩,
  ⟨7,2,44,135,259394394946595554638176216499394899328958272355472614275522493836533774001490278372561192053747229360954725672975399628325073055135714282998654021260089081748290212956173411170718640976146460000,131,16402660477245910742400301105783541143311316441035185234164439875286353894417922378067569712581067640206608755635390,[68, 68, 68],[149530688054205825348925746585365996781025131302457932945225108501881252536636714528671858399213032641718308402433998821022135207238768581878639653202285642087571235249739222097302595707805015905340003692052480000, 12810620613944503730931577617744936498151633880132443451665904912604199011054857144089635242042170645430100784965731025412266132692399899067770094685093523361739765193939483062378139517820243410876175487074304, 602861245756152027131280800093410095114360855924198621705996080537805193064130653331088685583428031710099473638015173174786756175023642642850021161950216867143525094186717133059673290343484192010933370880],[(47, 298287885320751817697522793429120092936856205498599183701), (47, 304417867484215373130956181537721329671331161987333592411), (47, 298287885320751817697522793429119488473946398184011830615), (47, 304417867484215373130956181537721329671331161987333592403), (47, 298287885320751817697522793429120092936856205498599183697)]⟩,
  ⟨7,2,45,136,19973368410887857707139568670453407248329786971371391299215232025413100598080730799183199175747383331965338857872166945125736287149301214299968421538561394755383957970595910644717798779446147305200,134,191286248380602327544317614701311153829489188058551938933232891978200393441706467817780853408389322225233074235305621,[68, 68, 68],[11513862980173848551867282487073181752138935110289260836782333354644856445301415457571249427294310602481000933401795488414233827252129617084883501061903995371942117359289619845062439758540811500400058233905584537600, 752136957981594736929703197441448488531567075834471775700757329708578176748501813248536694535889954565592357912869931697667513309999191092674743017592139857850179469780223660852513016457899132021311884272599040, 35395180072264301939778123806051308419957320613207328842325177753501375395817438046115319017957427849126922164212668023438802115323942977673790360221186174762475680587501172291962381419874041151919770042368],[(48, 4870685879747445970095298904603579960367526259930928354645), (48, 4772606165132029083160364694866037543868382292378359010651), (48, 4870685879747445970095298904603546110444577050314036581723), (48, 4772606165132029083160364694866037543868382292378359010643), (48, 4870685879747445970095298904603579960367526259930928354641)]⟩,
  ⟨7,2,45,137,1198402104653271462428374120227204434899787218282283477952913921524786035884552810717002150580269938586635500482117466039947467469778904963222177123496375040258876394864649334851649563776167949367600,134,2238948134342328096314386925093911468024426305814106970632478024237274821221382019803795248797939114480986183789934919,[69, 69, 69],[690831778810430913112036949224390905128336106617355650206940001278691386717917155911420898057076218593212446505320530766632342309686692745282438500449301926746739031330213392475578905052449208965387950906124586188800, 59185067236423607236903888593981606621460548526211888746696480696231399430958256734812112166913078595080056072900220243191832211857603641520376143762148480753464500131096723251051960612423255625278021882806796288, 2785218955393422365346517296431554639428347154369797632281701892084659991950863152647430889231992856138206942822732567668806251940385212098070850118455718469129658307227712544226598992570401121875240956198912],[(48, 4772606165132029083160364694865923904841338517235936630101), (48, 4870685879747445970095298904603543692592937821055687169371), (48, 4723566307824320639692897589997106757410621177551013123415), (48, 4870685879747445970095298904603543692592937821055687169363), (48, 4772606165132029083160364694865923904841338517235936630097)]⟩,
  ⟨7,2,45,138,93475364162955174069413181377721945922183403026018111280327285878933310798990263299816866166454162586830282532550520726972981781797665578243855637583827633854054320535562165718040366758921086899674800,135,26301685255168514566877540394174280275650359902111021706369915671965828989969065685640608344396557858026843807441046915,[69, 69, 69],[53884878747213611222738882039502490600010216316153740716141320099737928163994738904508124701066347031789160569301684846314384296811820025072470460229300332974037684919563253670940470151205285069634975067300033881702400, 3520000963353863368831010964025978926327733914905327910279544303036145867181950778308888354023748515944994223311799221744841607557506436097808394208940328253748819908255918636478519365516865801964323339484170027008, 165649442738196933078161619412320123405400260469810298982081831886386436852376776063139166859943835251556220714259458803881542212713894130166938554847377998454040288016109339730844170294962554292569947594817536],[(48, 4772606165132029083160364694865915895707783570317654201685), (48, 4870685879747445970095298904603535683459382874137404740955), (48, 4870685879747445970095298904603535532343655422308757902683), (48, 4870685879747445970095298904603535683459382874137404740947), (48, 4870685879747445970095298904603535683459382874137404740945)]⟩,
  ⟨7,2,45,139,5701997213940265618234204064041038701253187584587104788099964438614931958738363998351705259031648235258271750025660688213621273878040383070023255131861031642265041525899388934194864933303498252666014400,135,310092295888515892103206668865055255699981302077534368600155843030927279835722383750028506599529595435985925743636819744,[70, 70, 70],[3286977603580030284587071804409651926600623195285378183684620526084013618003654825542617257897239393939782457171257774869111711705190571541991973946763073773219074973505616341599685281472572836714371468292656188306227200, 281602549910903523233188701930164484304909289887716166656781855152668998492482679272696040051509491958790176585043159493258602490078353341385831015623442802955611097418321539837538576597149929467321832934030557839360, 13252071789761903614318729296421336974400075760491497134396337602538812241701420691713108422778180019425694319686544256778147573381193774094967506158837197840704155701883863764549079591577760131148387294130470912],[(48, 4772606165132029083160364694865916027934045090667720185173), (48, 4772606165132029083160364694865916027934045090667720185179), (48, 4870685879747445970095298904603535815685644394487470724439), (48, 4772606165132029083160364694865916027934045090667720185171), (48, 4772606165132029083160364694865916027934045090667720185169)]⟩,
  ⟨7,2,46,140,450457779901280983840502121059242057399001819182381278259897190650579624740330053375248334974831264591239397335009467330151643732061146008334440084453389137502961383381959677996846862313461587581689746000,137,3669061525201986116986042564043201249662887058951344624741587056124025872191594052231344641973375143704409198931927446625,[70, 70, 70],[259671230682822392482378672548362502201449232427544876511085021560637075822288326257337832432683154523632530113491105646665125910156714048061599949709057092105450426813784932486799637651218654465460996667902779665154048000, 16962884642402267574396641835641192445973349735928775199637123996331186933949669213711463949561878896515104983831613491244243340834109434686089804791488032042006926145058526311832850214343858485351706356903212962807808, 798264664555371020503660843947970674690623855204015830794652347860496239191596550243601742592219132341402701394919151387748690138407103850223288083666500329040265328219152567416615303479289518691800888333186367488],[(49, 77930974075959135521524782473656573353201765215456825546069), (49, 77930974075959135521524782473656575468821949541057881281883), (49, 76361698642112465330565835117854656749176176354340816917851), (49, 77930974075959135521524782473656573353201765215456825546067), (49, 77930974075959135521524782473656573353201765215456825546065)]⟩,
  ⟨7,2,46,141,27928382353879420998111131505673007558738112789307639252113625820335936733900457106209860478023874435078746680474748581231670051139982398762841297938509213320307682513470765463695143737855564440601441118800,137,43567691688637475591797527491957656843625867559506379997327724626650657179733050998683257189962751872145927880822561812860,[70, 70, 70],[16099616302334988333907477697998475136489852410507782343687271336759498700981872652136884580937304457034420819009600156605811314336397373839623199957517262280502658558876425850651237900896627426415059082403227419692918374400, 1379289289463605456796158262053945644125445701870033784284917526537772754616177705710640877706153358095543403156985723296478129119666681559886844175792233155178254562804258408780648187253403535383902117501109659777368064, 64908647626253803902933136093871708500611571074887352964273261577235102359853442905577061215271432448248370713797640592407334179760969875334091501329065029397038761149769568924768264363892362498477271562463804915712],[(49, 76361698642112465330565835117854656598060448902512170079573), (49, 76361698642112465330565835117854656598060448902512170079579), (49, 77930974075959135521524782473656573202086037763628178707799), (49, 76361698642112465330565835117854656598060448902512170079571), (49, 76361698642112465330565835117854656598060448902512170079569)]⟩,
  ⟨7,2,47,142,2234270588310353679848890520453840604699049023144611140169090065626874938712036468451231253833645233705745057634366996998268434783349237281777135445526725854412451979280457898143579811124773385029757367520400,138,519168964585534790669805677866941861724525489636345037042525780604373672243586793289412792839959190577891507749791445310426,[70, 70, 70],[1287969304186799066712598215839878010919188192840622587494981706940759896078549754498613376751520559256047551209762871159784227514372596844344033293510648697662597742105507549053967687584878542461699418153646123587537679155200, 84135907826315247169007343504780314532027814690206724990200135021802687192390336845521575152631959293453675233519477871976079977683372104123543806163405801966436141551946508998704464769527347595517397090893439358029791232, 3959392736194640261698157785981934546465494321811918520741475645388061346390317832511591935539417464409082256856307518316780000549813508149458289112947749943125603728614827926921531351949785060284022484631543678500864],[(50, 1221787178273799445289053361885674493479708986293902974489941), (50, 1246895585215346168344396519578505159144118408071759112541531), (50, 1246895585215346168344396519578505168815524964988792510190939), (50, 1246895585215346168344396519578505159144118408071759112541523), (50, 1221787178273799445289053361885674493479708986293902974489937)]⟩,
  ⟨7,2,47,143,140759047063552281830480102788591958096040088458110501830652674134493121138858296618659619731873848893853036782305019388541661313142935664780160738648071226526175078271238830310631472247684891098663355059074000,138,6208357848239800658568461517030403541540348669723511459510131092377601583132560440574341633889190923631632023573844103401297,[72, 72, 72],[81142066163768341202893687597912314687908856148959223012183847537267873452948634018190498320442345006283677768369041949972591926682622285755281156049137727114095409328907361640199308060659487373741333434253389793454679130112000, 6951618018896571502252637640751886046392246337424970272795984333750374683265535281363772516401283798214906768819526571225505630948444388965018432888620825803955948162238045443970332413270577376866911126610484471103330713600, 327139584036319171670783005913113410843082318217432258939937238349264915893661335518326024198049092373770301172229564239754237986816020412759635801381705426615714488309860630689860676304633824330080477193921651747586048],[(50, 1221787178273799445289053361885674505266735727536537427875157), (50, 1246895585215346168344396519578505170931145149314393565926747), (50, 1221787178273799445289053361885674498013180809848762379638103), (50, 1246895585215346168344396519578505170931145149314393565926739), (50, 1246895585215346168344396519578505170931145149314393565926737)]⟩,
  ⟨7,2,48,144,11401482812147734828268888325875948605779247165106950648282866604893942812247522011663140146406973994160498146165006475685845851026590767908511617454383281831865282101264115935951577666972218693183382646497313600,142,74500294178877607902821538204364842498484184036682137514121573108531218997590725286892099606670291083579584282886129240815564,[72, 72, 72],[6572507359265235637434388695430897489720617348065697063986891650518697749688839347144558787614760990973839086866355528385652503434055026413614625745889172197555654345098445864323357564012023045796563029288095350074713075141836800, 429345537637686706303444473904893945056937938364124917624991289016259112742767885652431950694056844761228562918328446740025117481745406149228166978866827726156939048686223453072428996486329094589603155778477380079601829543936, 20204781132801249255445699181865811990613417524206220211343750218415277050629791745409674051589285719856212695629982858112120052600526414454235447035338274241845251871142813925487371421070843098472126936966134691157508096],[(51, 19548594852380791124624853790170791973046596236038714773312853), (51, 19548594852380791124624853790170791973046596236038714773312859), (51, 19950329363445538693510344313256082739734025667488813753931099), (51, 19548594852380791124624853790170791973046596236038714773312851), (51, 19548594852380791124624853790170791973046596236038714773312849)]⟩,
  ⟨7,2,48,145,729694899977455029009208852856060710769871818566844841490103462713212339983841408615882698030897129192305205489466820719455678244641681738238602647640152497292707889841801561263559158893220216082836812512735656800,142,897102338502803811794374820046926007295111348643549607832559709145227808897672222303246240972613115479519100334524335032445013,[72, 72, 72],[420640470992975080795800876507577439342119510276204612095161065633196655980085718141990043091744258764222950078688439761157371314544095179764588420890093125577042393875002073941684580854508020750441700750342648883558211008226918400, 36037187809959826667677673529657777264497405013211045894174382786161942358048534846474593322002695141035515410600085651721785692277860181262173025332416052018183269411175257354244592444956308963918448712376430377478012322971648, 1695891603644278585941339102653579921810538737639168830344634643602589323992740360874487325562370063626098976013783048782890379265488933079628090059267474459318638353067349532193141194697163205312001991198209304580092592128],[(51, 19950329363445538693510344313256082616423592066796637933901141), (51, 19347727596848417340182108528628146645313469222586607319487835), (51, 19548594852380791124624853790170791970628744596809456423900503), (51, 19950329363445538693510344313256082616423592066796637933901139), (51, 19950329363445538693510344313256082616423592066796637933901137)]⟩,
  ⟨7,2,49,146,59834981798151312378755125934196978283129489122481277002188483942483411878674995504386871262283397356334829551554779902626859689402715136826212125638464064985327453977222971964781204277311127512176517725263755709200,143,10839728799148578440176054427271218996191720524198523792538121616345218523611891649234883764651374415242858382120983091362930336,[72, 72, 72],[34492518621423956625255671873621350026053799842648778191803207381922125790367028886423675061108460256956579077430184070280993453078917728061789598743274008015535726646462070198421157240444515262299426135604235494363079795665377689600, 2253205381522579834680476599052883423658810300534927567695954284757327823674045863421151739662955818251432505286721108313256519582897906224232084682932938426172621643724413725873790337233934444434971200768492408640786272899563520, 106034691384940956092579029306431781326739215167034243669132001146243373961705147057189124536485494771758307424891697685767635288163969666594450024373658848180097678730730962125290725856550183976007717792179818000817902845952],[(52, 319205269815128619096165509012097321901463099296414340533294421), (52, 319205269815128619096165509012097321901463099296414340533294427), (52, 312777517638092657993997660642732671491374287321283169192088923), (52, 319205269815128619096165509012097321901463099296414340533294419), (52, 319205269815128619096165509012097321901463099296414340533294417)]⟩,
  ⟨7,2,49,147,3889273816879835304619083185722803588403416792961283005142251456261421772113874707765815171004542101575889880496336912660180970079845363896879709703845789908059260669519421480280205667854415890833951201102067033099600,143,131424727142750382474286269190923203841500326384006987785611252350912451307453702011697956519506894801186429400911741017331695305,[74, 74, 72],[2242013710392557180641618671785387751693496989772170582467208479824938176373856877606395050395571261639612493883115314161547959730820627168559246723641155177202188854133729368174078679294762032048645762318065492915182930092092083404800, 192078211027085876138721999913075952819771168720414874615949460250243152768398690723963799252559136222166177811171251341759017831021951541119156876361429969603696656568805846970124282863401017104335506178512173409794149272652873728, 9039102247424004863067337417143580983250171471616769865736902650401801096881306123096504856659582781035317101473020858730194677149416299576895526824445990748278641889946956755630633978992692466450609005233587383679216800235520],[(52, 312777517638092657993997660642732671525224210270492786083861845), (52, 312777517638092657993997660642732671525224210270492786083861851), (52, 319205269815128619096165509012097321935313022245623957425067351), (52, 312777517638092657993997660642732671525224210270492786083861843), (52, 312777517638092657993997660642732671525224210270492786083861841)]⟩,
  ⟨7,2,50,148,322809726801026330283383904414992697837483593815786489426806870869698007085451600744248671698195026352607928257925035309806265496091228018449759207917825603704813476052126834420494169138439349603969061069868260799386800,145,1598850811637178857826273172811982862963507742863057186417525409150432264729960649383609813475485299408187547556008689215101638519,[74, 74, 72],[186087137962582245993254349758187183390560250151090158344778303825469868639030120841149787715145949839917401684885731302790850638412980045197068838776588393343074624476563253462558346871424739062742129462357893315251075259117211117158400, 12156043033314318208101171251890306070639281571385934227719673366265783608721477433084868744538610015541827366044716642243428400361438970303305995399628198830892895603438892453884738040489720480705904643417115880067196112303862841344, 572057160021756458119463863108199460257758065826149744594967146183983002523399268370135519303265929191556933323515938683530986336816000710753845720157376284413092683823248914285130521395112424208619634320348799270453907512360960],[(53, 5107284317042057905538648144193557151042379608385319585982551381), (53, 4953018264793194839086619783328805539343338062054101061444932955), (53, 5004440282209482527903962570283722744480958616783220844523263323), (53, 5100856564865021944436480295824192498775380737482118002292659539), (53, 5107284317042057905538648144193557151042379608385319585982551377)]⟩]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem tested130_149 : batch 130 sheets130_149 = true := by decide +kernel

end SunTail
end
section

namespace SunTail

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
def sheets150_169 : List Sheet := [
  ⟨7,2,50,149,21305441968867737798703337691389518057273917191841908302169253477400068467639805649117530824967522294502706170129929684461744426644713506268404703801174805284985029927154245413090176369729016772002313349902622049479267200,145,19516461353510194489901061367198238556022303763746537281997571445472836477676841916847932010513776105098409331863863764475049181135,[75, 75, 75],[12281751105530428235554787084040354103776976509971950450755368052481011330175987975514224913441303602324958566183913535191884585469542281145140398226231706160995362577840833339104040771154441217247421983195947294111017621119642237507993600, 1052204440006376429487919115523830069546706462250432683146171143250831990865288027784707936109223775943675556542263247934605101390420331820802953824940175641769932711168297294395671907333062713516279598299916666162144540508041645129728, 49516202111388698639882874371112536626244439321516665324506752718901066408715794942267793715168862428348426403302787706866689948113165448020581647032201661283214949442500237386677078139129621289537245151692337593062381212651225088],[(53, 5004440282209482527903962570283722742430620426716809764221588821), (53, 5107284317042057905538648144193557148992041418318908505680876891), (53, 5107284317042057905538648144193557149069412670774244772862072151), (53, 5107284317042057905538648144193557148992041418318908505680876883), (53, 5107284317042057905538648144193557148992041418318908505680876881)]⟩,
  ⟨7,2,50,150,1789657125384889975091080366076719516811009044114720297382217292101605751281743674525823968940625574456052175678643142131977454049282102094605219993911673477275010296800847589258631650611173916840278849268150383977846705200,146,239026859504237610909102395888679607568840426470595308508788933821499178187866901887662192081798769842566729270704183990506171508910,[75, 75, 75],[1031667092864555971786602115059389744717266026837643837863450916408404951734782989943166865001699916731336104846405789907445275701258961078589799574332980547848426076893432155032646340691563925240172330961111967334526699835411872421091737600, 67393102576694580145712893420479856855624177031763619358477869142577504326751870889011566676794131036394618887028245640078211396588688485817391958187963349567449215250220937473553150644201403511854583227362587850598156256518377400434688, 3171484895160617803814307657071857807669010716940174184034497858444001765989725543843516222666396750843288088162573854693393854811535621011938613636331964666204662430538828193977004411554111517426344053203696421624278089889363263488],[(53, 5004440282209482527903962570283722742464470349666019381113361749), (53, 5107284317042057905538648144193557149025891341268118122572649819), (53, 5004440282209482527903962570283722742464470349666019381113361755), (53, 5107284317042057905538648144193557149025891341268118122572649811), (53, 5107284317042057905538648144193557149025891341268118122572649809)]⟩,
  ⟨7,2,50,151,119907027400787628331102384527140207626337605955686259924608558570807585335876826193229754778867490876282990259150266974336007444498003824934884394731219065679210142133746792000685275968255081919308831735218534604744776072800,146,2937211223973046244838682756175334448615662796145335651885649320952815581658707155498398803352345084705474891040315166289609998001760,[76, 76, 76],[69121695221925250109702341708979112896056823798122137136851211399363131766230460326191919890521081679283874301088399160527897473617155410224390538818907376404290180700933590705499832837646277475556906692007961616894296595018256051387917926400, 5921806588355886545158008782168115631408863969545435140746651194215682444589841020372153103947866906487429688931873407399326400193375433520474841405272898153275263073655254335483690829447780874161004308626157569728101897707230011961901056, 278677185482895595945260816960621356132503704501495792446324004301975201748252493935074523590820901306250426543992310827885871339048336377477086330878689965188932694280637107134862648858467690092613274946289009714400299463719107166208],[(53, 5004440282209482527903962570283722742466585969850344982169097557), (53, 5004440282209482527903962570283722742466585969850344982169097563), (53, 5107284317042057905538648144193557149028006961452443723628385623), (53, 5004440282209482527903962570283722742466585969850344982169097555), (53, 5004440282209482527903962570283722742466585969850344982169097553)]⟩,
  ⟨7,2,51,152,10192097329066948408143702684806917648238696506233332093591727478518644753549530226424521533456550903620836594685736168010862473350352627561106255762212757816910767671145307765937051453202271275819748386214094919912861326123600,149,36212371997474185695435042660745506476881293493994481381444228435145747433418137362481670428850427086538861440086979561349683781078032,[76, 76, 76],[5875344093863646259324699045263224596164830022840381656632352968945866200129589127726308796479714585640042357867844744122728457501734148701322278433145292817120953023512043327560058902549781848133153491199201705159799609891968740579928231116800, 383803719174275633929834928029632784792779688195893812246531464766978887140851904712919141145249904341466818951140221849905832005182460949120228271981375525347261795868360965205579944248819707616385564024457591693327733494874777189636636672, 18061606477939718392722482107024230214675016032974291978076465303838590057311486972188743424389516291593143383254362266286386725703537506370453619203159363442649157205436357464132667484661887349768964457119751887947958022643041259487232],[(54, 81716549072672926488618370307096914384452947086517558094753273173), (54, 79248292236691117425385916533260888626862786409384183898958566747), (54, 80071044515351720446463401124539563879470211220883978231404664155), (54, 79248292236691117425385916533260888626862786409384183898958566739), (54, 81716549072672926488618370307096914384452947086517558094753273169)]⟩,
  ⟨7,2,51,153,693062618376552491753771782566870400080231362423866582364237468539267843241368055396867392332543228819852337439811265773658569483327990011360986129240863707118479986954261567855934817002252199666324376481388804972116782925476800,149,447922304099235763294320277900590271557394355758549178403300790651278672352622531414876243040586448295734384083122798745658940805213138,[77, 77, 77],[399523398382727945634079535077899272539208441553145952651000001888318901608812060685388956688591632213004873368813076876895605078342006258319379184800067520188908384523103439910787753655297112388768565420821082970015938005832533105140614719078400, 34228042080697024231013290760931708349543233743972615113515643902566644529729281097751015788406123180580246853158997025195812778720914829711060209108672382730964359045535060476918864471342407078987060537748970474796608924114155654775947919360, 1610754132091136544563607522032391438445871412018645680339752744865416666104899414944729374457339312111712017259490582229199131221660297778842064081312789485544001046863487977567629871073116659481642589671805741953844474227383922233180160],[(54, 81716549072672926488618370307096914384324800949638407402234418517), (54, 81716549072672926488618370307096914384329636652916865918933243227), (54, 81716549072672926488618370307096914384329636652916865918933243223), (54, 81716549072672926488618370307096914384324800949638407402234418515), (54, 81716549072672926488618370307096914384324800949638407402234418513)]⟩,
  ⟨7,2,52,154,59603385180383514290824373300750854406899897168452526083324422294377034518757652764130594563433041821509672514332287646752321327566130141196301708305469022790778999286181819994632700218956044546662686161387020603364913831344160400,150,5558569612631788285966912369158919837806880181038859968277247105104348374980334837800521280577485470642368466794393677772271641492391532,[77, 77, 77],[34359012260914603324530840016699337438371925973570551927986000162395425538357837218943449596629069280025606396818059574763586219031310920230792020492369675625081580965449493363397400356969561273608677909964926254592612667032702566518509676999475200, 2244484149731163907221674659117292525468175616569587014017716005957292531999701938761150860103021209549496766231043465251537490954606741500032140976232978117942121279147743912634888514454316070707769555530037904821769552725512888306552692277248, 105624274682991473160641075361877698295419493760833659487791169096848074655157575813359758495556229478510132671569173458991773575843740923402784085245108312961694578236292461194035139999826636174052789240791065512537567717230692301839269888],[(55, 1281136712245627527143414417992633022069589098222760245022945023317), (55, 1307464785162766823817893924913550630149312872072897522836522767707), (55, 1307464785162766823817893924913550630151169782131825593248871454043), (55, 1281136712245627527143414417992633022069589098222760245022945023315), (55, 1281136712245627527143414417992633022069589098222760245022945023313)]⟩,
  ⟨7,2,52,155,4112633577446462486066881757751808954076092904623224299749385138312015381794278040725011013651253025861431348823298285233453907793009742591588535661228783054383807001436918689870310662570281824917343085008991923283367481792136927600,150,69203633585696884824637272625402513392874630644936370231273179185942758977213062732693871987407606198315292985131300177063266337892060993,[78, 78, 78],[2370771846003107629392627961152254283247662892176368083031034011205284362146690768107098015696272475630834971816482549158497196613650535547458954256972714474717370001027619639620304947871722842524449889085708961403965168372709334682412232745995468800, 203109201706856141786832867375368757346189549036733498083601830917830468639413554034054523122603104385630630531551570299038517923790354644071395279203309899825003426975396631337197572724694393828557099575555066773239879405495813596366619564572672, 9558215019828804255440447035740210795737800958918643467136092788031382496666473128282023893165696663276687695899310121980005267076257765712993373045422283600474520909725625836468165325849042284293759421335598468366135964530726168642940043264],[(55, 1307464785162766823817893924913550630149269350743391396186233345365), (55, 1281136712245627527143414417992633022069622948145709454639836796251), (55, 1281136712245627527143414417992633022069622948145709454639836796247), (55, 1281136712245627527143414417992633022069622948145709454639836796243), (55, 1307464785162766823817893924913550630149269350743391396186233345361)]⟩,
  ⟨7,2,53,156,357799121237842236287818712924407379004620082702220514078196507033145338216102189543075958003514977240177022218589402292290112197491423552199216608187022285011693223562454666636987011659335248790023695561468315551183092895793642111600,152,864353106449146421246647564875621885932209128058697353200406994622817018428979186816339028675511266863819570328222119051052393953365605947,[78, 78, 78],[206257150602270363757158632620246122642546671619344023223699958974859739506762096825317527259423895849503361495703881043661976762892139885325464244060016597182234662500094814774750624548244994225976318590399856716719134926419677141541531340925357260800, 13473638350836176935051712978681107030385458226267230845148349183761627069594210738383188569487196133412377777642301579784819688983168490438161524154375863732002107530610706338743328709335192525964928508276600561576092220275386860522958265975308288, 634062520921997813383328375397351822867403221046284457905210388088378992154910927607598628191795466920115473519263875715178081995659632391900192668808306175240220216314145909765470981206096675527886441139244345170806751167093046323531760009216],[(56, 20498187395930040434294630687882128353114044541583806610504570213717), (56, 20919436562604269181086302798616810082389624923186003055521814123867), (56, 20498187395930040434294630687882128353114044541583806610504570213723), (56, 20919436562604269181086302798616810082389624923186003055521814123859), (56, 20919436562604269181086302798616810082389624923186003055521814123857)]⟩,
  ⟨7,2,53,157,25045938486648956540147309904708516530323405789155435985473755492320173675127153268015317058482819759543070993139481404156197160224378813433142209506007681027486498603223575401663035629788699970676292653326117857172251081523168843241200,152,10830313381552790636645670561098624720160005216473709632667326245492885470339774387206596072848335819317386351714421258096454094416386080930,[78, 78, 78],[14438000542158925463001104283417228584978267013354081625658997128240181765473346777772226907143240596977415040610452178099902858603420938695512742019960000331220607186812589179268600861954386857657197659596547636967129933709949456765324512611570129305600, 1236935038394753903481812162315995732238294353633707003329135150289587554014028544067392045092974932060023220641038019439010217145010532426537193894996744485386090879922945510714900180079022896547170903978320451403921210180421289260472416966042189824, 58209529470757417915632322447657883746043207839814538714858805079111119404698821351237525475323177835923482244033469622583387866417433301483653599580076165093440889985408994513564905861213235789078005994358529833546883493904444781600784638803968],[(56, 20498187395930040434294630687882128353111994203393740199424268539221), (56, 20919436562604269181086302798616810082387574584995936644441512449371), (56, 20919436562604269181086302798616810082387651956248391980708693644631), (56, 20919436562604269181086302798616810082387574584995936644441512449363), (56, 20498187395930040434294630687882128353111994203393740199424268539217)]⟩,
  ⟨7,2,53,158,2204042586825108175532963271614349454668459709445678366721690483324175283411189487585347901116503442879620161142023893130688442533723185759395884581180574515534928787797400850258787307625431346364075016381283492980509902163268222785723200,153,136134928269483243465684570758084065663363648273732059723871902964209713421115441816127930767563582313110068231835317485301599339668709734608,[78, 78, 78],[1270544047709985440744097176940716115478087497175159183057991747285135995361654516443955967811320172143223452568835385644919246893751580097566889340960387105484529808627656396410719129281498435779244526345890760452797634901453857017679120373051609946521600, 82997612241150849919918551948675619307174422673806142006113830971971622748700338148440441581068980817027701007880442223443595386377992193567296569221749592080357573629012973204604011528559754626882620186951487467683831861450324467780426315129654607872, 3905825128879506530441302792447687228863203841645112260696095990624414591674251314062807549333354391686833273311173438845894077863593001010239983116079266628722173660287579269571053310331899021015949410436452630751673287691135614413484035844079616],[(56, 20498187395930040434294630687882128353112028053316689409041160312149), (56, 20919436562604269181086302798616810082387608434918885854058404222299), (56, 20498187395930040434294630687882128353112028053316689409041160312155), (56, 20919436562604269181086302798616810082387608434918885854058404222291), (56, 20498187395930040434294630687882128353112028053316689409041160312145)]⟩,
  ⟨7,2,54,159,256010980894724243046443441403374273790249314059407911292635234983177382288212952662304485976800670145073497526727067003312883426091783055668894245363569074349524081608389579778152086684255667660267947088336081788401726129680651005034469200,153,1716596129698257919995803329844963543705422147374125234525902127171686190177001850300021916640667903354760498844030070644749843361175005160089,[80, 80, 80],[147580282644510114768562147780168684191916446973074884480014787279305112853550022084451441422735282119060963895682891779403031165248108325773907662581109607034812519594145554649491761419516381075915350665285727656617941975303887285700169355011102604892569600, 7536373613270595778278563801177010182200161725481804297737498329076370253572086265445065028941053298832674437029316722128188126340392818335541489428318776403036018036305333087338209893553210080271843628221552396877703548865506132328017029693723769831424, 354657882853433026267597368488826203767590211884487983253292909032897888138283658849069164691315797344558955516045719333834742435911698439768160935369382927901853580817862515110246727885721213959342655577328263310903379759032180798840455284962361344],[(57, 327970998334880646948714091006114053649794305763125958615070913959253), (57, 334710985001668306897380844777868961318201812329954629001201649030485), (57, 334710985001668306897380844777868961318202353928721816355071917397339), (57, 327970998334880646948714091006114053649794305763125958615070913959255), (57, 327970998334880646948714091006114053649794305763125958615070913959249)]⟩,
  ⟨7,2,54,160,13927345106147858561192794913331074204049996903987241599314362164125463615875306372051813387124408100120236328292919172962776998454379072664596029557552214327542781888426550060925845569113037277933022823671513241956007802247513407064975010400,158,21713414369905211483805099426041855319293309172244568292709871196293633291081389002104345594447893688047337938740007681887745266115773534265786,[80, 80, 80],[8028567837479398000061950061088385133706034894649830877743449851094774354690294889409357760581990345596584919899390388836291117699755288958493978077057958149824075972960954494696569404299502014170926179711307139977937722713948698679912364654810381088404275200, 524461911751832220643965329763681238402035176875781011336633297911888684149037436759995150349615914712153285160854338775054618942772846510921857440917806022251086082815808161292416443755601704587797793320658675740971356705161201100058293044534944018202624, 24680908989389601765858592345476935599186585075355464375338630564755675804789594053562880904182925627757252345249784174602682341057654767404803712095596927121375176252643950798948523685303872741158594865840867200053241067175593118964276944077276053504],[(57, 334710985001668306897380844777868961318201773644328401333068058432853), (57, 327970998334880646948714091006114053649792371481814575208391384077659), (57, 327970998334880646948714091006114053649792487538693258212792155870555), (57, 324601005001486816974380714120236599815587728428997003648253432796499), (57, 334710985001668306897380844777868961318201773644328401333068058432849)]⟩,
  ⟨7,2,55,161,1002768847642645816405881233759837342691599777087081395150634075817033380343022058787730563872910113834059753805638708830937955008952366736055384262573690151935577302470880562130315500224941140305435710503781173513089612791196990117485636180800,158,275512341900453140645224177474357530163091238945368028614199663374232663440231350339138734173462608133623327214613489349651612663387917026274676,[81, 81, 81],[578056884298516656004460404398363729626834512414787823197528389278823753537701232037473758761876055943712864341740815633119705511102444681249670666561294934530194070268038083357169993849906778514925404750836682767613640889077099872936744618531397481477334630400, 49523395728257826668419554196083387274839322882593795894377196573011870184169599400078283708738224867526204066150989996326351522489157729451498463603140308293940755137592790116614406107562007686073592813032168428739046030728650480872549313921730819613786112, 2330545641974137360453067770184209060590941184232897212401925512972506444051897175022625435123235851213250260763727958339475452476465913845913046471392081219685019324394828638362631289268178265390739295756277426445504926221483149450229810688461333594112],[(58, 5355375760026692910358093516445903381091225283459156207878401687393621), (58, 5355375760026692910358093516445903381091225902429175850568539136955739), (58, 5355375760026692910358093516445903381091227140369215135948814036079959), (58, 5355375760026692910358093516445903381091225902429175850568539136955731), (58, 5247535973358090351179425456097824858396677324739013560644124695958865)]⟩,
  ⟨7,2,55,162,90249196287838123476529311038385360842243979937837325563557066823533004230871985290895750748561128838518293717275688573791859847855639271132789722438390871758134962573839256293007452188953148017849629753380943013650299819999688715265946689773600,159,3506699614651145784835079183347611725310973269608482393247621075003012275553845214019030558731877494679102065941123955162920117689862555660347744,[81, 81, 81],[52025119586866499040401436395852735666415106117330904087777555035094137818393110883372638288568394584728170855418228258070138304035138902721447243371594844356438466059021235928691572926198248952302306230711773871397423621193490780198199217679032557980359642316800, 3398513188151872789772895336868654424845187946155060953461383770469038673285762590204768574265321499897321099503418315547885336227325152710406660702864794316538748256426048518355624627728815207032982730217254404266825859421322610117335755847966016267695947776, 159932290251244619442763678398690542682729071288303409152194326059616779215036569467087468259096434297769902610550657917424026514601389794227996663617123738995785740806978381735065653996471254042785673690322894171062455442727314273487896499789326668791808],[(58, 5247535973358090351179425456097824858396677866337780747997994964325717), (58, 5355375760026692910358093516445903381091226444027943037922409405322587), (58, 5193616080023789071590091425923785597049403577492699603035787743827291), (58, 5355375760026692910358093516445903381091226444027943037922409405322579), (58, 5247535973358090351179425456097824858396677866337780747997994964325713)]⟩,
  ⟨7,2,55,163,6588191329012183013786639705802131341483810535462124766139665878117909308853654926235389804644954697059354058320257155118809936865846831256832956840455571600764343439145817808631213921069444155608624452652512965869651046698844495053569563702574000,159,44770543625751324772126074050193560618338376223204406558958307191363601511377007569789622312342768724127475020433092891846527452368820393001697645,[82, 82, 81],[3797833729841254429949304856897249703648302746565155998407761517561872060742697094486202595065488361237778184877279847875657672613864952916026065052328242425450946237853924923954081447719959855769200105577639613300885712426997489081855273235050536244921197658112000, 325368709934653921211516471068267854395694351338641239026058181484687987109994268058514323966406939552943540735176985699227037508469976432955181886529611941455994160400082667142496954158524369946986061613519037498790798158647535132608141704795045182554641530880, 15311684867770082458176655250110253528082483580410134685480650620229367337420964439898649108759509054383993220383204736971676659363189900702371416374330552499846781855747736068862005306358413057454272842135137790123662835646975492953224831460745334812049408],[(58, 5247535973358090351179425456097824858396677900187703697207611856098645), (58, 5247535973358090351179425456097824858396677900187703697207611856098651), (58, 5355375760026692910358093516445903381091226477877865987132026297095511), (58, 5247535973358090351179425456097824858396677900187703697207611856098643), (58, 5247535973358090351179425456097824858396677900187703697207611856098641)]⟩,
  ⟨7,2,56,164,599525410940108654254584213227993952075026758727053353718709594908729747105682598287420472222690745467120326684957156583240231982054867074845793906706483995035884931552871143759850221899076804107441428810561561982224244025979549534043419358862275200,161,573342706026186071970057748322687838569048868177958833956127174959466308251648266359214123562674844828421194147242737273027004975316586465285522919,[82, 82, 81],[345602869415554153125386741977649723031995549937429195855106298098130357527585435598244436150959364799832713530249908410205592306078712709149887814723105456356378460618399518389316785177471871287724242730263388647971878719222352781541796660549334071535665652799897600, 22576323108892890942461343722818471344246583526308069913843972387225823906637320886730277638844499340211959180716864713696292987162351727123364459225977283831957935003357646123601519785309302941412069526806769486155908514340180607879554530287645239622588600156160, 1062430204139018006958279115602501275041369220568199546998026908014034264325487930969862051645176136143661283722446185767154029805707926564768653638685594800489321496461486332682415271053676190318548945481901837962696344623226709453759560383432991576506236928],[(59, 85686012160427086565729496263134454097459623723417108249448687935001941), (59, 83960575573729445618870807297565197734346844623464452682587644530365787), (59, 83960575573729445618870807297565197734346846480374511610658056879052123), (59, 83097857280380625145441462814780569552790456001943154363192329002390867), (59, 85686012160427086565729496263134454097459623723417108249448687935001937)]⟩,
  ⟨7,2,56,165,44364880409568040414839231778871552453551980145801948175184510023246001285820512273269114944479113842845632775464036738773015093735760694707097237288668956046421204154084611844865771849976006099085796622899716258157184214591360772323331459507437510800,161,7364720406187589125010006555183433705721684063722444511257596158142781114187512798639714528256867186946921501463860281839308981344766641856168151140,[82, 82, 81],[25574612336751007331278618906346079504367670695369760493277866059261646457041322234270088275170992233267182355005151509687138684080920179380847153465879129574866511776332950897311872552792887044367517320649716877342769127806226490166659620497634072292653573068973670400, 2191032892699959505438351916173715731500605761914410103601475794117888905198701401106035457589783783392205746462180143731121164805945664934447684577797122234918826614606503452358715649977115849728206480299657043739314033772508352195491897167474903800394551780179968, 103108885899563735273361596454242447258107444430481846972026701276624559650192774538277503098386508204454921550053889877556914441424851406582101609801414713380368975308192748714509647193942307408020182887271681187937431294206899494839545836763231599872954073088],[(59, 85686012160427086565729496263134454097459621673078918183037607633327445), (59, 85686012160427086565729496263134454097459621750450170638373874814522715), (59, 83960575573729445618870807297565197734346844584778826454919510939768151), (59, 85686012160427086565729496263134454097459621750450170638373874814522707), (59, 85686012160427086565729496263134454097459621673078918183037607633327441)]⟩,
  ⟨7,2,57,166,4081568997680259718165209323656182825726782173413779232116974922138632118295487129140758574892078451577602111755314190909311664572626285215643624729587170620491123817494714077888940833471821854220444975085700226879582821949617879142667807531245920980000,162,94887784808048066090006826441395645761459414945312667389906729959453109157101805918807313352950556445450047615021313211533043768016305915945997261046,[82, 82, 81],[2352864334981092674477632939383839314401825703974017965381563677452071474047801645552848121315731272799083767046571593912816600303509143934088702856237037805855015954878654695108966972422439301211599420834718952486151188749553204544063416772284002891506683289523978240000, 153699607725342801536276828064948152911630740647105339973449764012233409156386880596859730165253346102029224013703217485583974621673948859701905048028967338149162929337130080290887692375487601495381522375897816365487202202058583278508473678961863765136642061948157952, 7233024829778434591371964219021828680481641653628302515962567189759545271527921834042820847600358880456158158171796189385448953240466870577086031710046134211267120445800650375811785219343689628342118824072707678954865348784151459950421590844193290132233843113984],[(60, 1343369209179671129901932916761043163749549512737491203636022037587006805), (60, 1370976194566833385051671940210151265559353948626172749856672134482203995), (60, 1343369209179671129901932916761043163749549512737491203636022037587006811), (60, 1370976194566833385051671940210151265559353948626172749856672134482203987), (60, 1343369209179671129901932916761043163749549512737491203636022037587006801)]⟩,
  ⟨7,2,57,167,306117674826019478862390699274213711929508663006033442408773119160397408872161534685556893116905883647493428725135346450886467725351372410262911239956079178807220968579206858609939678472599248786025135214955348471439983050953890676303346519851155256156400,162,1226220418548394194126224994766288531738205575853624240772712304167517925758025610256778559790666484301589703490584366807561876826827526533287464377673,[84, 84, 84],[176464825123581950585822470453787948580136927798051347403617275808905360553585123416463609098679845332633339821994541717718504343796174333077749773403273375848631573815200623150884851039903503061581713029750354008861724749879922176568926951124620234158569742265308361523200, 11527470579400710115220762104871111468372305548532900498008732300917505686729016044764479762394000949336521591173001510152630900027186366331622906246539330283680091311532422045105554607328327501703773992353794306898376344043056804625555385422493842134150548544064323584, 542476862233382594352897316426637151036123124022122688697192539231965895364594137553211563570026915642880680253038937498064956212425886781066222405329926082894351040792689875391443390133899655134132434451017864106240386642778806506706230460782685604069475597942784],[(60, 1343369209179671129901932916761043163749549513279089970823375907855373653), (60, 1343369209179671129901932916761043163749549513279089970823375907855373659), (60, 1370976194566833385051671940210151265559353947388232710571291859583079771), (60, 1343369209179671129901932916761043163749549513279089970823375907855373651), (60, 1343369209179671129901932916761043163749549513279089970823375907855373649)]⟩,
  ⟨7,2,57,168,28468943758819811534202335032501875209444305659561110144015900081916959025111022725756791059872247175419860304079430889877069492554967225153039689928902764142791447061995472232941291155887311753115595927715156076092871945701059895196714100244207725290296800,165,15893633143410597759090144377235304683006224029288507051956327646350084030520598592640114022070838973482610535362790941524531118052024247835096339559916,[84, 84, 84],[16411228736493121404481489752202279217952734285218775308536406650228198531483416477731115646177225613746062658988619276447086216895939124596492761923878750473298341661573211468114474296699944022202334638492545497007794710731028772084101196853280807399933071435321267611238400, 1072054763884266040715530875753013366558624416013559746314812103985328028865798492163096617902642088145311836727284675954526738407908122744443681290019646364255650021659843186534959975483724018643755283997631693929253257125660023522301851089826420310678498770051552772096, 50450348187704581274819450427677255046359450534057410048838906148572828268907254792448675412012503148059117857065496263689686838303981832423219212036859172800352476583662036948049147775437960001494387403004828017772168883591769461324246981831575048212922683403272192],[(60, 1343369209179671129901932916761043163749549511344808659439969228325492053), (60, 1343369209179671129901932916761043163749549511344808659439969228325492059), (60, 1370976194566833385051671940210151265559353947349547084343623725992482139), (60, 1343369209179671129901932916761043163749549511344808659439969228325492051), (60, 1343369209179671129901932916761043163749549511344808659439969228325492049)]⟩]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem tested150_169 : batch 150 sheets150_169 = true := by decide +kernel

end SunTail
end
section

namespace SunTail

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
def sheets170_189 : List Sheet := [
  ⟨7,2,58,169,2163639725670305676599377462470142515917767230126644370945208406225688885908437727157516120550290785293171131729743787646125472577189302654333894334154443142808706525846156678418340271667609622226558343522351969079771943294113778637557283303174700428773858400,165,206617230864337770868171876904058960879080912380750591675432259402551092396767781704321482286920906655273936959716282239818904534676315221856252414278909,[85, 85, 85],[1247253383973477226740593221167373220564407805676626923448766905417343088392739652307564789109469146622369680549532251964160133202120624029492040234620858113737329025125282765991461614357581665271411425277114003731460322841678739285806019559092650496199129928659176478946099200, 81476162055204219094380346557229015858455455617030540719925719902884930193800685404395342960600798697584933600915342885784098274266120381853649693276861950702063536217535880507927882726746558398205630007258463028407018646325416396820398189146513012385461659249428670709760, 3834226462265548176886278232503471383523318240588363163711756867291534948436951364226099331312950239183844176666745548679938929691530721932716682742667517692111584456135186873599527651060794194657130689245422901424820992594032687370663971215900130937422474551113023488],[(61, 21935619113069334160826751043362420248949663155116873270927219066081744213), (61, 21935619113069334160826751043362420248949663156354813310212599340980868443), (61, 21493907346874738078430926668176690619992792180897968531396817515758589275), (61, 21935619113069334160826751043362420248949663156354813310212599340980868435), (61, 21935619113069334160826751043362420248949663155116873270927219066081744209)]⟩,
  ⟨7,2,58,170,203382134213008733600341481472193396496270119631904570868849590185214755275393146352806515331727333816910911173931590973174900606032849896819366219121189412450833798594392957840708799795260639701426705549881644773532735623188860202331990608901492066830907658400,166,2693959096814203481642952328926110336280735408917513770582427906090997631258351335936816295581871606354139230541757250806163673550764852380621692685195257,[85, 85, 85],[117241818093506859313615762789733082733054333733602930804184089109230250308917527316911090176290099782129678863997269782605313037348995164159415417111369831990969400799242927138159499453658206824457163321485516031441597118322911715228989105400250335303513856925986224717640499200, 7658759233189196594871752576379527490694812828000870827673017670871183438217264428013162238296475077548613087364763315256223007103970105182804994520019978311687161181539496945307710864351014934770721791032617553431598562752179336253053207130835129884866532480230916681105408, 360417287452961528627310153855326310051191914615306137388905145525404285153073428237253337143417322482134481303960211920931731135214619744410744364391966865964562378835442238963736469896093353542436918687445825279020342063755221779745276739475622238660593856611423879168],[(61, 21935619113069334160826751043362420248949663155658472038114572936350111061), (61, 21935619113069334160826751043362420248949663155503729533203900401987720539), (61, 21493907346874738078430926668176690619992792181439567298584171386026956123), (61, 21493907346874738078430926668176690619992792181284824793673498851664565587), (61, 21493907346874738078430926668176690619992792181284824793673498851664565585)]⟩,
  ⟨7,2,59,171,15660424334401672487226294073358891530212799211656651956901418444261536156205272269166101680543004703895477825104332068561855883590782185897218997474255226728111790671783784098843456461123223507126390135487629581036287765385931110918508358250091185631173210809200,166,35228086383135655973928155584877282549111834352747660040119596101914343069798317468255467097390285322507526931261087944011867010920914967175640652931016572,[86, 86, 85],[9027619993200028167148413734809447370445183697487425671922174861410729273786649603402153943574337683220144697715340811820693401323660215102951753485893866353119533486797572542583440194968370512992301090884462986740072532852782506765403622717741658754913947607592017674286766489600, 589724460955568137805124948381223616783500587756067053730822360657081124742729360957013492348828580970992324225927333835506029534736952424383778202916990002294164793169515197252677662623193485386413888692626369314489785399510230253419972479961174975171081355186213150980571136, 27752131133878037704302881846860125873941777425378572578945696205456129956786653974268506960043133831112548611318151966169217896475571533922068462280267015642299175666927777674634355431991674488882849578705881462537813964409390732735990271860834504730470184095389671489536],[(62, 343902517549995809254894826690827049919884674932743637720195868774010557781), (62, 350969905809109346573228016693798723983194610520246113552682293579181036891), (62, 350969905809109346573228016693798723983194610500439072924116209180795049307), (62, 343902517549995809254894826690827049919884674932743637720195868774010557779), (62, 343902517549995809254894826690827049919884674932743637720195868774010557777)]⟩,
  ⟨7,2,59,172,1487740311768158886286497936969094695370215925107381935905634752204845934839500865570779659651585446869958791806433019025647442212755530888060610394877703262889474688227934030070049005637811509742577534492125618190637998618029420214026683047483889200453172829256000,168,462012021572424958939977707342271428207953534175231687445940165881059776285530033117056713105739006506722295654218700689346055987042055611142710927953446124,[86, 86, 85],[857623899354002675879099304806897500192292451261305438832606611834019281009731712323204624639562079905849412353069395611328759295973905702363368563157305732380970329115745766770403344904576216162018004924275529566681123648683830820723489025575897171715946034945914241031683964928000, 56023823790778973091486870096216243594432555836826370104428124262422706850559289290916281773138715192240068221807227212299862772629956866409072821308665011717966209555385072495159675527140762216460328773093866657522185733703755557199637385556492413981784013466002125809730453504, 2636452457718413581908773775451711958024468855410964394999841139518332345894732127555508161204097713955494346828765921980068554973950543603395474821228770839963209342032361515464203048849666687833726065454753086279909162656590707501735901474208690663010960715110630192840704],[(62, 343902517549995809254894826690827049919884674901795136738061361901532452181), (62, 350969905809109346573228016693798723983194610489297612570547786706702931291), (62, 340368823420439040595728231689341212888229707108043898821818149498947212635), (62, 350969905809109346573228016693798723983194610489297612570547786706702931283), (62, 343902517549995809254894826690827049919884674901795136738061361901532452177)]⟩,
  ⟨7,2,59,173,116043744317916393130346839083589386238876842158375791000639510671977982917481067514520813452823664855855632692049447191660993663217004006805898426359792805527575340081360168376686566530086960009068468380615814019208984815728068633656528337768323001252246076593768000,168,6076819373438453926104322336741575209237435813642070994485382669219163305636133875852118907382497065552354584987730461663020001424605286500075636397055149499,[87, 87, 87],[66894664149612208718569745774938005014998811198381824228943315723053503918759073561209960721885842232655589464601342045157657671530892079789541981550004222738415313290439213715543863483353495491524578451446080679469515709698873045792502679626695501297273415952877972187932245622784000, 4369858255680759901135975867504867000365739355272456868145393692468971134343624564691469978304819784994681900197367557593816233883205868736333597780928144572086549254023282535865997536180184181779998853650075167522603291680202312864510698816758044792808652614473123334673735352320, 205643291702036259388884354485233532725908570722055222809987608882429922979789105949329636573919621688526515677744512044584922793413830253431041274979324158556899591712978655504124648168218101045191172282435759917674286774881636581434594315061297090914631858491962736578134016],[(62, 343902517549995809254894826690827049919884674901756451111833693767941854549), (62, 237008270130903557315105327895880479712321899140626761640565846055375967579), (62, 350969905809109346573228016693798723983194610489181555691864782305931138395), (62, 227290611274622443502397191641794427875270737707772171744669343814675961171), (62, 343902517549995809254894826690827049919884674901756451111833693767941854545)]⟩,
  ⟨7,2,60,174,11140199454519973740513296552024581078932176847204075936061393024509886360078182481393998091471071826162120770829558374530022590021245488445507605216876178905921380388389156273440013176140968901932482362262401155877359471860762673085185336182456032039095922291476871600,169,80158752880437609345489551512266626875006699401714805242465198406836786164223823165995478160871878658021252691506840823381882187130448146573388082053618273690,[87, 87, 87],[6421887758362772036982695594394048481439885875044655125978558309413136376200871061876156229301040854334925078059867222171827724320144685228944925333439180688425542859315554185252580120272381947887264199700403930498869190894718201002046559562822069267126742412220557701400308252200140800, 419506392545352950509053683280467232035110978106155859341957794477021228896987958210381117917262699359488710498939602446520670249940860795452432378296545687175862796365056256467290740927893674493883291288355517337039572967084190238045397862767802175770289283666306240398319044001792, 19741756003395480901332898030582419141687222789317301389758810452713272606059754171135645111096283682098510120092970839424588123594255956340674568501981001481237984365193685391666270155714841832773323448724241628683678968036451819933711904768905075166721849421824267148710641664],[(63, 5502440280799932948078317227053232798718154798425008367691125649599822140757), (63, 5615518492945749545171648267100779583731113767825047981010908446482549806427), (63, 5615518492945749545171648267100779583731113767827523861089479207032348054875), (63, 5615518492945749545171648267100779583731113767825047981010908446482549806419), (63, 5615518492945749545171648267100779583731113767825047981010908446482549806417)]⟩,
  ⟨7,2,60,175,1490672903355322155059466042339725582904189040563060045832628532503844054934833046824725680982846694203306889211358632473487968060575201121737501171733996479620862651394789663730010231436423235911995384220354698794316160235692790114748623590354155847558274839275085303600,169,1060400627633601661809776953665500467396095454762217763127161303514353969322180815085412861572227003610865152874296779457562971459907175726147086371950901309800,[88, 88, 88],[859314423306537504510999151137442082978862375600762305940848673043798400339100905723423234018309495208142942365997241676298499615166948786160366282717765980539211378938037361690763967776841373462229053492859103893745170360580766944006966318929444239192981600232922843972890081515850956800, 40438896704731714071775090995987806085679439032116326627709975813484350383257218018297822275999637416440841158510343283730993831214885329494551277557695684199739825924038332856029213013682140146083429577493287147288910919240307719356365798996194969302765761409945685920495523302735872, 1903033770111188114268676310535574906265944414844271995732173904266147304821113616582719863150992127721372120948076597962841538055355385228711524283057910662255929538960000981474054363764295032216145619820199209743615717833207420309762763662366761380290816407287593842113008107520],[(63, 5502440280799932948078317227053232798718154798426168936477955693607540069717), (63, 3799199710353570454360018436337059349460460321837453290829084625424005043541), (63, 3636649780393959096038355066268710846004331803325592687953994881309714781531), (63, 3618981309746175252742522091261281660846056964356759127120323483029607388503), (63, 3806267098612683991678351626340031023523770257932511182768576962937816454483)]⟩,
  ⟨7,2,61,176,85367348419986558773553391478164364807857271180124833898038454746819259177279112354922207374942823403880307651378524574538923196993948766920706485365618565446448628296352260904597548255358228156449522605737730294013594402846149178785856606463749139783527782060194125475200,173,14067804037272114126423458051729070556346415549778313991619185506418448291953371386332344633410997511009513744693583959535416982273348380774692125196119172573435,[88, 88, 88],[49210925892333922119398396339841593513273845460467192230373692325032864050827274947156985185133876066768517144478413794983547654109691913824598234677521254396277932402401423188459203604999115560343573728074295365028048666700552429035933057521801106460039652009429179415024076859194841497600, 3214677486075039659750878374978220399085055425227472350137422579077413677037618723766150506599984065191761091733738375183466877497660855869703703549569593707704232529128272637440012777792236550368010198983178647066803978697727520481567594983198619462774176716363072040352570854831292416, 151281076254019570146913997608353077882749188234538480549721764499141807980235896213412448486330821855920840846399637415279598182452498429140350383749869113808864714754950546946075134133293013565744937527738210283759487366773531884288606191296753340648299821473388658132045071908864],[(64, 59091022183469878313360329380679747816172980608914879449850615628176100791637), (64, 59091022183469878313360329380679747816172980608864123908239915036905236698459), (64, 88039044492798927169253075632851724779490476774819940923686576477995540518235), (64, 89848295887131992722746372273612473339697820285220574736803101228119183168851), (64, 60900273577802943866853626021440496376380324118800530206624422183941707765073)]⟩,
  ⟨7,2,61,177,6829387873598924701884271318253149184628581694409986711843076379745540734182328988393776589995425872310424574879952034270796760099274181747809713136099898538219225742281815322848206999595988837672276290974489228161555075104640548200069877791533323219308907269040383441943600,173,187159959783878074275664907253097650412623788672348368711555345413941599322478565003995743920927065769990950067494704379111009825549181787379518873671094261200977,[88, 88, 88],[3936874071386713769551871707187327481061907636837375378429895386002629124066181995772558814810710085341481350096449102670665499477131878952948060081606785378500405543166112240316737673069216483911595844182512746389092056711444437497456528325352722899302651404043383350351943554399172611276800, 257174198886003172780070269998257631926804434018197788010993806326193094163009497901292040527998725215340885936716864338763897746118542934698270213454670397466743676145210556454497437521669202382487545510413552631210204773353133451186718773294882670679939601262289710766214415776525320192, 12102486100321565611753119808668246230619935058763078443977741159931344638418871697072995878906465748473667201735406351090316463108587082862264889078653834993752555384085919163776309195973082085040614479753293111489113012106200720536606106123610341354463338365355261892920453879562240],[(64, 88039044492798927169253075632851724779490476774819321953666933787858090956117), (64, 60787195365657127269760294981392949591367365149407299263520708978570925282651), (64, 58864865759178245119173667300584654246147062669606625837084401431564554966363), (64, 60900273577802943866853626021440496376380324118837049437783340902051231929683), (64, 61804899274969476643600274341820870656483995874039842224420174037662851503441)]⟩,
  ⟨7,2,62,178,669280011612694620784658589188808620093601006052178697760621485215062991949868240862590105819551735486421607709519557633132877949954163787261978331359768284049935973185454219572784865374017451907566616543754820626614556099059841534343190490718747294389287133730084855902724000,174,2497025309691895922670032230762658108482040015376643456576220128740008099011508507130889445078177417139223544082696882676335019921641097462056181631394407176449588,[88, 88, 88],[385813658995897949416083427304358093144066948410062787086129747828257654158485835585710763851449588363465171947022062601693233920216997817389589866357676642650776372272545114037105672394817115313154486093574661186107930514351956987036720055436660733563927772908129613007400713402429904781312000, 25203071490828310932446886459829247928826834533783383225077393019966923227974930794326619971743875071103406798122709567531991607126703192889405016027859359209494021000022544390398980441516123078686879325693070458062210482901448699849539466131658897425166105283973923322624495562010835025920, 1186043637831513429951805741249488130600753635758781687509818633673271774565049426313153596132833643350419384655910886625787263214384353326842497354214852878369766208465180420918835580808958388997815466839205751519419591001352899092671400825972079484659364851455499292729580952439750656],[(65, 1437572734194111883563941956377799573435165124563469774666963921396711773017429), (65, 969881248759014437985924774741146070621566827124905933976342273489750147831131), (65, 930982343780853528585818896964789976577108941651807290050679709556449866519899), (65, 930982343780853528585818896964789976577108941651767675969422577387653094544723), (65, 1408624711884782834708049210125627596471847628397069537177413808436932683601233)]⟩,
  ⟨7,2,62,179,54211680940628264283557345724293498227581681490226474518610340302420102347939327509869798571383690574400150217804212054600483476368453142052209829835233863347470998545366298299119109932815458895809180510133955335966484999239823669154994877020970129610999823426440021528513397600,174,33407921756767535640181527034166841028349916526386417821347415860897147096489705642470137495253695115658101753553559529337825955866959336388940790308478560643436108,[90, 90, 90],[31250906378667733902702757611653005544669422821215085753976509574088869986837352682442571871967416657440678923865596956572573487049457870230261327294651933637641493232257768790444491517008656575573562043862613646512116664733670910237512197563622518892928231554654481084657565377547621754522828800, 2041448790757093185528197803246169082234973597236454041231268834617320781465969394340456217711253880759375950396885130621011842479811987707912186102523610459599527915251810715201296789760302097932713319911068162586856499440409121270790308302976347244805282891172997549330264733683818071851008, 96069534664352587826096265041208538578661044496461316688295309327535013739769003531365441286759525111383970145314292936889078080152283924380682367399239069709197208207730495734118448249165969304635515791332026456225570217010551738179377040757109382476236506452938043799215631651131359232],[(65, 944551729238351520237018621770495590778664017979315629693300207692142637585749), (65, 945456354935518053013765270090875965058767689734517184539897755447479358035291), (65, 974404377244847101869658016343047942022085185900957036110705000576055219426651), (65, 945456354935518053013765270090875965058767689734517184539897755447479358035283), (65, 945456354935518053013765270090875965058767689734506043079544187025005265917265)]⟩,
  ⟨7,2,62,180,5366956413122198164072177226705056324530586467532420977342423689939590132445993423477110058566985366865614871446328833210874159169602580633759392415549430530343005821143528822499812732627450515442536100170442995932805412451522055051452556463675453465649607623463092405140992935600,176,448214304210758427304154289349438467104175126625221949805926263336779326155911230476038183963317562557354163430843982502721423437836237545870613877445493026688260964,[90, 90, 90],[3093839731488105656367573003553647548922272859300293489643674447834798128696897915561814615324774249086627213395658538390939791740090476077585574528627246616180041601527140787607590231661021118655424413034373064688191157862576199270865192244012566737474730369655559223055627590516852779503111372800, 202103430284952225367291582521370739141262386126408950081895614627114757365130970039705165553414134195178219084912565709289125549711296957028623517371555546450924445821660338093805295963014666561413125843297909923321563466807083737530551746385111687688606783923358672022551808046936180737966080, 9510883931770906194783530239079645319287443405149670352141235623425966360237131349605178687389192986027013044180038575099372017003124606795795870876838522259181280009678270191758250514737368836332424732739657968033504636150490771047617225014240751054772857213201065051391073497295855026176],[(65, 941837852146851921906778676809354467938353002713713441033586135186682274485589), (65, 970785874456180970762671423061526444901670498880123582043450531188660556895579), (65, 974404377244847101869658016343047942022085185900925468639703223379045291758939), (65, 945456354935518053013765270090875965058767689734516565569878112757341908473171), (65, 930982343780853528585818896964789976577108941651308322843595245969398338262353)]⟩,
  ⟨7,2,62,181,440090425876020249453918532589814618611508090337658520142078742575046390860571460725123024802492800082980419457355361371733698074924389796901185938245452016995547881876612072217081435040556755809866046237479201746844674074271311444928417584296807219848496933096703172786092341829600,176,6030106741372270952207478205630409695742165778986790280059202508919999729862470764908192624623155055578838568742991367882717409454128437496363693670715801957987935754,[91, 91, 91],[253694857982024663822140986291399099011626374462624066150781304722453446553145629076068798456631488425103431497727111855035190138923769362495228604100168259016157963772023385152550691863733240152886902343117851785491010165532648049408214563768261254900765142032632970702561044499955088107225533644800, 16572481283366082480117909766752400609583515662365533906715440399423410103940739543255823575379959004004613964916000042789824416908831172998473276028544718452604353468861354382131843839493424449176709367732186134587411332849887514496035756246211916156097068370718501894576831011860593259176787968, 779892482405214307972249479604530916181570359222272968875581321120929241539444770667624652365913824854215069620559351086830610169029735619725138520945929516774559333489948299605728261551618349867372686095906583838238249615283392918301705729784981254139920486911274130673695559128757439561728],[(65, 974404377244847101869658016343047942022085185900924617555926214680106298611029), (65, 988878388399511626297604389469133930503743933984129881488989551021763392804187), (65, 945456354935518053013765270090875965058767689734514476546061818678128016201051), (65, 1408624711884782834708049210125627596471847628397076810075144610046047715956051), (65, 944551729238351520237018621770495590778664017979314237010756011639333376070993)]⟩,
  ⟨7,2,63,182,44009042587602024945391853258981461861150809033765852014207874257504639086057146072512302480249280008298041945713801691324805043814212689965421863890175243473064779538894920520813570101374104448967049352373332141589352974897395186529854435297346292198311678673111594123653048892360800,177,81350587526129656707252003438023450028086628146134657595823123854399804911132561993422102531089794318081763159587732267270701123688227059291274929750182270631440692424,[91, 91, 91],[25369485798202466382214098629139909901162637446262406615078130472245344655314562907606879845663148842510343149760182130498757350732605682859511180018542967597284235863552128590050950722350862521869535257672144142651626407686340895374724247833342636095241612540963188982570549253822185220076250490470400, 1657248128336608248011790976675240060958351566236553390671544039942341010394073954325582357537995900400461396490781550443471952988111318303883616624981576383721419622395325942308759404917028946699777587023434769773822291823097483399401905373155735886338146388273160069934450115220625944661574287360, 77989248240521430797224947960453091618157035922227296887558132112092924153944477066762465236591382485421506962017419090315249297077667840199325949306652629624014438904799876812790740806553925311876289407541507398872562521969603495550615085067353227873247452353358403644966757883462344117321728],[(66, 15127301678968288848220244321454015440940283035752261335297931947976645838476629), (66, 15127301678968288848220244321454015440940283035752234100617067669610598057743707), (66, 15069405634349630750508458828949671487013648043419411342717260306846091694675291), (66, 15069405634349630750508458828949671487013648043419411961687279949536229144237395), (66, 15532573991298895532202742768984423118426727982081973598875090642877744213235025)]⟩,
  ⟨7,2,63,183,6271550403917514941441331345812408511386776032279018271113973263197462428420685328433609122103523193613420262796731457569354037375475822039847154664636425752781322090644343183447495436377756468897852824392173046896600693901168367442746264359752526167353042704268824621433658542649281600,177,1100490350082592148202366690037454308402666122472017556349704894123487870335480106288311375029954371571630177744457827993003270979158335570754180875393235469294441627115,[92, 92, 92],[3615302663951130107838967079312437565715356658629002447177001218047834529037250519564559970305608058297102746478924738920146814394720302658257704326034320451259941577688984686070975947961552580303541803741986037215870328038943488661370661822757451599338211153300452196169961377902509179007404983766220800, 170134291964175028722239235345084286635357518394565685500360062403132022053829019683315998357887784688588674027347432618820351082355059255342790925332325654068525276953979806118249949315122217269116354759925365403552536178813982722644115532113745210489475670400073986746634605566313768560550148571136, 8006432653833937830757104116532670420540408494923019407349753756671012863891208802162665748593522952728211411330392081715052498734337861491822986928395490480737388149196450120154635092030580067912316633172485512903830933086772176672805523471566432019721486439812043781636192772836724121322651648],[(66, 15127301678968288848220244321454015440940283035752234642215834856964468326110549), (66, 15590470035917553629914528261488767072353362974414795118834858720261975677179221), (66, 15518099980144231007774796395858337129945069233998769688938945274920762789959003), (66, 15822054214392186020761670231506142888059902943746076169542521432941534755263831), (66, 14895717500493656457373102351436639625233743066420953514136919688948642066830675)]⟩,
  ⟨7,2,64,184,368927804011867775117219905870041594782027232130059137435104609900661389458417055525870631691929714309562485630891008265557179307348550073551849582416035357774151070612320134565942941730710870431555945209820439124000030531795021588335360074979511567109160618623772972053903318014651054800,180,14927777395010375262653279165182950649781322687435461204222647424150144132518334871953167374759669084927302268776670321750869890314697751275936506906993376869798594538874,[92, 92, 92],[212672399446331275682100788808079864701446389712017754654199967748832724245501980854468473746194176746764206624423586198876137558285173910386475616330192468349093087713943999320749132781805543252462353731582658285091888341077271830731776448381480690254670124529252964202531046138742762834379867750295142400, 13892711059845786943082843757468537431013861179761027073999553686836644690133521959111356903241019633057067886781175200146074493296741217803953150359297139333761845789442520957444319566102189888586662947412671528010601399320447330890096578851953899887293746131436286709249359567992498017172870609764352, 653783868000291154373136738752478267035010432136031429808399821495674983182516551250669746078345559375288492862542774728399671209322541861953493477992495862706854486860639018783527276436946869301056624207055700928041402905473834025426080314166971763709311008223000169849426559809565891367471677440],[(67, 242036826863492621571523909143264247055044528572035704757851786296220497253078357), (67, 238331480007898503317969637622986234003739889062735227753569811459431950389712219), (67, 253152867430274976332186723704098286208958447099937219950620382212444830983624027), (67, 248984352217731593296938168243785521526240727651974159645199909188159958316586323), (67, 249447520574680858078632452183820273157653807590636751611918682373318208414127441)]⟩,
  ⟨7,2,64,185,30989935536996893109846472093083493961690287498924967544548787231655556714507032664173133062122096002003248792994800909876803364705814318456868030479047117785134213621360977438996854739188279168701107634116418304755413121872443433819102875239250779614861546574256267755076562594085686486800,180,203039723999201220030240045513462039012980282624467612268520918998418986177384322082205376192115830711911756592544176049073573401925393981891958867517947270462810779846220,[93, 93, 93],[17864481553491827157296466259878708634921496735809491390952797290901948836622166391775351794680310846728193356451556000700138752914837307999187898801236097125493830599810649963069620090216972165169213324080721859312902064401190826256328153197870039769291663571539379049440074858668965913964773238299321958400, 1166987729027046103218958875627357144205164339099926274215962509694278153971215844565353979872245649176793702489617068022376161332804464796591885316447139253830876954822294584802238022119973097109340962626613309161946020067753937514294832390344393185958614570722839984416200131868473492167579862942351360, 54917844912024456967343486055208174430940876299426640103905585005636698587331390305056258670581026987524233400453515485977503745126023651938233731132540188982944557091266915994213472289960474600080987619901142564927788160197741027604852416285613123289204768571925249976056138762827805369315270590464],[(67, 249447520574680858078632452183820273157653807590636718806507641310740923587335509), (67, 249447520574680858078632452183820273157653807590636720044447680596121198486459739), (67, 242036826863492621571523909143264247055044528572035722707982355934234483290379611), (67, 249447520574680858078632452183820273157653807590636720044447680596121198486459731), (67, 249447520574680858078632452183820273157653807590636718806507641310740923587335505)]⟩,
  ⟨7,2,65,186,3160973424773683097204340153494516384092409324890346689543976297628866784879717331745659572336453792204331376885468945315309821419218171643788070564605492346223657731024328761176393564284227216129615774249143413855519598825211439533132120169079005587393717257684110711249869990752612760374400,181,2769092647606965906005980118838559591419134276235002459191130634785282457574501786111800552585320552206502489984851665137870430627008145970556300021858468938891865681804378,[93, 93, 93],[1822177118456166370044239558507628280761992667052568121877185323671998781335460971961085883057391706366275722358058281171541940671560780293519435159442416604737061927465384144828539884290106281284817283997301326029495722933788987720178228228665690174858285593338450758670662588957080589950907934414908633907200, 119032748360758702528333805313990428708926762588192479970028175988816371705064016145666105946969056216032957653940912789978047103615106955325866866087614259334021108129328343295001364255112049835043785944611471370213070310930676873843967823040311086532595967738757708853468245055400412193763652554790535168, 5601620181026494610669035577631233791955969382541517290598369670574943255907801811115738384399264752727471806846257254924918803729704746670582025444482240188521301859759353934173252528511557802465154140746056244098178812450560566683010481232220270711238086548928112342925699894840887690383735773986816],[(68, 3813303680126376053087514201967779744059838225003763584635995097652658011077711189), (68, 3991160329194893729258119234941124370522460921450187976273097346557880338661348699), (68, 3857767842393505472130165460211115900675493899115369571130667124194738852052440411), (68, 3991160329194893729258119234941124370522460921450187530614683203820981374976628051), (68, 3976338941772517256243902148860012318317242363412985508707071690218841896803734865)]⟩,
  ⟨7,2,65,187,464086608232123032484809353066025402773599180513685550733772928881236378989285909516586753511847592264857370067714414768536685929530522558436704612165452073429653522634721179121857575626528526026313476819882902737040482771728806624041709169031856088333114525594261050561173855583595167989097600,181,37866772440000597724066433890380333043369924085733888977558036871013207231228616840258754521797137891428521352764866277497901396602764932606809302223142229654336497611276848,[94, 94, 93],[267527715315433811266593912406752670256288791351673256532928995918962383203041435208354601697453450551550108491381785507163267827473097941688060042274313591318145989974317986696226767759192307898405309333727081581833233053071402286359527242889638926185512983362260687350080263536274398038144251748593139764428800, 12589717281440858518783508115726465326865263573211539764463921651550957576014787747984893984265822602274390155690752599197318918736410299518960740258653702937836580750519677298796066191955289152242399155457586769781843181460039543445767575207632998404001608651522642077303691983240911544075342307938711633920, 592465648053424684526534874173586701311795628795302510833749260062540062966290712244638464743776269889663861404667011731804162822835630598030124672755554334312323503415091850651824081843757283737765669889814292426803351645436855270698766345295839395568013132021752875443121172686716120202119886747467776],[(68, 3813303680126376053087514201967779744059838225003763603205095686933362134564574549), (68, 4050445878884399621314987579265572579343335153598995478357904818981568224067163477), (68, 3813303680126376053087514201967779744059838225003763630439776551211728182345307483), (68, 3991160329194893729258119234941124370522460921450187539280263478818643299270497623), (68, 3976338941772517256243902148860012318317242363412985517372651965216503821097604435)]⟩,
  ⟨7,2,66,188,27674322333893595516023998043844490942729043639414985266957512485740728701621925239433249555805652950748921204632279627790339343231781937888198141187120383695034947933330440033457180620271855173587518564667608943484979436297345554056460440305515576869625216980370424705307826822337931831626391200,183,519203025361259136814182783350992047812208924278897481680746889547955218433627690319266899480947926151756647633259198115202347023167723339501256970639048286934099891757633306,[94, 94, 93],[15953160672083736569737317334734285598071245800045233907034757508748349330591960809519306906167464389236743949244799681856987158190065622442064460443166023133480912248574343510007145071688154520250241294603020837759476212804711249864858229029872394921493280510781308853121950037616567509917818445256490730756505600, 1042131711898442440635562465523986203346653806459625162137596680782087334277835461355306757565714087171368544260252654254385699049533297346655025440167101496810919131483410427745074213277077286699301112776356517275674227721398417179345594454597692408088036510548680370854963355431505174345632709676176225861632, 49042184684886960316407406482161451848574511944150983879188726465883628205472804856318289555415562910129015668938980515225424314203649809016363781143597391813104144128312890428809546171337820613905189850979379345387192653138558058671209214934690485422760627705270209502014774581829634034221463305774432256],[(69, 61961427677054111122310120740675647246091399314441144993436442490597943323955926357), (69, 63858565267118299668129907759057989928359374743202999994658915546983592039976637787), (69, 63858565267118299668129907759057989928359374743203000648291256289664377186714228059), (69, 61961427677054111122310120740675647246091399314441145171699808147692702909429814611), (69, 61961427677054111122310120740675647246091399314441144993436442490597943323955926353)]⟩]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem tested170_189 : batch 170 sheets170_189 = true := by decide +kernel

end SunTail
end
section

namespace SunTail

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
def sheets190_209 : List Sheet := [
  ⟨7,2,66,189,4122481340925948897562561483285503652837881520503068747168104927252022754561826734235840131445742162088728018311507132671761081161044828149431656726701274039567255853228046176672828723742010287558413651268097172153719361152848178331412590175963120003198984817993670881018610032735883751991356658000,183,7137861494304140138345803754988983333800245993715836487113608150581180947495802984872708941776927808546968319589619021077113029754372607379484512686212069420814881814338723554,[95, 95, 95],[2376448695146998545481153723909183969886613333576913537782008270748142849992617068955813926878479001249419613728944392752732526742573441089267452690741213413841381366857587908070413534406653430542048550919929923283388189624948448556885102358866740559615592824550421778847175246108371814102034987362631199022383104000, 111834458611039146222353902591998191498544136320838107727733016030727156147739359565349813262233302176003407753000954966551646693486187620967234958175466637827422569111921011029351639524635803354496701173189735539014112652176193007754702530335333701634168615300471149185502630442235505164874562254693085034315776, 5262872351658571472649209287283970667752680570588672203736194677135543379329560396869123482318964605429884080857657047701927401021482073674792348041406073395267818798002842912104718632481202245419780099163269859763390196199296602199311168173448740529709530736926693044396044670853494645330016532081177264128],[(69, 61961427677054111122310120740675647246091399314441145111040746222709069439372727637), (69, 63858565267118299668129907759057989928359374743203000143211720261229225027871544661), (69, 61724285478296087554082647363377854410807902385845913256932917758512328023155250523), (69, 61961427677054111122310120740675647246091399314441145161796287833409660710236820823), (69, 61724285478296087554082647363377854410807902385845913256932917758512328023155250515)]⟩,
  ⟨7,2,67,190,391635727387965145268443340912122847019598744447791530980969968088942161683373539752404812487345505398429161739593177579664339801539892112612970181279978079512627170421224325927932002602827366438088566082789116106025246496544511096569532631909608335020086331239809535377504222557953502591615973962400,184,98388630823155828465839134955600811242363083889481039315923661254313005803192855884631617055967845805506151607055601754754527955666842180062415293172115111429219757080706996024,[95, 95, 95],[225762626038964861820709603771372477139228266689806786089290785721073570749298621550802323053455505118694863304249717297586354871804368817036203311606948692703328105605913807777887094228793785839655054433185276901652995703710572376242132905454984442534980363337088841786393061698834967628259427143742682100988588851200, 10624273568048718891123620746239828192361692950479620234134636522919079834035239158708232259912163706720323736535090721167186118947767206926977948470187752895491611910093498156580426746203183378572641234143789178277951957143421901308824731899979032293866754040625930803088658272767849316849622683525247527611793408, 499972873407564289901674882291977213436504654205923859354938494327876621036308237702566730820301637515838987681477419500848770521361111306370346332898241052602700833898525539493754111644078898929050350552892002158992924942160214088143584704724256450390676293812427036762338210552047761467202391533103974711296],[(70, 991382842832865777956961931850810355937462389031058321954915305220439870615437808981), (70, 991382842832865777956961931850810355937462389031058321796458980191911195428349908309), (70, 1021737044273892794690078524144927838853749995891248001816018549094081574884681291099), (70, 991382842832865777956961931850810355937462389031058321954915305220439870615437808983), (70, 1021737044273892794690078524144927838853749995891248009897291125549044009426164225363)]⟩,
  ⟨7,4,66,191,74802423931101342746272678114215463780743360189528182417365263904987952881524346092709319185082991531099969892262296916990931328708090072581141151707971264801802299517756259094010324160613658065436061807637164459446764434945290825005651513264927794608709663459216898274344532537026150044898879045824800,184,1359757931020721271975846196840175397103274466828300240411107590043974403801306518967722164525183067644914539849646187148300104953497887258660521262878258404974125919477561420233,[96, 96, 96],[9804503309497315196439452465786449268669593706761837925808899870554580960087159091063595884227197865964335253718603781503835351116426781993355333036667209620101831002391348391970121208379953389952835493250618420028606308017149159015140755146660615894952793008926477290614886568693091538684985874294348185600, 552121146907071557077535650708478145116422521610154880192759796065621664700589458594151647928425114950969512050085736279399285433706269396273270588635930998381663035918943570757213216767316908766916846968027417184343262597316123469998815709145334872895787168446726962566426229914537276244061525896898590107685244370944, 47301424463441242338982184530043362557522233783125568023093776435490701543863255079859467455572557053473965255653142136955492052509018659082388419574031989854842451930960519752339982931300924297223951112712674101670887100966050124224565274420456364834634451222261656777220300016666433316546856335931223734732455936],[(69, 63858565267118299668129907759057989928359374743203000130675159511825520486168515933), (69, 63739994167739287884016171070409093510717626278905384193091501390883729666368984509), (69, 61961427677054111122310120740675647246091399314441145129442712817428051079456478589), (69, 63858565267118299668129907759057989928359374743203000130675159511825520486168515901), (69, 63858565267118299668129907759057989928359374743203000130675159511825520486168515869)]⟩,
  ⟨7,2,67,192,2261087334347935347627735762735365735069805853250323883859747103927968483029244871484520139087793817522337438707401178865779090628666536330940961388823472637454794874425521095999577691946402711626664415646912146222307509671477611220928357415847721982754337329428207983268146389794560951455773133500338400,190,18841358580181008195995031039236132684290288313771993765021970160836461718099196393417912299372807709978075156783335546145871968571586653821929106884568323091582918029251342849248,[96, 96, 96],[1303428105781953245801338722619422619304878146949247765809379888030570234631060434482912120649639056678140955052485535100239398756443839806587660712216972258508756703246174762114494355147622360656513132109880213090313206036805824708693469964626375336892678609045453383670870997379724348472103762598310828221839126508339200, 85145745795191678041921239768191075325961128476845596857199402152478425590929072946715624348364866978360679573854897055188683108167115650866049614730469438504119145506733303857703345602201588733914707941487582674012176874930156694365991427119215540487626148668390364880970394780557109815138537685574293406440732229632, 4006915193870580668993973551070889251422896722158223262314263361481735064068154983209909991593522119293951423966215855056244705015464484245238738181267003228474714725701224198821787865344056091799635192096245249298210180611027764832726646828859491686359155596003254863879038046680993605328006403860570242455437312],[(70, 987588567652737400865322357814045670572926438173534612070074662839779699298813187413), (70, 991382842832865777956961931850810355937462389031058322102230169895400123328433591643), (70, 1021737044273892794690078524144927838853749995891248002093317117894006756462085117275), (70, 991382842832865777956961931850810355937462389031058322102230169895400123328433591635), (70, 987588567652737400865322357814045670572926438173534612070074662839779699298813187409)]⟩,
  ⟨7,2,67,193,198975685422618310591240747120712184686142915086028501779657745145661226506573548690637772239725855941965694606251303740129259614001039257123177144343611950719154808052911668386641166702762444411690117527381890042176670034310510149934067127949952035655440061631568148966540143244887063918010511551310106400,190,261752518760304149878770573680263207749919228256610395671433280319266302252124020113761324099928975503598342756011002756561679664940964156881601653375644777421349521581984887631307,[96, 96, 96],[114701673308811885630517807590509190498829276931533803391225430146690180647533318234496266617168236987676404044618727088786882759667734341880477020278774346286369130060287176419122740689405794588262722859604068360182623509464214816570199751748907186826582526910334111767685132482266522576631676932854605956106816253539123200, 7492825629976867667689069099600814628684579305962412523433547389418101452001758419310974942656108294095739802499230940854371040335750404481289571620358653942747620886863718557317172540821637722806255657726190431284058446418534825555597637328288576503219354784385761341482678073337591785881532572925269072333011362512896, 352608537060611098871469672494238254125214911549923647083655175810392685637997638522472079260229946497867725309026995244844446760930761586341904667847482738238545527083380873956675743225628489946034798501917223832998039803787104079379833001326539974833496698042125834316845794215334418174446348556309506446432665600],[(70, 1021737044273892794690078524144927838853749995891248002089525926523695279370206549333), (70, 991382842832865777956961931850810355937462389031058322071281668913265616455955486043), (70, 1021737044273892794690078524144927838853749995891248002092698147874364066324635555163), (70, 991382842832865777956961931850810355937462389031058322071281668913265616455955486035), (70, 1021737044273892794690078524144927838853749995891248002089525926523695279370206549329)]⟩,
  ⟨7,2,68,194,21091422654797540922671519194795491576731148999119021188643720985440090009696796161207603857410940729848363628262638196452649603319669096176948908320766978311580497608340254880563420940996763046666946432029826691383800066551396707709515149617509137816235886557307040998921074578302157183767750555333463586000,191,3645790713824436594722330653035675299856723081830513881683687027074081480527610715254868493180105267807804276613523377395643937921224789164109260422495293674444583572391644708346741,[96, 96, 96],[12158377370734059876834887604593974192875903354742583159469895595549159148638531732856604261419833120693698828729585071410803184371850313054394668923985692494740723354358130177419517846009118242576919074080822441660422241717040355664208221028839407438205465442286903679123288106907781098633529329099013884963393196385107968000, 794239516777547972775041324557686350640565406432015727483956023278318753912186392446963343921547479174148419064918479730523718292931259916541113189270174971240297576093736048485094122497035460901798975325696191692061917254611277332684980665841797692622611766392319389550913112378188232361318073261324902752829399508189184, 37376504928424776480375785284389254937272780624291906590867448635901624677627749683382040401584374328773978882756861495951647237040111621177763130268670850470373585325615705091605722551237686221537197011049388541582324327148678679354766451565989058321887450947181343244888780188811523567924162376942393472502711975936],[(71, 16347792708382284715041256386318845421659999934259968033463363325361258976795783173461), (71, 15801417082443798413845157725024730729166823010776553793101387564807909104382625289563), (71, 16347792708382284715041256386318845421659999934259968033443556284732692892397397185883), (71, 16271907204779717173208464905583551714369280917109493833404560882791549985955761722707), (71, 16347792708382284715041256386318845421659999934259968033463363325361258976795783173457)]⟩,
  ⟨7,2,68,195,1877136616276981142117765208336798750329072260921592885789291167704168010863014858347476743309573724956504362915374799484273874144435261666353210918731010333219362158448770872383809164138210810344250275949550114530455907089443678055359405291439589815153869202066602588554745627131565975058082461105951498658400,191,50910696677188149744576242790933521058075684435229427131887652133816565341280197748948393888302947609852678795210915986885251950174015822901268982650880386995188211557974272972793782,[98, 98, 98],[1082095585995331329038304996808863703165955398572089901192820708003875164228829324224237779266365147741739195756933071355554600150073487595680307948823872599368451779889182745821801390795102686974756331104044072557487746885253247472721309179682252954549397318936215932270240623114083922056602642261391935532540396398559048499200, 70687316993201769576978677885634085207010321172449399746072086071770369098184588927779737609017725646499209296777744696016161282846676134077181376570979775503877123364548591331560953658503461345864068349253607384113595777769642902021224518864546645232581055835187411470338813388516214973452309367619441575889204200670756864, 3326508938629805106753444890310643689417277475561979686587202928595244596308869721821001595741009315260884120565360673139675444022582725124457351236534152270567449110554435654694464094010901864302275719151498956884736997593831578893877302684957747414437900574369869290876521239759442014402664949040195383716194853847040],[(71, 15619291873797636313446458171260025831669097369615415713012502772298450573967316587861), (71, 15862125485325852447311390909612965694999398224496933153168979323515813609617967650139), (71, 16347792708382284715041256386318845421659999934259968033453459805046975934596589917531), (71, 15862125485325852447311390909612965694999398224496933153168979323515813609617967650131), (71, 16271907204779717173208464905583551714369280917109493833403322942752264605680862336337)]⟩,
  ⟨7,2,69,196,200853617941636982206600877292037466285210731918610438779454154944345977162342589843180011534124388570345966831945103544817097873496336368822308800766601609686047462418915196199770485764437231940541273105966675001590173882243912527586493322511448334849192828455792980239766438779841923650813154454977908546090000,193,712749753480634096424067399073069294813059582093211979846427129873431914777922768485277514436241266537937503132952823816393527302436221520617765757112325417932634961811639821619112951,[98, 98, 98],[115784227701500452207098634658548416238757227647213619427631815756414642572484737691993442381501070808366093945991838635044223084702867091229898621915452728945728738411054699006243402458311487171342732854166966852129274972713981368951679891625118061321446078176367462139979261473654646908792436991368136664878404033679636561920000, 7563542918272589344736718533762847117150104365452085772829713209679429493505751015272431924164896644175415394755218682473721475072370826826792086719238886932867922970111097255473759322344330958005691907224034625372628720079041387553839111824062793883111409452213027144927506922672466188630435778952988376482781449590954524672, 355936456433389146422618603263238874767648689885131826464830713359691171805049060234847170744287996732914600900493592025944906284435583882445026834225371978562893733563819595357758430582282618484293515071932056705394839460276680967441380905333383242262780625242381169848398185511911518215807083344846674289331357832183808],[(72, 261564683334116555440660102181101526746559998948159488535730725855837200979106706593109), (72, 261564683334116555440660102181101526746559998948159488534918637190065991518772881102171), (72, 253794007765213639156982254553807451119990371591950930450723476216881583838285872600411), (72, 261564683334116555440660102181101526746559998948159488534918637190065991518772881102163), (72, 261079016111060123172930236704395647019899397238396453654942403778316888882244140766545)]⟩,
  ⟨7,2,69,197,18076825614747328398594078956283371965668965872674939490150873944991137944610833085886201038071194971331137014875059319033536455280525654568161415143099463873433778058356512301389500515296935175724774441263101721072381212257358263278758496414841584391127080663507067947595087283285372114450130265398704502094852800,193,10003919511075687439239842079877268407403200530310257500607372769012122211475611469468106961822091119454445526015650216524401341228323481397242553653388962485934463488581214128081549685,[99, 99, 99],[10420580493135040698638877119269357461488150488249225748486863418077317831523626392279409814335096372752948455139265477153978721018486610024027677213329974885011726981128562440840642621954968247622749046169211436963180569955133369871883106379352102990807307550252078412564429476140625234854643865634090504285025051124229143422566400, 680718862644533041026304668038656240543509392890687719554674188871148654415517591374518873174840697975787385527969681422634844137030258947755299591939612422427961940732977256688614116744945078299391766907226939611657841546042863946896637513185880965156406863658175253299828162431940086676071900395480233096315891511765822865408, 32034281079005023178035674293691498729088382089661864381834764202372205462454415421136245366985919705962314081044423282335037395211709292260846016270329106878118841241663517917364203576753793149992318334245986513299380299300360190821359243339241540593815765100597902713912580527345801901959646507738002564122403795005079552],[(72, 261564683334116555440660102181101526746559998948159488535225646319808765826947863909717), (72, 249908669980762181015143330740160413306705557913846651407734578902003906200114998908251), (72, 261564683334116555440660102181101526746559998948159488535205839279180199742549477922139), (72, 249908669980762181015143330740160413306705557913846651407734578902003906200114998908243), (72, 261564683334116555440660102181101526746559998948159488535225646319808765826947863909713)]⟩,
  ⟨7,2,69,198,1952297166392711467048160527278604172292248314248893464936294386059042898017969973275709712111689056903762797606506406455621895224067126574466166329679432678989400238217287422034172904293140096102374426029353377010256277549201656032112031992272774045236118940544509456685972109300748793515733619533636477680811050000,194,140767625204263507181053139308211353416389626451229228229768326058173089941211310619919674616629600017648172502216645201009247056830730026433520743102806916415625352455634714077281801115,[99, 99, 99],[1125422693258584395452998728881090605840720252730916380836581249152350325804551650366176259948190408257318433155040671532629677689641456941652939332326101606803095646671864782013880933598984366056241773046487075212896237505764475143791496199153294269105889290269144203395186588575178421747922966088377650936272467234855439459942400000, 73517637165609568430840904148174873978699014432194273711904812398084054676875899868448038302882795381385037637020725593644561587230468437938682492541650984884120644273779071478938146457387829140999057566956733986549446538833074766712709279938418250944323257487434460184423158083587777906476461379416107114897405485832314365673472, 3459702356532542503227852823718681862741545265683481353238154533856198189945076865482714499634479328243929920752797714492183964349165797067190712929671994658000849154283546190249186880633036190675588717344561757885967639017636708598837126168294999503255258073640308342443571348470226775271013773343440477507298938755527737344],[(72, 261564683334116555440660102181101526746559998948159488535212028979376626643923973543253), (72, 253794007765213639156982254553807451119990371591950930450205398310440652193240589112667), (72, 261564683334116555440660102181101526746559998948159488535214504859455197404473771791707), (72, 261564683334116555440660102181101526746559998948159488535212028979376626643923973543251), (72, 261564683334116555440660102181101526746559998948159488535212028979376626643923973543249)]⟩,
  ⟨7,2,69,199,177659042141736743501382607982352979678594596596649305309202789131372903719635267568089583802163704178242414582192082987461591984172965983447190306318756076979065298953918394540569548193703891573653586939017162372650019478838276509792493803903017789846380331368918284360051624863032198413038964729421685967694714302800,194,1985771723241106210148124831841241194325708743740727557371956368105307468376502902737710723020671618633896882983370244492889499860796022758220260598370946533099864984325241534141671911551,[100, 100, 100],[102413465086531179986222884328179245131505542998513390656128893672863879648214200183322039655285327151415977417108701109469300392354576574758989010270517226382947279190265107051850086798902556821392544534814991814991765160557585676755968388662978796402864041820175527947298199054868149973402400112016248976155246892575829238519064166400, 6690104982070470727206522277483913532061610313329678907783337928225648975595706888028771485562334379706038424968886029021655086316782938213440444354693381742004107549565925912377032361669076496347875291335035589748746760596124016981484981164537881423215272979199091202577585807271145528109274775088922863312162559247887120392519680, 314832914444461367793734606958400049509480619177196803144672062580914035285001994758927019466737618870197622788504592018788739903000180624358953037204919680842746370516568512137914058159365849698954587186409012350703622196836850260544147972184919383483779675910675972017373695029630796110499196463428794915323937167353441157120],[(72, 253794007765213639156982254553807451119990371591950930450207642076761856944988843775317), (72, 253794007765213639156982254553807451119990371591950930450205939909207839547110857479515), (72, 261564683334116555440660102181101526746559998948159488535215046458222384758344040158555), (72, 253794007765213639156982254553807451119990371591950930450205939909207839547110857479507), (72, 253794007765213639156982254553807451119990371591950930450205939909207839547110857479505)]⟩,
  ⟨7,2,70,200,19364835593449305041650704270076474784966811029034774278703104015319646505440244164921764634435843755428423189458937045633313517679333022994136974575405782471059347884377741755434979543615248471275505698846042174603448855714152406338510099720551180365160673082494869904875846991508743657157840444810724835253986595401200,197,28083053027845645962655542024840215459780668143793671276126114133334476200709161144991477678742178649423370174077063921842590153852083862678565168456160342383791151833029688044250792326939,[100, 100, 100],[11163067694431898618498294391771537719334104186837959581518049410342162881655347819982102322426100659504341538464848420932153737811668765825446383305208542443852231450796088454483163507814387382750715235478156752303363120771803261830903952739327966468225620634875315848625204392005725684298328268464313050507530853103885472384276863385600, 729221443045681309265510928245746574994715524152935000948383834176595738339932050795136091926294447387958188321608577163360404084847909344367488228871359300495958470022346745827932971075266026231086295938004256039466633619354546049235308706401011645276754983268791618127879462771960497269328090073575799278003348081141934980348248064, 34316787674446289089517072158465605396533387490314451542769254821319629846065217428723045121874400456851540883947000530047972634194737306614563416371589213047523422449368543830168565724469805514011317615684186413900743710233770173189988974263213675735504735750094901016385147214876468715762014996615283946502931554378893190234112],[(73, 4185034933345864887050561634897624427944959983170551816563420936290929590049106260759893), (73, 4060704124243418226511716072860919217919845945471214887203324749108268281880371302864219), (73, 4185034933345864887050561634897624427944959983170551816563412270710654592387181966890331), (73, 4045162773105612393944360377606331066666706690758797771033280539269414198472132055897427), (73, 3998538719692194896242293291842566612907288926621546422523266751996623344753804630922577)]⟩,
  ⟨7,2,70,201,1781564874597336063831864792847035680216946614671199233640685569409407478500502463172802346368097625499414933430222208198264843526770135474488736008104750614591884370687400789969756566897126227787128308622608924121194961091401796087548018333502206312209866533984948406759629345302758239098157710360876640077331746321151200,197,398145992495620745779584643355216204779762049270868617521163057955012119553794128022808111292757376812526955759988449746199024444766790322062441751080442633220068322895355816972241024599969,[100, 100, 100],[1027002227887734672901843084042981470178737585189092281499660545751478985112291999438353413663201260674399421538766054725758143821183958797432469454663449930350439538273119068558016033157034643947922657920530217506627461826140529929156008262989041734634833138946931606998041400713545195723639116457130126170002925507748642459597265279385600, 67088372760202680452427005398608684899513828222070020087251312744246807927273748673152520457219089159692153325587989099029157172050532315845917185212072610127280773590175139373539412416680905916301241029025634464315037811508899147460577224166723830014948402747999869808210070466386981860939830708844287778445730099407185272669533634560, 3157144466049058596235570638578835696481071649108929541934771443561405945838000003442520151212444842030341761323124048764413482169185085711606149037966305883249211687232061599624437635198657200633479109306278886963817739144971418300520817901745616644703144173705975604747835050207155012114986597874054117396750546657946496145555456],[(73, 4177264257776961970766883787270330352318390355814343258478402545191620404485811334649173), (73, 4060704124243418226511716072860919217919845945471214887203293800607286147373498824758619), (73, 4060704124243418226511716072860919217919845945471214887203295657517345075443911173444955), (73, 4060704124243418226511716072860919217919845945471214887203293800607286147373498824758611), (73, 3998538719692194896242293291842566612907288926621546422523235803495641210246932152816977)]⟩,
  ⟨7,2,71,202,195972136205706967021505127213173924823864127613831915700475412635034822635055270949008258100490738804935642677324442901809132786204431738941475309949799231671872555848014993469633332792662759877689035773075303112642654271525232464219708956471630646655658853871715350387476601050569280007323434876685673804815751903736555200,198,5658717763835304061049644396062853245277702229336223559208609473339922777157455797518341938720471225293757273758844916338391933645888200890664117098758969144620517068651071042356585786977372,[100, 100, 100],[112970245067650814019202739244727961719661134370800150964962660032662688362352119938218875502952138674183936369264266019833395819327030526208177500450622213749439058565908363229659427380778002558502564993696751198565210145734738749943191632573150759154829731814302686794146428981725458990268428101707992943575606589360832860455896211888537600, 7379721003622294849766970593846955338946521104427702209597644401867148872000112354046777250294099807566136865814678800893207288860024727022653055254740741155030575676167567919785437045555846053651151996557188382603128398226750287423942176909966603464471964817176590767963995047211655125375186377347303598305196338521892271439803775451136, 347285891265396445585912770243671926612917881401982249612824858791754654042180000378677216633368932623337593745543645364085483035526371055716224476333347819264769652097091625754031211996209172536607669593320770768675717691390950809844006122908398869841549048559583936147992444467999789426447732313741069205927440788284396400952737792],[(74, 66960558933533838192808986158361990847119359730728829065014566620809530629068313895474517), (74, 63976619515075118339876692669481065806516622825944742760371802566491202213077512028263771), (74, 66960558933533838192808986158361990847119359730728829065014546813768902062983915509486939), (74, 66960558933533838192808986158361990847119359730728829065014566620809530629068313895474515), (74, 66960558933533838192808986158361990847119359730728829065014566620809530629068313895474513)]⟩,
  ⟨7,2,71,203,18225408667130747932999976830825175008619363868086368160144213375058238505060140198257768003345638708859014768991173189868249349096676869950401119144695953465678195457514865213799024562364679194248146274043507007749752969179493168625014211786456326661797812116597623216141415824443790784421173485340222903183431201717618891200,198,80624317710857438778700048578630760376075930862699116493932293170487159684030131329838385371297621056381954484524248777211104166079526237138085030935391628340225576028668980171446159470108938,[102, 102, 102],[10506232791291525703785854749759700439928485496484414039741527383037630017698747154254355421774548896699106082341576739844505811185691347109257776933066120716169081643483769603590142691107979630265404964860920210409177184471316532011236813833481853672434906240078666063776252633254973908029230211833014390591791244463805276703749697422596505600, 686314053336873421028328265227766846522026462711776305492580929373644845096010448926350284277351282103650728520765128483068277863216534086911444646207008055562971586697571863680259121980897795316588819381829360108254215679917725925401863957452989487492644872687753365109957580463736684131983525942502344533765644848107894505517209228410880, 32297587887681869439489887632661489175001362970384349213992711867633182825922740035216981146903310733970396218335559018859949922267915974668416243344941719439002507644699542284373855724123060340456044997427227683602790424331530606333353598283881160086619805111966444943220731608622083329740350496360058943597587017609732504456389459968],[(74, 64971265987894691624187457165774707486717535127539438195252697095896460501835156502975829), (74, 66960558933533838192808986158361990847119359730728829065014553003469098489885290005108059), (74, 66960558933533838192808986158361990847119359730728829065014555479349177060645839803356507), (74, 66960558933533838192808986158361990847119359730728829065014553003469098489885290005108051), (74, 64971265987894691624187457165774707486717535127539438195252697095896460501835156502975825)]⟩,
  ⟨7,2,72,204,2023020362051513020562997428221594425956749389357586865776007684631464474061675562006612248371365896683350639358020224075375677749375305468712924862828455037282270428848556777517721085690830215730942099165202698629994757927929855078919756191093897920259976791727611616842228144895875846430671860892932036696249018575195135965600,200,1151545589064376216515040126449410199965122987094396795578211951842506149067715825196479130636505111555889468004782025841269248242709500327467055114723786957193895969778489583981614186209850336,[102, 102, 102],[1166191839833359353120229877223326748832061890109769958411309539517176931964560934122233451816974927533600775139915018122740145041406619173803410144927938570351257020744758068163047111584059339296039705826106241139423838956518236934253231248954991793335607299343074396753848164453829961548137662934525799574395537948438830358134520566516600012800, 76180859920392949734144437440282119963944937361007169909676483160474577805657159830824881554785992313505230865804929261620578842803635905841536571571310707356270300933144201680344332552753383108140715814145767702239573493716977628607754749020459086851204406745605257101020901507285635250920269067200964161325011297764520345428372267722604544, 3585032255532687507783377527225425298425151289712662762753191017307283293677424143909084907306267491470713980235247051093454441371108105330500504551655350774658950523214172514451702026511121715042598992651461794860142660541888950366723047808696550391356320641966957514742368198482126112411952595434333857010923038808289703677934885142528],[(75, 1071368942936541411084943778533791853553909755691661265040233363038561918556358998121616725), (75, 1039540255806315065986999314652395319787480562040631011124043628903318453615388065315525979), (75, 1039540255806315065986999314652395319787480562040631011124043668517399710747556862087501147), (75, 1023625912241201893438027082711697052904265965215115884165948345887843521257130232806741331), (75, 1071368942936541411084943778533791853553909755691661265040233363038561918556358998121616721)]⟩,
  ⟨7,2,72,205,190163914032842223932921758252829876039934442599613165382944722355357660561797502828621551346908394288234960099653901063085313708437091628441159140881531622985060693682203787501016779942702464562184140637043560303936808039891415699707089850342181877317300812941260494796279503290206235357369726860826394641775596469157827373718000,200,16487623690428901511794239113788242405580484663779809298123493500272701862174777240569774488325724049731712385054600559094715070238628050353915314155220795875037843198334384681267454179128657199,[102, 102, 102],[109622032944335779193301608458992714390213817670318376090663096714614631604668727807489944470795643188158472863152011703537573633889808511812292556581458171587106292074112931928838170460758094550513242417758194679939059998514297919648051687722907403039325787984333852066028167716551736980420193659708631826365966180531327968492015720171395088384000, 7161000832516937275009577119386519276610824111934673971509589417084610313731773024097538866149883277469491701385663350592334411223384102102944340718141791431200682776166559878289947247929743180159211560977658684883857017710396906210269769647829751573622358473519672598086526679593403338107693501503026601845152675071617039788471940454151094272, 336993032020072625731637487559189978051964221232990299698799955626884629605677869527453981286789144198247114142113222802784717488876741888259332636138006250968281094611526745238283234489416000233377956440686630158724924008828214337626873303991574072745608572051354729623784179522224000249777338103739186993000027062575802514473426775703552],[(75, 1071368942936541411084943778533791853553909755691661265040232867862546204404249038471927125), (75, 1023625912241201893438027082711697052904265965215115884165948354553423796254792157100610907), (75, 1039540255806315065986999314652395319787480562040631011124043173341383996595446902437811547), (75, 1023625912241201893438027082711697052904265965215115884165948354553423796254792157100610899), (75, 1071368942936541411084943778533791853553909755691661265040232867862546204404249038471927121)]⟩,
  ⟨7,2,73,206,21298358371678329080487236924316946116472657571156674522889808903800057982921320316805613750853740160282315531161236919065555135344880796146061414549526199156903767958450637455851355822054194248554206289538213086833118631399339698805334703010775104024088295568722916994302692936418628120153223546439637066850819497803433137435791200,201,236641918098171322289428276908603495756826513616928851582639336318378736485523087238435424045503981853188107525193404373311027016922291348601273072734171637298903103954178358406808770235586418593,[102, 102, 102],[12277667689765607269649780147407184011703947579075658122154266832036838739722897514438873780729112037073748960673025310796208246995616202919373078980258525874521700164532359776975170870078803394332423614356184278215283388855825904133750716817672169163577648624495987071606161265698769771512975973196474289068342339797994242269881567802533541943705600, 802032093241896974801072637371290158980412300536683484809074014713476355137958578698924353008786927076583070555194295266341454057016252918002970890128070307059072925917636284930636578440234867217074745192523241022150441518651827395366582407969073383126536668223304312172963592434039911388208670725263211159270347904913330258938294029927875346432, 37743219586248134081943398606629277541819992778094913566265595030211078515835921387074845904120384150203676783916680953911888358754064900586971622664229156508518846191599706580828744802996506643250245659586876098116700071937572172565569509591621217387847201053346838410564082901595783064617790873530600957155646804656693047416773386891689984],[(76, 17141903086984662577359100456540669656862556091066580240643726361169714356054010176818746709), (76, 17141903086984662577359100456540669656862556091066580240643726361169714356054010176818746715), (76, 16632644092901041055791989034438325116599688992650096177984691248831119031113176000272897371), (76, 17141903086984662577359100456540669656862556091066580240643726361169714356054010176818746707), (76, 17141903086984662577359100456540669656862556091066580240643726361169714356054010176818746705)]⟩,
  ⟨7,3,73,207,3577966275996301714570782569317048198071652859033926517787421360439185247675368157420271353592900143488066410712683855171984966356480500399001107021859441671824794532494186019442877842128252313139331493099701990642114999116398760126485390372348459249265056056339323705650445470839706100005521324544996527416699983560700695945105252000,201,3404684311657190364721893835019654858357135950044855218468034144490093688073819418509295320525106781941949523397271669721578228303943772176860842071438484650598966753967280732089143400966808822821,[104, 104, 104],[2062557131177106643009531218472445000752410499124663058369724587942389209852411779631148102544812934589677759718224187804784644216121967708790443037703881792874142306244717390328643243657583420494506173486341212126010085022292457523396013047511071152692277918397385655660684555584794523384155940657796855583842349178451899292969189174760796088958976000, 134735444479240318457397422196760233126847735143561167111072796797950719865981093768774127757986760990167214938283023987456699299468387381193768244320291202941831326102658535316277762484000955076005420198739316975608502960654581043061627954136415199219521427626852644704190208880521192784530901128662864058729461934025679001644163689555088780558336, 6340581018990400733064345482371997398873759871601065761449469724182022328126095604586141345900730880443828145257722414314399699735449788994374896790086034294217392532725569552336162980371532542859683675474915738839066102611075970157772954636367346325807960941888715826773564279990832472201061715161289997446056270630911448238739533249197899776],[(76, 17141903086984662577359100456540669656862556091066580240643725846186658013335815818783331669), (76, 16378014595859230295008433323387152846468255443441854146655173206151385929488310876644414811), (76, 16632644092901041055791989034438325116599688992650096177984690733848062688394981642237482331), (76, 17141903086984662577359100456540669656862556091066580240643725854852238288333477743077201235), (76, 17141903086984662577359100456540669656862556091066580240643725846186658013335815818783331665)]⟩,
  ⟨7,2,74,208,228637877119966862679030488382542416560333979026366901003222098582293622446660373600908263615414900620630657227015878326168734377927181666002184120547517947369309174685654841995095469768326304896250494587527744324664298209705050164003009805538618222917471416888004511782606240296121795544063607317757324772680848626506045045567461469600,205,49103055449791268598002646127744652634335098501649055157621485868023412693541023279887009271246845118189111587199995449675764002905491017110885397666310485264886872311640355032622425185067017288732,[104, 104, 104],[131800762649633794039690389882416120365641877261377189941326054441915463870925304817501310036127017717986695092824926711397295531497874405920407562881314569148748753893188167762456610536683393831977961444069976503732502973280672707599760134740930903518638466815745294094054488125810556104136584287029727818184082875309472060568166546307839237611637964800, 8609814520951764024489514762180799856654726046261297209425409547949168672405985342332952929549327662167119262410010759684175509302065194204439944793072638791546279372701438951833436363300936349928663163799138795138063454441454430148532168036799290806145625665705000855362125405064642224698957701560583727556739713049834210460287071253130966600777728, 405173462258373719369662384042165294411437622472848897133861162649315927867498616090248470780732323852436470275345570040244121531224685252236028969494752339635207996945906951713832965326613380420837148938532722586110084116079494305732888842515390372859175690278215732709738274190442322700977317400273120446723469651328452188044010028660477132800],[(77, 274270449391754601237745607304650714509800897457065283850299613855899178270430403474709124437), (77, 266122305486416656892671824551013201865595023882401538847755051424656352957262355901623932251), (77, 266122305486416656892671824551013201865595023882401538847755052058481653071377056649975534939), (77, 266122305486416656892671824551013201865595023882401538847755051424656352957262355901623932243), (77, 274270449391754601237745607304650714509800897457065283850299613855899178270430403474709124433)]⟩]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem tested190_209 : batch 190 sheets190_209 = true := by decide +kernel

end SunTail
end
section

namespace SunTail

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
def sheets210_229 : List Sheet := [
  ⟨7,2,74,209,21949236203516818817186926884724071989792061986531222496309321463900187754879395865687193307079830459580543093793524319312198500281009257224829024311622338145309091637479980178782597307414284805113703068406088927646146578831647659905100174715455977399294046571083273792305302987279047909084589650842230582888101890054061170565886654849200,205,709874637799944705622092023768125001321556321345231958164952300929914594068027259543738706195994484327250955109365745163757413240196886395798900072782445226806864529947906909666244172097881190044891,[105, 105, 105],[12652873214364844227810277428711947555101620217092210234367301226423884531608829262480125763468193700926722728911192964294140371023795837642419181413550918147512413016543756181561917604362293063013069272911081486221849349600092316136299793107246382756065110528432653813166733646154988984811958527629482754076325288553366412218007035539598541225396378009600, 826542194011369346350993417169356786238853700441084532104839316603120192550974592863963481236735455568043449191361032929680848892998251763265385963963817963412577116613563722812735501519596886832747760867448915367048336812955952766249447557991558952461106500335287872719636119606158071152190233184142012390504781003211769654042084342643052553678356480, 38896652376803877059487588868047868263498011757393494124850671614334329075279867144663853194950303089833901146433174723863435666997569460428400681607920015972582065469797866455184567383049967144606642016943717575638636630773891055697230904812376596020701774629067133781636264022840702275899906030868295194308850525099731744638374781708415388352512],[(77, 274270449391754601237745607304650714509800897457065283850299613994548462670392994263411037525), (77, 262048233533747684720134933174194445543492087095069666346482770823053199786226948465046951259), (77, 266122305486416656892671824551013201865595023882401538847755052197130937471339647438677448027), (77, 274270449391754601237745607304650714509800897457065283850299613994548462670392994263411037523), (77, 274270449391754601237745607304650714509800897457065283850299613994548462670392994263411037521)]⟩,
  ⟨7,2,75,210,2502212927200917345159309664858544206836295066464559364579262646884621404056251128688340037007100672392181912692461772401590629032035052100247728242727615102346366467760938319464194245241499411215808353590946847407715321387948684531150810727893203579526797748372112515007856059088913492400750127256009758113482796204927385471536713579984000,206,10287060818923768946041674659888134367415024467336901482545289124992395839587331786167338489234806377025278483233736482601533850163096457157508231676203951922494214800098910475022022426925655352221324,[105, 105, 105],[1442427546437592241970371626873162021281584704748511966717872339812322836603406535922734337035374081905646391095875997929532002296712723633082124055613290900549666986748465757638209106730671281197725271499966011434783242432271323348810354803064407156228284355772601118511652690962287539542974937716592179109898743808184436586808158592420383142463712264192000, 94225810117296105484013249557306673631229321850283636659951682092755701950811103586491836860987841934756953207815157753983616773801800579629357080232378130710969740841409555508695281400208468742094124162211495240118579743684517013679619733415059063523359007314550444762392227104577124648422083440025096295442883148128743848839717183758615315817999368192, 4434218370955641984781585130957456982038773340342858330232976564034113514581904854491679264224334552241064730693381918520431666037722912776620709009180276931484667587844042763365848995525041235504224726100203543585019070560267533832459739827623875326397973021480324181630433705161819915030427885571330244447821999751937384943774132113873963803738112],[(78, 4257956887782666510282749192816211229849520382118424621564080827865104048229115300412799948117), (78, 4388327190268073619803929716874411432156814359313044541604793816623784451413968849608537380187), (78, 4257956887782666510282749192816211229849520382118424621564080827865104048229115300412799948123), (78, 4388327190268073619803929716874411432156814359313044541604793816623784451413968849608537380179), (78, 4388327190268073619803929716874411432156814359313044541604793816623784451413968849608537380177)]⟩,
  ⟨7,2,75,211,242714653938488982480453037491278788063120621447062258364188476747808276193456359482768983589688765222041645531168791922954291016107400015157311105796127546172229962217889089460322166275156505378672088321650736407784077365231411205420397724383170862107827655115551985301171009017954494364152459945821142650853198675102834421529334755478332000,206,149428189715534983317276105194890330634413344722845046377120841479359783942990749949172859751627470292902277401473800106353447670377057088053226788497544974861569602407576638612626605062232525907338043,[106, 106, 105],[139915472004446447471126047806696716064313716360605660771633616961795315150530433984505230692431285944847699936299971799164604222781134170176766453555471448376156442489514996237152713654440747303205311403196647237784320250205913062518233663447952995194770986635031843559827812764494867363646296208265416710551450477122627325922966082069668430252526603862016000, 9139903581377722231949285207058747342229244219477512756015313162997303089228677047889708175515820667671424461158070302136410827058774654771741057312778213531058938509394637921973368106925748768843189362772673941925524898433905557970122788012173410015205640547878381753558734061777012801220672333015339276371581928451589822835014311419347822372174472151040, 430119181982697272523813757702873327257761014013257258032598726711309010914444770885692888629760451567383278877258046096481871605659122470987404872199523453557412034494352293066413554399626760323354652666751716114840440026631225757075289910548074091173317296144340002614565573244658174055194771362199902886703432446179937732533368066751072085034926080],[(78, 4257956887782666510282749192816211229849520382118424621564080827706647723200586625225712047445), (78, 4388327190268073619803929716874411432156814359313044541604793816465328126385440174421449479515), (78, 4257956887782666510282749192816211229849520382118424621564080827706647723200586625225712047451), (78, 4388327190268073619803929716874411432156814359313044541604793816465328126385440174421449479507), (78, 4388327190268073619803929716874411432156814359313044541604793816465328126385440174421449479505)]⟩,
  ⟨7,2,75,212,27912185202926232985252099311497060627258871466412159711881674825997951762247481340518433112814208000534789236084411071139743466852351001043332863057263487847571807835832761564084744292590189955185101961402474418618219331776306699512756923493582744060359652181429699125402862852798228890317207647827347066321606417623395601502523932158889619600,208,2175707283370703332811506776993194394700578894391490384772418814661649684409169824173210512027614882954298922766045854711839456115662701811427649440911041934793826078121173782121297949586104235284042472,[106, 106, 105],[16090279280511341459179495497770122347396077381469650988737865950606461242310999908218101529629597883657485492674496756903929485619830429166945168561162825720615336936799496541483095785081177570234658166651572700781801676824619505780358104234245782037830480306371012992319684758497218382362052209329120226940796378001077830234112639642064345898735597786025164800, 1051088911858438056674167798811755944356363085239913966941761013744689855261297860507316440184319376782213813033178084745687245111759085272399443994797744066618892942135554574769280240987260263795525154273629342494989722947480403037611091064543563713423556022678761251637663785324023620174942332170282608467409386995275592834827911814717886169359862839902208, 49463705928010186340238582135830432634642516611524584673748853571800536255161148651854682192422451930249077070884675301095415234650799082923497460895812367544901478239013001349161646563822560497114084164653117102593905935024042835315844038482593340772978254877892923271277419696467414607027032483766011212742268690629777965563180271472569853340393930752],[(78, 4388327190268073619803929716874411432156814359313044541604793815960248590357005022262606796117), (78, 4192771736539962955522158930787111128695873393521114661543724332842035026208290782867386635611), (78, 4388327190268073619803929716874411432156814359313044541604793815940441549728438937864220808539), (78, 4388327190268073619803929716874411432156814359313044541604793815960248590357005022262606796115), (78, 4388327190268073619803929716874411432156814359313044541604793815960248590357005022262606796113)]⟩,
  ⟨7,2,76,213,2735394149886770832554705732526711941471369403708391651764404132947799272700253171370806445055792384052409345136272284971694859751530398093785953928604016719247428668629666768266526016892907022489507704771798079170796790231359513264516026353945665944947917852013997581135870766027520618269585576901050275037366818296185255518537587352983578329600,208,31753402415494397407081188096904261537430519318070853668604896285244971794863984561126342959940512301217728821666022243620121861201073599724209880860845665448289513448811059074643643949865682637507731125,[106, 106, 105],[1576847369490111462999590558781471990044815583384025796896310863159433201746477991005373949903700592598433578282100682176585089590743382053483384256365511054622279328148988056411140995230766923338775294826005580295686271349659068830020313964749056105979583849305126973143320046850849498048492450376007451195656209490063481470419074869372526421279084402688445644800, 103006713362126929554068444283552082546923582353511568760292579346979605815607190329717011138063298924656953677251452305077350020952390356376542262079507130467480130136070083772823780407282823802849145871232775917200341735126211365805275209675145092563435534504718188496578307498651016974464172820841604577654865332962953284541557784022453744599089513322512384, 4847443180944998261343381049311382398194966627929409298027387650036452553005792567881758854857400289164409552946698179507350692995778310111509445407676679222176319201497907442120301952840878873718177003498062368748751358142760197358328598035508505652476766001624408273838139244255260873069463231049925626133774374836489610890579998024557607434712359370752],[(79, 70213235044289177916862875469990582914509029749008712665676701055522433770740609031388800849237), (79, 68127310204522664164523987085059379677592326113894793945025293234749722019668837543508650333531), (79, 68127310204522664164523987085059379677592326113894793945025293235383547319782952244257001936219), (79, 68127310204522664164523987085059379677592326113894793945025293234749722019668837543508650333523), (79, 70213235044289177916862875469990582914509029749008712665676701055522433770740609031388800849233)]⟩,
  ⟨7,2,76,214,317305721386865416576345864973098585210678850830173431604670879421944715633229367879013547626471916550079484035807585056716603731177526178729093480414362740597085511125536435183551537844489237134879569816557364016524245352034034126739135882940595445449873261696606060143756853631190014934399717150840479568478867048966647611182828010225888395030400,209,464512231164594461875496953688712845218967520514270297995039023974929829454904640567927801799720841360501957602807198801092816851881071644278027528844194271409584753956736166973375249038753174548975126420,[106, 106, 105],[182914294860852929707952504818650750845198607672546992439972060126494251402591446956623378188829268741418295080723679132483870392526232318117558972359253767950762470800937988249282448571069852535217928155813445645782662443845520203575660108356342297519604085597632599500148312480146212616656431539528453648207403637415927199147183658113440794634136171579645834035200, 11948778750006723828271939536892041575443135553007341976193939204249634274610434078247173292015342675260206626561168467388972602430477281334027447535259127000611598411370245244331955982484541130584779932050368145554843968843203002546064207964120033545394238747705974543065044386678134112218055129899560604656811619747320207414796230655037221530163573395237634048, 562303408989619798315832201720120358190616128839811478571176967404228496148671937874284027163458433543071508141816988822852680387510283972669141095415894200888087757068111326010812198877374322017947544297113283743057265224600959192179852325638481180694044562874109965931991716903209650593563915250547565596540733269049455164769207596108990386293928779317248],[(79, 70213235044289177916862875469990582914509029749008712665676701055661083055140571622177502762325), (79, 68127310204522664164523987085059379677592326113894793945025293235046827629097328809484440147291), (79, 68127310204522664164523987085059379677592326113894793945025293235522196604182914835045703849307), (79, 68127310204522664164523987085059379677592326113894793945025293235046827629097328809484440147283), (79, 67084347784639407288354542892593778059133974296337834584699589324977384403618500415918540690769)]⟩,
  ⟨7,3,76,215,55933931504330459480849298381382348329974161611789556533403298227187424024443547994817786546344875090832453255983092446309444526044203977614191374540690414081691393325718282492549667595354059067834959196397296356412328316759521202508845840831308843559129121680921170387810101197900132014693086367269728356831969179951415739791859221517564825689443200,209,6811086313784650102737768766541562916555030220021949027435453754007245286068436508267594766315318055867832095358056185205385338346627778840334908957850380747537346820218504630769272871135628809688320908437,[108, 108, 108],[32243716234274496523432951263926014635054635735213474891117067580663146556871018685872411927164468264538779960933561761412408795271389795611707138710811915863373893397302461568272977158626586751519460787565013076092855497782407619630536340532876956981674478867240614277278667141849264509189087948035899310457311305958081159314409724619896319623509518210089260521881600, 2106303565035372971572944648222914165940779172940873185032666647983639262413021693332489249367297805394414755551505844019049189014475235208039295195438517648278301393847902533823243566103564543938507518033799733220944036384578697667298332954421614362346616771876550755626309242226340425993198935736134836914680452695815390399551202925222842634895495757966623113216, 99121567129671146960801547702928237384093854169276422021612853263040855278569659493192339156190337058613286566469448698995712363679263011150241894965035631010240210160515326513938717539709480319181330467432468845251652323777686163442228970499424197157918312817430399282169124374760134307458408153344980725124611297844929123684155678678891590322799995791605760],[(79, 68127310204522664164523987085059379677592326113894793945025293235023306768350906584261357049173), (79, 70213235044289177916862875469990582914509029749008712665676701055162193219308563371393155962203), (79, 70213235044289177916862875469990582914509029749008712665676701055164669099387134131942954210651), (79, 70213235044289177916862875469990582914509029749008712665676701055162193219308563371393155962195), (79, 70213235044289177916862875469990582914509029749008712665676701055162193219308563371393155962193)]⟩,
  ⟨7,2,77,216,3675352170824062120203814153983400912495293129165898858276902796344385641179695768142613922157424209399570663586759257711948421018229285727972899068940552430688427809741538535587235907224592799673882407766198645265530494616667450505170085533403054903999042870632553074102152282201849184302722596549072585763660716051925747817096102311218374308324402800,212,100102116376958323497616938118957121075179572972703249900892509318433977233379066661786477713193671772923281368213709253568673252875700766443138433640108371142318672007136154167933849886241041335327518469297,[108, 108, 108],[2118696277373259484807213863314431647039935472671111813432196372445182913996216730098568589561209419831848111920022375391560670756631348940613766292231726902459973856067681237129574773634382245442721954197208173897407230052998019099087588162835915534860071489311974997245700449505791710346579463205157925833240717785740665747858477114265567484468905760360283333092966400, 138402704261327882102873875655820517568357839110484042110254397802823513802812657928337008241413714207538973355458014357766469653952218349682769123230146385757958078419910978242352123282579417922598473641395341966880967720110660894101696356386506286490904971800210017980278572889418201378776045727463576764952164054934000453865149208546110416931376813991185755406336, 6513160386326766123892284392524154108921906620351536356289942813443178670890067056397831886634339035729397278806666181535102596928531619254990382133872308115312596338767652166494215131629125019299024157583181972775190601284284526092212895070824825126514961237109701218383251193636531404150460746620591197285239982443705108959898220141748373714749260483176431616],[(80, 1123411760708626846669806007519849326632144475984139402650827216883129881605908298221046917076309), (80, 1090036963272362626632383793360950074841477217822316703120404691760432329415500203601376870765915), (80, 1090036963272362626632383793360950074841477217822316703120404691760907698390585789626938134467931), (80, 1073349564554230516613672686281500448946143588741405353355193429199321237807838949304322479461715), (80, 1123411760708626846669806007519849326632144475984139402650827216883129881605908298221046917076305)]⟩,
  ⟨7,2,78,217,367535217082406212020381415398340091249529312916589885827690279634438564117969576814261392215742420939957066358675925771194842101822928572796891942362425915712647601277585525579608232834421762894785418150749023822792137858354145299874327440573854759568635675597620775244790554825354117970553878694583242424211265368048592924729017122557123828553508012800,212,1474596254431261394992053785979274669388283995161602602417180198512051125857819086550135617864470283708535866075218483146106082892565928676940806736557573552031795303089940117720335550982693946403650931766523,[108, 108, 108],[211869627737325948480721386331443164703993547267111181343219637244518291399621673009856858956120941983184811192002237539156067075663134894061147218289879568626703683630598653714414454154799812603630076786460000222991449150421184449841485008034114019912746649922749333599501527443159267486166380078585173419898463163640606436798076425403555595303080292604333021479724646400, 13840270426132788210287387565582051756835783911048404211025439780282351380281265792833700824141371420753897335545801435776646965395221834968261926176159154481043080416417257006990662138905933591384361112767013771899468856588049832759010530828844280837247138783315434446865178626040897524605530374478068840222786687111522349903847377575649364086115956595333215194972160, 651316038632676612389228439252415410892190662035153635628994281344317867089006705639783188663433903572939727880666618153510259692853161925498332972990637725758155664146658870807148436867623241334435832636084922229465303349602574754420557976293513830183350295924904090263165062379275826228395242025914193622629340042989893970448871164094051402424966270540578816000],[(81, 17974588171338029546716896120317589226114311615746230442413235470119936900892706936324777051788629), (81, 17974588171338029546716896120317589226114311615746230442413235470125007503293619853930763864610139), (81, 17974588171338029546716896120317589226114311615746230442413235470117401599692250477521783645377883), (81, 17974588171338029546716896120317589226114311615746230442413235470125007503293619853930763864610131), (81, 17974588171338029546716896120317589226114311615746230442413235470119936900892706936324777051788625)]⟩,
  ⟨7,2,78,218,43369155615723933018405007017004130767444458924157606527667452996863750565920410064082844281457605670914933830323759241000991368015105571590026151617677105010349310108046273767026364707735010229165407622943175929219305868535531355445587195673273773433403140906117111227540081068224097074074921627496709623251297130982216766911027718765932512214252188438400,213,21772152781960487044142075880372286601090359602589345175658825598219178738182184851518655199028377261900982289191566563699760846156247300769697108725648979755036188471541072885568953994245855480707622830608427,[108, 108, 108],[25000616073004461920725123587110293435071238577519119398499917194853158385155357415163109356822271154015807720656264029620415914928249917499211280281271601382501360747548019997914948255041223181013440594157402959321267100135368447449662865702054406854620433239987148062184932667873599361365550525594224200486767771511525652087556833240880984064919300093496772004412601139200, 1633151910283669008813911732738682107306622501503711696901001894073317462873189363554376697248681827648959885594404569421644341916636176526254640015238342939241802481516312825669572402701899843287482564518193057271349152750510735909490525711844266919338683401052190856023891291456448136382171027658001868311543340922611780097435154573423458281503984798475115733329117184, 76855292558655840261928955831785018485278498120148129004221325198629508316502791265494416262285200621606887889918660942114210643756673107208790713056576937050490241345351361462494642404452761370159699408377203314463223139644829616864733417970336848018498303554976816426767968086911727524726044492769397606156479429008963895840183841344746433196890901614327630921728],[(81, 17440591412357802026118140693775201197463635485157067249926475068165966532697832085570907409061205), (81, 17974588171338029546716896120317589226114311615746230442413235470121521464142992223076647930795355), (81, 17974588171338029546716896120317589226114311615746230442413235470122155289443106337777396282398043), (81, 17974588171338029546716896120317589226114311615746230442413235470121521464142992223076647930795347), (81, 17440591412357802026118140693775201197463635485157067249926475068165966532697832085570907409061201)]⟩,
  ⟨7,3,78,219,7822930231708712381448424752137529318694020608141432004987970103277798062481815242385786646933451489385219079715460690345311263897557790663628175733643081974297171191477269317311844805645665518916468030683589418965215322362360129156214476597949366273633758047479675459294244160227949971610199528536656708280020285310392153664414360584061325675959052198058800,213,322198438001591684921176245103039090095271607832434063092056107991991202940915493194898503304657336166465796452786425690484017341090717293052740208672392677825583613170492825420006202409454224661895323534564371,[110, 110, 110],[4509612246587999361647175492600481288875507379253110553618387492957320422778679922028647162019076765562895763165580564394312401051918883106899136756535938550679934856222896693015261604143932925218747309982785741026436812433247520330440232953649386705466524298771702721295058114843674113472789726565754302945493034530205449995922207854575737778985868193803682151326667925094400, 294588014697221055489683665786995289379254737934774209483700728560988256148905810090581986256978401481748067255822406579108739175861230132014158213018900886497428492979115551992739943569063176939074960477573179147544245073440869620885553687151290596246882344022922533106116859908001862627401636153548706114728905719170473994063456699976204764700348061417968577479817822208, 13863161112731994121784480053224059133976232037853438377186535742198160733982400226383524767736881060991358337097578157767344441373818460120103258541010032447395892317496978874654227757053660848815510829685745170404487831519544728673136735443384640547719842822389141169339654673148414454199430399184398185138091630431040155581653232750401406358694384140285563545583616],[(81, 17974588171338029546716896120317589226114311615746230442413235470121808666232106431300424527877461), (81, 17440591412357802026118140693775201197463635485157067249926475068166273541827574859879082392130907), (81, 17974588171338029546716896120317589226114311615746230442413235470121788859191477865216026141889883), (81, 17440591412357802026118140693775201197463635485157067249926475068166273541827574859879082392130899), (81, 17974588171338029546716896120317589226114311615746230442413235470121808666232106431300424527877457)]⟩,
  ⟨7,2,79,220,521253881345385950948209779337372647693914951809450272856035117569305418051797408560211705418838962558726589706661262317590915252173553864940512338562590059805188242408974948670912861755386997670080746550767659342708324217646842540611017299711919676699350827362318555613654828909245514380368949729177208810098071784964613817001561834615887576601583560221946400,215,4778975136903980019907293233379332128827894106883679699538093139444006180408139028000081080962039604417663410699684490350471462958854424373682734881388409017918080689597309639108978242146418494500184486795254586,[110, 110, 110],[300482404581440627825195260393478616796121216463202296050570504764940110631182240772845411359646877000115992994567637372007778881522635758423013473009200431216721769980854807468316530244331773385798320680280704442055358570524857622139493687935919120500636719333053686406561820052872137588020808219977395585653763722174970137406659801284781776862038212224700178813693830837043200, 19628852809699417816934405115786220247718295845573110885053141764867202586272862960560053524231906886512848864959148519878743345496050205669054067297866531089006007889944918897604978393562389659515705352705132180273014369457209706049012534977065828804211907300208625861078495189040653870998602593379848420170481423170259739055320664825700067732459610680856801947043602890752, 923723761262484544108124120142224137174562268906060362501736107562328060456047048219977389056405826271093185548932385863270697727311454075542434354266955820035389106196554252417915471444885794129597375619662027241467614576074471924263050065509905024739733139771790936393384150789924275213231367660712782776720679499958104775847219717252482045979924924535455257737560064],[(82, 287593410741408472747470337925081427617828985851939687078611767521951632417239187888284972940367189), (82, 279049462597724832417890251100403219159418167762513075998823601090667824116517538605799111405442395), (82, 287593410741408472747470337925081427617828985851939687078611767521949414028688788486832353709757787), (82, 279049462597724832417890251100403219159418167762513075998823601090667824116517538605799111405442387), (82, 287593410741408472747470337925081427617828985851939687078611767521951632417239187888284972940367185)]⟩,
  ⟨7,3,79,221,95087716966419398996505602862231668868725820491959106020628776605341635449466464271199236693476102853477337913941424691147258412674814945516400296760216253033861621640456726961827012828251031167411563021138599805822213076131328148726393198881432554610840382925645693650975190533352381282629236951429665949925350904581692634779050826217753086745307912496756163200,215,71044572926940433687385645432182365983447377391314749437737882536662595186104090390949796991973882968687629726572387294567171533633667788712236613164864763804834589027985322921986219350774167161896386044613006300,[111, 111, 111],[54814336857277132240821418112558850066281792194821558779231499976896229738874854452258206254341878085416998001277631760212867234786074024164358903926533564153742067004622033795357137116708431356510180329073677523697018612689597274812561598634021151332328078650057348246157844887957941708269534332088609595184037955520226092769725353316276971155793920812458149842671270123641241600, 3580717318644721929477104957640927742404841339597180516274382355658812253489950121651024042953572470010647757494521351969066724682593252254632086328015936828218998118957293071383777133608682363472529776791110484818399198644491009708036320314212066169264059696767572166953518041831040991643010565062424687107827044036544211126698459212466323353222058818963571685181281022246912, 168506723325257388550290355046938438773481100420108543474702341946418643721556074751691743551841789296349960587421062507662071684898763382759854789856606767541141668774490607932525030170246279405004766033925678236323298618074185033578653831075830066742780354394065429956823768892315702887241258232465620084416582071113672716635927058380415881317009596321954709445153914880],[(82, 279049462597724832417890251100403219159418167762513075998823601090659881493225483605955358624683349), (82, 279049462597724832417890251100403219159418167762513075998823601090659881493225483605955358624683355), (82, 287593410741408472747470337925081427617828985851939687078611767521949235765323131392072768236131675), (82, 279049462597724832417890251100403219159418167762513075998823601090659881493225483605955358624683347), (82, 279049462597724832417890251100403219159418167762513075998823601090659881493225483605955358624683345)]⟩,
  ⟨7,3,80,222,10554736583272553288612121917707715244428566074607460768289794203192921534890777534103115272975847416735984508447498140717345683806904458952320432622062966177802326826024671254115400064408208115933734868440586827951835947037274435382454011142095192911855189735230214233189418527399806620759808103981775181805908114001994705214974380287802364956919662647142724995600,216,1058540295882231113388987634765151890644992959935573670368035929515360743582800623367841338064880354482933023260346664847906863251057562353732679872950063470509344301538282023620551416453812440272664913187598621981,[111, 111, 111],[6084391391157761678731177410494032357357278933625193024494696497435481501015108844200660894231948467481286778141817125383628263061254216682243838152345640634061825982774765341768521541886633127541827146796403960811873945913741352104777922065363383821878499451221468410350823648369203863533250686393462500719587423535874376226229325335299844028007793763035739678472131543189736652800, 397459622369564134171958650298142979406937388695287037306456441478128160137384463503263668767846544171181901081891870068566406439767851000264161570422756472613489893179783733016848587155030188235182918095948835317795295718225614514102110115190772515506623865067184150347579966839288999590627943611493350016304165318971164227422513772703508186985262392902871642395349049854132224, 18704246289103570129082229410210166703856402146632048325691959956052469453092724297437783534254438611894845625203737938350489957023762735486343881109980680791422462113807900018204896405833032383289313171289422218562864215411305313209226959213107597542865257630328152884397425226675623636598537561071137475649264004619884714957035335684904172152325086608416117454963013058560],[(83, 4601494571862535563959525406801302841885263773631034993257788280351182701642769189355558304965563733), (83, 4464791401563597318686244017606451506550690684200209215981177617450565709795209107071694718214444379), (83, 4601494571862535563959525406801302841885263773631034993257788280351180483254218789954105685734954331), (83, 4464791401563597318686244017606451506550690684200209215981177617450565709795209107071694718214444371), (83, 4396439816414128196049603323009025838883404139484796327342872286000254678570228609470959931432473937)]⟩,
  ⟨7,2,79,223,2353706258069779383360503187648820499507570234637463751328624107312021502280643390104994705873613973932124545383792085379968087488939694346367456464466921193301596159317116501174356267861409848320034896654677790684100924952549299355827582818886706156164962043007619742957955373520413272471705290395791849456634364407124879838853944510214881757666661140722661886837600,216,15807377563512438301162516302931589457782032968894524508711198519055222921426406399440075648482576980631663797660683994575379160500039754227123405779787346615572223168935485530627899411786455716105765370116912011282,[112, 112, 112],[308504986657722123335827873811506200511456245794401648814145418993601282346928490427841866088266330791231428412544396214923177163350303617367075253710608294648426811794013094041925224741130711639003613974321927380546476435380541765167032935237118349300853904901094734948985126718067608449411355822757229291979979411570672250238264214842884981740884609036800738831577907200, 2022465469510291000613877994769413247911211240035001846259186357550881646115587542881626574099774153202439069746769921408971404707238866223968534313698225952112605987689304790646167926599986227390138928999395989997948731561009441533489383647137062674033766956585921949985664339048023246172837569542275305985835460419003638823585035569776659547392226886387221232801063895040, 27805451500755393671830095746698748274288708667406974471776009427818179660797355737841177128818984087677879231738283655851544251654197774942585999393046367725806993682648344061464205993825445968921466494714698402031795483800315557405765017694144968676303897177407127366187503217172585197695565059872593241477453078542647521294153781200984247055620283487980226591021072052750647296, 1308510308416372639229264212986477374941232519395896152499847500332624915212796215374390091569244934642742214324827346073193703988959739428913631693296675610752480914208122658741733106529760230446616493160595133203376776321562918883832007872776790668870802749093263780956319534730964917043326026243786653057570369395457230986515281684023033127790993919348518892997833234841600],[(83, 4601494571862535563959525406801302841885263773631034993257788280351179799911317104424193941413909917), (83, 4601494571862535563959525406801302841885263773631034993257788280351179790007796790141151742220916125), (83, 4464791401563597318686244017606451506550690684200209215981177617450557737461356109222724367849970589), (83, 4601494571862535563959525406801302841885263773631034993257788280351179799911317104424193941413909981), (83, 4601494571862535563959525406801302841885263773631034993257788280351179790007796790141151742220916189)]⟩,
  ⟨7,2,81,224,79515778388060352105610670993751705772481367423470427907402331804058941924197705499323642251932277482121572127172820382113019459883149382261544094593676298075475032728033756396315018160973266621110467898750279162613569398214333181299183079692709422521314107498916900716549417220137707860093112216688175570854982356185832753909553797302344940320846756836732409998904800,221,236583164104163930265457200354750439119445287020894525858027082063862417803257179698553568800983497372196049153411197590629065601598062658523537440620462810314160197574467253736339755487700456575958643246738291931619,[112, 112, 112],[45837725429573573225725400410675229773831918742358096239901904858837890849268233025044141708129415303361934397261468726304155285973099299756446427441472810680579695228615272380858723145480519485487693432916758389440989045192750385806533360569269704215066327588917356613499738133447456113887033417686920752646030452058826889757296072353247785361872935094167068363630174548923370595942400, 2994324965023554253650030729326454434475112602550142814955507823182208936992476778788109752167427607645701937344787024359765046574587430250221869811047204157286924343072031485142519900803524874608882391980556720544609362641770448897096546985881403706187946825160198887752951890715267380481508826490829800541280519725299309504533261412396479361510362752914586193257538476410570539008, 140911399456159581248207303130230282520464411382285058845795838208643366117755863790458677165674226348875604707115254538170658718691907662236260738318527045430614283640335227562860647482247978776588958525558324143145990891248838755234029044451517137003719903112053294293705411874768461695059639735658846973899891279655680292170395883819370596361848061521554948539208295117750272],[(84, 71436662425017557098979904281703224104811050947203347455698841879208929662265723803124571807923410261), (84, 71436662425017557098979904281703224104811050947203347455698841879208929662265723803124571807923410267), (84, 73623913149800569023352406508820845470164220378096559892124612485619004355922721636370628668454180187), (84, 71436662425017557098979904281703224104811050947203347455698841879208929662265723803124571807923410259), (84, 71436662425017557098979904281703224104811050947203347455698841879208929662265723803124571807923410257)]⟩,
  ⟨7,2,81,225,8269640952358276618983509783350177400338062212040924502369842507622129960116561371929658794200956858140643501225973319739754023827847535755200585836739737189012839000102229770580591963830295624571453338320261271891605530549620096556271961137582691174387317372381702656211110086867613329654832139775598070712122539917507491308643306959535174104812701352550408535771997600,221,3548747461562458953981858005321256586791679305313417887870406230957936267048857695478303532014752460582940737301167963859435984023970939877853061609306942154712402963617008806045096332315506848639379648701074378974299,[112, 112, 112],[4767123444675651615475441642710223896478519549205242008949798105319140648323896234604590737645459191549641177315192747535632149741202327174670428453335214022487676913747450336619126433641772014892927807619617106773489122816660282174597431805886520341536864156305236444330905078756929591367402666447973378997674838778539251350603340108658716780428094026412173053531507290787107484519628800, 311409796362449642379603195849951261185411710665214852755372813610949729447217584993963414225412471195153001483857850533415564843757092746023074460311154415443205400618456143545232387455205185122543983461126527401881940581953481282880902510150541562139040785742623982201101702274397355101671174040577819665125543093148721035170911022109635148510477654225328454915110862605218920529920, 14654785543440596449813559525543949382128298783757646119962767173698910076246609834207702425230119540283062889539986471969748506743958396872571116783350090375073784600180526950744358153536529227355867775127485442235981711833742654384810256622471920174827916899656182543805404418622256083693942692865208434242626629700594410046772943717305898366117058322015296917787064109644120064],[(84, 71436662425017557098979904281703224104811050947203347455698841879208931880654274202526024427154019669), (84, 71436662425017557098979904281703224104811050947203347455698841879208931880654274202526024427154019675), (84, 73623913149800569023352406508820845470164220378096559892124612485618877590862698813430478998133642587), (84, 71436662425017557098979904281703224104811050947203347455698841879208931880654274202526024427154019667), (84, 71436662425017557098979904281703224104811050947203347455698841879208931880654274202526024427154019665)]⟩,
  ⟨7,2,82,226,1008896196187709747515988193568721642841243589868992789289120785929899855134220487375418372892516736693158507149568745008249990906997399362134471472064173007360109010693484795097914282825407335169428575248840334100332215772369446870503072901878204387774753663502806603577797450770901135174045744205563990741891368299219248526440204969779292615630932013749935412222817188000,222,53349372361666965693346385299270236512628662456554942118754305841273908495362921497838364472103480981178853621614443865717663928886742739614123229728865670088715631934328976109715326146238504192517893433928414564246635,[112, 112, 112],[581589060250429497088003880410647315370379385003039525091875368848935159095515340621760069992746021369056223632453515199347122268426683915309792271296476623171115908834996234567556036512649450357988432556128175392282354681774495033215199617406258608392500629993103163729822886422085229970499171924807507465599751150181275704868344504544455510600021578714542819984264550304370400369311744000, 37991995156218856370311589893694053864620228701156212036155483260535866992560545369263536535500321485808666181030657765076698910938365315014815084157280191215891868987535845792944698691724007418115025447546293842011624794670470403653937080610800656405880549639611656741473385925326637355828848063443612408094991648278783639152110927773641284448858884696733960882681474435755952528424960, 1787883836299752766877254262116361824619652451618432826635457595191267029302086399773339695878074583914533672523878349580309317822762924418453676247536680104466974544936438904687816707611119564893387927714099203377535908491436133387950751333468268088767396699229243553625386990184644364665329301752194732541870786330102713880765889766615118540443342009380554119948794788365064994816],[(85, 1142986598800280913583678468507251585676976815155253559291181470067342793466613166243311453137773630805), (85, 1142986598800280913583678468507251585676976815155253559291181470067342793466613166243311453137773630811), (85, 1177982610396809104373638504141133527522627526049544958273993799769902163148260802924910207653650208091), (85, 1142986598800280913583678468507251585676976815155253559291181470067342793466613166243311453137773630803), (85, 1142986598800280913583678468507251585676976815155253559291181470067342793466613166243311453137773630801)]⟩,
  ⟨7,2,82,227,105934100599709523489178760324715772498330576936244242875357682522639484789093151174418929153714257352781643250704718225866249045234726933024119504566510506575117379821250760082339528185817559453541190793507109157307753506643072769343594499399777032015542581791145257808397648483875733119609052104778508991723814143356267667117001046877470706614928439601291842489410872225200,222,803789341571609477299346871123763685756429638371852480891367770765536236224015373911379994783819599472797440714776726861426229116762340905369251818735703531401626123429733112183201260645793009688290808124009267175844581,[114, 114, 114],[61066851326295097194240407443117968113889835425319150134646913729138191705029110765284807349238332243750903481407619095931447838184801811107528188485998808840595655153696888132421748484156212899808139928841426924407128695177161982636403342219111929973502005863788702637057361998929915182656626824036701872813508343095592683340442857686037377136426693137673535707132643593998355266092505497600, 3989159491402979918882716938837875655785124013621402263796325742356266034218857263772671336227533756009909949008219065333053385648528358076555583836505847117270198661743176084217723082018539926301468489361350578409422969073905618076351454920834058215433689516977090881818722122713964749784862153880711113835297967304816548212098277895901371626737741415559865673765213649558494638409515008, 187727802811474040522111697522217991585063507419935446796723047495083038076719071976200668067197831311026035615007226705932478371390107063937636005990947971842905954519036790364933297035654146943320069900344502671069378347642819337513068651361386665008620804857343439287082741060530960426964246736693276320856198784209496991115087643397383098431400980510777360328155541002852428152832],[(85, 1142986598800280913583678468507251585676976815155253559291181470067342790931311965786852650144367220053), (85, 1142986598800280913583678468507251585676976815155253559291181470067342790931311965786852650144367220059), (85, 1177982610396809104373638504141133527522627526049544958273993799769902033847899579645511254989923259739), (85, 1142986598800280913583678468507251585676976815155253559291181470067342790931311965786852650144367220051), (85, 1142986598800280913583678468507251585676976815155253559291181470067342790931311965786852650144367220049)]⟩,
  ⟨7,2,82,228,13029894373764271389168987519940040017294660963158041873668994950284656629058457594453528285906853654392142119836680341781548632563871412761966699061676576578891212970996934595195092138924260777545691608906488530762033091196388933291946385921528300338254038778853209309627900967477034476422961925991418541422163383943920792905414693131283121187915205525561341016254113776080400,224,12136952899401879941919094611072095393403023764577003131742095522302207040967457948889866402429836252400242600576001014780603188445361222815497736370347678209796415237071743445825648685054336486076479706248786541667255654,[114, 114, 114],[7511222713134296954891570115503510078008449757314255466561570388683997579718580624130031303956314865981361128213137148799568084096730622766225967183775423284593449948919326118651711133295530736141873872174830103469195344635766322672183672316048111727575988740839503012608402040614708530679163262656890348810477525681362600568839262253395283041236299235863580973160985899562154892747965936435200, 490666617442566530022574183477058705661570253675432478446948066309820722208919443444038574355986651989218923728010945035965566434768988043416336811890060443722544123340387904433683328758151235033633861079345063656680429092627893721808159830420827512547261516105061536471198575966783065982882589896714855359250436085324375208635846295018048042306495815044458589067361668880660589874532843520, 23090519745811306984219738795232812964962811412652059955996934841895213683436445853072682172265333251256202380645888884829694839680983168864329228736879129762892846644441469970572917676868437438346605414633856650055315091160246672743999201420294287098041926055664858161348093195046662587372178896488649503722426014735472745903981999511430657482528968175760532575394554513714494360780800],[(85, 1177982610396809104373638504141133527522627526049544958273993799769902030520316754046409076061077345621), (85, 1177982610396809104373638504141133527522627526049544958273993799769902030837229404103466426435253146971), (85, 1177982610396809104373638504141133527522627526049544958273993799769902030361860429017880400873989444955), (85, 1177982610396809104373638504141133527522627526049544958273993799769902030520316754046409076061077345619), (85, 1177982610396809104373638504141133527522627526049544958273993799769902030520316754046409076061077345617)]⟩]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem tested210_229 : batch 210 sheets210_229 = true := by decide +kernel

end SunTail
end
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H4_R1.H3 := by
  intro k n hk hu hn r25 rs
  obtain ⟨r2,r21,r38,r90,r94,r97⟩ := rs
  have valid : SunTail.RowsValid := by
    intro c
    unfold token
    split
    · exact ⟨by decide,by decide,by decide,by decide,r2⟩
    · exact ⟨by decide,by decide,by decide,by decide,r21⟩
    · exact ⟨by decide,by decide,by decide,by decide,r25⟩
    · exact ⟨by decide,by decide,by decide,by decide,r38⟩
    · exact ⟨by decide,by decide,by decide,by decide,r90⟩
    · exact ⟨by decide,by decide,by decide,by decide,r94⟩
    · exact ⟨by decide,by decide,by decide,by decide,r97⟩
  have ex : ∃ m : ℕ, ∃ ps : List Sheet, m ≤ k ∧ k < m+ps.length ∧ batch m ps = true := by
    by_cases h50 : k ≤ 69
    · refine ⟨50, sheets50_69, by omega, ?_, tested50_69⟩
      change k < 50+20
      omega
    by_cases h70 : k ≤ 89
    · refine ⟨70, sheets70_89, by omega, ?_, tested70_89⟩
      change k < 70+20
      omega
    by_cases h90 : k ≤ 109
    · refine ⟨90, sheets90_109, by omega, ?_, tested90_109⟩
      change k < 90+20
      omega
    by_cases h110 : k ≤ 129
    · refine ⟨110, sheets110_129, by omega, ?_, tested110_129⟩
      change k < 110+20
      omega
    by_cases h130 : k ≤ 149
    · refine ⟨130, sheets130_149, by omega, ?_, tested130_149⟩
      change k < 130+20
      omega
    by_cases h150 : k ≤ 169
    · refine ⟨150, sheets150_169, by omega, ?_, tested150_169⟩
      change k < 150+20
      omega
    by_cases h170 : k ≤ 189
    · refine ⟨170, sheets170_189, by omega, ?_, tested170_189⟩
      change k < 170+20
      omega
    by_cases h190 : k ≤ 209
    · refine ⟨190, sheets190_209, by omega, ?_, tested190_209⟩
      change k < 190+20
      omega
    by_cases h210 : k ≤ 229
    · refine ⟨210, sheets210_229, by omega, ?_, tested210_229⟩
      change k < 210+20
      omega
    omega
  obtain ⟨m,ps,lo,hi,h⟩ := ex
  obtain ⟨r,hr,a,ha,hm,hs,hz⟩ := batch_blocks valid h k lo hi n hn
  refine ⟨r,hr,a,?_,hm,hs,hz⟩
  intro i
  refine ⟨(ha i).1,?_⟩
  rcases (ha i).2 with d|⟨d,f⟩|⟨_,d⟩
  · exact d.trans (OMA.R_mo_507228_c2_R2.slotCap_dvd_W i)
  · exact d.trans (Nat.lcm_dvd (free_divisor hr i f) (OMA.R_mo_507228_c2_R2.slotCap_dvd_W i))
  · exact d.trans (Nat.gcd_dvd_right _ _)
