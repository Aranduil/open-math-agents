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
def sheets230_249 : List Sheet := [
  ⟨7,2,82,229,1381168803619012767251912677113644241833234062094752438608913464730173602680196505012073998306126487365567064702688116228844155051770369752768470100537663692148847966003815180120601489071259218620303977987691298721229230632337681752490294613278179071538191723317075830781997012709999012052636889856154958750254615472557291322812579465242175475336068005497172386623204676976066400,224,183665424838880960546253732103861714780742408274489803138160424262458217424869361246358870194476625449006813417102000767012086583312138983390955278841099060524312391070707766382650508914828131775564626959120698047887071487,[115, 115, 115],[796189607592235477218506432243372068268895674275311079455526461200503743450169546157783318219369375794024279590592537772754216914253446013219952521480164070628069987258991398627920408341879035224788186285303153425996955579944128346997578096646446170478044005718257125755212824544930889609168357822985384067327111679279587833813715926593189168249142862606567854299602528426037627771924159607603200, 52010661448912052182392863448568222800126446889595842715376495028840996554145461005068088881734585110857205915169160173812350042085512732602131702060344395201791849287244182766616611250302389257051004447636113548686126101040235190747284337586812699760784677866650365539724645911663741629268519997320742090338975952710285195765257569576644489113621644779044424184398069559192616962664356118528, 2447595093055998540327292312294678174286058009741118355335675093240892650444263260425704310260125324633157452348464221791947653006184215899618898246109093079045438254998620346010372440566332195609867642726067358536173503674886477961914019378476529069153196415321174677276603712601295153779513122412116034124668863687971368808277649546894520351516569399993619871546330986060914382264598528],[(85, 1177982610396809104373638504141133527522627526049544958273993799769902030658966038446371666849779258709), (85, 1142986598800280913583678468507251585676976815155253559291181470067342782632161942417663287220638422363), (85, 1142986598800280913583678468507251585676976815155253559291181470067342782671776023674795456017410397531), (85, 1142986598800280913583678468507251585676976815155253559291181470067342782632161942417663287220638422355), (85, 1177982610396809104373638504141133527522627526049544958273993799769902030658966038446371666849779258705)]⟩,
  ⟨7,2,83,230,171264931648757583139237171962091885987321023699749302387505269626541526732344366621497175789959684433330316023133326412376675226419525849343290292466669306367662579989991082723124598678112418762435624222874752142751998574833088208086199636115922601435700512415613348192827572915256483297979054321416837165923969836926080959350738764808549779074737667672164492902189587002127810000,225,2785424079864092293227159756968233202885718261741421093791193406407246848096518080901404529687612946094964305171155672930937026988080303538865133076745495045287283447945894522958967914310061990678783712993808511885365934944,[115, 115, 115],[98727511341437199175094797598178136465343063610138573852485281188862464187821023723565131459201802598459010669233474683821522897367427305639274112663539773220798084023907202447508713352429894849845608648122655699186375130240495629462587764966695600252044205099543864441007931457089823391349896311259347671275850261832411668967110982973675113069878966297508348856167862715949630278178203532001280000, 6449322019665094470616715067622459627215679414309884496706685383576283572714037164628443021335088553746293533480975861552731405218603578842664331055482667669667112006892201725056421614065004040308175268687543649755449702136142435391658572854202035526844711011062297620948768075743054271001809246760517087004079530044839476160953670776033440448248583523700261876390944899854302152392872023818240, 303501791538943819000584246724540093611471193207898676061623711561870688655088644292787334472255540254511524091209563502201508972766842771552743382517525784818943891296921920076820925192591144360069801864851910838997713009413894567530768568695183250909175706530553260561267597930467454646503679899505267698088892080586524805571545517161815952613382001802390710287248521148704785216468680704],[(86, 18847721766348945669978216066258136440362040416792719332383900796318432498149360216511323078576691582293), (86, 18007817488032269091019175211044969836066423355329725756796404883457010538850896260624117609619619681627), (86, 18287785580804494617338855496116025370831629042484056948658903521077484530354319980166103705258789803355), (86, 18812725754752417479188256030624254498516389705898427933401088466615873242556266600370370458764103488851), (86, 18847721766348945669978216066258136440362040416792719332383900796318432498149360216511323078576691582289)]⟩,
  ⟨7,3,83,231,32972910146922702527349175645769316525560633259491527985907510892264358131527338624979511697733189609910401203392359909496877073547384167692442880369282584664568835809610987700493314842507936130022416446207698585947798164984933387509313386095589231726311611044686609504385955317332204181859594933651517952353779159636855090972897172962000317334706725668210921305763015179287276535200,225,42334780823604526151953875336776966230710014697978310474301629054140755108668048740686903792759558867932900460467791653988824437535954849768607615128911587688224062784713105572629122653408829078047065299272063504484344433434,[116, 116, 116],[19007588588928246991077885226574968091214688333924345859469017659336574671626408294663523150816478545750542615133638045095928975759591151703859564971940606458655468743151664974740596856293667337676620609690680591341708640332383474373254157438061212498266235594789278917306810023182458917089411101456168765791031858003991015255988100997902544040473102520958148349840658126327486822609637270730938777600, 1241660586413049672141589816345159332332651019318035161512719827238772335847872923966470463595751201692592376316852278197040081509229769123989728705657138426376417132200498097407964153610069592615501535758004245524732407489605797832093528790978770364789213336302718733574607728092294255176272265939572828013158428685540495633450575573738424115211004724328016902695330484728935264926439316240990208, 58431911340538909826566484060723649384821951336632289468214601958558113095614193328210302432304983208826118783646464571125243250927296344136139743415537086470699216092485922032215238502664489033515839553405659634005769845673388228167622544834928039680052581274216517577876757229151200025236698209366382961319850571327618537365260477735611519937269924955553109111908896818728429480496777396224],[(86, 18287785580804494617338855496116025370831629042484056948658903521077484522372082606853971692709237069141), (86, 18847721766348945669978216066258136440362040416792719332383900796318432490167122843199191066027138848091), (86, 18847721766348945669978216066258136440362040416792719332383900796318432490206736924456323234823910823259), (86, 18847721766348945669978216066258136440362040416792719332383900796318432490167122843199191066027138848083), (86, 18287785580804494617338855496116025370831629042484056948658903521077484522372082606853971692709237069137)]⟩,
  ⟨7,2,84,232,2290668460802132674487297174992978975080418691984146919432882981254992920045105903562524726190710779295792976809408240765538031153361158234966507661741700156800431281241109765593538905899750229466676133735170694631450129936512292114509306601542084803369845981977108996024641779732204850131881441572044918156045831078521191173677959537770882669884064368766397260588708761507105462902000,228,644824170478100934698982463131167407719850695544616421487900160475114491220997001138311625297814431270720530867109253939024482929001910872442588262782726326171239399710661055635842154892537985168725128977027998160513673121908,[116, 116, 116],[1320480464191722538966892917875632575223963475785603425276990635901035458512106192302683633266824109754389267700997723896112868752289340212925291256874843420052085346935107408047081658103481218982338675947008319739888065194157061092963483222782823782899679098724975520508609558605020109281944976540997802702270705489571251265617860868801155699258444463370458043557325529368845614320441098641579442176000, 86259682013020638544498564029450397514009712166394705143451917005332792785050247076905425410356809406356676010308052148267782544798822867020635427867080611701707930843280556044935502417232673925238674432461577438228404723883739505164779871100640426888835989778352485629179757163155701472540532299094459355265198095763790077580503316444856723798908066485312319120296672983684927968023873613908148224, 4059336461833373579132814299940723752053427209155644792324217142140020460761810617416030598566417850904091634719927911841945182510756522069517942741171904154021371164923766267050146704058536069932219016384305540230139941923120773712794998098826827055856599847449728025768822955766702658039432664889125933790368715594280864086575495957347949561589484392029643671218731228378984994815424113672192],[(87, 301563548261583130719651457060130183045792646668683509318142412741094919851230607042727605516536968222037), (87, 288125079808516305456306803376719517377062773685275612108742478135312168616543737769072964147927106295131), (87, 292604569292871913877421687937856405933306064679744911178542456337239752366509963261204095543450539758939), (87, 288125079808516305456306803376719517377062773685275612108742478135312168616543737769072964147927106295123), (87, 301563548261583130719651457060130183045792646668683509318142412741094919851230607042727605516536968222033)]⟩,
  ⟨7,2,84,233,247392193766630328844628094899241729308685218734287867298751361975539235364871437584752670428596764163945641495416090002678107364563005089376382827468103613978220096756542531293010020450515666843525766090803780053675602550527716706986921861143386481649769330479992646041876754971683351876952724951394910078180496175394533637788384773088724283777900553338731499433213407534077524268935600,228,9842813780826884954230255319307009245232861905850857678286341084568265649336983168206130528902161831819698857989446294736854747433193898062185145180894922724007935273582785973535118680498456288609636533432819683102743741862899,[117, 117, 117],[142611890132706034208424435130568318124188055384845169929914988677311829519307468768689832392817003853474040911707754180780189825247248742995931455742483087661476675896466366298719710397713890520447124484389385499328245877801404116135460674149801952530038223269254086341434180538671962788498283151966615928497181698368935600637657075671155677083939209613053674100525731737072430428724147491656289799372800, 9316045657406228962805844915180642931513048913970628155492807036575941620785426684305785944318535415886521009113269632012920514838272869638228626209644705952461862001833420408586228975171077626399388855932727917020175192236932109335876241109327154892805047181853783354113101510214915064377149707474857653316339066537472439649185212870955153256681988059540225114678782073468626646419496324501640052736, 438408337878004346546343944393598165221770138588809637571015451351122209762275546680931304645173127897641896549752214478930079711161704383507937816046565643395523795716335779262118005203418289500528894804760910366742833651154233204980599307723269264639267715866754982616841720599110343410831668563549492619488231200321531110989106334252020181775836273431635510839154532697808752168880723946635264],[(87, 301563548261583130719651457060130183045792646668683509318142412741094919843149334466272643081995485287765), (87, 292604569292871913877421687937856405933306064679744911178542456337239752358745603334806190459283232626011), (87, 301563548261583130719651457060130183045792646668683509318142412741094919842832421816215585731621309486427), (87, 288125079808516305456306803376719517377062773685275612108742478135312168616385281444044435472740018394451), (87, 301563548261583130719651457060130183045792646668683509318142412741094919843149334466272643081995485287761)]⟩,
  ⟨7,2,84,234,31171416414595421434423139957304457892894337560520271279642671608917943655973801135678836474003192284657150828422427340337441527934938641261424236260981055306129250267517867043301508426068134197222986030387061024905182389995803722627641864969098924479026682741877362244501254467460053371789755628166148464762799797000294834069309262390466254116592985895639840227669230588241668095387014400,229,150566098611288787052079332023147273354012079876016273072516209194922143415671013572234468854495678030609504889940805230080335412416035525780979577480300927339891202704115504142759057837535440107045379511141469611563916062910319,[117, 117, 117],[17969098156720960310261478826451608083647694978490491411169288573341290519432741064854918881494942485537729154875177026778303917981153341617487363423552869013567807921316195704212808430624363764867062242535898384602048215479723600839032916349832842651319937643922905053851433935721461347554370010043498780306612883308411111320830633099864544623896777097676938275591900185801306403361784772499473419154227200, 1173821752833184849313536459312761009370644163160299147592093686608568644218963762222529028984135462401701647148271973633627984869622381574416806902415232947934297168923596223214539164018262353827821836828359858415884833976543525746922101641592926839949826736253962259040999852087212170441617565098672527162345206053514528900904785219677332712134462386020364136579865705033988738281560256932136469135360, 55239450572628547664839336993593368817943037462190014333947946870241398430046718881797344385291814115102878965268779024345190043606374752322000164821867270970145327648088971760285517631696558249190427950905653181733616661719625488685586226704044143679667324068290952768321428165442908391253408993946856998562107044029540600615763291701874977629541235218396689674671440304286118781541059176607776768],[(87, 301563548261583130719651457060130183045792646668683509318142412741094919842931457019358416153613239424341), (87, 301563548261583130719651457060130183045792646668683509318142412741094919842941360539672699195812432418139), (87, 292604569292871913877421687937856405933306064679744911178542456337239752358210813237834906180526810961243), (87, 301563548261583130719651457060130183045792646668683509318142412741094919842941360539672699195812432418131), (87, 292604569292871913877421687937856405933306064679744911178542456337239752358220716758149189222726003955025)]⟩,
  ⟨7,3,84,235,6125829741456495493370818953658547657129546904700895080248365019967837215765607593811685482090829044528555152706703226603393603621961259206085015740305890073792802720901170567201693201346584164305157955277652299530155637163839754063651489807456392449589256025678700110736849956283987668103617121003308418117403875523523236011777408950574071013711930488934671726200678517507000351492687574800,229,2308134584895499483854227652999390151035931808522265533192861302596349485810898470020290713985259619471166528774104523559244194764588351021178871128520313199249008114752714784326296564263032506550480357001912400549145388641533036,[118, 118, 117],[3531300421242697594440021371736714297992323661243625502717022028152153277869659225089404005947190667447333270305342497483259216492761791044671609818770996402426449901813124493721078275304815470645109776397173936562976034451166796446142279331381956252472211624634511006854296554816395920582072596298628017467230962136949675736887932340000170311651385990363178318324884740411121451634382112937401520040076902400, 214935264476475239472660403889121725300209601039807755679810952680050231160202270602412962333056840546777357349256372491311974515068035195298218448335382261432198586807537888549999895025126325086740381774186464464319036035640964871094991925024465370579454863455866911358419958782709008167093087859633102295079062310521843242494517963918791103353178774307541164625120802722593456422212476580480504530206720, 10114743477624401260848878049531133394834261238502555597481891635178389867160584413069970979969450888566773053231639622738766877417941674249434977827234373258549465959874157684579071470426703675192608920322944063413555769523379853414165467043038977989310666195563556725902951984390791783747209977535358254237898055526517703426143332090278502913131892417659598235510186154279517189523182343069244588032],[(87, 292604569292871913877421687937856405933306064679744911178542456337239752358230001308443829574787747648853), (87, 301563548261583130719651457060130183045792646668683509318142412741094919842949407149928054167599276987733), (87, 288125079808516305456306803376719517377062773685275612108742478135312168615869679417682074588244533417307), (87, 301563548261583130719651457060130183045792646668683509318142412741094919842950645089967339547874176111955), (87, 292604569292871913877421687937856405933306064679744911178542456337239752358230001308443829574787747648849)]⟩,
  ⟨7,2,85,236,431505917427244418916719526428965610611336314850282115324093503082251094029645329121202133309626190796508938917851661672291203071203355610981895702560760748499092891780745417559760006876848589439658424809260278051513461099066564566481280235627663253816749244737246213497503092997732472576663366060048920096544953288269592986101205662332724734249586595446683996905577083838413022900030984220800,231,35458236304557081742129199023187029586960924574187264896301349301868221857902063106493832568105913141338972648338458707906157943118858208815909883462428991799149015453053481230042788074193283433085942380328452795667556586778725151,[118, 118, 117],[248746225783488253574949651394569610701935041587243872604816461720763484660507434560786642076534488827298784690937075581692061136613105708010877571872242365695066517956868652587173564339752138988002139644342761233516032789530716353681443363491617887097577593579172363301464072726003863204523104569902623567403077160687728827025655952398143917584862399910197860111032415118330023098664789780173778581948098150400, 16249214524469777869047285206266550652717827150628021100117352903722415741923115360446469348227387206026755901473528931010312194550182628134651857950134069694351165908262803764464376238862318168563393452159153998087040461290727607013329023888609887974913941128230122633716836252858197776650625453672059652173546018518684680565034161586479397811948001718699642029176024295366537091144928193720850657251950592, 764679714276896985324370942002313004546785467589096368424841428524751678467136729480720638325594582795369153516215708034010465773643045696393448281629108631856034010280747670059547957799983913587645635098808641914334812316914008527806464274253748898803933285092501194544715278467846500263562565761966505511774096505771125266005362973899838482987901086542381399698632182824535738911369341420331388108800],[(88, 4681673108685950622038747007005702494932897034875918578856679301395836037732145486389872576179966033106261), (88, 4825016772185330091514423312962082928732682346698936149090278603857518717487675786894248735749348888515931), (88, 4681673108685950622038747007005702494932897034875918578856679301395836037732145486389872576179966033106267), (88, 4825016772185330091514423312962082928732682346698936149090278603857518717487675786894248735749348888515923), (88, 4681673108685950622038747007005702494932897034875918578856679301395836037732145486389872576179966033106257)]⟩,
  ⟨7,3,85,237,85657477274786176483804161429007471889642454368432615907112888074210267788050490984268798096076062529642786700297831217595252759445884287478686775096697260900239538348012089224680431083226867523033989964470096483440115422863922538451924935386463711688096235500005274980975868254082433290657162431129685374075796530197975855562564248670229878588090442688227887817464243570149866361809734374145600,231,545872609382138659298241663367013309634799513012687683833699194180072249797425370825686155519612103090859430255610939775911767667991525946720526027815742397431076199332797865017982538421983038254411207946042722824491410036934651937,[119, 119, 119],[49378173790236640463054818840994476028826661755169615404492119019651559284451444944425136215159567102916061118679604142308413624218288124177643120095874842694203701438624587420613964240640886723548865615631778677932957230332868840913711890079329466069566592750530664674581159260728118154204224577813680677299063889341578830146406334471333162379379826359083667138553278842007464814964788692474401529647954971852800, 3005439803174553273546210427581589084872830851339631847670796551325142382313108349833540452303133801365587787814651856546015339644196336135854988563073650161550110863236146188623823114417933895137365828482238075055567830643038713110100786999034027978134987629067698828613061745917619306264560584421634165000916874990357575969372737892056602861870028872223527483234727494400804938340847536913170965449232351232, 141434458047622002830449861766593838259967474897981234919589290734699425512506451847957404212912831774829187603338016844756177246935078431029849294958218241271646699164512731409093922004448716694229369284377571215385056289878855377257127724110647584584017074550120652461590598733987741298209413988039085963609692136376399477139570812390603296134535022716721999992222360522774671564344321880248718305787904],[(88, 4825016772185330091514423312962082928732682346698936149090278603857518717487179372938495298259114339964245), (88, 4681673108685950622038747007005702494932897034875918578856679301395836037731649072434119138689731484554581), (88, 4681673108685950622038747007005702494932897034875918578856679301395836037731649072434119138689731484554587), (88, 4681673108685950622038747007005702494932897034875918578856679301395836037731646596554040567929181686306131), (88, 4825016772185330091514423312962082928732682346698936149090278603857518717487179372938495298259114339964241)]⟩,
  ⟨7,3,86,238,10193239795699555001572695210051889154867452069843481292946433680831021866778008427127986973433051441027491617335441914893835078374060230209963726236506974047125644716794009608076618895930088715091904982590625488088145917032667606600813298954884949648622176418438034796139577094373239913045676906279068342531033440887395400213020845432093475595862766194005423793630997737648349001264304316635352400,232,8421312460081994519733899664494157116231544062346143649853897020553687167588583626512660526653661463602260210447919498921544933797810392503112754963727160004850593832946791611082838815574684788088998090786878782095559866908106187557,[119, 119, 119],[5876002681038160215103523442078342647430372748865184233134562163338535554849721948386591209603988485247011273122872892934701221281976286777139531291409106280608591593632241301985483575153389356778409817459362927395886499315788862666155613266564386953604821643138771367018603338494412265770359148019801248819077138552240414606834284317251097813999367796336103380068828144736775495304640788529392979935959849317171200, 357647336577771839551999040882209101099866871309416189872824789607691943495259893630191313824072922362504946749943570928975825417659364000166743639005764369224362832548098633076002067923345020985198046054643017930800901988836542743959415522384256887179530946775257545346119402693578192151382818085638192580408356779972757377345418288774595718337596033764431476120467214340992811468607926457697498199444674314240, 16830700507667018336823533550224666752936129512859766955431125597429231635988267769906931101336626981204673324797224004525985092385274333292552066100027970711321234302041846853179201020407112617363917893176986871852350950311606410629769621330383811874027913183492357320156021152937603455643271109033924835663955574900951890019408193469771136455460361029305424364601251516068123854388905558637649254812745728],[(89, 77200268354965281464230773007393326859722917547182978385444457661720299479795345335991010358171390703408469), (89, 77200268354965281464230773007393326859722917547182978385444457661720299479795028423340953300821016527607125), (89, 74906769738975209952619952112091239918926352558014697261706868822333376603706860527920991805061265016853851), (89, 77200268354965281464230773007393326859722917547182978385444457661720299479795345335991010358171390703408467), (89, 77200268354965281464230773007393326859722917547182978385444457661720299479795345335991010358171390703408465)]⟩,
  ⟨7,2,85,239,2436184311172193645375874155202401508013321044692592029014197649718614226159944014083588886650499294405570496543170617659626583731400395020181330570525166797262933976853259677991688590375723767804528496759577283829605300570077024437118954602287410223591190547466092748781221962420063119520771036537199764307796350625749272605956217303787105928178557304218262407214429573729443142561698343903419502800,232,130190331240570276211663682905552582278114156892094919488814299913289416625843283321990814527698728338469265884218558293941024568301696722416025941575016364269983951771583842289742426175009655511918111883405121406847244175272792591780,[120, 120, 120],[319315550033961765486706577270689170458322015969947422426948914343918203851236181813964162551054243516326936122906459197882575582842112576085207360539874662450847282214110452513726606917726865693675159127271313746114025956321135747022055617631015432826544527437475708768252325058322513201826501301003847507351483269218208659007893314441983548218219862978496090238409713087865571581846925332109001071001600, 2093336256304589294868037996960215816576963792274175163669626685583689121278270487692056993932647537520606802751960398326707793833740866055769861313654492025285964257280724093303815912187914919784400531026413734161464549163078380313384026584213571083318704200358355478736814218051999062219400367043712803121177457539561111823457636069069085488959392699679769503227474687592665462866909420871188329625812992, 28779803970420245954449180002014962693021748254781433397363937141840011033678455377974888949772060180364721971494214822984452938105721770320896499502566073918361144471336875390330159842674463466403532816016262165136774078485293899265795855531344038675496561093588246675790782515240553135899467839894822957176516981897706790893564252746868499807006276303283481719526793315871687363899098473867008991109289328246784, 1354362836671588114394517569754630074449133317401254295230706181350325465003197945287457655862062061128614614394283910972129156557773604818933749629527290922618255526964468928518057188697932839823787291868415185397289094833587951795356915887346364356931936031736365533432979407485308175451863689364782700799376790349873494256086638999462039455004366005321650739517583463101676134905391533708987157027024273408],[(89, 74906769738975209952619952112091239918926352558014697261706868822333376603706364732935258010261167913129373), (89, 77200268354965281464230773007393326859722917547182978385444457661720299479794848303065237277991018700559773), (89, 73760020430980174196814541664440196448528070063430556699838074402639915165662122328900248733706105069853597), (89, 74906769738975209952619952112091239918926352558014697261706868822333376603706364732935258010261167913129437), (89, 77200268354965281464230773007393326859722917547182978385444457661720299479794848303065237277991018700559837)]⟩,
  ⟨7,2,87,240,86996563901501236709316577137023928783079643668163949699305783778537328088979719865025826323796366958294177868815228644276371333813976753830588685074742866860878269043944607697048363665087606836148368343366919424766000314048362830205533570556183399320400894034150635251868250986559341636094639115261981672901789947233477567203916849726000753185361698817998532544441115766118661116468500379858993870400,236,2016899938927823489187077235757147135663135149258366224788281868518709352476017911147377665525397851685979054052587510728513495846199536773382801089496756221540981309983012209692477073544099294326390827409967550377270403002875800433473,[120, 120, 120],[50150104674472257705391033141129298959425390675667449766543406168544941702901587853100727304746074624894725475692554032379820617685495893712749203799072029155969787719577924736101586044975939790599774690587070991777188320746008800566779847274577293501405855305891657704730058234174363202969302565759998730625208368112186985198418158349288245939634993114750502402427590937771657864800107691134647887880315409127387955200, 3276028839084429110240984122308912802251433262935384288586731697295889895801047010954960563929532840235607417965048407544964177217798035935821925752150613994850458428788356876451939878298946955919035202740170039049475988081290341161389310779489247168276208522614785389838783020484078023736905878271775828028455884304633267477457712751942635054391436819139448295843246817899665399250082158002550781981364838840926208, 154168239508530902094664118660918168362444329234548454264612286163846543518310706078436898588193378741140224001517593544613061700532150380279341626100632667512974697468122226499759520289648651788921029602308269719077257000394845158349967800933154217154887293590722946198712594553526780318635363241446977041014973590433430470898775641629888189216385963996642225341687027012130307686700619679456533263380803223552],[(90, 1198508315823603359241919233793459838702821640928235156187309901157334025659301528717834385389870511698842965), (90, 1235204293679444503427692368118293229755566680754927654167111322587524791676717285646954682239632522683716955), (90, 1235204293679444503427692368118293229755566680754927654167111322587524791676717919472254796354333271035319643), (90, 1235204293679444503427692368118293229755566680754927654167111322587524791676717285646954682239632522683716947), (90, 1198508315823603359241919233793459838702821640928235156187309901157334025659301528717834385389870511698842961)]⟩,
  ⟨7,2,87,241,9743615156968138511443456639346680023704920090834362366322247783196180745965728624882892548265193099328947921307305608158953589387165396429025932728371201088418356126659684764271230027468719327700173406861104768733815472671918937687311250759509750481295049115003235486443233126614310930661555840116737522614931129702280302821627300473346423874850358034212907392280933364187828301026094998428238015335200,236,31310706996791704624054938105661888978044855565270068423978934794119823762945505653071863853787677455069368318336648372787338670991691660575381010490012315489880031511709499366907194810522561870575781362853092434348391397120328804430946,[121, 121, 121],[5616811723540892863003795711806481483455643755674754373852861490877033470724977839547281458131560357988209253277566051626539909180775540095827910825496067265468610456375343146471987333755232993107871021953356047849720895668337474368750908197226194960872803607755922170553746816061379402325440190381541700588211031748687323733389286530429632809053814244305185436250329537968470448913830244659832627797567420377603873177600, 366915229977456060346990221698598233852160525448763040321713950097139668329717265226955583160107678106388030812085421645035987848393380024812055684240868767423250967218571951403299364638248323977206400618841930981416554243368748407307907408919807355591957487343771453897502437651806182459429599193996792607113248569308431019544380562733021048134582396643967640627267055432282727486826030797862101866558650695530053632, 17266842824955461034602381290022834856593764874269426877636576050350812874050799080784932641877658419007705088169970476996662910459600842591286262123270858761453148384145279764104875110625012304983430383433268751154912974929940112439606554865236090655019011437515421577598857285129022172521475559372451969068422075102633496922045043588051645347208779260129208441872923167493316493259953354534986105697675690115072],[(90, 1198508315823603359241919233793459838702821640928235156187309901157334025659301825823443813881136487488656725), (90, 1198508315823603359241919233793459838702821640928235156187309901157334025659301825823443813881136487488656731), (90, 1235204293679444503427692368118293229755566680754927654167111322587524791676718058121539196316924059737232731), (90, 1198508315823603359241919233793459838702821640928235156187309901157334025659301825823443813881136487488656723), (90, 1198508315823603359241919233793459838702821640928235156187309901157334025659301825823443813881136487488656721)]⟩,
  ⟨7,2,87,242,1266669970405858006487649363115068403081639611808467107621892211815503496975544721234776031274475102912763229769949729060663966620331501535773371254688256141494386108069567376821672004725337170123066593301772616368527589973317531068617258698609015559293660161829143314530661397004670057191691102613652349286016388703924958974481128580703212273223699609310422218373712302388422639084314820984842129113385200,237,487080291305882878157619807842901243698057124969305706942542413169563447903622383332024994688702061906683984569448722607899631475028377463192449716977670484918573101001829565011719050890317072851079840845678416437901025464489212138290555,[121, 121, 121],[730185524060316072190493442534842592849233688237718068600871993814014351194247119141146589557102846538467202926083586711450188193500820212457628407314488744510919250725784243686501493867557492208409187055608260360710207490190818668536300757966910434620412174967622833198960720521457012706715002206637597709583982756346289487707250533734833459971621501751136133162423995118130984919574641078795403423299519602600084871577600, 47698979897069287845108728820817770400780868308339195241822813512628156882863244479504225810813998153830444005571104813854678420291139403225567238951312939765022618643980627616996217312783834298507282832443282708660078094759071521703159140719804446938269174361951296246388257307943259998348271005515841033536534847751289471505941295105553458928654022141802180084034961335632601149682826268195829909675336859782855262208, 2244689567244209934498309567702968531357189433655025494092754886545605673626603880502041243444095594471001661462096162009566178359748109536867214076025211638988908956078468289763912775840780542713886917577343807614228817101374208657212061380622053343730460870598234151370996169731490797439411897839303191740896805496138273552376800383325574428281529722386771581906330975761191976812982125309808134141984427347017728],[(90, 1198508315823603359241919233793459838702821640928235156187309901157334025659301834489024088878798411782526293), (90, 1235204293679444503427692368118293229755566680754927654167111322587524791676717591418144385728560422767400283), (90, 1180160326895682787149032666631043143176449121014888907197409190442238642650593956024463940453917406290089307), (90, 1235204293679444503427692368118293229755566680754927654167111322587524791676717591418144385728560422767400275), (90, 1198508315823603359241919233793459838702821640928235156187309901157334025659301834489024088878798411782526289)]⟩,
  ⟨7,3,87,243,258946525194546575264277382444279604717518178417703064596212599383255236941787714353650646983577440173566266355139727100831291595857532420423885860896022597813817489083933389785057693500508485997731881309705562145178548310062119977186616993704746249649771844281470507679182133077345159927255100149266354593198040161289484060468264641682123257233562734448686637029566990569961096665147655107634107537724910000,237,7592830307165145967281349791693660969212311058659437928782994314241977122138586841987373259778769432632853519994924888050621567139945070235675476832222994505175135784192060113489291770291112612217484900485944713512222563608277201388517061,[122, 122, 121],[149272508720005722955879139065562584214476560014989899128743076200418188589815078827810327150171927653902766040490948086233528902781671419502112240212386466971700767703565710126652470246934409863793205189198580768585229052177576359778774016679461044192255363206575939918639742387878692860833982532926963770173314268016107691692087138826771088707809039495195039747653490044837857802736413428827668119825126324595903776686080000, 9085583868140777800791202406970503494575434582399443633974234077544078284913514560781171005390997203456125897191103136183079862125777342083928533878632861845188000176727717663646861168070702260784998124677325118602110158018306980071260043864699143265341539855296290835969210594772769444224690956135691907908489206555004850494965619298508246622425928780688211505310749503629903211443760860205219124009417343053150363320320, 427562924094965001896083352092994418489457949166314989575110899332417788717653169728568921226699539450256987025280504486325918112998176072317657843575808686484420964847866918763411303127606613777370886397329144345666534493113172424611173045487660685343394958766302151840694720150061857072085297963533222017651505976790488830193631877085711639337304939866831602578424613224182139580500471075131372396122008254645534720],[(90, 1235204293679444503427692368118293229755566680754927654167111322587524791676717560392272151138717283108361557), (90, 1198508315823603359241919233793459838702821640928235156187309901157334025659301803463151854288955272123487573), (90, 1198508315823603359241919233793459838702821640928235156187309901157334025659301803463151854288955272123487579), (90, 1198508315823603359241919233793459838702821640928235156187309901157334025659301803308409349378282737761097043), (90, 1235204293679444503427692368118293229755566680754927654167111322587524791676717560392272151138717283108361553)]⟩,
  ⟨7,2,88,244,18750515571917916070036673522192357570817511173600738594126870411504898265728988508438389590956054948417634090284565839285008697880767217234053214683150255662541397184903438858243851588330041995435320990776696240511575106248584638338989233221922870903291268444816049746548459243156902426644770428125955111480102734505191204201341901278330354831412476684132337208428311059665157425780615468895685370029817193600,239,118603800891501608848318669677247660715887935748847938145591625356789806062346745104468644297376617103013973798060715330510387281071031329440161259410888895882437708372668654633519754337418828690056837930988762123892662345345703084282372891,[122, 122, 121],[10808936312664858816635874429843274901947206286982940569498708124428854440728440104646392965213793437308930004914815334089597135828392641605010273313476376884995137453560181089846054447548217436365667143145984552301956452865048022664457910331047680585551519439182877890035155552230828291438776663433070414543294458626840483779594181105707491616965524610742219216906272940917994657536455958421894866321871044970203384084483276800, 706087999416316667971144512734565455242759193568345107164703108427434606337024608030101054677479614671152062614469064559490804655569736585948071838196285447341629809746422250156520978792295464938115986408982411537735099676320404924449504862168490128529253566009255032599205363937682306962201739161565070651238843144644078584000351517860198561357019415133210907677341094375432425597813979332769030083345595200027863849893888, 33228139663916039660378476530707043169680475186395342389055050585534600786694617243071716526702947084954237594623409486227608138259351265474245369967401207891952818616094450752552787982526598725540406989697850394957815859815451743998715504791526004062610463489331850924916839481860087764166164188744550306650862983695961758707198290698701561027074237054321280191124632083061522073149925849907011867618806152428469092352],[(91, 19176133053177653747870707740695357419245146254851762498996958418517344410548828886358930650757791226453923157), (91, 19763268698871112054843077889892691676089066892078842466673781161400396666827480997224855400353983402211906907), (91, 19176133053177653747870707740695357419245146254851762498996958418517344410548828886358930650757791226453923163), (91, 19763268698871112054843077889892691676089066892078842466673781161400396666827480997224855400353983402211906899), (91, 19763268698871112054843077889892691676089066892078842466673781161400396666827480997224855400353983402211906897)]⟩,
  ⟨7,3,88,245,3869955819032498567324625480629758692503309176452572300390397297782749516095017391015308919169564843393947850677563221521923652900090822023234974191091057724327502368490935206350182861387145311303429051494501057973446374376722166183498647058926656235385223878452777982292025297985287787539342366807476336933669063755099895348747564319031355909221997548655483584783457838806106099666938288735566785952457962131600,239,1856443128282734296411700285738172293995293848387625048850449066296984428005908433506797469373057185857510621980428402396349783761711322609219688444590085854299368484667639518850554416052714314042087917432598139172179043754734569220085574615,[123, 123, 123],[2230877642820485529575613733334832821085352189424024042479065273815249828474786353081625339259319458787576838475137219148760089452072079364459067429974115748892067969946858837211682444305517782527156959921699072909161616834872101507547465744884256100196122737778778645022133525556271633440280923534287846573888137241277921470127111220669145736194595233185646518748424402540203206557280663921116012425273736949413856006541987020800, 135784050909363924232824519972174174726429869833959685109744928288896249968032475110874600675568453205651801533521036370256128539469742377444311938816168120276334662435291110995500952202458841513314807415986942646757171010546337190652691833330346210510062493169570692227573010028014780240558560374828836159972740495281560200499532016644905885486840533743100654839340239722221064819428389243871793131011938023168668534115926016, 6389927900599251953336965697029801584324949050290577519200032390522983852385326621593462527733024617084090671092817139548140846198757741400787396472240460819509671309961604681266133272585440806849734698183359889634073469768812603973359239581280969167097064578303255680201273901655777739947319744505985315556113286083171065967968113274300620031663530955406460083640721502996327704364221106362527147725000258506835833651200],[(91, 19763268698871112054843077889892691676089066892078842466673781161400396666827480965657384398576786392284239189), (91, 19176133053177653747870707740695357419245146254851762498996958418517344410548828853553519609695213941627131221), (91, 19763268698871112054843077889892691676089066892078842466673781161400396666827480964419444359291406117385114971), (91, 18882565230330924594384522666096690290823185936238222515158547047075818282409502800596437313467878403546387795), (91, 19763268698871112054843077889892691676089066892078842466673781161400396666827480965657384398576786392284239185)]⟩,
  ⟨7,3,89,246,476004565740997323780928934117460319177907028703666392948018867627278190479687139094882997057856475737455585633340276247196609306711171108857901825504200100092282791313910559323270789780292882699838174996161098554475802912680530107758249469112841197610907551716150671766244452673070948128500570353953338479321237056371421680919823039707177378509789551043400298017935037570075566526318082762679913897220180196183200,240,29117172729900364214763781553213057011114319396677479006621510017354630157220317674701217587619352864284011559528492153096303744227196672041750342228671676805539316699678101964302228714630996527389262934991002118392657828580016332989724265064,[123, 123, 123],[274397950066919720137800489200184436993498319299154957224925028679275728902398721429039916728896293430871951132441877955297491002604865761828465293886816237113724360297425515511076135406279292545047724766954380078748821446158414853043047398153413124323730912433969942978929268164603901398222542171285562939485973313726401753611214631120041086463856182778357508155985499049635349433510722599564177169811811487701495580880830831001600, 16701438261851762680637415956577423491350873989577041268498626179534238746067994438637575883094919744295171588623087473541503810354778312425650368474388678793989163479173291833707219616197551525603041143238689930293422934591129111666933303193833880576747511347444243498254934275003889406815901919175485887634876887673857047865511919408874293133360287698931045683156345805718663231820051772384244118530689212621872026170054148096, 785961131773707990260446780734665594871968733185741034861603984034327013843395174455995890911162027901343152544416508164421324082447202192296849766085576680799689571107982316630692179945954602916890174601932729887641845983290545827326188284720908087019934933078784335696736155098843249872511231649175559543658352243742596265618428467643039343301801328909633815214160473122851768816503375218673398614130514866479929820708864],[(92, 306818128850842459965931323851125718707922340077628199983951334696277510568781261646952793440840380866845316437), (92, 306818128850842459965931323851125718707922340077628199983951334696277510568781261686566874697972549663617291605), (92, 316212299181937792877489246238283066817425070273261479466780498582406346669239695460421670691511624475745031515), (92, 316212299181937792877489246238283066817425070273261479466780498582406346669239695420807589434379455678973056339), (92, 306818128850842459965931323851125718707922340077628199983951334696277510568781261646952793440840380866845316433)]⟩,
  ⟨7,2,89,247,117573127738026338973889446727012698836943036089805599058160660303937713048482723356436100273290549507151529651435048233057562498757659263887901750899537424722793849454181844051650711211420042959788253730419250592605182892182207387408422720989311819318079068168936266690966636664647827315848244474545763233945178171235224778956366399894211800614128929198620573763133327869119973123620596570696854238834273789537400000,240,457612289719545006841330948090987117036229922964645682524216009742602134044161837307182616004561007385033403408028263429755900301888588142532674957891437489767094918645411074908207972940299769637016736583665156224195212514919000511041448943144,[124, 124, 124],[15410544998878588301985637561403008461955797626362999479751234067357723924690727515774792535020738905001365294472894642003320831837163915036315058293904169333266035435658522663537962019903247870825365992953512013673946532044106286682396782885511078781659259623038814347718379000908720021942861099767662278599662393260143382227368856766934129130095107007921595844281411550461293117259198833714378078792485934142246092800000, 101026876305068338164105588110606150224345305821995591979931265588824003193875191908792493955577699351609462621896569227985918897575261517267519972426106718292345840500091723479275756135601317667894844921795110768259419006486330586189336143884528455009085031075491330935106402669209534586872533714225903798246186240066496948788896986743537440647998652856028899773010021944125250653478998756232542590803492935734058849140736, 1388947278320441201856280992400447650288175901141451552528696139666739042309518235448103637610383788418959817302113246891163539096011913941457546621629161753109828271669418173315508022945195264654658604693027139444211393971893731558027234321174136090414300868605566496471815293676254984705500650522591763026599078290047404802599549827069266475463173053356917800755249256498912582856897977851611544809308938929400721564479835340800, 65363147635987388144598793978288994681721431415100050943246075928918480840177425349445104524317227462926997430651409050064873343906592278547816986669419415479269273056533418039572700929669372492536770151721066153602704695684820564903374368634575362965797205071392372432166820881059731888238452802749768845047180820907937749831741145854730489158113905295459126517327268455503493360230872805338971600037127061637207579609268224],[(93, 4909090061613479359454901181618011499326757441242051199743221355140440169100500186648350304481937359845314876829), (93, 5059396786911004686039827939812529069078801124372183671468487977318501546707835127505396015464148582400622417309), (93, 4909090061613479359454901181618011499326757441242051199743221355140440169100500186648350304481937359845314878365), (93, 4909090061613479359454901181618011499326757441242051199743221355140440169100500186648350304481937359845314876893), (93, 5059396786911004686039827939812529069078801124372183671468487977318501546707835127505396015464148582400622417373)]⟩,
  ⟨7,2,90,248,4315602913599547151630141947062034376918998885006560170203821427340821720725640782751832660007189203841645991407259834534532602496931162874127211286773528997075771439868912490553890619670233116517023952096469030386249412698409966568381113943422225867985392611081288015492222661999205438044548047328148899656666094823675691144350214672217837793260437198495385166325010736281909741431580242189814780370106034356380080400,243,7206485544992543006656029974626210568262219958017295057726359094699606586351088721148760612248323705771559533660389313543025475726165141533313361719695407968885234681686340848128773453400843851282157948149530991927500041650463716716866554424531,[124, 124, 124],[2487775702216441266755506884638207083081251363358712535805744283003720617840327562595725901903515917944535990429989768849181041520668754541990216297200139583693897439568828446302696373791477118153530790214248332725823732587457542571206880476564449883411318579187118181642946187080752027194093544102960973367950298552147025263930288489137581911510045198342727748681778884514938272781879508007430945469984521618668201019465139848688435200, 162512620831739934594237525289596888143691052073967712455138049085047269949460260683537313459682779029836034963613603744998173627250019894043076017898912973680373749988165064886968838517361748484703021270577098073308666766011519484407499279899952305523269788687573861175248963763260999150396097784387516061192713614412342748587703876950757235436566363017384653236943525987048658417180302583414832930715859579746031210166414796128256, 7647760713409597998759395440387247262017395637301595432177303636524151868000972281186902095544067870597515963218944443686177857910936149406489315985586289391397231489769976276698910503082949335035460325114100343689965823800407510901683283994595326311584153596877784682854297414234600919090438819578041857588234827522851746075836547195996048670643179104523106360887143159058652988850680366471754092091458212574255127889858002944],[(93, 4833936698964716696162437802520752714450735599676984963880588044051409480296832716932880911619210786909560870229), (93, 4909090061613479359454901181618011499326757441242051199743221355140440169100500187123719279567523385406582789467), (93, 5059396786911004686039827939812529069078801124372183671468487977318501546707835127049834081007128641237748913499), (93, 4909090061613479359454901181618011499326757441242051199743221355140440169100500187123719279567523385406582789459), (93, 4909090061613479359454901181618011499326757441242051199743221355140440169100500187123719279567523385406582789457)]⟩]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem tested230_249 : batch 230 sheets230_249 = true := by decide +kernel

end SunTail
end
section

namespace SunTail

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
def sheets250_269 : List Sheet := [
  ⟨7,3,90,249,907546973009825310539452639285811022322363295577209419129942136886095207021238141588330258009529751645702657379427137310971324927910371857950713615193529381435245723936649918297507747474396711268600382025014292769672851041784551948226646728267129367982435372451247388376794877360460880714242958697620019898831723521730910638733123797570517494113314839584511968511857884340747791490448085684239611632339673183418262694400,243,113716423807805488556096909884085336760568189420785526867850129451010772082644402526072110337797898605944130963712239045036699759730109711697187909546525954010751720600780741904026483044763385352016215081328971547725899933825957937318327664038643,[125, 125, 125],[523165210811938669976689448105647246280744941087533747360341485204706349795211085485557501955896570781246445925455757416424509263129418827441819130067546629967367069270870315956463285079661651369928891038474654812916114467558423320060500336063333617183040006175112216285459826885136814312358066795402507088607302999126017764464133575077308611480369389668528592790239009187810584751893179712825677911001325111997402881440203218435126067200, 31842845279978737764564532800898819586645136892409659843230601183516722853582015720745331715677592320034964084667658215441916374295747847022558012980690134267868181165145244921146180374425527789473200262847218119303946198785023574527712198474907095558202269451180321875484480868988704187098777011942013627149005636115670361083905486139486573713320433222265215999795430758375772066994520847301558036166511973024139533243853459721027584, 1498507992111829238274636009021248280523731482910801556879890124731959644304720335851580573639985144262505545239116703550728545546325258569417827686070397900575922538442671892833601433169669585428180174912926682226287721651836194135809550180704061495371806164377865187531328953772933461982935147881711912504600330174810484904911856926897159664057395314863984715068703593856655485347770596634378745872483469085405206149838506295296],[(93, 4909090061613479359454901181618011499326757441242051199743221355140440169100500186628543263853371275446933099861), (93, 5059396786911004686039827939812529069078801124372183671468487977318501546707835127039930560692845599038555919701), (93, 4909090061613479359454901181618011499326757441242051199743221355140440169100500186628543263853371275446933099867), (93, 5059396786911004686039827939812529069078801124372183671468487977318501546707835127010219999749996472440976938323), (93, 4909090061613479359454901181618011499326757441242051199743221355140440169100500186628543263853371275446933099857)]⟩,
  ⟨7,3,91,250,113443371626228163817431579910726377790295411947151177391242767110761900877654767698541282251191218955712832172428392163871415615988796482243839201899191172679405715492080586975263290981778670607125146239798829258628819876656706816779069659895573825627515597451516968027825175881081778251344427995878546809912245611475043062251413807504066949593855976095747110242634414019788559264305692687912610788740887554850665109310000,244,1798014533008314627821961386501360035626836590590743232907301839068427729568503558896108571421414150260214541191513182213164742410807280575815775262838576147519649945613851671577967023990017254747965663222370074013553555762392161109336263716045692,[125, 125, 125],[65395651351492333747086181013205905785093117635941718420042685650588293724401385685694687744487071347655805740681969677053063657891177353430227391258443328745920883658858413174104410194472708223793887039121394967738617186939683081742896474944268970593243239132035326283223247143127860384318560343779467026583532456634449690244283207435502787225464878591136366808912146922667315965218572039225352099183424977722846886721584927706741473280000, 3980355659997342220570566600112352448330642111551207480403825147939590356697751965093166464459699040004370510583457276930239546786968480877819751622586266783483522645643132710114939511276763172797504932507267064793946120839197733465385430865283936954840241949410535027220580363680665407819944511356300033268219095816967527526189512065753444224172522678040631957498182969924241367119015194479801827140248391788165681861999428642659106816, 187313499013978654784329501127656035065466435363850194609986265591494955538090041981447571704998143032813193154889587943841068193290657321177228460758799737571990317305332908705296522363928110646150530713716761403405512587904663758330020229240127482027522362640909520003603832697904695493110232678875468042759149344083329530590526551704421437675474132719079890892491798468883860342452608482933962697838011444310539802495854256848896],[(94, 78545440985815669751278418905888183989228119059872819195891541682247042705608002986532061196739526432712197510485), (94, 80950348590576074976637247037000465105260817989954938743495807637096024747325362032321976321028472234242723124565), (94, 77342987183435467138599004840332043431211769594831759422089408704822551684749323463478647309566524856759846802779), (94, 80950348590576074976637247037000465105260817989954938743495807637096024747325362032638888971085529584616898925907), (94, 78545440985815669751278418905888183989228119059872819195891541682247042705608002986532061196739526432712197510481)]⟩,
  ⟨7,2,90,251,28474286278183269118175326557592320825364148398734945525201934544801237120291346692333861845048995957883920875279526433131725319613187917043203639676696984342530834588512205129088740712772925512559742893348014365067026743416110047754832987327476514715497418963414314711386717112662371061891227149035231675816384394623061788609928112794158620800993490619736672399547175354579402562999140280960120290058657289480041600268596000,244,28485907419076297363246700216878179542514335055742294768960068710964930952111100139019114967328559288797556003279104462619451789521132539628561512114494300436405739219412954979582987263400063275282357612354376498224701738792342080684616391788471753,[126, 126, 126],[3732181651054037449857476402556740675222129658918986779879267964656187751830827393657583939754261998191761276964638088643441501092339766662686787459704027131744201551185471750679919422704572892782230620516910938858065329313036376179321469314987001736789677698372641057850879785390882299824206924878345886212605135372033954756680497600155958745627818802510125124753447368075431452737423314906004886658568328246728012630405414912000, 24467055125988056009308936211383498408626509415704497199720681151139156580504271774042035558952396198132929242072915510697081287570780544574848081682054569672894125405979020951960547303773896557035878075603820751540709969376115551905410912794793148389709538816476212824835473112933825064148450006884930777731803192195664338481695451616899499075050489460757798513108387355372866886063517762251914237761677132680214372173720504500224, 336380286797528361864910859758137863569522734376078374753277547627997153195547498264425238332169083520536707283563506292621966366101388361530226424432653799079493233960315678139466510089532212198963172321900850129684670073916702365399264903633625260623167516504506658273380709349353691621967653228750808340531177239400706679809078935104141067369155255386515428907675899470635061336120892982032890411597860201576739931995006676018839683072, 15829884035893606115140960096290200029625017500297810075120003935490720019367214514295507152203046796921213348120844355102517511593170179415720053668176670686150544899942854635099154815810680254260680024748624692569056037210723086227065083442760380646464068504708615099195786733429351549526235816446858465791572456994720239806165683991027688267088723858996382485761017777692629135287599024081887763667151075148201618011259339729272832],[(94, 78545440985815669751278418905888183989228119059872819195891541682247042705608002986016459170377165548216708060573), (94, 80950348590576074976637247037000465105260817989954938743495807637096024747325362032120811064644597939571611227549), (94, 80950348590576074976637247037000465105260817989954938743495807637096024747325362032122049004683883319846510353309), (94, 78545440985815669751278418905888183989228119059872819195891541682247042705608002986016459170377165548216708060637), (94, 80950348590576074976637247037000465105260817989954938743495807637096024747325362032120811064644597939571611227613)]⟩,
  ⟨7,3,91,252,1793880035525545954445045573128316211997941349120301568087721876322477938578354841617033296238086745346687015142610165287298695135630838773721829299631910013579442579076268851222242900484569954775290108894914920843895488948908472494163972326024012094871945045471729717493443985571120994268101410761095570200483750755024721486738768615018651096671481010878995077391200540434905865531126988265568346784728049930518051509301595200,246,452199761405313970434049773210330799825443744789275277200114733026983768853739220788722026467137483417205134232893485455441604391090012846321107861570449643471551913154001246059565928790369975897991195414348385553601346207009528245628840443713623871,[126, 126, 126],[1034101434821148273542673780361824988179677469177146393376134988192752688663959111847890097303574059220481256177403986503240095622233187489792185737969764357459246933297527239768787574403602364574634833049645325298487378914594140397500341615298283309364655706195539986728369111267320949073388633010457381932492006335601757668248223103102473023206754941292111641763900294038780250779528517734178228245394931862255753763982677399707544859548057600, 62941364051537972533882369647576629265452443709959243887625687064368742310461551824018241302501220919589110883856209920097877953342332588120963732407956636647224943595554805945901761114306030857393657365343363520626636005416695500651284365736127678663184478392385693305276398163517124523627394033357926056172518280153001757087708958410580478113085829313684547509610720531162064248644429428237950299787878698340541082192060111323254279372800, 2961988359908044468104602401331624882490220742408563127367712817798309731923817833852630451371135635777875023358269054155958811340505164219775513649978900250225882887549226857127477616827815491860763086789148247769457263180971754926012337385286741867564458716705915533173475303816859745014159919121584119125094390986837543922394620084546157268718420933645394876615233181229008609469518601591455422890105681413880717477604926105950617600],[(94, 80950348590576074976637247037000465105260817989954938743495807637096024747325362032120192094624955249434165876053), (94, 78545440985815669751278418905888183989228119059872819195891541682247042705608002986015840200357522858079262709077), (94, 80950348590576074976637247037000465105260817989954938743495807637096024747325362032122667974703526009983964124507), (94, 80950348590576074976637247037000465105260817989954938743495807637096024747325362032120192094624955249434165876051), (94, 80950348590576074976637247037000465105260817989954938743495807637096024747325362032120192094624955249434165876049)]⟩,
  ⟨7,2,91,253,453851648987963126474596530001464001635479161327436296726193634709586918460323774929109423948235946572711814831080371817686569869314602209751622812806873233435598972506296013615995288090423761543925801336306508544648169673075036199583878877895027425591652778398626347832953336196705572511042073657564545148560020053590698096407725054000793820298038560521904217362604923613969705869406551020515939468585415278453747321979654428000,246,7192677521368575107213364347607454183255550939919194277734172204173125456330943907222417146777687277220297631041548766477006066372293516530391898960154233525049965925603447157654437721097389579963650025737586874791377432288958159933038401570626813502,[126, 126, 126],[59487243336150302913278316380351889622365524633509730284495652088654976576431557827508230415743181989178482993539366494887814085910803540836564705320222488452870828524345231096675734400588023273085442632752366687964124895389291144751858172283457034727149112970264752663160859681974592800167306678444300061712058948464239980892353338277992047614104510204727029578151352547930237287714855455361065218026427551377489568986517265186816000, 389980391653123624732375134273241581135097933576913980866347936868007016736657587806456004774142243002040759189400200325000778642590671099978503573930267786016259464845899594385377413740090498281942978591155079951826273321886262050101810297171959049683743224593797098124690911103341760738612817149340353797651397972006285150024134560798104076548290771124458887887496703003076587596799052409025165065679012884830661450974351341509410816, 5361565391265804559764814193684959407434622863220313215192490831642646624783831574836673873776443022233834577392718726798101521909290029094430278979032068903528042656093471311091105034029288521771092446817667167917282648498907735393320066250798992979010615532944754868454706764716056781957102605834970446651671433733827523129974748877500578321316227358124750541527941314680022186656629847568991994872256889801249377176641313044687602755567616, 252312521648108187869231762974769498272193153937246794787337742727786586388694032143356088498964362896127219555698138175979026617283539489707161935417067954066553535160189146721652777875889472405308895975833407903042520529650194374194462333623486118816294608062455228471682271501059157633147884715312237191662537999775409682488446842896632814642852715950095791541901359298249960547990317395962860410841418457731138659681567277253753044992],[(95, 1295205577449217199626195952592007441684173087839279019895932922193536395957205792513941642614588564695070140880285), (95, 1237487794934967474217584077445312694899388313517308150753430539277160826955989175407377776030284489049357306910109), (95, 1256727055773050716020454702494210943827649904957965107134264666915952683289728047776232398225052514264594918235037), (95, 1295205577449217199626195952592007441684173087839279019895932922193536395957205792513941642614588564695070140880349), (95, 1256727055773050716020454702494210943827649904957965107134264666915952683289728047776232398225052514264594918233565)]⟩,
  ⟨7,2,92,254,57639159421471317062273759310185928207705853488584409684226591608117538644461119415996896841425965214734400483547207220846194373402954480638456097226472900646321069508299593686439267494569729506628745573022137740154058697095047456074849234273654966054288418055853839195834984545684323595275230109481325191584502880659259433817974424879331246195240055541839128167694565855859171404144177369410952129781902056511983868236237712470400,247,114632416537844130285567269221102086645761965124937006059121900559858992448581633146742726838441200404123533832509162106673457480463276680263542837137134576420541282449662526894641168472189633699829584831523173656110321964789523869667702678223554829053,[126, 126, 126],[7554879903691088469986346180304689982040421628455735746130947815259182025206807844093545262799384112625667340179499544850752388910672049686243717575668256033514595222591844343668967669048243585892842939747157637877472781545642060162642638834716503710667691531416874411076483094371935662279914960909936255511363961573770452509389543817783705101302504559979938207196062135859173314283985616163432317554773466351138749577460149448920268800, 49527509739946700341011642052701680804157437564268075570026187982236891125555513651419912606316064861259176417053825441275098887609015229697269953889144008824064952035429248450173001876475041177684194432145258778402894547392685464830640602860113314979025071243091417393996918621234712664370249167552975196182053115566843427462323257806725441893301950508447226147047167907297013276740084961276278445429500829344213057409213783839206277120, 680918804690757179090131402597989844744197103628979778329446335618616121347546610004257581969608263823696991328875278303358893282479833694992645430337072750748061417323870856003046506407192489175438348598492885962539510860397906981633033188264759125125030752090741689006089347640769852859882345102468799024011210606576507755772172421447062937845327141122891831125107788512360537074508522410188995978583312213950935366289192351509032052103053312, 32043690249309739859392433897795726280568530550030342937991893326428896471364142082206223239368474087808156883573663548349336380395009515192809565797967630166452298965344021609860210092716249602367955716950963353013901883810025881854004206565963713611252429544452001157949963888467594971217586370747295210003492313142138842231757268170706548226343296193494111969821116933997211117074995054527310784556173132512503017279734866961984600932352],[(96, 20723289239187475194019135241472119066946769405428464318334926755096582335315292680223541650808502621146683585156509), (96, 20723289239187475194019135241472119066946769405428464318334926755096582335315292680223224738158445563796309409355165), (96, 20107632892368811456327275239907375101242398479327441714148234670655242932635648764420193740575925814259080022809501), (96, 20723289239187475194019135241472119066946769405428464318334926755096582335315292680223541650808502621146683585156573), (96, 20723289239187475194019135241472119066946769405428464318334926755096582335315292680223224738158445563796309409355229)]⟩,
  ⟨8,2,92,255,14697985652475185850879808624097411692964992639589024469477780860069972354337585451079208694563621129757272123304537841315779565217753392562806304792750589664811872724616396388574210728591239534461651059247843669295034205926243554944479853489775215403315700895095295464901467901961878411850292925205555048636879272690997450410724700382723034515593636356291382421179654465314377366078225015156378679295439051805508882273858908421791200,247,1830532896435619678004109634938352613556495666428202779495762412141156258742261985029396958011801705702568478974706208156178661789021736227860649701808124148948256391745176104570221465829830984362874192111987907344657375181294499761735079674082094757896,[128, 128, 128],[1926494375441227559846518275977695945420307515256212615263391692891091416427736000243854042013842948719545171745772383936941859172221372669992147981795405288546221781760920307443198948617910948260957527637733365421838723439164595233682863356611817033343395547721930567175565200845947327198041594292542511334933040030154417820234507928564273580027889104491824076708859670077686070126605109186576866252611787398251660217399234844661016166400, 808288958955930149565309998300091430723849381048854993302827387870106063169065982791172973735078178535749759126318431201609613845779128548659445647470830224008740017218205334626104265663402124873432218510028769758550720738214410456047632093078822286153602884862384389567335729850448169239762189011242420120654108267709346518994165887364841442642175034263611925039640379886115456413682409959356603756281473104557111421302664883352776772419584, 86817147598071540333991753831243705204885130712694921737004407791373555471812192775542841701125053637521366394431597983678258893516178796111562292367976775720377830708793534131718505144406406810886971775300581539394835395523064139140650639655028850962950094606653989620994481973230580231370333122115496227445326733000931701459751753086758103002300776310166569824365270266782422619660276231041465827436271645796064293542009027679800777030544392192, 4085570506786991832072535321968955100772487645128868724593966399119684300098928115481293463019480446195540002655642102414540388500363713187083219639240872846222668118081362754849174583377949185677302351341458069497208685088404266372732351028721763176089549245714244889151116579209616146645380081700706185378867783215806891460103048658887330315359782788000139758413778560016490709029316942405844121443421396339527818912361540217003056627187712],[(96, 20107632892368811456327275239907375101242398479327441714148234670655242932635648764419698564560211662149120373118269), (96, 20723289239187475194019135241472119066946769405428464318334926755096582335315292680223046474792788469036723935466909), (96, 20107632892368811456327275239907375101242398479327441714148234670655242932635648764419698564560211662149120373118365), (96, 20107632892368811456327275239907375101242398479327441714148234670655242932635648764419698564560211662149120373119901), (96, 20723289239187475194019135241472119066946769405428464318334926755096582335315292680223055140373063466698648229336541)]⟩,
  ⟨8,2,93,256,1407460687981385596661043269341755582003069838661050884971451752573921203473837234183848940511962156310752147826880228317454683670427157581595464226714378939262044521986822569866427661618341061253486630212770118840305459864639748347381662989129450245187209073360251615389618286255398993689748914857362093854621505041575099784482412727049225000993557687758818690143607771782887115568879491530217700379385340211785995967699740900866425200,255,29288526342969914848065754159013641816903930662851244471932198594258500139876191760470351328188827291241095663595299330498858588624347779645770395228929986383172102267922817673123543453277295749805987073791806517514518002900711996187761274785313516126347,[128, 128, 128],[184478687295096172925556263399162587644306369892981261594978124113368999981722793958945448330783903751962905519964845286025420298050228398534880687123907076326954699585856807877532406463639199580616999595248205016636517235378061095388009331311175302537177867663474899732348048016067656900902769768184164365712949908809331478951678800959796019330227593249923883354502957863126580011844172713848694424126795312239214063478340439358364083814400, 9675092229970728864315985337810114711793583752645982682369147200619198769848099411726511605158653902279642266450397007574393361598127215370023960236357533734125562733721760372168665004802383629733767353932607525584419649117907019804216212817548963369939571651083139427704194682123087358080636939442795611292704773706568780253342847230874833484975828706167582922151653206240287730198639326964459057121937946209114222842602848138436098421424128, 8488071883631830931759207949160461423556235746435870799607370501280621306115903640232495759523017281165504408240823015309315257599366509694787451579287531160896734026254456483784051963315205619852991251738909696541499648684779372911988920043375441733922789798523328462087930493041869443889896434707970343433796733077210885603954188155104904666928852774631865786830922557630439357552338322782049719068085497816315214526806803715793211390300585459712, 515908898237476259213622432382581463105564481591442257671782571746826733998299842869506880056862899690086152018479401103793727376852701802729536602689663718278012057210678671830180275737934711463225204304094502884510801597975181225186485422913666158813125736873675241754678090972345240760450342206697117919326358646216111353245874759089976646113549855871895952652697774147408329392741417871955583683596090055518495977593020985846910695919058944],[(97, 331572627826999603104306163863553905071148310486855429093358828081545317365044682883569218965659701090613144298542365), (97, 321722126277900983301236403838518001619878375669239067426371754730483886922170380230715652401938472180411487300965789), (97, 331572627826999603104306163863553905071148310486855429093358828081545317365044682883569218965659701090613144298544029), (97, 321722126277900983301236403838518001619878375669239067426371754730483886922170380230715652401938472180411487300967325), (97, 331572627826999603104306163863553905071148310486855429093358828081545317365044682883569218965659701090613144298542557)]⟩,
  ⟨8,2,93,257,157635597053915186826036846166276625184343821930037699116802596288279174789069770228591081337339761506804240556610585571554924571087841649138691993392010441197348986462524127824889795790212743654520295021083999995956909768991530384560782288536442022940911862277904093633047126393742109914789852637147130174678954244170885589518403187234611534111497050217023414739617699269924389104240807727662429006406347887728159239320147808042659148000,255,469530795862327396827076703779902410294431030418099369643548448593005884441860047044391496767463665155868035600713884918856591514101917299151627734570838911095304426695099209398652909136938138700678685928167297061261528709793766270677405412759306726877314,[129, 129, 129],[20661612977050771367662301500706209816162313428013901298637549900697327997952952923401890213047797220219845418236062672034847073381625580635906636957877592548618926353615962482263955313814764736285284109003522047470064077241257870565150856123048528830911199612489445360670752950680565830751335564856148646255519890691966315989356142557215002999062141366045693016751171078707529528671051150480169894727692830340305287816170413495767419846656000, 1083610329756721632803390357834732847720881380296350060425344486469350262222987134113369299777769237055319933842444464848332056498990248121442683546472043778222063026176837161681858655126572040458700687714192398289851247892191962072149268971574990705395803759446309451950158823124040942929032912594760369463029570707737439568404644813243952013881671332078401518522571020978054301529278175574478564517344812203250838142061895181544985296671604736, 950664050966765064357031290305971679438298403600817529556025496143429586284981207706039525066577935490536493722972177714643308851129049085816194576880203490020434210940499126182908587356640586313854949829472453980455396356269591235794080942728600925561513988572544767550783472367759702844431491237462678282659753098834029965902913711777678235438989375173112637881195516982203031044279056822234546706230491291817970157844848805563300313430935564451840, 57781796602597341031925712426849123867823221938241532859239648035644594207809582401384770566368644765289649026069692923624897466207502601905708099501242336447137350407596011244925170434423337111448422419111586202395562690267607806405879473832583729175469187574116504218914870435902880497070488295964724245231471949505329968703262382320421695045069337778298569247123632888604902030964243022053926382824030817680542631372965645840484812232178270208],[(97, 331572627826999603104306163863553905071148310486855429093358828081545317365044682883568713886123672655460985455858973), (97, 331572627826999603104306163863553905071148310486855429093358828081545317365044682883568713886123672655460985455859101), (97, 331572627826999603104306163863553905071148310486855429093358828081545317365044682883568713886123672655460985455860637), (97, 321722126277900983301236403838518001619878375669239067426371754730483886922170380230715127515361815179174930072296349), (97, 331572627826999603104306163863553905071148310486855429093358828081545317365044682883568713886123672655460985455859165)]⟩,
  ⟨8,2,93,258,23014797169871617276601379540276387276914198001785504071053179058088759519204186453374297875251605179993419121265145493447018987378824880774249031035233524414812952023528522662430581495327189786060101326179020615581838558805218654117739392086613839750245002368451487331662922434457855574822972695310023775853602668619437227698043623812891307639639085091596966711007793345578011929547779224256494442193368036893610889930907114040383904436800,256,7541781315570117021398600158695227198619858088682133551997258983825640669418283801719605398248411772791695207668563896953333078626243359885960443022209755151843032429458747033925248469762932549585215717517947658660088749878446424003132146827476430160667618,[129, 129, 129],[3016595494649412619678696019103106633159697760490029589601082285501809887701131126816675971104978394152097431062465150117087672713717334772842368995850128512098363247627930522410101177755525419638469601024936590125542743579717619432520337599576649203744112950437673347535722569329260045903196677119675436348683408981286876308837973860403289474942774161125797620745213489391601179629686518481747239527169135331719366565023857251501199122340249600, 158207108144481358389294992243870995767248681523267108822100295024525138284556121580551917767554308610076710340996891867856480248852576225730631797784918391620421201821818225605528481742466480394867752699079901064714764119110414458330388000100716455038871788028075672618518817464438529424065218815392965266123012076662625420755446106686451647751160089167365775346637573015979493364445531110131071614638729555937548341233517532677963016710314262528, 138796951441147699396126568384671865197991566925719359315179722436940719597607256325081770659720378581618328083553937946337923092264841166529164408224509709542983394797312872422684579189563409525325223483855687630497894325503202612863504212644705833924546273861759405120872008532224268093531708101805018221762863302205862612885628041937420694782364680332192147149173020603898196218429317201438746396418673563555105144214602112487634295218835281674240000, 8436142303979211790661154014319972084702190402983263797448988613204110754340199030602176502689822135732288757806175166849235030066295379878233382527181381121282053159509017641757854742197159170451816143128145907223241269692109613011028440863175485657724432076735359549342349246768837131333121748365873843583154421513278845698315944016958381927529132683876795959039065431347216656960282652920374117251711241020664049990763869583267368178658056339456],[(97, 331572627826999603104306163863553905071148310486855429093358828081545317365044682883568700268783240516277961565492509), (97, 331572627826999603104306163863553905071148310486855429093358828081545317365044682883568700268783240516277961565492637), (97, 331572627826999603104306163863553905071148310486855429093358828081545317365044682883568700887753260158968099015056285), (97, 321722126277900983301236403838518001619878375669239067426371754730483886922170380230715133705062011606076304567917469), (97, 331572627826999603104306163863553905071148310486855429093358828081545317365044682883568700268783240516277961565492701)]⟩,
  ⟨8,2,94,259,2600672080195492752255955888051231762291304374201761960029009233564029825670073069231295659903431385339256360702961440759513145573807211527490140506981388258873863578658723060854615833915733006368772482149338896612858407771748549625737278563989121785631002201704228839099608138971541062317387689326182765687168216437796181168911573755241360972290934477533860054268371672417135739902776563708500383805356862651193903874188625950233408484402800,256,121373483684359879961888795747206056703769527782842646227729455087214804979253864117973229314715396120978097366690219552025740078884174223561008782782507764428116202133637941655452195933853320310247995285494202868408794086452761202234308544512938970493384283,[130, 130, 130],[340875290895383626023692650158651049547045846935373343624922298261704517310227817330284384734862558539187009710058561963230907016650058829331187696531064521867115046981956149032336206583002956610767746780278147856840577223458625896544636575939182170686226720581776682398463837991277830120064639215361427464148512464934821058171577795246995665360117363839318105033064011847058815700536729758400562306135734701417287368597651580548993316867643801600, 17877403220326393497990334123557422521699101012129183296897333337771340626154841738602366707733636872938668268532648781067782268120341113507561393149695778253107595805865459493424444329884508454259983237029696461224315035944769931782929979706106148157884566549333640090961688609632189400406975188554678705418083316983009309273633580657256008262676577750138885508520232938867514841349531947380393126836516892919400884273700139230840929908961054818304, 15684055512849690031762302227467920767373047062606287602615308635374301314529619964734240084548402779722871073441594987936185309425927051817795578129369597178357123612096354583763116971122354618041126702457464352023319960655251924023987914432484189444122244029847935857364759736764842728904691462767746251237496089027948846105442794348045743236314584292435610081906759095256545371433709498101556775754967724822363093771758887757804638560414904602211647488, 953284080349650932344710403618156845571347515537108809111735713292064515240442490458045944803949901337748629632097793853963558397491377926240372225571496066704872007024518993518622969547903351949081500710448052225202783296541771494936225952723347587356149354974719386513526853701647254204410692953173997882286047287744066750546882390504348978944291529040004211677322317946620506908927795765873638195509481864213269661306004535322530790443839138037760],[(98, 5147554020446415732819782461416288025918054010707825078821948075687742190754726083691442178895073442829389669925999901), (98, 5147554020446415732819782461416288025918054010707825078821948075687742190754726083691442178895073442829389669926000029), (98, 5147554020446415732819782461416288025918054010707825078821948075687742190754726083691442178895073442829389669926001565), (98, 5305162045231993649668898621816862481138372967789686865493741249304725077840714926137099719283588190978641743150930845), (98, 5147554020446415732819782461416288025918054010707825078821948075687742190754726083691442178895073442829389669926000093)]⟩,
  ⟨8,2,94,260,382298795788737434581625515543531069056821743007659008124264357333912384373500741177000462005804413644870685023335331791648432399349660094541050654526264074054457946062832289945627660910189116375409624130474224927453613007191229981157287846813653767075862230884149647803908028274219835187013070206975757022810710622461340339916950804070156234134394825967573197988140064348334654877677525296841358133498118286617375668562863585099103542359771600,258,1957088618544436080007156666318860779498562376474976288509549312279238137392166149022571605627383270166826983671055309831260089194632080535420418762383884216903961618840117784344324904355406249383968356259627874658323561182519916007618558703511457094573713683,[130, 130, 130],[50108667761621393025482819573321704283415739499499881512863577844470564044603489147551804556024796105260490427378608608594943331447558647911684591390066484714465911906347553907753308770820307861557690254029517609691199964078568896090248032657559226558167414326447262636953833081958542237632177138168726424493845462707252801033594575791083517920463398629221754206701494514264919884126948595707590493273865360063512663629871655826109699504179983155200, 2627978273387979844204579116162941110689767848782989944643908000652387072044761735574547906036844620321984235474299370816963993413690143685611524793005279403206816583462222545533387358838412048667609465819525020861653713865119311118894442276125001177749727645084865400268411015412319961656099840690641529253864161526874615531800299391040692565969501674587609542005753156599604505062534973726226512937896959216647219849269581335003141218554688751796224, 2305556160388904434669058427437784352803837918203124277584450369400022293235854134815933292428615208619262047795914463226619240485611276617215949985017330785218497170978164123813172968034724302965876098985801495803276501660190619412064056959742765272162056358474260976941493368143244176566901465535810814078922676563523960046093621596439351657821172527529009165318295622894858222848650655080145871916902589846667535750865042348527353458403383465673597386752, 140132759811398687054672429331869056298988084783954994939425149853933483740345046097332753886180635496649048555918375696532643084431232555157334717159009921805616185032604292047237258841089447585377968324779075261766624942268859460975536063380877037836522077619534800609848130918349574922275093451743706839391078468352048700341081093437399719271423692015552355920833258677228923042193581363942887858691788359831225902613429258359333614537475076879548416],[(98, 5305162045231993649668898621816862481138372967789686865493741249304725077840714926137099252580193380390278106181096733), (98, 5305162045231993649668898621816862481138372967789686865493741249304725077840714926137099252580193380390278106181096861), (98, 5295311543682895029865828861791826577687103032972070503826754175953663647397840623484245656305911208630949851604540317), (98, 5147554020446415732819782461416288025918054010707825078821948075687742190754726083691442187560653717827051594219871133), (98, 5305162045231993649668898621816862481138372967789686865493741249304725077840714926137099252580193380390278106181096925)]⟩,
  ⟨8,2,95,261,43582062719916067542305308771962541872477678702873126926166136736066011818579084494178052668661703155515258092660227824247921293525861250777679774615994104442208205851162881053801542896047067275155007940033517325000223152159599339607259248406729408241285969221093424746142105626824784889830898830987670157741079431074046403781662451794733391704293205850013534186978425445173497051811799194966645983227682924323439103505441323325781641631496595600,258,31617734259086943157274061127565497471145124831669205402439610838813987796044556464469359826536420873132618356404033187953113889933293864571744291882073114795618577850480350255971813481745591450050907213328353494244560624687029388546618501490530164618570680570,[130, 130, 130],[5712388124824838804905041431358674288309394302942986492466447874269644301084797762820905719386826755999695908721161381379823539785021685861932043418467579257449113957323621145483875830470681201889117200716073182822429248999863004641002684207166836997001834557747157368326338068719178205079915571575215902915438763189737410236470060881639295117465119077172973952955636179949780605575076144082668222313618856256921810174665205130956851331923521778483200, 299589523166229702239322019242575286618633534761260853689405512074372126213102837855498461288200286716706202844070128273133895249160676380159713826402601851965577090514693370190806087088449554455029757415275745926256980843834044391927618367638352936488085971171989200776756475409395056696636801295417213038945418361397752014450465676967920010257837743151094767110195720782001297828879793676857990250916553588071084948468997185869388771518037710293958656, 262833402284335105552272660727907416219637522675156167644627342111602541428887371369016395336862133782595873448734248807834593415359685534362618298291975709514908677491510710114701655348194030502925874418952287681852880222233373624222021261576850767530413910413451345821012104510086604227494250909769459244573769546376594033414263725497940372007802441888307870605242881141809608547388372856714735714513733083952276651873557517612766178033251595962094467416064, 15975134618499450324232656943833072418084641665370869423094467083348417146399335255095933943024592446617991535374694829404721311625160511287936157756127131085840245093716889293385043678243398748732982839942763853184419365221082834582404533309997738801110124649065389345647266842387875922119615362094632963942850906155351640903409373086850988055270277782014438121167902966519842184131210802096170510967330259957845437067137237251167765238818100480149815296],[(99, 82360864327142651725116519382660608414688864171325201261151169211003875052075617339063074545408525028212884344707568925), (99, 82360864327142651725116519382660608414688864171325201261151169211003875052075617339063074545408525028212884344707569053), (99, 84882592723711898394702377949069799698213967484634989847899859988875601245451438818193587585721159629224508536087206813), (99, 82360864327142651725116519382660608414688864171325201261151169211003875052075617339063074545408525028212884344707570589), (99, 82360864327142651725116519382660608414688864171325201261151169211003875052075617339063074545408525028212884344707569117)]⟩,
  ⟨8,2,95,262,6450145282547577996261185698250456197126696448025222785072588236937769749149704505138351794961932067016258197713713717988692351441827465115096606643167127457446814465972106395962628121228149340956045198804438980386183071356600046454565923206592361154656672549510686444728771238653749574097638627709670308127896292688419749181661873618340644577321973059590445424963654715142648861323702678902018400753115974629018814338852285422662756041235507975200,259,511777738237703071581536824304293150011681175677084400192337998146210412823113214138501539877351500393173020149569703149993081086536756268960933347937450023890205800804262447164717157170584649184104200791035594178899433943816514274456357263295869918549097603901,[130, 130, 130],[845433442474076143125946131841083794669790356835562000885034285391907356560550068897494046469250359887954994490731884444213883888183209507565942425933201730102468865683895929531613593105615990417790756297695426037177787528852281288892864686534473961263159384409464693683489503792824264176125690211161906626939622875256553364738785098903144966038745652866638862740836150823177271551420357529045355823512417026574754033022046754919252759836820501325414400, 44339249428601995931419658847901142419557763144666606346032015787007074679539220002613772270653642434072518020922378984423816496875780104263637646307585074090905409396174618788239299326000039651104621482655063572961334413805108119837454209424394434639358525461474614408803751696996263585984773714531615487118369978195273272496415669207519613071635111320637039459493788396565097365872186740575797406569870168256724616123665857978863755496691636023077109760, 38899343538081595621736353787730297600506353355923112811404846632517176131475330962614426509855595799824189270412668823559519825473233459085667508147212405008206484268743585096975843620215093716030231134582590345344766970302367491716217555636757308885622685937539173302561991997038862148868430234879019624810137334989977082922420454381128150874509132357107495376417055698666429430810684812235044952679795716894486795965622018067448420846889209034034616050122752, 2364319923537918647986433227687294717876526966474888674617981128335565737667101617754198223567639682099462747235454834751898754120523755670614551347906815400704356273870099615420986381030709576994559919339074455924588163154258107922496618713626157047577886142996226544402322319709168253035470228129923892199354605209834540137653122189440783564449998130046860754499875658527775939390173902554695152763117668775362154124272307238764658172883588552160536690688],[(99, 84724984698926320477853261788669225242993648527553128061228066815258618358365449975747930481087538709529113227354002717), (99, 84882592723711898394702377949069799698213967484634989847899859988875601245451438818193587575817639314941466336894211485), (99, 82360864327142651725116519382660608414688864171325201261151169211003875052075617339063074505794443771080715547935595421), (99, 82360864327142651725116519382660608414688864171325201261151169211003875052075617339063074535505004713929842145514576797), (99, 84724984698926320477853261788669225242993648527553128061228066815258618358365449975747930481087538709529113227354002909)]⟩,
  ⟨8,2,95,263,741766707492971469570036355298802462669570091522900620283347647247843521152216018090910456420622187706869692737077077568699620415810158488236109763964219657606383663586792235535702231191200545075788249237697417016956348385199999056452125007900737234764222421194685238879858689356597560111716886051478469516226909737425142047370475388580220727909796507639774824983348952855738967142258110221779585100226120562142798011281904336688950448572110071189200,259,8299640186932733361650014125277257985535774812472555522860529796777097481554984646607684904294456912910701434157636301634470528611831804522968742047472772834429454316173156179640946493586741380847375967479510721217962019739381890805214608012973231394882625777436,[132, 132, 132],[97224845884518756459483805161724636387025891036089630101778942820069346004463257923211815343963791387114824366434166711084596647141069093370083378982318198961783919553648031896135562846693037844173717404083475843246502495544934276327292929035565430835016161190829783630460838131347955398962955688539385956430893513103788218432942950131986691248592847849360565860217513948707417901270055022989093778256838074321180820934741765218494113195243611250910822400, 5099013684289229532113260767508631378249142761636659729793681815505813588147010300300583811125168879918339572406073583208738897140714711990318329325372283520454122080560081160647519403585847413696998034406221729243760233313086437846819357712287784951347326456307795054422120268706801860616546306021220549008206655949719802083243717333426600350246303518450459382374531845504552928599259223740887683940333018596921339853376469530537156051827373004913121427456, 4473424506879383496499680685588984224058230635931157973311557362739475255119663060700659048633393516979781766097456914709344779929421847794851763436929426575943745690905512286152221999739897003487782705112959618029764893811797528264814486272163047166091534902132027262973598074408539546552009310570869789197118396705933975470039307856960449407788630434805632740312724303405625346726620119248602700492874158473473519273378824211454685545274746321553186732067782656, 271896791206860644518439821184038892555800601144612197581067829758590059831716686041732795710278563441438215932077305996468356723860231902120673405009283771081000971495061455773413432810497501670824316164311682556428298959423806125315547107072988270406482360998498296447432758258223400875133921622865047546028814319711500803994560090199664665794203710770510631099003792792868939961550595211191023164696927368297231249482335283532995423792261686481750595731456],[(99, 82360864327142651725116519382660608414688864171325201261151169211003875052075617339063074505175473751438025410486031645), (99, 81100000128858028390323590099456012772926312514670306967776823822068011955387706599497817985019156450932213314796213661), (99, 82360864327142651725116519382660608414688864171325201261151169211003875052075617339063074505175473751438025410486033309), (99, 84882592723711898394702377949069799698213967484634989847899859988875601245451438818193587544250168313164269326966545309), (99, 81100000128858028390323590099456012772926312514670306967776823822068011955387706599497817985019156450932213314796213725)]⟩,
  ⟨8,2,96,264,110523239416452748965935416939521566937765943636912192422218799439928684651680186695545658006672705968323584217824484557736243441955713614747180354830668728983351165874432043094819632386282065558415146413417213565755750103107590629053975016633396110826519695854820465267019605951925954606753679299382198129237535243327034528113155107527007134667673744249158874700363213023532857406109667580603515997461052159985649076302397040048827539266075655457886400,262,134853191246603013919411624219689431523128091961251505741331739670224062681862865798496675546141953694311374707591781908889646452039139341287243095650714074100746074745219921288135608100444550555121224100399688868041853617511262404167309854551570196199346086663642,[132, 132, 132],[14486502036793294712463086969096970821666857764377354885165062480190332554665025430558560486250604916680108830598690839951604900424019294912142423468365411645305804013493556752524198856134762896872590070699421016490737677514518118931362613380172495038253589575083028023478793791330838722216418253128623473195422219413361069668847466253779879155161333006225752024726007057420498685933606349124864048819215028713638995729107784833279923226683068312176086220800, 759753038959095200284875854358786075359122271483862299739258590510366224633904534744786987857650163107832596288504963898102095673966492086557431069480470244547664190003452092936480390713546591876954275666899212337337535558251808132431002105060006910072813097305250739874124703832152566020466698653198998030838020623778834076358504760249454353643288348188228941015079704317469431723227293290850744480966770263906086126842835936966895845537693313785828774772736, 666540251525028140978452422152758649384676364753742538023422047048181813012829796044398198246375634029987483148521080291692372209483855321432912752102484559815618107944921330636681077592120417575736961777249102605814289348788426109497914661683937780108004173471386072562948108420782160376743471152172755601441641076171176626965059383269002216427555745029476295820835111707835854794298175557399330738419146324499944670755226750789757147483997940596996392204709658624, 40512621889822236033247533356421794990814289570547217439579106634029918914925786220218186560831505952774294173879518593473785151855174553415980337346383281891069144752764156910238601466328587559216870723526898200787400319277931986353152671611419803408644092371363765223443445038406092692578327057033547079414829154565801851398805615436903660482047319733637001212468588174474412853510499246080023018424675586479847400185517215353462950331654962446902722947973120],[(100, 1317773829234282427601864310122569734635021826741203220178418707376062000833209877425009192043193498765876237771071903005), (100, 1358121483579390374315238047185116795171423479754159837566397759822009619927223021091097400678292132067779182633953088925), (100, 1358121483579390374315238047185116795171423479754159837566397759822009619927223021091097400688195652382062224833146084253), (100, 1317773829234282427601864310122569734635021826741203220178418707376062000833209877425009192033289978451593195571878910877), (100, 1317773829234282427601864310122569734635021826741203220178418707376062000833209877425009192043193498765876237771071903197)]⟩,
  ⟨8,2,96,265,12820695772308518880048508364984501764780849461881814320977380735031727419594901656683296328774033892325535769267640208697404239266862779310672921160357572562068735241434116998999077356061671903472978294531436935830655297703648503046107276830511173675157531170207411700291046037206718474441821648323264391381454148849833854680651149978034921411811007710694621381650575820914850904853280352898120336656238978962135002247521225602878266832223297306182986000,262,2195250907114973782549216767112651435412121161670032365105894978936393892982761458570976757987822830658106124519495517106420403698347080521555314977987550585864411414717403725061843354855071598656456849360867661590154071481893271209812810080696973409278212143644708,[133, 133, 133],[1680434236268022186645718088415248615313355500667773166679147247702078576341142949944793016405070170334892624349448137434386168449186238209808521122330387750855473265565252583292807067213715459732010211020824502053195651180612616591259372988728760555950247925541425866380547986188759003882038447089026910307149958198045423000702307529920993219288892402656165413735704273998951337800929162415062428766206555450524959014587102082220460190233172024516016340992000, 88131352519255043233045599105619184741658183492128026769753996499202482057532926030395290591487418920508581169466575812179843098180113082040662004059734548367529046040400442780631725317636088643563557289901372092316125316719452977692681072494660732870322861754387712531302491055430945965439557993299029764636187308312343823442722812324665662307391847391544859598738088428933478612453339939207371424153419348596033701968614214196863059400705155088573660588408832, 77318669176903264353500480969720003328622458311434134410716957457589090309488256341150190996579573547478548045228445313836315176300127217286217879243888208938611700521610874353855004996180695472151008958564585383206318148694274970626661235583538888449511581868662556137387363217258034992218736793429757330591347705558416879400705247186776851406248035706288928608034106681882774491380536270297060304939921682489089849103073957924721330565514748027622690999152018456576, 4699464139219379379856713869344928218934457590183477222991176369547470594131391201545309641056454690521818124170024156842959077615200248196253719132180460699364020791320642201587677769820283601685733362367736059132901681907608150253808381454185341634523140196049724442515985719453913850360418530524339420356130719509546289244742192996311365070257559925480755631802485819130797141425209580208001847448618828086060898961820719536260093599935722994570598942542659584],[(100, 1358121483579390374315238047185116795171423479754159837566397759822009619927223021091097400696861232657059886757439952157), (100, 1358121483579390374315238047185116795171423479754159837566397759822009619927223021091097400696861232657059886757439952285), (100, 1317773829234282427601864310122569734635021826741203220178418707376062000833209877425009192049383198962303139145567525789), (100, 1317773829234282427601864310122569734635021826741203220178418707376062000833209877425009192051859079040873899695365774237), (100, 1358121483579390374315238047185116795171423479754159837566397759822009619927223021091097400696861232657059886757439952349)]⟩,
  ⟨8,2,97,266,1923104365846277832007276254747675264717127419282272148146607110254759112939235248502494449316105083848830365390146031304610635890029416896600938174053635884310310286215117549849861603392947152504603062081396127132241761665467801998707998706931100814536779937544475634274956231145653558435609817298978107265712814365259469754291252861880005334546854089113876396277547678634102517440425235998298318190848732150532360049444107589678429363541160614419303213600,263,35803458785713771545699528993371415807219357678498575646400245603116598744601788616279062041431017255494010736724882875555778945409183181923417860990593113563259115226578070082540495622717732916851901235199782513516142211811138393747193757014660666826417780811613928,[133, 133, 133],[252065135440203327996857713262287292297003325100165975001872087155311786451171442491718952460760525550233893652417220615157925267377935731471278168349558162628320989834787887493921060079920369173083332553132753175477192185016195743574654806514873245962964819973829510335687063128723103211272249973011658475531510004483289219634463095112336059209725259168334007012890729333929085165951416532768957161910925020434577496400738069994331093538067004053166910812979200, 13219702877888256484956839865842877711248727523819204015463099474880372308629938904559293588723112838076287175419986371826976464727016962306099300608960182255129356906060066417094758797533339720012155315462634532736934432648224555258409552976759549493781099905413644997886993733357872352796045273872672895208413123922708740635374658611781414833841673003245788639242002911034232174644519873472748380732229819253521503524422831430176442498488123541636000853451079680, 11597800376535489653025072145458000499293368746715120161607543618638363546423238451172528649486936032121782206784266797075447276445019082592932681886583231340791755078241631153078250749328780857731433083255286058523035942381003173727227277352962193220745808374185043430443383280604830055437860243773693388558250157550704565888201736139546927243230504859642692224706418974677021146860277245319779443271893865276956040213690824060039367603691277893564489706302958286667776, 704919620882906906978507080401739232840168638527521583448676455432120589119708680231796446158468203578272718625503623526443861642280037229438057869827069104904603118698096330238151665467066395115340360057343092455042761973916121458230403998001297194867226073329161823731322568305482735067778794953605958841253692057821715652757980847672461853654544702487830962348768530265630207658001888534942594564121543028007800884395753240984080005866754641878071436667233763328],[(101, 21729943737270245989043808754961868722742775676066557401062364157152153918835568337457558411625148697598544213680370308381), (101, 21729943737270245989043808754961868722742775676066557401062364157152153918835568337457558411625148697598544213680370308509), (101, 20761600032987655267922839065460739269869136003755598583750866898449411060579252889471441403669728035724494498629326298013), (101, 21084381267748518841629828961961115754160349227859251522854699318016992013331358038800147073305114239739568420687183436701), (101, 21729943737270245989043808754961868722742775676066557401062364157152153918835568337457558411625148697598544213680370308573)]⟩,
  ⟨8,2,97,267,225003210804014506344851321805478005971903908056025841333153031899806816213890524074791850569984294810313152750647085662639444399133441776902309766364275398464306303487168753332433807596774609027111621193115796553213929055685920117939139601012254653668012032666936879456889801371837716875457523459039439921883761471661854727564335521917626843546841375116231880463288057286546712873409551264506759285393880736220474248386309839473832977872947385947417050800800,263,585033337077829559881437323489629555446020048742623822642723075412150333184531644377690335312655303067827605042199425972632742872351980641755380394699549446118976452166106371654915459170559686699376193307002435292948601962494136095663699587302580966894934222484939566,[134, 134, 133],[29491620846503789375632352451687613198749389036719419075219034197171479014787058771531117437908981489377365557332814811973477256283218480582139545696898305027513555810670182836788764029324441554401574413024073685822856109186864921698518905783878241965573673145720750664173460045409513226299968514823217469441148383613662622851312585528787185637371592719234745036084092244662250749743536703341429953055146735857890000684490403279514236075762959770899847682562457600, 1546705236712926008739950264303616692216101120286846869809182638561003560109702851833437349880604202054925599524138405503756246373060984589813618171248341323850134758009027770800086779310024489203954530035167808157879879938916756968977380769408006134327653843852396859416830887912898414531685928767168998141241277583630756763111092833878518724336415413290467550163898102869866569410365253993425058741534968374826087615924106169435215249248720655846424790111837224960, 1356942644054652289403933441018586058417324143365669058908082603380688534931518898787185851989971515758248518193759215257827331344067232663373123780730238066872635344154270844910155337670259953037439696946665468157140307425862805140971063193142148792283817347772435485417190598812921886384476309297813637862921005814803498087526138356141882253033038545214658443603068427098316990665338828604562061100124929734919584115945878914894207918588884669233610930459681272755126272, 82475595643300108116485328407003490242299730707720025263495145285558108927005915587120184200540779818657908079183923952593931812146764355844252770769767085273838564887677270637863744859573381458537121108038343894475892659557199161360707519558781762267669345611687955602875309778817945897442458384366394070413492819967973019529443102499918852922902779029954120945845131603375166150814682128529416351269751074101196521920105060769513887239711372503902958613446394904576],[(101, 21729943737270245989043808754961868722742775676066557401062364157152153918835568337457558411138638262159389765645014488349), (101, 21729943737270245989043808754961868722742775676066557401062364157152153918835568337457558411138638262159389765645014488477), (101, 21084381267748518841629828961961115754160349227859251522854699318016992013331358038800147072838410844928980057050213604253), (101, 21729943737270245989043808754961868722742775676066557401062364157152153918835568337457558411129972681884392103720720620445), (101, 21729943737270245989043808754961868722742775676066557401062364157152153918835568337457558411138638262159389765645014488541)]⟩,
  ⟨8,2,98,268,33975484831406190458072549592627178901757490116459902041306107816870829248297469135293569436067628516357286065347709935058556104269149708312248774721005585168110251826562481753197504947108590541727401978319383330451179378464757063238849282907089272508799345101986311953325323830541926616439656792029146810569383991754239911750235686677767290686030685672193610491629034997091421435360112332379844113104516165048655856651601874056372277016969550438529340680645600,265,9577408494575603095993401700118305675184666581752037409122105414911978703700596621433095172001261971579575463082067641512849644874699910142768064387319849976754147287641475672465289253080905827321352630301410446149844560927704792835575209828129986624595882029262938948,[134, 134, 133],[4453234747822072195720485220204829593011157744544632280358074163772893331232845874501198733124256204895982199157255036607995065698765990567903071400231644059154546927411197608355103368427417179485294032102278211888896983494132637792842453209198005126273347761207549880346256845116791405469978695044844330754950298567211733712926891924228314324799414032425760914358800875138766790375520643629690927592835142785257420443038760836316827093168232915078917741693580083200, 233552490743651827319732489909846120524631269163313877341186578422711537576565130626849039831971234510293765528144899231067193202332208673061856343858499539901370348459363193390813103675783620578383666523571466784851754729730695062733453115811460038376640620101230785017903560020465782289437038859202079113601490690541603857722772718586929263436343148230677550642940440263359651387684155650540512668633197757342053702108665357049343454207645096288902011139268695556096, 204898339252252495699993949593806494821015945648216027895120473110483968774659353716865063650485698879495526247257641503931927032954152132169341690890265948097767936967294897581433455988182865748147408337958465348412565318328019891696390533858877638458733637078181720524614462940165378221298326691591240797475911286200801760010365606007817738280182694559285959623501299985082794712816501694673810490001893411979055587881453539246485250856587401285972118962233632230188515328, 12453814942138316325589284589457527026587259336865723814787766938119274447977893253655147814281657752617344119956772516841683703634161417732482168386234829876349623298039267866317425473793976776533216286735915309507856170108108463604520219006520777336523034159796790102810522016963813783610598764589414095394919088967704383946145054895712410600066398733344889879883931357176750033721315858557025333256899172324465343177815092568929499098454688133850131870129306583695360],[(102, 337350100283976301466077263391377852066565587645748024365675189088271872213301728620802353164959011584406660971640607298845), (102, 332185600527802484286765425047371828317906176060089577340013870375190576969268046231543062458398735921534854627695112312221), (102, 337350100283976301466077263391377852066565587645748024365675189088271872213301728620802353164959011584406660971640607300509), (102, 347679099796323935824700940079389899563884410817064918416997826514434462701369093399320934578554931885235859685092860976029), (102, 332185600527802484286765425047371828317906176060089577340013870375190576969268046231543062458398735921534854627695112312285)]⟩]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem tested250_269 : batch 250 sheets250_269 = true := by decide +kernel

end SunTail
end
section

namespace SunTail

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
def sheets270_289 : List Sheet := [
  ⟨8,2,98,269,4009107210105930474052560851930007110407383833742268440874120722390757851299101357964641193455980164930159755711029772336909620303759665580845355417078659049837009715534372846877305583758759784706789140292516599733956747386754072881332691366695780762106758703816654631237885498890090294733302123589848607257763819432843125483449506133133593326727003932807158707533020779719418303028981879770490119197404873224813043041892874187758497439629464973442828314766520000,265,157081178643272343761045273848462042005283207882634888814545268631869521330838548389426652510516029795466788928537354306247940993707144296394297956859990765998219042211970532585173960029611105648213899710879674543804351033054666134211838351699516122479219253020659917413,[135, 135, 135],[525481700243004519095017255984169891975316613856266609082252751325201413085475813191141450508662232177725899500556094319743417752454386887012562425227333998980236537434521317785902197474428162501088266196420735760329178793476629840702038522815549376050857076826656555825612128110521915111283375943168636650489619340701614143366693667882086344520761859480899906113768099639383595814614712945277680903442251543322695177586982805537881776407113232999098392873077309440000, 27559193907750915623728433809361842221906489761271037526260016253879961434034685413968186700172605672214664332321098109265928797875200623421299048575302945708361701118204856820115946233742096717086524178496022198134549504969017616229392442886715624126815756551625931532160144388485246661918267706315220687841299370288269033690524676871255130181268125178409295972368682920908005229918845892751054814090902206420611516611988240351897103151901866867660781270270482059362304, 24178004031765794492599286052069166388879881586489491291624215827037108315409803738590077510757312467780472097176401697463967389888589951595982319525051381875536616562140797914609147806605253104492929518129275636710091169935231668223122676719501478567877733272066980871836545547671797816699102954407387352173585593907490316233010391421482226203278280384120861897154181877582653216581911071866513582813911460844588545667425895466946970666426390717776986595641167114183202832384, 1469550163172321326419535581555988189137296601750155410144956498698074384861391403931307442085235614808846606154899156987318677028831047292432895869575709925409255549168633608225456205907669502712720218179786371084755476183396218142767818848209982561954225615261214221440547339601826575176652231606602316742948206366015842924161610532460516914550071710319380925598160070495628144019281327336102297495258237157881377482932001780309549723618273141014874968459121937237409792],[(102, 337350100283976301466077263391377852066565587645748024365675189088271872213301728620802353164949108064092377929441414305053), (102, 337350100283976301466077263391377852066565587645748024365675189088271872213301728620802353164949108064092377929441414305181), (102, 337350100283976301466077263391377852066565587645748024365675189088271872213301728620802353164949108064092377929441414306717), (102, 347679099796323935824700940079389899563884410817064918416997826514434462701369093399320934578049852349207424532934018292637), (102, 337350100283976301466077263391377852066565587645748024365675189088271872213301728620802353164949108064092377929441414305245)]⟩,
  ⟨8,2,98,270,609384295936101432055989249493361080781922342728824803012866349803395193397463406410625461405308985069384282868076525395210262286171469168288494023395956175575225476761224672725350448731330283157833362206779644581155754890450883994437065866174578368763806629824054171131895604960516574361445783286155133023316018719589644437867587761641363231751118363693998586666740145196029193874871315692667193974587623776185626450031783982691794740212905942379159199260919434800,266,2581107147072570224539337099097661911842458932639465267674720029471070961915840505040918690491503202366322964430842825827243726669712665919484743267298500375804101775275532584967287260480157556018431537050736856742073008376245932933361323779618354076576513496730602072887,[135, 135, 135],[79873218436936686902442622909593823580248125306152524580502418201430614788992323605053500477316659291014336724084526336600999498373066806825909488634554767844995953690047240303457134016112922874063534451167021574541247105001178266918855097211234335950609662584298428318599820733384828434703421706882925595632077205614053875760180463093856761512082586166099782751582964311133938499567133090469274448637149023592202430058565990179378920189186007679521154565527232158105600, 4188997473978139174806721939023000017729786443713197703991522470589754137973272182923164378426236062176628978512806912608421177277030494760037455383446047747670978569967138236657623827528790423715291128194367738403597287350637979274002951065009165685706750037711733193252046936286098044411590464934602602301011373037069970231929566924871156147932013737981366327150881201259982229119423522900923791826091708074694765089883307244234776659345786010951583215113950613332819968, 3675056612828400762875091479914513291109742001146402676326880805709640463942290168265691781635111495102631758770813058014523043263065672642589312567807810045081565717445401283020590466603991210126472385553099307100443990098313711438305518798860759980463253954248439566242174498816444725916606056507793315556691354464881060096787120050201181605743389377410875364104230659570393346598803601036149753672966746808888214160358547485560145906069589768864153065678762479740629733605376, 223371624802192841615769408396510204748869083466023622342033387802107306498931493397558731196955813450944684135544671862072438908382319188449800172175507908662206843473632308450269343297965323039449001059708368277928557939352729002910350717155160823467899184372469126855727970994308260453380867748358136470309365884008570443507050466079552411934615289209051971816252403517168427776789758301804768885520520070644814448532413414712700292936211600817623001251952199771967455232],[(102, 347679099796323935824700940079389899563884410817064918416997826514434462701369093399320934578038091918834213420322476610845), (102, 347679099796323935824700940079389899563884410817064918416997826514434462701369093399320934578036853978794928040047577486749), (102, 347679099796323935824700940079389899563884410817064918416997826514434462701369093399320934578038091918834213420322476612509), (102, 337350100283976301466077263391377852066565587645748024365675189088271872213301728620802353164916302653051315352156587514781), (102, 347679099796323935824700940079389899563884410817064918416997826514434462701369093399320934578038091918834213420322476611037)]⟩,
  ⟨8,2,98,271,72516731216396070414662720689709968613048758784730151558531095626604028014298145362864429907231769223256729661301106522030021212054404831026330788784118784893451831734585736054316703399028288772920452131947287911357245874233845566424875534139556153637211284074413068175160647869105107207630029308443413653687152798374887719663266314537922389981120993584539679102214192348119541825503796314170056277443016275706883556558491299454493974867574450361265118432237239557600,266,42490386234598136689935356400797334058924266776779924719832440046547926352536767269151311690383306275352125788121446486236015505712723892029007857230159290923854517463982113733271593506708283978083003503003708661990331390495629840296500529998172754005324688284176355561315,[136, 136, 136],[9504912993995465741390672126241665006049526911432150425079787765970243159890086509001366556800682455630706070166058634055518940306394950012283229147512017373554518489115621596111398947917435866044229501838594921117416931227578606082441286010739904169536557426201469671854656437499344611918483201516295114416082491588593283191703642379114563499605490871112784819285418619452724586152433590490897616397011029289452641525234571602099434273842718357751741603150199463293747200, 498490699403398561801999910743737002109844586801870526774991174000180742418819389767856561032722091399018848443024022600402120095966628876444457190630079681972846449826089450162257235475925957840168553643161136964109343793958539955360813156209867445306296276795406143097524619308544372988708158686437193196520792388564380127441973357040374546663048535314698676309770482269889371381310729662621211738311871651339283222629459734727263543990522079300270596754202522427949318144, 437331736926579690782135886109827081642059298136421918482898815879447215209132530023617322014578267917213179293726753903728242148304815044468128195569129395364706320376002752679450265525874864008701432515932416316493659074081316179464006942129242583153364492957519623261983082458748307735788732504008918934776228509863905759840589040401940524043757535508892042414607849214666781522331875462630774175165617899961544252241812379851791894969431666100290215093084316893409760124076032, 26581223351460948152276559599184714365115420932456811058701973148450769473372847714309489012437741800662417412129815951586620230097495983425526220488885441130802614373362244705582051852457867971675116760519081279172352363798657069609244996643560967996192158819051612168322871891382102856430438972631640598993348582417578945445716191943458095908916814311979256047829332268211995666248644163665225993492677966952648017902365951453210751380066384722355989047536213912463001780224],[(102, 347679099796323935824700940079389899563884410817064918416997826514434462701369093399320934578037240835057204721383483462941), (102, 337350100283976301466077263391377852066565587645748024365675189088271872213301728620802353164916689509313592033492493489565), (102, 347679099796323935824700940079389899563884410817064918416997826514434462701369093399320934578037240835057204721383483464605), (102, 347679099796323935824700940079389899563884410817064918416997826514434462701369093399320934578037395577562115393917845855133), (102, 347679099796323935824700940079389899563884410817064918416997826514434462701369093399320934578037240835057204721383483463133)]⟩,
  ⟨8,2,99,272,11095059876108598773443396265525625197796460094063713188455257630870416286187616240518257775806460691158279638179069297870593245444323939147028610683970174088698130255391617616310455620051327848533087547669250503150714595182934299897840651421983676263481329258856486306494445163192187371152599616910133478202505511790151695334925205028846839305920504955622570069887328411933864108490534284888298089658607519248783625761450943059665452063332828719103276568265659548822000,270,700769402074155129298309195208135672059538836986000471580223101920141117763968253450298406682879473955570154703639230412979233502283449818920275027349640021377153366079350452027989004910147837506697107557857362472178267234874886174622143796093981730198816450162824003067753,[136, 136, 136],[1454251688081306258432772835314974745925577617449119015037207528193447203463183235877209083190504415711498028735406971010494397866878427351879334059569338658153841328834690104205044039031367643762928851048104001948970463419817564556209769863182244415207024788616837373164839916429926383111713536987645015254958802441358763010939316473541012921505612425543361504200271909608995436428071309788879007207733004762976567395804898008716470132845160525870304666355716528383197184000, 76269077008719979955705986343791761322806221780686190596573649622027653590079366634482053838006479984049883811782675457861524374682894218096001950166402191341845506823391685874825357027816669255479597617068296952406952857459318110399938762606843445898693643203259486305802615847592553972158497407188143181617301597948853947411106789700691279468463361011851584138339484529557558356074008769465408623852424936096696799657066097870712697364068854212096900299526439183835727921152, 66911755749766692689666790574803543491235072614872553527883518829555423926997277093613450268230474991333616431940193347270421048690636701803623613922076797490800067017528421159955890625458852180720144734158809299984543468788610371482199212721443807894197754449115976445212454060107308530830876887894000793367860681215554453960946059508133563589640983519924835011022229307939304373100210519746534325255848237362162482260593779243615955427449369706092825061164854273504145284815388672, 4066927172773525067298313618675261297862659402665892091981401891712967729426045700289351818902974495501349864055861840592752895204916885464105511734799472493012799999124423439954053933426053677338863523374289342271409650533251965834742961714307200424727854252962214445908345196746066791759423629542176061566976125182736285960694366871505369153554921207620568806381379113194318932972847608591148438065813233964384962838500134117092395488141456171656415773925259685856743325171712],[(103, 5397601604543620823457236214262045633065049402331968389850803025412349955412827657932837650638669508029096043296429761451293), (103, 5397601604543620823457236214262045633065049402331968389850803025412349955412827657932837650638669508029096043296429761451421), (103, 5562865596741182973195215041270238393022150573073038694671965224230951403221905494389134953248598329240993846302685601029021), (103, 5562865596741182973195215041270238393022150573073038694671965224230951403221905494389134953248628039801936695429283180010397), (103, 5397601604543620823457236214262045633065049402331968389850803025412349955412827657932837650638669508029096043296429761451485)]⟩,
  ⟨8,2,99,273,1331407185133031852813207551863075023735575211287645582614630915704449954342513948862190933096775282938993556581488315744471189453318872697643433282076420890643775630646994113957254674406159337651821256158715841973137227803952581045728808374824990623815345402742975443055756836589961982356103109830656327547896738295635895035368644087064440213168534558261561244417455928566672798836102143172040607231278089151497253947102440646045547841315565661831493687956338950751530000,270,11578610757908727125833454168545532334053516288643105628006179660403033218965477528486012144162892811052620460817470929536665724869313922991713641829934730713958119808902459146708489562831082374221781467087353831527243764841961596924465474621824867311975658608314034302676985,[136, 136, 136],[174510202569756751011932740237796969511069314093894281804464903383213664415581988305265089982860529885379763448248836521259327744025411282225520087148320638978460959460162812504605284683764116704699515687235202839103042722719672702825766371305061171044724952628327277272204160085519496951379146811723786164357921281885588034075838917779710307620426161620459355428284783469090937089045580109845706471018081701265048069354611100358482046656913822427577540667813258952904540160000, 9152289241046397594684718361255011358736746613682342871588837954643318430809523996137846460560777598085986057413921054943382924961947306171520234019968262961021460818807002304979042843338000281977582794557175298706351638825349287974063240164731505206135639000840314055146584375291777970715095843032274367851601095654332504322338491769855229449593669116484014338466766620862951066795527479256440636431370840568266797593809053355548559066667336961118535295459194733304698703446016, 8029410689972003122760014868976425218948208713784706423346022259546650871239673251233614032187656998960033971832823201672450525842876404216434833670649215698896008042103410539194706875055062236525144273992024411733558990977792108755921176718546341098375338681401925276824846878417921570780819997411791789039484534494878222643643774898581046070059009997537391962274253905439743061102847872063839147568870804127938547076571079383691502845669682155285589646502765479621938437567388057600, 488031260732823008075797634241031355743519128319907051037768227005556127531125484034722218268356939460161983686703420871130347424590026255692661408175936699161535999894930812794486472011126439751349915499362812693542000239067472863205058861467750782306006243938767823982638181776678684021796842432019700518548790512796579146770950834151194047379204067985561822038657205463759719715179262395123502281139958066647828272116852821947533248361490846412045733135393147222928433598169088],[(103, 5397601604543620823457236214262045633065049402331968389850803025412349955412827657932837650638670049627863230650300029818141), (103, 5397601604543620823457236214262045633065049402331968389850803025412349955412827657932837650638670049627863230650300029818269), (103, 5562865596741182973195215041270238393022150573073038694671965224230951403221905494389134953248598870839761033656555869395869), (103, 5397601604543620823457236214262045633065049402331968389850803025412349955412827657932837650638670049627863230650300029819805), (103, 5397601604543620823457236214262045633065049402331968389850803025412349955412827657932837650638670049627863230650300029818333)]⟩,
  ⟨8,2,100,274,205036706510486905333233962986913553655278582538297419722653161018485292968747148124777403696903393572605007713549200624648563175811106395437088725439768817159141447119637093549417219858548537906815039526459787324253337207460899367204751307749262033402927790964104271382823361523113887081942307688277859535432135281063769708363470573209255038383829429960121125000033026282859372290761675991598979444603641288203252858204408894308172376261477619914587749245993226104656946000,271,191660111188493679484688915775050527243228487351660720087106363873884517923690992263101775057159992846040508437613549385846463264206183326343362244159014768617303521576257921838442344032876319006529219505058351004147025390333085527223098101645256493672041639134559113892073150,[136, 136, 136],[26874571195742539655837641996620733304704674370459719397887595121014904319999626199010823857360521602348483571030320824273936472579913337462730093420841378402682987756865073125709213841299673960522060860812137244164533414456315001858261163409311273242188551417247075058689423641557583407604342153317955605028160835559590423214616814971683476391045291043732996096004328820946943644894714395570861433763088470927376758630568282594760769701344394597444845469170824131989595226112000, 1409452543121145229581446627633271749245458978507080802224681045015071038344666695405228354926359750105241852841743842461280970444139885150414116039075112495997304966096278354966772597874052042795113460766792754828398577024495086397073466393399986878361130686364199992834723165631496307779095844558135034035791892220897341529924077773674974638895281845264153034689292328432761602682314342692167073401966842214065751643416231568606147409688945458017081780303760507613692471464165376, 1236529246255688480905042289822369483718024141922844789195287427970184234170909680689976560956899177839845231662254773057557380979802966249330964385279979217629985238483925223035984858758479583872662133875879149603259657727989089588227185282500207102171375597580740279930666379933178329409258731274346258259574530302866020435567962946501859998301463578338113768512473255985456740437349043928138364169760407179059693296456199097705323847775376720914925086968320190787067514129722883702784, 75156814152854743243672835673118828784501945761265685859816306958855643639793324541347221613326968676864945487752326814154073503386864043376669856859094251670876543983819345170350916689713471688144305044816988625014447965006288438228276156297935178150743320911931263864385168851500594442912271295644139411150839554756824384608693436146920375502135591273341026434753481642634025390814248850348908628961660101469265678003232167387593346536921560798373840416003320802178457340393553920],[(104, 89005849547858927571123440660323814288354409169168619114751443587695222451550487910226159251977553460815272974758571297821981), (104, 89005849547858927571123440660323814288354409169168619114751443587695222451550487910226159251977553460815272974758571297822109), (104, 89005849547858927571123440660323814288354409169168619114751443587695222451550487910226159251977562126395547972420495591693213), (104, 86361625672697933175315779428192730129040790437311494237612848406597599286605242526925402410218692321424908126658477864606621), (104, 89005849547858927571123440660323814288354409169168619114751443587695222451550487910226159251977553460815272974758571297822173)]⟩,
  ⟨8,2,100,275,24809441487768915545321309521416539992288708487133987786441032483236720449218404923098065847325310622285205933339453275582476144273143873847887735778212026876256115101476088319479483602884373085573177701680932379723853137317026234651969729234231637706516644965167332940888272150889404771388296404290917812728049369823068018765851791177869430912487291023189112560418209830579093027721643769153828571837045783262136142090611872407809591601364350762362102773272556669392123128400,271,3178323380450152373674877844067845776759394553612594302132653368883775210611136019873145434628978662562108709649459042581442353287459581469393841611164242404494589160564079608398984504308323131738213258579802497144683956863365751397521718430223935462360297948645588094540927015,[138, 138, 138],[3251823114684847298356354681591108729869265598825626047144399009642803422719954770080309686740623113884166512094668819737146313182169513832990341303921806786724641518580673848210814874797260549072247547714723168875164878414417262628302976350189209217468549688874412663228107607361376062195406786303219179549890887001449171355677725973265702048561534208991443361519135598913662881329531292110530618567825264903734708416100679340236418790374028183124325534698380547770564362685644800, 170543757717658572779355041943625881658700536399356777069186406446823595639704670144032630946089529762734264193851004937814997423740926103200108040728088612015673900897649680950979484342760297170293546164398285527691105531183778588034942267994558270867492695590647813938314068626788685669044637601766783091374559195364094825516721710454498279012907095006772752993372335635728081458716519494042681352801693790597917614242616934412399121195544423022755920488150662274881326882446376960, 149620038796938306189510117068506707529880921172664219492629778784392292334680071363487163875784800518621273031132827539964443098556158916169046690618877485333228213856554951987354167909776029641648035684279123265769956827869727347274110210451159261243196069344046851115073103629536121098817427498929693029777659823209588628204335739753094902452961666586415122275190024982961736868619050854207815842477390473899895505938880534103487050092737094084060409814319685021520601909798142352556032, 9093974512495423932484413116447378282924735437113147989037773142021532880414992269503013815212563209900658404018031544512642893909810549248577052679950404452176061822042140765612460919455330073843396393469531196058875415262517205246257252541448712755886432644533379025551622488031625999395690059345587026919327625804449925017071442992548363059358165857145859502026548879140258872125957936346571658942912339818268809270300235802019078083902314343325890401717990291653643553799281836032],[(104, 89005849547858927571123440660323814288354409169168619114751443587695222451550487910226159251977552841845253332068433848259869), (104, 89005849547858927571123440660323814288354409169168619114751443587695222451550487910226159251977552841845253332068433848259997), (104, 86361625672697933175315779428192730129040790437311494237612848406597599286605242526925402410218689845544829555897928066358173), (104, 86361625672697933175315779428192730129040790437311494237612848406597599286605242526925402410218691702454888483968340415044509), (104, 89005849547858927571123440660323814288354409169168619114751443587695222451550487910226159251977552841845253332068433848260061)]⟩,
  ⟨8,2,101,276,3845463430604181909524802975819563698804749815505768106898360034901691669628852763080200206335423146454206919667615257715283802362337300446422599045622864165819697840728793689519319958447077828238536033205825357508879464895233267414509343342416354288578746992005638753530236492300049220636244452614931129891679569567402747338963277177180099025181117035922965955503421582445009041816217637332268564643651746880966308327927288599500130411142624138249878678216173006466246531864000,273,52802273672235357555351140411547120207460662746660446295047281326121387964744059806425408765417487155376274163471211340891557050126595416003583290973254898324592589156039803475668544054180568823090761142315675476421689174220093308528575681506233039110294053778784986902596435498,[138, 138, 138],[504032582776151331245234975646621853129736167817972037307381846494634530521592989362448001444796582652045809374673667059257678543236274644113502902107880051942319435380004446472676305593575385102881394944353941259403849222748014826554568650577196389312593525736163082702715157518752051447233832893144253057162224542338612899212594666167349939428539372132494993719744473654232225128935278160415105304972721767182015965158085571313681093249286031048688098111150228303543865424478208000, 26434282446237078780800031501262011657098583141900300445723892999257657324154223872325057796643877113223810950046905765361324600679843545996016746312853734862429454639135700547401820073127846061221538971729497354654521977162303056716613485182640158906842292975868424926380554227872066616233928034959268380565127678942624307748716872632797251624830950937960300822997098131725162536851714460244049568875393961054770005035691658131892929039040660475997777847160964598352313351839191924736, 23191106013525437459374068145618539667131542781762954021357615711580805311875411061340510400746644080386297319825588268694488680276204632006202237045926010226650373147766017558039896026015284594302827782982200281223891917318684229234146592599889711055055715123989991473534538781572239927416068223663616796023797977596813314444680601748766568495655649114944034843756520381293870650392701284475546424732967677474902940687566587224547059562939852920714569985748351457990228231665846121989668864, 1409566049436790709535084033049343633853333992752537938300854837013337596464323801772967141357947297534602052622794889399459648556020635133529443165392312690087289582416531818669931442515576161436450264331472106361866737107091068692902436545544561656524278757264493898782167500782382130559819331324193991017027013659397610026213902378628179088460115682160342478214717730390646860201095778748342838324509567874170529951559596070293588961052790497712512493344339064926446767292194985345024],[(105, 1360632219761878975638591180994035008790143697142126908784696813056780603266121917364400383829428178124155296958692699242321181), (105, 1424093592765742841137975050565181028613670546706697905836023097403123559224807806563618548031640825662483424747010543253542301), (105, 1381786010763166930805052470851083682064652646996983907801805574505561588585683880430806438563499067239278215743493446708059037), (105, 1424093592765742841137975050565181028613670546706697905836023097403123559224807806563618548031640805855442796180926144867556253), (105, 1424093592765742841137975050565181028613670546706697905836023097403123559224807806563618548031640825662483424747010543253542365)]⟩,
  ⟨8,2,101,277,469146538533710192962025963049986771254179477491703709041599924258006383694720037095784425172921623867413244199449061441264623888205150654463557083565989428230003136568912830121357034930543495044782190891456910521262710867900522340743585284135364873733646407741331608791438300994115757009443432276635647038943917388308820266287872699362023411716183339535218434249611339517102149042627527139528968387722115325226808909302864998984363179220995148245623049822714289859613531788038000,273,878804977838238041972859193510017075258561932052624623546401737270529363200009984729596346646442643797242773459464239639986903979916889934360918784776939386500054867061687647920499909899733917735868431135150972518102667258455183826277391662469162593043040080349820425430313363658,[138, 138, 138],[61491975098690462411918667028887866081827812473792588551500585272345412723634344702218656176265183083549588743710187381229436782274825506581847354057161366336962971116360542469666509282416196982509691324525040175842946038877457264245943210362190544730016501955471816627511400987900740502741769555363187528688457139920413689942884050450779132620463582679560150613965057493185612879315275237232340944515513099908128297360145121146878450626854276070850304386362807400479264838521716736000, 3224982458440923611257603843153965422166027143311836654378314945909434193546815312423657051190553007813304935905722503374081601282940912611514043050168155653216393465974555466783022048921597219466833491232452811270841318505020037827802604220787867749220839846473912431578574884077355097301284098575769732618539314278028354340666492581900016993769767409161054762033301862894856214515689723069189097422990290105296971907646023255027069574489053966532686898419232511041780650173942764404736, 2829314933650103370043636313765461839390048219375080390605629116812858248048800149483542268891090577807128273018721768780727618993696965104756672919602973247651345524027454142080867315173864720503019936579967227361615258882380234148029876761156028951809101360866720077375156626644176664165355229632276162191210637738867071095241079435061519431752060375821836138532170513119798048853510874962305727320757654736457817368896642336954965972944505820785392749350085328120027531273354276446157144064, 171967058031288466563280252032019923330106747115809628472704290115627186768647503816301991245669570299221450419980976506734077123834517486290592066177862148190649329054816881877731635986900291695129926648471550881316490568253729561408798023515984791409321880029368314011761893957465771755970860632979977542736722112293386261248278564260861428771358038668275481872603709255677613989412015373100923531220849683409880160492699423037226424808050737942264153895963676051042693064273416333295616],[(105, 1381786010763166930805052470851083682064652646996983907801805574505561588585683880430806438563499034433867174680916161881265437), (105, 1381786010763166930805052470851083682064652646996983907801805574505561588585683880430806438563499034433867174680916161881265565), (105, 1424093592765742841137975050565181028613670546706697905836023097403123559224807806563618548031640812664113012250517656812739485), (105, 1381786010763166930805052470851083682064652646996983907801805574505561588585683880430806438563499033814897155038226024431704989), (105, 1381786010763166930805052470851083682064652646996983907801805574505561588585683880430806438563499034433867174680916161881265629)]⟩,
  ⟨8,2,101,278,73186860011258790102076050235797936315651998488705778610489588184248995856376325786942370326975773323316466095114053584837281326560003502096314905036294350803880489304750401498931697449164785226978855554011197797373486445589920511004277048022841750743053477148470417910446033445382681048229302057057412496666945589646574491506725916069668232602134229228212317787354025932471055892894977893517650831454859441703755304588048451249922902861338166689317265288455008764993312094388715200,274,14652607159218046940185904974861492476628439177082569359020477001468281502928636798732539828692486513531907217352994597861988765772341263760996680179330965916449818905121375997329817584685918376868120195748967427838592273579286004133455830736368348300253985929042659325335670682520,[138, 138, 138],[9592748115395712136259312056506507108765138745911643814034091302485884384886957773546110363497368561033735844018789231471792138034872779026768187232917173148566223494152244625267975448056926729270572555175355717697337615396362061218352601238449913953393505356804314616357982495753198770353511079222629170763129892326155811750769579271083554583626937693400244917024066887020846237993530542459145529780451336742994615282964686602229894723841316184302192595888374908845203402835717678694400, 503097263516784083356186199532018605857900234356646518083017131561871734193303188738090499985726269218875570001292710526356729800138782367396190715826232281901757380692030652818151439631769166236776762944920064272577399137816888639569427076474914821422532624090531020084536444335532678148117559289319962656155954404198901471589656807866302683412752071602655610501031728159249503083501934723593599103466436303448219515992616598242428281547426774531392840880394156550959707272920609136312320, 441373129649416125726807264947412046944847522222512540934478142222805886695612823319432593947010130137912010590920595929793508563016726556342040975458063826633609901748282846164615301167122896398427892250424120717570463053693547990731395705310207149766210028997853679740298060246187863262002361530960503653920074606115991277801260135968936507413761707837579899063004625929883751868594649642650810471509776974625630127178943799926056162446212572425667533481049258512925096035404224779878293045248, 26826861052881000783871719316995108039496652550066302041741869258037841135909010595343110634324452966678546265517032335050516031318184727861332362323746495117741295332551433572926135213956445504437641756068803422366907553844584694476881363546324043010859654471099255086849131449651567411976388185873579842273264825605483449001057912723659119149621317345729182340634187962738340414135356415625535687000491730207794988563088791468777423635590231415998947267340107894067035333850806485956689920],[(105, 1381786010763166930805052470851083682064652646996983907801805574505561588585683880430806438563499034820723436957597497787241757), (105, 1381786010763166930805052470851083682064652646996983907801805574505561588585683880430806438563499034820723436957597497787241885), (105, 1424093592765742841137975050565181028613670546706697905836023097403123559224807806563618548031640813050969274527198992718715805), (105, 1424093592765742841137975050565181028613670546706697905836023097403123559224807806563618548031640813205711779437871527081106333), (105, 1381786010763166930805052470851083682064652646996983907801805574505561588585683880430806438563499034820723436957597497787241949)]⟩,
  ⟨8,2,102,279,9001983781384831182555354179003146166825195814110810769090219346662626490334288071793911550218020118767925329699028590934985603166880430757846733319464205148877300184484299384368598786247268582918308074385219911440494849476378586868122212638116927339703558370936154500422323205903244613573918656960619544930563059977412666248563553514656941057221501496621329006883338445360522347080855076549104635609055047329480153499999281118821658027236528799917114063832566220468801599250597250000,274,244746791890926860097497750165959996784533449812320573053666458125190912952436174678609722632608453632949188618247484848191987538621981697519015376501928694806671065932602424041552395044115288922875820369279499910338946350452452139517120476293890102465726897084578671213805222697212,[140, 140, 140],[1179908018193672592759895382950300374378112065747132189126193230205763779341095806146171574710176333007149508814311075471030432978289351820292487029648812297273645489780726088907960980111001987700268475925819544232328540910567894137978514654903261900269624802795343642679354747244150077990360666205142324993138761397359432990531722086273114578252136644165150835590212936710294385076581836593444242798550063163569622679551905774806192360945946302862735974574662119649286763216974282752000000, 61880963412564442252810902542438288520521728825867521724211107182110223305776292214785131498244331113921695110159003394741877765417070231189731458046626570673916157825119770296632627074707607447122915203484722831954131927908912860296542842848703722708122704126116870171762318114110611004462449280105799784531323517075342349925965859991993307458652390454551316550288248255638486572006135757832876037168515476542652682400058976358593648020929526972160903352852958285319828196372940616401682432, 54288894946878183464397293588531681774216245233369042534940811493405124063560377268290209055482246006963177302683233299364601553251057366430071039981341850675934017915038790078247682043556116257006080989285903627516034888969321513581066339549401496246596855906682779814853554004668165371097297515751522488456140451310215900182982962226923375558825249047005572133595793290116910578009131095520136124940937660883354117982459370032559213743612109213616509181779598850457737356761264256919018928078848, 3299703909504363096416221475990398288858088263658155151134249918738654459716808303227202608021907714901461190658594977211213471852136721526943880565820818899482179325903826329469914631316642797045796521482730902155639020043131181820387222191789849566752478731979033858438779213304260346781500399361642616480892254740430934542802284354263213611840484890565593004826275853616422307130037482925036343839364250409588830812899749606306077258032303690017980983426008378744095580045001133165681573888],[(106, 22785497484251885458207600809042896457818728747307166493376369558449976947596924905017896768506253041001949413855071030944027933), (106, 22785497484251885458207600809042896457818728747307166493376369558449976947596924905017896768506253041001949413855071030944028061), (106, 22108576172210670892880839533617338913034442351951742524828889192088985417370942086892903017015984559607455069892320514461490077), (106, 22108576172210670892880839533617338913034442351951742524828889192088985417370942086892903017015984589318016012741447112040471453), (106, 22785497484251885458207600809042896457818728747307166493376369558449976947596924905017896768506253041001949413855071030944028125)]⟩,
  ⟨8,2,102,280,1413311453677418495661190606103493948191555742815397290747164437426032358982483227271644113384229158646564276762747488776792739697200227628981937131155880208373736128964035003345870009440821167518172358421066782052046105482112969838194979583221842004835378663923836861282672605259556863589476378110157370828957373685389338807360580183587439881206270858793323704004985648340212144149838557734569413008638255507768645252631218632957538517584915478468275803990367001019587773393868311926800,277,4095397147951854658566344451214616088122117897947064078228252960315387432217927974764854842657091588540434362295535631956707351383878740409817959601766511751115542225350927803373774855720364924177199841180358061925489610019454499684570079020562439657528088955149689372399079672036560,[140, 140, 140],[185245558856406597063303575123197158777363594322299753692812337142304913356552041564948937229497684282122472883846838848951777977591428235785920463654863530671962341895573995958549873877427312068941887362966065257125787137751511182631892363932053275257782752237825145082042463716580637224399847831654546909293100883691351416158365965823172920109468334003758524531341478899248286158007639439385482101868233425914251870552879088659010488576890041593793846180625383557639408634281107380869529600, 9715311255772617433691311699162811297721911425661200910701143827591305059006877877721265645224359984885706132294963532974474809170480026296787838913320371595804836778543803936571322450729094369198283875015480195815457415060565810551347389534771961785606634483561226558976260325007865429848166155165902997957292461198460632529893303406039901162207199693718244769274964117430486300937250846910664976815010039853326192852555604957071792076964681310732133085222043163279014311984832469039824502784, 8523356506659874803910375093399474038551950501638939677985707404464604477978979231121562821710712623093218836521267628000242443860416006529521153277070670556121640812661090042284886080838310252349942597948288041253996578349094700460366199605118520852794807301969384280670327097044512003424882727757908086962767776279666921778610482984383279753810015904130459580553770021230787281620538143563528210849143386527022762301232795431023537644961847613501292061718329987046277186267423053736148670431100928, 518053513792185006137346771730492531350719857394330358728077237241968750175538903606670809459439511239529406933399411422160515080785465279730189248833868567218702154166900733726776597116712919136189317373512476313164973161311135598195836148807807908002517947650405145734495645767869272500182886183944422660592616995443555659368696951250960560708754157351322049340363186642277092254585590031480144393385103608985344666996797321673314376713539636336947774095917976837023703927406535838995289473024],[(106, 22108576172210670892880839533617338913034442351951742524828889192088985417370942086892903017015984560149053837079674384729855261), (106, 22108576172210670892880839533617338913034442351951742524828889192088985417370942086892903017015984560149053837079674384729855389), (106, 22785497484251885458207600809042896457818728747307166493376369558449976947596924905017896768506253011832987238193298303633415069), (106, 22785497484251885458207600809042896457818728747307166493376369558449976947596924905017896768506253010595047198907918028734290845), (106, 22108576172210670892880839533617338913034442351951742524828889192088985417370942086892903017015984560149053837079674384729855453)]⟩,
  ⟨8,2,102,281,175250620255999893461987635156833249575752912109109264052648390240828012513827920181683870059644415672173970318580688608322299722452828225993760204263329145838343279991540340414887881170661824772253346808111458613345353805633194767697593811767600545719028344408738164352958773677414859040280303191712994327381912990599567029571267701095965896338690657892836161776300282864750851294664371773376941185542124026031434234767292530973973406262064915792297420716629215962747288540790981122357200,277,68651366058120533759083605234428825044342260033380283456610175584670520259478081395843343243960918325740387153836679859158707550712693901929997244960064046293926346561903885610754311728582032213241319837890434350146679637576125234768250370714311026502364190679031632178906934441668328,[141, 141, 141],[22970449298194418035849643315276447688393085695965169457908729805645809256212453154053668216457712850983186637597008017270020469221337101237454137493203077803323330395051175498860184360800986696548790672832785103368402214011954104591659016096002938728484483158342128678071012383446120404127619899944205592478602099503866449699965200118050441964904861911329821396343230675648623580894248537080062435071377280339992148019418566619820642305581372642728007528170024594669212603618555477669602918400, 1204698595715804561777722650696188600917517016781988912926941834621321827316852856837436940007820638125827560404575478088834876337139523260801692025251726077879799760539431688134843983890407701780587024275583710414814026486465608353488288475406248873647534481646214584703954759572283088032096429067496365003743331620586901126389980277638087199593473935836196522911931790620445098429485813161074721306688365432427757212388456451661784262274792603644224312873039958255635016958023088816064976388096, 1056896206825824475684886511581534780780441862203228520070227718153610955269393424659073789892128365263559135728637185872030063038691584809660623006356763148959083460769975165243325874023950471291392727540156493083985790849221254699521326603661152713937616804825313318796819089432653568745760103187204972687710704895927653538653184049869389788023979706153457488139484788156207869662174713951871539387315327150088674546498191540936262819568126643891378757063031787893038157845231344733042779571865255936, 64238635710230940761030999694581073887489262316896964482281577418004125021766824047227180372970499393701646459741527016347903870017397694686543466855399702335119067116695690982120298042472401972887465957326598591329684346255745770875663501472661228336531617071926747540546092098248263134862403575362314653917934939586740160169117920610168884691501604046956914088143608523992435639292019310890442415931192112349132080456768407383956104051622770468785876164266815002020777730691408738604405120565248],[(106, 22785497484251885458207600809042896457818728747307166493376369558449976947596924905017896768506253009898705926809891624103531805), (106, 22785497484251885458207600809042896457818728747307166493376369558449976947596924905017896768506253009898705926809891624103531933), (106, 22785497484251885458207600809042896457818728747307166493376369558449976947596924905017896768506253009898705926809891624103533469), (106, 22108576172210670892880839533617338913034442351951742524828889192088985417370942086892903017015984558214772525696267705199975325), (106, 22785497484251885458207600809042896457818728747307166493376369558449976947596924905017896768506253009898705926809891624103531997)]⟩,
  ⟨8,2,103,282,27689598000447983166994046354779653432968960113239263720318445658050825977184811388706051469423817676203487310335748800114923356147546859707014112273606005042458238238663373785552285224964568314016028218690959357272027159099653504146958986076354063110047785414983071092679439651837004088756394975786565240031091185893623767117561499120164120671565077610139522861235019300778700755410396217960317708090704563892091120268858619552645896878697963933509899016365044585715871580744446891668002800,278,1152852478587000336250559236093026184355154255584676877995859396294691393763175393076184927893128454205830376437468584618319833691408509514164195952911609089462213892106891682988610914162294536617544781849184916377462607642936032357138418984609097948572183552496399796229515195340322607,[141, 141, 141],[3629330989114718049664243643813678734766107539962496774349579309292037862481567598340479578200318630455343488740327266728663234136971261995517753723926086292925086202418085728819909129006555898054708850680261424876359143797509784095550208222999879759960183329912661094259679514045579799921478202266296679141355183917449054403633020812678151624663377852516207540467796449791665865413151453080494762634864828598464167315879836982004402995684699528693009483872999123938950719831336142984708463001600, 190342378123097120760880178809997798944967688651554248242456809870168848716062751380315036521235660823880754543922925538035910461268044675206667339989772720305008362165230206725305349454684416881332745869223441693899706184309860123628343826906626216348231893973396412830827750186052430992040649378780425067387846777539965772564415534554797811198734899921976774465506968736833077909504076207653092800927097796918171950394927173857746922795448518175756297643326560968680437239809895539889447408500736, 166989600678480267158212068829882495363309814228110106171095979468270530932564161096133658802956281711642343445124675367780749960113270399926378435004368577535535186801656076108445488095784174464040047471646738906745257121827722355036819510419038411004141786918840813618784207790332769517957232082781404123990807675748251557750539009369069065894057715446262602745510317588200118521190467948885067916748697507549064081021886284831426013083399028355367039473022602338555551560577663739072060762252650741760, 10149704442216488640242897951743809674223303446069720388200489232044651753439158199461894498929338904204860140639161268582968811462748835760473867763153152968948812604437919175175007090710639511716219409759964564439922503957590459896579092999997868101614859402308864806438042921459582142133251412829368106459975017664784874490071358133463506465749420602904164262831415104731295929041267522669414208070335521631583782722658028531056351799670386408400065297601472659706294898763385630735294690597273600],[(107, 364567959748030167331321612944686343325099659956914663894021912935199631161550798480286348296100048160236204887886336398072567069), (107, 364567959748030167331321612944686343325099659956914663894021912935199631161550798480286348296100048160236204887886336398072567197), (107, 348321848259041017763479342334472962250276786468384488648882384142535834436127210845286498260333605317964893202231291932038486941), (107, 353737218755370734286093432537877422608551077631227880397262227073423766677935073390286448272255752933293270470068353695615638429), (107, 364567959748030167331321612944686343325099659956914663894021912935199631161550798480286348296100048160236204887886336398072567261)]⟩,
  ⟨8,2,103,283,3461199750055997895874255794347456679121120014154907965039805707256353247148101423588256433677977209525435913791968600014365419518443357463376764034200750630307279779832921723194035653120571039252003519932716029086556385253283585668400029910310916975278975976866606935540550804166394265534130038607042056887688527718708336109464420241133149064619859715397506237429082087443175668222567158207609675662627297823366055889182947107783983832939991814118285590474965122756441982045381275251265130000,278,19393980534684616143409366971545230173405511644574943401130149912107674352950021371649514876247842092366172045614890846865404083436845971367039465142062759311849650680032389600559582710841385549918767619402310822881038083076212717871379891456473398426600921554778497520856117485129712286,[142, 142, 141],[453666373639339756208030455476709841845763442495312096793697413661504732810195949792559947275039828806917936092540908341082904267121407749439719215490760786615635775302260716102488641125819487256838605364620955364433118527918386140728528720404272509783765939239859904255171075003697629172089492420302216480383110705146539030539720489845804114197854252616581937552304647365351921185268322560587815408451885180304235677506987243311462328951110607060111928914734628569932363470652214509733823119360000, 23792797265387140095110022351249724868120961081444281030307101233771106089507843922539379565154457602985094317990365692254488807658505584400833417498721590038126045270653775840663168681835552110166593182759122063671165857751007805792881608691112678618108902524026455413945975969464090769383848411697283978279759557596417719194503138622386858537188361315205116724894236051324986801214584496903555594276810777189835458835705758624887960299407798290886279908255480648174685797385294118205758508139282432, 20873700084810033394776508603735311920413726778513763271386997433533816366570520137016707350369535213955292930640584420972593745014158799990797304375546072191941898350207009513555686011973021808005005889306107588271036656841320090881842033443949326030667581033406626407733497242350307316953817100837768310061349301131637076292038247273573423253003188912623074570079943806549758105002102600790380044026625349132013661108037925968780889196442287324683647982077614551162504615337347934683162281755330698280960, 1268713055277061080030362243967976209277912930758715048525061154005581469179894774932736812366167363025607517579895158572871101432843604470059233470394144121118601575554739896896875886338829938964527423506164232860567896939954454436558302534013511179956886151325030280449080573224933020432669614854202506420827212752036835525838705457333795547521630702326064756293785070810373465741975155117268826574559299406560817555679931264934277552107759491267093999320358987570436992529303502772294778224279289856],[(107, 348321848259041017763479342334472962250276786468384488648882384142535834436127210845286498260333605317926207576003623798447887645), (107, 364567959748030167331321612944686343325099659956914663894021912935199631161550798480286348296100048158263237950275261584952087965), (107, 353737218755370734286093432537877422608551077631227880397262227073423766677935073390286448272255752931397674784912615149676354461), (107, 364567959748030167331321612944686343325099659956914663894021912935199631161550798480286348296100048158185866697819925317770894237), (107, 348321848259041017763479342334472962250276786468384488648882384142535834436127210845286498260333605317926207576003623798447887837)]⟩,
  ⟨8,2,103,284,550330760258903665444006671301245611980258082250630366441329107453760166296548126350532772954798376314544310292923007402284101703432493836676905481437919350218857484993434553987851668846170795241068559502481777901217680311926889097720222770434594070386409416859386564264494129108686389963031864396500455320360097171745639230289509119126447804512059129724963193304667042017235885128326603523910299588561421708495286771839771421021034765702662569782581257937998212591233270908866943071685548712400,280,326833169366638985586046232671299378089310141005479397073612332546695224618495322036996311718468711305259192727392033430500701313999266274157885174321465637339009896221953406197476731823768740451993551771763099114880726858226815090654790166740193370867563428949484949611793808551092925712,[142, 142, 141],[72132953408655021237076842420796864853476387356754623390197888772179252516821156017017031616731332780299951838714004426232181778472303832160915355263030965071886088273059453860295693939005298473837338231109291593068403793844881207816385038966403113993687455086593515751275774490533742505234512530178107679750238656495044425192506539262141766633004614251310375672829318531283141935540024577085970787671922666175894227758582519696069068810179388346542490640449301720758127284567007962291968240831692800, 3783054765196555275122493553848706254031232811949640683818829096169605868231747183683761350859558758874629996560468145068463720417702387919732513382296732816062041198033950358665443820411852785516488314911954652563485044040827572691625007933500475735187500845514558777429264690310194741375679427959148899567951056811827169853886130407397345404978065300555279113391919189553594742227553657717594575496852691941824107002549987204546720945537705181401255334997187450041296918791119905423148552041078456320, 3318918313484795309769464867993914595345782557783688360150532591931876802284712701785656468708756099018891575971852922934642405457251249198536771395711825478518761837682914512655354075903710467472795935393617606053437949983755640470134835805646925010840728931991457276110882179550995691968241113012609802197634267247208865210940033623613603029576898860862271107151353981086590868760702089627879464324288189970523995865748178701026764638680170130118502148287941079726489932926184297942445475552393932442697728, 201725375789052711724827596790908217275188155990635692715484723486887453599603269214305153166220610721071595295203330213086505127822133110739418121792668915257857650513203643606603265927873960295359860276331720301821537690245616576395280476161075526370834038409377214861802475488812178823396798200484716129281663445055347290681975013862338933096813068265591908192395795137476664196319706333197885615292438155202156486290819709870626291380164793846821150814087124560999423225203070458298180827609089179648],[(107, 364567959748030167331321612944686343325099659956914663894021912935199631161550798480286348296100048158212463065851447159614428445), (107, 364567959748030167331321612944686343325099659956914663894021912935199631161550798480286348296100048158212463065851447159614428573), (107, 27799607007525921081257878420471464794917178267591239541650430670606344874124346463101956929691493445491863786411986380335438749), (107, 364567959748030167331321612944686343325099659956914663894021912935199631161550798480286348296100048158210045214212217901265017757), (107, 364567959748030167331321612944686343325099659956914663894021912935199631161550798480286348296100048158212463065851447159614428637)]⟩,
  ⟨8,2,104,285,69341675792621861845944840583956947109512518363579426171607467539173780953365063920167129392304595415632583096908298932687796814632494223421290090661177838127576043109172753802469310274617520200374638495154640330599070693678408202333157565508498376125668078488632741386271832394825794465714008346399391137910054765422651323066011648415264398231827593303226912405486404423937502401689945231862817224705845894380969274416668616685429036438963290880932108404410580706649233412060995320233326779113200,280,5517578941030115012629837215387421672861940855945105445281467264992296942317958655230612375820426440028904359170015672516249614562541407875717106511005885766922715808315775215974624945448122129125749705273988192420715526125552436482663988810168761706841793044464721599220997410765057339040,[143, 143, 143],[9088752129490532675871682145020404971538024806951082547164933985294585817119465658144145983708147930317793931677964557705254904087510282852275334763141901599057647122405491186397257436314667607703504616836909017412281393961816319896211628426329899155543566383662070678981421615654606532210066501979260995228146698213477754216908278781085535205042106309440557862811914000654336314794304501430723179276644633068302404736341588926192554664127796462345533312782903634381928321785658778613622607591925350400, 476664900414765964665434187784936988007935334305654726161172466117370339397200145144153930208304403618203379566618986278626428772630500877886296686169388334823817190952277745191845921371893450975077527664071438352377779637229188812994658515163217246364999333002302708080767003043806252956881336646697221977650305709121701424743358641323000668371990620274885083304450700981820250261171206630732933960526714686911224709347697160584951394420838083351694039041725650274371042330781797147265021775883599347712, 418183707499084209030952573367233239013568602280744733378967106583416477087873800424992715057303268476380338572453468289764943087613657399015633195859690010293363991548047228594574613563867518901572287846581032341519463881647624399138229868721696661345054133161758236763446606068526904120048337088473501676619925227771835220023966532739864785367236146028961917426025690816486858693983534425985844405300677039506207488756325026069210407056764529150022053248296193997213222849117459118312232284267240762059522048, 25417397349420641677328277195654435376673707654820097282151075159347819153550011921002449298943796950855021007195619606848899646105588771953166683345876283322490063964663659094432011506912118997215342394026752100414298546063529639018848776243924918653370146124041946275965896987616306575262801052432019101176733234162275212386474188651517440023114209787628822650955811117568405873243358485909734781515716349990711815608483352442872274883240690514450227459881670198064222979366448212868614000992656526671872],[(108, 5833087355968482677301145807114981493201594559310634622304350606963194098584812775684581572737600770531515465932306158954670019869), (108, 5833087355968482677301145807114981493201594559310634622304350606963194098584812775684581572737600770531515465932306158954670019997), (108, 5659795500085931748577494920606038761736817242099646086356195633174780266846961174244583172356092046900273772742307763180996746141), (108, 5659795500085931748577494920606038761736817242099646086356195633174780266846961174244583172356092046900428515247218435715359136669), (108, 5833087355968482677301145807114981493201594559310634622304350606963194098584812775684581572737600770531515465932306158954670020061)]⟩,
  ⟨8,2,104,286,11094668126819497895351174493433111537522002938172708187457194806267804952538410227226740702768735266501213295505327829230047490341199075747406414505788454100412166897467640608395089643938803232059942159176968113692646611381538027435291411308819539028052917957078111521325711950004085936863928728034298733332847817446408896447526224605366788318197881923441810453587380673930694416469429815096406735680980599686880565820030645848753183427156988030415906130385188069717355496971982250534058288178682000,281,93310726757231483607776781372124313696048407918066841480638822742537651682295232112639773372450081132864369845884168839329254182381765473644375245669678906550666588527058507589372014308425412879316893228983627080171498775194889995821605434135640965930479707656619439069473530052453119434966,[143, 143, 143],[1454200340718485228139469143203264795446083969112173207546389437647133730739114505303063357393303668850847029068474329232840784654001645256364053562102704255849223539584878589823561189810346817232560738687643564597922576647000952331998515863069594619484952062470142233323203716710935551916628866240911603575403029128335706875170157311474635678442832779469364979772605159693443978555481104724316223659177489162158809523163056812687777258164320735122673648321847370673993219699111657542000087948156207104000, 76266384066362554346469470045589918081269653488904756185787594578779254303552023223064628833328704578912540730659037804580228603620880140461807469787102133571810750552364439230695347419502952156012404425923022286723314647197386693365760831947926498865689675388959060021662515027503098855960458849203251321957116610879168442518527072314982173353416684567304980245180419130657446045624207489766955852855198407275319895094441494299220686932663991434858786984971662359547710984475817532548429708523019071127552, 66909393199853473444952411738757318242170976364919157340634737053346636334059808067998834409168522956220854171592554926362390894018185183842501311337550401646938238647687556575131938170218803024251566055164849116544605648016699465779786530634466926962970473952209176051136031046702007951018299172007876477791196698705855516850300198072447799120828358133287605403010042034836686360168415531184600467662567485668516099634115746670586503934644659974169173232838412721834220939207369884214176226460387971993897533440, 4066783575907302668372524351304709660267793224771215565144172025495651064568001907360391887831007512136803361151299137095823943376894203512506669335340205331598410234346185455109121841105939039554454783026768510043140769039332199855071693301349304713670068196007257486115113704293941546914959065705762072117301639960062256306098051793026737705650912577799393718467622736425867368634068092939612286784482595655578759724061063310554678685476522841710643669018726877329021740789782078298915325436838599010025472],[(108, 271501856237863808576475168218600705253897535070471296718251916941287686248137941969632910493555171496197749800810578325565691165), (108, 444793712120414737300126054727543436718674852281459832666406890729701517985989543409631310875063895129141610544826371977225262493), (108, 5659795500085931748577494920606038761736817242099646086356195633174780266846961174244583172356092046900346308291484640931479116701), (108, 5833087355968482677301145807114981493201594559310634622304350606963194098584812775684581572737600770531549315855255368571561794461), (108, 271501856237863808576475168218600705253897535070471296718251916941287686248137941969632910493555171496197749800810578325565691357)]⟩,
  ⟨8,2,105,287,1409022852106076232709599160666005165265294373147933939807063740396011228972378098857796069251629378845654088529176634312216031273332282619920614642235133670752345195978390357266176384780228010471612654214853511663323464634423829127344441953015863044064112560233000374743742476862407659695880322219088941150060009117735541246227151103476155490966608803966177921558649444734722997563625743459338684218081244103656289313537805982371406396837023554624510712603930891285393156558422663248042401180190896400,281,1580783959282640039163650095021830356515109523954351038917654343659517670775515262846521937476414832178711781341514908574973275917153923219921156591526415638033481755256710849096282255266521168926099550727114079398496267896005526124355888991018487450488017108761785374114599802486157707911608,[144, 144, 144],[184683443271247623973712581186814629021652664077245997358391458581185983803867542173489046388949565944057572691696239812570779651058208947558234802387043440492851389527279580907592271105914045788535213813249279480735133156563200131379290695665695200911571361494859825118411813927309496771658425593900425694420665515079832862225485149434826652511975349153454872534535300020269612736659553446702440017832344827154437152904027305721384979246222351351743868122422429782559051816425575317247413607489981172940800, 9685830776428044402001622695789919596321245993090904035595024511504965296551106949329207861832745481521892672793697801181689032659851777838649548662961970963619965320150283782298309122276874923813575362087951968669540402167514311627779445447460788001713140802598538331434248269478357218651893869815827703512766273364494179304424931780858514323803470296191436080684463365979825016252977348497992244725240517439495193063955132448588897247023389899318090702041514371182610451217402772079966787916504006133809152, 8497492936381391127508956290822179416755713998344732982260611605775022814425595624635851969964402415440048479792254475648023643540309518347997666539868901009161156308256319685041756147617787984079948889002188083392126125226767195451684215070238616453498474491503373223080420191958930311691193189664568496151261431201956529882928570570679458661631558798400533401792259876663417648625134033505121213488956721982341186567303973012100195078166086478598727891663939998885390295752624457092736181646284735190905296781312, 677358753534956793796776602402216345011013321589152677129055018975356460931832838437536632514000369080579990239658709109717546985219477097142801277453255223404029806276011880620565204151526496065423828699056827232597390168210694514690531960960104280895927195316365822984931112981952720584019354605351389577783097020094176729163377107602456953705116328064873913135837265086621290300797235592891519365944747281841051168735278834751525731857821072235499244068840336878439003711388637818879294345365161157649760256],[(109, 4344029699805820937223602691497611284062360561127540747492030671060602979970207071514126567896882743941020906871897323621467116829), (109, 7116699393926635796802016875640694987498797636503357322662510251675224287775832694554100974001022322036632579026828161305273783709), (109, 7116699393926635796802016875640694987498797636503357322662510251675224287775832694554100974001022322068819020048248048452651015069), (109, 7116699393926635796802016875640694987498797636503357322662510251675224287775832694554100974001022322065646798697579261498222008221), (109, 4344029699805820937223602691497611284062360561127540747492030671060602979970207071514126567896882743941020906871897323621467117021)]⟩,
  ⟨8,2,105,288,226852679189078273466245464867226831607712394076817364308937262203757807864552873916105167149512329994150308253197438124266781035006497501807218957399856520991127576552520847519854397949616709685929637328577638040485650316936485327146063900454651405050685888089561588665999544095468540152086612200410009269033678264979982641030574177439272842152767183406202955825507838868804805116667817922050105584992363815464646437118449645168602390575803923915565913324616236187362975843090223630428069369576184763600,286,26826793372792176035795140900192801146576984169113597184577098341890656083913135482123326538685101304973033023914897444571273337845741978623183491240517434754149391696581678012739036056274818064257030224838764747840323807466665629557838509974317710943552290245950817079095446034308390423691038,[144, 144, 144],[29734034366670867459767725571077155272486078916436605574701024831570943392422674289931736468620880116993269203363094609823895523820371640556875803184313993919349073713892012526122355648052161371954169423931328173242535158341499004799688887560392068962803500723675016549629892243681252494814296434332140734910782277547456284725159418585320369966647500263417833825960963456211983416251884230678951439236119110020582137805989431891539052537551771915461055391284099309550039969705521791687467908409089689334579200, 1559418755004915148722261254022177055007720604887635549730798946352299412744728218842002465755072022525024720319785345990251934258236136232022577334736877325142814416544195688950027768686576862733985633296065559508340896396501663555179586215715312605270718808760215976789808433164128171815100617093782950706716571175856350092628079110441385856381410513174896893100334267818748835761430445696043343087210548971117854500042672381917336225272881661533015145745194248039909906733851693453929174812338429801252519936, 1368096362757403971528941962822370886097669953733502010143958468529778673122520895566372167164268788885847805246552970579331806609989832454027624312918893062474946165629267469291722739766463865436871771129269193471743195776268260025143274410350042668121230188339979966951736720023068122047987194494488180857857619238001325361909504549114822366630262083592768870830530216306404016919972837332137044521218437719004337290499572776529410258800374910524234266534905393516366768569389492503236189337213107872149826997059584, 83153523776576617660213005411127398423495568066897044660502885405309577317221934999797932930480610600661218325460613456198312170227355779220223867899701178415192694061676454000616214285093135541769936948506611373857644339830767630140051661235522966490005366911443817051958616502260654356172015384157419997781845519328179849897279814800281785659262024192193137504051489158640867287286118246259507274379410561053171619352250530832771080527968908908536897022325609886566178682211004727240275573631902821478362513408],[(109, 93329397695495722836818332913839703891225512948970153956869609711411105577357004410953305163801612328502854772372702490465526175005), (109, 7116699393926635796802016875640694987498797636503357322662510251675224287775832694554100974001022322037019435289104842641179760029), (109, 7116699393926635796802016875640694987498797636503357322662510251675224287775832694554100974001022322036434315192411362120621972381), (109, 90556728001374907977239918729696620187789075873594337381699130130796484269551378787913330757697472750405463561411298918636552018845), (109, 7116699393926635796802016875640694987498797636503357322662510251675224287775832694554100974001022322037019435289104842641179760093)]⟩]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem tested270_289 : batch 270 sheets270_289 = true := by decide +kernel

end SunTail
end
section

namespace SunTail

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
def sheets290_300 : List Sheet := [
  ⟨8,2,106,289,29037142936202019003679419503005034445787186441832622631543969562080999406662767861261461395137578239251239456409272079906147972480831680231324026547181634686864329798722668482541362937550938839798993578057757478117979482150523259926853255445284414868757198054259405988637983544934550705840424974010991860067826190565349429619498939675837833009794684660157951143350420608278880949443818728990473016110842891540310534052395736741227167359788666706564620526518476015185170589332533801717277178488575600066400,286,456055487337466992608517395303277619491808730874931152137810671812141153426523303196096551157646722184541561406553256557711646743377613636594119351088796390820539658841888526216563612956671907092369513822259000713285504726933315702483254669563401086040388934181163890344622582583242637202747661,[145, 145, 145],[3805956398933871034850268873097875874878218101303885513561731178441080754230102309111262267983472654975138458030476110057458627049007569991280102807592191221676681435378177603343661522950676655610133686263186388171879806684433384725132509897724318825677743463367888861742757779201661430115916182193568725082810114449781480439086965021191416448259808907776222972261226329968329483805500208446239279167680399479971582319315614006146127280182220122562837941651829688262350679484993870458686954338854581051903180800, 199605600640629139036449440514838663040988237425617350365542265133094324831325212011776315616649218883203164200932524286752247585054225437698889898846320297618280245317657048185603554391881838429950161061895152957132134291670155490834094245084235722278822499692123851186918512978361142352814246891995614570284125848736298897291936091252241251883126469734333025536260986524331338868979882891111345550202546943277382857617372022652682936486893388246061257477668302216678468414475478788716795966350171113810357649408, 175116334432947708355704571241263473420501754077888257298426683971811670159682674632495637397026404977388519071558780234154471246078698554115535912053618311996793109200546236069340510690107374775919586704545370073494608777964589233672535040529986353530206967392483456497545918020061414756625885277390066336055113560803710820318189491880555573073806397937105595443045550952426629771664806336145346481059536174785751783221185823751663611992085185708690232388107853655625117980950476834602568118591939990274797004648349696, 13959009192848389606563972222304874437986962531309258370275565831044145946883211134520754922848519606012592438858886677333059208271402984017918848725756683643910246247736052835828607727154658030916254261829228706506937170168986498187022856678562549534115803909846384629365670505939379196340310758333654046424372697058076189581488692748388252204773175411819527952098383495671958512389797166539402998900595861327783120586544709602719149323925004713524511822636674780443801523370312024337997026409590421940539544829952],[(110, 1493270363127931565389093326621435262259608207183522463309913755382577689237712070575252882620825797256047533268022167917860834858269), (110, 113867190302826172748832270010251119799980762184053717162600164026803588604413323112865615584016357152604071394998888594870485210525), (110, 25141760090960097242323016117672441290014775772027586757144817447135706754633303175586434588683890653476411183880405873869220043677), (110, 1448907648021998527635838699675145923004625213977509398107186082092743748312822060606613292123159564006487416982580782698184899647389), (110, 113867190302826172748832270010251119799980762184053717162600164026803588604413323112865615584016357152604071394998888594870485210589)]⟩,
  ⟨8,2,106,290,4704017155664727078596065959486815580217524203576884866310123069057121903879368393524356746012287674758700791938302076944795971541894732197474492300643424819272021427393072294171700795883252092047436959645352710725783994708545366898761839350307167477763493259375257489899949503183805690239217701977445604611437687698642109232702566770075592590020717398044761515926432768278005381160147161050219139888662759289480505151597368951168034370068926761847722334385586893127687534920665308519279669262381335238875600,287,7766345098170580892855971721243087179795387234022932203466387476417357739689515286145090184698394860663396007345723846453903089684306579970038766314338325460743225512837212899788999273110133697546140125215322127802046832679399843814892283311117371522787102189442340703749810273659262003143062455,[145, 145, 145],[616564936627287107645743557441855891730271332411229453197000450907455082185276574076024487413322570105972430200937129829308297581939226338587376654829934977911622392531264771741673166718009618208841657174635670500249959754438458330154511807323461055645416588492833749716166181281307779431034742633587750287630360602036418541348790831687348071959195470796522981415509395803734721319422808693174323103486805185590788771230170343167496600953674368528904661812587645256032260577121443318239024809558846372429902643200, 32336107303781920523904809363403863412640094462950010759217846951561280622674684345907763129897173459078912600551068934453864108778784520907220163613103888214161399741460441806067775811484857825651926092026987277452289822716772411271611784414813015159073320697396248896765898572704694808572577539400453587428091639256609095331173460263654003876374707405666557386401107365071669891477027201117055408858923867351854939909843504809399053489196545627328982007482189436219054280715613723834917357489795579276220937797632, 28368846178137528753624140541084682694121284160617897682345122803433490565868593290464293258318277606336940089592522397933024341864749165766716817752686166543480483690488490243233162731797394713698973046136325824427171948051755735167626927704433450049712425455804559474770327342474822793626971356758946728811489979225869314548479512447003326274304803364022156437515318096079654154751552611344915362543710002457320674043799134250017903454010510006035987734926961134700040041613359837494841439921850777579055982797310132224, 1724271469031092743802176880205137733709604099435177118080187831764499395249914044155809937246445941415311023196751280627728201161834449437910562124768203635617435704062922950156777819415691258594141412564220926938727606325419445414152549409996116720974455701901898670926667637461620367004238367181836326228136800663248310963056515925834178740414332206115316683204854258522235613136448160750213166250102432478707157519777941250825661828937008475793797173463521701090716123896691217590487374608154418104003404865994752],[(110, 69504475196893134995577643063961780544997768978040651959872490736969647679523313144226025086350123903035212158030050377003074934045), (110, 113867190302826172748832270010251119799980762184053717162600164026803588604413323112865615584016357152595328443471435596679010145693), (110, 25141760090960097242323016117672441290014775772027586757144817447135706754633303175586434588683890653476798040142682555205126019997), (110, 113867190302826172748832270010251119799980762184053717162600164026803588604413323112865615584016357152624884261909374050742226738077), (110, 113867190302826172748832270010251119799980762184053717162600164026803588604413323112865615584016357152595328443471435596679010145757)]⟩,
  ⟨8,2,107,291,606818213080749793138892508773799209848060622261418147754005875908368725600438522764642020235585110043872402160040967925878680328904420453474209506783001801686090764133706325948149402668939519874119367794250447076030652969463125378460497897340825473554882968401576736115086969014163150255001530890528359796754972375836799638778308164809310802505986356306130933982422909155347658227252025519234948985987880738967395461785066718882799402218736273316136399107398895630436872006690410136993352212613664206686690800,287,132483922834087906705531011423970607392522909831243126148934178691761402720188980083779157587938552432615742139024006805936818729894242518438873778212693097224778250809689940425268739333400867263475718147922925933550969332798986512696214240752232737290052063010179909611484283999078077300909693527,[146, 146, 145],[79536876824920036886300918909999410033205001881048599462413058167061705601900678055807158876318611543670443495920889747980770388070160197677771588473061612150599288636533155554675838506623240748940573775527994599149489746013470769605574380400256676469785620434331465956076679202624392430223560656883333175280267739245681002253950407777885985506064643693757193778944135548809728259162377488857163233491403504217934457967092264977406283247614200816092630103804988048072621687660925437475992661211698194898837936537600, 4171357842187867747583720407879098380230572185720551387939102256751405200325034280622101443756735376221179725471087892544548470032463203197031401106090401579626820566648396992982743079681546659509098465871480997158979641481064997084563798490645983954164428953892723233752753879820096176622224128688785309679231455313064140655981829324689129278269408201915870239674202038513759884116889861643520366253275144088049417923600639146574342332678972683005318987262294891740146714886800903865578309095046297135795648606502912, 3659581156979741209217514129799924067541645656719708801022520841642920282997048534469893830323057811217465271557435389333360140100552642383906469490096515484108982396073015241377077992401863918067167522951585714086789458471071812592641731543193615286558743639898018257485791580963401307739008983475044584328280772731451900822735914641676929409445868066121175590893941386206620464964211086892900723786207777748970502985068423012344585086927963832908166525929282852751816053329652386666782175359548002656291125774563669966848, 291715374112145645997973891501727266005051542979300881422018774737160561997965346289214736377688362726451156787273013782906271334455779560006468100670863174790436326085188032163146244282078043530087881563706948116947646304314099444257439441574992854391413276226862312895692639921115188015167546660488569379321221054546348957432598886421333335140095339562782710436707559495344671419005612980986605341088416626454342220553373773522546499095048963137856960317778260940256326515646025297673435294314185326079186193036083200],[(111, 1821875044845218763981316320164017916799692194944859474601602624428857417670613169805849849344261714442000624070628555572425493402909), (111, 1821875044845218763981316320164017916799692194944859474601602624428857417670613169805849849344261714441496782474639405800541549843869), (111, 1821875044845218763981316320164017916799692194944859474601602624428857417670613169805849849344261714441978960119941061417614758730653), (111, 23892325810046905046225493225942964196153731314936359412958620086121243027803393129204046121933212756096727726877313624108488598312861), (111, 1821875044845218763981316320164017916799692194944859474601602624428857417670613169805849849344261714441496782474639405800541549843933)]⟩,
  ⟨8,2,107,292,98911368732162216281639478930129271205233881428611158083902957773064102272871479210636649298400372937151201552086677771918224893611420533916296149605629293674832794553794131129548352635037141739481456950462821703635938567335962313750139270556198172722676349558416577798758974719514813845616685957805104827137856774749158304434854661454925308978385236844210011914596912000136838167896836310370023901263864543631874453325344189500916313931406453069073970144900157807949429840219865327481896731206115451054549613200,289,2263886265777611726585985687617680376288301172298766519736146850560159380771059759678323036222208973741998698697324300378254583056846834403288381009127651836960110420878800168287450973652917313179474041668302579904039410223154581983954737473065588646182706726431785759276300269314040291436846558429,[146, 146, 145],[12964510922461966012467049782329903835412415306610921712373328481231058013109810523096566896839933681618282289835105028920865573255436112221476768921109042780547684047754904355412161676579588242077313525411062966338969739897859252387858254470342006895106634489320777685238936334436245680372670261861430699902613163179921677278885270186219970098414909763644294681670046449681935652342574128872819772786457253462917048346259513606264103099617306616669663414832353484203547668017298188203707168352647964400621926901350400, 679931328276622442856146426484293035977583266272449876234073667850479047652980587741402535332347866324052295251787326484761400615291502121116118380292735457479171752363688709856187121988092105499983049937051394495831242696819865528561682590403596161873966387557719659394861500971201822110197917958827402647901453474839426250119258216168463476608290273903803214034833678078069250089567011931665426239863366327581411395983085374279868966658546580049666342473153903601763524304722834556752683246766274803904576345404866560, 596511728587697817102454803157387623009288242045312534566670897187796006128518911118592694342658423228446839263861968461337702836390080708576754526885732023909764130559901484344463712761503818644948306241108464341610751637772727683693557611838387318416498020337377900448808991159568605233047995285655439349897978941355685635196121034852285533663507584135083964028780711689006365707560950046356890373828215108552533851472558512073689999788334823148533989017512005462928128281413046973950369822924309183454319718672876804505600, 36256256179316787123928373260073431126711845398823469261872109538512128783919942606464215550481018810139744884758089177759240885829892968330945389797501017846127820549331080872946567208853740094459011481987869858757011478488605535429857504897790641866705121281994555205175236674862919777397709589226349887708966926263529067457638351472302150264856839798671824552341358154011922875718012517263144838003752895641190160810425620937907952795882055973867187445253162794551925191073440547973382350044491752757026793762169290752],[(111, 23892325810046905046225493225942964196153731314936359412958620086121243027803393129204046121933212756096728345847333266798625980765469), (111, 23892325810046905046225493225942964196153731314936359412958620086121243027803393129204046121933212756096728345847333266798625980765597), (111, 1821875044845218763981316320164017916799692194944859474601602624428857417670613169805849849344261714441493687624541192349854234925981), (111, 1821875044845218763981316320164017916799692194944859474601602624428857417670613169805849849344261714441524636125523326856726713031581), (111, 23892325810046905046225493225942964196153731314936359412958620086121243027803393129204046121933212756096728345847333266798625980765661)]⟩,
  ⟨8,2,107,293,12858477935181088116613132260916805256680404585719450550907384510498333295473292297382764408792048481829656201771268110349369236169484669409118499448731808177728263291993237046841285842554828426132589403560166806047046561731294514242542082637797830984347821750377161320431758267801675939220371078382386606889092564391962487087956858243942191706960361364896606715282333349925369022093389722868516969137745525006989640052029912388193657724122712297242415389733539584012377867968269055325757891450663480626231489363200,289,38751490811868312912124017108663368389452691959325698486312702593275106148180249495951102152763095012739526780891240799554779767059196213646387158824297697212324951426388544693773587818045438708042699063269414641936676271819262947533448920645644731067638078464294489286149287166549340912470299655886,[147, 147, 147],[1685386419920055581620716471702887498603613989859419822608532702560037541704275368002553696589191378610376697678563653759712524523206694588791979959744175561471198926208137566203581017955346471470050758303438183602198486939244234570798475855501437302780437692465435288591631419677301268705492477985736177338167140599983307107592681323749990951414708484819728035385485996841417968463824777755822256178822581453716146100899664676545319105216212146224157869963154500355670391910336961619657738348221363732641413773813350400, 88391072675960917571299035442958094677085824615418483910429576820562276194887476406382329593205222622126798382732352443018982079987895275745095389438055609472292327807279532281304325858451973714997796491816681178420038444342437705531249130654723267505616809069634096569415138220207759239663216259021451758990174236844194954067856884789756247592761151777485352534429585698622893710983691289217003345818915411452257803191869737709726338731953968641922543346595145114684070746027403262408682410682646681804087462451960872960, 77546524716400716223319124410460390991207471465890629493667216634413480796707458445417050264545595019698089104302055899973901368730710492114978088495145163108269336972787192964780282658995496423843279811344100271380996419134219742253042185266457125146434286147143277933684086220915101777064167801019813764871409496810927276568687696090457332956652478393576243617616999875483013466287897311166579544369397015764733869202934254545994886421186454263924107001954518592193449878735603180784581489568675654275568659372440592024862720, 6181448777436366238697066760921600766647042195731385677332577836680432308736885687868460263843216406173500012322315162059783889577117968876537059053215590673809345749745134401537068916337233742402562210334950150078804700476626230290955706112355683497550179529108830117959743572496697802008727246510554496975408355360664855498628918835816201658427923546532383937272955761234339255123760465946687422049560901699205825922492157259228008034454521920479200943010163429452962231664839918232748802135816151863976242411661252624384],[(111, 1821875044845218763981316320164017916799692194944859474601602624428857417670613169805849849344261714441495970076488624769736080184605), (111, 1821875044845218763981316320164017916799692194944859474601602624428857417670613169805849849344261714441495970076488624769736080184733), (111, 1821875044845218763981316320164017916799692194944859474601602624428857417670613169805849849344261714441525835379936384568868021558173), (111, 1821875044845218763981316320164017916799692194944859474601602624428857417670613169805849849344261714441494074480803469031190140901277), (111, 1821875044845218763981316320164017916799692194944859474601602624428857417670613169805849849344261714441495970076488624769736080184797)]⟩,
  ⟨8,2,108,294,2108790381369698451124553690790356062095586352057989890348811059721726660457619936770773363041895951020063617090487970097296554731795485783095433909592016541147435179886890875681970878178991861885744662183867355841708990388033880456578563875827302580352177230879861074593454548402938009358006749813521507231524686757326342830474492238568118840209076949466330944792838485872583419493818695861055712968147739624485852048413296706574851355369364861315867757852300836937396669940292995582035020708713626372718974912020000,290,664449654828596022466097363365479888212188906924790569868619694347641978334824865907761614520722268389312381903378136800217518624585578519108288913266484280524284081597311970734100889965603702045956007963721078395768379758910197147510989004907848283639070575408758666031185532984988189814852467371969,[147, 147, 147],[276403372866889115385797501359273549770992694336944850907799363219846156839501160352418806240627386092101778419284439216592854021805897912561884713398044792081276623898134560857387286944676821321088324361763862064884480788140376779204665524332436203811920574005885150769113274568269890762572660711557890995850403742656278407475952646693600472623884133920450929595886926020291253959893804103900294410161060528060609599689627625924178916850973391102393418757216775299058456322414083516928494234332512435925021479668285440000, 14496135918857590481693041812645127527042075236928631361310450598572213295961546130646702053285656510028794934768105800655113061118014825222195643867841119953455941760393843294133909440786123689259638624657935710854889030835121424937545582428497550458561160961947574616520972760968418342682427890839194897810541020869655779219225378244007522866420350992806235693018602419706952320354993874642453340640457156503665261463875989190594581861992151215818225905628167882521682933375263586239937418486888232234940947256354455683072, 12717630053489717460624336403315504122558025320406063236961423528043810850660023185048396243385477583230486613105537167595719824471836520706856406513203806749756171263537099646223966356075261413510297889060432442395673786491131237906625769883092825728333603551629367890448018487308232304654699874383650641610085727735441018572589552661827399846647516975027353861913308463164438704092657447885787399145500282227387041857716410444736751346525670986319535530969230205047021449817816814747979169353674884029807246702268529813194014720, 772983381743033901482152917904765551621496543902916364663113375361078585673173176369817075536255321032179360943042461269827015685893318084815755710482721700479445134111738644211220812892761738813866124795981384333096856212542386290882847629945481483844370336514643632881613164720897035737942370134684728871421237641784721808413589155234831439461396089080895242623983162305709920843879767530565299947562331137972003638459519338984717285561878756458845124987875485394559170189330625661673514136702385335665817753966791658307584],[(112, 6436290583285784894034692126124144970243782597639062209829073266466740929186125612950127254703076007290076391497037444076087027520797), (112, 29150000717523500223701061122624286668795075119117751593625641990861718682729810716893597589508187431063915714183189430231379970971037), (112, 29150000717523500223701061122624286668795075119117751593625641990861718682729810716893597589508187431063916952123228715611654870096797), (112, 29150000717523500223701061122624286668795075119117751593625641990861718682729810716893597589508187431063895907142560864146981584984989), (112, 6436290583285784894034692126124144970243782597639062209829073266466740929186125612950127254703076007290076391497037444076087027520989)]⟩,
  ⟨8,2,108,295,276251539959430497097316533493536644134521812119596675635694248823546192519948211716971310558488369583628333838853924082745848669865208637585501842156554166890314008565182704714338185041447933907032550746086623610612292876436162194860921430296126363065076800410489685277285744625370213668841668920803647720221637595579598429224461272565900517505132889231417328639025347986950075866574684050730042410214413004383992600259678612900935317857956048170018261194485641901218879058894053246247988785237657112225477308133065600,290,11412297596082171799606776885001657711398684618757019070478162770164559984620622481641022449679691034363635731190095474504897725809227692364582309248067536260154316404792945476471127615856127422390299900653768774143583570970314800883929797430971735852972471368673485517141128849916064924431344479841843,[148, 148, 148],[36208841845562474115539472678064835020000042958139775468921716581799846545974652006166863617522187578065332972926261537373663876856572626545606897455143867762647237730655627472317734589752663593062570491391065929890174451900240651204810693711773874659665746383403704028664397119536524646002415228787575713984890482927809125315308587917757712630432778057340332099374330411345520343983676987897288118791623541310618678101236595150151393982278015145740633531283622055276560916007361347092216386058670193013617761731617174323200, 1898993805370344353101788477456511706042511856037650708331669028412959941770962543114717968980421002813772136454621859885819811006459942104107629346687186713902728370611593471531542136742982203293012659830189578090014783034358331720037190799531700263841112640031006039710747382863272790653340496505939950377491823534856673204756773061602248283409124954198028172586904703775560196273458910914561999162234187262590193412326057538220487960965566581779175863561302380773531286964995545168882436841181986051008685685694032259317760, 1666009537007152987341788068834331040055101316973194284041946482173739221436463037241339907883497563403193746316825368955039297005810584212598189253229698684218058435523360053655339592645859245169849023466916649925780626948505735575349122147990183991435605468009108457908353891068581476301730514266977358569162153074109920635221393074204479478984053245007359447043753456284132438735568080557607083210673917923434235835496172157707179064774253013083599523618831566424801058082246703833246356544991865363471381001715549093750720430080, 132802245534442892272167782291639670870645054533093089891813102243242407720903252118166000308407661270231474264732618941692397083674802443343522176699283750036119984087524467482622388598589129721776646526836069000015023524867638349626744035756116785981565498713449718079118336605161259490007464305372563041427657891217002060660748209162103429968833272728730573642554260787476785063544751819084457956374018050912351655563030917363795989737382117036142481191411757735671569842383407088884499797659909040860954308983157848256020480],[(112, 29150000717523500223701061122624286668795075119117751593625641990861718682729810716893597589508187431063937764990139201067526611621149), (112, 382277212960750480739607891615087427138459701038981750607337921377939888444854290067264737950931404097547650864249122559676799015015837), (112, 29150000717523500223701061122624286668795075119117751593625641990861718682729810716893597589508187431063905617234744008848512824990621), (112, 17793145650404642558867876624374215819519428858378406901727357628664229805957968164921862422105631719176991952163733304331572895897501), (112, 29150000717523500223701061122624286668795075119117751593625641990861718682729810716893597589508187431063937764990139201067526611621341)]⟩,
  ⟨8,2,109,296,45581504093306032021057228026433546282196098999733451479889551055885121765791454933300266242150580981298675083410897473653065030527759425201607803955831437536901811413255146277865800531838909094660370873104292895647290480421469097900520301286944529025115934346288483386323299888759791605183204814322059701883791774618153074295906387203985652452173221059123868162433832564728324107451298298273649471188856189399106291898762620539900094066038056966912653427133080440236149436549620827659882175730718799818616341504851595600,293,196344591931574992169058503534438440424784364907045329829520426691709277499869044056965664200518257977289166807166193544846432300533272516950110827846379079746507367909892901216318140277542860732311611483390767631766955290673536009968793142350628909343069547290413970272825867841615485168747013208710356,[148, 148, 148],[5974458904517808229064012991880697778300007088093062952372083235996974680085817581017532496891160950380779940532833153666654539681334483380025138080098738180836794225558178532932426207309189492855324131079525878418281657849802797600016996930282393308379995746636724094412167563019523405274573021422821009245312355482750559754113041983600807438211248430661483647786527301924070897411856570551323783487665758456919659891754614199405785129423740202767175310001187119462632578947431901123036076537376774529825681113723908338483200, 313333977886106818261795098780324431497014456246212366874725389688138390392208819613928464881769465464272402515012606881160268816065890447177758842203385807793950181150912922802704452562592063543347088871981280384139329968665713943273618686638113738682771607915800536372755932626478461818241371264377398897167726095484587615273329320932508415709516947144551050209137206513200952571049481600233319041811510200250229537984979510381127988349803327407610116130151887852995429492556735813059612925699043130271011393621166818712354816, 274891573606180242911395031357664621609091717300577056866921169558666971537016401144821084800777097961526968142276185877581484005958746395078701226782900282895979641861354408853131032786566775453025088872041247237128184353863049706440761385465554925804966536203059487168119371684922047789388713500836485428728215255901641694510495043394683362349282605593514042252369119689312093220178249830614398899851804254114949522456629777007320288739413820419900708860561409804983051170031263939374746142310701075048505096912797956455109337546752, 16708035796375677780536735320511507398298647796461537222193195608429713629325638207233596087716158764110556886783862800347310944050584070403292559682084029555863206573825230794625537870677044984461716287465137622040529509553230296449543421690997618950142604276999346794320902975204376651533912458071131772785251065747667228231521105543106521347923805448064382037919159703592803695266728595609611568362168705041209901558197463230725959577141019763528354751414019913205622722814930407502721076581996092192070400960364191311244296192],[(113, 466400011480376003579216977961988586700721201905884025498010271853787498923676971470297561432130998897022491732665963069646618622514461), (113, 466400011480376003579216977961988586700721201905884025498010271853787498923676971470297561432130998897022491732665963069646618622514589), (113, 466400011480376003579216977961988586700721201905884025498010271853787498923676971470297561432130998897022502874126316638069092714634141), (113, 6116435407372007691833726265841398834215355216623708009717406742047038215117668641076235807214902465560762415684896019882899197662944157), (113, 466400011480376003579216977961988586700721201905884025498010271853787498923676971470297561432130998897022491732665963069646618622514653)]⟩,
  ⟨8,2,109,297,6016758540316396226779554099489228109249885067964815595345420739376836073084472051195635143963876689531425111010238466522204584029664244126612230122169749754871039106549679308678285670202736000495168955249766662224056427981052306620065226769875783719190044755082463354384516045240158985264785309667136498151700117421934335832969405427517842744365428689572383699055606507139215590834189648909138766804335775973835975024171487931496876283396401609875822079213366117347470303680020206579679290246553300195271746772227581059200,293,3383741425979633116883929412421034904066161255080132265869492562962663088954524985144607787356020666496221300184688886313845488954577773319751275698952082240688894661052700134347845918290944410583478587515678719761702976534219222264946638905004001647819171170655895658488542050054521660302935528434881098,[148, 148, 148],[788628575396350686236449714928252106735600935628284309713114987151600657771327920694314289589633245450262952150333976283998399237936151806163318226573033439870456837773679566347080259364813013056902785302497415951031524128332487933305189403181158723641677546138168636785887287081718118516625940108690915085739637790727777266298965908195618684189465469199631476202616456103751265921818905661818636442577898828442628918368205266157158568217333151809643751566654323732967627643947608516811723931196234163194658392929413504591462400, 41360085080966100010556953039002824957605908224500032427463751438834267531771564189038557364393569441283957131981664108313155483720697539027464167170846926628801423911920505809956987738262152387721815731101529010696864568881560442699334901349936314110580169385172070887003768602902911823868115885854007531257228634965697511943157034058505174525480801047908969609806875854045648978434958227795251406770794796431510986551039292832006677278081902558416143488053983482845523723810619775734453536775669335882782596382059893915109031936, 36285687716015792064304144139211730052400106683676171506433594381744040242886164951116383193702576930921559794780456535840755888786554524150388561935342837342269312725698781968613296327826814359799311731109444635292562197297050698349727380147349195356590643658684220890651788867190868728385748416308732612404505014864856788876629804778502711666335558292477235407136696762206498009125327815080219580067521165659023856340675218057936902721420881832228136661417441323095371642650287693902756009658271322437819785304950396836570850467512320, 2892432907740166193687814298311912031562649287730767497843689366857819640161272831133655486717118862465641509485876440550060408482437197216021913008510400075786693253426282901771515623677271245340295361354489582813078143842840071540496076865428678741625709369061034605955181257680041979231496717016396611603112448930162332382711238262448990844746861856309066126118471604855673053714154300555583054197586037567292999354695304837959223242283524319808842344506679923837052360197134698338560852798605718978165211997709429833127140786176],[(113, 284690330406474280941886025989987453112310861734054510427637722058627676895327490638749798753690107506831869996679693583924892509230365), (113, 466400011480376003579216977961988586700721201905884025498010271853787498923676971470297561432130998897022502255156296995378955265070493), (113, 466400011480376003579216977961988586700721201905884025498010271853787498923676971470297561432130998897022499082934946326592000836066205), (113, 5934725726298105969196395313869397700626944876451878494647034192251878393089319160244688044536461574170571783813275678748126470813079453), (113, 284690330406474280941886025989987453112310861734054510427637722058627676895327490638749798753690107506831869996679693583924892509230557)]⟩,
  ⟨8,2,110,298,998781917692521773645405980515211866135480921282159388827339842736554788132022360498475433898003530462216568427699585442685960948924264525017630200280178459308592491687246765240595421253654176082198046571461265929162412780148798623840860552040552283663818411804949027565414088632708663109393336413695223276998266203570294773408124577302443587997614952912860522810317053305402870472438098497712063890298982236807054919089096647597880278843914613799859677809390775221015953929217665713059073545233204531317230692734914226276400,294,58412433601857600752642991377932804062479231358067024058119992865340567099160808839782802817775528315421302186264547836450355791085199627774940121370191937078788784708385982102650145523888529199493421481632155822166790355332575250827545750022612760487382185373596281754992741045024787514913350232807704737,[148, 148, 148],[130912343515794213915250652678089849718109755314295195412377087867165709190040434835256172071879118744743650056955440063143734273497401199823110825611123551018495835070430808013615323054558960167445862360214571047867175767919663333224069274277059268924384006872098278941053955425266389891074403390415860305362716747834365676540149704596185885966023387108194454445793876810845765038563406446292115638229268199742774302354846075793949363908629576259975207689832467689769003113410417880342078887720806584328812061358150677466500300800, 6865774123440372601752454204474468942962580765267005382958982738846488410274079655380400522489332527253136883908956241979983810297635791478559051750360589820381036369378803964452859964551517296361821411362853815775466734256068386848729676663749484833729537671550762490941831004121525390446104433894281226770367321371697334329173536363968980651944069060117342962995796663472781736209420138335627473165007458977546780313001914551242209917666411579524435988444990879094671405282062376925494943970607218558397108877374970229228807651328, 6023424160858621482674487927109147188698417709490244470067976667369510680319103381885319610154627770532978925933555784949565477538568051008964501281266910998816705912465997806789807190419251183726685747364167809458378646696163210036516557810167992911536147154283543284267231881906363420540822247360187063976935890840461212303737731308095744067847972758062228521219602266337428577327714376435026527674406538096377363296519296221703531287512070097992719136207343271658204055387045421261341983202694335519617584935304512513913792233035792384, 366106480370183851527120944343048150111519970516065203612697302171911885045783384396902557474036470839190522503208001681210277406036398150676946567753825255628074582445658457171834785822275409699525127290936095574056406339623882120225705691505575170805954283821076569260335022415191266710969061185635401651290670958772514284934491764137090164265355389849253751107800513338191289006480535975698885591848823283483941253623234237094611896298410532116721323463690435142654260320586106642746803638776084390886652402323260356120163597156352],[(114, 7462400183686016057267471647391817387211539230494144407968164349660599982778831543524760982914095982352360460695934226811497575714739485), (114, 7462400183686016057267471647391817387211539230494144407968164349660599982778831543524760982914095982352360173493845112603273799117919645), (114, 1647690389321160932872881184287781112382408344995599925716242756215485677871648156915232577203987457866259822380350032040237400615115677), (114, 7462400183686016057267471647391817387211539230494144407968164349660599982778831543524760982914095982352360153686804484037189400731933597), (114, 7462400183686016057267471647391817387211539230494144407968164349660599982778831543524760982914095982352360460695934226811497575714739677)]⟩,
  ⟨8,2,110,299,132837995053105395894838995408523178196018962530527198714036199083961786821558973946297232708434469551474803600884044863877232806206927181827344816637263735088042801394403819776999191026736005418932340194004348368578185206015929363214356933430718806575334291274313223466808149839322827004430348370878837010766095510196466624121865915893050578557755137189175555088038336467952104668130155581730543688005620912926155230709417370551362495324862855683664870778379690441518517421529890484742572143876787015966652684380135974750223200,294,1010045398676780000037782312899441973322915844488074199210904211934708972592306472955881162597881366393564071018133924289806486351043771679113627490215632638202420581614146778842752760567137238482171858412557935665242466872626955034808863592281647397218350376071320316444005981347343521830331106595841817893,[150, 150, 150],[17411341687600630450728336806185950012508597456801260989846152686333039322275377833089070885559922793050905457575073528398116658375154359576473739806279432285459946064367297465810837966256341702270299693908537949366279891322919893495232191978631175415442216225906782826241477815739721581124694621667830924675133670712471273356901209327933925432722081341659618356499360837527418263061155752408585822274272744299057018399544753592908184987220424220169321942663782785550715115474765805616178416042218227756781100647073182482461255270400, 913147958417569556033076409195104369414023241780511715933544704266582958566452594165593269491081226124667205559891180183337846769585560266648353882797958446110677837127380927272230375285351800416122247711259557498134218115988218742080295241286469839969927242782511939261012716175030724664362985535869852336355281885253294950958608878453487305664912230159254760412565710505919400838649090420813924814794124976298816227458838805589653338126182555772260469617808633669855686465872480663301751499474082725887008812425246548632026606469120, 801115413394196657195706894305516576096889555362202514519040896760144920482440749790747508150565493480886197149162919398292208512629550784192278670408499162842621886357977708303044356325760407435649204399434318657961853057173816124382941226274576544235883473169854730749160066960512945140252389809110640309052031933577932529334330619865382595592359172163662077723728489679289043429592453668098432220962420080509067493351133641666652317025325598163157680570734884549079711253074623040132651783184930653501763918749536802661479040594590302208, 63859133737087389224239564078130393832840170974519884817392973841486942015480581565768845835740550245516433246429180054464233698475248440135331795401892612873218613649145473905311521939546794554623040987984421009344960300280772480293292799281560270860138474308155053840812118086506273954777270107934402031514836687422523572684630437139709633192524604929510642369206274851575439706034847377992823721369937868540193433040205797275544294963262876513088959352220908356258924398758945679131566440569738535034989555506811167010547052788580352],[(114, 7462400183686016057267471647391817387211539230494144407968164349660599982778831543524760982914095982352359993296198144125107534114149661), (114, 97862966517952123069339620253462381347445683465979328155478507872752611441882698257219772915438439448972198628675415610989542215496848797), (114, 4555045286503588495070176415839799249796973787744872166842203552938042830325239850219996780059041720109309918631563805602081739141372829), (114, 7462400183686016057267471647391817387211539230494144407968164349660599982778831543524760982914095982352360004515029750148866275387463581), (114, 97862966517952123069339620253462381347445683465979328155478507872752611441882698257219772915438439448972198628675415610989542215496848861)]⟩]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem tested290_300 : batch 290 sheets290_300 = true := by decide +kernel

end SunTail
end
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H4_R1.H4 := by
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
    by_cases h230 : k ≤ 249
    · refine ⟨230, sheets230_249, by omega, ?_, tested230_249⟩
      change k < 230+20
      omega
    by_cases h250 : k ≤ 269
    · refine ⟨250, sheets250_269, by omega, ?_, tested250_269⟩
      change k < 250+20
      omega
    by_cases h270 : k ≤ 289
    · refine ⟨270, sheets270_289, by omega, ?_, tested270_289⟩
      change k < 270+20
      omega
    by_cases h290 : k ≤ 300
    · refine ⟨290, sheets290_300, by omega, ?_, tested290_300⟩
      change k < 290+11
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
