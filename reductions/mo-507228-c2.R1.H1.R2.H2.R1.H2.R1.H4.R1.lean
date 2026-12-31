import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Fin

-- Scott Patterson with OpenAI Codex. The divisor and slot lemmas adapt
-- SunReduction, commit 5cb1ddc, crediting @yxchen-leo and @para1lel.
-- The nearest block construction is separated from filling the free slots.
-- This file uses the direct weighted version of the 12 to 16 reduction.
open Finset
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1

private lemma slotCap_dvd_W {k t : ℕ} (i : Fin k) :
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

/-- If h*d divides the factorial for every h up to half the length,
then every prime below k occurs to sufficient order in the complement. -/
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

/-- The criterion suffices at every free site in every positive block. -/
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

/-- The lower envelope for free complementary products. -/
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

def H1 : Prop := ∀ n : ℕ, (15:ℕ).factorial ≤ n →
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin 15 → ℕ,
      (∀ i, 0 < a i) ∧ (∑ i, a i) ≤ (14:ℕ).factorial ∧
      (∑ i, a i*(r+i.val)) = n ∧
      univ.lcm (fun i => a i*(r+i.val)) = ∏ i : Fin 15, (r+i.val)

def H2 : Prop := ∀ n : ℕ, (16:ℕ).factorial ≤ n →
    ∃ r : ℕ, 0 < r ∧ ∃ (a : Fin 16 → ℕ) (R B : ℕ),
      (∀ i, a i ≠ 0 → a i ∣ i.val.factorial * (15-i.val).factorial) ∧
      (∀ p : ℕ, p.Prime → p < 16 → ∃ j : Fin 16, a j ≠ 0 ∧
        (∀ i : Fin 16, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (j.val.factorial * (15-j.val).factorial).factorization p ∣ a j) ∧
      (∑ i, a i) + R ≤ (15:ℕ).factorial ∧
      ((∑ i, a i) + R)*r + (∑ i, i.val * a i) + B = n ∧
      (let P := (univ.filter (fun i => a i ≠ 0)).card
       (P ≤ 6 ∧ 1500000 ≤ R ∧ R ≤ 9800000 ∧ 13*R ≤ 2*B ∧ 2*B ≤ 17*R) ∨
       (P ≤ 5 ∧ 1000000 ≤ R ∧ R ≤ 26000000 ∧ 11*R ≤ 2*B ∧ 2*B ≤ 19*R) ∨
       (P ≤ 4 ∧ 2000000 ≤ R ∧ R ≤ 300000000 ∧ 9*R ≤ 2*B ∧ 2*B ≤ 21*R))

def H3 : Prop := ∀ (a : Fin 16 → ℕ) (R B : ℕ),
    (let P := (univ.filter (fun i => a i ≠ 0)).card
     (P ≤ 6 ∧ 1500000 ≤ R ∧ R ≤ 9800000 ∧ 13*R ≤ 2*B ∧ 2*B ≤ 17*R) ∨
     (P ≤ 5 ∧ 1000000 ≤ R ∧ R ≤ 26000000 ∧ 11*R ≤ 2*B ∧ 2*B ≤ 19*R) ∨
     (P ≤ 4 ∧ 2000000 ≤ R ∧ R ≤ 300000000 ∧ 9*R ≤ 2*B ∧ 2*B ≤ 21*R)) →
    ∃ f : Fin 16 → ℕ, (∀ i, a i = 0 → 0 < f i ∧ f i ∣ 12454041600) ∧
      (∀ i, a i ≠ 0 → f i = 0) ∧ (∑ i, f i) = R ∧ (∑ i, i.val * f i) = B


theorem main : H1 → H2 → H3 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1.H4 := by
  intro short choose fill k n hk hi hn
  by_cases eq : k = 15
  · subst k
    exact short n hn
  have hk16 : k = 16 := by omega
  subst k
  obtain ⟨r,hr,a,R,B,paid,protect,small,em,inside⟩ := choose n hn
  obtain ⟨f,pos,zero,mass,moment⟩ := fill a R B inside
  have valid : ∀ i : Fin 16, 0 < a i + f i ∧
      a i + f i ∣ ∏ j ∈ univ.erase i, (r+j.val) := by
    intro i
    by_cases ha : a i = 0
    · rw [ha, zero_add]
      refine ⟨(pos i ha).1, (pos i ha).2.trans ?_⟩
      have G : Nat.gcd (16-1:ℕ).factorial
          ((16:ℕ).factorial / (Icc 1 (16/2:ℕ)).lcm id) = 12454041600 := by decide +kernel
      rw [← G]
      apply free_divisor hr i
      intro p hp pk
      obtain ⟨j,hj,mx,_⟩ := protect p hp pk
      exact ⟨j, fun h => hj (h.symm ▸ ha), mx i⟩
    · rw [zero i ha,add_zero]
      exact ⟨Nat.pos_of_ne_zero ha,(paid i ha).trans (slotCap_dvd_W i)⟩
  refine ⟨r,hr,fun i => a i + f i, fun i => (valid i).1, ?_, ?_,
    OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1.lift_coefficients (by decide) hr _ valid ?_⟩
  · rw [sum_add_distrib,mass]
    exact small
  · simp only [mul_add, sum_add_distrib, ← sum_mul, add_mul, mass]
    simp_rw [mul_comm (a _) (_ : Fin 16).val, mul_comm (f _) (_ : Fin 16).val]
    rw [moment]
    rw [add_mul] at em
    omega
  · intro p hp pk
    obtain ⟨j,hj,mx,d⟩ := protect p hp pk
    exact ⟨j,mx,by rw [zero j hj,add_zero]; exact d⟩

end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1
