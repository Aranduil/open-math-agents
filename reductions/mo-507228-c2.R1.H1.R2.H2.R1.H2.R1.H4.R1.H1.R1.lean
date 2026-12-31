import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Fin

-- Scott Patterson with OpenAI Codex, adapting SunFree17, SunFree18 and
-- SunReduction, commit 5cb1ddc. Lifting follows @yxchen-leo and @para1lel.
-- Omit the site carrying the only multiple of 13 in the marked case.
open Finset
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1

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
theorem short_prime {k d r p : ℕ} {i : Fin k} (hr : 0 < r) (h : 
      ∃ j : Fin k, j ≠ i ∧ (r+i.val).factorization p ≤ (r+j.val).factorization p)
    (hD : ∀ h : ℕ, 0 < h → h ≤ k/2 → h * d ∣ k.factorial)
    (hp : p.Prime) (_hlt : p < k) :
    d.factorization p ≤ ((∏ j ∈ univ.erase i, (r+j.val))).factorization p := by
  obtain ⟨j,hji,hmax⟩ := h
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

private theorem marked_div {r : ℕ} (hr : 0 < r) (t : Fin 15)
    (h : ∀ p : ℕ, p.Prime → p < 15 → p ≠ 13 → ∃ j : Fin 15, j ≠ t ∧
         (r+t.val).factorization p ≤ (r+j.val).factorization p) :
    239500800 ∣ ∏ j ∈ univ.erase t, (r+j.val) := by
  have hm : 239500800 ∣ (14:ℕ).factorial := by decide +kernel
  have hd : 0 < (239500800:ℕ) := by decide
  have hD : ∀ h : Fin 8, h.val * 239500800 ∣ (15:ℕ).factorial ∨ h.val = 0 := by
    decide +kernel
  have hco : 0 < (∏ j ∈ univ.erase t, (r+j.val)) := Finset.prod_pos (fun _ _ => by omega)
  rw [← Nat.factorization_le_iff_dvd hd.ne' hco.ne']
  intro p
  by_cases hp : p.Prime
  · by_cases eq : p = 13
    · subst p
      have eq13 : (239500800:ℕ).factorization 13 = 0 := by decide +kernel
      rw [eq13]
      exact Nat.zero_le _
    by_cases lt : p < 15
    · apply short_prime hr (h p hp lt eq) _ hp lt
      intro v hv vu
      exact (hD ⟨v,by omega⟩).resolve_right hv.ne'
    · have le := (Nat.factorization_le_iff_dvd hd.ne' (Nat.factorial_ne_zero _)).mpr hm p
      have hz : (14:ℕ).factorial.factorization p = 0 :=
        Nat.factorization_factorial_eq_zero_of_lt (by omega)
      exact le.trans (hz.le.trans (Nat.zero_le _))
  · exact (Nat.factorization_eq_zero_of_not_prime _ hp).le.trans (Nat.zero_le _)

def H1 : Prop := ∀ n : ℕ, (15:ℕ).factorial ≤ n →
    ∃ r : ℕ, 0 < r ∧ ∃ (a : Fin 15 → ℕ) (R B : ℕ),
      (∀ i, a i ≠ 0 → a i ∣ i.val.factorial * (14-i.val).factorial) ∧
      (∀ p : ℕ, p.Prime → p < 15 → p ≠ 13 → ∃ j : Fin 15, a j ≠ 0 ∧
        (∀ i : Fin 15, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (j.val.factorial * (14-j.val).factorial).factorization p ∣ a j) ∧
      (∑ i, a i) + R ≤ (14:ℕ).factorial ∧
      ((∑ i, a i) + R)*r + (∑ i, i.val * a i) + B = n ∧
      (let P := (univ.filter (fun i => a i ≠ 0)).card
       ((∃ j : Fin 15, a j ≠ 0 ∧
          (∀ i : Fin 15, (r+i.val).factorization 13 ≤ (r+j.val).factorization 13) ∧
          13 ^ (j.val.factorial * (14-j.val).factorial).factorization 13 ∣ a j) ∧
        ((P ≤ 5 ∧ 180000 ≤ R ∧ R ≤ 6900000 ∧ 11*R ≤ 2*B ∧ 2*B ≤ 17*R) ∨
         (P ≤ 4 ∧ 550000 ≤ R ∧ R ≤ 25000000 ∧ 11*R ≤ 2*B ∧ 2*B ≤ 17*R) ∨
         (P ≤ 4 ∧ 680000 ≤ R ∧ R ≤ 14000000 ∧ 10*R ≤ 2*B ∧ 2*B ≤ 18*R) ∨
         (P ≤ 3 ∧ 900000 ≤ R ∧ R ≤ 190000000 ∧ 8*R ≤ 2*B ∧ 2*B ≤ 20*R))) ∨
       (P = 5 ∧ 180000 ≤ R ∧ R ≤ 5900000 ∧ 12*R ≤ 2*B ∧ 2*B ≤ 16*R ∧
        ∃ t : Fin 15, 2 ≤ t.val ∧ t.val ≤ 12 ∧ a t = 0 ∧
          (∀ i : Fin 15, 13 ∣ r+i.val ↔ i = t)))

def H2 : Prop := ∀ (a : Fin 15 → ℕ) (R B : ℕ),
    (let P := (univ.filter (fun i => a i ≠ 0)).card
     (P ≤ 5 ∧ 180000 ≤ R ∧ R ≤ 6900000 ∧ 11*R ≤ 2*B ∧ 2*B ≤ 17*R) ∨
     (P ≤ 4 ∧ 550000 ≤ R ∧ R ≤ 25000000 ∧ 11*R ≤ 2*B ∧ 2*B ≤ 17*R) ∨
     (P ≤ 4 ∧ 680000 ≤ R ∧ R ≤ 14000000 ∧ 10*R ≤ 2*B ∧ 2*B ≤ 18*R) ∨
     (P ≤ 3 ∧ 900000 ≤ R ∧ R ≤ 190000000 ∧ 8*R ≤ 2*B ∧ 2*B ≤ 20*R)) →
    ∃ f : Fin 15 → ℕ, (∀ i, a i = 0 → 0 < f i ∧ f i ∣ 3113510400) ∧
      (∀ i, a i ≠ 0 → f i = 0) ∧ (∑ i, f i) = R ∧ (∑ i, i.val * f i) = B

def H3 : Prop := ∀ (a : Fin 15 → ℕ) (R B : ℕ) (t : Fin 15),
    (univ.filter (fun i => a i ≠ 0)).card = 5 →
    180000 ≤ R → R ≤ 5900000 → 12*R ≤ 2*B → 2*B ≤ 16*R →
    2 ≤ t.val → t.val ≤ 12 → a t = 0 →
    ∃ f : Fin 15 → ℕ, (∀ i, a i = 0 → 0 < f i ∧ f i ∣ 3113510400) ∧
      f t ∣ 239500800 ∧ (∀ i, a i ≠ 0 → f i = 0) ∧
      (∑ i, f i) = R ∧ (∑ i, i.val * f i) = B

theorem main : H1 → H2 → H3 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1.H1 := by
  intro choose regular marked n hn
  obtain ⟨r,hr,a,R,B,paid,protect,small,em,inside⟩ := choose n hn
  have other (i : Fin 15) (hi : a i = 0) :
      ∀ p : ℕ, p.Prime → p < 15 → p ≠ 13 → ∃ j : Fin 15, j ≠ i ∧
         (r+i.val).factorization p ≤ (r+j.val).factorization p := by
    intro p hp pk ne
    obtain ⟨j,hj,mx,_⟩ := protect p hp pk ne
    exact ⟨j, fun h => hj (h.symm ▸ hi), mx i⟩
  have finish :
      ∃ f : Fin 15 → ℕ, (∀ i, a i = 0 → 0 < f i ∧ f i ∣ ∏ j ∈ univ.erase i, (r+j.val)) ∧
        (∀ i, a i ≠ 0 → f i = 0) ∧ (∑ i, f i) = R ∧ (∑ i, i.val * f i) = B ∧
        ∃ t : Fin 15, (∀ i : Fin 15, (r+i.val).factorization 13 ≤ (r+t.val).factorization 13) ∧
          13 ^ (t.val.factorial * (14-t.val).factorial).factorization 13 ∣ a t + f t := by
    have G : Nat.gcd (15-1:ℕ).factorial
        ((15:ℕ).factorial / (Icc 1 (15/2:ℕ)).lcm id) = 3113510400 := by decide +kernel
    rcases inside with ⟨⟨t,ht,mx,d⟩,band⟩ | ⟨cnt,l,u,v,w,t,tl,tu,ht,unique⟩
    · obtain ⟨f,pos,zero,mass,moment⟩ := regular a R B band
      refine ⟨f,?_,zero,mass,moment,t,mx,by rw [zero t ht,add_zero]; exact d⟩
      intro i hi
      refine ⟨(pos i hi).1,(pos i hi).2.trans ?_⟩
      rw [← G]
      apply OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1.free_divisor hr i
      intro p hp pk
      by_cases e : p = 13
      · subst p
        exact ⟨t,fun he => ht (he.symm ▸ hi),mx i⟩
      exact other i hi p hp pk e
    · obtain ⟨f,pos,dt,zero,mass,moment⟩ := marked a R B t cnt l u v w tl tu ht
      have mx (i : Fin 15) : (r+i.val).factorization 13 ≤ (r+t.val).factorization 13 := by
        by_cases he : i = t
        · subst i; exact le_rfl
        exact (Nat.factorization_eq_zero_of_not_dvd (mt (unique i).mp he)).le.trans (Nat.zero_le _)
      refine ⟨f,?_,zero,mass,moment,t,mx,?_⟩
      · intro i hi
        refine ⟨(pos i hi).1,?_⟩
        by_cases eq : i = t
        · subst i
          exact dt.trans (marked_div hr t (other t ht))
        apply (pos i hi).2.trans
        rw [← G]
        apply OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1.free_divisor hr i
        intro p hp pk
        by_cases e : p = 13
        · subst p
          exact ⟨t,Ne.symm eq,mx i⟩
        exact other i hi p hp pk e
      · have cheap : ∀ s : Fin 15, 2 ≤ s.val → s.val ≤ 12 →
            (s.val.factorial * (14-s.val).factorial).factorization 13 = 0 := by decide +kernel
        rw [cheap t tl tu,pow_zero]
        exact one_dvd _
  obtain ⟨f,pos,zero,mass,moment,t,mx,d⟩ := finish
  have valid : ∀ i : Fin 15, 0 < a i + f i ∧
      a i + f i ∣ ∏ j ∈ univ.erase i, (r+j.val) := by
    intro i
    by_cases ha : a i = 0
    · rw [ha,zero_add]
      exact pos i ha
    · rw [zero i ha,add_zero]
      exact ⟨Nat.pos_of_ne_zero ha,(paid i ha).trans (slotCap_dvd_W i)⟩
  refine ⟨r,hr,fun i => a i + f i,fun i => (valid i).1,?_,?_,
    OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1.lift_coefficients (by decide) hr _ valid ?_⟩
  · rw [sum_add_distrib,mass]
    exact small
  · simp only [mul_add, sum_add_distrib, ← sum_mul, add_mul, mass]
    simp_rw [mul_comm (a _) (_ : Fin 15).val, mul_comm (f _) (_ : Fin 15).val]
    rw [moment]
    rw [add_mul] at em
    omega
  · intro p hp pk
    by_cases e : p = 13
    · subst p
      exact ⟨t,mx,d⟩
    obtain ⟨j,hj,ma,dv⟩ := protect p hp pk e
    exact ⟨j,ma,by rw [zero j hj,add_zero]; exact dv⟩

end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1
