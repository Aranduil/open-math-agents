import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.ModEq

-- Scott Patterson (@scottypotty62-sketch) with OpenAI Codex.
-- Adapted from SunReduction and SunRows at commit 5cb1ddc.
-- LCM lemmas adapt @yxchen-leo PR 303083. Factorial-cap and difference
-- lemmas adapt @para1lel PR 318012.

/-!
A row covers a congruence class with a fixed vector of coefficients.
For each prime below k, its largest power at most k hits some entry
of every block. The gcd test marks all sites at which that power could
occur for the selected residue of the start. At every marked site the
coefficient must contain the entire prime part of its factorial bound.
This gives exact LCM at a maximizing site for each prime.
-/
open Finset
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1

/-- For a block whose entries divide the proposed common multiple W,
equality fails exactly if a common prime can be removed. -/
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

/-- A prime whose removal is possible from every complementary product
must divide two different members of the block. -/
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


/-- A certificate at one maximizing site per short prime suffices. -/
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

private lemma top_power {k r p : ℕ} (hr : 0 < r) (hp : p.Prime) (hk : 0 < k) (j : Fin k)
    (hmax : ∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) :
    p ^ Nat.log p k ∣ r + j.val := by
  let q := p ^ Nat.log p k
  have hq : 0 < q := pow_pos hp.pos _
  have hle : q ≤ k := Nat.pow_log_le_self p hk.ne'
  let i : Fin k := ⟨q - 1 - (r-1) % q, by have := Nat.mod_lt (r-1) hq; omega⟩
  have hz : q ∣ r + i.val := by
    apply Nat.dvd_of_mod_eq_zero
    have he : r + i.val = (r-1) + (i.val+1) := by omega
    rw [he, Nat.add_mod, Nat.add_mod_mod]
    have hh : (r-1) % q + (i.val+1) = q := by
      dsimp [i]
      have := Nat.mod_lt (r-1) hq
      omega
    rw [hh, Nat.mod_self]
  exact (hp.pow_dvd_iff_le_factorization (by omega)).mpr
    (((hp.pow_dvd_iff_le_factorization (by omega)).mp hz).trans (hmax i))

private lemma recover_start {n Z S R P : ℕ} (hs : 0 < S) (hz : Z < n)
    (he : n ≡ S * R + Z [MOD S * P]) :
    ∃ r : ℕ, 0 < r ∧ r ≡ R [MOD P] ∧ S*r + Z = n := by
  have hzero : n - Z ≡ S * R [MOD S * P] :=
    Nat.ModEq.add_right_cancel' Z (by rw [Nat.sub_add_cancel hz.le]; exact he)
  have hd : S ∣ n - Z := ((hzero.dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_right _ _))
  obtain ⟨r,hr⟩ := hd
  rw [hr] at hzero
  refine ⟨r, ?_, Nat.ModEq.mul_left_cancel' hs.ne' hzero, ?_⟩
  · by_contra! h
    rw [show r = 0 by omega, mul_zero] at hr
    omega
  · rw [← hr, Nat.sub_add_cancel hz.le]

theorem residue_moments (k n : ℕ) (hk : 12 ≤ k) (hn : k.factorial ≤ n)
    (h :
    ∃ T : ℕ, 0 < T ∧ ∀ z : ℕ, z < T →
      ∃ P R : ℕ, ∃ a : Fin k → ℕ, 0 < P ∧ R < P ∧
        (∀ i, 0 < a i ∧ a i ∣ i.val.factorial * (k-1-i.val).factorial) ∧
        (∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
          Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val →
          p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p ∣ a i) ∧
        (∑ i, a i) ≤ (k-1).factorial ∧ (∑ i, a i) * P ∣ T ∧
        z ≡ (∑ i, a i) * R + (∑ i, a i * i.val) [MOD (∑ i, a i) * P]) :
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
    (∀ i, 0 < a i ∧ a i ∣ ∏ j ∈ univ.erase i, (r+j.val)) ∧
    (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) ∧
    (∑ i, a i) ≤ (k-1).factorial ∧
    (∑ i, a i) * r + (∑ i, a i * i.val) = n := by
  obtain ⟨T,ht,all⟩ := h
  obtain ⟨P,R,a,_,_,ha,mask,hm,hd,he⟩ := all (n%T) (Nat.mod_lt n ht)
  let S := ∑ i, a i
  let Z := ∑ i, a i * i.val
  have hs : 0 < S := (ha ⟨0,by omega⟩).1.trans_le
    (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ _))
  have hz : Z < n := by
    calc
      Z ≤ S * (k-1) := by
        unfold S Z
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (by omega))
      _ < S * k := Nat.mul_lt_mul_of_pos_left (by omega) hs
      _ ≤ (k-1).factorial * k := Nat.mul_le_mul_right _ hm
      _ = k.factorial := by rw [mul_comm, Nat.mul_factorial_pred (by omega)]
      _ ≤ n := hn
  obtain ⟨r,hr,heq,hz'⟩ := recover_start hs hz (((Nat.mod_modEq n T).symm.of_dvd hd).trans he)
  refine ⟨r,hr,a,fun i => ⟨(ha i).1, (ha i).2.trans (slotCap_dvd_W i)⟩,?_,hm,hz'⟩
  intro p hp hpk
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,by omega⟩, mem_univ _⟩
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i : Fin k => (r+i.val).factorization p) hne
  have mx (i : Fin k) : (r+i.val).factorization p ≤ (r+j.val).factorization p :=
    hj i (mem_univ i)
  refine ⟨j,mx,mask p hp hpk j ?_⟩
  exact ((heq.add_right j.val).dvd_iff (Nat.gcd_dvd_left _ _)).mp
    ((Nat.gcd_dvd_right _ _).trans (top_power hr hp (by omega) j mx))

theorem weighted_of_cover (k : ℕ) (h3 :
    ∃ T : ℕ, 0 < T ∧ ∀ z : ℕ, z < T →
      ∃ P R : ℕ, ∃ a : Fin k → ℕ, 0 < P ∧ R < P ∧
        (∀ i, 0 < a i ∧ a i ∣ i.val.factorial * (k-1-i.val).factorial) ∧
        (∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
          Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val →
          p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p ∣ a i) ∧
        (∑ i, a i) ≤ (k-1).factorial ∧ (∑ i, a i) * P ∣ T ∧
        z ≡ (∑ i, a i) * R + (∑ i, a i * i.val) [MOD (∑ i, a i) * P]) (hk : 12 ≤ k)
    (n : ℕ) (hn : k.factorial ≤ n) :
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
      (∀ i, 0 < a i) ∧ (∑ i, a i) ≤ (k-1).factorial ∧
      (∑ i, a i*(r+i.val)) = n ∧
      univ.lcm (fun i => a i*(r+i.val)) = ∏ i : Fin k, (r+i.val) := by
  obtain ⟨r,hr,a,ha,hm,hs,hz⟩ := residue_moments k n hk hn h3
  refine ⟨r,hr,a,fun i => (ha i).1,hs,?_,lift_coefficients (by omega) hr a ha hm⟩
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  exact hz

def H1 : Prop :=
  let k : ℕ := 12
    ∃ T : ℕ, 0 < T ∧ ∀ z : ℕ, z < T →
      ∃ P R : ℕ, ∃ a : Fin k → ℕ, 0 < P ∧ R < P ∧
        (∀ i, 0 < a i ∧ a i ∣ i.val.factorial * (k-1-i.val).factorial) ∧
        (∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
          Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val →
          p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p ∣ a i) ∧
        (∑ i, a i) ≤ (k-1).factorial ∧ (∑ i, a i) * P ∣ T ∧
        z ≡ (∑ i, a i) * R + (∑ i, a i * i.val) [MOD (∑ i, a i) * P]

def H2 : Prop :=
  let k : ℕ := 13
    ∃ T : ℕ, 0 < T ∧ ∀ z : ℕ, z < T →
      ∃ P R : ℕ, ∃ a : Fin k → ℕ, 0 < P ∧ R < P ∧
        (∀ i, 0 < a i ∧ a i ∣ i.val.factorial * (k-1-i.val).factorial) ∧
        (∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
          Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val →
          p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p ∣ a i) ∧
        (∑ i, a i) ≤ (k-1).factorial ∧ (∑ i, a i) * P ∣ T ∧
        z ≡ (∑ i, a i) * R + (∑ i, a i * i.val) [MOD (∑ i, a i) * P]

def H3 : Prop :=
  let k : ℕ := 14
    ∃ T : ℕ, 0 < T ∧ ∀ z : ℕ, z < T →
      ∃ P R : ℕ, ∃ a : Fin k → ℕ, 0 < P ∧ R < P ∧
        (∀ i, 0 < a i ∧ a i ∣ i.val.factorial * (k-1-i.val).factorial) ∧
        (∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
          Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val →
          p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p ∣ a i) ∧
        (∑ i, a i) ≤ (k-1).factorial ∧ (∑ i, a i) * P ∣ T ∧
        z ≡ (∑ i, a i) * R + (∑ i, a i * i.val) [MOD (∑ i, a i) * P]

/-- Direct weighted tail. A new proof for either order can be combined
with a row cover for the other order by applying weighted_of_cover. -/
def H4 : Prop := ∀ k n : ℕ, 15 ≤ k → k ≤ 16 → k.factorial ≤ n →
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
      (∀ i, 0 < a i) ∧ (∑ i, a i) ≤ (k-1).factorial ∧
      (∑ i, a i*(r+i.val)) = n ∧
      univ.lcm (fun i => a i*(r+i.val)) = ∏ i : Fin k, (r+i.val)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1.H2 := by
  intro h12 h13 h14 h15 k n hk hi hn
  by_cases ge15 : 15 ≤ k
  · exact h15 k n ge15 hi hn
  apply weighted_of_cover k _ hk n hn
  by_cases h12k : k = 12
  · subst k
    exact h12
  by_cases h13k : k = 13
  · subst k
    exact h13
  have h14k : k = 14 := by omega
  subst k
  exact h14

end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1
