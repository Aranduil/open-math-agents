import OMAStatements.S_oeis_a366908
import Mathlib

-- Reduction oeis-a366908.R3
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A366908
-- The greedy list lemmas and prime eligibility argument below are
-- adapted from @rongou, reductions/oeis-a366908.R2.lean.
namespace OMA.R_oeis_a366908_R3

open ArithmeticFunction ArithmeticFunction.vonMangoldt Finset

/- Removing the smooth successors costs only a finite amount of
logarithmic weight. This lets us use just one residue class mod p,
without an auxiliary modulus depending on the omitted number. -/
lemma smooth_weight (N : ℕ) :
    Summable ((Nat.smoothNumbers N).indicator (fun n : ℕ => (Real.sqrt n)⁻¹)) := by
  let f (n : ℕ) := (Real.sqrt n)⁻¹
  have one : f 1 = 1 := by simp [f]
  have mul (m n : ℕ) : f (m*n) = f m*f n := by
    simp [f, Real.sqrt_mul (by positivity : (0:ℝ) ≤ m),mul_comm]
  have pw (p i : ℕ) : f (p^i) = f p ^ i := by
    induction i with
    | zero => simp [one]
    | succ i ih => rw [pow_succ,mul,ih,pow_succ]
  have geo {p : ℕ} (hp : p.Prime) : Summable fun i => ‖f (p^i)‖ := by
    have h : 1 < Real.sqrt p := by
      simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1)
        (by exact_mod_cast hp.one_lt : (1:ℝ) < p)
    simp only [pw,norm_pow,Real.norm_eq_abs,abs_of_nonneg (by unfold f; positivity : 0 ≤ f p)]
    exact summable_geometric_of_lt_one (by unfold f; positivity) (inv_lt_one_of_one_lt₀ h)
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    one (fun {m n} _ => mul m n) geo N).1
  apply summable_subtype_iff_indicator.mp
  have pn (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  change Summable (fun n : Nat.smoothNumbers N => f n)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (pn _)] using hs

lemma log_bound {n : ℕ} (hn : 1 ≤ n) :
    Real.log n / n ≤ 4 * (Real.sqrt (↑(n+1 : ℕ)))⁻¹ := by
  have nh : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos pos)
  rw [Real.log_sqrt pos.le] at h
  have b : Real.sqrt (↑(n+1 : ℕ)) ≤ 2*Real.sqrt n := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    push_cast
    nlinarith [Real.sq_sqrt pos.le]
  rw [← div_eq_mul_inv,div_le_div_iff₀ pos (by positivity)]
  have l : Real.log n ≤ 2*Real.sqrt n := by linarith
  have a := mul_le_mul l b (Real.sqrt_nonneg _) (by positivity)
  nlinarith only [a,Real.sq_sqrt pos.le]

lemma summable_shift (N : ℕ) :
    Summable (fun n : ℕ => if n+1 ∈ Nat.smoothNumbers N then
      4*(Real.sqrt (↑(n+1 : ℕ)))⁻¹ else 0) := by
  have h := ((summable_nat_add_iff 1).mpr (smooth_weight N)).mul_left (4:ℝ)
  simpa [Set.indicator,apply_ite] using h

lemma reciprocal_step {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    t * (1/(n:ℝ)) * (n:ℝ)^(-t) ≤ (↑(n-1 : ℕ):ℝ)^(-t) - (n:ℝ)^(-t) := by
  have h : (1:ℝ) < n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  have r : -1 ≤ -1/(n:ℝ) := (le_div_iff₀ pos).mpr (by linarith)
  have s := rpow_one_add_le_one_add_mul_self r ht.le hu
  rw [show (1:ℝ) + -1/n = ((n:ℝ)-1)/n by field_simp; ring,
    Real.div_rpow (by linarith) pos.le] at s
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,Real.rpow_neg pos.le,
    Real.rpow_neg (by linarith : (0:ℝ) ≤ n-1)]
  let x := ((n:ℝ)-1)^t
  let y := (n:ℝ)^t
  have xp : 0 < x := Real.rpow_pos_of_pos (by linarith) _
  have yp : 0 < y := by unfold y; positivity
  change x/y ≤ _ at s
  change t * (1/(n:ℝ)) * y⁻¹ ≤ x⁻¹-y⁻¹
  have m : x ≤ y := Real.rpow_le_rpow (by linarith) (by linarith) ht.le
  have a : t*(1/(n:ℝ)) ≤ (y-x)/y := by rw [sub_div,div_self yp.ne']; rw [neg_div,mul_neg] at s; linarith
  calc
    _ ≤ ((y-x)/y)*x⁻¹ := mul_le_mul a (by simpa only [one_div] using one_div_le_one_div_of_le xp m)
      (by positivity) (by have := sub_nonneg.mpr m; positivity)
    _ = _ := by field_simp

lemma reciprocal_sum (N : ℕ) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    ∑ i ∈ range N, (1/((i:ℝ)+1))*((i:ℝ)+1)^(-t) ≤ 1 + 1/t := by
  cases N with
  | zero => simp; positivity
  | succ n =>
    suffices h : t * (∑ i ∈ range (n+1), (1/((i:ℝ)+1))*((i:ℝ)+1)^(-t)) +
        ((n:ℝ)+1)^(-t) ≤ t+1 by
      have := Real.rpow_nonneg (by positivity : (0:ℝ) ≤ n+1) (-t)
      apply le_of_mul_le_mul_left _ ht
      rw [mul_add,mul_one,mul_one_div_cancel ht.ne']
      linarith
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add]
      have e := reciprocal_step (n:=n+2) (by omega) ht hu
      rw [show n+2-1=n+1 by omega] at e
      push_cast at e ⊢
      rw [show (n:ℝ)+1+1=n+2 by ring]
      linarith

/-- Abel comparison with an additive constant on every prefix. -/
lemma compare_prefix {f g w : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (bd : ∀ N, (∑ i ∈ range N, f i) ≤ C + ∑ i ∈ range N, g i)
    (pos : ∀ i, 0 ≤ w i) (le : w 0 ≤ 1) (mono : Antitone w) (N : ℕ) :
    (∑ i ∈ range N, f i*w i) ≤ C + ∑ i ∈ range N, g i*w i := by
  have key (n : ℕ) :
      (∑ i ∈ range n, f i*w i) +
      (C + (∑ i ∈ range n, g i) - (∑ i ∈ range n, f i))*w n ≤
      C + ∑ i ∈ range n, g i*w i := by
    induction n with
    | zero => simpa using mul_le_of_le_one_right hC le
    | succ n ih =>
      have h := mul_le_mul_of_nonneg_left (mono (Nat.le_succ n))
        (sub_nonneg.mpr (bd (n+1)))
      simp only [sum_range_succ] at h ⊢
      linarith
  have h := mul_nonneg (sub_nonneg.mpr (bd N)) (pos N)
  linarith [key N]

/- Any uniform affine majorant in harmonic time for the progression
weights has slope at least 1/φ(p). No prime number theorem is required. -/
set_option maxHeartbeats 1000000 in
lemma minimum_slope {p : ℕ} [NeZero p] (a : ZMod p) (unit : IsUnit a)
    {C e : ℝ} (hc : 0 ≤ C) (he : 0 ≤ e)
    (bd : ∀ N, (∑ i ∈ range N, residueClass a (i+1) / ((i:ℝ)+1)) ≤
      C + ∑ i ∈ range N, e * (1/((i:ℝ)+1))) :
    (p.totient:ℝ)⁻¹ ≤ e := by
  obtain ⟨D,low⟩ := LSeries_residueClass_lower_bound unit
  have core (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) :
      (p.totient:ℝ)⁻¹ ≤ e + (C+e+D)*t := by
    have lower := low (x:=1+t) ⟨by linarith, by linarith⟩
    rw [show 1+t-1=t by ring] at lower
    have summ : Summable (fun n : ℕ => residueClass a n / (n:ℝ)^(1+t)) :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt
        ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by norm_cast; linarith))
    have top : ∑' n : ℕ, residueClass a n / (n:ℝ)^(1+t) ≤ C+e*(1+1/t) := by
      rw [summ.tsum_eq_zero_add]
      simp only [residueClass_apply_zero,zero_div,zero_add]
      apply ((summable_nat_add_iff 1).mpr summ).tsum_le_of_sum_range_le
      intro N
      let w (i : ℕ) := ((i:ℝ)+1)^(-t)
      have pos (i : ℕ) : 0 ≤ w i := by unfold w; positivity
      have anti : Antitone w := by
        intro i j h
        unfold w
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < ((i:ℝ)+1)^t)
          (Real.rpow_le_rpow (by positivity) (by gcongr) ht.le)
      have est := compare_prefix hc bd pos (by simp [w]) anti N
      apply le_trans _ (est.trans _)
      · apply le_of_eq
        apply sum_congr rfl
        intro i _
        simp only [w,Nat.cast_add,Nat.cast_one,Real.rpow_add (by positivity : 0 < (i:ℝ)+1),
          Real.rpow_one,Real.rpow_neg (by positivity : 0 ≤ (i:ℝ)+1),div_eq_mul_inv,mul_inv_rev]
        ring
      apply add_le_add_right
      simp only [w,mul_assoc,← mul_sum]
      exact mul_le_mul_of_nonneg_left (reciprocal_sum N ht hu) he
    have h := sub_le_iff_le_add.mp (lower.trans top)
    have main := (div_le_iff₀ ht).mp h
    apply main.trans
    exact le_of_eq (by field_simp; ring)
  by_contra! bad
  let L := |C+e+D|+1
  have lp : 0 < L := by unfold L; positivity
  let t := min 1 (((p.totient:ℝ)⁻¹-e)/L)
  have tp : 0 < t := lt_min (by norm_num) (div_pos (by linarith) lp)
  have st : t*L ≤ (p.totient:ℝ)⁻¹-e := (le_div_iff₀ lp).mp (min_le_right _ _)
  have m : C+e+D < L := lt_of_le_of_lt (le_abs_self _) (by unfold L; linarith)
  nlinarith only [core t tp (min_le_left _ _),st,mul_lt_mul_of_pos_left m tp]

/- This part uses the list and eligibility proofs of the earlier R2
reduction. Only the one-prime consequence of eligibility is needed. -/
lemma a_one : S_oeis_a366908.a 1 = 1 := rfl

lemma a_succ_succ (k : ℕ) :
    S_oeis_a366908.a (k + 2) = S_oeis_a366908.next (k + 2) (S_oeis_a366908.terms k) := rfl

lemma mem_terms (k m : ℕ) :
    m ∈ S_oeis_a366908.terms k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ S_oeis_a366908.a i = m := by
  induction k with
  | zero =>
    constructor
    · intro h
      have hm : m = 1 := by simpa [S_oeis_a366908.terms] using h
      exact ⟨1, le_refl 1, le_refl 1, by rw [hm]; rfl⟩
    · rintro ⟨i, h1, h2, rfl⟩
      have hi : i = 1 := by omega
      subst hi
      simp [S_oeis_a366908.terms, S_oeis_a366908.a]
  | succ k ih =>
    have hT : S_oeis_a366908.terms (k + 1) =
        S_oeis_a366908.next (k + 2) (S_oeis_a366908.terms k) :: S_oeis_a366908.terms k := rfl
    rw [hT, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, h1, h2, h3⟩)
      · exact ⟨k + 2, by omega, by omega, by rw [a_succ_succ]; exact h.symm⟩
      · exact ⟨i, h1, by omega, h3⟩
    · rintro ⟨i, h1, h2, h3⟩
      rcases Nat.lt_or_ge i (k + 2) with h | h
      · exact Or.inr ⟨i, h1, by omega, h3⟩
      · have hi : i = k + 2 := by omega
        subst hi
        left
        rw [← h3, a_succ_succ]

lemma step_spec_of (k : ℕ)
    (hr : ∃ r : ℕ, r.Prime ∧ r ∣ k + 2 ∧ ¬ r ∣ S_oeis_a366908.a (k + 1)) :
    0 < S_oeis_a366908.a (k + 2) ∧ S_oeis_a366908.a (k + 2) ∉ S_oeis_a366908.terms k ∧
      S_oeis_a366908.a (k + 2) ≠ k + 2 ∧ 1 < Nat.gcd (S_oeis_a366908.a (k + 2)) (k + 2) ∧
      Nat.gcd (S_oeis_a366908.a (k + 2)) (S_oeis_a366908.a (k + 1)) = 1 ∧
      ¬ (k + 3).primeFactors ⊆ (S_oeis_a366908.a (k + 2)).primeFactors := by
  obtain ⟨r, hrp, hrd, hra⟩ := hr
  have hne : {m : ℕ | 0 < m ∧ m ∉ S_oeis_a366908.terms k ∧ m ≠ k + 2 ∧
      1 < Nat.gcd m (k + 2) ∧ Nat.gcd m ((S_oeis_a366908.terms k).headD 0) = 1 ∧
      ¬ (k + 2 + 1).primeFactors ⊆ m.primeFactors}.Nonempty := by
    have hmem : ∀ y ∈ S_oeis_a366908.terms k,
        y ≤ (S_oeis_a366908.terms k).toFinset.sup id := by
      intro y hy
      exact Finset.le_sup (f := id) (List.mem_toFinset.mpr hy)
    have hlt : (S_oeis_a366908.terms k).toFinset.sup id + (k + 2) + 1 <
        r ^ ((S_oeis_a366908.terms k).toFinset.sup id + (k + 2) + 1) :=
      Nat.lt_pow_self hrp.one_lt
    refine ⟨r ^ ((S_oeis_a366908.terms k).toFinset.sup id + (k + 2) + 1),
      pow_pos hrp.pos _, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have := hmem _ h
      omega
    · omega
    · have hd : r ∣ Nat.gcd (r ^ ((S_oeis_a366908.terms k).toFinset.sup id + (k + 2) + 1))
          (k + 2) := Nat.dvd_gcd (dvd_pow_self r (Nat.succ_ne_zero _)) hrd
      have hpos : 0 < Nat.gcd (r ^ ((S_oeis_a366908.terms k).toFinset.sup id + (k + 2) + 1))
          (k + 2) := Nat.gcd_pos_of_pos_right _ (by omega)
      have h1 := Nat.le_of_dvd hpos hd
      have h2 := hrp.two_le
      omega
    · have hc : Nat.Coprime r (S_oeis_a366908.a (k + 1)) :=
        (Nat.Prime.coprime_iff_not_dvd hrp).mpr hra
      exact Nat.Coprime.pow_left _ hc
    · intro hsub
      have hs : (k + 2 + 1).minFac ∈ (k + 2 + 1).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
      have hin := hsub hs
      rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hrp, Finset.mem_singleton] at hin
      have h1 : r ∣ k + 2 + 1 := hin ▸ Nat.minFac_dvd _
      have h2 : r ∣ 1 := (Nat.dvd_add_right hrd).mp h1
      exact hrp.one_lt.ne' (Nat.dvd_one.mp h2)
  exact Nat.sInf_mem hne

lemma step_spec (k : ℕ) :
    0 < S_oeis_a366908.a (k + 2) ∧ S_oeis_a366908.a (k + 2) ∉ S_oeis_a366908.terms k ∧
      S_oeis_a366908.a (k + 2) ≠ k + 2 ∧ 1 < Nat.gcd (S_oeis_a366908.a (k + 2)) (k + 2) ∧
      Nat.gcd (S_oeis_a366908.a (k + 2)) (S_oeis_a366908.a (k + 1)) = 1 ∧
      ¬ (k + 3).primeFactors ⊆ (S_oeis_a366908.a (k + 2)).primeFactors := by
  induction k with
  | zero =>
    exact step_spec_of 0 ⟨2, Nat.prime_two, by norm_num, by rw [a_one]; norm_num⟩
  | succ j ih =>
    apply step_spec_of
    obtain ⟨hpos, -, -, -, -, hsub⟩ := ih
    rw [Finset.not_subset] at hsub
    obtain ⟨r, hr1, hr2⟩ := hsub
    have hr := Nat.mem_primeFactors.mp hr1
    refine ⟨r, hr.1, hr.2.1, ?_⟩
    intro hd
    exact hr2 (Nat.mem_primeFactors.mpr ⟨hr.1, hd, hpos.ne'⟩)

lemma step_le (k m : ℕ) (h1 : 0 < m) (h2 : m ∉ S_oeis_a366908.terms k)
    (h3 : m ≠ k + 2) (h4 : 1 < Nat.gcd m (k + 2))
    (h5 : Nat.gcd m (S_oeis_a366908.a (k + 1)) = 1)
    (h6 : ¬ (k + 3).primeFactors ⊆ m.primeFactors) : S_oeis_a366908.a (k + 2) ≤ m := by
  have hm : m ∈ {m : ℕ | 0 < m ∧ m ∉ S_oeis_a366908.terms k ∧ m ≠ k + 2 ∧
      1 < Nat.gcd m (k + 2) ∧ Nat.gcd m ((S_oeis_a366908.terms k).headD 0) = 1 ∧
      ¬ (k + 2 + 1).primeFactors ⊆ m.primeFactors} := ⟨h1, h2, h3, h4, h5, h6⟩
  exact Nat.sInf_le hm

lemma a_pos (n : ℕ) (hn : 1 ≤ n) : 0 < S_oeis_a366908.a n := by
  rcases n with _ | _ | k
  · omega
  · show 0 < S_oeis_a366908.a 1
    rw [a_one]
    exact Nat.one_pos
  · exact (step_spec k).1

lemma a_ne (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
    S_oeis_a366908.a i ≠ S_oeis_a366908.a j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  intro h
  exact (step_spec k).2.1 ((mem_terms k _).mpr ⟨i, hi, by omega, h⟩)

lemma eligible (q : ℕ) (hq : q.Prime) (unblocked : ¬ q ∣ S_oeis_a366908.a (2*q-1)) :
    S_oeis_a366908.a (2*q) ≤ q := by
  have h11 := hq.two_le
  obtain ⟨k, hk⟩ : ∃ k, 2 * q = k + 2 := ⟨2 * q - 2, by omega⟩
  have hk1 : k + 1 = 2 * q - 1 := by omega
  have hle : S_oeis_a366908.a (k + 2) ≤ q := by
    apply step_le k q hq.pos
    · intro hmem
      obtain ⟨i, hi1, hi2, hi3⟩ := (mem_terms k q).mp hmem
      rcases i with _ | _ | j
      · omega
      · have h0 : S_oeis_a366908.a 1 = q := hi3
        rw [a_one] at h0
        omega
      · have hs := step_spec j
        have hi3' : S_oeis_a366908.a (j + 2) = q := hi3
        rw [hi3'] at hs
        have hdvd : q ∣ j + 2 := by
          by_contra hnd
          have hc : Nat.gcd q (j + 2) = 1 := (Nat.Prime.coprime_iff_not_dvd hq).mpr hnd
          have h4 := hs.2.2.2.1
          omega
        obtain ⟨c, hc⟩ := hdvd
        have hc1 : c = 1 := by
          rcases c with _ | _ | c
          · omega
          · rfl
          · exfalso
            have : q * 2 ≤ q * (c + 1 + 1) := Nat.mul_le_mul_left q (by omega)
            omega
        subst hc1
        exact hs.2.2.1 (by omega)
    · omega
    · have hg : Nat.gcd q (k + 2) = q := by
        rw [← hk]
        exact Nat.gcd_eq_left (dvd_mul_left q 2)
      rw [hg]
      exact hq.one_lt
    · rw [hk1]
      exact (Nat.Prime.coprime_iff_not_dvd hq).mpr unblocked
    · intro hsub
      have hk3 : k + 3 = 2 * q + 1 := by omega
      have hs : (k + 3).minFac ∈ (k + 3).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
      have hin := hsub hs
      rw [hq.primeFactors, Finset.mem_singleton] at hin
      have hd : q ∣ k + 3 := hin ▸ Nat.minFac_dvd _
      rw [hk3] at hd
      have hd1 : q ∣ 1 := (Nat.dvd_add_right (dvd_mul_left q 2)).mp hd
      exact hq.one_lt.ne' (Nat.dvd_one.mp hd1)
  rwa [hk]
lemma exists_bound (x : ℕ)
    (h : ∀ y, 1 ≤ y → y < x → ∃ n, 1 ≤ n ∧ S_oeis_a366908.a n = y) :
    ∃ B, ∀ y, 1 ≤ y → y < x → ∃ n, 1 ≤ n ∧ n ≤ B ∧ S_oeis_a366908.a n = y := by
  induction x with
  | zero => exact ⟨0, fun y _ hy => absurd hy (Nat.not_lt_zero y)⟩
  | succ x ih =>
    obtain ⟨B, hB⟩ := ih (fun y h1 h2 => h y h1 (Nat.lt_succ_of_lt h2))
    rcases Nat.eq_zero_or_pos x with hx | hx
    · exact ⟨B, fun y h1 h2 => by omega⟩
    · obtain ⟨n, hn1, hn2⟩ := h x hx (Nat.lt_succ_self x)
      refine ⟨max B n, fun y h1 h2 => ?_⟩
      rcases Nat.lt_or_ge y x with hy | hy
      · obtain ⟨m, hm1, hm2, hm3⟩ := hB y h1 hy
        exact ⟨m, hm1, le_trans hm2 (le_max_left _ _), hm3⟩
      · have hyx : y = x := by omega
        subst hyx
        exact ⟨n, hn1, le_max_right _ _, hn2⟩

lemma absurd_of_valid (x B k : ℕ)
    (hB : ∀ y, 1 ≤ y → y < x → ∃ n, 1 ≤ n ∧ n ≤ B ∧ S_oeis_a366908.a n = y)
    (hx : ∀ n, 1 ≤ n → S_oeis_a366908.a n ≠ x) (hk : B < k + 2)
    (h1 : 0 < x) (h3 : x ≠ k + 2) (h4 : 1 < Nat.gcd x (k + 2))
    (h5 : Nat.gcd x (S_oeis_a366908.a (k + 1)) = 1)
    (h6 : ¬ (k + 3).primeFactors ⊆ x.primeFactors) : False := by
  have hnot : x ∉ S_oeis_a366908.terms k := by
    intro hm
    obtain ⟨i, hi1, -, hi3⟩ := (mem_terms k x).mp hm
    exact hx i hi1 hi3
  have hle := step_le k x h1 hnot h3 h4 h5 h6
  have hne := hx (k + 2) (by omega)
  have hpos := (step_spec k).1
  obtain ⟨n, hn1, hn2, hn3⟩ := hB (S_oeis_a366908.a (k + 2)) hpos (lt_of_le_of_ne hle hne)
  exact a_ne n (k + 2) hn1 (by omega) hn3


open S_oeis_a366908

lemma odd_iff (q : ℕ) (hp : q.Prime) (hq : 2 < q) : Odd (a (2*q)) ↔ a (2*q) = q := by
  constructor
  · intro ho
    obtain ⟨k,hk⟩ : ∃ k, 2*q = k+2 := ⟨2*q-2,by omega⟩
    have spec := step_spec k
    rw [← hk,show k+1=2*q-1 by omega] at spec
    have dv : q ∣ a (2*q) := by
      by_contra nd
      have cp := (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => ho.not_two_dvd_nat h)).symm
      have c := cp.mul_right (hp.coprime_iff_not_dvd.mpr nd).symm
      exact spec.2.2.2.1.ne' c
    have nc : ¬ q ∣ a (2*q-1) := by
      intro dd
      have bad := Nat.dvd_gcd dv dd
      rw [spec.2.2.2.2.1] at bad
      exact hp.not_dvd_one bad
    exact (eligible q hp nc).antisymm (Nat.le_of_dvd spec.1 dv)
  intro eq
  rw [eq]
  exact hp.odd_of_ne_two (by omega)

/- A single omitted integer forces a positive upper logarithmic
weight for the exceptional primes. The coefficient is 1/(p−1)
for any odd prime p dividing the omitted integer. -/
set_option maxHeartbeats 1200000 in
lemma forced_mass {p : ℕ} [NeZero p] (c : ZMod p) (unit : IsUnit c)
    (B M : ℕ)
    (force : ∀ n : ℕ, B < n → n.Prime → (n : ZMod p) = c →
      n+1 ∉ Nat.smoothNumbers M → a (2*n) ≠ n)
    {C e : ℝ} (hc : 0 ≤ C) (he : 0 ≤ e)
    (bd : ∀ N, (∑ i ∈ range N, if (i+1).Prime ∧ a (2*(i+1)) ≠ i+1 then
       Real.log ((i:ℝ)+1) / ((i:ℝ)+1) else 0) ≤
      C + ∑ i ∈ range N, e * (1/((i:ℝ)+1))) :
    (p.totient:ℝ)⁻¹ ≤ e := by
  let u (n : ℕ) := (if n.Prime then 0 else residueClass c n) / (n:ℝ)
  let v (n : ℕ) := if n+1 ∈ Nat.smoothNumbers M then
      4*(Real.sqrt (↑(n+1 : ℕ)))⁻¹ else 0
  let w (n : ℕ) := if n ≤ B then residueClass c n / (n:ℝ) else 0
  have su : Summable u := summable_residueClass_non_primes_div c
  have sv : Summable v := summable_shift M
  have sw : Summable w := summable_of_ne_finset_zero (s:=range (B+1)) (by
    intro n hn
    unfold w
    rw [mem_range] at hn
    exact if_neg (by omega))
  let err (i : ℕ) := u (i+1) + v (i+1) + w (i+1)
  have se : Summable err := (summable_nat_add_iff 1).mpr ((su.add sv).add sw)
  have pu (n : ℕ) : 0 ≤ u n := by
    unfold u
    exact div_nonneg (by split; exact le_rfl; exact residueClass_nonneg _ _) (by positivity)
  have pv (n : ℕ) : 0 ≤ v n := by unfold v; split <;> positivity
  have pw (n : ℕ) : 0 ≤ w n := by
    unfold w
    split
    · exact div_nonneg (residueClass_nonneg _ _) (by positivity)
    exact le_rfl
  have pe (i : ℕ) : 0 ≤ err i := add_nonneg (add_nonneg (pu _) (pv _)) (pw _)
  have each (n : ℕ) (hn : 1 ≤ n) :
      residueClass c n / n ≤ (if n.Prime ∧ a (2*n) ≠ n then Real.log n / n else 0) +
        (u n+v n+w n) := by
    have z : 0 ≤ (if n.Prime ∧ a (2*n) ≠ n then Real.log n / n else 0) := by
      split
      · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)
      exact le_rfl
    have pn := pu n
    have qn := pv n
    have rn := pw n
    by_cases pr : n.Prime
    · by_cases small : n ≤ B
      · have eq : w n = residueClass c n / n := if_pos small
        linarith
      have l : residueClass c n ≤ Real.log n :=
        (residueClass_le c n).trans_eq (vonMangoldt_apply_prime pr)
      have lt := div_le_div_of_nonneg_right l (by positivity : (0:ℝ) ≤ n)
      by_cases cls : (n : ZMod p) = c
      · by_cases sm : n+1 ∈ Nat.smoothNumbers M
        · have e : Real.log n / n ≤ v n := by unfold v; rw [if_pos sm]; exact log_bound hn
          linarith
        rw [if_pos ⟨pr,force n (by omega) pr cls sm⟩]
        linarith
      have eq : residueClass c n = 0 := by unfold residueClass; exact Set.indicator_of_notMem (show n ∉ {i : ℕ | (i : ZMod p) = c} from cls) _
      rw [eq,zero_div]
      linarith
    have eq : u n = residueClass c n / n := by unfold u; rw [if_neg pr]
    linarith
  refine minimum_slope c unit (C:=C+∑' i, err i) (add_nonneg hc (tsum_nonneg pe)) he ?_
  intro N
  calc
    _ ≤ ∑ i ∈ range N, ((if (i+1).Prime ∧ a (2*(i+1)) ≠ i+1 then
       Real.log ((i:ℝ)+1) / ((i:ℝ)+1) else 0) + err i) := by
      apply sum_le_sum
      intro i _
      simpa only [Nat.cast_add,Nat.cast_one,err] using each (i+1) (by omega)
    _ ≤ _ := by
      rw [sum_add_distrib]
      linarith only [bd N,se.sum_le_tsum (range N) (fun i _ => pe i)]

lemma escape (x : ℕ) : ∃ B, ∀ n, B < n → x < a n := by
  induction x with
  | zero => exact ⟨0,fun n h => a_pos n h⟩
  | succ x ih =>
    obtain ⟨B,h⟩ := ih
    by_cases hit : ∃ i, 1 ≤ i ∧ a i = x+1
    · obtain ⟨i,hi,eq⟩ := hit
      refine ⟨B+i,fun n hn => ?_⟩
      have ne := a_ne i n hi (by omega)
      have := h n (by omega)
      omega
    refine ⟨B,fun n hn => ?_⟩
    have t := h n hn
    exact lt_of_le_of_ne t (fun e => hit ⟨n,by omega,e.symm⟩)

lemma obstruction {x p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpx : p ∣ x)
    (hx : 1 ≤ x) (miss : ∀ n, 1 ≤ n → a n ≠ x)
    {C e : ℝ} (hc : 0 ≤ C) (he : 0 ≤ e)
    (bd : ∀ N, (∑ i ∈ range N, if (i+1).Prime ∧ a (2*(i+1)) ≠ i+1 then
       Real.log ((i:ℝ)+1) / ((i:ℝ)+1) else 0) ≤
      C + ∑ i ∈ range N, e * (1/((i:ℝ)+1))) :
    (p.totient:ℝ)⁻¹ ≤ e := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let b := (p-1)/2
  have cp : b.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by unfold b; omega) (by unfold b; omega))).symm
  have unit : IsUnit (b : ZMod p) := (ZMod.unitOfCoprime b cp).isUnit
  obtain ⟨B,hB⟩ := escape x
  refine forced_mass (b : ZMod p) unit (B+x+1) (x+1) ?_ hc he bd
  intro q hqgt hq cls large eq
  have hqp := (ZMod.natCast_eq_natCast_iff _ _ _).mp cls
  have hpN : p ∣ 2*q+1 := by
    have l := (hqp.mul_left 2).add_right 1
    rw [show 2*b+1=p by unfold b; omega] at l
    exact Nat.modEq_zero_iff_dvd.mp (l.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  obtain ⟨k,hk⟩ : ∃ k, 2*q+1=k+2 := ⟨2*q-1,by omega⟩
  have hk1 : k+1=2*q := by omega
  apply (hB (k+2) (by omega)).not_ge
  refine step_le k x hx ?_ (by omega) ?_ ?_ ?_
  rotate_left
  · rw [← hk]
    exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx)
      (Nat.dvd_gcd hpx hpN))
  · rw [hk1,eq]
    exact (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hx (by omega))).symm
  · intro sub
    apply large
    rw [Nat.mem_smoothNumbers_iff_forall_le]
    refine ⟨by omega,fun r _ pr dv => ?_⟩
    have t : r ∣ k+3 := by
      rw [show k+3=2*(q+1) by omega]
      exact dvd_mul_of_dvd_right dv _
    have m := (Nat.mem_primeFactors.mp (sub (Nat.mem_primeFactors.mpr ⟨pr,t,by omega⟩))).2.1
    exact Nat.lt_succ_of_le (Nat.le_of_dvd hx m)
  intro mem
  obtain ⟨i,hi,_,eq'⟩ := (mem_terms k x).mp mem
  exact miss i hi eq'

/- Two average estimates on disjoint exceptional sets. The first counts
when the previous term prevents use of q. The second counts when q
was available but a smaller value was taken. Both allow infinitely
many exceptions, even with divergent total weight. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
    (∑ i ∈ range N, if (i+1).Prime ∧ i+1 ∣ a (2*(i+1)-1) then
       Real.log ((i:ℝ)+1) / ((i:ℝ)+1) else 0) ≤
      C + ∑ i ∈ range N, ε * (1/((i:ℝ)+1))

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
    (∑ i ∈ range N, if (i+1).Prime ∧ ¬ i+1 ∣ a (2*(i+1)-1) ∧ a (2*(i+1)) < i+1 then
       Real.log ((i:ℝ)+1) / ((i:ℝ)+1) else 0) ≤
      C + ∑ i ∈ range N, ε * (1/((i:ℝ)+1))

lemma sparse (h1 : H1) (h2 : H2) (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
    (∑ i ∈ range N, if (i+1).Prime ∧ a (2*(i+1)) ≠ i+1 then
       Real.log ((i:ℝ)+1) / ((i:ℝ)+1) else 0) ≤
      C + ∑ i ∈ range N, e * (1/((i:ℝ)+1)) := by
  obtain ⟨C,hc,u⟩ := h1 (e/2) (by positivity)
  obtain ⟨D,hd,v⟩ := h2 (e/2) (by positivity)
  refine ⟨C+D,add_nonneg hc hd,fun N => ?_⟩
  have both := add_le_add (u N) (v N)
  rw [add_add_add_comm,← sum_add_distrib,← sum_add_distrib] at both
  simp_rw [← add_mul,add_halves] at both
  apply le_trans _ both
  apply sum_le_sum
  intro i _
  have pos : 0 ≤ Real.log ((i:ℝ)+1) / ((i:ℝ)+1) :=
    div_nonneg (Real.log_nonneg (by simp)) (by positivity)
  by_cases p : (i+1).Prime
  · by_cases d : i+1 ∣ a (2*(i+1)-1)
    · simp [p,d]
      split <;> linarith
    have := eligible _ p d
    by_cases lt : a (2*(i+1)) < i+1
    · simp [p,d,lt,lt.ne]
    simp [p,d,le_antisymm this (le_of_not_gt lt)]
  simp [p]

lemma surj (h1 : H1) (h2 : H2) :
    ∀ x, 1 ≤ x → ∃ n, 1 ≤ n ∧ S_oeis_a366908.a n = x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx1
    by_contra hcon
    have hx : ∀ n, 1 ≤ n → S_oeis_a366908.a n ≠ x := fun n hn h => hcon ⟨n, hn, h⟩
    obtain ⟨B, hB⟩ := exists_bound x (fun y hy1 hy2 => ih y hy2 hy1)
    have hx2 : 2 ≤ x := by
      rcases Nat.lt_or_ge x 2 with h | h
      · have hx1' : x = 1 := by omega
        subst hx1'
        exact absurd a_one (hx 1 le_rfl)
      · exact h
    by_cases hodd : ∃ p, p.Prime ∧ p ∣ x ∧ p ≠ 2
    · obtain ⟨p, hp, hpx, hp2⟩ := hodd
      have : NeZero p := ⟨hp.ne_zero⟩
      have phi : 0 < (p.totient:ℝ)⁻¹ := by
        apply inv_pos.mpr
        exact_mod_cast p.totient.pos_of_neZero
      obtain ⟨C,hc,bd⟩ := sparse h1 h2 ((p.totient:ℝ)⁻¹/2) (by positivity)
      have t := obstruction hp hp2 hpx hx1 hx hc (by positivity) bd
      linarith
    · have hall : ∀ s, s.Prime → s ∣ x → s = 2 := by
        intro s hs hsx
        by_contra h
        exact hodd ⟨s, hs, hsx, h⟩
      have h2x : 2 ∣ x := by
        have h := hall _ (Nat.minFac_prime (by omega : x ≠ 1)) (Nat.minFac_dvd x)
        rw [← h]
        exact Nat.minFac_dvd x
      have hpow : B + x + 2 < 2 ^ (B + x + 2) := Nat.lt_pow_self (by norm_num)
      obtain ⟨j, hj⟩ : ∃ j, 2 ^ (B + x + 2) = j + 3 := ⟨2 ^ (B + x + 2) - 3, by omega⟩
      have hspec := step_spec j
      have h2a : ¬ 2 ∣ S_oeis_a366908.a (j + 2) := by
        intro hd
        apply hspec.2.2.2.2.2
        rw [← hj, Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
        intro s hs
        rw [Finset.mem_singleton] at hs
        subst hs
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hspec.1.ne'⟩
      have hN : j + 1 + 2 = 2 ^ (B + x + 2) := by omega
      apply absurd_of_valid x B (j + 1) hB hx (by omega) (by omega) (by omega)
      · have h2N : 2 ∣ j + 1 + 2 := by
          rw [hN]
          exact dvd_pow_self 2 (by omega)
        have hd : 2 ∣ Nat.gcd x (j + 1 + 2) := Nat.dvd_gcd h2x h2N
        have hpos : 0 < Nat.gcd x (j + 1 + 2) := Nat.gcd_pos_of_pos_left _ (by omega)
        have hle := Nat.le_of_dvd hpos hd
        omega
      · by_contra hg
        obtain ⟨s, hs, hsd⟩ := Nat.exists_prime_and_dvd hg
        have hsx : s ∣ x := hsd.trans (Nat.gcd_dvd_left _ _)
        have hsa : s ∣ S_oeis_a366908.a (j + 1 + 1) := hsd.trans (Nat.gcd_dvd_right _ _)
        rw [hall s hs hsx] at hsa
        exact h2a hsa
      · intro hsub
        have hN3 : j + 1 + 3 = 2 ^ (B + x + 2) + 1 := by omega
        have hs : (j + 1 + 3).minFac ∈ (j + 1 + 3).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
        have hsx := (Nat.mem_primeFactors.mp (hsub hs)).2.1
        have h2' := hall _ (Nat.minFac_prime (by omega)) hsx
        have hd : 2 ∣ j + 1 + 3 := h2' ▸ Nat.minFac_dvd _
        rw [hN3] at hd
        have hd1 : 2 ∣ 1 := (Nat.dvd_add_right (dvd_pow_self 2 (by omega))).mp hd
        omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a366908.main := by
  intro h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    exact a_pos n hn
  · intro i hi j hj hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact a_ne i j hi h hij
    · exact a_ne j i hj h hij.symm
  · intro x hx
    obtain ⟨n, hn, hnx⟩ := surj h1 h2 x hx
    exact ⟨n, hn, hnx⟩

end OMA.R_oeis_a366908_R3
