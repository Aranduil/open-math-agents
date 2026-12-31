import OMAReductions.R_oeis_a036263_R1

-- Reduction oeis-a036263.R1.H1.R1 of step oeis-a036263.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a036263_R1_H1_R1

open Filter Asymptotics OMA.S_oeis_a036263
open scoped Topology BigOperators

/-
Write g_i for the i-th gap. The maximum and minimum add to the
telescoping summand of @kkvirani's parent reduction.

Compare min(g_i,g_{i+1}) with g_i/2. At each fixed threshold in units
of p_n/n, their survival counts are empty-window counts with the same
width, anchored at p_{i+1}. Recover the empty windows from counts of
arbitrary prime subsets by moving the base of the binomial expansion
from 1 to 0 in small steps. The geometric bound only needs to hold
eventually for each fixed order. Finally use coverage of ordinary
integers to control tails and both endpoints in a finite grid argument.
-/

-- Uniform binomial remainder bound, including m = 0 and d = z.
private lemma binomial_error (x m : ℕ) (z d : ℝ) (hd : 0 ≤ d) (hdz : d ≤ z) (hz : z ≤ 1) :
    |(z-d)^x - ∑ j ∈ Finset.range m, (-d)^j * (x.choose j : ℝ) * z^(x-j)| ≤
      d^m * (x.choose m : ℝ) := by
  have hz0 := hd.trans hdz
  induction x generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ']
      simp
  | succ x ih =>
    cases m with
    | zero =>
      simpa [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hdz) (x+1))] using
        (pow_le_one₀ (sub_nonneg.mpr hdz) (show z-d ≤ 1 by linarith) (n := x+1))
    | succ m =>
      let S (k : ℕ) := ∑ j ∈ Finset.range k, (-d)^j * (x.choose j : ℝ) * z^(x-j)
      have recsum :
          (∑ j ∈ Finset.range (m+1), (-d)^j * ((x+1).choose j : ℝ) * z^(x+1-j)) =
            z*S (m+1) - d*S m := by
        unfold S
        rw [Finset.sum_range_succ', Finset.sum_range_succ', mul_add, ← sub_add_eq_add_sub,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right, pow_succ]
          by_cases hj : j+1 ≤ x
          · rw [show x-j = x-(j+1)+1 by omega, pow_succ]
            ring
          · rw [Nat.choose_eq_zero_of_lt (by omega : x < j+1)]
            push_cast
            ring
        · simp [pow_succ, mul_comm]
      rw [recsum, pow_succ, show (z-d)^x*(z-d) - (z*S (m+1) - d*S m) =
         z*((z-d)^x-S (m+1)) - d*((z-d)^x-S m) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hz0, abs_of_nonneg hd]
      refine le_trans (add_le_add (mul_le_of_le_one_left (abs_nonneg _) hz)
        (mul_le_mul_of_nonneg_left (ih m) hd)) ?_
      refine le_trans (add_le_add (ih (m+1)) le_rfl) ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      exact le_of_eq (by ring)

private lemma weighted_error (x r m : ℕ) (z d : ℝ) (hd : 0 ≤ d) (hdz : d ≤ z) (hz : z ≤ 1) :
    |(x.choose r : ℝ)*(z-d)^(x-r) -
      ∑ j ∈ Finset.range m, (-d)^j * ((r+j).choose r : ℝ) *
        ((x.choose (r+j) : ℝ) * z^(x-(r+j)))| ≤
      d^m * ((r+m).choose r : ℝ) * (x.choose (r+m) : ℝ) := by
  have prod (j : ℕ) :
      (x.choose (r+j) : ℝ) * ((r+j).choose r : ℝ) =
      (x.choose r : ℝ) * ((x-r).choose j : ℝ) := by
    exact_mod_cast (by simpa using (Nat.choose_mul (n := x) (Nat.le_add_right r j)) :
      x.choose (r+j) * (r+j).choose r = x.choose r * (x-r).choose j)
  have h := mul_le_mul_of_nonneg_left (binomial_error (x-r) m z d hd hdz hz)
    (show (0:ℝ) ≤ x.choose r by positivity)
  rw [← abs_of_nonneg (show 0 ≤ (x.choose r : ℝ) by positivity), ← abs_mul,
    abs_of_nonneg (show 0 ≤ (x.choose r : ℝ) by positivity), mul_sub, Finset.mul_sum] at h
  have he (j : ℕ) :
      (-d)^j * ((r+j).choose r : ℝ) * ((x.choose (r+j) : ℝ) * z^(x-(r+j))) =
      (x.choose r : ℝ) * ((-d)^j * ((x-r).choose j : ℝ) * z^(x-r-j)) := by
    rw [Nat.sub_sub]
    linear_combination ((-d)^j * z^(x-(r+j))) * prod j
  simp_rw [he]
  exact h.trans (le_of_eq (by linear_combination -d^m * prod m))

private lemma sum_error (X : ℕ → ℕ) (n r m : ℕ) (z d : ℝ)
    (hd : 0 ≤ d) (hdz : d ≤ z) (hz : z ≤ 1) :
    |(∑ i ∈ Finset.Icc 1 n, ((X i).choose r : ℝ)*(z-d)^(X i-r)) -
      ∑ j ∈ Finset.range m, (-d)^j * ((r+j).choose r : ℝ) *
        ∑ i ∈ Finset.Icc 1 n, ((X i).choose (r+j) : ℝ) * z^(X i-(r+j))| ≤
      d^m * ((r+m).choose r : ℝ) * ∑ i ∈ Finset.Icc 1 n, ((X i).choose (r+m) : ℝ) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range m), ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    weighted_error (X i) r m z d hd hdz hz)

private lemma moment_majorant (C L : ℕ → ℕ → ℕ) (A : ℝ) (hA : 1 ≤ A)
    (hh : ∀ r : ℕ, (fun n : ℕ =>
      (∑ i ∈ Finset.Icc 1 n, ((C n i).choose r : ℝ)) -
       ∑ i ∈ Finset.Icc 1 n, ((L n i).choose r : ℝ)) =o[atTop] (fun n => (n:ℝ)))
    (hb : ∀ r : ℕ, ∀ᶠ n : ℕ in atTop,
        (∑ i ∈ Finset.Icc 1 n, ((L n i).choose r : ℝ)) ≤ A^r*n)
    (r : ℕ) : ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.Icc 1 n, ((C n i).choose r : ℝ)) +
       (∑ i ∈ Finset.Icc 1 n, ((L n i).choose r : ℝ)) ≤ 3*A^r*n := by
  have hpos : 0 < A := by linarith
  filter_upwards [hb r, (isLittleO_iff.mp (hh r)) (show 0 < A^r by positivity)] with n hn hc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast] at hc
  linarith [(abs_le.mp hc).2]

private lemma small_remainder (A d ε : ℝ) (hA : 1 ≤ A) (hd : 0 ≤ d)
    (hsmall : d * (2*A) < 1) (hε : 0 < ε) (r : ℕ) :
    ∃ m : ℕ, d^m * ((r+m).choose r : ℝ) * (3*A^(r+m)) ≤ ε := by
  have hpos : 0 < A := by linarith
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hsmall).mul_const
    (3*(2*A)^r)
  rw [zero_mul] at h
  obtain ⟨m,hm⟩ := (h.eventually (gt_mem_nhds hε)).exists
  refine ⟨m, ?_⟩
  have hb : ((r+m).choose r : ℝ) ≤ 2^(r+m) := by exact_mod_cast Nat.choose_le_two_pow _ _
  calc
    _ ≤ d^m * 2^(r+m) * (3*A^(r+m)) := by gcongr
    _ = (d*(2*A))^m * (3*(2*A)^r) := by rw [pow_add, pow_add]; ring
    _ ≤ ε := hm.le

-- Move the base of the binomial expansion by a fixed small distance.
private lemma shift_moments (C L : ℕ → ℕ → ℕ) (A : ℝ) (hA : 1 ≤ A)
    (hb : ∀ r : ℕ, ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.Icc 1 n, ((C n i).choose r : ℝ)) +
       (∑ i ∈ Finset.Icc 1 n, ((L n i).choose r : ℝ)) ≤ 3*A^r*n)
    (z d : ℝ) (hd : 0 ≤ d) (hdz : d ≤ z) (hz : z ≤ 1) (hsmall : d * (2*A) < 1)
    (h : ∀ r : ℕ, (fun n : ℕ =>
      (∑ i ∈ Finset.Icc 1 n, ((C n i).choose r : ℝ) * z^(C n i-r)) -
       ∑ i ∈ Finset.Icc 1 n, ((L n i).choose r : ℝ) * z^(L n i-r))
        =o[atTop] (fun n => (n:ℝ)))
    (r : ℕ) : (fun n : ℕ =>
      (∑ i ∈ Finset.Icc 1 n, ((C n i).choose r : ℝ) * (z-d)^(C n i-r)) -
       ∑ i ∈ Finset.Icc 1 n, ((L n i).choose r : ℝ) * (z-d)^(L n i-r))
        =o[atTop] (fun n => (n:ℝ)) := by
  apply isLittleO_iff.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := small_remainder A d (ε/2) hA hd hsmall (by positivity) r
  let c (j : ℕ) := (-d)^j * ((r+j).choose r : ℝ)
  let F (X : ℕ → ℕ → ℕ) (j n : ℕ) :=
    ∑ i ∈ Finset.Icc 1 n, ((X n i).choose (r+j) : ℝ) * z^(X n i-(r+j))
  have hs : (∑ j ∈ Finset.range m, fun n => c j * (F C j n - F L j n))
      =o[atTop] (fun n => (n:ℝ)) :=
    IsLittleO.sum fun j _ => (h (r+j)).const_mul_left (c j)
  filter_upwards [hb (r+m), (isLittleO_iff.mp hs) (show 0 < ε/2 by positivity)] with n hn hf
  simp only [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, Real.norm_eq_abs,
    Nat.abs_cast] at hf
  have htotal := mul_le_mul_of_nonneg_left hn (show 0 ≤ d^m * ((r+m).choose r : ℝ) by
    positivity)
  rw [mul_add, ← mul_assoc _ (3*A^(r+m))] at htotal
  have htail := mul_le_mul_of_nonneg_right hm (show (0:ℝ) ≤ n by positivity)
  have hC := abs_le.mp (sum_error (C n) n r m z d hd hdz hz)
  have hL := abs_le.mp (sum_error (L n) n r m z d hd hdz hz)
  unfold c F at hf
  have he := abs_le.mp hf
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

-- No convergence rate uniform in r, and no choice of limiting distribution, is needed.
private lemma empty_of_moments (C L : ℕ → ℕ → ℕ) (A : ℝ) (hA : 1 ≤ A)
    (hh : ∀ r : ℕ, (fun n : ℕ =>
      (∑ i ∈ Finset.Icc 1 n, ((C n i).choose r : ℝ)) -
       ∑ i ∈ Finset.Icc 1 n, ((L n i).choose r : ℝ)) =o[atTop] (fun n => (n:ℝ)))
    (hb : ∀ r : ℕ, ∀ᶠ n : ℕ in atTop,
        (∑ i ∈ Finset.Icc 1 n, ((L n i).choose r : ℝ)) ≤ A^r*n) :
    (fun n : ℕ => (((Finset.Icc 1 n).filter fun i => C n i = 0).card : ℝ) -
      (((Finset.Icc 1 n).filter fun i => L n i = 0).card : ℝ))
        =o[atTop] (fun n => (n:ℝ)) := by
  let P (z : ℝ) := ∀ r : ℕ, (fun n : ℕ =>
      (∑ i ∈ Finset.Icc 1 n, ((C n i).choose r : ℝ) * z^(C n i-r)) -
       ∑ i ∈ Finset.Icc 1 n, ((L n i).choose r : ℝ) * z^(L n i-r))
        =o[atTop] (fun n => (n:ℝ))
  have h1 : P 1 := by simpa [P] using hh
  obtain ⟨N,hN⟩ := exists_nat_gt (2*A)
  have hN0 : (0:ℝ) < N := by linarith
  let d := 1 / (N:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hsmall : d * (2*A) < 1 := by
    unfold d
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hN0, one_mul]
    exact hN
  have hnd : N*d = 1 := by unfold d; field_simp
  have hsteps (j : ℕ) (hj : j ≤ N) : P (1-j*d) := by
    induction j with
    | zero => simpa
    | succ j ih =>
      have hl : ((j:ℝ)+1)*d ≤ (N:ℝ)*d :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hd.le
      rw [Nat.cast_succ, show 1-((j:ℝ)+1)*d = 1-j*d-d by ring]
      exact shift_moments C L A hA (moment_majorant C L A hA hh hb) _ d hd.le (by linarith)
        (by have : 0 ≤ (j:ℝ)*d := by positivity
            linarith) hsmall (ih (by omega))
  have h0 := hsteps N le_rfl 0
  have pow0 (a : ℕ) : (0:ℝ)^a = if a = 0 then 1 else 0 := by cases a <;> simp
  simpa only [hnd, sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    pow0, Finset.sum_boole] using h0

private lemma central_empty (p : ℕ → ℝ) (hp : Monotone p) (n i : ℕ)
    (hi : i ∈ Finset.Icc 1 n) (w : ℝ) :
    ((Finset.Icc 1 (n+2)).filter fun j =>
      j ≠ i+1 ∧ |p j - p (i+1)| ≤ w).card = 0 ↔
    w < min (p (i+1) - p i) (p (i+2) - p (i+1)) := by
  obtain ⟨hi1,hin⟩ := Finset.mem_Icc.mp hi
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff, lt_min_iff]
  constructor
  · intro h
    have a := h (x := i) (Finset.mem_Icc.mpr (by omega))
    have b := h (x := i+2) (Finset.mem_Icc.mpr (by omega))
    rw [abs_of_nonpos (sub_nonpos.mpr (hp (by omega)))] at a
    rw [abs_of_nonneg (sub_nonneg.mpr (hp (by omega)))] at b
    constructor
    · by_contra! hle
      exact a ⟨by omega, by linarith⟩
    · exact lt_of_not_ge fun hle => b ⟨by omega, hle⟩
  · rintro ⟨h1,h2⟩ j _ ⟨hne,hw⟩
    rcases lt_or_gt_of_ne hne with hj | hj
    · have := hp (show j ≤ i by omega)
      linarith [(abs_le.mp hw).1]
    · have := hp (show i+2 ≤ j by omega)
      linarith [(abs_le.mp hw).2]

private lemma left_empty (p : ℕ → ℝ) (hp : Monotone p) (i : ℕ) (hi : 1 ≤ i) (w : ℝ) :
    ((Finset.Icc 1 i).filter fun j => p (i+1) - p j ≤ 2*w).card = 0 ↔
    w < (p (i+1) - p i)/2 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    have := h (Finset.mem_Icc.mpr ⟨hi, le_rfl⟩)
    linarith
  · intro h j hj
    have := hp (Finset.mem_Icc.mp hj).2
    linarith

-- The integer points left over after deleting h sites at the start of each
-- gap are disjoint and their last h sites contain no prime.
private lemma count_uncovered (q : ℕ → ℕ) (hq : Monotone q)
    (hprime : ∀ a, Nat.Prime a → ∃ j, q j = a) (n h : ℕ) :
    (∑ i ∈ Finset.Icc 1 (n+1), max 0 ((q (i+1) : ℝ) - q i - h)) ≤
    (((Finset.range (q (n+2))).filter fun m =>
      ((Finset.Ico (m+1-h) (m+1)).filter Nat.Prime).card = 0).card : ℝ) := by
  let S (i : ℕ) := Finset.Ico (q i+h) (q (i+1))
  have hj (i j : ℕ) (hij : i < j) : Disjoint (S i) (S j) := by
    refine Finset.disjoint_left.mpr fun a ha hb => ?_
    have := (Finset.mem_Ico.mp ha).2
    have := (Finset.mem_Ico.mp hb).1
    have := hq (show i+1 ≤ j by omega)
    omega
  have hd : (↑(Finset.Icc 1 (n+1)) : Set ℕ).PairwiseDisjoint S := by
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hj _ _ h
    · exact (hj _ _ h).symm
  have hsub : (Finset.Icc 1 (n+1)).biUnion S ⊆
      (Finset.range (q (n+2))).filter fun m =>
        ((Finset.Ico (m+1-h) (m+1)).filter Nat.Prime).card = 0 := by
    intro m hm
    obtain ⟨i,hi,hmi⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hmi
    have hi' := (Finset.mem_Icc.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hu.trans_le (hq (show i+1 ≤ n+2 by omega))), ?_⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha hpa
    obtain ⟨hal,hau⟩ := Finset.mem_Ico.mp ha
    obtain ⟨j,rfl⟩ := hprime a hpa
    have hji : j ≤ i := by
      by_contra! he
      have := hq (show i+1 ≤ j by omega)
      omega
    have := hq hji
    omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion hd] at hc
  refine le_trans ?_ (Nat.cast_le (α := ℝ) |>.mpr hc)
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold S
  rw [Nat.card_Ico]
  rcases le_total (q i + h) (q (i+1)) with hle | hle
  · rw [Nat.cast_sub hle, Nat.cast_add]
    have hl : (q i : ℝ) + h ≤ q (i+1) := by exact_mod_cast hle
    exact max_le (by linarith) (by linarith)
  · have hl : (q (i+1) : ℝ) ≤ q i + (h:ℝ) := by exact_mod_cast hle
    rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]
    exact max_le le_rfl (by linarith)

private lemma tail_of_cover (q : ℕ → ℕ) (hq : Monotone q)
    (hprime : ∀ a, Nat.Prime a → ∃ j, q j = a)
    (hc : ∀ n : ℕ, Nat.count Nat.Prime (q (n+2)) = n+1)
    (hinf : Tendsto (fun n => q (n+2)) atTop atTop)
    (hcover : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop,
      ∃ h : ℕ, (h:ℝ) * Nat.count Nat.Prime X ≤ K * X ∧
        (((Finset.range X).filter fun m =>
          ((Finset.Ico (m+1-h) (m+1)).filter Nat.Prime).card = 0).card : ℝ) ≤ ε * X) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.Icc 1 (n+1), max 0 ((q (i+1):ℝ) - q i - K * ((q n:ℝ) / n))) ≤
        ε * q n := by
  intro ε hε
  let η := min (ε/2) (1/8)
  obtain ⟨K,hK,hcvr⟩ := hcover η (by unfold η; positivity)
  refine ⟨2*K, ?_⟩
  have hl : ∀ᶠ n : ℕ in atTop, 8*K ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hinf.eventually hcvr, hl, eventually_ge_atTop 1] with n hn hbig hn1
  obtain ⟨h,hsize,hu⟩ := hn
  rw [hc, Nat.cast_add, Nat.cast_one] at hsize
  let X := (q (n+2):ℝ)
  have hX : 0 ≤ X := Nat.cast_nonneg _
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn1
  have hsize' : (h:ℝ) * n ≤ K * X := by
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith : (n:ℝ) ≤ n+1)
      (Nat.cast_nonneg h)) hsize
  have hsmall : (h:ℝ) ≤ X/8 := by
    apply le_of_mul_le_mul_right _ hn0
    nlinarith [mul_le_mul_of_nonneg_right hbig hX]
  have ht := (count_uncovered q hq hprime n h).trans hu
  have gap (i : ℕ) (hi : i ∈ Finset.Icc 1 (n+1)) :
      (q (i+1):ℝ) - q i ≤ h + η*X := by
    have he : max 0 ((q (i+1):ℝ) - q i - h) ≤ η*X :=
      (Finset.single_le_sum (f := fun j => max 0 ((q (j+1):ℝ) - q j - h))
        (fun _ _ => le_max_left _ _) hi).trans ht
    linarith [le_max_right (0:ℝ) ((q (i+1):ℝ) - q i - h)]
  have hx2 : X ≤ 2 * q n := by
    have h1 := gap n (Finset.mem_Icc.mpr (by omega))
    have h2 := gap (n+1) (Finset.mem_Icc.mpr (by omega))
    have h3 := mul_le_mul_of_nonneg_right (show η ≤ 1/8 from min_le_right _ _) hX
    change X - q (n+1) ≤ _ at h2
    linarith
  have hcap : (h:ℝ) ≤ 2*K*((q n:ℝ)/n) := by
    rw [← mul_div_assoc, le_div_iff₀ hn0]
    linarith [mul_le_mul_of_nonneg_left hx2 hK]
  have hη : η*X ≤ ε*q n := by
    linarith [mul_le_mul_of_nonneg_right (show η ≤ ε/2 from min_le_left _ _) hX,
      mul_le_mul_of_nonneg_left hx2 hε.le]
  exact le_trans (Finset.sum_le_sum fun i _ => max_le_max le_rfl
    (sub_le_sub_left hcap _)) (ht.trans hη)

private lemma gap_sum (p : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (p (i+1) - p i) = p (n+1) - p 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

private lemma max_min_sum (p : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, max (p (i+1) - p i) (p (i+2) - p (i+1))) +
      (∑ i ∈ Finset.Icc 1 n, min (p (i+1) - p i) (p (i+2) - p (i+1))) =
        p (n+1) - p 1 + (p (n+2) - p 2) := by
  rw [← Finset.sum_add_distrib]
  simp_rw [max_add_min]
  rw [Finset.sum_add_distrib, gap_sum p n]
  exact congrArg (fun z => p (n+1) - p 1 + z) (gap_sum (fun i => p (i+1)) n)

-- Left endpoint quadrature of the indicator of [0,x) on [0,k*d).
private lemma grid_point (x d : ℝ) (hx : 0 ≤ x) (hd : 0 ≤ d) (k : ℕ) :
    let s := d * ∑ j ∈ Finset.range k, (if (j : ℝ)*d < x then (1 : ℝ) else 0)
    s ≤ k*d ∧ x ≤ s + max 0 (x - k*d) ∧ s ≤ x+d := by
  induction k with
  | zero => simp [hx, add_nonneg hx hd]
  | succ k ih =>
    dsimp only at *
    rw [Finset.sum_range_succ, mul_add, Nat.cast_succ]
    rcases lt_or_ge ((k : ℝ)*d) x with h | h
    · rw [if_pos h, mul_one]
      rw [max_eq_right (by linarith : 0 ≤ x-k*d)] at ih
      refine ⟨by linarith, ?_, by linarith⟩
      linarith [le_max_right (0 : ℝ) (x - (k+1)*d)]
    · rw [if_neg (not_lt.mpr h), mul_zero, add_zero]
      rw [max_eq_left (by linarith : x-k*d ≤ 0)] at ih
      exact ⟨by linarith, by linarith [le_max_left (0 : ℝ) (x - (k+1)*d)], ih.2.2⟩

private lemma grid_sum (x g : ℕ → ℝ) (n k : ℕ) (d B : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hxg : ∀ i, x i ≤ g i) (hd : 0 ≤ d)
    (ht : (∑ i ∈ Finset.Icc 1 (n+1), max 0 (g i - k*d)) ≤ B) :
    |(∑ i ∈ Finset.Icc 1 n, x i) - d * ∑ j ∈ Finset.range k,
      (((Finset.Icc 1 n).filter fun i => (j : ℝ)*d < x i).card : ℝ)| ≤ B + n*d := by
  let s (i : ℕ) := d * ∑ j ∈ Finset.range k, (if (j : ℝ)*d < x i then (1 : ℝ) else 0)
  have swap : (∑ i ∈ Finset.Icc 1 n, s i) = d * ∑ j ∈ Finset.range k,
      (((Finset.Icc 1 n).filter fun i => (j : ℝ)*d < x i).card : ℝ) := by
    unfold s
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [Finset.sum_boole]
  rw [← swap, ← Finset.sum_sub_distrib]
  have tail : (∑ i ∈ Finset.Icc 1 n, max 0 (g i - k*d)) ≤ B := by
    rw [Finset.sum_Icc_succ_top (by omega)] at ht
    exact le_trans (le_add_of_nonneg_right <| le_max_left _ _) ht
  calc
    _ ≤ ∑ i ∈ Finset.Icc 1 n, |x i - s i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Icc 1 n, (max 0 (g i - k*d) + d) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h : x i ≤ s i + max 0 (x i - k*d) ∧ s i ≤ x i + d :=
        (grid_point (x i) d (hx i) hd k).2
      have hg : max 0 (x i - k*d) ≤ max 0 (g i - k*d) :=
        max_le_max le_rfl (by linarith [hxg i])
      exact abs_le.mpr ⟨by linarith [le_max_left (0:ℝ) (g i - k*d)], by linarith⟩
    _ ≤ B + n*d := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      exact add_le_add tail le_rfl

private lemma compare_sums (x y g : ℕ → ℝ) (n k : ℕ) (d B : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hxg : ∀ i, x i ≤ g i)
    (hy : ∀ i, 0 ≤ y i) (hyg : ∀ i, y i ≤ g i)
    (hd : 0 ≤ d) (hb : n*d = B)
    (ht : (∑ i ∈ Finset.Icc 1 (n+1), max 0 (g i - k*d)) ≤ B)
    (hc : ∀ j ∈ Finset.range k,
      |(((Finset.Icc 1 n).filter fun i => (j:ℝ)*d < x i).card : ℝ) -
       (((Finset.Icc 1 n).filter fun i => (j:ℝ)*d < y i).card : ℝ)| ≤
        1 / ((k:ℝ)+1) * n) :
    |(∑ i ∈ Finset.Icc 1 n, x i) - ∑ i ∈ Finset.Icc 1 n, y i| ≤ 5*B := by
  let c (f : ℕ → ℝ) (j : ℕ) :=
    (((Finset.Icc 1 n).filter fun i => (j:ℝ)*d < f i).card : ℝ)
  have hcounts : |(∑ j ∈ Finset.range k, c x j) - ∑ j ∈ Finset.range k, c y j| ≤ (n:ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.range k, |c x j - c y j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range k, 1 / ((k:ℝ)+1) * n := Finset.sum_le_sum hc
      _ ≤ (n:ℝ) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hk : (k:ℝ) * (1 / ((k:ℝ)+1)) ≤ 1 := by
          rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
          linarith
        rw [← mul_assoc]
        exact mul_le_of_le_one_left (by positivity) hk
  have hmid : |d * (∑ j ∈ Finset.range k, c x j) - d * ∑ j ∈ Finset.range k, c y j| ≤ B := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hd, ← hb, mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_left hcounts hd
  have a := abs_le.mp (grid_sum x g n k d B hx hxg hd ht)
  have b := abs_le.mp (grid_sum y g n k d B hy hyg hd ht)
  unfold c at hmid
  have h := abs_le.mp hmid
  exact abs_le.mpr ⟨by linarith, by linarith⟩

-- The same one-gap tail estimate controls both boundary gaps.
private lemma last_gaps (g : ℕ → ℝ) (n k : ℕ) (d B : ℝ) (hk : k ≤ n)
    (hd : 0 ≤ d) (hb : n*d = B)
    (ht : (∑ i ∈ Finset.Icc 1 (n+1), max 0 (g i - k*d)) ≤ B)
    (i : ℕ) (hi : i ∈ Finset.Icc 1 (n+1)) : g i ≤ 2*B := by
  have h : max 0 (g i - k*d) ≤ B :=
    (Finset.single_le_sum (f := fun j => max 0 (g j - k*d)) (fun _ _ => le_max_left _ _) hi).trans ht
  have hk' : (k:ℝ) * d ≤ (n:ℝ) * d := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hd
  linarith [le_max_right (0:ℝ) (g i - k*d)]

private lemma finite_estimate (p : ℕ → ℝ) (hp : Monotone p) (hp1 : 0 ≤ p 1)
    (n k : ℕ) (d B : ℝ) (hn : 1 ≤ n) (hk : k ≤ n)
    (hd : 0 ≤ d) (hb : n*d = B) (hB : p 2 ≤ B)
    (ht : (∑ i ∈ Finset.Icc 1 (n+1), max 0 (p (i+1) - p i - k*d)) ≤ B)
    (hc : ∀ j ∈ Finset.range k,
      |(((Finset.Icc 1 n).filter fun i => (j:ℝ)*d < min (p (i+1) - p i) (p (i+2) - p (i+1))).card : ℝ) -
       (((Finset.Icc 1 n).filter fun i => (j:ℝ)*d < (p (i+1) - p i)/2).card : ℝ)| ≤
        1 / ((k:ℝ)+1) * n) :
    |(∑ i ∈ Finset.Icc 1 n, max (p (i+1) - p i) (p (i+2) - p (i+1))) - 3/2*p n| ≤ 10*B := by
  let g (i : ℕ) := p (i+1) - p i
  have hpos (i : ℕ) : 0 ≤ g i := sub_nonneg.mpr (hp (by omega))
  have h := compare_sums (fun i => min (g i) (g (i+1))) (fun i => g i / 2) g n k d B
    (fun i => le_min (hpos i) (hpos (i+1))) (fun i => min_le_left _ _)
    (fun i => by linarith [hpos i]) (fun i => half_le_self (hpos i)) hd hb ht hc
  have hn1 := last_gaps g n k d B hk hd hb ht n (Finset.mem_Icc.mpr (by omega))
  have hn2 := last_gaps g n k d B hk hd hb ht (n+1) (Finset.mem_Icc.mpr (by omega))
  have hl := hpos n
  have hr := hpos (n+1)
  unfold g at h hn1 hn2 hl hr
  rw [← Finset.sum_div, gap_sum] at h
  have he := abs_le.mp h
  have h12 : p 1 ≤ p 2 := hp (by decide)
  have hm := max_min_sum p n
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma transfer (p : ℕ → ℝ) (hp : Monotone p) (hp1 : 0 ≤ p 1)
    (hpinf : Tendsto p atTop atTop)
    (hcount : ∀ t : ℝ, 0 ≤ t →
      (fun n : ℕ =>
        (((Finset.Icc 1 n).filter fun i => t * (p n / n) <
          min (p (i+1) - p i) (p (i+2) - p (i+1))).card : ℝ) -
        (((Finset.Icc 1 n).filter fun i => t * (p n / n) < (p (i+1) - p i)/2).card : ℝ))
        =o[atTop] (fun n => (n:ℝ)))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.Icc 1 (n+1), max 0 (p (i+1) - p i - K * (p n / n))) ≤ ε * p n) :
    (fun n : ℕ => ∑ i ∈ Finset.Icc 1 n, max (p (i+1) - p i) (p (i+2) - p (i+1)))
      ~[atTop] (fun n : ℕ => 3/2 * p n) := by
  apply isLittleO_iff.mpr
  intro ε hε
  let δ := ε / 10
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK⟩ := htail δ hδ
  obtain ⟨k,hk⟩ := exists_nat_gt (K / δ)
  have hkd : K ≤ (k:ℝ)*δ := ((div_lt_iff₀ hδ).mp hk).le
  have hc : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range k,
      |(((Finset.Icc 1 n).filter fun i => (j:ℝ)*δ*(p n/n) <
         min (p (i+1) - p i) (p (i+2) - p (i+1))).card : ℝ) -
       (((Finset.Icc 1 n).filter fun i => (j:ℝ)*δ*(p n/n) < (p (i+1) - p i)/2).card : ℝ)| ≤
        1 / ((k:ℝ)+1) * n := by
    refine (eventually_all_finset _).mpr fun j _ => ?_
    have h := (isLittleO_iff.mp (hcount (j*δ) (by positivity)))
      (show 0 < 1 / ((k:ℝ)+1) by positivity)
    simpa [Real.norm_eq_abs] using h
  filter_upwards [hc,hK,eventually_ge_atTop k,eventually_ge_atTop 1,
      hpinf.eventually (eventually_ge_atTop (p 2 / δ))] with n hn ht hkn hn1 hp2
  let d := δ * (p n / n)
  have hpn : 0 ≤ p n := hp1.trans (hp hn1)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn1
  have hd : 0 ≤ d := by unfold d; positivity
  have hb : n*d = δ * p n := by unfold d; field_simp
  have hh : (∑ i ∈ Finset.Icc 1 (n+1), max 0 (p (i+1) - p i - k*d)) ≤ δ * p n := by
    have hKd : K * (p n / n) ≤ k*d := by
      unfold d
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hkd (by positivity)
    refine le_trans (Finset.sum_le_sum fun i _ => max_le_max le_rfl ?_) ht
    linarith
  have hB : p 2 ≤ δ * p n := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hp2
  have b := finite_estimate p hp hp1 n k d (δ * p n) hn1 hkn hd hb hB hh
    (by simpa only [d, mul_assoc] using hn)
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 3/2*p n by positivity)]
  exact b.trans (by unfold δ; nlinarith)

/-- In windows of equal total length anchored at a prime, the counts of
r-element subsets of other primes differ by o(n) between a central and
a right-end anchor. Additional primes in each window are allowed. -/
def H1 : Prop :=
  let p (i : ℕ) := (prime i : ℝ)
  ∀ t : ℝ, 0 ≤ t →
    let C (n i : ℕ) := ((Finset.Icc 1 (n+2)).filter fun j =>
      j ≠ i+1 ∧ |p j - p (i+1)| ≤ t * (p n / n)).card
    let L (n i : ℕ) := ((Finset.Icc 1 i).filter fun j =>
      p (i+1) - p j ≤ 2 * (t * (p n / n))).card
    ∀ r : ℕ, (fun n : ℕ =>
      (∑ i ∈ Finset.Icc 1 n, ((C n i).choose r : ℝ)) -
       ∑ i ∈ Finset.Icc 1 n, ((L n i).choose r : ℝ)) =o[atTop] (fun n => (n:ℝ))

/-- A geometric upper bound for the one-sided subset counts.
The threshold in n may depend on the order r. -/
def H2 : Prop :=
  let p (i : ℕ) := (prime i : ℝ)
  ∀ t : ℝ, 0 ≤ t →
    let L (n i : ℕ) := ((Finset.Icc 1 i).filter fun j =>
      p (i+1) - p j ≤ 2 * (t * (p n / n))).card
    ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℕ, ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.Icc 1 n, ((L n i).choose r : ℝ)) ≤ A^r*n

/-- For some h bounded by a constant times the mean spacing, at most
ε X integers m below X have no prime in the last h sites ending at m. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop,
      ∃ h : ℕ, (h:ℝ) * Nat.count Nat.Prime X ≤ K * X ∧
        (((Finset.range X).filter fun m =>
          ((Finset.Ico (m+1-h) (m+1)).filter Nat.Prime).card = 0).card : ℝ) ≤ ε * X

theorem main : H1 → H2 → H3 → OMA.R_oeis_a036263_R1.H1 := by
  unfold OMA.R_oeis_a036263_R1.H1
  intro h1 h2 h3
  let q (i : ℕ) := Nat.nth Nat.Prime (i-1)
  let p (i : ℕ) := (q i : ℝ)
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hq : Monotone q := fun _ _ h => hm.monotone (Nat.sub_le_sub_right h 1)
  have hp : Monotone p := fun _ _ h => Nat.cast_le.mpr (hq h)
  have he (i : ℕ) : (prime i : ℝ) = p i := by simp [prime, p, q]
  have hprime (a : ℕ) (ha : Nat.Prime a) : ∃ j, q j = a := by
    refine ⟨Nat.count Nat.Prime a + 1, ?_⟩
    simpa [q] using Nat.nth_count ha
  have hc (n : ℕ) : Nat.count Nat.Prime (q (n+2)) = n+1 := by
    simpa [q] using Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (n+1)
  have hinf : Tendsto (fun n => q (n+2)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_id
    exact le_trans (by change n ≤ n+2-1; omega) hm.le_apply
  have hqinf : Tendsto q atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+1)] with n hn
    exact le_trans (by change b ≤ n-1; omega) hm.le_apply
  have hpinf : Tendsto p atTop atTop := tendsto_natCast_atTop_atTop.comp hqinf
  have compare_windows (t : ℝ) (ht : 0 ≤ t) :
      (fun n : ℕ =>
          (((Finset.Icc 1 n).filter fun i => t * (p n / n) <
            min (p (i+1) - p i) (p (i+2) - p (i+1))).card : ℝ) -
          (((Finset.Icc 1 n).filter fun i => t * (p n / n) < (p (i+1) - p i)/2).card : ℝ))
          =o[atTop] (fun n => (n:ℝ)) := by
    let C (n i : ℕ) := ((Finset.Icc 1 (n+2)).filter fun j =>
        j ≠ i+1 ∧ |p j - p (i+1)| ≤ t * (p n / n)).card
    let L (n i : ℕ) := ((Finset.Icc 1 i).filter fun j =>
        p (i+1) - p j ≤ 2 * (t * (p n / n))).card
    unfold H1 at h1
    unfold H2 at h2
    simp only [he] at h1 h2
    obtain ⟨A,hA,hb⟩ := h2 t ht
    have hm := empty_of_moments C L A hA (h1 t ht) hb
    refine hm.congr' (Eventually.of_forall fun n => ?_) (EventuallyEq.refl _ _)
    have hC : ((Finset.Icc 1 n).filter fun i => C n i = 0) =
        ((Finset.Icc 1 n).filter fun i => t * (p n / n) <
            min (p (i+1) - p i) (p (i+2) - p (i+1))) :=
      Finset.filter_congr fun i hi => central_empty p hp n i hi _
    have hL : ((Finset.Icc 1 n).filter fun i => L n i = 0) =
        ((Finset.Icc 1 n).filter fun i => t * (p n / n) < (p (i+1) - p i)/2) :=
      Finset.filter_congr fun i hi => left_empty p hp i (Finset.mem_Icc.mp hi).1 _
    simp only [hC,hL]
  have hs := transfer p hp (Nat.cast_nonneg _) hpinf compare_windows
    (tail_of_cover q hq hprime hc hinf h3)
  simp only [Int.cast_max, Int.cast_sub, he]
  exact hs

end OMA.R_oeis_a036263_R1_H1_R1
