import OMAReductions.R_oeis_a331546_R1

-- Reduction oeis-a331546.R1.H2.R1 of step oeis-a331546.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a331546_R1_H2_R1

/-!
# Truncated collision counts for the residue image

With a equal to a fiber size, retain b = min a (2k) inputs in that fiber,
where k is least with k! at least the square root of p. This preserves the
empty fibers. Write M j for the sum of binomial coefficients b choose j.

We stop inclusion-exclusion as soon as the next count is small. Until
then M j lies between half and twice p / j!, so only one local estimate
for extending a j-element subset is needed at each such order. Integrating
t^j exp(t-1) gives weights that telescope those estimates, with a summable
error and no factor of k. The resulting bound has constant 1 + 4(A + 2T + C).

The three remaining arithmetic estimates concern the ordered pair count,
pairs removed in very large fibers, and the number of available extensions
of subsets in the capped fibers. No independence of the residues is assumed.
-/

open Finset

lemma alt_partial (b n : ℕ) :
    (∑ j ∈ range (n+1), (-1 : ℝ)^j * (Nat.choose (b+1) j : ℝ)) =
      (-1 : ℝ)^n * (Nat.choose b n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

/-- The first omitted coefficient controls the error even with a fractional
correction at that order. -/
lemma one_box_bound (m n : ℕ) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    |(∑ j ∈ range (n+1), (-1 : ℝ)^j * (m.choose j : ℝ)) -
      (if m = 0 then (1 : ℝ) else 0) -
      (-1 : ℝ)^n * a * (m.choose (n+1) : ℝ)| ≤ (m.choose (n+1) : ℝ) := by
  cases m with
  | zero => simp [sum_range_succ']
  | succ m =>
    rw [alt_partial, if_neg (Nat.succ_ne_zero _), sub_zero, mul_assoc, ← mul_sub,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_le]
    have h : (m.choose n : ℝ) ≤ ((m+1).choose (n+1) : ℝ) := by
      rw [Nat.choose_succ_succ, Nat.cast_add]
      exact le_add_of_nonneg_right (by positivity)
    have h0 : (0 : ℝ) ≤ m.choose n := by positivity
    have hc : (0 : ℝ) ≤ (m+1).choose (n+1) := by positivity
    constructor <;> nlinarith

lemma occupancy_weights :
    ∃ w : ℕ → ℝ, w 0 = 1 - Real.exp (-1) ∧
      (∀ j, 0 ≤ w j) ∧ (∀ j : ℕ, w (j+1) + ((j : ℝ) + 1) * w j = 1) := by
  let w : ℕ → ℝ := fun j => ∫ t : ℝ in (0:ℝ)..1, t^j * Real.exp (t-1)
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (x-1)) (Real.exp (t-1)) t := by
    simpa using ((hasDerivAt_id' t).sub_const 1).exp
  have hi : IntervalIntegrable (fun t : ℝ => Real.exp (t-1)) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (t-1))).intervalIntegrable 0 1
  refine ⟨w, ?_, ?_, ?_⟩
  · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
    simp [w, h]
  · intro j
    exact intervalIntegral.integral_nonneg zero_le_one fun t ht =>
      mul_nonneg (pow_nonneg ht.1 j) (Real.exp_pos _).le
  · intro j
    have ht (t : ℝ) : HasDerivAt (fun x : ℝ => x^(j+1)) (((j : ℝ) + 1) * t^j) t := by
      simpa using hasDerivAt_pow (j+1) t
    have hi' : IntervalIntegrable (fun t : ℝ => ((j : ℝ) + 1) * t^j)
        MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous (fun t : ℝ => ((j : ℝ) + 1) * t^j)).intervalIntegrable 0 1
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ => ht t) (fun t _ => hd t) hi' hi
    apply eq_sub_iff_add_eq.mp
    simpa [w, mul_assoc, intervalIntegral.integral_const_mul] using h

/-- Summation by parts for the local discrepancies M j - (j+1) M (j+1). -/
lemma weighted_extension_sum (w M : ℕ → ℝ) (hw : w 0 = 1 - Real.exp (-1))
    (hs : ∀ j : ℕ, w (j+1) + ((j : ℝ) + 1) * w j = 1) (n : ℕ) :
    (∑ j ∈ range (n+1), (-1 : ℝ)^j * w j * (M j - (j + 1 : ℝ) * M (j+1))) =
      (∑ j ∈ range (n+1), (-1 : ℝ)^j * M j) - Real.exp (-1) * M 0 -
        (-1 : ℝ)^n * ((n + 1 : ℝ) * w n) * M (n+1) := by
  induction n with
  | zero =>
    simp only [sum_range_succ, sum_range_zero, hw, pow_zero, Nat.cast_zero]
    ring
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (fun j => (-1 : ℝ)^j * M j), ih,
      pow_succ, Nat.cast_succ, show w (n+1) = 1 - ((n : ℝ) + 1) * w n by linarith [hs n]]
    ring

lemma aggregate_bound (p : ℕ) (m : ℕ → ℕ) (M : ℕ → ℝ)
    (hM : ∀ j, M j = ∑ r ∈ range p, ((m r).choose j : ℝ))
    (n : ℕ) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    |(∑ j ∈ range (n+1), (-1 : ℝ)^j * M j) -
      (∑ r ∈ range p, if m r = 0 then (1 : ℝ) else 0) -
      (-1 : ℝ)^n * a * M (n+1)| ≤ M (n+1) := by
  simp_rw [hM, mul_sum]
  rw [sum_comm, ← sum_sub_distrib, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ =>
    one_box_bound (m r) n a ha ha')

lemma extension_budget (w M : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : ∀ j : ℕ, w (j+1) + ((j : ℝ) + 1) * w j = 1)
    (B : ℝ) (h0 : |M 0 - M 1| ≤ B) (n : ℕ)
    (hd : ∀ j : ℕ, 1 ≤ j → j ≤ n → (j : ℝ) * |M j - (j + 1 : ℝ) * M (j+1)| ≤ B) :
    |∑ j ∈ range (n+1), (-1 : ℝ)^j * w j * (M j - (j + 1 : ℝ) * M (j+1))| ≤
      2 * B - B / (n + 1 : ℝ) := by
  have hw' (j : ℕ) : ((j : ℝ) + 1) * w j ≤ 1 := by linarith [hs j, hw (j+1)]
  induction n with
  | zero =>
    have h : w 0 ≤ 1 := by simpa using hw' 0
    simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, one_mul,
      Nat.cast_zero, div_one, abs_mul, abs_of_nonneg (hw 0)]
    nlinarith [abs_nonneg (M 0 - M 1)]
  | succ n ih =>
    rw [sum_range_succ]
    apply (abs_add_le _ _).trans
    have hc := hd (n+1) (by omega) le_rfl
    have ih' := ih (fun j hj hjn => hd j hj (by omega))
    have he : |(-1 : ℝ)^(n+1) * w (n+1) *
          (M (n+1) - ((↑(n+1:ℕ) : ℝ) + 1) * M (n+1+1))| ≤
        B / (n + 1 : ℝ) - B / ((↑(n+1:ℕ) : ℝ) + 1) := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (hw _)]
      have hh := mul_le_mul (hw' (n+1)) hc (by positivity) zero_le_one
      rw [Nat.cast_succ] at hh ⊢
      field_simp
      linarith
    linarith

lemma extend_moment (p B : ℝ) (M : ℕ → ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hb : 0 ≤ B) (h : |M j - p / (j.factorial : ℝ)| ≤ B)
    (hd : (j : ℝ) * |M j - (j + 1 : ℝ) * M (j+1)| ≤ B) :
    |M (j+1) - p / ((j+1).factorial : ℝ)| ≤ B := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hu : |M j - (j + 1 : ℝ) * M (j+1)| ≤ B :=
    (le_mul_of_one_le_left (abs_nonneg _) hj').trans hd
  have hpos : 0 < (j : ℝ) + 1 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    show M (j+1) - p / (((j : ℝ)+1) * (j.factorial : ℝ)) =
      (((j : ℝ)+1) * M (j+1) - p / (j.factorial : ℝ)) / ((j : ℝ)+1) by
        have hp : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
        field_simp]
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  rw [abs_le] at h hu ⊢
  constructor <;> nlinarith

/-- If there is no early stopping point, extend the moment estimate up to
the factorial cutoff, where the next count must be small. -/
lemma moment_cutoff (p B : ℝ) (M : ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) (hb : 0 ≤ B)
    (hp : 0 ≤ p) (hfac : Real.sqrt p ≤ (k.factorial : ℝ))
    (h1 : |M 1 - p| ≤ B) (hpair : |M 1 - 2 * M 2| ≤ B)
    (hstep : ∀ j : ℕ, 2 ≤ j → j < k →
      p ≤ 2 * (j.factorial : ℝ) * M j → (j.factorial : ℝ) * M j ≤ 2 * p →
      (j : ℝ) * |M j - (j + 1 : ℝ) * M (j+1)| ≤ B) :
    ∃ n : ℕ, M (n+1) ≤ Real.sqrt p + 2 * B ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ n → (j : ℝ) * |M j - (j + 1 : ℝ) * M (j+1)| ≤ B := by
  by_contra h
  have aux (i : ℕ) (hi : i + 1 ≤ k) :
      |M (i+1) - p / ((i+1).factorial : ℝ)| ≤ B ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ i → (j : ℝ) * |M j - (j + 1 : ℝ) * M (j+1)| ≤ B := by
    induction i with
    | zero => exact ⟨by simpa using h1, fun j hj hji => by omega⟩
    | succ i ih =>
      obtain ⟨he, hd⟩ := ih (by omega)
      have hbig : Real.sqrt p + 2 * B < M (i+1) :=
        lt_of_not_ge fun hm => h ⟨i, hm, hd⟩
      have hx : (↑(i+1:ℕ) : ℝ) * |M (i+1) - ((↑(i+1:ℕ) : ℝ) + 1) * M (i+1+1)| ≤ B := by
        by_cases hz : i = 0
        · subst i
          norm_num
          simpa using hpair
        have hpos : 0 < ((i+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
        rw [abs_le] at he
        apply hstep (i+1) (by omega) (by omega)
        · rw [mul_right_comm, ← div_le_iff₀ hpos]
          linarith [Real.sqrt_nonneg p]
        · rw [mul_comm, ← le_div_iff₀ hpos, mul_div_assoc]
          linarith [Real.sqrt_nonneg p]
      refine ⟨extend_moment p B M (i+1) (by omega) hb he hx, ?_⟩
      intro j hj hji
      rcases Nat.eq_or_lt_of_le hji with rfl | hlt
      · exact hx
      · exact hd j hj (by omega)
  obtain ⟨he, hd⟩ := aux (k-1) (by omega)
  apply h
  refine ⟨k-1, ?_, hd⟩
  rw [Nat.sub_add_cancel hk] at he ⊢
  have hpos : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hf : p / (k.factorial : ℝ) ≤ Real.sqrt p := by
    rw [div_le_iff₀ hpos]
    nlinarith [Real.sq_sqrt hp, mul_le_mul_of_nonneg_left hfac (Real.sqrt_nonneg p)]
  rw [abs_le] at he
  linarith

lemma empty_estimate (p k : ℕ) (m : ℕ → ℕ) (M : ℕ → ℝ)
    (hM : ∀ j, M j = ∑ r ∈ range p, ((m r).choose j : ℝ))
    (hk : 1 ≤ k) (hfac : Real.sqrt (p : ℝ) ≤ (k.factorial : ℝ))
    (B : ℝ) (hb : 0 ≤ B)
    (h1 : |M 1 - (p : ℝ)| ≤ B) (hpair : |M 1 - 2 * M 2| ≤ B)
    (hstep : ∀ j : ℕ, 2 ≤ j → j < k →
      (p : ℝ) ≤ 2 * (j.factorial : ℝ) * M j → (j.factorial : ℝ) * M j ≤ 2 * p →
      (j : ℝ) * |M j - (j + 1 : ℝ) * M (j+1)| ≤ B) :
    |(∑ r ∈ range p, if m r = 0 then (1 : ℝ) else 0) - Real.exp (-1) * p| ≤
      Real.sqrt p + 4 * B := by
  obtain ⟨n, hn, hd⟩ := moment_cutoff p B M k hk hb (by positivity) hfac h1 hpair hstep
  obtain ⟨w, hw, hw0, hs⟩ := occupancy_weights
  have hzero : M 0 = p := by simp [hM]
  have h0 : |M 0 - M 1| ≤ B := by rw [hzero, abs_sub_comm]; exact h1
  have hsum := extension_budget w M hw0 hs B h0 n hd
  rw [weighted_extension_sum w M hw hs, hzero] at hsum
  have hu : ((n : ℝ) + 1) * w n ≤ 1 := by linarith [hw0 (n+1), hs n]
  have herr := aggregate_bound p m M hM n _ (mul_nonneg (by positivity) (hw0 n)) hu
  have hr : 0 ≤ B / (n + 1 : ℝ) := by positivity
  rw [abs_le] at herr hsum ⊢
  constructor <;> linarith

lemma clipped_cost (m L : ℕ) (hL : 1 ≤ L) :
    (m : ℝ) - (min m L : ℕ) ≤ (m.choose 2 : ℝ) - ((min m L).choose 2 : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases le_or_gt (m+1) L with h | h
    · simp [min_eq_left h]
    · have hl : L ≤ m := by omega
      rw [min_eq_right hl] at ih
      rw [min_eq_right (by omega : L ≤ m+1), Nat.choose_succ_succ, Nat.choose_one_right]
      simp only [Nat.cast_add, Nat.cast_succ]
      have hm : (1 : ℝ) ≤ m := by exact_mod_cast (hL.trans hl)
      linarith

lemma size_by_fibers (p : ℕ) (f : ℕ → ℕ) (h : ∀ k < p, f k < p) :
    (((range p).image f).card : ℝ) =
      ∑ r ∈ range p, if ((range p).filter (fun k => f k = r)).card = 0 then (0 : ℝ) else 1 := by
  have sub : (range p).image f ⊆ range p := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (h k (mem_range.mp hk))
  have hsum := sum_boole (R := ℝ) (fun r => r ∈ (range p).image f) (range p)
  rw [filter_mem_eq_inter, inter_eq_right.mpr sub] at hsum
  rw [← hsum]
  apply sum_congr rfl
  intro r _
  have e : r ∈ (range p).image f ↔ 0 < ((range p).filter (fun k => f k = r)).card := by
    rw [mem_image, card_pos, filter_nonempty_iff]
  by_cases hr : r ∈ (range p).image f
  · rw [if_pos hr, if_neg (Nat.ne_of_gt (e.mp hr))]
  · rw [if_neg hr, if_pos (Nat.eq_zero_of_not_pos (mt e.mpr hr))]

lemma fiber_mass (p : ℕ) (f : ℕ → ℕ) (h : ∀ k < p, f k < p) :
    (∑ r ∈ range p, (((range p).filter (fun k => f k = r)).card : ℝ)) = (p : ℝ) := by
  have hm : Set.MapsTo f (↑(range p)) (↑(range p)) :=
    fun k hk => mem_range.mpr (h k (mem_range.mp hk))
  exact_mod_cast (card_eq_sum_card_fiberwise hm).symm.trans (card_range p)

lemma first_cutoff (p : ℕ) (hp : p.Prime) :
    ∃ k : ℕ, 1 ≤ k ∧ (k-1).factorial ^ 2 < p ∧ p ≤ k.factorial ^ 2 := by
  have hex : ∃ k : ℕ, p ≤ k.factorial ^ 2 := by
    refine ⟨p, ?_⟩
    have h := Nat.self_le_factorial p
    nlinarith [Nat.factorial_pos p]
  have hk : 1 ≤ Nat.find hex := by
    by_contra! h
    have he : Nat.find hex = 0 := by omega
    have h' := Nat.find_spec hex
    rw [he, Nat.factorial_zero, one_pow] at h'
    exact (not_le_of_gt hp.one_lt) h'
  exact ⟨_, hk, lt_of_not_ge (Nat.find_min hex (m := Nat.find hex - 1) (by omega)),
    Nat.find_spec hex⟩

lemma clip_bounds (p L : ℕ) (hL : 1 ≤ L) (a : ℕ → ℕ) (M : ℕ → ℝ)
    (hM : ∀ j, M j = ∑ r ∈ range p, ((min (a r) L).choose j : ℝ))
    (hmass : (∑ r ∈ range p, (a r : ℝ)) = (p : ℝ))
    (Q A T : ℝ) (hQ : Q = ∑ r ∈ range p, ((a r).choose 2 : ℝ))
    (hpairs : |(p : ℝ) - 2 * Q| ≤ A)
    (htail : Q - M 2 ≤ T) :
    |M 1 - (p : ℝ)| ≤ T ∧ |M 1 - 2 * M 2| ≤ A + 2 * T := by
  have hhi : M 1 ≤ (p : ℝ) := by
    rw [hM, ← hmass]
    exact sum_le_sum fun r _ => by
      rw [Nat.choose_one_right]
      exact_mod_cast min_le_left (a r) L
  have hlo : (p : ℝ) - M 1 ≤ Q - M 2 := by
    rw [hQ, hM, hM, ← hmass, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_le_sum fun r _ => by
      rw [Nat.choose_one_right]
      exact clipped_cost (a r) L hL
  rw [abs_le] at hpairs
  rw [abs_le, abs_le]
  constructor <;> constructor <;> linarith

lemma empty_and_occupied (p L : ℕ) (hL : 1 ≤ L) (f a : ℕ → ℕ)
    (h : ∀ k < p, f k < p)
    (ha : ∀ r, a r = ((range p).filter (fun x => f x = r)).card) :
    (∑ r ∈ range p, if min (a r) L = 0 then (1 : ℝ) else 0) +
       ((range p).image f).card = (p : ℝ) := by
  rw [size_by_fibers p f h, ← sum_add_distrib]
  calc
    _ = ∑ _r ∈ range p, (1 : ℝ) := by
      apply sum_congr rfl
      intro r _
      rw [← ha]
      by_cases h0 : a r = 0
      · simp [h0]
      · have hpos : min (a r) L ≠ 0 := by omega
        simp [hpos, h0]
    _ = (p : ℝ) := by simp

lemma pair_identity (p : ℕ) (f a : ℕ → ℕ) (h : ∀ k < p, f k < p)
    (ha : ∀ r, a r = ((range p).filter fun x => f x = r).card) :
    (∑ x ∈ range p, (a (f x) : ℝ)) =
      (p : ℝ) + 2 * ∑ r ∈ range p, ((a r).choose 2 : ℝ) := by
  have hm : ∀ x ∈ range p, f x ∈ range p :=
    fun x hx => mem_range.mpr (h x (mem_range.mp hx))
  have mass : (∑ r ∈ range p, (a r : ℝ)) = (p : ℝ) := by
    simp_rw [ha]
    exact fiber_mass p f h
  rw [← sum_fiberwise_of_maps_to hm (fun x => (a (f x) : ℝ)), ← mass, mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  calc
    _ = ∑ _x ∈ (range p).filter (fun x => f x = r), (a r : ℝ) := by
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, ← ha, Nat.cast_choose_two]
      ring

/-- A j-element subset in a fiber of size b admits b-j further elements. -/
lemma extension_identity (p : ℕ) (b : ℕ → ℕ) (j : ℕ) :
    (∑ r ∈ range p, ((b r).choose j : ℝ) * (1 - ((b r - j : ℕ) : ℝ))) =
      (∑ r ∈ range p, ((b r).choose j : ℝ)) -
        (j + 1 : ℝ) * ∑ r ∈ range p, ((b r).choose (j+1) : ℝ) := by
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  have h : ((b r).choose (j+1) : ℝ) * (j + 1 : ℝ) =
      ((b r).choose j : ℝ) * ((b r - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq (b r) j
  linarith

lemma prime_estimate (p : ℕ) (k : ℕ) (hk : 1 ≤ k)
    (hfac : p ≤ k.factorial ^ 2) (f : ℕ → ℕ) (hf : ∀ x < p, f x < p)
    (a : ℕ → ℕ) (ha : ∀ r, a r = ((range p).filter fun x => f x = r).card)
    (M : ℕ → ℝ) (hM : ∀ j, M j = ∑ r ∈ range p, ((min (a r) (2*k)).choose j : ℝ))
    (A T C : ℝ) (hA : 0 ≤ A) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hpair : |(p : ℝ) - 2 * ∑ r ∈ range p, ((a r).choose 2 : ℝ)| ≤ A * Real.sqrt p)
    (htail : (∑ r ∈ range p, ((a r).choose 2 : ℝ)) - M 2 ≤ T * Real.sqrt p)
    (hstep : ∀ j : ℕ, 2 ≤ j → j < k →
      (p : ℝ) ≤ 2 * (j.factorial : ℝ) * M j → (j.factorial : ℝ) * M j ≤ 2 * p →
      (j : ℝ) * |M j - (j + 1 : ℝ) * M (j+1)| ≤ C * Real.sqrt p) :
    |(((range p).image f).card : ℝ) - (1 - Real.exp (-1)) * p| ≤
      (1 + 4 * (A + 2 * T + C)) * Real.sqrt p := by
  have hL : 1 ≤ 2*k := by omega
  have hf' : Real.sqrt p ≤ (k.factorial : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hfac⟩
  have hmass : (∑ r ∈ range p, (a r : ℝ)) = (p : ℝ) := by
    simp_rw [ha]
    exact fiber_mass p f hf
  obtain ⟨hv, hq⟩ := clip_bounds p (2*k) hL a M hM hmass _ _ _ rfl hpair htail
  have hA' : 0 ≤ A * Real.sqrt p := by positivity
  have hT' : 0 ≤ T * Real.sqrt p := by positivity
  have hC' : 0 ≤ C * Real.sqrt p := by positivity
  have he := empty_estimate p k (fun r => min (a r) (2*k)) M hM hk hf'
    ((A + 2 * T + C) * Real.sqrt p) (by positivity) (hv.trans (by linarith))
    (hq.trans (by linarith))
    (fun j hj hjk lo hi => (hstep j hj hjk lo hi).trans (by linarith))
  have ho := empty_and_occupied p (2*k) hL f a hf ha
  rw [abs_le] at he ⊢
  constructor <;> linarith

/-- Count ordered pairs with equal values, including the p diagonal pairs. -/
def H1 : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ p : ℕ, p.Prime →
    let f := fun x : ℕ => (x^(x+1) + (x+1)^x) % p
    let a := fun r : ℕ => ((range p).filter fun x => f x = r).card
    |(2 : ℝ) * p - ∑ x ∈ range p, (a (f x) : ℝ)| ≤ A * Real.sqrt p

/-- Pairs lost by retaining at most 2k inputs per fiber at the factorial cutoff. -/
def H2 : Prop :=
  ∃ T : ℝ, 0 ≤ T ∧ ∀ p : ℕ, p.Prime →
    ∀ k : ℕ, 1 ≤ k → (k-1).factorial ^ 2 < p → p ≤ k.factorial ^ 2 →
    let f := fun x : ℕ => (x^(x+1) + (x+1)^x) % p
    let a := fun r : ℕ => ((range p).filter fun x => f x = r).card
    (∑ r ∈ range p, ((a r).choose 2 : ℝ)) -
      (∑ r ∈ range p, ((min (a r) (2*k)).choose 2 : ℝ)) ≤ T * Real.sqrt p

/-- Extension from j to j+1 in capped fibers, only when the j-th count
is within a factor of two of the reference value and j is below the cutoff. -/
def H3 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, p.Prime →
    ∀ k : ℕ, 1 ≤ k → (k-1).factorial ^ 2 < p → p ≤ k.factorial ^ 2 →
    let f := fun x : ℕ => (x^(x+1) + (x+1)^x) % p
    let a := fun r : ℕ => ((range p).filter fun x => f x = r).card
    let b := fun r : ℕ => min (a r) (2*k)
    let M := fun j : ℕ => ∑ r ∈ range p, ((b r).choose j : ℝ)
    ∀ j : ℕ, 2 ≤ j → j < k →
      (p : ℝ) ≤ 2 * (j.factorial : ℝ) * M j → (j.factorial : ℝ) * M j ≤ 2 * p →
      (j : ℝ) * |∑ r ∈ range p, ((b r).choose j : ℝ) *
        (1 - ((b r - j : ℕ) : ℝ))| ≤ C * Real.sqrt p

theorem main : H1 → H2 → H3 → OMA.R_oeis_a331546_R1.H2 := by
  rintro ⟨A, hA, ha⟩ ⟨T, hT, ht⟩ ⟨C, hC, hc⟩
  apply Asymptotics.IsBigO.of_bound (1 + 4 * (A + 2 * T + C))
  filter_upwards with i
  let p := Nat.nth Nat.Prime (i+4)
  have hp : p.Prime := Nat.prime_nth_prime _
  obtain ⟨k, hk, hlo, hhi⟩ := first_cutoff p hp
  let f := fun x : ℕ => (x^(x+1) + (x+1)^x) % p
  let a := fun r : ℕ => ((range p).filter fun x => f x = r).card
  let M := fun j : ℕ => ∑ r ∈ range p, ((min (a r) (2*k)).choose j : ℝ)
  have hf : ∀ x < p, f x < p := fun _ _ => Nat.mod_lt _ hp.pos
  have hpairs : |(p : ℝ) - 2 * ∑ r ∈ range p, ((a r).choose 2 : ℝ)| ≤ A * Real.sqrt p := by
    rw [show (p : ℝ) - 2 * ∑ r ∈ range p, ((a r).choose 2 : ℝ) =
      (2 : ℝ) * p - ∑ x ∈ range p, (a (f x) : ℝ) by
        rw [pair_identity p f a hf (fun _ => rfl)]
        ring]
    exact ha p hp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine prime_estimate p k hk hhi f hf a (fun _ => rfl)
    M (fun _ => rfl) A T C hA hT hC hpairs (ht p hp k hk hlo hhi) ?_
  intro j hj hjk lo hi
  unfold M
  rw [← extension_identity p (fun r => min (a r) (2*k)) j]
  exact hc p hp k hk hlo hhi j hj hjk lo hi

end OMA.R_oeis_a331546_R1_H2_R1
