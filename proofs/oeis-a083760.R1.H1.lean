import OMAReductions.R_oeis_a083760_R1

-- Step oeis-a083760.R1.H1
-- Credit: @charlesbreeze
-- Credit: @Dugongue (statement), @wzwzwz9394 (prefix interval observation).
-- Source: https://oeis.org/A083760
-- Credit: @thatoneguy006 (reduction).
-- Source: https://lefttosolve.com/r/187472
-- Model: GPT-6 (proof).

/- For real s tending down to 1, weight n ≡ 1 (mod 20) by Λ(n)/n^s.
   After multiplying by s-1, the total mass tends to 1/φ(20). Twisting
   by any nonconstant integral Fourier mode of log₁₀(n/M) makes the mass
   tend to zero by continuity of the regular part of the L-series.

   Thus the squared modulus of a length-N geometric sum has limiting
   integral N/φ(20). Away from the point 1 on the circle this function
   is bounded independently of N. Removing any finite prefix and all
   prime powers with exponent greater than one costs zero limiting mass.
   This forces arbitrarily large primes near the specified phase. -/

namespace PrefixAP

open ArithmeticFunction ArithmeticFunction.vonMangoldt Filter Topology
open scoped BigOperators Real

noncomputable section

abbrev a : ZMod 20 := 1
abbrev weight := residueClass a
def rate : ℝ := 2 * π / Real.log 10
def angle (x : ℝ) : ℂ := Complex.exp (↑(2 * π * x) * Complex.I)
def pos (M : ℝ) (n : ℕ) : ℝ := (Real.log n - Real.log M) / Real.log 10
def z (M : ℝ) (n : ℕ) := angle (pos M n)
def W (s : ℝ) (n : ℕ) : ℝ := weight n / (n : ℝ)^s
def w (k : ℤ) : ℂ := ↑(rate * k) * Complex.I
def twist (M : ℝ) (k : ℤ) : ℂ := Complex.exp (-(Real.log M : ℂ) * w k)
def shift (k : ℤ) (s : ℝ) : ℂ := s - w k
def mass : ℂ := (↑(Nat.totient 20) : ℂ)⁻¹

def mode (M : ℝ) (k : ℤ) (s : ℝ) :=
  twist M k * LSeries (fun n => (weight n : ℂ)) (shift k s)

lemma norm_angle (x : ℝ) : ‖angle x‖ = 1 := by
  simp [angle, Complex.norm_exp]

lemma shift_re (k : ℤ) (s : ℝ) : (shift k s).re = s := by
  simp [shift, w]

lemma mode_sum (M : ℝ) (k : ℤ) {s : ℝ} (hs : 1 < s) :
    HasSum (fun n => (W s n : ℂ) * z M n ^ k) (mode M k s) := by
  have hl : LSeriesSummable (fun n => (weight n : ℂ)) (shift k s) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by rw [shift_re]; exact_mod_cast hs))
  apply ((show Summable _ from hl).hasSum.mul_left (twist M k)).congr_fun
  intro n
  symm
  rcases eq_or_ne n 0 with rfl|hn
  · simp [LSeries.term_zero, W, weight]
  rw [LSeries.term_of_ne_zero hn]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hh : Complex.log (n : ℂ) = Real.log n := by
    rw [Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast]
  simp only [W, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg _),
    Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero hn', hh,
    z, angle, ← Complex.exp_int_mul, twist]
  rw [div_eq_mul_inv, div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
  rw [mul_left_comm, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [shift, w, pos, rate]
  push_cast
  ring

lemma mode_limit (M : ℝ) (k : ℤ) :
    Tendsto (fun s : ℝ => (s - 1 : ℂ) * mode M k s) (𝓝[>] 1)
      (𝓝 (if k = 0 then mass else 0)) := by
  have ht : Tendsto (shift k) (𝓝[>] 1) (𝓝 (shift k 1)) :=
    (show Continuous (shift k) by unfold shift; fun_prop).continuousWithinAt
  have ha : Tendsto (fun s : ℝ => LFunctionResidueClassAux a (shift k s))
      (𝓝[>] 1) (𝓝 (LFunctionResidueClassAux a (shift k 1))) := by
    refine ((continuousOn_LFunctionResidueClassAux a) _ (by simp [shift_re])).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact show 1 ≤ (shift k s).re by rw [shift_re]; exact le_of_lt hs
  have hz : Tendsto (fun s : ℝ => (s - 1 : ℂ)) (𝓝[>] 1) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (s := Set.Ioi 1) (x := 1)).tendsto.sub_const (1 : ℂ)
  have he : ∀ᶠ s : ℝ in 𝓝[>] 1, mode M k s = twist M k *
      (LFunctionResidueClassAux a (shift k s) + mass / (shift k s - 1)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    unfold mode mass
    rw [eqOn_LFunctionResidueClassAux (a := a) isUnit_one
      (show shift k s ∈ {s | 1 < s.re} by simpa only [Set.mem_ofPred_eq, shift_re, Set.mem_Ioi] using hs),
      sub_add_cancel]
  by_cases hk : k = 0
  · subst k
    rw [if_pos rfl]
    have h := (hz.mul ha).add_const mass
    rw [zero_mul, zero_add] at h
    apply h.congr'
    filter_upwards [he, self_mem_nhdsWithin] with s he hs
    have hs' : (s - 1 : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne_of_gt (show 1 < s from hs))
    rw [he]
    simp only [shift, twist, w, Int.cast_zero, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, Complex.exp_zero, one_mul]
    rw [mul_add, mul_div_cancel₀ _ hs']
  · rw [if_neg hk]
    have hs : shift k 1 - 1 ≠ 0 := by
      have h : rate ≠ 0 := by unfold rate; positivity
      simp [shift, w, h, hk, Complex.I_ne_zero]
    have h := hz.mul ((ha.add (tendsto_const_nhds (x := mass) |>.div (ht.sub_const 1) hs)).const_mul
      (twist M k))
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [he] with s he
    rw [he]
    rfl

open Finset

def window (N : ℕ) (M : ℝ) (n : ℕ) := ‖∑ i ∈ range N, (z M n)^i‖^2

def total (N : ℕ) (M s : ℝ) : ℂ :=
  ∑ i ∈ range N, ∑ j ∈ range N, mode M ((i : ℤ)-j) s

lemma kernel_sum (N : ℕ) (M : ℝ) {s : ℝ} (hs : 1 < s) :
    HasSum (fun n => W s n * window N M n) (total N M s).re := by
  have h : HasSum (fun n => ∑ i ∈ range N, ∑ j ∈ range N,
      (W s n : ℂ) * z M n ^ ((i : ℤ)-j)) (total N M s) :=
    hasSum_sum (fun i _ => hasSum_sum (fun j _ => mode_sum M ((i : ℤ)-j) hs))
  apply (Complex.hasSum_re h).congr_fun
  intro n
  have hz : ‖z M n‖ = 1 := norm_angle _
  have hne : z M n ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hconj : (starRingEnd ℂ) (z M n) = (z M n)⁻¹ := by
    apply mul_left_cancel₀ hne
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one,
      mul_inv_cancel₀ hne]
  have eq : (window N M n : ℂ) = ∑ i ∈ range N, ∑ j ∈ range N, z M n ^ ((i : ℤ)-j) := by
    unfold window
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
    simp only [map_pow, hconj, zpow_sub₀ hne, zpow_natCast, inv_pow, div_eq_mul_inv]
  simp only [← mul_sum, ← eq, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma total_limit (N : ℕ) (M : ℝ) :
    Tendsto (fun s : ℝ => (s-1) * (total N M s).re) (𝓝[>] 1)
      (𝓝 ((N : ℝ) * mass.re)) := by
  have h := tendsto_finsetSum (range N) (fun i _ =>
    tendsto_finsetSum (range N) (fun j _ => mode_limit M ((i : ℤ) - j)))
  have he : ∑ i ∈ range N, ∑ j ∈ range N, (if (i : ℤ)-j = 0 then mass else 0) =
      N * mass := by
    simp [sub_eq_zero]
    rw [sum_congr (s₂ := range N) (g := fun _ => mass) rfl (fun i hi => if_pos (mem_range.mp hi))]
    simp
  rw [he] at h
  have hh := Complex.continuous_re.continuousAt.tendsto.comp h
  simpa only [Function.comp_def, total, ← mul_sum, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero] using hh

lemma basic_sum (M : ℝ) {s : ℝ} (hs : 1 < s) :
    HasSum (W s) (total 1 M s).re := by
  simpa [window] using kernel_sum 1 M hs

lemma radius_bound (N : ℕ) (M : ℝ) (n : ℕ) :
    window N M n ≤ (N : ℝ)^2 := by
  unfold window
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine le_trans (norm_sum_le _ _) ?_
  simp [norm_pow, z, norm_angle]

lemma away_bound {M gap : ℝ} (N n : ℕ) (hgap : 0 < gap) (h : gap ≤ ‖z M n - 1‖) :
    window N M n ≤ (2 / gap)^2 := by
  unfold window
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [le_div_iff₀ hgap]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
  rw [← norm_mul, geom_sum_mul]
  refine (norm_sub_le _ _).trans ?_
  norm_num [z,norm_pow,norm_angle]

def exceptional (D n : ℕ) : ℝ :=
  (if n.Prime then 0 else weight n) / n +
    (if n < D then weight n / n else 0)

lemma exc_summable (D : ℕ) : Summable (exceptional D) := by
  have h : Summable (fun n : ℕ => if n < D then weight n / n else 0) := by
    apply summable_of_ne_finset_zero (s := range D)
    exact fun n h => if_neg (by simpa using h)
  exact (summable_residueClass_non_primes_div a).add h

lemma ordinary {n : ℕ} {s : ℝ} (hs : 1 < s) :
    0 ≤ W s n ∧ W s n ≤ weight n / n := by
  have hn : 0 ≤ weight n := residueClass_nonneg a _
  refine ⟨div_nonneg hn (by positivity),?_⟩
  rcases eq_or_ne n 0 with rfl|h
  · simp [W, weight]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  exact div_le_div_of_nonneg_left hn (by positivity)
    ((Real.rpow_one (n : ℝ)).symm.le.trans (Real.rpow_le_rpow_of_exponent_le h1 hs.le))

lemma comparison {gap M : ℝ} {D : ℕ} (hgap : 0 < gap)
    (h : ∀ n : ℕ, D ≤ n → n.Prime → n % 20 = 1 → gap ≤ ‖z M n - 1‖)
    (N : ℕ) {s : ℝ} (hs : 1 < s) :
    (total N M s).re ≤ (2 / gap)^2 * (total 1 M s).re +
      (N : ℝ)^2 * ∑' n, exceptional D n := by
  refine hasSum_le ?_ (kernel_sum N M hs)
    (((basic_sum M hs).mul_left _).add ((exc_summable D).hasSum.mul_left _))
  intro n
  obtain ⟨h0,h1⟩ := ordinary (n := n) hs
  have h2 : 0 ≤ weight n / (n : ℝ) := h0.trans h1
  have hex : 0 ≤ exceptional D n := by
    unfold exceptional
    split_ifs <;> (try simp only [zero_div]) <;> linarith
  by_cases e : D ≤ n ∧ n.Prime
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (sq_nonneg _) hex)
    by_cases he : n % 20 = 1
    · rw [mul_comm (W s n)]
      exact mul_le_mul_of_nonneg_right (away_bound N n hgap (h n e.1 e.2 he)) h0
    have hn : (n : ZMod 20) ≠ a := by
      intro hx
      apply he
      rw [← ZMod.val_natCast, hx]
      rfl
    have hw : weight n = 0 := Set.indicator_of_notMem
      (show n ∉ {x : ℕ | (x : ZMod 20) = a} from hn) (vonMangoldt ·)
    simp [W,hw]
  · apply le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) h0)
    rw [mul_comm (W s n)]
    apply mul_le_mul (radius_bound _ _ _) _ h0 (sq_nonneg _)
    unfold exceptional
    split_ifs <;> (try simp only [zero_div]) <;> first | linarith | grind

lemma near (M : ℝ) {gap : ℝ} (hgap : 0 < gap) (D : ℕ) :
    ∃ n : ℕ, D ≤ n ∧ n.Prime ∧ n % 20 = 1 ∧ ‖z M n - 1‖ < gap := by
  by_contra! h
  obtain ⟨N, hn⟩ := exists_nat_gt ((2 / gap)^2)
  let E := (N : ℝ)^2 * ∑' n, exceptional D n
  have hl : Tendsto (fun s : ℝ => (2/gap)^2 * ((s-1) * (total 1 M s).re) + (s-1)*E)
      (𝓝[>] 1) (𝓝 ((2/gap)^2 * mass.re)) := by
    have hs : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝 0) := by
      simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub_const 1
    simpa using ((total_limit 1 M).const_mul ((2/gap)^2)).add (hs.mul_const E)
  have ht : N * mass.re ≤ (2/gap)^2 * mass.re := by
    refine le_of_tendsto_of_tendsto (total_limit N M) hl ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have := mul_le_mul_of_nonneg_left (comparison hgap h N (show 1 < s from hs))
      (sub_nonneg.mpr (le_of_lt (show 1 < s from hs)))
    rwa [mul_add, mul_left_comm] at this
  have hm : 0 < mass.re := by
    unfold mass
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    exact inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (by decide : 0 < 20))
  exact (mul_lt_mul_of_pos_right hn hm).not_ge ht

lemma angle_sub (x : ℝ) (n : ℕ) : angle (x-n) = angle x := by
  unfold angle
  rw [show (↑(2 * π * (x - n)) : ℂ) * Complex.I =
      ↑(2*π*x) * Complex.I - ((n : ℤ) : ℂ)*(2*π*Complex.I) by push_cast; ring,
    Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

lemma angle_away {ε : ℝ} (hε : 0 < ε) (hh : ε ≤ 1/4) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ x : ℝ, ε ≤ x → x ≤ 1-ε → gap ≤ ‖angle x - 1‖ := by
  have hc : Continuous (fun x : ℝ => ‖angle x - 1‖) := by unfold angle; fun_prop
  obtain ⟨y, hy, hm⟩ := (isCompact_Icc (a := ε) (b := 1-ε)).exists_isMinOn
    ⟨ε, le_rfl, by linarith⟩ hc.continuousOn
  refine ⟨_, norm_pos_iff.mpr (sub_ne_zero.mpr ?_), fun x hl hu => hm (show x ∈ Set.Icc _ _ from ⟨hl,hu⟩)⟩
  intro he
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp he
  have hi := congrArg Complex.im hj
  simp at hi
  have hpi := Real.pi_pos
  have hj' : y = (j : ℝ) := by
    apply mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
    linarith
  have hl : (0 : ℝ) < j := by linarith [hy.1]
  have hu : (j : ℝ) < 1 := by linarith [hy.2]
  have hl' : (0 : ℤ) < j := by exact_mod_cast hl
  have hu' : j < (1 : ℤ) := by exact_mod_cast hu
  omega

lemma nearby (M : ℝ) {ε : ℝ} (hε : 0 < ε) (hh : ε ≤ 1/4) (D : ℕ)
    (hdn : ∀ n : ℕ, D ≤ n → 0 ≤ pos M n) :
    ∃ n r : ℕ, D ≤ n ∧ n.Prime ∧ n % 20 = 1 ∧
      (r : ℝ) - ε < pos M n ∧ pos M n < (r : ℝ) + ε := by
  obtain ⟨gap, hd, hb⟩ := angle_away hε hh
  obtain ⟨n, hn, hp, hm, h⟩ := near M hd D
  let r := ⌊pos M n⌋₊
  have hlt : pos M n < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  unfold z at h
  rw [← angle_sub (pos M n) r] at h
  by_cases h' : pos M n < (r : ℝ) + ε
  · have hx : 0 ≤ pos M n := by
      exact hdn n hn
    exact ⟨n,r,hn,hp,hm,by linarith [show (r : ℝ) ≤ pos M n from Nat.floor_le hx],h'⟩
  · have hl : 1 - ε < pos M n - r :=
      lt_of_not_ge (fun hu => h.not_ge (hb _ (by linarith) hu))
    exact ⟨n,r+1,hn,hp,hm,by push_cast; linarith,by push_cast; linarith⟩

lemma interval {low M U : ℝ} (hL : 0 < low) (hl : low < M) (hu : M < U)
    (B : ℕ) :
    ∃ n r : ℕ, B < r ∧ n.Prime ∧ n % 20 = 1 ∧
      low * 10^r < (n : ℝ) ∧ (n : ℝ) < U * 10^r := by
  have hM := hL.trans hl
  have hU := hM.trans hu
  have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  let ε := min (1/4 : ℝ) (min ((Real.log M - Real.log low) / Real.log 10)
    ((Real.log U - Real.log M) / Real.log 10))
  have hε : 0 < ε := lt_min (by norm_num)
    (lt_min (div_pos (sub_pos.mpr (Real.log_lt_log hL hl)) h10)
      (div_pos (sub_pos.mpr (Real.log_lt_log hM hu)) h10))
  have hh : ε ≤ 1/4 := min_le_left _ _
  have hlo := (le_div_iff₀ h10).mp
    (show ε ≤ (Real.log M - Real.log low) / Real.log 10 from (min_le_right _ _).trans (min_le_left _ _))
  have hhi := (le_div_iff₀ h10).mp
    (show ε ≤ (Real.log U - Real.log M) / Real.log 10 from (min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨D,hD⟩ := exists_nat_gt (M * 10^(B+1))
  have hb (n : ℕ) (hn : D ≤ n) : (B : ℝ)+1 < pos M n := by
    have hm := hD.trans_le (Nat.cast_le.mpr hn)
    have hm' := Real.log_lt_log (by positivity) hm
    rw [Real.log_mul hM.ne' (by positivity), Real.log_pow, Nat.cast_add, Nat.cast_one] at hm'
    exact (lt_div_iff₀ h10).mpr (by linarith)
  obtain ⟨n,r,hn,hp,hq,h1,h2⟩ := nearby M hε hh D (fun n hn =>
    le_trans (by positivity) (hb n hn).le)
  have hr : (B : ℝ) < r := by linarith [hb n hn]
  refine ⟨n,r,by exact_mod_cast hr,hp,hq,?_⟩
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hp.pos
  have lo := (lt_div_iff₀ h10).mp h1
  have hi := (div_lt_iff₀ h10).mp h2
  constructor
  · rw [← Real.log_lt_log_iff (by positivity) hn0, Real.log_mul hL.ne' (by positivity),
      Real.log_pow]
    linarith
  · rw [← Real.log_lt_log_iff hn0 (by positivity), Real.log_mul hU.ne' (by positivity),
      Real.log_pow]
    linarith

end
end PrefixAP

theorem OMA.solution : OMA.R_oeis_a083760_R1.H1 := by
  intro C B
  obtain ⟨n,r,hr,hp,hq,hl,hu⟩ := PrefixAP.interval
    (low := 10*C+1) (M := 10*C+5) (U := 10*C+10)
    (by positivity) (by linarith) (by linarith) B
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact ⟨d,n,lt_of_le_of_lt (by omega : B ≤ d) (Nat.lt_pow_self (by decide)),
    hp,hq,by exact_mod_cast hl.le,by exact_mod_cast hu⟩
