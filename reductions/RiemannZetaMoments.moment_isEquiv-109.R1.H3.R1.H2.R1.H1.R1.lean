import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Quadratic tests for the low side of the frozen cubic boundary

Write P for the full polynomial and P_k for its strict prefix of length k.
At fixed conjugated index k the other two indices contribute
P² - (P - P_k)² = P_k (2P - P_k).
The rotation can be discarded after this cancellation. The resulting
positive majorant uses only ordinary quadratic energies. The diagonal
cost is absorbed using the divisor estimates from the parent reduction.
Both remaining tests are signed finite sums, with no moving cutoff,
Gamma factors or integrals.
-/

-- Reduction RiemannZetaMoments.moment_isEquiv-109.R1.H3.R1.H2.R1.H1.R1 of step RiemannZetaMoments.moment_isEquiv-109.R1.H3.R1.H2.R1.H1
-- Credit: @kumagi

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1_H2_R1_H1_R1

open MeasureTheory Finset
open scoped ComplexConjugate

noncomputable section

/-- Off-diagonal contribution of the full polynomial. -/
def H1 : Prop :=
  let w (i : ℕ) : ℝ := ((i+1).divisors.card : ℝ) / Real.sqrt (i+1 : ℕ)
  let freq (i : ℕ) : ℝ := Real.log (i+1 : ℝ)
  let kernel (a b u : ℝ) : ℝ := (Real.sin (b*u) - Real.sin (a*u)) / u
  let off (a b : ℝ) (m : ℕ) : ℝ :=
    ∑ i ∈ range m, ∑ j ∈ range m, w i * w j * kernel a b (freq j - freq i)
  ∃ A C : ℝ, 1 ≤ A ∧ 0 ≤ C ∧ ∀ X a b : ℝ, A ≤ X → X ≤ a → a ≤ b → b ≤ 2*X →
    b-a ≤ 90*Real.sqrt (X*Real.log X) →
    let N := ⌊a/(2*Real.pi)⌋₊
    (∑ k ∈ range N, w k) * off a b N ≤
      C * (X*Real.log X^8*Real.sqrt (Real.log X))

/-- Off-diagonal contribution of the weighted strict prefixes. -/
def H2 : Prop :=
  let w (i : ℕ) : ℝ := ((i+1).divisors.card : ℝ) / Real.sqrt (i+1 : ℕ)
  let freq (i : ℕ) : ℝ := Real.log (i+1 : ℝ)
  let kernel (a b u : ℝ) : ℝ := (Real.sin (b*u) - Real.sin (a*u)) / u
  let off (a b : ℝ) (m : ℕ) : ℝ :=
    ∑ i ∈ range m, ∑ j ∈ range m, w i * w j * kernel a b (freq j - freq i)
  ∃ A C : ℝ, 1 ≤ A ∧ 0 ≤ C ∧ ∀ X a b : ℝ, A ≤ X → X ≤ a → a ≤ b → b ≤ 2*X →
    b-a ≤ 90*Real.sqrt (X*Real.log X) →
    let N := ⌊a/(2*Real.pi)⌋₊
    (∑ k ∈ range N, w k * off a b k) ≤
      C * (X*Real.log X^8*Real.sqrt (Real.log X))

lemma fiber (v : ℕ → ℂ) (z : ℂ) {k N : ℕ} (hk : k < N) :
    (∑ i ∈ range N, ∑ j ∈ range N,
      if min i j < k then z * v i * v j * conj (v k) else 0) =
      z * ((∑ i ∈ range k, v i) * (2 * (∑ i ∈ range N, v i) - ∑ i ∈ range k, v i)) *
        conj (v k) := by
  let u := fun i => if i < k then v i else 0
  have hu : (∑ i ∈ range N, u i) = ∑ i ∈ range k, v i := by
    have h : (range N).filter (fun i => i < k) = range k := by
      ext i; simp only [mem_filter,mem_range]; omega
    unfold u
    rw [← sum_filter, h]
  have piece (i j : ℕ) :
      (if min i j < k then z * v i * v j * conj (v k) else 0) =
      z * (u i * v j + v i * u j - u i * u j) * conj (v k) := by
    unfold u
    split_ifs <;> first | omega | ring
  simp only [piece, ← mul_sum, ← sum_mul, sum_sub_distrib, sum_add_distrib, hu]
  ring

lemma majorant (z : ℂ) (hz : ‖z‖ ≤ 1) (v : ℕ → ℂ) (N : ℕ) :
    let P (m : ℕ) := ∑ i ∈ range m, v i
    let box := range N ×ˢ (range N ×ˢ range N)
    |∑ x ∈ box.filter (fun x => min x.1 x.2.1 < x.2.2),
      (z * v x.1 * v x.2.1 * conj (v x.2.2)).re| ≤
      (∑ k ∈ range N, ‖v k‖) * ‖P N‖^2 + 2 * ∑ k ∈ range N, ‖v k‖ * ‖P k‖^2 := by
  intro P box
  have swap {f : ℕ → ℕ → ℕ → ℝ} :
      (∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, f i j k) =
      ∑ k ∈ range N, ∑ i ∈ range N, ∑ j ∈ range N, f i j k := by
    rw [sum_comm (s := range N) (t := range N) (f := fun k i => ∑ j ∈ range N, f i j k)]
    exact sum_congr rfl fun i _ => sum_comm
  unfold box
  rw [sum_filter, sum_product]
  simp only [sum_product]
  rw [swap, sum_mul, mul_sum, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  have h := congrArg Complex.re (fiber v z (mem_range.mp hk))
  simp only [Complex.re_sum, apply_ite Complex.re, Complex.zero_re] at h
  rw [h]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj]
  change ‖z‖ * (‖P k‖ * ‖2 * P N - P k‖) * ‖v k‖ ≤ _
  have hs : ‖2 * P N - P k‖ ≤ 2 * ‖P N‖ + ‖P k‖ := by
    simpa [norm_mul] using norm_sub_le (2 * P N) (P k)
  calc
    _ ≤ 1 * (‖P k‖ * (2 * ‖P N‖ + ‖P k‖)) * ‖v k‖ := by gcongr
    _ ≤ _ := by nlinarith only [mul_nonneg (norm_nonneg (v k)) (sq_nonneg (‖P N‖ - ‖P k‖))]

lemma pair_real (u v a b t : ℝ) :
    ((u : ℂ) * Complex.exp (-Complex.I*t*(a : ℂ)) *
      conj ((v : ℂ) * Complex.exp (-Complex.I*t*(b : ℂ)))).re =
      u*v*Real.cos (t*(b-a)) := by
  rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
  simp only [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg]
  rw [mul_mul_mul_comm, ← Complex.exp_add, ← Complex.ofReal_mul]
  rw [show -Complex.I*t*(a : ℂ) + Complex.I*t*(b : ℂ) =
    ((t*(b-a) : ℝ) : ℂ)*Complex.I by push_cast; ring]
  simp [Complex.mul_re, Complex.exp_re, Complex.mul_im]

lemma cosine {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    (∫ t in Set.Icc a b, Real.cos (t*u)) =
      (if u = 0 then b-a else 0) + (Real.sin (b*u) - Real.sin (a*u)) / u := by
  by_cases hu : u = 0
  · subst u
    simp [hab]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_mul_right Real.cos hu, integral_cos, if_neg hu,
    zero_add, smul_eq_mul, div_eq_inv_mul]

lemma energy_eq {a b : ℝ} (hab : a ≤ b) (w f : ℕ → ℝ) (hf : Function.Injective f)
    (v : ℕ → ℝ → ℂ)
    (hv : ∀ i t, v i t = (w i : ℂ) * Complex.exp (-Complex.I*t*(f i : ℂ))) (m : ℕ) :
    (∫ t in Set.Icc a b, ‖∑ i ∈ range m, v i t‖^2) =
      (b-a) * (∑ i ∈ range m, (w i)^2) +
      ∑ i ∈ range m, ∑ j ∈ range m, w i * w j *
        ((Real.sin (b*(f j-f i)) - Real.sin (a*(f j-f i))) / (f j-f i)) := by
  let F (i j : ℕ) (t : ℝ) := w i * w j * Real.cos (t*(f j-f i))
  have eq (t : ℝ) : ‖∑ i ∈ range m, v i t‖^2 =
      ∑ i ∈ range m, ∑ j ∈ range m, F i j t := by
    let z := ∑ i ∈ range m, v i t
    have norm : ‖z‖^2 = (z * conj z).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [norm]
    unfold z
    simp only [map_sum, sum_mul, mul_sum, Complex.re_sum, hv, pair_real, F]
    exact sum_comm
  have hF (i j : ℕ) : Continuous (F i j) := by unfold F; fun_prop
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ =>
    (show Continuous (fun t => ∑ j ∈ range m, F i j t) from
      continuous_finsetSum _ (fun j _ => hF i j)).integrableOn_Icc)]
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ (fun j _ => (hF i j).integrableOn_Icc)]
  have term (j : ℕ) : (∫ t in Set.Icc a b, F i j t) =
      (if j = i then (b-a) * w i^2 else 0) + w i*w j *
        ((Real.sin (b*(f j-f i)) - Real.sin (a*(f j-f i))) / (f j-f i)) := by
    unfold F
    rw [integral_const_mul, cosine hab, mul_add]
    simp only [sub_eq_zero, hf.eq_iff]
    split
    · subst j; ring
    · ring
  simp_rw [term]
  rw [sum_add_distrib]
  simp [hi]

lemma integrate {a b : ℝ} (N : ℕ) (w : ℕ → ℝ) (E : ℕ → ℝ → ℝ)
    (hE : ∀ k, Continuous (E k)) (g : ℝ → ℝ) (hg : Continuous g)
    (h : ∀ t, |g t| ≤ (∑ k ∈ range N, w k) * E N t +
        2 * ∑ k ∈ range N, w k * E k t) :
    (∫ t in Set.Icc a b, |g t|) ≤
      (∑ k ∈ range N, w k) * (∫ t in Set.Icc a b, E N t) +
      2 * ∑ k ∈ range N, w k * (∫ t in Set.Icc a b, E k t) := by
  have h1 : IntegrableOn (fun t => (∑ k ∈ range N, w k) * E N t) (Set.Icc a b) :=
    (continuous_const.mul (hE N)).integrableOn_Icc
  have hs (k : ℕ) : Continuous (fun t => w k * E k t) := continuous_const.mul (hE k)
  have h2 : IntegrableOn (fun t => 2 * ∑ k ∈ range N, w k * E k t) (Set.Icc a b) :=
    (continuous_const.mul (continuous_finsetSum _ (fun k _ => hs k))).integrableOn_Icc
  refine (integral_mono (hg.abs.integrableOn_Icc) (h1.add h2) h).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun k _ => (hs k).integrableOn_Icc)]
  simp only [integral_const_mul]

lemma separate {a b : ℝ} (hab : a ≤ b) (N : ℕ) (w off : ℕ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (U : ℕ → ℝ)
    (hu : ∀ k, U k = (b-a) * (∑ i ∈ range k, w i^2) + off k) :
    let W := ∑ k ∈ range N, w k
    W * U N + 2 * ∑ k ∈ range N, w k * U k ≤
      3 * W * ((b-a) * ∑ i ∈ range N, w i^2) + W * off N +
        2 * ∑ k ∈ range N, w k * off k := by
  intro W
  have h (k : ℕ) (hk : k ∈ range N) :
      w k * U k ≤ w k * ((b-a) * ∑ i ∈ range N, w i^2) + w k * off k := by
    rw [hu, mul_add]
    refine add_le_add ?_ le_rfl
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hk).le)
        (fun i _ _ => sq_nonneg (w i))) (sub_nonneg.mpr hab)) (hw k)
  have hsum := sum_le_sum h
  rw [sum_add_distrib, ← sum_mul] at hsum
  rw [hu N]
  unfold W
  linarith

set_option maxHeartbeats 1000000 in
lemma diagonal {X a b : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ Real.log X)
    (ha : X ≤ a) (hab : a ≤ b) (hb : b ≤ 2*X)
    (hlen : b-a ≤ 90*Real.sqrt (X*Real.log X)) :
    let w (i : ℕ) : ℝ := ((i+1).divisors.card : ℝ) / Real.sqrt (i+1 : ℕ)
    let N := ⌊a/(2*Real.pi)⌋₊
    3 * (∑ k ∈ range N, w k) * ((b-a) * ∑ i ∈ range N, w i^2) ≤
      207360 * (X*Real.log X^8*Real.sqrt (Real.log X)) := by
  intro w N
  have hX0 : 0 < X := by linarith
  have hL0 : 0 ≤ Real.log X := by linarith
  have hn : (N : ℝ) ≤ X := by
    have ha0 : 0 ≤ a := by linarith
    refine (Nat.floor_le (show 0 ≤ a/(2*Real.pi) by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hlog : 0 ≤ Real.log N ∧ Real.log N ≤ Real.log X := by
    by_cases h : N = 0
    · simp [h, hL0]
    have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    exact ⟨Real.log_nonneg hn1, Real.log_le_log (by linarith) hn⟩
  have hlog' : 1 + Real.log N ≤ 2 * Real.log X := by linarith
  have hmass : (∑ k ∈ range N, w k) ≤ 24*Real.sqrt N*(1+Real.log N) := by
    let d (n : ℕ) : ℝ := (n.divisors.card : ℝ)/Real.sqrt n
    change (∑ k ∈ range N, d (k+1)) ≤ _
    rw [range_eq_Ico, sum_Ico_add' d 0 N (c := 1), zero_add, Ico_add_one_right_eq_Icc]
    exact MixedCubicDivisorMass.divisor_mass N
  have he : (∑ i ∈ range N, w i^2) ≤ (1 + Real.log N)^4 :=
    MixedCubicTwistEnergy.divWeight_energy N
  have hw : 0 ≤ ∑ k ∈ range N, w k := sum_nonneg fun _ _ => by unfold w; positivity
  have hh := hlog.1
  have hb0 := sub_nonneg.mpr hab
  calc
    _ ≤ 3 * (24*Real.sqrt X*(2*Real.log X)) *
        (90*Real.sqrt (X*Real.log X)*(2*Real.log X)^4) := by
      have hmass' : (∑ k ∈ range N, w k) ≤ 24*Real.sqrt X*(2*Real.log X) :=
        hmass.trans (by gcongr)
      have he' : (∑ i ∈ range N, w i^2) ≤ (2*Real.log X)^4 :=
        he.trans (by gcongr)
      gcongr
    _ = 207360 * (X*Real.log X^5*Real.sqrt (Real.log X)) := by
      rw [Real.sqrt_mul hX0.le]
      linear_combination (207360 * Real.log X^5 * Real.sqrt (Real.log X)) *
        Real.sq_sqrt hX0.le
    _ ≤ _ := by gcongr; norm_num

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  dsimp only at h1 h2
  obtain ⟨A,C,hA,hC,hfull⟩ := h1
  obtain ⟨B,D,hB,hD,hpre⟩ := h2
  obtain ⟨T,hT,hlarge⟩ := MixedCubicFringeBudget.eventual_large
  unfold OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1_H2_R1.H1
  intro line rotation coef cutoff box term envelope lowBoundary
  refine ⟨max (max A B) T,207360+C+2*D,le_trans hA ((le_max_left _ _).trans (le_max_left _ _)),by positivity,?_⟩
  intro X a b hX ha hab hb hlen
  have hx := (max_le_iff.mp hX)
  have hxa := (max_le_iff.mp hx.1).1
  have hxb := (max_le_iff.mp hx.1).2
  let N := cutoff a
  let w (i : ℕ) : ℝ := ((i+1).divisors.card : ℝ) / Real.sqrt (i+1 : ℕ)
  let f (i : ℕ) : ℝ := Real.log (i+1 : ℝ)
  let off (m : ℕ) : ℝ := ∑ i ∈ range m, ∑ j ∈ range m, w i*w j *
    ((Real.sin (b*(f j-f i)) - Real.sin (a*(f j-f i))) / (f j-f i))
  let E (m : ℕ) (t : ℝ) := ‖∑ i ∈ range m, coef i t‖^2
  let U (m : ℕ) := ∫ t in Set.Icc a b, E m t
  have hf : Function.Injective f := by
    intro i j h
    have e : (i:ℝ)+1 = j+1 := (Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) h)
    exact_mod_cast (add_right_cancel e)
  have hE (m : ℕ) : Continuous (E m) := by
    have hs : Continuous line := by unfold line; fun_prop
    have hc (i : ℕ) : Continuous (coef i) := by
      unfold coef
      exact continuous_const.mul (hs.neg.const_cpow (Or.inl (by exact_mod_cast Nat.succ_ne_zero i)))
    exact (continuous_finsetSum _ (fun i _ => hc i)).norm.pow 2
  have hg : Continuous (lowBoundary a) :=
    continuous_finsetSum _ (fun x _ => MixedCubicTimeIntegral.term_continuous x)
  have hm (t : ℝ) :
      |lowBoundary a t| ≤ (∑ k ∈ range N, w k) * E N t +
        2 * ∑ k ∈ range N, w k * E k t := by
    have hz : ‖rotation t‖ ≤ 1 := by
      unfold rotation
      rw [norm_div, Complex.norm_conj]
      exact div_self_le_one _
    have hc (i : ℕ) : ‖coef i t‖ = w i := MixedCubicWeightedPoly.coef_norm i t
    have h := majorant (rotation t) hz (fun i => coef i t) N
    dsimp only at h
    simp only [hc] at h
    exact h
  have he (m : ℕ) : U m = (b-a) * (∑ i ∈ range m, w i^2) + off m :=
    energy_eq hab w f hf coef MixedCubicFrozen.coef_exp m
  have hdiag : 3 * (∑ k ∈ range N, w k) * ((b-a) * ∑ i ∈ range N, w i^2) ≤
      207360 * envelope X :=
    diagonal (hA.trans hxa) (hlarge X hx.2).1 ha hab hb hlen
  have h0 : (∑ k ∈ range N, w k) * off N ≤ C * envelope X :=
    hfull X a b hxa ha hab hb hlen
  have h1 : (∑ k ∈ range N, w k * off k) ≤ D * envelope X :=
    hpre X a b hxb ha hab hb hlen
  refine (integrate (a := a) (b := b) N w E hE (lowBoundary a) hg hm).trans ?_
  refine (separate hab N w off (fun i => by unfold w; positivity) U he).trans ?_
  rw [add_mul, add_mul, mul_assoc 2]
  exact add_le_add (add_le_add hdiag h0) (mul_le_mul_of_nonneg_left h1 (by norm_num))

end
end OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1_H2_R1_H1_R1
