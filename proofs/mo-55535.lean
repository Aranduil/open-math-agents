import OMAStatements.S_mo_55535
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

-- Problem: inferring the slope of a digitized line
-- Upstream: formal-conjectures statements/mo-55535.lean:0

open OMA.S_mo_55535
open MeasureTheory Filter Set
open scoped Topology Asymptotics

lemma oma_pair {n : ℕ} {ij : ℕ × ℕ} (h : ij ∈ pairs n) :
    0 < ij.2 - ij.1 ∧ ij.2 - ij.1 ≤ n := by
  have hm : (1 ≤ ij.1 ∧ ij.1 ≤ n) ∧ (1 ≤ ij.2 ∧ ij.2 ≤ n) ∧ ij.1 < ij.2 := by
    simpa [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_assoc] using h
  rcases hm with ⟨⟨_, _⟩, ⟨_, hj⟩, hij⟩
  omega

lemma oma_endpoints (a b : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ (lo hi : ℤ) (d e : ℕ), 0 < d ∧ d ≤ n ∧ 0 < e ∧ e ≤ n ∧
    (lo : ℝ) / d < a ∧ a < (hi : ℝ) / e ∧
    f n a b = (hi : ℝ) / e - (lo : ℝ) / d := by
  classical
  have hp : (pairs n).Nonempty := by
    refine ⟨(1, 2), ?_⟩
    simp [pairs, Finset.mem_product, Finset.mem_Icc, hn, show 1 ≤ n by omega]
  obtain ⟨ij, hij, hlow⟩ := Finset.exists_mem_eq_sup' hp (lower a b)
  obtain ⟨kl, hkl, hupp⟩ := Finset.exists_mem_eq_inf' hp (upper a b)
  have aux (p : ℕ × ℕ) (hm : p ∈ pairs n) :
      (lower a b p < a ∧ a < upper a b p) ∧
      (p.2 : ℝ) - (p.1 : ℝ) = ((p.2 - p.1 : ℕ) : ℝ) := by
    have hlt : p.1 < p.2 := by have := (oma_pair hm).1; omega
    have hpos : (0 : ℝ) < (p.2 : ℝ) - (p.1 : ℝ) := by exact sub_pos.mpr (by exact_mod_cast hlt)
    have h1 := sub_half_lt_round ((p.1 : ℝ) * a + b)
    have h2 := sub_half_lt_round ((p.2 : ℝ) * a + b)
    have h3 := round_le_add_half ((p.1 : ℝ) * a + b)
    have h4 := round_le_add_half ((p.2 : ℝ) * a + b)
    refine ⟨⟨?_, ?_⟩, (Nat.cast_sub hlt.le).symm⟩
    · unfold lower
      rw [div_lt_iff₀ hpos, Int.cast_sub]
      linarith
    · unfold upper
      rw [lt_div_iff₀ hpos, Int.cast_sub]
      linarith
  obtain ⟨⟨hd, hdn⟩, ⟨he, hen⟩⟩ := And.intro (oma_pair hij) (oma_pair hkl)
  have hl := aux ij hij
  have hu := aux kl hkl
  refine ⟨round ((ij.2 : ℝ) * a + b) - round ((ij.1 : ℝ) * a + b) - 1,
    round ((kl.2 : ℝ) * a + b) - round ((kl.1 : ℝ) * a + b) + 1,
    ij.2 - ij.1, kl.2 - kl.1, hd, hdn, he, hen, ?_, ?_, ?_⟩
  · simpa [lower, hl.2, Int.cast_sub] using hl.1.1
  · simpa [upper, hu.2, Int.cast_add] using hu.1.2
  · rw [f, dif_pos hp, hlow, hupp]
    simp [lower, upper, hu.2, hl.2]

lemma oma_sep (l r : ℤ) (d e n : ℕ) (hd : 0 < d) (he : 0 < e) (hdn : d ≤ n)
    (h : (l : ℝ) / d < (r : ℝ) / e) :
    1 / ((n : ℝ) * e) ≤ (r : ℝ) / e - (l : ℝ) / d := by
  have hd' : (0 : ℝ) < d := by positivity
  have he' : (0 : ℝ) < e := by positivity
  have hz : l * (e : ℤ) < r * (d : ℤ) := by
    have hh := (div_lt_div_iff₀ hd' he').mp h
    exact_mod_cast hh
  have hz' : (1 : ℝ) ≤ (r : ℝ) * d - (l : ℝ) * e := by
    have hi : (1 : ℤ) ≤ r * (d : ℤ) - l * (e : ℤ) := by omega
    exact_mod_cast hi
  calc
    _ ≤ 1 / ((d : ℝ) * e) := by
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
    _ ≤ _ := by
      rw [div_sub_div _ _ (ne_of_gt he') (ne_of_gt hd'), mul_comm (e : ℝ) d]
      gcongr
      simpa only [mul_comm (e : ℝ) l] using hz'

lemma oma_sep' (l r : ℤ) (d e n : ℕ) (hd : 0 < d) (he : 0 < e) (hen : e ≤ n)
    (h : (l : ℝ) / d < (r : ℝ) / e) :
    1 / ((n : ℝ) * d) ≤ (r : ℝ) / e - (l : ℝ) / d := by
  have hh : ((-r : ℤ) : ℝ) / e < ((-l : ℤ) : ℝ) / d := by simpa [neg_div] using neg_lt_neg h
  simpa [neg_div, sub_eq_add_neg, add_comm] using oma_sep (-r) (-l) e d n he hd hen hh

lemma oma_width (a b : ℝ) (q : ℚ) {n : ℕ} (hn : 2 ≤ n) :
    1 / ((n : ℝ) * q.den) ≤ |a - (q : ℝ)| + f n a b := by
  obtain ⟨lo, hi, d, e, hd, hdn, he, hen, hl, hu, hf⟩ := oma_endpoints a b hn
  have hq : 0 < q.den := q.den_pos
  have hqr : (q : ℝ) = (q.num : ℝ) / q.den := Rat.cast_def q
  by_cases h : a ≤ (q : ℝ)
  · have hlt := lt_of_lt_of_le hl h
    have hh := oma_sep lo q.num d q.den n hd hq hdn (by rwa [← hqr])
    rw [← hqr] at hh
    rw [hf, abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · have hlt := lt_trans (lt_of_not_ge h) hu
    have hh := oma_sep' q.num hi q.den e n hq he hen (by rwa [← hqr])
    rw [← hqr] at hh
    rw [hf, abs_of_pos (sub_pos.mpr (lt_of_not_ge h))]
    linarith

def omaBad (c : ℝ) : Set ℝ := {x | ∀ q : ℚ, c / (q.den : ℝ)^2 ≤ |x - q|}

lemma oma_forces_bad (a b : ℝ)
    (h : (fun n : ℕ => f n a b) =O[atTop] (fun n : ℕ => (1 : ℝ) / (n : ℝ)^2)) :
    ∃ k : ℕ, 2 ≤ k ∧ a ∈ omaBad (1 / (2 * (k : ℝ))) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max (N : ℝ) 2) (2*C))
  have hkN : N ≤ k := by exact_mod_cast (show (N : ℝ) ≤ k by exact (le_max_left _ _).trans ((le_max_left _ _).trans hk.le))
  have hk2r : (2 : ℝ) ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk.le)
  have hk2 : 2 ≤ k := by exact_mod_cast hk2r
  have hkC : 2*C ≤ (k : ℝ) := (le_max_right _ _).trans hk.le
  refine ⟨k, hk2, ?_⟩
  intro q
  let n := k * q.den
  have hq : 1 ≤ q.den := q.den_pos
  have hq' : (0 : ℝ) < q.den := by positivity
  have hk' : (0 : ℝ) < k := by positivity
  have hkn : k ≤ n := by simpa [n] using Nat.mul_le_mul_left k hq
  have hf := hN n (hkN.trans hkn)
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (1 : ℝ) / (n : ℝ)^2 by positivity)] at hf
  have hfn : f n a b ≤ C * (1 / (n : ℝ)^2) := (le_abs_self _).trans hf
  have hw' := oma_width a b q (hk2.trans hkn)
  have hn' : (n : ℝ) = (k : ℝ) * (q.den : ℝ) := by simp [n]
  rw [hn'] at hfn hw'
  change 1 / (2 * (k : ℝ)) / (q.den : ℝ)^2 ≤ |a - (q : ℝ)|
  have hcalc : C * (1 / ((k : ℝ) * (q.den : ℝ))^2) ≤ 1 / (2 * (k : ℝ)) / (q.den : ℝ)^2 := by
    calc
      _ ≤ ((k : ℝ) / 2) * (1 / ((k : ℝ) * (q.den : ℝ))^2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp
  have heq : 1 / ((k : ℝ) * (q.den : ℝ) * (q.den : ℝ)) = 2 * (1 / (2 * (k : ℝ)) / (q.den : ℝ)^2) := by
    field_simp
  rw [heq] at hw'
  linarith

lemma oma_bad_null {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) : volume (omaBad c) = 0 := by
  have hd := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) (omaBad c)
  have hfalse : ∀ᵐ x ∂(volume : Measure ℝ).restrict (omaBad c), False := by
    filter_upwards [hd] with x hx
    have hlim : ENNReal.ofReal (1 - c / 4) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.2 (by linarith)
    have hev := hx.eventually (eventually_gt_nhds hlim)
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
    obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (2 / ε))
    have hn0 : 0 < n := by have := lt_of_le_of_lt (le_max_left _ _) hn; exact_mod_cast (show (0 : ℝ) < n by linarith)
    have hnε : 2 / ε < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
    obtain ⟨q, hq, hqn⟩ := Real.exists_rat_abs_sub_le_and_den_le x hn0
    let t : ℝ := 1 / (((n : ℝ) + 1) * (q.den : ℝ))
    have hq0 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    have hq1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
    have htp : 0 < t := by dsimp [t]; positivity
    have htq : t ≤ 1 / (q.den : ℝ)^2 := by
      dsimp [t]
      apply one_div_le_one_div_of_le (by positivity)
      have hqn' : (q.den : ℝ) ≤ n := by exact_mod_cast hqn
      rw [pow_two]
      gcongr
      linarith
    have htsmall : 2 * t < ε := by
      dsimp [t]
      rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
      have hh := (div_lt_iff₀ hε).mp hnε
      have hh' : (n : ℝ) ≤ ((n : ℝ) + 1) * (q.den : ℝ) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hh' hε.le]
    have hh := hεsub (show 2 * t ∈ Metric.ball 0 ε ∩ Ioi 0 by
      simp [Metric.mem_ball, abs_of_pos htp, htsmall, htp])
    let U := Metric.closedBall x (2*t)
    let V := Metric.closedBall (q : ℝ) (c*t/2)
    have hVU : V ⊆ U := by
      intro y hy
      change dist y (q : ℝ) ≤ c*t/2 at hy
      change dist y x ≤ 2*t
      have hqx : dist (q : ℝ) x ≤ t := by simpa [dist_comm (q : ℝ) x, Real.dist_eq, t] using hq
      linarith [dist_triangle y (q : ℝ) x, mul_le_mul_of_nonneg_right hc' htp.le]
    have hsub : omaBad c ∩ U ⊆ U \ V := by
      intro y hy
      refine ⟨hy.2, ?_⟩
      intro hyV
      have hlow := hy.1 q
      change dist y (q : ℝ) ≤ c*t/2 at hyV
      rw [Real.dist_eq] at hyV
      have hle : c*t ≤ c / (q.den : ℝ)^2 := by
        calc
          _ ≤ c * (1 / (q.den : ℝ)^2) := mul_le_mul_of_nonneg_left htq hc.le
          _ = _ := by ring
      linarith [mul_pos hc htp]
    have hU : volume U = ENNReal.ofReal (4*t) := by
      rw [show volume U = ENNReal.ofReal (2 * (2*t)) from Real.volume_closedBall _ _]
      congr 1; ring
    have hV : volume V = ENNReal.ofReal (c*t) := by
      rw [show volume V = ENNReal.ofReal (2 * (c*t/2)) from Real.volume_closedBall _ _]
      congr 1; ring
    have hmeasure : volume (omaBad c ∩ U) ≤ ENNReal.ofReal ((4-c)*t) := by
      calc
        _ ≤ volume (U \ V) := measure_mono hsub
        _ = _ := by
          rw [measure_sdiff hVU Metric.isClosed_closedBall.measurableSet.nullMeasurableSet (by rw [hV]; exact ENNReal.ofReal_ne_top), hU, hV,
            ← ENNReal.ofReal_sub _ (by positivity)]
          congr 1; ring
    change ENNReal.ofReal (1 - c / 4) < volume (omaBad c ∩ U) / volume U at hh
    have heq : (4-c)*t/(4*t) = 1-c/4 := by
      apply (div_eq_iff (show 4*t ≠ 0 by positivity)).2
      ring
    have hle : volume (omaBad c ∩ U) / volume U ≤ ENNReal.ofReal (1 - c / 4) := by
      calc
        _ ≤ ENNReal.ofReal ((4-c)*t) / volume U := by gcongr
        _ = ENNReal.ofReal ((4-c)*t/(4*t)) := by
          rw [hU]
          exact (ENNReal.ofReal_div_of_pos (show 0 < 4*t by positivity)).symm
        _ = _ := congrArg ENNReal.ofReal heq
    exact (not_lt_of_ge hle) hh
  have hz : (volume : Measure ℝ).restrict (omaBad c) Set.univ = 0 := by
    simpa [ae_iff] using hfalse
  simpa [Measure.restrict_apply MeasurableSet.univ] using hz

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_55535.main) := by
  intro h
  have hreal : ∀ᵐ x : ℝ, ∀ k : ℕ, 2 ≤ k → x ∉ omaBad (1 / (2 * (k : ℝ))) := by
    apply ae_all_iff.mpr
    intro k
    by_cases hk : 2 ≤ k
    · have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hc : 0 < (1 : ℝ) / (2 * (k : ℝ)) := by positivity
      have hc' : (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      simpa [ae_iff, hk] using oma_bad_null hc hc'
    · exact Eventually.of_forall fun _ hk' => (hk hk').elim
  have hprod : ∀ᵐ x : ℝ × ℝ, ∀ k : ℕ, 2 ≤ k → x.1 ∉ omaBad (1 / (2 * (k : ℝ))) :=
    Measure.quasiMeasurePreserving_fst.ae hreal
  have hfalse : ∀ᵐ x : ℝ × ℝ, False := by
    filter_upwards [h, hprod] with x hx hx'
    obtain ⟨k, hk, hk'⟩ := oma_forces_bad x.1 x.2 hx
    exact hx' k hk hk'
  have he : (volume : Measure (ℝ × ℝ)) Set.univ = 0 := by simpa [ae_iff] using hfalse
  exact IsOpen.measure_ne_zero volume isOpen_univ Set.univ_nonempty he