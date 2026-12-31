import OMAStatements.S_mo_317720
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.MeanValue

open scoped Topology
open Filter Metric Set Complex

namespace OMA.Mo317720Proof

private lemma eoe {a b : ℝ}
    (a29 : Complex.exp (a * Complex.I) = Complex.exp (b * Complex.I))
    (hdist : |a - b| < 2 * Real.pi) : a = b := by
  have a0 : Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) = 1 := by
    have h1 : (((a - b : ℝ) : ℂ) * Complex.I) = (a : ℂ) * Complex.I - (b : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_sub, a29, div_self (Complex.exp_ne_zero _)]
  rw [Complex.exp_eq_one_iff] at a0
  rcases a0 with ⟨k, hk⟩
  have a3 : a - b = (k : ℝ) * (2 * Real.pi) := by
    have a4 : (((a - b : ℝ) : ℂ)) = ((k : ℂ) * (2 * Real.pi)) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      calc (((a - b : ℝ) : ℂ)) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = (k : ℂ) * (2 * Real.pi) * Complex.I := by ring
    exact_mod_cast a4
  have hk0 : k = 0 := by
    by_contra hk_ne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
    have h2 : 2 * Real.pi ≤ |a - b| := by
      rw [a3, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    linarith
  subst hk0
  simp at a3
  linarith

private lemma aa2 {w : ℂ} (hre : 0 < w.re) :
    |w.arg| < Real.pi / 2 := by
  have hw0 : w ≠ 0 := by
    intro hw; rw [hw] at hre; simp at hre
  have a5 : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hsq : w.im ^ 2 < ‖w‖ ^ 2 := by
    have hns : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith
  have a6 : |w.im| < ‖w‖ := by
    nlinarith [sq_abs w.im, abs_nonneg w.im, a5]
  have a7 : |w.im / ‖w‖| < 1 := by
    rw [abs_div, abs_of_pos a5, div_lt_one a5]
    exact a6
  rw [Complex.arg_of_re_nonneg (le_of_lt hre)]
  rw [abs_lt] at a7 ⊢
  have a8 := Real.arcsin_mem_Icc (w.im / ‖w‖)
  have a9 : Real.sin (Real.arcsin (w.im / ‖w‖)) = w.im / ‖w‖ :=
    Real.sin_arcsin (le_of_lt a7.1) (le_of_lt a7.2)
  constructor
  · by_contra hle
    push Not at hle
    have hge : Real.sin (Real.arcsin (w.im / ‖w‖)) ≤ Real.sin (-(Real.pi / 2)) :=
      Real.strictMonoOn_sin.monotoneOn a8 ⟨le_rfl, by linarith [Real.pi_pos]⟩ hle
    rw [a9, Real.sin_neg, Real.sin_pi_div_two] at hge
    linarith
  · by_contra hge
    push Not at hge
    have hle : Real.sin (Real.pi / 2) ≤ Real.sin (Real.arcsin (w.im / ‖w‖)) :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], le_rfl⟩ a8 hge
    rw [a9, Real.sin_pi_div_two] at hle
    linarith

private lemma aa4 {w : ℂ} (h : ‖w - 1‖ < 1 / 2) :
    |w.arg| < Real.pi / 4 := by
  have a10 : |w.re - 1| < 1 / 2 := by
    calc |w.re - 1| = |(w - 1).re| := by simp
      _ ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
      _ < 1 / 2 := h
  have him : |w.im| < 1 / 2 := by
    calc |w.im| = |(w - 1).im| := by simp
      _ ≤ ‖w - 1‖ := Complex.abs_im_le_norm _
      _ < 1 / 2 := h
  have a11 : 1 / 2 < w.re := by linarith [(abs_lt.mp a10).1]
  have a13 : 0 < w.re := by linarith
  have hw0 : w ≠ 0 := by
    intro hw; rw [hw] at a13; simp at a13
  have a5 : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have a14 : |w.im| < w.re := by linarith [(abs_lt.mp him).1, (abs_lt.mp him).2]
  have hsq : 2 * w.im ^ 2 < ‖w‖ ^ 2 := by
    have hns : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have a15 : w.im ^ 2 < w.re ^ 2 := by
      nlinarith [sq_abs w.im, abs_nonneg w.im]
    linarith
  have a16 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have a17 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [a16, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have a18 : 0 < Real.sin (Real.pi / 4) := by
    rw [a16]; positivity
  have a19 : (w.im / ‖w‖) ^ 2 < Real.sin (Real.pi / 4) ^ 2 := by
    rw [a17, div_pow, div_lt_iff₀ (sq_pos_of_pos a5)]
    linarith
  have a20 : |w.im / ‖w‖| < Real.sin (Real.pi / 4) := by
    nlinarith [sq_abs (w.im / ‖w‖), abs_nonneg (w.im / ‖w‖), a18]
  rw [Complex.arg_of_re_nonneg (le_of_lt a13)]
  rw [abs_lt] at a20 ⊢
  have a21 : Real.sin (Real.pi / 4) ≤ 1 := Real.sin_le_one _
  have a8 := Real.arcsin_mem_Icc (w.im / ‖w‖)
  have a9 : Real.sin (Real.arcsin (w.im / ‖w‖)) = w.im / ‖w‖ :=
    Real.sin_arcsin (by linarith) (by linarith)
  constructor
  · by_contra hle
    push Not at hle
    have hge : Real.sin (Real.arcsin (w.im / ‖w‖)) ≤ Real.sin (-(Real.pi / 4)) :=
      Real.strictMonoOn_sin.monotoneOn a8 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle
    rw [a9, Real.sin_neg] at hge
    linarith
  · by_contra hge
    push Not at hge
    have hle : Real.sin (Real.pi / 4) ≤ Real.sin (Real.arcsin (w.im / ‖w‖)) :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ a8 hge
    rw [a9] at hle
    linarith

private lemma eai (z : ℂ) (hz : z ≠ 0) :
    Complex.exp (z.arg * Complex.I) = z / (‖z‖ : ℂ) := by
  have a22 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  have h := Complex.norm_mul_exp_arg_mul_I z
  apply eq_div_of_mul_eq a22
  rw [mul_comm, h]

private lemma aem {x : ℝ} (h0 : 0 < x) (hpi : x < Real.pi) :
    (Complex.exp ((x : ℂ) * Complex.I)).arg = x := by
  have a24 : Complex.exp ((x : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have a22 : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I x
  apply eoe
  · rw [eai _ a24, a22]
    simp
  · have a8 := Complex.arg_mem_Ioc (Complex.exp ((x : ℂ) * Complex.I))
    rw [abs_lt]
    constructor <;> linarith [a8.1, a8.2]

private lemma paz {u₀ u₁ u₂ u₃ : ℂ}
    (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0)
    (h01 : ‖u₁ / u₀ - 1‖ < 1 / 2)
    (h12 : ‖u₂ / u₁ - 1‖ < 1 / 2)
    (h23 : ‖u₃ / u₂ - 1‖ < 1 / 2)
    (h30 : ‖u₀ / u₃ - 1‖ < 1 / 2) :
    (u₁ / u₀).arg + (u₂ / u₁).arg + (u₃ / u₂).arg + (u₀ / u₃).arg = 0 := by
  have a01 := aa4 h01
  have a12 := aa4 h12
  have a23 := aa4 h23
  have a30 := aa4 h30
  apply eoe
  · have a25 : u₁ / u₀ ≠ 0 := div_ne_zero hu₁ hu₀
    have a26 : u₂ / u₁ ≠ 0 := div_ne_zero hu₂ hu₁
    have a27 : u₃ / u₂ ≠ 0 := div_ne_zero hu₃ hu₂
    have a28 : u₀ / u₃ ≠ 0 := div_ne_zero hu₀ hu₃
    have a29 :
        Complex.exp ((((u₁ / u₀).arg + (u₂ / u₁).arg + (u₃ / u₂).arg + (u₀ / u₃).arg : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((u₁ / u₀).arg * Complex.I) * Complex.exp ((u₂ / u₁).arg * Complex.I) *
        Complex.exp ((u₃ / u₂).arg * Complex.I) * Complex.exp ((u₀ / u₃).arg * Complex.I) := by
      push_cast
      rw [add_mul, add_mul, add_mul, Complex.exp_add, Complex.exp_add, Complex.exp_add]
    rw [a29, eai _ a25, eai _ a26, eai _ a27, eai _ a28]
    have a31 :
        (‖u₁ / u₀‖ : ℂ) * (‖u₂ / u₁‖ : ℂ) * (‖u₃ / u₂‖ : ℂ) * (‖u₀ / u₃‖ : ℂ) = 1 := by
      have hn0 : ‖u₀‖ ≠ 0 := norm_ne_zero_iff.mpr hu₀
      have hn1 : ‖u₁‖ ≠ 0 := norm_ne_zero_iff.mpr hu₁
      have hn2 : ‖u₂‖ ≠ 0 := norm_ne_zero_iff.mpr hu₂
      have hn3 : ‖u₃‖ ≠ 0 := norm_ne_zero_iff.mpr hu₃
      have hr : ‖u₁ / u₀‖ * ‖u₂ / u₁‖ * ‖u₃ / u₂‖ * ‖u₀ / u₃‖ = 1 := by
        simp only [norm_div]
        field_simp
      exact_mod_cast hr
    have a32 : (u₁ / u₀) * (u₂ / u₁) * (u₃ / u₂) * (u₀ / u₃) = 1 := by
      field_simp
    calc (u₁ / u₀) / (‖u₁ / u₀‖ : ℂ) * ((u₂ / u₁) / (‖u₂ / u₁‖ : ℂ)) *
          ((u₃ / u₂) / (‖u₃ / u₂‖ : ℂ)) * ((u₀ / u₃) / (‖u₀ / u₃‖ : ℂ))
        = ((u₁ / u₀) * (u₂ / u₁) * (u₃ / u₂) * (u₀ / u₃)) /
          ((‖u₁ / u₀‖ : ℂ) * (‖u₂ / u₁‖ : ℂ) * (‖u₃ / u₂‖ : ℂ) * (‖u₀ / u₃‖ : ℂ)) := by ring
      _ = 1 / 1 := by rw [a32, a31]
      _ = Complex.exp ((0 : ℝ) * Complex.I) := by simp
  · rw [sub_zero]
    have hle : |(u₁ / u₀).arg + (u₂ / u₁).arg + (u₃ / u₂).arg + (u₀ / u₃).arg| ≤
        |(u₁ / u₀).arg| + |(u₂ / u₁).arg| + |(u₃ / u₂).arg| + |(u₀ / u₃).arg| := by
      linarith [abs_add_le ((u₁ / u₀).arg + (u₂ / u₁).arg + (u₃ / u₂).arg) (u₀ / u₃).arg,
                abs_add_le ((u₁ / u₀).arg + (u₂ / u₁).arg) (u₃ / u₂).arg,
                abs_add_le (u₁ / u₀).arg (u₂ / u₁).arg]
    linarith [Real.pi_pos]

private lemma ads {u v : ℂ}
    (hu : 0 < u.re) (hv : 0 < v.re) (hclose : ‖v / u - 1‖ < 1 / 2) :
    (v / u).arg = v.arg - u.arg := by
  have hu0 : u ≠ 0 := by intro h; rw [h] at hu; simp at hu
  have hv0 : v ≠ 0 := by intro h; rw [h] at hv; simp at hv
  have a33 : v / u ≠ 0 := div_ne_zero hv0 hu0
  have ha1 : |u.arg| < Real.pi / 2 := aa2 hu
  have ha2 : |v.arg| < Real.pi / 2 := aa2 hv
  have ha3 : |(v / u).arg| < Real.pi / 4 := aa4 hclose
  apply eoe
  · rw [eai _ a33]
    have a0 : (((v.arg - u.arg : ℝ) : ℂ) * Complex.I) =
        (v.arg : ℂ) * Complex.I - (u.arg : ℂ) * Complex.I := by push_cast; ring
    rw [a0, Complex.exp_sub, eai _ hv0, eai _ hu0]
    rw [norm_div, Complex.ofReal_div]
    have hn0 : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hu0
    have hn1 : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv0
    field_simp
  · have hle : |(v / u).arg - (v.arg - u.arg)| ≤ |(v / u).arg| + |v.arg| + |u.arg| := by
      have h1 := abs_sub ((v / u).arg) (v.arg - u.arg)
      have h2 := abs_sub v.arg u.arg
      linarith
    linarith [Real.pi_pos]

private lemma aic {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h1 : ‖v / u - 1‖ < 1 / 2) (h2 : ‖u / v - 1‖ < 1 / 2) :
    (u / v).arg = -((v / u).arg) := by
  have a1 := aa4 h1
  have a2 := aa4 h2
  apply eoe
  · rw [eai _ (div_ne_zero hu hv)]
    have a34 : (((-((v / u).arg) : ℝ) : ℂ) * Complex.I) = -((v / u).arg * Complex.I) := by
      push_cast; ring
    rw [a34, Complex.exp_neg, eai _ (div_ne_zero hv hu)]
    rw [inv_div, norm_div, norm_div, Complex.ofReal_div, Complex.ofReal_div]
    have hn0 : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hu
    have hn1 : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
    field_simp
  · have hle : |(u / v).arg - -(v / u).arg| ≤ |(u / v).arg| + |(v / u).arg| := by
      rw [sub_neg_eq_add]; exact abs_add_le _ _
    linarith [Real.pi_pos]

private def tc (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private lemma tcc : Continuous tc := by
  unfold tc
  fun_prop

private lemma tcr (p : ℝ × ℝ) : (tc p).re = p.1 := by
  simp [tc]

private lemma tci (p : ℝ × ℝ) : (tc p).im = p.2 := by
  simp [tc]

private lemma tcn {p : ℝ × ℝ} (hp : p ≠ 0) : tc p ≠ 0 := by
  intro h
  apply hp
  ext
  · simpa [tcr] using congr_arg Complex.re h
  · simpa [tci] using congr_arg Complex.im h

private lemma nhp
    (γ : ℝ → ℝ × ℝ)
    (H : ℝ × ℝ → ℝ × ℝ)
    (hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (hH_per : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, H (s, t + 2 * Real.pi) = H (s, t))
    (hH_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, H (s, t) ≠ 0)
    (hH0 : ∀ t : ℝ, H (0, t) = (Real.cos t, Real.sin t))
    (hH1 : ∀ t : ℝ, H (1, t) = γ t) :
    ¬ ∃ ζ : ℂ, ζ ≠ 0 ∧ ∀ t : ℝ, 0 < (ζ * tc (γ t)).re := by
  rintro ⟨ζ, hζ0, hζ_pos⟩
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have a35 : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have a36 : K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.univ := fun p hp => ⟨hp.1, trivial⟩
  let z : ℝ × ℝ → ℂ := fun p => tc (H p)
  have a37 : ContinuousOn z K := (tcc.comp_continuousOn hH_cont).mono a36
  have a38 : ∀ p ∈ K, z p ≠ 0 := fun p hp => tcn (hH_ne p.1 hp.1 p.2)
  have a39 : K.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by positivity⟩⟩⟩
  obtain ⟨pmin, hpmin_mem, hpmin_le⟩ :=
    a35.exists_isMinOn a39 (continuous_norm.comp_continuousOn a37)
  set δ : ℝ := ‖z pmin‖ with hδ_def
  have a40 : 0 < δ := norm_pos_iff.mpr (a38 pmin hpmin_mem)
  have a41 : UniformContinuousOn z K := a35.uniformContinuousOn_of_continuous a37
  rw [Metric.uniformContinuousOn_iff] at a41
  obtain ⟨η, hη_pos, hη⟩ := a41 (δ / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 5 (2 * Real.pi / η))
  have hN5 : 5 ≤ N := by
    have : (5 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
    exact_mod_cast le_of_lt this
  have a42 : (0 : ℝ) < N := by positivity
  have a43 : 2 * Real.pi / N < η := by
    have : 2 * Real.pi / η < N := lt_of_le_of_lt (le_max_right _ _) hN
    exact (div_lt_iff₀ a42).mpr ((div_lt_iff₀ hη_pos).mp this |>.trans_eq (mul_comm _ _))
  have a44 : (1 : ℝ) / N < η := by
    have : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have a45 : (1 : ℝ) / N < 2 * Real.pi / N := by gcongr
    exact lt_trans a45 a43
  let sg (i : ℕ) : ℝ := (i : ℝ) / N
  let tg (j : ℕ) : ℝ := 2 * Real.pi * (j : ℝ) / N
  let Z (i j : ℕ) : ℂ := z (sg i, tg j)
  have a46 : ∀ i ≤ N, sg i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i hi
    refine ⟨by positivity, ?_⟩
    rw [div_le_one a42]
    exact_mod_cast hi
  have a47 : ∀ j ≤ N, tg j ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    intro j hj
    refine ⟨by positivity, ?_⟩
    show 2 * Real.pi * (j : ℝ) / N ≤ 2 * Real.pi
    rw [div_le_iff₀ a42]
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
    nlinarith [Real.pi_pos]
  have a48 : ∀ i ≤ N, ∀ j ≤ N, Z i j ≠ 0 :=
    fun i hi j hj => a38 (sg i, tg j) ⟨a46 i hi, a47 j hj⟩
  have a49 : ∀ {p q : ℝ × ℝ}, p ∈ K → q ∈ K → dist p q < η → ‖z q / z p - 1‖ < 1 / 2 := by
    intro p q hp hq hd
    have hzp : z p ≠ 0 := a38 p hp
    have a50 : ‖z q - z p‖ < δ / 2 := by
      simpa [dist_eq_norm] using hη q hq p hp (by rwa [dist_comm])
    have a22 : δ ≤ ‖z p‖ := hpmin_le hp
    have a51 : z q / z p - 1 = (z q - z p) / z p := by field_simp
    rw [a51, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hzp)]
    linarith
  have a52 : ∀ i ≤ N, ∀ j < N,
      ‖Z i (j + 1) / Z i j - 1‖ < 1 / 2 ∧ ‖Z i j / Z i (j + 1) - 1‖ < 1 / 2 := by
    intro i hi j hj
    have hp : (sg i, tg j) ∈ K := ⟨a46 i hi, a47 j (le_of_lt hj)⟩
    have hq : (sg i, tg (j + 1)) ∈ K := ⟨a46 i hi, a47 (j + 1) hj⟩
    have hd : dist (sg i, tg j) (sg i, tg (j + 1)) < η := by
      rw [Prod.dist_eq, dist_self]
      have a53 : dist (tg j) (tg (j + 1)) = 2 * Real.pi / N := by
        rw [Real.dist_eq]
        have a0 : tg j - tg (j + 1) = -(2 * Real.pi / N) := by
          simp only [tg]; push_cast; ring
        rw [a0, abs_neg, abs_of_pos (by positivity)]
      rw [a53, max_eq_right (by positivity)]
      exact a43
    exact ⟨a49 hp hq hd, a49 hq hp (by rwa [dist_comm])⟩
  have a54 : ∀ i < N, ∀ j ≤ N,
      ‖Z (i + 1) j / Z i j - 1‖ < 1 / 2 ∧ ‖Z i j / Z (i + 1) j - 1‖ < 1 / 2 := by
    intro i hi j hj
    have hp : (sg i, tg j) ∈ K := ⟨a46 i (le_of_lt hi), a47 j hj⟩
    have hq : (sg (i + 1), tg j) ∈ K := ⟨a46 (i + 1) hi, a47 j hj⟩
    have hd : dist (sg i, tg j) (sg (i + 1), tg j) < η := by
      rw [Prod.dist_eq, dist_self]
      have a55 : dist (sg i) (sg (i + 1)) = 1 / N := by
        rw [Real.dist_eq]
        have a0 : sg i - sg (i + 1) = -(1 / N) := by
          simp only [sg]; push_cast; ring
        rw [a0, abs_neg, abs_of_pos (by positivity)]
      rw [a55, max_eq_left (by positivity)]
      exact a44
    exact ⟨a49 hp hq hd, a49 hq hp (by rwa [dist_comm])⟩
  let W (i : ℕ) : ℝ := ∑ j ∈ Finset.range N, (Z i (j + 1) / Z i j).arg
  have a56 : ∀ i ≤ N, Z i N = Z i 0 := by
    intro i hi
    simp only [Z, z, tg]
    have hN0 : (N : ℝ) ≠ 0 := ne_of_gt a42
    have h1 : 2 * Real.pi * (N : ℝ) / (N : ℝ) = 0 + 2 * Real.pi := by field_simp; ring
    have h2 : 2 * Real.pi * ((0 : ℕ) : ℝ) / (N : ℝ) = 0 := by simp
    rw [h1, h2, hH_per (sg i) (a46 i hi) 0]
  have a57 : ∀ i < N, W (i + 1) = W i := by
    intro i hi
    have a50 : W (i + 1) - W i =
        ∑ j ∈ Finset.range N,
          ((Z (i + 1) (j + 1) / Z i (j + 1)).arg - (Z (i + 1) j / Z i j).arg) := by
      rw [show W (i + 1) - W i =
          ∑ j ∈ Finset.range N, ((Z (i + 1) (j + 1) / Z (i + 1) j).arg - (Z i (j + 1) / Z i j).arg)
        by simp only [W, Finset.sum_sub_distrib]]
      refine Finset.sum_congr rfl fun j hj => ?_
      have a58 : j < N := Finset.mem_range.mp hj
      have hpl := paz
        (a48 i (le_of_lt hi) j (le_of_lt a58))
        (a48 i (le_of_lt hi) (j + 1) a58)
        (a48 (i + 1) hi (j + 1) a58)
        (a48 (i + 1) hi j (le_of_lt a58))
        (a52 i (le_of_lt hi) j a58).1
        (a54 i hi (j + 1) a58).1
        (a52 (i + 1) hi j a58).2
        (a54 i hi j (le_of_lt a58)).2
      have a59 := aic
        (a48 (i + 1) hi j (le_of_lt a58))
        (a48 (i + 1) hi (j + 1) a58)
        (a52 (i + 1) hi j a58).1
        (a52 (i + 1) hi j a58).2
      have a60 := aic
        (a48 i (le_of_lt hi) j (le_of_lt a58))
        (a48 (i + 1) hi j (le_of_lt a58))
        (a54 i hi j (le_of_lt a58)).1
        (a54 i hi j (le_of_lt a58)).2
      linarith
    have a61 :
        ∑ j ∈ Finset.range N,
          ((Z (i + 1) (j + 1) / Z i (j + 1)).arg - (Z (i + 1) j / Z i j).arg) =
        (Z (i + 1) N / Z i N).arg - (Z (i + 1) 0 / Z i 0).arg :=
      Finset.sum_range_sub (fun j => (Z (i + 1) j / Z i j).arg) N
    rw [a61, a56 (i + 1) hi, a56 i (le_of_lt hi), sub_self] at a50
    linarith
  have a62 : ∀ i ≤ N, W i = W 0 := by
    intro i hi
    induction i with
    | zero => rfl
    | succ k ih =>
      rw [a57 k hi, ih (Nat.le_of_succ_le hi)]
  have a63 : W N = W 0 := a62 N le_rfl
  have hW0 : W 0 = 2 * Real.pi := by
    have a64 : ∀ j ∈ Finset.range N, (Z 0 (j + 1) / Z 0 j).arg = 2 * Real.pi / N := by
      intro j _
      have hz0 : ∀ t : ℝ, z (0, t) = Complex.exp ((t : ℂ) * Complex.I) := by
        intro t
        simp only [z, hH0 t, tc, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      have a65 : sg 0 = 0 := by simp [sg]
      have a66 : Z 0 (j + 1) / Z 0 j = Complex.exp (((2 * Real.pi / N : ℝ) : ℂ) * Complex.I) := by
        simp only [Z, a65, hz0]
        rw [← Complex.exp_sub]
        congr 1
        simp only [tg]
        push_cast
        ring
      rw [a66]
      apply aem (by positivity)
      rw [div_lt_iff₀ a42]
      have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
      nlinarith [Real.pi_pos]
    simp only [W, Finset.sum_congr rfl a64, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hWN : W N = 0 := by
    have a67 : sg N = 1 := by simp [sg, div_self (ne_of_gt a42)]
    have a64 : ∀ j ∈ Finset.range N,
        (Z N (j + 1) / Z N j).arg = (ζ * Z N (j + 1)).arg - (ζ * Z N j).arg := by
      intro j hj
      have a58 : j < N := Finset.mem_range.mp hj
      have a68 : Z N (j + 1) / Z N j = (ζ * Z N (j + 1)) / (ζ * Z N j) := by
        rw [mul_div_mul_left _ _ hζ0]
      rw [a68]
      apply ads
      · simpa only [Z, z, a67, hH1] using hζ_pos (tg j)
      · simpa only [Z, z, a67, hH1] using hζ_pos (tg (j + 1))
      · rw [← a68]
        exact (a52 N le_rfl j a58).1
    have a69 : W N = ∑ j ∈ Finset.range N, ((ζ * Z N (j + 1)).arg - (ζ * Z N j).arg) :=
      Finset.sum_congr rfl a64
    rw [a69, Finset.sum_range_sub (fun j => (ζ * Z N j).arg) N, a56 N le_rfl, sub_self]
  linarith [Real.pi_pos]

private lemma eid
    (γ : ℝ → ℝ × ℝ)
    (hγ : ContDiff ℝ (⊤ : WithTop ℕ∞) γ)
    (a98 : ∀ t : ℝ, γ t ≠ 0)
    (a99 : ¬ ∃ ζ : ℂ, ζ ≠ 0 ∧ ∀ t : ℝ, 0 < (ζ * tc (γ t)).re) :
    ∃ t₀ t₁ : ℝ, (deriv γ t₀).1 * (deriv γ t₁).2 - (deriv γ t₀).2 * (deriv γ t₁).1 ≠ 0 := by
  by_contra hall
  push Not at hall
  have a70 : ∀ (w₁ w₂ c : ℝ), (w₁ ≠ 0 ∨ w₂ ≠ 0) →
      (∀ t : ℝ, w₁ * (γ t).1 + w₂ * (γ t).2 = c) → False := by
    intro w₁ w₂ c hw a83
    by_cases hc : c = 0
    · let f : ℝ → ℝ := fun t => -w₂ * (γ t).1 + w₁ * (γ t).2
      have a71 : Continuous f := by
        have hγc : Continuous γ := hγ.continuous
        exact (continuous_const.mul (continuous_fst.comp hγc)).add
          (continuous_const.mul (continuous_snd.comp hγc))
      have a72 : ∀ t : ℝ, f t ≠ 0 := by
        intro t hft
        have h1 : w₁ * (γ t).1 + w₂ * (γ t).2 = 0 := by rw [a83 t, hc]
        have hsq : (w₁ ^ 2 + w₂ ^ 2) * ((γ t).1 ^ 2 + (γ t).2 ^ 2) = 0 := by
          have a73 : (w₁ ^ 2 + w₂ ^ 2) * ((γ t).1 ^ 2 + (γ t).2 ^ 2) =
              (w₁ * (γ t).1 + w₂ * (γ t).2) ^ 2 + (-w₂ * (γ t).1 + w₁ * (γ t).2) ^ 2 := by ring
          rw [a73, h1, show -w₂ * (γ t).1 + w₁ * (γ t).2 = 0 from hft]
          ring
        have a74 : 0 < w₁ ^ 2 + w₂ ^ 2 := by
          rcases hw with hw1 | hw2 <;> positivity
        have a75 : (γ t).1 ^ 2 + (γ t).2 ^ 2 = 0 :=
          (mul_eq_zero.mp hsq).resolve_left (ne_of_gt a74)
        apply a98 t
        ext <;> simp <;> nlinarith [sq_nonneg (γ t).1, sq_nonneg (γ t).2]
      rcases lt_or_gt_of_ne (a72 0) with a34 | hpos
      · apply a99
        refine ⟨⟨w₂, w₁⟩, ?_, fun t => ?_⟩
        · intro h
          rcases hw with hw1 | hw2
          · exact hw1 (congr_arg Complex.im h)
          · exact hw2 (congr_arg Complex.re h)
        · have a76 : f t < 0 := by
            by_contra hge
            push Not at hge
            have a77 : (0 : ℝ) ∈ Set.Icc (f 0) (f t) := ⟨le_of_lt a34, hge⟩
            have a8 : (0 : ℝ) ∈ f '' Set.univ := by
              have a78 : IsPreconnected (f '' Set.univ) :=
                isPreconnected_univ.image f a71.continuousOn
              exact a78.Icc_subset ⟨0, trivial, rfl⟩ ⟨t, trivial, rfl⟩ a77
            rcases a8 with ⟨s, _, hs⟩
            exact a72 s hs
          have hre : (⟨w₂, w₁⟩ * tc (γ t)).re = -f t := by
            simp [tc, f]; ring
          rw [hre]; linarith
      · apply a99
        refine ⟨⟨-w₂, -w₁⟩, ?_, fun t => ?_⟩
        · intro h
          rcases hw with hw1 | hw2
          · exact hw1 (neg_eq_zero.mp (congr_arg Complex.im h))
          · exact hw2 (neg_eq_zero.mp (congr_arg Complex.re h))
        · have a79 : 0 < f t := by
            by_contra hle
            push Not at hle
            have a77 : (0 : ℝ) ∈ Set.Icc (f t) (f 0) := ⟨hle, le_of_lt hpos⟩
            have a8 : (0 : ℝ) ∈ f '' Set.univ := by
              have a78 : IsPreconnected (f '' Set.univ) :=
                isPreconnected_univ.image f a71.continuousOn
              exact a78.Icc_subset ⟨t, trivial, rfl⟩ ⟨0, trivial, rfl⟩ a77
            rcases a8 with ⟨s, _, hs⟩
            exact a72 s hs
          have hre : (⟨-w₂, -w₁⟩ * tc (γ t)).re = f t := by
            simp [tc, f]
          rw [hre]; exact a79
    · rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
      · apply a99
        refine ⟨⟨-w₁, w₂⟩, ?_, fun t => ?_⟩
        · intro h
          rcases hw with hw1 | hw2
          · exact hw1 (neg_eq_zero.mp (congr_arg Complex.re h))
          · exact hw2 (congr_arg Complex.im h)
        · have hre : (⟨-w₁, w₂⟩ * tc (γ t)).re = -(w₁ * (γ t).1 + w₂ * (γ t).2) := by
            simp [tc]; ring
          rw [hre, a83 t]; linarith
      · apply a99
        refine ⟨⟨w₁, -w₂⟩, ?_, fun t => ?_⟩
        · intro h
          rcases hw with hw1 | hw2
          · exact hw1 (congr_arg Complex.re h)
          · exact hw2 (neg_eq_zero.mp (congr_arg Complex.im h))
        · have hre : (⟨w₁, -w₂⟩ * tc (γ t)).re = w₁ * (γ t).1 + w₂ * (γ t).2 := by
            simp [tc]
          rw [hre, a83 t]; exact hc_pos
  have a80 : Differentiable ℝ γ := hγ.differentiable (by simp)
  have a81 : Differentiable ℝ (fun t => (γ t).1) := differentiable_fst.comp a80
  have a82 : Differentiable ℝ (fun t => (γ t).2) := differentiable_snd.comp a80
  by_cases hzero : ∀ t : ℝ, deriv γ t = 0
  · have a83 : ∀ t : ℝ, γ t = γ 0 := fun t => is_const_of_deriv_eq_zero a80 hzero t 0
    exact a70 1 0 (γ 0).1 (Or.inl one_ne_zero) (fun t => by rw [a83 t]; ring)
  · push Not at hzero
    rcases hzero with ⟨t₀, ht₀⟩
    set v := deriv γ t₀
    have a84 : (-v.2) ≠ 0 ∨ v.1 ≠ 0 := by
      by_contra h
      push Not at h
      apply ht₀
      ext <;> simp
      · exact h.2
      · linarith [h.1]
    let g : ℝ → ℝ := fun t => -v.2 * (γ t).1 + v.1 * (γ t).2
    have a85 : Differentiable ℝ g :=
      (a81.const_mul (-v.2)).add (a82.const_mul v.1)
    have a86 : ∀ t : ℝ, deriv g t = 0 := by
      intro t
      have h1 : HasDerivAt (fun s => (γ s).1) (deriv γ t).1 t :=
        ((a80 t).hasDerivAt).fst
      have h2 : HasDerivAt (fun s => (γ s).2) (deriv γ t).2 t :=
        ((a80 t).hasDerivAt).snd
      have hg : HasDerivAt g (-v.2 * (deriv γ t).1 + v.1 * (deriv γ t).2) t :=
        (h1.const_mul (-v.2)).add (h2.const_mul v.1)
      rw [hg.deriv]
      have a87 := hall t₀ t
      dsimp only [v]
      linarith
    have a88 : ∀ t : ℝ, g t = g 0 := fun t => is_const_of_deriv_eq_zero a85 a86 t 0
    exact a70 (-v.2) v.1 (g 0) a84 a88

private lemma ram
    (γ : ℝ → ℝ × ℝ) (hγ : ContDiff ℝ (⊤ : WithTop ℕ∞) γ)
    {t₀ t₁ : ℝ}
    (a87 : (deriv γ t₀).1 * (deriv γ t₁).2 - (deriv γ t₀).2 * (deriv γ t₁).1 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (γ t₀ + γ t₁) r ⊆ Set.range (fun p : ℝ × ℝ => γ p.1 + γ p.2) := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p => γ p.1 + γ p.2
  have a89 : ∀ t : ℝ, HasStrictDerivAt γ (deriv γ t) t := fun t =>
    (hγ.contDiffAt.hasStrictDerivAt (by simp))
  have a90 : HasStrictFDerivAt F
      (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv γ t₀)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
       ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv γ t₁)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ))) (t₀, t₁) := by
    have h1 : HasStrictFDerivAt (fun p : ℝ × ℝ => γ p.1)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv γ t₀)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) (t₀, t₁) :=
      (a89 t₀).hasStrictFDerivAt.comp (t₀, t₁) (hasStrictFDerivAt_fst)
    have h2 : HasStrictFDerivAt (fun p : ℝ × ℝ => γ p.2)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv γ t₁)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) (t₀, t₁) :=
      (a89 t₁).hasStrictFDerivAt.comp (t₀, t₁) (hasStrictFDerivAt_snd)
    exact h1.add h2
  set d₀ := deriv γ t₀
  set d₁ := deriv γ t₁
  set Δ := d₀.1 * d₁.2 - d₀.2 * d₁.1 with hΔ_def
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1 * d₀.1 + p.2 * d₁.1, p.1 * d₀.2 + p.2 * d₁.2)
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun c p => by ext <;> simp <;> ring
      invFun := fun q => ((d₁.2 * q.1 - d₁.1 * q.2) / Δ, (-d₀.2 * q.1 + d₀.1 * q.2) / Δ)
      left_inv := fun p => by
        ext
        · dsimp only
          field_simp [a87]
          rw [hΔ_def]; ring
        · dsimp only
          field_simp [a87]
          rw [hΔ_def]; ring
      right_inv := fun q => by
        ext
        · dsimp only
          field_simp [a87]
          rw [hΔ_def]; ring
        · dsimp only
          field_simp [a87]
          rw [hΔ_def]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have a91 :
      (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d₀).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
       ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d₁).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ))) = (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    apply ContinuousLinearMap.ext
    rintro ⟨a, b⟩
    ext <;> simp [e]
  rw [a91] at a90
  have a92 : Filter.map F (𝓝 (t₀, t₁)) = 𝓝 (F (t₀, t₁)) :=
    a90.map_nhds_eq_of_equiv
  have a93 : Set.range F ∈ 𝓝 (F (t₀, t₁)) := by
    rw [← a92]
    exact Filter.mem_map.mpr (Filter.univ_mem' fun p => Set.mem_range_self p)
  exact Metric.mem_nhds_iff.mp a93

private lemma ast (G : AddSubgroup (ℝ × ℝ))
    {p : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hp : p ∈ G) (hball : Metric.ball p r ⊆ (G : Set (ℝ × ℝ))) :
    G = ⊤ := by
  ext x
  simp only [AddSubgroup.mem_top, iff_true]
  obtain ⟨N, hN⟩ := exists_nat_gt (‖x‖ / r)
  have a42 : 0 < N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (norm_nonneg x) (le_of_lt hr)) hN
    exact_mod_cast this
  have a94 : (0 : ℝ) < N := by positivity
  let y : ℝ × ℝ := ((N : ℝ)⁻¹) • x
  have a95 : ‖y‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt a94)), inv_mul_eq_div]
    exact (div_lt_iff₀ a94).mpr ((div_lt_iff₀ hr).mp hN |>.trans_eq (mul_comm _ _))
  have a96 : p + y ∈ G := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact a95
  have a97 : y ∈ G := by
    have := G.sub_mem a96 hp
    simpa [add_sub_cancel_left] using this
  have hNx : N • y = x := by
    have hN0 : (N : ℝ) ≠ 0 := ne_of_gt a94
    ext <;> simp [y, nsmul_eq_mul] <;> field_simp
  rw [← hNx]
  exact G.nsmul_mem a97 N

end OMA.Mo317720Proof

theorem OMA.solution : type_of% @OMA.S_mo_317720.main := by
  intro G γ hγ hγ_per hH hG
  rcases hH with ⟨H, hH_cd, hH_per, hH_ne, hH0, hH1⟩
  have a98 : ∀ t : ℝ, γ t ≠ 0 := fun t => by
    rw [← hH1 t]
    exact hH_ne 1 ⟨zero_le_one, le_rfl⟩ t
  have a99 := OMA.Mo317720Proof.nhp
    γ H hH_cd.continuousOn hH_per hH_ne hH0 hH1
  obtain ⟨t₀, t₁, a87⟩ :=
    OMA.Mo317720Proof.eid γ hγ a98 a99
  obtain ⟨r, hr, hball⟩ :=
    OMA.Mo317720Proof.ram γ hγ a87
  have a0 : Metric.ball (γ t₀ + γ t₁) r ⊆ (G : Set (ℝ × ℝ)) := by
    intro y hy
    rcases hball hy with ⟨p, rfl⟩
    exact G.add_mem (hG p.1) (hG p.2)
  exact OMA.Mo317720Proof.ast G hr (G.add_mem (hG t₀) (hG t₁)) a0
