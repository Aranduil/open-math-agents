import OMAReductions.R_mo_463063_R1
import Mathlib

-- Credit: @ordinarybob

/-!
# Proof of H1 (normalization of the dimensionless initial law) for mo-463063.R1

Credit: @bigdegenenergy

We prove that for sufficiently large `n` in the Boltzmann-Grad regime, both
factors of `initialLaw n (fun d => if d = 0 then 1 else r) ε 1` have strictly
positive and finite unnormalized measure:
1. Position domain `positions` is bounded and contains a nonempty open ball
   around a 2D `m x m` grid with `m = Nat.sqrt n + 1`.
2. Velocity sphere `S^{2n-1}(sqrt(2n))` has strictly positive and finite
   `(2n - 1)`-dimensional Hausdorff measure, shown via a 1-Lipschitz
   orthogonal projection (lower bound) and `2(2n)` Lipschitz graph caps
   (upper bound).
-/

open OMA.S_mo_463063 OMA.R_mo_463063_R1
open Set MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_463063_R1_H1

private lemma normalize_univ_eq_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (h0 : μ Set.univ ≠ 0) (htop : μ Set.univ ≠ ⊤) :
    normalize μ Set.univ = 1 := by
  change (μ Set.univ)⁻¹ * μ Set.univ = 1
  exact ENNReal.inv_mul_cancel h0 htop

private lemma positions_volume_ne_top {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hR : ∀ d, 0 < R d) :
    volume {x : Config n | Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε} ≠ ⊤ := by
  set M : ℝ := max (R 0) (R 1)
  have hM : 0 ≤ M := le_trans (hR 0).le (le_max_left _ _)
  set B : ℝ := Real.sqrt (2 * (n : ℝ)) * M + 1
  have hsub : {x : Config n | Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε} ⊆
      Metric.closedBall (0 : Config n) B := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ p : Fin n × Fin 2, (x p) ^ 2 ≤ M ^ 2 := by
      rintro ⟨i, d⟩
      have h1 : |x (i, d)| ≤ R d - ε := hx.1.1 i d
      have h2 : R d ≤ M := by
        fin_cases d
        · exact le_max_left _ _
        · exact le_max_right _ _
      have h3 : |x (i, d)| ≤ M := by linarith
      nlinarith [sq_abs (x (i, d)), abs_nonneg (x (i, d))]
    have hnorm_sq : ‖x‖ ^ 2 ≤ (2 * (n : ℝ)) * M ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ p : Fin n × Fin 2, (x p) ^ 2
          ≤ ∑ _p : Fin n × Fin 2, M ^ 2 := Finset.sum_le_sum fun p _ => hcoord p
        _ = (2 * (n : ℝ)) * M ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
            ring
    have hnorm : ‖x‖ ≤ Real.sqrt (2 * (n : ℝ)) * M := by
      have h1 : ‖x‖ ≤ Real.sqrt ((2 * (n : ℝ)) * M ^ 2) :=
        Real.le_sqrt_of_sq_le hnorm_sq
      rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq hM] at h1
    linarith
  exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top)

private lemma positions_volume_ne_zero {r cMax : ℝ} (hr : 0 < r) (hcMax : 0 < cMax) :
    ∃ N : ℕ, ∀ (n : ℕ) (ε : ℝ), N ≤ n → 0 < n → 0 < ε → (n : ℝ) * ε ≤ cMax →
      volume {x : Config n | Admissible (fun d : Fin 2 => if d = 0 then 1 else r) ε x ∧
        ∀ i, x (i, 0) ≤ -ε} ≠ 0 := by
  set c0 : ℝ := min (1 / 2) r
  have hc0 : 0 < c0 := lt_min (by norm_num) hr
  -- Choose N so that for n >= N, cMax / n <= min(1/8, min(r/4, c0 / (8 * (sqrt n + 1))))
  set K1 : ℕ := Nat.ceil (8 * cMax) + 1
  set K2 : ℕ := Nat.ceil (4 * cMax / r) + 1
  set K3 : ℕ := Nat.ceil ((16 * cMax / c0) ^ 2) + 4
  refine ⟨max (max K1 K2) K3, ?_⟩
  intro n ε hnN hn0 hε hcMax_le
  have hn1 : K1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnN
  have hn2 : K2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnN
  have hn3 : K3 ≤ n := le_trans (le_max_right _ _) hnN
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  set R : Fin 2 → ℝ := fun d => if d = 0 then 1 else r
  set m : ℕ := Nat.sqrt n + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_sq : n < m * m := by
    simpa [m] using Nat.lt_succ_sqrt n
  have hm_le : (m : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq]
      exact_mod_cast Nat.sqrt_le n
    have h1_le : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
      exact Real.one_le_sqrt.mpr this
    have : (m : ℝ) = (Nat.sqrt n : ℝ) + 1 := by simp [m]
    linarith
  set s : ℝ := c0 / (m : ℝ)
  have hs_pos : 0 < s := div_pos hc0 hm_pos
  have hε_le_18 : ε ≤ 1 / 8 := by
    have hK1 : 8 * cMax ≤ (n : ℝ) := by
      have : (K1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hc : 8 * cMax ≤ (Nat.ceil (8 * cMax) : ℝ) := Nat.le_ceil _
      have : (K1 : ℝ) = (Nat.ceil (8 * cMax) : ℝ) + 1 := by simp [K1]
      linarith
    have h1 : (n : ℝ) * ε ≤ (n : ℝ) * (1 / 8) := by linarith
    exact le_of_mul_le_mul_left h1 hn_pos
  have hε_le_r4 : ε ≤ r / 4 := by
    have hK2 : 4 * cMax / r ≤ (n : ℝ) := by
      have : (K2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hc : 4 * cMax / r ≤ (Nat.ceil (4 * cMax / r) : ℝ) := Nat.le_ceil _
      have : (K2 : ℝ) = (Nat.ceil (4 * cMax / r) : ℝ) + 1 := by simp [K2]
      linarith
    have h1 : 4 * cMax ≤ (n : ℝ) * r := by
      rwa [div_le_iff₀ hr] at hK2
    have h2 : (n : ℝ) * ε ≤ (n : ℝ) * (r / 4) := by linarith
    exact le_of_mul_le_mul_left h2 hn_pos
  have hε_le_s4 : ε ≤ s / 4 := by
    have hK3 : (16 * cMax / c0) ^ 2 ≤ (n : ℝ) := by
      have : (K3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hc : (16 * cMax / c0) ^ 2 ≤ (Nat.ceil ((16 * cMax / c0) ^ 2) : ℝ) := Nat.le_ceil _
      have : (K3 : ℝ) = (Nat.ceil ((16 * cMax / c0) ^ 2) : ℝ) + 4 := by simp [K3]
      linarith
    have hsqrt : 16 * cMax / c0 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 16 * cMax / c0)]
      exact Real.sqrt_le_sqrt hK3
    have h1 : 8 * cMax * (m : ℝ) ≤ c0 * (n : ℝ) := by
      have h2 : 16 * cMax ≤ Real.sqrt (n : ℝ) * c0 := (div_le_iff₀ hc0).mp hsqrt
      have h3 : 8 * cMax * (m : ℝ) ≤ 8 * cMax * (2 * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hm_le (by positivity)
      have h4 : 16 * cMax * Real.sqrt (n : ℝ) ≤ c0 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      have h5 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt hn_pos.le
      rw [h5] at h4
      linarith
    have h2 : (n : ℝ) * (4 * ε) ≤ (n : ℝ) * s := by
      dsimp only [s]
      rw [← mul_div_assoc, le_div_iff₀ hm_pos]
      have : (n : ℝ) * (4 * ε) * (m : ℝ) = 4 * ((n : ℝ) * ε) * (m : ℝ) := by ring
      rw [this]
      have h3 : 4 * ((n : ℝ) * ε) * (m : ℝ) ≤ 4 * cMax * (m : ℝ) := by
        nlinarith [hm_pos]
      nlinarith [hm_pos, hcMax]
    have h3 : 4 * ε ≤ s := le_of_mul_le_mul_left h2 hn_pos
    linarith
  -- Construct grid center x0
  let x0 : Config n := (WithLp.equiv 2 (Fin n × Fin 2 → ℝ)).symm fun p =>
    if p.2 = 0 then
      -3 / 4 + ((p.1.val / m : ℕ) : ℝ) / (2 * (m : ℝ))
    else
      -(r / 2) + ((p.1.val % m : ℕ) : ℝ) * r / (m : ℝ)
  set δ : ℝ := min (1 / 16) (min (r / 8) (s / 8))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ_16 : δ ≤ 1 / 16 := min_le_left _ _
  have hδ_r8 : δ ≤ r / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_s8 : δ ≤ s / 8 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsub : Metric.ball x0 δ ⊆
      {x : Config n | Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε} := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hdiff : ∀ p : Fin n × Fin 2, |x p - x0 p| ≤ δ := by
      intro p
      have h1 : ‖(x - x0) p‖ ≤ ‖x - x0‖ := PiLp.norm_apply_le (x - x0) p
      rw [Real.norm_eq_abs] at h1
      exact le_trans h1 hx.le
    have hdiv_lt : ∀ i : Fin n, i.val / m < m := by
      intro i
      exact Nat.div_lt_of_lt_mul (lt_trans i.isLt hm_sq)
    have hmod_lt : ∀ i : Fin n, i.val % m < m := fun i =>
      Nat.mod_lt i.val (Nat.succ_pos _)
    have hx0_0 : ∀ i : Fin n, -3 / 4 ≤ x0 (i, 0) ∧ x0 (i, 0) ≤ -1 / 4 := by
      intro i
      have ha_nonneg : (0 : ℝ) ≤ ((i.val / m : ℕ) : ℝ) := Nat.cast_nonneg _
      have ha_le : ((i.val / m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hdiv_lt i).le
      have hfrac_nonneg : 0 ≤ ((i.val / m : ℕ) : ℝ) / (2 * (m : ℝ)) := by positivity
      have hfrac_le : ((i.val / m : ℕ) : ℝ) / (2 * (m : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        linarith
      change -3 / 4 ≤ -3 / 4 + _ ∧ -3 / 4 + _ ≤ -1 / 4
      constructor <;> linarith
    have hx0_1 : ∀ i : Fin n, -(r / 2) ≤ x0 (i, 1) ∧ x0 (i, 1) ≤ r / 2 := by
      intro i
      have hb_nonneg : (0 : ℝ) ≤ ((i.val % m : ℕ) : ℝ) := Nat.cast_nonneg _
      have hb_le : ((i.val % m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hmod_lt i).le
      have hfrac_nonneg : 0 ≤ ((i.val % m : ℕ) : ℝ) * r / (m : ℝ) := by positivity
      have hfrac_le : ((i.val % m : ℕ) : ℝ) * r / (m : ℝ) ≤ r := by
        rw [div_le_iff₀ hm_pos, mul_comm r (m : ℝ)]
        exact mul_le_mul_of_nonneg_right hb_le hr.le
      change -(r / 2) ≤ -(r / 2) + _ ∧ -(r / 2) + _ ≤ r / 2
      constructor <;> linarith
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i d
      fin_cases d
      · have hd := abs_le.mp (hdiff (i, 0))
        have h0 := hx0_0 i
        change |x (i, 0)| ≤ 1 - ε
        rw [abs_le]
        constructor <;> linarith
      · have hd := abs_le.mp (hdiff (i, 1))
        have h1 := hx0_1 i
        change |x (i, 1)| ≤ r - ε
        rw [abs_le]
        constructor <;> linarith
    · intro i j hij
      have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hgrid_ne : i.val / m ≠ j.val / m ∨ i.val % m ≠ j.val % m := by
        by_contra h
        push_neg at h
        apply hval_ne
        have hi := Nat.div_add_mod i.val m
        have hj := Nat.div_add_mod j.val m
        rw [← hi, ← hj, h.1, h.2]
      have hsep_coord : ∃ d : Fin 2, s ≤ |x0 (i, d) - x0 (j, d)| := by
        rcases hgrid_ne with hdiv | hmod
        · refine ⟨0, ?_⟩
          have h1 : (1 : ℝ) ≤ |((i.val / m : ℕ) : ℝ) - ((j.val / m : ℕ) : ℝ)| := by
            have : (1 : ℤ) ≤ |(i.val / m : ℤ) - (j.val / m : ℤ)| :=
              Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hdiv))
            exact_mod_cast this
          have hdiff0 : x0 (i, 0) - x0 (j, 0) =
              (((i.val / m : ℕ) : ℝ) - ((j.val / m : ℕ) : ℝ)) / (2 * (m : ℝ)) := by
            change (-3 / 4 + ((i.val / m : ℕ) : ℝ) / (2 * (m : ℝ))) -
              (-3 / 4 + ((j.val / m : ℕ) : ℝ) / (2 * (m : ℝ))) = _
            ring
          rw [hdiff0, abs_div, abs_of_pos (by positivity : 0 < 2 * (m : ℝ))]
          have hs_le : s ≤ 1 / (2 * (m : ℝ)) := by
            dsimp only [s]
            have : c0 ≤ 1 / 2 := min_le_left _ _
            rw [div_le_div_iff₀ hm_pos (by positivity)]
            nlinarith
          have h2 : 1 / (2 * (m : ℝ)) ≤
              |((i.val / m : ℕ) : ℝ) - ((j.val / m : ℕ) : ℝ)| / (2 * (m : ℝ)) :=
            div_le_div_of_nonneg_right h1 (by positivity)
          exact le_trans hs_le h2
        · refine ⟨1, ?_⟩
          have h1 : (1 : ℝ) ≤ |((i.val % m : ℕ) : ℝ) - ((j.val % m : ℕ) : ℝ)| := by
            have : (1 : ℤ) ≤ |(i.val % m : ℤ) - (j.val % m : ℤ)| :=
              Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hmod))
            exact_mod_cast this
          have hdiff1 : x0 (i, 1) - x0 (j, 1) =
              (((i.val % m : ℕ) : ℝ) - ((j.val % m : ℕ) : ℝ)) * r / (m : ℝ) := by
            change (-(r / 2) + ((i.val % m : ℕ) : ℝ) * r / (m : ℝ)) -
              (-(r / 2) + ((j.val % m : ℕ) : ℝ) * r / (m : ℝ)) = _
            ring
          rw [hdiff1, abs_div, abs_mul, abs_of_pos hr, abs_of_pos hm_pos]
          have hs_le : s ≤ r / (m : ℝ) := by
            dsimp only [s]
            exact div_le_div_of_nonneg_right (min_le_right _ _) hm_pos.le
          have h2 : r / (m : ℝ) ≤
              |((i.val % m : ℕ) : ℝ) - ((j.val % m : ℕ) : ℝ)| * r / (m : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hm_pos.le
            nlinarith
          exact le_trans hs_le h2
      rcases hsep_coord with ⟨d, hd_sep⟩
      have htri : |x0 (i, d) - x0 (j, d)| ≤
          |x (i, d) - x (j, d)| + |x (i, d) - x0 (i, d)| + |x (j, d) - x0 (j, d)| := by
        have h1 : x0 (i, d) - x0 (j, d) =
            (x (i, d) - x (j, d)) - (x (i, d) - x0 (i, d)) + (x (j, d) - x0 (j, d)) := by ring
        rw [h1]
        have h2 := abs_add_le ((x (i, d) - x (j, d)) - (x (i, d) - x0 (i, d))) (x (j, d) - x0 (j, d))
        have h3 := abs_sub (x (i, d) - x (j, d)) (x (i, d) - x0 (i, d))
        linarith
      have hxd : ε ≤ |x (i, d) - x (j, d)| := by
        have hi := hdiff (i, d)
        have hj := hdiff (j, d)
        linarith
      have hsq_d : ε ^ 2 ≤ (x (i, d) - x (j, d)) ^ 2 := by
        nlinarith [sq_abs (x (i, d) - x (j, d))]
      calc ε ^ 2 ≤ (x (i, d) - x (j, d)) ^ 2 := hsq_d
        _ ≤ ∑ d' : Fin 2, (x (i, d') - x (j, d')) ^ 2 :=
            Finset.single_le_sum (f := fun d' : Fin 2 => (x (i, d') - x (j, d')) ^ 2)
              (fun d' _ => sq_nonneg _) (Finset.mem_univ d)
    · intro i
      have hd := abs_le.mp (hdiff (i, 0))
      have h0 := hx0_0 i
      linarith
  have hpos : 0 < volume (Metric.ball x0 δ) := Metric.measure_ball_pos volume x0 hδ
  exact ne_of_gt (lt_of_lt_of_le hpos (measure_mono hsub))

private lemma sphere_hausdorff_pos_and_ne_top (d : ℕ) {R : ℝ} (hR : 0 < R) :
    Measure.hausdorffMeasure (d : ℝ) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) R) ≠ 0 ∧
    Measure.hausdorffMeasure (d : ℝ) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) R) ≠ ⊤ := by
  haveI : (Measure.hausdorffMeasure (d : ℝ) : Measure (EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure :=
    inferInstance
  constructor
  · -- Lower bound via 1-Lipschitz projection onto first d coordinates
    let proj : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) :=
      fun x => (WithLp.equiv 2 (Fin d → ℝ)).symm fun i => x i.castSucc
    have hlip : LipschitzWith 1 proj := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin d, ((proj x - proj y) i) ^ 2
          = ∑ i : Fin d, ((x - y) i.castSucc) ^ 2 := rfl
        _ ≤ ∑ j : Fin (d + 1), ((x - y) j) ^ 2 := by
            rw [Fin.sum_univ_castSucc]
            exact le_add_of_nonneg_right (sq_nonneg _)
    have hcov : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆
        proj '' Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) R := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      have hy_sq : ∑ i : Fin d, (y i) ^ 2 ≤ R ^ 2 := by
        have h1 : ‖y‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg y]
        rwa [EuclideanSpace.real_norm_sq_eq] at h1
      let x : EuclideanSpace ℝ (Fin (d + 1)) := (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm
        (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => y i)
          (Real.sqrt (R ^ 2 - ∑ i : Fin d, (y i) ^ 2)))
      refine ⟨x, ?_, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right]
        have hsq : ‖x‖ ^ 2 = R ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
          have h1 : ∀ i : Fin d, (x i.castSucc) ^ 2 = (y i) ^ 2 := by
            intro i
            change (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => y i) _ i.castSucc) ^ 2 = (y i) ^ 2
            rw [Fin.snoc_castSucc]
          have h2 : (x (Fin.last d)) ^ 2 = R ^ 2 - ∑ i : Fin d, (y i) ^ 2 := by
            change (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => y i) _ (Fin.last d)) ^ 2 = _
            rw [Fin.snoc_last, Real.sq_sqrt (by linarith)]
          simp_rw [h1]
          rw [h2]
          ring
        have : ‖x‖ = Real.sqrt (R ^ 2) := by
          rw [← hsq, Real.sqrt_sq (norm_nonneg x)]
        rw [this, Real.sqrt_sq hR.le]
      · ext i
        change Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => y i) _ i.castSucc = y i
        exact Fin.snoc_castSucc _ _ _
    have hball_pos : 0 < Measure.hausdorffMeasure (d : ℝ)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
      Metric.measure_closedBall_pos _ 0 hR
    have himg := hlip.hausdorffMeasure_image_le (Nat.cast_nonneg d)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) R)
    simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at himg
    exact ne_of_gt (lt_of_lt_of_le hball_pos ((measure_mono hcov).trans himg))
  · -- Upper bound via 2(d+1) Lipschitz graph caps
    set M : ℝ := R ^ 2 / ((d : ℝ) + 1)
    have hM_pos : 0 < M := by positivity
    set R' : ℝ := Real.sqrt (R ^ 2 - M)
    set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R'
    have hRM_nonneg : 0 ≤ R ^ 2 - M := by
      dsimp only [M]
      have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      have h2 : R ^ 2 / ((d : ℝ) + 1) ≤ R ^ 2 := div_le_self (sq_nonneg R) h1
      linarith
    let lift (k : Fin (d + 1)) (s : Bool) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) := fun y =>
      (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm
        (k.insertNth (α := fun _ => ℝ)
          ((if s then (1 : ℝ) else -1) * Real.sqrt (R ^ 2 - ‖y‖ ^ 2))
          (fun i : Fin d => y i))
    have hcov : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) R ⊆
        ⋃ (k : Fin (d + 1)) (s : Bool), lift k s '' B := by
      intro x hx
      rw [Metric.mem_sphere, dist_zero_right] at hx
      have hsum : ∑ k : Fin (d + 1), (x k) ^ 2 = R ^ 2 := by
        have h1 : ‖x‖ ^ 2 = R ^ 2 := by rw [hx]
        rwa [EuclideanSpace.real_norm_sq_eq] at h1
      have hex : ∃ k : Fin (d + 1), M ≤ (x k) ^ 2 := by
        by_contra hall
        push_neg at hall
        have hlt : ∑ k : Fin (d + 1), (x k) ^ 2 < ∑ _k : Fin (d + 1), M :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => hall k)
        have hcard : ∑ _k : Fin (d + 1), M = R ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one, M]
          field_simp
        linarith
      rcases hex with ⟨k, hk⟩
      rw [Set.mem_iUnion]
      refine ⟨k, ?_⟩
      rw [Set.mem_iUnion]
      refine ⟨decide (0 ≤ x k), ?_⟩
      let y : EuclideanSpace ℝ (Fin d) :=
        (WithLp.equiv 2 (Fin d → ℝ)).symm fun i => x (k.succAbove i)
      have hy_norm_sq : ‖y‖ ^ 2 = R ^ 2 - (x k) ^ 2 := by
        have hsplit := Fin.sum_univ_succAbove (fun j : Fin (d + 1) => (x j) ^ 2) k
        rw [hsum] at hsplit
        rw [EuclideanSpace.real_norm_sq_eq]
        have h1 : ∑ i : Fin d, (y i) ^ 2 = ∑ i : Fin d, (x (k.succAbove i)) ^ 2 := rfl
        rw [h1]
        linarith
      refine ⟨y, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        dsimp only [R']
        refine Real.le_sqrt_of_sq_le ?_
        linarith
      · ext j
        change k.insertNth (α := fun _ => ℝ)
          ((if decide (0 ≤ x k) then (1 : ℝ) else -1) *
            Real.sqrt (R ^ 2 - ‖y‖ ^ 2)) (fun i => x (k.succAbove i)) j = x j
        refine Fin.succAboveCases k ?_ ?_ j
        · rw [Fin.insertNth_apply_same, hy_norm_sq, sub_sub_cancel, Real.sqrt_sq_eq_abs]
          by_cases hxk : 0 ≤ x k
          · simp [hxk, abs_of_nonneg hxk]
          · simp [hxk, abs_of_neg (lt_of_not_ge hxk)]
        · intro i
          rw [Fin.insertNth_apply_succAbove]
    -- Prove LipschitzOnWith on B
    set C : NNReal := Real.toNNReal (Real.sqrt ((d : ℝ) + 2))
    have hC_sq : ((C : ℝ)) ^ 2 = (d : ℝ) + 2 := by
      dsimp only [C]
      rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    have hlip_cap : ∀ (k : Fin (d + 1)) (s : Bool), LipschitzOnWith C (lift k s) B := by
      intro k s
      refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ => ?_
      rw [dist_eq_norm, dist_eq_norm]
      have hy1_sq : ‖y₁‖ ^ 2 ≤ R ^ 2 - M := by
        rw [Metric.mem_closedBall, dist_zero_right] at hy₁
        have h1 : ‖y₁‖ ^ 2 ≤ R' ^ 2 := by nlinarith [norm_nonneg y₁, Real.sqrt_nonneg (R ^ 2 - M)]
        rwa [Real.sq_sqrt hRM_nonneg] at h1
      have hy2_sq : ‖y₂‖ ^ 2 ≤ R ^ 2 - M := by
        rw [Metric.mem_closedBall, dist_zero_right] at hy₂
        have h1 : ‖y₂‖ ^ 2 ≤ R' ^ 2 := by nlinarith [norm_nonneg y₂, Real.sqrt_nonneg (R ^ 2 - M)]
        rwa [Real.sq_sqrt hRM_nonneg] at h1
      have hy1_le_R : ‖y₁‖ ≤ R := by
        have : ‖y₁‖ ^ 2 ≤ R ^ 2 := by linarith
        nlinarith [norm_nonneg y₁]
      have hy2_le_R : ‖y₂‖ ≤ R := by
        have : ‖y₂‖ ^ 2 ≤ R ^ 2 := by linarith
        nlinarith [norm_nonneg y₂]
      set a₁ : ℝ := Real.sqrt (R ^ 2 - ‖y₁‖ ^ 2)
      set a₂ : ℝ := Real.sqrt (R ^ 2 - ‖y₂‖ ^ 2)
      have ha1 : Real.sqrt M ≤ a₁ := Real.sqrt_le_sqrt (by linarith)
      have ha2 : Real.sqrt M ≤ a₂ := Real.sqrt_le_sqrt (by linarith)
      have ha_sum : 2 * Real.sqrt M ≤ a₁ + a₂ := by linarith
      have ha_pos : 0 < a₁ + a₂ := lt_of_lt_of_le (by positivity) ha_sum
      have ha_diff : |a₁ - a₂| ≤ Real.sqrt ((d : ℝ) + 1) * ‖y₁ - y₂‖ := by
        have hmul : (a₁ - a₂) * (a₁ + a₂) = ‖y₂‖ ^ 2 - ‖y₁‖ ^ 2 := by
          have h1 : a₁ ^ 2 = R ^ 2 - ‖y₁‖ ^ 2 := Real.sq_sqrt (by linarith)
          have h2 : a₂ ^ 2 = R ^ 2 - ‖y₂‖ ^ 2 := Real.sq_sqrt (by linarith)
          nlinarith
        have habs : |a₁ - a₂| * (a₁ + a₂) = |‖y₂‖ - ‖y₁‖| * (‖y₂‖ + ‖y₁‖) := by
          have h1 : |(a₁ - a₂) * (a₁ + a₂)| = |‖y₂‖ ^ 2 - ‖y₁‖ ^ 2| := congrArg abs hmul
          rw [abs_mul, abs_of_pos ha_pos] at h1
          have h2 : ‖y₂‖ ^ 2 - ‖y₁‖ ^ 2 = (‖y₂‖ - ‖y₁‖) * (‖y₂‖ + ‖y₁‖) := by ring
          have hpos_norm : |‖y₂‖ + ‖y₁‖| = ‖y₂‖ + ‖y₁‖ :=
            abs_of_nonneg (by linarith [norm_nonneg y₁, norm_nonneg y₂])
          rw [h2, abs_mul, hpos_norm] at h1
          exact h1
        have hnorm_diff : |‖y₂‖ - ‖y₁‖| ≤ ‖y₁ - y₂‖ := by
          rw [abs_sub_comm]
          exact abs_norm_sub_norm_le y₁ y₂
        have hle1 : |a₁ - a₂| * (2 * Real.sqrt M) ≤ ‖y₁ - y₂‖ * (2 * R) := by
          calc |a₁ - a₂| * (2 * Real.sqrt M)
              ≤ |a₁ - a₂| * (a₁ + a₂) := mul_le_mul_of_nonneg_left ha_sum (abs_nonneg _)
            _ = |‖y₂‖ - ‖y₁‖| * (‖y₂‖ + ‖y₁‖) := habs
            _ ≤ ‖y₁ - y₂‖ * (2 * R) := by
                nlinarith [abs_nonneg (‖y₂‖ - ‖y₁‖), norm_nonneg (y₁ - y₂)]
        have hR_eq : R = Real.sqrt ((d : ℝ) + 1) * Real.sqrt M := by
          dsimp only [M]
          rw [Real.sqrt_div (sq_nonneg R), Real.sqrt_sq hR.le]
          have hpos : Real.sqrt ((d : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp [hpos]
        have h2sqrt : 0 < 2 * Real.sqrt M := by positivity
        rw [hR_eq] at hle1
        have hle2 : |a₁ - a₂| * (2 * Real.sqrt M) ≤
            (Real.sqrt ((d : ℝ) + 1) * ‖y₁ - y₂‖) * (2 * Real.sqrt M) := by
          linarith
        exact le_of_mul_le_mul_right hle2 h2sqrt
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove _ k]
      have hk_term : ((lift k s y₁ - lift k s y₂) k) ^ 2 = (a₁ - a₂) ^ 2 := by
        change (k.insertNth (α := fun _ => ℝ) ((if s then (1 : ℝ) else -1) * a₁) (fun i => y₁ i) k -
          k.insertNth (α := fun _ => ℝ) ((if s then (1 : ℝ) else -1) * a₂) (fun i => y₂ i) k) ^ 2 = _
        rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
        cases s <;> simp <;> ring
      have hrest : ∑ i : Fin d, ((lift k s y₁ - lift k s y₂) (k.succAbove i)) ^ 2 =
          ‖y₁ - y₂‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (k.insertNth (α := fun _ => ℝ) _ (fun i => y₁ i) (k.succAbove i) -
          k.insertNth (α := fun _ => ℝ) _ (fun i => y₂ i) (k.succAbove i)) ^ 2 = _
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        rfl
      rw [hk_term, hrest, mul_pow, hC_sq]
      have ha_sq : (a₁ - a₂) ^ 2 ≤ ((d : ℝ) + 1) * ‖y₁ - y₂‖ ^ 2 := by
        have h1 : |a₁ - a₂| ^ 2 ≤ (Real.sqrt ((d : ℝ) + 1) * ‖y₁ - y₂‖) ^ 2 := by
          nlinarith [abs_nonneg (a₁ - a₂), Real.sqrt_nonneg ((d : ℝ) + 1), norm_nonneg (y₁ - y₂)]
        rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at h1
        exact h1
      linarith
    have hB_lt_top : Measure.hausdorffMeasure (d : ℝ) B < ⊤ := measure_closedBall_lt_top
    have hcap_lt_top : ∀ (k : Fin (d + 1)) (s : Bool),
        Measure.hausdorffMeasure (d : ℝ) (lift k s '' B) < ⊤ := by
      intro k s
      have himg := (hlip_cap k s).hausdorffMeasure_image_le (Nat.cast_nonneg d)
      refine lt_of_le_of_lt himg ?_
      exact ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg d) ENNReal.coe_ne_top) hB_lt_top
    have hunion_lt_top : Measure.hausdorffMeasure (d : ℝ)
        (⋃ (k : Fin (d + 1)) (s : Bool), lift k s '' B) < ⊤ := by
      refine lt_of_le_of_lt (measure_iUnion_fintype_le _ _) ?_
      rw [ENNReal.sum_lt_top]
      intro k _
      refine lt_of_le_of_lt (measure_iUnion_fintype_le _ _) ?_
      rw [ENNReal.sum_lt_top]
      intro s _
      exact hcap_lt_top k s
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hcov) hunion_lt_top)

private lemma velocities_hausdorff_pos_and_ne_top {n : ℕ} (hn : 0 < n) :
    Measure.hausdorffMeasure (2 * (n : ℝ) - 1)
      (Metric.sphere (0 : Config n) (Real.sqrt (2 * 1 * n))) ≠ 0 ∧
    Measure.hausdorffMeasure (2 * (n : ℝ) - 1)
      (Metric.sphere (0 : Config n) (Real.sqrt (2 * 1 * n))) ≠ ⊤ := by
  set d : ℕ := 2 * n - 1
  have hd_cast : (d : ℝ) = 2 * (n : ℝ) - 1 := by
    have h1 : 1 ≤ 2 * n := by omega
    rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hcard : Fintype.card (Fin n × Fin 2) = d + 1 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  let eFin : Fin n × Fin 2 ≃ Fin (d + 1) := Fintype.equivFinOfCardEq hcard
  let e : Config n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    { toFun := fun x => (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm fun j => x (eFin.symm j)
      invFun := fun y => (WithLp.equiv 2 (Fin n × Fin 2 → ℝ)).symm fun p => y (eFin p)
      left_inv := fun x => by ext p; simp
      right_inv := fun y => by ext j; simp
      map_add' := fun x y => by ext j; rfl
      map_smul' := fun c x => by ext j; rfl
      norm_map' := fun x => by
        simp only [EuclideanSpace.norm_eq]
        congr 1
        exact (Fintype.sum_equiv eFin.symm _ _ fun j => rfl) }
  have himg : e '' Metric.sphere (0 : Config n) (Real.sqrt (2 * 1 * n)) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) (Real.sqrt (2 * 1 * n)) := by
    ext y
    simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [e.norm_map, hx]
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [e.symm.norm_map, hy]
  have hpres : Measure.hausdorffMeasure (d : ℝ)
      (Metric.sphere (0 : Config n) (Real.sqrt (2 * 1 * n))) =
      Measure.hausdorffMeasure (d : ℝ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) (Real.sqrt (2 * 1 * n))) := by
    rw [← himg]
    exact (e.toIsometryEquiv.hausdorffMeasure_image (d : ℝ) _).symm
  rw [← hd_cast, hpres]
  have hrad : 0 < Real.sqrt (2 * 1 * (n : ℝ)) := by positivity
  exact sphere_hausdorff_pos_and_ne_top d hrad

end OMA.P_mo_463063_R1_H1

theorem OMA.solution : OMA.R_mo_463063_R1.H1 := by
  intro r cMin cMax hr hcMin hc
  have hcMax : 0 < cMax := lt_of_lt_of_le hcMin hc
  obtain ⟨N, hN⟩ := OMA.P_mo_463063_R1_H1.positions_volume_ne_zero hr hcMax
  refine ⟨N, fun n ε hnN hn0 hc1 hc2 => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hε : 0 < ε := by
    by_contra hle
    push_neg at hle
    have : (n : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn_pos.le hle
    linarith
  set R : Fin 2 → ℝ := fun d => if d = 0 then 1 else r
  have hR : ∀ d, 0 < R d := fun d => by fin_cases d <;> simp [R, hr]
  set P := {x : Config n | Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε}
  set V := Metric.sphere (0 : Config n) (Real.sqrt (2 * 1 * n))
  have hP0 : volume P ≠ 0 := hN n ε hnN hn0 hε hc2
  have hPtop : volume P ≠ ⊤ := OMA.P_mo_463063_R1_H1.positions_volume_ne_top hε hR
  obtain ⟨hV0, hVtop⟩ := OMA.P_mo_463063_R1_H1.velocities_hausdorff_pos_and_ne_top hn0
  have h1 : normalize (volume.restrict P) Set.univ = 1 := by
    refine OMA.P_mo_463063_R1_H1.normalize_univ_eq_one ?_ ?_
    · rw [Measure.restrict_apply_univ]; exact hP0
    · rw [Measure.restrict_apply_univ]; exact hPtop
  have h2 : normalize ((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict V) Set.univ = 1 := by
    refine OMA.P_mo_463063_R1_H1.normalize_univ_eq_one ?_ ?_
    · rw [Measure.restrict_apply_univ]; exact hV0
    · rw [Measure.restrict_apply_univ]; exact hVtop
  haveI : IsProbabilityMeasure (normalize (volume.restrict P)) := ⟨h1⟩
  haveI : IsProbabilityMeasure
      (normalize ((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict V)) := ⟨h2⟩
  unfold initialLaw
  dsimp only
  rw [← Set.univ_prod_univ, Measure.prod_prod, h1, h2, mul_one]
