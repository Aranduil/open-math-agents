import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
# Reduction of the strictly plany sticky step to its broad case below the Wolff exponent

The target is the exponent gain on (0, 1] for strictly plany sticky families (Wang-Zahl, arXiv:2210.09581).
We replace it by three statements on tree-like Katz-Tao convex families of tubes (base, direction):
- `H1`: the narrow step at the scale `δ ^ σ`, by rescaling of the cells of the tree;
- `H2`: the Wolff hairbrush range, all exponents above `1 / 2`;
- `H3`: the core: strictly plany and broad families of constant multiplicity, for exponents in `(0, 1 / 2]`.

Proof. `inn` moves the induction hypothesis from normalized families to tree-like convex families: keep the
tubes with a large shading, one piece of base points and a separated subfamily. `planar` gives a smaller
exponent for tree-like families with a strict plane field: narrow points use `H1`, broad points use `H3`
after a pigeonhole on the multiplicity (`regular`), and `H2` is used above `1 / 2`. `out` goes back:
`kt_of_box` changes the box condition to the convex condition (each symmetric convex set is in a box of
comparable volume, `box_of`), and `fs_cells` with `tree'` finds a tree of cells in a sticky family.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1

open OMA.S_mo_379489 MeasureTheory Metric Module

/-- Narrow step at the scale `δ ^ σ`, by rescaling: if the estimate holds with loss `δ ^ ε`, and the
directions through each point have diameter at most `2 δ ^ σ`, then every loss exponent above
`(1 - σ) ε` is possible. -/
def H1 : Prop :=
  let X := ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))
  let U (δ : ℝ) (t : X) : Set (EuclideanSpace ℝ (Fin 3)) := thickening δ (affineSegment ℝ t.1 (t.1 + t.2))
  let C : ℝ → ℝ → Finset X → Prop := fun ζ δ V =>
    ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → X → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
      (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ U δ t, x - p ∈ K}.ncard : ℝ)
          * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
      ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)
  let Q : ℝ → (ℝ → Finset X → (X → Set (EuclideanSpace ℝ (Fin 3))) → Prop) → Prop := fun ε b =>
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset X) (Y : X → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ U δ v) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      b δ V Y → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)
  ∀ ε : ℝ, 0 < ε → (Q ε fun _ _ _ => True) → ∀ σ : ℝ, 0 < σ → σ < 1 →
  ∀ ε₁ : ℝ, (1 - σ) * ε < ε₁ →
    Q ε₁ fun δ V Y => ∀ x : (EuclideanSpace ℝ (Fin 3)), ∀ v ∈ V, ∀ w ∈ V, x ∈ Y v → x ∈ Y w → ‖v.2 - w.2‖ ≤ 2 * δ ^ σ

/-- Wolff hairbrush range for Katz-Tao convex families: every exponent above `1/2`. -/
def H2 : Prop :=
  let P (ε : ℝ) : Prop :=
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : (EuclideanSpace ℝ (Fin 3))) (T : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), ‖u‖ = 1 →
      (∀ t ∈ T, ‖t.2‖ = 1 ∧ t.2 ∈ closedBall u (1 / 10 : ℝ) ∧ t.1 ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2) →
      (∀ t ∈ T, MeasurableSet (Y t) ∧ Y t ⊆ thickening δ (affineSegment ℝ t.1 (t.1 + t.2))) →
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ T ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ) * δ ^ 2)
          ≤ ENNReal.ofReal (δ ^ (-η)) * volume K) →
      ENNReal.ofReal (δ ^ η * (T.card : ℝ) * δ ^ 2) ≤ ∑ t ∈ T, volume (Y t) →
      ENNReal.ofReal (δ ^ ε * (T.card : ℝ) * δ ^ 2) ≤ volume (⋃ t ∈ T, Y t)
  ∀ ε : ℝ, 1 / 2 < ε → P ε

/-- Strictly plany, broad, sticky case below the Wolff exponent (Wang-Zahl core). `C` is the class of tree-like
Katz-Tao convex families, `Q ε b` the averaged estimate with loss `δ ^ ε` for the families that satisfy `b`.
The tubes through each point are in a plane up to the angle `δ ^ (1 - τ)`, are broad with a small loss, and
have constant multiplicity up to a factor `2`. -/
def H3 : Prop :=
  let X := (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))
  let U (δ : ℝ) (t : X) : Set (EuclideanSpace ℝ (Fin 3)) := thickening δ (affineSegment ℝ t.1 (t.1 + t.2))
  let C : ℝ → ℝ → Finset X → Prop := fun ζ δ V =>
   ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → X → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
   (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
   (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
   ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ U δ t, x - p ∈ K}.ncard : ℝ)
   * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
   (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
   (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
   ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)
  let Q : ℝ → (ℝ → Finset X → (X → Set (EuclideanSpace ℝ (Fin 3))) → Prop) → Prop := fun ε b =>
   ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
   ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset X) (Y : X → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
   (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ U δ v) →
   ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
   b δ V Y → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (∀ ε' : ℝ, ε < ε' → Q ε' fun _ _ _ => True) →
  ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < ε ∧ ∀ θ : ℝ, 0 < θ → ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
   Q ε₁ fun δ V Y => ((∃ n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ ∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ (1 - τ)) ∧ (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
   ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤
   δ ^ (-(σ * θ)) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) ∧ (∃ μ : ℝ, 0 < μ ∧ ∀ v ∈ V, ∀ x ∈ Y v, μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧
   ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ))

theorem mem_seg {a v z : (EuclideanSpace ℝ (Fin 3))} :
    z ∈ affineSegment ℝ a (a + v) ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = a + t • v := by
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨t, h0, h1, by simp [AffineMap.lineMap_apply, add_comm]⟩
  · rintro ⟨t, h0, h1, rfl⟩
    exact ⟨t, ⟨h0, h1⟩, by simp [AffineMap.lineMap_apply, add_comm]⟩

theorem mem_tube {a v x : (EuclideanSpace ℝ (Fin 3))} {δ : ℝ} :
    x ∈ Metric.thickening δ (affineSegment ℝ a (a + v)) ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ‖x - (a + t • v)‖ < δ := by
  rw [Metric.mem_thickening_iff]
  constructor
  · rintro ⟨z, hz, hd⟩
    obtain ⟨t, h0, h1, rfl⟩ := mem_seg.mp hz
    exact ⟨t, h0, h1, by rwa [← dist_eq_norm]⟩
  · rintro ⟨t, h0, h1, h⟩
    exact ⟨_, mem_seg.mpr ⟨t, h0, h1, rfl⟩, by rwa [dist_eq_norm]⟩

theorem log_absorb (κ : ℝ) (hκ : 0 < κ) : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ < d →
    δ ^ κ * (4 * (Real.logb 2 (1 / δ) + 1)) ≤ 1 := by
  have h1 := tendsto_log_mul_rpow_nhdsGT_zero hκ
  have h2 : Filter.Tendsto (fun x : ℝ => x ^ κ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have := (Real.continuousAt_rpow_const 0 κ (Or.inr hκ.le)).tendsto
    rw [Real.zero_rpow hκ.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 : Filter.Tendsto (fun x : ℝ => -(4 / Real.log 2) * (Real.log x * x ^ κ) + 4 * x ^ κ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (h1.const_mul (-(4 / Real.log 2))).add (h2.const_mul 4)
  have h4 := h3.eventually (gt_mem_nhds (zero_lt_one (α := ℝ)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h4
  obtain ⟨r, hr, H⟩ := h4
  refine ⟨min r 1, lt_min hr one_pos, min_le_right _ _, fun δ hδ hlt => ?_⟩
  have := H (y := δ) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact hlt.trans_le (min_le_left _ _)) hδ
  refine le_trans (le_of_eq ?_) this.le
  rw [Real.logb, one_div, Real.log_inv]
  ring

theorem vol_ball_le (x : (EuclideanSpace ℝ (Fin 3))) {r : ℝ} (hr : 0 ≤ r) : volume (ball x r) ≤ ENNReal.ofReal (5 * r ^ 3) := by
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : 0 ≤ r ^ 3 := by positivity
  nlinarith [Real.pi_lt_d2, mul_le_mul_of_nonneg_left Real.pi_lt_d2.le h3]

/-- Volume of a piece of a tube with parameters in an interval of length `L`. -/
theorem piece (a v : (EuclideanSpace ℝ (Fin 3))) (hv : ‖v‖ = 1) {δ L t0 : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (hS : ∀ x ∈ S, ∃ t : ℝ, t0 ≤ t ∧ t ≤ t0 + L ∧ ‖x - (a + t • v)‖ < δ) :
    volume S ≤ ENNReal.ofReal (40 * δ ^ 2 * (L + δ)) := by
  have hcov : S ⊆ ⋃ k ∈ Finset.range (⌊L / δ⌋₊ + 1), ball (a + (t0 + k * δ) • v) (2 * δ) := by
    intro x hx
    obtain ⟨t, h0, h1, h⟩ := hS x hx
    have hq : 0 ≤ (t - t0) / δ := div_nonneg (by linarith) hδ.le
    refine Set.mem_iUnion₂.mpr ⟨⌊(t - t0) / δ⌋₊, ?_, ?_⟩
    · rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hδ.le)
    · have f1 := Nat.floor_le hq
      have f2 := Nat.lt_floor_add_one ((t - t0) / δ)
      set k : ℝ := (⌊(t - t0) / δ⌋₊ : ℝ)
      rw [le_div_iff₀ hδ] at f1
      rw [div_lt_iff₀ hδ] at f2
      rw [mem_ball, dist_eq_norm]
      have e : x - (a + (t0 + k * δ) • v) = (x - (a + t • v)) + (t - t0 - k * δ) • v := by
        module
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
  calc volume S ≤ volume (⋃ k ∈ Finset.range (⌊L / δ⌋₊ + 1), ball (a + (t0 + k * δ) • v) (2 * δ)) :=
        measure_mono hcov
    _ ≤ ∑ k ∈ Finset.range (⌊L / δ⌋₊ + 1), volume (ball (a + (t0 + k * δ) • v) (2 * δ)) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range (⌊L / δ⌋₊ + 1), ENNReal.ofReal (5 * (2 * δ) ^ 3) :=
        Finset.sum_le_sum fun k _ => vol_ball_le _ (by positivity)
    _ = ENNReal.ofReal ((⌊L / δ⌋₊ + 1 : ℕ) * (5 * (2 * δ) ^ 3)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have f1 := Nat.floor_le (div_nonneg hL hδ.le)
        rw [le_div_iff₀ hδ] at f1
        push_cast
        have hd2 : 0 ≤ 40 * δ ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left f1 hd2]

theorem tube_vol (a v : (EuclideanSpace ℝ (Fin 3))) (hv : ‖v‖ = 1) {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) :
    volume (thickening δ (affineSegment ℝ a (a + v))) ≤ ENNReal.ofReal (80 * δ ^ 2) := by
  refine (piece a v hv (L := 1) (t0 := 0) hδ zero_le_one _ ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · intro x hx
    obtain ⟨t, h0, h1, h⟩ := mem_tube.mp hx
    exact ⟨t, h0, by linarith, h⟩
  · have hd2 : 0 ≤ 40 * δ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hd2]

/-- Small powers. -/
theorem small_pow {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ < d → δ ^ c * K ≤ 1 := by
  refine ⟨(1 / K) ^ (1 / c), by positivity, fun δ hδ hlt => ?_⟩
  have h1 : δ ^ c ≤ ((1 / K) ^ (1 / c)) ^ c := Real.rpow_le_rpow hδ.le hlt.le hc.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hc.ne', Real.rpow_one] at h1
  rwa [le_div_iff₀ hK] at h1

theorem near_of_floor {x y : (EuclideanSpace ℝ (Fin 3))} {r : ℝ} (hr : 0 < r)
    (h : ∀ i, ⌊x i / (r / 2)⌋ = ⌊y i / (r / 2)⌋) : ‖y - x‖ ≤ r := by
  have hi : ∀ i, (y i - x i) ^ 2 ≤ (r / 2) ^ 2 := by
    intro i
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (h i)
    rw [← sub_div, abs_div, abs_of_pos (half_pos hr), div_lt_one (half_pos hr), abs_sub_comm] at h1
    exact sq_le_sq' (by linarith [(abs_lt.mp h1).1]) (abs_lt.mp h1).2.le
  refine le_of_sq_le_sq ?_ hr.le
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply]
  nlinarith [hi 0, hi 1, hi 2]

theorem floor_near {x y : (EuclideanSpace ℝ (Fin 3))} {r : ℝ} (hr : 0 < r) (h : ‖y - x‖ ≤ r) (i : Fin 3) :
    ⌊x i / (r / 2)⌋ ∈ Finset.Icc (⌊y i / (r / 2)⌋ - 2) (⌊y i / (r / 2)⌋ + 2) := by
  have h1 : |y i - x i| ≤ r := by
    have := PiLp.norm_apply_le (y - x) i
    rw [PiLp.sub_apply, Real.norm_eq_abs] at this
    exact this.trans h
  have h2 : |y i / (r / 2) - x i / (r / 2)| ≤ 2 := by
    rw [← sub_div, abs_div, abs_of_pos (half_pos hr), div_le_iff₀ (half_pos hr)]
    linarith
  rw [abs_le] at h2
  rw [Finset.mem_Icc]
  constructor
  · rw [Int.le_floor]
    push_cast
    linarith [Int.floor_le (y i / (r / 2))]
  · rw [← Int.lt_add_one_iff, Int.floor_lt]
    push_cast
    linarith [Int.lt_floor_add_one (y i / (r / 2))]

open Classical in
/-- Removal of thin cells: the loss is at most (number of cells) times (threshold), per scale. -/
theorem peel_cells {α β : Type*} [DecidableEq β] (S : Finset ℕ) (N : ℕ → α → α → Prop) (c : ℕ → α → β)
    (hc : ∀ i ∈ S, ∀ x y, c i x = c i y → N i x y) (t : ℕ → ℝ) (ht : ∀ i, 0 ≤ t i) (W : Finset α) :
    ∃ C ⊆ W, (∀ i ∈ S, ∀ v ∈ C, t i ≤ ((C.filter (N i v)).card : ℝ)) ∧
      (W.card : ℝ) ≤ C.card + ∑ i ∈ S, ((W.image (c i)).card : ℝ) * t i := by
  induction W using Finset.strongInduction with
  | H W ih =>
    by_cases hst : ∀ i ∈ S, ∀ v ∈ W, t i ≤ ((W.filter (N i v)).card : ℝ)
    · refine ⟨W, subset_rfl, hst, ?_⟩
      have : 0 ≤ ∑ i ∈ S, ((W.image (c i)).card : ℝ) * t i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (ht i)
      linarith
    · push Not at hst
      obtain ⟨i, hi, v, hv, hlt⟩ := hst
      have hsub : W.filter (fun w => ¬ c i v = c i w) ⊂ W := by
        refine Finset.filter_ssubset.mpr ⟨v, hv, ?_⟩
        simp
      obtain ⟨C, hCW, hCs, hCc⟩ := ih _ hsub
      refine ⟨C, hCW.trans hsub.subset, hCs, ?_⟩
      have h1 : ((W.filter fun w => c i v = c i w).card : ℝ) ≤ t i := by
        refine le_trans ?_ hlt.le
        exact_mod_cast Finset.card_le_card
          (Finset.monotone_filter_right _ fun w _ hw => hc i hi v w hw)
      have h2 : ((W.filter fun w => c i v = c i w).card : ℝ) +
          ((W.filter fun w => ¬ c i v = c i w).card : ℝ) = W.card := by
        exact_mod_cast Finset.card_filter_add_card_filter_not (s := W) (fun w => c i v = c i w)
      have h3 : ∑ k ∈ S, (((W.filter fun w => ¬ c i v = c i w).image (c k)).card : ℝ) * t k + t i ≤
          ∑ k ∈ S, ((W.image (c k)).card : ℝ) * t k := by
        rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
        have h4 : (((W.filter fun w => ¬ c i v = c i w).image (c i)).card : ℝ) + 1 ≤
            ((W.image (c i)).card : ℝ) := by
          have : ((W.filter fun w => ¬ c i v = c i w).image (c i)).card < (W.image (c i)).card := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.image_subset_image (Finset.filter_subset _ _), fun h => ?_⟩)
            have hm : c i v ∈ W.image (c i) := Finset.mem_image_of_mem _ hv
            rw [← h] at hm
            obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp hm
            exact (Finset.mem_filter.mp hw).2 hwe.symm
          exact_mod_cast this
        have h5 : ∑ k ∈ S.erase i, (((W.filter fun w => ¬ c i v = c i w).image (c k)).card : ℝ) * t k
            ≤ ∑ k ∈ S.erase i, ((W.image (c k)).card : ℝ) * t k := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (ht k)
          exact_mod_cast Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
        nlinarith [mul_le_mul_of_nonneg_right h4 (ht i)]
      linarith

theorem floor_half {x y : ℝ} {r : ℝ} (hr : 0 < r)
    (h : ⌊x / (r * (1 / 2) / 2)⌋ = ⌊y / (r * (1 / 2) / 2)⌋) : ⌊x / (r / 2)⌋ = ⌊y / (r / 2)⌋ := by
  have key : ∀ z : ℝ, ⌊z / (r / 2)⌋ = ⌊z / (r * (1 / 2) / 2)⌋ / 2 := by
    intro z
    have e : z / (r * (1 / 2) / 2) = 2 * (z / (r / 2)) := by field_simp
    rw [e]
    set t := z / (r / 2)
    have h1 := Int.floor_le (2 * t)
    have h2 := Int.lt_floor_add_one (2 * t)
    have h3 : 2 * (⌊2 * t⌋ / 2) ≤ ⌊2 * t⌋ := by omega
    have h4 : ⌊2 * t⌋ + 1 ≤ 2 * (⌊2 * t⌋ / 2) + 2 := by omega
    have h3' : (2 : ℝ) * ((⌊2 * t⌋ / 2 : ℤ) : ℝ) ≤ (⌊2 * t⌋ : ℝ) := by exact_mod_cast h3
    have h4' : (⌊2 * t⌋ : ℝ) + 1 ≤ 2 * ((⌊2 * t⌋ / 2 : ℤ) : ℝ) + 2 := by exact_mod_cast h4
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  rw [key, key, h]

/-- The set of directions whose shading contains `x`. -/
theorem pat_ex : ∃ f : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → (((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) → (EuclideanSpace ℝ (Fin 3)) → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))),
    ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (x : (EuclideanSpace ℝ (Fin 3))) (v : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))), v ∈ f V Y x ↔ v ∈ V ∧ x ∈ Y v := by
  classical
  exact ⟨fun V Y x => V.filter fun v => x ∈ Y v, fun V Y x v => Finset.mem_filter⟩

theorem mem_pat {V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))} {Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))} {x : (EuclideanSpace ℝ (Fin 3))} {v : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))} :
    v ∈ Classical.choose pat_ex V Y x ↔ v ∈ V ∧ x ∈ Y v := Classical.choose_spec pat_ex V Y x v

theorem meas_pat (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (Q : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop) : MeasurableSet {x | Q (Classical.choose pat_ex V Y x)} := by
  classical
  induction V using Finset.induction_on generalizing Q with
  | empty =>
    have : ∀ x, Classical.choose pat_ex ∅ Y x = ∅ := by
      intro x
      ext z
      simp [mem_pat]
    simp only [this]
    exact MeasurableSet.const _
  | insert v V hv ih =>
    have h1 := ih (fun w hw => hm w (Finset.mem_insert_of_mem hw))
    have hYv := hm v (Finset.mem_insert_self v V)
    have e : {x | Q (Classical.choose pat_ex (insert v V) Y x)} =
        (Y v ∩ {x | Q (insert v (Classical.choose pat_ex V Y x))}) ∪ ((Y v)ᶜ ∩ {x | Q (Classical.choose pat_ex V Y x)}) := by
      ext x
      by_cases hx : x ∈ Y v
      · have h : Classical.choose pat_ex (insert v V) Y x = insert v (Classical.choose pat_ex V Y x) := by
          ext z
          simp only [mem_pat, Finset.mem_insert]
          constructor
          · rintro ⟨h | h, h'⟩
            · exact Or.inl h
            · exact Or.inr ⟨h, h'⟩
          · rintro (rfl | ⟨h, h'⟩)
            · exact ⟨Or.inl rfl, hx⟩
            · exact ⟨Or.inr h, h'⟩
        simp [h, hx]
      · have h : Classical.choose pat_ex (insert v V) Y x = Classical.choose pat_ex V Y x := by
          ext z
          simp only [mem_pat, Finset.mem_insert]
          constructor
          · rintro ⟨h | h, h'⟩
            · exact absurd (h ▸ h') hx
            · exact ⟨h, h'⟩
          · rintro ⟨h, h'⟩
            exact ⟨Or.inr h, h'⟩
        simp [h, hx]
    rw [e]
    exact (hYv.inter (h1 fun P => Q (insert v P))).union (hYv.compl.inter (h1 Q))

theorem fam_vol (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (S : Finset (Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))) (hS : ∀ P ∈ S, P.Nonempty) :
    volume.real {x | Classical.choose pat_ex V Y x ∈ S} = ∑ P ∈ S, volume.real {x | Classical.choose pat_ex V Y x = P} := by
  have e : {x | Classical.choose pat_ex V Y x ∈ S} = ⋃ P ∈ S, {x | Classical.choose pat_ex V Y x = P} := by
    ext x
    simp
  have h1 : Set.PairwiseDisjoint (↑S) fun P => {x | Classical.choose pat_ex V Y x = P} := by
    intro P _ P' _ hne
    refine Set.disjoint_left.mpr fun x hx hx' => hne ?_
    exact (show Classical.choose pat_ex V Y x = P from hx).symm.trans hx'
  have h2 : ∀ P ∈ S, MeasurableSet {x | Classical.choose pat_ex V Y x = P} := by
    intro P _
    exact meas_pat Y V hm fun Q => Q = P
  have h3 : ∀ P ∈ S, volume {x | Classical.choose pat_ex V Y x = P} ≠ ⊤ := by
    intro P hP
    obtain ⟨v, hv⟩ := hS P hP
    by_cases hvV : v ∈ V
    · refine measure_ne_top_of_subset ?_ (hf v hvV)
      intro x hx
      have hx' : Classical.choose pat_ex V Y x = P := hx
      rw [← hx'] at hv
      exact (mem_pat.mp hv).2
    · have : {x | Classical.choose pat_ex V Y x = P} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => hvV ?_
        have hx' : Classical.choose pat_ex V Y x = P := hx
        rw [← hx'] at hv
        exact (mem_pat.mp hv).1
      rw [this, measure_empty]
      exact ENNReal.zero_ne_top
  rw [e, measureReal_biUnion_finset h1 h2 h3]

open Classical in
theorem y_eq (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (S : Finset (Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))) (hS : ∀ P ∈ S, P.Nonempty)
    (w : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (hw : w ∈ V) :
    volume.real (Y w ∩ {x | Classical.choose pat_ex V Y x ∈ S}) =
      ∑ P ∈ S, if w ∈ P then volume.real {x | Classical.choose pat_ex V Y x = P} else 0 := by
  rw [← Finset.sum_filter, ← fam_vol Y V hm hf _ fun P hP => hS P (Finset.mem_filter.mp hP).1]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_filter, mem_pat]
  tauto

theorem pat_fin {V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))} {Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))} (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤)
    {P : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))} (hP : P.Nonempty) : volume {x | Classical.choose pat_ex V Y x = P} ≠ ⊤ := by
  obtain ⟨v, hv⟩ := hP
  by_cases hvV : v ∈ V
  · refine measure_ne_top_of_subset ?_ (hf v hvV)
    intro x hx
    have hx' : Classical.choose pat_ex V Y x = P := hx
    rw [← hx'] at hv
    exact (mem_pat.mp hv).2
  · have : {x | Classical.choose pat_ex V Y x = P} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => hvV ?_
      have hx' : Classical.choose pat_ex V Y x = P := hx
      rw [← hx'] at hv
      exact (mem_pat.mp hv).1
    rw [this, measure_empty]
    exact ENNReal.zero_ne_top

open Classical in
/-- Mass of the shadings cut by a pattern-dependent condition. -/
theorem cut_mass (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (S : Finset (Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))) (hS : ∀ P ∈ S, P.Nonempty)
    (hSV : ∀ P ∈ S, P ⊆ V) (G : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop) :
    ∑ v ∈ V, volume.real (Y v ∩ {x | Classical.choose pat_ex V Y x ∈ S.filter fun P => G v P}) =
      ∑ P ∈ S, volume.real {x | Classical.choose pat_ex V Y x = P} * ((P.filter fun v => G v P).card : ℝ) := by
  rw [Finset.sum_congr rfl fun v hv => y_eq Y V hm hf (S.filter fun P => G v P)
    (fun P hP => hS P (Finset.mem_filter.mp hP).1) v hv]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P hP => ?_
  have e : ∀ v ∈ V, (if G v P then (if v ∈ P then volume.real {x | Classical.choose pat_ex V Y x = P} else 0) else 0) =
      if v ∈ P.filter (fun v => G v P) then volume.real {x | Classical.choose pat_ex V Y x = P} else 0 := by
    intro v _
    by_cases h1 : G v P <;> by_cases h2 : v ∈ P <;> simp [h1, h2]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm,
    Finset.inter_eq_right.mpr ((Finset.filter_subset _ _).trans (hSV P hP))]

theorem bnd_mono {δ ε ε' n : ℝ} {m : ENNReal} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : ε ≤ ε') (hn : 0 ≤ n)
    (H : ENNReal.ofReal (δ ^ ε * n * δ ^ 2) ≤ m) : ENNReal.ofReal (δ ^ ε' * n * δ ^ 2) ≤ m := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) H
  have := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 h
  gcongr

theorem mass_real {V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))} {Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))} (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (x : ℝ) :
    ENNReal.ofReal x ≤ ∑ v ∈ V, volume (Y v) ↔ x ≤ ∑ v ∈ V, volume.real (Y v) := by
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.sum_ne_top.mpr hf), ENNReal.toReal_sum hf]
  rfl

open Classical in
/-- Cutting the shadings by a condition on the direction and on the pattern of the point. -/
theorem cut (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (G : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop) :
    ∃ Z : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3)), (∀ v, Z v ⊆ Y v) ∧ (∀ v ∈ V, MeasurableSet (Z v)) ∧
      (∀ v ∈ V, ∀ x, x ∈ Z v ↔ x ∈ Y v ∧ G v (Classical.choose pat_ex V Y x)) ∧
      ∑ v ∈ V, volume.real (Z v) = ∑ P ∈ V.powerset.filter (fun P => P.Nonempty),
        volume.real {x | Classical.choose pat_ex V Y x = P} * ((P.filter fun v => G v P).card : ℝ) := by
  obtain ⟨S0, hd⟩ : ∃ S0 : Finset (Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))), S0 = V.powerset.filter (fun P => P.Nonempty) :=
    ⟨_, rfl⟩
  rw [← hd]
  have hS0 : ∀ P ∈ S0, P.Nonempty := fun P hP => by
    rw [hd] at hP; exact (Finset.mem_filter.mp hP).2
  have hS0V : ∀ P ∈ S0, P ⊆ V := fun P hP => by
    rw [hd] at hP; exact Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
  have hin : ∀ P : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))), P ⊆ V → P.Nonempty → P ∈ S0 := fun P h1 h2 => by
    rw [hd]; exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1, h2⟩
  clear hd
  have hc := cut_mass V Y hm hf S0 hS0 hS0V G
  refine ⟨fun v => Y v ∩ {x | Classical.choose pat_ex V Y x ∈ S0.filter fun P => G v P}, fun v => Set.inter_subset_left,
    fun v hv => (hm v hv).inter (meas_pat Y V hm fun Q => Q ∈ S0.filter fun P => G v P), ?_, hc⟩
  intro v hv x
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (Finset.mem_filter.mp h2).2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Finset.mem_filter.mpr ⟨hin _ (fun w hw => (mem_pat.mp hw).1)
      ⟨v, mem_pat.mpr ⟨hv, h1⟩⟩, h2⟩⟩

open Classical in
theorem mass_pat (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) :
    ∑ v ∈ V, volume.real (Y v) = ∑ P ∈ V.powerset.filter (fun P => P.Nonempty),
        volume.real {x | Classical.choose pat_ex V Y x = P} * (P.card : ℝ) := by
  obtain ⟨Z, h1, h2, h3, h4⟩ := cut V Y hm hf fun _ _ => True
  simp only [Finset.filter_true] at h4
  rw [← h4]
  refine Finset.sum_congr rfl fun v hv => ?_
  congr 1
  ext x
  rw [h3 v hv x]
  simp

theorem fin_facts {V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))} {Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hV : ∀ v ∈ V, ‖v.2‖ = 1)
    (hY : ∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) :
    (∀ v ∈ V, volume (Y v) ≠ ⊤) ∧ volume (⋃ v ∈ V, Y v) ≠ ⊤ := by
  have hf : ∀ v ∈ V, volume (Y v) ≠ ⊤ := fun v hv =>
    (((measure_mono (hY v hv).2).trans (tube_vol v.1 v.2 (hV v hv) hδ hδ1)).trans_lt
      ENNReal.ofReal_lt_top).ne
  exact ⟨hf, ((measure_biUnion_finset_le V Y).trans_lt (ENNReal.sum_lt_top.mpr fun v hv =>
      (hf v hv).lt_top)).ne⟩

theorem lower_mass {V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))} {Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))} {e d : ℝ} (he : 0 ≤ e) (hd : 0 < d)
    (hM : e * (V.card : ℝ) * d ≤ ∑ v ∈ V, volume.real (Y v))
    (hY : ∀ v ∈ V, volume.real (Y v) ≤ 80 * d) :
    e * (V.card : ℝ) ≤ 160 * (((V.filter fun v => e / 2 * d ≤ volume.real (Y v)).card : ℕ) : ℝ) := by
  have k1 : ∀ v ∈ V, volume.real (Y v) ≤
      (if e / 2 * d ≤ volume.real (Y v) then 80 * d else 0) + e / 2 * d := by
    intro v hv
    have h0 : 0 ≤ e / 2 * d := by positivity
    split_ifs with h
    · linarith [hY v hv]
    · linarith [not_le.mp h]
  have k2 := hM.trans (Finset.sum_le_sum k1)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at k2
  refine le_of_mul_le_mul_right ?_ hd
  linarith

/-- The number of dyadic multiplicity levels is absorbed in a small power. -/
theorem levels {δ x N : ℝ} {k : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hN : δ ^ 3 * N ≤ 10 ^ 4)
    (hk : (2 : ℝ) ^ k ≤ N) (hx : 0 ≤ x) (h : x * (4 * (Real.logb 2 (1 / δ) + 1)) ≤ 1) :
    x * ((k : ℝ) + 1) ≤ 4 := by
  have h1 : (k : ℝ) ≤ 14 + 3 * Real.logb 2 (1 / δ) := by
    have e : (14 : ℝ) + 3 * Real.logb 2 (1 / δ) = Real.logb 2 (16384 * (1 / δ) ^ 3) := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
        show (16384 : ℝ) = 2 ^ (14 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      push_cast
      ring
    rw [e, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast, div_pow,
      one_pow, mul_one_div, le_div_iff₀ (by positivity)]
    have : 2 ^ k * δ ^ 3 ≤ N * δ ^ 3 := by gcongr
    linarith
  have h2 : 0 ≤ Real.logb 2 (1 / δ) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hδ]; linarith)
  calc x * ((k : ℝ) + 1) ≤ x * (4 * (4 * (Real.logb 2 (1 / δ) + 1))) := by
        gcongr
        linarith
    _ = 4 * (x * (4 * (Real.logb 2 (1 / δ) + 1))) := by ring
    _ ≤ 4 := by linarith

open Classical in
/-- Pigeonhole on the multiplicity: it is enough to treat shadings of constant multiplicity. -/
theorem regular (C : ℝ → ℝ → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop)
    (hC2 : ∀ ζ ζ' δ V, 0 < δ → δ ≤ 1 → ζ ≤ ζ' → C ζ δ V → C ζ' δ V)
    (hC3 : ∀ ζ δ V, 0 < δ → δ ≤ 1 → C ζ δ V → δ ^ 2 * (V.card : ℝ) ≤ 10 ^ 4 * δ ^ (-ζ))
    (hC4 : ∀ ζ δ V, C ζ δ V → ∃ u : (EuclideanSpace ℝ (Fin 3)), ‖u‖ = 1 ∧ ∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3)
    (ε κ θ α : ℝ) (h : (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ((∃ n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)), Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ κ)) ∧ (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤
          δ ^ (-α) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) ∧ (∃ μ : ℝ, 0 < μ ∧ ∀ v ∈ V, ∀ x ∈ Y v, μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧
        ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ)) → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v))) :
    (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      Measurable n → (∀ x, ‖n x‖ = 1) → (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ κ) → (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤
          δ ^ (-α) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) := by
  obtain ⟨ζ, hζ, η₂, hη₂, d₂, hd₂, G⟩ := h
  obtain ⟨d₃, hd₃, hd₃1, G3⟩ := log_absorb (η₂ / 4) (by linarith)
  obtain ⟨d₄, hd₄, G4⟩ := small_pow (c := η₂ / 4) (K := 4) (by linarith) (by norm_num)
  refine ⟨min ζ 1, lt_min hζ one_pos, η₂ / 2, by linarith, min d₂ (min d₃ d₄), lt_min hd₂ (lt_min hd₃ hd₄), ?_⟩
  intro δ hδ hlt V Y n hCV hY hM hn hn1 hpl hbr
  simp only [lt_min_iff] at hlt
  obtain ⟨hl2, hl3, hl4⟩ := hlt
  have hδ1 : δ ≤ 1 := (hl3.trans_le hd₃1).le
  obtain ⟨u, hu, hV⟩ := hC4 _ _ _ hCV
  rcases V.eq_empty_or_nonempty with rfl | hVne
  · simp
  obtain ⟨hf, hUf⟩ := fin_facts hδ hδ1 (fun v hv => (hV v hv).1) hY
  have hm : ∀ v ∈ V, MeasurableSet (Y v) := fun v hv => (hY v hv).1
  rw [mass_real hf] at hM
  have hcuts := fun k : ℕ => cut V Y hm hf fun _ P => Nat.log 2 P.card = k
  choose Z hZY hZm hZi hZs using hcuts
  have hZf : ∀ k, ∀ v ∈ V, volume (Z k v) ≠ ⊤ := fun k v hv =>
    measure_ne_top_of_subset (hZY k v) (hf v hv)
  have htot : ∑ k ∈ Finset.range (Nat.log 2 V.card + 1), ∑ v ∈ V, volume.real (Z k v) =
      ∑ v ∈ V, volume.real (Y v) := by
    rw [mass_pat V Y hm hf, Finset.sum_congr rfl fun k _ => hZs k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hPV := Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
    rw [Finset.sum_eq_single_of_mem (Nat.log 2 P.card) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right (Finset.card_le_card hPV))))]
    · simp
    · intro k _ hk
      simp [hk.symm]
  have hN3 : δ ^ 3 * (V.card : ℝ) ≤ 10 ^ 4 := by
    have k1 := hC3 _ _ _ hδ hδ1 (hC2 _ 1 _ _ hδ hδ1 (min_le_right _ _) hCV)
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hδ] at k1
    exact le_trans (le_of_eq (by ring)) k1
  have hlev : δ ^ (η₂ / 4) * ((Nat.log 2 V.card : ℕ) + 1 : ℝ) ≤ 4 := by
    refine levels hδ hδ1 hN3 ?_ (Real.rpow_nonneg hδ.le _) (G3 δ hδ hl3)
    exact_mod_cast Nat.pow_log_le_self 2 hVne.card_pos.ne'
  obtain ⟨k, _, hk⟩ : ∃ k ∈ Finset.range (Nat.log 2 V.card + 1),
      δ ^ η₂ * (V.card : ℝ) * δ ^ 2 ≤ ∑ v ∈ V, volume.real (Z k v) := by
    refine Finset.exists_le_of_sum_le ⟨0, by simp⟩ ?_
    rw [htot, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine le_trans ?_ hM
    have e : δ ^ η₂ = δ ^ (η₂ / 2) * (δ ^ (η₂ / 4) * δ ^ (η₂ / 4)) := by
      rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]; congr 1; ring
    have p1 : 0 < δ ^ (η₂ / 2) := Real.rpow_pos_of_pos hδ _
    have p2 : 0 < δ ^ (η₂ / 4) := Real.rpow_pos_of_pos hδ _
    have q := G4 δ hδ hl4
    push_cast
    rw [e]
    calc _ = δ ^ (η₂ / 2) * (V.card : ℝ) * δ ^ 2 *
          (δ ^ (η₂ / 4) * (δ ^ (η₂ / 4) * ((Nat.log 2 V.card : ℕ) + 1 : ℝ))) := by ring
      _ ≤ δ ^ (η₂ / 2) * (V.card : ℝ) * δ ^ 2 * (δ ^ (η₂ / 4) * 4) := by gcongr
      _ ≤ δ ^ (η₂ / 2) * (V.card : ℝ) * δ ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  have hZeq : ∀ v ∈ V, ∀ x ∈ Z k v, (∀ w ∈ V, (x ∈ Z k w ↔ x ∈ Y w)) ∧
      Nat.log 2 (Classical.choose pat_ex V Y x).card = k := by
    intro v hv x hx
    have h0 := ((hZi k v hv x).mp hx).2
    exact ⟨fun w hw => ⟨fun h => hZY k w h, fun h => (hZi k w hw x).mpr ⟨h, h0⟩⟩, h0⟩
  have hset : ∀ v ∈ V, ∀ x ∈ Z k v, {w | w ∈ V ∧ x ∈ Z k w} = {w | w ∈ V ∧ x ∈ Y w} := by
    intro v hv x hx
    ext w
    exact and_congr_right fun hw => (hZeq v hv x hx).1 w hw
  refine (G δ hδ hl2 V (Z k) (hC2 _ _ _ _ hδ hδ1 (min_le_left _ _) hCV)
    (fun v hv => ⟨hZm k v hv, (hZY k v).trans (hY v hv).2⟩) ((mass_real (hZf k) _).mpr hk)
    ⟨⟨n, hn, hn1, fun v hv x hx => hpl v hv x (hZY k v hx)⟩, ?_, ?_⟩).trans
    (measure_mono (Set.iUnion₂_mono fun v _ => hZY k v))
  · intro x w ρ hρ hρ1
    by_cases hx : ∃ v ∈ V, x ∈ Z k v
    · obtain ⟨v, hv, hxv⟩ := hx
      rw [hset v hv x hxv]
      have b3 : ({v | v ∈ V ∧ x ∈ Z k v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤
          ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) := by
        refine Nat.cast_le.mpr (Set.ncard_le_ncard (fun z hz => ⟨hz.1, hZY k z hz.2.1, hz.2.2⟩)
          (V.finite_toSet.subset fun z hz => hz.1))
      exact b3.trans (hbr x w ρ hρ hρ1)
    · have e : {v | v ∈ V ∧ x ∈ Z k v ∧ ‖v.2 - w‖ ≤ ρ} = ∅ :=
        Set.eq_empty_of_forall_notMem fun z hz => hx ⟨z, hz.1, hz.2.1⟩
      rw [e, Set.ncard_empty, Nat.cast_zero]
      have h1 : 0 < δ ^ (-α) := Real.rpow_pos_of_pos hδ _
      have h2 : 0 ≤ ρ ^ θ := Real.rpow_nonneg (hδ.le.trans hρ) _
      positivity
  · refine ⟨2 ^ k, by positivity, fun v hv x hx => ?_⟩
    rw [hset v hv x hx]
    have e1 : {w | w ∈ V ∧ x ∈ Y w} = ↑(Classical.choose pat_ex V Y x) := by
      ext z; simp [mem_pat]
    rw [e1, Set.ncard_coe_finset]
    have h0 := (hZeq v hv x hx).2
    have hne : (Classical.choose pat_ex V Y x).card ≠ 0 :=
      Finset.card_ne_zero_of_mem (mem_pat.mpr ⟨hv, hZY k v hx⟩)
    have l1 := Nat.pow_log_le_self 2 hne
    have l2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (Classical.choose pat_ex V Y x).card
    rw [h0] at l1 l2
    refine ⟨by exact_mod_cast l1, ?_⟩
    have l3 : ((Classical.choose pat_ex V Y x).card : ℝ) < 2 ^ (k + 1) := by exact_mod_cast l2
    rw [pow_succ] at l3
    linarith


theorem near_max (K : Set (EuclideanSpace ℝ (Fin 3))) (f : (EuclideanSpace ℝ (Fin 3)) → ℝ) (M : ℝ) (hM : ∀ x ∈ K, f x ≤ M) (x0 : (EuclideanSpace ℝ (Fin 3))) (hx0 : x0 ∈ K)
    (h0 : 0 < f x0) : ∃ v ∈ K, 0 < f v ∧ ∀ x ∈ K, f x ≤ 2 * f v := by
  have hb : BddAbove (f '' K) := ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM x hx⟩
  have h1 : 0 < sSup (f '' K) := h0.trans_le (le_csSup hb ⟨x0, hx0, rfl⟩)
  obtain ⟨_, ⟨v, hv, rfl⟩, h2⟩ := exists_lt_of_lt_csSup (Set.Nonempty.image f ⟨x0, hx0⟩) (half_lt_self h1)
  refine ⟨v, hv, by linarith, fun x hx => ?_⟩
  have := le_csSup hb ⟨x, hx, rfl⟩
  linarith

/-- An orthonormal pair extends to an orthonormal basis. -/
theorem ext_pair (e f : (EuclideanSpace ℝ (Fin 3))) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), b 0 = e ∧ b 1 = f := by
  have ho : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict (![e, f, 0] : Fin 3 → (EuclideanSpace ℝ (Fin 3)))) := by
    have hfe : inner ℝ f e = 0 := by rw [real_inner_comm]; exact hef
    constructor
    · rintro ⟨i, hi⟩
      rcases hi with rfl | hi
      · exact he
      · rw [Set.mem_singleton_iff] at hi
        subst hi
        exact hf
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      rcases hi with rfl | hi <;> rcases hj with rfl | hj
      · exact absurd rfl hij
      · rw [Set.mem_singleton_iff] at hj
        subst hj
        exact hef
      · rw [Set.mem_singleton_iff] at hi
        subst hi
        exact hfe
      · rw [Set.mem_singleton_iff] at hi hj
        subst hi
        subst hj
        exact absurd rfl hij
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, by simpa using hb 0 (by simp), by simpa using hb 1 (by simp)⟩

theorem ext_one (e : (EuclideanSpace ℝ (Fin 3))) (he : ‖e‖ = 1) : ∃ f : (EuclideanSpace ℝ (Fin 3)), ‖f‖ = 1 ∧ inner ℝ e f = 0 := by
  have ho : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (![e, 0, 0] : Fin 3 → (EuclideanSpace ℝ (Fin 3)))) := by
    constructor
    · rintro ⟨i, hi⟩
      rw [Set.mem_singleton_iff] at hi
      subst hi
      exact he
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      rw [Set.mem_singleton_iff] at hi hj
      subst hi
      subst hj
      exact absurd rfl hij
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have h0 : b 0 = e := by simpa using hb 0 (by simp)
  refine ⟨b 1, b.orthonormal.1 1, ?_⟩
  rw [← h0]
  exact b.orthonormal.2 (by decide)

/-- A bounded symmetric convex set with an interior point is in a box of comparable volume. -/
theorem box_of (K : Set (EuclideanSpace ℝ (Fin 3))) (hK : Convex ℝ K) (hs : ∀ x ∈ K, -x ∈ K) (R : ℝ) (hR : ∀ x ∈ K, ‖x‖ ≤ R)
    (s : ℝ) (hs0 : 0 < s) (hin : ∀ x : (EuclideanSpace ℝ (Fin 3)), ‖x‖ ≤ s → x ∈ K) :
    ∃ (U : (EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3))) (x₀ : (EuclideanSpace ℝ (Fin 3))) (a b c : ℝ), 0 < a ∧ 0 < b ∧ 0 < c ∧
      K ⊆ (fun z => U z + x₀) '' {z | z 0 ∈ Set.Icc 0 a ∧ z 1 ∈ Set.Icc 0 b ∧ z 2 ∈ Set.Icc 0 c} ∧
      ENNReal.ofReal (a * b * c) ≤ ENNReal.ofReal 576 * volume K := by
  have h00 : (0 : (EuclideanSpace ℝ (Fin 3))) ∈ K := hin 0 (by rw [norm_zero]; exact hs0.le)
  obtain ⟨w, hw⟩ : ∃ w : (EuclideanSpace ℝ (Fin 3)), ‖w‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hsm : ∀ f : (EuclideanSpace ℝ (Fin 3)), ‖f‖ = 1 → s • f ∈ K := fun f hf => hin _ (by
    rw [norm_smul, hf, mul_one, Real.norm_of_nonneg hs0.le])
  obtain ⟨v1, hv1, h1, hm1⟩ := near_max K (fun x => ‖x‖) R hR (s • w) (hsm w hw) (by
    show 0 < ‖s • w‖
    rw [norm_smul, hw, mul_one, Real.norm_of_nonneg hs0.le]; exact hs0)
  beta_reduce at h1 hm1
  obtain ⟨r1, hr1⟩ : ∃ r, r = ‖v1‖ := ⟨_, rfl⟩
  rw [← hr1] at h1 hm1
  obtain ⟨e1, he1⟩ : ∃ e, e = r1⁻¹ • v1 := ⟨_, rfl⟩
  have n1 : ‖e1‖ = 1 := by
    rw [he1, norm_smul, ← hr1, Real.norm_of_nonneg (inv_nonneg.mpr h1.le), inv_mul_cancel₀ h1.ne']
  have hv1e : v1 = r1 • e1 := by rw [he1, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
  have i1 : inner ℝ e1 e1 = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, n1]; norm_num
  obtain ⟨f, hf, hef⟩ := ext_one e1 n1
  have hres : ∀ x : (EuclideanSpace ℝ (Fin 3)), ‖x - (inner ℝ e1 x : ℝ) • e1‖ ≤ 2 * ‖x‖ := by
    intro x
    refine (norm_sub_le _ _).trans ?_
    have := abs_real_inner_le_norm e1 x
    rw [n1, one_mul] at this
    rw [norm_smul, n1, mul_one, Real.norm_eq_abs]
    linarith
  obtain ⟨v2, hv2, h2, hm2⟩ := near_max K (fun x => ‖x - (inner ℝ e1 x : ℝ) • e1‖) (2 * R)
    (fun x hx => (hres x).trans (by linarith [hR x hx])) (s • f) (hsm f hf) (by
      show 0 < ‖s • f - (inner ℝ e1 (s • f) : ℝ) • e1‖
      rw [real_inner_smul_right, hef, mul_zero, zero_smul, sub_zero, norm_smul, hf, mul_one,
        Real.norm_of_nonneg hs0.le]
      exact hs0)
  beta_reduce at h2 hm2
  obtain ⟨r2, hr2⟩ : ∃ r, r = ‖v2 - (inner ℝ e1 v2 : ℝ) • e1‖ := ⟨_, rfl⟩
  rw [← hr2] at h2 hm2
  obtain ⟨e2, he2⟩ : ∃ e, e = r2⁻¹ • (v2 - (inner ℝ e1 v2 : ℝ) • e1) := ⟨_, rfl⟩
  have n2 : ‖e2‖ = 1 := by
    rw [he2, norm_smul, ← hr2, Real.norm_of_nonneg (inv_nonneg.mpr h2.le), inv_mul_cancel₀ h2.ne']
  have i12 : inner ℝ e1 e2 = (0 : ℝ) := by
    rw [he2, real_inner_smul_right, inner_sub_right, real_inner_smul_right, i1]
    ring
  have hv2e : v2 = (inner ℝ e1 v2 : ℝ) • e1 + r2 • e2 := by
    rw [he2, smul_smul, mul_inv_cancel₀ h2.ne', one_smul]
    abel
  obtain ⟨b, hb0, hb1⟩ := ext_pair e1 e2 n1 n2 i12
  have nb : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have hcs : ∀ (i : Fin 3) (x : (EuclideanSpace ℝ (Fin 3))), |(inner ℝ (b i) x : ℝ)| ≤ ‖x‖ := by
    intro i x
    have := abs_real_inner_le_norm (b i) x
    rwa [nb, one_mul] at this
  have hbb : ∀ i j : Fin 3, (inner ℝ (b i) (b j) : ℝ) = if i = j then 1 else 0 :=
    fun i j => orthonormal_iff_ite.mp b.orthonormal i j
  obtain ⟨v3, hv3, h3, hm3⟩ := near_max K (fun x => |(inner ℝ (b 2) x : ℝ)|) R
    (fun x hx => (hcs 2 x).trans (hR x hx)) (s • b 2) (hsm _ (nb 2)) (by
      show 0 < |(inner ℝ (b 2) (s • b 2) : ℝ)|
      rw [real_inner_smul_right, hbb]
      simpa using hs0.ne')
  beta_reduce at h3 hm3
  obtain ⟨q3, hq3⟩ : ∃ q : ℝ, q = inner ℝ (b 2) v3 := ⟨_, rfl⟩
  rw [← hq3] at h3 hm3
  have hsum : ∀ x : (EuclideanSpace ℝ (Fin 3)), x = (inner ℝ (b 0) x : ℝ) • b 0 + (inner ℝ (b 1) x : ℝ) • b 1 + (inner ℝ (b 2) x : ℝ) • b 2 := by
    intro x
    conv_lhs => rw [← b.sum_repr x, Fin.sum_univ_three]
    simp only [b.repr_apply_apply]
  -- the lower bound of the volume
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![r1, inner ℝ e1 v2, inner ℝ (b 0) v3; 0, r2, inner ℝ (b 1) v3; 0, 0, q3]
  let L : (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3)) := Matrix.toLin b.toBasis b.toBasis A
  have hdet : LinearMap.det L = r1 * r2 * q3 := by
    simp only [L, LinearMap.det_toLin, A, Matrix.det_fin_three]
    simp
  have hLb : ∀ j, L (b j) = A 0 j • b 0 + A 1 j • b 1 + A 2 j • b 2 := by
    intro j
    have := Matrix.toLin_self b.toBasis b.toBasis A j
    simpa only [Fin.sum_univ_three, OrthonormalBasis.coe_toBasis] using this
  have L0 : L (b 0) = v1 := by
    rw [hLb, hv1e, ← hb0]; simp [A]
  have L1 : L (b 1) = v2 := by
    rw [hLb]
    conv_rhs => rw [hv2e, ← hb0, ← hb1]
    simp [A, hb0]
  have L2 : L (b 2) = v3 := by
    rw [hLb]
    conv_rhs => rw [hsum v3]
    simp [A, hq3]
  have hLK : L '' ball 0 (1 / 3) ⊆ K := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_ball_zero_iff] at hy
    have hc : ∀ i, |(inner ℝ (b i) y : ℝ)| ≤ 1 / 3 := fun i => (hcs i y).trans hy.le
    have hseg : ∀ (c : ℝ) (v : (EuclideanSpace ℝ (Fin 3))), v ∈ K → |c| ≤ 1 / 3 → (3 * c) • v ∈ K := by
      intro c v hv hc
      rw [abs_le] at hc
      have e : (3 * c) • v = ((1 + 3 * c) / 2) • v + ((1 - 3 * c) / 2) • (-v) := by module
      rw [e]
      exact hK hv (hs v hv) (by linarith) (by linarith) (by ring)
    have e : L y = (2 / 3 : ℝ) • ((1 / 2 : ℝ) • ((3 * (inner ℝ (b 0) y : ℝ)) • v1) +
        (1 / 2 : ℝ) • ((3 * (inner ℝ (b 1) y : ℝ)) • v2)) + (1 / 3 : ℝ) • ((3 * (inner ℝ (b 2) y : ℝ)) • v3) := by
      conv_lhs => rw [hsum y]
      rw [map_add, map_add, map_smul, map_smul, map_smul, L0, L1, L2]
      module
    rw [e]
    exact hK (hK (hseg _ _ hv1 (hc 0)) (hseg _ _ hv2 (hc 1)) (by norm_num) (by norm_num) (by norm_num))
      (hseg _ _ hv3 (hc 2)) (by norm_num) (by norm_num) (by norm_num)
  have hvol : ENNReal.ofReal (r1 * r2 * |q3| / 9) ≤ volume K := by
    refine le_trans ?_ (measure_mono hLK)
    rw [Measure.addHaar_image_linearMap, hdet, EuclideanSpace.volume_ball_fin_three,
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_mul, abs_of_pos h1, abs_of_pos h2]
    have hp := Real.pi_gt_three
    have h0 : 0 < r1 * r2 * |q3| := by positivity
    nlinarith
  refine ⟨b.repr.symm, -((2 * r1) • b 0 + (2 * r2) • b 1 + (2 * |q3|) • b 2), 4 * r1, 4 * r2, 4 * |q3|,
    by positivity, by positivity, by positivity, ?_, ?_⟩
  · intro x hx
    have k0 : |(inner ℝ (b 0) x : ℝ)| ≤ 2 * r1 := (hcs 0 x).trans (hm1 x hx)
    have k1 : |(inner ℝ (b 1) x : ℝ)| ≤ 2 * r2 := by
      have e : (inner ℝ (b 1) x : ℝ) = inner ℝ (b 1) (x - (inner ℝ e1 x : ℝ) • e1) := by
        rw [inner_sub_right, real_inner_smul_right, ← hb0, hbb]
        simp
      rw [e]
      exact (hcs 1 _).trans (hm2 x hx)
    have k2 : |(inner ℝ (b 2) x : ℝ)| ≤ 2 * |q3| := hm3 x hx
    rw [abs_le] at k0 k1 k2
    refine ⟨b.repr (x + ((2 * r1) • b 0 + (2 * r2) • b 1 + (2 * |q3|) • b 2)), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, b.repr_apply_apply, inner_add_right, real_inner_smul_right, hbb, Set.mem_Icc]
      simp
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
    · beta_reduce
      rw [LinearIsometryEquiv.symm_apply_apply]
      abel
  · refine le_trans (le_of_eq ?_) (mul_le_mul_right hvol _)
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
theorem meas_tb (δ : ℝ) (p : Direction 3 × Space 3) :
    MeasurableSet {x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} := by
  have heq : {x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} =
      (fun q : ℝ × Space 3 => p.2 + q.1 • (p.1 : Space 3) + q.2) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space 3) δ) := by
    ext x
    constructor
    · rintro ⟨t, ht, hdist⟩
      refine ⟨(t, x - (p.2 + t • (p.1 : Space 3))), ⟨ht, ?_⟩, add_sub_cancel _ _⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hdist
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  rw [heq]
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space 3) δ) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : Space 3) δ)
  have hcont : Continuous (fun q : ℝ × Space 3 => p.2 + q.1 • (p.1 : Space 3) + q.2) := by
    fun_prop
  exact (hcomp.image hcont).isClosed.measurableSet

/-- The volume of a centred box in an orthonormal frame. -/
theorem vol_cbox (U : (EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3))) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume {y : (EuclideanSpace ℝ (Fin 3)) | |(U.symm y) 0| ≤ a / 2 ∧ |(U.symm y) 1| ≤ b / 2 ∧ |(U.symm y) 2| ≤ c / 2} =
      ENNReal.ofReal (a * b * c) := by
  let B : Set (Fin 3 → ℝ) := Set.univ.pi ![Set.Icc (-(a / 2)) (a / 2), Set.Icc (-(b / 2)) (b / 2), Set.Icc (-(c / 2)) (c / 2)]
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 : MeasurePreserving U.symm (volume : Measure (EuclideanSpace ℝ (Fin 3))) volume := U.symm.measurePreserving
  have e : {y : (EuclideanSpace ℝ (Fin 3)) | |(U.symm y) 0| ≤ a / 2 ∧ |(U.symm y) 1| ≤ b / 2 ∧ |(U.symm y) 2| ≤ c / 2} =
      U.symm ⁻¹' ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' B) := by
    ext y
    simp only [Set.mem_preimage, B, Set.mem_univ_pi, Set.mem_ofPred_eq, abs_le]
    constructor
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i <;> assumption
    · intro h
      exact ⟨h 0, h 1, h 2⟩
  have hB : MeasurableSet B := by
    refine MeasurableSet.univ_pi fun i => ?_
    fin_cases i <;> exact measurableSet_Icc
  rw [e, h2.measure_preimage (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable hB).nullMeasurableSet),
    h1.measure_preimage hB.nullMeasurableSet, MeasureTheory.volume_pi_pi]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Real.volume_Icc, Matrix.cons_val]
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by nlinarith)]
  congr 1
  ring

/-- The box condition for closed tubes gives the convex condition for open tubes of twice the radius. -/
theorem kt_of_box {δ M : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 0 ≤ M) (T : Finset (Direction 3 × Space 3))
    (hT2 : ∀ p ∈ T, ‖p.2‖ ≤ 2)
    (hbox : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a b c : ℝ), 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
      (∀ p ∈ T', {x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆
        (fun z => U z + x₀) '' {z | z 0 ∈ Set.Icc 0 a ∧ z 1 ∈ Set.Icc 0 b ∧ z 2 ∈ Set.Icc 0 c}) →
      (T'.card : ℝ) ≤ M * (a * b * c))
    (q : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))) (hK : Convex ℝ K) (hs : ∀ x ∈ K, -x ∈ K) (S : Finset (Direction 3 × Space 3)) (hST : S ⊆ T)
    (hS : ∀ p ∈ S, ∀ x ∈ thickening (2 * δ) (affineSegment ℝ p.2 (p.2 + (p.1 : Space 3))), x - q ∈ K) :
    ENNReal.ofReal (S.card : ℝ) ≤ ENNReal.ofReal (4608 * M) * volume K := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  have hn1 : ∀ p : Direction 3 × Space 3, ‖(p.1 : Space 3)‖ = 1 := fun p => by
    simpa using p.1.2
  have hhalf : ∀ x y : (EuclideanSpace ℝ (Fin 3)), x - q ∈ K → y - q ∈ K → (1 / 2 : ℝ) • (x - y) ∈ K := by
    intro x y hx hy
    have e : (1 / 2 : ℝ) • (x - y) = (1 / 2 : ℝ) • (x - q) + (1 / 2 : ℝ) • (-(y - q)) := by module
    rw [e]
    exact hK hx (hs _ hy) (by norm_num) (by norm_num) (by norm_num)
  have hbase : p₀.2 - q ∈ K := hS p₀ hp₀ _ (mem_tube.mpr ⟨0, le_rfl, zero_le_one, by simpa using hδ⟩)
  obtain ⟨U, x₀, a, b, c, ha, hb, hc, hsub, hvol⟩ := box_of ({x : (EuclideanSpace ℝ (Fin 3)) | (1 / 2 : ℝ) • x ∈ K} ∩ closedBall 0 8)
    (by
      refine Convex.inter ?_ (convex_closedBall _ _)
      intro x hx y hy s t hs0 ht0 hst
      show (1 / 2 : ℝ) • (s • x + t • y) ∈ K
      have e : (1 / 2 : ℝ) • (s • x + t • y) = s • ((1 / 2 : ℝ) • x) + t • ((1 / 2 : ℝ) • y) := by module
      rw [e]
      exact hK hx hy hs0 ht0 hst)
    (by
      rintro x ⟨h1, h2⟩
      refine ⟨?_, by simpa using h2⟩
      show (1 / 2 : ℝ) • (-x) ∈ K
      rw [smul_neg]
      exact hs _ h1) 8 (fun x hx => mem_closedBall_zero_iff.mp hx.2) δ hδ
    (by
      intro z hz
      refine ⟨?_, mem_closedBall_zero_iff.mpr (by linarith)⟩
      have h1 : (p₀.2 + z) - q ∈ K := hS p₀ hp₀ _ (mem_tube.mpr ⟨0, le_rfl, zero_le_one, by
        have e : p₀.2 + z - (p₀.2 + (0 : ℝ) • (p₀.1 : Space 3)) = z := by module
        rw [e]; linarith⟩)
      have := hhalf _ _ h1 hbase
      rwa [add_sub_cancel_left] at this)
  have h1 := hbox U (x₀ + p₀.2) a b c ha hb hc S hST (by
    rintro p hp x ⟨t, ⟨t0, t1⟩, ht⟩
    rw [dist_eq_norm] at ht
    have k1 : x - q ∈ K := hS p hp x (mem_tube.mpr ⟨t, t0, t1, by linarith⟩)
    have k2 : ‖x - p₀.2‖ ≤ 8 := by
      have e : x - p₀.2 = (x - (p.2 + t • (p.1 : Space 3))) + (p.2 + t • (p.1 : Space 3)) - p₀.2 := by module
      have n1 := norm_sub_le ((x - (p.2 + t • (p.1 : Space 3))) + (p.2 + t • (p.1 : Space 3))) p₀.2
      have n2 := norm_add_le (x - (p.2 + t • (p.1 : Space 3))) (p.2 + t • (p.1 : Space 3))
      have n3 := norm_add_le p.2 (t • (p.1 : Space 3))
      rw [norm_smul, hn1, Real.norm_of_nonneg t0] at n3
      rw [e]
      linarith [hT2 p (hST hp), hT2 p₀ (hST hp₀)]
    obtain ⟨z, hz, hzx⟩ := hsub ⟨hhalf _ _ k1 hbase, mem_closedBall_zero_iff.mpr k2⟩
    refine ⟨z, hz, ?_⟩
    beta_reduce at hzx ⊢
    rw [← add_assoc, hzx, sub_add_cancel])
  have h2 : volume ({x : (EuclideanSpace ℝ (Fin 3)) | (1 / 2 : ℝ) • x ∈ K} ∩ closedBall 0 8) ≤ ENNReal.ofReal 8 * volume K := by
    refine (measure_mono Set.inter_subset_left).trans (le_of_eq ?_)
    have := Measure.addHaar_preimage_smul (volume : Measure (EuclideanSpace ℝ (Fin 3))) (r := (1 / 2 : ℝ)) (by norm_num) K
    rw [finrank_euclideanSpace_fin] at this
    refine this.trans ?_
    norm_num
  calc ENNReal.ofReal (S.card : ℝ) ≤ ENNReal.ofReal (M * (a * b * c)) := ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal M * ENNReal.ofReal (a * b * c) := ENNReal.ofReal_mul hM
    _ ≤ ENNReal.ofReal M * (ENNReal.ofReal 576 * (ENNReal.ofReal 8 * volume K)) := by gcongr; exact hvol.trans (by gcongr)
    _ = ENNReal.ofReal (4608 * M) * volume K := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring

/-- A symmetric convex set round a unit segment, and its volume. -/
theorem slab (v : (EuclideanSpace ℝ (Fin 3))) (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    Convex ℝ (thickening s (affineSegment ℝ (-(1 / 2 : ℝ) • v) (-(1 / 2 : ℝ) • v + v))) ∧
    (∀ x ∈ thickening s (affineSegment ℝ (-(1 / 2 : ℝ) • v) (-(1 / 2 : ℝ) • v + v)),
      -x ∈ thickening s (affineSegment ℝ (-(1 / 2 : ℝ) • v) (-(1 / 2 : ℝ) • v + v))) ∧
    volume (thickening s (affineSegment ℝ (-(1 / 2 : ℝ) • v) (-(1 / 2 : ℝ) • v + v))) ≤ ENNReal.ofReal (80 * s ^ 2) := by
  refine ⟨?_, ?_, tube_vol _ v hv hs hs1⟩
  · refine Convex.thickening ?_ _
    rw [affineSegment_eq_segment]
    exact convex_segment _ _
  · intro x hx
    obtain ⟨t, t0, t1, ht⟩ := mem_tube.mp hx
    refine mem_tube.mpr ⟨1 - t, by linarith, by linarith, ?_⟩
    have e : -x - (-(1 / 2 : ℝ) • v + (1 - t) • v) = -(x - (-(1 / 2 : ℝ) • v + t • v)) := by module
    rw [e, norm_neg]
    exact ht

/-- A maximal separated subset. -/
theorem sep_ex {α : Type*} [DecidableEq α] (R : α → α → Prop) (hR : ∀ a b, R a b → R b a) (hr : ∀ a, R a a) (A : Finset α) :
    ∃ S ⊆ A, (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ R p q) ∧ ∀ p ∈ A, ∃ q ∈ S, R p q := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, by simp, by simp⟩
  | insert a A ha ih =>
    obtain ⟨S, h1, h2, h3⟩ := ih
    by_cases h : ∃ q ∈ S, R a q
    · refine ⟨S, h1.trans (Finset.subset_insert _ _), h2, fun p hp => ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact h
      · exact h3 p hp
    · push Not at h
      refine ⟨insert a S, Finset.insert_subset_insert _ h1, ?_, fun p hp => ?_⟩
      · intro p hp q hq hpq
        rcases Finset.mem_insert.mp hp with rfl | hp' <;> rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact absurd rfl hpq
        · exact h q hq'
        · exact fun hc => h p hp' (hR _ _ hc)
        · exact h2 p hp' q hq' hpq
      · rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ⟨p, Finset.mem_insert_self _ _, hr p⟩
        · obtain ⟨q, hq, hq2⟩ := h3 p hp
          exact ⟨q, Finset.mem_insert_of_mem hq, hq2⟩

/-- The convex condition, read for a subfamily and a bound of the volume. -/
theorem kt_use {T S : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))} {δ M v : ℝ} (hM : 0 ≤ M) (hv : 0 ≤ v)
    (hK : ∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
      ENNReal.ofReal (({t | t ∈ T ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ) * δ ^ 2)
        ≤ ENNReal.ofReal M * volume K) (hS : S ⊆ T)
    (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))) (h1 : Convex ℝ K) (h2 : ∀ x ∈ K, -x ∈ K)
    (h3 : volume K ≤ ENNReal.ofReal v)
    (h4 : ∀ t ∈ S, ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K) :
    (S.card : ℝ) * δ ^ 2 ≤ M * v := by
  have h5 := (hK p K h1 h2).trans (mul_le_mul_right h3 _)
  rw [← ENNReal.ofReal_mul hM, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  refine le_trans ?_ h5
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun t ht => ⟨hS ht, h4 t ht⟩) (T.finite_toSet.subset fun t ht => ht.1)

theorem ball_symm (R : ℝ) : ∀ x ∈ ball (0 : (EuclideanSpace ℝ (Fin 3))) R, -x ∈ ball (0 : (EuclideanSpace ℝ (Fin 3))) R := by
  intro x hx
  rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]

/-- A thin tube inside a fat tube has nearly the same end points, up to a reversal. -/
theorem near_end {t s : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))} {δ ρ : ℝ} (hδ : 0 < δ) (ht : ‖t.2‖ = 1) (hs : ‖s.2‖ = 1)
    (h : thickening δ (affineSegment ℝ t.1 (t.1 + t.2)) ⊆ thickening ρ (affineSegment ℝ s.1 (s.1 + s.2))) :
    (‖t.1 - s.1‖ ≤ 4 * ρ ∧ ‖t.2 - s.2‖ ≤ 4 * ρ) ∨
      (‖t.1 - (s.1 + s.2)‖ ≤ 4 * ρ ∧ ‖t.2 - -s.2‖ ≤ 4 * ρ) := by
  obtain ⟨a, a0, a1, ha⟩ := mem_tube.mp (h (mem_tube.mpr ⟨0, le_rfl, zero_le_one, by simpa using hδ⟩ :
    t.1 ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2))))
  obtain ⟨b, b0, b1, hb⟩ := mem_tube.mp (h (mem_tube.mpr ⟨1, zero_le_one, le_rfl, by simpa using hδ⟩ :
    t.1 + t.2 ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2))))
  obtain ⟨e, he⟩ : ∃ e, e = t.1 - (s.1 + a • s.2) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = t.1 + t.2 - (s.1 + b • s.2) := ⟨_, rfl⟩
  rw [← he] at ha
  rw [← hf] at hb
  have hfe : ‖f - e‖ ≤ 2 * ρ := (norm_sub_le _ _).trans (by linarith)
  have hm : ∀ c : ℝ, ‖c • s.2‖ = |c| := fun c => by rw [norm_smul, hs, mul_one, Real.norm_eq_abs]
  have h2 : t.2 = (b - a) • s.2 + (f - e) := by rw [he, hf]; module
  have h3 : 1 ≤ |b - a| + 2 * ρ := by
    have := norm_add_le ((b - a) • s.2) (f - e)
    rw [← h2, ht, hm] at this
    linarith
  rcases le_total a b with hab | hab
  · rw [abs_of_nonneg (by linarith)] at h3
    left
    constructor
    · have e1 : t.1 - s.1 = a • s.2 + e := by rw [he]; module
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [hm, abs_of_nonneg a0]
      linarith
    · have e1 : t.2 - s.2 = (b - a - 1) • s.2 + (f - e) := by rw [he, hf]; module
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [hm, abs_of_nonpos (by linarith)]
      linarith
  · rw [abs_of_nonpos (by linarith)] at h3
    right
    constructor
    · have e1 : t.1 - (s.1 + s.2) = (a - 1) • s.2 + e := by rw [he]; module
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [hm, abs_of_nonpos (by linarith)]
      linarith
    · have e1 : t.2 - -s.2 = (b - a + 1) • s.2 + (f - e) := by rw [he, hf]; module
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [hm, abs_of_nonneg (by linarith)]
      linarith

theorem floor_near' {x y : (EuclideanSpace ℝ (Fin 3))} {r d : ℝ} {M : ℕ} (hr : 0 < r) (h : ‖x - y‖ ≤ d)
    (hM : 2 * d / r ≤ M) (i : Fin 3) :
    ⌊x i / (r / 2)⌋ ∈ Finset.Icc (⌊y i / (r / 2)⌋ - M) (⌊y i / (r / 2)⌋ + M) := by
  have h1 : |x i - y i| ≤ d := by
    have := PiLp.norm_apply_le (x - y) i
    rw [PiLp.sub_apply, Real.norm_eq_abs] at this
    exact this.trans h
  have h2 : |x i / (r / 2) - y i / (r / 2)| ≤ M := by
    refine le_trans ?_ hM
    rw [← sub_div, abs_div, abs_of_pos (half_pos hr), div_le_div_iff₀ (half_pos hr) hr]
    nlinarith
  rw [abs_le] at h2
  rw [Finset.mem_Icc]
  constructor
  · rw [Int.le_floor]
    push_cast
    linarith [Int.floor_le (y i / (r / 2))]
  · rw [← Int.lt_add_one_iff, Int.floor_lt]
    push_cast
    linarith [Int.lt_floor_add_one (y i / (r / 2))]

open Classical in
/-- The number of grid cells at one scale, from a cover by fat tubes. -/
theorem cells_cover {r ρ q : ℝ} (hr : 0 < r) (hq1 : 1 ≤ q) (hρ : ρ ≤ q * r) (V S : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
    (hc : ∀ t ∈ V, ∃ s ∈ S, (‖t.1 - s.1‖ ≤ 4 * ρ ∧ ‖t.2 - s.2‖ ≤ 4 * ρ) ∨
      (‖t.1 - (s.1 + s.2)‖ ≤ 4 * ρ ∧ ‖t.2 - -s.2‖ ≤ 4 * ρ)) :
    ((V.image fun v => ((fun i => ⌊v.2 i / (r / 2)⌋, fun i => ⌊v.1 i / (r / 2)⌋) :
      (Fin 3 → ℤ) × (Fin 3 → ℤ))).card : ℝ) ≤ S.card * (2 * (19 * q) ^ 6) := by
  -- few cells for each fat tube
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈8 * q⌉₊ := ⟨_, rfl⟩
  have hM1 : 8 * q ≤ M := by rw [hM]; exact Nat.le_ceil _
  have hM2 : (M : ℝ) < 8 * q + 1 := by rw [hM]; exact Nat.ceil_lt_add_one (by positivity)
  have hM3 : 2 * (4 * ρ) / r ≤ M := by
    refine le_trans ?_ hM1
    rw [div_le_iff₀ hr]
    nlinarith
  let B : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) := fun w =>
    (Fintype.piFinset fun i => Finset.Icc (⌊w.2 i / (r / 2)⌋ - M) (⌊w.2 i / (r / 2)⌋ + M)) ×ˢ
    (Fintype.piFinset fun i => Finset.Icc (⌊w.1 i / (r / 2)⌋ - M) (⌊w.1 i / (r / 2)⌋ + M))
  have hB : ∀ w, (B w).card = (2 * M + 1) ^ 6 := by
    intro w
    have e : ∀ z : ℤ, (Finset.Icc (z - M) (z + M)).card = 2 * M + 1 := by
      intro z
      rw [Int.card_Icc]
      omega
    simp only [B, Finset.card_product, Fintype.card_piFinset, e]
    simp
    ring
  have hsub : (V.image fun v => ((fun i => ⌊v.2 i / (r / 2)⌋, fun i => ⌊v.1 i / (r / 2)⌋) :
      (Fin 3 → ℤ) × (Fin 3 → ℤ))) ⊆ S.biUnion fun s => B s ∪ B (s.1 + s.2, -s.2) := by
    intro k hk
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨s, c1, c2⟩ := hc t ht
    refine Finset.mem_biUnion.mpr ⟨s, c1, ?_⟩
    rcases c2 with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr fun i => floor_near' hr k2 hM3 i,
          Fintype.mem_piFinset.mpr fun i => floor_near' hr k1 hM3 i⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr fun i => floor_near' (y := -s.2) hr k2 hM3 i,
          Fintype.mem_piFinset.mpr fun i => floor_near' (y := s.1 + s.2) hr k1 hM3 i⟩)
  have h1 : (V.image fun v => ((fun i => ⌊v.2 i / (r / 2)⌋, fun i => ⌊v.1 i / (r / 2)⌋) :
      (Fin 3 → ℤ) × (Fin 3 → ℤ))).card ≤ S.card * (2 * (2 * M + 1) ^ 6) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun s _ => ?_)
    refine (Finset.card_union_le _ _).trans ?_
    rw [hB, hB]
    omega
  have h2 : ((V.image fun v => ((fun i => ⌊v.2 i / (r / 2)⌋, fun i => ⌊v.1 i / (r / 2)⌋) :
      (Fin 3 → ℤ) × (Fin 3 → ℤ))).card : ℝ) ≤ S.card * (2 * (2 * M + 1) ^ 6) := by exact_mod_cast h1
  have h3 : (2 * (M : ℝ) + 1) ^ 6 ≤ (19 * q) ^ 6 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 6
    linarith
  refine h2.trans ?_
  gcongr

open Classical in
/-- A sticky family of almost full cardinality contains a tree of cells of almost maximal size, and
the removed part is very small. -/
theorem tree' {δ ζ z : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hζ : 0 < ζ) (hz : 40 * ζ ≤ z)
    (hlog : δ ^ (z / 4) * (4 * (Real.logb 2 (1 / δ) + 1)) ≤ 1)
    (hsm : δ ^ (z / 4) * (160 * 10 ^ 12) ≤ 1) (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
    (hVne : V.Nonempty) (hfull : δ ^ ζ ≤ (V.card : ℝ) * δ ^ 2)
    (hcell : ∀ j : ℕ, δ ≤ (1 / 2 : ℝ) ^ j →
      ((V.image fun v => ((fun i => ⌊v.2 i / ((1 / 2 : ℝ) ^ j / 2)⌋, fun i => ⌊v.1 i / ((1 / 2 : ℝ) ^ j / 2)⌋) :
      (Fin 3 → ℤ) × (Fin 3 → ℤ))).card : ℝ) * ((1 / 2 : ℝ) ^ j) ^ 2 ≤ 10 ^ 12 * (δ ^ (-ζ)) ^ 10) :
    ∃ C ⊆ V, (V.card : ℝ) ≤ C.card + δ ^ ζ * V.card / 160 ∧
      ∃ c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ)),
      (∀ j : ℕ, ∀ v ∈ C, ∀ w ∈ C, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
      (∀ j : ℕ, ∀ v ∈ C, ∀ w ∈ C, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
      (∀ j : ℕ, ∀ v ∈ C, δ ^ z * ((1 / 2) ^ j / δ) ^ 2 ≤
        ({w | w ∈ C ∧ c j w = c j v}.ncard : ℝ)) := by
  have hZ : 0 < δ ^ ζ := Real.rpow_pos_of_pos hδ _
  have hinv : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hlog0 : 0 ≤ Real.logb 2 (1 / δ) := Real.logb_nonneg (by norm_num) hinv
  let J : ℕ := ⌊Real.logb 2 (1 / δ)⌋₊
  let S : Finset ℕ := (Finset.range (J + 1)).filter fun j => δ ≤ (1 / 2 : ℝ) ^ j
  have hSmem : ∀ j : ℕ, δ ≤ (1 / 2 : ℝ) ^ j → j ∈ S := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), hj⟩
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast,
      le_div_iff₀ hδ]
    calc (2 : ℝ) ^ j * δ ≤ 2 ^ j * (1 / 2) ^ j := by gcongr
      _ = 1 := by rw [← mul_pow]; norm_num
  have hScard : (S.card : ℝ) ≤ Real.logb 2 (1 / δ) + 1 := by
    have h5 : (S.card : ℝ) ≤ (J : ℝ) + 1 := by
      have := Finset.card_filter_le (Finset.range (J + 1)) fun j => δ ≤ (1 / 2 : ℝ) ^ j
      rw [Finset.card_range] at this
      exact_mod_cast this
    have h6 : (J : ℝ) ≤ Real.logb 2 (1 / δ) := Nat.floor_le hlog0
    linarith
  obtain ⟨c, hcd⟩ : ∃ c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ)), c = fun j v =>
    (fun i => ⌊v.2 i / ((1 / 2 : ℝ) ^ j / 2)⌋, fun i => ⌊v.1 i / ((1 / 2 : ℝ) ^ j / 2)⌋) := ⟨_, rfl⟩
  obtain ⟨C, hCW, hCs, hCc⟩ := peel_cells S (fun j v w => c j w = c j v) c
    (fun j _ x y hxy => hxy.symm)
    (fun j => δ ^ z * ((1 / 2) ^ j / δ) ^ 2) (fun j => by positivity) V
  refine ⟨C, hCW, ?_, c, ?_, ?_, ?_⟩
  · have hN : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
    obtain ⟨p, hp⟩ : ∃ p : ℝ, p = δ ^ (z / 4) := ⟨_, rfl⟩
    rw [← hp] at hlog hsm
    have hp0 : 0 < p := by rw [hp]; exact Real.rpow_pos_of_pos hδ _
    have hterm : ∀ j ∈ S, ((V.image (c j)).card : ℝ) *
        (δ ^ z * ((1 / 2) ^ j / δ) ^ 2) ≤ 10 ^ 12 * (p * p) * (δ ^ ζ * V.card) := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      have h1 := hcell j hj'
      have h4 : 0 < δ ^ z := Real.rpow_pos_of_pos hδ _
      have h3 : δ ^ z * (δ ^ (-ζ)) ^ 10 ≤ p * p * (δ ^ ζ * δ ^ ζ) := by
        rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ, ← Real.rpow_add hδ,
          ← Real.rpow_add hδ, ← Real.rpow_add hδ]
        refine Real.rpow_le_rpow_of_exponent_ge hδ hδ1 ?_
        push_cast
        linarith
      have h6 : δ ^ z * (δ ^ (-ζ)) ^ 10 ≤ p * p * (δ ^ ζ * V.card) * δ ^ 2 := by
        refine h3.trans ?_
        calc _ ≤ p * p * (δ ^ ζ * (V.card * δ ^ 2)) := by gcongr
          _ = _ := by ring
      rw [← mul_assoc, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have h7 : ((V.image (c j)).card : ℝ) * ((1 / 2 : ℝ) ^ j) ^ 2 ≤ 10 ^ 12 * (δ ^ (-ζ)) ^ 10 := by
        rw [hcd]; exact h1
      calc _ = δ ^ z * (((V.image (c j)).card : ℝ) * ((1 / 2 : ℝ) ^ j) ^ 2) := by ring
        _ ≤ δ ^ z * (10 ^ 12 * (δ ^ (-ζ)) ^ 10) := by gcongr
        _ = 10 ^ 12 * (δ ^ z * (δ ^ (-ζ)) ^ 10) := by ring
        _ ≤ 10 ^ 12 * (p * p * (δ ^ ζ * V.card) * δ ^ 2) := by gcongr
        _ = _ := by ring
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hSp : p * S.card ≤ 1 := by
      have : p * S.card ≤ p * (4 * (Real.logb 2 (1 / δ) + 1)) := by
        gcongr
        linarith
      linarith
    have hfin : (S.card : ℝ) * (10 ^ 12 * (p * p) * (δ ^ ζ * V.card)) ≤ δ ^ ζ * V.card / 160 := by
      have e : (S.card : ℝ) * (10 ^ 12 * (p * p) * (δ ^ ζ * V.card)) =
          (p * S.card) * ((p * (160 * 10 ^ 12)) * (δ ^ ζ * V.card / 160)) := by ring
      rw [e]
      have h0 : 0 ≤ δ ^ ζ * V.card / 160 := by positivity
      calc _ ≤ 1 * (1 * (δ ^ ζ * V.card / 160)) := by gcongr
        _ = _ := by ring
    exact hCc.trans (add_le_add_right (hsum.trans hfin) _)
  · intro j v _ w _ h
    simp only [hcd, pow_succ] at h ⊢
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have hp : (0 : ℝ) < (1 / 2) ^ j := by positivity
    exact Prod.ext (funext fun i => floor_half hp (congrFun h1 i))
      (funext fun i => floor_half hp (congrFun h2 i))
  · intro j v _ w _ h
    simp only [hcd] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    rw [Prod.norm_def]
    exact max_le (near_of_floor (by positivity) fun i => congrFun h2 i)
      (near_of_floor (by positivity) fun i => congrFun h1 i)
  · intro j v hv
    have e : {w | w ∈ C ∧ c j w = c j v} = ↑(C.filter fun w => c j w = c j v) := by
      ext z; simp
    rw [e, Set.ncard_coe_finset]
    by_cases hj : δ ≤ (1 / 2 : ℝ) ^ j
    · convert hCs j (hSmem j hj) v hv
    · push Not at hj
      have h1 : (1 : ℝ) ≤ ((C.filter fun w => c j w = c j v).card : ℝ) := by
        have h0 : 0 < (C.filter fun w => c j w = c j v).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
        exact_mod_cast h0
      refine le_trans ?_ h1
      have h2 : (1 / 2 : ℝ) ^ j / δ ≤ 1 := by rw [div_le_one hδ]; exact hj.le
      have h3 : ((1 / 2 : ℝ) ^ j / δ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h2
      have h4 : δ ^ z ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by linarith)
      calc _ ≤ (1 : ℝ) * 1 := by gcongr
        _ = 1 := one_mul 1

theorem scale {δ r : ℝ} {m : ℕ} (hδ : 0 < δ) (hm : 0 < m) (h1 : δ ≤ r) (h2 : r ≤ 1) :
    ∃ k < m, δ ^ (((k : ℝ) + 1) / m) ≤ r ∧ r ≤ δ ^ ((k : ℝ) / m) := by
  classical
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hP : δ ^ ((((m - 1 : ℕ) : ℝ) + 1) / m) ≤ r := by
    have e : ((m - 1 : ℕ) : ℝ) + 1 = m := by
      have : m - 1 + 1 = m := by omega
      exact_mod_cast this
    rw [e, div_self hm0, Real.rpow_one]
    exact h1
  have hex : ∃ k : ℕ, δ ^ (((k : ℝ) + 1) / m) ≤ r := ⟨m - 1, hP⟩
  refine ⟨Nat.find hex, lt_of_le_of_lt (Nat.find_min' hex hP) (by omega), Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]
    simpa using h2
  · have h3 := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
    have e : ((Nat.find hex - 1 : ℕ) : ℝ) + 1 = (Nat.find hex : ℝ) := by
      have : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      exact_mod_cast this
    rw [e] at h3
    exact (not_le.mp h3).le

open Classical in
/-- Few grid cells at each scale, from the covers of a sticky family. -/
theorem fs_cells {δ ζ r : ℝ} {m : ℕ} (hδ : 0 < δ) (hδ1 : 2 * δ ≤ 1) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 2) (hm : 0 < m)
    (hmz : 6 / (m : ℝ) ≤ ζ) (hr : 2 * δ ≤ r) (hr1 : r ≤ 1) (T : Finset (Direction 3 × Space 3))
    (hT2 : ∀ p ∈ T, ‖p.2‖ ≤ 2)
    (hFS : ∀ k ∈ Finset.Ioo 0 m, ∃ Q : Finset (Direction 3 × Space 3),
      (Q.card : ℝ) ≤ δ ^ (-ζ) / (δ ^ ((k : ℝ) / m)) ^ 2 ∧ ∀ p ∈ T, ∃ q ∈ Q,
        {x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆
        {x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (q.2 + t • (q.1 : Space 3)) ≤ δ ^ ((k : ℝ) / m)})
    (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (hV : ∀ v ∈ V, ∃ p ∈ T, v = (p.2, (p.1 : (EuclideanSpace ℝ (Fin 3))))) :
    ((V.image fun v => ((fun i => ⌊v.2 i / (r / 2)⌋, fun i => ⌊v.1 i / (r / 2)⌋) :
      (Fin 3 → ℤ) × (Fin 3 → ℤ))).card : ℝ) * r ^ 2 ≤ 10 ^ 12 * ((2 * δ) ^ (-ζ)) ^ 10 := by
  have hr0 : 0 < r := by linarith
  have hd1 : δ ≤ 1 := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn1 : ∀ p : Direction 3 × Space 3, ‖(p.1 : Space 3)‖ = 1 := fun p => by
    simpa using p.1.2
  obtain ⟨k, hkm, k1, k2⟩ := scale hδ hm (by linarith : δ ≤ r) hr1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = δ ^ ((k : ℝ) / m) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = δ ^ (-(1 / (m : ℝ))) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = δ ^ (-ζ) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact Real.rpow_pos_of_pos hδ _
  have ha1 : 1 ≤ a := by
    rw [ha]; exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hd1 (by
      have : 0 < 1 / (m : ℝ) := by positivity
      linarith)
  have hz1 : 1 ≤ z := by
    rw [hz]; exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hd1 (by linarith)
  have hρa : ρ ≤ a * r := by
    have e : ρ = a * δ ^ (((k : ℝ) + 1) / m) := by
      rw [hρ, ha, ← Real.rpow_add hδ]
      congr 1
      ring
    rw [e]
    gcongr
  have ha6 : a ^ 6 ≤ z := by
    rw [ha, hz, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    refine Real.rpow_le_rpow_of_exponent_ge hδ hd1 ?_
    have : -(1 / (m : ℝ)) * ((6 : ℕ) : ℝ) = -(6 / m) := by push_cast; ring
    rw [this]
    linarith
  rw [← hρ] at k2
  -- a cover by few fat tubes
  obtain ⟨S, hS1, hS2⟩ : ∃ S : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))), (S.card : ℝ) * ρ ^ 2 ≤ z ∧ ∀ t ∈ V, ∃ s ∈ S,
      (‖t.1 - s.1‖ ≤ 4 * (2 * ρ) ∧ ‖t.2 - s.2‖ ≤ 4 * (2 * ρ)) ∨
      (‖t.1 - (s.1 + s.2)‖ ≤ 4 * (2 * ρ) ∧ ‖t.2 - -s.2‖ ≤ 4 * (2 * ρ)) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · have e : ρ = 1 := by rw [hρ, hk]; simp
      refine ⟨{(0, 0)}, by rw [e]; simpa using hz1, fun t ht => ⟨(0, 0), Finset.mem_singleton_self _, Or.inl ?_⟩⟩
      obtain ⟨p, hp, rfl⟩ := hV t ht
      rw [e]
      simp only [sub_zero]
      exact ⟨by linarith [hT2 p hp], by rw [hn1]; norm_num⟩
    · obtain ⟨Q, q1, q2⟩ := hFS k (Finset.mem_Ioo.mpr ⟨hk, hkm⟩)
      rw [← hρ, ← hz, le_div_iff₀ (by positivity)] at q1
      refine ⟨Q.image fun p => (p.2, (p.1 : (EuclideanSpace ℝ (Fin 3)))), ?_, fun t ht => ?_⟩
      · refine le_trans ?_ q1
        gcongr
        exact Finset.card_image_le
      · obtain ⟨p, hp, rfl⟩ := hV t ht
        obtain ⟨q, hq, hpq⟩ := q2 p hp
        rw [← hρ] at hpq
        refine ⟨_, Finset.mem_image_of_mem _ hq, near_end (t := (p.2, (p.1 : (EuclideanSpace ℝ (Fin 3))))) (s := (q.2, (q.1 : (EuclideanSpace ℝ (Fin 3))))) hδ (hn1 p) (hn1 q) ?_⟩
        intro x hx
        obtain ⟨s, s0, s1, hs⟩ := mem_tube.mp hx
        obtain ⟨s', ⟨s0', s1'⟩, hs'⟩ := hpq ⟨s, ⟨s0, s1⟩, by rw [dist_eq_norm]; exact hs.le⟩
        rw [dist_eq_norm] at hs'
        exact mem_tube.mpr ⟨s', s0', s1', by linarith⟩
  have h1 := cells_cover hr0 (q := 2 * a) (by linarith) (by linarith : 2 * ρ ≤ 2 * a * r) V S hS2
  have hzD : z ≤ 2 * (2 * δ) ^ (-ζ) := by
    rw [hz, Real.mul_rpow (by norm_num) hδ.le, ← mul_assoc]
    have : (1 : ℝ) ≤ 2 * 2 ^ (-ζ) := by
      have h2 : (2 : ℝ) ^ (-1 : ℝ) ≤ 2 ^ (-ζ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_neg_one] at h2
      linarith
    have h3 : 0 < δ ^ (-ζ) := Real.rpow_pos_of_pos hδ _
    nlinarith
  obtain ⟨w, hw⟩ : ∃ w, w = (2 * δ) ^ (-ζ) := ⟨_, rfl⟩
  rw [← hw] at hzD ⊢
  have hw1 : 1 ≤ w := by
    rw [hw]; exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) hδ1 (by linarith)
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  calc _ ≤ ((S.card : ℝ) * (2 * (19 * (2 * a)) ^ 6)) * ρ ^ 2 := by gcongr
    _ = (S.card * ρ ^ 2) * (2 * 38 ^ 6 * a ^ 6) := by ring
    _ ≤ z * (2 * 38 ^ 6 * z) := by gcongr
    _ ≤ (2 * w) * (2 * 38 ^ 6 * (2 * w)) := by gcongr
    _ = (8 * 38 ^ 6) * w ^ 2 := by ring
    _ ≤ 10 ^ 12 * w ^ 10 := by
      have : w ^ 2 ≤ w ^ 10 := pow_le_pow_right₀ hw1 (by norm_num)
      have h0 : 0 ≤ w ^ 2 := by positivity
      nlinarith

open Classical in
/-- One of the `68921` cells of directions has its share of a sum. -/
theorem cap_cells (X : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (hX1 : ∀ v ∈ X, ‖v.2‖ = 1) (f : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) → ℝ) :
    ∃ q : Fin 3 → ℤ, (∑ v ∈ X, f v) / 68921 ≤
      ∑ v ∈ X.filter (fun t => (fun i => ⌊t.2 i / ((1 / 10 : ℝ) / 2)⌋) = q), f v := by
  obtain ⟨I, hIc, hIm⟩ : ∃ I : Finset ℤ, I.card = 41 ∧ ∀ z : ℤ, -20 ≤ z → z ≤ 20 → z ∈ I :=
    ⟨Finset.Icc (-20) 20, by rw [Int.card_Icc]; rfl, fun z h1 h2 => Finset.mem_Icc.mpr ⟨h1, h2⟩⟩
  obtain ⟨R, hRd⟩ : ∃ R : Finset (Fin 3 → ℤ), R = Fintype.piFinset fun _ => I := ⟨_, rfl⟩
  have hkR : ∀ t ∈ X, (fun i => ⌊t.2 i / ((1 / 10 : ℝ) / 2)⌋) ∈ R := by
    intro t ht
    rw [hRd]
    rw [Fintype.mem_piFinset]
    intro i
    have g1 := PiLp.norm_apply_le t.2 i
    rw [hX1 t ht, Real.norm_eq_abs, abs_le] at g1
    refine hIm _ ?_ ?_
    · rw [Int.le_floor, le_div_iff₀ (by norm_num)]; push_cast; linarith
    · rw [← Int.lt_add_one_iff, Int.floor_lt, div_lt_iff₀ (by norm_num)]; push_cast; linarith
  have hRc : (R.card : ℝ) = 68921 := by
    rw [hRd, Fintype.card_piFinset, Fin.prod_univ_three, hIc]
    norm_num
  have hRn : R.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    rw [h, Finset.card_empty] at hRc
    norm_num at hRc
  obtain ⟨q, _, hq⟩ : ∃ q ∈ R, (∑ v ∈ X, f v) / 68921 ≤
      ∑ v ∈ X.filter (fun t => (fun i => ⌊t.2 i / ((1 / 10 : ℝ) / 2)⌋) = q), f v := by
    refine Finset.exists_le_of_sum_le hRn ?_
    rw [Finset.sum_fiberwise_of_maps_to hkR, Finset.sum_const, nsmul_eq_mul, hRc]
    refine le_of_eq ?_
    ring
  exact ⟨q, hq⟩

set_option maxHeartbeats 1000000 in
open Classical in
/-- One step below a critical exponent: narrow points use the narrow step, broad points the core. -/
theorem step' (C : ℝ → ℝ → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop)
    (hC2 : ∀ ζ ζ' δ V, 0 < δ → δ ≤ 1 → ζ ≤ ζ' → C ζ δ V → C ζ' δ V)
    (hC3 : ∀ ζ δ V, 0 < δ → δ ≤ 1 → C ζ δ V → δ ^ 2 * (V.card : ℝ) ≤ 10 ^ 4 * δ ^ (-ζ))
    (hC4 : ∀ ζ δ V, C ζ δ V → ∃ u : (EuclideanSpace ℝ (Fin 3)), ‖u‖ = 1 ∧ ∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3)
    (h2 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (∀ ε' : ℝ, ε < ε' → (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      True → ENNReal.ofReal (δ ^ ε' * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v))) →
      ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < ε ∧ ∀ θ : ℝ, 0 < θ → ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
        (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ((∃ n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)), Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ (1 - τ))) ∧ (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤
          δ ^ (-(σ * θ)) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) ∧ (∃ μ : ℝ, 0 < μ ∧ ∀ v ∈ V, ∀ x ∈ Y v, μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧
        ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ)) → ENNReal.ofReal (δ ^ ε₁ * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)))
    (h3 : ∀ ε : ℝ, 0 < ε → (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      True → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) → ∀ σ : ℝ, 0 < σ → σ < 1 → ∀ ε₁ : ℝ, (1 - σ) * ε < ε₁ →
      (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      (∀ x : (EuclideanSpace ℝ (Fin 3)), ∀ v ∈ V, ∀ w ∈ V, x ∈ Y v → x ∈ Y w → ‖v.2 - w.2‖ ≤ 2 * δ ^ σ) → ENNReal.ofReal (δ ^ ε₁ * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)))
    (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hall : ∀ ε' : ℝ, ε < ε' → (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ENNReal.ofReal (δ ^ ε' * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v))) :
    ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < ε ∧ ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      Measurable n → (∀ x, ‖n x‖ = 1) → (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ (1 - τ)) →
      ENNReal.ofReal (δ ^ ε'' * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) := by
  obtain ⟨σ, hσ, hσ1, ε₁, hε₁, hε₁ε, h2'⟩ := h2 ε hε hε2 (fun ε' hε' => by
    obtain ⟨ζ, hζ, η, hη, d, hd, G⟩ := hall ε' hε'
    exact ⟨ζ, hζ, η, hη, d, hd, fun δ hδ hlt V Y e1 e2 e3 _ =>
      G δ hδ hlt V Y e1 e2 e3⟩)
  have hεp : ε < ε * (1 + σ / 8) := by nlinarith
  obtain ⟨ζ₃, hζ₃, η₃, hη₃, d₃, hd₃, G3⟩ := h3 (ε * (1 + σ / 8)) (by positivity) (by
    obtain ⟨ζ, hζ, η, hη, d, hd, G⟩ := hall _ hεp
    exact ⟨ζ, hζ, η, hη, d, hd, fun δ hδ hlt V Y e1 e2 e3 _ =>
      G δ hδ hlt V Y e1 e2 e3⟩) (σ / 2) (by linarith) (by linarith)
    ((1 - σ / 4) * ε) (by
      have : 0 < σ * ε := by positivity
      have : 0 < σ * σ * ε := by positivity
      nlinarith)
  have hα0 : 0 < σ / 2 * (η₃ / 4) := by positivity
  obtain ⟨τ, hτ, hτ1, h2''⟩ := h2' (η₃ / 4) (by linarith)
  obtain ⟨ζ₄, hζ₄, η₄, hη₄, d₄, hd₄, G4⟩ :=
    regular C hC2 hC3 hC4 ε₁ (1 - τ) (η₃ / 4) (σ * (η₃ / 4)) h2''
  refine ⟨max ε₁ ((1 - σ / 4) * ε), lt_max_of_lt_left hε₁, max_lt hε₁ε (by nlinarith [mul_pos hσ hε]), τ, hτ, hτ1, ?_⟩
  obtain ⟨d₅, hd₅, G5⟩ := small_pow (c := η₄ / 2) (K := 2) (by linarith) (by norm_num)
  obtain ⟨d₆, hd₆, G6⟩ := small_pow (c := η₃ / 4) (K := 2) (by linarith) (by norm_num)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (η₃ / 4) (η₄ / 2) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]; exact lt_min (by linarith) (by linarith)
  have hηa : η ≤ η₃ / 4 := by rw [hη]; exact min_le_left _ _
  have hηb : η ≤ η₄ / 2 := by rw [hη]; exact min_le_right _ _
  clear hη
  refine ⟨min ζ₃ ζ₄, lt_min hζ₃ hζ₄, η, hη0, min (min d₃ d₄) (min 1 (min d₅ d₆)),
    lt_min (lt_min hd₃ hd₄) (lt_min one_pos (lt_min hd₅ hd₆)), ?_⟩
  intro δ hδ hlt V Y n hCV hY hM hn hn1 hpl
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hl3, hl4⟩, hl1, hl5, hl6⟩ := hlt
  have hδ1 : δ ≤ 1 := hl1.le
  obtain ⟨u, hu, hV⟩ := hC4 _ _ _ hCV
  obtain ⟨hf, hUf⟩ := fin_facts hδ hδ1 (fun v hv => (hV v hv).1) hY
  have hm : ∀ v ∈ V, MeasurableSet (Y v) := fun v hv => (hY v hv).1
  have hN : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
  rw [mass_real hf, mass_pat V Y hm hf] at hM
  set S0 : Finset (Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) := V.powerset.filter fun P => P.Nonempty with hS0d
  let m : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ℝ := fun P => volume.real {x | Classical.choose pat_ex V Y x = P}
  have hm0 : ∀ P, 0 ≤ m P := fun P => measureReal_nonneg
  let B : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop := fun P => ∀ (w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
    ((P.filter fun v => ‖v.2 - w‖ ≤ ρ).card : ℝ) ≤ δ ^ (-(σ / 2 * (η₃ / 4))) * ρ ^ (η₃ / 4) * (P.card : ℝ)
  have hex : ∀ P : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))), ∃ (w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), ¬ B P → δ ≤ ρ ∧ ρ ≤ 1 ∧
      δ ^ (-(σ / 2 * (η₃ / 4))) * ρ ^ (η₃ / 4) * (P.card : ℝ) < ((P.filter fun v => ‖v.2 - w‖ ≤ ρ).card : ℝ) := by
    intro P
    by_cases hP : B P
    · exact ⟨0, 0, fun h => absurd hP h⟩
    · have hP' := hP
      simp only [B] at hP'
      push Not at hP'
      obtain ⟨w, ρ, h1, h2, h3⟩ := hP'
      exact ⟨w, ρ, fun _ => ⟨h1, h2, h3⟩⟩
  choose q r hqr using hex
  have hr12 : ∀ P, ¬ B P → r P ≤ δ ^ (σ / 2) := by
    intro P hP
    obtain ⟨g1, g2, g3⟩ := hqr P hP
    have g4 : ((P.filter fun v => ‖v.2 - q P‖ ≤ r P).card : ℝ) ≤ P.card := by
      exact_mod_cast Finset.card_filter_le _ _
    have hP0 : (0 : ℝ) < P.card := by
      rcases (Nat.cast_nonneg (α := ℝ) P.card).eq_or_lt with h | h
      · rw [← h] at g3 g4
        linarith
      · exact h
    have g5 : δ ^ (-(σ / 2 * (η₃ / 4))) * r P ^ (η₃ / 4) < 1 := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.mp hcon) hP0.le
      linarith
    rw [Real.rpow_neg hδ.le, inv_mul_lt_iff₀ (Real.rpow_pos_of_pos hδ _), mul_one] at g5
    have g6 : δ ^ (σ / 2 * (η₃ / 4)) = (δ ^ (σ / 2)) ^ (η₃ / 4) := by
      rw [← Real.rpow_mul hδ.le]
    rw [g6] at g5
    exact ((Real.rpow_lt_rpow_iff (hδ.le.trans g1) (Real.rpow_nonneg hδ.le _)
      (by linarith)).mp g5).le
  have hshare : ∀ P, ¬ B P → δ ^ (η₃ / 4) * (P.card : ℝ) ≤
      ((P.filter fun v => ‖v.2 - q P‖ ≤ r P).card : ℝ) := by
    intro P hP
    obtain ⟨g1, g2, g3⟩ := hqr P hP
    refine le_trans ?_ g3.le
    have k1 : δ ^ (η₃ / 4) ≤ r P ^ (η₃ / 4) := Real.rpow_le_rpow hδ.le g1 (by linarith)
    have k2 : 1 ≤ δ ^ (-(σ / 2 * (η₃ / 4))) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
    have k3 : δ ^ (η₃ / 4) ≤ δ ^ (-(σ / 2 * (η₃ / 4))) * r P ^ (η₃ / 4) := by
      have : 0 ≤ r P ^ (η₃ / 4) := Real.rpow_nonneg (hδ.le.trans g1) _
      nlinarith
    exact mul_le_mul_of_nonneg_right k3 (Nat.cast_nonneg _)
  obtain ⟨Z, hZY, hZm, hZi, hZs⟩ := cut V Y hm hf fun _ P => B P
  obtain ⟨X, hXY, hXm, hXi, hXs⟩ := cut V Y hm hf fun v P => ¬ B P ∧ ‖v.2 - q P‖ ≤ r P
  have hZf : ∀ v ∈ V, volume (Z v) ≠ ⊤ := fun v hv => measure_ne_top_of_subset (hZY v) (hf v hv)
  have hXf : ∀ v ∈ V, volume (X v) ≠ ⊤ := fun v hv => measure_ne_top_of_subset (hXY v) (hf v hv)
  have hD : 0 < δ ^ (η₃ / 4) := Real.rpow_pos_of_pos hδ _
  have hD1 : δ ^ (η₃ / 4) ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by linarith)
  have hsum : δ ^ (η₃ / 4) * ∑ P ∈ S0, m P * P.card ≤
      δ ^ (η₃ / 4) * ∑ v ∈ V, volume.real (Z v) + ∑ v ∈ V, volume.real (X v) := by
    have hZs' : ∑ v ∈ V, volume.real (Z v) = ∑ P ∈ S0,
        m P * ((P.filter fun _ => B P).card : ℝ) := by
      convert hZs
    have hXs' : ∑ v ∈ V, volume.real (X v) = ∑ P ∈ S0,
        m P * ((P.filter fun v => ¬ B P ∧ ‖v.2 - q P‖ ≤ r P).card : ℝ) := by
      convert hXs
    rw [hZs', hXs', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun P _ => ?_
    by_cases hP : B P
    · have e1 : (P.filter fun _ => B P) = P := Finset.filter_true_of_mem fun _ _ => hP
      rw [e1]
      have : 0 ≤ m P * ((P.filter fun v => ¬ B P ∧ ‖v.2 - q P‖ ≤ r P).card : ℝ) :=
        mul_nonneg (hm0 P) (Nat.cast_nonneg _)
      exact le_add_of_nonneg_right this
    · have e2 : (P.filter fun v => ¬ B P ∧ ‖v.2 - q P‖ ≤ r P) = P.filter fun v => ‖v.2 - q P‖ ≤ r P := by
        simp only [hP, not_false_eq_true, true_and]
      rw [e2]
      have k1 := mul_le_mul_of_nonneg_left (hshare P hP) (hm0 P)
      have k2 : 0 ≤ δ ^ (η₃ / 4) * (m P * ((P.filter fun _ => B P).card : ℝ)) :=
        mul_nonneg hD.le (mul_nonneg (hm0 P) (Nat.cast_nonneg _))
      refine le_trans (le_of_eq ?_) (k1.trans (le_add_of_nonneg_left k2))
      ring
  have hNd : 0 ≤ (V.card : ℝ) * δ ^ 2 := by positivity
  by_cases hA : (∑ P ∈ S0, m P * P.card) / 2 ≤ ∑ v ∈ V, volume.real (Z v)
  · -- broad points carry half of the mass
    have k : δ ^ η₄ * 2 ≤ δ ^ η := by
      have e : δ ^ η₄ = δ ^ (η₄ / 2) * δ ^ (η₄ / 2) := by rw [← Real.rpow_add hδ, add_halves]
      have l : δ ^ (η₄ / 2) ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hηb
      have p : 0 < δ ^ (η₄ / 2) := Real.rpow_pos_of_pos hδ _
      have q := G5 δ hδ hl5
      rw [e]
      nlinarith
    have key := G4 δ hδ hl4 V Z n (hC2 _ _ _ _ hδ hδ1 (min_le_right _ _) hCV)
      (fun v hv => ⟨hZm v hv, (hZY v).trans (hY v hv).2⟩)
      ((mass_real hZf _).mpr (by
        refine le_trans ?_ hA
        have := mul_le_mul_of_nonneg_right k hNd
        have hM' : δ ^ η * (V.card : ℝ) * δ ^ 2 ≤ ∑ P ∈ S0, m P * P.card := hM
        linarith))
      hn hn1 (fun v hv x hx => hpl v hv x (hZY v hx))
      (by
        intro x w ρ hρ hρ1
        have hrel : δ ^ (-(σ / 2 * (η₃ / 4))) ≤ δ ^ (-(σ * (η₃ / 4))) :=
          Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by nlinarith [mul_pos hσ hη₃])
        have hrho : 0 ≤ ρ ^ (η₃ / 4) := Real.rpow_nonneg (hδ.le.trans hρ) _
        by_cases hx : ∃ v ∈ V, x ∈ Z v
        · obtain ⟨v, hv, hxv⟩ := hx
          obtain ⟨hxY, hxB⟩ := (hZi v hv x).mp hxv
          have e2 : {v | v ∈ V ∧ x ∈ Z v} = ↑(Classical.choose pat_ex V Y x) := by
            ext z
            simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_pat]
            exact ⟨fun h => ⟨h.1, hZY z h.2⟩, fun h => ⟨h.1, (hZi z h.1 x).mpr ⟨h.2, hxB⟩⟩⟩
          have e3 : {v | v ∈ V ∧ x ∈ Z v ∧ ‖v.2 - w‖ ≤ ρ} =
              ↑((Classical.choose pat_ex V Y x).filter fun v => ‖v.2 - w‖ ≤ ρ) := by
            ext z
            simp only [Set.mem_ofPred_eq, Finset.coe_filter, mem_pat]
            exact ⟨fun h => ⟨⟨h.1, hZY z h.2.1⟩, h.2.2⟩,
              fun h => ⟨h.1.1, (hZi z h.1.1 x).mpr ⟨h.1.2, hxB⟩, h.2⟩⟩
          rw [e2, e3, Set.ncard_coe_finset, Set.ncard_coe_finset]
          refine (hxB w ρ hρ hρ1).trans ?_
          gcongr
        · have e : {v | v ∈ V ∧ x ∈ Z v ∧ ‖v.2 - w‖ ≤ ρ} = ∅ :=
            Set.eq_empty_of_forall_notMem fun z hz => hx ⟨z, hz.1, hz.2.1⟩
          rw [e, Set.ncard_empty, Nat.cast_zero]
          have h1 : 0 < δ ^ (-(σ * (η₃ / 4))) := Real.rpow_pos_of_pos hδ _
          have h2 : 0 ≤ ρ ^ (η₃ / 4) := Real.rpow_nonneg (hδ.le.trans hρ) _
          positivity)
    exact bnd_mono hδ hδ1 (le_max_left _ _) hN
      (key.trans (measure_mono (Set.iUnion₂_mono fun v _ => hZY v)))
  · -- narrow points carry half of the mass
    push Not at hA
    have k : δ ^ η₃ * 2 ≤ δ ^ (η₃ / 4) * δ ^ η := by
      have e : δ ^ η₃ ≤ δ ^ (η₃ / 4) * δ ^ η * δ ^ (η₃ / 4) := by
        rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
        exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      have p : 0 < δ ^ (η₃ / 4) * δ ^ η := mul_pos hD (Real.rpow_pos_of_pos hδ _)
      have q := G6 δ hδ hl6
      nlinarith
    have key := G3 δ hδ hl3 V X (hC2 _ _ _ _ hδ hδ1 (min_le_left _ _) hCV)
      (fun v hv => ⟨hXm v hv, (hXY v).trans (hY v hv).2⟩)
      ((mass_real hXf _).mpr (by
        have := mul_le_mul_of_nonneg_right k hNd
        have hM' : δ ^ η * (V.card : ℝ) * δ ^ 2 ≤ ∑ P ∈ S0, m P * P.card := hM
        have k5 := mul_le_mul_of_nonneg_left hM' hD.le
        have k6 := mul_le_mul_of_nonneg_left hA.le hD.le
        linarith))
      (by
        intro x v hv w hw hxv hxw
        obtain ⟨_, hB, h5⟩ := (hXi v hv x).mp hxv
        obtain ⟨_, _, h6⟩ := (hXi w hw x).mp hxw
        have h7 := hr12 _ hB
        have h8 := norm_sub_le_norm_sub_add_norm_sub v.2 (q (Classical.choose pat_ex V Y x)) w.2
        rw [norm_sub_rev (q (Classical.choose pat_ex V Y x)) w.2] at h8
        linarith)
    exact bnd_mono hδ hδ1 (le_max_right _ _) hN
      (key.trans (measure_mono (Set.iUnion₂_mono fun v _ => hXY v)))

open Classical in
/-- The Wolff range for the class with base points in the ball of radius `3`: one of `343` pieces is
translated to the ball of radius `2`. -/
theorem wolff (h4 : H2) (ε : ℝ) (hε : 1 / 2 < ε) :
    (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), (fun ζ δ V =>
    ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
      (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ)
          * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
      ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) := by
  obtain ⟨η₀, hη₀, d₀, hd₀, G⟩ := h4 ((ε + 1 / 2) / 2) (by linarith)
  obtain ⟨d₁, hd₁, G1⟩ := small_pow (c := η₀ / 2) (K := 343) (by linarith) (by norm_num)
  obtain ⟨d₂, hd₂, G2⟩ := small_pow (c := (ε - 1 / 2) / 4) (K := 27440) (by linarith) (by norm_num)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (η₀ / 2) ((ε - 1 / 2) / 4) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]; exact lt_min (by linarith) (by linarith)
  have hηa : η ≤ η₀ / 2 := by rw [hη]; exact min_le_left _ _
  have hηb : η ≤ (ε - 1 / 2) / 4 := by rw [hη]; exact min_le_right _ _
  clear hη
  refine ⟨η₀, hη₀, η, hη0, min (min d₀ 1) (min d₁ d₂),
    lt_min (lt_min hd₀ one_pos) (lt_min hd₁ hd₂), ?_⟩
  rintro δ hδ hlt V Y ⟨u, c, hu, hV, hKT, _, _, _⟩ hY hM
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hl0, hl1⟩, hl2, hl3⟩ := hlt
  have hδ1 : δ ≤ 1 := hl1.le
  obtain ⟨hf, hUf⟩ := fin_facts hδ hδ1 (fun v hv => (hV v hv).1) hY
  rw [mass_real hf] at hM
  have hE : 0 < δ ^ η := Real.rpow_pos_of_pos hδ _
  have hd2 : 0 < δ ^ 2 := by positivity
  rcases V.eq_empty_or_nonempty with rfl | hVne
  · simp
  have hNp : (0 : ℝ) < V.card := by exact_mod_cast hVne.card_pos
  -- the pieces
  let k : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → (Fin 3 → ℤ) := fun t i => ⌊t.1 i / (2 / 2 : ℝ)⌋
  obtain ⟨q, hq⟩ : ∃ q, (∑ v ∈ V, volume.real (Y v)) / 343 ≤
      ∑ v ∈ V.filter (fun t => k t = q), volume.real (Y v) := by
    let R : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-3) 3
    have hkR : ∀ t ∈ V, k t ∈ R := by
      intro t ht
      refine Fintype.mem_piFinset.mpr fun i => ?_
      have g := (hV t ht).2.2
      rw [mem_closedBall_zero_iff] at g
      have g1 := (PiLp.norm_apply_le t.1 i).trans g
      rw [Real.norm_eq_abs, abs_le] at g1
      rw [Finset.mem_Icc]
      simp only [k, div_self (two_ne_zero' ℝ), div_one]
      constructor
      · rw [Int.le_floor]; push_cast; linarith
      · rw [← Int.lt_add_one_iff, Int.floor_lt]; push_cast; linarith
    have hRc : R.card = 343 := by simp [R]
    obtain ⟨q, _, hq⟩ : ∃ q ∈ R, (∑ v ∈ V, volume.real (Y v)) / 343 ≤
        ∑ v ∈ V.filter (fun t => k t = q), volume.real (Y v) := by
      refine Finset.exists_le_of_sum_le (Finset.card_pos.mp (by rw [hRc]; norm_num)) ?_
      rw [Finset.sum_fiberwise_of_maps_to hkR, Finset.sum_const, hRc, nsmul_eq_mul]
      refine le_of_eq ?_
      push_cast
      ring
    exact ⟨q, hq⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))), T = V.filter fun t => k t = q := ⟨_, rfl⟩
  rw [← hT] at hq
  have hTV : ∀ t ∈ T, t ∈ V := fun t ht => by rw [hT] at ht; exact (Finset.mem_filter.mp ht).1
  have hTq : ∀ t ∈ T, k t = q := fun t ht => by rw [hT] at ht; exact (Finset.mem_filter.mp ht).2
  have hq1 : δ ^ η * (V.card : ℝ) * δ ^ 2 / 343 ≤ ∑ v ∈ T, volume.real (Y v) := by linarith
  have hTne : T.Nonempty := by
    rcases T.eq_empty_or_nonempty with h | h
    · rw [h, Finset.sum_empty] at hq1
      have : 0 < δ ^ η * (V.card : ℝ) * δ ^ 2 / 343 := by positivity
      linarith
    · exact h
  obtain ⟨t₀, ht₀⟩ := hTne
  have hTN : (T.card : ℝ) ≤ V.card := by
    exact_mod_cast Finset.card_le_card fun t ht => hTV t ht
  have hup : ∑ v ∈ T, volume.real (Y v) ≤ T.card * (80 * δ ^ 2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v hv => ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((measure_mono (hY v (hTV v hv)).2).trans (tube_vol v.1 v.2 (hV v (hTV v hv)).1 hδ hδ1))
  -- the translation
  obtain ⟨a, ha⟩ : ∃ a, a = t₀.1 := ⟨_, rfl⟩
  have hnear : ∀ t ∈ T, ‖t.1 - a‖ ≤ 2 := by
    intro t ht
    rw [ha]
    exact near_of_floor two_pos fun i => congrFun ((hTq t₀ ht₀).trans (hTq t ht).symm) i
  let g : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) := fun t => (t.1 - a, t.2)
  let g' : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) := fun t => (t.1 + a, t.2)
  have hgg : ∀ t, g' (g t) = t := fun t => by simp [g, g']
  have hinj : Function.Injective g := fun s t h => by rw [← hgg s, ← hgg t, h]
  have htub : ∀ (t : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (x : (EuclideanSpace ℝ (Fin 3))), x ∈ thickening δ (affineSegment ℝ (g t).1 ((g t).1 + (g t).2)) ↔
      x + a ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)) := by
    intro t x
    rw [mem_tube, mem_tube]
    have e : ∀ s : ℝ, x - ((g t).1 + s • (g t).2) = x + a - (t.1 + s • t.2) := fun s => by
      simp only [g]; abel
    simp only [e]
  let Z : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3)) := fun t => (fun x => x + a) ⁻¹' Y (g' t)
  have hZg : ∀ t, Z (g t) = (fun x => x + a) ⁻¹' Y t := fun t => by simp only [Z, hgg]
  have hvol : ∀ t, volume (Z (g t)) = volume (Y t) := fun t => by
    rw [hZg, measure_preimage_add_right]
  have key := G δ hδ hl0 u (T.image g) Z hu
    (by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨g1, g2, _⟩ := hV t (hTV t ht)
      exact ⟨g1, g2, mem_closedBall_zero_iff.mpr (hnear t ht)⟩)
    (by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨g1, g2⟩ := hY t (hTV t ht)
      rw [hZg]
      exact ⟨(measurable_add_const a) g1, fun x hx => (htub t x).mpr (g2 hx)⟩)
    (by
      intro p K h1 h2
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hKT (p + a) K h1 h2)
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hd2.le
      refine Set.ncard_le_ncard_of_injOn g' ?_ ?_ (V.finite_toSet.subset fun t ht => ht.1)
      · rintro s ⟨hs, hs2⟩
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
        rw [hgg]
        refine ⟨hTV t ht, fun x hx => ?_⟩
        have := hs2 (x - a) ((htub t _).mpr (by rwa [sub_add_cancel]))
        rwa [sub_sub, add_comm a p] at this
      · intro s _ t _ h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        exact Prod.ext (add_right_cancel h1) h2)
    (by
      rw [Finset.sum_image hinj.injOn, Finset.card_image_of_injective _ hinj,
        Finset.sum_congr rfl fun t _ => hvol t, mass_real fun v hv => hf v (hTV v hv)]
      refine le_trans ?_ hq1
      have e : δ ^ η₀ = δ ^ (η₀ / 2) * δ ^ (η₀ / 2) := by rw [← Real.rpow_add hδ, add_halves]
      have l : δ ^ (η₀ / 2) ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hηa
      have p : 0 < δ ^ (η₀ / 2) := Real.rpow_pos_of_pos hδ _
      have q := G1 δ hδ hl2
      have r : δ ^ η₀ ≤ δ ^ η / 343 := by rw [e]; nlinarith
      calc δ ^ η₀ * (T.card : ℝ) * δ ^ 2 ≤ (δ ^ η / 343) * V.card * δ ^ 2 := by gcongr
        _ = _ := by ring)
  have hU : volume (⋃ s ∈ T.image g, Z s) ≤ volume (⋃ v ∈ V, Y v) := by
    rw [← measure_preimage_add_right volume a (⋃ v ∈ V, Y v)]
    refine measure_mono fun x hx => ?_
    obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    rw [hZg] at hx
    exact Set.mem_iUnion₂.mpr ⟨t, hTV t ht, hx⟩
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (key.trans hU)
  rw [Finset.card_image_of_injective _ hinj]
  refine mul_le_mul_of_nonneg_right ?_ hd2.le
  have hc : δ ^ η * (V.card : ℝ) ≤ 27440 * T.card := by
    refine le_of_mul_le_mul_right ?_ hd2
    linarith
  have e : δ ^ ε ≤ δ ^ ((ε + 1 / 2) / 2) * δ ^ ((ε - 1 / 2) / 4) * δ ^ η := by
    rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have q := G2 δ hδ hl3
  have p1 : 0 < δ ^ ((ε + 1 / 2) / 2) := Real.rpow_pos_of_pos hδ _
  have p2 : 0 < δ ^ ((ε - 1 / 2) / 4) := Real.rpow_pos_of_pos hδ _
  calc δ ^ ε * (V.card : ℝ)
      ≤ (δ ^ ((ε + 1 / 2) / 2) * δ ^ ((ε - 1 / 2) / 4) * δ ^ η) * V.card := by gcongr
    _ = δ ^ ((ε + 1 / 2) / 2) * δ ^ ((ε - 1 / 2) / 4) * (δ ^ η * V.card) := by ring
    _ ≤ δ ^ ((ε + 1 / 2) / 2) * δ ^ ((ε - 1 / 2) / 4) * (27440 * T.card) := by gcongr
    _ = δ ^ ((ε + 1 / 2) / 2) * T.card * (δ ^ ((ε - 1 / 2) / 4) * 27440) := by ring
    _ ≤ δ ^ ((ε + 1 / 2) / 2) * T.card * 1 := by gcongr
    _ = _ := mul_one _


set_option maxHeartbeats 2000000 in
open Classical in
/-- From the estimate for tree-like convex families with a plane field to the strictly plany sticky estimate. -/
theorem out (ε₁ τ : ℝ) (hε₁ : 0 < ε₁) (hτ1 : τ < 1) (hτ : 0 < τ)
    (G : ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))), (fun ζ δ V =>
    ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
      (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ)
          * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
      ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      Measurable n → (∀ x, ‖n x‖ = 1) → (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ (1 - τ)) →
      ENNReal.ofReal (δ ^ ε₁ * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v))
    (ε₂ : ℝ) (hε₂ : ε₁ < ε₂) :
    ∃ m : ℕ, m ≥ 2 ∧ ∃ σ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3)),
      (MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧
        (∀ p ∈ T, ∀ q ∈ T, p ≠ q → δ ≤ dist (p.1 : Space 3) (q.1 : Space 3) ∨ δ ≤ dist p.2 q.2) ∧
        (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2 ∧
        (∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a b c, 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
          (∀ p ∈ T', ({x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}) ⊆ (fun z => U z + x₀) '' {z | z 0 ∈ Set.Icc 0 a ∧ z 1 ∈ Set.Icc 0 b ∧ z 2 ∈ Set.Icc 0 c}) →
          (T'.card : ℝ) ≤ δ ^ (-η) * (a * b * c) * T.card) ∧
        (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (({x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}) ∩ V))) →
      (∀ k ∈ Finset.Ioo 0 m, ∃ Q : Finset (Direction 3 × Space 3),
        (Q.card : ℝ) ≤ δ ^ (-σ) / (δ ^ ((k : ℝ) / m)) ^ 2 ∧ ∀ p ∈ T, ∃ q ∈ Q, ({x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}) ⊆ ({x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (q.2 + t • (q.1 : Space 3)) ≤ δ ^ ((k : ℝ) / m)})) →
      (∃ n : Space 3 → Direction 3, Measurable n ∧
        ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2)) ≤ ∫⁻ x in V, ∑ p ∈ T,
          if |(inner ℝ (p.1 : Space 3) (n x : Space 3) : ℝ)| ≤ δ ^ (1 - η) then ({x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}).indicator (1 : Space 3 → ENNReal) x else 0) →
      ENNReal.ofReal (C * δ ^ ε₂) ≤ volume V := by
  obtain ⟨ζ₀, hζ₀, η₀, hη₀, d₀, hd₀, G⟩ := G
  obtain ⟨ζ, hζd⟩ : ∃ ζ, ζ = min (min (ζ₀ / 40) (η₀ / 4)) (min (ε₂ - ε₁) (1 / 10)) := ⟨_, rfl⟩
  have hζ : 0 < ζ := by
    rw [hζd]; exact lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by norm_num))
  have hζa : 40 * ζ ≤ ζ₀ := by
    have : ζ ≤ ζ₀ / 40 := by rw [hζd]; exact (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hζb : 4 * ζ ≤ η₀ := by
    have : ζ ≤ η₀ / 4 := by rw [hζd]; exact (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hζc : ε₁ + ζ ≤ ε₂ := by
    have : ζ ≤ ε₂ - ε₁ := by rw [hζd]; exact (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hζe : ζ ≤ 1 / 10 := by rw [hζd]; exact (min_le_right _ _).trans (min_le_right _ _)
  clear hζd
  obtain ⟨η, hηd⟩ : ∃ η, η = min (ζ / 8) τ := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηd]; exact lt_min (by linarith) hτ
  have hηa : 8 * η ≤ ζ := by
    have : η ≤ ζ / 8 := by rw [hηd]; exact min_le_left _ _
    linarith
  have hηb : η ≤ τ := by rw [hηd]; exact min_le_right _ _
  clear hηd
  obtain ⟨m, hm⟩ := exists_nat_gt (6 / ζ)
  have hm60 : (60 : ℝ) ≤ 6 / ζ := by rw [le_div_iff₀ hζ]; linarith
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hm0 : (0 : ℝ) < m := by linarith
  have hmz : 6 / (m : ℝ) ≤ ζ := by
    rw [div_lt_iff₀ hζ] at hm
    rw [div_le_iff₀ hm0]
    linarith
  obtain ⟨d₁, hd₁, hd₁1, G1⟩ := log_absorb (ζ₀ / 4) (by linarith)
  obtain ⟨d₂, hd₂, G2⟩ := small_pow (c := ζ₀ / 4) (K := 160 * 10 ^ 12) (by linarith) (by norm_num)
  obtain ⟨d₃, hd₃, G3⟩ := small_pow (c := η) (K := 10 ^ 15) hη (by norm_num)
  obtain ⟨d, hdd⟩ : ∃ d, d = min (min d₀ d₁) (min d₂ d₃) := ⟨_, rfl⟩
  have hd : 0 < d := by rw [hdd]; exact lt_min (lt_min hd₀ hd₁) (lt_min hd₂ hd₃)
  have hda : d ≤ d₀ := by rw [hdd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hdb : d ≤ d₁ := by rw [hdd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hdc : d ≤ d₂ := by rw [hdd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hde : d ≤ d₃ := by rw [hdd]; exact (min_le_right _ _).trans (min_le_right _ _)
  clear hdd
  refine ⟨m, hm2, ζ, hζ, η, hη, d / 4, by positivity, 1 / 2, by norm_num, ?_⟩
  rintro δ hδ hδle T V ⟨hVm, ⟨p₀, hp₀⟩, hT2, _, hcard, hbox, _⟩ hFS ⟨n, hn, hSP⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * δ := ⟨_, rfl⟩
  have hD0 : 0 < D := by linarith
  have hDd : D < d := by linarith
  have hD1 : D ≤ 1 := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  have g1 := G1 D hD0 (by linarith)
  have g2 := G2 D hD0 (by linarith)
  have g3 := G3 D hD0 (by linarith)
  have hn1 : ∀ p : Direction 3 × Space 3, ‖(p.1 : Space 3)‖ = 1 := fun p => by simpa using p.1.2
  -- powers
  obtain ⟨E, hE⟩ : ∃ E, E = D ^ η := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = D ^ ζ := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.rpow_pos_of_pos hD0 _
  have hZ0 : 0 < Z := by rw [hZ]; exact Real.rpow_pos_of_pos hD0 _
  rw [← hE] at g3
  have hEs : E ≤ 1 / 10 ^ 15 := by rw [le_div_iff₀ (by norm_num)]; exact g3
  have hZE : Z ≤ E ^ 3 := by
    rw [hZ, hE, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]
    exact Real.rpow_le_rpow_of_exponent_ge hD0 hD1 (by push_cast; linarith)
  have hEδ : E ≤ 2 * δ ^ η := by
    rw [hE, hD, Real.mul_rpow (by norm_num) hδ.le]
    have h2 : (2 : ℝ) ^ η ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (by linarith : η ≤ 1)
      rwa [Real.rpow_one] at this
    have := Real.rpow_pos_of_pos hδ η
    nlinarith
  have hFδ : δ ^ (-η) * E ≤ 2 := by
    rw [Real.rpow_neg hδ.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hδ _)]
    linarith
  have hF0 : 0 < δ ^ (-η) := Real.rpow_pos_of_pos hδ _
  obtain ⟨F, hF⟩ : ∃ F, F = δ ^ (-η) := ⟨_, rfl⟩
  rw [← hF] at hcard hFδ hF0
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = T.card := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Finset.card_pos.mpr ⟨p₀, hp₀⟩
  rw [← hN] at hcard
  have hNup : N * D ^ 2 ≤ 4 * F := by
    rw [le_div_iff₀ (by positivity)] at hcard
    rw [hD]
    linarith
  have hbox' : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a b c : ℝ), 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
      (∀ p ∈ T', {x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆
        (fun z => U z + x₀) '' {z | z 0 ∈ Set.Icc 0 a ∧ z 1 ∈ Set.Icc 0 b ∧ z 2 ∈ Set.Icc 0 c}) →
      (T'.card : ℝ) ≤ (F * N) * (a * b * c) := by
    intro U x₀ a b c ha hb hc T' h1 h2
    refine (hbox U x₀ a b c ha hb hc T' h1 h2).trans (le_of_eq ?_)
    rw [hF, hN]
    ring
  have hKT := fun q K hK hs S hST hS => kt_of_box hδ hδ1 (by positivity : 0 ≤ F * N) T hT2 hbox' q K hK hs S hST hS
  rw [← hD] at hKT
  -- the family is almost full
  have hlow : 1 ≤ 368640 * (F * (N * D ^ 2)) := by
    obtain ⟨s1, s2, s3⟩ := slab (p₀.1 : (EuclideanSpace ℝ (Fin 3))) (hn1 p₀) hD0 hD1
    have h1 := hKT (p₀.2 + (1 / 2 : ℝ) • (p₀.1 : (EuclideanSpace ℝ (Fin 3)))) _ s1 s2 {p₀} (Finset.singleton_subset_iff.mpr hp₀) (by
      intro p hp x hx
      rw [Finset.mem_singleton] at hp
      subst hp
      obtain ⟨t, t0, t1, ht⟩ := mem_tube.mp hx
      refine mem_tube.mpr ⟨t, t0, t1, ?_⟩
      have e : x - (p.2 + (1 / 2 : ℝ) • (p.1 : (EuclideanSpace ℝ (Fin 3)))) - (-(1 / 2 : ℝ) • (p.1 : (EuclideanSpace ℝ (Fin 3))) + t • (p.1 : (EuclideanSpace ℝ (Fin 3)))) = x - (p.2 + t • (p.1 : (EuclideanSpace ℝ (Fin 3)))) := by module
      rw [e]
      exact ht)
    have h2 := h1.trans (mul_le_mul_right s3 _)
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    rw [Finset.card_singleton, Nat.cast_one] at h2
    linarith
  have hlow' : E ≤ 737280 * (N * D ^ 2) := by
    have h0 : 0 < N * D ^ 2 := by positivity
    calc E = E * 1 := (mul_one _).symm
      _ ≤ E * (368640 * (F * (N * D ^ 2))) := by gcongr
      _ = 368640 * (N * D ^ 2) * (F * E) := by ring
      _ ≤ 368640 * (N * D ^ 2) * 2 := by gcongr
      _ = _ := by ring
  -- the family as pairs (base, direction), and the shadings
  let g : Direction 3 × Space 3 → (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) := fun p => (p.2, (p.1 : (EuclideanSpace ℝ (Fin 3))))
  have hginj : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext h2) h1
  let Y : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)) := fun t => ({x : (EuclideanSpace ℝ (Fin 3)) | ∃ s ∈ Set.Icc (0 : ℝ) 1, dist x (t.1 + s • t.2) ≤ δ} ∩
    {x : (EuclideanSpace ℝ (Fin 3)) | |(inner ℝ t.2 (n x : (EuclideanSpace ℝ (Fin 3))) : ℝ)| ≤ δ ^ (1 - η)}) ∩ V
  have hAm : ∀ p : Direction 3 × Space 3, MeasurableSet ({x : (EuclideanSpace ℝ (Fin 3)) | ∃ s ∈ Set.Icc (0 : ℝ) 1, dist x (p.2 + s • (p.1 : (EuclideanSpace ℝ (Fin 3)))) ≤ δ} ∩
      {x : (EuclideanSpace ℝ (Fin 3)) | |(inner ℝ (p.1 : (EuclideanSpace ℝ (Fin 3))) (n x : (EuclideanSpace ℝ (Fin 3))) : ℝ)| ≤ δ ^ (1 - η)}) := by
    intro p
    refine (meas_tb δ p).inter ?_
    have h1 : Measurable fun x : (EuclideanSpace ℝ (Fin 3)) => |(inner ℝ (p.1 : (EuclideanSpace ℝ (Fin 3))) (n x : (EuclideanSpace ℝ (Fin 3))) : ℝ)| := by
      have h2 : Continuous fun y : (EuclideanSpace ℝ (Fin 3)) => |(inner ℝ (p.1 : (EuclideanSpace ℝ (Fin 3))) y : ℝ)| := by fun_prop
      exact h2.measurable.comp (measurable_subtype_coe.comp hn)
    exact measurableSet_le h1 measurable_const
  have hYm : ∀ p, MeasurableSet (Y (g p)) := fun p => (hAm p).inter hVm
  have hYs : ∀ t, Y t ⊆ thickening D (affineSegment ℝ t.1 (t.1 + t.2)) := by
    rintro t x ⟨⟨⟨s, ⟨s0, s1⟩, hs⟩, _⟩, _⟩
    rw [dist_eq_norm] at hs
    exact mem_tube.mpr ⟨s, s0, s1, by linarith⟩
  obtain ⟨X, hX⟩ : ∃ X : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))), X = T.image g := ⟨_, rfl⟩
  have hXT : ∀ t ∈ X, ∃ p ∈ T, t = g p := fun t ht => by
    rw [hX] at ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨p, hp, rfl⟩
  have hXY : ∀ v ∈ X, MeasurableSet (Y v) ∧ Y v ⊆ thickening D (affineSegment ℝ v.1 (v.1 + v.2)) := by
    intro v hv
    obtain ⟨p, _, rfl⟩ := hXT v hv
    exact ⟨hYm p, hYs _⟩
  have hX1 : ∀ v ∈ X, ‖v.2‖ = 1 := by
    intro v hv
    obtain ⟨p, _, rfl⟩ := hXT v hv
    exact hn1 p
  have hXcard : (X.card : ℝ) = N := by rw [hX, Finset.card_image_of_injective _ hginj, hN]
  obtain ⟨hf, _⟩ := fin_facts hD0 hD1 hX1 hXY
  have hup : ∀ v ∈ X, volume.real (Y v) ≤ 80 * D ^ 2 := fun v hv => ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((measure_mono (hYs v)).trans (tube_vol v.1 v.2 (hX1 v hv) hD0 hD1))
  have hmass : E * N * D ^ 2 / 8 ≤ ∑ v ∈ X, volume.real (Y v) := by
    have e1 : (∫⁻ x in V, ∑ p ∈ T, if |(inner ℝ (p.1 : Space 3) (n x : Space 3) : ℝ)| ≤ δ ^ (1 - η) then
        ({x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}).indicator (1 : Space 3 → ENNReal) x else 0) =
        ∑ p ∈ T, volume (Y (g p)) := by
      have e2 : ∀ x : (EuclideanSpace ℝ (Fin 3)), (∑ p ∈ T, if |(inner ℝ (p.1 : Space 3) (n x : Space 3) : ℝ)| ≤ δ ^ (1 - η) then
        ({x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}).indicator (1 : Space 3 → ENNReal) x else 0) =
        ∑ p ∈ T, ({x : (EuclideanSpace ℝ (Fin 3)) | ∃ s ∈ Set.Icc (0 : ℝ) 1, dist x (p.2 + s • (p.1 : (EuclideanSpace ℝ (Fin 3)))) ≤ δ} ∩
          {x : (EuclideanSpace ℝ (Fin 3)) | |(inner ℝ (p.1 : (EuclideanSpace ℝ (Fin 3))) (n x : (EuclideanSpace ℝ (Fin 3))) : ℝ)| ≤ δ ^ (1 - η)}).indicator (1 : (EuclideanSpace ℝ (Fin 3)) → ENNReal) x := by
        intro x
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h1 : |(inner ℝ (p.1 : Space 3) (n x : Space 3) : ℝ)| ≤ δ ^ (1 - η)
        · rw [if_pos h1, Set.indicator_apply, Set.indicator_apply]
          refine if_congr ?_ rfl rfl
          exact ⟨fun h => ⟨h, h1⟩, fun h => h.1⟩
        · rw [if_neg h1, Set.indicator_of_notMem]
          exact fun h => h1 h.2
      simp_rw [e2]
      rw [lintegral_finsetSum T fun p _ => measurable_one.indicator (hAm p)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [lintegral_indicator_one (hAm p), Measure.restrict_apply (hAm p)]
    rw [e1, ← hN] at hSP
    have e3 : ∑ p ∈ T, volume (Y (g p)) = ∑ v ∈ X, volume (Y v) := by
      rw [hX, Finset.sum_image hginj.injOn]
    rw [e3, mass_real hf] at hSP
    refine le_trans ?_ hSP
    have h1 : E * (N * δ ^ 2) ≤ 2 * δ ^ η * (N * δ ^ 2) := by gcongr
    rw [hD]
    linarith
  -- one cap of directions
  let k : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → (Fin 3 → ℤ) := fun t i => ⌊t.2 i / ((1 / 10 : ℝ) / 2)⌋
  obtain ⟨q, hq⟩ : ∃ q, (∑ v ∈ X, volume.real (Y v)) / 68921 ≤
      ∑ v ∈ X.filter (fun t => k t = q), volume.real (Y v) := cap_cells X hX1 fun v => volume.real (Y v)
  obtain ⟨X1, hX1d⟩ : ∃ X1 : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))), X1 = X.filter fun t => k t = q := ⟨_, rfl⟩
  rw [← hX1d] at hq
  have hXX : ∀ t ∈ X1, t ∈ X := fun t ht => by rw [hX1d] at ht; exact (Finset.mem_filter.mp ht).1
  have hXq : ∀ t ∈ X1, k t = q := fun t ht => by rw [hX1d] at ht; exact (Finset.mem_filter.mp ht).2
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℝ, N1 = X1.card := ⟨_, rfl⟩
  have hD2 : 0 < D ^ 2 := by positivity
  have hmass1 : E * (N * D ^ 2) / 551368 ≤ ∑ v ∈ X1, volume.real (Y v) := by linarith
  have hup1 : ∑ v ∈ X1, volume.real (Y v) ≤ N1 * (80 * D ^ 2) := by
    rw [hN1, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v hv => hup v (hXX v hv)
  have hN1N : N1 ≤ N := by
    rw [hN1, ← hXcard]
    exact_mod_cast Finset.card_le_card fun t ht => hXX t ht
  have hN1D : E * (N * D ^ 2) ≤ 44109440 * (N1 * D ^ 2) := by linarith
  have hN1E : E ^ 2 ≤ 32521007923200 * (N1 * D ^ 2) := by nlinarith
  have hN1p : 0 < N1 * D ^ 2 := by
    have : 0 < E ^ 2 := by positivity
    linarith
  have hX1ne : X1.Nonempty := by
    rcases X1.eq_empty_or_nonempty with h | h
    · rw [h, Finset.card_empty, Nat.cast_zero] at hN1
      rw [hN1, zero_mul] at hN1p
      exact absurd hN1p (lt_irrefl _)
    · exact h
  have hE3 : E ^ 3 * 10 ^ 15 ≤ E ^ 2 := by
    have : 0 < E ^ 2 := by positivity
    nlinarith
  have hfull : Z ≤ N1 * D ^ 2 := by linarith
  obtain ⟨t₀, ht₀⟩ := hX1ne
  obtain ⟨A, hAX, hAc, c, t1, t2, t3⟩ := tree' hD0 hD1 hζ hζa g1 g2 X1 ⟨t₀, ht₀⟩ (by rw [← hZ, ← hN1]; exact hfull) (by
    intro j hj
    rw [hD] at hj ⊢
    exact fs_cells hδ (by linarith) hζ (by linarith) (by omega) hmz hj (pow_le_one₀ (by norm_num) (by norm_num)) T hT2 hFS X1
      (fun v hv => hXT v (hXX v hv)))
  rw [← hZ, ← hN1] at hAc
  obtain ⟨N2, hN2⟩ : ∃ N2 : ℝ, N2 = A.card := ⟨_, rfl⟩
  rw [← hN2] at hAc
  have hN20 : 0 ≤ N2 := by rw [hN2]; exact Nat.cast_nonneg _
  have hN2N : N2 ≤ N1 := by rw [hN1, hN2]; exact_mod_cast Finset.card_le_card hAX
  have hN10 : 0 < N1 := pos_of_mul_pos_left hN1p hD2.le
  have hEp : E ^ 3 ≤ E ^ 2 * (1 / 10 ^ 15) := by rw [pow_succ]; gcongr
  have hE2 : E ^ 2 ≤ E * (1 / 10 ^ 15) := by rw [pow_two]; gcongr
  have hZs : Z ≤ E * (1 / 10 ^ 30) := by linarith
  have hZs1 : Z ≤ 1 / 10 ^ 45 := by linarith
  have hN2h : N1 / 2 ≤ N2 := by nlinarith
  -- the mass of the tree part
  have hmassA : Z * (N1 * D ^ 2) / 2 ≤ ∑ v ∈ A, volume.real (Y v) := by
    have hspl := Finset.sum_sdiff (f := fun v => volume.real (Y v)) hAX
    have hcd : ((X1 \ A).card : ℝ) + N2 = N1 := by
      rw [hN1, hN2]
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hAX
    have hu : ∑ v ∈ X1 \ A, volume.real (Y v) ≤ ((X1 \ A).card : ℝ) * (80 * D ^ 2) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun v hv => hup v (hXX v (Finset.mem_sdiff.mp hv).1)
    have k1 : ((X1 \ A).card : ℝ) * (80 * D ^ 2) ≤ (Z * N1 / 160) * (80 * D ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have k2 : Z * (N1 * D ^ 2) ≤ E * (N * D ^ 2) / 551368 := by
      have k3 : N1 * D ^ 2 ≤ N * D ^ 2 := by gcongr
      calc Z * (N1 * D ^ 2) ≤ (E * (1 / 10 ^ 30)) * (N * D ^ 2) := by gcongr
        _ = E * (N * D ^ 2) * (1 / 10 ^ 30) := by ring
        _ ≤ E * (N * D ^ 2) * (1 / 551368) := by gcongr; norm_num
        _ = _ := by ring
    linarith
  have key := G D hD0 (by linarith) A Y (fun x => (n x : (EuclideanSpace ℝ (Fin 3))))
    ⟨t₀.2, c, hX1 t₀ (hXX t₀ ht₀), (by
      intro v hv
      have hv1 := hAX hv
      obtain ⟨p, hp, hvp⟩ := hXT v (hXX v hv1)
      refine ⟨hX1 v (hXX v hv1), ?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm]
        exact near_of_floor (by norm_num) fun i => congrFun ((hXq t₀ ht₀).trans (hXq v hv1).symm) i
      · rw [mem_closedBall_zero_iff, hvp]
        exact (hT2 p hp).trans (by norm_num)), (by
      intro q K h1 h2
      let S : Finset (Direction 3 × Space 3) := T.filter fun p =>
        ∀ x ∈ thickening D (affineSegment ℝ p.2 (p.2 + (p.1 : Space 3))), x - q ∈ K
      have h3 := hKT q K h1 h2 S (Finset.filter_subset _ _) (fun p hp => (Finset.mem_filter.mp hp).2)
      have h4 : ({t | t ∈ A ∧ ∀ x ∈ thickening D (affineSegment ℝ t.1 (t.1 + t.2)), x - q ∈ K}.ncard : ℝ) ≤ S.card := by
        have h5 : {t | t ∈ A ∧ ∀ x ∈ thickening D (affineSegment ℝ t.1 (t.1 + t.2)), x - q ∈ K} ⊆ ↑(S.image g) := by
          rintro t ⟨ht, ht2⟩
          obtain ⟨p, hp, rfl⟩ := hXT t (hXX t (hAX ht))
          exact Finset.mem_coe.mpr (Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨hp, ht2⟩))
        have h6 := Set.ncard_le_ncard h5 (Finset.finite_toSet _)
        rw [Set.ncard_coe_finset] at h6
        exact_mod_cast h6.trans Finset.card_image_le
      calc _ ≤ ENNReal.ofReal ((S.card : ℝ) * D ^ 2) := ENNReal.ofReal_le_ofReal (by gcongr)
        _ = ENNReal.ofReal (D ^ 2) * ENNReal.ofReal (S.card : ℝ) := by rw [mul_comm, ENNReal.ofReal_mul hD2.le]
        _ ≤ ENNReal.ofReal (D ^ 2) * (ENNReal.ofReal (4608 * (F * N)) * volume K) := by gcongr
        _ = ENNReal.ofReal (D ^ 2 * (4608 * (F * N))) * volume K := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hD2.le]
        _ ≤ _ := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have k1 : D ^ 2 * (4608 * (F * N)) ≤ 18432 * F ^ 2 := by
            calc _ = 4608 * F * (N * D ^ 2) := by ring
              _ ≤ 4608 * F * (4 * F) := by gcongr
              _ = _ := by ring
          refine k1.trans ?_
          have k2 : D ^ (-ζ₀) = (D ^ ζ₀)⁻¹ := Real.rpow_neg hD0.le _
          have k3 : D ^ ζ₀ ≤ Z := by rw [hZ]; exact Real.rpow_le_rpow_of_exponent_ge hD0 hD1 (by linarith)
          rw [k2, le_inv_comm₀ (by positivity) (Real.rpow_pos_of_pos hD0 _)]
          refine k3.trans (hZE.trans ?_)
          rw [le_inv_comm₀ (by positivity) (by positivity), ← one_div, le_div_iff₀ (by positivity)]
          have k4 : (F * E) ^ 2 ≤ 2 ^ 2 := by gcongr
          calc 18432 * F ^ 2 * E ^ 3 = 18432 * (F * E) ^ 2 * E := by ring
            _ ≤ 18432 * 2 ^ 2 * (1 / 10 ^ 15) := by gcongr
            _ ≤ 1 := by norm_num), t1, t2, t3⟩
    (fun v hv => hXY v (hXX v (hAX hv)))
    ((mass_real (fun v hv => hf v (hXX v (hAX hv))) _).mpr (by
      rw [← hN2]
      refine le_trans ?_ hmassA
      have k1 : D ^ η₀ ≤ Z * Z := by
        rw [hZ, ← Real.rpow_add hD0]
        exact Real.rpow_le_rpow_of_exponent_ge hD0 hD1 (by linarith)
      have k2 : D ^ η₀ ≤ Z / 2 := by nlinarith
      have k3 : 0 ≤ D ^ η₀ := Real.rpow_nonneg hD0.le _
      calc D ^ η₀ * N2 * D ^ 2 ≤ (Z / 2) * N1 * D ^ 2 := by gcongr
        _ = _ := by ring))
    (measurable_subtype_coe.comp hn) (fun x => by simpa using (n x).2) (by
      rintro v hv x ⟨⟨_, hx⟩, _⟩
      refine le_trans (show _ ≤ δ ^ (1 - η) from hx) ?_
      refine (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : 1 - τ ≤ 1 - η)).trans ?_
      exact Real.rpow_le_rpow hδ.le (by linarith) (by linarith))
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (key.trans (measure_mono (Set.iUnion₂_subset fun v _ x hx => hx.2)))
  rw [← hN2]
  have l1 : δ ^ ε₂ ≤ D ^ ε₂ := Real.rpow_le_rpow hδ.le (by linarith) (by linarith)
  have l2 : D ^ ε₂ ≤ D ^ ε₁ * Z := by
    rw [hZ, ← Real.rpow_add hD0]
    exact Real.rpow_le_rpow_of_exponent_ge hD0 hD1 hζc
  have l3 : 0 < D ^ ε₁ := Real.rpow_pos_of_pos hD0 _
  have l4 : Z / 2 ≤ N2 * D ^ 2 := by nlinarith
  calc 1 / 2 * δ ^ ε₂ ≤ 1 / 2 * (D ^ ε₁ * Z) := by linarith
    _ = D ^ ε₁ * (Z / 2) := by ring
    _ ≤ D ^ ε₁ * (N2 * D ^ 2) := by gcongr
    _ = _ := by ring

/-- Bound of the number of colours by the size of the classes. -/
theorem colours {α β : Type*} [DecidableEq β] (V : Finset α) (f : α → β) {s : ℝ}
    (h : ∀ v ∈ V, s ≤ ({w | w ∈ V ∧ f w = f v}.ncard : ℝ)) : ((V.image f).card : ℝ) * s ≤ V.card := by
  have h1 : (V.card : ℝ) = ∑ b ∈ V.image f, ((V.filter fun a => f a = b).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image f V
  rw [h1, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun b hb => ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
  refine (h v hv).trans (le_of_eq ?_)
  have e : {w | w ∈ V ∧ f w = f v} = ↑(V.filter fun a => f a = f v) := by ext z; simp
  rw [e, Set.ncard_coe_finset]

set_option maxHeartbeats 2000000 in
open Classical in
/-- From the sticky estimate for normalized families to the estimate for tree-like convex families. -/
theorem inn (ε₁ : ℝ)
    (G : ∃ m : ℕ, m ≥ 2 ∧ ∃ σ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3)),
      (MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧
        (∀ p ∈ T, ∀ q ∈ T, p ≠ q → δ ≤ dist (p.1 : Space 3) (q.1 : Space 3) ∨ δ ≤ dist p.2 q.2) ∧
        (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2 ∧
        (∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a b c, 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
          (∀ p ∈ T', ({x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}) ⊆ (fun z => U z + x₀) '' {z | z 0 ∈ Set.Icc 0 a ∧ z 1 ∈ Set.Icc 0 b ∧ z 2 ∈ Set.Icc 0 c}) →
          (T'.card : ℝ) ≤ δ ^ (-η) * (a * b * c) * T.card) ∧
        (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (({x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}) ∩ V))) →
      (∃ T₀ ⊆ T, (T.card : ℝ) / 2 ≤ T₀.card ∧ ∀ k ∈ Finset.Ioo 0 m, ∃ Q : Finset (Direction 3 × Space 3),
        (Q.card : ℝ) ≤ δ ^ (-σ) / (δ ^ ((k : ℝ) / m)) ^ 2 ∧ ∀ p ∈ T₀, ∃ q ∈ Q, ({x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}) ⊆ ({x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (q.2 + t • (q.1 : Space 3)) ≤ δ ^ ((k : ℝ) / m)})) →
      ENNReal.ofReal (C * δ ^ ε₁) ≤ volume V)
    (ε₂ : ℝ) (hε₂ : ε₁ < ε₂) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), (fun ζ δ V =>
    ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
      (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ)
          * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
      ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ENNReal.ofReal (δ ^ ε₂ * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v) := by
  obtain ⟨m, hm, σ, hσ, η, hη, d₀, hd₀, C, hC, G⟩ := G
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨ζ, hζd⟩ : ∃ ζ, ζ = min (min (σ / 4) (η / 8)) ((ε₂ - ε₁) / 2) := ⟨_, rfl⟩
  have hζ : 0 < ζ := by
    rw [hζd]; exact lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hζa : 4 * ζ ≤ σ := by
    have : ζ ≤ σ / 4 := by rw [hζd]; exact (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hζb : 8 * ζ ≤ η := by
    have : ζ ≤ η / 8 := by rw [hζd]; exact (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hζc : 2 * ζ ≤ ε₂ - ε₁ := by
    have : ζ ≤ (ε₂ - ε₁) / 2 := by rw [hζd]; exact min_le_right _ _
    linarith
  clear hζd
  obtain ⟨d₁, hd₁, G1⟩ := small_pow (c := ζ) (K := 10 ^ 9) hζ (by norm_num)
  obtain ⟨d₂, hd₂, G2⟩ := small_pow (c := ζ) (K := 625 / C) hζ (by positivity)
  obtain ⟨d₃, hd₃, G3⟩ := small_pow (c := 1 / (m : ℝ)) (K := 2) (by positivity) (by norm_num)
  obtain ⟨d, hdd⟩ : ∃ d, d = min (min d₀ d₁) (min (min d₂ d₃) (1 / 3)) := ⟨_, rfl⟩
  have hd : 0 < d := by
    rw [hdd]; exact lt_min (lt_min hd₀ hd₁) (lt_min (lt_min hd₂ hd₃) (by norm_num))
  have hda : d ≤ d₀ := by rw [hdd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hdb : d ≤ d₁ := by rw [hdd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hdc : d ≤ d₂ := by rw [hdd]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hde : d ≤ d₃ := by rw [hdd]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hdf : d ≤ 1 / 3 := by rw [hdd]; exact (min_le_right _ _).trans (min_le_right _ _)
  clear hdd
  refine ⟨ζ, hζ, ζ, hζ, d, hd, ?_⟩
  rintro δ hδ hlt V Y ⟨u, c, hu, hV, hKT, -, t2, t3⟩ hY hM
  have hδ1 : δ ≤ 1 := by linarith
  have g1 := G1 δ hδ (by linarith)
  have g2 := G2 δ hδ (by linarith)
  have g3 := G3 δ hδ (by linarith)
  obtain ⟨hf, hUf⟩ := fin_facts hδ hδ1 (fun v hv => (hV v hv).1) hY
  rw [mass_real hf] at hM
  have hd2 : 0 < δ ^ 2 := by positivity
  rcases V.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp
  obtain ⟨z, hz⟩ : ∃ z, z = δ ^ ζ := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; exact Real.rpow_pos_of_pos hδ _
  have hzi : δ ^ (-ζ) = z⁻¹ := by rw [hz, Real.rpow_neg hδ.le]
  rw [← hz] at g1 g2 hM t3
  rw [hzi] at hKT
  have hzs : z ≤ 1 / 10 ^ 9 := by rw [le_div_iff₀ (by norm_num)]; exact g1
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = V.card := ⟨_, rfl⟩
  rw [← hN] at hM ⊢
  have hNp : 0 < N := by rw [hN]; exact_mod_cast Finset.card_pos.mpr ⟨v₀, hv₀⟩
  have hηz : δ ^ η ≤ z ^ 8 := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by push_cast; linarith)
  have hηp : 0 < δ ^ η := Real.rpow_pos_of_pos hδ _
  have hηi : (z ^ 8)⁻¹ ≤ δ ^ (-η) := by
    rw [Real.rpow_neg hδ.le]
    exact inv_anti₀ hηp hηz
  -- the size of the family
  have hNup : N * δ ^ 2 ≤ z⁻¹ * 625 := by
    have := kt_use (v := 5 * 5 ^ 3) (inv_nonneg.mpr hz0.le) (by positivity) hKT subset_rfl 0 (ball 0 5) (convex_ball _ _)
      (ball_symm _) (vol_ball_le _ (by positivity)) (by
        intro t ht x hx
        obtain ⟨g1, _, g2⟩ := hV t ht
        rw [mem_closedBall_zero_iff] at g2
        obtain ⟨a, a0, a1, ha⟩ := mem_tube.mp hx
        rw [sub_zero, mem_ball_zero_iff]
        have e : x = (x - (t.1 + a • t.2)) + t.1 + a • t.2 := by module
        have n1 := norm_add₃_le (a := x - (t.1 + a • t.2)) (b := t.1) (c := a • t.2)
        rw [← e, norm_smul, g1, Real.norm_of_nonneg a0] at n1
        linarith)
    rw [← hN] at this
    linarith
  have hNlow : z ≤ N * δ ^ 2 := by
    have h1 := t3 0 v₀ hv₀
    have h2 : ({w | w ∈ V ∧ c 0 w = c 0 v₀}.ncard : ℝ) ≤ N := by
      rw [hN, ← Set.ncard_coe_finset]
      have h4 : {w | w ∈ V ∧ c 0 w = c 0 v₀} ⊆ (↑V : Set ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) := by
        rintro w ⟨hw, _⟩
        exact hw
      exact_mod_cast Set.ncard_le_ncard h4 V.finite_toSet
    have h3 := h1.trans h2
    rw [pow_zero, div_pow, one_pow, mul_one_div, div_le_iff₀ hd2] at h3
    exact h3
  -- tubes with a large shading
  have hlm := lower_mass hz0.le hd2 (by rw [← hN]; exact hM) (fun v hv => ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((measure_mono (hY v hv).2).trans (tube_vol v.1 v.2 (hV v hv).1 hδ hδ1)))
  rw [← hN] at hlm
  obtain ⟨V1, hV1⟩ : ∃ V1 : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))), V1 = V.filter fun v => z / 2 * δ ^ 2 ≤ volume.real (Y v) := ⟨_, rfl⟩
  have hV1' : ∀ v ∈ V1, v ∈ V ∧ z / 2 * δ ^ 2 ≤ volume.real (Y v) := fun v hv => by
    rw [hV1] at hv; exact Finset.mem_filter.mp hv
  have hlm' : z * N ≤ 160 * (V1.card : ℝ) := by rw [hV1]; convert hlm
  -- one piece of base points
  let k : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → (Fin 3 → ℤ) := fun t i => ⌊t.1 i / (2 / 2 : ℝ)⌋
  obtain ⟨q, hq⟩ : ∃ q, (V1.card : ℝ) / 343 ≤ ((V1.filter (fun t => k t = q)).card : ℝ) := by
    let R : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-3) 3
    have hkR : ∀ t ∈ V1, k t ∈ R := by
      intro t ht
      refine Fintype.mem_piFinset.mpr fun i => ?_
      have g := (hV t (hV1' t ht).1).2.2
      rw [mem_closedBall_zero_iff] at g
      have g1 := (PiLp.norm_apply_le t.1 i).trans g
      rw [Real.norm_eq_abs, abs_le] at g1
      rw [Finset.mem_Icc]
      simp only [k, div_self (two_ne_zero' ℝ), div_one]
      constructor
      · rw [Int.le_floor]; push_cast; linarith
      · rw [← Int.lt_add_one_iff, Int.floor_lt]; push_cast; linarith
    have hRc : R.card = 343 := by simp [R]
    obtain ⟨q, _, hq⟩ : ∃ q ∈ R, (V1.card : ℝ) / 343 ≤ ((V1.filter (fun t => k t = q)).card : ℝ) := by
      refine Finset.exists_le_of_sum_le (Finset.card_pos.mp (by rw [hRc]; norm_num)) ?_
      have e : ∑ q ∈ R, ((V1.filter (fun t => k t = q)).card : ℝ) = V1.card := by
        exact_mod_cast (Finset.card_eq_sum_card_fiberwise hkR).symm
      rw [e, Finset.sum_const, hRc, nsmul_eq_mul]
      refine le_of_eq ?_
      push_cast
      ring
    exact ⟨q, hq⟩
  obtain ⟨V2, hV2⟩ : ∃ V2 : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))), V2 = V1.filter fun t => k t = q := ⟨_, rfl⟩
  rw [← hV2] at hq
  have hV2' : ∀ v ∈ V2, v ∈ V1 ∧ k v = q := fun v hv => by
    rw [hV2] at hv; exact Finset.mem_filter.mp hv
  -- a separated subfamily
  obtain ⟨S, hSV, hS1, hS2⟩ := sep_ex (fun p r : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) => ‖p.1 - r.1‖ < δ ∧ ‖p.2 - r.2‖ < δ)
    (fun a b h => ⟨by rw [norm_sub_rev]; exact h.1, by rw [norm_sub_rev]; exact h.2⟩)
    (fun a => by simpa using hδ) V2
  have hSV' : ∀ v ∈ S, v ∈ V := fun v hv => (hV1' v (hV2' v (hSV hv)).1).1
  have hnear : ∀ r ∈ S, ((V.filter fun p => ‖p.1 - r.1‖ < δ ∧ ‖p.2 - r.2‖ < δ).card : ℝ) ≤ 720 * z⁻¹ := by
    intro r hr
    have hr1 := (hV r (hSV' r hr)).1
    obtain ⟨s1, s2, s3⟩ := slab r.2 hr1 (s := 3 * δ) (by linarith) (by linarith)
    have := kt_use (inv_nonneg.mpr hz0.le) (by positivity) hKT
      (Finset.filter_subset (fun p => ‖p.1 - r.1‖ < δ ∧ ‖p.2 - r.2‖ < δ) V) (r.1 + (1 / 2 : ℝ) • r.2) _ s1 s2 s3 (by
        intro t ht x hx
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp ht
        obtain ⟨a, a0, a1, ha⟩ := mem_tube.mp hx
        refine mem_tube.mpr ⟨a, a0, a1, ?_⟩
        have e : x - (r.1 + (1 / 2 : ℝ) • r.2) - (-(1 / 2 : ℝ) • r.2 + a • r.2) =
            (x - (t.1 + a • t.2)) + (t.1 - r.1) + a • (t.2 - r.2) := by module
        have n1 := norm_add₃_le (a := x - (t.1 + a • t.2)) (b := t.1 - r.1) (c := a • (t.2 - r.2))
        rw [norm_smul, Real.norm_of_nonneg a0] at n1
        rw [e]
        have n2 : a * ‖t.2 - r.2‖ ≤ 1 * ‖t.2 - r.2‖ := by gcongr
        linarith)
    refine le_of_mul_le_mul_right ?_ hd2
    refine this.trans (le_of_eq ?_)
    ring
  have hV2S : (V2.card : ℝ) ≤ S.card * (720 * z⁻¹) := by
    have h1 : V2 ⊆ S.biUnion fun r => V.filter fun p => ‖p.1 - r.1‖ < δ ∧ ‖p.2 - r.2‖ < δ := by
      intro p hp
      obtain ⟨r, hr, h⟩ := hS2 p hp
      exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨(hV1' p (hV2' p hp).1).1, h⟩⟩
    have h2 : (V2.card : ℝ) ≤ ∑ r ∈ S, ((V.filter fun p => ‖p.1 - r.1‖ < δ ∧ ‖p.2 - r.2‖ < δ).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card h1).trans Finset.card_biUnion_le
    refine h2.trans ((Finset.sum_le_sum hnear).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul]
  obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = S.card := ⟨_, rfl⟩
  rw [← hMd] at hV2S
  have hMlow : z ^ 2 * N ≤ 39513600 * M := by
    have h1 : z * N ≤ 160 * (343 * (M * (720 * z⁻¹))) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hz0.le
    have e : z * (160 * (343 * (M * (720 * z⁻¹)))) = 39513600 * M * (z * z⁻¹) := by ring
    rw [e, mul_inv_cancel₀ hz0.ne'] at h2
    linarith
  have hMlow' : z ^ 3 ≤ 39513600 * (M * δ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hNlow (by positivity : 0 ≤ z ^ 2)
    have h2 := mul_le_mul_of_nonneg_right hMlow hd2.le
    nlinarith
  have hMp : 0 < M := by
    have : 0 < M * δ ^ 2 := by
      have : 0 < z ^ 3 := by positivity
      linarith
    exact pos_of_mul_pos_left this hd2.le
  have hSne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · rw [hMd, h, Finset.card_empty, Nat.cast_zero] at hMp
      exact absurd hMp (lt_irrefl _)
    · exact h
  obtain ⟨s₀, hs₀⟩ := hSne
  have hMN : M ≤ N := by
    rw [hMd, hN]
    exact_mod_cast Finset.card_le_card fun v hv => hSV' v hv
  -- translation to the ball of radius two
  obtain ⟨a, ha⟩ : ∃ a, a = s₀.1 := ⟨_, rfl⟩
  have hbase : ∀ t ∈ S, ‖t.1 - a‖ ≤ 2 := by
    intro t ht
    rw [ha]
    exact near_of_floor two_pos fun i => congrFun ((hV2' s₀ (hSV hs₀)).2.trans (hV2' t (hSV ht)).2.symm) i
  have hh : ∀ t : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)), ∃ p : Direction 3 × Space 3, t ∈ V → (p.1 : (EuclideanSpace ℝ (Fin 3))) = t.2 ∧ p.2 = t.1 - a := by
    intro t
    by_cases ht : t ∈ V
    · exact ⟨(⟨t.2, by simpa using (hV t ht).1⟩, t.1 - a), fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨(⟨u, by simpa using hu⟩, 0), fun h => absurd h ht⟩
  choose h hhp using hh
  have hinj : Set.InjOn h ↑S := by
    intro s hs t ht hst
    obtain ⟨a1, a2⟩ := hhp s (hSV' s hs)
    obtain ⟨b1, b2⟩ := hhp t (hSV' t ht)
    rw [hst] at a1 a2
    exact Prod.ext (sub_left_injective (a2.symm.trans b2)) (a1.symm.trans b1)
  have hcardT : ((S.image h).card : ℝ) = M := by rw [Finset.card_image_of_injOn hinj, hMd]
  have hW : MeasurableSet ((fun x : (EuclideanSpace ℝ (Fin 3)) => x + a) ⁻¹' ⋃ v ∈ V, Y v) :=
    (measurable_add_const a) (Finset.measurableSet_biUnion V fun v hv => (hY v hv).1)
  have hWv : volume ((fun x : (EuclideanSpace ℝ (Fin 3)) => x + a) ⁻¹' ⋃ v ∈ V, Y v) = volume (⋃ v ∈ V, Y v) :=
    measure_preimage_add_right _ _ _
  have key := G δ hδ (by linarith) (S.image h) ((fun x : (EuclideanSpace ℝ (Fin 3)) => x + a) ⁻¹' ⋃ v ∈ V, Y v)
    ⟨hW, ⟨h s₀, Finset.mem_image_of_mem _ hs₀⟩, (by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
      rw [(hhp t (hSV' t ht)).2]
      exact hbase t ht), (by
      intro p hp q hq hpq
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
      have h1 := hS1 t ht s hs (fun e => hpq (by rw [e]))
      rw [(hhp t (hSV' t ht)).1, (hhp t (hSV' t ht)).2, (hhp s (hSV' s hs)).1, (hhp s (hSV' s hs)).2,
        dist_sub_right, dist_eq_norm, dist_eq_norm]
      by_contra hcon
      push Not at hcon
      exact h1 ⟨hcon.2, hcon.1⟩), (by
      rw [hcardT, le_div_iff₀ hd2]
      refine le_trans ?_ hηi
      have h1 : M * δ ^ 2 ≤ z⁻¹ * 625 := le_trans (by gcongr) hNup
      refine h1.trans ?_
      rw [← div_eq_inv_mul, div_le_iff₀ hz0, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc 625 * z ^ 8 = (625 * z ^ 7) * z := by ring
        _ ≤ (625 * (1 / 10 ^ 9) ^ 7) * z := by gcongr
        _ ≤ 1 * z := by gcongr; norm_num
        _ = z := one_mul z), (by
      intro U x₀ a₀ b₀ c₀ ha₀ hb₀ hc₀ T' hT' hin
      rw [hcardT]
      obtain ⟨ctr, hctr⟩ : ∃ ctr : (EuclideanSpace ℝ (Fin 3)), ctr = U (WithLp.toLp 2 ![a₀ / 2, b₀ / 2, c₀ / 2]) := ⟨_, rfl⟩
      let K : Set (EuclideanSpace ℝ (Fin 3)) := {y : (EuclideanSpace ℝ (Fin 3)) | |(U.symm y) 0| ≤ a₀ / 2 ∧ |(U.symm y) 1| ≤ b₀ / 2 ∧ |(U.symm y) 2| ≤ c₀ / 2}
      have hKc : Convex ℝ K := by
        rintro x ⟨x0, x1, x2⟩ y ⟨y0, y1, y2⟩ s t hs ht hst
        have hh : ∀ (i : Fin 3) (e : ℝ), |(U.symm x) i| ≤ e → |(U.symm y) i| ≤ e → |(U.symm (s • x + t • y)) i| ≤ e := by
          intro i e h1 h2
          rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
          rw [abs_le] at h1 h2 ⊢
          constructor <;> nlinarith
        exact ⟨hh 0 _ x0 y0, hh 1 _ x1 y1, hh 2 _ x2 y2⟩
      have hKs : ∀ x ∈ K, -x ∈ K := by
        rintro x ⟨x0, x1, x2⟩
        refine ⟨?_, ?_, ?_⟩ <;> rw [map_neg, PiLp.neg_apply, abs_neg] <;> assumption
      have hKv : volume K ≤ ENNReal.ofReal (a₀ * b₀ * c₀) := (vol_cbox U ha₀.le hb₀.le).le
      let S' : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) := S.filter fun t => h t ∈ T'
      have hS' : (T'.card : ℝ) ≤ S'.card := by
        have : T' ⊆ S'.image h := by
          intro p hp
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hT' hp)
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ht, hp⟩)
        exact_mod_cast (Finset.card_le_card this).trans Finset.card_image_le
      have h1 := kt_use (S := S') (inv_nonneg.mpr hz0.le) (by positivity) hKT
        (fun t ht => hSV' t (Finset.mem_filter.mp ht).1) (ctr + x₀ + a) K hKc hKs hKv (by
          intro t ht x hx
          obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
          obtain ⟨s, s0, s1, hs⟩ := mem_tube.mp hx
          obtain ⟨p1, p2⟩ := hhp t (hSV' t ht1)
          obtain ⟨y, ⟨y0, y1, y2⟩, hy⟩ := hin _ ht2 (show x - a ∈ _ from ⟨s, ⟨s0, s1⟩, by
            rw [dist_eq_norm, p1, p2]
            have e : x - a - (t.1 - a + s • t.2) = x - (t.1 + s • t.2) := by abel
            rw [e]; exact hs.le⟩)
          have e : x - (ctr + x₀ + a) = U (y - WithLp.toLp 2 ![a₀ / 2, b₀ / 2, c₀ / 2]) := by
            rw [map_sub, ← hctr]
            beta_reduce at hy
            have : x = U y + x₀ + a := by rw [hy]; abel
            rw [this]; abel
          rw [e]
          show |(U.symm (U _)) 0| ≤ _ ∧ |(U.symm (U _)) 1| ≤ _ ∧ |(U.symm (U _)) 2| ≤ _
          rw [LinearIsometryEquiv.symm_apply_apply]
          rw [Set.mem_Icc] at y0 y1 y2
          refine ⟨?_, ?_, ?_⟩ <;> rw [PiLp.sub_apply, abs_le] <;> simp <;> constructor <;> linarith)
      obtain ⟨v, hv⟩ : ∃ v, v = a₀ * b₀ * c₀ := ⟨_, rfl⟩
      have hv0 : 0 < v := by rw [hv]; positivity
      rw [← hv] at h1 ⊢
      have h2 : (T'.card : ℝ) * δ ^ 2 ≤ z⁻¹ * v := le_trans (by gcongr) h1
      refine le_of_mul_le_mul_right (h2.trans ?_) hd2
      have h3 : z⁻¹ ≤ (z ^ 8)⁻¹ * (M * δ ^ 2) := by
        rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), ← div_eq_inv_mul, div_le_iff₀ hz0]
        have h4 : z ^ 8 ≤ z ^ 4 * (1 / 10 ^ 9) ^ 4 := by
          have : z ^ 8 = z ^ 4 * z ^ 4 := by ring
          rw [this]; gcongr
        have h5 : z ^ 4 * (1 / 10 ^ 9) ^ 4 ≤ z ^ 4 * (1 / 39513600) := by gcongr; norm_num
        have h6 : z ^ 4 = z ^ 3 * z := by ring
        have h7 := mul_le_mul_of_nonneg_right hMlow' hz0.le
        linarith
      calc z⁻¹ * v ≤ ((z ^ 8)⁻¹ * (M * δ ^ 2)) * v := by gcongr
        _ ≤ (δ ^ (-η) * (M * δ ^ 2)) * v := by gcongr
        _ = _ := by ring), (by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨p1, p2⟩ := hhp t (hSV' t ht)
      have h1 := (hV1' t (hV2' t (hSV ht)).1).2
      have h2 : (fun x : (EuclideanSpace ℝ (Fin 3)) => x + a) ⁻¹' Y t ⊆
          {x : Space 3 | ∃ s ∈ Set.Icc (0 : ℝ) 1, dist x ((h t).2 + s • ((h t).1 : Space 3)) ≤ δ} ∩
            (fun x : (EuclideanSpace ℝ (Fin 3)) => x + a) ⁻¹' ⋃ v ∈ V, Y v := by
        intro x hx
        refine ⟨?_, Set.mem_iUnion₂.mpr ⟨t, hSV' t ht, hx⟩⟩
        obtain ⟨s, s0, s1, hs⟩ := mem_tube.mp ((hY t (hSV' t ht)).2 hx)
        refine ⟨s, ⟨s0, s1⟩, ?_⟩
        rw [dist_eq_norm, p1, p2]
        have e : x - (t.1 - a + s • t.2) = x + a - (t.1 + s • t.2) := by abel
        rw [e]; exact hs.le
      refine le_trans ?_ (measure_mono h2)
      rw [measure_preimage_add_right, ENNReal.ofReal_le_iff_le_toReal (hf t (hSV' t ht))]
      refine le_trans ?_ h1
      have h3 : δ ^ η ≤ z / 2 := by
        refine hηz.trans ?_
        calc z ^ 8 = z ^ 7 * z := by ring
          _ ≤ (1 / 10 ^ 9) ^ 7 * z := by gcongr
          _ ≤ (1 / 2) * z := by gcongr; norm_num
          _ = z / 2 := by ring
      gcongr)⟩
    ⟨S.image h, subset_rfl, half_le_self (Nat.cast_nonneg _), (by
      intro k hk
      obtain ⟨hk0, hkm⟩ := Finset.mem_Ioo.mp hk
      obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = δ ^ ((k : ℝ) / m) := ⟨_, rfl⟩
      rw [← hρ]
      have hρ0 : 0 < ρ := by rw [hρ]; exact Real.rpow_pos_of_pos hδ _
      have hρ1 : ρ ≤ 1 := by rw [hρ]; exact Real.rpow_le_one hδ.le hδ1 (by positivity)
      have hδρ : δ ≤ ρ / 2 := by
        have e : δ ≤ ρ * δ ^ (1 / (m : ℝ)) := by
          rw [hρ, ← Real.rpow_add hδ]
          conv_lhs => rw [← Real.rpow_one δ]
          refine Real.rpow_le_rpow_of_exponent_ge hδ hδ1 ?_
          rw [← add_div, div_le_one hm0]
          exact_mod_cast hkm
        nlinarith
      obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (by positivity : 0 < ρ / 4) (by linarith : ρ / 4 ≤ 1)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (1 / 2) ^ (n + 1) := ⟨_, rfl⟩
      have hr0 : 0 < r := by rw [hr]; positivity
      have hrρ : r ≤ ρ / 4 := by rw [hr]; exact hn1.le
      have hrρ' : ρ / 8 ≤ r := by rw [hr, pow_succ]; linarith
      have hcol := colours V (c (n + 1)) (s := z * (r / δ) ^ 2) (fun v hv => by rw [hr]; exact t3 (n + 1) v hv)
      rw [← hN] at hcol
      have hrep : ∀ κ : (Fin 3 → ℤ) × (Fin 3 → ℤ), ∃ s : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)), κ ∈ S.image (c (n + 1)) → s ∈ S ∧ c (n + 1) s = κ := by
        intro κ
        by_cases hκ : κ ∈ S.image (c (n + 1))
        · obtain ⟨s, hs, e⟩ := Finset.mem_image.mp hκ
          exact ⟨s, fun _ => ⟨hs, e⟩⟩
        · exact ⟨s₀, fun h => absurd h hκ⟩
      choose rep hrep using hrep
      refine ⟨(S.image (c (n + 1))).image fun κ => h (rep κ), ?_, ?_⟩
      · have h1 : (((S.image (c (n + 1))).image fun κ => h (rep κ)).card : ℝ) ≤ (V.image (c (n + 1))).card := by
          exact_mod_cast Finset.card_image_le.trans (Finset.card_le_card (Finset.image_subset_image fun v hv => hSV' v hv))
        refine h1.trans ?_
        obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (V.image (c (n + 1))).card := ⟨_, rfl⟩
        rw [← hB] at hcol ⊢
        have hB0 : 0 ≤ B := by rw [hB]; exact Nat.cast_nonneg _
        rw [le_div_iff₀ (by positivity)]
        have h2 : (z ^ 4)⁻¹ ≤ δ ^ (-σ) := by
          rw [Real.rpow_neg hδ.le]
          refine inv_anti₀ (Real.rpow_pos_of_pos hδ _) ?_
          rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
          exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by push_cast; linarith)
        refine le_trans ?_ h2
        have h3 : B * z * r ^ 2 ≤ z⁻¹ * 625 := by
          refine le_trans ?_ hNup
          have := mul_le_mul_of_nonneg_right hcol hd2.le
          rw [div_pow] at this
          refine le_trans (le_of_eq ?_) this
          field_simp
        have h4 : ρ ^ 2 ≤ 64 * r ^ 2 := by nlinarith
        rw [← one_div, le_div_iff₀ (by positivity)]
        calc B * ρ ^ 2 * z ^ 4 ≤ B * (64 * r ^ 2) * z ^ 4 := by gcongr
          _ = 64 * (B * z * r ^ 2) * z ^ 3 := by ring
          _ ≤ 64 * (z⁻¹ * 625) * z ^ 3 := by gcongr
          _ = 40000 * z ^ 2 * (z⁻¹ * z) := by ring
          _ = 40000 * z ^ 2 := by rw [inv_mul_cancel₀ hz0.ne', mul_one]
          _ ≤ 40000 * (1 / 10 ^ 9) ^ 2 := by gcongr
          _ ≤ 1 := by norm_num
      · intro p hp
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
        have hκ : c (n + 1) t ∈ S.image (c (n + 1)) := Finset.mem_image_of_mem _ ht
        obtain ⟨r1, r2⟩ := hrep _ hκ
        refine ⟨_, Finset.mem_image_of_mem _ hκ, ?_⟩
        obtain ⟨p1, p2⟩ := hhp t (hSV' t ht)
        obtain ⟨q1, q2⟩ := hhp _ (hSV' _ r1)
        have h1 := t2 (n + 1) _ (hSV' _ r1) t (hSV' t ht) r2
        rw [← hr] at h1
        obtain ⟨w, hw⟩ : ∃ w, w = rep (c (n + 1) t) := ⟨_, rfl⟩
        beta_reduce
        rw [← hw] at q1 q2 h1 ⊢
        have h2 : ‖t.1 - w.1‖ ≤ r := (norm_fst_le (t - w)).trans h1
        have h3 : ‖t.2 - w.2‖ ≤ r := (norm_snd_le (t - w)).trans h1
        rintro x ⟨s, ⟨s0, s1⟩, hs⟩
        refine ⟨s, ⟨s0, s1⟩, ?_⟩
        rw [dist_eq_norm, p1, p2] at hs
        rw [dist_eq_norm, q1, q2]
        have e : x - (w.1 - a + s • w.2) = (x - (t.1 - a + s • t.2)) + (t.1 - w.1) + s • (t.2 - w.2) := by module
        have n1 := norm_add₃_le (a := x - (t.1 - a + s • t.2)) (b := t.1 - w.1) (c := s • (t.2 - w.2))
        rw [norm_smul, Real.norm_of_nonneg s0] at n1
        have n2 : s * ‖t.2 - w.2‖ ≤ 1 * ‖t.2 - w.2‖ := by gcongr
        rw [e]
        linarith)⟩
  rw [hWv] at key
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) key
  have l1 : δ ^ ε₂ ≤ δ ^ ε₁ * (z * z) := by
    rw [hz, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have l2 : 0 < δ ^ ε₁ := Real.rpow_pos_of_pos hδ _
  have l3 : z * 625 ≤ C := by
    have := mul_le_mul_of_nonneg_right g2 hC.le
    have e : z * (625 / C) * C = z * 625 := by field_simp
    rw [e] at this
    linarith
  calc δ ^ ε₂ * N * δ ^ 2 = δ ^ ε₂ * (N * δ ^ 2) := by ring
    _ ≤ (δ ^ ε₁ * (z * z)) * (z⁻¹ * 625) := by gcongr
    _ = δ ^ ε₁ * (z * 625) * (z * z⁻¹) := by ring
    _ = δ ^ ε₁ * (z * 625) := by rw [mul_inv_cancel₀ hz0.ne', mul_one]
    _ ≤ δ ^ ε₁ * C := by gcongr
    _ = _ := mul_comm _ _

/-- Below the critical exponent for tree-like families with a strict plane field. -/
theorem planar (h1 : H1) (h2 : H2) (h3 : H3) (ε : ℝ) (hε : 0 < ε)
    (hall : ∀ ε' : ℝ, ε < ε' → ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), (fun ζ δ V =>
    ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
      (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ)
          * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
      ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ENNReal.ofReal (δ ^ ε' * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) :
    ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < ε ∧ ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))), (fun ζ δ V =>
    ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
      (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ)
          * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
      ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      Measurable n → (∀ x, ‖n x‖ = 1) → (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ (1 - τ)) →
      ENNReal.ofReal (δ ^ ε'' * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) := by
  by_cases hh : ε ≤ 1 / 2
  · refine step' (fun ζ δ V =>
    ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
      (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ)
          * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
      ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) ?_ ?_ ?_ h3 h1 ε hε hh hall
    · rintro ζ ζ' δ V hδ hδ1 hle ⟨u, c, hu, hV, hK, t1, t2, t3⟩
      refine ⟨u, c, hu, hV, fun p K k1 k2 => (hK p K k1 k2).trans ?_, t1, t2, fun j v hv => le_trans ?_ (t3 j v hv)⟩
      · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hle) (by positivity)
    · rintro ζ δ V hδ hδ1 ⟨u, c, hu, hV, hK, _⟩
      have h0 : 0 < δ ^ (-ζ) := Real.rpow_pos_of_pos hδ _
      have := kt_use (v := 5 * 5 ^ 3) h0.le (by positivity) hK subset_rfl 0 (ball 0 5) (convex_ball _ _)
        (ball_symm _) (vol_ball_le _ (by positivity)) (by
          intro t ht x hx
          obtain ⟨g1, _, g2⟩ := hV t ht
          rw [mem_closedBall_zero_iff] at g2
          obtain ⟨a, a0, a1, ha⟩ := mem_tube.mp hx
          rw [sub_zero, mem_ball_zero_iff]
          have e : x = (x - (t.1 + a • t.2)) + t.1 + a • t.2 := by module
          have n1 := norm_add₃_le (a := x - (t.1 + a • t.2)) (b := t.1) (c := a • t.2)
          rw [← e, norm_smul, g1, Real.norm_of_nonneg a0] at n1
          linarith)
      nlinarith
    · rintro ζ δ V ⟨u, c, hu, hV, _⟩
      exact ⟨u, hu, hV⟩
  · push Not at hh
    obtain ⟨ζ, hζ, η, hη, d, hd, G⟩ := wolff h2 ((ε + 1 / 2) / 2) (by linarith)
    exact ⟨(ε + 1 / 2) / 2, by linarith, by linarith, 1 / 2, by norm_num, by norm_num, ζ, hζ, η, hη, d, hd,
      fun δ hδ hlt V Y n hC hY hM _ _ _ => G δ hδ hlt V Y hC hY hM⟩

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
  classical
  intro h1 h2 h3 ε hε _ hyp
  obtain ⟨ε₁, he1, he2, τ, hτ, hτ1, G⟩ := planar h1 h2 h3 ε hε (fun ε' hε' =>
    inn ((ε + ε') / 2) (hyp ((ε + ε') / 2) (by linarith)) ε' (by linarith))
  exact ⟨(ε₁ + ε) / 2, by linarith, by linarith, out ε₁ τ he1 hτ1 hτ G ((ε₁ + ε) / 2) (by linarith)⟩

end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
