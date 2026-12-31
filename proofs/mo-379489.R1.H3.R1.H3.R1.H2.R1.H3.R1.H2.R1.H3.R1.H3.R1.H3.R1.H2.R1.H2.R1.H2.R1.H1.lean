import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# One dense grain in each dense shading of a plany family with large multiplicity

Let `r = δ ^ (1 / 2) / 2`. `rich` finds a tube `w` with a dense set `A` of points in a ball of radius `r`, such that most
tubes through each point of `A` are dense in the ball of radius `r` round this point. The cap condition gives through each
`y ∈ A` such a tube transverse to `w`. These tubes are in one plane slab, because the normal is almost constant at this
scale. `fill` is the L2 argument of Cordoba: tubes from separated points of `w` that meet have separated directions
(`angle`), so the tubes overlap little and fill a large part of the slab.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1

open MeasureTheory Metric Module
open OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1 (small_pow mem_tube piece tube_vol log_absorb)
open OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1 (dbl)
open OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1 (inner_flip)

/-- Transversality of two unit vectors at small distance. -/
theorem transv (v w : (EuclideanSpace ℝ (Fin 3))) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hd : ‖v - w‖ ≤ 1) (p q : ℝ) :
    |p| * ‖v - w‖ ≤ 2 * ‖p • v - q • w‖ := by
  have e1 := norm_sub_sq_real v w
  have e2 := norm_sub_sq_real (p • v) (q • w)
  rw [real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, hv, hw, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at e2
  rw [hv, hw] at e1
  set c := inner ℝ v w
  have hd2 : ‖v - w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hd
  have hc0 : 0 ≤ c := by nlinarith
  have hc1 : 0 ≤ 1 - c := by nlinarith [sq_nonneg ‖v - w‖]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, sq_abs, e1, e2]
  have h1 : 0 ≤ p ^ 2 * ((1 - c) * (1 + 2 * c)) := by positivity
  nlinarith [sq_nonneg (q - p * c)]

theorem inter_vol (a b v w : (EuclideanSpace ℝ (Fin 3))) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hd : ‖v - w‖ ≤ 1)
    (hne : v ≠ w) {δ : ℝ} (hδ : 0 < δ) :
    volume (thickening δ (affineSegment ℝ a (a + v)) ∩ thickening δ (affineSegment ℝ b (b + w)))
      ≤ ENNReal.ofReal (680 * δ ^ 3 * (1 / ‖v - w‖)) := by
  have hpos : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set S := thickening δ (affineSegment ℝ a (a + v)) ∩ thickening δ (affineSegment ℝ b (b + w))
    with hSdef
  rcases S.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · rw [h, measure_empty]; exact zero_le
  obtain ⟨t0, _, _, ht0⟩ := mem_tube.mp hx0.1
  obtain ⟨s0, _, _, hs0⟩ := mem_tube.mp hx0.2
  have hone : 1 ≤ 1 / ‖v - w‖ := (one_le_div hpos).mpr hd
  refine (piece a v hv (L := 16 * δ / ‖v - w‖) (t0 := t0 - 8 * δ / ‖v - w‖) hδ (by positivity)
    S ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro x hx
    obtain ⟨t, _, _, ht⟩ := mem_tube.mp hx.1
    obtain ⟨s, _, _, hs⟩ := mem_tube.mp hx.2
    have e : (t - t0) • v - (s - s0) • w =
        ((x0 - (a + t0 • v)) - (x - (a + t • v))) + ((x - (b + s • w)) - (x0 - (b + s0 • w))) := by
      module
    have hn : ‖(t - t0) • v - (s - s0) • w‖ ≤ 4 * δ := by
      rw [e]
      have n1 := norm_add_le ((x0 - (a + t0 • v)) - (x - (a + t • v)))
        ((x - (b + s • w)) - (x0 - (b + s0 • w)))
      have n2 := norm_sub_le (x0 - (a + t0 • v)) (x - (a + t • v))
      have n3 := norm_sub_le (x - (b + s • w)) (x0 - (b + s0 • w))
      linarith
    have hT := transv v w hv hw hd (t - t0) (s - s0)
    have hab : |t - t0| ≤ 8 * δ / ‖v - w‖ := by
      rw [le_div_iff₀ hpos]; linarith
    rw [abs_le] at hab
    refine ⟨t, by linarith [hab.1], ?_, ht⟩
    have : 16 * δ / ‖v - w‖ = 8 * δ / ‖v - w‖ + 8 * δ / ‖v - w‖ := by ring
    rw [this]
    linarith [hab.2]
  · have e : 40 * δ ^ 2 * (16 * δ / ‖v - w‖ + δ) = 640 * δ ^ 3 * (1 / ‖v - w‖) + 40 * δ ^ 3 := by
      ring
    rw [e]
    have h3 : 0 ≤ 40 * δ ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hone h3]

/-- The L2 inequality with a free parameter. -/
theorem l2 {ι : Type*} (V : Finset ι) (Y : ι → Set (EuclideanSpace ℝ (Fin 3))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (l : ℝ) :
    2 * l * ∑ v ∈ V, volume.real (Y v) ≤
      ∑ v ∈ V, ∑ w ∈ V, volume.real (Y v ∩ Y w) + l ^ 2 * volume.real (⋃ v ∈ V, Y v) := by
  classical
  have hUm : MeasurableSet (⋃ v ∈ V, Y v) := Finset.measurableSet_biUnion V hm
  have hUf : volume (⋃ v ∈ V, Y v) ≠ ⊤ :=
    ((measure_biUnion_finset_le V Y).trans_lt (ENNReal.sum_lt_top.mpr fun v hv =>
      (hf v hv).lt_top)).ne
  have hint : ∀ s : Set (EuclideanSpace ℝ (Fin 3)), MeasurableSet s → volume s ≠ ⊤ →
      Integrable (s.indicator (1 : (EuclideanSpace ℝ (Fin 3)) → ℝ)) volume := fun s hs hs' =>
    (integrable_indicator_iff hs).mpr (integrableOn_const hs')
  have hI : ∀ v ∈ V, Integrable ((Y v).indicator (1 : (EuclideanSpace ℝ (Fin 3)) → ℝ)) volume := fun v hv =>
    hint _ (hm v hv) (hf v hv)
  have hII : ∀ v ∈ V, ∀ w ∈ V, Integrable ((Y v ∩ Y w).indicator (1 : (EuclideanSpace ℝ (Fin 3)) → ℝ)) volume :=
    fun v hv w hw => hint _ ((hm v hv).inter (hm w hw))
      (measure_ne_top_of_subset Set.inter_subset_left (hf v hv))
  have hUI := hint _ hUm hUf
  have key : ∫ x, 2 * l * ∑ v ∈ V, (Y v).indicator (1 : (EuclideanSpace ℝ (Fin 3)) → ℝ) x ≤
      ∫ x, (∑ v ∈ V, ∑ w ∈ V, (Y v ∩ Y w).indicator (1 : (EuclideanSpace ℝ (Fin 3)) → ℝ) x +
        l ^ 2 * (⋃ v ∈ V, Y v).indicator (1 : (EuclideanSpace ℝ (Fin 3)) → ℝ) x) := by
    refine integral_mono ((integrable_finsetSum V hI).const_mul _)
      ((integrable_finsetSum V fun v hv => integrable_finsetSum V (hII v hv)).add
        (hUI.const_mul _)) fun x => ?_
    have hsq : ∑ v ∈ V, ∑ w ∈ V, (Y v ∩ Y w).indicator (1 : (EuclideanSpace ℝ (Fin 3)) → ℝ) x =
        (∑ v ∈ V, (Y v).indicator (1 : (EuclideanSpace ℝ (Fin 3)) → ℝ) x) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      rw [Set.inter_indicator_one]
      rfl
    show 2 * l * ∑ v ∈ V, (Y v).indicator (1 : (EuclideanSpace ℝ (Fin 3)) → ℝ) x ≤
      ∑ v ∈ V, ∑ w ∈ V, (Y v ∩ Y w).indicator (1 : (EuclideanSpace ℝ (Fin 3)) → ℝ) x +
        l ^ 2 * (⋃ v ∈ V, Y v).indicator (1 : (EuclideanSpace ℝ (Fin 3)) → ℝ) x
    rw [hsq]
    by_cases hx : x ∈ ⋃ v ∈ V, Y v
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      nlinarith [sq_nonneg (∑ v ∈ V, (Y v).indicator (1 : (EuclideanSpace ℝ (Fin 3)) → ℝ) x - l)]
    · have h0 : ∑ v ∈ V, (Y v).indicator (1 : (EuclideanSpace ℝ (Fin 3)) → ℝ) x = 0 := by
        refine Finset.sum_eq_zero fun v hv => Set.indicator_of_notMem (fun h => hx ?_) _
        exact Set.mem_iUnion₂.mpr ⟨v, hv, h⟩
      rw [h0, Set.indicator_of_notMem hx]
      simp
  rw [integral_const_mul, integral_finsetSum V hI,
    integral_add (integrable_finsetSum V fun v hv => integrable_finsetSum V (hII v hv))
      (hUI.const_mul _), integral_const_mul, integral_indicator_one hUm,
    integral_finsetSum V fun v hv => integrable_finsetSum V (hII v hv)] at key
  have e1 : ∑ v ∈ V, ∫ x, (Y v).indicator (1 : (EuclideanSpace ℝ (Fin 3)) → ℝ) x = ∑ v ∈ V, volume.real (Y v) :=
    Finset.sum_congr rfl fun v hv => integral_indicator_one (hm v hv)
  have e2 : ∑ v ∈ V, ∫ x, ∑ w ∈ V, (Y v ∩ Y w).indicator (1 : (EuclideanSpace ℝ (Fin 3)) → ℝ) x =
      ∑ v ∈ V, ∑ w ∈ V, volume.real (Y v ∩ Y w) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [integral_finsetSum V (hII v hv)]
    exact Finset.sum_congr rfl fun w hw => integral_indicator_one ((hm v hv).inter (hm w hw))
  rw [e1, e2] at key
  exact key

/-- Choice of the parameter with a general row bound. -/
theorem arith2 {n U A B C Q D : ℝ} (hQ : 0 < Q) (hC : 0 < C) (hD : 0 < D)
    (hl2 : ∀ l : ℝ, 2 * l * A ≤ B + l ^ 2 * U) (hA : n * Q ≤ A) (hB : B ≤ C * n * D) :
    n * Q ^ 2 ≤ C * D * U := by
  have h := hl2 (C * D / Q)
  have h1 : 2 * (C * D / Q) * (n * Q) ≤ 2 * (C * D / Q) * A :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have e1 : 2 * (C * D / Q) * (n * Q) = 2 * (C * n * D) := by
    field_simp
  have h2 : C * n * D ≤ (C * D / Q) ^ 2 * U := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Q ^ 2 / (C * D) by positivity)
  have e2 : Q ^ 2 / (C * D) * (C * n * D) = n * Q ^ 2 := by
    field_simp
  have e3 : Q ^ 2 / (C * D) * ((C * D / Q) ^ 2 * U) = C * D * U := by
    field_simp
  rwa [e2, e3] at h3

/-- The points of a tube with a small part of the shading near them have small volume. -/
theorem sparse (a v : (EuclideanSpace ℝ (Fin 3))) {δ r : ℝ} (hδ : 0 < δ) (hr : 8 * δ ≤ r) (hr1 : r ≤ 1) (hv : ‖v‖ = 1) (A : Set (EuclideanSpace ℝ (Fin 3)))
    (hA : A ⊆ thickening δ (affineSegment ℝ a (a + v))) (m : ENNReal) :
    volume {x | x ∈ A ∧ volume (A ∩ ball x r) < m} ≤ ENNReal.ofReal (6 / r) * m := by
  have hr0 : 0 < r := by linarith
  obtain ⟨S, hS⟩ : ∃ S : Set (EuclideanSpace ℝ (Fin 3)), S = {x | x ∈ A ∧ volume (A ∩ ball x r) < m} := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → Set (EuclideanSpace ℝ (Fin 3)), Q = fun k : ℕ => {x | ∃ t : ℝ, (k : ℝ) * (r / 4) ≤ t ∧ t < ((k : ℝ) + 1) * (r / 4) ∧
    ‖x - (a + t • v)‖ < δ} := ⟨_, rfl⟩
  have cov : S ⊆ ⋃ k ∈ Finset.range (⌊4 / r⌋₊ + 1), S ∩ Q k := by
    intro x hx
    have hx' := hx
    rw [hS] at hx'
    obtain ⟨t, t0, t1, ht⟩ := mem_tube.mp (hA hx'.1)
    have hq : 0 ≤ t / (r / 4) := by positivity
    refine Set.mem_iUnion₂.mpr ⟨⌊t / (r / 4)⌋₊, ?_, hx, ?_⟩
    · rw [Finset.mem_range, Nat.lt_succ_iff]
      refine Nat.floor_le_floor ?_
      rw [div_le_div_iff₀ (by positivity) hr0]
      nlinarith
    · rw [hQ]
      have f1 := Nat.floor_le hq
      have f2 := Nat.lt_floor_add_one (t / (r / 4))
      rw [le_div_iff₀ (by positivity)] at f1
      rw [div_lt_iff₀ (by positivity)] at f2
      exact ⟨t, f1, f2, ht⟩
  have one : ∀ k, volume (S ∩ Q k) ≤ m := by
    intro k
    rcases Set.eq_empty_or_nonempty (S ∩ Q k) with h | ⟨x, hx, hxk⟩
    · rw [h, measure_empty]; exact zero_le
    · have hx' := hx
      rw [hS] at hx'
      refine le_trans (measure_mono ?_) hx'.2.le
      rintro y ⟨hy, hyk⟩
      rw [hS] at hy
      rw [hQ] at hxk hyk
      obtain ⟨t, t1, t2, ht⟩ := hxk
      obtain ⟨s, s1, s2, hs⟩ := hyk
      refine ⟨hy.1, ?_⟩
      rw [mem_ball, dist_eq_norm]
      have e : y - x = ((y - (a + s • v)) - (x - (a + t • v))) + (s - t) • v := by module
      have n1 := norm_add_le ((y - (a + s • v)) - (x - (a + t • v))) ((s - t) • v)
      have n2 := norm_sub_le (y - (a + s • v)) (x - (a + t • v))
      have n3 : ‖(s - t) • v‖ ≤ r / 4 := by
        rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      rw [e]
      linarith
  rw [← hS]
  calc volume S ≤ ∑ k ∈ Finset.range (⌊4 / r⌋₊ + 1), volume (S ∩ Q k) :=
        (measure_mono cov).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _k ∈ Finset.range (⌊4 / r⌋₊ + 1), m := Finset.sum_le_sum fun k _ => one k
    _ = ((⌊4 / r⌋₊ + 1 : ℕ) : ENNReal) * m := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
      refine mul_le_mul_left ?_ _
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have f1 := Nat.floor_le (show 0 ≤ 4 / r by positivity)
      have f2 : 1 ≤ 1 / r := (one_le_div hr0).mpr hr1
      have e : 6 / r = 4 / r + 1 / r + 1 / r := by ring
      push_cast
      rw [e]
      linarith

/-- Two points of a tube are near the plane that contains its direction. -/
theorem near_plane (a f y z m : (EuclideanSpace ℝ (Fin 3))) {δ r s : ℝ} (hf : ‖f‖ = 1) (hm : ‖m‖ = 1) (hr : 2 * δ ≤ r)
    (hy : y ∈ thickening δ (affineSegment ℝ a (a + f))) (hz : z ∈ thickening δ (affineSegment ℝ a (a + f)))
    (hyz : ‖z - y‖ ≤ r) (hs : |inner ℝ f m| ≤ s) : |inner ℝ (z - y) m| ≤ 2 * r * s + 2 * δ := by
  obtain ⟨t, _, _, ht⟩ := mem_tube.mp hy
  obtain ⟨u, _, _, hu⟩ := mem_tube.mp hz
  obtain ⟨w, hw⟩ : ∃ w : (EuclideanSpace ℝ (Fin 3)), w = (z - (a + u • f)) - (y - (a + t • f)) := ⟨_, rfl⟩
  have hwn : ‖w‖ ≤ 2 * δ := by rw [hw]; exact (norm_sub_le _ _).trans (by linarith)
  have e : z - y = (u - t) • f + w := by rw [hw]; module
  have h1 : |u - t| ≤ 2 * r := by
    have : ‖(u - t) • f‖ ≤ 2 * r := by
      rw [show (u - t) • f = (z - y) - w by rw [e]; abel]
      exact (norm_sub_le _ _).trans (by linarith)
    rwa [norm_smul, hf, mul_one, Real.norm_eq_abs] at this
  have h2 := (abs_real_inner_le_norm w m)
  rw [hm, mul_one] at h2
  rw [e, inner_add_left, real_inner_smul_left]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have := mul_le_mul h1 hs (abs_nonneg _) ((abs_nonneg _).trans h1)
  linarith

/-- Two tubes from separated points of a transverse line that meet have separated directions. -/
theorem angle (a e p f p' f' y y' z : (EuclideanSpace ℝ (Fin 3))) {δ r θ s s' : ℝ} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hf' : ‖f'‖ = 1)
    (hr : 2 * δ ≤ r) (h1 : ‖e - f'‖ ≤ 1) (hθ : θ ≤ ‖e - f'‖) (hs : ‖y - (a + s • e)‖ < δ) (hs' : ‖y' - (a + s' • e)‖ < δ)
    (hy : y ∈ thickening δ (affineSegment ℝ p (p + f))) (hz : z ∈ thickening δ (affineSegment ℝ p (p + f)))
    (hy' : y' ∈ thickening δ (affineSegment ℝ p' (p' + f'))) (hz' : z ∈ thickening δ (affineSegment ℝ p' (p' + f')))
    (hyz : ‖z - y‖ ≤ r) : θ * |s - s'| ≤ 4 * r * ‖f - f'‖ + 12 * δ := by
  obtain ⟨t, _, _, ht⟩ := mem_tube.mp hy
  obtain ⟨u, _, _, hu⟩ := mem_tube.mp hz
  obtain ⟨t', _, _, ht'⟩ := mem_tube.mp hy'
  obtain ⟨u', _, _, hu'⟩ := mem_tube.mp hz'
  have h2 : |u - t| ≤ 2 * r := by
    have : ‖(u - t) • f‖ ≤ 2 * r := by
      rw [show (u - t) • f = ((z - y) - (z - (p + u • f))) + (y - (p + t • f)) by module]
      have n1 := norm_add_le ((z - y) - (z - (p + u • f))) (y - (p + t • f))
      have n2 := norm_sub_le (z - y) (z - (p + u • f))
      linarith
    rwa [norm_smul, hf, mul_one, Real.norm_eq_abs] at this
  have key := transv e f' he hf' h1 (s - s') (u' - t' - (u - t))
  have e1 : (s - s') • e - (u' - t' - (u - t)) • f' = (((u - t) • (f' - f) + (y' - (a + s' • e))) +
      ((y - (p + t • f)) - (y - (a + s • e)))) + (((z - (p' + u' • f')) - (y' - (p' + t' • f'))) - (z - (p + u • f))) := by
    module
  have e2 : ‖(s - s') • e - (u' - t' - (u - t)) • f'‖ ≤ 2 * r * ‖f - f'‖ + 6 * δ := by
    rw [e1]
    have n1 := norm_add_le (((u - t) • (f' - f) + (y' - (a + s' • e))) + ((y - (p + t • f)) - (y - (a + s • e))))
      (((z - (p' + u' • f')) - (y' - (p' + t' • f'))) - (z - (p + u • f)))
    have n2 := norm_add_le ((u - t) • (f' - f) + (y' - (a + s' • e))) ((y - (p + t • f)) - (y - (a + s • e)))
    have n3 := norm_add_le ((u - t) • (f' - f)) (y' - (a + s' • e))
    have n4 := norm_sub_le (y - (p + t • f)) (y - (a + s • e))
    have n5 := norm_sub_le ((z - (p' + u' • f')) - (y' - (p' + t' • f'))) (z - (p + u • f))
    have n6 := norm_sub_le (z - (p' + u' • f')) (y' - (p' + t' • f'))
    have n7 : ‖(u - t) • (f' - f)‖ ≤ 2 * r * ‖f - f'‖ := by
      rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    linarith
  have := mul_le_mul_of_nonneg_left hθ (abs_nonneg (s - s'))
  linarith

/-- The harmonic sum around a point. -/
theorem harm (M j : ℕ) (hj : j < M) : ∑ i ∈ Finset.range M, 1 / max |(j : ℝ) - i| 1 ≤
    3 * ∑ k ∈ Finset.range M, 1 / ((k : ℝ) + 1) := by
  have pos : ∀ k : ℕ, 0 ≤ 1 / ((k : ℝ) + 1) := fun k => by positivity
  rw [← Finset.sum_range_add_sum_Ico _ hj.le]
  have h1 : ∑ i ∈ Finset.range j, 1 / max |(j : ℝ) - i| 1 ≤ ∑ k ∈ Finset.range M, 1 / ((k : ℝ) + 1) := by
    rw [← Finset.sum_range_reflect]
    refine le_trans (Finset.sum_le_sum fun k hk => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj.le) fun k _ _ => pos k)
    have hk := Finset.mem_range.mp hk
    refine one_div_le_one_div_of_le (by positivity) (le_max_of_le_left ?_)
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    refine le_trans (le_of_eq ?_) (le_abs_self _)
    push_cast; ring
  have h2 : ∑ i ∈ Finset.Ico j M, 1 / max |(j : ℝ) - i| 1 ≤ 2 * ∑ k ∈ Finset.range M, 1 / ((k : ℝ) + 1) := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun k hk => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le M j)) fun k _ _ => mul_nonneg zero_le_two (pos k))
    have e : |(j : ℝ) - ((j + k : ℕ) : ℝ)| = k := by
      push_cast
      rw [show (j : ℝ) - (j + k) = -k by ring, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [e, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := le_max_left (k : ℝ) 1
    have := le_max_right (k : ℝ) 1
    linarith
  linarith

theorem real_le {Z : Set (EuclideanSpace ℝ (Fin 3))} {t : ℝ} (h0 : 0 ≤ t) (h : volume Z ≤ ENNReal.ofReal t) : volume.real Z ≤ t := by
  rw [Measure.real]; exact ENNReal.toReal_le_of_le_ofReal h0 h

/-- Volume of a tube in a small ball. -/
theorem near_vol (p f y : (EuclideanSpace ℝ (Fin 3))) {δ r : ℝ} (hδ : 0 < δ) (hr : 2 * δ ≤ r) (hf : ‖f‖ = 1)
    (hy : y ∈ thickening δ (affineSegment ℝ p (p + f))) (S : Set (EuclideanSpace ℝ (Fin 3))) (hS : S ⊆ thickening δ (affineSegment ℝ p (p + f)))
    (hSr : ∀ z ∈ S, ‖z - y‖ ≤ r) : volume.real S ≤ 460 * r * δ ^ 2 := by
  have hr0 : 0 < r := by linarith
  refine (real_le (t := 40 * δ ^ 2 * (4 * r + δ)) (by positivity) ?_).trans ?_
  · obtain ⟨t, _, _, ht⟩ := mem_tube.mp hy
    refine piece p f hf (t0 := t - 2 * r) hδ (by positivity) _ fun z hz => ?_
    obtain ⟨u, _, _, hu⟩ := mem_tube.mp (hS hz)
    have hzy := hSr z hz
    have : ‖(u - t) • f‖ ≤ 2 * r := by
      rw [show (u - t) • f = ((z - y) - (z - (p + u • f))) + (y - (p + t • f)) by module]
      have n1 := norm_add_le ((z - y) - (z - (p + u • f))) (y - (p + t • f))
      have n2 := norm_sub_le (z - y) (z - (p + u • f))
      linarith
    rw [norm_smul, hf, mul_one, Real.norm_eq_abs, abs_le] at this
    exact ⟨u, by linarith [this.1], by linarith [this.2], hu⟩
  · have := mul_le_mul_of_nonneg_left (show 4 * r + δ ≤ 5 * r by linarith) (show 0 ≤ 40 * δ ^ 2 by positivity)
    have : 0 ≤ r * δ ^ 2 := by positivity
    linarith

/-- Overlap of two tubes with separated directions. -/
theorem far_vol {δ r d : ℝ} {p f p' f' : (EuclideanSpace ℝ (Fin 3))} (hδ : 0 < δ) (hr : 2 * δ ≤ r) (hd : 2 ≤ d) (S S' : Set (EuclideanSpace ℝ (Fin 3)))
    (h : ∀ z ∈ S, z ∈ S' → z ∈ thickening δ (affineSegment ℝ p (p + f)) ∧ z ∈ thickening δ (affineSegment ℝ p' (p' + f')) ∧
      ‖f‖ = 1 ∧ ‖f'‖ = 1 ∧ ‖f - f'‖ ≤ 1 ∧ 24 * δ * (d - 1) ≤ 4 * r * ‖f - f'‖ + 12 * δ) :
    volume.real (S ∩ S') ≤ 460 * r * δ ^ 2 * (1 / d) := by
  have hr0 : 0 < r := by linarith
  have hd0 : 0 < d := by linarith
  rcases Set.eq_empty_or_nonempty (S ∩ S') with h0 | ⟨z, hz, hz'⟩
  · rw [h0, measureReal_empty]; positivity
  obtain ⟨_, _, hf, hf', h1, h2⟩ := h z hz hz'
  have b8 : 6 * d * δ ≤ 4 * r * ‖f - f'‖ := by
    have := mul_le_mul_of_nonneg_right hd hδ.le
    linarith
  have b9 : 0 < ‖f - f'‖ := by
    by_contra h
    have h := le_antisymm (not_lt.mp h) (norm_nonneg _)
    rw [h, mul_zero] at b8
    have : 0 < 6 * d * δ := by positivity
    linarith
  refine (real_le (t := 680 * δ ^ 3 * (1 / ‖f - f'‖)) (by positivity)
    ((measure_mono (t := thickening δ (affineSegment ℝ p (p + f)) ∩ thickening δ (affineSegment ℝ p' (p' + f')))
      fun z hz => ⟨(h z hz.1 hz.2).1, (h z hz.1 hz.2).2.1⟩).trans (inter_vol p p' f f' hf hf' h1
      (fun h => ?_) hδ))).trans ?_
  · rw [h, sub_self, norm_zero] at b9
    exact lt_irrefl _ b9
  · rw [mul_one_div, mul_one_div, div_le_div_iff₀ b9 hd0]
    have := mul_le_mul_of_nonneg_left b8 (show 0 ≤ δ ^ 2 by positivity)
    have : 0 ≤ r * δ ^ 2 * ‖f - f'‖ := by positivity
    nlinarith

/-- The harmonic sum is absorbed by a small power. -/
theorem harm_small (κ : ℝ) (hκ : 0 < κ) : ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ < d → ∀ M : ℕ, (M : ℝ) ≤ 1 / δ + 1 →
    3 * ∑ k ∈ Finset.range M, 1 / ((k : ℝ) + 1) ≤ δ ^ (-κ) := by
  obtain ⟨d, hd, _, H⟩ := log_absorb κ hκ
  refine ⟨min d (1 / 4), lt_min hd (by norm_num), fun δ hδ hlt M hM => ?_⟩
  have h1 := H δ hδ (hlt.trans_le (min_le_left _ _))
  have h2 : δ < 1 / 4 := hlt.trans_le (min_le_right _ _)
  have hx : 4 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have e : ∑ k ∈ Finset.range M, 1 / ((k : ℝ) + 1) = ((harmonic M : ℚ) : ℝ) := by
    rw [harmonic]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by rw [one_div]
  have a1 : ((harmonic M : ℚ) : ℝ) ≤ 1 + Real.log M := harmonic_le_one_add_log M
  have a2 : Real.log M ≤ Real.log 2 + Real.log (1 / δ) := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      have := Real.log_nonneg (show 1 ≤ 1 / δ by linarith)
      linarith
    · rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (Nat.cast_pos.mpr h0) (by linarith)
  have l1 := Real.log_two_lt_d9
  have l2 := Real.log_two_gt_d9
  have a3 : 2 * Real.log 2 ≤ Real.log (1 / δ) := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [← this]
    exact Real.log_le_log (by norm_num) hx
  have a4 : Real.log (1 / δ) ≤ Real.logb 2 (1 / δ) := by
    rw [Real.logb, le_div_iff₀ (by linarith)]
    nlinarith
  have p := Real.rpow_pos_of_pos hδ κ
  rw [Real.rpow_neg hδ.le, e]
  have a5 : 4 * (Real.logb 2 (1 / δ) + 1) ≤ (δ ^ κ)⁻¹ := by
    rw [← one_div, le_div_iff₀ p]; linarith
  linarith

set_option maxHeartbeats 1000000 in
/-- Transverse tube pieces through the points of a dense part of one tube fill a large part of a plane slab. -/
theorem fill (a e : (EuclideanSpace ℝ (Fin 3))) (he : ‖e‖ = 1) {δ r θ α q Λ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 2 * δ ≤ r)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hq : 0 < q) (hΛ : 0 < Λ)
    (hL : ∀ M : ℕ, (M : ℝ) ≤ 1 / δ + 1 → 3 * ∑ k ∈ Finset.range M, 1 / ((k : ℝ) + 1) ≤ Λ)
    (A : Set (EuclideanSpace ℝ (Fin 3))) (hA : A ⊆ thickening δ (affineSegment ℝ a (a + e))) (hα : ENNReal.ofReal α ≤ volume A)
    (T : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) (S : (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
    (h1 : ∀ y ∈ A, ‖(T y).2‖ = 1 ∧ ‖e - (T y).2‖ ≤ 1 ∧ θ ≤ ‖e - (T y).2‖)
    (h2 : ∀ y ∈ A, y ∈ thickening δ (affineSegment ℝ (T y).1 ((T y).1 + (T y).2)))
    (h3 : ∀ y ∈ A, S y ⊆ thickening δ (affineSegment ℝ (T y).1 ((T y).1 + (T y).2)))
    (h4 : ∀ y ∈ A, MeasurableSet (S y)) (h5 : ∀ y ∈ A, ∀ z ∈ S y, ‖z - y‖ ≤ r) (h6 : ∀ y ∈ A, q ≤ volume.real (S y))
    (hTT : ∀ y ∈ A, ∀ y' ∈ A, ‖(T y).2 - (T y').2‖ ≤ 1)
    (F : Set (EuclideanSpace ℝ (Fin 3))) (hF : ∀ y ∈ A, S y ⊆ F) (hFf : volume F ≠ ⊤) :
    α * θ * q ^ 2 ≤ 10 ^ 6 * r * δ ^ 5 * Λ * volume.real F := by
  classical
  have hr0 : 0 < r := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 24 * δ / θ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcθ : θ * c = 24 * δ := by rw [hc]; field_simp
  have hcδ : δ ≤ c := by nlinarith
  have hs : ∀ y, ∃ t : ℝ, y ∈ A → 0 ≤ t ∧ t ≤ 1 ∧ ‖y - (a + t • e)‖ < δ := fun y => by
    by_cases hy : y ∈ A
    · obtain ⟨t, ht⟩ := mem_tube.mp (hA hy)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose s hs using hs
  have hcell : ∀ y ∈ A, ∀ j : ℕ, ⌊s y / c⌋₊ = j → j * c ≤ s y ∧ s y < (j + 1) * c := by
    intro y hy j hj
    have f1 := Nat.floor_le (div_nonneg (hs y hy).1 hc0.le)
    have f2 := Nat.lt_floor_add_one (s y / c)
    rw [hj] at f1 f2
    rw [le_div_iff₀ hc0] at f1
    rw [div_lt_iff₀ hc0] at f2
    exact ⟨f1, f2⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊1 / c⌋₊ + 1 := ⟨_, rfl⟩
  have hM1 : (M : ℝ) ≤ 1 / δ + 1 := by
    rw [hM]
    have := Nat.floor_le (show 0 ≤ 1 / c by positivity)
    have := one_div_le_one_div_of_le hδ hcδ
    push_cast
    linarith
  obtain ⟨I, hI⟩ : ∃ I : Finset ℕ, I = (Finset.range M).filter fun j => ∃ y ∈ A, ⌊s y / c⌋₊ = j := ⟨_, rfl⟩
  have hIM : I ⊆ Finset.range M := by rw [hI]; exact Finset.filter_subset _ _
  have hex : ∀ j, ∃ y, j ∈ I → y ∈ A ∧ ⌊s y / c⌋₊ = j := fun j => by
    by_cases hj : j ∈ I
    · have hj' := hj
      rw [hI, Finset.mem_filter] at hj'
      obtain ⟨y, hy⟩ := hj'.2
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose y hy using hex
  -- the number of cells
  have hn : α ≤ (I.card : ℝ) * (40 * δ ^ 2 * (c + δ)) := by
    have cov : A ⊆ ⋃ j ∈ I, {y | y ∈ A ∧ ⌊s y / c⌋₊ = j} := by
      intro x hx
      refine Set.mem_iUnion₂.mpr ⟨⌊s x / c⌋₊, ?_, hx, rfl⟩
      rw [hI, Finset.mem_filter, Finset.mem_range, hM, Nat.lt_succ_iff]
      exact ⟨Nat.floor_le_floor (div_le_div_of_nonneg_right (hs x hx).2.1 hc0.le), x, hx, rfl⟩
    have b := hα.trans ((measure_mono cov).trans ((measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (40 * δ ^ 2 * (c + δ))) fun j _ => ?_)))
    · rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at b
      exact b
    · refine piece a e he (t0 := j * c) hδ hc0.le _ ?_
      rintro x ⟨hx, hxj⟩
      obtain ⟨b1, b2⟩ := hcell x hx j hxj
      exact ⟨s x, b1, by linarith, (hs x hx).2.2⟩
  have hSf : ∀ j ∈ I, volume (S (y j)) ≠ ⊤ := fun j hj => measure_ne_top_of_subset (hF _ (hy j hj).1) hFf
  -- overlap of two pieces
  have pair : ∀ j ∈ I, ∀ i ∈ I, volume.real (S (y j) ∩ S (y i)) ≤ 460 * r * δ ^ 2 * (1 / max |(j : ℝ) - i| 1) := by
    intro j hj i hi
    obtain ⟨hjA, hjc⟩ := hy j hj
    obtain ⟨hiA, hic⟩ := hy i hi
    rcases lt_or_ge |(j : ℤ) - i| 2 with hd | hd
    · have hd1 : |(j : ℝ) - i| ≤ 1 := by
        have : |(j : ℤ) - i| ≤ 1 := by omega
        exact_mod_cast this
      rw [max_eq_right hd1, div_one, mul_one]
      exact near_vol (T (y j)).1 (T (y j)).2 (y j) hδ hr (h1 _ hjA).1 (h2 _ hjA) _ (Set.inter_subset_left.trans (h3 _ hjA))
        fun z hz => h5 _ hjA z hz.1
    · have hd2 : (2 : ℝ) ≤ |(j : ℝ) - i| := by exact_mod_cast hd
      rw [max_eq_left (by linarith)]
      obtain ⟨b1, b2⟩ := hcell _ hjA j hjc
      obtain ⟨b3, b4⟩ := hcell _ hiA i hic
      have b5 : (|(j : ℝ) - i| - 1) * c ≤ |s (y j) - s (y i)| := by
        rcases le_total (i : ℝ) j with h | h
        · rw [abs_of_nonneg (sub_nonneg.mpr h)]
          exact le_trans (by linarith) (le_abs_self _)
        · rw [abs_of_nonpos (sub_nonpos.mpr h)]
          exact le_trans (by linarith) (neg_le_abs _)
      have b6 := mul_le_mul_of_nonneg_left b5 hθ.le
      have b7 : θ * ((|(j : ℝ) - i| - 1) * c) = 24 * δ * (|(j : ℝ) - i| - 1) := by rw [mul_left_comm, hcθ]; ring
      rw [b7] at b6
      refine far_vol hδ hr hd2 _ _ fun z hzj hzi => ⟨h3 _ hjA hzj, h3 _ hiA hzi, (h1 _ hjA).1, (h1 _ hiA).1,
        hTT _ hjA _ hiA, b6.trans (angle a e (T (y j)).1 (T (y j)).2 (T (y i)).1 (T (y i)).2 (y j) (y i) z he (h1 _ hjA).1
          (h1 _ hiA).1 hr (h1 _ hiA).2.1 (h1 _ hiA).2.2 (hs _ hjA).2.2 (hs _ hiA).2.2 (h2 _ hjA) (h3 _ hjA hzj) (h2 _ hiA)
          (h3 _ hiA hzi) (h5 _ hjA z hzj))⟩
  -- the L2 argument
  have hB : ∑ j ∈ I, ∑ i ∈ I, volume.real (S (y j) ∩ S (y i)) ≤ (460 * r * δ ^ 2) * (I.card : ℝ) * Λ := by
    have : ∀ j ∈ I, ∑ i ∈ I, volume.real (S (y j) ∩ S (y i)) ≤ 460 * r * δ ^ 2 * Λ := by
      intro j hj
      refine (Finset.sum_le_sum (pair j hj)).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hIM fun i _ _ => by positivity) ?_
      exact (harm M j (Finset.mem_range.mp (hIM hj))).trans (hL M hM1)
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
    rw [nsmul_eq_mul]; ring
  have hAq : (I.card : ℝ) * q ≤ ∑ j ∈ I, volume.real (S (y j)) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun j hj => h6 _ (hy j hj).1
  have fin := arith2 hq (show 0 < 460 * r * δ ^ 2 by positivity) hΛ
    (l2 I (fun j => S (y j)) (fun j hj => h4 _ (hy j hj).1) hSf) hAq hB
  have hU : volume.real (⋃ j ∈ I, S (y j)) ≤ volume.real F :=
    measureReal_mono (Set.iUnion₂_subset fun j hj => hF _ (hy j hj).1) hFf
  have k1 : α * θ ≤ (I.card : ℝ) * (1920 * δ ^ 3) := by
    have n0 : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
    have g1 : 40 * δ ^ 2 * (c + δ) ≤ 80 * δ ^ 2 * c := by
      have : 0 ≤ δ ^ 2 := by positivity
      nlinarith
    have g2 := mul_le_mul_of_nonneg_right (hn.trans (mul_le_mul_of_nonneg_left g1 n0)) hθ.le
    refine g2.trans (le_of_eq ?_)
    calc (I.card : ℝ) * (80 * δ ^ 2 * c) * θ = I.card * (80 * δ ^ 2 * (θ * c)) := by ring
      _ = _ := by rw [hcθ]; ring
  have k2 := mul_le_mul_of_nonneg_right k1 (sq_nonneg q)
  have k3 : 0 ≤ 1920 * δ ^ 3 := by positivity
  have k4 := mul_le_mul_of_nonneg_left fin k3
  have k5 : 0 ≤ 460 * r * δ ^ 2 * Λ := by positivity
  have k6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU k5) k3
  have k7 : 0 ≤ r * δ ^ 5 * Λ * volume.real F := by positivity
  nlinarith

open Classical in
set_option maxHeartbeats 1000000 in
/-- A dense shading has a tube with many points such that most tubes through them are locally dense. -/
theorem rich {δ r K l μ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 8 * δ ≤ r) (hr1 : r ≤ 1) (hK : 0 < K) (hl : 0 < l)
    (hlK : 49 * l ≤ K) (hμ : 0 < μ) (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))) (hne : V.Nonempty) (hV : ∀ v ∈ V, ‖v.2‖ = 1)
    (hY : ∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2)))
    (hM : ENNReal.ofReal (K * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v))
    (hm : ∀ v ∈ V, ∀ x ∈ Y v, ((V.filter fun w => x ∈ Y w).card : ℝ) ≤ 2 * μ) :
    ∃ w ∈ V, ∃ x₀ ∈ Y w, ∃ A ⊆ Y w, (∀ y ∈ A, ‖y - x₀‖ ≤ r) ∧ ENNReal.ofReal (l * r * δ ^ 2) ≤ volume A ∧
      ∀ y ∈ A, 2 * ((V.filter fun v => y ∈ Y v ∧ volume (Y v ∩ ball y r) < ENNReal.ofReal (l * r * δ ^ 2)).card : ℝ) < μ := by
  have hr0 : 0 < r := by linarith
  have hYf : ∀ v ∈ V, volume (Y v) ≠ ⊤ := fun v hv =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono (hY v hv).2).trans (tube_vol v.1 v.2 (hV v hv) hδ hδ1))
  obtain ⟨m, hmd⟩ : ∃ m : ENNReal, m = ENNReal.ofReal (l * r * δ ^ 2) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)), Z = fun v => {x | x ∈ Y v ∧ volume (Y v ∩ ball x r) < m} := ⟨_, rfl⟩
  have hZY : ∀ v, Z v ⊆ Y v := fun v x hx => by rw [hZ] at hx; exact hx.1
  have hZm : ∀ v ∈ V, MeasurableSet (Z v) := by
    intro v hv
    have hs : MeasurableSet {p : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) | p.2 ∈ Y v ∧ dist p.2 p.1 < r} :=
      (measurable_snd (hY v hv).1).inter (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
    have := measurable_measure_prodMk_left (ν := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) hs
    rw [hZ]
    exact (hY v hv).1.inter (measurableSet_lt this measurable_const)
  have six : ENNReal.ofReal (6 / r) * m = ENNReal.ofReal (6 * l * δ ^ 2) := by
    rw [hmd, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have hZv : ∀ v ∈ V, volume.real (Z v) ≤ 6 * l * δ ^ 2 := by
    intro v hv
    refine real_le (by positivity) ?_
    rw [← six, hZ]
    exact sparse v.1 v.2 hδ hr hr1 (hV v hv) (Y v) (hY v hv).2 m
  obtain ⟨B, hB⟩ : ∃ B : Set (EuclideanSpace ℝ (Fin 3)), B = {x | μ ≤ 2 * ∑ v ∈ V, (Z v).indicator (fun _ => (1 : ℝ)) x} := ⟨_, rfl⟩
  have hBm : MeasurableSet B := by
    rw [hB]
    exact measurableSet_le measurable_const ((Finset.measurable_fun_sum V fun v hv =>
      measurable_const.indicator (hZm v hv)).const_mul 2)
  have hBx : ∀ x, x ∈ B ↔ μ ≤ 2 * ((V.filter fun v => x ∈ Z v).card : ℝ) := by
    intro x
    rw [hB, Set.mem_setOf_eq]
    simp [Set.indicator_apply, Finset.sum_ite]
  have cnt : ∀ x, 1 * ((V.filter fun v => x ∈ Y v ∩ B).card : ℝ) ≤ 4 * ((V.filter fun v => x ∈ Z v).card : ℝ) := by
    intro x
    have p : (0 : ℝ) ≤ ((V.filter fun v => x ∈ Z v).card : ℝ) := Nat.cast_nonneg _
    by_cases hx : x ∈ B
    · have h1 := (hBx x).mp hx
      rcases (V.filter fun v => x ∈ Y v ∩ B).eq_empty_or_nonempty with h0 | ⟨v, hv⟩
      · rw [h0, Finset.card_empty, Nat.cast_zero]; linarith
      · rw [Finset.mem_filter] at hv
        have h2 := hm v hv.1 x hv.2.1
        have h3 : ((V.filter fun v => x ∈ Y v ∩ B).card : ℝ) ≤ ((V.filter fun w => x ∈ Y w).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Finset.monotone_filter_right V fun v _ h => h.1))
        linarith
    · have : (V.filter fun v => x ∈ Y v ∩ B) = ∅ := Finset.filter_eq_empty_iff.mpr fun v _ h => hx h.2
      rw [this, Finset.card_empty, Nat.cast_zero]; linarith
  have key := dbl V V (fun v => Y v ∩ B) Z (fun v hv => (hY v hv).1.inter hBm) hZm
    (fun v hv => measure_ne_top_of_subset Set.inter_subset_left (hYf v hv))
    (fun v hv => measure_ne_top_of_subset (hZY v) (hYf v hv)) (a := 1) (b := 4) (fun x => by convert cnt x)
  have hN : 0 < (V.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hZs : ∑ v ∈ V, volume.real (Z v) ≤ V.card * (6 * l * δ ^ 2) := by
    rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ hZv
  have hMr : K * (V.card : ℝ) * δ ^ 2 ≤ ∑ v ∈ V, volume.real (Y v) := by
    have e : ∑ v ∈ V, volume (Y v) = ENNReal.ofReal (∑ v ∈ V, volume.real (Y v)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
      exact Finset.sum_congr rfl fun v hv => (ENNReal.ofReal_toReal (hYf v hv)).symm
    rw [e] at hM
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => measureReal_nonneg)).mp hM
  have hsplit : ∀ v ∈ V, volume.real (Y v) = volume.real (Y v ∩ B) + volume.real (Y v \ B) := fun v hv =>
    (measureReal_inter_add_sdiff hBm (hYf v hv)).symm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib] at hMr
  have hd2 : 0 < δ ^ 2 := by positivity
  have hsum : ∑ _v ∈ V, (25 * l * δ ^ 2) ≤ ∑ v ∈ V, volume.real (Y v \ B) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hlK (mul_pos hN hd2).le
    linarith
  obtain ⟨w, hw, hwv⟩ := Finset.exists_le_of_sum_le hne hsum
  -- one dense point of `Y w \ B`
  have hx : ∃ x ∈ Y w \ B, m ≤ volume ((Y w \ B) ∩ ball x r) := by
    by_contra hcon
    push Not at hcon
    have h1 := sparse w.1 w.2 hδ hr hr1 (hV w hw) (Y w \ B) (Set.sdiff_subset.trans (hY w hw).2) m
    rw [six] at h1
    have h2 : {x | x ∈ Y w \ B ∧ volume ((Y w \ B) ∩ ball x r) < m} = Y w \ B := by
      ext x; exact ⟨fun h => h.1, fun h => ⟨h, hcon x h⟩⟩
    rw [h2] at h1
    have h3 := real_le (by positivity) h1
    have : 0 < l * δ ^ 2 := by positivity
    linarith
  obtain ⟨x₀, hx0, hxm⟩ := hx
  refine ⟨w, hw, x₀, hx0.1, (Y w \ B) ∩ ball x₀ r, fun y hy => hy.1.1, fun y hy => ?_, by rw [← hmd]; exact hxm, fun y hy => ?_⟩
  · have := mem_ball.mp hy.2
    rw [dist_eq_norm] at this
    exact this.le
  · have h1 := not_le.mp fun h => hy.1.2 ((hBx y).mpr h)
    have e : (V.filter fun v => y ∈ Z v) = V.filter fun v => y ∈ Y v ∧ volume (Y v ∩ ball y r) < m :=
      Finset.filter_congr fun v _ => by rw [hZ]; exact Iff.rfl
    rw [e] at h1
    rw [← hmd]
    exact h1

open Classical in
set_option maxHeartbeats 1000000 in
theorem grain (ε : ℝ) (hε : 0 < ε) (κ₁ : ℝ) (hκ₁ : 0 < κ₁) : ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
   ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))) (n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (μ : ℝ), V.Nonempty →
   (∀ v ∈ V, ‖v.2‖ = 1) → (∀ v ∈ V, ∀ w ∈ V, ‖v.2 - w.2‖ ≤ 1) →
   (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
   ENNReal.ofReal (δ ^ κ * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
   (∀ x, ‖n x‖ = 1) → (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ (1 - κ)) →
   (∀ v ∈ V, ∀ x ∈ Y v, ∀ w ∈ V, ∀ y ∈ Y w,
    ‖n x - n y‖ ≤ δ ^ (-κ) * (‖x - y‖ + δ) ∨ ‖n x + n y‖ ≤ δ ^ (-κ) * (‖x - y‖ + δ)) →
   (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
    ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤ (ρ / δ) ^ ε * δ ^ (-κ)) →
   δ ^ (-(ε - κ)) ≤ μ → (∀ v ∈ V, ∀ x ∈ Y v, μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧
    ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ) →
   ∃ v ∈ V, ∃ x ∈ Y v, ENNReal.ofReal (δ ^ (2 + κ₁)) ≤
    volume ((⋃ v ∈ V, Y v) ∩ {y | ‖y - x‖ ≤ δ ^ (1 / 2 : ℝ) ∧ |inner ℝ (y - x) (n x)| ≤ δ ^ (1 - κ₁)}) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = min (κ₁ / 8) (1 / 2) := ⟨_, rfl⟩
  have s0 : 0 < σ := by rw [hσ]; exact lt_min (by linarith) (by norm_num)
  have s1 : σ ≤ κ₁ / 8 := by rw [hσ]; exact min_le_left _ _
  have s2 : σ ≤ 1 / 2 := by rw [hσ]; exact min_le_right _ _
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (min (κ₁ / 40) (σ * ε / 4)) (1 / 2) := ⟨_, rfl⟩
  have k0 : 0 < κ := by rw [hκ]; exact lt_min (lt_min (by linarith) (by positivity)) (by norm_num)
  have k1 : κ ≤ κ₁ / 40 := by rw [hκ]; exact (min_le_left _ _).trans (min_le_left _ _)
  have k2 : κ ≤ σ * ε / 4 := by rw [hκ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have k3 : κ ≤ 1 / 2 := by rw [hκ]; exact min_le_right _ _
  obtain ⟨d₁, hd₁, G₁⟩ := small_pow (c := κ) (K := 49) k0 (by norm_num)
  obtain ⟨d₂, hd₂, G₂⟩ := small_pow (c := σ * ε / 2) (K := 8) (by positivity) (by norm_num)
  obtain ⟨d₃, hd₃, G₃⟩ := small_pow (c := κ₁ / 2) (K := 4 * 10 ^ 6) (by linarith) (by norm_num)
  obtain ⟨d₄, hd₄, G₄⟩ := small_pow (c := 1 / 2) (K := 16) (by norm_num) (by norm_num)
  obtain ⟨d₅, hd₅, G₅⟩ := harm_small κ k0
  refine ⟨κ, k0, by linarith, min (min d₁ d₂) (min (min d₃ d₄) (min d₅ 1)),
    lt_min (lt_min hd₁ hd₂) (lt_min (lt_min hd₃ hd₄) (lt_min hd₅ one_pos)), ?_⟩
  intro δ hδ hlt V Y n μ hne hV hVV hY hM hn hpl hlip hcap hμ hμY
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, ⟨l3, l4⟩, l5, l6⟩ := hlt
  have hδ1 : δ ≤ 1 := l6.le
  have hP : ∀ t : ℝ, 0 < δ ^ t := fun t => Real.rpow_pos_of_pos hδ _
  have hmono : ∀ s t : ℝ, s ≤ t → δ ^ t ≤ δ ^ s := fun s t h => Real.rpow_le_rpow_of_exponent_ge hδ hδ1 h
  have hadd : ∀ s t : ℝ, δ ^ (s + t) = δ ^ s * δ ^ t := fun s t => Real.rpow_add hδ s t
  have g1 := G₁ δ hδ l1
  have g2 := G₂ δ hδ l2
  have g3 := G₃ δ hδ l3
  have g4 := G₄ δ hδ l4
  have hμ0 : 0 < μ := (hP _).trans_le hμ
  have card_eq : ∀ p : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) → Prop, ({w | w ∈ V ∧ p w}.ncard : ℝ) = ((V.filter p).card : ℝ) := by
    intro p
    rw [← Set.ncard_coe_finset]
    congr 2
    ext w
    simp
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = δ ^ (1 / 2 : ℝ) / 2 := ⟨_, rfl⟩
  have hhalf : δ ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) = δ := by rw [← hadd, add_halves, Real.rpow_one]
  have hr2 : r * r = δ / 4 := by rw [hr]; linarith
  have hr0 : 0 < r := by rw [hr]; exact half_pos (hP _)
  have hrδ : 8 * δ ≤ r := by
    have := mul_le_mul_of_nonneg_right g4 (hP (1 / 2)).le
    rw [hr]; linarith
  have hr1 : r ≤ 1 := by
    have := Real.rpow_le_one hδ.le hδ1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [hr]; linarith
  have hl : 49 * δ ^ (2 * κ) ≤ δ ^ κ := by
    rw [two_mul, hadd]
    have := mul_le_mul_of_nonneg_right g1 (hP κ).le
    linarith
  obtain ⟨w, hw, x₀, hx₀, A, hAw, hAr, hAm, hAs⟩ := rich hδ hδ1 hrδ hr1 (hP κ) (hP (2 * κ)) hl hμ0 V Y hne hV hY hM
    fun v hv x hx => by rw [← card_eq]; exact (hμY v hv x hx).2
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = δ ^ (2 * κ) * r * δ ^ 2 := ⟨_, rfl⟩
  rw [← hq] at hAm hAs
  have hq0 : 0 < q := by rw [hq]; have := hP (2 * κ); positivity
  -- a dense transverse tube through each point of `A`
  have hcapb : (δ ^ σ / δ) ^ ε * δ ^ (-κ) ≤ μ / 8 := by
    have e : (δ ^ σ / δ) ^ ε * δ ^ (-κ) = δ ^ (σ * ε - 2 * κ) * δ ^ (-(ε - κ)) := by
      have : δ ^ σ / δ = δ ^ (σ - 1) := by rw [Real.rpow_sub hδ, Real.rpow_one]
      rw [this, ← Real.rpow_mul hδ.le, ← hadd, ← hadd]
      congr 1; ring
    have h1 := hmono (σ * ε / 2) (σ * ε - 2 * κ) (by linarith)
    have h2 : δ ^ (σ * ε - 2 * κ) ≤ 1 / 8 := by linarith
    rw [e]
    calc _ ≤ 1 / 8 * μ := mul_le_mul h2 hμ (hP _).le (by norm_num)
      _ = μ / 8 := by ring
  have hθδ : δ ≤ δ ^ σ := by
    have := hmono σ 1 (by linarith)
    rwa [Real.rpow_one] at this
  have hθ1 : δ ^ σ ≤ 1 := Real.rpow_le_one hδ.le hδ1 s0.le
  have hex : ∀ y, ∃ v, y ∈ A → v ∈ V ∧ y ∈ Y v ∧ ENNReal.ofReal q ≤ volume (Y v ∩ ball y r) ∧ δ ^ σ ≤ ‖w.2 - v.2‖ := by
    intro y
    by_cases hy : y ∈ A
    swap
    · exact ⟨0, fun h => absurd h hy⟩
    by_contra hcon
    push Not at hcon
    have h1 : μ ≤ ((V.filter fun v => y ∈ Y v).card : ℝ) := by
      have h := (hμY w hw y (hAw hy)).1
      rw [card_eq] at h
      convert h
    have h2 : 2 * ((V.filter fun v => y ∈ Y v ∧ volume (Y v ∩ ball y r) < ENNReal.ofReal q).card : ℝ) < μ := by
      convert hAs y hy
    have h3 : ((V.filter fun v => y ∈ Y v ∧ ‖v.2 - w.2‖ ≤ δ ^ σ).card : ℝ) ≤ μ / 8 := by
      have h := (hcap y w.2 (δ ^ σ) hθδ hθ1).trans hcapb
      rw [card_eq] at h
      refine (le_of_eq ?_).trans h
      congr!
    have h4 : (V.filter fun v => y ∈ Y v) ⊆ (V.filter fun v => y ∈ Y v ∧ volume (Y v ∩ ball y r) < ENNReal.ofReal q) ∪
        V.filter fun v => y ∈ Y v ∧ ‖v.2 - w.2‖ ≤ δ ^ σ := by
      intro v hv
      rw [Finset.mem_filter] at hv
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases lt_or_ge (volume (Y v ∩ ball y r)) (ENNReal.ofReal q) with h | h
      · exact Or.inl ⟨hv.1, hv.2, h⟩
      · refine Or.inr ⟨hv.1, hv.2, ?_⟩
        rw [norm_sub_rev]
        exact ((hcon v).2 hv.1 hv.2 h).le
    have h5 : ((V.filter fun v => y ∈ Y v).card : ℝ) ≤ (V.filter fun v => y ∈ Y v ∧ volume (Y v ∩ ball y r) < ENNReal.ofReal q).card +
        (V.filter fun v => y ∈ Y v ∧ ‖v.2 - w.2‖ ≤ δ ^ σ).card := by
      exact_mod_cast (Finset.card_le_card h4).trans (Finset.card_union_le _ _)
    linarith
  choose T hT using hex
  obtain ⟨F, hF⟩ : ∃ F : Set (EuclideanSpace ℝ (Fin 3)), F = (⋃ v ∈ V, Y v) ∩ {y | ‖y - x₀‖ ≤ δ ^ (1 / 2 : ℝ) ∧
    |inner ℝ (y - x₀) (n x₀)| ≤ δ ^ (1 - κ₁)} := ⟨_, rfl⟩
  have hFf : volume F ≠ ⊤ := by
    have hs : F ⊆ closedBall x₀ (δ ^ (1 / 2 : ℝ)) := fun z hz => by
      rw [hF] at hz
      exact mem_closedBall_iff_norm.mpr hz.2.1
    exact measure_ne_top_of_subset hs measure_closedBall_lt_top.ne
  have hplane : 7 * δ ^ (1 - κ) ≤ δ ^ (1 - κ₁) := by
    have e : δ ^ (1 - κ) = δ ^ (κ₁ - κ) * δ ^ (1 - κ₁) := by rw [← hadd]; congr 1; ring
    have h1 := hmono (κ₁ / 2) (κ₁ - κ) (by linarith)
    have h2 : 7 * δ ^ (κ₁ - κ) ≤ 1 := by linarith
    have := mul_le_mul_of_nonneg_right h2 (hP (1 - κ₁)).le
    rw [e]; linarith
  have hδκ : δ ≤ δ ^ (1 - κ) := by
    have := hmono (1 - κ) 1 (by linarith)
    rwa [Real.rpow_one] at this
  have hδk : δ * δ ^ (-κ) = δ ^ (1 - κ) := by
    rw [sub_eq_add_neg, hadd, Real.rpow_one]
  have hSF : ∀ y ∈ A, Y (T y) ∩ ball y r ⊆ F := by
    rintro y hy z ⟨hz, hzy⟩
    obtain ⟨hv, hyv, _, _⟩ := hT y hy
    have b1 : ‖z - y‖ ≤ r := (mem_ball_iff_norm.mp hzy).le
    have b2 := hAr y hy
    rw [hF]
    refine ⟨Set.mem_iUnion₂.mpr ⟨T y, hv, hz⟩, ?_, ?_⟩
    · rw [show z - x₀ = (z - y) + (y - x₀) by abel]
      refine (norm_add_le _ _).trans ?_
      rw [hr] at b1 b2; linarith
    · have c1 := near_plane (T y).1 (T y).2 y z (n y) (hV _ hv) (hn y) (by linarith) ((hY _ hv).2 hyv) ((hY _ hv).2 hz) b1
        (hpl _ hv y hyv)
      have c2 := near_plane w.1 w.2 x₀ y (n x₀) (hV _ hw) (hn x₀) (by linarith) ((hY _ hw).2 hx₀) ((hY _ hw).2 (hAw hy)) b2
        (hpl _ hw x₀ hx₀)
      have c3 : δ ^ (-κ) * (‖y - x₀‖ + δ) ≤ δ ^ (-κ) * (2 * r) :=
        mul_le_mul_of_nonneg_left (by linarith) (hP _).le
      have c4 := inner_flip (z - y) (n y) (n x₀) ((hlip _ hv y hyv w hw x₀ hx₀).imp (fun h => h.trans c3) fun h => h.trans c3)
      have c5 := mul_le_mul_of_nonneg_right b1 (mul_nonneg (hP (-κ)).le (by linarith : 0 ≤ 2 * r))
      have c6 : r * (δ ^ (-κ) * (2 * r)) = δ ^ (1 - κ) / 2 := by
        rw [← hδk]
        calc r * (δ ^ (-κ) * (2 * r)) = 2 * (r * r) * δ ^ (-κ) := by ring
          _ = _ := by rw [hr2]; ring
      have c7 := mul_le_mul_of_nonneg_right hr1 (hP (1 - κ)).le
      have e : (inner ℝ (z - x₀) (n x₀) : ℝ) = inner ℝ (z - y) (n x₀) + inner ℝ (y - x₀) (n x₀) := by
        rw [← inner_add_left]; congr 1; abel
      rw [e]
      have c8 : 2 * r ≤ 1 := by
        have := Real.rpow_le_one hδ.le hδ1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        rw [hr]; linarith
      have c9 := mul_le_mul_of_nonneg_right c8 (hP (1 - κ)).le
      refine (abs_add_le _ _).trans ?_
      linarith
  have main := fill w.1 w.2 (hV w hw) hδ hδ1 (by linarith : 2 * δ ≤ r) (hP σ) hθ1 hq0 (hP (-κ)) (G₅ δ hδ l5) A
    (hAw.trans (hY w hw).2) hAm T (fun y => Y (T y) ∩ ball y r)
    (fun y hy => ⟨hV _ (hT y hy).1, hVV _ hw _ (hT y hy).1, (hT y hy).2.2.2⟩)
    (fun y hy => (hY _ (hT y hy).1).2 (hT y hy).2.1)
    (fun y hy => Set.inter_subset_left.trans (hY _ (hT y hy).1).2)
    (fun y hy => (hY _ (hT y hy).1).1.inter measurableSet_ball)
    (fun y hy z hz => (mem_ball_iff_norm.mp hz.2).le)
    (fun y hy => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top_of_subset (hSF y hy) hFf)).mp (hT y hy).2.2.1)
    (fun y hy y' hy' => hVV _ (hT y hy).1 _ (hT y' hy').1) F hSF hFf
  refine ⟨w, hw, x₀, hx₀, ?_⟩
  rw [← hF, ENNReal.ofReal_le_iff_le_toReal hFf]
  change δ ^ (2 + κ₁) ≤ volume.real F
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = volume.real F := ⟨_, rfl⟩
  rw [← hU] at main ⊢
  have m1 : δ ^ (6 * κ + σ) * δ ^ 2 ≤ 4 * 10 ^ 6 * δ ^ (-κ) * U := by
    have e6 : δ ^ (6 * κ + σ) = δ ^ (2 * κ) * δ ^ (2 * κ) * δ ^ (2 * κ) * δ ^ σ := by
      rw [← hadd, ← hadd, ← hadd]; congr 1; ring
    have p : 0 < r * δ ^ 5 := by positivity
    refine le_of_mul_le_mul_left ?_ p
    calc r * δ ^ 5 * (δ ^ (6 * κ + σ) * δ ^ 2) = 4 * (q * δ ^ σ * q ^ 2) := by
          rw [hq, e6]
          have : δ = 4 * (r * r) := by rw [hr2]; ring
          calc _ = r * δ ^ 6 * (δ ^ (2 * κ) * δ ^ (2 * κ) * δ ^ (2 * κ) * δ ^ σ) * δ := by ring
            _ = r * δ ^ 6 * (δ ^ (2 * κ) * δ ^ (2 * κ) * δ ^ (2 * κ) * δ ^ σ) * (4 * (r * r)) := by rw [← this]
            _ = _ := by ring
      _ ≤ 4 * (10 ^ 6 * r * δ ^ 5 * δ ^ (-κ) * U) := by linarith
      _ = _ := by ring
  have m2 : δ ^ (7 * κ + σ + 2) ≤ 4 * 10 ^ 6 * U := by
    have := mul_le_mul_of_nonneg_left m1 (hP κ).le
    have e1 : δ ^ κ * δ ^ (-κ) = 1 := by rw [← hadd, add_neg_cancel, Real.rpow_zero]
    have e2 : δ ^ (7 * κ + σ + 2) = δ ^ κ * (δ ^ (6 * κ + σ) * δ ^ 2) := by
      rw [← Real.rpow_natCast, ← hadd, ← hadd]; congr 1; push_cast; ring
    rw [e2]
    refine this.trans (le_of_eq ?_)
    calc δ ^ κ * (4 * 10 ^ 6 * δ ^ (-κ) * U) = 4 * 10 ^ 6 * (δ ^ κ * δ ^ (-κ)) * U := by ring
      _ = _ := by rw [e1, mul_one]
  have m3 : δ ^ (2 + κ₁) * (4 * 10 ^ 6) ≤ δ ^ (7 * κ + σ + 2) := by
    have e1 : δ ^ (2 + κ₁) = δ ^ (κ₁ / 2) * δ ^ (2 + κ₁ / 2) := by rw [← hadd]; congr 1; ring
    have := mul_le_mul_of_nonneg_right g3 (hP (2 + κ₁ / 2)).le
    have := hmono (7 * κ + σ + 2) (2 + κ₁ / 2) (by linarith)
    rw [e1]; linarith
  linarith

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun ε hε κ₁ hκ₁ => OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1.grain ε hε κ₁ hκ₁
