import OMAReductions.R_Erdos99_erdos_99_R2_H2_R1_H2_R1
import Mathlib

/-
Planar face inventory for triangle-free unit-distance graphs in `ℝ²`.
-/

namespace OMA.Proof_Erdos99_R2_H2_R1_H2_R1_H1

open EuclideanGeometry Metric Finset Filter MeasureTheory
open scoped InnerProductSpace Classical Topology

private abbrev det2 (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0

private noncomputable def rot90 (u : ℝ²) : ℝ² := WithLp.toLp 2 ![-u 1, u 0]

private def toC (u : ℝ²) : ℂ := ⟨u 0, u 1⟩

private lemma inner_eq_coords (u v : ℝ²) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_eq_coords (u : ℝ²) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coords]
  ring

private lemma rot90_coords (u : ℝ²) :
    rot90 u 0 = -u 1 ∧ rot90 u 1 = u 0 := ⟨rfl, rfl⟩

private lemma norm_rot90 (u : ℝ²) : ‖rot90 u‖ = ‖u‖ := by
  have hsq : ‖rot90 u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq_coords, norm_sq_eq_coords, (rot90_coords u).1, (rot90_coords u).2]; ring
  nlinarith [norm_nonneg (rot90 u), norm_nonneg u]

private lemma toC_ne_zero {u : ℝ²} (hu : u ≠ 0) : toC u ≠ 0 := by
  intro h
  apply hu
  ext i; fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

private lemma toC_normSq (u : ℝ²) : Complex.normSq (toC u) = ‖u‖ ^ 2 := by
  dsimp only [toC]
  rw [Complex.normSq_mk, norm_sq_eq_coords]
  ring

private lemma toC_norm (u : ℝ²) : ‖toC u‖ = ‖u‖ := by
  have hsq : ‖toC u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, toC_normSq]
  nlinarith [norm_nonneg (toC u), norm_nonneg u]

private lemma toC_sub (u v : ℝ²) : toC (u - v) = toC u - toC v := by
  apply Complex.ext <;> simp [toC]

private lemma toC_add (u v : ℝ²) : toC (u + v) = toC u + toC v := by
  apply Complex.ext <;> simp [toC]

private lemma toC_smul (r : ℝ) (u : ℝ²) : toC (r • u) = (r : ℂ) * toC u := by
  apply Complex.ext <;> simp [toC]

private lemma toC_rot90 (u : ℝ²) : toC (rot90 u) = Complex.I * toC u := by
  apply Complex.ext <;> simp [toC, (rot90_coords u).1, (rot90_coords u).2]

private lemma toC_div_re (z u : ℝ²) :
    (toC z / toC u).re = inner ℝ z u / ‖u‖ ^ 2 := by
  rw [Complex.div_re, toC_normSq, inner_eq_coords]; simp only [toC]; ring

private lemma toC_div_im (z w : ℝ²) :
    (toC w / toC z).im = det2 z w / ‖z‖ ^ 2 := by
  rw [Complex.div_im, toC_normSq, det2]; simp only [toC]; ring

private lemma det2_cyclic (a b c : ℝ²) :
    det2 (b - a) (c - a) = det2 (c - b) (a - b) := by
  dsimp only [det2]; simp only [PiLp.sub_apply]; ring

/- Section 1: Convex hull extreme points, CCW ordering, and Barbier bound `b ≤ π D` -/

/-- Every extreme point `p ∈ X` of `convexHull ℝ X` (when `|X| ≥ 2`) has a strict outward normal
separating `p` from all other points of `X`. -/
private lemma strict_support_extreme {X : Finset ℝ²} {p : ℝ²}
    (hpX : p ∈ X) (hpB : p ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set ℝ²)))
    (hcard : 2 ≤ X.card) :
    ∃ u : ℝ², u ≠ 0 ∧ ∀ x ∈ X, x ≠ p → inner ℝ (x - p) u < 0 := by
  let Y : Finset ℝ² := X.erase p
  have hY_ne : Y.Nonempty := by
    have : 1 ≤ Y.card := by rw [Finset.card_erase_of_mem hpX]; omega
    exact Finset.card_pos.mp (by omega)
  let K : Set ℝ² := convexHull ℝ (Y : Set ℝ²)
  have hp_not_K : p ∉ K := by
    intro hpK
    dsimp only [K] at hpK
    rw [Finset.convexHull_eq] at hpK
    obtain ⟨w, hw0, hw1, hsum⟩ := hpK
    have hex_pos : ∃ y ∈ Y, 0 < w y := by
      by_contra hall
      push Not at hall
      have h0 : ∑ y ∈ Y, w y = 0 :=
        Finset.sum_eq_zero fun y hy => le_antisymm (hall y hy) (hw0 y hy)
      linarith
    obtain ⟨y₀, hy₀Y, hw₀_pos⟩ := hex_pos
    have hy₀_ne : y₀ ≠ p := (Finset.mem_erase.mp hy₀Y).1
    have hy₀X : y₀ ∈ X := (Finset.mem_erase.mp hy₀Y).2
    have hw₀_le : w y₀ ≤ 1 := by
      calc w y₀ ≤ ∑ y ∈ Y, w y := Finset.single_le_sum hw0 hy₀Y
        _ = 1 := hw1
    rcases eq_or_lt_of_le hw₀_le with hw₀_eq | hw₀_lt
    · have hrest : ∀ y ∈ Y, y ≠ y₀ → w y = 0 := by
        intro y hy hne
        have hsum_er : ∑ z ∈ Y.erase y₀, w z = 0 := by
          have := Finset.add_sum_erase Y w hy₀Y
          linarith
        have hle : w y ≤ ∑ z ∈ Y.erase y₀, w z :=
          Finset.single_le_sum (fun z hz => hw0 z (Finset.mem_erase.mp hz).2)
            (Finset.mem_erase.mpr ⟨hne, hy⟩)
        linarith [hw0 y hy]
      have hp_eq : p = y₀ := by
        rw [← hsum, Finset.centerMass_eq_of_sum_1 _ id hw1]
        rw [← Finset.add_sum_erase _ _ hy₀Y, hw₀_eq, one_smul]
        have h0 : ∑ z ∈ Y.erase y₀, w z • z = 0 := Finset.sum_eq_zero fun z hz => by
          rw [hrest z (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1, zero_smul]
        simp only [id_eq] at h0 ⊢
        rw [h0, add_zero]
      exact hy₀_ne hp_eq.symm
    · -- Write p as a strict convex combination of y₀ and the center of mass of Y \ {y₀}
      let s := 1 - w y₀
      have hs_pos : 0 < s := by dsimp only [s]; linarith
      have hsum_er : ∑ z ∈ Y.erase y₀, w z = s := by
        have := Finset.add_sum_erase Y w hy₀Y
        dsimp only [s]; linarith
      let q : ℝ² := (Y.erase y₀).centerMass w id
      have hq_mem : q ∈ convexHull ℝ (X : Set ℝ²) := by
        refine Finset.centerMass_mem_convexHull (Y.erase y₀)
          (fun z hz => hw0 z (Finset.mem_erase.mp hz).2) (by rw [hsum_er]; exact hs_pos) ?_
        intro z hz
        exact Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
      have hp_open : p ∈ openSegment ℝ y₀ q := by
        refine ⟨w y₀, s, hw₀_pos, hs_pos, by dsimp only [s]; ring, ?_⟩
        rw [← hsum, Finset.centerMass_eq_of_sum_1 _ id hw1, ← Finset.add_sum_erase _ _ hy₀Y]
        simp only [id_eq]
        congr 1
        dsimp only [q]
        rw [Finset.centerMass, hsum_er, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
        simp only [id_eq]
      have hy₀_hull : y₀ ∈ convexHull ℝ (X : Set ℝ²) := subset_convexHull ℝ _ hy₀X
      exact hy₀_ne (hpB.2 hy₀_hull hq_mem hp_open)
  have hK_comp : IsCompact K := Set.Finite.isCompact_convexHull (𝕜 := ℝ) Y.finite_toSet
  have hK_ne : K.Nonempty := hY_ne.to_set.mono (subset_convexHull ℝ _)
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  obtain ⟨z₀, hz₀K, hmin⟩ := hK_comp.exists_isMinOn hK_ne
    ((continuous_const.sub continuous_id).norm.pow 2).continuousOn
  let u : ℝ² := p - z₀
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr fun h => hp_not_K (h ▸ hz₀K)
  have hu_sq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  refine ⟨u, hu_ne, fun x hxX hxp => ?_⟩
  have hxK : x ∈ K := subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxp, hxX⟩))
  have hge : ‖u‖ ^ 2 ≤ inner ℝ (p - x) u := by
    by_contra hlt
    push Not at hlt
    set d : ℝ² := z₀ - x
    have hdu : inner ℝ d u < 0 := by
      have : p - x = u + d := by dsimp only [u, d]; abel
      rw [this, inner_add_left, real_inner_self_eq_norm_sq] at hlt
      linarith
    let t : ℝ := min 1 (-inner ℝ d u / (‖d‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le2 : t ≤ -inner ℝ d u / (‖d‖ ^ 2 + 1) := min_le_right _ _
    let z' : ℝ² := (1 - t) • z₀ + t • x
    have hz'K : z' ∈ K := hK_conv hz₀K hxK (by linarith) ht_pos.le (by ring)
    have hdiff : p - z' = u + t • d := by
      ext i
      dsimp only [z', u, d]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hle_min : ‖p - z₀‖ ^ 2 ≤ ‖p - z'‖ ^ 2 := hmin hz'K
    rw [hdiff, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le,
      inner_smul_right, real_inner_comm d u] at hle_min
    have hsq : t * (‖d‖ ^ 2 + 1) ≤ -inner ℝ d u := (le_div_iff₀ (by positivity)).mp ht_le2
    have hstrict : 2 * t * inner ℝ d u + t ^ 2 * ‖d‖ ^ 2 < 0 := by nlinarith [sq_nonneg ‖d‖]
    change ‖u‖ ^ 2 ≤ _ at hle_min
    nlinarith
  have hneg : inner ℝ (x - p) u = -inner ℝ (p - x) u := by rw [← inner_neg_left, neg_sub]
  linarith

/-- Any non-collinear finite set in `ℝ²` has at least 3 extreme points of its convex hull. -/
private lemma extreme_card_ge_three {X : Finset ℝ²} (hnc : ¬ Collinear ℝ (X : Set ℝ²)) :
    3 ≤ (X.filter fun x => x ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set ℝ²))).card := by
  let V := X.filter fun x => x ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set ℝ²))
  have hK_eq : convexHull ℝ (X : Set ℝ²) = convexHull ℝ (V : Set ℝ²) := by
    have hcomp : IsCompact (convexHull ℝ (X : Set ℝ²)) :=
      Set.Finite.isCompact_convexHull (𝕜 := ℝ) X.finite_toSet
    have hkm := closure_convexHull_extremePoints hcomp (convex_convexHull ℝ _)
    have hsub_ext : Set.extremePoints ℝ (convexHull ℝ (X : Set ℝ²)) = (V : Set ℝ²) := by
      ext x
      simp only [V, Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun h => ⟨Finset.mem_coe.mp (extremePoints_convexHull_subset h), h⟩, fun h => h.2⟩
    rw [hsub_ext] at hkm
    rw [← hkm, (Set.Finite.isCompact_convexHull (𝕜 := ℝ) V.finite_toSet).isClosed.closure_eq]
  change 3 ≤ V.card
  by_contra hlt
  push Not at hlt
  apply hnc
  have hsub : (X : Set ℝ²) ⊆ convexHull ℝ (V : Set ℝ²) := hK_eq ▸ subset_convexHull ℝ _
  have hK_col : Collinear ℝ (convexHull ℝ (V : Set ℝ²)) := by
    have hle2 : V.card ≤ 2 := by omega
    rcases Nat.eq_zero_or_pos V.card with h0 | hpos
    · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty, convexHull_empty]
      exact collinear_empty ℝ ℝ²
    · by_cases h1 : V.card = 1
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
        rw [hx, Finset.coe_singleton, convexHull_singleton]
        exact collinear_singleton ℝ x
      · have h2 : V.card = 2 := by omega
        obtain ⟨x, y, _, hxy⟩ := Finset.card_eq_two.mp h2
        rw [hxy, Finset.coe_pair, convexHull_pair]
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨x, y - x, fun z hz => ?_⟩
        obtain ⟨α, β, _, _, hαβ, rfl⟩ := hz
        refine ⟨β, ?_⟩
        rw [vadd_eq_add]
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination (x i) * hαβ
  exact hK_col.subset hsub

/-- Any three distinct points with strict outward normals in `X` are non-collinear (`det2 ≠ 0`). -/
private lemma det2_ne_zero_of_strict_support {X : Finset ℝ²} {a b c : ℝ²}
    (haX : a ∈ X) (hbX : b ∈ X) (hcX : c ∈ X)
    (haS : ∃ u : ℝ², ∀ x ∈ X, x ≠ a → inner ℝ (x - a) u < 0)
    (hbS : ∃ u : ℝ², ∀ x ∈ X, x ≠ b → inner ℝ (x - b) u < 0)
    (hcS : ∃ u : ℝ², ∀ x ∈ X, x ≠ c → inner ℝ (x - c) u < 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    det2 (b - a) (c - a) ≠ 0 := by
  intro hdet
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hex_t : ∃ t : ℝ, c - a = t • (b - a) := by
    by_cases h0 : (b - a) 0 ≠ 0
    · refine ⟨(c - a) 0 / (b - a) 0, ?_⟩
      ext i; fin_cases i
      · change (c - a) 0 = (c - a) 0 / (b - a) 0 * (b - a) 0
        exact (div_mul_cancel₀ _ h0).symm
      · change (c - a) 1 = (c - a) 0 / (b - a) 0 * (b - a) 1
        dsimp only [det2] at hdet
        apply mul_right_cancel₀ h0
        have hc : (c - a) 0 / (b - a) 0 * (b - a) 0 = (c - a) 0 := div_mul_cancel₀ _ h0
        calc (c - a) 1 * (b - a) 0 = (c - a) 0 * (b - a) 1 := by linarith
          _ = (c - a) 0 / (b - a) 0 * (b - a) 1 * (b - a) 0 := by linear_combination -(b - a) 1 * hc
    · push Not at h0
      have h1 : (b - a) 1 ≠ 0 := by
        intro h1; apply hba_ne; ext i; fin_cases i <;> assumption
      refine ⟨(c - a) 1 / (b - a) 1, ?_⟩
      ext i; fin_cases i
      · change (c - a) 0 = (c - a) 1 / (b - a) 1 * (b - a) 0
        dsimp only [det2] at hdet; rw [h0] at hdet ⊢
        have hc0 : (c - a) 0 = 0 := (mul_eq_zero.mp (by linarith : (b - a) 1 * (c - a) 0 = 0)).resolve_left h1
        simp [hc0]
      · change (c - a) 1 = (c - a) 1 / (b - a) 1 * (b - a) 1
        exact (div_mul_cancel₀ _ h1).symm
  obtain ⟨t, ht⟩ := hex_t
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · obtain ⟨ua, hua⟩ := haS
    have h1 := hua b hbX hab.symm
    have h2 := hua c hcX hac.symm
    rw [ht, inner_smul_left] at h2; simp only [conj_trivial] at h2; nlinarith
  · simp at ht; exact hac (sub_eq_zero.mp ht).symm
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · obtain ⟨uc, huc⟩ := hcS
      have h1 := huc a haX hac
      have h2 := huc b hbX hbc
      have hcomb : (1 - t) • (a - c) + t • (b - c) = 0 := by
        ext i; have hi := congrArg (fun z : ℝ² => z i) ht
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
        linarith
      have h0 : inner ℝ ((1 - t) • (a - c) + t • (b - c)) uc = 0 := by rw [hcomb, inner_zero_left]
      rw [inner_add_left, inner_smul_left, inner_smul_left] at h0; simp only [conj_trivial] at h0; nlinarith
    · simp only [one_smul] at ht; exact hbc (sub_left_inj.mp ht).symm
    · obtain ⟨ub, hub⟩ := hbS
      have h1 := hub a haX hab
      have h2 := hub c hcX hbc.symm
      have hcomb : (t - 1) • (a - b) + (c - b) = 0 := by
        ext i; have hi := congrArg (fun z : ℝ² => z i) ht
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
        linarith
      have h0 : inner ℝ ((t - 1) • (a - b) + (c - b)) ub = 0 := by rw [hcomb, inner_zero_left]
      rw [inner_add_left, inner_smul_left] at h0; simp only [conj_trivial] at h0; nlinarith

/-- Strict counterclockwise convex ordering of any subset `V ⊆ X` whose points have strict outward
supporting normals separating them from `X`. -/
private lemma convex_ccw_ordering_support {X V : Finset ℝ²}
    (hV_sub : V ⊆ X)
    (hsup : ∀ p ∈ V, ∃ u : ℝ², u ≠ 0 ∧ ∀ x ∈ X, x ≠ p → inner ℝ (x - p) u < 0)
    (hk3 : 3 ≤ V.card) :
    ∃ v : Fin V.card ≃ ↥V,
      ∀ i j l : Fin V.card, i < j → j < l →
        0 < det2 ((v j).1 - (v i).1) ((v l).1 - (v i).1) := by
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < V.card)
  obtain ⟨u₀, hu₀_ne, hu₀⟩ := hsup p₀ hp₀
  have hu₀_sq : 0 < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₀_ne)
  let R := V.erase p₀
  have hR_card : R.card = V.card - 1 := Finset.card_erase_of_mem hp₀
  let yC : ℝ² → ℝ := fun z => -inner ℝ (z - p₀) u₀
  let xC : ℝ² → ℝ := fun z => det2 u₀ (z - p₀)
  let slope : ℝ² → ℝ := fun z => -xC z / yC z
  have hyC_pos : ∀ z ∈ R, 0 < yC z := by
    intro z hz
    have := hu₀ z (hV_sub (Finset.mem_erase.mp hz).2) (Finset.mem_erase.mp hz).1
    dsimp only [yC]; linarith
  have hdet_slope : ∀ a b : ℝ²,
      det2 (a - p₀) (b - p₀) * ‖u₀‖ ^ 2 = xC a * yC b - yC a * xC b := by
    intro a b
    dsimp only [xC, yC, det2]
    rw [inner_eq_coords, inner_eq_coords, norm_sq_eq_coords]
    simp only [PiLp.sub_apply]; ring
  let eR : Fin R.card ≃ ↥R := R.equivFin.symm
  let key : Fin R.card → ℝ := fun i => slope (eR i).1
  let σ : Fin R.card ≃ ↥R := (Tuple.sort key).trans eR
  have hσ_mono : Monotone (fun i : Fin R.card => slope (σ i).1) := Tuple.monotone_sort key
  have hσ_strict : ∀ i j : Fin R.card, i < j → 0 < det2 ((σ i).1 - p₀) ((σ j).1 - p₀) := by
    intro i j hij
    have hne : (σ i).1 ≠ (σ j).1 := fun h => hij.ne (σ.injective (Subtype.ext h))
    have hne0i : (σ i).1 ≠ p₀ := (Finset.mem_erase.mp (σ i).2).1
    have hne0j : (σ j).1 ≠ p₀ := (Finset.mem_erase.mp (σ j).2).1
    have hdet_ne : det2 ((σ i).1 - p₀) ((σ j).1 - p₀) ≠ 0 :=
      det2_ne_zero_of_strict_support (hV_sub hp₀) (hV_sub (Finset.mem_erase.mp (σ i).2).2)
        (hV_sub (Finset.mem_erase.mp (σ j).2).2)
        ⟨u₀, hu₀⟩
        (let ⟨u, _, hu⟩ := hsup _ (Finset.mem_erase.mp (σ i).2).2; ⟨u, hu⟩)
        (let ⟨u, _, hu⟩ := hsup _ (Finset.mem_erase.mp (σ j).2).2; ⟨u, hu⟩)
        hne0i.symm hne0j.symm hne
    have hle : slope (σ i).1 ≤ slope (σ j).1 := hσ_mono hij.le
    have hyi : 0 < yC (σ i).1 := hyC_pos _ (σ i).2
    have hyj : 0 < yC (σ j).1 := hyC_pos _ (σ j).2
    have hcross_ge : 0 ≤ xC (σ i).1 * yC (σ j).1 - yC (σ i).1 * xC (σ j).1 := by
      dsimp only [slope] at hle; rw [div_le_div_iff₀ hyi hyj] at hle; linarith
    have heq := hdet_slope (σ i).1 (σ j).1
    have hge : 0 ≤ det2 ((σ i).1 - p₀) ((σ j).1 - p₀) := by nlinarith
    exact lt_of_le_of_ne hge hdet_ne.symm
  let vFun : Fin V.card → ↥V := fun i =>
    if h0 : i.val = 0 then ⟨p₀, hp₀⟩
    else ⟨(σ ⟨i.val - 1, by omega⟩).1, (Finset.mem_erase.mp (σ ⟨i.val - 1, by omega⟩).2).2⟩
  have hv_inj : Function.Injective vFun := by
    intro i j heq
    dsimp only [vFun] at heq
    split_ifs at heq with hi hj hj
    · exact Fin.ext (by omega)
    · exfalso; exact (Finset.mem_erase.mp (σ ⟨j.val - 1, by omega⟩).2).1 (congrArg Subtype.val heq).symm
    · exfalso; exact (Finset.mem_erase.mp (σ ⟨i.val - 1, by omega⟩).2).1 (congrArg Subtype.val heq)
    · have h1 : σ ⟨i.val - 1, by omega⟩ = σ ⟨j.val - 1, by omega⟩ :=
        Subtype.ext (congrArg (Subtype.val : ↥V → ℝ²) heq)
      have h2 := congrArg Fin.val (σ.injective h1); dsimp at h2; exact Fin.ext (by omega)
  have hcard_eq : Fintype.card (Fin V.card) = Fintype.card ↥V := by
    rw [Fintype.card_fin, Fintype.card_coe]
  let v : Fin V.card ≃ ↥V :=
    Equiv.ofBijective vFun ((Fintype.bijective_iff_injective_and_card vFun).mpr ⟨hv_inj, hcard_eq⟩)
  have hv0 : (v ⟨0, by omega⟩).1 = p₀ := by simp [v, vFun]
  have hv_succ : ∀ (i : Fin V.card) (hi : i.val ≠ 0),
      (v i).1 = (σ ⟨i.val - 1, by omega⟩).1 := by
    intro i hi; change (vFun i).1 = _; simp only [vFun, dif_neg hi]
  refine ⟨v, ?_⟩
  intro i j l hij hjl
  by_cases hi0 : i.val = 0
  · have hi_eq : (v i).1 = p₀ := by have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this, hv0]
    rw [hi_eq, hv_succ j (by omega), hv_succ l (by omega)]
    exact hσ_strict ⟨j.val - 1, by omega⟩ ⟨l.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
  · have hj0 : j.val ≠ 0 := by omega
    have hl0 : l.val ≠ 0 := by omega
    have h0i : 0 < det2 ((v i).1 - p₀) ((v j).1 - p₀) := by
      rw [hv_succ i hi0, hv_succ j hj0]
      exact hσ_strict ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    have h0j : 0 < det2 ((v j).1 - p₀) ((v l).1 - p₀) := by
      rw [hv_succ j hj0, hv_succ l hl0]
      exact hσ_strict ⟨j.val - 1, by omega⟩ ⟨l.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    have h0il : 0 < det2 ((v i).1 - p₀) ((v l).1 - p₀) := by
      rw [hv_succ i hi0, hv_succ l hl0]
      exact hσ_strict ⟨i.val - 1, by omega⟩ ⟨l.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    let Δ := det2 ((v i).1 - p₀) ((v l).1 - p₀)
    let α := det2 ((v j).1 - p₀) ((v l).1 - p₀) / Δ
    let β := det2 ((v i).1 - p₀) ((v j).1 - p₀) / Δ
    have hα : 0 < α := div_pos h0j h0il
    have hβ : 0 < β := div_pos h0i h0il
    have hcramer : (v j).1 - p₀ = α • ((v i).1 - p₀) + β • ((v l).1 - p₀) := by
      have hΔ_ne : Δ ≠ 0 := h0il.ne'
      ext m; apply mul_right_cancel₀ hΔ_ne
      fin_cases m
      · change ((v j).1 - p₀) 0 * Δ = (α • ((v i).1 - p₀) + β • ((v l).1 - p₀)) 0 * Δ
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, add_mul,
          mul_right_comm _ _ Δ]
        dsimp only [α, β]; rw [div_mul_cancel₀ _ hΔ_ne, div_mul_cancel₀ _ hΔ_ne]
        dsimp only [Δ, det2]; simp only [PiLp.sub_apply]; ring
      · change ((v j).1 - p₀) 1 * Δ = (α • ((v i).1 - p₀) + β • ((v l).1 - p₀)) 1 * Δ
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, add_mul,
          mul_right_comm _ _ Δ]
        dsimp only [α, β]; rw [div_mul_cancel₀ _ hΔ_ne, div_mul_cancel₀ _ hΔ_ne]
        dsimp only [Δ, det2]; simp only [PiLp.sub_apply]; ring
    have hsum_gt : 1 < α + β := by
      by_contra hle; push Not at hle
      obtain ⟨uj, _, huj⟩ := hsup (v j).1 (v j).2
      have hne0 : p₀ ≠ (v j).1 := fun h => by
        have h' := congrArg Fin.val (v.injective (Subtype.ext (hv0.trans h))); dsimp at h'; omega
      have hnei : (v i).1 ≠ (v j).1 := fun h => hij.ne (v.injective (Subtype.ext h))
      have hnel : (v l).1 ≠ (v j).1 := fun h => hjl.ne' (v.injective (Subtype.ext h))
      have hs0 := huj p₀ (hV_sub hp₀) hne0
      have hsi := huj (v i).1 (hV_sub (v i).2) hnei
      have hsl := huj (v l).1 (hV_sub (v l).2) hnel
      have hcomb : (1 - α - β) • (p₀ - (v j).1) + α • ((v i).1 - (v j).1) +
          β • ((v l).1 - (v j).1) = 0 := by
        ext m; have hm := congrArg (fun z : ℝ² => z m) hcramer
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hm ⊢
        linarith
      have h0 : inner ℝ ((1 - α - β) • (p₀ - (v j).1) + α • ((v i).1 - (v j).1) +
          β • ((v l).1 - (v j).1)) uj = 0 := by rw [hcomb, inner_zero_left]
      rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left] at h0
      simp only [conj_trivial] at h0; nlinarith
    have hdet_eq : det2 ((v j).1 - (v i).1) ((v l).1 - (v i).1) = (α + β - 1) * Δ := by
      have h0 := congrArg (fun z : ℝ² => z 0) hcramer
      have h1 := congrArg (fun z : ℝ² => z 1) hcramer
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
      dsimp only [Δ, det2]; simp only [PiLp.sub_apply]
      have hj0' : (v j).1 0 - (v i).1 0 = (α - 1) * ((v i).1 0 - p₀ 0) + β * ((v l).1 0 - p₀ 0) := by linarith
      have hj1' : (v j).1 1 - (v i).1 1 = (α - 1) * ((v i).1 1 - p₀ 1) + β * ((v l).1 1 - p₀ 1) := by linarith
      have hl0' : (v l).1 0 - (v i).1 0 = ((v l).1 0 - p₀ 0) - ((v i).1 0 - p₀ 0) := by ring
      have hl1' : (v l).1 1 - (v i).1 1 = ((v l).1 1 - p₀ 1) - ((v i).1 1 - p₀ 1) := by ring
      rw [hj0', hj1', hl0', hl1']; ring
    rw [hdet_eq]; exact mul_pos (by linarith) h0il

/-- Diagonals of a strictly convex quadrilateral `(a, b, c, d)` intersect in their open interiors. -/
private lemma convex_quad_diagonals_meet {a b c d : ℝ²}
    (h1 : 0 < det2 (b - a) (c - a)) (h2 : 0 < det2 (b - a) (d - a))
    (h3 : 0 < det2 (c - a) (d - a)) (h4 : 0 < det2 (c - b) (d - b)) :
    ∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
      (1 - t) • a + t • c = (1 - s) • b + s • d := by
  let Δ := det2 (c - a) (d - a) + det2 (b - a) (c - a)
  have hΔ_pos : 0 < Δ := by linarith
  have hident_Δ : Δ - det2 (b - a) (d - a) = det2 (c - b) (d - b) := by
    dsimp only [Δ, det2]; simp only [PiLp.sub_apply]; ring
  let t : ℝ := det2 (b - a) (d - a) / Δ
  let s : ℝ := det2 (b - a) (c - a) / Δ
  refine ⟨s, t, div_pos h1 hΔ_pos, (div_lt_one hΔ_pos).mpr (by linarith),
    div_pos h2 hΔ_pos, (div_lt_one hΔ_pos).mpr (by linarith), ?_⟩
  have hΔ_ne : Δ ≠ 0 := hΔ_pos.ne'
  ext i; apply mul_right_cancel₀ hΔ_ne
  fin_cases i
  · change ((1 - t) • a + t • c) 0 * Δ = ((1 - s) • b + s • d) 0 * Δ
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, sub_mul, one_mul,
      mul_right_comm _ _ Δ]
    dsimp only [t, s]; rw [div_mul_cancel₀ _ hΔ_ne, div_mul_cancel₀ _ hΔ_ne]
    dsimp only [Δ, det2]; simp only [PiLp.sub_apply]; ring
  · change ((1 - t) • a + t • c) 1 * Δ = ((1 - s) • b + s • d) 1 * Δ
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, sub_mul, one_mul,
      mul_right_comm _ _ Δ]
    dsimp only [t, s]; rw [div_mul_cancel₀ _ hΔ_ne, div_mul_cancel₀ _ hΔ_ne]
    dsimp only [Δ, det2]; simp only [PiLp.sub_apply]; ring

/-- Cauchy-Crofton projection integral for a single vector `e ∈ ℝ²`:
`∫ θ in 0..2π, max 0 ⟨e, (cos θ, sin θ)⟩ = 2 ‖e‖`. -/
private lemma integral_max_zero_inner (e : ℝ²) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      max (0 : ℝ) (inner ℝ e (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])) = 2 * ‖e‖ := by
  by_cases he : e = 0
  · subst he; simp
  let φ : ℝ := (toC e).arg
  have hce : toC e ≠ 0 := toC_ne_zero he
  have hne : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr he
  have he0 : e 0 = ‖e‖ * Real.cos φ := by
    have h := Complex.cos_arg hce
    rw [toC_norm] at h
    change e 0 = ‖e‖ * Real.cos (toC e).arg
    have hre : (toC e).re = e 0 := rfl
    rw [hre] at h; rw [h, mul_div_cancel₀ _ hne]
  have he1 : e 1 = ‖e‖ * Real.sin φ := by
    have h := Complex.sin_arg (toC e)
    rw [toC_norm] at h
    change e 1 = ‖e‖ * Real.sin (toC e).arg
    have him : (toC e).im = e 1 := rfl
    rw [him] at h; rw [h, mul_div_cancel₀ _ hne]
  have hrew : ∀ θ : ℝ,
      max (0 : ℝ) (inner ℝ e (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])) =
      ‖e‖ * max (0 : ℝ) (Real.cos (θ - φ)) := by
    intro θ
    have hin : inner ℝ e (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) = ‖e‖ * Real.cos (θ - φ) := by
      rw [inner_eq_coords, he0, he1, Real.cos_sub]
      change ‖e‖ * Real.cos φ * Real.cos θ + ‖e‖ * Real.sin φ * Real.sin θ = _
      ring
    rw [hin, mul_max_of_nonneg _ _ (norm_nonneg e), mul_zero]
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul]
  have hsub : ∫ θ in (0 : ℝ)..(2 * Real.pi), max (0 : ℝ) (Real.cos (θ - φ)) =
      ∫ x in (-φ)..(2 * Real.pi - φ), max (0 : ℝ) (Real.cos x) := by
    have := intervalIntegral.integral_comp_sub_right (fun x => max (0 : ℝ) (Real.cos x)) φ
      (a := 0) (b := 2 * Real.pi)
    simpa using this
  have hper : Function.Periodic (fun x => max (0 : ℝ) (Real.cos x)) (2 * Real.pi) := fun x => by
    simp [Real.cos_add_two_pi]
  have hshift : ∫ x in (-φ)..(2 * Real.pi - φ), max (0 : ℝ) (Real.cos x) =
      ∫ x in (-Real.pi / 2)..(3 * Real.pi / 2), max (0 : ℝ) (Real.cos x) := by
    have h1 := hper.intervalIntegral_add_eq (-φ) (-Real.pi / 2)
    have h2 : -φ + 2 * Real.pi = 2 * Real.pi - φ := by ring
    have h3 : -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 := by ring
    rw [h2, h3] at h1
    exact h1
  have hint1 : IntervalIntegrable (fun x => max (0 : ℝ) (Real.cos x)) volume (-Real.pi / 2) (Real.pi / 2) :=
    (continuous_const.max Real.continuous_cos).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x => max (0 : ℝ) (Real.cos x)) volume (Real.pi / 2) (3 * Real.pi / 2) :=
    (continuous_const.max Real.continuous_cos).intervalIntegrable _ _
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hpos_int : ∫ x in (-Real.pi / 2)..(Real.pi / 2), max (0 : ℝ) (Real.cos x) = 2 := by
    have hcongr : ∫ x in (-Real.pi / 2)..(Real.pi / 2), max (0 : ℝ) (Real.cos x) =
        ∫ x in (-Real.pi / 2)..(Real.pi / 2), Real.cos x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
      exact max_eq_right (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], hx.2⟩)
    rw [hcongr, integral_cos, neg_div, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  have hneg_int : ∫ x in (Real.pi / 2)..(3 * Real.pi / 2), max (0 : ℝ) (Real.cos x) = 0 := by
    have hcongr : ∫ x in (Real.pi / 2)..(3 * Real.pi / 2), max (0 : ℝ) (Real.cos x) =
        ∫ _x in (Real.pi / 2)..(3 * Real.pi / 2), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
      have hcos : Real.cos x ≤ 0 := by
        have h1 : Real.cos (x - Real.pi) ≥ 0 :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have h2 : Real.cos (x - Real.pi) = -Real.cos x := by
          rw [Real.cos_sub_pi]
        linarith
      exact max_eq_left hcos
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hsub, hshift, hsplit, hpos_int, hneg_int, add_zero, mul_comm]

/-- Barbier's hull bound: the number of extreme points of a unit-separated non-collinear finite
set `X ⊂ ℝ²` is at most `π * diam X`. -/
private lemma hull_card_le_pi_diam {X : Finset ℝ²}
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (hnc : ¬ Collinear ℝ (X : Set ℝ²)) :
    ((X.filter fun x => x ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set ℝ²))).card : ℝ) ≤
      Real.pi * Metric.diam (X : Set ℝ²) := by
  let V := X.filter fun x => x ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set ℝ²))
  have hV_sub : V ⊆ X := Finset.filter_subset _ _
  have hV3 : 3 ≤ V.card := extreme_card_ge_three hnc
  have hX2 : 2 ≤ X.card := le_trans (by omega : 2 ≤ V.card) (Finset.card_le_card hV_sub)
  have hsup : ∀ p ∈ V, ∃ u : ℝ², u ≠ 0 ∧ ∀ x ∈ X, x ≠ p → inner ℝ (x - p) u < 0 := fun p hp =>
    strict_support_extreme (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2 hX2
  obtain ⟨v, hv_ccw⟩ := convex_ccw_ordering_support hV_sub hsup hV3
  let b := V.card
  have hb3 : 3 ≤ b := hV3
  let next : Fin b → Fin b := fun i => ⟨(i.val + 1) % b, Nat.mod_lt _ (by omega)⟩
  let edgeV : Fin b → ℝ² := fun i => (v (next i)).1 - (v i).1
  -- Cyclic preservation of strict CCW determinant
  have hcyc_ccw : ∀ (r : Fin b) (a c d : Fin b), a < c → c < d →
      let w : Fin b → ℝ² := fun k => (v ⟨(r.val + k.val) % b, Nat.mod_lt _ (by omega)⟩).1
      0 < det2 (w c - w a) (w d - w a) := by
    intro r a c d hac hcd w
    let idx : Fin b → Fin b := fun k => ⟨(r.val + k.val) % b, Nat.mod_lt _ (by omega)⟩
    have hcases : (idx a < idx c ∧ idx c < idx d) ∨
        (idx c < idx d ∧ idx d < idx a) ∨
        (idx d < idx a ∧ idx a < idx c) := by
      have ha := a.isLt; have hc := c.isLt; have hd := d.isLt; have hr := r.isLt
      have h1 : a.val < c.val := hac; have h2 : c.val < d.val := hcd
      by_cases hA : r.val + a.val < b
      · by_cases hC : r.val + c.val < b
        · by_cases hD : r.val + d.val < b
          · left; exact ⟨Fin.mk_lt_mk.mpr (by rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hC]; omega),
                         Fin.mk_lt_mk.mpr (by rw [Nat.mod_eq_of_lt hC, Nat.mod_eq_of_lt hD]; omega)⟩
          · right; right
            have hDm : (r.val + d.val) % b = r.val + d.val - b := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            exact ⟨Fin.mk_lt_mk.mpr (by rw [hDm, Nat.mod_eq_of_lt hA]; omega),
                   Fin.mk_lt_mk.mpr (by rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hC]; omega)⟩
        · right; left
          have hCm : (r.val + c.val) % b = r.val + c.val - b := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hDm : (r.val + d.val) % b = r.val + d.val - b := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          exact ⟨Fin.mk_lt_mk.mpr (by rw [hCm, hDm]; omega),
                 Fin.mk_lt_mk.mpr (by rw [hDm, Nat.mod_eq_of_lt hA]; omega)⟩
      · left
        have hAm : (r.val + a.val) % b = r.val + a.val - b := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hCm : (r.val + c.val) % b = r.val + c.val - b := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hDm : (r.val + d.val) % b = r.val + d.val - b := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        exact ⟨Fin.mk_lt_mk.mpr (by rw [hAm, hCm]; omega),
               Fin.mk_lt_mk.mpr (by rw [hCm, hDm]; omega)⟩
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hv_ccw (idx a) (idx c) (idx d) h1 h2
    · rw [det2_cyclic]; exact hv_ccw (idx c) (idx d) (idx a) h1 h2
    · rw [det2_cyclic, det2_cyclic]; exact hv_ccw (idx d) (idx a) (idx c) h1 h2
  -- For any direction θ, the sum of positive projections of hull edges is at most diam X
  have hproj_le : ∀ θ : ℝ,
      ∑ i : Fin b, max (0 : ℝ) (inner ℝ (edgeV i) (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])) ≤
        Metric.diam (X : Set ℝ²) := by
    intro θ
    let uθ : ℝ² := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
    have huθ_norm : ‖uθ‖ = 1 := by
      have hsq : ‖uθ‖ ^ 2 = 1 := by
        rw [norm_sq_eq_coords]
        change Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1
        exact Real.cos_sq_add_sin_sq θ
      nlinarith [norm_nonneg uθ]
    let h : ℝ² → ℝ := fun x => inner ℝ x uθ
    have hne_fin : (Finset.univ : Finset (Fin b)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨iMin, _, hiMin⟩ := Finset.exists_min_image Finset.univ (fun i : Fin b => h (v i).1) hne_fin
    let rot : Fin b ≃ Fin b :=
      { toFun := fun k => ⟨(iMin.val + k.val) % b, Nat.mod_lt _ (by omega)⟩
        invFun := fun i => ⟨(i.val + b - iMin.val) % b, Nat.mod_lt _ (by omega)⟩
        left_inv := fun k => by
          ext; dsimp
          have hk := k.isLt; have hm := iMin.isLt
          by_cases h1 : iMin.val + k.val < b
          · have hmod : (iMin.val + k.val) % b = iMin.val + k.val := Nat.mod_eq_of_lt h1
            rw [hmod]
            have : iMin.val + k.val + b - iMin.val = k.val + b := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
          · have hmod : (iMin.val + k.val) % b = iMin.val + k.val - b := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
            have : iMin.val + k.val - b + b - iMin.val = k.val := by omega
            rw [this, Nat.mod_eq_of_lt hk]
        right_inv := fun i => by
          ext; dsimp
          have hi := i.isLt; have hm := iMin.isLt
          by_cases h1 : iMin.val ≤ i.val
          · have hmod : (i.val + b - iMin.val) % b = i.val - iMin.val := by
              have : i.val + b - iMin.val = (i.val - iMin.val) + b := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
            have : iMin.val + (i.val - iMin.val) = i.val := by omega
            rw [this, Nat.mod_eq_of_lt hi]
          · have hmod : (i.val + b - iMin.val) % b = i.val + b - iMin.val :=
              Nat.mod_eq_of_lt (by omega)
            rw [hmod]
            have : iMin.val + (i.val + b - iMin.val) = i.val + b := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi] }
    let w : Fin b → ℝ² := fun k => (v (rot k)).1
    have hrot_next : ∀ k : Fin b, next (rot k) = rot (next k) := by
      intro k; ext; dsimp only [rot, next, Equiv.coe_fn_mk]
      rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]
    have hsum_eq : ∑ i : Fin b, max (0 : ℝ) (inner ℝ (edgeV i) uθ) =
        ∑ k : Fin b, max (0 : ℝ) (h (w (next k)) - h (w k)) := by
      rw [← Equiv.sum_comp rot]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [edgeV, h, w]
      rw [hrot_next k, inner_sub_left]
    rw [hsum_eq]
    obtain ⟨kMax, _, hkMax⟩ := Finset.exists_max_image Finset.univ (fun k : Fin b => h (w k)) hne_fin
    have hw0_min : ∀ k : Fin b, h (w ⟨0, by omega⟩) ≤ h (w k) := by
      intro k
      have h0 : rot ⟨0, by omega⟩ = iMin := by
        ext; dsimp [rot]; exact Nat.mod_eq_of_lt iMin.isLt
      dsimp only [w]; rw [h0]
      exact hiMin (rot k) (Finset.mem_univ _)
    have hup : ∀ k : Fin b, k.val < kMax.val → h (w k) ≤ h (w (next k)) := by
      intro k hk
      by_contra hlt; push Not at hlt
      have hk_pos : 0 < k.val := by
        by_contra h0
        have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hk0] at hlt
        exact not_lt_of_ge (hw0_min (next ⟨0, by omega⟩)) hlt
      have hnext_val : (next k).val = k.val + 1 := by
        dsimp only [next]; exact Nat.mod_eq_of_lt (by omega)
      have hk1_lt : (next k).val < kMax.val := by
        by_contra hge
        have heq : next k = kMax := Fin.ext (by omega)
        rw [heq] at hlt
        exact not_lt_of_ge (hkMax k (Finset.mem_univ _)) hlt
      let k0 : Fin b := ⟨0, by omega⟩
      have h0k : k0 < k := Fin.lt_def.mpr hk_pos
      have hk1 : k < next k := Fin.lt_def.mpr (by rw [hnext_val]; omega)
      have h1M : next k < kMax := Fin.lt_def.mpr hk1_lt
      obtain ⟨s, t, hs0, hs1, ht0, ht1, hmeet⟩ := convex_quad_diagonals_meet
        (hcyc_ccw iMin k0 k (next k) h0k hk1)
        (hcyc_ccw iMin k0 k kMax h0k (lt_trans hk1 h1M))
        (hcyc_ccw iMin k0 (next k) kMax (lt_trans h0k hk1) h1M)
        (hcyc_ccw iMin k (next k) kMax hk1 h1M)
      have hval : (1 - t) * h (w k0) + t * h (w (next k)) =
          (1 - s) * h (w k) + s * h (w kMax) := by
        have h1 := congrArg h hmeet
        simp only [h, inner_add_left, inner_smul_left, conj_trivial] at h1
        exact h1
      have hle0 : h (w k0) ≤ h (w k) := hw0_min k
      have hgeM : h (w k) ≤ h (w kMax) := hkMax k (Finset.mem_univ _)
      nlinarith
    have hdn : ∀ k : Fin b, kMax.val ≤ k.val → h (w (next k)) ≤ h (w k) := by
      intro k hk
      by_cases hM0 : kMax.val = 0
      · have h0 : kMax = ⟨0, by omega⟩ := Fin.ext hM0
        have h1 := hkMax (next k) (Finset.mem_univ _)
        have h2 := hw0_min k
        rw [h0] at h1; linarith
      · by_cases hlast : k.val + 1 = b
        · have hn0 : next k = ⟨0, by omega⟩ := by
            ext; dsimp only [next]; rw [hlast, Nat.mod_self]
          rw [hn0]; exact hw0_min k
        · by_contra hlt; push Not at hlt
          have hk_gt : kMax.val < k.val := by
            by_contra hle
            have heq : k = kMax := Fin.ext (by omega)
            rw [heq] at hlt
            exact not_lt_of_ge (hkMax (next kMax) (Finset.mem_univ _)) hlt
          have hnext_val : (next k).val = k.val + 1 := by
            dsimp only [next]; exact Nat.mod_eq_of_lt (by omega)
          let k0 : Fin b := ⟨0, by omega⟩
          have h0M : k0 < kMax := Fin.lt_def.mpr (by dsimp [k0]; omega)
          have hMk : kMax < k := Fin.lt_def.mpr hk_gt
          have hk1 : k < next k := Fin.lt_def.mpr (by rw [hnext_val]; omega)
          obtain ⟨s, t, hs0, hs1, ht0, ht1, hmeet⟩ := convex_quad_diagonals_meet
            (hcyc_ccw iMin k0 kMax k h0M hMk)
            (hcyc_ccw iMin k0 kMax (next k) h0M (lt_trans hMk hk1))
            (hcyc_ccw iMin k0 k (next k) (lt_trans h0M hMk) hk1)
            (hcyc_ccw iMin kMax k (next k) hMk hk1)
          have hval : (1 - t) * h (w k0) + t * h (w k) =
              (1 - s) * h (w kMax) + s * h (w (next k)) := by
            have h1 := congrArg h hmeet
            simp only [h, inner_add_left, inner_smul_left, conj_trivial] at h1
            exact h1
          have hle0 : h (w k0) ≤ h (w k) := hw0_min k
          have hgeM : h (w (next k)) ≤ h (w kMax) := hkMax (next k) (Finset.mem_univ _)
          nlinarith
    -- Telescope the sum over Fin b
    have htele : ∑ k : Fin b, max (0 : ℝ) (h (w (next k)) - h (w k)) =
        h (w kMax) - h (w ⟨0, by omega⟩) := by
      let fH : ℕ → ℝ := fun j => if hj : j < b then h (w ⟨j, hj⟩) else h (w ⟨0, by omega⟩)
      have hterm : ∀ k : Fin b, max (0 : ℝ) (h (w (next k)) - h (w k)) =
          if k.val < kMax.val then fH (k.val + 1) - fH k.val else 0 := by
        intro k
        by_cases hk : k.val < kMax.val
        · rw [if_pos hk, max_eq_right (sub_nonneg.mpr (hup k hk))]
          dsimp only [fH]
          rw [dif_pos (show k.val + 1 < b by omega), dif_pos k.isLt]
          have hn : next k = ⟨k.val + 1, by omega⟩ := by
            ext; dsimp only [next]; exact Nat.mod_eq_of_lt (by omega)
          rw [hn]
        · rw [if_neg hk, max_eq_left (sub_nonpos.mpr (hdn k (by omega)))]
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun j => if j < kMax.val then fH (j + 1) - fH j else 0) b,
        ← Finset.sum_filter]
      have hfilt : (Finset.range b).filter (fun j => j < kMax.val) = Finset.range kMax.val := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.sum_range_sub fH kMax.val]
      dsimp only [fH]
      rw [dif_pos kMax.isLt, dif_pos (by omega : 0 < b)]
    rw [htele]
    have hdiff : h (w kMax) - h (w ⟨0, by omega⟩) = inner ℝ (w kMax - w ⟨0, by omega⟩) uθ := by
      dsimp only [h]; rw [inner_sub_left]
    rw [hdiff]
    calc inner ℝ (w kMax - w ⟨0, by omega⟩) uθ
        ≤ ‖w kMax - w ⟨0, by omega⟩‖ * ‖uθ‖ := real_inner_le_norm _ _
      _ = dist (w kMax) (w ⟨0, by omega⟩) := by rw [huθ_norm, mul_one, dist_eq_norm]
      _ ≤ Metric.diam (X : Set ℝ²) :=
          Metric.dist_le_diam_of_mem X.finite_toSet.isBounded
            (hV_sub (v (rot kMax)).2) (hV_sub (v (rot ⟨0, by omega⟩)).2)
  -- Integrate hproj_le over [0, 2π]
  have hcont_edge : ∀ i : Fin b, Continuous (fun θ : ℝ =>
      max (0 : ℝ) (inner ℝ (edgeV i) (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]))) := by
    intro i
    have h1 : Continuous (fun θ : ℝ => edgeV i 0 * Real.cos θ + edgeV i 1 * Real.sin θ) := by
      fun_prop
    refine continuous_const.max ?_
    have heq : (fun θ : ℝ => inner ℝ (edgeV i) (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])) =
        (fun θ : ℝ => edgeV i 0 * Real.cos θ + edgeV i 1 * Real.sin θ) := by
      funext θ; rw [inner_eq_coords]; rfl
    rw [heq]; exact h1
  have hint_edge : ∀ i : Fin b, IntervalIntegrable
      (fun θ => max (0 : ℝ) (inner ℝ (edgeV i) (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])))
      volume 0 (2 * Real.pi) := fun i => (hcont_edge i).intervalIntegrable 0 (2 * Real.pi)
  have hint_sum : IntervalIntegrable
      (fun θ => ∑ i : Fin b, max (0 : ℝ) (inner ℝ (edgeV i) (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])))
      volume 0 (2 * Real.pi) :=
    (continuous_finsetSum Finset.univ fun i _ => hcont_edge i).intervalIntegrable 0 (2 * Real.pi)
  have hint_const : IntervalIntegrable (fun _ : ℝ => Metric.diam (X : Set ℝ²)) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hle_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∑ i : Fin b, max (0 : ℝ) (inner ℝ (edgeV i) (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]))) ≤
      ∫ _θ in (0 : ℝ)..(2 * Real.pi), Metric.diam (X : Set ℝ²) :=
    intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint_sum hint_const fun θ _ => hproj_le θ
  rw [intervalIntegral.integral_finsetSum (fun i _ => hint_edge i),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle_int
  simp_rw [integral_max_zero_inner] at hle_int
  have hedge_ge1 : ∀ i : Fin b, (1 : ℝ) ≤ ‖edgeV i‖ := by
    intro i
    have hne : (v (next i)).1 ≠ (v i).1 := by
      intro heq
      have h1 := congrArg Fin.val (v.injective (Subtype.ext heq))
      dsimp only [next] at h1
      have hi := i.isLt
      by_cases hlast : i.val + 1 < b
      · rw [Nat.mod_eq_of_lt hlast] at h1; omega
      · have : i.val + 1 = b := by omega
        rw [this, Nat.mod_self] at h1; omega
    dsimp only [edgeV]
    rw [← dist_eq_norm]
    exact hsep _ (hV_sub (v (next i)).2) _ (hV_sub (v i).2) hne
  have hsum_ge : 2 * (b : ℝ) ≤ ∑ i : Fin b, 2 * ‖edgeV i‖ := by
    calc 2 * (b : ℝ) = ∑ _i : Fin b, (2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ i : Fin b, 2 * ‖edgeV i‖ := Finset.sum_le_sum fun i _ => by linarith [hedge_ge1 i]
  change (b : ℝ) ≤ Real.pi * Metric.diam (X : Set ℝ²)
  linarith

/- Section 2: Straight-line planar graphs, rotation system, and winding-number matrix -/

/-- Clockwise rotation of `u ∈ ℝ²` by angle `θ`. -/
private noncomputable def rotCW (u : ℝ²) (θ : ℝ) : ℝ² :=
  WithLp.toLp 2 ![Real.cos θ * u 0 + Real.sin θ * u 1, -Real.sin θ * u 0 + Real.cos θ * u 1]

/-- Clockwise angle in `(0, 2π]` from nonzero vector `u` to nonzero vector `v`. -/
private noncomputable def cwAngle (u v : ℝ²) : ℝ :=
  let a := (toC u / toC v).arg
  if 0 < a then a else a + 2 * Real.pi

private lemma toC_rotCW (u : ℝ²) (θ : ℝ) :
    toC (rotCW u θ) = Complex.exp (-(θ : ℂ) * Complex.I) * toC u := by
  have hexp : Complex.exp (-(θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (-(Real.sin θ) : ℂ) * Complex.I := by
    have h1 : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hexp]
  apply Complex.ext
  · dsimp only [toC, rotCW]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, add_zero, Complex.add_im, Complex.mul_im,
      zero_add, Complex.neg_re, Complex.neg_im, Matrix.cons_val_zero]
    ring
  · dsimp only [toC, rotCW]
    simp only [Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, add_zero, Complex.add_im, Complex.mul_re,
      zero_add, Complex.neg_re, Complex.neg_im, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

private lemma norm_rotCW (u : ℝ²) (θ : ℝ) : ‖rotCW u θ‖ = ‖u‖ := by
  rw [← toC_norm, ← toC_norm, toC_rotCW, norm_mul]
  have h1 : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
    have : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [h1, one_mul]

private lemma cwAngle_mem_Ioc (u v : ℝ²) : 0 < cwAngle u v ∧ cwAngle u v ≤ 2 * Real.pi := by
  dsimp only [cwAngle]
  have h1 := Complex.neg_pi_lt_arg (toC u / toC v)
  have h2 := Complex.arg_le_pi (toC u / toC v)
  split_ifs with h
  · exact ⟨h, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

private lemma cwAngle_rotCW {u : ℝ²} (hu : u ≠ 0) {θ : ℝ} (h0 : 0 < θ) (h2 : θ ≤ 2 * Real.pi) :
    cwAngle u (rotCW u θ) = θ := by
  have hcu : toC u ≠ 0 := toC_ne_zero hu
  have hdiv : toC u / toC (rotCW u θ) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [toC_rotCW, mul_comm (Complex.exp _), div_mul_eq_div_div, div_self hcu, one_div,
      ← Complex.exp_neg]
    congr 1; ring
  dsimp only [cwAngle]
  rw [hdiv]
  by_cases hle : θ ≤ Real.pi
  · have harg : (Complex.exp ((θ : ℂ) * Complex.I)).arg = θ := by
      rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hle⟩]
    rw [harg, if_pos h0]
  · push Not at hle
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
      have : ((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I - 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    have harg : (Complex.exp ((θ : ℂ) * Complex.I)).arg = θ - 2 * Real.pi := by
      rw [hexp, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]
    rw [harg, if_neg (by linarith)]
    ring

private lemma eq_smul_rotCW_cwAngle {u v : ℝ²} (hu : u ≠ 0) (hv : v ≠ 0) :
    v = (‖v‖ / ‖u‖) • rotCW u (cwAngle u v) := by
  have hcu : toC u ≠ 0 := toC_ne_zero hu
  have hcv : toC v ≠ 0 := toC_ne_zero hv
  have hnu : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
  have hnv : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  have hexp_eq : Complex.exp ((cwAngle u v : ℂ) * Complex.I) =
      Complex.exp (((toC u / toC v).arg : ℂ) * Complex.I) := by
    dsimp only [cwAngle]
    split_ifs with h
    · rfl
    · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hpol : toC u / toC v = ((‖u‖ / ‖v‖ : ℝ) : ℂ) * Complex.exp ((cwAngle u v : ℂ) * Complex.I) := by
    rw [hexp_eq]
    have h := Complex.norm_mul_exp_arg_mul_I (toC u / toC v)
    rw [norm_div, toC_norm, toC_norm] at h
    exact h.symm
  have hC : toC v = toC ((‖v‖ / ‖u‖) • rotCW u (cwAngle u v)) := by
    rw [toC_smul, toC_rotCW]
    have h1 : toC u = ((‖u‖ / ‖v‖ : ℝ) : ℂ) * Complex.exp ((cwAngle u v : ℂ) * Complex.I) * toC v := by
      rw [← hpol, div_mul_cancel₀ _ hcv]
    have h2 : Complex.exp (-(cwAngle u v : ℂ) * Complex.I) *
        Complex.exp ((cwAngle u v : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    have h3 : ((‖v‖ / ‖u‖ : ℝ) : ℂ) * ((‖u‖ / ‖v‖ : ℝ) : ℂ) = 1 := by
      push_cast; field_simp [hnu, hnv]
    calc toC v = 1 * (1 * toC v) := by ring
      _ = (((‖v‖ / ‖u‖ : ℝ) : ℂ) * ((‖u‖ / ‖v‖ : ℝ) : ℂ)) *
          ((Complex.exp (-(cwAngle u v : ℂ) * Complex.I) *
            Complex.exp ((cwAngle u v : ℂ) * Complex.I)) * toC v) := by rw [h2, h3]
      _ = ((‖v‖ / ‖u‖ : ℝ) : ℂ) * (Complex.exp (-(cwAngle u v : ℂ) * Complex.I) *
          (((‖u‖ / ‖v‖ : ℝ) : ℂ) * Complex.exp ((cwAngle u v : ℂ) * Complex.I) * toC v)) := by ring
      _ = _ := by rw [← h1]
  ext i; fin_cases i
  · exact congrArg Complex.re hC
  · exact congrArg Complex.im hC

private lemma cwAngle_eq_iff_pos_smul {u v w : ℝ²} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    cwAngle u v = cwAngle u w ↔ ∃ c : ℝ, 0 < c ∧ w = c • v := by
  constructor
  · intro heq
    have hv' := eq_smul_rotCW_cwAngle hu hv
    have hw' := eq_smul_rotCW_cwAngle hu hw
    rw [heq] at hv'
    refine ⟨‖w‖ / ‖v‖, div_pos (norm_pos_iff.mpr hw) (norm_pos_iff.mpr hv), ?_⟩
    calc w = (‖w‖ / ‖u‖) • rotCW u (cwAngle u w) := hw'
      _ = (‖w‖ / ‖v‖ * (‖v‖ / ‖u‖)) • rotCW u (cwAngle u w) := by
          rw [div_mul_div_cancel₀ (norm_ne_zero_iff.mpr hv)]
      _ = (‖w‖ / ‖v‖) • ((‖v‖ / ‖u‖) • rotCW u (cwAngle u w)) := by rw [smul_smul]
      _ = (‖w‖ / ‖v‖) • v := by rw [← hv']
  · rintro ⟨c, hc, rfl⟩
    have hdiv : toC u / toC (c • v) = ((c⁻¹ : ℝ) : ℂ) * (toC u / toC v) := by
      rw [toC_smul]; push_cast; field_simp [hc.ne']
    dsimp only [cwAngle]
    rw [hdiv, Complex.arg_real_mul _ (inv_pos.mpr hc)]

private lemma cwAngle_self {u : ℝ²} (hu : u ≠ 0) : cwAngle u u = 2 * Real.pi := by
  dsimp only [cwAngle]
  rw [div_self (toC_ne_zero hu), Complex.arg_one, if_neg (lt_irrefl 0), zero_add]

private lemma cwAngle_add {u v w : ℝ²} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (cwAngle u v + cwAngle v w ≤ 2 * Real.pi → cwAngle u w = cwAngle u v + cwAngle v w) ∧
    (2 * Real.pi < cwAngle u v + cwAngle v w → cwAngle u w = cwAngle u v + cwAngle v w - 2 * Real.pi) := by
  have h1 := eq_smul_rotCW_cwAngle hu hv
  have h2 := eq_smul_rotCW_cwAngle hv hw
  have hcomp : rotCW (rotCW u (cwAngle u v)) (cwAngle v w) = rotCW u (cwAngle u v + cwAngle v w) := by
    have hC : toC (rotCW (rotCW u (cwAngle u v)) (cwAngle v w)) =
        toC (rotCW u (cwAngle u v + cwAngle v w)) := by
      rw [toC_rotCW, toC_rotCW, toC_rotCW, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    ext i; fin_cases i
    · exact congrArg Complex.re hC
    · exact congrArg Complex.im hC
  have hw_eq : w = (‖w‖ / ‖u‖) • rotCW u (cwAngle u v + cwAngle v w) := by
    have hlin : ∀ (c : ℝ) (z : ℝ²) (θ : ℝ), rotCW (c • z) θ = c • rotCW z θ := by
      intro c z θ; ext i; fin_cases i
      · change Real.cos θ * (c * z 0) + Real.sin θ * (c * z 1) =
          c * (Real.cos θ * z 0 + Real.sin θ * z 1); ring
      · change -Real.sin θ * (c * z 0) + Real.cos θ * (c * z 1) =
          c * (-Real.sin θ * z 0 + Real.cos θ * z 1); ring
    calc w = (‖w‖ / ‖v‖) • rotCW v (cwAngle v w) := h2
      _ = (‖w‖ / ‖v‖) • rotCW ((‖v‖ / ‖u‖) • rotCW u (cwAngle u v)) (cwAngle v w) :=
          congrArg (fun x => (‖w‖ / ‖v‖) • rotCW x (cwAngle v w)) h1
      _ = (‖w‖ / ‖v‖ * (‖v‖ / ‖u‖)) • rotCW (rotCW u (cwAngle u v)) (cwAngle v w) := by
          rw [hlin, smul_smul]
      _ = (‖w‖ / ‖u‖) • rotCW u (cwAngle u v + cwAngle v w) := by
          rw [div_mul_div_cancel₀ (norm_ne_zero_iff.mpr hv), hcomp]
  have hpos_smul : 0 < ‖w‖ / ‖u‖ := div_pos (norm_pos_iff.mpr hw) (norm_pos_iff.mpr hu)
  have hrot_ne : rotCW u (cwAngle u v + cwAngle v w) ≠ 0 := by
    intro h0; rw [h0, smul_zero] at hw_eq; exact hw hw_eq
  have hsame : cwAngle u w = cwAngle u (rotCW u (cwAngle u v + cwAngle v w)) :=
    ((cwAngle_eq_iff_pos_smul hu hrot_ne hw).mpr ⟨‖w‖ / ‖u‖, hpos_smul, hw_eq⟩).symm
  have h0_uv := (cwAngle_mem_Ioc u v).1
  have h0_vw := (cwAngle_mem_Ioc v w).1
  have h2_uv := (cwAngle_mem_Ioc u v).2
  have h2_vw := (cwAngle_mem_Ioc v w).2
  constructor
  · intro hle
    rw [hsame, cwAngle_rotCW hu (by linarith) hle]
  · intro hgt
    have hper : rotCW u (cwAngle u v + cwAngle v w) =
        rotCW u (cwAngle u v + cwAngle v w - 2 * Real.pi) := by
      ext i; fin_cases i
      · change Real.cos _ * u 0 + Real.sin _ * u 1 = Real.cos _ * u 0 + Real.sin _ * u 1
        rw [Real.cos_sub_two_pi, Real.sin_sub_two_pi]
      · change -Real.sin _ * u 0 + Real.cos _ * u 1 = -Real.sin _ * u 0 + Real.cos _ * u 1
        rw [Real.cos_sub_two_pi, Real.sin_sub_two_pi]
    rw [hsame, hper, cwAngle_rotCW hu (by linarith) (by linarith)]

/-- A straight-line planar graph in `ℝ²`: finite vertex set `V`, symmetric loopless directed edge
set `E`, non-crossing segments, no overlapping incident rays, and no vertex on a non-incident edge. -/
private structure PlaneGraph where
  V : Finset ℝ²
  E : Finset (ℝ² × ℝ²)
  hE_sub : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2
  hE_sym : ∀ e ∈ E, e.swap ∈ E
  hE_disj : ∀ e ∈ E, ∀ f ∈ E, e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
    Disjoint (segment ℝ e.1 e.2) (segment ℝ f.1 f.2)
  hE_no_overlap : ∀ e ∈ E, ∀ f ∈ E, e.1 = f.1 → e.2 ≠ f.2 →
    Disjoint (openSegment ℝ e.1 e.2) (segment ℝ f.1 f.2)
  hE_no_vtx : ∀ e ∈ E, ∀ v ∈ V, v ≠ e.1 → v ≠ e.2 → v ∉ segment ℝ e.1 e.2

private noncomputable def PlaneGraph.nbrs (G : PlaneGraph) (x : ℝ²) : Finset ℝ² :=
  G.V.filter (fun y => (x, y) ∈ G.E)

private def PlaneGraph.graph (G : PlaneGraph) : SimpleGraph ↥G.V :=
  SimpleGraph.fromRel (fun x y : ↥G.V => (x.1, y.1) ∈ G.E)

private lemma PlaneGraph.mem_nbrs (G : PlaneGraph) {x y : ℝ²} :
    y ∈ G.nbrs x ↔ (x, y) ∈ G.E := by
  simp only [PlaneGraph.nbrs, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨(G.hE_sub _ h).2.1, h⟩⟩

/-- Distinct neighbors of `x` in a `PlaneGraph` have distinct ray directions from `x`. -/
private lemma PlaneGraph.no_same_ray (G : PlaneGraph) {x y₁ y₂ : ℝ²}
    (h1 : (x, y₁) ∈ G.E) (h2 : (x, y₂) ∈ G.E) (hne : y₁ ≠ y₂)
    {c : ℝ} (hc : 0 < c) : y₂ - x ≠ c • (y₁ - x) := by
  intro heq
  rcases le_total c 1 with hle | hge
  · have hmem : y₂ ∈ segment ℝ x y₁ := by
      refine ⟨1 - c, c, by linarith, hc.le, by ring, ?_⟩
      ext i; have hi := congrArg (fun z : ℝ² => z i) heq
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢; linarith
    exact G.hE_no_vtx (x, y₁) h1 y₂ (G.hE_sub _ h2).2.1 (G.hE_sub _ h2).2.2.symm hne.symm hmem
  · have hmem : y₁ ∈ segment ℝ x y₂ := by
      refine ⟨1 - c⁻¹, c⁻¹, by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hge,
        (inv_pos.mpr hc).le, by ring, ?_⟩
      have h1' : y₁ - x = c⁻¹ • (y₂ - x) := by rw [heq, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      ext i; have hi := congrArg (fun z : ℝ² => z i) h1'
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢; linarith
    exact G.hE_no_vtx (x, y₂) h2 y₁ (G.hE_sub _ h1).2.1 (G.hE_sub _ h1).2.2.symm hne hmem

/-- Clockwise next neighbor around `y` starting from incoming neighbor `x`: minimizes
`cwAngle (x - y) (z - y)` over `z ∈ G.nbrs y`. -/
private noncomputable def PlaneGraph.nextCW (G : PlaneGraph) (y x : ℝ²) : ℝ² :=
  if h : (G.nbrs y).Nonempty then
    (Finset.exists_min_image (G.nbrs y) (fun z => cwAngle (x - y) (z - y)) h).choose
  else x

private lemma PlaneGraph.nextCW_spec (G : PlaneGraph) {x y : ℝ²} (hxy : (x, y) ∈ G.E) :
    (y, G.nextCW y x) ∈ G.E ∧
    ∀ z, (y, z) ∈ G.E → cwAngle (x - y) (G.nextCW y x - y) ≤ cwAngle (x - y) (z - y) := by
  have hyx : (y, x) ∈ G.E := G.hE_sym (x, y) hxy
  have hne : (G.nbrs y).Nonempty := ⟨x, (G.mem_nbrs).mpr hyx⟩
  have hspec := (Finset.exists_min_image (G.nbrs y) (fun z => cwAngle (x - y) (z - y)) hne).choose_spec
  dsimp only [PlaneGraph.nextCW]
  rw [dif_pos hne]
  exact ⟨(G.mem_nbrs).mp hspec.1, fun z hz => hspec.2 z ((G.mem_nbrs).mpr hz)⟩

private lemma PlaneGraph.nextCW_unique (G : PlaneGraph) {x y z : ℝ²}
    (hxy : (x, y) ∈ G.E) (hyz : (y, z) ∈ G.E)
    (hmin : ∀ w, (y, w) ∈ G.E → cwAngle (x - y) (z - y) ≤ cwAngle (x - y) (w - y)) :
    G.nextCW y x = z := by
  have hspec := G.nextCW_spec hxy
  have hle1 := hspec.2 z hyz
  have hle2 := hmin (G.nextCW y x) hspec.1
  have heq : cwAngle (x - y) (G.nextCW y x - y) = cwAngle (x - y) (z - y) := le_antisymm hle1 hle2
  by_contra hne
  have hx0 : x - y ≠ 0 := sub_ne_zero.mpr (G.hE_sub _ hxy).2.2
  have hn0 : G.nextCW y x - y ≠ 0 := sub_ne_zero.mpr (G.hE_sub _ hspec.1).2.2.symm
  have hz0 : z - y ≠ 0 := sub_ne_zero.mpr (G.hE_sub _ hyz).2.2.symm
  obtain ⟨c, hc, hsmul⟩ := (cwAngle_eq_iff_pos_smul hx0 hn0 hz0).mp heq
  exact G.no_same_ray hspec.1 hyz hne hc hsmul

/-- Face-walk permutation `ρ`: turns sharpest clockwise at `e.2` (keeping the face on the left). -/
private noncomputable def PlaneGraph.rho (G : PlaneGraph) (e : ℝ² × ℝ²) : ℝ² × ℝ² :=
  if e ∈ G.E then (e.2, G.nextCW e.2 e.1) else e

private lemma PlaneGraph.rho_mem (G : PlaneGraph) {e : ℝ² × ℝ²} (he : e ∈ G.E) :
    G.rho e ∈ G.E := by
  dsimp only [PlaneGraph.rho]; rw [if_pos he]; exact (G.nextCW_spec he).1

private lemma PlaneGraph.rho_bijOn (G : PlaneGraph) : Set.BijOn G.rho (G.E : Set (ℝ² × ℝ²)) G.E := by
  have hmaps : Set.MapsTo G.rho (G.E : Set (ℝ² × ℝ²)) G.E := fun e he => G.rho_mem he
  have hinj : Set.InjOn G.rho (G.E : Set (ℝ² × ℝ²)) := by
    intro e₁ he₁ e₂ he₂ heq
    have he₁' : e₁ ∈ G.E := Finset.mem_coe.mp he₁
    have he₂' : e₂ ∈ G.E := Finset.mem_coe.mp he₂
    dsimp only [PlaneGraph.rho] at heq
    rw [if_pos he₁', if_pos he₂'] at heq
    have hy : e₁.2 = e₂.2 := congrArg Prod.fst heq
    have hz : G.nextCW e₁.2 e₁.1 = G.nextCW e₂.2 e₂.1 := congrArg Prod.snd heq
    rcases e₁ with ⟨x₁, y₁⟩; rcases e₂ with ⟨x₂, y₂⟩
    dsimp only at hy hz
    subst hy
    suffices hx : x₁ = x₂ by exact Prod.ext hx rfl
    by_contra hne
    set z := G.nextCW y₁ x₁
    have hz_eq : G.nextCW y₁ x₂ = z := hz.symm
    have hspec1 := G.nextCW_spec he₁'
    have hspec2 := G.nextCW_spec he₂'
    rw [hz_eq] at hspec2
    have hyx1 : (y₁, x₁) ∈ G.E := G.hE_sym (x₁, y₁) he₁'
    have hyx2 : (y₁, x₂) ∈ G.E := G.hE_sym (x₂, y₁) he₂'
    have hx10 : x₁ - y₁ ≠ 0 := sub_ne_zero.mpr (G.hE_sub _ he₁').2.2
    have hx20 : x₂ - y₁ ≠ 0 := sub_ne_zero.mpr (G.hE_sub _ he₂').2.2
    have hz0 : z - y₁ ≠ 0 := sub_ne_zero.mpr (G.hE_sub _ hspec1.1).2.2.symm
    have h12_lt : cwAngle (x₁ - y₁) (x₂ - y₁) < 2 * Real.pi := by
      refine lt_of_le_of_ne (cwAngle_mem_Ioc _ _).2 fun h2pi => ?_
      rw [← cwAngle_self hx10] at h2pi
      obtain ⟨c, hc, hsmul⟩ := (cwAngle_eq_iff_pos_smul hx10 hx20 hx10).mp h2pi
      exact G.no_same_ray hyx2 hyx1 (Ne.symm hne) hc hsmul
    have h21_eq : cwAngle (x₂ - y₁) (x₁ - y₁) = 2 * Real.pi - cwAngle (x₁ - y₁) (x₂ - y₁) := by
      have hadd := cwAngle_add hx10 hx20 hx10
      rw [cwAngle_self hx10] at hadd
      have hsum_le : cwAngle (x₁ - y₁) (x₂ - y₁) + cwAngle (x₂ - y₁) (x₁ - y₁) ≤ 2 * Real.pi := by
        by_contra hgt; push Not at hgt
        have h := hadd.2 hgt
        linarith [(cwAngle_mem_Ioc (x₁ - y₁) (x₂ - y₁)).2, (cwAngle_mem_Ioc (x₂ - y₁) (x₁ - y₁)).2]
      have := hadd.1 hsum_le; linarith
    have h1z_le : cwAngle (x₁ - y₁) (z - y₁) ≤ cwAngle (x₁ - y₁) (x₂ - y₁) := hspec1.2 x₂ hyx2
    have h2z_le : cwAngle (x₂ - y₁) (z - y₁) ≤ cwAngle (x₂ - y₁) (x₁ - y₁) := hspec2.2 x₁ hyx1
    have hsum_lt : cwAngle (x₂ - y₁) (x₁ - y₁) + cwAngle (x₁ - y₁) (z - y₁) ≤ 2 * Real.pi := by
      linarith
    have hadd2 := (cwAngle_add hx20 hx10 hz0).1 hsum_lt
    have hpos1z := (cwAngle_mem_Ioc (x₁ - y₁) (z - y₁)).1
    linarith
  exact ⟨hmaps, hinj, Finset.surjOn_of_injOn_of_card_le G.rho hmaps hinj le_rfl⟩

/-- Orbits (faces) of `G.rho` on `G.E`. -/
private noncomputable def PlaneGraph.orbit (G : PlaneGraph) (e : ℝ² × ℝ²) : Finset (ℝ² × ℝ²) :=
  G.E.filter (fun f => ∃ k : ℕ, G.rho^[k] e = f)

private noncomputable def PlaneGraph.faces (G : PlaneGraph) : Finset (Finset (ℝ² × ℝ²)) :=
  G.E.image G.orbit

/-- Elementary permutation-orbit properties for `G.rho` on finite `G.E`. -/
private lemma PlaneGraph.orbit_basic (G : PlaneGraph) :
    (∀ e ∈ G.E, ∃ p > 0, G.rho^[p] e = e ∧
      G.orbit e = (Finset.range p).image (fun k => G.rho^[k] e) ∧
      Set.InjOn (fun k => G.rho^[k] e) (Finset.range p : Set ℕ)) ∧
    (∀ e ∈ G.E, ∀ f ∈ G.orbit e, G.orbit f = G.orbit e) ∧
    (∀ O ∈ G.faces, O ⊆ G.E ∧ O.Nonempty ∧ ∀ e ∈ O, G.orbit e = O ∧ G.rho e ∈ O) ∧
    (∀ O₁ ∈ G.faces, ∀ O₂ ∈ G.faces, O₁ ≠ O₂ → Disjoint O₁ O₂) ∧
    (G.faces.biUnion id = G.E) := by
  have hbij := G.rho_bijOn
  have hmem_iter : ∀ e ∈ G.E, ∀ k : ℕ, G.rho^[k] e ∈ G.E := by
    intro e he k
    induction k with
    | zero => exact he
    | succ k ih => rw [Function.iterate_succ_apply']; exact G.rho_mem ih
  have hex_ret : ∀ e ∈ G.E, ∃ p > 0, G.rho^[p] e = e := by
    intro e he
    have hnot_inj : ¬ Set.InjOn (fun k => G.rho^[k] e) (Finset.range (G.E.card + 1) : Set ℕ) := by
      intro hinj
      have hsub : (Finset.range (G.E.card + 1)).image (fun k => G.rho^[k] e) ⊆ G.E := by
        intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hmem_iter e he k
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hle
      omega
    rw [Set.InjOn] at hnot_inj; push Not at hnot_inj
    obtain ⟨i, _, j, _, heq, hne⟩ := hnot_inj
    have hcancel : ∀ a b : ℕ, a < b → G.rho^[a] e = G.rho^[b] e → G.rho^[b - a] e = e := by
      intro a b hab heq'
      induction a generalizing b with
      | zero => simpa using heq'.symm
      | succ a ih =>
        have hstep : G.rho (G.rho^[a] e) = G.rho (G.rho^[b - 1] e) := by
          rw [← Function.iterate_succ_apply' G.rho a e,
            ← Function.iterate_succ_apply' G.rho (b - 1) e, show (b - 1).succ = b by omega]
          exact heq'
        have heq_prev := hbij.injOn (hmem_iter e he a) (hmem_iter e he (b - 1)) hstep
        have := ih (b - 1) (by omega) heq_prev
        rwa [show b - 1 - a = b - (a + 1) by omega] at this
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨j - i, by omega, hcancel i j hlt heq⟩
    · exact ⟨i - j, by omega, hcancel j i hgt heq.symm⟩
  have horb_period : ∀ e ∈ G.E, ∃ p > 0, G.rho^[p] e = e ∧
      G.orbit e = (Finset.range p).image (fun k => G.rho^[k] e) ∧
      Set.InjOn (fun k => G.rho^[k] e) (Finset.range p : Set ℕ) := by
    intro e he
    let p := Nat.find (hex_ret e he)
    have hp_spec := Nat.find_spec (hex_ret e he)
    have hp_pos : 0 < p := hp_spec.1
    have hp_ret : G.rho^[p] e = e := hp_spec.2
    have hmod : ∀ k : ℕ, G.rho^[k] e = G.rho^[k % p] e := by
      intro k
      have hq : ∀ m : ℕ, G.rho^[m * p] e = e := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, hp_ret, ih]
      conv_lhs => rw [← Nat.div_add_mod k p, add_comm, Function.iterate_add_apply, mul_comm, hq]
    have hinj : Set.InjOn (fun k => G.rho^[k] e) (Finset.range p : Set ℕ) := by
      intro i hi j hj heq
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      by_contra hne
      have hcancel : ∀ a b : ℕ, a < b → b < p → G.rho^[a] e = G.rho^[b] e → False := by
        intro a b hab hbp heq'
        have hba : G.rho^[b - a] e = e := by
          clear hi hj hne heq
          induction a generalizing b with
          | zero => simpa using heq'.symm
          | succ a ih =>
            have hstep : G.rho (G.rho^[a] e) = G.rho (G.rho^[b - 1] e) := by
              rw [← Function.iterate_succ_apply' G.rho a e,
                ← Function.iterate_succ_apply' G.rho (b - 1) e, show (b - 1).succ = b by omega]
              exact heq'
            have heq_prev := hbij.injOn (hmem_iter e he a) (hmem_iter e he (b - 1)) hstep
            have := ih (b - 1) (by omega) (by omega) heq_prev
            rwa [show b - 1 - a = b - (a + 1) by omega] at this
        exact Nat.find_min (hex_ret e he) (show b - a < p by omega) ⟨by omega, hba⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hcancel i j hlt hj heq
      · exact hcancel j i hgt hi heq.symm
    refine ⟨p, hp_pos, hp_ret, ?_, hinj⟩
    ext f
    simp only [PlaneGraph.orbit, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, k, rfl⟩
      exact ⟨k % p, Nat.mod_lt k hp_pos, (hmod k).symm⟩
    · rintro ⟨k, _, rfl⟩
      exact ⟨hmem_iter e he k, k, rfl⟩
  have horb_eq : ∀ e ∈ G.E, ∀ f ∈ G.orbit e, G.orbit f = G.orbit e := by
    intro e he f hf
    obtain ⟨hfE, k₁, rfl⟩ := Finset.mem_filter.mp hf
    obtain ⟨p, hp_pos, hp_ret, _, _⟩ := horb_period e he
    have hback : ∃ m : ℕ, G.rho^[m] (G.rho^[k₁] e) = e := by
      let m := (k₁ / p + 1) * p - k₁
      refine ⟨m, ?_⟩
      rw [← Function.iterate_add_apply]
      have hsum : m + k₁ = (k₁ / p + 1) * p := by
        dsimp only [m]
        have : k₁ < (k₁ / p + 1) * p := by
          have := Nat.lt_div_mul_add (a := k₁) hp_pos
          nlinarith
        omega
      rw [hsum]
      have hq : ∀ r : ℕ, G.rho^[r * p] e = e := by
        intro r; induction r with
        | zero => simp
        | succ r ih => rw [Nat.succ_mul, Function.iterate_add_apply, hp_ret, ih]
      exact hq _
    obtain ⟨m, hm⟩ := hback
    ext g
    simp only [PlaneGraph.orbit, Finset.mem_filter]
    constructor
    · rintro ⟨hgE, k₂, rfl⟩
      exact ⟨hgE, k₂ + k₁, by rw [Function.iterate_add_apply]⟩
    · rintro ⟨hgE, k₂, rfl⟩
      exact ⟨hgE, k₂ + m, by rw [Function.iterate_add_apply, hm]⟩
  refine ⟨horb_period, horb_eq, ?_, ?_, ?_⟩
  · intro O hO
    obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp hO
    refine ⟨Finset.filter_subset _ _, ⟨e, Finset.mem_filter.mpr ⟨heE, 0, rfl⟩⟩, fun f hf => ?_⟩
    have hfE : f ∈ G.E := (Finset.mem_filter.mp hf).1
    refine ⟨horb_eq e heE f hf, ?_⟩
    obtain ⟨_, k, rfl⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨G.rho_mem hfE, k + 1, Function.iterate_succ_apply' G.rho k e⟩
  · intro O₁ hO₁ O₂ hO₂ hne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨e₁, he₁E, rfl⟩ := Finset.mem_image.mp hO₁
    obtain ⟨e₂, he₂E, rfl⟩ := Finset.mem_image.mp hO₂
    exact hne ((horb_eq e₁ he₁E e he₁).symm.trans (horb_eq e₂ he₂E e he₂))
  · ext e
    simp only [Finset.mem_biUnion, id_eq, PlaneGraph.faces, Finset.mem_image]
    constructor
    · rintro ⟨O, ⟨e₀, _, rfl⟩, heO⟩; exact (Finset.mem_filter.mp heO).1
    · intro heE
      exact ⟨G.orbit e, ⟨e, heE, rfl⟩, Finset.mem_filter.mpr ⟨heE, 0, rfl⟩⟩

/- Section 2b: Discrete winding numbers, crossing jump, left-collar connectivity,
and the exact winding matrix `W(O', O)`. -/

private noncomputable def edgeAngle (a b z : ℝ²) : ℝ :=
  ((toC b - toC z) / (toC a - toC z)).arg

private noncomputable def windSum (O : Finset (ℝ² × ℝ²)) (z : ℝ²) : ℝ :=
  ∑ e ∈ O, edgeAngle e.1 e.2 z

private noncomputable def wind (O : Finset (ℝ² × ℝ²)) (z : ℝ²) : ℤ :=
  round (windSum O z / (2 * Real.pi))

private def PlaneGraph.avoids (G : PlaneGraph) (z : ℝ²) : Prop :=
  ∀ e ∈ G.E, z ∉ segment ℝ e.1 e.2

private noncomputable def zLeft (e : ℝ² × ℝ²) (ε : ℝ) : ℝ² :=
  midpoint ℝ e.1 e.2 + ε • rot90 ((‖e.2 - e.1‖⁻¹ : ℝ) • (e.2 - e.1))

private lemma div_mem_slitPlane_of_not_mem_segment {a b z : ℝ²} (hz : z ∉ segment ℝ a b) :
    (toC b - toC z) / (toC a - toC z) ∈ Complex.slitPlane := by
  have haz : a ≠ z := fun h => hz (h ▸ left_mem_segment ℝ a b)
  have hbz : b ≠ z := fun h => hz (h ▸ right_mem_segment ℝ a b)
  have hca : toC a - toC z ≠ 0 := by rw [← toC_sub]; exact toC_ne_zero (sub_ne_zero.mpr haz)
  have hcb : toC b - toC z ≠ 0 := by rw [← toC_sub]; exact toC_ne_zero (sub_ne_zero.mpr hbz)
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  obtain ⟨hre, him⟩ := h
  set w : ℂ := (toC b - toC z) / (toC a - toC z)
  have hw_real : w = (w.re : ℂ) := Complex.ext rfl (by simp [him])
  let r : ℝ := -w.re
  have hr : 0 ≤ r := by dsimp only [r]; linarith
  have hmul : toC b - toC z = ((-r : ℝ) : ℂ) * (toC a - toC z) := by
    have h1 : toC b - toC z = w * (toC a - toC z) := (div_mul_cancel₀ _ hca).symm
    rw [h1, hw_real]; dsimp only [r]; push_cast; ring
  have hvec : b - z = (-r) • (a - z) := by
    have hC : toC (b - z) = toC ((-r) • (a - z)) := by rw [toC_sub, toC_smul, toC_sub]; exact hmul
    ext i; fin_cases i
    · exact congrArg Complex.re hC
    · exact congrArg Complex.im hC
  have h1r : 0 < 1 + r := by linarith
  apply hz
  refine ⟨r / (1 + r), 1 / (1 + r), div_nonneg hr h1r.le, div_nonneg zero_le_one h1r.le,
    by field_simp [h1r.ne']; ring, ?_⟩
  ext i
  have hi := congrArg (fun p : ℝ² => p i) hvec
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
  apply mul_right_cancel₀ h1r.ne'
  have h1 : r / (1 + r) * (1 + r) = r := div_mul_cancel₀ _ h1r.ne'
  have h2 : 1 / (1 + r) * (1 + r) = 1 := div_mul_cancel₀ _ h1r.ne'
  linear_combination (a i) * h1 + (b i) * h2 + hi

private lemma edgeAngle_swap {a b z : ℝ²} (hz : z ∉ segment ℝ a b) :
    edgeAngle b a z = -edgeAngle a b z := by
  have hslit := div_mem_slitPlane_of_not_mem_segment hz
  have harg_ne : ((toC b - toC z) / (toC a - toC z)).arg ≠ Real.pi := by
    intro hpi
    have h := Complex.arg_eq_pi_iff.mp hpi
    rw [Complex.mem_slitPlane_iff] at hslit
    rcases hslit with hpos | him
    · linarith [h.1]
    · exact him h.2
  dsimp only [edgeAngle]
  rw [← inv_div, Complex.arg_inv, if_neg harg_ne]

private lemma continuousAt_toC (p : ℝ²) : ContinuousAt toC p := by
  have htoC : toC = fun x : ℝ² => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp [toC]
  rw [htoC]
  have h0 : Continuous (fun x : ℝ² => x 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun x : ℝ² => x 1) := PiLp.continuous_apply 2 _ 1
  exact ((Complex.continuous_ofReal.comp h0).add
    ((Complex.continuous_ofReal.comp h1).mul continuous_const)).continuousAt

private lemma continuousAt_edgeAngle {a b z : ℝ²} (hz : z ∉ segment ℝ a b) :
    ContinuousAt (fun p => edgeAngle a b p) z := by
  have hslit := div_mem_slitPlane_of_not_mem_segment hz
  have haz : a ≠ z := fun h => hz (h ▸ left_mem_segment ℝ a b)
  have hca : toC a - toC z ≠ 0 := by rw [← toC_sub]; exact toC_ne_zero (sub_ne_zero.mpr haz)
  have hnum : ContinuousAt (fun p => toC b - toC p) z := continuousAt_const.sub (continuousAt_toC z)
  have hden : ContinuousAt (fun p => toC a - toC p) z := continuousAt_const.sub (continuousAt_toC z)
  have hq : ContinuousAt (fun p => (toC b - toC p) / (toC a - toC p)) z := hnum.div hden hca
  change ContinuousAt (Complex.arg ∘ fun p => (toC b - toC p) / (toC a - toC p)) z
  exact ContinuousAt.comp (Complex.continuousAt_arg hslit) hq

private lemma windSum_eq_two_pi_mul_wind {G : PlaneGraph} {O : Finset (ℝ² × ℝ²)} (hO : O ∈ G.faces)
    {z : ℝ²} (hz : ∀ e ∈ O, z ∉ segment ℝ e.1 e.2) :
    windSum O z = 2 * Real.pi * (wind O z : ℝ) := by
  obtain ⟨e₀, he₀E, rfl⟩ := Finset.mem_image.mp hO
  obtain ⟨p, hp_pos, hp_ret, horb_eq, hinj⟩ := (G.orbit_basic).1 e₀ he₀E
  have hiter_mem : ∀ k < p, G.rho^[k] e₀ ∈ G.orbit e₀ := fun k hk => by
    rw [horb_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)
  have hchain : ∀ k < p, (G.rho^[k] e₀).2 = (G.rho^[k + 1] e₀).1 := by
    intro k hk
    have hm : G.rho^[k] e₀ ∈ G.E := (Finset.mem_filter.mp (hiter_mem k hk)).1
    rw [Function.iterate_succ_apply']
    dsimp only [PlaneGraph.rho]; rw [if_pos hm]
  let f : ℕ → ℂ := fun k => toC (G.rho^[k] e₀).1 - toC z
  have hf_ne : ∀ k ≤ p, f k ≠ 0 := by
    intro k hk
    have hmem : G.rho^[k] e₀ ∈ G.orbit e₀ := by
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [hp_ret]; exact hiter_mem 0 hp_pos
      · exact hiter_mem k hlt
    have hne : (G.rho^[k] e₀).1 ≠ z := fun h => hz _ hmem (h ▸ left_mem_segment ℝ _ _)
    dsimp only [f]; rw [← toC_sub]; exact toC_ne_zero (sub_ne_zero.mpr hne)
  have hsum_eq : windSum (G.orbit e₀) z = ∑ k ∈ Finset.range p, (f (k + 1) / f k).arg := by
    dsimp only [windSum]
    rw [horb_eq, Finset.sum_image (fun i hi j hj heq => hinj hi hj heq)]
    refine Finset.sum_congr rfl fun k hk => ?_
    dsimp only [edgeAngle, f]
    rw [hchain k (Finset.mem_range.mp hk)]
  have hexp_one : Complex.exp ((windSum (G.orbit e₀) z : ℂ) * Complex.I) = 1 := by
    rw [hsum_eq, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    have hterm : ∀ k ∈ Finset.range p,
        Complex.exp (((f (k + 1) / f k).arg : ℂ) * Complex.I) =
          (f (k + 1) / f k) / ((‖f (k + 1)‖ / ‖f k‖ : ℝ) : ℂ) := by
      intro k hk
      have hk_lt := Finset.mem_range.mp hk
      have hne1 : f (k + 1) ≠ 0 := hf_ne (k + 1) (by omega)
      have hne0 : f k ≠ 0 := hf_ne k (by omega)
      have hdiv_ne : f (k + 1) / f k ≠ 0 := div_ne_zero hne1 hne0
      have hnorm_pos : (‖f (k + 1) / f k‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hdiv_ne)
      have hpol := Complex.norm_mul_exp_arg_mul_I (f (k + 1) / f k)
      rw [norm_div] at hpol hnorm_pos
      exact eq_div_of_mul_eq hnorm_pos (by rw [mul_comm]; exact hpol)
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
    have htel : ∀ {α : Type} [Field α] (g : ℕ → α) (n : ℕ),
        (∀ k ≤ n, g k ≠ 0) → ∏ k ∈ Finset.range n, g (k + 1) / g k = g n / g 0 := by
      intro α _ g n hg
      induction n with
      | zero => simp [div_self (hg 0 le_rfl)]
      | succ n ih =>
        rw [Finset.prod_range_succ, ih (fun k hk => hg k (by omega))]
        have hgn : g n ≠ 0 := hg n (by omega)
        have hg0 : g 0 ≠ 0 := hg 0 (Nat.zero_le _)
        field_simp [hgn, hg0]
    have hprod1 : ∏ k ∈ Finset.range p, f (k + 1) / f k = 1 := by
      rw [htel f p hf_ne]
      have hfp : f p = f 0 := by dsimp only [f]; rw [hp_ret]; rfl
      rw [hfp, div_self (hf_ne 0 (Nat.zero_le p))]
    have hprod2 : ∏ k ∈ Finset.range p, ((‖f (k + 1)‖ / ‖f k‖ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_prod, htel (fun k => ‖f k‖) p (fun k hk => norm_ne_zero_iff.mpr (hf_ne k hk))]
      have hfp : ‖f p‖ = ‖f 0‖ := by dsimp only [f]; rw [hp_ret]; rfl
      rw [hfp, div_self (norm_ne_zero_iff.mpr (hf_ne 0 (Nat.zero_le p))), Complex.ofReal_one]
    rw [hprod1, hprod2, div_one]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_one
  have hreal : windSum (G.orbit e₀) z = 2 * Real.pi * (m : ℝ) := by
    have him := congrArg Complex.im hm
    simp [Complex.mul_im, Complex.mul_re] at him
    linarith
  have hwm : wind (G.orbit e₀) z = m := by
    dsimp only [wind]
    rw [hreal, mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0), round_intCast]
  rw [hwm, hreal]

private lemma wind_const_on_path {G : PlaneGraph} {O : Finset (ℝ² × ℝ²)} (hO : O ∈ G.faces)
    {γ : ℝ → ℝ²} (hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hav : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e ∈ O, γ t ∉ segment ℝ e.1 e.2) :
    wind O (γ 0) = wind O (γ 1) := by
  let g : ℝ → ℝ := fun t => windSum O (γ t) / (2 * Real.pi)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.div_const ?_ _
    refine continuousOn_finsetSum O fun e he => fun t ht => ?_
    exact (continuousAt_edgeAngle (hav t ht e he)).comp_continuousWithinAt (hcont t ht)
  have hg_int : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = (wind O (γ t) : ℝ) := by
    intro t ht
    dsimp only [g]
    rw [windSum_eq_two_pi_mul_wind hO (hav t ht),
      mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  by_contra hne
  have hneR : g 0 ≠ g 1 := by
    rw [hg_int 0 ⟨le_rfl, zero_le_one⟩, hg_int 1 ⟨zero_le_one, le_rfl⟩]
    exact_mod_cast hne
  rcases lt_or_gt_of_ne hneR with hlt | hgt
  · have hstep : g 0 + 1 / 2 ∈ Set.Icc (g 0) (g 1) := by
      rw [hg_int 0 ⟨le_rfl, zero_le_one⟩, hg_int 1 ⟨zero_le_one, le_rfl⟩] at hlt ⊢
      have h1 : wind O (γ 0) + 1 ≤ wind O (γ 1) := by
        have : wind O (γ 0) < wind O (γ 1) := by exact_mod_cast hlt
        omega
      have h1R : (wind O (γ 0) : ℝ) + 1 ≤ (wind O (γ 1) : ℝ) := by exact_mod_cast h1
      exact ⟨by linarith, by linarith⟩
    obtain ⟨t, ht, hgt'⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont hstep
    rw [hg_int t ht, hg_int 0 ⟨le_rfl, zero_le_one⟩] at hgt'
    have hdiff : ((wind O (γ t) - wind O (γ 0) : ℤ) : ℝ) = 1 / 2 := by push_cast; linarith
    have h2 : (2 * (wind O (γ t) - wind O (γ 0)) : ℤ) = 1 := by
      have : ((2 * (wind O (γ t) - wind O (γ 0)) : ℤ) : ℝ) = (1 : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    omega
  · have hstep : g 1 + 1 / 2 ∈ Set.Icc (g 1) (g 0) := by
      rw [hg_int 0 ⟨le_rfl, zero_le_one⟩, hg_int 1 ⟨zero_le_one, le_rfl⟩] at hgt ⊢
      have h1 : wind O (γ 1) + 1 ≤ wind O (γ 0) := by
        have : wind O (γ 1) < wind O (γ 0) := by exact_mod_cast hgt
        omega
      have h1R : (wind O (γ 1) : ℝ) + 1 ≤ (wind O (γ 0) : ℝ) := by exact_mod_cast h1
      exact ⟨by linarith, by linarith⟩
    obtain ⟨t, ht, hgt'⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hg_cont hstep
    rw [hg_int t ht, hg_int 1 ⟨zero_le_one, le_rfl⟩] at hgt'
    have hdiff : ((wind O (γ t) - wind O (γ 1) : ℤ) : ℝ) = 1 / 2 := by push_cast; linarith
    have h2 : (2 * (wind O (γ t) - wind O (γ 1)) : ℤ) = 1 := by
      have : ((2 * (wind O (γ t) - wind O (γ 1)) : ℤ) : ℝ) = (1 : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    omega

private lemma wind_eq_zero_eventually_ray {G : PlaneGraph} {O : Finset (ℝ² × ℝ²)} (hO : O ∈ G.faces)
    (p₀ ν : ℝ²) (hν : ν ≠ 0) :
    ∀ᶠ (t : ℝ) in atTop, G.avoids (p₀ + t • ν) ∧ wind O (p₀ + t • ν) = 0 := by
  have hO_sub : O ⊆ G.E := ((G.orbit_basic).2.2.1 O hO).1
  have hlim_norm : Tendsto (fun t : ℝ => ‖p₀ + t • ν‖) atTop atTop := by
    have hν_pos : 0 < ‖ν‖ := norm_pos_iff.mpr hν
    rw [Filter.tendsto_atTop]
    intro b
    refine Filter.eventually_atTop.mpr ⟨max 0 ((b + ‖p₀‖) / ‖ν‖), fun t ht => ?_⟩
    have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
    have htb : (b + ‖p₀‖) / ‖ν‖ ≤ t := le_trans (le_max_right _ _) ht
    have hmul : b + ‖p₀‖ ≤ t * ‖ν‖ := (div_le_iff₀ hν_pos).mp htb
    have h := norm_sub_le (p₀ + t • ν) p₀
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0] at h
    linarith
  have hav_ev : ∀ᶠ (t : ℝ) in atTop, G.avoids (p₀ + t • ν) := by
    have hall : ∀ e ∈ G.E, ∀ᶠ (t : ℝ) in atTop, p₀ + t • ν ∉ segment ℝ e.1 e.2 := by
      intro e _
      have hbd : ∀ x ∈ segment ℝ e.1 e.2, ‖x‖ ≤ max ‖e.1‖ ‖e.2‖ := by
        rintro x ⟨α, β, hα, hβ, hαβ, rfl⟩
        calc ‖α • e.1 + β • e.2‖ ≤ ‖α • e.1‖ + ‖β • e.2‖ := norm_add_le _ _
          _ = α * ‖e.1‖ + β * ‖e.2‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
          _ ≤ α * max ‖e.1‖ ‖e.2‖ + β * max ‖e.1‖ ‖e.2‖ := by
              nlinarith [le_max_left ‖e.1‖ ‖e.2‖, le_max_right ‖e.1‖ ‖e.2‖]
          _ = max ‖e.1‖ ‖e.2‖ := by linear_combination max ‖e.1‖ ‖e.2‖ * hαβ
      filter_upwards [hlim_norm.eventually_gt_atTop (max ‖e.1‖ ‖e.2‖)] with t ht hmem
      linarith [hbd _ hmem]
    filter_upwards [(Finset.eventually_all G.E).mpr hall] with t ht e he using ht e he
  have hlim_edge : ∀ e ∈ O, Tendsto (fun t : ℝ => edgeAngle e.1 e.2 (p₀ + t • ν)) atTop (𝓝 0) := by
    intro e _
    have hq_lim : Tendsto (fun t : ℝ => (toC e.2 - toC (p₀ + t • ν)) / (toC e.1 - toC (p₀ + t • ν)))
        atTop (𝓝 1) := by
      have hden_inf : Tendsto (fun t : ℝ => ‖toC e.1 - toC (p₀ + t • ν)‖) atTop atTop := by
        rw [Filter.tendsto_atTop]
        intro b
        filter_upwards [hlim_norm.eventually_ge_atTop (b + ‖e.1‖)] with t ht
        rw [← toC_sub, toC_norm]
        have h := norm_add_le (p₀ + t • ν - e.1) e.1
        rw [sub_add_cancel, norm_sub_rev] at h; linarith
      have hinv0 : Tendsto (fun t : ℝ => (toC e.1 - toC (p₀ + t • ν))⁻¹) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr
          (by simpa only [Function.comp_def, norm_inv] using tendsto_inv_atTop_zero.comp hden_inf)
      have hfrac0 : Tendsto (fun t : ℝ => (toC e.2 - toC e.1) * (toC e.1 - toC (p₀ + t • ν))⁻¹)
          atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hinv0
      have h1 : Tendsto (fun t : ℝ => (1 : ℂ) + (toC e.2 - toC e.1) * (toC e.1 - toC (p₀ + t • ν))⁻¹)
          atTop (𝓝 1) := by simpa using tendsto_const_nhds.add hfrac0
      refine h1.congr' ?_
      filter_upwards [hden_inf.eventually_gt_atTop 0] with t ht
      have hne : toC e.1 - toC (p₀ + t • ν) ≠ 0 := norm_pos_iff.mp ht
      field_simp [hne]; ring
    have h1_slit : (1 : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one)
    have harg := (Complex.continuousAt_arg h1_slit).tendsto.comp hq_lim
    simpa only [Function.comp_def, edgeAngle, Complex.arg_one] using harg
  have hsum_lim : Tendsto (fun t : ℝ => windSum O (p₀ + t • ν)) atTop (𝓝 0) := by
    have h := tendsto_finsetSum O fun e he => hlim_edge e he
    simpa only [windSum, Finset.sum_const_zero] using h
  filter_upwards [hav_ev, hsum_lim.eventually (Metric.ball_mem_nhds 0 Real.pi_pos)] with t ht_av ht_ball
  refine ⟨ht_av, ?_⟩
  rw [Real.dist_eq, sub_zero] at ht_ball
  have hmul := windSum_eq_two_pi_mul_wind hO (fun e he => ht_av e (hO_sub he))
  rw [hmul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at ht_ball
  have hlt1 : |(wind O (p₀ + t • ν) : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hlt1Z : |wind O (p₀ + t • ν)| < 1 := by exact_mod_cast hlt1
  have habs := abs_lt.mp hlt1Z
  omega

/-- Midpoint of an edge `e ∈ G.E` does not lie on any other segment `f ∈ G.E` (`f ≠ e, e.swap`). -/
private lemma PlaneGraph.midpoint_not_mem_other (G : PlaneGraph) {e f : ℝ² × ℝ²}
    (he : e ∈ G.E) (hf : f ∈ G.E) (h1 : f ≠ e) (h2 : f ≠ e.swap) :
    midpoint ℝ e.1 e.2 ∉ segment ℝ f.1 f.2 := by
  have hm_open : midpoint ℝ e.1 e.2 ∈ openSegment ℝ e.1 e.2 :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      rw [midpoint_eq_smul_add, smul_add]; simp [invOf_eq_inv]⟩
  have hm_seg : midpoint ℝ e.1 e.2 ∈ segment ℝ e.1 e.2 := openSegment_subset_segment ℝ _ _ hm_open
  by_cases ha : e.1 = f.1
  · have hb : e.2 ≠ f.2 := fun hb => h1 (Prod.ext ha.symm hb.symm)
    exact Set.disjoint_left.mp (G.hE_no_overlap e he f hf ha hb) hm_open
  · by_cases hb : e.1 = f.2
    · have hc : e.2 ≠ f.1 := fun hc => h2 (Prod.ext hc.symm hb.symm)
      have hdisj := G.hE_no_overlap e he f.swap (G.hE_sym f hf) hb hc
      rw [segment_symm] at hdisj
      exact Set.disjoint_left.mp hdisj hm_open
    · by_cases hc : e.2 = f.1
      · have hd : e.1 ≠ f.2 := fun hd => h2 (Prod.ext hc.symm hd.symm)
        have hdisj := G.hE_no_overlap e.swap (G.hE_sym e he) f hf hc hd
        rw [openSegment_symm] at hdisj
        exact Set.disjoint_left.mp hdisj hm_open
      · by_cases hd : e.2 = f.2
        · have he' : e.1 ≠ f.1 := ha
          have hdisj := G.hE_no_overlap e.swap (G.hE_sym e he) f.swap (G.hE_sym f hf) hd he'
          rw [openSegment_symm, segment_symm] at hdisj
          exact Set.disjoint_left.mp hdisj hm_open
        · exact Set.disjoint_left.mp (G.hE_disj e he f hf ha hb hc hd) hm_seg

private lemma zLeft_swap (e : ℝ² × ℝ²) (ε : ℝ) :
    zLeft e.swap ε = midpoint ℝ e.1 e.2 - ε • rot90 ((‖e.2 - e.1‖⁻¹ : ℝ) • (e.2 - e.1)) := by
  dsimp only [zLeft, Prod.swap]
  rw [midpoint_comm, norm_sub_rev]
  ext i; fin_cases i
  · change midpoint ℝ e.1 e.2 0 + ε * -(‖e.2 - e.1‖⁻¹ * (e.1 1 - e.2 1)) =
      midpoint ℝ e.1 e.2 0 - ε * -(‖e.2 - e.1‖⁻¹ * (e.2 1 - e.1 1)); ring
  · change midpoint ℝ e.1 e.2 1 + ε * (‖e.2 - e.1‖⁻¹ * (e.1 0 - e.2 0)) =
      midpoint ℝ e.1 e.2 1 - ε * (‖e.2 - e.1‖⁻¹ * (e.2 0 - e.1 0)); ring

private lemma edgeAngle_zLeft_eq {a b : ℝ²} (hne : a ≠ b) {ε : ℝ} (hε : 0 < ε) :
    edgeAngle a b (zLeft (a, b) ε) = Real.pi - 2 * Real.arctan (ε / (‖b - a‖ / 2)) := by
  have hba_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  let r : ℝ := ‖b - a‖ / 2
  let u : ℝ² := (‖b - a‖⁻¹ : ℝ) • (b - a)
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hba_pos.le),
      inv_mul_cancel₀ hba_pos.ne']
  have hcu_ne : toC u ≠ 0 := toC_ne_zero (by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm)
  have hru : r * ‖b - a‖⁻¹ = 1 / 2 := by dsimp only [r]; field_simp [hba_pos.ne']
  have hnum : toC b - toC (zLeft (a, b) ε) = ((r : ℂ) - (ε : ℂ) * Complex.I) * toC u := by
    rw [← toC_sub]
    have hvec : b - zLeft (a, b) ε = r • u - ε • rot90 u := by
      dsimp only [zLeft, u]
      rw [midpoint_eq_smul_add, smul_smul, hru]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]
      ring
    rw [hvec, toC_sub, toC_smul r u, toC_smul ε (rot90 u), toC_rot90 u]; ring
  have hden : toC a - toC (zLeft (a, b) ε) = ((-(r : ℂ)) - (ε : ℂ) * Complex.I) * toC u := by
    rw [← toC_sub]
    have hvec : a - zLeft (a, b) ε = (-r) • u - ε • rot90 u := by
      dsimp only [zLeft, u]
      rw [midpoint_eq_smul_add, neg_smul, smul_smul, hru]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.neg_apply, invOf_eq_inv]
      ring
    rw [hvec, toC_sub, toC_smul (-r) u, toC_smul ε (rot90 u), toC_rot90 u]; push_cast; ring
  have hdiv : (toC b - toC (zLeft (a, b) ε)) / (toC a - toC (zLeft (a, b) ε)) =
      Complex.exp (((Real.pi - 2 * Real.arctan (ε / r) : ℝ) : ℂ) * Complex.I) := by
    rw [hnum, hden, mul_div_mul_right _ _ hcu_ne]
    let α := Real.arctan (ε / r)
    have hα_pos : 0 < α := Real.arctan_pos.mpr (div_pos hε hr_pos)
    have hα_lt : α < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt⟩
    have htan : Real.sin α / Real.cos α = ε / r := by
      rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    have hsin_eq : r * Real.sin α = ε * Real.cos α := by
      have := (div_eq_div_iff hcos_pos.ne' hr_pos.ne').mp htan; linarith
    have hsin_sq : r ^ 2 * Real.sin α ^ 2 = ε ^ 2 * Real.cos α ^ 2 := by
      have := congrArg (· ^ 2) hsin_eq; linear_combination this
    have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    have h1 : (r ^ 2 + ε ^ 2) * Real.cos α ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * hcs - hsin_sq
    have hdenR : r ^ 2 + ε ^ 2 ≠ 0 := by positivity
    have hden_ne : -(r : ℂ) - (ε : ℂ) * Complex.I ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hcos2 : Real.cos (Real.pi - 2 * α) = (ε ^ 2 - r ^ 2) / (r ^ 2 + ε ^ 2) := by
      rw [Real.cos_pi_sub, Real.cos_two_mul, eq_div_iff hdenR]
      linear_combination -2 * h1
    have hsin2 : Real.sin (Real.pi - 2 * α) = 2 * r * ε / (r ^ 2 + ε ^ 2) := by
      rw [Real.sin_pi_sub, Real.sin_two_mul, eq_div_iff hdenR]
      apply mul_left_cancel₀ hr_pos.ne'
      linear_combination 2 * Real.cos α * (r ^ 2 + ε ^ 2) * hsin_eq + 2 * ε * h1
    rw [div_eq_iff hden_ne, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hcos2, hsin2]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp [hdenR]; ring
    · simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp [hdenR]; ring
  dsimp only [edgeAngle]
  rw [hdiv, Complex.exp_mul_I]
  have hα_pos : 0 < Real.arctan (ε / r) := Real.arctan_pos.mpr (div_pos hε hr_pos)
  have hα_lt : Real.arctan (ε / r) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩

private lemma isClosed_segment' (a b : ℝ²) : IsClosed (segment ℝ a b) := by
  have heq : segment ℝ a b = (fun t : ℝ => (1 - t) • a + t • b) '' Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [segment, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨α, β, hα, hβ, hαβ, rfl⟩
      exact ⟨β, ⟨hβ, by linarith⟩, by rw [show (1 - β) = α by linarith]⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
  rw [heq]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

/-- Crossing jump formula: moving across `e` from `zLeft e.swap ε` (right) to `zLeft e ε` (left)
changes `wind O` by `(if e ∈ O then 1 else 0) - (if e.swap ∈ O then 1 else 0)`. -/
private lemma PlaneGraph.crossing_jump (G : PlaneGraph) {O : Finset (ℝ² × ℝ²)} (hO : O ∈ G.faces)
    {e : ℝ² × ℝ²} (he : e ∈ G.E) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), G.avoids (zLeft e ε) ∧ G.avoids (zLeft e.swap ε) ∧
      wind O (zLeft e ε) - wind O (zLeft e.swap ε) =
        (if e ∈ O then (1 : ℤ) else 0) - (if e.swap ∈ O then 1 else 0) := by
  have hO_sub : O ⊆ G.E := ((G.orbit_basic).2.2.1 O hO).1
  have hne : e.1 ≠ e.2 := (G.hE_sub e he).2.2
  have hba_pos : 0 < ‖e.2 - e.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  let u : ℝ² := (‖e.2 - e.1‖⁻¹ : ℝ) • (e.2 - e.1)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hba_pos.le),
      inv_mul_cancel₀ hba_pos.ne']
  have hzL_cont : Continuous (fun ε : ℝ => zLeft e ε) := by
    dsimp only [zLeft]; fun_prop
  have hzR_cont : Continuous (fun ε : ℝ => zLeft e.swap ε) := by
    dsimp only [zLeft]; fun_prop
  have hav_self : ∀ ε : ℝ, 0 < ε →
      zLeft e ε ∉ segment ℝ e.1 e.2 ∧ zLeft e.swap ε ∉ segment ℝ e.1 e.2 := by
    intro ε hε
    have hperp : ∀ x ∈ segment ℝ e.1 e.2, inner ℝ (x - midpoint ℝ e.1 e.2) (rot90 u) = 0 := by
      rintro x ⟨α, β, _, _, hαβ, rfl⟩
      have hsub : α • e.1 + β • e.2 - midpoint ℝ e.1 e.2 = (β - 1 / 2) • (e.2 - e.1) := by
        rw [midpoint_eq_smul_add]
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]
        linear_combination (e.1 i) * hαβ
      rw [hsub, inner_smul_left]; simp only [conj_trivial]
      have h0 : inner ℝ (e.2 - e.1) (rot90 u) = 0 := by
        rw [inner_eq_coords, (rot90_coords u).1, (rot90_coords u).2]
        dsimp only [u]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h0, mul_zero]
    have h1 : inner ℝ (zLeft e ε - midpoint ℝ e.1 e.2) (rot90 u) = ε := by
      have : zLeft e ε - midpoint ℝ e.1 e.2 = ε • rot90 u := by dsimp only [zLeft, u]; abel
      rw [this, inner_smul_left, real_inner_self_eq_norm_sq, norm_rot90, hu_norm]
      simp only [conj_trivial]; ring
    have h2 : inner ℝ (zLeft e.swap ε - midpoint ℝ e.1 e.2) (rot90 u) = -ε := by
      have : zLeft e.swap ε - midpoint ℝ e.1 e.2 = (-ε) • rot90 u := by
        rw [zLeft_swap]; dsimp only [u]; rw [neg_smul]; abel
      rw [this, inner_smul_left, real_inner_self_eq_norm_sq, norm_rot90, hu_norm]
      simp only [conj_trivial]; ring
    exact ⟨fun hm => by linarith [hperp _ hm], fun hm => by linarith [hperp _ hm]⟩
  have hav_other : ∀ f ∈ G.E, f ≠ e → f ≠ e.swap →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), zLeft e ε ∉ segment ℝ f.1 f.2 ∧ zLeft e.swap ε ∉ segment ℝ f.1 f.2 := by
    intro f hf hne1 hne2
    have hclosed : IsClosed (segment ℝ f.1 f.2) := isClosed_segment' f.1 f.2
    have hm_not : midpoint ℝ e.1 e.2 ∉ segment ℝ f.1 f.2 := G.midpoint_not_mem_other he hf hne1 hne2
    have hopen : IsOpen (segment ℝ f.1 f.2)ᶜ := hclosed.isOpen_compl
    have hL0 : zLeft e 0 = midpoint ℝ e.1 e.2 := by simp [zLeft]
    have hR0 : zLeft e.swap 0 = midpoint ℝ e.1 e.2 := by simp [zLeft_swap]
    have hL_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), zLeft e ε ∉ segment ℝ f.1 f.2 :=
      ((hzL_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).eventually
        (hopen.mem_nhds (by simpa [hL0] using hm_not))
    have hR_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), zLeft e.swap ε ∉ segment ℝ f.1 f.2 :=
      ((hzR_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).eventually
        (hopen.mem_nhds (by simpa [hR0] using hm_not))
    filter_upwards [hL_ev, hR_ev] with ε h1 h2 using ⟨h1, h2⟩
  have hav_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), G.avoids (zLeft e ε) ∧ G.avoids (zLeft e.swap ε) := by
    have hall : ∀ f ∈ G.E, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        zLeft e ε ∉ segment ℝ f.1 f.2 ∧ zLeft e.swap ε ∉ segment ℝ f.1 f.2 := by
      intro f hf
      by_cases h1 : f = e
      · subst h1; filter_upwards [self_mem_nhdsWithin] with ε hε using hav_self ε hε
      · by_cases h2 : f = e.swap
        · subst h2
          filter_upwards [self_mem_nhdsWithin] with ε hε
          change zLeft e ε ∉ segment ℝ e.2 e.1 ∧ zLeft e.swap ε ∉ segment ℝ e.2 e.1
          rw [segment_symm]; exact hav_self ε hε
        · exact hav_other f hf h1 h2
    filter_upwards [(Finset.eventually_all G.E).mpr hall] with ε hε
    exact ⟨fun f hf => (hε f hf).1, fun f hf => (hε f hf).2⟩
  have hjump_e : Tendsto (fun ε : ℝ => edgeAngle e.1 e.2 (zLeft e ε) - edgeAngle e.1 e.2 (zLeft e.swap ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi)) := by
    let r : ℝ := ‖e.2 - e.1‖ / 2
    have htend : Tendsto (fun ε : ℝ => 2 * (Real.pi - 2 * Real.arctan (ε / r)))
        (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi)) := by
      have h1 : Tendsto (fun ε : ℝ => 2 * (Real.pi - 2 * Real.arctan (ε / r)))
          (𝓝 (0 : ℝ)) (𝓝 (2 * (Real.pi - 2 * Real.arctan (0 / r)))) :=
        (by fun_prop : Continuous fun ε : ℝ => 2 * (Real.pi - 2 * Real.arctan (ε / r))).continuousAt
      simpa using h1.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hL : edgeAngle e.1 e.2 (zLeft e ε) = Real.pi - 2 * Real.arctan (ε / r) :=
      edgeAngle_zLeft_eq hne hε
    have hR : edgeAngle e.1 e.2 (zLeft e.swap ε) = -(Real.pi - 2 * Real.arctan (ε / r)) := by
      have hsw := edgeAngle_swap (a := e.1) (b := e.2) (hav_self ε hε).2
      have h2 : edgeAngle e.2 e.1 (zLeft (e.2, e.1) ε) = Real.pi - 2 * Real.arctan (ε / r) := by
        have := edgeAngle_zLeft_eq hne.symm hε
        rwa [norm_sub_rev] at this
      have h2' : edgeAngle e.2 e.1 (zLeft e.swap ε) = Real.pi - 2 * Real.arctan (ε / r) := h2
      linarith
    rw [hL, hR]; ring
  have hlim_sum : Tendsto (fun ε : ℝ => windSum O (zLeft e ε) - windSum O (zLeft e.swap ε))
      (𝓝[>] (0 : ℝ))
      (𝓝 (2 * Real.pi * (((if e ∈ O then (1 : ℤ) else 0) - (if e.swap ∈ O then 1 else 0) : ℤ) : ℝ))) := by
    have hdiff_eq : ∀ ε, windSum O (zLeft e ε) - windSum O (zLeft e.swap ε) =
        ∑ f ∈ O, (edgeAngle f.1 f.2 (zLeft e ε) - edgeAngle f.1 f.2 (zLeft e.swap ε)) := fun ε => by
      dsimp only [windSum]; rw [← Finset.sum_sub_distrib]
    simp_rw [hdiff_eq]
    have hterm : ∀ f ∈ O, Tendsto (fun ε : ℝ => edgeAngle f.1 f.2 (zLeft e ε) - edgeAngle f.1 f.2 (zLeft e.swap ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (if f = e then 2 * Real.pi else if f = e.swap then -(2 * Real.pi) else 0)) := by
      intro f hf
      by_cases h1 : f = e
      · subst h1; simpa using hjump_e
      · by_cases h2 : f = e.swap
        · subst h2
          rw [if_neg h1, if_pos rfl]
          have hneg := hjump_e.neg
          refine hneg.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε hε
          have hL : edgeAngle e.swap.1 e.swap.2 (zLeft e ε) = -edgeAngle e.1 e.2 (zLeft e ε) :=
            edgeAngle_swap (a := e.1) (b := e.2) (hav_self ε hε).1
          have hR : edgeAngle e.swap.1 e.swap.2 (zLeft e.swap ε) = -edgeAngle e.1 e.2 (zLeft e.swap ε) :=
            edgeAngle_swap (a := e.1) (b := e.2) (hav_self ε hε).2
          rw [hL, hR]; ring
        · rw [if_neg h1, if_neg h2]
          have hm_not : midpoint ℝ e.1 e.2 ∉ segment ℝ f.1 f.2 :=
            G.midpoint_not_mem_other he (hO_sub hf) h1 h2
          have hcL : Tendsto (fun ε : ℝ => edgeAngle f.1 f.2 (zLeft e ε)) (𝓝[>] (0 : ℝ))
              (𝓝 (edgeAngle f.1 f.2 (midpoint ℝ e.1 e.2))) := by
            have h0 : zLeft e 0 = midpoint ℝ e.1 e.2 := by simp [zLeft]
            have h1 : Tendsto (fun ε : ℝ => zLeft e ε) (𝓝[>] (0 : ℝ)) (𝓝 (midpoint ℝ e.1 e.2)) := by
              rw [← h0]; exact (hzL_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
            exact (continuousAt_edgeAngle hm_not).tendsto.comp h1
          have hcR : Tendsto (fun ε : ℝ => edgeAngle f.1 f.2 (zLeft e.swap ε)) (𝓝[>] (0 : ℝ))
              (𝓝 (edgeAngle f.1 f.2 (midpoint ℝ e.1 e.2))) := by
            have h0 : zLeft e.swap 0 = midpoint ℝ e.1 e.2 := by simp [zLeft_swap]
            have h1 : Tendsto (fun ε : ℝ => zLeft e.swap ε) (𝓝[>] (0 : ℝ)) (𝓝 (midpoint ℝ e.1 e.2)) := by
              rw [← h0]; exact (hzR_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
            exact (continuousAt_edgeAngle hm_not).tendsto.comp h1
          simpa using hcL.sub hcR
    have hsum_t := tendsto_finsetSum O hterm
    have he_ne_sw : e ≠ e.swap := fun h => hne (congrArg Prod.fst h)
    have hval_sum : ∑ f ∈ O, (if f = e then 2 * Real.pi else if f = e.swap then -(2 * Real.pi) else 0) =
        2 * Real.pi * (((if e ∈ O then (1 : ℤ) else 0) - (if e.swap ∈ O then 1 else 0) : ℤ) : ℝ) := by
      have h1 : ∀ f ∈ O, (if f = e then 2 * Real.pi else if f = e.swap then -(2 * Real.pi) else 0) =
          (if f = e then 2 * Real.pi else 0) + (if f = e.swap then -(2 * Real.pi) else 0) := by
        intro f _
        by_cases ha : f = e
        · subst ha; simp [he_ne_sw]
        · by_cases hb : f = e.swap <;> simp [ha, hb, he_ne_sw.symm]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      by_cases hA : e ∈ O <;> by_cases hB : e.swap ∈ O <;> simp [hA, hB]
    rwa [hval_sum] at hsum_t
  filter_upwards [hav_ev, hlim_sum.eventually (Metric.ball_mem_nhds _ Real.pi_pos)] with ε hε_av hε_ball
  refine ⟨hε_av.1, hε_av.2, ?_⟩
  rw [Real.dist_eq] at hε_ball
  rw [windSum_eq_two_pi_mul_wind hO (fun f hf => hε_av.1 f (hO_sub hf)),
    windSum_eq_two_pi_mul_wind hO (fun f hf => hε_av.2 f (hO_sub hf))] at hε_ball
  set d : ℤ := (wind O (zLeft e ε) - wind O (zLeft e.swap ε)) -
    ((if e ∈ O then (1 : ℤ) else 0) - (if e.swap ∈ O then 1 else 0))
  have hd_eq : 2 * Real.pi * (wind O (zLeft e ε) : ℝ) - 2 * Real.pi * (wind O (zLeft e.swap ε) : ℝ) -
      2 * Real.pi * (((if e ∈ O then (1 : ℤ) else 0) - (if e.swap ∈ O then 1 else 0) : ℤ) : ℝ) =
      2 * Real.pi * (d : ℝ) := by dsimp only [d]; push_cast; ring
  rw [hd_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hε_ball
  have hlt1 : |(d : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hlt1Z : |d| < 1 := by exact_mod_cast hlt1
  have habs := abs_lt.mp hlt1Z
  have hd0 : d = 0 := by omega
  dsimp only [d] at hd0; omega

/- Section 2c: Left-collar connectivity, dual graph connectivity, and the exact winding matrix. -/

/-- Clearance radius around vertex `y ∈ G.V`: inside `closedBall y r`, every non-incident edge
is avoided, and `r < ‖w - y‖ / 2` for every neighbor `w ∈ G.nbrs y`. -/
private lemma PlaneGraph.exists_vtx_radius (G : PlaneGraph) {y : ℝ²} (hy : y ∈ G.V) :
    ∃ r > 0, (∀ f ∈ G.E, y ≠ f.1 → y ≠ f.2 → ∀ z, dist z y ≤ r → z ∉ segment ℝ f.1 f.2) ∧
      (∀ w ∈ G.nbrs y, r < ‖w - y‖ / 2) := by
  have hnoninc : ∀ f ∈ G.E, ∃ δ > 0, y ≠ f.1 → y ≠ f.2 →
      ∀ z, dist z y ≤ δ → z ∉ segment ℝ f.1 f.2 := by
    intro f hf
    by_cases h1 : y = f.1 ∨ y = f.2
    · exact ⟨1, zero_lt_one, fun ha hb => (h1.elim ha hb).elim⟩
    · push Not at h1
      have hnot : y ∉ segment ℝ f.1 f.2 := G.hE_no_vtx f hf y hy h1.1 h1.2
      have hopen : IsOpen (segment ℝ f.1 f.2)ᶜ := (isClosed_segment' f.1 f.2).isOpen_compl
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen y hnot
      exact ⟨δ / 2, by linarith, fun _ _ z hz => hball (Metric.mem_ball.mpr (by linarith))⟩
  choose δ hδ_pos hδ_spec using hnoninc
  let S : Finset ℝ :=
    insert 1 ((G.E.attach.image fun f => δ f.1 f.2) ∪
      ((G.nbrs y).image fun w => ‖w - y‖ / 4))
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let r := S.min' hS_ne
  have hr_pos : 0 < r := by
    have hr_mem : r ∈ S := Finset.min'_mem S hS_ne
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists] at hr_mem
    rcases hr_mem with hr1 | ⟨f, hf, hrf⟩ | ⟨w, hw, hrw⟩
    · rw [hr1]; exact zero_lt_one
    · rw [← hrf]; exact hδ_pos f hf
    · rw [← hrw]
      have hne : y ≠ w := (G.hE_sub (y, w) (G.mem_nbrs.mp hw)).2.2
      have : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
      linarith
  refine ⟨r, hr_pos, ?_, ?_⟩
  · intro f hf h1 h2 z hz
    have hle : r ≤ δ f hf := Finset.min'_le S _
      (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨⟨f, hf⟩, Finset.mem_attach _ _, rfl⟩)))
    exact hδ_spec f hf h1 h2 z (le_trans hz hle)
  · intro w hw
    have hle : r ≤ ‖w - y‖ / 4 := Finset.min'_le S _
      (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨w, hw, rfl⟩)))
    have hne : y ≠ w := (G.hE_sub (y, w) (G.mem_nbrs.mp hw)).2.2
    have hpos : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    linarith

/-- Any point `y + s • rotCW u₀ θ` inside the vertex clearance disk whose clockwise angle `θ`
avoids all incident rays from `y` avoids the entire plane graph `G`. -/
private lemma PlaneGraph.sector_avoids (G : PlaneGraph) {y : ℝ²} {r : ℝ}
    (hr_noninc : ∀ f ∈ G.E, y ≠ f.1 → y ≠ f.2 → ∀ z, dist z y ≤ r → z ∉ segment ℝ f.1 f.2)
    {u₀ : ℝ²} (hu₀ : ‖u₀‖ = 1) {θ s : ℝ}
    (hθ0 : 0 < θ) (hθ2 : θ ≤ 2 * Real.pi)
    (hs0 : 0 < s) (hsr : s ≤ r)
    (havoid : ∀ w ∈ G.nbrs y, cwAngle u₀ (w - y) ≠ θ) :
    G.avoids (y + s • rotCW u₀ θ) := by
  have hu₀_ne : u₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hu₀; norm_num at hu₀
  have hrot_norm : ‖rotCW u₀ θ‖ = 1 := by rw [norm_rotCW, hu₀]
  have hrot_ne : rotCW u₀ θ ≠ 0 := by intro h0; rw [h0, norm_zero] at hrot_norm; norm_num at hrot_norm
  have hdist : dist (y + s • rotCW u₀ θ) y = s := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le, hrot_norm, mul_one]
  intro f hf hmem
  by_cases h1 : y = f.1
  · have hw : f.2 ∈ G.nbrs y := G.mem_nbrs.mpr (h1 ▸ hf)
    rw [← h1] at hmem
    obtain ⟨α, β, hα, hβ, hαβ, heq⟩ := hmem
    have hdiff : s • rotCW u₀ θ = β • (f.2 - y) := by
      ext i
      have hi := congrArg (fun p : ℝ² => p i) heq
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      linear_combination (y i) * hαβ - hi
    have hβ_pos : 0 < β := by
      by_contra hle; push Not at hle
      have hβ0 : β = 0 := le_antisymm hle hβ
      rw [hβ0, zero_smul] at hdiff
      have h0 : ‖s • rotCW u₀ θ‖ = 0 := by rw [hdiff, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg hs0.le, hrot_norm, mul_one] at h0
      linarith
    have hfw_ne : f.2 - y ≠ 0 := sub_ne_zero.mpr (G.hE_sub f hf).2.2.symm |>.imp (by rw [← h1]; exact id)
    have hang : cwAngle u₀ (f.2 - y) = cwAngle u₀ (rotCW u₀ θ) := by
      apply (cwAngle_eq_iff_pos_smul hu₀_ne hfw_ne hrot_ne).mpr
      refine ⟨β / s, div_pos hβ_pos hs0, ?_⟩
      rw [div_eq_inv_mul, mul_smul, ← hdiff, inv_smul_smul₀ hs0.ne']
    rw [cwAngle_rotCW hu₀_ne hθ0 hθ2] at hang
    exact havoid f.2 hw hang
  · by_cases h2 : y = f.2
    · have hw : f.1 ∈ G.nbrs y := G.mem_nbrs.mpr (by
        have hsw := G.hE_sym f hf; dsimp only [Prod.swap] at hsw; rwa [← h2] at hsw)
      rw [segment_symm, ← h2] at hmem
      obtain ⟨α, β, hα, hβ, hαβ, heq⟩ := hmem
      have hdiff : s • rotCW u₀ θ = β • (f.1 - y) := by
        ext i
        have hi := congrArg (fun p : ℝ² => p i) heq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
        linear_combination (y i) * hαβ - hi
      have hβ_pos : 0 < β := by
        by_contra hle; push Not at hle
        have hβ0 : β = 0 := le_antisymm hle hβ
        rw [hβ0, zero_smul] at hdiff
        have h0 : ‖s • rotCW u₀ θ‖ = 0 := by rw [hdiff, norm_zero]
        rw [norm_smul, Real.norm_of_nonneg hs0.le, hrot_norm, mul_one] at h0
        linarith
      have hfw_ne : f.1 - y ≠ 0 := by
        have := (G.hE_sub f hf).2.2; rw [← h2] at this; exact sub_ne_zero.mpr this
      have hang : cwAngle u₀ (f.1 - y) = cwAngle u₀ (rotCW u₀ θ) := by
        apply (cwAngle_eq_iff_pos_smul hu₀_ne hfw_ne hrot_ne).mpr
        refine ⟨β / s, div_pos hβ_pos hs0, ?_⟩
        rw [div_eq_inv_mul, mul_smul, ← hdiff, inv_smul_smul₀ hs0.ne']
      rw [cwAngle_rotCW hu₀_ne hθ0 hθ2] at hang
      exact havoid f.1 hw hang
    · exact hr_noninc f hf h1 h2 _ (by linarith) hmem

private lemma continuous_rotCW (u : ℝ²) : Continuous (fun θ : ℝ => rotCW u θ) := by
  dsimp only [rotCW]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · change Continuous (fun θ : ℝ => Real.cos θ * u 0 + Real.sin θ * u 1); fun_prop
  · change Continuous (fun θ : ℝ => -Real.sin θ * u 0 + Real.cos θ * u 1); fun_prop

/-- Straight-collar invariance along an edge `(a, b) ∈ G.E` on either side (`σ = 1` gives the
left side of `(a, b)`, `σ = -1` gives the left side of `(b, a)`). For small `ε > 0`, the segment
from `midpoint a b + (σ * ε) • rot90 w` to `a + r • rotCW w (-σ * arcsin (ε / r))` avoids `G`. -/
private lemma PlaneGraph.straight_collar_seg (G : PlaneGraph) {a b : ℝ²} (hab : (a, b) ∈ G.E)
    {r : ℝ} (hr0 : 0 < r) (hr_lt : r < ‖b - a‖ / 2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        G.avoids ((1 - t) • (midpoint ℝ a b + (σ * ε) • rot90 ((‖b - a‖⁻¹ : ℝ) • (b - a))) +
          t • (a + r • rotCW ((‖b - a‖⁻¹ : ℝ) • (b - a)) (-σ * Real.arcsin (ε / r)))) := by
  let w : ℝ² := (‖b - a‖⁻¹ : ℝ) • (b - a)
  have hne : a ≠ b := (G.hE_sub (a, b) hab).2.2
  have hba_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hba_pos.le),
      inv_mul_cancel₀ hba_pos.ne']
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hrot_id : ∀ θ : ℝ, rotCW w (-σ * θ) = Real.cos θ • w + (σ * Real.sin θ) • rot90 w := by
    intro θ
    rcases hσ with rfl | rfl
    · ext i; fin_cases i
      · change Real.cos (-1 * θ) * w 0 + Real.sin (-1 * θ) * w 1 =
          Real.cos θ * w 0 + (1 * Real.sin θ) * (-w 1)
        rw [show (-1 * θ : ℝ) = -θ by ring, Real.cos_neg, Real.sin_neg]; ring
      · change -Real.sin (-1 * θ) * w 0 + Real.cos (-1 * θ) * w 1 =
          Real.cos θ * w 1 + (1 * Real.sin θ) * w 0
        rw [show (-1 * θ : ℝ) = -θ by ring, Real.cos_neg, Real.sin_neg]; ring
    · ext i; fin_cases i
      · change Real.cos (- -1 * θ) * w 0 + Real.sin (- -1 * θ) * w 1 =
          Real.cos θ * w 0 + (-1 * Real.sin θ) * (-w 1)
        rw [show (- -1 * θ : ℝ) = θ by ring]; ring
      · change -Real.sin (- -1 * θ) * w 0 + Real.cos (- -1 * θ) * w 1 =
          Real.cos θ * w 1 + (-1 * Real.sin θ) * w 0
        rw [show (- -1 * θ : ℝ) = θ by ring]; ring
  have hK_open : ∀ s ∈ Set.Icc (r / 2) (‖b - a‖ / 2), a + s • w ∈ openSegment ℝ a b := by
    intro s ⟨hs1, hs2⟩
    have hlam_pos : 0 < s / ‖b - a‖ := div_pos (by linarith) hba_pos
    have hlam_lt : s / ‖b - a‖ < 1 := (div_lt_one hba_pos).mpr (by linarith)
    refine ⟨1 - s / ‖b - a‖, s / ‖b - a‖, by linarith, hlam_pos, by ring, ?_⟩
    ext i
    simp only [w, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_eq_mul_inv]; ring
  have hK_disj : ∀ f ∈ G.E, f ≠ (a, b) → f ≠ (b, a) →
      ∃ ε_f > 0, ∀ s ∈ Set.Icc (r / 2) (‖b - a‖ / 2), ∀ q, dist q (a + s • w) < ε_f →
        q ∉ segment ℝ f.1 f.2 := by
    intro f hf hne1 hne2
    let φ : ℝ → ℝ² := fun s => a + s • w
    let g : ℝ → ℝ := fun s => Metric.infDist (φ s) (segment ℝ f.1 f.2)
    have hg_cont : Continuous g :=
      (Metric.continuous_infDist_pt (segment ℝ f.1 f.2)).comp (by fun_prop)
    have hIcc_ne : (Set.Icc (r / 2) (‖b - a‖ / 2)).Nonempty := ⟨r / 2, le_rfl, by linarith⟩
    obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hg_cont.continuousOn
    have hnot : φ s₀ ∉ segment ℝ f.1 f.2 := by
      have hop : φ s₀ ∈ openSegment ℝ a b := hK_open s₀ hs₀
      have hseg : φ s₀ ∈ segment ℝ a b := openSegment_subset_segment ℝ _ _ hop
      by_cases h1 : a = f.1
      · have h2 : b ≠ f.2 := fun h2 => hne1 (Prod.ext h1.symm h2.symm)
        exact Set.disjoint_left.mp (G.hE_no_overlap (a, b) hab f hf h1 h2) hop
      · by_cases h2 : a = f.2
        · have h3 : b ≠ f.1 := fun h3 => hne2 (Prod.ext h3.symm h2.symm)
          have hd := G.hE_no_overlap (a, b) hab f.swap (G.hE_sym f hf) h2 h3
          rw [segment_symm] at hd; exact Set.disjoint_left.mp hd hop
        · by_cases h3 : b = f.1
          · have h4 : a ≠ f.2 := fun h4 => hne2 (Prod.ext h3.symm h4.symm)
            have hd := G.hE_no_overlap (b, a) (G.hE_sym (a, b) hab) f hf h3 h4
            rw [openSegment_symm] at hd; exact Set.disjoint_left.mp hd hop
          · by_cases h4 : b = f.2
            · have hd := G.hE_no_overlap (b, a) (G.hE_sym (a, b) hab) f.swap (G.hE_sym f hf) h4 h1
              rw [openSegment_symm, segment_symm] at hd; exact Set.disjoint_left.mp hd hop
            · exact Set.disjoint_left.mp (G.hE_disj (a, b) hab f hf h1 h2 h3 h4) hseg
    have hopen : IsOpen (segment ℝ f.1 f.2)ᶜ := (isClosed_segment' f.1 f.2).isOpen_compl
    obtain ⟨δf, hδf_pos, hball⟩ := Metric.isOpen_iff.mp hopen (φ s₀) hnot
    have hg_pos : 0 < g s₀ := by
      have hle : δf ≤ g s₀ := by
        refine (Metric.le_infDist ⟨f.1, left_mem_segment ℝ f.1 f.2⟩).mpr fun y hy => ?_
        by_contra hlt; push Not at hlt
        exact hball (Metric.mem_ball.mpr (by rwa [dist_comm])) hy
      linarith
    refine ⟨g s₀, hg_pos, fun s hs q hq hmem => ?_⟩
    have h1 : g s ≤ dist (φ s) q := Metric.infDist_le_dist_of_mem hmem
    have h2 : g s₀ ≤ g s := hmin hs
    rw [dist_comm] at h1
    linarith
  have hmid_eq : midpoint ℝ a b = a + (‖b - a‖ / 2) • w := by
    rw [midpoint_eq_smul_add]
    ext i
    simp only [w, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]
    have hmul : ‖b - a‖ / 2 * ‖b - a‖⁻¹ = 1 / 2 := by field_simp [hba_pos.ne']
    linear_combination -(b i - a i) * hmul
  have hpt_formula : ∀ ε, 0 < ε → ε ≤ r / 2 →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ((1 - t) * (‖b - a‖ / 2) + t * (r * Real.cos (Real.arcsin (ε / r)))) ∈
          Set.Icc (r / 2) (‖b - a‖ / 2) ∧
        (1 - t) • (midpoint ℝ a b + (σ * ε) • rot90 w) +
          t • (a + r • rotCW w (-σ * Real.arcsin (ε / r))) =
        (a + ((1 - t) * (‖b - a‖ / 2) + t * (r * Real.cos (Real.arcsin (ε / r)))) • w) +
          (σ * ε) • rot90 w := by
    intro ε hε hεr t ⟨ht0, ht1⟩
    set δ := Real.arcsin (ε / r)
    have hdiv_le : ε / r ≤ 1 / 2 := (div_le_iff₀ hr0).mpr (by linarith)
    have hdiv_nonneg : 0 ≤ ε / r := div_nonneg hε.le hr0.le
    have hsin : Real.sin δ = ε / r := Real.sin_arcsin (by linarith) (by linarith)
    have hcos : Real.cos δ = Real.sqrt (1 - (ε / r) ^ 2) := Real.cos_arcsin (ε / r)
    have hcos_ge : 1 / 2 ≤ Real.cos δ := by
      rw [hcos]
      have h34 : (1 / 2 : ℝ) ^ 2 ≤ 1 - (ε / r) ^ 2 := by nlinarith
      calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (1 - (ε / r) ^ 2) := Real.sqrt_le_sqrt h34
    have hcos_le : Real.cos δ ≤ 1 := Real.cos_le_one δ
    have hrcos_ge : r / 2 ≤ r * Real.cos δ := by nlinarith
    have hrcos_le : r * Real.cos δ ≤ ‖b - a‖ / 2 := by nlinarith
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
    have hp₁ : a + r • rotCW w (-σ * δ) = a + (r * Real.cos δ) • w + (σ * ε) • rot90 w := by
      rw [hrot_id δ, smul_add, smul_smul r (Real.cos δ) w,
        smul_smul r (σ * Real.sin δ) (rot90 w), hsin]
      have hr_cancel : r * (σ * (ε / r)) = σ * ε := by field_simp [hr0.ne']
      rw [hr_cancel]; abel
    rw [hp₁, hmid_eq]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hall_other : ∀ f ∈ G.E, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) • (midpoint ℝ a b + (σ * ε) • rot90 w) +
          t • (a + r • rotCW w (-σ * Real.arcsin (ε / r))) ∉ segment ℝ f.1 f.2 := by
    intro f hf
    by_cases h1 : f = (a, b) ∨ f = (b, a)
    · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < r / 2 by linarith)]
        with ε hε hεr t ht hmem
      have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
      obtain ⟨_, hform⟩ := hpt_formula ε hε_pos hεr.2.le t ht
      have hseg : (1 - t) • (midpoint ℝ a b + (σ * ε) • rot90 w) +
          t • (a + r • rotCW w (-σ * Real.arcsin (ε / r))) ∈ segment ℝ a b := by
        rcases h1 with rfl | rfl
        · exact hmem
        · rwa [segment_symm] at hmem
      have hperp_seg : ∀ x ∈ segment ℝ a b, inner ℝ (x - a) (rot90 w) = 0 := by
        rintro x ⟨α, β, _, _, hαβ, rfl⟩
        have hsub : α • a + β • b - a = β • (b - a) := by
          ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination (a i) * hαβ
        rw [hsub, inner_smul_left]; simp only [conj_trivial]
        have h0 : inner ℝ (b - a) (rot90 w) = 0 := by
          rw [inner_eq_coords, (rot90_coords w).1, (rot90_coords w).2]
          dsimp only [w]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [h0, mul_zero]
      set s := (1 - t) * (‖b - a‖ / 2) + t * (r * Real.cos (Real.arcsin (ε / r)))
      have hperp_pt : inner ℝ (((a + s • w) + (σ * ε) • rot90 w) - a) (rot90 w) = σ * ε := by
        have hsub : ((a + s • w) + (σ * ε) • rot90 w) - a = s • w + (σ * ε) • rot90 w := by abel
        rw [hsub, inner_add_left, inner_smul_left (x := w) (y := rot90 w) (r := s),
          inner_smul_left (x := rot90 w) (y := rot90 w) (r := σ * ε),
          real_inner_self_eq_norm_sq, norm_rot90, hw_norm]
        simp only [conj_trivial]
        have h0 : inner ℝ w (rot90 w) = 0 := by
          rw [inner_eq_coords, (rot90_coords w).1, (rot90_coords w).2]; ring
        rw [h0]; ring
      have h0 := hperp_seg _ hseg
      rw [hform, hperp_pt] at h0
      rcases hσ with rfl | rfl <;> linarith
    · push Not at h1
      obtain ⟨εf, hεf_pos, hεf_spec⟩ := hK_disj f hf h1.1 h1.2
      filter_upwards [self_mem_nhdsWithin,
        Ioo_mem_nhdsGT (lt_min (show (0 : ℝ) < r / 2 by linarith) hεf_pos)] with ε hε hε_lt t ht
      have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
      have hεr : ε ≤ r / 2 := le_trans hε_lt.2.le (min_le_left _ _)
      have hεf : ε < εf := lt_of_lt_of_le hε_lt.2 (min_le_right _ _)
      obtain ⟨hs_mem, hform⟩ := hpt_formula ε hε_pos hεr t ht
      rw [hform]
      refine hεf_spec _ hs_mem _ ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_rot90, hw_norm, mul_one,
        Real.norm_eq_abs, abs_mul, hσ_abs, one_mul, abs_of_pos hε_pos]
      exact hεf
  filter_upwards [(Finset.eventually_all G.E).mpr hall_other] with ε hε t ht f hf
  exact hε f hf t ht

/-- Left-collar invariance along a face step `e ↦ G.rho e`: for all sufficiently small `ε > 0`,
`wind O (zLeft e ε) = wind O (zLeft (G.rho e) ε)` for every `O ∈ G.faces`. -/
private lemma PlaneGraph.collar_step (G : PlaneGraph) {e : ℝ² × ℝ²} (he : e ∈ G.E)
    {O : Finset (ℝ² × ℝ²)} (hO : O ∈ G.faces) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), wind O (zLeft e ε) = wind O (zLeft (G.rho e) ε) := by
  have hO_sub : O ⊆ G.E := ((G.orbit_basic).2.2.1 O hO).1
  let x := e.1
  let y := e.2
  have hxy : (x, y) ∈ G.E := he
  have hyx : (y, x) ∈ G.E := G.hE_sym e he
  have hyV : y ∈ G.V := (G.hE_sub e he).2.1
  have hx_nbr : x ∈ G.nbrs y := G.mem_nbrs.mpr hyx
  let z := G.nextCW y x
  have hrho_eq : G.rho e = (y, z) := by dsimp only [PlaneGraph.rho, z, x, y]; rw [if_pos he]
  have hz_spec := G.nextCW_spec hxy
  have hyz : (y, z) ∈ G.E := hz_spec.1
  have hz_nbr : z ∈ G.nbrs y := G.mem_nbrs.mpr hyz
  have hxy_ne : x ≠ y := (G.hE_sub e he).2.2
  have hyz_ne : y ≠ z := (G.hE_sub (y, z) hyz).2.2
  obtain ⟨r, hr0, hr_noninc, hr_lt⟩ := G.exists_vtx_radius hyV
  have hr_lt_x : r < ‖x - y‖ / 2 := hr_lt x hx_nbr
  have hr_lt_z : r < ‖z - y‖ / 2 := hr_lt z hz_nbr
  let u₁ : ℝ² := (‖x - y‖⁻¹ : ℝ) • (x - y)
  let u₂ : ℝ² := (‖z - y‖⁻¹ : ℝ) • (z - y)
  have hu₁_norm : ‖u₁‖ = 1 := by
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy_ne)
    dsimp only [u₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hu₂_norm : ‖u₂‖ = 1 := by
    have hpos : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz_ne.symm)
    dsimp only [u₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hu₁_ne : u₁ ≠ 0 := by intro h0; rw [h0, norm_zero] at hu₁_norm; norm_num at hu₁_norm
  have hu₂_ne : u₂ ≠ 0 := by intro h0; rw [h0, norm_zero] at hu₂_norm; norm_num at hu₂_norm
  let Θ := cwAngle u₁ u₂
  have hΘ_pos : 0 < Θ := (cwAngle_mem_Ioc u₁ u₂).1
  have hΘ_le : Θ ≤ 2 * Real.pi := (cwAngle_mem_Ioc u₁ u₂).2
  have hcw_u₁ : ∀ v : ℝ², v ≠ 0 → cwAngle u₁ v = cwAngle (x - y) v := by
    intro v hv
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy_ne)
    have hdiv : toC u₁ / toC v = ((‖x - y‖⁻¹ : ℝ) : ℂ) * (toC (x - y) / toC v) := by
      dsimp only [u₁]; rw [toC_smul]; ring
    dsimp only [cwAngle]; rw [hdiv, Complex.arg_real_mul _ (inv_pos.mpr hpos)]
  have hΘ_eq : Θ = cwAngle (x - y) (z - y) := by
    dsimp only [Θ]
    rw [hcw_u₁ u₂ hu₂_ne]
    have hpos : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz_ne.symm)
    exact (cwAngle_eq_iff_pos_smul (sub_ne_zero.mpr hxy_ne) (sub_ne_zero.mpr hyz_ne.symm) hu₂_ne).mpr
      ⟨‖z - y‖⁻¹, inv_pos.mpr hpos, rfl⟩ |>.symm
  have hu₂_eq : u₂ = rotCW u₁ Θ := by
    have h := eq_smul_rotCW_cwAngle hu₁_ne hu₂_ne
    rw [hu₁_norm, hu₂_norm, div_one, one_smul] at h
    exact h
  have hrot_sub : ∀ δ : ℝ, rotCW u₂ (-δ) = rotCW u₁ (Θ - δ) := by
    intro δ
    rw [hu₂_eq]
    have hC : toC (rotCW (rotCW u₁ Θ) (-δ)) = toC (rotCW u₁ (Θ - δ)) := by
      rw [toC_rotCW, toC_rotCW, toC_rotCW, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    ext i; fin_cases i
    · exact congrArg Complex.re hC
    · exact congrArg Complex.im hC
  have hseg1 := G.straight_collar_seg hyx hr0 hr_lt_x (σ := -1) (Or.inr rfl)
  have hseg2 := G.straight_collar_seg hyz hr0 hr_lt_z (σ := 1) (Or.inl rfl)
  have harcsin_lim : Tendsto (fun ε : ℝ => Real.arcsin (ε / r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => Real.arcsin (ε / r)) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hδ_small : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < Real.arcsin (ε / r) ∧ Real.arcsin (ε / r) < Θ / 2 := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hr0,
      harcsin_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < Θ / 2 by linarith))] with ε hε hεr hlt
    exact ⟨Real.arcsin_pos.mpr (div_pos hε hr0), hlt⟩
  filter_upwards [hseg1, hseg2, hδ_small] with ε h1 h2 ⟨hδ_pos, hδ_lt⟩
  set δ := Real.arcsin (ε / r)
  let q₁ := y + r • rotCW u₁ δ
  let q₂ := y + r • rotCW u₁ (Θ - δ)
  -- Piece 1: zLeft e ε → q₁
  have hL_eq : zLeft e ε = midpoint ℝ y x + (-1 * ε) • rot90 u₁ := by
    dsimp only [zLeft, x, y, u₁]
    rw [midpoint_comm, norm_sub_rev]
    ext i; fin_cases i
    · change midpoint ℝ e.2 e.1 0 + ε * -(‖e.1 - e.2‖⁻¹ * (e.2 1 - e.1 1)) =
        midpoint ℝ e.2 e.1 0 + -1 * ε * -(‖e.1 - e.2‖⁻¹ * (e.1 1 - e.2 1)); ring
    · change midpoint ℝ e.2 e.1 1 + ε * (‖e.1 - e.2‖⁻¹ * (e.2 0 - e.1 0)) =
        midpoint ℝ e.2 e.1 1 + -1 * ε * (‖e.1 - e.2‖⁻¹ * (e.1 0 - e.2 0)); ring
  have hq₁_eq : q₁ = y + r • rotCW u₁ (-(-1) * δ) := by dsimp only [q₁]; rw [show (-(-1 : ℝ) * δ) = δ by ring]
  have hw1 : wind O (zLeft e ε) = wind O q₁ := by
    let γ : ℝ → ℝ² := fun t => (1 - t) • zLeft e ε + t • q₁
    have hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := (by fun_prop : Continuous γ).continuousOn
    have hav : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ O, γ t ∉ segment ℝ f.1 f.2 := by
      intro t ht f hf
      have h := h1 t ht f (hO_sub hf)
      dsimp only [γ]; rwa [hL_eq, hq₁_eq]
    have hres := wind_const_on_path hO hcont hav
    simpa [γ] using hres
  -- Piece 2: q₁ → q₂ along the circular arc inside the open CW sector (0, Θ)
  have hw2 : wind O q₁ = wind O q₂ := by
    let γ : ℝ → ℝ² := fun t => y + r • rotCW u₁ (δ + t * (Θ - 2 * δ))
    have hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
      have hlin : Continuous (fun t : ℝ => δ + t * (Θ - 2 * δ)) := by fun_prop
      have h1 : Continuous (fun t : ℝ => rotCW u₁ (δ + t * (Θ - 2 * δ))) :=
        (continuous_rotCW u₁).comp hlin
      exact (continuous_const.add (Continuous.const_smul h1 r)).continuousOn
    have hav : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ O, γ t ∉ segment ℝ f.1 f.2 := by
      intro t ⟨ht0, ht1⟩ f hf
      set θ := δ + t * (Θ - 2 * δ)
      have hθ_lo : 0 < θ := by dsimp only [θ]; nlinarith
      have hθ_hi : θ < Θ := by dsimp only [θ]; nlinarith
      have hsec := G.sector_avoids hr_noninc hu₁_norm hθ_lo (by linarith) hr0 le_rfl (fun w hw heq => by
        have hw_ne : w - y ≠ 0 := sub_ne_zero.mpr (G.hE_sub (y, w) (G.mem_nbrs.mp hw)).2.2.symm
        rw [hcw_u₁ (w - y) hw_ne] at heq
        have hmin := hz_spec.2 w (G.mem_nbrs.mp hw)
        linarith [hΘ_eq])
      exact hsec f (hO_sub hf)
    have hres := wind_const_on_path hO hcont hav
    have hγ0 : γ 0 = q₁ := by simp [γ, q₁]
    have hγ1 : γ 1 = q₂ := by dsimp only [γ, q₂]; congr 2; ring
    rwa [hγ0, hγ1] at hres
  -- Piece 3: q₂ → zLeft (G.rho e) ε
  have hR_eq : zLeft (G.rho e) ε = midpoint ℝ y z + (1 * ε) • rot90 u₂ := by
    rw [hrho_eq]; dsimp only [zLeft, u₂]; rw [one_mul]
  have hq₂_eq : q₂ = y + r • rotCW u₂ (-(1 : ℝ) * δ) := by
    dsimp only [q₂]; rw [show -(1 : ℝ) * δ = -δ by ring, hrot_sub δ]
  have hw3 : wind O (zLeft (G.rho e) ε) = wind O q₂ := by
    let γ : ℝ → ℝ² := fun t => (1 - t) • zLeft (G.rho e) ε + t • q₂
    have hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := (by fun_prop : Continuous γ).continuousOn
    have hav : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ O, γ t ∉ segment ℝ f.1 f.2 := by
      intro t ht f hf
      have h := h2 t ht f (hO_sub hf)
      dsimp only [γ]; rwa [hR_eq, hq₂_eq]
    have hres := wind_const_on_path hO hcont hav
    simpa [γ] using hres
  omega

/-- Ray-to-collar connection: if `x ∈ G.V` has at least one neighbor and the short open ray
`x + s • ν` (`0 < s ≤ R`) avoids `G`, then there exists an incoming edge `(w, x) ∈ G.E` and
radius `r > 0` (`r / ‖ν‖ ≤ R`) such that for EVERY `O ∈ G.faces`,
`∀ᶠ ε in 𝓝[>] 0, wind O (zLeft (w, x) ε) = wind O (x + (r / ‖ν‖) • ν)`. -/
private lemma PlaneGraph.ray_collar (G : PlaneGraph) {x : ℝ²} (hx : x ∈ G.V)
    (hnbr : (G.nbrs x).Nonempty) {ν : ℝ²} (hν : ν ≠ 0) {R : ℝ} (hR : 0 < R)
    (hray : ∀ s ∈ Set.Ioc (0 : ℝ) R, G.avoids (x + s • ν)) :
    ∃ w ∈ G.nbrs x, (∀ u ∈ G.nbrs x, cwAngle (w - x) ν ≤ cwAngle (u - x) ν) ∧
      ∃ r > 0, r / ‖ν‖ ≤ R ∧
      ∀ O ∈ G.faces, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        wind O (zLeft (w, x) ε) = wind O (x + (r / ‖ν‖) • ν) := by
  have hν_pos : 0 < ‖ν‖ := norm_pos_iff.mpr hν
  let v : ℝ² := (‖ν‖⁻¹ : ℝ) • ν
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hν_pos.le), inv_mul_cancel₀ hν_pos.ne']
  have hv_ne : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
  obtain ⟨w, hw_nbr, hw_min⟩ := Finset.exists_min_image (G.nbrs x) (fun u => cwAngle (u - x) v) hnbr
  have hxw : (x, w) ∈ G.E := G.mem_nbrs.mp hw_nbr
  have hwx : (w, x) ∈ G.E := G.hE_sym (x, w) hxw
  have hwx_ne : w ≠ x := (G.hE_sub (w, x) hwx).2.2
  let u₁ : ℝ² := (‖w - x‖⁻¹ : ℝ) • (w - x)
  have hu₁_norm : ‖u₁‖ = 1 := by
    have hpos : 0 < ‖w - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwx_ne)
    dsimp only [u₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hu₁_ne : u₁ ≠ 0 := by intro h0; rw [h0, norm_zero] at hu₁_norm; norm_num at hu₁_norm
  have hcw_u₁ : ∀ z : ℝ², z ≠ 0 → cwAngle u₁ z = cwAngle (w - x) z := by
    intro z hz
    have hpos : 0 < ‖w - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwx_ne)
    have hdiv : toC u₁ / toC z = ((‖w - x‖⁻¹ : ℝ) : ℂ) * (toC (w - x) / toC z) := by
      dsimp only [u₁]; rw [toC_smul]; ring
    dsimp only [cwAngle]; rw [hdiv, Complex.arg_real_mul _ (inv_pos.mpr hpos)]
  let φ := cwAngle u₁ v
  have hφ_pos : 0 < φ := (cwAngle_mem_Ioc u₁ v).1
  have hφ_le : φ ≤ 2 * Real.pi := (cwAngle_mem_Ioc u₁ v).2
  -- No neighbor ray can coincide with v
  have hno_ray_hit : ∀ u ∈ G.nbrs x, cwAngle u₁ (u - x) ≠ φ := by
    intro u hu heq
    have hu_ne : u - x ≠ 0 := sub_ne_zero.mpr (G.hE_sub (x, u) (G.mem_nbrs.mp hu)).2.2.symm
    obtain ⟨c, hc, hvc⟩ := (cwAngle_eq_iff_pos_smul hu₁_ne hu_ne hv_ne).mp heq
    let s := min R (1 / (c * ‖ν‖))
    have hs_pos : 0 < s := lt_min hR (div_pos zero_lt_one (mul_pos hc hν_pos))
    have hs_le : s ≤ R := min_le_left _ _
    have hsc_le : s * (c * ‖ν‖) ≤ 1 := by
      have h1 : s ≤ 1 / (c * ‖ν‖) := min_le_right _ _
      exact (le_div_iff₀ (mul_pos hc hν_pos)).mp h1
    have hmem : x + s • ν ∈ segment ℝ x u := by
      refine ⟨1 - s * (c * ‖ν‖), s * (c * ‖ν‖), by linarith, by positivity, by ring, ?_⟩
      have hν_eq : ν = (c * ‖ν‖) • (u - x) := by
        calc ν = ‖ν‖ • v := by dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ hν_pos.ne', one_smul]
          _ = ‖ν‖ • (c • (u - x)) := by rw [hvc]
          _ = (c * ‖ν‖) • (u - x) := by rw [smul_smul, mul_comm]
      conv_rhs => rw [hν_eq, smul_smul]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    exact hray s ⟨hs_pos, hs_le⟩ (x, u) (G.mem_nbrs.mp hu) hmem
  -- Every neighbor u ∈ G.nbrs x has φ < cwAngle u₁ (u - x)
  have hgt_φ : ∀ u ∈ G.nbrs x, φ < cwAngle u₁ (u - x) := by
    intro u hu
    have hne_φ := hno_ray_hit u hu
    by_contra hle; push Not at hle
    have hlt : cwAngle u₁ (u - x) < φ := lt_of_le_of_ne hle hne_φ
    have hu_ne : u - x ≠ 0 := sub_ne_zero.mpr (G.hE_sub (x, u) (G.mem_nbrs.mp hu)).2.2.symm
    have hlt' : cwAngle (w - x) (u - x) < cwAngle (w - x) v := by
      dsimp only [φ] at hlt; rwa [hcw_u₁ _ hu_ne, hcw_u₁ _ hv_ne] at hlt
    have hadd := cwAngle_add (sub_ne_zero.mpr hwx_ne) hu_ne hv_ne
    have hmin_u : cwAngle (w - x) v ≤ cwAngle (u - x) v := hw_min u hu
    by_cases hsum : cwAngle (w - x) (u - x) + cwAngle (u - x) v ≤ 2 * Real.pi
    · have heq := hadd.1 hsum
      have hpos := (cwAngle_mem_Ioc (w - x) (u - x)).1
      linarith
    · push Not at hsum
      have heq := hadd.2 hsum
      have hle2 := (cwAngle_mem_Ioc (u - x) v).2
      linarith
  obtain ⟨r₀, hr₀_pos, hr₀_noninc, hr₀_lt⟩ := G.exists_vtx_radius hx
  let r := min r₀ (R * ‖ν‖)
  have hr_pos : 0 < r := lt_min hr₀_pos (mul_pos hR hν_pos)
  have hr_le_r₀ : r ≤ r₀ := min_le_left _ _
  have hr_noninc : ∀ f ∈ G.E, x ≠ f.1 → x ≠ f.2 → ∀ z, dist z x ≤ r → z ∉ segment ℝ f.1 f.2 :=
    fun f hf h1 h2 z hz => hr₀_noninc f hf h1 h2 z (le_trans hz hr_le_r₀)
  have hr_lt_w : r < ‖w - x‖ / 2 := lt_of_le_of_lt hr_le_r₀ (hr₀_lt w hw_nbr)
  have hr_div_le : r / ‖ν‖ ≤ R := (div_le_iff₀ hν_pos).mpr (min_le_right _ _)
  have hv_eq : v = rotCW u₁ φ := by
    have h := eq_smul_rotCW_cwAngle hu₁_ne hv_ne
    rw [hu₁_norm, hv_norm, div_one, one_smul] at h; exact h
  have hpt_eq : x + (r / ‖ν‖) • ν = x + r • rotCW u₁ φ := by
    rw [← hv_eq]; dsimp only [v]; rw [smul_smul, div_eq_mul_inv]
  have hw_min_ν : ∀ u ∈ G.nbrs x, cwAngle (w - x) ν ≤ cwAngle (u - x) ν := by
    intro u hu
    have hcw_eq : ∀ z : ℝ², z ≠ 0 → cwAngle z ν = cwAngle z v := by
      intro z hz
      exact (cwAngle_eq_iff_pos_smul hz hν hv_ne).mpr ⟨‖ν‖⁻¹, inv_pos.mpr hν_pos, rfl⟩
    have hu_ne : u - x ≠ 0 := sub_ne_zero.mpr (G.hE_sub (x, u) (G.mem_nbrs.mp hu)).2.2.symm
    rw [hcw_eq (w - x) (sub_ne_zero.mpr hwx_ne), hcw_eq (u - x) hu_ne]
    exact hw_min u hu
  refine ⟨w, hw_nbr, hw_min_ν, r, hr_pos, hr_div_le, fun O hO => ?_⟩
  have hO_sub : O ⊆ G.E := ((G.orbit_basic).2.2.1 O hO).1
  have hseg := G.straight_collar_seg hxw hr_pos hr_lt_w (σ := -1) (Or.inr rfl)
  have harcsin_lim : Tendsto (fun ε : ℝ => Real.arcsin (ε / r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => Real.arcsin (ε / r)) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hδ_small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Real.arcsin (ε / r) ∧ Real.arcsin (ε / r) < φ := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hr_pos,
      harcsin_lim.eventually (Iio_mem_nhds hφ_pos)] with ε hε hεr hlt
    exact ⟨Real.arcsin_pos.mpr (div_pos hε hr_pos), hlt⟩
  filter_upwards [hseg, hδ_small] with ε h1 ⟨hδ_pos, hδ_lt⟩
  set δ := Real.arcsin (ε / r)
  let q₁ := x + r • rotCW u₁ δ
  let q₂ := x + r • rotCW u₁ φ
  have hL_eq : zLeft (w, x) ε = midpoint ℝ x w + (-1 * ε) • rot90 u₁ := by
    dsimp only [zLeft, u₁]
    rw [midpoint_comm, norm_sub_rev]
    ext i; fin_cases i
    · change midpoint ℝ x w 0 + ε * -(‖w - x‖⁻¹ * (x 1 - w 1)) =
        midpoint ℝ x w 0 + -1 * ε * -(‖w - x‖⁻¹ * (w 1 - x 1)); ring
    · change midpoint ℝ x w 1 + ε * (‖w - x‖⁻¹ * (x 0 - w 0)) =
        midpoint ℝ x w 1 + -1 * ε * (‖w - x‖⁻¹ * (w 0 - x 0)); ring
  have hq₁_eq : q₁ = x + r • rotCW u₁ (-(-1) * δ) := by dsimp only [q₁]; rw [show (-(-1 : ℝ) * δ) = δ by ring]
  have hw1 : wind O (zLeft (w, x) ε) = wind O q₁ := by
    let γ : ℝ → ℝ² := fun t => (1 - t) • zLeft (w, x) ε + t • q₁
    have hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := (by fun_prop : Continuous γ).continuousOn
    have hav : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ O, γ t ∉ segment ℝ f.1 f.2 := by
      intro t ht f hf
      have h := h1 t ht f (hO_sub hf)
      dsimp only [γ]; rwa [hL_eq, hq₁_eq]
    simpa [γ] using wind_const_on_path hO hcont hav
  have hw2 : wind O q₁ = wind O q₂ := by
    let γ : ℝ → ℝ² := fun t => x + r • rotCW u₁ (δ + t * (φ - δ))
    have hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
      have hlin : Continuous (fun t : ℝ => δ + t * (φ - δ)) := by fun_prop
      have h1 : Continuous (fun t : ℝ => rotCW u₁ (δ + t * (φ - δ))) :=
        (continuous_rotCW u₁).comp hlin
      exact (continuous_const.add (Continuous.const_smul h1 r)).continuousOn
    have hav : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ O, γ t ∉ segment ℝ f.1 f.2 := by
      intro t ⟨ht0, ht1⟩ f hf
      set θ := δ + t * (φ - δ)
      have hθ_lo : 0 < θ := by dsimp only [θ]; nlinarith
      have hθ_hi : θ ≤ φ := by dsimp only [θ]; nlinarith
      have hsec := G.sector_avoids hr_noninc hu₁_norm hθ_lo (by linarith) hr_pos le_rfl (fun u hu heq => by
        linarith [hgt_φ u hu])
      exact hsec f (hO_sub hf)
    have hres := wind_const_on_path hO hcont hav
    have hγ0 : γ 0 = q₁ := by simp [γ, q₁]
    have hγ1 : γ 1 = q₂ := by dsimp only [γ, q₂]; congr 2; ring
    rwa [hγ0, hγ1] at hres
  rw [hw1, hw2, hpt_eq]

/-- `nextCW x` acts transitively as a single cycle on `G.nbrs x`. -/
private lemma PlaneGraph.nextCW_transitive (G : PlaneGraph) {x : ℝ²} (_hx : x ∈ G.V)
    {y₀ y : ℝ²} (hy₀ : y₀ ∈ G.nbrs x) (hy : y ∈ G.nbrs x) :
    ∃ k : ℕ, (G.nextCW x)^[k] y₀ = y := by
  let S : Finset ℝ² := (G.nbrs x).filter (fun u => ∃ k : ℕ, (G.nextCW x)^[k] y₀ = u)
  suffices hmem : y ∈ S from (Finset.mem_filter.mp hmem).2
  by_contra hnot
  let R : Finset ℝ² := G.nbrs x \ S
  have hR_ne : R.Nonempty := ⟨y, Finset.mem_sdiff.mpr ⟨hy, hnot⟩⟩
  have hy₀_mem : y₀ ∈ S := Finset.mem_filter.mpr ⟨hy₀, 0, rfl⟩
  let θ : ℝ² → ℝ := fun u => if u = y₀ then 0 else cwAngle (y₀ - x) (u - x)
  have hθ_lt : ∀ u ∈ G.nbrs x, u ≠ y₀ → 0 < θ u ∧ θ u < 2 * Real.pi := by
    intro u hu hne
    dsimp only [θ]; rw [if_neg hne]
    refine ⟨(cwAngle_mem_Ioc _ _).1, lt_of_le_of_ne (cwAngle_mem_Ioc _ _).2 fun h2 => ?_⟩
    have hy₀_ne : y₀ - x ≠ 0 := sub_ne_zero.mpr (G.hE_sub (x, y₀) (G.mem_nbrs.mp hy₀)).2.2.symm
    have hu_ne : u - x ≠ 0 := sub_ne_zero.mpr (G.hE_sub (x, u) (G.mem_nbrs.mp hu)).2.2.symm
    rw [← cwAngle_self hy₀_ne] at h2
    obtain ⟨c, hc, hcu⟩ := (cwAngle_eq_iff_pos_smul hy₀_ne hu_ne hy₀_ne).mp h2
    exact hne (G.no_same_ray (G.mem_nbrs.mp hu) (G.mem_nbrs.mp hy₀) hne hc hcu).elim
  have hcw_rel : ∀ u ∈ G.nbrs x, ∀ v ∈ G.nbrs x, u ≠ v →
      (θ u < θ v → cwAngle (u - x) (v - x) = θ v - θ u) ∧
      (θ v < θ u → cwAngle (u - x) (v - x) = 2 * Real.pi - (θ u - θ v)) := by
    intro u hu v hv huv
    have hy₀_ne : y₀ - x ≠ 0 := sub_ne_zero.mpr (G.hE_sub (x, y₀) (G.mem_nbrs.mp hy₀)).2.2.symm
    have hu_ne : u - x ≠ 0 := sub_ne_zero.mpr (G.hE_sub (x, u) (G.mem_nbrs.mp hu)).2.2.symm
    have hv_ne : v - x ≠ 0 := sub_ne_zero.mpr (G.hE_sub (x, v) (G.mem_nbrs.mp hv)).2.2.symm
    by_cases hu0 : u = y₀
    · subst hu0
      have hv0 : v ≠ u := huv.symm
      have hθu : θ u = 0 := by simp [θ]
      have hθv : θ v = cwAngle (u - x) (v - x) := by dsimp only [θ]; rw [if_neg hv0]
      have hpos : 0 < θ v := (hθ_lt v hv hv0).1
      exact ⟨fun _ => by linarith, fun hlt => by linarith⟩
    · by_cases hv0 : v = y₀
      · subst hv0
        have hθv : θ v = 0 := by simp [θ]
        have hθu : θ u = cwAngle (v - x) (u - x) := by dsimp only [θ]; rw [if_neg hu0]
        have hbu := hθ_lt u hu hu0
        have hadd := cwAngle_add hv_ne hu_ne hv_ne
        rw [cwAngle_self hv_ne] at hadd
        have hle2 : cwAngle (v - x) (u - x) + cwAngle (u - x) (v - x) ≤ 2 * Real.pi := by
          by_contra hgt; push Not at hgt
          have heq := hadd.2 hgt
          have h1 := (cwAngle_mem_Ioc (v - x) (u - x)).2
          have h2 := (cwAngle_mem_Ioc (u - x) (v - x)).2
          linarith [hbu.2]
        have heq := hadd.1 hle2
        exact ⟨fun hlt => by linarith [hbu.1], fun _ => by linarith⟩
      · have hθu : θ u = cwAngle (y₀ - x) (u - x) := by dsimp only [θ]; rw [if_neg hu0]
        have hθv : θ v = cwAngle (y₀ - x) (v - x) := by dsimp only [θ]; rw [if_neg hv0]
        have hbu := hθ_lt u hu hu0
        have hbv := hθ_lt v hv hv0
        have hadd := cwAngle_add hy₀_ne hu_ne hv_ne
        constructor
        · intro hlt
          by_cases hsum : cwAngle (y₀ - x) (u - x) + cwAngle (u - x) (v - x) ≤ 2 * Real.pi
          · linarith [hadd.1 hsum]
          · push Not at hsum
            have heq := hadd.2 hsum
            have h2 := (cwAngle_mem_Ioc (u - x) (v - x)).2
            linarith
        · intro hlt
          by_cases hsum : cwAngle (y₀ - x) (u - x) + cwAngle (u - x) (v - x) ≤ 2 * Real.pi
          · have heq := hadd.1 hsum
            have h1 := (cwAngle_mem_Ioc (u - x) (v - x)).1
            linarith
          · push Not at hsum
            linarith [hadd.2 hsum]
  obtain ⟨w₀, hw₀_R, hw₀_min⟩ := Finset.exists_min_image R θ hR_ne
  have hw₀_nbr : w₀ ∈ G.nbrs x := (Finset.mem_sdiff.mp hw₀_R).1
  have hw₀_notS : w₀ ∉ S := (Finset.mem_sdiff.mp hw₀_R).2
  have hw₀_ne : w₀ ≠ y₀ := fun h => hw₀_notS (h ▸ hy₀_mem)
  have hw₀_b := hθ_lt w₀ hw₀_nbr hw₀_ne
  let S' : Finset ℝ² := S.filter (fun u => θ u < θ w₀)
  have hS'_ne : S'.Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨hy₀_mem, by simp [θ, hw₀_b.1]⟩⟩
  obtain ⟨y₁, hy₁_S', hy₁_max⟩ := Finset.exists_max_image S' θ hS'_ne
  have hy₁_S : y₁ ∈ S := (Finset.mem_filter.mp hy₁_S').1
  have hy₁_lt : θ y₁ < θ w₀ := (Finset.mem_filter.mp hy₁_S').2
  have hy₁_nbr : y₁ ∈ G.nbrs x := (Finset.mem_filter.mp hy₁_S).1
  obtain ⟨k₁, hk₁⟩ := (Finset.mem_filter.mp hy₁_S).2
  let z₁ := G.nextCW x y₁
  have hz₁_spec := G.nextCW_spec (G.hE_sym (x, y₁) (G.mem_nbrs.mp hy₁_nbr))
  have hz₁_nbr : z₁ ∈ G.nbrs x := G.mem_nbrs.mpr hz₁_spec.1
  have hz₁_S : z₁ ∈ S := Finset.mem_filter.mpr
    ⟨hz₁_nbr, k₁ + 1, by rw [Function.iterate_succ_apply', hk₁]⟩
  have hy₁_ne_w₀ : y₁ ≠ w₀ := fun h => hw₀_notS (h ▸ hy₁_S)
  have hcw_y₁w₀ : cwAngle (y₁ - x) (w₀ - x) = θ w₀ - θ y₁ :=
    (hcw_rel y₁ hy₁_nbr w₀ hw₀_nbr hy₁_ne_w₀).1 hy₁_lt
  have hcw_le : cwAngle (y₁ - x) (z₁ - x) ≤ θ w₀ - θ y₁ := by
    rw [← hcw_y₁w₀]; exact hz₁_spec.2 w₀ (G.mem_nbrs.mp hw₀_nbr)
  have hz₁_ne_y₁ : z₁ ≠ y₁ := by
    intro heq
    have hy₁_ne : y₁ - x ≠ 0 := sub_ne_zero.mpr (G.hE_sub (x, y₁) (G.mem_nbrs.mp hy₁_nbr)).2.2.symm
    rw [heq, cwAngle_self hy₁_ne] at hcw_le
    have hθy₁_nn : 0 ≤ θ y₁ := by
      by_cases h0 : y₁ = y₀
      · subst h0; simp [θ]
      · exact (hθ_lt y₁ hy₁_nbr h0).1.le
    linarith [hw₀_b.2]
  have hθz₁_gt : θ y₁ < θ z₁ := by
    by_contra hle; push Not at hle
    have hneq_θ : θ z₁ ≠ θ y₁ := by
      intro heq
      by_cases hz0 : z₁ = y₀
      · subst hz0; simp only [θ, if_pos rfl] at heq
        by_cases hy0 : y₁ = z₁
        · exact hz₁_ne_y₁ hy0.symm
        · linarith [(hθ_lt y₁ hy₁_nbr hy0).1]
      · by_cases hy0 : y₁ = y₀
        · subst hy0; simp only [θ, if_pos rfl] at heq
          linarith [(hθ_lt z₁ hz₁_nbr hz0).1]
        · dsimp only [θ] at heq; rw [if_neg hz0, if_neg hy0] at heq
          have hy₀_ne : y₀ - x ≠ 0 := sub_ne_zero.mpr (G.hE_sub (x, y₀) (G.mem_nbrs.mp hy₀)).2.2.symm
          have hz_ne : z₁ - x ≠ 0 := sub_ne_zero.mpr (G.hE_sub (x, z₁) (G.mem_nbrs.mp hz₁_nbr)).2.2.symm
          have hy_ne : y₁ - x ≠ 0 := sub_ne_zero.mpr (G.hE_sub (x, y₁) (G.mem_nbrs.mp hy₁_nbr)).2.2.symm
          obtain ⟨c, hc, hce⟩ := (cwAngle_eq_iff_pos_smul hy₀_ne hz_ne hy_ne).mp heq
          exact G.no_same_ray (G.mem_nbrs.mp hz₁_nbr) (G.mem_nbrs.mp hy₁_nbr) hz₁_ne_y₁ hc hce
    have hlt' : θ z₁ < θ y₁ := lt_of_le_of_ne hle hneq_θ
    have heq := (hcw_rel y₁ hy₁_nbr z₁ hz₁_nbr hz₁_ne_y₁.symm).2 hlt'
    have hθz₁_nn : 0 ≤ θ z₁ := by
      by_cases h0 : z₁ = y₀
      · subst h0; simp [θ]
      · exact (hθ_lt z₁ hz₁_nbr h0).1.le
    linarith [hw₀_b.2]
  have hcw_y₁z₁ : cwAngle (y₁ - x) (z₁ - x) = θ z₁ - θ y₁ :=
    (hcw_rel y₁ hy₁_nbr z₁ hz₁_nbr hz₁_ne_y₁.symm).1 hθz₁_gt
  have hθz₁_le : θ z₁ ≤ θ w₀ := by linarith
  have hθz₁_lt : θ z₁ < θ w₀ := by
    refine lt_of_le_of_ne hθz₁_le fun heq => ?_
    have hz₁_ne_w₀ : z₁ ≠ w₀ := fun h => hw₀_notS (h ▸ hz₁_S)
    have hz0 : z₁ ≠ y₀ := by
      intro h0; subst h0; simp only [θ, if_pos rfl] at heq; linarith [hw₀_b.1]
    dsimp only [θ] at heq; rw [if_neg hz0, if_neg hw₀_ne] at heq
    have hy₀_ne : y₀ - x ≠ 0 := sub_ne_zero.mpr (G.hE_sub (x, y₀) (G.mem_nbrs.mp hy₀)).2.2.symm
    have hz_ne : z₁ - x ≠ 0 := sub_ne_zero.mpr (G.hE_sub (x, z₁) (G.mem_nbrs.mp hz₁_nbr)).2.2.symm
    have hw_ne : w₀ - x ≠ 0 := sub_ne_zero.mpr (G.hE_sub (x, w₀) (G.mem_nbrs.mp hw₀_nbr)).2.2.symm
    obtain ⟨c, hc, hce⟩ := (cwAngle_eq_iff_pos_smul hy₀_ne hz_ne hw_ne).mp heq
    exact G.no_same_ray (G.mem_nbrs.mp hz₁_nbr) (G.mem_nbrs.mp hw₀_nbr) hz₁_ne_w₀ hc hce
  have hz₁_S' : z₁ ∈ S' := Finset.mem_filter.mpr ⟨hz₁_S, hθz₁_lt⟩
  linarith [hy₁_max z₁ hz₁_S']

/-- Dual graph connectedness: any integer function on `G.faces` that is invariant across every
shared edge (`val (G.orbit e) = val (G.orbit e.swap)`) is constant when `G.graph` is connected. -/
private lemma PlaneGraph.dual_const (G : PlaneGraph) (hconn : G.graph.Connected)
    (val : Finset (ℝ² × ℝ²) → ℤ)
    (hinv : ∀ e ∈ G.E, val (G.orbit e) = val (G.orbit e.swap)) :
    ∀ O₁ ∈ G.faces, ∀ O₂ ∈ G.faces, val O₁ = val O₂ := by
  have horb_rho : ∀ e ∈ G.E, G.orbit (G.rho e) = G.orbit e := by
    intro e he
    have hmem : G.rho e ∈ G.orbit e :=
      Finset.mem_filter.mpr ⟨G.rho_mem he, 1, by simp⟩
    exact (G.orbit_basic).2.1 e he (G.rho e) hmem
  have hsame_vtx : ∀ x ∈ G.V, ∀ y₁ ∈ G.nbrs x, ∀ y₂ ∈ G.nbrs x,
      val (G.orbit (x, y₁)) = val (G.orbit (x, y₂)) := by
    intro x hx y₁ hy₁ y₂ hy₂
    obtain ⟨k, hk⟩ := G.nextCW_transitive hx hy₁ hy₂
    have hstep : ∀ y ∈ G.nbrs x, val (G.orbit (x, y)) = val (G.orbit (x, G.nextCW x y)) := by
      intro y hy
      have hxy : (x, y) ∈ G.E := G.mem_nbrs.mp hy
      have hyx : (y, x) ∈ G.E := G.hE_sym (x, y) hxy
      have hrho : G.rho (y, x) = (x, G.nextCW x y) := by dsimp only [PlaneGraph.rho]; rw [if_pos hyx]
      rw [hinv (x, y) hxy]
      change val (G.orbit (y, x)) = _
      rw [← horb_rho (y, x) hyx, hrho]
    have hiter : ∀ n : ℕ, (G.nextCW x)^[n] y₁ ∈ G.nbrs x ∧
        val (G.orbit (x, y₁)) = val (G.orbit (x, (G.nextCW x)^[n] y₁)) := by
      intro n
      induction n with
      | zero => exact ⟨hy₁, rfl⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨G.mem_nbrs.mpr (G.nextCW_spec (G.hE_sym (x, _) (G.mem_nbrs.mp ih.1))).1,
          ih.2.trans (hstep _ ih.1)⟩
    rw [← hk]; exact (hiter k).2
  have hwalk : ∀ (u v : ↥G.V) (p : G.graph.Walk u v),
      ∀ y₁ ∈ G.nbrs u.1, ∀ y₂ ∈ G.nbrs v.1,
        val (G.orbit (u.1, y₁)) = val (G.orbit (v.1, y₂)) := by
    intro u v p
    induction p with
    | @nil a => exact fun y₁ hy₁ y₂ hy₂ => hsame_vtx a.1 a.2 y₁ hy₁ y₂ hy₂
    | @cons a b c hab p' ih =>
      intro y₁ hy₁ y₂ hy₂
      have habE : (a.1, b.1) ∈ G.E := by
        dsimp only [PlaneGraph.graph, SimpleGraph.fromRel] at hab
        rcases hab.2 with h | h
        · exact h
        · exact G.hE_sym (b.1, a.1) h
      have hbaE : (b.1, a.1) ∈ G.E := G.hE_sym (a.1, b.1) habE
      calc val (G.orbit (a.1, y₁))
          = val (G.orbit (a.1, b.1)) := hsame_vtx a.1 a.2 y₁ hy₁ b.1 (G.mem_nbrs.mpr habE)
        _ = val (G.orbit (b.1, a.1)) := hinv (a.1, b.1) habE
        _ = val (G.orbit (c.1, y₂)) := ih a.1 (G.mem_nbrs.mpr hbaE) y₂ hy₂
  intro O₁ hO₁ O₂ hO₂
  obtain ⟨e₁, he₁E, rfl⟩ := Finset.mem_image.mp hO₁
  obtain ⟨e₂, he₂E, rfl⟩ := Finset.mem_image.mp hO₂
  let u₁ : ↥G.V := ⟨e₁.1, (G.hE_sub e₁ he₁E).1⟩
  let u₂ : ↥G.V := ⟨e₂.1, (G.hE_sub e₂ he₂E).1⟩
  obtain ⟨p⟩ := hconn u₁ u₂
  exact hwalk u₁ u₂ p e₁.2 (G.mem_nbrs.mpr he₁E) e₂.2 (G.mem_nbrs.mpr he₂E)

/-- The exact 5-step Winding Matrix Theorem for any connected straight-line planar graph with
`2 ≤ G.V.card`: there is a unique outer face `O_out ∈ G.faces` such that for every `O', O ∈ G.faces`
and every `e ∈ O`, for all sufficiently small `ε > 0`,
`wind O' (zLeft e ε) = (if O' = O then 1 else 0) - (if O' = O_out then 1 else 0)`. -/
private lemma PlaneGraph.winding_matrix_eq (G : PlaneGraph)
    (hconn : G.graph.Connected) (hV2 : 2 ≤ G.V.card) :
    ∃ O_out ∈ G.faces,
      ∀ O' ∈ G.faces, ∀ O ∈ G.faces, ∀ e ∈ O,
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), G.avoids (zLeft e ε) ∧
          wind O' (zLeft e ε) =
            (if O' = O then (1 : ℤ) else 0) - (if O' = O_out then 1 else 0) := by
  have hV_ne : G.V.Nonempty := Finset.card_pos.mp (by omega)
  have hnbr_ne : ∀ x ∈ G.V, (G.nbrs x).Nonempty := by
    intro x hx
    have hother : ∃ y ∈ G.V, y ≠ x := by
      have : (G.V.erase x).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hx]; omega
      obtain ⟨y, hy⟩ := this
      exact ⟨y, Finset.mem_of_mem_erase hy, Finset.ne_of_mem_erase hy⟩
    obtain ⟨y, hyV, hyx⟩ := hother
    obtain ⟨p⟩ := hconn ⟨x, hx⟩ ⟨y, hyV⟩
    cases p with
    | nil => exact (hyx rfl).elim
    | @cons _ b _ hxb _ =>
      have hxbE : (x, b.1) ∈ G.E := by
        dsimp only [PlaneGraph.graph, SimpleGraph.fromRel] at hxb
        rcases hxb.2 with h | h
        · exact h
        · exact G.hE_sym (b.1, x) h
      exact ⟨b.1, G.mem_nbrs.mpr hxbE⟩
  -- Left-collar invariance across an entire orbit O
  have horb_inv : ∀ O' ∈ G.faces, ∀ O ∈ G.faces, ∀ e₁ ∈ O, ∀ e₂ ∈ O,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), wind O' (zLeft e₁ ε) = wind O' (zLeft e₂ ε) := by
    intro O' hO' O hO e₁ he₁ e₂ he₂
    have hO_b := (G.orbit_basic).2.2.1 O hO
    have he₁E : e₁ ∈ G.E := hO_b.1 he₁
    have heq₁ : G.orbit e₁ = O := (hO_b.2.2 e₁ he₁).1
    rw [← heq₁] at he₂
    obtain ⟨_, k, rfl⟩ := Finset.mem_filter.mp he₂
    have hiter_E : ∀ n : ℕ, G.rho^[n] e₁ ∈ G.E := by
      intro n; induction n with
      | zero => exact he₁E
      | succ n ihn => rw [Function.iterate_succ_apply']; exact G.rho_mem ihn
    suffices hstep_all : ∀ n : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        wind O' (zLeft e₁ ε) = wind O' (zLeft (G.rho^[n] e₁) ε) from hstep_all k
    intro n
    induction n with
    | zero => filter_upwards with ε; rfl
    | succ n ih =>
      have hstep := G.collar_step (hiter_E n) hO'
      rw [Function.iterate_succ_apply']
      filter_upwards [ih, hstep] with ε h1 h2 using h1.trans h2
  -- Extract the canonical matrix entry W O' O from a fixed representative edge of O
  let rep : Finset (ℝ² × ℝ²) → ℝ² × ℝ² := fun O =>
    if h : O.Nonempty then h.choose else (0, 0)
  have hrep_mem : ∀ O ∈ G.faces, rep O ∈ O := by
    intro O hO
    have hne : O.Nonempty := ((G.orbit_basic).2.2.1 O hO).2.1
    dsimp only [rep]; rw [dif_pos hne]; exact hne.choose_spec
  -- Show wind O' (zLeft e ε) is eventually constant as ε → 0+!
  have hev_const : ∀ O' ∈ G.faces, ∀ e ∈ G.E,
      ∃ c : ℤ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), G.avoids (zLeft e ε) ∧ wind O' (zLeft e ε) = c := by
    intro O' hO' e he
    have hO'_sub : O' ⊆ G.E := ((G.orbit_basic).2.2.1 O' hO').1
    have hav := G.crossing_jump hO' he
    obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.mem_nhdsWithin_iff.mp hav
    refine ⟨wind O' (zLeft e (δ / 2)), ?_⟩
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hδ_pos] with ε hε hε_lt
    have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
    have hε_av : G.avoids (zLeft e ε) := (hδ_spec ⟨Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt.2), hε_pos⟩).1
    refine ⟨hε_av, ?_⟩
    let γ : ℝ → ℝ² := fun t => zLeft e ((1 - t) * ε + t * (δ / 2))
    have hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
      have hz : Continuous (fun s : ℝ => zLeft e s) := by dsimp only [zLeft]; fun_prop
      exact (hz.comp (by fun_prop)).continuousOn
    have hav_γ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ O', γ t ∉ segment ℝ f.1 f.2 := by
      intro t ⟨ht0, ht1⟩ f hf
      set s := (1 - t) * ε + t * (δ / 2)
      have hs_pos : 0 < s := by
        have hmin : min ε (δ / 2) ≤ s := by
          dsimp only [s]; nlinarith [min_le_left ε (δ / 2), min_le_right ε (δ / 2)]
        exact lt_of_lt_of_le (lt_min hε_pos (by linarith)) hmin
      have hs_lt : s < δ := by
        have hmax : s ≤ max ε (δ / 2) := by
          dsimp only [s]; nlinarith [le_max_left ε (δ / 2), le_max_right ε (δ / 2)]
        exact lt_of_le_of_lt hmax (max_lt hε_lt.2 (by linarith))
      have hs_av : G.avoids (zLeft e s) := (hδ_spec ⟨Metric.mem_ball.mpr (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact hs_lt), hs_pos⟩).1
      exact hs_av f (hO'_sub hf)
    have hres := wind_const_on_path hO' hcont hav_γ
    simpa [γ] using hres
  let W : Finset (ℝ² × ℝ²) → Finset (ℝ² × ℝ²) → ℤ := fun O' O =>
    if h : O' ∈ G.faces ∧ O ∈ G.faces then
      (hev_const O' h.1 (rep O) (((G.orbit_basic).2.2.1 O h.2).1 (hrep_mem O h.2))).choose
    else 0
  have hW_spec : ∀ O' ∈ G.faces, ∀ O ∈ G.faces, ∀ e ∈ O,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), G.avoids (zLeft e ε) ∧ wind O' (zLeft e ε) = W O' O := by
    intro O' hO' O hO e he
    have hW_rep : ∀ᶠ ε in 𝓝[>] (0 : ℝ), G.avoids (zLeft (rep O) ε) ∧ wind O' (zLeft (rep O) ε) = W O' O := by
      dsimp only [W]; rw [dif_pos ⟨hO', hO⟩]
      exact (hev_const O' hO' (rep O) (((G.orbit_basic).2.2.1 O hO).1 (hrep_mem O hO))).choose_spec
    have hO_sub : O ⊆ G.E := ((G.orbit_basic).2.2.1 O hO).1
    have hav_e := G.crossing_jump hO' (hO_sub he)
    have hinv := horb_inv O' hO' O hO e he (rep O) (hrep_mem O hO)
    filter_upwards [hW_rep, hav_e, hinv] with ε ⟨_, hrepW⟩ ⟨hav1, _, _⟩ heq
    exact ⟨hav1, heq.trans hrepW⟩
  -- Step 4: W O' O - (if O' = O then 1 else 0) is invariant across every edge, hence constant in O!
  have hconst : ∀ O' ∈ G.faces, ∀ O₁ ∈ G.faces, ∀ O₂ ∈ G.faces,
      W O' O₁ - (if O' = O₁ then (1 : ℤ) else 0) = W O' O₂ - (if O' = O₂ then 1 else 0) := by
    intro O' hO'
    refine G.dual_const hconn (fun O => W O' O - (if O' = O then 1 else 0)) (fun e he => ?_)
    have hO1 : G.orbit e ∈ G.faces := Finset.mem_image_of_mem _ he
    have hO2 : G.orbit e.swap ∈ G.faces := Finset.mem_image_of_mem _ (G.hE_sym e he)
    have he1 : e ∈ G.orbit e := Finset.mem_filter.mpr ⟨he, 0, rfl⟩
    have he2 : e.swap ∈ G.orbit e.swap := Finset.mem_filter.mpr ⟨G.hE_sym e he, 0, rfl⟩
    have h1 := hW_spec O' hO' (G.orbit e) hO1 e he1
    have h2 := hW_spec O' hO' (G.orbit e.swap) hO2 e.swap he2
    have hjump := G.crossing_jump hO' he
    obtain ⟨ε, ⟨_, hw1⟩, ⟨_, hw2⟩, ⟨_, _, hj⟩⟩ := (h1.and (h2.and hjump)).exists
    have hiff1 : (e ∈ O') ↔ (O' = G.orbit e) := by
      constructor
      · intro hm; exact ((G.orbit_basic).2.2.1 O' hO').2.2 e hm |>.1.symm
      · rintro rfl; exact he1
    have hiff2 : (e.swap ∈ O') ↔ (O' = G.orbit e.swap) := by
      constructor
      · intro hm; exact ((G.orbit_basic).2.2.1 O' hO').2.2 e.swap hm |>.1.symm
      · rintro rfl; exact he2
    simp only [hiff1, hiff2] at hj
    omega
  -- Step 5: Rightmost vertex ray pins down O_out with W O' O_out = 0 for every O' ∈ G.faces!
  obtain ⟨x_star, hx_star_V, hx_star_max⟩ := Finset.exists_max_image G.V (fun p : ℝ² => p 0) hV_ne
  let e1 : ℝ² := WithLp.toLp 2 ![(1 : ℝ), 0]
  have he1_ne : e1 ≠ 0 := by
    intro h0; have := congrArg (fun p : ℝ² => p 0) h0; norm_num [e1] at this
  have hray_av : ∀ s : ℝ, 0 < s → G.avoids (x_star + s • e1) := by
    intro s hs f hf ⟨α, β, hα, hβ, hαβ, heq⟩
    have h0 := congrArg (fun p : ℝ² => p 0) heq
    simp only [e1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
    have hf1 : f.1 0 ≤ x_star 0 := hx_star_max f.1 (G.hE_sub f hf).1
    have hf2 : f.2 0 ≤ x_star 0 := hx_star_max f.2 (G.hE_sub f hf).2.1
    have h1 : α * f.1 0 ≤ α * x_star 0 := mul_le_mul_of_nonneg_left hf1 hα
    have h2 : β * f.2 0 ≤ β * x_star 0 := mul_le_mul_of_nonneg_left hf2 hβ
    have h3 : α * x_star 0 + β * x_star 0 = x_star 0 := by linear_combination x_star 0 * hαβ
    linarith
  obtain ⟨w_out, hw_out_nbr, _, r_out, hr_out_pos, _, hray_conn⟩ :=
    G.ray_collar hx_star_V (hnbr_ne x_star hx_star_V) he1_ne zero_lt_one (fun s hs => hray_av s hs.1)
  have he_out_E : (w_out, x_star) ∈ G.E := G.hE_sym (x_star, w_out) (G.mem_nbrs.mp hw_out_nbr)
  let O_out := G.orbit (w_out, x_star)
  have hO_out : O_out ∈ G.faces := Finset.mem_image_of_mem _ he_out_E
  have he_out_mem : (w_out, x_star) ∈ O_out := Finset.mem_filter.mpr ⟨he_out_E, 0, rfl⟩
  have hW_out_zero : ∀ O' ∈ G.faces, W O' O_out = 0 := by
    intro O' hO'
    have hO'_sub : O' ⊆ G.E := ((G.orbit_basic).2.2.1 O' hO').1
    obtain ⟨T, hT_ge, _, hT_zero⟩ :=
      ((Filter.eventually_ge_atTop (r_out / ‖e1‖)).and (wind_eq_zero_eventually_ray hO' x_star e1 he1_ne)).exists
    have hpath : wind O' (x_star + (r_out / ‖e1‖) • e1) = wind O' (x_star + T • e1) := by
      let γ : ℝ → ℝ² := fun t => x_star + ((1 - t) * (r_out / ‖e1‖) + t * T) • e1
      have hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := (by fun_prop : Continuous γ).continuousOn
      have hpos_r : 0 < r_out / ‖e1‖ := div_pos hr_out_pos (norm_pos_iff.mpr he1_ne)
      have hav_γ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ O', γ t ∉ segment ℝ f.1 f.2 := by
        intro t ⟨ht0, ht1⟩ f hf
        exact hray_av ((1 - t) * (r_out / ‖e1‖) + t * T) (by nlinarith) f (hO'_sub hf)
      have hres := wind_const_on_path hO' hcont hav_γ
      simpa [γ] using hres
    have h1 := hW_spec O' hO' O_out hO_out (w_out, x_star) he_out_mem
    have h2 := hray_conn O' hO'
    obtain ⟨ε, ⟨_, hWε⟩, hconnε⟩ := (h1.and h2).exists
    omega
  refine ⟨O_out, hO_out, fun O' hO' O hO e he => ?_⟩
  have hW_val : W O' O = (if O' = O then (1 : ℤ) else 0) - (if O' = O_out then 1 else 0) := by
    have hc := hconst O' hO' O hO O_out hO_out
    have hz := hW_out_zero O' hO'
    omega
  filter_upwards [hW_spec O' hO' O hO e he] with ε ⟨hav, hw⟩
  exact ⟨hav, hw.trans hW_val⟩

/-- Any vertex `x ∈ G.V` from which an open ray `{x + s • ν | s > 0}` avoids `G` must be the
head of some directed edge of the unique outer face `O_out`. -/
private lemma PlaneGraph.orbit_eq_out_of_ray (G : PlaneGraph)
    (hconn : G.graph.Connected) (hV2 : 2 ≤ G.V.card)
    {O_out : Finset (ℝ² × ℝ²)} (_hO_out : O_out ∈ G.faces)
    (hW : ∀ O' ∈ G.faces, ∀ O ∈ G.faces, ∀ e ∈ O,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), G.avoids (zLeft e ε) ∧
        wind O' (zLeft e ε) = (if O' = O then (1 : ℤ) else 0) - (if O' = O_out then 1 else 0))
    {x ν : ℝ²} (hx : x ∈ G.V) (hν : ν ≠ 0)
    (hray : ∀ s : ℝ, 0 < s → G.avoids (x + s • ν)) :
    ∃ w ∈ G.nbrs x, (w, x) ∈ O_out := by
  have hnbr_ne : (G.nbrs x).Nonempty := by
    have hother : ∃ y ∈ G.V, y ≠ x := by
      have : (G.V.erase x).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hx]; omega
      obtain ⟨y, hy⟩ := this
      exact ⟨y, Finset.mem_of_mem_erase hy, Finset.ne_of_mem_erase hy⟩
    obtain ⟨y, hyV, hyx⟩ := hother
    obtain ⟨p⟩ := hconn ⟨x, hx⟩ ⟨y, hyV⟩
    cases p with
    | nil => exact (hyx rfl).elim
    | @cons _ b _ hxb _ =>
      have hxbE : (x, b.1) ∈ G.E := by
        dsimp only [PlaneGraph.graph, SimpleGraph.fromRel] at hxb
        rcases hxb.2 with h | h
        · exact h
        · exact G.hE_sym (b.1, x) h
      exact ⟨b.1, G.mem_nbrs.mpr hxbE⟩
  obtain ⟨w, hw_nbr, _, r, hr_pos, _, hray_conn⟩ :=
    G.ray_collar hx hnbr_ne hν zero_lt_one (fun s hs => hray s hs.1)
  have hwxE : (w, x) ∈ G.E := G.hE_sym (x, w) (G.mem_nbrs.mp hw_nbr)
  let O := G.orbit (w, x)
  have hO : O ∈ G.faces := Finset.mem_image_of_mem _ hwxE
  have hwxO : (w, x) ∈ O := Finset.mem_filter.mpr ⟨hwxE, 0, rfl⟩
  have hO_eq : O = O_out := by
    by_contra hne
    have hO_sub : O ⊆ G.E := ((G.orbit_basic).2.2.1 O hO).1
    obtain ⟨T, hT_ge, _, hT_zero⟩ :=
      ((Filter.eventually_ge_atTop (r / ‖ν‖)).and (wind_eq_zero_eventually_ray hO x ν hν)).exists
    have hpath : wind O (x + (r / ‖ν‖) • ν) = wind O (x + T • ν) := by
      let γ : ℝ → ℝ² := fun t => x + ((1 - t) * (r / ‖ν‖) + t * T) • ν
      have hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := (by fun_prop : Continuous γ).continuousOn
      have hpos_r : 0 < r / ‖ν‖ := div_pos hr_pos (norm_pos_iff.mpr hν)
      have hav_γ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ O, γ t ∉ segment ℝ f.1 f.2 := by
        intro t ⟨ht0, ht1⟩ f hf
        exact hray ((1 - t) * (r / ‖ν‖) + t * T) (by nlinarith) f (hO_sub hf)
      have hres := wind_const_on_path hO hcont hav_γ
      simpa [γ] using hres
    obtain ⟨ε, ⟨_, hWε⟩, hconnε⟩ := ((hW O hO O hO (w, x) hwxO).and (hray_conn O hO)).exists
    rw [if_pos rfl, if_neg hne] at hWε
    omega
  exact ⟨w, hw_nbr, hO_eq ▸ hwxO⟩

/- Section 3: Euler's formula `(G.faces).card + G.V.card = m + 2` for connected `PlaneGraph`. -/

/-- Local update of `nextCW` at vertex `u` when inserting a single new incident ray `(u, v)`. -/
private lemma PlaneGraph.nextCW_insert_ray {G G' : PlaneGraph} {u v w₁ : ℝ²}
    (huv : (u, v) ∈ G.E) (huv' : (u, v) ∉ G'.E) (hG'_sub : G'.E ⊆ G.E)
    (hnbr_eq : G.nbrs u = insert v (G'.nbrs u))
    (hw₁ : w₁ ∈ G'.nbrs u)
    (hw₁_min : ∀ w ∈ G'.nbrs u, cwAngle (w₁ - u) (v - u) ≤ cwAngle (w - u) (v - u)) :
    G.nextCW u w₁ = v ∧
    G.nextCW u v = G'.nextCW u w₁ ∧
    ∀ w ∈ G'.nbrs u, w ≠ w₁ → G.nextCW u w = G'.nextCW u w := by
  have huv_ne : u ≠ v := (G.hE_sub (u, v) huv).2.2
  have hv_ne : v - u ≠ 0 := sub_ne_zero.mpr huv_ne.symm
  have hw₁_E' : (u, w₁) ∈ G'.E := G'.mem_nbrs.mp hw₁
  have hw₁_E : (u, w₁) ∈ G.E := hG'_sub hw₁_E'
  have hw₁_ne : w₁ - u ≠ 0 := sub_ne_zero.mpr (G.hE_sub (u, w₁) hw₁_E).2.2.symm
  let φ := cwAngle (w₁ - u) (v - u)
  have hφ_pos : 0 < φ := (cwAngle_mem_Ioc _ _).1
  have hφ_lt : ∀ w ∈ G'.nbrs u, φ < cwAngle (w₁ - u) (w - u) := by
    intro w hw
    have hw_E' : (u, w) ∈ G'.E := G'.mem_nbrs.mp hw
    have hw_E : (u, w) ∈ G.E := hG'_sub hw_E'
    have hvw : v ≠ w := fun h => huv' (h ▸ hw_E')
    have hw_ne : w - u ≠ 0 := sub_ne_zero.mpr (G.hE_sub (u, w) hw_E).2.2.symm
    have hne_φ : cwAngle (w₁ - u) (w - u) ≠ φ := by
      intro heq
      obtain ⟨c, hc, hce⟩ := (cwAngle_eq_iff_pos_smul hw₁_ne hw_ne hv_ne).mp heq
      exact G.no_same_ray hw_E huv hvw.symm hc hce
    by_contra hle; push Not at hle
    have hlt : cwAngle (w₁ - u) (w - u) < φ := lt_of_le_of_ne hle hne_φ
    have hadd := cwAngle_add hw₁_ne hw_ne hv_ne
    have hmin_w : φ ≤ cwAngle (w - u) (v - u) := hw₁_min w hw
    by_cases hsum : cwAngle (w₁ - u) (w - u) + cwAngle (w - u) (v - u) ≤ 2 * Real.pi
    · have heq := hadd.1 hsum
      have hpos := (cwAngle_mem_Ioc (w₁ - u) (w - u)).1
      linarith
    · push Not at hsum
      have heq := hadd.2 hsum
      have hle2 := (cwAngle_mem_Ioc (w - u) (v - u)).2
      linarith
  have h1 : G.nextCW u w₁ = v := by
    refine G.nextCW_unique (G.hE_sym (u, w₁) hw₁_E) huv fun z hz => ?_
    have hz_mem : z ∈ insert v (G'.nbrs u) := hnbr_eq ▸ G.mem_nbrs.mpr hz
    rcases Finset.mem_insert.mp hz_mem with rfl | hz'
    · exact le_rfl
    · exact (hφ_lt z hz').le
  have h2 : G.nextCW u v = G'.nextCW u w₁ := by
    have hspec' := G'.nextCW_spec (G'.hE_sym (u, w₁) hw₁_E')
    set z₁ := G'.nextCW u w₁
    have hz₁_E : (u, z₁) ∈ G.E := hG'_sub hspec'.1
    have hsub_φ : ∀ w ∈ G'.nbrs u, cwAngle (v - u) (w - u) = cwAngle (w₁ - u) (w - u) - φ := by
      intro w hw
      have hw_ne : w - u ≠ 0 := sub_ne_zero.mpr (G'.hE_sub (u, w) (G'.mem_nbrs.mp hw)).2.2.symm
      have hadd := cwAngle_add hw₁_ne hv_ne hw_ne
      by_cases hsum : φ + cwAngle (v - u) (w - u) ≤ 2 * Real.pi
      · linarith [hadd.1 hsum]
      · push Not at hsum
        have heq := hadd.2 hsum
        have hle2 := (cwAngle_mem_Ioc (v - u) (w - u)).2
        linarith [hφ_lt w hw]
    refine G.nextCW_unique (G.hE_sym (u, v) huv) hz₁_E fun z hz => ?_
    have hz_mem : z ∈ insert v (G'.nbrs u) := hnbr_eq ▸ G.mem_nbrs.mpr hz
    rcases Finset.mem_insert.mp hz_mem with rfl | hz'
    · rw [cwAngle_self hv_ne]; exact (cwAngle_mem_Ioc _ _).2
    · rw [hsub_φ z₁ (G'.mem_nbrs.mpr hspec'.1), hsub_φ z hz']
      linarith [hspec'.2 z (G'.mem_nbrs.mp hz')]
  refine ⟨h1, h2, fun w hw hne => ?_⟩
  have hw_E' : (u, w) ∈ G'.E := G'.mem_nbrs.mp hw
  have hw_E : (u, w) ∈ G.E := hG'_sub hw_E'
  have hw_ne : w - u ≠ 0 := sub_ne_zero.mpr (G.hE_sub (u, w) hw_E).2.2.symm
  have hspec' := G'.nextCW_spec (G'.hE_sym (u, w) hw_E')
  refine G.nextCW_unique (G.hE_sym (u, w) hw_E) (hG'_sub hspec'.1) fun z hz => ?_
  have hz_mem : z ∈ insert v (G'.nbrs u) := hnbr_eq ▸ G.mem_nbrs.mpr hz
  rcases Finset.mem_insert.mp hz_mem with hzv | hz'
  · rw [hzv]
    have hlt_2pi : cwAngle (w - u) (w₁ - u) < 2 * Real.pi := by
      refine lt_of_le_of_ne (cwAngle_mem_Ioc _ _).2 fun h2pi => ?_
      rw [← cwAngle_self hw_ne] at h2pi
      obtain ⟨c, hc, hce⟩ := (cwAngle_eq_iff_pos_smul hw_ne hw₁_ne hw_ne).mp h2pi
      exact G.no_same_ray hw₁_E hw_E hne.symm hc hce
    have hadd := cwAngle_add hw_ne hw₁_ne hv_ne
    have hsum_le : cwAngle (w - u) (w₁ - u) + φ ≤ 2 * Real.pi := by
      by_contra hgt; push Not at hgt
      have heq := hadd.2 hgt
      have hmin_w : φ ≤ cwAngle (w - u) (v - u) := hw₁_min w hw
      linarith
    have heq := hadd.1 hsum_le
    have hle_w₁ : cwAngle (w - u) (G'.nextCW u w - u) ≤ cwAngle (w - u) (w₁ - u) :=
      hspec'.2 w₁ hw₁_E'
    linarith
  · exact hspec'.2 z (G'.mem_nbrs.mp hz')

/-- Number of undirected edges is half the number of directed edges. -/
private lemma PlaneGraph.two_mul_undir_card (G : PlaneGraph) :
    2 * (G.E.image fun e => s(e.1, e.2)).card = G.E.card := by
  let f : ℝ² × ℝ² → Sym2 ℝ² := fun e => s(e.1, e.2)
  have hfib : ∀ z ∈ G.E.image f, (G.E.filter fun e => f e = z).card = 2 := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
    have hsw : e.swap ∈ G.E := G.hE_sym e he
    have hne : e ≠ e.swap := fun h => (G.hE_sub e he).2.2 (congrArg Prod.fst h)
    have hset : G.E.filter (fun p => f p = f e) = {e, e.swap} := by
      ext p
      have hor : f p = f e ↔ p = e ∨ p = e.swap := by
        rcases p with ⟨a, b⟩; rcases e with ⟨c, d⟩
        simp only [f, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap]
      simp only [Finset.mem_filter, hor, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => h.elim (fun r => ⟨r ▸ he, Or.inl r⟩) (fun r => ⟨r ▸ hsw, Or.inr r⟩)⟩
    rw [hset, Finset.card_pair hne]
  have hsum := Finset.card_eq_sum_card_image f G.E
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  exact hsum.symm

/-- Non-bridge edge insertion splits a single face of `G'` into two faces of `G`,
increasing `(G.faces).card` by `1`. -/
private lemma PlaneGraph.faces_card_insert_nonbridge {G G' : PlaneGraph} {u v : ℝ²}
    (hV_eq : G'.V = G.V) (hE_eq : G'.E = (G.E.erase (u, v)).erase (v, u))
    (huv : (u, v) ∈ G.E) (hconn' : G'.graph.Connected) (hV2 : 2 ≤ G.V.card) :
    (G.faces).card = (G'.faces).card + 1 := by
  have hvu : (v, u) ∈ G.E := G.hE_sym (u, v) huv
  have huv_ne : u ≠ v := (G.hE_sub (u, v) huv).2.2
  have huV : u ∈ G'.V := hV_eq ▸ (G.hE_sub (u, v) huv).1
  have hvV : v ∈ G'.V := hV_eq ▸ (G.hE_sub (u, v) huv).2.1
  have hG'_sub : G'.E ⊆ G.E := by
    intro e he; rw [hE_eq] at he
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)
  have huv_not' : (u, v) ∉ G'.E := by
    intro h; rw [hE_eq] at h
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hvu_not' : (v, u) ∉ G'.E := by
    intro h; rw [hE_eq] at h
    exact (Finset.mem_erase.mp h).1 rfl
  have hE_union : G.E = insert (u, v) (insert (v, u) G'.E) := by
    ext e; simp only [hE_eq, Finset.mem_insert, Finset.mem_erase]
    by_cases h1 : e = (u, v)
    · subst h1; simp [huv]
    · by_cases h2 : e = (v, u)
      · subst h2; simp [hvu]
      · simp [h1, h2]
  have hnbr_u : G.nbrs u = insert v (G'.nbrs u) := by
    ext w; simp only [G.mem_nbrs, G'.mem_nbrs, Finset.mem_insert, hE_union, Prod.mk.injEq]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨huv', _⟩ | hw)
      · exact Or.inl rfl
      · exact (huv_ne huv').elim
      · exact Or.inr hw
    · rintro (rfl | hw)
      · exact Or.inl ⟨trivial, rfl⟩
      · exact Or.inr (Or.inr hw)
  have hnbr_v : G.nbrs v = insert u (G'.nbrs v) := by
    ext w; simp only [G.mem_nbrs, G'.mem_nbrs, Finset.mem_insert, hE_union, Prod.mk.injEq]
    constructor
    · rintro (⟨hvu', _⟩ | ⟨_, rfl⟩ | hw)
      · exact (huv_ne hvu'.symm).elim
      · exact Or.inl rfl
      · exact Or.inr hw
    · rintro (rfl | hw)
      · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
      · exact Or.inr (Or.inr hw)
  have hnbr'_ne : ∀ x ∈ G'.V, (G'.nbrs x).Nonempty := by
    intro x hx
    have hV2' : 2 ≤ G'.V.card := hV_eq ▸ hV2
    have hother : ∃ y ∈ G'.V, y ≠ x := by
      have : (G'.V.erase x).Nonempty := by rw [← Finset.card_pos, Finset.card_erase_of_mem hx]; omega
      obtain ⟨y, hy⟩ := this
      exact ⟨y, Finset.mem_of_mem_erase hy, Finset.ne_of_mem_erase hy⟩
    obtain ⟨y, hyV, hyx⟩ := hother
    obtain ⟨p⟩ := hconn' ⟨x, hx⟩ ⟨y, hyV⟩
    cases p with
    | nil => exact (hyx rfl).elim
    | @cons _ b _ hxb _ =>
      have hxbE : (x, b.1) ∈ G'.E := by
        dsimp only [PlaneGraph.graph, SimpleGraph.fromRel] at hxb
        rcases hxb.2 with h | h
        · exact h
        · exact G'.hE_sym (b.1, x) h
      exact ⟨b.1, G'.mem_nbrs.mpr hxbE⟩
  -- Every point of openSegment u v avoids G'
  have hopen_av : ∀ z ∈ openSegment ℝ u v, G'.avoids z := by
    intro z hz f hf
    have hfG : f ∈ G.E := hG'_sub hf
    have hne1 : f ≠ (u, v) := fun h => huv_not' (h ▸ hf)
    have hne2 : f ≠ (v, u) := fun h => hvu_not' (h ▸ hf)
    have hseg : z ∈ segment ℝ u v := openSegment_subset_segment ℝ u v hz
    by_cases h1 : u = f.1
    · have h2 : v ≠ f.2 := fun h2 => hne1 (Prod.ext h1.symm h2.symm)
      exact Set.disjoint_left.mp (G.hE_no_overlap (u, v) huv f hfG h1 h2) hz
    · by_cases h2 : u = f.2
      · have h3 : v ≠ f.1 := fun h3 => hne2 (Prod.ext h3.symm h2.symm)
        have hd := G.hE_no_overlap (u, v) huv f.swap (G.hE_sym f hfG) h2 h3
        rw [segment_symm] at hd; exact Set.disjoint_left.mp hd hz
      · by_cases h3 : v = f.1
        · have h4 : u ≠ f.2 := fun h4 => hne2 (Prod.ext h3.symm h4.symm)
          have hd := G.hE_no_overlap (v, u) hvu f hfG h3 h4
          rw [openSegment_symm] at hd; exact Set.disjoint_left.mp hd hz
        · by_cases h4 : v = f.2
          · have hd := G.hE_no_overlap (v, u) hvu f.swap (G.hE_sym f hfG) h4 h1
            rw [openSegment_symm, segment_symm] at hd; exact Set.disjoint_left.mp hd hz
          · exact Set.disjoint_left.mp (G.hE_disj (u, v) huv f hfG h1 h2 h3 h4) hseg
  -- Apply ray_collar at u (toward v) and v (toward u) in G'
  have hray_u : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 3 : ℝ), G'.avoids (u + s • (v - u)) := by
    intro s ⟨hs0, hs1⟩
    refine hopen_av _ ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hray_v : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 3 : ℝ), G'.avoids (v + s • (u - v)) := by
    intro s ⟨hs0, hs1⟩
    refine hopen_av _ ⟨s, 1 - s, hs0, by linarith, by ring, ?_⟩
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  obtain ⟨w₁, hw₁_nbr, hw₁_min, r₁, hr₁_pos, hr₁_le, hrc₁⟩ :=
    G'.ray_collar huV (hnbr'_ne u huV) (sub_ne_zero.mpr huv_ne.symm) (by norm_num) hray_u
  obtain ⟨w₂, hw₂_nbr, hw₂_min, r₂, hr₂_pos, hr₂_le, hrc₂⟩ :=
    G'.ray_collar hvV (hnbr'_ne v hvV) (sub_ne_zero.mpr huv_ne) (by norm_num) hray_v
  let e₁ : ℝ² × ℝ² := (w₁, u)
  let e₂ : ℝ² × ℝ² := (w₂, v)
  have he₁' : e₁ ∈ G'.E := G'.hE_sym (u, w₁) (G'.mem_nbrs.mp hw₁_nbr)
  have he₂' : e₂ ∈ G'.E := G'.hE_sym (v, w₂) (G'.mem_nbrs.mp hw₂_nbr)
  have he₁_ne_e₂ : e₁ ≠ e₂ := fun h => huv_ne (congrArg Prod.snd h)
  -- Step 1: Winding matrix on G' proves G'.orbit e₁ = G'.orbit e₂!
  obtain ⟨O_out, hO_out, hW⟩ := G'.winding_matrix_eq hconn' (hV_eq ▸ hV2)
  let O₁ := G'.orbit e₁
  let O₂ := G'.orbit e₂
  have hO₁ : O₁ ∈ G'.faces := Finset.mem_image_of_mem _ he₁'
  have hO₂ : O₂ ∈ G'.faces := Finset.mem_image_of_mem _ he₂'
  have he₁_O₁ : e₁ ∈ O₁ := Finset.mem_filter.mpr ⟨he₁', 0, rfl⟩
  have he₂_O₂ : e₂ ∈ O₂ := Finset.mem_filter.mpr ⟨he₂', 0, rfl⟩
  have hO_eq : O₁ = O₂ := by
    have hwind_eq : ∀ O' ∈ G'.faces,
        (if O' = O₁ then (1 : ℤ) else 0) - (if O' = O_out then 1 else 0) =
        (if O' = O₂ then (1 : ℤ) else 0) - (if O' = O_out then 1 else 0) := by
      intro O' hO'
      have hO'_sub : O' ⊆ G'.E := ((G'.orbit_basic).2.2.1 O' hO').1
      let t₁ := r₁ / ‖v - u‖
      let t₂ := r₂ / ‖u - v‖
      have ht₁_pos : 0 < t₁ := div_pos hr₁_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv_ne.symm))
      have ht₂_pos : 0 < t₂ := div_pos hr₂_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv_ne))
      have hp_eq : wind O' (u + t₁ • (v - u)) = wind O' (v + t₂ • (u - v)) := by
        let γ : ℝ → ℝ² := fun s => (1 - s) • (u + t₁ • (v - u)) + s • (v + t₂ • (u - v))
        have hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := (by fun_prop : Continuous γ).continuousOn
        have hav : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ O', γ s ∉ segment ℝ f.1 f.2 := by
          intro s ⟨hs0, hs1⟩ f hf
          let lam := (1 - s) * t₁ + s * (1 - t₂)
          have hlam_pos : 0 < lam := by
            have hmin : min t₁ (1 - t₂) ≤ lam := by
              dsimp only [lam]; nlinarith [min_le_left t₁ (1 - t₂), min_le_right t₁ (1 - t₂)]
            have : 0 < min t₁ (1 - t₂) := lt_min ht₁_pos (by linarith)
            linarith
          have hlam_lt : lam < 1 := by
            have hmax : lam ≤ max t₁ (1 - t₂) := by
              dsimp only [lam]; nlinarith [le_max_left t₁ (1 - t₂), le_max_right t₁ (1 - t₂)]
            have : max t₁ (1 - t₂) < 1 := max_lt (by linarith) (by linarith)
            linarith
          have hmem : γ s ∈ openSegment ℝ u v := by
            refine ⟨1 - lam, lam, by linarith, hlam_pos, by ring, ?_⟩
            ext i; simp only [γ, lam, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          exact hopen_av _ hmem f (hO'_sub hf)
        simpa [γ] using wind_const_on_path hO' hcont hav
      obtain ⟨ε, ⟨_, hw1⟩, ⟨_, hw2⟩, hc1, hc2⟩ :=
        ((hW O' hO' O₁ hO₁ e₁ he₁_O₁).and
          ((hW O' hO' O₂ hO₂ e₂ he₂_O₂).and
            ((hrc₁ O' hO').and (hrc₂ O' hO')))).exists
      dsimp only [e₁, e₂, t₁, t₂] at hw1 hw2 hp_eq
      omega
    by_contra hne
    have h := hwind_eq O₁ hO₁
    rw [if_pos rfl, if_neg hne] at h
    omega
  -- Step 2: Exact update of G.rho vs G'.rho!
  have hupd_u := PlaneGraph.nextCW_insert_ray huv huv_not' hG'_sub hnbr_u hw₁_nbr hw₁_min
  have hupd_v := PlaneGraph.nextCW_insert_ray hvu hvu_not' hG'_sub hnbr_v hw₂_nbr hw₂_min
  have hrho_e₁ : G.rho e₁ = (u, v) := by
    dsimp only [PlaneGraph.rho, e₁]; rw [if_pos (hG'_sub he₁'), hupd_u.1]
  have hrho_e₂ : G.rho e₂ = (v, u) := by
    dsimp only [PlaneGraph.rho, e₂]; rw [if_pos (hG'_sub he₂'), hupd_v.1]
  have hrho_uv : G.rho (u, v) = G'.rho e₂ := by
    dsimp only [PlaneGraph.rho, e₂]; rw [if_pos huv, if_pos he₂', hupd_v.2.1]
  have hrho_vu : G.rho (v, u) = G'.rho e₁ := by
    dsimp only [PlaneGraph.rho, e₁]; rw [if_pos hvu, if_pos he₁', hupd_u.2.1]
  have hrho_other : ∀ e ∈ G'.E, e ≠ e₁ → e ≠ e₂ → G.rho e = G'.rho e := by
    intro e he hne1 hne2
    dsimp only [PlaneGraph.rho]; rw [if_pos (hG'_sub he), if_pos he]
    congr 1
    by_cases h1 : e.2 = u
    · have hw_nbr : e.1 ∈ G'.nbrs u := G'.mem_nbrs.mpr (by
        have hsw := G'.hE_sym e he; dsimp only [Prod.swap] at hsw; rwa [h1] at hsw)
      have hw_ne : e.1 ≠ w₁ := fun h => hne1 (Prod.ext h h1)
      rw [h1]; exact hupd_u.2.2 e.1 hw_nbr hw_ne
    · by_cases h2 : e.2 = v
      · have hw_nbr : e.1 ∈ G'.nbrs v := G'.mem_nbrs.mpr (by
          have hsw := G'.hE_sym e he; dsimp only [Prod.swap] at hsw; rwa [h2] at hsw)
        have hw_ne : e.1 ≠ w₂ := fun h => hne2 (Prod.ext h h2)
        rw [h2]; exact hupd_v.2.2 e.1 hw_nbr hw_ne
      · have hnbr_eq : G.nbrs e.2 = G'.nbrs e.2 := by
          ext w; simp only [G.mem_nbrs, G'.mem_nbrs, hE_union, Finset.mem_insert, Prod.mk.injEq]
          exact ⟨fun h => h.elim (fun a => (h1 a.1).elim) (fun b => b.elim (fun c => (h2 c.1).elim) id),
            fun h => Or.inr (Or.inr h)⟩
        have hspec' := G'.nextCW_spec he
        refine G.nextCW_unique (hG'_sub he) (hG'_sub hspec'.1) fun z hz => ?_
        have hz' : (e.2, z) ∈ G'.E := G'.mem_nbrs.mp (hnbr_eq ▸ G.mem_nbrs.mpr hz)
        exact hspec'.2 z hz'
  -- Step 3: Pure finite cycle-splitting on O₁!
  obtain ⟨p, hp_pos, hp_ret, hO₁_eq, hinj⟩ := (G'.orbit_basic).1 e₁ he₁'
  have he₂_O₁ : e₂ ∈ O₁ := hO_eq ▸ he₂_O₂
  dsimp only [O₁] at he₂_O₁
  rw [hO₁_eq] at he₂_O₁
  obtain ⟨k, hk_range, hk_eq⟩ := Finset.mem_image.mp he₂_O₁
  have hk_lt : k < p := Finset.mem_range.mp hk_range
  have hk_pos : 0 < k := by
    by_contra h0; have hk0 : k = 0 := by omega
    rw [hk0] at hk_eq; exact he₁_ne_e₂ hk_eq
  have hiter'_E : ∀ n : ℕ, (G'.rho)^[n] e₁ ∈ G'.E := by
    intro n; induction n with
    | zero => exact he₁'
    | succ n ih => rw [Function.iterate_succ_apply']; exact G'.rho_mem ih
  have hiter'_ne_e₁ : ∀ j, 0 < j → j < p → (G'.rho)^[j] e₁ ≠ e₁ := fun j hj0 hjp heq => by
    have := hinj (Finset.mem_range.mpr hjp) (Finset.mem_range.mpr hp_pos) (heq.trans rfl)
    omega
  have hiter'_ne_e₂ : ∀ j, j < p → j ≠ k → (G'.rho)^[j] e₁ ≠ e₂ := fun j hjp hjk heq => by
    have := hinj (Finset.mem_range.mpr hjp) (Finset.mem_range.mpr hk_lt) (heq.trans hk_eq.symm)
    exact hjk this
  let A : Finset (ℝ² × ℝ²) := insert (v, u) ((Finset.Icc 1 k).image (fun j => (G'.rho)^[j] e₁))
  let B : Finset (ℝ² × ℝ²) := insert (u, v) ((Finset.Icc (k + 1) p).image (fun j => (G'.rho)^[j] e₁))
  -- Trace orbit A starting from (v, u)
  have hiterA : ∀ j, j ≤ k → (G.rho)^[j] (v, u) = if j = 0 then (v, u) else (G'.rho)^[j] e₁ := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hle
      rw [Function.iterate_succ_apply', ih (by omega)]
      by_cases hj0 : j = 0
      · subst hj0; simp [hrho_vu]
      · simp only [if_neg hj0, if_neg (Nat.succ_ne_zero j)]
        rw [hrho_other _ (hiter'_E j) (hiter'_ne_e₁ j (by omega) (by omega))
          (hiter'_ne_e₂ j (by omega) (by omega)), ← Function.iterate_succ_apply' G'.rho j e₁]
  have hretA : (G.rho)^[k + 1] (v, u) = (v, u) := by
    rw [Function.iterate_succ_apply', hiterA k le_rfl, if_neg (by omega), hk_eq, hrho_e₂]
  have horbA : G.orbit (v, u) = A := by
    have hmod : ∀ n : ℕ, (G.rho)^[n] (v, u) = (G.rho)^[n % (k + 1)] (v, u) := by
      intro n
      have hq : ∀ m : ℕ, (G.rho)^[m * (k + 1)] (v, u) = (v, u) := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, hretA, ih]
      conv_lhs => rw [← Nat.div_add_mod n (k + 1), add_comm, Function.iterate_add_apply, mul_comm, hq]
    ext g
    simp only [PlaneGraph.orbit, Finset.mem_filter, A, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨_, n, rfl⟩
      rw [hmod n]
      set r := n % (k + 1)
      have hr : r ≤ k := by have := Nat.mod_lt n (by omega : 0 < k + 1); omega
      rw [hiterA r hr]
      by_cases hr0 : r = 0
      · left; simp [hr0]
      · right; exact ⟨r, ⟨by omega, hr⟩, by simp [hr0]⟩
    · rintro (rfl | ⟨j, ⟨hj1, hjk⟩, rfl⟩)
      · exact ⟨hvu, 0, rfl⟩
      · refine ⟨hG'_sub (hiter'_E j), j, ?_⟩
        rw [hiterA j hjk, if_neg (by omega)]
  -- Trace orbit B starting from (u, v)
  have hiterB : ∀ j, j ≤ p - k → (G.rho)^[j] (u, v) = if j = 0 then (u, v) else (G'.rho)^[k + j] e₁ := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hle
      rw [Function.iterate_succ_apply', ih (by omega)]
      by_cases hj0 : j = 0
      · subst hj0
        rw [if_pos rfl, if_neg (Nat.succ_ne_zero 0), hrho_uv, ← hk_eq,
          ← Function.iterate_succ_apply' G'.rho k e₁]
      · simp only [if_neg hj0, if_neg (Nat.succ_ne_zero j)]
        rw [hrho_other _ (hiter'_E (k + j)) (hiter'_ne_e₁ (k + j) (by omega) (by omega))
          (hiter'_ne_e₂ (k + j) (by omega) (by omega)),
          ← Function.iterate_succ_apply' G'.rho (k + j) e₁,
          show (k + j).succ = k + (j + 1) by omega]
  have hretB : (G.rho)^[p - k + 1] (u, v) = (u, v) := by
    rw [Function.iterate_succ_apply', hiterB (p - k) le_rfl, if_neg (by omega),
      show k + (p - k) = p by omega, hp_ret, hrho_e₁]
  have horbB : G.orbit (u, v) = B := by
    have hmod : ∀ n : ℕ, (G.rho)^[n] (u, v) = (G.rho)^[n % (p - k + 1)] (u, v) := by
      intro n
      have hq : ∀ m : ℕ, (G.rho)^[m * (p - k + 1)] (u, v) = (u, v) := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, hretB, ih]
      conv_lhs => rw [← Nat.div_add_mod n (p - k + 1), add_comm, Function.iterate_add_apply, mul_comm, hq]
    ext g
    simp only [PlaneGraph.orbit, Finset.mem_filter, B, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨_, n, rfl⟩
      rw [hmod n]
      set r := n % (p - k + 1)
      have hr : r ≤ p - k := by have := Nat.mod_lt n (by omega : 0 < p - k + 1); omega
      rw [hiterB r hr]
      by_cases hr0 : r = 0
      · left; simp [hr0]
      · right; exact ⟨k + r, ⟨by omega, by omega⟩, by simp [hr0]⟩
    · rintro (rfl | ⟨j, ⟨hj1, hjp⟩, rfl⟩)
      · exact ⟨huv, 0, rfl⟩
      · refine ⟨hG'_sub (hiter'_E j), j - k, ?_⟩
        rw [hiterB (j - k) (by omega), if_neg (by omega), show k + (j - k) = j by omega]
  -- Every other orbit of G' is unchanged in G
  have horb_other : ∀ e ∈ G'.E, e ∉ O₁ → G.orbit e = G'.orbit e := by
    intro e he hnot
    have hdisj : Disjoint (G'.orbit e) O₁ := by
      apply (G'.orbit_basic).2.2.2.1 (G'.orbit e) (Finset.mem_image_of_mem _ he) O₁ hO₁
      intro heq; exact hnot (heq ▸ Finset.mem_filter.mpr ⟨he, 0, rfl⟩)
    have hiter_eq : ∀ n : ℕ, (G.rho)^[n] e = (G'.rho)^[n] e := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        have hmem_orb : (G'.rho)^[n] e ∈ G'.orbit e := by
          have hm : ∀ m, (G'.rho)^[m] e ∈ G'.E := by
            intro m; induction m with
            | zero => exact he
            | succ m ihm => rw [Function.iterate_succ_apply']; exact G'.rho_mem ihm
          exact Finset.mem_filter.mpr ⟨hm n, n, rfl⟩
        have hne1 : (G'.rho)^[n] e ≠ e₁ := fun h => Finset.disjoint_left.mp hdisj hmem_orb (h ▸ he₁_O₁)
        have hne2 : (G'.rho)^[n] e ≠ e₂ := fun h => Finset.disjoint_left.mp hdisj hmem_orb (h ▸ (hO_eq ▸ he₂_O₂))
        exact hrho_other _ (Finset.mem_filter.mp hmem_orb).1 hne1 hne2
    ext g
    simp only [PlaneGraph.orbit, Finset.mem_filter]
    constructor
    · rintro ⟨_, n, rfl⟩
      rw [hiter_eq n]
      have hm : ∀ m, (G'.rho)^[m] e ∈ G'.E := by
        intro m; induction m with
        | zero => exact he
        | succ m ihm => rw [Function.iterate_succ_apply']; exact G'.rho_mem ihm
      exact ⟨hm n, n, rfl⟩
    · rintro ⟨hg', n, rfl⟩
      exact ⟨hG'_sub hg', n, hiter_eq n⟩
  -- Hence G.faces = insert A (insert B (G'.faces.erase O₁))!
  have hfaces_eq : G.faces = insert A (insert B (G'.faces.erase O₁)) := by
    ext O
    simp only [PlaneGraph.faces, Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      rw [hE_union] at he
      rcases Finset.mem_insert.mp he with rfl | he1
      · right; left; exact horbB
      · rcases Finset.mem_insert.mp he1 with rfl | he'
        · left; exact horbA
        · by_cases hmem : e ∈ O₁
          · dsimp only [O₁] at hmem; rw [hO₁_eq] at hmem
            obtain ⟨j, hj_range, rfl⟩ := Finset.mem_image.mp hmem
            have hj_lt : j < p := Finset.mem_range.mp hj_range
            by_cases hj0 : j = 0
            · subst hj0
              have hmB : e₁ ∈ G.orbit (u, v) := by
                rw [horbB]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
                  ⟨p, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hp_ret⟩)
              right; left; exact ((G.orbit_basic).2.1 (u, v) huv e₁ hmB).trans horbB
            · by_cases hjk : j ≤ k
              · have hmA : (G'.rho)^[j] e₁ ∈ G.orbit (v, u) := by
                  rw [horbA]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
                    ⟨j, Finset.mem_Icc.mpr ⟨by omega, hjk⟩, rfl⟩)
                left; exact ((G.orbit_basic).2.1 (v, u) hvu _ hmA).trans horbA
              · have hmB : (G'.rho)^[j] e₁ ∈ G.orbit (u, v) := by
                  rw [horbB]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
                    ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
                right; left; exact ((G.orbit_basic).2.1 (u, v) huv _ hmB).trans horbB
          · right; right
            rw [horb_other e he' hmem]
            refine ⟨fun heq => hmem (heq ▸ Finset.mem_filter.mpr ⟨he', 0, rfl⟩), e, he', rfl⟩
    · rintro (rfl | rfl | ⟨hneO₁, e, he', rfl⟩)
      · exact ⟨(v, u), hvu, horbA⟩
      · exact ⟨(u, v), huv, horbB⟩
      · have hnot : e ∉ O₁ := fun hm => hneO₁ ((G'.orbit_basic).2.1 e₁ he₁' e hm)
        exact ⟨e, hG'_sub he', horb_other e he' hnot⟩
  have hA_ne_B : A ≠ B := by
    intro heq
    have hmem : (v, u) ∈ B := heq ▸ Finset.mem_insert_self _ _
    simp only [B, Finset.mem_insert, Finset.mem_image, Prod.mk.injEq] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨j, _, h2⟩
    · exact huv_ne h1.symm
    · exact hvu_not' (h2 ▸ hiter'_E j)
  have hA_not : A ∉ G'.faces.erase O₁ := by
    intro h
    have hsub : A ⊆ G'.E := ((G'.orbit_basic).2.2.1 A (Finset.mem_of_mem_erase h)).1
    exact hvu_not' (hsub (Finset.mem_insert_self _ _))
  have hB_not : B ∉ G'.faces.erase O₁ := by
    intro h
    have hsub : B ⊆ G'.E := ((G'.orbit_basic).2.2.1 B (Finset.mem_of_mem_erase h)).1
    exact huv_not' (hsub (Finset.mem_insert_self _ _))
  rw [hfaces_eq, Finset.card_insert_of_notMem (by simp [hA_ne_B, hA_not]),
    Finset.card_insert_of_notMem hB_not, Finset.card_erase_of_mem hO₁]
  have hpos : 0 < (G'.faces).card := Finset.card_pos.mpr ⟨O₁, hO₁⟩
  omega

/-- Leaf insertion adds `(u, v)` and `(v, u)` into a single face of `G'`, preserving `(G.faces).card`. -/
private lemma PlaneGraph.faces_card_insert_leaf {G G' : PlaneGraph} {u v : ℝ²}
    (hV_eq : G'.V = G.V.erase v) (hE_eq : G'.E = (G.E.erase (u, v)).erase (v, u))
    (huv : (u, v) ∈ G.E) (hnbr_v : G.nbrs v = {u}) (hnbr'_u : (G'.nbrs u).Nonempty) :
    (G.faces).card = (G'.faces).card := by
  have hvu : (v, u) ∈ G.E := G.hE_sym (u, v) huv
  have huv_ne : u ≠ v := (G.hE_sub (u, v) huv).2.2
  have hG'_sub : G'.E ⊆ G.E := by
    intro e he; rw [hE_eq] at he
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)
  have huv_not' : (u, v) ∉ G'.E := by
    intro h; rw [hE_eq] at h
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hvu_not' : (v, u) ∉ G'.E := by
    intro h; rw [hE_eq] at h
    exact (Finset.mem_erase.mp h).1 rfl
  have hE_union : G.E = insert (u, v) (insert (v, u) G'.E) := by
    ext e; simp only [hE_eq, Finset.mem_insert, Finset.mem_erase]
    by_cases h1 : e = (u, v)
    · subst h1; simp [huv]
    · by_cases h2 : e = (v, u)
      · subst h2; simp [hvu]
      · simp [h1, h2]
  have hnbr_u : G.nbrs u = insert v (G'.nbrs u) := by
    ext w; simp only [G.mem_nbrs, G'.mem_nbrs, Finset.mem_insert, hE_union, Prod.mk.injEq]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨huv', _⟩ | hw)
      · exact Or.inl rfl
      · exact (huv_ne huv').elim
      · exact Or.inr hw
    · rintro (rfl | hw)
      · exact Or.inl ⟨trivial, rfl⟩
      · exact Or.inr (Or.inr hw)
  obtain ⟨w₁, hw₁_nbr, hw₁_min⟩ :=
    Finset.exists_min_image (G'.nbrs u) (fun w => cwAngle (w - u) (v - u)) hnbr'_u
  have hupd_u := PlaneGraph.nextCW_insert_ray huv huv_not' hG'_sub hnbr_u hw₁_nbr hw₁_min
  let e₁ : ℝ² × ℝ² := (w₁, u)
  have he₁' : e₁ ∈ G'.E := G'.hE_sym (u, w₁) (G'.mem_nbrs.mp hw₁_nbr)
  have hrho_e₁ : G.rho e₁ = (u, v) := by
    dsimp only [PlaneGraph.rho, e₁]; rw [if_pos (hG'_sub he₁'), hupd_u.1]
  have hrho_uv : G.rho (u, v) = (v, u) := by
    dsimp only [PlaneGraph.rho]; rw [if_pos huv]
    congr 1
    refine G.nextCW_unique huv hvu fun z hz => ?_
    have hz_mem : z ∈ ({u} : Finset ℝ²) := hnbr_v ▸ G.mem_nbrs.mpr hz
    rw [Finset.mem_singleton.mp hz_mem]
  have hrho_vu : G.rho (v, u) = G'.rho e₁ := by
    dsimp only [PlaneGraph.rho, e₁]; rw [if_pos hvu, if_pos he₁', hupd_u.2.1]
  have hrho_other : ∀ e ∈ G'.E, e ≠ e₁ → G.rho e = G'.rho e := by
    intro e he hne1
    dsimp only [PlaneGraph.rho]; rw [if_pos (hG'_sub he), if_pos he]
    congr 1
    have he2_ne_v : e.2 ≠ v := by
      have hv_not : v ∉ G'.V := by rw [hV_eq]; exact Finset.notMem_erase v G.V
      intro h; exact hv_not (h ▸ (G'.hE_sub e he).2.1)
    by_cases h1 : e.2 = u
    · have hw_nbr : e.1 ∈ G'.nbrs u := G'.mem_nbrs.mpr (by
        have hsw := G'.hE_sym e he; dsimp only [Prod.swap] at hsw; rwa [h1] at hsw)
      have hw_ne : e.1 ≠ w₁ := fun h => hne1 (Prod.ext h h1)
      rw [h1]; exact hupd_u.2.2 e.1 hw_nbr hw_ne
    · have hnbr_eq : G.nbrs e.2 = G'.nbrs e.2 := by
        ext w; simp only [G.mem_nbrs, G'.mem_nbrs, hE_union, Finset.mem_insert, Prod.mk.injEq]
        exact ⟨fun h => h.elim (fun a => (h1 a.1).elim) (fun b => b.elim (fun c => (he2_ne_v c.1).elim) id),
          fun h => Or.inr (Or.inr h)⟩
      have hspec' := G'.nextCW_spec he
      refine G.nextCW_unique (hG'_sub he) (hG'_sub hspec'.1) fun z hz => ?_
      have hz' : (e.2, z) ∈ G'.E := G'.mem_nbrs.mp (hnbr_eq ▸ G.mem_nbrs.mpr hz)
      exact hspec'.2 z hz'
  let O₁ := G'.orbit e₁
  have hO₁ : O₁ ∈ G'.faces := Finset.mem_image_of_mem _ he₁'
  obtain ⟨p, hp_pos, hp_ret, hO₁_eq, hinj⟩ := (G'.orbit_basic).1 e₁ he₁'
  have hiter'_E : ∀ n : ℕ, (G'.rho)^[n] e₁ ∈ G'.E := by
    intro n; induction n with
    | zero => exact he₁'
    | succ n ih => rw [Function.iterate_succ_apply']; exact G'.rho_mem ih
  have hiter'_ne_e₁ : ∀ j, 0 < j → j < p → (G'.rho)^[j] e₁ ≠ e₁ := fun j hj0 hjp heq => by
    have := hinj (Finset.mem_range.mpr hjp) (Finset.mem_range.mpr hp_pos) heq
    omega
  let A : Finset (ℝ² × ℝ²) := insert (u, v) (insert (v, u) O₁)
  have hiterA : ∀ j, j ≤ p →
      (G.rho)^[j + 1] (u, v) = if j = 0 then (v, u) else (G'.rho)^[j] e₁ := by
    intro j
    induction j with
    | zero => intro _; simp [hrho_uv]
    | succ j ih =>
      intro hle
      rw [Function.iterate_succ_apply', ih (by omega)]
      by_cases hj0 : j = 0
      · subst hj0; simp [hrho_vu]
      · simp only [if_neg hj0, if_neg (Nat.succ_ne_zero j)]
        rw [hrho_other _ (hiter'_E j) (hiter'_ne_e₁ j (by omega) (by omega)),
          ← Function.iterate_succ_apply' G'.rho j e₁]
  have hretA : (G.rho)^[p + 2] (u, v) = (u, v) := by
    rw [Function.iterate_succ_apply', hiterA p le_rfl, if_neg (by omega), hp_ret, hrho_e₁]
  have horbA : G.orbit (u, v) = A := by
    have hmod : ∀ n : ℕ, (G.rho)^[n] (u, v) = (G.rho)^[n % (p + 2)] (u, v) := by
      intro n
      have hq : ∀ m : ℕ, (G.rho)^[m * (p + 2)] (u, v) = (u, v) := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, hretA, ih]
      conv_lhs => rw [← Nat.div_add_mod n (p + 2), add_comm, Function.iterate_add_apply, mul_comm, hq]
    ext g
    dsimp only [A, O₁]
    rw [hO₁_eq]
    simp only [PlaneGraph.orbit, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨_, n, rfl⟩
      rw [hmod n]
      set r := n % (p + 2)
      have hr : r < p + 2 := Nat.mod_lt n (by omega)
      rcases r with _ | r'
      · left; rfl
      · rw [hiterA r' (by omega)]
        by_cases hr0 : r' = 0
        · right; left; simp [hr0]
        · right; right
          by_cases hrp : r' = p
          · subst hrp; simp only [if_neg hr0]; exact ⟨0, hp_pos, hp_ret.symm⟩
          · simp only [if_neg hr0]; exact ⟨r', by omega, rfl⟩
    · rintro (rfl | rfl | ⟨j, hjp, rfl⟩)
      · exact ⟨huv, 0, rfl⟩
      · exact ⟨hvu, 1, by simp [hrho_uv]⟩
      · by_cases hj0 : j = 0
        · subst hj0; refine ⟨hG'_sub he₁', p + 1, ?_⟩
          rw [hiterA p le_rfl, if_neg (by omega), hp_ret]; rfl
        · refine ⟨hG'_sub (hiter'_E j), j + 1, ?_⟩
          rw [hiterA j (by omega), if_neg hj0]
  have horb_other : ∀ e ∈ G'.E, e ∉ O₁ → G.orbit e = G'.orbit e := by
    intro e he hnot
    have hdisj : Disjoint (G'.orbit e) O₁ := by
      apply (G'.orbit_basic).2.2.2.1 (G'.orbit e) (Finset.mem_image_of_mem _ he) O₁ hO₁
      intro heq; exact hnot (heq ▸ Finset.mem_filter.mpr ⟨he, 0, rfl⟩)
    have he₁_O₁ : e₁ ∈ O₁ := Finset.mem_filter.mpr ⟨he₁', 0, rfl⟩
    have hiter_eq : ∀ n : ℕ, (G.rho)^[n] e = (G'.rho)^[n] e := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        have hm : ∀ m, (G'.rho)^[m] e ∈ G'.E := by
          intro m; induction m with
          | zero => exact he
          | succ m ihm => rw [Function.iterate_succ_apply']; exact G'.rho_mem ihm
        have hmem_orb : (G'.rho)^[n] e ∈ G'.orbit e := Finset.mem_filter.mpr ⟨hm n, n, rfl⟩
        have hne1 : (G'.rho)^[n] e ≠ e₁ := fun h => Finset.disjoint_left.mp hdisj hmem_orb (h ▸ he₁_O₁)
        exact hrho_other _ (hm n) hne1
    ext g
    simp only [PlaneGraph.orbit, Finset.mem_filter]
    constructor
    · rintro ⟨_, n, rfl⟩
      rw [hiter_eq n]
      have hm : ∀ m, (G'.rho)^[m] e ∈ G'.E := by
        intro m; induction m with
        | zero => exact he
        | succ m ihm => rw [Function.iterate_succ_apply']; exact G'.rho_mem ihm
      exact ⟨hm n, n, rfl⟩
    · rintro ⟨hg', n, rfl⟩
      exact ⟨hG'_sub hg', n, hiter_eq n⟩
  have hfaces_eq : G.faces = insert A (G'.faces.erase O₁) := by
    ext O
    simp only [PlaneGraph.faces, Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      rw [hE_union] at he
      rcases Finset.mem_insert.mp he with rfl | he1
      · left; exact horbA
      · rcases Finset.mem_insert.mp he1 with rfl | he'
        · have hmA : (v, u) ∈ G.orbit (u, v) := by rw [horbA]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          left; exact ((G.orbit_basic).2.1 (u, v) huv (v, u) hmA).trans horbA
        · by_cases hmem : e ∈ O₁
          · have hmA : e ∈ G.orbit (u, v) := by
              rw [horbA]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem)
            left; exact ((G.orbit_basic).2.1 (u, v) huv e hmA).trans horbA
          · right
            rw [horb_other e he' hmem]
            refine ⟨fun heq => hmem (heq ▸ Finset.mem_filter.mpr ⟨he', 0, rfl⟩), e, he', rfl⟩
    · rintro (rfl | ⟨hneO₁, e, he', rfl⟩)
      · exact ⟨(u, v), huv, horbA⟩
      · have hnot : e ∉ O₁ := fun hm => hneO₁ ((G'.orbit_basic).2.1 e₁ he₁' e hm)
        exact ⟨e, hG'_sub he', horb_other e he' hnot⟩
  have hA_not : A ∉ G'.faces.erase O₁ := by
    intro h
    have hsub : A ⊆ G'.E := ((G'.orbit_basic).2.2.1 A (Finset.mem_of_mem_erase h)).1
    exact huv_not' (hsub (Finset.mem_insert_self _ _))
  rw [hfaces_eq, Finset.card_insert_of_notMem hA_not, Finset.card_erase_of_mem hO₁]
  have hpos : 0 < (G'.faces).card := Finset.card_pos.mpr ⟨O₁, hO₁⟩
  omega

/-- Every connected finite `PlaneGraph` with `2 ≤ G.V.card` either has a non-bridge edge
or has a degree-1 leaf vertex. -/
private lemma PlaneGraph.exists_nonbridge_or_leaf (G : PlaneGraph)
    (hconn : G.graph.Connected) (hV2 : 2 ≤ G.V.card) :
    (∃ e ∈ G.E, (SimpleGraph.fromRel (fun x y : ↥G.V =>
      (x.1, y.1) ∈ (G.E.erase e).erase e.swap)).Connected) ∨
    (∃ v ∈ G.V, (G.nbrs v).card = 1) := by
  let IsAdjList : List ℝ² → Prop := fun L =>
    L.Nodup ∧ (∀ x ∈ L, x ∈ G.V) ∧ L.IsChain (fun a b => (a, b) ∈ G.E)
  have hlen_le : ∀ L, IsAdjList L → L.length ≤ G.V.card := by
    intro L ⟨hnod, hsub, _⟩
    have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnod
    have hsubF : L.toFinset ⊆ G.V := fun x hx => hsub x (List.mem_toFinset.mp hx)
    linarith [Finset.card_le_card hsubF]
  have hex2 : ∃ L, IsAdjList L ∧ L.length = 2 := by
    obtain ⟨a, haV⟩ := Finset.card_pos.mp (by omega : 0 < G.V.card)
    have hother : (G.V.erase a).Nonempty := by rw [← Finset.card_pos, Finset.card_erase_of_mem haV]; omega
    obtain ⟨b, hb_er⟩ := hother
    obtain ⟨p⟩ := hconn ⟨a, haV⟩ ⟨b, Finset.mem_of_mem_erase hb_er⟩
    cases p with
    | nil => exact (Finset.ne_of_mem_erase hb_er rfl).elim
    | @cons _ c _ hac _ =>
      have hacE : (a, c.1) ∈ G.E := by
        dsimp only [PlaneGraph.graph, SimpleGraph.fromRel] at hac
        rcases hac.2 with h | h
        · exact h
        · exact G.hE_sym (c.1, a) h
      refine ⟨[a, c.1], ⟨?_, ?_, ?_⟩, rfl⟩
      · simp [(G.hE_sub _ hacE).2.2]
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact haV
        · exact c.2
      · simp [hacE]
  let P : ℕ → Prop := fun k => ∃ L, IsAdjList L ∧ L.length = k
  let kMax := Nat.findGreatest P G.V.card
  have hkMax_ge2 : 2 ≤ kMax := Nat.le_findGreatest hV2 hex2
  have hkMax_P : P kMax := Nat.findGreatest_spec (show 2 ≤ G.V.card by omega) hex2
  have hkMax_max : ∀ k, P k → k ≤ kMax := fun k hk => by
    obtain ⟨L, hL, rfl⟩ := hk
    exact Nat.le_findGreatest (hlen_le L hL) ⟨L, hL, rfl⟩
  obtain ⟨L, ⟨hL_nod, hL_V, hL_ch⟩, hL_len⟩ := hkMax_P
  -- Extract last two vertices u, v of L via L.reverse
  have hrev_len : 2 ≤ L.reverse.length := by rw [List.length_reverse]; omega
  obtain ⟨v, u, R, hrev_eq⟩ : ∃ v u R, L.reverse = v :: u :: R := by
    cases hr : L.reverse with
    | nil => rw [hr] at hrev_len; simp at hrev_len
    | cons v tl =>
      cases tl with
      | nil => rw [hr] at hrev_len; simp at hrev_len
      | cons u R => exact ⟨v, u, R, rfl⟩
  have hL_eq : L = R.reverse ++ [u, v] := by
    have := congrArg List.reverse hrev_eq
    simpa [List.reverse_cons, List.append_assoc] using this
  have hchain_rev : ∀ M : List ℝ², M.IsChain (fun a b => (a, b) ∈ G.E) →
      M.reverse.IsChain (fun a b => (a, b) ∈ G.E) := by
    intro M hM
    rw [List.isChain_iff_getElem] at hM ⊢
    intro i hi
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have hstep := hM (M.length - 1 - (i + 1)) (by omega)
    have helem : M[M.length - 1 - (i + 1) + 1]'(by omega) = M[M.length - 1 - i]'(by omega) := by
      congr 1; omega
    rw [helem] at hstep
    exact G.hE_sym _ hstep
  have hrev_ch : (v :: u :: R).IsChain (fun a b => (a, b) ∈ G.E) := hrev_eq ▸ hchain_rev L hL_ch
  have hrev_nod : (v :: u :: R).Nodup := hrev_eq ▸ List.nodup_reverse.mpr hL_nod
  have hvuE : (v, u) ∈ G.E := (List.isChain_cons_cons.mp hrev_ch).1
  have huvE : (u, v) ∈ G.E := G.hE_sym (v, u) hvuE
  have hvV : v ∈ G.V := (G.hE_sub (v, u) hvuE).1
  have hu_nbr : u ∈ G.nbrs v := G.mem_nbrs.mpr hvuE
  by_cases hall_u : ∀ w ∈ G.nbrs v, w = u
  · right
    refine ⟨v, hvV, ?_⟩
    have hsing : G.nbrs v = {u} := by
      ext w; simp only [Finset.mem_singleton]
      exact ⟨hall_u w, fun h => h ▸ hu_nbr⟩
    rw [hsing, Finset.card_singleton]
  · push Not at hall_u
    obtain ⟨w, hw_nbr, hw_ne_u⟩ := hall_u
    have hvwE : (v, w) ∈ G.E := G.mem_nbrs.mp hw_nbr
    have hwV : w ∈ G.V := (G.hE_sub (v, w) hvwE).2.1
    have hw_ne_v : w ≠ v := (G.hE_sub (v, w) hvwE).2.2.symm
    have hw_in_L : w ∈ L := by
      by_contra hw_not
      let L' := L ++ [w]
      have hL'_nod : L'.Nodup := by
        dsimp only [L']; rw [List.nodup_append]; refine ⟨hL_nod, List.nodup_singleton w, ?_⟩
        intro x hx y hy; rw [List.mem_singleton.mp hy]; exact fun h => hw_not (h ▸ hx)
      have hL'_V : ∀ x ∈ L', x ∈ G.V := fun x hx => by
        rcases List.mem_append.mp hx with h | h
        · exact hL_V x h
        · rw [List.mem_singleton.mp h]; exact hwV
      have hL'_ch : L'.IsChain (fun a b => (a, b) ∈ G.E) := by
        have hrev' : L'.reverse = w :: v :: u :: R := by
          dsimp only [L']; rw [List.reverse_append, hrev_eq]; rfl
        have hch' : L'.reverse.IsChain (fun a b => (a, b) ∈ G.E) := by
          rw [hrev']; exact List.isChain_cons_cons.mpr ⟨G.hE_sym (v, w) hvwE, hrev_ch⟩
        simpa using hchain_rev L'.reverse hch'
      have hle := hkMax_max L'.length ⟨L', ⟨hL'_nod, hL'_V, hL'_ch⟩, rfl⟩
      have hlen' : L'.length = kMax + 1 := by dsimp only [L']; simp [hL_len]
      omega
    -- w ∈ R (since L.reverse = v :: u :: R and w ≠ v, w ≠ u)!
    have hw_in_R : w ∈ R := by
      have h1 : w ∈ v :: u :: R := hrev_eq ▸ List.mem_reverse.mpr hw_in_L
      simp only [List.mem_cons] at h1
      rcases h1 with h | h | h
      · exact (hw_ne_v h).elim
      · exact (hw_ne_u h).elim
      · exact h
    -- Build a walk in G' := G - {(u, v), (v, u)} from v to u via w and (u :: R)!
    left
    refine ⟨(u, v), huvE, ?_⟩
    let G'rel := SimpleGraph.fromRel (fun x y : ↥G.V =>
      (x.1, y.1) ∈ (G.E.erase (u, v)).erase (v, u))
    have hadj' : ∀ (a b : ↥G.V), (a.1, b.1) ∈ G.E →
        (a.1, b.1) ≠ (u, v) → (a.1, b.1) ≠ (v, u) → G'rel.Adj a b := by
      intro a b hab h1 h2
      dsimp only [G'rel, SimpleGraph.fromRel]
      refine ⟨fun heq => (G.hE_sub _ hab).2.2 (congrArg Subtype.val heq), Or.inl ?_⟩
      exact Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hab⟩⟩
    have hv_not_uR : v ∉ u :: R := (List.nodup_cons.mp hrev_nod).1
    have huR_ch : (u :: R).IsChain (fun a b => (a, b) ∈ G.E) := (List.isChain_cons_cons.mp hrev_ch).2
    have huR_V : ∀ x ∈ u :: R, x ∈ G.V := fun x hx =>
      hL_V x (List.mem_reverse.mp (hrev_eq ▸ List.mem_cons_of_mem v hx))
    have huv_ne : u ≠ v := (G.hE_sub _ huvE).2.2
    -- Any element x ∈ u :: R is reachable from u in G'rel (since v ∉ u :: R)!
    have hreach_u : ∀ (M : List ℝ²) (head : ℝ²),
        (head :: M).IsChain (fun a b => (a, b) ∈ G.E) →
        ∀ (hV : ∀ x ∈ head :: M, x ∈ G.V),
        v ∉ head :: M →
        ∀ x, (hxM : x ∈ head :: M) →
          G'rel.Reachable ⟨head, hV head List.mem_cons_self⟩ ⟨x, hV x hxM⟩ := by
      intro M
      induction M with
      | nil =>
        intro head _ hV _ x hx
        have hxeq : x = head := List.mem_singleton.mp hx
        subst hxeq; exact SimpleGraph.Reachable.refl _
      | cons b tl ih =>
        intro head hch hV hnv x hx
        have hhb : (head, b) ∈ G.E := (List.isChain_cons_cons.mp hch).1
        have hch' : (b :: tl).IsChain (fun a b => (a, b) ∈ G.E) := (List.isChain_cons_cons.mp hch).2
        have hV' : ∀ y ∈ b :: tl, y ∈ G.V := fun y hy => hV y (List.mem_cons_of_mem head hy)
        have hnv' : v ∉ b :: tl := fun h => hnv (List.mem_cons_of_mem head h)
        have hhead_ne_v : head ≠ v := fun h => hnv (h ▸ List.mem_cons_self)
        have hb_ne_v : b ≠ v := fun h => hnv' (h ▸ List.mem_cons_self)
        have hadj_hb : G'rel.Adj ⟨head, hV head List.mem_cons_self⟩ ⟨b, hV' b List.mem_cons_self⟩ :=
          hadj' _ _ hhb (fun h => hb_ne_v (congrArg Prod.snd h)) (fun h => hhead_ne_v (congrArg Prod.fst h))
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact SimpleGraph.Reachable.refl _
        · exact hadj_hb.reachable.trans (ih b hch' hV' hnv' x hxtl)
    have hreach_uw : G'rel.Reachable ⟨u, huR_V u List.mem_cons_self⟩ ⟨w, hwV⟩ :=
      hreach_u R u huR_ch huR_V hv_not_uR w (List.mem_cons_of_mem u hw_in_R)
    have hadj_vw : G'rel.Adj ⟨v, hvV⟩ ⟨w, hwV⟩ :=
      hadj' _ _ hvwE (fun h => huv_ne (congrArg Prod.fst h).symm) (fun h => hw_ne_u (congrArg Prod.snd h))
    have hdetour : G'rel.Reachable ⟨u, (G.hE_sub _ huvE).1⟩ ⟨v, hvV⟩ :=
      hreach_uw.trans hadj_vw.reachable.symm
    have : Nonempty ↥G.V := ⟨⟨u, (G.hE_sub _ huvE).1⟩⟩
    -- Now lift connectivity of G.graph to G'rel by replacing every (u,v)/(v,u) step with hdetour!
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨p⟩ := hconn a b
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      have hxyE : (x.1, y.1) ∈ G.E := by
        dsimp only [PlaneGraph.graph, SimpleGraph.fromRel] at hxy
        rcases hxy.2 with h | h
        · exact h
        · exact G.hE_sym (y.1, x.1) h
      have hstep : G'rel.Reachable x y := by
        by_cases h1 : (x.1, y.1) = (u, v)
        · have hx' : x = ⟨u, (G.hE_sub _ huvE).1⟩ := Subtype.ext (congrArg Prod.fst h1)
          have hy' : y = ⟨v, hvV⟩ := Subtype.ext (congrArg Prod.snd h1)
          rw [hx', hy']; exact hdetour
        · by_cases h2 : (x.1, y.1) = (v, u)
          · have hx' : x = ⟨v, hvV⟩ := Subtype.ext (congrArg Prod.fst h2)
            have hy' : y = ⟨u, (G.hE_sub _ huvE).1⟩ := Subtype.ext (congrArg Prod.snd h2)
            rw [hx', hy']; exact hdetour.symm
          · exact (hadj' x y hxyE h1 h2).reachable
      exact hstep.trans ih

/-- Euler's formula for any connected straight-line planar graph `G` with `2 ≤ G.V.card`:
`(G.faces).card + G.V.card = m + 2`, where `m` is the number of undirected edges. -/
private lemma PlaneGraph.euler_formula (G : PlaneGraph)
    (hconn : G.graph.Connected) (hV2 : 2 ≤ G.V.card) :
    (G.faces).card + G.V.card = (G.E.image fun e => s(e.1, e.2)).card + 2 := by
  suffices h : ∀ m : ℕ, ∀ H : PlaneGraph,
      (H.E.image fun e => s(e.1, e.2)).card = m →
      H.graph.Connected → 2 ≤ H.V.card →
      (H.faces).card + H.V.card = m + 2 from h _ G rfl hconn hV2
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro H hm Hconn HV2
    rcases H.exists_nonbridge_or_leaf Hconn HV2 with ⟨e, heE, hconn_er⟩ | ⟨v, hvV, hdeg1⟩
    · -- Non-bridge edge e = (u, v): delete {e, e.swap} and apply IH!
      let u := e.1; let v := e.2
      have huv : (u, v) ∈ H.E := heE
      have hvu : (v, u) ∈ H.E := H.hE_sym e heE
      have huv_ne : u ≠ v := (H.hE_sub e heE).2.2
      let E' := (H.E.erase (u, v)).erase (v, u)
      have hE'_sub : E' ⊆ H.E := fun f hf =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hf)
      have hE'_sym : ∀ f ∈ E', f.swap ∈ E' := by
        intro f hf
        have h1 : f ≠ (v, u) := (Finset.mem_erase.mp hf).1
        have h2 : f ≠ (u, v) := (Finset.mem_erase.mp (Finset.mem_erase.mp hf).2).1
        have hfH : f ∈ H.E := hE'_sub hf
        refine Finset.mem_erase.mpr ⟨fun h => h2 (by rw [← Prod.swap_swap f, h]; rfl),
          Finset.mem_erase.mpr ⟨fun h => h1 (by rw [← Prod.swap_swap f, h]; rfl), H.hE_sym f hfH⟩⟩
      let H' : PlaneGraph := {
        V := H.V
        E := E'
        hE_sub := fun f hf => H.hE_sub f (hE'_sub hf)
        hE_sym := hE'_sym
        hE_disj := fun f hf g hg => H.hE_disj f (hE'_sub hf) g (hE'_sub hg)
        hE_no_overlap := fun f hf g hg => H.hE_no_overlap f (hE'_sub hf) g (hE'_sub hg)
        hE_no_vtx := fun f hf => H.hE_no_vtx f (hE'_sub hf)
      }
      have hE'_card : H'.E.card + 2 = H.E.card := by
        have hvu_mem : (v, u) ∈ H.E.erase (u, v) :=
          Finset.mem_erase.mpr ⟨fun h => huv_ne (congrArg Prod.fst h).symm, hvu⟩
        dsimp only [H', E']
        rw [Finset.card_erase_of_mem hvu_mem, Finset.card_erase_of_mem huv]
        have h2le : 2 ≤ H.E.card := by
          have : ({(u, v), (v, u)} : Finset (ℝ² × ℝ²)) ⊆ H.E := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hc := Finset.card_le_card this
          rw [Finset.card_pair (fun h => huv_ne (congrArg Prod.fst h))] at hc
          exact hc
        omega
      let m' := (H'.E.image fun p => s(p.1, p.2)).card
      have hm'_eq : m' + 1 = m := by
        have h1 := H.two_mul_undir_card
        have h2 := H'.two_mul_undir_card
        omega
      have hih := ih m' (by omega) H' rfl hconn_er HV2
      have hV'_eq : H'.V.card = H.V.card := rfl
      have hfaces := PlaneGraph.faces_card_insert_nonbridge (G := H) (G' := H') rfl rfl huv hconn_er HV2
      omega
    · -- Leaf vertex v with (H.nbrs v).card = 1!
      obtain ⟨u, hsing⟩ := Finset.card_eq_one.mp hdeg1
      have hu_nbr : u ∈ H.nbrs v := by rw [hsing]; exact Finset.mem_singleton_self u
      have hvu : (v, u) ∈ H.E := H.mem_nbrs.mp hu_nbr
      have huv : (u, v) ∈ H.E := H.hE_sym (v, u) hvu
      have huv_ne : u ≠ v := (H.hE_sub (u, v) huv).2.2
      have huV : u ∈ H.V := (H.hE_sub (u, v) huv).1
      by_cases hVeq2 : H.V.card = 2
      · -- Base case: single edge {u, v}!
        have hVpair : H.V = {u, v} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · rw [Finset.card_pair huv_ne, hVeq2]
        have hEpair : H.E = {(u, v), (v, u)} := by
          ext p
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hp
            have h1 := (H.hE_sub p hp).1; have h2 := (H.hE_sub p hp).2.1; have hne := (H.hE_sub p hp).2.2
            rw [hVpair, Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact (hne (h1.trans h2.symm)).elim
            · left; exact Prod.ext h1 h2
            · right; exact Prod.ext h1 h2
            · exact (hne (h1.trans h2.symm)).elim
          · rintro (rfl | rfl) <;> assumption
        have hm1 : m = 1 := by
          have h2 := H.two_mul_undir_card
          rw [hm, hEpair, Finset.card_pair (fun h => huv_ne (congrArg Prod.fst h))] at h2
          omega
        have hrho_uv : H.rho (u, v) = (v, u) := by
          dsimp only [PlaneGraph.rho]; rw [if_pos huv]; congr 1
          refine H.nextCW_unique huv hvu fun z hz => ?_
          have : z ∈ ({u} : Finset ℝ²) := hsing ▸ H.mem_nbrs.mpr hz
          rw [Finset.mem_singleton.mp this]
        have hrho_vu : H.rho (v, u) = (u, v) := by
          dsimp only [PlaneGraph.rho]; rw [if_pos hvu]; congr 1
          refine H.nextCW_unique hvu huv fun z hz => ?_
          have hzV : z ∈ H.V := (H.hE_sub _ hz).2.1
          have hne : u ≠ z := (H.hE_sub _ hz).2.2
          rw [hVpair, Finset.mem_insert, Finset.mem_singleton] at hzV
          rcases hzV with rfl | rfl
          · exact (hne rfl).elim
          · exact le_rfl
        have horb_uv : H.orbit (u, v) = H.E := by
          ext p; simp only [PlaneGraph.orbit, Finset.mem_filter]
          constructor
          · exact fun h => h.1
          · intro hp; rw [hEpair, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact ⟨huv, 0, rfl⟩
            · exact ⟨hvu, 1, by simp [hrho_uv]⟩
        have hfaces1 : H.faces = {H.E} := by
          ext O; simp only [PlaneGraph.faces, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨p, hp, rfl⟩
            have hmO : p ∈ H.orbit (u, v) := horb_uv.symm ▸ hp
            exact ((H.orbit_basic).2.1 (u, v) huv p hmO).trans horb_uv
          · rintro rfl; exact ⟨(u, v), huv, horb_uv⟩
        rw [hfaces1, Finset.card_singleton]; omega
      · -- Inductive leaf deletion: 3 ≤ H.V.card!
        have hV3 : 3 ≤ H.V.card := by omega
        let V' := H.V.erase v
        let E' := (H.E.erase (u, v)).erase (v, u)
        have hE'_sub : E' ⊆ H.E := fun f hf =>
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hf)
        have hE'_no_v : ∀ f ∈ E', f.1 ≠ v ∧ f.2 ≠ v := by
          intro f hf
          have h1 : f ≠ (v, u) := (Finset.mem_erase.mp hf).1
          have h2 : f ≠ (u, v) := (Finset.mem_erase.mp (Finset.mem_erase.mp hf).2).1
          have hfH : f ∈ H.E := hE'_sub hf
          constructor
          · intro hf1
            have hnbr : f.2 ∈ H.nbrs v := H.mem_nbrs.mpr (hf1 ▸ hfH)
            rw [hsing, Finset.mem_singleton] at hnbr
            exact h1 (Prod.ext hf1 hnbr)
          · intro hf2
            have hnbr : f.1 ∈ H.nbrs v := H.mem_nbrs.mpr (hf2 ▸ H.hE_sym f hfH)
            rw [hsing, Finset.mem_singleton] at hnbr
            exact h2 (Prod.ext hnbr hf2)
        have hE'_sym : ∀ f ∈ E', f.swap ∈ E' := by
          intro f hf
          have h1 : f ≠ (v, u) := (Finset.mem_erase.mp hf).1
          have h2 : f ≠ (u, v) := (Finset.mem_erase.mp (Finset.mem_erase.mp hf).2).1
          refine Finset.mem_erase.mpr ⟨fun h => h2 (by rw [← Prod.swap_swap f, h]; rfl),
            Finset.mem_erase.mpr ⟨fun h => h1 (by rw [← Prod.swap_swap f, h]; rfl), H.hE_sym f (hE'_sub hf)⟩⟩
        let H' : PlaneGraph := {
          V := V'
          E := E'
          hE_sub := fun f hf =>
            ⟨Finset.mem_erase.mpr ⟨(hE'_no_v f hf).1, (H.hE_sub f (hE'_sub hf)).1⟩,
             Finset.mem_erase.mpr ⟨(hE'_no_v f hf).2, (H.hE_sub f (hE'_sub hf)).2.1⟩,
             (H.hE_sub f (hE'_sub hf)).2.2⟩
          hE_sym := hE'_sym
          hE_disj := fun f hf g hg => H.hE_disj f (hE'_sub hf) g (hE'_sub hg)
          hE_no_overlap := fun f hf g hg => H.hE_no_overlap f (hE'_sub hf) g (hE'_sub hg)
          hE_no_vtx := fun f hf x hx => H.hE_no_vtx f (hE'_sub hf) x (Finset.mem_of_mem_erase hx)
        }
        have hV'_card : H'.V.card + 1 = H.V.card := by
          dsimp only [H', V']; rw [Finset.card_erase_of_mem hvV]; omega
        -- H'.graph is connected (using SimpleGraph.Walk.toPath in H.graph!)
        have hconn' : H'.graph.Connected := by
          have : Nonempty ↥H'.V := ⟨⟨u, Finset.mem_erase.mpr ⟨huv_ne, huV⟩⟩⟩
          refine SimpleGraph.Connected.mk fun a b => ?_
          obtain ⟨p₀⟩ := Hconn ⟨a.1, Finset.mem_of_mem_erase a.2⟩ ⟨b.1, Finset.mem_of_mem_erase b.2⟩
          let p := p₀.toPath
          have hp_path : p.1.IsPath := p.2
          have hv_not_supp : (⟨v, hvV⟩ : ↥H.V) ∉ p.1.support := by
            intro hmem
            -- If v ∈ p.support and endpoints ≠ v, v appears strictly inside p, so it has 2 distinct neighbors on p!
            have ha_ne : a.1 ≠ v := (Finset.mem_erase.mp a.2).1
            have hb_ne : b.1 ≠ v := (Finset.mem_erase.mp b.2).1
            have hrec : ∀ {x y : ↥H.V} (q : H.graph.Walk x y), q.IsPath →
                x.1 ≠ v → y.1 ≠ v → (⟨v, hvV⟩ : ↥H.V) ∉ q.support := by
              intro x y q
              induction q with
              | @nil x =>
                intro _ hx _ hmem; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
                exact hx (congrArg Subtype.val hmem).symm
              | @cons x y z hxy q' ih =>
                intro hpath hx hy hmem
                simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
                rcases hmem with hxv | hmem'
                · exact hx (congrArg Subtype.val hxv).symm
                · by_cases hyv : y.1 = v
                  · cases q' with
                    | nil => exact hy hyv
                    | @cons _ w _ hyw q'' =>
                      have hxyE : (x.1, y.1) ∈ H.E := by
                        dsimp only [PlaneGraph.graph, SimpleGraph.fromRel] at hxy
                        rcases hxy.2 with h | h; exact h; exact H.hE_sym _ h
                      have hywE : (y.1, w.1) ∈ H.E := by
                        dsimp only [PlaneGraph.graph, SimpleGraph.fromRel] at hyw
                        rcases hyw.2 with h | h; exact h; exact H.hE_sym _ h
                      have hx_u : x.1 = u := Finset.mem_singleton.mp (hsing ▸ H.mem_nbrs.mpr (hyv ▸ H.hE_sym _ hxyE))
                      have hw_u : w.1 = u := Finset.mem_singleton.mp (hsing ▸ H.mem_nbrs.mpr (hyv ▸ hywE))
                      have hxw : x = w := Subtype.ext (hx_u.trans hw_u.symm)
                      have hnod := hpath.support_nodup
                      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnod
                      exact hnod.1 (Or.inr (hxw ▸ SimpleGraph.Walk.start_mem_support q''))
                  · exact ih hpath.of_cons hyv hy hmem'
            exact hrec p.1 hp_path ha_ne hb_ne hmem
          -- Lift p.1 (which avoids v) to a walk in H'.graph
          have hlift : ∀ {x y : ↥H.V} (q : H.graph.Walk x y),
              (⟨v, hvV⟩ : ↥H.V) ∉ q.support →
              ∀ (hx' : x.1 ∈ H'.V) (hy' : y.1 ∈ H'.V),
                H'.graph.Reachable ⟨x.1, hx'⟩ ⟨y.1, hy'⟩ := by
            intro x y q
            induction q with
            | nil => intro _ hx' hy'; exact SimpleGraph.Reachable.refl _
            | @cons x y z hxy q' ih =>
              intro hnv hx' hz'
              have hx_ne : x.1 ≠ v := fun h => hnv (by
                rw [show (⟨v, hvV⟩ : ↥H.V) = x from Subtype.ext h.symm]
                exact SimpleGraph.Walk.start_mem_support _)
              have hy_ne : y.1 ≠ v := fun h => hnv (by
                simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
                right
                rw [show (⟨v, hvV⟩ : ↥H.V) = y from Subtype.ext h.symm]
                exact SimpleGraph.Walk.start_mem_support q')
              have hy' : y.1 ∈ H'.V := Finset.mem_erase.mpr ⟨hy_ne, y.2⟩
              have hxyE : (x.1, y.1) ∈ H.E := by
                dsimp only [PlaneGraph.graph, SimpleGraph.fromRel] at hxy
                rcases hxy.2 with h | h; exact h; exact H.hE_sym _ h
              have hxyE' : (x.1, y.1) ∈ H'.E :=
                Finset.mem_erase.mpr ⟨fun h => hx_ne (congrArg Prod.fst h),
                  Finset.mem_erase.mpr ⟨fun h => hy_ne (congrArg Prod.snd h), hxyE⟩⟩
              have hadj : H'.graph.Adj ⟨x.1, hx'⟩ ⟨y.1, hy'⟩ := by
                dsimp only [PlaneGraph.graph, SimpleGraph.fromRel]
                exact ⟨fun h => (H.hE_sub _ hxyE).2.2 (congrArg (fun p : ↥H'.V => p.1) h), Or.inl hxyE'⟩
              exact hadj.reachable.trans (ih (fun h => hnv (List.mem_cons_of_mem x h)) hy' hz')
          exact hlift p.1 hv_not_supp a.2 b.2
        have hE'_card : H'.E.card + 2 = H.E.card := by
          have hvu_mem : (v, u) ∈ H.E.erase (u, v) :=
            Finset.mem_erase.mpr ⟨fun h => huv_ne (congrArg Prod.fst h).symm, hvu⟩
          dsimp only [H', E']
          rw [Finset.card_erase_of_mem hvu_mem, Finset.card_erase_of_mem huv]
          have h2le : 2 ≤ H.E.card := by
            have : ({(u, v), (v, u)} : Finset (ℝ² × ℝ²)) ⊆ H.E := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hc := Finset.card_le_card this
            rw [Finset.card_pair (fun h => huv_ne (congrArg Prod.fst h))] at hc
            exact hc
          omega
        let m' := (H'.E.image fun p => s(p.1, p.2)).card
        have hm'_eq : m' + 1 = m := by
          have h1 := H.two_mul_undir_card
          have h2 := H'.two_mul_undir_card
          omega
        have hnbr'_u : (H'.nbrs u).Nonempty := by
          have huV' : u ∈ H'.V := Finset.mem_erase.mpr ⟨huv_ne, huV⟩
          have hother : (H'.V.erase u).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem huV']; omega
          obtain ⟨w, hw_er⟩ := hother
          obtain ⟨p⟩ := hconn' ⟨u, huV'⟩ ⟨w, Finset.mem_of_mem_erase hw_er⟩
          cases p with
          | nil => exact (Finset.ne_of_mem_erase hw_er rfl).elim
          | @cons _ b _ hub _ =>
            have hubE : (u, b.1) ∈ H'.E := by
              dsimp only [PlaneGraph.graph, SimpleGraph.fromRel] at hub
              rcases hub.2 with h | h; exact h; exact H'.hE_sym _ h
            exact ⟨b.1, H'.mem_nbrs.mpr hubE⟩
        have hih := ih m' (by omega) H' rfl hconn' (by omega)
        have hfaces := PlaneGraph.faces_card_insert_leaf (G := H) (G' := H') rfl rfl huv hsing hnbr'_u
        omega

/- Section 4: Rhombus face bijection and proof of `OMA.solution : H1`. -/

private lemma rhombus_identities {a b c d : ℝ²}
    (hab : dist a b = 1) (hcd : dist c d = 1)
    (hac : dist a c = 1) (hbd : dist b d = 1)
    (had : a ≠ d) (hbc : b ≠ c) :
    b + c = a + d ∧ b - a = d - c ∧ c - a = d - b ∧ midpoint ℝ a d = midpoint ℝ b c := by
  let u : ℝ² := b - a
  let v : ℝ² := c - a
  let w : ℝ² := d - a
  have hu : ‖u‖ ^ 2 = 1 := by
    dsimp only [u]; rw [← dist_eq_norm, dist_comm, hab]; norm_num
  have hv : ‖v‖ ^ 2 = 1 := by
    dsimp only [v]; rw [← dist_eq_norm, dist_comm, hac]; norm_num
  have hwu : ‖w - u‖ ^ 2 = 1 := by
    have : w - u = d - b := by dsimp only [w, u]; abel
    rw [this, ← dist_eq_norm, dist_comm, hbd]; norm_num
  have hwv : ‖w - v‖ ^ 2 = 1 := by
    have : w - v = d - c := by dsimp only [w, v]; abel
    rw [this, ← dist_eq_norm, dist_comm, hcd]; norm_num
  have h2wu : 2 * inner ℝ w u = ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real] at hwu; linarith
  have h2wv : 2 * inner ℝ w v = ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real] at hwv; linarith
  have horth1 : inner ℝ w (u - v) = 0 := by
    rw [inner_sub_right]; linarith
  have horth2 : inner ℝ (u + v) (u - v) = 0 := by
    rw [inner_add_left, inner_sub_right u u v, inner_sub_right v u v,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u]
    linarith
  have huv_ne : u - v ≠ 0 := by
    have : u - v = b - c := by dsimp only [u, v]; abel
    rw [this]; exact sub_ne_zero.mpr hbc
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr had.symm
  have hdet0 : det2 w (u + v) = 0 := by
    rw [inner_eq_coords] at horth1 horth2
    have h01 : (u - v) 0 ≠ 0 ∨ (u - v) 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply huv_ne
      ext i; fin_cases i
      · exact h.1
      · exact h.2
    have hmul0 : det2 w (u + v) * (u - v) 0 = 0 := by
      dsimp only [det2]
      linear_combination (u + v) 1 * horth1 - w 1 * horth2
    have hmul1 : det2 w (u + v) * (u - v) 1 = 0 := by
      dsimp only [det2]
      linear_combination -(u + v) 0 * horth1 + w 0 * horth2
    rcases h01 with h0 | h1
    · exact (mul_eq_zero.mp hmul0).resolve_right h0
    · exact (mul_eq_zero.mp hmul1).resolve_right h1
  have hin_w : inner ℝ (u + v) w = ‖w‖ ^ 2 := by
    rw [inner_add_left, real_inner_comm w u, real_inner_comm w v]
    linarith
  have hlag : inner ℝ (u + v) w ^ 2 + det2 w (u + v) ^ 2 = ‖u + v‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [inner_eq_coords, norm_sq_eq_coords, norm_sq_eq_coords, det2]
    ring
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  have hnorm_uv : ‖u + v‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [hin_w, hdet0] at hlag
    nlinarith
  have hdiff0 : ‖(u + v) - w‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hnorm_uv, hin_w]
    ring
  have huv_eq_w : u + v = w := by
    have : ‖(u + v) - w‖ = 0 := by nlinarith [norm_nonneg ((u + v) - w)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  have hbc_ad : b + c = a + d := by
    have h1 : b - a + (c - a) = d - a := huv_eq_w
    ext i
    have hi := congrArg (fun z : ℝ² => z i) h1
    simp only [PiLp.add_apply, PiLp.sub_apply] at hi ⊢
    linarith
  refine ⟨hbc_ad, ?_, ?_, ?_⟩
  · ext i
    have hi := congrArg (fun z : ℝ² => z i) hbc_ad
    simp only [PiLp.add_apply, PiLp.sub_apply] at hi ⊢
    linarith
  · ext i
    have hi := congrArg (fun z : ℝ² => z i) hbc_ad
    simp only [PiLp.add_apply, PiLp.sub_apply] at hi ⊢
    linarith
  · rw [midpoint_eq_smul_add, midpoint_eq_smul_add, hbc_ad]

private lemma rhombus_diags_and_inner {X : Finset ℝ²}
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (hnotri : ¬ ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, Erdos99.FormsEquilateralTriangle a b c)
    {a b c d : ℝ²} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : dist a b = 1) (hcd : dist c d = 1)
    (hac : dist a c = 1) (hbd : dist b d = 1)
    (had : a ≠ d) (hbc : b ≠ c) :
    1 < dist a d ∧ 1 < dist b c ∧ |inner ℝ (b - a) (c - a)| < 1 / 2 := by
  obtain ⟨hsum, _, _, _⟩ := rhombus_identities hab hcd hac hbd had hbc
  have hdist_ad : 1 < dist a d := by
    have hge := hsep a ha d hd had
    refine lt_of_le_of_ne hge fun heq => hnotri ⟨a, ha, b, hb, d, hd, hab, hbd, heq.symm⟩
  have hdist_bc : 1 < dist b c := by
    have hge := hsep b hb c hc hbc
    refine lt_of_le_of_ne hge fun heq => hnotri ⟨a, ha, b, hb, c, hc, hab, heq.symm, hac⟩
  let u := b - a
  let v := c - a
  have hu : ‖u‖ ^ 2 = 1 := by dsimp only [u]; rw [← dist_eq_norm, dist_comm, hab]; norm_num
  have hv : ‖v‖ ^ 2 = 1 := by dsimp only [v]; rw [← dist_eq_norm, dist_comm, hac]; norm_num
  have huv_add : u + v = d - a := by
    ext i
    have hi := congrArg (fun z : ℝ² => z i) hsum
    simp only [u, v, PiLp.add_apply, PiLp.sub_apply] at hi ⊢
    linarith
  have huv_sub : u - v = b - c := by dsimp only [u, v]; abel
  have had_sq : 1 < ‖u + v‖ ^ 2 := by
    rw [huv_add, ← dist_eq_norm, dist_comm]; nlinarith
  have hbc_sq : 1 < ‖u - v‖ ^ 2 := by
    rw [huv_sub, ← dist_eq_norm]; nlinarith
  have hin : |inner ℝ u v| < 1 / 2 := by
    rw [norm_add_sq_real] at had_sq
    rw [norm_sub_sq_real] at hbc_sq
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨hdist_ad, hdist_bc, hin⟩

private def openRhombus (a u v : ℝ²) : Set ℝ² :=
  { x | ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ t ∈ Set.Ioo (0 : ℝ) 1, x = a + s • u + t • v }

private def closedRhombus (a u v : ℝ²) : Set ℝ² :=
  { x | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, x = a + s • u + t • v }

private noncomputable def linMap2 (u v : ℝ²) : ℝ² →ₗ[ℝ] ℝ² where
  toFun w := w 0 • u + w 1 • v
  map_add' x y := by
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  map_smul' c x := by
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma det_linMap2 (u v : ℝ²) : LinearMap.det (linMap2 u v) = det2 u v := by
  let ob := EuclideanSpace.basisFun (Fin 2) ℝ
  let b := ob.toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b (linMap2 u v) 0 0 = u 0 := by
    simp [LinearMap.toMatrix_apply, b, ob, linMap2, EuclideanSpace.basisFun_apply]
  have h10 : LinearMap.toMatrix b b (linMap2 u v) 1 0 = u 1 := by
    simp [LinearMap.toMatrix_apply, b, ob, linMap2, EuclideanSpace.basisFun_apply]
  have h01 : LinearMap.toMatrix b b (linMap2 u v) 0 1 = v 0 := by
    simp [LinearMap.toMatrix_apply, b, ob, linMap2, EuclideanSpace.basisFun_apply]
  have h11 : LinearMap.toMatrix b b (linMap2 u v) 1 1 = v 1 := by
    simp [LinearMap.toMatrix_apply, b, ob, linMap2, EuclideanSpace.basisFun_apply]
  rw [h00, h10, h01, h11]; dsimp only [det2]; ring

private def unitOpenSquare : Set ℝ² :=
  { w | w 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ w 1 ∈ Set.Ioo (0 : ℝ) 1 }

private def unitClosedSquare : Set ℝ² :=
  { w | w 0 ∈ Set.Icc (0 : ℝ) 1 ∧ w 1 ∈ Set.Icc (0 : ℝ) 1 }

private lemma openRhombus_isOpen (a u v : ℝ²) (hdet : det2 u v ≠ 0) :
    IsOpen (openRhombus a u v) := by
  have h0 : Continuous (fun w : ℝ² => w 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun w : ℝ² => w 1) := PiLp.continuous_apply 2 _ 1
  have hopen_sq : IsOpen unitOpenSquare := (isOpen_Ioo.preimage h0).inter (isOpen_Ioo.preimage h1)
  have hLdet : LinearMap.det (linMap2 u v) ≠ 0 := by rw [det_linMap2]; exact hdet
  let eL : ℝ² ≃L[ℝ] ℝ² := ((linMap2 u v).equivOfDetNeZero hLdet).toContinuousLinearEquiv
  have heq : openRhombus a u v = (fun y => a + y) '' (linMap2 u v '' unitOpenSquare) := by
    ext x
    simp only [openRhombus, unitOpenSquare, Set.mem_ofPred_eq, Set.mem_image, linMap2,
      LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      exact ⟨s • u + t • v, ⟨WithLp.toLp 2 ![s, t], ⟨hs, ht⟩, rfl⟩, by abel⟩
    · rintro ⟨y, ⟨w, ⟨hw0, hw1⟩, rfl⟩, rfl⟩
      exact ⟨w 0, hw0, w 1, hw1, by abel⟩
  have himg : linMap2 u v '' unitOpenSquare = eL '' unitOpenSquare := rfl
  rw [heq, himg]
  exact (Homeomorph.addLeft a).isOpenMap _ (eL.toHomeomorph.isOpenMap _ hopen_sq)

private lemma closedRhombus_isClosed (a u v : ℝ²) : IsClosed (closedRhombus a u v) := by
  have hpre : unitClosedSquare =
      (WithLp.toLp 2) '' (Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) := by
    ext w
    simp only [unitClosedSquare, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi]
    constructor
    · rintro ⟨h0, h1⟩; exact ⟨w.ofLp, fun i => by fin_cases i; exact h0; exact h1, rfl⟩
    · rintro ⟨f, hf, rfl⟩; exact ⟨hf 0, hf 1⟩
  have hcomp_sq : IsCompact unitClosedSquare := by
    rw [hpre]; exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  have heq : closedRhombus a u v = (fun y => a + y) '' (linMap2 u v '' unitClosedSquare) := by
    ext x
    simp only [closedRhombus, unitClosedSquare, Set.mem_ofPred_eq, Set.mem_image, linMap2,
      LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      exact ⟨s • u + t • v, ⟨WithLp.toLp 2 ![s, t], ⟨hs, ht⟩, rfl⟩, by abel⟩
    · rintro ⟨y, ⟨w, ⟨hw0, hw1⟩, rfl⟩, rfl⟩
      exact ⟨w 0, hw0, w 1, hw1, by abel⟩
  rw [heq]
  exact ((hcomp_sq.image (linMap2 u v).continuous_of_finiteDimensional).image
    (continuous_const_add a)).isClosed

private lemma openRhombus_convex (a u v : ℝ²) : Convex ℝ (openRhombus a u v) := by
  rintro x ⟨sx, hsx, tx, htx, rfl⟩ y ⟨sy, hsy, ty, hty, rfl⟩ p q hp hq hpq
  refine ⟨p * sx + q * sy, convex_Ioo (0 : ℝ) 1 hsx hsy hp hq hpq,
    p * tx + q * ty, convex_Ioo (0 : ℝ) 1 htx hty hp hq hpq, ?_⟩
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (a i) * hpq

private lemma closedRhombus_exists_vertex_dist_lt_one {a u v x : ℝ²}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hx : x ∈ closedRhombus a u v) :
    dist x a < 1 ∨ dist x (a + u) < 1 ∨ dist x (a + v) < 1 ∨ dist x (a + u + v) < 1 := by
  have hacute : ∀ (a₀ u₀ v₀ : ℝ²) (s t : ℝ),
      ‖u₀‖ = 1 → ‖v₀‖ = 1 → 0 ≤ inner ℝ u₀ v₀ →
      0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      ‖(a₀ + s • u₀ + t • v₀) - a₀‖ ^ 2 < 1 ∨
      ‖(a₀ + s • u₀ + t • v₀) - (a₀ + u₀)‖ ^ 2 < 1 ∨
      ‖(a₀ + s • u₀ + t • v₀) - (a₀ + v₀)‖ ^ 2 < 1 ∨
      ‖(a₀ + s • u₀ + t • v₀) - (a₀ + u₀ + v₀)‖ ^ 2 < 1 := by
    intro a₀ u₀ v₀ s t hu₀ hv₀ hnn hs0 hs1 ht0 ht1
    have hnorm : ∀ p q : ℝ, ‖p • u₀ + q • v₀‖ ^ 2 = p ^ 2 + q ^ 2 + 2 * inner ℝ u₀ v₀ * p * q := by
      intro p q
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        hu₀, hv₀, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]; ring
    have hd_a : ‖(a₀ + s • u₀ + t • v₀) - a₀‖ ^ 2 = s ^ 2 + t ^ 2 + 2 * inner ℝ u₀ v₀ * s * t := by
      have : a₀ + s • u₀ + t • v₀ - a₀ = s • u₀ + t • v₀ := by abel
      rw [this, hnorm]
    have hd_b : ‖(a₀ + s • u₀ + t • v₀) - (a₀ + u₀)‖ ^ 2 =
        (s - 1) ^ 2 + t ^ 2 + 2 * inner ℝ u₀ v₀ * (s - 1) * t := by
      have : a₀ + s • u₀ + t • v₀ - (a₀ + u₀) = (s - 1) • u₀ + t • v₀ := by
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this, hnorm]
    have hd_c : ‖(a₀ + s • u₀ + t • v₀) - (a₀ + v₀)‖ ^ 2 =
        s ^ 2 + (t - 1) ^ 2 + 2 * inner ℝ u₀ v₀ * s * (t - 1) := by
      have : a₀ + s • u₀ + t • v₀ - (a₀ + v₀) = s • u₀ + (t - 1) • v₀ := by
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this, hnorm]
    have hd_d : ‖(a₀ + s • u₀ + t • v₀) - (a₀ + u₀ + v₀)‖ ^ 2 =
        (s - 1) ^ 2 + (t - 1) ^ 2 + 2 * inner ℝ u₀ v₀ * (s - 1) * (t - 1) := by
      have : a₀ + s • u₀ + t • v₀ - (a₀ + u₀ + v₀) = (s - 1) • u₀ + (t - 1) • v₀ := by
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this, hnorm]
    by_cases hst : s + t ≤ 1
    · by_contra hall; push Not at hall
      have havg : (1 - s - t) * ‖(a₀ + s • u₀ + t • v₀) - a₀‖ ^ 2 +
          s * ‖(a₀ + s • u₀ + t • v₀) - (a₀ + u₀)‖ ^ 2 +
          t * ‖(a₀ + s • u₀ + t • v₀) - (a₀ + v₀)‖ ^ 2 =
          (s + t) - s ^ 2 - t ^ 2 - 2 * inner ℝ u₀ v₀ * s * t := by rw [hd_a, hd_b, hd_c]; ring
      have h1 : 1 - s - t ≤ (1 - s - t) * ‖(a₀ + s • u₀ + t • v₀) - a₀‖ ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hall.1 (by linarith : 0 ≤ 1 - s - t)
      have h2 : s ≤ s * ‖(a₀ + s • u₀ + t • v₀) - (a₀ + u₀)‖ ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hall.2.1 hs0
      have h3 : t ≤ t * ‖(a₀ + s • u₀ + t • v₀) - (a₀ + v₀)‖ ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hall.2.2.1 ht0
      have hprod : 0 ≤ inner ℝ u₀ v₀ * (s * t) := mul_nonneg hnn (mul_nonneg hs0 ht0)
      have hsq1 : 0 ≤ (1 - s - t) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (s - t) ^ 2 := sq_nonneg _
      have hid : (s + t) - s ^ 2 - t ^ 2 - 2 * inner ℝ u₀ v₀ * s * t =
          1 / 2 - (1 - s - t) ^ 2 / 2 - (s - t) ^ 2 / 2 - 2 * (inner ℝ u₀ v₀ * (s * t)) := by ring
      linarith
    · push Not at hst
      by_contra hall; push Not at hall
      let s' := 1 - s; let t' := 1 - t
      have hs'0 : 0 ≤ s' := by dsimp only [s']; linarith
      have ht'0 : 0 ≤ t' := by dsimp only [t']; linarith
      have hst' : 0 ≤ 1 - s' - t' := by dsimp only [s', t']; linarith
      have havg : (1 - s' - t') * ‖(a₀ + s • u₀ + t • v₀) - (a₀ + u₀ + v₀)‖ ^ 2 +
          s' * ‖(a₀ + s • u₀ + t • v₀) - (a₀ + v₀)‖ ^ 2 +
          t' * ‖(a₀ + s • u₀ + t • v₀) - (a₀ + u₀)‖ ^ 2 =
          (s' + t') - s' ^ 2 - t' ^ 2 - 2 * inner ℝ u₀ v₀ * s' * t' := by
        rw [hd_d, hd_c, hd_b]; dsimp only [s', t']; ring
      have h1 : 1 - s' - t' ≤ (1 - s' - t') * ‖(a₀ + s • u₀ + t • v₀) - (a₀ + u₀ + v₀)‖ ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hall.2.2.2 hst'
      have h2 : s' ≤ s' * ‖(a₀ + s • u₀ + t • v₀) - (a₀ + v₀)‖ ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hall.2.2.1 hs'0
      have h3 : t' ≤ t' * ‖(a₀ + s • u₀ + t • v₀) - (a₀ + u₀)‖ ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hall.2.1 ht'0
      have hprod : 0 ≤ inner ℝ u₀ v₀ * (s' * t') := mul_nonneg hnn (mul_nonneg hs'0 ht'0)
      have hsq1 : 0 ≤ (1 - s' - t') ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (s' - t') ^ 2 := sq_nonneg _
      have hid : (s' + t') - s' ^ 2 - t' ^ 2 - 2 * inner ℝ u₀ v₀ * s' * t' =
          1 / 2 - (1 - s' - t') ^ 2 / 2 - (s' - t') ^ 2 / 2 - 2 * (inner ℝ u₀ v₀ * (s' * t')) := by ring
      linarith
  obtain ⟨s, hs, t, ht, rfl⟩ := hx
  have hsq_to_dist : ∀ p q : ℝ², ‖p - q‖ ^ 2 < 1 → dist p q < 1 := by
    intro p q h; rw [dist_eq_norm]; nlinarith [norm_nonneg (p - q)]
  rcases le_or_gt 0 (inner ℝ u v) with hnn | hneg
  · rcases hacute a u v s t hu hv hnn hs.1 hs.2 ht.1 ht.2 with h | h | h | h
    · exact Or.inl (hsq_to_dist _ _ h)
    · exact Or.inr (Or.inl (hsq_to_dist _ _ h))
    · exact Or.inr (Or.inr (Or.inl (hsq_to_dist _ _ h)))
    · exact Or.inr (Or.inr (Or.inr (hsq_to_dist _ _ h)))
  · have hnn' : 0 ≤ inner ℝ (-u) v := by rw [inner_neg_left]; linarith
    have heq_x : (a + u) + (1 - s) • (-u) + t • v = a + s • u + t • v := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
    have heq_b : (a + u) + (-u) = a := by abel
    have heq_c : (a + u) + v = a + u + v := by abel
    have heq_d : (a + u) + (-u) + v = a + v := by abel
    rcases hacute (a + u) (-u) v (1 - s) t (by rw [norm_neg]; exact hu) hv hnn'
        (by linarith [hs.2]) (by linarith [hs.1]) ht.1 ht.2 with h | h | h | h
    · rw [heq_x] at h; exact Or.inr (Or.inl (hsq_to_dist _ _ h))
    · rw [heq_x, heq_b] at h; exact Or.inl (hsq_to_dist _ _ h)
    · rw [heq_x, heq_c] at h; exact Or.inr (Or.inr (Or.inr (hsq_to_dist _ _ h)))
    · rw [heq_x, heq_d] at h; exact Or.inr (Or.inr (Or.inl (hsq_to_dist _ _ h)))

private lemma unit_segment_share_endpoint_eq {p q r y : ℝ²}
    (hpq : dist p q = 1) (hpr : dist p r = 1)
    (hy_open : y ∈ openSegment ℝ p q) (hy_seg : y ∈ segment ℝ p r) : q = r := by
  obtain ⟨a₁, b₁, _, hb₁, hab₁, hy₁⟩ := hy_open
  obtain ⟨a₂, b₂, _, hb₂, hab₂, hy₂⟩ := hy_seg
  have h1 : y - p = b₁ • (q - p) := by
    rw [← hy₁]; ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (p i) * hab₁
  have h2 : y - p = b₂ • (r - p) := by
    rw [← hy₂]; ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (p i) * hab₂
  have hnorm1 : ‖y - p‖ = b₁ := by
    rw [h1, norm_smul, Real.norm_of_nonneg hb₁.le, ← dist_eq_norm, dist_comm, hpq, mul_one]
  have hnorm2 : ‖y - p‖ = b₂ := by
    rw [h2, norm_smul, Real.norm_of_nonneg hb₂, ← dist_eq_norm, dist_comm, hpr, mul_one]
  have hb_eq : b₁ = b₂ := hnorm1.symm.trans hnorm2
  have hsmul : b₁ • (q - p) = b₁ • (r - p) := by rw [← h1, h2, hb_eq]
  have hdiff : q - p = r - p := smul_right_injective ℝ² hb₁.ne' hsmul
  ext i; have hi := congrArg (fun z : ℝ² => z i) hdiff; simp only [PiLp.sub_apply] at hi; linarith

private lemma unit_segment_disjoint_openRhombus {X : Finset ℝ²}
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (hnotri : ¬ ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, Erdos99.FormsEquilateralTriangle a b c)
    {a b c d p q : ℝ²}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : dist a b = 1) (hcd : dist c d = 1)
    (hac : dist a c = 1) (hbd : dist b d = 1)
    (had : a ≠ d) (hbc : b ≠ c)
    (hp : p ∈ X) (hq : q ∈ X) (hpq : dist p q = 1) :
    Disjoint (segment ℝ p q) (openRhombus a (b - a) (c - a)) := by
  obtain ⟨hsum, _, _, _⟩ := rhombus_identities hab hcd hac hbd had hbc
  obtain ⟨hdad, hdbc, hin⟩ := rhombus_diags_and_inner hsep hnotri ha hb hc hd hab hcd hac hbd had hbc
  let u := b - a; let v := c - a
  have hu : ‖u‖ = 1 := by dsimp only [u]; rw [← dist_eq_norm, dist_comm, hab]
  have hv : ‖v‖ = 1 := by dsimp only [v]; rw [← dist_eq_norm, dist_comm, hac]
  have hbu : a + u = b := by dsimp only [u]; abel
  have hcv : a + v = c := by dsimp only [v]; abel
  have hduv : a + u + v = d := by
    ext i; have hi := congrArg (fun z : ℝ² => z i) hsum
    simp only [u, v, PiLp.add_apply, PiLp.sub_apply] at hi ⊢; linarith
  have hdet_ne : det2 u v ≠ 0 := by
    have hlag : inner ℝ u v ^ 2 + det2 u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [inner_eq_coords, norm_sq_eq_coords, norm_sq_eq_coords, det2]; ring
    rw [hu, hv] at hlag; rw [abs_lt] at hin; intro h0; rw [h0] at hlag; nlinarith
  have hdet_ne' : u 0 * v 1 - u 1 * v 0 ≠ 0 := hdet_ne
  let coordS : ℝ² → ℝ := fun x => det2 (x - a) v / det2 u v
  let coordT : ℝ² → ℝ := fun x => det2 u (x - a) / det2 u v
  have hdecomp : ∀ x : ℝ², x = a + coordS x • u + coordT x • v := by
    intro x; ext i; fin_cases i
    · apply mul_right_cancel₀ hdet_ne'
      change x 0 * (u 0 * v 1 - u 1 * v 0) =
        (a 0 + ((x 0 - a 0) * v 1 - (x 1 - a 1) * v 0) / (u 0 * v 1 - u 1 * v 0) * u 0 +
          (u 0 * (x 1 - a 1) - u 1 * (x 0 - a 0)) / (u 0 * v 1 - u 1 * v 0) * v 0) *
        (u 0 * v 1 - u 1 * v 0)
      have h1 : ((x 0 - a 0) * v 1 - (x 1 - a 1) * v 0) / (u 0 * v 1 - u 1 * v 0) *
          (u 0 * v 1 - u 1 * v 0) = (x 0 - a 0) * v 1 - (x 1 - a 1) * v 0 := div_mul_cancel₀ _ hdet_ne'
      have h2 : (u 0 * (x 1 - a 1) - u 1 * (x 0 - a 0)) / (u 0 * v 1 - u 1 * v 0) *
          (u 0 * v 1 - u 1 * v 0) = u 0 * (x 1 - a 1) - u 1 * (x 0 - a 0) := div_mul_cancel₀ _ hdet_ne'
      linear_combination -u 0 * h1 - v 0 * h2
    · apply mul_right_cancel₀ hdet_ne'
      change x 1 * (u 0 * v 1 - u 1 * v 0) =
        (a 1 + ((x 0 - a 0) * v 1 - (x 1 - a 1) * v 0) / (u 0 * v 1 - u 1 * v 0) * u 1 +
          (u 0 * (x 1 - a 1) - u 1 * (x 0 - a 0)) / (u 0 * v 1 - u 1 * v 0) * v 1) *
        (u 0 * v 1 - u 1 * v 0)
      have h1 : ((x 0 - a 0) * v 1 - (x 1 - a 1) * v 0) / (u 0 * v 1 - u 1 * v 0) *
          (u 0 * v 1 - u 1 * v 0) = (x 0 - a 0) * v 1 - (x 1 - a 1) * v 0 := div_mul_cancel₀ _ hdet_ne'
      have h2 : (u 0 * (x 1 - a 1) - u 1 * (x 0 - a 0)) / (u 0 * v 1 - u 1 * v 0) *
          (u 0 * v 1 - u 1 * v 0) = u 0 * (x 1 - a 1) - u 1 * (x 0 - a 0) := div_mul_cancel₀ _ hdet_ne'
      linear_combination -u 1 * h1 - v 1 * h2
  have hcoord_uniq : ∀ (s t : ℝ),
      coordS (a + s • u + t • v) = s ∧ coordT (a + s • u + t • v) = t := by
    intro s t; constructor
    · dsimp only [coordS, det2]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [div_eq_iff hdet_ne']; ring
    · dsimp only [coordT, det2]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [div_eq_iff hdet_ne']; ring
  have hmem_open : ∀ x : ℝ², x ∈ openRhombus a u v ↔
      coordS x ∈ Set.Ioo (0 : ℝ) 1 ∧ coordT x ∈ Set.Ioo (0 : ℝ) 1 := by
    intro x; constructor
    · rintro ⟨s, hs, t, ht, rfl⟩; rw [(hcoord_uniq s t).1, (hcoord_uniq s t).2]; exact ⟨hs, ht⟩
    · rintro ⟨hs, ht⟩; exact ⟨coordS x, hs, coordT x, ht, hdecomp x⟩
  have hX_in_closed : ∀ w ∈ X, w ∈ closedRhombus a u v →
      w = a ∨ w = b ∨ w = c ∨ w = d := by
    intro w hw hwc
    rcases closedRhombus_exists_vertex_dist_lt_one hu hv hwc with h | h | h | h
    · left; by_contra hne; linarith [hsep w hw a ha hne]
    · right; left; rw [hbu] at h; by_contra hne; linarith [hsep w hw b hb hne]
    · right; right; left; rw [hcv] at h; by_contra hne; linarith [hsep w hw c hc hne]
    · right; right; right; rw [hduv] at h; by_contra hne; linarith [hsep w hw d hd hne]
  have hdisj_ab : Disjoint (segment ℝ a b) (openRhombus a u v) := by
    rw [Set.disjoint_left]; rintro z ⟨α, β, _, _, hαβ, rfl⟩ hz2
    have heq : α • a + β • b = a + β • u + (0 : ℝ) • v := by
      ext i; simp only [u, v, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (a i) * hαβ
    rw [heq, hmem_open, (hcoord_uniq β 0).2] at hz2; exact lt_irrefl _ hz2.2.1
  have hdisj_ac : Disjoint (segment ℝ a c) (openRhombus a u v) := by
    rw [Set.disjoint_left]; rintro z ⟨α, β, _, _, hαβ, rfl⟩ hz2
    have heq : α • a + β • c = a + (0 : ℝ) • u + β • v := by
      ext i; simp only [u, v, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (a i) * hαβ
    rw [heq, hmem_open, (hcoord_uniq 0 β).1] at hz2; exact lt_irrefl _ hz2.1.1
  have hdisj_bd : Disjoint (segment ℝ b d) (openRhombus a u v) := by
    rw [Set.disjoint_left]; rintro z ⟨α, β, _, _, hαβ, rfl⟩ hz2
    have heq : α • b + β • d = a + (1 : ℝ) • u + β • v := by
      rw [← hbu, ← hduv]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (a i + u i) * hαβ
    rw [heq, hmem_open, (hcoord_uniq 1 β).1] at hz2; exact lt_irrefl _ hz2.1.2
  have hdisj_cd : Disjoint (segment ℝ c d) (openRhombus a u v) := by
    rw [Set.disjoint_left]; rintro z ⟨α, β, _, _, hαβ, rfl⟩ hz2
    have heq : α • c + β • d = a + β • u + (1 : ℝ) • v := by
      rw [← hcv, ← hduv]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (a i + v i) * hαβ
    rw [heq, hmem_open, (hcoord_uniq β 1).2] at hz2; exact lt_irrefl _ hz2.2.2
  have hno_bdy_hit : ∀ y ∈ segment ℝ p q, y ∈ openRhombus a u v →
      ∀ w ∈ openSegment ℝ p q, ∀ v₁ v₂ : ℝ²,
        v₁ ∈ X → v₂ ∈ X → dist v₁ v₂ = 1 →
        Disjoint (segment ℝ v₁ v₂) (openRhombus a u v) →
        w ∈ segment ℝ v₁ v₂ → False := by
    intro y hy_seg hy_open w hw_open v₁ v₂ hv₁ hv₂ hv12 hdisj_side hw_side
    by_cases hp1 : p = v₁
    · have hq2 : q = v₂ := unit_segment_share_endpoint_eq (hp1 ▸ hpq) hv12 (hp1 ▸ hw_open) hw_side
      exact Set.disjoint_left.mp hdisj_side (hp1 ▸ hq2 ▸ hy_seg) hy_open
    · by_cases hp2 : p = v₂
      · have hq1 : q = v₁ := unit_segment_share_endpoint_eq (hp2 ▸ hpq) (by rwa [dist_comm])
          (hp2 ▸ hw_open) (by rwa [segment_symm])
        exact Set.disjoint_left.mp hdisj_side (by rw [segment_symm]; exact hp2 ▸ hq1 ▸ hy_seg) hy_open
      · by_cases hq1 : q = v₁
        · have hp2' : p = v₂ := unit_segment_share_endpoint_eq (by rw [dist_comm]; exact hq1 ▸ hpq)
            hv12 (by rw [openSegment_symm]; exact hq1 ▸ hw_open) hw_side
          exact Set.disjoint_left.mp hdisj_side (by rw [segment_symm]; exact hp2' ▸ hq1 ▸ hy_seg) hy_open
        · by_cases hq2 : q = v₂
          · have hp1' : p = v₁ := unit_segment_share_endpoint_eq (by rw [dist_comm]; exact hq2 ▸ hpq)
              (by rwa [dist_comm]) (by rw [openSegment_symm]; exact hq2 ▸ hw_open) (by rwa [segment_symm])
            exact Set.disjoint_left.mp hdisj_side (hp1' ▸ hq2 ▸ hy_seg) hy_open
          · have hdisj := OMA.R_Erdos99_erdos_99_R2.unit_segments_disjoint X hsep hnotri
              hp hq hv₁ hv₂ hpq hv12 hp1 hp2 hq1 hq2
            exact Set.disjoint_left.mp hdisj (openSegment_subset_segment ℝ p q hw_open) hw_side
  rw [Set.disjoint_left]; intro y hy_seg hy_open
  by_cases hboth : p ∈ closedRhombus a u v ∧ q ∈ closedRhombus a u v
  · have hp4 := hX_in_closed p hp hboth.1
    have hq4 := hX_in_closed q hq hboth.2
    have hpq_ne : p ≠ q := fun h => by rw [h, dist_self] at hpq; norm_num at hpq
    have hside : (p = a ∧ q = b) ∨ (p = b ∧ q = a) ∨ (p = a ∧ q = c) ∨ (p = c ∧ q = a) ∨
        (p = b ∧ q = d) ∨ (p = d ∧ q = b) ∨ (p = c ∧ q = d) ∨ (p = d ∧ q = c) := by
      rcases hp4 with rfl | rfl | rfl | rfl <;> rcases hq4 with rfl | rfl | rfl | rfl
      · exact (hpq_ne rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · linarith
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact (hpq_ne rfl).elim
      · linarith
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · rw [dist_comm] at hpq; linarith
      · exact (hpq_ne rfl).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
      · rw [dist_comm] at hpq; linarith
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))
      · exact (hpq_ne rfl).elim
    rcases hside with ⟨hp', hq'⟩ | ⟨hp', hq'⟩ | ⟨hp', hq'⟩ | ⟨hp', hq'⟩ |
        ⟨hp', hq'⟩ | ⟨hp', hq'⟩ | ⟨hp', hq'⟩ | ⟨hp', hq'⟩
    · exact Set.disjoint_left.mp hdisj_ab (hp' ▸ hq' ▸ hy_seg) hy_open
    · exact Set.disjoint_left.mp hdisj_ab (by rw [segment_symm]; exact hp' ▸ hq' ▸ hy_seg) hy_open
    · exact Set.disjoint_left.mp hdisj_ac (hp' ▸ hq' ▸ hy_seg) hy_open
    · exact Set.disjoint_left.mp hdisj_ac (by rw [segment_symm]; exact hp' ▸ hq' ▸ hy_seg) hy_open
    · exact Set.disjoint_left.mp hdisj_bd (hp' ▸ hq' ▸ hy_seg) hy_open
    · exact Set.disjoint_left.mp hdisj_bd (by rw [segment_symm]; exact hp' ▸ hq' ▸ hy_seg) hy_open
    · exact Set.disjoint_left.mp hdisj_cd (hp' ▸ hq' ▸ hy_seg) hy_open
    · exact Set.disjoint_left.mp hdisj_cd (by rw [segment_symm]; exact hp' ▸ hq' ▸ hy_seg) hy_open
  · have hex_bdy : ∀ (p₀ q₀ : ℝ²), p₀ ∉ closedRhombus a u v → y ∈ segment ℝ p₀ q₀ →
        ∃ w ∈ openSegment ℝ p₀ q₀,
          w ∈ segment ℝ a b ∨ w ∈ segment ℝ a c ∨ w ∈ segment ℝ b d ∨ w ∈ segment ℝ c d := by
      intro p₀ q₀ hp₀_out hy_pq₀
      obtain ⟨α, β, _, hβ0, hαβ, hy_eq⟩ := hy_pq₀
      let g : ℝ → ℝ² := fun r => (1 - r) • p₀ + r • q₀
      have hg_cont : Continuous g := by fun_prop
      have hβ_pos : 0 < β := by
        rcases eq_or_lt_of_le hβ0 with rfl | hpos
        · exfalso
          have hα1 : α = 1 := by linarith
          rw [hα1, one_smul, zero_smul, add_zero] at hy_eq; subst hy_eq
          obtain ⟨s, hs, t, ht, h⟩ := hy_open
          exact hp₀_out ⟨s, ⟨hs.1.le, hs.2.le⟩, t, ⟨ht.1.le, ht.2.le⟩, h⟩
        · exact hpos
      have hβ_le1 : β ≤ 1 := by linarith
      have hgβ : g β = y := by dsimp only [g]; rw [show 1 - β = α by linarith, hy_eq]
      let I : Set ℝ := { r | r ∈ Set.Icc (0 : ℝ) β ∧ g r ∈ closedRhombus a u v }
      have hI_closed : IsClosed I := isClosed_Icc.inter ((closedRhombus_isClosed a u v).preimage hg_cont)
      have hI_ne : I.Nonempty := by
        refine ⟨β, ⟨hβ_pos.le, le_rfl⟩, ?_⟩; rw [hgβ]
        obtain ⟨s, hs, t, ht, h⟩ := hy_open
        exact ⟨s, ⟨hs.1.le, hs.2.le⟩, t, ⟨ht.1.le, ht.2.le⟩, h⟩
      have hI_bdd : BddBelow I := ⟨0, fun r hr => hr.1.1⟩
      let r₁ := sInf I
      have hr₁_mem : r₁ ∈ I := hI_closed.csInf_mem hI_ne hI_bdd
      have hr₁_pos : 0 < r₁ := by
        rcases eq_or_lt_of_le hr₁_mem.1.1 with h0 | hpos
        · exfalso; have hg0 : g 0 = p₀ := by simp [g]
          have := hr₁_mem.2; rw [← h0, hg0] at this; exact hp₀_out this
        · exact hpos
      have hr₁_not_open : g r₁ ∉ openRhombus a u v := by
        intro hopen_r1
        have hopen_pre : IsOpen (g ⁻¹' openRhombus a u v) :=
          (openRhombus_isOpen a u v hdet_ne).preimage hg_cont
        obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen_pre r₁ hopen_r1
        let r' := max (r₁ / 2) (r₁ - ε / 2)
        have hr'_lt : r' < r₁ := max_lt (by linarith) (by linarith)
        have hr'_pos : 0 ≤ r' := le_trans (by linarith) (le_max_left _ _)
        have hr'_leβ : r' ≤ β := le_trans hr'_lt.le hr₁_mem.1.2
        have hr'_dist : dist r' r₁ < ε := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr'_lt)]
          have : r₁ - ε / 2 ≤ r' := le_max_right _ _; linarith
        have hr'_open : g r' ∈ openRhombus a u v := hball hr'_dist
        have hr'_I : r' ∈ I := by
          refine ⟨⟨hr'_pos, hr'_leβ⟩, ?_⟩
          obtain ⟨s, hs, t, ht, h⟩ := hr'_open
          exact ⟨s, ⟨hs.1.le, hs.2.le⟩, t, ⟨ht.1.le, ht.2.le⟩, h⟩
        exact not_lt_of_ge (csInf_le hI_bdd hr'_I) hr'_lt
      have hr₁_ltβ : r₁ < β := by
        rcases eq_or_lt_of_le hr₁_mem.1.2 with hEq | hlt
        · exfalso; rw [hEq, hgβ] at hr₁_not_open; exact hr₁_not_open hy_open
        · exact hlt
      have hr₁_lt1 : r₁ < 1 := lt_of_lt_of_le hr₁_ltβ hβ_le1
      refine ⟨g r₁, ⟨1 - r₁, r₁, by linarith, hr₁_pos, by ring, rfl⟩, ?_⟩
      obtain ⟨s, hs, t, ht, hg_eq⟩ := hr₁_mem.2
      have hnot_both : ¬ (s ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∈ Set.Ioo (0 : ℝ) 1) :=
        fun ⟨hso, hto⟩ => hr₁_not_open ⟨s, hso, t, hto, hg_eq⟩
      have hcases : s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1 := by
        by_contra h; push Not at h
        exact hnot_both ⟨⟨lt_of_le_of_ne hs.1 (Ne.symm h.1), lt_of_le_of_ne hs.2 h.2.1⟩,
          ⟨lt_of_le_of_ne ht.1 (Ne.symm h.2.2.1), lt_of_le_of_ne ht.2 h.2.2.2⟩⟩
      rcases hcases with rfl | rfl | rfl | rfl
      · right; left; refine ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, ?_⟩
        rw [hg_eq, zero_smul, add_zero, ← hcv]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · right; right; left; refine ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, ?_⟩
        rw [hg_eq, one_smul, ← hbu, ← hduv]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · left; refine ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, ?_⟩
        rw [hg_eq, zero_smul, add_zero, ← hbu]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · right; right; right; refine ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, ?_⟩
        rw [hg_eq, one_smul, ← hcv, ← hduv]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    by_cases hp_out : p ∉ closedRhombus a u v
    · obtain ⟨w, hw_open, hw_bdy⟩ := hex_bdy p q hp_out hy_seg
      rcases hw_bdy with h | h | h | h
      · exact hno_bdy_hit y hy_seg hy_open w hw_open a b ha hb hab hdisj_ab h
      · exact hno_bdy_hit y hy_seg hy_open w hw_open a c ha hc hac hdisj_ac h
      · exact hno_bdy_hit y hy_seg hy_open w hw_open b d hb hd hbd hdisj_bd h
      · exact hno_bdy_hit y hy_seg hy_open w hw_open c d hc hd hcd hdisj_cd h
    · push Not at hp_out
      have hq_out : q ∉ closedRhombus a u v := fun hq_in => hboth ⟨hp_out, hq_in⟩
      obtain ⟨w, hw_open, hw_bdy⟩ := hex_bdy q p hq_out (by rwa [segment_symm])
      rw [openSegment_symm] at hw_open
      rcases hw_bdy with h | h | h | h
      · exact hno_bdy_hit y hy_seg hy_open w hw_open a b ha hb hab hdisj_ab h
      · exact hno_bdy_hit y hy_seg hy_open w hw_open a c ha hc hac hdisj_ac h
      · exact hno_bdy_hit y hy_seg hy_open w hw_open b d hb hd hbd hdisj_bd h
      · exact hno_bdy_hit y hy_seg hy_open w hw_open c d hc hd hcd hdisj_cd h

private lemma det2_rotCW (u : ℝ²) (θ : ℝ) : det2 u (rotCW u θ) = -(‖u‖ ^ 2 * Real.sin θ) := by
  rw [norm_sq_eq_coords]; dsimp only [det2, rotCW]
  change u 0 * (-Real.sin θ * u 0 + Real.cos θ * u 1) -
    u 1 * (Real.cos θ * u 0 + Real.sin θ * u 1) = -((u 0 ^ 2 + u 1 ^ 2) * Real.sin θ)
  ring

private lemma cwAngle_lt_pi_pos_comb {u v w : ℝ²} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hdet : det2 u v < 0) (hlt : cwAngle u w < cwAngle u v) :
    ∃ α : ℝ, 0 < α ∧ ∃ β : ℝ, 0 < β ∧ w = α • u + β • v := by
  have hdet_ne : det2 u v ≠ 0 := hdet.ne
  have hdet_neg_of_lt_pi : ∀ (a b : ℝ²), a ≠ 0 → b ≠ 0 → cwAngle a b < Real.pi → det2 a b < 0 := by
    intro a b ha hb hlt_pi
    have hb_eq := eq_smul_rotCW_cwAngle ha hb
    have hsin : 0 < Real.sin (cwAngle a b) := Real.sin_pos_of_pos_of_lt_pi (cwAngle_mem_Ioc a b).1 hlt_pi
    have hdet_eq : det2 a b = (‖b‖ / ‖a‖) * det2 a (rotCW a (cwAngle a b)) := by
      conv_lhs => rw [hb_eq]
      dsimp only [det2]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [hdet_eq, det2_rotCW]
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
    have h1 : 0 < ‖a‖ ^ 2 * Real.sin (cwAngle a b) := mul_pos (sq_pos_of_pos ha_pos) hsin
    have h2 : 0 < ‖b‖ / ‖a‖ := div_pos hb_pos ha_pos
    nlinarith
  have huv_lt_pi : cwAngle u v < Real.pi := by
    by_contra hge; push Not at hge
    have hv_eq := eq_smul_rotCW_cwAngle hu hv
    have hdet_eq : det2 u v = (‖v‖ / ‖u‖) * (-(‖u‖ ^ 2 * Real.sin (cwAngle u v))) := by
      rw [← det2_rotCW]
      conv_lhs => rw [hv_eq]
      dsimp only [det2]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    have hsin_le : Real.sin (cwAngle u v) ≤ 0 := by
      have hle2 := (cwAngle_mem_Ioc u v).2
      have h1 : Real.sin (cwAngle u v) = -Real.sin (cwAngle u v - Real.pi) := by
        rw [Real.sin_sub_pi, neg_neg]
      rw [h1]
      exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hnn : 0 ≤ -(‖u‖ ^ 2 * Real.sin (cwAngle u v)) := by nlinarith [sq_nonneg ‖u‖]
    have : 0 ≤ det2 u v := by rw [hdet_eq]; exact mul_nonneg (div_nonneg hv_pos.le hu_pos.le) hnn
    linarith
  have huw_lt_pi : cwAngle u w < Real.pi := lt_trans hlt huv_lt_pi
  have hwv_lt_pi : cwAngle w v < Real.pi := by
    have hadd := cwAngle_add hu hw hv
    by_cases hsum : cwAngle u w + cwAngle w v ≤ 2 * Real.pi
    · linarith [hadd.1 hsum, (cwAngle_mem_Ioc u w).1]
    · push Not at hsum
      have heq := hadd.2 hsum
      have hle2 := (cwAngle_mem_Ioc w v).2
      linarith
  have hdet_uw : det2 u w < 0 := hdet_neg_of_lt_pi u w hu hw huw_lt_pi
  have hdet_wv : det2 w v < 0 := hdet_neg_of_lt_pi w v hw hv hwv_lt_pi
  let α := det2 w v / det2 u v
  let β := det2 u w / det2 u v
  refine ⟨α, div_pos_of_neg_of_neg hdet_wv hdet, β, div_pos_of_neg_of_neg hdet_uw hdet, ?_⟩
  ext i; fin_cases i
  · apply mul_right_cancel₀ hdet_ne
    change w 0 * (u 0 * v 1 - u 1 * v 0) = (α * u 0 + β * v 0) * (u 0 * v 1 - u 1 * v 0)
    have h1 : α * (u 0 * v 1 - u 1 * v 0) = w 0 * v 1 - w 1 * v 0 := div_mul_cancel₀ _ hdet_ne
    have h2 : β * (u 0 * v 1 - u 1 * v 0) = u 0 * w 1 - u 1 * w 0 := div_mul_cancel₀ _ hdet_ne
    linear_combination -u 0 * h1 - v 0 * h2
  · apply mul_right_cancel₀ hdet_ne
    change w 1 * (u 0 * v 1 - u 1 * v 0) = (α * u 1 + β * v 1) * (u 0 * v 1 - u 1 * v 0)
    have h1 : α * (u 0 * v 1 - u 1 * v 0) = w 0 * v 1 - w 1 * v 0 := div_mul_cancel₀ _ hdet_ne
    have h2 : β * (u 0 * v 1 - u 1 * v 0) = u 0 * w 1 - u 1 * w 0 := div_mul_cancel₀ _ hdet_ne
    linear_combination -u 1 * h1 - v 1 * h2

private lemma edgeAngle_orth_pos {a b z : ℝ²}
    (ha : a - z ≠ 0) (horth : inner ℝ (a - z) (b - z) = 0) (hdet : 0 < det2 (a - z) (b - z)) :
    edgeAngle a b z = Real.pi / 2 := by
  have hp_pos : 0 < ‖a - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hca : toC a - toC z ≠ 0 := by rw [← toC_sub]; exact toC_ne_zero ha
  let c : ℝ := det2 (a - z) (b - z) / ‖a - z‖ ^ 2
  have hc_pos : 0 < c := div_pos hdet hp_pos
  have hdiv : (toC b - toC z) / (toC a - toC z) = (c : ℂ) * Complex.I := by
    rw [div_eq_iff hca, ← toC_sub, ← toC_sub]
    rw [inner_eq_coords] at horth
    have hnsq : ‖a - z‖ ^ 2 = (a - z) 0 ^ 2 + (a - z) 1 ^ 2 := norm_sq_eq_coords (a - z)
    apply Complex.ext
    · simp only [toC, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, zero_mul, zero_sub]
      apply mul_right_cancel₀ hp_pos.ne'
      have h1 : c * ‖a - z‖ ^ 2 = det2 (a - z) (b - z) := div_mul_cancel₀ _ hp_pos.ne'
      dsimp only [det2] at h1
      linear_combination (a - z) 1 * h1 + (b - z) 0 * hnsq + (a - z) 0 * horth
    · simp only [toC, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, zero_mul, zero_add]
      apply mul_right_cancel₀ hp_pos.ne'
      have h1 : c * ‖a - z‖ ^ 2 = det2 (a - z) (b - z) := div_mul_cancel₀ _ hp_pos.ne'
      dsimp only [det2] at h1
      linear_combination -(a - z) 0 * h1 + (b - z) 1 * hnsq + (a - z) 1 * horth
  dsimp only [edgeAngle]
  rw [hdiv, Complex.arg_real_mul Complex.I hc_pos, Complex.arg_I]

/-- Every CCW rhombus in `(X, E)` forms a bounded 4-sided face of `G_X` with `wind = 1` at its
center and `zLeft` inside its open rhombus. -/
private lemma ccw_rhombus_face {X : Finset ℝ²}
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (hnotri : ¬ ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, Erdos99.FormsEquilateralTriangle a b c)
    (G : PlaneGraph) (_hGV : G.V = X)
    (hGE : G.E = (X ×ˢ X).filter fun p => dist p.1 p.2 = 1)
    {a b c d : ℝ²} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : dist a b = 1) (hcd : dist c d = 1) (hac : dist a c = 1) (hbd : dist b d = 1)
    (had : a ≠ d) (hbc : b ≠ c) (hdet : 0 < det2 (b - a) (c - a)) :
    let O : Finset (ℝ² × ℝ²) := {(a, b), (b, d), (d, c), (c, a)}
    let z := midpoint ℝ a d
    O ∈ G.faces ∧ O.card = 4 ∧
    (∀ f ∈ G.E, Disjoint (segment ℝ f.1 f.2) (openRhombus a (b - a) (c - a))) ∧
    z ∈ openRhombus a (b - a) (c - a) ∧
    wind O z = 1 ∧
    (∀ O' ∈ G.faces, ∀ᶠ ε in 𝓝[>] (0 : ℝ), wind O' (zLeft (a, b) ε) = wind O' z) := by
  intro O z
  obtain ⟨hsum, hba_dc, hca_db, hmid_eq⟩ := rhombus_identities hab hcd hac hbd had hbc
  obtain ⟨hdad, hdbc, _⟩ := rhombus_diags_and_inner hsep hnotri ha hb hc hd hab hcd hac hbd had hbc
  let u := b - a; let v := c - a
  have hmemE : ∀ p q : ℝ², p ∈ X → q ∈ X → dist p q = 1 → (p, q) ∈ G.E := fun p q hp hq hpq => by
    rw [hGE]; exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩
  have habE : (a, b) ∈ G.E := hmemE a b ha hb hab
  have hbdE : (b, d) ∈ G.E := hmemE b d hb hd hbd
  have hdcE : (d, c) ∈ G.E := hmemE d c hd hc (by rwa [dist_comm])
  have hcaE : (c, a) ∈ G.E := hmemE c a hc ha (by rwa [dist_comm])
  have hdisj : ∀ f ∈ G.E, Disjoint (segment ℝ f.1 f.2) (openRhombus a u v) := by
    intro f hf
    rw [hGE] at hf
    obtain ⟨hprod, hfdist⟩ := Finset.mem_filter.mp hf
    obtain ⟨hf1, hf2⟩ := Finset.mem_product.mp hprod
    exact unit_segment_disjoint_openRhombus hsep hnotri ha hb hc hd hab hcd hac hbd had hbc hf1 hf2 hfdist
  -- Helper: turning CW at a corner of the CCW rhombus cannot hit any edge inside openRhombus!
  have hcorner : ∀ (p q r : ℝ²) (hpq : (p, q) ∈ G.E) (hqr : (q, r) ∈ G.E),
      det2 (p - q) (r - q) < 0 →
      (∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → ∃ t : ℝ, 0 < t ∧ t < 1 ∧ q + t • (α • (p - q) + β • (r - q)) ∈ openRhombus a u v) →
      G.nextCW q p = r := by
    intro p q r hpq hqr hdet_c hcone
    refine G.nextCW_unique hpq hqr fun w hw => ?_
    by_contra hlt; push Not at hlt
    have hpq_ne : p - q ≠ 0 := sub_ne_zero.mpr (G.hE_sub _ hpq).2.2
    have hrq_ne : r - q ≠ 0 := sub_ne_zero.mpr (G.hE_sub _ hqr).2.2.symm
    have hwq_ne : w - q ≠ 0 := sub_ne_zero.mpr (G.hE_sub _ hw).2.2.symm
    obtain ⟨α, hα, β, hβ, hw_eq⟩ := cwAngle_lt_pi_pos_comb hpq_ne hrq_ne hwq_ne hdet_c hlt
    obtain ⟨t, ht0, ht1, hmem_open⟩ := hcone α hα β hβ
    have hmem_seg : q + t • (α • (p - q) + β • (r - q)) ∈ segment ℝ q w := by
      rw [← hw_eq]
      refine ⟨1 - t, t, by linarith, ht0.le, by ring, ?_⟩
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    exact Set.disjoint_left.mp (hdisj (q, w) hw) hmem_seg hmem_open
  -- Check all 4 corners!
  have hrho_ab : G.rho (a, b) = (b, d) := by
    dsimp only [PlaneGraph.rho]; rw [if_pos habE]; congr 1
    refine hcorner a b d habE hbdE ?_ ?_
    · have h1 : a - b = -u := by dsimp only [u]; abel
      have h2 : d - b = v := hca_db.symm
      rw [h1, h2]; dsimp only [det2]; simp only [PiLp.neg_apply]; linarith
    · intro α hα β hβ
      let t := min (1 / 2 : ℝ) (min (1 / (2 * α)) (1 / (2 * β)))
      have ht0 : 0 < t := lt_min (by norm_num) (lt_min (div_pos one_pos (by linarith)) (div_pos one_pos (by linarith)))
      have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have htα : t * α ≤ 1 / 2 := by
        have h1 : t ≤ 1 / (2 * α) := le_trans (min_le_right _ _) (min_le_left _ _)
        have h2 := (le_div_iff₀ (by linarith : 0 < 2 * α)).mp h1; linarith
      have htβ : t * β ≤ 1 / 2 := by
        have h1 : t ≤ 1 / (2 * β) := le_trans (min_le_right _ _) (min_le_right _ _)
        have h2 := (le_div_iff₀ (by linarith : 0 < 2 * β)).mp h1; linarith
      refine ⟨t, ht0, ht1, 1 - t * α, ⟨by linarith, by nlinarith⟩, t * β, ⟨by positivity, by linarith⟩, ?_⟩
      have h1 : a - b = -u := by dsimp only [u]; abel
      have h2 : d - b = v := hca_db.symm
      rw [h1, h2]
      ext i; simp only [u, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
  have hrho_bd : G.rho (b, d) = (d, c) := by
    dsimp only [PlaneGraph.rho]; rw [if_pos hbdE]; congr 1
    refine hcorner b d c hbdE hdcE ?_ ?_
    · have h1 : b - d = -v := by ext i; have hi := congrArg (fun p : ℝ² => p i) hca_db; simp only [v, PiLp.sub_apply, PiLp.neg_apply] at hi ⊢; linarith
      have h2 : c - d = -u := by ext i; have hi := congrArg (fun p : ℝ² => p i) hba_dc; simp only [u, PiLp.sub_apply, PiLp.neg_apply] at hi ⊢; linarith
      rw [h1, h2]; dsimp only [det2]; simp only [PiLp.neg_apply]; linarith
    · intro α hα β hβ
      let t := min (1 / 2 : ℝ) (min (1 / (2 * α)) (1 / (2 * β)))
      have ht0 : 0 < t := lt_min (by norm_num) (lt_min (div_pos one_pos (by linarith)) (div_pos one_pos (by linarith)))
      have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have htα : t * α ≤ 1 / 2 := by
        have h1 : t ≤ 1 / (2 * α) := le_trans (min_le_right _ _) (min_le_left _ _)
        have h2 := (le_div_iff₀ (by linarith : 0 < 2 * α)).mp h1; linarith
      have htβ : t * β ≤ 1 / 2 := by
        have h1 : t ≤ 1 / (2 * β) := le_trans (min_le_right _ _) (min_le_right _ _)
        have h2 := (le_div_iff₀ (by linarith : 0 < 2 * β)).mp h1; linarith
      refine ⟨t, ht0, ht1, 1 - t * β, ⟨by linarith, by nlinarith⟩, 1 - t * α, ⟨by linarith, by nlinarith⟩, ?_⟩
      ext i; have hi := congrArg (fun p : ℝ² => p i) hsum
      simp only [u, v, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      linear_combination -(1 - t * α - t * β) * hi
  have hrho_dc : G.rho (d, c) = (c, a) := by
    dsimp only [PlaneGraph.rho]; rw [if_pos hdcE]; congr 1
    refine hcorner d c a hdcE hcaE ?_ ?_
    · have h1 : d - c = u := hba_dc.symm
      have h2 : a - c = -v := by dsimp only [v]; abel
      rw [h1, h2]; dsimp only [det2]; simp only [PiLp.neg_apply]; linarith
    · intro α hα β hβ
      let t := min (1 / 2 : ℝ) (min (1 / (2 * α)) (1 / (2 * β)))
      have ht0 : 0 < t := lt_min (by norm_num) (lt_min (div_pos one_pos (by linarith)) (div_pos one_pos (by linarith)))
      have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have htα : t * α ≤ 1 / 2 := by
        have h1 : t ≤ 1 / (2 * α) := le_trans (min_le_right _ _) (min_le_left _ _)
        have h2 := (le_div_iff₀ (by linarith : 0 < 2 * α)).mp h1; linarith
      have htβ : t * β ≤ 1 / 2 := by
        have h1 : t ≤ 1 / (2 * β) := le_trans (min_le_right _ _) (min_le_right _ _)
        have h2 := (le_div_iff₀ (by linarith : 0 < 2 * β)).mp h1; linarith
      refine ⟨t, ht0, ht1, t * α, ⟨by positivity, by linarith⟩, 1 - t * β, ⟨by linarith, by nlinarith⟩, ?_⟩
      ext i; have hi := congrArg (fun p : ℝ² => p i) hba_dc
      simp only [u, v, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      linear_combination -(t * α) * hi
  have hrho_ca : G.rho (c, a) = (a, b) := by
    dsimp only [PlaneGraph.rho]; rw [if_pos hcaE]; congr 1
    refine hcorner c a b hcaE habE ?_ ?_
    · dsimp only [det2] at hdet ⊢; linarith
    · intro α hα β hβ
      let t := min (1 / 2 : ℝ) (min (1 / (2 * α)) (1 / (2 * β)))
      have ht0 : 0 < t := lt_min (by norm_num) (lt_min (div_pos one_pos (by linarith)) (div_pos one_pos (by linarith)))
      have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have htα : t * α ≤ 1 / 2 := by
        have h1 : t ≤ 1 / (2 * α) := le_trans (min_le_right _ _) (min_le_left _ _)
        have h2 := (le_div_iff₀ (by linarith : 0 < 2 * α)).mp h1; linarith
      have htβ : t * β ≤ 1 / 2 := by
        have h1 : t ≤ 1 / (2 * β) := le_trans (min_le_right _ _) (min_le_right _ _)
        have h2 := (le_div_iff₀ (by linarith : 0 < 2 * β)).mp h1; linarith
      refine ⟨t, ht0, ht1, t * β, ⟨by positivity, by linarith⟩, t * α, ⟨by positivity, by linarith⟩, ?_⟩
      ext i; simp only [u, v, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  -- Hence G.orbit (a, b) = O!
  have hiter4 : G.rho^[4] (a, b) = (a, b) := by
    simp [Function.iterate_succ_apply', hrho_ab, hrho_bd, hrho_dc, hrho_ca]
  have horb_eq : G.orbit (a, b) = O := by
    have hmod : ∀ n : ℕ, G.rho^[n] (a, b) = G.rho^[n % 4] (a, b) := by
      intro n
      have hq : ∀ m : ℕ, G.rho^[m * 4] (a, b) = (a, b) := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, hiter4, ih]
      conv_lhs => rw [← Nat.div_add_mod n 4, add_comm, Function.iterate_add_apply, mul_comm, hq]
    ext f
    simp only [PlaneGraph.orbit, Finset.mem_filter, O, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, n, rfl⟩
      rw [hmod n]
      have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
      interval_cases (n % 4)
      · left; rfl
      · right; left; simp [hrho_ab]
      · right; right; left; simp [Function.iterate_succ_apply', hrho_ab, hrho_bd]
      · right; right; right; simp [Function.iterate_succ_apply', hrho_ab, hrho_bd, hrho_dc]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨habE, 0, rfl⟩
      · exact ⟨hbdE, 1, by simp [hrho_ab]⟩
      · exact ⟨hdcE, 2, by simp [Function.iterate_succ_apply', hrho_ab, hrho_bd]⟩
      · exact ⟨hcaE, 3, by simp [Function.iterate_succ_apply', hrho_ab, hrho_bd, hrho_dc]⟩
  have hO_face : O ∈ G.faces := horb_eq ▸ Finset.mem_image_of_mem _ habE
  -- Distinctness of all 4 edges (since a, b, c, d are pairwise distinct!)
  have hab_ne : a ≠ b := fun h => by rw [h, dist_self] at hab; norm_num at hab
  have hac_ne : a ≠ c := fun h => by rw [h, dist_self] at hac; norm_num at hac
  have hbd_ne : b ≠ d := fun h => by rw [h, dist_self] at hbd; norm_num at hbd
  have hcd_ne : c ≠ d := fun h => by rw [h, dist_self] at hcd; norm_num at hcd
  have hO_card : O.card = 4 := by
    dsimp only [O]
    rw [Finset.card_insert_of_notMem (by simp [hab_ne, had, hac_ne]),
      Finset.card_insert_of_notMem (by simp [hbd_ne, hbc]),
      Finset.card_insert_of_notMem (by simp [hcd_ne.symm]), Finset.card_singleton]
  have hz_eq : z = a + (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v := by
    dsimp only [z]; rw [midpoint_eq_smul_add]
    ext i; have hi := congrArg (fun p : ℝ² => p i) hsum
    simp only [u, v, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv] at hi ⊢
    linarith
  have hz_open : z ∈ openRhombus a u v := ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, hz_eq⟩
  -- Compute wind O z = 1 using edgeAngle_orth_pos!
  have hwind_z : wind O z = 1 := by
    have haz : a - z = (-1 / 2 : ℝ) • (u + v) := by
      rw [hz_eq]; ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hbz : b - z = (1 / 2 : ℝ) • (u - v) := by
      rw [hz_eq]; ext i; simp only [u, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hdz : d - z = (1 / 2 : ℝ) • (u + v) := by
      rw [hz_eq]; ext i; have hi := congrArg (fun p : ℝ² => p i) hsum
      simp only [u, v, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢; linarith
    have hcz : c - z = (-1 / 2 : ℝ) • (u - v) := by
      rw [hz_eq]; ext i; simp only [v, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hu_sq : ‖u‖ ^ 2 = 1 := by dsimp only [u]; rw [← dist_eq_norm, dist_comm, hab]; norm_num
    have hv_sq : ‖v‖ ^ 2 = 1 := by dsimp only [v]; rw [← dist_eq_norm, dist_comm, hac]; norm_num
    have huv_orth : inner ℝ (u + v) (u - v) = 0 := by
      rw [inner_add_left, inner_sub_right u u v, inner_sub_right v u v,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u]
      linarith
    have haz_ne : a - z ≠ 0 := by
      intro h0; have : dist a d = 0 := by
        have h1 : a - d = 2 • (a - z) := by
          dsimp only [z]; rw [midpoint_eq_smul_add]; ext i
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]; ring
        rw [dist_eq_norm, h1, h0, smul_zero, norm_zero]
      linarith
    have hbz_ne : b - z ≠ 0 := by
      intro h0; have : dist b c = 0 := by
        have h1 : b - c = 2 • (b - z) := by
          dsimp only [z]; rw [hmid_eq, midpoint_eq_smul_add]; ext i
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]; ring
        rw [dist_eq_norm, h1, h0, smul_zero, norm_zero]
      linarith
    have hdz_ne : d - z ≠ 0 := by
      intro h0; apply haz_ne; rw [haz]; have : u + v = 0 := by
        rw [hdz] at h0; exact smul_right_injective ℝ² (by norm_num : (1 / 2 : ℝ) ≠ 0) (by simpa using h0)
      rw [this, smul_zero]
    have hcz_ne : c - z ≠ 0 := by
      intro h0; apply hbz_ne; rw [hbz]; have : u - v = 0 := by
        rw [hcz] at h0; exact smul_right_injective ℝ² (by norm_num : (-1 / 2 : ℝ) ≠ 0) (by simpa using h0)
      rw [this, smul_zero]
    have he1 : edgeAngle a b z = Real.pi / 2 := edgeAngle_orth_pos haz_ne
      (by rw [haz, hbz, inner_smul_left, inner_smul_right, huv_orth]; simp)
      (by rw [haz, hbz]; dsimp only [det2] at hdet ⊢; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linarith)
    have he2 : edgeAngle b d z = Real.pi / 2 := edgeAngle_orth_pos hbz_ne
      (by rw [hbz, hdz, inner_smul_left, inner_smul_right, real_inner_comm, huv_orth]; simp)
      (by rw [hbz, hdz]; dsimp only [det2] at hdet ⊢; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linarith)
    have he3 : edgeAngle d c z = Real.pi / 2 := edgeAngle_orth_pos hdz_ne
      (by rw [hdz, hcz, inner_smul_left, inner_smul_right, huv_orth]; simp)
      (by rw [hdz, hcz]; dsimp only [det2] at hdet ⊢; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linarith)
    have he4 : edgeAngle c a z = Real.pi / 2 := edgeAngle_orth_pos hcz_ne
      (by rw [hcz, haz, inner_smul_left, inner_smul_right, real_inner_comm, huv_orth]; simp)
      (by rw [hcz, haz]; dsimp only [det2] at hdet ⊢; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linarith)
    have hsum_w : windSum O z = 2 * Real.pi := by
      dsimp only [windSum, O]
      rw [Finset.sum_insert (by simp [hab_ne, had, hac_ne]),
        Finset.sum_insert (by simp [hbd_ne, hbc]),
        Finset.sum_insert (by simp [hcd_ne.symm]), Finset.sum_singleton]
      dsimp only
      rw [he1, he2, he3, he4]; ring
    dsimp only [wind]
    rw [hsum_w, div_self (by positivity : (2 * Real.pi : ℝ) ≠ 0), round_one]
  -- Connect zLeft (a, b) ε to z inside openRhombus a u v!
  have hzL_open : ∀ᶠ ε in 𝓝[>] (0 : ℝ), zLeft (a, b) ε ∈ openRhombus a u v := by
    let α := det2 (rot90 u) v / det2 u v
    let β := det2 u (rot90 u) / det2 u v
    have hu_norm : ‖u‖ = 1 := by dsimp only [u]; rw [← dist_eq_norm, dist_comm, hab]
    have hdet_rot : det2 u (rot90 u) = 1 := by
      dsimp only [det2]; rw [(rot90_coords u).1, (rot90_coords u).2]
      have := norm_sq_eq_coords u; rw [hu_norm] at this; linarith
    have hβ_pos : 0 < β := by dsimp only [β]; rw [hdet_rot]; exact div_pos one_pos hdet
    have hrot_comb : rot90 u = α • u + β • v := by
      have hdet_ne : det2 u v ≠ 0 := hdet.ne'
      ext i; fin_cases i
      · apply mul_right_cancel₀ hdet_ne
        change rot90 u 0 * (u 0 * v 1 - u 1 * v 0) = (α * u 0 + β * v 0) * (u 0 * v 1 - u 1 * v 0)
        have h1 : α * (u 0 * v 1 - u 1 * v 0) = rot90 u 0 * v 1 - rot90 u 1 * v 0 := div_mul_cancel₀ _ hdet_ne
        have h2 : β * (u 0 * v 1 - u 1 * v 0) = u 0 * rot90 u 1 - u 1 * rot90 u 0 := div_mul_cancel₀ _ hdet_ne
        linear_combination -u 0 * h1 - v 0 * h2
      · apply mul_right_cancel₀ hdet_ne
        change rot90 u 1 * (u 0 * v 1 - u 1 * v 0) = (α * u 1 + β * v 1) * (u 0 * v 1 - u 1 * v 0)
        have h1 : α * (u 0 * v 1 - u 1 * v 0) = rot90 u 0 * v 1 - rot90 u 1 * v 0 := div_mul_cancel₀ _ hdet_ne
        have h2 : β * (u 0 * v 1 - u 1 * v 0) = u 0 * rot90 u 1 - u 1 * rot90 u 0 := div_mul_cancel₀ _ hdet_ne
        linear_combination -u 1 * h1 - v 1 * h2
    let ε₀ := min (1 / (2 * (|α| + 1))) (1 / (2 * β))
    have hε₀_pos : 0 < ε₀ := lt_min (div_pos one_pos (by positivity)) (div_pos one_pos (by positivity))
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hε₀_pos] with ε hε hε_lt
    have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
    have hε1 : ε < 1 / (2 * (|α| + 1)) := lt_of_lt_of_le hε_lt.2 (min_le_left _ _)
    have hε2 : ε < 1 / (2 * β) := lt_of_lt_of_le hε_lt.2 (min_le_right _ _)
    have hεα_bd : ε * |α| < 1 / 2 := by
      have h1 : ε * (2 * (|α| + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp hε1
      have h2 : ε * (2 * (|α| + 1)) = 2 * (ε * |α|) + 2 * ε := by ring
      linarith
    have hεα_abs : |ε * α| < 1 / 2 := by rw [abs_mul, abs_of_pos hε_pos]; exact hεα_bd
    have hεβ_lt : ε * β < 1 / 2 := by
      have h1 : ε * (2 * β) < 1 := (lt_div_iff₀ (by positivity)).mp hε2
      linarith
    refine ⟨1 / 2 + ε * α, ⟨by linarith [(abs_lt.mp hεα_abs).1], by linarith [(abs_lt.mp hεα_abs).2]⟩,
      ε * β, ⟨mul_pos hε_pos hβ_pos, by linarith⟩, ?_⟩
    dsimp only [zLeft]
    have hnorm_ab : ‖b - a‖ = 1 := hu_norm
    rw [hnorm_ab, inv_one, one_smul]
    have hrot_eq : rot90 (b - a) = α • u + β • v := hrot_comb
    rw [midpoint_eq_smul_add, hrot_eq]
    ext i; simp only [u, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]; ring
  refine ⟨hO_face, hO_card, hdisj, hz_open, hwind_z, fun O' hO' => ?_⟩
  have hO'_sub : O' ⊆ G.E := ((G.orbit_basic).2.2.1 O' hO').1
  filter_upwards [hzL_open] with ε hε_open
  let γ : ℝ → ℝ² := fun t => (1 - t) • zLeft (a, b) ε + t • z
  have hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := (by fun_prop : Continuous γ).continuousOn
  have hav : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ O', γ t ∉ segment ℝ f.1 f.2 := by
    intro t ⟨ht0, ht1⟩ f hf
    have hmem : γ t ∈ openRhombus a u v :=
      openRhombus_convex a u v hε_open hz_open (by linarith) ht0 (by ring)
    exact fun hseg => Set.disjoint_left.mp (hdisj f (hO'_sub hf)) hseg hmem
  simpa [γ] using wind_const_on_path hO' hcont hav

end OMA.Proof_Erdos99_R2_H2_R1_H2_R1_H1

open OMA.Proof_Erdos99_R2_H2_R1_H2_R1_H1
open EuclideanGeometry Metric Finset Filter
open scoped InnerProductSpace Classical Topology

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R2_H2_R1_H2_R1.H1 := by
  intro X E A F B b m hsep hnotri hncol _hinterior hconn hdisj_seg
  -- Part 1: (b : ℝ) ≤ π * diam X (proved in Section 1!)
  refine ⟨hull_card_le_pi_diam hsep hncol, ?_⟩
  -- Part 2: Build PlaneGraph G_X on (X, E)
  have hE_sub : ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨hprod, hdist⟩ := Finset.mem_filter.mp he
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
    exact ⟨h1, h2, fun h => by rw [h, dist_self] at hdist; norm_num at hdist⟩
  have hE_sym : ∀ e ∈ E, e.swap ∈ E := by
    intro e he
    obtain ⟨hprod, hdist⟩ := Finset.mem_filter.mp he
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, (dist_comm _ _).trans hdist⟩
  have hE_no_overlap : ∀ e ∈ E, ∀ f ∈ E, e.1 = f.1 → e.2 ≠ f.2 →
      Disjoint (openSegment ℝ e.1 e.2) (segment ℝ f.1 f.2) := by
    intro e he f hf h1 h2
    rw [Set.disjoint_left]
    intro y hy_open hy_seg
    have hd1 : dist e.1 e.2 = 1 := (Finset.mem_filter.mp he).2
    have hd2 : dist e.1 f.2 = 1 := h1 ▸ (Finset.mem_filter.mp hf).2
    exact h2 (unit_segment_share_endpoint_eq hd1 hd2 hy_open (h1 ▸ hy_seg))
  have hE_no_vtx : ∀ e ∈ E, ∀ v ∈ X, v ≠ e.1 → v ≠ e.2 → v ∉ segment ℝ e.1 e.2 := by
    intro e he v hv h1 h2 ⟨α, β, hα, hβ, hαβ, heq⟩
    have hβ_lt : β < 1 := by
      rcases eq_or_lt_of_le (show β ≤ 1 by linarith) with rfl | hlt
      · exfalso; have hα0 : α = 0 := by linarith
        rw [hα0, zero_smul, one_smul, zero_add] at heq; exact h2 heq.symm
      · exact hlt
    have hsub : v - e.1 = β • (e.2 - e.1) := by
      rw [← heq]; ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (e.1 i) * hαβ
    have hdist_lt : dist v e.1 < 1 := by
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hβ, ← dist_eq_norm, dist_comm,
        (Finset.mem_filter.mp he).2, mul_one]
      exact hβ_lt
    linarith [hsep v hv e.1 (hE_sub e he).1 h1]
  let G : PlaneGraph := {
    V := X
    E := E
    hE_sub := hE_sub
    hE_sym := hE_sym
    hE_disj := hdisj_seg
    hE_no_overlap := hE_no_overlap
    hE_no_vtx := hE_no_vtx
  }
  have hG_conn : G.graph.Connected := by
    have hgr : G.graph = SimpleGraph.fromRel (fun x y : X => dist (x : ℝ²) y = 1) := by
      ext x y
      dsimp only [PlaneGraph.graph, SimpleGraph.fromRel, G]
      have hiff : ∀ a b : X, (a.1, b.1) ∈ E ↔ dist (a : ℝ²) b = 1 := fun a b => by
        simp [E, a.2, b.2]
      simp only [hiff]
    rwa [hgr]
  have hb_ge3 : 3 ≤ b := extreme_card_ge_three hncol
  have hX_ge2 : 2 ≤ G.V.card := by
    have hle : b ≤ X.card := Finset.card_filter_le _ _
    change 2 ≤ X.card; omega
  -- Apply Winding Matrix Theorem and Euler's Formula!
  obtain ⟨O_out, hO_out, hW⟩ := G.winding_matrix_eq hG_conn hX_ge2
  have heuler : (G.faces).card + X.card = m + 2 := G.euler_formula hG_conn hX_ge2
  have h2m : 2 * m = G.E.card := G.two_mul_undir_card
  -- Bound b ≤ O_out.card via strict_support_extreme + orbit_eq_out_of_ray!
  have hb_le_L : b ≤ O_out.card := by
    have hsub : X.filter (fun x => x ∈ B) ⊆ O_out.image Prod.snd := by
      intro x hx
      obtain ⟨hxX, hxB⟩ := Finset.mem_filter.mp hx
      obtain ⟨ν, hν, hsupp⟩ := strict_support_extreme hxX hxB hX_ge2
      have hray : ∀ s : ℝ, 0 < s → G.avoids (x + s • ν) := by
        intro s hs f hf ⟨α, β, hα, hβ, hαβ, heq⟩
        have hf1 : inner ℝ (f.1 - x) ν ≤ 0 := by
          by_cases h : f.1 = x
          · rw [h, sub_self, inner_zero_left]
          · exact (hsupp f.1 (hE_sub f hf).1 h).le
        have hf2 : inner ℝ (f.2 - x) ν ≤ 0 := by
          by_cases h : f.2 = x
          · rw [h, sub_self, inner_zero_left]
          · exact (hsupp f.2 (hE_sub f hf).2.1 h).le
        have hsub_pt : α • f.1 + β • f.2 - x = α • (f.1 - x) + β • (f.2 - x) := by
          ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination (x i) * hαβ
        have hin_le : inner ℝ (α • f.1 + β • f.2 - x) ν ≤ 0 := by
          rw [hsub_pt, inner_add_left, inner_smul_left, inner_smul_left]
          simp only [conj_trivial]
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hα hf1, mul_nonpos_of_nonneg_of_nonpos hβ hf2]
        have hin_pos : 0 < inner ℝ (x + s • ν - x) ν := by
          rw [add_sub_cancel_left, inner_smul_left, real_inner_self_eq_norm_sq]
          simp only [conj_trivial]
          exact mul_pos hs (sq_pos_of_pos (norm_pos_iff.mpr hν))
        rw [heq] at hin_le; linarith
      obtain ⟨w, _, hwx_out⟩ := G.orbit_eq_out_of_ray hG_conn hX_ge2 hO_out hW hxX hν hray
      exact Finset.mem_image.mpr ⟨(w, x), hwx_out, rfl⟩
    calc b ≤ (O_out.image Prod.snd).card := Finset.card_le_card hsub
      _ ≤ O_out.card := Finset.card_image_le
  -- Every bounded face O ∈ G.faces.erase O_out has 4 ≤ O.card!
  have hge4 : ∀ O ∈ G.faces.erase O_out, 4 ≤ O.card := by
    intro O hO_er
    have hO_ne_out : O ≠ O_out := (Finset.mem_erase.mp hO_er).1
    have hO : O ∈ G.faces := Finset.mem_of_mem_erase hO_er
    obtain ⟨e₀, he₀E, rfl⟩ := Finset.mem_image.mp hO
    obtain ⟨p, hp_pos, hp_ret, hO_eq, hinj⟩ := (G.orbit_basic).1 e₀ he₀E
    have hcard_eq : (G.orbit e₀).card = p := by
      rw [hO_eq, Finset.card_image_of_injOn hinj, Finset.card_range]
    rw [hcard_eq]
    have hchain : ∀ k, G.rho^[k] e₀ ∈ G.E ∧ (G.rho^[k] e₀).2 = (G.rho^[k + 1] e₀).1 := by
      have hm : ∀ k, G.rho^[k] e₀ ∈ G.E := by
        intro k; induction k with
        | zero => exact he₀E
        | succ k ih => rw [Function.iterate_succ_apply']; exact G.rho_mem ih
      intro k; refine ⟨hm k, ?_⟩
      rw [Function.iterate_succ_apply']; dsimp only [PlaneGraph.rho]; rw [if_pos (hm k)]
    by_contra hlt4; push Not at hlt4
    interval_cases p
    · -- p = 1: self-loop!
      have h1 := (hchain 0).2
      rw [show (0 + 1 : ℕ) = 1 by rfl, hp_ret] at h1
      exact (hE_sub e₀ he₀E).2.2 h1.symm
    · -- p = 2: O = {e₀, e₀.swap} has wind O ≡ 0, contradicting W(O, O) = 1!
      have h1 := (hchain 0).2
      have h2 := (hchain 1).2
      rw [show (1 + 1 : ℕ) = 2 by rfl, hp_ret] at h2
      have hsw : G.rho^[1] e₀ = e₀.swap := Prod.ext h1.symm h2
      have hpair : G.orbit e₀ = {e₀, e₀.swap} := by
        rw [hO_eq]; ext f; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨k, hk, rfl⟩; interval_cases k; left; rfl; right; exact hsw
        · rintro (rfl | rfl); exact ⟨0, by norm_num, rfl⟩; exact ⟨1, by norm_num, hsw⟩
      have he₀_ne_sw : e₀ ≠ e₀.swap := fun h => (hE_sub e₀ he₀E).2.2 (congrArg Prod.fst h)
      have he₀_O : e₀ ∈ G.orbit e₀ := Finset.mem_filter.mpr ⟨he₀E, 0, rfl⟩
      obtain ⟨ε, hav, hWε⟩ := (hW (G.orbit e₀) hO (G.orbit e₀) hO e₀ he₀_O).exists
      rw [if_pos rfl, if_neg hO_ne_out] at hWε
      have hw0 : wind (G.orbit e₀) (zLeft e₀ ε) = 0 := by
        dsimp only [wind, windSum]
        rw [hpair, Finset.sum_pair he₀_ne_sw]
        have hsw_ang : edgeAngle e₀.swap.1 e₀.swap.2 (zLeft e₀ ε) = -edgeAngle e₀.1 e₀.2 (zLeft e₀ ε) :=
          edgeAngle_swap (hav e₀ he₀E)
        rw [hsw_ang, add_neg_cancel, zero_div, round_zero]
      omega
    · -- p = 3: equilateral triangle!
      let e₁ := G.rho^[1] e₀; let e₂ := G.rho^[2] e₀
      have he₁E : e₁ ∈ G.E := (hchain 1).1
      have he₂E : e₂ ∈ G.E := (hchain 2).1
      have h01 : e₀.2 = e₁.1 := (hchain 0).2
      have h12 : e₁.2 = e₂.1 := (hchain 1).2
      have h20 : e₂.2 = e₀.1 := by have := (hchain 2).2; rwa [show (2 + 1 : ℕ) = 3 by rfl, hp_ret] at this
      exact hnotri ⟨e₀.1, (hE_sub e₀ he₀E).1, e₁.1, (hE_sub e₁ he₁E).1, e₂.1, (hE_sub e₂ he₂E).1,
        h01 ▸ (Finset.mem_filter.mp he₀E).2, h12 ▸ (Finset.mem_filter.mp he₁E).2,
        (dist_comm _ _).trans (h20 ▸ (Finset.mem_filter.mp he₂E).2)⟩
  -- Partition G.faces.erase O_out into F4 (4-sided) and G_ex (>4-sided)
  let F4 := (G.faces.erase O_out).filter (fun O => O.card = 4)
  let G_ex := (G.faces.erase O_out).filter (fun O => 4 < O.card)
  -- Bijection Φ : F4 → F E via vertex average (1/4) • ∑ e ∈ O, e.1!
  let Φ : Finset (ℝ² × ℝ²) → ℝ² := fun O => (1 / 4 : ℝ) • ∑ e ∈ O, e.1
  -- Key structure lemma for every O ∈ F4: O is a CCW rhombus around Φ O ∈ F E with wind O (Φ O) = 1!
  have hF4_struct : ∀ O ∈ F4, Φ O ∈ F E ∧ wind O (Φ O) = 1 ∧
      ∃ e ∈ O, ∀ O' ∈ G.faces, ∀ᶠ ε in 𝓝[>] (0 : ℝ), wind O' (zLeft e ε) = wind O' (Φ O) := by
    intro O hO_F4
    obtain ⟨hO_er, hO_card4⟩ := Finset.mem_filter.mp hO_F4
    have hO_ne_out : O ≠ O_out := (Finset.mem_erase.mp hO_er).1
    have hO : O ∈ G.faces := Finset.mem_of_mem_erase hO_er
    obtain ⟨e₀, he₀E, rfl⟩ := Finset.mem_image.mp hO
    obtain ⟨p, hp_pos, hp_ret, hO_eq, hinj⟩ := (G.orbit_basic).1 e₀ he₀E
    have hp4 : p = 4 := by
      have : (G.orbit e₀).card = p := by rw [hO_eq, Finset.card_image_of_injOn hinj, Finset.card_range]
      omega
    subst hp4
    have hchain : ∀ k, G.rho^[k] e₀ ∈ G.E ∧ (G.rho^[k] e₀).2 = (G.rho^[k + 1] e₀).1 := by
      have hm : ∀ k, G.rho^[k] e₀ ∈ G.E := by
        intro k; induction k with
        | zero => exact he₀E
        | succ k ih => rw [Function.iterate_succ_apply']; exact G.rho_mem ih
      intro k; refine ⟨hm k, ?_⟩
      rw [Function.iterate_succ_apply']; dsimp only [PlaneGraph.rho]; rw [if_pos (hm k)]
    let e₁ := G.rho^[1] e₀; let e₂ := G.rho^[2] e₀; let e₃ := G.rho^[3] e₀
    have he₁E : e₁ ∈ G.E := (hchain 1).1
    have he₂E : e₂ ∈ G.E := (hchain 2).1
    have he₃E : e₃ ∈ G.E := (hchain 3).1
    let v₀ := e₀.1; let v₁ := e₁.1; let v₂ := e₂.1; let v₃ := e₃.1
    have he₀_p : e₀ = (v₀, v₁) := Prod.ext rfl (hchain 0).2
    have he₁_p : e₁ = (v₁, v₂) := Prod.ext rfl (hchain 1).2
    have he₂_p : e₂ = (v₂, v₃) := Prod.ext rfl (hchain 2).2
    have he₃_p : e₃ = (v₃, v₀) := Prod.ext rfl (by have := (hchain 3).2; rwa [show (3 + 1 : ℕ) = 4 by rfl, hp_ret] at this)
    have hdist01 : dist v₀ v₁ = 1 := by have := (Finset.mem_filter.mp he₀E).2; rwa [he₀_p] at this
    have hdist12 : dist v₁ v₂ = 1 := by have := (Finset.mem_filter.mp he₁E).2; rwa [he₁_p] at this
    have hdist23 : dist v₂ v₃ = 1 := by have := (Finset.mem_filter.mp he₂E).2; rwa [he₂_p] at this
    have hdist30 : dist v₃ v₀ = 1 := by have := (Finset.mem_filter.mp he₃E).2; rwa [he₃_p] at this
    have hv₀X : v₀ ∈ X := (hE_sub e₀ he₀E).1
    have hv₁X : v₁ ∈ X := (hE_sub e₁ he₁E).1
    have hv₂X : v₂ ∈ X := (hE_sub e₂ he₂E).1
    have hv₃X : v₃ ∈ X := (hE_sub e₃ he₃E).1
    have hO_enum : G.orbit e₀ = {e₀, e₁, e₂, e₃} := by
      rw [hO_eq]; ext f; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨k, hk, rfl⟩; interval_cases k
        · left; rfl
        · right; left; rfl
        · right; right; left; rfl
        · right; right; right; rfl
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, by norm_num, rfl⟩
        · exact ⟨1, by norm_num, rfl⟩
        · exact ⟨2, by norm_num, rfl⟩
        · exact ⟨3, by norm_num, rfl⟩
    have hne_idx : ∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → G.rho^[i] e₀ ≠ G.rho^[j] e₀ :=
      fun i j hi hj hne heq => hne (hinj (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj) heq)
    have h01_ne : e₀ ≠ e₁ := hne_idx 0 1 (by omega) (by omega) (by omega)
    have h02_ne : e₀ ≠ e₂ := hne_idx 0 2 (by omega) (by omega) (by omega)
    have h03_ne : e₀ ≠ e₃ := hne_idx 0 3 (by omega) (by omega) (by omega)
    have h12_ne : e₁ ≠ e₂ := hne_idx 1 2 (by omega) (by omega) (by omega)
    have h13_ne : e₁ ≠ e₃ := hne_idx 1 3 (by omega) (by omega) (by omega)
    have h23_ne : e₂ ≠ e₃ := hne_idx 2 3 (by omega) (by omega) (by omega)
    have he₀_O : e₀ ∈ G.orbit e₀ := Finset.mem_filter.mpr ⟨he₀E, 0, rfl⟩
    -- Non-degeneracy: v₀ ≠ v₂ and v₁ ≠ v₃ (otherwise wind O ≡ 0, contradicting W(O, O) = 1!)
    have hv02_ne : v₀ ≠ v₂ := by
      intro h02
      obtain ⟨ε, hav, hWε⟩ := (hW (G.orbit e₀) hO (G.orbit e₀) hO e₀ he₀_O).exists
      rw [if_pos rfl, if_neg hO_ne_out] at hWε
      have hav0 : zLeft e₀ ε ∉ segment ℝ v₀ v₁ := by
        have h := hav e₀ he₀E; rw [show e₀.1 = v₀ from rfl, show e₀.2 = v₁ from (hchain 0).2] at h; exact h
      have hav2 : zLeft e₀ ε ∉ segment ℝ v₂ v₃ := by
        have h := hav e₂ he₂E; rw [show e₂.1 = v₂ from rfl, show e₂.2 = v₃ from (hchain 2).2] at h; exact h
      have hw0 : wind (G.orbit e₀) (zLeft e₀ ε) = 0 := by
        dsimp only [wind, windSum]
        rw [hO_enum, Finset.sum_insert (by simp [h01_ne, h02_ne, h03_ne]),
          Finset.sum_insert (by simp [h12_ne, h13_ne]), Finset.sum_insert (by simp [h23_ne]),
          Finset.sum_singleton]
        have ha01 : edgeAngle e₁.1 e₁.2 (zLeft e₀ ε) = -edgeAngle e₀.1 e₀.2 (zLeft e₀ ε) := by
          rw [show e₁.1 = v₁ from rfl, show e₁.2 = v₀ from (hchain 1).2.trans h02.symm,
            show e₀.1 = v₀ from rfl, show e₀.2 = v₁ from (hchain 0).2]
          exact edgeAngle_swap hav0
        have ha23 : edgeAngle e₃.1 e₃.2 (zLeft e₀ ε) = -edgeAngle e₂.1 e₂.2 (zLeft e₀ ε) := by
          rw [show e₃.1 = v₃ from rfl,
            show e₃.2 = v₂ from ((hchain 3).2.trans (by rw [show (3 + 1 : ℕ) = 4 by rfl, hp_ret])).trans h02,
            show e₂.1 = v₂ from rfl, show e₂.2 = v₃ from (hchain 2).2]
          exact edgeAngle_swap hav2
        rw [ha01, ha23]; ring_nf; simp
      omega
    have hv13_ne : v₁ ≠ v₃ := by
      intro h13
      obtain ⟨ε, hav, hWε⟩ := (hW (G.orbit e₀) hO (G.orbit e₀) hO e₀ he₀_O).exists
      rw [if_pos rfl, if_neg hO_ne_out] at hWε
      have hav0 : zLeft e₀ ε ∉ segment ℝ v₀ v₁ := by
        have h := hav e₀ he₀E; rw [show e₀.1 = v₀ from rfl, show e₀.2 = v₁ from (hchain 0).2] at h; exact h
      have hav1 : zLeft e₀ ε ∉ segment ℝ v₁ v₂ := by
        have h := hav e₁ he₁E; rw [show e₁.1 = v₁ from rfl, show e₁.2 = v₂ from (hchain 1).2] at h; exact h
      have hw0 : wind (G.orbit e₀) (zLeft e₀ ε) = 0 := by
        dsimp only [wind, windSum]
        rw [hO_enum, Finset.sum_insert (by simp [h01_ne, h02_ne, h03_ne]),
          Finset.sum_insert (by simp [h12_ne, h13_ne]), Finset.sum_insert (by simp [h23_ne]),
          Finset.sum_singleton]
        have ha03 : edgeAngle e₃.1 e₃.2 (zLeft e₀ ε) = -edgeAngle e₀.1 e₀.2 (zLeft e₀ ε) := by
          rw [show e₃.1 = v₁ from h13.symm,
            show e₃.2 = v₀ from (hchain 3).2.trans (by rw [show (3 + 1 : ℕ) = 4 by rfl, hp_ret]),
            show e₀.1 = v₀ from rfl, show e₀.2 = v₁ from (hchain 0).2]
          exact edgeAngle_swap hav0
        have ha12 : edgeAngle e₂.1 e₂.2 (zLeft e₀ ε) = -edgeAngle e₁.1 e₁.2 (zLeft e₀ ε) := by
          rw [show e₂.1 = v₂ from rfl, show e₂.2 = v₁ from (hchain 2).2.trans h13.symm,
            show e₁.1 = v₁ from rfl, show e₁.2 = v₂ from (hchain 1).2]
          exact edgeAngle_swap hav1
        rw [ha03, ha12]; ring_nf; simp
      omega
    -- Rhombus identities for (a = v₀, b = v₁, c = v₃, d = v₂)!
    obtain ⟨hsum_v, _, _, _⟩ := rhombus_identities hdist01 (by rwa [dist_comm]) (by rwa [dist_comm]) hdist12 hv02_ne hv13_ne
    have hΦ_eq : Φ (G.orbit e₀) = midpoint ℝ v₀ v₂ := by
      dsimp only [Φ]
      rw [hO_enum, Finset.sum_insert (by simp [h01_ne, h02_ne, h03_ne]),
        Finset.sum_insert (by simp [h12_ne, h13_ne]), Finset.sum_insert (by simp [h23_ne]),
        Finset.sum_singleton, midpoint_eq_smul_add]
      ext i; have hi := congrArg (fun p : ℝ² => p i) hsum_v
      simp only [v₀, v₁, v₂, v₃, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv] at hi ⊢
      linarith
    have hΦ_mem : Φ (G.orbit e₀) ∈ F E := by
      rw [hΦ_eq]
      have he₃₂E : (v₃, v₂) ∈ E := by
        have := hE_sym e₂ he₂E; rwa [he₂_p] at this
      exact Finset.mem_image.mpr ⟨((v₀, v₁), (v₃, v₂)), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨he₀_p ▸ he₀E, he₃₂E⟩, hv02_ne, hv13_ne,
          (dist_comm _ _).trans hdist30, hdist12⟩, rfl⟩
    -- Check orientation det2 (v₁ - v₀) (v₃ - v₀): must be > 0 (CCW)!
    have hdet_ne : det2 (v₁ - v₀) (v₃ - v₀) ≠ 0 := by
      have hin := (rhombus_diags_and_inner hsep hnotri hv₀X hv₁X hv₃X hv₂X
        hdist01 (by rwa [dist_comm]) (by rwa [dist_comm]) hdist12 hv02_ne hv13_ne).2.2
      have hlag : inner ℝ (v₁ - v₀) (v₃ - v₀) ^ 2 + det2 (v₁ - v₀) (v₃ - v₀) ^ 2 =
          ‖v₁ - v₀‖ ^ 2 * ‖v₃ - v₀‖ ^ 2 := by
        rw [inner_eq_coords, norm_sq_eq_coords, norm_sq_eq_coords, det2]; ring
      have h1 : ‖v₁ - v₀‖ = 1 := by rw [← dist_eq_norm, dist_comm, hdist01]
      have h2 : ‖v₃ - v₀‖ = 1 := by rw [← dist_eq_norm, hdist30]
      rw [h1, h2] at hlag; rw [abs_lt] at hin; intro h0; rw [h0] at hlag; nlinarith
    rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
    · -- Impossible CW case: reverse face C_rev is CCW with wind C_rev z = 1, so wind O z = -1, contradicting hW!
      exfalso
      have hdet_rev : 0 < det2 (v₃ - v₀) (v₁ - v₀) := by dsimp only [det2] at hneg ⊢; linarith
      obtain ⟨hCrev_face, _, hCrev_disj, hCrev_z, hCrev_w, hCrev_conn⟩ :=
        ccw_rhombus_face hsep hnotri G rfl rfl hv₀X hv₃X hv₁X hv₂X
          (by rwa [dist_comm]) hdist12 hdist01 (by rwa [dist_comm]) hv02_ne hv13_ne.symm hdet_rev
      set C_rev : Finset (ℝ² × ℝ²) := {(v₀, v₃), (v₃, v₂), (v₂, v₁), (v₁, v₀)}
      set z := midpoint ℝ v₀ v₂
      have hz_av : ∀ f ∈ G.E, z ∉ segment ℝ f.1 f.2 := fun f hf hmem =>
        Set.disjoint_left.mp (hCrev_disj f hf) hmem hCrev_z
      have hwind_neg : wind (G.orbit e₀) z = -1 := by
        have hv01_ne : v₀ ≠ v₁ := by have h := (hE_sub e₀ he₀E).2.2; rwa [he₀_p] at h
        have hv12_ne : v₁ ≠ v₂ := by have h := (hE_sub e₁ he₁E).2.2; rwa [he₁_p] at h
        have hv23_ne : v₂ ≠ v₃ := by have h := (hE_sub e₂ he₂E).2.2; rwa [he₂_p] at h
        have hv30_ne : v₃ ≠ v₀ := by have h := (hE_sub e₃ he₃E).2.2; rwa [he₃_p] at h
        have hz0 : z ∉ segment ℝ v₀ v₁ := by have h := hz_av e₀ he₀E; rwa [he₀_p] at h
        have hz1 : z ∉ segment ℝ v₁ v₂ := by have h := hz_av e₁ he₁E; rwa [he₁_p] at h
        have hz2 : z ∉ segment ℝ v₂ v₃ := by have h := hz_av e₂ he₂E; rwa [he₂_p] at h
        have hz3 : z ∉ segment ℝ v₃ v₀ := by have h := hz_av e₃ he₃E; rwa [he₃_p] at h
        have hsum_neg : windSum (G.orbit e₀) z = -windSum C_rev z := by
          dsimp only [windSum]
          rw [hO_enum, Finset.sum_insert (by simp [h01_ne, h02_ne, h03_ne]),
            Finset.sum_insert (by simp [h12_ne, h13_ne]), Finset.sum_insert (by simp [h23_ne]),
            Finset.sum_singleton]
          dsimp only [C_rev]
          rw [Finset.sum_insert (by simp [hv30_ne.symm, hv02_ne, hv01_ne]),
            Finset.sum_insert (by simp [hv23_ne.symm, hv13_ne.symm]),
            Finset.sum_insert (by simp [hv12_ne.symm]), Finset.sum_singleton]
          rw [he₀_p, he₁_p, he₂_p, he₃_p]; dsimp only
          rw [edgeAngle_swap (a := v₁) (b := v₀) (by rwa [segment_symm]),
            edgeAngle_swap (a := v₂) (b := v₁) (by rwa [segment_symm]),
            edgeAngle_swap (a := v₃) (b := v₂) (by rwa [segment_symm]),
            edgeAngle_swap (a := v₀) (b := v₃) (by rwa [segment_symm])]
          ring
        have hmul_rev := windSum_eq_two_pi_mul_wind hCrev_face (fun f hf => hz_av f (((G.orbit_basic).2.2.1 _ hCrev_face).1 hf))
        rw [hCrev_w] at hmul_rev
        dsimp only [wind]
        rw [hsum_neg, hmul_rev]; simp only [Int.cast_one, mul_one, neg_div]
        rw [div_self (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
        have : (-1 : ℝ) = ((-1 : ℤ) : ℝ) := by norm_num
        rw [this, round_intCast]
      have h03_mem : (v₀, v₃) ∈ C_rev := Finset.mem_insert_self _ _
      obtain ⟨ε, ⟨_, hWε⟩, hconnε⟩ :=
        ((hW (G.orbit e₀) hO C_rev hCrev_face (v₀, v₃) h03_mem).and (hCrev_conn (G.orbit e₀) hO)).exists
      rw [if_neg hO_ne_out] at hWε
      split_ifs at hWε <;> omega
    · -- Positive (CCW) case: G.orbit e₀ IS the CCW rhombus face!
      obtain ⟨_, _, _, _, hCz_w, hCz_conn⟩ :=
        ccw_rhombus_face hsep hnotri G rfl rfl hv₀X hv₁X hv₃X hv₂X
          hdist01 (by rwa [dist_comm]) (by rwa [dist_comm]) hdist12 hv02_ne hv13_ne hpos
      have hO_eq_Cz : G.orbit e₀ = {(v₀, v₁), (v₁, v₂), (v₂, v₃), (v₃, v₀)} := by
        rw [hO_enum, he₀_p, he₁_p, he₂_p, he₃_p]
      refine ⟨hΦ_mem, ?_, e₀, he₀_O, fun O' hO' => ?_⟩
      · rw [hΦ_eq, hO_eq_Cz]; exact hCz_w
      · rw [hΦ_eq, he₀_p]; exact hCz_conn O' hO'
  -- Now prove F4.card = (F E).card via Finset.card_bij!
  have hF4_card : F4.card = (F E).card := by
    refine Finset.card_bij (fun O _ => Φ O) ?_ ?_ ?_
    · intro O hO; exact (hF4_struct O hO).1
    · -- Injectivity via Winding Matrix hW!
      intro O₁ hO₁ O₂ hO₂ hΦ_eq
      obtain ⟨_, _, e₁, he₁, hconn₁⟩ := hF4_struct O₁ hO₁
      obtain ⟨_, hw₂, _, _, _⟩ := hF4_struct O₂ hO₂
      have hO₁_f : O₁ ∈ G.faces := Finset.mem_of_mem_erase (Finset.mem_filter.mp hO₁).1
      have hO₂_er := (Finset.mem_filter.mp hO₂).1
      have hO₂_f : O₂ ∈ G.faces := Finset.mem_of_mem_erase hO₂_er
      have hO₂_ne_out : O₂ ≠ O_out := (Finset.mem_erase.mp hO₂_er).1
      obtain ⟨ε, ⟨_, hWε⟩, hconnε⟩ :=
        ((hW O₂ hO₂_f O₁ hO₁_f e₁ he₁).and (hconn₁ O₂ hO₂_f)).exists
      rw [hΦ_eq] at hconnε
      rw [if_neg hO₂_ne_out] at hWε
      by_contra hne
      rw [if_neg (Ne.symm hne)] at hWε
      omega
    · -- Surjectivity via ccw_rhombus_face!
      intro z hz
      obtain ⟨⟨e, f⟩, hfilt, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hprod, hA⟩ := Finset.mem_filter.mp hfilt
      obtain ⟨heE, hfE⟩ := Finset.mem_product.mp hprod
      obtain ⟨he1f2, he2f1, hd11, hd22⟩ := hA
      have haX : e.1 ∈ X := (hE_sub e heE).1
      have hbX : e.2 ∈ X := (hE_sub e heE).2.1
      have hcX : f.1 ∈ X := (hE_sub f hfE).1
      have hdX : f.2 ∈ X := (hE_sub f hfE).2.1
      have hab : dist e.1 e.2 = 1 := (Finset.mem_filter.mp heE).2
      have hcd : dist f.1 f.2 = 1 := (Finset.mem_filter.mp hfE).2
      have hdet_ne : det2 (e.2 - e.1) (f.1 - e.1) ≠ 0 := by
        have hin := (rhombus_diags_and_inner hsep hnotri haX hbX hcX hdX hab hcd hd11 hd22 he1f2 he2f1).2.2
        have hlag : inner ℝ (e.2 - e.1) (f.1 - e.1) ^ 2 + det2 (e.2 - e.1) (f.1 - e.1) ^ 2 =
            ‖e.2 - e.1‖ ^ 2 * ‖f.1 - e.1‖ ^ 2 := by
          rw [inner_eq_coords, norm_sq_eq_coords, norm_sq_eq_coords, det2]; ring
        have h1 : ‖e.2 - e.1‖ = 1 := by rw [← dist_eq_norm, dist_comm, hab]
        have h2 : ‖f.1 - e.1‖ = 1 := by rw [← dist_eq_norm, dist_comm, hd11]
        rw [h1, h2] at hlag; rw [abs_lt] at hin; intro h0; rw [h0] at hlag; nlinarith
      -- Helper: given a CCW orientation (a, b, c, d) with midpoint a d = midpoint e.1 f.2, produce O ∈ F4!
      have hmake : ∀ {a b c d : ℝ²}, a ∈ X → b ∈ X → c ∈ X → d ∈ X →
          dist a b = 1 → dist c d = 1 → dist a c = 1 → dist b d = 1 →
          a ≠ d → b ≠ c → 0 < det2 (b - a) (c - a) → midpoint ℝ a d = midpoint ℝ e.1 f.2 →
          ∃ O, ∃ (_ : O ∈ F4), Φ O = midpoint ℝ e.1 f.2 := by
        intro a b c d ha hb hc hd hab' hcd' hac' hbd' had' hbc' hdet' hmid'
        obtain ⟨hO_f, hO_c, _, _, hO_w, hO_conn⟩ :=
          ccw_rhombus_face hsep hnotri G rfl rfl ha hb hc hd hab' hcd' hac' hbd' had' hbc' hdet'
        set O : Finset (ℝ² × ℝ²) := {(a, b), (b, d), (d, c), (c, a)}
        have hO_ne_out : O ≠ O_out := by
          intro heq
          have hab_O : (a, b) ∈ O := Finset.mem_insert_self _ _
          obtain ⟨ε, ⟨_, hWε⟩, hconnε⟩ :=
            ((hW O hO_f O hO_f (a, b) hab_O).and (hO_conn O hO_f)).exists
          rw [if_pos rfl, if_pos heq] at hWε
          omega
        have hO_F4 : O ∈ F4 := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hO_ne_out, hO_f⟩, hO_c⟩
        have hΦ_O : Φ O = midpoint ℝ a d := by
          obtain ⟨hsum', _, _, _⟩ := rhombus_identities hab' hcd' hac' hbd' had' hbc'
          have hab_ne : a ≠ b := fun h => by rw [h, dist_self] at hab'; norm_num at hab'
          have hac_ne : a ≠ c := fun h => by rw [h, dist_self] at hac'; norm_num at hac'
          have hbd_ne : b ≠ d := fun h => by rw [h, dist_self] at hbd'; norm_num at hbd'
          have hcd_ne : c ≠ d := fun h => by rw [h, dist_self] at hcd'; norm_num at hcd'
          dsimp only [Φ, O]
          rw [Finset.sum_insert (by simp [hab_ne, had', hac_ne]),
            Finset.sum_insert (by simp [hbd_ne, hbc']),
            Finset.sum_insert (by simp [hcd_ne.symm]), Finset.sum_singleton, midpoint_eq_smul_add]
          ext i; have hi := congrArg (fun p : ℝ² => p i) hsum'
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv] at hi ⊢
          linarith
        exact ⟨O, hO_F4, hΦ_O.trans hmid'⟩
      dsimp only
      rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
      · exact hmake haX hcX hbX hdX hd11 hd22 hab hcd he1f2 he2f1.symm
          (by dsimp only [det2] at hneg ⊢; linarith) rfl
      · exact hmake haX hbX hcX hdX hab hcd hd11 hd22 he1f2 he2f1 hpos rfl
  -- Final assembly of g, σ, L!
  have hpart : G.faces.erase O_out = F4 ∪ G_ex := by
    ext O
    simp only [F4, G_ex, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hO; have h4 := hge4 O hO
      rcases eq_or_lt_of_le h4 with h | h
      · exact Or.inl ⟨hO, h.symm⟩
      · exact Or.inr ⟨hO, h⟩
    · rintro (⟨hO, _⟩ | ⟨hO, _⟩) <;> exact hO
  have hdisj_FG : Disjoint F4 G_ex := by
    rw [Finset.disjoint_left]; intro O h1 h2
    have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; omega
  have hfaces_card : (G.faces).card = F4.card + G_ex.card + 1 := by
    have h1 := Finset.card_erase_of_mem hO_out
    have h2 : (G.faces.erase O_out).card = F4.card + G_ex.card := by
      rw [hpart, Finset.card_union_of_disjoint hdisj_FG]
    have hpos : 0 < (G.faces).card := Finset.card_pos.mpr ⟨O_out, hO_out⟩
    omega
  have hsum_faces : ∑ O ∈ G.faces, O.card = G.E.card := by
    have hbi := (G.orbit_basic).2.2.2.2
    have hdisj_all : (G.faces : Set (Finset (ℝ² × ℝ²))).PairwiseDisjoint id :=
      fun O₁ hO₁ O₂ hO₂ hne => (G.orbit_basic).2.2.2.1 O₁ hO₁ O₂ hO₂ hne
    rw [← hbi, Finset.card_biUnion hdisj_all]
    rfl
  refine ⟨G_ex.card, ∑ O ∈ G_ex, (O.card - 4), O_out.card, ?_, hb_le_L, ?_, ?_⟩
  · -- g ≤ σ
    calc G_ex.card = ∑ _O ∈ G_ex, 1 := by simp
      _ ≤ ∑ O ∈ G_ex, (O.card - 4) := Finset.sum_le_sum fun O hO => by
          have := (Finset.mem_filter.mp hO).2; omega
  · -- (F E).card + g + X.card = m + 1
    omega
  · -- 2 * m = 4 * (F E).card + 4 * g + σ + L
    have hsplit : ∑ O ∈ G.faces, O.card =
        O_out.card + ∑ O ∈ F4, O.card + ∑ O ∈ G_ex, O.card := by
      rw [← Finset.add_sum_erase G.faces (fun O => O.card) hO_out, hpart,
        Finset.sum_union hdisj_FG, add_assoc]
    have hsum_F4 : ∑ O ∈ F4, O.card = 4 * F4.card := by
      have : ∀ O ∈ F4, O.card = 4 := fun O hO => (Finset.mem_filter.mp hO).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_Gex : ∑ O ∈ G_ex, O.card = 4 * G_ex.card + ∑ O ∈ G_ex, (O.card - 4) := by
      have h1 : ∀ O ∈ G_ex, O.card = 4 + (O.card - 4) := fun O hO => by
        have := (Finset.mem_filter.mp hO).2; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
