import OMAReductions.R_minimal_lattice_length_six_crossing_knots_R1
import Mathlib

-- Credit: @PythonProgrammer77

-- Credit: @bigdegenenergy
-- Ambient isotopy combinators adapted from @evdimitrov99-coder

noncomputable section

namespace OMA.P_minimal_lattice_length_six_crossing_knots_R1_H1

open Set Filter Topology
open OMA.S_minimal_lattice_length_six_crossing_knots
open OMA.R_minimal_lattice_length_six_crossing_knots_R1

abbrev E := Fin 3 → ℝ
abbrev Z3 := Fin 3 → ℤ

def castZ (z : Z3) : E := fun k => (z k : ℝ)

/-! Part 1: Basic AmbientIsotopic lemmas and monotonic shear isotopy -/

theorem ai_symm {A B : Set E} (h : AmbientIsotopic A B) : AmbientIsotopic B A := by
  obtain ⟨h, hc, h0, rfl⟩ := h
  refine ⟨fun t => (h 1).symm.trans (h (unitInterval.symm t)), ?_, ?_, ?_⟩
  · have h1 : Continuous fun p : unitInterval × E => (unitInterval.symm p.1, (h 1).symm p.2) :=
      (unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((h 1).symm.continuous.comp continuous_snd)
    exact hc.comp h1
  · ext x : 1
    simp
  · ext x
    simp [h0]

theorem ai_trans {A B C : Set E} (h : AmbientIsotopic A B) (g : AmbientIsotopic B C) :
    AmbientIsotopic A C := by
  obtain ⟨h, hc, h0, rfl⟩ := h
  obtain ⟨g, gc, g0, rfl⟩ := g
  refine ⟨fun t => (h t).trans (g t), ?_, ?_, ?_⟩
  · exact gc.comp (continuous_fst.prodMk hc)
  · ext x : 1
    simp [h0, g0]
  · rw [image_image]
    rfl

theorem ai_image (F : E ≃ₜ E) {A B : Set E} (h : AmbientIsotopic A B) :
    AmbientIsotopic (F '' A) (F '' B) := by
  obtain ⟨h, hc, h0, rfl⟩ := h
  refine ⟨fun t => F.symm.trans ((h t).trans F), ?_, ?_, ?_⟩
  · exact F.continuous.comp (hc.comp (continuous_fst.prodMk (F.symm.continuous.comp continuous_snd)))
  · ext x : 1
    simp [h0]
  · rw [image_image, image_image]
    simp

theorem exists_homeo_of_proper (N : E → E) (hc : Continuous N) (hb : Function.Bijective N)
    (hp : Tendsto N (cocompact E) (cocompact E)) : ∃ H : E ≃ₜ E, ∀ x, H x = N x := by
  have hcl : IsClosedMap N := (isProperMap_iff_tendsto_cocompact.2 ⟨hc, hp⟩).isClosedMap
  exact ⟨(Equiv.ofBijective N hb).toHomeomorphOfContinuousClosed hc hcl, fun _ => rfl⟩

theorem tendsto_cocompact_of_bdd (N : E → E) {C : ℝ} (h : ∀ x, ‖N x - x‖ ≤ C) :
    Tendsto N (cocompact E) (cocompact E) := by
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
  have h1 : Tendsto (fun x : E => ‖x‖ - C) (comap norm atTop) atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_comap
  refine tendsto_atTop_mono (fun x => ?_) h1
  have h2 : ‖x‖ ≤ ‖N x‖ + ‖N x - x‖ := by
    calc ‖x‖ = ‖N x - (N x - x)‖ := by simp
      _ ≤ _ := norm_sub_le _ _
  simp only [Function.comp]
  linarith [h x]

theorem exists_mono_shear (v : E) (f : E → ℝ) (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hm : ∀ (x : E) (s : ℝ), 0 ≤ s → f x ≤ f (x + s • v)) :
    ∃ H : E ≃ₜ E, ∀ x, H x = x + f x • v := by
  apply exists_homeo_of_proper
  · fun_prop
  · constructor
    · intro x y hxy
      have key : ∀ x y : E, x + f x • v = y + f y • v → 0 ≤ f x - f y → x = y := by
        intro x y h h0
        have hy : y = x + (f x - f y) • v := by
          rw [sub_smul, ← add_sub_assoc, h, add_sub_cancel_right]
        have h1 := hm x (f x - f y) h0
        rw [← hy] at h1
        have h2 : f x - f y = 0 := by linarith
        rw [hy, h2]
        simp
      rcases le_total 0 (f x - f y) with h | h
      · exact key x y hxy h
      · exact (key y x hxy.symm (by linarith)).symm
    · intro y
      have hs : Function.Surjective fun g : ℝ => g - f (y - g • v) := by
        apply Continuous.surjective
        · fun_prop
        · refine tendsto_atTop_mono (fun g => ?_) (tendsto_atTop_add_const_right atTop (-C) tendsto_id)
          have hle := (abs_le.1 (hC (y - g • v))).2
          simp only [id]
          linarith
        · refine tendsto_atBot_mono (fun g => ?_) (tendsto_atBot_add_const_right atBot C tendsto_id)
          have hge := (abs_le.1 (hC (y - g • v))).1
          simp only [id]
          linarith
      obtain ⟨g, hg⟩ := hs 0
      refine ⟨y - g • v, ?_⟩
      have hfg : f (y - g • v) = g := by
        have hg' : g - f (y - g • v) = 0 := hg
        linarith
      simp [hfg]
  · apply tendsto_cocompact_of_bdd (C := C * ‖v‖)
    intro x
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg v)

theorem ai_mono_shear (v : E) (f : E → ℝ) (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hm : ∀ (x : E) (s : ℝ), 0 ≤ s → f x ≤ f (x + s • v)) (A : Set E) :
    AmbientIsotopic A ((fun x => x + f x • v) '' A) := by
  have hex : ∀ t : unitInterval, ∃ H : E ≃ₜ E, ∀ x, H x = x + ((t : ℝ) * f x) • v := by
    intro t
    refine exists_mono_shear v (fun x => (t : ℝ) * f x) (by fun_prop) (C := C) ?_ ?_
    · intro x
      rw [abs_mul, abs_of_nonneg t.2.1]
      calc (t : ℝ) * |f x| ≤ 1 * C := mul_le_mul t.2.2 (hC x) (abs_nonneg _) zero_le_one
        _ = C := one_mul C
    · intro x s hs
      exact mul_le_mul_of_nonneg_left (hm x s hs) t.2.1
  choose h hh using hex
  refine ⟨h, ?_, ?_, ?_⟩
  · have heq : (fun p : unitInterval × E => h p.1 p.2) =
        (fun p : unitInterval × E => p.2 + ((p.1 : ℝ) * f p.2) • v) := by
      ext p : 1
      exact hh p.1 p.2
    rw [heq]
    fun_prop
  · ext x : 1
    rw [hh 0 x]
    simp
  · congr 1
    ext x : 1
    rw [hh 1 x]
    simp

/-! Part 2: Explicit two-shear deformation in normalized coordinates -/

def zR : E := ![0, 0, 0]
def e0R : E := ![1, 0, 0]
def e1R : E := ![0, 1, 0]
def e01R : E := ![1, 1, 0]
def e0Z : Z3 := ![1, 0, 0]

def psi1 (t : ℝ) : ℝ := max 0 (min 1 (1 + 2 * t))
def g1 (t : ℝ) : ℝ := max 0 (min 1 (min (4 * t) (4 * (1 - t))))
def zeta1 (t : ℝ) : ℝ := max 0 (1 - 2 * |t|)
def f1 (x : E) : ℝ := psi1 (x 0) * g1 (x 1) * zeta1 (x 2)
def N1 (x : E) : E := x + f1 x • e0R

def afn (t : ℝ) : ℝ := max 0 (min (1 / 4) (t / 4))
def f2 (x : E) : ℝ := max (-afn (x 0)) (min (afn (x 0)) (x 1 - 1 / 2))
def N2 (x : E) : E := x + f2 x • e1R

lemma psi1_bounds (t : ℝ) : 0 ≤ psi1 t ∧ psi1 t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma g1_bounds (t : ℝ) : 0 ≤ g1 t ∧ g1 t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma zeta1_bounds (t : ℝ) : 0 ≤ zeta1 t ∧ zeta1 t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by have := abs_nonneg t; linarith)⟩

lemma f1_bounds (x : E) : 0 ≤ f1 x ∧ f1 x ≤ 1 := by
  obtain ⟨a0, a1⟩ := psi1_bounds (x 0)
  obtain ⟨b0, b1⟩ := g1_bounds (x 1)
  obtain ⟨c0, c1⟩ := zeta1_bounds (x 2)
  refine ⟨mul_nonneg (mul_nonneg a0 b0) c0, ?_⟩
  calc psi1 (x 0) * g1 (x 1) * zeta1 (x 2)
      ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul a1 b1 b0 zero_le_one) c1 c0 (by norm_num)
    _ = 1 := by norm_num

lemma afn_bounds (t : ℝ) : 0 ≤ afn t ∧ afn t ≤ 1 / 4 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma ai_N21 (A : Set E) : AmbientIsotopic A ((N2 ∘ N1) '' A) := by
  have h1 : AmbientIsotopic A (N1 '' A) := by
    refine ai_mono_shear e0R f1 (by unfold f1 psi1 g1 zeta1; fun_prop) (C := 1) ?_ ?_ A
    · intro x
      rw [abs_of_nonneg (f1_bounds x).1]
      exact (f1_bounds x).2
    · intro x s hs
      have h0 : (x + s • e0R) 0 = x 0 + s := by simp [e0R]
      have h1' : (x + s • e0R) 1 = x 1 := by simp [e0R]
      have h2' : (x + s • e0R) 2 = x 2 := by simp [e0R]
      have hp : psi1 (x 0) ≤ psi1 (x 0 + s) :=
        max_le_max_left 0 (min_le_min_left 1 (by linarith))
      have hgz : 0 ≤ g1 (x 1) * zeta1 (x 2) :=
        mul_nonneg (g1_bounds (x 1)).1 (zeta1_bounds (x 2)).1
      unfold f1
      rw [h0, h1', h2', mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hp hgz
  have h2 : AmbientIsotopic (N1 '' A) (N2 '' (N1 '' A)) := by
    refine ai_mono_shear e1R f2 (by unfold f2 afn; fun_prop) (C := 1 / 4) ?_ ?_ (N1 '' A)
    · intro x
      obtain ⟨a0, a1⟩ := afn_bounds (x 0)
      rw [abs_le]
      refine ⟨le_trans (by linarith) (le_max_left _ _), ?_⟩
      exact max_le (by linarith) (le_trans (min_le_left _ _) a1)
    · intro x s hs
      have h0 : (x + s • e1R) 0 = x 0 := by simp [e1R]
      have h1' : (x + s • e1R) 1 = x 1 + s := by simp [e1R]
      unfold f2
      rw [h0, h1']
      exact max_le_max_left (-afn (x 0)) (min_le_min_left (afn (x 0)) (by linarith))
  rw [← image_comp] at h2
  exact ai_trans h1 h2

lemma f1_eq_zero_of_outside {x : E}
    (h : x 1 ≤ 0 ∨ 1 ≤ x 1 ∨ x 0 ≤ -1 ∨ 1 ≤ |x 2|) : f1 x = 0 := by
  rcases h with h1 | h1 | h0 | h2
  · have hg : g1 (x 1) = 0 := by
      unfold g1
      have hmin : min 1 (min (4 * x 1) (4 * (1 - x 1))) ≤ 0 :=
        le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
      exact max_eq_left hmin
    simp [f1, hg]
  · have hg : g1 (x 1) = 0 := by
      unfold g1
      have hmin : min 1 (min (4 * x 1) (4 * (1 - x 1))) ≤ 0 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))
      exact max_eq_left hmin
    simp [f1, hg]
  · have hp : psi1 (x 0) = 0 := by
      unfold psi1
      have hmin : min 1 (1 + 2 * x 0) ≤ 0 :=
        le_trans (min_le_right _ _) (by linarith)
      exact max_eq_left hmin
    simp [f1, hp]
  · have hz : zeta1 (x 2) = 0 := by
      unfold zeta1
      exact max_eq_left (by linarith)
    simp [f1, hz]

lemma f2_eq_zero_of_nonpos {x : E} (h0 : x 0 ≤ 0) : f2 x = 0 := by
  have ha : afn (x 0) = 0 := by
    unfold afn
    have hmin : min (1 / 4) (x 0 / 4) ≤ 0 :=
      le_trans (min_le_right _ _) (by linarith)
    exact max_eq_left hmin
  unfold f2
  rw [ha, neg_zero]
  exact max_eq_left (min_le_left _ _)

def pt01 (y : ℝ) : E := ![0, y, 0]
def segA (u : ℝ) : E := ![u, 0, 0]
def segB (u : ℝ) : E := ![1, u, 0]
def segC (u : ℝ) : E := ![u, 1, 0]

lemma N21_pt01_low {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 4) :
    N2 (N1 (pt01 y)) = segA (4 * y) := by
  have hp : psi1 0 = 1 := by norm_num [psi1]
  have hz : zeta1 0 = 1 := by norm_num [zeta1]
  have hg : g1 y = 4 * y := by
    unfold g1
    have hm : min (4 * y) (4 * (1 - y)) = 4 * y := min_eq_left (by linarith)
    rw [hm, min_eq_right (by linarith), max_eq_right (by linarith)]
  have hN1 : N1 (pt01 y) = ![4 * y, y, 0] := by
    ext k
    fin_cases k <;> simp [N1, f1, pt01, e0R, hp, hz, hg]
  rw [hN1]
  have ha : afn (4 * y) = y := by
    unfold afn
    have hdiv : (4 * y) / 4 = y := by ring
    rw [hdiv, min_eq_right h1, max_eq_right h0]
  have hf2 : f2 ![4 * y, y, 0] = -y := by
    unfold f2
    change max (-afn (4 * y)) (min (afn (4 * y)) (y - 1 / 2)) = -y
    rw [ha, min_eq_right (by linarith), max_eq_left (by linarith)]
  ext k
  fin_cases k <;> simp [N2, e1R, segA, hf2]

lemma N21_pt01_mid {y : ℝ} (h0 : 1 / 4 ≤ y) (h1 : y ≤ 3 / 4) :
    N2 (N1 (pt01 y)) = segB (2 * y - 1 / 2) := by
  have hp : psi1 0 = 1 := by norm_num [psi1]
  have hz : zeta1 0 = 1 := by norm_num [zeta1]
  have hg : g1 y = 1 := by
    unfold g1
    have hm : 1 ≤ min (4 * y) (4 * (1 - y)) := le_min (by linarith) (by linarith)
    rw [min_eq_left hm, max_eq_right zero_le_one]
  have hN1 : N1 (pt01 y) = ![1, y, 0] := by
    ext k
    fin_cases k <;> simp [N1, f1, pt01, e0R, hp, hz, hg]
  rw [hN1]
  have ha : afn 1 = 1 / 4 := by norm_num [afn]
  have hf2 : f2 ![1, y, 0] = y - 1 / 2 := by
    unfold f2
    change max (-afn 1) (min (afn 1) (y - 1 / 2)) = y - 1 / 2
    rw [ha, min_eq_right (by linarith), max_eq_right (by linarith)]
  ext k
  fin_cases k
  · simp [N2, e1R, segB, hf2]
  · simp [N2, e1R, segB, hf2]; ring
  · simp [N2, e1R, segB, hf2]

lemma N21_pt01_high {y : ℝ} (h0 : 3 / 4 ≤ y) (h1 : y ≤ 1) :
    N2 (N1 (pt01 y)) = segC (4 * (1 - y)) := by
  have hp : psi1 0 = 1 := by norm_num [psi1]
  have hz : zeta1 0 = 1 := by norm_num [zeta1]
  have hg : g1 y = 4 * (1 - y) := by
    unfold g1
    have hm : min (4 * y) (4 * (1 - y)) = 4 * (1 - y) := min_eq_right (by linarith)
    rw [hm, min_eq_right (by linarith), max_eq_right (by linarith)]
  have hN1 : N1 (pt01 y) = ![4 * (1 - y), y, 0] := by
    ext k
    fin_cases k <;> simp [N1, f1, pt01, e0R, hp, hz, hg]
  rw [hN1]
  have ha : afn (4 * (1 - y)) = 1 - y := by
    unfold afn
    have hdiv : 4 * (1 - y) / 4 = 1 - y := by ring
    rw [hdiv, min_eq_right (by linarith), max_eq_right (by linarith)]
  have hf2 : f2 ![4 * (1 - y), y, 0] = 1 - y := by
    unfold f2
    change max (-afn (4 * (1 - y))) (min (afn (4 * (1 - y))) (y - 1 / 2)) = 1 - y
    rw [ha, min_eq_left (by linarith), max_eq_right (by linarith)]
  ext k
  fin_cases k <;> simp [N2, e1R, segC, hf2]

theorem N21_image_target :
    (N2 ∘ N1) '' segment ℝ zR e1R =
      segment ℝ zR e0R ∪ segment ℝ e0R e01R ∪ segment ℝ e01R e1R := by
  have hs0 : segment ℝ zR e1R = pt01 '' Icc (0 : ℝ) 1 := by
    rw [segment_eq_image]
    congr 1; ext t k; fin_cases k <;> simp [zR, e1R, pt01]
  have hsA : segment ℝ zR e0R = segA '' Icc (0 : ℝ) 1 := by
    rw [segment_eq_image]
    congr 1; ext t k; fin_cases k <;> simp [zR, e0R, segA]
  have hsB : segment ℝ e0R e01R = segB '' Icc (0 : ℝ) 1 := by
    rw [segment_eq_image]
    congr 1; ext t k; fin_cases k <;> simp [e0R, e01R, segB]
  have hsC : segment ℝ e01R e1R = segC '' Icc (0 : ℝ) 1 := by
    rw [segment_symm, segment_eq_image]
    congr 1; ext t k; fin_cases k <;> simp [e01R, e1R, segC]
  rw [hs0, hsA, hsB, hsC, ← image_comp]
  ext x
  constructor
  · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
    simp only [Function.comp_apply]
    rcases le_total y (1 / 4) with hlow | hmid
    · left; left
      exact ⟨4 * y, ⟨by linarith, by linarith⟩, (N21_pt01_low hy0 hlow).symm⟩
    · rcases le_total y (3 / 4) with hmid2 | hhigh
      · left; right
        exact ⟨2 * y - 1 / 2, ⟨by linarith, by linarith⟩, (N21_pt01_mid hmid hmid2).symm⟩
      · right
        exact ⟨4 * (1 - y), ⟨by linarith, by linarith⟩, (N21_pt01_high hhigh hy1).symm⟩
  · rintro ((⟨u, ⟨hu0, hu1⟩, rfl⟩ | ⟨u, ⟨hu0, hu1⟩, rfl⟩) | ⟨u, ⟨hu0, hu1⟩, rfl⟩)
    · refine ⟨u / 4, ⟨by linarith, by linarith⟩, ?_⟩
      simp only [Function.comp_apply]
      rw [N21_pt01_low (by linarith) (by linarith)]
      congr 1; ring
    · refine ⟨(u + 1 / 2) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      simp only [Function.comp_apply]
      rw [N21_pt01_mid (by linarith) (by linarith)]
      congr 1; ring
    · refine ⟨1 - u / 4, ⟨by linarith, by linarith⟩, ?_⟩
      simp only [Function.comp_apply]
      rw [N21_pt01_high (by linarith) (by linarith)]
      congr 1; ring

/-! Part 3: Non-target lattice segments in {x0 <= 0} are pointwise fixed -/

theorem N21_fix_other_segment {u v : Z3} (hadj : Adjacent u v)
    (hu0 : u 0 ≤ 0) (hv0 : v 0 ≤ 0)
    (hne1 : ¬ (u = ![0, 0, 0] ∧ v = ![0, 1, 0]))
    (hne2 : ¬ (u = ![0, 1, 0] ∧ v = ![0, 0, 0])) :
    ∀ x ∈ segment ℝ (castZ u) (castZ v), (N2 ∘ N1) x = x := by
  rw [segment_eq_image]
  rintro x ⟨t, ⟨ht0, ht1⟩, rfl⟩
  let pt : E := (1 - t) • castZ u + t • castZ v
  change N2 (N1 pt) = pt
  have hx0_le : pt 0 ≤ 0 := by
    have hu0' : (u 0 : ℝ) ≤ 0 := by exact_mod_cast hu0
    have hv0' : (v 0 : ℝ) ≤ 0 := by exact_mod_cast hv0
    have h1t : 0 ≤ 1 - t := by linarith
    change (1 - t) * (u 0 : ℝ) + t * (v 0 : ℝ) ≤ 0
    nlinarith
  have hout : pt 1 ≤ 0 ∨ 1 ≤ pt 1 ∨ pt 0 ≤ -1 ∨ 1 ≤ |pt 2| := by
    by_contra hnot
    push Not at hnot
    obtain ⟨hy0, hy1, hx0gt, hzlt⟩ := hnot
    have hadj' : |u 0 - v 0| + |u 1 - v 1| + |u 2 - v 2| = 1 := by
      simpa [Adjacent, Fin.sum_univ_three, add_assoc] using hadj
    have hy_eq : pt 1 = (1 - t) * (u 1 : ℝ) + t * (v 1 : ℝ) := rfl
    have hnot_both_le0 : ¬ (u 1 ≤ 0 ∧ v 1 ≤ 0) := by
      rintro ⟨a, b⟩
      have ar : (u 1 : ℝ) ≤ 0 := by exact_mod_cast a
      have br : (v 1 : ℝ) ≤ 0 := by exact_mod_cast b
      nlinarith
    have hnot_both_ge1 : ¬ (1 ≤ u 1 ∧ 1 ≤ v 1) := by
      rintro ⟨a, b⟩
      have ar : (1 : ℝ) ≤ (u 1 : ℝ) := by exact_mod_cast a
      have br : (1 : ℝ) ≤ (v 1 : ℝ) := by exact_mod_cast b
      nlinarith
    have hu1v1 : (u 1 = 0 ∧ v 1 = 1) ∨ (u 1 = 1 ∧ v 1 = 0) := by
      rcases abs_cases (u 0 - v 0) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (u 1 - v 1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (u 2 - v 2) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      omega
    have hu0v0 : u 0 = v 0 ∧ u 2 = v 2 := by
      rcases abs_cases (u 0 - v 0) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (u 1 - v 1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (u 2 - v 2) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      omega
    have hx0_val : pt 0 = (u 0 : ℝ) := by
      change (1 - t) * (u 0 : ℝ) + t * (v 0 : ℝ) = (u 0 : ℝ)
      rw [hu0v0.1]; ring
    have hx2_val : pt 2 = (u 2 : ℝ) := by
      change (1 - t) * (u 2 : ℝ) + t * (v 2 : ℝ) = (u 2 : ℝ)
      rw [hu0v0.2]; ring
    have hu0_gt : (-1 : ℤ) < u 0 := by
      have : (-1 : ℝ) < (u 0 : ℝ) := by linarith
      exact_mod_cast this
    have hu0_eq : u 0 = 0 := by omega
    have hz_bounds : -1 < (u 2 : ℝ) ∧ (u 2 : ℝ) < 1 := by
      rw [← hx2_val]
      exact abs_lt.1 hzlt
    have hu2_gt : (-1 : ℤ) < u 2 := by exact_mod_cast hz_bounds.1
    have hu2_lt : u 2 < (1 : ℤ) := by exact_mod_cast hz_bounds.2
    have hu2_eq : u 2 = 0 := by omega
    rcases hu1v1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
    · apply hne1
      constructor
      · ext k; fin_cases k <;> simp [hu0_eq, hu1, hu2_eq]
      · ext k; fin_cases k <;> simp [← hu0v0.1, ← hu0v0.2, hu0_eq, hv1, hu2_eq]
    · apply hne2
      constructor
      · ext k; fin_cases k <;> simp [hu0_eq, hu1, hu2_eq]
      · ext k; fin_cases k <;> simp [← hu0v0.1, ← hu0v0.2, hu0_eq, hv1, hu2_eq]
  have hN1 : N1 pt = pt := by
    rw [N1, f1_eq_zero_of_outside hout, zero_smul, add_zero]
  rw [hN1, N2, f2_eq_zero_of_nonpos hx0_le, zero_smul, add_zero]

/-! Part 4: Affine normalization of any extreme x0-edge -/

def Fz (p : Z3) (s : ℤ) (swap : Bool) (z : Z3) : Z3 :=
  if swap then ![z 0 - p 0, s * (z 2 - p 2), z 1 - p 1]
  else ![z 0 - p 0, s * (z 1 - p 1), z 2 - p 2]

def Fr (p : Z3) (s : ℤ) (swap : Bool) (x : E) : E :=
  if swap then ![x 0 - (p 0 : ℝ), (s : ℝ) * (x 2 - (p 2 : ℝ)), x 1 - (p 1 : ℝ)]
  else ![x 0 - (p 0 : ℝ), (s : ℝ) * (x 1 - (p 1 : ℝ)), x 2 - (p 2 : ℝ)]

def FrInv (p : Z3) (s : ℤ) (swap : Bool) (y : E) : E :=
  if swap then ![y 0 + (p 0 : ℝ), y 2 + (p 1 : ℝ), (s : ℝ) * y 1 + (p 2 : ℝ)]
  else ![y 0 + (p 0 : ℝ), (s : ℝ) * y 1 + (p 1 : ℝ), y 2 + (p 2 : ℝ)]

noncomputable def FrHomeo (p : Z3) (s : ℤ) (hs : s = 1 ∨ s = -1) (swap : Bool) : E ≃ₜ E where
  toFun := Fr p s swap
  invFun := FrInv p s swap
  left_inv x := by
    rcases hs with rfl | rfl <;> cases swap <;> ext k <;> fin_cases k <;> simp [Fr, FrInv]
  right_inv y := by
    rcases hs with rfl | rfl <;> cases swap <;> ext k <;> fin_cases k <;> simp [Fr, FrInv]
  continuous_toFun := by
    cases swap <;> refine continuous_pi (fun k => ?_) <;> fin_cases k <;> simp [Fr] <;> fun_prop
  continuous_invFun := by
    cases swap <;> refine continuous_pi (fun k => ?_) <;> fin_cases k <;> simp [FrInv] <;> fun_prop

lemma Fr_castZ (p : Z3) (s : ℤ) (swap : Bool) (z : Z3) :
    Fr p s swap (castZ z) = castZ (Fz p s swap z) := by
  cases swap <;> ext k <;> fin_cases k <;> simp [Fr, Fz, castZ]

lemma Fr_segment (p : Z3) (s : ℤ) (hs : s = 1 ∨ s = -1) (swap : Bool) (a b : E) :
    (FrHomeo p s hs swap : E → E) '' segment ℝ a b =
      segment ℝ (Fr p s swap a) (Fr p s swap b) := by
  change Fr p s swap '' segment ℝ a b = segment ℝ (Fr p s swap a) (Fr p s swap b)
  rw [segment_eq_image, segment_eq_image, ← image_comp]
  congr 1
  ext t k
  cases swap <;> fin_cases k <;> simp [Fr] <;> ring

lemma Fz_zero_coord (p : Z3) (s : ℤ) (swap : Bool) (z : Z3) :
    Fz p s swap z 0 = z 0 - p 0 := by
  cases swap <;> rfl

lemma Fz_adj (p : Z3) {s : ℤ} (hs : s = 1 ∨ s = -1) (swap : Bool) {u v : Z3}
    (h : Adjacent u v) : Adjacent (Fz p s swap u) (Fz p s swap v) := by
  have h' : |u 0 - v 0| + |u 1 - v 1| + |u 2 - v 2| = 1 := by
    simpa [Adjacent, Fin.sum_univ_three, add_assoc] using h
  have e_id : ∀ a b c : ℤ, |(a - c) - (b - c)| = |a - b| := fun a b c => by congr 1; ring
  have e_pos : ∀ a b c : ℤ, |1 * (a - c) - 1 * (b - c)| = |a - b| := fun a b c => by congr 1; ring
  have e_neg : ∀ a b c : ℤ, |(-1 : ℤ) * (a - c) - (-1 : ℤ) * (b - c)| = |a - b| := fun a b c => by
    rw [show (-1 : ℤ) * (a - c) - (-1 : ℤ) * (b - c) = -(a - b) by ring, abs_neg]
  rcases hs with rfl | rfl <;> cases swap <;> (
    unfold Adjacent Fz
    rw [Fin.sum_univ_three]
    dsimp
    simp only [e_id, e_pos, e_neg]
    linarith)

lemma Fz_injective (p : Z3) {s : ℤ} (hs : s = 1 ∨ s = -1) (swap : Bool) :
    Function.Injective (Fz p s swap) := by
  intro u v huv
  have h0 := congr_fun huv 0
  have h1 := congr_fun huv 1
  have h2 := congr_fun huv 2
  rcases hs with rfl | rfl <;> cases swap <;> simp [Fz] at h0 h1 h2 <;>
    (ext k; fin_cases k <;> simp <;> omega)

lemma exists_norm_params {p q : Z3} (hpq0 : p 0 = q 0) (hadj : Adjacent p q) :
    ∃ (s : ℤ) (swap : Bool), (s = 1 ∨ s = -1) ∧
      Fz p s swap p = ![0, 0, 0] ∧
      Fz p s swap q = ![0, 1, 0] ∧
      Fz p s swap (p + e0Z) = ![1, 0, 0] ∧
      Fz p s swap (q + e0Z) = ![1, 1, 0] := by
  have hadj' : |p 0 - q 0| + |p 1 - q 1| + |p 2 - q 2| = 1 := by
    simpa [Adjacent, Fin.sum_univ_three, add_assoc] using hadj
  have hcases : (q 1 = p 1 + 1 ∧ q 2 = p 2) ∨ (q 1 = p 1 - 1 ∧ q 2 = p 2) ∨
      (q 1 = p 1 ∧ q 2 = p 2 + 1) ∨ (q 1 = p 1 ∧ q 2 = p 2 - 1) := by
    rcases abs_cases (p 0 - q 0) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (p 1 - q 1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (p 2 - q 2) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨1, false, Or.inl rfl, ?_, ?_, ?_, ?_⟩ <;>
      (ext k; fin_cases k <;> simp [Fz, e0Z] <;> omega)
  · refine ⟨-1, false, Or.inr rfl, ?_, ?_, ?_, ?_⟩ <;>
      (ext k; fin_cases k <;> simp [Fz, e0Z] <;> omega)
  · refine ⟨1, true, Or.inl rfl, ?_, ?_, ?_, ?_⟩ <;>
      (ext k; fin_cases k <;> simp [Fz, e0Z] <;> omega)
  · refine ⟨-1, true, Or.inr rfl, ?_, ?_, ?_, ?_⟩ <;>
      (ext k; fin_cases k <;> simp [Fz, e0Z] <;> omega)

/-! Part 5: Extreme x0-edge, vertex insertion, and main theorem -/

lemma finRotate_val {m : ℕ} (hm : 1 ≤ m) (x : Fin m) :
    (finRotate m x).val = if x.val + 1 < m then x.val + 1 else 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  by_cases h : x.val < m'
  · have hx : x = ⟨x.val, h.trans_le m'.le_succ⟩ := rfl
    rw [hx, finRotate_of_lt h]
    simp [Nat.succ_lt_succ h]
  · have hxe : x.val = m' := by have := x.isLt; omega
    have hx : x = ⟨m', Nat.lt_succ_self m'⟩ := by ext; exact hxe
    rw [hx, finRotate_last']
    simp

lemma finRotate_ne_self {m : ℕ} (hm : 2 ≤ m) (x : Fin m) : finRotate m x ≠ x := by
  intro h
  have hv := congr_arg Fin.val h
  rw [finRotate_val (by omega)] at hv
  split_ifs at hv <;> omega

lemma finRotate_twice_ne {m : ℕ} (hm : 3 ≤ m) (x : Fin m) :
    finRotate m (finRotate m x) ≠ x := by
  intro h
  have hv := congr_arg Fin.val h
  rw [finRotate_val (by omega), finRotate_val (by omega)] at hv
  split_ifs at hv <;> omega

lemma exists_max_edge {n : ℕ} {w : Fin n → Z3} (hw : w ∈ polygons n) :
    ∃ i : Fin n, (∀ k : Fin n, w k 0 ≤ w i 0) ∧ w (finRotate n i) 0 = w i 0 := by
  obtain ⟨hn, hinj, _, hadj⟩ := hw
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨im, -, him⟩ := Finset.exists_max_image Finset.univ (fun k : Fin n => w k 0) hne
  let i1 : Fin n := finRotate n im
  let i2 : Fin n := (finRotate n).symm im
  have hi2_rot : finRotate n i2 = im := Equiv.apply_symm_apply _ _
  have hi12_ne : i1 ≠ i2 := by
    intro heq
    have h2 : finRotate n i1 = im := by rw [heq, hi2_rot]
    exact finRotate_twice_ne hn im h2
  have hw12_ne : w i1 ≠ w i2 := hinj.ne hi12_ne
  have h1le : w i1 0 ≤ w im 0 := him i1 (Finset.mem_univ _)
  have h2le : w i2 0 ≤ w im 0 := him i2 (Finset.mem_univ _)
  by_cases h1eq : w i1 0 = w im 0
  · exact ⟨im, fun k => him k (Finset.mem_univ _), h1eq⟩
  by_cases h2eq : w i2 0 = w im 0
  · refine ⟨i2, fun k => ?_, ?_⟩
    · rw [h2eq]; exact him k (Finset.mem_univ _)
    · rw [hi2_rot, h2eq]
  exfalso
  have ha1 : |w im 0 - w i1 0| + |w im 1 - w i1 1| + |w im 2 - w i1 2| = 1 := by
    simpa only [Adjacent, Fin.sum_univ_three, add_assoc] using hadj im
  have ha2 : |w i2 0 - w im 0| + |w i2 1 - w im 1| + |w i2 2 - w im 2| = 1 := by
    have := hadj i2
    rw [hi2_rot] at this
    simpa only [Adjacent, Fin.sum_univ_three, add_assoc] using this
  have heq_coords : w i1 0 = w i2 0 ∧ w i1 1 = w i2 1 ∧ w i1 2 = w i2 2 := by
    rcases abs_cases (w im 0 - w i1 0) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (w im 1 - w i1 1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (w im 2 - w i1 2) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (w i2 0 - w im 0) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (w i2 1 - w im 1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (w i2 2 - w im 2) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    omega
  apply hw12_ne
  ext k
  fin_cases k <;> simp [heq_coords.1, heq_coords.2.1, heq_coords.2.2]

def insPoly {n : ℕ} (w : Fin n → Z3) (i : Fin n) (j : Fin (n + 2)) : Z3 :=
  if h1 : j.val ≤ i.val then w ⟨j.val, Nat.lt_of_le_of_lt h1 i.isLt⟩
  else if j.val = i.val + 1 then w i + e0Z
  else if j.val = i.val + 2 then w (finRotate n i) + e0Z
  else w ⟨j.val - 2, by have := j.isLt; omega⟩

lemma insPoly_edge_cases {n : ℕ} (hn : 3 ≤ n) (w : Fin n → Z3) (i : Fin n) (j : Fin (n + 2)) :
    (j.val = i.val ∧ insPoly w i j = w i ∧ insPoly w i (finRotate (n + 2) j) = w i + e0Z) ∨
    (j.val = i.val + 1 ∧ insPoly w i j = w i + e0Z ∧
      insPoly w i (finRotate (n + 2) j) = w (finRotate n i) + e0Z) ∨
    (j.val = i.val + 2 ∧ insPoly w i j = w (finRotate n i) + e0Z ∧
      insPoly w i (finRotate (n + 2) j) = w (finRotate n i)) ∨
    ((j.val < i.val ∨ i.val + 3 ≤ j.val) ∧ ∃ k : Fin n, k ≠ i ∧ insPoly w i j = w k ∧
      insPoly w i (finRotate (n + 2) j) = w (finRotate n k)) := by
  have hi := i.isLt
  have hj := j.isLt
  have hrot : (finRotate (n + 2) j).val = if j.val + 1 < n + 2 then j.val + 1 else 0 :=
    finRotate_val (by omega) j
  by_cases hlt : j.val < i.val
  · right; right; right
    let k : Fin n := ⟨j.val, by omega⟩
    refine ⟨Or.inl hlt, k, fun heq => by have := congr_arg Fin.val heq; dsimp [k] at this; omega, ?_, ?_⟩
    · simp [insPoly, Nat.le_of_lt hlt, k]
    · have hr : (finRotate (n + 2) j).val = j.val + 1 := by
        rw [hrot, if_pos (by omega)]
      have hle : (finRotate (n + 2) j).val ≤ i.val := by omega
      have hkrot : finRotate n k = ⟨j.val + 1, by omega⟩ := by
        ext
        rw [finRotate_val (by omega) k]
        dsimp [k]
        rw [if_pos (by omega)]
      rw [insPoly, dif_pos hle, hkrot]
      congr 1; ext; exact hr
  · by_cases heq0 : j.val = i.val
    · left
      refine ⟨heq0, ?_, ?_⟩
      · have hij : (⟨j.val, by omega⟩ : Fin n) = i := by ext; exact heq0
        rw [insPoly, dif_pos (le_of_eq heq0), hij]
      · have hr : (finRotate (n + 2) j).val = i.val + 1 := by
          rw [hrot, if_pos (by omega), heq0]
        rw [insPoly, dif_neg (by omega), if_pos hr]
    · by_cases heq1 : j.val = i.val + 1
      · right; left
        refine ⟨heq1, ?_, ?_⟩
        · rw [insPoly, dif_neg (by omega), if_pos heq1]
        · have hr : (finRotate (n + 2) j).val = i.val + 2 := by
            rw [hrot, if_pos (by omega), heq1]
          rw [insPoly, dif_neg (by omega), if_neg (by omega), if_pos hr]
      · by_cases heq2 : j.val = i.val + 2
        · right; right; left
          refine ⟨heq2, ?_, ?_⟩
          · rw [insPoly, dif_neg (by omega), if_neg (by omega), if_pos heq2]
          · by_cases hlast : i.val + 1 < n
            · have hr : (finRotate (n + 2) j).val = i.val + 3 := by
                rw [hrot, if_pos (by omega), heq2]
              have hirot : finRotate n i = ⟨i.val + 1, hlast⟩ := by
                ext; rw [finRotate_val (by omega) i, if_pos hlast]
              rw [insPoly, dif_neg (by omega), if_neg (by omega), if_neg (by omega), hirot]
              congr 1; ext; dsimp; omega
            · have hi_last : i.val + 1 = n := by omega
              have hr : (finRotate (n + 2) j).val = 0 := by
                rw [hrot, if_neg (by omega)]
              have hle : (finRotate (n + 2) j).val ≤ i.val := by omega
              have hirot : finRotate n i = ⟨0, by omega⟩ := by
                ext; rw [finRotate_val (by omega) i, if_neg hlast]
              rw [insPoly, dif_pos hle, hirot]
              congr 1; ext; exact hr
        · right; right; right
          have hge3 : i.val + 3 ≤ j.val := by omega
          let k : Fin n := ⟨j.val - 2, by omega⟩
          refine ⟨Or.inr hge3, k, fun heq => by have := congr_arg Fin.val heq; dsimp [k] at this; omega, ?_, ?_⟩
          · rw [insPoly, dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
          · by_cases hlast : j.val + 1 < n + 2
            · have hr : (finRotate (n + 2) j).val = j.val + 1 := by
                rw [hrot, if_pos hlast]
              have hkrot : finRotate n k = ⟨j.val - 1, by omega⟩ := by
                ext
                rw [finRotate_val (by omega) k]
                dsimp [k]
                rw [if_pos (by omega)]
                omega
              rw [insPoly, dif_neg (by omega), if_neg (by omega), if_neg (by omega), hkrot]
              congr 1; ext; dsimp; omega
            · have hr : (finRotate (n + 2) j).val = 0 := by
                rw [hrot, if_neg hlast]
              have hle : (finRotate (n + 2) j).val ≤ i.val := by omega
              have hkrot : finRotate n k = ⟨0, by omega⟩ := by
                ext
                rw [finRotate_val (by omega) k]
                dsimp [k]
                rw [if_neg (by omega)]
              rw [insPoly, dif_pos hle, hkrot]
              congr 1; ext; exact hr

lemma adj_add_e0Z_right (u : Z3) : Adjacent u (u + e0Z) := by
  simp [Adjacent, Fin.sum_univ_three, e0Z]

lemma adj_add_e0Z_left (u : Z3) : Adjacent (u + e0Z) u := by
  simp [Adjacent, Fin.sum_univ_three, e0Z]

lemma adj_add_e0Z_both {u v : Z3} (h : Adjacent u v) : Adjacent (u + e0Z) (v + e0Z) := by
  simpa [Adjacent, Fin.sum_univ_three, e0Z, add_sub_add_right_eq_sub] using h

lemma insPoly_mem_polygons {n : ℕ} {w : Fin n → Z3} (hw : w ∈ polygons n)
    {i : Fin n} (hmax : ∀ k : Fin n, w k 0 ≤ w i 0) (heq : w (finRotate n i) 0 = w i 0) :
    insPoly w i ∈ polygons (n + 2) := by
  obtain ⟨hn, hinj, hw0, hadj⟩ := hw
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro j1 j2 hj
    have hcoord : ∀ j : Fin (n + 2),
        ((j.val ≤ i.val ∨ i.val + 3 ≤ j.val) ∧ insPoly w i j 0 ≤ w i 0) ∨
        ((j.val = i.val + 1 ∨ j.val = i.val + 2) ∧ insPoly w i j 0 = w i 0 + 1) := by
      intro j
      by_cases h1 : j.val ≤ i.val
      · left
        refine ⟨Or.inl h1, ?_⟩
        simp only [insPoly, dif_pos h1]
        exact hmax _
      · by_cases h2 : j.val = i.val + 1
        · right
          refine ⟨Or.inl h2, ?_⟩
          rw [insPoly, dif_neg h1, if_pos h2]
          simp [e0Z]
        · by_cases h3 : j.val = i.val + 2
          · right
            refine ⟨Or.inr h3, ?_⟩
            rw [insPoly, dif_neg h1, if_neg h2, if_pos h3]
            change w (finRotate n i) 0 + 1 = w i 0 + 1
            rw [heq]
          · left
            refine ⟨Or.inr (by omega), ?_⟩
            simp only [insPoly, dif_neg h1, if_neg h2, if_neg h3]
            exact hmax _
    have hj0 := congr_fun hj 0
    rcases hcoord j1 with ⟨ho1, hle1⟩ | ⟨hn1, heq1⟩ <;>
    rcases hcoord j2 with ⟨ho2, hle2⟩ | ⟨hn2, heq2⟩
    · rcases ho1 with h1a | h1b <;> rcases ho2 with h2a | h2b
      · simp only [insPoly, dif_pos h1a, dif_pos h2a] at hj
        have hk := congr_arg Fin.val (hinj hj)
        dsimp at hk; ext; exact hk
      · simp only [insPoly, dif_pos h1a, dif_neg (show ¬ j2.val ≤ i.val by omega),
          if_neg (show j2.val ≠ i.val + 1 by omega),
          if_neg (show j2.val ≠ i.val + 2 by omega)] at hj
        have hk := congr_arg Fin.val (hinj hj)
        dsimp at hk; omega
      · simp only [insPoly, dif_neg (show ¬ j1.val ≤ i.val by omega),
          if_neg (show j1.val ≠ i.val + 1 by omega),
          if_neg (show j1.val ≠ i.val + 2 by omega), dif_pos h2a] at hj
        have hk := congr_arg Fin.val (hinj hj)
        dsimp at hk; omega
      · simp only [insPoly, dif_neg (show ¬ j1.val ≤ i.val by omega),
          if_neg (show j1.val ≠ i.val + 1 by omega),
          if_neg (show j1.val ≠ i.val + 2 by omega),
          dif_neg (show ¬ j2.val ≤ i.val by omega),
          if_neg (show j2.val ≠ i.val + 1 by omega),
          if_neg (show j2.val ≠ i.val + 2 by omega)] at hj
        have hk := congr_arg Fin.val (hinj hj)
        dsimp at hk; ext; omega
    · omega
    · omega
    · rcases hn1 with h1a | h1b <;> rcases hn2 with h2a | h2b
      · ext; omega
      · exfalso
        simp only [insPoly, h1a, h2b, show ¬ (i.val + 1 ≤ i.val) by omega,
          show ¬ (i.val + 2 ≤ i.val) by omega,
          show i.val + 2 ≠ i.val + 1 by omega, ↓reduceDIte, ↓reduceIte] at hj
        have hw_eq : w i = w (finRotate n i) := add_right_cancel hj
        exact finRotate_ne_self (by omega) i (hinj hw_eq).symm
      · exfalso
        simp only [insPoly, h1b, h2a, show ¬ (i.val + 1 ≤ i.val) by omega,
          show ¬ (i.val + 2 ≤ i.val) by omega,
          show i.val + 2 ≠ i.val + 1 by omega, ↓reduceDIte, ↓reduceIte] at hj
        have hw_eq : w (finRotate n i) = w i := add_right_cancel hj
        exact finRotate_ne_self (by omega) i (hinj hw_eq)
      · ext; omega
  · intro j hj0
    have hle : j.val ≤ i.val := by omega
    simp only [insPoly, dif_pos hle]
    exact hw0 ⟨j.val, Nat.lt_of_le_of_lt hle i.isLt⟩ hj0
  · intro j
    rcases insPoly_edge_cases hn w i j with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, k, _, h1, h2⟩
    · rw [h1, h2]; exact adj_add_e0Z_right (w i)
    · rw [h1, h2]; exact adj_add_e0Z_both (hadj i)
    · rw [h1, h2]; exact adj_add_e0Z_left (w (finRotate n i))
    · rw [h1, h2]; exact hadj k

lemma curve_insPoly_eq {n : ℕ} (hn : 3 ≤ n) (w : Fin n → Z3) (i : Fin n) :
    curve (insPoly w i) =
      (⋃ (k : Fin n) (_ : k ≠ i), segment ℝ (castZ (w k)) (castZ (w (finRotate n k)))) ∪
      (segment ℝ (castZ (w i)) (castZ (w i + e0Z)) ∪
        segment ℝ (castZ (w i + e0Z)) (castZ (w (finRotate n i) + e0Z)) ∪
        segment ℝ (castZ (w (finRotate n i) + e0Z)) (castZ (w (finRotate n i)))) := by
  ext x
  simp only [curve, mem_iUnion, mem_union]
  constructor
  · rintro ⟨j, hj⟩
    change x ∈ segment ℝ (castZ (insPoly w i j)) (castZ (insPoly w i (finRotate (n + 2) j))) at hj
    rcases insPoly_edge_cases hn w i j with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, k, hne, h1, h2⟩
    · right; left; left; rwa [h1, h2] at hj
    · right; left; right; rwa [h1, h2] at hj
    · right; right; rwa [h1, h2] at hj
    · left; refine ⟨k, hne, ?_⟩; rwa [h1, h2] at hj
  · rintro (⟨k, hne, hk⟩ | ((h1 | h2) | h3))
    · by_cases hlt : k.val < i.val
      · let j : Fin (n + 2) := ⟨k.val, by have := k.isLt; omega⟩
        refine ⟨j, ?_⟩
        have he1 : insPoly w i j = w k := by simp [insPoly, j, Nat.le_of_lt hlt]
        have hr : (finRotate (n + 2) j).val = k.val + 1 := by
          rw [finRotate_val (by omega) j]; dsimp [j]; rw [if_pos (by have := k.isLt; omega)]
        have hkrot : finRotate n k = ⟨k.val + 1, by have := i.isLt; omega⟩ := by
          ext; rw [finRotate_val (by omega) k, if_pos (by have := i.isLt; omega)]
        have he2 : insPoly w i (finRotate (n + 2) j) = w (finRotate n k) := by
          rw [insPoly, dif_pos (by omega : (finRotate (n + 2) j).val ≤ i.val), hkrot]
          congr 1; ext; exact hr
        change x ∈ segment ℝ (castZ (insPoly w i j)) (castZ (insPoly w i (finRotate (n + 2) j)))
        rwa [he1, he2]
      · have hgt : i.val < k.val := by
          have : k.val ≠ i.val := fun h => hne (Fin.ext h)
          omega
        let j : Fin (n + 2) := ⟨k.val + 2, by have := k.isLt; omega⟩
        have hjv : j.val = k.val + 2 := rfl
        refine ⟨j, ?_⟩
        have he1 : insPoly w i j = w k := by
          rw [insPoly, dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
          congr 1
        have he2 : insPoly w i (finRotate (n + 2) j) = w (finRotate n k) := by
          by_cases hlast : k.val + 1 < n
          · have hr : (finRotate (n + 2) j).val = k.val + 3 := by
              rw [finRotate_val (by omega) j, hjv, if_pos (by omega)]
            have hkrot : finRotate n k = ⟨k.val + 1, hlast⟩ := by
              ext; rw [finRotate_val (by omega) k, if_pos hlast]
            rw [insPoly, dif_neg (by omega), if_neg (by omega), if_neg (by omega), hkrot]
            congr 1; ext; dsimp; omega
          · have hr : (finRotate (n + 2) j).val = 0 := by
              rw [finRotate_val (by omega) j, hjv, if_neg (by have := k.isLt; omega)]
            have hkrot : finRotate n k = ⟨0, by omega⟩ := by
              ext; rw [finRotate_val (by omega) k, if_neg hlast]
            rw [insPoly, dif_pos (by omega : (finRotate (n + 2) j).val ≤ i.val), hkrot]
            congr 1; ext; exact hr
        change x ∈ segment ℝ (castZ (insPoly w i j)) (castZ (insPoly w i (finRotate (n + 2) j)))
        rwa [he1, he2]
    · let j : Fin (n + 2) := ⟨i.val, by have := i.isLt; omega⟩
      refine ⟨j, ?_⟩
      rcases insPoly_edge_cases hn w i j with ⟨_, a, b⟩ | ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | ⟨hc, _, _, _, _⟩
      · change x ∈ segment ℝ (castZ (insPoly w i j)) (castZ (insPoly w i (finRotate (n + 2) j)))
        rwa [a, b]
      · dsimp [j] at hc; omega
      · dsimp [j] at hc; omega
      · dsimp [j] at hc; omega
    · let j : Fin (n + 2) := ⟨i.val + 1, by have := i.isLt; omega⟩
      refine ⟨j, ?_⟩
      rcases insPoly_edge_cases hn w i j with ⟨hc, _, _⟩ | ⟨_, a, b⟩ | ⟨hc, _, _⟩ | ⟨hc, _, _, _, _⟩
      · dsimp [j] at hc; omega
      · change x ∈ segment ℝ (castZ (insPoly w i j)) (castZ (insPoly w i (finRotate (n + 2) j)))
        rwa [a, b]
      · dsimp [j] at hc; omega
      · dsimp [j] at hc; omega
    · let j : Fin (n + 2) := ⟨i.val + 2, by have := i.isLt; omega⟩
      refine ⟨j, ?_⟩
      rcases insPoly_edge_cases hn w i j with ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | ⟨_, a, b⟩ | ⟨hc, _, _, _, _⟩
      · dsimp [j] at hc; omega
      · dsimp [j] at hc; omega
      · change x ∈ segment ℝ (castZ (insPoly w i j)) (castZ (insPoly w i (finRotate (n + 2) j)))
        rwa [a, b]
      · dsimp [j] at hc; omega

lemma curve_split_at {n : ℕ} (w : Fin n → Z3) (i : Fin n) :
    curve w =
      (⋃ (k : Fin n) (_ : k ≠ i), segment ℝ (castZ (w k)) (castZ (w (finRotate n k)))) ∪
      segment ℝ (castZ (w i)) (castZ (w (finRotate n i))) := by
  ext x
  simp only [curve, mem_iUnion, mem_union]
  constructor
  · rintro ⟨k, hk⟩
    by_cases h : k = i
    · right; subst h; exact hk
    · left; exact ⟨k, h, hk⟩
  · rintro (⟨k, _, hk⟩ | hi)
    · exact ⟨k, hk⟩
    · exact ⟨i, hi⟩

lemma image_eq_self_of_fix {f : E → E} {S : Set E} (h : ∀ x ∈ S, f x = x) : f '' S = S := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [h x hx]
  · intro hy
    exact ⟨y, hy, h y hy⟩

lemma castZ_zR : castZ ![0, 0, 0] = zR := by ext k; fin_cases k <;> simp [castZ, zR]
lemma castZ_e0R : castZ ![1, 0, 0] = e0R := by ext k; fin_cases k <;> simp [castZ, e0R]
lemma castZ_e1R : castZ ![0, 1, 0] = e1R := by ext k; fin_cases k <;> simp [castZ, e1R]
lemma castZ_e01R : castZ ![1, 1, 0] = e01R := by ext k; fin_cases k <;> simp [castZ, e01R]

theorem curve_insPoly_isotopic {n : ℕ} {w : Fin n → Z3} (hw : w ∈ polygons n)
    {i : Fin n} (hmax : ∀ k : Fin n, w k 0 ≤ w i 0) (heq : w (finRotate n i) 0 = w i 0) :
    AmbientIsotopic (curve (insPoly w i)) (curve w) := by
  obtain ⟨hn, hinj, _, hadj⟩ := hw
  let p : Z3 := w i
  let q : Z3 := w (finRotate n i)
  obtain ⟨s, swap, hs, hFp, hFq, hFp1, hFq1⟩ := exists_norm_params heq.symm (hadj i)
  let F : E ≃ₜ E := FrHomeo p s hs swap
  have hF_seg : ∀ a b : Z3, (F : E → E) '' segment ℝ (castZ a) (castZ b) =
      segment ℝ (castZ (Fz p s swap a)) (castZ (Fz p s swap b)) := by
    intro a b
    rw [Fr_segment p s hs swap (castZ a) (castZ b), Fr_castZ, Fr_castZ]
  have hF_cw : (F : E → E) '' curve w =
      (⋃ (k : Fin n) (_ : k ≠ i),
        segment ℝ (castZ (Fz p s swap (w k))) (castZ (Fz p s swap (w (finRotate n k))))) ∪
      segment ℝ zR e1R := by
    rw [curve_split_at w i, image_union, image_iUnion]
    congr 1
    · ext x; simp only [mem_iUnion, image_iUnion]
      refine exists_congr (fun k => exists_congr (fun _ => ?_))
      rw [hF_seg]
    · change (F : E → E) '' segment ℝ (castZ p) (castZ q) = segment ℝ zR e1R
      rw [hF_seg, hFp, hFq, castZ_zR, castZ_e1R]
  have hF_cw' : (F : E → E) '' curve (insPoly w i) =
      (⋃ (k : Fin n) (_ : k ≠ i),
        segment ℝ (castZ (Fz p s swap (w k))) (castZ (Fz p s swap (w (finRotate n k))))) ∪
      (segment ℝ zR e0R ∪ segment ℝ e0R e01R ∪ segment ℝ e01R e1R) := by
    rw [curve_insPoly_eq hn w i, image_union, image_union, image_union, image_iUnion]
    congr 1
    · ext x; simp only [mem_iUnion, image_iUnion]
      refine exists_congr (fun k => exists_congr (fun _ => ?_))
      rw [hF_seg]
    · change ((F : E → E) '' segment ℝ (castZ p) (castZ (p + e0Z)) ∪
          (F : E → E) '' segment ℝ (castZ (p + e0Z)) (castZ (q + e0Z))) ∪
          (F : E → E) '' segment ℝ (castZ (q + e0Z)) (castZ q) = _
      rw [hF_seg, hF_seg, hF_seg, hFp, hFq, hFp1, hFq1, castZ_zR, castZ_e0R, castZ_e1R, castZ_e01R]
  have hN21_eq : (N2 ∘ N1) '' ((F : E → E) '' curve w) = (F : E → E) '' curve (insPoly w i) := by
    rw [hF_cw, hF_cw', image_union, N21_image_target]
    congr 1
    rw [image_iUnion]
    ext x; simp only [mem_iUnion, image_iUnion]
    refine exists_congr (fun k => exists_congr (fun hne => ?_))
    have hadj_k : Adjacent (Fz p s swap (w k)) (Fz p s swap (w (finRotate n k))) :=
      Fz_adj p hs swap (hadj k)
    have hu0 : Fz p s swap (w k) 0 ≤ 0 := by
      rw [Fz_zero_coord]; have := hmax k; dsimp [p]; omega
    have hv0 : Fz p s swap (w (finRotate n k)) 0 ≤ 0 := by
      rw [Fz_zero_coord]; have := hmax (finRotate n k); dsimp [p]; omega
    have hne1 : ¬ (Fz p s swap (w k) = ![0, 0, 0] ∧ Fz p s swap (w (finRotate n k)) = ![0, 1, 0]) := by
      rintro ⟨hu, _⟩
      rw [← hFp] at hu
      exact hne (hinj (Fz_injective p hs swap hu))
    have hne2 : ¬ (Fz p s swap (w k) = ![0, 1, 0] ∧ Fz p s swap (w (finRotate n k)) = ![0, 0, 0]) := by
      rintro ⟨hu, hv⟩
      rw [← hFq] at hu
      rw [← hFp] at hv
      have hk1 : k = finRotate n i := hinj (Fz_injective p hs swap hu)
      have hk2 : finRotate n k = i := hinj (Fz_injective p hs swap hv)
      rw [hk1] at hk2
      exact finRotate_twice_ne hn i hk2
    rw [image_eq_self_of_fix (N21_fix_other_segment hadj_k hu0 hv0 hne1 hne2)]
  have haiF : AmbientIsotopic ((F : E → E) '' curve w) ((F : E → E) '' curve (insPoly w i)) := by
    have h := ai_N21 ((F : E → E) '' curve w)
    rwa [hN21_eq] at h
  have hai_pull : AmbientIsotopic (curve w) (curve (insPoly w i)) := by
    have h := ai_image F.symm haiF
    have h1 : (F.symm : E → E) '' ((F : E → E) '' curve w) = curve w := by
      ext x; simp
    have h2 : (F.symm : E → E) '' ((F : E → E) '' curve (insPoly w i)) = curve (insPoly w i) := by
      ext x; simp
    rwa [h1, h2] at h
  exact ai_symm hai_pull

theorem prove_H1 : H1 := by
  intro n w hw m K hK
  obtain ⟨i, hmax, heq⟩ := exists_max_edge hw
  refine ⟨insPoly w i, insPoly_mem_polygons hw hmax heq, ?_⟩
  have hiso : AmbientIsotopic (curve (insPoly w i)) (curve w) :=
    curve_insPoly_isotopic hw hmax heq
  rcases hK with h1 | h2
  · exact Or.inl (ai_trans hiso h1)
  · exact Or.inr (ai_trans hiso h2)


end OMA.P_minimal_lattice_length_six_crossing_knots_R1_H1

theorem OMA.solution : OMA.R_minimal_lattice_length_six_crossing_knots_R1.H1 :=
  OMA.P_minimal_lattice_length_six_crossing_knots_R1_H1.prove_H1
