import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy (building on planar two-distance Gram rigidity by @hristovassilev)

namespace OMA.P_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2

open Finset Polynomial OMA.S_wpc_smale_6_central_configurations
open scoped Polynomial

private lemma cm_coords_zero {n : ℕ} {m : Fin n → ℝ} {p : Fin n → ℂ}
    (hm : ∀ i, 0 < m i) (hn : 4 ≤ n) (hcm : centreOfMass m p = 0) :
    (∑ i, m i * (p i).re = 0) ∧ (∑ i, m i * (p i).im = 0) := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hM : (∑ k, m k) ≠ 0 := (Finset.sum_pos (fun k _ => hm k) hne).ne'
  unfold centreOfMass at hcm
  have hsum : ∑ k, m k • p k = 0 := by
    have := congrArg ((∑ k, m k) • ·) hcm
    rw [smul_smul, mul_inv_cancel₀ hM, one_smul, smul_zero] at this
    exact this
  have hre := congrArg Complex.re hsum
  have him := congrArg Complex.im hsum
  simp only [Complex.re_sum, Complex.im_sum, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero, Complex.zero_re,
    Complex.zero_im] at hre him
  exact ⟨hre, him⟩

private lemma norm_sq_eq_coords (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private def gram2 (b c d e f : ℝ) : ℝ :=
  4*b*c + (1+b-d)*(1+c-e)*(b+c-f) - (b+c-f)^2 - b*(1+c-e)^2 - c*(1+b-d)^2

private lemma planar2 (z w : ℂ) :
    gram2 (Complex.normSq z) (Complex.normSq w) (Complex.normSq (z - 1))
      (Complex.normSq (w - 1)) (Complex.normSq (z - w)) = 0 := by
  simp [gram2, Complex.normSq_apply]
  ring

private def obstruction2 {R : Type} [CommRing R] (t : R) : R :=
  2*t^2*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)

private def edge2 (t : ℝ) (b : Bool) : ℝ := if b then t else 1

private lemma cert2 (t : ℝ) (a b c d e : Bool)
    (h : gram2 (edge2 t a) (edge2 t b) (edge2 t c) (edge2 t d) (edge2 t e) = 0) :
    obstruction2 t = 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    simp only [edge2, Bool.false_eq_true, ↓reduceIte, gram2] at h
  all_goals unfold obstruction2
  all_goals first
    | (linear_combination (-2*t^2*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 3*t + 1)) * h)
    | (linear_combination (-2*t^2*(t - 3)*(t - 2)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)) * h)
    | (linear_combination (-2*t*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)) * h)
    | (linear_combination (-2*t*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 3*t + 1)) * h)
    | (linear_combination (-2*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)) * h)
    | (linear_combination (2*t^2*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)) * h)
    | (linear_combination (-(t - 3)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)) * h)
    | (linear_combination (t^2*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)) * h)
    | (linear_combination (t^2*(t - 3)*(t - 2)*(t + 1)*(3*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)) * h)
    | (linear_combination (2*t*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)) * h)

private lemma chooseEdge2 {t v : ℝ} (h : v = 1 ∨ v = t) : ∃ b : Bool, v = edge2 t b := by
  rcases h with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

private noncomputable def ratios2 : Finset ℝ := (obstruction2 (X : ℝ[X])).roots.toFinset

private lemma mem_ratios2 {t : ℝ} (ht : obstruction2 t = 0) : t ∈ ratios2 := by
  classical
  have hn : obstruction2 (X : ℝ[X]) ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval (5 : ℝ)) h
    norm_num [obstruction2] at he
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hn).mpr
  simpa [Polynomial.IsRoot, obstruction2] using ht

private noncomputable def intersections2 (a b : ℝ) : Finset ℂ := by
  classical
  let x := (1 + a - b) / 2
  let y := Real.sqrt (a - x ^ 2)
  exact {⟨x, y⟩, ⟨x, -y⟩}

private lemma mem_intersections2 (z : ℂ) :
    z ∈ intersections2 (Complex.normSq z) (Complex.normSq (z - 1)) := by
  classical
  have hx : (1 + Complex.normSq z - Complex.normSq (z - 1)) / 2 = z.re := by
    simp [Complex.normSq_apply]; ring
  have hy : Complex.normSq z - z.re ^ 2 = z.im ^ 2 := by
    simp [Complex.normSq_apply]; ring
  simp only [intersections2, hx, hy, Real.sqrt_sq_eq_abs, Finset.mem_insert, Finset.mem_singleton]
  rcases le_total 0 z.im with h | h
  · left; exact Complex.ext rfl (by simp [abs_of_nonneg h])
  · right; exact Complex.ext rfl (by simp [abs_of_nonpos h])

private noncomputable def sites2 : Finset ℂ := by
  classical
  let r := insert 1 ratios2
  exact insert 0 (insert 1 (r.biUnion fun a => r.biUnion (intersections2 a)))

private lemma gauge_unique {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hn : 1 ≤ n)
    (a : Fin n) {p q : Fin n → ℂ} {α β : ℂ}
    (hcm : centreOfMass m p = 0) (ha : p a = 1) (hpq : ∀ i, p i = α * q i + β) :
    p = fun i => (q i - centreOfMass m q) / (q a - centreOfMass m q) := by
  have hM_pos : 0 < ∑ k : Fin n, m k := Finset.sum_pos (fun k _ => hm k) ⟨⟨0, by omega⟩, mem_univ _⟩
  have hM_ne : (∑ k : Fin n, m k) ≠ 0 := hM_pos.ne'
  have hcm_eq : centreOfMass m p = α * centreOfMass m q + β := by
    unfold centreOfMass
    have hsum : ∑ k : Fin n, m k • p k =
        α * (∑ k : Fin n, m k • q k) + (∑ k : Fin n, m k) • β := by
      simp_rw [hpq, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by rw [Complex.real_smul, Complex.real_smul]; ring
    rw [hsum, smul_add, smul_smul, inv_mul_cancel₀ hM_ne, one_smul]
    congr 1
    rw [Complex.real_smul, Complex.real_smul]; ring
  have hβ : β = -α * centreOfMass m q := by
    have : α * centreOfMass m q + β = 0 := hcm_eq.symm.trans hcm
    linear_combination this
  have hdiff : ∀ i, p i = α * (q i - centreOfMass m q) := fun i => by
    rw [hpq i, hβ]; ring
  have hqa_eq : α * (q a - centreOfMass m q) = 1 := (hdiff a).symm.trans ha
  have hqa_ne : q a - centreOfMass m q ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hqa_eq
    exact zero_ne_one hqa_eq
  ext i
  rw [hdiff i]
  apply mul_right_cancel₀ hqa_ne
  rw [div_mul_cancel₀ _ hqa_ne]
  calc α * (q i - centreOfMass m q) * (q a - centreOfMass m q)
      = (α * (q a - centreOfMass m q)) * (q i - centreOfMass m q) := by ring
    _ = 1 * (q i - centreOfMass m q) := by rw [hqa_eq]
    _ = q i - centreOfMass m q := one_mul _

lemma two_dist_gauge_finite :
    ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 5 ≤ n → ∀ a : Fin n,
      ∃ T : Finset (Fin n → ℂ), ∀ p : Fin n → ℂ,
        IsCentralConfiguration m p → centreOfMass m p = 0 → p a = 1 →
        (∃ d₁ d₂ : ℝ, ∀ i j, i ≠ j → ‖p i - p j‖ = d₁ ∨ ‖p i - p j‖ = d₂) → p ∈ T := by
  classical
  intro n m hm hn a
  let T₀ : Finset (Fin n → ℂ) :=
    (Finset.univ : Finset (Fin n → ↥sites2)).image (fun f i => (f i : ℂ))
  let g : (Fin n → ℂ) → (Fin n → ℂ) :=
    fun q i => (q i - centreOfMass m q) / (q a - centreOfMass m q)
  refine ⟨T₀.image g, fun p hp hcm ha ⟨d₁, d₂, hd⟩ => ?_⟩
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  let z : Fin n := ⟨2, by omega⟩
  let w : Fin n := ⟨3, by omega⟩
  have hxy : y ≠ x := fun h => by have := congrArg Fin.val h; dsimp [x, y] at this; omega
  have htwo_sq : ∃ d : ℝ, ∀ i j, i ≠ j →
      Complex.normSq (p i - p j) = Complex.normSq (p y - p x) ∨
      Complex.normSq (p i - p j) = d := by
    rcases hd y x hxy with hyx | hyx
    · refine ⟨d₂ ^ 2, fun i j hij => ?_⟩
      rcases hd i j hij with hij1 | hij2
      · left; rw [← Complex.sq_norm, ← Complex.sq_norm, hij1, hyx]
      · right; rw [← Complex.sq_norm, hij2]
    · refine ⟨d₁ ^ 2, fun i j hij => ?_⟩
      rcases hd i j hij with hij1 | hij2
      · right; rw [← Complex.sq_norm, hij1]
      · left; rw [← Complex.sq_norm, ← Complex.sq_norm, hij2, hyx]
  obtain ⟨d, hdsq⟩ := htwo_sq
  let α := p y - p x
  have hα : α ≠ 0 := sub_ne_zero.mpr (hp.1.ne hxy)
  let q : Fin n → ℂ := fun i => (p i - p x) / α
  have hqx : q x = 0 := by simp [q]
  have hqy : q y = 1 := div_self hα
  let t := d / Complex.normSq α
  have hlen (i j : Fin n) (hij : i ≠ j) :
      Complex.normSq (q i - q j) = 1 ∨ Complex.normSq (q i - q j) = t := by
    have hdiff : q i - q j = (p i - p j) / α := by simp [q, ← sub_div]
    rw [hdiff, Complex.normSq_div]
    rcases hdsq i j hij with hs | hs
    · left; rw [hs]; exact div_self (mt Complex.normSq_eq_zero.mp hα)
    · right; rw [hs]
  have hzero (i : Fin n) (h : i ≠ x) :
      Complex.normSq (q i) = 1 ∨ Complex.normSq (q i) = t := by
    simpa only [hqx, sub_zero] using hlen i x h
  have hone (i : Fin n) (h : i ≠ y) :
      Complex.normSq (q i - 1) = 1 ∨ Complex.normSq (q i - 1) = t := by
    simpa only [hqy] using hlen i y h
  have hzx : z ≠ x := fun h => by have := congrArg Fin.val h; dsimp [z, x] at this; omega
  have hwx : w ≠ x := fun h => by have := congrArg Fin.val h; dsimp [w, x] at this; omega
  have hzy : z ≠ y := fun h => by have := congrArg Fin.val h; dsimp [z, y] at this; omega
  have hwy : w ≠ y := fun h => by have := congrArg Fin.val h; dsimp [w, y] at this; omega
  have hzw : z ≠ w := fun h => by have := congrArg Fin.val h; dsimp [z, w] at this; omega
  obtain ⟨b1, hb1⟩ := chooseEdge2 (hzero z hzx)
  obtain ⟨b2, hb2⟩ := chooseEdge2 (hzero w hwx)
  obtain ⟨b3, hb3⟩ := chooseEdge2 (hone z hzy)
  obtain ⟨b4, hb4⟩ := chooseEdge2 (hone w hwy)
  obtain ⟨b5, hb5⟩ := chooseEdge2 (hlen z w hzw)
  have hg0 := planar2 (q z) (q w)
  rw [hb1, hb2, hb3, hb4, hb5] at hg0
  have ht := mem_ratios2 (cert2 t b1 b2 b3 b4 b5 hg0)
  have key {u : ℝ} (hu : u = 1 ∨ u = t) : u ∈ insert 1 ratios2 := by
    rcases hu with rfl | rfl <;> simp_all
  have hs (i : Fin n) : q i ∈ sites2 := by
    by_cases hix : i = x
    · simp [hix, hqx, sites2]
    by_cases hiy : i = y
    · simp [hiy, hqy, sites2]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    exact Finset.mem_biUnion.mpr ⟨_, key (hzero i hix),
      Finset.mem_biUnion.mpr ⟨_, key (hone i hiy), mem_intersections2 (q i)⟩⟩
  have hq_mem : q ∈ T₀ :=
    Finset.mem_image.mpr ⟨fun i => ⟨q i, hs i⟩, Finset.mem_univ _, rfl⟩
  have hpq : ∀ i, p i = α * q i + p x := fun i => by
    dsimp [q]; field_simp [hα]; ring
  have hp_eq : p = g q := gauge_unique hm (by omega) a hcm ha hpq
  rw [hp_eq]
  exact Finset.mem_image_of_mem g hq_mem

lemma no_almost_collinear :
    ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 5 ≤ n → ∀ p : Fin n → ℂ,
      IsCentralConfiguration m p →
      ¬ ∃ (k : Fin n) (z : ℂ) (c : ℝ), z ≠ 0 ∧ (p k * z).re ≠ c ∧
        ∀ i, i ≠ k → (p i * z).re = c := by
  rintro n m hm hn p ⟨hinj, l, hl⟩ ⟨k, z, c, hz, hpk, hline⟩
  let f : ℂ → ℝ := fun w => (w * z).re
  have hf_sub (u v : ℂ) : f (u - v) = f u - f v := by dsimp [f]; rw [sub_mul, Complex.sub_re]
  have hf_smul (r : ℝ) (u : ℂ) : f (r • u) = r * f u := by
    simp [f, Complex.real_smul, Complex.mul_re]; ring
  have hf_sum (s : Finset (Fin n)) (g : Fin n → ℂ) : f (∑ j ∈ s, g j) = ∑ j ∈ s, f (g j) := by
    dsimp [f]; rw [Finset.sum_mul, Complex.re_sum]
  have hline' (i : Fin n) (hi : i ≠ k) : f (p i) = c := hline i hi
  let M := ∑ i : Fin n, m i
  have hM_pos : 0 < M := Finset.sum_pos (fun i _ => hm i) ⟨k, mem_univ k⟩
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hf_cm : f (centreOfMass m p) = c + (m k / M) * (f (p k) - c) := by
    unfold centreOfMass
    rw [hf_smul, hf_sum]
    have hsplit : ∑ i : Fin n, f (m i • p i) = m k * f (p k) + ∑ i ∈ univ.erase k, m i * c := by
      rw [← Finset.add_sum_erase _ _ (mem_univ k), hf_smul]
      congr 1
      refine Finset.sum_congr rfl fun i hi => by
        rw [hf_smul, hline' i (mem_erase.mp hi).1]
    have hsum_m : m k + ∑ i ∈ univ.erase k, m i = M := Finset.add_sum_erase _ _ (mem_univ k)
    have hrest : ∑ i ∈ univ.erase k, m i = M - m k := by linarith
    change M⁻¹ * (∑ i : Fin n, f (m i • p i)) = c + m k / M * (f (p k) - c)
    rw [hsplit, ← Finset.sum_mul, hrest]
    field_simp [hM_ne]
    ring
  have hdelta_ne : f (p k) - c ≠ 0 := sub_ne_zero.mpr hpk
  have hdist_cube : ∀ i : Fin n, i ≠ k → (‖p k - p i‖ ^ 3)⁻¹ = -l / M := by
    intro i hik
    have heq := congrArg f (hl i)
    rw [hf_sum, hf_smul, hf_sub, hline' i hik, hf_cm] at heq
    have hk_mem : k ∈ univ.erase i := mem_erase.mpr ⟨hik.symm, mem_univ k⟩
    rw [← Finset.add_sum_erase _ _ hk_mem] at heq
    have hrest0 : ∑ j ∈ (univ.erase i).erase k, f ((m j / ‖p j - p i‖ ^ 3) • (p j - p i)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjk : j ≠ k := (mem_erase.mp hj).1
      rw [hf_smul, hf_sub, hline' j hjk, hline' i hik, sub_self, mul_zero]
    rw [hrest0, add_zero, hf_smul, hf_sub, hline' i hik] at heq
    have hmk_ne : m k ≠ 0 := (hm k).ne'
    apply mul_left_cancel₀ (mul_ne_zero hmk_ne hdelta_ne)
    have hL : m k * (f (p k) - c) * (‖p k - p i‖ ^ 3)⁻¹ =
        m k / ‖p k - p i‖ ^ 3 * (f (p k) - c) := by ring
    have hR : m k * (f (p k) - c) * (-l / M) =
        l * (c - (c + m k / M * (f (p k) - c))) := by field_simp [hM_ne]; ring
    rw [hL, hR, heq]
  have hdist_eq : ∀ i j : Fin n, i ≠ k → j ≠ k → ‖p i - p k‖ = ‖p j - p k‖ := by
    intro i j hik hjk
    rw [norm_sub_rev (p i) (p k), norm_sub_rev (p j) (p k)]
    have hinv_eq : (‖p k - p i‖ ^ 3)⁻¹ = (‖p k - p j‖ ^ 3)⁻¹ :=
      (hdist_cube i hik).trans (hdist_cube j hjk).symm
    have hpow_eq : ‖p k - p i‖ ^ 3 = ‖p k - p j‖ ^ 3 := inv_injective hinv_eq
    have ha_nn : 0 ≤ ‖p k - p i‖ := norm_nonneg _
    have hb_nn : 0 ≤ ‖p k - p j‖ := norm_nonneg _
    rcases lt_trichotomy ‖p k - p i‖ ‖p k - p j‖ with hlt | heq | hgt
    · exact absurd hpow_eq (pow_lt_pow_left₀ hlt ha_nn (by decide)).ne
    · exact heq
    · exact absurd hpow_eq.symm (pow_lt_pow_left₀ hgt hb_nn (by decide)).ne
  have hex3 : ∃ i₁ i₂ i₃ : Fin n,
      i₁ ≠ k ∧ i₂ ≠ k ∧ i₃ ≠ k ∧ i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ := by
    let a0 : Fin n := ⟨0, by omega⟩
    let a1 : Fin n := ⟨1, by omega⟩
    let a2 : Fin n := ⟨2, by omega⟩
    let a3 : Fin n := ⟨3, by omega⟩
    have h01 : a0 ≠ a1 := fun h => by have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
    have h02 : a0 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a0, a2] at this; omega
    have h03 : a0 ≠ a3 := fun h => by have := congrArg Fin.val h; dsimp [a0, a3] at this; omega
    have h12 : a1 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a1, a2] at this; omega
    have h13 : a1 ≠ a3 := fun h => by have := congrArg Fin.val h; dsimp [a1, a3] at this; omega
    have h23 : a2 ≠ a3 := fun h => by have := congrArg Fin.val h; dsimp [a2, a3] at this; omega
    by_cases hk0 : k = a0
    · subst hk0; exact ⟨a1, a2, a3, h01.symm, h02.symm, h03.symm, h12, h13, h23⟩
    · by_cases hk1 : k = a1
      · subst hk1; exact ⟨a0, a2, a3, h01, h12.symm, h13.symm, h02, h03, h23⟩
      · by_cases hk2 : k = a2
        · subst hk2; exact ⟨a0, a1, a3, h02, h12, h23.symm, h01, h03, h13⟩
        · exact ⟨a0, a1, a2, Ne.symm hk0, Ne.symm hk1, Ne.symm hk2, h01, h02, h12⟩
  obtain ⟨i₁, i₂, i₃, h1k, h2k, h3k, h12, h13, h23⟩ := hex3
  let w₁ : ℂ := (p i₁ - p k) * z
  let w₂ : ℂ := (p i₂ - p k) * z
  let w₃ : ℂ := (p i₃ - p k) * z
  have hre1 : w₁.re = c - f (p k) := by change f (p i₁ - p k) = _; rw [hf_sub, hline' i₁ h1k]
  have hre2 : w₂.re = c - f (p k) := by change f (p i₂ - p k) = _; rw [hf_sub, hline' i₂ h2k]
  have hre3 : w₃.re = c - f (p k) := by change f (p i₃ - p k) = _; rw [hf_sub, hline' i₃ h3k]
  have hnw12 : ‖w₁‖ = ‖w₂‖ := by dsimp [w₁, w₂]; rw [norm_mul, norm_mul, hdist_eq i₁ i₂ h1k h2k]
  have hnw13 : ‖w₁‖ = ‖w₃‖ := by dsimp [w₁, w₃]; rw [norm_mul, norm_mul, hdist_eq i₁ i₃ h1k h3k]
  have him12 : w₁.im ^ 2 = w₂.im ^ 2 := by
    have h1 := norm_sq_eq_coords w₁
    have h2 := norm_sq_eq_coords w₂
    rw [hnw12, hre1] at h1
    rw [hre2] at h2
    linarith
  have him13 : w₁.im ^ 2 = w₃.im ^ 2 := by
    have h1 := norm_sq_eq_coords w₁
    have h3 := norm_sq_eq_coords w₃
    rw [hnw13, hre1] at h1
    rw [hre3] at h3
    linarith
  have heq_p {u v : Fin n} (hw : (p u - p k) * z = (p v - p k) * z) : u = v :=
    hinj (sub_left_inj.mp (mul_right_cancel₀ hz hw))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him12 with h12_im | h12_im
  · exact h12 (heq_p (Complex.ext (hre1.trans hre2.symm) h12_im))
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp him13 with h13_im | h13_im
    · exact h13 (heq_p (Complex.ext (hre1.trans hre3.symm) h13_im))
    · exact h23 (heq_p (Complex.ext (hre2.trans hre3.symm) (by linarith)))

lemma off_axis_dichotomy :
    ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 5 ≤ n → ∀ p : Fin n → ℂ,
      IsCentralConfiguration m p → centreOfMass m p = 0 →
      (∃ i, 0 < (p i).im) → (∃ i, (p i).im < 0) →
      (∃ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
        (p i₁).im ≠ 0 ∧ (p i₂).im ≠ 0 ∧ (p i₃).im ≠ 0) ∨
      (∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ m i₁ = m i₂ ∧
        (p i₂).re = (p i₁).re ∧ (p i₂).im = -(p i₁).im ∧
        ∀ k, k ≠ i₁ → k ≠ i₂ → (p k).im = 0) := by
  classical
  rintro n m hm hn p ⟨hinj, l, hl⟩ hcm ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
  have h12 : i₁ ≠ i₂ := fun h => by rw [h] at hi₁; linarith
  by_cases h3 : ∃ i₃ : Fin n, i₃ ≠ i₁ ∧ i₃ ≠ i₂ ∧ (p i₃).im ≠ 0
  · obtain ⟨i₃, h31, h32, him3⟩ := h3
    exact Or.inl ⟨i₁, i₂, i₃, h12, h31.symm, h32.symm, hi₁.ne', hi₂.ne, him3⟩
  · push Not at h3
    right
    obtain ⟨_, hcmy⟩ := cm_coords_zero hm (by omega) hcm
    have hm_im : m i₁ * (p i₁).im + m i₂ * (p i₂).im = 0 := by
      rw [← Finset.add_sum_erase _ _ (mem_univ i₁)] at hcmy
      have h2mem : i₂ ∈ univ.erase i₁ := mem_erase.mpr ⟨h12.symm, mem_univ i₂⟩
      rw [← Finset.add_sum_erase _ _ h2mem] at hcmy
      have hrest0 : ∑ k ∈ (univ.erase i₁).erase i₂, m k * (p k).im = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk2 : k ≠ i₂ := (mem_erase.mp hk).1
        have hk1 : k ≠ i₁ := (mem_erase.mp (mem_erase.mp hk).2).1
        rw [h3 k hk1 hk2, mul_zero]
      linarith
    have hbisect : ∀ k : Fin n, k ≠ i₁ → k ≠ i₂ →
        ((p i₁).re - (p k).re) ^ 2 + (p i₁).im ^ 2 =
        ((p i₂).re - (p k).re) ^ 2 + (p i₂).im ^ 2 := by
      intro k hk1 hk2
      have him_k : (p k).im = 0 := h3 k hk1 hk2
      have heq := congrArg Complex.im (hl k)
      rw [hcm, sub_zero] at heq
      simp only [Complex.im_sum, Complex.smul_im, smul_eq_mul, Complex.sub_im, him_k,
        sub_zero, mul_zero] at heq
      have h1mem : i₁ ∈ univ.erase k := mem_erase.mpr ⟨hk1.symm, mem_univ i₁⟩
      rw [← Finset.add_sum_erase _ _ h1mem] at heq
      have h2mem : i₂ ∈ (univ.erase k).erase i₁ :=
        mem_erase.mpr ⟨h12.symm, mem_erase.mpr ⟨hk2.symm, mem_univ i₂⟩⟩
      rw [← Finset.add_sum_erase _ _ h2mem] at heq
      have hrest0 : ∑ j ∈ ((univ.erase k).erase i₁).erase i₂,
          m j / ‖p j - p k‖ ^ 3 * (p j).im = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj2 : j ≠ i₂ := (mem_erase.mp hj).1
        have hj1 : j ≠ i₁ := (mem_erase.mp (mem_erase.mp hj).2).1
        rw [h3 j hj1 hj2, mul_zero]
      rw [hrest0, add_zero] at heq
      have hprod_pos : 0 < m i₁ * (p i₁).im := mul_pos (hm i₁) hi₁
      have hdiff0 : m i₁ * (p i₁).im * ((‖p i₁ - p k‖ ^ 3)⁻¹ - (‖p i₂ - p k‖ ^ 3)⁻¹) = 0 := by
        have : m i₂ * (p i₂).im = -(m i₁ * (p i₁).im) := by linarith
        calc m i₁ * (p i₁).im * ((‖p i₁ - p k‖ ^ 3)⁻¹ - (‖p i₂ - p k‖ ^ 3)⁻¹)
            = m i₁ / ‖p i₁ - p k‖ ^ 3 * (p i₁).im +
              (m i₂ * (p i₂).im) * (‖p i₂ - p k‖ ^ 3)⁻¹ := by
                rw [this]; ring
          _ = m i₁ / ‖p i₁ - p k‖ ^ 3 * (p i₁).im +
              m i₂ / ‖p i₂ - p k‖ ^ 3 * (p i₂).im := by ring
          _ = 0 := heq
      have hinv_eq : (‖p i₁ - p k‖ ^ 3)⁻¹ = (‖p i₂ - p k‖ ^ 3)⁻¹ :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_left hprod_pos.ne')
      have hpow_eq : ‖p i₁ - p k‖ ^ 3 = ‖p i₂ - p k‖ ^ 3 := inv_injective hinv_eq
      have hnorm_eq : ‖p i₁ - p k‖ = ‖p i₂ - p k‖ := by
        rcases lt_trichotomy ‖p i₁ - p k‖ ‖p i₂ - p k‖ with hlt | hn_eq | hgt
        · exact absurd hpow_eq (pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide)).ne
        · exact hn_eq
        · exact absurd hpow_eq.symm (pow_lt_pow_left₀ hgt (norm_nonneg _) (by decide)).ne
      have hsq_eq : ‖p i₁ - p k‖ ^ 2 = ‖p i₂ - p k‖ ^ 2 := congrArg (· ^ 2) hnorm_eq
      rw [norm_sq_eq_coords, norm_sq_eq_coords, Complex.sub_re, Complex.sub_im,
        Complex.sub_re, Complex.sub_im, him_k, sub_zero, sub_zero] at hsq_eq
      exact hsq_eq
    have hex2 : ∃ k₁ k₂ : Fin n, k₁ ≠ k₂ ∧ k₁ ≠ i₁ ∧ k₁ ≠ i₂ ∧ k₂ ≠ i₁ ∧ k₂ ≠ i₂ := by
      let S : Finset (Fin n) := (univ.erase i₁).erase i₂
      have hcard : 3 ≤ S.card := by
        have h1 : (univ.erase i₁).card = n - 1 := by simp
        have h2mem : i₂ ∈ univ.erase i₁ := mem_erase.mpr ⟨h12.symm, mem_univ i₂⟩
        have h2 : S.card = (univ.erase i₁).card - 1 := Finset.card_erase_of_mem h2mem
        omega
      have h1lt : 1 < S.card := by omega
      obtain ⟨k₁, hk₁, k₂, hk₂, hk12⟩ := Finset.one_lt_card.mp h1lt
      exact ⟨k₁, k₂, hk12, (mem_erase.mp (mem_erase.mp hk₁).2).1, (mem_erase.mp hk₁).1,
        (mem_erase.mp (mem_erase.mp hk₂).2).1, (mem_erase.mp hk₂).1⟩
    obtain ⟨k₁, k₂, hk12, hk1_1, hk1_2, hk2_1, hk2_2⟩ := hex2
    have hb1 := hbisect k₁ hk1_1 hk1_2
    have hb2 := hbisect k₂ hk2_1 hk2_2
    have hkre_ne : (p k₁).re ≠ (p k₂).re := fun hre =>
      hk12 (hinj (Complex.ext hre ((h3 k₁ hk1_1 hk1_2).trans (h3 k₂ hk2_1 hk2_2).symm)))
    have hprod_re : ((p i₁).re - (p i₂).re) * ((p k₁).re - (p k₂).re) = 0 := by
      linarith
    have hre12 : (p i₂).re = (p i₁).re := by
      have := (mul_eq_zero.mp hprod_re).resolve_right (sub_ne_zero.mpr hkre_ne)
      linarith
    have him_sq : (p i₁).im ^ 2 = (p i₂).im ^ 2 := by
      rw [hre12] at hb1; linarith
    have him12 : (p i₂).im = -(p i₁).im := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with heq | hneg
      · linarith
      · linarith
    have hm12 : m i₁ = m i₂ := by
      rw [him12] at hm_im
      have : (m i₁ - m i₂) * (p i₁).im = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_right hi₁.ne'
      linarith
    exact ⟨i₁, i₂, h12, hm12, hre12, him12, h3⟩

end OMA.P_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1.H2 :=
  ⟨OMA.P_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2.two_dist_gauge_finite,
   OMA.P_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2.no_almost_collinear,
   OMA.P_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2.off_axis_dichotomy⟩
