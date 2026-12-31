import OMAReductions.R_oeis_a387231_c2_R3

-- A387231. A reduction of the delayed-value count.
-- Credit: @Tina-Sprant

/-!
The parameter x is a distance in units of T. A delayed y has not
occurred by an ascent following a descent that reaches y+xT.
The cap is 16T². The first count records incomplete prime support
and the sparse isolated products with an external prime at most 2T.
The second records full support, at least two external prime factors
with multiplicity, and one external factor at most zT.
Both counts are normalized by (floor(log₂ T)+1)²/T².

In H1 the scale K can be taken to be a power of log T. H2 uses
the moving cutoff x/A. H3 keeps the cutoff fixed through a descent.
The proof absorbs H1 and H2 in a weighted supremum and iterates H3
a finite number of times before letting T grow.
-/

namespace OMA.R_oeis_a387231_c2_R3_H4_R1

open OMA.S_oeis_a387231_c2
open Finset Filter
open scoped Classical

set_option maxHeartbeats 1800000 in
private theorem weight_pos {g x : ℝ} (hx : 0 < x) :
    0 < min (x^100) (x^g) :=
  lt_min (by positivity) (Real.rpow_pos_of_pos hx _)

set_option maxHeartbeats 1800000 in
private theorem weight_small {g x : ℝ} (hg : g ≤ 100)
    (hx : 0 < x) (hx' : x ≤ 1) :
    min (x^100) (x^g) = x^100 := by
  apply min_eq_left
  rw [← Real.rpow_natCast x 100]
  exact Real.rpow_le_rpow_of_exponent_ge hx hx' (by norm_num; exact hg)

set_option maxHeartbeats 1800000 in
private theorem weight_grow {g x K : ℝ} (hg : g ≤ 100)
    (hx : 0 < x) (hK : 1 ≤ K) :
    K^g * min (x^100) (x^g) ≤ min ((K*x)^100) ((K*x)^g) := by
  have hk : 0 < K := by linarith
  refine le_min ?_ ?_
  · have h : K^g ≤ K^100 := by
      rw [← Real.rpow_natCast K 100]
      exact Real.rpow_le_rpow_of_exponent_le hK (by norm_num; exact hg)
    rw [mul_pow]
    exact mul_le_mul h (min_le_left _ _) (weight_pos hx).le (by positivity)
  · rw [Real.mul_rpow hk.le hx.le]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)

set_option maxHeartbeats 1800000 in
private theorem weight_shrink {g x b : ℝ} (hg : g ≤ 100)
    (hx : 0 < x) (hb : 0 < b) (hb' : b ≤ 1) :
    b^100 * min (x^100) (x^g) ≤ min ((b*x)^100) ((b*x)^g) := by
  refine le_min ?_ ?_
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  · have h : b^100 ≤ b^g := by
      rw [← Real.rpow_natCast b 100]
      exact Real.rpow_le_rpow_of_exponent_ge hb hb' (by norm_num; exact hg)
    rw [Real.mul_rpow hb.le hx.le]
    exact mul_le_mul h (min_le_right _ _) (weight_pos hx).le (by positivity)

set_option maxHeartbeats 1800000 in
private theorem weight_error {g x : ℝ} (hx : 0 < x) :
    min (x^100) (x^g) * ((x^100)⁻¹ + (x^g)⁻¹) ≤ 2 := by
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left (x^100) (x^g))
    (show 0 ≤ (x^100)⁻¹ by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right (x^100) (x^g))
    (show 0 ≤ (x^g)⁻¹ by positivity)
  rw [mul_inv_cancel₀ (by positivity)] at h₁ h₂
  rw [mul_add]
  linarith only [h₁, h₂]

set_option maxHeartbeats 1800000 in
private theorem weighted_sup {f : ℝ → ℝ} {g : ℝ}
    (hb : ∃ L C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → f x ≤ C ∧ (L < x → f x = 0)) :
    ∃ U : ℝ, 0 ≤ U ∧ (∀ x : ℝ, 0 < x → min (x^100) (x^g) * f x ≤ U) ∧
      ∀ V : ℝ, 0 ≤ V → (∀ x : ℝ, 0 < x → min (x^100) (x^g) * f x ≤ V) → U ≤ V := by
  obtain ⟨L,C,hC,hf⟩ := hb
  let S : Set ℝ := insert 0 ((fun x : ℝ => min (x^100) (x^g) * f x) '' Set.Ioi 0)
  have h0 : (0:ℝ) ∈ S := Set.mem_insert _ _
  have hS : BddAbove S := by
    refine ⟨L^100*C, ?_⟩
    rintro v (rfl | ⟨x,hx,rfl⟩)
    · positivity
    change 0 < x at hx
    change min (x^100) (x^g) * f x ≤ L^100*C
    obtain ⟨h₁,h₂⟩ := hf x hx
    by_cases h : L < x
    · rw [h₂ h, mul_zero]
      positivity
    apply (mul_le_mul_of_nonneg_left h₁ (weight_pos (g := g) hx).le).trans
    exact mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (pow_le_pow_left₀ hx.le (not_lt.mp h) _)) hC
  refine ⟨sSup S, le_csSup hS h0, fun x hx =>
    le_csSup hS (Or.inr ⟨x,hx,rfl⟩), ?_⟩
  intro V hV h
  apply csSup_le ⟨0,h0⟩
  rintro v (rfl | ⟨x,hx,rfl⟩)
  · exact hV
  · exact h x hx

set_option maxHeartbeats 1800000 in
private theorem longer {g x K ε U W : ℝ} {p d : ℝ → ℝ}
    (hg : g ≤ 100) (hx : 0 < x) (hK : 1 ≤ K) (hε : 0 < ε)
    (hp : ∀ t, 0 ≤ p t) (hd : ∀ t, 0 ≤ d t)
    (hu : ∀ t, 0 < t → min (t^100) (t^g) * p t ≤ U)
    (hw : ∀ t, 0 < t → min (t^100) (t^g) * d t ≤ W)
    (h : p x ≤ ε * (K^g * (p (K*x) + d (K*x)) + ((x^100)⁻¹ + (x^g)⁻¹))) :
    min (x^100) (x^g) * p x ≤ ε * (U+W+2) := by
  have hk : 0 < K*x := mul_pos (by linarith) hx
  have h₁ := (mul_le_mul_of_nonneg_right (weight_grow hg hx hK)
    (hp (K*x))).trans (hu (K*x) hk)
  have h₂ := (mul_le_mul_of_nonneg_right (weight_grow hg hx hK)
    (hd (K*x))).trans (hw (K*x) hk)
  apply (mul_le_mul_of_nonneg_left h (weight_pos (g := g) hx).le).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hε.le
  linarith only [h₁,h₂,weight_error (g := g) hx]

set_option maxHeartbeats 1800000 in
private theorem shorter {g x b y L U : ℝ}
    (hg : g ≤ 100) (hx : 0 < x) (hb : 0 < b) (hb' : b ≤ 1)
    (hy : 0 ≤ y) (hu : min ((b*x)^100) ((b*x)^g) * y ≤ U)
    (hL : 0 ≤ L) (hbL : 1 ≤ L*b^100) :
    min (x^100) (x^g) * y ≤ L*U := by
  have h := (mul_le_mul_of_nonneg_right (weight_shrink hg hx hb hb') hy).trans hu
  have hh := mul_le_mul_of_nonneg_left h hL
  have hhh := mul_le_mul_of_nonneg_right hbL (mul_nonneg (weight_pos (g := g) hx).le hy)
  linarith only [hh,hhh]

set_option maxHeartbeats 1800000 in
private theorem fixed_contraction : (1:ℝ) ≤ (7/6)*(1999/2000:ℝ)^100 := by
  have h := one_add_mul_le_pow (a := (-1/2000:ℝ)) (by norm_num) 100
  rw [show 1 + (-1/2000:ℝ) = 1999/2000 by norm_num] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

set_option maxHeartbeats 1800000 in
private theorem moving {g x C L U W : ℝ} {p d : ℝ → ℝ}
    (hg : g ≤ 100) (hx : 0 < x) (hC : 1 ≤ C) (hL : 0 ≤ L)
    (hη : 1 ≤ L*(1/10000:ℝ)^100) (hU : 0 ≤ U)
    (hp : ∀ t, 0 ≤ p t) (hd : ∀ t, 0 ≤ d t)
    (hu : ∀ t, 0 < t → min (t^100) (t^g) * p t ≤ U)
    (hw : ∀ t, 0 < t → min (t^100) (t^g) * d t ≤ W)
    (h : d x ≤ 3/5 * d (1999/2000*x) + 2 * p (1/10000*x)
        + p (1999/2000*x) + C * ((x^100)⁻¹ + (x^g)⁻¹)) :
    min (x^100) (x^g) * d x ≤ 7/10*W + (2*L+2*C+2)*(1+U) := by
  have h₁ := shorter hg hx (by norm_num : (0:ℝ) < 1999/2000) (by norm_num)
    (hd _) (hw _ (by positivity)) (by norm_num) fixed_contraction
  have h₂ := shorter hg hx (by norm_num : (0:ℝ) < 1/10000) (by norm_num)
    (hp _) (hu _ (by positivity)) hL hη
  have h₃ := shorter hg hx (by norm_num : (0:ℝ) < 1999/2000) (by norm_num)
    (hp _) (hu _ (by positivity)) (by norm_num) fixed_contraction
  have h₄ := mul_le_mul_of_nonneg_left (weight_error (g := g) hx)
    (show 0 ≤ C by linarith)
  apply (mul_le_mul_of_nonneg_left h (weight_pos (g := g) hx).le).trans
  linarith only [h₁,h₂,h₃,h₄,hL,hU,mul_nonneg (show 0 ≤ C by linarith) hU]

set_option maxHeartbeats 1800000 in
private theorem absorb {D U W δ ε : ℝ} (hD : 1 ≤ D) (hU : 0 ≤ U)
    (hδ : 0 < δ) (h₁ : δ*D ≤ 1/20) (h₂ : δ*D ≤ ε/20)
    (hu : U ≤ δ*(U+W+2)) (hw : W ≤ 7/10*W + D*(1+U)) :
    U ≤ ε ∧ W ≤ 10*D := by
  have hD' : 0 ≤ D := by linarith
  have hw' : W ≤ 4*D*(1+U) := by
    linarith only [hw,hD',mul_nonneg hD' hU]
  have h : U+W+2 ≤ 6*D*(1+U) := by
    linarith only [hw',hD,hU,mul_le_mul_of_nonneg_right hD hU]
  have hu' : U ≤ 6*(δ*D)*(1+U) := by
    linarith only [hu,mul_le_mul_of_nonneg_left h hδ.le]
  have hu₁ : U ≤ 1 := by
    linarith only [hu',mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1+U by linarith)]
  have hu₂ := mul_le_mul_of_nonneg_left hu₁ (mul_nonneg hδ.le hD')
  constructor
  · linarith only [hu',hu₂,h₂,mul_nonneg hδ.le hD']
  · linarith only [hw',hD',mul_le_mul_of_nonneg_left hu₁ hD']

set_option maxHeartbeats 1800000 in
private theorem weighted_bounds {p : ℕ → ℝ → ℝ} {d : ℕ → ℝ → ℝ → ℝ}
    {g A : ℝ} (hg : g ≤ 100)
    (hp : ∀ T x, 0 ≤ p T x) (hd : ∀ T x z, 0 ≤ d T x z)
    (hpb : ∀ T : ℕ, 0 < T → ∃ L C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 0 < x → p T x ≤ C ∧ (L < x → p T x = 0))
    (hdb : ∀ T : ℕ, 0 < T → ∃ L C : ℝ, 0 ≤ C ∧
      ∀ x z : ℝ, 0 < x → d T x z ≤ C ∧ (L < x → d T x z = 0))
    (h₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, ∃ K : ℝ, 1 ≤ K ∧
        ∀ x : ℝ, 0 < x → p T x ≤
          ε * (K^g * (p T (K*x) + d T (K*x) (K*x/A)) + ((x^100)⁻¹ + (x^g)⁻¹)))
    (h₂ : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∀ x : ℝ, 0 < x →
        d T x (x/A) ≤ 3/5 * d T (1999/2000*x) (1999/2000*x/A)
          + 2 * p T (1/10000*x) + p T (1999/2000*x) + C * ((x^100)⁻¹ + (x^g)⁻¹)) :
    ∃ Z : ℝ, 1 ≤ Z ∧ (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, ∀ x : ℝ, 0 < x →
      min (x^100) (x^g) * p T x ≤ ε) ∧ (∀ᶠ T : ℕ in atTop, ∀ x : ℝ, 0 < x →
      min (x^100) (x^g) * d T x (x/A) ≤ Z) := by
  obtain ⟨C,hC,hmove⟩ := h₂
  let L := ((1/10000:ℝ)^100)⁻¹
  have hL : 0 ≤ L := by unfold L; positivity
  have hη : 1 ≤ L*(1/10000:ℝ)^100 := (inv_mul_cancel₀ (by positivity)).ge
  let D := 2*L+2*C+2
  have hD : 1 ≤ D := by unfold D; linarith only [hC,hL]
  have hD' : 0 < D := by linarith
  have hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
      (∀ x : ℝ, 0 < x → min (x^100) (x^g) * p T x ≤ ε) ∧
      (∀ x : ℝ, 0 < x → min (x^100) (x^g) * d T x (x/A) ≤ 10*D) := by
    intro ε hε
    let δ := min (1/20:ℝ) (ε/20) / D
    have hδ : 0 < δ := by unfold δ; positivity
    have hδD : δ*D = min (1/20:ℝ) (ε/20) := div_mul_cancel₀ _ hD'.ne'
    have h₃ : δ*D ≤ 1/20 := hδD.le.trans (min_le_left _ _)
    have h₄ : δ*D ≤ ε/20 := hδD.le.trans (min_le_right _ _)
    filter_upwards [eventually_gt_atTop (0:ℕ),hmove,h₁ δ hδ] with T hT hmov hlong
    obtain ⟨K,hK,hlong⟩ := hlong
    obtain ⟨U,hU,u,umin⟩ := weighted_sup (g := g) (hpb T hT)
    obtain ⟨W,hW,w,wmin⟩ := weighted_sup (g := g) (f := fun x => d T x (x/A))
      (by
        obtain ⟨B,V,hV,hv⟩ := hdb T hT
        exact ⟨B,V,hV,fun x hx => hv x (x/A) hx⟩)
    have hu : U ≤ δ*(U+W+2) := by
      refine umin _ (by positivity) ?_
      exact fun x hx => longer (p := p T) (d := fun t => d T t (t/A))
        hg hx hK hδ (hp T) (fun t => hd T t (t/A)) u w (hlong x hx)
    have hw : W ≤ 7/10*W + D*(1+U) := by
      refine wmin _ (by positivity) ?_
      exact fun x hx => moving (p := p T) (d := fun t => d T t (t/A))
        hg hx hC hL hη hU (hp T) (fun t => hd T t (t/A)) u w (hmov x hx)
    obtain ⟨hu',hw'⟩ := absorb hD hU hδ h₃ h₄ hu hw
    exact ⟨fun x hx => (u x hx).trans hu', fun x hx => (w x hx).trans hw'⟩
  exact ⟨10*D,by linarith,fun ε hε => (hb ε hε).mono fun _ h => h.1,
    (hb 1 (by norm_num)).mono fun _ h => h.2⟩

set_option maxHeartbeats 1800000 in
private theorem combine {p : ℕ → ℝ → ℝ} {d : ℕ → ℝ → ℝ → ℝ}
    (hp : ∀ T x, 0 ≤ p T x) (hd : ∀ T x z, 0 ≤ d T x z)
    (hpb : ∀ T : ℕ, 0 < T → ∃ L C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 0 < x → p T x ≤ C ∧ (L < x → p T x = 0))
    (hdb : ∀ T : ℕ, 0 < T → ∃ L C : ℝ, 0 ≤ C ∧
      ∀ x z : ℝ, 0 < x → d T x z ≤ C ∧ (L < x → d T x z = 0))
    (hm : ∀ T x z z', z ≤ z' → d T x z ≤ d T x z')
    (h₁ : ∀ A : ℝ, 1 ≤ A →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k →
      let g := (k:ℝ)⁻¹
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, ∃ K : ℝ, 1 ≤ K ∧
        ∀ x : ℝ, 0 < x → p T x ≤
          ε * (K^g * (p T (K*x) + d T (K*x) (K*x/A)) + ((x^100)⁻¹ + (x^g)⁻¹)))
    (h₂ : ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → 1 ≤ A →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k →
      let g := (k:ℝ)⁻¹
      ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∀ x : ℝ, 0 < x →
        d T x (x/A) ≤ 3/5 * d T (1999/2000*x) (1999/2000*x/A)
          + 2 * p T (1/10000*x) + p T (1999/2000*x) + C * ((x^100)⁻¹ + (x^g)⁻¹))
    (h₃ : ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → 1 ≤ A →
    ∀ x z : ℝ, 0 < x → 0 < z → A*z ≤ x →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
        d T x z ≤ 3/5 * d T (1999/2000*x) z
          + 2 * p T (1/10000*x) + p T (1999/2000*x) + ε) :
    ∃ A Z : ℝ, 1 ≤ A ∧ 1 ≤ Z ∧ (∀ x : ℝ, 0 < x → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℕ in atTop, p T x ≤ ε) ∧ (∀ᶠ T : ℕ in atTop, ∀ x z : ℝ, 0 < x → x ≤ 1 → A*z ≤ x →
      x^100 * d T x z ≤ Z) ∧ (∀ x z : ℝ, 0 < x → 0 < z → A*z ≤ x →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
        d T x z ≤ 3/5 * d T (1999/2000*x) z
          + 2 * p T (1/10000*x) + p T (1999/2000*x) + ε) := by
  obtain ⟨A₀,h₂⟩ := h₂
  obtain ⟨A₁,h₃⟩ := h₃
  let A := max 1 (max A₀ A₁)
  have hA : 1 ≤ A := le_max_left _ _
  have hA₀ : A₀ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA₁ : A₁ ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨k₀,h₁⟩ := h₁ A hA
  obtain ⟨k₁,h₂⟩ := h₂ A hA₀ hA
  let k := k₀+k₁+1
  let g := (k:ℝ)⁻¹
  have hk : 1 ≤ k := by unfold k; omega
  have hg : g ≤ 100 := (inv_le_one_of_one_le₀
    (by exact_mod_cast hk : (1:ℝ) ≤ k)).trans (by norm_num)
  obtain ⟨Z,hZ,hp',hd'⟩ := weighted_bounds (p := p) (d := d) (A := A)
    hg hp hd hpb hdb (h₁ k (by unfold k; omega)) (h₂ k (by unfold k; omega))
  refine ⟨A,Z,hA,hZ,?_,?_,h₃ A hA₁ hA⟩
  · intro x hx ε hε
    have hw := weight_pos (g := g) hx
    filter_upwards [hp' _ (mul_pos hw hε)] with T h
    exact le_of_mul_le_mul_left (h x hx) hw
  · filter_upwards [hd'] with T h
    intro x z hx hx' hxz
    have hz : z ≤ x/A := (le_div_iff₀ (by linarith : 0 < A)).mpr
      (by rw [mul_comm]; exact hxz)
    have t := h x hx
    rw [weight_small hg hx hx'] at t
    exact (mul_le_mul_of_nonneg_left (hm T x z _ hz) (by positivity)).trans t

-- Each use of the fixed-cutoff estimate keeps x and z independent of T.
set_option maxHeartbeats 1800000 in
private theorem iterate_fixed {p : ℕ → ℝ → ℝ} {d : ℕ → ℝ → ℝ → ℝ} {A : ℝ}
    (hp : ∀ x : ℝ, 0 < x → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℕ in atTop, p T x ≤ ε)
    (hf : ∀ x z : ℝ, 0 < x → 0 < z → A*z ≤ x →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
        d T x z ≤ 3/5 * d T (1999/2000*x) z
          + 2 * p T (1/10000*x) + p T (1999/2000*x) + ε)
    {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (j : ℕ)
    (haz : A*z ≤ (1999/2000)^j*x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
      d T x z ≤ (3/5)^j * d T ((1999/2000)^j*x) z + ε := by
  induction j generalizing x with
  | zero =>
    intro ε hε
    filter_upwards with T
    simpa only [pow_zero,one_mul] using le_add_of_nonneg_right hε.le
      (a := d T x z)
  | succ j ih =>
    have hle : A*z ≤ x := haz.trans (mul_le_of_le_one_left hx.le
      (pow_le_one₀ (by norm_num) (by norm_num)))
    rw [pow_succ,mul_assoc] at haz
    intro ε hε
    filter_upwards [hf x z hx hz hle (ε/5) (by positivity),
      hp (1/10000*x) (by positivity) (ε/10) (by positivity),
      hp (1999/2000*x) (by positivity) (ε/10) (by positivity),
      ih (by positivity) haz (ε/2) (by positivity)] with T h₁ h₂ h₃ h₄
    rw [pow_succ,pow_succ, mul_assoc ((1999/2000:ℝ)^j)]
    linarith only [h₁,h₂,h₃,h₄,hε]

set_option maxHeartbeats 1800000 in
private theorem step_800 : (6/5:ℝ) ≤ (1999/2000:ℝ)^800*2 := by
  have h := one_add_mul_le_pow (a := (-1/2000:ℝ)) (by norm_num) 800
  rw [show 1 + (-1/2000:ℝ) = 1999/2000 by norm_num] at h
  calc
    _ = (1 + (800:ℕ) * (-1/2000:ℝ))*2 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by norm_num)

set_option maxHeartbeats 1800000 in
private theorem threshold_distance (A : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N < n →
      A * (1/(2:ℝ)^(n+n/2)) ≤ (1999/2000)^(800*(n/2)) * (1/(2:ℝ)^(n+7)) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (128*A) (by norm_num : (1:ℝ) < 6/5)
  refine ⟨2*k, ?_⟩
  intro n hn
  have h : 128*A ≤ ((1999/2000:ℝ)^800*2)^(n/2) := by
    exact hk.le.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6/5)
      (by omega : k ≤ n/2)).trans (pow_le_pow_left₀ (by norm_num) step_800 _))
  rw [mul_pow,← pow_mul] at h
  rw [← mul_div_assoc,← mul_div_assoc,mul_one,mul_one,
      div_le_div_iff₀ (by positivity) (by positivity),pow_add,pow_add (2:ℝ) n]
  linarith only [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2^n by positivity)]

set_option maxHeartbeats 1800000 in
private theorem threshold_decay (Z : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N < n →
      4*(n:ℝ)^2 * (3/5)^(800*(n/2)) * Z ≤ (1/(2:ℝ)^(n+n/2))^100 := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt Z (by norm_num : (1:ℝ) < 2)
  refine ⟨2*k+10, ?_⟩
  intro n hn
  let J := 400*(n/2)
  have h₁ : (3/5:ℝ)^(800*(n/2)) * 2^J ≤ 1 := by
    rw [show 800*(n/2) = 2*J by unfold J; omega, pow_mul,← mul_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hn₂ : (n:ℝ) ≤ (2:ℝ)^n := by
    have h := one_add_mul_le_pow (a := (1:ℝ)) (by norm_num) n
    rw [show (1:ℝ)+1 = 2 by norm_num] at h
    linarith only [h]
  have h₂ : 4*(n:ℝ)^2*Z*((2:ℝ)^(n+n/2))^100 ≤ 2^J := by
    calc
      _ ≤ 4*(n:ℝ)^2*2^k*((2:ℝ)^(n+n/2))^100 := by gcongr
      _ ≤ (2:ℝ)^2*(2^n)^2*2^k*((2:ℝ)^(n+n/2))^100 := by
        rw [show (2:ℝ)^2 = 4 by norm_num]
        gcongr
      _ = 2^(2+n*2+k+(n+n/2)*100) := by
        rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
      _ ≤ 2^J := pow_le_pow_right₀ (by norm_num) (by unfold J; omega)
  rw [div_pow (1:ℝ),one_pow,le_div_iff₀ (by positivity)]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂
    (show (0:ℝ) ≤ (3/5)^(800*(n/2)) by positivity)]

set_option maxHeartbeats 1800000 in
private theorem final_step {p : ℕ → ℝ → ℝ} {d : ℕ → ℝ → ℝ → ℝ}
    {A Z x z : ℝ} {j n : ℕ} (hA : 1 ≤ A)
    (hp : ∀ x : ℝ, 0 < x → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℕ in atTop, p T x ≤ ε)
    (hd : ∀ T x z, 0 ≤ d T x z)
    (hc : ∀ᶠ T : ℕ in atTop, ∀ x z : ℝ, 0 < x → x ≤ 1 → A*z ≤ x →
      x^100 * d T x z ≤ Z)
    (hf : ∀ x z : ℝ, 0 < x → 0 < z → A*z ≤ x →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
        d T x z ≤ 3/5 * d T (1999/2000*x) z
          + 2 * p T (1/10000*x) + p T (1999/2000*x) + ε)
    (hn : 0 < n) (hx : 0 < x) (hx' : x ≤ 1) (hz : 0 < z)
    (haz : A*z ≤ (1999/2000)^j*x)
    (hz' : 4*(n:ℝ)^2 * (3/5)^j * Z ≤ z^100) :
    ∀ᶠ T : ℕ in atTop, (n:ℝ)^2 * (p T x + d T x z) ≤ 1 := by
  let ε := 1/(4*(n:ℝ)^2)
  have hε : 0 < ε := by unfold ε; positivity
  have he : (n:ℝ)^2*ε = 1/4 := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    unfold ε
    field_simp
  filter_upwards [hc,hp x hx ε hε,iterate_fixed hp hf hx hz j haz ε hε] with T h h₁ h₂
  let y := (1999/2000:ℝ)^j*x
  have hzy : z ≤ y := (le_mul_of_one_le_left hz.le hA).trans haz
  have hy : y ≤ 1 := (mul_le_of_le_one_left hx.le
    (pow_le_one₀ (by norm_num) (by norm_num))).trans hx'
  have h₃ : z^100 * d T y z ≤ Z := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le hzy 100) (hd T y z)).trans
    exact h y z (hz.trans_le hzy) hy haz
  have h₄ : 4*(n:ℝ)^2 * (3/5)^j * d T y z ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < z^100 by positivity)
    linarith only [hz',mul_le_mul_of_nonneg_left h₃
      (show (0:ℝ) ≤ 4*(n:ℝ)^2 * (3/5)^j by positivity)]
  change d T x z ≤ (3/5)^j * d T y z + ε at h₂
  have h₅ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (show 0 ≤ (n:ℝ)^2 by positivity)
  linarith only [he,h₄,h₅]

set_option maxHeartbeats 1800000 in
private theorem analytic {p : ℕ → ℝ → ℝ} {d : ℕ → ℝ → ℝ → ℝ}
    (hp : ∀ T x, 0 ≤ p T x) (hd : ∀ T x z, 0 ≤ d T x z)
    (hpb : ∀ T : ℕ, 0 < T → ∃ L C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 0 < x → p T x ≤ C ∧ (L < x → p T x = 0))
    (hdb : ∀ T : ℕ, 0 < T → ∃ L C : ℝ, 0 ≤ C ∧
      ∀ x z : ℝ, 0 < x → d T x z ≤ C ∧ (L < x → d T x z = 0))
    (hm : ∀ T x z z', z ≤ z' → d T x z ≤ d T x z')
    (h₁ : ∀ A : ℝ, 1 ≤ A →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k →
      let g := (k:ℝ)⁻¹
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, ∃ K : ℝ, 1 ≤ K ∧
        ∀ x : ℝ, 0 < x → p T x ≤
          ε * (K^g * (p T (K*x) + d T (K*x) (K*x/A)) + ((x^100)⁻¹ + (x^g)⁻¹)))
    (h₂ : ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → 1 ≤ A →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k →
      let g := (k:ℝ)⁻¹
      ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∀ x : ℝ, 0 < x →
        d T x (x/A) ≤ 3/5 * d T (1999/2000*x) (1999/2000*x/A)
          + 2 * p T (1/10000*x) + p T (1999/2000*x) + C * ((x^100)⁻¹ + (x^g)⁻¹))
    (h₃ : ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → 1 ≤ A →
    ∀ x z : ℝ, 0 < x → 0 < z → A*z ≤ x →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
        d T x z ≤ 3/5 * d T (1999/2000*x) z
          + 2 * p T (1/10000*x) + p T (1999/2000*x) + ε) :
    ∃ N : ℕ, ∀ n : ℕ, N < n → ∀ᶠ T : ℕ in atTop,
      (n:ℝ)^2 * (p T (1/2^(n+7)) + d T (1/2^(n+7)) (1/2^(n+n/2))) ≤ 1 := by
  obtain ⟨A,Z,hA,hZ,hp',hc,hf⟩ := combine hp hd hpb hdb hm h₁ h₂ h₃
  obtain ⟨N,hN⟩ := threshold_distance A
  obtain ⟨M,hM⟩ := threshold_decay Z
  refine ⟨N+M,fun n hn => ?_⟩
  have hx : 1/(2:ℝ)^(n+7) ≤ 1 :=
    one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (one_le_pow₀ (by norm_num))
      |>.trans (by norm_num)
  exact final_step hA hp' hd hc hf (by omega) (by positivity) hx (by positivity)
    (hN n (by omega)) (hM n (by omega))

set_option maxHeartbeats 1800000 in
private theorem recover {m y T C : ℕ} (hy : 0 < y) (hy' : y ≤ 4*T^2)
    (hT : 4*C^3 < T) (hfull : ∀ q : ℕ, q.Prime → q ∣ m → q ∣ y)
    (htwo : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ ¬ r ∣ m ∧ ¬ s ∣ m ∧ r*s ∣ y)
    (hbig : ∀ r : ℕ, r.Prime → ¬ r ∣ m → r ∣ y → T ≤ C*r) :
    ∃ k s t : ℕ, 0 < k ∧ (∀ p : ℕ, p.Prime → (p ∣ k ↔ p ∣ m)) ∧
      s.Prime ∧ t.Prime ∧ ¬ s ∣ m ∧ ¬ t ∣ m ∧
      s ≤ t ∧ T ≤ C*s ∧ y=k*s*t := by
  obtain ⟨r,s,hr,hs,hrm,hsm,k,hk⟩ := htwo
  have hk' : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, mul_zero] at hk
    omega
  have hbr := hbig r hr hrm (by rw [hk]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hbs := hbig s hs hsm (by rw [hk]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hsupport : ∀ p : ℕ, p.Prime → (p ∣ k ↔ p ∣ m) := by
    intro p hp
    constructor
    · intro hpk
      by_contra hpm
      have hbp := hbig p hp hpm (by rw [hk]; exact dvd_mul_of_dvd_right hpk _)
      have hbk := hbp.trans (Nat.mul_le_mul_left C (Nat.le_of_dvd hk' hpk))
      have hT' : 0 < T := by omega
      have hbad : T^3 < T^3 := by
        calc
          T^3 = T*T*T := by ring
          _ ≤ (C*r)*(C*s)*(C*k) := Nat.mul_le_mul (Nat.mul_le_mul hbr hbs) hbk
          _ = C^3*y := by rw [hk]; ring
          _ ≤ C^3*(4*T^2) := Nat.mul_le_mul_left _ hy'
          _ = 4*C^3*T^2 := by ring
          _ < T*T^2 := Nat.mul_lt_mul_of_pos_right hT (by positivity)
          _ = T^3 := by ring
      exact (lt_irrefl _) hbad
    · intro hpm
      have hpy := hfull p hp hpm
      rw [hk,hp.dvd_mul,hp.dvd_mul] at hpy
      rcases hpy with (hpr | hps) | hpk
      · exact (hrm ((Nat.prime_dvd_prime_iff_eq hp hr).mp hpr ▸ hpm)).elim
      · exact (hsm ((Nat.prime_dvd_prime_iff_eq hp hs).mp hps ▸ hpm)).elim
      · exact hpk
  rcases le_total r s with h | h
  · exact ⟨k,r,s,hk',hsupport,hr,hs,hrm,hsm,h,hbr,by rw [hk]; ring⟩
  · exact ⟨k,s,r,hk',hsupport,hs,hr,hsm,hrm,h,hbs,by rw [hk]; ring⟩

set_option maxHeartbeats 1800000 in
private theorem mass_bound {T : ℕ} {s x : ℝ} {P S : Finset ℕ} (hT : 0 < T)
    (hs : 0 ≤ s) (h : ∀ y ∈ P, y ∈ S ∧ (y:ℝ)+x*T ≤ 16*(T:ℝ)^2) :
    s * P.card ≤ s * S.card ∧ (16*(T:ℝ) < x → s * P.card = 0) := by
  constructor
  · exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Finset.card_le_card fun y hy => (h y hy).1)) hs
  · intro hx
    have hT' : (0:ℝ) < T := by exact_mod_cast hT
    have he : P = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      linarith only [(h y hy).2,Nat.cast_nonneg (α := ℝ) y,mul_lt_mul_of_pos_right hx hT']
    rw [he,Finset.card_empty,Nat.cast_zero,mul_zero]

set_option maxHeartbeats 1800000 in
private theorem mass_union {n T : ℕ} (hT : 0 < T) (P D : Finset ℕ)
    (h : (n:ℝ)^2 * (((Nat.log 2 T:ℝ)+1)^2 / (T:ℝ)^2 * P.card +
      ((Nat.log 2 T:ℝ)+1)^2 / (T:ℝ)^2 * D.card) ≤ 1) :
    n^2 * (Nat.log 2 T + 1)^2 * (P ∪ D).card ≤ T^2 := by
  rw [← mul_add,div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ (by positivity),
    one_mul, ← mul_assoc] at h
  exact (Nat.mul_le_mul_left _ (Finset.card_union_le P D)).trans (by exact_mod_cast h)

set_option maxHeartbeats 1800000 in
private theorem delay_cap {y T : ℕ} {x : ℝ} (hT : 0 < T) (hx : x ≤ 1)
    (hy : y ≤ 4*T^2) : (y:ℝ) + x*T ≤ 16*(T:ℝ)^2 := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hy' : (y:ℝ) ≤ 4*(T:ℝ)^2 := by exact_mod_cast hy
  have h := mul_le_of_le_one_left (Nat.cast_nonneg T) hx
  nlinarith

set_option maxHeartbeats 1800000 in
private theorem delay_threshold {n y v T : ℕ} (h : 2^n*y + T ≤ 2^n*v) :
    (y:ℝ) + (1/2^n)*(T:ℝ) ≤ v := by
  have h' : (2:ℝ)^n*y + T ≤ (2:ℝ)^n*v := by exact_mod_cast h
  rw [div_mul_eq_mul_div,one_mul,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith only [h']

set_option maxHeartbeats 1800000 in
private theorem small_factor {k r T : ℕ} (h : 2^k*r < T) :
    (r:ℝ) ≤ (1/(2:ℝ)^k)*T := by
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast h.le

/-- A longer-distance estimate for missing support. -/
def H1 : Prop :=
  ∀ m B : ℕ, 1 < m → m.Coprime 2 →
    (∀ i : ℕ, B < a i →
      3 ≤ i ∧ (a (i-1) < a i ↔ m.Coprime (a i)) ∧
      (a i < a (i+1) ↔ m.Coprime (a (i+1))) ∧
      (a (i-1-1) < a (i-1) ↔ m.Coprime (a (i-1)))) →
    let full : ℕ → Prop := fun y => ∀ q : ℕ, q.Prime → q ∣ m → q ∣ y
    let two : ℕ → Prop := fun y => ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ ¬ r ∣ m ∧ ¬ s ∣ m ∧ r*s ∣ y
    let late : ℕ → ℝ → ℕ → Prop := fun T x y =>
        (y:ℝ) + x*T ≤ 16*(T:ℝ)^2 ∧
        ∃ i : ℕ, 3 ≤ i ∧ a (i-1) < a (i-2) ∧ a (i-1) < a i ∧
          (y:ℝ) + x*T ≤ a i ∧ (∀ j : ℕ, 1 ≤ j → j ≤ i → a j ≠ y)
    let P : ℕ → ℝ → Finset ℕ := fun T x =>
      (Icc 1 (16*T^2)).filter fun y => late T x y ∧
        (¬ full y ∨ (¬ two y ∧ ∃ r : ℕ, r.Prime ∧ ¬ r ∣ m ∧ r ∣ y ∧ r ≤ 2*T))
    let D : ℕ → ℝ → ℝ → Finset ℕ := fun T x z =>
      (Icc 1 (16*T^2)).filter fun y => late T x y ∧ full y ∧ two y ∧
        ∃ r : ℕ, r.Prime ∧ ¬ r ∣ m ∧ r ∣ y ∧ (r:ℝ) ≤ z*T
    let scale : ℕ → ℝ := fun T => ((Nat.log 2 T : ℝ) + 1)^2 / (T:ℝ)^2
    let p : ℕ → ℝ → ℝ := fun T x => scale T * (P T x).card
    let d : ℕ → ℝ → ℝ → ℝ := fun T x z => scale T * (D T x z).card
    ∀ A : ℝ, 1 ≤ A →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k →
      let g := (k:ℝ)⁻¹
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, ∃ K : ℝ, 1 ≤ K ∧
        ∀ x : ℝ, 0 < x → p T x ≤
          ε * (K^g * (p T (K*x) + d T (K*x) (K*x/A)) + ((x^100)⁻¹ + (x^g)⁻¹))

/-- A descent estimate with moving prime cutoff. -/
def H2 : Prop :=
  ∀ m B : ℕ, 1 < m → m.Coprime 2 →
    (∀ i : ℕ, B < a i →
      3 ≤ i ∧ (a (i-1) < a i ↔ m.Coprime (a i)) ∧
      (a i < a (i+1) ↔ m.Coprime (a (i+1))) ∧
      (a (i-1-1) < a (i-1) ↔ m.Coprime (a (i-1)))) →
    let full : ℕ → Prop := fun y => ∀ q : ℕ, q.Prime → q ∣ m → q ∣ y
    let two : ℕ → Prop := fun y => ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ ¬ r ∣ m ∧ ¬ s ∣ m ∧ r*s ∣ y
    let late : ℕ → ℝ → ℕ → Prop := fun T x y =>
        (y:ℝ) + x*T ≤ 16*(T:ℝ)^2 ∧
        ∃ i : ℕ, 3 ≤ i ∧ a (i-1) < a (i-2) ∧ a (i-1) < a i ∧
          (y:ℝ) + x*T ≤ a i ∧ (∀ j : ℕ, 1 ≤ j → j ≤ i → a j ≠ y)
    let P : ℕ → ℝ → Finset ℕ := fun T x =>
      (Icc 1 (16*T^2)).filter fun y => late T x y ∧
        (¬ full y ∨ (¬ two y ∧ ∃ r : ℕ, r.Prime ∧ ¬ r ∣ m ∧ r ∣ y ∧ r ≤ 2*T))
    let D : ℕ → ℝ → ℝ → Finset ℕ := fun T x z =>
      (Icc 1 (16*T^2)).filter fun y => late T x y ∧ full y ∧ two y ∧
        ∃ r : ℕ, r.Prime ∧ ¬ r ∣ m ∧ r ∣ y ∧ (r:ℝ) ≤ z*T
    let scale : ℕ → ℝ := fun T => ((Nat.log 2 T : ℝ) + 1)^2 / (T:ℝ)^2
    let p : ℕ → ℝ → ℝ := fun T x => scale T * (P T x).card
    let d : ℕ → ℝ → ℝ → ℝ := fun T x z => scale T * (D T x z).card
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → 1 ≤ A →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k →
      let g := (k:ℝ)⁻¹
      ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∀ x : ℝ, 0 < x →
        d T x (x/A) ≤ 3/5 * d T (1999/2000*x) (1999/2000*x/A)
          + 2 * p T (1/10000*x) + p T (1999/2000*x) + C * ((x^100)⁻¹ + (x^g)⁻¹)

/-- A descent estimate at each fixed distance and prime cutoff. -/
def H3 : Prop :=
  ∀ m B : ℕ, 1 < m → m.Coprime 2 →
    (∀ i : ℕ, B < a i →
      3 ≤ i ∧ (a (i-1) < a i ↔ m.Coprime (a i)) ∧
      (a i < a (i+1) ↔ m.Coprime (a (i+1))) ∧
      (a (i-1-1) < a (i-1) ↔ m.Coprime (a (i-1)))) →
    let full : ℕ → Prop := fun y => ∀ q : ℕ, q.Prime → q ∣ m → q ∣ y
    let two : ℕ → Prop := fun y => ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ ¬ r ∣ m ∧ ¬ s ∣ m ∧ r*s ∣ y
    let late : ℕ → ℝ → ℕ → Prop := fun T x y =>
        (y:ℝ) + x*T ≤ 16*(T:ℝ)^2 ∧
        ∃ i : ℕ, 3 ≤ i ∧ a (i-1) < a (i-2) ∧ a (i-1) < a i ∧
          (y:ℝ) + x*T ≤ a i ∧ (∀ j : ℕ, 1 ≤ j → j ≤ i → a j ≠ y)
    let P : ℕ → ℝ → Finset ℕ := fun T x =>
      (Icc 1 (16*T^2)).filter fun y => late T x y ∧
        (¬ full y ∨ (¬ two y ∧ ∃ r : ℕ, r.Prime ∧ ¬ r ∣ m ∧ r ∣ y ∧ r ≤ 2*T))
    let D : ℕ → ℝ → ℝ → Finset ℕ := fun T x z =>
      (Icc 1 (16*T^2)).filter fun y => late T x y ∧ full y ∧ two y ∧
        ∃ r : ℕ, r.Prime ∧ ¬ r ∣ m ∧ r ∣ y ∧ (r:ℝ) ≤ z*T
    let scale : ℕ → ℝ := fun T => ((Nat.log 2 T : ℝ) + 1)^2 / (T:ℝ)^2
    let p : ℕ → ℝ → ℝ := fun T x => scale T * (P T x).card
    let d : ℕ → ℝ → ℝ → ℝ := fun T x z => scale T * (D T x z).card
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → 1 ≤ A →
    ∀ x z : ℝ, 0 < x → 0 < z → A*z ≤ x →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
        d T x z ≤ 3/5 * d T (1999/2000*x) z
          + 2 * p T (1/10000*x) + p T (1999/2000*x) + ε

theorem main : H1 → H2 → H3 → OMA.R_oeis_a387231_c2_R3.H4 := by
  intro h₁ h₂ h₃ m B hm hm' hcut
  let full : ℕ → Prop := fun y => ∀ q : ℕ, q.Prime → q ∣ m → q ∣ y
  let two : ℕ → Prop := fun y => ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ ¬ r ∣ m ∧ ¬ s ∣ m ∧ r*s ∣ y
  let late : ℕ → ℝ → ℕ → Prop := fun T x y =>
      (y:ℝ) + x*T ≤ 16*(T:ℝ)^2 ∧
        ∃ i : ℕ, 3 ≤ i ∧ a (i-1) < a (i-2) ∧ a (i-1) < a i ∧
          (y:ℝ) + x*T ≤ a i ∧ (∀ j : ℕ, 1 ≤ j → j ≤ i → a j ≠ y)
  let P : ℕ → ℝ → Finset ℕ := fun T x =>
    (Icc 1 (16*T^2)).filter fun y => late T x y ∧
      (¬ full y ∨ (¬ two y ∧ ∃ r : ℕ, r.Prime ∧ ¬ r ∣ m ∧ r ∣ y ∧ r ≤ 2*T))
  let D : ℕ → ℝ → ℝ → Finset ℕ := fun T x z =>
    (Icc 1 (16*T^2)).filter fun y => late T x y ∧ full y ∧ two y ∧
      ∃ r : ℕ, r.Prime ∧ ¬ r ∣ m ∧ r ∣ y ∧ (r:ℝ) ≤ z*T
  let scale : ℕ → ℝ := fun T => ((Nat.log 2 T : ℝ) + 1)^2 / (T:ℝ)^2
  let p : ℕ → ℝ → ℝ := fun T x => scale T * (P T x).card
  let d : ℕ → ℝ → ℝ → ℝ := fun T x z => scale T * (D T x z).card
  let S : ℕ → Finset ℕ := fun T => Icc 1 (16*T^2)
  have hs : ∀ T, 0 ≤ scale T := by
    intro T
    unfold scale
    positivity
  have hp : ∀ T x, 0 ≤ p T x := fun T x =>
    mul_nonneg (hs T) (Nat.cast_nonneg _)
  have hd : ∀ T x z, 0 ≤ d T x z := fun T x z =>
    mul_nonneg (hs T) (Nat.cast_nonneg _)
  have hpb : ∀ T : ℕ, 0 < T → ∃ L C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 0 < x → p T x ≤ C ∧ (L < x → p T x = 0) := by
    intro T hT
    refine ⟨16*(T:ℝ),scale T*(S T).card,mul_nonneg (hs T) (Nat.cast_nonneg _),?_⟩
    intro x _
    apply mass_bound (P := P T x) hT (hs T)
    intro y hy
    obtain ⟨hS,hlate,_⟩ := Finset.mem_filter.mp hy
    exact ⟨hS,hlate.1⟩
  have hdb : ∀ T : ℕ, 0 < T → ∃ L C : ℝ, 0 ≤ C ∧
      ∀ x z : ℝ, 0 < x → d T x z ≤ C ∧ (L < x → d T x z = 0) := by
    intro T hT
    refine ⟨16*(T:ℝ),scale T*(S T).card,mul_nonneg (hs T) (Nat.cast_nonneg _),?_⟩
    intro x z _
    apply mass_bound (P := D T x z) hT (hs T)
    intro y hy
    obtain ⟨hS,hlate,_⟩ := Finset.mem_filter.mp hy
    exact ⟨hS,hlate.1⟩
  have hmono : ∀ T x z z', z ≤ z' → d T x z ≤ d T x z' := by
    intro T x z z' hzz
    apply mul_le_mul_of_nonneg_left _ (hs T)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hS,hl,hf,ht,r,hr,hrm,hry,hsmall⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hS,hl,hf,ht,r,hr,hrm,hry,
      hsmall.trans (mul_le_mul_of_nonneg_right hzz (Nat.cast_nonneg _))⟩
  obtain ⟨N,hN⟩ := analytic hp hd hpb hdb hmono
    (h₁ m B hm hm' hcut) (h₂ m B hm hm' hcut) (h₃ m B hm hm' hcut)
  refine ⟨N,?_⟩
  intro n hn
  let x := 1/(2:ℝ)^(n+7)
  let z := 1/(2:ℝ)^(n+n/2)
  have hx : x ≤ 1 := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(n+7))).mpr
    (by rw [one_mul]; exact one_le_pow₀ (by norm_num))
  obtain ⟨Y,hY⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (4*(2^(n+n/2))^3:ℕ)).and (hN n hn))
  refine ⟨Y,?_⟩
  intro T hYT
  obtain ⟨hT,hbound⟩ := hY T hYT.le
  have hT' : 0 < T := by omega
  refine ⟨P T x ∪ D T x z,mass_union hT' (P T x) (D T x z) hbound,?_⟩
  intro y r i hy hy' hr hr' hrm hry hi hfall hrise hdelay hfresh
  have hS : y ∈ Icc 1 (16*T^2) := Finset.mem_Icc.mpr ⟨hy,by omega⟩
  have hl : late T x y := ⟨delay_cap hT' hx hy',i,hi,hfall,hrise,
    delay_threshold hdelay,hfresh⟩
  by_cases he : y ∈ P T x ∪ D T x z
  · exact Or.inl he
  right
  have hP : y ∉ P T x := fun h => he (Finset.mem_union.mpr (.inl h))
  have hD : y ∉ D T x z := fun h => he (Finset.mem_union.mpr (.inr h))
  have hf : full y := by
    by_contra h
    exact hP (Finset.mem_filter.mpr ⟨hS,hl,.inl h⟩)
  have ht : two y := by
    by_contra h
    exact hP (Finset.mem_filter.mpr ⟨hS,hl,.inr ⟨h,r,hr,hrm,hry,hr'⟩⟩)
  apply recover hy hy' hT hf ht
  intro q hq hqm hqy
  by_contra! hq'
  exact hD (Finset.mem_filter.mpr ⟨hS,hl,hf,ht,q,hq,hqm,hqy,small_factor hq'⟩)

end OMA.R_oeis_a387231_c2_R3_H4_R1
