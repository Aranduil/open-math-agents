import OMAStatements.S_oeis_a273110_c2
import Mathlib

/-!
# A273110 (part (i)): reduction to residual squarefree cases and large odd-prime lifts

Conjecture (i) of Zhi-Wei Sun for OEIS A273110 states that every positive integer `n` has a
representation `n = x^2 + y^2 + z^2 + w^2` with `0 < y`, `z ≤ y`, `z ≤ w`, and
`(x + 4y + 4z)^2 + (9x + 3y + 3z)^2` a square, and that a unique representation occurs only for
`n = 4^k * m` with `m ∈ {1, 7, 23, 31, 39, 47, 55, 71, 79, 119, 151, 191, 311, 671}`.

What is proved unconditionally here:
* Scaling invariance (`rep_dilate`, `rep_scale_exists`, `rep_scale_two`) reduces to squarefree
  cores `m` (plus odd squares and odd-prime lifts of the 13 odd listed seeds).
* Every squarefree `m > 1` with `m % 8 ≠ 7` has at least two distinct representations (using the
  three-square theorem and the `x = 0` / `x = y + z` families).
* Every odd square `s^2` (`s > 1`) has at least two distinct representations.
* Every `m ≡ 15 (mod 24)` such that `m / 3` is a composite product of primes `≡ 1 (mod 4)` has at
  least two distinct representations via `2*((A-B)^2+(A-B)*B+B^2) + (A+B)^2 = 3*(A^2+B^2)` and
  Brahmagupta–Fibonacci composition.
* Every `m ≡ 7 (mod 8)` with `m < 32768` outside the 13 listed seeds has at least two distinct
  kernel-checked representations (packed witness table plus three explicit witnesses using the
  `x / (y + z) = 7 / 23` ratio for `455`, `551`, `559`).
* Every odd-prime lift `p^2 * m` of all 13 listed seeds is certified primitive for all 96 odd primes
  `3 ≤ p ≤ 509` (packed witness table), and for all primes `p > 509` with `p ≡ 1 (mod 3)` on the
  11 seeds satisfying `y₀^2 + y₀*z₀ + z₀^2 ≤ 3*w₀^2` via Eisenstein norm lifting.

Remaining mutually disjoint hypotheses:
* `H1`: two distinct canonical `x = y + z` triples for squarefree `m > 32767`, `m ≡ 7 (mod 8)`, `3 ∤ m`.
* `H2`: two distinct canonical `x = y + z` triples for residual squarefree `m > 32767`, `m ≡ 15 (mod 24)`.
* `H3`: one primitive canonical `x = y + z` lift of `p^2 * m` for primes `p > 509` not covered by Eisenstein lifting.

Credits: `@thatoneguy006` and `@keiichisince1986-bot` (statement), `@PianothShaveck` (`firstPositive` /
`oddNorm` three-square helpers), Juan Pablo Traverso Gianini (`ThreeSquares`, Apache-2.0 below).
-/

namespace OMA.R_oeis_a273110_c2_R1

open OMA.S_oeis_a273110_c2


/-
Adapted from Minkowski, Unimodular, Construct and Arith at
https://github.com/jtraverso/three-squares-gauss-legendre/tree/783ec66b0db2ff2acf75cc2cd22a9e69737411b5
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Apache License, Version 2.0, reproduced at the end of this file.
Changes for this reduction: combined modules, localized intermediate forms,
adapted to Lean 4.33.1 and used only the necessary sufficient direction.
-/

lemma rep_zero_x {n y z w : ℕ} (hy : 0 < y) (hzy : z ≤ y) (hzw : z ≤ w)
    (hn : n = y ^ 2 + z ^ 2 + w ^ 2) : Represents n (0, y, z, w) := by
  refine ⟨hy, hzy, hzw, ?_, 5 * (y + z), ?_⟩
  · omega
  · ring

lemma rep_eq_x {n y z w : ℕ} (hy : 0 < y) (hzy : z ≤ y) (hzw : z ≤ w)
    (hn : n = 2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2) : Represents n (y + z, y, z, w) := by
  refine ⟨hy, hzy, hzw, ?_, 13 * (y + z), ?_⟩
  · linarith
  · ring

lemma rep_dilate {n x y z w s : ℕ} (hs : 0 < s) (h : Represents n (x, y, z, w)) :
    Represents (s ^ 2 * n) (s * x, s * y, s * z, s * w) := by
  obtain ⟨hy, hzy, hzw, hn, r, hr⟩ := h
  refine ⟨Nat.mul_pos hs hy, Nat.mul_le_mul_left s hzy, Nat.mul_le_mul_left s hzw, ?_, s * r, ?_⟩
  · rw [hn]; ring
  · linear_combination s ^ 2 * hr

lemma rep_scale_exists {n s : ℕ} (hs : 0 < s) (h : ∃ v, Represents n v) :
    ∃ v, Represents (s ^ 2 * n) v := by
  obtain ⟨⟨x, y, z, w⟩, hv⟩ := h
  exact ⟨_, rep_dilate hs hv⟩

lemma rep_scale_two {n s : ℕ} (hs : 0 < s) (h : ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents n v₁ ∧ Represents n v₂) :
    (∃ v, Represents (s ^ 2 * n) v) ∧ ¬ ∃! v, Represents (s ^ 2 * n) v := by
  obtain ⟨⟨x1, y1, z1, w1⟩, ⟨x2, y2, z2, w2⟩, hne, h1, h2⟩ := h
  have h1' := rep_dilate hs h1
  have h2' := rep_dilate hs h2
  refine ⟨⟨_, h1'⟩, ?_⟩
  intro hu
  have heq := hu.unique h1' h2'
  apply hne
  have hx : s * x1 = s * x2 := congrArg (fun v => v.1) heq
  have hy : s * y1 = s * y2 := congrArg (fun v => v.2.1) heq
  have hz : s * z1 = s * z2 := congrArg (fun v => v.2.2.1) heq
  have hw : s * w1 = s * w2 := congrArg (fun v => v.2.2.2) heq
  have hs0 : s ≠ 0 := by omega
  simp [Nat.eq_of_mul_eq_mul_left hs hx, Nat.eq_of_mul_eq_mul_left hs hy,
        Nat.eq_of_mul_eq_mul_left hs hz, Nat.eq_of_mul_eq_mul_left hs hw]

namespace ThreeSquares

open MeasureTheory Matrix Real

theorem symm_entries {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) :
    A 1 0 = A 0 1 ∧ A 2 0 = A 0 2 ∧ A 2 1 = A 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun (congrFun hA 0) 1; simpa [transpose_apply] using this
  · have := congrFun (congrFun hA 0) 2; simpa [transpose_apply] using this
  · have := congrFun (congrFun hA 1) 2; simpa [transpose_apply] using this

theorem qf_expand {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x : Fin 3 → ℤ) :
    (x ⬝ᵥ (A *ᵥ x)) = A 0 0 * x 0 ^ 2 + A 1 1 * x 1 ^ 2 + A 2 2 * x 2 ^ 2 + 2 * A 0 1 * x 0 * x 1 +
      2 * A 0 2 * x 0 * x 2 + 2 * A 1 2 * x 1 * x 2 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp only [dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

theorem det_expand {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) :
    A.det = A 0 0 * A 1 1 * A 2 2 + 2 * A 0 1 * A 0 2 * A 1 2 - A 0 0 * A 1 2 ^ 2 -
      A 0 1 ^ 2 * A 2 2 - A 0 2 ^ 2 * A 1 1 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  rw [det_fin_three, h10, h20, h21]
  ring

/-- The leading minors of a positive definite integral form are positive. -/
theorem minors_pos {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < (x ⬝ᵥ (A *ᵥ x))) :
    0 < A 0 0 ∧ 0 < A 0 0 * A 1 1 - A 0 1 ^ 2 := by
  have h1 := hpos ![1, 0, 0] (by intro h; have := congrFun h 0; simp at this)
  rw [qf_expand hA] at h1
  simp at h1
  refine ⟨h1, ?_⟩
  have h2 := hpos ![-A 0 1, A 0 0, 0] (by
    intro h; have := congrFun h 1; simp at this; omega)
  rw [qf_expand hA] at h2
  simp at h2
  have key : 0 < A 0 0 * (A 0 0 * A 1 1 - A 0 1 ^ 2) := by nlinarith
  exact pos_of_mul_pos_right key h1.le

set_option maxHeartbeats 4000000 in
-- the `LDLᵀ` identity and the volume computation exceed the default heartbeat budget
/-- **A small value.** A positive definite integral ternary form of determinant at most `2` takes a
value smaller than `2` at a nonzero integer vector. -/
theorem exists_qf_lt_two {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < (x ⬝ᵥ (A *ᵥ x))) (hdet : 0 < A.det) (hdet2 : A.det ≤ 2) :
    ∃ x : Fin 3 → ℤ, x ≠ 0 ∧ (x ⬝ᵥ (A *ᵥ x)) < 2 := by
  let qr (A : Matrix (Fin 3) (Fin 3) ℤ) (y : Fin 3 → ℝ) : ℝ :=
    (A 0 0 : ℝ) * y 0 ^ 2 + (A 1 1 : ℝ) * y 1 ^ 2 + (A 2 2 : ℝ) * y 2 ^ 2 +
      2 * (A 0 1 : ℝ) * y 0 * y 1 + 2 * (A 0 2 : ℝ) * y 0 * y 2 + 2 * (A 1 2 : ℝ) * y 1 * y 2

  have qr_intCast {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x : Fin 3 → ℤ) :
      qr A (fun i => (x i : ℝ)) = (((x ⬝ᵥ (A *ᵥ x)) : ℤ) : ℝ) := by
    rw [qf_expand hA]
    simp only [qr]
    push_cast
    ring

  have qr_neg (A : Matrix (Fin 3) (Fin 3) ℤ) (y : Fin 3 → ℝ) : qr A (-y) = qr A y := by
    simp only [qr, Pi.neg_apply]
    ring

  obtain ⟨ha0, hM0⟩ := minors_pos hA hpos
  rw [det_expand hA] at hdet hdet2
  have ha : (0 : ℝ) < (A 0 0 : ℝ) := by exact_mod_cast ha0
  have hM : (0 : ℝ) < (A 0 0 : ℝ) * (A 1 1 : ℝ) - (A 0 1 : ℝ) ^ 2 := by exact_mod_cast hM0
  have hD : (0 : ℝ) < (A 0 0 : ℝ) * (A 1 1 : ℝ) * (A 2 2 : ℝ) +
      2 * (A 0 1 : ℝ) * (A 0 2 : ℝ) * (A 1 2 : ℝ) - (A 0 0 : ℝ) * (A 1 2 : ℝ) ^ 2 -
      (A 0 1 : ℝ) ^ 2 * (A 2 2 : ℝ) - (A 0 2 : ℝ) ^ 2 * (A 1 1 : ℝ) := by exact_mod_cast hdet
  have hD2 : (A 0 0 : ℝ) * (A 1 1 : ℝ) * (A 2 2 : ℝ) +
      2 * (A 0 1 : ℝ) * (A 0 2 : ℝ) * (A 1 2 : ℝ) - (A 0 0 : ℝ) * (A 1 2 : ℝ) ^ 2 -
      (A 0 1 : ℝ) ^ 2 * (A 2 2 : ℝ) - (A 0 2 : ℝ) ^ 2 * (A 1 1 : ℝ) ≤ 2 := by exact_mod_cast hdet2
  set a : ℝ := (A 0 0 : ℝ) with ha_def
  set b : ℝ := (A 0 1 : ℝ) with hb_def
  set c : ℝ := (A 0 2 : ℝ) with hc_def
  set d : ℝ := (A 1 1 : ℝ) with hd_def
  set e : ℝ := (A 1 2 : ℝ) with he_def
  set f : ℝ := (A 2 2 : ℝ) with hf_def
  set M : ℝ := a * d - b ^ 2 with hM_def
  set D : ℝ := a * d * f + 2 * b * c * e - a * e ^ 2 - b ^ 2 * f - c ^ 2 * d with hD_def
  -- the `LDLᵀ` decomposition
  have hldl : ∀ y : Fin 3 → ℝ, qr A y = a * (y 0 + b / a * y 1 + c / a * y 2) ^ 2 +
      M / a * (y 1 + (a * e - b * c) / M * y 2) ^ 2 + D / M * y 2 ^ 2 := by
    intro y
    simp only [qr]
    rw [← ha_def, ← hb_def, ← hc_def, ← hd_def, ← he_def, ← hf_def]
    field_simp
    rw [hM_def, hD_def]
    ring
  have hqr_nonneg : ∀ y, 0 ≤ qr A y := by
    intro y
    rw [hldl]
    have h1 : 0 ≤ M / a := div_nonneg hM.le ha.le
    have h2 : 0 ≤ D / M := div_nonneg hD.le hM.le
    positivity
  -- the linear map
  set s₁ := Real.sqrt a
  set s₂ := Real.sqrt (M / a)
  set s₃ := Real.sqrt (D / M)
  have hs₁ : s₁ ^ 2 = a := Real.sq_sqrt ha.le
  have hs₂ : s₂ ^ 2 = M / a := Real.sq_sqrt (div_nonneg hM.le ha.le)
  have hs₃ : s₃ ^ 2 = D / M := Real.sq_sqrt (div_nonneg hD.le hM.le)
  let T : Matrix (Fin 3) (Fin 3) ℝ :=
    !![s₁, s₁ * (b / a), s₁ * (c / a); 0, s₂, s₂ * ((a * e - b * c) / M); 0, 0, s₃]
  have hT : ∀ y : Fin 3 → ℝ, ∑ i, (T *ᵥ y) i ^ 2 = qr A y := by
    intro y
    rw [hldl]
    have hsum : ∑ i, (T *ᵥ y) i ^ 2 = s₁ ^ 2 * (y 0 + b / a * y 1 + c / a * y 2) ^ 2 +
        s₂ ^ 2 * (y 1 + (a * e - b * c) / M * y 2) ^ 2 + s₃ ^ 2 * y 2 ^ 2 := by
      simp [T, mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hsum, hs₁, hs₂, hs₃]
  have hdetT : T.det = s₁ * s₂ * s₃ := by
    simp [T, det_fin_three]
  have hs_pos : 0 < s₁ * s₂ * s₃ := by
    have := Real.sqrt_pos.mpr ha
    have := Real.sqrt_pos.mpr (div_pos hM ha)
    have := Real.sqrt_pos.mpr (div_pos hD hM)
    positivity
  have hdetT_sq : (s₁ * s₂ * s₃) ^ 2 = D := by
    rw [mul_pow, mul_pow, hs₁, hs₂, hs₃]
    field_simp
  -- the convex body
  set S : Set (Fin 3 → ℝ) := {y | qr A y < 2} with hS
  set B : Set (Fin 3 → ℝ) := {z | (∑ i, |z i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) < Real.sqrt 2} with hB
  have hSB : S = (Matrix.toLin' T) ⁻¹' B := by
    ext y
    simp only [hS, hB, Set.mem_ofPred_eq, Set.mem_preimage, Matrix.toLin'_apply]
    have hsum : ∑ i, |(T *ᵥ y) i| ^ (2 : ℝ) = qr A y := by
      rw [← hT]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.rpow_two, sq_abs]
    rw [hsum, ← Real.sqrt_eq_rpow, Real.sqrt_lt_sqrt_iff (hqr_nonneg y)]
  have hvolB : volume B = ENNReal.ofReal (Real.sqrt 2 ^ 3 * (4 * π / 3)) := by
    rw [hB, MeasureTheory.volume_sum_rpow_lt (Fin 3) (by norm_num : (1 : ℝ) ≤ 2) (Real.sqrt 2)]
    simp only [Fintype.card_fin]
    have g1 : Real.Gamma (1 / 2 + 1) = Real.sqrt π / 2 := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
    have g2 : Real.Gamma ((3 : ℕ) / 2 + 1) = 3 * Real.sqrt π / 4 := by
      rw [show ((3 : ℕ) : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), g1]
      ring
    rw [g1, g2, ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpi : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
    have hpi0 : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
    field_simp
    exact hpi
  have hdet0 : LinearMap.det (Matrix.toLin' T) ≠ 0 := by
    rw [LinearMap.det_toLin', hdetT]; exact hs_pos.ne'
  have hvolS : volume S = ENNReal.ofReal ((s₁ * s₂ * s₃)⁻¹ * (Real.sqrt 2 ^ 3 * (4 * π / 3))) := by
    rw [hSB, MeasureTheory.Measure.addHaar_preimage_linearMap _ hdet0, hvolB,
      LinearMap.det_toLin', hdetT, abs_of_pos (inv_pos.mpr hs_pos),
      ← ENNReal.ofReal_mul (inv_pos.mpr hs_pos).le]
  -- the volume exceeds `8`
  have hbig : (8 : ℝ) < (s₁ * s₂ * s₃)⁻¹ * (Real.sqrt 2 ^ 3 * (4 * π / 3)) := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hle : s₁ * s₂ * s₃ ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq hs_pos.le, hdetT_sq]
      exact Real.sqrt_le_sqrt hD2
    rw [inv_mul_eq_div, lt_div_iff₀ hs_pos]
    have hpi := Real.pi_gt_three
    calc 8 * (s₁ * s₂ * s₃) ≤ 8 * Real.sqrt 2 := by linarith
      _ < Real.sqrt 2 ^ 3 * (4 * π / 3) := by
        rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, h2]
        nlinarith
  -- Minkowski
  have hconv : Convex ℝ S := by
    have hcvx : ConvexOn ℝ Set.univ (qr A) := by
      refine ⟨convex_univ, fun y _ z _ s t hs ht hst => ?_⟩
      have key : s * qr A y + t * qr A z - qr A (s • y + t • z) = s * t * qr A (y - z) := by
        have ht' : t = 1 - s := by linarith
        subst ht'
        simp only [qr, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      have := hqr_nonneg (y - z)
      simp only [smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg hs ht) this]
    have := hcvx.convex_lt 2
    simpa [hS] using this
  have hsymm : ∀ y ∈ S, -y ∈ S := by
    intro y hy
    simp only [hS, Set.mem_ofPred_eq] at hy ⊢
    rwa [qr_neg]
  let L := (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have hmemL : ∀ m : Fin 3 → ℤ, (fun i => (m i : ℝ)) ∈ L := fun m =>
    ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mpr (fun i => ⟨m i, by simp⟩)
  have hcoordL : ∀ x : L, ∀ i, ∃ m : ℤ, (m : ℝ) = (x : Fin 3 → ℝ) i := by
    intro x i
    obtain ⟨m, hm⟩ := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mp x.2 i
    exact ⟨m, by simpa [Pi.basisFun_repr] using hm⟩
  have : Countable L := by
    refine Function.Surjective.countable (f := fun m : Fin 3 → ℤ => (⟨_, hmemL m⟩ : L)) ?_
    intro x
    choose m hm using hcoordL x
    exact ⟨m, Subtype.ext (funext fun i => hm i)⟩
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have : Matrix.of (Pi.basisFun ℝ (Fin 3)) = 1 := by
      ext i j
      simp [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [this, det_one, abs_one, ENNReal.ofReal_one]
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [hF, Module.finrank_fin_fun, one_mul, hvolS]
    rw [show (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hbig
  obtain ⟨x, hx0, hxS⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund hsymm hconv hvol
  -- an integer vector
  choose m hm using hcoordL x
  refine ⟨m, ?_, ?_⟩
  · intro h0
    apply hx0
    ext i
    have := hm i
    rw [h0] at this
    simp only [Pi.zero_apply, Int.cast_zero] at this
    rw [← this]
    rfl
  · have hx : (x : Fin 3 → ℝ) = fun i => (m i : ℝ) := funext fun i => (hm i).symm
    have h := hxS
    simp only [hS, Set.mem_ofPred_eq] at h
    rw [hx, qr_intCast hA] at h
    exact_mod_cast h

end ThreeSquares

namespace ThreeSquares

open Matrix

theorem bf_symm {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x y : Fin 3 → ℤ) :
    (x ⬝ᵥ (A *ᵥ y)) = (y ⬝ᵥ (A *ᵥ x)) := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp only [dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring


theorem det_add_vecMulVec (A : Matrix (Fin 3) (Fin 3) ℤ) (c : Fin 3 → ℤ) :
    (A + vecMulVec c c).det = A.det + c ⬝ᵥ (adjugate A *ᵥ c) := by
  simp [det_fin_three, adjugate_fin_three, vecMulVec_apply, dotProduct, mulVec,
    Fin.sum_univ_three]
  ring

theorem cr_dot_left (u v : Fin 3 → ℤ) : u ⬝ᵥ ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] = 0 := by
  simp [dotProduct, Fin.sum_univ_three]
  ring

theorem cr_dot_right (u v : Fin 3 → ℤ) : v ⬝ᵥ ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] = 0 := by
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- `(v₁ × v₂)ᵀ adj(A) (v₁ × v₂)` is the Gram determinant of `v₁, v₂`. -/
theorem cr_adj_cr {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (v₁ v₂ : Fin 3 → ℤ) :
    ![v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1, v₁ 2 * v₂ 0 - v₁ 0 * v₂ 2, v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0] ⬝ᵥ (adjugate A *ᵥ ![v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1, v₁ 2 * v₂ 0 - v₁ 0 * v₂ 2, v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0]) = (v₁ ⬝ᵥ (A *ᵥ v₁)) * (v₂ ⬝ᵥ (A *ᵥ v₂)) - (v₁ ⬝ᵥ (A *ᵥ v₂)) ^ 2 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp [adjugate_fin_three, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

/-- `A (adj(A) u) = u` for `det A = 1`. -/
theorem mulVec_adjugate_mulVec {A : Matrix (Fin 3) (Fin 3) ℤ} (hdet : A.det = 1)
    (u : Fin 3 → ℤ) : A *ᵥ (adjugate A *ᵥ u) = u := by
  rw [mulVec_mulVec, mul_adjugate, hdet, one_smul, one_mulVec]

set_option maxHeartbeats 4000000 in
-- the construction of the orthonormal basis exceeds the default heartbeat budget
/-- **Unimodular ternary forms.** A positive definite integral ternary form of determinant `1` has
matrix `Pᵀ P` for an integer matrix `P`. -/
theorem exists_eq_transpose_mul {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < (x ⬝ᵥ (A *ᵥ x))) (hdet : A.det = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, A = Pᵀ * P := by
  -- a vector of norm one
  obtain ⟨v₁, hv₁0, hv₁⟩ := exists_qf_lt_two hA hpos (by rw [hdet]; norm_num)
    (by rw [hdet]; norm_num)
  have hq₁ : (v₁ ⬝ᵥ (A *ᵥ v₁)) = 1 := by have := hpos v₁ hv₁0; omega
  -- a second one, orthogonal to the first
  set c := A *ᵥ v₁ with hc
  set A' := A + vecMulVec c c with hA'def
  have hA' : A'ᵀ = A' := by
    rw [hA'def, transpose_add, hA, transpose_vecMulVec]
  have hcx : ∀ x, c ⬝ᵥ x = (v₁ ⬝ᵥ (A *ᵥ x)) := by
    intro x
    rw [hc, bf_symm hA, dotProduct_comm]
  have hqA' : ∀ x, (x ⬝ᵥ (A' *ᵥ x)) = (x ⬝ᵥ (A *ᵥ x)) + (c ⬝ᵥ x) ^ 2 := by
    intro x
    simp [hA'def, dotProduct, mulVec, vecMulVec_apply,
      Fin.sum_univ_three]
    ring
  have hposA' : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < (x ⬝ᵥ (A' *ᵥ x)) := by
    intro x hx
    rw [hqA']
    have := hpos x hx
    positivity
  have hdetA' : A'.det = 2 := by
    rw [hA'def, det_add_vecMulVec, hdet, hc, mulVec_mulVec, adjugate_mul, hdet, one_smul,
      one_mulVec, dotProduct_comm, hq₁]
    norm_num
  obtain ⟨v₂, hv₂0, hv₂⟩ := exists_qf_lt_two hA' hposA' (by rw [hdetA']; norm_num)
    (by rw [hdetA'])
  rw [hqA'] at hv₂
  have hq₂pos := hpos v₂ hv₂0
  set t := (c ⬝ᵥ v₂) ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg _
  have hq₂ : (v₂ ⬝ᵥ (A *ᵥ v₂)) = 1 := by omega
  have hb₁₂ : (v₁ ⬝ᵥ (A *ᵥ v₂)) = 0 := by
    have : t = 0 := by omega
    rw [ht] at this
    rw [← hcx]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  -- the third vector
  set u := ![v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1, v₁ 2 * v₂ 0 - v₁ 0 * v₂ 2, v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0] with hu
  set w := adjugate A *ᵥ u with hw
  have hAw : A *ᵥ w = u := mulVec_adjugate_mulVec hdet u
  have hbw : ∀ v, (v ⬝ᵥ (A *ᵥ w)) = v ⬝ᵥ u := by
    intro v; rw [hAw]
  have hw₁ : (v₁ ⬝ᵥ (A *ᵥ w)) = 0 := by rw [hbw, hu, cr_dot_left]
  have hw₂ : (v₂ ⬝ᵥ (A *ᵥ w)) = 0 := by rw [hbw, hu, cr_dot_right]
  have hqw : (w ⬝ᵥ (A *ᵥ w)) = 1 := by
    rw [hbw, hw, dotProduct_comm, hu, cr_adj_cr hA, hq₁, hq₂, hb₁₂]
    norm_num
  -- the basis matrix
  let cols : Fin 3 → Fin 3 → ℤ := ![v₁, v₂, w]
  let V : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => cols j i
  have hentry : ∀ j k, (Vᵀ * A * V) j k = (cols j ⬝ᵥ (A *ᵥ cols k)) := by
    intro j k
    simp only [V, Matrix.mul_apply, transpose_apply, of_apply, dotProduct, mulVec,
      Fin.sum_univ_three]
    ring
  rw [hc] at hq₁
  have hgram : Vᵀ * A * V = 1 := by
    ext j k
    rw [hentry]
    fin_cases j <;> fin_cases k <;>
      simp [cols, hq₁, hq₂, hqw, hb₁₂, hw₁, hw₂, bf_symm hA v₂ v₁,
        bf_symm hA w v₁, bf_symm hA w v₂]
  have hdetV : V.det * V.det = 1 := by
    have := congrArg Matrix.det hgram
    rw [det_mul, det_mul, det_transpose, hdet, det_one, mul_one] at this
    exact this
  have hunit : IsUnit V.det := isUnit_iff_exists_inv.mpr ⟨V.det, hdetV⟩
  refine ⟨V⁻¹, ?_⟩
  have hVP : V * V⁻¹ = 1 := mul_nonsing_inv V hunit
  calc A = (V * V⁻¹)ᵀ * A * (V * V⁻¹) := by rw [hVP, transpose_one, Matrix.one_mul, Matrix.mul_one]
    _ = (V⁻¹)ᵀ * (Vᵀ * A * V) * V⁻¹ := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (V⁻¹)ᵀ * V⁻¹ := by rw [hgram, Matrix.mul_one]

/-- The diagonal entries of a positive definite integral ternary form of determinant `1` are sums
of three squares. -/
theorem sum_three_sq_of_unimodular {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < (x ⬝ᵥ (A *ᵥ x))) (hdet : A.det = 1) (k : Fin 3) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = A k k := by
  obtain ⟨P, hP⟩ := exists_eq_transpose_mul hA hpos hdet
  refine ⟨P 0 k, P 1 k, P 2 k, ?_⟩
  rw [hP, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [transpose_apply]
  ring

end ThreeSquares

namespace ThreeSquares

open Matrix

set_option maxHeartbeats 4000000 in
-- the positivity argument for the explicit matrix exceeds the default heartbeat budget
theorem sum_three_sq_of_dvd (n : ℕ) {a b : ℤ} (ha : 0 < a) (hd : 0 < a * n - 1)
    (hdvd : a * n - 1 ∣ 1 + n * b ^ 2) : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  obtain ⟨c, hc⟩ := hdvd
  let A : Matrix (Fin 3) (Fin 3) ℤ := !![a, b, 1; b, c, 0; 1, 0, (n : ℤ)]
  have hA : Aᵀ = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdet : A.det = 1 := by
    simp [A, det_fin_three]
    linear_combination -hc
  have hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < (x ⬝ᵥ (A *ᵥ x)) := by
    intro x hx
    rw [qf_expand hA]
    simp only [A, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
      cons_val_fin_one]
    set d := a * n - 1 with hd_def
    have key : a * d * (a * x 0 ^ 2 + c * x 1 ^ 2 + (n : ℤ) * x 2 ^ 2 + 2 * b * x 0 * x 1 +
        2 * 1 * x 0 * x 2 + 2 * 0 * x 1 * x 2) =
        d * (a * x 0 + b * x 1 + x 2) ^ 2 + a * x 1 ^ 2 + (b * x 1 - d * x 2) ^ 2 := by
      rw [hd_def] at hc ⊢
      linear_combination (-(a * x 1 ^ 2)) * hc
    by_contra hQ
    push Not at hQ
    have had : 0 < a * d := mul_pos ha hd
    have hS : d * (a * x 0 + b * x 1 + x 2) ^ 2 + a * x 1 ^ 2 + (b * x 1 - d * x 2) ^ 2 ≤ 0 := by
      rw [← key]
      exact mul_nonpos_of_nonneg_of_nonpos had.le hQ
    have t1 : 0 ≤ d * (a * x 0 + b * x 1 + x 2) ^ 2 := by positivity
    have t2 : 0 ≤ a * x 1 ^ 2 := by positivity
    have t3 : 0 ≤ (b * x 1 - d * x 2) ^ 2 := by positivity
    have e2 : a * x 1 ^ 2 = 0 := by linarith
    have e3 : (b * x 1 - d * x 2) ^ 2 = 0 := by linarith
    have e1 : d * (a * x 0 + b * x 1 + x 2) ^ 2 = 0 := by linarith
    have hx1 : x 1 = 0 := by
      rcases mul_eq_zero.mp e2 with h | h
      · exact absurd h ha.ne'
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    have hx2 : x 2 = 0 := by
      have h := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e3
      rw [hx1, mul_zero, zero_sub, neg_eq_zero] at h
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hd.ne'
      · exact h
    have hx0 : x 0 = 0 := by
      rcases mul_eq_zero.mp e1 with h | h
      · exact absurd h hd.ne'
      · have h' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
        rw [hx1, hx2, mul_zero, add_zero, add_zero] at h'
        rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' ha.ne'
        · exact h''
    apply hx
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
  obtain ⟨x, y, z, hxyz⟩ := sum_three_sq_of_unimodular hA hpos hdet 2
  exact ⟨x, y, z, by rw [hxyz]; rfl⟩

end ThreeSquares

namespace ThreeSquares

/-- `n` is a unit modulo a prime `p` when `n ∣ s p + 1`. -/
theorem natCast_ne_zero_of_dvd {n p : ℕ} (hp : p.Prime) {s : ℤ} (hs : (n : ℤ) ∣ s * p + 1) :
    (n : ZMod p) ≠ 0 := by
  intro h
  have h1 : (p : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) p).mp (by exact_mod_cast h)
  have h2 : (p : ℤ) ∣ 1 := by
    have := dvd_trans h1 hs
    have h3 : (p : ℤ) ∣ s * p + 1 - s * p := dvd_sub this (dvd_mul_left _ _)
    simpa using h3
  have := Int.eq_one_of_dvd_one (by positivity) h2
  exact hp.one_lt.ne' (by exact_mod_cast this)

/-- A square root of `−n⁻¹` modulo a prime `p` with `p ∤ n` and `J(−n | p) = 1`. -/
theorem exists_b_of_prime {n p : ℕ} (hp : p.Prime) (hn0 : (n : ZMod p) ≠ 0)
    (hJ : jacobiSym (-(n : ℤ)) p = 1) : ∃ b : ℤ, (p : ℤ) ∣ 1 + n * b ^ 2 := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ
  have hr' : r * r = -(n : ZMod p) := by rw [← hr]; push_cast; ring
  set t : ZMod p := r * (n : ZMod p)⁻¹
  have ht : 1 + (n : ZMod p) * t ^ 2 = 0 := by
    calc 1 + (n : ZMod p) * t ^ 2 = 1 + (r * r) * ((n : ZMod p) * (n : ZMod p)⁻¹) *
          (n : ZMod p)⁻¹ := by simp only [t]; ring
      _ = 0 := by rw [hr', mul_inv_cancel₀ hn0, mul_one, neg_mul, mul_inv_cancel₀ hn0]; ring
  refine ⟨(t.val : ℤ), ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id', id]
  exact ht

/-- The parameters from a prime `p` with `n ∣ p + 1` and `J(−n | p) = 1`. -/
theorem param_of_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hnp : (n : ℤ) ∣ p + 1)
    (hJ : jacobiSym (-(n : ℤ)) p = 1) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨a, ha⟩ := hnp
  obtain ⟨b, hb⟩ := exists_b_of_prime hp
    (natCast_ne_zero_of_dvd hp (s := 1) ⟨a, by rw [one_mul]; exact ha⟩) hJ
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hapos : 0 < a := by
    by_contra h
    push Not at h
    have : (n : ℤ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0.le h
    linarith
  have hd : a * n - 1 = p := by linarith
  exact ⟨a, b, hapos, by rw [hd]; exact hp0, by rw [hd]; exact hb⟩

theorem prime_odd_of_mod_four {p : ℕ} (hp4 : p % 4 = 1) : Odd p :=
  Nat.odd_iff.mpr (by omega)

/-- **Case `n ≡ 1 (mod 4)`.** -/
theorem param_one_mod_four {n : ℕ} (hn : n % 4 = 1) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  have hcop : IsCoprime (2 * ((4 * k + 1 : ℕ) : ℤ) - 1) ((4 * (4 * k + 1) : ℕ) : ℤ) :=
    ⟨2 * ((4 * k + 1 : ℕ) : ℤ) - 1, -(4 * (k : ℤ)), by push_cast; ring⟩
  obtain ⟨p, -, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  have hdvd : ((4 * (4 * k + 1) : ℕ) : ℤ) ∣ p - (2 * ((4 * k + 1 : ℕ) : ℤ) - 1) :=
    (Int.ModEq.dvd hpmod.symm)
  push_cast at hdvd
  have hnp : ((4 * k + 1 : ℕ) : ℤ) ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hdvd
    exact ⟨4 * m + 2, by push_cast; linarith⟩
  have hp4 : p % 4 = 1 := by
    obtain ⟨m, hm⟩ := hdvd
    have h' : (p : ℤ) = 8 * k + 1 + 4 * ((4 * k + 1) * m) := by linarith
    have : (p : ℤ) % 4 = 1 := by omega
    omega
  refine param_of_prime (by omega) hp hnp ?_
  rw [show -(((4 * k + 1 : ℕ) : ℤ)) = -1 * ((4 * k + 1 : ℕ) : ℤ) by ring, jacobiSym.mul_left,
    jacobiSym.at_neg_one (prime_odd_of_mod_four hp4), ZMod.χ₄_nat_one_mod_four hp4, one_mul,
    ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 (Nat.odd_iff.mpr (by omega))]
  have hmod : (p : ℤ) % ((4 * k + 1 : ℕ) : ℤ) = (-1) % ((4 * k + 1 : ℕ) : ℤ) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    simpa using hnp
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_one_mod_four (by omega)]

/-- **Case `n ≡ 2 (mod 4)`.** -/
theorem param_two_mod_four {n : ℕ} (hn : n % 4 = 2) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
  have hcop : IsCoprime (((4 * k + 2 : ℕ) : ℤ) - 1) ((4 * (4 * k + 2) : ℕ) : ℤ) :=
    ⟨((4 * k + 2 : ℕ) : ℤ) - 1, -(k : ℤ), by push_cast; ring⟩
  obtain ⟨p, -, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  have hdvd : ((4 * (4 * k + 2) : ℕ) : ℤ) ∣ p - (((4 * k + 2 : ℕ) : ℤ) - 1) :=
    (Int.ModEq.dvd hpmod.symm)
  push_cast at hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hnp : ((4 * k + 2 : ℕ) : ℤ) ∣ p + 1 := ⟨4 * m + 1, by push_cast; linarith⟩
  have hp8 : (p : ℤ) % 8 = (4 * k + 1) % 8 := by
    have h' : (p : ℤ) = 4 * k + 1 + 8 * ((2 * k + 1) * m) := by linarith
    omega
  have hp4 : p % 4 = 1 := by omega
  -- `n = 2 (2k + 1)`
  have hm' : ((2 * k + 1 : ℕ) : ℤ) ∣ p + 1 := by
    obtain ⟨t, ht⟩ := hnp
    exact ⟨2 * t, by push_cast at ht ⊢; linarith⟩
  refine param_of_prime (by omega) hp hnp ?_
  rw [show -(((4 * k + 2 : ℕ) : ℤ)) = -1 * (2 * ((2 * k + 1 : ℕ) : ℤ)) by push_cast; ring,
    jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one (prime_odd_of_mod_four hp4),
    ZMod.χ₄_nat_one_mod_four hp4, one_mul, jacobiSym.at_two (prime_odd_of_mod_four hp4),
    ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 (Nat.odd_iff.mpr (by omega))]
  have hmod : (p : ℤ) % ((2 * k + 1 : ℕ) : ℤ) = (-1) % ((2 * k + 1 : ℕ) : ℤ) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    simpa using hm'
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h1 : p % 8 = 1 := by omega
    simp [h1, show p % 2 = 1 by omega, show (2 * (j + j) + 1) % 4 = 1 by omega]
  · have h5 : p % 8 = 5 := by omega
    simp [h5, show p % 2 = 1 by omega, show (2 * (2 * j + 1) + 1) % 4 = 3 by omega]

/-- **Case `n ≡ 3 (mod 8)`.** -/
theorem param_three_mod_eight {n : ℕ} (hn : n % 8 = 3) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 8 * k + 3 := ⟨n / 8, by omega⟩
  have hcop : IsCoprime ((4 * k + 1 : ℕ) : ℤ) ((4 * (8 * k + 3) : ℕ) : ℤ) :=
    ⟨8 * (k : ℤ) + 1, -(k : ℤ), by push_cast; ring⟩
  obtain ⟨q, hq2, hq, hqmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2 (by omega) hcop
  have hdvd : ((4 * (8 * k + 3) : ℕ) : ℤ) ∣ q - ((4 * k + 1 : ℕ) : ℤ) :=
    (Int.ModEq.dvd hqmod.symm)
  push_cast at hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hq4 : q % 4 = 1 := by
    have h' : (q : ℤ) = 4 * k + 1 + 4 * ((8 * k + 3) * m) := by linarith
    have : (q : ℤ) % 4 = 1 := by omega
    omega
  have hnq : ((8 * k + 3 : ℕ) : ℤ) ∣ 2 * q + 1 := ⟨8 * m + 1, by push_cast; linarith⟩
  -- `J(−n | q) = 1`
  have hJ : jacobiSym (-(((8 * k + 3 : ℕ) : ℤ))) q = 1 := by
    have hn_odd : Odd (8 * k + 3) := Nat.odd_iff.mpr (by omega)
    rw [show -(((8 * k + 3 : ℕ) : ℤ)) = -1 * ((8 * k + 3 : ℕ) : ℤ) by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one (prime_odd_of_mod_four hq4), ZMod.χ₄_nat_one_mod_four hq4, one_mul,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hq4 hn_odd]
    have hmod : (q : ℤ) % ((8 * k + 3 : ℕ) : ℤ) =
        ((4 * k + 1 : ℕ) : ℤ) % ((8 * k + 3 : ℕ) : ℤ) := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      exact ⟨4 * m, by push_cast; linarith⟩
    rw [jacobiSym.mod_left' hmod]
    -- `J(2 | n) J((n − 1)/2 | n) = J(−1 | n)`
    have h2 : jacobiSym 2 (8 * k + 3) = -1 := by
      rw [jacobiSym.at_two hn_odd, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [show (8 * k + 3) % 2 = 1 by omega, show (8 * k + 3) % 8 = 3 by omega]
    have hm1 : jacobiSym (-1) (8 * k + 3) = -1 := by
      rw [jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_three_mod_four (by omega)]
    have hprod : jacobiSym 2 (8 * k + 3) * jacobiSym ((4 * k + 1 : ℕ) : ℤ) (8 * k + 3) =
        jacobiSym (-1) (8 * k + 3) := by
      rw [← jacobiSym.mul_left]
      apply jacobiSym.mod_left'
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      exact ⟨1, by push_cast; ring⟩
    rw [h2, hm1] at hprod
    linarith
  -- a root modulo `q`, made odd
  obtain ⟨b₀, hb₀⟩ := exists_b_of_prime hq
    (natCast_ne_zero_of_dvd hq (s := 2) (by simpa [mul_comm] using hnq)) hJ
  have hq_odd : Odd (q : ℤ) := by
    have : Odd q := prime_odd_of_mod_four hq4
    exact_mod_cast this
  obtain ⟨b, hb_odd, hqb⟩ : ∃ b : ℤ, Odd b ∧ (q : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 := by
    rcases Int.even_or_odd b₀ with hb | hb
    · refine ⟨b₀ + q, hb.add_odd hq_odd, ?_⟩
      have : 1 + ((8 * k + 3 : ℕ) : ℤ) * (b₀ + q) ^ 2 =
          (1 + ((8 * k + 3 : ℕ) : ℤ) * b₀ ^ 2) + q * (((8 * k + 3 : ℕ) : ℤ) * (2 * b₀ + q)) := by
        ring
      rw [this]
      exact dvd_add hb₀ (dvd_mul_right _ _)
    · exact ⟨b₀, hb, hb₀⟩
  have hn_odd : Odd (((8 * k + 3 : ℕ) : ℤ)) := ⟨4 * k + 1, by push_cast; ring⟩
  have h2b : (2 : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 :=
    even_iff_two_dvd.mp (odd_one.add_odd (hn_odd.mul (hb_odd.pow)))
  have hcop2 : IsCoprime (2 : ℤ) q := by
    obtain ⟨j, hj⟩ := hq_odd
    exact ⟨-j, 1, by rw [hj]; ring⟩
  have h2q : (2 * q : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 := IsCoprime.mul_dvd hcop2 h2b hqb
  obtain ⟨a, ha⟩ := hnq
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hn0 : (0 : ℤ) < ((8 * k + 3 : ℕ) : ℤ) := by positivity
  have hapos : 0 < a := by
    by_contra h
    push Not at h
    have : ((8 * k + 3 : ℕ) : ℤ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0.le h
    linarith
  have hd : a * ((8 * k + 3 : ℕ) : ℤ) - 1 = 2 * q := by linarith
  exact ⟨a, b, hapos, by rw [hd]; positivity, by rw [hd]; exact h2q⟩

/-- **The parameters.** For `n ≢ 0 (mod 4)` and `n ≢ 7 (mod 8)`. -/
theorem exists_param {n : ℕ} (hn4 : n % 4 ≠ 0) (hn8 : n % 8 ≠ 7) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  rcases (by omega : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 8 = 3) with h | h | h
  · exact param_one_mod_four h
  · exact param_two_mod_four h
  · exact param_three_mod_eight h

end ThreeSquares


lemma threeSquare (n : ℕ) (h4 : n % 4 ≠ 0) (h : n % 8 ≠ 7) :
    ∃ a b c : ℕ, n = a^2+b^2+c^2 := by
  obtain ⟨a,b,ha,hd,hdvd⟩ := ThreeSquares.exists_param h4 h
  obtain ⟨x,y,z,he⟩ := ThreeSquares.sum_three_sq_of_dvd n ha hd hdvd
  refine ⟨x.natAbs,y.natAbs,z.natAbs,?_⟩
  zify
  rw [sq_abs,sq_abs,sq_abs,he]

/-- The following two helpers adapt a prior three-square argument credited to @PianothShaveck. -/
lemma firstPositive (n : ℕ) (hn : 0 < n) (h4 : n % 4 ≠ 0) (h7 : n % 8 ≠ 7) :
    ∃ a b c : ℕ, 0 < a ∧ n = a^2+b^2+c^2 := by
  obtain ⟨a,b,c,e⟩ := threeSquare n h4 h7
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · rcases Nat.eq_zero_or_pos b with rfl|hb
    · have hc : 0 < c := by
        by_contra h
        have : c = 0 := by omega
        simp [this] at e
        omega
      exact ⟨c,0,0,hc,by simpa using e⟩
    exact ⟨b,0,c,hb,by simpa using e⟩
  exact ⟨a,b,c,ha,e⟩

lemma oddNorm (u : ℕ) (hu : 1 < u) (ho : u % 2 = 1) :
    ∃ a b c d : ℤ, 0 < a ∧ 0 < c ∧ (u:ℤ) = a^2+b^2+c^2+d^2 := by
  obtain ⟨s,hs,hsu,hs4,hs7⟩ :
      ∃ s : ℕ, 0 < s ∧ s^2 < u ∧ (u-s^2) % 4 ≠ 0 ∧ (u-s^2) % 8 ≠ 7 := by
    by_cases h : u % 4 = 3
    · exact ⟨1,by norm_num,by norm_num; omega,by norm_num; omega,by norm_num; omega⟩
    · exact ⟨2,by norm_num,by norm_num; omega,by norm_num; omega,by norm_num; omega⟩
  obtain ⟨c,b,d,hc,he⟩ := firstPositive _ (Nat.sub_pos_of_lt hsu) hs4 hs7
  refine ⟨s,b,c,d,by exact_mod_cast hs,by exact_mod_cast hc,?_⟩
  have en : u = s^2+b^2+c^2+d^2 := by omega
  exact_mod_cast en

lemma sort3_sq (a b c : ℕ) :
    a ^ 2 + b ^ 2 + c ^ 2 =
      (max a (max b c)) ^ 2 + (a + b + c - max a (max b c) - min a (min b c)) ^ 2 + (min a (min b c)) ^ 2 := by
  let p := max a (max b c)
  let r := min a (min b c)
  let q := a + b + c - p - r
  change a ^ 2 + b ^ 2 + c ^ 2 = p ^ 2 + q ^ 2 + r ^ 2
  rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb <;> rcases le_total a c with hac | hca
  · have h1 : p = c := by dsimp [p]; omega
    have h2 : r = a := by dsimp [r]; omega
    have h3 : q = b := by dsimp [q]; omega
    rw [h1, h2, h3]; ring
  · have h1 : p = b := by dsimp [p]; omega
    have h2 : r = c := by dsimp [r]; omega
    have h3 : q = a := by dsimp [q]; omega
    rw [h1, h2, h3]; ring
  · have h1 : p = b := by dsimp [p]; omega
    have h2 : r = a := by dsimp [r]; omega
    have h3 : q = c := by dsimp [q]; omega
    rw [h1, h2, h3]; ring
  · have h1 : p = b := by dsimp [p]; omega
    have h2 : r = c := by dsimp [r]; omega
    have h3 : q = a := by dsimp [q]; omega
    rw [h1, h2, h3]; ring
  · have h1 : p = c := by dsimp [p]; omega
    have h2 : r = b := by dsimp [r]; omega
    have h3 : q = a := by dsimp [q]; omega
    rw [h1, h2, h3]; ring
  · have h1 : p = a := by dsimp [p]; omega
    have h2 : r = b := by dsimp [r]; omega
    have h3 : q = c := by dsimp [q]; omega
    rw [h1, h2, h3]; ring
  · have h1 : p = c := by dsimp [p]; omega
    have h2 : r = b := by dsimp [r]; omega
    have h3 : q = a := by dsimp [q]; omega
    rw [h1, h2, h3]; ring
  · have h1 : p = a := by dsimp [p]; omega
    have h2 : r = c := by dsimp [r]; omega
    have h3 : q = b := by dsimp [q]; omega
    rw [h1, h2, h3]

lemma oddSquare_two {s : ℕ} (hs : 1 < s) (ho : s % 2 = 1) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (s ^ 2) v₁ ∧ Represents (s ^ 2) v₂ := by
  obtain ⟨a, b, c, d, ha, hc, e⟩ := oddNorm s hs ho
  let A := a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2
  let B := 2 * (a * c + b * d)
  let C := 2 * (a * d - b * c)
  have ha2 : 0 < a ^ 2 := by positivity
  have hc2 : 0 < c ^ 2 := by positivity
  have hb2 := sq_nonneg b
  have hd2 := sq_nonneg d
  have hApos : 0 < A.natAbs := Int.natAbs_pos.mpr (by unfold A; omega)
  have hAlt : A.natAbs < s := by unfold A; omega
  have hsum : s ^ 2 = A.natAbs ^ 2 + B.natAbs ^ 2 + C.natAbs ^ 2 := by
    zify
    rw [sq_abs, sq_abs, sq_abs, e]
    unfold A B C
    ring
  -- Put max(A.natAbs, B.natAbs, C.natAbs) as y, min as z, mid as w (or simply y = max3, z = min3)
  let y := max A.natAbs (max B.natAbs C.natAbs)
  let z := min A.natAbs (min B.natAbs C.natAbs)
  let w := (A.natAbs + B.natAbs + C.natAbs) - y - z
  have hy_pos : 0 < y := lt_of_lt_of_le hApos (le_max_left _ _)
  have hzy : z ≤ y := by dsimp [y, z]; omega
  have hzw : z ≤ w := by dsimp [y, z, w]; omega
  have hsum' : s ^ 2 = y ^ 2 + z ^ 2 + w ^ 2 := by
    have hs3 := sort3_sq A.natAbs B.natAbs C.natAbs
    dsimp [y, z, w]
    linarith
  have h1 : Represents (s ^ 2) (0, s, 0, 0) :=
    rep_zero_x (by omega) (Nat.zero_le _) (Nat.zero_le _) (by ring)
  have h2 : Represents (s ^ 2) (0, y, z, w) :=
    rep_zero_x hy_pos hzy hzw hsum'
  have hne : (0, s, 0, 0) ≠ (0, y, z, w) := by
    intro heq
    have hz0 : z = 0 := (congrArg (fun v => v.2.2.1) heq).symm
    have hy_s : y = s := (congrArg (fun v => v.2.1) heq).symm
    -- If y = s then one of B, C equals s, so the other two are 0, contradicting hApos > 0
    have hsq : A.natAbs ^ 2 + B.natAbs ^ 2 + C.natAbs ^ 2 = s ^ 2 := hsum.symm
    have hy_sq : y ^ 2 = s ^ 2 := by rw [hy_s]
    have hBC_or : y = A.natAbs ∨ y = B.natAbs ∨ y = C.natAbs := by
      dsimp [y]
      rcases max_choice A.natAbs (max B.natAbs C.natAbs) with h | h
      · exact Or.inl h
      · rcases max_choice B.natAbs C.natAbs with h' | h'
        · exact Or.inr (Or.inl (h.trans h'))
        · exact Or.inr (Or.inr (h.trans h'))
    rcases hBC_or with hAeq | hBeq | hCeq
    · omega
    · have : A.natAbs ^ 2 = 0 := by nlinarith [hBeq, hy_sq, hsq]
      nlinarith [hApos]
    · have : A.natAbs ^ 2 = 0 := by nlinarith [hCeq, hy_sq, hsq]
      nlinarith [hApos]
  exact ⟨_, _, hne, h1, h2⟩

-- For any squarefree m > 1 with m % 8 != 7, two distinct reps of m!
lemma basicCore_two {m : ℕ} (hm : 1 < m) (hsf : Squarefree m) (h7 : m % 8 ≠ 7) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents m v₁ ∧ Represents m v₂ := by
  have h4 : m % 4 ≠ 0 := by
    intro hdiv
    have h4dvd : 2 * 2 ∣ m := by omega
    have hu := hsf 2 h4dvd
    exact (by decide : ¬ IsUnit (2 : ℕ)) hu
  obtain ⟨a, b, c, he⟩ := threeSquare m h4 h7
  -- Sort (a, b, c) so p >= q >= r
  let p := max a (max b c)
  let r := min a (min b c)
  let q := a + b + c - p - r
  have hpq : q ≤ p := by dsimp [p, q, r]; omega
  have hqr : r ≤ q := by dsimp [p, q, r]; omega
  have hsum : m = p ^ 2 + q ^ 2 + r ^ 2 := by
    have hs3 := sort3_sq a b c
    dsimp [p, q, r]
    linarith
  have hp_pos : 0 < p := by
    by_contra h0
    have hp0 : p = 0 := by omega
    simp [hp0, show q = 0 by omega, show r = 0 by omega] at hsum
    omega
  -- Rep 1: (0, p, r, q) — satisfies 0 < p, r <= p, r <= q
  have hrep1 : Represents m (0, p, r, q) :=
    rep_zero_x hp_pos (le_trans hqr hpq) hqr (by linarith)
  by_cases hq_pos : 0 < q
  · by_cases hpq_eq : p = q
    · -- p = q > 0: Rep 2 is (p, p, 0, r) with x = p > 0? Wait: check x = y + z for (p, p, 0, r)!
      have hrep2 : Represents m (p, p, 0, r) := by
        apply rep_eq_x hp_pos (Nat.zero_le _) (Nat.zero_le _)
        have : p ^ 2 + q ^ 2 + r ^ 2 = 2 * (p ^ 2 + p * 0 + 0 ^ 2) + r ^ 2 := by rw [hpq_eq]; ring
        linarith
      refine ⟨_, _, ?_, hrep1, hrep2⟩
      intro heq
      have hx : (0 : ℕ) = p := congrArg (fun v => v.1) heq
      omega
    · -- q < p, q > 0: Rep 2 is (0, q, r, p)
      have hrep2 : Represents m (0, q, r, p) :=
        rep_zero_x hq_pos hqr (le_trans hqr hpq) (by linarith)
      refine ⟨_, _, ?_, hrep1, hrep2⟩
      intro heq
      have hy : p = q := congrArg (fun v => v.2.1) heq
      exact hpq_eq hy
  · -- q = 0, r = 0, so m = p^2 contradicting Squarefree m and m > 1
    have hq0 : q = 0 := by omega
    have hr0 : r = 0 := by omega
    have hmsq : p * p ∣ m := by
      refine ⟨1, ?_⟩
      simp [hsum, hq0, hr0, pow_two]
    have hup : IsUnit p := hsf p hmsq
    have hp1 : p = 1 := Nat.isUnit_iff.mp hup
    simp [hsum, hq0, hr0, hp1] at *

-- Exact identity: 2*((A-B)^2 + (A-B)*B + B^2) + (A+B)^2 = 3*(A^2 + B^2)
lemma three_mul_two_sq_rep {A B : ℕ} (hA : 0 < A) (hBA : B ≤ A) :
    let y := max B (A - B)
    let z := min B (A - B)
    let w := A + B
    Represents (3 * (A ^ 2 + B ^ 2)) (y + z, y, z, w) := by
  intro y z w
  have hy_pos : 0 < y := by dsimp [y]; omega
  have hzy : z ≤ y := by dsimp [y, z]; omega
  have hzw : z ≤ w := by dsimp [z, w]; omega
  apply rep_eq_x hy_pos hzy hzw
  have hq : y ^ 2 + y * z + z ^ 2 = (A - B) ^ 2 + (A - B) * B + B ^ 2 := by
    dsimp [y, z]
    rcases le_total B (A - B) with h | h
    · simp only [max_eq_right h, min_eq_left h]
    · simp only [max_eq_left h, min_eq_right h]; ring
  rw [hq]
  have hsub : ((A - B : ℕ) : ℤ) = (A : ℤ) - (B : ℤ) := by omega
  zify
  rw [hsub]
  dsimp [w]
  ring

lemma three_mul_two_sq_pair {A₁ B₁ A₂ B₂ : ℕ}
    (hA₁ : 0 < A₁) (hB₁A₁ : B₁ ≤ A₁)
    (hA₂ : 0 < A₂) (hB₂A₂ : B₂ ≤ A₂)
    (hsum : A₁ ^ 2 + B₁ ^ 2 = A₂ ^ 2 + B₂ ^ 2)
    (hne : A₁ + B₁ ≠ A₂ + B₂) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents (3 * (A₁ ^ 2 + B₁ ^ 2)) v₁ ∧
      Represents (3 * (A₁ ^ 2 + B₁ ^ 2)) v₂ := by
  have h1 := three_mul_two_sq_rep hA₁ hB₁A₁
  have h2 := three_mul_two_sq_rep hA₂ hB₂A₂
  rw [← hsum] at h2
  refine ⟨_, _, ?_, h1, h2⟩
  intro heq
  exact hne (congrArg (fun v => v.2.2.2) heq)

-- Helper: composite odd product of two integers >= 3 each a sum of two positive squares gives two distinct reps of 3*k
lemma brahmagupta_two_reps {p q a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hp : p = a₁ ^ 2 + b₁ ^ 2) (hq : q = a₂ ^ 2 + b₂ ^ 2)
    (hpo : p % 2 = 1) (hqo : q % 2 = 1) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (3 * (p * q)) v₁ ∧ Represents (3 * (p * q)) v₂ := by
  let x₁ := a₁ * a₂ + b₁ * b₂
  let y₁ := Int.natAbs ((a₁ : ℤ) * b₂ - b₁ * a₂)
  let x₂ := Int.natAbs ((a₁ : ℤ) * a₂ - b₁ * b₂)
  let y₂ := a₁ * b₂ + b₁ * a₂
  have hsq1 : x₁ ^ 2 + y₁ ^ 2 = p * q := by
    zify; dsimp only [x₁, y₁]; push_cast; rw [sq_abs, hp, hq]; push_cast; ring
  have hsq2 : x₂ ^ 2 + y₂ ^ 2 = p * q := by
    zify; dsimp only [x₂, y₂]; push_cast; rw [sq_abs, hp, hq]; push_cast; ring
  have hAB1 : x₁ + y₁ ≠ x₂ + y₂ := by
    intro heq
    have hdiff1 : (x₁ + y₁) ^ 2 = (x₂ + y₂) ^ 2 := by rw [heq]
    have hprod : x₁ * y₁ = x₂ * y₂ := by nlinarith [hsq1, hsq2, hdiff1]
    have hpair : (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
      have hsub : ((x₁ : ℤ) - x₂) * ((x₁ : ℤ) - y₂) = 0 := by
        have hS : (x₁ : ℤ) + y₁ = x₂ + y₂ := by exact_mod_cast heq
        have hP : (x₁ : ℤ) * y₁ = x₂ * y₂ := by exact_mod_cast hprod
        nlinarith
      rcases mul_eq_zero.mp hsub with h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    rcases hpair with ⟨hx, _⟩ | ⟨hx, _⟩
    · have : (x₁ : ℤ) ^ 2 = ((a₁ : ℤ) * a₂ - b₁ * b₂) ^ 2 := by
        have hx' : (x₁ : ℤ) = (x₂ : ℤ) := by exact_mod_cast hx
        rw [hx']; dsimp only [x₂]; rw [Int.natCast_natAbs, sq_abs]
      dsimp only [x₁] at this
      have h4 : 4 * (((a₁ : ℤ) * a₂) * (b₁ * b₂)) = 0 := by
        push_cast at this
        linear_combination this
      have hpos : (0 : ℤ) < 4 * (((a₁ : ℤ) * a₂) * (b₁ * b₂)) := by positivity
      linarith
    · have hx_z : (a₁ : ℤ) * a₂ + b₁ * b₂ = a₁ * b₂ + b₁ * a₂ := by
        dsimp only [x₁, y₂] at hx; exact_mod_cast hx
      have h0 : ((a₁ : ℤ) - b₁) * ((a₂ : ℤ) - b₂) = 0 := by
        linear_combination hx_z
      rcases mul_eq_zero.mp h0 with h | h
      · have : a₁ = b₁ := by omega
        subst this; omega
      · have : a₂ = b₂ := by omega
        subst this; omega
  let A₁ := max x₁ y₁
  let B₁ := min x₁ y₁
  let A₂ := max x₂ y₂
  let B₂ := min x₂ y₂
  have h1s : A₁ ^ 2 + B₁ ^ 2 = p * q := by
    rw [← hsq1]; dsimp [A₁, B₁]
    rcases le_total x₁ y₁ with h | h
    · simp only [max_eq_right h, min_eq_left h]; ring
    · simp only [max_eq_left h, min_eq_right h]
  have h2s : A₂ ^ 2 + B₂ ^ 2 = p * q := by
    rw [← hsq2]; dsimp [A₂, B₂]
    rcases le_total x₂ y₂ with h | h
    · simp only [max_eq_right h, min_eq_left h]; ring
    · simp only [max_eq_left h, min_eq_right h]
  have hA1pos : 0 < A₁ := lt_of_lt_of_le (by dsimp [x₁]; positivity) (le_max_left _ _)
  have hA2pos : 0 < A₂ := lt_of_lt_of_le (by dsimp [y₂]; positivity) (le_max_right _ _)
  have hAB1' : A₁ + B₁ ≠ A₂ + B₂ := by
    have s1 : A₁ + B₁ = x₁ + y₁ := by dsimp [A₁, B₁]; omega
    have s2 : A₂ + B₂ = x₂ + y₂ := by dsimp [A₂, B₂]; omega
    rwa [s1, s2]
  have hres := three_mul_two_sq_pair hA1pos (min_le_max) hA2pos (min_le_max) (h1s.trans h2s.symm) hAB1'
  rwa [h1s] at hres

-- Representation of composite odd product of primes ≡ 1 (mod 4) as a^2 + b^2 with a, b > 0
lemma sq_add_sq_of_all_one_mod_four {k : ℕ} (hk : 1 < k)
    (hpr : ∀ r : ℕ, r.Prime → r ∣ k → r % 4 = 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ k = a ^ 2 + b ^ 2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hp4 : p % 4 = 1 := hpr p hp hpk
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (by omega : p % 4 ≠ 3)
    have ha : 0 < a := by
      by_contra h; have ha0 : a = 0 := by omega
      simp [ha0, pow_two] at hab
      rcases hp.eq_one_or_self_of_dvd b ⟨b, hab.symm⟩ with hb1 | hbs
      · rw [hb1] at hab; exact absurd hab (by have := hp.one_lt; omega)
      · rw [hbs] at hab; nlinarith [hp.one_lt]
    have hb : 0 < b := by
      by_contra h; have hb0 : b = 0 := by omega
      simp [hb0, pow_two] at hab
      rcases hp.eq_one_or_self_of_dvd a ⟨a, hab.symm⟩ with ha1 | has
      · rw [ha1] at hab; exact absurd hab (by have := hp.one_lt; omega)
      · rw [has] at hab; nlinarith [hp.one_lt]
    obtain ⟨q, rfl⟩ := hpk
    have hq_ge : 1 ≤ q := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by intro h; simp [h] at hk))
    rcases eq_or_lt_of_le hq_ge with rfl | hq
    · exact ⟨a, b, ha, hb, by rw [mul_one, hab]⟩
    · have hqlt : q < p * q := lt_mul_of_one_lt_left (by omega) hp.one_lt
      have hqpr : ∀ r : ℕ, r.Prime → r ∣ q → r % 4 = 1 :=
        fun r hr hrq => hpr r hr (dvd_mul_of_dvd_right hrq p)
      obtain ⟨c, d, hc, hd, hcd⟩ := ih q hqlt hq hqpr
      -- (a*c + b*d)^2 + |a*d - b*c|^2 = p*q; need both positive
      by_cases hzero : a * d = b * c
      · -- Then use a*c - b*d and a*d + b*c!
        refine ⟨Int.natAbs ((a : ℤ) * c - b * d), a * d + b * c, ?_, by positivity, ?_⟩
        · apply Int.natAbs_pos.mpr
          intro hsub
          have heq : a * c = b * d := by omega
          have h1 : (a * d) * (a * c) = (b * c) * (b * d) := by rw [hzero, heq]
          have : a ^ 2 = b ^ 2 := by nlinarith [Nat.mul_pos hc hd]
          have : a = b := by nlinarith
          subst this; omega
        · zify; rw [sq_abs, ← hab, hcd]; push_cast; ring
      · refine ⟨a * c + b * d, Int.natAbs ((a : ℤ) * d - b * c), by positivity, ?_, ?_⟩
        · exact Int.natAbs_pos.mpr (by intro h; exact hzero (by omega))
        · zify; rw [sq_abs, ← hab, hcd]; push_cast; ring

lemma three_mul_composite_two {m : ℕ} (h3 : 3 ∣ m) (hc : ¬ (m / 3).Prime) (h1 : 1 < m / 3)
    (hpr : ∀ r : ℕ, r.Prime → r ∣ m / 3 → r % 4 = 1) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents m v₁ ∧ Represents m v₂ := by
  let k := m / 3
  have hm : m = 3 * k := (Nat.mul_div_cancel' h3).symm
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  obtain ⟨q, hqeq⟩ := hpk
  have hqgt : 1 < q := by
    by_contra h
    have : q = 1 := by
      have : q ≠ 0 := by intro hz; simp [hz] at hqeq; omega
      omega
    subst this; rw [mul_one] at hqeq; exact hc (by change k.Prime; rwa [hqeq])
  have hp4 : p % 4 = 1 := hpr p hp (by change p ∣ k; exact ⟨q, hqeq⟩)
  have hqpr : ∀ r : ℕ, r.Prime → r ∣ q → r % 4 = 1 :=
    fun r hr hrq => hpr r hr (by change r ∣ k; rw [hqeq]; exact dvd_mul_of_dvd_right hrq p)
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁⟩ := sq_add_sq_of_all_one_mod_four hp.one_lt (fun r hr hrp => by
    have : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
    rwa [this])
  obtain ⟨a₂, b₂, ha₂, hb₂, hab₂⟩ := sq_add_sq_of_all_one_mod_four hqgt hqpr
  have hqo : q % 2 = 1 := by
    by_contra he
    have h2q : 2 ∣ q := by omega
    have := hqpr 2 Nat.prime_two h2q
    omega
  have hres := brahmagupta_two_reps ha₁ hb₁ ha₂ hb₂ hab₁ hab₂ (by omega) hqo
  rwa [← hqeq, ← hm] at hres

-- Eisenstein prime representation: every prime p ≡ 1 (mod 3) has a^2 + ab + b^2 = p
lemma eisenstein_prime_rep {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ a b : ℤ, a ^ 2 + a * b + b ^ 2 = p := by
  have : Fact p.Prime := ⟨hp⟩
  have h3dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h3dvd
  have hpow3 : (u : ZMod p) ^ 3 = 1 := by
    have h1 : u ^ 3 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
    rw [← Units.val_pow_eq_pow_val, h1]; rfl
  have hne1 : (u : ZMod p) ≠ 1 := by
    intro h
    have : u = 1 := Units.ext h
    rw [this, orderOf_one] at hu
    omega
  have hquad : (u : ZMod p) ^ 2 + (u : ZMod p) + 1 = 0 := by
    have hfac : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0 := by
      linear_combination hpow3
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) hne1
    · exact h
  let r : ℕ := (u : ZMod p).val
  have hr_eq : (r : ZMod p) = (u : ZMod p) := ZMod.natCast_zmod_val _
  have hr_quad : (p : ℤ) ∣ (r : ℤ) ^ 2 + r + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hr_eq]
    exact hquad
  let k : ℕ := Nat.sqrt p
  have hk_lt : k * k < p := by
    have hle : k * k ≤ p := Nat.sqrt_le p
    refine lt_of_le_of_ne hle ?_
    intro heq
    have : k ∣ p := ⟨k, heq.symm⟩
    rcases hp.eq_one_or_self_of_dvd k this with h1 | hs
    · rw [h1] at heq; nlinarith [hp.one_lt]
    · rw [hs] at heq; nlinarith [hp.one_lt]
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (k + 1) × Fin (k + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    have hgt : p < (k + 1) * (k + 1) := Nat.lt_succ_sqrt p
    simpa using hgt
  let f : Fin (k + 1) × Fin (k + 1) → ZMod p :=
    fun v => (v.1.val : ZMod p) - (r : ZMod p) * (v.2.val : ZMod p)
  obtain ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let x : ℤ := (i₁.val : ℤ) - i₂.val
  let y : ℤ := (j₁.val : ℤ) - j₂.val
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    have h1 : i₁.val = i₂.val := by dsimp only [x] at h; omega
    have h2 : j₁.val = j₂.val := by dsimp only [y] at h; omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hdiv : (p : ℤ) ∣ x - (r : ℤ) * y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp [x, y]
    push_cast
    dsimp [f] at heq
    linear_combination heq
  have hdvdQ : (p : ℤ) ∣ x ^ 2 + x * y + y ^ 2 := by
    obtain ⟨t, ht⟩ := hdiv
    obtain ⟨s, hs⟩ := hr_quad
    refine ⟨t * (x + (r : ℤ) * y + y) + s * y ^ 2, ?_⟩
    linear_combination (x + (r : ℤ) * y + y) * ht + y ^ 2 * hs
  have hQpos : 0 < x ^ 2 + x * y + y ^ 2 := by
    have : 4 * (x ^ 2 + x * y + y ^ 2) = (2 * x + y) ^ 2 + 3 * y ^ 2 := by ring
    rcases hxy_ne with hx | hy
    · by_cases h0 : y = 0
      · rw [h0]; nlinarith [sq_pos_of_ne_zero hx]
      · nlinarith [sq_nonneg (2 * x + y), sq_pos_of_ne_zero h0]
    · nlinarith [sq_nonneg (2 * x + y), sq_pos_of_ne_zero hy]
  have hx_bd : |x| ≤ k := by
    have := i₁.isLt; have := i₂.isLt
    rw [abs_le]; constructor <;> omega
  have hy_bd : |y| ≤ k := by
    have := j₁.isLt; have := j₂.isLt
    rw [abs_le]; constructor <;> omega
  have hQlt : x ^ 2 + x * y + y ^ 2 < 3 * (p : ℤ) := by
    have h1 : x ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith [abs_le.mp hx_bd]
    have h2 : y ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith [abs_le.mp hy_bd]
    have h3 : x * y ≤ (k : ℤ) ^ 2 := by nlinarith [abs_le.mp hx_bd, abs_le.mp hy_bd]
    have hk_lt_z : (k : ℤ) ^ 2 < p := by
      have : (k : ℤ) * k < p := by exact_mod_cast hk_lt
      nlinarith
    linarith
  obtain ⟨c, hc⟩ := hdvdQ
  have hc_pos : 0 < c := by nlinarith [hp.pos]
  have hc_lt : c < 3 := by nlinarith [hp.pos]
  have hc_cases : c = 1 ∨ c = 2 := by omega
  rcases hc_cases with rfl | rfl
  · exact ⟨x, y, by linarith⟩
  · exfalso
    have hp_odd : (p : ℤ) % 2 = 1 := by
      have : p ≠ 2 := by intro h; subst h; omega
      have := hp.eq_two_or_odd.resolve_left this
      omega
    have hmod4 : (x ^ 2 + x * y + y ^ 2) % 4 ≠ 2 := by
      have hx_split : x = 2 * (x / 2) + x % 2 := by omega
      have hy_split : y = 2 * (y / 2) + y % 2 := by omega
      have hxb : x % 2 = 0 ∨ x % 2 = 1 := by omega
      have hyb : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rw [hx_split, hy_split]
      rcases hxb with hx2 | hx2 <;> rcases hyb with hy2 | hy2 <;>
        (rw [hx2, hy2]; ring_nf; omega)
    omega

-- 12-symmetry cone reduction for Q(x, y) = x^2 + x*y + y^2
lemma eisenstein_cone_reduce (x y : ℤ) (hne : x ≠ 0 ∨ y ≠ 0) :
    ∃ u v : ℕ, 0 < u ∧ v ≤ u ∧
      (u : ℤ) ^ 2 + u * v + v ^ 2 = x ^ 2 + x * y + y ^ 2 ∧
      (∀ p : ℕ, ((p : ℤ) ∣ (u : ℤ) ∧ (p : ℤ) ∣ (v : ℤ)) → (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y) := by
  -- 6 rotations: (x,y), (-y, x+y), (-x-y, x), (-x,-y), (y, -x-y), (x+y, -x) plus swap
  have mk : ∀ (a b : ℤ), 0 < a → 0 ≤ b → b ≤ a →
      a ^ 2 + a * b + b ^ 2 = x ^ 2 + x * y + y ^ 2 →
      (∀ p : ℕ, ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) → (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y) →
      ∃ u v : ℕ, 0 < u ∧ v ≤ u ∧
        (u : ℤ) ^ 2 + u * v + v ^ 2 = x ^ 2 + x * y + y ^ 2 ∧
        (∀ p : ℕ, ((p : ℤ) ∣ (u : ℤ) ∧ (p : ℤ) ∣ (v : ℤ)) → (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y) := by
    intro a b ha hb hba hq hdiv
    refine ⟨a.toNat, b.toNat, by omega, by omega, ?_, ?_⟩
    · rwa [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hb]
    · intro p hp
      apply hdiv p
      rwa [← Int.toNat_of_nonneg ha.le, ← Int.toNat_of_nonneg hb]
  by_cases h1 : 0 ≤ x ∧ 0 ≤ y
  · by_cases hxy : y ≤ x
    · exact mk x y (by omega) h1.2 hxy rfl (fun _ h => h)
    · exact mk y x (by omega) h1.1 (by omega) (by ring) (fun _ h => ⟨h.2, h.1⟩)
  · by_cases h2 : x ≤ 0 ∧ y ≤ 0
    · by_cases hxy : x ≤ y
      · exact mk (-x) (-y) (by omega) (by omega) (by omega) (by ring)
          (fun p ⟨ha, hb⟩ => ⟨dvd_neg.mp ha, dvd_neg.mp hb⟩)
      · exact mk (-y) (-x) (by omega) (by omega) (by omega) (by ring)
          (fun p ⟨ha, hb⟩ => ⟨dvd_neg.mp hb, dvd_neg.mp ha⟩)
    · by_cases h3 : 0 < x ∧ y < 0
      · by_cases hxy : x + y ≥ 0
        · by_cases hs : -y ≤ x + y
          · exact mk (x + y) (-y) (by omega) (by omega) hs (by ring)
              (fun p ⟨ha, hb⟩ => ⟨by simpa using dvd_add ha hb, dvd_neg.mp hb⟩)
          · exact mk (-y) (x + y) (by omega) (by omega) (by omega) (by ring)
              (fun p ⟨ha, hb⟩ => ⟨by simpa using dvd_add hb ha, dvd_neg.mp ha⟩)
        · by_cases hs : x ≤ -x - y
          · exact mk (-x - y) x (by omega) (by omega) hs (by ring)
              (fun p ⟨ha, hb⟩ => ⟨hb, dvd_neg.mp (by convert dvd_add ha hb using 1; ring)⟩)
          · exact mk x (-x - y) (by omega) (by omega) (by omega) (by ring)
              (fun p ⟨ha, hb⟩ => ⟨ha, dvd_neg.mp (by convert dvd_add hb ha using 1; ring)⟩)
      · have h4 : x < 0 ∧ 0 < y := by omega
        by_cases hxy : x + y ≥ 0
        · by_cases hs : -x ≤ x + y
          · exact mk (x + y) (-x) (by omega) (by omega) hs (by ring)
              (fun p ⟨ha, hb⟩ => ⟨dvd_neg.mp hb, by simpa using dvd_add ha hb⟩)
          · exact mk (-x) (x + y) (by omega) (by omega) (by omega) (by ring)
              (fun p ⟨ha, hb⟩ => ⟨dvd_neg.mp ha, by simpa using dvd_add hb ha⟩)
        · by_cases hs : y ≤ -x - y
          · exact mk (-x - y) y (by omega) (by omega) hs (by ring)
              (fun p ⟨ha, hb⟩ => ⟨dvd_neg.mp (by convert dvd_add ha hb using 1; ring), hb⟩)
          · exact mk y (-x - y) (by omega) (by omega) (by omega) (by ring)
              (fun p ⟨ha, hb⟩ => ⟨dvd_neg.mp (by convert dvd_add hb ha using 1; ring), ha⟩)

-- Primitive Eisenstein lift for p > 223, p ≡ 1 (mod 3), and seeds with y0^2+y0*z0+z0^2 <= 3*w0^2
lemma eisenstein_lift {p y₀ z₀ w₀ : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (hQlt : y₀ ^ 2 + y₀ * z₀ + z₀ ^ 2 < p)
    (hQpos : 0 < y₀ ^ 2 + y₀ * z₀ + z₀ ^ 2)
    (hQbd : y₀ ^ 2 + y₀ * z₀ + z₀ ^ 2 ≤ 3 * w₀ ^ 2) :
    ∃ y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧
      2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2 = p ^ 2 * (2 * (y₀ ^ 2 + y₀ * z₀ + z₀ ^ 2) + w₀ ^ 2) ∧
      ¬ (p ∣ y ∧ p ∣ z ∧ p ∣ w) := by
  obtain ⟨a, b, hab⟩ := eisenstein_prime_rep hp hp3
  let c : ℤ := a ^ 2 - b ^ 2
  let d : ℤ := 2 * a * b + b ^ 2
  have hcd : c ^ 2 + c * d + d ^ 2 = (p : ℤ) ^ 2 := by
    dsimp [c, d]; linear_combination (a ^ 2 + a * b + b ^ 2 + p) * hab
  have hcd_np : ¬ ((p : ℤ) ∣ c ∧ (p : ℤ) ∣ d) := by
    rintro ⟨hpc, hpd⟩
    have hnot_ab : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) := by
      rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      have : (p : ℤ) ^ 2 ∣ p := ⟨u ^ 2 + u * v + v ^ 2, by
        calc (p : ℤ) = a ^ 2 + a * b + b ^ 2 := hab.symm
          _ = (p : ℤ) ^ 2 * (u ^ 2 + u * v + v ^ 2) := by rw [hu, hv]; ring⟩
      have hle : (p : ℤ) ^ 2 ≤ p := Int.le_of_dvd (by exact_mod_cast hp.pos) this
      nlinarith [hp.one_lt]
    have hbp : ¬ ((p : ℤ) ∣ b) := by
      intro hb
      have ha2 : (p : ℤ) ∣ a ^ 2 := by
        have : a ^ 2 = c + b ^ 2 := by dsimp [c]; ring
        rw [this]; exact dvd_add hpc (dvd_pow hb (by norm_num))
      have ha : (p : ℤ) ∣ a := (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow ha2
      exact hnot_ab ⟨ha, hb⟩
    have h2ab : (p : ℤ) ∣ 2 * a + b := by
      have : d = b * (2 * a + b) := by dsimp [d]; ring
      rw [this] at hpd
      exact ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hpd).resolve_left hbp
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have h3a2 : (p : ℤ) ∣ 3 * a ^ 2 := by
      obtain ⟨t, ht⟩ := h2ab
      obtain ⟨s, hs⟩ := hpc
      refine ⟨4 * a * t - p * t ^ 2 - s, ?_⟩
      dsimp [c] at hs
      have hb_eq : b = (p : ℤ) * t - 2 * a := by linarith
      rw [hb_eq] at hs
      linear_combination -hs
    have h3_or : (p : ℤ) ∣ 3 ∨ (p : ℤ) ∣ a ^ 2 := hp_int.dvd_or_dvd h3a2
    rcases h3_or with h3p | ha2
    · have : (p : ℤ) ≤ 3 := Int.le_of_dvd (by norm_num) h3p
      have : p ≤ 3 := by exact_mod_cast this
      omega
    · have ha : (p : ℤ) ∣ a := hp_int.dvd_of_dvd_pow ha2
      have hb : (p : ℤ) ∣ b := by
        obtain ⟨t, ht⟩ := h2ab
        obtain ⟨s, hs⟩ := ha
        exact ⟨t - 2 * s, by linear_combination ht - 2 * hs⟩
      exact hnot_ab ⟨ha, hb⟩
  let X : ℤ := c * y₀ - d * z₀
  let Y : ℤ := c * z₀ + d * y₀ + d * z₀
  have hXY : X ^ 2 + X * Y + Y ^ 2 = (p : ℤ) ^ 2 * ((y₀ : ℤ) ^ 2 + y₀ * z₀ + z₀ ^ 2) := by
    dsimp [X, Y]; linear_combination ((y₀ : ℤ) ^ 2 + y₀ * z₀ + z₀ ^ 2) * hcd
  have hXY_ne : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at hXY
    have : (p : ℤ) ^ 2 * ((y₀ : ℤ) ^ 2 + y₀ * z₀ + z₀ ^ 2) > 0 := by
      have : 0 < (p : ℤ) := by exact_mod_cast hp.pos
      have : 0 < (y₀ : ℤ) ^ 2 + y₀ * z₀ + z₀ ^ 2 := by exact_mod_cast hQpos
      positivity
    linarith
  obtain ⟨u, v, hu_pos, hvu, huvQ, huv_div⟩ := eisenstein_cone_reduce X Y hXY_ne
  refine ⟨u, v, p * w₀, hu_pos, hvu, ?_, ?_, ?_⟩
  · -- v <= p * w0 since 3*v^2 <= Q(u,v) = p^2 * Q(y0,z0) <= 3*(p*w0)^2
    have h3v2 : 3 * (v : ℤ) ^ 2 ≤ (u : ℤ) ^ 2 + u * v + v ^ 2 := by nlinarith
    have hQeq : (u : ℤ) ^ 2 + u * v + v ^ 2 = (p : ℤ) ^ 2 * ((y₀ : ℤ) ^ 2 + y₀ * z₀ + z₀ ^ 2) :=
      huvQ.trans hXY
    have hbd_z : (y₀ : ℤ) ^ 2 + y₀ * z₀ + z₀ ^ 2 ≤ 3 * (w₀ : ℤ) ^ 2 := by exact_mod_cast hQbd
    have hvv : (v : ℤ) ^ 2 ≤ ((p : ℤ) * w₀) ^ 2 := by nlinarith [sq_nonneg (p : ℤ)]
    have hpw_nn : (0 : ℤ) ≤ (p : ℤ) * w₀ := by positivity
    have hv_nn : (0 : ℤ) ≤ (v : ℤ) := by positivity
    have : (v : ℤ) ≤ (p : ℤ) * w₀ := by nlinarith
    exact_mod_cast this
  · have hQeq : (u : ℤ) ^ 2 + u * v + v ^ 2 = (p : ℤ) ^ 2 * ((y₀ : ℤ) ^ 2 + y₀ * z₀ + z₀ ^ 2) :=
      huvQ.trans hXY
    zify
    linarith
  · rintro ⟨hpu, hpv, _⟩
    obtain ⟨hpX, hpY⟩ := huv_div p ⟨by exact_mod_cast hpu, by exact_mod_cast hpv⟩
    have hQdiv : (p : ℤ) ∣ (y₀ : ℤ) ^ 2 + y₀ * z₀ + z₀ ^ 2 := by
      have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      by_cases hpc : (p : ℤ) ∣ c
      · have hpd : ¬ ((p : ℤ) ∣ d) := fun h => hcd_np ⟨hpc, h⟩
        have hmul : (p : ℤ) ∣ d ^ 2 * ((y₀ : ℤ) ^ 2 + y₀ * z₀ + z₀ ^ 2) := by
          obtain ⟨t, ht⟩ := hpY
          have hdy : d * (y₀ : ℤ) = (p : ℤ) * t - (c + d) * z₀ := by
            dsimp [Y] at ht; linarith
          refine ⟨(p : ℤ) * z₀ ^ 2 + t * ((p : ℤ) * t - 2 * c * z₀ - d * z₀), ?_⟩
          have hsq_exp : d ^ 2 * ((y₀ : ℤ) ^ 2 + y₀ * z₀ + z₀ ^ 2) =
              (d * y₀) ^ 2 + (d * y₀) * (d * z₀) + d ^ 2 * z₀ ^ 2 := by ring
          rw [hsq_exp, hdy]
          linear_combination (z₀ : ℤ) ^ 2 * hcd
        exact (hp_int.dvd_or_dvd hmul).resolve_left (fun h => hpd (hp_int.dvd_of_dvd_pow h))
      · have hmul : (p : ℤ) ∣ c ^ 2 * ((y₀ : ℤ) ^ 2 + y₀ * z₀ + z₀ ^ 2) := by
          obtain ⟨q, hq⟩ := hpX
          have hcy : c * (y₀ : ℤ) = d * z₀ + (p : ℤ) * q := by
            dsimp [X] at hq; linarith
          refine ⟨(p : ℤ) * z₀ ^ 2 + q * ((p : ℤ) * q + 2 * d * z₀ + c * z₀), ?_⟩
          have hsq_exp : c ^ 2 * ((y₀ : ℤ) ^ 2 + y₀ * z₀ + z₀ ^ 2) =
              (c * y₀) ^ 2 + (c * y₀) * (c * z₀) + c ^ 2 * z₀ ^ 2 := by ring
          rw [hsq_exp, hcy]
          linear_combination (z₀ : ℤ) ^ 2 * hcd
        exact (hp_int.dvd_or_dvd hmul).resolve_left (fun h => hpc (hp_int.dvd_of_dvd_pow h))
    have hle : (p : ℤ) ≤ (y₀ : ℤ) ^ 2 + y₀ * z₀ + z₀ ^ 2 :=
      Int.le_of_dvd (by exact_mod_cast hQpos) hQdiv
    have hlt : (y₀ : ℤ) ^ 2 + y₀ * z₀ + z₀ ^ 2 < p := by exact_mod_cast hQlt
    linarith

-- Packed finite witness check for n = 8 * j + 7 with 0 <= j < 4096.
-- Each 48-bit record packs two distinct triples (y1, z1, w1) and (y2, z2, w2) with 8-bit coordinates.
private lemma table1_chunk_check (base code : ℕ)
    (h : ∀ t : Fin 64,
      let r := (code >>> (48 * t.val)) % 281474976710656
      let y1 := r % 256
      let z1 := (r >>> 8) % 256
      let w1 := (r >>> 16) % 256
      let y2 := (r >>> 24) % 256
      let z2 := (r >>> 32) % 256
      let w2 := (r >>> 40) % 256
      let n := 8 * (base + t.val) + 7
      0 < y1 ∧ z1 ≤ y1 ∧ z1 ≤ w1 ∧ n = 2 * (y1 ^ 2 + y1 * z1 + z1 ^ 2) + w1 ^ 2 ∧
      0 < y2 ∧ z2 ≤ y2 ∧ z2 ≤ w2 ∧ n = 2 * (y2 ^ 2 + y2 * z2 + z2 ^ 2) + w2 ^ 2 ∧
      (y1, z1, w1) ≠ (y2, z2, w2))
    {j : ℕ} (hlo : base ≤ j) (hhi : j < base + 64) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ := by
  let t : Fin 64 := ⟨j - base, by omega⟩
  have hj : base + t.val = j := by dsimp [t]; omega
  obtain ⟨hy1, hzy1, hzw1, hn1, hy2, hzy2, hzw2, hn2, hne⟩ := h t
  rw [hj] at hn1 hn2
  refine ⟨_, _, ?_, rep_eq_x hy1 hzy1 hzw1 hn1, rep_eq_x hy2 hzy2 hzw2 hn2⟩
  intro heq
  apply hne
  exact Prod.ext (congrArg (fun v => v.2.1) heq)
    (Prod.ext (congrArg (fun v => v.2.2.1) heq) (congrArg (fun v => v.2.2.2) heq))

private lemma table1_chunk_skip_check (base code : ℕ)
    (h : ∀ t : Fin 64,
      let r := (code >>> (48 * t.val)) % 281474976710656
      let y1 := r % 256
      let z1 := (r >>> 8) % 256
      let w1 := (r >>> 16) % 256
      let y2 := (r >>> 24) % 256
      let z2 := (r >>> 32) % 256
      let w2 := (r >>> 40) % 256
      let n := 8 * (base + t.val) + 7
      r = 0 ∨
      (0 < y1 ∧ z1 ≤ y1 ∧ z1 ≤ w1 ∧ n = 2 * (y1 ^ 2 + y1 * z1 + z1 ^ 2) + w1 ^ 2 ∧
       0 < y2 ∧ z2 ≤ y2 ∧ z2 ≤ w2 ∧ n = 2 * (y2 ^ 2 + y2 * z2 + z2 ^ 2) + w2 ^ 2 ∧
       (y1, z1, w1) ≠ (y2, z2, w2)))
    {j : ℕ} (hlo : base ≤ j) (hhi : j < base + 64)
    (hskip : (code >>> (48 * (j - base))) % 281474976710656 ≠ 0) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ := by
  let t : Fin 64 := ⟨j - base, by omega⟩
  have hj : base + t.val = j := by dsimp [t]; omega
  rcases h t with hz | ⟨hy1, hzy1, hzw1, hn1, hy2, hzy2, hzw2, hn2, hne⟩
  · exact absurd hz hskip
  · rw [hj] at hn1 hn2
    refine ⟨_, _, ?_, rep_eq_x hy1 hzy1 hzw1 hn1, rep_eq_x hy2 hzy2 hzw2 hn2⟩
    intro heq
    apply hne
    exact Prod.ext (congrArg (fun v => v.2.1) heq)
      (Prod.ext (congrArg (fun v => v.2.2.1) heq) (congrArg (fun v => v.2.2.2) heq))

private lemma table1_skip_nz_0 {j : ℕ} (hhi : j < 64)
    (hnot : (8 * j + 7) ∉ ({7, 23, 31, 39, 47, 55, 71, 79, 119, 151, 191, 311, 455, 551, 559, 671} : Finset ℕ)) :
    (295554082009368148472884844630722700441326253345548112341980455920586619878617294778231889786030711639055276141198201213438274929890827624824398428743451871130400208281448133290467697288582302383832381351930111914210994068176839564575674843665357187212539871704163381344168787364046904615363001982336445030665486199078035110225168989516234292662516825309810750672186189899977593055097340487786458770636769472889714066681883478017243090900739066712505515155224186958736095704382548407434581445194222786724652730179291757249672507504936036260795275561122916403849890238873402429772580276515039429326606654850474816212074151393167802880174451348222730691448953762968471864081831953385569719260332562778808986940470097317084062148464243519815352557156925227468220918583566030300924240088331922668124964485912656672640951978691039770284150499074184273261676416239736791859435184380650166029508168440929881881311724016937312714752 >>> (48 * j)) % 281474976710656 ≠ 0 := by
  have hcheck : ∀ t : Fin 64,
      (8 * t.val + 7) = 7 ∨ (8 * t.val + 7) = 23 ∨ (8 * t.val + 7) = 31 ∨ (8 * t.val + 7) = 39 ∨
      (8 * t.val + 7) = 47 ∨ (8 * t.val + 7) = 55 ∨ (8 * t.val + 7) = 71 ∨ (8 * t.val + 7) = 79 ∨
      (8 * t.val + 7) = 119 ∨ (8 * t.val + 7) = 151 ∨ (8 * t.val + 7) = 191 ∨ (8 * t.val + 7) = 311 ∨
      (8 * t.val + 7) = 455 ∨ (295554082009368148472884844630722700441326253345548112341980455920586619878617294778231889786030711639055276141198201213438274929890827624824398428743451871130400208281448133290467697288582302383832381351930111914210994068176839564575674843665357187212539871704163381344168787364046904615363001982336445030665486199078035110225168989516234292662516825309810750672186189899977593055097340487786458770636769472889714066681883478017243090900739066712505515155224186958736095704382548407434581445194222786724652730179291757249672507504936036260795275561122916403849890238873402429772580276515039429326606654850474816212074151393167802880174451348222730691448953762968471864081831953385569719260332562778808986940470097317084062148464243519815352557156925227468220918583566030300924240088331922668124964485912656672640951978691039770284150499074184273261676416239736791859435184380650166029508168440929881881311724016937312714752 >>> (48 * t.val)) % 281474976710656 ≠ 0 := by
    decide +kernel
  have ht := hcheck ⟨j, hhi⟩
  dsimp only at ht
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  omega

private lemma table1_skip_nz_1 {j : ℕ} (hlo : 64 ≤ j) (hhi : j < 128)
    (hnot : (8 * j + 7) ∉ ({7, 23, 31, 39, 47, 55, 71, 79, 119, 151, 191, 311, 455, 551, 559, 671} : Finset ℕ)) :
    (658564786539783087565792488208574532742520752965625234711282602674605907348665041734522386468075753950648624930710895307604702765959880172461755604422894872556635847285686606627486569001808217103658804432109295522891541327293763427296426566447802325095167988337589452839243620805017252628433407686671666030634022478968841519755389190009000257096143286896756386219086170236795963435752608945436323203551469837256303753777786970295694217727686375874551830876890245098639490863997808489498840324360008823874063353249373645305564758306395836552810206256794920151446145088960507404681870851307052051712691194066748522315840987427125784742931632679090938378462940670567254901962258732284982770397316436064116763100749600025773076931602911354257467800640015348018346139892230696819311705675447571492003288834586663438395652564106060712193862752753845051071427516151532506831360238870317726866040934087199261741132957035184830874117 >>> (48 * (j - 64))) % 281474976710656 ≠ 0 := by
  have hcheck : ∀ t : Fin 64,
      (8 * (64 + t.val) + 7) = 551 ∨ (8 * (64 + t.val) + 7) = 559 ∨ (8 * (64 + t.val) + 7) = 671 ∨
      (658564786539783087565792488208574532742520752965625234711282602674605907348665041734522386468075753950648624930710895307604702765959880172461755604422894872556635847285686606627486569001808217103658804432109295522891541327293763427296426566447802325095167988337589452839243620805017252628433407686671666030634022478968841519755389190009000257096143286896756386219086170236795963435752608945436323203551469837256303753777786970295694217727686375874551830876890245098639490863997808489498840324360008823874063353249373645305564758306395836552810206256794920151446145088960507404681870851307052051712691194066748522315840987427125784742931632679090938378462940670567254901962258732284982770397316436064116763100749600025773076931602911354257467800640015348018346139892230696819311705675447571492003288834586663438395652564106060712193862752753845051071427516151532506831360238870317726866040934087199261741132957035184830874117 >>> (48 * t.val)) % 281474976710656 ≠ 0 := by
    decide +kernel
  have ht := hcheck ⟨j - 64, by omega⟩
  have hj : 64 + (j - 64) = j := by omega
  dsimp only at ht
  rw [hj] at ht
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  omega

set_option maxHeartbeats 800000 in
private lemma t1_c0 {j : ℕ} (hlo : 0 ≤ j) (hhi : j < 64)
    (hnot : (8 * j + 7) ∉ ({7, 23, 31, 39, 47, 55, 71, 79, 119, 151, 191, 311, 455, 551, 559, 671} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_skip_check 0 295554082009368148472884844630722700441326253345548112341980455920586619878617294778231889786030711639055276141198201213438274929890827624824398428743451871130400208281448133290467697288582302383832381351930111914210994068176839564575674843665357187212539871704163381344168787364046904615363001982336445030665486199078035110225168989516234292662516825309810750672186189899977593055097340487786458770636769472889714066681883478017243090900739066712505515155224186958736095704382548407434581445194222786724652730179291757249672507504936036260795275561122916403849890238873402429772580276515039429326606654850474816212074151393167802880174451348222730691448953762968471864081831953385569719260332562778808986940470097317084062148464243519815352557156925227468220918583566030300924240088331922668124964485912656672640951978691039770284150499074184273261676416239736791859435184380650166029508168440929881881311724016937312714752 (by decide +kernel) hlo hhi
    (table1_skip_nz_0 hhi hnot)

set_option maxHeartbeats 800000 in
private lemma t1_c1 {j : ℕ} (hlo : 64 ≤ j) (hhi : j < 128)
    (hnot : (8 * j + 7) ∉ ({7, 23, 31, 39, 47, 55, 71, 79, 119, 151, 191, 311, 455, 551, 559, 671} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_skip_check 64 658564786539783087565792488208574532742520752965625234711282602674605907348665041734522386468075753950648624930710895307604702765959880172461755604422894872556635847285686606627486569001808217103658804432109295522891541327293763427296426566447802325095167988337589452839243620805017252628433407686671666030634022478968841519755389190009000257096143286896756386219086170236795963435752608945436323203551469837256303753777786970295694217727686375874551830876890245098639490863997808489498840324360008823874063353249373645305564758306395836552810206256794920151446145088960507404681870851307052051712691194066748522315840987427125784742931632679090938378462940670567254901962258732284982770397316436064116763100749600025773076931602911354257467800640015348018346139892230696819311705675447571492003288834586663438395652564106060712193862752753845051071427516151532506831360238870317726866040934087199261741132957035184830874117 (by decide +kernel) hlo hhi
    (table1_skip_nz_1 hlo hhi hnot)

set_option maxHeartbeats 800000 in
private lemma t1_c2 {j : ℕ} (hlo : 128 ≤ j) (hhi : j < 192) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 128 749430269988540096339339630285564473616775220879679510938882833832644945661595057364852492178959012501183063344453649971576566380182441539280506664307363943416240784418693428302853574146369716873943934782286464361750228893205917805402740375241544069246717291032780379741836830484198883889765316006886200779943040995953270487937821826587527039379212268502508875129296069570120795122481230420073933657498329102301221100554148232219048811088163586598832610783915305613009200954805745266249772160415700188315401994265080688573472254609340764378687791864514549193564782322242186354909634404145129789846215597575820168251852789745249428465266716382858034453032127975580664347909253351638089875607628110888889109485186860857662701999064905956978792552447004487926228828884369363470826733352274250862936656316018668112014706982679658839155668578652601779226864252904297248708028849580898434089826940470692082716494149473414013453577 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c3 {j : ℕ} (hlo : 192 ≤ j) (hhi : j < 256) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 192 704134143643680803537711629091676058381398554419566329304853502512603309294434979204980959528618885307186842819974185036907810744853594760126862904031525625451371900805735689208992855959721114895389961447343008525647109380200041808226583727475341001404948084458311708193400141525083334108811683756230652732984483818045514465676467179554218247882167398007641417375731788349716809578947605864000768961417518360996802138869074095365152385715009910616514184442243158559285581517375562984289462357015347454275270770914686389830991922820295112244713922702616834674061602529522045487418822843979913427313928916507535359517275420517256323264498693694942209571324511342521950587193188048713405644877179417193340328489156759363582190495195742429381393650633749391752259900204441397836108034792119505367827657921303921293635205821767810670204981222628792704109602618102352120543932915174171951247056613354106142897102347500896644435213 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c4 {j : ℕ} (hlo : 256 ≤ j) (hhi : j < 320) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 256 1067054117565628104397803006884412676159545800609550732532485595477042795919155735635741398688373581244073962595029663287579267027176101026540786305908024383982130624060026121643895016703304703467494607562921843107022807034996272770199036259373932706095566394200959397460864322905250674118010465228346594144915399057843903430786204837600342233633454431818342059625905918280601012982198863935586733480384062799889562009756999413450892879923367751720146791831699031231989538069940042947990215027439995637077556069233795047803632035894263624661344253244413558016133688137324136933700964460631173592909466989056688117793606445536285373601246844160721139630732902782766556433019120577565462625903219816431441184383232141371336859526055014249051018118700117042852688128647786539662951805751828233762705892985095932252016150633024666141630825928124461018275029260507448642888518324425712340367711666018918750756294616362429828497929 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c5 {j : ℕ} (hlo : 320 ≤ j) (hhi : j < 384) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 320 885509119024134004558699268647952980953848562646747996360820813907581391740272324769835045206395857495418138624778360980258915334435013444604884594112640080561964810690818377796062332436938588735389558366663386437311048595684982159088070434753507299887571741139178608088365498516505945001662038487926153544445007388248239654492068315626920549172751273398042533241515127210859157454191588249247836937652063698238853160316699273500878941966569208042308100091905314680779890807015503615855501792107941738910737539949070018096005689607824879939661744459884959285249336102951019771305880536182912383711534915283098572712684651101097871306517469191879330237199609489432898248897276847845065760532405154715762460937499251285620278064773902561407361475358903682849976955629967914560712189791698405848697381640081648983417739012992071024243806321089768610333209025811629799644655704967982333377777053317549760139817663263867692452106 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c6 {j : ℕ} (hlo : 384 ≤ j) (hhi : j < 448) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 384 977345226589609306602036081675443442855068708405988807160038623033905028710950669837433848858396659210208403669377757316249320372250007754550547190135945955569750087588031366682341597982594120488825246740009226775273110091445316831799337891205012390334577903804091204826514073182155603209915745466275970230175491425882255105988367558266419114110950386608150637562800097711130298524122367310420978773990826530115193113326483044171911405615783199267331661664000960468410702890640315130537070025107812112890450434791140096181116387599622143680416506224895653082803451620512907800099822233631860689935518914306761250717657865790290718433455810698770183152542611204097008623338632463072919515972614475566950863254023081090470160378921719233196209001697411360165796662013573171690222903027599619582055308911963480277978666378374919485278072923391161935999403933932611271237939077094005484938243487576482497717563495875874649473795 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c7 {j : ℕ} (hlo : 448 ≤ j) (hhi : j < 512) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 448 1339027251282567627706656177449385226604821401241363141267407415495280805410574645205906367343687823041255164230602643500638355771660303308194725274252720382980130162453291696598853040905038190952104529866815219498684675388670064331856597450027947332211840773017970430365009819307996271444068781104007371972905792064511657578559101247078261349968135551053348269695570366101434072480500113916918813522595723928445107281504266987617651012435013585557156848267921253432231910920088362375914539821899817481063004232526891591355950524564995047173410377338505162805026366543096004571465795627530174571930961021653694981501823579041615925212534896823832901352752448820710578272097842490875536854991864428124608726625633961902828729734554150380247506300278106169654186129600619047452336060070015135614361438113205555325217979383319031935722628263681411275682462402171858772872174288521768356665020482199968453582353906675968009373193 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c8 {j : ℕ} (hlo : 512 ≤ j) (hhi : j < 576) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 512 1293731114169312772064377438827349308716028343222039358014493624630108117136530844956003275354941149045898414437688356171356934069802112674369224484336762872811838655918586348200497512935486357570922390383087835153736152384462907135313414368581530880080750939955597796168753742226432039566768677243976670087375317820742035697885464263666100079883336341880514780151005338162231014775134064052121113232690701901702056429473623168274398845696458873473223459827321704926000458621996903601649004224575376369133558859833615526470255850952085751418003583922895326211075564933183991291130480752173331238409051516165976761862599732296958681634616453683482073874008034141784240928481268712698090246235166077764412126513452397835747672059757503608357039094452199585056043967744883798526576239738825066444966193084860136002511537696216129745974195104394868875349549532343223481131156072227368114620690499372765717554910276303582960484871 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c9 {j : ℕ} (hlo : 576 ≤ j) (hhi : j < 640) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 576 1340268674111874732247941696986481273276473865944329259452993057820844539314367610329164476127592160435868852295772523056341943944855882661998446629252856260846857884120883312751231724228537037757064216884072616047231683668985759174377842099740115871200716285558513275515182662147076222367329013038342987707514658845205991009332335407029742019804974711069768712530631986313471690541836109975985737380650204636035015388702146497885074344279404752170689337155143456471335995881862836465081079438234655021341680089307283043956608380708220805431093710842388352258118755768529340656167200125623645476254392884625461957941820383693756481062347066711627788746158657919083452900131521743247743567604026631060724978250763154062933315801515019706430680469866080804065821362386184186445268520847996586132409788916276343702152647991212308465068563155373101095086129077825290433260321845662745335819864476247683016218026972038466065597190 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c10 {j : ℕ} (hlo : 640 ≤ j) (hhi : j < 704) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 640 1657091915349210360397293277787058510365821882706161647732924680235235211026322215282151131881007908768314945737378084201459860451121228952013558193541222572027499157455365056854920350195921343231766717901786431453396292929974254170268113306132845352209309004818171477837039359617410054329625759609163570724629701176810847769057199561456690991160993113913737690761326842791128346863455449341760104054323539297017938841244335542193096376835880744987951640875887293842091428446911547970886983104551165470520970938218456223942800702278221422311871609118656926458033156008336927865265533445070793783591067030902083513580334606269341171083260924769193986197915279178151386849497277586007502849891206110788491432998164653925352224073622515878842566736898674088783611666237695369164210490562983272715963631067787958971042140511250827893960560593352732162793642396551436276841742968540631615158997131988997164562536463246841059148038 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c11 {j : ℕ} (hlo : 704 ≤ j) (hhi : j < 768) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 704 1702215597229172139271578120117935964783312946350644347562999890681544340179537604932537428319583702143547972637441043547912491609046647418196436083364155034408728428830781906671575154084979709565145757651871340965570182514959748584809362330919517549494969445317023802590695993006376608170071198674680736026370766291863453589836866849687067843654470724805425417326547583389268565861818329398000378995721109970342034826598912798122811243467443587071866156709932700436756264922656777135918008500772083659018106260634680147922213966053511120831410498110587104387238348788715543221983139645216202305525846424837669109278802796194661793607682783743919538180282215179588091777335657398231040166446584300495321362398895886994356133064284522160987685619974645693081220924220148852010237886332891107424983947102775853533526447226000322138113231737004602854801780859215488813454821787904399720711886503483855813735750439625459050938626 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c12 {j : ℕ} (hlo : 768 ≤ j) (hhi : j < 832) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 768 1522173806119970783975237301615970596907275566388517624440890348759459245436211792980793881830865909125737522206515884834891464657864829363571122392471827859725722663235792318194297711162542361674131710079001065138579272646338908488467354853923500002384840654316374863139302133364864523455458014808136854382238017670955133209302937597017741396336730687369371542647316924337666171308790612466167411744027909827974116685835732173223142844802599904303719999144405854981977981174929654131106724832551278017978214747691967653920079013681214563641957827256742111426693150401607386798024715385205157440758648978660570987482330312686361487405708283525496247744867198124642329891615785579865271044192299353297076601688231852027219613418200356505799864003394996795348631831003471371551535708412492665534341494469411803440013307166469016542613760413993322444053945127770653221960987191039144300045867582099280939944570948741316666523914 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c13 {j : ℕ} (hlo : 832 ≤ j) (hhi : j < 896) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 832 1658158813325746808524501929299828661050577955778623652806502527273294194050425083450817784432979724991255229313134130280454568064509726818831687753337522973971036709225547716725078533370328927985977285477694124697178187495667980037343381951740148972354057986938750550672647173840426181793288090864344377568542263765022996039446193951331983326420772465970024076728287246323085969778862834169088316561854100757684229537334246363649273096066913441947151645703009904900372058386825197807846858116160338503744029857714518016599653482645631461149831496162241449731045187261320389019191446354013782720541528498300310158646936106934838879168899259239797855522741333445340005628517702638440824149938849286015077893205970795280659266106395010837063128095229349628308432714171450800708888772914632628149835605923398532415314580585393100226006509873283749291445351514065290458025299876359753476843530068205889634492470192993995728947469 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c14 {j : ℕ} (hlo : 896 ≤ j) (hhi : j < 960) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 896 1703635351328319796848943382950795977414673643866581160873832891029632163224482186923261350975933716976997067254375225705208370965350564303137854972001711844734737031118619806021767200108095869151948037788139604154113338297430565473654106729606068626968613181101036160468753377594048859810423702194438864458086004479398415573255429645805455405835939491488153792491942996719038384384885762831117115445431723973563443768215772368585559795264902170650784708811352550470703206994109028250163793120349654562393366031702405350122362372870647146268817402597772673160870544650454979494285898991216913631203331620105967924285568181170511855036742891563405128635765408117399580160333446158689512411973970830792516987626225702860856542098444616967060262502668961165240079101306372379068569476127545170471553238935244252800115606231230449208245457931798189461073237574102707720974507524683932197841533990200117965283457855605306601570577 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c15 {j : ℕ} (hlo : 960 ≤ j) (hhi : j < 1024) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 960 1883680610674858072098980694623408232280961892204075242370808601009634075127302039878240124186945541109020911570584193632717765148252823761406717266927950359724485562224674356260226156630522557752908937804597692293296888996593629057112578843812018691910013269630544039248341512944646704155518143854125647995621266073417218979400984514155765366620903575922745891067509956340778895849503129857124152365811679112468448885201004685665666030315943664176504129202487646212005053576856883700592183296422976288720261799555596480890972934009841416650670568660448048218479098399964098406247195783598639544403202746006577086699516958647881187409355370073069176149946687844916447577924179502305237376454974896668940686277415046679097271352452448176438924108551039667126043420337298934314096904286136025954581616060989277032586938104367886476257933951112805168962486653867282765053176022417090888310806901314988162964291003596913612360205 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c16 {j : ℕ} (hlo : 1024 ≤ j) (hhi : j < 1088) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 1024 2065227002444877549119719619004622541314261223593451854240261515181188533572009456222254847803019394600039664268520530946758699125252211813020133771566481077698855140760417999155290157943757500419363838051072440119166692092385902530830003352339966865608315775224781972971894749658767819481846855775355832883208571509820732335657389060827843431656706949051134193690572510885567139095139290372809609623458328300842484179363103968596769655378043267055275624563383461106153984073516565712876347938547380630119774473432859566923924771931083091547538414031217419791499569666932908768644535021803360655048452865202059137928459116811397667049546918102355902639563293081152881341049231087922510724347751314406827039927840179714006612976399068786244724298299418305522430458998923754278015113890062599530823397675573155070647582247314918832113325216716434594257154534387886530397507017436217624202441880059723842162354109802622253335306 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c17 {j : ℕ} (hlo : 1088 ≤ j) (hhi : j < 1152) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 1088 1975606058362243542070726675843316126296917637609886994101465183095885708851534723394782806256640649404673830097257349060549728290025057423855664142100978488067246796759487509534579523688336579495680914176506382815026311547205298782918323273943337901223900979569434297825808858007401172230182924548962508259282801391799115097453543489048094070844971581019376156367561621877704587046585343145488218270280300768533311800331902907259860941737504358949738444722556221220516129569271465633161718350496580376070552094101240138058337838542048251097540185381294258501250569644112072857425122340364499196400687013036771270111695140539710454771366746806391134013869057134721684956680847764692962604282293129151208719018236970108383055043207593550550356856603375299791538154014462277637263693621866977575841749752776702135368887382540307536973137122386337459992760465483322955304348801669849640665441447894105720461637704166597780635909 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c18 {j : ℕ} (hlo : 1152 ≤ j) (hhi : j < 1216) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 1152 2066380462186243655488186447665355325590175375496912856486637411253991956313708156879473844562989399485796657657719202978220014056419639806562166405118635739693542165691372750958371800577700500362361137153587875121063746975709243130334939707068827672862383343705058289822668140435103948210295168132742845756034165896205156877931063894003290511634415111789013465990312282193894953416712477635270317387062045510046345414578875870573525083968126032730885555373257651846363804316143154614567774436945012990297775618260016960102370327728032297833263045687468465280834211865171787283582351274555864110996383376210198240120232613061602903793822412159317299383959192220280846718414649824926039237275268631206344940909118411683261469843761918371825336966022726305074751661816761845717760798862220121730342661841942814720841594921055035153509954435374746642310836258763425154183940087080330233665887841259688534994131964235048266959630 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c19 {j : ℕ} (hlo : 1216 ≤ j) (hhi : j < 1280) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 1216 2247307700812650960840518368941016946690125963481686195861849373773702029644628495669472389721597030096426166661679100142463495081221924573586810038876621935881312162006420765337308273839633936668428471585944228844187594562845266882150323138602212924196583900000215027179323137132397205967136215539369809397084409582488043770083101016962018194802521790495164216988349363949637496612982000738783980354377872577327909008659448935597532830068934139127571552083793279496882955086707217107847997607563827025901980694699667541762819788732623902807376096153315780242508086721463537650477385828449769402362906212173473412648241424414715024795495466288058343306208778455073384476691773869307720238421595466188932297141258073994971976374330553788546125615333867972806807555534859231515898215893635979261160396953085352069255745115337098734772715914267840085525730723095169244660142069677751725250567024970780845524920331034922275898123 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c20 {j : ℕ} (hlo : 1280 ≤ j) (hhi : j < 1344) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 1280 1976228677043293284052923497026927570410755825405881554503957504532910536256998785711164011744463495861415374182830154676380634648633232163622221450380254989768360328366490113704580507778354672868097614042072826727147508174743763596316275880993677993077805842252478051849725170981705892396411359771840443381716070148350708820892810045861149256995521113685373599992694582551296756575249667538560778773072720010753559545825015550603179464976998305456320870930667623228771671726539139766644474698270643350178248026019879008668261230568549262957177586114315451946669066070488500546839548038624087615330073859723519293617350367353042907176650303662315495945506326249409922612291940162445741088510804610785698300846789841791076639997833650198135985961465718457027903864699294917296881410665302025213902393633909527371869933580321308081852348372733431881241569845833764715890622592212568298539100919076725132935023943024768838731275 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c21 {j : ℕ} (hlo : 1344 ≤ j) (hhi : j < 1408) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 1344 2157069689347635191648623335964784129401034845113776407538508472666429921612168274893235339161030691316964077359653132042188975956791156480485203154424639165209824859347863526128118401239774816636970778742822330727063191190117874941643055084061085721826068147243075531492240670679187506039827894737554342706238424789699205354927735916243263924028657561608711838449264676777520271800981219552021145047305962345265007142168055436824368177332081793746207720437742371886052725111466268838752185536996011261373770019125794078757591739448390713020606528865063509482528016444965651091647933406242012502930678854123029451895066353997874340358397281370975011373836346425949246564025630381177867702461791868993106807233102470794275432378006095098224983175146270213901189615355363179516587073826010628756398293721569399843071306404206489518003547159131231746683039388781221183124043694628463264342248649506480684501027702239221967684869 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c22 {j : ℕ} (hlo : 1408 ≤ j) (hhi : j < 1472) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 1408 2202457587881741166588170685983943207595297858019214737007318641576607694539197864015685745590135278150175945940297155476536385202936186790346352062576915858784940255859088009390542883102402401248486858578305874416502009441490499440625387930503002026215263635038475950798684066536427093580983942938628648946045071238220158661348808347954645171593565816170936235401993025063629315581556103500273319532814928712679509952998847147970958806515469429818124217092536882711337483587291342685223685306873430550874441739736072314371109908874446437163201736842229852674330915944538091830059752871975970689710065576752354319830706280606448725287139736557954542639609526859895507057581492936939479334792446823424715309723144050978027556110934579433846678644426236148112880502111441454050000698887915657398204799144589587200292822890511004456610109964429178869333446502886268174797988187390969353040803813094116805023429327113976417815051 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c23 {j : ℕ} (hlo : 1472 ≤ j) (hhi : j < 1536) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 1472 1975966897877115240557340551017549241319207384438882538726336412564015888751636055285373957248988218887948544471247123802471658171356435195666243629345293615355686026467223557415096164371350097370261039481855903934723744687687959813018166444603919494242795163439332668172348906133979203403114621053961031680165306544690967337243416034806258000461134498964350667660535093825706701879159418947830944564930552242899686324970563867904346465050066352527067455425628310205507720260974202581845335855553933304225725898890819791190938742099440890802148761586428325907879493736759041911052806726595929184336736261108618821799056136897256019785199672403311219113263592305889371948506050364184277469596647717887181882956830692629940568545516981933987432295221746416376560195629704991306121482162615228409989019045853219750929212378399742366667179546128030067627475057391923148148143000296868832049600494581313460280060625997179256375055 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c24 {j : ℕ} (hlo : 1536 ≤ j) (hhi : j < 1600) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 1536 2022149851441799122860025820035120844169514798867927917785874834564804311599129174538032745149868506745148613355230182324052280911211362383554407156963485346355014364170368036851411206771688717934432475678635699574405833461164158078343832779039352603523543029337617786650507664359665988062753806089968769761073791780814682809998854196194004650907111886601688293765045952579953549591878443274896848726592930926088862667025336922748369514227653130663237229360481243076150757484905836647834440140689480980322038754352268751018573229142456015390566082524025237264602412332371575810093554578763996204869864379853213763215591584999100122422850917962554580286890608176342354177456479686707013185594326957917848383705344985153895185214410211273896605780198513891202976709891338571289544341802712654290534676983420041379860876733820931791204216944238398440029760761429675460935866739745809800859056346884942938138252345740751553236503 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c25 {j : ℕ} (hlo : 1600 ≤ j) (hhi : j < 1664) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 1600 2565197842721224524018500161656926587543625634243526046450553230474130778264772704012425265592072763084747582636207739868380288954402532708024511129113081662277247026628545759279985667247717328832665409267000756106277559754111460579825753363353642446747196896406463486475599527223048105693418606885235468901607454520985693732471905786460011356528615646311678384508180518936685839438681420870985268519703379358261126485706882607391617650439423070817874883434170711433459985193019587756118438840814289388959635608376009510799286859249912095123235792650043774249938752745151813293826185399318837771672101115215666161155696133054356176646642636725770026229857794421541226173484335126850622348046243427788235962183309493093672601712725555138693962635324404805892058160951896097822387494845133890476984470788365380547910379038736409268230914695898266506810292805685854195575646454250097341144303581920395600422565714865043933299203 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c26 {j : ℕ} (hlo : 1664 ≤ j) (hhi : j < 1728) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 1664 2519902755219947716046992844401680197175677292378214656683188403417784241965533735240915781887448161104949083904921838123173712495223342749979173467814197412686321872180256371258692811814512999171499961699320588247480476756420588195889196261292554103635812152715179058891929704677396414552387160678167092587361655755421952716568066034759640575413770436579152251176729556936140275520515759335096416569996712402858624478782809633648128745904454236889287024942087547044168110950184759324003175888208817705109696699390590354480024469167465959243191232530842066188859812027239923644045095499168361135308574686050455390992863736487549006240165546389602681105687571737783861342303682490998154579611266642799876192812945496199557892808908341081260614999962627303214817174329799632851537504925384594963747847917215015854695093805208176640374607767705142870724290345522494041524149618068018245092652469385488828269767569962468524361490 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c27 {j : ℕ} (hlo : 1728 ≤ j) (hhi : j < 1792) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 1728 2474252715056193622530430213230047957505214670599302031629251095475122345682024879510325635987133906358374028671914188333671864513325657942972344276905960558809410123132192523559985469357217264258266792984298322497383830857378549015361118851121303861278314065098014453035577357517498747377804395047406756915611451600044953269701392876344680461762515041810582097520327470986354849908001408387142064001476493781250021701012845532256746324185594625793318136081903594488006567574074834883341561823559666492513014721309142476771813441958967097816316791241054344026020008699668500886795810219181097029156424351267146661190016110708792639260270164318829312494683490528621834669675340199939405263493546929730927262722812527483621142240698485797632556005801265610457182902246466132746249118734319392289973566006290155240542478689277086707901409286780500518033197823205508037227107316532144584108015234274729877471757466245057563396633 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c28 {j : ℕ} (hlo : 1792 ≤ j) (hhi : j < 1856) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 1792 2701184581372142825392290798362030770654875295481133220484423454813191974747873522996538585003760841950575226690319428659294831348327253476116983103705573811729771854946060402145637636243646099981988415927312353481837667522951374896745964959240668414084095956777893255096377806515303561673150160409687343393515802440689508418095012601146339272976720147348210313827207760067482067860211312799428492122617132131055077452075954265091088128791270237198669633952135690863234603005891490428157938506693556315690110680121823592397550882127708657503811372698243971637622744318315849603182619842571871633470049733756863617867315959859003970652997986986985589407067541875377995399429523490669740397495011281111982433587775188339563552274540426376223913771365493791115738185911989343539093941403750307694541492339149224131431538666338008887369422177868932442096613683722191195578782889036653606290547053774462007159936424922031746123014 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c29 {j : ℕ} (hlo : 1856 ≤ j) (hhi : j < 1920) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 1856 2519906902564048241014873611368126485620855549613325490275745097018531342997668825614226286973957064338480736258788304905205215466371631802198154003037230783761245399954409538865686167918402108603227243650077770866268693287898477246134374751960367268376469763656204255572543477326047552083789469217066151782897782731479476958088637508053628353917382048522546412150753582239187938972782354168102395751581551941005663435907773931252753225534507380721846467460412665618970085614463152479009216852012388883044523624743934635332844914546378184740565934550321285164229395866915082422710903250311054980263193493469943983510640124109424232681311826530855739886140940523773657290822860381515806106553386377236705621880708788804606273687087660540185542422827731387095174632931678206921463159898854497908363134222559554696977745877594615955516002188676089590889539517717368527114433228198659398676931998907877895365021726434922484142615 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c30 {j : ℕ} (hlo : 1920 ≤ j) (hhi : j < 1984) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 1920 2610327411437317624857167716410983327078182304847606663181810473277374287488642172353861810577160756287232456419515934949453488955575325074697652771717241545283845813053037933480585386200290653755508892727173736876887607201650027896109911511047012189822210837405674668122841327577060784396179837920314005731941279751727199750806834620445559046514045914391848660275631922918387600245699118547402622049188634394323163573246750010523859357656607310520941001468153911104945356904332626512560304175660691302154712177792330481385200597006296312378357920862255116495637400865054098023509876026248582608261514411116634744109247963717586545965146403876226131146718544375144844356921744687463854729752728923331392624166051524178860827762015601224786980196731215919557407478226475852197541953489712678703356484342967385235731781856435534470886927651855743722490267906964890820979205008142044104759839461866021066354540121816895153834763 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c31 {j : ℕ} (hlo : 1984 ≤ j) (hhi : j < 2048) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 1984 2837347576305151967630920039836279733274166865300177533396087166581055998118876200306685690065139338005007519114043636506152299176531784917161767989022018995728832295253071812279258639444662820451833815716219576064866113772437550641415487483193306342395471979527631105854471990217382797872391083311206421912692666131983001100048948128331259599993688827084193884413554899513679620258135661436108116605452487476063390558732962663208784839957683514491334419180482497406237287551600317648190588095737863831115967487251870171652067804653956858132419240009033216980508418819663630692758563120563691978015626864571329033097924981450968374576583513523855812220541825685685971505043445440993905102642438134086247573523844782951745333381778113691353067045323548229520231065672996801899801661449813080802812414821841506190951038654137558807652608595454218194725782555927097546287187482916529474323748599645443415589750769594336670451207 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c32 {j : ℕ} (hlo : 2048 ≤ j) (hhi : j < 2112) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 2048 2792493995163161088751875658648367331579839827119980540454932021790738992382284355986996161560182799364277599345905528889837901840380714984754920600682243009683313044992462440054302547838700564029939230239620912152476521200927146142142233022891568210789386967141941498664886876899526727616906092945466406245921516996547592958176443969291688933315341426101777063869031735548676658098953334840686529921179435636228986130079164521597927558732325903965517630655362283025955989535874640299340442173398053251990321451592666015668424883866936873213862587068661264478182638910142333194296933003006357462391450673123720985837725809294364843793487886366008074876552366635165246785011604317181965693602793337321549303736663683279939568207278510121876216390025202590564375214439548389242374742901072282683861881159113921856570234462683886112790457292864014694443001084016945873531791198272429828924732090607593332516112925694959313161743 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c33 {j : ℕ} (hlo : 2112 ≤ j) (hhi : j < 2176) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 2112 2430904770729723115736040550007904796314955041413872030196793408634857366266246923092084630441830286575787176225575695461913499763151831146878866603752997797940822624066577983958506173153761537223340812881159270208772325651072901615115030864922170056023594360643624632409147453272087974837368289392458781063246767627394486863296896760743488454600132618400809699282415881534590864505143910839057095849894442431404582679865432219443960580890880003668911271595987811281967924410490631706839850749773674412307578155419723774869390047544845960071199256120040011327371064945460288317928049108673155854224451668983331921620999021927609164739569155518030576695676366611133728973858873367837727482235647119217690898681195527789627842408419305015637201813137559556349853591385128423670191748445085170788885225450565931520615594023295062198341055712839125312955938452584099671987100611705031142065285754808534011206959211378297507087122 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c34 {j : ℕ} (hlo : 2176 ≤ j) (hhi : j < 2240) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 2176 2838236481201926399918495388768489112526441109671260347771927230855210917872850650551359298732765313066657288470374658406706509628424648034122437138164780715014954195839092958167117014681842613043955132567749949668067160328639045455916235369401890836672143094615103926730040334916577229809452156614966028361790740939642396363730747696507817916736027850978399050404381485787486428441824323810593113090639559528972033523309891357510989466032135421048518732502526017272774256933317897214726913752820381344912331434533948237757825312604245158374196036043122139178743168481989183066280029034398994795416921433907429918281477541169880603227987907496447338419803285342284774063332881362651334030696113680743411804244855029075698252445902480324040816440061013819005509755303634862132582937331067432710862049567501196687841632550707071912832358862200837366223972073405149639883672128552467163628095560953912259605717873093576925316615 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c35 {j : ℕ} (hlo : 2240 ≤ j) (hhi : j < 2304) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 2240 2792674761157849009551336346419813100788947762285708159446658305650041956700102184845145660940145118736950693964564993888194044545671239020774277016343118697734050007382863117663417495052982063127589276862401407042656608834170055861693198359168399928243307077364072041759662346661800784277185160347142106227759397552145740653315017825134923650974276182596380379424594583823675904795340899869984294755576870013881532556723893408278199586234475380617159252072725985734906560243023374688901969453045030794626824114387640591058999301751914941295204022773948835575662647549896268654503783862211650778633739832211829493620543386438040587022080716184637219075747481180732527868194439683617913494058043697853462957632627505611634766849528660094246839356348504031131340122486553659009747932254432277625510379546940132270724511496970301390304188449255858545622108286093601113567669911649436722565601512766050289614263967367688714521362 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c36 {j : ℕ} (hlo : 2304 ≤ j) (hhi : j < 2368) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 2304 2883625405122298740694715174116679011232445042774307219829951049454019925761938164661227135754499660466989813266992773369403333214219592375076680176893948219392554561701794680236007676915448428790063774368003177913044826239437246206082980617384041093817607039496041729903007222055742333981782940422077443390136904367658839247071143804089387375964649207052037415975895197262117426340525070681638157643074315173601432387222755464598868436583443273007735615667063037263198483482719004305741090236502874285207428062377561541305268450808943715064257692587285604303197519479497082798432734359128376194481898829162718831339151867162563557767444666675048713529264508965681235138918391205058640890006483204047716977110817987868994446509699970069847041741552658913168147708176355636106484326748711624890577023090439437193716479261382101622387362441126574298709022763788925637255996617614749480003212628475361078344654859856513131680026 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c37 {j : ℕ} (hlo : 2368 ≤ j) (hhi : j < 2432) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 2368 3109672527269334978321000002010588110359000536071026076366364197805415941706406590188268523088690319509992167662429581235479775954143297457595419890241204668225225780594696972473773597068781320367667091206860310221044938725405783649718541319004773871491391668534084962873252601147979559064222007956155258601154669275993892948196939075687887197867076906164697331497304874717259200395457321288683822280170939450055218073222977234872592794353550408147957587206262463546891249584307900392295612198111770189240513482519021157800267707958192555677294756489790360524696290768397695691101373944458061393501200435457976936518854715261117799832785729556789443244260063117049439861791683474301907159630538831277871460798360414750325555773100538693140862105674321046792062814441163054889561672842557076744265254646403657748095847594788960486732001413973109352602742014901274416018046259342596687134160901235749233212237878458240859702534 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c38 {j : ℕ} (hlo : 2432 ≤ j) (hhi : j < 2496) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 2432 3064995894947376543312802656533318251248509012671989560902843663675801992820021467606076933488296404358539814448681308490021236571970398680658738234526522039046421529460913851845145201352910683910566048942450909316513790049181530469831415398125223865078130736251822075477884181434653906290120813035635324027013954273847653211542685794409058971098787007992919222769156914075390864182602345323543369516589020991271563883574324880267318505293627168128666158658077405389899608111472320048719746265792434565953303358626309503158315535259419771957856697732790309175478734250232188108179609050543915774505659527508129993313858339689431969226524691242916269825450406857693313835288102346094275772730222183523330514794655776966557267907574699409206486697450756200492160341435353178939005810963623877061435663121894579510588169967426380642979405346982278833940619354754594128444696224457140627321933647648162335380869096434896243983638 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c39 {j : ℕ} (hlo : 2496 ≤ j) (hhi : j < 2560) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 2496 2974843409113991544800313991665955436845306969527179717322708464983117731153019419351160633909808549041029266384779502663523191119839871931034450054270007827949980296636102364084624796203567335241533816670020794407660234397982442421814264472575066343441425637705908407995038845690871396041981911281078514181842698422625560226044890404900584071644732479643776993560005307156621687718272663313270850982693094495953001380522555533942652430119544683787520499375282851835022844815908257182467169385353885762608243063485148437836040706886725693132965263363825813364185365622504850771495084568947182304862192731460962658295993529779578031563012393795214217658342934492038738710923623543695351873324440710078219615690783077385950987812194661805660677156223883839316199267164889718521765298720616721337924904733682025422287790213851997335079008341504982222595030047381701860352334090784656893869251315746064163428117407220032898531857 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c40 {j : ℕ} (hlo : 2560 ≤ j) (hhi : j < 2624) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 2560 3019612506210229705167061897888651550051903098390158142570459148504521175067889094850667867127808419854707601629677665007544434154477510147105757833348080825812805048477579961365931496029155665204425511693850484464876093450937967897171505990537627196198451899420487740220017669963842687927599984704330992667740875878202796688850552063781971704828542430260197281053802234367793911635620415291386499478260302342182279835867843133299588551753718003715266516377424465782356123734205038377329183137205697043142229140972995578102659118624336647597557740122438741125082726706609007736629830002648199828061338214333969871071583267134992529947741113403303914005079289940132633130312654714121106467462680656916542394472924135319124848205447327494154756584701093451139495771892613418336018235056348304563305992086860715640781370938521268954248564132365840532887736642139291421973598880655521888952558970948454787188690999294162459623939 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c41 {j : ℕ} (hlo : 2624 ≤ j) (hhi : j < 2688) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 2624 2792857258592604692693138574200355268124326691033429410405592542224216380141884809116538797117075811177793133639460131927739773907137623756217940282366061199271991095744232836322641076542554567154861289854014644112577974542995117405725096781005728129593975541899182709944769208200240315318841520858928462630231417007456676471196309320091338954852559807154685813099336211878027187994091240146166652875590734162620354245816738774983423533921207416931728121028486582794129987130590272445862447153956311512654703748673144153028020143220159448960920669708523837799128950915295172412015993327144277527310777085643352901579155148376501195872982980189085153404546876904280667713354873201774363642723310998571901736811428727396526467329903165292719399545185551639923497612399634507959624171482368407487456010167481103514875161009776992665903777723913425440806374047117116202225752444233031109074604988600643359456734599819735534995985 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c42 {j : ℕ} (hlo : 2688 ≤ j) (hhi : j < 2752) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 2688 3019968127185150072257715032155293779005366302465828396874427006478311302535727678485675265064790124918943196237400668148027491970939601153181533752820825805390318210609862782293888105159049955029014000808352276540580441698616335028030908135654185237340223902568237076225802900729343052964228480626146942487104482628387093115719778920550604214662705595538695883180518121334107640146659012313315373917159851140423064638382755267127842506447084779816266997081976344774851521946083601108384374653653154801529757388409160865918553235295347628688193224245967197853805567837809478879774545989845779741976141544261403385801024489219571366534919673521684725789026099708347692024259217267492789991269358861395496266324332095189899153683504758759182711163869428218907576702253170887157590046603478066261766237836074152261056302365292118582706481380212724022519206531133716791997623145674613723519268775565854552946504526753006544292105 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c43 {j : ℕ} (hlo : 2752 ≤ j) (hhi : j < 2816) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 2752 3291491094770324829681924200903959858327742345544097318154101599507643889355150163641596515831588595706200484292790993093262282587997741122940385936827839776824991087536461484239809387781922075519766326783437567060319292722606042327188260867537070165599824817032718603705874996581605181736615600047415100691358628813506871515087423054853790369023066621395670908079978610086543332450140679143520368507647170855090860486973646768463741360069202906420736097246727528294456082043185752103000264196438957694708591887773782393500288404681498665350963572328439084664040977773197673018607525483687784051888847121611669434009977553549318666738630577266516531641706300473523912271886969932176328605786793678493603070434610764674742823610782872952935509401660555961734301747479133183252516013822721451669491794532295990291114277615500006485302627663181704248121134325158195286492040783537480076441367100202658231208394684724811169597202 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c44 {j : ℕ} (hlo : 2816 ≤ j) (hhi : j < 2880) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 2816 2929903604392235022562825257054120042538806283126774771335250625640760012943017100661785162719562668435501895558870095504859140087509937264593389588859901884894766157849413961072348924215430229526865862229587702961948865124786957155103575196608945982168912332218982148723270911430964927772605326867529470657127874886343734273264221302298019177996142181089733910223106875030427161767009015336154851342038794980690202963223949082749306742662932108407615797582758964648026970111865471423241709397479699569313731525458771129425795309998158096677951762365999564766513438203299594375243649743047057113303385862785212070576814802831763665346904871142992874373632728593570896456937192021195748268123417241565477367926561906713855445320867166677541793926398465629909230081616209519050702380692245429370771675607163054994024434689796160993804934779550200338781651327614950532402907945072689125903102268053872372520660655257664900759829 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c45 {j : ℕ} (hlo : 2880 ≤ j) (hhi : j < 2944) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 2880 3292289269085093220914571934700293222434614469671019993632649512561007919829040024167251843666192061697506236141313872531431584838238428604342487221554987421747781777063670484504450297815031174024050477478477607360388919933003368927440997977960421212746238967198496959243369826414740467003984688834147432140088118294842373957494088903579970939184312332193545412061464280522052215738371599352429196841205881746688754890289176866542698662517563566425019625228926864787495538147448675687717576671283394250197267404475055795251851846263863847915572067867236616750867064804687542268883790823860793521896741015499195598554910552999179442722154712845175724066257631160588102926449788122862129074566189799116468395469264538003860698305539794986848691992756312789324250950465614017300274495520256695797344009839657130658427228757049352972387128349548602894162987727494660127985000817593833625627775247015486262522821974092807740130589 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c46 {j : ℕ} (hlo : 2944 ≤ j) (hhi : j < 3008) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 2944 3428006255929956038121644611514497668109560994484829928009537583505245408790312568812065752831065298060124240353608387957336318940911835734598092576733385411707914961147515078350229887947563757207054971942653627580110299464878878968994972486553684098503608727168819240432155493837516771517459658490046197895721968022331828109195137261708518688538156777254907559546248794429214153392335607510769170854303295932212993571678490679800554335865966938032439704723143682986216435551996372155702900206181236753613328894143955179810916582924256295766486073130603840477948087491941029256475431990759740039433604397138504734038062707221816569808360832123404875529589644407690279036431519711404955454540580284649636234792930460761620710533446003694407067256562669594169109711463382680578929630381582253065733767674353639331187868577984690220364235804158290256793744667290975489634571835382085903441722899295928551970719336712010416588037 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c47 {j : ℕ} (hlo : 3008 ≤ j) (hhi : j < 3072) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 3008 3336086681594904666539330188023715235838025117339306815642501263438550831997978621815293091482473384792250742030016769041170884129525250872304245009578619677534286276763140652333447168246144580533471513924968727994475430141974601615172885096165794986745386345635654682090125797192624974295549280530479747350067151740082526939407590879719658015713186975329203884696078806012863154219719975794330934992212422831990194296074453753128289586850648385356769103699026671302019740571009240324987468539954333111745819763861221595773880009066459951984201963091181295889871414865233537452829597743193128732174994489850840395660943247467580109491772013911250962311340762171581595284230210600613726647777611400871753911934088713362815530623413110178403903622098658036207518815314222123756779045653743675664410208548711403744950771155265049710875613493623405876745725153057434861558894348101743741563561649234196270943494099977716631144971 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c48 {j : ℕ} (hlo : 3072 ≤ j) (hhi : j < 3136) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 3072 3428362926548514234377118242966693145647088088346948572326925697136599094898745383361674102397824324762835932882301626523725669149021842294550927572853658113027837815923376659296494016652931030493734373871432113569486350895500071017097738158752180529566002143700217552830461546961615258748739318913080759844983665238968965330830422159532601725478420790305595236542737699594963560036760831422770687138011650459972038314501635195500822303164541463052144251665120827860963570218039688276065523192465658731682566186947707736188948227754700221786430990921781000231924912752748784355589526638733464169985560535962264768606952742755757110832662388534122853342131449441980037222296996818907570637269760235779547329300989251165778748056265835593011805915907454859462768083834014321424034246558603039514931707638386029370247495126750125191934492126942934435178341490460433454381446025405847272197834565986807421096424027556556543034127 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c49 {j : ℕ} (hlo : 3136 ≤ j) (hhi : j < 3200) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 3136 3428364311682476539533752424949072834293054209298709778652892090364359188438976426055157161903967552510709700932687226458273484845390152253758797729298712382980582047659799819635793497563553821362296193657926529927585123141495503503249445024599785106799647509853576753615091343840110237952500800949625189524207204864793897792412066984640502196270564399316906671259026595485640564244381790947724492776009077430349418828548351011301407595766342031578186154988630384814827039631985507189633654360374730551597672646759569103398434455683591296522297229951893986239867650321820510416110942913182416771377409637427295886798795941127740985116341801122688665047368352495119724002872267338352676722955315728415951109826310185184346402345848626853848369261145993178402626329055527079073257252662159792260849381932039786098494939527319518687754300263896432164662939130382669803963128025150779610393697771427780929308649929405904679929355 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c50 {j : ℕ} (hlo : 3200 ≤ j) (hhi : j < 3264) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 3200 3472602551450342595319021717416379631629364275520458813043119283013062319836344580965368454355326697448208956533009057166388570249149549513177355533560621946595645842671883083414153343910913304037023747391426916909565227100887403892683709447112536272209605821937288898527492764147224532842777602346400710329611584394671710487714382865581407199316668837147433649717401428868141319240324911926196908139480519122926455444168418067620836694172620141211697182597369748900560267215399319991078205370136866494119190370509430073463818297112119448485130148020005124407431701206740370678380830799081915586993903907666911288422595643129857183825121379886201568772411543653199802986497472746701815142061565159888197855290355825094377830777838445145518336228664420820548848142367694774009565661169174169159970825449615468786442714762006951725524118457013927501114899020841195155367608964544189718434391239589357149206457019405446684803851 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c51 {j : ℕ} (hlo : 3264 ≤ j) (hhi : j < 3328) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 3264 3654234820531255936225552834919363441924243163393525990039539013487333247762633660948718448130200498851877576260892676073493068399212389809491491543204814954269089851506152338627681140299387846907483061038267011325051916195889015634303537402101620974981217264682401660455700575801564426375055939649615986900156498971286558874699673425952378331061518287320916835057935280991378882694688369653664288949979929371268687788125236612652605856340435881151744459966200968876309837795262414628085133298639916860281926508740369964597120517715823178528945442909069173618739561095447111271738479132568993105596186810944544211587061666993384365200961642485352455978802710869639790235607671940603265999339577783581398090038537695270497211618896927167240701760772431951351755164617856481501423034947665599489861769053035869144640066120357891322608405679449501213515688699754911633406347565124127682523634666512252113567168089515037204090391 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c52 {j : ℕ} (hlo : 3328 ≤ j) (hhi : j < 3392) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 3328 3653971648126069711902230263759765451402038473477610663768353355570270016493109704881904049594533808791812444235920974715160012518674957474726204139817009128443732810443399205492600366926171061965216384587718988812827204658119279172031296758855504270791844897833329962346789918624941503349747062070664781709149357734973836537822067937184432553941790624289019626200979690790223863121671290037478759344742498354842576480508365029011165243448261514405079561980247736595193238025763994540841397535562293171631861543866779616192917584590277790671957773075796785495606840628213783899175197395020843557843749877325128421473153210072773034574644290626417218577114753753696156133587753326899842987170139191250361870203335117910908451727520913339889152350149565263723215635972039077980748233440792617205714998895626845059396400036858953995776181581893461936824187892083341900812720838191847754842014194565930374401768011788172946243845 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c53 {j : ℕ} (hlo : 3392 ≤ j) (hhi : j < 3456) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 3392 3609471618328852425331577022404009905072251596737729762447007807583152762811890826801713856813662262594233087413777300892812758236604147950941348719293294468834584499356784252666532295837297362840238991719989738790674653667917539959321216109041636575553699724467067113392462942479702962361087157092723085375738494852177541876257239319666624166349551956854683680011123772911983468063416060625557121960377734979993433421306441578785327709764900406131764944706885248431308125873650754412935944304737646033902358170660512055763410450994354407457191706874954272024909884448692731660611661349208092941945008261637753961285254626132878506245458251954174967540155552042703766055124515302929378976126096292336367806561045694677961770547023805255553759613844330134458178464834984354553359891971577093374922896391934505495037683039414113351418314495641874758694641904810919833980088550149189043354275789753199972994769001691551276928533 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c54 {j : ℕ} (hlo : 3456 ≤ j) (hhi : j < 3520) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 3456 3384043311135372719491414211804261664361104697931481592893132007227471025348577319542118599302926041140791426459339114806331204256351532162848330320951647913745184191938548031402812608389941922673338531376642377840073411609073285390798750451837205667977583812647504893754508402600355243644298313007666530301709592345619854943117846367067541027207118691789388270214589048225303335421321607128449681619491228951114677912042570160034528810673147792635822622567050160769404230395435858639768465877588018514025822810941074395819932319951092789261610432870235623656880953378109020160576131963327705672086284336777635006434013074647438431131789225150826970521538609910882668654060010078682980802584142057614514214899352504935790128325129520337422512657953658263997832919294203954022887355370133663605286150441164448904846312079859540889877142133245974902998306311680410193922258609083690420415995592755991346374045706585492288508177 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c55 {j : ℕ} (hlo : 3520 ≤ j) (hhi : j < 3584) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 3520 3699627218046827876699504582829261778562620449824052315183767907746886760411044728598715273979768973374164941410604084576897748914876187356398457655939482689737394865787823543115970505278230208877575384097805246252238852995260832222931994360022276122897243002376100957588857408162991429682328769909238564934217883868650403430349441188591487904240404107833492522863385060565575186655568041825455972386807971953601261573853282187416661461375007669389618455028511533973963469470585544039679539389118188501375069431550470489927656258177018830947441119923085414947632097833430774699526689466777526066318833384771339621942785602417166456202545519931962675049501081180330814699478866452473543123787665072679635614732815671114548689862794513630503076321342168100381168181370757176410658210962448006173072170077083267769255129791930727741179872031236529305505433514412027341764327081675985469704662465167568683703379254340382001398538 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c56 {j : ℕ} (hlo : 3584 ≤ j) (hhi : j < 3648) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 3584 3474729754618728038629846380957970449646814005489894340048892896005749206173093004520414573886831686480467799794782922987346791131823071862821372866770070917492124151033207995446700177061538075683152816440957027249454552956835075225413553986786694345712413558398657609118383720548419314728315790298347167370884459240590557051136746626585883528304504042809081145707179144182181605325080773300971696047793222753254960133911975042552706746090449753430847583735308389383940451689342210856150864520747560446816992709535350072411516465574603688289808796043061523637779034954853426919551353538802920822863907340759084840618744047069083700721561302853652452068856745620655722675810899783798557125396103488259939581128923201036624187802544829223147974965452290899552589142637885887922530678256193206952070742955927194757852080323166843898105356929805236770581854330898101761328981722050495766323130315400304051731553711111744822512914 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c57 {j : ℕ} (hlo : 3648 ≤ j) (hhi : j < 3712) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 3648 3790843477193790548716076114613393865200672579690592048377370319278305221353384359263415367422747257367381693727383886883145153490562381947945393477024328719468209336471552975823567767996417548895204333461308047206542364223564189521046599320764502036483840273984366372771011322180586892411708437359603147516152868593523109484796583960471079178462751377797280735534287866182442252418162575178765650469541596590692163825009469406743942335064709013434659327442457918973347567214381523962674437960228863453300237690278121954663091966245402110261287417793932881501891100188168957808147279344004650729677374904599381111746616654897362952672159410472808222701544364594761480184504749825911746516714417627656578776059034535644633797969107161149299234989824682782062430623351251225919108842305079503686826140784647224294637687583231283918578497760851272749502790720664248702325702951056734912940503738987976749678838176768494053820947 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c58 {j : ℕ} (hlo : 3712 ≤ j) (hhi : j < 3776) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 3712 3836495586950620125917040128818003581557055517628471843278329022416230877360339961855450156974001158033950628849209454495524070019833056848877939824310047399218517246992635547261240156326619685296244778498348743308798939906965749745349752174084787011194847119925534728464052558809982110311163650323852234771606998684039863015852264946433311513135498913006096157949250475061661428296908368676936536224764063950773455043264707117462203867649598253230608038101612665616794815502316958258376375206172324843763178163043314905041562286288258668531263999295860016153375702664381799535339268101121930797352248127096530322102449759481734043652214377615476788946585021785592031242914129936442473343029807244911840766592485754246278211921251891605728126016733293341736887301835783431366480152244088460293300375708504240053340634559165312733829817796474092092515933199107126241579186051836880266956481967059747620737141889948423882867989 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c59 {j : ℕ} (hlo : 3776 ≤ j) (hhi : j < 3840) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 3776 3745725338502082413103692619164888102898875008541561321913004222045106997639208521519521225678158466379291846895380623269316980800670946690049721600803902062155609803672344531400899852055343865678763912567918891578879932985951463992872763619595410053708639731145943182116778139206105064221136051703286357694856660492657997594284687192477191450268463342651035713490955860105002349522830077254007514136339429940409684248140249777882593922348531512687430992614734531379124556494319646991683296483922065989774573449854202886731527437159122351860256185235459772325745712684070586832788836729298322980854160083551695807553045412418717167918274143251416531341084856795532991090284204034063892164334968067681202293828515491011975255400111759425339212310969375708808970416140954330057440669719573680024688759385930112784311126530521989818338436918335269483431544836963591356932610319147889360569140586686441163803431658969076964459029 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c60 {j : ℕ} (hlo : 3840 ≤ j) (hhi : j < 3904) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 3840 3926120340161003020698714753224271807507474243614611018478667931843335120127670702997235389368543319963699751925397449264633509503351037824982143421186096563526506638341666975029522578893831398914129939674508508857692581027789004363732205589247148521026298126923788310201620425748309566943274651487070861115468761044464147691466079730478480777906783053159547167125424556791890251775660130910144235076356714349391590052783795819982210451869645164254192724457486059335420087965178714105517976413385347788182432162202810954150855189536675613607566088559086467335847602901242410309507303206490882933553032841136693425332749969209905838211970882443169572299993818475460462426566607599542604370333700707086047288170319706155903728558961440667620107654823223270673121014422265989110682948190423970975390541937119997438964287506558777051814182208605417849232506378114511575561270595979688872540739532906280726169540804091464242760205 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c61 {j : ℕ} (hlo : 3904 ≤ j) (hhi : j < 3968) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 3904 3971684145971432727095017857004452262889091138661335738853896278768941808661359491774942600555215451144465056383490499691789395643258862556310889336752657493097650108580637620515188192200222116030330581651530155112506621155457533613185968223084783915025865826344424419948534619155029473345018156021610492112272110286681880174824338405944508123402030608076746869632438012954179813192915019786194491312015174202208346436297923620736483973317892330167703261198717611910795488979067142142065299884530778269541254824504460016552626044401722275149511648800827273022644043409343817963191277630737400981785743785849395602966499821981396070193946332945548037919356885917168654643374378879905229380118145151735547257602623922588676946161177581358782114901607314508097789915121964330747984225149036298517193006982810214615654482591599203476328933130066847368540905212200442855355408808464759184504436680238157002453692893849629823533329 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c62 {j : ℕ} (hlo : 3968 ≤ j) (hhi : j < 4032) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 3968 2931859093412082523348542259246758329908910652107407967105368313857867017465237854328496418849145478651756278015485363320753298988050884971917924344584153450558789469867858195159317728958263325448824479916252194755392698590738122491193508737154063778482607776503954243400081954442454706543713619952349565575535391416002426097577991536866917079001429711497001504153597699479898928386192860221380810889624887271128276494522944206207404184326555524053059730697292836036652094260220202904726010469347193681245423726628868002898859312479281831803171326937830019447640153128642401183478485998338997252339251326842677100835081627488992075691171902683413595446054066511053845192376259750519977335560139388326457243457057576927382027277314781663956533675282421523592796786346709176370658720746843382573030866449747496166857377410306309147271412092859299324751357241210256504953807589517126958527128243695915668486385991920599767777550 (by decide +kernel) hlo hhi

set_option maxHeartbeats 800000 in
private lemma t1_c63 {j : ℕ} (hlo : 4032 ≤ j) (hhi : j < 4096) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (8 * j + 7) v₁ ∧ Represents (8 * j + 7) v₂ :=
  table1_chunk_check 4032 4063164619061967981678205615892164296443705700397730995354274984843869011242494641744383090380193349457958823348701336870658562303651920986148963336013439831703220846020169080794803844150079908392283246800932407696480435494456302317775931998052962327108369918576415744107493349470629832527048037614853054198343450817108599920132664192381181218219661963049727606014790447096634372574365586421986512336938065292551420184402763454232674668369021449565486265335486156495650174552912113186547518725769277994841620386970807893228774420498561133626441109113506580993464119450119325866707605836772661418531823625468620756097419437589975491464467454916659245741722510636529586744241604962961259903902183969682994010673695864955535014474066864558685636412865574189258092221099383492885242232138762387598648431267321821304943030748626660024609015557747909425660312173211034132661526059699696655992440741776252350417545743270880803488010 (by decide +kernel) hlo hhi


private lemma rep_455_extra : Represents 455 (7, 17, 6, 9) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, 165, by norm_num⟩

private lemma rep_551_extra : Represents 551 (7, 14, 9, 15) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, 165, by norm_num⟩

private lemma rep_559_extra : Represents 559 (7, 22, 1, 5) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, 165, by norm_num⟩

private lemma table1_two {m : ℕ} (h7 : m % 8 = 7) (hlt : m < 32768)
    (hnot : m ∉ ({7, 23, 31, 39, 47, 55, 71, 79, 119, 151, 191, 311, 671} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents m v₁ ∧ Represents m v₂ := by
  by_cases h455 : m = 455
  · subst h455
    exact ⟨(3, 2, 1, 21), (7, 17, 6, 9), by decide,
      rep_eq_x (y := 2) (z := 1) (w := 21) (by norm_num) (by norm_num) (by norm_num) (by norm_num), rep_455_extra⟩
  by_cases h551 : m = 551
  · subst h551
    exact ⟨(14, 11, 3, 15), (7, 14, 9, 15), by decide,
      rep_eq_x (y := 11) (z := 3) (w := 15) (by norm_num) (by norm_num) (by norm_num) (by norm_num), rep_551_extra⟩
  by_cases h559 : m = 559
  · subst h559
    exact ⟨(17, 10, 7, 11), (7, 22, 1, 5), by decide,
      rep_eq_x (y := 10) (z := 7) (w := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num), rep_559_extra⟩
  let j := m / 8
  have hm_eq : m = 8 * j + 7 := by dsimp [j]; omega
  have hj_lt : j < 4096 := by dsimp [j]; omega
  have hnot16 : (8 * j + 7) ∉ ({7, 23, 31, 39, 47, 55, 71, 79, 119, 151, 191, 311, 455, 551, 559, 671} : Finset ℕ) := by
    rw [← hm_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot ⊢
    tauto
  rw [hm_eq]
  by_cases h32 : j < 2048
  ·
    by_cases h16 : j < 1024
    ·
      by_cases h8 : j < 512
      ·
        by_cases h4 : j < 256
        ·
          by_cases h2 : j < 128
          ·
            by_cases h1 : j < 64
            ·
              exact t1_c0 (by omega) (by omega) hnot16
            ·
              exact t1_c1 (by omega) (by omega) hnot16
          ·
            by_cases h3 : j < 192
            ·
              exact t1_c2 (by omega) (by omega)
            ·
              exact t1_c3 (by omega) (by omega)
        ·
          by_cases h6 : j < 384
          ·
            by_cases h5 : j < 320
            ·
              exact t1_c4 (by omega) (by omega)
            ·
              exact t1_c5 (by omega) (by omega)
          ·
            by_cases h7 : j < 448
            ·
              exact t1_c6 (by omega) (by omega)
            ·
              exact t1_c7 (by omega) (by omega)
      ·
        by_cases h12 : j < 768
        ·
          by_cases h10 : j < 640
          ·
            by_cases h9 : j < 576
            ·
              exact t1_c8 (by omega) (by omega)
            ·
              exact t1_c9 (by omega) (by omega)
          ·
            by_cases h11 : j < 704
            ·
              exact t1_c10 (by omega) (by omega)
            ·
              exact t1_c11 (by omega) (by omega)
        ·
          by_cases h14 : j < 896
          ·
            by_cases h13 : j < 832
            ·
              exact t1_c12 (by omega) (by omega)
            ·
              exact t1_c13 (by omega) (by omega)
          ·
            by_cases h15 : j < 960
            ·
              exact t1_c14 (by omega) (by omega)
            ·
              exact t1_c15 (by omega) (by omega)
    ·
      by_cases h24 : j < 1536
      ·
        by_cases h20 : j < 1280
        ·
          by_cases h18 : j < 1152
          ·
            by_cases h17 : j < 1088
            ·
              exact t1_c16 (by omega) (by omega)
            ·
              exact t1_c17 (by omega) (by omega)
          ·
            by_cases h19 : j < 1216
            ·
              exact t1_c18 (by omega) (by omega)
            ·
              exact t1_c19 (by omega) (by omega)
        ·
          by_cases h22 : j < 1408
          ·
            by_cases h21 : j < 1344
            ·
              exact t1_c20 (by omega) (by omega)
            ·
              exact t1_c21 (by omega) (by omega)
          ·
            by_cases h23 : j < 1472
            ·
              exact t1_c22 (by omega) (by omega)
            ·
              exact t1_c23 (by omega) (by omega)
      ·
        by_cases h28 : j < 1792
        ·
          by_cases h26 : j < 1664
          ·
            by_cases h25 : j < 1600
            ·
              exact t1_c24 (by omega) (by omega)
            ·
              exact t1_c25 (by omega) (by omega)
          ·
            by_cases h27 : j < 1728
            ·
              exact t1_c26 (by omega) (by omega)
            ·
              exact t1_c27 (by omega) (by omega)
        ·
          by_cases h30 : j < 1920
          ·
            by_cases h29 : j < 1856
            ·
              exact t1_c28 (by omega) (by omega)
            ·
              exact t1_c29 (by omega) (by omega)
          ·
            by_cases h31 : j < 1984
            ·
              exact t1_c30 (by omega) (by omega)
            ·
              exact t1_c31 (by omega) (by omega)
  ·
    by_cases h48 : j < 3072
    ·
      by_cases h40 : j < 2560
      ·
        by_cases h36 : j < 2304
        ·
          by_cases h34 : j < 2176
          ·
            by_cases h33 : j < 2112
            ·
              exact t1_c32 (by omega) (by omega)
            ·
              exact t1_c33 (by omega) (by omega)
          ·
            by_cases h35 : j < 2240
            ·
              exact t1_c34 (by omega) (by omega)
            ·
              exact t1_c35 (by omega) (by omega)
        ·
          by_cases h38 : j < 2432
          ·
            by_cases h37 : j < 2368
            ·
              exact t1_c36 (by omega) (by omega)
            ·
              exact t1_c37 (by omega) (by omega)
          ·
            by_cases h39 : j < 2496
            ·
              exact t1_c38 (by omega) (by omega)
            ·
              exact t1_c39 (by omega) (by omega)
      ·
        by_cases h44 : j < 2816
        ·
          by_cases h42 : j < 2688
          ·
            by_cases h41 : j < 2624
            ·
              exact t1_c40 (by omega) (by omega)
            ·
              exact t1_c41 (by omega) (by omega)
          ·
            by_cases h43 : j < 2752
            ·
              exact t1_c42 (by omega) (by omega)
            ·
              exact t1_c43 (by omega) (by omega)
        ·
          by_cases h46 : j < 2944
          ·
            by_cases h45 : j < 2880
            ·
              exact t1_c44 (by omega) (by omega)
            ·
              exact t1_c45 (by omega) (by omega)
          ·
            by_cases h47 : j < 3008
            ·
              exact t1_c46 (by omega) (by omega)
            ·
              exact t1_c47 (by omega) (by omega)
    ·
      by_cases h56 : j < 3584
      ·
        by_cases h52 : j < 3328
        ·
          by_cases h50 : j < 3200
          ·
            by_cases h49 : j < 3136
            ·
              exact t1_c48 (by omega) (by omega)
            ·
              exact t1_c49 (by omega) (by omega)
          ·
            by_cases h51 : j < 3264
            ·
              exact t1_c50 (by omega) (by omega)
            ·
              exact t1_c51 (by omega) (by omega)
        ·
          by_cases h54 : j < 3456
          ·
            by_cases h53 : j < 3392
            ·
              exact t1_c52 (by omega) (by omega)
            ·
              exact t1_c53 (by omega) (by omega)
          ·
            by_cases h55 : j < 3520
            ·
              exact t1_c54 (by omega) (by omega)
            ·
              exact t1_c55 (by omega) (by omega)
      ·
        by_cases h60 : j < 3840
        ·
          by_cases h58 : j < 3712
          ·
            by_cases h57 : j < 3648
            ·
              exact t1_c56 (by omega) (by omega)
            ·
              exact t1_c57 (by omega) (by omega)
          ·
            by_cases h59 : j < 3776
            ·
              exact t1_c58 (by omega) (by omega)
            ·
              exact t1_c59 (by omega) (by omega)
        ·
          by_cases h62 : j < 3968
          ·
            by_cases h61 : j < 3904
            ·
              exact t1_c60 (by omega) (by omega)
            ·
              exact t1_c61 (by omega) (by omega)
          ·
            by_cases h63 : j < 4032
            ·
              exact t1_c62 (by omega) (by omega)
            ·
              exact t1_c63 (by omega) (by omega)


-- Packed primitive odd-prime lifts of the 13 exceptional seeds for all 96 odd primes p in [3, 509].
-- Each 42-bit record packs (y, z, w) with 14-bit coordinates.
private lemma odd_prime_in_list {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ idx : Fin 96, ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509] : List ℕ)[idx.val]'(by simp) = p := by
  have htrial : ∀ d : Fin 24, 2 ≤ d.val → d.val * d.val ≤ p → p % d.val ≠ 0 := by
    intro d hd2 hdle hmod
    have hdvd : d.val ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d.val hdvd with h1 | hs
    · omega
    · rw [hs] at hdle; nlinarith [hp.one_lt]
  have hcheck : ∀ q : Fin 510,
      3 ≤ q.val →
      (∀ d : Fin 24, 2 ≤ d.val → d.val * d.val ≤ q.val → q.val % d.val ≠ 0) →
      ∃ idx : Fin 96, ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509] : List ℕ)[idx.val]'(by simp) = q.val := by
    decide +kernel
  exact hcheck ⟨p, by omega⟩ h3 htrial

private lemma table2_seed_check (m code : ℕ)
    (h : ∀ idx : Fin 96,
      let p := ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509] : List ℕ)[idx.val]'(by simp)
      let r := (code >>> (42 * idx.val)) % 4398046511104
      let y := r % 16384
      let z := (r >>> 14) % 16384
      let w := (r >>> 28) % 16384
      0 < y ∧ z ≤ y ∧ z ≤ w ∧ p ^ 2 * m = 2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2 ∧
      ¬ (p ∣ y ∧ p ∣ z ∧ p ∣ w))
    {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧
      p ^ 2 * m = 2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2 ∧
      ¬ (p ∣ y ∧ p ∣ z ∧ p ∣ w) := by
  obtain ⟨idx, hidx⟩ := odd_prime_in_list hp h3 h509
  have hrow := h idx
  dsimp only at hrow
  rw [hidx] at hrow
  exact ⟨_, _, _, hrow⟩

set_option maxHeartbeats 800000 in
private lemma t2_m7 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧
      p ^ 2 * 7 = 2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2 ∧
      ¬ (p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 7 4647777986632838846146254781740660897133222015548838439081751193195998629189629182840405101242844180008313288301831109243380088391115371683952519015580107015768029857345834748302761435555689193040030343507069567581741697808837025063299071236102564799633702303740250312172425742142842409558270124866384756173757853161502249967716625313620721580355493631939560024419458853248016799058312273680383801977241946942964303300244888829510974443455086484343349318750376701525560204556332434931586113249883753893415732111776978487287628956564735429670317199858167031475568261608006826996912531478263508731504246714551254933846933037820626514664361226885051426179049658079260075560056345715319649300539149376022229874504451168414547669887850267304524216529658947451825787416341721856089949819652439147911311686625238617454304980215068163882032615519472117548122510076614566922359303498713351677378011731314987181105502560388159521768391454093862847745522993379144795090408993012801303629531642413515383702822370005837309372900858333453039418704608904655864916777594135173445536940484882718290140694772476760069663112517044968897740918333430755891766176349480536778365448509398932790362985368205433289079005404975017796583426 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m23 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧
      p ^ 2 * 23 = 2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2 ∧
      ¬ (p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 23 8407474282987326687151099115545923989591568308021270231462594363415749616829108258689834185045892744859568149300568670317601984870550112658946390316646637546548935811742501652120093032918624755435346659646334790331479592887010584528194772993533174078347457648995937645314880107961017463214286967739956047064341145926911886438961543160752494131811848380268145436362917645975787718597309355517809834940020023833227284870641316547737147695005491959426956201547218511984105512835450160965291880654654572691753516340287812580263799505551857230222885191748081272856949504304966016562740421543357439380491863743381811318677171085508767945352827020314725602392651365711231699508388508162177491491309410962922876523648142585370454143624241006733299911630532160399771810186359839319259703244644824967297090523814342099102304717917858757255018573976369681710757700271361491282236688080564601938037297763130629038427099470331205027026162031637467400546673492779926674727313529486953002045087235482663876986856124429896274148333116989694469689929444023371959186240853563156082400810612883776624731028387737133232358975847214951258796183653902406761448690954361334385366403271450968323810027871043558018933741285746936612159491 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m31 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧
      p ^ 2 * 31 = 2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2 ∧
      ¬ (p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 31 9789700279472454098760943327691890024435069079192515279224243374910622537876093369416646750798709983097788847381188951806542580304074102603068415089464546205634139813761226141692009550998793041856506620631858712461357136275461005806325175627737875537706904608149275220827424921014412369508170438022023824942139179829301001837211179017709781538540233336141464549714580479123285671489115353399342484366664418699609278002968627320609127360153608422706372956990839325511069975443106454206571191326104859618200557359909249346984835817209771978559320555188449203392742328263945856866197702160337880626791505201076059453075170400251096884475448152160750972429175825927488056037108139634517101986602317477911804667912025307685420438211234481330363751170316172290627312518341584848703977447811951324283451366032673173847470631823045051745069258589602507043122353878724394667396390920027969388532551253048543798136044464056701438636853971314644599074174977382080000577077299964693108753268651842792389622973154107123332028021099836685200514763173548509518484013883030981546709807343497159268683473085945156179074113794421077273384199210271447931920706498921133321804350963193389112080809805782686190192956098854410134798343 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m39 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧
      p ^ 2 * 39 = 2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2 ∧
      ¬ (p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 39 10971516228797377255896371139375400610750951967850973708719020178959786266475865578209896557885711094648069290618892835518214482307003615307176807748723641603464082535380167629029693297588328229808602321105459421227584701403189938236249463959875486586348013610926803979059898984254885408656297167833375046393010775491919860498514156342371371470414438227003254487139239835840072248320030250362715838797211052892990434875551307555536795277179633220113505261836279636828645183526919290847683269892587789021832163231660483055948178775256881596731983141371123438003910145144533264107724078283503865573666592734817078435701179807013814335639571933531384174040582981512506121766170315496649041788982615859969537031966635091487091616676966718476515955049696508293937371065017614044385879242751735145464942033926481895653020781275766036021523687964346996215837049602479322496186678550388970909373176026976962140038958398041561867348387414024244979160848527296761593255476369093659519186034047542419280645894099617994566367318399722140056702672179073348570828150027530258327530141913136049059528656141512607703903250710853593314875489037519539414703390464399173415741018358678684549303268140473926669436038920657927657242629 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m47 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧
      p ^ 2 * 47 = 2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2 ∧
      ¬ (p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 47 12056567559896674150221864290939749694122254411178748273716651171595980257391464489821885596301402350272800801296077349801867666864341203303106425572348242482048398940602050425032231217957890267437216292791626161683259111729062520379911781590374973417812554567852765132625067849136678682402054897150684650002211848962736167979003735206517757081747705916950245354067809909467039006416058763083296206727723700493166293774776568130853194416471987437415954158771580563039219285993133577834906987352349861476202800264261079300677286317677700311622160558453720437057040088294527599696721330502443804368342211318982268322265810822548521959841018553403783302830927988689876779590079170772633756389126033239201477087334357770544651865943793708743811264387997652411414345143116437138248793749082807976154642071136073315245238648963351300198881573182007747833137383511809395660453286693835372351518646930314089938215757395116302409728502080400094657276308642370835368704118650199372091224535338187183646465414244391552225972598015372159446440963921463301514758618516534793482369223360528073371846085949170636446544753139912853345517243520120883929733390945408634797187715190984018740973495603791580157962736986400942070972421 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m55 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧
      p ^ 2 * 55 = 2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2 ∧
      ¬ (p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 55 12996498121435357548257501352607270982516114366883685296846847574309446955897453066304426862296038955331128971117770513254354629490573123470187640298941006939860054104774990431882156420801150459640045276983972705113223418674177186879672838540467069264009278815904689624929949406286404440652446897585121214474697702021226231397955955621774602182247451933658350295640918370228658702650107031526729563981172134007098861768924368353816672823714742285610349877654170522050271955232719226295698829889167442490727000622504945172928688358589884299459643392687026850418650984025903325612230348783628858668889249510803290355404600986755480333408199559427546331905021207020501667163949373015568017230871603517417657805294834126531683657381057749530183453839300331980314641843188111875322167540282239292948609657631038640406818887961063555468381760476942692068958613338634857252356913710630157961645272588069017681526115096469190647434840064376680770315846060874473017220567116341277046407494254376334818142976121253094470396374136379256340588049228551595137347889726153374738297465117189278657581549439715440335739763986595462534118048295586058783111384001957890509931166615369506189578880814244207658307990155026593149386759 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m71 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧
      p ^ 2 * 71 = 2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2 ∧
      ¬ (p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 71 14814127140211201097424968433749812320832976998491592134553796621250698354883017328541742007451185000695042847995045450933391084121629697069211505108080359318999923120196242600770453147655770576624180980964807170326160384879183628971103288793411243499376943249234727410672371293649595518229265170992414814566969697962375459236511326313470719451355722711347454750025848986722599276579585389076027376497452782658272258553040778079973349740213435492826948409182034299778982495494263538894682820018232119656100114627693447837028283240145214609826240513111273866155431795254077229170958294638586883278232039963828092217749186756206136405574677542282775244700819709873079062643606144268132156937689298208552267482265744239055073608953532146168519665737550228956946877560335595473365232749865581690491864397004799221600958786432025752135976292764590340732142513532588756536452390766472408695092354199985253484418214354207185439831044913876487475367074643197800991471261155683250393968305590177206951704809145363501515249992774408022539544584791292581138781530464593095836286051570352695361524789787669887058034099081951795622027784801131275059270238696673723046886393221826265022344009905315078453837706961453003806097410 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m79 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧
      p ^ 2 * 79 = 2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2 ∧
      ¬ (p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 79 15574379523182661452885829114426589541524661482669251272855349779580389168188469564766153572448388244940801051860338521660203894836434097051621295666114818746655348068397576552806593567959128461166176125686466723700029840938543324885261568954006818015404605385815166239950278617342656302863399330889354041222572377577881774029001774670225186635651020808449170196851580581264660673192154949924826136367105800740105454190723552232896082233652664315204786408109101427602874182694746373509981919430394615326778628089451101069018773833031391152802034979720155444912378959060036328285690996592414050158745019661197831541884018068220669335850813687735295296060148914740687433569710450156548719855248820698409230104537433082574772603925118610474210664554363500689207985808129610388087277650261736427307089891645117823596089870854320062186898013489631195157094523596927442590070227462652648882751052085582000269768473685451086114941226004547998266606318507989947425124156323588842821663301860095961357012828620301341454579318217378962142926844819756187022119735755472071241522623765423006896018246307580090031236863503221717013760035722230777602362398367246857086660551907108805772828803759719950537427367806159927684120582 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m119 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧
      p ^ 2 * 119 = 2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2 ∧
      ¬ (p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 119 19105999725698059329971917138559831944146585214294983718755750833064962572206371706601763320212976768841979493983563463623817123651223299662001117951878333264266548625831669297968642632957858103640619903021637262624498907893169642915107982190850797863915432983289174789666146750177657284844553970894022705101884708996909027040473401829791368801131668209311125498880441576490758889036322076372062897150282058047546942972088162753936539305295112609257383715502580923415315564004355877432597658047783963983530438929185447787018803418335553027478479322180454885924905552281525603819590872555472914588282636754298489985171775823462542170203852190109491874222968839080617155318205848821596378691724800339799994333941145850614902714411272096827471132666704867822981846480270475140765683117880682844649157433485871287486065430545853478812981273892180871952370926278912835060658908586944228889849904831691252939895995591365481384942965599736124264493451552653759847162328675975465341523559921564915630428149777697041538529068158676773682036477666842813849869353907612739673595165330687703939337913949373325171445337681464616442532780421926665358407401882700239487532433611726375099688483708792697197561924817188609125924874 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m151 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧
      p ^ 2 * 151 = 2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2 ∧
      ¬ (p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 151 21566382951613400325659338519473823921131208147811512348090105398782949765240936384071868704812038258041849376696719232229515890609225170271658657079416069230333649110104079976916099543596891996543895413226830300263704740767541959253576569921559849880500044993900151598739360506467226689269919782139334732616732173265113724634386654581445849080767653930364760079973115280642854213572814198198376906005609142819381824031495815318461704157402004149905814333774292145765288537374105114274256494501379350509333071694544234405567704515666043455502186058990523461933681901426666276913342398293653940269621124263619013494559484806057728937948308581219154468071096117151707437474140536169894753597606139869969585887851320945964455893670451624068277258019071544955085610110496091907942470081692567480816307267051838008188208873574592751549145209591024400505301369895217148428679370002269682263668547039489967808449204499973245099084454598420962410718614595732720681682522806017516105422347461678477841667190780080675004993730949857447078134921184746908262650462073257838629418611693558463164944500886670828762954684928450933135719083818961175951777418124828125570064654236475788119297396345566369025800028933533069943537671 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m191 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧
      p ^ 2 * 191 = 2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2 ∧
      ¬ (p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 191 24247936570519644656187496068732564239665375779968909308712707760073130483215234088039548095157339317619623502832937182764757505334097598947311594313543531810674637883884374607428265213157123963470225971102832766394878004049404592840482379914515357934413685357692799749953813869014637488183570927113093757810095120122475811858391747004922344699080205782048700214361761656847705029413667209394996979113014180146479238826689681360689761944214625146078645608057432362417631472883024281581612991238134626814940023363812103411752399318097192446958377032573745308416642803856885073558891542165985044995213057677142150933502636918563489907901392958519218690821630542542603433552596895634653384661299557302753461604376791519849295488168189011678659457402969663248148209807178116626020508504190248467906716520640671728701826698581420558442410052735974058709940187534663848412759937183870870760017127576577833264416432837156077939351205718587010510131427410320190059301237675756393711889092127436665276072892476163297759515325301419503834663671565293055254286143127990377006853485008076622699018197886013223533295277445272549389537995806381925943131572729953423018364293220028672365605463211269691454627243895151128528060419 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m311 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧
      p ^ 2 * 311 = 2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2 ∧
      ¬ (p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 311 31007055265956250465653299037631153889558490589746741075102286746499593521503351378158651746980971447989240129125053134027679341245066351842070717763183731529445716983534900355496192446311101713412482179819510754828524120602935737083881727349849811266139974741993881757737237933341155318611080321991407556649909205369355875117634582379803911266254439202388579189244219175223419555368178841863382477506218417931862667906576004678178350860818157680164070384823805467814514629274028845916456447060493751202078887778614551770402488366378910570502052687791481464843241449312357018994716827900422524011993592538147882143768814725208557837864743810170139781692379344642294267595827889030115649016586994672453215768335312815014002761563425649047233606524492020426531813040447208918701598069493317849018428145713605739119511805413073745814263303775672935009168481851518518083995069947212064633187865571063605946379449994540505166859800999007132069971657174193969182624929650488590456333136534091204699526588814949900429105465294323727859105260226367583993635747074710873978806507156592161561317676945947928173362255886555545258080268313459347329287990828247802593388921016759449064575862892391836667461681008835404956205069 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m671 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧
      p ^ 2 * 671 = 2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2 ∧
      ¬ (p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 671 45437636904126421609990522623338590906120258293122015710432528325516304388577061859260685522722777106227901227253376553881510454154106788651173992955047463186938175745232197748327058883904621791792242142845789559777971546244261449723281184981230294761539664280642180420500666614703935039461311322249040211955074256981850910298336634550360128577207608746667080352009282727801589265475764004267792412548688838917340943310915304292207234048408248560366172244875313725530776610384282937454084030743204974000335912165174773355037563499820999430520078114345766141370289667602613501046476637883805357525556564539972768946406064388719202180356727105274536356196745492976096465953016376110034005228620598957158737834261244109324385449885088763178972810439917466718481818783898358597963419496147019458471207093215535327308251864663387316375304205491141909958684845130763338891362052001564078690109245349440099969892826500142952974571139146128019809872137795879222816624513062063724899235544118736414331866549897968625277671969504167241813883473158646126291935219970477272976208799973560713772006518279529654342521985450342743993749984424569087467685789516225864433529543099268148413289345273088327602043529892689857912881170 (by decide +kernel) hp h3 h509


private lemma seed_rep {m : ℕ}
    (hm : m ∈ ({7, 23, 31, 39, 47, 55, 71, 79, 119, 151, 191, 311, 671} : Finset ℕ)) :
    ∃ y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧
      m = 2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 6, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma seed_prim_from_eisenstein {p m : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hp509 : 509 < p)
    (hm : m ∈ ({7, 23, 31, 39, 47, 55, 79, 119, 151, 311, 671} : Finset ℕ)) :
    ∃ y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧
      p ^ 2 * m = 2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2 ∧
      ¬ (p ∣ y ∧ p ∣ z ∧ p ∣ w) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨y, z, w, hy, hzy, hzw, heq, hnp⟩ := eisenstein_lift (y₀ := 1) (z₀ := 1) (w₀ := 1) hp hp3 (by omega) (by norm_num) (by norm_num); exact ⟨y, z, w, hy, hzy, hzw, heq.symm, hnp⟩
  · obtain ⟨y, z, w, hy, hzy, hzw, heq, hnp⟩ := eisenstein_lift (y₀ := 2) (z₀ := 1) (w₀ := 3) hp hp3 (by omega) (by norm_num) (by norm_num); exact ⟨y, z, w, hy, hzy, hzw, heq.symm, hnp⟩
  · obtain ⟨y, z, w, hy, hzy, hzw, heq, hnp⟩ := eisenstein_lift (y₀ := 1) (z₀ := 1) (w₀ := 5) hp hp3 (by omega) (by norm_num) (by norm_num); exact ⟨y, z, w, hy, hzy, hzw, heq.symm, hnp⟩
  · obtain ⟨y, z, w, hy, hzy, hzw, heq, hnp⟩ := eisenstein_lift (y₀ := 2) (z₀ := 1) (w₀ := 5) hp hp3 (by omega) (by norm_num) (by norm_num); exact ⟨y, z, w, hy, hzy, hzw, heq.symm, hnp⟩
  · obtain ⟨y, z, w, hy, hzy, hzw, heq, hnp⟩ := eisenstein_lift (y₀ := 3) (z₀ := 2) (w₀ := 3) hp hp3 (by omega) (by norm_num) (by norm_num); exact ⟨y, z, w, hy, hzy, hzw, heq.symm, hnp⟩
  · obtain ⟨y, z, w, hy, hzy, hzw, heq, hnp⟩ := eisenstein_lift (y₀ := 1) (z₀ := 1) (w₀ := 7) hp hp3 (by omega) (by norm_num) (by norm_num); exact ⟨y, z, w, hy, hzy, hzw, heq.symm, hnp⟩
  · obtain ⟨y, z, w, hy, hzy, hzw, heq, hnp⟩ := eisenstein_lift (y₀ := 3) (z₀ := 3) (w₀ := 5) hp hp3 (by omega) (by norm_num) (by norm_num); exact ⟨y, z, w, hy, hzy, hzw, heq.symm, hnp⟩
  · obtain ⟨y, z, w, hy, hzy, hzw, heq, hnp⟩ := eisenstein_lift (y₀ := 3) (z₀ := 2) (w₀ := 9) hp hp3 (by omega) (by norm_num) (by norm_num); exact ⟨y, z, w, hy, hzy, hzw, heq.symm, hnp⟩
  · obtain ⟨y, z, w, hy, hzy, hzw, heq, hnp⟩ := eisenstein_lift (y₀ := 6) (z₀ := 3) (w₀ := 5) hp hp3 (by omega) (by norm_num) (by norm_num); exact ⟨y, z, w, hy, hzy, hzw, heq.symm, hnp⟩
  · obtain ⟨y, z, w, hy, hzy, hzw, heq, hnp⟩ := eisenstein_lift (y₀ := 6) (z₀ := 1) (w₀ := 15) hp hp3 (by omega) (by norm_num) (by norm_num); exact ⟨y, z, w, hy, hzy, hzw, heq.symm, hnp⟩
  · obtain ⟨y, z, w, hy, hzy, hzw, heq, hnp⟩ := eisenstein_lift (y₀ := 11) (z₀ := 6) (w₀ := 15) hp hp3 (by omega) (by norm_num) (by norm_num); exact ⟨y, z, w, hy, hzy, hzw, heq.symm, hnp⟩


/-- Two distinct canonical x = y + z representations for squarefree m > 32767 with m ≡ 7 (mod 8) and 3 ∤ m. -/
def H1 : Prop :=
  ∀ m : ℕ, 32767 < m → Squarefree m → m % 8 = 7 → ¬ 3 ∣ m →
    ∃ y₁ z₁ w₁ y₂ z₂ w₂ : ℕ,
      0 < y₁ ∧ z₁ ≤ y₁ ∧ z₁ ≤ w₁ ∧ m = 2 * (y₁ ^ 2 + y₁ * z₁ + z₁ ^ 2) + w₁ ^ 2 ∧
      0 < y₂ ∧ z₂ ≤ y₂ ∧ z₂ ≤ w₂ ∧ m = 2 * (y₂ ^ 2 + y₂ * z₂ + z₂ ^ 2) + w₂ ^ 2 ∧
      (y₁, z₁, w₁) ≠ (y₂, z₂, w₂)

/-- Two distinct canonical x = y + z representations for residual squarefree m > 32767 with m ≡ 15 (mod 24)
    not already covered as 3 times a composite product of primes ≡ 1 (mod 4). -/
def H2 : Prop :=
  ∀ m : ℕ, 32767 < m → Squarefree m → m % 8 = 7 → 3 ∣ m →
    ¬ (¬ (m / 3).Prime ∧ ∀ r : ℕ, r.Prime → r ∣ m / 3 → r % 4 = 1) →
    ∃ y₁ z₁ w₁ y₂ z₂ w₂ : ℕ,
      0 < y₁ ∧ z₁ ≤ y₁ ∧ z₁ ≤ w₁ ∧ m = 2 * (y₁ ^ 2 + y₁ * z₁ + z₁ ^ 2) + w₁ ^ 2 ∧
      0 < y₂ ∧ z₂ ≤ y₂ ∧ z₂ ≤ w₂ ∧ m = 2 * (y₂ ^ 2 + y₂ * z₂ + z₂ ^ 2) + w₂ ^ 2 ∧
      (y₁, z₁, w₁) ≠ (y₂, z₂, w₂)

/-- One primitive canonical x = y + z lift of p^2 * m for primes p > 509 not already covered
    by the finite table (p <= 509) or Eisenstein lifting (p ≡ 1 mod 3 on the 11 bounded seeds). -/
def H3 : Prop :=
  ∀ p m : ℕ, p.Prime → 509 < p →
    ((m ∈ ({7, 23, 31, 39, 47, 55, 79, 119, 151, 311, 671} : Finset ℕ) ∧ p % 3 = 2) ∨
      m ∈ ({71, 191} : Finset ℕ)) →
    ∃ y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧
      p ^ 2 * m = 2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2 ∧
      ¬ (p ∣ y ∧ p ∣ z ∧ p ∣ w)


/-- Convert a pair of distinct canonical x = y + z triples into two distinct representations. -/
lemma pair_to_reps {m y₁ z₁ w₁ y₂ z₂ w₂ : ℕ}
    (h : 0 < y₁ ∧ z₁ ≤ y₁ ∧ z₁ ≤ w₁ ∧ m = 2 * (y₁ ^ 2 + y₁ * z₁ + z₁ ^ 2) + w₁ ^ 2 ∧
         0 < y₂ ∧ z₂ ≤ y₂ ∧ z₂ ≤ w₂ ∧ m = 2 * (y₂ ^ 2 + y₂ * z₂ + z₂ ^ 2) + w₂ ^ 2 ∧
         (y₁, z₁, w₁) ≠ (y₂, z₂, w₂)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents m v₁ ∧ Represents m v₂ := by
  obtain ⟨hy1, hzy1, hzw1, hn1, hy2, hzy2, hzw2, hn2, hne⟩ := h
  refine ⟨_, _, ?_, rep_eq_x hy1 hzy1 hzw1 hn1, rep_eq_x hy2 hzy2 hzw2 hn2⟩
  intro heq
  apply hne
  exact Prod.ext (congrArg (fun v => v.2.1) heq)
    (Prod.ext (congrArg (fun v => v.2.2.1) heq) (congrArg (fun v => v.2.2.2) heq))

lemma split_two_pow_odd {s : ℕ} (hs : 0 < s) :
    ∃ k u : ℕ, Odd u ∧ s = 2 ^ k * u := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    by_cases he : 2 ∣ s
    · obtain ⟨t, rfl⟩ := he
      have ht_pos : 0 < t := by omega
      obtain ⟨k, u, hu, htu⟩ := ih t (by omega) ht_pos
      exact ⟨k + 1, u, hu, by rw [htu]; ring⟩
    · exact ⟨0, s, Nat.not_even_iff_odd.mp (by intro ⟨t, ht⟩; apply he; exact ⟨t, by omega⟩), by simp⟩

lemma prim_lift_to_two {s m p : ℕ} (hs : 0 < s) (_hp : p.Prime) (hps : p ∣ s)
    (hseed : ∃ y₀ z₀ w₀ : ℕ, 0 < y₀ ∧ z₀ ≤ y₀ ∧ z₀ ≤ w₀ ∧ m = 2 * (y₀ ^ 2 + y₀ * z₀ + z₀ ^ 2) + w₀ ^ 2)
    (hprim : ∃ y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧ p ^ 2 * m = 2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2 ∧
      ¬ (p ∣ y ∧ p ∣ z ∧ p ∣ w)) :
    (∃ v, Represents (s ^ 2 * m) v) ∧ ¬ ∃! v, Represents (s ^ 2 * m) v := by
  obtain ⟨y₀, z₀, w₀, hy0, hzy0, hzw0, hm0⟩ := hseed
  obtain ⟨y, z, w, hy, hzy, hzw, hpm, hnp⟩ := hprim
  obtain ⟨t, rfl⟩ := hps
  have ht_pos : 0 < t := Nat.pos_of_ne_zero (by intro h; simp [h] at hs)
  have h1 : Represents ((p * t) ^ 2 * m) ((p * t) * (y₀ + z₀), (p * t) * y₀, (p * t) * z₀, (p * t) * w₀) :=
    rep_dilate hs (rep_eq_x hy0 hzy0 hzw0 hm0)
  have h2 : Represents ((p * t) ^ 2 * m) (t * (y + z), t * y, t * z, t * w) := by
    have heq_n : (p * t) ^ 2 * m = t ^ 2 * (p ^ 2 * m) := by ring
    rw [heq_n]
    exact rep_dilate ht_pos (rep_eq_x hy hzy hzw hpm)
  refine ⟨⟨_, h1⟩, ?_⟩
  intro hu
  have heq := hu.unique h1 h2
  have hy_eq : t * (p * y₀) = t * y := by
    have := congrArg (fun v => v.2.1) heq; linarith
  have hz_eq : t * (p * z₀) = t * z := by
    have := congrArg (fun v => v.2.2.1) heq; linarith
  have hw_eq : t * (p * w₀) = t * w := by
    have := congrArg (fun v => v.2.2.2) heq; linarith
  have hpy : p ∣ y := ⟨y₀, (Nat.eq_of_mul_eq_mul_left ht_pos hy_eq).symm⟩
  have hpz : p ∣ z := ⟨z₀, (Nat.eq_of_mul_eq_mul_left ht_pos hz_eq).symm⟩
  have hpw : p ∣ w := ⟨w₀, (Nat.eq_of_mul_eq_mul_left ht_pos hw_eq).symm⟩
  exact hnp ⟨hpy, hpz, hpw⟩

lemma seed_prim_lift (h₃ : H3) {p m : ℕ} (hp : p.Prime) (hp_odd : 3 ≤ p)
    (hm : m ∈ ({7, 23, 31, 39, 47, 55, 71, 79, 119, 151, 191, 311, 671} : Finset ℕ)) :
    ∃ y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧
      p ^ 2 * m = 2 * (y ^ 2 + y * z + z ^ 2) + w ^ 2 ∧
      ¬ (p ∣ y ∧ p ∣ z ∧ p ∣ w) := by
  by_cases hle : p ≤ 509
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact t2_m7 hp hp_odd hle
    · exact t2_m23 hp hp_odd hle
    · exact t2_m31 hp hp_odd hle
    · exact t2_m39 hp hp_odd hle
    · exact t2_m47 hp hp_odd hle
    · exact t2_m55 hp hp_odd hle
    · exact t2_m71 hp hp_odd hle
    · exact t2_m79 hp hp_odd hle
    · exact t2_m119 hp hp_odd hle
    · exact t2_m151 hp hp_odd hle
    · exact t2_m191 hp hp_odd hle
    · exact t2_m311 hp hp_odd hle
    · exact t2_m671 hp hp_odd hle
  · have h509 : 509 < p := by omega
    by_cases h71 : m = 71 ∨ m = 191
    · exact h₃ p m hp h509 (Or.inr (by simp [h71]))
    · have hm11 : m ∈ ({7, 23, 31, 39, 47, 55, 79, 119, 151, 311, 671} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm h71 ⊢
        tauto
      have h3nd : p % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        rcases hp.eq_one_or_self_of_dvd 3 this with h1 | hs <;> omega
      have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases hmod with h1 | h2
      · exact seed_prim_from_eisenstein hp h1 h509 hm11
      · exact h₃ p m hp h509 (Or.inl ⟨hm11, h2⟩)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a273110_c2.main := by
  intro h₁ h₂ h₃ n hn
  obtain ⟨m, s, hm_eq, hmsf⟩ := Nat.sq_mul_squarefree n
  -- hm_eq : s ^ 2 * m = n, hmsf : Squarefree m
  have hs_pos : 0 < s := Nat.pos_of_ne_zero (by intro h; simp [h] at hm_eq; omega)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at hm_eq; omega)
  rw [← hm_eq]
  obtain ⟨k, u, hu_odd, hs_eq⟩ := split_two_pow_odd hs_pos
  have hu_pos : 0 < u := hu_odd.pos
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one]
    by_cases hu1 : u = 1
    · subst hu1
      have hpow : s ^ 2 = 4 ^ k * 1 := by
        rw [hs_eq, mul_one, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
      refine ⟨⟨_, rep_zero_x (y := s) (z := 0) (w := 0) hs_pos (Nat.zero_le _) (Nat.zero_le _) (by ring)⟩, ?_⟩
      intro _
      exact ⟨k, 1, by simp, by simpa using hpow⟩
    · have hu_gt : 1 < u := by omega
      have h2 := oddSquare_two hu_gt (Nat.odd_iff.mp hu_odd)
      have hscal := rep_scale_two (Nat.two_pow_pos k) h2
      have hsq_eq : s ^ 2 = (2 ^ k) ^ 2 * u ^ 2 := by rw [hs_eq]; ring
      rw [hsq_eq]
      exact ⟨hscal.1, fun hu => absurd hu hscal.2⟩
  · have hm_gt : 1 < m := by omega
    by_cases h7 : m % 8 = 7
    · by_cases hL : m ∈ ({7, 23, 31, 39, 47, 55, 71, 79, 119, 151, 191, 311, 671} : Finset ℕ)
      · by_cases hu1 : u = 1
        · subst hu1
          obtain ⟨y₀, z₀, w₀, hy0, hzy0, hzw0, hm0⟩ := seed_rep hL
          have hpow : s ^ 2 * m = 4 ^ k * m := by
            rw [hs_eq, mul_one, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
          refine ⟨rep_scale_exists hs_pos ⟨_, rep_eq_x hy0 hzy0 hzw0 hm0⟩, ?_⟩
          intro _
          refine ⟨k, m, ?_, hpow⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hL ⊢
          exact Or.inr hL
        · obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd hu1
          have hp_odd : 3 ≤ p := by
            have h2 := hp.two_le
            have hne2 : p ≠ 2 := by
              intro h; subst h
              have : Even u := even_iff_two_dvd.mpr hpu
              exact Nat.not_even_iff_odd.mpr hu_odd this
            omega
          have hps : p ∣ s := by rw [hs_eq]; exact dvd_mul_of_dvd_right hpu (2 ^ k)
          have hres := prim_lift_to_two hs_pos hp hps (seed_rep hL) (seed_prim_lift h₃ hp hp_odd hL)
          exact ⟨hres.1, fun hu => absurd hu hres.2⟩
      · have hm_two : ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents m v₁ ∧ Represents m v₂ := by
          by_cases hlt : m < 32768
          · exact table1_two h7 hlt hL
          · have hgt : 32767 < m := by omega
            by_cases h3 : 3 ∣ m
            · by_cases hcomp : ¬ (m / 3).Prime ∧ ∀ r : ℕ, r.Prime → r ∣ m / 3 → r % 4 = 1
              · have hk_gt : 1 < m / 3 := by omega
                exact three_mul_composite_two h3 hcomp.1 hk_gt hcomp.2
              · obtain ⟨y₁, z₁, w₁, y₂, z₂, w₂, hp⟩ := h₂ m hgt hmsf h7 h3 hcomp
                exact pair_to_reps hp
            · obtain ⟨y₁, z₁, w₁, y₂, z₂, w₂, hp⟩ := h₁ m hgt hmsf h7 h3
              exact pair_to_reps hp
        have hres := rep_scale_two hs_pos hm_two
        exact ⟨hres.1, fun hu => absurd hu hres.2⟩
    · have hres := rep_scale_two hs_pos (basicCore_two hm_gt hmsf h7)
      exact ⟨hres.1, fun hu => absurd hu hres.2⟩


end OMA.R_oeis_a273110_c2_R1

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
