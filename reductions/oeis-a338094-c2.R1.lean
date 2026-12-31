import OMAStatements.S_oeis_a338094_c2
import Mathlib


/-!
# A338094. Two thin regions on the sphere

Both hypotheses concern a single sum of three squares. Neither mentions
powers of two. For m ≥ 2048 use B = 4^k where 16^k ≤ 2m < 16^(k+1).
The norm 2m−B² is less than 15B². For odd m the first coordinate
must be even. For even m we divide the norm by four and may use
any coordinate. The absolute alternatives 64 and 32 are safe because
B ≥ 64. Small norms need no distribution estimate, by Gauss–Legendre.
The final two tables supply exact witnesses for the initial intervals.
The conjectures and their source are due to Zhi-Wei Sun (OEIS A338094).
-/

namespace OMA.R_oeis_a338094_c2_R1
/-
Adapted from Minkowski, Unimodular, Construct and Arith at
https://github.com/jtraverso/three-squares-gauss-legendre/tree/783ec66b0db2ff2acf75cc2cd22a9e69737411b5
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Apache License, Version 2.0, reproduced at the end of this file.
Changes for this reduction: combined modules, localized intermediate forms,
adapted to Lean 4.33.1 and used only the necessary sufficient direction.
-/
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



/-- A small even coordinate on a sphere of norm 2 modulo 4. -/
def H1 : Prop := ∀ N : ℕ, 4096 < N → N % 4 = 2 →
  ∃ t u v : ℕ, N = t^2 + u^2 + v^2 ∧ t % 2 = 0 ∧ (t ≤ 64 ∨ 15*t^2 ≤ N)

/-- An unrestricted small coordinate. -/
def H2 : Prop := ∀ N : ℕ, 3072 < N → (N % 4 = 1 ∨ N % 4 = 2) →
  ∃ t u v : ℕ, N = t^2 + u^2 + v^2 ∧ (t ≤ 32 ∨ 15*t^2 ≤ N)

lemma mod_sq (x : ℕ) : x^2 % 4 = x % 2 := by
  let k := x / 2
  rcases show x = 2*k ∨ x = 2*k+1 by unfold k; omega with h|h
  · have eq : x^2 = 4*k^2 := by rw [h]; ring
    omega
  · have eq : x^2 = 4*(k^2+k)+1 := by rw [h]; ring
    omega

private lemma sector (leg : ∀ n : ℕ, n % 4 ≠ 0 → n % 8 ≠ 7 →
    ∃ a b c : ℕ, n = a^2+b^2+c^2)
    (h₁ : H1) (N : ℕ) (res : N % 4 = 2) :
    ∃ t u v : ℕ, N = t^2 + u^2 + v^2 ∧ t % 2 = 0 ∧ (t ≤ 64 ∨ 15*t^2 ≤ N) := by
  by_cases large : 4096 < N
  · exact h₁ N large res
  obtain ⟨a,b,c,he⟩ := leg N (by omega) (by omega)
  have ha := mod_sq a
  have hb := mod_sq b
  have hc := mod_sq c
  have key (x y z : ℕ) (e : N = x^2+y^2+z^2) (hx : x%2=0) :
      ∃ t u v : ℕ, N = t^2 + u^2 + v^2 ∧ t % 2 = 0 ∧ (t ≤ 64 ∨ 15*t^2 ≤ N) := by
    refine ⟨x,y,z,e,hx,.inl ?_⟩
    nlinarith
  rcases show a%2=0 ∨ b%2=0 ∨ c%2=0 by omega with h|h|h
  · exact key a b c he h
  · exact key b a c (by omega) h
  · exact key c a b (by omega) h

private lemma smallCoord (leg : ∀ n : ℕ, n % 4 ≠ 0 → n % 8 ≠ 7 →
    ∃ a b c : ℕ, n = a^2+b^2+c^2)
    (h₂ : H2) (N : ℕ) (res : N % 4 = 1 ∨ N % 4 = 2) :
    ∃ t u v : ℕ, N = t^2 + u^2 + v^2 ∧ (t ≤ 32 ∨ 15*t^2 ≤ N) := by
  by_cases large : 3072 < N
  · exact h₂ N large res
  obtain ⟨a,b,c,he⟩ := leg N (by omega) (by omega)
  have hh : a ≤ 32 ∨ b ≤ 32 ∨ c ≤ 32 := by
    by_contra! h
    obtain ⟨ha,hb,hc⟩ := h
    nlinarith
  rcases hh with h|h|h
  · exact ⟨a,b,c,he,.inl h⟩
  · exact ⟨b,a,c,by omega,.inl h⟩
  · exact ⟨c,a,b,by omega,.inl h⟩

private lemma pair_of_halves (a b : ℕ) (p : a%2=b%2) (h : b ≤ a) :
    ∃ x y : ℕ, x+y=a ∧ 2*(x^2+y^2)=a^2+b^2 := by
  let x := (a-b)/2
  let y := (a+b)/2
  have h₁ : a=x+y := by unfold x y; omega
  have h₂ : x+b=y := by unfold x y; omega
  refine ⟨x,y,h₁.symm,?_⟩
  rw [h₁, ← h₂]
  ring

private lemma rebuild (m B t u v : ℕ)
    (e : 2*m=B^2+(t^2+u^2+v^2)) (ht : t ≤ B) (hp : B%2=t%2) (hq : u%2=v%2) :
    ∃ x y z w : ℕ, x+y=B ∧ m=x^2+y^2+z^2+w^2 := by
  obtain ⟨x,y,hxy,ex⟩ := pair_of_halves B t hp ht
  rcases le_total u v with h|h
  · obtain ⟨z,w,_,ez⟩ := pair_of_halves v u hq.symm h
    exact ⟨x,y,z,w,hxy,by omega⟩
  · obtain ⟨z,w,_,ez⟩ := pair_of_halves u v hq h
    exact ⟨x,y,z,w,hxy,by omega⟩

private lemma largeCase (leg : ∀ n : ℕ, n % 4 ≠ 0 → n % 8 ≠ 7 →
    ∃ a b c : ℕ, n = a^2+b^2+c^2)
    (h₁ : H1) (h₂ : H2) (m : ℕ) (hm : 2048 ≤ m) (h0 : m%8 ≠ 0) (h6 : m%8 ≠ 6) :
    ∃ x y z w k : ℕ, 0 < k ∧ x+y=4^k ∧ m=x^2+y^2+z^2+w^2 := by
  let k := Nat.log 16 (2*m)
  let B := 4^k
  have hk : 3 ≤ k := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hb : 64 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 4) hk
  have b2 : B^2 = 16^k := by
    unfold B
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    rfl
  have low : B^2 ≤ 2*m := b2 ▸ Nat.pow_log_le_self 16 (by omega)
  have top : 2*m < 16 * B^2 := by
    rw [b2, Nat.mul_comm 16, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have db : 4 ∣ B := dvd_pow_self 4 (by omega : k ≠ 0)
  obtain ⟨l,hl⟩ := db
  have hl' : 32 ≤ 2*l := by omega
  have eB : B^2 = 16*l^2 := by rw [hl]; ring
  suffices ∃ x y z w : ℕ, x+y=B ∧ m=x^2+y^2+z^2+w^2 by
    obtain ⟨x,y,z,w,h,e⟩ := this
    exact ⟨x,y,z,w,k,by omega,h,e⟩
  by_cases odd : m%2 = 1
  · let N := 2*m-B^2
    have hN : 2*m = B^2+N := by unfold N; omega
    obtain ⟨t,u,v,e,ht,hs⟩ := sector leg h₁ N (by omega)
    have hle : t ≤ B := by
      rcases hs with h|h
      · omega
      · nlinarith
    have hq : u%2=v%2 := by
      have := mod_sq t
      have hu := mod_sq u
      have hv := mod_sq v
      omega
    exact rebuild m B t u v (by omega) hle (by omega) hq
  · let N := m/2-4*l^2
    have hN : 2*m = B^2+4*N := by unfold N; omega
    obtain ⟨t,u,v,e,hs⟩ := smallCoord leg h₂ N (by omega)
    have hle : 2*t ≤ B := by
      rcases hs with h|h
      · omega
      · nlinarith
    exact rebuild m B (2*t) (2*u) (2*v) (by nlinarith) hle (by omega) (by omega)


private lemma unpack1 (s len code : ℕ)
    (test : ∀ i : Fin len, let n := s+i.val
      let p := code / 2^(28*i.val)
      let x := p%64
      let y := p/64%64
      let z := p/4096%64
      let w := p/262144%64
      let k := p/16777216%16
      (x ≤ y ∧ z ≤ w ∧ 0 < k ∧ x+y=2^k ∧ 2*n+1=x^2+y^2+z^2+w^2))
    (n : ℕ) (lo : s ≤ n) (hi : n < s+len) :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 0 < k ∧ x+y=2^k ∧ 2*n+1=x^2+y^2+z^2+w^2 := by
  have ht := test ⟨n-s,by omega⟩
  dsimp only [Fin.val_mk] at ht
  rw [show s+(n-s) = n by omega] at ht
  let p := code / 2^(28*(n-s))
  exact ⟨p%64,p/64%64,p/4096%64,p/262144%64,p/16777216%16,ht⟩

set_option maxHeartbeats 1500000 in
private lemma prefix1 (n : ℕ) (lo : 1 ≤ n) (hi : n < 1024) :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 0 < k ∧ x+y=2^k ∧ 2*n+1=x^2+y^2+z^2+w^2 := by
  by_cases h512 : n < 512
  · by_cases h256 : n < 256
    · by_cases h128 : n < 128
      · by_cases h64 : n < 64
        · by_cases h32 : n < 32
          · exact unpack1 1 31 134685329419863414493892248568996189200352380908727035137265004790217493020406286804147770039215518854778157728732032329567649859414658295998610604259084273837620212253592274586143815287638630689320814053443848762117665170267440814118904133815048093044348026945 (by decide +kernel) n (by omega) (by omega)
          · exact unpack1 32 32 38709697441717138970993147768690364391655140928076830585694222197463598970463045314694759824975752957640422403117778795029792254272892133391031517108178343473122414406122555418732347516464458539304299072865781725804194340353082003872851356331290191758113285440305385600 (by decide +kernel) n (by omega) (by omega)
        · by_cases h96 : n < 96
          · exact unpack1 64 32 71268872867755233841157308190968279691052756765628215170008706492848272472238835215036135933533900202137823429182340186779688835427622377158031759381307051262411291183131100546323822426993404794265436615626159971845111693604654891712274516058733447952012011504432586880 (by decide +kernel) n (by omega) (by omega)
          · exact unpack1 96 32 73316401235392168669511815784438116903417067412164974465264899002359940029034754811897603913680242830092376669079082175993291740521914063519274149913992925633996192068326237636432525100493398672637893754888095852849812834413591837864545277784945222722434449788334522498 (by decide +kernel) n (by omega) (by omega)
      · by_cases h192 : n < 192
        · by_cases h160 : n < 160
          · exact unpack1 128 32 40329985543429110778290874914049995741588032038927529459359940015674880369951608503185326058293587830593927763048045118601985631525541411114636110947724774192427795699918219686536446062663283611403720298790516485319020189878204122391974348951575098122438917060086743296 (by decide +kernel) n (by omega) (by omega)
          · exact unpack1 160 32 75380051634157221561157933503456931054098906300457238789336591336184424583831814848807618987202557088817516212291012935968700193615550302728250888126298384089228740531651074435283681218726966050673729677370819150216057477473562427226114618069617221830187382122114232448 (by decide +kernel) n (by omega) (by omega)
        · by_cases h224 : n < 224
          · exact unpack1 192 32 43868823741558113045740010365679904535805026228735071858834837367669840534745288697547118131499106878457870842477702197635147124024688156817208121844105323494285791430710828431541574785445319403378543884465858426825091109928659417151200718382322133697419085000740749568 (by decide +kernel) n (by omega) (by omega)
          · exact unpack1 224 32 44408919774300941040991792424319002203059063152764764241172374896866484133760261783006199260290198385046730195022151423857244106811292805884104125631691393865293497409088481482159182794155779850219116523557386903828373461768823133718998582878062485977174305755679170688 (by decide +kernel) n (by omega) (by omega)
    · by_cases h384 : n < 384
      · by_cases h320 : n < 320
        · by_cases h288 : n < 288
          · exact unpack1 256 32 77951553641846810489475550204760984004627203816347780770738005434865086048176873796363900192975924191004970031606545093687455294339150526770336346040489388414467913371524531088635459748948580962963654754459001933257132915961990276077993236626917685897425192604709441664 (by decide +kernel) n (by omega) (by omega)
          · exact unpack1 288 32 43965557490070698740962766233124768496817947150182182879884852661362202182213601809225453292895719583521635222149318609478386890240469059212970353059530607643043406379703624081912746119648906133405040452311373758659278609859613253046183276469408538381934744782930759810 (by decide +kernel) n (by omega) (by omega)
        · by_cases h352 : n < 352
          · exact unpack1 320 32 46472570292405496557838074385649174372002150536842306325298270329995874157872567573865042261900831699398943469917523560853718409832154416163909503917708165793543759541068585246727450785817822344000936487386847027872586742718478803719323039130026877388379560282103799936 (by decide +kernel) n (by omega) (by omega)
          · exact unpack1 352 32 46996544047833684382625531178110974740733835869130393116943044079700730182149256273423653301568312076253858438086621483250364082748825043049618329094773276306164132073065555552527877608538437005431471311953783314989681064916307002938648817425673432894212514063407665280 (by decide +kernel) n (by omega) (by omega)
      · by_cases h448 : n < 448
        · by_cases h416 : n < 416
          · exact unpack1 384 32 47028788719550212763373126349159586906962096083165611888387039003003419651581453357681620978543021617636197919054287585831637149019737975681624291732232629274910701428738788602773249515260385145783942242252269709379015204785229669824939925880226538769415277052804489344 (by decide +kernel) n (by omega) (by omega)
          · exact unpack1 416 32 114033697027962086046453521195051431413681082886394205580507439722068594350461302515625420355842540446846122977409108869933235061529717246838219817431772937289812730487532006980123386842619454755282310384940964129604905873604524267145689087768330406765755539561883934848 (by decide +kernel) n (by omega) (by omega)
        · by_cases h480 : n < 480
          · exact unpack1 448 32 81571003188470888111696784498597111079585350084196602243436790078559392167674309973263279713553232609241033838306410129219338075088233300226260313767415592739631077013664470012656598717816534227244772054415498689097662744994540858192382653961818168005122473875348979968 (by decide +kernel) n (by omega) (by omega)
          · exact unpack1 480 32 48584587613835318328061009811460290551599972371743463439989659809162896422483651087480744448463997045052133502123047327226787203554676734833087700140190967591515788060380129065245186169693055164838455417458373558123891285987645356706939664396374001735176051244282204290 (by decide +kernel) n (by omega) (by omega)
  · by_cases h768 : n < 768
    · by_cases h640 : n < 640
      · by_cases h576 : n < 576
        · by_cases h544 : n < 544
          · exact unpack1 512 32 114130430647855878329721730987050664188462622378044774237999713410267365351193149729556965264250528053577682847930827864127736753110786746910949145040004270092135027325696457130268250203965494101988355558665765226381913098861888025164862493683148577901895270006506696832 (by decide +kernel) n (by omega) (by omega)
          · exact unpack1 544 32 112638872613781415253854588746068477155446992479586390799489058056340565489433196340210247623437315489380891260549594932168959950066953884405070549838943080259403232341814726700992784135962646169987275123928562327048041255391231847914998185403627016706798740684708802816 (by decide +kernel) n (by omega) (by omega)
        · by_cases h608 : n < 608
          · exact unpack1 576 32 47125522354398978043153147581963198049949007463917090655653246705850777435424421053565769281419471516664549951873411548450765976833928232226827960177903458460579163075900830059823514831401564119452034642677278062025662331816737924885588043188964520357027615755135398018 (by decide +kernel) n (by omega) (by omega)
          · exact unpack1 608 32 50648238269778822232413517721865313942754779612155377008130043713869252458585634119256614998299279670011738478822785559014819970490053318679701070955608786709149351525631368823489961764978632857802691903610377592804258528484766618160143515181872418706489791927531954304 (by decide +kernel) n (by omega) (by omega)
      · by_cases h704 : n < 704
        · by_cases h672 : n < 672
          · exact unpack1 640 32 48665199105784964679652554261554724581818342158364071938386973667170184069184472023588825402587795068937743829104985648288337692193186775154820263588286794510319972673054308127711306997788266802081363056579832504099795700504797133726650549567896700463681506903484575872 (by decide +kernel) n (by omega) (by omega)
          · exact unpack1 672 32 52155670593743846321530560416161258920985122330647483553734380842618757602416270258873835093344010443959101539364757022645743480882023795706586161988363965620664163209225036668906708836067095350522782506626284050775525624070389006713868381296866135632806658656878284928 (by decide +kernel) n (by omega) (by omega)
        · by_cases h736 : n < 736
          · exact unpack1 704 32 52663521852274725582388488167828354049629512494475680404078566498044991393516840487151319238955423155328448077935783997018404625407883400855491601522769541743351643319516187652275001795331103748201736188065745179324235521692926826027624576515919166589225211497398165632 (by decide +kernel) n (by omega) (by omega)
          · exact unpack1 736 32 86173911301678909619345650481650511801257269644421947651503555153109744319479207460845351195042681254088113754841174844125244545299703759693776915593040055901314627466925489248815241164304574560105994823385724580745815724104935703223137610028647289295307915431371100288 (by decide +kernel) n (by omega) (by omega)
    · by_cases h896 : n < 896
      · by_cases h832 : n < 832
        · by_cases h800 : n < 800
          · exact unpack1 768 32 50728849748605342407919584176979348458185157893770638746927324786171656514635116085530971134034642334600772329696626454660211886041203051723458846205840246594469364142669558928904834603479818000784080780133626281492895681127001197828739850868217611966544382506978509056 (by decide +kernel) n (by omega) (by omega)
          · exact unpack1 800 32 118765583054309596366376557228445509234481676835612785724063963596739600302369125749469103868913846803862074805062158325475791375564289094016391509541649757159262927692458718034744352109216103537779269535385125381035653674099863503383721837562119628016198391184048607360 (by decide +kernel) n (by omega) (by omega)
        · by_cases h864 : n < 864
          · exact unpack1 832 32 87237980985344352319833179197717946961569392360253427128693215681584111696276311494765863837738485241005545361568922518253459490803201269137240645160161157422505220108780286817990952016764795346744374669087223839233143002434016009170014717981856342239280332836500959488 (by decide +kernel) n (by omega) (by omega)
          · exact unpack1 864 32 54727172498758757769624701595257663969426483668938255797938919062527205497366127470895609359490821942195403051626892871218068553496816046179981703787197215164651480784938542326482641901345155055509381300011280931382985109423280713831613240940610681216721534981286965378 (by decide +kernel) n (by omega) (by omega)
      · by_cases h960 : n < 960
        · by_cases h928 : n < 928
          · exact unpack1 896 32 55218901601208256010183102560483082952212785226807710070510519871066762929431547276457849347440653243995498788646739233454234452159058932774472367109924624845187092607493985438498837722156091560770203640666368115882514569195939794335082272564672954691799260092867039360 (by decide +kernel) n (by omega) (by omega)
          · exact unpack1 928 32 121288470289687363268170073142432351017139231401292916039795191869047743763865030178988144654720889457770645472848642847789330882282097952504189438003914528847497407088657350847155950479610634431483892099376517022138924291196752651376892474642906896116892652589321822336 (by decide +kernel) n (by omega) (by omega)
        · by_cases h992 : n < 992
          · exact unpack1 960 32 85827282512506531292895794343615733228752237556280584254095906065795876482244978716557237387251140683241971502606000452850204045182750217313574683086613250458986406486761054978412345680247705474763167384684041374245297088483348006068564698847814380183227441457453105282 (by decide +kernel) n (by omega) (by omega)
          · exact unpack1 992 32 55315635222933882365335350302138059044697594124296054258858717212424247626374261452943925954305150832296660308804758138426005087714715673121414195166109420283477894826583215390968177768522920318689355686500189143435097526739707539429340331163219266556997251213846987264 (by decide +kernel) n (by omega) (by omega)

private lemma unpack2 (s len code : ℕ)
    (test : ∀ i : Fin len, let n := s+i.val
      let p := code / 2^(28*i.val)
      let x := p%64
      let y := p/64%64
      let z := p/4096%64
      let w := p/262144%64
      let k := p/16777216%16
      n%8 = 0 ∨ n%8 = 6 ∨ (0 < k ∧ x+y=4^k ∧ n=x^2+y^2+z^2+w^2))
    (n : ℕ) (lo : s ≤ n) (hi : n < s+len) :
    n%8 ≠ 0 → n%8 ≠ 6 → ∃ x y z w k : ℕ, 0 < k ∧ x+y=4^k ∧ n=x^2+y^2+z^2+w^2 := by
  have ht := test ⟨n-s,by omega⟩
  dsimp only [Fin.val_mk] at ht
  rw [show s+(n-s) = n by omega] at ht
  intro h0 h6
  rcases ht with h|h|ht
  · contradiction
  · contradiction
  let p := code / 2^(28*(n-s))
  exact ⟨p%64,p/64%64,p/4096%64,p/262144%64,p/16777216%16,ht⟩

set_option maxHeartbeats 1500000 in
private lemma prefix2 (n : ℕ) (lo : 1988 ≤ n) (hi : n < 2048) :
    n%8 ≠ 0 → n%8 ≠ 6 → ∃ x y z w k : ℕ, 0 < k ∧ x+y=4^k ∧ n=x^2+y^2+z^2+w^2 := by
  by_cases h2018 : n < 2018
  · exact unpack2 1988 30 711948802682663719016842128131170375988211713513907935626285284257820934184226566677832119725710779745457447545474546848296708595875925415823998460686006713424450505346758760383717946481733247086583367049180538351759930678518168443504417860725247074560 (by decide +kernel) n (by omega) (by omega)
  · exact unpack2 2018 30 1169963337697740799962080150290221705134561335848334768656747436052640210228395762731427540164628906259946749985997897806051231235434405854219031376864335478829589649203766036933402806299315446557590629761412083821850496275800369487916381538582758986752 (by decide +kernel) n (by omega) (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338094_c2.main := by
  intro h₁ h₂
  constructor
  · intro n hn
    by_cases small : n < 1024
    · exact prefix1 n hn small
    obtain ⟨x,y,z,w,k,hk,e,he⟩ :=
      largeCase threeSquare h₁ h₂ (2*n+1) (by omega) (by omega) (by omega)
    have hpow : 2^(2*k) = 4^k := by rw [pow_mul]; rfl
    refine ⟨min x y,max x y,min z w,max z w,2*k,by omega,by omega,by omega,by omega,?_⟩
    rcases le_total x y with h|h <;> rcases le_total z w with l|l <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, l] <;> omega
  · intro m hm h0 h6
    by_cases small : m < 2048
    · exact prefix2 m hm small h0 h6
    exact largeCase threeSquare h₁ h₂ m (by omega) h0 h6

end OMA.R_oeis_a338094_c2_R1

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

