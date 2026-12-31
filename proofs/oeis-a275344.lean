import OMAStatements.S_oeis_a275344

/-!
# OEIS A275344, the first conjecture

Credit: @s-d-h
Original conjecture by Zhi-Wei Sun. The exact statement and its author
are recorded in statements/oeis-a275344.lean.

This proof uses the Gauss–Legendre formalization by Juan Pablo Traverso
Gianini as adapted in PR 225648. It also adapts the ternary
decoding, signed permutation and modular lifting lemmas, the odd-root
three-square reduction, positivity and counting arguments
from https://github.com/lefttosolve2/open-math-agents/pull/225648
(commit a0861901bbccd612257ae8daa3179a243d2c8857). All those dependencies
are included below. The coset tests here use a different choice of
reflections and include even roots.

The idea is to prescribe x+2y+3z = s². When s is a multiple of seven a
central symmetry gives a wider range for nonnegativity. This treats 23
residue classes in the tail. For the remaining class, 9 modulo 24, take
s odd, divisible by three and prime to seven. On triples of norm
28n−2s⁴, choose signs making the coordinate sum a multiple of three.
Try the coset test both before and after a reflection of denominator
three. Failure leaves three classes up to permutation and total negation.
A rational orthogonal map of denominator seven preserves these exceptional
classes until a test succeeds. In an infinite sequence of failures the
difference of the outer coordinates acquires unbounded powers of seven,
contradicting boundedness and the residues. See bounded_rotation,
advance, no_trap and nine_large.

For the remaining bounded intervals use fixed eligible roots when possible.
Where more are needed, complete the square with z fixed. A bit at position
i gives a representation of the corresponding input via d² + 10w².
The proof checks the shifts, the interval endpoints and the distinctness
of the witnesses. The small inputs use a separate count by pairs (s,z).
All finite tests reduce in the kernel.
-/

-- Adapted for the even-root argument. Extracted the Gauss–Legendre section only from
-- https://github.com/lefttosolve2/open-math-agents/pull/225648 (proofs/oeis-a275344.R1.H1.lean).

/-!
# The large-index signed representations for A275344
Source: https://github.com/lefttosolve2/open-math-agents/pull/225648

The Gauss–Legendre formalization below is adapted by combining the source files
of Juan Pablo Traverso Gianini's Apache-2.0 development, revision
783ec66b0db2ff2acf75cc2cd22a9e69737411b5,
https://github.com/jtraverso/three-squares-gauss-legendre .
The original author and copyright notices are retained.
-/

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

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# A small value of a positive definite ternary form

`exists_qf_lt_two`: a positive definite integral ternary quadratic form of determinant at most `2`
takes a value smaller than `2` at a nonzero integer vector. The ellipsoid `{q < 2}` is the preimage
of a Euclidean ball under the linear map of the `LDLᵀ` decomposition of the form, so its volume is
`(4/3) π 2^{3/2} / √det ≥ 8π/3 > 8`, and Minkowski's convex body theorem applies to `ℤ³`.
-/

namespace ThreeSquares

open MeasureTheory Matrix Real

/-- The quadratic form `xᵀ A x` of an integer matrix. -/
def qf (A : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) : ℤ := x ⬝ᵥ (A *ᵥ x)

theorem symm_entries {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) :
    A 1 0 = A 0 1 ∧ A 2 0 = A 0 2 ∧ A 2 1 = A 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun (congrFun hA 0) 1; simpa [transpose_apply] using this
  · have := congrFun (congrFun hA 0) 2; simpa [transpose_apply] using this
  · have := congrFun (congrFun hA 1) 2; simpa [transpose_apply] using this

theorem qf_expand {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x : Fin 3 → ℤ) :
    qf A x = A 0 0 * x 0 ^ 2 + A 1 1 * x 1 ^ 2 + A 2 2 * x 2 ^ 2 + 2 * A 0 1 * x 0 * x 1 +
      2 * A 0 2 * x 0 * x 2 + 2 * A 1 2 * x 1 * x 2 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp only [qf, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

theorem det_expand {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) :
    A.det = A 0 0 * A 1 1 * A 2 2 + 2 * A 0 1 * A 0 2 * A 1 2 - A 0 0 * A 1 2 ^ 2 -
      A 0 1 ^ 2 * A 2 2 - A 0 2 ^ 2 * A 1 1 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  rw [det_fin_three, h10, h20, h21]
  ring

/-- The real quadratic form with the coefficients of `A`. -/
def qr (A : Matrix (Fin 3) (Fin 3) ℤ) (y : Fin 3 → ℝ) : ℝ :=
  (A 0 0 : ℝ) * y 0 ^ 2 + (A 1 1 : ℝ) * y 1 ^ 2 + (A 2 2 : ℝ) * y 2 ^ 2 +
    2 * (A 0 1 : ℝ) * y 0 * y 1 + 2 * (A 0 2 : ℝ) * y 0 * y 2 + 2 * (A 1 2 : ℝ) * y 1 * y 2

theorem qr_intCast {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x : Fin 3 → ℤ) :
    qr A (fun i => (x i : ℝ)) = (qf A x : ℝ) := by
  rw [qf_expand hA]
  simp only [qr]
  push_cast
  ring

theorem qr_neg (A : Matrix (Fin 3) (Fin 3) ℤ) (y : Fin 3 → ℝ) : qr A (-y) = qr A y := by
  simp only [qr, Pi.neg_apply]
  ring

/-- The leading minors of a positive definite integral form are positive. -/
theorem minors_pos {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) :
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
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) (hdet : 0 < A.det) (hdet2 : A.det ≤ 2) :
    ∃ x : Fin 3 → ℤ, x ≠ 0 ∧ qf A x < 2 := by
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

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# Positive definite unimodular ternary forms

`exists_eq_transpose_mul`: a positive definite integral ternary quadratic form of determinant `1` is
equivalent to `x² + y² + z²`, i.e. its matrix is `Pᵀ P` for an integer matrix `P`. A vector `v₁`
with `q(v₁) = 1` exists by `exists_qf_lt_two`; applied to the form `q(x) + B(v₁, x)²` (determinant
`2`) it gives `v₂` with `q(v₂) = 1` and `B(v₁, v₂) = 0`; the vector `w = adj(A) (v₁ × v₂)` completes
an orthonormal basis.
-/

namespace ThreeSquares

open Matrix

/-- The bilinear form `xᵀ A y`. -/
def bf (A : Matrix (Fin 3) (Fin 3) ℤ) (x y : Fin 3 → ℤ) : ℤ := x ⬝ᵥ (A *ᵥ y)

/-- The cross product. -/
def cr (u v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem bf_symm {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x y : Fin 3 → ℤ) :
    bf A x y = bf A y x := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp only [bf, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

theorem bf_self (A : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) : bf A x x = qf A x := rfl

theorem det_add_vecMulVec (A : Matrix (Fin 3) (Fin 3) ℤ) (c : Fin 3 → ℤ) :
    (A + vecMulVec c c).det = A.det + c ⬝ᵥ (adjugate A *ᵥ c) := by
  simp [det_fin_three, adjugate_fin_three, vecMulVec_apply, dotProduct, mulVec,
    Fin.sum_univ_three]
  ring

theorem cr_dot_left (u v : Fin 3 → ℤ) : u ⬝ᵥ cr u v = 0 := by
  simp [cr, dotProduct, Fin.sum_univ_three]
  ring

theorem cr_dot_right (u v : Fin 3 → ℤ) : v ⬝ᵥ cr u v = 0 := by
  simp [cr, dotProduct, Fin.sum_univ_three]
  ring

/-- `(v₁ × v₂)ᵀ adj(A) (v₁ × v₂)` is the Gram determinant of `v₁, v₂`. -/
theorem cr_adj_cr {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (v₁ v₂ : Fin 3 → ℤ) :
    cr v₁ v₂ ⬝ᵥ (adjugate A *ᵥ cr v₁ v₂) = qf A v₁ * qf A v₂ - bf A v₁ v₂ ^ 2 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp [cr, qf, bf, adjugate_fin_three, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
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
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) (hdet : A.det = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, A = Pᵀ * P := by
  -- a vector of norm one
  obtain ⟨v₁, hv₁0, hv₁⟩ := exists_qf_lt_two hA hpos (by rw [hdet]; norm_num)
    (by rw [hdet]; norm_num)
  have hq₁ : qf A v₁ = 1 := by have := hpos v₁ hv₁0; omega
  -- a second one, orthogonal to the first
  set c := A *ᵥ v₁ with hc
  set A' := A + vecMulVec c c with hA'def
  have hA' : A'ᵀ = A' := by
    rw [hA'def, transpose_add, hA, transpose_vecMulVec]
  have hcx : ∀ x, c ⬝ᵥ x = bf A v₁ x := by
    intro x
    rw [hc, bf_symm hA, bf, dotProduct_comm]
  have hqA' : ∀ x, qf A' x = qf A x + (c ⬝ᵥ x) ^ 2 := by
    intro x
    simp [qf, hA'def, dotProduct, mulVec, vecMulVec_apply,
      Fin.sum_univ_three]
    ring
  have hposA' : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A' x := by
    intro x hx
    rw [hqA']
    have := hpos x hx
    positivity
  have hdetA' : A'.det = 2 := by
    rw [hA'def, det_add_vecMulVec, hdet, hc, mulVec_mulVec, adjugate_mul, hdet, one_smul,
      one_mulVec, dotProduct_comm, ← qf, hq₁]
    norm_num
  obtain ⟨v₂, hv₂0, hv₂⟩ := exists_qf_lt_two hA' hposA' (by rw [hdetA']; norm_num)
    (by rw [hdetA'])
  rw [hqA'] at hv₂
  have hq₂pos := hpos v₂ hv₂0
  set t := (c ⬝ᵥ v₂) ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg _
  have hq₂ : qf A v₂ = 1 := by omega
  have hb₁₂ : bf A v₁ v₂ = 0 := by
    have : t = 0 := by omega
    rw [ht] at this
    rw [← hcx]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  -- the third vector
  set u := cr v₁ v₂ with hu
  set w := adjugate A *ᵥ u with hw
  have hAw : A *ᵥ w = u := mulVec_adjugate_mulVec hdet u
  have hbw : ∀ v, bf A v w = v ⬝ᵥ u := by
    intro v; rw [bf, hAw]
  have hw₁ : bf A v₁ w = 0 := by rw [hbw, hu, cr_dot_left]
  have hw₂ : bf A v₂ w = 0 := by rw [hbw, hu, cr_dot_right]
  have hqw : qf A w = 1 := by
    rw [← bf_self, hbw, hw, dotProduct_comm, hu, cr_adj_cr hA, hq₁, hq₂, hb₁₂]
    norm_num
  -- the basis matrix
  let cols : Fin 3 → Fin 3 → ℤ := ![v₁, v₂, w]
  let V : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => cols j i
  have hentry : ∀ j k, (Vᵀ * A * V) j k = bf A (cols j) (cols k) := by
    intro j k
    simp only [V, bf, Matrix.mul_apply, transpose_apply, of_apply, dotProduct, mulVec,
      Fin.sum_univ_three]
    ring
  have hgram : Vᵀ * A * V = 1 := by
    ext j k
    rw [hentry]
    fin_cases j <;> fin_cases k <;>
      simp [cols, bf_self, hq₁, hq₂, hqw, hb₁₂, hw₁, hw₂, bf_symm hA v₂ v₁,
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
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) (hdet : A.det = 1) (k : Fin 3) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = A k k := by
  obtain ⟨P, hP⟩ := exists_eq_transpose_mul hA hpos hdet
  refine ⟨P 0 k, P 1 k, P 2 k, ?_⟩
  rw [hP, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [transpose_apply]
  ring

end ThreeSquares

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# A unimodular form representing `n`

`sum_three_sq_of_dvd`: if `a ≥ 1`, `d = a n − 1 > 0` and `d ∣ 1 + n b²`, then with
`c = (1 + n b²) / d` the matrix `[[a, b, 1], [b, c, 0], [1, 0, n]]` is positive definite of
determinant `1` (`a d q(x, y, z) = d (a x + b y + z)² + a y² + (b y − d z)²`), so its diagonal entry
`n` is a sum of three squares (`sum_three_sq_of_unimodular`).
-/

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
  have hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x := by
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

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# The parameters of the unimodular form

`exists_param`: for `n ≢ 0 (mod 4)` and `n ≢ 7 (mod 8)` there are `a ≥ 1` and `b` with
`a n − 1 > 0` and `a n − 1 ∣ 1 + n b²`. Take a prime `p` in a suitable residue class modulo `4n`
(Dirichlet's theorem, `Nat.forall_exists_prime_gt_and_zmodEq`) so that `n ∣ p + 1` (respectively
`n ∣ 2p + 1`) and `−n` is a square modulo `p` (quadratic reciprocity for the Jacobi symbol); then
`a n − 1 = p` (respectively `2p`).
-/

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

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# The three squares theorem

**Gauss–Legendre.** A natural number is a sum of three squares if and only if it is not of the form
`4^a (8 b + 7)` (`sum_three_sq_iff`). Necessity: squares are `0, 1, 4 (mod 8)`, and a sum of three
squares divisible by `4` has all three terms even. Sufficiency: remove factors `4`, then use the
unimodular form of `ThreeSquaresLib.Construct` with the parameters of `ThreeSquaresLib.Arith`.
-/

namespace ThreeSquares

theorem sum_three_sq_emod_eight_ne_seven (x y z : ℤ) : (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  have key : ∀ a b c : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 ≠ 7 := by decide
  intro h
  apply key x y z
  have h' : ((x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ZMod 8) = ((7 : ℤ) : ZMod 8) := by
    rw [ZMod.intCast_eq_intCast_iff']
    simpa using h
  push_cast at h'
  exact h'

theorem even_of_sum_three_sq_four_dvd {x y z : ℤ} (h : 4 ∣ x ^ 2 + y ^ 2 + z ^ 2) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  have key : ∀ a b c : ZMod 4, a ^ 2 + b ^ 2 + c ^ 2 = 0 →
      (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) ∧ (c = 0 ∨ c = 2) := by decide
  have h0 : ((x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ZMod 4) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (by exact_mod_cast h)
  push_cast at h0
  have even_of : ∀ w : ℤ, ((w : ZMod 4) = 0 ∨ (w : ZMod 4) = 2) → 2 ∣ w := by
    intro w hw
    rcases hw with hw | hw
    · have : (4 : ℤ) ∣ w := (ZMod.intCast_zmod_eq_zero_iff_dvd w 4).mp hw
      exact dvd_trans (by norm_num) this
    · have hw' : ((w - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [hw]; ring
      have : (4 : ℤ) ∣ w - 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hw'
      have : (2 : ℤ) ∣ w - 2 := dvd_trans (by norm_num) this
      have := dvd_add this (dvd_refl (2 : ℤ))
      simpa using this
  obtain ⟨hx, hy, hz⟩ := key _ _ _ h0
  exact ⟨even_of x hx, even_of y hy, even_of z hz⟩

/-- **Necessity.** No number of the form `4^a (8 b + 7)` is a sum of three squares. -/
theorem not_sum_three_sq (a b : ℕ) :
    ∀ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 ≠ 4 ^ a * (8 * b + 7) := by
  induction a with
  | zero =>
    intro x y z h
    apply sum_three_sq_emod_eight_ne_seven x y z
    rw [h]
    omega
  | succ a ih =>
    intro x y z h
    have h4 : (4 : ℤ) ∣ x ^ 2 + y ^ 2 + z ^ 2 := by
      rw [h]; exact ⟨4 ^ a * (8 * b + 7), by ring⟩
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩ := even_of_sum_three_sq_four_dvd h4
    apply ih x' y' z'
    have : 4 * (x' ^ 2 + y' ^ 2 + z' ^ 2) = 4 * (4 ^ a * (8 * b + 7)) := by
      rw [← mul_assoc, ← pow_succ']
      linarith [h]
    linarith

/-- **Sufficiency.** A natural number not of the form `4^a (8 b + 7)` is a sum of three squares. -/
theorem sum_three_sq_of_not (n : ℕ) (h : ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, 0, 0, by norm_num⟩
    by_cases h4 : n % 4 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
      have hm : ¬ ∃ a b : ℕ, m = 4 ^ a * (8 * b + 7) := by
        rintro ⟨a, b, rfl⟩
        exact h ⟨a + 1, b, by ring⟩
      obtain ⟨x, y, z, hxyz⟩ := ih m (by omega) hm
      exact ⟨2 * x, 2 * y, 2 * z, by push_cast; rw [← hxyz]; ring⟩
    · have h8 : n % 8 ≠ 7 := by
        intro h8
        exact h ⟨0, n / 8, by omega⟩
      obtain ⟨a, b, ha, hd, hdvd⟩ := exists_param h4 h8
      exact sum_three_sq_of_dvd n ha hd hdvd

/-- **The three squares theorem (Gauss–Legendre).** -/
theorem sum_three_sq_iff (n : ℕ) :
    (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n) ↔ ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7) := by
  constructor
  · rintro ⟨x, y, z, hxyz⟩ ⟨a, b, rfl⟩
    exact not_sum_three_sq a b x y z (by exact_mod_cast hxyz)
  · intro h
    obtain ⟨x, y, z, hxyz⟩ := sum_three_sq_of_not n h
    refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_⟩
    have : ((x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 : ℕ) : ℤ) = n := by
      push_cast
      rw [sq_abs, sq_abs, sq_abs]
      exact hxyz
    exact_mod_cast this

/-- Every `n ≡ 3 (mod 8)` is a sum of three integer squares. -/
theorem exists_sum_sq_of_mod_eight_eq_three (n : ℕ) (hn : n % 8 = 3) :
    ∃ x : Fin 3 → ℤ, ∑ i, x i ^ 2 = n := by
  obtain ⟨x, y, z, hxyz⟩ := sum_three_sq_of_not n (by
    rintro ⟨a, b, rfl⟩
    rcases a with _ | a
    · simp at hn
    · have h4 : 4 ∣ 4 ^ (a + 1) * (8 * b + 7) := ⟨4 ^ a * (8 * b + 7), by ring⟩
      omega)
  exact ⟨![x, y, z], by simp [Fin.sum_univ_three, hxyz]⟩

end ThreeSquares

-- Ternary decoding and lifting, adapted from PR 225648.
namespace SquareLinearFourSquares

/-- Invert the ternary sum-of-squares identity on its integral affine coset. -/
theorem decode_ternary {n r A B C : ℤ}
    (hnorm : A ^ 2 + B ^ 2 + C ^ 2 = 28 * n - 2 * r ^ 2)
    (hy : (14 : ℤ) ∣ 2 * r + 2 * A - B)
    (hz : (28 : ℤ) ∣ 6 * r + C - 3 * A)
    (hw : (28 : ℤ) ∣ A + 2 * B + 3 * C) :
    ∃ x y z w : ℤ, x + 2 * y + 3 * z = r ∧ x ^ 2 + y ^ 2 + z ^ 2 + 2 * w ^ 2 = n := by
  obtain ⟨y, hy⟩ := hy
  obtain ⟨z, hz⟩ := hz
  obtain ⟨w, hw⟩ := hw
  have hA : A = 2 * w + r - 6 * z + 2 * y := by linarith
  have hB : B = 4 * w + 4 * r - 12 * z - 10 * y := by linarith
  have hC : C = 6 * w - 3 * r + 10 * z + 6 * y := by linarith
  refine ⟨r - 2 * y - 3 * z, y, z, w, by ring, ?_⟩
  rw [hA, hB, hC] at hnorm
  nlinarith only [hnorm]

/-- Check the inverse coset using residues modulo 4 and 7. -/
theorem decode_ternary_of_residues {n r A B C : ℤ}
    (hnorm : A ^ 2 + B ^ 2 + C ^ 2 = 28 * n - 2 * r ^ 2)
    (hA2 : A % 2 = r % 2) (hB2 : B % 2 = 0) (hAC4 : A % 4 = C % 4)
    (hB7 : (B - 2 * A - 2 * r) % 7 = 0) (hC7 : (C - 3 * A + 6 * r) % 7 = 0) :
    ∃ x y z w : ℤ, x + 2 * y + 3 * z = r ∧ x ^ 2 + y ^ 2 + z ^ 2 + 2 * w ^ 2 = n := by
  have hy : (14 : ℤ) ∣ 2 * r + 2 * A - B := by omega
  have hz : (28 : ℤ) ∣ 6 * r + C - 3 * A := by omega
  have hw : (28 : ℤ) ∣ A + 2 * B + 3 * C := by omega
  exact decode_ternary hnorm hy hz hw

/-- Reflect a triple in a plane whose integer normal has squared length `p`.
The reflection is integral whenever the dot product is divisible by `p`. -/
theorem reflect_ternary {p A B C U V W k : ℤ}
    (hlen : U ^ 2 + V ^ 2 + W ^ 2 = p) (hdot : A * U + B * V + C * W = p * k) :
    (A - 2 * k * U) ^ 2 + (B - 2 * k * V) ^ 2 + (C - 2 * k * W) ^ 2 = A ^ 2 + B ^ 2 + C ^ 2 := by
  calc
    _ = A ^ 2 + B ^ 2 + C ^ 2 - 4 * k * (A * U + B * V + C * W) +
        4 * k ^ 2 * (U ^ 2 + V ^ 2 + W ^ 2) := by ring
    _ = _ := by rw [hlen, hdot]; ring

end SquareLinearFourSquares

namespace SquareLinearFourSquares

abbrev Triple := ℤ × ℤ × ℤ

def norm (v : Triple) : ℤ := v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2

def dot (v t : Triple) : ℤ := v.1 * t.1 + v.2.1 * t.2.1 + v.2.2 * t.2.2

def reflected (v t : Triple) (k : ℤ) : Triple :=
  (v.1 - 2 * k * t.1, v.2.1 - 2 * k * t.2.1, v.2.2 - 2 * k * t.2.2)

def reduce (modulus : ℤ) (v : Triple) : Triple :=
  (v.1 % modulus, v.2.1 % modulus, v.2.2 % modulus)

def triples (size : ℕ) : List Triple :=
  (List.range size).flatMap fun (a : ℕ) => (List.range size).flatMap fun (b : ℕ) =>
    (List.range size).map fun (c : ℕ) => ((a : ℤ), (b : ℤ), (c : ℤ))

def permutations (v : Triple) : List Triple :=
  let (a, b, c) := v
  [(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)]

def orientations (v : Triple) : List Triple :=
  (permutations v).flatMap fun (a, b, c) =>
    [(a, b, c), (-a, b, c), (a, -b, c), (a, b, -c),
      (-a, -b, c), (-a, b, -c), (a, -b, -c), (-a, -b, -c)]

private theorem permutation_preserves_norm {v u : Triple} (h : u ∈ permutations v) : norm u = norm v := by
  rcases v with ⟨a, b, c⟩
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;> rw [h] <;> simp only [norm] <;> ring

theorem orientation_preserves_norm {v u : Triple} (h : u ∈ orientations v) : norm u = norm v := by
  obtain ⟨q, hq, hu⟩ := List.mem_flatMap.mp h
  rw [← permutation_preserves_norm hq]
  rcases q with ⟨a, b, c⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with h | h | h | h | h | h | h | h <;> rw [h] <;> simp only [norm] <;> ring

def inCoset (e : ℤ) (v : Triple) : Bool :=
  let (a, b, c) := v
  decide (a % 2 = e) && decide (b % 2 = 0) && decide (a % 4 = c % 4) &&
    decide ((b - 2 * a - 2) % 7 = 0) && decide ((c - 3 * a + 6) % 7 = 0)

def goodOrbit (e : ℤ) (v : Triple) : Bool := (orientations v).any (inCoset e)

private def scale (d : ℤ) (v : Triple) : Triple :=
  (d * v.1, d * v.2.1, d * v.2.2)

/-- The integral triple is congruent to a multiple of the tabulated one. -/
private def Scaled (m r : ℤ) (v b : Triple) : Prop :=
  v.1 ≡ r * b.1 [ZMOD m] ∧ v.2.1 ≡ r * b.2.1 [ZMOD m] ∧ v.2.2 ≡ r * b.2.2 [ZMOD m]

private theorem scaled_reduce {m r : ℤ} {v b : Triple} (h : Scaled m r v b) :
    Scaled m r v (reduce m b) :=
  ⟨h.1.trans ((Int.mod_modEq _ _).symm.mul_left r),
    h.2.1.trans ((Int.mod_modEq _ _).symm.mul_left r),
    h.2.2.trans ((Int.mod_modEq _ _).symm.mul_left r)⟩

private theorem scaled_norm {m r : ℤ} {v b : Triple} (h : Scaled m r v b) :
    norm v ≡ r ^ 2 * norm b [ZMOD m] := by
  simpa only [norm, mul_pow, mul_add] using
    ((h.1.pow 2).add (h.2.1.pow 2)).add (h.2.2.pow 2)

private theorem scaled_dot {m r : ℤ} {v b : Triple} (h : Scaled m r v b) (t : Triple) :
    dot v t ≡ r * dot b t [ZMOD m] := by
  have hh := ((h.1.mul_right t.1).add (h.2.1.mul_right t.2.1)).add
    (h.2.2.mul_right t.2.2)
  unfold dot
  convert hh using 1
  ring

private theorem lift_permutation {m r : ℤ} {v b c : Triple} (h : Scaled m r v b)
    (hc : c ∈ permutations b) : ∃ u ∈ permutations v, Scaled m r u c := by
  rcases v with ⟨x, y, z⟩
  rcases b with ⟨a, b, d⟩
  rcases h with ⟨hx, hy, hz⟩
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(x,y,z), by simp [permutations], hx, hy, hz⟩
  · exact ⟨(x,z,y), by simp [permutations], hx, hz, hy⟩
  · exact ⟨(y,x,z), by simp [permutations], hy, hx, hz⟩
  · exact ⟨(y,z,x), by simp [permutations], hy, hz, hx⟩
  · exact ⟨(z,x,y), by simp [permutations], hz, hx, hy⟩
  · exact ⟨(z,y,x), by simp [permutations], hz, hy, hx⟩

private theorem lift_orientation {m r : ℤ} {v b c : Triple} (h : Scaled m r v b)
    (hc : c ∈ orientations b) : ∃ u ∈ orientations v, Scaled m r u c := by
  obtain ⟨p, hp, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨q, hq, hs⟩ := lift_permutation h hp
  rcases q with ⟨x, y, z⟩
  rcases p with ⟨a, b, d⟩
  rcases hs with ⟨hx, hy, hz⟩
  have mem (u : Triple)
      (hu : u ∈ [(x,y,z), (-x,y,z), (x,-y,z), (x,y,-z), (-x,-y,z), (-x,y,-z),
        (x,-y,-z), (-x,-y,-z)]) : u ∈ orientations v := List.mem_flatMap.mpr ⟨_, hq, hu⟩
  have hnx : -x ≡ r * (-a) [ZMOD m] := by simpa only [mul_neg] using hx.neg
  have hny : -y ≡ r * (-b) [ZMOD m] := by simpa only [mul_neg] using hy.neg
  have hnz : -z ≡ r * (-d) [ZMOD m] := by simpa only [mul_neg] using hz.neg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(x,y,z), mem _ (by simp), hx, hy, hz⟩
  · exact ⟨(-x,y,z), mem _ (by simp), hnx, hy, hz⟩
  · exact ⟨(x,-y,z), mem _ (by simp), hx, hny, hz⟩
  · exact ⟨(x,y,-z), mem _ (by simp), hx, hy, hnz⟩
  · exact ⟨(-x,-y,z), mem _ (by simp), hnx, hny, hz⟩
  · exact ⟨(-x,y,-z), mem _ (by simp), hnx, hy, hnz⟩
  · exact ⟨(x,-y,-z), mem _ (by simp), hx, hny, hnz⟩
  · exact ⟨(-x,-y,-z), mem _ (by simp), hnx, hny, hnz⟩

private theorem decode_good_orbit {n R r e : ℤ} {v b : Triple} (h : Scaled 28 R v b)
    (hR : R ≡ r [ZMOD 7]) (he : R * e ≡ r [ZMOD 2])
    (hnorm : norm v = 28 * n - 2 * r ^ 2) (hgood : goodOrbit e b = true) :
    ∃ x y z w : ℤ, x + 2 * y + 3 * z = r ∧ x ^ 2 + y ^ 2 + z ^ 2 + 2 * w ^ 2 = n := by
  obtain ⟨u, hu, hcoset⟩ := List.any_eq_true.mp hgood
  obtain ⟨p, hp, hpmod⟩ := lift_orientation h hu
  have hnorm' := (orientation_preserves_norm hp).trans hnorm
  rcases p with ⟨x, y, z⟩
  rcases u with ⟨a, b, c⟩
  rcases hpmod with ⟨hx, hy, hz⟩
  simp only [inCoset, Bool.and_eq_true, decide_eq_true_eq] at hcoset
  rcases hcoset with ⟨⟨⟨⟨ha, hb⟩, hac⟩, hlinB⟩, hlinC⟩
  have ha' : a ≡ e [ZMOD 2] := by rw [Int.ModEq, ← ha, Int.emod_emod]
  have hb' : b ≡ 0 [ZMOD 2] := by exact hb
  have hac' : a ≡ c [ZMOD 4] := hac
  have hlinB' : b - 2 * a - 2 ≡ 0 [ZMOD 7] := by exact hlinB
  have hlinC' : c - 3 * a + 6 ≡ 0 [ZMOD 7] := by exact hlinC
  have hx2 : x % 2 = r % 2 := by
    exact ((hx.of_dvd (by decide : (2 : ℤ) ∣ 28)).trans (ha'.mul_left R)).trans he
  have hy2 : y % 2 = 0 := by
    simpa only [mul_zero, Int.ModEq, Int.zero_emod] using (hy.of_dvd (by decide : (2 : ℤ) ∣ 28)).trans (hb'.mul_left R)
  have hxz4 := ((hx.of_dvd (by decide : (4 : ℤ) ∣ 28)).trans (hac'.mul_left R)).trans
    (hz.of_dvd (by decide : (4 : ℤ) ∣ 28)).symm
  have hB := ((hy.sub (hx.mul_left 2)).sub_right (2 * R)).of_dvd (by decide : (7 : ℤ) ∣ 28)
  have hC := ((hz.sub (hx.mul_left 3)).add_right (6 * R)).of_dvd (by decide : (7 : ℤ) ∣ 28)
  have hB7 : (y - 2 * x - 2 * r) % 7 = 0 := by
    have hEq : R * b - 2 * (R * a) - 2 * R = R * (b - 2 * a - 2) := by ring
    rw [hEq] at hB
    simpa only [mul_zero, Int.ModEq, Int.zero_emod] using (((Int.ModEq.refl (y - 2*x)).sub (hR.symm.mul_left 2)).trans hB).trans (hlinB'.mul_left R)
  have hC7 : (z - 3 * x + 6 * r) % 7 = 0 := by
    have hEq : R * c - 3 * (R * a) + 6 * R = R * (c - 3 * a + 6) := by ring
    rw [hEq] at hC
    simpa only [mul_zero, Int.ModEq, Int.zero_emod] using (((Int.ModEq.refl (z - 3*x)).add (hR.symm.mul_left 6)).trans hC).trans (hlinC'.mul_left R)
  exact decode_ternary_of_residues hnorm' hx2 hy2 hxz4 hB7 hC7

private theorem scaled_refl (m : ℤ) (v : Triple) : Scaled m 1 v v := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Int.ModEq]

private theorem reduced_mem_triples (m : ℕ) (hm : 0 < m) (v : Triple) :
    reduce (m : ℤ) v ∈ triples m := by
  rcases v with ⟨x, y, z⟩
  have hpos : (0 : ℤ) < m := by exact_mod_cast hm
  have bounded (a : ℤ) : (a % (m : ℤ)).toNat ∈ List.range m := by
    apply List.mem_range.mpr
    exact_mod_cast (show ((a % (m : ℤ)).toNat : ℤ) < m by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpos))]
      exact Int.emod_lt_of_pos _ hpos)
  unfold triples
  refine List.mem_flatMap.mpr ⟨_, bounded x, List.mem_flatMap.mpr ⟨_, bounded y, ?_⟩⟩
  refine List.mem_map.mpr ⟨_, bounded z, ?_⟩
  simp only [reduce, Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpos))]

private theorem normalized_class {n r d : ℤ} {v : Triple}
    (hnorm : norm v = 28 * n - 2 * r ^ 2) (hd : r * d ≡ 1 [ZMOD 28]) :
    let b := reduce 28 (scale d v)
    Scaled 28 r v b ∧ norm b % 28 = 26 := by
  dsimp only
  have h (a : ℤ) : a ≡ r * (d * a) [ZMOD 28] := by
    simpa only [one_mul, mul_assoc] using hd.symm.mul_right a
  have hscaled : Scaled 28 r v (scale d v) := ⟨h _, h _, h _⟩
  refine ⟨scaled_reduce hscaled, ?_⟩
  have hb := scaled_norm (scaled_reduce (scaled_refl 28 (scale d v)))
  have hnormScale : norm (scale d v) = d ^ 2 * norm v := by simp only [norm, scale]; ring
  rw [one_pow, one_mul, hnormScale, hnorm] at hb
  have hm : d ^ 2 * (28 * n - 2 * r ^ 2) ≡ -2 * (r * d) ^ 2 [ZMOD 28] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-(d ^ 2 * n), by ring⟩
  have hneg : -2 * (r * d) ^ 2 ≡ -2 [ZMOD 28] := by
    simpa only [one_pow, mul_one] using (hd.pow 2).mul_left (-2)
  have hres : (-2 : ℤ) ≡ 26 [ZMOD 28] := by decide
  exact (hb.symm.trans (hm.trans (hneg.trans hres)) : _)

private theorem lift_reflection {r k : ℤ} {v b t : Triple} (h : Scaled 28 r v b)
    (hk : dot v t = 3 * k) : Scaled 28 r (reflected v t k) (reflected b t (19 * dot b t)) := by
  have hd := scaled_dot h t
  rw [hk] at hd
  have hinv : (19 * 3 : ℤ) ≡ 1 [ZMOD 28] := by decide
  have hk' : k ≡ r * (19 * dot b t) [ZMOD 28] := by
    have htrans := (hinv.mul_right k).symm.trans (by
      simpa only [mul_assoc] using hd.mul_left 19)
    simpa only [one_mul, mul_left_comm 19 r] using htrans
  have coord {a c : ℤ} (ha : a ≡ r * c [ZMOD 28]) (e : ℤ) :
      a - 2 * k * e ≡ r * (c - 2 * (19 * dot b t) * e) [ZMOD 28] := by
    convert ha.sub ((hk'.mul_left 2).mul_right e) using 1
    ring
  exact ⟨coord h.1 _, coord h.2.1 _, coord h.2.2 _⟩

-- We first choose signs so the sum of the three coordinates is divisible
-- by three. This gives one more chance to enter the required coset.
def total (v : Triple) : ℤ := v.1 + v.2.1 + v.2.2

def hit (b : Triple) : Bool :=
  goodOrbit 1 b || goodOrbit 1 (reflected b (1,1,1) (19 * dot b (1,1,1)))

def exceptional : List Triple := [(3,8,17), (5,5,12), (9,9,16)]

def moves (b : Triple) : List Triple :=
  (permutations b).flatMap fun p => [p, scale (-1) p]

def special (b : Triple) : Bool :=
  (moves b).any fun p => exceptional.contains (reduce 28 p)

def classified (b : Triple) : Bool :=
  if norm b % 28 = 12 then goodOrbit 0 b
  else if norm b % 28 = 26 ∧ norm b % 8 = 2 then hit b || special b
  else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem classifyRow (a : ℕ) (ha : a < 28) :
    (List.range 28).all (fun b => (List.range 28).all (fun c => classified (a, b, c))) = true := by
  interval_cases a <;> decide +kernel

lemma classification (b : Triple) (hb : b ∈ triples 28) : classified b = true := by
  have h : (triples 28).all classified = true := by
    simp only [triples, List.all_flatMap, List.all_map]
    exact List.all_eq_true.mpr fun a ha => classifyRow a (List.mem_range.mp ha)
  exact List.all_eq_true.mp h b hb

-- A bounded integer observable on a forward orbit. Either recurrence
-- makes the observable divisible by 7^j after j applications.
private lemma bounded_rotation {α : Type} (f : α → α) (L : α → ℤ) (M : ℕ)
    (bd : ∀ v, (L v).natAbs ≤ M)
    (recurrence : ∀ v, 7 * (L v + L (f (f v))) = -10 * L (f v) ∨
      7 * (L v + L (f (f v))) = -2 * L (f v)) (v : α) :
    ∃ w, L w = 0 := by
  have div (j : ℕ) : ∀ x, (7:ℤ)^j ∣ L (f^[j] x) := by
    induction j with
    | zero => intro x; rw [pow_zero]; exact one_dvd _
    | succ j ih =>
      intro x
      have comm (z : α) : f^[j] (f z) = f (f^[j] z) := by
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      obtain ⟨a, ha⟩ := ih x
      obtain ⟨b, hb⟩ := ih (f x)
      obtain ⟨c, hc⟩ := ih (f (f x))
      rw [comm] at hb
      rw [comm, comm] at hc
      rw [Function.iterate_succ_apply', pow_succ]
      rcases recurrence (f^[j] x) with eq | eq
      · refine ⟨3*b + 2*(a+c), ?_⟩
        linear_combination 3*7*hb + 2*7*(ha + hc) - 2*eq
      · refine ⟨b + 3*(a+c), ?_⟩
        linear_combination 7*hb + 3*7*(ha + hc) - 3*eq
  refine ⟨f^[M] v, ?_⟩
  by_contra h
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr h) (Int.natAbs_dvd_natAbs.mpr (div M v))
  rw [Int.natAbs_pow] at hle
  exact (Nat.not_le_of_gt (lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide : 2 ≤ (7:ℤ).natAbs) M))) (hle.trans (bd _))

def sector (u : Bool) : List Triple :=
  if u then [(3,8,17)] else [(5,5,12), (9,9,16)]

def normal7 (u : Bool) : Triple := if u then (-3,-2,-1) else (-3,2,1)

def turn (u : Bool) (v : Triple) (j : ℤ) : Triple :=
  let (x,y,z) := v
  if u then (z+j,y+2*j,x+3*j) else (j-z,2*j-y,-x-3*j)

def walkOK (u : Bool) (b : Triple) : Bool :=
  decide (dot b (normal7 u) % 7 = 0) &&
    (List.range 28).all fun k =>
      if 7 * (k:ℤ) % 28 = dot b (normal7 u) % 28 then
        hit (turn u b k) || (sector u).contains (reduce 28 (turn u b k))
      else true

private lemma walk_table (u : Bool) (b : Triple) (hb : b ∈ sector u) :
    walkOK u b = true := by
  have table : (sector u).all (walkOK u) = true := by cases u <;> decide +kernel
  exact List.all_eq_true.mp table b hb

private lemma scaled_turn {v b : Triple} {j k r : ℤ} (u : Bool)
    (h : Scaled 28 r v b) (hj : j ≡ r*k [ZMOD 28]) :
    Scaled 28 r (turn u v j) (turn u b k) := by
  obtain ⟨x,y,z⟩ := v
  obtain ⟨a,b,c⟩ := b
  obtain ⟨hx,hy,hz⟩ := h
  cases u
  · refine ⟨?_,?_,?_⟩
    · simpa only [turn, Bool.false_eq_true, ↓reduceIte, mul_sub] using hj.sub hz
    · simpa only [turn, Bool.false_eq_true, ↓reduceIte, mul_sub, mul_left_comm r 2] using
        (hj.mul_left 2).sub hy
    · simpa only [turn, Bool.false_eq_true, ↓reduceIte, mul_sub, mul_neg, mul_left_comm r 3] using
        hx.neg.sub (hj.mul_left 3)
  · refine ⟨?_,?_,?_⟩
    · simpa only [turn, ↓reduceIte, mul_add] using hz.add hj
    · simpa only [turn, ↓reduceIte, mul_add, mul_left_comm r 2] using hy.add (hj.mul_left 2)
    · simpa only [turn, ↓reduceIte, mul_add, mul_left_comm r 3] using hx.add (hj.mul_left 3)

private lemma preserves {u : Bool} {v : Triple} {j : ℤ}
    (hj : dot v (normal7 u) = 7*j) (hs : total v % 3 = 0) :
    norm (turn u v j) = norm v ∧ total (turn u v j) % 3 = 0 := by
  obtain ⟨x,y,z⟩ := v
  cases u <;> simp only [turn, normal7, Bool.false_eq_true, ↓reduceIte, norm, total, dot] at *
  · exact ⟨by linear_combination -2*j*hj, by omega⟩
  · exact ⟨by linear_combination -2*j*hj, by omega⟩

def diff (v : Triple) := v.1 - v.2.2

private lemma twice {u : Bool} {v : Triple} {j k : ℤ}
    (hj : dot v (normal7 u) = 7*j) (hk : dot (turn u v j) (normal7 u) = 7*k) :
    7 * (diff v + diff (turn u (turn u v j) k)) = -10 * diff (turn u v j) ∨
    7 * (diff v + diff (turn u (turn u v j) k)) = -2 * diff (turn u v j) := by
  obtain ⟨x,y,z⟩ := v
  cases u <;> simp only [turn, normal7, Bool.false_eq_true, ↓reduceIte, diff, dot] at *
  · right; linarith
  · left; linarith

def Signed (n r : ℤ) : Prop :=
  ∃ x y z w : ℤ, x + 2 * y + 3 * z = r ∧ x ^ 2 + y ^ 2 + z ^ 2 + 2 * w ^ 2 = n

def Marked (n r : ℤ) (v : Triple) : Prop :=
  norm v = 28 * n - 2 * r^2 ∧ total v % 3 = 0

private lemma decode_hit {n r : ℤ} {v b : Triple}
    (h : Marked n r v) (hs : Scaled 28 r v b) (hh : hit b = true) :
    Signed n r := by
  have he : r*1 ≡ r [ZMOD 2] := by rw [mul_one]
  simp only [hit, Bool.or_eq_true] at hh
  rcases hh with hg | hg
  · exact decode_good_orbit hs (Int.ModEq.refl _) he h.1 hg
  have ht : dot v (1,1,1) % 3 = 0 := by simpa only [total, dot, mul_one] using h.2
  obtain ⟨k,hk⟩ : (3:ℤ) ∣ dot v (1,1,1) := Int.dvd_of_emod_eq_zero ht
  have hn : norm (reflected v (1,1,1) k) = norm v :=
    reflect_ternary (A := v.1) (B := v.2.1) (C := v.2.2) (U := 1) (V := 1) (W := 1)
      (by decide : (1:ℤ)^2+1^2+1^2=3) hk
  exact decode_good_orbit (lift_reflection hs hk) (Int.ModEq.refl _) he (hn.trans h.1) hg

def Stuck (n r : ℤ) (u : Bool) (v : Triple) : Prop :=
  Marked n r v ∧ ∃ b ∈ sector u, Scaled 28 r v b

private lemma advance {n r d : ℤ} {u : Bool} {v : Triple}
    (hd : r*d ≡ 1 [ZMOD 28]) (bad : ¬ Signed n r)
    (hv : Stuck n r u v) :
    ∃ j, dot v (normal7 u) = 7*j ∧ Stuck n r u (turn u v j) := by
  obtain ⟨hm,b,hb,hs⟩ := hv
  have H := walk_table u b hb
  simp only [walkOK, Bool.and_eq_true] at H
  obtain ⟨hdot,hcheck⟩ := H
  have hvd := scaled_dot hs (normal7 u)
  have h7 : dot b (normal7 u) ≡ 0 [ZMOD 7] := of_decide_eq_true hdot
  obtain ⟨j,hj⟩ : (7:ℤ) ∣ dot v (normal7 u) := by
    have hz := (hvd.of_dvd (by decide : (7:ℤ) ∣ 28)).trans (h7.mul_left r)
    rw [mul_zero] at hz
    exact Int.dvd_of_emod_eq_zero hz
  refine ⟨j,hj,?_⟩
  have hm' : Marked n r (turn u v j) :=
    ⟨(preserves hj hm.2).1.trans hm.1, (preserves hj hm.2).2⟩
  let k := (d*j) % 28
  have hk : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hk0 : k.toNat ∈ List.range 28 := List.mem_range.mpr (by
    have hi : k < 28 := Int.emod_lt_of_pos _ (by decide)
    omega)
  have hkj : (k.toNat : ℤ) ≡ d*j [ZMOD 28] := by rw [hk]; exact Int.mod_modEq _ _
  have hjk : j ≡ r*(k.toNat:ℤ) [ZMOD 28] := by
    apply Int.ModEq.symm
    exact (hkj.mul_left r).trans (by simpa only [mul_assoc, one_mul] using hd.mul_right j)
  have hmatch : 7*(k.toNat:ℤ) ≡ dot b (normal7 u) [ZMOD 28] := by
    apply (hkj.mul_left 7).trans
    rw [mul_left_comm, ← hj]
    apply (hvd.mul_left d).trans
    rw [← mul_assoc, mul_comm d r]
    simpa only [one_mul] using hd.mul_right (dot b (normal7 u))
  have he := List.all_eq_true.mp hcheck _ hk0
  simp only [if_pos (show 7*(k.toNat:ℤ) % 28 = dot b (normal7 u) % 28 from hmatch),
    Bool.or_eq_true] at he
  have hturn := scaled_turn u hs hjk
  refine ⟨hm',_,?_,scaled_reduce hturn⟩
  rcases he with hhit | hnext
  · exact (bad (decode_hit hm' hturn hhit)).elim
  · exact List.contains_iff_mem.mp hnext

private lemma no_trap {n r d : ℤ} {u : Bool} {v : Triple}
    (hr : r % 2 = 1) (hd : r*d ≡ 1 [ZMOD 28]) (hv : Stuck n r u v) : Signed n r := by
  by_contra bad
  let α := {w : Triple // Stuck n r u w}
  have next (w : α) : ∃ j, dot w.val (normal7 u) = 7*j ∧ Stuck n r u (turn u w.val j) :=
    advance hd bad w.property
  choose j hj ht using next
  let f : α → α := fun w => ⟨turn u w.val (j w),ht w⟩
  let L : α → ℤ := fun w => diff w.val
  have bd (w : α) : (L w).natAbs ≤ (2 * (28*n - 2*r^2)).toNat := by
    have h := w.property.1.1
    let x := w.val.1
    let y := w.val.2.1
    let z := w.val.2.2
    change x^2+y^2+z^2 = 28*n - 2*r^2 at h
    have key : (x-z)^2 ≤ 2 * (28*n - 2*r^2) := by
      nlinarith only [h,sq_nonneg (x+z),sq_nonneg y]
    have h₁ : x-z ≤ (x-z)^2 := Int.le_self_sq _
    have h₂ : z-x ≤ (x-z)^2 := by nlinarith only [Int.le_self_sq (z-x)]
    change (x-z).natAbs ≤ _
    omega
  obtain ⟨w,hw⟩ := bounded_rotation f L _ bd (fun w => twice (hj w) (hj (f w))) ⟨v,hv⟩
  obtain ⟨b,hb,hs⟩ := w.property.2
  have hx := hs.1
  have hz := hs.2.2
  change w.val.1 - w.val.2.2 = 0 at hw
  clear * - hr hx hz hw hb
  cases u <;> simp only [sector, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  · rcases hb with rfl | rfl <;> simp only [Int.ModEq] at hx hz <;> omega
  · subst b; simp only [Int.ModEq] at hx hz; omega

private lemma perm_total {v w : Triple} (h : w ∈ permutations v) :
    total w = total v := by
  rcases v with ⟨a,b,c⟩
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;> rw [h] <;> simp only [total] <;> ring

private lemma lift_move {v b c : Triple} {n r : ℤ}
    (h : Marked n r v) (hs : Scaled 28 r v b) (hc : c ∈ moves b) :
    ∃ w, Marked n r w ∧ Scaled 28 r w c := by
  obtain ⟨q,hq,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨w,hw,hs'⟩ := lift_permutation hs hq
  have hn := (permutation_preserves_norm hw).trans h.1
  have ht : total w % 3 = 0 := by rw [perm_total hw]; exact h.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨w,⟨hn,ht⟩,hs'⟩
  refine ⟨scale (-1) w, ⟨?_,?_⟩,?_,?_,?_⟩
  · simpa only [norm, scale, neg_one_mul, neg_sq] using hn
  · simp only [total, scale, neg_one_mul] at ht ⊢
    omega
  · simpa only [scale, neg_one_mul, mul_neg] using hs'.1.neg
  · simpa only [scale, neg_one_mul, mul_neg] using hs'.2.1.neg
  · simpa only [scale, neg_one_mul, mul_neg] using hs'.2.2.neg

-- Reducing each coordinate modulo 28 still determines the norm modulo 8.
private lemma norm_eight {v b : Triple} {r : ℤ} (hs : Scaled 28 r v b)
    (hr : r%2=1) : norm v ≡ norm b [ZMOD 8] := by
  have sq8 {x y : ℤ} (hx : x ≡ r*y [ZMOD 28]) : x^2 ≡ y^2 [ZMOD 8] := by
    obtain ⟨a,ha⟩ : (2:ℤ) ∣ r-1 := by omega
    obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp hx
    have odd : r^2 ≡ 1 [ZMOD 8] := by
      rw [Int.ModEq, sq, Int.mul_emod]
      rcases (show r%8=1 ∨ r%8=3 ∨ r%8=5 ∨ r%8=7 by omega) with e|e|e|e <;> rw [e] <;> decide
    have he : x^2 ≡ (r*y)^2 [ZMOD 8] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨7*j*x+98*j^2, ?_⟩
      rw [show r*y = x+28*j by omega]
      ring
    rw [mul_pow] at he
    exact he.trans (by simpa only [one_mul] using odd.mul_right (y^2))
  exact ((sq8 hs.1).add (sq8 hs.2.1)).add (sq8 hs.2.2)

theorem from_marked {n r d : ℤ} {v : Triple} (hr : r % 2 = 1)
    (hd : r*d ≡ 1 [ZMOD 28]) (hm : Marked n r v) (h8 : norm v % 8 = 2) :
    Signed n r := by
  let b := reduce 28 (scale d v)
  obtain ⟨hs,h28⟩ := normalized_class hm.1 hd
  have hb8 : norm b % 8 = 2 := (norm_eight hs hr).symm.trans (show norm v ≡ 2 [ZMOD 8] from h8)
  have H := classification b (reduced_mem_triples 28 (by decide) _)
  change norm b % 28 = 26 at h28
  simp only [classified, h28, hb8, and_self, ↓reduceIte, Bool.or_eq_true,
    show ¬ (26:ℤ) = 12 by decide] at H
  rcases H with hh | hspec
  · exact decode_hit hm hs hh
  obtain ⟨c,hc,hex⟩ := List.any_eq_true.mp hspec
  obtain ⟨w,hw,hs'⟩ := lift_move hm hs hc
  have he : reduce 28 c ∈ sector true ++ sector false := List.contains_iff_mem.mp hex
  rcases List.mem_append.mp he with ha | ha
  · exact no_trap hr hd (u := true) (v := w) ⟨hw,_,ha,scaled_reduce hs'⟩
  · exact no_trap hr hd (u := false) (v := w) ⟨hw,_,ha,scaled_reduce hs'⟩

private lemma choose_signs {x y z : ℤ} (h : (x^2+y^2+z^2)%3 ≠ 1) :
    ∃ v : Triple, norm v = x^2+y^2+z^2 ∧ total v % 3 = 0 := by
  have table : ∀ a b c : ZMod 3, a^2+b^2+c^2 ≠ 1 →
      a+b+c = 0 ∨ a+b-c = 0 ∨ a-b+c = 0 ∨ a-b-c = 0 := by decide +kernel
  have hm : ((x^2+y^2+z^2-1 : ℤ) : ZMod 3) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    omega
  push_cast at hm
  have tr (a : ℤ) (ha : (a : ZMod 3) = 0) : a % 3 = 0 :=
    Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp ha)
  rcases table _ _ _ (sub_ne_zero.mp hm) with e|e|e|e
  · exact ⟨(x,y,z),rfl,tr (x+y+z) (by push_cast; exact e)⟩
  · refine ⟨(x,y,-z),by simp [norm],tr _ ?_⟩
    simp only [total, Int.cast_add, Int.cast_sub, ← sub_eq_add_neg]
    exact e
  · refine ⟨(x,-y,z),by simp [norm],tr _ ?_⟩
    simp only [total, Int.cast_add, Int.cast_sub, ← sub_eq_add_neg]
    exact e
  · refine ⟨(x,-y,-z),by simp [norm],tr _ ?_⟩
    simp only [total, Int.cast_sub, ← sub_eq_add_neg]
    exact e

private lemma inv28 {r : ℤ} (hr : r%2=1) (h7 : r%7 ≠ 0) :
    ∃ d : ℤ, r*d ≡ 1 [ZMOD 28] := by
  have tb (a : ℤ) (hl : 0 ≤ a) (hu : a < 28) (ho : a%2=1) (hn : a%7 ≠ 0) :
      a*a^5 ≡ 1 [ZMOD 28] := by
    interval_cases a <;> norm_num [Int.ModEq] at *
  refine ⟨(r%28)^5, ?_⟩
  exact ((Int.mod_modEq r 28).symm.mul_right _).trans
    (tb (r%28) (by omega) (by omega) (by omega) (by omega))

theorem odd_unit {n r x y z : ℤ} (hr : r%2=1) (h7 : r%7 ≠ 0)
    (h8 : (28*n-2*r^2)%8 = 2) (h3 : (28*n-2*r^2)%3 ≠ 1)
    (hn : x^2+y^2+z^2 = 28*n-2*r^2) : Signed n r := by
  obtain ⟨v,hv,ht⟩ := choose_signs (x:=x) (y:=y) (z:=z) (by rw [hn]; exact h3)
  obtain ⟨d,hd⟩ := inv28 hr h7
  exact from_marked (v:=v) hr hd ⟨hv.trans hn,ht⟩ (by rw [hv,hn]; exact h8)

theorem even_unit {n r : ℤ} {v : Triple} (hr : r%2=0) (h7 : r%7 ≠ 0)
    (hn : norm v = 28*n-2*r^2) : Signed n r := by
  let R := r+7
  have hR : R ≡ r [ZMOD 7] := by rw [Int.ModEq]; dsimp [R]; omega
  obtain ⟨d,hd⟩ := inv28 (r:=R) (by dsimp [R]; omega) (by dsimp [R]; omega)
  let b := reduce 28 (scale d v)
  have hs : Scaled 28 R v b := by
    have h (a : ℤ) : a ≡ R * (d*a) [ZMOD 28] := by
      simpa only [one_mul, mul_assoc] using hd.symm.mul_right a
    exact scaled_reduce (b:=scale d v) ⟨h _,h _,h _⟩
  have hmod : norm b ≡ d^2 * norm v [ZMOD 28] := by
    have h := scaled_norm (scaled_reduce (scaled_refl 28 (scale d v)))
    rw [one_pow,one_mul,show norm (scale d v) = d^2 * norm v by simp only [norm,scale];ring] at h
    exact h.symm
  have hm7 : norm b ≡ -2 [ZMOD 7] := by
    have hh : d^2 * norm v ≡ -2 * (r*d)^2 [ZMOD 7] := by
      rw [hn, Int.modEq_iff_dvd]
      exact ⟨-4*d^2*n, by ring⟩
    have hr' := (hR.symm.mul_right d).trans (hd.of_dvd (by decide : (7:ℤ) ∣ 28))
    exact ((hmod.of_dvd (by decide : (7:ℤ) ∣ 28)).trans hh).trans
      (by simpa only [one_pow,mul_one] using (hr'.pow 2).mul_left (-2))
  have hm4 : norm b ≡ 0 [ZMOD 4] := by
    have hv : norm v ≡ 0 [ZMOD 4] := by
      obtain ⟨a,ha⟩ : (2:ℤ) ∣ r := by omega
      rw [hn,ha,Int.modEq_iff_dvd]
      exact ⟨-7*n+2*a^2, by ring⟩
    simpa only [mul_zero] using (hmod.of_dvd (by decide : (4:ℤ) ∣ 28)).trans (hv.mul_left (d^2))
  have hb : norm b % 28 = 12 := by unfold Int.ModEq at hm7 hm4; omega
  have H := classification b (reduced_mem_triples 28 (by decide) _)
  simp only [classified,hb,if_true] at H
  exact decode_good_orbit hs hR (e:=0) (by rw [Int.ModEq,mul_zero,hr];decide) hn H

end SquareLinearFourSquares

-- The central symmetry and the 23 residue classes of SevenShift.
namespace SevenShift

-- Choose the middle entry so that the two outside entries have equal
-- parity. Modulo seven the three squares are either all zero or 1,2,4.
lemma orient {a b c : ℤ} (h : (7:ℤ) ∣ a^2 + b^2 + c^2) :
    ∃ A B C : ℤ, A^2+B^2+C^2 = a^2+b^2+c^2 ∧
      (B-2*A)%7 = 0 ∧ (C-3*A)%7 = 0 ∧ A%2=C%2 := by
  have step (x y z : ℤ) (hp : x%2 = z%2) (he : x^2+y^2+z^2 = a^2+b^2+c^2) :
      ∃ A B C : ℤ, A^2+B^2+C^2 = a^2+b^2+c^2 ∧
        (B-2*A)%7 = 0 ∧ (C-3*A)%7 = 0 ∧ A%2=C%2 := by
    have check : ∀ i j k : ZMod 7, i^2+j^2+k^2 = 0 →
        ((j = 2*i ∨ j = -2*i) ∧ (k = 3*i ∨ k = -3*i)) ∨
        ((j = 2*k ∨ j = -2*k) ∧ (i = 3*k ∨ i = -3*k)) := by decide +kernel
    have hr : ((x^2+y^2+z^2 : ℤ) : ZMod 7) = 0 := by
      rw [he, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact h
    push_cast at hr
    have cast2 (i j : ℤ) (heq : (j : ZMod 7) = 2*i ∨ (j : ZMod 7) = -2*i) :
        ∃ Y : ℤ, Y^2 = j^2 ∧ (Y-2*i)%7 = 0 := by
      rcases heq with e | e
      · refine ⟨j, rfl, Int.emod_eq_zero_of_dvd ?_⟩
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ?_
        push_cast
        rw [e, sub_self]
      · refine ⟨-j, by ring, Int.emod_eq_zero_of_dvd ?_⟩
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ?_
        push_cast
        rw [e]
        ring
    have cast3 (i j : ℤ) (heq : (j : ZMod 7) = 3*i ∨ (j : ZMod 7) = -3*i) :
        ∃ Z : ℤ, Z^2 = j^2 ∧ (Z-3*i)%7 = 0 ∧ Z%2 = j%2 := by
      rcases heq with e | e
      · refine ⟨j, rfl, Int.emod_eq_zero_of_dvd ?_, rfl⟩
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ?_
        push_cast
        rw [e, sub_self]
      · refine ⟨-j, by ring, Int.emod_eq_zero_of_dvd ?_, by omega⟩
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ?_
        push_cast
        rw [e]
        ring
    rcases check _ _ _ hr with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · obtain ⟨Y,hy,ey⟩ := cast2 x y h₁
      obtain ⟨Z,hz,ez,hp'⟩ := cast3 x z h₂
      exact ⟨x,Y,Z,by rw [hy,hz,he],ey,ez,by omega⟩
    · obtain ⟨Y,hy,ey⟩ := cast2 z y h₁
      obtain ⟨X,hx,ex,hp'⟩ := cast3 z x h₂
      exact ⟨z,Y,X,by rw [hy,hx,← he]; ring,ey,ex,by omega⟩
  rcases (show a%2=c%2 ∨ a%2=b%2 ∨ b%2=c%2 by omega) with e|e|e
  · exact step a b c e rfl
  · exact step a c b e (by ring)
  · exact step b a c e (by ring)

-- A rotation argument for the odd multiples of seven.
def Oriented (m a b c : ℤ) : Prop :=
  a^2+b^2+c^2=m ∧ (b-2*a)%7=0 ∧ (c-3*a)%7=0 ∧ a%2=c%2

lemma mod3 {a b c m : ℤ} (hn : a^2+b^2+c^2=m) (hm : m%3=2) :
    (a-b-c)%3=0 ∨ (a-b+c)%3=0 ∨ ((a+b-c)%3=0 ∧ (a+b+c)%3=0) := by
  have modsq (x : ℤ) : x^2%3=(x%3)^2%3 := by rw [sq, Int.mul_emod, ← sq]
  rw [← hn, Int.add_emod, Int.add_emod (a^2), modsq, modsq, modsq] at hm
  have key (x : ℤ) : x^2%3 = 0 ∧ x%3=0 ∨ x^2%3 = 1 ∧ (x%3=1 ∨ x%3=2) := by
    rw [modsq]
    rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with e|e|e <;> rw [e] <;> decide
  rw [← modsq,← modsq,← modsq] at hm
  have := key a
  have := key b
  have := key c
  omega

lemma outside_odd {m a b c : ℤ} (h : Oriented m a b c) (hm : m%4=2) :
    a%2=1 ∧ b%2=0 ∧ c%2=1 := by
  have e (x : ℤ) : x^2%4=x%2 := by
    rw [sq, Int.mul_emod]
    rcases (show x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 by omega) with t|t|t|t <;> rw [t] <;> omega
  obtain ⟨hn,_,_,hp⟩ := h
  rw [← hn, Int.add_emod, Int.add_emod (a^2), e, e, e] at hm
  omega

set_option maxHeartbeats 1200000 in
lemma rot (m a b c : ℤ) (ho : Oriented m a b c) (h3 : m%3=2) (hm : m%4=2)
    (bad : ∀ x y z : ℤ, Oriented m x y z → x%4 ≠ z%4) :
    ∃ t u : ℤ, a+b-c=3*t ∧ a+b+c=3*u ∧
       Oriented m (a-2*t) (b-2*t) (c+2*t) ∧
       Oriented m (c-2*u) (b-2*u) (a-2*u) := by
  have h4 := bad _ _ _ ho
  obtain ⟨ha,_,_⟩ := outside_odd ho hm
  have hsum : (a+c)%4=0 := by have := ho.2.2.2; omega
  obtain ⟨hn,hb,hc,h2⟩ := ho
  obtain ⟨p,hp⟩ : (7:ℤ) ∣ b-2*a := by omega
  obtain ⟨q,hq⟩ : (7:ℤ) ∣ c-3*a := by omega
  rcases mod3 hn h3 with h|h|⟨h,h'⟩
  · obtain ⟨t,ht⟩ : (3:ℤ) ∣ a-b-c := by omega
    let d := -5*(p+q+a)-2*(t-a)
    have hd : t = a+7*d := by dsimp [d]; linarith only [hp,hq,ht]
    have hx : Oriented m (c+2*t) (-(b+2*t)) (-(a-2*t)) := by
      refine ⟨?_,?_,?_,by clear * - h2; omega⟩
      · linear_combination hn - 4*t*ht
      · exact Int.emod_eq_zero_of_dvd ⟨-2*a-p-2*q-6*d,by linarith only [hd,hp,hq]⟩
      · exact Int.emod_eq_zero_of_dvd ⟨-2*a-3*q-4*d,by linarith only [hd,hp,hq]⟩
    exact (bad _ _ _ hx (by clear * - hsum; omega)).elim
  · obtain ⟨t,ht⟩ : (3:ℤ) ∣ a-b+c := by omega
    let d := 5*(q-p-a)-2*(t-3*a)
    have hd : t = 3*a+7*d := by dsimp [d]; linarith only [hp,hq,ht]
    have hx : Oriented m (c-2*t) (b+2*t) (-(a-2*t)) := by
      refine ⟨?_,?_,?_,by clear * - h2; omega⟩
      · linear_combination hn - 4*t*ht
      · exact Int.emod_eq_zero_of_dvd ⟨2*a+p-2*q+6*d,by linarith only [hd,hp,hq]⟩
      · exact Int.emod_eq_zero_of_dvd ⟨2*a-3*q+8*d,by linarith only [hd,hp,hq]⟩
    exact (bad _ _ _ hx (by clear * - hsum; omega)).elim
  · obtain ⟨t,ht⟩ : (3:ℤ) ∣ a+b-c := by omega
    obtain ⟨u,hu⟩ : (3:ℤ) ∣ a+b+c := by omega
    let r := 5*(p-q)-2*t
    let s := 5*(p+q)-2*(u-2*a)
    have hr : t = 7*r := by dsimp [r]; linarith only [ht,hp,hq]
    have hs : u = 2*a+7*s := by dsimp [s]; linarith only [hu,hp,hq]
    refine ⟨t,u,ht,hu,⟨?_,?_,?_,by clear * - h2; omega⟩,⟨?_,?_,?_,by clear * - h2; omega⟩⟩
    · linear_combination hn - 4*t*ht
    · exact Int.emod_eq_zero_of_dvd ⟨p+2*r,by linarith only [hr,hp,hq]⟩
    · exact Int.emod_eq_zero_of_dvd ⟨q+8*r,by linarith only [hr,hp,hq]⟩
    · linear_combination hn - 4*u*hu
    · exact Int.emod_eq_zero_of_dvd ⟨p-2*q+2*s,by linarith only [hs,hp,hq]⟩
    · exact Int.emod_eq_zero_of_dvd ⟨-3*q+4*s,by linarith only [hs,hp,hq]⟩

-- Let L(a,b,c)=a+b-c. If every triple is bad, both transformations F,G
-- in rot are always available. The identity
-- L(v) = 9 (L(G(F(v))) - L(G(v)) - L(v))
-- then forces arbitrarily high 3-divisibility without iterating a matrix.
lemma descend {m : ℤ} (h3 : m%3=2) (h8 : m%8=2)
    (hv : ∃ a b c, Oriented m a b c) :
    ∃ a b c, Oriented m a b c ∧ a%4=c%4 := by
  by_contra! bad
  have h4 : m%4=2 := by omega
  have div (j : ℕ) : ∀ a b c, Oriented m a b c → (3:ℤ)^j ∣ a+b-c := by
    induction j with
    | zero => intros; rw [pow_zero]; exact one_dvd _
    | succ j ih =>
      intro a b c h
      obtain ⟨t,u,ht,hu,ft,gu⟩ := rot m a b c h h3 h4 bad
      obtain ⟨_,w,_,hw,_,gw⟩ := rot m _ _ _ ft h3 h4 bad
      obtain ⟨x,hx⟩ := ih _ _ _ h
      obtain ⟨y,hy⟩ := ih _ _ _ gu
      obtain ⟨z,hz⟩ := ih _ _ _ gw
      refine ⟨3*(z-y-x), ?_⟩
      rw [pow_succ]
      ring_nf at hx hy hz ⊢
      linarith only [ht,hu,hw,hx,hy,hz]
  have zero (a b c : ℤ) (h : Oriented m a b c) : a+b-c = 0 := by
    by_contra hn
    let j := (a+b-c).natAbs
    have hp := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr (div j a b c h))
    rw [Int.natAbs_pow] at hp
    exact (Nat.not_le_of_gt (lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_left (by decide : 2 ≤ (3:ℤ).natAbs) j))) hp
  obtain ⟨a,b,c,h⟩ := hv
  obtain ⟨_,u,_,hu,_,gu⟩ := rot m _ _ _ h h3 h4 bad
  have hl := zero _ _ _ h
  have hg := zero _ _ _ gu
  have hn := h.1
  rw [show b = 2*a by omega, show c = 3*a by omega] at hn
  have hm : m = 14*a^2 := by rw [← hn]; ring
  have ha := (outside_odd h h4).1
  have he : a^2%4=1 := by
    rw [sq, Int.mul_emod]
    rcases (show a%4=1 ∨ a%4=3 by omega) with e|e <;> rw [e] <;> decide
  omega

-- Centering about q(1,2,3) lets us select the sign that makes the
-- first component nonnegative. The other two have a wider safe range.
lemma centered (q x y z : ℤ) (h : x + 2*y + 3*z = 7*q) :
    (q-x)^2 + (2*q-y)^2 + (3*q-z)^2 = x^2 + y^2 + z^2 := by
  linear_combination -2*q*h

lemma evenShift (q n : ℤ) (hq : 0 ≤ q)
    (hm : ∃ a b c : ℤ, a^2+b^2+c^2 = 7*(n-14*q^2))
    (hn : 10*n ≤ (14*q)^2) :
    ∃ x y z w : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+2*y+3*z = 14*q ∧
      x^2+y^2+z^2+2*w^2 = n := by
  obtain ⟨a,b,c,he⟩ := hm
  obtain ⟨A,B,C,he',hB,hC,h2⟩ := orient (show (7:ℤ) ∣ a^2+b^2+c^2 from ⟨_,he⟩)
  obtain ⟨u,hu⟩ : (7:ℤ) ∣ 2*A-B := by omega
  obtain ⟨v,hv⟩ : (14:ℤ) ∣ C-3*A := by omega
  let x := q-2*u-3*v
  let y := 2*q+u
  let z := 3*q+v
  let w := A-u+3*v
  have hl : x+2*y+3*z = 14*q := by dsimp [x,y,z]; ring
  have hn' : x^2+y^2+z^2+2*w^2 = n := by
    have h := he'.trans he
    rw [show B = 2*A-7*u by omega, show C = 3*A+14*v by omega] at h
    dsimp [x,y,z,w]
    nlinarith only [h]
  have finish (X Y Z : ℤ) (hs : X+2*Y+3*Z=14*q)
      (ht : X^2+Y^2+Z^2+2*w^2=n) :
      0 ≤ Y ∧ 0 ≤ Z := by
    constructor
    · by_contra! hy
      have hm := mul_self_lt_mul_self (show 0 ≤ 14*q by omega) (show 14*q < X+3*Z by omega)
      nlinarith [sq_nonneg (3*X-Z), sq_nonneg Y, sq_nonneg w]
    · by_contra! hz
      have hm := mul_self_lt_mul_self (show 0 ≤ 14*q by omega) (show 14*q < X+2*Y by omega)
      nlinarith [sq_nonneg (2*X-Y), sq_nonneg Z, sq_nonneg w, sq_nonneg X, sq_nonneg Y]
  by_cases hx : 0 ≤ x
  · obtain ⟨hy,hz⟩ := finish x y z hl hn'
    exact ⟨x,y,z,w,hx,hy,hz,hl,hn'⟩
  have hr := centered (2*q) x y z (by omega)
  have hl' : (2*q-x) + 2*(2*(2*q)-y) + 3*(3*(2*q)-z) = 14*q := by omega
  have heq := congrArg (fun v => v+2*w^2) hr
  have hx' : 0 ≤ 2*q-x := by omega
  obtain ⟨hy,hz⟩ := finish _ _ _ hl' (heq.trans hn')
  exact ⟨_,_,_,_,hx',hy,hz,hl',heq.trans hn'⟩

lemma oddShift (j n : ℤ) (hj : 0 ≤ j) (hod : j%2=1)
    (hn : 10*n ≤ (7*j)^2)
    (m : ℤ) (hm : m=28*n-2*(7*j)^2) (h3 : m%3=2) (h8 : m%8=2)
    (hr : ∃ a b c : ℤ, a^2+b^2+c^2=m) :
    ∃ x y z w : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+2*y+3*z = 7*j ∧
      x^2+y^2+z^2+2*w^2 = n := by
  obtain ⟨a,b,c,e⟩ := hr
  have hd : (7:ℤ) ∣ a^2+b^2+c^2 := ⟨4*n-14*j^2, by rw [e,hm]; ring⟩
  obtain ⟨u,v,w,hv,hu⟩ := orient hd
  obtain ⟨A,B,C,ho,hac⟩ := descend h3 h8 ⟨u,v,w,hv.trans e,hu⟩
  obtain ⟨ha,hb,hc⟩ := outside_odd ho (by omega)
  obtain ⟨hN,hB,hC,h2⟩ := ho
  obtain ⟨y,hy⟩ : (14:ℤ) ∣ 14*j+2*A-B := by omega
  obtain ⟨z,hz⟩ : (28:ℤ) ∣ 42*j+C-3*A := by omega
  obtain ⟨w,hw⟩ : (28:ℤ) ∣ A+2*B+3*C := by omega
  let x := 7*j-2*y-3*z
  have hl : x+2*y+3*z=7*j := by dsimp [x]; ring
  have ht : x^2+y^2+z^2+2*w^2=n := by
    have hA : A = 2*w+7*j-6*z+2*y := by linarith only [hy,hz,hw]
    have hB' : B = 4*w+28*j-12*z-10*y := by linarith only [hy,hz,hw]
    have hC' : C = 6*w-21*j+10*z+6*y := by linarith only [hy,hz,hw]
    rw [hA,hB',hC',hm] at hN
    dsimp [x]
    nlinarith only [hN]
  have finish (X Y Z : ℤ) (hs : X+2*Y+3*Z=7*j)
      (ht : X^2+Y^2+Z^2+2*w^2=n) : 0 ≤ Y ∧ 0 ≤ Z := by
    constructor
    · by_contra! h
      have he := mul_self_lt_mul_self (show 0 ≤ 7*j by omega) (show 7*j < X+3*Z by omega)
      nlinarith only [he,hn,ht,sq_nonneg (3*X-Z),sq_nonneg Y,sq_nonneg w]
    · by_contra! h
      have he := mul_self_lt_mul_self (show 0 ≤ 7*j by omega) (show 7*j < X+2*Y by omega)
      nlinarith only [he,hn,ht,sq_nonneg (2*X-Y),sq_nonneg Z,sq_nonneg w,sq_nonneg X,sq_nonneg Y]
  by_cases hx : 0 ≤ x
  · obtain ⟨hy,hz⟩ := finish x y z hl ht
    exact ⟨x,y,z,w,hx,hy,hz,hl,ht⟩
  have hr := centered j x y z hl
  have hl' : (j-x)+2*(2*j-y)+3*(3*j-z)=7*j := by omega
  have heq := congrArg (fun v => v+2*w^2) hr
  obtain ⟨hy,hz⟩ := finish _ _ _ hl' (heq.trans ht)
  exact ⟨j-x,_,_,_,by omega,hy,hz,hl',heq.trans ht⟩

-- These are sufficient conditions for avoiding the three-square obstruction.
lemma allowed {N : ℕ} (h1 : N%8 ≠ 1) (h2 : N%32 ≠ 4) (h3 : N%16 ≠ 0) :
    ¬ ∃ i j : ℕ, 7*N = 4^i*(8*j+7) := by
  rintro ⟨i,j,h⟩
  rcases i with _ | _ | i
  · simp only [pow_zero, one_mul] at h
    omega
  · change 7*N = 4*(8*j+7) at h
    omega
  · have hv : 16 ∣ 7*N := by
      refine ⟨4^i * (8*j+7), ?_⟩
      rw [h,pow_succ,pow_succ]
      ring
    omega

lemma residue {n k : ℕ} (h1 : n%8 ≠ 1) (hk : 2744*k^4 ≤ n)
    (hp : n%4 ≠ 0 ∨ k%2 = if n%16 = 0 ∨ n%32 = 4 then 1 else 0) :
    ¬ ∃ i j : ℕ, 7*(n-2744*k^4) = 4^i*(8*j+7) := by
  have he : k^4%4 = k%2 := by
    rw [Nat.pow_mod]
    have : k%4 = 0 ∨ k%4 = 1 ∨ k%4 = 2 ∨ k%4 = 3 := by omega
    rcases this with e|e|e|e <;> rw [e] <;> omega
  apply allowed
  · omega
  · split_ifs at hp <;> omega
  · split_ifs at hp <;> omega

-- In the first five classes, two consecutive roots suffice. For multiples
-- of four, choose two of the same parity among four consecutive roots.
lemma window {n : ℕ} (h1 : n%8 ≠ 1)
    (hsize : 15818613944 ≤ n ∨ (910393344 ≤ n ∧ n%4 ≠ 0)) :
    ∃ i j : ℕ, i < j ∧
      ∀ k : ℕ, k = i ∨ k = j →
        2744*k^4 ≤ n ∧ 10*n ≤ 38416*k^4 ∧
        ¬ ∃ u v : ℕ, 7*(n-2744*k^4) = 4^u*(8*v+7) := by
  have ex : ∃ r : ℕ, n < 2744*(r+1)^4 :=
    ⟨n, by have := Nat.le_self_pow (by decide : 4 ≠ 0) (n+1); omega⟩
  let r := Nat.find ex
  have hi : n < 2744*(r+1)^4 := Nat.find_spec ex
  have hlo : 2744*r^4 ≤ n := by
    by_cases h : r = 0
    · simp [h]
    have hu := Nat.find_min ex (show r-1 < r by omega)
    rw [Nat.sub_add_cancel (by omega)] at hu
    omega
  have hi24 : 24 ≤ r := by
    by_contra! e
    have h := Nat.pow_le_pow_left (show r+1 ≤ 24 by omega) 4
    norm_num at h
    omega
  have cover (k : ℕ) (h : k ≤ r) (hr : 23*(r+1) ≤ 25*k)
      (hp : n%4 ≠ 0 ∨ k%2 = if n%16 = 0 ∨ n%32 = 4 then 1 else 0) :
      2744*k^4 ≤ n ∧ 10*n ≤ 38416*k^4 ∧
      ¬ ∃ u v : ℕ, 7*(n-2744*k^4) = 4^u*(8*v+7) := by
    have he : 2744*k^4 ≤ n := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 4)).trans hlo
    refine ⟨he, ?_, residue h1 he hp⟩
    have hc := Nat.pow_le_pow_left hr 4
    rw [mul_pow, mul_pow] at hc
    norm_num at hc
    omega
  by_cases h : n%4 ≠ 0
  · refine ⟨r-1,r,by omega,fun k e => cover k (by omega) (by omega) (.inl h)⟩
  have hi49 : 49 ≤ r := by
    by_contra! e
    have h' := Nat.pow_le_pow_left (show r+1 ≤ 49 by omega) 4
    norm_num at h'
    omega
  let d := if n%16 = 0 ∨ n%32 = 4 then 1 else 0
  have hd : d ≤ 1 := by unfold d; split <;> omega
  by_cases e : r%2 = d
  · exact ⟨r-2,r,by omega,fun k hk => cover k (by omega) (by omega) (.inr (show k%2 = d by omega))⟩
  · exact ⟨r-3,r-1,by omega,fun k hk => cover k (by omega) (by omega) (.inr (show k%2 = d by omega))⟩

end SevenShift
-- Counting lemmas from PR 225648, reductions/oeis-a275344.R1.lean.
namespace SquareLinearFourSquares

open OMA.S_oeis_a275344 (P a)

private theorem finite_representations (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply (((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset)
  rintro ⟨x, y, z, w⟩ ⟨_, hnorm⟩
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  change x ^ 2 + y ^ 2 + z ^ 2 + 2 * w ^ 2 = n at hnorm
  have hle (v : ℕ) : v ≤ v ^ 2 := by
    cases v with
    | zero => simp
    | succ v => nlinarith
  have hx := hle x
  have hy := hle y
  have hz := hle z
  have hw := hle w
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem two_ordered_representations {n : ℕ} {t u : ℕ × ℕ × ℕ × ℕ}
    (ht : P n t.1 t.2.1 t.2.2.1 t.2.2.2) (hu : P n u.1 u.2.1 u.2.2.1 u.2.2.2)
    (hne : t ≠ u) : 1 < a n :=
  (Set.one_lt_ncard (finite_representations n)).2 ⟨t, ht, u, hu, hne⟩

/-- Representations with different weighted sums count as distinct ordered tuples. -/
theorem two_weighted_sums {n r₁ r₂ : ℕ} (hne : r₁ ≠ r₂)
    (h₁ : ∃ x y z w : ℕ, P n x y z w ∧ x + 2 * y + 3 * z = r₁)
    (h₂ : ∃ x y z w : ℕ, P n x y z w ∧ x + 2 * y + 3 * z = r₂) : 1 < a n := by
  obtain ⟨x₁, y₁, z₁, w₁, hp₁, hs₁⟩ := h₁
  obtain ⟨x₂, y₂, z₂, w₂, hp₂, hs₂⟩ := h₂
  apply two_ordered_representations (t := (x₁, y₁, z₁, w₁)) (u := (x₂, y₂, z₂, w₂)) hp₁ hp₂
  intro h
  cases h
  exact hne (hs₁.symm.trans hs₂)
end SquareLinearFourSquares

namespace SevenShift
open OMA.S_oeis_a275344 (P a)

theorem two_on_seven_classes
    {n : ℕ} (h1 : n%8 ≠ 1)
    (hsize : 15818613944 ≤ n ∨ (910393344 ≤ n ∧ n%4 ≠ 0)) :
    1 < a n := by
  obtain ⟨i,j,hij,h⟩ := window h1 hsize
  have root (k : ℕ) (hk : k = i ∨ k = j) :
      ∃ x y z w : ℕ, P n x y z w ∧ x+2*y+3*z = (14*k)^2 := by
    obtain ⟨hl,hu,hs⟩ := h k hk
    obtain ⟨A,B,C,he⟩ := ThreeSquares.sum_three_sq_of_not _ hs
    rw [Int.natCast_mul, Int.ofNat_sub hl] at he
    push_cast at he
    let q : ℤ := 14*(k:ℤ)^2
    have heq : A^2+B^2+C^2 = 7*((n:ℤ)-14*q^2) := by
      rw [he]
      dsimp [q]
      ring
    have h10 : 10*(n:ℤ) ≤ (14*q)^2 := by
      rw [show (14*q)^2 = 38416*(k:ℤ)^4 by dsimp [q]; ring]
      exact_mod_cast hu
    obtain ⟨x,y,z,w,hx,hy,hz,hsum,hn⟩ :=
      evenShift q n (by unfold q; positivity) ⟨A,B,C,heq⟩ h10
    have hsum' : x.toNat + 2*y.toNat + 3*z.toNat = (14*k)^2 := by
      apply Int.ofNat_inj.mp
      push_cast
      rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy, Int.toNat_of_nonneg hz, hsum]
      dsimp [q]
      ring
    refine ⟨x.toNat,y.toNat,z.toNat,w.natAbs,⟨⟨14*k,hsum'.trans (pow_two _)⟩,?_⟩,hsum'⟩
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy,Int.toNat_of_nonneg hz,sq_abs]
    exact hn
  have hd := Nat.pow_lt_pow_left (show 14*i < 14*j by omega) (by decide : 2 ≠ 0)
  exact SquareLinearFourSquares.two_weighted_sums hd.ne (root i (.inl rfl)) (root j (.inr rfl))

end SevenShift

namespace SevenShift
open OMA.S_oeis_a275344 (P a)

lemma oddWindow {n : ℕ} (h1 : n%8=1) (h9 : n%24 ≠ 9)
    (hsize : 82283164544 ≤ n ∨ (5142697784 ≤ n ∧ n%3=1)) :
    ∃ i j : ℕ, i ≠ j ∧
      ∀ k : ℕ, k=i ∨ k=j → k%2=1 ∧ 343*k^4 ≤ 2*n ∧
        10*n ≤ (7*k)^4 ∧ (n%3=1 ∧ k%3≠0 ∨ n%3=2 ∧ k%3=0) := by
  have ex : ∃ r : ℕ, 2*n < 343*(r+1)^4 :=
    ⟨n, by have := Nat.le_self_pow (by decide : 4 ≠ 0) (n+1); omega⟩
  let r := Nat.find ex
  have hi : 2*n < 343*(r+1)^4 := Nat.find_spec ex
  have hlo : 343*r^4 ≤ 2*n := by
    by_cases h : r = 0
    · simp [h]
    have hu := Nat.find_min ex (show r-1 < r by omega)
    rw [Nat.sub_add_cancel (by omega)] at hu
    omega
  have h74 : 74 ≤ r := by
    by_contra! e
    have h := Nat.pow_le_pow_left (show r+1 ≤ 74 by omega) 4
    norm_num at h
    omega
  have hw (k : ℕ) (hk : k ≤ r) (hr : 137*(r+1) ≤ 149*k) :
      343*k^4 ≤ 2*n ∧ 10*n ≤ (7*k)^4 := by
    refine ⟨(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 4)).trans hlo,?_⟩
    have hc := Nat.pow_le_pow_left hr 4
    rw [mul_pow,mul_pow] at hc
    rw [mul_pow]
    norm_num at hc ⊢
    omega
  by_cases h : n%3=1
  · refine ⟨r-(r+5)%6,r-(r+1)%6,by omega,?_⟩
    intro k hk
    obtain ⟨hl,hu⟩ := hw k (by omega) (by omega)
    exact ⟨by omega,hl,hu,.inl ⟨h,by omega⟩⟩
  have h148 : 148 ≤ r := by
    by_contra! e
    have he := Nat.pow_le_pow_left (show r+1 ≤ 148 by omega) 4
    norm_num at he
    omega
  refine ⟨r-(r+3)%6,r-(r+3)%6-6,by omega,?_⟩
  intro k hk
  obtain ⟨hl,hu⟩ := hw k (by omega) (by omega)
  exact ⟨by omega,hl,hu,.inr ⟨by omega,by omega⟩⟩

lemma oddMod {n k : ℕ} (hn : n%8=1) (hk : k%2=1)
    (hr : n%3=1 ∧ k%3≠0 ∨ n%3=2 ∧ k%3=0) :
    (28*n-2*(7*k)^4 : ℤ)%3=2 ∧ (28*n-2*(7*k)^4 : ℤ)%8=2 ∧
      (7*(k:ℤ)^2)%2=1 := by
  have h4 : (k:ℤ)^4%4 = 1 := by
    have hi : k^4%4=1 := by
      rw [Nat.pow_mod]
      rcases (show k%4=1 ∨ k%4=3 by omega) with e|e <;> rw [e]
    exact_mod_cast hi
  have h3 : ((k:ℤ)^4%3=1 ∧ n%3=1) ∨ ((k:ℤ)^4%3=0 ∧ n%3=2) := by
    have hi : (k^4%3=1 ∧ n%3=1) ∨ (k^4%3=0 ∧ n%3=2) := by
      rw [Nat.pow_mod]
      rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with e|e|e <;> rw [e] <;> omega
    exact_mod_cast hi
  have h2 : (k:ℤ)^2%2=1 := by
    have hi : k^2%2=1 := by rw [Nat.pow_mod,hk]
    exact_mod_cast hi
  rw [mul_pow]
  norm_num
  omega

theorem two_odd_classes
    {n : ℕ} (h1 : n%8=1) (h9 : n%24≠9)
    (hsize : 82283164544 ≤ n ∨ (5142697784 ≤ n ∧ n%3=1)) :
    1 < a n := by
  obtain ⟨i,j,hij,h⟩ := oddWindow h1 h9 hsize
  have root (k : ℕ) (hk : k=i ∨ k=j) :
      ∃ x y z w : ℕ, P n x y z w ∧ x+2*y+3*z = (7*k)^2 := by
    obtain ⟨ho,hl,hu,hr⟩ := h k hk
    obtain ⟨h3,h8,h2⟩ := oddMod h1 ho hr
    let m := 28*n - 2*(7*k)^4
    have hle : 2*(7*k)^4 ≤ 28*n := by rw [mul_pow]; norm_num; omega
    have hm : (m:ℤ) = 28*n - 2*(7*k)^4 := by
      unfold m
      rw [Int.ofNat_sub hle]
      push_cast
      rfl
    have hn : ¬ ∃ i j : ℕ, m = 4^i*(8*j+7) := by
      have hm4 : m%4=2 := by omega
      rintro ⟨i,j,he⟩
      cases i with
      | zero => rw [pow_zero,one_mul] at he; omega
      | succ i =>
        have : 4 ∣ m := ⟨4^i*(8*j+7), by rw [he,pow_succ]; ring⟩
        omega
    rw [← hm] at h3 h8
    have he : (m:ℤ) = 28*n-2*(7*(7*(k:ℤ)^2))^2 := by rw [hm]; ring
    have h10 : 10*(n:ℤ) ≤ (7*(7*(k:ℤ)^2))^2 := by
      rw [show (7*(7*(k:ℤ)^2))^2=(7*(k:ℤ))^4 by ring]
      exact_mod_cast hu
    obtain ⟨x,y,z,w,hx,hy,hz,hsum,hnorm⟩ :=
      oddShift _ n (by positivity) h2 h10 m he h3 h8 (ThreeSquares.sum_three_sq_of_not m hn)
    have hs : x.toNat + 2*y.toNat + 3*z.toNat = (7*k)^2 := by
      apply Int.ofNat_inj.mp
      push_cast
      rw [Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy,Int.toNat_of_nonneg hz,hsum]
      ring
    refine ⟨x.toNat,y.toNat,z.toNat,w.natAbs,⟨⟨7*k,hs.trans (pow_two _)⟩,?_⟩,hs⟩
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy,Int.toNat_of_nonneg hz,sq_abs]
    exact hnorm
  have hd : (7*i)^2 ≠ (7*j)^2 :=
    (Nat.pow_left_strictMono (by decide : 2 ≠ 0)).injective.ne (by omega)
  exact SquareLinearFourSquares.two_weighted_sums hd (root i (.inl rfl)) (root j (.inr rfl))

theorem two_except_nine
    {n : ℕ} (h9 : n%24≠9) (hsize : 82283164544 ≤ n) : 1 < a n := by
  by_cases h : n%8=1
  · exact two_odd_classes h h9 (.inl hsize)
  · exact two_on_seven_classes h (.inl (by omega))

end SevenShift

-- Positivity and the odd-root norm from PR 225648.
namespace SquareLinearFourSquares
open OMA.S_oeis_a275344 (P a)
private theorem square_le_square_of_nonneg {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ 2 ≤ b ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ b + a by linarith)]

/-- A large weighted sum forces each of the first three coordinates of a signed
representation to be positive. -/
theorem nonnegative_representation {n s : ℕ} {X Y Z w : ℤ}
    (hsum : X + 2 * Y + 3 * Z = (s : ℤ) ^ 2)
    (hnorm : X ^ 2 + Y ^ 2 + Z ^ 2 + 2 * w ^ 2 = (n : ℤ))
    (hlarge : 13 * (n : ℤ) < (s : ℤ) ^ 4) :
    ∃ x y z' w' : ℕ, P n x y z' w' ∧ x + 2 * y + 3 * z' = s ^ 2 := by
  have hX : 0 < X := by
    by_contra! hX
    have hle : (s : ℤ) ^ 2 ≤ 2 * Y + 3 * Z := by linarith
    have hsq := square_le_square_of_nonneg (sq_nonneg (s : ℤ)) hle
    nlinarith only [hsq, sq_nonneg (3 * Y - 2 * Z), sq_nonneg X, sq_nonneg w, hnorm, hlarge]
  have hY : 0 < Y := by
    by_contra! hY
    have hle : (s : ℤ) ^ 2 ≤ X + 3 * Z := by linarith
    have hsq := square_le_square_of_nonneg (sq_nonneg (s : ℤ)) hle
    nlinarith only [hsq, sq_nonneg (3 * X - Z), sq_nonneg X, sq_nonneg Y, sq_nonneg Z,
      sq_nonneg w, hnorm, hlarge]
  have hZ : 0 < Z := by
    by_contra! hZ
    have hle : (s : ℤ) ^ 2 ≤ X + 2 * Y := by linarith
    have hsq := square_le_square_of_nonneg (sq_nonneg (s : ℤ)) hle
    nlinarith only [hsq, sq_nonneg (2 * X - Y), sq_nonneg X, sq_nonneg Y, sq_nonneg Z,
      sq_nonneg w, hnorm, hlarge]
  have cast_X : (X.toNat : ℤ) = X := Int.toNat_of_nonneg hX.le
  have cast_Y : (Y.toNat : ℤ) = Y := Int.toNat_of_nonneg hY.le
  have cast_Z : (Z.toNat : ℤ) = Z := Int.toNat_of_nonneg hZ.le
  have cast_w : ((|w|.toNat : ℕ) : ℤ) = |w| := Int.toNat_of_nonneg (abs_nonneg w)
  have hsum_nat : X.toNat + 2 * Y.toNat + 3 * Z.toNat = s ^ 2 := by
    exact_mod_cast (show (X.toNat : ℤ) + 2 * (Y.toNat : ℤ) + 3 * (Z.toNat : ℤ) =
      (s : ℤ) ^ 2 by rw [cast_X, cast_Y, cast_Z, hsum])
  have hnorm_nat : X.toNat ^ 2 + Y.toNat ^ 2 + Z.toNat ^ 2 + 2 * |w|.toNat ^ 2 = n := by
    exact_mod_cast (show (X.toNat : ℤ) ^ 2 + (Y.toNat : ℤ) ^ 2 + (Z.toNat : ℤ) ^ 2 +
      2 * ((|w|.toNat : ℕ) : ℤ) ^ 2 = (n : ℤ) by
        rw [cast_X, cast_Y, cast_Z, cast_w, sq_abs, hnorm])
  refine ⟨X.toNat, Y.toNat, Z.toNat, |w|.toNat, ⟨?_, hnorm_nat⟩, hsum_nat⟩
  exact ⟨s, by rw [hsum_nat, pow_two]⟩

end SquareLinearFourSquares
namespace SquareLinearFourSquares

/-- At an odd square root the ternary norm is 2 modulo 4, so no excluded
Gauss–Legendre square class can occur. -/
theorem exists_ternary_for_odd_root {n s : ℕ} (hs : s % 2 = 1) (hbound : s ^ 4 ≤ 14 * n) :
    ∃ A B C : ℤ, A ^ 2 + B ^ 2 + C ^ 2 = 28 * (n : ℤ) - 2 * (s : ℤ) ^ 4 := by
  let K := 28 * n - 2 * s ^ 4
  have hle : 2 * s ^ 4 ≤ 28 * n := by omega
  have hsum : K + 2 * s ^ 4 = 28 * n := Nat.sub_add_cancel hle
  have hk : K % 4 = 2 := by
    obtain ⟨q, hq⟩ : ∃ q : ℕ, s = 2 * q + 1 := ⟨s / 2, by omega⟩
    have hmod : 2 * s ^ 4 = 4 * (8 * q ^ 4 + 16 * q ^ 3 + 12 * q ^ 2 + 4 * q) + 2 := by
      rw [hq]
      ring
    omega
  have hclass : ¬ ∃ a b : ℕ, K = 4 ^ a * (8 * b + 7) := by
    rintro ⟨a, b, ha⟩
    cases a with
    | zero => simp at ha; omega
    | succ a =>
      have hdvd : 4 ∣ K := ⟨4 ^ a * (8 * b + 7), by rw [ha]; ring⟩
      omega
  obtain ⟨A, B, C, h⟩ := ThreeSquares.sum_three_sq_of_not K hclass
  have hi : (K : ℤ) + 2 * (s : ℤ) ^ 4 = 28 * (n : ℤ) := by exact_mod_cast hsum
  exact ⟨A, B, C, by linarith⟩

end SquareLinearFourSquares

namespace Solid
open OMA.S_oeis_a275344 (P a)
open SquareLinearFourSquares

def Sol (n s : ℕ) : Prop :=
  ∃ x y z w : ℕ, P n x y z w ∧ x+2*y+3*z = s^2

lemma two {n s t : ℕ} (h : s ≠ t) (hs : Sol n s) (ht : Sol n t) : 1 < a n := by
  have he : s^2 ≠ t^2 := by
    rcases lt_or_gt_of_ne h with h|h
    · exact (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).ne
    · exact (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).ne'
  exact two_weighted_sums he hs ht

lemma square_unit {s : ℕ} (h7 : s%7 ≠ 0) : (s:ℤ)^2 % 7 ≠ 0 := by
  rw [sq,Int.mul_emod]
  rcases (show (s:ℤ)%7=1 ∨ (s:ℤ)%7=2 ∨ (s:ℤ)%7=3 ∨ (s:ℤ)%7=4 ∨
      (s:ℤ)%7=5 ∨ (s:ℤ)%7=6 by omega) with e|e|e|e|e|e <;> rw [e] <;> decide

lemma odd {n s : ℕ} (hn : n%8 = 1) (hs : s%2 = 1) (h7 : s%7 ≠ 0)
    (h3 : (n+s^4)%3 ≠ 1) (hl : 13*n < s^4) (hu : s^4 ≤ 14*n) : Sol n s := by
  obtain ⟨x,y,z,he⟩ := exists_ternary_for_odd_root hs hu
  have hp : (s:ℤ)^2 % 2 = 1 := by
    rw [sq, Int.mul_emod, show (s:ℤ)%2=1 by omega]; decide
  have he4 : ((s:ℤ)^2)^2 = (s:ℤ)^4 := by ring
  have hm8 : (28*(n:ℤ)-2*((s:ℤ)^2)^2)%8=2 := by
    have hx : ((s:ℤ)^2)^2%4 = 1 := by
      rw [sq ((s:ℤ)^2), Int.mul_emod]
      rcases (show (s:ℤ)^2%4=1 ∨ (s:ℤ)^2%4=3 by omega) with e|e <;> rw [e] <;> decide
    omega
  have hm3 : (28*(n:ℤ)-2*((s:ℤ)^2)^2)%3 ≠ 1 := by
    have : ((n:ℤ)+(s:ℤ)^4)%3 ≠ 1 := by exact_mod_cast h3
    rw [he4]; omega
  obtain ⟨X,Y,Z,W,hx,hy⟩ := odd_unit hp (square_unit h7) hm8 hm3 (x:=x) (y:=y) (z:=z)
    (by rw [he4]; exact he)
  exact nonnegative_representation hx hy (by exact_mod_cast hl)

-- Every block of eighteen integers contains three terms congruent to
-- three modulo six. At most one of those is a multiple of seven.
lemma pair (b : ℕ) : ∃ i j : ℕ, i < j ∧
    ∀ k : ℕ, k=i ∨ k=j → b ≤ k ∧ k < b+18 ∧ k%6=3 ∧ k%7≠0 := by
  let x := b + (9-b%6)%6
  have hx : b ≤ x ∧ x < b+6 ∧ x%6=3 := by unfold x; omega
  by_cases h : x%7=0
  · exact ⟨x+6,x+12,by omega,by rintro k (rfl|rfl) <;> omega⟩
  by_cases h' : (x+6)%7=0
  · exact ⟨x,x+12,by omega,by rintro k (rfl|rfl) <;> omega⟩
  exact ⟨x,x+6,by omega,by rintro k (rfl|rfl) <;> omega⟩

theorem nine_large (n : ℕ) (hr : n%24=9) (hn : 82283164544 ≤ n) : 1 < a n := by
  have ex : ∃ b : ℕ, 14*n < (b+18)^4 :=
    ⟨14*n, by have := Nat.le_self_pow (by decide : 4 ≠ 0) (14*n+18); omega⟩
  let b := Nat.find ex
  have hi : 14*n < (b+18)^4 := Nat.find_spec ex
  have hb : 1019 ≤ b := by
    by_contra! h
    have hle := Nat.pow_le_pow_left (show b+18 ≤ 1036 by omega) 4
    norm_num at hle
    omega
  have hu : (b+17)^4 ≤ 14*n := by
    have hle := Nat.find_min ex (show b-1 < b by omega)
    rw [show b-1+18=b+17 by omega] at hle
    exact le_of_not_gt hle
  have hl : 13*n < b^4 := by
    let x := b-1019
    have he : 14*b^4 = 13*(b+18)^4 + 61269608401 + 1264834148*x +
        3343542*x^2 + 3140*x^3 + x^4 := by
      rw [show b=x+1019 by omega]
      ring
    omega
  obtain ⟨i,j,hij,hw⟩ := pair b
  have get (k : ℕ) (hk : k=i ∨ k=j) : Sol n k := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hw k hk
    apply odd (by omega) (by omega) h₄
    · rw [Nat.add_mod,Nat.pow_mod,show n%3=0 by omega,show k%3=0 by omega]; decide
    · exact lt_of_lt_of_le hl (Nat.pow_le_pow_left h₁ 4)
    · exact (Nat.pow_le_pow_left (show k ≤ b+17 by omega) 4).trans hu
  exact two hij.ne (get i (.inl rfl)) (get j (.inr rfl))

theorem large {n : ℕ} (hn : 82283164544 ≤ n) : 1 < a n := by
  by_cases h : n%24=9
  · exact nine_large n h hn
  · exact SevenShift.two_except_nine h hn

end Solid

namespace Solid
open OMA.S_oeis_a275344 (P a)
open SquareLinearFourSquares

lemma even_norm {n k : ℕ} (h : n%8 ≠ 1)
    (hp : n%4 ≠ 0 ∨ k%2 = if n%16 = 0 ∨ n%32 = 4 then 1 else 0)
    (hu : (2*k)^4 ≤ 14*n) :
    ∃ x y z : ℤ, x^2+y^2+z^2=7*(n:ℤ)-8*(k:ℤ)^4 := by
  let N := 7*n-8*k^4
  have hle : 8*k^4 ≤ 7*n := by rw [mul_pow] at hu; norm_num at hu; omega
  have he : k^4%4 = k%2 := by
    rw [Nat.pow_mod]
    rcases (show k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with e|e|e|e <;> rw [e] <;> omega
  have hN : N%8≠7 ∧ N%32≠28 ∧ N%16≠0 := by
    dsimp [N]
    split_ifs at hp <;> omega
  have hh : ¬ ∃ i j : ℕ, N=4^i*(8*j+7) := by
    rintro ⟨i,j,e⟩
    rcases i with _ | _ | i
    · simp only [pow_zero, one_mul] at e; omega
    · change N = 4*(8*j+7) at e; omega
    · have hv : 16 ∣ N := by
        refine ⟨4^i*(8*j+7), ?_⟩
        rw [e,pow_succ,pow_succ]
        ring
      omega
  obtain ⟨x,y,z,hx⟩ := ThreeSquares.sum_three_sq_of_not _ hh
  refine ⟨x,y,z,?_⟩
  rw [hx, show N = 7*n-8*k^4 from rfl, Int.ofNat_sub hle]
  push_cast
  rfl

lemma even {n s : ℕ} (h : n%8 ≠ 1) (hs : s%2=0)
    (hp : n%4 ≠ 0 ∨ (s/2)%2 = if n%16 = 0 ∨ n%32 = 4 then 1 else 0)
    (hl : (s%7=0 ∧ 10*n ≤ s^4) ∨ (s%7≠0 ∧ 13*n < s^4))
    (hu : s^4 ≤ 14*n) : Sol n s := by
  let k := s/2
  have sk : s = 2*k := by omega
  obtain ⟨A,B,C,he⟩ := even_norm (k:=k) h hp (by rw [← sk]; exact hu)
  rcases hl with ⟨h7,h10⟩ | ⟨h7,h13⟩
  · obtain ⟨i,hi⟩ : 7 ∣ k := by omega
    have si : s=14*i := by omega
    let q : ℤ := 14*(i:ℤ)^2
    have heq : A^2+B^2+C^2 = 7*((n:ℤ)-14*q^2) := by
      rw [he,hi]
      push_cast
      dsimp [q]; ring
    have hq : 14*q=(s:ℤ)^2 := by rw [si]; push_cast; dsimp [q]; ring
    have ht : 10*(n:ℤ) ≤ (14*q)^2 := by
      rw [hq,← pow_mul]
      exact_mod_cast h10
    obtain ⟨x,y,z,w,hx,hy,hz,hsum,hn⟩ :=
      SevenShift.evenShift q n (by unfold q; positivity) ⟨A,B,C,heq⟩ ht
    have hsum' : x.toNat+2*y.toNat+3*z.toNat = s^2 := by
      apply Int.ofNat_inj.mp
      push_cast
      rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy, Int.toNat_of_nonneg hz,hsum,hq]
    refine ⟨x.toNat,y.toNat,z.toNat,w.natAbs,⟨⟨s,hsum'.trans (pow_two _)⟩,?_⟩,hsum'⟩
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy,Int.toNat_of_nonneg hz,sq_abs]
    exact hn
  · have hr : (s:ℤ)^2%2=0 := by rw [sq,Int.mul_emod,show (s:ℤ)%2=0 by omega];decide
    have hn : SquareLinearFourSquares.norm (2*A,2*B,2*C) = 28*(n:ℤ)-2*((s:ℤ)^2)^2 := by
      rw [sk]; push_cast; unfold SquareLinearFourSquares.norm
      linear_combination 4*he
    obtain ⟨x,y,z,w,hx,hy⟩ := even_unit hr (square_unit h7) hn
    exact nonnegative_representation hx hy (by exact_mod_cast h13)

end Solid

-- Finite certificates. The stride is s, the prescribed square is k².
-- Each mask stores binary values in one residue class modulo 5s.
-- A short list of residues suffices. The omitted bits are never used.
-- Explicit branches let repeated searches share the same calculations.
namespace Paint

def band (f : Nat → Nat) (n : Nat) : Nat := Nat.rec 0 (fun i b => b ||| f i) n

def block (n : Nat) := (1 <<< n) - (1:Nat)

def twice (f : Nat → Nat) (n : Nat) : Nat × Nat :=
  Nat.rec (0,0) (fun i q => (q.1 ||| f i, q.2 ||| (q.1 &&& f i))) n

def dp (s : Nat) := if s==1 then 5 else if s==4 then 10 else 60
def wp (s : Nat) := if s==1 then 1 else if s==4 then 2 else 6
def skip (s : Nat) := if s==24 then 2 else 1

def tile (s u v r t : Nat) : Nat :=
  let m := 5*s
  let w := band (fun i =>
    let b := wp s*i+t
    1 <<< (10*b*b/m)) v
  let p := 10*t*t%m
  band (fun i =>
    let a := dp s*i+r
    w <<< ((p+a*a)/m)) u

def masks (s u v a : Nat) : Nat :=
  band (fun i =>
    let r := skip s * i
    band (fun j =>
      let t := skip s * j
      if (r*r+10*t*t)%(5*s) == a then tile s u v r t
      else 0) (wp s / skip s)) (dp s / skip s)

def select1 (u v a : Nat) : Nat :=
  if a == 0 then masks 1 u v 0 else
  if a == 1 then masks 1 u v 1 else
  if a == 4 then masks 1 u v 4 else
  0

def select4 (u v a : Nat) : Nat :=
  if a == 0 then masks 4 u v 0 else
  if a == 1 then masks 4 u v 1 else
  if a == 4 then masks 4 u v 4 else
  if a == 5 then masks 4 u v 5 else
  if a == 6 then masks 4 u v 6 else
  if a == 9 then masks 4 u v 9 else
  if a == 10 then masks 4 u v 10 else
  if a == 11 then masks 4 u v 11 else
  if a == 14 then masks 4 u v 14 else
  if a == 15 then masks 4 u v 15 else
  if a == 16 then masks 4 u v 16 else
  if a == 19 then masks 4 u v 19 else
  0

def select24 (u v a : Nat) : Nat :=
  if a == 4 then masks 24 u v 4 else
  if a == 16 then masks 24 u v 16 else
  if a == 44 then masks 24 u v 44 else
  if a == 56 then masks 24 u v 56 else
  if a == 64 then masks 24 u v 64 else
  if a == 76 then masks 24 u v 76 else
  if a == 104 then masks 24 u v 104 else
  if a == 116 then masks 24 u v 116 else
  0

def bins (s u v a : Nat) : Nat :=
  if s == 1 then select1 u v a else if s == 4 then select4 u v a else select24 u v a

def guess (x : Nat) : Nat :=
  Nat.rec 1000000 (fun _ y => (y+x/y)/2) 10

def row (s u v n b z : Nat) : Nat :=
  let t := b-3*z
  let p := t*t+5*z*z
  if Nat.ble (3*z) b && Nat.ble (2*(dp s*u-1)) t && Nat.ble p (5*n) then
    let delta := 5*n-p
    bins s u v (delta % (5*s)) >>> (delta/(5*s))
  else 0

def rootMask (s u v n j k : Nat) : Nat :=
  let b := k*k
  let z := (3*b+13-guess (70*n-5*b*b))/14
  band (fun i => row s u v n b (z+i)) j

def chunk (s u v n j k num step auto : Nat) :=
  let f := fun i => rootMask s u v n j (k+step*i)
  if auto == 0 then (twice f num).2 else band f num

def ok (s u v n j k num step auto width count : Nat) : Bool :=
  Nat.rec true (fun i r =>
    let a := chunk s u v (n+s*(i*width)) j k num step auto
    r && ((a &&& block width) == block width)) count

theorem hit {f : ℕ → ℕ} {n j : ℕ} (h : (band f n).testBit j = true) :
    ∃ i < n, (f i).testBit j = true := by
  induction n with
  | zero => simp [band] at h
  | succ n ih =>
    change (band f n ||| f n).testBit j = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨i,hi,e⟩ := ih h
      exact ⟨i,by omega,e⟩
    · exact ⟨n,by omega,h⟩

theorem moved {s d i : ℕ} (h : (s <<< d).testBit i = true) :
    d ≤ i ∧ s.testBit (i-d) = true := by
  simpa only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] using h

theorem singleton_hit {i j : ℕ} (h : ((1:ℕ) <<< i).testBit j = true) : i = j := by
  obtain ⟨h1,h2⟩ := moved h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h2
  omega

theorem twice_fst (f : ℕ → ℕ) (n : ℕ) : (twice f n).1 = band f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (twice f n).1 ||| f n = band f n ||| f n
    rw [ih]

theorem twice_hit {f : ℕ → ℕ} {n j : ℕ} (h : (twice f n).2.testBit j = true) :
    ∃ a b, a < b ∧ b < n ∧ (f a).testBit j = true ∧ (f b).testBit j = true := by
  induction n with
  | zero => simp [twice] at h
  | succ n ih =>
    change ((twice f n).2 ||| ((twice f n).1 &&& f n)).testBit j = true at h
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,twice_fst] at h
    rcases h with h|⟨h1,h2⟩
    · obtain ⟨a,b,h1,h2,h3,h4⟩ := ih h
      exact ⟨a,b,h1,by omega,h3,h4⟩
    · obtain ⟨a,ha,e⟩ := hit h1
      exact ⟨a,n,ha,by omega,e,h2⟩

def Stride (s : ℕ) := s=1 ∨ s=4 ∨ s=24

lemma dmod {s : ℕ} (hs : Stride s) (i r : ℕ) :
    (dp s*i+r)*(dp s*i+r) % (5*s) = r*r % (5*s) := by
  rcases hs with rfl|rfl|rfl
  · change (5*i+r)*(5*i+r) % 5 = r*r % 5
    rw [show (5*i+r)*(5*i+r) = 5*(5*i*i+2*i*r)+r*r by ring]; omega
  · change (10*i+r)*(10*i+r) % 20 = r*r % 20
    rw [show (10*i+r)*(10*i+r) = 20*(5*i*i+i*r)+r*r by ring]; omega
  · change (60*i+r)*(60*i+r) % 120 = r*r % 120
    rw [show (60*i+r)*(60*i+r) = 120*(30*i*i+i*r)+r*r by ring]; omega

lemma wmod {s : ℕ} (hs : Stride s) (i t : ℕ) :
    10*(wp s*i+t)*(wp s*i+t) % (5*s) = 10*t*t % (5*s) := by
  rcases hs with rfl|rfl|rfl
  · change 10*(1*i+t)*(1*i+t) % 5 = 10*t*t % 5
    simp only [mul_assoc]; omega
  · change 10*(2*i+t)*(2*i+t) % 20 = 10*t*t % 20
    rw [show 10*(2*i+t)*(2*i+t) = 20*(2*i*i+2*i*t)+10*t*t by ring]; omega
  · change 10*(6*i+t)*(6*i+t) % 120 = 10*t*t % 120
    rw [show 10*(6*i+t)*(6*i+t) = 120*(3*i*i+i*t)+10*t*t by ring]; omega

def Available (s u j a : ℕ) :=
  ∃ d w : ℕ, d < dp s*u ∧ d^2+10*w^2=5*s*j+a

theorem tile_hit {s u v r t j : ℕ} (hs : Stride s) (hr : r < dp s)
    (h : (tile s u v r t).testBit j = true) :
    Available s u j ((r*r+10*t*t)%(5*s)) := by
  obtain ⟨i,hi,h⟩ := hit h
  obtain ⟨hle,h⟩ := moved h
  obtain ⟨l,_,h⟩ := hit h
  let d := dp s*i+r
  let w := wp s*l+t
  let m := 5*s
  let p := 10*t*t%m
  have hw : 10*w*w/m = j - (p+d*d)/m := singleton_hit h
  change (p+d*d)/m ≤ j at hle
  have hj : j = (p+d*d)/m + (10*w*w)/m := by omega
  have hd : d < dp s*u := by
    have hl := Nat.mul_le_mul_left (dp s) hi
    rw [Nat.mul_succ] at hl
    unfold d; omega
  have hm : (p+d*d)%m = (r*r+10*t*t)%m := by
    rw [Nat.add_comm, Nat.add_mod, show d*d%m=r*r%m from dmod hs i r,
      Nat.add_mod (r*r), show p%m=10*t*t%m from Nat.mod_mod _ _]
  have he : 10*w*w = p + m*(10*w*w/m) := by
    have He := Nat.mod_add_div (10*w*w) m
    rw [show 10*w*w%m=p from wmod hs l t] at He
    exact He.symm
  refine ⟨d,w,hd,?_⟩
  change d^2+10*w^2=m*j+(r*r+10*t*t)%m
  rw [← hm,hj,sq d,sq w,← mul_assoc,mul_add m]
  have := Nat.mod_add_div (p+d*d) m
  omega

theorem masks_hit {s u v a j : ℕ} (hs : Stride s)
    (h : (masks s u v a).testBit j = true) : Available s u j a := by
  obtain ⟨i,hi,h⟩ := hit h
  obtain ⟨l,_,h⟩ := hit h
  have hi' : skip s * i < dp s := by
    rcases hs with rfl|rfl|rfl <;> norm_num [skip,dp] at * <;> omega
  simp only [beq_iff_eq] at h
  split at h
  next hq => rw [← hq]; exact tile_hit hs hi' h
  next => simp at h

set_option maxHeartbeats 2000000 in
theorem bins_hit {s u v a j : ℕ} (hs : Stride s)
    (h : (bins s u v a).testBit j = true) : Available s u j a := by
  apply masks_hit (v:=v) hs
  rcases hs with rfl|rfl|rfl <;> norm_num [bins] at h
  all_goals simp only [select1,select4,select24,beq_iff_eq] at h
  all_goals
    repeat' first | (subst a; exact h) | split at h | solve | simp at h

-- Complete the square on the line x+2y=t. The sign of the square
-- root d can be selected modulo five, since (2d)^2 ≡ t^2 there.
theorem to_sol {t z d w n k : ℕ}
    (ht : t+3*z = k*k) (hd : 2*d ≤ t)
    (hn : t*t+5*z*z+(d^2+10*w^2) = 5*n) : Solid.Sol n k := by
  have tab : ∀ x y : ZMod 5, x*x+y^2=0 → x+2*y=0 ∨ x-2*y=0 := by decide +kernel
  have E : (t:ℤ)*t+5*z*z+((d:ℤ)^2+10*(w:ℤ)^2)=5*n := by exact_mod_cast hn
  have hm := congrArg (fun a : ℤ => (a : ZMod 5)) E
  have h5 : (5 : ZMod 5) = 0 := by decide
  have h10 : (10 : ZMod 5) = 0 := by decide
  push_cast at hm
  simp only [h5,h10,zero_mul,add_zero] at hm
  have sex : ∃ e : ℤ, e^2=(d:ℤ)^2 ∧ -(d:ℤ) ≤ e ∧ e ≤ d ∧ (5:ℤ) ∣ (t:ℤ)+2*e := by
    rcases tab _ _ hm with h|h
    · refine ⟨d,rfl,by omega,by omega,(ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp ?_⟩
      push_cast; exact h
    · refine ⟨-(d:ℤ),by ring,by omega,by omega,(ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp ?_⟩
      push_cast; simpa only [mul_neg,← sub_eq_add_neg] using h
  obtain ⟨e,he,hl,hu,x,hx⟩ := sex
  obtain ⟨y,hy⟩ : (5:ℤ) ∣ 2*(t:ℤ)-e := by omega
  have xp : 0 ≤ x := by omega
  have yp : 0 ≤ y := by omega
  have h0 : x+2*y=t := by omega
  have hxy : x^2+y^2+(z:ℤ)^2+2*(w:ℤ)^2=n := by
    rw [← h0, ← he,show e=2*x-y by omega] at E
    nlinarith only [E]
  have hsum : x.toNat+2*y.toNat+3*z=k^2 := by rw [sq]; omega
  refine ⟨x.toNat,y.toNat,z,w,⟨⟨k,hsum.trans (pow_two k)⟩,?_⟩,hsum⟩
  apply Int.ofNat_inj.mp
  push_cast
  rw [Int.toNat_of_nonneg xp,Int.toNat_of_nonneg yp]
  exact hxy

lemma row_hit {s u v n k z i : ℕ} (hs : Stride s)
    (h : (row s u v n (k*k) z).testBit i = true) : Solid.Sol (n+s*i) k := by
  let t := k*k-3*z
  let p := t*t+5*z*z
  simp only [row,Bool.and_eq_true,Nat.ble_eq] at h
  split at h
  next hp =>
    obtain ⟨⟨h1,h2⟩,h3⟩ := hp
    rw [Nat.testBit_shiftRight] at h
    obtain ⟨d,w,hd,he⟩ := bins_hit hs h
    change d^2+10*w^2 = 5*s*((5*n-p)/(5*s)+i)+(5*n-p)%(5*s) at he
    change 2*(dp s*u-1) ≤ t at h2
    change p ≤ 5*n at h3
    apply to_sol (d:=d) (w:=w) (z:=z) (t:=t) (by omega) (by omega)
    rw [he,mul_add (5*s),mul_add 5 n,← mul_assoc 5 s i]
    have := Nat.mod_add_div (5*n-p) (5*s)
    unfold p at *
    omega
  next => simp at h

lemma rootMask_hit {s u v n j k i : ℕ} (hs : Stride s)
    (h : (rootMask s u v n j k).testBit i = true) : Solid.Sol (n+s*i) k := by
  obtain ⟨_,_,he⟩ := hit h
  exact row_hit hs he

open OMA.S_oeis_a275344 (a)

lemma chunk_hit {s u v n j k num step auto i : ℕ} (hs : Stride s)
    (hp : 0 < step)
    (ha : auto ≠ 0 → k+step*(num-1) < auto ∧ Solid.Sol (n+s*i) auto)
    (h : (chunk s u v n j k num step auto).testBit i = true) : 1 < a (n+s*i) := by
  simp only [chunk,beq_iff_eq] at h
  split at h
  next =>
    obtain ⟨b,c,hbc,_,hb,hc⟩ := twice_hit h
    have hlt := Nat.mul_lt_mul_of_pos_left hbc hp
    exact Solid.two (s:=k+step*b) (t:=k+step*c) (by omega) (rootMask_hit hs hb) (rootMask_hit hs hc)
  next h0 =>
    obtain ⟨b,hb,he⟩ := hit h
    obtain ⟨hk,hu⟩ := ha h0
    have hle := Nat.mul_le_mul_left step (show b ≤ num-1 by omega)
    exact Solid.two (s:=k+step*b) (by omega) (rootMask_hit hs he) hu

lemma ok_at {s u v n j k num step auto width count t : ℕ}
    (h : ok s u v n j k num step auto width count = true) (ht : t < count) :
    chunk s u v (n+s*(t*width)) j k num step auto &&& block width = block width := by
  induction count with
  | zero => omega
  | succ q ih =>
    change (ok s u v n j k num step auto width q &&
      ((chunk s u v (n+s*(q*width)) j k num step auto &&& block width) == block width)) = true at h
    rw [Bool.and_eq_true,beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · exact ih h.1 hlt
    · exact h.2

theorem ok_hit {s u v n j k num step auto width count d : ℕ}
    (hs : Stride s) (hp : 0 < step)
    (h : ok s u v n j k num step auto width count = true) (hd : d < count*width)
    (ha : auto ≠ 0 → k+step*(num-1)<auto ∧ Solid.Sol (n+s*d) auto) :
    1 < a (n+s*d) := by
  have hw : 0 < width := Nat.pos_of_mul_pos_left (Nat.zero_le d |>.trans_lt hd)
  have ht : d/width < count := (Nat.div_lt_iff_lt_mul hw).mpr hd
  have hi := Nat.mod_lt d hw
  have h1 := congrArg (fun x : ℕ => x.testBit (d%width)) (ok_at h ht)
  have hb : (block width).testBit (d%width) = true := by
    rw [block,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hi
  rw [Nat.testBit_and,hb,Bool.and_true] at h1
  have e : n+s*(d/width*width)+s*(d%width)=n+s*d := by
    rw [add_assoc,← mul_add,Nat.div_add_mod']
  rw [← e] at ha ⊢
  exact chunk_hit hs hp ha h1

end Paint

namespace Paint

-- Index k and z together so two representations can count even if
-- the square roots agree. Each row searches y and shifts the w mask.
def smallMask (i : Nat) : Nat :=
  let z := i%128
  let k := i/128
  let t := k*k
  if Nat.ble (3*z) t then
    band (fun y =>
      let x := t-3*z-2*y
      let p := x*x+y*y+z*z
      if Nat.ble p 16383 then
        band (fun w => 1 <<< (2*w*w)) 91 <<< p
      else 0) ((t-3*z)/2+1)
  else 0

def excMask : Nat :=
  (1 <<< 0) ||| (1 <<< 1) ||| (1 <<< 3) ||| (1 <<< 5) ||| (1 <<< 7) ||| (1 <<< 14) |||
  (1 <<< 15) ||| (1 <<< 16) ||| (1 <<< 25) ||| (1 <<< 30) ||| (1 <<< 33) |||
  (1 <<< 84) ||| (1 <<< 169) ||| (1 <<< 225)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem smallProof :
    ((twice smallMask 2816).1 &&& block 16384) = block 16384 ∧
    (((twice smallMask 2816).2 ||| excMask) &&& block 16384) = block 16384 := by
  decide +kernel

open OMA.S_oeis_a275344 (P a)
open SquareLinearFourSquares (finite_representations)

def exc : Finset ℕ := {0,1,3,5,7,14,15,16,25,30,33,84,169,225}

def Good (n : ℕ) := 0 < a n ∧ (a n = 1 → n ∈ exc)

theorem small_hit {i n : ℕ} (h : (smallMask i).testBit n = true) :
    ∃ q : ℕ × ℕ × ℕ × ℕ, P n q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      ∃ k : ℕ, q.1+2*q.2.1+3*q.2.2.1=k^2 ∧ k*128+q.2.2.1=i := by
  let k := i/128
  let z := i%128
  simp only [smallMask,Nat.ble_eq] at h
  split at h
  next hz =>
    obtain ⟨y,hy,h⟩ := hit h
    split at h
    next =>
      obtain ⟨hl,ht⟩ := moved h
      obtain ⟨w,_,hw⟩ := hit ht
      let x := k*k-3*z-2*y
      have h1 : 2*w*w = n-(x*x+y*y+z*z) := singleton_hit hw
      change x*x+y*y+z*z ≤ n at hl
      change 3*z ≤ k*k at hz
      change y < (k*k-3*z)/2+1 at hy
      have he : x+2*y+3*z=k*k := by unfold x; omega
      have hn : x^2+y^2+z^2+2*w^2=n := by rw [sq,sq,sq,sq,← mul_assoc]; omega
      exact ⟨(x,y,z,w),⟨⟨k,he⟩,hn⟩,k,he.trans (pow_two k).symm,
        show k*128+z=i by unfold k z; omega⟩
    next => simp at h
  next => simp at h

theorem small_unique {i j n : ℕ} (hi : (smallMask i).testBit n = true)
    (hj : (smallMask j).testBit n = true) (h : a n=1) : i=j := by
  obtain ⟨q,hq,k,hk,he⟩ := small_hit hi
  obtain ⟨r,hr,l,hl,hf⟩ := small_hit hj
  unfold a at h
  obtain ⟨t,ht⟩ := Set.ncard_eq_one.mp h
  have same : ∀ u : ℕ × ℕ × ℕ × ℕ, P n u.1 u.2.1 u.2.2.1 u.2.2.2 → u=t := by
    intro u hu
    exact Set.mem_singleton_iff.mp (show u ∈ ({t} : Set _) by rw [← ht]; exact hu)
  rw [same q hq] at hk he
  rw [same r hr] at hl hf
  have hkl : k=l := by nlinarith
  rw [← he,← hf,hkl]

theorem single_iff (i j : ℕ) : ((1:ℕ) <<< i).testBit j = true ↔ j=i := by
  refine ⟨fun h => (singleton_hit h).symm,?_⟩
  rintro rfl
  simp [Nat.testBit_shiftLeft]

theorem exc_hit {n : ℕ} (h : excMask.testBit n = true) : n ∈ exc := by
  simpa only [excMask,Nat.testBit_or,Bool.or_eq_true,single_iff,or_assoc,exc,
    Finset.mem_insert,Finset.mem_singleton] using h

theorem in_block {i j : ℕ} (h : i < j) : (block j).testBit i = true := by
  rw [block,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact h

theorem small_good {n : ℕ} (hn : n < 16384) : Good n := by
  have h (a : ℕ) (e : a &&& block 16384 = block 16384) : a.testBit n = true := by
    have ht := in_block hn
    have he := congrArg (fun x : ℕ => x.testBit n) e
    rwa [Nat.testBit_and,ht,Bool.and_true] at he
  obtain ⟨h1,h2⟩ := smallProof
  constructor
  · have ht := h _ h1
    rw [twice_fst] at ht
    obtain ⟨i,_,hi⟩ := hit ht
    obtain ⟨a,ha,_⟩ := small_hit hi
    exact (Set.ncard_pos (finite_representations n)).mpr ⟨a,ha⟩
  · intro he
    have ht := h _ h2
    rw [Nat.testBit_or,Bool.or_eq_true] at ht
    rcases ht with ht|ht
    · obtain ⟨a,b,hab,_,ha,hb⟩ := twice_hit ht
      exact (Nat.ne_of_lt hab (small_unique ha hb he)).elim
    exact exc_hit ht
end Paint

namespace Paint
open OMA.S_oeis_a275344 (a)

-- Modes for the disjoint parts of the calculation. 99 denotes the
-- unrestricted initial segment. 4 and 6 distinguish the two choices
-- of parity of half the even root. 1, 9 and 17 give n modulo 24.
def Scope (c n : ℕ) : Prop :=
  c=99 ∨ (c=0 ∧ n%4≠0 ∧ n%8≠1) ∨
  (c=4 ∧ n%4=0 ∧ n%16≠0 ∧ n%32≠4) ∨
  (c=6 ∧ n%4=0 ∧ (n%16=0 ∨ n%32=4)) ∨
  (c=n%24 ∧ n%8=1)

def OnRange (c lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n < hi → Scope c n → 1 < a n

def Fits (c lo hi s : ℕ) : Prop :=
  s^4 ≤ 14*lo ∧
   ((s%2=0 ∧ (c=0 ∨ (c=4 ∧ s%4=0) ∨ (c=6 ∧ s%4=2)) ∧
      ((s%7=0 ∧ 10*(hi-1) ≤ s^4) ∨ (s%7≠0 ∧ 13*(hi-1) < s^4))) ∨
    ((c=1 ∨ c=9 ∨ c=17) ∧ s%2=1 ∧ s%7≠0 ∧ (c+s^4)%3≠1 ∧ 13*(hi-1) < s^4))

instance (c lo hi s : ℕ) : Decidable (Fits c lo hi s) := by unfold Fits; infer_instance

lemma fits_sol {c lo hi s n : ℕ} (h : Fits c lo hi s) (hl : lo ≤ n)
    (hu : n < hi) (hc : Scope c n) : Solid.Sol n s := by
  unfold Scope at hc
  obtain ⟨he,h⟩ := h
  rcases h with ⟨hs,hc',ht⟩ | ⟨hc',hs,h7,h3,ht⟩
  · apply Solid.even (by omega) hs _ (by omega) (by omega)
    split_ifs <;> omega
  · exact Solid.odd (by omega) hs h7 (by omega) (by omega) (by omega)

theorem joinRange {c lo mid hi : ℕ} (p : OnRange c lo mid) (q : OnRange c mid hi) :
    OnRange c lo hi := by
  intro n hl hu hc
  by_cases hm : n < mid
  · exact p n hl hm hc
  · exact q n (by omega) hu hc

theorem pairRange (c lo hi k l : ℕ)
    (h : k≠l ∧ Fits c lo hi k ∧ Fits c lo hi l) : OnRange c lo hi := by
  intro n hl hu hc
  exact Solid.two h.1 (fits_sol h.2.1 hl hu hc) (fits_sol h.2.2 hl hu hc)

def Start (c s t : ℕ) : Prop :=
  s=1 ∨ (s=4 ∧ (c=4 ∨ c=6) ∧ t%4=0) ∨
  (s=24 ∧ (c=1 ∨ c=9 ∨ c=17) ∧ t%24=c)

instance (c s t : ℕ) : Decidable (Start c s t) := by unfold Start; infer_instance

theorem maskRange (c lo hi s u v t j k num step auto width count : ℕ)
    (hg : Start c s t ∧ t < lo+s ∧ hi ≤ t+s*(count*width) ∧ 0 < step ∧
      (auto=0 ∨ (k+step*(num-1)<auto ∧ Fits c lo hi auto)))
    (h : ok s u v t j k num step auto width count = true) : OnRange c lo hi := by
  intro n hl hu hc
  obtain ⟨hs,ht,hb,hp,ha⟩ := hg
  have hw : Stride s := by unfold Start at hs; unfold Stride; omega
  have he : ∃ d, d < count*width ∧ t+s*d = n := by
    unfold Scope at hc
    rcases hs with rfl|⟨rfl,hc',ht'⟩|⟨rfl,hc',ht'⟩
    · exact ⟨n-t,by omega,by omega⟩
    · exact ⟨(n-t)/4,by omega,by omega⟩
    · exact ⟨(n-t)/24,by omega,by omega⟩
  obtain ⟨d,hd,he⟩ := he
  rw [← he]
  apply ok_hit hw hp h hd
  intro h0
  rw [he]
  obtain ⟨hk,hfit⟩ := ha.resolve_left h0
  exact ⟨hk,fits_sol hfit hl hu hc⟩

def AllRanges : Prop :=
  OnRange 99 16384 120000000 ∧
  OnRange 0 120000000 82283164544 ∧
  OnRange 4 120000000 82283164544 ∧
  OnRange 6 120000000 82283164544 ∧
  OnRange 1 120000000 82283164544 ∧
  OnRange 17 120000000 82283164544 ∧
  OnRange 9 120000000 82283164544

theorem remaining (ranges : AllRanges) {n : ℕ} (hl : 16384 ≤ n) (hu : n < 82283164544) :
    1 < a n := by
  obtain ⟨p,p0,p4,p6,p1,p17,p9⟩ := ranges
  by_cases h : n < 120000000
  · exact p n hl h (Or.inl rfl)
  have h' := le_of_not_gt h
  by_cases he : n%8=1
  · rcases (show n%24=1 ∨ n%24=17 ∨ n%24=9 by omega) with h1|h17|h9
    · exact p1 n h' hu (by unfold Scope; omega)
    · exact p17 n h' hu (by unfold Scope; omega)
    · exact p9 n h' hu (by unfold Scope; omega)
  by_cases h4 : n%4=0
  · by_cases hp : n%16=0 ∨ n%32=4
    · exact p6 n h' hu (by unfold Scope; omega)
    · exact p4 n h' hu (by unfold Scope; omega)
  exact p0 n h' hu (by unfold Scope; omega)

theorem solve (ranges : AllRanges) (n : ℕ) : Good n := by
  by_cases ht : n < 16384
  · exact small_good ht
  have h : 1 < a n := by
    by_cases hl : n < 82283164544
    · exact remaining ranges (by omega) hl
    exact Solid.large (by omega)
  exact ⟨by omega,fun he => (h.ne' he).elim⟩

-- Endpoint checks also verify the arithmetic conditions on all fixed roots.
-- Concatenate adjacent half-open intervals. For each interval either
-- two roots suffice, or we check one or two roots by reduction.
set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem covered : AllRanges := by
  exact ⟨(joinRange
      (joinRange
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (maskRange 99 16384 27306 1 8 128 16384 90 13 9 1 0 5461 2 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 27306 45510 1 10 165 27306 110 13 12 1 0 9102 2 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 45510 75850 1 13 213 45510 110 17 12 1 0 15170 2 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (maskRange 99 75850 126416 1 17 275 75850 110 21 12 1 0 25283 2 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 126416 210692 1 22 355 126416 90 28 9 1 0 42138 2 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 210692 351152 1 28 459 210692 80 35 7 1 0 70230 2 (by decide +kernel) (by decide +kernel)))))
            (joinRange
              (joinRange
                (maskRange 99 351152 585252 1 37 592 351152 80 41 7 1 0 117050 2 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 585252 975420 1 47 660 585252 80 47 7 1 0 195084 2 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 975420 1375420 1 61 660 975420 90 52 9 1 0 200000 2 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (maskRange 99 1375420 1945420 1 94 480 1375420 70 59 8 1 0 190000 3 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 1945420 2515420 1 94 480 1945420 55 66 7 1 0 190000 3 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 2515420 3085420 1 94 480 2515420 55 71 7 1 0 190000 3 (by decide +kernel) (by decide +kernel))))))
          (joinRange
            (joinRange
              (joinRange
                (maskRange 99 3085420 3655420 1 94 480 3085420 55 75 7 1 0 190000 3 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 3655420 4225420 1 94 480 3655420 70 77 8 1 0 190000 3 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 4225420 4795420 1 94 480 4225420 55 81 7 1 0 190000 3 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (maskRange 99 4795420 5365420 1 94 480 4795420 70 83 8 1 0 190000 3 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 5365420 5935420 1 94 480 5365420 55 87 7 1 0 190000 3 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 5935420 6505420 1 94 480 5935420 55 89 7 1 0 190000 3 (by decide +kernel) (by decide +kernel)))))
            (joinRange
              (joinRange
                (maskRange 99 6505420 7075420 1 94 480 6505420 55 91 7 1 0 190000 3 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 7075420 8100420 1 243 440 7075420 28 95 5 1 0 205000 5 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 8100420 9125420 1 243 440 8100420 28 99 5 1 0 205000 5 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (maskRange 99 9125420 10150420 1 243 440 9125420 32 101 6 1 0 205000 5 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 10150420 11175420 1 243 440 10150420 28 105 5 1 0 205000 5 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 11175420 12200420 1 243 440 11175420 28 107 5 1 0 205000 5 (by decide +kernel) (by decide +kernel)))))))
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (maskRange 99 12200420 13225420 1 243 440 12200420 32 109 6 1 0 205000 5 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 13225420 14865420 1 243 440 13225420 32 111 6 1 0 205000 8 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 14865420 16505420 1 243 440 14865420 32 115 6 1 0 205000 8 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (maskRange 99 16505420 18145420 1 243 440 16505420 28 119 5 1 0 205000 8 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 18145420 19785420 1 243 440 18145420 32 121 6 1 0 205000 8 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 19785420 21425420 1 243 440 19785420 40 124 6 1 0 205000 8 (by decide +kernel) (by decide +kernel)))))
            (joinRange
              (joinRange
                (maskRange 99 21425420 23065420 1 243 440 21425420 32 126 6 1 0 205000 8 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 23065420 24500420 1 243 440 23065420 40 129 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 24500420 25935420 1 243 440 24500420 32 131 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (maskRange 99 25935420 27370420 1 243 440 25935420 32 133 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 27370420 28805420 1 243 440 27370420 28 135 5 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 28805420 30240420 1 243 440 28805420 28 137 5 1 0 205000 7 (by decide +kernel) (by decide +kernel))))))
          (joinRange
            (joinRange
              (joinRange
                (maskRange 99 30240420 31675420 1 243 440 30240420 32 138 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 31675420 33110420 1 243 440 31675420 28 141 5 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 33110420 34545420 1 243 440 33110420 32 141 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (maskRange 99 34545420 35980420 1 243 440 34545420 32 143 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 35980420 37415420 1 243 440 35980420 28 145 5 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 37415420 38850420 1 243 440 37415420 32 146 6 1 0 205000 7 (by decide +kernel) (by decide +kernel)))))
            (joinRange
              (joinRange
                (maskRange 99 38850420 40285420 1 243 440 38850420 32 147 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 40285420 41720420 1 243 440 40285420 32 149 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 41720420 43155420 1 243 440 41720420 28 151 5 1 0 205000 7 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (joinRange
                  (maskRange 99 43155420 44590420 1 243 440 43155420 32 151 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 44590420 46025420 1 243 440 44590420 32 153 6 1 0 205000 7 (by decide +kernel) (by decide +kernel)))
                (joinRange
                  (maskRange 99 46025420 47460420 1 243 440 46025420 32 154 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 47460420 48895420 1 243 440 47460420 32 155 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))))))))
      (joinRange
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (maskRange 99 48895420 50330420 1 243 440 48895420 32 156 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 50330420 51765420 1 243 440 50330420 32 157 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 51765420 53200420 1 243 440 51765420 32 159 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (maskRange 99 53200420 54635420 1 243 440 53200420 40 160 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 54635420 56070420 1 243 440 54635420 32 161 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 56070420 57505420 1 243 440 56070420 28 163 5 1 0 205000 7 (by decide +kernel) (by decide +kernel)))))
            (joinRange
              (joinRange
                (maskRange 99 57505420 58940420 1 243 440 57505420 40 163 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 58940420 60375420 1 243 440 58940420 32 164 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 60375420 61810420 1 243 440 60375420 32 165 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (maskRange 99 61810420 63245420 1 243 440 61810420 40 166 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 63245420 64680420 1 243 440 63245420 32 167 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 64680420 66115420 1 243 440 64680420 28 169 5 1 0 205000 7 (by decide +kernel) (by decide +kernel))))))
          (joinRange
            (joinRange
              (joinRange
                (maskRange 99 66115420 67550420 1 243 440 66115420 43 168 7 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 67550420 68985420 1 243 440 67550420 28 171 5 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 68985420 70420420 1 243 440 68985420 32 171 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (maskRange 99 70420420 71855420 1 243 440 70420420 32 172 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 71855420 73290420 1 243 440 71855420 48 171 8 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 73290420 74725420 1 243 440 73290420 40 173 6 1 0 205000 7 (by decide +kernel) (by decide +kernel)))))
            (joinRange
              (joinRange
                (maskRange 99 74725420 76160420 1 243 440 74725420 28 175 5 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 76160420 77595420 1 243 440 76160420 32 175 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 77595420 79030420 1 243 440 77595420 32 176 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (joinRange
                  (maskRange 99 79030420 80465420 1 243 440 79030420 40 177 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 80465420 81900420 1 243 440 80465420 40 178 6 1 0 205000 7 (by decide +kernel) (by decide +kernel)))
                (joinRange
                  (maskRange 99 81900420 83335420 1 243 440 81900420 40 179 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 83335420 84770420 1 243 440 83335420 48 177 8 1 0 205000 7 (by decide +kernel) (by decide +kernel)))))))
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (maskRange 99 84770420 86205420 1 243 440 84770420 28 181 5 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 86205420 87640420 1 243 440 86205420 32 181 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 87640420 89075420 1 243 440 87640420 28 183 5 1 0 205000 7 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (maskRange 99 89075420 90510420 1 243 440 89075420 28 183 5 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 90510420 91945420 1 243 440 90510420 40 183 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 91945420 93380420 1 243 440 91945420 28 185 5 1 0 205000 7 (by decide +kernel) (by decide +kernel)))))
            (joinRange
              (joinRange
                (maskRange 99 93380420 94815420 1 243 440 93380420 48 183 8 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 94815420 96250420 1 243 440 94815420 32 185 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 96250420 97685420 1 243 440 96250420 28 187 5 1 0 205000 7 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (maskRange 99 97685420 99120420 1 243 440 97685420 32 187 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 99120420 100555420 1 243 440 99120420 40 188 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 100555420 101990420 1 243 440 100555420 40 188 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))))))
          (joinRange
            (joinRange
              (joinRange
                (maskRange 99 101990420 103425420 1 243 440 101990420 32 189 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 103425420 104860420 1 243 440 103425420 32 190 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 104860420 106295420 1 243 440 104860420 40 190 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (maskRange 99 106295420 107730420 1 243 440 106295420 40 191 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 107730420 109165420 1 243 440 107730420 28 193 5 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 109165420 110600420 1 243 440 109165420 28 193 5 1 0 205000 7 (by decide +kernel) (by decide +kernel)))))
            (joinRange
              (joinRange
                (maskRange 99 110600420 112035420 1 243 440 110600420 32 193 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 99 112035420 113470420 1 243 440 112035420 32 194 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 113470420 114905420 1 243 440 113470420 28 195 5 1 0 205000 7 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (joinRange
                  (maskRange 99 114905420 116340420 1 243 440 114905420 32 195 6 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 116340420 117775420 1 243 440 116340420 32 195 6 1 0 205000 7 (by decide +kernel) (by decide +kernel)))
                (joinRange
                  (maskRange 99 117775420 119210420 1 243 440 117775420 28 197 5 1 0 205000 7 (by decide +kernel) (by decide +kernel))
                  (maskRange 99 119210420 120000000 1 243 440 119210420 40 197 6 1 0 205000 4 (by decide +kernel) (by decide +kernel))))))))),
    (joinRange
      (joinRange
        (joinRange
          (joinRange
            (joinRange
              (pairRange 0 120000000 128074340 196 202 (by decide +kernel))
              (joinRange
                (pairRange 0 128074340 133222420 196 204 (by decide +kernel))
                (pairRange 0 133222420 138524162 196 206 (by decide +kernel))))
            (joinRange
              (joinRange
                (pairRange 0 138524162 143982592 196 208 (by decide +kernel))
                (pairRange 0 143982592 147578906 210 196 (by decide +kernel)))
              (joinRange
                (pairRange 0 147578906 155381780 210 212 (by decide +kernel))
                (pairRange 0 155381780 161328740 210 214 (by decide +kernel)))))
          (joinRange
            (joinRange
              (pairRange 0 161328740 173733122 210 218 (by decide +kernel))
              (joinRange
                (pairRange 0 173733122 186839436 210 222 (by decide +kernel))
                (pairRange 0 186839436 200673676 224 226 (by decide +kernel))))
            (joinRange
              (joinRange
                (pairRange 0 200673676 215262308 224 230 (by decide +kernel))
                (pairRange 0 215262308 230632272 224 234 (by decide +kernel)))
              (joinRange
                (pairRange 0 230632272 251763098 238 224 (by decide +kernel))
                (pairRange 0 251763098 263826316 238 242 (by decide +kernel))))))
        (joinRange
          (joinRange
            (joinRange
              (pairRange 0 263826316 281706636 238 246 (by decide +kernel))
              (joinRange
                (pairRange 0 281706636 300480770 238 250 (by decide +kernel))
                (pairRange 0 300480770 320854274 252 238 (by decide +kernel))))
            (joinRange
              (joinRange
                (pairRange 0 320854274 340828162 252 258 (by decide +kernel))
                (pairRange 0 340828162 362461442 252 262 (by decide +kernel)))
              (joinRange
                (pairRange 0 362461442 403275802 266 252 (by decide +kernel))
                (pairRange 0 403275802 433569676 266 274 (by decide +kernel)))))
          (joinRange
            (joinRange
              (pairRange 0 433569676 459447436 266 278 (by decide +kernel))
              (joinRange
                (pairRange 0 459447436 500641154 280 266 (by decide +kernel))
                (pairRange 0 500641154 529208242 280 288 (by decide +kernel))))
            (joinRange
              (joinRange
                (pairRange 0 529208242 559226900 280 292 (by decide +kernel))
                (pairRange 0 559226900 614656001 294 280 (by decide +kernel)))
              (joinRange
                (pairRange 0 614656001 656978236 294 304 (by decide +kernel))
                (pairRange 0 656978236 747118210 308 294 (by decide +kernel)))))))
      (joinRange
        (joinRange
          (joinRange
            (joinRange
              (pairRange 0 747118210 786620260 308 318 (by decide +kernel))
              (joinRange
                (pairRange 0 786620260 899917850 322 308 (by decide +kernel))
                (pairRange 0 899917850 957287780 322 334 (by decide +kernel))))
            (joinRange
              (joinRange
                (pairRange 0 957287780 1075037186 336 322 (by decide +kernel))
                (pairRange 0 1075037186 1274550682 350 336 (by decide +kernel)))
              (joinRange
                (pairRange 0 1274550682 1500625001 364 350 (by decide +kernel))
                (pairRange 0 1500625001 1755519002 378 364 (by decide +kernel)))))
          (joinRange
            (joinRange
              (pairRange 0 1755519002 2041583746 392 378 (by decide +kernel))
              (joinRange
                (pairRange 0 2041583746 2361262490 406 392 (by decide +kernel))
                (pairRange 0 2361262490 2717090690 420 406 (by decide +kernel))))
            (joinRange
              (joinRange
                (pairRange 0 2717090690 3111696001 434 420 (by decide +kernel))
                (pairRange 0 3111696001 3547798274 448 434 (by decide +kernel)))
              (joinRange
                (pairRange 0 3547798274 4028209562 462 448 (by decide +kernel))
                (pairRange 0 4028209562 4555834114 476 462 (by decide +kernel))))))
        (joinRange
          (joinRange
            (joinRange
              (pairRange 0 4555834114 5133668378 490 476 (by decide +kernel))
              (joinRange
                (pairRange 0 5133668378 5764801001 504 490 (by decide +kernel))
                (pairRange 0 5764801001 7199776898 532 518 (by decide +kernel))))
            (joinRange
              (joinRange
                (pairRange 0 7199776898 8887314946 560 546 (by decide +kernel))
                (pairRange 0 8887314946 10855443458 588 574 (by decide +kernel)))
              (joinRange
                (pairRange 0 10855443458 13133665922 616 602 (by decide +kernel))
                (pairRange 0 13133665922 15752961001 644 630 (by decide +kernel)))))
          (joinRange
            (joinRange
              (joinRange
                (pairRange 0 15752961001 18745782530 672 658 (by decide +kernel))
                (pairRange 0 18745782530 24010000001 714 700 (by decide +kernel)))
              (joinRange
                (pairRange 0 24010000001 30312071810 756 742 (by decide +kernel))
                (pairRange 0 30312071810 37780199834 798 784 (by decide +kernel))))
            (joinRange
              (joinRange
                (pairRange 0 37780199834 46550054018 840 826 (by decide +kernel))
                (pairRange 0 46550054018 60516574978 896 882 (by decide +kernel)))
              (joinRange
                (pairRange 0 60516574978 77412546434 952 938 (by decide +kernel))
                (pairRange 0 77412546434 82283164544 1020 1018 (by decide +kernel)))))))),
    (joinRange
      (joinRange
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (pairRange 4 120000000 123076924 196 200 (by decide +kernel))
                (joinRange
                  (maskRange 4 123076924 123706533 4 190 330 123076924 16 191 5 1 196 180000 1 (by decide +kernel) (by decide +kernel))
                  (pairRange 4 123706533 133222420 196 204 (by decide +kernel))))
              (joinRange
                (joinRange
                  (maskRange 4 133222420 133698122 4 190 330 133222420 16 191 5 1 196 180000 1 (by decide +kernel) (by decide +kernel))
                  (pairRange 4 133698122 143982592 196 208 (by decide +kernel)))
                (joinRange
                  (maskRange 4 143982592 144283082 4 190 330 143982592 16 191 5 1 196 180000 1 (by decide +kernel) (by decide +kernel))
                  (pairRange 4 144283082 147578906 212 196 (by decide +kernel)))))
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 4 147578906 155381780 4 190 330 147578908 16 207 5 1 212 180000 11 (by decide +kernel) (by decide +kernel))
                  (maskRange 4 155381780 155484453 4 190 330 155381780 16 211 5 1 0 180000 1 (by decide +kernel) (by decide +kernel)))
                (joinRange
                  (maskRange 4 155484453 167325715 4 190 330 155484456 16 211 5 1 216 180000 17 (by decide +kernel) (by decide +kernel))
                  (pairRange 4 167325715 167444796 220 216 (by decide +kernel))))
              (joinRange
                (joinRange
                  (maskRange 4 167444796 179830784 4 190 330 167444796 16 215 5 1 220 180000 18 (by decide +kernel) (by decide +kernel))
                  (pairRange 4 179830784 180196924 224 220 (by decide +kernel)))
                (joinRange
                  (maskRange 4 180196924 193024019 4 190 330 180196924 16 219 5 1 224 180000 18 (by decide +kernel) (by decide +kernel))
                  (pairRange 4 193024019 207872020 224 228 (by decide +kernel))))))
          (joinRange
            (joinRange
              (joinRange
                (pairRange 4 207872020 222847922 224 232 (by decide +kernel))
                (joinRange
                  (pairRange 4 222847922 238618802 224 236 (by decide +kernel))
                  (pairRange 4 238618802 251763098 240 224 (by decide +kernel))))
              (joinRange
                (joinRange
                  (maskRange 4 251763098 253181093 4 190 330 251763100 16 235 5 1 240 180000 2 (by decide +kernel) (by decide +kernel))
                  (pairRange 4 253181093 255212308 244 240 (by decide +kernel)))
                (joinRange
                  (maskRange 4 255212308 270195859 4 190 330 255212308 16 239 5 1 244 180000 21 (by decide +kernel) (by decide +kernel))
                  (pairRange 4 270195859 272656562 248 244 (by decide +kernel)))))
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 4 272656562 288054144 4 190 330 272656564 16 243 5 1 248 180000 22 (by decide +kernel) (by decide +kernel))
                  (pairRange 4 288054144 290980156 252 248 (by decide +kernel)))
                (joinRange
                  (maskRange 4 290980156 306783379 4 190 330 290980156 16 247 5 1 252 180000 22 (by decide +kernel) (by decide +kernel))
                  (pairRange 4 306783379 330382100 252 256 (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 4 330382100 351520000 252 260 (by decide +kernel))
                  (pairRange 4 351520000 373656340 252 264 (by decide +kernel)))
                (joinRange
                  (pairRange 4 373656340 396822076 252 268 (by decide +kernel))
                  (pairRange 4 396822076 403275802 272 252 (by decide +kernel)))))))
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (maskRange 4 403275802 414484499 4 190 330 403275804 16 267 5 1 272 180000 16 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (pairRange 4 414484499 421048636 276 272 (by decide +kernel))
                  (maskRange 4 421048636 438328636 4 190 330 421048636 16 271 5 1 276 180000 24 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (joinRange
                  (maskRange 4 438328636 439040000 4 190 330 438328636 16 271 5 1 276 180000 1 (by decide +kernel) (by decide +kernel))
                  (pairRange 4 439040000 446367922 280 276 (by decide +kernel)))
                (joinRange
                  (maskRange 4 446367922 463647924 4 190 330 446367924 16 275 5 1 280 180000 24 (by decide +kernel) (by decide +kernel))
                  (maskRange 4 463647924 464670739 4 190 330 463647924 16 275 5 1 280 180000 2 (by decide +kernel) (by decide +kernel)))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 4 464670739 500414642 280 284 (by decide +kernel))
                  (pairRange 4 500414642 529208242 280 288 (by decide +kernel)))
                (joinRange
                  (pairRange 4 529208242 559226900 280 292 (by decide +kernel))
                  (pairRange 4 559226900 590504882 280 296 (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 4 590504882 614656001 300 280 (by decide +kernel))
                  (pairRange 4 614656001 623076924 304 300 (by decide +kernel)))
                (joinRange
                  (maskRange 4 623076924 640356924 4 190 330 623076924 16 299 5 1 304 180000 24 (by decide +kernel) (by decide +kernel))
                  (maskRange 4 640356924 642798464 4 190 330 640356924 16 299 5 1 304 180000 4 (by decide +kernel) (by decide +kernel))))))
          (joinRange
            (joinRange
              (joinRange
                (pairRange 4 642798464 656978236 308 304 (by decide +kernel))
                (joinRange
                  (maskRange 4 656978236 674258236 4 190 330 656978236 16 303 5 1 308 180000 24 (by decide +kernel) (by decide +kernel))
                  (maskRange 4 674258236 676846739 4 190 330 674258236 18 302 6 1 308 180000 4 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 4 676846739 728911872 308 312 (by decide +kernel))
                  (pairRange 4 728911872 767016980 308 316 (by decide +kernel)))
                (joinRange
                  (pairRange 4 767016980 806596924 308 320 (by decide +kernel))
                  (pairRange 4 806596924 847689276 308 324 (by decide +kernel)))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 4 847689276 890332082 308 328 (by decide +kernel))
                  (pairRange 4 890332082 899917850 332 308 (by decide +kernel)))
                (joinRange
                  (maskRange 4 899917850 910393344 4 190 330 899917852 21 325 7 1 332 180000 15 (by decide +kernel) (by decide +kernel))
                  (pairRange 4 910393344 934563860 336 332 (by decide +kernel))))
              (joinRange
                (joinRange
                  (maskRange 4 934563860 951843860 4 190 330 934563860 18 330 6 1 336 180000 24 (by decide +kernel) (by decide +kernel))
                  (maskRange 4 951843860 954525715 4 190 330 951843860 16 331 5 1 336 180000 4 (by decide +kernel) (by decide +kernel)))
                (joinRange
                  (pairRange 4 954525715 1027950770 336 340 (by decide +kernel))
                  (pairRange 4 1027950770 1077185300 336 344 (by decide +kernel))))))))
      (joinRange
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (pairRange 4 1077185300 1128167602 336 348 (by decide +kernel))
                (joinRange
                  (pairRange 4 1128167602 1180938556 336 352 (by decide +kernel))
                  (pairRange 4 1180938556 1235539516 336 356 (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 4 1235539516 1274550682 360 336 (by decide +kernel))
                  (pairRange 4 1274550682 1292012308 364 360 (by decide +kernel)))
                (joinRange
                  (maskRange 4 1292012308 1309292308 4 190 330 1292012308 18 358 6 1 364 180000 24 (by decide +kernel) (by decide +kernel))
                  (maskRange 4 1309292308 1309975699 4 190 330 1309292308 16 359 5 1 364 180000 1 (by decide +kernel) (by decide +kernel)))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 4 1309975699 1410743060 364 368 (by decide +kernel))
                  (pairRange 4 1410743060 1473087036 364 372 (by decide +kernel)))
                (joinRange
                  (pairRange 4 1473087036 1537474876 364 376 (by decide +kernel))
                  (pairRange 4 1537474876 1603950770 364 380 (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 4 1603950770 1672559380 364 384 (by decide +kernel))
                  (pairRange 4 1672559380 1743345842 364 388 (by decide +kernel)))
                (joinRange
                  (pairRange 4 1743345842 1755519002 392 364 (by decide +kernel))
                  (maskRange 4 1755519002 1756518419 4 190 330 1755519004 24 384 8 1 392 180000 2 (by decide +kernel) (by decide +kernel))))))
          (joinRange
            (joinRange
              (joinRange
                (pairRange 4 1756518419 1891635220 392 396 (by decide +kernel))
                (joinRange
                  (pairRange 4 1891635220 1969230770 392 400 (by decide +kernel))
                  (pairRange 4 1969230770 2049189436 392 404 (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 4 2049189436 2131558716 392 408 (by decide +kernel))
                  (pairRange 4 2131558716 2216386580 392 412 (by decide +kernel)))
                (joinRange
                  (pairRange 4 2216386580 2303721472 392 416 (by decide +kernel))
                  (pairRange 4 2303721472 2361262490 420 392 (by decide +kernel)))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 4 2361262490 2486108476 420 424 (by decide +kernel))
                  (pairRange 4 2486108476 2581259836 420 428 (by decide +kernel)))
                (joinRange
                  (pairRange 4 2581259836 2779729940 420 436 (by decide +kernel))
                  (pairRange 4 2779729940 2989430962 420 444 (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 4 2989430962 3210778802 448 452 (by decide +kernel))
                  (pairRange 4 3210778802 3444196924 448 460 (by decide +kernel)))
                (joinRange
                  (pairRange 4 3444196924 3690116352 448 468 (by decide +kernel))
                  (pairRange 4 3690116352 4028209562 476 448 (by decide +kernel)))))))
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (pairRange 4 4028209562 4221221042 476 484 (by decide +kernel))
                (joinRange
                  (pairRange 4 4221221042 4507306162 476 492 (by decide +kernel))
                  (pairRange 4 4507306162 4807692308 476 500 (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 4 4807692308 5133668378 504 476 (by decide +kernel))
                  (pairRange 4 5133668378 5453250580 504 516 (by decide +kernel)))
                (joinRange
                  (pairRange 4 5453250580 5799383060 504 524 (by decide +kernel))
                  (pairRange 4 5799383060 6452412826 532 504 (by decide +kernel)))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 4 6452412826 6937114802 532 548 (by decide +kernel))
                  (pairRange 4 6937114802 7351158962 532 556 (by decide +kernel)))
                (joinRange
                  (pairRange 4 7351158962 8010258458 560 532 (by decide +kernel))
                  (pairRange 4 8010258458 8467331860 560 576 (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 4 8467331860 8947630396 560 584 (by decide +kernel))
                  (pairRange 4 8947630396 9834496001 588 560 (by decide +kernel)))
                (joinRange
                  (pairRange 4 9834496001 10511651762 588 608 (by decide +kernel))
                  (pairRange 4 10511651762 11953891354 616 588 (by decide +kernel))))))
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 4 11953891354 12585924156 616 636 (by decide +kernel))
                  (pairRange 4 12585924156 14398685594 644 616 (by decide +kernel)))
                (joinRange
                  (pairRange 4 14398685594 15316604476 644 668 (by decide +kernel))
                  (pairRange 4 15316604476 17200594970 672 644 (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 4 17200594970 20392810906 700 672 (by decide +kernel))
                  (pairRange 4 20392810906 24010000001 728 700 (by decide +kernel)))
                (joinRange
                  (pairRange 4 24010000001 28088304026 756 728 (by decide +kernel))
                  (pairRange 4 28088304026 32665339930 784 756 (by decide +kernel)))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 4 32665339930 37780199834 812 784 (by decide +kernel))
                  (pairRange 4 37780199834 43473451034 840 812 (by decide +kernel)))
                (joinRange
                  (pairRange 4 43473451034 49787136001 868 840 (by decide +kernel))
                  (pairRange 4 49787136001 56764772378 896 868 (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 4 56764772378 64451352986 924 896 (by decide +kernel))
                  (pairRange 4 64451352986 72893345818 952 924 (by decide +kernel)))
                (joinRange
                  (pairRange 4 72893345818 82138694042 980 952 (by decide +kernel))
                  (pairRange 4 82138694042 82283164544 1032 1028 (by decide +kernel))))))))),
    (joinRange
      (joinRange
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (maskRange 6 120000000 128074340 4 190 330 120000000 16 197 5 1 202 180000 12 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 6 128074340 128629579 4 190 330 128074340 18 200 6 1 0 180000 1 (by decide +kernel) (by decide +kernel))
                  (maskRange 6 128629579 138524162 4 190 330 128629580 16 201 5 1 206 180000 14 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (joinRange
                  (maskRange 6 138524162 138915000 4 190 330 138524164 16 205 5 1 0 180000 1 (by decide +kernel) (by decide +kernel))
                  (maskRange 6 138915000 149805259 4 190 330 138915000 18 204 6 1 210 180000 16 (by decide +kernel) (by decide +kernel)))
                (joinRange
                  (pairRange 6 149805259 161328740 210 214 (by decide +kernel))
                  (pairRange 6 161328740 173733122 210 218 (by decide +kernel)))))
            (joinRange
              (joinRange
                (pairRange 6 173733122 186839436 210 222 (by decide +kernel))
                (joinRange
                  (pairRange 6 186839436 194481001 226 210 (by decide +kernel))
                  (maskRange 6 194481001 199886429 4 190 330 194481004 16 221 5 1 226 180000 8 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 6 199886429 200673676 230 226 (by decide +kernel))
                  (maskRange 6 200673676 214158539 4 190 330 200673676 16 225 5 1 230 180000 19 (by decide +kernel) (by decide +kernel)))
                (joinRange
                  (pairRange 6 214158539 215262308 234 230 (by decide +kernel))
                  (maskRange 6 215262308 229181624 4 190 330 215262308 18 228 6 1 234 180000 20 (by decide +kernel) (by decide +kernel))))))
          (joinRange
            (joinRange
              (joinRange
                (pairRange 6 229181624 230632272 238 234 (by decide +kernel))
                (joinRange
                  (maskRange 6 230632272 244981579 4 190 330 230632272 16 233 5 1 238 180000 20 (by decide +kernel) (by decide +kernel))
                  (pairRange 6 244981579 263826316 238 242 (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 6 263826316 281706636 238 246 (by decide +kernel))
                  (pairRange 6 281706636 300480770 238 250 (by decide +kernel)))
                (joinRange
                  (pairRange 6 300480770 320178020 238 254 (by decide +kernel))
                  (pairRange 6 320178020 320854274 258 238 (by decide +kernel)))))
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 6 320854274 336571339 4 190 330 320854276 18 252 6 1 258 180000 22 (by decide +kernel) (by decide +kernel))
                  (pairRange 6 336571339 340828162 262 258 (by decide +kernel)))
                (joinRange
                  (maskRange 6 340828162 357600824 4 190 330 340828164 16 257 5 1 262 180000 24 (by decide +kernel) (by decide +kernel))
                  (pairRange 6 357600824 362461442 266 262 (by decide +kernel))))
              (joinRange
                (joinRange
                  (maskRange 6 362461442 379600715 4 190 330 362461444 21 259 7 1 266 180000 24 (by decide +kernel) (by decide +kernel))
                  (pairRange 6 379600715 408800770 266 270 (by decide +kernel)))
                (joinRange
                  (pairRange 6 408800770 433569676 266 274 (by decide +kernel))
                  (pairRange 6 433569676 459447436 266 278 (by decide +kernel)))))))
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (pairRange 6 459447436 486466660 266 282 (by decide +kernel))
                (joinRange
                  (pairRange 6 486466660 500641154 286 266 (by decide +kernel))
                  (maskRange 6 500641154 505200715 4 190 330 500641156 16 281 5 1 286 180000 7 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 6 505200715 514660432 290 286 (by decide +kernel))
                  (maskRange 6 514660432 531940432 4 190 330 514660432 16 285 5 1 290 180000 24 (by decide +kernel) (by decide +kernel)))
                (joinRange
                  (maskRange 6 531940432 533655864 4 190 330 531940432 16 285 5 1 290 180000 3 (by decide +kernel) (by decide +kernel))
                  (pairRange 6 533655864 544062308 294 290 (by decide +kernel)))))
            (joinRange
              (joinRange
                (maskRange 6 544062308 561342308 4 190 330 544062308 16 289 5 1 294 180000 24 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (maskRange 6 561342308 563296459 4 190 330 561342308 16 289 5 1 294 180000 3 (by decide +kernel) (by decide +kernel))
                  (pairRange 6 563296459 606626956 294 298 (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 6 606626956 639859202 294 302 (by decide +kernel))
                  (pairRange 6 639859202 674438500 294 306 (by decide +kernel)))
                (joinRange
                  (pairRange 6 674438500 710400770 294 310 (by decide +kernel))
                  (pairRange 6 710400770 747118210 314 294 (by decide +kernel))))))
          (joinRange
            (joinRange
              (joinRange
                (pairRange 6 747118210 747782402 318 314 (by decide +kernel))
                (joinRange
                  (maskRange 6 747782402 765062404 4 190 330 747782404 18 312 6 1 318 180000 24 (by decide +kernel) (by decide +kernel))
                  (maskRange 6 765062404 767883704 4 190 330 765062404 16 313 5 1 318 180000 4 (by decide +kernel) (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 6 767883704 786620260 322 318 (by decide +kernel))
                  (maskRange 6 786620260 803900260 4 190 330 786620260 16 317 5 1 322 180000 24 (by decide +kernel) (by decide +kernel)))
                (joinRange
                  (maskRange 6 803900260 806756299 4 190 330 803900260 16 317 5 1 322 180000 4 (by decide +kernel) (by decide +kernel))
                  (pairRange 6 806756299 868814476 322 326 (by decide +kernel)))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 6 868814476 912246924 322 330 (by decide +kernel))
                  (pairRange 6 912246924 957287780 322 334 (by decide +kernel)))
                (joinRange
                  (pairRange 6 957287780 1003976272 322 338 (by decide +kernel))
                  (pairRange 6 1003976272 1052352100 322 342 (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 6 1052352100 1075037186 346 322 (by decide +kernel))
                  (pairRange 6 1075037186 1102455436 350 346 (by decide +kernel)))
                (joinRange
                  (maskRange 6 1102455436 1119735436 4 190 330 1102455436 21 343 7 1 350 180000 24 (by decide +kernel) (by decide +kernel))
                  (maskRange 6 1119735436 1121721419 4 190 330 1119735436 16 345 5 1 350 180000 3 (by decide +kernel) (by decide +kernel))))))))
      (joinRange
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (pairRange 6 1121721419 1208007682 350 354 (by decide +kernel))
                (joinRange
                  (pairRange 6 1208007682 1263539300 350 358 (by decide +kernel))
                  (pairRange 6 1263539300 1320963842 350 362 (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 6 1320963842 1380323842 350 366 (by decide +kernel))
                  (pairRange 6 1380323842 1441662308 350 370 (by decide +kernel)))
                (joinRange
                  (pairRange 6 1441662308 1500625001 374 350 (by decide +kernel))
                  (pairRange 6 1500625001 1505022722 378 374 (by decide +kernel)))))
            (joinRange
              (joinRange
                (maskRange 6 1505022722 1520986699 4 190 330 1505022724 24 370 8 1 378 180000 23 (by decide +kernel) (by decide +kernel))
                (joinRange
                  (pairRange 6 1520986699 1637985676 378 382 (by decide +kernel))
                  (pairRange 6 1637985676 1707677540 378 386 (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 6 1707677540 1779570000 378 390 (by decide +kernel))
                  (pairRange 6 1779570000 1853708900 378 394 (by decide +kernel)))
                (joinRange
                  (pairRange 6 1853708900 1930140556 378 398 (by decide +kernel))
                  (pairRange 6 1930140556 2008911756 378 402 (by decide +kernel))))))
          (joinRange
            (joinRange
              (joinRange
                (pairRange 6 2008911756 2041583746 406 378 (by decide +kernel))
                (joinRange
                  (pairRange 6 2041583746 2173662308 406 410 (by decide +kernel))
                  (pairRange 6 2173662308 2259737602 406 414 (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 6 2259737602 2348344322 406 418 (by decide +kernel))
                  (pairRange 6 2348344322 2439531620 406 422 (by decide +kernel)))
                (joinRange
                  (pairRange 6 2439531620 2533349122 406 426 (by decide +kernel))
                  (pairRange 6 2533349122 2629846924 406 430 (by decide +kernel)))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 6 2629846924 2831086180 434 438 (by decide +kernel))
                  (pairRange 6 2831086180 3043659620 434 446 (by decide +kernel)))
                (joinRange
                  (pairRange 6 3043659620 3267985036 434 454 (by decide +kernel))
                  (pairRange 6 3267985036 3547798274 462 434 (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 6 3547798274 3753600770 462 470 (by decide +kernel))
                  (pairRange 6 3753600770 4015764482 462 478 (by decide +kernel)))
                (joinRange
                  (pairRange 6 4015764482 4291426956 462 486 (by decide +kernel))
                  (pairRange 6 4291426956 4581043792 490 494 (by decide +kernel)))))))
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (pairRange 6 4581043792 4885078156 490 502 (by decide +kernel))
                (joinRange
                  (pairRange 6 4885078156 5204000770 490 510 (by decide +kernel))
                  (pairRange 6 5204000770 5764801001 518 490 (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 6 5764801001 6069600770 518 530 (by decide +kernel))
                  (pairRange 6 6069600770 6444448396 518 538 (by decide +kernel)))
                (joinRange
                  (pairRange 6 6444448396 7199776898 546 518 (by decide +kernel))
                  (pairRange 6 7199776898 7673648642 546 562 (by decide +kernel)))))
            (joinRange
              (joinRange
                (pairRange 6 7673648642 8120000770 546 570 (by decide +kernel))
                (joinRange
                  (pairRange 6 8120000770 8887314946 574 546 (by decide +kernel))
                  (pairRange 6 8887314946 9321046924 574 590 (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 6 9321046924 9836970832 574 598 (by decide +kernel))
                  (pairRange 6 9836970832 10855443458 602 574 (by decide +kernel)))
                (joinRange
                  (pairRange 6 10855443458 11513786882 602 622 (by decide +kernel))
                  (pairRange 6 11513786882 13133665922 630 602 (by decide +kernel))))))
          (joinRange
            (joinRange
              (joinRange
                (pairRange 6 13133665922 14072382820 630 654 (by decide +kernel))
                (joinRange
                  (pairRange 6 14072382820 15752961001 658 630 (by decide +kernel))
                  (pairRange 6 15752961001 16641564260 658 682 (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 6 16641564260 18745782530 686 658 (by decide +kernel))
                  (pairRange 6 18745782530 22146059522 714 686 (by decide +kernel)))
                (joinRange
                  (pairRange 6 22146059522 25989196162 742 714 (by decide +kernel))
                  (pairRange 6 25989196162 30312071810 770 742 (by decide +kernel)))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 6 30312071810 35153041001 798 770 (by decide +kernel))
                  (pairRange 6 35153041001 40551933442 826 798 (by decide +kernel)))
                (joinRange
                  (pairRange 6 40551933442 46550054018 854 826 (by decide +kernel))
                  (pairRange 6 46550054018 53190182786 882 854 (by decide +kernel))))
              (joinRange
                (joinRange
                  (pairRange 6 53190182786 60516574978 910 882 (by decide +kernel))
                  (pairRange 6 60516574978 68574961001 938 910 (by decide +kernel)))
                (joinRange
                  (pairRange 6 68574961001 77412546434 966 938 (by decide +kernel))
                  (pairRange 6 77412546434 82283164544 1018 994 (by decide +kernel))))))))),
    (joinRange
      (joinRange
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 1 120000000 120633785 24 80 260 120000001 12 185 7 2 199 145000 1 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 1 120633785 126150045 24 80 260 120633793 12 189 7 2 0 145000 2 (by decide +kernel) (by decide +kernel))
                    (maskRange 1 126150045 135853895 24 80 260 126150049 12 191 7 2 205 145000 3 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (maskRange 1 135853895 136287841 24 80 260 135853897 12 195 7 2 0 145000 1 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 1 136287841 141579961 24 80 260 136287841 12 195 7 2 209 145000 2 (by decide +kernel) (by decide +kernel))
                    (pairRange 1 141579961 146771521 211 209 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 1 146771521 152470727 24 80 260 146771521 12 197 7 2 211 145000 2 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 1 152470727 152625045 24 80 260 152470729 16 197 9 2 0 145000 1 (by decide +kernel) (by decide +kernel))
                    (maskRange 1 152625045 164365433 24 80 260 152625049 12 201 7 2 215 145000 4 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (maskRange 1 164365433 170388806 24 80 260 164365441 16 203 9 2 0 145000 2 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 1 170388806 176640961 24 80 260 170388817 12 207 7 2 221 145000 2 (by decide +kernel) (by decide +kernel))
                    (pairRange 1 176640961 183495637 223 221 (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 1 183495637 189659846 24 80 260 183495649 12 209 7 2 223 145000 2 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 1 189659846 190228727 227 223 (by decide +kernel))
                    (maskRange 1 190228727 196432749 24 80 260 190228729 12 213 7 2 227 145000 2 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (pairRange 1 196432749 204249065 229 227 (by decide +kernel))
                  (joinRange
                    (maskRange 1 204249065 210521109 24 80 260 204249073 12 215 7 2 229 145000 2 (by decide +kernel) (by decide +kernel))
                    (pairRange 1 210521109 211542961 233 229 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 1 211542961 217842902 24 80 260 211542961 12 219 7 2 233 145000 2 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 1 217842902 226715041 235 233 (by decide +kernel))
                    (maskRange 1 226715041 233057761 24 80 260 226715041 12 221 7 2 235 145000 2 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (pairRange 1 233057761 234600049 239 235 (by decide +kernel))
                  (joinRange
                    (maskRange 1 234600049 240957326 24 80 260 234600049 12 225 7 2 239 145000 2 (by decide +kernel) (by decide +kernel))
                    (pairRange 1 240957326 250985281 241 239 (by decide +kernel)))))))
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 1 250985281 259492505 24 80 260 250985281 12 227 7 2 241 145000 3 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 1 259492505 265864149 24 80 260 259492513 12 233 7 2 0 145000 2 (by decide +kernel) (by decide +kernel))
                    (maskRange 1 265864149 283509001 24 80 260 265864153 12 233 7 2 247 145000 6 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (pairRange 1 283509001 286315237 251 247 (by decide +kernel))
                  (joinRange
                    (maskRange 1 286315237 292653721 24 80 260 286315249 12 237 7 2 251 145000 2 (by decide +kernel) (by decide +kernel))
                    (pairRange 1 292653721 305317385 253 251 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 1 305317385 311605029 24 80 260 305317393 12 239 7 2 253 145000 2 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 1 311605029 315165545 257 253 (by decide +kernel))
                    (maskRange 1 315165545 335574647 24 80 260 315165553 12 243 7 2 257 145000 6 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (maskRange 1 335574647 341739326 24 80 260 335574649 12 249 7 2 0 145000 2 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 1 341739326 352253617 24 80 260 341739337 12 249 7 2 263 145000 4 (by decide +kernel) (by decide +kernel))
                    (pairRange 1 352253617 368026967 265 263 (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 1 368026967 374008166 24 80 260 368026969 12 251 7 2 265 145000 2 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 1 374008166 379350049 269 265 (by decide +kernel))
                    (maskRange 1 379350049 385255749 24 80 260 379350049 12 255 7 2 269 145000 2 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (pairRange 1 385255749 402778025 271 269 (by decide +kernel))
                  (joinRange
                    (maskRange 1 402778025 408510045 24 80 260 402778033 12 257 7 2 271 145000 2 (by decide +kernel) (by decide +kernel))
                    (pairRange 1 408510045 414890807 275 271 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 1 414890807 420524246 24 80 260 414890809 12 261 7 2 275 145000 2 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 1 420524246 439933895 277 275 (by decide +kernel))
                    (maskRange 1 439933895 445345681 24 80 260 439933897 12 263 7 2 277 145000 2 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (pairRange 1 445345681 452872265 281 277 (by decide +kernel))
                    (maskRange 1 452872265 458160566 24 80 260 452872273 12 267 7 2 281 145000 2 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (pairRange 1 458160566 479603041 283 281 (by decide +kernel))
                    (maskRange 1 479603041 493403687 24 80 260 479603041 12 269 7 2 283 145000 4 (by decide +kernel) (by decide +kernel))))))))
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 1 493403687 498268389 24 80 260 493403689 12 275 7 2 0 145000 2 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 1 498268389 526432201 24 80 260 498268393 12 275 7 2 289 145000 9 (by decide +kernel) (by decide +kernel))
                    (pairRange 1 526432201 536596727 293 289 (by decide +kernel))))
                (joinRange
                  (maskRange 1 536596727 540953617 24 80 260 536596729 12 279 7 2 293 145000 2 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 1 540953617 566926985 295 293 (by decide +kernel))
                    (maskRange 1 566926985 570895629 24 80 260 566926993 12 281 7 2 295 145000 2 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 1 570895629 582565433 299 295 (by decide +kernel))
                  (joinRange
                    (maskRange 1 582565433 614810677 24 80 260 582565441 12 285 7 2 299 145000 10 (by decide +kernel) (by decide +kernel))
                    (maskRange 1 614810677 618117902 24 80 260 614810689 12 291 7 2 0 145000 1 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (maskRange 1 618117902 634491001 24 80 260 618117913 12 291 7 2 305 145000 5 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 1 634491001 665665433 307 305 (by decide +kernel))
                    (maskRange 1 665665433 668210846 24 80 260 665665441 12 293 7 2 307 145000 1 (by decide +kernel) (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 1 668210846 683298001 311 307 (by decide +kernel))
                  (joinRange
                    (maskRange 1 683298001 685566069 24 80 260 683298001 12 297 7 2 311 145000 1 (by decide +kernel) (by decide +kernel))
                    (pairRange 1 685566069 719611681 313 311 (by decide +kernel))))
                (joinRange
                  (maskRange 1 719611681 721288509 24 80 260 719611681 12 299 7 2 313 145000 1 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 1 721288509 738301921 317 313 (by decide +kernel))
                    (maskRange 1 738301921 739664366 24 80 260 738301921 12 303 7 2 317 145000 1 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 1 739664366 776772241 319 317 (by decide +kernel))
                  (joinRange
                    (maskRange 1 776772241 777467161 24 80 260 776772241 12 305 7 2 319 145000 1 (by decide +kernel) (by decide +kernel))
                    (pairRange 1 777467161 796561625 323 319 (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 1 796561625 796902902 24 80 260 796561633 12 309 7 2 323 145000 1 (by decide +kernel) (by decide +kernel))
                    (pairRange 1 796902902 837272327 325 323 (by decide +kernel)))
                  (joinRange
                    (maskRange 1 837272327 857400909 24 80 260 837272329 12 311 7 2 325 145000 6 (by decide +kernel) (by decide +kernel))
                    (pairRange 1 857400909 858203125 331 325 (by decide +kernel)))))))
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 1 858203125 899603617 24 80 260 858203137 12 317 7 2 331 145000 12 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 1 899603617 923354825 335 331 (by decide +kernel))
                    (pairRange 1 923354825 968803895 337 335 (by decide +kernel))))
                (joinRange
                  (pairRange 1 968803895 992147521 341 337 (by decide +kernel))
                  (joinRange
                    (maskRange 1 992147521 1035594806 24 80 260 992147521 12 327 7 2 341 145000 13 (by decide +kernel) (by decide +kernel))
                    (pairRange 1 1035594806 1040097767 347 341 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 1 1040097767 1059677401 24 80 260 1040097769 12 333 7 2 347 145000 6 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 1 1059677401 1115255945 349 347 (by decide +kernel))
                    (pairRange 1 1115255945 1141191047 353 349 (by decide +kernel))))
                (joinRange
                  (pairRange 1 1141191047 1194415607 355 353 (by decide +kernel))
                  (joinRange
                    (pairRange 1 1194415607 1221715433 359 355 (by decide +kernel))
                    (pairRange 1 1221715433 1277716321 361 359 (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 1 1277716321 1306427927 365 361 (by decide +kernel))
                  (joinRange
                    (pairRange 1 1306427927 1365300049 367 365 (by decide +kernel))
                    (maskRange 1 1365300049 1382634189 24 80 260 1365300049 12 353 7 2 367 145000 5 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (pairRange 1 1382634189 1395471287 373 367 (by decide +kernel))
                  (joinRange
                    (maskRange 1 1395471287 1442903761 24 80 260 1395471289 12 359 7 2 373 145000 14 (by decide +kernel) (by decide +kernel))
                    (pairRange 1 1442903761 1488990665 377 373 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 1 1488990665 1553896357 379 377 (by decide +kernel))
                  (joinRange
                    (pairRange 1 1553896357 1587133607 383 379 (by decide +kernel))
                    (maskRange 1 1587133607 1635574646 24 80 260 1587133609 12 369 7 2 383 145000 14 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (pairRange 1 1635574646 1655204825 389 383 (by decide +kernel))
                    (maskRange 1 1655204825 1669471441 24 80 260 1655204833 12 375 7 2 389 145000 5 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (pairRange 1 1669471441 1761388081 391 389 (by decide +kernel))
                    (pairRange 1 1761388081 1797892321 395 391 (by decide +kernel)))))))))
      (joinRange
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 1 1797892321 1872600049 397 395 (by decide +kernel))
                  (joinRange
                    (pairRange 1 1872600049 1910815145 401 397 (by decide +kernel))
                    (pairRange 1 1910815145 1988997047 403 401 (by decide +kernel))))
                (joinRange
                  (pairRange 1 1988997047 2028975637 407 403 (by decide +kernel))
                  (joinRange
                    (pairRange 1 2028975637 2110737785 409 407 (by decide +kernel))
                    (maskRange 1 2110737785 2118675045 24 80 260 2110737793 12 395 7 2 409 145000 3 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 1 2118675045 2152533305 415 409 (by decide +kernel))
                  (joinRange
                    (maskRange 1 2152533305 2201547481 24 80 260 2152533313 12 401 7 2 415 145000 15 (by decide +kernel) (by decide +kernel))
                    (pairRange 1 2201547481 2281650049 419 415 (by decide +kernel))))
                (joinRange
                  (pairRange 1 2281650049 2370897287 421 419 (by decide +kernel))
                  (joinRange
                    (pairRange 1 2370897287 2416490161 425 421 (by decide +kernel))
                    (maskRange 1 2416490161 2464796366 24 80 260 2416490161 12 411 7 2 425 145000 14 (by decide +kernel) (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 1 2464796366 2509645433 431 425 (by decide +kernel))
                  (joinRange
                    (maskRange 1 2509645433 2510866081 24 80 260 2509645441 12 417 7 2 431 145000 1 (by decide +kernel) (by decide +kernel))
                    (pairRange 1 2510866081 2654396087 433 431 (by decide +kernel))))
                (joinRange
                  (pairRange 1 2654396087 2805319921 439 437 (by decide +kernel))
                  (joinRange
                    (pairRange 1 2805319921 2962590001 445 443 (by decide +kernel))
                    (pairRange 1 2962590001 3126381785 451 449 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 1 3126381785 3182458985 457 451 (by decide +kernel))
                  (joinRange
                    (maskRange 1 3182458985 3226083961 24 80 260 3182458993 12 443 7 2 457 145000 13 (by decide +kernel) (by decide +kernel))
                    (pairRange 1 3226083961 3355223447 461 457 (by decide +kernel))))
                (joinRange
                  (pairRange 1 3355223447 3474244265 463 461 (by decide +kernel))
                  (joinRange
                    (pairRange 1 3474244265 3534928321 467 463 (by decide +kernel))
                    (maskRange 1 3534928321 3575333246 24 80 260 3534928321 12 453 7 2 467 145000 12 (by decide +kernel) (by decide +kernel)))))))
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 1 3575333246 3658677841 473 467 (by decide +kernel))
                  (joinRange
                    (pairRange 1 3658677841 3850358881 475 473 (by decide +kernel))
                    (pairRange 1 3850358881 4049474807 481 479 (by decide +kernel))))
                (joinRange
                  (pairRange 1 4049474807 4256215433 487 485 (by decide +kernel))
                  (joinRange
                    (pairRange 1 4256215433 4470772967 493 491 (by decide +kernel))
                    (pairRange 1 4470772967 4544062801 499 493 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 1 4544062801 4572396721 24 80 260 4544062801 12 485 7 2 499 145000 9 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 1 4572396721 4769346001 503 499 (by decide +kernel))
                    (pairRange 1 4769346001 4924119545 505 503 (by decide +kernel))))
                (joinRange
                  (pairRange 1 4924119545 5002903895 509 505 (by decide +kernel))
                  (joinRange
                    (maskRange 1 5002903895 5024592902 24 80 260 5002903897 12 495 7 2 509 145000 7 (by decide +kernel) (by decide +kernel))
                    (pairRange 1 5024592902 5163304967 515 509 (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 1 5163304967 5411100049 517 515 (by decide +kernel))
                  (joinRange
                    (pairRange 1 5411100049 5667708961 523 521 (by decide +kernel))
                    (pairRange 1 5667708961 5933338265 529 527 (by decide +kernel))))
                (joinRange
                  (pairRange 1 5933338265 6208196917 535 533 (by decide +kernel))
                  (joinRange
                    (pairRange 1 6208196917 6301903895 541 535 (by decide +kernel))
                    (pairRange 1 6301903895 6589397521 545 541 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 1 6589397521 6886617361 551 547 (by decide +kernel))
                  (joinRange
                    (pairRange 1 6886617361 7090274401 557 551 (by decide +kernel))
                    (pairRange 1 7090274401 7404187847 559 557 (by decide +kernel))))
                (joinRange
                  (joinRange
                    (pairRange 1 7404187847 7728411305 565 563 (by decide +kernel))
                    (pairRange 1 7728411305 8063168087 571 569 (by decide +kernel)))
                  (joinRange
                    (pairRange 1 8063168087 8408683895 577 575 (by decide +kernel))
                    (pairRange 1 8408683895 8526286081 583 577 (by decide +kernel))))))))
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 1 8526286081 8886502487 587 583 (by decide +kernel))
                  (joinRange
                    (pairRange 1 8886502487 9258013865 593 589 (by decide +kernel))
                    (pairRange 1 9258013865 9512078401 599 593 (by decide +kernel))))
                (joinRange
                  (pairRange 1 9512078401 9902935201 601 599 (by decide +kernel))
                  (joinRange
                    (pairRange 1 9902935201 10305715433 607 605 (by decide +kernel))
                    (pairRange 1 10305715433 10720659157 613 611 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 1 10720659157 11148008825 619 617 (by decide +kernel))
                  (joinRange
                    (pairRange 1 11148008825 11293257841 625 619 (by decide +kernel))
                    (pairRange 1 11293257841 11737530049 629 625 (by decide +kernel))))
                (joinRange
                  (pairRange 1 11737530049 12194783225 635 631 (by decide +kernel))
                  (joinRange
                    (pairRange 1 12194783225 12506953895 641 635 (by decide +kernel))
                    (pairRange 1 12506953895 12986399705 643 641 (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 1 12986399705 13479499607 649 647 (by decide +kernel))
                  (joinRange
                    (pairRange 1 13479499607 14158650049 659 655 (by decide +kernel))
                    (pairRange 1 14158650049 14684612327 667 661 (by decide +kernel))))
                (joinRange
                  (pairRange 1 14684612327 15593612161 673 671 (by decide +kernel))
                  (joinRange
                    (pairRange 1 15593612161 16158882481 683 677 (by decide +kernel))
                    (pairRange 1 16158882481 16936315433 689 685 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 1 16936315433 17947165433 697 695 (by decide +kernel))
                  (joinRange
                    (pairRange 1 17947165433 18574995601 703 701 (by decide +kernel))
                    (pairRange 1 18574995601 19437552905 713 709 (by decide +kernel))))
                (joinRange
                  (joinRange
                    (pairRange 1 19437552905 20103923125 719 715 (by decide +kernel))
                    (pairRange 1 20103923125 21252433895 727 725 (by decide +kernel)))
                  (joinRange
                    (pairRange 1 21252433895 22206113041 737 733 (by decide +kernel))
                    (pairRange 1 22206113041 23442930647 745 743 (by decide +kernel)))))))
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 1 23442930647 24469009847 755 751 (by decide +kernel))
                  (joinRange
                    (pairRange 1 24469009847 25260396647 761 757 (by decide +kernel))
                    (pairRange 1 25260396647 26621842117 769 767 (by decide +kernel))))
                (joinRange
                  (pairRange 1 26621842117 28327384561 781 779 (by decide +kernel))
                  (joinRange
                    (pairRange 1 28327384561 29509073705 793 787 (by decide +kernel))
                    (pairRange 1 29509073705 31037728745 799 797 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 1 31037728745 32949644567 811 809 (by decide +kernel))
                  (joinRange
                    (pairRange 1 32949644567 34948559207 823 821 (by decide +kernel))
                    (pairRange 1 34948559207 36330784007 835 829 (by decide +kernel))))
                (joinRange
                  (pairRange 1 36330784007 38115751865 841 839 (by decide +kernel))
                  (joinRange
                    (pairRange 1 38115751865 40343622185 853 851 (by decide +kernel))
                    (pairRange 1 40343622185 42667758721 865 863 (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 1 42667758721 44272012837 877 871 (by decide +kernel))
                  (joinRange
                    (pairRange 1 44272012837 46762687441 887 883 (by decide +kernel))
                    (pairRange 1 46762687441 49357003895 899 895 (by decide +kernel))))
                (joinRange
                  (pairRange 1 49357003895 52057798247 911 907 (by decide +kernel))
                  (joinRange
                    (pairRange 1 52057798247 54867944825 923 919 (by decide +kernel))
                    (pairRange 1 54867944825 57295366745 935 929 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 1 57295366745 60313584721 943 941 (by decide +kernel))
                  (joinRange
                    (pairRange 1 60313584721 63449506745 955 953 (by decide +kernel))
                    (pairRange 1 63449506745 66706153895 967 965 (by decide +kernel))))
                (joinRange
                  (joinRange
                    (pairRange 1 66706153895 70662242345 983 979 (by decide +kernel))
                    (pairRange 1 70662242345 75396115433 997 995 (by decide +kernel)))
                  (joinRange
                    (pairRange 1 75396115433 79729917121 1013 1009 (by decide +kernel))
                    (pairRange 1 79729917121 82283164544 1027 1025 (by decide +kernel)))))))))),
    (joinRange
      (joinRange
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 17 120000000 120633785 201 199 (by decide +kernel))
                  (maskRange 17 120633785 125556985 24 80 260 120633785 12 187 7 2 201 145000 2 (by decide +kernel) (by decide +kernel)))
                (joinRange
                  (maskRange 17 125556985 126150045 24 80 260 125557001 12 191 7 2 0 145000 1 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 17 126150045 131145486 24 80 260 126150065 12 191 7 2 205 145000 2 (by decide +kernel) (by decide +kernel))
                    (pairRange 17 131145486 135853895 207 205 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 17 135853895 136287841 24 80 260 135853913 12 193 7 2 207 145000 1 (by decide +kernel) (by decide +kernel))
                  (pairRange 17 136287841 141233601 209 207 (by decide +kernel)))
                (joinRange
                  (maskRange 17 141233601 141579961 24 80 260 141233609 12 195 7 2 209 145000 1 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 17 141579961 146771521 211 209 (by decide +kernel))
                    (maskRange 17 146771521 147024726 24 80 260 146771537 12 197 7 2 211 145000 1 (by decide +kernel) (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 17 147024726 152470727 213 211 (by decide +kernel))
                  (maskRange 17 152470727 152625045 24 80 260 152470745 12 199 7 2 213 145000 1 (by decide +kernel) (by decide +kernel)))
                (joinRange
                  (pairRange 17 152625045 158334321 215 213 (by decide +kernel))
                  (joinRange
                    (maskRange 17 158334321 164304109 24 80 260 158334329 12 201 7 2 215 145000 2 (by decide +kernel) (by decide +kernel))
                    (pairRange 17 164304109 164365433 219 215 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 17 164365433 170388806 24 80 260 164365433 12 205 7 2 219 145000 2 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 17 170388806 176942887 221 219 (by decide +kernel))
                    (pairRange 17 176942887 183495637 223 221 (by decide +kernel))))
                (joinRange
                  (pairRange 17 183495637 190228727 225 223 (by decide +kernel))
                  (joinRange
                    (pairRange 17 190228727 197145433 227 225 (by decide +kernel))
                    (pairRange 17 197145433 204249065 229 227 (by decide +kernel)))))))
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 17 204249065 210521109 24 80 260 204249065 12 215 7 2 229 145000 2 (by decide +kernel) (by decide +kernel))
                  (pairRange 17 210521109 211542961 233 229 (by decide +kernel)))
                (joinRange
                  (maskRange 17 211542961 217842902 24 80 260 211542977 12 219 7 2 233 145000 2 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 17 217842902 226715041 235 233 (by decide +kernel))
                    (pairRange 17 226715041 234600049 237 235 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 17 234600049 242688967 239 237 (by decide +kernel))
                  (joinRange
                    (pairRange 17 242688967 250985281 241 239 (by decide +kernel))
                    (pairRange 17 250985281 259492505 243 241 (by decide +kernel))))
                (joinRange
                  (maskRange 17 259492505 265864149 24 80 260 259492505 12 229 7 2 243 145000 2 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 17 265864149 268214185 247 243 (by decide +kernel))
                    (maskRange 17 268214185 274580286 24 80 260 268214201 12 233 7 2 247 145000 2 (by decide +kernel) (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 17 274580286 286315237 249 247 (by decide +kernel))
                  (pairRange 17 286315237 295701847 251 249 (by decide +kernel)))
                (joinRange
                  (pairRange 17 295701847 305317385 253 251 (by decide +kernel))
                  (joinRange
                    (pairRange 17 305317385 315165545 255 253 (by decide +kernel))
                    (pairRange 17 315165545 325250049 257 255 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 17 325250049 331462189 24 80 260 325250057 12 243 7 2 257 145000 2 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 17 331462189 335574647 261 257 (by decide +kernel))
                    (maskRange 17 335574647 341739326 24 80 260 335574665 12 247 7 2 261 145000 2 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (pairRange 17 341739326 356959281 263 261 (by decide +kernel))
                  (joinRange
                    (pairRange 17 356959281 368026967 265 263 (by decide +kernel))
                    (pairRange 17 368026967 379350049 267 265 (by decide +kernel))))))))
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 17 379350049 390932425 269 267 (by decide +kernel))
                  (pairRange 17 390932425 402778025 271 269 (by decide +kernel)))
                (joinRange
                  (maskRange 17 402778025 408510045 24 80 260 402778025 12 257 7 2 271 145000 2 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 17 408510045 414890807 275 271 (by decide +kernel))
                    (maskRange 17 414890807 420524246 24 80 260 414890825 12 261 7 2 275 145000 2 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 17 420524246 439933895 277 275 (by decide +kernel))
                  (pairRange 17 439933895 452872265 279 277 (by decide +kernel)))
                (joinRange
                  (pairRange 17 452872265 466093945 281 279 (by decide +kernel))
                  (joinRange
                    (pairRange 17 466093945 479603041 283 281 (by decide +kernel))
                    (pairRange 17 479603041 493403687 285 283 (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 17 493403687 498268389 24 80 260 493403705 12 271 7 2 285 145000 2 (by decide +kernel) (by decide +kernel))
                  (pairRange 17 498268389 507500049 289 285 (by decide +kernel)))
                (joinRange
                  (maskRange 17 507500049 512205126 24 80 260 507500057 12 275 7 2 289 145000 2 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 17 512205126 536596727 291 289 (by decide +kernel))
                    (pairRange 17 536596727 551605521 293 291 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 17 551605521 566926985 295 293 (by decide +kernel))
                  (joinRange
                    (pairRange 17 566926985 582565433 297 295 (by decide +kernel))
                    (pairRange 17 582565433 598525207 299 297 (by decide +kernel))))
                (joinRange
                  (maskRange 17 598525207 602063749 24 80 260 598525217 12 285 7 2 299 145000 2 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 17 602063749 614810677 303 299 (by decide +kernel))
                    (maskRange 17 614810677 618117902 24 80 260 614810681 12 289 7 2 303 145000 1 (by decide +kernel) (by decide +kernel)))))))
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 17 618117902 648376345 305 303 (by decide +kernel))
                  (pairRange 17 648376345 665665433 307 305 (by decide +kernel)))
                (joinRange
                  (pairRange 17 665665433 683298001 309 307 (by decide +kernel))
                  (joinRange
                    (pairRange 17 683298001 701278567 311 309 (by decide +kernel))
                    (pairRange 17 701278567 719611681 313 311 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 17 719611681 721288509 24 80 260 719611697 12 299 7 2 313 145000 1 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 17 721288509 738301921 317 313 (by decide +kernel))
                    (maskRange 17 738301921 739664366 24 80 260 738301937 12 303 7 2 317 145000 1 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (pairRange 17 739664366 776772241 319 317 (by decide +kernel))
                  (joinRange
                    (pairRange 17 776772241 796561625 321 319 (by decide +kernel))
                    (pairRange 17 796561625 816726745 323 321 (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 17 816726745 858203125 327 325 (by decide +kernel))
                  (pairRange 17 858203125 879523927 331 327 (by decide +kernel)))
                (joinRange
                  (pairRange 17 879523927 923354825 333 331 (by decide +kernel))
                  (joinRange
                    (pairRange 17 923354825 968803895 337 335 (by decide +kernel))
                    (pairRange 17 968803895 1015910481 341 339 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 17 1015910481 1040097767 345 341 (by decide +kernel))
                  (joinRange
                    (pairRange 17 1040097767 1089765433 347 345 (by decide +kernel))
                    (pairRange 17 1089765433 1141191047 351 349 (by decide +kernel))))
                (joinRange
                  (pairRange 17 1141191047 1194415607 355 353 (by decide +kernel))
                  (joinRange
                    (pairRange 17 1194415607 1221715433 359 355 (by decide +kernel))
                    (pairRange 17 1221715433 1277716321 361 359 (by decide +kernel)))))))))
      (joinRange
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 17 1277716321 1335620721 365 363 (by decide +kernel))
                  (pairRange 17 1335620721 1395471287 369 367 (by decide +kernel)))
                (joinRange
                  (pairRange 17 1395471287 1426139841 373 369 (by decide +kernel))
                  (joinRange
                    (pairRange 17 1426139841 1488990665 375 373 (by decide +kernel))
                    (pairRange 17 1488990665 1553896357 379 377 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 17 1553896357 1620901225 383 381 (by decide +kernel))
                  (pairRange 17 1620901225 1655204825 387 383 (by decide +kernel)))
                (joinRange
                  (pairRange 17 1655204825 1725442567 389 387 (by decide +kernel))
                  (joinRange
                    (pairRange 17 1725442567 1797892321 393 391 (by decide +kernel))
                    (pairRange 17 1797892321 1872600049 397 395 (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 17 1872600049 1910815145 401 397 (by decide +kernel))
                  (pairRange 17 1910815145 1988997047 403 401 (by decide +kernel)))
                (joinRange
                  (pairRange 17 1988997047 2069553895 407 405 (by decide +kernel))
                  (joinRange
                    (pairRange 17 2069553895 2152533305 411 409 (by decide +kernel))
                    (pairRange 17 2152533305 2194946481 415 411 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 17 2194946481 2281650049 417 415 (by decide +kernel))
                  (joinRange
                    (pairRange 17 2281650049 2370897287 421 419 (by decide +kernel))
                    (pairRange 17 2370897287 2462737465 425 423 (by decide +kernel))))
                (joinRange
                  (pairRange 17 2462737465 2509645433 429 425 (by decide +kernel))
                  (joinRange
                    (pairRange 17 2509645433 2605468437 431 429 (by decide +kernel))
                    (pairRange 17 2605468437 2754315433 437 435 (by decide +kernel)))))))
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 17 2754315433 2857029527 443 439 (by decide +kernel))
                  (pairRange 17 2857029527 3016453895 447 445 (by decide +kernel)))
                (joinRange
                  (pairRange 17 3016453895 3182458985 453 451 (by decide +kernel))
                  (joinRange
                    (pairRange 17 3182458985 3355223447 459 457 (by decide +kernel))
                    (pairRange 17 3355223447 3534928321 465 463 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 17 3534928321 3658677841 471 467 (by decide +kernel))
                  (joinRange
                    (pairRange 17 3658677841 3850358881 475 473 (by decide +kernel))
                    (pairRange 17 3850358881 4049474807 481 479 (by decide +kernel))))
                (joinRange
                  (pairRange 17 4049474807 4256215433 487 485 (by decide +kernel))
                  (joinRange
                    (pairRange 17 4256215433 4470772967 493 491 (by decide +kernel))
                    (pairRange 17 4470772967 4618250049 499 495 (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 17 4618250049 4846269385 503 501 (by decide +kernel))
                  (pairRange 17 4846269385 5082629877 509 507 (by decide +kernel)))
                (joinRange
                  (pairRange 17 5082629877 5327532505 515 513 (by decide +kernel))
                  (joinRange
                    (pairRange 17 5327532505 5581180641 521 519 (by decide +kernel))
                    (pairRange 17 5581180641 5755239527 527 523 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 17 5755239527 6023921945 531 529 (by decide +kernel))
                  (joinRange
                    (pairRange 17 6023921945 6301903895 537 535 (by decide +kernel))
                    (pairRange 17 6301903895 6687379447 545 543 (by decide +kernel))))
                (joinRange
                  (pairRange 17 6687379447 6987889447 551 549 (by decide +kernel))
                  (joinRange
                    (pairRange 17 6987889447 7404187847 559 557 (by decide +kernel))
                    (pairRange 17 7404187847 7728411305 565 563 (by decide +kernel))))))))
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 17 7728411305 8177133361 573 571 (by decide +kernel))
                  (pairRange 17 8177133361 8526286081 579 577 (by decide +kernel)))
                (joinRange
                  (pairRange 17 8526286081 9009073125 587 585 (by decide +kernel))
                  (joinRange
                    (pairRange 17 9009073125 9384401305 593 591 (by decide +kernel))
                    (pairRange 17 9384401305 9902935201 601 599 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 17 9902935201 10305715433 607 605 (by decide +kernel))
                  (joinRange
                    (pairRange 17 10305715433 10861718567 615 613 (by decide +kernel))
                    (pairRange 17 10861718567 11293257841 621 619 (by decide +kernel))))
                (joinRange
                  (pairRange 17 11293257841 11888493127 629 627 (by decide +kernel))
                  (joinRange
                    (pairRange 17 11888493127 12350128825 635 633 (by decide +kernel))
                    (pairRange 17 12350128825 12986399705 643 641 (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 17 12986399705 13479499607 649 647 (by decide +kernel))
                  (pairRange 17 13479499607 14332373785 659 657 (by decide +kernel)))
                (joinRange
                  (pairRange 17 14332373785 15225094025 669 667 (by decide +kernel))
                  (joinRange
                    (pairRange 17 15225094025 15968780049 677 675 (by decide +kernel))
                    (pairRange 17 15968780049 16936315433 687 685 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 17 16936315433 17947165433 697 695 (by decide +kernel))
                  (joinRange
                    (pairRange 17 17947165433 18787887361 705 703 (by decide +kernel))
                    (pairRange 17 18787887361 19879926167 715 713 (by decide +kernel))))
                (joinRange
                  (pairRange 17 19879926167 21018892881 725 723 (by decide +kernel))
                  (joinRange
                    (pairRange 17 21018892881 21964744487 733 731 (by decide +kernel))
                    (pairRange 17 21964744487 23191534197 743 741 (by decide +kernel)))))))
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 17 23191534197 24469009847 753 751 (by decide +kernel))
                  (pairRange 17 24469009847 25798548665 765 761 (by decide +kernel)))
                (joinRange
                  (pairRange 17 25798548665 27464685065 775 773 (by decide +kernel))
                  (joinRange
                    (pairRange 17 27464685065 29210250049 787 785 (by decide +kernel))
                    (pairRange 17 29210250049 31037728745 799 797 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 17 31037728745 32949644567 811 809 (by decide +kernel))
                  (joinRange
                    (pairRange 17 32949644567 34948559207 823 821 (by decide +kernel))
                    (pairRange 17 34948559207 36682653441 835 831 (by decide +kernel))))
                (joinRange
                  (pairRange 17 36682653441 38847846247 845 843 (by decide +kernel))
                  (joinRange
                    (pairRange 17 38847846247 41107503895 857 855 (by decide +kernel))
                    (pairRange 17 41107503895 43464334825 869 867 (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 17 43464334825 46340453687 883 881 (by decide +kernel))
                  (pairRange 17 46340453687 49357003895 897 895 (by decide +kernel)))
                (joinRange
                  (pairRange 17 49357003895 52518483921 911 909 (by decide +kernel))
                  (joinRange
                    (pairRange 17 52518483921 55829463157 925 923 (by decide +kernel))
                    (pairRange 17 55829463157 59294581921 939 937 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (pairRange 17 59294581921 62918551447 953 951 (by decide +kernel))
                  (joinRange
                    (pairRange 17 62918551447 66706153895 967 965 (by decide +kernel))
                    (pairRange 17 66706153895 71241438025 983 981 (by decide +kernel))))
                (joinRange
                  (pairRange 17 71241438025 76004145545 999 997 (by decide +kernel))
                  (joinRange
                    (pairRange 17 76004145545 80363949127 1013 1011 (by decide +kernel))
                    (pairRange 17 80363949127 82283164544 1027 1025 (by decide +kernel)))))))))),
    (joinRange
      (joinRange
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 9 120000000 125556985 24 80 260 120000009 14 171 5 6 201 145000 2 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 9 125556985 131145486 24 80 260 125556993 14 177 5 6 0 145000 2 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 131145486 141233601 24 80 260 131145489 14 177 5 6 207 145000 3 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 141233601 147024726 24 80 260 141233601 15 177 6 6 0 145000 2 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 147024726 158334321 24 80 260 147024729 14 183 5 6 213 145000 4 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 9 158334321 164304109 24 80 260 158334321 15 183 6 6 0 145000 2 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 164304109 176942887 24 80 260 164304129 14 189 5 6 219 145000 4 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (maskRange 9 176942887 183063617 24 80 260 176942889 15 189 6 6 0 145000 2 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 9 183063617 197145433 24 80 260 183063633 14 195 5 6 225 145000 5 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 197145433 225354041 24 80 260 197145441 15 195 6 6 0 145000 9 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 225354041 242688967 24 80 260 225354057 14 207 5 6 237 145000 5 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 242688967 249056029 24 80 260 242688969 18 207 6 6 0 145000 2 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 9 249056029 268214185 24 80 260 249056049 15 207 6 6 243 145000 6 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 268214185 274580286 24 80 260 268214193 15 213 6 6 0 145000 2 (by decide +kernel) (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 9 274580286 295701847 24 80 260 274580289 14 219 5 6 249 145000 7 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 9 295701847 302017902 24 80 260 295701849 15 219 6 6 0 145000 2 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 302017902 325250049 24 80 260 302017905 14 225 5 6 255 145000 7 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 325250049 331462189 24 80 260 325250049 15 225 6 6 0 145000 2 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 331462189 356959281 24 80 260 331462209 14 231 5 6 261 145000 8 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 9 356959281 363008681 24 80 260 356959281 15 231 6 6 0 145000 2 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 363008681 390932425 24 80 260 363008697 14 237 5 6 267 145000 9 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (joinRange
                    (maskRange 9 390932425 432801521 24 80 260 390932433 15 237 6 6 0 145000 13 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 432801521 466093945 24 80 260 432801537 14 249 5 6 279 145000 10 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 9 466093945 471250045 24 80 260 466093953 15 249 6 6 0 145000 2 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 471250045 507500049 24 80 260 471250065 14 255 5 6 285 145000 11 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 507500049 512205126 24 80 260 507500049 15 255 6 6 0 145000 2 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 512205126 551605521 24 80 260 512205129 14 261 5 6 291 145000 12 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 9 551605521 555773406 24 80 260 551605521 14 267 5 6 0 145000 2 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 555773406 598525207 24 80 260 555773409 14 267 5 6 297 145000 13 (by decide +kernel) (by decide +kernel)))))))
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 9 598525207 602063749 24 80 260 598525209 18 267 6 6 0 145000 2 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 9 602063749 648376345 24 80 260 602063769 15 267 6 6 303 145000 14 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 648376345 651187241 24 80 260 648376353 18 273 6 6 0 145000 1 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 651187241 701278567 24 80 260 651187257 14 279 5 6 309 145000 15 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 701278567 758389121 24 80 260 701278569 15 279 6 6 0 145000 17 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 9 758389121 816700789 24 80 260 758389137 14 291 5 6 321 145000 17 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 816700789 816726745 327 321 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (joinRange
                    (maskRange 9 816726745 878312166 24 80 260 816726753 14 297 5 6 327 145000 18 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 878312166 879523927 333 327 (by decide +kernel)))
                  (joinRange
                    (maskRange 9 879523927 943345446 24 80 260 879523929 14 303 5 6 333 145000 19 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 943345446 945874641 339 333 (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 945874641 1011925045 24 80 260 945874641 15 303 6 6 339 145000 19 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 1011925045 1015910481 345 339 (by decide +kernel)))
                  (joinRange
                    (maskRange 9 1015910481 1084177601 24 80 260 1015910481 15 309 6 6 345 145000 20 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 1084177601 1089765433 351 345 (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 9 1089765433 1167575877 24 80 260 1089765441 14 321 5 6 351 145000 23 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 9 1167575877 1240219241 24 80 260 1167575889 18 327 6 6 0 145000 21 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 1240219241 1324272709 24 80 260 1240219257 14 333 5 6 363 145000 25 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (pairRange 9 1324272709 1335620721 369 363 (by decide +kernel))
                    (maskRange 9 1335620721 1412527902 24 80 260 1335620721 15 333 6 6 369 145000 23 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (pairRange 9 1412527902 1426139841 375 369 (by decide +kernel))
                    (maskRange 9 1426139841 1505122566 24 80 260 1426139841 14 345 5 6 375 145000 23 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (joinRange
                    (pairRange 9 1505122566 1521183895 381 375 (by decide +kernel))
                    (maskRange 9 1521183895 1602196669 24 80 260 1521183897 15 345 6 6 381 145000 24 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (pairRange 9 1602196669 1620901225 387 381 (by decide +kernel))
                    (maskRange 9 1620901225 1703892401 24 80 260 1620901233 14 357 5 6 387 145000 24 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (pairRange 9 1703892401 1725442567 393 387 (by decide +kernel))
                    (maskRange 9 1725442567 1834961047 24 80 260 1725442569 14 363 5 6 393 145000 32 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 9 1834961047 1921728617 24 80 260 1834961049 15 369 6 6 0 145000 25 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 1921728617 2038164589 24 80 260 1921728633 15 369 6 6 405 145000 34 (by decide +kernel) (by decide +kernel))))))))
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 9 2038164589 2069553895 411 405 (by decide +kernel))
                  (joinRange
                    (maskRange 9 2069553895 2159813166 24 80 260 2069553897 14 381 5 6 411 145000 26 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 2159813166 2194946481 417 411 (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 2194946481 2286827646 24 80 260 2194946481 14 387 5 6 417 145000 27 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 2286827646 2325952641 423 417 (by decide +kernel)))
                  (joinRange
                    (maskRange 9 2325952641 2419363549 24 80 260 2325952641 14 393 5 6 423 145000 27 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 2419363549 2462737465 429 423 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (joinRange
                    (maskRange 9 2462737465 2557578617 24 80 260 2462737473 14 399 5 6 429 145000 28 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 2557578617 2605468437 435 429 (by decide +kernel)))
                  (joinRange
                    (maskRange 9 2605468437 2754315433 24 80 260 2605468449 15 399 6 6 435 145000 43 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 2754315433 2841315441 24 80 260 2754315441 15 411 6 6 0 145000 25 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 2841315441 2851688321 24 80 260 2841315441 15 411 6 6 0 145000 3 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 2851688321 3007909549 24 80 260 2851688337 15 411 6 6 447 145000 45 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (pairRange 9 3007909549 3071048961 453 447 (by decide +kernel))
                    (maskRange 9 3071048961 3170463126 24 80 260 3071048961 14 423 5 6 453 145000 29 (by decide +kernel) (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 9 3170463126 3239287207 459 453 (by decide +kernel))
                  (joinRange
                    (maskRange 9 3239287207 3339517902 24 80 260 3239287209 14 429 5 6 459 145000 29 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 3339517902 3414344905 465 459 (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 3414344905 3515244949 24 80 260 3414344913 15 429 6 6 465 145000 29 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 3515244949 3596403895 471 465 (by decide +kernel)))
                  (joinRange
                    (maskRange 9 3596403895 3697817561 24 80 260 3596403897 15 435 6 6 471 145000 30 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 3697817561 3785648407 477 471 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (joinRange
                    (maskRange 9 3785648407 3952688409 24 80 260 3785648409 14 447 5 6 477 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 3952688409 3982265065 24 80 260 3952688409 15 441 6 6 477 145000 9 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 9 3982265065 4069265073 24 80 260 3982265073 18 453 6 6 0 145000 25 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 4069265073 4084203761 24 80 260 4069265073 15 453 6 6 0 145000 5 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 4084203761 4251243777 24 80 260 4084203777 14 459 5 6 489 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 4251243777 4288375045 24 80 260 4251243777 14 459 5 6 489 145000 11 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (pairRange 9 4288375045 4398373281 495 489 (by decide +kernel))
                    (maskRange 9 4398373281 4500107286 24 80 260 4398373281 14 465 5 6 495 145000 30 (by decide +kernel) (by decide +kernel)))))))
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 9 4500107286 4618250049 501 495 (by decide +kernel))
                  (joinRange
                    (maskRange 9 4618250049 4719584886 24 80 260 4618250049 14 471 5 6 501 145000 30 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 4719584886 4846269385 507 501 (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 4846269385 4946994469 24 80 260 4846269393 14 477 5 6 507 145000 29 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 4946994469 5082629877 513 507 (by decide +kernel)))
                  (joinRange
                    (maskRange 9 5082629877 5182524881 24 80 260 5082629889 15 477 6 6 513 145000 29 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 5182524881 5327532505 519 513 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (joinRange
                    (maskRange 9 5327532505 5494572513 24 80 260 5327532513 15 483 6 6 519 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 5494572513 5581180641 24 80 260 5494572513 15 483 6 6 519 145000 25 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 9 5581180641 5668180641 24 80 260 5581180641 15 495 6 6 0 145000 25 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 5668180641 5678714681 24 80 260 5668180641 18 495 6 6 0 145000 4 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 5678714681 5845754697 24 80 260 5678714697 14 501 5 6 531 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 5845754697 5939762869 24 80 260 5845754697 14 501 5 6 531 145000 28 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (pairRange 9 5939762869 6115538887 537 531 (by decide +kernel))
                    (maskRange 9 6115538887 6209709486 24 80 260 6115538889 15 501 6 6 537 145000 28 (by decide +kernel) (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 9 6209709486 6396667705 543 537 (by decide +kernel))
                  (joinRange
                    (maskRange 9 6396667705 6488754486 24 80 260 6396667713 14 513 5 6 543 145000 27 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 6488754486 6687379447 549 543 (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 6687379447 6777100045 24 80 260 6687379449 15 513 6 6 549 145000 26 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 6777100045 6987889447 555 549 (by decide +kernel)))
                  (joinRange
                    (maskRange 9 6987889447 7074950561 24 80 260 6987889449 15 519 6 6 555 145000 26 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 7074950561 7298415433 561 555 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (joinRange
                    (maskRange 9 7298415433 7465455441 24 80 260 7298415441 15 525 6 6 561 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 7465455441 7619177527 24 80 260 7465455441 15 525 6 6 561 145000 45 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 9 7619177527 7699995161 24 80 260 7619177529 18 537 6 6 0 145000 24 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 7699995161 7867035177 24 80 260 7699995177 15 537 6 6 573 145000 48 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 7867035177 8027609149 24 80 260 7867035177 15 537 6 6 573 145000 47 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 8027609149 8292302481 579 573 (by decide +kernel)))
                  (joinRange
                    (maskRange 9 8292302481 8365567902 24 80 260 8292302481 15 543 6 6 579 145000 22 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 8365567902 8645117545 585 579 (by decide +kernel)))))))))
      (joinRange
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 9 8645117545 8714086926 24 80 260 8645117553 15 549 6 6 585 145000 20 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (pairRange 9 8714086926 9009073125 591 585 (by decide +kernel))
                    (maskRange 9 9009073125 9073383949 24 80 260 9009073137 14 561 5 6 591 145000 19 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (pairRange 9 9073383949 9384401305 597 591 (by decide +kernel))
                    (maskRange 9 9384401305 9443678921 24 80 260 9384401313 15 561 6 6 597 145000 18 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (pairRange 9 9443678921 9771336561 603 597 (by decide +kernel))
                    (maskRange 9 9771336561 9938376561 24 80 260 9771336561 15 567 6 6 603 145000 48 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (joinRange
                    (maskRange 9 9938376561 10105416561 24 80 260 9938376561 15 567 6 6 603 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 10105416561 10170115761 24 80 260 10105416561 15 567 6 6 603 145000 19 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 9 10170115761 10218153617 24 80 260 10170115761 15 579 6 6 0 145000 14 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 10218153617 10385193633 24 80 260 10218153633 15 579 6 6 615 145000 48 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 10385193633 10552233633 24 80 260 10385193633 14 585 5 6 615 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 10552233633 10622784349 24 80 260 10552233633 15 579 6 6 615 145000 21 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (pairRange 9 10622784349 11004165433 621 615 (by decide +kernel))
                    (maskRange 9 11004165433 11039315046 24 80 260 11004165441 14 591 5 6 621 145000 11 (by decide +kernel) (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 9 11039315046 11439921607 627 621 (by decide +kernel))
                  (joinRange
                    (maskRange 9 11439921607 11467976766 24 80 260 11439921609 15 591 6 6 627 145000 9 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 11467976766 11888493127 633 627 (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 11888493127 11909002789 24 80 260 11888493129 14 603 5 6 633 145000 6 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 11909002789 12350128825 639 633 (by decide +kernel)))
                  (joinRange
                    (maskRange 9 12350128825 12362628617 24 80 260 12350128833 14 609 5 6 639 145000 4 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 12362628617 12825079927 645 639 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (joinRange
                    (maskRange 9 12825079927 12992119929 24 80 260 12825079929 14 615 5 6 645 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 12992119929 13159159929 24 80 260 12992119929 15 609 6 6 645 145000 48 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 9 13159159929 13308632801 24 80 260 13159159929 15 609 6 6 645 145000 43 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 13308632801 13313600049 657 645 (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 13313600049 13480640049 24 80 260 13313600049 15 621 6 6 657 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 13480640049 13647680049 24 80 260 13480640049 18 621 6 6 657 145000 48 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 9 13647680049 13801493269 24 80 260 13647680049 14 627 5 6 657 145000 45 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 13801493269 14332373785 663 657 (by decide +kernel)))))))
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 9 14332373785 14863146597 669 663 (by decide +kernel))
                  (joinRange
                    (pairRange 9 14863146597 15408526825 675 669 (by decide +kernel))
                    (pairRange 9 15408526825 15968780049 681 675 (by decide +kernel))))
                (joinRange
                  (joinRange
                    (pairRange 9 15968780049 16544174241 687 681 (by decide +kernel))
                    (maskRange 9 16544174241 16711214241 24 80 260 16544174241 15 651 6 6 687 145000 48 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 9 16711214241 16878254241 24 80 260 16711214241 19 645 7 6 687 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 16878254241 17045294241 24 80 260 16878254241 15 651 6 6 687 145000 48 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (joinRange
                    (maskRange 9 17045294241 17052209801 24 80 260 17045294241 14 657 5 6 687 145000 2 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 17052209801 17134979767 699 687 (by decide +kernel)))
                  (joinRange
                    (maskRange 9 17134979767 17302019769 24 80 260 17134979769 15 663 6 6 699 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 17302019769 17469059769 24 80 260 17302019769 14 669 5 6 699 145000 48 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 17469059769 17636099769 24 80 260 17469059769 15 663 6 6 699 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 17636099769 17645275045 24 80 260 17636099769 14 669 5 6 699 145000 3 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (pairRange 9 17645275045 18363918247 705 699 (by decide +kernel))
                    (pairRange 9 18363918247 19002603895 711 705 (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 9 19002603895 19657806265 717 711 (by decide +kernel))
                  (joinRange
                    (pairRange 9 19657806265 20329807687 723 717 (by decide +kernel))
                    (pairRange 9 20329807687 21018892881 729 723 (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 21018892881 21185932881 24 80 260 21018892881 15 693 6 6 729 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 21185932881 21352972881 24 80 260 21185932881 15 693 6 6 729 145000 48 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 9 21352972881 21520012881 24 80 260 21352972881 15 693 6 6 729 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 21520012881 21534996041 24 80 260 21520012881 14 699 5 6 729 145000 5 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (joinRange
                    (pairRange 9 21534996041 21725348961 741 729 (by decide +kernel))
                    (maskRange 9 21725348961 21892388961 24 80 260 21725348961 15 705 6 6 741 145000 48 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 9 21892388961 22059428961 24 80 260 21892388961 15 705 6 6 741 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 22059428961 22226468961 24 80 260 22059428961 14 711 5 6 741 145000 48 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 22226468961 22241003149 24 80 260 22226468961 14 711 5 6 741 145000 5 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 22241003149 23191534197 747 741 (by decide +kernel)))
                  (joinRange
                    (pairRange 9 23191534197 23951849545 753 747 (by decide +kernel))
                    (pairRange 9 23951849545 24730708161 759 753 (by decide +kernel))))))))
        (joinRange
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 9 24730708161 25528409121 765 759 (by decide +kernel))
                  (joinRange
                    (pairRange 9 25528409121 26345253895 771 765 (by decide +kernel))
                    (maskRange 9 26345253895 26512293897 24 80 260 26345253897 15 735 6 6 771 145000 48 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 26512293897 26679333897 24 80 260 26512293897 15 735 6 6 771 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 26679333897 26846373897 24 80 260 26679333897 19 729 7 6 771 145000 48 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 9 26846373897 26848437281 24 80 260 26846373897 15 735 6 6 771 145000 1 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 26848437281 27181546345 783 771 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (joinRange
                    (maskRange 9 27181546345 27348586353 24 80 260 27181546353 15 747 6 6 783 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 27348586353 27515626353 24 80 260 27348586353 15 747 6 6 783 145000 48 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 9 27515626353 27680885389 24 80 260 27515626353 18 747 6 6 783 145000 48 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 27680885389 28913701687 789 783 (by decide +kernel))))
                (joinRange
                  (joinRange
                    (pairRange 9 28913701687 29810184265 795 789 (by decide +kernel))
                    (pairRange 9 29810184265 30727353895 801 795 (by decide +kernel)))
                  (joinRange
                    (pairRange 9 30727353895 31665526401 807 801 (by decide +kernel))
                    (pairRange 9 31665526401 32625020001 813 807 (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (maskRange 9 32625020001 32792060001 24 80 260 32625020001 15 777 6 6 813 145000 48 (by decide +kernel) (by decide +kernel))
                  (joinRange
                    (maskRange 9 32792060001 32959100001 24 80 260 32792060001 15 777 6 6 813 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 32959100001 33089313617 24 80 260 32959100001 19 771 7 6 813 145000 38 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (pairRange 9 33089313617 33606155305 825 813 (by decide +kernel))
                    (maskRange 9 33606155305 33773195313 24 80 260 33606155313 15 789 6 6 825 145000 48 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 9 33773195313 33940235313 24 80 260 33773195313 15 789 6 6 825 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 33940235313 34062463909 24 80 260 33940235313 18 789 6 6 825 145000 36 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (joinRange
                    (pairRange 9 34062463909 35634645433 831 825 (by decide +kernel))
                    (pairRange 9 35634645433 36682653441 837 831 (by decide +kernel)))
                  (joinRange
                    (pairRange 9 36682653441 37753609521 843 837 (by decide +kernel))
                    (pairRange 9 37753609521 38847846247 849 843 (by decide +kernel))))
                (joinRange
                  (joinRange
                    (pairRange 9 38847846247 39965698585 855 849 (by decide +kernel))
                    (maskRange 9 39965698585 40132738593 24 80 260 39965698593 19 813 7 6 855 145000 48 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 9 40132738593 40299778593 24 80 260 40132738593 15 819 6 6 855 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 40299778593 40359739481 24 80 260 40299778593 18 819 6 6 855 145000 18 (by decide +kernel) (by decide +kernel)))))))
          (joinRange
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 9 40359739481 41107503895 867 855 (by decide +kernel))
                  (joinRange
                    (maskRange 9 41107503895 41274543897 24 80 260 41107503897 15 831 6 6 867 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 41274543897 41441583897 24 80 260 41274543897 15 831 6 6 867 145000 48 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (maskRange 9 41441583897 41488615189 24 80 260 41441583897 15 831 6 6 867 145000 14 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 41488615189 43464334825 873 867 (by decide +kernel)))
                  (joinRange
                    (pairRange 9 43464334825 44680047127 879 873 (by decide +kernel))
                    (pairRange 9 44680047127 45921085761 885 879 (by decide +kernel)))))
              (joinRange
                (joinRange
                  (joinRange
                    (pairRange 9 45921085761 47187800049 891 885 (by decide +kernel))
                    (pairRange 9 47187800049 48480541705 897 891 (by decide +kernel)))
                  (joinRange
                    (maskRange 9 48480541705 48647581713 24 80 260 48480541713 22 849 8 6 897 145000 48 (by decide +kernel) (by decide +kernel))
                    (maskRange 9 48647581713 48767163641 24 80 260 48647581713 19 855 7 6 897 145000 35 (by decide +kernel) (by decide +kernel))))
                (joinRange
                  (joinRange
                    (pairRange 9 48767163641 49799664837 909 897 (by decide +kernel))
                    (maskRange 9 49799664837 49966704849 24 80 260 49799664849 15 873 6 6 909 145000 48 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (maskRange 9 49966704849 50067550045 24 80 260 49966704849 15 873 6 6 909 145000 29 (by decide +kernel) (by decide +kernel))
                    (pairRange 9 50067550045 52518483921 915 909 (by decide +kernel))))))
            (joinRange
              (joinRange
                (joinRange
                  (pairRange 9 52518483921 53918900049 921 915 (by decide +kernel))
                  (joinRange
                    (pairRange 9 53918900049 55347138007 927 921 (by decide +kernel))
                    (pairRange 9 55347138007 56803563865 933 927 (by decide +kernel))))
                (joinRange
                  (joinRange
                    (pairRange 9 56803563865 58288546087 939 933 (by decide +kernel))
                    (maskRange 9 58288546087 58424369201 24 80 260 58288546089 19 897 7 6 939 145000 40 (by decide +kernel) (by decide +kernel)))
                  (joinRange
                    (pairRange 9 58424369201 59802455527 951 939 (by decide +kernel))
                    (maskRange 9 59802455527 59912813629 24 80 260 59802455529 19 909 7 6 951 145000 32 (by decide +kernel) (by decide +kernel)))))
              (joinRange
                (joinRange
                  (joinRange
                    (pairRange 9 59912813629 62918551447 957 951 (by decide +kernel))
                    (pairRange 9 62918551447 64521491601 963 957 (by decide +kernel)))
                  (joinRange
                    (pairRange 9 64521491601 66154866321 969 963 (by decide +kernel))
                    (pairRange 9 66154866321 69514453125 981 975 (by decide +kernel))))
                (joinRange
                  (joinRange
                    (pairRange 9 69514453125 71241438025 993 981 (by decide +kernel))
                    (pairRange 9 71241438025 74791740801 999 993 (by decide +kernel)))
                  (joinRange
                    (pairRange 9 74791740801 78473115433 1011 1005 (by decide +kernel))
                    (pairRange 9 78473115433 82283164544 1023 1017 (by decide +kernel))))))))))⟩

end Paint

theorem OMA.solution : type_of% @OMA.S_oeis_a275344.main := by
  intro n
  exact Paint.solve Paint.covered n
