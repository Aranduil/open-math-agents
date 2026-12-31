import OMAReductions.R_arxiv_2506_06463_R3
import Mathlib
/- SPDX-License-Identifier: Apache-2.0
Adapted from Luca Blanchi, Counting Integer Matrices with Reducible Characteristic Polynomial,
https://github.com/LucaBlanchi/lean-formalizations/tree/c48eacade13c3901a1010acc58654679f5a340cb/reducible-integer-matrices
Selected results, combined and ported to Lean 4.33.1 with new counting comparisons.
Matrix measurability adapted from Mathlib, copyright (c) 2026 Gaëtan Serré.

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
section
set_option maxHeartbeats 1100000 in
theorem Measurable.of_eval {α δ : Type*} [MeasurableSpace α] {X : δ → Type*}
    [∀ i, MeasurableSpace (X i)] {f : α → ∀ i, X i} (h : ∀ i, Measurable (fun x => f x i)) :
    Measurable f := measurable_pi_iff.mpr h
namespace Matrix

section MeasurableSpace

variable {m n α : Type*} [MeasurableSpace α]

set_option maxHeartbeats 1100000 in
instance : MeasurableSpace (Matrix m n α) := inferInstanceAs <| MeasurableSpace (m → n → α)

variable {β : Type*} [MeasurableSpace β]

set_option maxHeartbeats 1100000 in
lemma _root_.Measurable.eval_matrix {i : m} {j : n} {M : β → Matrix m n α} (hM : Measurable M) :
    Measurable (M · i j) := hM.eval.eval

set_option maxHeartbeats 1100000 in
lemma _root_.Measurable.of_eval_matrix (M : β → Matrix m n α)
    (hM : ∀ i j, Measurable (M · i j)) : Measurable M :=
  .of_eval (fun i ↦ .of_eval fun j ↦ hM i j)

set_option maxHeartbeats 1100000 in
protected lemma measurable_iff {M : β → Matrix m n α} :
    Measurable M ↔ ∀ i j, Measurable (M · i j) where
  mp h _ _ := h.eval_matrix
  mpr h := Measurable.of_eval_matrix M h

set_option maxHeartbeats 1100000 in
protected lemma measurable_apply {i : m} {j : n} :
    Measurable (fun M : Matrix m n α ↦ M i j) := measurable_id.eval_matrix

end MeasurableSpace

variable (m n α : Type*) [MeasurableSpace α]

set_option maxHeartbeats 1100000 in
instance [Countable m] [Countable n] [TopologicalSpace α] [SecondCountableTopology α]
  [BorelSpace α] : BorelSpace (Matrix m n α) := inferInstanceAs <| BorelSpace (m → n → α)

end Matrix
end
section -- IntegralFrobenius
open NumberField
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem exists_integral_frobenius (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (p : ℕ) [Fact p.Prime] :
    ∃ (ρ : 𝓞 K →+* AlgebraicClosure (ZMod p)) (g : Gal(K/ℚ)), ∀ x, ρ (g • x) = ρ x ^ p := by
  obtain ⟨Q, hQ, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := 𝓞 K) (Ideal.span {(p : ℤ)}) (fun x ↦ by simp +contextual)
  have he : Q.under ℤ = Ideal.span {(p : ℤ)} := e
  have hp : (p : 𝓞 K) ∈ Q := by
    have h : (p : ℤ) ∈ Q.under ℤ := he ▸ Ideal.subset_span (by simp)
    simpa [Ideal.mem_under] using h
  have hn : Q ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hp
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp
  have : Ring.HasFiniteQuotients (𝓞 K) := .of_module_finite ℤ _
  have : Finite (𝓞 K ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hn
  have := IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) Q
  let : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
  let : CharP (𝓞 K ⧸ Q) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  let : Algebra (ZMod p) (𝓞 K ⧸ Q) := ZMod.algebra _ _
  let f : (𝓞 K ⧸ Q) →ₐ[ZMod p] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  refine ⟨f.toRingHom.comp (Ideal.Quotient.mk Q), g, fun x => ?_⟩
  have h : Ideal.Quotient.mk Q (g • x) = Ideal.Quotient.mk Q (x ^ Nat.card (ℤ ⧸ Q.under ℤ)) :=
    Ideal.Quotient.eq.mpr (hg x)
  rw [he, Int.card_ideal_quot, map_pow] at h
  rw [RingHom.comp_apply, h, map_pow]
  rfl
end Matrices
end
section -- FrobEntry
namespace Matrices
open Matrix Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
set_option maxHeartbeats 1100000 in
noncomputable def frob (A : Matrix ι κ ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (A i j)^2)
set_option maxHeartbeats 1100000 in
theorem frob_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frob A :=
  Real.sqrt_nonneg _
set_option maxHeartbeats 1100000 in
theorem frob_sq (A : Matrix ι κ ℝ) : frob A ^ 2 = ∑ i, ∑ j, (A i j)^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
set_option maxHeartbeats 1100000 in
theorem frob_entry (A : Matrix ι κ ℝ) (i : ι) (j : κ) : |A i j| ≤ frob A := by
  have h₁ : (A i j)^2 ≤ ∑ k, (A i k)^2 :=
    single_le_sum (f := fun k => (A i k)^2) (fun _ _ => sq_nonneg _) (mem_univ j)
  have h₂ : (∑ k, (A i k)^2) ≤ ∑ l, ∑ k, (A l k)^2 :=
    single_le_sum (f := fun l => ∑ k, (A l k)^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  simpa only [Real.sqrt_sq_eq_abs, frob] using Real.sqrt_le_sqrt (h₁.trans h₂)
set_option maxHeartbeats 1100000 in
theorem frob_trace (A : Matrix ι κ ℝ) : frob A = Real.sqrt (A * Aᵀ).trace := by
  simp only [frob, Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]
set_option maxHeartbeats 1100000 in
theorem frob_orthogonal_left [DecidableEq ι] (A : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} (h : Uᵀ * U = 1) : frob (U * A) = frob A := by
  rw [frob_trace, frob_trace, transpose_mul, ← Matrix.mul_assoc,
    trace_mul_cycle, ← Matrix.mul_assoc, h, Matrix.one_mul]
set_option maxHeartbeats 1100000 in
theorem frob_orthogonal_right [DecidableEq κ] (A : Matrix ι κ ℝ)
    {U : Matrix κ κ ℝ} (h : Uᵀ * U = 1) : frob (A * Uᵀ) = frob A := by
  rw [frob_trace, frob_trace, transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
    Matrix.mul_assoc A, h, Matrix.mul_one]
set_option maxHeartbeats 1100000 in
theorem frob_orthogonal_conj [DecidableEq ι] (A : Matrix ι ι ℝ)
    {U : Matrix ι ι ℝ} (h : Uᵀ * U = 1) : frob (U * A * Uᵀ) = frob A := by
  rw [frob_orthogonal_right _ h, frob_orthogonal_left _ h]
end Matrices
end
section -- FlagEntry
namespace Matrices
open Matrix
noncomputable section
variable {n r : ℕ} (l : Fin n → Fin r)
set_option maxHeartbeats 1100000 in
abbrev FlagEntry := {p : Fin n × Fin n // l p.1 ≤ l p.2}
set_option maxHeartbeats 1100000 in
def entryMat {K : Type*} [Zero K] (v : FlagEntry l → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if h : l i ≤ l j then v ⟨(i,j),h⟩ else 0
set_option maxHeartbeats 1100000 in
def flagEntryTransport (R S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (FlagEntry l) (FlagEntry l) ℝ :=
  Matrix.of fun a b => R a.val.1 b.val.1 * S b.val.2 a.val.2
set_option maxHeartbeats 1100000 in
theorem entryMat_sum (g : Fin n → Fin n → ℝ → ℝ) (hg : ∀ i j, g i j 0 = 0)
    (v : FlagEntry l → ℝ) :
    (∑ i, ∑ j, g i j (entryMat l v i j)) = ∑ a, g a.val.1 a.val.2 (v a) := by
  let f (p : Fin n × Fin n) := g p.1 p.2 (entryMat l v p.1 p.2)
  rw [← Fintype.sum_prod_type f]
  calc
    _ = ∑ p : Fin n × Fin n with l p.1 ≤ l p.2, f p := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : l p.1 ≤ l p.2 <;> simp [h,f,entryMat,hg]
    _ = _ := by
      rw [Finset.sum_subtype (p := fun p : Fin n × Fin n => l p.1 ≤ l p.2) _ (by simp) f]
      exact Finset.sum_congr rfl fun a _ => by simp [f,entryMat,a.property]
set_option maxHeartbeats 1100000 in
theorem entryMat_norm (v : FlagEntry l → ℝ) :
    frob (entryMat l v) = ‖WithLp.toLp 2 v‖ := by
  apply (sq_eq_sq₀ (frob_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, frob_sq]
  exact entryMat_sum l (fun _ _ x => x^2) (by simp) v
set_option maxHeartbeats 1100000 in
theorem entryMat_transport (hl : Monotone l) {R S : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangular) (hS : S.IsUpperTriangular) (v : FlagEntry l → ℝ) :
    entryMat l (flagEntryTransport l R S *ᵥ v) = R * entryMat l v * S := by
  ext i j
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm, entryMat_sum l (fun a b x => R i a * x * S b j) (by simp)]
  simp only [entryMat, Matrix.of_apply, Matrix.mulVec, dotProduct, flagEntryTransport]
  split
  · exact Finset.sum_congr rfl fun a _ => mul_right_comm _ _ _
  · rename_i h
    symm
    apply Finset.sum_eq_zero
    intro a _
    by_cases h₁ : i ≤ a.val.1
    · have h₂ : j < a.val.2 := lt_of_not_ge fun h₂ => h ((hl h₁).trans (a.property.trans (hl h₂)))
      rw [hS h₂,mul_zero]
    · rw [hR (lt_of_not_ge h₁),zero_mul,zero_mul]
set_option maxHeartbeats 1100000 in
theorem flagEntryTransport_det {R S : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangular) (hS : S.IsUpperTriangular) :
    (flagEntryTransport l R S).det = ∏ a : FlagEntry l, R a.val.1 a.val.1 * S a.val.2 a.val.2 := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (FlagEntry l))]
  · simp [flagEntryTransport]
  · intro σ _ hn
    suffices h : (∏ i, flagEntryTransport l R S (σ i) i) = 0 by rw [h, smul_zero]
    by_contra hp
    have hh := Finset.prod_ne_zero_iff.mp hp
    have hr (a : FlagEntry l) (_ : a ∈ Finset.univ) : (σ a).val.1.val ≤ a.val.1.val := by
      by_contra! h
      exact hh a (Finset.mem_univ _) (mul_eq_zero_of_left (hR (show a.val.1 < (σ a).val.1 from h)) _)
    have hs (a : FlagEntry l) (_ : a ∈ Finset.univ) : a.val.2.val ≤ (σ a).val.2.val := by
      by_contra! h
      exact hh a (Finset.mem_univ _) (mul_eq_zero_of_right _ (hS (show (σ a).val.2 < a.val.2 from h)))
    apply hn
    ext a
    · exact (Finset.sum_eq_sum_iff_of_le hr).mp (Equiv.sum_comp σ (fun a => a.val.1.val)) a (Finset.mem_univ _)
    · exact ((Finset.sum_eq_sum_iff_of_le hs).mp (Equiv.sum_comp σ (fun a => a.val.2.val)).symm a
        (Finset.mem_univ _)).symm
  · simp
end
end Matrices
end
section -- MatrixJacobian
namespace Matrices
open Matrix
open scoped Kronecker
variable {ι κ : Type*}
set_option maxHeartbeats 1100000 in
def matrix_vec_equiv : Matrix ι κ ℝ ≃ₗ[ℝ] (κ × ι → ℝ) where
  toFun := Matrix.vec
  invFun v := Matrix.of fun i j => v (j, i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
variable [Fintype ι] [Fintype κ] (R : Matrix ι ι ℝ) (S : Matrix κ κ ℝ)
set_option maxHeartbeats 1100000 in
noncomputable def matrix_transport : Module.End ℝ (Matrix ι κ ℝ) where
  toFun X := R * X * S
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
set_option maxHeartbeats 1100000 in
@[simp] theorem matrix_transport_apply (X : Matrix ι κ ℝ) :
    matrix_transport R S X = R * X * S := rfl
variable [DecidableEq ι] [DecidableEq κ]
set_option maxHeartbeats 1100000 in
theorem matrix_transport_det :
    LinearMap.det (matrix_transport R S) = R.det ^ Fintype.card κ * S.det ^ Fintype.card ι := by
  let e : Matrix ι κ ℝ ≃ₗ[ℝ] (κ × ι → ℝ) := matrix_vec_equiv
  have he : e.toLinearMap ∘ₗ matrix_transport R S ∘ₗ e.symm.toLinearMap =
      Matrix.toLin' (Sᵀ ⊗ₖ R) := by
    apply LinearMap.ext
    intro v
    obtain ⟨X, rfl⟩ := e.surjective v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      matrix_transport_apply, Matrix.toLin'_apply]
    change Matrix.vec (R * X * S) = (Sᵀ ⊗ₖ R) *ᵥ Matrix.vec X
    rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]
  rw [← LinearMap.det_conj (matrix_transport R S) e, he, LinearMap.det_toLin',
    Matrix.det_kronecker, Matrix.det_transpose, mul_comm]
set_option maxHeartbeats 1100000 in
theorem matrix_transport_abs_det :
    |LinearMap.det (matrix_transport R S)| =
      |R.det| ^ Fintype.card κ * |S.det| ^ Fintype.card ι := by
  rw [matrix_transport_det, abs_mul, abs_pow, abs_pow]
end Matrices
end
section -- SeparationOrder
namespace Matrices
set_option maxHeartbeats 1100000 in
abbrev UpperPair (n : ℕ) := {a : Fin n × Fin n // a.1 < a.2}
variable {n : ℕ}
end Matrices
end
section -- FlagLatticeMap
namespace Matrices
set_option maxHeartbeats 1100000 in
abbrev WeakUpperPair (r : ℕ) := {a : Fin r × Fin r // a.1 ≤ a.2}
variable {r : ℕ} {m : Fin r → ℕ}
set_option maxHeartbeats 1100000 in
abbrev FlagLatticeSpace (m : Fin r → ℕ) :=
  ∀ a : WeakUpperPair r, Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) ℝ
variable (R : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ)
end Matrices
end
section -- FlagJacobian
namespace Matrices
open Finset
set_option maxHeartbeats 1100000 in
theorem flag_jacobian_general {n : ℕ} (d : Fin (n+1) → ℝ) (k : Fin (n+1) → ℕ)
    (hd : ∀ i, d i ≠ 0) :
    (∏ i, ∏ j with i < j, d i ^ k j / d j ^ k i) =
      (∏ i : Fin n, (∏ j with j ≤ i.castSucc, d j) ^ (k i.castSucc + k i.succ)) /
        (∏ i, d i) ^ (∑ i : Fin n, k i.castSucc) := by
  have inv (i : Fin (n+1)) :
      (∏ j with i < j, d j)⁻¹ = (∏ j with j ≤ i, d j) / (∏ j, d j) := by
    have he : (∏ j with i < j, d j) * (∏ j with j ≤ i, d j) = ∏ j, d j := by
      simpa only [not_lt] using prod_filter_mul_prod_filter_not univ (i < ·) d
    rw [eq_div_iff (prod_ne_zero_iff.mpr fun i _ => hd i), ← he,
      inv_mul_cancel_left₀ (prod_ne_zero_iff.mpr fun i _ => hd i)]
  have num : (∏ i, ∏ j with i < j, d i ^ k j) =
      ∏ j, (∏ i with i < j, d i) ^ k j := by
    simp only [← prod_pow]
    simp only [prod_filter]
    rw [prod_comm]
  have den : (∏ i, ∏ j with i < j, d j ^ k i)⁻¹ =
      (∏ i : Fin n, (∏ j with j ≤ i.castSucc, d j) ^ k i.castSucc) /
        (∏ i, d i) ^ (∑ i : Fin n, k i.castSucc) := by
    have hlast : (∏ j with Fin.last n < j, d j ^ k (Fin.last n)) = 1 := by
      simp [not_lt.mpr (Fin.le_last _)]
    rw [Fin.prod_univ_castSucc, hlast, mul_one, ← prod_inv_distrib,
      ← prod_pow_eq_pow_sum, ← prod_div_distrib]
    apply prod_congr rfl
    intro i _
    rw [prod_pow, ← inv_pow, inv, div_pow]
  have hzero : (∏ i with i < (0 : Fin (n+1)), d i) = 1 := by simp
  have heq (j : Fin n) : (∏ i with i < j.succ, d i) = ∏ i with i ≤ j.castSucc, d i := by
    apply prod_congr _ fun _ _ => rfl
    ext i
    simp [Fin.lt_def, Fin.le_def, Nat.lt_succ_iff]
  simp only [prod_div_distrib]
  rw [div_eq_mul_inv, num, den]
  simp only [pow_add, prod_mul_distrib]
  rw [Fin.prod_univ_succ (fun j => (∏ i with i < j, d i) ^ k j)]
  simp only [hzero, one_pow, one_mul, heq]
  rw [← mul_div_assoc, mul_comm]
end Matrices
end
section -- FlagLatticeHeight
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem upperPair_product {r : ℕ} {M : Type*} [CommMonoid M] (f : Fin r → Fin r → M) :
    (∏ a : UpperPair r, f a.val.1 a.val.2) = ∏ i, ∏ j with i < j, f i j := by
  rw [← Finset.prod_subtype (p := fun a : Fin r × Fin r => a.1 < a.2)
    (Finset.univ.filter (fun a => a.1 < a.2)) (by simp) (fun a => f a.1 a.2),
    Finset.prod_filter, Fintype.prod_prod_type]
  simp only [Finset.prod_filter]
variable {n : ℕ} {m : Fin (n+1) → ℕ} (R : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ)
end Matrices
end
section -- PairProduct
open Finset
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem pair_product {ι M : Type*} [Fintype ι] [LinearOrder ι] [CommMonoid M]
    (f : ι → ι → M) :
    (∏ i, ∏ j, f i j) =
      (∏ i, f i i) * ∏ i, ∏ j with i < j, (f i j * f j i) := by
  let g (i j : ι) := if i < j then f i j else 1
  let h (i j : ι) := if i < j then f j i else 1
  have he (i j : ι) : f i j =
      (if i = j then f i j else 1) * (g i j * h j i) := by
    rcases lt_trichotomy i j with hij|rfl|hji
    · simp [g,h,hij,hij.ne,not_lt.mpr hij.le]
    · simp [g,h]
    · simp [g,h,hji,hji.ne',not_lt.mpr hji.le]
  calc
    _ = ∏ i, ∏ j, ((if i = j then f i j else 1) * (g i j * h j i)) :=
      prod_congr rfl fun i _ => prod_congr rfl fun j _ => he i j
    _ = _ := by
      simp only [prod_mul_distrib, prod_ite_eq, mem_univ, ite_true]
      rw [prod_comm (f := fun i j => h j i)]
      simp only [prod_filter, g, h]
end Matrices
end
section -- FlagDimension
namespace Matrices
open Finset
set_option maxHeartbeats 1100000 in
theorem pair_sum {ι A : Type*} [Fintype ι] [LinearOrder ι] [AddCommMonoid A]
    (f : ι → ι → A) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) + ∑ i, ∑ j with i < j, (f i j + f j i) := by
  have h := pair_product (fun i j => Multiplicative.ofAdd (f i j))
  exact congrArg Multiplicative.toAdd h
set_option maxHeartbeats 1100000 in
theorem flag_dimension {r : ℕ} (k : Fin r → ℕ) :
    (∑ i, k i)^2 = (∑ i, (k i)^2) + 2 * ∑ i, ∑ j with i < j, k i * k j := by
  have h := pair_sum (fun i j => k i * k j)
  simp only [← sum_mul, ← mul_sum, ← pow_two] at h
  rw [h]
  congr 1
  have he (i j) : k i * k j + k j * k i = 2 * (k i * k j) := by ring
  simp only [he, mul_sum]
set_option maxHeartbeats 1100000 in
theorem flag_count_dimension {r : ℕ} (k : Fin r → ℕ) :
    (∑ i, (k i)^2) + (∑ i, ∑ j with i < j, k i * k j) =
      (∑ i, k i)^2 - (∑ i, ∑ j with i < j, k i * k j) := by
  have := flag_dimension k
  omega
end Matrices
end
section -- FlagDimRank
namespace Matrices
variable {r : ℕ}
set_option maxHeartbeats 1100000 in
theorem upperPair_sum {M : Type*} [AddCommMonoid M] (f : Fin r → Fin r → M) :
    (∑ a : UpperPair r, f a.val.1 a.val.2) = ∑ i, ∑ j with i < j, f i j :=
  congrArg Multiplicative.toAdd (upperPair_product (fun i j => Multiplicative.ofAdd (f i j)))
set_option maxHeartbeats 1100000 in
theorem weakUpperPair_sum {M : Type*} [AddCommMonoid M] (f : Fin r → Fin r → M) :
    (∑ a : WeakUpperPair r, f a.val.1 a.val.2) =
      (∑ i, f i i) + ∑ a : UpperPair r, f a.val.1 a.val.2 := by
  rw [← Finset.sum_subtype (p := fun a : Fin r × Fin r => a.1 ≤ a.2)
    (Finset.univ.filter (fun a => a.1 ≤ a.2)) (by simp) (fun a => f a.1 a.2),
    Finset.sum_filter, Fintype.sum_prod_type, upperPair_sum]
  have split (i j : Fin r) : (if i ≤ j then f i j else 0) =
      (if i = j then f i j else 0) + (if i < j then f i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.le]
    · simp [h]
    · simp [h.not_ge, h.ne', h.not_gt]
  simp only [split, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_filter]
set_option maxHeartbeats 1100000 in
theorem flagLatticeSpace_finrank (m : Fin r → ℕ) :
    Module.finrank ℝ (FlagLatticeSpace m) =
      (∑ i, (m i)^2) + ∑ a : UpperPair r, m a.val.1 * m a.val.2 := by
  unfold FlagLatticeSpace
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
  simpa only [sq] using weakUpperPair_sum (fun i j => m i * m j)
set_option maxHeartbeats 1100000 in
theorem flagLatticeSpace_finrank_sub (m : Fin r → ℕ) :
    Module.finrank ℝ (FlagLatticeSpace m) =
      (∑ i, m i)^2 - ∑ a : UpperPair r, m a.val.1 * m a.val.2 := by
  rw [flagLatticeSpace_finrank, upperPair_sum (fun i j => m i * m j)]
  exact flag_count_dimension m
end Matrices
end
section -- FlagEntryHeight
namespace Matrices
open Matrix Finset
noncomputable section
variable {n r : ℕ}
set_option maxHeartbeats 1100000 in
theorem flagEntry_product (l : Fin n → Fin r) {M : Type*} [CommMonoid M] (f : Fin n → Fin n → M) :
    (∏ a : FlagEntry l, f a.val.1 a.val.2) =
    ∏ i, ∏ j with i ≤ j, ∏ u with l u = i, ∏ v with l v = j, f u v := by
  rw [← prod_subtype (p := fun p : Fin n × Fin n => l p.1 ≤ l p.2)
    (univ.filter (fun p => l p.1 ≤ l p.2)) (by simp) (fun p => f p.1 p.2),
    prod_filter, Fintype.prod_prod_type, ← prod_fiberwise univ l]
  apply prod_congr rfl
  intro i _
  conv_rhs => rw [prod_comm]
  apply prod_congr rfl
  intro u hu
  rw [← prod_fiberwise univ l]
  conv_rhs => rw [prod_filter]
  apply prod_congr rfl
  intro j _
  by_cases h : i ≤ j
  · rw [if_pos h]
    apply prod_congr rfl
    intro v hv
    rw [(mem_filter.mp hu).2, (mem_filter.mp hv).2, if_pos h]
  · rw [if_neg h]
    exact prod_eq_one fun v hv => if_neg (by rwa [(mem_filter.mp hu).2, (mem_filter.mp hv).2])
set_option maxHeartbeats 1100000 in
theorem flagEntry_sum (l : Fin n → Fin r) {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → M) :
    (∑ a : FlagEntry l, f a.val.1 a.val.2) =
    ∑ i, ∑ j with i ≤ j, ∑ u with l u = i, ∑ v with l v = j, f u v := by
  rw [← sum_subtype (p := fun p : Fin n × Fin n => l p.1 ≤ l p.2)
    (univ.filter (fun p => l p.1 ≤ l p.2)) (by simp) (fun p => f p.1 p.2),
    sum_filter, Fintype.sum_prod_type, ← sum_fiberwise univ l]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [← sum_fiberwise univ l]
  conv_rhs => rw [sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases h : i ≤ j
  · rw [if_pos h]
    apply sum_congr rfl
    intro v hv
    rw [(mem_filter.mp hu).2, (mem_filter.mp hv).2, if_pos h]
  · rw [if_neg h]
    exact sum_eq_zero fun v hv => if_neg (by rwa [(mem_filter.mp hu).2, (mem_filter.mp hv).2])
set_option maxHeartbeats 1100000 in
theorem flagEntry_card {l : Fin n → Fin r} {m : Fin r → ℕ}
    (hm : ∀ i, (univ.filter (fun u => l u = i)).card = m i) :
    Fintype.card (FlagEntry l) = (∑ i, m i)^2 - ∑ a : UpperPair r, m a.val.1 * m a.val.2 := by
  have he := flagEntry_sum l (fun _ _ => (1:ℕ))
  simp only [sum_const,card_univ,smul_eq_mul,mul_one,hm] at he
  rw [he, ← flagLatticeSpace_finrank_sub, flagLatticeSpace_finrank]
  have hw := weakUpperPair_sum (fun i j => m i * m j)
  rw [← sum_subtype (p := fun p : Fin r × Fin r => p.1 ≤ p.2)
    (univ.filter (fun p => p.1 ≤ p.2)) (by simp) (fun p => m p.1 * m p.2),
    sum_filter,Fintype.sum_prod_type] at hw
  simpa only [sum_filter,sq] using hw
set_option maxHeartbeats 1100000 in
theorem flagEntry_ratio {l : Fin n → Fin (r+1)} {m : Fin (r+1) → ℕ}
    (hm : ∀ i, (univ.filter (fun u => l u = i)).card = m i)
    (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) (hd₁ : ∏ i, d i = 1) :
    (∏ a : FlagEntry l, d a.val.1 / d a.val.2) =
      ∏ i : Fin r, (∏ j with l j < i.succ, d j) ^ (m i.castSucc + m i.succ) := by
  let D (i : Fin (r+1)) := ∏ u with l u = i, d u
  have hD (i) : D i ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hd j
  have hD₁ : ∏ i, D i = 1 := (prod_fiberwise univ l d).trans hd₁
  rw [flagEntry_product l (fun i j => d i / d j)]
  calc
    _ = ∏ i, ∏ j with i < j, D i ^ m j / D j ^ m i := by
      apply prod_congr rfl
      intro i _
      rw [prod_filter, prod_filter]
      apply prod_congr rfl
      intro j _
      simp only [prod_div_distrib,prod_const,prod_pow,hm]
      rcases lt_trichotomy i j with h|h|h
      · rw [if_pos h.le, if_pos h]
      · subst j
        rw [if_pos le_rfl, if_neg (lt_irrefl _)]
        exact div_self (pow_ne_zero _ (hD i))
      · rw [if_neg h.not_ge, if_neg h.not_gt]
    _ = _ := by
      rw [flag_jacobian_general D m hD, hD₁, one_pow, div_one]
      apply prod_congr rfl
      intro i _
      have h := prod_fiberwise_eq_prod_filter univ (univ.filter (fun j => j ≤ i.castSucc)) l d
      simp only [mem_filter, mem_univ, true_and] at h
      rw [show (∏ j with j ≤ i.castSucc, D j) = _ from h]
      congr 2
      ext j
      simp only [mem_filter,Fin.le_castSucc_iff]
set_option maxHeartbeats 1100000 in
theorem flagEntryTransport_abs_det {l : Fin n → Fin (r+1)} {m : Fin (r+1) → ℕ}
    (hm : ∀ i, (univ.filter (fun u => l u = i)).card = m i)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangular) (hu : |R.det| = 1) :
    |(flagEntryTransport l R R⁻¹).det| =
      ∏ i : Fin r, (∏ j with l j < i.succ, |R j j|) ^ (m i.castSucc + m i.succ) := by
  have hd : IsUnit R.det := isUnit_iff_ne_zero.mpr (abs_ne_zero.mp (hu ▸ one_ne_zero))
  let : Invertible R := (R.isUnit_iff_isUnit_det.mpr hd).invertible
  have hs : R⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hR
  rw [det_of_isUpperTriangular hR, Finset.abs_prod] at hu
  have hn : ∀ i, |R i i| ≠ 0 :=
    fun i => prod_ne_zero_iff.mp (hu ▸ one_ne_zero) i (mem_univ _)
  rw [flagEntryTransport_det l hR hs, abs_prod, ← flagEntry_ratio hm _ hn hu]
  apply prod_congr rfl
  intro a _
  have ht (i : Fin n) : R⁻¹ i i = (R i i)⁻¹ := by
    have hh := congrArg (fun M => M i i) (R.mul_nonsing_inv hd)
    simp only [Matrix.mul_apply, one_apply_eq] at hh
    rw [sum_eq_single i] at hh
    · exact eq_inv_of_mul_eq_one_right hh
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h|h
      · rw [hR h, zero_mul]
      · rw [hs h, mul_zero]
    · simp
  rw [ht,abs_mul,abs_inv,div_eq_mul_inv]
end
end Matrices
end
section -- RationalSectionSpan
namespace Matrices
open Submodule Finset
variable {ι : Type*}
set_option maxHeartbeats 1100000 in
def castRatVec (ι : Type*) : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) where
  toFun x i := (x i : ℚ)
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp [zsmul_eq_mul]
set_option maxHeartbeats 1100000 in
theorem castRatVec_injective : Function.Injective (castRatVec ι) := by
  intro x y he
  exact funext fun i => Int.cast_injective (α := ℚ) (congrFun he i)
variable (P : Submodule ℚ (ι → ℚ))
set_option maxHeartbeats 1100000 in
def rationalSection : Submodule ℤ (ι → ℤ) :=
  (P.restrictScalars ℤ).comap (castRatVec ι)
set_option maxHeartbeats 1100000 in
@[simp] theorem mem_rationalSection {z : ι → ℤ} :
    z ∈ rationalSection P ↔ castRatVec ι z ∈ P := Iff.rfl
variable [Fintype ι]
set_option maxHeartbeats 1100000 in
theorem clear_vector_denominators (x : ι → ℚ) :
    ∃ d : ℕ, d ≠ 0 ∧ ∃ z : ι → ℤ, castRatVec ι z = (d : ℚ) • x := by
  classical
  refine ⟨∏ i, (x i).den, prod_ne_zero_iff.mpr fun i _ => (x i).den_ne_zero,
    fun i => (↑(∏ j ∈ univ.erase i, (x j).den) : ℤ) * (x i).num, ?_⟩
  ext i
  rw [← prod_erase_mul univ (fun j => (x j).den) (mem_univ i)]
  simp [castRatVec, mul_assoc]
end Matrices
end
section -- RationalToReal
namespace Matrices
open Module Submodule
variable {n : ℕ} {ι : Type*} [Fintype ι]
set_option maxHeartbeats 1100000 in
noncomputable def rationalToReal (n : ℕ) : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℝ) where
  toFun x i := (x i : ℝ)
  map_add' x y := by ext i; simp
  map_smul' z x := by ext i; simp [Rat.smul_def]
set_option maxHeartbeats 1100000 in
theorem rationalToReal_linearIndependent {v : ι → Fin n → ℚ} (hv : LinearIndependent ℚ v) :
    LinearIndependent ℝ (fun i => rationalToReal n (v i)) := by
  classical
  let A : Matrix (Fin n) ι ℚ := Matrix.of fun i j => v j i
  have hi : Function.Injective A.toLin' := (Matrix.mulVec_injective_iff (M := A)).mpr hv
  obtain ⟨g, hg⟩ := A.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let B := LinearMap.toMatrix' g
  have h : B * A = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, show B.toLin' = g from Matrix.toLin'_toMatrix' g, hg]
  let φ := Rat.castHom ℝ
  have h' : B.map φ * A.map φ = 1 := by
    rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero φ) (map_one φ)]
  apply (Matrix.mulVec_injective_iff (M := A.map φ)).mp
  have hl : Function.LeftInverse (B.map φ).mulVec (A.map φ).mulVec := by
    intro x
    rw [Matrix.mulVec_mulVec, h', Matrix.one_mulVec]
  exact hl.injective
variable (P : Submodule ℚ (Fin n → ℚ))
set_option maxHeartbeats 1100000 in
def realSpan : Submodule ℝ (Fin n → ℝ) :=
  span ℝ (Set.range (fun x : P => rationalToReal n x.val))
set_option maxHeartbeats 1100000 in
theorem realSpan_basis_span (b : Basis ι ℚ P) :
    span ℝ (Set.range (fun i => rationalToReal n (b i).val)) = realSpan P := by
  apply le_antisymm
  · exact span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨b i,rfl⟩)
  apply span_le.mpr
  rintro _ ⟨x,rfl⟩
  let f := (rationalToReal n).comp P.subtype
  change f x ∈ _
  rw [← b.sum_repr x, map_sum]
  apply sum_mem
  intro i _
  rw [map_smul]
  exact (span ℝ (Set.range (fun i => rationalToReal n (b i).val))).smul_of_tower_mem _
    (subset_span (Set.mem_range_self i))
set_option maxHeartbeats 1100000 in
noncomputable def realSpanBasis (b : Basis ι ℚ P) : Basis ι ℝ (realSpan P) :=
  (Basis.span (rationalToReal_linearIndependent (b.linearIndependent.map' P.subtype
    P.ker_subtype))).map (LinearEquiv.ofEq _ _ (realSpan_basis_span P b))
set_option maxHeartbeats 1100000 in
theorem realSpan_finrank : finrank ℝ (realSpan P) = finrank ℚ P := by
  rw [finrank_eq_card_basis (realSpanBasis P (Module.finBasis ℚ P)), Fintype.card_fin]
end Matrices
end
section -- FlagBasisReal
namespace Matrices
open Matrix Module Submodule
variable {n r : ℕ}
set_option maxHeartbeats 1100000 in
theorem realSpan_span (s : Set (Fin n → ℚ)) :
    realSpan (span ℚ s) = span ℝ (rationalToReal n '' s) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    have hx : rationalToReal n x.val ∈ (span ℚ s).map (rationalToReal n) :=
      ⟨x.val,x.property,rfl⟩
    rw [Submodule.map_span] at hx
    exact span_le_restrictScalars ℚ ℝ _ hx
  · apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact subset_span ⟨⟨x,subset_span hx⟩,rfl⟩
variable (γ : GL (Fin n) ℤ)
set_option maxHeartbeats 1100000 in
noncomputable def unimodularRealBasis : Basis (Fin n) ℝ (Fin n → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank' (fun j k => (γ k j : ℝ))
    (Matrix.linearIndependent_cols_of_isUnit (GeneralLinearGroup.map (Int.castRingHom ℝ) γ).isUnit)
    (finrank_pi ℝ).symm
set_option maxHeartbeats 1100000 in
@[simp] theorem unimodularRealBasis_apply (j k : Fin n) :
    unimodularRealBasis γ j k = (γ k j : ℝ) := by
  unfold unimodularRealBasis basisOfLinearIndependentOfCardEqFinrank'
  exact congrFun (congrFun (Basis.coe_mk _ _) j) k
set_option maxHeartbeats 1100000 in
theorem realSpan_unimodular (s : Set (Fin n)) :
    realSpan (span ℚ ((fun j k => (γ k j : ℚ)) '' s)) =
      span ℝ (unimodularRealBasis γ '' s) := by
  rw [realSpan_span, ← Set.image_comp]
  have he : rationalToReal n ∘ (fun j k => (γ k j : ℚ)) = ⇑(unimodularRealBasis γ) := by
    funext j k
    simp [rationalToReal]
  rw [he]
variable (P : Fin (r+1) → Submodule ℚ (Fin n → ℚ))
end Matrices
end
section -- SectionFull
namespace Matrices
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : Submodule ℤ E) (P : Submodule ℝ E)
set_option maxHeartbeats 1100000 in
theorem section_full (hΓ : span ℝ (Γ : Set E) = ⊤)
    (F : E →ₗ[ℝ] P) (hs : Function.Surjective F)
    (hF : ∀ x ∈ Γ, (F x : E) ∈ Γ) :
    span ℝ ((Γ.comap (P.subtype.restrictScalars ℤ)) : Set P) = ⊤ := by
  have he : span ℝ (F '' (Γ : Set E)) = ⊤ := by
    rw [← map_span, hΓ, Submodule.map_top, LinearMap.range_eq_top.mpr hs]
  apply top_unique
  rw [← he]
  apply span_mono
  rintro _ ⟨x, hx, rfl⟩
  exact hF x hx
set_option maxHeartbeats 1100000 in
theorem section_discrete [DiscreteTopology Γ] :
    DiscreteTopology (Γ.comap (P.subtype.restrictScalars ℤ)) := by
  let L := Γ.comap (P.subtype.restrictScalars ℤ)
  let f : L → Γ := fun x => ⟨(x.val : E), x.property⟩
  have hc : Continuous f :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have he : f ⁻¹' ({0} : Set Γ) = ({0} : Set L) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => Subtype.ext (Subtype.ext (congrArg (fun y : Γ => (y : E)) h)), by rintro rfl; rfl⟩
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  rw [← he]
  exact (isOpen_discrete _).preimage hc
end Matrices
end
section -- RealIntegralSection
namespace Matrices
open Submodule Module
variable {n : ℕ} (P : Submodule ℚ (Fin n → ℚ))
set_option maxHeartbeats 1100000 in
@[simp] theorem rationalToReal_mem_realSpan {x : Fin n → ℚ} :
    rationalToReal n x ∈ realSpan P ↔ x ∈ P := by
  let Q := ((realSpan P).restrictScalars ℚ).comap (rationalToReal n)
  have hp : P ≤ Q := fun y hy => subset_span (Set.mem_range_self (⟨y,hy⟩ : P))
  have hq : realSpan Q ≤ realSpan P := by
    apply span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact y.property
  have he : P = Q := Submodule.eq_of_le_of_finrank_le hp (by
    rw [← realSpan_finrank Q, ← realSpan_finrank P]
    exact Submodule.finrank_mono hq)
  change x ∈ Q ↔ x ∈ P
  rw [he]
set_option maxHeartbeats 1100000 in
noncomputable def castRealVec (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℝ) :=
  ((rationalToReal n).restrictScalars ℤ).comp (castRatVec (Fin n))
set_option maxHeartbeats 1100000 in
@[simp] theorem castRealVec_apply (z : Fin n → ℤ) (i : Fin n) :
    castRealVec n z i = (z i : ℝ) := by
  change ((z i : ℚ) : ℝ) = _
  simp
set_option maxHeartbeats 1100000 in
def realIntegerLattice (n : ℕ) : Submodule ℤ (Fin n → ℝ) :=
  span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))
set_option maxHeartbeats 1100000 in
instance realIntegerLattice_discrete (n : ℕ) : DiscreteTopology (realIntegerLattice n) := by
  unfold realIntegerLattice
  infer_instance
set_option maxHeartbeats 1100000 in
theorem mem_realIntegerLattice {y : Fin n → ℝ} :
    y ∈ realIntegerLattice n ↔ ∃ z, castRealVec n z = y := by
  rw [realIntegerLattice, Basis.mem_span_iff_repr_mem]
  simp only [Pi.basisFun_repr, Set.mem_range]
  constructor
  · intro h
    choose z hz using h
    exact ⟨z, funext fun i => (castRealVec_apply z i).trans (hz i)⟩
  · rintro ⟨z,rfl⟩ i
    exact ⟨z i, (castRealVec_apply z i).symm⟩
set_option maxHeartbeats 1100000 in
def realIntegralSection : Submodule ℤ (realSpan P) :=
  (realIntegerLattice n).comap ((realSpan P).subtype.restrictScalars ℤ)
set_option maxHeartbeats 1100000 in
instance realIntegralSection_discrete : DiscreteTopology (realIntegralSection P) :=
  section_discrete _ _
set_option maxHeartbeats 1100000 in
theorem realIntegralSection_map :
    (realIntegralSection P).map ((realSpan P).subtype.restrictScalars ℤ) =
      (rationalSection P).map (castRealVec n) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz⟩ := mem_realIntegerLattice.mp (show x.val ∈ realIntegerLattice n from hx)
    exact ⟨z, (mem_rationalSection P).mpr ((rationalToReal_mem_realSpan P).mp
      (show castRealVec n z ∈ realSpan P by rw [hz]; exact x.property)), hz⟩
  · rintro ⟨z, hz, rfl⟩
    have hm : castRealVec n z ∈ realSpan P := (rationalToReal_mem_realSpan P).mpr hz
    exact ⟨⟨_, hm⟩, mem_realIntegerLattice.mpr ⟨z,rfl⟩, rfl⟩
set_option maxHeartbeats 1100000 in
theorem realIntegralSection_span :
    span ℝ (realIntegralSection P : Set (realSpan P)) = ⊤ := by
  apply Submodule.map_injective_of_injective (realSpan P).injective_subtype
  rw [map_span, Submodule.map_top, range_subtype]
  change span ℝ (((realIntegralSection P).map ((realSpan P).subtype.restrictScalars ℤ)) :
    Set (Fin n → ℝ)) = _
  rw [realIntegralSection_map P]
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact (rationalToReal_mem_realSpan P).mpr hz
  · apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨d,hd,z,he⟩ := clear_vector_denominators x.val
    have hz : z ∈ rationalSection P :=
      (mem_rationalSection P).mpr (he.symm ▸ P.smul_mem (d : ℚ) x.property)
    apply (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ) |>.mpr hd)).mp
    apply subset_span
    refine ⟨z,hz,?_⟩
    change rationalToReal n (castRatVec _ z) = _
    rw [he, map_smul]
    ext i
    simp [Rat.smul_def]
set_option maxHeartbeats 1100000 in
instance realIntegralSection_isZLattice : IsZLattice ℝ (realIntegralSection P) :=
  ⟨realIntegralSection_span P⟩
end Matrices
end
section -- Shortest
namespace Matrices
open Metric
variable {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L]
set_option maxHeartbeats 1100000 in
theorem finite_lattice_ball (R : ℝ) :
    {x : E | x ∈ L ∧ ‖x‖ ≤ R}.Finite := by
  have hc : IsClosed (L : Set E) := AddSubgroup.isClosed_of_discrete (H := L.toAddSubgroup)
  have hd : IsDiscrete (L : Set E) := by rw [SetLike.isDiscrete_iff_discreteTopology]; infer_instance
  have hf := ((isCompact_closedBall (0:E) R).inter_left hc).finite
    (hd.mono Set.inter_subset_left)
  simpa [Set.inter_def,Metric.mem_closedBall] using hf
set_option maxHeartbeats 1100000 in
theorem shortest_outside (S : Set E) (h : ∃ x ∈ L, x ∉ S) :
    ∃ x ∈ L, x ∉ S ∧ ∀ y ∈ L, y ∉ S → ‖x‖ ≤ ‖y‖ := by
  obtain ⟨z,hz,hzs⟩ := h
  let D := {x : E | x ∈ L ∧ ‖x‖ ≤ ‖z‖} \ S
  have hd : D.Finite := (finite_lattice_ball L ‖z‖).sdiff
  obtain ⟨x,⟨⟨hx,hxz⟩,hxs⟩,hm⟩ :=
    Set.exists_min_image D (fun v => ‖v‖) hd ⟨z,⟨hz,le_rfl⟩,hzs⟩
  refine ⟨x,hx,hxs,fun y hy hys => ?_⟩
  rcases le_total ‖y‖ ‖z‖ with le|le
  · exact hm y ⟨⟨hy,le⟩,hys⟩
  · exact hxz.trans le
end Matrices
end
section -- DiscreteImage
namespace Matrices
open Metric
set_option maxHeartbeats 1100000 in
theorem discrete_of_finite_unit_ball {F : Type} [NormedAddCommGroup F]
    (M : Submodule ℤ F) (h : {y : F | y ∈ M ∧ ‖y‖ ≤ 1}.Finite) :
    DiscreteTopology M := by
  let D := {y : F | y ∈ M ∧ ‖y‖ ≤ 1} \ {0}
  have hd : D.Finite := h.sdiff
  have he : ({0} : Set M) = (fun x : M => (x : F)) ⁻¹' (ball 0 1 \ D) := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_sdiff, mem_ball,
      dist_zero_right, D, Set.mem_ofPred_eq, x.property, true_and]
    constructor
    · rintro rfl
      simp
    · rintro ⟨hl,hn⟩
      exact Subtype.ext (by_contra fun hx => hn ⟨hl.le,hx⟩)
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  rw [he]
  exact (isOpen_ball.sdiff hd.isClosed).preimage continuous_subtype_val
set_option maxHeartbeats 1100000 in
theorem discrete_image_of_lift {E F : Type} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] (L : Submodule ℤ E) [DiscreteTopology L]
    (p : E →ₗ[ℤ] F) (R : ℝ)
    (lift : ∀ x ∈ L, ‖p x‖ ≤ 1 → ∃ y ∈ L, p y = p x ∧ ‖y‖ ≤ R) :
    DiscreteTopology (L.map p) := by
  apply discrete_of_finite_unit_ball
  apply ((finite_lattice_ball L R).image p).subset
  rintro _ ⟨⟨x,hx,rfl⟩,hp⟩
  obtain ⟨y,hy,he,hr⟩ := lift x hx hp
  exact ⟨y,⟨hy,hr⟩,he⟩
end Matrices
end
section -- ReducedLift
namespace Matrices
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1100000 in
theorem exists_reduced_lift (x y : E) :
    ∃ z : ℤ, ∃ t : ℝ, |t| ≤ 1 / 2 ∧
      y - z • x = ((ℝ ∙ x)ᗮ.orthogonalProjectionOnto y : E) + t • x := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ((ℝ ∙ x).orthogonalProjectionOnto y).property
  refine ⟨round a, a - round a, abs_sub_round a, ?_⟩
  rw [← Submodule.starProjection_apply, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_apply, ← ha, sub_smul, Int.cast_smul_eq_zsmul,
    ← add_sub_assoc, sub_add_cancel]
end Matrices
end
section -- Gap
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem projection_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x p : E} {t : ℝ} (hxp : inner ℝ x p = 0) (ht : |t| ≤ 1 / 2)
    (hx : ‖x‖ ≤ ‖p + t • x‖) :
    Real.sqrt 3 / 2 * ‖x‖ ≤ ‖p‖ := by
  have hp : inner ℝ (t • x) p = 0 := by rw [real_inner_smul_left, hxp, mul_zero]
  have hs := pow_le_pow_left₀ (norm_nonneg x) hx 2
  rw [add_comm p, norm_add_sq_real, hp, mul_zero, add_zero,
    norm_smul, Real.norm_eq_abs, mul_pow] at hs
  have ht' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) ht 2)
    (sq_nonneg ‖x‖)
  apply le_of_sq_le_sq _ (norm_nonneg p)
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
  linarith
end Matrices
end
section -- Projection
namespace Matrices
open Submodule
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (x : E)
set_option maxHeartbeats 1100000 in
def dropLine : E →ₗ[ℤ] (ℝ ∙ x)ᗮ :=
  (ℝ ∙ x)ᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ
set_option maxHeartbeats 1100000 in
theorem dropLine_self : dropLine x x = 0 := by
  apply (ℝ ∙ x)ᗮ.orthogonalProjectionOnto_eq_zero_iff.mpr
  exact (ℝ ∙ x).le_orthogonal_orthogonal (mem_span_singleton_self x)
set_option maxHeartbeats 1100000 in
theorem lift_projected (hx : x ∈ L) {p : (ℝ ∙ x)ᗮ}
    (hp : p ∈ L.map (dropLine x)) :
    ∃ y ∈ L, dropLine x y = p ∧ ∃ t : ℝ, |t| ≤ 1/2 ∧ y = (p : E) + t • x := by
  obtain ⟨u,hu,rfl⟩ := hp
  obtain ⟨z,t,ht,h⟩ := exists_reduced_lift x u
  refine ⟨u - z • x, L.sub_mem hu (L.smul_mem z hx), ?_, t, ht, h⟩
  rw [map_sub,map_zsmul,dropLine_self,smul_zero,sub_zero]
set_option maxHeartbeats 1100000 in
theorem projected_discrete [ProperSpace E] [DiscreteTopology L] (hx : x ∈ L) :
    DiscreteTopology (L.map (dropLine x)) := by
  apply discrete_image_of_lift L _ (1 + 1/2 * ‖x‖)
  intro u hu hb
  obtain ⟨y,hy,he,t,ht,eq⟩ := lift_projected L x hx
    (show dropLine x u ∈ L.map (dropLine x) from ⟨u,hu,rfl⟩)
  refine ⟨y,hy,he,?_⟩
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs]
  exact add_le_add hb (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
set_option maxHeartbeats 1100000 in
theorem projected_minimum (hx : x ∈ L) (hm : ∀ y ∈ L, y ≠ 0 → ‖x‖ ≤ ‖y‖)
    {p : (ℝ ∙ x)ᗮ} (hp : p ∈ L.map (dropLine x)) (hne : p ≠ 0) :
    Real.sqrt 3 / 2 * ‖x‖ ≤ ‖p‖ := by
  obtain ⟨y,hy,he,t,ht,eq⟩ := lift_projected L x hx hp
  have hn : y ≠ 0 := fun h => hne (he.symm.trans (h ▸ map_zero (dropLine x)))
  apply projection_gap (p := (p : E)) _ ht
  · rw [← eq]; exact hm y hy hn
  · exact p.property x (mem_span_singleton_self x)
end
end Matrices
end
section -- ProjectionKernel
namespace Matrices
open Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (x : E)
set_option maxHeartbeats 1100000 in
theorem shortest_kernel (hx : x ∈ L) (hx0 : x ≠ 0)
    (hm : ∀ y ∈ L, y ≠ 0 → ‖x‖ ≤ ‖y‖)
    {y : E} (hy : y ∈ L) (hz : dropLine x y = 0) : y ∈ ℤ ∙ x := by
  obtain ⟨z,t,ht,h⟩ := exists_reduced_lift x y
  change y - z • x = (dropLine x y : E) + t • x at h
  rw [hz, Submodule.coe_zero, zero_add] at h
  have he : y - z • x = 0 := by
    by_contra hn
    have hu := hm _ (L.sub_mem hy (L.smul_mem z hx)) hn
    rw [h, norm_smul, Real.norm_eq_abs] at hu
    have hv := mul_le_mul_of_nonneg_right ht (norm_nonneg x)
    linarith [norm_pos_iff.mpr hx0]
  exact mem_span_singleton.mpr ⟨z,(sub_eq_zero.mp he).symm⟩
set_option maxHeartbeats 1100000 in
theorem projected_full (h : span ℝ (L : Set E) = ⊤) :
    span ℝ (L.map (dropLine x) : Set (ℝ ∙ x)ᗮ) = ⊤ := by
  let p := (ℝ ∙ x)ᗮ.orthogonalProjectionOnto.toLinearMap
  change span ℝ (p '' (L : Set E)) = ⊤
  rw [← Submodule.map_span, h, Submodule.map_top]
  apply LinearMap.range_eq_top.mpr
  intro y
  exact ⟨y, (ℝ ∙ x)ᗮ.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
set_option maxHeartbeats 1100000 in
theorem projected_dim [FiniteDimensional ℝ E] {n : ℕ}
    (hd : Module.finrank ℝ E = n+1) (hx : x ≠ 0) :
    Module.finrank ℝ (ℝ ∙ x)ᗮ = n := by
  have : Fact (Module.finrank ℝ E = n+1) := ⟨hd⟩
  exact finrank_orthogonal_span_singleton hx
end Matrices
end
section -- Frame
namespace Matrices
open Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
set_option maxHeartbeats 1100000 in
structure ReducedFrame (v w : Fin n → E) (u : Fin n → Fin n → ℝ) : Prop where
  nz : ∀ i, w i ≠ 0
  orth : ∀ i j, i ≠ j → inner ℝ (w i) (w j) = 0
  diag : ∀ i, u i i = 1
  lower : ∀ i j, j < i → u i j = 0
  upper : ∀ i j, i < j → |u i j| ≤ 1/2
  repr : ∀ j, v j = ∑ i, u i j • w i
  gap : ∀ i j : Fin n, j.val = i.val + 1 → Real.sqrt 3 / 2 * ‖w i‖ ≤ ‖w j‖
set_option maxHeartbeats 1100000 in
noncomputable def extendU (u : Fin n → Fin n → ℝ) (t : Fin n → ℝ) :
    Fin (n+1) → Fin (n+1) → ℝ :=
  Fin.cons (Fin.cons 1 t) (fun i => Fin.cons 0 (u i))
end Matrices
end
section -- LiftSpan
namespace Matrices
open Submodule
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F] {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem span_lifts_eq (p : E →ₗ[ℤ] F) {L : Submodule ℤ E} {x : E} (hx : x ∈ L)
    (hker : L ⊓ LinearMap.ker p ≤ ℤ ∙ x) (v : Fin n → E) (hv : ∀ i, v i ∈ L)
    (hspan : span ℤ (Set.range (fun i => p (v i))) = L.map p) :
    span ℤ (Set.range (Fin.cons x v : Fin (n+1) → E)) = L := by
  have hle : span ℤ (Set.range v) ≤ L := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hv i
  have he : (span ℤ (Set.range v)).map p = L.map p := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact hspan
  rw [Fin.range_cons, span_insert]
  refine le_antisymm (sup_le ((span_singleton_le_iff_mem ..).mpr hx) hle) ?_
  intro y hy
  have hpy : p y ∈ (span ℤ (Set.range v)).map p := by
    rw [he]
    exact ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hez⟩ := hpy
  have hdiff : y - z ∈ L ⊓ LinearMap.ker p := by
    refine ⟨L.sub_mem hy (hle hz), ?_⟩
    exact LinearMap.mem_ker.mpr (by rw [map_sub, hez, sub_self])
  exact Submodule.mem_sup.mpr ⟨y - z, hker hdiff, z, hz, sub_add_cancel _ _⟩
end Matrices
end
section -- ReducedIndependent
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem reduced_independent {K E F : Type*} [Field K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    {n : ℕ} (p : E →ₗ[K] F) {x : E} (hx : x ≠ 0) (hpx : p x = 0)
    {v : Fin n → E} (hv : LinearIndependent K (p ∘ v)) :
    LinearIndependent K (Fin.cons x v : Fin (n+1) → E) := by
  apply (LinearIndependent.of_comp p hv).finCons
  intro h
  exact hx (Submodule.disjoint_def.mp (Submodule.range_ker_disjoint hv)
    x h (LinearMap.mem_ker.mpr hpx))
end Matrices
end
section -- ReductionBasis
namespace Matrices
open Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1100000 in
theorem ReducedFrame.first {n : ℕ} {v w : Fin n → E} {u : Fin n → Fin n → ℝ}
    (h : ReducedFrame v w u) (i : Fin n) (hi : i.val = 0) : v i = w i := by
  rw [h.repr i, Finset.sum_eq_single i, h.diag, one_smul]
  · intro j _ hj
    rw [h.lower j i (by omega), zero_smul]
  · simp
set_option maxHeartbeats 1100000 in
theorem has_minimal_vector [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] (h : span ℝ (L : Set E) = ⊤)
    (hd : 0 < Module.finrank ℝ E) :
    ∃ x ∈ L, x ≠ 0 ∧ ∀ y ∈ L, y ≠ 0 → ‖x‖ ≤ ‖y‖ := by
  have := FiniteDimensional.proper ℝ E
  have : Nontrivial E := Module.finrank_pos_iff.mp hd
  refine shortest_outside L {0} ?_
  by_contra! h0
  have sub : span ℝ (L : Set E) ≤ ⊥ := span_le.mpr (fun x hx => h0 x hx)
  rw [h] at sub
  exact top_ne_bot (le_bot_iff.mp sub)
set_option maxHeartbeats 1100000 in
theorem lift_reduced_basis {n : ℕ} (L : Submodule ℤ E) {x : E}
    (hx : x ∈ L) (hx0 : x ≠ 0) (hm : ∀ y ∈ L, y ≠ 0 → ‖x‖ ≤ ‖y‖)
    {v : Fin n → (ℝ ∙ x)ᗮ} (hv : LinearIndependent ℝ v)
    (hs : span ℤ (Set.range v) = L.map (dropLine x)) :
    ∃ (y : Fin n → E) (t : Fin n → ℝ), (∀ i, |t i| ≤ 1/2) ∧
      (∀ i, y i = (v i : E) + t i • x) ∧
      LinearIndependent ℝ (Fin.cons x y : Fin (n+1) → E) ∧
      span ℤ (Set.range (Fin.cons x y : Fin (n+1) → E)) = L := by
  have hi (i : Fin n) : v i ∈ L.map (dropLine x) := by
    rw [← hs]
    exact subset_span (Set.mem_range_self _)
  choose y hy he hr using fun i => lift_projected L x hx (hi i)
  choose t ht ht' using hr
  refine ⟨y,t,ht,ht',?_,?_⟩
  · apply reduced_independent (ℝ ∙ x)ᗮ.orthogonalProjectionOnto.toLinearMap hx0 (dropLine_self x)
    exact (show (ℝ ∙ x)ᗮ.orthogonalProjectionOnto.toLinearMap ∘ y = v from funext he).symm ▸ hv
  · refine span_lifts_eq (dropLine x) hx ?_ y hy ?_
    · exact fun _ h => shortest_kernel L x hx hx0 hm h.1 h.2
    · rw [show (fun i => dropLine x (y i)) = v from funext he,hs]
end Matrices
end
section -- FrameStep
namespace Matrices
open Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem extend_frame {x : E} (hx : x ≠ 0)
    {v w : Fin n → (ℝ ∙ x)ᗮ} {u : Fin n → Fin n → ℝ} (h : ReducedFrame v w u)
    {t : Fin n → ℝ} (ht : ∀ i, |t i| ≤ 1 / 2)
    {y : Fin n → E} (hy : ∀ i, y i = (v i : E) + t i • x)
    (hgap : ∀ i : Fin n, i.val = 0 → Real.sqrt 3 / 2 * ‖x‖ ≤ ‖w i‖) :
    ReducedFrame (Fin.cons x y) (Fin.cons x (fun i => (w i : E))) (extendU u t) where
  nz := by
    intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i =>
      simp only [Fin.cons_succ]
      exact fun he => h.nz i (Subtype.ext he)
  orth := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_zero, Fin.cons_succ] at *
    · exact (hij rfl).elim
    · exact mem_orthogonal_singleton_iff_inner_right.mp (w _).property
    · exact mem_orthogonal_singleton_iff_inner_left.mp (w _).property
    · exact h.orth _ _ (fun he => hij (congrArg Fin.succ he))
  diag := by
    intro i
    cases i using Fin.cases <;> simp [extendU, h.diag]
  lower := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [extendU] at *
    exact h.lower _ _ hij
  upper := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [extendU] at *
    · exact ht _
    · simpa using h.upper _ _ hij
  repr := by
    intro j
    rw [Fin.sum_univ_succ]
    cases j using Fin.cases with
    | zero => simp [extendU]
    | succ j =>
      simp only [Fin.cons_succ, Fin.cons_zero, extendU, hy, h.repr, Submodule.coe_sum,
        Submodule.coe_smul_of_tower]
      exact add_comm _ _
  gap := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [Fin.val_succ] at *
    · exact hgap _ hij
    · exact h.gap _ _ hij
end Matrices
end
section -- ReducedExistence
namespace Matrices
open Submodule
set_option maxHeartbeats 1100000 in
theorem exists_reduced_frame {n : ℕ} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] (hs : span ℝ (L : Set E) = ⊤)
    (hd : Module.finrank ℝ E = n) :
    ∃ (v w : Fin n → E) (u : Fin n → Fin n → ℝ),
      ReducedFrame v w u ∧ LinearIndependent ℝ v ∧ span ℤ (Set.range v) = L := by
  induction n generalizing E with
  | zero =>
    have : Subsingleton E := (Module.finrank_eq_zero_iff_of_free ℝ E).mp hd
    refine ⟨0,0,0,?_,linearIndependent_empty_type,?_⟩
    · constructor <;> intro i <;> exact Fin.elim0 i
    · exact Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨x,hx,hx0,hm⟩ := has_minimal_vector L hs (by omega)
    have := FiniteDimensional.proper ℝ E
    have := projected_discrete L x hx
    obtain ⟨v,w,u,h,hv,hspan⟩ := ih (L.map (dropLine x)) (projected_full L x hs)
      (projected_dim x hd hx0)
    obtain ⟨y,t,ht,hy,hli,hgen⟩ := lift_reduced_basis L hx hx0 hm hv hspan
    refine ⟨_,_,_,extend_frame hx0 h ht hy ?_,hli,hgen⟩
    intro i hi
    apply projected_minimum L x hx hm _ (h.nz i)
    rw [← hspan, ← h.first i hi]
    exact subset_span (Set.mem_range_self _)
end Matrices
end
section -- EuclideanSection
namespace Matrices
open Submodule Module
set_option maxHeartbeats 1100000 in
noncomputable def euclideanCoordinates (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)
set_option maxHeartbeats 1100000 in
noncomputable def euclideanIntegerLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  ZLattice.comap ℝ (realIntegerLattice n) (euclideanCoordinates n).toLinearMap
set_option maxHeartbeats 1100000 in
instance euclideanIntegerLattice_discrete (n : ℕ) : DiscreteTopology (euclideanIntegerLattice n) := by
  unfold euclideanIntegerLattice
  infer_instance
set_option maxHeartbeats 1100000 in
instance euclideanIntegerLattice_isZLattice (n : ℕ) : IsZLattice ℝ (euclideanIntegerLattice n) := by
  unfold euclideanIntegerLattice realIntegerLattice
  infer_instance
variable {n : ℕ} (P : Submodule ℚ (Fin n → ℚ))
set_option maxHeartbeats 1100000 in
noncomputable def euclideanSpan : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (realSpan P).comap (euclideanCoordinates n).toLinearMap
set_option maxHeartbeats 1100000 in
noncomputable def euclideanSpanEquiv : euclideanSpan P ≃L[ℝ] realSpan P :=
  (euclideanCoordinates n).ofSubmodule' (realSpan P)
set_option maxHeartbeats 1100000 in
theorem euclideanSpan_finrank : finrank ℝ (euclideanSpan P) = finrank ℚ P :=
  (euclideanSpanEquiv P).toLinearEquiv.finrank_eq.trans (realSpan_finrank P)
set_option maxHeartbeats 1100000 in
noncomputable def euclideanSection : Submodule ℤ (euclideanSpan P) :=
  ZLattice.comap ℝ (realIntegralSection P) (euclideanSpanEquiv P).toLinearMap
set_option maxHeartbeats 1100000 in
instance euclideanSection_discrete : DiscreteTopology (euclideanSection P) := by
  unfold euclideanSection
  infer_instance
set_option maxHeartbeats 1100000 in
instance euclideanSection_isZLattice : IsZLattice ℝ (euclideanSection P) := by
  unfold euclideanSection
  infer_instance
set_option maxHeartbeats 1100000 in
theorem euclideanSection_span : span ℝ (euclideanSection P : Set (euclideanSpan P)) = ⊤ :=
  IsZLattice.span_top
set_option maxHeartbeats 1100000 in
theorem euclideanSection_reduced :
    ∃ (v w : Fin (finrank ℚ P) → euclideanSpan P)
      (u : Fin (finrank ℚ P) → Fin (finrank ℚ P) → ℝ),
      ReducedFrame v w u ∧ LinearIndependent ℝ v ∧ span ℤ (Set.range v) = euclideanSection P :=
  exists_reduced_frame (euclideanSection P) (euclideanSection_span P) (euclideanSpan_finrank P)
end Matrices
end
section -- FrameCovolume
namespace Matrices.ReducedFrame
open MeasureTheory Submodule Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {v w : Fin n → E} {u : Fin n → Fin n → ℝ}
set_option maxHeartbeats 1100000 in
theorem orthonormal_columns (h : ReducedFrame v w u) :
    Orthonormal ℝ (fun i => ‖w i‖⁻¹ • w i) := by
  constructor
  · intro i
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h.nz i))]
  · intro i j hij
    rw [real_inner_smul_left, real_inner_smul_right, h.orth i j hij, mul_zero, mul_zero]
set_option maxHeartbeats 1100000 in
theorem normalized_entry (h : ReducedFrame v w u) (i j : Fin n) :
    inner ℝ (‖w i‖⁻¹ • w i) (v j) = u i j * ‖w i‖ := by
  rw [h.repr j, inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
      sq, ← mul_assoc ‖w i‖⁻¹, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h.nz i)), one_mul]
  · intro k _ hki
    rw [real_inner_smul_right, real_inner_smul_left, h.orth i k (Ne.symm hki), mul_zero, mul_zero]
  · simp
set_option maxHeartbeats 1100000 in
theorem normalized_det (h : ReducedFrame v w u) (e : OrthonormalBasis (Fin n) ℝ E)
    (he : ∀ i, e i = ‖w i‖⁻¹ • w i) :
    e.toBasis.det v = ∏ i, ‖w i‖ := by
  have hentry (i j : Fin n) : e.toBasis.toMatrix v i j = u i j * ‖w i‖ := by
    rw [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, he, h.normalized_entry]
  have hu : (e.toBasis.toMatrix v).IsUpperTriangular := by
    intro i j hji
    rw [hentry, h.lower i j hji, zero_mul]
  rw [Basis.det_apply, Matrix.det_of_isUpperTriangular hu]
  simp only [hentry, h.diag, one_mul]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 1100000 in
theorem covolume_eq (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v)
    (hd : Module.finrank ℝ E = n) {L : Submodule ℤ E} (hL : span ℤ (Set.range v) = L) :
    ZLattice.covolume L = ∏ i, ‖w i‖ := by
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ E := (Fintype.card_fin n).trans hd.symm
  let b := basisOfLinearIndependentOfCardEqFinrank' v hv hcard
  let e := OrthonormalBasis.mk h.orthonormal_columns
    (h.orthonormal_columns.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  have hb : ⇑b = v := by simp [b]
  have he (i : Fin n) : e i = ‖w i‖⁻¹ • w i := by simp [e]
  have hevol : volume.real (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume),
      measureReal_def, OrthonormalBasis.coe_toBasis, e.volume_parallelepiped, ENNReal.toReal_one]
  have hL' : span ℤ (Set.range b) = L := by rw [hb, hL]
  rw [← hL', ZLattice.covolume_eq_measure_fundamentalDomain _ volume
        (ZSpan.isAddFundamentalDomain b volume), ZSpan.measureReal_fundamentalDomain b volume e.toBasis,
      hevol, mul_one, hb, h.normalized_det e he, abs_of_nonneg (Finset.prod_nonneg (fun _ _ => norm_nonneg _))]
end Matrices.ReducedFrame
end
section -- RationalHeight
namespace Matrices
open MeasureTheory Submodule Module
variable {n : ℕ} (P : Submodule ℚ (Fin n → ℚ))
set_option maxHeartbeats 1100000 in
noncomputable def rationalHeight : ℝ := ZLattice.covolume (euclideanSection P)
set_option maxHeartbeats 1100000 in
theorem rationalHeight_pos : 0 < rationalHeight P :=
  ZLattice.covolume_pos (euclideanSection P) volume
set_option maxHeartbeats 1100000 in
theorem rationalHeight_eq {k : ℕ} {v w : Fin k → euclideanSpan P}
    {u : Fin k → Fin k → ℝ} (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v)
    (hd : finrank ℚ P = k) (hs : span ℤ (Set.range v) = euclideanSection P) :
    rationalHeight P = ∏ i, ‖w i‖ :=
  h.covolume_eq hv ((euclideanSpan_finrank P).trans hd) hs
set_option maxHeartbeats 1100000 in
theorem realIntegerLattice_covolume (n : ℕ) : ZLattice.covolume (realIntegerLattice n) = 1 := by
  unfold realIntegerLattice
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin n)) volume),
    ZSpan.fundamentalDomain_pi_basisFun, measureReal_def, volume_pi_pi]
  simp
set_option maxHeartbeats 1100000 in
@[simp] theorem euclideanSpan_top :
    euclideanSpan (⊤ : Submodule ℚ (Fin n → ℚ)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [euclideanSpan_finrank, finrank_top]
  simp
end Matrices
end
section -- DiscreteTranslate
namespace Matrices
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) [DiscreteTopology Γ]
set_option maxHeartbeats 1100000 in
theorem exists_open_inv_mul_discrete :
    ∃ Ω : Set G, IsOpen Ω ∧ 1 ∈ Ω ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω, x⁻¹ * y ∈ Γ → x⁻¹ * y = 1 := by
  obtain ⟨W, ho, hw⟩ := (isOpen_induced_iff (f := ((↑) : Γ → G))).mp
    (isOpen_discrete ({1} : Set Γ))
  have h1 : (1 : G) ∈ W := by
    change (1 : Γ) ∈ ((↑) : Γ → G) ⁻¹' W
    rw [hw]; rfl
  have hc : Continuous (fun p : G × G => p.1⁻¹ * p.2) := continuous_fst.inv.mul continuous_snd
  obtain ⟨U, V, hu, hu1, hv, hv1, hs⟩ := mem_nhds_prod_iff'.mp
    ((ho.preimage hc).mem_nhds (show ((1,1) : G × G) ∈ _ by simpa using h1))
  refine ⟨U ∩ V, hu.inter hv, ⟨hu1,hv1⟩, ?_⟩
  intro x hx y hy hxy
  have hn : (⟨x⁻¹ * y,hxy⟩ : Γ) ∈ ((↑) : Γ → G) ⁻¹' W := hs (a := (x,y)) ⟨hx.1,hy.2⟩
  rw [hw, Set.mem_singleton_iff] at hn
  exact congrArg (fun g : Γ => (g : G)) hn
set_option maxHeartbeats 1100000 in
theorem exists_open_disjoint_right_translates :
    ∃ Ω : Set G, IsOpen Ω ∧ 1 ∈ Ω ∧
      Pairwise (fun g h : Γ => Disjoint ((· * (g : G)) '' Ω) ((· * (h : G)) '' Ω)) := by
  obtain ⟨Ω, ho, h1, hs⟩ := exists_open_inv_mul_discrete Γ
  refine ⟨Ω,ho,h1,?_⟩
  intro g h hne
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  change y * (h : G) = x * (g : G) at he
  have heq : x⁻¹ * y = (g : G) * (h : G)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, he, inv_mul_cancel_left]
  have hm : x⁻¹ * y ∈ Γ := heq.symm ▸ Γ.mul_mem g.property (Γ.inv_mem h.property)
  have he' := hs x hx y hy hm
  rw [heq, mul_inv_eq_one] at he'
  exact hne (Subtype.ext he')
end Matrices
end
section -- IntegerNeighborhood
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem int_eq_of_near {a b : ℤ} (h : |(a : ℝ) - b| < 1) : a = b := by
  have hh : |((a-b : ℤ) : ℝ)| < 1 := by simpa using h
  have h₁ : (-1:ℤ) < a-b := by exact_mod_cast (abs_lt.mp hh).1
  have h₂ : a-b < (1:ℤ) := by exact_mod_cast (abs_lt.mp hh).2
  omega
set_option maxHeartbeats 1100000 in
theorem integral_identity_isolated {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, |(A i j : ℝ) - ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℝ)| < 1) :
    A = 1 := by
  ext i j
  exact int_eq_of_near (h i j)
end Matrices
end
section -- IntegralGLDiscrete
namespace Matrices
open Matrix
set_option maxHeartbeats 1100000 in
def integralGLMap (n : ℕ) : GL (Fin n) ℤ →* GL (Fin n) ℝ :=
  GeneralLinearGroup.map (Int.castRingHom ℝ)
set_option maxHeartbeats 1100000 in
def integralGL (n : ℕ) : Subgroup (GL (Fin n) ℝ) := (integralGLMap n).range
set_option maxHeartbeats 1100000 in
theorem integralGLMap_injective (n : ℕ) : Function.Injective (integralGLMap n) := by
  intro g h e
  apply Units.ext
  ext i j
  exact Int.cast_injective (α := ℝ) (congrArg (fun A : GL (Fin n) ℝ => A i j) e)
set_option maxHeartbeats 1100000 in
instance integralGL_discrete (n : ℕ) : DiscreteTopology (integralGL n) := by
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  let W (i j : Fin n) : Set (integralGL n) :=
    {g | |g.val i j - ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℝ)| < 1}
  have hw (i j : Fin n) : IsOpen (W i j) := by
    have hc : Continuous (fun g : integralGL n => g.val.val) :=
      Units.continuous_val.comp continuous_subtype_val
    exact isOpen_lt (((hc.matrix_elem i j).sub continuous_const).abs) continuous_const
  have he : ({1} : Set (integralGL n)) = ⋂ i, ⋂ j, W i j := by
    ext g
    simp only [Set.mem_singleton_iff, Set.mem_iInter, W, Set.mem_ofPred_eq]
    constructor
    · rintro rfl i j
      change |(1 : Matrix (Fin n) (Fin n) ℝ) i j - _| < 1
      simp [Matrix.one_apply]
    · intro hg
      obtain ⟨A, hA⟩ := g.property
      rw [← hA] at hg
      have ha : A = 1 := Units.ext (integral_identity_isolated A.val hg)
      exact Subtype.ext (hA.symm.trans (by rw [ha, map_one]; rfl))
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (hw i)
set_option maxHeartbeats 1100000 in
theorem integralGL_disjoint_translates (n : ℕ) :
    ∃ Ω : Set (GL (Fin n) ℝ), IsOpen Ω ∧ 1 ∈ Ω ∧
      Pairwise (fun g h : GL (Fin n) ℤ =>
        Disjoint ((· * integralGLMap n g) '' Ω) ((· * integralGLMap n h) '' Ω)) := by
  obtain ⟨Ω,ho,h1,hd⟩ := exists_open_disjoint_right_translates (integralGL n)
  refine ⟨Ω,ho,h1,?_⟩
  intro g h hne
  exact hd (i := ⟨integralGLMap n g,g,rfl⟩) (j := ⟨integralGLMap n h,h,rfl⟩)
    (fun e => hne (integralGLMap_injective n (congrArg Subtype.val e)))
end Matrices
end
section -- QRSphereMass
namespace Matrices
open MeasureTheory Metric Module
open scoped ENNReal
set_option maxHeartbeats 1100000 in
noncomputable def qrSphereMass : ℕ → ℝ≥0∞
  | 0 => 1
  | n+1 => ((n+1 : ℕ) : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1) *
      qrSphereMass n
set_option maxHeartbeats 1100000 in
@[simp] theorem qrSphereMass_zero : qrSphereMass 0 = 1 := rfl
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem volume_unit_ball_of_finrank (hd : finrank ℝ E = n) :
    volume (ball (0 : E) 1) = volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  subst n
  rw [← ((stdOrthonormalBasis ℝ E).measurePreserving_repr_symm).measure_preimage
    measurableSet_ball.nullMeasurableSet, LinearIsometryEquiv.preimage_ball]
  simp
set_option maxHeartbeats 1100000 in
theorem qrSphereMass_succ (hd : finrank ℝ E = n+1) :
    qrSphereMass (n+1) = ((n+1 : ℕ) : ℝ≥0∞) * volume (ball (0 : E) 1) * qrSphereMass n := by
  rw [volume_unit_ball_of_finrank hd, qrSphereMass]
set_option maxHeartbeats 1100000 in
theorem qrSphereMass_ne_top (k : ℕ) : qrSphereMass k ≠ ∞ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qrSphereMass]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_ne_top) ih
end Matrices
end
section -- AngularInvariant
namespace Matrices
open MeasureTheory Submodule Metric Set
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1100000 in
theorem invariant_eq_of_norm_eq {α : Type*} {F : E → α}
    (hinv : ∀ (e : E ≃ₗᵢ[ℝ] E) x, F (e x) = F x) {x y : E} (h : ‖x‖ = ‖y‖) :
    F x = F y := by
  have he := hinv (ℝ ∙ (x - y))ᗮ.reflection x
  rw [reflection_sub h] at he
  exact he.symm
variable [MeasurableSpace E]
end Matrices
end
section -- PolarRadial
namespace Matrices
open MeasureTheory Set Metric
open scoped ENNReal
set_option maxHeartbeats 1100000 in
theorem lintegral_radial_density (d : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t : Ioi (0 : ℝ), f t ∂Measure.volumeIoiPow d) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ d) * f t := by
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
    (measurable_subtype_coe.pow_const d |>.ennreal_ofReal) (g := fun t : Ioi (0 : ℝ) => f t) (hf.comp measurable_subtype_coe)]
  exact lintegral_subtype_comap measurableSet_Ioi (fun t : ℝ => ENNReal.ofReal (t ^ d) * f t)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 1100000 in
theorem lintegral_norm_addHaar (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f ‖x‖ ∂μ) = (Module.finrank ℝ E : ℝ≥0∞) * μ (ball 0 1) *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (Module.finrank ℝ E - 1)) * f t := by
  calc
    _ = ∫⁻ x : ({0}ᶜ : Set E), f ‖x.val‖ ∂(μ.comap (↑)) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun x => f ‖x‖),
        restrict_compl_singleton]
    _ = ∫⁻ x, f x.2 ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
      simpa using μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        (Homeomorph.measurableEmbedding _) (f ∘ Subtype.val ∘ Prod.snd)
    _ = _ := by
      rw [lintegral_prod (fun x : sphere (0 : E) 1 × Ioi (0 : ℝ) => f x.2)
        (hf.comp (measurable_subtype_coe.comp measurable_snd)).aemeasurable]
      dsimp only
      rw [lintegral_const, Measure.toSphere_apply_univ, lintegral_radial_density _ hf, mul_comm]
end Matrices
end
section -- PolarDirectional
namespace Matrices
open MeasureTheory Set Metric
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 1100000 in
theorem lintegral_polar_addHaar (μ : Measure E) [μ.IsAddHaarMeasure]
    {F : E → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂μ) = ∫⁻ u : sphere (0 : E) 1,
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (Module.finrank ℝ E - 1)) * F (t • u.val))
      ∂μ.toSphere := by
  let g := fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => F (p.2.val • p.1.val)
  have hg : Measurable g := hF.comp
    ((measurable_subtype_coe.comp measurable_snd).smul (measurable_subtype_coe.comp measurable_fst))
  calc
    _ = ∫⁻ x : ({0}ᶜ : Set E), F x.val ∂(μ.comap (↑)) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    _ = ∫⁻ x, g x ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
      have h := μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        (Homeomorph.measurableEmbedding _) (F ∘ Subtype.val ∘ (homeomorphUnitSphereProd E).symm)
      simpa only [Function.comp_apply, Homeomorph.symm_apply_apply,
        homeomorphUnitSphereProd_symm_apply_coe, g] using h
    _ = _ := by
      rw [lintegral_prod g hg.aemeasurable]
      apply lintegral_congr
      intro u
      exact lintegral_radial_density _ (f := fun t => F (t • u.val))
        (hF.comp (measurable_id.smul measurable_const))
end Matrices
end
section -- OrthogonalVolume
open MeasureTheory Submodule
namespace Matrices
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 1100000 in
theorem orthogonal_measurePreserving (P : Submodule ℝ E) :
    MeasurePreserving (fun x : E => (P.orthogonalProjectionOnto x, Pᗮ.orthogonalProjectionOnto x))
      volume volume := by
  simpa only [Function.comp_def, Submodule.orthogonalDecomposition_apply, WithLp.ofLp_toLp] using
    (WithLp.volume_preserving_ofLp P Pᗮ).comp P.orthogonalDecomposition.measurePreserving
set_option maxHeartbeats 1100000 in
theorem orthogonal_volume (P : Submodule ℝ E) {s : Set P} {t : Set Pᗮ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    volume {x : E | P.orthogonalProjectionOnto x ∈ s ∧ Pᗮ.orthogonalProjectionOnto x ∈ t} =
      volume s * volume t := by
  exact ((orthogonal_measurePreserving P).measure_preimage (hs.prod ht).nullMeasurableSet).trans
    (Measure.prod_prod s t)
end Matrices
end
section -- MixedUncurry
namespace Matrices
open MeasureTheory MeasureTheory.Measure MeasurableSpace Set
open scoped ENNReal
variable {ι : Type*} {X Z : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Z i)]
set_option maxHeartbeats 1100000 in
def mixedUncurry (X Z : ι → Type*) [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Z i)] :
    (∀ i, X i × Z i) ≃ᵐ ((∀ i, X i) × (∀ i, Z i)) where
  toFun p := (fun i => (p i).1, fun i => (p i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (Measurable.of_eval fun i => (measurable_pi_apply i).fst).prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply i).snd)
  measurable_invFun := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
variable [Fintype ι] (μ : ∀ i, Measure (X i)) (ν : ∀ i, Measure (Z i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
set_option maxHeartbeats 1100000 in
theorem measurePreserving_mixedUncurry :
    MeasurePreserving (mixedUncurry X Z) (Measure.pi fun i => (μ i).prod (ν i))
      ((Measure.pi μ).prod (Measure.pi ν)) := by
  refine ⟨(mixedUncurry X Z).measurable, Eq.symm ?_⟩
  refine prod_eq_generateFrom generateFrom_pi generateFrom_pi isPiSystem_pi isPiSystem_pi
    (FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn)
    (FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn) ?_
  rintro _ ⟨s, _, rfl⟩ _ ⟨t, _, rfl⟩
  have he : mixedUncurry X Z ⁻¹' (univ.pi s ×ˢ univ.pi t) = univ.pi fun i => s i ×ˢ t i := by
    ext y
    simp [mixedUncurry, Set.mem_pi, forall_and]
  rw [MeasurableEquiv.map_apply, he]
  simp only [pi_pi, prod_prod, Finset.prod_mul_distrib]
set_option maxHeartbeats 1100000 in
theorem lintegral_mixedUncurry (f : (∀ i, X i × Z i) → ℝ≥0∞) :
    (∫⁻ p, f p ∂Measure.pi fun i => (μ i).prod (ν i)) =
      ∫⁻ q, f (fun i => (q.1 i, q.2 i)) ∂(Measure.pi μ).prod (Measure.pi ν) :=
  (measurePreserving_mixedUncurry μ ν).symm _ |>.lintegral_map_equiv f _
set_option maxHeartbeats 1100000 in
theorem lintegral_mixed_iterated {f : (∀ i, X i × Z i) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂Measure.pi fun i => (μ i).prod (ν i)) =
      ∫⁻ x, ∫⁻ z, f (fun i => (x i, z i)) ∂Measure.pi ν ∂Measure.pi μ := by
  rw [lintegral_mixedUncurry μ ν]
  exact lintegral_prod _ (hf.comp (mixedUncurry X Z).symm.measurable).aemeasurable
end Matrices
end
section -- QRColumnStep
namespace Matrices
open MeasureTheory Submodule Metric Set Module
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {k : ℕ}
set_option maxHeartbeats 1100000 in
theorem volume_preserving_cons :
    MeasurePreserving (fun p : E × (Fin k → E) => (Fin.cons p.1 p.2 : Fin (k+1) → E)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => E) 0
  have he : (fun p : E × (Fin k → E) => (Fin.cons p.1 p.2 : Fin (k+1) → E)) = e.symm := by
    funext p
    exact (Fin.insertNth_zero' p.1 p.2).symm
  rw [he]
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => E) 0).symm _
set_option maxHeartbeats 1100000 in
theorem lintegral_orthogonal_columns (P : Submodule ℝ E)
    {G : (Fin k → E) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ v, G v) = ∫⁻ t : Fin k → P, ∫⁻ w : Fin k → Pᗮ,
      G (fun j => (t j : E) + (w j : E)) := by
  let g := fun z : Fin k → P × Pᗮ => G (fun j => ((z j).1 : E) + ((z j).2 : E))
  have hg : Measurable g := hG.comp (Measurable.of_eval fun j =>
    (measurable_subtype_coe.comp (measurable_pi_apply j).fst).add
      (measurable_subtype_coe.comp (measurable_pi_apply j).snd))
  have hm := volume_preserving_pi (α' := fun _ : Fin k => E) (β' := fun _ => P × Pᗮ)
    (fun _ => orthogonal_measurePreserving P)
  calc
    _ = ∫⁻ z, g z := by
      rw [← hm.lintegral_comp hg]
      apply lintegral_congr
      intro v
      exact congrArg G (funext fun j => (P.starProjection_add_starProjection_orthogonal (v j)).symm)
    _ = _ := lintegral_mixed_iterated (fun _ => (volume : Measure P))
      (fun _ => (volume : Measure Pᗮ)) hg
end Matrices
end
section -- UnitLineMeasure
namespace Matrices
open MeasureTheory Submodule Metric Set Module
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : sphere (0 : E) 1)
set_option maxHeartbeats 1100000 in
noncomputable def unitLine : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ u.val) where
  toLinearEquiv := LinearEquiv.toSpanNonzeroSingleton ℝ E u.val (ne_zero_of_mem_unit_sphere u)
  norm_map' t := by
    change ‖t • u.val‖ = ‖t‖
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one]
variable [MeasurableSpace E] [BorelSpace E] {k : ℕ}
set_option maxHeartbeats 1100000 in
theorem unitLine_preserving : MeasurePreserving (unitLine u) :=
  (unitLine u).measurePreserving
set_option maxHeartbeats 1100000 in
theorem unitLine_pi_preserving :
    MeasurePreserving (fun c : Fin k → ℝ => fun j => unitLine u (c j)) :=
  volume_preserving_pi (α' := fun _ => ℝ) (β' := fun _ => ℝ ∙ u.val)
    (fun _ => unitLine_preserving u)
set_option maxHeartbeats 1100000 in
theorem lintegral_unitLine_pi (G : (Fin k → ℝ ∙ u.val) → ℝ≥0∞) :
    (∫⁻ t, G t) = ∫⁻ c : Fin k → ℝ, G (fun j => unitLine u (c j)) := by
  let e : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ ∙ u.val) :=
    MeasurableEquiv.piCongrRight (fun _ => (unitLine u).toHomeomorph.toMeasurableEquiv)
  exact MeasurePreserving.lintegral_map_equiv G e (unitLine_pi_preserving u)
end Matrices
end
section -- QRInvariantStep
namespace Matrices
open MeasureTheory Submodule Metric Set Module
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {k : ℕ}
    {F : (Fin (k+1) → E) → ℝ≥0∞}
set_option maxHeartbeats 1100000 in
theorem qr_marginal_invariant (hinv : ∀ (e : E ≃ₗᵢ[ℝ] E) v, F (e ∘ v) = F v)
    (e : E ≃ₗᵢ[ℝ] E) (x : E) :
    (∫⁻ v : Fin k → E, F (Fin.cons (e x) v)) = ∫⁻ v : Fin k → E, F (Fin.cons x v) := by
  let T : (Fin k → E) ≃ᵐ (Fin k → E) :=
    MeasurableEquiv.piCongrRight (fun _ => e.toHomeomorph.toMeasurableEquiv)
  have ht : MeasurePreserving T :=
    volume_preserving_pi (α' := fun _ => E) (β' := fun _ => E) (fun _ => e.measurePreserving)
  rw [ht.lintegral_map_equiv _ T]
  apply lintegral_congr
  intro v
  have he : (Fin.cons (e x) (T v) : Fin (k+1) → E) = e ∘ Fin.cons x v := by
    funext j
    cases j using Fin.cases with
    | zero => simp
    | succ i => simp only [Function.comp_apply, Fin.cons_succ]; rfl
  rw [he, hinv]
set_option maxHeartbeats 1100000 in
theorem qr_invariant_step (u : sphere (0 : E) 1) (hF : Measurable F)
    (hinv : ∀ (e : E ≃ₗᵢ[ℝ] E) v, F (e ∘ v) = F v) :
    (∫⁻ v, F v) = (finrank ℝ E : ℝ≥0∞) * volume (ball (0 : E) 1) *
      ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (finrank ℝ E - 1)) *
        ∫⁻ c : Fin k → ℝ, ∫⁻ w : Fin k → (ℝ ∙ u.val)ᗮ,
          F (Fin.cons (a • u.val) (fun j => c j • u.val + (w j : E))) := by
  have : Nontrivial E := ⟨u.val, 0, ne_zero_of_mem_unit_sphere u⟩
  let g := fun p : E × (Fin k → E) => F (Fin.cons p.1 p.2)
  let G := fun x => ∫⁻ v, g (x,v)
  have hg : Measurable g := hF.comp volume_preserving_cons.measurable
  have hG : Measurable G := hg.lintegral_prod_right'
  have he (x : E) : G x = G (‖x‖ • u.val) := by
    apply invariant_eq_of_norm_eq (F := G) (qr_marginal_invariant hinv)
    simp [norm_smul, norm_eq_of_mem_sphere u]
  calc
    _ = ∫⁻ p, g p := (volume_preserving_cons.lintegral_comp hF).symm
    _ = ∫⁻ x, G x := lintegral_prod g hg.aemeasurable
    _ = ∫⁻ x : E, G (‖x‖ • u.val) := lintegral_congr he
    _ = _ := by
      have hm : Measurable (fun a : ℝ => G (a • u.val)) :=
        hG.comp (measurable_id.smul measurable_const)
      rw [lintegral_norm_addHaar volume hm]
      congr 1
      apply lintegral_congr
      intro a
      congr 1
      unfold G
      rw [lintegral_orthogonal_columns (ℝ ∙ u.val)
        (G := fun v => g (a • u.val,v)) (hg.comp measurable_prodMk_left), lintegral_unitLine_pi]
      rfl
end Matrices
end
section -- QRTailInvariant
namespace Matrices
open Submodule Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
section
variable (P : Submodule ℝ E) [P.HasOrthogonalProjection] (e : Pᗮ ≃ₗᵢ[ℝ] Pᗮ)
set_option maxHeartbeats 1100000 in
noncomputable def extendComplement : E ≃ₗᵢ[ℝ] E :=
  P.orthogonalDecomposition.trans
    ((LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ P) e).trans
      P.orthogonalDecomposition.symm)
set_option maxHeartbeats 1100000 in
theorem extendComplement_add (p : P) (w : Pᗮ) :
    extendComplement P e ((p : E) + (w : E)) = (p : E) + (e w : E) := by
  change extendComplement P e (P.orthogonalDecomposition.symm (WithLp.toLp 2 (p,w))) = _
  unfold extendComplement
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl
set_option maxHeartbeats 1100000 in
theorem extendComplement_fixed (p : P) : extendComplement P e p = (p : E) := by
  simpa using extendComplement_add P e p 0
set_option maxHeartbeats 1100000 in
theorem extendComplement_apply (w : Pᗮ) : extendComplement P e w = (e w : E) := by
  simpa using extendComplement_add P e 0 w
end
set_option maxHeartbeats 1100000 in
theorem qr_tail_invariant {k : ℕ} {α : Type*} {F : (Fin (k+1) → E) → α}
    (hinv : ∀ (e : E ≃ₗᵢ[ℝ] E) v, F (e ∘ v) = F v)
    (u : sphere (0 : E) 1) (a : ℝ) (c : Fin k → ℝ)
    (e : (ℝ ∙ u.val)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ u.val)ᗮ) (w : Fin k → (ℝ ∙ u.val)ᗮ) :
    F (Fin.cons (a • u.val) (fun j => c j • u.val + (e (w j) : E))) =
      F (Fin.cons (a • u.val) (fun j => c j • u.val + (w j : E))) := by
  let T := extendComplement (ℝ ∙ u.val) e
  have hu : T u.val = u.val :=
    extendComplement_fixed (ℝ ∙ u.val) e ⟨_,mem_span_singleton_self _⟩
  have hw (j) : T (w j) = (e (w j) : E) := extendComplement_apply _ _ _
  refine Eq.trans ?_ (hinv T _)
  apply congrArg F
  funext i
  cases i using Fin.cases with
  | zero => simp [hu]
  | succ j => simp [hu, hw]
end Matrices
end
section -- QRIntegral
namespace Matrices
open MeasureTheory Submodule Metric Set Module
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {k : ℕ}
set_option maxHeartbeats 1100000 in
theorem measurable_qr_tail (u : sphere (0 : E) 1) (a : ℝ) (t : Fin k → ℝ ∙ u.val) :
    Measurable (fun w : Fin k → (ℝ ∙ u.val)ᗮ =>
      (Fin.cons (a • u.val) (fun j => (t j : E) + (w j : E)) : Fin (k+1) → E)) :=
  volume_preserving_cons.measurable.comp (measurable_const.prodMk
    (Measurable.of_eval fun j => measurable_const.add
      (measurable_subtype_coe.comp (measurable_pi_apply j))))
end Matrices
end
section -- QRInvariantTriangular
namespace Matrices
open MeasureTheory Submodule Metric Set Module
open scoped ENNReal
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
def qrJoinIndex : Fin n ⊕ UpperPair n ≃ UpperPair (n+1) :=
  Equiv.ofBijective (Sum.elim (fun j => ⟨(0,j.succ),Fin.succ_pos j⟩)
    (fun p => ⟨(p.val.1.succ,p.val.2.succ),Fin.succ_lt_succ_iff.mpr p.property⟩)) (by
      constructor
      · rintro (i|⟨⟨i,j⟩,h⟩) (l|⟨⟨l,m⟩,g⟩) he <;> simp_all [eq_comm (a := (0 : Fin (n+1)))]
      · rintro ⟨⟨i,j⟩,h⟩
        change i < j at h
        cases j using Fin.cases with
        | zero => exact (not_lt_of_ge (Fin.zero_le i) h).elim
        | succ j =>
          cases i using Fin.cases with
          | zero => exact ⟨.inl j,rfl⟩
          | succ i => exact ⟨.inr ⟨(i,j), Fin.succ_lt_succ_iff.mp h⟩,rfl⟩)
set_option maxHeartbeats 1100000 in
def qrJoin : ((Fin n → ℝ) × (UpperPair n → ℝ)) ≃ᵐ (UpperPair (n+1) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ UpperPair n => ℝ)).symm.trans
    (MeasurableEquiv.arrowCongr' qrJoinIndex (MeasurableEquiv.refl ℝ))
set_option maxHeartbeats 1100000 in
theorem qrJoin_preserving : MeasurePreserving (qrJoin (n := n)) :=
  (volume_preserving_arrowCongr' qrJoinIndex (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)).comp (volume_measurePreserving_sumPiEquivProdPi_symm _)
set_option maxHeartbeats 1100000 in
theorem qrJoin_apply (c : Fin n → ℝ) (d : UpperPair n → ℝ) (i : Fin n ⊕ UpperPair n) :
    qrJoin (c,d) (qrJoinIndex i) = Sum.elim c d i := by
  change Sum.elim c d (qrJoinIndex.symm (qrJoinIndex i)) = _
  rw [Equiv.symm_apply_apply]
set_option maxHeartbeats 1100000 in
def qrWeight (a : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, a i ^ (n - 1 - i.val))
set_option maxHeartbeats 1100000 in
theorem qrWeight_measurable : Measurable (qrWeight (n := n)) :=
  (Finset.measurable_fun_prod _ fun i _ =>
    (measurable_pi_apply i).pow_const (n - 1 - i.val)).ennreal_ofReal
set_option maxHeartbeats 1100000 in
theorem qrWeight_cons (a : ℝ) (ha : 0 < a) (b : Fin n → ℝ) :
    qrWeight (Fin.cons a b : Fin (n+1) → ℝ) = ENNReal.ofReal (a ^ n) * qrWeight b := by
  unfold qrWeight
  rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero,
    ENNReal.ofReal_mul (pow_nonneg ha.le _)]
  simp only [Fin.cons_succ, Fin.val_succ, Nat.sub_sub, Nat.add_comm]
set_option maxHeartbeats 1100000 in
def qrFlat (G : (Fin n → ℝ) → (UpperPair n → ℝ) → ℝ≥0∞) :=
  ∫⁻ a in {a : Fin n → ℝ | ∀ i, 0 < a i}, qrWeight a * ∫⁻ c, G a c
set_option maxHeartbeats 1100000 in
theorem qrFlat_succ {G : (Fin (n+1) → ℝ) → (UpperPair (n+1) → ℝ) → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) :
    qrFlat G = ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ n) *
      ∫⁻ c : Fin n → ℝ, qrFlat (n := n) (fun b d => G (Fin.cons a b) (qrJoin (c,d))) := by
  let f := fun a => qrWeight a * ∫⁻ c, G a c
  have hf : Measurable f := qrWeight_measurable.mul hG.lintegral_prod_right'
  have hs : MeasurableSet {a : Fin (n+1) → ℝ | ∀ i, 0 < a i} :=
    measurableSet_setOfPred.mpr (by fun_prop)
  let cons := fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n+1) → ℝ)
  have hc : MeasurePreserving cons := volume_preserving_cons
  have hp : cons ⁻¹' {a | ∀ i, 0 < a i} = Ioi (0 : ℝ) ×ˢ {b | ∀ i, 0 < b i} := by
    ext x
    simp [cons, Fin.forall_fin_succ]
  unfold qrFlat
  rw [← hc.setLIntegral_comp_preimage hs hf, hp, Measure.volume_eq_prod,
    setLIntegral_prod (fun p => f (cons p)) (hf.comp hc.measurable).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  have hm : Measurable (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (UpperPair n → ℝ) =>
      G (Fin.cons a z.1.2) (qrJoin (z.1.1,z.2))) :=
    hG.comp ((volume_preserving_cons.measurable.comp
      (measurable_const.prodMk measurable_fst.snd)).prodMk
        (qrJoin.measurable.comp (measurable_fst.fst.prodMk measurable_snd)))
  have hs' : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
      qrWeight z.2 * ∫⁻ d, G (Fin.cons a z.2) (qrJoin (z.1,d))) :=
    (qrWeight_measurable.comp measurable_snd).mul hm.lintegral_prod_right'
  rw [lintegral_lintegral_swap (f := fun c b => qrWeight b * ∫⁻ d, G (Fin.cons a b) (qrJoin (c,d)))
    hs'.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro b
  change qrWeight (Fin.cons a b : Fin (n+1) → ℝ) * (∫⁻ z, G (Fin.cons a b) z) = _
  have hx : Measurable (fun z : (Fin n → ℝ) × (UpperPair n → ℝ) =>
      G (Fin.cons a b) (qrJoin z)) := hG.comp (measurable_const.prodMk qrJoin.measurable)
  rw [qrWeight_cons a ha, mul_assoc, qrJoin_preserving.lintegral_map_equiv _ qrJoin,
    Measure.volume_eq_prod, lintegral_prod (fun z => G (Fin.cons a b) (qrJoin z)) hx.aemeasurable,
    lintegral_const_mul' (qrWeight b) _ ENNReal.ofReal_ne_top]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1100000 in
def qrEntry (a : Fin n → ℝ) (c : UpperPair n → ℝ) (i j : Fin n) : ℝ :=
  if h : i < j then c ⟨(i,j),h⟩ else if i = j then a i else 0
set_option maxHeartbeats 1100000 in
def qrTriColumns (v : Fin n → E) (a : Fin n → ℝ) (c : UpperPair n → ℝ) (j : Fin n) :=
  ∑ i, qrEntry a c i j • v i
set_option maxHeartbeats 1100000 in
theorem qrTriColumns_cons (v : Fin (n+1) → E)
    (w : Fin n → (ℝ ∙ v 0)ᗮ) (hw : ∀ i, (w i : E) = v i.succ)
    (a : ℝ) (b c : Fin n → ℝ) (d : UpperPair n → ℝ) :
    qrTriColumns v (Fin.cons a b) (qrJoin (c,d)) =
      Fin.cons (a • v 0) (fun j => c j • v 0 + ((qrTriColumns (E := ↥(ℝ ∙ v 0)ᗮ) w b d j) : E)) := by
  funext j
  unfold qrTriColumns
  rw [Fin.sum_univ_succ]
  cases j using Fin.cases with
  | zero => simp [qrEntry]
  | succ j =>
    rw [Fin.cons_succ, Submodule.coe_sum]
    congr 1
    · simp only [qrEntry, Fin.succ_pos, dite_true]
      exact congrArg (· • v 0) (qrJoin_apply c d (.inl j))
    · apply Finset.sum_congr rfl
      intro i _
      rw [Submodule.coe_smul_of_tower,hw]
      congr 1
      by_cases h : i < j
      · simp only [qrEntry, Fin.succ_lt_succ_iff.mpr h, h, dite_true]
        exact qrJoin_apply c d (.inr ⟨(i,j),h⟩)
      · simp [qrEntry,h]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 1100000 in
theorem measurable_qrTriColumns (v : Fin n → E) :
    Measurable (Function.uncurry (qrTriColumns v)) := by
  apply Measurable.of_eval
  intro j
  simp only [Function.uncurry, qrTriColumns]
  apply Finset.measurable_fun_sum
  intro i _
  apply Measurable.smul _ measurable_const
  unfold qrEntry
  split_ifs <;> fun_prop
set_option maxHeartbeats 1100000 in
theorem qrFlat_zero (G : (Fin 0 → ℝ) → (UpperPair 0 → ℝ) → ℝ≥0∞) :
    qrFlat G = G 0 0 := by
  have : IsEmpty (UpperPair 0) := ⟨fun i => Fin.elim0 i.val.1⟩
  have h : {a : Fin 0 → ℝ | ∀ i, 0 < a i} = univ := by ext; simp
  rw [qrFlat,h, Measure.restrict_univ, Measure.volume_pi_eq_dirac (α := fun _ : Fin 0 => ℝ) 0,
    lintegral_dirac, Measure.volume_pi_eq_dirac (α := fun _ : UpperPair 0 => ℝ) 0, lintegral_dirac]
  simp [qrWeight]
set_option maxHeartbeats 1100000 in
theorem qr_triangular_integral (v : Fin n → E) (hv : Orthonormal ℝ v)
    (hd : finrank ℝ E = n) {F : (Fin n → E) → ℝ≥0∞}
    (hF : Measurable F) (hinv : ∀ (e : E ≃ₗᵢ[ℝ] E) x, F (e ∘ x) = F x) :
    (∫⁻ x, F x) = qrSphereMass n * qrFlat (fun a c => F (qrTriColumns v a c)) := by
  induction n generalizing E with
  | zero =>
    rw [qrFlat_zero, qrSphereMass_zero, one_mul,
      Measure.volume_pi_eq_dirac (α := fun _ : Fin 0 => E) Fin.elim0, lintegral_dirac]
    exact congrArg F (Subsingleton.elim _ _)
  | succ n ih =>
    let u : sphere (0 : E) 1 := ⟨v 0, by simp [hv.1]⟩
    let w : Fin n → (ℝ ∙ u.val)ᗮ := fun i =>
      ⟨v i.succ, mem_orthogonal_singleton_iff_inner_right.mpr (hv.2 (Fin.succ_pos i).ne)⟩
    have hw : Orthonormal ℝ w := by
      exact ⟨fun i => hv.1 i.succ, fun i j h => hv.2 (fun he => h (Fin.succ_injective _ he))⟩
    have he := (ℝ ∙ u.val).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (ne_zero_of_mem_unit_sphere u)] at he
    have hdim : finrank ℝ (ℝ ∙ u.val)ᗮ = n := by omega
    have hg : Measurable (Function.uncurry (fun a c => F (qrTriColumns v a c))) :=
      hF.comp (measurable_qrTriColumns v)
    rw [qr_invariant_step u hF hinv, qrSphereMass_succ hd, qrFlat_succ hg,
      hd, Nat.add_sub_cancel, mul_assoc (_ * _) (qrSphereMass n)]
    congr 1
    rw [← lintegral_const_mul' _ _ (qrSphereMass_ne_top n)]
    apply lintegral_congr
    intro a
    rw [mul_left_comm (qrSphereMass n), ← lintegral_const_mul' _ _ (qrSphereMass_ne_top n)]
    congr 1
    apply lintegral_congr
    intro c
    let G := fun z : Fin n → (ℝ ∙ u.val)ᗮ =>
      F (Fin.cons (a • u.val) (fun j => c j • u.val + (z j : E)))
    have hm : Measurable G := hF.comp (measurable_qr_tail u a (fun j => unitLine u (c j)))
    rw [ih w hw hdim hm (qr_tail_invariant hinv u a c)]
    congr 2
    funext b d
    rw [qrTriColumns_cons v w (fun _ => rfl)]
end
end Matrices
end
section -- TriangularScale
namespace Matrices
open MeasureTheory Matrix Finset
open scoped ENNReal
set_option maxHeartbeats 1100000 in
theorem lintegral_scale_coordinates {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (F : (ι → ℝ) → ℝ≥0∞) :
    (∫⁻ v, F v) = ENNReal.ofReal (∏ i, a i) * ∫⁻ u : ι → ℝ, F (fun i => a i * u i) := by
  classical
  let f := (Matrix.toLin' (diagonal a)).toContinuousLinearMap
  have hd : LinearMap.det f.toLinearMap = ∏ i, a i := by
    change LinearMap.det (Matrix.toLin' (diagonal a)) = _
    rw [LinearMap.det_toLin', Matrix.det_diagonal]
  have hp := prod_pos (s := univ) (fun i _ => ha i)
  have he : Function.Bijective f :=
    (f.toLinearMap.equivOfDetNeZero (by rw [hd]; exact hp.ne')).bijective
  have hh := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (f := f) (f' := fun _ => f) MeasurableSet.univ
    (fun x _ => f.hasFDerivAt.hasFDerivWithinAt) he.1.injOn F
  have hf (u) : f u = fun i => a i * u i := by
    change Matrix.toLin' (diagonal a) u = _
    rw [Matrix.diagonal_toLin']
    rfl
  have hd' : f.det = ∏ i, a i := hd
  rw [Set.image_univ, he.2.range_eq, Measure.restrict_univ] at hh
  simp only [hd', abs_of_pos hp, hf] at hh
  exact hh.trans (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
set_option maxHeartbeats 1100000 in
theorem triangular_scale {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (F : (UpperPair n → ℝ) → ℝ≥0∞) :
    (∫⁻ v, F v) = ENNReal.ofReal (∏ i, a i ^ (n - 1 - i.val)) *
      ∫⁻ u : UpperPair n → ℝ, F (fun p => a p.val.1 * u p) := by
  have he : (∏ p : UpperPair n, a p.val.1) = ∏ i, a i ^ (n - 1 - i.val) := by
    rw [upperPair_product (fun i _ => a i)]
    apply prod_congr rfl
    intro i _
    rw [show univ.filter (fun j => i < j) = Ioi i by ext; simp, prod_const, Fin.card_Ioi]
  rw [← he]
  exact lintegral_scale_coordinates (a := fun p : UpperPair n => a p.val.1) (fun p => ha _) F
end Matrices
end
section -- DensityIdentity
namespace Matrices
open Finset
set_option maxHeartbeats 1100000 in
theorem cross_ratio_product {n : ℕ} (a : Fin n → ℝ) :
    (∏ i, ∏ j with i < j, a i / a j) =
      (∏ i, a i ^ (n-1-i.val)) / ∏ i, a i ^ i.val := by
  simp only [prod_div_distrib]
  congr 1
  · apply prod_congr rfl
    intro i _
    have he : univ.filter (i < ·) = Ioi i := by ext j; simp
    rw [prod_const, he, Fin.card_Ioi]
  · have he : (∏ i, ∏ j with i < j, a j) = ∏ j, ∏ i with i < j, a j := by
      simp only [prod_filter]
      rw [prod_comm]
    rw [he]
    apply prod_congr rfl
    intro j _
    have he : univ.filter (· < j) = Iio j := by ext i; simp
    rw [prod_const, he, Fin.card_Iio]
set_option maxHeartbeats 1100000 in
theorem triangular_density_identity {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0) :
    (∏ i, a i ^ (n-1-i.val))^2 * (∏ i, a i) =
      (∏ i, a i)^n * ∏ i, ∏ j with i < j, a i / a j := by
  rw [cross_ratio_product, ← prod_pow, ← prod_mul_distrib, ← prod_pow,
    ← prod_div_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pow_mul, ← pow_succ]
  rw [← mul_div_assoc, ← pow_add, div_eq_mul_inv, ← pow_sub₀ (a i) (ha i) (show i.val ≤ n+(n-1-i.val) by omega)]
  congr 1
  omega
end Matrices
end
section -- TriangularLogDensity
namespace Matrices
open MeasureTheory Matrix Finset
open scoped ENNReal
set_option maxHeartbeats 1100000 in
theorem lintegral_pi_exp {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℝ≥0∞) :
    (∫⁻ a in {a : ι → ℝ | ∀ i, 0 < a i}, F a) =
      ∫⁻ t : ι → ℝ, ENNReal.ofReal (∏ i, Real.exp (t i)) * F (Real.exp ∘ t) := by
  classical
  let f := fun t : ι → ℝ => Real.exp ∘ t
  let D := fun t : ι → ℝ => ContinuousLinearMap.pi fun i =>
    Real.exp (t i) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)
  have hd (t) : HasFDerivAt f (D t) t := by
    exact hasFDerivAt_pi.mpr (fun i => (hasFDerivAt_apply i t).exp)
  have det (t) : (D t).det = ∏ i, Real.exp (t i) := by
    have dh : (D t).toLinearMap = Matrix.toLin' (diagonal (f t)) := by
      rw [Matrix.diagonal_toLin']
      rfl
    change LinearMap.det (D t).toLinearMap = _
    rw [dh, LinearMap.det_toLin', Matrix.det_diagonal]
    rfl
  have hi : Function.Injective f := fun _ _ h => funext fun i =>
    Real.exp_injective (congrFun h i)
  have hr : Set.range f = {a : ι → ℝ | ∀ i, 0 < a i} := by
    ext a
    constructor
    · rintro ⟨t,rfl⟩ i
      exact Real.exp_pos _
    · intro ha
      exact ⟨Real.log ∘ a, funext fun i => Real.exp_log (ha i)⟩
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (f := f) (f' := D) MeasurableSet.univ (fun t _ => (hd t).hasFDerivWithinAt) hi.injOn F
  rw [Set.image_univ, hr, Measure.restrict_univ] at h
  refine h.trans (lintegral_congr fun t => ?_)
  rw [det, abs_of_pos (prod_pos (fun i _ => Real.exp_pos (t i)))]
set_option maxHeartbeats 1100000 in
theorem triangular_log_density {n : ℕ} (F : (Fin n → ℝ) → (UpperPair n → ℝ) → ℝ≥0∞) :
    (∫⁻ a in {a : Fin n → ℝ | ∀ i, 0 < a i},
      ENNReal.ofReal (∏ i, a i ^ (n - 1 - i.val)) * ∫⁻ c, F a c) =
    ∫⁻ t : Fin n → ℝ,
      ENNReal.ofReal ((∏ i, Real.exp (t i)) ^ n *
        ∏ i, ∏ j with i < j, Real.exp (t i) / Real.exp (t j)) *
      ∫⁻ u : UpperPair n → ℝ, F (Real.exp ∘ t) (fun p => Real.exp (t p.val.1) * u p) := by
  rw [lintegral_pi_exp]
  apply lintegral_congr
  intro t
  let a := Real.exp ∘ t
  have ha (i) : 0 < a i := Real.exp_pos _
  have hp := prod_pos (s := univ) (fun i _ => pow_pos (ha i) (n - 1 - i.val))
  have hq := prod_pos (s := univ) (fun i _ => ha i)
  rw [triangular_scale ha (F a), ← mul_assoc (ENNReal.ofReal (∏ i, a i ^ (n - 1 - i.val))),
    ← ENNReal.ofReal_mul hp.le, ← mul_assoc]
  rw [show (∏ i, Real.exp (t i)) = ∏ i, a i from rfl, ← ENNReal.ofReal_mul hq.le,
    mul_comm (∏ i, a i), ← sq, triangular_density_identity a (fun i => (ha i).ne')]
  rfl
end Matrices
end
section -- MatrixMeasure
namespace Matrices
open MeasureTheory
set_option maxHeartbeats 1100000 in
noncomputable def matrixVolume (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Measure (Matrix ι κ ℝ) := (volume : Measure (ι → κ → ℝ))
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
set_option maxHeartbeats 1100000 in
instance matrixVolume_isAddHaarMeasure : (matrixVolume ι κ).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure (α := fun _ : ι => κ → ℝ) (fun _ => volume)
set_option maxHeartbeats 1100000 in
theorem matrixVolume_box (s : ι → κ → Set ℝ) :
    matrixVolume ι κ {X | ∀ i j, X i j ∈ s i j} = ∏ i, ∏ j, volume (s i j) := by
  change volume {X : ι → κ → ℝ | ∀ i j, X i j ∈ s i j} = _
  have he : {X : ι → κ → ℝ | ∀ i j, X i j ∈ s i j} =
      Set.univ.pi (fun i => Set.univ.pi (s i)) := by
    ext x
    simp [Set.mem_pi]
  rw [he]
  simp only [volume_pi_pi]
set_option maxHeartbeats 1100000 in
theorem matrixVolume_unit_cube :
    matrixVolume ι κ {X | ∀ i j, X i j ∈ Set.Ico (0 : ℝ) 1} = 1 := by
  simpa [Real.volume_Ico] using matrixVolume_box ι κ (fun _ _ => Set.Ico (0 : ℝ) 1)
end Matrices
end
section -- MatrixQRIntegral
namespace Matrices
open MeasureTheory Matrix Module
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem transpose_volume_preserving (ι : Type*) [Fintype ι] :
    MeasurePreserving (fun A : ι → ι → ℝ => fun i j => A j i) := by
  let T : Module.End ℝ (ι → ι → ℝ) :=
    { toFun := fun A i j => A j i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hh : T.comp T = LinearMap.id := by ext; rfl
  have hd : (LinearMap.det T)^2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hh, LinearMap.det_id]
  have ha : |LinearMap.det T| = 1 := by
    rcases sq_eq_one_iff.mp hd with h|h <;> simp [h]
  have hn : LinearMap.det T ≠ 0 := abs_ne_zero.mp (ha.trans_ne one_ne_zero)
  refine ⟨T.continuous_of_finiteDimensional.measurable, ?_⟩
  change Measure.map T volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn, abs_inv, ha, inv_one,
    ENNReal.ofReal_one, one_smul]
set_option maxHeartbeats 1100000 in
def qrMatrix (x : Fin n → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => x j i
set_option maxHeartbeats 1100000 in
theorem qrMatrix_preserving (n : ℕ) :
    MeasurePreserving (qrMatrix (n := n)) volume (matrixVolume (Fin n) (Fin n)) :=
  (transpose_volume_preserving (Fin n)).comp
    (volume_preserving_pi (α' := fun _ : Fin n => EuclideanSpace ℝ (Fin n))
      (β' := fun _ => Fin n → ℝ) (fun _ => PiLp.volume_preserving_ofLp (Fin n)))
set_option maxHeartbeats 1100000 in
theorem qrMatrix_isometry (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ Q ∈ orthogonalGroup (Fin n) ℝ, ∀ x, qrMatrix (e ∘ x) = Q * qrMatrix x := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  refine ⟨_, b.toMatrix_orthonormalBasis_mem_orthogonal (b.map e), ?_⟩
  intro x
  ext i j
  change e (x j) i = _
  rw [← EuclideanSpace.basisFun_inner]
  conv_lhs => rw [← b.sum_repr (x j)]
  rw [Matrix.mul_apply, map_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, inner_smul_right, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply b ((b.map e) k) i, mul_comm]
  rfl
set_option maxHeartbeats 1100000 in
def unitUpper (u : UpperPair n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (qrEntry (fun _ => 1) u)
set_option maxHeartbeats 1100000 in
theorem qrMatrix_triangular (a : Fin n → ℝ) (u : UpperPair n → ℝ) :
    qrMatrix (qrTriColumns (EuclideanSpace.basisFun (Fin n) ℝ) a
      (fun p => a p.val.1 * u p)) = diagonal a * unitUpper u := by
  ext i j
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let c := fun p : UpperPair n => a p.val.1 * u p
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k => qrEntry a c k j)
  have he : qrTriColumns b a c j = v := b.sum_repr v
  change qrTriColumns b a c j i = _
  rw [he, diagonal_mul]
  change qrEntry a c i j = a i * qrEntry (fun _ => 1) u i j
  unfold qrEntry
  split_ifs <;> simp [c]
set_option maxHeartbeats 1100000 in
theorem matrix_qr_integral {F : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞}
    (hF : Measurable F) (hinv : ∀ Q ∈ orthogonalGroup (Fin n) ℝ, ∀ A, F (Q * A) = F A) :
    (∫⁻ A, F A ∂matrixVolume (Fin n) (Fin n)) = qrSphereMass n *
      ∫⁻ t : Fin n → ℝ, ENNReal.ofReal ((∏ i, Real.exp (t i)) ^ n *
        ∏ i, ∏ j with i < j, Real.exp (t i) / Real.exp (t j)) *
      ∫⁻ u : UpperPair n → ℝ, F (diagonal (Real.exp ∘ t) * unitUpper u) := by
  let G := F ∘ qrMatrix
  have hm : Measurable G := hF.comp (qrMatrix_preserving n).measurable
  have hi : ∀ (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) x,
      G (e ∘ x) = G x := by
    intro e x
    obtain ⟨Q,hQ,h⟩ := qrMatrix_isometry e
    exact (congrArg F (h x)).trans (hinv Q hQ _)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  rw [← (qrMatrix_preserving n).lintegral_comp hF]
  change (∫⁻ x, G x) = _
  rw [qr_triangular_integral b b.orthonormal hd hm hi, qrFlat]
  unfold qrWeight
  rw [triangular_log_density (fun a c => G (qrTriColumns b a c))]
  congr 1
  apply lintegral_congr
  intro t
  congr 1
  apply lintegral_congr
  intro u
  exact congrArg F (qrMatrix_triangular (Real.exp ∘ t) u)
end
end Matrices
end
section -- QRMeasurable
namespace Matrices
open InnerProductSpace Submodule Finset
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
set_option maxHeartbeats 1100000 in
def qrQ (v : Fin n → E) := gramSchmidtNormed ℝ v
set_option maxHeartbeats 1100000 in
def qrR (v : Fin n → E) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ⟪qrQ v i, v j⟫
section
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
set_option maxHeartbeats 1100000 in
theorem measurable_gramSchmidt_col (j : Fin n) :
    Measurable (fun v : Fin n → E => gramSchmidt ℝ v j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    simp only [gramSchmidt_def ℝ _ j, starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq]
    refine (measurable_pi_apply j).sub (Finset.measurable_fun_sum _ fun i hi => ?_)
    have hm := ih i (mem_Iio.mp hi)
    exact ((hm.inner (measurable_pi_apply j)).div (hm.norm.pow_const 2)).smul hm
set_option maxHeartbeats 1100000 in
theorem measurable_qrQ : Measurable (qrQ (E := E) (n := n)) := by
  apply Measurable.of_eval
  intro i
  have hm := measurable_gramSchmidt_col (E := E) i
  simp only [qrQ, gramSchmidtNormed, RCLike.ofReal_real_eq_id, id_eq]
  exact hm.norm.inv.smul hm
set_option maxHeartbeats 1100000 in
theorem measurable_qrR : Measurable (qrR (E := E) (n := n)) := by
  apply Measurable.of_eval_matrix
  intro i j
  exact measurable_qrQ.eval.inner (measurable_pi_apply j)
end
variable (v : Fin n → E)
set_option maxHeartbeats 1100000 in
theorem qrQ_orthonormal (hv : LinearIndependent ℝ v) : Orthonormal ℝ (qrQ v) :=
  gramSchmidtNormed_orthonormal hv
set_option maxHeartbeats 1100000 in
theorem qrR_upper {i j : Fin n} (h : j < i) : qrR v i j = 0 := by
  simp [qrR, qrQ, gramSchmidtNormed, inner_smul_left, gramSchmidt_inv_triangular ℝ v h]
set_option maxHeartbeats 1100000 in
theorem qr_reconstruct (j : Fin n) :
    v j = ‖gramSchmidt ℝ v j‖ • qrQ v j + ∑ i ∈ Iio j, qrR v i j • qrQ v i := by
  have he : ‖gramSchmidt ℝ v j‖ • qrQ v j = gramSchmidt ℝ v j := by
    by_cases h : gramSchmidt ℝ v j = 0
    · simp [h]
    · simp [qrQ, gramSchmidtNormed, smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]
  rw [he]
  refine (gramSchmidt_def'' ℝ v j).trans ?_
  congr 1
  apply sum_congr rfl
  intro i _
  simp [qrR, qrQ, gramSchmidtNormed, real_inner_smul_left, smul_smul, div_eq_mul_inv, pow_two,
    mul_comm, mul_left_comm]
end
end Matrices
end
section -- QREquivariance
namespace Matrices
open InnerProductSpace Submodule Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n m : ℕ}
set_option maxHeartbeats 1100000 in
theorem gramSchmidt_isometry (e : E →ₗᵢ[ℝ] F) (v : Fin n → E) (j : Fin n) :
    gramSchmidt ℝ (e ∘ v) j = e (gramSchmidt ℝ v j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [gramSchmidt_def ℝ _ j, gramSchmidt_def ℝ v j, map_sub, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Function.comp_apply, starProjection_singleton, ih i (mem_Iio.mp hi),
      e.inner_map_map, e.norm_map, map_smul]
set_option maxHeartbeats 1100000 in
theorem qrQ_isometry (e : E →ₗᵢ[ℝ] F) (v : Fin n → E) :
    qrQ (e ∘ v) = e ∘ qrQ v := by
  funext j
  simp [qrQ, gramSchmidtNormed, gramSchmidt_isometry]
set_option maxHeartbeats 1100000 in
theorem qrR_isometry (e : E →ₗᵢ[ℝ] F) (v : Fin n → E) :
    qrR (e ∘ v) = qrR v := by
  ext i j
  simp [qrR, qrQ_isometry]
set_option maxHeartbeats 1100000 in
theorem qrR_left_orthogonal (A : Matrix (Fin m) (Fin n) ℝ)
    {U : Matrix (Fin m) (Fin m) ℝ} (hU : Uᵀ * U = 1) :
    qrR (fun j => WithLp.toLp 2 ((U * A).col j)) =
      qrR (fun j => WithLp.toLp 2 (A.col j)) := by
  have he : ∀ x y, ⟪U.toEuclideanLin x, U.toEuclideanLin y⟫ = ⟪x, y⟫ := by
    intro x y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (U *ᵥ y.ofLp) ⬝ᵥ (U *ᵥ x.ofLp) = y.ofLp ⬝ᵥ x.ofLp
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hU, one_mulVec]
  exact qrR_isometry (U.toEuclideanLin.isometryOfInner he) (fun j => WithLp.toLp 2 (A.col j))
end
end Matrices
end
section -- QRUniqueness
namespace Matrices
open InnerProductSpace Submodule Finset
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {q v : Fin n → E} {R : Matrix (Fin n) (Fin n) ℝ}
    (hq : Orthonormal ℝ q) (hR : R.IsUpperTriangular) (hp : ∀ i, 0 < R i i)
    (hv : ∀ j, v j = ∑ i, R i j • q i)
set_option maxHeartbeats 1100000 in
include hq hv in
theorem qr_column_inner (i j : Fin n) : ⟪q i, v j⟫ = R i j := by
  rw [hv j, inner_sum]
  simp [real_inner_smul_right, orthonormal_iff_ite.mp hq]
set_option maxHeartbeats 1100000 in
include hR hv in
theorem qr_column_prefix (j : Fin n) :
    v j = R j j • q j + ∑ i ∈ Iio j, R i j • q i := by
  rw [hv j, ← sum_insert (f := fun i => R i j • q i) (show j ∉ Iio j by simp)]
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  simp only [mem_insert, mem_Iio, not_or] at hi
  have hl : j < i := lt_of_le_of_ne (le_of_not_gt hi.2) (Ne.symm hi.1)
  rw [hR hl, zero_smul]
include hq hR hp hv
set_option maxHeartbeats 1100000 in
theorem qrQ_eq_of_upper : qrQ v = q := by
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have he := qr_reconstruct v j
    have hs : (∑ i ∈ Iio j, qrR v i j • qrQ v i) = ∑ i ∈ Iio j, R i j • q i := by
      apply sum_congr rfl
      intro i hi
      simp only [qrR, Matrix.of_apply, ih i (mem_Iio.mp hi), qr_column_inner hq hv]
    rw [hs] at he
    have hg : gramSchmidt ℝ v j = R j j • q j := by
      have hnorm : ‖gramSchmidt ℝ v j‖ • qrQ v j = gramSchmidt ℝ v j := by
        by_cases h : gramSchmidt ℝ v j = 0
        · simp [h]
        · simp [qrQ, gramSchmidtNormed, smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]
      rw [hnorm] at he
      exact add_right_cancel (he.symm.trans (qr_column_prefix hR hv j))
    simp [qrQ, gramSchmidtNormed, hg, norm_smul, hq.1 j, abs_of_pos (hp j),
      inv_smul_smul₀ (hp j).ne']
set_option maxHeartbeats 1100000 in
theorem qrR_eq_of_upper : qrR v = R := by
  ext i j
  exact (show ⟪qrQ v i, v j⟫ = R i j by rw [qrQ_eq_of_upper hq hR hp hv, qr_column_inner hq hv])
end Matrices
end
section -- ConjugateOrthogonal
namespace Matrices
open Matrix
open scoped ENNReal
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 1100000 in
theorem conjugate_frob_left_orthogonal (h M : Matrix ι ι ℝ)
    {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) :
    frob ((U*h)*M*(U*h)⁻¹) = frob (h*M*h⁻¹) := by
  rw [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hU]
  convert frob_orthogonal_conj (h*M*h⁻¹) hU using 1;
    simp only [Matrix.mul_assoc]
end Matrices
end
section -- BlockRecursion
open Finset
namespace Matrices
variable {K : Type*} [Ring K] {r : ℕ} {m : Fin r → ℕ}
    {U M N : ∀ i j, Matrix (Fin (m i)) (Fin (m j)) K}
end Matrices
end
section -- BlockTriangular
namespace Matrices
set_option maxHeartbeats 1100000 in
abbrev BlockMat {r : ℕ} (m : Fin r → ℕ) (K : Type*) :=
  ∀ i j, Matrix (Fin (m i)) (Fin (m j)) K
set_option maxHeartbeats 1100000 in
abbrev BlockIndex {r : ℕ} (m : Fin r → ℕ) := Σ i, Fin (m i)
variable {r : ℕ} {m : Fin r → ℕ} {K : Type*} [CommRing K]
set_option maxHeartbeats 1100000 in
def unpackBlock (A : Matrix (BlockIndex m) (BlockIndex m) K) : BlockMat m K :=
  fun i j => Matrix.of fun a b => A ⟨i,a⟩ ⟨j,b⟩
variable {U M : BlockMat m K}
end Matrices
end
section -- SeparationDependence
namespace Matrices
open Finset
variable {K : Type*} [Ring K] {r : ℕ} {m : Fin r → ℕ}
set_option maxHeartbeats 1100000 in
abbrev BlockFamily (m : Fin r → ℕ) (K : Type*) :=
  ∀ i j, Matrix (Fin (m i)) (Fin (m j)) K
set_option maxHeartbeats 1100000 in
def blockShift (U M N : BlockFamily m K) (i j : Fin r) :=
  ∑ k ∈ Ioo i j, (U i k * M k j - N i k * U k j)
set_option maxHeartbeats 1100000 in
structure BlockRecurs (U M N : BlockFamily m K) : Prop where
  diag : ∀ i, N i i = M i i
  upper : ∀ i j, i < j →
    N i j = M i j + U i j * M j j - M i i * U i j + blockShift U M N i j
variable {U M N U' M' N' : BlockFamily m K}
set_option maxHeartbeats 1100000 in
def AgreeBelow (U M U' M' : BlockFamily m K) (d : ℕ) : Prop :=
  ∀ i j : Fin r, i ≤ j → j.val - i.val < d → U i j = U' i j ∧ M i j = M' i j
set_option maxHeartbeats 1100000 in
theorem BlockRecurs.congr (h : BlockRecurs U M N) (h' : BlockRecurs U' M' N')
    {d : ℕ} (he : AgreeBelow U M U' M' d) (i j : Fin r) (hij : i ≤ j)
    (hd : j.val - i.val < d) : N i j = N' i j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases hij.eq_or_lt with heq | hij
    · subst j
      rw [h.diag, h'.diag, (he _ _ le_rfl hd).2]
    rw [h.upper i j hij, h'.upper i j hij, (he i j hij.le hd).1, (he i j hij.le hd).2,
      (he i i le_rfl (by omega)).2, (he j j le_rfl (by omega)).2]
    congr 1
    apply sum_congr rfl
    intro k hk
    obtain ⟨hik,hkj⟩ := mem_Ioo.mp hk
    rw [(he i k hik.le (by omega)).1, (he k j hkj.le (by omega)).2,
      ih k hkj hik.le (by omega), (he k j hkj.le (by omega)).1]
end Matrices
end
section -- Sylvester
namespace Matrices
open Polynomial
variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
set_option maxHeartbeats 1100000 in
theorem intertwine_aeval {B : Matrix ι ι K} {C : Matrix κ κ K} {X : Matrix ι κ K}
    (h : X * C = B * X) (p : K[X]) :
    X * aeval C p = aeval B p * X := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  | monomial n c =>
    have hn : X * C ^ n = B ^ n * X := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc, pow_succ]
    simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, hn]
set_option maxHeartbeats 1100000 in
def sylvester (B : Matrix ι ι K) (C : Matrix κ κ K) :
    Matrix ι κ K →ₗ[K] Matrix ι κ K where
  toFun X := X * C - B * X
  map_add' X Y := by simp only [Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' c X := by simp [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
set_option maxHeartbeats 1100000 in
theorem sylvester_injective {B : Matrix ι ι K} {C : Matrix κ κ K}
    (h : IsCoprime B.charpoly C.charpoly) : Function.Injective (sylvester B C) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro X hx
  have he : X * C = B * X := sub_eq_zero.mp hx
  obtain ⟨p, q, hpq⟩ := h
  have hB := congrArg (aeval B) hpq
  rw [map_add, map_mul, map_mul, Matrix.aeval_self_charpoly, mul_zero, zero_add, map_one] at hB
  have hC := intertwine_aeval he C.charpoly
  rw [Matrix.aeval_self_charpoly, Matrix.mul_zero] at hC
  calc
    X = (1 : Matrix ι ι K) * X := (Matrix.one_mul X).symm
    _ = 0 := by rw [← hB, Matrix.mul_assoc, ← hC, Matrix.mul_zero]
set_option maxHeartbeats 1100000 in
theorem sylvester_bijective {B : Matrix ι ι K} {C : Matrix κ κ K}
    (h : IsCoprime B.charpoly C.charpoly) : Function.Bijective (sylvester B C) :=
  ⟨sylvester_injective h, LinearMap.injective_iff_surjective.mp (sylvester_injective h)⟩
end Matrices
end
section -- IntegralBlock
namespace Matrices
open Matrix
variable {ι κ : Type*}
set_option maxHeartbeats 1100000 in
def integralBlock (ι κ : Type*) : AddSubgroup (Matrix ι κ ℝ) where
  carrier := {A | ∀ i j, ∃ z : ℤ, (z : ℝ) = A i j}
  zero_mem' := fun _ _ => ⟨0, by simp⟩
  add_mem' := by
    intro A B ha hb i j
    obtain ⟨a,ha⟩ := ha i j
    obtain ⟨b,hb⟩ := hb i j
    exact ⟨a+b, by simp [ha,hb]⟩
  neg_mem' := by
    intro A ha i j
    obtain ⟨a,ha⟩ := ha i j
    exact ⟨-a, by simp [ha]⟩
set_option maxHeartbeats 1100000 in
theorem integralBlock_mul {τ : Type*} [Fintype κ]
    {A : Matrix ι κ ℝ} {B : Matrix κ τ ℝ}
    (ha : A ∈ integralBlock ι κ) (hb : B ∈ integralBlock κ τ) :
    A * B ∈ integralBlock ι τ := by
  intro i j
  choose a he using fun k => ha i k
  choose b hf using fun k => hb k j
  exact ⟨∑ k, a k * b k, by simp [Matrix.mul_apply, he, hf]⟩
set_option maxHeartbeats 1100000 in
theorem sylvester_integral [Fintype ι] [Fintype κ]
    {B : Matrix ι ι ℝ} {C : Matrix κ κ ℝ}
    (hb : B ∈ integralBlock ι ι) (hc : C ∈ integralBlock κ κ)
    (X : Matrix ι κ ℝ) (hx : X ∈ integralBlock ι κ) :
    sylvester B C X ∈ integralBlock ι κ :=
  (integralBlock ι κ).sub_mem (integralBlock_mul hx hc) (integralBlock_mul hb hx)
end Matrices
end
section -- IntegralEquiv
namespace Matrices
set_option maxHeartbeats 1100000 in
noncomputable def integralBlockEquiv (ι κ : Type*) : Matrix ι κ ℤ ≃ integralBlock ι κ where
  toFun X := ⟨X.map (Int.cast : ℤ → ℝ), fun i j => ⟨X i j, rfl⟩⟩
  invFun A := Matrix.of fun i j => (A.property i j).choose
  left_inv X := by
    ext i j
    apply Int.cast_injective (α := ℝ)
    exact (show ∃ z : ℤ, (z : ℝ) = (X i j : ℝ) from ⟨X i j, rfl⟩).choose_spec
  right_inv A := by
    apply Subtype.ext
    ext i j
    exact (A.property i j).choose_spec
variable {ι κ : Type*}
set_option maxHeartbeats 1100000 in
instance integralBlock_countable [Finite ι] [Finite κ] : Countable (integralBlock ι κ) := by
  let _ : Countable (Matrix ι κ ℤ) := inferInstanceAs (Countable (ι → κ → ℤ))
  exact (integralBlockEquiv ι κ).surjective.countable
set_option maxHeartbeats 1100000 in
theorem tsum_integralBlock {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (f : Matrix ι κ ℝ → α) :
    (∑' A : integralBlock ι κ, f A.val) = ∑' X : Matrix ι κ ℤ, f (X.map (Int.cast : ℤ → ℝ)) :=
  ((integralBlockEquiv ι κ).tsum_eq (fun A => f A.val)).symm
end Matrices
end
section -- MatrixKernel
namespace Matrices
open scoped ENNReal
variable {ι κ τ Ω : Type*} [MeasurableSpace Ω]
set_option maxHeartbeats 1100000 in
theorem measurable_rect_mul [Fintype κ] {A : Ω → Matrix ι κ ℝ} {D : Ω → Matrix κ τ ℝ}
    (hA : Measurable A) (hD : Measurable D) :
    Measurable (fun x => A x * D x) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (hA.eval_matrix).mul (hD.eval_matrix)
variable [Fintype ι] [Fintype κ] (R B : Matrix ι ι ℝ) (C S : Matrix κ κ ℝ)
    {K : Set (Matrix ι κ ℝ)}
end Matrices
end
section -- BlockMeasurable
namespace Matrices
variable {r : ℕ} {m : Fin r → ℕ} {Ω : Type*} [MeasurableSpace Ω]
set_option maxHeartbeats 1100000 in
theorem measurable_matrix_inverse {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (fun A : Matrix ι ι ℝ => A⁻¹) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact continuous_id.matrix_det.measurable.inv.mul
    (continuous_id.matrix_adjugate.measurable.eval_matrix)
variable {U M N : Ω → BlockMat m ℝ}
end Matrices
end
section -- TransportVolume
namespace Matrices
open MeasureTheory
open scoped Matrix.Norms.Elementwise
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
set_option maxHeartbeats 1100000 in
theorem matrix_transport_preimage (μ : Measure (Matrix ι κ ℝ)) [hμ : Measure.IsAddHaarMeasure μ]
    {R : Matrix ι ι ℝ} {S : Matrix κ κ ℝ} (hR : R.det ≠ 0) (hS : S.det ≠ 0)
    (s : Set (Matrix ι κ ℝ)) :
    μ (matrix_transport R S ⁻¹' s) =
      ENNReal.ofReal ((|R.det| ^ Fintype.card κ * |S.det| ^ Fintype.card ι)⁻¹) * μ s := by
  let hb : BorelSpace (Matrix ι κ ℝ) := inferInstanceAs (BorelSpace (ι → κ → ℝ))
  have hd : LinearMap.det (matrix_transport R S) ≠ 0 := by
    rw [matrix_transport_det]
    exact mul_ne_zero (pow_ne_zero _ hR) (pow_ne_zero _ hS)
  rw [@Measure.addHaar_preimage_linearMap _ _ _ _ hb _ μ hμ _ hd s, abs_inv, matrix_transport_abs_det]
end Matrices
end
section -- FrobVolume
namespace Matrices
open MeasureTheory
open scoped Matrix.Norms.Elementwise ENNReal
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
set_option maxHeartbeats 1100000 in
theorem frob_smul (A : Matrix ι κ ℝ) (r : ℝ) :
    frob (r • A) = |r| * frob A := by
  unfold frob
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
set_option maxHeartbeats 1100000 in
theorem measurable_frob_ball (ι κ : Type*) [Fintype ι] [Fintype κ] (R : ℝ) :
    MeasurableSet {A : Matrix ι κ ℝ | frob A ≤ R} := by
  apply measurableSet_le _ measurable_const
  unfold frob
  apply Real.continuous_sqrt.measurable.comp
  apply Finset.measurable_fun_sum
  intro i _
  apply Finset.measurable_fun_sum
  intro j _
  exact Matrix.measurable_apply.pow_const 2
set_option maxHeartbeats 1100000 in
private theorem scale_preimage {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] {L : ℝ} (hL : 0 < L) (K : Set V) :
    μ ((fun X => L⁻¹ • X) ⁻¹' K) = ENNReal.ofReal L ^ Module.finrank ℝ V * μ K := by
  rw [Measure.addHaar_preimage_smul μ (inv_ne_zero hL.ne'), inv_pow, inv_inv,
    abs_of_pos (pow_pos hL _), ENNReal.ofReal_pow hL.le]
set_option maxHeartbeats 1100000 in
theorem frob_volume (ι κ : Type*) [Fintype ι] [Fintype κ] {L : ℝ} (hL : 0 < L) :
    matrixVolume ι κ {X | frob X ≤ L} =
    ENNReal.ofReal L ^ (Fintype.card ι * Fintype.card κ) *
      matrixVolume ι κ {X | frob X ≤ 1} := by
  have he : {X : Matrix ι κ ℝ | frob X ≤ L} =
      (fun X => L⁻¹ • X) ⁻¹' {X | frob X ≤ 1} := by
    ext X
    simp [frob_smul, abs_of_pos hL, inv_mul_le_iff₀ hL]
  let hB : BorelSpace (Matrix ι κ ℝ) := inferInstanceAs (BorelSpace (ι → κ → ℝ))
  rw [he, @scale_preimage (Matrix ι κ ℝ) _ _ _ _ hB (matrixVolume ι κ)
    (matrixVolume_isAddHaarMeasure ι κ) L hL, Module.finrank_matrix,
    Module.finrank_self, mul_one]
end Matrices
end
section -- ConjugateCount
namespace Matrices
open Matrix
open scoped ENNReal
variable {ι K : Type*} [Fintype ι] [DecidableEq ι]
    (M : K → Matrix ι ι ℝ) (L : ℝ)
set_option maxHeartbeats 1100000 in
noncomputable def conjugateCount (h : Matrix ι ι ℝ) : ℝ≥0∞ :=
  ∑' k, {X : Matrix ι ι ℝ | frob X ≤ L}.indicator
    (fun _ => (1 : ℝ≥0∞)) (h * M k * h⁻¹)
set_option maxHeartbeats 1100000 in
theorem measurable_conjugateCount [Countable K] : Measurable (conjugateCount M L) := by
  unfold conjugateCount
  apply Measurable.tsum
  intro k
  exact (measurable_const.indicator (measurable_frob_ball ι ι L)).comp
    (measurable_rect_mul (measurable_rect_mul measurable_id measurable_const)
      measurable_matrix_inverse)
set_option maxHeartbeats 1100000 in
theorem conjugateCount_left_orthogonal (h : Matrix ι ι ℝ)
    {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) :
    conjugateCount M L (U * h) = conjugateCount M L h := by
  apply tsum_congr
  intro k
  simp only [Set.indicator, Set.mem_ofPred, conjugate_frob_left_orthogonal h (M k) hU]
end Matrices
end
section -- QRDomain
namespace Matrices
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
variable {n : ℕ} {K : Type*}
set_option maxHeartbeats 1100000 in
def qrUpper (A : Matrix (Fin n) (Fin n) ℝ) :=
  qrR (fun j => WithLp.toLp 2 (A.col j))
set_option maxHeartbeats 1100000 in
theorem measurable_qrUpper : Measurable (qrUpper (n := n)) := by
  refine measurable_qrR.comp (Measurable.of_eval fun j => ?_)
  exact ((PiLp.volume_preserving_toLp (Fin n)).measurable).comp
    (Measurable.of_eval fun i => (measurable_pi_apply j).comp (measurable_pi_apply i))
set_option maxHeartbeats 1100000 in
theorem qrUpper_left_orthogonal (A : Matrix (Fin n) (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) :
    qrUpper (U * A) = qrUpper A := qrR_left_orthogonal A hU
set_option maxHeartbeats 1100000 in
theorem qrUpper_eq {A : Matrix (Fin n) (Fin n) ℝ}
    (hu : A.IsUpperTriangular) (hp : ∀ i, 0 < A i i) : qrUpper A = A := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  apply qrR_eq_of_upper b.orthonormal hu hp
  intro j
  exact (b.sum_repr (WithLp.toLp 2 (A.col j))).symm
set_option maxHeartbeats 1100000 in
theorem qrUpper_triangular (t : Fin n → ℝ) (u : UpperPair n → ℝ) :
    qrUpper (diagonal (Real.exp ∘ t) * unitUpper u) = diagonal (Real.exp ∘ t) * unitUpper u := by
  apply qrUpper_eq
  · intro i j h
    change j < i at h
    simp [diagonal_mul, unitUpper, qrEntry, not_lt.mpr h.le, h.ne']
  · intro i
    simp [diagonal_mul, unitUpper, qrEntry, Real.exp_pos]
variable (S : Set (Matrix (Fin n) (Fin n) ℝ)) (M : K → Matrix (Fin n) (Fin n) ℝ) (L : ℝ)
end
end Matrices
end
section -- FlagPrefixBasis
namespace Matrices
open Matrix Module Submodule InnerProductSpace MeasureTheory
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
def integralColumns (γ : GL (Fin n) ℤ) : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (unimodularRealBasis γ).map (euclideanCoordinates n).symm.toLinearEquiv
set_option maxHeartbeats 1100000 in
theorem integralColumns_apply (γ : GL (Fin n) ℤ) (i : Fin n) :
    integralColumns γ i = WithLp.toLp 2 ((integralGLMap _ γ).val.col i) := by
  ext j
  exact unimodularRealBasis_apply γ i j
set_option maxHeartbeats 1100000 in
theorem integralColumns_full (γ : GL (Fin n) ℤ) :
    span ℤ (Set.range (integralColumns γ)) = euclideanIntegerLattice n := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply mem_realIntegerLattice.mpr
    refine ⟨γ.val.col i,?_⟩
    funext j
    rw [castRealVec_apply,integralColumns_apply]
    rfl
  · intro x hx
    obtain ⟨z,hz⟩ := mem_realIntegerLattice.mp
      (show euclideanCoordinates n x ∈ realIntegerLattice n from hx)
    apply (mem_span_range_iff_exists_fun ℤ).mpr
    refine ⟨(γ⁻¹).val *ᵥ z,?_⟩
    apply (euclideanCoordinates n).injective
    rw [← hz,map_sum]
    funext i
    rw [Finset.sum_apply,castRealVec_apply]
    have he : γ.val *ᵥ ((γ⁻¹).val *ᵥ z) = z := by rw [mulVec_mulVec,Units.mul_inv,one_mulVec]
    conv_rhs => rw [← he]
    rw [mulVec,dotProduct,Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul,mul_comm,integralColumns_apply,map_zsmul,Pi.smul_apply,zsmul_eq_mul]
    rfl
set_option maxHeartbeats 1100000 in
theorem integralColumns_prefix (γ : GL (Fin n) ℤ) (s : Set (Fin n))
    (W : Submodule ℚ (Fin n → ℚ))
    (h : span ℚ ((fun j k => (γ k j : ℚ)) '' s) = W) :
    span ℝ (integralColumns γ '' s) = euclideanSpan W := by
  rw [← h,euclideanSpan,realSpan_unimodular]
  let e := (euclideanCoordinates n).symm.toLinearEquiv
  have he : ⇑(integralColumns γ) = e.toLinearMap ∘ unimodularRealBasis γ := by
    funext i
    exact Basis.map_apply _ _ _
  rw [he,Set.image_comp,← Submodule.map_span]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change euclideanCoordinates n ((euclideanCoordinates n).symm y) ∈ span ℝ (unimodularRealBasis γ '' s)
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  · intro hx
    exact ⟨euclideanCoordinates n x,hx,(euclideanCoordinates n).symm_apply_apply _⟩
set_option maxHeartbeats 1100000 in
theorem int_prefix_span {E : Type} [AddCommGroup E] [Module ℝ E]
    (b : Basis (Fin n) ℝ E) (s : Set (Fin n)) :
    span ℤ (b '' s) = span ℤ (Set.range b) ⊓ (span ℝ (b '' s)).restrictScalars ℤ := by
  refine le_antisymm (le_inf (span_mono (Set.image_subset_range _ _)) (span_le_restrictScalars ℤ ℝ _)) ?_
  intro x hx
  have hi := (Basis.mem_span_iff_repr_mem ℤ b x).mp hx.1
  have hs := b.repr_support_subset_of_mem_span s hx.2
  rw [← b.linearCombination_repr x,Finsupp.linearCombination_apply]
  apply sum_mem
  intro i h
  obtain ⟨z,hz⟩ := hi i
  change b.repr x i • b i ∈ _
  rw [← hz,algebraMap_smul]
  exact smul_mem _ _ (subset_span (Set.mem_image_of_mem b (hs h)))
end
end Matrices
end
section -- FlagVariables
namespace Matrices
variable {r : ℕ}
set_option maxHeartbeats 1100000 in
abbrev FlagBlock (m : Fin r → ℕ) (a : UpperPair r) :=
  Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) ℝ ×
  Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) ℤ
set_option maxHeartbeats 1100000 in
abbrev FlagVariables (m : Fin r → ℕ) := ∀ a : UpperPair r, FlagBlock m a
variable {m : Fin r → ℕ} (B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ)
    (x : FlagVariables m)
end Matrices
end
section -- FlagOrderIndex
namespace Matrices
noncomputable section
variable {r : ℕ} (m : Fin r → ℕ)
set_option maxHeartbeats 1100000 in
def orderedBlockIndex : BlockIndex m ≃ Fin (∑ i, m i) :=
  toLex.trans (Fintype.orderIsoFinOfCardEq (Lex (BlockIndex m)) (by
    rw [← Fintype.card_congr (toLex : BlockIndex m ≃ Lex (BlockIndex m))]
    simp [BlockIndex, Fintype.card_sigma])).symm.toEquiv
set_option maxHeartbeats 1100000 in
theorem orderedBlockIndex_lt (x y : BlockIndex m) :
    orderedBlockIndex m x < orderedBlockIndex m y ↔
      Sigma.Lex (· < ·) (fun _ => (· < ·)) x y := by
  unfold orderedBlockIndex
  simp only [Equiv.trans_apply, OrderIso.coe_toEquiv, OrderIso.lt_iff_lt]
  rfl
set_option maxHeartbeats 1100000 in
theorem orderedBlockIndex_between {i j : Fin r} (h : i < j) (a : Fin (m i)) (b : Fin (m j)) :
    orderedBlockIndex m ⟨i,a⟩ < orderedBlockIndex m ⟨j,b⟩ :=
  (orderedBlockIndex_lt m _ _).mpr (.left _ _ h)
end
end Matrices
end
section -- UnitShearMeasure
namespace Matrices
open MeasureTheory Matrix
open scoped ENNReal
variable {k l : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
set_option maxHeartbeats 1100000 in
theorem unit_shear_det (hdiag : ∀ i, U i i = 1) (hlower : ∀ i j, j < i → U i j = 0) :
    U.det = 1 := by
  have ht : U.IsUpperTriangular := fun {i j} h => hlower i j h
  rw [Matrix.det_of_isUpperTriangular ht]
  simp [hdiag]
set_option maxHeartbeats 1100000 in
theorem unit_shear_preserving (l : ℕ) (hdiag : ∀ i, U i i = 1)
    (hlower : ∀ i j, j < i → U i j = 0) :
    MeasurePreserving (fun X => U * X) (matrixVolume (Fin k) (Fin l))
      (matrixVolume (Fin k) (Fin l)) := by
  have hd := unit_shear_det hdiag hlower
  have hm : Measurable (fun X : Matrix (Fin k) (Fin l) ℝ => U * X) :=
    measurable_rect_mul measurable_const measurable_id
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  simpa only [Set.preimage, matrix_transport_apply, Matrix.mul_one, hd, det_one, abs_one, one_pow, one_mul,
    inv_one, ENNReal.ofReal_one] using matrix_transport_preimage (matrixVolume (Fin k) (Fin l))
      (R := U) (S := 1) (by rw [hd]; exact one_ne_zero) (by simp) s
set_option maxHeartbeats 1100000 in
open scoped Matrix.Norms.Elementwise in
theorem lintegral_unit_shear (hdiag : ∀ i, U i i = 1) (hlower : ∀ i j, j < i → U i j = 0)
    (F : Matrix (Fin k) (Fin l) ℝ → ℝ≥0∞) :
    (∫⁻ X, F (U * X) ∂matrixVolume (Fin k) (Fin l)) =
      ∫⁻ X, F X ∂matrixVolume (Fin k) (Fin l) := by
  let T := matrix_transport U (1 : Matrix (Fin l) (Fin l) ℝ)
  have hd : LinearMap.det T ≠ 0 := by
    simp [T, matrix_transport_det, unit_shear_det hdiag hlower]
  have he : MeasurableEmbedding (fun X : Matrix (Fin k) (Fin l) ℝ => U * X) := by
    have ht : MeasurableEmbedding T :=
      (T.equivOfDetNeZero hd).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [show (fun X : Matrix (Fin k) (Fin l) ℝ => U * X) = T by ext; simp [T]]
    exact ht
  exact (unit_shear_preserving l hdiag hlower).lintegral_comp_emb he F
set_option maxHeartbeats 1100000 in
theorem lintegral_unitUpper_mul (u : UpperPair k → ℝ)
    (F : Matrix (Fin k) (Fin l) ℝ → ℝ≥0∞) :
    (∫⁻ X, F (unitUpper u * X) ∂matrixVolume (Fin k) (Fin l)) =
      ∫⁻ X, F X ∂matrixVolume (Fin k) (Fin l) := by
  apply lintegral_unit_shear
  · intro i
    simp [unitUpper,qrEntry]
  · intro i j h
    simp [unitUpper,qrEntry,not_lt.mpr h.le,h.ne']
end Matrices
end
section -- UpperCoordinateSplit
namespace Matrices
open MeasureTheory Matrix Set
open scoped ENNReal
noncomputable section
variable {k l : ℕ}
set_option maxHeartbeats 1100000 in
def upperSplitIndex : UpperPair k ⊕ UpperPair l ⊕ (Fin k × Fin l) ≃ UpperPair (k+l) :=
  Equiv.ofBijective
    (Sum.elim (fun p => ⟨(p.val.1.castAdd l,p.val.2.castAdd l), p.property⟩)
      (Sum.elim (fun p => ⟨(Fin.natAdd k p.val.1,Fin.natAdd k p.val.2), by
        exact Nat.add_lt_add_left p.property k⟩)
        (fun p => ⟨(p.1.castAdd l,Fin.natAdd k p.2), by
          exact Nat.lt_of_lt_of_le p.1.isLt (Nat.le_add_right k _)⟩))) (by
      constructor
      · rintro (⟨⟨i,j⟩,h⟩|⟨⟨i,j⟩,h⟩|⟨i,j⟩) (⟨⟨a,b⟩,g⟩|⟨⟨a,b⟩,g⟩|⟨a,b⟩) he <;>
          simp [Fin.ext_iff] at he ⊢ <;> omega
      · rintro ⟨⟨i,j⟩,h⟩
        change i < j at h
        cases i using Fin.addCases <;> cases j using Fin.addCases
        · exact ⟨.inl ⟨(_,_),h⟩,rfl⟩
        · exact ⟨.inr (.inr (_,_)),rfl⟩
        · simp [Fin.lt_def] at h; omega
        · rename_i i j
          exact ⟨.inr (.inl ⟨(i,j),Nat.lt_of_add_lt_add_left h⟩),rfl⟩)
set_option maxHeartbeats 1100000 in
def uncurryMatrix (X : Matrix (Fin k) (Fin l) ℝ) (p : Fin k × Fin l) := X p.1 p.2
set_option maxHeartbeats 1100000 in
theorem uncurryMatrix_preserving (k l : ℕ) :
    MeasurePreserving uncurryMatrix (matrixVolume (Fin k) (Fin l)) volume := by
  have hm : Measurable (uncurryMatrix (k := k) (l := l)) :=
    Measurable.of_eval fun _ => Matrix.measurable_apply
  refine ⟨hm, Eq.symm ?_⟩
  rw [volume_pi]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : uncurryMatrix ⁻¹' (univ.pi s) =
      {X : Matrix (Fin k) (Fin l) ℝ | ∀ i j, X i j ∈ s (i,j)} := by
    ext X
    simp [Set.mem_pi, uncurryMatrix]
  rw [he, matrixVolume_box (Fin k) (Fin l) (fun i j => s (i,j)), Fintype.prod_prod_type]
set_option maxHeartbeats 1100000 in
def joinUpper (z : (UpperPair k → ℝ) × (UpperPair l → ℝ) × Matrix (Fin k) (Fin l) ℝ) :
    UpperPair (k+l) → ℝ :=
  fun p => Sum.elim z.1 (Sum.elim z.2.1 (uncurryMatrix z.2.2)) (upperSplitIndex.symm p)
set_option maxHeartbeats 1100000 in
theorem joinUpper_apply (x : UpperPair k → ℝ) (y : UpperPair l → ℝ)
    (X : Matrix (Fin k) (Fin l) ℝ) (p : UpperPair k ⊕ UpperPair l ⊕ (Fin k × Fin l)) :
    joinUpper (x,y,X) (upperSplitIndex p) = Sum.elim x (Sum.elim y (uncurryMatrix X)) p := by
  simp [joinUpper]
set_option maxHeartbeats 1100000 in
theorem joinUpper_preserving (k l : ℕ) :
    MeasurePreserving joinUpper
      ((volume : Measure (UpperPair k → ℝ)).prod
        ((volume : Measure (UpperPair l → ℝ)).prod (matrixVolume (Fin k) (Fin l)))) volume := by
  let _ : SigmaFinite (matrixVolume (Fin k) (Fin l)) :=
    inferInstanceAs (SigmaFinite (volume : Measure (Fin k → Fin l → ℝ)))
  have hu := (volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : UpperPair l ⊕ (Fin k × Fin l) => ℝ)).comp
      ((MeasurePreserving.id volume).prod (uncurryMatrix_preserving k l))
  have hv := (volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : UpperPair k ⊕ UpperPair l ⊕ (Fin k × Fin l) => ℝ)).comp
      ((MeasurePreserving.id volume).prod hu)
  exact (volume_preserving_arrowCongr' upperSplitIndex (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)).comp hv
set_option maxHeartbeats 1100000 in
theorem unitUpper_joinUpper (x : UpperPair k → ℝ) (y : UpperPair l → ℝ)
    (X : Matrix (Fin k) (Fin l) ℝ) :
    (unitUpper (joinUpper (x,y,X))).submatrix
      (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)) finSumFinEquiv =
      Matrix.fromBlocks (unitUpper x) X 0 (unitUpper y) := by
  ext (i|i) (j|j)
  · by_cases h : i < j
    · have h' : i.castAdd l < j.castAdd l := h
      change qrEntry (fun _ => 1) (joinUpper (x,y,X)) (i.castAdd l) (j.castAdd l) = qrEntry (fun _ => 1) x i j
      simp only [qrEntry, h, h', dite_true]
      exact joinUpper_apply x y X (.inl ⟨(i,j),h⟩)
    · simp [unitUpper, qrEntry, h, Fin.lt_def, Fin.ext_iff] at *
  · have h : i.castAdd l < Fin.natAdd k j := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k _)
    change qrEntry (fun _ => 1) (joinUpper (x,y,X)) (i.castAdd l) (Fin.natAdd k j) = X i j
    simp only [qrEntry, h, dite_true]
    exact joinUpper_apply x y X (.inr (.inr (i,j)))
  · have h : j.castAdd l < Fin.natAdd k i := Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right k _)
    change qrEntry (fun _ => 1) (joinUpper (x,y,X)) (Fin.natAdd k i) (j.castAdd l) = 0
    simp [qrEntry,not_lt.mpr h.le,h.ne']
  · by_cases h : i < j
    · have h' : Fin.natAdd k i < Fin.natAdd k j := Nat.add_lt_add_left h k
      change qrEntry (fun _ => 1) (joinUpper (x,y,X)) (Fin.natAdd k i) (Fin.natAdd k j) = qrEntry (fun _ => 1) y i j
      simp only [qrEntry, h, h', dite_true]
      exact joinUpper_apply x y X (.inr (.inl ⟨(i,j),h⟩))
    · have h' : ¬Fin.natAdd k i < Fin.natAdd k j := fun ht => h (Nat.lt_of_add_lt_add_left ht)
      change qrEntry (fun _ => 1) (joinUpper (x,y,X)) (Fin.natAdd k i) (Fin.natAdd k j) = qrEntry (fun _ => 1) y i j
      simp [qrEntry,h',h,Fin.ext_iff]
set_option maxHeartbeats 1100000 in
theorem lintegral_joinUpper {F : (UpperPair (k+l) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u, F u) = ∫⁻ x, ∫⁻ y, ∫⁻ X, F (joinUpper (x,y,X)) ∂matrixVolume (Fin k) (Fin l) := by
  let _ : SigmaFinite (matrixVolume (Fin k) (Fin l)) :=
    inferInstanceAs (SigmaFinite (volume : Measure (Fin k → Fin l → ℝ)))
  have hp := joinUpper_preserving k l
  have hm := hF.comp hp.measurable
  rw [← hp.lintegral_comp hF, lintegral_prod (fun z => F (joinUpper z)) hm.aemeasurable]
  apply lintegral_congr
  intro x
  exact lintegral_prod _ (hm.comp measurable_prodMk_left).aemeasurable
set_option maxHeartbeats 1100000 in
theorem lintegral_upper_shear {F : (UpperPair (k+l) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u, F u) = ∫⁻ x, ∫⁻ y, ∫⁻ X, F (joinUpper (x,y,unitUpper x * X))
      ∂matrixVolume (Fin k) (Fin l) := by
  rw [lintegral_joinUpper hF]
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro y
  exact (lintegral_unitUpper_mul x (fun X => F (joinUpper (x,y,X)))).symm
end
end Matrices
end
section -- FlagShift
namespace Matrices
variable {r : ℕ} {m : Fin r → ℕ} (B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ)
    (x : FlagVariables m)
end Matrices
end
section -- DoubleAverage
open MeasureTheory
open scoped ENNReal
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem double_average {E P : Type*} [MeasurableSpace E] [MeasurableSpace P]
    {μ : Measure E} {ν : Measure P} [SFinite μ] [SFinite ν]
    {g : E × P → ℝ≥0∞} {A B : ℝ≥0∞} (hg : Measurable g)
    (hA : ∀ w, (∫⁻ x, g (x, w) ∂μ) = A)
    (hB : ∀ x, (∫⁻ w, g (x, w) ∂ν) = B) :
    ν Set.univ * A = μ Set.univ * B := by
  calc
    _ = ∫⁻ z, g z ∂μ.prod ν := by
      rw [lintegral_prod_symm g hg.aemeasurable]
      simp only [hA, lintegral_const, mul_comm]
    _ = _ := by
      rw [lintegral_prod g hg.aemeasurable]
      simp only [hB, lintegral_const, mul_comm]
end Matrices
end
section -- PeriodicCell
namespace Matrices
open MeasureTheory
open scoped ENNReal Pointwise
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {L : AddSubgroup E} [Countable ↥L] {s : Set E}
set_option maxHeartbeats 1100000 in
theorem periodic_cell_translate (hs : IsAddFundamentalDomain L s μ)
    (f : E → ℝ≥0∞) (hf : ∀ (g : L) (x : E), f ((g : E) + x) = f x) (v : E) :
    (∫⁻ x in s, f (v + x) ∂μ) = ∫⁻ x in s, f x ∂μ := by
  have he := (measurePreserving_vadd v μ).setLIntegral_comp_emb
    (measurableEmbedding_const_vadd v) f s
  rw [Set.image_vadd] at he
  exact he.trans ((hs.vadd_of_comm v).setLIntegral_eq hs f hf)
end Matrices
end
section -- PeriodicPullback
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem periodic_pullback {E P α : Type*} [AddGroup E] [AddGroup P]
    {Γ : AddSubgroup E} {L : AddSubgroup P} (F : E →+ P)
    (hF : ∀ a ∈ Γ, F a ∈ L) (h : P → α)
    (hp : ∀ a ∈ L, ∀ u, h (a + u) = h u) (w : P) :
    ∀ a ∈ Γ, ∀ x, h (F (a + x) + w) = h (F x + w) := by
  intro a ha x
  rw [map_add, add_assoc, hp _ (hF a ha)]
end Matrices
end
section -- Periodize
namespace Matrices
open MeasureTheory
open scoped ENNReal
variable {E : Type*} [AddCommGroup E]
set_option maxHeartbeats 1100000 in
noncomputable def periodize (L : AddSubgroup E) (f : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ∑' a : L, f (a.val + x)
set_option maxHeartbeats 1100000 in
theorem periodize_add (L : AddSubgroup E) (f : E → ℝ≥0∞) (x : E) (a : L) :
    periodize L f (x + a) = periodize L f x := by
  unfold periodize
  rw [← (Equiv.addRight a).tsum_eq (f := fun b : L => f (b.val + x))]
  exact tsum_congr fun b => by simp [add_assoc, add_comm x]
variable [MeasurableSpace E] [MeasurableAdd E] {f : E → ℝ≥0∞}
set_option maxHeartbeats 1100000 in
theorem measurable_periodize (L : AddSubgroup E) [Countable L] (hf : Measurable f) :
    Measurable (periodize L f) := by
  unfold periodize
  exact Measurable.tsum (fun a : L => hf.comp (measurable_const_add a.val))
set_option maxHeartbeats 1100000 in
theorem lintegral_periodize {L : AddSubgroup E} [Countable L]
    {μ : Measure E} [μ.IsAddLeftInvariant] {s : Set E}
    (hs : IsAddFundamentalDomain L s μ) (hf : Measurable f) :
    (∫⁻ x in s, periodize L f x ∂μ) = ∫⁻ x, f x ∂μ := by
  unfold periodize
  rw [hs.lintegral_eq_tsum'' f, lintegral_tsum]
  · rfl
  · intro a
    exact (hf.comp (measurable_const_add a.val)).aemeasurable
end Matrices
end
section -- FiberAverage
open MeasureTheory
open scoped ENNReal
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem fiber_average {E P : Type*} [NormedAddCommGroup E] [NormedAddCommGroup P]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace P] [BorelSpace P]
    [SecondCountableTopology E] [SecondCountableTopology P]
    {μ : Measure E} {ν : Measure P} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    [SFinite μ] [SFinite ν]
    {Γ : AddSubgroup E} {L : AddSubgroup P} [Countable Γ] [Countable L]
    {s : Set E} {t : Set P} (hs : IsAddFundamentalDomain Γ s μ)
    (ht : IsAddFundamentalDomain L t ν) (F : E →+ P) (hF : Measurable F)
    (hsur : Function.Surjective F) (hL : ∀ a ∈ Γ, F a ∈ L)
    {f : P → ℝ≥0∞} (hf : Measurable f) :
    ν t * (∫⁻ x in s, periodize L f (F x) ∂μ) = μ s * ∫⁻ y, f y ∂ν := by
  let g : E × P → ℝ≥0∞ := fun z => periodize L f (F z.1 + z.2)
  have hg : Measurable g := (measurable_periodize L hf).comp
    ((hF.comp measurable_fst).add measurable_snd)
  have hp (a : P) (ha : a ∈ L) (y : P) : periodize L f (a + y) = periodize L f y := by
    rw [add_comm]
    exact periodize_add L f y ⟨a,ha⟩
  have ha (w : P) : (∫⁻ x in s, g (x,w) ∂μ) = ∫⁻ x in s, periodize L f (F x) ∂μ := by
    obtain ⟨v,rfl⟩ := hsur w
    have hh := periodic_pullback F hL _ hp 0
    simp only [add_zero] at hh
    have he := periodic_cell_translate hs (fun x => periodize L f (F x))
      (fun a x => hh a a.property x) v
    simpa only [g, map_add, add_comm (F v)] using he
  have hb (x : E) : (∫⁻ w in t, g (x,w) ∂ν) = ∫⁻ y, f y ∂ν := by
    exact (periodic_cell_translate ht (periodize L f)
      (fun a => hp a a.property) (F x)).trans (lintegral_periodize ht hf)
  simpa only [Measure.restrict_apply_univ] using double_average hg ha hb
end Matrices
end
section -- ShiftAverage
open MeasureTheory
open scoped ENNReal
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem shifted_average {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [μ.IsAddHaarMeasure] [SFinite μ]
    {Γ : AddSubgroup E} [Countable Γ]
    {s : Set E} (hs : IsAddFundamentalDomain Γ s μ) (h0 : μ s ≠ 0) (ht : μ s ≠ ⊤)
    (F : E →+ E) (hF : Measurable F) (hsur : Function.Surjective F)
    (hL : ∀ a ∈ Γ, F a ∈ Γ) {f : E → ℝ≥0∞} (hf : Measurable f) (w : E) :
    (∫⁻ x in s, ∑' a : Γ, f ((a : E) + F x + w) ∂μ) = ∫⁻ y, f y ∂μ := by
  have hw : Measurable (fun x => f (w+x)) := hf.comp (measurable_const.add measurable_id)
  have he := fiber_average hs hs F hF hsur hL hw
  rw [lintegral_add_left_eq_self] at he
  have h := (ENNReal.mul_right_inj h0 ht).mp he
  simpa only [periodize, add_comm w] using h
end Matrices
end
section -- SylvesterAverage
namespace Matrices
open MeasureTheory
open scoped Matrix.Norms.Elementwise ENNReal
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
set_option maxHeartbeats 1100000 in
theorem sylvester_average [Countable (integralBlock ι κ)]
    (μ : Measure (Matrix ι κ ℝ)) [hμ : μ.IsAddHaarMeasure] [hfin : SFinite μ]
    {s : Set (Matrix ι κ ℝ)} (hs : IsAddFundamentalDomain (integralBlock ι κ) s μ)
    (hu : μ s = 1)
    {B R : Matrix ι ι ℝ} {C S : Matrix κ κ ℝ}
    (hb : B ∈ integralBlock ι ι) (hc : C ∈ integralBlock κ κ)
    (hp : IsCoprime B.charpoly C.charpoly)
    (hR : R.det ≠ 0) (hS : S.det ≠ 0)
    (W : Matrix ι κ ℝ) {K : Set (Matrix ι κ ℝ)} (hK : MeasurableSet K) :
    (∫⁻ X in s, ∑' Z : integralBlock ι κ, K.indicator (fun _ => (1 : ℝ≥0∞))
      (R * (Z.val + sylvester B C X + W) * S) ∂μ) =
      ENNReal.ofReal ((|R.det| ^ Fintype.card κ * |S.det| ^ Fintype.card ι)⁻¹) * μ K := by
  let hBorel : BorelSpace (Matrix ι κ ℝ) := inferInstanceAs (BorelSpace (ι → κ → ℝ))
  have hm := (matrix_transport R S).continuous_of_finiteDimensional.measurable
  have hf : Measurable ((matrix_transport R S ⁻¹' K).indicator (1 : Matrix ι κ ℝ → ℝ≥0∞)) :=
    measurable_one.indicator (hK.preimage hm)
  have he := @shifted_average (Matrix ι κ ℝ) _ _ hBorel _ μ hμ hfin _ _ _ hs (by simp [hu]) (by simp [hu])
    (sylvester B C).toAddMonoidHom (sylvester B C).continuous_of_finiteDimensional.measurable
    (sylvester_bijective hp).2 (sylvester_integral hb hc) _ hf W
  rw [lintegral_indicator_one (hK.preimage hm), matrix_transport_preimage μ hR hS] at he
  refine Eq.trans ?_ he
  apply lintegral_congr
  intro X
  apply tsum_congr
  intro Z
  let Y := Z.val + sylvester B C X + W
  change _ = (matrix_transport R S ⁻¹' K).indicator (1 : Matrix ι κ ℝ → ℝ≥0∞) Y
  by_cases h : R * Y * S ∈ K
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show Y ∈ matrix_transport R S ⁻¹' K from h)]
    rfl
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show Y ∉ matrix_transport R S ⁻¹' K from h)]
end Matrices
end
section -- ExactCell
open MeasureTheory
namespace Matrices
variable {E : Type*} [AddCommGroup E]
set_option maxHeartbeats 1100000 in
def ExactCell (Γ : AddSubgroup E) (s : Set E) : Prop :=
  ∀ x : E, ∃! a : Γ, a.val + x ∈ s
set_option maxHeartbeats 1100000 in
theorem exactCell_fundamental [MeasurableSpace E] {Γ : AddSubgroup E} {s : Set E}
    (hs : ExactCell Γ s) (hm : MeasurableSet s) (μ : Measure E) :
    IsAddFundamentalDomain Γ s μ :=
  IsAddFundamentalDomain.mk' hm.nullMeasurableSet hs
end Matrices
end
section -- MatrixCube
namespace Matrices
set_option maxHeartbeats 1100000 in
def matrixCube (ι κ : Type*) : Set (Matrix ι κ ℝ) :=
  {X | ∀ i j, X i j ∈ Set.Ico (0 : ℝ) 1}
set_option maxHeartbeats 1100000 in
theorem matrixCube_exact (ι κ : Type*) :
    ExactCell (integralBlock ι κ) (matrixCube ι κ) := by
  intro X
  let A : Matrix ι κ ℝ := Matrix.of fun i j => ((-⌊X i j⌋ : ℤ) : ℝ)
  have hA : A ∈ integralBlock ι κ := fun i j => ⟨-⌊X i j⌋, rfl⟩
  refine ⟨⟨A, hA⟩, ?_, ?_⟩
  · intro i j
    change ((-⌊X i j⌋ : ℤ) : ℝ) + X i j ∈ Set.Ico (0 : ℝ) 1
    rw [← Int.floor_eq_zero_iff, Int.floor_intCast_add, neg_add_cancel]
  · intro B hB
    apply Subtype.ext
    ext i j
    obtain ⟨z, hz⟩ := B.property i j
    have hc : B.val i j + X i j ∈ Set.Ico (0 : ℝ) 1 := hB i j
    rw [← hz, ← Int.floor_eq_zero_iff, Int.floor_intCast_add] at hc
    exact hz.symm.trans (congrArg (fun a : ℤ => (a : ℝ)) (eq_neg_of_add_eq_zero_left hc))
set_option maxHeartbeats 1100000 in
theorem matrixCube_measurable (ι κ : Type*) [Countable ι] [Countable κ] :
    MeasurableSet (matrixCube ι κ) := by
  have he : matrixCube ι κ = ⋂ i, ⋂ j,
      (fun X : Matrix ι κ ℝ => X i j) ⁻¹' Set.Ico (0 : ℝ) 1 := by
    ext X
    simp [matrixCube]
  rw [he]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    Matrix.measurable_apply measurableSet_Ico
end Matrices
end
section -- CoprimeBlock
namespace Matrices
open MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 1100000 in
theorem coprime_block {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {B R : Matrix ι ι ℝ} {C S : Matrix κ κ ℝ}
    (hb : B ∈ integralBlock ι ι) (hc : C ∈ integralBlock κ κ)
    (hp : IsCoprime B.charpoly C.charpoly)
    (hR : R.det ≠ 0) (hS : S.det ≠ 0)
    (W : Matrix ι κ ℝ) {K : Set (Matrix ι κ ℝ)} (hK : MeasurableSet K) :
    (∫⁻ X in matrixCube ι κ, ∑' Z : Matrix ι κ ℤ, K.indicator (fun _ => (1 : ℝ≥0∞))
      (R * (Z.map (Int.cast : ℤ → ℝ) + (X * C - B * X) + W) * S) ∂matrixVolume ι κ) =
      ENNReal.ofReal ((|R.det| ^ Fintype.card κ * |S.det| ^ Fintype.card ι)⁻¹) *
        matrixVolume ι κ K := by
  have : SFinite (matrixVolume ι κ) := inferInstanceAs (SFinite (volume : Measure (ι → κ → ℝ)))
  have hs := exactCell_fundamental (matrixCube_exact ι κ)
    (matrixCube_measurable ι κ) (matrixVolume ι κ)
  refine Eq.trans ?_ (sylvester_average _ hs (matrixVolume_unit_cube ι κ) hb hc hp hR hS W hK)
  apply lintegral_congr
  intro X
  exact (tsum_integralBlock (fun Z => K.indicator (fun _ => (1 : ℝ≥0∞))
    (R * (Z + sylvester B C X + W) * S))).symm
end Matrices
end
section -- BlockBall
namespace Matrices
open MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 1100000 in
theorem block_ball {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {B R : Matrix ι ι ℝ} {C S : Matrix κ κ ℝ}
    (hb : B ∈ integralBlock ι ι) (hc : C ∈ integralBlock κ κ)
    (hp : IsCoprime B.charpoly C.charpoly)
    (hR : R.det ≠ 0) (hS : S.det ≠ 0)
    (W : Matrix ι κ ℝ) {L : ℝ} (hL : 0 < L) :
    (∫⁻ X in matrixCube ι κ, ∑' Z : Matrix ι κ ℤ,
      {A : Matrix ι κ ℝ | frob A ≤ L}.indicator (fun _ => (1 : ℝ≥0∞))
        (R * (Z.map (Int.cast : ℤ → ℝ) + (X * C - B * X) + W) * S) ∂matrixVolume ι κ) =
      ENNReal.ofReal ((|R.det| ^ Fintype.card κ * |S.det| ^ Fintype.card ι)⁻¹) *
        (ENNReal.ofReal L ^ (Fintype.card ι * Fintype.card κ) *
          matrixVolume ι κ {X | frob X ≤ 1}) := by
  rw [coprime_block hb hc hp hR hS W (measurable_frob_ball ι κ L), frob_volume ι κ hL]
end Matrices
end
section -- FlagSumIntegral
namespace Matrices
open MeasureTheory
open scoped ENNReal
variable {r : ℕ} (m : Fin r → ℕ)
set_option maxHeartbeats 1100000 in
abbrev UpperEntries (K : Type*) (a : UpperPair r) :=
  Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) K
end Matrices
end
section -- FlagCoordinateSplit
namespace Matrices
open MeasureTheory Set Matrix
open scoped ENNReal
noncomputable section
variable {r : ℕ} (m : Fin r → ℕ)
set_option maxHeartbeats 1100000 in
abbrev FlagShears := ∀ a, UpperEntries m ℝ a
end
end Matrices
end
section -- FlagBallUpper
namespace Matrices
open MeasureTheory
open scoped ENNReal
variable {r : ℕ} {m : Fin r → ℕ}
    (B R S : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ) (L : ℝ)
end Matrices
end
section -- GapIntegral
namespace Matrices
open Real MeasureTheory
set_option maxHeartbeats 1100000 in
theorem gap_integral_le {T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b) :
    (∫ v in Set.Icc a b, max T⁻¹ (exp (-v))) ≤ (b - a) * T⁻¹ + exp (-a) := by
  have hc : Continuous (fun _ : ℝ => T⁻¹) := continuous_const
  have he : Continuous (fun v : ℝ => exp (-v)) := continuous_exp.comp continuous_id.neg
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  calc
    _ ≤ ∫ v in a..b, T⁻¹ + exp (-v) := by
      apply intervalIntegral.integral_mono_on hab ((hc.max he).intervalIntegrable a b)
        ((hc.add he).intervalIntegrable a b)
      intro v _
      exact max_le (le_add_of_nonneg_right (exp_pos _).le)
        (le_add_of_nonneg_left (inv_nonneg.mpr hT))
    _ ≤ _ := by
      rw [intervalIntegral.integral_add (hc.intervalIntegrable a b) (he.intervalIntegrable a b),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_comp_neg exp,
        integral_exp]
      exact add_le_add le_rfl (sub_le_self _ (exp_pos _).le)
set_option maxHeartbeats 1100000 in
theorem gap_integral_uniform {T c₁ c₂ : ℝ} (hT : 1 ≤ T) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) :
    (∫ v in Set.Icc (-c₁) (c₂ * log T), max T⁻¹ (exp (-v))) ≤ c₁ + c₂ + exp c₁ := by
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hab := (neg_nonpos.mpr h₁).trans (mul_nonneg h₂ (log_nonneg hT))
  refine (gap_integral_le ht.le hab).trans ?_
  rw [neg_neg, ← div_eq_mul_inv]
  refine add_le_add ((div_le_iff₀ ht).mpr ?_) le_rfl
  linarith [mul_le_mul_of_nonneg_left (log_le_self ht.le) h₂, mul_le_mul_of_nonneg_left hT h₁]
end Matrices
end
section -- GapCube
namespace Matrices
open Real MeasureTheory
set_option maxHeartbeats 1100000 in
theorem gap_box_integral {n : ℕ} (T : ℝ) (s : Fin n → Set ℝ) :
    (∫ v : Fin n → ℝ in Set.univ.pi s, ∏ i, max T⁻¹ (exp (-v i))) =
      ∏ i, ∫ t in s i, max T⁻¹ (exp (-t)) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod
    (fun (_ : Fin n) (t : ℝ) => max T⁻¹ (exp (-t)))
set_option maxHeartbeats 1100000 in
theorem gap_cube_uniform (n : ℕ) {T c₁ c₂ : ℝ} (hT : 1 ≤ T) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) :
    (∫ v : Fin n → ℝ in Set.univ.pi (fun _ => Set.Icc (-c₁) (c₂ * log T)),
        ∏ i, max T⁻¹ (exp (-v i))) ≤ (c₁ + c₂ + exp c₁)^n := by
  rw [gap_box_integral, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le.trans (le_max_right ..))
    (gap_integral_uniform hT h₁ h₂) n
end Matrices
end
section -- LogBox
open Real MeasureTheory
namespace Matrices
noncomputable section
set_option maxHeartbeats 1100000 in
def gapBox (n : ℕ) (T c d : ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun _ => Set.Icc (-c) (d * log T))
set_option maxHeartbeats 1100000 in
def gapWeight {n : ℕ} (T : ℝ) (v : Fin n → ℝ) :=
  ∏ i, max T⁻¹ (exp (-v i))
set_option maxHeartbeats 1100000 in
theorem log_box (k l : ℕ) {T c d A B : ℝ} (hT : 1 ≤ T)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∫ p in (Set.Icc (-A) A ×ˢ Set.Icc (-(B*log T)) (B*log T)) ×ˢ
        (gapBox k T c d ×ˢ gapBox l T c d),
        gapWeight T p.2.1 * gapWeight T p.2.2) ≤
      4*A*B*(c+d+exp c)^(k+l)*log T := by
  have ht := log_nonneg hT
  have h (n : ℕ) : 0 ≤ ∫ v in gapBox n T c d, gapWeight T v :=
    integral_nonneg fun v => Finset.prod_nonneg fun _ _ =>
      (exp_pos _).le.trans (le_max_right ..)
  rw [← show (fun p : (ℝ × ℝ) × (Fin k → ℝ) × (Fin l → ℝ) =>
      1 * (gapWeight T p.2.1 * gapWeight T p.2.2)) =
      (fun p => gapWeight T p.2.1 * gapWeight T p.2.2) by simp]
  simp only [Measure.volume_eq_prod]
  rw [setIntegral_prod_mul (fun _ => (1:ℝ)) (fun p : (Fin k → ℝ) × (Fin l → ℝ) => gapWeight T p.1 * gapWeight T p.2),
    setIntegral_prod_mul (gapWeight T) (gapWeight T)]
  rw [setIntegral_const, Measure.real, Measure.prod_prod, ENNReal.toReal_mul,
    Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith [mul_nonneg hB ht]), smul_eq_mul, mul_one]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (gap_cube_uniform k hT hc hd) (gap_cube_uniform l hT hc hd)
      (h l) (by positivity)) (mul_nonneg (by linarith) (by linarith [mul_nonneg hB ht]))).trans ?_
  rw [pow_add]
  exact le_of_eq (by ring)
end
end Matrices
end
section -- Rescale
namespace Matrices
open Matrix
set_option maxHeartbeats 1100000 in
theorem undo_scale {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (Y : Matrix (Fin n) (Fin n) ℝ) {L : ℝ}
    (h : ∀ i j, |(diagonal a * Y * diagonal (fun k => (a k)⁻¹)) i j| ≤ L)
    (i j : Fin n) : |Y i j| ≤ L * (a j / a i) := by
  specialize h i j
  rw [mul_diagonal, diagonal_mul, abs_mul, abs_mul, abs_of_pos (ha i), abs_inv,
    abs_of_pos (ha j)] at h
  have hi := ha i
  have hj := ha j
  calc
    _ = a i * |Y i j| * (a j)⁻¹ * (a j / a i) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h (div_pos hj hi).le
end Matrices
end
section -- UnitInverse
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem unit_inverse_bound {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i, U i i = 1) (hlower : ∀ i j, j < i → U i j = 0)
    (habs : ∀ i j, |U i j| ≤ 1) (hinv : U * V = 1) (i j : Fin n) :
    |V i j| ≤ (n + 1 : ℝ)^n := by
  suffices aux : ∀ d : ℕ, ∀ a : Fin n, n ≤ a.val + d →
      |V a j| ≤ (n + 1 : ℝ)^d from aux n i (by omega)
  intro d
  induction d with
  | zero => intro a ha; omega
  | succ d ih =>
    intro a ha
    let s := (Finset.univ : Finset (Fin n)).erase a
    have hterm : ∀ b ∈ s, |U a b * V b j| ≤ (n + 1 : ℝ)^d := by
      intro b hb
      have hne := (Finset.mem_erase.mp hb).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hlower a b hlt, zero_mul, abs_zero]
        positivity
      · rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (habs a b)).trans (ih b (by omega))
    have hsum : |∑ b ∈ s, U a b * V b j| ≤ (n : ℝ) * (n + 1 : ℝ)^d := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hs : s.card ≤ n := by simpa using Finset.card_le_univ s
      exact_mod_cast hs
    have heq : V a j + ∑ b ∈ s, U a b * V b j = (1 : Matrix (Fin n) (Fin n) ℝ) a j := by
      calc
        _ = (U * V) a j := by
          rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag, one_mul]
        _ = _ := by rw [hinv]
    have hone : |(1 : Matrix (Fin n) (Fin n) ℝ) a j| ≤ 1 := by
      rw [Matrix.one_apply]
      split <;> simp
    rw [eq_sub_of_add_eq heq, pow_succ]
    refine (abs_sub _ _).trans ?_
    have hpow : 1 ≤ (n + 1 : ℝ)^d := one_le_pow₀ (by simp)
    linarith
end Matrices
end
section -- TriangularEntry
namespace Matrices
open Finset
set_option maxHeartbeats 1100000 in
theorem triangular_entry {n : ℕ} (a : Fin n → ℝ)
    {D L M : ℝ} (ha : ∀ i, 0 < a i) (hD : 0 ≤ D) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hgap : ∀ i j, i ≤ j → a i / a j ≤ M)
    {U Y V : Matrix (Fin n) (Fin n) ℝ}
    (hu : U.IsUpperTriangular) (hv : V.IsUpperTriangular)
    (hU : ∀ i j, |U i j| ≤ D) (hV : ∀ i j, |V i j| ≤ D)
    (hY : ∀ p q, |Y p q| ≤ L * (a q / a p)) (i j : Fin n) :
    |(U * Y * V) i j| ≤ (n : ℝ)^2 * D^2 * L * M^2 * (a j / a i) := by
  have hi := ha i
  have hj := ha j
  have hterm (p q : Fin n) :
      |U i p * Y p q * V q j| ≤ D^2 * L * M^2 * (a j / a i) := by
    rcases lt_or_ge p i with hp | hp
    · rw [hu hp, zero_mul, zero_mul, abs_zero]
      positivity
    rcases lt_or_ge j q with hq | hq
    · rw [hv hq, mul_zero, abs_zero]
      positivity
    have hp' := ha p
    have hq' := ha q
    have hratio : a q / a p ≤ M^2 * (a j / a i) := by
      calc
        _ = (a i / a p) * (a q / a j) * (a j / a i) := by field_simp
        _ ≤ _ := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hgap i p hp) (hgap q j hq) (by positivity) hM) (by positivity)
    rw [abs_mul, abs_mul]
    have hy := (hY p q).trans (mul_le_mul_of_nonneg_left hratio hL)
    refine (mul_le_mul (mul_le_mul (hU i p) hy (abs_nonneg _) hD)
      (hV q j) (abs_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  calc
    _ ≤ ∑ _q : Fin n, ∑ _p : Fin n, D^2 * L * M^2 * (a j / a i) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => hterm p q)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
end Matrices
end
section -- MatrixBox
namespace Matrices
set_option maxHeartbeats 1100000 in
private theorem residue_eq_of_bound {a b : ℤ} {r : ℝ} (ha : |(a : ℝ)| ≤ r) (hb : |(b : ℝ)| ≤ r)
    (he : (a : ZMod (⌊2 * r⌋₊ + 1)) = ↑b) : a = b := by
  by_contra hn
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he.symm
  have hl : (↑(⌊2 * r⌋₊ + 1) : ℤ) ≤ |a - b| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hn)) (by
      rcases le_or_gt 0 (a - b) with h | h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_neg h, dvd_neg])
  have hr := (Int.cast_le (R := ℝ)).mpr hl
  rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one, Int.cast_abs, Int.cast_sub] at hr
  apply (Nat.lt_floor_add_one (2 * r)).not_ge
  refine hr.trans ((abs_sub _ _).trans ?_)
  rw [two_mul]
  exact add_le_add ha hb
set_option maxHeartbeats 1100000 in
theorem matrix_box_card {n : ℕ} (s : Finset (Matrix (Fin n) (Fin n) ℤ))
    (R : Fin n → Fin n → ℝ) (hR : ∀ i j, 0 ≤ R i j)
    (hs : ∀ M ∈ s, ∀ i j, |(M i j : ℝ)| ≤ R i j) :
    (s.card : ℝ) ≤ ∏ i, ∏ j, (1 + 2 * R i j) := by
  let F : s → ((i j : Fin n) → ZMod (⌊2 * R i j⌋₊ + 1)) :=
    fun M i j => ↑(M.val i j)
  have hi : Function.Injective F := by
    intro M N he
    apply Subtype.ext
    ext i j
    exact residue_eq_of_bound (hs M.val M.property i j) (hs N.val N.property i j)
      (congrFun (congrFun he i) j)
  have hn := Fintype.card_le_of_injective F hi
  simp only [Fintype.card_coe, Fintype.card_pi, ZMod.card] at hn
  have hr := (Nat.cast_le (α := ℝ)).mpr hn
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one] at hr
  refine hr.trans (Finset.prod_le_prod (fun i _ => Finset.prod_nonneg (fun _ _ =>
    add_nonneg (Nat.cast_nonneg _) zero_le_one)) ?_)
  intro i _
  refine Finset.prod_le_prod (fun _ _ => add_nonneg (Nat.cast_nonneg _) zero_le_one) ?_
  intro j _
  rw [add_comm _ (1 : ℝ)]
  exact add_le_add le_rfl (Nat.floor_le (mul_nonneg zero_le_two (hR i j)))
end Matrices
end
section -- Opposite
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem opposite_entries_scaled {b T M D : ℝ} (hb : 0 < b) (hbM : b ≤ M)
    (hT : 1 ≤ T) (hD : 1 ≤ D) :
    b * (1 + D*T/b) * (1 + D*T*b) ≤
      (M + D) * (1 + D) * T^2 * max (1/T) b := by
  have htp : 0 < T := by linarith
  have hdp : 0 < D := by linarith
  have hmp : 0 < M := hb.trans_le hbM
  have h₁ : b * (1 + D*T/b) ≤ (M + D) * T := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hb.ne', add_mul]
    exact add_le_add_left (hbM.trans (le_mul_of_one_le_right hmp.le hT)) _
  have h₂ : 1 + D*T*b ≤ (1+D)*T*max (1/T) b := by
    rw [add_mul, one_mul, add_mul]
    have h₃ : 1 ≤ T * max (1/T) b := by
      rw [mul_comm T, ← div_le_iff₀ htp]
      exact le_max_left _ _
    exact add_le_add h₃ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  calc
    _ ≤ ((M + D) * T) * ((1+D)*T*max (1/T) b) :=
      mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ = _ := by ring
end Matrices
end
section -- WeightedBox
namespace Matrices
open Finset
set_option maxHeartbeats 1100000 in
theorem weighted_box {n : ℕ} (a : Fin n → ℝ) {T D M : ℝ} (ha : ∀ i, 0 < a i)
    (hM : ∀ i j, i < j → a i / a j ≤ M) (hT : 1 ≤ T) (hD : 1 ≤ D) :
    (∏ i, ∏ j with i < j, a i / a j) * (∏ i, ∏ j, (1+D*T*(a j / a i))) ≤
    (1+D*T)^n * ∏ i, ∏ j with i < j,
      ((M+D)*(1+D)*T^2*max (1/T) (a i / a j)) := by
  rw [pair_product, mul_left_comm]
  have hd : (∏ i, (1+D*T*(a i / a i))) = (1+D*T)^n := by
    simp [div_self (ha _).ne']
  rw [hd]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← prod_mul_distrib]
  apply prod_le_prod
  · intro i _
    apply mul_nonneg
    · exact prod_nonneg fun j _ => div_nonneg (ha i).le (ha j).le
    · exact prod_nonneg fun j _ => by have := ha i; have := ha j; positivity
  intro i _
  rw [← prod_mul_distrib]
  apply prod_le_prod
  · intro j _
    have hi := ha i
    have hj := ha j
    positivity
  intro j hj
  rw [← mul_assoc, ← inv_div (a i) (a j), ← div_eq_mul_inv]
  exact opposite_entries_scaled (div_pos (ha i) (ha j)) (hM i j (mem_filter.mp hj).2) hT hD
end Matrices
end
section -- DiagonalCount
open Finset
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem diagonal_count {n : ℕ} (a : Fin n → ℝ) {T D M : ℝ} (ha : ∀ i, 0 < a i)
    (hM : ∀ i j, i < j → a i / a j ≤ M) (hT : 1 ≤ T) (hD : 1 ≤ D)
    (s : Finset (Matrix (Fin n) (Fin n) ℤ))
    (hs : ∀ B ∈ s, ∀ i j, |(B i j : ℝ)| ≤ D*T*(a j / a i)) :
    (∏ i, ∏ j with i < j, a i / a j) * (s.card : ℝ) ≤
    ((1+2*D)^n * ∏ i : Fin n, ∏ _j with i < _j, ((M+2*D)*(1+2*D))) *
    T^(n^2) * ∏ i, ∏ j with i < j, max (1/T) (a i / a j) := by
  have hc := matrix_box_card s (fun i j => D*T*(a j / a i))
    (fun i j => by have hi := ha i; have hj := ha j; positivity) hs
  simp only [← mul_assoc] at hc
  refine (mul_le_mul_of_nonneg_left hc (prod_nonneg fun i _ =>
    prod_nonneg fun j _ => (div_pos (ha i) (ha j)).le)).trans ?_
  refine (weighted_box a ha hM hT (show 1 ≤ 2*D by linarith)).trans ?_
  have hnn : 0 ≤ ∏ i, ∏ j with i < j,
      ((M+2*D)*(1+2*D)*T^2*max (1/T) (a i / a j)) := by
    refine prod_nonneg fun i _ => prod_nonneg fun j hj => ?_
    have hm := (div_pos (ha i) (ha j)).trans_le (hM i j (mem_filter.mp hj).2)
    have hi := ha i
    have hj' := ha j
    positivity
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (show 1+2*D*T ≤ (1+2*D)*T by linarith) n) hnn).trans ?_
  have he := pair_product (fun _ _ : Fin n => T)
  simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul, ← sq] at he
  rw [he, mul_pow]
  simp only [prod_mul_distrib, prod_const, ← pow_mul]
  exact le_of_eq (by ring)
end Matrices
end
section -- ConjugateBox
namespace Matrices
open Matrix
set_option maxHeartbeats 1100000 in
noncomputable def entryFactor (n : ℕ) (M c : ℝ) :=
  max 1 ((n : ℝ)^2 * ((n+1 : ℝ)^n)^2 * c * M^2)
set_option maxHeartbeats 1100000 in
theorem conjugate_box {n : ℕ} (a : Fin n → ℝ) {M c T : ℝ}
    (ha : ∀ i, 0 < a i) (hM : 0 ≤ M) (hc : 0 ≤ c) (hT : 0 ≤ T)
    (hgap : ∀ i j, i ≤ j → a i / a j ≤ M)
    {U V B : Matrix (Fin n) (Fin n) ℝ}
    (hu : U.IsUpperTriangular) (hv : V.IsUpperTriangular)
    (hd : ∀ i, U i i = 1) (hb : ∀ i j, |U i j| ≤ 1)
    (hUV : U * V = 1) (hVU : V * U = 1)
    (hs : ∀ i j, |(diagonal a * (U * B * V) * diagonal (fun k => (a k)⁻¹)) i j| ≤ c*T)
    (i j : Fin n) : |B i j| ≤ entryFactor n M c * T * (a j / a i) := by
  have hD : 1 ≤ (n + 1 : ℝ)^n := one_le_pow₀ (by simp)
  have he := triangular_entry a ha (zero_le_one.trans hD) (mul_nonneg hc hT) hM
    hgap hv hu (unit_inverse_bound hd (fun _ _ h => hu h) hb hUV)
    (fun p q => (hb p q).trans hD) (undo_scale a ha _ hs) i j
  have hid : V * (U * B * V) * U = B := by
    rw [← Matrix.mul_assoc V, ← Matrix.mul_assoc V, hVU, one_mul, Matrix.mul_assoc, hVU, mul_one]
  rw [hid] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (div_pos (ha j) (ha i)).le)
  rw [← mul_assoc, mul_right_comm _ T]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hT
end Matrices
end
section -- GapProduct
namespace Matrices
open Finset
set_option maxHeartbeats 1100000 in
theorem gap_product_le {n : ℕ} {a : Fin n → ℝ} {M T : ℝ} (hT : 1 ≤ T)
    (hM : 1 ≤ M) (ha : ∀ i, 0 < a i) (hr : ∀ i j, i < j → a i / a j ≤ M) :
    (∏ i, ∏ j with i < j, max T⁻¹ (a i / a j)) ≤
      M ^ (n^2) * ∏ i, ∏ j with j.val = i.val + 1, max T⁻¹ (a i / a j) := by
  let f (i j : Fin n) := max T⁻¹ (a i / a j)
  have hn (i j : Fin n) : 0 ≤ f i j :=
    (div_nonneg (ha i).le (ha j).le).trans (le_max_right ..)
  have hstep (i j : Fin n) :
      (if i < j then f i j else 1) ≤ M * (if j.val = i.val + 1 then f i j else 1) := by
    by_cases h : j.val = i.val + 1
    · have hlt : i < j := by omega
      rw [if_pos h, if_pos hlt]
      exact le_mul_of_one_le_left (hn i j) hM
    rw [if_neg h, mul_one]
    split
    · exact max_le ((inv_le_one_of_one_le₀ hT).trans hM) (hr i j ‹i < j›)
    · exact hM
  have hp (i j : Fin n) : 0 ≤ (if i < j then f i j else 1) := by
    split
    · exact hn i j
    · exact zero_le_one
  have H := prod_le_prod (s := univ)
    (fun i _ => prod_nonneg (s := univ) (fun j _ => hp i j))
    (fun i _ => prod_le_prod (s := univ) (fun j _ => hp i j) (fun j _ => hstep i j))
  simpa only [prod_filter, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    ← pow_mul, sq, f] using H
set_option maxHeartbeats 1100000 in
theorem adjacent_product {n : ℕ} (f : Fin (n+1) → Fin (n+1) → ℝ) :
    (∏ i, ∏ j with j.val = i.val + 1, f i j) = ∏ i : Fin n, f i.castSucc i.succ := by
  rw [Fin.prod_univ_castSucc]
  have hlast : (univ.filter fun j : Fin (n+1) => j.val = (Fin.last n).val + 1) = ∅ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, Fin.val_last]
    omega
  rw [hlast, prod_empty, mul_one]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_eq_single i.succ]
  · intro j hj hne
    exact False.elim (hne (Fin.ext (mem_filter.mp hj).2))
  · simp
set_option maxHeartbeats 1100000 in
theorem gap_product_le_adjacent {n : ℕ} {a : Fin (n+1) → ℝ} {M T : ℝ} (hT : 1 ≤ T)
    (hM : 1 ≤ M) (ha : ∀ i, 0 < a i) (hr : ∀ i j, i < j → a i / a j ≤ M) :
    (∏ i, ∏ j with i < j, max T⁻¹ (a i / a j)) ≤
      M ^ ((n+1)^2) * ∏ i : Fin n, max T⁻¹ (a i.castSucc / a i.succ) := by
  rw [← adjacent_product (fun i j => max T⁻¹ (a i / a j))]
  exact gap_product_le hT hM ha hr
end Matrices
end
section -- BlockEstimate
namespace Matrices
open Matrix
set_option maxHeartbeats 1100000 in
noncomputable def blockConstant (k : ℕ) (M c : ℝ) :=
  let D := entryFactor k M c
  ((1+2*D)^k * ∏ i : Fin k, ∏ _j with i < _j, ((M+2*D)*(1+2*D))) * M^(k^2)
set_option maxHeartbeats 1100000 in
theorem block_estimate {n : ℕ} (a : Fin (n+1) → ℝ) {M c T : ℝ}
    (ha : ∀ i, 0 < a i) (hM : 1 ≤ M) (hc : 0 ≤ c) (hT : 1 ≤ T)
    (hgap : ∀ i j, i ≤ j → a i / a j ≤ M)
    {U V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hu : U.IsUpperTriangular) (hv : V.IsUpperTriangular)
    (hd : ∀ i, U i i = 1) (hb : ∀ i j, |U i j| ≤ 1)
    (hUV : U * V = 1) (hVU : V * U = 1)
    (s : Finset (Matrix (Fin (n+1)) (Fin (n+1)) ℤ))
    (hs : ∀ B ∈ s, ∀ i j, |(diagonal a * (U * B.map (Int.cast : ℤ → ℝ) * V) *
      diagonal (fun k => (a k)⁻¹)) i j| ≤ c*T) :
    (∏ i, ∏ j with i < j, a i / a j) * (s.card : ℝ) ≤
      blockConstant (n+1) M c * T^((n+1)^2) *
      ∏ i : Fin n, max T⁻¹ (a i.castSucc / a i.succ) := by
  have hr (i j) (h : i < j) := hgap i j h.le
  have hD : 1 ≤ entryFactor (n+1) M c := le_max_left _ _
  have hx := diagonal_count a ha hr hT hD s (fun B hB =>
    conjugate_box a ha (zero_le_one.trans hM) hc (zero_le_one.trans hT)
      hgap hu hv hd hb hUV hVU (hs B hB))
  simp only [one_div] at hx
  refine hx.trans ((mul_le_mul_of_nonneg_left (gap_product_le_adjacent hT hM ha hr)
    (by positivity)).trans ?_)
  unfold blockConstant
  exact le_of_eq (by dsimp; ring)
end Matrices
end
section -- GapCoordinates
namespace Matrices
noncomputable section
set_option maxHeartbeats 1100000 in
def gapLinear (n : ℕ) : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ × (Fin n → ℝ) where
  toFun x := (∑ i, x i, fun i => x i.succ - x i.castSucc)
  map_add' x y := by
    apply Prod.ext
    · change (∑ i, (x i + y i)) = (∑ i, x i) + ∑ i, y i
      rw [Finset.sum_add_distrib]
    · funext i
      exact add_sub_add_comm _ _ _ _
  map_smul' c x := by
    apply Prod.ext
    · change (∑ i, c • x i) = c • ∑ i, x i
      rw [Finset.smul_sum]
    · funext i
      exact (smul_sub c _ _).symm
set_option maxHeartbeats 1100000 in
theorem gapLinear_injective (n : ℕ) : Function.Injective (gapLinear n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hsum : ∑ i, x i = 0 := congrArg Prod.fst hx
  have hgap (i : Fin n) : x i.succ - x i.castSucc = 0 := congrFun (congrArg Prod.snd hx) i
  have hconst (j : Fin (n+1)) : x j = x 0 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih => exact (sub_eq_zero.mp (hgap i)).trans ih
  have hx0 : x 0 = 0 := by
    rw [Finset.sum_congr rfl (fun i _ => hconst i), Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (by positivity)
  exact funext fun j => (hconst j).trans hx0
set_option maxHeartbeats 1100000 in
def gapCoordinates (n : ℕ) : (Fin (n+1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin n → ℝ) :=
  LinearEquiv.ofInjectiveOfFinrankEq (gapLinear n) (gapLinear_injective n)
    (by simp [Module.finrank_prod, Nat.add_comm])
set_option maxHeartbeats 1100000 in
@[simp] theorem gapCoordinates_gap {n : ℕ} (x : Fin (n+1) → ℝ) (i : Fin n) :
    (gapCoordinates n x).2 i = x i.succ - x i.castSucc := rfl
end
end Matrices
end
section -- UnitTriangular
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem unit_triangular_inverse {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i, U i i = 1) (hlower : ∀ i j, j < i → U i j = 0) :
    ∃ V : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, j < i → V i j = 0) ∧ U * V = 1 ∧ V * U = 1 := by
  have hU : U.IsUpperTriangular := fun {i j} hij => hlower i j hij
  have hd : IsUnit U.det := by
    rw [Matrix.det_of_isUpperTriangular hU]
    simp [hdiag]
  let : Invertible U := (U.isUnit_iff_isUnit_det.mpr hd).invertible
  have hV : U⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hU
  exact ⟨U⁻¹, fun _ _ h => hV h, U.mul_nonsing_inv hd, U.nonsing_inv_mul hd⟩
end Matrices
end
section -- BlockFrob
namespace Matrices
open Matrix Real
set_option maxHeartbeats 1100000 in
theorem block_frob {n : ℕ} (a : Fin (n+1) → ℝ) {M c T : ℝ}
    (ha : ∀ i, 0 < a i) (hM : 1 ≤ M) (hc : 0 ≤ c) (hT : 1 ≤ T)
    (hgap : ∀ i j, i ≤ j → a i / a j ≤ M)
    {U V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hu : U.IsUpperTriangular) (hd : ∀ i, U i i = 1) (hb : ∀ i j, |U i j| ≤ 1)
    (hUV : U * V = 1)
    (s : Finset (Matrix (Fin (n+1)) (Fin (n+1)) ℤ))
    (hs : ∀ B ∈ s, frob ((diagonal a * U) * B.map (Int.cast : ℤ → ℝ) *
      (V * diagonal (fun k => (a k)⁻¹))) ≤ c*T) :
    (∏ i, ∏ j with i < j, a i / a j) * (s.card : ℝ) ≤
      blockConstant (n+1) M c * T^((n+1)^2) *
      ∏ i : Fin n, max T⁻¹ (exp (-((gapCoordinates n (fun j => log (a j))).2 i))) := by
  obtain ⟨W,hw,huw,hwu⟩ := unit_triangular_inverse hd (fun _ _ h => hu h)
  have he : V = W := by
    calc
      V = W * U * V := by rw [hwu, one_mul]
      _ = W := by rw [Matrix.mul_assoc, hUV, mul_one]
  subst V
  have hg (i : Fin n) : exp (-((gapCoordinates n (fun j => log (a j))).2 i)) =
      a i.castSucc / a i.succ := by
    rw [gapCoordinates_gap, neg_sub, exp_sub, exp_log (ha _), exp_log (ha _)]
  simp only [hg]
  apply block_estimate a ha hM hc hT hgap hu (U := U) (V := W)
    (fun {_ _} h => hw _ _ h) hd hb huw hwu s
  intro B hB i j
  have H := (frob_entry _ i j).trans (hs B hB)
  simpa only [Matrix.mul_assoc] using H
end Matrices
end
section -- FrameBounds
namespace Matrices.ReducedFrame
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {v w : Fin n → E} {u : Fin n → Fin n → ℝ}
set_option maxHeartbeats 1100000 in
theorem norm_w_le (h : ReducedFrame v w u) {i j : Fin n} (hij : i ≤ j) :
    ‖w i‖ ≤ (2 : ℝ)^(j.val-i.val) * ‖w j‖ := by
  suffices aux : ∀ (d : ℕ) (k : Fin n), k.val = i.val + d →
      ‖w i‖ ≤ (2 : ℝ)^d * ‖w k‖ from aux _ j (by omega)
  intro d
  induction d with
  | zero =>
    intro k hk
    have he : k = i := Fin.ext (by omega)
    simp [he]
  | succ d ih =>
    intro k hk
    let l : Fin n := ⟨i.val + d, by omega⟩
    have hgap := h.gap l k (by change k.val = i.val + d + 1; omega)
    have hroot : 1 ≤ Real.sqrt 3 := by
      exact Real.one_le_sqrt.mpr (by norm_num)
    have hl : ‖w l‖ ≤ 2 * ‖w k‖ := by
      linarith [mul_le_mul_of_nonneg_right hroot (norm_nonneg (w l))]
    rw [pow_succ, mul_assoc]
    exact (ih l rfl).trans (mul_le_mul_of_nonneg_left hl (by positivity))
set_option maxHeartbeats 1100000 in
theorem norm_entry_le (h : ReducedFrame v w u) (i j : Fin n) :
    ‖u i j • w i‖ ≤ (2 : ℝ)^n * ‖w j‖ := by
  by_cases hij : i ≤ j
  · have hu : |u i j| ≤ 1 := by
      rcases hij.eq_or_lt with rfl | hlt
      · simp [h.diag]
      · linarith [h.upper i j hlt]
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans ((h.norm_w_le hij).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (norm_nonneg _)))
  · rw [h.lower i j (lt_of_not_ge hij), zero_smul, norm_zero]
    positivity
set_option maxHeartbeats 1100000 in
theorem norm_v_le (h : ReducedFrame v w u) (j : Fin n) :
    ‖v j‖ ≤ n * (2 : ℝ)^n * ‖w j‖ := by
  rw [h.repr j, mul_assoc]
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.norm_entry_le i j)
end Matrices.ReducedFrame
end
section -- FrameCount
namespace Matrices.ReducedFrame
open Matrix Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {v w : Fin (n+1) → E} {u : Fin (n+1) → Fin (n+1) → ℝ}
set_option maxHeartbeats 1100000 in
theorem count_block (h : ReducedFrame v w u) {c T : ℝ} (hc : 0 ≤ c) (hT : 1 ≤ T)
    {V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (hinv : Matrix.of u * V = 1)
    (s : Finset (Matrix (Fin (n+1)) (Fin (n+1)) ℤ))
    (hs : ∀ B ∈ s, frob ((diagonal (fun i => ‖w i‖) * Matrix.of u) *
      B.map (Int.cast : ℤ → ℝ) * (V * diagonal (fun k => ‖w k‖⁻¹))) ≤ c*T) :
    (∏ i, ∏ j with i < j, ‖w i‖ / ‖w j‖) * (s.card : ℝ) ≤
      blockConstant (n+1) (2^n) c * T^((n+1)^2) *
      ∏ i : Fin n, max T⁻¹ (exp (-((gapCoordinates n (fun j => log ‖w j‖)).2 i))) := by
  have hp (i) := norm_pos_iff.mpr (h.nz i)
  have hg (i j : Fin (n+1)) (hij : i ≤ j) : ‖w i‖ / ‖w j‖ ≤ (2:ℝ)^n := by
    apply (div_le_iff₀ (hp j)).mpr
    exact (h.norm_w_le hij).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) (hp j).le)
  have hb (i j) : |u i j| ≤ 1 := by
    rcases lt_trichotomy i j with hij|rfl|hji
    · linarith [h.upper i j hij]
    · simp [h.diag]
    · simp [h.lower i j hji]
  exact block_frob (fun i => ‖w i‖) hp (one_le_pow₀ (by norm_num)) hc hT hg
    (U := Matrix.of u) (fun {_ _} hij => h.lower _ _ hij) h.diag hb hinv s hs
end Matrices.ReducedFrame
end
section -- FlagConjugation
open Matrix
namespace Matrices
variable {K ι κ : Type*} [Ring K] [Fintype ι] [Fintype κ]
set_option maxHeartbeats 1100000 in
theorem flag_conjugation (R R' B : Matrix ι ι K) (S S' C : Matrix κ κ K)
    (X Z : Matrix ι κ K) :
    fromBlocks R (R * X) 0 S * fromBlocks B Z 0 C * fromBlocks R' (-(X * S')) 0 S' =
    fromBlocks (R * B * R') (R * (Z + X * C - B * X) * S') 0 (S * C * S') := by
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
    Matrix.mul_neg, Matrix.neg_mul, neg_zero, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc, sub_eq_neg_add]
variable [DecidableEq ι] [DecidableEq κ]
set_option maxHeartbeats 1100000 in
theorem flag_right_inverse {R R' : Matrix ι ι K} {S S' : Matrix κ κ K}
    (hR : R * R' = 1) (hS : S * S' = 1) (X : Matrix ι κ K) :
    fromBlocks R (R * X) 0 S * fromBlocks R' (-(X * S')) 0 S' = 1 := by
  simp [fromBlocks_multiply, Matrix.mul_assoc, hR, hS]
end Matrices
end
section -- FrobBlocks
namespace Matrices
open Matrix
variable {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
    (A : Matrix ι μ ℝ) (B : Matrix ι ν ℝ) (C : Matrix κ μ ℝ) (D : Matrix κ ν ℝ)
set_option maxHeartbeats 1100000 in
theorem frob_fromBlocks_sq :
    frob (fromBlocks A B C D) ^ 2 = frob A ^ 2 + frob B ^ 2 + frob C ^ 2 + frob D ^ 2 := by
  simp only [frob_sq, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Finset.sum_add_distrib, add_assoc, add_left_comm]
set_option maxHeartbeats 1100000 in
theorem frob_le_fromBlocks₁₁ : frob A ≤ frob (fromBlocks A B C D) := by
  rw [← sq_le_sq₀ (frob_nonneg _) (frob_nonneg _), frob_fromBlocks_sq]
  exact ((le_add_of_nonneg_right (sq_nonneg _)).trans
    (le_add_of_nonneg_right (sq_nonneg _))).trans (le_add_of_nonneg_right (sq_nonneg _))
set_option maxHeartbeats 1100000 in
theorem frob_le_fromBlocks₁₂ : frob B ≤ frob (fromBlocks A B C D) := by
  rw [← sq_le_sq₀ (frob_nonneg _) (frob_nonneg _), frob_fromBlocks_sq]
  exact ((le_add_of_nonneg_left (sq_nonneg _)).trans
    (le_add_of_nonneg_right (sq_nonneg _))).trans (le_add_of_nonneg_right (sq_nonneg _))
set_option maxHeartbeats 1100000 in
theorem frob_le_fromBlocks₂₂ : frob D ≤ frob (fromBlocks A B C D) := by
  rw [← sq_le_sq₀ (frob_nonneg _) (frob_nonneg _), frob_fromBlocks_sq]
  exact le_add_of_nonneg_left (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
end Matrices
end
section -- TwoBlockAverageBound
namespace Matrices
open Matrix MeasureTheory
open scoped ENNReal
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {B R : Matrix ι ι ℝ} {C S : Matrix κ κ ℝ}
set_option maxHeartbeats 1100000 in
noncomputable def frobIndicator {α β : Type*} [Fintype α] [Fintype β]
    (L : ℝ) (A : Matrix α β ℝ) : ℝ≥0∞ :=
  {X : Matrix α β ℝ | frob X ≤ L}.indicator (fun _ => 1) A
set_option maxHeartbeats 1100000 in
theorem two_block_average_bound
    (hb : B ∈ integralBlock ι ι) (hc : C ∈ integralBlock κ κ)
    (hp : IsCoprime B.charpoly C.charpoly)
    (hR : R.det ≠ 0) (hS : S.det ≠ 0) {L : ℝ} (hL : 0 < L) :
    (∫⁻ X in matrixCube ι κ, ∑' Z : Matrix ι κ ℤ, frobIndicator L
      (fromBlocks R (R * X) 0 S * fromBlocks B (Z.map (Int.cast : ℤ → ℝ)) 0 C *
       (fromBlocks R (R * X) 0 S)⁻¹) ∂matrixVolume ι κ) ≤
    frobIndicator L (R * B * R⁻¹) * frobIndicator L (S * C * S⁻¹) *
      (ENNReal.ofReal ((|R.det| ^ Fintype.card κ / |S.det| ^ Fintype.card ι)⁻¹) *
        (ENNReal.ofReal L ^ (Fintype.card ι * Fintype.card κ) *
          matrixVolume ι κ {X | frob X ≤ 1})) := by
  have hsi : S⁻¹.det ≠ 0 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hS
  have hball := block_ball hb hc hp hR hsi 0 hL
  rw [det_nonsing_inv, Ring.inverse_eq_inv, abs_inv, inv_pow, ← div_eq_mul_inv] at hball
  let D := frobIndicator L (R * B * R⁻¹) * frobIndicator L (S * C * S⁻¹)
  have hfin : D ≠ ⊤ := by
    unfold D frobIndicator
    simp only [Set.indicator]
    split_ifs <;> simp
  rw [← hball, ← lintegral_const_mul' _ _ hfin]
  apply lintegral_mono
  intro X
  dsimp only [D]
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro Z
  rw [Matrix.inv_eq_right_inv (flag_right_inverse (R.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hR))
    (S.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hS)) X), flag_conjugation, add_zero, add_sub_assoc]
  unfold frobIndicator
  by_cases hh : frob (fromBlocks (R * B * R⁻¹)
      (R * (Z.map (Int.cast : ℤ → ℝ) + (X * C - B * X)) * S⁻¹) 0 (S * C * S⁻¹)) ≤ L
  · simp [Set.indicator, hh, (frob_le_fromBlocks₁₁ _ _ _ _).trans hh,
      (frob_le_fromBlocks₂₂ _ _ _ _).trans hh, (frob_le_fromBlocks₁₂ _ _ _ _).trans hh]
  · simp [Set.indicator, hh]
end Matrices
end
section -- DiagonalTsum
namespace Matrices
open Matrix Real
open scoped ENNReal
set_option maxHeartbeats 1100000 in
theorem finite_of_weighted_count {α : Type*} {s : Set α} {a b : ℝ} (ha : 0 < a)
    (h : ∀ t : Finset α, ↑t ⊆ s → a * t.card ≤ b) : s.Finite := by
  by_contra hinf
  obtain ⟨n,hn⟩ := exists_nat_gt (b/a)
  obtain ⟨t,ht,he⟩ := Set.Infinite.exists_subset_card_eq hinf n
  exact hn.not_ge ((le_div_iff₀ ha).mpr (by rw [mul_comm, ← he]; exact h t ht))
namespace ReducedFrame
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {v w : Fin (n+1) → E} {u : Fin (n+1) → Fin (n+1) → ℝ}
    {c T : ℝ}
set_option maxHeartbeats 1100000 in
theorem count_conjugate (h : ReducedFrame v w u) (hc : 0 ≤ c) (hT : 1 ≤ T)
    (s : Finset (Matrix (Fin (n+1)) (Fin (n+1)) ℤ))
    (hs : ∀ B ∈ s, frob ((diagonal (fun i => ‖w i‖) * Matrix.of u) *
      B.map (Int.cast : ℤ → ℝ) * (diagonal (fun i => ‖w i‖) * Matrix.of u)⁻¹) ≤ c*T) :
    (∏ i, ∏ j with i < j, ‖w i‖ / ‖w j‖) * (s.card : ℝ) ≤
      blockConstant (n+1) (2^n) c * T^((n+1)^2) *
      ∏ i : Fin n, max T⁻¹ (exp (-((gapCoordinates n (fun j => log ‖w j‖)).2 i))) := by
  obtain ⟨V,_,hi,_⟩ := unit_triangular_inverse (U := Matrix.of u) h.diag h.lower
  have he : (diagonal (fun i => ‖w i‖) * Matrix.of u)⁻¹ =
      V * diagonal (fun i => ‖w i‖⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (Matrix.of u), hi, Matrix.mul_one,
      diagonal_mul_diagonal]
    simp [h.nz]
  simp only [he] at hs
  exact h.count_block hc hT hi s hs
set_option maxHeartbeats 1100000 in
theorem diagonal_finite (h : ReducedFrame v w u) (hc : 0 ≤ c) (hT : 1 ≤ T) :
    {B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ | frob ((diagonal (fun i => ‖w i‖) * Matrix.of u) *
      B.map (Int.cast : ℤ → ℝ) * (diagonal (fun i => ‖w i‖) * Matrix.of u)⁻¹) ≤ c*T}.Finite := by
  have hp (i) := norm_pos_iff.mpr (h.nz i)
  exact finite_of_weighted_count (Finset.prod_pos fun i _ =>
    Finset.prod_pos fun j _ => div_pos (hp i) (hp j))
    (fun s hs => h.count_conjugate hc hT s (fun _ hB => hs hB))
set_option maxHeartbeats 1100000 in
theorem diagonal_tsum (h : ReducedFrame v w u) (hc : 0 ≤ c) (hT : 1 ≤ T) :
    ENNReal.ofReal (∏ i, ∏ j with i < j, ‖w i‖ / ‖w j‖) *
      (∑' B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ, frobIndicator (c*T)
        ((diagonal (fun i => ‖w i‖) * Matrix.of u) * B.map (Int.cast : ℤ → ℝ) *
          (diagonal (fun i => ‖w i‖) * Matrix.of u)⁻¹)) ≤
      ENNReal.ofReal (blockConstant (n+1) (2^n) c * T^((n+1)^2) *
        ∏ i : Fin n, max T⁻¹ (exp (-((gapCoordinates n (fun j => log ‖w j‖)).2 i)))) := by
  classical
  let s := (h.diagonal_finite hc hT).toFinset
  have hs := h.count_conjugate hc hT s (fun _ hB => by simpa only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hB)
  have hn := Finset.prod_nonneg (s := Finset.univ) fun i _ =>
    Finset.prod_nonneg (s := Finset.univ.filter (i < ·)) fun j _ =>
      div_nonneg (norm_nonneg (w i)) (norm_nonneg (w j))
  have he := ENNReal.ofReal_le_ofReal hs
  rw [ENNReal.ofReal_mul hn, ENNReal.ofReal_natCast] at he
  rw [tsum_eq_sum (s := s)]
  · convert he using 2
    refine (Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) ?_).trans (by simp)
    intro B hB
    simp only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hB
    simp [frobIndicator, Set.indicator, hB]
  · intro B hB
    simp only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hB
    simp [frobIndicator, Set.indicator, hB]
end ReducedFrame
end Matrices
end
section -- RationalBlocks
namespace Matrices
variable {ι κ : Type*}
set_option maxHeartbeats 1100000 in
theorem rational_blocks_coprime [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {B : Matrix ι ι ℚ} {C : Matrix κ κ ℚ}
    (h : IsCoprime B.charpoly C.charpoly) :
    IsCoprime (B.map (algebraMap ℚ ℝ)).charpoly (C.map (algebraMap ℚ ℝ)).charpoly := by
  rw [Matrix.charpoly_map, Matrix.charpoly_map]
  exact h.map (Polynomial.mapRingHom (algebraMap ℚ ℝ))
end Matrices
end
section -- TwoBlockSummedAverage
namespace Matrices
open Matrix MeasureTheory
open scoped ENNReal
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
set_option maxHeartbeats 1100000 in
open scoped Classical in
noncomputable def twoBlockTerm (L : ℝ) (B : Matrix ι ι ℤ) (C : Matrix κ κ ℤ)
    (H : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : ℝ≥0∞ :=
  if IsCoprime (B.map (Int.castRingHom ℚ)).charpoly (C.map (Int.castRingHom ℚ)).charpoly
  then conjugateCount (fun Z : Matrix ι κ ℤ =>
    fromBlocks (B.map Int.cast) (Z.map Int.cast) 0 (C.map Int.cast)) L H
  else 0
set_option maxHeartbeats 1100000 in
noncomputable def twoBlockCount (L : ℝ) (H : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : ℝ≥0∞ :=
  ∑' B : Matrix ι ι ℤ, ∑' C : Matrix κ κ ℤ, twoBlockTerm L B C H
set_option maxHeartbeats 1100000 in
theorem measurable_twoBlockTerm (L : ℝ) (B : Matrix ι ι ℤ) (C : Matrix κ κ ℤ) :
    Measurable (twoBlockTerm L B C) := by
  have : Countable (Matrix ι κ ℤ) := inferInstanceAs (Countable (ι → κ → ℤ))
  unfold twoBlockTerm
  split_ifs
  · exact measurable_conjugateCount _ _
  · exact measurable_const
set_option maxHeartbeats 1100000 in
theorem measurable_twoBlockCount (L : ℝ) :
    Measurable (twoBlockCount (ι := ι) (κ := κ) L) := by
  have : Countable (Matrix ι ι ℤ) := inferInstanceAs (Countable (ι → ι → ℤ))
  have : Countable (Matrix κ κ ℤ) := inferInstanceAs (Countable (κ → κ → ℤ))
  exact Measurable.tsum fun B => Measurable.tsum fun C => measurable_twoBlockTerm L B C
set_option maxHeartbeats 1100000 in
omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
theorem measurable_twoBlockShear (R : Matrix ι ι ℝ) (S : Matrix κ κ ℝ) :
    Measurable (fun X : Matrix ι κ ℝ => fromBlocks R (R * X) 0 S) := by
  apply Measurable.of_eval_matrix
  rintro (i|i) (j|j)
  · exact measurable_const
  · exact (measurable_rect_mul (measurable_const (a := R)) measurable_id).eval_matrix
  · exact measurable_const
  · exact measurable_const
variable {R : Matrix ι ι ℝ} {S : Matrix κ κ ℝ} {L : ℝ}
set_option maxHeartbeats 1100000 in
private theorem castRatReal_eq {α : Type*} (A : Matrix α α ℤ) :
    (A.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) = A.map Int.cast := by
  ext i j; simp
set_option maxHeartbeats 1100000 in
theorem two_block_term_average (B : Matrix ι ι ℤ) (C : Matrix κ κ ℤ)
    (hR : R.det ≠ 0) (hS : S.det ≠ 0) (hL : 0 < L) :
    (∫⁻ X in matrixCube ι κ, twoBlockTerm L B C (fromBlocks R (R * X) 0 S)
      ∂matrixVolume ι κ) ≤
    frobIndicator L (R * B.map Int.cast * R⁻¹) * frobIndicator L (S * C.map Int.cast * S⁻¹) *
      (ENNReal.ofReal ((|R.det| ^ Fintype.card κ / |S.det| ^ Fintype.card ι)⁻¹) *
        (ENNReal.ofReal L ^ (Fintype.card ι * Fintype.card κ) *
          matrixVolume ι κ {X | frob X ≤ 1})) := by
  by_cases hp : IsCoprime (B.map (Int.castRingHom ℚ)).charpoly (C.map (Int.castRingHom ℚ)).charpoly
  · have hh := rational_blocks_coprime hp
    rw [castRatReal_eq, castRatReal_eq] at hh
    simp only [twoBlockTerm, if_pos hp]
    exact two_block_average_bound (fun i j => ⟨B i j,rfl⟩) (fun i j => ⟨C i j,rfl⟩) hh hR hS hL
  · simp only [twoBlockTerm, if_neg hp, lintegral_zero, zero_le]
set_option maxHeartbeats 1100000 in
theorem two_block_summed_average (hR : R.det ≠ 0) (hS : S.det ≠ 0) (hL : 0 < L) :
    (∫⁻ X in matrixCube ι κ, twoBlockCount L (fromBlocks R (R * X) 0 S) ∂matrixVolume ι κ) ≤
    (∑' B : Matrix ι ι ℤ, frobIndicator L (R * B.map Int.cast * R⁻¹)) *
    (∑' C : Matrix κ κ ℤ, frobIndicator L (S * C.map Int.cast * S⁻¹)) *
      (ENNReal.ofReal ((|R.det| ^ Fintype.card κ / |S.det| ^ Fintype.card ι)⁻¹) *
        (ENNReal.ofReal L ^ (Fintype.card ι * Fintype.card κ) *
          matrixVolume ι κ {X | frob X ≤ 1})) := by
  have : Countable (Matrix ι ι ℤ) := inferInstanceAs (Countable (ι → ι → ℤ))
  have : Countable (Matrix κ κ ℤ) := inferInstanceAs (Countable (κ → κ → ℤ))
  let F := fun B C (X : Matrix ι κ ℝ) => twoBlockTerm L B C (fromBlocks R (R * X) 0 S)
  have hm (B C) : Measurable (F B C) :=
    (measurable_twoBlockTerm L B C).comp (measurable_twoBlockShear R S)
  unfold twoBlockCount
  rw [lintegral_tsum (f := fun B X => ∑' C, F B C X)
    (fun B => (Measurable.tsum (hm B)).aemeasurable),
    ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro B
  rw [lintegral_tsum (f := F B) (fun C => (hm B C).aemeasurable),
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum fun C => two_block_term_average B C hR hS hL
section Weighted
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l : ℕ}
set_option maxHeartbeats 1100000 in
noncomputable def frameR {d : ℕ} (w : Fin d → E) (u : Fin d → Fin d → ℝ) :=
  diagonal (fun i => ‖w i‖) * Matrix.of u
set_option maxHeartbeats 1100000 in
noncomputable def frameJacobian {d : ℕ} (w : Fin d → E) : ℝ :=
  ∏ i, ∏ j with i < j, ‖w i‖ / ‖w j‖
set_option maxHeartbeats 1100000 in
noncomputable def frameGapWeight (T : ℝ) (w : Fin (k+1) → E) :=
  gapWeight T (gapCoordinates k (fun j => Real.log ‖w j‖)).2
set_option maxHeartbeats 1100000 in
theorem ReducedFrame.frameR_det_pos {d : ℕ} {v w : Fin d → E} {u : Fin d → Fin d → ℝ}
    (h : ReducedFrame v w u) : 0 < (frameR w u).det := by
  have ht : (Matrix.of u).IsUpperTriangular := fun {_ _} hij => h.lower _ _ hij
  rw [frameR,det_mul,det_diagonal,det_of_isUpperTriangular ht]
  simp only [Matrix.of_apply,h.diag,Finset.prod_const_one,mul_one]
  exact Finset.prod_pos fun i _ => norm_pos_iff.mpr (h.nz i)
set_option maxHeartbeats 1100000 in
private theorem cancel_cross {a b x y u v s z : ℝ≥0∞} {j : ℝ}
    (ha : a*x ≤ u) (hb : b*y ≤ v) (hj : 0 < j)
    (hs : s ≤ x*y*(ENNReal.ofReal j⁻¹*z)) :
    a*b*ENNReal.ofReal j*s ≤ u*v*z := by
  have h : ENNReal.ofReal j * ENNReal.ofReal j⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hj.le, mul_inv_cancel₀ hj.ne', ENNReal.ofReal_one]
  refine (mul_le_mul_right hs _).trans ?_
  calc
    _ = (a*x)*(b*y)*(ENNReal.ofReal j*ENNReal.ofReal j⁻¹)*z := by ac_rfl
    _ ≤ _ := by rw [h,mul_one]; gcongr
set_option maxHeartbeats 1100000 in
private theorem blockConstant_nonneg (d : ℕ) (c : ℝ) : 0 ≤ blockConstant (d+1) (2^d) c := by
  have hD : 0 ≤ entryFactor (d+1) (2^d) c := zero_le_one.trans (le_max_left _ _)
  unfold blockConstant
  dsimp only
  exact mul_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)) (by positivity)
set_option maxHeartbeats 1100000 in
theorem two_block_weighted_average
    {v w : Fin (k+1) → E} {u : Fin (k+1) → Fin (k+1) → ℝ}
    {v' w' : Fin (l+1) → F} {u' : Fin (l+1) → Fin (l+1) → ℝ}
    (h : ReducedFrame v w u) (h' : ReducedFrame v' w' u')
    {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) :
    let A := frameR w u
    let D := frameR w' u'
    ENNReal.ofReal (frameJacobian w) * ENNReal.ofReal (frameJacobian w') *
      ENNReal.ofReal (|A.det| ^ (l+1) / |D.det| ^ (k+1)) *
      (∫⁻ X in matrixCube (Fin (k+1)) (Fin (l+1)),
        twoBlockCount (c*T) (fromBlocks A (A * X) 0 D)
        ∂matrixVolume (Fin (k+1)) (Fin (l+1))) ≤
    ENNReal.ofReal (blockConstant (k+1) (2^k) c) * ENNReal.ofReal (blockConstant (l+1) (2^l) c) *
      ENNReal.ofReal c ^ ((k+1)*(l+1)) *
      ENNReal.ofReal T ^ ((k+1)^2+(l+1)^2+(k+1)*(l+1)) *
      ENNReal.ofReal (frameGapWeight T w) * ENNReal.ofReal (frameGapWeight T w') *
      matrixVolume (Fin (k+1)) (Fin (l+1)) {X | frob X ≤ 1} := by
  dsimp only
  have ht := zero_lt_one.trans_le hT
  have hA := h.frameR_det_pos
  have hD := h'.frameR_det_pos
  have hs := two_block_summed_average hA.ne' hD.ne' (mul_pos hc ht)
  simp only [Fintype.card_fin] at hs
  have hj := div_pos (pow_pos (abs_pos.mpr hA.ne') (l+1)) (pow_pos (abs_pos.mpr hD.ne') (k+1))
  refine (cancel_cross (h.diagonal_tsum hc.le hT) (h'.diagonal_tsum hc.le hT) hj hs).trans_eq ?_
  have h₁ := blockConstant_nonneg k c
  have h₂ := blockConstant_nonneg l c
  rw [ENNReal.ofReal_mul (mul_nonneg h₁ (pow_nonneg ht.le _)), ENNReal.ofReal_mul h₁,
    ENNReal.ofReal_mul (mul_nonneg h₂ (pow_nonneg ht.le _)), ENNReal.ofReal_mul h₂,
    ENNReal.ofReal_mul hc.le, ENNReal.ofReal_pow ht.le, ENNReal.ofReal_pow ht.le,
    mul_pow,pow_add,pow_add]
  unfold frameGapWeight gapWeight
  ac_rfl
end Weighted
end Matrices
end
section -- FlagSummedAverage
namespace Matrices
open Matrix MeasureTheory
open scoped ENNReal
noncomputable section
variable {r : ℕ} {m : Fin r → ℕ}
set_option maxHeartbeats 1100000 in
abbrev FlagDiagonal (m : Fin r → ℕ) (K : Type*) :=
  ∀ i, Matrix (Fin (m i)) (Fin (m i)) K
end
end Matrices
end
section -- RationalHeightLower
namespace Matrices
open Module Submodule
set_option maxHeartbeats 1100000 in
theorem ReducedFrame.det_gram {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {v w : Fin k → E} {u : Fin k → Fin k → ℝ}
    (h : ReducedFrame v w u) (hd : finrank ℝ E = k) :
    (Matrix.gram ℝ v).det = (∏ i, ‖w i‖) ^ 2 := by
  have hcard : Fintype.card (Fin k) = finrank ℝ E := (Fintype.card_fin k).trans hd.symm
  let e := OrthonormalBasis.mk h.orthonormal_columns
    (h.orthonormal_columns.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  have he (i : Fin k) : e i = ‖w i‖⁻¹ • w i := by simp [e]
  have hm : (Matrix.of fun i j => e.repr (v j) i) = e.toBasis.toMatrix v := by
    ext i j
    rw [Matrix.of_apply, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  rw [Matrix.gram_eq_conjTranspose_mul e v, hm, Matrix.det_mul, Matrix.det_conjTranspose,
    star_trivial, ← Basis.det_apply, h.normalized_det e he, sq]
variable {n : ℕ} (P : Submodule ℚ (Fin n → ℚ))
set_option maxHeartbeats 1100000 in
theorem rationalHeight_sq_eq_gram {k : ℕ} {v w : Fin k → euclideanSpan P}
    {u : Fin k → Fin k → ℝ} (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v)
    (hd : finrank ℚ P = k) (hs : span ℤ (Set.range v) = euclideanSection P) :
    rationalHeight P ^ 2 = (Matrix.gram ℝ v).det := by
  rw [rationalHeight_eq P h hv hd hs, h.det_gram ((euclideanSpan_finrank P).trans hd)]
set_option maxHeartbeats 1100000 in
theorem euclideanSection_integral {x : euclideanSpan P} (hx : x ∈ euclideanSection P) :
    ∃ z : Fin n → ℤ, ∀ i, (x.val i : ℝ) = (z i : ℝ) := by
  obtain ⟨z,hz⟩ := mem_realIntegerLattice.mp
    (show euclideanCoordinates n x.val ∈ realIntegerLattice n from hx)
  exact ⟨z,fun i => (congrFun hz i).symm.trans (castRealVec_apply z i)⟩
set_option maxHeartbeats 1100000 in
theorem integral_gram_det {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → euclideanSpan P}
    (hv : ∀ i, v i ∈ euclideanSection P) :
    ∃ d : ℤ, (Matrix.gram ℝ v).det = (d : ℝ) := by
  choose z hz using fun i => euclideanSection_integral P (hv i)
  let A : Matrix ι ι ℤ := Matrix.of fun i j => ∑ k, z j k * z i k
  refine ⟨A.det, ?_⟩
  rw [Int.cast_det]
  congr 1
  ext i j
  change inner ℝ (v i).val (v j).val = _
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, hz, A]
set_option maxHeartbeats 1100000 in
theorem rationalHeight_sq_integer : ∃ d : ℤ, 0 < d ∧ rationalHeight P ^ 2 = (d : ℝ) := by
  obtain ⟨v,w,u,h,hv,hs⟩ := euclideanSection_reduced P
  obtain ⟨d,hd⟩ := integral_gram_det P (v := v) (fun i => by
    rw [← hs]; exact subset_span (Set.mem_range_self i))
  have he := (rationalHeight_sq_eq_gram P h hv rfl hs).trans hd
  refine ⟨d, Int.cast_pos (R := ℝ) |>.mp ?_, he⟩
  rw [← he]
  exact pow_pos (rationalHeight_pos P) _
set_option maxHeartbeats 1100000 in
theorem one_le_rationalHeight : 1 ≤ rationalHeight P := by
  obtain ⟨d, hd, he⟩ := rationalHeight_sq_integer P
  apply le_of_sq_le_sq _ (rationalHeight_pos P).le
  rw [he, one_pow]
  exact_mod_cast (show (1 : ℤ) ≤ d from hd)
end Matrices
end
section -- NumericReducedFrame
namespace Matrices
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
noncomputable def numericW (a : Fin n → ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  a i • EuclideanSpace.basisFun (Fin n) ℝ i
set_option maxHeartbeats 1100000 in
noncomputable def numericV (a : Fin n → ℝ) (u : Fin n → Fin n → ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) := ∑ i, u i j • numericW a i
variable {a : Fin n → ℝ} {u : Fin n → Fin n → ℝ}
set_option maxHeartbeats 1100000 in
theorem numericW_norm (ha : ∀ i, 0 < a i) (i : Fin n) : ‖numericW a i‖ = a i := by
  rw [numericW, norm_smul, OrthonormalBasis.norm_eq_one, mul_one, Real.norm_of_nonneg (ha i).le]
set_option maxHeartbeats 1100000 in
theorem numeric_reduced_frame (ha : ∀ i, 0 < a i)
    (hd : ∀ i, u i i = 1) (hl : ∀ i j, j < i → u i j = 0)
    (hu : ∀ i j, i < j → |u i j| ≤ 1/2)
    (hg : ∀ i j : Fin n, j.val = i.val + 1 → Real.sqrt 3 / 2 * a i ≤ a j) :
    ReducedFrame (numericV a u) (numericW a) u := by
  refine ⟨fun i => norm_pos_iff.mp ((ha i).trans_eq (numericW_norm ha i).symm),?_,
    hd,hl,hu,fun _ => rfl,?_⟩
  · intro i j hij
    rw [numericW, numericW, real_inner_smul_left, real_inner_smul_right,
      (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.2 hij, mul_zero, mul_zero]
  · intro i j hij
    rw [numericW_norm ha, numericW_norm ha]
    exact hg i j hij
end Matrices
end
section -- NumericTwoBlockBound
namespace Matrices
open Matrix MeasureTheory Real
open scoped ENNReal
variable {n k l : ℕ}
set_option maxHeartbeats 1100000 in
theorem unitUpper_reduced_frame {a : Fin n → ℝ} {u : UpperPair n → ℝ}
    (ha : ∀ i, 0 < a i) (hu : ∀ p, |u p| ≤ 1/2)
    (hg : ∀ i j : Fin n, j.val = i.val + 1 → sqrt 3 / 2 * a i ≤ a j) :
    ReducedFrame (numericV a (unitUpper u)) (numericW a) (unitUpper u) := by
  apply numeric_reduced_frame ha _ _ _ hg
  · intro i
    simp [unitUpper,qrEntry]
  · intro i j hij
    simp [unitUpper,qrEntry,hij.not_gt,hij.ne']
  · intro i j hij
    simpa [unitUpper,qrEntry,hij] using hu ⟨(i,j),hij⟩
set_option maxHeartbeats 1100000 in
theorem diagonal_unitUpper_abs_det {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (u : UpperPair n → ℝ) :
    |(diagonal a * unitUpper u).det| = ∏ i, a i := by
  have ht : (unitUpper u).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [unitUpper,qrEntry,hij.not_gt,hij.ne']
  rw [det_mul,det_diagonal,det_of_isUpperTriangular ht]
  simp [unitUpper,qrEntry,abs_of_pos (Finset.prod_pos fun i _ => ha i)]
set_option maxHeartbeats 1100000 in
theorem numeric_two_block_bound
    {a : Fin (k+1) → ℝ} {b : Fin (l+1) → ℝ}
    {u : UpperPair (k+1) → ℝ} {v : UpperPair (l+1) → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hu : ∀ p, |u p| ≤ 1/2) (hv : ∀ p, |v p| ≤ 1/2)
    (hga : ∀ i j : Fin (k+1), j.val = i.val + 1 → sqrt 3 / 2 * a i ≤ a j)
    (hgb : ∀ i j : Fin (l+1), j.val = i.val + 1 → sqrt 3 / 2 * b i ≤ b j)
    {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) :
    let R := diagonal a * unitUpper u
    let S := diagonal b * unitUpper v
    ENNReal.ofReal (∏ i, ∏ j with i < j, a i / a j) *
      ENNReal.ofReal (∏ i, ∏ j with i < j, b i / b j) *
      ENNReal.ofReal ((∏ i, a i) ^ (l+1) / (∏ i, b i) ^ (k+1)) *
      (∫⁻ X in matrixCube (Fin (k+1)) (Fin (l+1)),
        twoBlockCount (c*T) (fromBlocks R (R * X) 0 S)
        ∂matrixVolume (Fin (k+1)) (Fin (l+1))) ≤
    ENNReal.ofReal (blockConstant (k+1) (2^k) c) * ENNReal.ofReal (blockConstant (l+1) (2^l) c) *
      ENNReal.ofReal c ^ ((k+1)*(l+1)) *
      ENNReal.ofReal T ^ ((k+1)^2+(l+1)^2+(k+1)*(l+1)) *
      ENNReal.ofReal (gapWeight T (gapCoordinates k (fun i => log (a i))).2) *
      ENNReal.ofReal (gapWeight T (gapCoordinates l (fun i => log (b i))).2) *
      matrixVolume (Fin (k+1)) (Fin (l+1)) {X | frob X ≤ 1} := by
  have h := two_block_weighted_average (unitUpper_reduced_frame ha hu hga)
    (unitUpper_reduced_frame hb hv hgb) hc hT
  simp only [frameR,frameJacobian,frameGapWeight,numericW_norm ha,numericW_norm hb] at h
  dsimp only
  rw [← diagonal_unitUpper_abs_det ha u, ← diagonal_unitUpper_abs_det hb v]
  exact h
end Matrices
end
section -- FlagDegrees
namespace Matrices
set_option maxHeartbeats 1100000 in
def crossDegree {r : ℕ} (k : Fin r → ℕ) : ℕ :=
  ∑ i, ∑ j, if i < j then k i * k j else 0
set_option maxHeartbeats 1100000 in
@[simp] theorem crossDegree_two (k l : ℕ) : crossDegree ![k,l] = k*l := by
  simp [crossDegree, Fin.sum_univ_two]
end Matrices
end
section -- FrobCube
namespace Matrices
open Matrix Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
set_option maxHeartbeats 1100000 in
theorem frob_le_of_entries {A : Matrix ι κ ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i j, |A i j| ≤ r) :
    frob A ≤ Real.sqrt (Fintype.card ι * Fintype.card κ) * r := by
  have hh : ∑ i, ∑ j, (A i j)^2 ≤ (Fintype.card ι * Fintype.card κ : ℝ) * r^2 := by
    calc
      _ ≤ ∑ _i : ι, ∑ _j : κ, r^2 := sum_le_sum fun i _ => sum_le_sum fun j _ =>
        (sq_abs (A i j)) ▸ (sq_le_sq₀ (abs_nonneg _) hr).mpr (h i j)
      _ = _ := by simp [mul_assoc]
  calc
    _ ≤ Real.sqrt ((Fintype.card ι * Fintype.card κ : ℝ) * r^2) := Real.sqrt_le_sqrt hh
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr]
set_option maxHeartbeats 1100000 in
theorem frob_unit_subset_cube :
    {A : Matrix ι κ ℝ | frob A ≤ 1} ⊆ {A | ∀ i j, A i j ∈ Set.Icc (-1:ℝ) 1} := by
  intro A h i j
  exact abs_le.mp ((frob_entry A i j).trans h)
end Matrices
namespace Matrices
open MeasureTheory
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
set_option maxHeartbeats 1100000 in
theorem frob_unit_volume_finite :
    matrixVolume ι κ {A : Matrix ι κ ℝ | frob A ≤ 1} ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (measure_mono frob_unit_subset_cube)
  rw [matrixVolume_box]
  simp [Real.volume_Icc]
end Matrices
end
section -- TwoBlocks
namespace Matrices
noncomputable section
set_option maxHeartbeats 1100000 in
def twoBlocks (k l : ℕ) :
    ((Fin (k+1) → ℝ) × (Fin (l+1) → ℝ)) ≃ₗ[ℝ]
    ((ℝ × ℝ) × (Fin k → ℝ) × (Fin l → ℝ)) where
  toFun p := (((gapCoordinates k p.1).1 + (gapCoordinates l p.2).1,
    (gapCoordinates k p.1).1), (gapCoordinates k p.1).2, (gapCoordinates l p.2).2)
  invFun q := ((gapCoordinates k).symm (q.1.2, q.2.1),
    (gapCoordinates l).symm (q.1.1 - q.1.2, q.2.2))
  left_inv p := by
    simp only [add_sub_cancel_left, Prod.mk.eta, LinearEquiv.symm_apply_apply]
  right_inv q := by
    simp only [LinearEquiv.apply_symm_apply, add_sub_cancel, Prod.mk.eta]
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    exact congrArg (fun z => ((z, _), _, _)) (add_add_add_comm _ _ _ _)
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, ← smul_add]
    rfl
end
end Matrices
end
section -- LogMeasure
open MeasureTheory Real
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem log_measure (k l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T c d A B : ℝ}, 1 ≤ T → 0 ≤ c → 0 ≤ d → 0 ≤ A → 0 ≤ B →
    (∫ p in (Set.Icc (-A) A ×ˢ Set.Icc (-(B*log T)) (B*log T)) ×ˢ
        (gapBox k T c d ×ˢ gapBox l T c d),
        gapWeight T p.2.1 * gapWeight T p.2.2 ∂(volume.map (twoBlocks k l))) ≤
      C * (4*A*B*(c+d+exp c)^(k+l)*log T) := by
  have : (volume : Measure ((Fin (k+1) → ℝ) × (Fin (l+1) → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure ((ℝ × ℝ) × (Fin k → ℝ) × (Fin l → ℝ))).IsAddHaarMeasure := by
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
    have : (volume : Measure ((Fin k → ℝ) × (Fin l → ℝ))).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  let μ := volume.map (twoBlocks k l)
  have : μ.IsAddHaarMeasure := Measure.MapLinearEquiv.isAddHaarMeasure volume (twoBlocks k l)
  have he := Measure.isAddLeftInvariant_eq_smul μ volume
  have hp := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume
  refine ⟨_, hp, ?_⟩
  intro T c d A B ht hc hd ha hb
  unfold μ at he
  rw [he, Measure.restrict_smul, integral_smul_nnreal_measure]
  apply mul_le_mul_of_nonneg_left (log_box k l ht hc hd ha hb)
  exact hp.le
end Matrices
end
section -- LogRegionBound
open MeasureTheory Real
open scoped ENNReal
namespace Matrices
noncomputable section
set_option maxHeartbeats 1100000 in
def logRegion (k l : ℕ) (T B D c : ℝ) :
    Set ((Fin (k+1) → ℝ) × (Fin (l+1) → ℝ)) :=
  {p | |(∑ i, p.1 i) + ∑ j, p.2 j| ≤ D ∧
    (∀ i, |p.1 i| ≤ B * log T) ∧ (∀ j, |p.2 j| ≤ B * log T) ∧
    (∀ i : Fin k, -c ≤ p.1 i.succ - p.1 i.castSucc) ∧
    (∀ j : Fin l, -c ≤ p.2 j.succ - p.2 j.castSucc)}
set_option maxHeartbeats 1100000 in
theorem logRegion_measurable (k l : ℕ) (T B D c : ℝ) :
    MeasurableSet (logRegion k l T B D c) := by
  unfold logRegion
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
    ((MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)).inter
      ((MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)).inter
        ((MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)).inter
          (MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)))))
set_option maxHeartbeats 1100000 in
private theorem gap_mem {n : ℕ} {x : Fin (n+1) → ℝ} {T B c : ℝ}
    (hx : ∀ i, |x i| ≤ B * log T)
    (hg : ∀ i : Fin n, -c ≤ x i.succ - x i.castSucc) :
    (gapCoordinates n x).2 ∈ gapBox n T c (2*B) := by
  intro i _
  refine ⟨hg i, ?_⟩
  rw [gapCoordinates_gap]
  linarith [(abs_le.mp (hx i.succ)).2, (abs_le.mp (hx i.castSucc)).1]
set_option maxHeartbeats 1100000 in
theorem continuous_gapWeight (n : ℕ) (T : ℝ) :
    Continuous (gapWeight (n := n) T) := by
  unfold gapWeight
  fun_prop
set_option maxHeartbeats 1100000 in
theorem gapWeight_nonneg {n : ℕ} (T : ℝ) (x : Fin n → ℝ) : 0 ≤ gapWeight T x :=
  Finset.prod_nonneg fun _ _ => (exp_pos _).le.trans (le_max_right ..)
set_option maxHeartbeats 1100000 in
theorem logRegion_bound (k l : ℕ) {B D c : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 1 ≤ T →
    (∫⁻ p in logRegion k l T B D c,
      ENNReal.ofReal (gapWeight T (gapCoordinates k p.1).2) *
      ENNReal.ofReal (gapWeight T (gapCoordinates l p.2).2)) ≤ ENNReal.ofReal (C * log T) := by
  obtain ⟨K,hK,hl⟩ := log_measure k l
  let b := ((k+1 : ℕ) : ℝ) * B
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨K * (4*D*b*(c+2*B+exp c)^(k+l)) + 1, by positivity, ?_⟩
  intro T hT
  let s := (Set.Icc (-D) D ×ˢ Set.Icc (-(b*log T)) (b*log T)) ×ˢ
    (gapBox k T c (2*B) ×ˢ gapBox l T c (2*B))
  have hs : IsCompact s := (isCompact_Icc.prod isCompact_Icc).prod
    ((isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc))
  have hsub : logRegion k l T B D c ⊆ twoBlocks k l ⁻¹' s := by
    rintro p ⟨hd,hx,hy,hg,hh⟩
    refine ⟨⟨abs_le.mp hd, abs_le.mp ?_⟩, gap_mem hx hg, gap_mem hy hh⟩
    change |∑ i, p.1 i| ≤ b * log T
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hx i)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
  let f := fun p : (ℝ × ℝ) × (Fin k → ℝ) × (Fin l → ℝ) =>
    gapWeight T p.2.1 * gapWeight T p.2.2
  have hf : Continuous f :=
    ((continuous_gapWeight k T).comp continuous_snd.fst).mul
      ((continuous_gapWeight l T).comp continuous_snd.snd)
  have hfm : Measurable (fun p => ENNReal.ofReal (f p)) := hf.measurable.ennreal_ofReal
  let μ := volume.map (twoBlocks k l)
  have : (volume : Measure ((Fin (k+1) → ℝ) × (Fin (l+1) → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  have : μ.IsAddHaarMeasure := Measure.MapLinearEquiv.isAddHaarMeasure volume (twoBlocks k l)
  have hi : IntegrableOn f s μ := hf.continuousOn.integrableOn_compact hs
  have hn : 0 ≤ᵐ[μ.restrict s] f :=
    Filter.Eventually.of_forall fun _ => mul_nonneg (gapWeight_nonneg _ _) (gapWeight_nonneg _ _)
  simp_rw [← ENNReal.ofReal_mul (gapWeight_nonneg _ _)]
  refine (lintegral_mono_set hsub).trans ?_
  have hm : Measurable (twoBlocks k l) :=
    (twoBlocks k l).toLinearMap.continuous_of_finiteDimensional.measurable
  refine (le_of_eq (setLIntegral_map (μ := volume) hs.measurableSet hfm hm).symm).trans ?_
  refine (le_of_eq (ofReal_integral_eq_lintegral_ofReal hi hn).symm).trans ?_
  apply ENNReal.ofReal_le_ofReal
  refine (hl hT hc (by positivity : 0 ≤ 2*B) hD hb).trans ?_
  rw [← mul_assoc K _ (log T), add_mul (K * _) 1, one_mul]
  exact le_add_of_nonneg_right (log_nonneg hT)
end
end Matrices
end
section -- ReducedLogGap
namespace Matrices
open Real
set_option maxHeartbeats 1100000 in
theorem reduced_log_gap (x y : ℝ)
    (h : Real.sqrt 3 / 2 * exp x ≤ exp y) : -log 2 ≤ y-x := by
  have hr : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
  have he : exp x ≤ 2*exp y := by nlinarith [exp_pos x]
  have hl := log_le_log (exp_pos x) he
  rw [log_exp, log_mul (by norm_num) (exp_pos y).ne', log_exp] at hl
  linarith
set_option maxHeartbeats 1100000 in
theorem reduced_log_region {k l : ℕ} {x : Fin (k+1) → ℝ} {y : Fin (l+1) → ℝ}
    {T B D : ℝ} (hd : |(∑ i, x i)+∑ j, y j| ≤ D)
    (hx : ∀ i, |x i| ≤ B*log T) (hy : ∀ j, |y j| ≤ B*log T)
    (hg : ∀ i : Fin k, sqrt 3/2*exp (x i.castSucc) ≤ exp (x i.succ))
    (hg' : ∀ j : Fin l, sqrt 3/2*exp (y j.castSucc) ≤ exp (y j.succ)) :
    (x,y) ∈ logRegion k l T B D (log 2) := by
  exact ⟨hd,hx,hy,fun i => reduced_log_gap _ _ (hg i),
    fun j => reduced_log_gap _ _ (hg' j)⟩
end Matrices
end
section -- LogCoordinateSplit
namespace Matrices
open MeasureTheory Set
open scoped ENNReal
set_option maxHeartbeats 1100000 in
theorem lintegral_logCoordinateSplit {k l : ℕ}
    (f : (Fin k → ℝ) × (Fin l → ℝ) → ℝ≥0∞) :
    (∫⁻ t : Fin (k+l) → ℝ, f (fun i : Fin k => t (i.castAdd l), fun j : Fin l => t (j.natAdd k))) =
      ∫⁻ p, f p := by
  let e := MeasurableEquiv.arrowCongr'
    (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)).symm (MeasurableEquiv.refl ℝ)
  let d := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin l => ℝ)
  have he : MeasurePreserving e :=
    volume_preserving_arrowCongr' _ _ (MeasurePreserving.id volume)
  have hd : MeasurePreserving d := volume_measurePreserving_sumPiEquivProdPi _
  exact (hd.comp he).lintegral_comp_emb (e.trans d).measurableEmbedding f
set_option maxHeartbeats 1100000 in
private theorem upperCube_eq_pi (k : ℕ) :
    {u : UpperPair k → ℝ | ∀ i, |u i| ≤ 1 / 2} =
      univ.pi (fun _ : UpperPair k => Icc (-(1/2) : ℝ) (1/2)) := by
  ext u
  simp only [mem_ofPred, mem_pi, mem_univ, true_implies, mem_Icc, abs_le]
set_option maxHeartbeats 1100000 in
theorem upperCube_measurable (k : ℕ) :
    MeasurableSet {u : UpperPair k → ℝ | ∀ i, |u i| ≤ 1 / 2} := by
  rw [upperCube_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
set_option maxHeartbeats 1100000 in
theorem volume_upperCube (k : ℕ) :
    volume {u : UpperPair k → ℝ | ∀ i, |u i| ≤ 1 / 2} = 1 := by
  rw [upperCube_eq_pi, volume_pi_pi]
  apply Finset.prod_eq_one
  intro i _
  rw [Real.volume_Icc]
  norm_num
end Matrices
end
section -- TwoBlockTriangular
namespace Matrices
open Matrix
set_option maxHeartbeats 1100000 in
noncomputable def twoBlockFin {k l : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin k) (Fin l) ℝ) (S : Matrix (Fin l) (Fin l) ℝ) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (fromBlocks R X 0 S)
set_option maxHeartbeats 1100000 in
theorem twoBlockFin_upper {k l : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin k) (Fin l) ℝ) (S : Matrix (Fin l) (Fin l) ℝ)
    (hR : R.IsUpperTriangular) (hS : S.IsUpperTriangular) :
    (twoBlockFin R X S).IsUpperTriangular := by
  intro i j hji
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨b,rfl⟩ := finSumFinEquiv.surjective j
  rcases a with a | a <;> rcases b with b | b
  · simpa [twoBlockFin] using hR (show b < a by change b.val < a.val; change b.val < a.val at hji; exact hji)
  · have : False := by change k + b.val < a.val at hji; omega
    exact this.elim
  · simp [twoBlockFin]
  · simpa [twoBlockFin] using hS (show b < a by change b.val < a.val; change k + b.val < k + a.val at hji; omega)
set_option maxHeartbeats 1100000 in
theorem twoBlockFin_diag_pos {k l : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin k) (Fin l) ℝ) (S : Matrix (Fin l) (Fin l) ℝ)
    (hR : ∀ i, 0 < R i i) (hS : ∀ i, 0 < S i i) (i : Fin (k+l)) :
    0 < twoBlockFin R X S i i := by
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  rcases a with a | a
  · simpa [twoBlockFin] using hR a
  · simpa [twoBlockFin] using hS a
end Matrices
end
section -- TwoBlockReductionDomain
namespace Matrices
open Matrix
noncomputable section
variable (k l : ℕ)
set_option maxHeartbeats 1100000 in
def twoBlockR (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ) :=
  Matrix.of fun i j : Fin k => A (i.castAdd l) (j.castAdd l)
set_option maxHeartbeats 1100000 in
def twoBlockS (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ) :=
  Matrix.of fun i j : Fin l => A (i.natAdd k) (j.natAdd k)
set_option maxHeartbeats 1100000 in
def twoBlockY (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ) :=
  Matrix.of fun (i : Fin k) (j : Fin l) => A (i.castAdd l) (j.natAdd k)
set_option maxHeartbeats 1100000 in
def twoBlockX (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ) :=
  (twoBlockR k l A)⁻¹ * twoBlockY k l A
set_option maxHeartbeats 1100000 in
theorem measurable_twoBlockR : Measurable (twoBlockR k l) :=
  .of_eval_matrix _ fun _ _ => Matrix.measurable_apply
set_option maxHeartbeats 1100000 in
theorem measurable_twoBlockS : Measurable (twoBlockS k l) :=
  .of_eval_matrix _ fun _ _ => Matrix.measurable_apply
set_option maxHeartbeats 1100000 in
theorem measurable_twoBlockY : Measurable (twoBlockY k l) :=
  .of_eval_matrix _ fun _ _ => Matrix.measurable_apply
set_option maxHeartbeats 1100000 in
theorem measurable_twoBlockX : Measurable (twoBlockX k l) :=
  measurable_rect_mul (measurable_matrix_inverse.comp (measurable_twoBlockR k l))
    (measurable_twoBlockY k l)
set_option maxHeartbeats 1100000 in
def reducedBlockShape {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, i < j → |R i j / R i i| ≤ 1 / 2) ∧
  (∀ i j, i.val + 1 = j.val → Real.sqrt 3 / 2 * R i i ≤ R j j)
set_option maxHeartbeats 1100000 in
def twoBlockReductionDomain (L D : ℝ) : Set (Matrix (Fin (k+l)) (Fin (k+l)) ℝ) :=
  {A | A.IsUpperTriangular ∧ (∀ i, 0 < A i i) ∧
    reducedBlockShape (twoBlockR k l A) ∧ reducedBlockShape (twoBlockS k l A) ∧
    twoBlockX k l A ∈ matrixCube (Fin k) (Fin l) ∧
    (∀ i, |Real.log (A i i)| ≤ L) ∧ |Real.log A.det| ≤ D}
set_option maxHeartbeats 1100000 in
private theorem meas_all {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {p : Ω → ι → Prop} (h : ∀ i, MeasurableSet {x | p x i}) :
    MeasurableSet {x | ∀ i, p x i} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter h
set_option maxHeartbeats 1100000 in
private theorem meas_imp {Ω : Type*} [MeasurableSpace Ω] {P : Prop} {p : Ω → Prop}
    (h : MeasurableSet {x | p x}) : MeasurableSet {x | P → p x} := by
  by_cases hP : P
  · simpa only [hP, true_implies] using h
  · simp [hP]
set_option maxHeartbeats 1100000 in
theorem reducedBlockShape_measurable {n : ℕ} :
    MeasurableSet {R : Matrix (Fin n) (Fin n) ℝ | reducedBlockShape R} := by
  unfold reducedBlockShape
  rw [Set.ofPred_and]
  apply MeasurableSet.inter
  · refine meas_all fun i => meas_all fun j => meas_imp ?_
    exact measurableSet_le (continuous_abs.measurable.comp (Matrix.measurable_apply.div Matrix.measurable_apply))
      measurable_const
  · refine meas_all fun i => meas_all fun j => meas_imp ?_
    exact measurableSet_le (measurable_const.mul Matrix.measurable_apply) Matrix.measurable_apply
set_option maxHeartbeats 1100000 in
theorem twoBlockReductionDomain_measurable (L D : ℝ) :
    MeasurableSet (twoBlockReductionDomain k l L D) := by
  unfold twoBlockReductionDomain
  simp only [Set.ofPred_and]
  refine MeasurableSet.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_)))))
  · change MeasurableSet {A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ | ∀ i j, j < i → A i j = 0}
    refine meas_all fun i => meas_all fun j => meas_imp ?_
    exact measurableSet_eq_fun Matrix.measurable_apply measurable_const
  · exact meas_all fun i => measurableSet_lt measurable_const Matrix.measurable_apply
  · exact (measurable_twoBlockR k l) reducedBlockShape_measurable
  · exact (measurable_twoBlockS k l) reducedBlockShape_measurable
  · exact (measurable_twoBlockX k l) (matrixCube_measurable _ _)
  · exact meas_all fun i => measurableSet_le (continuous_abs.measurable.comp Matrix.measurable_apply.log) measurable_const
  · exact measurableSet_le (continuous_abs.measurable.comp continuous_id.matrix_det.measurable.log) measurable_const
variable {k l} {A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ} {L D : ℝ}
set_option maxHeartbeats 1100000 in
theorem twoBlockR_upper (h : A.IsUpperTriangular) : (twoBlockR k l A).IsUpperTriangular := by
  intro i j hji
  exact h (i := i.castAdd l) (j := j.castAdd l) hji
set_option maxHeartbeats 1100000 in
theorem twoBlockReductionDomain_reconstruct (h : A ∈ twoBlockReductionDomain k l L D) :
    A = twoBlockFin (twoBlockR k l A) (twoBlockR k l A * twoBlockX k l A) (twoBlockS k l A) := by
  have hd : IsUnit (twoBlockR k l A).det := by
    rw [isUnit_iff_ne_zero, det_of_isUpperTriangular (twoBlockR_upper h.1)]
    exact (Finset.prod_pos fun i _ => h.2.1 (i.castAdd l)).ne'
  rw [twoBlockX, Matrix.mul_nonsing_inv_cancel_left _ _ hd]
  ext i j
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨b,rfl⟩ := finSumFinEquiv.surjective j
  rcases a with a | a <;> rcases b with b | b <;>
    simp [twoBlockFin, twoBlockR, twoBlockS, twoBlockY]
  apply h.1
  change b.val < k + a.val
  omega
end
end Matrices
end
section -- TwoBlockReductionPullback
namespace Matrices
open Matrix
noncomputable section
variable {n k l : ℕ}
set_option maxHeartbeats 1100000 in
theorem logUnitUpper_diag (t : Fin n → ℝ) (u : UpperPair n → ℝ) (i : Fin n) :
    (diagonal (Real.exp ∘ t) * unitUpper u) i i = Real.exp (t i) := by
  simp [diagonal_mul, unitUpper, qrEntry]
set_option maxHeartbeats 1100000 in
theorem logUnitUpper_upper (t : Fin n → ℝ) (u : UpperPair n → ℝ) :
    (diagonal (Real.exp ∘ t) * unitUpper u).IsUpperTriangular := by
  intro i j h
  change j < i at h
  simp [diagonal_mul, unitUpper, qrEntry, not_lt.mpr h.le, h.ne']
set_option maxHeartbeats 1100000 in
theorem logUnitUpper_det (t : Fin n → ℝ) (u : UpperPair n → ℝ) :
    (diagonal (Real.exp ∘ t) * unitUpper u).det = Real.exp (∑ i, t i) := by
  rw [det_of_isUpperTriangular (logUnitUpper_upper t u), Real.exp_sum]
  simp only [logUnitUpper_diag]
set_option maxHeartbeats 1100000 in
theorem reducedBlockShape_log_iff (t : Fin n → ℝ) (u : UpperPair n → ℝ) :
    reducedBlockShape (diagonal (Real.exp ∘ t) * unitUpper u) ↔
      (∀ p, |u p| ≤ 1 / 2) ∧ (∀ i j : Fin n, i.val + 1 = j.val →
        Real.sqrt 3 / 2 * Real.exp (t i) ≤ Real.exp (t j)) := by
  have he (i j : Fin n) (h : i < j) :
      (diagonal (Real.exp ∘ t) * unitUpper u) i j / Real.exp (t i) = u ⟨(i,j),h⟩ := by
    simp [diagonal_mul, unitUpper, qrEntry, h, Real.exp_ne_zero]
  simp only [reducedBlockShape, logUnitUpper_diag]
  apply and_congr_left
  intro _
  constructor
  · rintro h ⟨⟨i,j⟩,hij⟩
    rw [← he i j hij]
    exact h i j hij
  · intro h i j hij
    rw [he i j hij]
    exact h _
variable (t : Fin (k+l) → ℝ) (x : UpperPair k → ℝ) (y : UpperPair l → ℝ)
  (X : Matrix (Fin k) (Fin l) ℝ)
set_option maxHeartbeats 1100000 in
theorem twoBlockR_join (Y : Matrix (Fin k) (Fin l) ℝ) :
    twoBlockR k l (diagonal (Real.exp ∘ t) * unitUpper (joinUpper (x,y,Y))) =
      diagonal (Real.exp ∘ (fun i : Fin k => t (i.castAdd l))) * unitUpper x := by
  ext i j
  simp only [twoBlockR, of_apply, diagonal_mul, Function.comp_apply]
  exact congrArg (fun z => Real.exp (t (i.castAdd l)) * z)
    (Matrix.ext_iff.mpr (unitUpper_joinUpper x y Y) (.inl i) (.inl j))
set_option maxHeartbeats 1100000 in
theorem twoBlockS_join (Y : Matrix (Fin k) (Fin l) ℝ) :
    twoBlockS k l (diagonal (Real.exp ∘ t) * unitUpper (joinUpper (x,y,Y))) =
      diagonal (Real.exp ∘ (fun j : Fin l => t (j.natAdd k))) * unitUpper y := by
  ext i j
  simp only [twoBlockS, of_apply, diagonal_mul, Function.comp_apply]
  exact congrArg (fun z => Real.exp (t (i.natAdd k)) * z)
    (Matrix.ext_iff.mpr (unitUpper_joinUpper x y Y) (.inr i) (.inr j))
set_option maxHeartbeats 1100000 in
theorem twoBlockY_join (Y : Matrix (Fin k) (Fin l) ℝ) :
    twoBlockY k l (diagonal (Real.exp ∘ t) * unitUpper (joinUpper (x,y,Y))) =
      diagonal (Real.exp ∘ (fun i : Fin k => t (i.castAdd l))) * Y := by
  ext i j
  simp only [twoBlockY, of_apply, diagonal_mul, Function.comp_apply]
  exact congrArg (fun z => Real.exp (t (i.castAdd l)) * z)
    (Matrix.ext_iff.mpr (unitUpper_joinUpper x y Y) (.inl i) (.inr j))
set_option maxHeartbeats 1100000 in
theorem twoBlockX_join :
    twoBlockX k l (diagonal (Real.exp ∘ t) * unitUpper (joinUpper (x,y,unitUpper x * X))) = X := by
  rw [twoBlockX, twoBlockR_join, twoBlockY_join, ← Matrix.mul_assoc _ (unitUpper x) X,
    nonsing_inv_mul_cancel_left]
  rw [logUnitUpper_det, isUnit_iff_ne_zero]
  exact Real.exp_ne_zero _
set_option maxHeartbeats 1100000 in
theorem twoBlockReductionDomain_pullback (L D : ℝ) :
    diagonal (Real.exp ∘ t) * unitUpper (joinUpper (x,y,unitUpper x * X)) ∈
      twoBlockReductionDomain k l L D ↔
      reducedBlockShape (diagonal (Real.exp ∘ (fun i : Fin k => t (i.castAdd l))) * unitUpper x) ∧
      reducedBlockShape (diagonal (Real.exp ∘ (fun j : Fin l => t (j.natAdd k))) * unitUpper y) ∧
      X ∈ matrixCube (Fin k) (Fin l) ∧ (∀ i, |t i| ≤ L) ∧ |∑ i, t i| ≤ D := by
  simp only [twoBlockReductionDomain, Set.mem_ofPred, logUnitUpper_upper, logUnitUpper_diag,
    Real.exp_pos, implies_true, true_and, twoBlockR_join, twoBlockS_join, twoBlockX_join,
    logUnitUpper_det, Real.log_exp]
end
end Matrices
end
section -- TwoBlockDensity
open Finset Real
namespace Matrices
variable {k l : ℕ}
set_option maxHeartbeats 1100000 in
theorem split_upper_product {M : Type*} [CommMonoid M] (f : Fin (k+l) → Fin (k+l) → M) :
    (∏ i, ∏ j with i < j, f i j) =
    (∏ i : Fin k, ∏ j : Fin k with i < j, f (i.castAdd l) (j.castAdd l)) *
    (∏ i : Fin l, ∏ j : Fin l with i < j, f (Fin.natAdd k i) (Fin.natAdd k j)) *
    ∏ i : Fin k, ∏ j : Fin l, f (i.castAdd l) (Fin.natAdd k j) := by
  rw [← upperPair_product f, ← upperSplitIndex.prod_comp (fun a => f a.val.1 a.val.2),
    Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type, ← mul_assoc,
    ← upperPair_product (fun i j : Fin k => f (i.castAdd l) (j.castAdd l)),
    ← upperPair_product (fun i j : Fin l => f (Fin.natAdd k i) (Fin.natAdd k j))]
  rfl
set_option maxHeartbeats 1100000 in
theorem two_block_cross (a : Fin k → ℝ) (b : Fin l → ℝ) :
    (∏ i, ∏ j, a i / b j) = (∏ i, a i)^l / (∏ j, b j)^k := by
  simp only [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow]
set_option maxHeartbeats 1100000 in
theorem two_block_log_density_le (t : Fin (k+l) → ℝ) {D : ℝ} (hd : |∑ i, t i| ≤ D) :
    (∏ i, exp (t i))^(k+l) * (∏ i, ∏ j with i < j, exp (t i) / exp (t j)) ≤
    exp (((k+l : ℕ) : ℝ) * D) *
      ((∏ i : Fin k, ∏ j : Fin k with i < j, exp (t (i.castAdd l)) / exp (t (j.castAdd l))) *
       (∏ i : Fin l, ∏ j : Fin l with i < j, exp (t (Fin.natAdd k i)) / exp (t (Fin.natAdd k j))) *
       (exp (∑ i : Fin k, t (i.castAdd l))^l / exp (∑ j : Fin l, t (Fin.natAdd k j))^k)) := by
  have he := split_upper_product (fun i j => exp (t i) / exp (t j))
  rw [two_block_cross (fun i => exp (t (i.castAdd l))) (fun j => exp (t (Fin.natAdd k j))),
    ← exp_sum, ← exp_sum] at he
  rw [← he, ← exp_sum, ← exp_nat_mul]
  apply mul_le_mul_of_nonneg_right
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hd) (by positivity))
  · exact prod_nonneg fun i _ => prod_nonneg fun j _ => (div_pos (exp_pos _) (exp_pos _)).le
end Matrices
end
section -- FrobReindex
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem frob_submatrix_equiv {ι κ ι' κ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    (A : Matrix ι' κ' ℝ) (e : ι ≃ ι') (f : κ ≃ κ') :
    frob (A.submatrix e f) = frob A := by
  unfold frob
  congr 1
  change (∑ i : ι, ∑ j : κ, (A (e i) (f j))^2) = ∑ i : ι', ∑ j : κ', (A i j)^2
  have hi (i : ι) : (∑ j : κ, (A (e i) (f j))^2) = ∑ j : κ', (A (e i) j)^2 :=
    f.sum_comp (fun j => (A (e i) j)^2)
  rw [Finset.sum_congr rfl (fun i _ => hi i)]
  exact e.sum_comp (fun i => ∑ j : κ', (A i j)^2)
end Matrices
end
section -- FlagMultiplicity
namespace Matrices
open Matrix
open scoped ENNReal
noncomputable section
variable {r : ℕ} (m : Fin r → ℕ)
set_option maxHeartbeats 1100000 in
abbrev OrderedSquare (K : Type*) := Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) K
set_option maxHeartbeats 1100000 in
def orderedBlocks {K : Type*} (A : OrderedSquare m K) : BlockMat m K :=
  unpackBlock (m := m) (A.submatrix (orderedBlockIndex m) (orderedBlockIndex m))
end
end Matrices
end
section -- SectionInvariant
namespace Matrices
open Matrix Submodule
variable {ι : Type*} [Fintype ι]
set_option maxHeartbeats 1100000 in
theorem castRatVec_mulVec (A : Matrix ι ι ℤ) (x : ι → ℤ) :
    castRatVec ι (A *ᵥ x) = A.map (Int.castRingHom ℚ) *ᵥ castRatVec ι x := by
  ext i
  simp [castRatVec, Matrix.mulVec, dotProduct]
end Matrices
end
section -- UnimodularInvariant
namespace Matrices
open Matrix Submodule
variable {n r : ℕ} (P : Fin (r+1) → Submodule ℚ (Fin n → ℚ)) (A : Matrix (Fin n) (Fin n) ℤ)
set_option maxHeartbeats 1100000 in
theorem adapted_conjugate_zero (γ : GL (Fin n) ℤ) (level : Fin n → Fin r)
    (had : ∀ i : Fin (r+1),
      span ℚ ((fun j k => (γ k j : ℚ)) '' {j | (level j).val < i.val}) = P i)
    (hinv : ∀ i, (P i).map (A.map (Int.castRingHom ℚ)).toLin' ≤ P i)
    (i j : Fin n) (hij : level j < level i) :
    ((γ⁻¹).val * A * γ.val) i j = 0 := by
  let k := (level i).castSucc
  let f : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    (LinearMap.proj i).comp ((γ⁻¹).val.map (Int.castRingHom ℚ)).toLin'
  have hf : P k ≤ LinearMap.ker f := by
    rw [← had k]
    apply span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    have hne : i ≠ t := by
      intro he
      subst t
      exact lt_irrefl (level i).val ht
    change ((γ⁻¹).val.map (Int.castRingHom ℚ) *ᵥ castRatVec (Fin n) (fun u => γ u t)) i = 0
    rw [← castRatVec_mulVec]
    change (((γ⁻¹).val * γ.val) i t : ℚ) = 0
    simp [hne]
  have hc : castRatVec (Fin n) (fun u => γ u j) ∈ P k := by
    rw [← had k]
    exact subset_span ⟨j,hij,rfl⟩
  have he := hf (hinv k ⟨_,hc,rfl⟩)
  change ((γ⁻¹).val.map (Int.castRingHom ℚ) *ᵥ
    (A.map (Int.castRingHom ℚ) *ᵥ castRatVec (Fin n) (fun u => γ u j))) i = 0 at he
  rw [← castRatVec_mulVec, ← castRatVec_mulVec] at he
  rw [Matrix.mul_assoc]
  exact_mod_cast (show (((γ⁻¹).val * (A * γ.val)) i j : ℚ) = 0 from he)
end Matrices
end
section -- KernelSplit
namespace Matrices
open Polynomial
variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {A : Module.End K V} {f g : K[X]}
set_option maxHeartbeats 1100000 in
theorem primary_kernels_isCompl (hc : IsCoprime f g) (h : aeval A (f * g) = 0) :
    IsCompl (LinearMap.ker (aeval A f)) (LinearMap.ker (aeval A g)) := by
  refine ⟨disjoint_ker_aeval_of_isCoprime A hc, ?_⟩
  rw [codisjoint_iff, sup_ker_aeval_eq_ker_aeval_mul_of_coprime A hc, h, LinearMap.ker_zero]
set_option maxHeartbeats 1100000 in
theorem primary_kernel_eq_range (hc : IsCoprime f g) (h : aeval A (f * g) = 0) :
    LinearMap.ker (aeval A f) = LinearMap.range (aeval A g) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hx
    obtain ⟨u, v, huv⟩ := hc
    refine ⟨aeval A v x, ?_⟩
    rw [mul_comm v g] at huv
    have H := congrArg (fun p : K[X] => aeval A p x) huv
    simpa only [map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply,
      hx, map_zero, zero_add, Module.End.one_apply] using H
  · rintro ⟨y, rfl⟩
    rw [← Module.End.mul_apply, ← map_mul, h]
    rfl
end Matrices
end
section -- Cofactor
namespace Matrices
open Matrix Polynomial
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
set_option maxHeartbeats 1100000 in
theorem polynomial_difference (A : Matrix ι ι K) (p : K[X]) :
    ∃ D : Matrix ι ι K[X], scalar ι p - C.mapMatrix (aeval A p) = D * A.charmatrix := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨0, ?_⟩
    rw [zero_mul, sub_eq_zero, aeval_C, Algebra.algebraMap_eq_smul_one,
        smul_one_eq_diagonal, scalar_apply, RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
  | add p q hp hq =>
    obtain ⟨D,hD⟩ := hp
    obtain ⟨E,hE⟩ := hq
    refine ⟨D+E, ?_⟩
    rw [map_add, map_add, map_add, add_mul, ← hD, ← hE]
    abel
  | monomial n a ih =>
    obtain ⟨D,hD⟩ := ih
    let B := C.mapMatrix (aeval A (C a * X ^ n))
    refine ⟨(X : K[X]) • D + B, ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval A), aeval_X,
      map_mul C.mapMatrix, add_mul, Matrix.smul_mul, ← hD]
    change scalar ι (C a * X ^ n) * scalar ι (X : K[X]) - B * C.mapMatrix A =
      (X : K[X]) • (scalar ι (C a * X ^ n) - B) + B * (scalar ι (X : K[X]) - C.mapMatrix A)
    rw [Matrix.mul_sub, scalar_apply X, ← smul_one_eq_diagonal, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one, smul_sub]
    abel
set_option maxHeartbeats 1100000 in
theorem cofactor_dvd (A : Matrix ι ι K) {p q : K[X]}
    (hp : p ≠ 0) (ha : aeval A p = 0) (hc : A.charpoly = p*q) (i j : ι) :
    q ∣ A.charmatrix.adjugate i j := by
  obtain ⟨D,hD⟩ := polynomial_difference A p
  rw [ha, map_zero, sub_zero, scalar_apply, ← smul_one_eq_diagonal] at hD
  have he := congrArg (fun M => M * A.charmatrix.adjugate) hD
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, mul_adjugate,
      Matrix.mul_smul, Matrix.mul_one, ← Matrix.charpoly, hc] at he
  have e := congrArg (fun M => M i j) he
  change p * A.charmatrix.adjugate i j = p * q * D i j at e
  rw [mul_assoc] at e
  exact ⟨D i j, mul_left_cancel₀ hp e⟩
end Matrices
end
section -- KernelDim
namespace Matrices
open Polynomial
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {A : Module.End K V} {f g : K[X]}
set_option maxHeartbeats 1100000 in
theorem maps_ker_aeval (A : Module.End K V) (f : K[X]) :
    ∀ x ∈ LinearMap.ker (aeval A f), A x ∈ LinearMap.ker (aeval A f) := by
  intro x hx
  have hc : aeval A f * A = A * aeval A f := by
    simpa only [map_mul, aeval_X] using congrArg (aeval A) (mul_comm f X)
  rw [LinearMap.mem_ker, ← Module.End.mul_apply, hc, Module.End.mul_apply,
    LinearMap.mem_ker.mp hx, map_zero]
set_option maxHeartbeats 1100000 in
theorem restrict_aeval_apply {P : Submodule K V} (h : ∀ x ∈ P, A x ∈ P)
    (p : K[X]) (x : P) :
    (↑(aeval (A.restrict h) p x) : V) = aeval A p (x : V) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial n c =>
    have hn : (↑((A.restrict h ^ n) x) : V) = (A ^ n) (x : V) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
          LinearMap.coe_restrict_apply, ih]
    simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, hn]
set_option maxHeartbeats 1100000 in
theorem ker_restriction_annihilated (A : Module.End K V) (f : K[X]) :
    aeval (A.restrict (maps_ker_aeval A f)) f = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [restrict_aeval_apply]
  exact LinearMap.mem_ker.mp x.property
variable [FiniteDimensional K V]
set_option maxHeartbeats 1100000 in
theorem charpoly_dvd_pow_of_annihilated (ha : aeval A f = 0) :
    A.charpoly ∣ f ^ Module.finrank K V := by
  classical
  let b := Module.Free.chooseBasis K V
  let M := LinearMap.toMatrix b b A
  have hM : aeval M f = 0 := by
    change aeval (LinearMap.toMatrixAlgEquiv b A) f = 0
    rw [aeval_algHom_apply, ha, map_zero]
  obtain ⟨D, hD⟩ := polynomial_difference M f
  rw [hM, map_zero, sub_zero, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hD
  have hd := congrArg Matrix.det hD
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Matrix.det_mul,
    ← Matrix.charpoly, LinearMap.charpoly_toMatrix, ← Module.finrank_eq_card_chooseBasisIndex] at hd
  exact ⟨D.det, hd.trans (mul_comm _ _)⟩
set_option maxHeartbeats 1100000 in
theorem charpoly_product_restrictions {P Q : Submodule K V}
    (hc : IsCompl P Q) (hP : ∀ x ∈ P, A x ∈ P) (hQ : ∀ x ∈ Q, A x ∈ Q) :
    A.charpoly = (A.restrict hP).charpoly * (A.restrict hQ).charpoly := by
  let e := P.prodEquivOfIsCompl Q hc
  have he : (A.restrict hP).prodMap (A.restrict hQ) = e.symm.conj A := by
    apply LinearMap.ext
    intro x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.eq_symm_apply]
    simp only [e, Submodule.coe_prodEquivOfIsCompl', LinearMap.prodMap_apply,
      LinearMap.coe_restrict_apply, map_add]
  rw [← e.symm.charpoly_conj A, ← he, LinearMap.charpoly_prodMap]
set_option maxHeartbeats 1100000 in
theorem primary_restriction_associated (hc : IsCoprime f g) (hchar : A.charpoly = f*g) :
    Associated (A.restrict (maps_ker_aeval A f)).charpoly f := by
  have ha : aeval A (f * g) = 0 := by rw [← hchar, LinearMap.aeval_self_charpoly]
  have hcomp := primary_kernels_isCompl hc ha
  have he := charpoly_product_restrictions hcomp (maps_ker_aeval A f) (maps_ker_aeval A g)
  rw [hchar] at he
  have hf := charpoly_dvd_pow_of_annihilated (ker_restriction_annihilated A f)
  have hg := charpoly_dvd_pow_of_annihilated (ker_restriction_annihilated A g)
  apply associated_of_dvd_dvd
  · apply (hc.pow_left.of_isCoprime_of_dvd_left hf).dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_right _ _
  · apply (hc.pow_right.of_isCoprime_of_dvd_right hg).dvd_of_dvd_mul_right
    rw [← he]
    exact dvd_mul_right _ _
set_option maxHeartbeats 1100000 in
theorem primary_restriction_charpoly (hc : IsCoprime f g) (hchar : A.charpoly = f*g)
    (hf : f.Monic) :
    (A.restrict (maps_ker_aeval A f)).charpoly = f :=
  eq_of_monic_of_associated (LinearMap.charpoly_monic _) hf
    (primary_restriction_associated hc hchar)
set_option maxHeartbeats 1100000 in
theorem primary_kernel_finrank (hc : IsCoprime f g) (hchar : A.charpoly = f*g) :
    Module.finrank K (LinearMap.ker (aeval A f)) = f.natDegree := by
  have ha := primary_restriction_associated hc hchar
  have hne := (LinearMap.charpoly_monic (A.restrict (maps_ker_aeval A f))).ne_zero
  rw [← LinearMap.charpoly_natDegree (A.restrict (maps_ker_aeval A f))]
  exact le_antisymm (natDegree_le_of_dvd ha.dvd (ha.ne_zero_iff.mp hne))
    (natDegree_le_of_dvd ha.symm.dvd hne)
end Matrices
end
section -- FlagDiagonalCoprime
namespace Matrices
open Matrix Polynomial Submodule Module
noncomputable section
variable {r n : ℕ}
set_option maxHeartbeats 1100000 in
def flagLevel (m : Fin r → ℕ) (j : Fin (∑ i, m i)) : Fin r := ((orderedBlockIndex m).symm j).1
set_option maxHeartbeats 1100000 in
def HasFlagColumns (m : Fin r → ℕ) (γ : GL (Fin (∑ i, m i)) ℤ)
    (W : ℕ → Submodule ℚ (Fin (∑ i, m i) → ℚ)) : Prop :=
  ∀ i : Fin (r+1), span ℚ ((fun j k => (γ k j : ℚ)) ''
    {j | (flagLevel m j).val < i.val}) = W i.val
variable (m : Fin r → ℕ) (A : OrderedSquare m ℤ) (γ : GL (Fin (∑ i, m i)) ℤ)
    (f : Fin r → ℚ[X])
end
end Matrices
end
section -- FlagPrefixDet
namespace Matrices
open Matrix Module Submodule InnerProductSpace MeasureTheory
noncomputable section
variable {n r : ℕ}
set_option maxHeartbeats 1100000 in
theorem unimodular_prefix_det (γ : GL (Fin n) ℤ) (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ i j, i ≤ j → p j → p i) (W : Submodule ℚ (Fin n → ℚ))
    (h : span ℚ ((fun j k => (γ k j : ℚ)) '' {j | p j}) = W) :
    (∏ j with p j, |qrUpper (integralGLMap _ γ).val j j|) = rationalHeight W := by
  let V := euclideanSpan W
  let s := {j | p j}
  let b := integralColumns γ
  have hb : span ℝ (b '' s) = V := integralColumns_prefix γ _ _ h
  have hv : ∀ j : s, b j.val ∈ V := fun j => hb ▸ subset_span ⟨j.val,j.property,rfl⟩
  let v : s → V := fun j => ⟨b j.val,hv j⟩
  have hl : LinearIndependent ℝ v :=
    LinearIndependent.of_comp V.subtype (b.linearIndependent.comp _ Subtype.val_injective)
  have he : V.subtype ∘ v = s.domRestrict b := rfl
  have hs : span ℤ (Set.range v) = euclideanSection W := by
    let f := V.subtype.restrictScalars ℤ
    have hm : (span ℤ (Set.range v)).map f =
        euclideanIntegerLattice n ⊓ V.restrictScalars ℤ := by
      rw [Submodule.map_span,← Set.range_comp,show f ∘ v = s.domRestrict b from he,
        Set.range_domRestrict,int_prefix_span,hb,integralColumns_full]
    ext x
    have hi : Function.Injective f := Subtype.val_injective
    have hh := Submodule.comap_map_eq_of_injective hi (span ℤ (Set.range v))
    rw [← hh,hm]
    exact ⟨fun hx => hx.1,fun hx => ⟨hx,x.property⟩⟩
  have hd : Fintype.card s = finrank ℝ V := by
    rw [← hb,← Set.range_domRestrict]
    exact (finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)).symm
  have hu (j : s) : qrQ b j.val ∈ V := by
    apply Submodule.smul_mem
    rw [← hb]
    apply span_mono (Set.image_mono (show Set.Iic j.val ⊆ s from fun i hi => hp _ _ hi j.property))
    exact gramSchmidt_mem_span ℝ b le_rfl
  let u : s → V := fun i => ⟨qrQ b i.val,hu i⟩
  have ho : Orthonormal ℝ u := by
    constructor
    · exact fun i => (qrQ_orthonormal _ b.linearIndependent).1 i.val
    · exact fun _ _ hne => (qrQ_orthonormal _ b.linearIndependent).2 (fun hh => hne (Subtype.ext hh))
  let e := OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank' hd).ge
  have hr (i j : s) : e.toBasis.toMatrix v i j = qrR b i.val j.val := by
    rw [Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,
      show e i = u i by simp [e]]
    rfl
  have ht : (e.toBasis.toMatrix v).IsUpperTriangular := by
    intro i j hji
    rw [hr]
    exact qrR_upper b hji
  let a := basisOfLinearIndependentOfCardEqFinrank' v hl hd
  have ha : ⇑a = v := by simp [a]
  have hev : volume.real (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume),
      measureReal_def,OrthonormalBasis.coe_toBasis,e.volume_parallelepiped,ENNReal.toReal_one]
  have heq : span ℤ (Set.range a) = euclideanSection W := by rw [ha,hs]
  have heq' : qrUpper (integralGLMap _ γ).val = qrR b := by
    unfold qrUpper
    exact congrArg qrR (funext fun j => (integralColumns_apply γ j).symm)
  rw [rationalHeight,heq']
  rw [← heq,ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain a volume),
    ZSpan.measureReal_fundamentalDomain a volume e.toBasis,hev,mul_one,ha,Basis.det_apply,
    Matrix.det_of_isUpperTriangular ht,Finset.abs_prod]
  simp only [hr]
  exact Finset.prod_subtype (Finset.univ.filter p) (by simp [s]) _
set_option maxHeartbeats 1100000 in
theorem flag_prefix_det (m : Fin (r+1) → ℕ) (γ : GL (Fin (∑ i, m i)) ℤ)
    (W : ℕ → Submodule ℚ (Fin (∑ i, m i) → ℚ)) (h : HasFlagColumns m γ W) (i : Fin r) :
    (∏ j with flagLevel m j < i.succ, |qrUpper (integralGLMap _ γ).val j j|) =
      rationalHeight (W i.succ.val) := by
  apply unimodular_prefix_det γ _ _ _ (h i.succ.castSucc)
  intro j k hjk hk
  apply lt_of_le_of_lt _ hk
  by_contra! hkj
  have hh := orderedBlockIndex_between m hkj ((orderedBlockIndex m).symm k).2
    ((orderedBlockIndex m).symm j).2
  unfold flagLevel at hh
  simp at hh
  exact hjk.not_gt hh
end
end Matrices
end
section -- AveragingNeighborhood
namespace Matrices
open Matrix MeasureTheory
set_option maxHeartbeats 1100000 in
open scoped Matrix.Norms.Operator in
theorem realGL_open_val (n : ℕ) :
    IsOpenMap (fun g : GL (Fin n) ℝ => g.val) := Units.isOpenMap_val
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 1100000 in
theorem averaging_neighborhood (n : ℕ) :
    ∃ Ω : Set (Matrix (Fin n) (Fin n) ℝ), IsOpen Ω ∧ 1 ∈ Ω ∧
      0 < matrixVolume (Fin n) (Fin n) Ω ∧ matrixVolume (Fin n) (Fin n) Ω ≠ ⊤ ∧
      (∀ X ∈ Ω, IsUnit X ∧ ‖X‖ < 2 ∧ ‖X⁻¹‖ < 2) ∧
      Pairwise (fun g h : GL (Fin n) ℤ =>
        Disjoint ((· * (integralGLMap n g).val) '' Ω) ((· * (integralGLMap n h).val) '' Ω)) := by
  obtain ⟨U,hu,h1,hd⟩ := integralGL_disjoint_translates n
  let V := {g : GL (Fin n) ℝ | ‖g.val‖ < 2 ∧ ‖g⁻¹.val‖ < 2}
  have hv : IsOpen V := (isOpen_lt Units.continuous_val.norm continuous_const).inter
    (isOpen_lt Units.continuous_coe_inv.norm continuous_const)
  have hn : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ < 2 := by
    apply (Matrix.norm_lt_iff (by norm_num : (0 : ℝ) < 2)).mpr
    intro i j
    rw [Matrix.one_apply]
    split <;> norm_num
  let Ω := (fun g : GL (Fin n) ℝ => g.val) '' (U ∩ V)
  have ho : IsOpen Ω := realGL_open_val n _ (hu.inter hv)
  have hi : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ Ω := ⟨1,⟨h1,hn,by simpa using hn⟩,rfl⟩
  have hb : ∀ X ∈ Ω, IsUnit X ∧ ‖X‖ < 2 ∧ ‖X⁻¹‖ < 2 := by
    rintro _ ⟨g,⟨_,hg⟩,rfl⟩
    exact ⟨g.isUnit,hg.1,by rw [Matrix.inv_eq_right_inv g.val_inv]; exact hg.2⟩
  refine ⟨Ω,ho,hi,ho.measure_pos _ ⟨1,hi⟩,?_,hb,?_⟩
  · have hs : Ω ⊆ {X : Matrix (Fin n) (Fin n) ℝ | ∀ i j, X i j ∈ Set.Icc (-2 : ℝ) 2} := by
      intro X hx i j
      have hh := (Matrix.norm_lt_iff (by norm_num : (0 : ℝ) < 2)).mp (hb X hx).2.1 i j
      rw [Real.norm_eq_abs] at hh
      exact abs_le.mp hh.le
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono hs)
    rw [matrixVolume_box]
    simp only [Real.volume_Icc]
    exact ENNReal.prod_lt_top fun _ _ => ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
  · intro g h hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ ⟨_,⟨y,hy,rfl⟩,he⟩
    exact Set.disjoint_left.mp (hd hne) ⟨x,hx.1,rfl⟩ ⟨y,hy.1,Units.ext he⟩
end Matrices
end
section -- UnimodularMeasure
namespace Matrices
open MeasureTheory
open scoped Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 1100000 in
theorem right_unimodular_preserving {S : Matrix ι ι ℝ} (h : |S.det| = 1) :
    MeasurePreserving (fun X : Matrix ι ι ℝ => X * S) (matrixVolume ι ι) (matrixVolume ι ι) := by
  have hs : S.det ≠ 0 := by intro hh; simp [hh] at h
  have hm : Measurable (fun X : Matrix ι ι ℝ => X * S) := by
    simpa [matrix_transport] using (matrix_transport (1 : Matrix ι ι ℝ) S).continuous_of_finiteDimensional.measurable
  refine ⟨hm, ?_⟩
  apply Measure.ext
  intro K hK
  rw [Measure.map_apply hm hK]
  have he := matrix_transport_preimage (matrixVolume ι ι) (R := 1) (by simp) hs K
  simpa [matrix_transport, h] using he
end Matrices
end
section -- UnfoldTranslates
namespace Matrices
open MeasureTheory
open scoped ENNReal
variable {E Γ : Type*} [MeasurableSpace E] [Countable Γ]
    {μ : Measure E} {e : Γ → E ≃ᵐ E} {Ω : Set E} {f : E → ℝ≥0∞}
set_option maxHeartbeats 1100000 in
theorem unfold_translates (he : ∀ i, MeasurePreserving (e i) μ μ)
    (hΩ : MeasurableSet Ω)
    (hd : Pairwise fun i j => Disjoint (e i '' Ω) (e j '' Ω)) (hf : Measurable f) :
    (∫⁻ x in Ω, ∑' i, f (e i x) ∂μ) = ∫⁻ x in ⋃ i, e i '' Ω, f x ∂μ := by
  rw [lintegral_tsum (f := fun i x => f (e i x))
      (fun i => (hf.comp (e i).measurable).aemeasurable),
    lintegral_iUnion (s := fun i => e i '' Ω)
      (fun i => (e i).measurableEmbedding.measurableSet_image' hΩ) hd]
  exact tsum_congr fun i => (he i).setLIntegral_comp_emb (e i).measurableEmbedding f Ω
end Matrices
end
section -- IncidenceAverage
namespace Matrices
open MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 1100000 in
theorem incidence_average {E Γ : Type*} [MeasurableSpace E] [Countable Γ]
    {μ : Measure E} {e : Γ → E ≃ᵐ E} {Ω D : Set E} {f : E → ℝ≥0∞}
    (he : ∀ i, MeasurePreserving (e i) μ μ) (hΩ : MeasurableSet Ω)
    (hd : Pairwise fun i j => Disjoint (e i '' Ω) (e j '' Ω))
    (hD : MeasurableSet D) (hf : Measurable f) {c : ℝ≥0∞}
    (hc : ∀ x ∈ Ω, c ≤ ∑' i, D.indicator f (e i x)) :
    c * μ Ω ≤ ∫⁻ y in D, f y ∂μ := by
  calc
    _ = ∫⁻ x in Ω, c ∂μ := by simp
    _ ≤ ∫⁻ x in Ω, ∑' i, D.indicator f (e i x) ∂μ := setLIntegral_mono' hΩ hc
    _ = ∫⁻ x in ⋃ i, e i '' Ω, D.indicator f x ∂μ :=
      unfold_translates he hΩ hd (hf.indicator hD)
    _ ≤ ∫⁻ x, D.indicator f x ∂μ := by simpa using (lintegral_mono_set (f := D.indicator f) (μ := μ) (Set.subset_univ (⋃ i, e i '' Ω)))
    _ = _ := lintegral_indicator hD f
end Matrices
end
section -- IntegerIncidenceAverage
namespace Matrices
open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem integralGLMap_abs_det (γ : GL (Fin n) ℤ) :
    |(integralGLMap n γ).val.det| = 1 := by
  have hd : IsUnit γ.val.det := γ.val.isUnit_iff_isUnit_det.mp γ.isUnit
  change |(γ.val.map (Int.cast : ℤ → ℝ)).det| = 1
  rw [← Int.cast_det, ← Int.cast_abs, Int.isUnit_iff_abs_eq.mp hd, Int.cast_one]
set_option maxHeartbeats 1100000 in
noncomputable def integralRightEquiv (γ : GL (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℝ ≃ᵐ Matrix (Fin n) (Fin n) ℝ where
  toFun X := X * (integralGLMap n γ).val
  invFun X := X * (integralGLMap n γ⁻¹).val
  left_inv X := by simp [Matrix.mul_assoc]
  right_inv X := by simp [Matrix.mul_assoc]
  measurable_toFun := (right_unimodular_preserving (integralGLMap_abs_det γ)).measurable
  measurable_invFun := (right_unimodular_preserving (integralGLMap_abs_det γ⁻¹)).measurable
set_option maxHeartbeats 1100000 in
theorem integralRightEquiv_preserving (γ : GL (Fin n) ℤ) :
    MeasurePreserving (integralRightEquiv γ) (matrixVolume (Fin n) (Fin n))
      (matrixVolume (Fin n) (Fin n)) :=
  right_unimodular_preserving (integralGLMap_abs_det γ)
set_option maxHeartbeats 1100000 in
theorem integer_incidence_average (n : ℕ) :
    ∃ Ω : Set (Matrix (Fin n) (Fin n) ℝ), IsOpen Ω ∧ 1 ∈ Ω ∧
      0 < matrixVolume (Fin n) (Fin n) Ω ∧ matrixVolume (Fin n) (Fin n) Ω ≠ ⊤ ∧
      (∀ X ∈ Ω, IsUnit X ∧ ‖X‖ < 2 ∧ ‖X⁻¹‖ < 2) ∧
      ∀ {D : Set (Matrix (Fin n) (Fin n) ℝ)} {f : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞}
        {c : ℝ≥0∞}, MeasurableSet D → Measurable f →
        (∀ X ∈ Ω, c ≤ ∑' γ : GL (Fin n) ℤ, D.indicator f (X * (integralGLMap n γ).val)) →
        c * matrixVolume (Fin n) (Fin n) Ω ≤ ∫⁻ y in D, f y ∂matrixVolume (Fin n) (Fin n) := by
  obtain ⟨Ω,ho,h1,hp,hf,hb,hd⟩ := averaging_neighborhood n
  refine ⟨Ω,ho,h1,hp,hf,hb,?_⟩
  intro D f c hD hm hc
  have : Countable (Matrix (Fin n) (Fin n) ℤ) := inferInstanceAs (Countable (Fin n → Fin n → ℤ))
  have : Countable (GL (Fin n) ℤ) := Function.Injective.countable Units.val_injective
  exact incidence_average (e := integralRightEquiv) integralRightEquiv_preserving
    ho.measurableSet hd hD hm hc
end Matrices
end
section -- FlagEntryQR
namespace Matrices
open Matrix Module Submodule
noncomputable section
variable {n r : ℕ}
set_option maxHeartbeats 1100000 in
theorem integral_qr_decomp (γ : GL (Fin n) ℤ) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Qᵀ * Q = 1 ∧
      (integralGLMap _ γ).val = Q * qrUpper (integralGLMap _ γ).val := by
  let b := integralColumns γ
  let d := EuclideanSpace.basisFun (Fin n) ℝ
  let e := OrthonormalBasis.mk (qrQ_orthonormal _ b.linearIndependent)
    ((qrQ_orthonormal _ b.linearIndependent).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp)).ge
  have ht : e.toBasis.toMatrix b = qrUpper (integralGLMap _ γ).val := by
    unfold qrUpper
    rw [show (fun j => WithLp.toLp 2 ((integralGLMap _ γ).val.col j)) = ⇑b from
      funext fun j => (integralColumns_apply γ j).symm]
    ext i j
    rw [Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,
      show e i = qrQ b i by simp [e]]
    rfl
  refine ⟨d.toBasis.toMatrix e.toBasis,
    (mem_orthogonalGroup_iff' _ ℝ).mp (d.toMatrix_orthonormalBasis_mem_orthogonal e),?_⟩
  rw [← ht,Basis.toMatrix_mul_toMatrix]
  ext i j
  rw [Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply]
  simp [d,b,integralColumns_apply]
set_option maxHeartbeats 1100000 in
theorem integral_qr_det (γ : GL (Fin n) ℤ) :
    |(qrUpper (integralGLMap _ γ).val).det| = 1 := by
  obtain ⟨Q,hQ,h⟩ := integral_qr_decomp γ
  have hh := congrArg Matrix.det hQ
  rw [det_mul,det_transpose,det_one] at hh
  have hq : |Q.det| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, sq,hh,Real.sqrt_one]
  have hu := integralGLMap_abs_det γ
  conv_lhs at hu => arg 1; arg 1; rw [h]
  rwa [det_mul,abs_mul,hq,one_mul] at hu
set_option maxHeartbeats 1100000 in
theorem flagLevel_mono (m : Fin r → ℕ) : Monotone (flagLevel m) := by
  intro j k hjk
  by_contra! hkj
  have hh := orderedBlockIndex_between m hkj ((orderedBlockIndex m).symm k).2
    ((orderedBlockIndex m).symm j).2
  unfold flagLevel at hh
  simp at hh
  exact hjk.not_gt hh
set_option maxHeartbeats 1100000 in
theorem flagLevel_fiber (m : Fin r → ℕ) (i : Fin r) :
    (Finset.univ.filter (fun u => flagLevel m u = i)).card = m i := by
  have h := (orderedBlockIndex m).sum_comp (fun j => if flagLevel m j = i then 1 else (0:ℕ))
  rw [Fintype.sum_sigma] at h
  rw [show (Finset.univ.filter (fun u => flagLevel m u = i)).card =
    ∑ u with flagLevel m u = i, (1:ℕ) by simp, Finset.sum_filter]
  simpa [flagLevel, Finset.sum_filter] using h.symm
set_option maxHeartbeats 1100000 in
def flagIntMatrix (l : Fin n → Fin r) (γ : GL (Fin n) ℤ) (z : FlagEntry l → ℤ) :=
  γ.val * entryMat l z * (γ⁻¹).val
set_option maxHeartbeats 1100000 in
theorem flagIntMatrix_norm {l : Fin n → Fin r} (hl : Monotone l)
    (γ : GL (Fin n) ℤ) (z : FlagEntry l → ℤ) :
    let R := qrUpper (integralGLMap _ γ).val
    frob ((flagIntMatrix l γ z).map (Int.castRingHom ℝ)) =
      ‖WithLp.toLp 2 (flagEntryTransport l R R⁻¹ *ᵥ fun a => (z a : ℝ))‖ := by
  intro R
  have hR : R.IsUpperTriangular := fun {_ _} h => qrR_upper _ h
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr (abs_ne_zero.mp ((integral_qr_det γ) ▸ one_ne_zero))
  let : Invertible R := (R.isUnit_iff_isUnit_det.mpr hu).invertible
  have hs : R⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hR
  have he : (entryMat l z).map (Int.castRingHom ℝ) = entryMat l (fun a => (z a : ℝ)) := by
    ext i j
    by_cases h : l i ≤ l j <;> simp [entryMat,h]
  have hγ := congrArg (fun u : GL (Fin n) ℝ => u.val) ((integralGLMap n).map_inv γ)
  change ((γ⁻¹).val.map (Int.castRingHom ℝ)) = ((integralGLMap n γ)⁻¹).val at hγ
  rw [← entryMat_norm, entryMat_transport l hl hR hs, flagIntMatrix, Matrix.map_mul,
    Matrix.map_mul, he,hγ, ← Matrix.inv_eq_left_inv (Units.inv_mul (integralGLMap n γ))]
  obtain ⟨Q,hQ,h⟩ := integral_qr_decomp γ
  change frob ((integralGLMap n γ).val * _ * _) = _
  rw [h,conjugate_frob_left_orthogonal _ _ hQ]
end
end Matrices
end
section -- FrameRadius
namespace Matrices
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem frame_radius (v : Module.Basis (Fin n) ℝ E) (x : E) :
    ∃ z ∈ Submodule.span ℤ (Set.range v), ‖x - z‖ ≤ (∑ i, ‖v i‖) / 2 := by
  let c (i : Fin n) : ℤ := round (v.repr x i)
  refine ⟨∑ i, c i • v i, ?_, ?_⟩
  · exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  · have hrepr : x - ∑ i, c i • v i =
        ∑ i, (v.repr x i - (c i : ℝ)) • v i := by
      simp only [sub_smul, Finset.sum_sub_distrib, v.sum_repr, Int.cast_smul_eq_zsmul]
    rw [hrepr]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (abs_sub_round _) (norm_nonneg _)).trans
      (le_of_eq (by ring))
end Matrices
end
section -- FrameLast
namespace Matrices.ReducedFrame
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {v w : Fin n → E} {u : Fin n → Fin n → ℝ}
set_option maxHeartbeats 1100000 in
theorem inner_column (h : ReducedFrame v w u) (j i : Fin n) :
    inner ℝ (w j) (v i) = u j i * ‖w j‖ ^ 2 := by
  rw [h.repr i, inner_sum, Finset.sum_eq_single j]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  · intro k _ hkj
    rw [real_inner_smul_right, h.orth j k (Ne.symm hkj), mul_zero]
  · simp
set_option maxHeartbeats 1100000 in
theorem coordinate_bound (h : ReducedFrame v w u) (c : Fin n → ℤ) (j : Fin n) :
    |∑ i, (c i : ℝ) * u j i| * ‖w j‖ ≤ ‖∑ i, c i • v i‖ := by
  have he : inner ℝ (w j) (∑ i, c i • v i) =
      (∑ i, (c i : ℝ) * u j i) * ‖w j‖ ^ 2 := by
    rw [inner_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, h.inner_column, mul_assoc]
  have hb := abs_real_inner_le_norm (w j) (∑ i, c i • v i)
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg ‖w j‖), sq, ← mul_assoc, mul_comm ‖w j‖] at hb
  exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr (h.nz j))
set_option maxHeartbeats 1100000 in
theorem norm_le_of_last_nonzero (h : ReducedFrame v w u) (c : Fin n → ℤ) (j : Fin n)
    (hj : c j ≠ 0) (hlast : ∀ i, j < i → c i = 0) :
    ‖w j‖ ≤ ‖∑ i, c i • v i‖ := by
  refine le_trans ?_ (h.coordinate_bound c j)
  rw [Finset.sum_eq_single j]
  · rw [h.diag j, mul_one]
    have h1 : (1 : ℝ) ≤ |(c j : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le]
      exact Int.one_le_abs hj
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  · intro i _ hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [h.lower j i hlt, mul_zero]
    · rw [hlast i hgt, Int.cast_zero, zero_mul]
  · simp
end Matrices.ReducedFrame
end
section -- FrameMinima
namespace Matrices.ReducedFrame
open Submodule Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {v w : Fin n → E} {u : Fin n → Fin n → ℝ}
set_option maxHeartbeats 1100000 in
theorem mem_prefix_of_small (h : ReducedFrame v w u) (j : Fin n) {x : E}
    (hx : x ∈ span ℤ (Set.range v)) (hs : 2^n * ‖x‖ < ‖w j‖) :
    x ∈ span ℝ (Set.range fun i : Fin j.val => v (Fin.castLE (Nat.le_of_lt j.isLt) i)) := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
  let s := Finset.univ.filter (fun i => c i ≠ 0)
  have hc : ∀ i, c i ≠ 0 → i < j := by
    intro i hi
    have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    let m := s.max' ⟨i,his⟩
    have hmm : m ∈ s := Finset.max'_mem _ _
    have hl : ∀ a, m < a → c a = 0 := by
      intro a ha
      by_contra hn
      exact ha.not_ge (Finset.le_max' s a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
    by_contra hn
    have hm : j ≤ m := (le_of_not_gt hn).trans (Finset.le_max' s i his)
    apply hs.not_ge
    refine (h.norm_w_le hm).trans ?_
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
      (h.norm_le_of_last_nonzero c m (Finset.mem_filter.mp hmm).2 hl)
      (norm_nonneg _) (by positivity)
  apply Submodule.sum_mem
  intro i _
  by_cases hi : c i = 0
  · rw [hi,zero_smul]; exact zero_mem _
  rw [← Int.cast_smul_eq_zsmul ℝ]
  apply Submodule.smul_mem
  exact subset_span ⟨⟨i.val,hc i hi⟩,rfl⟩
set_option maxHeartbeats 1100000 in
theorem small_span_rank [Module.Finite ℝ E] (h : ReducedFrame v w u) (j : Fin n) :
    finrank ℝ (span ℝ {x : E | x ∈ span ℤ (Set.range v) ∧ 2^n * ‖x‖ < ‖w j‖}) ≤ j.val := by
  let b := fun i : Fin j.val => v (Fin.castLE (Nat.le_of_lt j.isLt) i)
  have hs : span ℝ {x : E | x ∈ span ℤ (Set.range v) ∧ 2^n * ‖x‖ < ‖w j‖} ≤
      span ℝ (Set.range b) := span_le.mpr fun _ hx => h.mem_prefix_of_small j hx.1 hx.2
  exact (Submodule.finrank_mono hs).trans (by simpa only [Fintype.card_fin] using (show finrank ℝ (span ℝ (Set.range b)) ≤ Fintype.card (Fin j.val) from finrank_range_le_card (R := ℝ) b))
set_option maxHeartbeats 1100000 in
theorem large_span_rank [Module.Finite ℝ E] (h : ReducedFrame v w u)
    (hv : LinearIndependent ℝ v) (j : Fin n) :
    j.val + 1 ≤ finrank ℝ (span ℝ {x : E | x ∈ span ℤ (Set.range v) ∧
      ‖x‖ ≤ n * (2:ℝ)^n * (2:ℝ)^n * ‖w j‖}) := by
  let f : Fin (j.val+1) → Fin n := Fin.castLE j.isLt
  have hf : Function.Injective f := by intro i k he; exact Fin.ext (congrArg (fun z : Fin n => z.val) he)
  have he : finrank ℝ (span ℝ (Set.range (v ∘ f))) = j.val+1 := by
    simpa using finrank_span_eq_card (hv.comp f hf)
  refine he.ge.trans (Submodule.finrank_mono (span_mono ?_))
  rintro _ ⟨i,rfl⟩
  refine ⟨subset_span (Set.mem_range_self _), (h.norm_v_le (f i)).trans ?_⟩
  have hij : f i ≤ j := Nat.le_of_lt_succ i.isLt
  rw [mul_assoc (↑n * (2:ℝ)^n)]
  exact mul_le_mul_of_nonneg_left ((h.norm_w_le hij).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
      (norm_nonneg _))) (by positivity)
end Matrices.ReducedFrame
end
section -- Successive
namespace Matrices
open Submodule Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {v w : Fin n → E} {u : Fin n → Fin n → ℝ}
set_option maxHeartbeats 1100000 in
noncomputable def successive (L : Submodule ℤ E) (i : ℕ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ i+1 ≤ finrank ℝ (span ℝ {x : E | x ∈ L ∧ ‖x‖ ≤ r})}
set_option maxHeartbeats 1100000 in
theorem ReducedFrame.minima (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v)
    (j : Fin n) :
    ‖w j‖ / 2^n ≤ successive (span ℤ (Set.range v)) j.val ∧
    successive (span ℤ (Set.range v)) j.val ≤ n * (2:ℝ)^n * 2^n * ‖w j‖ := by
  let L := span ℤ (Set.range v)
  let S := {r : ℝ | 0 ≤ r ∧ j.val+1 ≤ finrank ℝ (span ℝ {x : E | x ∈ L ∧ ‖x‖ ≤ r})}
  have hi : n * (2:ℝ)^n * 2^n * ‖w j‖ ∈ S := ⟨by positivity, h.large_span_rank hv j⟩
  refine ⟨le_csInf (show S.Nonempty from ⟨_,hi⟩) ?_,
    csInf_le (show BddBelow S from ⟨0,fun _ hr => hr.1⟩) hi⟩
  intro r hr
  by_contra! hlt
  rw [lt_div_iff₀ (by positivity), mul_comm] at hlt
  have he := h.small_span_rank j
  apply Nat.not_succ_le_self j.val
  refine hr.2.trans ((Submodule.finrank_mono (span_mono ?_)).trans he)
  intro x hx
  exact ⟨hx.1, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx.2 (by positivity)) hlt⟩
end Matrices
end
section -- CoverLast
namespace Matrices.ReducedFrame
open Submodule Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {v w : Fin n → E} {u : Fin n → Fin n → ℝ}
set_option maxHeartbeats 1100000 in
theorem successive_mono (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v)
    {i j : Fin n} (hij : i ≤ j) :
    successive (span ℤ (Set.range v)) i.val ≤ successive (span ℤ (Set.range v)) j.val := by
  let L := span ℤ (Set.range v)
  let S := fun k : ℕ => {r : ℝ | 0 ≤ r ∧ k+1 ≤ finrank ℝ (span ℝ {x : E | x ∈ L ∧ ‖x‖ ≤ r})}
  have hj : (S j.val).Nonempty :=
    ⟨n * (2:ℝ)^n * 2^n * ‖w j‖, by positivity, h.large_span_rank hv j⟩
  apply le_csInf hj
  intro r hr
  exact csInf_le (show BddBelow (S i.val) from ⟨0,fun _ hx => hx.1⟩)
    ⟨hr.1, le_trans (Nat.succ_le_succ hij) hr.2⟩
set_option maxHeartbeats 1100000 in
theorem norm_le_last (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v) (i : Fin n) :
    ‖v i‖ ≤ n * (2:ℝ)^n * (2^n * successive (span ℤ (Set.range v)) (n-1)) := by
  have hi := i.isLt
  let j : Fin n := ⟨n-1, by omega⟩
  have hij : i ≤ j := by change i.val ≤ n-1; omega
  have hm := (h.minima hv i).1.trans (h.successive_mono hv hij)
  rw [div_le_iff₀ (by positivity), mul_comm] at hm
  exact (h.norm_v_le i).trans (mul_le_mul_of_nonneg_left hm (by positivity))
end Matrices.ReducedFrame
end
section -- BasisCell
namespace Matrices
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
set_option maxHeartbeats 1100000 in
theorem basis_exactCell (b : Module.Basis ι ℝ E) :
    ExactCell (Submodule.span ℤ (Set.range b)).toAddSubgroup (ZSpan.fundamentalDomain b) :=
  fun x => ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
set_option maxHeartbeats 1100000 in
theorem basis_cell_measurable [MeasurableSpace E] [OpensMeasurableSpace E]
    (b : Module.Basis ι ℝ E) :
    MeasurableSet (ZSpan.fundamentalDomain b) ∧
    ExactCell (Submodule.span ℤ (Set.range b)).toAddSubgroup (ZSpan.fundamentalDomain b) :=
  ⟨ZSpan.fundamentalDomain_measurableSet b, basis_exactCell b⟩
end Matrices
end
section -- FullCell
open MeasureTheory
namespace Matrices
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 1100000 in
theorem full_bounded_cell (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    (hs : Submodule.span ℝ (Γ : Set E) = ⊤) :
    ∃ s : Set E, MeasurableSet s ∧ ExactCell Γ.toAddSubgroup s ∧ Bornology.IsBounded s := by
  have : IsZLattice ℝ Γ := ⟨hs⟩
  let b := Module.Free.chooseBasis ℤ Γ
  obtain ⟨hm, he⟩ := basis_cell_measurable (b.ofZLatticeBasis ℝ)
  rw [b.ofZLatticeBasis_span ℝ] at he
  exact ⟨_, hm, he, ZSpan.fundamentalDomain_isBounded _⟩
set_option maxHeartbeats 1100000 in
theorem full_cell (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    (hs : Submodule.span ℝ (Γ : Set E) = ⊤) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ s : Set E, MeasurableSet s ∧ ExactCell Γ.toAddSubgroup s ∧ μ s ≠ ⊤ := by
  have := FiniteDimensional.proper ℝ E
  obtain ⟨s, hm, he, hb⟩ := full_bounded_cell Γ hs
  exact ⟨s, hm, he, hb.measure_lt_top.ne⟩
end Matrices
end
section -- CellRadius
namespace Matrices
open Module Submodule MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 1100000 in
noncomputable def latticeCellRadius (L : Submodule ℤ E) :=
  let d := finrank ℝ E
  d * ((d : ℝ) * (2:ℝ)^d * (2^d * successive L (d-1)))
set_option maxHeartbeats 1100000 in
theorem exists_cell_radius (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ S : Set E, MeasurableSet S ∧ ExactCell L.toAddSubgroup S ∧
      ∀ y ∈ S, ‖y‖ ≤ latticeCellRadius L := by
  let d := finrank ℝ E
  obtain ⟨v,w,u,h,hv,hs⟩ := exists_reduced_frame L IsZLattice.span_top (rfl : finrank ℝ E = d)
  let b := basisOfLinearIndependentOfCardEqFinrank' v hv (Fintype.card_fin d)
  have hb : ⇑b = v := by simp [b]
  obtain ⟨hm,he⟩ := basis_cell_measurable b
  rw [hb,hs] at he
  refine ⟨_,hm,he,?_⟩
  intro y hy
  have hn := h.norm_le_last hv
  rw [hs] at hn
  calc
    ‖y‖ = ‖∑ i, b.repr y i • b i‖ := by rw [b.sum_repr]
    _ ≤ ∑ i, ‖b.repr y i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin d, (d:ℝ) * 2^d * (2^d * successive L (d-1)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hy i).1, hb]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hy i).2.le).trans (hn i)
    _ = _ := by simp [latticeCellRadius,d]
end Matrices
end
section -- ScaledCell
namespace Matrices
open Module Submodule MeasureTheory
open scoped Pointwise
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} {S : Set E} {q : ℝ}
set_option maxHeartbeats 1100000 in
def cosetRegion (L : Submodule ℤ E) (x : E) (q : ℝ) (K : Set E) : Set E :=
  {y | y ∈ K ∧ ∃ z ∈ L, x + q • z = y}
set_option maxHeartbeats 1100000 in
def scaledCell (S : Set E) (q : ℝ) (y : E) := (fun z => -y + z) ⁻¹' (q • S)
set_option maxHeartbeats 1100000 in
theorem scaledCell_iff (hq : 0 < q) (y z : E) :
    z ∈ scaledCell S q y ↔ q⁻¹ • (z-y) ∈ S := by
  change -y + z ∈ q • S ↔ _
  rw [add_comm, ← sub_eq_add_neg]
  constructor
  · rintro ⟨u,hu,he⟩
    rw [← he, inv_smul_smul₀ hq.ne']
    exact hu
  · exact fun hz => ⟨_,hz,smul_inv_smul₀ hq.ne' _⟩
set_option maxHeartbeats 1100000 in
theorem scaledCell_norm {R : ℝ} (hb : ∀ u ∈ S, ‖u‖ ≤ R) {y z : E}
    (hq : 0 < q) (hz : z ∈ scaledCell S q y) : ‖z-y‖ ≤ q*R := by
  have he := hb _ ((scaledCell_iff hq y z).mp hz)
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hq, inv_mul_le_iff₀ hq] at he
  exact he
set_option maxHeartbeats 1100000 in
theorem scaledCell_coset (hs : ExactCell L.toAddSubgroup S) (x : E)
    (hq : 0 < q) (z : E) :
    ∃! a : L, z ∈ scaledCell S q (x + q • (a:E)) := by
  have he (a : L) : z ∈ scaledCell S q (x + q • (a:E)) ↔
      (↑(-a) : E) + q⁻¹ • (z-x) ∈ S := by
    rw [scaledCell_iff hq, ← sub_sub, smul_sub, inv_smul_smul₀ hq.ne', sub_eq_add_neg, add_comm]
    rfl
  obtain ⟨a,ha,hu⟩ := hs (q⁻¹ • (z-x))
  refine ⟨-a, (he _).mpr ?_, fun c hc => ?_⟩
  · rw [neg_neg]
    exact ha
  · exact neg_eq_iff_eq_neg.mp (hu (-c) ((he _).mp hc))
set_option maxHeartbeats 1100000 in
theorem scaledCell_pairwise (hs : ExactCell L.toAddSubgroup S) (x : E)
    (hq : 0 < q) (K : Set E) :
    (cosetRegion L x q K).PairwiseDisjoint (scaledCell S q) := by
  rintro y ⟨_,a,ha,rfl⟩ y' ⟨_,b,hb,rfl⟩ h
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have he : (⟨a,ha⟩ : L) = ⟨b,hb⟩ := (scaledCell_coset hs x hq z).unique hz hz'
  exact h (by rw [show a = b from congrArg Subtype.val he])
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 1100000 in
omit [FiniteDimensional ℝ E] in
theorem scaledCell_measurable (hm : MeasurableSet S) (hq : 0 < q) (y : E) :
    MeasurableSet (scaledCell S q y) := by
  have he : scaledCell S q y = (fun z => q⁻¹ • (z-y)) ⁻¹' S := Set.ext (scaledCell_iff hq y)
  rw [he]
  exact hm.preimage (by fun_prop)
set_option maxHeartbeats 1100000 in
theorem scaledCell_measure (μ : Measure E) [μ.IsAddHaarMeasure] (hq : 0 < q) (y : E) :
    μ (scaledCell S q y) = ENNReal.ofReal (q^finrank ℝ E) * μ S := by
  rw [scaledCell, measure_preimage_add, Measure.addHaar_smul_of_nonneg μ hq.le]
end Matrices
end
section -- CellSandwich
namespace Matrices
open Module Submodule MeasureTheory Metric
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    (x : E) {q : ℝ} {K : Set E}
set_option maxHeartbeats 1100000 in
theorem cosetRegion_finite (hq : 0 < q) (hk : Bornology.IsBounded K) :
    (cosetRegion L x q K).Finite := by
  obtain ⟨R,hR⟩ := hk.subset_closedBall x
  have hf : (closedBall (0:E) (R/q) ∩ (L : Set E)).Finite := by
    change ((_ : Set E) ∩ L.toAddSubgroup).Finite
    have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  apply (hf.image (fun z => x + q • z)).subset
  rintro _ ⟨hy,z,hz,rfl⟩
  refine ⟨z,⟨?_,hz⟩,rfl⟩
  have he := hR hy
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hq] at he
  rw [mem_closedBall, dist_zero_right, le_div_iff₀ hq, mul_comm]
  exact he
variable [MeasurableSpace E] [BorelSpace E] [IsZLattice ℝ L]
    (μ : Measure E) [μ.IsAddHaarMeasure]
set_option maxHeartbeats 1100000 in
theorem cosetRegion_sandwich (hq : 0 < q) (hk : Bornology.IsBounded K)
    {I O : Set E} (ho : Bornology.IsBounded O)
    (hi : ∀ z ∈ I, ∀ y, ‖z-y‖ ≤ q * latticeCellRadius L → y ∈ K)
    (hu : ∀ y ∈ K, ∀ z, ‖z-y‖ ≤ q * latticeCellRadius L → z ∈ O) :
    μ.real I ≤ (cosetRegion L x q K).ncard * (q ^ finrank ℝ E * ZLattice.covolume L μ) ∧
    (cosetRegion L x q K).ncard * (q ^ finrank ℝ E * ZLattice.covolume L μ) ≤ μ.real O := by
  classical
  obtain ⟨S,hm,hs,hb⟩ := exists_cell_radius L
  have hf := cosetRegion_finite L x hq hk
  let F := hf.toFinset
  let U := ⋃ y ∈ F, scaledCell S q y
  have hF (y : E) : y ∈ F ↔ y ∈ cosetRegion L x q K := hf.mem_toFinset
  have hU : U ⊆ O := by
    intro z hz
    obtain ⟨y,hy,hzy⟩ := Set.mem_iUnion₂.mp hz
    exact hu y ((hF y).mp hy).1 z (scaledCell_norm hb hq hzy)
  have hlo : I ⊆ U := by
    intro z hz
    obtain ⟨a,ha,_⟩ := scaledCell_coset hs x hq z
    exact Set.mem_iUnion₂.mpr ⟨_,(hF _).mpr ⟨hi _ hz _ (scaledCell_norm hb hq ha),a,a.property,rfl⟩,ha⟩
  have hdis : (↑F : Set E).PairwiseDisjoint (scaledCell S q) := by
    rw [show (↑F : Set E) = cosetRegion L x q K from Set.ext hF]
    exact scaledCell_pairwise hs x hq K
  have := FiniteDimensional.proper ℝ E
  have hv : μ.real U = (cosetRegion L x q K).ncard * (q ^ finrank ℝ E * ZLattice.covolume L μ) := by
    have hfin : μ S ≠ ⊤ := (Metric.isBounded_closedBall.subset
      (show S ⊆ closedBall 0 (latticeCellRadius L) by
        intro y hy; rw [mem_closedBall, dist_zero_right]; exact hb _ hy)).measure_lt_top.ne
    unfold U
    rw [measureReal_biUnion_finset hdis (fun y _ => scaledCell_measurable hm hq y)
        (fun y _ => by rw [scaledCell_measure μ hq]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
      ZLattice.covolume_eq_measure_fundamentalDomain L μ (exactCell_fundamental hs hm μ),
      Set.ncard_eq_toFinset_card _ hf]
    simp only [measureReal_def, scaledCell_measure μ hq, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hq.le _), Finset.sum_const, nsmul_eq_mul, F]
  rw [← hv]
  exact ⟨measureReal_mono hlo ((ho.subset hU).measure_lt_top.ne),
    measureReal_mono hU ho.measure_lt_top.ne⟩
end Matrices
end
section -- CellBall
namespace Matrices
open Module Submodule MeasureTheory Metric
open scoped Pointwise
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (x : E) (μ : Measure E) [μ.IsAddHaarMeasure] {q T : ℝ}
set_option maxHeartbeats 1100000 in
theorem latticeCellRadius_nonneg : 0 ≤ latticeCellRadius L := by
  obtain ⟨S,_,hs,hb⟩ := exists_cell_radius L
  obtain ⟨z,hz,_⟩ := hs 0
  exact (norm_nonneg _).trans (hb _ hz)
set_option maxHeartbeats 1100000 in
theorem cosetRegion_ball (hq : 0 < q) (T : ℝ) :
    μ.real (closedBall 0 (T-q*latticeCellRadius L)) ≤
      (cosetRegion L x q (closedBall 0 T)).ncard * (q ^ finrank ℝ E * ZLattice.covolume L μ) ∧
    (cosetRegion L x q (closedBall 0 T)).ncard * (q ^ finrank ℝ E * ZLattice.covolume L μ) ≤
      μ.real (closedBall 0 (T+q*latticeCellRadius L)) := by
  apply cosetRegion_sandwich L x μ hq isBounded_closedBall isBounded_closedBall
  · intro z hz y hy
    rw [mem_closedBall, dist_zero_right] at hz ⊢
    linarith [norm_le_norm_sub_add y z, norm_sub_rev z y]
  · intro y hy z hz
    rw [mem_closedBall, dist_zero_right] at hy ⊢
    linarith [norm_le_norm_sub_add z y]
set_option maxHeartbeats 1100000 in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem convex_expand_mem {K : Set E} (hc : Convex ℝ K) (hi : closedBall 0 1 ⊆ K)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) {y z : E} (hy : y ∈ r • K) (hz : ‖z-y‖ ≤ t) :
    z ∈ (r+t) • K := by
  rw [hc.add_smul hr ht]
  have h : z-y ∈ t • closedBall (0:E) 1 := by
    rw [_root_.smul_closedBall _ _ zero_le_one, smul_zero, Real.norm_eq_abs, abs_of_nonneg ht,
      mul_one, mem_closedBall, dist_zero_right]
    exact hz
  exact ⟨y,hy,z-y,Set.smul_set_mono hi h,add_sub_cancel _ _⟩
set_option maxHeartbeats 1100000 in
theorem cosetRegion_convex {K : Set E} (hk : Bornology.IsBounded K) (hc : Convex ℝ K)
    (hi : closedBall 0 1 ⊆ K) (hq : 0 < q) (ht : q*latticeCellRadius L ≤ T) :
    (T-q*latticeCellRadius L)^finrank ℝ E * μ.real K ≤
      (cosetRegion L x q (T • K)).ncard * (q ^ finrank ℝ E * ZLattice.covolume L μ) ∧
    (cosetRegion L x q (T • K)).ncard * (q ^ finrank ℝ E * ZLattice.covolume L μ) ≤
      (T+q*latticeCellRadius L)^finrank ℝ E * μ.real K := by
  have hp := mul_nonneg hq.le (latticeCellRadius_nonneg L)
  have he {t : ℝ} (h : 0 ≤ t) : μ.real (t • K) = t^finrank ℝ E * μ.real K := by
    rw [measureReal_def, Measure.addHaar_smul_of_nonneg μ h, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg h _), measureReal_def]
  rw [← he (sub_nonneg.mpr ht), ← he (add_nonneg (hp.trans ht) hp)]
  apply cosetRegion_sandwich L x μ hq (hk.smul₀ _) (hk.smul₀ _)
  · intro z hz y hy
    rw [norm_sub_rev] at hy
    simpa only [sub_add_cancel] using convex_expand_mem hc hi (sub_nonneg.mpr ht) hp hz hy
  · intro y hy z hz
    exact convex_expand_mem hc hi (hp.trans ht) hp hy hz
end Matrices
end
section -- MinimaProduct
namespace Matrices
open Submodule Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 1100000 in
theorem minima_product {n : ℕ} (L : Submodule ℤ E) [DiscreteTopology L]
    (hs : span ℝ (L : Set E) = ⊤) (hd : finrank ℝ E = n) :
    ZLattice.covolume L / ((2:ℝ)^n)^n ≤ ∏ i : Fin n, successive L i.val ∧
    (∏ i : Fin n, successive L i.val) ≤
      ((n:ℝ)*2^n*2^n)^n * ZLattice.covolume L := by
  obtain ⟨v,w,u,h,hv,hL⟩ := exists_reduced_frame L hs hd
  have hm := h.minima hv
  rw [hL] at hm
  rw [h.covolume_eq hv hd hL]
  constructor
  · have hh := Finset.prod_le_prod (s := Finset.univ)
      (fun i _ => show 0 ≤ ‖w i‖ / (2:ℝ)^n by positivity)
      (fun i _ => (hm i).1)
    simpa only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] using hh
  · have hh := Finset.prod_le_prod (s := Finset.univ)
      (fun i _ => le_trans (by positivity) (hm i).1) (fun i _ => (hm i).2)
    simpa only [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] using hh
end Matrices
end
section -- CellHeight
namespace Matrices
open Module Submodule MeasureTheory Metric
noncomputable section
set_option maxHeartbeats 1100000 in
def cellHeightCost (d : ℕ) :=
  (d:ℝ) * ((d:ℝ) * 2^d * (2^d * ((d:ℝ)*2^d*2^d)^d))
set_option maxHeartbeats 1100000 in
theorem cellHeightCost_nonneg (d : ℕ) : 0 ≤ cellHeightCost d := by
  unfold cellHeightCost
  positivity
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hmin : ∀ x ∈ L, x ≠ 0 → 1 ≤ ‖x‖)
include hmin
set_option maxHeartbeats 1100000 in
omit [MeasurableSpace E] [BorelSpace E] in
theorem lattice_successive_one {i : ℕ} (hi : i < finrank ℝ E) :
    1 ≤ successive L i := by
  obtain ⟨v,w,u,h,hv,hs⟩ := exists_reduced_frame L IsZLattice.span_top rfl
  have he := h.large_span_rank hv ⟨i,hi⟩
  rw [hs] at he
  unfold successive
  refine le_csInf ⟨_, by positivity, he⟩ ?_
  intro t ht
  by_contra! hlt
  have hb : span ℝ {x : E | x ∈ L ∧ ‖x‖ ≤ t} = ⊥ := by
    apply eq_bot_iff.mpr
    apply span_le.mpr
    intro x hx
    apply (Submodule.mem_bot ℝ).mpr
    exact by_contra fun hn => hlt.not_ge ((hmin x hx.1 hn).trans hx.2)
  have he' := ht.2
  rw [hb, finrank_bot] at he'
  omega
set_option maxHeartbeats 1100000 in
theorem latticeCellRadius_le_covolume :
    latticeCellRadius L ≤ cellHeightCost (finrank ℝ E) * ZLattice.covolume L := by
  let d := finrank ℝ E
  by_cases hd : d = 0
  · simp [latticeCellRadius, cellHeightCost, show finrank ℝ E = 0 from hd]
  have hl : successive L (d-1) ≤ ((d:ℝ)*2^d*2^d)^d * ZLattice.covolume L := by
    refine le_trans ?_ (minima_product L IsZLattice.span_top (rfl : finrank ℝ E = d)).2
    let j : Fin d := ⟨d-1, by omega⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact le_mul_of_one_le_right (zero_le_one.trans (lattice_successive_one L hmin j.isLt))
      (Finset.one_le_prod fun k _ => lattice_successive_one L hmin k.isLt)
  unfold latticeCellRadius cellHeightCost
  dsimp only
  simp only [mul_assoc]
  simp only [mul_assoc] at hl
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity))
      (by positivity)) (by positivity)) (by positivity)
end
end Matrices
end
section -- LatticeCovolumeMap
namespace Matrices
open MeasureTheory Module ZLattice ZSpan
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 1100000 in
theorem lattice_covolume_map (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : E ≃L[ℝ] E) (μ : Measure E) [μ.IsAddHaarMeasure] :
    covolume (L.map (e.toLinearMap.restrictScalars ℤ)) μ =
      |LinearMap.det e.toLinearMap| * covolume L μ := by
  have he : L.map (e.toLinearMap.restrictScalars ℤ) = ZLattice.comap ℝ L e.symm.toLinearMap := by
    ext x
    change (∃ y ∈ L, e y = x) ↔ e.symm x ∈ L
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨_,hx,e.apply_symm_apply x⟩
  let b := Free.chooseBasis ℤ L
  rw [he, covolume_eq_measure_fundamentalDomain _ _
    (ZLattice.isAddFundamentalDomain (b.ofZLatticeComap ℝ L e.symm.toLinearEquiv) μ),
    covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b μ),
    Basis.ofZLatticeBasis_comap, ← map_fundamentalDomain]
  change (μ (e.toLinearMap '' _)).toReal = _
  rw [Measure.addHaar_image_linearMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl
end Matrices
end
section -- EntryCell
namespace Matrices
open Matrix Module Submodule MeasureTheory Metric
noncomputable section
variable {ι : Type} [Fintype ι]
set_option maxHeartbeats 1100000 in
def intPoint (z : ι → ℤ) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => (z i : ℝ)
set_option maxHeartbeats 1100000 in
omit [Fintype ι] in
theorem intPoint_injective : Function.Injective (intPoint (ι := ι)) := by
  intro x y h
  funext i
  exact Int.cast_injective (α := ℝ) (congrArg (fun z : EuclideanSpace ℝ ι => z i) h)
set_option maxHeartbeats 1100000 in
def entryLattice (e : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :=
  ZLattice.comap ℝ (span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)) e.symm.toLinearMap
variable (e : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
set_option maxHeartbeats 1100000 in
instance : DiscreteTopology (entryLattice e) := by unfold entryLattice; infer_instance
set_option maxHeartbeats 1100000 in
instance : IsZLattice ℝ (entryLattice e) := by unfold entryLattice; infer_instance
set_option maxHeartbeats 1100000 in
theorem mem_entryLattice {x : EuclideanSpace ℝ ι} :
    x ∈ entryLattice e ↔ ∃ z, e (intPoint z) = x := by
  change e.symm x ∈ span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis) ↔ _
  rw [Basis.mem_span_iff_repr_mem]
  constructor
  · intro h
    choose z hz using h
    refine ⟨z, e.symm.injective ?_⟩
    rw [e.symm_apply_apply]
    ext i
    simpa [intPoint] using hz i
  · rintro ⟨z,rfl⟩ i
    exact ⟨z i, by simp [intPoint]⟩
set_option maxHeartbeats 1100000 in
theorem entryLattice_covolume :
    ZLattice.covolume (entryLattice e) = |LinearMap.det e.toLinearMap| := by
  let b := EuclideanSpace.basisFun ι ℝ
  let L := span ℤ (Set.range b.toBasis)
  have he : entryLattice e = L.map (e.toLinearMap.restrictScalars ℤ) := by
    ext x
    change e.symm x ∈ L ↔ ∃ y ∈ L, e y = x
    constructor
    · exact fun h => ⟨_,h,e.apply_symm_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
  rw [he,lattice_covolume_map, ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain b.toBasis volume), measureReal_congr
    (ZSpan.fundamentalDomain_ae_parallelepiped b.toBasis volume),
    measureReal_def,OrthonormalBasis.coe_toBasis,b.volume_parallelepiped,ENNReal.toReal_one,mul_one]
end
end Matrices
end
section -- RationalHeightBound
namespace Matrices
open Module Submodule MeasureTheory InnerProductSpace
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 1100000 in
theorem covolume_antitone {L M : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology M] [IsZLattice ℝ M] (h : L ≤ M) :
    ZLattice.covolume M ≤ ZLattice.covolume L := by
  have he := ZLattice.covolume_div_covolume_eq_relIndex' L M h
  have hm := ZLattice.covolume_pos M volume
  have hp := div_pos (ZLattice.covolume_pos L volume) hm
  rw [he, Nat.cast_pos] at hp
  rw [← one_le_div hm, he]
  exact_mod_cast (show 1 ≤ L.toAddSubgroup.relIndex M.toAddSubgroup from hp)
set_option maxHeartbeats 1100000 in
theorem covolume_le_prod_norm {k : ℕ} (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {v : Fin k → E} (hv : LinearIndependent ℝ v)
    (hd : finrank ℝ E = k) (hm : ∀ i, v i ∈ L) :
    ZLattice.covolume L ≤ ∏ i, ‖v i‖ := by
  have hc : finrank ℝ E = Fintype.card (Fin k) := hd.trans (Fintype.card_fin k).symm
  let b := basisOfLinearIndependentOfCardEqFinrank' v hv hc.symm
  have hb : ⇑b = v := by simp [b]
  have hl : span ℤ (Set.range b) ≤ L := by
    rw [hb]
    exact span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hm i)
  apply (covolume_antitone hl).trans
  let e := gramSchmidtOrthonormalBasis hc v
  have he : volume.real (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume),
      measureReal_def, OrthonormalBasis.coe_toBasis, e.volume_parallelepiped, ENNReal.toReal_one]
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
        (ZSpan.isAddFundamentalDomain b volume), ZSpan.measureReal_fundamentalDomain b volume e.toBasis,
      he, mul_one, hb, gramSchmidtOrthonormalBasis_det hc v, Finset.abs_prod]
  apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
  intro i _
  exact (abs_real_inner_le_norm (e i) (v i)).trans_eq (by rw [e.orthonormal.1 i, one_mul])
end
variable {n k : ℕ} (P : Submodule ℚ (Fin n → ℚ))
set_option maxHeartbeats 1100000 in
theorem rationalHeight_le_prod_norm {v : Fin k → euclideanSpan P}
    (hv : LinearIndependent ℝ v) (hd : finrank ℚ P = k) (hm : ∀ i, v i ∈ euclideanSection P) :
    rationalHeight P ≤ ∏ i, ‖v i‖ :=
  covolume_le_prod_norm _ hv ((euclideanSpan_finrank P).trans hd) hm
set_option maxHeartbeats 1100000 in
noncomputable def euclideanIntVector (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  (euclideanCoordinates n).symm (castRealVec n z)
set_option maxHeartbeats 1100000 in
theorem rationalHeight_le_columns {z : Fin k → Fin n → ℤ}
    (hi : LinearIndependent ℚ (castRatVec (Fin n) ∘ z))
    (hs : span ℚ (Set.range (castRatVec (Fin n) ∘ z)) = P) :
    rationalHeight P ≤ ∏ i, ‖euclideanIntVector (z i)‖ := by
  have hmem (i : Fin k) : euclideanIntVector (z i) ∈ euclideanSpan P := by
    change euclideanCoordinates n (euclideanIntVector (z i)) ∈ realSpan P
    rw [euclideanIntVector, ContinuousLinearEquiv.apply_symm_apply]
    apply (rationalToReal_mem_realSpan P (x := castRatVec (Fin n) (z i))).mpr
    rw [← hs]
    exact subset_span (Set.mem_range_self (f := castRatVec (Fin n) ∘ z) i)
  let v : Fin k → euclideanSpan P := fun i => ⟨_,hmem i⟩
  have hv : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp (euclideanSpan P).subtype
    exact (rationalToReal_linearIndependent hi).map'
      (euclideanCoordinates n).symm.toLinearMap (LinearMap.ker_eq_bot.mpr (euclideanCoordinates n).symm.injective)
  have hd : finrank ℚ P = k := by rw [← hs, finrank_span_eq_card hi, Fintype.card_fin]
  change rationalHeight P ≤ ∏ i, ‖v i‖
  refine rationalHeight_le_prod_norm P hv hd fun i => ?_
  change euclideanCoordinates n (euclideanIntVector (z i)) ∈ realIntegerLattice n
  rw [euclideanIntVector, ContinuousLinearEquiv.apply_symm_apply]
  exact mem_realIntegerLattice.mpr ⟨z i,rfl⟩
set_option maxHeartbeats 1100000 in
theorem rationalHeight_le_pow {z : Fin k → Fin n → ℤ}
    (hi : LinearIndependent ℚ (castRatVec (Fin n) ∘ z))
    (hs : span ℚ (Set.range (castRatVec (Fin n) ∘ z)) = P) {R : ℝ}
    (hR : ∀ i, ‖euclideanIntVector (z i)‖ ≤ R) :
    rationalHeight P ≤ R ^ k := by
  refine (rationalHeight_le_columns P hi hs).trans ?_
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod (s := Finset.univ) (fun i _ => norm_nonneg (euclideanIntVector (z i)))
      (fun i _ => hR i)
end Matrices
end
section -- FiberCoset
namespace Matrices
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
set_option maxHeartbeats 1100000 in
def sectionGroup (Γ : AddSubgroup E) (P : Submodule ℝ E) : AddSubgroup P :=
  Γ.comap ⟨⟨fun x : P => (x : E), rfl⟩, fun _ _ => rfl⟩
set_option maxHeartbeats 1100000 in
def fiberCoset (Γ : AddSubgroup E) (P : Submodule ℝ E) {z : E} (hz : z ∈ Γ) :
    sectionGroup Γ P ≃ {x : Γ // x.val - z ∈ P} where
  toFun a := ⟨⟨z + (a.val : E), Γ.add_mem hz a.property⟩, by
    change z + (a.val : E) - z ∈ P
    rw [add_sub_cancel_left]
    exact a.val.property⟩
  invFun x := ⟨⟨x.val.val - z, x.property⟩, Γ.sub_mem x.val.property hz⟩
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    exact add_sub_cancel_left z (a.val : E)
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact add_sub_cancel z x.val.val
end Matrices
end
section -- AdaptedCell
namespace Matrices
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Submodule ℝ E} [P.HasOrthogonalProjection] {Γ : AddSubgroup E}
set_option maxHeartbeats 1100000 in
theorem adapted_cell {s : Set P} {t : Set Pᗮ} (hs : ExactCell (sectionGroup Γ P) s)
    (ht : ExactCell (Γ.map Pᗮ.orthogonalProjectionOnto.toLinearMap.toAddMonoidHom) t) :
    ExactCell Γ {x | P.orthogonalProjectionOnto x ∈ s ∧ Pᗮ.orthogonalProjectionOnto x ∈ t} := by
  let p := P.orthogonalProjectionOnto
  let q := Pᗮ.orthogonalProjectionOnto
  have hk (x : E) : q x = 0 ↔ x ∈ P := by
    simp only [q, Submodule.orthogonalProjectionOnto_eq_zero_iff,
      Submodule.orthogonal_orthogonal]
  intro x
  obtain ⟨⟨b, y, hy, he⟩, hb, hub⟩ := ht (q x)
  change q y = b at he
  subst b
  change q y + q x ∈ t at hb
  obtain ⟨a, ha, hua⟩ := hs (p (y + x))
  refine ⟨⟨(a.val : E) + y, Γ.add_mem a.property hy⟩, ?_, ?_⟩
  · change p ((a.val : E) + y + x) ∈ s ∧ q ((a.val : E) + y + x) ∈ t
    rw [add_assoc, map_add p, map_add q, (hk _).mpr a.val.property, zero_add, map_add q]
    rw [show p (a.val : E) = a.val from P.orthogonalProjectionOnto_mem_subspace_eq_self _]
    exact ⟨ha,hb⟩
  intro z hz
  change p (z.val + x) ∈ s ∧ q (z.val + x) ∈ t at hz
  have heq : q z.val = q y := congrArg Subtype.val
    (hub ⟨q z.val,z.val,z.property,rfl⟩ (by change q z.val + q x ∈ t; rw [← map_add q]; exact hz.2))
  have hm := (hk (z.val - y)).mp (by rw [map_sub, heq, sub_self])
  let a' : sectionGroup Γ P := ⟨⟨z.val - y, hm⟩, Γ.sub_mem z.property hy⟩
  have he' : p (z.val - y) = a'.val := P.orthogonalProjectionOnto_mem_subspace_eq_self a'.val
  have haa : a' = a := hua a' (by
    change a'.val + p (y + x) ∈ s
    rw [← he', ← map_add, ← add_assoc, sub_add_cancel]
    exact hz.1)
  apply Subtype.ext
  change z.val = (a.val : E) + y
  rw [← haa]
  exact (sub_add_cancel _ _).symm
end Matrices
end
section -- CellVolume
namespace Matrices
open MeasureTheory Submodule
set_option maxHeartbeats 1100000 in
theorem cell_volume {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Submodule ℝ E} {Γ : AddSubgroup E} [Countable Γ]
    {u : Set E} {s : Set P} {t : Set Pᗮ} (hu : IsAddFundamentalDomain Γ u volume)
    (hs : ExactCell (sectionGroup Γ P) s)
    (ht : ExactCell (Γ.map Pᗮ.orthogonalProjectionOnto.toLinearMap.toAddMonoidHom) t)
    (hms : MeasurableSet s) (hmt : MeasurableSet t) :
    volume u = volume s * volume t := by
  have hm : MeasurableSet {x : E | P.orthogonalProjectionOnto x ∈ s ∧
      Pᗮ.orthogonalProjectionOnto x ∈ t} :=
    (hms.preimage P.orthogonalProjectionOnto.continuous.measurable).inter
      (hmt.preimage Pᗮ.orthogonalProjectionOnto.continuous.measurable)
  exact (hu.measure_eq (exactCell_fundamental (adapted_cell hs ht) hm volume)).trans
    (orthogonal_volume P hms hmt)
end Matrices
end
section -- ProjectionFull
namespace Matrices
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
set_option maxHeartbeats 1100000 in
theorem projection_full (Γ : Submodule ℤ E) (P : Submodule ℝ E)
    (h : span ℝ (Γ : Set E) = ⊤) :
    span ℝ (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ) : Set Pᗮ) = ⊤ := by
  let p := Pᗮ.orthogonalProjectionOnto.toLinearMap
  change span ℝ (p '' (Γ : Set E)) = ⊤
  rw [← Submodule.map_span, h, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr fun y =>
    ⟨y, Pᗮ.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
set_option maxHeartbeats 1100000 in
theorem norm_sub_projection (P : Submodule ℝ E) (z : E) :
    ‖z - (P.orthogonalProjectionOnto z : E)‖ = ‖Pᗮ.orthogonalProjectionOnto z‖ := by
  change _ = ‖Pᗮ.starProjection z‖
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_apply]
end Matrices
end
section -- ProjectionDiscrete
namespace Matrices
open Submodule Module
set_option maxHeartbeats 1100000 in
theorem projection_discrete {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Γ : Submodule ℤ E) [DiscreteTopology Γ] (P : Submodule ℝ E)
    [DiscreteTopology (Γ.comap (P.subtype.restrictScalars ℤ))]
    (hs : span ℝ ((Γ.comap (P.subtype.restrictScalars ℤ)) : Set P) = ⊤) :
    DiscreteTopology (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)) := by
  let L := Γ.comap (P.subtype.restrictScalars ℤ)
  obtain ⟨v,_,_,_,hv,hL⟩ := exists_reduced_frame L hs rfl
  let b := basisOfLinearIndependentOfCardEqFinrank' v hv (Fintype.card_fin _)
  have hb : ⇑b = v := by simp [b]
  have := FiniteDimensional.proper ℝ E
  refine discrete_image_of_lift Γ _ (1 + (∑ i, ‖b i‖) / 2) ?_
  intro x hx hq
  obtain ⟨z,hz,hr⟩ := frame_radius b (P.orthogonalProjectionOnto x)
  rw [hb,hL] at hz
  refine ⟨x - (z:E), Γ.sub_mem hx hz, ?_, ?_⟩
  · change Pᗮ.orthogonalProjectionOnto (x - (z:E)) = Pᗮ.orthogonalProjectionOnto x
    rw [map_sub, orthogonalProjectionOnto_orthogonal_apply_eq_zero z.property, sub_zero]
  · change ‖Pᗮ.orthogonalProjectionOnto x‖ ≤ 1 at hq
    rw [orthogonalProjectionOnto_orthogonal] at hq
    change ‖x - (P.orthogonalProjectionOnto x : E)‖ ≤ 1 at hq
    exact (norm_sub_le_norm_sub_add_norm_sub x (P.orthogonalProjectionOnto x : E) z).trans
      (add_le_add hq hr)
end Matrices
end
section -- ProjectedHeight
namespace Matrices
open Submodule MeasureTheory
set_option maxHeartbeats 1100000 in
theorem covolume_section_mul_projected {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ] (P : Submodule ℝ E)
    [DiscreteTopology (Γ.comap (P.subtype.restrictScalars ℤ))]
    [IsZLattice ℝ (Γ.comap (P.subtype.restrictScalars ℤ))]
    [DiscreteTopology (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ))]
    [IsZLattice ℝ (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ))] :
    ZLattice.covolume (Γ.comap (P.subtype.restrictScalars ℤ)) *
      ZLattice.covolume (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)) =
      ZLattice.covolume Γ := by
  let L := Γ.comap (P.subtype.restrictScalars ℤ)
  let Δ := Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)
  have : Countable Γ.toAddSubgroup := inferInstanceAs (Countable Γ)
  obtain ⟨u,hmu,hu,_⟩ := full_cell Γ IsZLattice.span_top volume
  obtain ⟨s,hms,hs,_⟩ := full_cell L IsZLattice.span_top volume
  obtain ⟨t,hmt,ht,_⟩ := full_cell Δ IsZLattice.span_top volume
  have hf := exactCell_fundamental hu hmu volume
  have he := cell_volume (P := P) hf hs ht hms hmt
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume hf,
    ZLattice.covolume_eq_measure_fundamentalDomain L volume (exactCell_fundamental hs hms volume),
    ZLattice.covolume_eq_measure_fundamentalDomain Δ volume (exactCell_fundamental ht hmt volume)]
  simp only [measureReal_def, he, ENNReal.toReal_mul]
set_option maxHeartbeats 1100000 in
@[simp] theorem euclideanIntegerLattice_covolume (n : ℕ) :
    ZLattice.covolume (euclideanIntegerLattice n) = 1 := by
  let _ : IsZLattice ℝ (realIntegerLattice n) := by unfold realIntegerLattice; infer_instance
  have hg : MeasurePreserving (euclideanCoordinates n) volume volume :=
    PiLp.volume_preserving_ofLp (Fin n)
  exact (ZLattice.covolume_comap (realIntegerLattice n) volume volume hg).trans
    (realIntegerLattice_covolume n)
variable {n : ℕ} (W : Submodule ℚ (Fin n → ℚ))
set_option maxHeartbeats 1100000 in
noncomputable def projectedLattice : Submodule ℤ (euclideanSpan W)ᗮ :=
  (euclideanIntegerLattice n).map
    ((euclideanSpan W)ᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)
set_option maxHeartbeats 1100000 in
instance projectedLattice_discrete : DiscreteTopology (projectedLattice W) := by
  have : DiscreteTopology ((euclideanIntegerLattice n).comap
      ((euclideanSpan W).subtype.restrictScalars ℤ)) := euclideanSection_discrete W
  exact projection_discrete (euclideanIntegerLattice n) (euclideanSpan W) (euclideanSection_span W)
set_option maxHeartbeats 1100000 in
instance projectedLattice_isZLattice : IsZLattice ℝ (projectedLattice W) :=
  ⟨projection_full (euclideanIntegerLattice n) (euclideanSpan W) IsZLattice.span_top⟩
set_option maxHeartbeats 1100000 in
theorem projectedLattice_span : span ℝ (projectedLattice W : Set (euclideanSpan W)ᗮ) = ⊤ :=
  IsZLattice.span_top
set_option maxHeartbeats 1100000 in
theorem projectedLattice_covolume :
    ZLattice.covolume (projectedLattice W) = (rationalHeight W)⁻¹ := by
  let Γ := euclideanIntegerLattice n
  let P := euclideanSpan W
  have : DiscreteTopology (Γ.comap (P.subtype.restrictScalars ℤ)) := euclideanSection_discrete W
  have : IsZLattice ℝ (Γ.comap (P.subtype.restrictScalars ℤ)) := euclideanSection_isZLattice W
  have : DiscreteTopology (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)) :=
    projectedLattice_discrete W
  have : IsZLattice ℝ (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)) :=
    projectedLattice_isZLattice W
  exact eq_inv_of_mul_eq_one_right ((covolume_section_mul_projected Γ P).trans
    (euclideanIntegerLattice_covolume n))
end Matrices
end
section -- ProjectionLift
namespace Matrices
open Submodule Module
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P : Submodule ℝ E) (G : Submodule ℝ Pᗮ)
end
end Matrices
end
section -- RationalProjectionLift
namespace Matrices
open Submodule Module
noncomputable section
variable {n : ℕ}
variable (W : Submodule ℚ (Fin n → ℚ)) (G : Submodule ℝ (euclideanSpan W)ᗮ)
end
end Matrices
end
section -- FrameIntBasis
namespace Matrices
open Module Submodule
variable {E I : Type*} [AddCommGroup E] [Module ℝ E] {L : Submodule ℤ E} {v : I → E}
    (hv : LinearIndependent ℝ v) (hs : span ℤ (Set.range v) = L)
set_option maxHeartbeats 1100000 in
noncomputable def frameIntBasis : Basis I ℤ L :=
  (Basis.span (hv.restrict_scalars (R := ℤ) (by    simpa only [zsmul_eq_mul, mul_one] using (Int.cast_injective (α := ℝ))))).map (LinearEquiv.ofEq _ _ hs)
set_option maxHeartbeats 1100000 in
@[simp] theorem frameIntBasis_apply (i : I) : (frameIntBasis hv hs i : E) = v i := by
  rw [frameIntBasis, Basis.map_apply, Basis.span_apply]
  rfl
end Matrices
end
section -- BasisTransitionGL
namespace Matrices
open Matrix Module
variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]
    (b c : Basis ι ℤ M)
set_option maxHeartbeats 1100000 in
noncomputable def basisTransitionGL : GL ι ℤ :=
  ⟨b.toMatrix c, c.toMatrix b, b.toMatrix_mul_toMatrix_flip c, c.toMatrix_mul_toMatrix_flip b⟩
set_option maxHeartbeats 1100000 in
theorem basisTransitionGL_column (j : ι) :
    c j = ∑ i, basisTransitionGL b c i j • b i :=
  (b.sum_toMatrix_smul_self c j).symm
end Matrices
end
section -- LatticeBasisChangeGL
namespace Matrices
open Module
set_option maxHeartbeats 1100000 in
theorem lattice_basis_change_gl {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℝ E] [Module ℝ F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ E) (e : E ≃ₗ[ℝ] F) (b : Basis ι ℤ L)
    (c : Basis ι ℤ (L.map (e.toLinearMap.restrictScalars ℤ))) :
    ∃ γ : Matrix.GeneralLinearGroup ι ℤ, ∀ j,
      (c j : F) = ∑ i, γ i j • e (b i : E) := by
  let eL : L ≃ₗ[ℤ] (L.map (e.toLinearMap.restrictScalars ℤ)) := (e.restrictScalars ℤ).submoduleMap L
  let d : Basis ι ℤ (L.map (e.toLinearMap.restrictScalars ℤ)) := b.map eL
  refine ⟨basisTransitionGL d c, fun j => ?_⟩
  rw [basisTransitionGL_column d c j, Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (basisTransitionGL d c i j) • (d i : F) = _
  rw [show (d i : F) = e (b i : E) by rw [show d i = eL (b i) from Basis.map_apply _ _ _]; rfl]
end Matrices
end
section -- EuclideanIntegerBasis
namespace Matrices
open Submodule Module
noncomputable section
set_option maxHeartbeats 1100000 in
theorem euclideanIntegerLattice_span (n : ℕ) :
    span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ)) = euclideanIntegerLattice n := by
  let f := (euclideanCoordinates n).toLinearMap.restrictScalars ℤ
  have hf : Function.Injective f := (euclideanCoordinates n).injective
  have he : f ∘ (EuclideanSpace.basisFun (Fin n) ℝ) = Pi.basisFun ℝ (Fin n) := by
    funext i
    rw [Function.comp_apply, EuclideanSpace.basisFun_apply, Pi.basisFun_apply]
    rfl
  change _ = (span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))).comap f
  rw [← he, Set.range_comp, ← Submodule.map_span, Submodule.comap_map_eq_of_injective hf]
set_option maxHeartbeats 1100000 in
def euclideanIntegerBasis (n : ℕ) : Basis (Fin n) ℤ (euclideanIntegerLattice n) :=
  frameIntBasis (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.linearIndependent
    (euclideanIntegerLattice_span n)
set_option maxHeartbeats 1100000 in
@[simp] theorem euclideanIntegerBasis_apply (n : ℕ) (i : Fin n) :
    (euclideanIntegerBasis n i : EuclideanSpace ℝ (Fin n)) = EuclideanSpace.basisFun (Fin n) ℝ i :=
  frameIntBasis_apply _ _ _
variable {n : ℕ} (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
set_option maxHeartbeats 1100000 in
theorem changed_euclidean_basis_gl
    (b : Basis (Fin n) ℤ ((euclideanIntegerLattice n).map (e.toLinearMap.restrictScalars ℤ))) :
    ∃ γ : Matrix.GeneralLinearGroup (Fin n) ℤ, ∀ j,
      (b j : EuclideanSpace ℝ (Fin n)) =
        ∑ i, γ i j • e (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  simpa only [euclideanIntegerBasis_apply] using!
    lattice_basis_change_gl (euclideanIntegerLattice n) e.toLinearEquiv (euclideanIntegerBasis n) b
end
end Matrices
end
section -- FlagChain
namespace Matrices
open Module
noncomputable section
set_option maxHeartbeats 1100000 in
abbrev RatSpace (n : ℕ) := Submodule ℚ (Fin n → ℚ)
variable {n r : ℕ}
set_option maxHeartbeats 1100000 in
def flagSteps (m : Fin (r+1) → ℕ) (W : RatSpace n) (F : Fin r → RatSpace n) : Prop :=
  ∀ i : Fin r, (Fin.cons W F : Fin (r+1) → RatSpace n) i.castSucc ≤ F i ∧
    finrank ℚ (F i) = finrank ℚ ((Fin.cons W F : Fin (r+1) → RatSpace n) i.castSucc) + m i.castSucc
set_option maxHeartbeats 1100000 in
def chainHeight (m : Fin (r+1) → ℕ) (F : Fin r → RatSpace n) : ℝ :=
  ∏ i : Fin r, rationalHeight (F i) ^ (m i.castSucc + m i.succ)
end
end Matrices
end
section -- FlagEntryCell
namespace Matrices
open Matrix Module MeasureTheory Metric
noncomputable section
variable {n r : ℕ}
set_option maxHeartbeats 1100000 in
theorem flagIntMatrix_injective (l : Fin n → Fin r) (γ : GL (Fin n) ℤ) :
    Function.Injective (flagIntMatrix l γ) := by
  intro z w h
  have he := congrArg (fun M => (γ⁻¹).val * M * γ.val) h
  simp only [flagIntMatrix, ← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul] at he
  simp only [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one] at he
  funext a
  simpa [entryMat,a.property] using Matrix.ext_iff.mpr he a.val.1 a.val.2
variable (m : Fin (r+1) → ℕ) (γ : GL (Fin (∑ i, m i)) ℤ)
    (W : ℕ → RatSpace (∑ i, m i)) (had : HasFlagColumns m γ W)
set_option maxHeartbeats 1100000 in
include had in
theorem flagEntry_chain_det :
    let R := qrUpper (integralGLMap _ γ).val
    |(flagEntryTransport (flagLevel m) R R⁻¹).det| =
      chainHeight m (fun i => W i.succ.val) := by
  intro R
  rw [flagEntryTransport_abs_det (R := R) (flagLevel_fiber m) (fun {_ _} h => qrR_upper _ h)
    (integral_qr_det γ), chainHeight]
  exact Finset.prod_congr rfl fun i _ =>
    congrArg (fun x : ℝ => x ^ (m i.castSucc + m i.succ)) (flag_prefix_det m γ W had i)
end
end Matrices
end
section -- FlagEndpoints
namespace Matrices
open Module
variable {n r : ℕ} (F : Fin r → RatSpace n)
set_option maxHeartbeats 1100000 in
noncomputable def flagEndpoints : Fin (r+2) → RatSpace n :=
  Fin.snoc (Fin.cons ⊥ F : Fin (r+1) → RatSpace n) ⊤
set_option maxHeartbeats 1100000 in
@[simp] theorem flagEndpoints_zero : flagEndpoints F 0 = ⊥ := by simp [flagEndpoints]
set_option maxHeartbeats 1100000 in
@[simp] theorem flagEndpoints_last : flagEndpoints F (Fin.last (r+1)) = ⊤ := by simp [flagEndpoints]
set_option maxHeartbeats 1100000 in
@[simp] theorem flagEndpoints_inner (i : Fin r) : flagEndpoints F i.succ.castSucc = F i := by
  rw [flagEndpoints, Fin.snoc_castSucc, Fin.cons_succ]
variable {m : Fin (r+1) → ℕ} (hs : flagSteps m ⊥ F)
include hs
set_option maxHeartbeats 1100000 in
theorem flagEndpoints_monotone : Monotone (flagEndpoints F) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  cases i using Fin.lastCases with
  | last => rw [Fin.succ_last, flagEndpoints_last]; exact le_top
  | cast i =>
    rw [← Fin.castSucc_succ, flagEndpoints_inner]
    unfold flagEndpoints
    rw [Fin.snoc_castSucc]
    exact (hs i).1
set_option maxHeartbeats 1100000 in
theorem flagEndpoints_rank (hn : ∑ i, m i = n) (i : Fin (r+1)) :
    finrank ℚ (flagEndpoints F i.succ) =
      finrank ℚ (flagEndpoints F i.castSucc) + m i := by
  have he (j : Fin r) : finrank ℚ (flagEndpoints F j.succ.castSucc) =
      finrank ℚ (flagEndpoints F j.castSucc.castSucc) + m j.castSucc := by
    rw [flagEndpoints_inner, flagEndpoints, Fin.snoc_castSucc]
    exact (hs j).2
  cases i using Fin.lastCases with
  | cast i => rw [← Fin.castSucc_succ]; exact he i
  | last =>
    rw [Fin.succ_last, flagEndpoints_last, finrank_top, finrank_pi, Fintype.card_fin]
    let f := fun j : Fin (r+1) => finrank ℚ (flagEndpoints F j.castSucc)
    have h₀ : f 0 = 0 := by unfold f; rw [Fin.castSucc_zero, flagEndpoints_zero, finrank_bot]
    have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
    have h₁ (j : Fin r) : f j.succ = f j.castSucc + m j.castSucc := he j
    simp only [h₀, zero_add, h₁, Finset.sum_add_distrib] at h
    rw [Fin.sum_univ_castSucc] at hn
    change n = f (Fin.last r) + _
    omega
end Matrices
end
section -- EntryOperatorBound
namespace Matrices
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {C : ℝ}
set_option maxHeartbeats 1100000 in
theorem entry_mulVec_bound (hC : 0 ≤ C) (h : ∀ i j, |A i j| ≤ C)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin x‖ ≤ n * C * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have row (i : Fin n) : (A.toEuclideanLin x i)^2 ≤ (n : ℝ) * (C^2 * ‖x‖^2) := by
    change (∑ j, A i j * x j)^2 ≤ _
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => A i j * x j)).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum _ _ (C^2)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (Nat.cast_nonneg _)
    intro j _
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((h i j).trans (le_abs_self C)))
      (sq_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  ring
set_option maxHeartbeats 1100000 in
theorem entry_operator_bound (hC : 0 ≤ C) (h : ∀ i j, |A i j| ≤ C) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ n * C :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (entry_mulVec_bound hC h)
set_option maxHeartbeats 1100000 in
open scoped Matrix.Norms.Elementwise in
theorem entry_operator_bound_two (h : ‖A‖ < 2) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ 2 * n := by
  rw [mul_comm]
  apply entry_operator_bound (by norm_num)
  intro i j
  rw [← Real.norm_eq_abs]
  exact (Matrix.norm_entry_le_entrywise_sup_norm A).trans h.le
end Matrices
end
section -- DetNormBound
namespace Matrices
open MeasureTheory Metric Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
set_option maxHeartbeats 1100000 in
theorem abs_det_le_opNorm (f : E →L[ℝ] E) :
    |LinearMap.det f.toLinearMap| ≤ ‖f‖ ^ finrank ℝ E := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have hs : f.toLinearMap '' closedBall (0 : E) 1 ⊆ closedBall (0 : E) ‖f‖ := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    exact (f.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  have he := measure_mono (μ := μ) hs
  rw [Measure.addHaar_image_linearMap, Measure.addHaar_closedBall' μ 0 (norm_nonneg f),
    ENNReal.mul_le_mul_iff_left (measure_closedBall_pos μ 0 zero_lt_one).ne'
      measure_closedBall_lt_top.ne] at he
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (norm_nonneg _) _)).mp he
set_option maxHeartbeats 1100000 in
theorem equiv_abs_det_bounds (e : E ≃L[ℝ] E) :
    (‖e.symm.toContinuousLinearMap‖ ^ finrank ℝ E)⁻¹ ≤ |LinearMap.det e.toLinearEquiv.toLinearMap| ∧
    |LinearMap.det e.toLinearEquiv.toLinearMap| ≤ ‖e.toContinuousLinearMap‖ ^ finrank ℝ E := by
  refine ⟨?_,abs_det_le_opNorm e.toContinuousLinearMap⟩
  have h := abs_det_le_opNorm e.symm.toContinuousLinearMap
  change |LinearMap.det e.toLinearEquiv.symm.toLinearMap| ≤ _ at h
  rw [LinearEquiv.det_coe_symm, abs_inv] at h
  have hp := abs_pos.mpr e.toLinearEquiv.isUnit_det'.ne_zero
  simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hp) h
end Matrices
end
section -- AveragingDetBound
namespace Matrices
open Matrix Real
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {C : ℝ}
set_option maxHeartbeats 1100000 in
theorem matrix_abs_det_le_pow (h : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ C) :
    |A.det| ≤ C ^ n := by
  have he := abs_det_le_opNorm A.toEuclideanLin.toContinuousLinearMap
  change |LinearMap.det A.toEuclideanLin| ≤ _ at he
  rw [finrank_euclideanSpace, Fintype.card_fin] at he
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) h n)
  convert he using 2 <;> try rfl
  rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
set_option maxHeartbeats 1100000 in
theorem matrix_log_det_bound (hu : IsUnit A) (_hC : 1 ≤ C)
    (h : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ C)
    (hi : ‖(A⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤ C) :
    |log (|A.det|)| ≤ n * log C := by
  have hp := abs_pos.mpr (A.isUnit_iff_isUnit_det.mp hu).ne_zero
  have hh := matrix_abs_det_le_pow hi
  rw [det_nonsing_inv, Ring.inverse_eq_inv, abs_inv] at hh
  rw [← log_pow, abs_le]
  constructor
  · rw [neg_le, ← log_inv]
    exact log_le_log (inv_pos.mpr hp) hh
  · exact log_le_log hp (matrix_abs_det_le_pow h)
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 1100000 in
theorem averaging_log_det_bound (hu : IsUnit A) (h : ‖A‖ < 2) (hi : ‖A⁻¹‖ < 2) :
    |log (|A.det|)| ≤ n * log (max 1 (2 * n : ℝ)) :=
  matrix_log_det_bound hu (le_max_left _ _)
    ((entry_operator_bound_two h).trans (le_max_right _ _))
    ((entry_operator_bound_two hi).trans (le_max_right _ _))
set_option maxHeartbeats 1100000 in
theorem integralGLMap_mul_abs_det (A : Matrix (Fin n) (Fin n) ℝ) (γ : GL (Fin n) ℤ) :
    |(A * (integralGLMap n γ).val).det| = |A.det| := by
  rw [det_mul, abs_mul, integralGLMap_abs_det, mul_one]
set_option maxHeartbeats 1100000 in
theorem averaging_translate_log_det_bound (hu : IsUnit A) (h : ‖A‖ < 2) (hi : ‖A⁻¹‖ < 2)
    (γ : GL (Fin n) ℤ) :
    |log (|(A * (integralGLMap n γ).val).det|)| ≤ n * log (max 1 (2 * n : ℝ)) := by
  rw [integralGLMap_mul_abs_det]
  exact averaging_log_det_bound hu h hi
end Matrices
end
section -- MatrixEuclideanEquiv
namespace Matrices
open Matrix Module
noncomputable section
variable {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
set_option maxHeartbeats 1100000 in
def matrixEuclideanEquiv (hu : IsUnit G) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { G.toEuclideanLin with
      invFun := (G⁻¹).toEuclideanLin
      left_inv := by
        intro x
        apply (euclideanCoordinates n).injective
        change G⁻¹ *ᵥ G *ᵥ (euclideanCoordinates n x) = _
        rw [mulVec_mulVec, nonsing_inv_mul _ (G.isUnit_iff_isUnit_det.mp hu), one_mulVec]
      right_inv := by
        intro x
        apply (euclideanCoordinates n).injective
        change G *ᵥ G⁻¹ *ᵥ (euclideanCoordinates n x) = _
        rw [mulVec_mulVec, mul_nonsing_inv _ (G.isUnit_iff_isUnit_det.mp hu), one_mulVec] }
set_option maxHeartbeats 1100000 in
theorem matrixEuclideanEquiv_column (hu : IsUnit G) (i : Fin n) :
    euclideanCoordinates n (matrixEuclideanEquiv hu (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      G.col i := by
  rw [EuclideanSpace.basisFun_apply]
  exact mulVec_single_one G i
set_option maxHeartbeats 1100000 in
open scoped Matrix.Norms.Elementwise in
theorem matrixEuclideanEquiv_norms (hu : IsUnit G) (h : ‖G‖ < 2) (hi : ‖G⁻¹‖ < 2) :
    ‖(matrixEuclideanEquiv hu).toContinuousLinearMap‖ ≤ 2 * n ∧
    ‖(matrixEuclideanEquiv hu).symm.toContinuousLinearMap‖ ≤ 2 * n :=
  ⟨entry_operator_bound_two h, entry_operator_bound_two hi⟩
set_option maxHeartbeats 1100000 in
theorem matrix_euclidean_basis_gl (hu : IsUnit G)
    (b : Basis (Fin n) ℤ ((euclideanIntegerLattice n).map
      ((matrixEuclideanEquiv hu).toLinearMap.restrictScalars ℤ))) :
    ∃ γ : GL (Fin n) ℤ, ∀ i j, (b j : EuclideanSpace ℝ (Fin n)) i =
      (G * (integralGLMap n γ).val) i j := by
  obtain ⟨γ,hγ⟩ := changed_euclidean_basis_gl (matrixEuclideanEquiv hu) b
  refine ⟨γ, fun i j => ?_⟩
  have he := congrArg (euclideanCoordinates n) (hγ j)
  simp only [map_sum, map_zsmul, matrixEuclideanEquiv_column] at he
  change euclideanCoordinates n (b j : EuclideanSpace ℝ (Fin n)) i = _
  rw [he, Finset.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  change γ a j • G i a = G i a * (γ a j : ℝ)
  rw [zsmul_eq_mul, mul_comm]
end
end Matrices
end
section -- FlagLevelRank
namespace Matrices
open Module Submodule Finset
variable {K V ι : Type*} [CommRing K] [Nontrivial K] [AddCommGroup V] [Module K V]
    [Fintype ι] {b : ι → V}
set_option maxHeartbeats 1100000 in
theorem finrank_prefix_span (hb : LinearIndependent K b) (level : ι → ℕ) (k : ℕ) :
    finrank K (span K (b '' {j | level j < k})) = Fintype.card {j // level j < k} := by
  have he : b '' {j | level j < k} = Set.range (fun j : {j // level j < k} => b j.val) := by
    ext x
    simp
  rw [he]
  exact finrank_span_eq_card (hb.comp _ Subtype.val_injective)
variable {r : ℕ} {level : ι → Fin r} {P : Fin (r+1) → Submodule K V}
end Matrices
end
section -- FlagColumnSpan
namespace Matrices
open Matrix Submodule Module
variable {n r : ℕ}
set_option maxHeartbeats 1100000 in
theorem changed_columns_span {G : Matrix (Fin n) (Fin n) ℝ}
    (hu : IsUnit G) (W : Submodule ℚ (Fin n → ℚ)) (s : Fin n → ℕ) (a : ℕ)
    (hk : finrank ℚ W = Fintype.card {j // s j < a})
    (γ : GL (Fin n) ℤ) (y : Fin n → EuclideanSpace ℝ (Fin n))
    (hb : ∀ j, s j < a → y j ∈ (euclideanSpan W).map (matrixEuclideanEquiv hu).toLinearMap)
    (hγ : ∀ i j, y j i = (G * (integralGLMap n γ).val) i j) :
    span ℚ ((fun j i => (γ i j : ℚ)) '' {j | s j < a}) = W := by
  let c (j : Fin n) := fun i => (γ i j : ℚ)
  apply Submodule.eq_of_le_of_finrank_le
  · apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change c j ∈ W
    obtain ⟨x,hx,hb'⟩ := hb j hj
    let z := (euclideanCoordinates n).symm (rationalToReal n (c j))
    have hz : euclideanCoordinates n z = (integralGLMap n γ).val.col j := by
      rw [show euclideanCoordinates n z = _ from
        (euclideanCoordinates n).apply_symm_apply (rationalToReal n (c j))]
      funext i
      change ((γ i j : ℚ) : ℝ) = (γ i j : ℝ)
      simp
    have he : x = z := by
      apply (matrixEuclideanEquiv hu).injective
      change (matrixEuclideanEquiv hu).toLinearMap x = _
      rw [hb']
      apply (euclideanCoordinates n).injective
      change euclideanCoordinates n (y j) = G *ᵥ euclideanCoordinates n z
      rw [hz]
      exact funext fun i => hγ i _
    apply (rationalToReal_mem_realSpan W).mp
    rw [he] at hx
    change euclideanCoordinates n z ∈ realSpan W at hx
    simpa only [z,ContinuousLinearEquiv.apply_symm_apply] using hx
  · let Q := GeneralLinearGroup.map (Int.castRingHom ℚ) γ
    have hv : LinearIndependent ℚ c := by
      apply (Matrix.mulVec_injective_iff (M := Q.val)).mp
      have hh : Function.LeftInverse ((Q⁻¹).val.mulVec) Q.val.mulVec := by
        intro x
        rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
      exact hh.injective
    exact (hk.trans (finrank_prefix_span hv s a).symm).le
set_option maxHeartbeats 1100000 in
theorem flagLevel_card_lt (m : Fin r → ℕ) (a : ℕ) :
    Fintype.card {j // (flagLevel m j).val < a} = ∑ i with i.val < a, m i := by
  have hh : (∑ j, if (flagLevel m j).val < a then (1:ℕ) else 0) =
      Fintype.card {j // (flagLevel m j).val < a} := by simp [Fintype.card_subtype]
  rw [← hh,← (orderedBlockIndex m).sum_comp
    (fun j => if (flagLevel m j).val < a then (1:ℕ) else 0), Fintype.sum_sigma, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < a <;> simp [flagLevel, hi]
end Matrices
end
section -- FlagLayer
namespace Matrices
open Submodule Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Γ : Submodule ℤ E) (P Q : Submodule ℝ E)
set_option maxHeartbeats 1100000 in
noncomputable def flagLayer := Q ⊓ Pᗮ
set_option maxHeartbeats 1100000 in
noncomputable def flagLayerLattice : Submodule ℤ (flagLayer P Q) :=
  (Γ ⊓ Q.restrictScalars ℤ).map
    ((flagLayer P Q).orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)
set_option maxHeartbeats 1100000 in
theorem flagLayer_zero {x : E} (hx : x ∈ P) :
    (flagLayer P Q).orthogonalProjectionOnto x = 0 := by
  rw [orthogonalProjectionOnto_eq_zero_iff]
  exact orthogonal_le (show flagLayer P Q ≤ Pᗮ from inf_le_right)
    (show x ∈ Pᗮᗮ by rwa [orthogonal_orthogonal])
set_option maxHeartbeats 1100000 in
theorem flagLayer_projection (h : P ≤ Q) {x : E} (hx : x ∈ Q) :
    ((flagLayer P Q).orthogonalProjectionOnto x : E) = (Pᗮ.orthogonalProjectionOnto x : E) := by
  have hm : (Pᗮ.orthogonalProjectionOnto x : E) ∈ flagLayer P Q := by
    refine ⟨?_,(Pᗮ.orthogonalProjectionOnto x).property⟩
    rw [P.orthogonalProjectionOnto_orthogonal]
    exact Q.sub_mem hx (h (P.orthogonalProjectionOnto x).property)
  let y : flagLayer P Q := ⟨_,hm⟩
  have hy : (flagLayer P Q).orthogonalProjectionOnto y.val = y :=
    orthogonalProjectionOnto_mem_subspace_eq_self _
  change (flagLayer P Q).orthogonalProjectionOnto (Pᗮ.orthogonalProjectionOnto x : E) = y at hy
  rw [P.orthogonalProjectionOnto_orthogonal] at hy
  change (flagLayer P Q).orthogonalProjectionOnto (x - (P.orthogonalProjectionOnto x : E)) = y at hy
  rw [map_sub,flagLayer_zero P Q (P.orthogonalProjectionOnto x).property,sub_zero] at hy
  exact congrArg Subtype.val hy
set_option maxHeartbeats 1100000 in
theorem flagLayer_remainder (h : P ≤ Q) {x : E} (hx : x ∈ Q) :
    x - ((flagLayer P Q).orthogonalProjectionOnto x : E) ∈ P := by
  rw [flagLayer_projection P Q h hx,P.orthogonalProjectionOnto_orthogonal]
  change x - (x - (P.orthogonalProjectionOnto x : E)) ∈ P
  rw [sub_sub_cancel]
  exact (P.orthogonalProjectionOnto x).property
set_option maxHeartbeats 1100000 in
theorem flagLayer_finrank (h : P ≤ Q) :
    finrank ℝ P + finrank ℝ (flagLayer P Q) = finrank ℝ Q := by
  have hu : P ⊔ flagLayer P Q = Q := by
    refine le_antisymm (sup_le h inf_le_left) fun x hx => ?_
    exact mem_sup.mpr ⟨_,flagLayer_remainder P Q h hx,_,((flagLayer P Q).orthogonalProjectionOnto x).property,
      sub_add_cancel _ _⟩
  have hi : P ⊓ flagLayer P Q = ⊥ :=
    (P.orthogonal_disjoint.mono_right (show flagLayer P Q ≤ Pᗮ from inf_le_right)).eq_bot
  rw [← Submodule.finrank_sup_add_finrank_inf_eq,hu,hi,finrank_bot,add_zero]
set_option maxHeartbeats 1100000 in
theorem flagLayerLattice_projected (h : P ≤ Q) {v : flagLayer P Q}
    (hv : v ∈ flagLayerLattice Γ P Q) :
    (⟨v.val,v.property.2⟩ : Pᗮ) ∈ Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ) := by
  obtain ⟨x,hx,rfl⟩ := hv
  exact ⟨x,hx.1,Subtype.ext (flagLayer_projection P Q h hx.2).symm⟩
set_option maxHeartbeats 1100000 in
theorem flagLayerLattice_discrete (h : P ≤ Q)
    [DiscreteTopology (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ))] :
    DiscreteTopology (flagLayerLattice Γ P Q) := by
  let L := flagLayerLattice Γ P Q
  let Δ := Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)
  let f : L → Δ := fun v => ⟨_,flagLayerLattice_projected Γ P Q h v.property⟩
  have hc : Continuous f :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have he : f ⁻¹' ({0} : Set Δ) = ({0} : Set L) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun he => Subtype.ext (Subtype.ext (congrArg (fun y : Δ => y.val.val) he)), by rintro rfl; rfl⟩
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  rw [← he]
  exact (isOpen_discrete _).preimage hc
set_option maxHeartbeats 1100000 in
theorem flagLayerLattice_full
    (hs : span ℝ ((Γ.comap (Q.subtype.restrictScalars ℤ)) : Set Q) = ⊤) :
    span ℝ (flagLayerLattice Γ P Q : Set (flagLayer P Q)) = ⊤ := by
  let F := (flagLayer P Q).orthogonalProjectionOnto.toLinearMap.comp Q.subtype
  have hf : Function.Surjective F := fun y => ⟨⟨y.val,y.property.1⟩,
    orthogonalProjectionOnto_mem_subspace_eq_self y⟩
  have he : span ℝ (F '' ((Γ.comap (Q.subtype.restrictScalars ℤ)) : Set Q)) = ⊤ := by
    rw [← map_span, hs, Submodule.map_top, LinearMap.range_eq_top.mpr hf]
  apply top_unique
  rw [← he]
  apply span_mono
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x.val,⟨hx,x.property⟩,rfl⟩
end Matrices
end
section -- FlagLift
namespace Matrices
open Submodule Module
noncomputable section
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Γ : Submodule ℤ E} {W : ℕ → Submodule ℝ E} {m : Fin r → ℕ}
set_option maxHeartbeats 1100000 in
abbrev layerAt (W : ℕ → Submodule ℝ E) (i : Fin r) := flagLayer (W i.val) (W (i.val+1))
set_option maxHeartbeats 1100000 in
structure FlagFrames (Γ : Submodule ℤ E) (W : ℕ → Submodule ℝ E) (m : Fin r → ℕ) where
  mono : Monotone W
  start : W 0 = ⊥
  last : W r = ⊤
  v : ∀ i, Fin (m i) → layerAt W i
  w : ∀ i, Fin (m i) → layerAt W i
  u : ∀ i, Fin (m i) → Fin (m i) → ℝ
  frame : ∀ i, ReducedFrame (v i) (w i) (u i)
  li : ∀ i, LinearIndependent ℝ (v i)
  intspan : ∀ i, span ℤ (Set.range (v i)) = flagLayerLattice Γ (W i.val) (W (i.val+1))
  full : ∀ i, span ℝ (Set.range (v i)) = ⊤
set_option maxHeartbeats 1100000 in
theorem flagFrames_nonempty (hm : Monotone W) (h0 : W 0 = ⊥) (hr : W r = ⊤)
    (hd : ∀ i, finrank ℝ (layerAt W i) = m i)
    (hdisc : ∀ i : Fin r, DiscreteTopology (Γ.map ((W i.val)ᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)))
    (hs : ∀ i : Fin r, span ℝ ((Γ.comap ((W (i.val+1)).subtype.restrictScalars ℤ)) :
      Set (W (i.val+1))) = ⊤) : Nonempty (FlagFrames Γ W m) := by
  have hh (i : Fin r) :
      ∃ (v w : Fin (m i) → layerAt W i) (u : Fin (m i) → Fin (m i) → ℝ),
        ReducedFrame v w u ∧ LinearIndependent ℝ v ∧
        span ℤ (Set.range v) = flagLayerLattice Γ (W i.val) (W (i.val+1)) := by
    have := hdisc i
    have := flagLayerLattice_discrete Γ _ _ (hm (Nat.le_succ i.val))
    exact exists_reduced_frame _ (flagLayerLattice_full Γ _ _ (hs i)) (hd i)
  choose v w u h hv hv' using hh
  exact ⟨⟨hm,h0,hr,v,w,u,h,hv,hv',fun i =>
    (hv i).span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin,hd])⟩⟩
namespace FlagFrames
variable (F : FlagFrames Γ W m)
set_option maxHeartbeats 1100000 in
theorem reduce_prefix (y : E) (a : ℕ) (ha : a ≤ r) :
    ∃ z ∈ Γ, z ∈ W a ∧ ∀ i : Fin r, i.val < a →
      ∃ t : Fin (m i) → ℝ, (∀ j, t j ∈ Set.Ico (0 : ℝ) 1) ∧
        (layerAt W i).orthogonalProjectionOnto (y-z) = ∑ j, t j • F.v i j := by
  induction a generalizing y with
  | zero => exact ⟨0,Γ.zero_mem,(W 0).zero_mem,fun i hi => by omega⟩
  | succ a ih =>
    let i : Fin r := ⟨a,ha⟩
    obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℝ).mp
      (show (layerAt W i).orthogonalProjectionOnto y ∈ span ℝ (Set.range (F.v i)) by
        rw [F.full]; trivial)
    have hm : (∑ j, ⌊c j⌋ • F.v i j) ∈ flagLayerLattice Γ (W a) (W (a+1)) := by
      rw [← F.intspan i]
      exact sum_mem fun j _ => smul_mem _ _ (subset_span (Set.mem_range_self j))
    obtain ⟨x,hx,hp⟩ := hm
    change (layerAt W i).orthogonalProjectionOnto x = _ at hp
    obtain ⟨z,hz,hza,ht⟩ := ih (y-x) (by omega)
    refine ⟨x+z,Γ.add_mem hx.1 hz,(W (a+1)).add_mem hx.2 (F.mono (Nat.le_succ a) hza),?_⟩
    intro k hk
    rw [← sub_sub]
    by_cases h : k.val < a
    · exact ht k h
    have he : k = i := Fin.ext (by change k.val = a; omega)
    subst k
    refine ⟨fun j => Int.fract (c j),fun j => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_⟩
    rw [map_sub,flagLayer_zero (W i.val) (W (i.val+1)) hza,sub_zero,map_sub,hp]
    simp only [Int.fract,sub_smul,Finset.sum_sub_distrib,Int.cast_smul_eq_zsmul,hc]
set_option maxHeartbeats 1100000 in
theorem lift (i : Fin r) (j : Fin (m i)) :
    ∃ y ∈ Γ, y ∈ W (i.val+1) ∧ (layerAt W i).orthogonalProjectionOnto y = F.v i j ∧
      ∀ p : Fin r, p < i → ∃ t : Fin (m p) → ℝ, (∀ a, t a ∈ Set.Ico (0 : ℝ) 1) ∧
        (layerAt W p).orthogonalProjectionOnto y = ∑ a, t a • F.v p a := by
  have hm : F.v i j ∈ flagLayerLattice Γ (W i.val) (W (i.val+1)) := by
    rw [← F.intspan]; exact subset_span (Set.mem_range_self _)
  obtain ⟨x,hx,hp⟩ := hm
  obtain ⟨z,hz,hza,ht⟩ := F.reduce_prefix x i.val i.isLt.le
  refine ⟨x-z,Γ.sub_mem hx.1 hz,(W _).sub_mem hx.2 (F.mono (Nat.le_succ _) hza),?_,ht⟩
  rw [map_sub,flagLayer_zero _ _ hza,sub_zero]
  exact hp
end FlagFrames
end
end Matrices
end
section -- FlagLiftBasis
namespace Matrices
open Submodule Module
noncomputable section
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Γ : Submodule ℤ E} {W : ℕ → Submodule ℝ E} {m : Fin r → ℕ}
set_option maxHeartbeats 1100000 in
structure FlagLifts (F : FlagFrames Γ W m) where
  y : BlockIndex m → E
  X : FlagShears m
  integral : ∀ i, y i ∈ Γ
  level : ∀ i, y i ∈ W (i.1.val+1)
  diag : ∀ i j, (layerAt W i).orthogonalProjectionOnto (y ⟨i,j⟩) = F.v i j
  cube : ∀ a i j, X a i j ∈ Set.Ico (0 : ℝ) 1
  proj : ∀ i k (h : i < k) j, (layerAt W i).orthogonalProjectionOnto (y ⟨k,j⟩) =
    ∑ a, X ⟨(i,k),h⟩ a j • F.v i a
set_option maxHeartbeats 1100000 in
theorem flagLifts_nonempty (F : FlagFrames Γ W m) : Nonempty (FlagLifts F) := by
  choose y hy hm hd ht using F.lift
  choose t tc te using ht
  exact ⟨⟨fun i => y i.1 i.2,fun p => Matrix.of (fun a j => t p.val.2 j p.val.1 p.property a),
    fun i => hy _ _,fun i => hm _ _,hd,fun p a j => tc _ j _ p.property a,
    fun i k h j => te k j i h⟩⟩
namespace FlagLifts
variable {F : FlagFrames Γ W m} (L : FlagLifts F)
set_option maxHeartbeats 1100000 in
theorem prefix_span (a : ℕ) (ha : a ≤ r) :
    span ℤ (L.y '' {i | i.1.val < a}) = Γ ⊓ (W a).restrictScalars ℤ := by
  induction a with
  | zero => simp [F.start]
  | succ a ih =>
    let i : Fin r := ⟨a,ha⟩
    let s := {j : BlockIndex m | j.1.val < a+1}
    let Y := span ℤ (L.y '' s)
    let p := (layerAt W i).orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ
    have hle : Y ≤ Γ ⊓ (W (a+1)).restrictScalars ℤ := by
      apply span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact ⟨L.integral _,F.mono (Nat.succ_le_of_lt hj) (L.level j)⟩
    refine le_antisymm hle fun x hx => ?_
    have hp : p x ∈ Y.map p := by
      have hpx : p x ∈ span ℤ (Set.range (F.v i)) := by
        rw [F.intspan]
        exact ⟨x,hx,rfl⟩
      refine (span_le.mpr ?_ : span ℤ (Set.range (F.v i)) ≤ Y.map p) hpx
      rintro _ ⟨j,rfl⟩
      exact ⟨L.y ⟨i,j⟩,subset_span ⟨⟨i,j⟩,Nat.lt_succ_self _,rfl⟩,L.diag i j⟩
    obtain ⟨z,hz,he⟩ := hp
    have hdiff := (Γ ⊓ (W (a+1)).restrictScalars ℤ).sub_mem hx (hle hz)
    have hzero : (layerAt W i).orthogonalProjectionOnto (x-z) = 0 := by
      change p (x-z) = 0
      rw [map_sub,he,sub_self]
    have hsub := flagLayer_remainder (W i.val) (W (i.val+1)) (F.mono (Nat.le_succ _)) hdiff.2
    rw [hzero,Submodule.coe_zero,sub_zero] at hsub
    have hm : x-z ∈ span ℤ (L.y '' {j | j.1.val < a}) := by
      rw [ih (by omega)]
      exact ⟨hdiff.1,hsub⟩
    have hy : x-z ∈ Y := span_mono (Set.image_mono
      (show {j : BlockIndex m | j.1.val < a} ⊆ s from fun _ hj => Nat.lt_succ_of_lt hj)) hm
    exact sub_add_cancel x z ▸ Y.add_mem hy hz
set_option maxHeartbeats 1100000 in
theorem generate : span ℤ (Set.range L.y) = Γ := by
  have he : {i : BlockIndex m | i.1.val < r} = Set.univ := Set.eq_univ_of_forall (fun i => i.1.isLt)
  simpa [he,F.last] using L.prefix_span r le_rfl
variable (hs : span ℝ (Γ : Set E) = ⊤) (hd : finrank ℝ E = ∑ i, m i)
set_option maxHeartbeats 1100000 in
include hs hd in
theorem independent : LinearIndependent ℝ L.y := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
  · rw [← hs]
    apply span_le.mpr
    conv_lhs => rw [← L.generate]
    exact span_le_restrictScalars ℤ ℝ _
  · rw [hd]
    exact (Fintype.card_congr (orderedBlockIndex m)).trans (Fintype.card_fin _)
set_option maxHeartbeats 1100000 in
def basis : Basis (BlockIndex m) ℤ Γ := frameIntBasis (L.independent hs hd) L.generate
set_option maxHeartbeats 1100000 in
@[simp] theorem basis_apply (i : BlockIndex m) : (L.basis hs hd i : E) = L.y i :=
  frameIntBasis_apply _ _ _
end FlagLifts
end
end Matrices
end
section -- CovolumeComparison
namespace Matrices
open MeasureTheory Module ZLattice
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
set_option maxHeartbeats 1100000 in
theorem covolume_comparison (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : E ≃L[ℝ] F) :
    (‖e.symm.toContinuousLinearMap‖ ^ finrank ℝ E)⁻¹ * covolume L ≤
      covolume (L.map (e.toLinearMap.restrictScalars ℤ)) ∧
    covolume (L.map (e.toLinearMap.restrictScalars ℤ)) ≤
      ‖e.toContinuousLinearMap‖ ^ finrank ℝ E * covolume L := by
  let g : F ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ F).equiv (stdOrthonormalBasis ℝ E)
    (finCongr e.toLinearEquiv.finrank_eq.symm)
  let a := g.toContinuousLinearEquiv.trans e
  let Λ := ZLattice.comap ℝ L g.toContinuousLinearEquiv.toLinearMap
  have he : L.map (e.toLinearMap.restrictScalars ℤ) =
      Λ.map (a.toLinearMap.restrictScalars ℤ) := by
    ext y
    change (∃ x ∈ L, e x = y) ↔ ∃ z, g z ∈ L ∧ e (g z) = y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨g.symm x,by simpa using hx,by simp⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨g z,hz,rfl⟩
  have hg : covolume Λ = covolume L :=
    covolume_comap L volume volume (e := g.toContinuousLinearEquiv) g.measurePreserving
  have h₁ : ‖a.toContinuousLinearMap‖ = ‖e.toContinuousLinearMap‖ :=
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv e.toContinuousLinearMap g
  have h₂ : ‖a.symm.toContinuousLinearMap‖ = ‖e.symm.toContinuousLinearMap‖ :=
    ContinuousLinearMap.opNorm_linearIsometryEquiv_comp g.symm e.symm.toContinuousLinearMap
  have h := equiv_abs_det_bounds a
  rw [h₁,h₂,← e.toLinearEquiv.finrank_eq] at h
  rw [he, lattice_covolume_map Λ a volume, hg]
  have hp := (covolume_pos L volume).le
  exact ⟨mul_le_mul_of_nonneg_right h.1 hp,mul_le_mul_of_nonneg_right h.2 hp⟩
end Matrices
end
section -- SubspaceChange
namespace Matrices
open MeasureTheory Module ZLattice
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E ≃L[ℝ] E) (P : Submodule ℝ E)
set_option maxHeartbeats 1100000 in
theorem submoduleMap_norm :
    ‖(e.submoduleMap P).toContinuousLinearMap‖ ≤ ‖e.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact e.toContinuousLinearMap.le_opNorm x.val
set_option maxHeartbeats 1100000 in
theorem submoduleMap_symm_norm :
    ‖(e.submoduleMap P).symm.toContinuousLinearMap‖ ≤ ‖e.symm.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact e.symm.toContinuousLinearMap.le_opNorm x.val
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 1100000 in
theorem subspace_covolume_comparison (L : Submodule ℤ P) [DiscreteTopology L] [IsZLattice ℝ L] :
    (‖e.symm.toContinuousLinearMap‖ ^ finrank ℝ P)⁻¹ * covolume L ≤
      covolume (L.map ((e.submoduleMap P).toLinearMap.restrictScalars ℤ)) ∧
    covolume (L.map ((e.submoduleMap P).toLinearMap.restrictScalars ℤ)) ≤
      ‖e.toContinuousLinearMap‖ ^ finrank ℝ P * covolume L := by
  have hc := covolume_comparison L (e.submoduleMap P)
  have hp := (covolume_pos L volume).le
  refine ⟨le_trans ?_ hc.1, hc.2.trans ?_⟩
  · apply mul_le_mul_of_nonneg_right _ hp
    apply inv_anti₀ _ (pow_le_pow_left₀ (norm_nonneg _) (submoduleMap_symm_norm e P) _)
    rcases subsingleton_or_nontrivial P with h | h
    · simp [finrank_zero_of_subsingleton]
    · have := (e.submoduleMap P).injective.nontrivial
      exact pow_pos (e.submoduleMap P).symm.norm_pos _
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (submoduleMap_norm e P) _) hp
end Matrices
end
section -- IntegerMinimum
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem euclidean_integer_minimum {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ euclideanIntegerLattice n) (h0 : x ≠ 0) : 1 ≤ ‖x‖ := by
  change euclideanCoordinates n x ∈ realIntegerLattice n at hx
  obtain ⟨z,hz⟩ := mem_realIntegerLattice.mp hx
  have hn : ∃ i, z i ≠ 0 := by
    by_contra! h
    apply h0
    apply (euclideanCoordinates n).injective
    rw [← hz]
    ext i
    simp [h]
  obtain ⟨i,hi⟩ := hn
  have ha : 1 ≤ |(z i : ℝ)| := by
    by_contra! h
    exact hi (int_eq_of_near (b := 0) (by simpa using h))
  have he : x i = (z i : ℝ) := by
    have := congrFun hz i
    simpa [euclideanCoordinates] using this.symm
  exact ha.trans (by simpa [← he] using PiLp.norm_apply_le x i)
end Matrices
end
section -- LatticeChange
namespace Matrices
open Submodule
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
set_option maxHeartbeats 1100000 in
theorem lattice_change_discrete (L : Submodule ℤ E) [DiscreteTopology L] (e : E ≃L[ℝ] F) :
    DiscreteTopology (L.map (e.toLinearMap.restrictScalars ℤ)) := by
  have := FiniteDimensional.proper ℝ E
  refine discrete_image_of_lift L _ ‖e.symm.toContinuousLinearMap‖ ?_
  intro x hx hnorm
  refine ⟨x,hx,rfl,?_⟩
  calc
    ‖x‖ = ‖e.symm (e x)‖ := by rw [e.symm_apply_apply]
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e x‖ := e.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans (by rw [mul_one])
set_option maxHeartbeats 1100000 in
omit [FiniteDimensional ℝ E] in
theorem lattice_change_full (L : Submodule ℤ E) (h : span ℝ (L : Set E) = ⊤)
    (e : E ≃L[ℝ] F) : span ℝ (L.map (e.toLinearMap.restrictScalars ℤ) : Set F) = ⊤ := by
  change span ℝ (e.toLinearMap '' (L : Set E)) = ⊤
  rw [← Submodule.map_span, h, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr e.surjective
end Matrices
end
section -- TransportMinimum
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem transport_integer_minimum {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (euclideanIntegerLattice n).map (e.toLinearMap.restrictScalars ℤ))
    (h0 : x ≠ 0) : ‖e.symm.toContinuousLinearMap‖⁻¹ ≤ ‖x‖ := by
  obtain ⟨z,hz,rfl⟩ := hx
  have hz0 : z ≠ 0 := by intro h; exact h0 (by rw [h, map_zero])
  have he : 1 ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e z‖ :=
    (euclidean_integer_minimum hz hz0).trans (by
      have := e.symm.toContinuousLinearMap.le_opNorm (e z)
      simpa using this)
  have hn : 0 < ‖e.symm.toContinuousLinearMap‖ := by
    by_contra! h
    have hh := le_antisymm h (norm_nonneg e.symm.toContinuousLinearMap)
    rw [hh, zero_mul] at he
    norm_num at he
  change ‖e.symm.toContinuousLinearMap‖⁻¹ ≤ ‖e z‖
  simpa only [one_div] using (div_le_iff₀ hn).mpr (show 1 ≤ ‖e z‖ * ‖e.symm.toContinuousLinearMap‖ by simpa [mul_comm] using he)
end Matrices
end
section -- GramAppend
namespace Matrices
open Matrix Module Submodule
set_option maxHeartbeats 1100000 in
theorem gram_append {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {P : Submodule ℝ E} [P.HasOrthogonalProjection]
    (b : Basis ι ℝ P) (x : E) :
    (gram ℝ (Sum.elim (fun i => (b i : E)) (fun _ : Unit => x))).det =
      (gram ℝ b).det * ‖Pᗮ.orthogonalProjectionOnto x‖ ^ 2 := by
  let A := gram ℝ b
  let B : Matrix ι Unit ℝ := Matrix.of fun i _ => inner ℝ (b i : E) x
  let C : Matrix Unit ι ℝ := Matrix.of fun _ i => inner ℝ x (b i : E)
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ => inner ℝ x x
  let p := P.orthogonalProjectionOnto x
  let c : Matrix Unit ι ℝ := Matrix.of fun _ i => b.repr p i
  have he : gram ℝ (Sum.elim (fun i => (b i : E)) (fun _ : Unit => x)) =
      fromBlocks A B C D := by
    ext (i|i) (j|j) <;> rfl
  have hC : c * A = C := by
    ext i j
    simp only [c, A, C, Matrix.mul_apply, Matrix.of_apply, gram_apply]
    simp_rw [← real_inner_smul_left, ← sum_inner]
    rw [b.sum_repr]
    exact P.inner_orthogonalProjectionOnto_eq_of_mem_right (b j) x
  have hD : (-(c * B) + D).det = ‖Pᗮ.orthogonalProjectionOnto x‖ ^ 2 := by
    rw [det_unique]
    simp only [c, B, D, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply]
    have hp : (∑ i, b.repr p i • (b i : E)) = (p : E) := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using congrArg P.subtype (b.sum_repr p)
    simp_rw [← real_inner_smul_left, ← sum_inner]
    rw [hp, neg_add_eq_sub, ← inner_sub_left]
    have hx : x - (p : E) = (Pᗮ.orthogonalProjectionOnto x : E) := by
      rw [P.orthogonalProjectionOnto_orthogonal]; rfl
    rw [hx, ← Pᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left, real_inner_self_eq_norm_sq]
  have hc : (fromBlocks (1 : Matrix ι ι ℝ) 0 (-c) (1 : Matrix Unit Unit ℝ)).det = 1 := by
    rw [det_fromBlocks_zero₁₂, det_one, det_one, one_mul]
  rw [he, ← one_mul (fromBlocks A B C D).det, ← hc, ← Matrix.det_mul, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.neg_mul, hC, neg_add_cancel]
  rw [det_fromBlocks_zero₂₁, hD]
end Matrices
end
section -- ProjectedMinimum
namespace Matrices
open Matrix Module Submodule
variable {n : ℕ} (W : Submodule ℚ (Fin n → ℚ))
set_option maxHeartbeats 1100000 in
theorem projectedLattice_sq_integer {y : (euclideanSpan W)ᗮ} (hy : y ∈ projectedLattice W) :
    ∃ d : ℤ, (rationalHeight W * ‖y‖)^2 = (d : ℝ) := by
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨v,w,u,h,hv,hs⟩ := euclideanSection_reduced W
  let b := basisOfLinearIndependentOfCardEqFinrank' v hv
    ((Fintype.card_fin _).trans (euclideanSpan_finrank W).symm)
  have hb : ⇑b = v := by simp [b]
  let a := Sum.elim (fun i => (b i : EuclideanSpace ℝ (Fin n))) (fun _ : Unit => x)
  have ha (i) : a i ∈ euclideanIntegerLattice n := by
    cases i with
    | inl i =>
      change b i ∈ euclideanSection W
      rw [← hs,hb]
      exact subset_span (Set.mem_range_self i)
    | inr i => exact hx
  let t : Submodule ℚ (Fin n → ℚ) := ⊤
  let z := fun i => (⟨a i, by rw [show euclideanSpan t = ⊤ from euclideanSpan_top]; trivial⟩ :
    euclideanSpan t)
  obtain ⟨d,hd⟩ := integral_gram_det t (v := z) (fun i => ha i)
  change (gram ℝ a).det = (d : ℝ) at hd
  refine ⟨d,?_⟩
  change (rationalHeight W * ‖(euclideanSpan W)ᗮ.orthogonalProjectionOnto x‖)^2 = _
  rw [← hd, gram_append b x, hb, mul_pow, rationalHeight_sq_eq_gram W h hv rfl hs]
set_option maxHeartbeats 1100000 in
theorem projectedLattice_minimum {y : (euclideanSpan W)ᗮ} (hy : y ∈ projectedLattice W)
    (h0 : y ≠ 0) : (rationalHeight W)⁻¹ ≤ ‖y‖ := by
  obtain ⟨d,hd⟩ := projectedLattice_sq_integer W hy
  have hp := mul_pos (rationalHeight_pos W) (norm_pos_iff.mpr h0)
  have hpos : (0 : ℤ) < d := Int.cast_pos (R := ℝ) |>.mp (hd ▸ sq_pos_of_pos hp)
  rw [inv_le_iff_one_le_mul₀ (rationalHeight_pos W), mul_comm]
  apply le_of_sq_le_sq _ hp.le
  rw [hd,one_pow]
  exact_mod_cast (show (1 : ℤ) ≤ d from hpos)
end Matrices
end
section -- LogWindow
namespace Matrices.ReducedFrame
open Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {v w : Fin (n+1) → E} {u : Fin (n+1) → Fin (n+1) → ℝ}
set_option maxHeartbeats 1100000 in
theorem log_window (h : ReducedFrame v w u) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hfirst : -A ≤ log ‖w 0‖) (hprod : log (∏ i, ‖w i‖) ≤ B)
    (i : Fin (n+1)) :
    |log ‖w i‖| ≤ B + (n+1 : ℝ) * (A + n * log 2) := by
  have hp (j) := norm_pos_iff.mpr (h.nz j)
  have hl := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have hlb (j : Fin (n+1)) : -(A + n * log 2) ≤ log ‖w j‖ := by
    have hh := log_le_log (hp 0) (h.norm_w_le (Fin.zero_le j))
    rw [log_mul (by positivity) (hp j).ne', log_pow, Fin.val_zero, Nat.sub_zero] at hh
    have hj : (j.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    linarith [mul_le_mul_of_nonneg_right hj hl]
  rw [Real.log_prod (fun j _ => (hp j).ne')] at hprod
  have hs := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => hlb j)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hs
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hprod
  have hx : 0 ≤ A + n * log 2 := by positivity
  exact abs_le.mpr ⟨by linarith [hlb i, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hx],
    by linarith⟩
end Matrices.ReducedFrame
end
section -- ProjectedLogWindow
namespace Matrices
open Real Submodule Module
set_option maxHeartbeats 1100000 in
theorem ReducedFrame.first_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {v w : Fin (n+1) → E} {u : Fin (n+1) → Fin (n+1) → ℝ}
    (h : ReducedFrame v w u) : v 0 = w 0 := by
  rw [h.repr 0, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _), h.diag, one_smul]
  intro i _ hi
  rw [h.lower _ _ (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hi)), zero_smul]
variable {m n : ℕ} (W : Submodule ℚ (Fin m → ℚ))
    {v w : Fin (n+1) → (euclideanSpan W)ᗮ} {u : Fin (n+1) → Fin (n+1) → ℝ}
end Matrices
end
section -- ChangedSectionLog
namespace Matrices
open Real Submodule Module ZLattice
variable {m n : ℕ} (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (W : Submodule ℚ (Fin m → ℚ))
set_option maxHeartbeats 1100000 in
noncomputable def changedSection : Submodule ℤ ((euclideanSpan W).map e.toLinearMap) :=
  (euclideanSection W).map ((e.submoduleMap (euclideanSpan W)).toLinearMap.restrictScalars ℤ)
set_option maxHeartbeats 1100000 in
theorem changedSection_eq :
    changedSection e W = ((euclideanIntegerLattice m).map (e.toLinearMap.restrictScalars ℤ)).comap
      (((euclideanSpan W).map e.toLinearMap).subtype.restrictScalars ℤ) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.val,hx,rfl⟩
  · rintro ⟨x,hx,he⟩
    change e x = y.val at he
    have hm : x ∈ euclideanSpan W := by
      obtain ⟨z,hz,hzy⟩ := y.property
      exact e.injective (hzy.trans he.symm) ▸ hz
    exact ⟨⟨x,hm⟩,hx,Subtype.ext he⟩
set_option maxHeartbeats 1100000 in
instance changedSection_discrete : DiscreteTopology (changedSection e W) :=
  lattice_change_discrete (euclideanSection W) (e.submoduleMap (euclideanSpan W))
set_option maxHeartbeats 1100000 in
theorem changedSection_span :
    span ℝ (changedSection e W : Set ((euclideanSpan W).map e.toLinearMap)) = ⊤ :=
  lattice_change_full _ (euclideanSection_span W) (e.submoduleMap (euclideanSpan W))
set_option maxHeartbeats 1100000 in
theorem changedSection_covolume :
    (‖e.symm.toContinuousLinearMap‖ ^ finrank ℚ W)⁻¹ * rationalHeight W ≤
      covolume (changedSection e W) ∧
    covolume (changedSection e W) ≤ ‖e.toContinuousLinearMap‖ ^ finrank ℚ W * rationalHeight W := by
  rw [← euclideanSpan_finrank]
  exact subspace_covolume_comparison e (euclideanSpan W) (euclideanSection W)
set_option maxHeartbeats 1100000 in
theorem changedSection_minimum {C : ℝ} (hi : ‖e.symm.toContinuousLinearMap‖ ≤ C)
    {x : (euclideanSpan W).map e.toLinearMap} (hx : x ∈ changedSection e W)
    (h0 : x ≠ 0) : 1 / C ≤ ‖x‖ := by
  have hn : x.val ≠ 0 := fun he => h0 (Subtype.ext he)
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := ⟨⟨x.val,0,hn⟩⟩
  rw [changedSection_eq] at hx
  rw [one_div]
  exact (inv_anti₀ e.symm.norm_pos hi).trans (transport_integer_minimum e hx hn)
set_option maxHeartbeats 1100000 in
theorem changed_section_log_window {C : ℝ} (hC : 1 ≤ C)
    (he : ‖e.toContinuousLinearMap‖ ≤ C) (hi : ‖e.symm.toContinuousLinearMap‖ ≤ C)
    {v w : Fin (n+1) → (euclideanSpan W).map e.toLinearMap}
    {u : Fin (n+1) → Fin (n+1) → ℝ} (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v)
    (hs : span ℤ (Set.range v) = changedSection e W) (i : Fin (n+1)) :
    |log ‖w i‖| ≤ (n+1 : ℝ) * log C + log (rationalHeight W) +
      (n+1 : ℝ) * (log C + n * log 2) := by
  have hspan : span ℝ (Set.range v) = ⊤ := by
    apply top_unique
    rw [← changedSection_span e W, ← hs]
    exact span_le.mpr (span_le_restrictScalars ℤ ℝ _)
  have hd : finrank ℝ ((euclideanSpan W).map e.toLinearMap) = n + 1 := by
    have hh := finrank_span_eq_card hv
    rwa [hspan, finrank_top, Fintype.card_fin] at hh
  have hd' := (euclideanSpan_finrank W).symm.trans
    ((e.submoduleMap (euclideanSpan W)).toLinearEquiv.finrank_eq.trans hd)
  have hw : w 0 ∈ changedSection e W := by
    rw [← h.first_eq, ← hs]
    exact subset_span (Set.mem_range_self _)
  have hp := rationalHeight_pos W
  have hc := zero_lt_one.trans_le hC
  have hf := log_le_log (one_div_pos.mpr hc) (changedSection_minimum e W hi hw (h.nz 0))
  rw [one_div,log_inv] at hf
  have hprod : (∏ j, ‖w j‖) ≤ C ^ (n+1) * rationalHeight W := by
    rw [← h.covolume_eq hv hd hs]
    have hb := (changedSection_covolume e W).2
    rw [hd'] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) he _) hp.le)
  have hl := log_le_log (Finset.prod_pos fun j _ => norm_pos_iff.mpr (h.nz j)) hprod
  rw [log_mul (pow_ne_zero _ hc.ne') hp.ne', log_pow, Nat.cast_add, Nat.cast_one] at hl
  exact h.log_window (log_nonneg hC)
    (add_nonneg (mul_nonneg (by positivity) (log_nonneg hC)) (log_nonneg (one_le_rationalHeight W)))
    hf hl i
end Matrices
end
section -- QuotientChange
namespace Matrices
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : E ≃L[ℝ] E) (P : Submodule ℝ E)
set_option maxHeartbeats 1100000 in
theorem project_after_change {Q : Submodule ℝ E} (h : ∀ x ∈ P, e x ∈ Q) (x : E) :
    Qᗮ.orthogonalProjectionOnto (e (Pᗮ.orthogonalProjectionOnto x : E)) =
      Qᗮ.orthogonalProjectionOnto (e x) := by
  rw [P.orthogonalProjectionOnto_orthogonal]
  change Qᗮ.orthogonalProjectionOnto (e (x - (P.orthogonalProjectionOnto x : E))) = _
  rw [map_sub, map_sub, orthogonalProjectionOnto_orthogonal_apply_eq_zero
    (h _ (P.orthogonalProjectionOnto x).property), sub_zero]
set_option maxHeartbeats 1100000 in
noncomputable def quotientChange : Pᗮ ≃L[ℝ] (P.map e.toLinearMap)ᗮ where
  toFun y := (P.map e.toLinearMap)ᗮ.orthogonalProjectionOnto (e y.val)
  invFun z := Pᗮ.orthogonalProjectionOnto (e.symm z.val)
  left_inv y := by
    have hh : ∀ x ∈ P.map e.toLinearMap, e.symm x ∈ P := by
      rintro _ ⟨x,hx,rfl⟩
      change e.symm (e x) ∈ P
      simpa using hx
    dsimp only
    rw [project_after_change e.symm _ hh, e.symm_apply_apply,
      orthogonalProjectionOnto_mem_subspace_eq_self]
  right_inv z := by
    have hh : ∀ x ∈ P, e x ∈ P.map e.toLinearMap := fun x hx => ⟨x,hx,rfl⟩
    dsimp only
    rw [project_after_change e _ hh, e.apply_symm_apply,
      orthogonalProjectionOnto_mem_subspace_eq_self]
  map_add' x y := by simp
  map_smul' c x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
set_option maxHeartbeats 1100000 in
theorem quotientChange_projection (x : E) :
    quotientChange e P (Pᗮ.orthogonalProjectionOnto x) =
      (P.map e.toLinearMap)ᗮ.orthogonalProjectionOnto (e x) :=
  project_after_change e P (Q := P.map e.toLinearMap) (fun z hz => ⟨z,hz,rfl⟩) x
set_option maxHeartbeats 1100000 in
theorem quotientChange_norm :
    ‖(quotientChange e P).toContinuousLinearMap‖ ≤ ‖e.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact ((P.map e.toLinearMap)ᗮ.norm_orthogonalProjectionOnto_apply_le (e x.val)).trans
    (e.toContinuousLinearMap.le_opNorm x.val)
set_option maxHeartbeats 1100000 in
theorem quotientChange_symm_norm :
    ‖(quotientChange e P).symm.toContinuousLinearMap‖ ≤ ‖e.symm.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact (Pᗮ.norm_orthogonalProjectionOnto_apply_le (e.symm x.val)).trans
    (e.symm.toContinuousLinearMap.le_opNorm x.val)
end Matrices
end
section -- ProjectedChangeLattice
namespace Matrices
open Submodule
set_option maxHeartbeats 1100000 in
theorem projected_change_lattice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (e : E ≃L[ℝ] E) (P : Submodule ℝ E) (Γ : Submodule ℤ E) :
    (Γ.map (e.toLinearMap.restrictScalars ℤ)).map
      ((P.map e.toLinearMap)ᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ) =
    (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)).map
      ((quotientChange e P).toLinearMap.restrictScalars ℤ) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  exact (quotientChange_projection e P x).symm
variable {n : ℕ} (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (W : Submodule ℚ (Fin n → ℚ))
set_option maxHeartbeats 1100000 in
noncomputable def changedProjectedLattice :
    Submodule ℤ ((euclideanSpan W).map e.toLinearMap)ᗮ :=
  ((euclideanIntegerLattice n).map (e.toLinearMap.restrictScalars ℤ)).map
    (((euclideanSpan W).map e.toLinearMap)ᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)
set_option maxHeartbeats 1100000 in
theorem changedProjectedLattice_eq :
    changedProjectedLattice e W =
      (projectedLattice W).map ((quotientChange e (euclideanSpan W)).toLinearMap.restrictScalars ℤ) :=
  projected_change_lattice e (euclideanSpan W) (euclideanIntegerLattice n)
set_option maxHeartbeats 1100000 in
instance changedProjectedLattice_discrete : DiscreteTopology (changedProjectedLattice e W) := by
  rw [changedProjectedLattice_eq]
  exact lattice_change_discrete _ _
set_option maxHeartbeats 1100000 in
theorem changedProjectedLattice_span :
    span ℝ (changedProjectedLattice e W : Set ((euclideanSpan W).map e.toLinearMap)ᗮ) = ⊤ := by
  rw [changedProjectedLattice_eq]
  exact lattice_change_full _ (projectedLattice_span W) _
end Matrices
end
section -- ChangedProjectedBounds
namespace Matrices
open Module Submodule ZLattice
variable {n : ℕ} (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (W : Submodule ℚ (Fin n → ℚ))
set_option maxHeartbeats 1100000 in
theorem changedProjectedLattice_covolume :
    (‖e.symm.toContinuousLinearMap‖ ^ finrank ℝ (euclideanSpan W)ᗮ)⁻¹ / rationalHeight W ≤
      covolume (changedProjectedLattice e W) ∧
    covolume (changedProjectedLattice e W) ≤
      ‖e.toContinuousLinearMap‖ ^ finrank ℝ (euclideanSpan W)ᗮ / rationalHeight W := by
  let Q := quotientChange e (euclideanSpan W)
  have hc := covolume_comparison (projectedLattice W) Q
  rw [projectedLattice_covolume] at hc
  rw [changedProjectedLattice_eq, div_eq_mul_inv, div_eq_mul_inv]
  have hp := (inv_pos.mpr (rationalHeight_pos W)).le
  refine ⟨le_trans ?_ hc.1, hc.2.trans ?_⟩
  · apply mul_le_mul_of_nonneg_right _ hp
    apply inv_anti₀ _ (pow_le_pow_left₀ (norm_nonneg _) (quotientChange_symm_norm e _) _)
    rcases subsingleton_or_nontrivial (euclideanSpan W)ᗮ with h | h
    · simp [finrank_zero_of_subsingleton]
    · have := Q.injective.nontrivial
      exact pow_pos Q.symm.norm_pos _
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (quotientChange_norm e _) _) hp
set_option maxHeartbeats 1100000 in
theorem changedProjectedLattice_minimum {y : ((euclideanSpan W).map e.toLinearMap)ᗮ}
    (hy : y ∈ changedProjectedLattice e W) (h0 : y ≠ 0) :
    1 / (rationalHeight W * ‖e.symm.toContinuousLinearMap‖) ≤ ‖y‖ := by
  rw [changedProjectedLattice_eq] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  let Q := quotientChange e (euclideanSpan W)
  have hx0 : x ≠ 0 := by
    intro he
    exact h0 (by rw [he,map_zero])
  have he : (rationalHeight W)⁻¹ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖Q x‖ := by
    calc
      _ ≤ ‖x‖ := projectedLattice_minimum W hx hx0
      _ = ‖Q.symm (Q x)‖ := by rw [Q.symm_apply_apply]
      _ ≤ ‖Q.symm.toContinuousLinearMap‖ * ‖Q x‖ := Q.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right (quotientChange_symm_norm e _) (norm_nonneg _)
  have hp := rationalHeight_pos W
  have hn := pos_of_mul_pos_left ((inv_pos.mpr hp).trans_le he) (norm_nonneg _)
  change 1 / (rationalHeight W * ‖e.symm.toContinuousLinearMap‖) ≤ ‖Q x‖
  rw [← div_div, one_div, div_le_iff₀ hn, mul_comm]
  exact he
end Matrices
end
section -- ChangedProjectedLog
namespace Matrices
open Real Submodule Module
variable {m n : ℕ} (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (W : Submodule ℚ (Fin m → ℚ))
set_option maxHeartbeats 1100000 in
theorem changed_projected_log_window {C : ℝ} (hC : 1 ≤ C)
    (he : ‖e.toContinuousLinearMap‖ ≤ C) (hi : ‖e.symm.toContinuousLinearMap‖ ≤ C)
    {v w : Fin (n+1) → ((euclideanSpan W).map e.toLinearMap)ᗮ}
    {u : Fin (n+1) → Fin (n+1) → ℝ} (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v)
    (hs : span ℤ (Set.range v) = changedProjectedLattice e W) (i : Fin (n+1)) :
    |log ‖w i‖| ≤ (n+1 : ℝ) * log C +
      (n+1 : ℝ) * (log (rationalHeight W) + log C + n * log 2) := by
  have hspan : span ℝ (Set.range v) = ⊤ := by
    apply top_unique
    rw [← changedProjectedLattice_span e W, ← hs]
    exact span_le.mpr (span_le_restrictScalars ℤ ℝ _)
  have hd : finrank ℝ ((euclideanSpan W).map e.toLinearMap)ᗮ = n + 1 := by
    have hh := finrank_span_eq_card hv
    rwa [hspan, finrank_top, Fintype.card_fin] at hh
  have hd' := (quotientChange e (euclideanSpan W)).toLinearEquiv.finrank_eq.trans hd
  have hw : w 0 ∈ changedProjectedLattice e W := by
    rw [← h.first_eq, ← hs]
    exact subset_span (Set.mem_range_self _)
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    ⟨⟨(w 0).val,0,fun h0 => h.nz 0 (Subtype.ext h0)⟩⟩
  have hp := rationalHeight_pos W
  have hc := zero_lt_one.trans_le hC
  have hmin : 1 / (rationalHeight W * C) ≤ ‖w 0‖ :=
    (one_div_le_one_div_of_le (mul_pos hp e.symm.norm_pos)
      (mul_le_mul_of_nonneg_left hi hp.le)).trans
        (changedProjectedLattice_minimum e W hw (h.nz 0))
  have hf := log_le_log (one_div_pos.mpr (mul_pos hp hc)) hmin
  rw [one_div,log_inv,log_mul hp.ne' hc.ne'] at hf
  have hprod : (∏ j, ‖w j‖) ≤ C ^ (n+1) := by
    rw [← h.covolume_eq hv hd hs]
    have hb := (changedProjectedLattice_covolume e W).2
    rw [hd'] at hb
    exact hb.trans ((div_le_self (by positivity) (one_le_rationalHeight W)).trans
      (pow_le_pow_left₀ (norm_nonneg _) he _))
  have hl := log_le_log (Finset.prod_pos fun j _ => norm_pos_iff.mpr (h.nz j)) hprod
  rw [log_pow, Nat.cast_add, Nat.cast_one] at hl
  exact h.log_window (add_nonneg (log_nonneg (one_le_rationalHeight W)) (log_nonneg hC))
    (mul_nonneg (by positivity) (log_nonneg hC)) hf hl i
end Matrices
end
section -- AdaptedReducedPair
namespace Matrices
open Real Submodule Module
variable {n k l : ℕ} (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (W : Submodule ℚ (Fin n → ℚ))
set_option maxHeartbeats 1100000 in
theorem changedSection_finrank :
    finrank ℝ ((euclideanSpan W).map e.toLinearMap) = finrank ℚ W :=
  (e.submoduleMap (euclideanSpan W)).toLinearEquiv.finrank_eq.symm.trans (euclideanSpan_finrank W)
set_option maxHeartbeats 1100000 in
theorem changedProjected_finrank :
    finrank ℝ ((euclideanSpan W).map e.toLinearMap)ᗮ = n - finrank ℚ W := by
  have hd := ((euclideanSpan W).map e.toLinearMap).finrank_add_finrank_orthogonal
  rw [changedSection_finrank, finrank_euclideanSpace_fin] at hd
  omega
end Matrices
end
section -- FlagChangedFrames
namespace Matrices
open Submodule Module Real
noncomputable section
variable {n r : ℕ} (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (W : ℕ → Submodule ℚ (Fin n → ℚ))
set_option maxHeartbeats 1100000 in
abbrev changedLattice := (euclideanIntegerLattice n).map (e.toLinearMap.restrictScalars ℤ)
set_option maxHeartbeats 1100000 in
abbrev changedFlag (i : ℕ) := (euclideanSpan (W i)).map e.toLinearMap
set_option maxHeartbeats 1100000 in
theorem changedLattice_full :
    span ℝ (changedLattice e : Set (EuclideanSpace ℝ (Fin n))) = ⊤ :=
  lattice_change_full (euclideanIntegerLattice n) IsZLattice.span_top e
set_option maxHeartbeats 1100000 in
theorem changedFlag_mono (hw : Monotone W) : Monotone (changedFlag e W) := by
  intro i j hij
  apply Submodule.map_mono
  apply Submodule.comap_mono
  apply span_mono
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨x.val,hw hij x.property⟩,rfl⟩
set_option maxHeartbeats 1100000 in
theorem prefix_sum_step (m : Fin r → ℕ) (i : Fin r) :
    (∑ j with j.val < i.val, m j) + m i = ∑ j with j.val < i.val+1, m j := by
  have he : (Finset.univ.filter fun j : Fin r => j.val < i.val+1) =
      insert i (Finset.univ.filter fun j => j.val < i.val) := by
    ext j
    simp [Fin.ext_iff]
    omega
  rw [he,Finset.sum_insert (by simp),add_comm]
set_option maxHeartbeats 1100000 in
theorem changedFlag_frames (m : Fin r → ℕ) (hm : ∑ i, m i = n)
    (hw : Monotone W) (hd : ∀ a, finrank ℚ (W a) = ∑ j with j.val < a, m j) :
    Nonempty (FlagFrames (changedLattice e) (changedFlag e W) m) := by
  have hh (i : ℕ) : finrank ℝ (changedFlag e W i) = ∑ j with j.val < i, m j :=
    (changedSection_finrank e (W i)).trans (hd i)
  apply flagFrames_nonempty (changedFlag_mono e W hw)
  · symm
    apply Submodule.eq_of_le_of_finrank_le bot_le
    rw [hh]
    simp
  · apply Submodule.eq_top_of_finrank_eq
    rw [hh,Finset.filter_true_of_mem (by intro i _; exact i.isLt),hm,finrank_euclideanSpace_fin]
  · intro i
    have hl := flagLayer_finrank _ _ (changedFlag_mono e W hw (Nat.le_succ i.val))
    rw [hh,hh,← prefix_sum_step m i] at hl
    exact Nat.add_left_cancel hl
  · intro i
    exact changedProjectedLattice_discrete e (W i.val)
  · intro i
    rw [show (changedLattice e).comap ((changedFlag e W (i.val+1)).subtype.restrictScalars ℤ) =
      changedSection e (W (i.val+1)) from (changedSection_eq _ _).symm]
    exact changedSection_span _ _
end
end Matrices
end
section -- FlagEntryAdapted
namespace Matrices
open Matrix Module Submodule
noncomputable section
variable {r n : ℕ}
set_option maxHeartbeats 1100000 in
theorem unimodular_flag_columns (m : Fin r → ℕ)
    (W : ℕ → RatSpace (∑ i, m i)) (hw : Monotone W)
    (hd : ∀ a, finrank ℚ (W a) = ∑ j with j.val < a, m j) :
    ∃ γ : GL (Fin (∑ i, m i)) ℤ, HasFlagColumns m γ W := by
  let G := (1 : OrderedSquare m ℝ)
  have hu : IsUnit G := isUnit_one
  let e := matrixEuclideanEquiv hu
  obtain ⟨F⟩ := changedFlag_frames e W m rfl hw hd
  obtain ⟨L⟩ := flagLifts_nonempty F
  let b := (L.basis (changedLattice_full e) (by simp)).reindex (orderedBlockIndex m)
  obtain ⟨γ,hγ⟩ := matrix_euclidean_basis_gl hu b
  have hy : ∀ i j, L.y ((orderedBlockIndex m).symm j) i =
      (G * (integralGLMap _ γ).val) i j := by
    intro i j
    simpa only [b,Basis.reindex_apply,FlagLifts.basis_apply] using hγ i j
  refine ⟨γ,fun j => ?_⟩
  apply changed_columns_span hu (W j.val) (fun k => (flagLevel m k).val) j.val
    ((hd j.val).trans (flagLevel_card_lt m j.val).symm)
    γ (fun k => L.y ((orderedBlockIndex m).symm k)) _ hy
  intro k hk
  exact F.mono (Nat.succ_le_of_lt hk) (L.level _)
set_option maxHeartbeats 1100000 in
def flagExtension (F : Fin r → RatSpace n) (i : ℕ) :=
  flagEndpoints F ⟨min i (r+1),by omega⟩
set_option maxHeartbeats 1100000 in
@[simp] theorem flagExtension_at (F : Fin r → RatSpace n) (i : Fin (r+2)) :
    flagExtension F i.val = flagEndpoints F i := by
  unfold flagExtension
  congr 1
  exact Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
set_option maxHeartbeats 1100000 in
@[simp] theorem flagExtension_inner (F : Fin r → RatSpace n) (i : Fin r) :
    flagExtension F i.succ.val = F i :=
  (flagExtension_at F i.succ.castSucc).trans (flagEndpoints_inner F i)
set_option maxHeartbeats 1100000 in
theorem flagExtension_rank {m : Fin (r+1) → ℕ} (F : Fin r → RatSpace n)
    (hs : flagSteps m ⊥ F) (hn : ∑ i, m i = n) (a : ℕ) :
    finrank ℚ (flagExtension F a) = ∑ j with j.val < a, m j := by
  by_cases ha : a ≤ r+1
  · induction a with
    | zero =>
      rw [show flagExtension F 0 = ⊥ from (flagExtension_at F 0).trans (flagEndpoints_zero F)]
      simp
    | succ a ih =>
      let i : Fin (r+1) := ⟨a,ha⟩
      have hh := flagEndpoints_rank F hs hn i
      rw [← flagExtension_at,← flagExtension_at] at hh
      change finrank ℚ (flagExtension F (a+1)) = finrank ℚ (flagExtension F a) + m i at hh
      rw [hh, ih (by omega)]
      exact prefix_sum_step m i
  · have hh : flagExtension F a = ⊤ := by
      unfold flagExtension
      rw [show (⟨min a (r+1),_⟩ : Fin (r+2)) = Fin.last (r+1) from
        Fin.ext (min_eq_right (le_of_not_ge ha)),flagEndpoints_last]
    rw [hh,finrank_top,finrank_pi,Fintype.card_fin,
      Finset.filter_true_of_mem (by intro j _; omega),hn]
set_option maxHeartbeats 1100000 in
theorem flagExtension_columns {m : Fin (r+1) → ℕ} (F : Fin r → RatSpace (∑ i, m i))
    (hs : flagSteps m ⊥ F) :
    ∃ γ : GL (Fin (∑ i, m i)) ℤ, HasFlagColumns m γ (flagExtension F) := by
  apply unimodular_flag_columns m _ _ (flagExtension_rank F hs rfl)
  intro i j hij
  exact flagEndpoints_monotone F hs (Fin.mk_le_mk.mpr (min_le_min_right _ hij))
end
end Matrices
end
section -- BasisReindexBlocks
namespace Matrices
open Module Submodule
variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {r : ℕ} (b : Basis ι R M) (level : ι → Fin r)
variable [Fintype ι]
variable {n : ℕ} (c : Basis ι ℤ (Fin n → ℤ))
end Matrices
end
section -- FlagIntegralModel
namespace Matrices
open Matrix Submodule
variable {n r : ℕ} (P : Fin (r+1) → Submodule ℚ (Fin n → ℚ))
    (γ : GL (Fin n) ℤ) (level : Fin n → Fin r)
    (had : ∀ i : Fin (r+1),
      span ℚ ((fun j k => (γ k j : ℚ)) '' {j | (level j).val < i.val}) = P i)
set_option maxHeartbeats 1100000 in
include had in
theorem adapted_conjugate_iff (A : Matrix (Fin n) (Fin n) ℤ) :
    (∀ i, (P i).map (A.map (Int.castRingHom ℚ)).toLin' ≤ P i) ↔
      ∀ i j, level j < level i → ((γ⁻¹).val * A * γ.val) i j = 0 := by
  refine ⟨adapted_conjugate_zero P A γ level had, ?_⟩
  intro hz k
  rw [map_le_iff_le_comap]
  conv_lhs => rw [← had k]
  apply span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  let D := (γ⁻¹).val * A * γ.val
  have he : γ.val * D = A * γ.val := by
    unfold D
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp
  change A.map (Int.castRingHom ℚ) *ᵥ castRatVec (Fin n) (fun u => γ u j) ∈ P k
  rw [← castRatVec_mulVec]
  change castRatVec (Fin n) (fun u => (A * γ.val) u j) ∈ P k
  rw [← he]
  have hex : castRatVec (Fin n) (fun u => (γ.val * D) u j) =
      ∑ i, (D i j : ℚ) • (fun u => (γ u i : ℚ)) := by
    ext u
    simp [castRatVec, Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [hex]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : (level i).val < k.val
  · apply Submodule.smul_mem
    rw [← had k]
    exact subset_span ⟨i,hi,rfl⟩
  · have hji : (level j).val < (level i).val := lt_of_lt_of_le hj (le_of_not_gt hi)
    rw [show D i j = 0 from hz i j hji, Int.cast_zero, zero_smul]
    exact (P k).zero_mem
end Matrices
end
section -- Region
namespace Matrices
set_option maxHeartbeats 1100000 in
inductive Body
  | box
  | ball
set_option maxHeartbeats 1100000 in
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
def InRegion (b : Body) (T : ℝ) (A : Mat n) : Prop :=
  (∀ i j, ∃ z : ℤ, A i j = z ∧ |(z : ℝ)| ≤ T) ∧
  (b = .ball → ∑ i, ∑ j, (A i j : ℝ)^2 ≤ T^2)
set_option maxHeartbeats 1100000 in
theorem region_finite (b : Body) (T : ℝ) :
    {A : Mat n | InRegion b T A}.Finite := by
  let s := (fun z : ℤ => (z : ℚ)) '' Set.Icc (-⌊T⌋) ⌊T⌋
  have hs : s.Finite := (Set.finite_Icc _ _).image _
  have rows : (Set.univ.pi fun _ : Fin n => s).Finite := Set.Finite.pi fun _ => hs
  have mats := Set.Finite.pi (fun _ : Fin n => rows)
  refine (mats.image Matrix.of).subset ?_
  intro A h
  refine ⟨fun i j => A i j, ?_, rfl⟩
  intro i _ j _
  obtain ⟨z,hz,bz⟩ := h.1 i j
  refine ⟨z, ⟨?_, Int.le_floor.mpr (le_trans (le_abs_self _) bz)⟩, hz.symm⟩
  rw [neg_le, Int.le_floor, Int.cast_neg]
  exact (neg_le_abs _).trans bz
set_option maxHeartbeats 1100000 in
noncomputable def family (b : Body) (T : ℝ) (P : Mat n → Prop) : Finset (Mat n) :=
  ((region_finite b T).subset
    (show {A : Mat n | InRegion b T A ∧ P A} ⊆ _ from fun _ h => h.1)).toFinset
set_option maxHeartbeats 1100000 in
@[simp] theorem mem_family {b : Body} {T : ℝ} {P : Mat n → Prop} {A : Mat n} :
    A ∈ family b T P ↔ InRegion b T A ∧ P A :=
  Set.Finite.mem_toFinset _
end Matrices
end
section -- FlagEntryLift
namespace Matrices
open Matrix Module Submodule
noncomputable section
variable {r n p : ℕ}
set_option maxHeartbeats 1100000 in
theorem flagEntry_lift [NeZero p] (m : Fin r → ℕ) (B : FlagDiagonal m (ZMod p)) :
    ∃ v : FlagEntry (flagLevel m) → ℤ, ∀ z i,
      (orderedBlocks m (entryMat (flagLevel m) (v + p • z)) i i).map
        (Int.castRingHom (ZMod p)) = B i := by
  let e := orderedBlockIndex m
  let D := blockDiagonal' B
  let v : FlagEntry (flagLevel m) → ℤ :=
    fun a => ((D (e.symm a.val.1) (e.symm a.val.2)).val : ℤ)
  refine ⟨v,fun z i => ?_⟩
  ext j k
  have hh : flagLevel m (e ⟨i,j⟩) ≤ flagLevel m (e ⟨i,k⟩) := by simp [e,flagLevel]
  change (Int.castRingHom (ZMod p)) (entryMat (flagLevel m) _ (e ⟨i,j⟩) (e ⟨i,k⟩)) = _
  rw [entryMat,Matrix.of_apply,dif_pos hh]
  simp [v,D,nsmul_eq_mul]
variable (m : Fin (r+1) → ℕ) (F : Fin r → RatSpace (∑ i, m i))
    (γ : GL (Fin (∑ i, m i)) ℤ) (had : HasFlagColumns m γ (flagExtension F))
end
end Matrices
end
section -- FlagResidueIrred
namespace Matrices
open Polynomial
variable {n r p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 1100000 in
theorem distinct_roots_bound {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f : K[X]) (hf : f.Monic) (v : Fin n → L) (hv : Function.Injective v)
    (hr : ∀ i, aeval (v i) f = 0) : n ≤ f.natDegree ∧
      (f.natDegree = n → ∀ x : L, aeval x f = 0 → ∃ i, v i = x) := by
  classical
  let g := f.map (algebraMap K L)
  have he (x : L) : x ∈ g.roots.toFinset ↔ aeval x f = 0 := by
    rw [Multiset.mem_toFinset,mem_roots (hf.map _).ne_zero,IsRoot.def,eval_map,aeval_def]
  have hs : Finset.univ.image v ⊆ g.roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (he _).mpr (hr i)
  have hc : g.roots.toFinset.card ≤ f.natDegree :=
    g.roots.toFinset_card_le.trans ((card_roots' _).trans (hf.natDegree_map _).le)
  have hi : (Finset.univ.image v).card = n := by
    rw [Finset.card_image_of_injective _ hv,Finset.card_univ,Fintype.card_fin]
  refine ⟨hi.symm.le.trans ((Finset.card_le_card hs).trans hc),?_⟩
  intro hd x hx
  have hh := Finset.eq_of_subset_of_card_le hs (hc.trans (hd.trans hi.symm).le)
  have hm := (he x).mpr hx
  rw [← hh,Finset.mem_image] at hm
  exact ⟨_,hm.choose_spec.2⟩
end Matrices
end
section -- DiagonalShift
namespace Matrices
open Polynomial
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 1100000 in
theorem charmatrix_add_single_diag (A : Matrix ι ι R) (i : ι) (t : R) :
    (A + Matrix.single i i t).charmatrix =
      A.charmatrix.updateRow i (A.charmatrix i + (-C t) • Pi.single i 1) := by
  ext j k : 1
  by_cases hj : j = i
  · subst j
    rw [Matrix.updateRow_self]
    by_cases hk : k = i
    · subst k
      simp [sub_eq_add_neg, add_comm, add_left_comm]
    · simp [Matrix.charmatrix_apply, Matrix.single_apply_of_col_ne _ _ (Ne.symm hk), hk]
  · rw [Matrix.updateRow_ne hj]
    simp [Matrix.charmatrix_apply, Matrix.single_apply_of_row_ne (Ne.symm hj)]
set_option maxHeartbeats 1100000 in
theorem charpoly_add_single_diag (A : Matrix ι ι R) (i : ι) (t : R) :
    (A + Matrix.single i i t).charpoly =
      A.charpoly - C t * A.charmatrix.adjugate i i := by
  rw [Matrix.charpoly, charmatrix_add_single_diag, Matrix.det_updateRow_add,
    Matrix.updateRow_eq_self, Matrix.det_updateRow_smul, ← Matrix.adjugate_apply,
    neg_mul, ← sub_eq_add_neg, Matrix.charpoly]
set_option maxHeartbeats 1100000 in
theorem cofactor_eq_charpoly {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (i : Fin (n+1)) :
    A.charmatrix.adjugate i i = (A.submatrix i.succAbove i.succAbove).charpoly := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul, neg_sq, one_pow, one_pow,
    one_mul, Matrix.charpoly]
  congr 1
  ext j k : 1
  simp [Matrix.charmatrix_apply, Matrix.diagonal_apply]
set_option maxHeartbeats 1100000 in
theorem cofactor_monic {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (i : Fin (n+1)) : (A.charmatrix.adjugate i i).Monic := by
  rw [cofactor_eq_charpoly]
  exact Matrix.charpoly_monic _
set_option maxHeartbeats 1100000 in
theorem cofactor_natDegree [Nontrivial R] {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (i : Fin (n+1)) : (A.charmatrix.adjugate i i).natDegree = n := by
  rw [cofactor_eq_charpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
end Matrices
end
section -- ExtractPower
open Polynomial
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem extractPower {K : Type*} [Field K] {f g : K[X]}
    (hf : Irreducible f) (hg : g ≠ 0) (hd : f ∣ g) :
    ∃ (a : ℕ) (h : K[X]), 0 < a ∧ g = f ^ a * h ∧ IsCoprime f h ∧ h ≠ 0 := by
  obtain ⟨a, h, hnd, he⟩ := WfDvdMonoid.max_power_factor' hg hf.not_isUnit
  refine ⟨a, h, ?_, he, hf.coprime_iff_not_dvd.mpr hnd, ?_⟩
  · apply Nat.pos_of_ne_zero
    rintro rfl
    simp only [pow_zero, one_mul] at he
    exact hnd (he ▸ hd)
  · rintro rfl
    exact hnd (dvd_zero _)
end Matrices
end
section -- PowerSplit
open Polynomial
namespace Matrices
variable {K : Type*} [Field K] {f h : K[X]} {m a : ℕ} {t : K}
set_option maxHeartbeats 1100000 in
theorem powerSplit_identity (f h : K[X]) (t : K) (ha : a ≤ m) :
    f^m - C t * (f^a * h) = f^a * (f^(m-a) - C t * h) := by
  rw [mul_sub, ← pow_add, Nat.add_sub_of_le ha, mul_left_comm (C t)]
set_option maxHeartbeats 1100000 in
theorem powerSplit_coprime (ha : a < m) (ht : t ≠ 0) (hh : IsCoprime f h) :
    IsCoprime (f^a) (f^(m-a) - C t * h) := by
  apply IsCoprime.pow_left
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt ha).ne'
  rw [hj, pow_succ, IsCoprime.mul_sub_right_right_iff,
    isCoprime_mul_unit_left_right (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ht))]
  exact hh
set_option maxHeartbeats 1100000 in
theorem powerSplit_natDegree (t : K) (hd : h.natDegree < (m-a) * f.natDegree) :
    (f^(m-a) - C t * h).natDegree = (m-a) * f.natDegree := by
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_pow]
  rw [natDegree_pow]
  exact lt_of_le_of_lt (natDegree_C_mul_le _ _) hd
set_option maxHeartbeats 1100000 in
theorem powerSplit_monic (t : K) (hf : f.Monic) (hd : h.natDegree < (m-a) * f.natDegree) :
    (f^(m-a) - C t * h).Monic := by
  apply (hf.pow _).sub_of_left
  apply degree_lt_degree
  rw [natDegree_pow]
  exact lt_of_le_of_lt (natDegree_C_mul_le _ _) hd
set_option maxHeartbeats 1100000 in
theorem powerSplit_small (hf : f ≠ 0) (hh : h ≠ 0)
    (hd : (f^a * h).natDegree < (f^m).natDegree) :
    a < m ∧ h.natDegree < (m-a) * f.natDegree := by
  rw [natDegree_mul (pow_ne_zero _ hf) hh, natDegree_pow, natDegree_pow] at hd
  constructor
  · by_contra! hma
    exact (not_le_of_gt hd) ((Nat.mul_le_mul_right _ hma).trans (Nat.le_add_right _ _))
  · rw [Nat.sub_mul]
    omega
end Matrices
end
section -- Perturbation
namespace Matrices
open Matrix Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
set_option maxHeartbeats 1100000 in
theorem primary_shift_injOn (i : ι) (m : ℕ) (S : Set (Matrix ι ι K))
    (primary : ∀ A ∈ S, ∃ f : K[X], f.Monic ∧ Irreducible f ∧
      A.charpoly = f ^ m ∧ ∀ t : K, f ∣ (A + single i i t).charpoly) :
    Set.InjOn (fun p : Matrix ι ι K × K => p.1 + single i i p.2) (S ×ˢ Set.univ) := by
  rintro ⟨A,t⟩ hA ⟨B,u⟩ hB h
  change A + single i i t = B + single i i u at h
  obtain ⟨f, hf, fi, ha, hd⟩ := primary A hA.1
  obtain ⟨g, hg, gi, hb, _⟩ := primary B hB.1
  have he : A + single i i (t - u) = B := by
    apply add_right_cancel (b := single i i u)
    rw [add_assoc, ← Matrix.single_add, sub_add_cancel, h]
  have dvd := hd (t-u)
  rw [he, hb] at dvd
  have fg : f = g := eq_of_monic_of_associated hf hg
    (fi.associated_of_dvd gi (fi.prime.dvd_of_dvd_pow dvd))
  have : Nonempty ι := ⟨i⟩
  have ht : A.trace = B.trace := by
    rw [trace_eq_neg_charpoly_coeff, trace_eq_neg_charpoly_coeff, ha, hb, fg]
  have hu := congrArg Matrix.trace h
  rw [trace_add, trace_add, trace_single_eq_same, trace_single_eq_same, ht] at hu
  have tu := add_left_cancel hu
  subst u
  exact Prod.ext (add_right_cancel h) rfl
end Matrices
end
section -- PrimaryCount
namespace Matrices
open Matrix Polynomial
set_option maxHeartbeats 1100000 in
theorem primary_shift_count {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (i : ι) (m : ℕ) (S D : Finset (Matrix ι ι K)) (U : Finset K)
    (primary : ∀ A ∈ S, ∃ f : K[X], f.Monic ∧ Irreducible f ∧
      A.charpoly = f ^ m ∧ ∀ t : K, f ∣ (A + single i i t).charpoly)
    (target : ∀ A ∈ S, ∀ t ∈ U, A + single i i t ∈ D) :
    S.card * U.card ≤ D.card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => p.1 + single i i p.2) ?_ ?_
  · intro p hp
    obtain ⟨ha,ht⟩ := Finset.mem_product.mp hp
    exact target p.1 ha p.2 ht
  · apply (primary_shift_injOn i m S primary).mono
    intro p hp
    exact ⟨(Finset.mem_product.mp hp).1, Set.mem_univ _⟩
end Matrices
end
section -- Noncyclic
namespace Matrices
open Polynomial Matrix
variable {K : Type} [Field K] {n m : ℕ}
set_option maxHeartbeats 1100000 in
def PrimaryDefect (m : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) K) : Prop :=
  ∃ (f : K[X]) (s : ℕ), f.Monic ∧ Irreducible f ∧ 2 ≤ f.natDegree ∧
    A.charpoly = f^m ∧ s < m ∧ aeval A (f^s) = 0
set_option maxHeartbeats 1100000 in
def CoprimeSplit (p : K[X]) : Prop :=
  ∃ u v : K[X], u.Monic ∧ v.Monic ∧ IsCoprime u v ∧
    2 ≤ u.natDegree ∧ 2 ≤ v.natDegree ∧ p = u*v
set_option maxHeartbeats 1100000 in
theorem primary_line {A : Matrix (Fin (n+1)) (Fin (n+1)) K}
    (i : Fin (n+1)) (h : PrimaryDefect m A) :
    (∃ f : K[X], f.Monic ∧ Irreducible f ∧ A.charpoly = f^m ∧
      ∀ t : K, f ∣ (A + single i i t).charpoly) ∧
    ∀ t : K, t ≠ 0 → CoprimeSplit (A + single i i t).charpoly := by
  obtain ⟨f,s,hf,hi,hk,hc,hs,ha⟩ := h
  have hd : f ∣ A.charmatrix.adjugate i i := by
    refine dvd_trans (dvd_pow_self f (Nat.sub_pos_of_lt hs).ne') ?_
    apply cofactor_dvd A (pow_ne_zero s hf.ne_zero) ha _ i i
    rw [hc, ← pow_add, Nat.add_sub_of_le hs.le]
  constructor
  · refine ⟨f,hf,hi,hc,fun t => ?_⟩
    rw [charpoly_add_single_diag, hc]
    exact dvd_sub (dvd_pow_self f (by omega)) (dvd_mul_of_dvd_right hd _)
  obtain ⟨a,g,ha',eg,hg,ng⟩ := extractPower hi (cofactor_monic A i).ne_zero hd
  have lt : (f^a*g).natDegree < (f^m).natDegree := by
    rw [← eg, ← hc, cofactor_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨am,dg⟩ := powerSplit_small hf.ne_zero ng lt
  intro t ht
  refine ⟨f^a, f^(m-a) - C t*g, hf.pow a, powerSplit_monic t hf dg,
    powerSplit_coprime am ht hg, ?_, ?_, ?_⟩
  · rw [natDegree_pow]
    exact hk.trans (Nat.le_mul_of_pos_left _ ha')
  · rw [powerSplit_natDegree t dg]
    exact hk.trans (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt am))
  · rw [charpoly_add_single_diag, hc, eg, powerSplit_identity f g t am.le]
set_option maxHeartbeats 1100000 in
theorem noncyclic_count (i : Fin (n+1))
    (S D : Finset (Matrix (Fin (n+1)) (Fin (n+1)) K)) (U : Finset K)
    (primary : ∀ A ∈ S, PrimaryDefect m A) (hn : ∀ t ∈ U, t ≠ 0)
    (target : ∀ A ∈ S, ∀ t ∈ U, CoprimeSplit (A + single i i t).charpoly →
      A + single i i t ∈ D) :
    S.card * U.card ≤ D.card :=
  primary_shift_count i m S D U (fun A h => (primary_line i (primary A h)).1)
    (fun A h t ht => target A h t ht ((primary_line i (primary A h)).2 t (hn t ht)))
end Matrices
end
section -- Counts
namespace Matrices
open Polynomial Matrix
noncomputable section
set_option maxHeartbeats 1100000 in
def reducibleCount (n : ℕ) (b : Body) (T : ℝ) : ℕ :=
  (family b T (fun A : Mat n => ¬ Irreducible A.charpoly)).card
set_option maxHeartbeats 1100000 in
def eigenvalueCount (n : ℕ) (b : Body) (T : ℝ) : ℕ :=
  (family b T (fun A : Mat n => ∃ z : ℤ, A.charpoly.IsRoot (z : ℚ))).card
set_option maxHeartbeats 1100000 in
def defectCount (n m : ℕ) (b : Body) (T : ℝ) : ℕ :=
  (family b T (fun A : Mat (n+1) => PrimaryDefect m A)).card
set_option maxHeartbeats 1100000 in
def splitCount (n : ℕ) (b : Body) (T : ℝ) : ℕ :=
  (family b T (fun A : Mat n => CoprimeSplit A.charpoly)).card
set_option maxHeartbeats 1100000 in
def shifts (T : ℝ) : Finset ℚ :=
  (Finset.Icc 1 ⌊T⌋).image (fun t : ℤ => (t : ℚ))
set_option maxHeartbeats 1100000 in
theorem shifts_card (T : ℝ) : (shifts T).card = ⌊T⌋.toNat := by
  rw [shifts, Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc,
      add_sub_cancel_right]
set_option maxHeartbeats 1100000 in
theorem shifts_spec {t : ℚ} {T : ℝ} (h : t ∈ shifts T) :
    t ≠ 0 ∧ ∃ z : ℤ, t = z ∧ |(z : ℝ)| ≤ T := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hp, ht⟩ := Finset.mem_Icc.mp hz
  have pos : 0 < z := hp
  refine ⟨Int.cast_ne_zero.mpr pos.ne', z, rfl, ?_⟩
  rw [abs_of_pos (Int.cast_pos.mpr pos)]
  exact Int.le_floor.mp ht
end
end Matrices
end
section -- RegionShift
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem inRegion_shift {n : ℕ} {b : Body} {T : ℝ} {A : Mat n}
    (hA : InRegion b T A) (i : Fin n) (t : ℤ) (ht : |(t : ℝ)| ≤ T) :
    InRegion b (2*T) (A + Matrix.single i i (t : ℚ)) := by
  let B : Mat n := Matrix.single i i (t : ℚ)
  constructor
  · intro j k
    obtain ⟨z, hz, hzb⟩ := hA.1 j k
    have hB : ∃ w : ℤ, B j k = w ∧ |(w : ℝ)| ≤ T := by
      by_cases hj : i = j
      · subst j
        by_cases hk : i = k
        · subst k
          exact ⟨t, by simp [B], ht⟩
        · exact ⟨0, by simp [B, hk],
            by simpa using (abs_nonneg _).trans ht⟩
      · exact ⟨0, by simp [B, hj],
          by simpa using (abs_nonneg _).trans ht⟩
    obtain ⟨w, hw, hwb⟩ := hB
    refine ⟨z+w, ?_, ?_⟩
    · change A j k + B j k = _
      rw [hz, hw, Int.cast_add]
    · rw [Int.cast_add, two_mul]
      exact (abs_add_le _ _).trans (add_le_add hzb hwb)
  · intro hball
    have hB : ∑ j, ∑ k, (B j k : ℝ)^2 = (t : ℝ)^2 := by
      simp [B, Matrix.single_apply, ite_and, apply_ite, ite_pow]
    have ht2 : (t : ℝ)^2 ≤ T^2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2
    change ∑ j, ∑ k, ((A j k + B j k : ℚ) : ℝ)^2 ≤ _
    calc
      _ ≤ ∑ j, ∑ k, (2 * (A j k : ℝ)^2 + 2 * (B j k : ℝ)^2) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        rw [Rat.cast_add]
        nlinarith [sq_nonneg ((A j k : ℝ) - (B j k : ℝ))]
      _ ≤ _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hB]
        nlinarith [hA.2 hball]
end Matrices
end
section -- DefectBound
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem defect_le_split (n m : ℕ) (b : Body) (T : ℝ) :
    defectCount n m b T * ⌊T⌋.toNat ≤ splitCount (n+1) b (2*T) := by
  unfold defectCount splitCount
  rw [← shifts_card]
  refine noncyclic_count (m := m) 0 _ _ _ (fun A h => (mem_family.mp h).2)
    (fun t h => (shifts_spec h).1) ?_
  intro A h t ht hs
  obtain ⟨z,rfl,hz⟩ := (shifts_spec ht).2
  exact mem_family.mpr ⟨inRegion_shift (mem_family.mp h).1 0 z hz, hs⟩
end Matrices
end
section -- SplitCount
namespace Matrices
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1100000 in
def HasSplit (k l : ℕ) (p : ℚ[X]) : Prop :=
  ∃ u v : ℚ[X], u.Monic ∧ v.Monic ∧ IsCoprime u v ∧
    u.natDegree = k ∧ v.natDegree = l ∧ p = u*v
set_option maxHeartbeats 1100000 in
def splitDegreeCount (n k l : ℕ) (b : Body) (T : ℝ) : ℕ :=
  (family b T (fun A : Mat n => HasSplit k l A.charpoly)).card
set_option maxHeartbeats 1100000 in
theorem split_le_sum (n : ℕ) (b : Body) (T : ℝ) :
    splitCount n b T ≤ ∑ k ∈ Icc 2 (n-2), splitDegreeCount n k (n-k) b T := by
  classical
  unfold splitCount splitDegreeCount
  refine le_trans (card_le_card ?_) card_biUnion_le
  intro A h
  obtain ⟨hb,u,v,hu,hv,hc,ku,kv,eq⟩ := mem_family.mp h
  have hn : n = u.natDegree + v.natDegree := by
    have e := Matrix.charpoly_natDegree_eq_dim A
    rw [eq, natDegree_mul hu.ne_zero hv.ne_zero, Fintype.card_fin] at e
    exact e.symm
  refine mem_biUnion.mpr ⟨u.natDegree, mem_Icc.mpr ⟨ku, by omega⟩, ?_⟩
  exact mem_family.mpr ⟨hb,u,v,hu,hv,hc,rfl,by omega,eq⟩
set_option maxHeartbeats 1100000 in
theorem defect_le_sum (n m : ℕ) (b : Body) (T : ℝ) :
    defectCount n m b T * ⌊T⌋.toNat ≤
    ∑ k ∈ Icc 2 (n+1-2), splitDegreeCount (n+1) k (n+1-k) b (2*T) :=
  (defect_le_split n m b T).trans (split_le_sum _ _ _)
set_option maxHeartbeats 1100000 in
theorem split_product_lower {n k : ℕ} (h : k ∈ Icc 2 (n-2)) :
    2*(n-2) ≤ k*(n-k) := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp h
  have ht : 2 ≤ n-k := by omega
  have he : n-2 + 2 = k + (n-k) := by omega
  nlinarith [Nat.mul_le_mul ha ht]
end
end Matrices
end
section -- Patterns
namespace Matrices
open Polynomial
set_option maxHeartbeats 1100000 in
def HasPattern {r : ℕ} (k : Fin r → ℕ) (p : ℚ[X]) (irr : Bool) : Prop :=
  ∃ f : Fin r → ℚ[X], (∀ i, (f i).Monic ∧ (f i).natDegree = k i ∧
    (irr = true → Irreducible (f i))) ∧
    Pairwise (fun i j => IsCoprime (f i) (f j)) ∧ p = ∏ i, f i
set_option maxHeartbeats 1100000 in
noncomputable def patternCount (n : ℕ) {r : ℕ} (k : Fin r → ℕ)
    (b : Body) (T : ℝ) (irr : Bool) : ℕ :=
  (family b T (fun A : Mat n => HasPattern k A.charpoly irr)).card
set_option maxHeartbeats 1100000 in
theorem hasPattern_two {k l : ℕ} {p : ℚ[X]} :
    HasPattern ![k,l] p false ↔ HasSplit k l p := by
  constructor
  · rintro ⟨f,h,c,e⟩
    exact ⟨f 0,f 1,(h 0).1,(h 1).1,c (by decide : (0 : Fin 2) ≠ 1),
      (h 0).2.1,(h 1).2.1,e.trans (Fin.prod_univ_two f)⟩
  · rintro ⟨u,v,hu,hv,hc,ku,kv,e⟩
    refine ⟨![u,v],?_,?_,?_⟩
    · intro i
      fin_cases i
      · exact ⟨hu,ku,by simp⟩
      · exact ⟨hv,kv,by simp⟩
    · intro i j h
      fin_cases i <;> fin_cases j
      · exact (h rfl).elim
      · exact hc
      · exact hc.symm
      · exact (h rfl).elim
    · rw [Fin.prod_univ_two]
      exact e
set_option maxHeartbeats 1100000 in
theorem patternCount_two (n k l : ℕ) (b : Body) (T : ℝ) :
    patternCount n ![k,l] b T false = splitDegreeCount n k l b T := by
  unfold patternCount splitDegreeCount
  simp only [hasPattern_two]
end Matrices
end
section -- FlagEntryPattern
namespace Matrices
open Matrix Polynomial
noncomputable section
variable {r p : ℕ}
set_option maxHeartbeats 1100000 in
def flagLevelEquiv (m : Fin r → ℕ) (i : Fin r) :
    Fin (m i) ≃ {j // flagLevel m j = i} := by
  let f : Fin (m i) → {j // flagLevel m j = i} :=
    fun a => ⟨orderedBlockIndex m ⟨i,a⟩,by simp [flagLevel]⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have hh := (orderedBlockIndex m).injective (congrArg Subtype.val h)
    simpa using hh
  · rintro ⟨j,hj⟩
    obtain ⟨⟨k,b⟩,rfl⟩ := (orderedBlockIndex m).surjective j
    simp [flagLevel] at hj
    subst k
    exact ⟨b,rfl⟩
set_option maxHeartbeats 1100000 in
theorem flagEntry_charpoly (m : Fin r → ℕ) (hm : ∀ i, 0 < m i)
    (γ : GL (Fin (∑ i, m i)) ℤ) (z : FlagEntry (flagLevel m) → ℤ) :
    (flagIntMatrix (flagLevel m) γ z).charpoly =
      ∏ i, (orderedBlocks m (entryMat (flagLevel m) z) i i).charpoly := by
  let A := entryMat (flagLevel m) z
  have ht : A.BlockTriangular (flagLevel m) := by
    intro i j h
    simp [A,entryMat,h.not_ge]
  have hs : Finset.univ.image (flagLevel m) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, (flagLevelEquiv m i ⟨0,hm i⟩).property⟩
  change (γ.val * A * (γ⁻¹).val).charpoly = _
  rw [Matrix.charpoly_mul_comm,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul,ht.charpoly,hs]
  apply Finset.prod_congr rfl
  intro i _
  exact (Matrix.charpoly_reindex (flagLevelEquiv m i).symm (A.toSquareBlock (flagLevel m) i)).symm
end
end Matrices
end
section -- TwistedSpan
open Submodule
namespace Matrices
set_option maxHeartbeats 1100000 in
def Twisted {ι K : Type*} [Field K] (p : ℕ) (σ : Equiv.Perm ι) (v : ι → K) : Prop :=
  ∀ i, v (σ i) = v i ^ p
set_option maxHeartbeats 1100000 in
theorem twisted_span {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod p) K] {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (hs : σ ^ Module.finrank (ZMod p) K = 1) :
    span K {v : ι → K | Twisted p σ v} = ⊤ := by
  classical
  let m := Module.finrank (ZMod p) K
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K
  have hm : 0 < m := Module.finrank_pos
  have hF : F ^ m = 1 := by
    rw [show m = orderOf F from (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic _ _).symm]
    exact pow_orderOf_eq_one _
  have hFp (x : K) : F x = x ^ p := by
    simp [F]
  let a : Fin m → K →* K := fun k => (F ^ k.val).toAlgHom.toRingHom.toMonoidHom
  have ha : Function.Injective a := by
    intro k l h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := F)
    · exact (show k.val < orderOf F by rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]; exact k.isLt)
    · exact (show l.val < orderOf F by rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]; exact l.isLt)
    · exact AlgEquiv.ext fun x => DFunLike.congr_fun h x
  let e (x : K) (k : Fin m) := (F ^ k.val) x
  have hsp : span K (Set.range e) = ⊤ :=
    span_flip_eq_top_iff_linearIndependent.mpr ((linearIndependent_monoidHom K K).comp a ha)
  rw [eq_top_iff, ← (Pi.basisFun K ι).span_eq, span_le]
  rintro _ ⟨j, rfl⟩
  let T : (Fin m → K) →ₗ[K] (ι → K) :=
    ∑ k : Fin m, (LinearMap.single K (fun _ : ι => K) ((σ ^ k.val) j)).comp
      (LinearMap.proj k)
  have hT (v : Fin m → K) (i : ι) :
      T v i = ∑ k : Fin m, if i = (σ ^ k.val) j then v k else 0 := by
    simp [T, LinearMap.sum_apply, Finset.sum_apply, Pi.single_apply]
  have hsub : (span K (Set.range e)).map T ≤ span K {v : ι → K | Twisted p σ v} := by
    rw [map_span]
    apply span_mono
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    intro i
    rw [hT, hT, ← hFp, map_sum]
    let t (k : ℕ) := if σ i = (σ ^ k) j then (F ^ k) x else 0
    have hshift (k : Fin m) :
        F (if i = (σ ^ k.val) j then e x k else 0) = t (k.val + 1) := by
      simp [t, pow_succ', e, apply_ite F, Function.iterate_succ_apply']
    simp_rw [hshift]
    change ∑ k : Fin m, t k.val = ∑ k : Fin m, t (k.val + 1)
    rw [← Finset.sum_range, ← Finset.sum_range (fun n => t (n+1))]
    have hlast : t m = t 0 := by unfold t; rw [hF, show σ ^ m = 1 from hs, pow_zero, pow_zero]
    have hsum : (∑ i ∈ Finset.range m, t i) + t 0 = (∑ i ∈ Finset.range m, t (i+1)) + t 0 := by
      simpa only [hlast] using ((Finset.sum_range_succ t m).symm.trans
        (Finset.sum_range_succ' t m))
    exact add_right_cancel hsum
  apply hsub
  refine ⟨Pi.single (⟨0, hm⟩ : Fin m) 1, hsp.symm ▸ mem_top, ?_⟩
  ext i
  rw [hT, Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
  · simp [Pi.basisFun_apply, Pi.single_apply]
  · intro k _ hne
    simp [Pi.single_eq_of_ne hne]
  · simp
set_option maxHeartbeats 1100000 in
theorem twisted_basis {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod p) K] {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (hs : σ ^ Module.finrank (ZMod p) K = 1) :
    ∃ b : Module.Basis ι K (ι → K), ∀ i, Twisted p σ (b i) := by
  classical
  have h := (twisted_span (p := p) (K := K) σ hs).ge
  let b := Module.Basis.ofSpan h
  let e := b.indexEquiv (Pi.basisFun K ι)
  refine ⟨b.reindex e, fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact Module.Basis.ofSpan_subset h ⟨_,rfl⟩
end Matrices
end
section -- TwistedCard
namespace Matrices
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
  {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι}
set_option maxHeartbeats 1100000 in
theorem mem_zmod_of_pow_eq [CharP K p] (x : K) (h : x ^ p = x) :
    ∃ c : ZMod p, algebraMap (ZMod p) K c = x := by
  have hx := (Subfield.mem_bot_iff_pow_eq_self K p).mpr h
  rw [Subfield.bot_eq_of_zMod_algebra p] at hx
  exact hx
set_option maxHeartbeats 1100000 in
omit [Algebra (ZMod p) K] in
theorem twisted_coords [CharP K p] (b : Module.Basis ι K (ι → K))
    (hb : ∀ i, Twisted p σ (b i)) (c : ι → K) :
    Twisted p σ (b.equivFun.symm c) ↔ ∀ i, c i ^ p = c i := by
  have h (i : ι) : (b.equivFun.symm c i) ^ p =
      b.equivFun.symm (fun j => c j ^ p) (σ i) := by
    rw [b.equivFun_symm_apply, b.equivFun_symm_apply, Finset.sum_apply, Finset.sum_apply,
      ← frobenius_def, map_sum]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, frobenius_def, fun j => hb j i]
  constructor
  · intro ht
    apply funext_iff.mp
    apply b.equivFun.symm.injective
    ext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    rw [← h j, ht j]
  · intro hc i
    rw [h, show (fun j => c j ^ p) = c from funext hc]
set_option maxHeartbeats 1100000 in
theorem twisted_card [Finite K] [CharP K p]
    (hs : σ ^ Module.finrank (ZMod p) K = 1) :
    Nat.card {v : ι → K // Twisted p σ v} = p ^ Fintype.card ι := by
  classical
  obtain ⟨b,hb⟩ := twisted_basis (p := p) (K := K) σ hs
  let f (c : ι → ZMod p) : {v : ι → K // Twisted p σ v} :=
    ⟨b.equivFun.symm (fun i => algebraMap (ZMod p) K (c i)),
      (twisted_coords b hb _).mpr (fun i => by rw [← map_pow, ZMod.pow_card])⟩
  have hi : Function.Injective f := by
    intro x y he
    have hu := b.equivFun.symm.injective (congrArg Subtype.val he)
    exact funext fun i => (algebraMap (ZMod p) K).injective (congrFun hu i)
  have hu : Function.Surjective f := by
    rintro ⟨x,hx⟩
    have ht := (twisted_coords b hb (b.equivFun x)).mp (by simpa using hx)
    choose c hc using fun i => mem_zmod_of_pow_eq (p := p) _ (ht i)
    refine ⟨c, Subtype.ext ?_⟩
    dsimp [f]
    rw [funext hc, b.equivFun.symm_apply_apply]
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hu⟩), Nat.card_eq_fintype_card,
    Fintype.card_fun, ZMod.card]
set_option maxHeartbeats 1100000 in
omit [Fintype ι] in
theorem Twisted.add_scale [CharP K p] {x y : ι → K}
    (hx : Twisted p σ x) (hy : Twisted p σ y) (c : ZMod p) :
    Twisted p σ (x + algebraMap (ZMod p) K c • y) := by
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx i, hy i, add_pow_char, mul_pow,
    ← map_pow, ZMod.pow_card]
end Matrices
end
section -- TwistedDistinct
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem card_half_of_disjoint_shifts {α β : Type*} [Finite α] [Finite β]
    {p : ℕ} [Fact p.Prime] (hp : 2 * Nat.card β ≤ p)
    (P : α → Prop) (B : β → α → Prop)
    (cover : ∀ x, ¬ P x → ∃ j, B j x)
    (shifts : ∀ j, ∃ t : α → ZMod p → α,
      ∀ x y c d, B j x → B j y → t x c = t y d → x = y ∧ c = d) :
    Nat.card α ≤ 2 * Nat.card {x // P x} := by
  classical
  choose t ht using shifts
  choose i hi using fun x : {x // ¬ P x} => cover x x.property
  let f (z : {x // ¬ P x} × ZMod p) : β × α := (i z.1, t (i z.1) z.1 z.2)
  have hf : Function.Injective f := by
    rintro ⟨x,c⟩ ⟨y,d⟩ he
    obtain ⟨hij,h⟩ := Prod.mk.inj he
    change i x = i y at hij
    change t (i x) x c = t (i y) y d at h
    rw [← hij] at h
    obtain ⟨hxy, rfl⟩ := ht (i x) x y c d (hi x) (hij.symm ▸ hi y) h
    exact Prod.ext (Subtype.ext hxy) rfl
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod] at hc
  have hm := Nat.mul_le_mul_right (Nat.card α) hp
  have hsum := Nat.card_congr (Equiv.sumCompl P)
  rw [Nat.card_sum] at hsum
  apply Nat.le_of_mul_le_mul_right _ (Fact.out : p.Prime).pos
  nlinarith only [hc, hm, congrArg (· * p) hsum]
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
  [Finite K] [CharP K p] {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι}
set_option maxHeartbeats 1100000 in
theorem twisted_hyperplane_shifts (hs : σ ^ Module.finrank (ZMod p) K = 1)
    (L : (ι → K) →ₗ[K] K) (hL : L ≠ 0) (a : K) :
    ∃ t : {x : ι → K // Twisted p σ x} → ZMod p → {x : ι → K // Twisted p σ x},
      ∀ x y c d, L x.val = a → L y.val = a → t x c = t y d → x = y ∧ c = d := by
  obtain ⟨v,hv,hne⟩ : ∃ v, Twisted p σ v ∧ L v ≠ 0 := by
    by_contra! h
    apply hL
    rw [← LinearMap.ker_eq_top, eq_top_iff, ← twisted_span (p := p) (K := K) σ hs,
      Submodule.span_le]
    exact fun x hx => h x hx
  refine ⟨fun x c => ⟨_, x.property.add_scale hv c⟩, fun x y c d hx hy he => ?_⟩
  have he' := congrArg Subtype.val he
  change x.val + algebraMap (ZMod p) K c • v = y.val + algebraMap (ZMod p) K d • v at he'
  have he'' := congrArg L he'
  simp only [map_add, map_smul, hx, hy, smul_eq_mul, add_right_inj] at he''
  have hcd := (algebraMap (ZMod p) K).injective (mul_right_cancel₀ hne he'')
  subst d
  exact ⟨Subtype.ext (add_right_cancel he'), rfl⟩
set_option maxHeartbeats 1100000 in
theorem twisted_distinct_card (hs : σ ^ Module.finrank (ZMod p) K = 1)
    (hp : 2 * Fintype.card ι ^ 2 ≤ p) :
    p ^ Fintype.card ι ≤
      2 * Nat.card {x : {v : ι → K // Twisted p σ v} // Function.Injective x.val} := by
  classical
  rw [← twisted_card hs]
  apply card_half_of_disjoint_shifts (p := p) (β := ι × ι)
    (by simpa only [Fintype.card_prod, Nat.card_eq_fintype_card, pow_two] using hp)
    _ (fun j x => j.1 ≠ j.2 ∧ x.val j.1 = x.val j.2)
  · intro x hx
    unfold Function.Injective at hx
    push Not at hx
    obtain ⟨i,j,hij,hne⟩ := hx
    exact ⟨(i,j),hne,hij⟩
  · rintro ⟨i,j⟩
    by_cases h : i = j
    · exact ⟨fun x _ => x, fun _ _ _ _ hx => (hx.1 h).elim⟩
    let L : (ι → K) →ₗ[K] K := (LinearMap.proj i : (ι → K) →ₗ[K] K) - (LinearMap.proj j : (ι → K) →ₗ[K] K)
    have hL : L ≠ 0 := by
      intro he
      have hh := DFunLike.congr_fun he (Pi.single i (1 : K))
      simp [L, Pi.single_eq_of_ne (Ne.symm h)] at hh
    obtain ⟨t,ht⟩ := twisted_hyperplane_shifts hs L hL 0
    exact ⟨t, fun x y c d hx hy => ht x y c d (sub_eq_zero.mpr hx.2) (sub_eq_zero.mpr hy.2)⟩
end Matrices
end
section -- TwistedFrame
open Submodule Module
namespace Matrices
set_option maxHeartbeats 1100000 in
abbrev TwistedVec {ι : Type*} (p : ℕ) (σ : Equiv.Perm ι) (K : Type*) [Field K] :=
  {v : ι → K // Twisted p σ v}
set_option maxHeartbeats 1100000 in
abbrev TwistedFrame {ι : Type*} (p : ℕ) (σ : Equiv.Perm ι) (K : Type*) [Field K] :=
  {r : ι → TwistedVec p σ K // LinearIndependent K (fun i => (r i).val)}
set_option maxHeartbeats 1100000 in
theorem twisted_frame_card {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] [Finite K] [CharP K p] {ι : Type*} [Fintype ι]
    {σ : Equiv.Perm ι} (hs : σ ^ finrank (ZMod p) K = 1)
    (hp : 2 * Fintype.card ι ≤ p) :
    p ^ (Fintype.card ι ^ 2) ≤ 2 * Nat.card (TwistedFrame p σ K) := by
  classical
  let V := TwistedVec p σ K
  let S (i : ι) (x : ι → V) := span K ((fun j => (x j).val) '' (Set.univ \ {i}))
  have hc : Nat.card (ι → V) = p ^ (Fintype.card ι ^ 2) := by
    rw [Nat.card_fun, twisted_card hs, Nat.card_eq_fintype_card, pow_two, pow_mul]
  rw [← hc]
  apply card_half_of_disjoint_shifts (p := p) (β := ι) (by rwa [Nat.card_eq_fintype_card])
    (fun x : ι → V => LinearIndependent K (fun j => (x j).val)) (fun i x => (x i).val ∈ S i x)
  · intro x hx
    rw [linearIndependent_iff_notMem_span] at hx
    simpa [S] using not_forall.mp hx
  intro i
  have hS (x : ι → V) : S i x ≠ ⊤ := by
    let J := Set.univ \ ({i} : Set ι)
    have hlt : Fintype.card J < Fintype.card ι :=
      Fintype.card_subtype_lt (x := i) (by simp [J])
    have hle : finrank K (S i x) ≤ Fintype.card J := by
      have := finrank_range_le_card (R := K) (fun j : J => (x j).val)
      unfold S
      rw [Set.image_eq_range]
      exact this
    intro he
    rw [he, finrank_top, Module.finrank_pi] at hle
    exact hlt.not_ge hle
  have hchoice (U : Submodule K (ι → K)) : ∃ v : V, U ≠ ⊤ → v.val ∉ U := by
    by_cases h : U = ⊤
    · exact ⟨⟨0,fun j => by simp [NeZero.ne p]⟩,fun hn => (hn h).elim⟩
    by_contra! hbad
    apply h
    rw [eq_top_iff, ← twisted_span (p := p) (K := K) σ hs, span_le]
    exact fun x hx => (hbad ⟨x,hx⟩).2
  choose v hv using hchoice
  let t (x : ι → V) (c : ZMod p) : ι → V := Function.update x i
    ⟨_, (x i).property.add_scale (v (S i x)).property c⟩
  refine ⟨t, fun x y c d hx hy he => ?_⟩
  have hrest (j : ι) (hj : j ≠ i) : x j = y j := by
    simpa [t, hj] using congrFun he j
  have hEq : S i x = S i y := by
    exact congrArg (span K) (Set.image_congr fun j hj => congrArg Subtype.val
      (hrest j (by simpa using hj)))
  have hh := congrArg Subtype.val (congrFun he i)
  simp only [t, Function.update_self, ← hEq] at hh
  have hcd : c = d := by
    by_contra hn
    have hu : (algebraMap (ZMod p) K c - algebraMap (ZMod p) K d) • (v (S i x)).val =
        (y i).val - (x i).val := by
      rw [sub_smul, sub_eq_sub_iff_add_eq_add, add_comm _ (x i).val]
      exact hh
    apply hv _ (hS x)
    apply ((S i x).smul_mem_iff (sub_ne_zero.mpr ((algebraMap (ZMod p) K).injective.ne hn))).mp
    rw [hu]
    exact (S i x).sub_mem (hEq.symm ▸ hy) hx
  subst d
  refine ⟨funext fun j => ?_, rfl⟩
  by_cases hj : j = i
  · subst j
    exact Subtype.ext (add_right_cancel hh)
  · exact hrest j hj
end Matrices
end
section -- TwistedMatrix
open Matrix Polynomial Module
namespace Matrices
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
  [CharP K p] {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι}
set_option maxHeartbeats 1100000 in
omit [Fact p.Prime] [Algebra (ZMod p) K] [CharP K p] in
def frameMatrix (r : TwistedFrame p σ K) : Matrix ι ι K :=
  Matrix.of fun i => (r.val i).val
set_option maxHeartbeats 1100000 in
omit [Fact p.Prime] [Algebra (ZMod p) K] [CharP K p] in
theorem frameMatrix_unit [DecidableEq ι] (r : TwistedFrame p σ K) :
    IsUnit (frameMatrix r) :=
  Matrix.linearIndependent_rows_iff_isUnit.mp r.property
set_option maxHeartbeats 1100000 in
theorem twisted_expansion (r : TwistedFrame p σ K) (x : ι → K) (hx : Twisted p σ x) :
    ∃ c : ι → ZMod p, (fun i => algebraMap (ZMod p) K (c i)) ᵥ* frameMatrix r = x := by
  let b := basisOfLinearIndependentOfCardEqFinrank' _ r.property (by simp)
  have he : ⇑b = fun i => (r.val i).val := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hb (i : ι) : Twisted p σ (b i) := by rw [he]; exact (r.val i).property
  have ht := (twisted_coords b hb (b.equivFun x)).mp (by simpa using hx)
  choose c hc using fun i => mem_zmod_of_pow_eq (p := p) _ (ht i)
  refine ⟨c, ?_⟩
  have hu := b.equivFun.symm_apply_apply x
  rw [b.equivFun_symm_apply, he] at hu
  rw [funext hc]
  ext i
  simpa only [vecMul_apply_eq_sum, frameMatrix, of_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] using congrFun hu i
set_option maxHeartbeats 1100000 in
theorem twisted_matrix_exists [DecidableEq ι] (r : TwistedFrame p σ K) (v : TwistedVec p σ K) :
    ∃ (A : Matrix ι ι (ZMod p)) (c : ι → ZMod p),
      A.map (algebraMap (ZMod p) K) * frameMatrix r = frameMatrix r * diagonal v.val ∧
      (fun i => algebraMap (ZMod p) K (c i)) ᵥ* frameMatrix r = 1 ∧
      ∀ i, aeval (v.val i) A.charpoly = 0 := by
  obtain ⟨c,hc⟩ := twisted_expansion r 1 (fun _ => by simp)
  have ht (i : ι) : Twisted p σ ((r.val i).val * v.val) := by
    intro j
    rw [Pi.mul_apply, Pi.mul_apply, (r.val i).property j, v.property j, mul_pow]
  choose w hw using fun i => twisted_expansion r _ (ht i)
  let A := Matrix.of w
  have hA : A.map (algebraMap (ZMod p) K) * frameMatrix r = frameMatrix r * diagonal v.val := by
    ext i j
    rw [mul_diagonal]
    exact congrFun (hw i) j
  refine ⟨A,c,hA,hc,fun i => ?_⟩
  let u := (frameMatrix_unit r).unit
  have he : A.map (algebraMap (ZMod p) K) = u.val * diagonal v.val * (u⁻¹).val := by
    rw [← show A.map (algebraMap (ZMod p) K) * u.val = u.val * diagonal v.val from hA,
      Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [aeval_def, ← eval_map, ← charpoly_map, he, charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, charpoly_diagonal,
    eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
set_option maxHeartbeats 1100000 in
theorem unique_marked_frame {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A S T : Matrix ι ι K) (c v : ι → K) (hv : Function.Injective v) (hS : IsUnit S)
    (hs : A * S = S * diagonal v) (ht : A * T = T * diagonal v)
    (cs : c ᵥ* S = 1) (ct : c ᵥ* T = 1) : S = T := by
  let U := S⁻¹ * T
  have he : S * U = T := by
    rw [show U = S⁻¹ * T from rfl, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S).mp hS), Matrix.one_mul]
  have hcomm : diagonal v * U = U * diagonal v := by
    apply hS.mul_right_inj.mp
    rw [← Matrix.mul_assoc, ← hs, Matrix.mul_assoc, he, ← Matrix.mul_assoc, he, ht]
  have hoff (i j : ι) (h : i ≠ j) : U i j = 0 := by
    have hh := congrArg (fun M => M i j) hcomm
    simp only [diagonal_mul, mul_diagonal] at hh
    by_contra hn
    rw [mul_comm (U i j)] at hh
    exact h (hv (mul_right_cancel₀ hn hh))
  have hone : (1 : ι → K) ᵥ* U = 1 := by rw [← cs, vecMul_vecMul, he, ct, cs]
  have hU : U = 1 := by
    ext i j
    rw [Matrix.one_apply]
    by_cases h : i = j
    · subst j
      have hh := congrFun hone i
      rw [vecMul_apply_eq_sum, Finset.sum_eq_single i] at hh
      · simpa using hh
      · intro j _ hj
        rw [hoff j i hj, mul_zero]
      · simp
    · simp [h, hoff i j h]
  rwa [hU, Matrix.mul_one] at he
set_option maxHeartbeats 1100000 in
abbrev TwistedLabels {ι : Type*} (p : ℕ) (σ : Equiv.Perm ι) (K : Type*) [Field K] :=
  {v : TwistedVec p σ K // Function.Injective v.val}
set_option maxHeartbeats 1100000 in
theorem frame_encoding [DecidableEq ι] [Finite K] (σ : Equiv.Perm ι) :
    ∃ e : (TwistedLabels p σ K × TwistedFrame p σ K) ↪
      Matrix ι ι (ZMod p) × (ι → ZMod p) × (ι → ι),
      ∀ x i, aeval (x.1.val.val i) (e x).1.charpoly = 0 := by
  classical
  let X := TwistedLabels p σ K × TwistedFrame p σ K
  choose A c h using fun x : X => twisted_matrix_exists x.2 x.1.val
  have he (M : Matrix ι ι (ZMod p)) : Nonempty (M.charpoly.rootSet K ↪ ι) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Set.fintypeCard_eq_ncard]
    exact (M.charpoly.ncard_rootSet_le K).trans_eq M.charpoly_natDegree_eq_dim
  let d (M : Matrix ι ι (ZMod p)) := (he M).some
  let l (x : X) (i : ι) : (A x).charpoly.rootSet K :=
    ⟨x.1.val.val i, (mem_rootSet_of_ne (A x).charpoly_monic.ne_zero).mpr ((h x).2.2 i)⟩
  let u (x : X) := (A x, c x, fun i => d (A x) (l x i))
  refine ⟨⟨u,?_⟩, fun x i => (h x).2.2 i⟩
  intro x y heq
  obtain ⟨hA,hc,hl⟩ := Prod.mk.inj heq |>.imp_right Prod.mk.inj
  have hv : x.1.val.val = y.1.val.val := by
    ext i
    have hu := congrFun hl i
    exact (show ∀ (M N : Matrix ι ι (ZMod p)) (a : M.charpoly.rootSet K)
        (b : N.charpoly.rootSet K), M = N → d M a = d N b → a.val = b.val by
      rintro M _ a b rfl hab
      exact congrArg Subtype.val ((d M).injective hab)) _ _ _ _ hA hu
  refine Prod.ext (Subtype.ext (Subtype.ext hv)) ?_
  have hxy := unique_marked_frame ((A x).map (algebraMap (ZMod p) K))
    (frameMatrix x.2) (frameMatrix y.2) (fun i => algebraMap (ZMod p) K (c x i))
    x.1.val.val x.1.property (frameMatrix_unit x.2) (h x).1
    (by rw [hA, hv]; exact (h y).1) (h x).2.1 (by rw [hc]; exact (h y).2.1)
  exact Subtype.ext (funext fun i => Subtype.ext (congrArg (fun M => M i) hxy))
end Matrices
end
section -- FrobeniusDensity
open Matrix Polynomial Module
namespace Matrices
variable {I : Type*} {k : I → ℕ} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 1100000 in
def FrobeniusTuple (σ : ∀ i, Equiv.Perm (Fin (k i)))
    (A : ∀ i, Matrix (Fin (k i)) (Fin (k i)) (ZMod p)) : Prop :=
  ∃ v : (Σ i, Fin (k i)) → AlgebraicClosure (ZMod p), Function.Injective v ∧
    (∀ i j, aeval (v ⟨i,j⟩) (A i).charpoly = 0) ∧ (∀ i j, v ⟨i,σ i j⟩ = v ⟨i,j⟩ ^ p)
set_option maxHeartbeats 1100000 in
def blockPerm (σ : ∀ i, Equiv.Perm (Fin (k i))) : Equiv.Perm (Σ i, Fin (k i)) :=
  Equiv.sigmaCongrRight σ
set_option maxHeartbeats 1100000 in
theorem blockPerm_pow (σ : ∀ i, Equiv.Perm (Fin (k i))) (m : ℕ) (i : I) (j : Fin (k i)) :
    (blockPerm σ ^ m) ⟨i,j⟩ = ⟨i,(σ i ^ m) j⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih]
    rfl
variable {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K] [Finite K]
set_option maxHeartbeats 1100000 in
abbrev FrameMark (p n : ℕ) := (Fin n → ZMod p) × (Fin n → Fin n)
set_option maxHeartbeats 1100000 in
theorem tuple_encoding (σ : ∀ i, Equiv.Perm (Fin (k i))) :
    Nonempty ((TwistedLabels p (blockPerm σ) K × (∀ i, TwistedFrame p (σ i) K)) ↪
      {A : ∀ i, Matrix (Fin (k i)) (Fin (k i)) (ZMod p) // FrobeniusTuple σ A} ×
        (∀ i, FrameMark p (k i))) := by
  classical
  choose e he using fun i => frame_encoding (p := p) (K := K) (σ i)
  let X := TwistedLabels p (blockPerm σ) K × (∀ i, TwistedFrame p (σ i) K)
  let v (x : X) (i : I) : TwistedLabels p (σ i) K :=
    ⟨⟨fun j => x.1.val.val ⟨i,j⟩, fun j => x.1.val.property ⟨i,j⟩⟩,
      fun _ _ h => by simpa using x.1.property h⟩
  let a (x : X) (i : I) := e i (v x i, x.2 i)
  let ρ : K →ₐ[ZMod p] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  have ha (x : X) : FrobeniusTuple σ (fun i => (a x i).1) := by
    refine ⟨ρ ∘ x.1.val.val, ρ.injective.comp x.1.property, fun i j => ?_, fun i j => ?_⟩
    · simp only [Function.comp_apply, aeval_algHom_apply]
      exact (congrArg ρ (he i (v x i,x.2 i) j)).trans (map_zero ρ)
    · exact (congrArg ρ (x.1.val.property ⟨i,j⟩)).trans (map_pow ρ _ _)
  let u (x : X) := (⟨fun i => (a x i).1,ha x⟩ :
    {A : ∀ i, Matrix (Fin (k i)) (Fin (k i)) (ZMod p) // FrobeniusTuple σ A})
  refine ⟨⟨fun x => (u x, fun i => (a x i).2), ?_⟩⟩
  intro x y h
  have heq (i : I) : (v x i,x.2 i) = (v y i,y.2 i) := by
    apply (e i).injective
    exact Prod.ext (congrFun (congrArg Subtype.val (Prod.mk.inj h).1) i)
      (congrFun (Prod.mk.inj h).2 i)
  refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (funext fun i => (Prod.mk.inj (heq i)).2)
  funext z
  obtain ⟨i,j⟩ := z
  exact congrArg (fun z => z.val.val j) (Prod.mk.inj (heq i)).1
set_option maxHeartbeats 1100000 in
theorem frobenius_density [Fintype I] (σ : ∀ i, Equiv.Perm (Fin (k i)))
    (hp : 2 * (∑ i, k i) ^ 2 ≤ p) :
    p ^ (∑ i, k i ^ 2) ≤ (2 ^ (Fintype.card I + 1) * ∏ i, k i ^ k i) *
      Nat.card {A : ∀ i, Matrix (Fin (k i)) (Fin (k i)) (ZMod p) // FrobeniusTuple σ A} := by
  classical
  let m := orderOf (blockPerm σ)
  let L := GaloisField p m
  have hm : finrank (ZMod p) L = m := GaloisField.finrank p (orderOf_pos _).ne'
  have hs : blockPerm σ ^ finrank (ZMod p) L = 1 := by rw [hm]; exact pow_orderOf_eq_one _
  have hi (i : I) : σ i ^ finrank (ZMod p) L = 1 := by
    ext j : 1
    have he := blockPerm_pow σ (finrank (ZMod p) L) i j
    rw [hs] at he
    simpa using he.symm
  have hl : p ^ (∑ i, k i) ≤ 2 * Nat.card (TwistedLabels p (blockPerm σ) L) := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using
      twisted_distinct_card hs (by simpa using hp)
  have hpi (i : I) : 2 * k i ≤ p := by
    have h := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact le_trans (Nat.mul_le_mul_left _ (h.trans (Nat.le_self_pow (by decide) _))) hp
  have hr : p ^ (∑ i, k i ^ 2) ≤
      2 ^ Fintype.card I * Nat.card (∀ i, TwistedFrame p (σ i) L) := by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum, ← Finset.card_univ,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro i _
    simpa using twisted_frame_card (hi i) (by simpa using hpi i)
  have hc := Nat.card_le_card_of_injective _ (tuple_encoding (p := p) (K := L) σ).some.injective
  have hmark : Nat.card (∀ i, FrameMark p (k i)) =
      p ^ (∑ i, k i) * ∏ i, k i ^ k i := by
    rw [Nat.card_pi]
    simp only [FrameMark, Nat.card_prod, Nat.card_fun, Nat.card_zmod,
      Nat.card_fin, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Nat.card_prod, Nat.card_prod, hmark] at hc
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Fact.out : p.Prime).pos (∑ i, k i))
  refine (Nat.mul_le_mul hl hr).trans ?_
  rw [show ∀ x y : ℕ, 2 * x * (2 ^ Fintype.card I * y) =
      2 ^ (Fintype.card I + 1) * (x * y) from fun x y => by rw [pow_succ]; ac_rfl]
  exact (Nat.mul_le_mul_left _ hc).trans_eq (by ring)
end Matrices
end
section -- FrobeniusLabels
open NumberField Polynomial
namespace Matrices
variable {K : Type*} [Field K]
set_option maxHeartbeats 1100000 in
theorem integral_split_roots (f : ℤ[X]) (hf : f.Monic)
    (hs : (f.map (algebraMap ℤ K)).Splits) :
    (f.map (algebraMap ℤ (𝓞 K))).roots.card = f.natDegree := by
  classical
  let i := algebraMap (𝓞 K) K
  have he : (f.map (algebraMap ℤ (𝓞 K))).map i = f.map (algebraMap ℤ K) := by
    rw [map_map, IsScalarTower.algebraMap_eq ℤ (𝓞 K) K]
  have h := filter_roots_map_range_eq_map_roots (f := i)
    RingOfIntegers.coe_injective (f.map (algebraMap ℤ (𝓞 K)))
  rw [he, Multiset.filter_eq_self.mpr] at h
  · simpa only [Multiset.card_map, ← hs.natDegree_eq_card_roots,
      hf.natDegree_map] using congrArg Multiset.card h.symm
  · intro x hx
    have hr : IsIntegral ℤ x := ⟨f, hf, by
      rw [← eval_map]
      exact (mem_roots (hf.map _).ne_zero).mp hx⟩
    exact ⟨⟨x,hr⟩, rfl⟩
set_option maxHeartbeats 1100000 in
theorem frobenius_labels [NumberField K] {ι : Type*} [Fintype ι] (f : ℤ[X]) (hf : f.Monic)
    (hd : f.natDegree = Fintype.card ι) (hs : (f.map (algebraMap ℤ K)).Splits)
    {p : ℕ} [Fact p.Prime] (ρ : 𝓞 K →+* AlgebraicClosure (ZMod p)) (g : Gal(K/ℚ))
    (hg : ∀ x, ρ (g • x) = ρ x ^ p)
    (σ : Equiv.Perm ι) (v : ι → AlgebraicClosure (ZMod p)) (hv : Function.Injective v)
    (hr : ∀ i, aeval (v i) f = 0) (hσ : ∀ i, v (σ i) = v i ^ p) :
    ∃ a : ι → 𝓞 K, Function.Injective a ∧ (∀ i, aeval (a i) f = 0) ∧
      (∀ i, ρ (a i) = v i) ∧ (∀ i, g • a i = a (σ i)) := by
  classical
  let F := f.map (algebraMap ℤ (𝓞 K))
  have hc : F.roots.card = f.natDegree := integral_split_roots f hf hs
  have hm := (hf.map (algebraMap ℤ (𝓞 K))).roots_map_of_card_eq_natDegree ρ
    (hc.trans (hf.natDegree_map _).symm)
  rw [map_map, Subsingleton.elim (ρ.comp (algebraMap ℤ (𝓞 K)))
    (algebraMap ℤ (AlgebraicClosure (ZMod p)))] at hm
  have hpre (i : ι) : ∃ a ∈ F.roots, ρ a = v i := by
    apply Multiset.mem_map.mp
    rw [hm, mem_roots (hf.map _).ne_zero, IsRoot.def, eval_map]
    exact hr i
  choose a ha he using hpre
  have hinj : Function.Injective a := fun i j h => hv (by rw [← he i, ← he j, h])
  have hall (x : 𝓞 K) (hx : x ∈ F.roots) : ∃ i, a i = x := by
    have hsub : Finset.univ.image a ⊆ F.roots.toFinset := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact Multiset.mem_toFinset.mpr (ha i)
    have hEq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← hd, ← hc]
      exact Multiset.toFinset_card_le _)
    simpa using (show x ∈ Finset.univ.image a from hEq.symm ▸ Multiset.mem_toFinset.mpr hx)
  have heval (x : 𝓞 K) : x ∈ F.roots ↔ aeval x f = 0 := by
    dsimp [F]
    rw [mem_roots (hf.map _).ne_zero, IsRoot.def, eval_map, aeval_def]
    rfl
  refine ⟨a, hinj, fun i => (heval _).mp (ha i), he, fun i => ?_⟩
  let e := MulSemiringAction.toAlgHom ℤ (𝓞 K) g
  have hx : g • a i ∈ F.roots := by
    rw [heval]
    change aeval (e (a i)) f = 0
    rw [aeval_algHom_apply, (heval _).mp (ha i), map_zero]
  obtain ⟨j,hj⟩ := hall _ hx
  have hji : j = σ i := hv (by rw [← he j, hj, hg, he, hσ])
  rw [← hj, hji]
end Matrices
end
section -- ConjugacyDetection
namespace Matrices
open MulAction Finset
set_option maxHeartbeats 1100000 in
theorem subsingleton_of_all_fixed {G X : Type*} [Group G] [Fintype G]
    [Fintype X] [MulAction G X] [IsPretransitive G X]
    (h : ∀ g : G, ∃ x : X, g • x = x) : Subsingleton X := by
  classical
  have : Nonempty X := (h 1).nonempty
  have : Subsingleton (orbitRel.Quotient G X) :=
    (pretransitive_iff_subsingleton_quotient G X).mp inferInstance
  let : Fintype (orbitRel.Quotient G X) := Fintype.ofFinite _
  let (g : G) : Fintype (fixedBy X g) := Fintype.ofFinite _
  have : Nonempty (orbitRel.Quotient G X) :=
    ⟨Quotient.mk _ (Classical.arbitrary X)⟩
  let : Unique (orbitRel.Quotient G X) :=
    { default := Classical.arbitrary _
      uniq := fun _ => Subsingleton.elim _ _ }
  have hs := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  simp only [Fintype.card_unique,one_mul] at hs
  have hp (g : G) : 1 ≤ Fintype.card (fixedBy X g) := by
    obtain ⟨x,hx⟩ := h g
    exact Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩
  suffices hc : Fintype.card X ≤ 1 from ⟨Fintype.card_le_one_iff.mp hc⟩
  by_contra hn
  have hi : 1 < Fintype.card (fixedBy X (1 : G)) := by
    let e : fixedBy X (1 : G) ≃ X :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x,one_smul G x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e]
    exact Nat.lt_of_not_ge hn
  have he := Finset.sum_lt_sum (s := univ) (fun g _ => hp g) ⟨1,mem_univ _,hi⟩
  rw [hs, sum_const, card_univ, smul_eq_mul, mul_one] at he
  exact (lt_irrefl _) he
set_option maxHeartbeats 1100000 in
theorem subgroup_eq_top_of_conjugates {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (h : ∀ g : G, ∃ a : G, a⁻¹*g*a ∈ H) : H = ⊤ := by
  classical
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hf : ∀ g : G, ∃ x : G ⧸ H, g • x = x := by
    intro g
    obtain ⟨a,ha⟩ := h g
    refine ⟨QuotientGroup.mk a, QuotientGroup.eq.mpr ?_⟩
    simpa [mul_assoc] using H.inv_mem ha
  let : Subsingleton (G ⧸ H) := subsingleton_of_all_fixed hf
  apply top_unique
  intro g _
  have he : (QuotientGroup.mk (1:G) : G ⧸ H) = QuotientGroup.mk g := Subsingleton.elim _ _
  simpa using QuotientGroup.eq.mp he
end Matrices
end
section -- JointGalois
open Polynomial NumberField Matrix
namespace Matrices
variable {I K : Type*} [Field K] [NumberField K] {k : I → ℕ}
set_option maxHeartbeats 1100000 in
def DistinctRoots (f : I → ℤ[X]) (a : ∀ i, Fin (k i) → K) : Prop :=
  Function.Injective (fun x : Σ i, Fin (k i) => a x.1 x.2) ∧
  ∀ i j, aeval (a i j) (f i) = 0
set_option maxHeartbeats 1100000 in
theorem lift_frobenius_tuple [IsGalois ℚ K] {p : ℕ} [Fact p.Prime]
    (A : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℤ)
    (hs : ∀ i, ((A i).charpoly.map (algebraMap ℤ K)).Splits)
    (σ : ∀ i, Equiv.Perm (Fin (k i)))
    (h : FrobeniusTuple σ (fun i => (A i).map (Int.castRingHom (ZMod p)))) :
    ∃ (a : ∀ i, Fin (k i) → K) (g : Gal(K/ℚ)),
      DistinctRoots (fun i => (A i).charpoly) a ∧ ∀ i j, g (a i j) = a i (σ i j) := by
  obtain ⟨v,hv,hr,ht⟩ := h
  obtain ⟨ρ,g,hg⟩ := exists_integral_frobenius K p
  have hr' (i : I) (j : Fin (k i)) : aeval (v ⟨i,j⟩) (A i).charpoly = 0 := by
    rw [aeval_eq_aeval_map (φ := Int.castRingHom (ZMod p)) (by exact Subsingleton.elim _ _),
      ← Matrix.charpoly_map]
    exact hr i j
  have hinj (i : I) : Function.Injective (fun j => v ⟨i,j⟩) :=
    fun _ _ he => by simpa using hv he
  choose a ha using fun i => frobenius_labels (A i).charpoly (A i).charpoly_monic
    (A i).charpoly_natDegree_eq_dim (hs i) ρ g hg (σ i) _ (hinj i) (hr' i) (ht i)
  refine ⟨fun i j => (a i j : K), g, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i,j⟩ ⟨l,m⟩ he
    have he' : a i j = a l m := RingOfIntegers.coe_injective he
    exact hv (((ha i).2.2.1 j).symm.trans ((congrArg ρ he').trans ((ha l).2.2.1 m)))
  · intro i j
    let e := IsScalarTower.toAlgHom ℤ (𝓞 K) K
    change aeval (e (a i j)) (A i).charpoly = 0
    rw [aeval_algHom_apply, (ha i).2.1 j, map_zero]
  · intro i j
    exact congrArg (fun x : 𝓞 K => (x : K)) ((ha i).2.2.2 j)
set_option maxHeartbeats 1100000 in
def rootAction (a : ∀ i, Fin (k i) → K) : Subgroup (∀ i, Equiv.Perm (Fin (k i))) where
  carrier := {σ | ∃ g : Gal(K/ℚ), ∀ i j, g (a i j) = a i (σ i j)}
  one_mem' := ⟨1,fun _ _ => rfl⟩
  mul_mem' := by
    rintro σ τ ⟨g,hg⟩ ⟨h,hh⟩
    exact ⟨g*h,fun i j => (congrArg g (hh i j)).trans (hg i _)⟩
  inv_mem' := by
    rintro σ ⟨g,hg⟩
    refine ⟨g⁻¹, fun i j => ?_⟩
    apply g.injective
    simp [hg]
set_option maxHeartbeats 1100000 in
theorem root_relabel {f : I → ℤ[X]} (hd : ∀ i, (f i).natDegree = k i)
    {a b : ∀ i, Fin (k i) → K} (ha : DistinctRoots f a) (hb : DistinctRoots f b)
    (hf : ∀ i, (f i).Monic) (i : I) :
    ∃ e : Equiv.Perm (Fin (k i)), ∀ j, a i j = b i (e j) := by
  classical
  have hi : Function.Injective (a i) := fun j l h => by
    simpa using ha.1 (a₁ := ⟨i,j⟩) (a₂ := ⟨i,l⟩) h
  let d (j : Fin (k i)) : (f i).rootSet K :=
    ⟨b i j, (mem_rootSet_of_ne (hf i).ne_zero).mpr (hb.2 i j)⟩
  have hdi : Function.Injective d := fun j l h => by
    simpa using hb.1 (a₁ := ⟨i,j⟩) (a₂ := ⟨i,l⟩) (congrArg Subtype.val h)
  have hc : Fintype.card ((f i).rootSet K) ≤ Fintype.card (Fin (k i)) := by
    rw [Set.fintypeCard_eq_ncard, Fintype.card_fin, ← hd]
    exact (f i).ncard_rootSet_le K
  have hs : Function.Surjective d := by
    by_contra hn
    exact (Fintype.card_lt_of_injective_not_surjective d hdi hn).not_ge hc
  choose e he using fun j => hs ⟨a i j,(mem_rootSet_of_ne (hf i).ne_zero).mpr (ha.2 i j)⟩
  have he' (j) : a i j = b i (e j) := congrArg Subtype.val (he j).symm
  have hei : Function.Injective e := fun j l h => hi (by rw [he' j, he' l, h])
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp hei),he'⟩
set_option maxHeartbeats 1100000 in
theorem full_root_action [Fintype I] [IsGalois ℚ K]
    (A : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℤ)
    (hs : ∀ i, ((A i).charpoly.map (algebraMap ℤ K)).Splits)
    (h : ∀ σ : ∀ i, Equiv.Perm (Fin (k i)), ∃ p : ℕ, ∃ _hp : Fact p.Prime,
      FrobeniusTuple σ (fun i => (A i).map (Int.castRingHom (ZMod p)))) :
    ∃ a : ∀ i, Fin (k i) → K, DistinctRoots (fun i => (A i).charpoly) a ∧ rootAction a = ⊤ := by
  classical
  have hh (σ : ∀ i, Equiv.Perm (Fin (k i))) : ∃ (a : ∀ i, Fin (k i) → K) (g : Gal(K/ℚ)),
      DistinctRoots (fun i => (A i).charpoly) a ∧ ∀ i j, g (a i j) = a i (σ i j) := by
    obtain ⟨p,hp,hσ⟩ := h σ
    exact lift_frobenius_tuple A hs σ hσ
  obtain ⟨a,_,ha,_⟩ := hh 1
  refine ⟨a,ha,subgroup_eq_top_of_conjugates _ (fun σ => ?_)⟩
  obtain ⟨b,g,hb,hg⟩ := hh σ
  choose e he using root_relabel
    (fun i => (A i).charpoly_natDegree_eq_dim.trans (Fintype.card_fin _)) ha hb
    (fun i => (A i).charpoly_monic)
  refine ⟨e,g, fun i j => ?_⟩
  rw [he, hg, he]
  simp
variable [Fintype I]
set_option maxHeartbeats 1100000 in
abbrev jointField (f : I → ℤ[X]) := ((∏ i, f i).map (algebraMap ℤ ℚ)).SplittingField
set_option maxHeartbeats 1100000 in
instance jointField_numberField (f : I → ℤ[X]) : NumberField (jointField f) where
set_option maxHeartbeats 1100000 in
instance jointField_galois (f : I → ℤ[X]) : IsGalois ℚ (jointField f) where
  to_normal := Polynomial.SplittingField.instNormal ((∏ i, f i).map (algebraMap ℤ ℚ))

set_option maxHeartbeats 1100000 in
def FullJointGalois (k : I → ℕ) (f : I → ℤ[X]) : Prop :=
  ∃ a : ∀ i, Fin (k i) → jointField f, DistinctRoots f a ∧ rootAction a = ⊤
set_option maxHeartbeats 1100000 in
theorem full_joint_galois_of_frobenius
    (A : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℤ)
    (h : ∀ σ : ∀ i, Equiv.Perm (Fin (k i)), ∃ p : ℕ, ∃ _hp : Fact p.Prime,
      FrobeniusTuple σ (fun i => (A i).map (Int.castRingHom (ZMod p)))) :
    FullJointGalois k (fun i => (A i).charpoly) := by
  classical
  refine full_root_action A (fun i => ?_) h
  let f := ∏ j, (A j).charpoly
  have hs := Polynomial.SplittingField.splits (f.map (algebraMap ℤ ℚ))
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hs
  have hf : f.Monic := monic_prod_of_monic _ _ fun j _ => (A j).charpoly_monic
  apply hs.of_dvd (hf.map _).ne_zero
  exact Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
end Matrices
end
section -- FlagDiagonalExact
namespace Matrices
open Matrix Polynomial
noncomputable section
variable {r : ℕ}
set_option maxHeartbeats 1100000 in
def RationalFullGalois (m : Fin r → ℕ) (f : Fin r → ℚ[X]) : Prop :=
  ∃ g : Fin r → ℤ[X], (∀ i, (g i).map (Int.castRingHom ℚ) = f i) ∧ FullJointGalois m g
end
end Matrices
end
section -- JointIrreducible
open Polynomial
namespace Matrices
variable {r : ℕ} {m : Fin r → ℕ} {f : Fin r → ℚ[X]}
set_option maxHeartbeats 1100000 in
theorem RationalFullGalois.irreducible (h : RationalFullGalois m f)
    (hf : ∀ i, (f i).Monic ∧ (f i).natDegree = m i) (i : Fin r) (hi : 0 < m i) :
    Irreducible (f i) := by
  classical
  obtain ⟨g,he,a,ha,ht⟩ := h
  let j₀ : Fin (m i) := ⟨0,hi⟩
  let x := a i j₀
  have hx : aeval x (f i) = 0 := by
    rw [← he i, ← aeval_eq_aeval_map (by exact Subsingleton.elim _ _)]
    exact ha.2 i j₀
  have hint : IsIntegral ℚ x := ⟨f i, (hf i).1, hx⟩
  let P := minpoly ℚ x
  have hr (j : Fin (m i)) : aeval (a i j) P = 0 := by
    let σ : ∀ l, Equiv.Perm (Fin (m l)) :=
      Function.update (1 : ∀ l, Equiv.Perm (Fin (m l))) i (Equiv.swap j₀ j)
    have hσ : σ ∈ rootAction a := ht.symm ▸ Subgroup.mem_top σ
    obtain ⟨τ,hτ⟩ := hσ
    have h0 : τ x = a i j := by simp [x,hτ,σ]
    rw [← h0, aeval_algHom_apply, minpoly.aeval, map_zero]
  have hinj : Function.Injective (a i) := fun j l h => by
    simpa using ha.1 (a₁ := ⟨i,j⟩) (a₂ := ⟨i,l⟩) h
  have hd := (distinct_roots_bound P (minpoly.monic hint) _ hinj hr).1
  have eq := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (hf i).1
    (minpoly.dvd _ _ hx) ((hf i).2.le.trans hd)
  rw [eq]
  exact minpoly.irreducible hint
end Matrices
end
section -- NoLinear
namespace Matrices
open Polynomial
variable {n : ℕ} {b : Body} {T : ℝ} {A : Mat n}
set_option maxHeartbeats 1100000 in
theorem InRegion.integer_lift (hA : InRegion b T A) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, B.map (algebraMap ℤ ℚ) = A := by
  let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => (hA.1 i j).choose
  refine ⟨B, ?_⟩
  ext i j
  rw [Matrix.map_apply]
  change ((B i j : ℤ) : ℚ) = A i j
  exact (hA.1 i j).choose_spec.1.symm
set_option maxHeartbeats 1100000 in
theorem InRegion.integer_of_charpoly_root (hA : InRegion b T A) {x : ℚ}
    (hx : A.charpoly.IsRoot x) : ∃ z : ℤ, x = (z : ℚ) := by
  obtain ⟨B, hB⟩ := hA.integer_lift
  have hint : IsIntegral ℤ x := by
    refine ⟨B.charpoly, B.charpoly_monic, ?_⟩
    rw [← eval_map, ← Matrix.charpoly_map, hB]
    exact hx
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨z, by simpa using hz.symm⟩
set_option maxHeartbeats 1100000 in
theorem InRegion.integer_root_iff_linear_dvd (hA : InRegion b T A) :
    (∃ z : ℤ, A.charpoly.IsRoot (z : ℚ)) ↔
      ∃ f : ℚ[X], f ∣ A.charpoly ∧ f.natDegree = 1 := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨X - C (z : ℚ), dvd_iff_isRoot.mpr hz, natDegree_X_sub_C _⟩
  · rintro ⟨f, hd, hf⟩
    have hne : f ≠ 0 := by
      intro h
      simp [h] at hf
    have hdeg : f.degree = 1 := by
      simpa using (degree_eq_iff_natDegree_eq hne).mpr hf
    obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one hdeg
    have hroot := hx.dvd hd
    obtain ⟨z, rfl⟩ := hA.integer_of_charpoly_root hroot
    exact ⟨z, hroot⟩
set_option maxHeartbeats 1100000 in
theorem InRegion.no_linear_dvd (hA : InRegion b T A)
    (hno : ¬ ∃ z : ℤ, A.charpoly.IsRoot (z : ℚ)) {f : ℚ[X]}
    (hd : f ∣ A.charpoly) : f.natDegree ≠ 1 :=
  fun hf => hno (hA.integer_root_iff_linear_dvd.mpr ⟨f, hd, hf⟩)
set_option maxHeartbeats 1100000 in
theorem InRegion.two_le_natDegree_of_dvd (hA : InRegion b T A)
    (hno : ¬ ∃ z : ℤ, A.charpoly.IsRoot (z : ℚ)) {f : ℚ[X]}
    (hu : ¬ IsUnit f) (hd : f ∣ A.charpoly) : 2 ≤ f.natDegree := by
  have hp := natDegree_pos_of_not_isUnit_of_dvd_monic A.charpoly_monic hu hd
  have hn := hA.no_linear_dvd hno hd
  omega
end Matrices
end
section -- FactorCoefficientBound
namespace Matrices
open Polynomial Finset
variable {n : ℕ} {T : ℝ} {A : Matrix (Fin n) (Fin n) ℤ} {f : ℤ[X]}
set_option maxHeartbeats 1100000 in
theorem factor_root_bound (hA : ∀ i j, |(A i j : ℝ)| ≤ T) (hf : f ∣ A.charpoly)
    (z : ℂ) (hz : z ∈ (f.map (Int.castRingHom ℂ)).roots) : ‖z‖ ≤ n * T := by
  let B := A.map (Int.castRingHom ℂ)
  have he : Module.End.HasEigenvalue B.toLin' z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
      show B.charpoly = _ from A.charpoly_map (Int.castRingHom ℂ)]
    exact (isRoot_of_mem_roots hz).dvd (Polynomial.map_dvd _ hf)
  obtain ⟨i,hi⟩ := eigenvalue_mem_ball he
  rw [mem_closedBall_iff_norm] at hi
  calc
    ‖z‖ ≤ ‖z - B i i‖ + ‖B i i‖ := norm_le_norm_sub_add _ _
    _ ≤ (∑ j ∈ univ.erase i, ‖B i j‖) + ‖B i i‖ := add_le_add_left hi _
    _ = ∑ j, ‖B i j‖ := sum_erase_add _ _ (mem_univ i)
    _ ≤ ∑ _ : Fin n, T := sum_le_sum fun j _ => by
      change ‖(A i j : ℂ)‖ ≤ _
      rw [Complex.norm_intCast]
      exact hA i j
    _ = _ := by simp
set_option maxHeartbeats 1100000 in
theorem factor_coefficient_choose (hA : ∀ i j, |(A i j : ℝ)| ≤ T) (hm : f.Monic)
    (hf : f ∣ A.charpoly) (k : ℕ) :
    |(f.coeff k : ℝ)| ≤ (n * T) ^ (f.natDegree - k) * f.natDegree.choose k := by
  have he := coeff_le_of_roots_le k hm (IsAlgClosed.splits _) (factor_root_bound hA hf)
  rw [coeff_map, Int.coe_castRingHom, Complex.norm_intCast] at he
  exact he
set_option maxHeartbeats 1100000 in
theorem factor_coefficient_bound (hT : 0 ≤ T) (hA : ∀ i j, |(A i j : ℝ)| ≤ T)
    (hm : f.Monic) (hf : f ∣ A.charpoly) (k : ℕ) :
    |(f.coeff k : ℝ)| ≤ (2 * max 1 (n : ℝ)) ^ n * T ^ (f.natDegree - k) := by
  have hd : f.natDegree ≤ n := by
    simpa using natDegree_le_of_dvd hf A.charpoly_monic.ne_zero
  have hc : (f.natDegree.choose k : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (Nat.choose_le_two_pow f.natDegree k).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
  have hn : (n : ℝ) ^ (f.natDegree - k) ≤ (max 1 (n : ℝ)) ^ n :=
    (pow_le_pow_left₀ (Nat.cast_nonneg n) (le_max_right 1 _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) ((Nat.sub_le _ _).trans hd))
  refine (factor_coefficient_choose hA hm hf k).trans ?_
  rw [mul_pow, mul_comm _ (f.natDegree.choose k : ℝ), ← mul_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hc hn (by positivity) (by positivity)) (by positivity)
end Matrices
end
section -- BinaryReduction
namespace Matrices
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1100000 in
structure BinaryReduced (u v : E) : Prop where
  nz : u ≠ 0
  strip : 2 * |inner ℝ u v| ≤ ‖u‖^2
  length : ‖u‖ ≤ ‖v‖
set_option maxHeartbeats 1100000 in
structure BinaryStrict (u v : E) : Prop where
  nz : u ≠ 0
  strip : 2 * |inner ℝ u v| < ‖u‖^2
  length : ‖u‖ < ‖v‖
variable {u v : E}
open Submodule
variable {x y : E}
end Matrices
end
section -- BinaryBasis
namespace Matrices
open Submodule Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {u v : E}
end Matrices
end
section -- BinaryArea
namespace Matrices
open Submodule Module Matrix Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {u v : E}
end Matrices
end
section -- BinaryCovolume
namespace Matrices
open Submodule Module MeasureTheory Matrix Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
end Matrices
end
section -- BinaryPairs
namespace Matrices
open Real Submodule
noncomputable section
variable {n : ℕ}
variable [NeZero n]
end
end Matrices
end
section -- BinaryPlane
namespace Matrices
open Submodule Module
noncomputable section
variable {n : ℕ}
end
end Matrices
end
section -- BinaryIndex
namespace Matrices
open Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v x y : E} {a b a' b' : ℕ} {c : Fin a} {c' : Fin a'}
end Matrices
end
section -- BinarySaturation
namespace Matrices
open Submodule Module
noncomputable section
variable {n : ℕ}
end
end Matrices
end
section -- BinaryConvolution
namespace Matrices
open Submodule Module Finset
noncomputable section
variable {n : ℕ}
end
end Matrices
end
section -- BinaryMoebius
namespace Matrices
open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section
set_option maxHeartbeats 1100000 in
theorem divisor_mobius_real (k : ℕ) :
    (∑ p ∈ k.divisorsAntidiagonal, (μ p.1 : ℝ)) = if k = 1 then 1 else 0 := by
  rw [← ArithmeticFunction.one_apply,← ArithmeticFunction.coe_moebius_mul_coe_zeta,
    ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro p hp
  have hn := (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hp)).ne'
  simp [ArithmeticFunction.zeta_apply_ne hn]
set_option maxHeartbeats 1100000 in
theorem mobius_sum_product (N : ℕ) (f : ℕ → ℝ) (hz : ∀ k, N < k → f k = 0) :
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, (μ a : ℝ) * f (a*b)) = f 1 := by
  by_cases hn : N = 0
  · rw [hz 1 (by omega),hn]
    simp
  let s := Icc 1 N ×ˢ Icc 1 N
  let g : ℕ × ℕ → ℕ := fun p => p.1*p.2
  have hm : ∀ p ∈ s, g p ∈ Icc 1 (N*N) := by
    intro p hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1,
      Nat.mul_le_mul (Finset.mem_Icc.mp ha).2 (Finset.mem_Icc.mp hb).2⟩
  let w := fun p : ℕ × ℕ => (μ p.1 : ℝ) * f (g p)
  change (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, w (a,b)) = _
  rw [← Finset.sum_product,← Finset.sum_fiberwise_of_maps_to hm w]
  have he (k) (hk : k ∈ Icc 1 (N*N)) :
      (∑ p ∈ s.filter (fun p => g p = k), w p) = if k = 1 then f 1 else 0 := by
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
    have hh : (∑ p ∈ s.filter (fun p => g p = k), w p) =
        (∑ p ∈ s.filter (fun p => g p = k), (μ p.1 : ℝ))*f k := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p hp => by unfold w; rw [(Finset.mem_filter.mp hp).2]
    rw [hh]
    rcases le_or_gt k N with h|h
    · have hset : s.filter (fun p => g p = k) = k.divisorsAntidiagonal := by
        ext p
        rw [Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
        constructor
        · exact fun hp => ⟨hp.2,hk0.ne'⟩
        · intro hp
          have hd := Nat.mem_divisorsAntidiagonal.mpr hp
          have h₁ := Nat.fst_mem_divisors_of_mem_antidiagonal hd
          have h₂ := Nat.snd_mem_divisors_of_mem_antidiagonal hd
          exact ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h₁,
            (Nat.le_of_dvd hk0 (Nat.dvd_of_mem_divisors h₁)).trans h⟩,
            Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h₂,
            (Nat.le_of_dvd hk0 (Nat.dvd_of_mem_divisors h₂)).trans h⟩⟩,hp.1⟩
      rw [hset,divisor_mobius_real]
      split
      · subst k; rw [one_mul]
      · rw [zero_mul]
    · rw [hz k h,mul_zero,if_neg (by omega)]
  rw [Finset.sum_congr rfl he,Finset.sum_ite_eq']
  simp [show 1 ≤ N*N from Nat.mul_pos (by omega) (by omega)]
end
end Matrices
end
section -- BinaryInversion
namespace Matrices
open Finset
open scoped ArithmeticFunction.Moebius
noncomputable section
set_option maxHeartbeats 1100000 in
def scaleSum (w : ℕ → ℝ) (f : ℝ → ℝ) (X : ℝ) :=
  ∑ a ∈ Icc 1 ⌊X⌋₊, w a * f (X/a)
set_option maxHeartbeats 1100000 in
theorem scaleSum_vanish (w : ℕ → ℝ) (f : ℝ → ℝ) {X : ℝ} (h : X < 1) :
    scaleSum w f X = 0 := by
  have he : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr h
  simp [scaleSum,he]
set_option maxHeartbeats 1100000 in
theorem scaleSum_enlarge (w : ℕ → ℝ) {f : ℝ → ℝ} (hf : ∀ X, X < 1 → f X = 0)
    {X : ℝ} {N : ℕ} (h : ⌊X⌋₊ ≤ N) :
    scaleSum w f X = ∑ a ∈ Icc 1 N, w a * f (X/a) := by
  apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl h)
  intro a ha hne
  have ha' := Finset.mem_Icc.mp ha
  have hp : (0:ℝ) < a := by exact_mod_cast (show 0 < a from ha'.1)
  have he : X < a := lt_of_not_ge (fun hx => hne (Finset.mem_Icc.mpr ⟨ha'.1,Nat.le_floor hx⟩))
  rw [hf _ ((div_lt_one hp).mpr he),mul_zero]
set_option maxHeartbeats 1100000 in
theorem scaleSum_nested (w u : ℕ → ℝ) {f : ℝ → ℝ} (hf : ∀ X, X < 1 → f X = 0) (X : ℝ) :
    scaleSum w (scaleSum u f) X = ∑ a ∈ Icc 1 ⌊X⌋₊, ∑ b ∈ Icc 1 ⌊X⌋₊,
      w a * (u b * f (X/((a:ℝ)*b))) := by
  rcases le_or_gt 0 X with hx|hx
  · apply Finset.sum_congr rfl
    intro a ha
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    rw [scaleSum_enlarge u hf (Nat.floor_mono (div_le_self hx ha')),Finset.mul_sum]
    simp only [div_div]
  · have he : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    simp [scaleSum,he]
set_option maxHeartbeats 1100000 in
theorem scaleSum_inversion (d : ℕ) {f : ℝ → ℝ} (hf : ∀ X, X < 1 → f X = 0) :
    scaleSum (fun a => (μ a : ℝ) * (a:ℝ)^d) (scaleSum (fun a => (a:ℝ)^d) f) = f := by
  funext X
  rw [scaleSum_nested _ _ hf]
  let g (k : ℕ) := (k:ℝ)^d * f (X/k)
  have hz (k : ℕ) (h : ⌊X⌋₊ < k) : g k = 0 := by
    have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have he : X < k := lt_of_not_ge (fun hx => h.not_ge (Nat.le_floor hx))
    simp [g,hf _ ((div_lt_one hk).mpr he)]
  refine Eq.trans ?_ ((mobius_sum_product _ g hz).trans (show g 1 = f X by simp [g]))
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp [g,mul_pow,mul_assoc]
variable {n : ℕ} (w : Submodule ℚ (Fin n → ℚ) → ℝ)
end
end Matrices
end
section -- BinaryScaleLimit
namespace Matrices
open Filter Finset Real
open scoped Topology ArithmeticFunction.Moebius
noncomputable section
set_option maxHeartbeats 1100000 in
def normalizedSum (n : ℕ) (f : ℝ → ℝ) (X : ℝ) := f X / X^n
set_option maxHeartbeats 1100000 in
structure PowerLimit (n : ℕ) (f : ℝ → ℝ) (L : ℝ) : Prop where
  vanish : ∀ X, X < 1 → f X = 0
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ X, |normalizedSum n f X| ≤ C
  limit : Tendsto (normalizedSum n f) atTop (𝓝 L)
variable {n d : ℕ} {f : ℝ → ℝ} {L : ℝ}
set_option maxHeartbeats 1100000 in
theorem scaleSum_tsum (hn : 0 < n) (hf : ∀ X, X < 1 → f X = 0)
    (w : ℕ → ℝ) (X : ℝ) :
    normalizedSum n (scaleSum w f) X =
      ∑' a : ℕ, w a / (a:ℝ)^n * normalizedSum n f (X/a) := by
  rw [tsum_eq_sum (s := Icc 1 ⌊X⌋₊)]
  · unfold normalizedSum scaleSum
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hpos : (0:ℝ) < a := by exact_mod_cast (show 0 < a from (Finset.mem_Icc.mp ha).1)
    rw [div_pow,div_div_eq_mul_div]
    field_simp
  · intro a ha
    by_cases h : a = 0
    · simp [h,zero_pow hn.ne']
    have hp : (0:ℝ) < a := by positivity
    have he : X < a := lt_of_not_ge (fun hx => ha (Finset.mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr h,Nat.le_floor hx⟩))
    simp [normalizedSum,hf _ ((div_lt_one hp).mpr he)]
set_option maxHeartbeats 1100000 in
theorem PowerLimit.scale (h : PowerLimit n f L) (hn : 0 < n) (w : ℕ → ℝ)
    (hw : Summable (fun a : ℕ => |w a / (a:ℝ)^n|)) :
    PowerLimit n (scaleSum w f) ((∑' a : ℕ, w a / (a:ℝ)^n) * L) := by
  obtain ⟨C,hC,hb⟩ := h.bounded
  let bound := fun a : ℕ => |w a / (a:ℝ)^n| * C
  have hs : Summable bound := hw.mul_right C
  let g := fun X : ℝ => fun a : ℕ => w a / (a:ℝ)^n * normalizedSum n f (X/a)
  have he : normalizedSum n (scaleSum w f) = fun X => ∑' a, g X a :=
    funext (scaleSum_tsum hn h.vanish w)
  have hg (X : ℝ) (a : ℕ) : ‖g X a‖ ≤ bound a := by
    rw [Real.norm_eq_abs]
    unfold g
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  refine ⟨fun _ hx => scaleSum_vanish _ _ hx,?_,?_⟩
  · refine ⟨∑' a, bound a,tsum_nonneg (fun a => mul_nonneg (abs_nonneg _) hC),fun X => ?_⟩
    rw [he,← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm (hs.of_norm_bounded (hg X)).norm).trans
      ((hs.of_norm_bounded (hg X)).norm.tsum_le_tsum (hg X) hs)
  · rw [he,← tsum_mul_right]
    refine tendsto_tsum_of_dominated_convergence (f := g) hs ?_ (Eventually.of_forall hg)
    intro a
    by_cases ha : a = 0
    · simp [g,ha,zero_pow hn.ne']
    have hp : (0:ℝ) < a := by positivity
    exact (h.limit.comp (tendsto_id.atTop_div_const hp)).const_mul _
set_option maxHeartbeats 1100000 in
def realZetaNat (s : ℕ) := ∑' a : ℕ, 1 / (a:ℝ)^s
set_option maxHeartbeats 1100000 in
theorem power_scale_weight (hd : d < n) (a : ℕ) :
    (a:ℝ)^d / (a:ℝ)^n = 1 / (a:ℝ)^(n-d) := by
  by_cases ha : a = 0
  · simp [ha,zero_pow (show n ≠ 0 by omega),zero_pow (show n-d ≠ 0 by omega)]
  have hp : (a:ℝ) ≠ 0 := by positivity
  rw [pow_sub₀ _ hp hd.le]
  field_simp
set_option maxHeartbeats 1100000 in
theorem PowerLimit.forward (h : PowerLimit n f L) (hd : d+1 < n) :
    PowerLimit n (scaleSum (fun a => (a:ℝ)^d) f) (realZetaNat (n-d) * L) := by
  unfold realZetaNat
  simp_rw [← power_scale_weight (show d < n by omega)]
  apply h.scale (by omega)
  apply (Real.summable_one_div_nat_pow.mpr (show 1 < n-d by omega)).congr
  intro a
  rw [power_scale_weight (show d < n by omega),abs_of_nonneg (by positivity)]
end
end Matrices
end
section -- BinaryPrimitiveLimit
namespace Matrices
open Filter Finset Real
open scoped Topology
noncomputable section
set_option maxHeartbeats 1100000 in
theorem realZetaNat_pos {n : ℕ} (hn : 1 < n) : 0 < realZetaNat n := by
  have hs := Real.summable_one_div_nat_pow.mpr hn
  have he := hs.sum_le_tsum ({1} : Finset ℕ) (fun _ _ => by positivity)
  exact lt_of_lt_of_le (by simp) he
variable {n : ℕ} {w : Submodule ℚ (Fin n → ℚ) → ℝ} {L : ℝ}
end
end Matrices
end
section -- RiemannCell
namespace Matrices
open MeasureTheory Module Filter
open scoped Topology ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Γ : AddSubgroup E} {s : Set E} (hs : ExactCell Γ s)
namespace ExactCell
set_option maxHeartbeats 1100000 in
def sample (R : ℝ) (x : E) : Γ := -(hs (R • x)).choose
set_option maxHeartbeats 1100000 in
theorem sample_mem (R : ℝ) (x : E) : R • x + -(hs.sample R x : E) ∈ s := by
  rw [sample,AddSubgroup.coe_neg,neg_neg,add_comm]
  exact (hs (R • x)).choose_spec.1
set_option maxHeartbeats 1100000 in
theorem sample_unique (R : ℝ) (x : E) (z : Γ) (h : R • x + -(z : E) ∈ s) :
    hs.sample R x = z := by
  have hh : -z = (hs (R • x)).choose :=
    (hs (R • x)).choose_spec.2 (-z) (by simpa only [AddSubgroup.coe_neg,add_comm] using h)
  rw [sample,← hh,neg_neg]
set_option maxHeartbeats 1100000 in
def step (w : E → ℝ) (R : ℝ) (x : E) := w (R⁻¹ • (hs.sample R x : E))
set_option maxHeartbeats 1100000 in
theorem sample_dist {B : ℝ} (hb : ∀ y ∈ s, ‖y‖ ≤ B) {R : ℝ} (hr : 0 < R) (x : E) :
    dist (R⁻¹ • (hs.sample R x : E)) x ≤ B/R := by
  have hh := hb _ (hs.sample_mem R x)
  rw [dist_comm,dist_eq_norm]
  have he : x - R⁻¹ • (hs.sample R x : E) =
      R⁻¹ • (R • x + -(hs.sample R x : E)) := by
    rw [smul_add,inv_smul_smul₀ hr.ne',smul_neg,sub_eq_add_neg]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hh (inv_pos.mpr hr).le
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
set_option maxHeartbeats 1100000 in
def tile (s : Set E) (R : ℝ) (z : E) := (R • ·) ⁻¹' ((· + -z) ⁻¹' s)
set_option maxHeartbeats 1100000 in
omit [FiniteDimensional ℝ E] in
theorem tile_measurable (hm : MeasurableSet s) (R : ℝ) (z : E) : MeasurableSet (tile s R z) :=
  (hm.preimage (measurable_id.add_const _)).preimage (measurable_id.const_smul _)
set_option maxHeartbeats 1100000 in
theorem tile_mass (hv : μ s = 1) {R : ℝ} (hr : 0 < R) (z : E) :
    μ (tile s R z) = ENNReal.ofReal ((R ^ finrank ℝ E)⁻¹) := by
  rw [tile,Measure.addHaar_preimage_smul μ hr.ne',measure_preimage_add_right,hv,mul_one,
    abs_of_pos (by positivity)]
set_option maxHeartbeats 1100000 in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem step_sum (w : E → ℝ) (R : ℝ) (S : Finset E)
    (hi : ∀ z ∈ S, z ∈ Γ) (hc : ∀ z ∈ Γ, w (R⁻¹ • z) ≠ 0 → z ∈ S) :
    hs.step w R = fun x => ∑ z ∈ S, (tile s R z).indicator (fun _ => w (R⁻¹ • z)) x := by
  classical
  funext x
  rw [Finset.sum_eq_single (hs.sample R x : E)]
  · rw [Set.indicator_of_mem (show x ∈ tile s R _ from hs.sample_mem R x)]
    rfl
  · intro z hz hne
    apply Set.indicator_of_notMem
    intro hx
    exact hne (congrArg Subtype.val (hs.sample_unique R x ⟨z,hi z hz⟩ hx)).symm
  · intro hm
    rw [Set.indicator_of_mem (show x ∈ tile s R _ from hs.sample_mem R x)]
    exact not_ne_iff.mp (fun h => hm (hc _ (hs.sample R x).property h))
set_option maxHeartbeats 1100000 in
theorem step_integral (hm : MeasurableSet s) (hv : μ s = 1) (w : E → ℝ) {R : ℝ} (hr : 0 < R)
    (S : Finset E) (hi : ∀ z ∈ S, z ∈ Γ) (hc : ∀ z ∈ Γ, w (R⁻¹ • z) ≠ 0 → z ∈ S) :
    Integrable (hs.step w R) μ ∧ (∫ x, hs.step w R x ∂μ) =
      (∑ z ∈ S, w (R⁻¹ • z)) / R^(finrank ℝ E) := by
  rw [hs.step_sum w R S hi hc]
  have hh (z : E) (_ : z ∈ S) :
      Integrable ((tile s R z).indicator (fun _ => w (R⁻¹ • z))) μ := by
    rw [integrable_indicator_iff (tile_measurable hm _ _)]
    exact integrableOn_const (by rw [tile_mass hv hr]; exact ENNReal.ofReal_ne_top)
  refine ⟨integrable_finsetSum _ hh,?_⟩
  rw [integral_finsetSum _ hh,Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_indicator_const _ (tile_measurable hm _ _),measureReal_def,tile_mass hv hr,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,div_eq_inv_mul]
end ExactCell
end
end Matrices
end
section -- OrthogonalSection
namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
def matrixBody (b : Body) (T : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  match b with
  | .box => {A | ∀ i j, |A i j| ≤ T}
  | .ball => {A | frob A ≤ T}
set_option maxHeartbeats 1100000 in
theorem inRegion_iff_matrixBody (b : Body) {T : ℝ} (ht : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    InRegion b T (A.map (Int.castRingHom ℚ)) ↔ A.map (Int.castRingHom ℝ) ∈ matrixBody b T := by
  have he : (∀ i j, ∃ z : ℤ, (A.map (Int.castRingHom ℚ)) i j = z ∧ |(z : ℝ)| ≤ T) ↔
      ∀ i j, |(A.map (Int.castRingHom ℝ)) i j| ≤ T := by simp
  rw [InRegion,he]
  cases b with
  | box => simp [matrixBody]
  | ball =>
    have hh : frob (A.map (Int.castRingHom ℝ)) ≤ T ↔
        (∑ i, ∑ j, ((A.map (Int.castRingHom ℚ)) i j : ℝ)^2) ≤ T^2 := by
      rw [← sq_le_sq₀ (frob_nonneg _) ht,frob_sq]
      simp
    simp only [matrixBody,Set.mem_ofPred_eq,true_implies,← hh]
    exact ⟨And.right,fun h => ⟨fun i j => (frob_entry _ i j).trans h,h⟩⟩
set_option maxHeartbeats 1100000 in
abbrev SectionSpace (l : Fin n → Fin 2) := EuclideanSpace ℝ (FlagEntry l)
set_option maxHeartbeats 1100000 in
def sectionMatrix (l : Fin n → Fin 2) (Q : Matrix (Fin n) (Fin n) ℝ) :
    SectionSpace l →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun z := Q * entryMat l (fun a => z a) * Qᵀ
  map_add' x y := by
    have hh : entryMat l (fun a => (x+y) a) = entryMat l (fun a => x a) + entryMat l (fun a => y a) := by
      ext i j
      by_cases h : l i ≤ l j <;> simp [entryMat,h]
    rw [hh,mul_add,add_mul]
  map_smul' c x := by
    have hh : entryMat l (fun a => (c • x) a) = c • entryMat l (fun a => x a) := by
      ext i j
      by_cases h : l i ≤ l j <;> simp [entryMat,h]
    rw [hh,Matrix.mul_smul,Matrix.smul_mul]
    rfl
set_option maxHeartbeats 1100000 in
theorem sectionMatrix_frob (l : Fin n → Fin 2) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hq : Qᵀ * Q = 1) (z : SectionSpace l) : frob (sectionMatrix l Q z) = ‖z‖ := by
  change frob (Q * entryMat l (fun a => z a) * Qᵀ) = _
  rw [frob_orthogonal_conj _ hq,entryMat_norm]
set_option maxHeartbeats 1100000 in
def orthogonalSection (l : Fin n → Fin 2) (Q : Matrix (Fin n) (Fin n) ℝ) (b : Body) (T : ℝ) :=
  (sectionMatrix l Q) ⁻¹' matrixBody b T
set_option maxHeartbeats 1100000 in
theorem orthogonalSection_ball (l : Fin n → Fin 2) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hq : Qᵀ * Q = 1) (T : ℝ) :
    orthogonalSection l Q .ball T = closedBall 0 T := by
  ext z
  simp [orthogonalSection,matrixBody,sectionMatrix_frob l hq]
set_option maxHeartbeats 1100000 in
theorem ball_subset_orthogonalSection (l : Fin n → Fin 2) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hq : Qᵀ * Q = 1) (b : Body) (T : ℝ) :
    closedBall 0 T ⊆ orthogonalSection l Q b T := by
  intro z hz
  have hh : frob (sectionMatrix l Q z) ≤ T := by
    simpa [sectionMatrix_frob l hq] using hz
  cases b with
  | ball => exact hh
  | box => exact fun i j => (frob_entry _ i j).trans hh
set_option maxHeartbeats 1100000 in
theorem orthogonalSection_subset_ball (l : Fin n → Fin 2) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hq : Qᵀ * Q = 1) (b : Body) {T : ℝ} (ht : 0 ≤ T) :
    orthogonalSection l Q b T ⊆ closedBall 0 ((n+1:ℝ)*T) := by
  intro z hz
  rw [mem_closedBall,dist_zero_right,← sectionMatrix_frob l hq]
  cases b with
  | ball => exact le_trans (show frob (sectionMatrix l Q z) ≤ T from hz) (le_mul_of_one_le_left ht (by simp))
  | box =>
    have hh := frob_le_of_entries (A := sectionMatrix l Q z) ht hz
    simp only [Fintype.card_fin,← sq,sqrt_sq (Nat.cast_nonneg _)] at hh
    linarith
set_option maxHeartbeats 1100000 in
theorem orthogonalSection_measurable (l : Fin n → Fin 2) (Q : Matrix (Fin n) (Fin n) ℝ)
    (b : Body) (T : ℝ) : MeasurableSet (orthogonalSection l Q b T) := by
  have hm := (sectionMatrix l Q).continuous_of_finiteDimensional.measurable
  apply MeasurableSet.preimage _ hm
  cases b with
  | ball => exact measurableSet_le (by unfold frob; fun_prop) measurable_const
  | box =>
    simp only [matrixBody,Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (by fun_prop) measurable_const
end
end Matrices
end
section -- SectionVolume
namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
def sectionSpan (l : Fin n → Fin 2) (Q : Matrix (Fin n) (Fin n) ℝ) :=
  span ℝ ((fun i => WithLp.toLp 2 (Q.col i)) '' {i | l i = 0} :
    Set (EuclideanSpace ℝ (Fin n)))
set_option maxHeartbeats 1100000 in
def sectionVolume (l : Fin n → Fin 2) (b : Body)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ := by
  classical
  exact if h : ∃ Q : Matrix (Fin n) (Fin n) ℝ, Qᵀ*Q = 1 ∧ sectionSpan l Q = W then
    volume.real (orthogonalSection l h.choose b 1) else 0
set_option maxHeartbeats 1100000 in
theorem section_block_triangular (l : Fin n → Fin 2)
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hp : Pᵀ * P = 1)
    (hs : sectionSpan l Q = sectionSpan l P) :
    (Pᵀ*Q).BlockTriangular l := by
  intro i j hij
  have hh (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ sectionSpan l P) :
      (Pᵀ.toEuclideanLin z) i = 0 := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k,hk,rfl⟩ := hx
      change l k = 0 at hk
      change (Pᵀ * P) i k = 0
      rw [hp,Matrix.one_apply_ne (by intro h; subst i; omega)]
    | zero => simp
    | add x y _ _ hx hy => simp [hx,hy]
    | smul a x _ hx => simp [hx]
  apply hh (WithLp.toLp 2 (Q.col j))
  rw [← hs]
  exact subset_span ⟨j,show l j = 0 by omega,rfl⟩
set_option maxHeartbeats 1100000 in
theorem section_change (l : Fin n → Fin 2)
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hp : Pᵀ * P = 1) (hq : Qᵀ * Q = 1)
    (hs : sectionSpan l Q = sectionSpan l P) :
    ∃ e : SectionSpace l ≃ₗᵢ[ℝ] SectionSpace l, ∀ z, sectionMatrix l P (e z) = sectionMatrix l Q z := by
  have hp' : P * Pᵀ = 1 := (mem_orthogonalGroup_iff _ ℝ).mp ((mem_orthogonalGroup_iff' _ ℝ).mpr hp)
  let A := fun z : SectionSpace l => Pᵀ * sectionMatrix l Q z * P
  let f := fun z : SectionSpace l => WithLp.toLp 2 (fun a : FlagEntry l => A z a.val.1 a.val.2)
  have he (z : SectionSpace l) : sectionMatrix l P (f z) = sectionMatrix l Q z := by
    have hh : (entryMat l (fun a => z a)).BlockTriangular l := by
      intro i j hij
      simp [entryMat,hij.not_ge]
    have ht : (A z).BlockTriangular l := by
      change (Pᵀ * (Q * entryMat l _ * Qᵀ) * P).BlockTriangular l
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pᵀ Q]
      exact (section_block_triangular l hp hs).mul (hh.mul (section_block_triangular l hq hs.symm))
    have ha : entryMat l (fun a => f z a) = A z := by
      ext i j
      rcases le_or_gt (l i) (l j) with h|h
      · simp [entryMat,f,h]
      · simp [entryMat,h.not_ge,ht h]
    change P * entryMat l (fun a => f z a) * Pᵀ = _
    rw [ha]
    unfold A
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hp',Matrix.one_mul,Matrix.mul_assoc,hp',Matrix.mul_one]
  let g : SectionSpace l →ₗᵢ[ℝ] SectionSpace l :=
    { toFun := f
      map_add' := by
        intro x y
        ext a
        simp [f,A,add_mul,mul_add]
      map_smul' := by
        intro c x
        ext a
        simp [f,A]
      norm_map' := by
        intro z
        change ‖f z‖ = ‖z‖
        rw [← sectionMatrix_frob l hp (f z),he,sectionMatrix_frob l hq] }
  have hg : Function.Surjective g := LinearMap.surjective_of_injective
    (f := g.toLinearMap) g.injective
  exact ⟨LinearIsometryEquiv.ofSurjective g hg,he⟩
set_option maxHeartbeats 1100000 in
theorem sectionVolume_eq (l : Fin n → Fin 2) (b : Body)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hq : Qᵀ*Q = 1) :
    sectionVolume l b (sectionSpan l Q) = volume.real (orthogonalSection l Q b 1) := by
  classical
  let h : ∃ P : Matrix (Fin n) (Fin n) ℝ, Pᵀ*P = 1 ∧ sectionSpan l P = sectionSpan l Q :=
    ⟨Q,hq,rfl⟩
  rw [sectionVolume,dif_pos h]
  obtain ⟨e,he⟩ := section_change l h.choose_spec.1 hq h.choose_spec.2.symm
  have hh : orthogonalSection l Q b 1 = e ⁻¹' orthogonalSection l h.choose b 1 := by
    ext z
    simp [orthogonalSection,he]
  rw [hh,measureReal_def,measureReal_def,e.measurePreserving.measure_preimage
    (orthogonalSection_measurable _ _ _ _).nullMeasurableSet]
end
end Matrices
end
section -- RotationSectionFull
namespace Matrices
open Submodule Filter
open scoped Topology
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1100000 in
def localRotation (u v : E) : E ≃ₗᵢ[ℝ] E :=
  (ℝ ∙ u)ᗮ.reflection.trans (ℝ ∙ ((-u)-v))ᗮ.reflection
set_option maxHeartbeats 1100000 in
theorem localRotation_apply {u v : E} (h : ‖u‖ = ‖v‖) : localRotation u v u = v := by
  have hh : ‖-u‖ = ‖v‖ := by rwa [norm_neg]
  simp only [localRotation,LinearIsometryEquiv.trans_apply,reflection_orthogonalComplement_singleton_eq_neg,
    reflection_sub hh]
end
end Matrices
namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1100000 in
abbrev RealVector (n : ℕ) := EuclideanSpace ℝ (Fin n)
set_option maxHeartbeats 1100000 in
abbrev Rotation (n : ℕ) := RealVector n ≃ₗᵢ[ℝ] RealVector n
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
def rotationMatrix (e : Rotation n) : Matrix (Fin n) (Fin n) ℝ :=
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  b.toBasis.toMatrix (b.map e).toBasis
set_option maxHeartbeats 1100000 in
theorem rotationMatrix_orthogonal (e : Rotation n) :
    (rotationMatrix e)ᵀ * rotationMatrix e = 1 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  exact (mem_orthogonalGroup_iff' _ ℝ).mp (b.toMatrix_orthonormalBasis_mem_orthogonal (b.map e))
set_option maxHeartbeats 1100000 in
theorem rotationMatrix_apply (e : Rotation n) (i j : Fin n) :
    rotationMatrix e i j = e (EuclideanSpace.basisFun (Fin n) ℝ j) i := by
  simp [rotationMatrix,Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply]
set_option maxHeartbeats 1100000 in
theorem sectionSpan_rotation (l : Fin n → Fin 2) (e : Rotation n) :
    sectionSpan l (rotationMatrix e) = span ℝ ((fun i => e (EuclideanSpace.basisFun (Fin n) ℝ i)) ''
      {i | l i = 0}) := by
  unfold sectionSpan
  have he (i) : WithLp.toLp 2 ((rotationMatrix e).col i) = e (EuclideanSpace.basisFun (Fin n) ℝ i) := by
    ext j; exact rotationMatrix_apply _ _ _
  simp only [he]
end
end Matrices
namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real Filter
open scoped Topology
noncomputable section
variable {n : ℕ}
end
end Matrices
namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real Filter NormedSpace
open scoped Topology
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ}
end
end Matrices
end
section -- BinaryHarmonic
namespace Matrices
open Real MeasureTheory Set Submodule Module Metric Filter
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1100000 in
theorem binary_kernel_integrable (n : ℕ) {a X : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => (n:ℝ) / t^(n+1)) (Icc a X) := by
  apply ContinuousOn.integrableOn_Icc
  exact continuousOn_const.div (continuousOn_id.pow _) fun t ht => (pow_pos (ha.trans_le ht.1) _).ne'
set_option maxHeartbeats 1100000 in
theorem binary_kernel_integral {n : ℕ} (hn : 0 < n) {a X : ℝ} (ha : 0 < a) (hx : a ≤ X) :
    (∫ t in Icc a X, (n:ℝ) / t^(n+1)) = 1/a^n - 1/X^n := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hx,
    show (1:ℝ)/a^n - 1/X^n = -(1/X^n) - -(1/a^n) by ring]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr (binary_kernel_integrable n ha))
  intro t ht
  rw [uIcc_of_le hx] at ht
  have hp := ha.trans_le ht.1
  have hh := ((hasDerivAt_pow n t).inv (pow_pos hp _).ne').neg
  convert hh using 1
  · funext y; simp
  · field_simp
    rw [← pow_add,← pow_mul]
    congr 2
    omega
variable {n : ℕ}
end
end Matrices
namespace Matrices
open Real MeasureTheory Set Submodule Module Metric Filter
open scoped ENNReal Topology
noncomputable section
end
end Matrices
end
section -- PlaneSectionLimit
namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real Filter
open scoped ENNReal Topology
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem sectionVolume_nonneg (l : Fin n → Fin 2) (b : Body)
    (W : Submodule ℝ (RealVector n)) : 0 ≤ sectionVolume l b W := by
  unfold sectionVolume
  split
  · exact measureReal_nonneg
  · exact le_rfl
set_option maxHeartbeats 1100000 in
theorem sectionVolume_bound (l : Fin n → Fin 2) (b : Body)
    (W : Submodule ℝ (RealVector n)) :
    |sectionVolume l b W| ≤ volume.real (closedBall (0 : SectionSpace l) (n+1:ℝ)) := by
  rw [abs_of_nonneg (sectionVolume_nonneg _ _ _),sectionVolume]
  split
  · rename_i h
    apply measureReal_mono _ isBounded_closedBall.measure_lt_top.ne
    simpa only [mul_one] using orthogonalSection_subset_ball l h.choose_spec.1 b zero_le_one
  · exact measureReal_nonneg
end
end Matrices
end
section -- IntegralSectionVolume
namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem sectionSpan_mul_le (l : Fin n → Fin 2) (P : Matrix (Fin n) (Fin n) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hr : R.BlockTriangular l) :
    sectionSpan l (P*R) ≤ sectionSpan l P := by
  apply span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  change l j = 0 at hj
  have he : WithLp.toLp 2 ((P*R).col j) =
      ∑ i, R i j • (WithLp.toLp 2 (P.col i) : EuclideanSpace ℝ (Fin n)) := by
    ext k
    simp [Matrix.mul_apply,mul_comm]
  change WithLp.toLp 2 ((P*R).col j) ∈ sectionSpan l P
  rw [he]
  apply Submodule.sum_mem
  intro i _
  by_cases h : l i = 0
  · exact smul_mem _ _ (subset_span ⟨i,h,rfl⟩)
  · rw [hr (show l j < l i by omega),zero_smul]
    exact zero_mem _
set_option maxHeartbeats 1100000 in
theorem sectionSpan_integral (l : Fin n → Fin 2) (hl : Monotone l)
    (γ : GL (Fin n) ℤ) (W : RatSpace n)
    (hw : span ℚ ((fun j k => (γ k j : ℚ)) '' {j | l j = 0}) = W)
    {Q : Matrix (Fin n) (Fin n) ℝ}
    (h : (integralGLMap _ γ).val = Q * qrUpper (integralGLMap _ γ).val) :
    sectionSpan l Q = euclideanSpan W := by
  let G := (integralGLMap _ γ).val
  let R := qrUpper G
  have hr : R.IsUpperTriangular := fun {_ _} h => qrR_upper _ h
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr (abs_ne_zero.mp ((integral_qr_det γ) ▸ one_ne_zero))
  let : Invertible R := (R.isUnit_iff_isUnit_det.mpr hu).invertible
  have hs : R⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hr
  have he : sectionSpan l G = euclideanSpan W := by
    rw [← integralColumns_prefix γ _ _ hw]
    simp only [sectionSpan,G,show ⇑(integralColumns γ) = _ from funext (integralColumns_apply γ)]
  rw [← he]
  change G = Q * R at h
  apply le_antisymm
  · have hh : Q = G*R⁻¹ := by rw [h,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.mul_one]
    rw [hh]
    exact sectionSpan_mul_le l G (fun {_ _} h => hs (hl.reflect_lt h))
  · rw [h]
    exact sectionSpan_mul_le l Q (fun {_ _} h => hr (hl.reflect_lt h))
set_option maxHeartbeats 1100000 in
theorem sectionMatrix_integral (l : Fin n → Fin 2) (hl : Monotone l) (γ : GL (Fin n) ℤ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hq : Qᵀ * Q = 1)
    (h : (integralGLMap _ γ).val = Q * qrUpper (integralGLMap _ γ).val)
    (e : SectionSpace l ≃L[ℝ] SectionSpace l)
    (he : e.toLinearMap = (flagEntryTransport l (qrUpper (integralGLMap _ γ).val)
      (qrUpper (integralGLMap _ γ).val)⁻¹).toEuclideanLin) (z : FlagEntry l → ℤ) :
    sectionMatrix l Q (e (intPoint z)) = (flagIntMatrix l γ z).map (Int.castRingHom ℝ) := by
  let G := (integralGLMap _ γ).val
  let R := qrUpper G
  have hr : R.IsUpperTriangular := fun {_ _} h => qrR_upper _ h
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr (abs_ne_zero.mp ((integral_qr_det γ) ▸ one_ne_zero))
  let : Invertible R := (R.isUnit_iff_isUnit_det.mpr hu).invertible
  have hs : R⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hr
  have hγ := congrArg (fun u : GL (Fin n) ℝ => u.val) ((integralGLMap n).map_inv γ)
  change ((γ⁻¹).val.map (Int.castRingHom ℝ)) = ((integralGLMap n γ)⁻¹).val at hγ
  have hh : (entryMat l z).map (Int.castRingHom ℝ) = entryMat l (fun a => (z a : ℝ)) := by
    ext i j
    by_cases h : l i ≤ l j <;> simp [entryMat,h]
  rw [flagIntMatrix,Matrix.map_mul,Matrix.map_mul,hγ,hh,
    ← Matrix.inv_eq_left_inv (Units.inv_mul (integralGLMap n γ))]
  change sectionMatrix l Q (e.toLinearMap (intPoint z)) = G * _ * G⁻¹
  rw [he]
  change Q * entryMat l (flagEntryTransport l R R⁻¹ *ᵥ fun a => (z a:ℝ)) * Qᵀ = _
  rw [entryMat_transport l hl hr hs]
  change G = Q * R at h
  have hi : G⁻¹ = R⁻¹ * Qᵀ := by
    apply Matrix.inv_eq_left_inv
    rw [h,Matrix.mul_assoc,← Matrix.mul_assoc Qᵀ,hq,Matrix.one_mul,Matrix.nonsing_inv_mul _ hu]
  rw [hi,h]
  simp only [Matrix.mul_assoc]
end
end Matrices
namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real
open scoped Pointwise
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem orthogonalSection_convex (l : Fin n → Fin 2) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hq : Qᵀ*Q = 1) (b : Body) :
    Convex ℝ (orthogonalSection l Q b 1) := by
  cases b with
  | ball => rw [orthogonalSection_ball l hq]; exact convex_closedBall _ _
  | box =>
    intro x hx y hy a b ha hb hab i j
    rw [map_add,map_smul,map_smul,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
      smul_eq_mul,smul_eq_mul]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    have h₁ := mul_le_mul_of_nonneg_left (hx i j) ha
    have h₂ := mul_le_mul_of_nonneg_left (hy i j) hb
    linarith
set_option maxHeartbeats 1100000 in
theorem orthogonalSection_smul (l : Fin n → Fin 2) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hq : Qᵀ*Q = 1) (b : Body) {T : ℝ} (ht : 0 < T) :
    T • orthogonalSection l Q b 1 = orthogonalSection l Q b T := by
  cases b with
  | ball =>
    rw [orthogonalSection_ball l hq,orthogonalSection_ball l hq,
      _root_.smul_closedBall _ _ zero_le_one,smul_zero,Real.norm_eq_abs,abs_of_pos ht,mul_one]
  | box =>
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩ i j
      rw [map_smul,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ht]
      exact mul_le_of_le_one_right ht.le (hy i j)
    · intro hz
      refine ⟨T⁻¹ • z,?_,smul_inv_smul₀ ht.ne' z⟩
      intro i j
      rw [map_smul,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr ht),
        inv_mul_le_iff₀ ht,mul_one]
      exact hz i j
set_option maxHeartbeats 1100000 in
theorem cosetRegion_section (l : Fin n → Fin 2) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hq : Qᵀ*Q = 1) (b : Body)
    (L : Submodule ℤ (SectionSpace l)) [DiscreteTopology L] [IsZLattice ℝ L]
    (x : SectionSpace l) {q T : ℝ} (h : 0 < q) (ht : 0 < T) (hr : q * latticeCellRadius L ≤ T) :
    let d := Fintype.card (FlagEntry l)
    (T-q*latticeCellRadius L)^d * sectionVolume l b (sectionSpan l Q) ≤
      (cosetRegion L x q (orthogonalSection l Q b T)).ncard * (q^d * ZLattice.covolume L) ∧
    (cosetRegion L x q (orthogonalSection l Q b T)).ncard * (q^d * ZLattice.covolume L) ≤
      (T+q*latticeCellRadius L)^d * sectionVolume l b (sectionSpan l Q) := by
  have hh := cosetRegion_convex L x volume
    (isBounded_closedBall.subset (orthogonalSection_subset_ball l hq b zero_le_one))
    (orthogonalSection_convex l hq b) (ball_subset_orthogonalSection l hq b 1) h hr
  rw [orthogonalSection_smul l hq b ht,finrank_euclideanSpace] at hh
  rw [sectionVolume_eq _ _ hq]
  exact hh
end
end Matrices
end
section -- PrimitiveVector
namespace Matrices
open Submodule Matrix
set_option maxHeartbeats 1100000 in
def PrimitiveVector {n : ℕ} (v : Fin n → ℤ) : Prop :=
  ∃ w : Fin n → ℤ, ∑ i,w i*v i = 1
set_option maxHeartbeats 1100000 in
theorem PrimitiveVector.ne_zero {n : ℕ} {v : Fin n → ℤ} (h : PrimitiveVector v) : v ≠ 0 := by
  obtain ⟨w,hw⟩ := h
  intro hv
  simp [hv] at hw
set_option maxHeartbeats 1100000 in
theorem PrimitiveVector.integral_multiple {n : ℕ} {v : Fin n → ℤ}
    (h : PrimitiveVector v) (z : Fin n → ℤ) {q : ℚ}
    (hq : q • castRatVec (Fin n) v = castRatVec (Fin n) z) :
    ∃ m : ℤ,q=(m:ℚ) ∧ z=m • v := by
  obtain ⟨w,hw⟩ := h
  let m := ∑ i,w i*z i
  have hwq : (∑ i,(w i:ℚ)*(v i:ℚ)) = 1 := by exact_mod_cast hw
  have hqi (i) : q*(v i:ℚ) = (z i:ℚ) := congrFun hq i
  have he : q = (m:ℚ) := by
    calc
      q = q*(∑ i,(w i:ℚ)*(v i:ℚ)) := by rw [hwq,mul_one]
      _ = ∑ i,(w i:ℚ)*(q*(v i:ℚ)) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = ∑ i,(w i:ℚ)*(z i:ℚ) := by simp_rw [hqi]
      _ = (m:ℚ) := by dsimp [m]; push_cast; rfl
  refine ⟨m,he,?_⟩
  funext i
  apply Int.cast_injective (α := ℚ)
  change (z i:ℚ) = ((m*v i:ℤ):ℚ)
  rw [Int.cast_mul,← he]
  exact (hqi i).symm
set_option maxHeartbeats 1100000 in
theorem PrimitiveVector.section_span {n : ℕ} {v : Fin n → ℤ} (h : PrimitiveVector v) :
    rationalSection (span ℚ ({castRatVec (Fin n) v} : Set (Fin n → ℚ))) =
      span ℤ ({v} : Set (Fin n → ℤ)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨q,hq⟩ := mem_span_singleton.mp hz
    obtain ⟨m,_,hm⟩ := h.integral_multiple z hq
    exact mem_span_singleton.mpr ⟨m,hm.symm⟩
  · intro hz
    obtain ⟨m,rfl⟩ := mem_span_singleton.mp hz
    refine mem_span_singleton.mpr ⟨(m:ℚ),?_⟩
    ext i
    change (m:ℚ)*(v i:ℚ) = (((m • v) i:ℤ):ℚ)
    simp only [Pi.smul_apply,zsmul_eq_mul,Int.cast_mul]
    norm_cast
end Matrices
end
section -- IntegerHyperplane
namespace Matrices
open Submodule Module Matrix
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
def integerDot (v : Fin n → ℤ) : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
  dotProductBilin ℚ ℚ (castRatVec (Fin n) v)
set_option maxHeartbeats 1100000 in
def integerHyperplane (v : Fin n → ℤ) := LinearMap.ker (integerDot v)
set_option maxHeartbeats 1100000 in
@[simp] theorem mem_integerHyperplane {v : Fin n → ℤ} {x : Fin n → ℚ} :
    x ∈ integerHyperplane v ↔ ∑ i,(v i:ℚ)*x i=0 := Iff.rfl
set_option maxHeartbeats 1100000 in
def orthogonalLastMinimum (v : Fin n → ℤ) :=
  successive (euclideanSection (integerHyperplane v)) (n-2)
set_option maxHeartbeats 1100000 in
theorem PrimitiveVector.dot_surjective {v : Fin n → ℤ} (h : PrimitiveVector v) :
    Function.Surjective (integerDot v) := by
  obtain ⟨w,hw⟩ := h
  have hw' : ∑ i,v i*w i=1 := by simpa only [mul_comm] using hw
  have hd : integerDot v (castRatVec (Fin n) w)=1 := by
    change (∑ i,(v i:ℚ)*(w i:ℚ))=1
    exact_mod_cast hw'
  intro q
  refine ⟨q • castRatVec (Fin n) w,?_⟩
  rw [map_smul,hd,smul_eq_mul,mul_one]
set_option maxHeartbeats 1100000 in
theorem PrimitiveVector.hyperplane_finrank {v : Fin n → ℤ} (h : PrimitiveVector v) :
    finrank ℚ (integerHyperplane v) = n-1 := by
  have hr : LinearMap.range (integerDot v)=⊤ := LinearMap.range_eq_top.mpr h.dot_surjective
  have he := (integerDot v).finrank_range_add_finrank_ker
  rw [hr,finrank_top] at he
  simp only [finrank_self,finrank_pi,Fintype.card_fin] at he
  change 1 + finrank ℚ (integerHyperplane v)=n at he
  omega
end
end Matrices
end
section -- LineCovolume
namespace Matrices
open Submodule Module MeasureTheory
set_option maxHeartbeats 1100000 in
theorem line_covolume {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : E) (hv : v ≠ 0) (hd : finrank ℝ E = 1) :
    ZLattice.covolume (span ℤ ({v} : Set E)) = ‖v‖ := by
  have h : ReducedFrame (fun _ : Fin 1 => v) (fun _ : Fin 1 => v)
      (fun (_ : Fin 1) (_ : Fin 1) => (1:ℝ)) := by
    constructor
    · exact fun _ => hv
    · intro i j hij
      exact (hij (Subsingleton.elim _ _)).elim
    · exact fun _ => rfl
    · intro i j hij
      exact ((not_lt_of_ge (le_of_eq (Subsingleton.elim _ _))) hij).elim
    · intro i j hij
      exact ((not_lt_of_ge (le_of_eq (Subsingleton.elim _ _))) hij).elim
    · intro j
      simp
    · intro i j hij
      have hi := i.isLt
      have hj := j.isLt
      omega
  have hi : LinearIndependent ℝ (fun _ : Fin 1 => v) := linearIndependent_unique_iff.mpr hv
  have hs : Set.range (fun _ : Fin 1 => v) = {v} := Set.range_const
  have hc := h.covolume_eq hi hd (by rw [hs])
  simpa using hc
end Matrices
end
section -- PrimitiveLineHeight
namespace Matrices
open Submodule Module MeasureTheory
noncomputable section
variable {n : ℕ} {v : Fin n → ℤ}
set_option maxHeartbeats 1100000 in
def integerLine (v : Fin n → ℤ) := span ℚ ({castRatVec (Fin n) v} : Set (Fin n → ℚ))
set_option maxHeartbeats 1100000 in
theorem PrimitiveVector.line_mem (_h : PrimitiveVector v) : euclideanIntVector v ∈ euclideanSpan (integerLine v) := by
  change euclideanCoordinates n (euclideanIntVector v) ∈ realSpan (integerLine v)
  rw [euclideanIntVector,ContinuousLinearEquiv.apply_symm_apply]
  apply (rationalToReal_mem_realSpan _).mpr
  exact mem_span_singleton_self _
set_option maxHeartbeats 1100000 in
def primitiveLineVector (h : PrimitiveVector v) : euclideanSpan (integerLine v) :=
  ⟨euclideanIntVector v,h.line_mem⟩
set_option maxHeartbeats 1100000 in
theorem PrimitiveVector.line_section (h : PrimitiveVector v) :
    euclideanSection (integerLine v) = span ℤ ({primitiveLineVector h} : Set (euclideanSpan (integerLine v))) := by
  ext y
  constructor
  · intro hy
    have hy' : euclideanCoordinates n y.val ∈ realIntegerLattice n := hy
    obtain ⟨z,hz⟩ := mem_realIntegerLattice.mp hy'
    have hp : castRatVec (Fin n) z ∈ integerLine v := by
      apply (rationalToReal_mem_realSpan _).mp
      change castRealVec n z ∈ realSpan (integerLine v)
      rw [hz]
      exact y.property
    obtain ⟨q,hq⟩ := mem_span_singleton.mp hp
    obtain ⟨m,_,hm⟩ := h.integral_multiple z hq
    apply mem_span_singleton.mpr
    refine ⟨m,?_⟩
    apply Subtype.ext
    apply (euclideanCoordinates n).injective
    change euclideanCoordinates n (m • euclideanIntVector v) = euclideanCoordinates n y.val
    rw [show euclideanCoordinates n (m • euclideanIntVector v) =
      m • euclideanCoordinates n (euclideanIntVector v) from
      ((euclideanCoordinates n).toLinearMap.restrictScalars ℤ).map_smul m _,
      euclideanIntVector,ContinuousLinearEquiv.apply_symm_apply,← hz,hm,map_smul]
  · intro hy
    obtain ⟨m,rfl⟩ := mem_span_singleton.mp hy
    apply (euclideanSection (integerLine v)).smul_mem
    change euclideanCoordinates n (euclideanIntVector v) ∈ realIntegerLattice n
    rw [euclideanIntVector,ContinuousLinearEquiv.apply_symm_apply]
    exact mem_realIntegerLattice.mpr ⟨v,rfl⟩
set_option maxHeartbeats 1100000 in
theorem PrimitiveVector.line_height (h : PrimitiveVector v) :
    rationalHeight (integerLine v) = ‖euclideanIntVector v‖ := by
  have hv : castRatVec (Fin n) v ≠ 0 := by
    intro he
    apply h.ne_zero
    apply castRatVec_injective
    simpa using he
  have hd : finrank ℝ (euclideanSpan (integerLine v)) = 1 :=
    (euclideanSpan_finrank _).trans (finrank_span_singleton hv)
  have he : primitiveLineVector h ≠ 0 := by
    intro he
    apply h.ne_zero
    funext i
    have he' := congrArg (fun x : euclideanSpan (integerLine v) => euclideanCoordinates n x.val i) he
    have hi : (v i:ℝ)=0 := by simpa [primitiveLineVector,euclideanIntVector] using he'
    exact Int.cast_eq_zero.mp hi
  unfold rationalHeight
  rw [h.line_section,line_covolume _ he hd]
  rfl
end
end Matrices
end
section -- IntegerOrthogonal
namespace Matrices
open Submodule Module Matrix
noncomputable section
variable {n : ℕ} {v : Fin n → ℤ}
set_option maxHeartbeats 1100000 in
theorem euclideanIntVector_apply (z : Fin n → ℤ) (i : Fin n) :
    euclideanIntVector z i = (z i : ℝ) := by
  change ((z i : ℚ):ℝ) = (z i:ℝ)
  simp
set_option maxHeartbeats 1100000 in
theorem inner_integer_vector (v : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (euclideanIntVector v) x = ∑ i,(v i:ℝ)*x i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ i,x i * star (euclideanIntVector v i)) = _
  simp only [star_trivial,euclideanIntVector_apply,mul_comm]
set_option maxHeartbeats 1100000 in
theorem PrimitiveVector.real_hyperplane (h : PrimitiveVector v) :
    euclideanSpan (integerHyperplane v) = (span ℝ ({euclideanIntVector v} : Set _))ᗮ := by
  let ψ : (Fin n → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ (castRealVec n v)
  have hs : realSpan (integerHyperplane v) ≤ LinearMap.ker ψ := by
    apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    change (∑ i,(((v i:ℚ):ℝ))*(x.val i:ℝ)) = 0
    exact_mod_cast x.property
  have hp : euclideanSpan (integerHyperplane v) ≤ (span ℝ ({euclideanIntVector v} : Set _))ᗮ := by
    intro x hx
    apply mem_orthogonal_singleton_iff_inner_right.mpr
    rw [inner_integer_vector]
    have he := hs hx
    change (∑ i,(((v i:ℚ):ℝ))*x i) = 0 at he
    simpa only [Rat.cast_intCast] using he
  have hv : euclideanIntVector v ≠ 0 := by
    intro he
    apply h.ne_zero
    funext i
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) he
    rw [euclideanIntVector_apply] at hi
    have hi' : (v i:ℝ)=0 := by simpa using hi
    exact Int.cast_eq_zero.mp hi'
  have hd : finrank ℝ (euclideanSpan (integerHyperplane v)) = n-1 :=
    (euclideanSpan_finrank _).trans h.hyperplane_finrank
  have ho := (span ℝ ({euclideanIntVector v} : Set _)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hv] at ho
  simp only [finrank_euclideanSpace_fin] at ho
  apply eq_of_le_of_finrank_le hp
  rw [hd]
  omega
end
end Matrices
end
section -- PrimitiveNormalize
namespace Matrices
open Submodule
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem PrimitiveVector.neg {v : Fin n → ℤ} (h : PrimitiveVector v) : PrimitiveVector (-v) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨-w,?_⟩
  simpa only [Pi.neg_apply,neg_mul_neg] using hw
set_option maxHeartbeats 1100000 in
theorem primitive_normalize (v : Fin n → ℤ) (hv : v ≠ 0) :
    ∃ (d : ℕ) (u : Fin n → ℤ), 0 < d ∧ PrimitiveVector u ∧ v=(d:ℤ) • u := by
  classical
  let I : Ideal ℤ := Ideal.span (Set.range v)
  let g := Submodule.IsPrincipal.generator I
  have hg : g ≠ 0 := by
    intro he
    have hb : I=⊥ := (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero I).mpr he
    apply hv
    funext i
    have hi : v i ∈ I := Ideal.subset_span (Set.mem_range_self i)
    change v i=0
    simpa only [hb,Ideal.mem_bot] using hi
  have hdiv (i : Fin n) : g ∣ v i :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp (Ideal.subset_span (Set.mem_range_self i))
  choose u hu using hdiv
  have hm : g ∈ span ℤ (Set.range v) := Submodule.IsPrincipal.generator_mem I
  obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hm
  have hs : g*(∑ i,w i*u i)=g := by
    calc
      _ = ∑ i,w i*v i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hu i]
        ring
      _ = g := by simpa only [smul_eq_mul] using hw
  have hp : PrimitiveVector u := ⟨w,mul_left_cancel₀ hg (by simpa using hs)⟩
  by_cases hpos : 0 < g
  · refine ⟨g.toNat,u,(by omega),hp,?_⟩
    ext i
    rw [Int.toNat_of_nonneg hpos.le]
    exact hu i
  · have hneg : 0 < -g := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hpos) hg)
    refine ⟨(-g).toNat,-u,(by omega),hp.neg,?_⟩
    ext i
    rw [Int.toNat_of_nonneg hneg.le]
    change v i=(-g)*(-u i)
    rw [neg_mul_neg]
    exact hu i
end Matrices
end
section -- LineVectors
namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem intVector_injective : Function.Injective (euclideanIntVector (n := n)) := by
  intro u v h
  funext i
  exact Int.cast_injective (α := ℝ) (by rw [← euclideanIntVector_apply,← euclideanIntVector_apply,h])
set_option maxHeartbeats 1100000 in
theorem intVector_ne {v : Fin n → ℤ} (h : v ≠ 0) : euclideanIntVector v ≠ 0 := by
  intro he
  exact h (intVector_injective (he.trans (by ext; simp [euclideanIntVector_apply])))
set_option maxHeartbeats 1100000 in
theorem intVector_mem (v : Fin n → ℤ) : euclideanIntVector v ∈ euclideanIntegerLattice n := by
  change euclideanCoordinates n (euclideanIntVector v) ∈ realIntegerLattice n
  rw [euclideanIntVector,ContinuousLinearEquiv.apply_symm_apply]
  exact mem_realIntegerLattice.mpr ⟨v,rfl⟩
set_option maxHeartbeats 1100000 in
theorem intVector_smul (v : Fin n → ℤ) (d : ℕ) :
    euclideanIntVector ((d:ℤ) • v) = (d:ℝ) • euclideanIntVector v := by
  ext i
  simp [euclideanIntVector_apply]
set_option maxHeartbeats 1100000 in
theorem intVectors_finite (n : ℕ) (X : ℝ) :
    {v : Fin n → ℤ | v ≠ 0 ∧ ‖euclideanIntVector v‖ ≤ X}.Finite := by
  let L := euclideanIntegerLattice n
  have hf : (closedBall 0 X ∩ (L : Set (EuclideanSpace ℝ (Fin n)))).Finite := by
    change ((_ : Set (EuclideanSpace ℝ (Fin n))) ∩ L.toAddSubgroup).Finite
    have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  exact (hf.preimage intVector_injective.injOn).subset fun v hv =>
    ⟨by simpa using hv.2,intVector_mem v⟩
set_option maxHeartbeats 1100000 in
def nonzeroVectors (n : ℕ) (X : ℝ) := (intVectors_finite n X).toFinset
set_option maxHeartbeats 1100000 in
@[simp] theorem mem_nonzeroVectors {X : ℝ} {v : Fin n → ℤ} :
    v ∈ nonzeroVectors n X ↔ v ≠ 0 ∧ ‖euclideanIntVector v‖ ≤ X := Set.Finite.mem_toFinset _
set_option maxHeartbeats 1100000 in
open scoped Classical in
def primitiveVectors (n : ℕ) (X : ℝ) := (nonzeroVectors n X).filter PrimitiveVector
set_option maxHeartbeats 1100000 in
@[simp] theorem mem_primitiveVectors {X : ℝ} {v : Fin n → ℤ} :
    v ∈ primitiveVectors n X ↔ PrimitiveVector v ∧ ‖euclideanIntVector v‖ ≤ X := by
  classical
  rw [primitiveVectors,Finset.mem_filter,mem_nonzeroVectors]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.ne_zero,h.2⟩,h.1⟩⟩
end
end Matrices
end
section -- LineVolume
namespace Matrices
open Matrix Submodule
noncomputable section
set_option maxHeartbeats 1100000 in
def lineLevel (n : ℕ) (i : Fin n) : Fin 2 := if i.val = 0 then 0 else 1
set_option maxHeartbeats 1100000 in
def lineVolume {n : ℕ} (b : Body) (v : Fin n → ℤ) :=
  sectionVolume (lineLevel n) b (euclideanSpan (integerLine v))
set_option maxHeartbeats 1100000 in
theorem lineLevel_zero {n : ℕ} (hn : 0 < n) :
    {j | lineLevel n j = 0} = ({⟨0,hn⟩} : Set (Fin n)) := by
  ext i
  simp [lineLevel,Fin.ext_iff]
end
end Matrices
end
section -- LineAsymptotic
namespace Matrices
open Submodule Filter NormedSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1100000 in
theorem normalize_distance {x y : E} (hy : y ≠ 0) :
    ‖x‖ * ‖normalize x - normalize y‖ ≤ 2 * ‖x-y‖ := by
  rw [← Real.norm_of_nonneg (norm_nonneg x),← norm_smul,smul_sub,norm_smul_normalize]
  have h := dist_triangle x y (‖x‖ • normalize y)
  simp only [dist_eq_norm] at h
  have he : y - ‖x‖ • normalize y = (‖y‖ - ‖x‖) • normalize y := by
    rw [sub_smul,norm_smul_normalize]
  rw [he,norm_smul,Real.norm_eq_abs,norm_normalize hy,mul_one] at h
  linarith [abs_norm_sub_norm_le y x,norm_sub_rev x y]
set_option maxHeartbeats 1100000 in
private theorem reflection_distance {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (x : E) :
    ‖(ℝ ∙ u)ᗮ.reflection x - (ℝ ∙ v)ᗮ.reflection x‖ ≤ 4 * ‖u-v‖ * ‖x‖ := by
  have hh : ‖(inner ℝ u x) • u - (inner ℝ v x) • v‖ ≤ 2 * ‖u-v‖ * ‖x‖ := by
    rw [show (inner ℝ u x) • u - (inner ℝ v x) • v =
        (inner ℝ (u-v) x) • u + (inner ℝ v x) • (u-v) by rw [inner_sub_left]; module]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,hu,mul_one]
    have h := norm_inner_le_norm (𝕜 := ℝ) v x
    rw [hv,one_mul] at h
    nlinarith [norm_inner_le_norm (𝕜 := ℝ) (u-v) x,norm_nonneg (u-v)]
  simp only [reflection_orthogonal_apply,reflection_singleton_apply,hu,hv,RCLike.ofReal_one,one_pow,div_one,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
  rw [show -((2:ℝ) • (inner ℝ u x • u) - x) - -((2:ℝ) • (inner ℝ v x • v) - x) =
    (-2:ℝ) • (inner ℝ u x • u - inner ℝ v x • v) by module,norm_smul]
  norm_num
  linarith
set_option maxHeartbeats 1100000 in
theorem localRotation_distance {u v : E} (hu : ‖u‖ = 1) (_hv : ‖v‖ = 1) (x : E) :
    ‖localRotation u v x - x‖ ≤ 4 * ‖u-v‖ * ‖x‖ := by
  by_cases h : u+v = 0
  · have he : v = -u := by rw [eq_neg_iff_add_eq_zero,add_comm,h]
    rw [he,sub_neg_eq_add,← two_smul ℝ u,norm_smul,hu]
    norm_num
    have hh := norm_sub_le (localRotation u (-u) x) x
    rw [LinearIsometryEquiv.norm_map] at hh
    linarith [norm_nonneg x]
  have ho : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hv' : (2:ℝ) • u ≠ 0 := smul_ne_zero (by norm_num) ho
  have hu' := normalize_distance (x := (2:ℝ) • u) h
  rw [norm_smul,hu,normalize_smul_of_pos (by norm_num : (0:ℝ)<2),
    normalize_eq_self_of_norm_eq_one hu,show (2:ℝ) • u - (u+v) = u-v by module] at hu'
  norm_num at hu'
  let y := (ℝ ∙ u)ᗮ.reflection x
  have hh := reflection_distance (norm_normalize h) hu y
  have hcong (P Q : Submodule ℝ E) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] (he : P = Q) : P.reflection = Q.reflection := by subst Q; rfl
  rw [hcong _ (ℝ ∙ (-u-v))ᗮ (congrArg Submodule.orthogonal (show (ℝ ∙ normalize (u+v)) = ℝ ∙ (-u-v) by
    rw [NormedSpace.normalize,span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr h))),
      show -u-v = (-1:ℝ) • (u+v) by module,span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num : (-1:ℝ) ≠ 0))])),
    norm_sub_rev _ u,show ‖y‖ = ‖x‖ from LinearIsometryEquiv.norm_map _ x,
    show (ℝ ∙ u)ᗮ.reflection y = x from reflection_reflection _ x] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))
end
end Matrices
namespace Matrices
open Matrix Submodule Metric MeasureTheory Real
open scoped Pointwise
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem pow_increment (d : ℕ) {x y M : ℝ} (hy : 0 ≤ y) (hx : y ≤ x)
    (hm : x ≤ M) (ho : 1 ≤ M) : x^d - y^d ≤ d * M^d * (x-y) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := mul_le_mul_of_nonneg_right ih (hy.trans hx)
    have h' := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ d * M^d * (x-y) by have := sub_nonneg.mpr hx; positivity)
    have h'' := mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hy (hx.trans hm) d).trans
      (pow_le_pow_right₀ ho (Nat.le_succ d))) (sub_nonneg.mpr hx)
    rw [pow_succ] at h''
    rw [Nat.cast_succ,pow_succ,pow_succ,pow_succ]
    linarith
set_option maxHeartbeats 1100000 in
private theorem angular_entries (e : Rotation n) (i j : Fin n) : |rotationMatrix e i j| ≤ 1 := by
  let d := EuclideanSpace.basisFun (Fin n) ℝ
  rw [rotationMatrix_apply]
  simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (e (d j)) i).trans
    ((e.norm_map (d j)).trans (d.orthonormal.1 j)).le
set_option maxHeartbeats 1100000 in
private theorem angular_change (l : Fin n → Fin 2) (e : Rotation n) {u v : RealVector n}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (z : SectionSpace l) (i j : Fin n) :
    |sectionMatrix l (rotationMatrix (e.trans (localRotation u v))) z i j -
      sectionMatrix l (rotationMatrix e) z i j| ≤ (n:ℝ)^2 * (8 * ‖u-v‖ * ‖z‖) := by
  let d := EuclideanSpace.basisFun (Fin n) ℝ
  let f := e.trans (localRotation u v)
  let A := entryMat l (fun a => z a)
  have he (a b : Fin n) : |rotationMatrix f a b - rotationMatrix e a b| ≤ 4 * ‖u-v‖ := by
    have hh := localRotation_distance hu hv (e (d b))
    rw [e.norm_map,d.orthonormal.1,mul_one] at hh
    rw [rotationMatrix_apply,rotationMatrix_apply]
    have h' := PiLp.norm_apply_le (f (d b) - e (d b)) a
    rw [Real.norm_eq_abs] at h'
    exact h'.trans hh
  have ha (a b : Fin n) : |A a b| ≤ ‖z‖ := (frob_entry A a b).trans_eq (entryMat_norm l (fun a => z a))
  change |(rotationMatrix f * A * (rotationMatrix f)ᵀ) i j -
    (rotationMatrix e * A * (rotationMatrix e)ᵀ) i j| ≤ _
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,← Finset.sum_sub_distrib]
  have hall (a b : Fin n) :
      |rotationMatrix f i b * A b a * rotationMatrix f j a -
        rotationMatrix e i b * A b a * rotationMatrix e j a| ≤ 8 * ‖u-v‖ * ‖z‖ := by
    rw [show rotationMatrix f i b * A b a * rotationMatrix f j a -
        rotationMatrix e i b * A b a * rotationMatrix e j a =
        (rotationMatrix f i b - rotationMatrix e i b) * A b a * rotationMatrix f j a +
        rotationMatrix e i b * A b a * (rotationMatrix f j a - rotationMatrix e j a) by ring]
    apply (abs_add_le _ _).trans
    simp only [abs_mul]
    have h₁ := mul_le_mul (mul_le_mul (he i b) (ha b a) (abs_nonneg _) (by positivity))
      (angular_entries f j a) (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul (mul_le_mul (angular_entries e i b) (ha b a) (abs_nonneg _) zero_le_one)
      (he j a) (abs_nonneg _) (by positivity)
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun b _ => hall a b)).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring
set_option maxHeartbeats 1100000 in
def angularFactor (n : ℕ) := (n:ℝ)^2 * 8 * (n+1)
set_option maxHeartbeats 1100000 in
theorem angular_section_le {l : Fin n → Fin 2} {i : Fin n} (hl : {k | l k = 0} = {i})
    (b : Body) {u v : RealVector n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    sectionVolume l b (ℝ ∙ u) ≤
      (1 + angularFactor n * ‖u-v‖) ^ Fintype.card (FlagEntry l) * sectionVolume l b (ℝ ∙ v) := by
  let d := EuclideanSpace.basisFun (Fin n) ℝ
  let e := localRotation (d i) u
  let f := e.trans (localRotation u v)
  have he : e (d i) = u := localRotation_apply ((d.orthonormal.1 i).trans hu.symm)
  have hf : f (d i) = v := by
    rw [show f (d i) = localRotation u v (e (d i)) from rfl,he,localRotation_apply (hu.trans hv.symm)]
  have hs (g : Rotation n) : sectionSpan l (rotationMatrix g) = ℝ ∙ g (d i) := by
    rw [sectionSpan_rotation,hl,Set.image_singleton]
  let T := 1 + angularFactor n * ‖u-v‖
  have ht : 1 ≤ T := by unfold T angularFactor; exact le_add_of_nonneg_right (by positivity)
  have hsub : orthogonalSection l (rotationMatrix e) b 1 ⊆ orthogonalSection l (rotationMatrix f) b T := by
    intro z hz
    cases b with
    | ball =>
      rw [orthogonalSection_ball l (rotationMatrix_orthogonal e)] at hz
      rw [orthogonalSection_ball l (rotationMatrix_orthogonal f)]
      exact closedBall_subset_closedBall ht hz
    | box =>
      have hn := orthogonalSection_subset_ball l (rotationMatrix_orthogonal e) .box zero_le_one hz
      rw [mem_closedBall,dist_zero_right,mul_one] at hn
      intro a b
      have hh := angular_change l e hu hv z a b
      have hd : |sectionMatrix l (rotationMatrix f) z a b| -
          |sectionMatrix l (rotationMatrix e) z a b| ≤ _ := (abs_sub_abs_le_abs_sub _ _).trans hh
      have ha : |sectionMatrix l (rotationMatrix e) z a b| ≤ 1 := hz a b
      unfold T angularFactor
      linarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ (n:ℝ)^2 * 8 * ‖u-v‖ by positivity)]
  have hm := measureReal_mono (μ := volume) hsub
    (isBounded_closedBall.subset (orthogonalSection_subset_ball l (rotationMatrix_orthogonal f)
      b (zero_le_one.trans ht))).measure_lt_top.ne
  rw [← orthogonalSection_smul l (rotationMatrix_orthogonal f) b (zero_lt_one.trans_le ht),
    measureReal_def,measureReal_def,Measure.addHaar_smul_of_nonneg _ (zero_le_one.trans ht),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg (zero_le_one.trans ht) _),
    finrank_euclideanSpace] at hm
  rw [← show sectionSpan l (rotationMatrix e) = ℝ ∙ u from (hs e).trans (by rw [he]),← show sectionSpan l (rotationMatrix f) = ℝ ∙ v from (hs f).trans (by rw [hf]),sectionVolume_eq _ _ (rotationMatrix_orthogonal e),
    sectionVolume_eq _ _ (rotationMatrix_orthogonal f)]
  exact hm
end
end Matrices
namespace Matrices
open Matrix Submodule Metric MeasureTheory Real NormedSpace
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem angular_lipschitz {l : Fin n → Fin 2} {i : Fin n} (hl : {k | l k = 0} = {i})
    (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : RealVector n, ‖u‖ = 1 → ‖v‖ = 1 →
      |sectionVolume l b (ℝ ∙ u) - sectionVolume l b (ℝ ∙ v)| ≤ C * ‖u-v‖ := by
  let d := Fintype.card (FlagEntry l)
  let A := angularFactor n
  let M := 1 + A * 2
  let V := volume.real (closedBall (0 : SectionSpace l) (n+1:ℝ))
  have ha : 0 ≤ A := by unfold A angularFactor; positivity
  have hm : 1 ≤ M := by unfold M; linarith
  have hp : 0 ≤ V := measureReal_nonneg
  let C := (d:ℝ)*M^d*A*V
  have hh (u v : RealVector n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
      sectionVolume l b (ℝ ∙ u) - sectionVolume l b (ℝ ∙ v) ≤ C * ‖u-v‖ := by
    have he := angular_section_le hl b hu hv
    have h₁ : 1 ≤ 1+A*‖u-v‖ := le_add_of_nonneg_right (by positivity)
    have h₂ : 1+A*‖u-v‖ ≤ M := by
      have hh := norm_sub_le u v
      rw [hu,hv,one_add_one_eq_two] at hh
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh ha)
    have h₃ := pow_increment d zero_le_one h₁ h₂ hm
    rw [one_pow,add_sub_cancel_left] at h₃
    have h₄ : sectionVolume l b (ℝ ∙ v) ≤ V := (le_abs_self _).trans (sectionVolume_bound _ _ _)
    have h₅ := mul_le_mul h₃ h₄ (sectionVolume_nonneg _ _ _) (by positivity)
    unfold C A d at *
    linarith
  refine ⟨C,by unfold C; positivity,fun u v hu hv => abs_sub_le_iff.mpr ⟨hh u v hu hv,?_⟩⟩
  rw [norm_sub_rev]
  exact hh v u hv hu
set_option maxHeartbeats 1100000 in
def coneWeight (l : Fin n → Fin 2) (b : Body) (x : RealVector n) :=
  ‖x‖ * sectionVolume l b (ℝ ∙ x)
set_option maxHeartbeats 1100000 in
theorem coneWeight_smul (l : Fin n → Fin 2) (b : Body) (x : RealVector n) {t : ℝ}
    (ht : 0 < t) : coneWeight l b (t • x) = t * coneWeight l b x := by
  rw [coneWeight,coneWeight,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_assoc,
    span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ht.ne')]
set_option maxHeartbeats 1100000 in
theorem coneWeight_lipschitz {l : Fin n → Fin 2} {i : Fin n} (hl : {k | l k = 0} = {i})
    (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |coneWeight l b x - coneWeight l b y| ≤ C * ‖x-y‖ := by
  obtain ⟨A,ha,hh⟩ := angular_lipschitz hl b
  let V := volume.real (closedBall (0 : SectionSpace l) (n+1:ℝ))
  have hp : 0 ≤ V := measureReal_nonneg
  refine ⟨2*A+V,by positivity,fun x y => ?_⟩
  have hv (x) : |sectionVolume l b (ℝ ∙ x)| ≤ V := sectionVolume_bound _ _ _
  have hz (x) : |coneWeight l b x| ≤ (2*A+V)*‖x‖ := by
    rw [coneWeight,abs_mul,abs_norm,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hv x).trans (by linarith)) (norm_nonneg x)
  by_cases hx : x = 0
  · subst x
    simpa [coneWeight] using hz y
  by_cases hy : y = 0
  · subst y
    simpa [coneWeight] using hz x
  have he := hh _ _ (norm_normalize hx) (norm_normalize hy)
  rw [NormedSpace.normalize,NormedSpace.normalize,span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hx))),
    span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hy)))] at he
  rw [show coneWeight l b x - coneWeight l b y =
    ‖x‖ * (sectionVolume l b (ℝ ∙ x) - sectionVolume l b (ℝ ∙ y)) +
    (‖x‖ - ‖y‖) * sectionVolume l b (ℝ ∙ y) by unfold coneWeight; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_norm]
  have h₁ := mul_le_mul_of_nonneg_left he (norm_nonneg x)
  have h₂ := mul_le_mul (abs_norm_sub_norm_le x y) (hv y) (abs_nonneg _) (norm_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_left (normalize_distance (x := x) hy) ha
  unfold NormedSpace.normalize at h₃
  linarith
end
end Matrices
namespace Matrices
open MeasureTheory Submodule Filter Module Real Metric
open scoped Topology ENNReal Pointwise
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 1100000 in
def radCut (w : E → ℝ) := (closedBall 0 1).indicator w
set_option maxHeartbeats 1100000 in
omit [NormedSpace ℝ E] in
theorem radCut_change {w : E → ℝ} (hz : w 0 = 0) (hn : ∀ x, 0 ≤ w x)
    {C : ℝ} (hc : 0 ≤ C) (hw : ∀ x y, |w x - w y| ≤ C * ‖x-y‖)
    {δ : ℝ} (hd : 0 ≤ δ) {x y : E} (h : dist y x ≤ δ) :
    |radCut w y - radCut w x| ≤
      (closedBall 0 (1+δ)).indicator (fun _ => C*(1+δ)) x -
      (closedBall 0 (max 0 (1-δ))).indicator (fun _ => C) x := by
  have hb (z : E) : w z ≤ C * ‖z‖ := by
    have hh := hw z 0
    rwa [hz,sub_zero,sub_zero,abs_of_nonneg (hn z)] at hh
  have hu (z) : 0 ≤ radCut w z ∧ radCut w z ≤ C := by
    unfold radCut
    by_cases hm : z ∈ closedBall (0:E) 1
    · rw [Set.indicator_of_mem hm]
      exact ⟨hn z,(hb z).trans (mul_le_of_le_one_right hc (by simpa using hm))⟩
    rw [Set.indicator_of_notMem hm]
    exact ⟨le_rfl,hc⟩
  have hxy := abs_le.mp ((abs_norm_sub_norm_le y x).trans (dist_eq_norm y x ▸ h))
  by_cases hi : x ∈ closedBall (0:E) (max 0 (1-δ))
  · have hx : ‖x‖ ≤ max 0 (1-δ) := by simpa using hi
    have hx' : x ∈ closedBall (0:E) 1 := by simpa using hx.trans (max_le zero_le_one (by linarith))
    rw [Set.indicator_of_mem hi,Set.indicator_of_mem (closedBall_subset_closedBall
      (show 1 ≤ 1+δ by linarith) hx')]
    by_cases hy : y ∈ closedBall (0:E) 1
    · rw [radCut,Set.indicator_of_mem hy,Set.indicator_of_mem hx']
      exact (hw y x).trans ((mul_le_mul_of_nonneg_left ((dist_eq_norm y x).symm.trans_le h) hc).trans_eq (by ring))
    have hh : 1 < ‖y‖ := by simpa using hy
    have hx0 : x = 0 := norm_le_zero_iff.mp (by rcases le_max_iff.mp hx with h|h <;> linarith)
    rw [radCut,Set.indicator_of_notMem hy,Set.indicator_of_mem hx',hx0,hz,sub_zero,abs_zero]
    nlinarith
  rw [Set.indicator_of_notMem hi,sub_zero]
  by_cases ho : x ∈ closedBall (0:E) (1+δ)
  · rw [Set.indicator_of_mem ho]
    exact abs_sub_le_iff.mpr ⟨by nlinarith [(hu y).2,(hu x).1],by nlinarith [(hu y).1,(hu x).2]⟩
  have hx : 1+δ < ‖x‖ := by simpa using ho
  have hy : y ∉ closedBall (0:E) 1 := by simp; linarith
  have hx' : x ∉ closedBall (0:E) 1 := by simp; linarith
  rw [Set.indicator_of_notMem ho,radCut,Set.indicator_of_notMem hy,
    Set.indicator_of_notMem hx',sub_zero,abs_zero]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
set_option maxHeartbeats 1100000 in
theorem closedBall_real_scale (μ : Measure E) [μ.IsAddHaarMeasure] {R : ℝ} (hr : 0 ≤ R) :
    μ.real (closedBall (0:E) R) = R^finrank ℝ E * μ.real (closedBall (0:E) 1) := by
  have he : R • closedBall (0:E) 1 = closedBall 0 R := by
    rw [_root_.smul_closedBall _ _ zero_le_one,smul_zero,Real.norm_eq_abs,abs_of_nonneg hr,mul_one]
  rw [← he,measureReal_def,Measure.addHaar_smul_of_nonneg μ hr,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _),measureReal_def]
set_option maxHeartbeats 1100000 in
theorem radCut_integral_error {w : E → ℝ} (hz : w 0 = 0) (hn : ∀ x, 0 ≤ w x)
    {C : ℝ} (hc : 0 ≤ C) (hw : ∀ x y, |w x - w y| ≤ C * ‖x-y‖)
    {B δ : ℝ} (hd : 0 ≤ δ) (hb : δ ≤ B) (f : E → E) (hf : ∀ x, dist (f x) x ≤ δ)
    (hi : Integrable (fun x => radCut w (f x)) μ) :
    |(∫ x, radCut w (f x) ∂μ) - (∫ x, radCut w x ∂μ)| ≤
      (2* (finrank ℝ E:ℝ)+1)*(1+B)^finrank ℝ E * μ.real (closedBall (0:E) 1) * C * δ := by
  have hcont : Continuous w := by
    apply LipschitzWith.continuous (K := ⟨C,hc⟩)
    exact LipschitzWith.of_dist_le_mul fun x y => by rw [Real.dist_eq,dist_eq_norm]; exact hw x y
  have hw' : Integrable (radCut w) μ :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1))
  have hit (r a : ℝ) : Integrable ((closedBall (0:E) r).indicator (fun _ => a)) μ :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const isBounded_closedBall.measure_lt_top.ne)
  rw [← integral_sub hi hw',← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono (hi.sub hw').norm ((hit (1+δ) (C*(1+δ))).sub (hit (max 0 (1-δ)) C))
    (fun x => by rw [Pi.sub_apply,Real.norm_eq_abs]; exact radCut_change hz hn hc hw hd (hf x))).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub (hit _ _) (hit _ _),integral_indicator_const _ measurableSet_closedBall,
    integral_indicator_const _ measurableSet_closedBall,smul_eq_mul,smul_eq_mul,
    closedBall_real_scale μ (by positivity : 0 ≤ 1+δ),closedBall_real_scale μ (le_max_left 0 (1-δ))]
  let d := finrank ℝ E
  have hM : 1 ≤ 1+B := by linarith
  have h₁ := pow_increment d (le_max_left 0 (1-δ)) (max_le (by linarith : 0 ≤ 1+δ) (by linarith))
    (by linarith : 1+δ ≤ 1+B) hM
  have h₂ := pow_le_pow_left₀ (by linarith : 0 ≤ 1+δ) (by linarith : 1+δ ≤ 1+B) d
  have h₃ : (1+δ)^d * (1+δ) - (max 0 (1-δ))^d ≤ (2*(d:ℝ)+1)*(1+B)^d*δ := by
    have h₄ := mul_le_mul_of_nonneg_left (show 1+δ-max 0 (1-δ) ≤ 2*δ by linarith [le_max_right 0 (1-δ)])
      (show 0 ≤ (d:ℝ)*(1+B)^d by positivity)
    linarith [mul_le_mul_of_nonneg_right h₂ hd]
  have h₅ := mul_le_mul_of_nonneg_right h₃
    (mul_nonneg (show 0 ≤ μ.real (closedBall (0:E) 1) from measureReal_nonneg) hc)
  unfold d at h₅
  linarith
end
end Matrices
namespace Matrices
open Matrix Submodule Module Metric MeasureTheory Real
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem intVector_min {v : Fin n → ℤ} (h : v ≠ 0) : 1 ≤ ‖euclideanIntVector v‖ :=
  euclidean_integer_minimum (intVector_mem v) (intVector_ne h)
set_option maxHeartbeats 1100000 in
theorem lineVolume_eq (b : Body) {v : Fin n → ℤ} (h : PrimitiveVector v) :
    lineVolume b v = sectionVolume (lineLevel n) b (ℝ ∙ euclideanIntVector v) := by
  have hv : castRatVec (Fin n) v ≠ 0 := by
    intro he
    apply h.ne_zero
    apply castRatVec_injective
    simpa using he
  have hd : finrank ℝ (euclideanSpan (integerLine v)) = 1 :=
    (euclideanSpan_finrank _).trans (finrank_span_singleton hv)
  have he : (ℝ ∙ euclideanIntVector v) = euclideanSpan (integerLine v) :=
    Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem ..).mpr h.line_mem)
      ((finrank_span_singleton (intVector_ne h.ne_zero)).trans hd.symm)
  rw [he,lineVolume]
set_option maxHeartbeats 1100000 in
def vectorWeight (n : ℕ) (b : Body) (X : ℝ) :=
  ∑ v ∈ nonzeroVectors n X, coneWeight (lineLevel n) b (euclideanIntVector v)
set_option maxHeartbeats 1100000 in
def lineWeight (n : ℕ) (b : Body) (X : ℝ) :=
  ∑ v ∈ primitiveVectors n X, ‖euclideanIntVector v‖ * lineVolume b v
set_option maxHeartbeats 1100000 in
def harmonicLines (n : ℕ) (b : Body) (X : ℝ) :=
  ∑ v ∈ primitiveVectors n X, lineVolume b v / ‖euclideanIntVector v‖^n
set_option maxHeartbeats 1100000 in
theorem primitive_scale_unique {u v : Fin n → ℤ} (hu : PrimitiveVector u) (hv : PrimitiveVector v)
    {a b : ℕ} (ha : 0 < a) (he : (a:ℤ) • u = (b:ℤ) • v) : a = b ∧ u = v := by
  have hdiv {u v : Fin n → ℤ} (hu : PrimitiveVector u) {a b : ℕ}
      (he : (a:ℤ) • u = (b:ℤ) • v) : b ∣ a := by
    obtain ⟨w,hw⟩ := hu
    apply Int.natCast_dvd_natCast.mp
    refine ⟨∑ i, w i*v i,?_⟩
    calc
      (a:ℤ) = a * (∑ i, w i * u i) := by rw [hw,mul_one]
      _ = _ := by
        rw [Finset.mul_sum,Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h : (a:ℤ) * u i = (b:ℤ) * v i := congrFun he i
        rw [mul_left_comm,h,mul_left_comm]
  have h := Nat.dvd_antisymm (hdiv hv he.symm) (hdiv hu he)
  subst b
  refine ⟨rfl,?_⟩
  ext i
  exact mul_left_cancel₀ (show (a:ℤ) ≠ 0 by positivity) (show (a:ℤ)*u i = (a:ℤ)*v i from congrFun he i)
set_option maxHeartbeats 1100000 in
theorem vectorWeight_scales (n : ℕ) (b : Body) :
    vectorWeight n b = scaleSum (fun a => (a:ℝ)^1) (lineWeight n b) := by
  classical
  funext X
  let S := (Finset.Icc 1 ⌊X⌋₊).sigma (fun a => primitiveVectors n (X/a))
  let p := fun z : Σ _ : ℕ, Fin n → ℤ => (z.1:ℤ) • z.2
  have hh (z) (hz : z ∈ S) : 0 < z.1 ∧ PrimitiveVector z.2 ∧ ‖euclideanIntVector z.2‖ ≤ X / z.1 := by
    have hz := Finset.mem_sigma.mp hz
    exact ⟨(Finset.mem_Icc.mp hz.1).1,mem_primitiveVectors.mp hz.2⟩
  have he : (∑ z ∈ S, (z.1:ℝ) * (‖euclideanIntVector z.2‖ * lineVolume b z.2)) = vectorWeight n b X := by
    unfold vectorWeight
    apply Finset.sum_bij (fun z _ => p z)
    · intro z hz
      obtain ⟨hd,hv,hr⟩ := hh z hz
      have hp : (0:ℝ) < z.1 := by positivity
      unfold p; rw [mem_nonzeroVectors,intVector_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hp,mul_comm]
      exact ⟨smul_ne_zero (by positivity) hv.ne_zero,(le_div_iff₀ hp).mp hr⟩
    · rintro ⟨a,u⟩ hu ⟨d,v⟩ hv he
      obtain ⟨rfl,rfl⟩ := primitive_scale_unique (hh _ hu).2.1 (hh _ hv).2.1 (hh _ hu).1 he
      rfl
    · intro v hv
      obtain ⟨hne,hr⟩ := mem_nonzeroVectors.mp hv
      obtain ⟨d,u,hd,hu,rfl⟩ := primitive_normalize v hne
      have hp : (0:ℝ) < d := by positivity
      rw [intVector_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hp,mul_comm] at hr
      have hdx : (d:ℝ) ≤ X := (le_mul_of_one_le_left hp.le (intVector_min hu.ne_zero)).trans hr
      exact ⟨⟨d,u⟩,Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd,Nat.le_floor hdx⟩,
        mem_primitiveVectors.mpr ⟨hu,(le_div_iff₀ hp).mpr hr⟩⟩,rfl⟩
    · intro z hz
      obtain ⟨hd,hv,_⟩ := hh z hz
      unfold p
      rw [intVector_smul,coneWeight_smul _ _ _ (by positivity),coneWeight,lineVolume_eq b hv]
  rw [← he,scaleSum]
  unfold S
  simp only [Finset.sum_sigma,lineWeight,pow_one,Finset.mul_sum]
set_option maxHeartbeats 1100000 in
theorem lineWeight_vanish (n : ℕ) (b : Body) (X : ℝ) (hx : X < 1) : lineWeight n b X = 0 := by
  apply Finset.sum_eq_zero
  intro v hv
  obtain ⟨hp,hr⟩ := mem_primitiveVectors.mp hv
  exact (hx.not_ge ((intVector_min hp.ne_zero).trans hr)).elim
end
end Matrices
namespace Matrices
open MeasureTheory Submodule Filter Module Real Metric Set
open scoped Topology ENNReal
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
def lineAngularMass (n : ℕ) (b : Body) : ℝ :=
  ∫ u : sphere (0 : RealVector n) 1, sectionVolume (lineLevel n) b (ℝ ∙ u.val)
    ∂(volume : Measure (RealVector n)).toSphere
set_option maxHeartbeats 1100000 in
theorem coneWeight_continuous (hn : 0 < n) (b : Body) : Continuous (coneWeight (lineLevel n) b) := by
  obtain ⟨C,hc,h⟩ := coneWeight_lipschitz (lineLevel_zero hn) b
  apply LipschitzWith.continuous (K := ⟨C,hc⟩)
  exact LipschitzWith.of_dist_le_mul fun x y => by rw [Real.dist_eq,dist_eq_norm]; exact h x y
set_option maxHeartbeats 1100000 in
theorem lineAngular_continuous (hn : 0 < n) (b : Body) :
    Continuous (fun u : sphere (0 : RealVector n) 1 => sectionVolume (lineLevel n) b (ℝ ∙ u.val)) := by
  have hh := (coneWeight_continuous hn b).comp
    (continuous_subtype_val (p := fun u : RealVector n => u ∈ sphere (0 : RealVector n) 1))
  convert hh using 1
  funext u
  simp only [Function.comp_apply,coneWeight,norm_eq_of_mem_sphere u,one_mul]
set_option maxHeartbeats 1100000 in
theorem line_radial_integral (hn : 0 < n) (b : Body) :
    (∫ x, radCut (coneWeight (lineLevel n) b) x) = lineAngularMass n b / (n+1:ℝ) := by
  have : NeZero n := ⟨hn.ne'⟩
  let L := coneWeight (lineLevel n) b
  let w := fun u : sphere (0 : RealVector n) 1 => sectionVolume (lineLevel n) b (ℝ ∙ u.val)
  have hnn (x) : 0 ≤ L x := mul_nonneg (norm_nonneg _) (sectionVolume_nonneg _ _ _)
  have hm : Measurable (radCut L) :=
    (coneWeight_continuous hn b).measurable.indicator measurableSet_closedBall
  have hh : ∀ᵐ x ∂volume, 0 ≤ radCut L x :=
    Eventually.of_forall (fun x => Set.indicator_nonneg (fun x _ => hnn x) x)
  have h₀ : (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (t^n)) = ENNReal.ofReal (1 / (n+1:ℝ)) := by
    have hc : Continuous (fun t : ℝ => t^n) := by fun_prop
    have h : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), 0 ≤ t^n := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using pow_nonneg ht.1.le _
    rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc h,
      ← intervalIntegral.integral_of_le zero_le_one,integral_pow,one_pow,zero_pow (by omega : n+1 ≠ 0),sub_zero]
  have hi (u : sphere (0 : RealVector n) 1) :
      (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^(n-1)) * ENNReal.ofReal (radCut L (t • u.val))) =
        ENNReal.ofReal (1 / (n+1:ℝ)) * ENNReal.ofReal (w u) := by
    rw [← h₀,← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      ← Measure.restrict_restrict_of_subset (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun _ h => h.1),
      ← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := ht
    have hu : ‖u.val‖ = 1 := norm_eq_of_mem_sphere u
    have he : ‖t • u.val‖ = t := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,hu,mul_one]
    by_cases h : t ≤ 1
    · rw [radCut,Set.indicator_of_mem (by simpa [he] using h : t • u.val ∈ closedBall 0 1),
        Set.indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨hp,h⟩),
        show L (t • u.val) = t * w u by unfold L; rw [coneWeight_smul _ _ _ hp,coneWeight,hu,one_mul],
        ENNReal.ofReal_mul hp.le,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
        ← pow_succ,Nat.sub_add_cancel hn]
    rw [radCut,Set.indicator_of_notMem (by simpa [he] using h : t • u.val ∉ closedBall 0 1),
      Set.indicator_of_notMem (show t ∉ Ioc (0:ℝ) 1 from fun he => h he.2),ENNReal.ofReal_zero,mul_zero]
  have hw : ∀ᵐ u ∂(volume : Measure (RealVector n)).toSphere, 0 ≤ w u :=
    Eventually.of_forall (fun _ => sectionVolume_nonneg _ _ _)
  rw [integral_eq_lintegral_of_nonneg_ae hh hm.aestronglyMeasurable,
    lintegral_polar_addHaar _ hm.ennreal_ofReal,finrank_euclideanSpace_fin]
  simp_rw [hi]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    lineAngularMass,integral_eq_lintegral_of_nonneg_ae hw (lineAngular_continuous hn b).measurable.aestronglyMeasurable]
  ring
end
end Matrices
namespace Matrices
open MeasureTheory Submodule Filter Module Real Metric
open scoped Topology ENNReal
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem line_cubature (hn : 0 < n) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      |normalizedSum (n+1) (vectorWeight n b) X - lineAngularMass n b / (n+1:ℝ)| ≤ C/X := by
  classical
  let L := euclideanIntegerLattice n
  obtain ⟨s,hm,hs,hb⟩ := full_bounded_cell L IsZLattice.span_top
  have hc' : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have he : volume s = 1 := by
    have hh := ZLattice.covolume_eq_measure_fundamentalDomain L volume
      (exactCell_fundamental hs hm volume)
    unfold L at hh
    rw [euclideanIntegerLattice_covolume,measureReal_def] at hh
    exact (ENNReal.ofReal_toReal hb.measure_lt_top.ne).symm.trans (by rw [← hh,ENNReal.ofReal_one])
  obtain ⟨B,hB⟩ := hb.exists_norm_le
  obtain ⟨z,hz,_⟩ := hs 0
  have hp : 0 ≤ B := (norm_nonneg _).trans (hB _ hz)
  let w := coneWeight (lineLevel n) b
  obtain ⟨C,hC,hc⟩ := coneWeight_lipschitz (lineLevel_zero hn) b
  have hz' : w 0 = 0 := by simp [w,coneWeight]
  have hw (x) : 0 ≤ w x := mul_nonneg (norm_nonneg _) (sectionVolume_nonneg _ _ _)
  let V := volume.real (closedBall (0 : RealVector n) 1)
  have hv : 0 ≤ V := measureReal_nonneg
  refine ⟨(2*(n:ℝ)+1)*(1+B)^n * V * C * B,by positivity,fun X hx => ?_⟩
  have ht := zero_lt_one.trans_le hx
  let S := (nonzeroVectors n X).image euclideanIntVector
  have hi (y) (hy : y ∈ S) : y ∈ L.toAddSubgroup := by
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
    exact intVector_mem v
  have hr (y : RealVector n) : X⁻¹ • y ∈ closedBall (0:RealVector n) 1 ↔ ‖y‖ ≤ X := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),
      inv_mul_le_iff₀ ht,mul_one]
  have hfull (y) (hy : y ∈ L.toAddSubgroup) (hy' : radCut w (X⁻¹ • y) ≠ 0) : y ∈ S := by
    obtain ⟨v,hv⟩ := mem_realIntegerLattice.mp
      (show euclideanCoordinates n y ∈ realIntegerLattice n from hy)
    have hval : euclideanIntVector v = y := by
      rw [euclideanIntVector,hv,ContinuousLinearEquiv.symm_apply_apply]
    apply Finset.mem_image.mpr
    refine ⟨v,mem_nonzeroVectors.mpr ⟨?_,?_⟩,hval⟩
    · intro he'
      have hy0 : y = 0 := hval.symm.trans (by ext; simp [he',euclideanIntVector_apply])
      simp [hy0,radCut,hz'] at hy'
    rw [hval,← hr]
    exact Set.mem_of_indicator_ne_zero hy'
  obtain ⟨hit,heta⟩ := hs.step_integral hm he _ ht S hi hfull
  have hsum : (∑ y ∈ S, radCut w (X⁻¹ • y)) / X^(finrank ℝ (RealVector n)) =
      normalizedSum (n+1) (vectorWeight n b) X := by
    unfold S normalizedSum vectorWeight
    rw [Finset.sum_image intVector_injective.injOn,finrank_euclideanSpace_fin,Finset.sum_div,Finset.sum_div]
    refine Finset.sum_congr rfl fun v hv' => ?_
    rw [radCut,Set.indicator_of_mem ((hr _).mpr (mem_nonzeroVectors.mp hv').2)]
    unfold w
    rw [coneWeight_smul _ _ _ (inv_pos.mpr ht),pow_succ]
    field_simp
  have h := radCut_integral_error hz' hw hC hc (div_nonneg hp ht.le)
    (div_le_self hp hx) _ (hs.sample_dist hB ht) hit
  rw [← hsum,← heta,← line_radial_integral hn b]
  rw [finrank_euclideanSpace_fin] at h
  exact h.trans_eq (by unfold V; ring)
end
end Matrices
namespace Matrices
open MeasureTheory Submodule Filter Module Real Metric
open scoped Topology ENNReal ArithmeticFunction.Moebius
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem lineWeight_mobius (n : ℕ) (b : Body) :
    lineWeight n b = scaleSum (fun a => (μ a : ℝ) * (a:ℝ)^1) (vectorWeight n b) := by
  rw [vectorWeight_scales,scaleSum_inversion 1 (lineWeight_vanish n b)]
set_option maxHeartbeats 1100000 in
theorem lineWeight_rate (hn : 2 < n) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      |normalizedSum (n+1) (lineWeight n b) X -
        lineAngularMass n b / (n+1:ℝ) / realZetaNat n| ≤ C/X := by
  let L := lineAngularMass n b / (n+1:ℝ)
  obtain ⟨C,hC,h⟩ := line_cubature (by omega : 0 < n) b
  let B := C + |L|
  have hB : 0 ≤ B := by unfold B; positivity
  have hzero (X : ℝ) (hx : X < 1) : vectorWeight n b X = 0 := by
    rw [vectorWeight_scales,scaleSum_vanish _ _ hx]
  have hb (X : ℝ) (hx : 0 < X) : |normalizedSum (n+1) (vectorWeight n b) X - L| ≤ B/X := by
    rcases lt_or_ge X 1 with h₁|h₁
    · rw [normalizedSum,hzero X h₁,zero_div,zero_sub,abs_neg]
      exact (le_add_of_nonneg_left hC).trans (le_div_self hB hx h₁.le)
    exact (h X h₁).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hx.le)
  let w := fun a : ℕ => (μ a : ℝ) * (a:ℝ)^1
  let f := fun a : ℕ => w a / (a:ℝ)^(n+1)
  have he (a : ℕ) : |f a| ≤ 1 / (a:ℝ)^n := by
    unfold f w
    rw [mul_div_assoc,power_scale_weight (by omega : 1 < n+1),Nat.add_sub_cancel,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (a:ℝ)^n)]
    exact mul_le_of_le_one_left (by positivity)
      (by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := a)))
  have hs : Summable (fun a => |f a|) := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) he
    (Real.summable_one_div_nat_pow.mpr (by omega : 1 < n))
  have hv : PowerLimit (n+1) (vectorWeight n b) L := by
    refine ⟨hzero,⟨B+|L|,by positivity,?_⟩,?_⟩
    · intro X
      rcases lt_or_ge X 1 with h₁|h₁
      · rw [normalizedSum,hzero X h₁,zero_div,abs_zero]; positivity
      have hh := (hb X (zero_lt_one.trans_le h₁)).trans (div_le_self hB h₁)
      have h' := (abs_sub_abs_le_abs_sub _ _).trans hh; linarith
    · apply tendsto_iff_dist_tendsto_zero.mpr
      refine squeeze_zero' (g := fun x : ℝ => B/x) (Eventually.of_forall fun _ => dist_nonneg)
        ((eventually_gt_atTop (0:ℝ)).mono fun x hx => ?_) (tendsto_const_nhds.div_atTop tendsto_id)
      rw [Real.dist_eq]
      exact hb x hx
  have hi := hv.scale (by omega) w hs
  rw [← lineWeight_mobius n b] at hi
  have hf := hi.forward (d := 1) (by omega)
  rw [← vectorWeight_scales,Nat.add_sub_cancel] at hf
  have hv' : (∑' a, f a) * L = L / realZetaNat n := by
    rw [eq_div_iff (realZetaNat_pos (by omega)).ne',mul_comm]
    exact tendsto_nhds_unique hf.limit hv.limit
  have hz := realZetaNat_pos (n := n-1) (by omega)
  refine ⟨realZetaNat (n-1) * B,by positivity,fun X hx => ?_⟩
  have hX := zero_lt_one.trans_le hx
  let g := fun a : ℕ => f a * normalizedSum (n+1) (vectorWeight n b) (X/a)
  let z := fun a : ℕ => (1 / (a:ℝ)^(n-1)) * (B/X)
  have hsum : Summable z := (Real.summable_one_div_nat_pow.mpr (by omega : 1 < n-1)).mul_right _
  have hle (a : ℕ) : ‖g a - f a * L‖ ≤ z a := by
    by_cases ha : a = 0
    · simp [g,z,f,ha,zero_pow (show n-1 ≠ 0 by omega)]
    have hp : (0:ℝ) < a := by positivity
    unfold g z
    rw [← mul_sub,Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul (he a) (hb _ (div_pos hX hp)) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_sub₀ _ hp.ne' (by omega : 1 ≤ n)]
    field_simp
  have hsum' := hsum.of_norm_bounded hle
  have hfl : Summable (fun a => f a * L) := hs.of_abs.mul_right _
  have hg : Summable g := by simpa using hsum'.add hfl
  change |normalizedSum (n+1) (lineWeight n b) X - L / realZetaNat n| ≤ _
  rw [lineWeight_mobius,scaleSum_tsum (by omega) hzero,← hv',← tsum_mul_right]
  change |(∑' a, g a) - ∑' a, f a * L| ≤ _
  rw [← hg.tsum_sub hfl,← Real.norm_eq_abs]
  exact ((norm_tsum_le_tsum_norm hsum'.norm).trans
    (hsum'.norm.tsum_le_tsum hle hsum)).trans_eq (by unfold z realZetaNat; rw [tsum_mul_right]; ring)
end
end Matrices
namespace Matrices
open Real MeasureTheory Set Submodule Module Metric Filter
open scoped ENNReal Topology
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem line_partial_sum (n : ℕ) (b : Body) {X : ℝ} (hx : 1 ≤ X) :
    let f := fun t => (n+1:ℝ) * normalizedSum (n+1) (lineWeight n b) t / t
    IntervalIntegrable f volume 1 X ∧
    (∫ t in (1:ℝ)..X, f t) = harmonicLines n b X - normalizedSum (n+1) (lineWeight n b) X := by
  classical
  intro f
  let r := fun v : Fin n → ℤ => ‖euclideanIntVector v‖
  let g := fun v => (Ici (r v)).indicator
    (fun t : ℝ => r v * lineVolume b v * ((↑(n+1:ℕ):ℝ)/t^(n+1+1)))
  have hi (v) (_ : v ∈ primitiveVectors n X) :
      Integrable (g v) (volume.restrict (Icc 1 X)) :=
    ((binary_kernel_integrable (n+1) zero_lt_one).const_mul _).indicator measurableSet_Ici
  have he : f =ᵐ[volume.restrict (Icc 1 X)] (fun t => ∑ v ∈ primitiveVectors n X, g v t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hh : primitiveVectors n t = (primitiveVectors n X).filter (fun v => r v ≤ t) := by
      ext v
      simp only [mem_primitiveVectors,Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1,h.2.trans ht.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    simp only [f,normalizedSum,lineWeight,hh,Finset.sum_filter,g,r,Set.indicator,mem_Ici,
      Finset.sum_div,Finset.mul_sum,Nat.cast_add,Nat.cast_one]
    apply Finset.sum_congr rfl
    intro v _
    split <;> simp [pow_succ,div_eq_mul_inv]; ring
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx,
    intervalIntegral.integral_of_le hx,← integral_Icc_eq_integral_Ioc]
  refine ⟨(integrable_finsetSum _ hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum _ hi,harmonicLines,normalizedSum,lineWeight,
    Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  obtain ⟨hp,hr⟩ := mem_primitiveVectors.mp hv
  have h₁ : 1 ≤ r v := intVector_min hp.ne_zero
  have ht : Icc 1 X ∩ Ici (r v) = Icc (r v) X := by
    ext t
    simp only [mem_inter_iff,mem_Icc,mem_Ici]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h₁.trans h.1,h.2⟩,h.1⟩⟩
  unfold g
  have hpos := zero_lt_one.trans_le h₁
  rw [setIntegral_indicator measurableSet_Ici,ht,integral_const_mul,
    binary_kernel_integral (Nat.succ_pos n) hpos hr]
  change r v * lineVolume b v * (1/r v^(n+1) - 1/X^(n+1)) =
    lineVolume b v / r v^n - r v * lineVolume b v / X^(n+1)
  have := zero_lt_one.trans_le hx
  rw [pow_succ]
  field_simp
set_option maxHeartbeats 1100000 in
theorem harmonicLines_error (hn : 2 < n) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      |harmonicLines n b X - (lineAngularMass n b / realZetaNat n) * log X| ≤ C := by
  let A := lineAngularMass n b / (n+1:ℝ) / realZetaNat n
  let p := (n+1:ℝ)
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨B,hB,h⟩ := lineWeight_rate hn b
  refine ⟨p*B + B + |A|,by positivity,fun X hx => ?_⟩
  have ht := zero_lt_one.trans_le hx
  let f := fun t => p * normalizedSum (n+1) (lineWeight n b) t / t
  let g := fun t => p * A / t
  let F := fun t : ℝ => p*B*((↑(1:ℕ):ℝ)/t^(1+1))
  have hg : IntervalIntegrable g volume 1 X := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_const.div continuousOn_id (fun _ h => (zero_lt_one.trans_le h.1).ne')
  have hg' : (∫ t in (1:ℝ)..X, g t) = p * A * log X := by
    simp only [g,div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul,integral_inv_of_pos zero_lt_one ht,div_one]
  have hF : IntegrableOn F (Icc 1 X) := (binary_kernel_integrable 1 zero_lt_one).const_mul _
  have hF' : (∫ t in Icc (1:ℝ) X, F t) ≤ p*B := by
    unfold F
    rw [integral_const_mul,binary_kernel_integral zero_lt_one zero_lt_one hx,one_pow,div_one]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  obtain ⟨hf,hf'⟩ := line_partial_sum n b hx
  have hi : |(∫ t in (1:ℝ)..X, f t) - (∫ t in (1:ℝ)..X, g t)| ≤ p*B := by
    rw [← intervalIntegral.integral_sub hf hg,intervalIntegral.integral_of_le hx,
      ← integral_Icc_eq_integral_Ioc,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp (hf.sub hg)).norm hF ?_).trans hF')
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hpos := zero_lt_one.trans_le ht.1
    change ‖p * normalizedSum (n+1) (lineWeight n b) t / t - p * A / t‖ ≤ F t
    rw [← sub_div,← mul_sub,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hpos]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h t ht.1) hp.le) hpos.le).trans_eq ?_
    unfold F
    rw [Nat.cast_one]
    ring
  have he : p * A = lineAngularMass n b / realZetaNat n := by
    unfold A
    rw [← mul_div_assoc, mul_div_cancel₀ _ hp.ne']
  change |(∫ t in (1:ℝ)..X, (n+1:ℝ) * normalizedSum (n+1) (lineWeight n b) t / t) -
    (∫ t in (1:ℝ)..X, g t)| ≤ p*B at hi
  rw [hf',hg',he] at hi
  have hh : |normalizedSum (n+1) (lineWeight n b) X - A| ≤ B :=
    (h X hx).trans (div_le_self hB hx)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hi).1,(abs_le.mp hh).1,neg_abs_le A],
    by linarith [(abs_le.mp hi).2,(abs_le.mp hh).2,le_abs_self A]⟩
end
end Matrices
namespace Matrices
open Real MeasureTheory Set Submodule Module Metric Filter
open scoped ENNReal Topology
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
def lineConstant (n : ℕ) (b : Body) :=
  ((n:ℝ)-1) * lineAngularMass n b / (2 * realZetaNat n)
set_option maxHeartbeats 1100000 in
theorem harmonicLines_scaled (hn : 2 < n) (b : Body) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → 1 ≤ c*T^(n-1) →
      |harmonicLines n b (c*T^(n-1)) / 2 - lineConstant n b * log T| ≤ C := by
  obtain ⟨B,hB,h⟩ := harmonicLines_error hn b
  let A := lineAngularMass n b / realZetaNat n
  refine ⟨B/2 + |A * log c/2|,by positivity,fun T ht hx => ?_⟩
  have hp := zero_lt_one.trans_le ht
  have he : harmonicLines n b (c*T^(n-1)) / 2 - lineConstant n b * log T =
      (harmonicLines n b (c*T^(n-1)) - A * log (c*T^(n-1)))/2 + A * log c/2 := by
    rw [log_mul hc.ne' (pow_pos hp _).ne',log_pow,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    unfold lineConstant A
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (h _ hx) (by norm_num)
end
end Matrices
end
section -- HeightMinima
namespace Matrices
open Submodule Module
variable {n : ℕ} (P : Submodule ℚ (Fin n → ℚ))
set_option maxHeartbeats 1100000 in
theorem section_minimum {x : euclideanSpan P} (hx : x ∈ euclideanSection P) (h0 : x ≠ 0) :
    1 ≤ ‖x‖ :=
  euclidean_integer_minimum (x := x.val) hx (fun h => h0 (Subtype.ext h))
set_option maxHeartbeats 1100000 in
theorem one_le_section_successive {i : ℕ} (hi : i < finrank ℚ P) :
    1 ≤ successive (euclideanSection P) i := by
  obtain ⟨v,w,u,h,hv,hs⟩ := euclideanSection_reduced P
  have he := h.large_span_rank hv ⟨i,hi⟩
  rw [hs] at he
  unfold successive
  refine le_csInf ⟨_, ?_, he⟩ ?_
  · positivity
  intro t ht
  by_contra! hlt
  have hb : span ℝ {x : euclideanSpan P | x ∈ euclideanSection P ∧ ‖x‖ ≤ t} = ⊥ := by
    apply eq_bot_iff.mpr
    apply span_le.mpr
    intro x hx
    apply (Submodule.mem_bot ℝ).mpr
    exact by_contra fun hn => hlt.not_ge ((section_minimum P hx.1 hn).trans hx.2)
  have he' := ht.2
  rw [hb, finrank_bot] at he'
  omega
end Matrices
end
section -- ShortProduct
namespace Matrices
open Submodule Module
set_option maxHeartbeats 1100000 in
theorem section_short_product {n : ℕ} (P : Submodule ℚ (Fin n → ℚ)) {d : ℕ}
    (hd : finrank ℚ P = d+1) :
    ∃ x : euclideanSpan P, x ∈ euclideanSection P ∧ x ≠ 0 ∧
      ‖x‖^d * successive (euclideanSection P) d ≤
        ((d+1:ℕ):ℝ)^d * (2:ℝ)^((d+1)*2*d) *
          ((((d+1:ℕ):ℝ)*2^(d+1)*2^(d+1))^(d+1) * rationalHeight P) := by
  obtain ⟨v,w,u,h,hv,hs⟩ := euclideanSection_reduced P
  have hdim := (euclideanSpan_finrank P).trans hd
  let i : Fin (finrank ℚ P) := ⟨0,by omega⟩
  have hi : v i ≠ 0 := hv.ne_zero i
  have hm := h.norm_le_last hv i
  have hfirst := (h.minima hv i).1
  have hvb : ‖v i‖ ≤ (d+1:ℕ)* (2:ℝ)^(d+1)*2^(d+1)*successive (euclideanSection P) 0 := by
    have hb := h.norm_v_le i
    rw [hs] at hfirst
    rw [div_le_iff₀ (by positivity)] at hfirst
    have hb' := hb.trans (mul_le_mul_of_nonneg_left hfirst (by positivity))
    simpa only [hd,mul_assoc,mul_comm,mul_left_comm] using hb'
  have hprod : successive (euclideanSection P) 0 ^ d * successive (euclideanSection P) d ≤
      ∏ j : Fin (d+1), successive (euclideanSection P) j.val := by
    rw [Fin.prod_univ_castSucc]
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (one_le_section_successive P (by omega)))
    have hc : successive (euclideanSection P) 0 ^ d = ∏ _j : Fin d, successive (euclideanSection P) 0 := by simp
    rw [hc]
    apply Finset.prod_le_prod (fun _ _ => zero_le_one.trans (one_le_section_successive P (by omega)))
    intro j _
    have he := h.successive_mono hv (i := i) (j := ⟨j.val,by omega⟩) (by change 0 ≤ j.val; omega)
    simpa only [hs, i, Fin.val_mk, Fin.val_castSucc] using he
  have hp := (minima_product (euclideanSection P) (euclideanSection_span P) hdim).2
  refine ⟨v i,hs ▸ subset_span (Set.mem_range_self i),hi,?_⟩
  have h0 := zero_le_one.trans (one_le_section_successive P (i := 0) (by omega))
  have hl := zero_le_one.trans (one_le_section_successive P (i := d) (by omega))
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hvb d) hl
  refine hb.trans ?_
  calc
    _ = (((d+1:ℕ):ℝ)*2^(d+1)*2^(d+1))^d *
        (successive (euclideanSection P) 0 ^ d * successive (euclideanSection P) d) := by ring
    _ ≤ (((d+1:ℕ):ℝ)*2^(d+1)*2^(d+1))^d *
        ((((d+1:ℕ):ℝ)*2^(d+1)*2^(d+1))^(d+1) * rationalHeight P) :=
      mul_le_mul_of_nonneg_left (hprod.trans hp) (by positivity)
    _ = _ := by simp only [mul_pow,← pow_mul]; ring
end Matrices
end
section -- LineProjection
namespace Matrices
open Submodule
set_option maxHeartbeats 1100000 in
theorem line_starProjection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (hv : v ≠ 0) (x : E) :
    (span ℝ ({v} : Set E)).starProjection x = (inner ℝ v x/‖v‖^2) • v := by
  have hn : ‖v‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
  apply eq_starProjection_of_mem_of_inner_eq_zero
  · exact mem_span_singleton.mpr ⟨_,rfl⟩
  · intro w hw
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hw
    rw [real_inner_smul_right,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      real_inner_comm x v,div_mul_cancel₀ _ hn,sub_self,mul_zero]
end Matrices
end
section -- ProjectionSpacing
namespace Matrices
open Submodule Module
noncomputable section
variable {n : ℕ} {v : Fin n → ℤ}
set_option maxHeartbeats 1100000 in
def hyperplaneNormal (h : PrimitiveVector v) : (euclideanSpan (integerHyperplane v))ᗮ :=
  ⟨euclideanIntVector v,by
    rw [h.real_hyperplane,orthogonal_orthogonal]
    exact mem_span_singleton_self _⟩
set_option maxHeartbeats 1100000 in
def hyperplaneSpacing (h : PrimitiveVector v) : (euclideanSpan (integerHyperplane v))ᗮ :=
  (‖euclideanIntVector v‖^2)⁻¹ • hyperplaneNormal h
set_option maxHeartbeats 1100000 in
theorem PrimitiveVector.normal_ne_zero (h : PrimitiveVector v) : hyperplaneNormal h ≠ 0 := by
  intro he
  apply h.ne_zero
  funext i
  have hi := congrArg (fun x : (euclideanSpan (integerHyperplane v))ᗮ => x.val i) he
  rw [show (hyperplaneNormal h).val = euclideanIntVector v from rfl,euclideanIntVector_apply] at hi
  have hi' : (v i:ℝ)=0 := by simpa using hi
  exact Int.cast_eq_zero.mp hi'
set_option maxHeartbeats 1100000 in
theorem PrimitiveVector.projection_spacing (h : PrimitiveVector v) (z : Fin n → ℤ) :
    (euclideanSpan (integerHyperplane v))ᗮ.orthogonalProjectionOnto (euclideanIntVector z) =
      (∑ i,v i*z i) • hyperplaneSpacing h := by
  apply Subtype.ext
  have hp := congrArg (fun P : Submodule ℝ (EuclideanSpace ℝ (Fin n)) => P.starProjection (euclideanIntVector z))
    (show (euclideanSpan (integerHyperplane v))ᗮ = span ℝ ({euclideanIntVector v} : Set _) from by
      rw [h.real_hyperplane,orthogonal_orthogonal])
  have hv : euclideanIntVector v ≠ 0 := by
    exact fun he => h.normal_ne_zero (Subtype.ext he)
  rw [line_starProjection _ hv,inner_integer_vector] at hp
  change (euclideanSpan (integerHyperplane v))ᗮ.starProjection (euclideanIntVector z) = _
  rw [hp]
  change ((∑ i,(v i:ℝ)*(euclideanIntVector z) i)/‖euclideanIntVector v‖^2) • euclideanIntVector v =
    (∑ i,v i*z i) • ((‖euclideanIntVector v‖^2)⁻¹ • euclideanIntVector v)
  rw [← Int.cast_smul_eq_zsmul ℝ,smul_smul]
  simp only [euclideanIntVector_apply,div_eq_mul_inv]
  congr 1
  push_cast
  rfl
end
end Matrices
end
section -- HyperplaneCovolume
namespace Matrices
open Submodule Module
noncomputable section
variable {n : ℕ} {v : Fin n → ℤ}
set_option maxHeartbeats 1100000 in
theorem mem_euclideanIntegerLattice_iff_vector {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclideanIntegerLattice n ↔ ∃ z,euclideanIntVector z=x := by
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := mem_realIntegerLattice.mp (show euclideanCoordinates n x ∈ realIntegerLattice n from hx)
    refine ⟨z,(euclideanCoordinates n).injective ?_⟩
    rw [euclideanIntVector,ContinuousLinearEquiv.apply_symm_apply,hz]
  · rintro ⟨z,rfl⟩
    change euclideanCoordinates n (euclideanIntVector z) ∈ realIntegerLattice n
    rw [euclideanIntVector,ContinuousLinearEquiv.apply_symm_apply]
    exact mem_realIntegerLattice.mpr ⟨z,rfl⟩
set_option maxHeartbeats 1100000 in
theorem PrimitiveVector.projected_hyperplane_lattice (h : PrimitiveVector v) :
    projectedLattice (integerHyperplane v) =
      span ℤ ({hyperplaneSpacing h} : Set ((euclideanSpan (integerHyperplane v))ᗮ)) := by
  have hb : hyperplaneSpacing h ∈ projectedLattice (integerHyperplane v) := by
    have hcopy := h
    obtain ⟨w,hw⟩ := hcopy
    have hw' : ∑ i,v i*w i=1 := by simpa only [mul_comm] using hw
    refine ⟨euclideanIntVector w,mem_euclideanIntegerLattice_iff_vector.mpr ⟨w,rfl⟩,?_⟩
    change (euclideanSpan (integerHyperplane v))ᗮ.orthogonalProjectionOnto (euclideanIntVector w) = _
    rw [PrimitiveVector.projection_spacing h,hw',one_smul]
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨z,rfl⟩ := mem_euclideanIntegerLattice_iff_vector.mp hy
    change (euclideanSpan (integerHyperplane v))ᗮ.orthogonalProjectionOnto (euclideanIntVector z) ∈ _
    rw [PrimitiveVector.projection_spacing h]
    exact mem_span_singleton.mpr ⟨_,rfl⟩
  · exact span_le.mpr (Set.singleton_subset_iff.mpr hb)
set_option maxHeartbeats 1100000 in
theorem PrimitiveVector.spacing_norm (h : PrimitiveVector v) :
    ‖hyperplaneSpacing h‖=‖euclideanIntVector v‖⁻¹ := by
  have hv : euclideanIntVector v ≠ 0 := fun he => h.normal_ne_zero (Subtype.ext he)
  have hn := norm_ne_zero_iff.mpr hv
  rw [hyperplaneSpacing,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  change (‖euclideanIntVector v‖^2)⁻¹*‖euclideanIntVector v‖=‖euclideanIntVector v‖⁻¹
  field_simp
set_option maxHeartbeats 1100000 in
theorem PrimitiveVector.hyperplane_height (h : PrimitiveVector v) :
    rationalHeight (integerHyperplane v)=‖euclideanIntVector v‖ := by
  have hv : euclideanIntVector v ≠ 0 := fun he => h.normal_ne_zero (Subtype.ext he)
  have hd : finrank ℝ ((euclideanSpan (integerHyperplane v))ᗮ)=1 := by
    rw [h.real_hyperplane,orthogonal_orthogonal,finrank_span_singleton hv]
  have hb : hyperplaneSpacing h ≠ 0 := by
    intro he
    have hs := h.spacing_norm
    rw [he,norm_zero] at hs
    exact (inv_ne_zero (norm_ne_zero_iff.mpr hv)) hs.symm
  have hp := projectedLattice_covolume (integerHyperplane v)
  rw [h.projected_hyperplane_lattice,line_covolume _ hb hd,h.spacing_norm] at hp
  have he := congrArg (fun x : ℝ => x⁻¹) hp
  simpa only [inv_inv] using he.symm
end
end Matrices
end
section -- PrimitiveShortProduct
namespace Matrices
open Submodule Module
noncomputable section
set_option maxHeartbeats 1100000 in
def shortProductCost (d : ℕ) : ℝ :=
  ((d+1:ℕ):ℝ)^d * (2:ℝ)^((d+1)*2*d) *
    ((((d+1:ℕ):ℝ)*2^(d+1)*2^(d+1))^(d+1))
set_option maxHeartbeats 1100000 in
theorem primitive_section_short_product {n : ℕ} (P : Submodule ℚ (Fin n → ℚ)) {d : ℕ}
    (hd : finrank ℚ P = d+1) :
    ∃ z : Fin n → ℤ, PrimitiveVector z ∧ z ∈ rationalSection P ∧
      ‖euclideanIntVector z‖^d * successive (euclideanSection P) d ≤
        shortProductCost d * rationalHeight P := by
  obtain ⟨x,hx,hx0,hb⟩ := section_short_product P hd
  obtain ⟨v,hv⟩ := euclideanSection_integral P hx
  have he : euclideanIntVector v = x.val := by
    ext i
    exact (euclideanIntVector_apply v i).trans (hv i).symm
  have hv0 : v ≠ 0 := by
    intro hzero
    apply hx0
    apply Subtype.ext
    rw [← he,hzero]
    simp [euclideanIntVector,castRealVec]
  obtain ⟨a,z,ha,hz,hvz⟩ := primitive_normalize v hv0
  have hcast : euclideanIntVector v = (a:ℤ) • euclideanIntVector z := by
    rw [hvz]
    exact (((euclideanCoordinates n).symm.toLinearMap.restrictScalars ℤ).comp (castRealVec n)).map_smul _ _
  have hzP : z ∈ rationalSection P := by
    have hvP : castRatVec (Fin n) v ∈ P := by
      apply (rationalToReal_mem_realSpan P).mp
      change euclideanCoordinates n (euclideanIntVector v) ∈ realSpan P
      rw [he]
      exact x.property
    have heq : castRatVec (Fin n) v = (a:ℚ) • castRatVec (Fin n) z := by
      rw [hvz]
      ext i
      simp [castRatVec,Pi.smul_apply]
    rw [heq] at hvP
    exact (P.smul_mem_iff (by exact_mod_cast ha.ne' : (a:ℚ) ≠ 0)).mp hvP
  have hn : ‖euclideanIntVector z‖ ≤ ‖x‖ := by
    have hnorm := congrArg norm hcast
    rw [he,norm_zsmul (𝕜 := ℝ),Int.cast_natCast,Real.norm_of_nonneg (Nat.cast_nonneg a)] at hnorm
    change ‖x‖ = (a:ℝ)*‖euclideanIntVector z‖ at hnorm
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
    nlinarith [norm_nonneg (euclideanIntVector z)]
  refine ⟨z,hz,hzP,?_⟩
  have hl := zero_le_one.trans (one_le_section_successive P (i := d) (by omega))
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn d) hl).trans (by
    simpa only [shortProductCost,mul_assoc] using hb)
end
end Matrices
end
section -- ShortRadius
namespace Matrices
open Real
noncomputable section
set_option maxHeartbeats 1100000 in
def shortRadiusConstant (d : ℕ) := (2*shortProductCost d)^((d:ℝ)⁻¹)
set_option maxHeartbeats 1100000 in
def shortRadius (d : ℕ) (R s : ℝ) :=
  shortRadiusConstant d * R^(((d+1:ℕ):ℝ)⁻¹) * s^(-(d:ℝ)⁻¹)
set_option maxHeartbeats 1100000 in
theorem shortProductCost_pos (d : ℕ) : 0 < shortProductCost d := by
  unfold shortProductCost
  positivity
set_option maxHeartbeats 1100000 in
theorem shortRadiusConstant_pos (d : ℕ) : 0 < shortRadiusConstant d := by
  unfold shortRadiusConstant
  exact rpow_pos_of_pos (by positivity [shortProductCost_pos d]) _
set_option maxHeartbeats 1100000 in
theorem shortRadius_pos (d : ℕ) {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    0 < shortRadius d R s := by
  unfold shortRadius
  exact mul_pos (mul_pos (shortRadiusConstant_pos d) (rpow_pos_of_pos hR _)) (rpow_pos_of_pos hs _)
set_option maxHeartbeats 1100000 in
theorem shortRadius_le_radius {d : ℕ} (hd : 0 < d) {R s : ℝ} (hR : 1 ≤ R) (hs : 1 ≤ s) :
    shortRadius d R s ≤ shortRadiusConstant d * R := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he : (((d+1:ℕ):ℝ)⁻¹) ≤ 1 := by
    apply (inv_le_one₀ (by positivity : 0 < ((d+1:ℕ):ℝ))).mpr
    exact_mod_cast (show 1 ≤ d+1 by omega)
  have hpow : R^(((d+1:ℕ):ℝ)⁻¹) ≤ R := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hR he
  have hs' : s^(-(d:ℝ)⁻¹) ≤ 1 := by
    simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hs (neg_nonpos.mpr (inv_nonneg.mpr hd'.le))
  unfold shortRadius
  exact (mul_le_of_le_one_right (mul_nonneg (shortRadiusConstant_pos d).le
    (rpow_nonneg (zero_le_one.trans hR) _)) hs').trans (mul_le_mul_of_nonneg_left hpow (shortRadiusConstant_pos d).le)
set_option maxHeartbeats 1100000 in
theorem shortRadius_power {d : ℕ} (hd : 0 < d) {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    shortRadius d R s ^ d * (s * R^(((d+1:ℕ):ℝ)⁻¹)) = 2*shortProductCost d*R := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hc : shortRadiusConstant d ^ d = 2*shortProductCost d := by
    unfold shortRadiusConstant
    exact rpow_inv_natCast_pow (by positivity [shortProductCost_pos d]) hd.ne'
  have he : (-(d:ℝ)⁻¹)*(d:ℝ) = -1 := by field_simp
  have hsp : (s^(-(d:ℝ)⁻¹))^d = s⁻¹ := by
    rw [← rpow_natCast,← rpow_mul hs.le,he,rpow_neg_one]
  have hrp : (R^(((d+1:ℕ):ℝ)⁻¹))^d * R^(((d+1:ℕ):ℝ)⁻¹) = R := by
    rw [← pow_succ]
    exact rpow_inv_natCast_pow hR.le (by omega)
  unfold shortRadius
  rw [mul_pow,mul_pow,hc,hsp]
  calc
    _ = (2*shortProductCost d) *
        ((R^(((d+1:ℕ):ℝ)⁻¹))^d * R^(((d+1:ℕ):ℝ)⁻¹)) * (s*s⁻¹) := by ring
    _ = _ := by rw [hrp,mul_inv_cancel₀ hs.ne',mul_one]
set_option maxHeartbeats 1100000 in
theorem shortRadius_volume {d : ℕ} (hd : 0 < d) {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    R^(d+1) * shortRadius d R s ^ (d+1) =
      shortRadiusConstant d ^ (d+1) * R^(d+2) * s^(-((d+1:ℕ):ℝ)/(d:ℝ)) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he : (-(d:ℝ)⁻¹)*((d+1:ℕ):ℝ) = -((d+1:ℕ):ℝ)/(d:ℝ) := by ring
  have hsp : (s^(-(d:ℝ)⁻¹))^(d+1) = s^(-((d+1:ℕ):ℝ)/(d:ℝ)) := by
    rw [← rpow_natCast,← rpow_mul hs.le,he]
  unfold shortRadius
  rw [mul_pow,mul_pow,hsp,rpow_inv_natCast_pow hR.le (by omega)]
  rw [show R^(d+2)=R^(d+1)*R by rw [← pow_succ]]
  ring
end
end Matrices
end
section -- SectionBallBound
namespace Matrices
open Submodule Module MeasureTheory Metric
noncomputable section
set_option maxHeartbeats 1100000 in
theorem section_ball_bound {n : ℕ} (P : Submodule ℚ (Fin n → ℚ)) {d : ℕ}
    (hd : finrank ℚ P = d) {R : ℝ} (hR : 0 ≤ R) (hH : rationalHeight P ≤ R) :
    let S := {x : euclideanSpan P | x ∈ euclideanSection P ∧ ‖x‖ ≤ R}
    (S.ncard : ℝ) ≤ ((1+cellHeightCost d)*R)^d *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / rationalHeight P := by
  intro S
  let L := euclideanSection P
  have hr := latticeCellRadius_le_covolume L (fun x hx h0 => section_minimum P hx h0)
  change latticeCellRadius L ≤ cellHeightCost (finrank ℝ (euclideanSpan P)) * rationalHeight P at hr
  rw [euclideanSpan_finrank,hd] at hr
  have hb := (cosetRegion_ball L 0 volume (q := 1) (by norm_num) R).2
  have he : cosetRegion L 0 1 (closedBall 0 R) = S := by
    ext x
    simp only [cosetRegion,Set.mem_ofPred_eq,mem_closedBall,dist_zero_right,one_smul,zero_add]
    change (‖x‖ ≤ R ∧ ∃ z ∈ L,z=x) ↔ x ∈ L ∧ ‖x‖ ≤ R
    constructor
    · rintro ⟨hb,z,hz,rfl⟩
      exact ⟨hz,hb⟩
    · rintro ⟨hx,hb⟩
      exact ⟨hb,x,hx,rfl⟩
  rw [he,one_pow,one_mul] at hb
  have ht : R+1*latticeCellRadius L ≤ (1+cellHeightCost d)*R := by
    have hh := hr.trans (mul_le_mul_of_nonneg_left hH (cellHeightCost_nonneg d))
    linarith
  have hvol := measureReal_mono (μ := (volume : Measure (euclideanSpan P))) (closedBall_subset_closedBall ht)
    (isBounded_closedBall (x := (0:euclideanSpan P)) (r := (1+cellHeightCost d)*R)).measure_lt_top.ne
  have hm := hb.trans hvol
  have hradius : 0 ≤ (1+cellHeightCost d)*R := mul_nonneg (by linarith [cellHeightCost_nonneg d]) hR
  rw [measureReal_def,Measure.addHaar_closedBall volume _ hradius,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hradius _),
    volume_unit_ball_of_finrank ((euclideanSpan_finrank P).trans hd)] at hm
  rw [euclideanSpan_finrank,hd] at hm
  exact (le_div_iff₀ (rationalHeight_pos P)).mpr hm
end
end Matrices
end
section -- OrthogonalBallBound
namespace Matrices
open Submodule Module MeasureTheory Metric
noncomputable section
set_option maxHeartbeats 1100000 in
def orthogonalBallCost (n : ℕ) : ℝ :=
  (1+cellHeightCost (n-1))^(n-1) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin (n-1))) 1)
set_option maxHeartbeats 1100000 in
theorem primitive_orthogonal_ball_bound {n : ℕ} (w : Fin n → ℤ) (hw : PrimitiveVector w)
    {R : ℝ} (hR : 0 ≤ R) (hH : ‖euclideanIntVector w‖ ≤ R)
    (V : Finset (Fin n → ℤ))
    (hv : ∀ v ∈ V, dotProduct w v = 0 ∧ ‖euclideanIntVector v‖ ≤ R) :
    (V.card:ℝ) ≤ orthogonalBallCost n * R^(n-1) / ‖euclideanIntVector w‖ := by
  classical
  let P := integerHyperplane w
  let S := {x : euclideanSpan P | x ∈ euclideanSection P ∧ ‖x‖ ≤ R}
  have hf : S.Finite := finite_lattice_ball (euclideanSection P) R
  let : Fintype S := hf.fintype
  have hmem (v) (h : v ∈ V) : euclideanIntVector v ∈ euclideanSpan P := by
    rw [hw.real_hyperplane]
    apply (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr
    rw [inner_integer_vector]
    simp only [euclideanIntVector_apply]
    have he := (hv v h).1
    change (∑ i,w i*v i)=0 at he
    exact_mod_cast he
  let F : V → S := fun v => ⟨⟨euclideanIntVector v.val,hmem _ v.property⟩,
    ⟨mem_euclideanIntegerLattice_iff_vector.mpr ⟨v.val,rfl⟩,(hv _ v.property).2⟩⟩
  have hi : Function.Injective F := by
    intro v z he
    apply Subtype.ext
    ext i
    have he' := congrArg (fun x : S => x.val.val i) he
    exact Int.cast_injective (α := ℝ) (by simpa only [F,euclideanIntVector_apply] using he')
  have hS : Fintype.card S = S.ncard := (Nat.card_eq_fintype_card (α := S)).symm.trans (Nat.card_coe_set_eq S)
  have hb : (V.card:ℝ) ≤ S.ncard := by
    simpa only [Fintype.card_coe,hS] using
      (Nat.cast_le (α := ℝ)).mpr (Fintype.card_le_of_injective F hi)
  have hu := section_ball_bound P hw.hyperplane_finrank hR (hw.hyperplane_height.symm ▸ hH)
  change (S.ncard:ℝ) ≤ _ at hu
  rw [hw.hyperplane_height,mul_pow] at hu
  refine hb.trans (hu.trans_eq ?_)
  unfold orthogonalBallCost
  ring
end
end Matrices
end
section -- TupleResidue
namespace Matrices
open Matrix
noncomputable section
variable {I : Type*}
set_option maxHeartbeats 1100000 in
abbrev TupleCoord (k : I → ℕ) := Σ i, Fin (k i) × Fin (k i)
set_option maxHeartbeats 1100000 in
def tupleEquiv (k : I → ℕ) (R : Type*) :
    (∀ i, Matrix (Fin (k i)) (Fin (k i)) R) ≃ Matrix (TupleCoord k) Unit R where
  toFun A := Matrix.of fun z _ => A z.1 z.2.1 z.2.2
  invFun x i := Matrix.of fun j l => x ⟨i,j,l⟩ ()
  left_inv _ := rfl
  right_inv x := by ext z j; cases j; rfl
variable [Fintype I] {k : I → ℕ}
set_option maxHeartbeats 1100000 in
def tupleDenom (k : I → ℕ) : ℕ := 2 ^ (Fintype.card I + 1) * ∏ i, k i ^ k i
set_option maxHeartbeats 1100000 in
theorem tupleDenom_pos (k : I → ℕ) : 0 < tupleDenom k := by
  refine Nat.mul_pos (by positivity) (Finset.prod_pos fun i _ => ?_)
  cases k i with
  | zero => simp
  | succ n => positivity
set_option maxHeartbeats 1100000 in
def tupleDelta (k : I → ℕ) : ℝ := 1 - 1 / (tupleDenom k : ℝ)
set_option maxHeartbeats 1100000 in
theorem tupleDelta_lt_one (k : I → ℕ) : tupleDelta k < 1 :=
  sub_lt_self _ (one_div_pos.mpr (by exact_mod_cast tupleDenom_pos k))
set_option maxHeartbeats 1100000 in
def tupleBad (σ : ∀ i, Equiv.Perm (Fin (k i))) (p : ℕ) [Fact p.Prime] :
    Finset (Matrix (TupleCoord k) Unit (ZMod p)) := by
  classical
  exact Finset.univ.filter fun A => ¬ FrobeniusTuple σ ((tupleEquiv k (ZMod p)).symm A)
set_option maxHeartbeats 1100000 in
theorem mem_tupleBad_iff (σ : ∀ i, Equiv.Perm (Fin (k i))) {p : ℕ} [Fact p.Prime]
    (A : Matrix (TupleCoord k) Unit (ZMod p)) :
    A ∈ tupleBad σ p ↔ ¬ FrobeniusTuple σ ((tupleEquiv k (ZMod p)).symm A) := by
  classical
  simp [tupleBad]
set_option maxHeartbeats 1100000 in
theorem tupleBad_density (σ : ∀ i, Equiv.Perm (Fin (k i))) {p : ℕ} [Fact p.Prime]
    (hp : 2 * (∑ i, k i) ^ 2 ≤ p) :
    ((tupleBad σ p).card : ℝ) / (p:ℝ) ^ (Fintype.card (TupleCoord k) * Fintype.card Unit)
      ≤ tupleDelta k := by
  classical
  let E := tupleEquiv k (ZMod p)
  let G := {A : ∀ i, Matrix (Fin (k i)) (Fin (k i)) (ZMod p) // FrobeniusTuple σ A}
  let N := ∑ i, k i ^ 2
  have hn : Fintype.card (TupleCoord k) * Fintype.card Unit = N := by
    simp [TupleCoord,N,pow_two]
  have hc : Nat.card G + (tupleBad σ p).card ≤ p ^ N := by
    let f : G ⊕ ↥(tupleBad σ p) → Matrix (TupleCoord k) Unit (ZMod p) :=
      Sum.elim (fun x => E x.val) (fun y => y.val)
    have hne (x : G) (y : ↥(tupleBad σ p)) : E x.val ≠ y.val := by
      intro h
      have hy := (mem_tupleBad_iff σ y.val).mp y.property
      rw [← h] at hy
      exact hy (by simpa [E] using x.property)
    have hi : Function.Injective f := by
      rintro (x|x) (y|y) h
      · exact congrArg Sum.inl (Subtype.ext (E.injective h))
      · exact (hne x y h).elim
      · exact (hne y x h.symm).elim
      · exact congrArg Sum.inr (Subtype.ext h)
    have hh := Nat.card_le_card_of_injective f hi
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := ↥(tupleBad σ p)), Fintype.card_coe] at hh
    refine hh.trans_eq ?_
    change Nat.card (TupleCoord k → Unit → ZMod p) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, ← pow_mul, mul_comm, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, hn]
  have h1 : (Nat.card G : ℝ) + (tupleBad σ p).card ≤ (p:ℝ)^N := by exact_mod_cast hc
  have h2 : (p:ℝ)^N ≤ (tupleDenom k : ℝ) * Nat.card G := by
    exact_mod_cast frobenius_density σ hp
  have hd : (0:ℝ) < tupleDenom k := by exact_mod_cast tupleDenom_pos k
  have hq : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [hn, div_le_iff₀ (pow_pos hq N), tupleDelta, sub_mul, one_mul, one_div, inv_mul_eq_div]
  linarith only [h1,(div_le_iff₀ hd).mpr (h2.trans_eq (mul_comm _ _))]
end
end Matrices
end
section -- ResidueInterval
namespace Matrices
open Finset
set_option maxHeartbeats 1100000 in
theorem int_interval_card_le (s : Finset ℤ) {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ z ∈ s, a ≤ (z:ℝ) ∧ (z:ℝ) ≤ b) : (s.card : ℝ) ≤ b-a+1 := by
  have hc : s.card ≤ (Icc ⌈a⌉ ⌊b⌋).card := card_le_card (by
    intro z hz
    exact mem_Icc.mpr ⟨Int.ceil_le.mpr (hs z hz).1,Int.le_floor.mpr (hs z hz).2⟩)
  rw [Int.card_Icc,show ⌊b⌋+1-⌈a⌉ = ⌊b⌋-⌈a⌉+1 by omega] at hc
  have hb : (((⌊b⌋-⌈a⌉+1:ℤ).toNat : ℕ):ℝ) ≤ b-a+1 := by
    by_cases hz : 0 ≤ (⌊b⌋-⌈a⌉+1:ℤ)
    · have he : (((⌊b⌋-⌈a⌉+1:ℤ).toNat : ℕ):ℝ) = ((⌊b⌋-⌈a⌉+1:ℤ):ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hz
      rw [he]
      push_cast
      linarith [Int.floor_le b,Int.le_ceil a]
    · rw [Int.toNat_of_nonpos (by omega : (⌊b⌋-⌈a⌉+1:ℤ) ≤ 0)]
      simp only [Nat.cast_zero]
      linarith
  exact (Nat.cast_le (α := ℝ) |>.mpr hc).trans hb
set_option maxHeartbeats 1100000 in
theorem int_residue_card_le (s : Finset ℤ) (q : ℕ) (hq : 0 < q) (v : ℤ)
    {R : ℝ} (hR : 0 ≤ R) (hs : ∀ z ∈ s, |(z:ℝ)| ≤ R)
    (hv : ∀ z ∈ s, (z : ZMod q) = (v : ZMod q)) :
    (s.card : ℝ) ≤ 1+2*R/q := by
  classical
  let k : ℤ → ℤ := fun z => (z-v)/(q:ℤ)
  have he (z) (hz : z ∈ s) : (q:ℤ)*k z+v = z := by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub v z q).mp (hv z hz).symm
    have hh := Int.ediv_mul_cancel hd
    dsimp [k]
    rw [mul_comm (q:ℤ),hh]
    omega
  have hi : Set.InjOn k (s : Set ℤ) := by
    intro z hz w hw h
    rw [← he z hz,← he w hw,h]
  rw [← card_image_iff.mpr hi]
  have hqr : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hc := int_interval_card_le (s.image k)
    (a := (-R-(v:ℝ))/q) (b := (R-(v:ℝ))/q) (by gcongr; linarith) (by
      intro w hw
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
      have he' : (q:ℝ)*(k z:ℝ)+(v:ℝ) = (z:ℝ) := by exact_mod_cast he z hz
      rw [div_le_iff₀ hqr,le_div_iff₀ hqr]
      have hb := abs_le.mp (hs z hz)
      constructor <;> nlinarith)
  refine hc.trans_eq ?_
  field_simp
  ring
end Matrices
end
section -- ResidueBox
namespace Matrices
open Finset Matrix
set_option maxHeartbeats 1100000 in
theorem matrix_residue_box_card {α β : Type*} [Fintype α] [Fintype β] (q : ℕ) (hq : 0 < q)
    (r : Matrix α β (ZMod q)) (s : Finset (Matrix α β ℤ))
    (R : α → β → ℝ) (hR : ∀ i j, 0 ≤ R i j)
    (hs : ∀ A ∈ s, ∀ i j, |(A i j : ℝ)| ≤ R i j)
    (hr : ∀ A ∈ s, A.map (Int.castRingHom (ZMod q)) = r) :
    (s.card : ℝ) ≤ ∏ i, ∏ j, (1+2*R i j/q) := by
  classical
  let : NeZero q := ⟨by omega⟩
  let t (i : α) (j : β) : Finset ℤ := s.image fun A => A i j
  let F : s → ((i : α) → (j : β) → t i j) := fun A i j =>
    ⟨A.val i j,mem_image.mpr ⟨A.val,A.property,rfl⟩⟩
  have hi : Function.Injective F := by
    intro A B he
    apply Subtype.ext
    ext i j
    exact congrArg (fun f => (f i j).val) he
  have hc := Nat.cast_le (α := ℝ) |>.mpr (Fintype.card_le_of_injective F hi)
  simp only [Fintype.card_coe,Fintype.card_pi,Nat.cast_prod] at hc
  refine hc.trans ?_
  apply prod_le_prod (fun i _ => prod_nonneg fun j _ => Nat.cast_nonneg _)
  intro i _
  apply prod_le_prod (fun j _ => Nat.cast_nonneg _)
  intro j _
  apply int_residue_card_le (t i j) q hq ((r i j).val : ℤ) (hR i j)
  · intro z hz
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hz
    exact hs A hA i j
  · intro z hz
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hz
    have he := congrArg (fun M => M i j) (hr A hA)
    change (A i j : ZMod q) = r i j at he
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using he
end Matrices
end
section -- ResidueCRT
namespace Matrices
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 1100000 in
def residueCRTMap (q : ι → ℕ) (x : ZMod (∏ i,q i)) (i : ι) : ZMod (q i) :=
  ZMod.castHom (dvd_prod_of_mem q (mem_univ i)) (ZMod (q i)) x
set_option maxHeartbeats 1100000 in
omit [DecidableEq ι] in
@[simp] theorem residueCRTMap_intCast (q : ι → ℕ) (z : ℤ) (i : ι) :
    residueCRTMap q (z : ZMod (∏ i,q i)) i = (z : ZMod (q i)) :=
  map_intCast _ _
set_option maxHeartbeats 1100000 in
theorem residueCRTMap_bijective (q : ι → ℕ) (hq : ∀ i,q i ≠ 0)
    (hc : Pairwise fun i j => (q i).Coprime (q j)) : Function.Bijective (residueCRTMap q) := by
  let (i : ι) : NeZero (q i) := ⟨hq i⟩
  let : NeZero (∏ i,q i) := ⟨prod_ne_zero_iff.mpr (fun i _ => hq i)⟩
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro y
    let a := fun i => (y i).val
    let z := Nat.chineseRemainderOfFinset a q univ (fun i _ => hq i)
      (fun i _ j _ hij => hc hij)
    refine ⟨(z.val : ZMod (∏ i,q i)),?_⟩
    funext i
    change ZMod.castHom _ (ZMod (q i)) (z.val : ZMod (∏ i,q i)) = y i
    rw [map_natCast]
    have he := (ZMod.natCast_eq_natCast_iff z.val (a i) (q i)).mpr (z.property i (mem_univ i))
    simpa only [a,ZMod.natCast_zmod_val] using he
  · simp only [ZMod.card,Fintype.card_pi]
set_option maxHeartbeats 1100000 in
def residueCRTEquiv (q : ι → ℕ) (hq : ∀ i,q i ≠ 0)
    (hc : Pairwise fun i j => (q i).Coprime (q j)) : ZMod (∏ i,q i) ≃ ((i : ι) → ZMod (q i)) :=
  Equiv.ofBijective (residueCRTMap q) (residueCRTMap_bijective q hq hc)
set_option maxHeartbeats 1100000 in
def matrixCRTEquiv {α β : Type*} (q : ι → ℕ) (hq : ∀ i,q i ≠ 0)
    (hc : Pairwise fun i j => (q i).Coprime (q j)) :
    Matrix α β (ZMod (∏ i,q i)) ≃ ((i : ι) → Matrix α β (ZMod (q i))) where
  toFun A i j k := residueCRTEquiv q hq hc (A j k) i
  invFun A j k := (residueCRTEquiv q hq hc).symm (fun i => A i j k)
  left_inv A := by funext j k; exact (residueCRTEquiv q hq hc).symm_apply_apply _
  right_inv A := by
    funext i j k
    exact congrFun ((residueCRTEquiv q hq hc).apply_symm_apply (fun i => A i j k)) i
set_option maxHeartbeats 1100000 in
@[simp] theorem matrixCRTEquiv_intCast {α β : Type*} (q : ι → ℕ)
    (hq : ∀ i,q i ≠ 0) (hc : Pairwise fun i j => (q i).Coprime (q j))
    (A : Matrix α β ℤ) (i : ι) :
    matrixCRTEquiv q hq hc (A.map (Int.castRingHom (ZMod (∏ i,q i)))) i =
      A.map (Int.castRingHom (ZMod (q i))) := by
  ext j k
  exact residueCRTMap_intCast q (A j k) i
set_option maxHeartbeats 1100000 in
def allowedMatrixCRTEquiv {α β : Type*} (q : ι → ℕ) (hq : ∀ i,q i ≠ 0)
    (hc : Pairwise fun i j => (q i).Coprime (q j))
    (a : (i : ι) → Set (Matrix α β (ZMod (q i)))) :
    {A : Matrix α β (ZMod (∏ i,q i)) // ∀ i,matrixCRTEquiv q hq hc A i ∈ a i} ≃
      ((i : ι) → a i) where
  toFun A i := ⟨matrixCRTEquiv q hq hc A.val i,A.property i⟩
  invFun A := ⟨(matrixCRTEquiv q hq hc).symm (fun i => (A i).val),by
    intro i
    rw [Equiv.apply_symm_apply]
    exact (A i).property⟩
  left_inv A := by
    apply Subtype.ext
    exact (matrixCRTEquiv q hq hc).symm_apply_apply _
  right_inv A := by
    funext i
    apply Subtype.ext
    exact congrFun ((matrixCRTEquiv q hq hc).apply_symm_apply (fun i => (A i).val)) i
set_option maxHeartbeats 1100000 in
theorem allowedMatrixCRT_card {α β : Type*} [Fintype α] [Fintype β]
    (q : ι → ℕ) (hq : ∀ i,q i ≠ 0)
    (hc : Pairwise fun i j => (q i).Coprime (q j))
    (a : (i : ι) → Finset (Matrix α β (ZMod (q i)))) :
    Nat.card {A : Matrix α β (ZMod (∏ i,q i)) //
      ∀ i,matrixCRTEquiv q hq hc A i ∈ a i} = ∏ i,(a i).card := by
  have he : Nat.card ((i : ι) → (a i : Set (Matrix α β (ZMod (q i))))) = ∏ i,(a i).card := by
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_pi]
    apply prod_congr rfl
    intro i _
    exact Fintype.card_coe (a i)
  exact (Nat.card_congr (allowedMatrixCRTEquiv (α := α) (β := β) q hq hc
    (fun i => (a i : Set _)))).trans he
set_option maxHeartbeats 1100000 in
theorem allowedMatrixCRT_density {α β : Type*} [Fintype α] [Fintype β] (q : ι → ℕ) (hq : ∀ i,q i ≠ 0)
    (hc : Pairwise fun i j => (q i).Coprime (q j))
    (a : (i : ι) → Finset (Matrix α β (ZMod (q i))))
    {δ : ℝ} (hδ : ∀ i, (a i).card / (q i : ℝ)^((Fintype.card α*Fintype.card β)) ≤ δ) :
    (Nat.card {A : Matrix α β (ZMod (∏ i,q i)) //
      ∀ i,matrixCRTEquiv q hq hc A i ∈ a i} : ℝ) / (∏ i,q i : ℕ)^((Fintype.card α*Fintype.card β)) ≤
        δ^(Fintype.card ι) := by
  classical
  rw [allowedMatrixCRT_card q hq hc a]
  push_cast
  have he : (∏ i,(q i : ℝ))^((Fintype.card α*Fintype.card β)) = ∏ i,(q i : ℝ)^((Fintype.card α*Fintype.card β)) := by rw [prod_pow]
  rw [he,← prod_div_distrib]
  calc
    _ ≤ ∏ _i : ι,δ := prod_le_prod
      (fun i _ => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
      (fun i _ => hδ i)
    _ = _ := by simp
end
end Matrices
end
section -- PrimeProduct
namespace Matrices
open Finset
set_option maxHeartbeats 1100000 in
theorem exists_prime_product (P s : ℕ) (hP : 0 < P) :
    ∃ S : Finset ℕ, S.card = s ∧
      (∀ p ∈ S, Nat.Prime p ∧ P < p) ∧ ∏ p ∈ S,p ≤ (2^s*P)^s := by
  classical
  have hex (i : Fin s) : ∃ p, Nat.Prime p ∧ 2^i.val*P < p ∧ p ≤ 2*(2^i.val*P) :=
    Nat.exists_prime_lt_and_le_two_mul _ (by positivity)
  choose p hp hlo hhi using hex
  have hmono : StrictMono p := by
    intro i j hij
    have he : 2*(2^i.val*P) ≤ 2^j.val*P := by
      rw [← mul_assoc,← pow_succ']
      exact Nat.mul_le_mul_right P (Nat.pow_le_pow_right (by decide) hij)
    exact (hhi i).trans_lt (he.trans_lt (hlo j))
  refine ⟨univ.image p,?_,?_,?_⟩
  · rw [card_image_of_injective _ hmono.injective,card_univ,Fintype.card_fin]
  · intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    refine ⟨hp i,lt_of_le_of_lt ?_ (hlo i)⟩
    exact le_mul_of_one_le_left hP.le (Nat.one_le_pow _ _ (by decide))
  · rw [prod_image hmono.injective.injOn]
    calc
      _ ≤ ∏ _i : Fin s, (2^s*P) := by
        apply prod_le_prod'
        intro i _
        refine (hhi i).trans ?_
        rw [← mul_assoc,← pow_succ']
        exact Nat.mul_le_mul_right P (Nat.pow_le_pow_right (by decide) i.isLt)
      _ = _ := by simp
end Matrices
end
section -- PrimeBudget
namespace Matrices
open Finset Real
set_option maxHeartbeats 1100000 in
theorem exists_prime_log_budget (P s : ℕ) (hP : 0 < P) :
    ∃ S : Finset ℕ, S.card=s ∧ (∀ p∈S,Nat.Prime p ∧ P<p) ∧
      log (∏ p∈S,p : ℕ) ≤ (s:ℝ)^2*log (2*(P:ℝ)) := by
  obtain ⟨S,hs,hpr,hprod⟩ := exists_prime_product P s hP
  refine ⟨S,hs,hpr,?_⟩
  have hP' : (0:ℝ) < P := Nat.cast_pos.mpr hP
  have hS : (0:ℝ) < (∏ p∈S,p : ℕ) := by
    exact_mod_cast prod_pos fun p hp => (hpr p hp).1.pos
  have hb : ((∏ p∈S,p : ℕ):ℝ) ≤ (((2:ℝ)^s*P)^s) := by exact_mod_cast hprod
  refine (log_le_log hS hb).trans ?_
  rw [log_pow,log_mul (by positivity) hP'.ne',log_pow,log_mul (by norm_num) hP'.ne']
  by_cases hs0 : s = 0
  · simp [hs0]
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs0
  have hl : 0 ≤ log (P:ℝ) := log_nonneg (by exact_mod_cast hP)
  have hm : 0 ≤ ((s:ℝ)^2-s)*log (P:ℝ) :=
    mul_nonneg (by nlinarith) hl
  nlinarith only [hm]
set_option maxHeartbeats 1100000 in
theorem exists_prime_power_budget (P s : ℕ) (hP : 0 < P) {T δ : ℝ} (hT : 0 < T)
    (hbudget : (s:ℝ)^2*log (2*(P:ℝ)) ≤ δ*log T) :
    ∃ S : Finset ℕ, S.card=s ∧ (∀ p∈S,Nat.Prime p ∧ P<p) ∧
      ((∏ p∈S,p : ℕ):ℝ) ≤ T^δ := by
  obtain ⟨S,hs,hpr,hlog⟩ := exists_prime_log_budget P s hP
  refine ⟨S,hs,hpr,?_⟩
  have hS : (0:ℝ) < (∏ p∈S,p : ℕ) := by
    exact_mod_cast prod_pos fun p hp => (hpr p hp).1.pos
  calc
    _ = exp (log ((∏ p∈S,p : ℕ):ℝ)) := (exp_log hS).symm
    _ ≤ exp (δ*log T) := exp_le_exp.mpr (hlog.trans hbudget)
    _ = T^δ := by rw [rpow_def_of_pos hT]; congr 1; ring
end Matrices
end
section -- PrimeSqrtBudget
namespace Matrices
open Real Finset
set_option maxHeartbeats 1100000 in
theorem exists_prime_sqrt_budget (P : ℕ) (hP : 0 < P) {T : ℝ} (hT : 0 < T)
    (hlog : 16*log (2*(P:ℝ)) ≤ log T) :
    ∃ S : Finset ℕ, (∀ p∈S,Nat.Prime p ∧ P<p) ∧
      sqrt (log T/(4*log (2*(P:ℝ))))/2 ≤ (S.card:ℝ) ∧
      ((∏ p∈S,p : ℕ):ℝ) ≤ T^((1:ℝ)/4) := by
  have hL : 0 < log (2*(P:ℝ)) := log_pos (by exact_mod_cast (show 1 < 2*P by omega))
  let L := log (2*(P:ℝ))
  let x := sqrt (log T/(4*L))
  let s := ⌊x⌋₊
  have hL' : 0 < L := hL
  have hlog0 : 0 ≤ log T := le_trans (by positivity) hlog
  have hx0 : 0 ≤ x := sqrt_nonneg _
  have hratio : 0 ≤ log T/(4*L) := div_nonneg hlog0 (by positivity)
  have hx2 : 2 ≤ x := by
    apply (le_sqrt (by norm_num) hratio).mpr
    exact (le_div_iff₀ (by dsimp [L]; positivity)).mpr (by dsimp [L]; nlinarith)
  have hs : (s:ℝ) ≤ x := Nat.floor_le hx0
  have hl : x-1 < (s:ℝ) := by
    have h := Nat.lt_floor_add_one x
    dsimp [s]
    linarith
  have hs2 : (s:ℝ)^2*L ≤ log T/4 := by
    have he : x^2*L = log T/4 := by
      dsimp [x]
      rw [sq_sqrt hratio]
      field_simp [hL'.ne']
    have he' : (s:ℝ)^2 ≤ x^2 := sq_le_sq₀ (Nat.cast_nonneg _) hx0 |>.mpr hs
    exact (mul_le_mul_of_nonneg_right he' (by dsimp [L]; positivity)).trans_eq he
  obtain ⟨S,hS,hpr,hprod⟩ := exists_prime_power_budget P s hP hT (δ := (1:ℝ)/4)
    (by simpa [L,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hs2)
  refine ⟨S,hpr,?_,hprod⟩
  rw [hS]
  change x/2 ≤ (s:ℝ)
  linarith
end Matrices
end
section -- PrimeDecay
namespace Matrices
open Real Finset
set_option maxHeartbeats 1100000 in
theorem natural_power_decay {δ x c : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    {s : ℕ} (hs : c*x ≤ (s:ℝ)) : δ^s ≤ exp (log δ*c*x) := by
  rw [← rpow_natCast,rpow_def_of_pos hδ]
  apply exp_le_exp.mpr
  have h := mul_le_mul_of_nonpos_left hs (log_neg hδ hδ1).le
  nlinarith only [h]
set_option maxHeartbeats 1100000 in
theorem prime_sqrt_decay (P : ℕ) (hP : 0 < P) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {T : ℝ}, 0 < T → 16*log (2*(P:ℝ)) ≤ log T →
      ∃ S : Finset ℕ, (∀ p∈S,Nat.Prime p ∧ P<p) ∧
        ((∏ p∈S,p : ℕ):ℝ) ≤ T^((1:ℝ)/4) ∧ δ^S.card ≤ exp (-c*sqrt (log T)) := by
  let L := log (2*(P:ℝ))
  have hL : 0 < L := log_pos (by exact_mod_cast (show 1 < 2*P by omega))
  have hsqrt : 0 < sqrt L := sqrt_pos.mpr hL
  refine ⟨-log δ/(4*sqrt L),div_pos (neg_pos.mpr (log_neg hδ hδ1)) (by positivity),?_⟩
  intro T hT hl
  obtain ⟨S,hpr,hcard,hprod⟩ := exists_prime_sqrt_budget P hP hT hl
  refine ⟨S,hpr,hprod,?_⟩
  have hlog : 0 ≤ log T := le_trans (by dsimp [L] at hL; positivity) hl
  have he : sqrt (log T/(4*L))/2 = (1/(4*sqrt L))*sqrt (log T) := by
    rw [sqrt_div hlog,sqrt_mul (by norm_num)]
    rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num : 0 ≤ (2:ℝ))]
    field_simp
  have hcard' : (1/(4*sqrt L))*sqrt (log T) ≤ (S.card:ℝ) := by
    rw [← he]
    exact hcard
  refine (natural_power_decay hδ hδ1 hcard').trans_eq ?_
  congr 1
  ring
end Matrices
end
section -- TupleBoxDecay
open Real Matrix Finset
namespace Matrices
variable {I : Type*} [Fintype I]
set_option maxHeartbeats 1100000 in
def tuplePrimeThreshold (k : I → ℕ) := 2 * (∑ i, k i) ^ 2 + 1
set_option maxHeartbeats 1100000 in
theorem tupleDelta_pos (k : I → ℕ) : 0 < tupleDelta k := by
  have hd : 1 < tupleDenom k := by
    have h : 0 < ∏ i, k i ^ k i := by
      apply Finset.prod_pos
      intro i _
      cases k i with
      | zero => simp
      | succ n => positivity
    have h1 : 1 < 2 ^ (Fintype.card I + 1) := Nat.one_lt_pow (by omega) (by decide)
    exact h1.trans_le (Nat.le_mul_of_pos_right _ h)
  have he : (1:ℝ) < tupleDenom k := by exact_mod_cast hd
  exact sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_one he |>.trans_eq one_div_one)
end Matrices
end
section -- EntryDiagonalResidue
namespace Matrices
open Matrix
noncomputable section
set_option maxHeartbeats 1100000 in
theorem surjective_density_le {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (f : A →+ B) (hf : Function.Surjective f)
    (s : Finset A) (t : Finset B) (h : ∀ a ∈ s, f a ∈ t) :
    (s.card : ℝ) / Fintype.card A ≤ (t.card : ℝ) / Fintype.card B := by
  classical
  choose g hg using hf
  let e : ↥s × B → ↥t × A := fun x => (⟨f x.1.val,h _ x.1.property⟩,x.1.val + g x.2)
  have he : Function.Injective e := by
    rintro ⟨⟨a,ha⟩,b⟩ ⟨⟨c,hc⟩,d⟩ h₁
    have h₂ : f a = f c := congrArg (fun y => y.1.val) h₁
    have h₃ : a + g b = c + g d := congrArg Prod.snd h₁
    have h₄ := congrArg f h₃
    rw [map_add,map_add,hg,hg,h₂] at h₄
    obtain rfl := add_left_cancel h₄
    obtain rfl := add_right_cancel h₃
    rfl
  have hh := Fintype.card_le_of_injective e he
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at hh
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hh
variable {r : ℕ} (m : Fin r → ℕ)
set_option maxHeartbeats 1100000 in
def entryDiagonalMap (p : ℕ) :
    Matrix (FlagEntry (flagLevel m)) Unit (ZMod p) →+ Matrix (TupleCoord m) Unit (ZMod p) where
  toFun x := Matrix.of fun z _ => x ⟨(orderedBlockIndex m ⟨z.1,z.2.1⟩,
    orderedBlockIndex m ⟨z.1,z.2.2⟩),by simp [flagLevel]⟩ ()
  map_zero' := rfl
  map_add' _ _ := rfl
set_option maxHeartbeats 1100000 in
def entryColumn {J : Type*} (x : J → ℤ) := Matrix.of fun j (_ : Unit) => x j
set_option maxHeartbeats 1100000 in
def entryDiagonal (v : FlagEntry (flagLevel m) → ℤ) : FlagDiagonal m ℤ :=
  fun i => orderedBlocks m (entryMat (flagLevel m) v) i i
set_option maxHeartbeats 1100000 in
theorem entryDiagonalMap_cast (p : ℕ) (v : FlagEntry (flagLevel m) → ℤ) :
    entryDiagonalMap m p ((entryColumn v).map (Int.castRingHom (ZMod p))) =
      tupleEquiv m (ZMod p) (fun i => (entryDiagonal m v i).map (Int.castRingHom (ZMod p))) := by
  ext ⟨i,j,l⟩ _
  have hh : flagLevel m (orderedBlockIndex m ⟨i,j⟩) ≤ flagLevel m (orderedBlockIndex m ⟨i,l⟩) :=
    by simp [flagLevel]
  change _ = (Int.castRingHom (ZMod p)) (entryMat (flagLevel m) v
    (orderedBlockIndex m ⟨i,j⟩) (orderedBlockIndex m ⟨i,l⟩))
  rw [entryMat,Matrix.of_apply,dif_pos hh]
  rfl
set_option maxHeartbeats 1100000 in
theorem entryDiagonalMap_surjective (p : ℕ) [NeZero p] :
    Function.Surjective (entryDiagonalMap m p) := by
  intro x
  obtain ⟨v,hv⟩ := flagEntry_lift m ((tupleEquiv m (ZMod p)).symm x)
  refine ⟨(entryColumn v).map (Int.castRingHom (ZMod p)),?_⟩
  rw [entryDiagonalMap_cast,← Equiv.eq_symm_apply]
  funext i
  simpa only [entryDiagonal,smul_zero,add_zero] using hv 0 i
set_option maxHeartbeats 1100000 in
def entryBad (σ : ∀ i, Equiv.Perm (Fin (m i))) (p : ℕ) [Fact p.Prime] :
    Finset (Matrix (FlagEntry (flagLevel m)) Unit (ZMod p)) := by
  classical
  exact Finset.univ.filter fun A => entryDiagonalMap m p A ∈ tupleBad σ p
set_option maxHeartbeats 1100000 in
private theorem card_column (J : Type*) [Fintype J] [DecidableEq J] (p : ℕ) [NeZero p] :
    Fintype.card (Matrix J Unit (ZMod p)) = p ^ (Fintype.card J * Fintype.card Unit) := by
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (J → Unit → ZMod p) = _
  rw [Nat.card_fun,Nat.card_fun,Nat.card_zmod,← pow_mul,mul_comm,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
set_option maxHeartbeats 1100000 in
theorem entryBad_density (σ : ∀ i, Equiv.Perm (Fin (m i))) {p : ℕ} [Fact p.Prime]
    (hp : 2 * (∑ i, m i) ^ 2 ≤ p) :
    ((entryBad m σ p).card : ℝ) / (p:ℝ) ^ (Fintype.card (FlagEntry (flagLevel m)) * Fintype.card Unit)
      ≤ tupleDelta m := by
  classical
  have hh := surjective_density_le _ (entryDiagonalMap_surjective m p)
    (entryBad m σ p) (tupleBad σ p) (fun a ha => (Finset.mem_filter.mp ha).2)
  rw [card_column,card_column,Nat.cast_pow,Nat.cast_pow] at hh
  exact hh.trans (tupleBad_density σ hp)
end
end Matrices
end
section -- EntryBadCRT
namespace Matrices
open Matrix Real Finset
variable {r : ℕ} (m : Fin r → ℕ)
set_option maxHeartbeats 800000 in
theorem entry_bad_crt {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    (hp : ∀ j, (q j).Prime) (hq : ∀ j, 2 * (∑ i, m i) ^ 2 ≤ q j)
    (hc : Pairwise fun i j => (q i).Coprime (q j)) :
    ∃ B : Finset (Matrix (FlagEntry (flagLevel m)) Unit (ZMod (∏ j,q j))),
      (B.card : ℝ) / (∏ j,q j : ℕ) ^ Fintype.card (FlagEntry (flagLevel m)) ≤
        ((∏ i,(m i).factorial : ℕ) : ℝ) * tupleDelta m ^ Fintype.card ι ∧
      ∀ v, ¬ FullJointGalois m (fun i => (entryDiagonal m v i).charpoly) →
        (entryColumn v).map (Int.castRingHom (ZMod (∏ j,q j))) ∈ B := by
  classical
  have hp' (j : ι) : Fact (q j).Prime := ⟨hp j⟩
  have hn (j : ι) : q j ≠ 0 := (hp j).ne_zero
  let Q := ∏ j,q j
  have hQ : 0 < Q := prod_pos fun j _ => (hp j).pos
  let : NeZero Q := ⟨hQ.ne'⟩
  let G := ∀ i, Equiv.Perm (Fin (m i))
  let t (σ : G) : Finset (Matrix (FlagEntry (flagLevel m)) Unit (ZMod Q)) :=
    univ.filter (fun A => ∀ j,matrixCRTEquiv q hn hc A j ∈ entryBad m σ (q j))
  refine ⟨univ.biUnion t,?_,?_⟩
  · have hb (σ : G) : ((t σ).card : ℝ) / (Q : ℝ) ^ Fintype.card (FlagEntry (flagLevel m))
        ≤ tupleDelta m ^ Fintype.card ι := by
      have hh := allowedMatrixCRT_density q hn hc (fun j => entryBad m σ (q j))
        (fun j => entryBad_density m σ (hq j))
      rw [Fintype.card_unit,Nat.mul_one,Nat.card_eq_fintype_card] at hh
      rw [Fintype.card_subtype] at hh
      exact hh
    have hu : ((univ.biUnion t).card : ℝ) ≤ ∑ σ, ((t σ).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    have hG : Fintype.card G = ∏ i,(m i).factorial := by
      simp [G,Fintype.card_pi,Fintype.card_perm]
    refine le_trans (div_le_div_of_nonneg_right hu (by positivity)) ?_
    rw [Finset.sum_div]
    exact (sum_le_sum (fun σ _ => hb σ)).trans_eq (by
      rw [sum_const,nsmul_eq_mul,card_univ,hG])
  · intro v hv
    by_contra hh
    apply hv
    apply full_joint_galois_of_frobenius
    intro σ
    have hbad : (entryColumn v).map (Int.castRingHom (ZMod Q)) ∉ t σ :=
      fun h => hh (mem_biUnion.mpr ⟨σ,mem_univ _,h⟩)
    simp only [t,mem_filter,mem_univ,true_and,not_forall] at hbad
    obtain ⟨j,hj⟩ := hbad
    refine ⟨q j,hp' j,?_⟩
    rw [matrixCRTEquiv_intCast] at hj
    by_contra hu
    apply hj
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [entryDiagonalMap_cast,mem_tupleBad_iff,Equiv.symm_apply_apply]
    exact hu
set_option maxHeartbeats 1100000 in
theorem entry_bad_decay :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : ℝ}, 0 < S → 16 * log (2 * (tuplePrimeThreshold m : ℝ)) ≤ log S →
      ∃ (Q : ℕ) (B : Finset (Matrix (FlagEntry (flagLevel m)) Unit (ZMod Q))),
        0 < Q ∧ (Q : ℝ) ≤ S ^ ((1:ℝ)/4) ∧
        (B.card : ℝ) / (Q : ℝ) ^ Fintype.card (FlagEntry (flagLevel m)) ≤
          ((∏ i,(m i).factorial : ℕ) : ℝ) * exp (-c * sqrt (log S)) ∧
        ∀ v, ¬ FullJointGalois m (fun i => (entryDiagonal m v i).charpoly) →
          (entryColumn v).map (Int.castRingHom (ZMod Q)) ∈ B := by
  classical
  obtain ⟨c,hc,h⟩ := prime_sqrt_decay (tuplePrimeThreshold m) (Nat.succ_pos _)
    (tupleDelta_pos m) (tupleDelta_lt_one m)
  refine ⟨c,hc,fun {S} hS hl => ?_⟩
  obtain ⟨P,hP,hq,hd⟩ := h hS hl
  let q : ↥P → ℕ := Subtype.val
  have hp (j : ↥P) : (q j).Prime := (hP j j.property).1
  have hm (j : ↥P) : 2 * (∑ i, m i) ^ 2 ≤ q j :=
    le_trans (Nat.le_succ _) (hP j j.property).2.le
  have hpair : Pairwise fun i j => (q i).Coprime (q j) :=
    fun i j hij => (Nat.coprime_primes (hp i) (hp j)).mpr (Subtype.val_injective.ne hij)
  have hprod : ∏ j, q j = ∏ p ∈ P, p := by simpa [q] using Finset.prod_attach P id
  obtain ⟨B,hB,hv⟩ := entry_bad_crt m q hp hm hpair
  refine ⟨_,B,prod_pos (fun j _ => (hp j).pos),by rwa [hprod],?_,hv⟩
  rw [Fintype.card_coe] at hB
  exact hB.trans (mul_le_mul_of_nonneg_left hd (by positivity))
end Matrices
end
section -- ResidueCells
namespace Matrices
open Module Submodule MeasureTheory Metric
open scoped Pointwise
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (L : Submodule ℤ E) (x : ι → E) {q T : ℝ} {K : Set E}
set_option maxHeartbeats 1100000 in
def residueRegion (q : ℝ) (K : Set E) := ⋃ i, cosetRegion L (x i) q K
set_option maxHeartbeats 1100000 in
def distinctResidues (q : ℝ) : Prop :=
  ∀ i j, ∀ z ∈ L, x i - x j = q • z → i = j
variable [FiniteDimensional ℝ E] [DiscreteTopology L]
set_option maxHeartbeats 1100000 in
theorem residueRegion_finite (hq : 0 < q) (hk : Bornology.IsBounded K) :
    (residueRegion L x q K).Finite :=
  Set.finite_iUnion fun i => cosetRegion_finite L (x i) hq hk
set_option maxHeartbeats 1100000 in
theorem residueRegion_card (hq : 0 < q) (hk : Bornology.IsBounded K)
    (hx : distinctResidues L x q) :
    (residueRegion L x q K).ncard = ∑ i, (cosetRegion L (x i) q K).ncard := by
  rw [residueRegion, Set.ncard_iUnion_of_finite (fun i => cosetRegion_finite L (x i) hq hk),
    finsum_eq_sum_of_fintype]
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro y ⟨_,u,hu,heu⟩ ⟨_,v,hv,hev⟩
  apply hij
  refine hx i j (v-u) (L.sub_mem hv hu) ?_
  rw [smul_sub, sub_eq_sub_iff_add_eq_add]
  exact (heu.trans hev.symm).trans (add_comm _ _)
variable [MeasurableSpace E] [BorelSpace E] [IsZLattice ℝ L]
    (μ : Measure E) [μ.IsAddHaarMeasure]
set_option maxHeartbeats 1100000 in
theorem residueRegion_convex (hk : Bornology.IsBounded K) (hc : Convex ℝ K)
    (hi : closedBall 0 1 ⊆ K) (hq : 0 < q) (ht : q*latticeCellRadius L ≤ T)
    (hx : distinctResidues L x q) :
    let θ := (Fintype.card ι : ℝ) / q ^ finrank ℝ E
    θ * (T-q*latticeCellRadius L)^finrank ℝ E * μ.real K / ZLattice.covolume L μ ≤
      ((residueRegion L x q (T • K)).ncard : ℝ) ∧
    ((residueRegion L x q (T • K)).ncard : ℝ) ≤
      θ * (T+q*latticeCellRadius L)^finrank ℝ E * μ.real K / ZLattice.covolume L μ := by
  have hp := ZLattice.covolume_pos L μ
  have h₁ := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (cosetRegion_convex L (x i) μ hk hc hi hq ht).1)
  have h₂ := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (cosetRegion_convex L (x i) μ hk hc hi hq ht).2)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Finset.sum_mul] at h₁ h₂
  dsimp only
  rw [residueRegion_card L x hq (hk.smul₀ T) hx, Nat.cast_sum]
  constructor
  · field_simp
    linarith only [h₁]
  · field_simp
    linarith only [h₂]
end Matrices
end
section -- EntryResidueUpper
namespace Matrices
open Matrix Module MeasureTheory Metric
open scoped Pointwise
variable {ι : Type} [Fintype ι] (e : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
set_option maxHeartbeats 1100000 in
theorem entry_residue_upper {q : ℕ} (hq : 0 < q)
    (B : Finset (Matrix ι Unit (ZMod q))) {T : ℝ} (ht : q*latticeCellRadius (entryLattice e) ≤ T)
    (s : Set (ι → ℤ)) (hs : ∀ v ∈ s, ‖e (intPoint v)‖ ≤ T)
    (hb : ∀ v ∈ s, (entryColumn v).map (Int.castRingHom (ZMod q)) ∈ B) :
    s.Finite ∧ (s.ncard : ℝ) ≤
      ((B.card : ℝ) / (q:ℝ) ^ Fintype.card ι) * (2*T)^Fintype.card ι *
      volume.real (closedBall (0 : EuclideanSpace ℝ ι) 1) / |LinearMap.det e.toLinearMap| := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let L := entryLattice e
  let K := closedBall (0 : EuclideanSpace ℝ ι) 1
  let y (a : ↥B) : ι → ℤ := fun i => (a.val i ()).val
  let x (a : ↥B) := e (intPoint (y a))
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have ht' : 0 ≤ T := (mul_nonneg hq'.le (latticeCellRadius_nonneg _)).trans ht
  have hx : distinctResidues L x q := by
    intro a b z hz h
    obtain ⟨w,rfl⟩ := (mem_entryLattice e).mp hz
    unfold x at h
    rw [← map_sub,← map_smul] at h
    have hu := e.injective h
    apply Subtype.ext
    ext i j
    cases j
    have hj : (y a i : ℝ) - y b i = q * (w i : ℝ) :=
      congrArg (fun z : EuclideanSpace ℝ ι => z i) hu
    have hk : y a i - y b i = (q:ℤ) * w i := by exact_mod_cast hj
    have hm := (ZMod.intCast_eq_intCast_iff_dvd_sub (y b i) (y a i) q).mpr ⟨w i,hk⟩
    simpa [y] using hm.symm
  let f (z : ι → ℤ) := e (intPoint z)
  have hsub : f '' s ⊆ residueRegion L x q (T • K) := by
    rintro _ ⟨v,hv,rfl⟩
    let a : ↥B := ⟨_,hb v hv⟩
    have hu (i : ι) : (q:ℤ) ∣ v i - y a i := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simp [y,a,entryColumn]
    choose z hz using hu
    apply Set.mem_iUnion.mpr
    refine ⟨a,?_,e (intPoint z),(mem_entryLattice e).mpr ⟨z,rfl⟩,?_⟩
    · rw [show K = closedBall (0 : EuclideanSpace ℝ ι) 1 from rfl,
        _root_.smul_closedBall _ _ zero_le_one,smul_zero,Real.norm_eq_abs,abs_of_nonneg ht',
        mul_one,mem_closedBall,dist_zero_right]
      exact hs _ hv
    · unfold f x
      rw [← map_smul,← map_add]
      apply congrArg e
      ext i
      have hh : (v i : ℝ) - y a i = q * (z i : ℝ) := by exact_mod_cast hz i
      change (y a i : ℝ) + q * (z i : ℝ) = v i
      linarith
  have hfin := residueRegion_finite L x hq' ((isBounded_closedBall (x := 0) (r := 1)).smul₀ T)
  have hf : Function.Injective f := e.injective.comp intPoint_injective
  refine ⟨(hfin.subset hsub).of_finite_image hf.injOn,?_⟩
  have hcard := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_image_of_injective s hf] at hcard
  have hh := (residueRegion_convex L x volume (K := K) isBounded_closedBall
    (convex_closedBall _ _) (Set.Subset.refl _) hq' ht hx).2
  rw [Fintype.card_coe,finrank_euclideanSpace,entryLattice_covolume] at hh
  refine (Nat.cast_le.mpr hcard).trans (hh.trans ?_)
  have hle : T + q*latticeCellRadius L ≤ 2*T := by unfold L; linarith
  have hpos := latticeCellRadius_nonneg L
  gcongr
end Matrices
end
section -- SectionShortGenerators
namespace Matrices
open Submodule Module
variable {n : ℕ} (P : Submodule ℚ (Fin n → ℚ))
set_option maxHeartbeats 1100000 in
theorem section_short_generators :
    let d := finrank ℚ P
    let B := (d:ℝ) * 2^d * (2^d * successive (euclideanSection P) (d-1))
    rationalSection P = span ℤ {z : Fin n → ℤ | z ∈ rationalSection P ∧ ‖euclideanIntVector z‖ ≤ B} := by
  intro d B
  let S := {z : Fin n → ℤ | z ∈ rationalSection P ∧ ‖euclideanIntVector z‖ ≤ B}
  have he (v : Fin n → ℤ) : euclideanIntVector v ∈ euclideanSpan P ↔ v ∈ rationalSection P := by
    change euclideanCoordinates n ((euclideanCoordinates n).symm (castRealVec n v)) ∈
      realSpan P ↔ castRatVec _ v ∈ P
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact rationalToReal_mem_realSpan P
  obtain ⟨v,w,u,h,hv,hs⟩ := euclideanSection_reduced P
  have hh := h.norm_le_last hv
  rw [hs] at hh
  let f := (((euclideanCoordinates n).symm.toLinearMap.restrictScalars ℤ).comp (castRealVec n))
  have hi : Function.Injective f := by
    intro x y heq
    have hu : castRealVec n x = castRealVec n y := (euclideanCoordinates n).symm.injective heq
    funext j
    apply Int.cast_injective (α := ℝ)
    simpa using congrFun hu j
  have hsub : euclideanSection P ≤ (Submodule.map f (span ℤ S)).comap
      ((euclideanSpan P).subtype.restrictScalars ℤ) := by
    rw [← hs]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hm : v i ∈ euclideanSection P := hs ▸ subset_span (Set.mem_range_self i)
    obtain ⟨z,hz⟩ := euclideanSection_integral P hm
    have heq : (v i).val = euclideanIntVector z := by
      ext j
      exact (hz j).trans (castRealVec_apply z j).symm
    refine ⟨z,subset_span ?_,heq.symm⟩
    exact ⟨(he z).mp (heq ▸ (v i).property), by rw [← heq]; exact hh i⟩
  apply le_antisymm _ (span_le.mpr fun _ hz => hz.1)
  intro z hz
  let x : euclideanSpan P := ⟨euclideanIntVector z,(he z).mpr hz⟩
  have hx : x ∈ euclideanSection P := by
    change euclideanCoordinates n (euclideanIntVector z) ∈ realIntegerLattice n
    rw [euclideanIntVector,ContinuousLinearEquiv.apply_symm_apply]
    exact mem_realIntegerLattice.mpr ⟨z,rfl⟩
  obtain ⟨y,hy,hzy⟩ := hsub hx
  have hyz : y = z := hi (show f y = f z from hzy)
  rwa [← hyz]
end Matrices
end
section -- LineEntryMinimum
namespace Matrices
open Matrix Submodule Module
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
def embedRow (i : Fin n) : (Fin n → ℤ) →ₗ[ℤ] Matrix (Fin n) (Fin n) ℤ where
  toFun z := Matrix.of fun j k => if i = j then z k else 0
  map_add' x y := by ext j k; by_cases h : i = j <;> simp [h]
  map_smul' c x := by ext j k; by_cases h : i = j <;> simp [h]
set_option maxHeartbeats 1100000 in
theorem line_short_generators (v : Fin n → ℤ) (P : Submodule ℚ (Fin n → ℚ))
    (hP : ∀ z, z ∈ rationalSection P ↔ dotProduct z v = 0)
    (A : Matrix (Fin n) (Fin n) ℤ) (ha : ∃ m : ℤ,A *ᵥ v = m • v) :
    let d := finrank ℚ P
    let B := max 1 ((d:ℝ) * 2^d * (2^d * successive (euclideanSection P) (d-1)))
    A ∈ span ℤ {Y : Matrix (Fin n) (Fin n) ℤ |
      (∃ m : ℤ,Y *ᵥ v = m • v) ∧ frob (Y.map (Int.castRingHom ℝ)) ≤ n*B} := by
  intro d B
  let S := span ℤ {Y : Matrix (Fin n) (Fin n) ℤ |
    (∃ m : ℤ,Y *ᵥ v = m • v) ∧ frob (Y.map (Int.castRingHom ℝ)) ≤ n*B}
  have hb : 1 ≤ B := le_max_left _ _
  have hb' := zero_le_one.trans hb
  have hh (Y : Matrix (Fin n) (Fin n) ℤ) (hy : ∃ m : ℤ,Y *ᵥ v = m • v)
      (hz : ∀ i j, |(Y i j : ℝ)| ≤ B) : Y ∈ S := by
    refine subset_span ⟨hy,?_⟩
    have hu := frob_le_of_entries (A := Y.map (Int.castRingHom ℝ)) hb' hz
    simpa only [Fintype.card_fin,← sq,Real.sqrt_sq (Nat.cast_nonneg _)] using hu
  have hi : (1 : Matrix (Fin n) (Fin n) ℤ) ∈ S := by
    apply hh 1 ⟨1,by simp⟩
    intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply,h,hb,hb']
  have hr (i : Fin n) : rationalSection P ≤ S.comap (embedRow i) := by
    rw [section_short_generators P]
    apply span_le.mpr
    intro z hz
    change embedRow i z ∈ S
    apply hh
    · refine ⟨0,?_⟩
      funext j
      rw [zero_smul,Pi.zero_apply,mulVec,dotProduct]
      by_cases h : i = j
      · simpa only [embedRow,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,h,
          ite_true,dotProduct] using (hP z).mp hz.1
      · simp [embedRow,h]
    · intro j k
      by_cases h : i = j
      · have hk : |(z k : ℝ)| ≤ ‖euclideanIntVector z‖ := by
          simpa only [Real.norm_eq_abs, show euclideanIntVector z k = (z k : ℝ) from
            castRealVec_apply z k] using PiLp.norm_apply_le (euclideanIntVector z) k
        simpa [embedRow,h] using (show |(z k : ℝ)| ≤ B from hk.trans (hz.2.trans (le_max_right (1:ℝ) _)))
      · simp [embedRow,h,hb']
  obtain ⟨m,hm⟩ := ha
  let Y := A - m • (1 : Matrix (Fin n) (Fin n) ℤ)
  have hy : Y *ᵥ v = 0 := by
    unfold Y
    rw [Matrix.sub_mulVec,smul_mulVec,one_mulVec,hm,sub_self]
  have hde : Y = ∑ i,embedRow i (Y.row i) := by
    ext j k
    simp [Matrix.sum_apply,embedRow]
  have hym : Y ∈ S := by
    rw [hde]
    apply S.sum_mem
    intro i _
    exact hr i ((hP _).mpr (congrFun hy i))
  exact (S.sub_mem_iff_left (S.smul_mem m hi)).mp hym
end
end Matrices
namespace Matrices
open Matrix Submodule Module
noncomputable section
variable {n r : ℕ} (l : Fin n → Fin r) (γ : GL (Fin n) ℤ)
set_option maxHeartbeats 1100000 in
def conjugatedEntry : Matrix (Fin n) (Fin n) ℤ →ₗ[ℤ] (FlagEntry l → ℤ) where
  toFun A a := ((γ⁻¹).val * A * γ.val) a.val.1 a.val.2
  map_add' A B := by funext a; simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' c A := by funext a; simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,Pi.smul_apply,RingHom.id_apply]
set_option maxHeartbeats 1100000 in
@[simp] theorem conjugatedEntry_flagIntMatrix (v : FlagEntry l → ℤ) :
    conjugatedEntry l γ (flagIntMatrix l γ v) = v := by
  funext a
  change ((γ⁻¹).val * flagIntMatrix l γ v * γ.val) a.val.1 a.val.2 = _
  simp only [flagIntMatrix, ← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
  simp only [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
  simp [entryMat,a.property]
set_option maxHeartbeats 1100000 in
theorem flagIntMatrix_conjugatedEntry (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j,l j < l i → ((γ⁻¹).val * A * γ.val) i j = 0) :
    flagIntMatrix l γ (conjugatedEntry l γ A) = A := by
  have he : entryMat l (conjugatedEntry l γ A) = (γ⁻¹).val * A * γ.val := by
    ext i j
    by_cases hij : l i ≤ l j
    · simp [entryMat,hij,conjugatedEntry]
    · rw [h i j (lt_of_not_ge hij)]; simp [entryMat,hij]
  rw [flagIntMatrix,he,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Units.mul_inv,Matrix.one_mul,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
set_option maxHeartbeats 1100000 in
def entryPoint (e : EuclideanSpace ℝ (FlagEntry l) ≃L[ℝ] EuclideanSpace ℝ (FlagEntry l)) :
    (FlagEntry l → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (FlagEntry l) where
  toFun v := e (intPoint v)
  map_add' a b := by rw [← map_add]; congr 1; ext i; simp [intPoint]
  map_smul' c a := by
    rw [RingHom.id_apply,← map_zsmul]
    congr 1
    ext i
    simp [intPoint]
set_option maxHeartbeats 1100000 in
theorem line_entry_successive (v : Fin n → ℤ) (P : Submodule ℚ (Fin n → ℚ))
    (hP : ∀ z, z ∈ rationalSection P ↔ dotProduct z v = 0)
    (hγ : ∀ A : Matrix (Fin n) (Fin n) ℤ,
      (∃ m : ℤ,A *ᵥ v = m • v) ↔ ∀ i j,l j < l i → ((γ⁻¹).val * A * γ.val) i j = 0)
    (e : EuclideanSpace ℝ (FlagEntry l) ≃L[ℝ] EuclideanSpace ℝ (FlagEntry l))
    (he : ∀ z, ‖e (intPoint z)‖ = frob ((flagIntMatrix l γ z).map (Int.castRingHom ℝ)))
    (hn : 0 < Fintype.card (FlagEntry l)) :
    let d := finrank ℚ P
    successive (entryLattice e) (Fintype.card (FlagEntry l) - 1) ≤
      n * max 1 ((d:ℝ) * 2^d * (2^d * successive (euclideanSection P) (d-1))) := by
  intro d
  let B := (n:ℝ) * max 1 ((d:ℝ) * 2^d * (2^d * successive (euclideanSection P) (d-1)))
  let E := EuclideanSpace ℝ (FlagEntry l)
  let U := span ℝ {x : E | x ∈ entryLattice e ∧ ‖x‖ ≤ B}
  let f := (entryPoint l e).comp (conjugatedEntry l γ)
  let S := {Y : Matrix (Fin n) (Fin n) ℤ |
    (∃ m : ℤ,Y *ᵥ v = m • v) ∧ frob (Y.map (Int.castRingHom ℝ)) ≤ B}
  have hsub : span ℤ S ≤ (U.restrictScalars ℤ).comap f := by
    apply span_le.mpr
    intro A hA
    change e (intPoint (conjugatedEntry l γ A)) ∈ U
    refine subset_span ⟨(mem_entryLattice e).mpr ⟨_,rfl⟩,?_⟩
    rw [he,flagIntMatrix_conjugatedEntry l γ A ((hγ A).mp hA.1)]
    exact hA.2
  have htop : U = ⊤ := by
    apply top_unique
    rw [← (show span ℝ (entryLattice e : Set E) = ⊤ from IsZLattice.span_top)]
    apply span_le.mpr
    intro x hx
    obtain ⟨z,rfl⟩ := (mem_entryLattice e).mp hx
    have hz : ∃ m : ℤ,flagIntMatrix l γ z *ᵥ v = m • v := by
      apply (hγ _).mpr
      intro i j hij
      simp only [flagIntMatrix, ← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
      simp only [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
      simp [entryMat,hij.not_ge]
    have hu := hsub (line_short_generators v P hP _ hz)
    change e (intPoint (conjugatedEntry l γ (flagIntMatrix l γ z))) ∈ U at hu
    rwa [conjugatedEntry_flagIntMatrix] at hu
  unfold successive
  refine csInf_le ⟨0,fun _ h => h.1⟩ ⟨mul_nonneg (Nat.cast_nonneg _) (le_max_of_le_left zero_le_one),?_⟩
  change _ ≤ finrank ℝ U
  rw [htop,finrank_top,finrank_euclideanSpace]
  omega
end
end Matrices
namespace Matrices
open Matrix Real MeasureTheory Metric
set_option maxHeartbeats 1100000 in
theorem flag_bad_entry_upper {r : ℕ} (m : Fin r → ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : ℝ}, 0 < S → 16 * log (2 * (tuplePrimeThreshold m : ℝ)) ≤ log S →
      ∀ (e : EuclideanSpace ℝ (FlagEntry (flagLevel m)) ≃L[ℝ]
          EuclideanSpace ℝ (FlagEntry (flagLevel m))) {T : ℝ},
      S ^ ((1:ℝ)/4) * latticeCellRadius (entryLattice e) ≤ T →
      ∀ (s : Set (FlagEntry (flagLevel m) → ℤ)),
      (∀ v ∈ s, ‖e (intPoint v)‖ ≤ T) →
      (∀ v ∈ s, ¬ FullJointGalois m (fun i => (entryDiagonal m v i).charpoly)) →
      s.Finite ∧ (s.ncard : ℝ) ≤
        ((∏ i,(m i).factorial : ℕ) : ℝ) * exp (-c * sqrt (log S)) *
        (2*T)^Fintype.card (FlagEntry (flagLevel m)) *
        volume.real (closedBall (0 : EuclideanSpace ℝ (FlagEntry (flagLevel m))) 1) /
        |LinearMap.det e.toLinearMap| := by
  obtain ⟨c,hc,h⟩ := entry_bad_decay m
  refine ⟨c,hc,fun {S} hS hl e {T} ht s hs ha => ?_⟩
  obtain ⟨q,B,hq,hq',hd,hb⟩ := h hS hl
  have hp := latticeCellRadius_nonneg (entryLattice e)
  have ht' := (mul_le_mul_of_nonneg_right hq' hp).trans ht
  have ht0 : 0 ≤ T := (mul_nonneg (by positivity) hp).trans ht
  obtain ⟨hf,hu⟩ := entry_residue_upper e hq B ht' s hs (fun v hv => hb v (ha v hv))
  refine ⟨hf,hu.trans ?_⟩
  gcongr
end Matrices
end
section -- LineEntryData
namespace Matrices
open Matrix Submodule Module
noncomputable section
variable {n : ℕ} {v : Fin n → ℤ}
set_option maxHeartbeats 1100000 in
theorem PrimitiveVector.line_map_le (hv : PrimitiveVector v) (A : Matrix (Fin n) (Fin n) ℤ) :
    (integerLine v).map (A.map (Int.castRingHom ℚ)).toLin' ≤ integerLine v ↔
      ∃ m : ℤ,A *ᵥ v = m • v := by
  rw [map_le_iff_le_comap,integerLine,span_le,Set.singleton_subset_iff]
  change A.map (Int.castRingHom ℚ) *ᵥ castRatVec (Fin n) v ∈ integerLine v ↔ _
  rw [← castRatVec_mulVec]
  change A *ᵥ v ∈ rationalSection (integerLine v) ↔ _
  rw [integerLine,hv.section_span,mem_span_singleton]
  exact exists_congr (fun _ => eq_comm)
set_option maxHeartbeats 1100000 in
theorem mem_hyperplane_section (z : Fin n → ℤ) :
    z ∈ rationalSection (integerHyperplane v) ↔ dotProduct z v = 0 := by
  rw [mem_rationalSection,mem_integerHyperplane,dotProduct_comm,dotProduct]
  change (∑ i,(v i:ℚ)*(z i:ℚ))=0 ↔ _
  norm_cast
set_option maxHeartbeats 1100000 in
def lineLastFactor (n : ℕ) :=
  (n:ℝ) * max 1 (((n-1 : ℕ):ℝ) * 2^(n-1) * 2^(n-1))
set_option maxHeartbeats 1100000 in
def cellLastFactor (D : ℕ) := (D:ℝ) * ((D:ℝ) * 2^D * 2^D)
set_option maxHeartbeats 1100000 in
theorem line_entry_radius (hn : 2 ≤ n) (hv : PrimitiveVector v)
    (l : Fin n → Fin 2) (γ : GL (Fin n) ℤ)
    (hγ : ∀ A : Matrix (Fin n) (Fin n) ℤ,
      (∃ m : ℤ,A *ᵥ v = m • v) ↔ ∀ i j,l j < l i → ((γ⁻¹).val * A * γ.val) i j = 0)
    (e : EuclideanSpace ℝ (FlagEntry l) ≃L[ℝ] EuclideanSpace ℝ (FlagEntry l))
    (he : ∀ z, ‖e (intPoint z)‖ = frob ((flagIntMatrix l γ z).map (Int.castRingHom ℝ))) :
    latticeCellRadius (entryLattice e) ≤
      cellLastFactor (Fintype.card (FlagEntry l)) * lineLastFactor n * orthogonalLastMinimum v := by
  let i : Fin n := ⟨0,by omega⟩
  have hp : 0 < Fintype.card (FlagEntry l) := Fintype.card_pos_iff.mpr ⟨⟨(i,i),le_rfl⟩⟩
  have hh := line_entry_successive l γ v _ (mem_hyperplane_section (v := v)) hγ e he hp
  dsimp only at hh
  rw [hv.hyperplane_finrank,show n - 1 - 1 = n - 2 by omega] at hh
  have hm : 1 ≤ orthogonalLastMinimum v :=
    one_le_section_successive _ (by rw [hv.hyperplane_finrank]; omega)
  let a := ((n-1 : ℕ):ℝ) * 2^(n-1) * 2^(n-1)
  have he' : successive (entryLattice e) (Fintype.card (FlagEntry l)-1) ≤
      lineLastFactor n * orthogonalLastMinimum v := by
    refine hh.trans ?_
    unfold lineLastFactor
    rw [mul_assoc (n:ℝ),← mul_assoc _ (2^(_ : ℕ) : ℝ) (successive _ _)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hm
    · exact mul_le_mul_of_nonneg_right (le_max_right _ a) (zero_le_one.trans hm)
  rw [latticeCellRadius,finrank_euclideanSpace]
  rw [mul_assoc (cellLastFactor _) (lineLastFactor _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he' (by unfold cellLastFactor; positivity))
  simp only [cellLastFactor,mul_assoc,le_refl]
variable (m : Fin 2 → ℕ)
set_option maxHeartbeats 1100000 in
theorem line_entry_card (hm : m 0 = 1) :
    Fintype.card (FlagEntry (flagLevel m)) = (∑ i,m i)^2 - (∑ i,m i) + 1 := by
  rw [flagEntry_card (flagLevel_fiber m), upperPair_sum (fun i j => m i * m j)]
  simp [Finset.sum_filter,Fin.sum_univ_two,hm]
  have hsq : 1 + m 1 ≤ (1 + m 1)^2 := by nlinarith
  omega
set_option maxHeartbeats 1100000 in
theorem line_flag_coordinates (hm : m 0 = 1)
    {w : Fin (∑ i,m i) → ℤ} (hw : PrimitiveVector w) :
    ∃ γ : GL (Fin (∑ i,m i)) ℤ, HasFlagColumns m γ (flagExtension (fun _ : Fin 1 => integerLine w)) ∧
      ∀ A : OrderedSquare m ℤ, (∃ k : ℤ,A *ᵥ w = k • w) ↔
        ∀ i j,flagLevel m j < flagLevel m i → ((γ⁻¹).val * A * γ.val) i j = 0 := by
  let F : Fin 1 → RatSpace (∑ i,m i) := fun _ => integerLine w
  have h0 : castRatVec _ w ≠ 0 := by
    intro he
    exact hw.ne_zero (castRatVec_injective (he.trans (map_zero _).symm))
  have hs : flagSteps m ⊥ F := by
    intro i
    rw [Subsingleton.elim i (0 : Fin 1)]
    change (⊥ : RatSpace (∑ i,m i)) ≤ integerLine w ∧
      finrank ℚ (integerLine w) = finrank ℚ (⊥ : RatSpace (∑ i,m i)) + m 0
    exact ⟨bot_le,by rw [integerLine,finrank_span_singleton h0,finrank_bot,zero_add,hm]⟩
  obtain ⟨γ,hγ⟩ := flagExtension_columns F hs
  have hh : ∀ i : Fin 3, span ℚ ((fun j k => (γ k j : ℚ)) ''
      {j | (flagLevel m j).val < i.val}) = flagEndpoints F i :=
    fun j => (hγ j).trans (flagExtension_at F j)
  refine ⟨γ,hγ,fun A => ?_⟩
  rw [← adapted_conjugate_iff _ γ _ hh,← hw.line_map_le A]
  constructor
  · intro h i
    cases i using Fin.lastCases with
    | last => rw [flagEndpoints_last]; exact le_top
    | cast j =>
      cases j using Fin.cases with
      | zero => rw [Fin.castSucc_zero,flagEndpoints_zero,Submodule.map_bot]
      | succ k => rw [flagEndpoints_inner]; exact h
  · intro h
    simpa only [flagEndpoints_inner,F] using h (Fin.castSucc (Fin.succ (0:Fin 1)))
end
end Matrices
namespace Matrices
open Matrix Module Submodule Polynomial
set_option maxHeartbeats 1100000 in
def FullLineGalois (n : ℕ) (p : ℚ[X]) : Prop :=
  ∃ f : Fin 2 → ℚ[X], (f 0).Monic ∧ (f 0).natDegree = 1 ∧
    (f 1).Monic ∧ (f 1).natDegree = n-1 ∧ p = f 0 * f 1 ∧
    RationalFullGalois ![1,n-1] f
set_option maxHeartbeats 1100000 in
theorem FullLineGalois.unique_line {n : ℕ} (hn : 3 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℚ} (h : FullLineGalois n A.charpoly) :
    ∃! W : RatSpace n, finrank ℚ W = 1 ∧ W.map A.toLin' ≤ W := by
  obtain ⟨f,hf,hd,hg,he,hc,hs⟩ := h
  have hmf : ∀ i,(f i).Monic ∧ (f i).natDegree = (![1,n-1] : Fin 2 → ℕ) i := by
    intro i
    fin_cases i
    · exact ⟨hf,hd⟩
    · exact ⟨hg,he⟩
  have hi := hs.irreducible hmf 1 (show 0 < n-1 by omega)
  have hc' : IsCoprime (f 0) (f 1) := by
    apply IsCoprime.symm
    apply hi.coprime_iff_not_dvd.mpr
    intro hu
    have := natDegree_le_of_dvd hu hf.ne_zero
    omega
  have hchar := (Matrix.charpoly_toLin' A).trans hc
  let W := LinearMap.ker (aeval A.toLin' (f 0))
  have hw : finrank ℚ W = 1 := (primary_kernel_finrank hc' hchar).trans hd
  refine ⟨W,⟨hw,map_le_iff_le_comap.mpr (fun x hx => maps_ker_aeval _ _ x hx)⟩,?_⟩
  rintro U ⟨hu,ha⟩
  apply Submodule.eq_of_le_of_finrank_le _ (by rw [hu,hw])
  intro x hx
  by_cases h0 : x = 0
  · rw [h0]; exact W.zero_mem
  have hu' : span ℚ ({x} : Set (Fin n → ℚ)) = U :=
    Submodule.eq_of_le_of_finrank_le (span_le.mpr (Set.singleton_subset_iff.mpr hx)) (by
      rw [hu,finrank_span_singleton h0])
  have hy : A.toLin' x ∈ span ℚ ({x} : Set (Fin n → ℚ)) :=
    by rw [hu']; exact ha ⟨x,hx,rfl⟩
  obtain ⟨c,hc₀⟩ := mem_span_singleton.mp hy
  have eval0 : A.toLin'.charpoly.eval c = 0 := by
    apply (smul_eq_zero.mp (show A.toLin'.charpoly.eval c • x = 0 from ?_)).resolve_right h0
    rw [← Module.End.aeval_apply_of_mem_apply_eq_smul hc₀.symm,LinearMap.aeval_self_charpoly]
    rfl
  rw [hchar,eval_mul] at eval0
  have hne : (f 1).eval c ≠ 0 := by
    intro hz
    have hdv := dvd_iff_isRoot.mpr (show (f 1).IsRoot c from hz)
    have hh := natDegree_le_of_dvd
      (((irreducible_X_sub_C c).associated_of_dvd hi hdv).symm.dvd)
      (irreducible_X_sub_C c).ne_zero
    rw [natDegree_X_sub_C] at hh
    omega
  change aeval A.toLin' (f 0) x = 0
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul hc₀.symm,(mul_eq_zero.mp eval0).resolve_right hne,zero_smul]
end Matrices
end
section -- LineEntryChart
namespace Matrices
open Matrix Module Submodule Polynomial MeasureTheory Metric Real
noncomputable section
set_option maxHeartbeats 1100000 in
def lineCellFactor (n : ℕ) := cellLastFactor (n^2-n+1) * lineLastFactor n
set_option maxHeartbeats 1100000 in
theorem lineCellFactor_nonneg (n : ℕ) : 0 ≤ lineCellFactor n := by
  unfold lineCellFactor cellLastFactor lineLastFactor
  positivity
set_option maxHeartbeats 1100000 in
theorem line_entry_chart {n : ℕ} (hn : 2 ≤ n) (m : Fin 2 → ℕ)
    (hm : m 0 = 1) (hs : ∑ i,m i = n)
    (v : Fin n → ℤ) (hv : PrimitiveVector v) :
    ∃ (e : EuclideanSpace ℝ (FlagEntry (flagLevel m)) ≃L[ℝ] EuclideanSpace ℝ (FlagEntry (flagLevel m)))
      (f : Matrix (Fin n) (Fin n) ℤ → FlagEntry (flagLevel m) → ℤ),
      |LinearMap.det e.toLinearMap| = ‖euclideanIntVector v‖^n ∧
      latticeCellRadius (entryLattice e) ≤ lineCellFactor n * orthogonalLastMinimum v ∧
      Set.InjOn f {A | ∃ k : ℤ,A *ᵥ v = k • v} ∧
      ∀ A, (∃ k : ℤ,A *ᵥ v = k • v) →
        ‖e (intPoint (f A))‖ = frob (A.map (Int.castRingHom ℝ)) ∧
        (FullJointGalois m (fun i => (entryDiagonal m (f A) i).charpoly) →
          FullLineGalois n (A.map (Int.castRingHom ℚ)).charpoly) := by
  subst n
  let F : Fin 1 → RatSpace (∑ i,m i) := fun _ => integerLine v
  obtain ⟨γ,hγ,ha⟩ := line_flag_coordinates m hm hv
  let R := qrUpper (integralGLMap _ γ).val
  let A := flagEntryTransport (flagLevel m) R R⁻¹
  have hn' : 1 + m 1 = ∑ i,m i := by rw [Fin.sum_univ_two,hm]
  have hm' : ∀ i, 0 < m i := by
    intro i
    fin_cases i
    · change 0 < m 0; omega
    · change 0 < m 1; omega
  have hdet : |LinearMap.det A.toEuclideanLin| = ‖euclideanIntVector v‖^(∑ i,m i) := by
    rw [toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin]
    apply (flagEntry_chain_det m γ (flagExtension F) hγ).trans
    rw [chainHeight,Fintype.prod_unique]
    change rationalHeight (flagExtension F (Fin.succ (0:Fin 1)).val) ^ (m 0 + m 1) = _
    rw [flagExtension_inner,show F 0 = integerLine v by rfl,hv.line_height,hm,hn']
  have hp : 0 < ‖euclideanIntVector v‖ := (rationalHeight_pos _).trans_eq hv.line_height
  have hu := abs_ne_zero.mp (hdet.trans_ne (pow_pos hp _).ne')
  let e := (A.toEuclideanLin.equivOfDetNeZero hu).toContinuousLinearEquiv
  have he (z) : ‖e (intPoint z)‖ =
      frob ((flagIntMatrix (flagLevel m) γ z).map (Int.castRingHom ℝ)) :=
    (flagIntMatrix_norm (flagLevel_mono m) γ z).symm
  let f := conjugatedEntry (flagLevel m) γ
  have hf (Y : OrderedSquare m ℤ) (hy : ∃ k : ℤ,Y *ᵥ v = k • v) :
      flagIntMatrix (flagLevel m) γ (f Y) = Y :=
    flagIntMatrix_conjugatedEntry _ _ _ ((ha Y).mp hy)
  refine ⟨e,f,hdet,?_,?_,?_⟩
  · have hh := line_entry_radius hn hv _ γ ha e he
    rw [line_entry_card m hm] at hh
    exact hh
  · exact fun Y hY Z hZ h => (hf Y hY).symm.trans
      ((congrArg (flagIntMatrix (flagLevel m) γ) h).trans (hf Z hZ))
  · intro Y hY
    refine ⟨by rw [he,hf Y hY],fun hg => ?_⟩
    let g (i) := (entryDiagonal m (f Y) i).charpoly.map (Int.castRingHom ℚ)
    have hd (i) : (g i).natDegree = m i := by
      unfold g
      rw [(Matrix.charpoly_monic _).natDegree_map,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
    have hn1 : m 1 = (∑ i,m i) - 1 := by omega
    have hme : (![1,(∑ i,m i)-1] : Fin 2 → ℕ) = m := by
      funext i
      fin_cases i
      · exact hm.symm
      · exact hn1.symm
    refine ⟨g,(Matrix.charpoly_monic _).map _,(hd 0).trans hm,(Matrix.charpoly_monic _).map _,
      (hd 1).trans hn1,?_,?_⟩
    · rw [Matrix.charpoly_map,← hf Y hY,flagEntry_charpoly m hm',Fin.prod_univ_two,Polynomial.map_mul]
      rfl
    · rw [hme]
      exact ⟨_,fun _ => rfl,hg⟩
end
end Matrices
end
section -- LineSieve
namespace Matrices
open Matrix Module Submodule MeasureTheory Metric Real
noncomputable section
set_option maxHeartbeats 1100000 in
def lineSizes (n : ℕ) : Fin 2 → ℕ := ![1,n-1]
set_option maxHeartbeats 1100000 in
def lineSieveCost (n : ℕ) : ℝ :=
  ((∏ i,(lineSizes n i).factorial : ℕ) : ℝ) *
    volume.real (closedBall (0 : EuclideanSpace ℝ (FlagEntry (flagLevel (lineSizes n)))) 1) *
    2^(n^2-n+1)
set_option maxHeartbeats 1100000 in
theorem lineSieveCost_nonneg (n : ℕ) : 0 ≤ lineSieveCost n := by
  unfold lineSieveCost
  positivity
set_option maxHeartbeats 1100000 in
theorem bad_line_matrix_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S T : ℝ}, 0 < S →
      16 * log (2 * (tuplePrimeThreshold (lineSizes n) : ℝ)) ≤ log S →
      ∀ v : Fin n → ℤ, PrimitiveVector v →
      S ^ ((1:ℝ)/4) * (lineCellFactor n * orthogonalLastMinimum v) ≤ T →
      ∀ s : Set (Matrix (Fin n) (Fin n) ℤ),
      (∀ A ∈ s, ∃ k : ℤ,A *ᵥ v = k • v) →
      (∀ A ∈ s, frob (A.map (Int.castRingHom ℝ)) ≤ T) →
      (∀ A ∈ s, ¬ FullLineGalois n (A.map (Int.castRingHom ℚ)).charpoly) →
      s.Finite ∧ (s.ncard : ℝ) ≤ lineSieveCost n * T^(n^2-n+1) *
        exp (-c * sqrt (log S)) / ‖euclideanIntVector v‖^n := by
  let m := lineSizes n
  have hm : m 0 = 1 := rfl
  have hm' : ∑ i,m i = n := by
    rw [Fin.sum_univ_two]
    change 1 + (n-1) = n
    omega
  obtain ⟨c,hc,h⟩ := flag_bad_entry_upper m
  refine ⟨c,hc,fun {S T} hS hl v hv ht s hs hb ha => ?_⟩
  obtain ⟨e,f,hd,hr,hf,he⟩ := line_entry_chart hn m hm hm' v hv
  have hi : Set.InjOn f s := hf.mono (show s ⊆ {A | ∃ k : ℤ,A *ᵥ v = k • v} from hs)
  have ht' := (mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hS.le ((1:ℝ)/4))).trans ht
  obtain ⟨hfin,hu⟩ := h hS hl e ht' (f '' s) (by
    rintro _ ⟨A,hA,rfl⟩
    exact (he A (hs A hA)).1.trans_le (hb A hA)) (by
    rintro _ ⟨A,hA,rfl⟩ hg
    exact ha A hA ((he A (hs A hA)).2 hg))
  have hdim : Fintype.card (FlagEntry (flagLevel m)) = n^2-n+1 :=
    (line_entry_card m hm).trans (congrArg (fun x : ℕ => x^2-x+1) hm')
  rw [hi.ncard_image,hd,hdim,mul_pow] at hu
  refine ⟨hfin.of_finite_image hi,hu.trans_eq ?_⟩
  unfold lineSieveCost
  dsimp only [m]
  ring
set_option maxHeartbeats 1100000 in
theorem int_vector_shell_card {n : ℕ} {R : ℝ} (hR : 1 ≤ R)
    (V : Finset (Fin n → ℤ)) (hv : ∀ v ∈ V, ‖euclideanIntVector v‖ ≤ 2*R) :
    (V.card : ℝ) ≤ (5*R)^n := by
  classical
  let f : (Fin n → ℤ) ↪ Matrix (Fin n) Unit ℤ :=
    ⟨entryColumn,fun _ _ h => funext (fun i => congrArg (fun Y : Matrix (Fin n) Unit ℤ => Y i ()) h)⟩
  have hh := matrix_residue_box_card 1 (by decide) 0 (V.map f)
    (fun _ _ => 2*R) (by intros; positivity) (by
      intro A hA i j
      obtain ⟨v,hv',rfl⟩ := Finset.mem_map.mp hA
      change |(v i : ℝ)| ≤ _
      have hm := PiLp.norm_apply_le (euclideanIntVector v) i
      rw [Real.norm_eq_abs,show euclideanIntVector v i = (v i : ℝ) from castRealVec_apply v i] at hm
      exact hm.trans (hv v hv')) (fun _ _ => Subsingleton.elim _ _)
  simp only [Finset.card_map,Fintype.card_unit,pow_one,Nat.cast_one,div_one,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin] at hh
  exact hh.trans (pow_le_pow_left₀ (by positivity) (by linarith) n)
set_option maxHeartbeats 1100000 in
theorem sieve_small_minimum {S ρ T C M : ℝ} (hS : 0 < S) (hρ : 0 ≤ ρ)
    (hC : 0 ≤ C) (hCS : C ≤ S ^ ((1:ℝ)/4)) (hM : M ≤ ρ * sqrt S) (ht : ρ * S ≤ T) :
    S ^ ((1:ℝ)/4) * (C * M) ≤ T := by
  have hh : S ^ ((1:ℝ)/4) * S ^ ((1:ℝ)/4) = sqrt S := by
    rw [← Real.rpow_add hS,sqrt_eq_rpow]
    norm_num
  calc
    _ ≤ S ^ ((1:ℝ)/4) * (C * (ρ * sqrt S)) := by gcongr
    _ ≤ S ^ ((1:ℝ)/4) * (S ^ ((1:ℝ)/4) * (ρ * sqrt S)) := by gcongr
    _ = ρ * S := by rw [← mul_assoc,hh]; nlinarith [congrArg (fun x => ρ*x) (Real.sq_sqrt hS.le)]
    _ ≤ _ := ht
set_option maxHeartbeats 1100000 in
theorem bad_line_shell {n : ℕ} (hn : 2 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S T ρ R : ℝ}, 0 < S → 0 ≤ ρ → 1 ≤ R → ρ * S ≤ T →
      16 * log (2 * (tuplePrimeThreshold (lineSizes n) : ℝ)) ≤ log S →
      lineCellFactor n ≤ S ^ ((1:ℝ)/4) →
      ∀ V : Finset (Fin n → ℤ),
      (∀ v ∈ V, PrimitiveVector v) →
      (∀ v ∈ V, R ≤ ‖euclideanIntVector v‖ ∧ ‖euclideanIntVector v‖ ≤ 2*R) →
      (∀ v ∈ V, orthogonalLastMinimum v ≤ ρ * sqrt S) →
      ∀ s : (Fin n → ℤ) → Set (Matrix (Fin n) (Fin n) ℤ),
      (∀ v ∈ V, ∀ A ∈ s v, ∃ k : ℤ,A *ᵥ v = k • v) →
      (∀ v ∈ V, ∀ A ∈ s v, frob (A.map (Int.castRingHom ℝ)) ≤ T) →
      (∀ v ∈ V, ∀ A ∈ s v, ¬ FullLineGalois n (A.map (Int.castRingHom ℚ)).charpoly) →
      (∑ v ∈ V, ((s v).ncard : ℝ)) ≤
        5^n * lineSieveCost n * T^(n^2-n+1) * exp (-c * sqrt (log S)) := by
  obtain ⟨c,hc,h⟩ := bad_line_matrix_bound hn
  refine ⟨c,hc,fun {S T ρ R} hS hρ hR ht hl hC V hv hV hM s hs hb ha => ?_⟩
  let Y := lineSieveCost n * T^(n^2-n+1) * exp (-c * sqrt (log S))
  have hT := (mul_nonneg hρ hS.le).trans ht
  have hY : 0 ≤ Y := by have := lineSieveCost_nonneg n; unfold Y; positivity
  have hR' := zero_lt_one.trans_le hR
  have hh (v) (hmem : v ∈ V) : ((s v).ncard : ℝ) ≤ Y / R^n := by
    have hu := h hS hl v (hv v hmem) (sieve_small_minimum hS hρ (lineCellFactor_nonneg _) hC
      (hM v hmem) ht) (s v) (hs v hmem) (hb v hmem) (ha v hmem)
    exact hu.2.trans (div_le_div_of_nonneg_left hY (by positivity)
      (pow_le_pow_left₀ hR'.le (hV v hmem).1 n))
  refine (Finset.sum_le_sum hh).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (int_vector_shell_card hR V (fun v h => (hV v h).2))
    (div_nonneg hY (by positivity))).trans_eq ?_
  rw [mul_pow,mul_assoc,mul_div_cancel₀ _ (pow_pos hR' n).ne']
  unfold Y
  ring
end
end Matrices
end
section -- IntegerHarmonic
namespace Matrices
open Finset
noncomputable section
set_option maxHeartbeats 1100000 in
theorem integer_harmonic_bound {n : ℕ} (hn : 2 ≤ n)
    (V : Finset (Fin n → ℤ)) {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ v ∈ V, v ≠ 0 ∧ ‖euclideanIntVector v‖ ≤ R) :
    ∑ v ∈ V, ‖euclideanIntVector v‖⁻¹ ≤ 4*5^n*R^(n-1) := by
  classical
  have hnorm (v : Fin n → ℤ) (h0 : v ≠ 0) : 1 ≤ ‖euclideanIntVector v‖ := by
    apply euclidean_integer_minimum
    · change euclideanCoordinates n (euclideanIntVector v) ∈ realIntegerLattice n
      rw [euclideanIntVector,ContinuousLinearEquiv.apply_symm_apply]
      exact mem_realIntegerLattice.mpr ⟨v,rfl⟩
    intro he
    apply h0
    ext i
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) he
    have hi' : (v i:ℝ)=0 := by simpa only [euclideanIntVector_apply,PiLp.zero_apply] using hi
    exact Int.cast_eq_zero.mp hi'
  induction ha : ⌊R⌋₊ using Nat.strong_induction_on generalizing V R with
  | h a ih =>
    rcases lt_or_ge R 1 with hr|hr
    · have he : V=∅ := eq_empty_iff_forall_notMem.mpr
        (fun v hm => hr.not_ge ((hnorm v (hv v hm).1).trans (hv v hm).2))
      rw [he,sum_empty]
      positivity
    have hp : 0 < R := zero_lt_one.trans_le hr
    have hc : (V.card:ℝ) ≤ (5*R)^n := int_vector_shell_card hr V
      (fun v hm => (hv v hm).2.trans (by linarith))
    have he := Nat.sub_add_cancel (show 1 ≤ n by omega)
    rcases le_or_gt R 2 with ht|ht
    · have hs : ∑ v ∈ V, ‖euclideanIntVector v‖⁻¹ ≤ (V.card:ℝ) := by
        simpa using sum_le_sum (s := V) (fun v hm => inv_le_one_of_one_le₀ (hnorm v (hv v hm).1))
      refine hs.trans (hc.trans ?_)
      rw [mul_pow,show R^n=R^(n-1)*R by rw [← pow_succ,he]]
      calc
        _ ≤ (5:ℝ)^n*(R^(n-1)*2) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ (5:ℝ)^n by positivity) (pow_nonneg hR (n-1))]
    have hi : ⌊R/2⌋₊ < a := by
      have h₁ := Nat.floor_le (show 0 ≤ R/2 by positivity)
      have h₂ := Nat.lt_floor_add_one R
      rw [ha] at h₂
      exact_mod_cast (show (⌊R/2⌋₊:ℝ)<a by linarith)
    let L := V.filter (fun v => ‖euclideanIntVector v‖ ≤ R/2)
    let U := V.filter (fun v => ¬ ‖euclideanIntVector v‖ ≤ R/2)
    have hl := ih _ hi L (R := R/2) (by positivity) (fun v hm =>
      ⟨(hv v (mem_filter.mp hm).1).1,(mem_filter.mp hm).2⟩) rfl
    have hu : ∑ v ∈ U, ‖euclideanIntVector v‖⁻¹ ≤ 2*5^n*R^(n-1) := by
      have hs : ∑ v ∈ U, ‖euclideanIntVector v‖⁻¹ ≤ (U.card:ℝ)*(2/R) := by
        calc
          _ ≤ ∑ _v ∈ U, 2/R := sum_le_sum (fun v hm => by
            have hv' := lt_of_not_ge (mem_filter.mp hm).2
            have hb : (R/2)⁻¹ = 2/R := by field_simp
            rw [← hb]
            exact (inv_le_inv₀ (lt_trans (by positivity : 0 < R/2) hv') (by positivity)).mpr hv'.le)
          _ = _ := by simp
      have hcard : (U.card:ℝ) ≤ (5*R)^n :=
        (Nat.cast_le.mpr (card_filter_le _ _)).trans hc
      refine hs.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_)
      rw [mul_pow,show R^n=R^(n-1)*R by rw [← pow_succ,he]]
      field_simp
    have hs : (∑ v ∈ L, ‖euclideanIntVector v‖⁻¹)+(∑ v ∈ U, ‖euclideanIntVector v‖⁻¹)=
        ∑ v ∈ V, ‖euclideanIntVector v‖⁻¹ := sum_filter_add_sum_filter_not _ _ _
    have hf : (R/2)^(n-1) ≤ R^(n-1)/2 := by
      rw [div_pow]
      apply div_le_div_of_nonneg_left (pow_nonneg hR _) (by norm_num)
      exact le_self_pow₀ (by norm_num) (by omega)
    rw [← hs]
    nlinarith [mul_le_mul_of_nonneg_left hf (show 0 ≤ 4*(5:ℝ)^n by positivity)]
end
end Matrices
end
section -- OrthogonalIncidence
namespace Matrices
open Finset
noncomputable section
set_option maxHeartbeats 1100000 in
theorem orthogonal_incidence_bound {n : ℕ} (hn : 2 ≤ n) {R r : ℝ}
    (hR : 0 ≤ R) (hr : 0 ≤ r) (hrR : r ≤ R)
    (V : Finset (Fin n → ℤ))
    (hv : ∀ v ∈ V, ‖euclideanIntVector v‖ ≤ R ∧
      ∃ w : Fin n → ℤ, PrimitiveVector w ∧ ‖euclideanIntVector w‖ ≤ r ∧ dotProduct w v = 0) :
    (V.card:ℝ) ≤ orthogonalBallCost n * (4*5^n) * R^(n-1) * r^(n-1) := by
  classical
  choose w hw using fun v : V => (hv v.val v.property).2
  let W := univ.image w
  have hW (z) (hz : z ∈ W) : PrimitiveVector z ∧ ‖euclideanIntVector z‖ ≤ r := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    exact ⟨(hw v).1,(hw v).2.1⟩
  let F (z : Fin n → ℤ) := (univ.filter (fun v : V => w v=z)).image Subtype.val
  have hF (z) (v) (hvF : v ∈ F z) : v ∈ V ∧ w ⟨v,by
      obtain ⟨u,_,rfl⟩ := mem_image.mp hvF
      exact u.property⟩=z := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hvF
    exact ⟨u.property,(mem_filter.mp hu).2⟩
  have hfiber (z) (hz : z ∈ W) : ((F z).card:ℝ) ≤
      orthogonalBallCost n * R^(n-1) / ‖euclideanIntVector z‖ := by
    refine primitive_orthogonal_ball_bound z (hW z hz).1 hR ((hW z hz).2.trans hrR) (F z) ?_
    intro v hmem
    obtain ⟨hv',he⟩ := hF z v hmem
    refine ⟨?_,(hv v hv').1⟩
    rw [← he]
    exact (hw ⟨v,hv'⟩).2.2
  have hsum : ∑ z ∈ W,(F z).card = V.card := by
    have he (z) : (F z).card=(univ.filter (fun v : V => w v=z)).card :=
      card_image_of_injective _ Subtype.val_injective
    simp only [he]
    simpa using sum_fiberwise_of_maps_to (s := (univ : Finset V)) (t := W)
      (fun v _ => mem_image_of_mem w (mem_univ v)) (fun _ => (1:ℕ))
  have hcost : 0 ≤ orthogonalBallCost n * R^(n-1) := by
    have hc := cellHeightCost_nonneg (n-1)
    unfold orthogonalBallCost
    positivity
  have hweighted := integer_harmonic_bound hn W hr (fun z hz => ⟨(hW z hz).1.ne_zero,(hW z hz).2⟩)
  have hh := sum_le_sum hfiber
  rw [← Nat.cast_sum,hsum] at hh
  calc
    (V.card:ℝ) ≤ ∑ z ∈ W,orthogonalBallCost n*R^(n-1)/‖euclideanIntVector z‖ := hh
    _ = (orthogonalBallCost n*R^(n-1))*(∑ z ∈ W,‖euclideanIntVector z‖⁻¹) := by
      simp only [div_eq_mul_inv,mul_sum]
    _ ≤ (orthogonalBallCost n*R^(n-1))*(4*5^n*r^(n-1)) :=
      mul_le_mul_of_nonneg_left hweighted hcost
    _ = _ := by ring
end
end Matrices
end
section -- OrthogonalTail
namespace Matrices
open Real Submodule Module
noncomputable section
set_option maxHeartbeats 1100000 in
theorem primitive_short_orthogonal {n : ℕ} (hn : 3 ≤ n) {R s : ℝ}
    (hR : 0 < R) (hs : 0 < s) {v : Fin n → ℤ} (hv : PrimitiveVector v)
    (hH : ‖euclideanIntVector v‖ ≤ 2*R)
    (hM : s*R^(((n-1:ℕ):ℝ)⁻¹) ≤ orthogonalLastMinimum v) :
    ∃ w : Fin n → ℤ, PrimitiveVector w ∧
      ‖euclideanIntVector w‖ ≤ shortRadius (n-2) R s ∧ dotProduct w v = 0 := by
  have hd : 0 < n-2 := by omega
  have he : n-2+1=n-1 := by omega
  obtain ⟨w,hw,hmem,hb⟩ := primitive_section_short_product (integerHyperplane v)
    (d := n-2) (hv.hyperplane_finrank.trans (by omega))
  rw [hv.hyperplane_height] at hb
  change ‖euclideanIntVector w‖^(n-2)*orthogonalLastMinimum v ≤ _ at hb
  have hrad := shortRadius_power hd hR hs
  rw [he] at hrad
  have hprod : ‖euclideanIntVector w‖^(n-2)*(s*R^(((n-1:ℕ):ℝ)⁻¹)) ≤
      shortRadius (n-2) R s ^ (n-2)*(s*R^(((n-1:ℕ):ℝ)⁻¹)) := by
    calc
      _ ≤ ‖euclideanIntVector w‖^(n-2)*orthogonalLastMinimum v :=
        mul_le_mul_of_nonneg_left hM (pow_nonneg (norm_nonneg _) _)
      _ ≤ shortProductCost (n-2)*‖euclideanIntVector v‖ := hb
      _ ≤ shortProductCost (n-2)*(2*R) := mul_le_mul_of_nonneg_left hH (shortProductCost_pos _).le
      _ = _ := by rw [hrad]; ring
  have hwr : ‖euclideanIntVector w‖ ≤ shortRadius (n-2) R s := by
    apply le_of_pow_le_pow_left₀ hd.ne' (shortRadius_pos (n-2) hR hs).le
    exact le_of_mul_le_mul_right hprod (mul_pos hs (rpow_pos_of_pos hR _))
  exact ⟨w,hw,hwr,(mem_hyperplane_section w).mp hmem⟩
set_option maxHeartbeats 1100000 in
def orthogonalTailCost (n : ℕ) :=
  orthogonalBallCost n * (4*5^n) * (2+shortRadiusConstant (n-2))^(n-1) *
    shortRadiusConstant (n-2)^(n-1)
set_option maxHeartbeats 1100000 in
theorem orthogonal_tail_bound {n : ℕ} (hn : 3 ≤ n) {R s : ℝ} (hR : 1 ≤ R) (hs : 1 ≤ s)
    (V : Finset (Fin n → ℤ))
    (hv : ∀ v ∈ V, PrimitiveVector v ∧ ‖euclideanIntVector v‖ ≤ 2*R ∧
      s*R^(((n-1:ℕ):ℝ)⁻¹) ≤ orthogonalLastMinimum v) :
    (V.card:ℝ) ≤ orthogonalTailCost n * R^n * s^(-((n-1:ℕ):ℝ)/((n-2:ℕ):ℝ)) := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hsp : 0 < s := zero_lt_one.trans_le hs
  have hd : 0 < n-2 := by omega
  let r := shortRadius (n-2) R s
  let R' := (2+shortRadiusConstant (n-2))*R
  have hc := shortRadiusConstant_pos (n-2)
  have hrR : r ≤ R' := (shortRadius_le_radius hd hR hs).trans (by dsimp only [R']; nlinarith)
  have hu := orthogonal_incidence_bound (by omega : 2 ≤ n)
    (R := R') (r := r) (by unfold R'; positivity) (shortRadius_pos _ hp hsp).le hrR V (by
      intro v hm
      have hh := hv v hm
      refine ⟨hh.2.1.trans (by unfold R'; nlinarith),?_⟩
      exact primitive_short_orthogonal hn hp hsp hh.1 hh.2.1 hh.2.2)
  have he := shortRadius_volume hd hp hsp
  have hn1 : n-2+1=n-1 := by omega
  have hn2 : n-2+2=n := by omega
  rw [hn1,hn2] at he
  refine hu.trans_eq ?_
  dsimp only [R',r]
  rw [mul_pow]
  calc
    _ = orthogonalBallCost n*(4*5^n)*(2+shortRadiusConstant (n-2))^(n-1)*
        (R^(n-1)*shortRadius (n-2) R s ^ (n-1)) := by ring
    _ = _ := by rw [he]; unfold orthogonalTailCost; ring
end
end Matrices
end
section -- TailMoment
namespace Matrices
open MeasureTheory Set Real Finset
noncomputable section
set_option maxHeartbeats 1100000 in
theorem finite_tail_moment {I : Type} [Fintype I] (f : I → ℝ) {a C : ℝ}
    (ha : 1 < a)
    (htail : ∀ t : ℝ, 1 ≤ t → ((Finset.univ.filter (fun i => t < f i)).card:ℝ) ≤ C*t^(-a)) :
    ∑ i, f i ≤ (Fintype.card I:ℝ) + C/(a-1) := by
  classical
  let g (i : I) := (Ioo (1:ℝ) (f i)).indicator (fun _ : ℝ => (1:ℝ))
  have hg (i : I) : Integrable (g i) := by
    apply (integrableOn_const (by simp : volume (Ioo (1:ℝ) (f i)) ≠ ⊤)).integrable_indicator measurableSet_Ioo
  have hgi (i : I) : ∫ t : ℝ in Ioi 1, g i t = max (f i - 1) 0 := by
    dsimp only [g]
    rw [integral_indicator_const _ measurableSet_Ioo,measureReal_restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self,smul_eq_mul,mul_one,volume_real_Ioo]
  have hsum : ∑ i, f i ≤ (Fintype.card I:ℝ) + ∫ t : ℝ in Ioi 1, ∑ i,g i t := by
    rw [integral_finsetSum _ (fun i _ => (hg i).integrableOn)]
    have hb := sum_le_sum (s := univ) (fun i _ => show f i ≤ 1 + max (f i-1) 0 by
      linarith [le_max_left (f i-1) 0])
    simpa only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,hgi] using hb
  have hp := integrableOn_Ioi_rpow_of_lt (by linarith : -a < -1) (by norm_num : (0:ℝ)<1)
  have hbound : (∫ t : ℝ in Ioi 1, ∑ i,g i t) ≤ ∫ t : ℝ in Ioi 1, C*t^(-a) := by
    apply integral_mono_ae (integrable_finsetSum _ (fun i _ => (hg i).integrableOn)) (hp.const_mul C)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 1 < t := ht
    have he : (∑ i,g i t) = ((univ.filter (fun i => t < f i)).card:ℝ) := by
      simp only [g,Set.indicator_apply,Set.mem_Ioo,ht',true_and]
      simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rw [he]
    exact htail t ht.le
  have he : (∫ t : ℝ in Ioi 1, C*t^(-a)) = C/(a-1) := by
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -a < -1) (by norm_num : (0:ℝ)<1),one_rpow]
    rw [show -a+1= -(a-1) by ring,div_neg,neg_div,neg_neg]
    ring
  exact hsum.trans (add_le_add_right (hbound.trans_eq he) _)
end
end Matrices
end
section -- OrthogonalMoment
namespace Matrices
open Real Finset
noncomputable section
set_option maxHeartbeats 1100000 in
def orthogonalTailExponent (n : ℕ) := ((n-1:ℕ):ℝ)/((n-2:ℕ):ℝ)
set_option maxHeartbeats 1100000 in
theorem orthogonalTailExponent_gt_one {n : ℕ} (hn : 3 ≤ n) :
    1 < orthogonalTailExponent n := by
  have hd : (0:ℝ) < (n-2:ℕ) := by exact_mod_cast (show 0<n-2 by omega)
  unfold orthogonalTailExponent
  apply (one_lt_div hd).mpr
  exact_mod_cast (show n-2<n-1 by omega)
set_option maxHeartbeats 1100000 in
def orthogonalMomentCost (n : ℕ) :=
  5^n + orthogonalTailCost n / (orthogonalTailExponent n-1)
set_option maxHeartbeats 1100000 in
theorem orthogonal_moment_bound {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 1 ≤ R)
    (V : Finset (Fin n → ℤ))
    (hv : ∀ v ∈ V, PrimitiveVector v ∧ ‖euclideanIntVector v‖ ≤ 2*R) :
    ∑ v ∈ V, orthogonalLastMinimum v ≤
      orthogonalMomentCost n * R^n * R^(((n-1:ℕ):ℝ)⁻¹) := by
  classical
  let ρ := R^(((n-1:ℕ):ℝ)⁻¹)
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hρ : 0 < ρ := rpow_pos_of_pos hp _
  let f (v : V) := orthogonalLastMinimum v.val / ρ
  have ht (s : ℝ) (hs : 1 ≤ s) : ((univ.filter (fun v : V => s < f v)).card:ℝ) ≤
      (orthogonalTailCost n * R^n)*s^(-orthogonalTailExponent n) := by
    let F := univ.filter (fun v : V => s < f v)
    have he : F.image Subtype.val = V.filter (fun v => s < orthogonalLastMinimum v / ρ) := by
      ext v
      simp only [mem_image,mem_filter,mem_univ,true_and,F,f]
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨u.property,hu⟩
      · rintro ⟨hv',hs'⟩
        exact ⟨⟨v,hv'⟩,hs',rfl⟩
    have hc : F.card=(V.filter (fun v => s < orthogonalLastMinimum v / ρ)).card := by
      rw [← he,card_image_of_injective _ Subtype.val_injective]
    rw [show (univ.filter (fun v : V => s < f v))=F from rfl,hc]
    have hb := orthogonal_tail_bound hn hR hs (V.filter (fun v => s < orthogonalLastMinimum v / ρ)) (by
      intro v hm
      obtain ⟨hm,hs'⟩ := mem_filter.mp hm
      exact ⟨(hv v hm).1,(hv v hm).2,((lt_div_iff₀ hρ).mp hs').le⟩)
    simpa only [orthogonalTailExponent,neg_div] using hb
  have hm := finite_tail_moment f (orthogonalTailExponent_gt_one hn) ht
  have hc := int_vector_shell_card hR V (fun v hm => (hv v hm).2)
  rw [Fintype.card_coe] at hm
  have hsum : ∑ v : V,f v = (∑ v ∈ V,orthogonalLastMinimum v)/ρ := by
    rw [Finset.sum_coe_sort_eq_attach]
    dsimp only [f]
    rw [← Finset.sum_div]
    exact congrArg (fun z : ℝ => z/ρ) (Finset.sum_attach V orthogonalLastMinimum)
  rw [hsum] at hm
  have hb : (∑ v ∈ V,orthogonalLastMinimum v)/ρ ≤ orthogonalMomentCost n*R^n := by
    refine hm.trans ?_
    rw [mul_pow] at hc
    unfold orthogonalMomentCost
    calc
      _ ≤ 5^n*R^n + (orthogonalTailCost n*R^n)/(orthogonalTailExponent n-1) := add_le_add_left hc _
      _ = _ := by ring
  exact (div_le_iff₀ hρ).mp hb
end
end Matrices
end
section -- IntegralConjugation
namespace Matrices
open Matrix
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 1100000 in
def integralConjugation (g : GL ι R) : Matrix ι ι R ≃ₗ[R] Matrix ι ι R where
  toFun A := (g : Matrix ι ι R) * A * (↑g⁻¹ : Matrix ι ι R)
  invFun A := (↑g⁻¹ : Matrix ι ι R) * A * g
  left_inv A := by simp [← Matrix.mul_assoc]
  right_inv A := by simp [← Matrix.mul_assoc]
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp
end Matrices
end
section -- ConjugateEncoding
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem conjugate_encoding_injective {n : ℕ} {I : Type*}
    (A : I → Matrix (Fin n) (Fin n) ℤ) (hA : Function.Injective A)
    (γ : I → Matrix.GeneralLinearGroup (Fin n) ℤ) :
    Function.Injective (fun i => (γ i, ((γ i)⁻¹).val * A i * (γ i).val)) := by
  intro i j he
  have hg : γ i = γ j := congrArg Prod.fst he
  have hm := congrArg Prod.snd he
  apply hA
  apply (integralConjugation ((γ j)⁻¹)).injective
  simpa [integralConjugation, hg] using hm
end Matrices
end
section -- WeightedSylvester
namespace Matrices
open Matrix Submodule
noncomputable section
set_option maxHeartbeats 1100000 in
open scoped Matrix.Norms.Frobenius in
theorem frob_eq_norm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frob A = ‖A‖ := by
  simp [frob, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, Real.norm_eq_abs]
set_option maxHeartbeats 1100000 in
theorem frob_mul_le {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (A : Matrix ι κ ℝ) (B : Matrix κ τ ℝ) : frob (A * B) ≤ frob A * frob B := by
  rw [frob_eq_norm, frob_eq_norm, frob_eq_norm]
  exact Matrix.frobenius_norm_mul A B
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {R : Matrix ι ι ℝ} {S : Matrix κ κ ℝ}
set_option maxHeartbeats 1100000 in
def weightedMatrixEquiv (hR : IsUnit R.det) (hS : IsUnit S.det) :
    Matrix ι κ ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (κ × ι) :=
  let e : Matrix ι κ ℝ ≃ₗ[ℝ] Matrix ι κ ℝ :=
    { matrix_transport R S with
      invFun := matrix_transport R⁻¹ S⁻¹
      left_inv := by
        intro X
        change R⁻¹ * (R * X * S) * S⁻¹ = X
        rw [← Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hR,
          Matrix.mul_assoc, mul_nonsing_inv _ hS, Matrix.mul_one]
      right_inv := by
        intro X
        change R * (R⁻¹ * X * S⁻¹) * S = X
        rw [← Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hR,
          Matrix.mul_assoc, nonsing_inv_mul _ hS, Matrix.mul_one] }
  e.trans (matrix_vec_equiv.trans ((PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)).toLinearEquiv).symm)
set_option maxHeartbeats 1100000 in
theorem weightedMatrixEquiv_norm (hR : IsUnit R.det) (hS : IsUnit S.det)
    (X : Matrix ι κ ℝ) : ‖weightedMatrixEquiv hR hS X‖ = frob (R * X * S) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (frob_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, frob_sq, Fintype.sum_prod_type, Finset.sum_comm]
  rfl
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : Matrix ι κ ℝ ≃ₗ[ℝ] E) (B : Matrix ι ι ℝ) (C : Matrix κ κ ℝ)
set_option maxHeartbeats 1100000 in
def sylvesterImage : Submodule ℝ E :=
  (LinearMap.range (sylvester B C)).map e.toLinearMap
set_option maxHeartbeats 1100000 in
def sylvesterProjection : Matrix ι κ ℝ →ₗ[ℝ] (sylvesterImage e B C)ᗮ :=
  (sylvesterImage e B C)ᗮ.orthogonalProjectionOnto.toLinearMap.comp e.toLinearMap
set_option maxHeartbeats 1100000 in
omit [DecidableEq ι] [DecidableEq κ] in
theorem sylvesterProjection_zero_iff (Y : Matrix ι κ ℝ) :
    sylvesterProjection e B C Y = 0 ↔ Y ∈ LinearMap.range (sylvester B C) := by
  change (sylvesterImage e B C)ᗮ.orthogonalProjectionOnto (e Y) = 0 ↔ _
  rw [orthogonalProjectionOnto_eq_zero_iff, orthogonal_orthogonal]
  exact ⟨fun ⟨X,hX,h⟩ => e.injective h ▸ hX, fun h => ⟨_,h,rfl⟩⟩
set_option maxHeartbeats 1100000 in
omit [DecidableEq ι] [DecidableEq κ] in
theorem sylvesterProjection_mul_le {L : ℝ} (h : ∀ X, ‖e (B * X)‖ ≤ L * ‖e X‖)
    (Y : Matrix ι κ ℝ) :
    ‖sylvesterProjection e B C (B * Y)‖ ≤ L * ‖sylvesterProjection e B C Y‖ := by
  let P := sylvesterImage e B C
  let W := e.symm (sylvesterProjection e B C Y : E)
  have he : e W = (sylvesterProjection e B C Y : E) := e.apply_symm_apply _
  have hw : sylvesterProjection e B C W = sylvesterProjection e B C Y := by
    change Pᗮ.orthogonalProjectionOnto (e W) = _
    rw [he, Pᗮ.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hz : Y - W ∈ LinearMap.range (sylvester B C) := by
    rw [← sylvesterProjection_zero_iff e, map_sub, hw, sub_self]
  have hbw : sylvesterProjection e B C (B * Y) = sylvesterProjection e B C (B * W) := by
    rw [← sub_eq_zero, ← map_sub, ← Matrix.mul_sub, sylvesterProjection_zero_iff]
    obtain ⟨X,hX⟩ := hz
    refine ⟨B * X, ?_⟩
    rw [← hX]
    change B * X * C - B * (B * X) = B * (X * C - B * X)
    rw [Matrix.mul_sub, Matrix.mul_assoc]
  rw [hbw]
  exact (Pᗮ.norm_orthogonalProjectionOnto_apply_le (e (B * W))).trans
    ((h W).trans_eq (by rw [he]; rfl))
variable {B C}
set_option maxHeartbeats 1100000 in
theorem weighted_sylvester_bound (hR : IsUnit R.det) (hS : IsUnit S.det)
    (C : Matrix κ κ ℝ) {L : ℝ} (h : frob (R * B * R⁻¹) ≤ L)
    (Y : Matrix ι κ ℝ) :
    ‖sylvesterProjection (weightedMatrixEquiv hR hS) B C (B * Y)‖ ≤
      L * ‖sylvesterProjection (weightedMatrixEquiv hR hS) B C Y‖ := by
  apply sylvesterProjection_mul_le
  intro X
  rw [weightedMatrixEquiv_norm, weightedMatrixEquiv_norm]
  have he : R * (B * X) * S = R * B * R⁻¹ * (R * X * S) := by
    rw [Matrix.mul_assoc (R * B) R⁻¹, ← Matrix.mul_assoc R⁻¹, nonsing_inv_mul_cancel_left _ _ hR,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [he]
  exact (frob_mul_le _ _).trans (mul_le_mul_of_nonneg_right h (frob_nonneg _))
set_option maxHeartbeats 1100000 in
theorem weighted_sylvester_orbit_bound (hR : IsUnit R.det) (hS : IsUnit S.det)
    (C : Matrix κ κ ℝ) {L : ℝ} (h : frob (R * B * R⁻¹) ≤ L)
    {Y : Matrix ι κ ℝ} (hy : ‖sylvesterProjection (weightedMatrixEquiv hR hS) B C Y‖ ≤ L)
    (i : ℕ) :
    ‖sylvesterProjection (weightedMatrixEquiv hR hS) B C (B ^ i * Y)‖ ≤ L ^ (i+1) := by
  induction i with
  | zero => simpa using hy
  | succ i ih =>
    rw [pow_succ' B, Matrix.mul_assoc, pow_succ' L (i+1)]
    exact (weighted_sylvester_bound hR hS C h _).trans
      (mul_le_mul_of_nonneg_left ih ((frob_nonneg _).trans h))
end
end Matrices
end
section -- CyclicVector
namespace Matrices
open Polynomial
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {A : Module.End K V} {f : K[X]} {x : V} {m : ℕ}
set_option maxHeartbeats 1100000 in
theorem dvd_of_primary_annihilation (hf : Irreducible f)
    (hx : x ≠ 0) (h : (aeval A f ^ m) x = 0)
    {p : K[X]} (hp : aeval A p x = 0) : f ∣ p := by
  by_contra hn
  have hc : IsCoprime (f ^ m) p := (hf.coprime_iff_not_dvd.mpr hn).pow_left
  obtain ⟨u, v, huv⟩ := hc
  have he := congrArg (fun q : K[X] => aeval A q x) huv
  simp only [map_add, map_mul, map_pow, map_one, LinearMap.add_apply, Module.End.mul_apply,
    h, hp, map_zero, add_zero, Module.End.one_apply] at he
  exact hx he.symm
set_option maxHeartbeats 1100000 in
theorem primary_annihilator_iff (hf : Irreducible f)
    (h : (aeval A f ^ m) x = 0) (hx : (aeval A f ^ (m-1)) x ≠ 0)
    (p : K[X]) : aeval A p x = 0 ↔ f ^ m ∣ p := by
  constructor
  · intro hp
    induction m generalizing p x with
    | zero => simp
    | succ n ih =>
      have hx0 : x ≠ 0 := by
        intro he
        exact hx (by rw [he, map_zero])
      obtain ⟨q, rfl⟩ := dvd_of_primary_annihilation hf hx0 h hp
      rw [pow_succ']
      apply mul_dvd_mul_left
      by_cases hn : n = 0
      · simp [hn]
      apply ih (x := aeval A f x)
      · rw [← Module.End.mul_apply, ← pow_succ]
        exact h
      · rw [← Module.End.mul_apply, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
        exact hx
      · rw [mul_comm, map_mul, Module.End.mul_apply] at hp
        exact hp
  · rintro ⟨q, rfl⟩
    rw [mul_comm, map_mul, map_pow, Module.End.mul_apply, h, map_zero]
set_option maxHeartbeats 1100000 in
theorem primary_orbit_linearIndependent (hf : Irreducible f)
    (h : (aeval A f ^ m) x = 0) (hx : (aeval A f ^ (m-1)) x ≠ 0) :
    LinearIndependent K (fun i : Fin (m * f.natDegree) => (A ^ i.val) x) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let p : K[X] := ∑ j : Fin (m * f.natDegree), monomial j.val (c j)
  have he : aeval A p x = 0 := by
    simpa [p, map_sum, LinearMap.sum_apply, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Module.End.mul_apply] using hc
  have hp : p = 0 := by
    by_contra hn
    have hl := natDegree_le_of_dvd ((primary_annihilator_iff hf h hx p).mp he) hn
    rw [natDegree_pow] at hl
    have hz : p.coeff p.natDegree = 0 := by
      change (∑ j : Fin (m * f.natDegree), monomial j.val (c j)).coeff _ = 0
      rw [finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro j _
      rw [coeff_monomial, if_neg (ne_of_lt (lt_of_lt_of_le j.isLt hl))]
    exact leadingCoeff_ne_zero.mpr hn hz
  have hci := congrArg (fun q : K[X] => q.coeff i.val) hp
  simpa [p, finsetSum_coeff, coeff_monomial, Fin.val_inj] using hci
set_option maxHeartbeats 1100000 in
noncomputable def primaryOrbitBasis [FiniteDimensional K V] (hf : Irreducible f)
    (h : (aeval A f ^ m) x = 0) (hx : (aeval A f ^ (m-1)) x ≠ 0)
    (hd : m * f.natDegree = Module.finrank K V) :
    Module.Basis (Fin (m * f.natDegree)) K V :=
  basisOfLinearIndependentOfCardEqFinrank' _ (primary_orbit_linearIndependent hf h hx)
    ((Fintype.card_fin _).trans hd)
set_option maxHeartbeats 1100000 in
@[simp] theorem primaryOrbitBasis_apply [FiniteDimensional K V] (hf : Irreducible f)
    (h : (aeval A f ^ m) x = 0) (hx : (aeval A f ^ (m-1)) x ≠ 0)
    (hd : m * f.natDegree = Module.finrank K V) (i : Fin (m * f.natDegree)) :
    primaryOrbitBasis hf h hx hd i = (A ^ i.val) x := by
  simp [primaryOrbitBasis]
end Matrices
end
section -- PrimarySylvester
namespace Matrices
open Matrix Polynomial
variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {B : Matrix ι ι K} {C : Matrix κ κ K}
    {Z : Matrix ι κ K} {f : K[X]} {m : ℕ}
set_option maxHeartbeats 1100000 in
theorem aeval_block_diagonal (B : Matrix ι ι K) (C : Matrix κ κ K) (p : K[X]) :
    aeval (fromBlocks B 0 0 C) p = fromBlocks (aeval B p) 0 0 (aeval C p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, fromBlocks_add, add_zero]
  | monomial n c =>
    simp [aeval_monomial, Algebra.algebraMap_eq_smul_one,
      fromBlocks_diagonal_pow, fromBlocks_smul]
set_option maxHeartbeats 1100000 in
theorem aeval_zero_of_sylvester_range (hz : Z ∈ LinearMap.range (sylvester B C))
    (hB : aeval B f = 0) (hC : aeval C f = 0) :
    aeval (fromBlocks B Z 0 C) f = 0 := by
  obtain ⟨X,hX⟩ := hz
  change X * C - B * X = Z at hX
  let U := fromBlocks (1 : Matrix ι ι K) X 0 (1 : Matrix κ κ K)
  have he : U * fromBlocks B 0 0 C = fromBlocks B Z 0 C * U := by
    simp [U, fromBlocks_multiply, ← hX, add_sub_cancel]
  have hi : U * fromBlocks 1 (-X) 0 1 = 1 := by simp [U, fromBlocks_multiply]
  have hp := intertwine_aeval he f
  rw [aeval_block_diagonal, hB, hC, fromBlocks_zero, Matrix.mul_zero] at hp
  rw [← Matrix.mul_one (aeval _ _), ← hi, ← Matrix.mul_assoc, ← hp, Matrix.zero_mul]
set_option maxHeartbeats 1100000 in
theorem primary_sylvester_not_mem (hf : Irreducible f) (hB : B.charpoly = f)
    (hC : C.charpoly = f ^ (m+1))
    (hA : minpoly K (fromBlocks B Z 0 C) = f ^ (m+2)) :
    Z ∉ LinearMap.range (sylvester B C) := by
  intro hz
  have he := aeval_zero_of_sylvester_range (f := f ^ (m+1)) hz
    (by rw [map_pow, ← hB, Matrix.aeval_self_charpoly, zero_pow (Nat.succ_ne_zero _)])
    (by rw [← hC, Matrix.aeval_self_charpoly])
  have hd := minpoly.dvd K _ he
  rw [hA, pow_dvd_pow_iff hf.ne_zero hf.not_isUnit] at hd
  omega
variable (B C)
set_option maxHeartbeats 1100000 in
def sylvesterAction : Module.End K (Matrix ι κ K ⧸ LinearMap.range (sylvester B C)) :=
  let L : Module.End K (Matrix ι κ K) :=
    { toFun := fun Y => B * Y
      map_add' := fun _ _ => Matrix.mul_add _ _ _
      map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }
  let P := LinearMap.range (sylvester B C)
  P.mapQ P L (by
    rintro _ ⟨X,rfl⟩
    refine ⟨B * X, ?_⟩
    change B * X * C - B * (B * X) = B * (X * C - B * X)
    rw [Matrix.mul_sub, Matrix.mul_assoc])
set_option maxHeartbeats 1100000 in
omit [DecidableEq κ] in
theorem sylvesterAction_pow (Z : Matrix ι κ K) (r : ℕ) :
    (sylvesterAction B C ^ r) ((LinearMap.range (sylvester B C)).mkQ Z) =
      (LinearMap.range (sylvester B C)).mkQ (B ^ r * Z) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Matrix.mul_assoc]
    rfl
set_option maxHeartbeats 1100000 in
omit [DecidableEq κ] in
theorem sylvesterAction_aeval (Z : Matrix ι κ K) (p : K[X]) :
    aeval (sylvesterAction B C) p ((LinearMap.range (sylvester B C)).mkQ Z) =
      (LinearMap.range (sylvester B C)).mkQ (aeval B p * Z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, Matrix.add_mul]
  | monomial n c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
      LinearMap.smul_apply, Module.End.one_apply, sylvesterAction_pow, Matrix.smul_mul,
      Matrix.one_mul, map_smul]
variable {B C}
set_option maxHeartbeats 1100000 in
theorem primary_sylvester_orbit (hf : Irreducible f) (hB : B.charpoly = f)
    (hC : C.charpoly = f ^ (m+1))
    (hA : minpoly K (fromBlocks B Z 0 C) = f ^ (m+2)) :
    LinearIndependent K (fun i : Fin f.natDegree =>
      (LinearMap.range (sylvester B C)).mkQ (B ^ i.val * Z)) := by
  let q := (LinearMap.range (sylvester B C)).mkQ
  have hx : q Z ≠ 0 := by
    exact fun h => primary_sylvester_not_mem hf hB hC hA ((Submodule.Quotient.mk_eq_zero _).mp h)
  have he : (aeval (sylvesterAction B C) f ^ 1) (q Z) = 0 := by
    rw [pow_one, show q = (LinearMap.range (sylvester B C)).mkQ from rfl, sylvesterAction_aeval, ← hB, Matrix.aeval_self_charpoly,
      Matrix.zero_mul, map_zero]
  have h := primary_orbit_linearIndependent hf he (by simpa using hx)
  rw [Nat.one_mul] at h
  simpa only [q, sylvesterAction_pow] using h
end Matrices
end
section -- PrimaryWitness
namespace Matrices
open Polynomial
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {A : Module.End K V} {f : K[X]} {m : ℕ}
set_option maxHeartbeats 1100000 in
theorem exists_primary_witness (hf : Irreducible f) (hm : 1 ≤ m)
    (hmin : minpoly K A = f ^ m) :
    ∃ x : V, (aeval A f ^ m) x = 0 ∧ (aeval A f ^ (m-1)) x ≠ 0 := by
  have hzero := minpoly.aeval K A
  rw [hmin, map_pow] at hzero
  have hnonzero : aeval A (f ^ (m-1)) ≠ 0 := by
    intro h
    have hd := minpoly.dvd K A h
    rw [hmin, pow_dvd_pow_iff hf.ne_zero hf.not_isUnit] at hd
    exact (Nat.not_le.mpr (Nat.sub_lt hm Nat.one_pos)) hd
  rw [map_pow] at hnonzero
  by_contra hn
  apply hnonzero
  ext x
  by_contra h
  exact hn ⟨x, by rw [hzero]; rfl, h⟩
set_option maxHeartbeats 1100000 in
theorem exists_primary_orbit_basis [FiniteDimensional K V] (hf : Irreducible f)
    (hm : 1 ≤ m) (hmin : minpoly K A = f ^ m) (hd : m * f.natDegree = Module.finrank K V) :
    ∃ (x : V) (b : Module.Basis (Fin (m * f.natDegree)) K V),
      ∀ i, b i = (A ^ i.val) x := by
  obtain ⟨x, h, hx⟩ := exists_primary_witness hf hm hmin
  exact ⟨x, primaryOrbitBasis hf h hx hd, primaryOrbitBasis_apply hf h hx hd⟩
end Matrices
end
section -- PrimaryCases
namespace Matrices
open Polynomial
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι K} {f : K[X]} {m : ℕ}
set_option maxHeartbeats 1100000 in
theorem minpoly_primary_power (hmon : f.Monic) (hf : Irreducible f)
    (hchar : A.charpoly = f ^ m) :
    ∃ s ≤ m, minpoly K A = f ^ s := by
  have hd := A.minpoly_dvd_charpoly
  rw [hchar] at hd
  obtain ⟨s, hs, ha⟩ := (dvd_prime_pow hf.prime m).mp hd
  exact ⟨s, hs, eq_of_monic_of_associated (minpoly.monic A.isIntegral) (hmon.pow s) ha⟩
set_option maxHeartbeats 1100000 in
theorem primary_cases (hmon : f.Monic) (hf : Irreducible f)
    (hchar : A.charpoly = f ^ m) :
    minpoly K A = f ^ m ∨ ∃ s < m, aeval A (f ^ s) = 0 := by
  obtain ⟨s, hs, hmin⟩ := minpoly_primary_power hmon hf hchar
  rcases hs.eq_or_lt with rfl | hlt
  · exact Or.inl hmin
  · exact Or.inr ⟨s, hlt, by rw [← hmin, minpoly.aeval]⟩
end Matrices
end
section -- PrimarySylvesterDimension
namespace Matrices
open Matrix Polynomial Module
variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {B : Matrix ι ι K} {C : Matrix κ κ K}
    {Z : Matrix ι κ K} {f : K[X]} {m : ℕ}
set_option maxHeartbeats 1100000 in
theorem aeval_block_upper (B : Matrix ι ι K) (C : Matrix κ κ K) (Z : Matrix ι κ K) (p : K[X]) :
    ∃ Y, aeval (fromBlocks B Z 0 C) p = fromBlocks (aeval B p) Y 0 (aeval C p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hq
    exact ⟨P+Q, by simp only [map_add, hP, hQ, fromBlocks_add, add_zero]⟩
  | monomial n c =>
    have hpow : ∃ Y, (fromBlocks B Z 0 C)^n = fromBlocks (B^n) Y 0 (C^n) := by
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        obtain ⟨Y,hY⟩ := ih
        exact ⟨B^n * Z + Y * C, by simp [pow_succ, hY, fromBlocks_multiply]⟩
    obtain ⟨Y,hY⟩ := hpow
    exact ⟨c • Y, by simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, hY, fromBlocks_smul]⟩
set_option maxHeartbeats 1100000 in
theorem primary_tail_minpoly (hf : Irreducible f) (hB : B.charpoly = f)
    (hC : C.charpoly = f ^ (m+1))
    (hA : minpoly K (fromBlocks B Z 0 C) = f ^ (m+2)) :
    minpoly K C = f ^ (m+1) := by
  have hm : f.Monic := hB ▸ B.charpoly_monic
  rcases primary_cases hm hf hC with h|⟨s,hs,h⟩
  · exact h
  obtain ⟨Y,hY⟩ := aeval_block_upper B C Z f
  obtain ⟨X,hX⟩ := aeval_block_upper B C Z (f ^ s)
  have he : aeval (fromBlocks B Z 0 C) (f ^ (s+1)) = 0 := by
    have h0 : aeval B f = 0 := by rw [← hB, Matrix.aeval_self_charpoly]
    rw [pow_succ', map_mul, hY, hX, h0, h]
    simp [fromBlocks_multiply]
  have hd := minpoly.dvd K _ he
  rw [hA, pow_dvd_pow_iff hf.ne_zero hf.not_isUnit] at hd
  omega
set_option maxHeartbeats 1100000 in
theorem sylvester_kernel_eval_injective {x : κ → K} {d : ℕ}
    (b : Basis (Fin d) K (κ → K)) (hb : ∀ i, b i = (C.toLin' ^ i.val) x)
    (B : Matrix ι ι K) : Function.Injective
      (fun X : LinearMap.ker (sylvester B C) => X.val *ᵥ x) := by
  intro X Y h
  have he (Z : LinearMap.ker (sylvester B C)) (i : ℕ) :
      Z.val *ᵥ ((C.toLin' ^ i) x) = (B.toLin' ^ i) (Z.val *ᵥ x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hz : Z.val * C = B * Z.val := sub_eq_zero.mp Z.property
      rw [pow_succ', pow_succ' B.toLin', Module.End.mul_apply, Module.End.mul_apply, ← ih]
      change Z.val *ᵥ C *ᵥ _ = B *ᵥ Z.val *ᵥ _
      rw [mulVec_mulVec, hz, mulVec_mulVec]
  apply Subtype.ext
  apply Matrix.toLin'.injective
  apply b.ext
  intro i
  rw [hb]
  change X.val *ᵥ _ = Y.val *ᵥ _
  rw [he, he, show X.val *ᵥ x = Y.val *ᵥ x from h]
set_option maxHeartbeats 1100000 in
theorem primary_tail_cyclic (hf : Irreducible f) (hB : B.charpoly = f)
    (hC : C.charpoly = f ^ (m+1))
    (hA : minpoly K (fromBlocks B Z 0 C) = f ^ (m+2)) :
    ∃ (x : κ → K) (b : Basis (Fin ((m+1)*f.natDegree)) K (κ → K)),
      ∀ i, b i = (C.toLin' ^ i.val) x := by
  apply exists_primary_orbit_basis hf (by omega)
  · rw [Matrix.minpoly_toLin', primary_tail_minpoly hf hB hC hA]
  · rw [finrank_pi, ← C.charpoly_natDegree_eq_dim, hC, natDegree_pow]
set_option maxHeartbeats 1100000 in
theorem primary_sylvester_finrank (hf : Irreducible f) (hB : B.charpoly = f)
    (hC : C.charpoly = f ^ (m+1))
    (hA : minpoly K (fromBlocks B Z 0 C) = f ^ (m+2)) :
    finrank K (Matrix ι κ K ⧸ LinearMap.range (sylvester B C)) = f.natDegree := by
  obtain ⟨x,b,hb⟩ := primary_tail_cyclic hf hB hC hA
  let ev : LinearMap.ker (sylvester B C) →ₗ[K] (ι → K) :=
    { toFun := fun X => X.val *ᵥ x
      map_add' := fun X Y => Matrix.add_mulVec X.val Y.val x
      map_smul' := fun a X => Matrix.smul_mulVec a X.val x }
  have hk := LinearMap.finrank_le_finrank_of_injective (f := ev)
    (sylvester_kernel_eval_injective b hb B)
  rw [finrank_pi, ← B.charpoly_natDegree_eq_dim, hB] at hk
  have he := (primary_sylvester_orbit hf hB hC hA).fintype_card_le_finrank
  rw [Fintype.card_fin] at he
  have ht := (sylvester B C).finrank_range_add_finrank_ker
  have hq := (LinearMap.range (sylvester B C)).finrank_quotient_add_finrank
  omega
end Matrices
end
section -- RealSylvesterBasis
namespace Matrices
open Matrix Submodule Module
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
set_option maxHeartbeats 1100000 in
def realMatrixCast : Matrix ι κ ℚ →ₗ[ℚ] Matrix ι κ ℝ where
  toFun X := X.map (algebraMap ℚ ℝ)
  map_add' X Y := by ext; simp
  map_smul' c X := by ext; simp [Rat.smul_def]
set_option maxHeartbeats 1100000 in
omit [DecidableEq ι] [DecidableEq κ] in
theorem realMatrixCast_sylvester (B : Matrix ι ι ℚ) (C : Matrix κ κ ℚ) (X : Matrix ι κ ℚ) :
    realMatrixCast (sylvester B C X) = sylvester (realMatrixCast B) (realMatrixCast C)
      (realMatrixCast X) := by
  change (X*C-B*X).map (algebraMap ℚ ℝ) = _ * _ - _ * _
  rw [Matrix.map_sub, Matrix.map_mul, Matrix.map_mul]
  rfl
  exact map_sub _
set_option maxHeartbeats 1100000 in
theorem realMatrixCast_span :
    span ℝ (Set.range (realMatrixCast (ι := ι) (κ := κ))) = ⊤ := by
  rw [eq_top_iff]
  intro X _
  rw [matrix_eq_sum_single X]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  have h : realMatrixCast (single i j 1) = (single i j 1 : Matrix ι κ ℝ) := by
    ext a b
    simp [realMatrixCast, Matrix.single_apply, apply_ite]
  have he : single i j (X i j) = X i j • realMatrixCast (single i j 1) := by
    rw [h, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [he]
  exact smul_mem _ _ (subset_span (Set.mem_range_self _))
set_option maxHeartbeats 1100000 in
def extendMatrixFunctional (f : Matrix ι κ ℚ →ₗ[ℚ] ℚ) :
    Matrix ι κ ℝ →ₗ[ℝ] ℝ where
  toFun X := ∑ i, ∑ j, X i j * f (single i j 1)
  map_add' X Y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.mul_sum, mul_assoc]
set_option maxHeartbeats 1100000 in
theorem extendMatrixFunctional_cast (f : Matrix ι κ ℚ →ₗ[ℚ] ℚ) (X : Matrix ι κ ℚ) :
    extendMatrixFunctional f (realMatrixCast X) = (f X : ℝ) := by
  have he : f X = ∑ i, ∑ j, X i j * f (single i j 1) := by
    conv => lhs; rw [matrix_eq_sum_single X]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [he]
  simp [extendMatrixFunctional, realMatrixCast]
variable (B : Matrix ι ι ℚ) (C : Matrix κ κ ℚ)
set_option maxHeartbeats 1100000 in
theorem extendMatrixFunctional_range (f : Matrix ι κ ℚ →ₗ[ℚ] ℚ)
    (hf : LinearMap.range (sylvester B C) ≤ LinearMap.ker f) :
    LinearMap.range (sylvester (realMatrixCast B) (realMatrixCast C)) ≤ LinearMap.ker (extendMatrixFunctional f) := by
  have hz : ⊤ ≤ LinearMap.ker ((extendMatrixFunctional f).comp (sylvester (realMatrixCast B) (realMatrixCast C))) := by
    rw [← realMatrixCast_span]
    refine span_le.mpr ?_
    rintro _ ⟨X,rfl⟩
    change extendMatrixFunctional f ((sylvester (realMatrixCast B) (realMatrixCast C)) (realMatrixCast X)) = 0
    rw [← realMatrixCast_sylvester, extendMatrixFunctional_cast,
      show f ((sylvester B C) X) = 0 from hf ⟨_,rfl⟩, Rat.cast_zero]
  rintro _ ⟨X,rfl⟩
  exact hz (mem_top (x := X))
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : Matrix ι κ ℝ ≃ₗ[ℝ] E)
set_option maxHeartbeats 1100000 in
theorem real_sylvester_basis {d : ℕ} (Y : Fin d → Matrix ι κ ℚ)
    (b : Basis (Fin d) ℚ (Matrix ι κ ℚ ⧸ LinearMap.range (sylvester B C)))
    (hb : ∀ i, b i = (LinearMap.range (sylvester B C)).mkQ (Y i)) :
    LinearIndependent ℝ (fun i => (sylvesterProjection e (realMatrixCast B) (realMatrixCast C)) (realMatrixCast (Y i))) ∧
    span ℝ (Set.range fun i => (sylvesterProjection e (realMatrixCast B) (realMatrixCast C)) (realMatrixCast (Y i))) = ⊤ := by
  constructor
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hh : ∑ j, c j • realMatrixCast (Y j) ∈ LinearMap.range (sylvester (realMatrixCast B) (realMatrixCast C)) := by
      rw [← sylvesterProjection_zero_iff e, map_sum]
      simpa only [map_smul] using hc
    let f := (b.coord i).comp (LinearMap.range (sylvester B C)).mkQ
    have hf : LinearMap.range (sylvester B C) ≤ LinearMap.ker f := by
      intro X hX
      change b.coord i ((LinearMap.range (sylvester B C)).mkQ X) = 0
      rw [mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hX, map_zero]
    have hz := extendMatrixFunctional_range B C f hf hh
    have hv (j : Fin d) : f (Y j) = if j = i then 1 else 0 := by
      simp [f, ← hb, Basis.coord_apply, Finsupp.single_apply]
    rw [LinearMap.mem_ker] at hz
    simpa [map_sum, map_smul, extendMatrixFunctional_cast, hv, apply_ite, mul_ite] using hz
  · let U := span ℝ (Set.range fun i => (sylvesterProjection e (realMatrixCast B) (realMatrixCast C)) (realMatrixCast (Y i)))
    have htop : ⊤ ≤ U.comap (sylvesterProjection e (realMatrixCast B) (realMatrixCast C)) := by
      rw [← realMatrixCast_span]
      refine span_le.mpr ?_
      rintro _ ⟨X,rfl⟩
      let c := b.repr ((LinearMap.range (sylvester B C)).mkQ X)
      have hd : X - ∑ i, c i • Y i ∈ LinearMap.range (sylvester B C) := by
        apply (Submodule.Quotient.mk_eq_zero _).mp
        change (LinearMap.range (sylvester B C)).mkQ _ = 0
        rw [map_sub, map_sum, sub_eq_zero]
        simpa only [map_smul, ← hb] using (b.sum_repr ((LinearMap.range (sylvester B C)).mkQ X)).symm
      have hh : (sylvesterProjection e (realMatrixCast B) (realMatrixCast C)) (realMatrixCast X) = (sylvesterProjection e (realMatrixCast B) (realMatrixCast C)) (realMatrixCast (∑ i, c i • Y i)) := by
        rw [← sub_eq_zero, ← map_sub, ← map_sub, sylvesterProjection_zero_iff]
        obtain ⟨W,hW⟩ := hd
        rw [← hW, realMatrixCast_sylvester]
        exact ⟨_,rfl⟩
      change (sylvesterProjection e (realMatrixCast B) (realMatrixCast C)) (realMatrixCast X) ∈ U
      rw [hh, map_sum, map_sum]
      refine sum_mem fun i _ => ?_
      have he : realMatrixCast (c i • Y i) = (c i : ℝ) • realMatrixCast (Y i) := by
        ext u v
        simp [realMatrixCast, Rat.smul_def]
      rw [he, map_smul]
      exact U.smul_mem _ (subset_span (Set.mem_range_self i))
    rw [eq_top_iff]
    intro x _
    have h := htop (mem_top (x := e.symm (x : E)))
    change (sylvesterImage e (realMatrixCast B) (realMatrixCast C))ᗮ.orthogonalProjectionOnto
      (e (e.symm (x : E))) ∈ U at h
    rw [e.apply_symm_apply, orthogonalProjectionOnto_mem_subspace_eq_self] at h
    exact h
set_option maxHeartbeats 1100000 in
omit [Fintype κ] [DecidableEq κ] in
theorem realMatrixCast_pow_mul (Z : Matrix ι κ ℚ) (i : ℕ) :
    realMatrixCast (B ^ i * Z) = (realMatrixCast B) ^ i * realMatrixCast Z := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', pow_succ' (realMatrixCast B), Matrix.mul_assoc,
      Matrix.mul_assoc (realMatrixCast B), ← ih]
    change (B * (B ^ i * Z)).map (algebraMap ℚ ℝ) = _
    rw [Matrix.map_mul]
    rfl
variable {B C}
set_option maxHeartbeats 1100000 in
theorem primary_real_sylvester_orbit {f : Polynomial ℚ} {m : ℕ} {Z : Matrix ι κ ℚ}
    (hf : Irreducible f) (hB : B.charpoly = f)
    (hC : C.charpoly = f ^ (m+1))
    (hA : minpoly ℚ (fromBlocks B Z 0 C) = f ^ (m+2)) :
    LinearIndependent ℝ (fun i : Fin f.natDegree =>
      (sylvesterProjection e (realMatrixCast B) (realMatrixCast C)) ((realMatrixCast B) ^ i.val * realMatrixCast Z)) ∧
    finrank ℝ (sylvesterImage e (realMatrixCast B) (realMatrixCast C))ᗮ = f.natDegree := by
  let b := basisOfLinearIndependentOfCardEqFinrank' _
    (primary_sylvester_orbit hf hB hC hA)
    ((Fintype.card_fin _).trans (primary_sylvester_finrank hf hB hC hA).symm)
  obtain ⟨hi,hs⟩ := real_sylvester_basis B C e (fun i : Fin f.natDegree => B ^ i.val * Z)
    b (by intro i; simp [b])
  simp only [realMatrixCast_pow_mul] at hi hs
  have hd := finrank_span_eq_card hi
  rw [hs, finrank_top, Fintype.card_fin] at hd
  exact ⟨hi,hd⟩
end
end Matrices
end
section -- FrameBox
namespace Matrices.ReducedFrame
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {v w : Fin n → E} {u : Fin n → Fin n → ℝ}
set_option maxHeartbeats 1100000 in
theorem last_coordinate_bound (h : ReducedFrame v w u) (c : Fin n → ℤ) (j : Fin n)
    (hlast : ∀ i, j < i → c i = 0) :
    |(c j : ℝ)| * ‖w j‖ ≤ ‖∑ i, c i • v i‖ := by
  have hc := h.coordinate_bound c j
  rw [Finset.sum_eq_single j, h.diag j, mul_one] at hc
  · exact hc
  · intro i _ hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [h.lower j i hlt, mul_zero]
    · rw [hlast i hgt, Int.cast_zero, zero_mul]
  · simp
set_option maxHeartbeats 1100000 in
theorem eq_of_residues (h : ReducedFrame v w u) {D : ℝ}
    (c d : Fin n → ℤ) (hD : ‖(∑ i, d i • v i) - ∑ i, c i • v i‖ ≤ D)
    (he : ∀ i, (c i : ZMod (⌊D / ‖w i‖⌋₊ + 1)) = ↑(d i)) : c = d := by
  by_contra hne
  let s := Finset.univ.filter fun i => c i ≠ d i
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let j := s.max' hs
  have hj : c j ≠ d j := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hlast : ∀ i, j < i → d i - c i = 0 := by
    intro i hi
    apply sub_eq_zero.mpr
    by_contra hneq
    exact hi.not_ge (s.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hneq⟩))
  have hb := h.last_coordinate_bound (fun i => d i - c i) j hlast
  simp only [sub_smul, Finset.sum_sub_distrib] at hb
  have hupper := (le_div_iff₀ (norm_pos_iff.mpr (h.nz j))).mpr (hb.trans hD)
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (he j)
  have hlow : (↑(⌊D / ‖w j‖⌋₊ + 1) : ℤ) ≤ |d j - c j| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hj))) (by
      rcases le_or_gt 0 (d j - c j) with hl | hl
      · rwa [abs_of_nonneg hl]
      · rwa [abs_of_neg hl, dvd_neg])
  have hlowR := (Int.cast_le (R := ℝ)).mpr hlow
  rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one, Int.cast_abs] at hlowR
  exact (Nat.lt_floor_add_one _).not_ge (hlowR.trans hupper)
set_option maxHeartbeats 1100000 in
theorem card_ball (h : ReducedFrame v w u) {R : ℝ} (s : Finset (Fin n → ℤ))
    (hs : ∀ c ∈ s, ‖∑ i, c i • v i‖ ≤ R) :
    s.card ≤ ∏ i, (⌊2 * R / ‖w i‖⌋₊ + 1) := by
  classical
  let F : s → ((i : Fin n) → ZMod (⌊2 * R / ‖w i‖⌋₊ + 1)) := fun c i => ↑(c.val i)
  have hf : Function.Injective F := by
    intro c d hcd
    refine Subtype.ext (h.eq_of_residues (D := 2 * R) c.val d.val ?_ (fun i => congrFun hcd i))
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hs d.val d.property) (hs c.val c.property))
  simpa only [Fintype.card_coe, Fintype.card_pi, ZMod.card]
    using Fintype.card_le_of_injective F hf
end Matrices.ReducedFrame
end
section -- LatticeCount
namespace Matrices.ReducedFrame
open Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {v w : Fin n → E} {u : Fin n → Fin n → ℝ}
set_option maxHeartbeats 1100000 in
theorem count_points (h : ReducedFrame v w u) {R : ℝ} (s : Finset E)
    (hs : ∀ x ∈ s, x ∈ span ℤ (Set.range v) ∧ ‖x‖ ≤ R) :
    s.card ≤ ∏ i, (⌊2 * R / ‖w i‖⌋₊ + 1) := by
  classical
  have hc (x : s) := (Submodule.mem_span_range_iff_exists_fun _).mp (hs x x.property).1
  choose c he using hc
  have hi : Function.Injective c := by
    intro x y heq
    apply Subtype.ext
    rw [← he x, ← he y, heq]
  have hb : ∀ z ∈ Finset.univ.image c, ‖∑ i, z i • v i‖ ≤ R := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    rw [he x]
    exact (hs x x.property).2
  simpa only [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_coe]
    using h.card_ball _ hb
end Matrices.ReducedFrame
end
section -- CountMinima
namespace Matrices.ReducedFrame
open Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {v w : Fin n → E} {u : Fin n → Fin n → ℝ}
set_option maxHeartbeats 1100000 in
private theorem floor_step {R a c m : ℝ} (hR : 0 ≤ R) (ha : 0 < a) (hc : 0 ≤ c)
    (hm : 0 < m) (h : m ≤ c * a) :
    (⌊2 * R / a⌋₊ : ℝ) + 1 ≤ (1 + 2 * c) * max 1 (R / m) := by
  have hd : 2 * R / a ≤ (2 * c) * (R / m) := by
    rw [← mul_div_assoc, div_le_div_iff₀ ha hm]
    calc
      _ ≤ 2 * R * (c * a) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  rw [add_mul, one_mul, add_comm _ (1 : ℝ)]
  exact add_le_add (le_max_left _ _) ((Nat.floor_le (by positivity)).trans
    (hd.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))))
set_option maxHeartbeats 1100000 in
theorem count_points_minima (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v)
    {R : ℝ} (hR : 0 ≤ R) (s : Finset E)
    (hs : ∀ x ∈ s, x ∈ span ℤ (Set.range v) ∧ ‖x‖ ≤ R) :
    (s.card : ℝ) ≤ (1 + 2 * (n * (2:ℝ)^n * 2^n))^n *
      ∏ i : Fin n, max 1 (R / successive (span ℤ (Set.range v)) i.val) := by
  have hc := (Nat.cast_le (α := ℝ)).mpr (h.count_points s hs)
  rw [Nat.cast_prod] at hc
  let c := n * (2:ℝ)^n * 2^n
  have hprod : (1 + 2 * c)^n = ∏ _i : Fin n, (1 + 2 * c) := by simp
  rw [hprod, ← Finset.prod_mul_distrib]
  refine hc.trans (Finset.prod_le_prod (fun _ _ => by positivity) ?_)
  intro i _
  rw [Nat.cast_add, Nat.cast_one]
  have ha := norm_pos_iff.mpr (h.nz i)
  have hm := h.minima hv i
  exact floor_step hR ha (by unfold c; positivity) (lt_of_lt_of_le (by positivity) hm.1) hm.2
end Matrices.ReducedFrame
end
section -- OrbitLatticeCount
namespace Matrices
open Module Submodule MeasureTheory
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} (Γ : Submodule ℤ E) {v : Fin d → E} {L : ℝ}
set_option maxHeartbeats 1100000 in
theorem successive_of_orbit (hL : 1 ≤ L) (hv : LinearIndependent ℝ v)
    (hΓ : ∀ i, v i ∈ Γ) (h : ∀ i, ‖v i‖ ≤ L ^ (i.val+1)) (j : Fin d) :
    successive Γ j.val ≤ L ^ (j.val+1) := by
  let ι := Fin.castLE j.isLt
  have hi := hv.comp ι (Fin.castLE_injective j.isLt)
  apply csInf_le
  · exact ⟨0,fun _ hr => hr.1⟩
  refine ⟨pow_nonneg (zero_le_one.trans hL) _, ?_⟩
  refine le_trans (le_of_eq ((finrank_span_eq_card hi).trans (Fintype.card_fin _)).symm) ?_
  apply finrank_mono
  apply span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨hΓ _, (h _).trans (pow_le_pow_right₀ hL (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)))⟩
set_option maxHeartbeats 1100000 in
def orbitCountConstant (d : ℕ) : ℝ :=
  ((2:ℝ)^d)^d * (1 + 2 * (d * (2:ℝ)^d * 2^d))^d
set_option maxHeartbeats 1100000 in
theorem count_orbit_lattice [MeasurableSpace E] [BorelSpace E] [DiscreteTopology Γ]
    (hd : finrank ℝ E = d) (hL : 1 ≤ L) (hv : LinearIndependent ℝ v)
    (hΓ : ∀ i, v i ∈ Γ) (h : ∀ i, ‖v i‖ ≤ L ^ (i.val+1))
    (s : Finset E) (hs : ∀ x ∈ s, x ∈ Γ ∧ ‖x‖ ≤ L) :
    ZLattice.covolume Γ * (s.card : ℝ) ≤ orbitCountConstant d * L ^ (d + d*(d-1)/2) := by
  have hf : span ℝ (Γ : Set E) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top, hd, ← Fintype.card_fin d, ← finrank_span_eq_card hv]
    exact finrank_mono (span_mono (Set.range_subset_iff.mpr hΓ))
  have : IsZLattice ℝ Γ := ⟨hf⟩
  obtain ⟨a,w,u,hr,ha,hg⟩ := exists_reduced_frame Γ hf hd
  have hp (i : Fin d) : 0 < successive Γ i.val := by
    have hh := (hr.minima ha i).1
    rw [hg] at hh
    exact lt_of_lt_of_le (div_pos (norm_pos_iff.mpr (hr.nz _)) (by positivity)) hh
  have hL0 := zero_le_one.trans hL
  have hc := hr.count_points_minima ha hL0 s (by rwa [hg])
  rw [hg] at hc
  have hm := (div_le_iff₀ (by positivity)).mp (minima_product Γ hf hd).1
  have hp' : (∏ i : Fin d, successive Γ i.val) * (∏ i : Fin d, max 1 (L / successive Γ i.val))
      ≤ L ^ (d + d*(d-1)/2) := by
    rw [← Finset.prod_mul_distrib]
    calc
      _ ≤ ∏ i : Fin d, L ^ (i.val+1) := by
        refine Finset.prod_le_prod (fun i _ => mul_nonneg (hp i).le (by positivity)) ?_
        intro i _
        rw [mul_max_of_nonneg _ _ (hp i).le, mul_one, mul_div_cancel₀ _ (hp i).ne']
        exact max_le (successive_of_orbit Γ hL hv hΓ h i)
          (le_self_pow₀ hL (Nat.succ_ne_zero _))
      _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range
          (fun i => i), Finset.sum_range_id]
        simp [add_comm]
  refine (mul_le_mul hm hc (Nat.cast_nonneg _) ((ZLattice.covolume_pos Γ volume).le.trans hm)).trans ?_
  unfold orbitCountConstant
  exact (le_of_eq (by ac_rfl)).trans (mul_le_mul_of_nonneg_left hp' (by positivity))
end
end Matrices
end
section -- IntegralFiber
open MeasureTheory
open scoped ENNReal
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem integral_fiber {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Submodule ℝ E}
    {μ : Measure E} {ν : Measure P} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    [SFinite μ] [SFinite ν]
    {Γ : AddSubgroup E} [Countable Γ]
    {s : Set E} {t : Set P} (hs : IsAddFundamentalDomain Γ s μ)
    (ht : IsAddFundamentalDomain (sectionGroup Γ P) t ν)
    (F : E →+ P) (hF : Measurable F) (hsur : Function.Surjective F)
    (hL : ∀ a ∈ Γ, (F a : E) ∈ Γ) {z : E} (hz : z ∈ Γ)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    ν t * (∫⁻ x in s, ∑' a : {x : Γ // x.val - z ∈ P},
      f (a.val.val + (F x : E)) ∂μ) = μ s * ∫⁻ y : P, f (z + y.val) ∂ν := by
  let e := fiberCoset Γ P hz
  have : Countable (sectionGroup Γ P) := e.injective.countable
  have hg : Measurable (fun u : P => f (z + u.val)) :=
    hf.comp (measurable_const.add continuous_subtype_val.measurable)
  refine Eq.trans ?_ (fiber_average hs ht F hF hsur hL hg)
  congr 1
  apply lintegral_congr
  intro x
  rw [← e.tsum_eq]
  apply tsum_congr
  intro a
  change f ((z + (a.val : E)) + (F x : E)) = f (z + ((a.val : E) + (F x : E)))
  rw [add_assoc]
end Matrices
end
section -- SliceBound
open MeasureTheory Metric
open scoped ENNReal
namespace Matrices
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Submodule ℝ E} {z : E}
set_option maxHeartbeats 1100000 in
theorem slice_mem (hz : ∀ u : P, inner ℝ z (u : E) = 0)
    {u : P} {L : ℝ} (hu : z + (u : E) ∈ closedBall (0 : E) L) :
    ‖z‖ ≤ L ∧ u ∈ closedBall (0 : P) L := by
  rw [mem_closedBall, dist_zero_right] at hu ⊢
  have he := norm_add_sq_real z (u : E)
  rw [hz u, mul_zero, add_zero] at he
  constructor
  · exact le_trans (le_of_sq_le_sq (he ▸ le_add_of_nonneg_right (sq_nonneg _))
      (norm_nonneg _)) hu
  · change ‖(u : E)‖ ≤ L
    exact le_trans (le_of_sq_le_sq (he ▸ le_add_of_nonneg_left (sq_nonneg _))
      (norm_nonneg _)) hu
set_option maxHeartbeats 1100000 in
theorem slice_bound [MeasurableSpace P] (ν : Measure P)
    (hz : ∀ u : P, inner ℝ z (u : E) = 0) (L : ℝ) :
    (∫⁻ u : P, (closedBall (0 : E) L).indicator (fun _ => (1 : ℝ≥0∞)) (z + (u : E)) ∂ν)
      ≤ if ‖z‖ ≤ L then ν (closedBall (0 : P) L) else 0 := by
  split
  · refine le_trans (lintegral_mono ?_) (lintegral_indicator_one_le _)
    intro u
    dsimp only
    by_cases h : z + (u : E) ∈ closedBall (0 : E) L
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (slice_mem hz h).2]
      exact le_rfl
    · rw [Set.indicator_of_notMem h]
      exact bot_le
  · rename_i h
    have hu (u : P) : z + (u : E) ∉ closedBall (0 : E) L :=
      fun hm => h (slice_mem hz hm).1
    simp [Set.indicator_of_notMem, hu]
end Matrices
end
section -- SliceShift
open MeasureTheory Metric
open scoped ENNReal
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem slice_bound_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Submodule ℝ E} [P.HasOrthogonalProjection] [MeasurableSpace P] [MeasurableAdd P]
    (ν : Measure P) [ν.IsAddLeftInvariant] (z : E) (R : ℝ) :
    (∫⁻ u : P, (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ≥0∞)) (z + (u : E)) ∂ν)
      ≤ if ‖z - (P.orthogonalProjectionOnto z : E)‖ ≤ R then ν (closedBall (0 : P) R) else 0 := by
  let p : P := P.orthogonalProjectionOnto z
  have hz : ∀ u : P, inner ℝ (z - (p : E)) (u : E) = 0 := fun u =>
    (P.mem_orthogonal' _).mp (Submodule.sub_starProjection_mem_orthogonal (K := P) z) u u.property
  let f (u : P) := (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ≥0∞)) (z - (p : E) + (u : E))
  have he : (∫⁻ u : P, f (p + u) ∂ν) = ∫⁻ u : P, f u ∂ν := lintegral_add_left_eq_self f p
  have heq (u : P) : z - (p : E) + ((p + u : P) : E) = z + (u : E) := by
    rw [Submodule.coe_add, ← add_assoc, sub_add_cancel]
  simp only [f, heq] at he
  exact he.le.trans (slice_bound ν hz R)
end Matrices
end
section -- BallScale
open MeasureTheory Metric Module
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem haar_ball_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {R : ℝ} (hR : 0 ≤ R) :
    μ (closedBall (0 : E) R) = ENNReal.ofReal R ^ finrank ℝ E * μ (closedBall (0 : E) 1) := by
  rw [Measure.addHaar_closedBall' μ 0 hR, ENNReal.ofReal_pow hR]
end Matrices
end
section -- RationalSlice
open MeasureTheory Metric Module
open scoped ENNReal
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem rational_slice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {P : Submodule ℝ E}
    {μ : Measure E} {ν : Measure P} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    {Γ : AddSubgroup E} [Countable Γ]
    {s : Set E} {t : Set P} (hs : IsAddFundamentalDomain Γ s μ)
    (ht : IsAddFundamentalDomain (sectionGroup Γ P) t ν)
    (F : E →+ P) (hF : Measurable F) (hsur : Function.Surjective F)
    (hL : ∀ a ∈ Γ, (F a : E) ∈ Γ) {z : E} (hz : z ∈ Γ) {R : ℝ} (hR : 0 ≤ R) :
    ν t * (∫⁻ x in s, ∑' a : {x : Γ // x.val - z ∈ P},
      (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ≥0∞)) (a.val.val + (F x : E)) ∂μ) ≤
    μ s * (if ‖z - (P.orthogonalProjectionOnto z : E)‖ ≤ R then
      ENNReal.ofReal R ^ finrank ℝ P * ν (closedBall (0 : P) 1) else 0) := by
  have hf : Measurable ((closedBall (0 : E) R).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator measurableSet_closedBall
  rw [integral_fiber hs ht F hF hsur hL hz hf, ← haar_ball_scale ν hR]
  exact mul_le_mul_of_nonneg_left (slice_bound_shift ν z R) bot_le
end Matrices
end
section -- FiberBound
open MeasureTheory Metric Module Submodule
open scoped ENNReal
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem fiber_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Submodule ℝ E} {Γ : AddSubgroup E} [Countable Γ]
    {u : Set E} {s : Set P} {t : Set Pᗮ} (hu : IsAddFundamentalDomain Γ u volume)
    (hu' : volume u ≠ ⊤)
    (hs : ExactCell (sectionGroup Γ P) s)
    (ht : ExactCell (Γ.map Pᗮ.orthogonalProjectionOnto.toLinearMap.toAddMonoidHom) t)
    (hms : MeasurableSet s) (hmt : MeasurableSet t)
    (F : E →+ P) (hF : Measurable F) (hsur : Function.Surjective F)
    (hL : ∀ a ∈ Γ, (F a : E) ∈ Γ) {z : E} (hz : z ∈ Γ) {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ x in u, ∑' a : {x : Γ // x.val - z ∈ P},
      (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ≥0∞)) (a.val.val + (F x : E))) /
      volume u ≤
    (volume t / volume u) * (if ‖z - (P.orthogonalProjectionOnto z : E)‖ ≤ R then
      ENNReal.ofReal R ^ finrank ℝ P * volume (closedBall (0 : P) 1) else 0) := by
  have he := cell_volume hu hs ht hms hmt
  have h0 := hu.measure_ne_zero (NeZero.ne _)
  have hh := rational_slice hu (exactCell_fundamental hs hms volume) F hF hsur hL hz hR
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm (volume t)]
  apply mul_le_mul_of_nonneg_right _ bot_le
  apply (ENNReal.mul_le_mul_iff_right h0 hu').mp
  have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ volume t from bot_le)
  rw [← mul_assoc, mul_comm (volume t) (volume s), ← he] at hm
  exact hm.trans (le_of_eq (by ac_rfl))
end Matrices
end
section -- LatticeFiber
open MeasureTheory Submodule Metric Module
open scoped ENNReal
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem lattice_fiber {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] (hΓ : span ℝ (Γ : Set E) = ⊤)
    {P : Submodule ℝ E} (F : E →ₗ[ℝ] P) (hsur : Function.Surjective F)
    (hL : ∀ a ∈ Γ, (F a : E) ∈ Γ)
    {u : Set E} (hu : IsAddFundamentalDomain Γ.toAddSubgroup u volume)
    {z : E} (hz : z ∈ Γ) {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ x in u, ∑' a : {x : Γ // x.val - z ∈ P},
      (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ≥0∞)) (a.val.val + (F x : E))) /
      volume u ≤
    (addCovolume (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)).toAddSubgroup
      Pᗮ volume / volume u) * (if ‖Pᗮ.orthogonalProjectionOnto z‖ ≤ R then
      ENNReal.ofReal R ^ finrank ℝ P * volume (closedBall (0 : P) 1) else 0) := by
  let L := Γ.comap (P.subtype.restrictScalars ℤ)
  let Δ := Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)
  have hl := section_full Γ P hΓ F hsur hL
  have : DiscreteTopology L := section_discrete Γ P
  have : DiscreteTopology Δ := projection_discrete Γ P hl
  have : IsZLattice ℝ Γ := ⟨hΓ⟩
  have : IsZLattice ℝ Δ := ⟨projection_full Γ P hΓ⟩
  have : Countable Γ.toAddSubgroup := inferInstanceAs (Countable Γ)
  have : Countable Δ.toAddSubgroup := inferInstanceAs (Countable Δ)
  obtain ⟨s,hms,hs,_⟩ := full_cell L hl volume
  obtain ⟨t,hmt,ht,_⟩ := full_cell Δ (projection_full Γ P hΓ) volume
  obtain ⟨v,hmv,hv,hfin⟩ := full_cell Γ hΓ volume
  have hu' : volume u ≠ ⊤ := by
    rw [hu.measure_eq (exactCell_fundamental hv hmv volume)]
    exact hfin
  have he := (exactCell_fundamental ht hmt volume).covolume_eq_volume volume
  rw [he, ← norm_sub_projection]
  exact fiber_bound hu hu' hs ht hms hmt F.toAddMonoidHom
    F.continuous_of_finiteDimensional.measurable hsur hL hz hR
end Matrices
end
section -- WeightedCokerLattice
namespace Matrices
open Matrix Submodule Module
noncomputable section
variable {ι κ E : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : Matrix ι κ ℝ ≃ₗ[ℝ] E)
set_option maxHeartbeats 1100000 in
def weightedBlockLattice : Submodule ℤ E :=
  span ℤ (Set.range ((Matrix.stdBasis ℝ ι κ).map e))
set_option maxHeartbeats 1100000 in
instance weightedBlockLattice_discrete : DiscreteTopology (weightedBlockLattice e) := by
  unfold weightedBlockLattice
  infer_instance
set_option maxHeartbeats 1100000 in
instance weightedBlockLattice_full : IsZLattice ℝ (weightedBlockLattice e) := by
  unfold weightedBlockLattice
  infer_instance
set_option maxHeartbeats 1100000 in
omit [FiniteDimensional ℝ E] in
theorem mem_weightedBlockLattice (X : Matrix ι κ ℝ) :
    e X ∈ weightedBlockLattice e ↔ X ∈ integralBlock ι κ := by
  have he (i : ι) (j : κ) : (Matrix.stdBasis ℝ ι κ).repr X (i,j) = X i j := by
    have hh := congrArg (fun M : Matrix ι κ ℝ => M i j) ((Matrix.stdBasis ℝ ι κ).sum_repr X)
    simpa [Fintype.sum_prod_type, Matrix.sum_apply, Matrix.stdBasis_eq_single,
      Matrix.single_apply, ite_and] using hh
  rw [weightedBlockLattice, Basis.mem_span_iff_repr_mem]
  simp only [Basis.map_repr, LinearEquiv.trans_apply, e.symm_apply_apply, Set.mem_range, Prod.forall, he]
  rfl
variable (B : Matrix ι ι ℝ) (C : Matrix κ κ ℝ)
set_option maxHeartbeats 1100000 in
def weightedSylvesterMap : E →ₗ[ℝ] sylvesterImage e B C :=
  (e.toLinearMap.comp ((sylvester B C).comp e.symm.toLinearMap)).codRestrict
    (sylvesterImage e B C) (fun x => ⟨_,⟨e.symm x,rfl⟩,rfl⟩)
set_option maxHeartbeats 1100000 in
omit [DecidableEq ι] [DecidableEq κ] [FiniteDimensional ℝ E] in
theorem weightedSylvesterMap_surjective : Function.Surjective (weightedSylvesterMap e B C) := by
  rintro ⟨_,Y,⟨X,rfl⟩,rfl⟩
  refine ⟨e X, Subtype.ext ?_⟩
  change e (sylvester B C (e.symm (e X))) = _
  rw [e.symm_apply_apply]
  rfl
set_option maxHeartbeats 1100000 in
omit [FiniteDimensional ℝ E] in
theorem weightedSylvesterMap_integral (hb : B ∈ integralBlock ι ι) (hc : C ∈ integralBlock κ κ)
    (x : E) (hx : x ∈ weightedBlockLattice e) :
    (weightedSylvesterMap e B C x : E) ∈ weightedBlockLattice e := by
  obtain ⟨X,rfl⟩ := e.surjective x
  change e (sylvester B C (e.symm (e X))) ∈ _
  rw [e.symm_apply_apply, mem_weightedBlockLattice]
  exact sylvester_integral hb hc X ((mem_weightedBlockLattice e X).mp hx)
set_option maxHeartbeats 1100000 in
def weightedCokerLattice : Submodule ℤ (sylvesterImage e B C)ᗮ :=
  (weightedBlockLattice e).map
    ((sylvesterImage e B C)ᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)
set_option maxHeartbeats 1100000 in
theorem weightedCokerLattice_discrete (hb : B ∈ integralBlock ι ι) (hc : C ∈ integralBlock κ κ) :
    DiscreteTopology (weightedCokerLattice e B C) := by
  let Γ := weightedBlockLattice e
  let P := sylvesterImage e B C
  have : DiscreteTopology (Γ.comap (P.subtype.restrictScalars ℤ)) := section_discrete Γ P
  exact projection_discrete Γ P (section_full Γ P IsZLattice.span_top (weightedSylvesterMap e B C)
    (weightedSylvesterMap_surjective e B C) (weightedSylvesterMap_integral e B C hb hc))
section Primary
variable {R : Matrix ι ι ℝ} {S : Matrix κ κ ℝ}
    (hR : IsUnit R.det) (hS : IsUnit S.det)
    {A : Matrix ι ι ℚ} {D : Matrix κ κ ℚ} {Z : Matrix ι κ ℚ}
    {f : Polynomial ℚ} {m : ℕ} {L : ℝ}
set_option maxHeartbeats 1100000 in
theorem primary_weighted_lattice_count (hf : Irreducible f) (hA : A.charpoly = f)
    (hD : D.charpoly = f ^ (m+1))
    (hmin : minpoly ℚ (fromBlocks A Z 0 D) = f ^ (m+2))
    (ha : (realMatrixCast A) ∈ integralBlock ι ι) (hd : (realMatrixCast D) ∈ integralBlock κ κ)
    (hz : (realMatrixCast Z) ∈ integralBlock ι κ)
    (hL : 1 ≤ L) (h : frob (R * (realMatrixCast A) * R⁻¹) ≤ L)
    (hy : ‖sylvesterProjection (weightedMatrixEquiv hR hS) (realMatrixCast A) (realMatrixCast D) (realMatrixCast Z)‖ ≤ L)
    (s : Finset (sylvesterImage (weightedMatrixEquiv hR hS) (realMatrixCast A) (realMatrixCast D))ᗮ)
    (hs : ∀ x ∈ s, x ∈ weightedCokerLattice (weightedMatrixEquiv hR hS) (realMatrixCast A) (realMatrixCast D) ∧ ‖x‖ ≤ L) :
    ZLattice.covolume (weightedCokerLattice (weightedMatrixEquiv hR hS) (realMatrixCast A) (realMatrixCast D)) * (s.card : ℝ) ≤
      orbitCountConstant f.natDegree * L ^ (f.natDegree + f.natDegree*(f.natDegree-1)/2) := by
  have : DiscreteTopology (weightedCokerLattice (weightedMatrixEquiv hR hS) (realMatrixCast A) (realMatrixCast D)) :=
    weightedCokerLattice_discrete (weightedMatrixEquiv hR hS) (realMatrixCast A) (realMatrixCast D) ha hd
  obtain ⟨hi,hr⟩ := primary_real_sylvester_orbit (weightedMatrixEquiv hR hS) hf hA hD hmin
  refine count_orbit_lattice _ hr hL hi ?_ (fun i =>
    weighted_sylvester_orbit_bound hR hS (realMatrixCast D) h hy i.val) s hs
  intro i
  have hu (j : ℕ) : (realMatrixCast A) ^ j * (realMatrixCast Z) ∈ integralBlock ι κ := by
    induction j with
    | zero => simpa using hz
    | succ j ih =>
      rw [pow_succ', Matrix.mul_assoc]
      exact integralBlock_mul ha ih
  exact ⟨_,(mem_weightedBlockLattice (weightedMatrixEquiv hR hS) _).mpr (hu i.val),rfl⟩
end Primary
end
end Matrices
end
section -- WeightedCube
namespace Matrices
open MeasureTheory Submodule Metric Module Matrix
open scoped ENNReal Matrix.Norms.Elementwise
noncomputable section
variable {ι κ E : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : Matrix ι κ ℝ ≃ₗ[ℝ] E)
set_option maxHeartbeats 1100000 in
def weightedBlockEquiv : Matrix ι κ ℤ ≃ weightedBlockLattice e :=
  (integralBlockEquiv ι κ).trans
    (Equiv.subtypeEquiv e.toEquiv fun X => (mem_weightedBlockLattice e X).symm)
set_option maxHeartbeats 1100000 in
theorem weightedCube_fundamental :
    IsAddFundamentalDomain (weightedBlockLattice e).toAddSubgroup (e '' matrixCube ι κ) volume := by
  let _ : BorelSpace (Matrix ι κ ℝ) := inferInstanceAs (BorelSpace (ι → κ → ℝ))
  have hm := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  apply exactCell_fundamental _ (hm.measurableSet_image' (matrixCube_measurable ι κ))
  intro x
  obtain ⟨X,rfl⟩ := e.surjective x
  obtain ⟨z,hz,hz'⟩ := matrixCube_exact ι κ X
  refine ⟨⟨e z.val,(mem_weightedBlockLattice e z.val).mpr z.property⟩, ?_, ?_⟩
  · exact ⟨z.val+X,hz,map_add e _ _⟩
  · rintro ⟨y,hy⟩ ⟨Y,hY,he⟩
    obtain ⟨Z,rfl⟩ := e.surjective y
    have hh : Y = Z + X := e.injective (he.trans (map_add e Z X).symm)
    have hZ : Z ∈ integralBlock ι κ := (mem_weightedBlockLattice e Z).mp hy
    rw [hh] at hY
    have h := hz' ⟨Z,hZ⟩ hY
    exact Subtype.ext (congrArg e (congrArg Subtype.val h))
set_option maxHeartbeats 1100000 in
omit [DecidableEq ι] [DecidableEq κ] in
theorem matrix_vec_volume :
    MeasurePreserving (matrix_vec_equiv (ι := ι) (κ := κ)) (matrixVolume ι κ) volume := by
  have hm : Measurable (matrix_vec_equiv (ι := ι) (κ := κ)) :=
    Measurable.of_eval fun _ => Matrix.measurable_apply
  refine ⟨hm, Eq.symm ?_⟩
  rw [volume_pi]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : matrix_vec_equiv ⁻¹' (Set.univ.pi s) =
      {X : Matrix ι κ ℝ | ∀ i j, X i j ∈ s (j,i)} := by
    ext X
    simp [Set.mem_pi]
    rw [forall_comm]
    rfl
  rw [he, matrixVolume_box ι κ (fun i j => s (j,i)), Fintype.prod_prod_type, Finset.prod_comm]
variable {R : Matrix ι ι ℝ} {S : Matrix κ κ ℝ}
    (hR : IsUnit R.det) (hS : IsUnit S.det)
set_option maxHeartbeats 1100000 in
theorem weightedMatrix_map_volume :
    Measure.map (weightedMatrixEquiv hR hS) (matrixVolume ι κ) =
      ENNReal.ofReal ((|R.det| ^ Fintype.card κ * |S.det| ^ Fintype.card ι)⁻¹) • volume := by
  let _ : BorelSpace (Matrix ι κ ℝ) := inferInstanceAs (BorelSpace (ι → κ → ℝ))
  have hp := (PiLp.volume_preserving_toLp (κ × ι)).comp
    (matrix_vec_volume (ι := ι) (κ := κ))
  ext t ht
  have hm : Measurable (weightedMatrixEquiv hR hS) := (weightedMatrixEquiv hR hS).toContinuousLinearEquiv.toHomeomorph.measurable
  rw [Measure.map_apply hm ht, Measure.smul_apply, smul_eq_mul]
  let f := WithLp.toLp 2 ∘ (matrix_vec_equiv (ι := ι) (κ := κ))
  change matrixVolume ι κ (matrix_transport R S ⁻¹' (f ⁻¹' t)) = _
  rw [matrix_transport_preimage _ hR.ne_zero hS.ne_zero, hp.measure_preimage ht.nullMeasurableSet]
set_option maxHeartbeats 1100000 in
theorem weightedMatrix_lintegral (G : EuclideanSpace ℝ (κ × ι) → ℝ≥0∞) :
    (∫⁻ X in matrixCube ι κ, G (weightedMatrixEquiv hR hS X) ∂matrixVolume ι κ) =
      ENNReal.ofReal ((|R.det| ^ Fintype.card κ * |S.det| ^ Fintype.card ι)⁻¹) *
        ∫⁻ x in weightedMatrixEquiv hR hS '' matrixCube ι κ, G x := by
  let _ : BorelSpace (Matrix ι κ ℝ) := inferInstanceAs (BorelSpace (ι → κ → ℝ))
  have hm : MeasurableEmbedding (weightedMatrixEquiv hR hS) :=
    (weightedMatrixEquiv hR hS).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hh := hm.measurableSet_image' (matrixCube_measurable ι κ)
  have he := Measure.restrict_map (μ := matrixVolume ι κ) hm.measurable hh
  rw [Set.preimage_image_eq _ hm.injective, weightedMatrix_map_volume, Measure.restrict_smul] at he
  rw [← hm.lintegral_map G, ← he, lintegral_smul_measure, smul_eq_mul]
end
end Matrices
end
section -- LatticeFiberSum
namespace Matrices
open MeasureTheory Submodule Metric Module
open scoped ENNReal
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 1100000 in
theorem lattice_fiber_unnormalized (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    (hΓ : span ℝ (Γ : Set E) = ⊤)
    {P : Submodule ℝ E} (F : E →ₗ[ℝ] P) (hsur : Function.Surjective F)
    (hL : ∀ a ∈ Γ, (F a : E) ∈ Γ)
    {u : Set E} (hu : IsAddFundamentalDomain Γ.toAddSubgroup u volume)
    {z : E} (hz : z ∈ Γ) {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ x in u, ∑' a : {x : Γ // x.val - z ∈ P},
      (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ≥0∞)) (a.val.val + (F x : E))) ≤
    ENNReal.ofReal (ZLattice.covolume
      (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ))) *
      (if ‖Pᗮ.orthogonalProjectionOnto z‖ ≤ R then
      ENNReal.ofReal R ^ finrank ℝ P * volume (closedBall (0 : P) 1) else 0) := by
  let Δ := Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)
  have : DiscreteTopology (Γ.comap (P.subtype.restrictScalars ℤ)) := section_discrete Γ P
  have : DiscreteTopology Δ := projection_discrete Γ P (section_full Γ P hΓ F hsur hL)
  have : IsZLattice ℝ Γ := ⟨hΓ⟩
  have : IsZLattice ℝ Δ := ⟨projection_full Γ P hΓ⟩
  have : Countable Γ.toAddSubgroup := inferInstanceAs (Countable Γ)
  have : Countable Δ.toAddSubgroup := inferInstanceAs (Countable Δ)
  obtain ⟨t,hmt,ht,ht'⟩ := full_cell Δ (projection_full Γ P hΓ) volume
  obtain ⟨v,hmv,hv,hfin⟩ := full_cell Γ hΓ volume
  have hu' : volume u ≠ ⊤ := by
    rw [hu.measure_eq (exactCell_fundamental hv hmv volume)]
    exact hfin
  have h0 := hu.measure_ne_zero (NeZero.ne _)
  have hd : addCovolume Δ.toAddSubgroup Pᗮ volume ≠ ⊤ := by
    rw [(exactCell_fundamental ht hmt volume).covolume_eq_volume volume]
    exact ht'
  have hh := lattice_fiber Γ hΓ F hsur hL hu hz hR
  have he : ENNReal.ofReal (ZLattice.covolume Δ) = addCovolume Δ.toAddSubgroup Pᗮ volume := ENNReal.ofReal_toReal hd
  rw [he]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm _ (volume u)⁻¹] at hh
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.inv_ne_zero.mpr hu')
    (ENNReal.inv_ne_top.mpr h0)).mp hh
set_option maxHeartbeats 1100000 in
theorem lattice_fiber_sum (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    (hΓ : span ℝ (Γ : Set E) = ⊤)
    {P : Submodule ℝ E} (F : E →ₗ[ℝ] P) (hsur : Function.Surjective F)
    (hL : ∀ a ∈ Γ, (F a : E) ∈ Γ)
    {u : Set E} (hu : IsAddFundamentalDomain Γ.toAddSubgroup u volume)
    {R : ℝ} (hR : 0 ≤ R) (A : Set Γ) {M : ℝ}
    (hc : ∀ z ∈ A, ‖Pᗮ.orthogonalProjectionOnto z.val‖ ≤ R →
      ∀ s : Finset Pᗮ, (∀ y ∈ s, y ∈ Γ.map
        (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ) ∧ ‖y‖ ≤ R) →
        ZLattice.covolume (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)) *
          (s.card : ℝ) ≤ M) :
    (∫⁻ x in u, ∑' a : Γ, A.indicator (fun a =>
      (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ≥0∞)) (a.val + (F x : E))) a) ≤
    ENNReal.ofReal M * (ENNReal.ofReal R ^ finrank ℝ P * volume (closedBall (0 : P) 1)) := by
  classical
  let Δ := Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)
  have : DiscreteTopology (Γ.comap (P.subtype.restrictScalars ℤ)) := section_discrete Γ P
  have : DiscreteTopology Δ := projection_discrete Γ P (section_full Γ P hΓ F hsur hL)
  have : IsZLattice ℝ Γ := ⟨hΓ⟩
  have : IsZLattice ℝ Δ := ⟨projection_full Γ P hΓ⟩
  let p : Γ → Δ := fun z => ⟨Pᗮ.orthogonalProjectionOnto z.val, z.val,z.property,rfl⟩
  let g (a : Γ) (x : E) := A.indicator (fun a =>
    (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ≥0∞)) (a.val + (F x : E))) a
  let I (a : Γ) := ∫⁻ x in u, g a x
  have hm (a : Γ) : Measurable (g a) := by
    by_cases ha : a ∈ A
    · simp only [g, Set.indicator_of_mem ha]
      exact (measurable_const.indicator measurableSet_closedBall).comp
        (measurable_const.add (continuous_subtype_val.comp F.continuous_of_finiteDimensional).measurable)
    · simp only [g, Set.indicator_of_notMem ha]
      exact measurable_const
  let D := ENNReal.ofReal (ZLattice.covolume Δ)
  let V := ENNReal.ofReal R ^ finrank ℝ P * volume (closedBall (0 : P) 1)
  let good (y : Δ) := (∃ z ∈ A, p z = y) ∧ ‖y.val‖ ≤ R
  have hper (y : Δ) :
      (∑' a : p ⁻¹' {y}, I a.val) ≤ if good y then D * V else 0 := by
    by_cases ha : ∃ z ∈ A, p z = y
    · obtain ⟨z,hz,rfl⟩ := ha
      have he : ∀ a : Γ, a ∈ p ⁻¹' {p z} ↔ a.val - z.val ∈ P := by
        intro a
        change p a = p z ↔ _
        rw [Subtype.ext_iff]
        change Pᗮ.orthogonalProjectionOnto a.val = Pᗮ.orthogonalProjectionOnto z.val ↔ _
        rw [← sub_eq_zero, ← map_sub, orthogonalProjectionOnto_eq_zero_iff, orthogonal_orthogonal]
      let e : (p ⁻¹' {p z}) ≃ {a : Γ // a.val - z.val ∈ P} := Equiv.subtypeEquivRight he
      rw [← e.symm.tsum_eq, ← lintegral_tsum (f := fun a => g (e.symm a).val)
        (fun a => (hm _).aemeasurable)]
      have hb := lattice_fiber_unnormalized Γ hΓ F hsur hL hu z.property hR
      refine le_trans ?_ (hb.trans ?_)
      · apply lintegral_mono
        intro x
        apply ENNReal.tsum_le_tsum
        intro a
        exact Set.indicator_le_self _ _ _
      · have hx : ∃ b ∈ A, p b = p z := ⟨z,hz,rfl⟩
        simp only [good, hx, true_and, D, V, p]
        split <;> simp [Δ]
    · have hnot (a : p ⁻¹' {y}) : a.val ∉ A := fun h => ha ⟨_,h,a.property⟩
      simp only [I,g,Set.indicator_of_notMem (hnot _),lintegral_zero,tsum_zero]
      exact bot_le
  rw [lintegral_tsum (f := g) (fun a => (hm a).aemeasurable), ← ENNReal.tsum_fiberwise I p]
  refine (ENNReal.tsum_le_tsum hper).trans ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro t
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ D]
  apply mul_le_mul_of_nonneg_right _ bot_le
  let s := t.filter good
  by_cases hn : s.Nonempty
  · obtain ⟨y,hy⟩ := hn
    obtain ⟨⟨z,hz,he⟩,hr⟩ := (Finset.mem_filter.mp hy).2
    have hh := hc z hz (by change ‖(p z).val‖ ≤ R; rwa [he]) (s.image Subtype.val) (by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨a.property,(Finset.mem_filter.mp ha).2.2⟩)
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hh
    have hh' := ENNReal.ofReal_le_ofReal hh
    rw [ENNReal.ofReal_mul (ZLattice.covolume_pos Δ volume).le, ENNReal.ofReal_natCast] at hh'
    exact hh'
  · change D * (s.card : ℝ≥0∞) ≤ _
    simp [Finset.not_nonempty_iff_eq_empty.mp hn]
end
end Matrices
end
section -- PrimaryBlockAverage
namespace Matrices
open MeasureTheory Submodule Metric Module Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1100000 in
def primaryFiberConstant (k l : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (orbitCountConstant k) *
    volume (closedBall (0 : EuclideanSpace ℝ (Fin (k*l-k))) 1)
set_option maxHeartbeats 1100000 in
theorem primaryFiberConstant_ne_top (k l : ℕ) : primaryFiberConstant k l ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
set_option maxHeartbeats 1100000 in
private theorem unit_closedBall_volume {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hd : finrank ℝ E = n) :
    volume (closedBall (0 : E) 1) = volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  subst n
  rw [← ((stdOrthonormalBasis ℝ E).measurePreserving_repr_symm).measure_preimage
    measurableSet_closedBall.nullMeasurableSet, LinearIsometryEquiv.preimage_closedBall]
  simp
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {B : Matrix ι ι ℚ} {C : Matrix κ κ ℚ}
    {R : Matrix ι ι ℝ} {S : Matrix κ κ ℝ} {L : ℝ} {f : Polynomial ℚ} {m : ℕ}
set_option maxHeartbeats 1100000 in
theorem primary_block_average
    (hf : Irreducible f) (hB : B.charpoly = f) (hC : C.charpoly = f ^ (m+1))
    (hb : (realMatrixCast B) ∈ integralBlock ι ι) (hc : (realMatrixCast C) ∈ integralBlock κ κ)
    (hR : IsUnit R.det) (hS : IsUnit S.det) (hL : 1 ≤ L) (h : frob (R * (realMatrixCast B) * R⁻¹) ≤ L)
    (A : Set (Matrix ι κ ℤ))
    (ha : ∀ Z ∈ A, minpoly ℚ (fromBlocks B (Z.map (Int.castRingHom ℚ)) 0 C) = f ^ (m+2)) :
    (∫⁻ X in matrixCube ι κ, ∑' Z : Matrix ι κ ℤ, A.indicator (fun Z =>
      frobIndicator L (R * (Z.map (Int.cast : ℤ → ℝ) + sylvester (realMatrixCast B) (realMatrixCast C) X) * S)) Z
        ∂matrixVolume ι κ) ≤
    ENNReal.ofReal ((|R.det| ^ Fintype.card κ * |S.det| ^ Fintype.card ι)⁻¹) *
      (primaryFiberConstant (Fintype.card ι) (Fintype.card κ) *
        ENNReal.ofReal L ^ (Fintype.card ι * Fintype.card κ +
          Fintype.card ι * (Fintype.card ι - 1)/2)) := by
  classical
  by_cases hn : A.Nonempty
  swap
  · simp [Set.not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨Z₀,hZ₀⟩ := hn
  let k := Fintype.card ι
  let l := Fintype.card κ
  let e := weightedMatrixEquiv hR hS
  let Γ := weightedBlockLattice e
  let P := sylvesterImage e (realMatrixCast B) (realMatrixCast C)
  let F := weightedSylvesterMap e (realMatrixCast B) (realMatrixCast C)
  let d := weightedBlockEquiv e
  let U := d '' A
  let M := orbitCountConstant k * L ^ (k + k*(k-1)/2)
  let G (x : EuclideanSpace ℝ (κ × ι)) := ∑' a : Γ, U.indicator (fun a =>
    (closedBall 0 L).indicator (fun _ => (1 : ℝ≥0∞)) (a.val + (F x : EuclideanSpace ℝ (κ × ι)))) a
  have hk : f.natDegree = k := by rw [← hB, Matrix.charpoly_natDegree_eq_dim]
  have hL0 := zero_le_one.trans hL
  have hdim := (primary_real_sylvester_orbit e hf hB hC (ha Z₀ hZ₀)).2
  rw [hk] at hdim
  have hp : finrank ℝ P + k = k*l := by
    have hp' := P.finrank_add_finrank_orthogonal
    change finrank ℝ Pᗮ = k at hdim
    rw [hdim] at hp'
    exact hp'.trans (by simp [k,l,Nat.mul_comm])
  have hcast (Z : Matrix ι κ ℤ) :
      realMatrixCast (Z.map (Int.castRingHom ℚ)) = Z.map (Int.cast : ℤ → ℝ) := by
    ext; simp [realMatrixCast]
  have hcount : (∫⁻ x in e '' matrixCube ι κ, G x) ≤ ENNReal.ofReal M *
      (ENNReal.ofReal L ^ finrank ℝ P * volume (closedBall (0 : P) 1)) := by
    apply lattice_fiber_sum Γ IsZLattice.span_top F (weightedSylvesterMap_surjective e (realMatrixCast B) (realMatrixCast C))
      (weightedSylvesterMap_integral e (realMatrixCast B) (realMatrixCast C) hb hc) (weightedCube_fundamental e) hL0 U
    rintro _ ⟨Z,hZ,rfl⟩ hy s hs
    have hz : realMatrixCast (Z.map (Int.castRingHom ℚ)) ∈ integralBlock ι κ := by
      rw [hcast]
      exact (integralBlockEquiv ι κ Z).property
    have hy' : ‖sylvesterProjection e (realMatrixCast B) (realMatrixCast C) (realMatrixCast (Z.map (Int.castRingHom ℚ)))‖ ≤ L := by
      rw [hcast]
      exact hy
    have ht := primary_weighted_lattice_count hR hS hf hB hC (ha Z hZ) hb hc hz hL h hy' s hs
    rw [hk] at ht
    exact ht
  have hg (X : Matrix ι κ ℝ) : G (e X) = ∑' Z : Matrix ι κ ℤ, A.indicator (fun Z =>
      frobIndicator L (R * (Z.map (Int.cast : ℤ → ℝ) + sylvester (realMatrixCast B) (realMatrixCast C) X) * S)) Z := by
    unfold G
    rw [← d.tsum_eq]
    apply tsum_congr
    intro Z
    have hh : d Z ∈ U ↔ Z ∈ A := by
      constructor
      · rintro ⟨W,hw,he⟩
        exact d.injective he ▸ hw
      · exact fun hz => ⟨_,hz,rfl⟩
    by_cases hz : Z ∈ A
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hh.mpr hz)]
      change (closedBall 0 L).indicator (fun _ => (1 : ℝ≥0∞))
        (e (Z.map (Int.cast : ℤ → ℝ)) + e (sylvester (realMatrixCast B) (realMatrixCast C) (e.symm (e X)))) = _
      rw [e.symm_apply_apply, ← map_add]
      simp only [Set.indicator, mem_closedBall_zero_iff, e, weightedMatrixEquiv_norm,
        frobIndicator, Set.mem_ofPred_eq]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hh.mp hz)]
  simp_rw [← hg]
  rw [weightedMatrix_lintegral hR hS G]
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine hcount.trans (le_of_eq ?_)
  have he : finrank ℝ P = k*l-k := by omega
  rw [unit_closedBall_volume he, show M = orbitCountConstant k * L ^ (k+k*(k-1)/2) from rfl, ENNReal.ofReal_mul
    (show 0 ≤ orbitCountConstant k by unfold orbitCountConstant; positivity),
    ENNReal.ofReal_pow hL0, primaryFiberConstant,
    show Fintype.card ι * Fintype.card κ + Fintype.card ι * (Fintype.card ι - 1)/2 =
      (k+k*(k-1)/2) + finrank ℝ P by change k*l+k*(k-1)/2 = _; omega,
    pow_add (ENNReal.ofReal L) (k+k*(k-1)/2) (finrank ℝ P)]
  ac_rfl
end
end Matrices
end
section -- PrimaryTwoBlockAverage
namespace Matrices
open Matrix MeasureTheory
open scoped ENNReal Classical
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
set_option maxHeartbeats 1100000 in
def primaryUpper (m : ℕ) (B : Matrix ι ι ℤ) (C : Matrix κ κ ℤ) : Set (Matrix ι κ ℤ) :=
  {Z | minpoly ℚ (fromBlocks (B.map (Int.castRingHom ℚ)) (Z.map (Int.castRingHom ℚ))
    0 (C.map (Int.castRingHom ℚ))) = (B.map (Int.castRingHom ℚ)).charpoly ^ (m+2)}
set_option maxHeartbeats 1100000 in
def primaryBlockTerm (m : ℕ) (L : ℝ) (B : Matrix ι ι ℤ) (C : Matrix κ κ ℤ)
    (H : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : ℝ≥0∞ :=
  if Irreducible (B.map (Int.castRingHom ℚ)).charpoly ∧
     (C.map (Int.castRingHom ℚ)).charpoly = (B.map (Int.castRingHom ℚ)).charpoly ^ (m+1)
  then conjugateCount (fun Z : primaryUpper m B C =>
    fromBlocks (B.map Int.cast) (Z.val.map Int.cast) 0 (C.map Int.cast)) L H
  else 0
set_option maxHeartbeats 1100000 in
def primaryBlockCount (m : ℕ) (L : ℝ) (H : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : ℝ≥0∞ :=
  ∑' B : Matrix ι ι ℤ, ∑' C : Matrix κ κ ℤ, primaryBlockTerm m L B C H
set_option maxHeartbeats 1100000 in
theorem measurable_primaryBlockTerm (m : ℕ) (L : ℝ) (B : Matrix ι ι ℤ) (C : Matrix κ κ ℤ) :
    Measurable (primaryBlockTerm m L B C) := by
  have : Countable (Matrix ι κ ℤ) := inferInstanceAs (Countable (ι → κ → ℤ))
  unfold primaryBlockTerm
  split_ifs
  · exact measurable_conjugateCount _ _
  · exact measurable_const
set_option maxHeartbeats 1100000 in
theorem measurable_primaryBlockCount (m : ℕ) (L : ℝ) :
    Measurable (primaryBlockCount (ι := ι) (κ := κ) m L) := by
  have : Countable (Matrix ι ι ℤ) := inferInstanceAs (Countable (ι → ι → ℤ))
  have : Countable (Matrix κ κ ℤ) := inferInstanceAs (Countable (κ → κ → ℤ))
  exact Measurable.tsum fun B => Measurable.tsum fun C => measurable_primaryBlockTerm m L B C
set_option maxHeartbeats 1100000 in
theorem primaryBlockCount_left_orthogonal (m : ℕ) (L : ℝ)
    (H : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) {U : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hU : Uᵀ * U = 1) : primaryBlockCount m L (U * H) = primaryBlockCount m L H := by
  apply tsum_congr
  intro B
  apply tsum_congr
  intro C
  unfold primaryBlockTerm
  split_ifs
  · exact conjugateCount_left_orthogonal _ _ _ hU
  · rfl
variable {R : Matrix ι ι ℝ} {S : Matrix κ κ ℝ} {L : ℝ}
set_option maxHeartbeats 1100000 in
theorem primary_block_term_average (m : ℕ) (B : Matrix ι ι ℤ) (C : Matrix κ κ ℤ)
    (hR : R.det ≠ 0) (hS : S.det ≠ 0) (hL : 1 ≤ L) :
    (∫⁻ X in matrixCube ι κ, primaryBlockTerm m L B C (fromBlocks R (R * X) 0 S)
      ∂matrixVolume ι κ) ≤
    frobIndicator L (R * B.map Int.cast * R⁻¹) *
    ({D : Matrix κ κ ℤ | (D.map (Int.castRingHom ℚ)).charpoly =
      (B.map (Int.castRingHom ℚ)).charpoly ^ (m+1)}.indicator
      (fun D => frobIndicator L (S * D.map Int.cast * S⁻¹)) C) *
    (ENNReal.ofReal ((|R.det| ^ Fintype.card κ / |S.det| ^ Fintype.card ι)⁻¹) *
      (primaryFiberConstant (Fintype.card ι) (Fintype.card κ) *
        ENNReal.ofReal L ^ (Fintype.card ι * Fintype.card κ +
          Fintype.card ι * (Fintype.card ι - 1)/2))) := by
  unfold primaryBlockTerm
  split_ifs with h
  swap
  · simp
  rw [Set.indicator_of_mem (show C ∈ _ from h.2)]
  have he (X : Matrix ι κ ℝ) (Z : primaryUpper m B C) :
      fromBlocks R (R * X) 0 S * fromBlocks (B.map Int.cast) (Z.val.map Int.cast) 0 (C.map Int.cast) *
        (fromBlocks R (R * X) 0 S)⁻¹ = fromBlocks (R * B.map Int.cast * R⁻¹)
        (R * (Z.val.map Int.cast + sylvester (B.map Int.cast) (C.map Int.cast) X) * S⁻¹)
        0 (S * C.map Int.cast * S⁻¹) := by
    rw [Matrix.inv_eq_right_inv (flag_right_inverse (R.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hR))
      (S.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hS)) X), flag_conjugation, add_sub_assoc]
    rfl
  by_cases hh : frob (R * B.map Int.cast * R⁻¹) ≤ L ∧ frob (S * C.map Int.cast * S⁻¹) ≤ L
  · have hon {α : Type} [Fintype α] {Y : Matrix α α ℝ} (hy : frob Y ≤ L) :
        frobIndicator L Y = 1 := by simp [Set.indicator,frobIndicator,hy]
    rw [hon hh.1,hon hh.2,one_mul,one_mul]
    have hsi : IsUnit S⁻¹.det := by
      rw [det_nonsing_inv, Ring.inverse_eq_inv, isUnit_iff_ne_zero]
      exact inv_ne_zero hS
    have hc {α : Type} (D : Matrix α α ℤ) :
        realMatrixCast (D.map (Int.castRingHom ℚ)) = D.map Int.cast := by
      ext; simp [realMatrixCast]
    have hi {α : Type} (D : Matrix α α ℤ) :
        realMatrixCast (D.map (Int.castRingHom ℚ)) ∈ integralBlock α α := by
      rw [hc]
      exact (integralBlockEquiv α α D).property
    have ha := primary_block_average h.1 rfl h.2 (hi B) (hi C)
      (isUnit_iff_ne_zero.mpr hR) hsi hL (by rw [hc]; exact hh.1) (primaryUpper m B C)
      (fun _ hz => hz)
    rw [det_nonsing_inv, Ring.inverse_eq_inv, abs_inv, inv_pow, ← div_eq_mul_inv, hc, hc] at ha
    refine le_trans ?_ ha
    apply lintegral_mono
    intro X
    dsimp only
    rw [← tsum_subtype (primaryUpper m B C) (fun Z => frobIndicator L
      (R * (Z.map Int.cast + sylvester (B.map Int.cast) (C.map Int.cast) X) * S⁻¹))]
    unfold conjugateCount
    apply ENNReal.tsum_le_tsum
    intro Z
    rw [he]
    let Y := R * (Z.val.map Int.cast + sylvester (B.map Int.cast) (C.map Int.cast) X) * S⁻¹
    by_cases hY : frob Y ≤ L
    · have hY' : frobIndicator L Y = 1 := by simp [Set.indicator,frobIndicator,hY]
      change _ ≤ frobIndicator L Y
      rw [hY']
      exact Set.indicator_le_self _ _ _
    · apply le_trans (le_of_eq (Set.indicator_of_notMem _ _)) bot_le
      exact fun hp => hY ((frob_le_fromBlocks₁₂ _ _ _ _).trans hp)
  · have hz (X : Matrix ι κ ℝ) : conjugateCount (fun Z : primaryUpper m B C =>
        fromBlocks (B.map Int.cast) (Z.val.map Int.cast) 0 (C.map Int.cast)) L
        (fromBlocks R (R * X) 0 S) = 0 := by
      apply ENNReal.tsum_eq_zero.mpr
      intro Z
      apply Set.indicator_of_notMem
      rw [he]
      intro hZ
      exact hh ⟨(frob_le_fromBlocks₁₁ _ _ _ _).trans hZ, (frob_le_fromBlocks₂₂ _ _ _ _).trans hZ⟩
    simp only [hz, lintegral_zero, zero_le]
set_option maxHeartbeats 1100000 in
theorem primary_block_summed_average (m : ℕ)
    (hR : R.det ≠ 0) (hS : S.det ≠ 0) (hL : 1 ≤ L)
    {W M : ℝ≥0∞}
    (hc : ∀ p : Polynomial ℚ, W *
      (∑' C : Matrix κ κ ℤ, {D : Matrix κ κ ℤ | (D.map (Int.castRingHom ℚ)).charpoly = p}.indicator
        (fun D => frobIndicator L (S * D.map Int.cast * S⁻¹)) C) ≤ M) :
    W * (∫⁻ X in matrixCube ι κ, primaryBlockCount m L (fromBlocks R (R * X) 0 S)
      ∂matrixVolume ι κ) ≤
    (∑' B : Matrix ι ι ℤ, frobIndicator L (R * B.map Int.cast * R⁻¹)) * M *
      (ENNReal.ofReal ((|R.det| ^ Fintype.card κ / |S.det| ^ Fintype.card ι)⁻¹) *
        (primaryFiberConstant (Fintype.card ι) (Fintype.card κ) *
          ENNReal.ofReal L ^ (Fintype.card ι * Fintype.card κ +
            Fintype.card ι * (Fintype.card ι - 1)/2))) := by
  have : Countable (Matrix ι ι ℤ) := inferInstanceAs (Countable (ι → ι → ℤ))
  have : Countable (Matrix κ κ ℤ) := inferInstanceAs (Countable (κ → κ → ℤ))
  let F := fun B C (X : Matrix ι κ ℝ) => primaryBlockTerm m L B C (fromBlocks R (R * X) 0 S)
  have hm (B C) : Measurable (F B C) :=
    (measurable_primaryBlockTerm m L B C).comp (measurable_twoBlockShear R S)
  unfold primaryBlockCount
  rw [lintegral_tsum (f := fun B X => ∑' C, F B C X)
    (fun B => (Measurable.tsum (hm B)).aemeasurable),
    ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro B
  rw [lintegral_tsum (f := F B) (fun C => (hm B C).aemeasurable)]
  refine (mul_le_mul_of_nonneg_left (ENNReal.tsum_le_tsum
    (fun C => primary_block_term_average m B C hR hS hL)) (bot_le : 0 ≤ W)).trans ?_
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ← mul_assoc W, mul_left_comm W]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc _) bot_le) bot_le
end
end Matrices
end
section -- PolynomialMatrixDegree
namespace Matrices
open Matrix MvPolynomial
variable {K σ ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 1100000 in
def MatrixDegreeLE (A : Matrix ι ι (MvPolynomial σ K)) (d : ℕ) : Prop :=
  ∀ i j, (A i j).totalDegree ≤ d
set_option maxHeartbeats 1100000 in
omit [DecidableEq ι] in
theorem matrixDegreeLE_mul {A B : Matrix ι ι (MvPolynomial σ K)} {a b : ℕ}
    (ha : MatrixDegreeLE A a) (hb : MatrixDegreeLE B b) : MatrixDegreeLE (A*B) (a+b) := by
  intro i j
  change (∑ k, A i k * B k j).totalDegree ≤ _
  exact totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans
    (Nat.add_le_add (ha i k) (hb k j))
set_option maxHeartbeats 1100000 in
omit [Fintype ι] [DecidableEq ι] in
theorem matrixDegreeLE_add {A B : Matrix ι ι (MvPolynomial σ K)} {d : ℕ}
    (ha : MatrixDegreeLE A d) (hb : MatrixDegreeLE B d) : MatrixDegreeLE (A+B) d := by
  intro i j
  exact (totalDegree_add _ _).trans (max_le (ha i j) (hb i j))
set_option maxHeartbeats 1100000 in
omit [Fintype ι] in
theorem matrixDegreeLE_one : MatrixDegreeLE (1 : Matrix ι ι (MvPolynomial σ K)) 0 := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply,h]
set_option maxHeartbeats 1100000 in
theorem matrixDegreeLE_pow {A : Matrix ι ι (MvPolynomial σ K)} {d : ℕ}
    (h : MatrixDegreeLE A d) (m : ℕ) : MatrixDegreeLE (A^m) (m*d) := by
  induction m with
  | zero => simpa using matrixDegreeLE_one (K := K) (σ := σ) (ι := ι)
  | succ m ih =>
    rw [pow_succ]
    simpa [Nat.succ_mul] using matrixDegreeLE_mul ih h
set_option maxHeartbeats 1100000 in
theorem matrixDegreeLE_pow_sub_pow {A D : Matrix ι ι (MvPolynomial σ K)}
    (ha : MatrixDegreeLE A 1) (hd : MatrixDegreeLE D 1)
    (h0 : MatrixDegreeLE (A-D) 0) (m : ℕ) :
    MatrixDegreeLE (A^(m+1)-D^(m+1)) m := by
  induction m with
  | zero => simpa only [zero_add,pow_one] using h0
  | succ m ih =>
    have he : A^(m+1+1)-D^(m+1+1) =
        (A^(m+1)-D^(m+1))*A + D^(m+1)*(A-D) := by
      rw [sub_mul,mul_sub,← pow_succ,← pow_succ]
      exact (sub_add_sub_cancel _ _ _).symm
    rw [show m.succ+1 = m+1+1 by omega, he]
    apply matrixDegreeLE_add (matrixDegreeLE_mul ih ha)
    simpa only [mul_one,add_zero] using matrixDegreeLE_mul (matrixDegreeLE_pow hd (m+1)) h0
end Matrices
end
section -- InverseEigenvalueDegree
namespace Matrices
open Matrix MvPolynomial
noncomputable section
variable {K σ ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 1100000 in
omit [Fintype ι] [DecidableEq ι] in
theorem matrixDegreeLE_const_smul {A : Matrix ι ι (MvPolynomial σ K)}
    {d : ℕ} (h : MatrixDegreeLE A d) (c : K) : MatrixDegreeLE (c • A) d := by
  intro i j
  change (c • A i j).totalDegree ≤ _
  rw [MvPolynomial.smul_eq_C_mul]
  exact (totalDegree_mul _ _).trans (by simpa using h i j)
set_option maxHeartbeats 1100000 in
omit [Fintype ι] [DecidableEq ι] in
theorem matrixDegreeLE_sub {A B : Matrix ι ι (MvPolynomial σ K)} {d : ℕ}
    (ha : MatrixDegreeLE A d) (hb : MatrixDegreeLE B d) : MatrixDegreeLE (A-B) d := by
  intro i j
  exact (totalDegree_sub _ _).trans (max_le (ha i j) (hb i j))
set_option maxHeartbeats 1100000 in
omit [Fintype ι] [DecidableEq ι] in
theorem matrixDegreeLE_sum {α : Type*} (s : Finset α)
    {A : α → Matrix ι ι (MvPolynomial σ K)} {d : ℕ}
    (h : ∀ a ∈ s, MatrixDegreeLE (A a) d) : MatrixDegreeLE (∑ a ∈ s,A a) d := by
  intro i j
  change ((∑ a ∈ s,A a) i j).totalDegree ≤ d
  simp only [Matrix.sum_apply]
  exact totalDegree_finsetSum_le fun a ha => h a ha i j
set_option maxHeartbeats 1100000 in
theorem aeval_monic_matrix (A : Matrix ι ι (MvPolynomial σ K))
    (p : Polynomial K) (hp : p.Monic) :
    Polynomial.aeval A p = A^p.natDegree + ∑ j ∈ Finset.range p.natDegree, p.coeff j • A^j := by
  rw [Polynomial.aeval_eq_sum_range,Finset.sum_range_succ,hp.coeff_natDegree,one_smul,add_comm]
set_option maxHeartbeats 1100000 in
theorem monic_matrix_remainder_degree (m : ℕ)
    (A D : Matrix ι ι (MvPolynomial σ K))
    (ha : MatrixDegreeLE A 1) (hd : MatrixDegreeLE D 1)
    (h0 : MatrixDegreeLE (A-D) 0)
    (p : Polynomial K) (hp : p.Monic) (hn : p.natDegree = m+1) :
    MatrixDegreeLE (D^(m+1)-Polynomial.aeval A p) m := by
  rw [aeval_monic_matrix A p hp,hn]
  have he : D^(m+1)-(A^(m+1)+∑ j ∈ Finset.range (m+1),p.coeff j • A^j) =
      (D^(m+1)-A^(m+1)) - ∑ j ∈ Finset.range (m+1),p.coeff j • A^j := by abel
  rw [he]
  apply matrixDegreeLE_sub
  · have hh : MatrixDegreeLE (D-A) 0 := by
      intro i j
      change (D i j-A i j).totalDegree ≤ 0
      rw [← neg_sub (A i j) (D i j),MvPolynomial.totalDegree_neg]
      exact h0 i j
    exact matrixDegreeLE_pow_sub_pow hd ha hh m
  · apply matrixDegreeLE_sum
    intro j hj
    have hl := Finset.mem_range.mp hj
    apply matrixDegreeLE_const_smul
    intro i k
    have hh : ((A^j) i k).totalDegree ≤ j := by
      simpa only [mul_one] using matrixDegreeLE_pow ha j i k
    exact hh.trans (by omega)
end
end Matrices
end
section -- PolynomialInterpolation
namespace Matrices
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1100000 in
theorem mvPolynomial_interpolate {K σ : Type*} [Field K]
    (s : Finset (σ → K)) (a : s → K) :
    ∃ p : MvPolynomial σ K, ∀ x : s, eval x.val p = a x := by
  classical
  have sep : ∀ (x y : s), x ≠ y → ∃ i : σ, x.val i ≠ y.val i := by
    intro x y h
    by_contra hn
    apply h
    apply Subtype.ext
    funext i
    by_contra hi
    exact hn ⟨i,hi⟩
  let d (x y : s) : MvPolynomial σ K := if h : x = y then 1 else
    let i := (sep x y h).choose
    C ((x.val i-y.val i)⁻¹) * (X i-C (y.val i))
  have hd (x y : s) : eval x.val (d x y) = 1 := by
    by_cases h : x = y
    · simp [d,h]
    · have hne := (sep x y h).choose_spec
      simp [d,h,sub_ne_zero.mpr hne]
  have hz (x y : s) (h : x ≠ y) : eval y.val (d x y) = 0 := by
    simp [d,h]
  let p (x : s) := ∏ y : s, d x y
  have he (x z : s) : eval z.val (p x) = if x = z then 1 else 0 := by
    simp only [p, map_prod]
    split_ifs with h
    · subst z
      exact Finset.prod_eq_one fun y _ => hd x y
    · exact Finset.prod_eq_zero (Finset.mem_univ z) (hz x z h)
  refine ⟨∑ x : s, C (a x) * p x, ?_⟩
  intro z
  simp [map_sum,map_mul,he]
set_option maxHeartbeats 1100000 in
theorem card_le_of_polynomial_span {K σ τ : Type*} [Field K] [Fintype τ]
    (s : Finset (σ → K)) (p : τ → MvPolynomial σ K)
    (h : ∀ q : MvPolynomial σ K,
      (fun x : s => eval x.val q) ∈ Submodule.span K
        (Set.range fun i : τ => fun x : s => eval x.val (p i))) :
    s.card ≤ Fintype.card τ := by
  classical
  have hs : Submodule.span K
      (Set.range fun i : τ => fun x : s => eval x.val (p i)) = ⊤ := by
    apply top_unique
    intro a _
    obtain ⟨q,hq⟩ := mvPolynomial_interpolate s a
    have he : (fun x : s => eval x.val q) = a := funext hq
    rw [← he]
    exact h q
  have hf := finrank_le_of_span_eq_top hs
  simpa only [Module.finrank_pi, Module.finrank_self, mul_one, Fintype.card_coe] using hf
end
end Matrices
end
section -- PolynomialFiberBound
namespace Matrices
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1100000 in
theorem polynomial_fiber_card {K : Type*} [Field K] (n d : ℕ)
    (m : MonomialOrder (Fin n)) (b : Fin n → MvPolynomial (Fin n) K)
    (hb : ∀ i, IsUnit (m.leadingCoeff (b i)))
    (hd : ∀ i, m.degree (b i) = Finsupp.single i d)
    (s : Finset (Fin n → K)) (hz : ∀ x ∈ s, ∀ i, eval x (b i) = 0) :
    s.card ≤ d^n := by
  classical
  let e (a : Fin n → Fin d) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (a i).val)
  let p (a : Fin n → Fin d) : MvPolynomial (Fin n) K := monomial (e a) 1
  have hspan (q : MvPolynomial (Fin n) K) :
      (fun x : s => eval x.val q) ∈ Submodule.span K
        (Set.range fun a : Fin n → Fin d => fun x : s => eval x.val (p a)) := by
    obtain ⟨g,r,he,_,hr⟩ := m.div hb q
    have heval (x : s) : eval x.val q = eval x.val r := by
      rw [he]
      simp [Finsupp.linearCombination, Finsupp.sum, hz x.val x.property]
    have heq : (fun x : s => eval x.val q) =
        ∑ c ∈ r.support, fun x : s => eval x.val (monomial c (r.coeff c)) := by
      funext x
      rw [heval]
      calc
        _ = eval x.val (∑ c ∈ r.support, monomial c (r.coeff c)) :=
          congrArg (eval x.val) r.as_sum
        _ = _ := by simp only [map_sum, Finset.sum_apply]
    rw [heq]
    apply Submodule.sum_mem
    intro c hc
    have hcd (i : Fin n) : c i < d := by
      have hn := hr c hc i
      rw [hd i, Finsupp.single_le_iff] at hn
      exact Nat.lt_of_not_ge hn
    let a : Fin n → Fin d := fun i => ⟨c i,hcd i⟩
    have hea : e a = c := by ext i; simp [e,a]
    have hem : (fun x : s => eval x.val (monomial c (r.coeff c))) =
        r.coeff c • (fun x : s => eval x.val (p a)) := by
      funext x
      simp [p,hea,eval_monomial]
    rw [hem]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)
  have h := card_le_of_polynomial_span s p hspan
  simpa only [Fintype.card_fun,Fintype.card_fin] using h
set_option maxHeartbeats 1100000 in
theorem lower_degree_fiber_card {K : Type*} [Field K] (n d : ℕ)
    (r : Fin n → MvPolynomial (Fin n) K) (hr : ∀ i, (r i).totalDegree < d)
    (s : Finset (Fin n → K))
    (he : ∀ x ∈ s, ∀ i, x i ^ d = eval x (r i)) : s.card ≤ d^n := by
  classical
  let P (i : Fin n) : MvPolynomial (Fin n) K := monomial (Finsupp.single i d) 1
  have hlt (i : Fin n) :
      MonomialOrder.degLex.toSyn (MonomialOrder.degLex.degree (r i)) <
      MonomialOrder.degLex.toSyn (MonomialOrder.degLex.degree (P i)) := by
    rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
    left
    simpa [P, MonomialOrder.degree_monomial, MvPolynomial.degree_degLexDegree] using hr i
  apply polynomial_fiber_card n d MonomialOrder.degLex (fun i => P i-r i)
  · intro i
    rw [MonomialOrder.leadingCoeff_sub_of_lt (hlt i)]
    simp [P]
  · intro i
    rw [MonomialOrder.degree_sub_of_lt (hlt i)]
    simp [P,MonomialOrder.degree_monomial]
  · intro x hx i
    simp only [map_sub]
    rw [← he x hx i]
    simp [P,eval_monomial]
end
end Matrices
end
section -- InverseEigenvalue
namespace Matrices
open Matrix MvPolynomial
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}
set_option maxHeartbeats 1100000 in
def variableDiagonalMatrix (C₀ : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K) :=
  diagonal (fun i => X i) + C₀.map MvPolynomial.C
set_option maxHeartbeats 1100000 in
theorem variableDiagonalMatrix_eval (C₀ : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    (MvPolynomial.aeval x).mapMatrix (variableDiagonalMatrix C₀) = diagonal x + C₀ := by
  ext i j
  by_cases h : i = j <;> simp [variableDiagonalMatrix,h]
set_option maxHeartbeats 1100000 in
theorem inverse_eigenvalue_card (C₀ : Matrix (Fin n) (Fin n) K)
    (p : Polynomial K) (hp : p.Monic) (hn : p.natDegree = n) (hn0 : 0 < n)
    (s : Finset (Fin n → K))
    (hs : ∀ x ∈ s, (diagonal x+C₀).charpoly = p) : s.card ≤ n^n := by
  classical
  let D : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K) := diagonal fun i => X i
  let A := variableDiagonalMatrix C₀
  have hd : MatrixDegreeLE D 1 := by
    intro i j
    by_cases h : i = j <;> simp [D,h]
  have hc : MatrixDegreeLE (C₀.map (MvPolynomial.C : K → MvPolynomial (Fin n) K)) 0 := by
    intro i j
    simp
  have ha : MatrixDegreeLE A 1 := by
    apply matrixDegreeLE_add hd
    exact fun i j => (hc i j).trans (by omega)
  have h0 : MatrixDegreeLE (A-D) 0 := by
    simpa only [A,variableDiagonalMatrix,D,add_sub_cancel_left] using hc
  let r (i : Fin n) := (D^n - Polynomial.aeval A p) i i
  apply lower_degree_fiber_card n n r
  · intro i
    have he : n = (n-1)+1 := by omega
    have h := monic_matrix_remainder_degree (n-1) A D ha hd h0 p hp (hn.trans he)
    rw [← he] at h
    exact (h i i).trans_lt (by omega)
  · intro x hx i
    have he : (MvPolynomial.aeval x).mapMatrix (Polynomial.aeval A p) = 0 := by
      rw [← Polynomial.aeval_algHom_apply,variableDiagonalMatrix_eval]
      rw [← hs x hx,Matrix.aeval_self_charpoly]
    have he' : eval x ((Polynomial.aeval A p) i i) = 0 :=
      congrArg (fun M => M i i) he
    change x i ^ n = eval x ((D^n - Polynomial.aeval A p) i i)
    rw [Matrix.sub_apply,map_sub,he',sub_zero]
    simp [D,Matrix.diagonal_pow]
end
end Matrices
end
section -- InverseEigenvalueCount
namespace Matrices
open Matrix
noncomputable section
set_option maxHeartbeats 1100000 in
theorem matrix_diagonal_fiber_card {K : Type*} [Field K] (n : ℕ)
    (C₀ : Matrix (Fin n) (Fin n) K) (p : Polynomial K)
    (s : Finset (Matrix (Fin n) (Fin n) K))
    (hchar : ∀ A ∈ s, A.charpoly = p)
    (hoff : ∀ A ∈ s, ∀ i j, i ≠ j → A i j = C₀ i j) : s.card ≤ n^n := by
  classical
  by_cases hn : n = 0
  · subst n
    have hs : s.card ≤ 1 := Finset.card_le_one.mpr (by
      intro A _ B _
      ext i
      exact Fin.elim0 i)
    simpa using hs
  by_cases hs : s = ∅
  · simp [hs]
  obtain ⟨A₀,hA₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  let diag : Matrix (Fin n) (Fin n) K → Fin n → K := fun A i => A i i
  let C := C₀-diagonal (diag C₀)
  have he (A) (hA : A ∈ s) : diagonal (diag A)+C = A := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [C,diag]
    · simp [C,diag,h,hoff A hA i j h]
  have hi : Set.InjOn diag (s : Set _) := by
    intro A hA B hB hab
    rw [← he A hA,← he B hB,hab]
  have hm : p.Monic := hchar A₀ hA₀ ▸ A₀.charpoly_monic
  have hd : p.natDegree = n := by
    rw [← hchar A₀ hA₀,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  rw [← Finset.card_image_iff.mpr hi]
  apply inverse_eigenvalue_card C p hm hd (Nat.pos_of_ne_zero hn)
  intro x hx
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hx
  rw [he A hA]
  exact hchar A hA
end
end Matrices
end
section -- FixedCharpolyCount
namespace Matrices
open Matrix Finset
noncomputable section
set_option maxHeartbeats 1100000 in
def offDiagonal {R : Type*} [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :=
  Matrix.of fun i j => if i = j then 0 else A i j
set_option maxHeartbeats 1100000 in
theorem int_diagonal_fiber_card {n : ℕ} (C₀ : Matrix (Fin n) (Fin n) ℤ)
    (p : Polynomial ℚ) (s : Finset (Matrix (Fin n) (Fin n) ℤ))
    (hchar : ∀ A ∈ s, (A.map (Int.castRingHom ℚ)).charpoly = p)
    (hoff : ∀ A ∈ s, ∀ i j, i ≠ j → A i j = C₀ i j) : s.card ≤ n^n := by
  classical
  let f := fun A : Matrix (Fin n) (Fin n) ℤ => A.map (Int.castRingHom ℚ)
  have hi : Function.Injective f := by
    intro A B he
    ext i j
    exact Int.cast_injective (congrArg (fun M => M i j) he)
  rw [← card_image_of_injective s hi]
  apply matrix_diagonal_fiber_card n (f C₀) p
  · intro A hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    exact hchar B hB
  · intro A hA i j hij
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    change (B i j : ℚ) = (C₀ i j : ℚ)
    rw [hoff B hB i j hij]
set_option maxHeartbeats 1100000 in
theorem fixed_charpoly_offDiagonal_card {n : ℕ} (p : Polynomial ℚ)
    (s : Finset (Matrix (Fin n) (Fin n) ℤ))
    (hchar : ∀ A ∈ s, (A.map (Int.castRingHom ℚ)).charpoly = p) :
    s.card ≤ n^n * (s.image offDiagonal).card := by
  classical
  calc
    s.card = ∑ B ∈ s.image offDiagonal, (s.filter fun A => offDiagonal A = B).card :=
      card_eq_sum_card_image offDiagonal s
    _ ≤ ∑ _B ∈ s.image offDiagonal, n^n := by
      apply sum_le_sum
      intro B _
      apply int_diagonal_fiber_card B p
      · intro A hA
        exact hchar A (mem_filter.mp hA).1
      · intro A hA i j hij
        have he := congrArg (fun M => M i j) (mem_filter.mp hA).2
        simpa [offDiagonal,hij] using he
    _ = _ := by simp [Nat.mul_comm]
set_option maxHeartbeats 1100000 in
theorem fixed_charpoly_box_card {n : ℕ} (p : Polynomial ℚ)
    (s : Finset (Matrix (Fin n) (Fin n) ℤ))
    (hchar : ∀ A ∈ s, (A.map (Int.castRingHom ℚ)).charpoly = p)
    (R : Fin n → Fin n → ℝ) (hR : ∀ i j, 0 ≤ R i j)
    (hbox : ∀ A ∈ s, ∀ i j, |(A i j : ℝ)| ≤ R i j) :
    (s.card : ℝ) ≤ (n^n : ℕ) * ∏ i, ∏ j, (if i=j then 1 else 1+2*R i j) := by
  classical
  have h := matrix_box_card (s.image offDiagonal) (fun i j => if i=j then 0 else R i j)
    (fun i j => by split_ifs; exacts [le_rfl,hR i j]) (by
      intro A hA i j
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
      by_cases he : i = j
      · simp [offDiagonal,he]
      · simpa [offDiagonal,he] using hbox B hB i j)
  have he : (∏ i, ∏ j, (1+2*(if i=j then 0 else R i j))) =
      ∏ i, ∏ j, (if i=j then 1 else 1+2*R i j) := by
    apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j _
    split_ifs <;> norm_num
  rw [he] at h
  have hc := Nat.cast_le (α := ℝ) |>.mpr (fixed_charpoly_offDiagonal_card p s hchar)
  rw [Nat.cast_mul] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
end
end Matrices
end
section -- FixedCharpolyWeighted
namespace Matrices
open Finset
set_option maxHeartbeats 1100000 in
theorem weighted_offDiagonal_box {n : ℕ} (a : Fin n → ℝ) {T D M : ℝ}
    (ha : ∀ i, 0 < a i) (hM : ∀ i j, i < j → a i/a j ≤ M)
    (hT : 1 ≤ T) (hD : 1 ≤ D) :
    (∏ i, ∏ j with i<j, a i/a j) *
      (∏ i, ∏ j, (if i=j then 1 else 1+D*T*(a j/a i))) ≤
    ∏ i, ∏ j with i<j, ((M+D)*(1+D)*T^2*max (1/T) (a i/a j)) := by
  have ho : (∏ i, ∏ j, (if i=j then 1 else 1+D*T*(a j/a i))) =
      ∏ i, ∏ j with i<j, ((1+D*T*(a j/a i))*(1+D*T*(a i/a j))) := by
    rw [pair_product]
    simp only [ite_true,prod_const,one_pow,one_mul]
    apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j hj
    have hl := (mem_filter.mp hj).2
    simp only [if_neg hl.ne,if_neg hl.ne']
  have hf : (∏ i, ∏ j, (1+D*T*(a j/a i))) =
      (1+D*T)^n * (∏ i, ∏ j, (if i=j then 1 else 1+D*T*(a j/a i))) := by
    rw [pair_product,ho]
    simp [div_self (ha _).ne']
  have h := weighted_box a ha hM hT hD
  rw [hf,mul_left_comm] at h
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (1+D*T)^n)).mp (by
    simpa only [mul_comm ((1+D*T)^n)] using h)
set_option maxHeartbeats 1100000 in
theorem pair_power {n : ℕ} {T : ℝ} (hT : 0 < T) :
    (∏ i : Fin n, ∏ _j with i<_j, T^2) = T^(n^2-n) := by
  have h := pair_product (fun _ _ : Fin n => T)
  simp only [prod_const,card_univ,Fintype.card_fin,← pow_mul,← sq] at h
  have hn : n ≤ n^2 := by nlinarith
  apply mul_left_cancel₀ (pow_pos hT n).ne'
  calc
    _ = T^(n^2) := by simpa only [prod_const,card_univ,Fintype.card_fin,← pow_mul] using h.symm
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le hn]
set_option maxHeartbeats 1100000 in
theorem fixed_charpoly_weighted_count {n : ℕ} (a : Fin n → ℝ) {T D M : ℝ}
    (ha : ∀ i, 0 < a i) (hM : ∀ i j, i<j → a i/a j ≤ M)
    (hT : 1 ≤ T) (hD : 1 ≤ D) (p : Polynomial ℚ)
    (s : Finset (Matrix (Fin n) (Fin n) ℤ))
    (hchar : ∀ A ∈ s, (A.map (Int.castRingHom ℚ)).charpoly = p)
    (hbox : ∀ A ∈ s, ∀ i j, |(A i j : ℝ)| ≤ D*T*(a j/a i)) :
    (∏ i, ∏ j with i<j, a i/a j) * (s.card : ℝ) ≤
      (n^n : ℕ) * (∏ i : Fin n, ∏ _j with i<_j, ((M+2*D)*(1+2*D))) *
      T^(n^2-n) * ∏ i, ∏ j with i<j, max (1/T) (a i/a j) := by
  have hc := fixed_charpoly_box_card p s hchar (fun i j => D*T*(a j/a i))
    (fun i j => by have hi := ha i; have hj := ha j; positivity) hbox
  have hr : (∏ i, ∏ j, (if i=j then 1 else 1+2*(D*T*(a j/a i)))) =
      ∏ i, ∏ j, (if i=j then 1 else 1+(2*D)*T*(a j/a i)) := by
    congr 1
    funext i
    congr 1
    funext j
    congr 1
    ring
  rw [hr] at hc
  have hj : 0 ≤ ∏ i, ∏ j with i<j, a i/a j :=
    prod_nonneg fun i _ => prod_nonneg fun j _ => (div_pos (ha i) (ha j)).le
  have h := mul_le_mul_of_nonneg_left hc hj
  have hh : (∏ i, ∏ j with i<j, a i/a j) * ((n^n : ℕ) : ℝ) =
      ((n^n : ℕ) : ℝ) * (∏ i, ∏ j with i<j, a i/a j) := mul_comm _ _
  rw [← mul_assoc, hh, mul_assoc] at h
  refine h.trans ?_
  have hw := weighted_offDiagonal_box a ha hM hT (show 1 ≤ 2*D by linarith)
  have hp := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (n^n))
  refine hp.trans_eq ?_
  simp only [prod_mul_distrib]
  rw [pair_power (by linarith : 0 < T)]
  ring
end Matrices
end
section -- FixedBlockEstimate
namespace Matrices
open Matrix
set_option maxHeartbeats 1100000 in
noncomputable def fixedBlockConstant (k : ℕ) (M c : ℝ) :=
  let D := entryFactor k M c
  (((k^k : ℕ) : ℝ) * ∏ i : Fin k, ∏ _j with i < _j, ((M+2*D)*(1+2*D))) * M^(k^2)
set_option maxHeartbeats 1100000 in
theorem fixed_block_estimate {n : ℕ} (a : Fin (n+1) → ℝ) {M c T : ℝ}
    (ha : ∀ i, 0 < a i) (hM : 1 ≤ M) (hc : 0 ≤ c) (hT : 1 ≤ T)
    (hgap : ∀ i j, i ≤ j → a i / a j ≤ M)
    {U V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hu : U.IsUpperTriangular) (hv : V.IsUpperTriangular)
    (hd : ∀ i, U i i = 1) (hb : ∀ i j, |U i j| ≤ 1)
    (hUV : U * V = 1) (hVU : V * U = 1)
    (s : Finset (Matrix (Fin (n+1)) (Fin (n+1)) ℤ))
    (p : Polynomial ℚ)
    (hchar : ∀ B ∈ s, (B.map (Int.castRingHom ℚ)).charpoly = p)
    (hs : ∀ B ∈ s, ∀ i j, |(diagonal a * (U * B.map (Int.cast : ℤ → ℝ) * V) *
      diagonal (fun k => (a k)⁻¹)) i j| ≤ c*T) :
    (∏ i, ∏ j with i < j, a i / a j) * (s.card : ℝ) ≤
      fixedBlockConstant (n+1) M c * T^((n+1)^2-(n+1)) *
      ∏ i : Fin n, max T⁻¹ (a i.castSucc / a i.succ) := by
  have hr (i j) (h : i < j) := hgap i j h.le
  have hD : 1 ≤ entryFactor (n+1) M c := le_max_left _ _
  have hx := fixed_charpoly_weighted_count a ha hr hT hD p s hchar (fun B hB =>
    conjugate_box a ha (zero_le_one.trans hM) hc (zero_le_one.trans hT)
      hgap hu hv hd hb hUV hVU (hs B hB))
  simp only [one_div] at hx
  refine hx.trans ((mul_le_mul_of_nonneg_left (gap_product_le_adjacent hT hM ha hr)
    (by positivity)).trans ?_)
  unfold fixedBlockConstant
  exact le_of_eq (by dsimp; ring)
end Matrices
end
section -- FixedBlockFrob
namespace Matrices
open Matrix Real
set_option maxHeartbeats 1100000 in
theorem fixed_block_frob {n : ℕ} (a : Fin (n+1) → ℝ) {M c T : ℝ}
    (ha : ∀ i, 0 < a i) (hM : 1 ≤ M) (hc : 0 ≤ c) (hT : 1 ≤ T)
    (hgap : ∀ i j, i ≤ j → a i / a j ≤ M)
    {U V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hu : U.IsUpperTriangular) (hd : ∀ i, U i i = 1) (hb : ∀ i j, |U i j| ≤ 1)
    (hUV : U * V = 1)
    (s : Finset (Matrix (Fin (n+1)) (Fin (n+1)) ℤ))
    (p : Polynomial ℚ)
    (hchar : ∀ B ∈ s, (B.map (Int.castRingHom ℚ)).charpoly = p)
    (hs : ∀ B ∈ s, frob ((diagonal a * U) * B.map (Int.cast : ℤ → ℝ) *
      (V * diagonal (fun k => (a k)⁻¹))) ≤ c*T) :
    (∏ i, ∏ j with i < j, a i / a j) * (s.card : ℝ) ≤
      fixedBlockConstant (n+1) M c * T^((n+1)^2-(n+1)) *
      ∏ i : Fin n, max T⁻¹ (exp (-((gapCoordinates n (fun j => log (a j))).2 i))) := by
  obtain ⟨W,hw,huw,hwu⟩ := unit_triangular_inverse hd (fun _ _ h => hu h)
  have he : V = W := by
    calc
      V = W * U * V := by rw [hwu, one_mul]
      _ = W := by rw [Matrix.mul_assoc, hUV, mul_one]
  subst V
  have hg (i : Fin n) : exp (-((gapCoordinates n (fun j => log (a j))).2 i)) =
      a i.castSucc / a i.succ := by
    rw [gapCoordinates_gap, neg_sub, exp_sub, exp_log (ha _), exp_log (ha _)]
  simp only [hg]
  apply fixed_block_estimate a ha hM hc hT hgap hu (U := U) (V := W)
    (fun {_ _} h => hw _ _ h) hd hb huw hwu s p hchar
  intro B hB i j
  have H := (frob_entry _ i j).trans (hs B hB)
  simpa only [Matrix.mul_assoc] using H
end Matrices
end
section -- FixedFrameCount
namespace Matrices.ReducedFrame
open Matrix Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {v w : Fin (n+1) → E} {u : Fin (n+1) → Fin (n+1) → ℝ}
set_option maxHeartbeats 1100000 in
theorem fixed_count_block (h : ReducedFrame v w u) {c T : ℝ} (hc : 0 ≤ c) (hT : 1 ≤ T)
    {V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (hinv : Matrix.of u * V = 1)
    (s : Finset (Matrix (Fin (n+1)) (Fin (n+1)) ℤ))
    (p : Polynomial ℚ)
    (hchar : ∀ B ∈ s, (B.map (Int.castRingHom ℚ)).charpoly = p)
    (hs : ∀ B ∈ s, frob ((diagonal (fun i => ‖w i‖) * Matrix.of u) *
      B.map (Int.cast : ℤ → ℝ) * (V * diagonal (fun k => ‖w k‖⁻¹))) ≤ c*T) :
    (∏ i, ∏ j with i < j, ‖w i‖ / ‖w j‖) * (s.card : ℝ) ≤
      fixedBlockConstant (n+1) (2^n) c * T^((n+1)^2-(n+1)) *
      ∏ i : Fin n, max T⁻¹ (exp (-((gapCoordinates n (fun j => log ‖w j‖)).2 i))) := by
  have hp (i) := norm_pos_iff.mpr (h.nz i)
  have hg (i j : Fin (n+1)) (hij : i ≤ j) : ‖w i‖ / ‖w j‖ ≤ (2:ℝ)^n := by
    apply (div_le_iff₀ (hp j)).mpr
    exact (h.norm_w_le hij).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) (hp j).le)
  have hb (i j) : |u i j| ≤ 1 := by
    rcases lt_trichotomy i j with hij|rfl|hji
    · linarith [h.upper i j hij]
    · simp [h.diag]
    · simp [h.lower i j hji]
  exact fixed_block_frob (fun i => ‖w i‖) hp (one_le_pow₀ (by norm_num)) hc hT hg
    (U := Matrix.of u) (fun {_ _} hij => h.lower _ _ hij) h.diag hb hinv s p hchar hs
end Matrices.ReducedFrame
end
section -- FixedDiagonalTsum
namespace Matrices
open Matrix Real
open scoped ENNReal
namespace ReducedFrame
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {v w : Fin (n+1) → E} {u : Fin (n+1) → Fin (n+1) → ℝ}
    {c T : ℝ}
set_option maxHeartbeats 1100000 in
theorem fixed_count_conjugate (h : ReducedFrame v w u) (hc : 0 ≤ c) (hT : 1 ≤ T)
    (s : Finset (Matrix (Fin (n+1)) (Fin (n+1)) ℤ))
    (p : Polynomial ℚ)
    (hchar : ∀ B ∈ s, (B.map (Int.castRingHom ℚ)).charpoly = p)
    (hs : ∀ B ∈ s, frob ((diagonal (fun i => ‖w i‖) * Matrix.of u) *
      B.map (Int.cast : ℤ → ℝ) * (diagonal (fun i => ‖w i‖) * Matrix.of u)⁻¹) ≤ c*T) :
    (∏ i, ∏ j with i < j, ‖w i‖ / ‖w j‖) * (s.card : ℝ) ≤
      fixedBlockConstant (n+1) (2^n) c * T^((n+1)^2-(n+1)) *
      ∏ i : Fin n, max T⁻¹ (exp (-((gapCoordinates n (fun j => log ‖w j‖)).2 i))) := by
  obtain ⟨V,_,hi,_⟩ := unit_triangular_inverse (U := Matrix.of u) h.diag h.lower
  have he : (diagonal (fun i => ‖w i‖) * Matrix.of u)⁻¹ =
      V * diagonal (fun i => ‖w i‖⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (Matrix.of u), hi, Matrix.mul_one,
      diagonal_mul_diagonal]
    simp [h.nz]
  simp only [he] at hs
  exact h.fixed_count_block hc hT hi s p hchar hs
set_option maxHeartbeats 1100000 in
theorem fixed_diagonal_tsum (h : ReducedFrame v w u) (hc : 0 ≤ c) (hT : 1 ≤ T)
    (p : Polynomial ℚ) :
    ENNReal.ofReal (∏ i, ∏ j with i<j, ‖w i‖/‖w j‖) *
      (∑' B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ,
        {B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ |
          (B.map (Int.castRingHom ℚ)).charpoly = p}.indicator
          (fun B => frobIndicator (c*T)
            ((diagonal (fun i => ‖w i‖) * Matrix.of u) * B.map (Int.cast : ℤ → ℝ) *
              (diagonal (fun i => ‖w i‖) * Matrix.of u)⁻¹)) B) ≤
    ENNReal.ofReal (fixedBlockConstant (n+1) (2^n) c * T^((n+1)^2-(n+1)) *
      ∏ i : Fin n, max T⁻¹ (exp (-((gapCoordinates n (fun j => log ‖w j‖)).2 i)))) := by
  classical
  let s := (h.diagonal_finite hc hT).toFinset.filter fun B =>
    (B.map (Int.castRingHom ℚ)).charpoly = p
  have hs := h.fixed_count_conjugate hc hT s p
    (fun B hB => (Finset.mem_filter.mp hB).2)
    (fun B hB => by simpa only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using
      (Finset.mem_filter.mp hB).1)
  have hn := Finset.prod_nonneg (s := Finset.univ) fun i _ =>
    Finset.prod_nonneg (s := Finset.univ.filter (i<·)) fun j _ =>
      div_nonneg (norm_nonneg (w i)) (norm_nonneg (w j))
  have he := ENNReal.ofReal_le_ofReal hs
  rw [ENNReal.ofReal_mul hn,ENNReal.ofReal_natCast] at he
  rw [tsum_eq_sum (s := s)]
  · convert he using 2
    refine (Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) ?_).trans (by simp)
    intro B hB
    obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hB
    have hb' := hb
    simp only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq] at hb'
    simp [frobIndicator,Set.indicator,hb']
    exact hp
  · intro B hB
    have hn' : ¬ (frob ((diagonal (fun i => ‖w i‖) * Matrix.of u) *
        B.map (Int.cast : ℤ → ℝ) * (diagonal (fun i => ‖w i‖) * Matrix.of u)⁻¹) ≤ c*T ∧
        (B.map (Int.castRingHom ℚ)).charpoly = p) := by
      simpa only [s,Finset.mem_filter,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using hB
    simp only [Set.indicator]
    split_ifs with hp
    · unfold frobIndicator
      simp only [Set.indicator]
      split_ifs with hb
      · exact (hn' ⟨hb,hp⟩).elim
      · rfl
    · rfl
end ReducedFrame
end Matrices
end
section -- PrimaryWeightedAverage
namespace Matrices
open Matrix MeasureTheory Real
open scoped ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l : ℕ}
set_option maxHeartbeats 1100000 in
private theorem cancel_primary_cross {a b x u v s z : ℝ≥0∞} {j : ℝ}
    (ha : a*x ≤ u) (hj : 0 < j) (hs : b*s ≤ x*v*(ENNReal.ofReal j⁻¹*z)) :
    a*b*ENNReal.ofReal j*s ≤ u*v*z := by
  have h : ENNReal.ofReal j * ENNReal.ofReal j⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hj.le, mul_inv_cancel₀ hj.ne', ENNReal.ofReal_one]
  calc
    _ = a * ENNReal.ofReal j * (b*s) := by ac_rfl
    _ ≤ a * ENNReal.ofReal j * (x*v*(ENNReal.ofReal j⁻¹*z)) := by gcongr
    _ = (a*x)*v*(ENNReal.ofReal j*ENNReal.ofReal j⁻¹)*z := by ac_rfl
    _ ≤ _ := by rw [h,mul_one]; gcongr
set_option maxHeartbeats 1100000 in
private theorem primary_blockConstant_nonneg (d : ℕ) (c : ℝ) : 0 ≤ blockConstant (d+1) (2^d) c := by
  have hD : 0 ≤ entryFactor (d+1) (2^d) c := zero_le_one.trans (le_max_left _ _)
  unfold blockConstant
  dsimp only
  exact mul_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)) (by positivity)
set_option maxHeartbeats 1100000 in
private theorem primary_fixedBlockConstant_nonneg (d : ℕ) (c : ℝ) : 0 ≤ fixedBlockConstant (d+1) (2^d) c := by
  have hD : 0 ≤ entryFactor (d+1) (2^d) c := zero_le_one.trans (le_max_left _ _)
  unfold fixedBlockConstant
  dsimp only
  exact mul_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)) (by positivity)
set_option maxHeartbeats 1100000 in
theorem primary_weighted_average (m : ℕ)
    {v w : Fin (k+1) → E} {u : Fin (k+1) → Fin (k+1) → ℝ}
    {v' w' : Fin (l+1) → F} {u' : Fin (l+1) → Fin (l+1) → ℝ}
    (h : ReducedFrame v w u) (h' : ReducedFrame v' w' u')
    {c T : ℝ} (hc : 1 ≤ c) (hT : 1 ≤ T) :
    let A := frameR w u
    let D := frameR w' u'
    ENNReal.ofReal (frameJacobian w) * ENNReal.ofReal (frameJacobian w') *
      ENNReal.ofReal (|A.det| ^ (l+1) / |D.det| ^ (k+1)) *
      (∫⁻ X in matrixCube (Fin (k+1)) (Fin (l+1)),
        primaryBlockCount m (c*T) (fromBlocks A (A * X) 0 D)
        ∂matrixVolume (Fin (k+1)) (Fin (l+1))) ≤
    ENNReal.ofReal (blockConstant (k+1) (2^k) c) * ENNReal.ofReal (fixedBlockConstant (l+1) (2^l) c) *
      ENNReal.ofReal c ^ ((k+1)*(l+1)+(k+1)*((k+1)-1)/2) *
      ENNReal.ofReal T ^ ((k+1)^2+((l+1)^2-(l+1))+((k+1)*(l+1)+(k+1)*((k+1)-1)/2)) *
      ENNReal.ofReal (frameGapWeight T w) * ENNReal.ofReal (frameGapWeight T w') *
      primaryFiberConstant (k+1) (l+1) := by
  dsimp only
  have ht := zero_lt_one.trans_le hT
  have hA := h.frameR_det_pos
  have hD := h'.frameR_det_pos
  have hc0 := zero_le_one.trans hc
  have hs := primary_block_summed_average m hA.ne' hD.ne' (one_le_mul_of_one_le_of_one_le hc hT)
    (h'.fixed_diagonal_tsum hc0 hT)
  simp only [Fintype.card_fin] at hs
  have hj := div_pos (pow_pos (abs_pos.mpr hA.ne') (l+1)) (pow_pos (abs_pos.mpr hD.ne') (k+1))
  refine (cancel_primary_cross (h.diagonal_tsum hc0 hT) hj hs).trans_eq ?_
  have h₁ := primary_blockConstant_nonneg k c
  have h₂ := primary_fixedBlockConstant_nonneg l c
  rw [ENNReal.ofReal_mul (mul_nonneg h₁ (pow_nonneg ht.le _)), ENNReal.ofReal_mul h₁,
    ENNReal.ofReal_mul (mul_nonneg h₂ (pow_nonneg ht.le _)), ENNReal.ofReal_mul h₂,
    ENNReal.ofReal_mul hc0, ENNReal.ofReal_pow ht.le, ENNReal.ofReal_pow ht.le,
    mul_pow,pow_add (ENNReal.ofReal T) ((k+1)^2+((l+1)^2-(l+1))),pow_add (ENNReal.ofReal T) ((k+1)^2)]
  unfold frameGapWeight gapWeight
  ac_rfl
set_option maxHeartbeats 1100000 in
theorem numeric_primary_bound (m : ℕ)
    {a : Fin (k+1) → ℝ} {b : Fin (l+1) → ℝ}
    {u : UpperPair (k+1) → ℝ} {v : UpperPair (l+1) → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hu : ∀ p, |u p| ≤ 1/2) (hv : ∀ p, |v p| ≤ 1/2)
    (hga : ∀ i j : Fin (k+1), j.val = i.val + 1 → sqrt 3 / 2 * a i ≤ a j)
    (hgb : ∀ i j : Fin (l+1), j.val = i.val + 1 → sqrt 3 / 2 * b i ≤ b j)
    {c T : ℝ} (hc : 1 ≤ c) (hT : 1 ≤ T) :
    let R := diagonal a * unitUpper u
    let S := diagonal b * unitUpper v
    ENNReal.ofReal (∏ i, ∏ j with i < j, a i / a j) *
      ENNReal.ofReal (∏ i, ∏ j with i < j, b i / b j) *
      ENNReal.ofReal ((∏ i, a i) ^ (l+1) / (∏ i, b i) ^ (k+1)) *
      (∫⁻ X in matrixCube (Fin (k+1)) (Fin (l+1)),
        primaryBlockCount m (c*T) (fromBlocks R (R * X) 0 S)
        ∂matrixVolume (Fin (k+1)) (Fin (l+1))) ≤
    ENNReal.ofReal (blockConstant (k+1) (2^k) c) * ENNReal.ofReal (fixedBlockConstant (l+1) (2^l) c) *
      ENNReal.ofReal c ^ ((k+1)*(l+1)+(k+1)*((k+1)-1)/2) *
      ENNReal.ofReal T ^ ((k+1)^2+((l+1)^2-(l+1))+((k+1)*(l+1)+(k+1)*((k+1)-1)/2)) *
      ENNReal.ofReal (gapWeight T (gapCoordinates k (fun i => log (a i))).2) *
      ENNReal.ofReal (gapWeight T (gapCoordinates l (fun i => log (b i))).2) *
      primaryFiberConstant (k+1) (l+1) := by
  have h := primary_weighted_average m (unitUpper_reduced_frame ha hu hga)
    (unitUpper_reduced_frame hb hv hgb) hc hT
  simp only [frameR,frameJacobian,frameGapWeight,numericW_norm ha,numericW_norm hb] at h
  dsimp only
  rw [← diagonal_unitUpper_abs_det ha u, ← diagonal_unitUpper_abs_det hb v]
  exact h
end Matrices
end
section -- TwoBlockCountFin
namespace Matrices
open Matrix MeasureTheory Real
open scoped ENNReal
noncomputable section
variable {k l : ℕ}
set_option maxHeartbeats 1100000 in
def twoBlockCountFin (k l : ℕ) (L : ℝ) (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ) :=
  twoBlockCount L (A.submatrix (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)) finSumFinEquiv)
set_option maxHeartbeats 1100000 in
theorem measurable_twoBlockCountFin (k l : ℕ) (L : ℝ) :
    Measurable (twoBlockCountFin k l L) :=
  (measurable_twoBlockCount L).comp (.of_eval_matrix _ fun _ _ => Matrix.measurable_apply)
set_option maxHeartbeats 1100000 in
theorem twoBlockCountFin_left_orthogonal (L : ℝ)
    {U : Matrix (Fin (k+l)) (Fin (k+l)) ℝ} (hU : Uᵀ * U = 1)
    (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ) :
    twoBlockCountFin k l L (U * A) = twoBlockCountFin k l L A := by
  let e : Fin k ⊕ Fin l ≃ Fin (k+l) := finSumFinEquiv
  have he : (U.submatrix e e)ᵀ * U.submatrix e e = 1 := by
    change Uᵀ.submatrix e e * U.submatrix e e = 1
    rw [submatrix_mul_equiv, hU, submatrix_one_equiv]
  unfold twoBlockCountFin twoBlockCount
  rw [← submatrix_mul_equiv _ _ _ e]
  apply tsum_congr
  intro B
  apply tsum_congr
  intro C
  unfold twoBlockTerm
  split_ifs
  · exact conjugateCount_left_orthogonal _ _ _ he
  · rfl
set_option maxHeartbeats 1100000 in
theorem twoBlockCountFin_block (L : ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (Y : Matrix (Fin k) (Fin l) ℝ) (S : Matrix (Fin l) (Fin l) ℝ) :
    twoBlockCountFin k l L (twoBlockFin R Y S) = twoBlockCount L (fromBlocks R Y 0 S) := by
  simp [twoBlockCountFin, twoBlockFin, submatrix_submatrix]
set_option maxHeartbeats 1100000 in
def twoBlockSlice (k l : ℕ) (L D H : ℝ) (t : Fin (k+l) → ℝ) (u : UpperPair (k+l) → ℝ) :=
  (twoBlockReductionDomain k l L D).indicator (twoBlockCountFin k l H)
    (diagonal (exp ∘ t) * unitUpper u)
set_option maxHeartbeats 1100000 in
theorem measurable_twoBlockSlice (k l : ℕ) (L D H : ℝ) (t : Fin (k+l) → ℝ) :
    Measurable (twoBlockSlice k l L D H t) := by
  have hu : Measurable (unitUpper (n := k+l)) := by
    apply Measurable.of_eval_matrix
    intro i j
    change Measurable fun u => qrEntry (fun _ => 1) u i j
    unfold qrEntry
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
    · exact measurable_const
  exact ((measurable_twoBlockCountFin k l H).indicator
    (twoBlockReductionDomain_measurable k l L D)).comp (measurable_rect_mul measurable_const hu)
set_option maxHeartbeats 1100000 in
def twoBlockDensity (t : Fin (k+l) → ℝ) :=
  ENNReal.ofReal ((∏ i, exp (t i)) ^ (k+l) * ∏ i, ∏ j with i < j, exp (t i) / exp (t j))
set_option maxHeartbeats 1100000 in
theorem twoBlockCountFin_qr (k l : ℕ) (L D H : ℝ) :
    (∫⁻ A in qrUpper ⁻¹' twoBlockReductionDomain k l L D,
      twoBlockCountFin k l H A ∂matrixVolume (Fin (k+l)) (Fin (k+l))) =
    qrSphereMass (k+l) * ∫⁻ t, twoBlockDensity (k := k) (l := l) t *
      ∫⁻ u, twoBlockSlice k l L D H t u := by
  let S := twoBlockReductionDomain k l L D
  have hs : MeasurableSet S := twoBlockReductionDomain_measurable k l L D
  rw [← lintegral_indicator (hs.preimage measurable_qrUpper)]
  rw [matrix_qr_integral ((measurable_twoBlockCountFin k l H).indicator (hs.preimage measurable_qrUpper))]
  · congr 1
    apply lintegral_congr
    intro t
    congr 1
    apply lintegral_congr
    intro u
    unfold twoBlockSlice
    let A := diagonal (exp ∘ t) * unitUpper u
    have h : A ∈ qrUpper ⁻¹' S ↔ A ∈ S := by
      change qrUpper A ∈ S ↔ A ∈ S
      rw [qrUpper_triangular]
    by_cases ha : A ∈ S
    · rw [Set.indicator_of_mem (h.mpr ha), Set.indicator_of_mem ha]
    · rw [Set.indicator_of_notMem (mt h.mp ha), Set.indicator_of_notMem ha]
  · intro U hU A
    have hu := (mem_orthogonalGroup_iff' (Fin (k+l)) ℝ).mp hU
    have h : U * A ∈ qrUpper ⁻¹' S ↔ A ∈ qrUpper ⁻¹' S := by
      change qrUpper (U * A) ∈ S ↔ qrUpper A ∈ S
      rw [qrUpper_left_orthogonal A hu]
    by_cases ha : A ∈ qrUpper ⁻¹' S
    · rw [Set.indicator_of_mem (h.mpr ha), Set.indicator_of_mem ha,
        twoBlockCountFin_left_orthogonal H hu]
    · rw [Set.indicator_of_notMem (mt h.mp ha), Set.indicator_of_notMem ha]
end
end Matrices
end
section -- TwoBlockIntegralUpper
namespace Matrices
open Matrix MeasureTheory Real
open scoped ENNReal
noncomputable section
variable {k l : ℕ}
set_option maxHeartbeats 1100000 in
def twoBlockCoeff (k l : ℕ) (D c : ℝ) :=
  ENNReal.ofReal (exp (((k+l : ℕ) : ℝ) * D)) *
    ENNReal.ofReal (blockConstant k (2^(k-1)) c) *
    ENNReal.ofReal (blockConstant l (2^(l-1)) c) *
    ENNReal.ofReal c ^ (k*l) * matrixVolume (Fin k) (Fin l) {X | frob X ≤ 1}
set_option maxHeartbeats 1100000 in
def twoBlockWeight (k l : ℕ) (T B D : ℝ) :=
  (logRegion k l T B D (log 2)).indicator (fun p =>
      ENNReal.ofReal (gapWeight T (gapCoordinates k p.1).2) *
      ENNReal.ofReal (gapWeight T (gapCoordinates l p.2).2))
set_option maxHeartbeats 1100000 in
theorem twoBlock_density_le (t : Fin (k+l) → ℝ) {D : ℝ} (hd : |∑ i, t i| ≤ D) :
    let a := fun i : Fin k => exp (t (i.castAdd l))
    let b := fun i : Fin l => exp (t (i.natAdd k))
    twoBlockDensity (k := k) (l := l) t ≤ ENNReal.ofReal (exp (((k+l : ℕ) : ℝ) * D)) *
      (ENNReal.ofReal (∏ i, ∏ j with i < j, a i / a j) *
       ENNReal.ofReal (∏ i, ∏ j with i < j, b i / b j) *
       ENNReal.ofReal ((∏ i, a i)^l / (∏ j, b j)^k)) := by
  refine (ENNReal.ofReal_le_ofReal (two_block_log_density_le (k := k) (l := l) t hd)).trans_eq ?_
  have hp {n : ℕ} (a : Fin n → ℝ) :
      0 ≤ ∏ i, ∏ j with i < j, exp (a i) / exp (a j) :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
  have ha := hp (fun i : Fin k => t (i.castAdd l))
  have hb := hp (fun j : Fin l => t (j.natAdd k))
  rw [exp_sum, exp_sum, ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_mul (mul_nonneg ha hb), ENNReal.ofReal_mul ha]
set_option maxHeartbeats 1100000 in
private theorem shear_subset (t : Fin (k+l) → ℝ)
    (u : UpperPair k → ℝ) (v : UpperPair l → ℝ) (L D H : ℝ) :
    let R := diagonal (exp ∘ (fun i : Fin k => t (i.castAdd l))) * unitUpper u
    let S := diagonal (exp ∘ (fun i : Fin l => t (i.natAdd k))) * unitUpper v
    (∫⁻ X, twoBlockSlice k l L D H t (joinUpper (u,v,unitUpper u * X))
      ∂matrixVolume (Fin k) (Fin l)) ≤
    ∫⁻ X in matrixCube (Fin k) (Fin l), twoBlockCount H (fromBlocks R (R * X) 0 S)
      ∂matrixVolume (Fin k) (Fin l) := by
  dsimp only
  rw [← lintegral_indicator (matrixCube_measurable _ _)]
  apply lintegral_mono
  intro X
  dsimp only [twoBlockSlice]
  by_cases hm : diagonal (exp ∘ t) * unitUpper (joinUpper (u,v,unitUpper u * X)) ∈
      twoBlockReductionDomain k l L D
  · have hx := ((twoBlockReductionDomain_pullback t u v X L D).mp hm).2.2.1
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem hx, twoBlockReductionDomain_reconstruct hm,
      twoBlockR_join, twoBlockS_join, twoBlockX_join, twoBlockCountFin_block]
  · rw [Set.indicator_of_notMem hm]
    exact zero_le
set_option maxHeartbeats 1100000 in
theorem twoBlock_shear_bound (t : Fin ((k+1)+(l+1)) → ℝ)
    (u : UpperPair (k+1) → ℝ) (v : UpperPair (l+1) → ℝ)
    (B D : ℝ) {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) :
    let x := fun i : Fin (k+1) => t (i.castAdd (l+1))
    let y := fun j : Fin (l+1) => t (j.natAdd (k+1))
    twoBlockDensity (k := k+1) (l := l+1) t *
      (∫⁻ X, twoBlockSlice (k+1) (l+1) (B*log T) D (c*T) t (joinUpper (u,v,unitUpper u * X))
        ∂matrixVolume (Fin (k+1)) (Fin (l+1))) ≤
    {u : UpperPair (k+1) → ℝ | ∀ i, |u i| ≤ 1 / 2}.indicator (fun _ =>
      {v : UpperPair (l+1) → ℝ | ∀ i, |v i| ≤ 1 / 2}.indicator (fun _ =>
        twoBlockCoeff (k+1) (l+1) D c * ENNReal.ofReal T ^ ((k+1)^2+(l+1)^2+(k+1)*(l+1)) *
        twoBlockWeight k l T B D (x,y)) v) u := by
  intro x y
  by_cases hm : ∃ X : Matrix (Fin (k+1)) (Fin (l+1)) ℝ,
      diagonal (exp ∘ t) * unitUpper (joinUpper (u,v,unitUpper u * X)) ∈
        twoBlockReductionDomain (k+1) (l+1) (B*log T) D
  · obtain ⟨X,hx⟩ := hm
    obtain ⟨h₁,h₂,_,ht,hd⟩ := (twoBlockReductionDomain_pullback t u v X _ _).mp hx
    obtain ⟨hu,hg⟩ := (reducedBlockShape_log_iff x u).mp h₁
    obtain ⟨hv,hh⟩ := (reducedBlockShape_log_iff y v).mp h₂
    have hr : (x,y) ∈ logRegion k l T B D (log 2) := by
      apply reduced_log_region _ (fun i => ht _) (fun j => ht _)
        (fun i => hg _ _ rfl) (fun j => hh _ _ rfl)
      rwa [Fin.sum_univ_add] at hd
    rw [Set.indicator_of_mem (show u ∈ {u : UpperPair (k+1) → ℝ | ∀ i, |u i| ≤ 1 / 2} from hu),
        Set.indicator_of_mem (show v ∈ {v : UpperPair (l+1) → ℝ | ∀ i, |v i| ≤ 1 / 2} from hv),
        twoBlockWeight, Set.indicator_of_mem hr]
    have hn := numeric_two_block_bound (a := exp ∘ x) (b := exp ∘ y)
      (fun _ => exp_pos _) (fun _ => exp_pos _) hu hv
      (fun i j e => hg i j e.symm) (fun i j e => hh i j e.symm) hc hT
    simp only [Function.comp_apply, log_exp] at hn
    refine (mul_le_mul' (twoBlock_density_le (k := k+1) (l := l+1) t hd)
      (shear_subset t u v (B*log T) D (c*T))).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_right hn _).trans_eq ?_
    simp only [twoBlockCoeff, Nat.add_sub_cancel]
    ac_rfl
  · push Not at hm
    have hz (X : Matrix (Fin (k+1)) (Fin (l+1)) ℝ) :
        twoBlockSlice (k+1) (l+1) (B*log T) D (c*T) t (joinUpper (u,v,unitUpper u * X)) = 0 :=
      Set.indicator_of_notMem (hm X) _
    simp only [hz, lintegral_zero, mul_zero, zero_le]
set_option maxHeartbeats 1100000 in
theorem twoBlock_integrate_cubes {f : (UpperPair k → ℝ) → (UpperPair l → ℝ) → ℝ≥0∞}
    {d C : ℝ≥0∞} (hd : d ≠ ⊤)
    (h : ∀ u v, d * f u v ≤
      {u : UpperPair k → ℝ | ∀ i, |u i| ≤ 1 / 2}.indicator (fun _ =>
      {v : UpperPair l → ℝ | ∀ i, |v i| ≤ 1 / 2}.indicator (fun _ => C) v) u) :
    d * (∫⁻ u, ∫⁻ v, f u v) ≤ C := by
  rw [← lintegral_const_mul' _ _ hd]
  refine le_trans (b := ∫⁻ u, {u : UpperPair k → ℝ | ∀ i, |u i| ≤ 1 / 2}.indicator
    (fun _ => C) u) ?_ (by rw [lintegral_indicator_const (upperCube_measurable k),
      volume_upperCube, mul_one])
  apply lintegral_mono
  intro u
  dsimp only
  rw [← lintegral_const_mul' _ _ hd]
  refine (lintegral_mono (h u)).trans ?_
  by_cases hu : u ∈ {u : UpperPair k → ℝ | ∀ i, |u i| ≤ 1 / 2}
  · simp only [Set.indicator_of_mem hu, lintegral_indicator_const (upperCube_measurable l),
      volume_upperCube, mul_one, le_refl]
  · simp only [Set.indicator_of_notMem hu, lintegral_zero, le_refl]
set_option maxHeartbeats 1100000 in
theorem twoBlockCoeff_ne_top (k l : ℕ) (D c : ℝ) : twoBlockCoeff k l D c ≠ ⊤ := by
  unfold twoBlockCoeff
  exact ENNReal.mul_ne_top (by finiteness) frob_unit_volume_finite
set_option maxHeartbeats 1100000 in
private theorem absorb_coeff {P : ℝ≥0∞} (hP : P ≠ ⊤) {K T : ℝ} (hK : 0 < K)
    (hT : 1 ≤ T) (n : ℕ) :
    P * ENNReal.ofReal T ^ n * ENNReal.ofReal (K * log T) ≤
      ENNReal.ofReal ((P.toReal * K + 1) * T ^ n * log T) := by
  have ht := zero_le_one.trans hT
  rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_mul (show 0 ≤ (P.toReal*K+1)*T^n by positivity),
    ENNReal.ofReal_mul (show 0 ≤ P.toReal*K+1 by positivity), ENNReal.ofReal_pow ht]
  rw [← mul_assoc, mul_right_comm P]
  apply mul_le_mul_left
  apply mul_le_mul_left
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (show P.toReal * K ≤ P.toReal * K + 1 by linarith))
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hP]
set_option maxHeartbeats 1100000 in
theorem two_block_integral_upper (k l : ℕ) {c B D : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 1 ≤ T →
    (∫⁻ A in qrUpper ⁻¹' twoBlockReductionDomain (k+1) (l+1) (B*log T) D,
      twoBlockCountFin (k+1) (l+1) (c*T) A
      ∂matrixVolume (Fin ((k+1)+(l+1))) (Fin ((k+1)+(l+1)))) ≤
    ENNReal.ofReal (C * T ^ ((k+1)^2+(l+1)^2+(k+1)*(l+1)) * log T) := by
  obtain ⟨K,hK,hl⟩ := logRegion_bound k l hB hD (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  let P := qrSphereMass ((k+1)+(l+1)) * twoBlockCoeff (k+1) (l+1) D c
  have hP : P ≠ ⊤ := ENNReal.mul_ne_top (qrSphereMass_ne_top _) (twoBlockCoeff_ne_top _ _ _ _)
  refine ⟨P.toReal * K + 1, by positivity, ?_⟩
  intro T hT
  let n := (k+1)^2+(l+1)^2+(k+1)*(l+1)
  have hw : (∫⁻ p, twoBlockWeight k l T B D p) ≤ ENNReal.ofReal (K * log T) := by
    unfold twoBlockWeight
    rw [lintegral_indicator (logRegion_measurable ..)]
    exact hl hT
  rw [← lintegral_logCoordinateSplit] at hw
  have hfin : twoBlockCoeff (k+1) (l+1) D c * ENNReal.ofReal T ^ n ≠ ⊤ :=
    ENNReal.mul_ne_top (twoBlockCoeff_ne_top _ _ _ _) (by finiteness)
  rw [twoBlockCountFin_qr]
  refine le_trans ?_ (absorb_coeff hP hK hT n)
  unfold P
  rw [mul_assoc (qrSphereMass _) _ (ENNReal.ofReal T ^ n), mul_assoc (qrSphereMass _)]
  apply mul_le_mul_right
  refine le_trans ?_ (mul_le_mul_right hw _)
  rw [← lintegral_const_mul' _ _ hfin]
  apply lintegral_mono
  intro t
  dsimp only
  rw [lintegral_upper_shear (k := k+1) (l := l+1) (measurable_twoBlockSlice _ _ _ _ _ t)]
  apply twoBlock_integrate_cubes (k := k+1) (l := l+1) ENNReal.ofReal_ne_top
  intro u v
  exact twoBlock_shear_bound t u v B D hc hT
end
end Matrices
end
section -- PrimaryIntegralUpper
namespace Matrices
open Matrix MeasureTheory Real
open scoped ENNReal
noncomputable section
variable {k l : ℕ}
set_option maxHeartbeats 1100000 in
def primaryBlockCountFin (m k l : ℕ) (L : ℝ) (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ) :=
  primaryBlockCount m L (A.submatrix (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)) finSumFinEquiv)
set_option maxHeartbeats 1100000 in
theorem measurable_primaryBlockCountFin (m k l : ℕ) (L : ℝ) :
    Measurable (primaryBlockCountFin m k l L) :=
  (measurable_primaryBlockCount m L).comp (.of_eval_matrix _ fun _ _ => Matrix.measurable_apply)
set_option maxHeartbeats 1100000 in
theorem primaryBlockCountFin_left_orthogonal (m : ℕ) (L : ℝ)
    {U : Matrix (Fin (k+l)) (Fin (k+l)) ℝ} (hU : Uᵀ * U = 1)
    (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ) :
    primaryBlockCountFin m k l L (U * A) = primaryBlockCountFin m k l L A := by
  let e : Fin k ⊕ Fin l ≃ Fin (k+l) := finSumFinEquiv
  have he : (U.submatrix e e)ᵀ * U.submatrix e e = 1 := by
    change Uᵀ.submatrix e e * U.submatrix e e = 1
    rw [submatrix_mul_equiv, hU, submatrix_one_equiv]
  unfold primaryBlockCountFin
  rw [← submatrix_mul_equiv _ _ _ e]
  exact primaryBlockCount_left_orthogonal m L _ he
set_option maxHeartbeats 1100000 in
theorem primaryBlockCountFin_block (m : ℕ) (L : ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (Y : Matrix (Fin k) (Fin l) ℝ) (S : Matrix (Fin l) (Fin l) ℝ) :
    primaryBlockCountFin m k l L (twoBlockFin R Y S) = primaryBlockCount m L (fromBlocks R Y 0 S) := by
  simp [primaryBlockCountFin, twoBlockFin, submatrix_submatrix]
set_option maxHeartbeats 1100000 in
def primaryBlockSlice (m k l : ℕ) (L D H : ℝ) (t : Fin (k+l) → ℝ) (u : UpperPair (k+l) → ℝ) :=
  (twoBlockReductionDomain k l L D).indicator (primaryBlockCountFin m k l H)
    (diagonal (exp ∘ t) * unitUpper u)
set_option maxHeartbeats 1100000 in
theorem measurable_primaryBlockSlice (m k l : ℕ) (L D H : ℝ) (t : Fin (k+l) → ℝ) :
    Measurable (primaryBlockSlice m k l L D H t) := by
  have hu : Measurable (unitUpper (n := k+l)) := by
    apply Measurable.of_eval_matrix
    intro i j
    change Measurable fun u => qrEntry (fun _ => 1) u i j
    unfold qrEntry
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
    · exact measurable_const
  exact ((measurable_primaryBlockCountFin m k l H).indicator
    (twoBlockReductionDomain_measurable k l L D)).comp (measurable_rect_mul measurable_const hu)
set_option maxHeartbeats 1100000 in
theorem primaryBlockCountFin_qr (m k l : ℕ) (L D H : ℝ) :
    (∫⁻ A in qrUpper ⁻¹' twoBlockReductionDomain k l L D,
      primaryBlockCountFin m k l H A ∂matrixVolume (Fin (k+l)) (Fin (k+l))) =
    qrSphereMass (k+l) * ∫⁻ t, twoBlockDensity (k := k) (l := l) t *
      ∫⁻ u, primaryBlockSlice m k l L D H t u := by
  let S := twoBlockReductionDomain k l L D
  have hs : MeasurableSet S := twoBlockReductionDomain_measurable k l L D
  rw [← lintegral_indicator (hs.preimage measurable_qrUpper)]
  rw [matrix_qr_integral ((measurable_primaryBlockCountFin m k l H).indicator (hs.preimage measurable_qrUpper))]
  · congr 1
    apply lintegral_congr
    intro t
    congr 1
    apply lintegral_congr
    intro u
    unfold primaryBlockSlice
    let A := diagonal (exp ∘ t) * unitUpper u
    have h : A ∈ qrUpper ⁻¹' S ↔ A ∈ S := by
      change qrUpper A ∈ S ↔ A ∈ S
      rw [qrUpper_triangular]
    by_cases ha : A ∈ S
    · rw [Set.indicator_of_mem (h.mpr ha), Set.indicator_of_mem ha]
    · rw [Set.indicator_of_notMem (mt h.mp ha), Set.indicator_of_notMem ha]
  · intro U hU A
    have hu := (mem_orthogonalGroup_iff' (Fin (k+l)) ℝ).mp hU
    have h : U * A ∈ qrUpper ⁻¹' S ↔ A ∈ qrUpper ⁻¹' S := by
      change qrUpper (U * A) ∈ S ↔ qrUpper A ∈ S
      rw [qrUpper_left_orthogonal A hu]
    by_cases ha : A ∈ qrUpper ⁻¹' S
    · rw [Set.indicator_of_mem (h.mpr ha), Set.indicator_of_mem ha,
        primaryBlockCountFin_left_orthogonal m H hu]
    · rw [Set.indicator_of_notMem (mt h.mp ha), Set.indicator_of_notMem ha]
set_option maxHeartbeats 1100000 in
def primaryBlockCoeff (k l : ℕ) (D c : ℝ) :=
  ENNReal.ofReal (exp (((k+l : ℕ) : ℝ) * D)) *
    ENNReal.ofReal (blockConstant k (2^(k-1)) c) *
    ENNReal.ofReal (fixedBlockConstant l (2^(l-1)) c) *
    ENNReal.ofReal c ^ (k*l + k*(k-1)/2) * primaryFiberConstant k l
set_option maxHeartbeats 1100000 in
private theorem density_le (t : Fin (k+l) → ℝ) {D : ℝ} (hd : |∑ i, t i| ≤ D) :
    let a := fun i : Fin k => exp (t (i.castAdd l))
    let b := fun i : Fin l => exp (t (i.natAdd k))
    twoBlockDensity (k := k) (l := l) t ≤ ENNReal.ofReal (exp (((k+l : ℕ) : ℝ) * D)) *
      (ENNReal.ofReal (∏ i, ∏ j with i < j, a i / a j) *
       ENNReal.ofReal (∏ i, ∏ j with i < j, b i / b j) *
       ENNReal.ofReal ((∏ i, a i)^l / (∏ j, b j)^k)) := by
  refine (ENNReal.ofReal_le_ofReal (two_block_log_density_le (k := k) (l := l) t hd)).trans_eq ?_
  have hp {n : ℕ} (a : Fin n → ℝ) :
      0 ≤ ∏ i, ∏ j with i < j, exp (a i) / exp (a j) :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
  have ha := hp (fun i : Fin k => t (i.castAdd l))
  have hb := hp (fun j : Fin l => t (j.natAdd k))
  rw [exp_sum, exp_sum, ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_mul (mul_nonneg ha hb), ENNReal.ofReal_mul ha]
set_option maxHeartbeats 1100000 in
private theorem shear_subset_second (m : ℕ) (t : Fin (k+l) → ℝ)
    (u : UpperPair k → ℝ) (v : UpperPair l → ℝ) (L D H : ℝ) :
    let R := diagonal (exp ∘ (fun i : Fin k => t (i.castAdd l))) * unitUpper u
    let S := diagonal (exp ∘ (fun i : Fin l => t (i.natAdd k))) * unitUpper v
    (∫⁻ X, primaryBlockSlice m k l L D H t (joinUpper (u,v,unitUpper u * X))
      ∂matrixVolume (Fin k) (Fin l)) ≤
    ∫⁻ X in matrixCube (Fin k) (Fin l), primaryBlockCount m H (fromBlocks R (R * X) 0 S)
      ∂matrixVolume (Fin k) (Fin l) := by
  dsimp only
  rw [← lintegral_indicator (matrixCube_measurable _ _)]
  apply lintegral_mono
  intro X
  dsimp only [primaryBlockSlice]
  by_cases hm : diagonal (exp ∘ t) * unitUpper (joinUpper (u,v,unitUpper u * X)) ∈
      twoBlockReductionDomain k l L D
  · have hx := ((twoBlockReductionDomain_pullback t u v X L D).mp hm).2.2.1
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem hx, twoBlockReductionDomain_reconstruct hm,
      twoBlockR_join, twoBlockS_join, twoBlockX_join, primaryBlockCountFin_block]
  · rw [Set.indicator_of_notMem hm]
    exact zero_le
set_option maxHeartbeats 1100000 in
private theorem shear_bound (m : ℕ) (t : Fin ((k+1)+(l+1)) → ℝ)
    (u : UpperPair (k+1) → ℝ) (v : UpperPair (l+1) → ℝ)
    (B D : ℝ) {c T : ℝ} (hc : 1 ≤ c) (hT : 1 ≤ T) :
    let x := fun i : Fin (k+1) => t (i.castAdd (l+1))
    let y := fun j : Fin (l+1) => t (j.natAdd (k+1))
    twoBlockDensity (k := k+1) (l := l+1) t *
      (∫⁻ X, primaryBlockSlice m (k+1) (l+1) (B*log T) D (c*T) t (joinUpper (u,v,unitUpper u * X))
        ∂matrixVolume (Fin (k+1)) (Fin (l+1))) ≤
    {u : UpperPair (k+1) → ℝ | ∀ i, |u i| ≤ 1 / 2}.indicator (fun _ =>
      {v : UpperPair (l+1) → ℝ | ∀ i, |v i| ≤ 1 / 2}.indicator (fun _ =>
        primaryBlockCoeff (k+1) (l+1) D c * ENNReal.ofReal T ^ ((k+1)^2+((l+1)^2-(l+1))+((k+1)*(l+1)+(k+1)*((k+1)-1)/2)) *
        twoBlockWeight k l T B D (x,y)) v) u := by
  intro x y
  by_cases hm : ∃ X : Matrix (Fin (k+1)) (Fin (l+1)) ℝ,
      diagonal (exp ∘ t) * unitUpper (joinUpper (u,v,unitUpper u * X)) ∈
        twoBlockReductionDomain (k+1) (l+1) (B*log T) D
  · obtain ⟨X,hx⟩ := hm
    obtain ⟨h₁,h₂,_,ht,hd⟩ := (twoBlockReductionDomain_pullback t u v X _ _).mp hx
    obtain ⟨hu,hg⟩ := (reducedBlockShape_log_iff x u).mp h₁
    obtain ⟨hv,hh⟩ := (reducedBlockShape_log_iff y v).mp h₂
    have hr : (x,y) ∈ logRegion k l T B D (log 2) := by
      apply reduced_log_region _ (fun i => ht _) (fun j => ht _)
        (fun i => hg _ _ rfl) (fun j => hh _ _ rfl)
      rwa [Fin.sum_univ_add] at hd
    rw [Set.indicator_of_mem (show u ∈ {u : UpperPair (k+1) → ℝ | ∀ i, |u i| ≤ 1 / 2} from hu),
        Set.indicator_of_mem (show v ∈ {v : UpperPair (l+1) → ℝ | ∀ i, |v i| ≤ 1 / 2} from hv),
        twoBlockWeight, Set.indicator_of_mem hr]
    have hn := numeric_primary_bound m (a := exp ∘ x) (b := exp ∘ y)
      (fun _ => exp_pos _) (fun _ => exp_pos _) hu hv
      (fun i j e => hg i j e.symm) (fun i j e => hh i j e.symm) hc hT
    simp only [Function.comp_apply, log_exp] at hn
    refine (mul_le_mul' (density_le (k := k+1) (l := l+1) t hd)
      (shear_subset_second m t u v (B*log T) D (c*T))).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_right hn _).trans_eq ?_
    simp only [primaryBlockCoeff, Nat.add_sub_cancel]
    ac_rfl
  · push Not at hm
    have hz (X : Matrix (Fin (k+1)) (Fin (l+1)) ℝ) :
        primaryBlockSlice m (k+1) (l+1) (B*log T) D (c*T) t (joinUpper (u,v,unitUpper u * X)) = 0 :=
      Set.indicator_of_notMem (hm X) _
    simp only [hz, lintegral_zero, mul_zero, zero_le]
set_option maxHeartbeats 1100000 in
private theorem integrate_cubes {f : (UpperPair k → ℝ) → (UpperPair l → ℝ) → ℝ≥0∞}
    {d C : ℝ≥0∞} (hd : d ≠ ⊤)
    (h : ∀ u v, d * f u v ≤
      {u : UpperPair k → ℝ | ∀ i, |u i| ≤ 1 / 2}.indicator (fun _ =>
      {v : UpperPair l → ℝ | ∀ i, |v i| ≤ 1 / 2}.indicator (fun _ => C) v) u) :
    d * (∫⁻ u, ∫⁻ v, f u v) ≤ C := by
  rw [← lintegral_const_mul' _ _ hd]
  refine le_trans (b := ∫⁻ u, {u : UpperPair k → ℝ | ∀ i, |u i| ≤ 1 / 2}.indicator
    (fun _ => C) u) ?_ (by rw [lintegral_indicator_const (upperCube_measurable k),
      volume_upperCube, mul_one])
  apply lintegral_mono
  intro u
  dsimp only
  rw [← lintegral_const_mul' _ _ hd]
  refine (lintegral_mono (h u)).trans ?_
  by_cases hu : u ∈ {u : UpperPair k → ℝ | ∀ i, |u i| ≤ 1 / 2}
  · simp only [Set.indicator_of_mem hu, lintegral_indicator_const (upperCube_measurable l),
      volume_upperCube, mul_one, le_refl]
  · simp only [Set.indicator_of_notMem hu, lintegral_zero, le_refl]
set_option maxHeartbeats 1100000 in
theorem primaryBlockCoeff_ne_top (k l : ℕ) (D c : ℝ) : primaryBlockCoeff k l D c ≠ ⊤ := by
  unfold primaryBlockCoeff
  exact ENNReal.mul_ne_top (by finiteness) (primaryFiberConstant_ne_top _ _)
set_option maxHeartbeats 1100000 in
private theorem absorb_coeff_second {P : ℝ≥0∞} (hP : P ≠ ⊤) {K T : ℝ} (hK : 0 < K)
    (hT : 1 ≤ T) (n : ℕ) :
    P * ENNReal.ofReal T ^ n * ENNReal.ofReal (K * log T) ≤
      ENNReal.ofReal ((P.toReal * K + 1) * T ^ n * log T) := by
  have ht := zero_le_one.trans hT
  rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_mul (show 0 ≤ (P.toReal*K+1)*T^n by positivity),
    ENNReal.ofReal_mul (show 0 ≤ P.toReal*K+1 by positivity), ENNReal.ofReal_pow ht]
  rw [← mul_assoc, mul_right_comm P]
  apply mul_le_mul_left
  apply mul_le_mul_left
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (show P.toReal * K ≤ P.toReal * K + 1 by linarith))
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hP]
set_option maxHeartbeats 1100000 in
theorem primary_integral_upper (m k l : ℕ) {c B D : ℝ} (hc : 1 ≤ c) (hB : 0 ≤ B)
    (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 1 ≤ T →
    (∫⁻ A in qrUpper ⁻¹' twoBlockReductionDomain (k+1) (l+1) (B*log T) D,
      primaryBlockCountFin m (k+1) (l+1) (c*T) A
      ∂matrixVolume (Fin ((k+1)+(l+1))) (Fin ((k+1)+(l+1)))) ≤
    ENNReal.ofReal (C * T ^ ((k+1)^2+((l+1)^2-(l+1))+((k+1)*(l+1)+(k+1)*((k+1)-1)/2)) * log T) := by
  obtain ⟨K,hK,hl⟩ := logRegion_bound k l hB hD (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  let P := qrSphereMass ((k+1)+(l+1)) * primaryBlockCoeff (k+1) (l+1) D c
  have hP : P ≠ ⊤ := ENNReal.mul_ne_top (qrSphereMass_ne_top _) (primaryBlockCoeff_ne_top _ _ _ _)
  refine ⟨P.toReal * K + 1, by positivity, ?_⟩
  intro T hT
  let n := (k+1)^2+((l+1)^2-(l+1))+((k+1)*(l+1)+(k+1)*((k+1)-1)/2)
  have hw : (∫⁻ p, twoBlockWeight k l T B D p) ≤ ENNReal.ofReal (K * log T) := by
    unfold twoBlockWeight
    rw [lintegral_indicator (logRegion_measurable ..)]
    exact hl hT
  rw [← lintegral_logCoordinateSplit] at hw
  have hfin : primaryBlockCoeff (k+1) (l+1) D c * ENNReal.ofReal T ^ n ≠ ⊤ :=
    ENNReal.mul_ne_top (primaryBlockCoeff_ne_top _ _ _ _) (by finiteness)
  rw [primaryBlockCountFin_qr]
  refine le_trans ?_ (absorb_coeff_second hP hK hT n)
  unfold P
  rw [mul_assoc (qrSphereMass _) _ (ENNReal.ofReal T ^ n), mul_assoc (qrSphereMass _)]
  apply mul_le_mul_right
  refine le_trans ?_ (mul_le_mul_right hw _)
  rw [← lintegral_const_mul' _ _ hfin]
  apply lintegral_mono
  intro t
  dsimp only
  rw [lintegral_upper_shear (k := k+1) (l := l+1) (measurable_primaryBlockSlice m _ _ _ _ _ t)]
  apply integrate_cubes (k := k+1) (l := l+1) ENNReal.ofReal_ne_top
  intro u v
  exact shear_bound m t u v B D hc hT
end
end Matrices
end
section -- PrimaryCountMultiplicity
namespace Matrices
open Matrix
set_option maxHeartbeats 1100000 in
def validPrimaryBlocks {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (m : ℕ) (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) : Prop :=
  (Irreducible (M.toBlocks₁₁.map (Int.castRingHom ℚ)).charpoly ∧
    (M.toBlocks₂₂.map (Int.castRingHom ℚ)).charpoly =
      (M.toBlocks₁₁.map (Int.castRingHom ℚ)).charpoly ^ (m+1)) ∧
    M.toBlocks₁₂ ∈ primaryUpper m M.toBlocks₁₁ M.toBlocks₂₂
open scoped ENNReal
set_option maxHeartbeats 1100000 in
theorem primaryBlockCount_card_le (m : ℕ) {ι κ I : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Fintype I] (h : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (M : I → Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) {L : ℝ} (hi : Function.Injective M)
    (hf : ∀ i, frob (h * (M i).map Int.cast * h⁻¹) ≤ L)
    (hz : ∀ i, (M i).toBlocks₂₁ = 0)
    (hc : ∀ i, validPrimaryBlocks m (M i)) :
    (Fintype.card I : ℝ≥0∞) ≤ primaryBlockCount m L h := by
  classical
  let encode := fun i => ((M i).toBlocks₁₁,(M i).toBlocks₂₂,(M i).toBlocks₁₂)
  have he : Function.Injective encode := by
    intro i j hij
    simp only [encode, Prod.mk.injEq] at hij
    exact hi (Matrix.ext_iff_blocks.mpr ⟨hij.1, hij.2.2, (hz i).trans (hz j).symm, hij.2.1⟩)
  let weight := fun p : Matrix ι ι ℤ × Matrix κ κ ℤ × Matrix ι κ ℤ =>
    if Irreducible (p.1.map (Int.castRingHom ℚ)).charpoly ∧
      (p.2.1.map (Int.castRingHom ℚ)).charpoly = (p.1.map (Int.castRingHom ℚ)).charpoly ^ (m+1)
    then (primaryUpper m p.1 p.2.1).indicator (fun Z => frobIndicator L
      (h * fromBlocks (p.1.map Int.cast) (Z.map Int.cast) 0 (p.2.1.map Int.cast) * h⁻¹)) p.2.2
    else 0
  have hw (i : I) : 1 ≤ weight (encode i) := by
    have hm := congrArg (fun N => Matrix.map N (Int.cast : ℤ → ℝ)) (fromBlocks_toBlocks (M i))
    simp only [hz i, Matrix.fromBlocks_map, Matrix.map_zero _ (Int.cast_zero (R := ℝ))] at hm
    simp only [weight, encode, if_pos (hc i).1, Set.indicator_of_mem (hc i).2, frobIndicator, hm]
    rw [Set.indicator_of_mem (show h * (M i).map Int.cast * h⁻¹ ∈ {X | frob X ≤ L} from hf i)]
  calc
    _ = ∑' _i : I, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑' i, weight (encode i) := ENNReal.tsum_le_tsum hw
    _ ≤ ∑' p, weight p := ENNReal.tsum_comp_le_tsum_of_injective he weight
    _ = primaryBlockCount m L h := by
      rw [ENNReal.tsum_prod', primaryBlockCount]
      apply tsum_congr
      intro B
      rw [ENNReal.tsum_prod']
      apply tsum_congr
      intro C
      by_cases hp : Irreducible (B.map (Int.castRingHom ℚ)).charpoly ∧
          (C.map (Int.castRingHom ℚ)).charpoly = (B.map (Int.castRingHom ℚ)).charpoly ^ (m+1)
      · simp only [weight, primaryBlockTerm, hp, conjugateCount]
        exact (tsum_subtype (primaryUpper m B C) (fun Z => frobIndicator L
          (h * fromBlocks (B.map Int.cast) (Z.map Int.cast) 0 (C.map Int.cast) * h⁻¹))).symm
      · simp only [weight, primaryBlockTerm, hp, ite_false, tsum_zero]
set_option maxHeartbeats 1100000 in
theorem primaryBlockCountFin_card_le (m : ℕ) {k l : ℕ} {I : Type} [Fintype I]
    (h : Matrix (Fin (k+l)) (Fin (k+l)) ℝ)
    (M : I → Matrix (Fin (k+l)) (Fin (k+l)) ℤ) {L : ℝ} (hi : Function.Injective M)
    (hf : ∀ i, frob (h * (M i).map Int.cast * h⁻¹) ≤ L) :
    let N := fun i => (M i).submatrix (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)) finSumFinEquiv
    (∀ i, (N i).toBlocks₂₁ = 0) →
    (∀ i, validPrimaryBlocks m (N i)) →
    (Fintype.card I : ℝ≥0∞) ≤ primaryBlockCountFin m k l L h := by
  let e : Fin k ⊕ Fin l ≃ Fin (k+l) := finSumFinEquiv
  intro N hz hc
  refine primaryBlockCount_card_le m (h.submatrix e e) N ?_ ?_ hz hc
  · intro i j hij
    apply hi
    ext a b
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    exact Matrix.ext_iff.mpr hij a b
  · intro i
    change frob (h.submatrix e e * ((M i).map Int.cast).submatrix e e * (h.submatrix e e)⁻¹) ≤ L
    rw [inv_submatrix_equiv, submatrix_mul_equiv, submatrix_mul_equiv, frob_submatrix_equiv]
    exact hf i
end Matrices
end
section -- FirstColumnsSpan
namespace Matrices
open Matrix Module Submodule
set_option maxHeartbeats 1100000 in
theorem first_columns_span {k l : ℕ} {G : Matrix (Fin (k+l)) (Fin (k+l)) ℝ}
    (hu : IsUnit G) (W : Submodule ℚ (Fin (k+l) → ℚ)) (hk : finrank ℚ W = k)
    (b : Basis (Fin (k+l)) ℤ ((euclideanIntegerLattice (k+l)).map
      ((matrixEuclideanEquiv hu).toLinearMap.restrictScalars ℤ)))
    (hb : ∀ j : Fin k, (b (j.castAdd l) : EuclideanSpace ℝ (Fin (k+l))) ∈
      (euclideanSpan W).map (matrixEuclideanEquiv hu).toLinearMap)
    (γ : GL (Fin (k+l)) ℤ)
    (hγ : ∀ i j, (b j : EuclideanSpace ℝ (Fin (k+l))) i =
      (G * (integralGLMap (k+l) γ).val) i j) :
    span ℚ (Set.range fun j : Fin k => fun i => (γ i (j.castAdd l) : ℚ)) = W := by
  let c (j : Fin (k+l)) := fun i => (γ i j : ℚ)
  apply Submodule.eq_of_le_of_finrank_le
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    change c (j.castAdd l) ∈ W
    obtain ⟨x,hx,hb'⟩ := hb j
    let y := (euclideanCoordinates (k+l)).symm (rationalToReal (k+l) (c (j.castAdd l)))
    have hy : euclideanCoordinates (k+l) y = (integralGLMap (k+l) γ).val.col (j.castAdd l) := by
      rw [show euclideanCoordinates (k+l) y = _ from
        (euclideanCoordinates (k+l)).apply_symm_apply (rationalToReal (k+l) (c (j.castAdd l)))]
      funext i
      change ((γ i (j.castAdd l) : ℚ) : ℝ) = (γ i (j.castAdd l) : ℝ)
      simp
    have he : x = y := by
      apply (matrixEuclideanEquiv hu).injective
      change (matrixEuclideanEquiv hu).toLinearMap x = _
      rw [hb']
      apply (euclideanCoordinates (k+l)).injective
      change euclideanCoordinates (k+l) (b (j.castAdd l)) = G *ᵥ euclideanCoordinates (k+l) y
      rw [hy]
      exact funext fun i => hγ i _
    apply (rationalToReal_mem_realSpan W).mp
    rw [he] at hx
    change euclideanCoordinates (k+l) y ∈ realSpan W at hx
    simpa only [y, ContinuousLinearEquiv.apply_symm_apply] using hx
  · let Q := GeneralLinearGroup.map (Int.castRingHom ℚ) γ
    have hv : LinearIndependent ℚ c := by
      apply (Matrix.mulVec_injective_iff (M := Q.val)).mp
      have hh : Function.LeftInverse ((Q⁻¹).val.mulVec) Q.val.mulVec := by
        intro x
        rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
      exact hh.injective
    have hh := finrank_span_eq_card (hv.comp (Fin.castAdd l) (Fin.castAdd_injective _ _))
    rw [Fintype.card_fin] at hh
    exact le_of_eq (hk.trans hh.symm)
end Matrices
end
section -- HeightLogBound
namespace Matrices
open Submodule Module Real
set_option maxHeartbeats 1100000 in
theorem height_log_le {m : ℕ} (W : Submodule ℚ (Fin m → ℚ)) {T K : ℝ} {a : ℕ}
    (hT : 0 < T) (hK : 0 < K) (hh : rationalHeight W ≤ K*T^a) :
    log (rationalHeight W) ≤ log K + a * log T := by
  have h := log_le_log (rationalHeight_pos W) hh
  rwa [log_mul hK.ne' (pow_pos hT _).ne', log_pow] at h
end Matrices
end
section -- LogAbsorption
namespace Matrices
open Real
set_option maxHeartbeats 1100000 in
theorem absorb_log_constant {a b T : ℝ} (ha : 0 ≤ a) (hT : 2 ≤ T) :
    a+b*log T ≤ (a/log 2+b)*log T := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hl : log 2 ≤ log T := log_le_log (by norm_num) hT
  have hc : a ≤ (a/log 2)*log T := by
    calc
      a = (a/log 2)*log 2 := (div_mul_cancel₀ _ h2.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (div_nonneg ha h2.le)
  nlinarith
set_option maxHeartbeats 1100000 in
theorem exists_log_budget (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, 2 ≤ T → a+b*log T ≤ B*log T := by
  refine ⟨a/log 2+b, add_nonneg (div_nonneg ha (log_nonneg (by norm_num))) hb, ?_⟩
  exact fun _ hT => absorb_log_constant ha hT
end Matrices
end
section -- UniformFrameLog
namespace Matrices
open Real Submodule
set_option maxHeartbeats 1100000 in
theorem uniform_frame_log (k l a : ℕ) {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {m : ℕ} (T : ℝ) (W : Submodule ℚ (Fin m → ℚ))
      (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
      2 ≤ T → rationalHeight W ≤ K * T^a →
      ‖e.toContinuousLinearMap‖ ≤ C → ‖e.symm.toContinuousLinearMap‖ ≤ C →
      (∀ {v w : Fin (k+1) → (euclideanSpan W).map e.toLinearMap}
         {u : Fin (k+1) → Fin (k+1) → ℝ}, ReducedFrame v w u → LinearIndependent ℝ v →
         span ℤ (Set.range v) = changedSection e W → ∀ i, |log ‖w i‖| ≤ B * log T) ∧
      (∀ {v w : Fin (l+1) → ((euclideanSpan W).map e.toLinearMap)ᗮ}
         {u : Fin (l+1) → Fin (l+1) → ℝ}, ReducedFrame v w u → LinearIndependent ℝ v →
         span ℤ (Set.range v) = changedProjectedLattice e W → ∀ i, |log ‖w i‖| ≤ B * log T) := by
  have hc := log_nonneg hC
  have hk := log_nonneg hK
  have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  obtain ⟨B₁, hb₁, h₁⟩ := exists_log_budget
    ((k+1 : ℝ) * log C + log K + (k+1 : ℝ) * (log C + k * log 2))
    a (by positivity) (by positivity)
  obtain ⟨B₂, _, h₂⟩ := exists_log_budget
    ((l+1 : ℝ) * log C + (l+1 : ℝ) * (log K + log C + l * log 2))
    ((l+1 : ℝ) * a) (by positivity) (by positivity)
  refine ⟨max B₁ B₂, hb₁.trans (le_max_left _ _), ?_⟩
  intro m T W e hT hW he hi
  have ht := log_nonneg (show 1 ≤ T by linarith)
  have hh := height_log_le W (by linarith : 0 < T) (zero_lt_one.trans_le hK) hW
  constructor
  · intro v w u h hv hs i
    refine (changed_section_log_window e W hC he hi h hv hs i).trans
      (le_trans ?_ ((h₁ T hT).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)))
    linarith only [hh]
  · intro v w u h hv hs i
    refine (changed_projected_log_window e W hC he hi h hv hs i).trans
      (le_trans ?_ ((h₂ T hT).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)))
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (l+1 : ℝ) by positivity)]
end Matrices
end
section -- BlockLiftSpan
namespace Matrices
open Submodule
set_option maxHeartbeats 1100000 in
theorem block_lift_span {E F ι κ : Type*} [AddCommGroup E] [AddCommGroup F]
    (p : E →ₗ[ℤ] F) {L : Submodule ℤ E} (v : ι → E) (w : κ → E)
    (hv : span ℤ (Set.range v) = L ⊓ LinearMap.ker p)
    (hw : ∀ i, w i ∈ L)
    (hp : span ℤ (Set.range (fun i => p (w i))) = L.map p) :
    span ℤ (Set.range v) ⊔ span ℤ (Set.range w) = L := by
  have hle : span ℤ (Set.range w) ≤ L := span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hw i)
  have he : (span ℤ (Set.range w)).map p = L.map p := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact hp
  refine le_antisymm (sup_le (by rw [hv]; exact inf_le_left) hle) ?_
  intro x hx
  have hpx : p x ∈ (span ℤ (Set.range w)).map p := by rw [he]; exact ⟨x,hx,rfl⟩
  obtain ⟨z,hz,hez⟩ := hpx
  have hdiff : x-z ∈ span ℤ (Set.range v) := by
    rw [hv]
    exact ⟨L.sub_mem hx (hle hz), LinearMap.mem_ker.mpr (by rw [map_sub, hez, sub_self])⟩
  exact Submodule.mem_sup.mpr ⟨x-z,hdiff,z,hz,sub_add_cancel _ _⟩
end Matrices
end
section -- ReducedLiftPair
namespace Matrices
open Submodule
variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Γ : Submodule ℤ E) (P : Submodule ℝ E)
    (v : ι → P)
set_option maxHeartbeats 1100000 in
theorem section_span_ker (hv : span ℤ (Set.range v) = Γ.comap (P.subtype.restrictScalars ℤ)) :
    span ℤ (Set.range (fun i => (v i : E))) =
      Γ ⊓ LinearMap.ker (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ) := by
  let f := P.subtype.restrictScalars ℤ
  change span ℤ (Set.range (f ∘ v)) = _
  rw [Set.range_comp, ← Submodule.map_span, hv]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨hy,?_⟩
    change Pᗮ.orthogonalProjectionOnto y.val = 0
    exact orthogonalProjectionOnto_orthogonal_apply_eq_zero y.property
  · rintro ⟨hx,hp⟩
    change Pᗮ.orthogonalProjectionOnto x = 0 at hp
    rw [orthogonalProjectionOnto_eq_zero_iff, orthogonal_orthogonal] at hp
    exact ⟨⟨x,hp⟩,hx,rfl⟩
variable [Fintype ι]
set_option maxHeartbeats 1100000 in
theorem reduced_section_lift (hv : span ℤ (Set.range v) = Γ.comap (P.subtype.restrictScalars ℤ))
    (hs : span ℝ (Set.range v) = ⊤) {w : Pᗮ}
    (hw : w ∈ Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)) :
    ∃ (z : E) (t : ι → ℝ), z ∈ Γ ∧ Pᗮ.orthogonalProjectionOnto z = w ∧
      (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧ P.orthogonalProjectionOnto z = ∑ i, t i • v i := by
  obtain ⟨x,hx,rfl⟩ := hw
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℝ).mp
    (show P.orthogonalProjectionOnto x ∈ span ℝ (Set.range v) by rw [hs]; trivial)
  let a := ∑ i, ⌊c i⌋ • v i
  have ha : (a : E) ∈ Γ := by
    change a ∈ Γ.comap (P.subtype.restrictScalars ℤ)
    rw [← hv]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span (Set.mem_range_self i))
  refine ⟨x - a.val,fun i => Int.fract (c i),Γ.sub_mem hx ha,?_,?_,?_⟩
  · rw [map_sub, orthogonalProjectionOnto_orthogonal_apply_eq_zero a.property,sub_zero]
    rfl
  · exact fun i => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  · rw [map_sub,orthogonalProjectionOnto_mem_subspace_eq_self]
    simp only [Int.fract,sub_smul,Finset.sum_sub_distrib,Int.cast_smul_eq_zsmul,hc,a]
set_option maxHeartbeats 1100000 in
theorem reduced_lift_pair (w : κ → Pᗮ)
    (hv : span ℤ (Set.range v) = Γ.comap (P.subtype.restrictScalars ℤ))
    (hs : span ℝ (Set.range v) = ⊤)
    (hw : span ℤ (Set.range w) = Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)) :
    ∃ (z : κ → E) (t : ι → κ → ℝ), (∀ j, z j ∈ Γ) ∧
      (∀ j, Pᗮ.orthogonalProjectionOnto (z j) = w j) ∧
      (∀ i j, t i j ∈ Set.Ico (0 : ℝ) 1) ∧
      (∀ j, P.orthogonalProjectionOnto (z j) = ∑ i, t i j • v i) ∧
      span ℤ (Set.range (fun i => (v i : E))) ⊔ span ℤ (Set.range z) = Γ := by
  choose z t hz hp ht he using fun j => reduced_section_lift Γ P v hv hs (w := w j)
    (by rw [← hw]; exact subset_span (Set.mem_range_self j))
  refine ⟨z,fun i j => t j i,hz,hp,fun i j => ht j i,he,?_⟩
  apply block_lift_span _ _ _ (section_span_ker Γ P v hv) hz
  change span ℤ (Set.range (fun j => Pᗮ.orthogonalProjectionOnto (z j))) = _
  simp only [hp, hw]
end Matrices
end
section -- BlockLiftIndependent
namespace Matrices
open Submodule Module
variable {E F ι κ : Type*} [AddCommGroup E] [AddCommGroup F] {v : ι → E} {w : κ → E}
set_option maxHeartbeats 1100000 in
theorem block_lift_independent {K : Type*} [CommRing K] [Module K E] [Module K F]
    (p : E →ₗ[K] F) (hv : LinearIndependent K v) (hz : ∀ i, p (v i) = 0)
    (hw : LinearIndependent K (p ∘ w)) : LinearIndependent K (Sum.elim v w) := by
  apply hv.sum_type (LinearIndependent.of_comp p hw)
  refine (Submodule.range_ker_disjoint hw).symm.mono_left (span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  exact LinearMap.mem_ker.mpr (hz i)
variable [Module ℝ E] [Module ℝ F] (p : E →ₗ[ℝ] F) {L : Submodule ℤ E}
    (hv : LinearIndependent ℝ v) (hw : LinearIndependent ℝ (p ∘ w))
    (hs : span ℤ (Set.range v) = L ⊓ LinearMap.ker (p.restrictScalars ℤ))
    (hm : ∀ i, w i ∈ L)
    (hp : span ℤ (Set.range (p ∘ w)) = L.map (p.restrictScalars ℤ))
set_option maxHeartbeats 1100000 in
include hs hm hp in
theorem block_lift_span_sum : span ℤ (Set.range (Sum.elim v w)) = L := by
  have he : Set.range (Sum.elim v w) = Set.range v ∪ Set.range w := by
    ext x
    constructor
    · rintro ⟨i | j,rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨j,rfl⟩
    · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
      · exact ⟨Sum.inl i,rfl⟩
      · exact ⟨Sum.inr j,rfl⟩
  rw [he, span_union]
  exact block_lift_span (p.restrictScalars ℤ) v w hs hm hp
set_option maxHeartbeats 1100000 in
noncomputable def blockLiftBasis : Basis (ι ⊕ κ) ℤ L := by
  have hz : ∀ i, p (v i) = 0 := by
    intro i
    have hi : v i ∈ span ℤ (Set.range v) := subset_span (Set.mem_range_self i)
    rw [hs] at hi
    exact hi.2
  exact frameIntBasis (block_lift_independent p hv hz hw) (block_lift_span_sum p hs hm hp)
set_option maxHeartbeats 1100000 in
@[simp] theorem blockLiftBasis_apply (i : ι ⊕ κ) :
    (blockLiftBasis p hv hw hs hm hp i : E) = Sum.elim v w i := by
  unfold blockLiftBasis
  exact frameIntBasis_apply _ _ _
end Matrices
end
section -- AdaptedTriangularForm
namespace Matrices
open Matrix Module Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Submodule ℝ E} {k l : ℕ}
set_option maxHeartbeats 1100000 in
theorem paired_orthonormal {a : Fin k → P} {b : Fin l → Pᗮ}
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) :
    Orthonormal ℝ (Sum.elim (fun i => (a i : E)) (fun j => (b j : E))) := by
  constructor
  · rintro (i|j)
    · exact ha.1 i
    · exact hb.1 j
  · rintro (i|i) (j|j) h
    · exact ha.2 (fun he => h (congrArg Sum.inl he))
    · exact inner_right_of_mem_orthogonal (a i).property (b j).property
    · exact inner_left_of_mem_orthogonal (a j).property (b i).property
    · exact hb.2 (fun he => h (congrArg Sum.inr he))
variable [FiniteDimensional ℝ E]
    {v w : Fin k → P} {u : Fin k → Fin k → ℝ}
    {v' w' : Fin l → Pᗮ} {u' : Fin l → Fin l → ℝ}
set_option maxHeartbeats 1100000 in
theorem adapted_triangular_form (h : ReducedFrame v w u) (h' : ReducedFrame v' w' u')
    (hk : finrank ℝ P = k) (hl : finrank ℝ Pᗮ = l)
    (z : Fin l → E) (t : Fin k → Fin l → ℝ)
    (hp : ∀ j, P.orthogonalProjectionOnto (z j) = ∑ i, t i j • v i)
    (hq : ∀ j, Pᗮ.orthogonalProjectionOnto (z j) = v' j) :
    ∃ b : OrthonormalBasis (Fin k ⊕ Fin l) ℝ E,
      b.toBasis.toMatrix (Sum.elim (fun i => (v i : E)) z) =
        fromBlocks (diagonal (fun i => ‖w i‖) * Matrix.of u)
          ((diagonal (fun i => ‖w i‖) * Matrix.of u) * Matrix.of t)
          0 (diagonal (fun i => ‖w' i‖) * Matrix.of u') := by
  let a := fun i => ‖w i‖⁻¹ • w i
  let a' := fun i => ‖w' i‖⁻¹ • w' i
  have ho := paired_orthonormal (a := a) (b := a') h.orthonormal_columns h'.orthonormal_columns
  have hd : Fintype.card (Fin k ⊕ Fin l) = finrank ℝ E := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← hk, ← hl,
      finrank_add_finrank_orthogonal]
  let b := OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank' hd).ge
  have h₁ (i) : b (Sum.inl i) = (a i : E) := by simp [b]
  have h₂ (i) : b (Sum.inr i) = (a' i : E) := by simp [b]
  refine ⟨b,?_⟩
  ext i j
  rw [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  cases i <;> cases j
  · rw [h₁, Sum.elim_inl, fromBlocks_apply₁₁, diagonal_mul, Matrix.of_apply, mul_comm]
    exact h.normalized_entry _ _
  · rw [h₁, Sum.elim_inr, ← P.inner_orthogonalProjectionOnto_eq_of_mem_left, hp,
      inner_sum, fromBlocks_apply₁₂, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro m _
    rw [real_inner_smul_right, diagonal_mul, Matrix.of_apply, Matrix.of_apply]
    unfold a
    rw [h.normalized_entry, mul_comm, mul_comm (u _ _)]
  · rw [h₂, Sum.elim_inl, fromBlocks_apply₂₁, Matrix.zero_apply]
    exact inner_left_of_mem_orthogonal (v _).property (a' _).property
  · rw [h₂, Sum.elim_inr, ← Pᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left, hq,
      fromBlocks_apply₂₂, diagonal_mul, Matrix.of_apply, mul_comm]
    exact h'.normalized_entry _ _
end Matrices
end
section -- AdaptedLatticeBasis
namespace Matrices
open Module Submodule Matrix
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Γ : Submodule ℤ E) (P : Submodule ℝ E)
set_option maxHeartbeats 1100000 in
structure AdaptedLatticeBasis (k l : ℕ) where
  v : Fin k → P
  w : Fin k → P
  u : Fin k → Fin k → ℝ
  v' : Fin l → Pᗮ
  w' : Fin l → Pᗮ
  u' : Fin l → Fin l → ℝ
  reduced : ReducedFrame v w u
  independent : LinearIndependent ℝ v
  section_span : span ℤ (Set.range v) = Γ.comap (P.subtype.restrictScalars ℤ)
  reduced' : ReducedFrame v' w' u'
  independent' : LinearIndependent ℝ v'
  projected_span : span ℤ (Set.range v') =
    Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)
  X : Matrix (Fin k) (Fin l) ℝ
  cube : ∀ i j, X i j ∈ Set.Ico (0 : ℝ) 1
  basis : Basis (Fin k ⊕ Fin l) ℤ Γ
  coords : OrthonormalBasis (Fin k ⊕ Fin l) ℝ E
  first : ∀ i, (basis (Sum.inl i) : E) = (v i : E)
  second : ∀ j, Pᗮ.orthogonalProjectionOnto (basis (Sum.inr j) : E) = v' j
  matrix : coords.toBasis.toMatrix (fun i => (basis i : E)) =
    fromBlocks (diagonal (fun i => ‖w i‖) * Matrix.of u)
      ((diagonal (fun i => ‖w i‖) * Matrix.of u) * X)
      0 (diagonal (fun i => ‖w' i‖) * Matrix.of u')
set_option maxHeartbeats 1100000 in
theorem exists_adapted_lattice_basis {k l : ℕ}
    [DiscreteTopology (Γ.comap (P.subtype.restrictScalars ℤ))]
    [DiscreteTopology (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ))]
    (hs : span ℝ ((Γ.comap (P.subtype.restrictScalars ℤ)) : Set P) = ⊤)
    (ht : span ℝ (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ) : Set Pᗮ) = ⊤)
    (hk : finrank ℝ P = k) (hl : finrank ℝ Pᗮ = l) :
    Nonempty (AdaptedLatticeBasis Γ P k l) := by
  obtain ⟨v,w,u,h,hv,hL⟩ := exists_reduced_frame _ hs hk
  obtain ⟨v',w',u',h',hv',hL'⟩ := exists_reduced_frame _ ht hl
  have hr := hv.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin _).trans hk.symm)
  obtain ⟨z,t,hz,hq,ht',hp,_⟩ := reduced_lift_pair Γ P v v' hL hr hL'
  let p := Pᗮ.orthogonalProjectionOnto.toLinearMap
  have he : p ∘ z = v' := funext hq
  have hi : LinearIndependent ℝ (p ∘ z) := he.symm ▸ hv'
  have hg : span ℤ (Set.range (p ∘ z)) = Γ.map (p.restrictScalars ℤ) := by
    rw [he]; exact hL'
  let b := blockLiftBasis p (hv.map' P.subtype P.ker_subtype) hi
    (section_span_ker Γ P v hL) hz hg
  have hb : (fun i => (b i : E)) = Sum.elim (fun i => (v i : E)) z :=
    funext (blockLiftBasis_apply _ _ _ _ _ _)
  obtain ⟨a,ha⟩ := adapted_triangular_form h h' hk hl z t hp hq
  refine ⟨⟨v,w,u,v',w',u',h,hv,hL,h',hv',hL',Matrix.of t,ht',b,a,?_,?_,?_⟩⟩
  · intro i
    exact congrFun hb (Sum.inl i)
  · intro j
    exact (congrArg Pᗮ.orthogonalProjectionOnto (congrFun hb (Sum.inr j))).trans (hq j)
  · rw [hb]
    exact ha
end Matrices
end
section -- ChangedAdaptedBasis
namespace Matrices
open Submodule Module
set_option maxHeartbeats 1100000 in
theorem exists_changed_adapted_basis {n k l : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (W : Submodule ℚ (Fin n → ℚ)) (hk : finrank ℚ W = k) (hl : n-k = l) :
    Nonempty (AdaptedLatticeBasis
      ((euclideanIntegerLattice n).map (e.toLinearMap.restrictScalars ℤ))
      ((euclideanSpan W).map e.toLinearMap) k l) := by
  let Γ := (euclideanIntegerLattice n).map (e.toLinearMap.restrictScalars ℤ)
  let P := (euclideanSpan W).map e.toLinearMap
  have hs : Γ.comap (P.subtype.restrictScalars ℤ) = changedSection e W :=
    (changedSection_eq e W).symm
  have hq : Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ) =
      changedProjectedLattice e W := rfl
  have : DiscreteTopology (Γ.comap (P.subtype.restrictScalars ℤ)) :=
    hs.symm ▸ (inferInstance : DiscreteTopology (changedSection e W))
  have : DiscreteTopology (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)) :=
    hq.symm ▸ (inferInstance : DiscreteTopology (changedProjectedLattice e W))
  apply exists_adapted_lattice_basis Γ P
  · rw [hs]; exact changedSection_span e W
  · rw [hq]; exact changedProjectedLattice_span e W
  · exact (changedSection_finrank e W).trans hk
  · exact (changedProjected_finrank e W).trans (by rw [hk]; exact hl)
end Matrices
end
section -- TwoBlockQR
namespace Matrices
open Matrix
set_option maxHeartbeats 1100000 in
theorem qrUpper_twoBlock {k l : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin k) (Fin l) ℝ) (S : Matrix (Fin l) (Fin l) ℝ)
    (hR : R.IsUpperTriangular) (hS : S.IsUpperTriangular)
    (hp : ∀ i, 0 < R i i) (hq : ∀ i, 0 < S i i) :
    qrUpper (twoBlockFin R X S) = twoBlockFin R X S :=
  qrUpper_eq (twoBlockFin_upper R X S hR hS) (twoBlockFin_diag_pos R X S hp hq)
set_option maxHeartbeats 1100000 in
theorem qrUpper_orthogonal_twoBlock {k l : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin k) (Fin l) ℝ) (S : Matrix (Fin l) (Fin l) ℝ)
    {Q : Matrix (Fin (k+l)) (Fin (k+l)) ℝ} (hQ : Qᵀ*Q=1)
    (hR : R.IsUpperTriangular) (hS : S.IsUpperTriangular)
    (hp : ∀ i, 0 < R i i) (hq : ∀ i, 0 < S i i) :
    qrUpper (Q * twoBlockFin R X S) = twoBlockFin R X S := by
  rw [qrUpper_left_orthogonal _ hQ, qrUpper_twoBlock R X S hR hS hp hq]
end Matrices
end
section -- AdaptedQRRepresentative
namespace Matrices
open Matrix Module Real
noncomputable section
variable {k l m : ℕ}
section Frame
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v w : Fin m → E} {u : Fin m → Fin m → ℝ} (h : ReducedFrame v w u)
include h
set_option maxHeartbeats 1100000 in
theorem ReducedFrame.frameR_upper : (frameR w u).IsUpperTriangular := by
  intro i j hij
  simp [frameR, diagonal_mul, h.lower i j hij]
set_option maxHeartbeats 1100000 in
theorem ReducedFrame.frameR_diag (i : Fin m) : frameR w u i i = ‖w i‖ := by
  simp [frameR, diagonal_mul, h.diag]
set_option maxHeartbeats 1100000 in
theorem ReducedFrame.frameR_pos (i : Fin m) : 0 < frameR w u i i := by
  rw [h.frameR_diag]
  exact norm_pos_iff.mpr (h.nz i)
set_option maxHeartbeats 1100000 in
theorem ReducedFrame.frameR_shape : reducedBlockShape (frameR w u) := by
  constructor
  · intro i j hij
    rw [h.frameR_diag]
    simpa [frameR, diagonal_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr (h.nz i))]
      using h.upper i j hij
  · intro i j hij
    rw [h.frameR_diag,h.frameR_diag]
    exact h.gap i j hij.symm
end Frame
variable {Γ : Submodule ℤ (EuclideanSpace ℝ (Fin (k+l)))}
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin (k+l)))}
    (b : AdaptedLatticeBasis Γ P k l)
set_option maxHeartbeats 1100000 in
def AdaptedLatticeBasis.finBasis : Basis (Fin (k+l)) ℤ Γ :=
  b.basis.reindex finSumFinEquiv
set_option maxHeartbeats 1100000 in
theorem AdaptedLatticeBasis.matrix_factorization
    (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ)
    (hA : ∀ i j, (b.finBasis j : EuclideanSpace ℝ (Fin (k+l))) i = A i j) :
    ∃ Q : Matrix (Fin (k+l)) (Fin (k+l)) ℝ, Qᵀ * Q = 1 ∧
      A = Q * twoBlockFin (frameR b.w b.u) (frameR b.w b.u * b.X) (frameR b.w' b.u') := by
  let d := EuclideanSpace.basisFun (Fin (k+l)) ℝ
  let e := b.coords.reindex (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l))
  let cols := fun j => (b.finBasis j : EuclideanSpace ℝ (Fin (k+l)))
  have ht : e.toBasis.toMatrix cols =
      twoBlockFin (frameR b.w b.u) (frameR b.w b.u * b.X) (frameR b.w' b.u') := by
    unfold twoBlockFin frameR
    rw [← b.matrix]
    ext i j
    simp [e, cols, finBasis, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  refine ⟨d.toBasis.toMatrix e.toBasis,
    (mem_orthogonalGroup_iff' _ ℝ).mp (d.toMatrix_orthonormalBasis_mem_orthogonal e), ?_⟩
  rw [← ht, Basis.toMatrix_mul_toMatrix]
  ext i j
  rw [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  exact (hA i j).symm
set_option maxHeartbeats 1100000 in
theorem AdaptedLatticeBasis.qrUpper_mem
    (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ)
    (hA : ∀ i j, (b.finBasis j : EuclideanSpace ℝ (Fin (k+l))) i = A i j)
    {L D : ℝ} (hw : ∀ i, |log ‖b.w i‖| ≤ L) (hw' : ∀ i, |log ‖b.w' i‖| ≤ L)
    (hd : |log (|A.det|)| ≤ D) :
    qrUpper A ∈ twoBlockReductionDomain k l L D := by
  let R := frameR b.w b.u
  let S := frameR b.w' b.u'
  let H := twoBlockFin R (R*b.X) S
  obtain ⟨Q,hQ,h⟩ := b.matrix_factorization A hA
  have he : qrUpper A = H := by
    rw [h]
    exact qrUpper_orthogonal_twoBlock R _ S hQ b.reduced.frameR_upper b.reduced'.frameR_upper
      b.reduced.frameR_pos b.reduced'.frameR_pos
  have hr : twoBlockR k l H = R := by ext; simp [twoBlockR,H,twoBlockFin]
  have hs : twoBlockS k l H = S := by ext; simp [twoBlockS,H,twoBlockFin]
  have hy : twoBlockY k l H = R*b.X := by ext; simp [twoBlockY,H,twoBlockFin]
  rw [he]
  refine ⟨twoBlockFin_upper R _ S b.reduced.frameR_upper b.reduced'.frameR_upper,
    twoBlockFin_diag_pos R _ S b.reduced.frameR_pos b.reduced'.frameR_pos,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr]; exact b.reduced.frameR_shape
  · rw [hs]; exact b.reduced'.frameR_shape
  · have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr b.reduced.frameR_det_pos.ne'
    rw [twoBlockX,hr,hy,nonsing_inv_mul_cancel_left _ _ hu]
    exact b.cube
  · intro i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    rcases j with j|j
    · simpa [H,twoBlockFin,R,b.reduced.frameR_diag] using hw j
    · simpa [H,twoBlockFin,S,b.reduced'.frameR_diag] using hw' j
  · have hq : |Q.det| = 1 := by
      have hh := congrArg Matrix.det hQ
      rw [det_mul, det_transpose, det_one, ← sq] at hh
      rcases sq_eq_one_iff.mp hh with h₁|h₁ <;> simp [h₁]
    change A = Q * H at h
    rw [h,det_mul,abs_mul,hq,one_mul,log_abs] at hd
    exact hd
open scoped Matrix.Norms.Elementwise
open Submodule
set_option maxHeartbeats 1100000 in
theorem adapted_qr_representative (k l : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ {T : ℝ}
      {G : Matrix (Fin ((k+1)+(l+1))) (Fin ((k+1)+(l+1))) ℝ}
      (W : Submodule ℚ (Fin ((k+1)+(l+1)) → ℚ)), finrank ℚ W = k+1 →
      2 ≤ T → rationalHeight W ≤ K*T^((k+1)*(l+1)) →
      IsUnit G → ‖G‖ < 2 → ‖G⁻¹‖ < 2 →
      ∃ γ : GL (Fin ((k+1)+(l+1))) ℤ,
        qrUpper (G * (integralGLMap _ γ).val) ∈
          twoBlockReductionDomain (k+1) (l+1) (B*log T) D ∧
        span ℚ (Set.range fun j : Fin (k+1) => fun i => (γ i (j.castAdd (l+1)) : ℚ)) = W := by
  let n := (k+1)+(l+1)
  let C := max 1 (2 * n : ℝ)
  have hC : 1 ≤ C := le_max_left _ _
  obtain ⟨B,hB,hlog⟩ := uniform_frame_log k l ((k+1)*(l+1)) hC hK
  refine ⟨B, n * log C, hB, mul_nonneg (Nat.cast_nonneg _) (log_nonneg hC), ?_⟩
  intro T G W hk hT hW hu h hi
  let e := matrixEuclideanEquiv hu
  obtain ⟨b⟩ := exists_changed_adapted_basis e W hk (show (k+1)+(l+1)-(k+1) = l+1 by omega)
  obtain ⟨γ,hγ⟩ := matrix_euclidean_basis_gl hu b.finBasis
  obtain ⟨he,hei⟩ := matrixEuclideanEquiv_norms hu h hi
  obtain ⟨hs,hp⟩ := hlog T W e hT hW (he.trans (le_max_right _ _)) (hei.trans (le_max_right _ _))
  refine ⟨γ,b.qrUpper_mem _ hγ ?_ ?_ (averaging_translate_log_det_bound hu h hi γ), ?_⟩
  · exact hs b.reduced b.independent (b.section_span.trans (changedSection_eq e W).symm)
  · exact hp b.reduced' b.independent' b.projected_span
  · refine first_columns_span hu W hk b.finBasis ?_ γ hγ
    intro j
    have hh : b.finBasis (j.castAdd (l+1)) = b.basis (.inl j) := by
      change b.finBasis ((finSumFinEquiv : Fin (k+1) ⊕ Fin (l+1) ≃ Fin ((k+1)+(l+1))) (.inl j)) = _
      simp [AdaptedLatticeBasis.finBasis]
    rw [hh, b.first]
    exact (b.v j).property
end
end Matrices
end
section -- DefectEstimate
namespace Matrices
open Finset Real
set_option maxHeartbeats 1100000 in
theorem defect_estimate (n m : ℕ) (b : Body) {T C : ℝ} (hT : 2 ≤ T) (hC : 0 ≤ C)
    (bounds : ∀ k ∈ Icc 2 (n+1-2),
      (splitDegreeCount (n+1) k (n+1-k) b (2*T) : ℝ) ≤
        C * (2*T)^((n+1)^2 - k*(n+1-k)) * log (2*T)) :
    (defectCount n m b T : ℝ) ≤
      (4 * ((Icc 2 (n+1-2)).card : ℝ) * C * 2^((n+1)^2 - 2*(n+1-2))) *
        T^((n+1)^2+3-2*(n+1)) * log T := by
  let d := (n+1)^2 - 2*(n+1-2)
  have ht : 1 ≤ T := by linarith
  have ht' : 1 ≤ 2*T := by linarith
  have hf : T ≤ 2*(⌊T⌋.toNat : ℝ) := by
    have h : (⌊T⌋ : ℝ) ≤ (⌊T⌋.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat _
    linarith [Int.lt_floor_add_one T]
  have hl : log (2*T) ≤ 2 * log T := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hT]
  have he : d = ((n+1)^2+3-2*(n+1))+1 ∨ n = 0 := by
    unfold d
    have : 2*(n+1) ≤ (n+1)^2+1 := by nlinarith
    omega
  have aux : (defectCount n m b T : ℝ) * (⌊T⌋.toNat : ℝ) ≤
      ((Icc 2 (n+1-2)).card : ℝ) * (C * (2*T)^d * (2 * log T)) := by
    have H := Nat.cast_le (α := ℝ) |>.mpr (defect_le_sum n m b T)
    rw [Nat.cast_mul, Nat.cast_sum] at H
    refine H.trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro k hk
    refine (bounds k hk).trans ?_
    have hlog := Real.log_nonneg ht'
    have hpow : (n+1)^2-k*(n+1-k) ≤ d := Nat.sub_le_sub_left (split_product_lower hk) _
    gcongr
  apply le_of_mul_le_mul_right _ (show 0 < T by linarith)
  calc
    _ ≤ (defectCount n m b T : ℝ) * (2*(⌊T⌋.toNat : ℝ)) := by gcongr
    _ = 2 * ((defectCount n m b T : ℝ) * (⌊T⌋.toNat : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left aux (by norm_num)
    _ = _ := by
      rcases he with he | rfl
      · rw [mul_pow, he]
        unfold d at he
        rw [he, pow_succ, pow_succ]
        ring
      · simp
end Matrices
end
section -- PatternUpper
namespace Matrices
open Filter Real
set_option maxHeartbeats 1100000 in
def PatternUpper (n : ℕ) (b : Body) : Prop :=
  ∀ {r : ℕ}, 2 ≤ r → ∀ k : Fin r → ℕ, (∀ i, 1 ≤ k i) → (∑ i, k i) = n →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      (patternCount n k b T false : ℝ) ≤ C * T^(n^2-crossDegree k) * (log T)^(r-1)
set_option maxHeartbeats 1100000 in
theorem PatternUpper.split {n : ℕ} {b : Body} (h : PatternUpper n b)
    {k : ℕ} (hk : k ∈ Finset.Icc 2 (n-2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      (splitDegreeCount n k (n-k) b T : ℝ) ≤ C * T^(n^2-k*(n-k)) * log T := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
  have hp : ∀ i, 1 ≤ ![k,n-k] i := by
    intro i
    fin_cases i <;> simp <;> omega
  have hs : (∑ i, ![k,n-k] i) = n := by simp [Fin.sum_univ_two]; omega
  simpa only [patternCount_two, crossDegree_two, show 2-1 = (1:ℕ) by decide, pow_one]
    using h (r := 2) le_rfl _ hp hs
end Matrices
end
section -- Exponent
namespace Matrices
variable {k l n : ℕ}
set_option maxHeartbeats 1100000 in
theorem split_product_gt (hk : 2 < k) (hkl : k ≤ l) (hn : n = k + l) :
    2 * (n - 2) < k * l := by
  have hp := Nat.mul_le_mul_right (l - 2) hk
  rw [Nat.mul_sub, Nat.mul_sub, Nat.succ_mul, Nat.succ_mul] at hp
  have h₁ := Nat.mul_le_mul_left k (le_trans hk hkl)
  have h₂ := Nat.mul_le_mul_left 2 (le_trans hk hkl)
  omega
set_option maxHeartbeats 1100000 in
theorem cyclic_exponent_le (hk : 2 ≤ k) (hkl : k ≤ l) (hn : n = k + l) :
    n^2 - k*l - l + k*(k-1)/2 ≤ n^2 + 3 - 2*n := by
  have h₀ : k*k + 6 ≥ 5*k := by
    by_cases h : k = 2
    · subst k; decide
    have h₃ : 3 ≤ k := by omega
    nlinarith
  have h₁ : k*k + l ≤ k*l + k := by nlinarith
  have h₂ : k*l + l ≤ n^2 := by rw [hn]; nlinarith
  rw [Nat.mul_sub, Nat.mul_one]
  omega
end Matrices
end
section -- Reduction
namespace Matrices
open Polynomial
variable {n : ℕ} {b : Body} {T : ℝ} {A : Mat (n+1)}
set_option maxHeartbeats 1100000 in
def CyclicPower (m : ℕ) (A : Mat (n+1)) : Prop :=
  ∃ f : ℚ[X], f.Monic ∧ Irreducible f ∧ 2 ≤ f.natDegree ∧
    A.charpoly = f^m ∧ minpoly ℚ A = f^m
set_option maxHeartbeats 1100000 in
theorem reduction_without_root (ha : InRegion b T A) (hr : ¬ Irreducible A.charpoly)
    (hno : ¬ ∃ z : ℤ, A.charpoly.IsRoot (z : ℚ)) :
    CoprimeSplit A.charpoly ∨ ∃ m ∈ Finset.Icc 2 ((n+1)/2),
      PrimaryDefect m A ∨ CyclicPower m A := by
  have hn : A.charpoly.natDegree = n+1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hu : ¬IsUnit A.charpoly := by
    intro h
    have := natDegree_eq_zero_of_isUnit h
    omega
  obtain ⟨f,hf,hi,hd⟩ := exists_monic_irreducible_factor A.charpoly hu
  have hk := ha.two_le_natDegree_of_dvd hno hi.not_isUnit hd
  obtain ⟨m,g,hm,he,hc,hg⟩ := extractPower hi A.charpoly_monic.ne_zero hd
  have mg := (hf.pow m).of_mul_monic_left (show (f^m*g).Monic from he ▸ A.charpoly_monic)
  by_cases ug : IsUnit g
  · right
    rw [mg.natDegree_eq_zero.mp (natDegree_eq_zero_of_isUnit ug), mul_one] at he
    have ne : m ≠ 1 := by
      rintro rfl
      rw [pow_one] at he
      exact hr (he.symm ▸ hi)
    rw [he, natDegree_pow] at hn
    have bound := Nat.mul_le_mul_left m hk
    refine ⟨m,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    rcases primary_cases hf hi he with h|⟨s,hs,h⟩
    · exact Or.inr ⟨f,hf,hi,hk,he,h⟩
    · exact Or.inl ⟨f,s,hf,hi,hk,he,hs,h⟩
  · left
    refine ⟨f^m,g,hf.pow m,mg,hc.pow_left,?_,ha.two_le_natDegree_of_dvd hno ug ?_,he⟩
    · rw [natDegree_pow]
      exact hk.trans (Nat.le_mul_of_pos_left _ hm)
    · rw [he]; exact dvd_mul_left _ _
end Matrices
end
section -- EigenSubset
namespace Matrices
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem eigenFamily_subset_reducible (hn : 2 ≤ n) (b : Body) (T : ℝ) :
    family b T (fun A : Mat n => ∃ z : ℤ, A.charpoly.IsRoot (z : ℚ)) ⊆
      family b T (fun A : Mat n => ¬ Irreducible A.charpoly) := by
  intro A h
  obtain ⟨hA, z, hz⟩ := mem_family.mp h
  refine mem_family.mpr ⟨hA, fun hi => ?_⟩
  have hd : A.charpoly.natDegree ≠ 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    omega
  exact hi.not_isRoot_of_natDegree_ne_one hd hz
set_option maxHeartbeats 1100000 in
theorem eigenvalueCount_le_reducibleCount (hn : 2 ≤ n) (b : Body) (T : ℝ) :
    eigenvalueCount n b T ≤ reducibleCount n b T :=
  Finset.card_le_card (eigenFamily_subset_reducible hn b T)
set_option maxHeartbeats 1100000 in
theorem card_reducible_without_integer_root (hn : 2 ≤ n) (b : Body) (T : ℝ) :
    (family b T (fun A : Mat n => ¬ Irreducible A.charpoly ∧
      ¬ ∃ z : ℤ, A.charpoly.IsRoot (z : ℚ))).card =
    reducibleCount n b T - eigenvalueCount n b T := by
  classical
  refine Eq.trans ?_ (Finset.card_sdiff_of_subset (eigenFamily_subset_reducible hn b T))
  congr 1
  ext A
  simp only [Finset.mem_sdiff, mem_family]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun h' => h.2.2 h'.2⟩,
    fun h => ⟨h.1.1, h.1.2, fun h' => h.2 ⟨h.1.1, h'⟩⟩⟩
end Matrices
end
section -- Remainder
namespace Matrices
open Finset
noncomputable section
set_option maxHeartbeats 1100000 in
def cyclicCount (n m : ℕ) (b : Body) (T : ℝ) :=
  (family b T (fun A : Mat (n+1) => CyclicPower m A)).card
set_option maxHeartbeats 1100000 in
theorem remainder_le (n : ℕ) (hn : 2 ≤ n+1) (b : Body) (T : ℝ) :
    reducibleCount (n+1) b T - eigenvalueCount (n+1) b T ≤
      splitCount (n+1) b T +
      ∑ m ∈ Icc 2 ((n+1)/2), (defectCount n m b T + cyclicCount n m b T) := by
  classical
  rw [← card_reducible_without_integer_root hn]
  let S := family b T (fun A : Mat (n+1) => CoprimeSplit A.charpoly)
  let U := fun m => family b T (fun A : Mat (n+1) => PrimaryDefect m A) ∪
    family b T (fun A : Mat (n+1) => CyclicPower m A)
  let I := Icc 2 ((n+1)/2)
  refine le_trans (b := (S ∪ I.biUnion U).card) (card_le_card ?_) ?_
  · intro A h
    obtain ⟨ha,hr,hno⟩ := mem_family.mp h
    apply mem_union.mpr
    rcases reduction_without_root ha hr hno with h|⟨m,hm,h⟩
    · exact Or.inl (mem_family.mpr ⟨ha,h⟩)
    · refine Or.inr (mem_biUnion.mpr ⟨m,hm,mem_union.mpr ?_⟩)
      exact h.imp (fun e => mem_family.mpr ⟨ha,e⟩) (fun e => mem_family.mpr ⟨ha,e⟩)
  · refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_union_le _ _)
end
end Matrices
end
section -- QuadraticUpper
namespace Matrices
open Polynomial Finset
set_option maxHeartbeats 1100000 in
theorem smaller_split {n : ℕ} {A : Mat n} (h : CoprimeSplit A.charpoly) :
    ∃ k ∈ Icc 2 (n/2), HasSplit k (n-k) A.charpoly := by
  obtain ⟨u,v,hu,hv,hc,ku,kv,eq⟩ := h
  have hn := Matrix.charpoly_natDegree_eq_dim A
  rw [eq,natDegree_mul hu.ne_zero hv.ne_zero,Fintype.card_fin] at hn
  rcases le_total u.natDegree v.natDegree with h|h
  · exact ⟨u.natDegree,mem_Icc.mpr ⟨ku,by omega⟩,u,v,hu,hv,hc,rfl,by omega,eq⟩
  · exact ⟨v.natDegree,mem_Icc.mpr ⟨kv,by omega⟩,v,u,hv,hu,hc.symm,rfl,by omega,
      eq.trans (mul_comm _ _)⟩
set_option maxHeartbeats 1100000 in
theorem split_le_quadratic (n : ℕ) (b : Body) (T : ℝ) :
    splitCount n b T ≤ patternCount n ![2,n-2] b T false +
      ∑ k ∈ Icc 3 (n/2), splitDegreeCount n k (n-k) b T := by
  classical
  rw [patternCount_two]
  let S := fun k => family b T (fun A : Mat n => HasSplit k (n-k) A.charpoly)
  refine le_trans (b := (S 2 ∪ (Icc 3 (n/2)).biUnion S).card) (card_le_card ?_) ?_
  · intro A h
    obtain ⟨ha,hc⟩ := mem_family.mp h
    obtain ⟨k,hk,hp⟩ := smaller_split hc
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    apply mem_union.mpr
    by_cases he : k = 2
    · subst k
      exact Or.inl (mem_family.mpr ⟨ha,hp⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨by omega,h2⟩,mem_family.mpr ⟨ha,hp⟩⟩)
  · exact (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
set_option maxHeartbeats 1100000 in
theorem quadratic_upper (n : ℕ) (hn : 2 ≤ n+1) (b : Body) (T : ℝ) :
    reducibleCount (n+1) b T - eigenvalueCount (n+1) b T ≤
    patternCount (n+1) ![2,n+1-2] b T false +
    (∑ k ∈ Icc 3 ((n+1)/2), splitDegreeCount (n+1) k (n+1-k) b T) +
    ∑ m ∈ Icc 2 ((n+1)/2), (defectCount n m b T + cyclicCount n m b T) :=
  (remainder_le n hn b T).trans (Nat.add_le_add_right (split_le_quadratic _ _ _) _)
end Matrices
end
section -- RationalFactorIntegral
namespace Matrices
open Polynomial
set_option maxHeartbeats 1100000 in
theorem rational_factor_integral {p : ℤ[X]} (hp : p.Monic) {f : ℚ[X]} (hm : f.Monic)
    (hf : f ∣ p.map (Int.castRingHom ℚ)) :
    ∃ F : ℤ[X], F.Monic ∧ F ∣ p ∧ F.map (Int.castRingHom ℚ) = f ∧ F.natDegree = f.natDegree := by
  obtain ⟨F, he⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hp (g := f) hf
  rw [hm.leadingCoeff, C_1, mul_one] at he
  change F.map (Int.castRingHom ℚ) = f at he
  have hi : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hF : F.Monic := monic_of_injective hi (he.symm ▸ hm)
  refine ⟨F, hF, ?_, he, ?_⟩
  · rw [← map_dvd_map (Int.castRingHom ℚ) hi hF, he]
    exact hf
  · rw [← he, hF.natDegree_map]
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {f g : ℚ[X]}
set_option maxHeartbeats 1100000 in
theorem rational_charpoly_factor_integral (hm : f.Monic)
    (hf : f ∣ (A.map (Int.castRingHom ℚ)).charpoly) :
    ∃ F : ℤ[X], F.Monic ∧ F ∣ A.charpoly ∧ F.map (Int.castRingHom ℚ) = f ∧
      F.natDegree = f.natDegree := by
  rw [Matrix.charpoly_map] at hf
  exact rational_factor_integral A.charpoly_monic hm hf
end Matrices
end
section -- ImageHeight
namespace Matrices
open Module Submodule
variable {n : ℕ} {ι : Type*} {R : ℝ}
set_option maxHeartbeats 1100000 in
theorem rationalHeight_le_of_generators (z : ι → Fin n → ℤ)
    (hR : ∀ i, ‖euclideanIntVector (z i)‖ ≤ R) :
    let P := span ℚ (Set.range (castRatVec (Fin n) ∘ z))
    rationalHeight P ≤ R ^ finrank ℚ P := by
  obtain ⟨f,hm,hs,hi⟩ :=
    exists_fun_fin_finrank_span_eq ℚ (Set.range (castRatVec (Fin n) ∘ z))
  choose j hj using hm
  have he : castRatVec (Fin n) ∘ (z ∘ j) = f := funext hj
  rw [← he] at hs hi
  exact rationalHeight_le_pow _ hi hs (fun i => hR (j i))
set_option maxHeartbeats 1100000 in
theorem euclideanIntVector_norm_le (z : Fin n → ℤ) (hR : 0 ≤ R) (hz : ∀ i, |(z i : ℝ)| ≤ R) :
    ‖euclideanIntVector z‖ ≤ Real.sqrt n * R := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have he (i : Fin n) : euclideanIntVector z i = (z i : ℝ) := castRealVec_apply z i
  calc
    _ ≤ ∑ _ : Fin n, R ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [he, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hz i) 2
    _ = _ := by simp
set_option maxHeartbeats 1100000 in
theorem image_height_le [Fintype ι] [DecidableEq ι] (C : Matrix (Fin n) ι ℤ)
    (hR : 0 ≤ R) (hC : ∀ i j, |(C i j : ℝ)| ≤ R) :
    let P := LinearMap.range (C.map (Int.cast : ℤ → ℚ)).toLin'
    rationalHeight P ≤ (Real.sqrt n * R) ^ finrank ℚ P := by
  dsimp only
  rw [Matrix.range_toLin']
  exact rationalHeight_le_of_generators C.col
    (fun j => euclideanIntVector_norm_le (C.col j) hR (fun i => hC i j))
end Matrices
end
section -- PolynomialMatrixBound
namespace Matrices
open Polynomial Finset
variable {n d : ℕ} {T C : ℝ} {A : Matrix (Fin n) (Fin n) ℤ}
set_option maxHeartbeats 1100000 in
theorem matrix_power_entry_bound (hT : 0 ≤ T) (hA : ∀ i j, |(A i j : ℝ)| ≤ T)
    (k : ℕ) (i j : Fin n) : |((A ^ k) i j : ℝ)| ≤ (n : ℝ) ^ k * T ^ k := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Int.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin n, ((n : ℝ) ^ k * T ^ k) * T := by
        apply Finset.sum_le_sum
        intro a _
        rw [Int.cast_mul, abs_mul]
        exact mul_le_mul (ih i a) (hA a j) (abs_nonneg _) (by positivity)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, pow_succ, pow_succ]
        ring
set_option maxHeartbeats 1100000 in
theorem polynomial_matrix_entry_bound (hT : 0 ≤ T) (hA : ∀ i j, |(A i j : ℝ)| ≤ T)
    {f : ℤ[X]} (hd : f.natDegree ≤ d)
    (hf : ∀ k ≤ d, |(f.coeff k : ℝ)| ≤ C * T ^ (d - k)) (i j : Fin n) :
    |((aeval A f) i j : ℝ)| ≤ ((d : ℝ) + 1) * C * (max 1 (n : ℝ)) ^ d * T ^ d := by
  have hc : 0 ≤ C := by simpa using (abs_nonneg _).trans (hf d le_rfl)
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hd) A, Matrix.sum_apply, Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let N := max 1 (n : ℝ)
  have hn : 1 ≤ N := le_max_left _ _
  calc
    _ ≤ ∑ _ ∈ Finset.range (d + 1), C * N ^ d * T ^ d := by
      apply Finset.sum_le_sum
      intro k hk
      have hkd := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul]
      have hnk : (n : ℝ) ^ k ≤ N ^ d :=
        (pow_le_pow_left₀ (Nat.cast_nonneg n) (le_max_right 1 _) k).trans
          (pow_le_pow_right₀ hn hkd)
      refine (mul_le_mul (hf k hkd) (matrix_power_entry_bound hT hA k i j)
        (abs_nonneg _) (by positivity)).trans ?_
      calc
        _ ≤ C * T ^ (d - k) * (N ^ d * T ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnk (by positivity)) (by positivity)
        _ = C * N ^ d * (T ^ (d - k) * T ^ k) := by ring
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel hkd]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]
      unfold N
      ring
end Matrices
end
section -- PolynomialImageHeight
namespace Matrices
open Polynomial Submodule Module
set_option maxHeartbeats 1100000 in
theorem polynomial_image_height {n d : ℕ} {T C : ℝ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hA : ∀ i j, |(A i j : ℝ)| ≤ T)
    {f : ℤ[X]} (hd : f.natDegree ≤ d)
    (hf : ∀ k ≤ d, |(f.coeff k : ℝ)| ≤ C * T^(d-k)) :
    let P := LinearMap.range ((aeval A f).map (Int.castRingHom ℚ)).toLin'
    rationalHeight P ≤
      (Real.sqrt n * (((d:ℝ)+1)*C*(max 1 (n:ℝ))^d*T^d)) ^ finrank ℚ P := by
  exact image_height_le (aeval A f) (by positivity)
    (polynomial_matrix_entry_bound hT hA hd hf)
end Matrices
end
section -- FactorImageHeight
namespace Matrices
open Polynomial Module
set_option maxHeartbeats 1100000 in
theorem factor_image_height {n : ℕ} {T : ℝ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hT : 0 ≤ T) (hA : ∀ i j, |(A i j : ℝ)| ≤ T) {f : ℤ[X]}
    (hm : f.Monic) (hf : f ∣ A.charpoly) :
    let P := LinearMap.range ((aeval A f).map (Int.castRingHom ℚ)).toLin'
    rationalHeight P ≤
      (Real.sqrt n * (((f.natDegree:ℝ)+1)*(2*max 1 (n:ℝ))^n*
        (max 1 (n:ℝ))^f.natDegree*T^f.natDegree)) ^ finrank ℚ P := by
  apply polynomial_image_height hT (by positivity) hA le_rfl
  intro k _
  exact factor_coefficient_bound hT hA hm hf k
end Matrices
end
section -- RationalFactorHeight
namespace Matrices
open Polynomial Module
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem aeval_integer_matrix_toLin (A : Matrix (Fin n) (Fin n) ℤ) (F : ℤ[X]) :
    ((aeval A F).map (Int.castRingHom ℚ)).toLin' =
      aeval (A.map (Int.castRingHom ℚ)).toLin' (F.map (Int.castRingHom ℚ)) := by
  let ψ : Matrix (Fin n) (Fin n) ℤ →+* Module.End ℚ (Fin n → ℚ) :=
    Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp (Int.castRingHom ℚ).mapMatrix
  exact map_aeval_eq_aeval_map (φ := Int.castRingHom ℚ) (ψ := ψ) (Subsingleton.elim _ _) F A
set_option maxHeartbeats 1100000 in
theorem rational_factor_height {T : ℝ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hT : 0 ≤ T) (hA : ∀ i j, |(A i j : ℝ)| ≤ T) {f : ℚ[X]}
    (hm : f.Monic) (hf : f ∣ (A.map (Int.castRingHom ℚ)).charpoly) :
    let P := LinearMap.range (aeval (A.map (Int.castRingHom ℚ)).toLin' f)
    rationalHeight P ≤
      (Real.sqrt n * (((f.natDegree : ℝ) + 1) * (2 * max 1 (n : ℝ)) ^ n *
        (max 1 (n : ℝ)) ^ f.natDegree * T ^ f.natDegree)) ^ finrank ℚ P := by
  obtain ⟨F,hF,hdiv,he,hd⟩ := rational_charpoly_factor_integral hm hf
  have h := factor_image_height hT hA hF hdiv
  dsimp only at h
  rw [aeval_integer_matrix_toLin, he, hd] at h
  exact h
end Matrices
end
section -- CoprimeFlagHeight
namespace Matrices
open Polynomial Module
set_option maxHeartbeats 1100000 in
noncomputable def flagHeightConstant (n : ℕ) : ℝ :=
  (max 1 (Real.sqrt n * (((n : ℝ) + 1) * (2 * max 1 (n : ℝ)) ^ n * (max 1 (n : ℝ)) ^ n))) ^ n
set_option maxHeartbeats 1100000 in
theorem one_le_flagHeightConstant (n : ℕ) : 1 ≤ flagHeightConstant n :=
  one_le_pow₀ (le_max_left _ _)
variable {n : ℕ} {T : ℝ} {A : Matrix (Fin n) (Fin n) ℤ} {f g : ℚ[X]}
set_option maxHeartbeats 1100000 in
theorem rational_factor_height_uniform (hT : 0 ≤ T) (hA : ∀ i j, |(A i j : ℝ)| ≤ T)
    (hg : g.Monic) (hd : g ∣ (A.map (Int.castRingHom ℚ)).charpoly) :
    let P := LinearMap.range (aeval (A.map (Int.castRingHom ℚ)).toLin' g)
    rationalHeight P ≤ flagHeightConstant n * T ^ (finrank ℚ P * g.natDegree) := by
  let P := LinearMap.range (aeval (A.map (Int.castRingHom ℚ)).toLin' g)
  have hk : finrank ℚ P ≤ n := by simpa using P.finrank_le
  have hn : g.natDegree ≤ n := by
    simpa using natDegree_le_of_dvd hd (Matrix.charpoly_monic _).ne_zero
  let N := max 1 (n : ℝ)
  let c (k : ℕ) := Real.sqrt n * (((k : ℝ) + 1) * (2 * N) ^ n * N ^ k)
  have hc : c g.natDegree ≤ max 1 (c n) := by
    refine le_max_of_le_right ?_
    unfold c
    have hN : 1 ≤ N := le_max_left _ _
    gcongr
  have hpow : c g.natDegree ^ finrank ℚ P ≤ flagHeightConstant n :=
    (pow_le_pow_left₀ (by unfold c N; positivity) hc _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hk)
  refine (rational_factor_height hT hA hg hd).trans ?_
  rw [← mul_assoc, mul_pow, Nat.mul_comm (finrank ℚ P), pow_mul]
  exact mul_le_mul_of_nonneg_right hpow (by positivity)
set_option maxHeartbeats 1100000 in
theorem coprime_flag_height (hT : 0 ≤ T) (hA : ∀ i j, |(A i j : ℝ)| ≤ T)
    (hg : g.Monic) (hc : IsCoprime f g)
    (he : f * g = (A.map (Int.castRingHom ℚ)).charpoly) :
    let B := (A.map (Int.castRingHom ℚ)).toLin'
    let W := LinearMap.ker (aeval B f)
    W = LinearMap.range (aeval B g) ∧ finrank ℚ W = f.natDegree ∧
      rationalHeight W ≤ flagHeightConstant n * T ^ (f.natDegree * g.natDegree) := by
  let B := (A.map (Int.castRingHom ℚ)).toLin'
  have hb : B.charpoly = f * g := (Matrix.charpoly_toLin' _).trans he.symm
  have ha : aeval B (f * g) = 0 := by rw [← hb, LinearMap.aeval_self_charpoly]
  have hw := primary_kernel_eq_range hc ha
  have hr := primary_kernel_finrank hc hb
  refine ⟨hw, hr, ?_⟩
  have h := rational_factor_height_uniform hT hA hg (dvd_of_mul_left_eq _ he)
  dsimp only at h
  rw [← hw, hr] at h
  exact h
end Matrices
end
section -- CyclicFlagHeight
namespace Matrices
open Polynomial Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {A : Module.End K V} {f : K[X]} {m r : ℕ}
set_option maxHeartbeats 1100000 in
theorem primary_range_lower (hf : Irreducible f) (hmin : minpoly K A = f ^ m)
    (hr : r < m) :
    (m-r) * f.natDegree ≤ finrank K (LinearMap.range (aeval A (f ^ r))) := by
  obtain ⟨x,hx,hy⟩ := exists_primary_witness hf (by omega) hmin
  let y := (aeval A f ^ r) x
  have he : (aeval A f ^ (m-r)) y = 0 := by
    unfold y
    rw [← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hr.le]
    exact hx
  have hn : (aeval A f ^ (m-r-1)) y ≠ 0 := by
    unfold y
    rw [← Module.End.mul_apply, ← pow_add, show m-r-1+r=m-1 by omega]
    exact hy
  have hi := primary_orbit_linearIndependent hf he hn
  refine le_trans (le_of_eq ((finrank_span_eq_card hi).trans (Fintype.card_fin _)).symm) ?_
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine ⟨(A ^ i.val) x,?_⟩
  have hc : Commute (aeval A f) A := by simpa using (Commute.all f X).map (aeval A)
  unfold y
  rw [map_pow, ← Module.End.mul_apply, (hc.pow_left r |>.pow_right i.val).eq,
    Module.End.mul_apply]
set_option maxHeartbeats 1100000 in
theorem cyclic_primary_kernel (hf : Irreducible f) (hmin : minpoly K A = f ^ (m+2))
    (hd : finrank K V = (m+2)*f.natDegree) :
    LinearMap.ker (aeval A f) = LinearMap.range (aeval A (f ^ (m+1))) ∧
    finrank K (LinearMap.ker (aeval A f)) = f.natDegree := by
  have hle : LinearMap.range (aeval A (f ^ (m+1))) ≤ LinearMap.ker (aeval A f) := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul, ← pow_succ',
      ← hmin, minpoly.aeval]
    rfl
  have h₁ := primary_range_lower hf hmin (r := m+1) (by omega)
  have h₂ := primary_range_lower hf hmin (r := 1) (by omega)
  rw [show m+2-(m+1)=1 by omega, one_mul] at h₁
  rw [show m+2-1=m+1 by omega, pow_one] at h₂
  have h₃ := (aeval A f).finrank_range_add_finrank_ker
  rw [hd, show (m+2)*f.natDegree=(m+1)*f.natDegree+f.natDegree from Nat.succ_mul (m+1) _] at h₃
  have h₄ := Submodule.finrank_mono hle
  exact ⟨(Submodule.eq_of_le_of_finrank_le hle (by omega)).symm, by omega⟩
set_option maxHeartbeats 1100000 in
theorem cyclic_flag_height {n : ℕ} {T : ℝ} {M : Matrix (Fin n) (Fin n) ℤ}
    {g : ℚ[X]} (hT : 0 ≤ T) (hM : ∀ i j, |(M i j : ℝ)| ≤ T)
    (hg : g.Monic) (hi : Irreducible g)
    (hchar : (M.map (Int.castRingHom ℚ)).charpoly = g ^ (m+2))
    (hmin : minpoly ℚ (M.map (Int.castRingHom ℚ)) = g ^ (m+2)) :
    let W := LinearMap.ker (aeval (M.map (Int.castRingHom ℚ)).toLin' g)
    finrank ℚ W = g.natDegree ∧
      rationalHeight W ≤ flagHeightConstant n * T ^ (g.natDegree * ((m+1)*g.natDegree)) := by
  have hd := congrArg natDegree hchar
  rw [Matrix.charpoly_natDegree_eq_dim, natDegree_pow] at hd
  rw [← Matrix.minpoly_toLin'] at hmin
  obtain ⟨hw,hr⟩ := cyclic_primary_kernel hi hmin (by rw [finrank_pi]; exact hd)
  have hh := rational_factor_height_uniform hT hM (hg.pow (m+1))
    (by rw [hchar]; exact pow_dvd_pow _ (by omega))
  dsimp only at hh
  rw [← hw, hr, natDegree_pow] at hh
  exact ⟨hr,hh⟩
end Matrices
end
section -- PrimaryDiagonalBlocks
namespace Matrices
open Polynomial Module Matrix
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {A : Module.End K V} {f : K[X]} {k l m : ℕ}
set_option maxHeartbeats 1100000 in
theorem primary_diagonal_blocks (b : Basis (Fin k ⊕ Fin l) K V)
    (hi : Irreducible f) (hchar : A.charpoly = f^m) (hf : f.Monic)
    (hk : k = f.natDegree) (hm : 1 ≤ m)
    (hs : Submodule.span K (Set.range (fun i : Fin k => b (.inl i))) =
      LinearMap.ker (aeval A f)) :
    (LinearMap.toMatrix b b A).toBlocks₂₁ = 0 ∧
    (LinearMap.toMatrix b b A).toBlocks₁₁.charpoly = f ∧
    (LinearMap.toMatrix b b A).toBlocks₂₂.charpoly = f^(m-1) := by
  let W := LinearMap.ker (aeval A f)
  let c : Basis (Fin k) K W :=
    (Basis.span (b.linearIndependent.comp Sum.inl Sum.inl_injective)).map
      (LinearEquiv.ofEq _ _ hs)
  have he (i : Fin k) : (c i : V) = b (.inl i) := by
    rw [show c i = _ from Basis.map_apply _ _ _, Basis.span_apply]
    rfl
  have hr (x : W) (i : Fin k ⊕ Fin l) :
      b.repr (x : V) i = Sum.elim (fun j => c.repr x j) (fun _ => 0) i := by
    have hu : (∑ j, c.repr x j • b (.inl j)) = (x : V) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, he] using
        congrArg (fun z : W => (z : V)) (c.sum_repr x)
    have h := congrFun (b.repr_sum_self
      (Sum.elim (fun j => c.repr x j) (fun _ => 0))) i
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_smul,
      Finset.sum_const_zero, add_zero, hu] using h
  let D := A.restrict (maps_ker_aeval A f)
  have ha (j : Fin k) : (D (c j) : V) = A (b (.inl j)) := by
    rw [← he]
    rfl
  have hz : (LinearMap.toMatrix b b A).toBlocks₂₁ = 0 := by
    ext i j
    change LinearMap.toMatrix b b A (.inr i) (.inl j) = 0
    rw [LinearMap.toMatrix_apply, ← ha, hr]
    rfl
  have hb : (LinearMap.toMatrix b b A).toBlocks₁₁ = LinearMap.toMatrix c c D := by
    ext i j
    change LinearMap.toMatrix b b A (.inl i) (.inl j) = _
    rw [LinearMap.toMatrix_apply, ← ha, hr, LinearMap.toMatrix_apply]
    rfl
  have hB : (LinearMap.toMatrix b b A).toBlocks₁₁.charpoly = f := by
    rw [hb, LinearMap.charpoly_toMatrix]
    have hd := charpoly_dvd_pow_of_annihilated (ker_restriction_annihilated A f)
    obtain ⟨a,_,ha⟩ := (dvd_prime_pow hi.prime (Module.finrank K W)).mp hd
    have he := eq_of_monic_of_associated (LinearMap.charpoly_monic D) (hf.pow a) ha
    have hd' := congrArg Polynomial.natDegree he
    rw [LinearMap.charpoly_natDegree,natDegree_pow] at hd'
    have hw : Module.finrank K W = k := by simpa using Module.finrank_eq_card_basis c
    rw [hw,hk] at hd'
    have ha1 : a = 1 := by nlinarith [hi.natDegree_pos]
    simpa only [ha1,pow_one] using he
  refine ⟨hz, hB, mul_left_cancel₀ hf.ne_zero ?_⟩
  have hprod := congrArg Matrix.charpoly (Matrix.fromBlocks_toBlocks (LinearMap.toMatrix b b A))
  rw [hz, Matrix.charpoly_fromBlocks_zero₂₁, hB, LinearMap.charpoly_toMatrix, hchar] at hprod
  rw [← pow_succ',Nat.sub_add_cancel hm]
  exact hprod
end Matrices
end
section -- UnimodularPrimaryBlocks
namespace Matrices
open Matrix Module Polynomial
variable {k l : ℕ} (A : Matrix (Fin (k+l)) (Fin (k+l)) ℤ)
    (γ : GL (Fin (k+l)) ℤ) {f : ℚ[X]} {m : ℕ}
set_option maxHeartbeats 1100000 in
theorem unimodular_primary_blocks (hi : Irreducible f)
    (he : (A.map (Int.castRingHom ℚ)).charpoly = f^m) (hf : f.Monic)
    (hk : k = f.natDegree) (hm : 1 ≤ m)
    (hmin : minpoly ℚ (A.map (Int.castRingHom ℚ)) = f^m)
    (hs : Submodule.span ℚ (Set.range (fun (i : Fin k) j => (γ j (i.castAdd l) : ℚ))) =
      LinearMap.ker (aeval (A.map (Int.castRingHom ℚ)).toLin' f)) :
    let M := ((γ⁻¹).val * A * γ.val).submatrix
      (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)) finSumFinEquiv
    M.toBlocks₂₁ = 0 ∧ (M.toBlocks₁₁.map (Int.castRingHom ℚ)).charpoly = f ∧
      (M.toBlocks₂₂.map (Int.castRingHom ℚ)).charpoly = f^(m-1) ∧
      minpoly ℚ (M.map (Int.castRingHom ℚ)) = f^m := by
  let e := (GeneralLinearGroup.toLin (GeneralLinearGroup.map (Int.castRingHom ℚ) γ)).toLinearEquiv
  let σ : Fin k ⊕ Fin l ≃ Fin (k+l) := finSumFinEquiv
  let b := ((Pi.basisFun ℚ (Fin (k+l))).map e).reindex σ.symm
  let B := (A.map (Int.castRingHom ℚ)).toLin'
  let M := ((γ⁻¹).val * A * γ.val).submatrix σ σ
  have hb (i : Fin k ⊕ Fin l) : b i = castRatVec (Fin (k+l)) (γ.val.col (σ i)) := by
    unfold b
    rw [Basis.reindex_apply, Basis.map_apply, Pi.basisFun_apply]
    change γ.val.map (Int.castRingHom ℚ) *ᵥ Pi.single (σ i) 1 = _
    rw [Matrix.mulVec_single_one]
    rfl
  have hspan : Submodule.span ℚ (Set.range (fun i : Fin k => b (.inl i))) =
      LinearMap.ker (aeval B f) := by
    simp only [hb]
    exact hs
  have hmat : LinearMap.toMatrix b b B = M.map (Int.castRingHom ℚ) := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb]
    unfold b
    rw [Basis.repr_reindex_apply]
    change ((γ⁻¹).val.map (Int.castRingHom ℚ) *ᵥ
      (A.map (Int.castRingHom ℚ) *ᵥ castRatVec (Fin (k+l)) (γ.val.col (σ j)))) (σ i) = _
    rw [← castRatVec_mulVec, ← castRatVec_mulVec]
    unfold M
    rw [Matrix.mul_assoc]
    rfl
  have hchar : B.charpoly = f^m := (Matrix.charpoly_toLin' _).trans he
  have h := primary_diagonal_blocks b hi hchar hf hk hm hspan
  rw [hmat] at h
  refine ⟨?_,h.2.1,h.2.2,?_⟩
  · ext i j
    have hz : (M.toBlocks₂₁ i j : ℚ) = 0 := Matrix.ext_iff.mpr h.1 i j
    exact_mod_cast hz
  · rw [← hmat,LinearMap.minpoly_toMatrix,Matrix.minpoly_toLin']
    exact hmin
end Matrices
end
section -- ProductEntryBound
namespace Matrices
open Matrix Finset
set_option maxHeartbeats 1100000 in
theorem product_entry_bound {ι κ τ : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) (B : Matrix κ τ ℝ) {a b : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (i j) :
    |(A*B) i j| ≤ Fintype.card κ * a*b := by
  calc
    _ ≤ ∑ k, |A i k * B k j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : κ, a*b := sum_le_sum fun k _ => by
      rw [abs_mul]
      exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ha
    _ = _ := by simp [mul_assoc]
set_option maxHeartbeats 1100000 in
theorem triple_entry_bound {n : ℕ} (G A H : Matrix (Fin n) (Fin n) ℝ)
    {d T e : ℝ} (hd : 0 ≤ d) (hT : 0 ≤ T) (he : 0 ≤ e)
    (hG : ∀ i j, |G i j| ≤ d) (hA : ∀ i j, |A i j| ≤ T)
    (hH : ∀ i j, |H i j| ≤ e) (i j) :
    |(G*A*H) i j| ≤ (n:ℝ)^2*d*e*T := by
  have h := product_entry_bound (G*A) H (by positivity) he
    (product_entry_bound G A hd hT hG hA) hH i j
  simp only [Fintype.card_fin] at h
  exact h.trans (le_of_eq (by ring))
end Matrices
end
section -- ConjugateFrobBound
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem triple_frob_bound {n : ℕ} (G A H : Matrix (Fin n) (Fin n) ℝ)
    {d T e : ℝ} (hd : 0 ≤ d) (hT : 0 ≤ T) (he : 0 ≤ e)
    (hG : ∀ i j, |G i j| ≤ d) (hA : ∀ i j, |A i j| ≤ T)
    (hH : ∀ i j, |H i j| ≤ e) :
    frob (G*A*H) ≤ (n:ℝ)^3*d*e*T := by
  have h := frob_le_of_entries (by positivity)
    (triple_entry_bound G A H hd hT he hG hA hH)
  simp only [Fintype.card_fin, ← pow_two, Real.sqrt_sq (Nat.cast_nonneg n)] at h
  exact h.trans (le_of_eq (by ring))
set_option maxHeartbeats 1100000 in
theorem averaging_conjugate_frob {n : ℕ} (G A : Matrix (Fin n) (Fin n) ℝ)
    {T : ℝ} (hT : 0 ≤ T) (hG : ∀ i j, |G i j| ≤ 2)
    (hA : ∀ i j, |A i j| ≤ T) (hi : ∀ i j, |G⁻¹ i j| ≤ 2) :
    frob (G*A*G⁻¹) ≤ 4*(n:ℝ)^3*T := by
  exact (triple_frob_bound G A G⁻¹ (by norm_num) hT (by norm_num) hG hA hi).trans
    (le_of_eq (by ring))
set_option maxHeartbeats 1100000 in
open scoped Matrix.Norms.Elementwise in
theorem averaging_conjugate_norm {n : ℕ} (G A : Matrix (Fin n) (Fin n) ℝ)
    {T : ℝ} (hT : 0 ≤ T) (hG : ‖G‖ < 2) (hi : ‖G⁻¹‖ < 2)
    (hA : ∀ i j, |A i j| ≤ T) : frob (G*A*G⁻¹) ≤ 4*(n:ℝ)^3*T := by
  refine averaging_conjugate_frob G A hT ?_ hA ?_
  · intro i j
    rw [← Real.norm_eq_abs]
    exact (Matrix.norm_entry_le_entrywise_sup_norm G).trans hG.le
  · intro i j
    rw [← Real.norm_eq_abs]
    exact (Matrix.norm_entry_le_entrywise_sup_norm G⁻¹).trans hi.le
end Matrices
end
section -- RepresentativeConjugation
namespace Matrices
open Matrix
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem representative_conjugation (G U : GL (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ((G*U : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
      ((U⁻¹ : GL (Fin n) ℝ).val * A * U.val) *
      (((G*U : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)⁻¹) =
      G.val * A * G.val⁻¹ := by
  rw [Matrix.inv_eq_left_inv (Units.inv_mul (G*U)), Matrix.inv_eq_left_inv (Units.inv_mul G)]
  simp [← Matrix.mul_assoc]
set_option maxHeartbeats 1100000 in
theorem integer_representative_conjugation (G : GL (Fin n) ℝ) (γ : GL (Fin n) ℤ)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    (G.val * (integralGLMap n γ).val) *
      (((γ⁻¹).val * A * γ.val).map (Int.castRingHom ℝ)) *
      (G.val * (integralGLMap n γ).val)⁻¹ = G.val * A.map (Int.castRingHom ℝ) * G.val⁻¹ := by
  have hm : (((γ⁻¹).val * A * γ.val).map (Int.castRingHom ℝ)) =
      ((integralGLMap n γ)⁻¹).val * A.map (Int.castRingHom ℝ) * (integralGLMap n γ).val := by
    have hγ := congrArg (fun u : GL (Fin n) ℝ => u.val) ((integralGLMap n).map_inv γ)
    change ((γ⁻¹).val.map (Int.castRingHom ℝ)) = ((integralGLMap n γ)⁻¹).val at hγ
    rw [Matrix.map_mul, Matrix.map_mul, hγ]
    rfl
  rw [hm]
  exact representative_conjugation G (integralGLMap n γ) (A.map (Int.castRingHom ℝ))
end Matrices
end
section -- CyclicCountUpper
namespace Matrices
open Matrix Module Real MeasureTheory Polynomial
open scoped ENNReal Matrix.Norms.Elementwise
noncomputable section
set_option maxHeartbeats 1100000 in
private theorem card_le_tsum_fibers {I Γ : Type*} [Fintype I] [DecidableEq Γ]
    (γ : I → Γ) (f : Γ → ℝ≥0∞)
    (h : ∀ g ∈ Finset.univ.image γ,
      ((Finset.univ.filter fun i => γ i = g).card : ℝ≥0∞) ≤ f g) :
    (Fintype.card I : ℝ≥0∞) ≤ ∑' g, f g := by
  refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.univ.image γ))
  refine le_trans ?_ (Finset.sum_le_sum h)
  have he := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.univ.image γ)
    (fun _ hi => Finset.mem_image_of_mem γ hi) (fun _ => (1 : ℝ≥0∞))
  simpa using he.symm.le
set_option maxHeartbeats 1100000 in
private theorem region_int {n : ℕ} {T : ℝ} {b : Body} {A : Mat n} (ha : InRegion b T A) :
    ∃ Z : Matrix (Fin n) (Fin n) ℤ, Z.map (Int.castRingHom ℚ) = A ∧
      ∀ i j, |(Z i j : ℝ)| ≤ T := by
  choose z hz hb using ha.1
  exact ⟨Matrix.of z, Matrix.ext fun i j => (hz i j).symm, hb⟩
set_option maxHeartbeats 1100000 in
def validCyclic (m k l : ℕ) (H : Matrix (Fin (k+l)) (Fin (k+l)) ℝ)
    (L : ℝ) (M : Matrix (Fin (k+l)) (Fin (k+l)) ℤ) : Prop :=
  let N := M.submatrix (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)) finSumFinEquiv
  frob (H * M.map Int.cast * H⁻¹) ≤ L ∧ N.toBlocks₂₁ = 0 ∧
    validPrimaryBlocks m N
set_option maxHeartbeats 1100000 in
private theorem cyclic_encoding (m k l : ℕ) (hl : l+1 = (m+1)*(k+1)) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ {T : ℝ}
      {G : Matrix (Fin ((k+1)+(l+1))) (Fin ((k+1)+(l+1))) ℝ},
      2 ≤ T → IsUnit G → ‖G‖ < 2 → ‖G⁻¹‖ < 2 →
      ∀ A : Matrix (Fin ((k+1)+(l+1))) (Fin ((k+1)+(l+1))) ℤ,
        (∀ i j, |(A i j : ℝ)| ≤ T) →
        CyclicPower (n := k+1+l) (m+2) (A.map (Int.castRingHom ℚ)) →
        ∃ γ : GL (Fin ((k+1)+(l+1))) ℤ,
          qrUpper (G * (integralGLMap _ γ).val) ∈
            twoBlockReductionDomain (k+1) (l+1) (B*log T) D ∧
          validCyclic m (k+1) (l+1) (G * (integralGLMap _ γ).val)
            (4*(((k+1)+(l+1) : ℕ) : ℝ)^3*T) ((γ⁻¹).val * A * γ.val) := by
  obtain ⟨B,D,hB,hD,hr⟩ := adapted_qr_representative k l
    (one_le_flagHeightConstant ((k+1)+(l+1)))
  refine ⟨B,D,hB,hD,?_⟩
  rintro T G hT hu h hi A hA ⟨f,hf,hfi,_,hchar,hmin⟩
  have ht : 0 ≤ T := by linarith
  have hk : f.natDegree = k+1 := by
    have hh := congrArg natDegree hchar
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, natDegree_pow] at hh
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < m+2)
    rw [← hh]
    nlinarith
  obtain ⟨hd,hh⟩ := cyclic_flag_height ht hA hf hfi hchar hmin
  rw [hk, ← hl] at hh
  obtain ⟨γ,hq,hs⟩ := hr _ (hd.trans hk) hT hh hu h hi
  obtain ⟨hz,hf',hg',hp⟩ :=
    unimodular_primary_blocks A γ hfi hchar hf hk.symm (by omega) hmin hs
  refine ⟨γ,hq,?_,hz,?_⟩
  · have eq := integer_representative_conjugation hu.unit γ A
    exact (congrArg frob eq).le.trans (averaging_conjugate_norm G (A.map (Int.castRingHom ℝ))
      ht h hi hA)
  · let σ : Fin (k+1) ⊕ Fin (l+1) ≃ Fin ((k+1)+(l+1)) := finSumFinEquiv
    let N := ((γ⁻¹).val * A * γ.val).submatrix σ σ
    have he := congrArg (fun M => Matrix.map M (Int.castRingHom ℚ)) (fromBlocks_toBlocks N)
    simp only [show N.toBlocks₂₁ = 0 from hz, Matrix.fromBlocks_map,
      Matrix.map_zero _ (map_zero (Int.castRingHom ℚ))] at he
    change validPrimaryBlocks m N
    unfold validPrimaryBlocks primaryUpper
    simp only [Set.mem_ofPred_eq, he, show (N.toBlocks₁₁.map (Int.castRingHom ℚ)).charpoly = f from hf']
    exact ⟨⟨hfi,hg'⟩,hp⟩
set_option maxHeartbeats 1100000 in
private theorem cyclic_pointwise (m k l : ℕ) (b : Body) {T L R D : ℝ}
    (G : Matrix (Fin (k+(l+1))) (Fin (k+(l+1))) ℝ)
    (henc : ∀ A : Matrix (Fin (k+(l+1))) (Fin (k+(l+1))) ℤ, (∀ i j, |(A i j : ℝ)| ≤ T) →
      CyclicPower (n := k+l) (m+2) (A.map (Int.castRingHom ℚ)) →
      ∃ γ : GL (Fin (k+(l+1))) ℤ,
        qrUpper (G * (integralGLMap _ γ).val) ∈ twoBlockReductionDomain k (l+1) R D ∧
        validCyclic m k (l+1) (G * (integralGLMap _ γ).val) L ((γ⁻¹).val * A * γ.val)) :
    (cyclicCount (k+l) (m+2) b T : ℝ≥0∞) ≤
      ∑' γ : GL (Fin (k+(l+1))) ℤ, (qrUpper ⁻¹' twoBlockReductionDomain k (l+1) R D).indicator
        (primaryBlockCountFin m k (l+1) L) (G * (integralGLMap _ γ).val) := by
  classical
  let s := family b T (fun A : Mat (k+(l+1)) => CyclicPower (n := k+l) (m+2) A)
  choose A ha hb using fun i : s => region_int (mem_family.mp i.property).1
  have hi : Function.Injective A := by
    intro i j h
    apply Subtype.ext
    rw [← ha i, ← ha j, h]
  have hs (i : s) : CyclicPower (n := k+l) (m+2) ((A i).map (Int.castRingHom ℚ)) := by
    rw [ha i]
    exact (mem_family.mp i.property).2
  choose γ hd hv using fun i : s => henc (A i) (hb i) (hs i)
  have he := conjugate_encoding_injective A hi γ
  change (s.card : ℝ≥0∞) ≤ _
  rw [← Fintype.card_coe]
  apply card_le_tsum_fibers γ
  intro g hg
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
  rw [Set.indicator_of_mem (show G * (integralGLMap _ (γ i)).val ∈
    qrUpper ⁻¹' twoBlockReductionDomain k (l+1) R D from hd i)]
  let F := Finset.univ.filter fun j => γ j = γ i
  let M := fun j : F => ((γ j.val)⁻¹).val * A j.val * (γ j.val).val
  have hg (j : F) : γ j.val = γ i := (Finset.mem_filter.mp j.property).2
  have hm : Function.Injective M := by
    intro j j' heq
    exact Subtype.ext (he (Prod.ext ((hg j).trans (hg j').symm) heq))
  have hv' (j : F) : validCyclic m k (l+1) (G * (integralGLMap _ (γ i)).val) L (M j) := by
    rw [← hg j]
    exact hv j.val
  change (F.card : ℝ≥0∞) ≤ _
  rw [← Fintype.card_coe]
  exact primaryBlockCountFin_card_le m _ M hm (fun j => (hv' j).1) (fun j => (hv' j).2.1)
    (fun j => (hv' j).2.2)
set_option maxHeartbeats 1100000 in
theorem cyclic_count_fixed (m k l : ℕ) (hl : l+1 = (m+1)*(k+1)) (b : Body) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T →
    (cyclicCount (k+1+l) (m+2) b T : ℝ) ≤
      C * T^((k+1)^2+((l+1)^2-(l+1))+((k+1)*(l+1)+(k+1)*((k+1)-1)/2)) * log T := by
  let n := (k+1)+(l+1)
  let c := 4 * (n : ℝ)^3
  have hc : 1 ≤ c := by
    have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by unfold n; omega)
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hn)
  obtain ⟨B,D,hB,hD,henc⟩ := cyclic_encoding m k l hl
  obtain ⟨C,hC,hupper⟩ := primary_integral_upper m k l hc hB hD
  obtain ⟨Ω,_,_,hp,hf,hΩ,hav⟩ := integer_incidence_average n
  let μ := matrixVolume (Fin n) (Fin n) Ω
  have hμ : 0 < μ.toReal := ENNReal.toReal_pos hp.ne' hf
  refine ⟨C / μ.toReal, div_pos hC hμ, ?_⟩
  intro T hT
  let S := qrUpper ⁻¹' twoBlockReductionDomain (k+1) (l+1) (B*log T) D
  have hs : MeasurableSet S := (twoBlockReductionDomain_measurable _ _ _ _).preimage measurable_qrUpper
  have ht : 1 ≤ T := by linarith
  have h := hav (c := (cyclicCount (k+1+l) (m+2) b T : ℝ≥0∞)) hs
    (measurable_primaryBlockCountFin m (k+1) (l+1) (c*T)) (fun G hG =>
      cyclic_pointwise m (k+1) l b G (henc hT (hΩ G hG).1 (hΩ G hG).2.1 (hΩ G hG).2.2))
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.trans (hupper ht))
  have ht' := log_nonneg ht
  have ht0 := zero_le_one.trans ht
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hr
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact (le_div_iff₀ hμ).mpr hr
set_option maxHeartbeats 1100000 in
theorem cyclic_count_upper (n m : ℕ) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 2 ≤ T →
    (cyclicCount n (m+2) b T : ℝ) ≤ C * T^((n+1)^2+3-2*(n+1)) * log T := by
  by_cases h : ∃ k : ℕ, 2 ≤ k ∧ n+1 = (m+2)*k
  · obtain ⟨k,hk,hn⟩ := h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hpos : 0 < (m+1)*(k+1) := by positivity
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    change 2 ≤ k+1 at hk
    change (m+1)*(k+1) = l+1 at hl
    change n+1 = (m+2)*(k+1) at hn
    have hkl : k+1 ≤ l+1 := by rw [← hl]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hn' : n = k+1+l := by rw [Nat.succ_mul (m+1), hl] at hn; omega
    subst n
    obtain ⟨C,hC,hc⟩ := cyclic_count_fixed m k l hl.symm b
    refine ⟨C,hC.le,?_⟩
    intro T hT
    have ht : 1 ≤ T := by linarith
    have he := cyclic_exponent_le (n := k+1+l+1) hk hkl (by omega)
    have heq : (k+1+l+1)^2 = (k+1)^2 + (l+1)^2 + (k+1)*(l+1) + (k+1)*(l+1) := by ring
    have hsq : l+1 ≤ (l+1)^2 := by nlinarith
    exact (hc hT).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) hC.le) (log_nonneg ht))
  · refine ⟨0, le_rfl, ?_⟩
    intro T _
    have hz : family b T (fun A : Mat (n+1) => CyclicPower (m+2) A) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro A ha
      obtain ⟨f,_,_,hk,hc,_⟩ := (mem_family.mp ha).2
      have hd := congrArg natDegree hc
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, natDegree_pow] at hd
      exact h ⟨_,hk,hd⟩
    simp [cyclicCount,hz]
end
end Matrices
end
section -- TwoBlockCountMultiplicity
namespace Matrices
open Matrix
open scoped ENNReal
set_option maxHeartbeats 1100000 in
theorem twoBlockCount_card_le {ι κ I : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Fintype I] (h : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (M : I → Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) {L : ℝ} (hi : Function.Injective M)
    (hf : ∀ i, frob (h * (M i).map Int.cast * h⁻¹) ≤ L)
    (hz : ∀ i, (M i).toBlocks₂₁ = 0)
    (hc : ∀ i, IsCoprime ((M i).toBlocks₁₁.map (Int.castRingHom ℚ)).charpoly
      ((M i).toBlocks₂₂.map (Int.castRingHom ℚ)).charpoly) :
    (Fintype.card I : ℝ≥0∞) ≤ twoBlockCount L h := by
  classical
  let encode := fun i => ((M i).toBlocks₁₁,(M i).toBlocks₂₂,(M i).toBlocks₁₂)
  have he : Function.Injective encode := by
    intro i j hij
    simp only [encode, Prod.mk.injEq] at hij
    exact hi (Matrix.ext_iff_blocks.mpr ⟨hij.1, hij.2.2, (hz i).trans (hz j).symm, hij.2.1⟩)
  let weight := fun p : Matrix ι ι ℤ × Matrix κ κ ℤ × Matrix ι κ ℤ =>
    if IsCoprime (p.1.map (Int.castRingHom ℚ)).charpoly (p.2.1.map (Int.castRingHom ℚ)).charpoly
    then {X : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ | frob X ≤ L}.indicator (fun _ => (1 : ℝ≥0∞))
      (h * fromBlocks (p.1.map Int.cast) (p.2.2.map Int.cast) 0 (p.2.1.map Int.cast) * h⁻¹)
    else 0
  have hw (i : I) : 1 ≤ weight (encode i) := by
    have hm := congrArg (fun N => Matrix.map N (Int.cast : ℤ → ℝ)) (fromBlocks_toBlocks (M i))
    simp only [hz i, Matrix.fromBlocks_map, Matrix.map_zero _ (Int.cast_zero (R := ℝ))] at hm
    simp only [weight, encode, if_pos (hc i), hm]
    rw [Set.indicator_of_mem (show h * (M i).map Int.cast * h⁻¹ ∈ {X | frob X ≤ L} from hf i)]
  calc
    _ = ∑' _i : I, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑' i, weight (encode i) := ENNReal.tsum_le_tsum hw
    _ ≤ ∑' p, weight p := ENNReal.tsum_comp_le_tsum_of_injective he weight
    _ = twoBlockCount L h := by
      rw [ENNReal.tsum_prod', twoBlockCount]
      apply tsum_congr
      intro B
      rw [ENNReal.tsum_prod']
      apply tsum_congr
      intro C
      by_cases hp : IsCoprime (B.map (Int.castRingHom ℚ)).charpoly (C.map (Int.castRingHom ℚ)).charpoly
      · simp only [weight, twoBlockTerm, hp, ite_true, conjugateCount]
      · simp only [weight, twoBlockTerm, hp, ite_false, tsum_zero]
set_option maxHeartbeats 1100000 in
theorem twoBlockCountFin_card_le {k l : ℕ} {I : Type*} [Fintype I]
    (h : Matrix (Fin (k+l)) (Fin (k+l)) ℝ)
    (M : I → Matrix (Fin (k+l)) (Fin (k+l)) ℤ) {L : ℝ} (hi : Function.Injective M)
    (hf : ∀ i, frob (h * (M i).map Int.cast * h⁻¹) ≤ L) :
    let N := fun i => (M i).submatrix (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)) finSumFinEquiv
    (∀ i, (N i).toBlocks₂₁ = 0) →
    (∀ i, IsCoprime ((N i).toBlocks₁₁.map (Int.castRingHom ℚ)).charpoly
      ((N i).toBlocks₂₂.map (Int.castRingHom ℚ)).charpoly) →
    (Fintype.card I : ℝ≥0∞) ≤ twoBlockCountFin k l L h := by
  let e : Fin k ⊕ Fin l ≃ Fin (k+l) := finSumFinEquiv
  intro N hz hc
  refine twoBlockCount_card_le (h.submatrix e e) N ?_ ?_ hz hc
  · intro i j hij
    apply hi
    ext a b
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    exact Matrix.ext_iff.mpr hij a b
  · intro i
    change frob (h.submatrix e e * ((M i).map Int.cast).submatrix e e * (h.submatrix e e)⁻¹) ≤ L
    rw [inv_submatrix_equiv, submatrix_mul_equiv, submatrix_mul_equiv, frob_submatrix_equiv]
    exact hf i
end Matrices
end
section -- CoprimeDiagonalBlocks
namespace Matrices
open Polynomial Module Matrix
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {A : Module.End K V} {f g : K[X]} {k l : ℕ}
set_option maxHeartbeats 1100000 in
theorem coprime_diagonal_blocks (b : Basis (Fin k ⊕ Fin l) K V)
    (hc : IsCoprime f g) (hchar : A.charpoly = f*g) (hf : f.Monic)
    (hs : Submodule.span K (Set.range (fun i : Fin k => b (.inl i))) =
      LinearMap.ker (aeval A f)) :
    (LinearMap.toMatrix b b A).toBlocks₂₁ = 0 ∧
    (LinearMap.toMatrix b b A).toBlocks₁₁.charpoly = f ∧
    (LinearMap.toMatrix b b A).toBlocks₂₂.charpoly = g := by
  let W := LinearMap.ker (aeval A f)
  let c : Basis (Fin k) K W :=
    (Basis.span (b.linearIndependent.comp Sum.inl Sum.inl_injective)).map
      (LinearEquiv.ofEq _ _ hs)
  have he (i : Fin k) : (c i : V) = b (.inl i) := by
    rw [show c i = _ from Basis.map_apply _ _ _, Basis.span_apply]
    rfl
  have hr (x : W) (i : Fin k ⊕ Fin l) :
      b.repr (x : V) i = Sum.elim (fun j => c.repr x j) (fun _ => 0) i := by
    have hu : (∑ j, c.repr x j • b (.inl j)) = (x : V) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, he] using
        congrArg (fun z : W => (z : V)) (c.sum_repr x)
    have h := congrFun (b.repr_sum_self
      (Sum.elim (fun j => c.repr x j) (fun _ => 0))) i
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_smul,
      Finset.sum_const_zero, add_zero, hu] using h
  let D := A.restrict (maps_ker_aeval A f)
  have ha (j : Fin k) : (D (c j) : V) = A (b (.inl j)) := by
    rw [← he]
    rfl
  have hz : (LinearMap.toMatrix b b A).toBlocks₂₁ = 0 := by
    ext i j
    change LinearMap.toMatrix b b A (.inr i) (.inl j) = 0
    rw [LinearMap.toMatrix_apply, ← ha, hr]
    rfl
  have hb : (LinearMap.toMatrix b b A).toBlocks₁₁ = LinearMap.toMatrix c c D := by
    ext i j
    change LinearMap.toMatrix b b A (.inl i) (.inl j) = _
    rw [LinearMap.toMatrix_apply, ← ha, hr, LinearMap.toMatrix_apply]
    rfl
  have hB : (LinearMap.toMatrix b b A).toBlocks₁₁.charpoly = f := by
    rw [hb, LinearMap.charpoly_toMatrix]
    exact primary_restriction_charpoly hc hchar hf
  refine ⟨hz, hB, mul_left_cancel₀ hf.ne_zero ?_⟩
  have hprod := congrArg Matrix.charpoly (Matrix.fromBlocks_toBlocks (LinearMap.toMatrix b b A))
  rwa [hz, Matrix.charpoly_fromBlocks_zero₂₁, hB, LinearMap.charpoly_toMatrix, hchar] at hprod
end Matrices
end
section -- UnimodularCoprimeBlocks
namespace Matrices
open Matrix Module Polynomial
variable {k l : ℕ} (A : Matrix (Fin (k+l)) (Fin (k+l)) ℤ)
    (γ : GL (Fin (k+l)) ℤ) {f g : ℚ[X]}
set_option maxHeartbeats 1100000 in
theorem unimodular_coprime_blocks (hc : IsCoprime f g)
    (he : f * g = (A.map (Int.castRingHom ℚ)).charpoly) (hf : f.Monic)
    (hs : Submodule.span ℚ (Set.range (fun (i : Fin k) j => (γ j (i.castAdd l) : ℚ))) =
      LinearMap.ker (aeval (A.map (Int.castRingHom ℚ)).toLin' f)) :
    let M := ((γ⁻¹).val * A * γ.val).submatrix
      (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)) finSumFinEquiv
    M.toBlocks₂₁ = 0 ∧ (M.toBlocks₁₁.map (Int.castRingHom ℚ)).charpoly = f ∧
      (M.toBlocks₂₂.map (Int.castRingHom ℚ)).charpoly = g := by
  let e := (GeneralLinearGroup.toLin (GeneralLinearGroup.map (Int.castRingHom ℚ) γ)).toLinearEquiv
  let σ : Fin k ⊕ Fin l ≃ Fin (k+l) := finSumFinEquiv
  let b := ((Pi.basisFun ℚ (Fin (k+l))).map e).reindex σ.symm
  let B := (A.map (Int.castRingHom ℚ)).toLin'
  let M := ((γ⁻¹).val * A * γ.val).submatrix σ σ
  have hb (i : Fin k ⊕ Fin l) : b i = castRatVec (Fin (k+l)) (γ.val.col (σ i)) := by
    unfold b
    rw [Basis.reindex_apply, Basis.map_apply, Pi.basisFun_apply]
    change γ.val.map (Int.castRingHom ℚ) *ᵥ Pi.single (σ i) 1 = _
    rw [Matrix.mulVec_single_one]
    rfl
  have hspan : Submodule.span ℚ (Set.range (fun i : Fin k => b (.inl i))) =
      LinearMap.ker (aeval B f) := by
    simp only [hb]
    exact hs
  have hm : LinearMap.toMatrix b b B = M.map (Int.castRingHom ℚ) := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb]
    unfold b
    rw [Basis.repr_reindex_apply]
    change ((γ⁻¹).val.map (Int.castRingHom ℚ) *ᵥ
      (A.map (Int.castRingHom ℚ) *ᵥ castRatVec (Fin (k+l)) (γ.val.col (σ j)))) (σ i) = _
    rw [← castRatVec_mulVec, ← castRatVec_mulVec]
    unfold M
    rw [Matrix.mul_assoc]
    rfl
  have hchar : B.charpoly = f*g := (Matrix.charpoly_toLin' _).trans he.symm
  have h := coprime_diagonal_blocks b hc hchar hf hspan
  rw [hm] at h
  refine ⟨?_, h.2⟩
  ext i j
  have hz : (M.toBlocks₂₁ i j : ℚ) = 0 := Matrix.ext_iff.mpr h.1 i j
  exact_mod_cast hz
end Matrices
end
section -- CoprimeSplitUpper
namespace Matrices
open Matrix Module Real MeasureTheory Polynomial
open scoped ENNReal Matrix.Norms.Elementwise
noncomputable section
set_option maxHeartbeats 1100000 in
private theorem card_le_tsum_fibers_second {I Γ : Type*} [Fintype I] [DecidableEq Γ]
    (γ : I → Γ) (f : Γ → ℝ≥0∞)
    (h : ∀ g ∈ Finset.univ.image γ,
      ((Finset.univ.filter fun i => γ i = g).card : ℝ≥0∞) ≤ f g) :
    (Fintype.card I : ℝ≥0∞) ≤ ∑' g, f g := by
  refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.univ.image γ))
  refine le_trans ?_ (Finset.sum_le_sum h)
  have he := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.univ.image γ)
    (fun _ hi => Finset.mem_image_of_mem γ hi) (fun _ => (1 : ℝ≥0∞))
  simpa using he.symm.le
set_option maxHeartbeats 1100000 in
private theorem region_int_second {n : ℕ} {T : ℝ} {b : Body} {A : Mat n} (ha : InRegion b T A) :
    ∃ Z : Matrix (Fin n) (Fin n) ℤ, Z.map (Int.castRingHom ℚ) = A ∧
      ∀ i j, |(Z i j : ℝ)| ≤ T := by
  choose z hz hb using ha.1
  exact ⟨Matrix.of z, Matrix.ext fun i j => (hz i j).symm, hb⟩
set_option maxHeartbeats 1100000 in
def validSplit (k l : ℕ) (H : Matrix (Fin (k+l)) (Fin (k+l)) ℝ)
    (L : ℝ) (M : Matrix (Fin (k+l)) (Fin (k+l)) ℤ) : Prop :=
  let N := M.submatrix (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)) finSumFinEquiv
  frob (H * M.map Int.cast * H⁻¹) ≤ L ∧ N.toBlocks₂₁ = 0 ∧
    IsCoprime (N.toBlocks₁₁.map (Int.castRingHom ℚ)).charpoly
      (N.toBlocks₂₂.map (Int.castRingHom ℚ)).charpoly
set_option maxHeartbeats 1100000 in
private theorem split_encoding (k l : ℕ) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ {T : ℝ}
      {G : Matrix (Fin ((k+1)+(l+1))) (Fin ((k+1)+(l+1))) ℝ},
      2 ≤ T → IsUnit G → ‖G‖ < 2 → ‖G⁻¹‖ < 2 →
      ∀ A : Matrix (Fin ((k+1)+(l+1))) (Fin ((k+1)+(l+1))) ℤ,
        (∀ i j, |(A i j : ℝ)| ≤ T) →
        HasSplit (k+1) (l+1) (A.map (Int.castRingHom ℚ)).charpoly →
        ∃ γ : GL (Fin ((k+1)+(l+1))) ℤ,
          qrUpper (G * (integralGLMap _ γ).val) ∈
            twoBlockReductionDomain (k+1) (l+1) (B*log T) D ∧
          validSplit (k+1) (l+1) (G * (integralGLMap _ γ).val)
            (4*(((k+1)+(l+1) : ℕ) : ℝ)^3*T) ((γ⁻¹).val * A * γ.val) := by
  obtain ⟨B,D,hB,hD,hr⟩ := adapted_qr_representative k l
    (one_le_flagHeightConstant ((k+1)+(l+1)))
  refine ⟨B,D,hB,hD,?_⟩
  rintro T G hT hu h hi A hA ⟨f,g,hf,hg,hc,hk,hl,he⟩
  have ht : 0 ≤ T := by linarith
  obtain ⟨_,hd,hh⟩ := coprime_flag_height ht hA hg hc he.symm
  rw [hk,hl] at hh
  obtain ⟨γ,hq,hs⟩ := hr _ (hd.trans hk) hT hh hu h hi
  obtain ⟨hz,hf',hg'⟩ := unimodular_coprime_blocks A γ hc he.symm hf hs
  refine ⟨γ,hq,?_,hz,?_⟩
  · have eq := integer_representative_conjugation hu.unit γ A
    exact (congrArg frob eq).le.trans (averaging_conjugate_norm G (A.map (Int.castRingHom ℝ))
      ht h hi hA)
  · rw [hf',hg']
    exact hc
set_option maxHeartbeats 1100000 in
private theorem split_pointwise {k l : ℕ} (b : Body) {T L R D : ℝ}
    (G : Matrix (Fin (k+l)) (Fin (k+l)) ℝ)
    (henc : ∀ A : Matrix (Fin (k+l)) (Fin (k+l)) ℤ, (∀ i j, |(A i j : ℝ)| ≤ T) →
      HasSplit k l (A.map (Int.castRingHom ℚ)).charpoly →
      ∃ γ : GL (Fin (k+l)) ℤ,
        qrUpper (G * (integralGLMap _ γ).val) ∈ twoBlockReductionDomain k l R D ∧
        validSplit k l (G * (integralGLMap _ γ).val) L ((γ⁻¹).val * A * γ.val)) :
    (splitDegreeCount (k+l) k l b T : ℝ≥0∞) ≤
      ∑' γ : GL (Fin (k+l)) ℤ, (qrUpper ⁻¹' twoBlockReductionDomain k l R D).indicator
        (twoBlockCountFin k l L) (G * (integralGLMap _ γ).val) := by
  classical
  let s := family b T (fun A : Mat (k+l) => HasSplit k l A.charpoly)
  choose A ha hb using fun i : s => region_int_second (mem_family.mp i.property).1
  have hi : Function.Injective A := by
    intro i j h
    apply Subtype.ext
    rw [← ha i, ← ha j, h]
  have hs (i : s) : HasSplit k l ((A i).map (Int.castRingHom ℚ)).charpoly := by
    rw [ha i]
    exact (mem_family.mp i.property).2
  choose γ hd hv using fun i : s => henc (A i) (hb i) (hs i)
  have he := conjugate_encoding_injective A hi γ
  change (s.card : ℝ≥0∞) ≤ _
  rw [← Fintype.card_coe]
  apply card_le_tsum_fibers_second γ
  intro g hg
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
  rw [Set.indicator_of_mem (show G * (integralGLMap _ (γ i)).val ∈
    qrUpper ⁻¹' twoBlockReductionDomain k l R D from hd i)]
  let F := Finset.univ.filter fun j => γ j = γ i
  let M := fun j : F => ((γ j.val)⁻¹).val * A j.val * (γ j.val).val
  have hg (j : F) : γ j.val = γ i := (Finset.mem_filter.mp j.property).2
  have hm : Function.Injective M := by
    intro j j' heq
    exact Subtype.ext (he (Prod.ext ((hg j).trans (hg j').symm) heq))
  have hv' (j : F) : validSplit k l (G * (integralGLMap _ (γ i)).val) L (M j) := by
    rw [← hg j]
    exact hv j.val
  change (F.card : ℝ≥0∞) ≤ _
  rw [← Fintype.card_coe]
  exact twoBlockCountFin_card_le _ M hm (fun j => (hv' j).1) (fun j => (hv' j).2.1)
    (fun j => (hv' j).2.2)
set_option maxHeartbeats 1100000 in
theorem splitDegreeCount_upper (k l : ℕ) (b : Body) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T →
    (splitDegreeCount ((k+1)+(l+1)) (k+1) (l+1) b T : ℝ) ≤
      C * T^(((k+1)+(l+1))^2-(k+1)*(l+1)) * log T := by
  let n := (k+1)+(l+1)
  let c := 4 * (n : ℝ)^3
  have hc : 0 < c := by unfold c n; positivity
  obtain ⟨B,D,hB,hD,henc⟩ := split_encoding k l
  obtain ⟨C,hC,hupper⟩ := two_block_integral_upper k l hc hB hD
  obtain ⟨Ω,_,_,hp,hf,hΩ,hav⟩ := integer_incidence_average n
  let m := matrixVolume (Fin n) (Fin n) Ω
  have hm : 0 < m.toReal := ENNReal.toReal_pos hp.ne' hf
  refine ⟨C / m.toReal, div_pos hC hm, ?_⟩
  intro T hT
  let S := qrUpper ⁻¹' twoBlockReductionDomain (k+1) (l+1) (B*log T) D
  have hs : MeasurableSet S := (twoBlockReductionDomain_measurable _ _ _ _).preimage measurable_qrUpper
  have ht : 1 ≤ T := by linarith
  have h := hav (c := (splitDegreeCount n (k+1) (l+1) b T : ℝ≥0∞)) hs
    (measurable_twoBlockCountFin (k+1) (l+1) (c*T)) (fun G hG =>
      split_pointwise b G (henc hT (hΩ G hG).1 (hΩ G hG).2.1 (hΩ G hG).2.2))
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.trans (hupper ht))
  have ht' := log_nonneg ht
  have ht0 := zero_le_one.trans ht
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hr
  have he : ((k+1)+(l+1))^2-(k+1)*(l+1) = (k+1)^2+(l+1)^2+(k+1)*(l+1) := by
    rw [Nat.sub_eq_of_eq_add (by ring :
      ((k+1)+(l+1))^2 = (k+1)^2+(l+1)^2+(k+1)*(l+1)+(k+1)*(l+1))]
  rw [he, div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact (le_div_iff₀ hm).mpr hr
end
end Matrices
end
section -- SplitUpper
namespace Matrices
open Finset Real
set_option maxHeartbeats 1100000 in
theorem splitDegreeCount_upper_pos {n k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hn : n = k+l) (b : Body) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T →
      (splitDegreeCount n k l b T : ℝ) ≤ C * T^(n^2-k*l) * log T := by
  have ek : k-1+1 = k := Nat.sub_add_cancel hk
  have el : l-1+1 = l := Nat.sub_add_cancel hl
  simpa only [ek,el,← hn] using splitDegreeCount_upper (k-1) (l-1) b
set_option maxHeartbeats 1100000 in
theorem splitDegreeCount_upper_uniform (n : ℕ) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ k ∈ Icc 2 (n-2),
      (splitDegreeCount n k (n-k) b T : ℝ) ≤ C * T^(n^2-k*(n-k)) * log T := by
  classical
  suffices ∀ s : Finset ℕ, s ⊆ Icc 2 (n-2) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ k ∈ s,
        (splitDegreeCount n k (n-k) b T : ℝ) ≤ C * T^(n^2-k*(n-k)) * log T from
    this _ (Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨0,le_rfl,by simp⟩
  | @insert k s _ ih =>
    intro hs
    obtain ⟨hk,hs'⟩ := insert_subset_iff.mp hs
    obtain ⟨hkl,hku⟩ := mem_Icc.mp hk
    obtain ⟨c,hc,ec⟩ := splitDegreeCount_upper_pos (n := n) (k := k) (l := n-k)
      (by omega) (by omega) (by omega) b
    obtain ⟨d,hd,ed⟩ := ih hs'
    refine ⟨max c d, hc.le.trans (le_max_left ..), ?_⟩
    intro T ht j hj
    have hl := log_nonneg (show 1 ≤ T by linarith)
    have hz : 0 ≤ T := by linarith
    rcases mem_insert.mp hj with rfl | hj
    · exact (ec ht).trans (by gcongr; exact le_max_left ..)
    · exact (ed ht j hj).trans (by gcongr; exact le_max_right ..)
set_option maxHeartbeats 1100000 in
theorem defectCount_upper (n : ℕ) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ m : ℕ,
      (defectCount n m b T : ℝ) ≤ C * T^((n+1)^2+3-2*(n+1)) * log T := by
  obtain ⟨C,hC,h⟩ := splitDegreeCount_upper_uniform (n+1) b
  refine ⟨4 * ((Icc 2 (n+1-2)).card : ℝ) * C * 2^((n+1)^2 - 2*(n+1-2)),
    by positivity, ?_⟩
  intro T hT m
  exact defect_estimate n m b hT hC (h (by linarith))
end Matrices
end
section -- QuadraticLower
namespace Matrices
open Polynomial
set_option maxHeartbeats 1100000 in
theorem irreducible_pair_without_root {p : ℚ[X]} {k l : ℕ}
    (hk : 2 ≤ k) (hl : 2 ≤ l) (h : HasPattern ![k,l] p true) :
    ¬ Irreducible p ∧ ¬ ∃ z : ℤ, p.IsRoot (z : ℚ) := by
  obtain ⟨f,hf,_,he⟩ := h
  have h0 := (hf 0).2.2 rfl
  have h1 := (hf 1).2.2 rfl
  have e0 : (f 0).natDegree = k := (hf 0).2.1
  have e1 : (f 1).natDegree = l := (hf 1).2.1
  rw [he,Fin.prod_univ_two]
  constructor
  · intro hi
    exact (hi.isUnit_or_isUnit rfl).elim h0.not_isUnit h1.not_isUnit
  · rintro ⟨z,hz⟩
    rw [Polynomial.IsRoot.def,eval_mul] at hz
    exact (mul_eq_zero.mp hz).elim
      (h0.not_isRoot_of_natDegree_ne_one (by omega) (x := (z : ℚ)))
      (h1.not_isRoot_of_natDegree_ne_one (by omega) (x := (z : ℚ)))
set_option maxHeartbeats 1100000 in
theorem quadratic_lower {n : ℕ} (hn : 4 ≤ n) (b : Body) (T : ℝ) :
    patternCount n ![2,n-2] b T true ≤ reducibleCount n b T - eigenvalueCount n b T := by
  rw [← card_reducible_without_integer_root (by omega : 2 ≤ n)]
  apply Finset.card_le_card
  intro A h
  obtain ⟨ha,hp⟩ := mem_family.mp h
  exact mem_family.mpr ⟨ha,irreducible_pair_without_root le_rfl (by omega : 2 ≤ n-2) hp⟩
end Matrices
end
section -- RemainderUpper
namespace Matrices
open Filter Finset Real Asymptotics
set_option maxHeartbeats 1100000 in
theorem primary_error_upper (n : ℕ) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 2 ≤ T →
      (↑(∑ m ∈ Icc 2 ((n+1)/2), (defectCount n m b T + cyclicCount n m b T)) : ℝ) ≤
        C * T^((n+1)^2+3-2*(n+1)) * log T := by
  obtain ⟨A,hA,hdef⟩ := defectCount_upper n b
  choose D hD hd using fun m => cyclic_count_upper n m b
  let I := Icc 2 ((n+1)/2)
  refine ⟨∑ m ∈ I, (A+D (m-2)), sum_nonneg (fun _ _ => add_nonneg hA (hD _)), ?_⟩
  intro T hT
  rw [Nat.cast_sum, sum_mul, sum_mul]
  apply sum_le_sum
  intro m hm
  have hh := hd (m-2) hT
  rw [Nat.sub_add_cancel (mem_Icc.mp hm).1] at hh
  rw [Nat.cast_add, add_mul, add_mul]
  exact add_le_add (hdef hT m) hh
set_option maxHeartbeats 1100000 in
theorem large_splits_upper {n : ℕ} (hn : 4 ≤ n) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 2 ≤ T →
      (↑(∑ k ∈ Icc 3 (n/2), splitDegreeCount n k (n-k) b T) : ℝ) ≤
        C * T^(n^2+3-2*n) * log T := by
  obtain ⟨C,hC,hbound⟩ := splitDegreeCount_upper_uniform n b
  refine ⟨((Icc 3 (n/2)).card : ℝ) * C, by positivity, ?_⟩
  intro T hT
  have ht : 1 ≤ T := by linarith
  have hlog := log_nonneg ht
  rw [Nat.cast_sum, mul_assoc, mul_assoc, ← mul_assoc C, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro k hk
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  have hk' : k ∈ Icc 2 (n-2) := mem_Icc.mpr ⟨by omega, by omega⟩
  refine (hbound hT k hk').trans ?_
  have hprod := split_product_gt (k := k) (l := n-k) (n := n) hl (by omega) (by omega)
  have he : n^2-k*(n-k) ≤ n^2+3-2*n := by omega
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht he) hC) hlog
set_option maxHeartbeats 1100000 in
theorem quadratic_remainder_bound {n : ℕ} (hn : 4 ≤ n) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 2 ≤ T →
      patternCount n ![2,n-2] b T true ≤ reducibleCount n b T - eigenvalueCount n b T ∧
      (↑(reducibleCount n b T - eigenvalueCount n b T) : ℝ) ≤
        (patternCount n ![2,n-2] b T false : ℝ) + C * T^(n^2+3-2*n) * log T := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨A,hA,hlarge⟩ := large_splits_upper hn b
  obtain ⟨B,hB,hprim⟩ := primary_error_upper n b
  refine ⟨A+B, add_nonneg hA hB, ?_⟩
  intro T hT
  refine ⟨quadratic_lower hn b T, ?_⟩
  have H := Nat.cast_le (α := ℝ) |>.mpr (quadratic_upper n (by omega) b T)
  rw [Nat.cast_add, Nat.cast_add, add_assoc] at H
  refine H.trans ?_
  rw [add_mul, add_mul]
  exact add_le_add le_rfl (add_le_add (hlarge hT) (hprim hT))
set_option maxHeartbeats 1100000 in
theorem reducible_without_eigenvalue_upper {n : ℕ} (hn : 4 ≤ n) (b : Body) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T →
      (↑(reducibleCount n b T - eigenvalueCount n b T) : ℝ) ≤
        C * T^(n^2+4-2*n) * log T := by
  obtain ⟨A,hA,hquad⟩ := splitDegreeCount_upper_pos (n := n) (k := 2) (l := n-2)
    (by omega) (by omega) (by omega) b
  obtain ⟨B,hB,hrest⟩ := quadratic_remainder_bound hn b
  refine ⟨A+B, add_pos_of_pos_of_nonneg hA hB, ?_⟩
  intro T hT
  have ht : 1 ≤ T := by linarith
  refine (hrest hT).2.trans ?_
  rw [patternCount_two, add_mul, add_mul, show n^2+4-2*n = n^2-2*(n-2) by omega]
  exact add_le_add (hquad hT) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) hB) (log_nonneg ht))
end Matrices
end
section -- ShortRowSpan
namespace Matrices
open Matrix Module Submodule
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
def shortSpan (s : Set (Fin n → ℤ)) := span ℚ ((castRatVec (Fin n)) '' s)
set_option maxHeartbeats 1100000 in
theorem shortSpan_extend (s : Set (Fin n → ℤ)) (hs : s.Finite)
    {R : ℝ} (hR : 1 ≤ R) (hb : ∀ z ∈ s,∀ i, |(z i:ℝ)| ≤ R)
    {d : ℕ} (hd : finrank ℚ (shortSpan s) ≤ d) (hd' : d ≤ n) :
    ∃ t : Set (Fin n → ℤ), t.Finite ∧ s ⊆ t ∧
      (∀ z ∈ t, ∀ i, |(z i:ℝ)| ≤ R) ∧ finrank ℚ (shortSpan t) = d := by
  induction d with
  | zero => exact ⟨s,hs,Set.Subset.rfl,hb,by omega⟩
  | succ d ih =>
    rcases hd.eq_or_lt with he|hl
    · exact ⟨s,hs,Set.Subset.rfl,hb,he⟩
    obtain ⟨t,ht,hu,hb',htd⟩ := ih (Nat.le_of_lt_succ hl) (by omega)
    have hne : ∃ i, Pi.basisFun ℚ (Fin n) i ∉ shortSpan t := by
      by_contra! h
      have hh : span ℚ (Set.range (Pi.basisFun ℚ (Fin n))) ≤ shortSpan t :=
        span_le.mpr (by rintro _ ⟨j,rfl⟩; exact h j)
      rw [Basis.span_eq,top_le_iff] at hh
      rw [hh,finrank_top,finrank_pi,Fintype.card_fin] at htd
      omega
    obtain ⟨i,hi⟩ := hne
    let x : Fin n → ℤ := Pi.single i 1
    have he : castRatVec (Fin n) x = Pi.basisFun ℚ (Fin n) i := by
      funext j
      by_cases hj : i = j
      · simp [castRatVec,x,hj]
      · simp [castRatVec,x,Ne.symm hj]
    refine ⟨insert x t,ht.insert _,hu.trans (Set.subset_insert _ _),?_,?_⟩
    · rintro z (rfl|hz) j
      · by_cases hj : i = j
        · simpa [x,hj] using hR
        · simpa [x,Pi.single_apply,Ne.symm hj] using zero_le_one.trans hR
      · exact hb' _ hz j
    · rw [shortSpan,Set.image_insert_eq,span_insert,he,sup_comm]
      exact (finrank_sup_span_singleton hi).trans (congrArg (· + 1) htd)
set_option maxHeartbeats 1100000 in
theorem shortSpan_perpendicular {s : Set (Fin n → ℤ)} (hs : s.Finite)
    (hd : finrank ℚ (shortSpan s) < n) :
    ∃ x : Fin n → ℚ,x ≠ 0 ∧ ∀ z ∈ s,dotProduct (castRatVec (Fin n) z) x = 0 := by
  let : Fintype s := hs.fintype
  let M : Matrix s (Fin n) ℚ := Matrix.of fun z => castRatVec _ z.val
  have he : Set.range M.row = castRatVec (Fin n) '' s := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩; exact ⟨z.val,z.property,rfl⟩
    · rintro ⟨z,hz,rfl⟩; exact ⟨⟨z,hz⟩,rfl⟩
  have hr := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + _ = _ at hr
  rw [Matrix.rank_eq_finrank_span_row,he,finrank_pi,Fintype.card_fin] at hr
  change finrank ℚ (shortSpan s) + _ = n at hr
  have hpos : 0 < finrank ℚ (LinearMap.ker M.mulVecLin) := by omega
  let : Nontrivial (LinearMap.ker M.mulVecLin) := Module.finrank_pos_iff.mp hpos
  obtain ⟨x,hx⟩ := exists_ne (0 : LinearMap.ker M.mulVecLin)
  exact ⟨x.val,fun h => hx (Subtype.ext h),fun z hz =>
    congrFun (LinearMap.mem_ker.mp x.property) ⟨z,hz⟩⟩
set_option maxHeartbeats 1100000 in
theorem shortSpan_minimum {s : Set (Fin n → ℤ)} {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ z ∈ s,∀ i, |(z i:ℝ)| ≤ R) {v : Fin n → ℤ} (hv : PrimitiveVector v)
    (hn : 2 ≤ n) (he : shortSpan s = integerHyperplane v) :
    orthogonalLastMinimum v ≤ Real.sqrt n * R ∧
      rationalHeight (integerHyperplane v) ≤ (Real.sqrt n * R)^(n-1) := by
  let P := integerHyperplane v
  obtain ⟨f,hm,hs,hi⟩ := exists_fun_fin_finrank_span_eq ℚ (castRatVec (Fin n) '' s)
  choose z hz hh using hm
  have hz' : castRatVec (Fin n) ∘ z = f := funext hh
  rw [← hz'] at hs hi
  have hs' : span ℚ (Set.range (castRatVec (Fin n) ∘ z)) = P := hs.trans he
  have hnorm (i) := euclideanIntVector_norm_le (z i) hR (hb _ (hz i))
  have hd : finrank ℚ (shortSpan s) = n-1 := he ▸ hv.hyperplane_finrank
  refine ⟨?_,?_⟩
  · let U := span ℝ {x : euclideanSpan P | x ∈ euclideanSection P ∧ ‖x‖ ≤ Real.sqrt n * R}
    let u (i) : euclideanSpan P := ⟨euclideanIntVector (z i),by
      change euclideanCoordinates n (euclideanIntVector (z i)) ∈ realSpan P
      rw [euclideanIntVector, ContinuousLinearEquiv.apply_symm_apply]
      apply (rationalToReal_mem_realSpan P (x := castRatVec (Fin n) (z i))).mpr
      rw [← hs']
      exact subset_span (Set.mem_range_self (f := castRatVec (Fin n) ∘ z) i)⟩
    have hu : LinearIndependent ℝ u := by
      apply LinearIndependent.of_comp (euclideanSpan P).subtype
      exact (rationalToReal_linearIndependent hi).map'
        (euclideanCoordinates n).symm.toLinearMap (LinearMap.ker_eq_bot.mpr (euclideanCoordinates n).symm.injective)
    have hsub : span ℝ (Set.range u) ≤ U := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      refine subset_span ⟨?_,hnorm i⟩
      change euclideanCoordinates n (euclideanIntVector (z i)) ∈ realIntegerLattice n
      rw [euclideanIntVector,ContinuousLinearEquiv.apply_symm_apply]
      exact mem_realIntegerLattice.mpr ⟨_,rfl⟩
    unfold orthogonalLastMinimum successive
    refine csInf_le ⟨0,fun _ h => h.1⟩ ⟨by positivity,le_trans ?_ (Submodule.finrank_mono hsub)⟩
    rw [finrank_span_eq_card hu,Fintype.card_fin]
    change n-2+1 ≤ finrank ℚ (shortSpan s)
    omega
  · convert rationalHeight_le_pow _ hi hs' hnorm using 2
    exact hd.symm
end
end Matrices
namespace Matrices
open Matrix Module Submodule
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem primitive_line_of_ratVec {x : Fin n → ℚ} (hx : x ≠ 0) :
    ∃ v : Fin n → ℤ,PrimitiveVector v ∧ integerLine v = span ℚ ({x} : Set (Fin n → ℚ)) := by
  obtain ⟨d,hd,z,hz⟩ := clear_vector_denominators x
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  have hn : z ≠ 0 := by
    intro he
    rw [he,map_zero] at hz
    exact (smul_ne_zero hd' hx) hz.symm
  obtain ⟨k,v,hk,hv,hz'⟩ := primitive_normalize z hn
  rw [hz',map_smul,← Int.cast_smul_eq_zsmul ℚ] at hz
  have hk' : (((k:ℤ):ℚ)) ≠ 0 := by positivity
  refine ⟨v,hv,?_⟩
  rw [integerLine,← span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hk'),hz,
    span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hd')]
set_option maxHeartbeats 1100000 in
theorem primitive_hyperplane_of_shortSpan {s : Set (Fin n → ℤ)} (hs : s.Finite)
    (hn : 1 ≤ n) (hd : finrank ℚ (shortSpan s) = n-1) :
    ∃ v : Fin n → ℤ,PrimitiveVector v ∧ shortSpan s = integerHyperplane v := by
  obtain ⟨x,hx,hu⟩ := shortSpan_perpendicular hs (by omega)
  obtain ⟨v,hv,hline⟩ := primitive_line_of_ratVec hx
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (show castRatVec (Fin n) v ∈ span ℚ ({x} : Set _) from
    hline ▸ (show castRatVec (Fin n) v ∈ integerLine v from mem_span_singleton_self _))
  refine ⟨v,hv,Submodule.eq_of_le_of_finrank_le ?_ (by rw [hd,hv.hyperplane_finrank])⟩
  apply span_le.mpr
  rintro _ ⟨z,hz,rfl⟩
  change dotProduct (castRatVec (Fin n) v) (castRatVec (Fin n) z) = 0
  rw [← ha,smul_dotProduct,dotProduct_comm,hu z hz,smul_zero]
end
end Matrices
end
section -- LineShellCount
namespace Matrices
open Matrix Module Submodule MeasureTheory Metric Real
noncomputable section
set_option maxHeartbeats 1100000 in
def lineMatrixCost (n : ℕ) (C : ℝ) : ℝ :=
  (2 * (1 + lineCellFactor n * C))^(n^2-n+1) *
    volume.real (closedBall (0 : EuclideanSpace ℝ (FlagEntry (flagLevel (lineSizes n)))) 1)
set_option maxHeartbeats 1100000 in
theorem lineMatrixCost_nonneg (n : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ lineMatrixCost n C := by
  have := lineCellFactor_nonneg n
  unfold lineMatrixCost
  positivity
set_option maxHeartbeats 1100000 in
theorem line_matrix_bound {n : ℕ} (hn : 2 ≤ n) {C T : ℝ} (hT : 0 ≤ T)
    (v : Fin n → ℤ) (hv : PrimitiveVector v) (hM : orthogonalLastMinimum v ≤ C*T)
    (s : Set (Matrix (Fin n) (Fin n) ℤ))
    (hs : ∀ A ∈ s, ∃ k : ℤ,A *ᵥ v = k • v)
    (hb : ∀ A ∈ s, frob (A.map (Int.castRingHom ℝ)) ≤ T) :
    s.Finite ∧ (s.ncard : ℝ) ≤ lineMatrixCost n C * T^(n^2-n+1) / ‖euclideanIntVector v‖^n := by
  let m := lineSizes n
  have hm : m 0 = 1 := rfl
  have hm' : ∑ i,m i = n := by
    rw [Fin.sum_univ_two]
    change 1 + (n-1) = n
    omega
  obtain ⟨e,f,hd,hr,hf,he⟩ := line_entry_chart hn m hm hm' v hv
  have hi : Set.InjOn f s := hf.mono (show s ⊆ {A | ∃ k : ℤ,A *ᵥ v = k • v} from hs)
  let T' := (1 + lineCellFactor n * C) * T
  have hu := hr.trans (mul_le_mul_of_nonneg_left hM (lineCellFactor_nonneg n))
  have ht' : ((1 : ℕ):ℝ) * latticeCellRadius (entryLattice e) ≤ T' := by
    rw [Nat.cast_one,one_mul]
    unfold T'
    linarith
  have hpos := latticeCellRadius_nonneg (entryLattice e)
  have ht : T ≤ T' := by unfold T'; linarith
  obtain ⟨hfin,hb'⟩ := entry_residue_upper e (q := 1) (by decide) {0} ht' (f '' s) (by
    rintro _ ⟨A,hA,rfl⟩
    exact (he A (hs A hA)).1.trans_le ((hb A hA).trans ht)) (fun _ _ =>
      Finset.mem_singleton.mpr (Subsingleton.elim _ _))
  have hdim : Fintype.card (FlagEntry (flagLevel m)) = n^2-n+1 :=
    (line_entry_card m hm).trans (congrArg (fun x : ℕ => x^2-x+1) hm')
  rw [hi.ncard_image,hd,hdim,Finset.card_singleton,Nat.cast_one,one_pow,div_one,one_mul] at hb'
  refine ⟨hfin.of_finite_image hi,hb'.trans_eq ?_⟩
  unfold lineMatrixCost
  dsimp only [m,T']
  rw [← mul_assoc (2:ℝ),mul_pow]
  ring
set_option maxHeartbeats 1100000 in
theorem line_shell_count {n : ℕ} (hn : 2 ≤ n) {C T R Y : ℝ} (hC : 0 ≤ C)
    (hT : 0 ≤ T) (hR : 0 < R) (V : Finset (Fin n → ℤ)) (hcard : (V.card:ℝ) ≤ R^n*Y)
    (hv : ∀ v ∈ V, PrimitiveVector v)
    (hV : ∀ v ∈ V, R ≤ ‖euclideanIntVector v‖)
    (hM : ∀ v ∈ V, orthogonalLastMinimum v ≤ C*T)
    (s : (Fin n → ℤ) → Set (Matrix (Fin n) (Fin n) ℤ))
    (hs : ∀ v ∈ V, ∀ A ∈ s v, ∃ k : ℤ,A *ᵥ v = k • v)
    (hb : ∀ v ∈ V, ∀ A ∈ s v, frob (A.map (Int.castRingHom ℝ)) ≤ T) :
    (∑ v ∈ V, ((s v).ncard : ℝ)) ≤ lineMatrixCost n C * T^(n^2-n+1) * Y := by
  have hp := lineMatrixCost_nonneg n hC
  have h (v) (hmem : v ∈ V) : ((s v).ncard : ℝ) ≤ lineMatrixCost n C * T^(n^2-n+1) / R^n := by
    have hu := line_matrix_bound hn hT v (hv v hmem) (hM v hmem) (s v) (hs v hmem) (hb v hmem)
    exact hu.2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hR.le (hV v hmem) n))
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  rw [mul_comm _ Y,mul_assoc,mul_div_cancel₀ _ (pow_pos hR n).ne',mul_comm]
end
end Matrices
end
section -- ShellEnvelope
namespace Matrices
open Real Filter Finset
noncomputable section
set_option maxHeartbeats 1100000 in
def shellEnvelope (a d b : ℝ) (k : ℕ) := exp (-b * sqrt (a*k - d))
set_option maxHeartbeats 1100000 in
theorem shellEnvelope_pos (a d b : ℝ) (k : ℕ) : 0 < shellEnvelope a d b k := exp_pos _
set_option maxHeartbeats 1100000 in
theorem shellEnvelope_summable {a b : ℝ} (ha : 0 < a) (d : ℝ) (hb : 0 < b) :
    Summable (shellEnvelope a d b) := by
  let c := b^4 * (a / 2)^2
  have hc : 0 < c := by unfold c; positivity
  have hs := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left (24/c)
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (max 1 (2*d/a)))] with k hk
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hk
  have hk' : 0 < (k : ℝ) := zero_lt_one.trans_le hk₁
  have hu : a / 2 * k ≤ a*k - d := by linarith [(div_le_iff₀ ha).mp hk₂]
  have hx : 0 ≤ a*k - d := (by positivity : 0 ≤ a / 2 * (k:ℝ)).trans hu
  have he := Real.pow_div_factorial_le_exp _ (show 0 ≤ b * sqrt (a*k-d) by positivity) 4
  have hpow : c * (k:ℝ)^2 ≤ (b * sqrt (a*k-d))^4 := by
    rw [mul_pow,show (sqrt (a*k-d))^4 = (a*k-d)^2 by
      rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt hx]]
    unfold c
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) (by positivity)
  have he' : c * (k:ℝ)^2 / 24 ≤ exp (b * sqrt (a*k-d)) := by
    norm_num [Nat.factorial] at he
    exact (div_le_div_of_nonneg_right hpow (by norm_num)).trans he
  rw [Real.norm_eq_abs,abs_of_pos (shellEnvelope_pos _ _ _ _),shellEnvelope,neg_mul,
    Real.exp_neg,← one_div,div_mul_div_comm,mul_one]
  exact (one_div_le_one_div_of_le (by positivity) he').trans_eq (by field_simp)
set_option maxHeartbeats 1100000 in
def shellLoss (H c b S : ℝ) :=
  if log S < H then 1 else exp (-c * sqrt (log S)) + S ^ (-b)
set_option maxHeartbeats 1100000 in
theorem shellLoss_le {H c b S a d : ℝ} (hH : 1 ≤ H) (hc : 0 < c) (hb : 0 < b)
    (hS : 0 < S) (k : ℕ) (hk : a*k - d ≤ log S) :
    shellLoss H c b S ≤ 2 * shellEnvelope a (d+H) (min c b) k := by
  have hH' : 0 ≤ H := zero_le_one.trans hH
  unfold shellLoss shellEnvelope
  split
  · rename_i h
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith : a*k-(d+H) ≤ 0),mul_zero,exp_zero]
    norm_num
  · rename_i h
    have hu : 1 ≤ log S := hH.trans (le_of_not_gt h)
    have h₁ : sqrt (a*k-(d+H)) ≤ sqrt (log S) := Real.sqrt_le_sqrt (by linarith)
    have h₂ : sqrt (log S) ≤ log S := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith, by nlinarith⟩
    rw [two_mul,Real.rpow_def_of_pos hS,mul_comm (log S),neg_mul,neg_mul,neg_mul]
    exact add_le_add (exp_le_exp.mpr (neg_le_neg (mul_le_mul (min_le_left _ _) h₁
      (sqrt_nonneg _) hc.le))) (exp_le_exp.mpr (neg_le_neg (mul_le_mul (min_le_right _ _)
        (h₁.trans h₂) (sqrt_nonneg _) hb.le)))
set_option maxHeartbeats 1100000 in
theorem shellLoss_sum {H c b a : ℝ} (hH : 1 ≤ H) (hc : 0 < c) (hb : 0 < b)
    (ha : 0 < a) (d : ℝ) (S : ℕ → ℝ) (J : ℕ)
    (hs : ∀ j ≤ J, 0 < S j) (hl : ∀ j ≤ J, a*((J-j:ℕ):ℝ)-d ≤ log (S j)) :
    ∑ j ∈ range (J+1),shellLoss H c b (S j) ≤ 2 * ∑' k,shellEnvelope a (d+H) (min c b) k := by
  rw [← sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  have hh (k : ℕ) (hk : k ∈ range (J+1)) :
      shellLoss H c b (S (J-k)) ≤ 2 * shellEnvelope a (d+H) (min c b) k := by
    have h := mem_range.mp hk
    have hu := hl (J-k) (Nat.sub_le _ _)
    rw [show J-(J-k) = k by omega] at hu
    exact shellLoss_le hH hc hb (hs _ (Nat.sub_le _ _)) k hu
  refine (sum_le_sum hh).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((shellEnvelope_summable ha (d+H) (lt_min hc hb)).sum_le_tsum _
      (fun i _ => (shellEnvelope_pos _ _ _ i).le)) (by norm_num)
end
end Matrices
namespace Matrices
open Real Finset
noncomputable section
set_option maxHeartbeats 1100000 in
def lineScale (n : ℕ) (T : ℝ) (j : ℕ) := T / ((2:ℝ)^j)^((1:ℝ)/((n-1 : ℕ):ℝ))
set_option maxHeartbeats 1100000 in
theorem lineScale_pos (n : ℕ) {T : ℝ} (ht : 0 < T) (j : ℕ) : 0 < lineScale n T j := by
  unfold lineScale
  positivity
set_option maxHeartbeats 1100000 in
theorem lineScale_log_lower {n : ℕ} (hn : 2 ≤ n) {C T : ℝ} (hC : 0 < C) (ht : 0 < T)
    {J : ℕ} (hJ : (2:ℝ)^J ≤ C*T^(n-1)) {j : ℕ} (hj : j ≤ J) :
    log 2 / ((n-1 : ℕ):ℝ) * ((J-j : ℕ):ℝ) - log C / ((n-1 : ℕ):ℝ) ≤
      log (lineScale n T j) := by
  have hd : 0 < ((n-1 : ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have he := log_le_log (by positivity) hJ
  rw [log_pow,log_mul hC.ne' (by positivity),log_pow] at he
  rw [lineScale,log_div ht.ne' (by positivity),log_rpow (by positivity),log_pow,Nat.cast_sub hj]
  field_simp
  linarith
set_option maxHeartbeats 1100000 in
theorem lineScale_sum {n : ℕ} (hn : 2 ≤ n) {C H c b : ℝ} (hC : 0 < C)
    (hH : 1 ≤ H) (hc : 0 < c) (hb : 0 < b) :
    ∃ B : ℝ, 0 < B ∧ ∀ {T : ℝ}, 0 < T → ∀ {J : ℕ}, (2:ℝ)^J ≤ C*T^(n-1) →
      ∑ j ∈ range (J+1),shellLoss H c b (lineScale n T j) ≤ B := by
  let a := log 2 / ((n-1 : ℕ):ℝ)
  let d := log C / ((n-1 : ℕ):ℝ)
  have ha : 0 < a := div_pos (log_pos (by norm_num)) (Nat.cast_pos.mpr (by omega))
  let B := 2 * ∑' k,shellEnvelope a (d+H) (min c b) k
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),fun {T} ht {J} hJ => ?_⟩
  exact (shellLoss_sum hH hc hb ha d (lineScale n T) J (fun j _ => lineScale_pos n ht j)
    (fun _ hj => lineScale_log_lower hn hC ht hJ hj)).trans (le_max_right _ _)
end
end Matrices
end
section -- LineSieveSplit
namespace Matrices
open Matrix Module Submodule MeasureTheory Metric Real Finset
noncomputable section
set_option maxHeartbeats 1100000 in
def lineThreshold (n : ℕ) :=
  max 1 (max (16 * log (2 * (tuplePrimeThreshold (lineSizes n) : ℝ))) (4 * log (lineCellFactor n)))
set_option maxHeartbeats 1100000 in
theorem lineThreshold_le {n : ℕ} {S : ℝ} (hS : 0 < S) (h : lineThreshold n ≤ log S) :
    16 * log (2 * (tuplePrimeThreshold (lineSizes n) : ℝ)) ≤ log S ∧
      lineCellFactor n ≤ S ^ ((1:ℝ)/4) := by
  obtain ⟨_,h'⟩ := max_le_iff.mp h
  obtain ⟨hl,hh⟩ := max_le_iff.mp h'
  refine ⟨hl,?_⟩
  rcases (lineCellFactor_nonneg n).eq_or_lt with he|hp
  · rw [← he]; positivity
  apply (Real.log_le_log_iff hp (by positivity)).mp
  rw [Real.log_rpow hS]
  linarith
set_option maxHeartbeats 1100000 in
theorem bad_line_shell_split {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S T ρ R : ℝ}, 0 < S → 0 ≤ ρ → 1 ≤ R → ρ*S ≤ T →
      lineThreshold n ≤ log S →
      ∀ V : Finset (Fin n → ℤ),
      (∀ v ∈ V, PrimitiveVector v) →
      (∀ v ∈ V, R ≤ ‖euclideanIntVector v‖ ∧ ‖euclideanIntVector v‖ ≤ 2*R) →
      (∀ v ∈ V, orthogonalLastMinimum v ≤ C*T) →
      ∀ s : (Fin n → ℤ) → Set (Matrix (Fin n) (Fin n) ℤ),
      (∀ v ∈ V, ∀ A ∈ s v, ∃ k : ℤ,A *ᵥ v = k • v) →
      (∀ v ∈ V, ∀ A ∈ s v, frob (A.map (Int.castRingHom ℝ)) ≤ T) →
      (∀ v ∈ V, ∀ A ∈ s v, ¬ FullLineGalois n (A.map (Int.castRingHom ℚ)).charpoly) →
      (∑ v ∈ V, ((s v).ncard : ℝ)) ≤
        5^n * lineSieveCost n * T^(n^2-n+1) * exp (-c * sqrt (log S)) +
        lineMatrixCost n C * T^(n^2-n+1) *
          ((V.filter (fun v => ρ * sqrt S < orthogonalLastMinimum v)).card / R^n : ℝ) := by
  obtain ⟨c,hc,h⟩ := bad_line_shell hn
  refine ⟨c,hc,fun {S T ρ R} hS hρ hR ht hl V hv hV hM s hs hb ha => ?_⟩
  let p := fun v : Fin n → ℤ => ρ * sqrt S < orthogonalLastMinimum v
  obtain ⟨hl',hu⟩ := lineThreshold_le hS hl
  have hp := h hS hρ hR ht hl' hu (V.filter (fun v => ¬ p v))
    (fun v hv' => hv v (mem_filter.mp hv').1)
    (fun v hv' => hV v (mem_filter.mp hv').1)
    (fun _ hv' => le_of_not_gt (mem_filter.mp hv').2)
    s (fun v hv' => hs v (mem_filter.mp hv').1)
    (fun v hv' => hb v (mem_filter.mp hv').1)
    (fun v hv' => ha v (mem_filter.mp hv').1)
  have hR' := zero_lt_one.trans_le hR
  have ht' := (mul_nonneg hρ hS.le).trans ht
  have hq := line_shell_count hn hC ht' hR' (V.filter p)
    (Y := ((V.filter p).card:ℝ)/R^n) (by rw [mul_div_cancel₀ _ (pow_pos hR' n).ne'])
    (fun v hv' => hv v (mem_filter.mp hv').1)
    (fun v hv' => (hV v (mem_filter.mp hv').1).1)
    (fun v hv' => hM v (mem_filter.mp hv').1)
    s (fun v hv' => hs v (mem_filter.mp hv').1)
    (fun v hv' => hb v (mem_filter.mp hv').1)
  rw [← Finset.sum_filter_add_sum_filter_not V p,add_comm]
  exact add_le_add hp hq
end
end Matrices
end
section -- SectionCoset
namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
def sectionCosetSet (l : Fin n → Fin 2) (γ : GL (Fin n) ℤ) (b : Body) (T : ℝ)
    (v : FlagEntry l → ℤ) (q : ℕ) :=
  {z : FlagEntry l → ℤ | InRegion b T ((flagIntMatrix l γ (v + q • z)).map (Int.castRingHom ℚ))}
set_option maxHeartbeats 1100000 in
theorem section_coset_sandwich (l : Fin n → Fin 2) (hl : Monotone l)
    (γ : GL (Fin n) ℤ) (W : RatSpace n)
    (hw : span ℚ ((fun j k => (γ k j : ℚ)) '' {j | l j = 0}) = W)
    (e : SectionSpace l ≃L[ℝ] SectionSpace l)
    (he : e.toLinearMap = (flagEntryTransport l (qrUpper (integralGLMap _ γ).val)
      (qrUpper (integralGLMap _ γ).val)⁻¹).toEuclideanLin)
    (b : Body) (v : FlagEntry l → ℤ) {q : ℕ} {T : ℝ} (hq : 0 < q) (ht : 0 < T)
    (hr : (q:ℝ) * latticeCellRadius (entryLattice e) ≤ T) :
    let d := Fintype.card (FlagEntry l)
    let s := sectionCosetSet l γ b T v q
    let V := sectionVolume l b (euclideanSpan W)
    let r := (q:ℝ)*latticeCellRadius (entryLattice e)
    s.Finite ∧ (T-r)^d * V ≤ s.ncard * ((q:ℝ)^d * |e.toLinearMap.det|) ∧
      s.ncard * ((q:ℝ)^d * |e.toLinearMap.det|) ≤ (T+r)^d * V := by
  intro d s V r
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  obtain ⟨Q,hQ,h⟩ := integral_qr_decomp γ
  let f (z : FlagEntry l → ℤ) := e (intPoint v) + (q:ℝ) • e (intPoint z)
  have hf : Function.Injective f := by
    intro a c h'
    exact intPoint_injective (e.injective (smul_right_injective _ hq'.ne' (add_left_cancel h')))
  have he' (z) : f z = e (intPoint (v + q • z)) := by
    unfold f
    rw [← map_smul, ← map_add]
    congr 1
    ext i
    simp [intPoint]
  have hm (z) : z ∈ s ↔ f z ∈ orthogonalSection l Q b T := by
    change InRegion b T _ ↔ sectionMatrix l Q (f z) ∈ matrixBody b T
    rw [inRegion_iff_matrixBody _ ht.le,he',sectionMatrix_integral l hl γ hQ h e he]
  have hs : f '' s = cosetRegion (entryLattice e) (e (intPoint v)) q (orthogonalSection l Q b T) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(hm z).mp hz, _, (mem_entryLattice e).mpr ⟨z,rfl⟩,rfl⟩
    · rintro ⟨hx,y,hy,rfl⟩
      obtain ⟨z,rfl⟩ := (mem_entryLattice e).mp hy
      exact ⟨z,(hm z).mpr hx,rfl⟩
  have hfin := cosetRegion_finite (entryLattice e) (e (intPoint v)) hq'
    (isBounded_closedBall.subset (orthogonalSection_subset_ball l hQ b ht.le))
  rw [← hs] at hfin
  refine ⟨hfin.of_finite_image hf.injOn,?_⟩
  have hh := cosetRegion_section l hQ b (entryLattice e) (e (intPoint v)) hq' ht hr
  rw [← hs,Set.ncard_image_of_injective s hf, entryLattice_covolume,
    sectionSpan_integral l hl γ W hw h] at hh
  exact hh
end
end Matrices
end
section -- ShortEigenline
namespace Matrices
open Matrix Module Submodule Polynomial
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem int_root_bound {T : ℝ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : ∀ i j, |(A i j : ℝ)| ≤ T) {k : ℤ}
    (hk : (A.map (Int.castRingHom ℚ)).charpoly.IsRoot (k : ℚ)) :
    |(k:ℝ)| ≤ n*T := by
  have hd : (X - C k) ∣ A.charpoly := by
    rw [← map_dvd_map (Int.castRingHom ℚ) Int.cast_injective (monic_X_sub_C k),
      ← Matrix.charpoly_map,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    exact dvd_iff_isRoot.mpr hk
  have hh := factor_coefficient_choose hA (monic_X_sub_C k) hd 0
  rw [natDegree_X_sub_C] at hh
  simpa using hh
set_option maxHeartbeats 1100000 in
def shortEigenConstant (n : ℕ) := Real.sqrt n * (1+n)
set_option maxHeartbeats 1100000 in
theorem short_eigenvector {T : ℝ} (hn : 2 ≤ n) (hT : 1 ≤ T)
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : ∀ i j, |(A i j : ℝ)| ≤ T) {k : ℤ}
    (hk : (A.map (Int.castRingHom ℚ)).charpoly.IsRoot (k : ℚ)) :
    ∃ v : Fin n → ℤ,PrimitiveVector v ∧ A *ᵥ v = k • v ∧
      orthogonalLastMinimum v ≤ shortEigenConstant n * T ∧
      rationalHeight (integerHyperplane v) ≤ (shortEigenConstant n * T)^(n-1) := by
  let B := A - k • (1 : Matrix (Fin n) (Fin n) ℤ)
  let R := (1+(n:ℝ))*T
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by simp) hT
  have hb (i j) : |(B i j : ℝ)| ≤ R := by
    have hu := int_root_bound hA hk
    by_cases h : i = j
    · subst j
      change |((A i i - k • (1 : Matrix (Fin n) (Fin n) ℤ) i i : ℤ) : ℝ)| ≤ R
      simp only [Matrix.one_apply_eq,zsmul_eq_mul,mul_one,Int.cast_sub]
      exact (abs_sub _ _).trans ((add_le_add (hA i i) hu).trans_eq (by unfold R; ring))
    · have he : B i j = A i j := by
        unfold B
        rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_ne h,smul_zero,sub_zero]
      rw [he]
      exact (hA i j).trans (le_mul_of_one_le_left (zero_le_one.trans hT) (by simp))
  let s := Set.range B.row
  have hh : finrank ℚ (shortSpan s) ≤ n-1 := by
    have heig : Module.End.HasEigenvalue (A.map (Int.castRingHom ℚ)).toLin' (k:ℚ) := by
      rwa [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_toLin']
    obtain ⟨x,hx⟩ := heig.exists_hasEigenvector
    have he : A.map (Int.castRingHom ℚ) *ᵥ x = (k:ℚ) • x :=
      Module.End.mem_eigenspace_iff.mp hx.1
    have hker : (B.map (Int.castRingHom ℚ)) *ᵥ x = 0 := by
      have hm : B.map (Int.castRingHom ℚ) =
          A.map (Int.castRingHom ℚ) - (k:ℚ) • (1 : Mat n) := by
        ext i j
        change ((A i j - k * (1 : Matrix (Fin n) (Fin n) ℤ) i j : ℤ):ℚ) =
          (A i j:ℚ) - k * (1 : Mat n) i j
        by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
      rw [hm,Matrix.sub_mulVec,Matrix.smul_mulVec,one_mulVec,he,sub_self]
    have hne : shortSpan s ≠ ⊤ := by
      let g := dotProductBilin ℚ ℚ x
      have hu : shortSpan s ≤ LinearMap.ker g := by
        apply span_le.mpr
        rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
        change dotProduct x (castRatVec _ (B.row j)) = 0
        rw [dotProduct_comm]
        exact congrFun hker j
      intro hh
      rw [hh,top_le_iff,LinearMap.ker_eq_top] at hu
      apply hx.2
      funext i
      have hz := congrArg (fun f : (Fin n → ℚ) →ₗ[ℚ] ℚ => f (Pi.single i 1)) hu
      change dotProduct x (Pi.single i 1) = 0 at hz
      simpa using hz
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
    rw [finrank_top,finrank_pi,Fintype.card_fin] at hlt
    omega
  obtain ⟨t,ht,hu,hb',hd⟩ := shortSpan_extend s (Set.finite_range _) hR
    (by rintro _ ⟨i,rfl⟩ j; exact hb i j) hh (by omega)
  obtain ⟨v,hv,he⟩ := primitive_hyperplane_of_shortSpan ht (by omega) hd
  refine ⟨v,hv,?_,?_⟩
  · have hz : B *ᵥ v = 0 := by
      funext i
      apply (mem_hyperplane_section (v := v) (B.row i)).mp
      rw [mem_rationalSection,← he]
      exact subset_span ⟨B.row i,hu (Set.mem_range_self i),rfl⟩
    unfold B at hz
    rwa [Matrix.sub_mulVec,Matrix.smul_mulVec,one_mulVec,sub_eq_zero] at hz
  · unfold shortEigenConstant
    rw [mul_assoc]
    exact shortSpan_minimum (zero_le_one.trans hR) hb' hv hn he
set_option maxHeartbeats 1100000 in
theorem InRegion.short_eigenline {b : Body} {T : ℝ} (hn : 2 ≤ n) (hT : 1 ≤ T)
    {A : Mat n} (hA : InRegion b T A) {k : ℤ} (hk : A.charpoly.IsRoot (k : ℚ)) :
    ∃ v : Fin n → ℤ,PrimitiveVector v ∧ (integerLine v).map A.toLin' ≤ integerLine v ∧
      orthogonalLastMinimum v ≤ shortEigenConstant n * T ∧
      ‖euclideanIntVector v‖ ≤ (shortEigenConstant n * T)^(n-1) := by
  obtain ⟨B,hB⟩ := hA.integer_lift
  change B.map (Int.castRingHom ℚ) = A at hB
  subst A
  have hb (i j) : |(B i j:ℝ)| ≤ T := by
    obtain ⟨z,hz,hz'⟩ := hA.1 i j
    have hh : B i j = z := Int.cast_injective (α := ℚ) hz
    rwa [hh]
  obtain ⟨v,hv,he,hm,hh⟩ := short_eigenvector hn hT hb hk
  rw [hv.hyperplane_height] at hh
  exact ⟨v,hv,(hv.line_map_le B).mpr ⟨k,he⟩,hm,hh⟩
end
end Matrices
namespace Matrices
open Matrix Module Submodule Polynomial Finset
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem PrimitiveVector.line_eq_pm {v w : Fin n → ℤ} (hv : PrimitiveVector v)
    (hw : PrimitiveVector w) (h : integerLine v = integerLine w) :
    w = v ∨ w = -v := by
  have hh : castRatVec (Fin n) w ∈ integerLine v := by rw [h]; exact mem_span_singleton_self _
  obtain ⟨q,hq⟩ := mem_span_singleton.mp hh
  obtain ⟨m,_,hm⟩ := hv.integral_multiple w hq
  obtain ⟨u,hu⟩ := hw
  have he : m * (∑ i,u i*v i) = 1 := by
    rw [Finset.mul_sum,← hu,hm]
    apply Finset.sum_congr rfl
    intro i _
    change m * (u i * v i) = u i * (m * v i)
    ring
  rcases Int.eq_one_or_neg_one_of_mul_eq_one he with hm'|hm' <;> simp [hm,hm']
set_option maxHeartbeats 1100000 in
theorem integerLine_neg (v : Fin n → ℤ) : integerLine (-v) = integerLine v := by
  rw [integerLine,integerLine,map_neg,← neg_one_smul ℚ (castRatVec _ v),span_singleton_smul_eq (by simp)]
set_option maxHeartbeats 1100000 in
theorem integerHyperplane_neg (v : Fin n → ℤ) : integerHyperplane (-v) = integerHyperplane v := by
  ext x
  simp [mem_integerHyperplane,Finset.sum_neg_distrib]
set_option maxHeartbeats 1100000 in
theorem intVector_finite (n : ℕ) (R : ℝ) :
    {v : Fin n → ℤ | ‖euclideanIntVector v‖ ≤ R}.Finite := by
  have h : (Set.univ.pi (fun _ : Fin n => Set.Icc (-⌊R⌋) ⌊R⌋)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  apply h.subset
  intro v hv i _
  have hm := PiLp.norm_apply_le (euclideanIntVector v) i
  rw [Real.norm_eq_abs,show euclideanIntVector v i = (v i : ℝ) from castRealVec_apply v i] at hm
  have hu := hm.trans (show ‖euclideanIntVector v‖ ≤ R from hv)
  exact ⟨by rw [_root_.neg_le,Int.le_floor,Int.cast_neg]; exact (neg_le_abs _).trans hu,
    Int.le_floor.mpr ((le_abs_self _).trans hu)⟩
set_option maxHeartbeats 1100000 in
def lineCutoffVectors (n : ℕ) (T : ℝ) : Finset (Fin n → ℤ) :=
  ((intVector_finite n ((shortEigenConstant n * T)^(n-1))).subset
    (show {v : Fin n → ℤ | PrimitiveVector v ∧ orthogonalLastMinimum v ≤ shortEigenConstant n*T ∧
        ‖euclideanIntVector v‖ ≤ (shortEigenConstant n * T)^(n-1)} ⊆ _ from
      fun _ h => h.2.2)).toFinset
set_option maxHeartbeats 1100000 in
@[simp] theorem mem_lineCutoffVectors {T : ℝ} {v : Fin n → ℤ} :
    v ∈ lineCutoffVectors n T ↔ PrimitiveVector v ∧ orthogonalLastMinimum v ≤ shortEigenConstant n*T ∧
        ‖euclideanIntVector v‖ ≤ (shortEigenConstant n * T)^(n-1) := Set.Finite.mem_toFinset _
set_option maxHeartbeats 1100000 in
def linePres (v : Fin n → ℤ) (A : Mat n) : Prop :=
  (integerLine v).map A.toLin' ≤ integerLine v
set_option maxHeartbeats 1100000 in
theorem linePres.eigen {b : Body} {T : ℝ} {A : Mat n} (ha : InRegion b T A)
    {v : Fin n → ℤ} (hv : PrimitiveVector v) (h : linePres v A) :
    ∃ k : ℤ,A.charpoly.IsRoot (k : ℚ) := by
  have hx : castRatVec (Fin n) v ≠ 0 :=
    fun he => hv.ne_zero (castRatVec_injective (he.trans (map_zero _).symm))
  have hm : A.toLin' (castRatVec _ v) ∈ integerLine v := h ⟨_,mem_span_singleton_self _,rfl⟩
  obtain ⟨c,hc⟩ := mem_span_singleton.mp hm
  have hy : Module.End.HasEigenvector A.toLin' c (castRatVec _ v) :=
    ⟨Module.End.mem_eigenspace_iff.mpr hc.symm,hx⟩
  have he : Module.End.HasEigenvalue A.toLin' c := (Submodule.ne_bot_iff _).mpr ⟨_,hy⟩
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_toLin'] at he
  obtain ⟨k,rfl⟩ := ha.integer_of_charpoly_root he
  exact ⟨k,he⟩
set_option maxHeartbeats 1100000 in
def lineFamily (b : Body) (T : ℝ) (v : Fin n → ℤ) (P : Mat n → Prop) : Finset (Mat n) :=
  family b T fun A => linePres v A ∧ P A
set_option maxHeartbeats 1100000 in
def eigenFamily (n : ℕ) (b : Body) (T : ℝ) :=
  family b T (fun A : Mat n => ∃ k : ℤ,A.charpoly.IsRoot (k:ℚ))
set_option maxHeartbeats 1100000 in
open scoped Classical in
def lineFiber (T : ℝ) (A : Mat n) := (lineCutoffVectors n T).filter (fun v => linePres v A)
set_option maxHeartbeats 1100000 in
open scoped Classical in
theorem lineFamily_sum (b : Body) (T : ℝ) (P : Mat n → Prop) :
    ∑ v ∈ lineCutoffVectors n T,(lineFamily b T v P).card =
      ∑ A ∈ eigenFamily n b T,if P A then (lineFiber T A).card else 0 := by
  classical
  have he (v : Fin n → ℤ) (hv : v ∈ lineCutoffVectors n T) :
      lineFamily b T v P = (eigenFamily n b T).filter fun A => linePres v A ∧ P A := by
    ext A
    simp only [lineFamily,eigenFamily,mem_family,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,h.2.1.eigen h.1 (mem_lineCutoffVectors.mp hv).1⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  calc
    _ = ∑ v ∈ lineCutoffVectors n T,∑ A ∈ eigenFamily n b T,
          if linePres v A ∧ P A then 1 else (0:ℕ) := by
      apply sum_congr rfl
      intro v hv
      rw [he v hv,← Finset.sum_filter]
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro A _
      by_cases h : P A
      · simp only [h,and_true,ite_true,← Finset.sum_filter]
        simp [lineFiber]
      · simp [h]
set_option maxHeartbeats 1100000 in
theorem lineFiber_card {T : ℝ} (hn : 3 ≤ n) (hT : 1 ≤ T)
    {b : Body} {A : Mat n} (ha : A ∈ eigenFamily n b T) :
    2 ≤ (lineFiber T A).card ∧ (FullLineGalois n A.charpoly → (lineFiber T A).card = 2) := by
  classical
  obtain ⟨ha,k,hk⟩ := mem_family.mp ha
  obtain ⟨v,hv,he,hm,hl⟩ := ha.short_eigenline (by omega) hT hk
  have hne : v ≠ -v := by
    intro hh
    apply hv.ne_zero
    funext i
    have h : v i = -v i := congrFun hh i
    change v i = 0
    omega
  have hsub : ({v,-v} : Finset _) ⊆ lineFiber T A := by
    have hv' : v ∈ lineFiber T A := mem_filter.mpr ⟨mem_lineCutoffVectors.mpr ⟨hv,hm,hl⟩,he⟩
    have hn' : -v ∈ lineFiber T A := by
      apply mem_filter.mpr
      refine ⟨mem_lineCutoffVectors.mpr ⟨hv.neg,?_,?_⟩,?_⟩
      · rw [orthogonalLastMinimum,integerHyperplane_neg]; exact hm
      · simpa only [euclideanIntVector,map_neg,norm_neg] using hl
      · simpa only [linePres,integerLine_neg] using he
    exact insert_subset hv' (singleton_subset_iff.mpr hn')
  have hc : ({v,-v} : Finset _).card = 2 := by simp [hne]
  refine ⟨hc.symm.trans_le (card_le_card hsub),fun hg => ?_⟩
  have hr {u : Fin n → ℤ} (hu : PrimitiveVector u) : finrank ℚ (integerLine u) = 1 :=
    finrank_span_singleton (fun h => hu.ne_zero (castRatVec_injective (h.trans (map_zero _).symm)))
  have heq : lineFiber T A = {v,-v} := by
    apply Finset.Subset.antisymm _ hsub
    intro w hw
    obtain ⟨hw',hw''⟩ := mem_filter.mp hw
    have hp := (mem_lineCutoffVectors.mp hw').1
    have hl := (hg.unique_line hn).unique (y₁ := integerLine v) (y₂ := integerLine w)
      ⟨hr hv,he⟩ ⟨hr hp,hw''⟩
    simpa using hv.line_eq_pm hp hl
  rwa [heq]
set_option maxHeartbeats 1100000 in
theorem eigenvalue_sandwich (b : Body) {T : ℝ} (hn : 3 ≤ n) (hT : 1 ≤ T) :
    let I := ∑ v ∈ lineCutoffVectors n T,(lineFamily b T v (fun _ => True)).card
    let B := ∑ v ∈ lineCutoffVectors n T,
      (lineFamily b T v (fun A => ¬FullLineGalois n A.charpoly)).card
    2 * eigenvalueCount n b T ≤ I ∧ I ≤ 2 * eigenvalueCount n b T + B := by
  classical
  dsimp only
  rw [lineFamily_sum,lineFamily_sum]
  have hh : 2 * eigenvalueCount n b T = ∑ _A ∈ eigenFamily n b T,2 := by
    simp [eigenvalueCount,eigenFamily,mul_comm]
  rw [hh,← Finset.sum_add_distrib]
  refine ⟨sum_le_sum (fun _ ha => by simpa only [if_true] using (lineFiber_card hn hT ha).1),sum_le_sum ?_⟩
  intro A ha
  by_cases hg : FullLineGalois n A.charpoly
  · simp [hg,(lineFiber_card hn hT ha).2 hg]
  · simp [hg]
end
end Matrices
namespace Matrices
open Matrix Module Submodule Polynomial Finset Real
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
def lineFamilyZ (b : Body) (T : ℝ) (P : Mat n → Prop) (v : Fin n → ℤ) :=
  {A : Matrix (Fin n) (Fin n) ℤ | A.map (Int.castRingHom ℚ) ∈ lineFamily b T v P}
set_option maxHeartbeats 1100000 in
theorem mem_lineFamilyZ {b : Body} {T : ℝ} {P : Mat n → Prop} {v : Fin n → ℤ}
    (hv : PrimitiveVector v) {A : Matrix (Fin n) (Fin n) ℤ} :
    A ∈ lineFamilyZ b T P v ↔ InRegion b T (A.map (Int.castRingHom ℚ)) ∧
      (∃ k : ℤ,A *ᵥ v = k • v) ∧ P (A.map (Int.castRingHom ℚ)) := by
  rw [← hv.line_map_le]
  exact mem_family
set_option maxHeartbeats 1100000 in
theorem lineFamilyZ_card (b : Body) (T : ℝ) (P : Mat n → Prop) (v : Fin n → ℤ) :
    (lineFamilyZ b T P v).ncard = (lineFamily b T v P).card := by
  let f (A : Matrix (Fin n) (Fin n) ℤ) := A.map (Int.castRingHom ℚ)
  have hi : Function.Injective f := by
    intro A B he
    ext i j
    exact Int.cast_injective (α := ℚ) (congrArg (fun M : Mat n => M i j) he)
  have he : f '' lineFamilyZ b T P v = (lineFamily b T v P : Set (Mat n)) := by
    ext A
    constructor
    · rintro ⟨_,h,rfl⟩; exact h
    · intro h
      obtain ⟨B,hB⟩ := (mem_family.mp h).1.integer_lift
      change f B = A at hB
      exact ⟨B,show f B ∈ lineFamily b T v P from hB.symm ▸ h,hB⟩
  rw [← Set.ncard_image_of_injective _ hi,he,Set.ncard_coe_finset]
set_option maxHeartbeats 1100000 in
theorem lineFamilyZ_frob {b : Body} {T : ℝ} (ht : 0 ≤ T) {P : Mat n → Prop} {v : Fin n → ℤ}
    (hv : PrimitiveVector v) {A : Matrix (Fin n) (Fin n) ℤ} (ha : A ∈ lineFamilyZ b T P v) :
    frob (A.map (Int.castRingHom ℝ)) ≤ n*T := by
  have hh := (mem_lineFamilyZ hv).mp ha
  have he (i j) : |(A.map (Int.castRingHom ℝ)) i j| ≤ T := by
    obtain ⟨z,hz,hz'⟩ := hh.1.1 i j
    have hu : A i j = z := Int.cast_injective (α := ℚ) hz
    exact (show |(A i j : ℝ)| ≤ T by rwa [hu])
  simpa only [Fintype.card_fin,← sq,Real.sqrt_sq (Nat.cast_nonneg _)] using frob_le_of_entries ht he
set_option maxHeartbeats 1100000 in
theorem lineFamily_shell_count {T R Y C : ℝ} (hn : 2 ≤ n) (hC : 0 ≤ C)
    (ht : 0 ≤ T) (hr : 0 < R) (V : Finset (Fin n → ℤ)) (hcard : (V.card:ℝ) ≤ R^n*Y)
    (hv : ∀ v ∈ V,PrimitiveVector v) (hV : ∀ v ∈ V,R ≤ ‖euclideanIntVector v‖)
    (hM : ∀ v ∈ V,orthogonalLastMinimum v ≤ C*T)
    (b : Body) (P : Mat n → Prop) :
    (∑ v ∈ V, ((lineFamily b T v P).card : ℝ)) ≤
      lineMatrixCost n C * ((n:ℝ)*T)^(n^2-n+1) * Y := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hM' (v) (h : v ∈ V) := (hM v h).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ht hn') hC)
  simp_rw [← lineFamilyZ_card]
  exact line_shell_count hn hC (by positivity) hr V hcard hv hV hM' (lineFamilyZ b T P)
    (fun v h _ ha => ((mem_lineFamilyZ (hv v h)).mp ha).2.1)
    (fun v h _ ha => lineFamilyZ_frob ht (hv v h) ha)
end
end Matrices
namespace Matrices
open Matrix Module Submodule Polynomial Finset Real
noncomputable section
set_option maxHeartbeats 1100000 in
def badLineFamily (b : Body) (T : ℝ) {n : ℕ} (v : Fin n → ℤ) :=
  lineFamily b T v (fun A => ¬FullLineGalois n A.charpoly)
set_option maxHeartbeats 1100000 in
theorem badLineFamily_shell_split {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S T ρ R : ℝ}, 0 < S → 0 ≤ ρ → 1 ≤ R → ρ*S ≤ T →
      lineThreshold n ≤ log S →
      ∀ V : Finset (Fin n → ℤ),
      (∀ v ∈ V, PrimitiveVector v) →
      (∀ v ∈ V, R ≤ ‖euclideanIntVector v‖ ∧ ‖euclideanIntVector v‖ ≤ 2*R) →
      (∀ v ∈ V, orthogonalLastMinimum v ≤ C*T) →
      ∀ b : Body,
      (∑ v ∈ V, ((badLineFamily b T v).card : ℝ)) ≤
        5^n * lineSieveCost n * ((n:ℝ)*T)^(n^2-n+1) * exp (-c * sqrt (log S)) +
        lineMatrixCost n C * ((n:ℝ)*T)^(n^2-n+1) *
          ((V.filter (fun v => ρ * sqrt S < orthogonalLastMinimum v)).card / R^n : ℝ) := by
  obtain ⟨c,hc,h⟩ := bad_line_shell_split hn hC
  refine ⟨c,hc,fun {S T ρ R} hS hρ hR ht hl V hv hV hM b => ?_⟩
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have ht' := (mul_nonneg hρ hS.le).trans ht
  have hu := le_mul_of_one_le_left ht' hn'
  have hM' (v) (h : v ∈ V) := (hM v h).trans (mul_le_mul_of_nonneg_left hu hC)
  unfold badLineFamily
  simp_rw [← lineFamilyZ_card]
  exact h hS hρ hR (ht.trans hu) hl V hv hV hM' (lineFamilyZ b T (fun A => ¬FullLineGalois n A.charpoly))
    (fun v h _ ha => ((mem_lineFamilyZ (hv v h)).mp ha).2.1)
    (fun v h _ ha => lineFamilyZ_frob ht' (hv v h) ha)
    (fun v h _ ha => ((mem_lineFamilyZ (hv v h)).mp ha).2.2)
end
end Matrices
namespace Matrices
open Matrix Submodule
noncomputable section
set_option maxHeartbeats 1100000 in
theorem flagLevel_line {m : Fin 2 → ℕ} (hm : m 0 = 1) :
    flagLevel m = lineLevel (∑ i,m i) := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp ((flagLevel_fiber m 0).trans hm)
  have he (j) : flagLevel m j = 0 ↔ j = i := by
    simpa using Finset.ext_iff.mp hi j
  have hn : 0 < ∑ i,m i := by rw [Fin.sum_univ_two,hm];omega
  let k : Fin (∑ i,m i) := ⟨0,hn⟩
  have hki : k = i := (he k).mp (le_antisymm ((flagLevel_mono m
    (show k ≤ i from Nat.zero_le _)).trans_eq ((he i).mpr rfl)) (Fin.zero_le _))
  subst i
  funext j
  unfold lineLevel
  split
  · rename_i h; exact (he j).mpr (Fin.ext h)
  · rename_i h
    have hu : flagLevel m j ≠ 0 := mt (he j).mp (fun hj => h (congrArg Fin.val hj))
    omega
end
end Matrices
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem line_cell_error {d : ℕ} (hd : 0 < d) {r V T H N : ℝ} (hr : 0 ≤ r)
    (hv : 0 ≤ V) (ht : 0 < T) (hh : 0 < H) (hn : 0 ≤ N)
    (hl : r ≤ T → (T-r)^d * V ≤ N*H) (hu : N*H ≤ (T+2*r)^d * V) :
    |N - T^d * V / H| ≤ ((2*r*d) * (T+2*r)^(d-1)) * V / H := by
  let L := max 0 (T-r)
  have hlo : L^d * V ≤ N*H := by
    rcases le_total r T with h|h
    · simpa only [L,max_eq_right (sub_nonneg.mpr h)] using hl h
    · rw [show L = 0 from max_eq_left (sub_nonpos.mpr h),zero_pow hd.ne',zero_mul]
      exact mul_nonneg hn hh.le
  have he (x : ℝ) (hx : 0 ≤ x) (hb : |x-T| ≤ 2*r) :
      |x^d * V/H - T^d * V/H| ≤ ((2*r*d) * (T+2*r)^(d-1)) * V / H := by
    have hm : max |x| |T| ≤ T + 2*r := by
      rw [abs_of_nonneg hx,abs_of_pos ht,max_le_iff]
      constructor <;> linarith [(abs_le.mp hb).2]
    rw [← sub_div,← sub_mul,abs_div,abs_of_pos hh,abs_mul,abs_of_nonneg hv]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((abs_pow_sub_pow_le x T d).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
        (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hm _)
        (pow_nonneg (le_max_of_le_left (abs_nonneg _)) _) (by positivity))) hv) hh.le
  have hx : |L-T| ≤ 2*r := by
    have h₁ : T-r ≤ L := le_max_right _ _
    have h₂ : L ≤ T := max_le ht.le (sub_le_self _ hr)
    rw [abs_le]
    constructor <;> linarith
  have hy : |(T+2*r)-T| ≤ 2*r := by rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]
  exact abs_le.mpr ⟨(abs_le.mp (he L (le_max_left _ _) hx)).1.trans
    (sub_le_sub ((div_le_iff₀ hh).mpr hlo) le_rfl),
    (sub_le_sub ((le_div_iff₀ hh).mpr hu) le_rfl).trans
      (abs_le.mp (he (T+2*r) (by positivity) hy)).2⟩
end Matrices
namespace Matrices
open Matrix Module Submodule MeasureTheory Metric Real
noncomputable section
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem lineFamily_chart_card (l : Fin n → Fin 2) (γ : GL (Fin n) ℤ)
    (v : Fin n → ℤ) (hv : PrimitiveVector v)
    (hγ : ∀ A : Matrix (Fin n) (Fin n) ℤ,
      (∃ m : ℤ,A *ᵥ v = m • v) ↔ ∀ i j,l j < l i → ((γ⁻¹).val * A * γ.val) i j = 0)
    (b : Body) (T : ℝ) :
    (sectionCosetSet l γ b T 0 1).ncard = (lineFamily b T v (fun _ => True)).card := by
  let f (z : FlagEntry l → ℤ) := (flagIntMatrix l γ z).map (Int.castRingHom ℚ)
  have hi : Function.Injective f := by
    intro x y he
    apply flagIntMatrix_injective l γ
    ext i j
    exact Int.cast_injective (α := ℚ) (congrArg (fun M : Mat n => M i j) he)
  have hu : f '' sectionCosetSet l γ b T 0 1 =
      (lineFamily b T v (fun _ => True) : Set (Mat n)) := by
    ext A
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine mem_family.mpr ⟨?_,(hv.line_map_le _).mpr ((hγ _).mpr ?_),trivial⟩
      · simpa only [sectionCosetSet,Set.mem_ofPred_eq,one_smul,zero_add] using hz
      · intro i j hij
        simp only [flagIntMatrix, ← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
        simp only [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
        simp [entryMat,hij.not_ge]
    · intro h
      obtain ⟨ha,hv',_⟩ := mem_family.mp h
      obtain ⟨Y,hY⟩ := ha.integer_lift
      change Y.map (Int.castRingHom ℚ) = A at hY
      subst A
      have hh := flagIntMatrix_conjugatedEntry l γ Y ((hγ Y).mp ((hv.line_map_le Y).mp hv'))
      exact ⟨conjugatedEntry l γ Y,by simpa only [sectionCosetSet,Set.mem_ofPred_eq,one_smul,zero_add,hh]
        using ha,by unfold f; rw [hh]⟩
  rw [← Set.ncard_image_of_injective _ hi,hu,Set.ncard_coe_finset]
set_option maxHeartbeats 1100000 in
theorem lineFamily_mono (b : Body) (v : Fin n → ℤ) {S T : ℝ} (hs : 0 ≤ S) (hst : S ≤ T) :
    (lineFamily b S v (fun _ => True)).card ≤ (lineFamily b T v (fun _ => True)).card := by
  apply Finset.card_le_card
  intro A h
  obtain ⟨ha,hv⟩ := mem_family.mp h
  refine mem_family.mpr ⟨⟨?_,fun hb => (ha.2 hb).trans (pow_le_pow_left₀ hs hst 2)⟩,hv⟩
  intro i j
  obtain ⟨z,hz,hh⟩ := ha.1 i j
  exact ⟨z,hz,hh.trans hst⟩
end
end Matrices
namespace Matrices
open Matrix Module Submodule MeasureTheory Metric Real
noncomputable section
set_option maxHeartbeats 1100000 in
theorem single_line_estimate {n : ℕ} (hn : 2 ≤ n) (m : Fin 2 → ℕ)
    (hm : m 0 = 1) (hs : ∑ i,m i = n)
    (v : Fin n → ℤ) (hv : PrimitiveVector v) (b : Body) {T : ℝ} (ht : 0 < T) :
    let D : ℕ := n^2-n+1
    let V := lineVolume b v
    let H := ‖euclideanIntVector v‖^n
    let N := ((lineFamily b T v (fun _ => True)).card : ℝ)
    let r := lineCellFactor n * orthogonalLastMinimum v
    |N - T^D * V / H| ≤ ((2*r*D) * (T+2*r)^(D-1)) * V / H := by
  subst n
  let F : Fin 1 → RatSpace (∑ i,m i) := fun _ => integerLine v
  obtain ⟨γ,hγ,ha⟩ := line_flag_coordinates m hm hv
  let R := qrUpper (integralGLMap _ γ).val
  let A := flagEntryTransport (flagLevel m) R R⁻¹
  have hn' : 1 + m 1 = ∑ i,m i := by rw [Fin.sum_univ_two,hm]
  have hdet : |LinearMap.det A.toEuclideanLin| = ‖euclideanIntVector v‖^(∑ i,m i) := by
    rw [toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin]
    apply (flagEntry_chain_det m γ (flagExtension F) hγ).trans
    rw [chainHeight,Fintype.prod_unique]
    change rationalHeight (flagExtension F (Fin.succ (0:Fin 1)).val) ^ (m 0 + m 1) = _
    rw [flagExtension_inner,show F 0 = integerLine v by rfl,hv.line_height,hm,hn']
  have hp : 0 < ‖euclideanIntVector v‖ := (rationalHeight_pos _).trans_eq hv.line_height
  have hu := abs_ne_zero.mp (hdet.trans_ne (pow_pos hp _).ne')
  let e := (A.toEuclideanLin.equivOfDetNeZero hu).toContinuousLinearEquiv
  have he (z) : ‖e (intPoint z)‖ =
      frob ((flagIntMatrix (flagLevel m) γ z).map (Int.castRingHom ℝ)) :=
    (flagIntMatrix_norm (flagLevel_mono m) γ z).symm
  have hr := line_entry_radius hn hv _ γ ha e he
  rw [line_entry_card m hm] at hr
  have hw : span ℚ ((fun j k => (γ k j : ℚ)) '' {j | flagLevel m j = 0}) = integerLine v := by
    have hh := hγ (Fin.succ (0:Fin 1)).castSucc
    have hs' : {j | (flagLevel m j).val < (Fin.succ (0:Fin 1)).castSucc.val} =
        {j | flagLevel m j = 0} := by
      ext j
      change (flagLevel m j).val < 1 ↔ flagLevel m j = 0
      omega
    rw [hs'] at hh
    exact hh.trans (flagExtension_inner F 0)
  intro D V H N r
  let w := latticeCellRadius (entryLattice e)
  have hw' : 0 ≤ w := latticeCellRadius_nonneg _
  have hr' : 0 ≤ r := hw'.trans hr
  have hc : |LinearMap.det e.toLinearMap| = H := hdet
  have hv' : 0 ≤ V := sectionVolume_nonneg _ _ _
  have hx (t : ℝ) (ht' : 0 < t) (hwt : w ≤ t) :
      (t-w)^D * V ≤ ((lineFamily b t v (fun _ => True)).card : ℝ)*H ∧
      ((lineFamily b t v (fun _ => True)).card : ℝ)*H ≤ (t+w)^D * V := by
    have hu := section_coset_sandwich (flagLevel m) (flagLevel_mono m) γ (integerLine v) hw
      e rfl b 0 (q := 1) (by decide) ht' (by simpa using hwt)
    dsimp only at hu
    rw [lineFamily_chart_card _ _ _ hv ha,line_entry_card m hm,hc] at hu
    simp only [Nat.cast_one,one_mul,one_pow] at hu
    have heq : sectionVolume (flagLevel m) b (euclideanSpan (integerLine v)) = V :=
      congrArg (fun l => sectionVolume l b (euclideanSpan (integerLine v))) (flagLevel_line hm)
    rw [heq] at hu
    exact hu.2
  apply line_cell_error (by unfold D;omega) hr' hv' ht (pow_pos hp _) (Nat.cast_nonneg _)
  · intro h
    refine le_trans ?_ (hx T ht (le_trans hr h)).1
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr h)
      (sub_le_sub_left hr T) D) hv'
  · have hh := hx (T+r) (by positivity) (le_trans hr (le_add_of_nonneg_left ht.le))
    refine le_trans ?_ (hh.2.trans ?_)
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (lineFamily_mono b v ht.le (le_add_of_nonneg_right hr'))) (pow_pos hp _).le
    · have hwr : w ≤ r := hr
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) D) hv'
end
end Matrices
namespace Matrices
open Matrix Module Submodule MeasureTheory Metric Real
noncomputable section
set_option maxHeartbeats 1100000 in
def lineErrorConstant (n : ℕ) :=
  let D : ℕ := n^2-n+1
  2*lineCellFactor n*D*(1+2*lineCellFactor n*shortEigenConstant n)^(D-1) *
    volume.real (closedBall (0 : SectionSpace (lineLevel n)) (n+1:ℝ))
set_option maxHeartbeats 1100000 in
theorem lineErrorConstant_nonneg (n : ℕ) : 0 ≤ lineErrorConstant n := by
  have := lineCellFactor_nonneg n
  unfold lineErrorConstant shortEigenConstant
  positivity
set_option maxHeartbeats 1100000 in
theorem lineFamily_volume_error {n : ℕ} (hn : 2 ≤ n) {v : Fin n → ℤ}
    (hv : PrimitiveVector v) (b : Body) {T : ℝ} (ht : 0 < T)
    (hm : orthogonalLastMinimum v ≤ shortEigenConstant n*T) :
    |((lineFamily b T v (fun _ => True)).card : ℝ) -
        T^(n^2-n+1) * lineVolume b v / ‖euclideanIntVector v‖^n| ≤
      lineErrorConstant n * T^(n^2-n) * orthogonalLastMinimum v / ‖euclideanIntVector v‖^n := by
  have hs : ∑ i,lineSizes n i = n := by
    rw [Fin.sum_univ_two]
    change 1 + (n-1) = n
    omega
  have hh := single_line_estimate hn (lineSizes n) rfl hs v hv b ht
  have hc := lineCellFactor_nonneg n
  have hp : 0 ≤ orthogonalLastMinimum v := zero_le_one.trans
    (one_le_section_successive _ (by rw [hv.hyperplane_finrank];omega))
  have hk : 0 ≤ shortEigenConstant n := by unfold shortEigenConstant;positivity
  have hu : T + 2 * (lineCellFactor n * orthogonalLastMinimum v) ≤
      (1+2*lineCellFactor n*shortEigenConstant n)*T := by
    linarith [mul_le_mul_of_nonneg_left hm hc]
  have hv' : lineVolume b v ≤
      volume.real (closedBall (0 : SectionSpace (lineLevel n)) (n+1:ℝ)) :=
    (le_abs_self _).trans (sectionVolume_bound _ _ _)
  have he : 0 ≤ lineVolume b v := sectionVolume_nonneg _ _ _
  refine hh.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    hu (n^2-n)) (show 0 ≤ 2*(lineCellFactor n*orthogonalLastMinimum v)*
      ((n^2-n+1:ℕ):ℝ) by positivity)) hv' he (by positivity)).trans_eq ?_
  simp only [lineErrorConstant, Nat.add_sub_cancel]
  rw [mul_pow]
  ring
end
end Matrices
namespace Matrices
open Real Finset
noncomputable section
set_option maxHeartbeats 1100000 in
def lineDyadicIndex (R : ℝ) := Nat.log 2 ⌊R⌋₊
set_option maxHeartbeats 1100000 in
theorem lineDyadicIndex_bounds {R : ℝ} (hR : 1 ≤ R) :
    (2:ℝ)^lineDyadicIndex R ≤ R ∧ R < 2*(2:ℝ)^lineDyadicIndex R := by
  have hp : 0 < ⌊R⌋₊ := Nat.floor_pos.mpr hR
  have h := (Nat.cast_le (α := ℝ)).mpr (Nat.pow_log_le_self 2 hp.ne')
  push_cast at h
  have he : R < (((2:ℕ)^(Nat.log 2 ⌊R⌋₊).succ : ℕ) : ℝ) :=
    (Nat.lt_floor_add_one R).trans_le (by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊R⌋₊))
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ,mul_comm] at he
  exact ⟨h.trans (Nat.floor_le (zero_le_one.trans hR)),he⟩
variable {n : ℕ}
set_option maxHeartbeats 1100000 in
def lineShell (V : Finset (Fin n → ℤ)) (j : ℕ) :=
  V.filter fun v => lineDyadicIndex ‖euclideanIntVector v‖ = j
set_option maxHeartbeats 1100000 in
theorem lineShell_bounds {V : Finset (Fin n → ℤ)} (hv : ∀ v ∈ V,PrimitiveVector v)
    {j : ℕ} {v : Fin n → ℤ} (h : v ∈ lineShell V j) :
    (2:ℝ)^j ≤ ‖euclideanIntVector v‖ ∧ ‖euclideanIntVector v‖ < 2*(2:ℝ)^j := by
  obtain ⟨hu,rfl⟩ := mem_filter.mp h
  exact lineDyadicIndex_bounds ((one_le_rationalHeight _).trans_eq (hv v hu).line_height)
set_option maxHeartbeats 1100000 in
theorem lineShell_sum (V : Finset (Fin n → ℤ)) {X : ℝ}
    (hX : ∀ v ∈ V,‖euclideanIntVector v‖ ≤ X) (f : (Fin n → ℤ) → ℝ) :
    (∑ v ∈ V,f v) = ∑ j ∈ range (lineDyadicIndex X + 1),∑ v ∈ lineShell V j,f v := by
  exact (Finset.sum_fiberwise_of_maps_to (g := fun v => lineDyadicIndex ‖euclideanIntVector v‖)
    (t := range (lineDyadicIndex X + 1)) (s := V)
    (fun v h => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      (Nat.floor_mono (hX v h))))) f).symm
set_option maxHeartbeats 1100000 in
def lineRho (n j : ℕ) := ((2:ℝ)^j)^((1:ℝ)/((n-1 : ℕ):ℝ))
set_option maxHeartbeats 1100000 in
theorem lineRho_sum {n : ℕ} (hn : 2 ≤ n) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Y : ℝ}, 0 < Y → ∀ {J : ℕ},(2:ℝ)^J ≤ Y^(n-1) →
      (∑ j ∈ range (J+1),lineRho n j) ≤ B*Y := by
  let d := ((n-1:ℕ):ℝ)
  let a := (2:ℝ)^((1:ℝ)/d)
  have hd : 0 < d := Nat.cast_pos.mpr (by omega)
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) (by positivity)
  have hp := sub_pos.mpr ha
  have he (j) : lineRho n j = a^j := by
    unfold lineRho a d
    rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]
  refine ⟨a/(a-1),div_pos (zero_lt_one.trans ha) hp,fun {Y} hy {J} hJ => ?_⟩
  have hh : a^J ≤ Y := by
    rw [← he,lineRho]
    refine (Real.rpow_le_rpow (by positivity) hJ (by positivity : 0 ≤ (1:ℝ)/d)).trans_eq ?_
    rw [← Real.rpow_natCast_mul hy.le,show ((n-1:ℕ):ℝ)*(1/d)=1 by change d*(1/d)=1;field_simp,
      Real.rpow_one]
  simp_rw [he]
  rw [geom_sum_eq ha.ne',pow_succ,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by nlinarith) hp.le
end
end Matrices
namespace Matrices
open Matrix Module Submodule MeasureTheory Metric Real
noncomputable section
set_option maxHeartbeats 1100000 in
def restoredLineCost (n : ℕ) := lineErrorConstant n +
    volume.real (closedBall (0 : SectionSpace (lineLevel n)) (n+1:ℝ))
set_option maxHeartbeats 1100000 in
theorem restoredLineCost_nonneg (n : ℕ) : 0 ≤ restoredLineCost n :=
  add_nonneg (lineErrorConstant_nonneg n) measureReal_nonneg
set_option maxHeartbeats 1100000 in
theorem one_le_shortEigenConstant {n : ℕ} (hn : 2 ≤ n) : 1 ≤ shortEigenConstant n := by
  apply one_le_mul_of_one_le_of_one_le _ (by simp)
  have hh : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hh
set_option maxHeartbeats 1100000 in
theorem restoredLine_error {n : ℕ} (hn : 2 ≤ n) {v : Fin n → ℤ}
    (hv : PrimitiveVector v) (b : Body) {T : ℝ} (ht : 0 < T) :
    |(if orthogonalLastMinimum v ≤ shortEigenConstant n * T then
        ((lineFamily b T v (fun _ => True)).card : ℝ) else 0) -
        T^(n^2-n+1) * (lineVolume b v / ‖euclideanIntVector v‖^n)| ≤
      restoredLineCost n * T^(n^2-n) * orthogonalLastMinimum v / ‖euclideanIntVector v‖^n := by
  have hp : 0 ≤ orthogonalLastMinimum v := zero_le_one.trans
    (one_le_section_successive _ (by rw [hv.hyperplane_finrank];omega))
  have hk : 0 ≤ lineVolume b v := sectionVolume_nonneg _ _ _
  rw [← mul_div_assoc]
  split
  · rename_i h
    have hu : lineErrorConstant n ≤ restoredLineCost n := le_add_of_nonneg_right measureReal_nonneg
    exact (lineFamily_volume_error hn hv b ht h).trans (by gcongr)
  · rename_i h
    have hu : T ≤ orthogonalLastMinimum v :=
      (le_mul_of_one_le_left ht.le (one_le_shortEigenConstant hn)).trans (lt_of_not_ge h).le
    have hv' : lineVolume b v ≤ restoredLineCost n :=
      ((le_abs_self _).trans (sectionVolume_bound _ _ _)).trans
        (le_add_of_nonneg_left (lineErrorConstant_nonneg _))
    rw [zero_sub,abs_neg,abs_of_nonneg (by positivity),pow_succ]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := restoredLineCost_nonneg n
    rw [mul_comm _ (lineVolume b v),← mul_assoc]
    gcongr
set_option maxHeartbeats 1100000 in
theorem lineShell_error {n : ℕ} (hn : 2 ≤ n) (b : Body) {T R : ℝ} (ht : 0 < T) (hr : 0 < R)
    (V : Finset (Fin n → ℤ)) (hv : ∀ v ∈ V,PrimitiveVector v)
    (hV : ∀ v ∈ V,R ≤ ‖euclideanIntVector v‖) :
    (∑ v ∈ V, |(if orthogonalLastMinimum v ≤ shortEigenConstant n * T then
        ((lineFamily b T v (fun _ => True)).card : ℝ) else 0) -
        T^(n^2-n+1) * (lineVolume b v / ‖euclideanIntVector v‖^n)|) ≤
      restoredLineCost n * T^(n^2-n) * (∑ v ∈ V,orthogonalLastMinimum v) / R^n := by
  have hc := restoredLineCost_nonneg n
  rw [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_le_sum fun v h => (restoredLine_error hn (hv v h) b ht).trans ?_
  have hp : 0 ≤ orthogonalLastMinimum v := zero_le_one.trans
    (one_le_section_successive _ (by rw [(hv v h).hyperplane_finrank];omega))
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hr.le (hV v h) n)
end
end Matrices
namespace Matrices
open Matrix Module Submodule MeasureTheory Metric Real
noncomputable section
set_option maxHeartbeats 1100000 in
def lineBadTotal (n : ℕ) (b : Body) (T : ℝ) :=
  ∑ v ∈ lineCutoffVectors n T,((badLineFamily b T v).card : ℝ)
set_option maxHeartbeats 1100000 in
def lineMainError (b : Body) (T : ℝ) {n : ℕ} (v : Fin n → ℤ) :=
  |(if orthogonalLastMinimum v ≤ shortEigenConstant n * T then
      ((lineFamily b T v (fun _ => True)).card : ℝ) else 0) -
      T^(n^2-n+1) * (lineVolume b v / ‖euclideanIntVector v‖^n)|
set_option maxHeartbeats 1100000 in
theorem line_total_error {n : ℕ} (hn : 3 ≤ n) (b : Body) {T : ℝ} (ht : 1 ≤ T)
    (V : Finset (Fin n → ℤ))
    (hV : ∀ v, v ∈ V ↔ PrimitiveVector v ∧ ‖euclideanIntVector v‖ ≤ (shortEigenConstant n*T)^(n-1)) :
    |2 * (eigenvalueCount n b T : ℝ) - T^(n^2-n+1) *
        (∑ v ∈ V,lineVolume b v / ‖euclideanIntVector v‖^n)| ≤
      lineBadTotal n b T + ∑ v ∈ V,lineMainError b T v := by
  classical
  let I := ∑ v ∈ lineCutoffVectors n T,((lineFamily b T v (fun _ => True)).card : ℝ)
  let N := 2 * (eigenvalueCount n b T : ℝ)
  have he : |N-I| ≤ lineBadTotal n b T := by
    obtain ⟨hl,hu⟩ := eigenvalue_sandwich b hn ht
    have hl' : N ≤ I := by unfold N I; exact_mod_cast hl
    have hu' : I ≤ N + lineBadTotal n b T := by
      unfold I N lineBadTotal badLineFamily
      exact_mod_cast hu
    rw [abs_of_nonpos (sub_nonpos.mpr hl')]
    linarith
  refine (abs_sub_le _ I _).trans (add_le_add he ?_)
  have hf : lineCutoffVectors n T =
      V.filter (fun v => orthogonalLastMinimum v ≤ shortEigenConstant n*T) := by
    ext v
    rw [mem_lineCutoffVectors,Finset.mem_filter,hV]
    tauto
  unfold I
  rw [hf,Finset.sum_filter,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _
end
end Matrices
namespace Matrices
open Matrix Module Submodule MeasureTheory Metric Real Finset
noncomputable section
set_option maxHeartbeats 1100000 in
def lineCutoff (n : ℕ) (T : ℝ) := (shortEigenConstant n*T)^(n-1)
set_option maxHeartbeats 1100000 in
theorem one_le_lineCutoff {n : ℕ} (hn : 2 ≤ n) {T : ℝ} (ht : 1 ≤ T) :
    1 ≤ lineCutoff n T :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_shortEigenConstant hn) ht)
end
end Matrices
end
section -- LineMain
namespace Matrices
open Real Finset Polynomial
noncomputable section
set_option maxHeartbeats 1100000 in
theorem reducible_eq_eigenvalue {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 3) (b : Body) (T : ℝ) :
    reducibleCount n b T = eigenvalueCount n b T := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have he : splitCount (n+1) b T = 0 := by
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro A h
    obtain ⟨k,hk,_⟩ := smaller_split (mem_family.mp h).2
    have := mem_Icc.mp hk
    omega
  have h := remainder_le n hn b T
  rw [he,Icc_eq_empty_of_lt (by omega : (n+1)/2 < 2),sum_empty] at h
  exact le_antisymm (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero h))
    (eigenvalueCount_le_reducibleCount hn b T)
set_option maxHeartbeats 1100000 in
theorem reducible_eigenvalue_gap {n : ℕ} (hn : 3 ≤ n) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 2 ≤ T →
      ((reducibleCount n b T - eigenvalueCount n b T : ℕ) : ℝ) ≤ C*T^(n^2-n+1) := by
  by_cases hu : n ≤ 3
  · exact ⟨0, le_rfl, fun {T} _ => by simp [reducible_eq_eigenvalue (by omega) hu b T]⟩
  obtain ⟨C,hC,h⟩ := reducible_without_eigenvalue_upper (show 4 ≤ n by omega) b
  refine ⟨C,hC.le,fun {T} ht => (h ht).trans ?_⟩
  have ht' : 1 ≤ T := by linarith
  have ht0 : 0 < T := by linarith
  have hp : n^2+4-2*n+1 ≤ n^2-n+1 := by
    have : 2*n ≤ n^2 := by nlinarith
    omega
  calc
    _ ≤ C*T^(n^2+4-2*n)*T := mul_le_mul_of_nonneg_left
      ((log_le_sub_one_of_pos ht0).trans (by linarith)) (by positivity)
    _ = C*T^(n^2+4-2*n+1) := by rw [pow_succ T (n^2+4-2*n),mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht' hp) hC.le
end
end Matrices
namespace Matrices
open Polynomial NumberField
end Matrices
namespace Matrices
open Real Finset
noncomputable section
set_option maxHeartbeats 1100000 in
theorem line_main_total {n : ℕ} (hn : 3 ≤ n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {T : ℝ}, 1 ≤ T → ∀ (V : Finset (Fin n → ℤ)),
      (∀ v ∈ V,PrimitiveVector v) → (∀ v ∈ V,‖euclideanIntVector v‖ ≤ lineCutoff n T) →
      ∀ b : Body, ∑ v ∈ V,lineMainError b T v ≤ B*T^(n^2-n+1) := by
  let K := orthogonalMomentCost n
  have hK : 0 ≤ K := by
    simpa [K] using orthogonal_moment_bound hn (R := 1) le_rfl ∅ (by simp)
  have hn' : 2 ≤ n := by omega
  have hm : ∀ (j : ℕ) (V : Finset (Fin n → ℤ)), (∀ v ∈ V,PrimitiveVector v) →
      (∀ v ∈ V,(2:ℝ)^j ≤ ‖euclideanIntVector v‖ ∧ ‖euclideanIntVector v‖ < 2*(2:ℝ)^j) →
      ∑ v ∈ V,orthogonalLastMinimum v ≤ K * ((2:ℝ)^j)^n * lineRho n j := by
    intro j V hv hV
    simpa only [lineRho,one_div,K] using
      orthogonal_moment_bound hn (R := (2:ℝ)^j) (one_le_pow₀ (by norm_num)) V
        (fun v h => ⟨hv v h,(hV v h).2.le⟩)
  obtain ⟨B,hB,h⟩ := lineRho_sum hn'
  have hc := restoredLineCost_nonneg n
  have hk := zero_lt_one.trans_le (one_le_shortEigenConstant hn')
  refine ⟨restoredLineCost n*K*B*shortEigenConstant n,by positivity,fun {T} ht V hv hV b => ?_⟩
  let J := lineDyadicIndex (lineCutoff n T)
  have ht' := zero_lt_one.trans_le ht
  have hJ : (2:ℝ)^J ≤ lineCutoff n T := (lineDyadicIndex_bounds (one_le_lineCutoff hn' ht)).1
  have hsum := h (mul_pos hk ht') hJ
  have hh (j : ℕ) : (∑ v ∈ lineShell V j,lineMainError b T v) ≤
      restoredLineCost n*T^(n^2-n)*K * lineRho n j := by
    have hu : ∀ v ∈ lineShell V j, PrimitiveVector v := fun v h => hv v (mem_filter.mp h).1
    have hs := hm j (lineShell V j) hu (fun _ h => lineShell_bounds hv h)
    refine (lineShell_error hn' b ht' (by positivity : 0 < (2:ℝ)^j) (lineShell V j) hu
      (fun _ h => (lineShell_bounds hv h).1)).trans ?_
    apply (div_le_iff₀ (by positivity)).mpr
    refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ restoredLineCost n*T^(n^2-n))).trans_eq ?_
    ring
  rw [lineShell_sum V hV]
  refine (sum_le_sum (fun j _ => hh j)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  rw [pow_succ]
  ring
end
end Matrices
namespace Matrices
open Matrix Module Submodule MeasureTheory Metric Real Finset
noncomputable section
set_option maxHeartbeats 1100000 in
theorem bad_line_total {n : ℕ} (hn : 3 ≤ n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {T : ℝ}, 1 ≤ T → ∀ b : Body, lineBadTotal n b T ≤ B*T^(n^2-n+1) := by
  let K := orthogonalTailCost n
  let a := orthogonalTailExponent n
  have hK : 0 ≤ K := by
    simpa [K] using orthogonal_tail_bound hn (R := 1) (s := 1) le_rfl le_rfl ∅ (by simp)
  have ha : 0 < a := zero_lt_one.trans (orthogonalTailExponent_gt_one hn)
  have hn' : 2 ≤ n := by omega
  have htail : ∀ (j : ℕ) (s : ℝ), 1 ≤ s → ∀ V : Finset (Fin n → ℤ),
      (∀ v ∈ V,PrimitiveVector v) →
      (∀ v ∈ V,(2:ℝ)^j ≤ ‖euclideanIntVector v‖ ∧ ‖euclideanIntVector v‖ < 2*(2:ℝ)^j) →
      (∀ v ∈ V,s*lineRho n j < orthogonalLastMinimum v) →
      (V.card:ℝ) ≤ K * ((2:ℝ)^j)^n * s^(-a) := by
    intro j s hs V hv hV hlast
    have hu := orthogonal_tail_bound hn (R := (2:ℝ)^j) (one_le_pow₀ (by norm_num)) hs V
      (fun v h => ⟨hv v h,(hV v h).2.le, by simpa [lineRho] using (hlast v h).le⟩)
    simpa only [K,a,orthogonalTailExponent,neg_div] using hu
  let C := shortEigenConstant n
  let D : ℕ := n^2-n+1
  have hc : 0 < C := zero_lt_one.trans_le (one_le_shortEigenConstant hn')
  obtain ⟨c,hc',h⟩ := badLineFamily_shell_split hn' hc.le
  let A := (5:ℝ)^n * lineSieveCost n
  let L := lineMatrixCost n C
  let U := A + L*K + L*5^n
  have hA : 0 ≤ A := mul_nonneg (by positivity) (lineSieveCost_nonneg n)
  have hL : 0 ≤ L := lineMatrixCost_nonneg _ hc.le
  have hU : 0 ≤ U := by unfold U; positivity
  have hH : 1 ≤ lineThreshold n := le_max_left _ _
  obtain ⟨B,hB,hs⟩ := lineScale_sum hn' (pow_pos hc (n-1)) hH hc' (by positivity : 0 < a/2)
  refine ⟨U * n^D * B,by positivity,fun {T} ht b => ?_⟩
  let V := lineCutoffVectors n T
  have hv (v) (h : v ∈ V) := (mem_lineCutoffVectors.mp h).1
  have hV (v) (h : v ∈ V) : ‖euclideanIntVector v‖ ≤ lineCutoff n T :=
    (mem_lineCutoffVectors.mp h).2.2
  have ht' := zero_lt_one.trans_le ht
  have hJ := (lineDyadicIndex_bounds (one_le_lineCutoff hn' ht)).1
  have hsum := hs ht' (hJ.trans_eq (mul_pow C T (n-1)))
  have hh (j : ℕ) :
      (∑ v ∈ lineShell V j,((badLineFamily b T v).card : ℝ)) ≤
        U * ((n:ℝ)*T)^D * shellLoss (lineThreshold n) c (a/2) (lineScale n T j) := by
    let W := lineShell V j
    let R := (2:ℝ)^j
    let ρ := lineRho n j
    let S := lineScale n T j
    let Y := ((n:ℝ)*T)^D
    have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
    have hR' := zero_lt_one.trans_le hR
    have hρ : 0 < ρ := by unfold ρ lineRho; positivity
    have hS : 0 < S := lineScale_pos n ht' j
    have hY : 0 ≤ Y := by unfold Y; positivity
    have hm (v) (hw : v ∈ W) : PrimitiveVector v := hv v (mem_filter.mp hw).1
    have hf (v) (hw : v ∈ W) : R ≤ ‖euclideanIntVector v‖ ∧ ‖euclideanIntVector v‖ < 2*R :=
      lineShell_bounds hv hw
    have hg (v) (hw : v ∈ W) : orthogonalLastMinimum v ≤ C*T :=
      (mem_lineCutoffVectors.mp (mem_filter.mp hw).1).2.1
    unfold shellLoss
    split
    · have hcard : (W.card:ℝ) ≤ R^n*(5:ℝ)^n := by
        simpa only [mul_pow,mul_comm (5^n : ℝ)] using
          int_vector_shell_card hR W (fun v hv => (hf v hv).2.le)
      refine (lineFamily_shell_count hn' hc.le ht'.le hR' W hcard hm
        (fun v hv => (hf v hv).1) hg b (fun A => ¬FullLineGalois n A.charpoly)).trans ?_
      change L*Y*5^n ≤ U*Y*1
      rw [mul_one,mul_right_comm]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hY
    · rename_i hhi
      have hh' : lineThreshold n ≤ log S := le_of_not_gt hhi
      have hs' : 1 ≤ sqrt S := by
        have h1 := (log_nonneg_iff hS).mp (zero_le_one.trans (hH.trans hh'))
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1
      let F := W.filter (fun v => ρ * sqrt S < orthogonalLastMinimum v)
      have hd := htail j (sqrt S) hs' F (fun v h => hm _ (mem_filter.mp h).1)
        (fun v h => hf _ (mem_filter.mp h).1)
        (fun v h => by rw [mul_comm];exact (mem_filter.mp h).2)
      have hp : sqrt S ^ (-a) = S ^ (-(a/2)) := by
        rw [sqrt_eq_rpow,← rpow_mul hS.le];congr 1;ring
      rw [hp] at hd
      have hu : (F.card:ℝ) / R^n ≤ K * S ^ (-(a/2)) :=
        (div_le_iff₀ (by positivity)).mpr (hd.trans_eq (mul_right_comm _ _ _))
      have he : ρ*S ≤ T := (mul_div_cancel₀ _ hρ.ne').le
      refine (h hS hρ.le hR he hh' W hm (fun v h => ⟨(hf v h).1,(hf v h).2.le⟩) hg b).trans ?_
      rw [mul_add (U*Y)]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (show A ≤ U by unfold U; linarith [mul_nonneg hL hK,mul_nonneg hL (by positivity : 0 ≤ (5:ℝ)^n)]) hY) (exp_pos _).le
      · refine (mul_le_mul_of_nonneg_left hu (mul_nonneg hL hY)).trans ?_
        rw [← mul_assoc,mul_right_comm L Y K]
        have hK' : L*K ≤ U := (le_add_of_nonneg_left hA).trans (le_add_of_nonneg_right (by positivity))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK' hY)
          (Real.rpow_nonneg hS.le _)
  unfold lineBadTotal
  rw [lineShell_sum V hV]
  refine (sum_le_sum (fun j _ => hh j)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  change U*((n:ℝ)*T)^D*B = U*n^D*B*T^D
  rw [mul_pow]
  ring
end
end Matrices
namespace Matrices
open Real Finset Filter Asymptotics
noncomputable section
set_option maxHeartbeats 1100000 in
theorem eigenvalueCount_error {n : ℕ} (hn : 3 ≤ n) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 1 ≤ T →
      |(eigenvalueCount n b T : ℝ) - lineConstant n b * T^(n^2-n+1) * log T| ≤
        C * T^(n^2-n+1) := by
  obtain ⟨A,hA,hbad⟩ := bad_line_total hn
  obtain ⟨B,hB,hmain⟩ := line_main_total hn
  have hc := zero_lt_one.trans_le (one_le_shortEigenConstant (show 2 ≤ n by omega))
  obtain ⟨L,hL,hline⟩ := harmonicLines_scaled (show 2 < n by omega) b (pow_pos hc (n-1))
  refine ⟨(A+B)/2+L, by positivity, fun {T} ht => ?_⟩
  let V := primitiveVectors n (lineCutoff n T)
  let D := n^2-n+1
  let H := harmonicLines n b (lineCutoff n T)
  have he : |2 * (eigenvalueCount n b T : ℝ) - T^D * H| ≤ (A+B)*T^D := by
    refine (line_total_error hn b ht V (fun _ => mem_primitiveVectors)).trans ?_
    rw [add_mul]
    exact add_le_add (hbad ht b) (hmain ht V (fun _ h => (mem_primitiveVectors.mp h).1)
      (fun _ h => (mem_primitiveVectors.mp h).2) b)
  have hh : |H / 2 - lineConstant n b * log T| ≤ L := by
    unfold H lineCutoff
    rw [mul_pow]
    apply hline T ht
    rw [← mul_pow]
    exact one_le_lineCutoff (by omega) ht
  have hp : 0 ≤ T^D := pow_nonneg (by linarith) _
  have hu := mul_le_mul_of_nonneg_left hh hp
  rw [show T^D * |H / 2 - lineConstant n b * log T| =
    |T^D * (H / 2 - lineConstant n b * log T)| by rw [abs_mul,abs_of_nonneg hp]] at hu
  apply abs_le.mpr
  rw [abs_le] at he hu
  change -(((A+B)/2+L)*T^D) ≤ (eigenvalueCount n b T : ℝ) - lineConstant n b * T^D * log T ∧
    (eigenvalueCount n b T : ℝ) - lineConstant n b * T^D * log T ≤ ((A+B)/2+L)*T^D
  constructor <;> linarith
set_option maxHeartbeats 1100000 in
theorem reducibleCount_asymptotic {n : ℕ} (hn : 3 ≤ n) (b : Body) :
    (fun T => (reducibleCount n b T : ℝ) - lineConstant n b * T^(n^2-n+1) * log T)
      =O[atTop] (fun T : ℝ => T^(n^2-n+1)) := by
  obtain ⟨A,hA,he⟩ := eigenvalueCount_error hn b
  obtain ⟨B,hB,hg⟩ := reducible_eigenvalue_gap hn b
  refine Asymptotics.isBigO_iff.mpr ⟨A+B,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with T ht
  have hp : 1 ≤ T := by linarith
  have hu := hg ht
  have hl := eigenvalueCount_le_reducibleCount (show 2 ≤ n by omega) b T
  rw [Nat.cast_sub hl] at hu
  have hz : (eigenvalueCount n b T : ℝ) ≤ reducibleCount n b T := by exact_mod_cast hl
  have hm := abs_le.mp (he hp)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ T) _)]
  have hs : 0 ≤ B * T^(n^2-n+1) := by positivity
  apply abs_le.mpr
  constructor <;> linarith
end
end Matrices
end

open Filter Polynomial
namespace Matrices

set_option maxHeartbeats 1100000 in
theorem cardBox (n : ℕ) (T : ℝ) (P : Mat n → Prop) :
    (Nat.card {A : Mat n // (∀ i j, ∃ z : ℤ, A i j = z ∧ |(z : ℝ)| ≤ T) ∧ P A} : ℝ) =
    ((family .box T P).card : ℝ) := by
  have h (A : Mat n) : ((∀ i j, ∃ z : ℤ, A i j = z ∧ |(z : ℝ)| ≤ T) ∧ P A) ↔ A ∈ family .box T P := by
    rw [mem_family]
    simp [InRegion]
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card, Fintype.card_coe]

end Matrices
open Matrices

set_option maxHeartbeats 1100000 in
theorem OMA.solution : OMA.R_arxiv_2506_06463_R3.H1 := by
  intro n hn
  refine ⟨lineConstant n .box,?_⟩
  have eq (T : ℝ) : (Nat.card {A : Matrix (Fin n) (Fin n) ℚ //
        (∀ i j, ∃ z : ℤ, A i j = z ∧ |(z : ℝ)| ≤ T) ∧ ¬Irreducible A.charpoly} : ℝ) = (reducibleCount n .box T : ℝ) :=
    cardBox n T (fun A => ¬Irreducible A.charpoly)
  simp_rw [eq]
  exact reducibleCount_asymptotic hn .box
