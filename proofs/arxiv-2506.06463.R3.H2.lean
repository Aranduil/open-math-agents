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

end MeasurableSpace

variable (m n α : Type*) [MeasurableSpace α]

set_option maxHeartbeats 1100000 in
instance [Countable m] [Countable n] [TopologicalSpace α] [SecondCountableTopology α]
  [BorelSpace α] : BorelSpace (Matrix m n α) := inferInstanceAs <| BorelSpace (m → n → α)

end Matrix
end
set_option maxHeartbeats 1100000 in
theorem Matrix.col_mul_eq_mulVec_col {l m n R : Type*} [NonUnitalNonAssocSemiring R] [Fintype m]
    {M : Matrix l m R} {N : Matrix m n R} {i : n} :
    (M * N).col i = Matrix.mulVec M (N.col i) := rfl
section -- ExceptionalMinimum
namespace Matrices
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Finset MeasureTheory
open scoped ENNReal NNReal Classical
variable (K : Type*) [Field K] [NumberField K]
set_option maxHeartbeats 1100000 in
theorem exceptional_minkowski_bound :
    (minkowskiBound K ↑1).toReal ≤ Real.sqrt (discr K).natAbs * 2^(Module.finrank ℚ K) := by
  rw [minkowskiBound,volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank]
  simp only [Units.val_one,map_one,Rat.cast_one,ENNReal.ofReal_one,one_mul,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.coe_toReal,
    ENNReal.toReal_ofNat,Real.coe_sqrt,coe_nnnorm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have he : ‖discr K‖ = ((discr K).natAbs:ℝ) := by
    rw [Int.norm_eq_abs,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [he]
  exact mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))
set_option maxHeartbeats 1100000 in
omit [NumberField K] in
lemma exceptional_integer_zero (w : InfinitePlace K) (a : 𝓞 K) (ha : a ≠ 0)
    (hw : |(w.embedding (a:K)).re| < 1) : ∀ z : ℤ, (a:K) ≠ z := by
  intro z hz
  rw [hz,map_intCast,Complex.intCast_re] at hw
  have he : |z| < 1 := by exact_mod_cast hw
  have : z = 0 := by rw [abs_lt] at he;omega
  exact ha (RingOfIntegers.coe_eq_zero_iff.mp (by change (a:K) = 0;rw [hz,this,Int.cast_zero]))
set_option maxHeartbeats 1100000 in
theorem exceptional_short_noninteger (Y : ℝ≥0)
    (hv : Real.sqrt (discr K).natAbs * 2^(Module.finrank ℚ K) <
      (Y:ℝ)^(Module.finrank ℚ K - 1)) :
    ∃ a : 𝓞 K, (∀ z : ℤ, (a:K) ≠ z) ∧ ∀ w : InfinitePlace K, w (a:K) ≤ 1 + (Y:ℝ) := by
  let w₀ := Classical.choice (inferInstance : Nonempty (InfinitePlace K))
  let f (w : InfinitePlace K) : ℝ≥0 := if w = w₀ then
    (if IsReal w₀ then 1 else NNReal.sqrt Y) else Y
  have hsum : (∑ w ∈ univ.erase w₀, mult w) + mult w₀ = Module.finrank ℚ K := by
    rw [sum_erase_add _ _ (mem_univ _),sum_mult_eq]
  have hprod : (∏ w, (f w)^(mult w)) = Y^(Module.finrank ℚ K-1) := by
    rw [← prod_erase_mul _ _ (mem_univ w₀)]
    have he : (∏ w ∈ univ.erase w₀, (f w)^(mult w)) =
        Y^(∑ w ∈ univ.erase w₀, mult w) := by
      rw [← prod_pow_eq_pow_sum]
      exact prod_congr rfl fun w hw => by simp [f,(mem_erase.mp hw).1]
    rw [he]
    by_cases hw : IsReal w₀
    · simp [f,hw,mult] at hsum ⊢
      rw [← hsum,Nat.add_sub_cancel]
    simp [f,hw,mult] at hsum ⊢
    rw [← pow_succ]
    congr 1
    omega
  have ht : minkowskiBound K ↑1 < (↑(∏ w, (f w)^(mult w)):ℝ≥0∞) := by
    rw [hprod,← ENNReal.toReal_lt_toReal (minkowskiBound_lt_top K _).ne ENNReal.coe_ne_top,
      ENNReal.coe_toReal,NNReal.coe_pow]
    exact (exceptional_minkowski_bound K).trans_lt hv
  by_cases hw : IsReal w₀
  · have hb : minkowskiBound K ↑1 < volume (convexBodyLT K f) := by
      rw [convexBodyLT_volume]
      exact ht.trans_le (le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLTFactor K))
    obtain ⟨a,ha,hw'⟩ := exists_ne_zero_mem_ringOfIntegers_lt K hb
    have hu : w₀ (a:K) < 1 := by simpa [f,hw] using hw' w₀
    refine ⟨a,exceptional_integer_zero K w₀ a ha ?_,fun w => ?_⟩
    · exact (Complex.abs_re_le_norm _).trans_lt (by rwa [norm_embedding_eq])
    by_cases h : w = w₀
    · rw [h]
      exact hu.le.trans (le_add_of_nonneg_right (by positivity))
    exact (show w (a:K) < Y by simpa [f,h] using hw' w).le.trans
      (le_add_of_nonneg_left zero_le_one)
  let w : {w : InfinitePlace K // IsComplex w} := ⟨w₀,not_isReal_iff_isComplex.mp hw⟩
  have hb : minkowskiBound K ↑1 < volume (convexBodyLT' K f w) := by
    rw [convexBodyLT'_volume]
    exact ht.trans_le (le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLT'Factor K))
  obtain ⟨a,ha,hw',hr,hi⟩ := exists_ne_zero_mem_ringOfIntegers_lt' K w hb
  refine ⟨a,exceptional_integer_zero K w₀ a ha hr,fun u => ?_⟩
  by_cases hu : u = w₀
  · rw [hu,← norm_embedding_eq]
    have hi' : |(w₀.embedding (a:K)).im| < (Y:ℝ) := by
      simpa [w,f,hw,← NNReal.coe_pow] using hi
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hr.le hi'.le)
  exact (show u (a:K) < Y by simpa [f,hu] using hw' u hu).le.trans
    (le_add_of_nonneg_left zero_le_one)
end Matrices
namespace Matrices
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory Metric Finset
open scoped ENNReal Classical
set_option maxHeartbeats 1100000 in
theorem exceptional_packing {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (x : I → E) (hb : ∀ i, ‖x i‖ ≤ R)
    (hs : ∀ i j, i ≠ j → r ≤ ‖x i - x j‖) :
    (Fintype.card I:ℝ) ≤ (1+2*R/r)^Module.finrank ℝ E := by
  let B (i : I) := ball (x i) (r/2)
  have hd : Set.PairwiseDisjoint (↑(univ : Finset I)) B := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have h := dist_triangle_right (x i) (x j) z
    rw [dist_eq_norm] at h
    linarith [hs i j hij,mem_ball.mp hz,mem_ball.mp hz',dist_comm z (x i),dist_comm z (x j)]
  have he : (⋃ i ∈ (univ : Finset I), B i) ⊆ ball (0:E) (R+r/2) := by
    intro z hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    have hu := mem_ball.mp (Set.mem_iUnion.mp hi).choose_spec
    rw [mem_ball]
    have h := dist_triangle z (x i) 0
    rw [dist_zero_right (x i)] at h
    linarith [hb i]
  have hμ := measureReal_mono (μ := μ) he (measure_ball_lt_top.ne)
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)] at hμ
  have hh (u : E) (s : ℝ) (hp : 0 < s) :
      μ.real (ball u s) = s^Module.finrank ℝ E * μ.real (ball (0:E) 1) := by
    rw [measureReal_def,Measure.addHaar_ball_of_pos μ u hp,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hp : 0 < μ.real (ball (0:E) 1) := ENNReal.toReal_pos
    (measure_ball_pos μ _ (by norm_num)).ne' measure_ball_lt_top.ne
  simp only [B,hh _ _ (by positivity : 0 < r/2),sum_const,card_univ,nsmul_eq_mul] at hμ
  rw [hh _ (R+r/2) (by positivity),← mul_assoc,mul_le_mul_iff_left₀ hp] at hμ
  rw [show 1+2*R/r = (R+r/2)/(r/2) by field_simp;ring,div_pow,le_div_iff₀ (by positivity)]
  exact hμ
end Matrices
namespace Matrices
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Finset
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
set_option maxHeartbeats 1100000 in
theorem exceptional_house_iff {a : K} {R : ℝ} :
    house a ≤ R ↔ ∀ φ : K →+* ℂ, ‖φ a‖ ≤ R := by
  exact pi_norm_le_iff_of_nonempty (f := canonicalEmbedding K a)
set_option maxHeartbeats 1100000 in
theorem exceptional_house_mixed (a : K) :
    house a = ‖mixedEmbedding K a‖ := by
  rw [norm_eq_sup'_normAtPlace]
  refine le_antisymm (exceptional_house_iff.mpr fun φ => ?_) (sup'_le _ _ fun w _ => ?_)
  · exact (show ‖φ a‖ ≤ normAtPlace (InfinitePlace.mk φ) (mixedEmbedding K a)
      by rw [normAtPlace_apply];exact le_rfl).trans (le_sup' (fun w => normAtPlace w (mixedEmbedding K a)) (mem_univ (InfinitePlace.mk φ)))
  rw [normAtPlace_apply,← norm_embedding_eq]
  exact norm_embedding_le_house _ _
set_option maxHeartbeats 1100000 in
theorem exceptional_house_pack {I : Type*} [Fintype I] {R r : ℝ} (hr : 0 < r)
    (hR : 0 ≤ R) (x : I → K) (hb : ∀ i, house (x i) ≤ R)
    (hs : ∀ i j, i ≠ j → r ≤ house (x i-x j)) :
    (Fintype.card I:ℝ) ≤ (1+2*R/r)^Module.finrank ℚ K := by
  rw [← mixedEmbedding.finrank K]
  refine exceptional_packing MeasureTheory.volume hr hR (fun i => mixedEmbedding K (x i)) ?_ ?_
  · intro i
    rw [← exceptional_house_mixed]
    exact hb i
  intro i j hij
  rw [← map_sub,← exceptional_house_mixed]
  exact hs i j hij
set_option maxHeartbeats 1100000 in
theorem exceptional_integer_pack {I : Type*} [Fintype I] {R : ℝ}
    (hR : 0 ≤ R) (x : I → K) (hb : ∀ i, house (x i) ≤ R)
    (hi : ∀ i, IsIntegral ℤ (x i)) (hx : Function.Injective x) :
    (Fintype.card I:ℝ) ≤ (1+2*R)^Module.finrank ℚ K := by
  simpa only [div_one] using exceptional_house_pack zero_lt_one hR x hb
    (fun i j hij => one_le_house_of_isIntegral ((hi i).sub (hi j)) (sub_ne_zero.mpr (hx.ne hij)))
set_option maxHeartbeats 1100000 in
theorem exceptional_house_trace (a : 𝓞 K) :
    |(Algebra.trace ℤ (𝓞 K) a:ℝ)| ≤ Module.finrank ℚ K * house (a:K) := by
  let z := Algebra.trace ℤ (𝓞 K) a
  have he : (z:ℂ) = ∑ σ : K →ₐ[ℚ] ℂ, σ (a:K) := by
    rw [← trace_eq_sum_embeddings ℂ,← Algebra.coe_trace_int]
    simp [z]
  rw [← Complex.norm_intCast,he]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun σ _ => norm_embedding_le_house (a:K) σ.toRingHom)).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,AlgHom.card]
set_option maxHeartbeats 1100000 in
theorem exceptional_house_finite (R : ℝ) :
    {a : K | IsIntegral ℤ a ∧ house a ≤ R}.Finite := by
  apply Set.Finite.of_finite_image (f := canonicalEmbedding K) _ (canonicalEmbedding_injective K).injOn
  refine (canonicalEmbedding.integerLattice.inter_ball_finite K R).subset ?_
  rintro _ ⟨a,⟨ha,hb⟩,rfl⟩
  exact ⟨⟨a,⟨⟨a,ha⟩,rfl⟩,rfl⟩, by rw [Metric.mem_closedBall,dist_zero_right];exact hb⟩
end Matrices
namespace Matrices
open NumberField Module
variable {K : Type*} [Field K] [NumberField K]
set_option maxHeartbeats 1100000 in
structure ExceptionalShortest (x : K) : Prop where
  integral : IsIntegral ℤ x
  nonzero : x ≠ 0
  centered : Algebra.trace ℚ K x = 0
  minimum : ∀ a : K, IsIntegral ℤ a → a ≠ 0 → Algebra.trace ℚ K a = 0 → house x ≤ house a
set_option maxHeartbeats 1100000 in
theorem exceptional_center_trace {a : K} (ha : IsIntegral ℤ a) (hn : ∀ z : ℤ, a ≠ z) :
    ∃ b : K, IsIntegral ℤ b ∧ b ≠ 0 ∧ Algebra.trace ℚ K b = 0 ∧
      house b ≤ 2*finrank ℚ K * house a := by
  let n := finrank ℚ K
  let a' : 𝓞 K := ⟨a,ha⟩
  let t := Algebra.trace ℤ (𝓞 K) a'
  let b := (n:K)*a - (t:K)
  have he : (t:ℚ) = Algebra.trace ℚ K a := Algebra.coe_trace_int a'
  have hn' : 0 < n := finrank_pos
  refine ⟨b,((isIntegral_natCast _).mul ha).sub (isIntegral_intCast _),?_,?_,?_⟩
  · intro hb
    have hh : a = algebraMap ℚ K ((t:ℚ)/n) := by
      rw [map_div₀,map_intCast,map_natCast,eq_div_iff (Nat.cast_ne_zero.mpr hn'.ne'),mul_comm]
      exact sub_eq_zero.mp hb
    rw [hh] at ha
    obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp ((isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp ha)
    exact hn z (by rw [hh,← hz];simp)
  · have hh : b = n • a - algebraMap ℚ K (t:ℚ) := by simp [b,nsmul_eq_mul]
    rw [hh]
    rw [map_sub,map_nsmul,Algebra.trace_algebraMap,he,sub_self]
  · have hh : |(t:ℝ)| ≤ n * house a := exceptional_house_trace a'
    apply exceptional_house_iff.mpr
    intro φ
    unfold b
    rw [map_sub,map_mul,map_natCast,map_intCast]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_natCast,Complex.norm_intCast]
    change _ ≤ 2*(n:ℝ)*house a
    linarith [mul_le_mul_of_nonneg_left (norm_embedding_le_house a φ) (Nat.cast_nonneg (α := ℝ) n)]
set_option maxHeartbeats 1100000 in
theorem exceptional_shortest {a : K} (ha : IsIntegral ℤ a) (hn : ∀ z : ℤ, a ≠ z) :
    ∃ x : K, ExceptionalShortest x ∧ house x ≤ 2*finrank ℚ K * house a := by
  obtain ⟨b,hb,hb',ht,hs⟩ := exceptional_center_trace ha hn
  let S := {y : K | IsIntegral ℤ y ∧ house y ≤ house b ∧ y ≠ 0 ∧ Algebra.trace ℚ K y = 0}
  have hf : S.Finite := (exceptional_house_finite (K := K) (house b)).subset
    (fun _ h => ⟨h.1,h.2.1⟩)
  obtain ⟨x,⟨hx,hx',hx'',hxt⟩,hmin⟩ := Set.exists_min_image S house hf
    ⟨b,hb,le_rfl,hb',ht⟩
  refine ⟨x,⟨hx,hx'',hxt,?_⟩,hx'.trans hs⟩
  intro y hy hn ht
  rcases le_total (house y) (house b) with h|h
  · exact hmin y ⟨hy,h,hn,ht⟩
  exact hx'.trans h
end Matrices
namespace Matrices
open NumberField Module Real
open scoped NNReal
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalCutoff (n : ℕ) := ((2:ℝ)^n * (8*n)^(n-1))⁻¹
set_option maxHeartbeats 1100000 in
lemma exceptionalCutoff_pos {n : ℕ} (hn : 2 ≤ n) : 0 < exceptionalCutoff n := by
  have hh : 0 < n := by omega
  unfold exceptionalCutoff
  positivity
set_option maxHeartbeats 1100000 in
theorem exceptional_minimum {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 2 ≤ n) (hd : finrank ℚ K = n) {x : K} (h : ExceptionalShortest x) :
    exceptionalCutoff n * (house x)^(n-1) ≤ √(discr K).natAbs := by
  have hx := one_le_house_of_isIntegral h.integral h.nonzero
  have hD : 1 ≤ √(discr K).natAbs := one_le_sqrt.mpr (by
    exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K))
  have hn' : 0 < n := by omega
  have hn0 : 0 < (n:ℝ) := by positivity
  unfold exceptionalCutoff
  rw [inv_mul_le_iff₀ (by positivity)]
  rcases le_or_gt (house x) (8*(n:ℝ)) with hl|hl
  · have hh := pow_le_pow_left₀ (house_nonneg x) hl (n-1)
    refine hh.trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) hD))
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  by_contra! hsmall
  let Y : ℝ≥0 := ⟨house x / (8*n), by positivity⟩
  have hv : √(discr K).natAbs * 2^finrank ℚ K < (Y:ℝ)^(finrank ℚ K-1) := by
    rw [hd]
    change _ < (house x / (8*n))^(n-1)
    rw [div_pow, lt_div_iff₀ (by positivity)]
    exact lt_of_eq_of_lt (by ring) hsmall
  obtain ⟨a,ha,hw⟩ := exceptional_short_noninteger K Y hv
  obtain ⟨b,hb,hb',ht,hs⟩ := exceptional_center_trace a.property ha
  have hu : house (a:K) ≤ 1 + (Y:ℝ) :=
    exceptional_house_iff.mpr (fun φ => hw (InfinitePlace.mk φ))
  have hl' : 1 < (Y:ℝ) := (one_lt_div (by positivity : 0 < 8*(n:ℝ))).mpr hl
  have hy : (Y:ℝ)*(8*n) = house x := div_mul_cancel₀ _ (by positivity)
  have he := (h.minimum b hb hb' ht).trans hs
  rw [hd] at he
  have hh : house (a:K) < 4 * (Y:ℝ) := by linarith only [hu,hl']
  exact (not_lt_of_ge he) (hy ▸ (show 2*(n:ℝ)*house (a:K) < (Y:ℝ)*(8*n) by
    calc
      _ < 2*(n:ℝ)*(4*(Y:ℝ)) := mul_lt_mul_of_pos_left hh (by positivity)
      _ = _ := by ring))
end Matrices
end
section -- ExceptionalCritical
namespace Matrices
open Polynomial
variable {R S : Type*} [CommRing R] [CommRing S]
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalCritical (n : ℕ) (g : R[X]) : R[X] :=
  resultant ((derivative g).map C) (g.map C + C X) (n-1) n
set_option maxHeartbeats 1100000 in
theorem exceptionalCritical_map (φ : R →+* S) (n : ℕ) (g : R[X]) :
    (exceptionalCritical n g).map φ = exceptionalCritical n (g.map φ) := by
  let ψ := Polynomial.mapRingHom φ
  change ψ (exceptionalCritical n g) = _
  rw [exceptionalCritical, exceptionalCritical, ← resultant_map_map,
      Polynomial.map_add, Polynomial.map_C, derivative_map, Polynomial.map_map,
      Polynomial.map_map, Polynomial.map_map, Polynomial.map_map]
  have he : ψ.comp C = C.comp φ := by ext; simp [ψ]
  rw [he]
  have hX : ψ X = X := Polynomial.map_X φ
  rw [hX]
set_option maxHeartbeats 1100000 in
theorem exceptionalCritical_eval (n : ℕ) (g : R[X]) (a : R) :
    eval a (exceptionalCritical n g) = resultant (derivative g) (g + C a) (n-1) n := by
  let ψ : R[X] →+* R := evalRingHom a
  change ψ (exceptionalCritical n g) = _
  rw [exceptionalCritical, ← resultant_map_map, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_map, Polynomial.map_map]
  have he : ψ.comp C = RingHom.id R := by ext; simp [ψ]
  rw [he]
  have hX : ψ X = a := eval_X
  rw [hX, Polynomial.map_id, Polynomial.map_id]
set_option maxHeartbeats 1100000 in
lemma exceptional_multiset_resultant [Nontrivial R] (s : Multiset R) (G : R[X]) (n : ℕ)
    (hg : G.natDegree ≤ n) :
    resultant (s.map (fun x => X - C x)).prod G s.card n =
      (s.map (fun x => G.eval x)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have hm := resultant_mul_left (X-C a) (s.map (fun x => X-C x)).prod G n hg
    rw [natDegree_X_sub_C, natDegree_multiset_prod_X_sub_C_eq_card] at hm
    have hh := resultant_X_sub_C_pow_left a G 1 n hg
    rw [pow_one, pow_one] at hh
    rw [add_comm, hm, ih, hh]
end Matrices
end
section -- ExceptionalNewton
namespace Matrices
open Finset MvPolynomial
variable {ι R : Type*} [Fintype ι] [CommRing R]
set_option maxHeartbeats 1100000 in
lemma exceptional_newton (a : ι → R) {t : R} {n : ℕ} (_hn : 0 < n)
    (h : ∀ i, 1 ≤ i → i ≤ n → t ∣ ∑ j, a j ^ i) :
    t ∣ (n:R) * (univ.val.map a).esymm n := by
  classical
  have he := congrArg (aeval a) (mul_esymm_eq_sum ι R n)
  simp only [map_mul, map_natCast, aeval_esymm_eq_multiset_esymm, map_sum,
    psum, map_pow, aeval_X] at he
  rw [he]
  refine dvd_mul_of_dvd_right (Finset.dvd_sum fun b hb => ?_) _
  obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
  have hh := mem_antidiagonal.mp hb1
  exact dvd_mul_of_dvd_right (h b.2 (by omega) (by omega)) _
set_option maxHeartbeats 1100000 in
theorem exceptional_power_dvd [IsDomain R] [CharZero R] (a : ι → R) {t : R}
    (h : ∀ i, 1 ≤ i → i ≤ Fintype.card ι →
      t * (Nat.factorial (Fintype.card ι):R) ∣ ∑ j, a j ^ i) (j : ι) :
    t ∣ a j ^ Fintype.card ι := by
  classical
  let s := univ.val.map a
  let N := Fintype.card ι
  have hs : s.card = N := by simp [s,N]
  have hd {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ N) : t ∣ s.esymm i := by
    have hh := exceptional_newton a hi (fun k hk hk' => h k hk (hk'.trans hi'))
    have hf : (i:R) ∣ (Nat.factorial N:R) := by
      exact map_dvd (Nat.castRingHom R) (Nat.dvd_factorial hi hi')
    have hne : (i:R) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hi
    apply (mul_dvd_mul_iff_left hne).mp
    rw [mul_comm (i:R) t]
    exact (mul_dvd_mul_left t hf).trans hh
  have hz : (s.map (fun x => Polynomial.X - Polynomial.C x)).prod.eval (a j) = 0 := by
    rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
    exact Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C (a j),
      Multiset.mem_map.mpr ⟨a j, Multiset.mem_map.mpr ⟨j,by simp,rfl⟩,rfl⟩, by simp⟩
  rw [Multiset.prod_X_sub_X_eq_sum_esymm, hs, sum_range_succ', Polynomial.eval_add] at hz
  simp only [pow_zero, show s.esymm 0 = 1 by simp [Multiset.esymm], map_one, one_mul, Nat.sub_zero,
    Polynomial.eval_pow, Polynomial.eval_X] at hz
  rw [← neg_eq_iff_add_eq_zero] at hz
  rw [← hz, dvd_neg]
  rw [Polynomial.eval_finsetSum]
  refine Finset.dvd_sum fun i hi => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
    (hd (Nat.succ_pos _) (mem_range.mp hi)) _) _
end Matrices
end
section -- ExceptionalPowerPrefix
namespace Matrices
open Finset MvPolynomial
variable {ι K : Type*} [Fintype ι] [Field K]
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalRootProduct (x : ι → K) :=
  ∏ i, (Polynomial.X - Polynomial.C (x i))
set_option maxHeartbeats 1100000 in
lemma exceptional_root_coeff (x : ι → K) {j : ℕ} (hj : j ≤ Fintype.card ι) :
    (exceptionalRootProduct x).coeff (Fintype.card ι - j) =
      (-1)^j * (univ.val.map x).esymm j := by
  let s := univ.val.map x
  have hs : s.card = Fintype.card ι := by simp [s]
  have hh := Multiset.prod_X_sub_C_coeff s
    (show Fintype.card ι - j ≤ s.card by omega)
  rw [hs, Nat.sub_sub_self hj] at hh
  simpa only [s,Multiset.map_map,Function.comp_def,exceptionalRootProduct,Finset.prod] using hh
set_option maxHeartbeats 1100000 in
theorem exceptional_power_prefix (x y : ι → K) (r : ℕ) (hr : r ≤ Fintype.card ι)
    (h : ∀ j ≤ r, (exceptionalRootProduct x).coeff (Fintype.card ι - j) =
      (exceptionalRootProduct y).coeff (Fintype.card ι - j)) :
    ∀ j, 1 ≤ j → j ≤ r → ∑ i, x i ^ j = ∑ i, y i ^ j := by
  have he (j : ℕ) (hj : j ≤ r) : (univ.val.map x).esymm j = (univ.val.map y).esymm j := by
    have hh := h j hj
    rw [exceptional_root_coeff x (hj.trans hr), exceptional_root_coeff y (hj.trans hr)] at hh
    exact mul_left_cancel₀ (by simp) hh
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro h1 h2
    have hx := congrArg (aeval x) (psum_eq_mul_esymm_sub_sum ι K j h1)
    have hy := congrArg (aeval y) (psum_eq_mul_esymm_sub_sum ι K j h1)
    simp only [psum, map_sum, map_pow, aeval_X, map_sub, map_mul, map_natCast, map_neg, map_one,
      aeval_esymm_eq_multiset_esymm] at hx hy
    rw [hx, hy, he j h2]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨ha',ha''⟩ := mem_filter.mp ha
    obtain ⟨ha1,ha2⟩ := ha''
    have ha3 := mem_antidiagonal.mp ha'
    rw [he a.1 (by omega), ih a.2 (by omega) (by omega) (by omega)]
end Matrices
end
section -- SieveHalfGoodReduction
namespace Matrices
open Polynomial
set_option maxHeartbeats 1100000 in
noncomputable def sieveResultant (P : ℤ[X]) : ℤ :=
  resultant P (derivative P) P.natDegree (derivative P).natDegree
set_option maxHeartbeats 1100000 in
theorem sieve_simple_map {K : Type*} [Field K] [IsAlgClosed K]
    (P : ℤ[X]) (h : 0 < P.natDegree) {d : K} (hd : d ≠ 0)
    (hL : (P.leadingCoeff:K) ≠ 0) (hR : (sieveResultant P:K) ≠ 0) :
    ∃ y : K, (C d * P.map (Int.castRingHom K)).rootMultiplicity y = 1 := by
  let f := Int.castRingHom K
  let F := P.map f
  have hn : F.natDegree = P.natDegree := by
    refine le_antisymm natDegree_map_le (le_natDegree_of_ne_zero ?_)
    rw [coeff_map]
    exact hL
  have hF : F ≠ 0 := by intro hf; simp [hf] at hn; omega
  have hg : F.degree ≠ 0 := by rw [degree_eq_natDegree hF, hn]; exact_mod_cast h.ne'
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root F hg
  have hy0 : F.eval y = 0 := hy
  have hdy : (derivative F).eval y ≠ 0 := by
    intro hy'
    obtain ⟨U,V,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant P (derivative P)
      le_rfl le_rfl (Or.inl h.ne')
    have h' := congrArg (fun Q => eval y (Q.map f)) he
    change eval y ((P * U + derivative P * V).map f) =
      eval y ((C (sieveResultant P)).map f) at h'
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      eval_add, eval_mul, eval_mul, eval_C, ← derivative_map, hy0, hy', zero_mul,
      zero_mul, zero_add] at h'
    exact hR h'.symm
  have hf : C d * F ≠ 0 := mul_ne_zero (C_ne_zero.mpr hd) hF
  have hr : IsRoot (C d * F) y := by rw [IsRoot, eval_mul, hy0, mul_zero]
  refine ⟨y, Nat.le_antisymm (le_of_not_gt ?_) ((rootMultiplicity_pos hf).mpr hr)⟩
  intro hm
  have hh := ((one_lt_rootMultiplicity_iff_isRoot hf).mp hm).2
  rw [IsRoot, derivative_C_mul, eval_mul, eval_C] at hh
  exact mul_ne_zero hd hdy hh
end Matrices
end
section -- ExceptionalTraceIdeal
namespace Matrices
variable {A : Type*} [CommRing A] [IsDedekindDomain A]
set_option maxHeartbeats 1100000 in
theorem exceptional_ideal_descent (I P : Ideal A) (hp : P ≠ ⊥)
    (h : ∀ x ∈ I, x ∈ P → x ∈ P * P.radical) : I ≤ P := by
  have hj : 0 < P.radical := lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hp) Ideal.le_radical
  obtain ⟨n,hn⟩ := Ideal.exists_radical_pow_le_of_fg P P.radical.fg_of_isNoetherianRing
  have hs : I * P.radical ^ n ≤ P := Ideal.mul_le_right.trans hn
  clear hn
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    apply ih
    rw [pow_succ, ← mul_assoc] at hs
    apply (mul_le_mul_iff_right₀ hj).mp
    rw [mul_comm P.radical, mul_comm P.radical]
    intro x hx
    exact h x (Ideal.mul_le_left (Ideal.mul_le_left hx)) (hs hx)
variable (A)
set_option maxHeartbeats 1100000 in
def exceptionalTraceIdeal (a : ℤ) : Ideal A where
  carrier := {x | ∀ y, a ∣ Algebra.trace ℤ A (x*y)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy z
    rw [add_mul,map_add]
    exact dvd_add (hx z) (hy z)
  smul_mem' := by
    intro c x hx y
    rw [smul_eq_mul, mul_comm c, mul_assoc]
    exact hx _
variable {A}
set_option maxHeartbeats 1100000 in
theorem exceptional_trace_descent [CharZero A] {a p : ℤ} (hp : p ≠ 0)
    (h : ∀ x ∈ exceptionalTraceIdeal A a, ∃ n : ℕ, (p:A) ∣ x ^ n) :
    ∀ x ∈ exceptionalTraceIdeal A (p*a), (p:A) ∣ x := by
  let P := Ideal.span ({(p:A)} : Set A)
  have he : P ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (Int.cast_ne_zero.mpr hp)
  suffices hh : exceptionalTraceIdeal A (p*a) ≤ P from fun x hx =>
    Ideal.mem_span_singleton.mp (hh hx)
  apply exceptional_ideal_descent _ _ he
  intro x hx hxp
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hxp
  apply Ideal.mul_mem_mul (Ideal.subset_span (by simp))
  have hz : z ∈ exceptionalTraceIdeal A a := by
    intro y
    have hh := hx y
    rw [mul_assoc, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul] at hh
    exact (mul_dvd_mul_iff_left hp).mp hh
  obtain ⟨n,hn⟩ := h z hz
  exact ⟨n,Ideal.mem_span_singleton.mpr hn⟩
end Matrices
end
section -- ExceptionalTrace
namespace Matrices
open NumberField Module
variable {K : Type*} [Field K] [NumberField K]
set_option maxHeartbeats 1100000 in
theorem exceptional_trace_sum (E : Type*) [Field E] [CharZero E] [IsAlgClosed E]
    (x : 𝓞 K) :
    (Algebra.trace ℤ (𝓞 K) x : E) = ∑ σ : K →ₐ[ℚ] E, σ (x:K) := by
  rw [← trace_eq_sum_embeddings E, ← Algebra.coe_trace_int]
  simp
set_option maxHeartbeats 1100000 in
private lemma exceptional_dvd_descent {E : Type*} [Field E] [CharZero E]
    (σ : K →ₐ[ℚ] E) (x : 𝓞 K) {p : ℤ} (hp : p ≠ 0)
    (h : (p : integralClosure ℤ E) ∣ ⟨σ (x:K), map_isIntegral_int σ x.2⟩) :
    (p : 𝓞 K) ∣ x := by
  obtain ⟨z,hz⟩ := h
  have he : σ (x:K) = (p:E) * (z:E) := by
    exact congrArg (fun u : integralClosure ℤ E => (u:E)) hz |>.trans
      (by simp)
  have hi : IsIntegral ℤ ((x:K) / p) := by
    apply (isIntegral_algHom_iff (σ.restrictScalars ℤ) σ.injective).mp
    change IsIntegral ℤ (σ ((x:K) / p))
    rw [map_div₀, map_intCast, he, mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hp)]
    exact z.2
  refine ⟨⟨_,hi⟩, RingOfIntegers.ext ?_⟩
  change (x:K) = ((p : 𝓞 K) : K) * ((x:K) / p)
  simp
  field_simp [show (p:K) ≠ 0 from Int.cast_ne_zero.mpr hp]
set_option maxHeartbeats 1100000 in
theorem exceptional_trace_power (x : 𝓞 K) {p : ℤ} (hp : p ≠ 0)
    (h : x ∈ exceptionalTraceIdeal (𝓞 K) (p * (finrank ℚ K).factorial)) :
    (p : 𝓞 K) ∣ x ^ finrank ℚ K := by
  let E := AlgebraicClosure K
  let a (σ : K →ₐ[ℚ] E) : integralClosure ℤ E := ⟨σ (x:K), map_isIntegral_int σ x.2⟩
  have hh (i : ℕ) (hi : 1 ≤ i) (_ : i ≤ Fintype.card (K →ₐ[ℚ] E)) :
      (p : integralClosure ℤ E) * (Fintype.card (K →ₐ[ℚ] E)).factorial ∣
        ∑ σ, a σ ^ i := by
    rw [AlgHom.card]
    have ht := h (x^(i-1))
    rw [← pow_succ', Nat.sub_add_cancel hi] at ht
    obtain ⟨c,hc⟩ := ht
    refine ⟨(c : integralClosure ℤ E), Subtype.ext ?_⟩
    have hu := exceptional_trace_sum E (x^i)
    rw [hc, Int.cast_mul, Int.cast_mul, Int.cast_natCast] at hu
    simpa [a] using! hu.symm
  let j : K →ₐ[ℚ] E := IsScalarTower.toAlgHom ℚ K E
  have ha := exceptional_power_dvd a hh j
  rw [AlgHom.card] at ha
  apply exceptional_dvd_descent j _ hp
  have he : (⟨j ((x ^ finrank ℚ K : 𝓞 K):K),
      map_isIntegral_int j (x^finrank ℚ K : 𝓞 K).2⟩ : integralClosure ℤ E) =
      a j ^ finrank ℚ K := by
    apply Subtype.ext
    simp [a]
  exact dvd_trans ha (dvd_of_eq he.symm)
set_option maxHeartbeats 1100000 in
theorem exceptional_trace_divisible (x : 𝓞 K) {p : ℤ} (hp : p ≠ 0)
    (h : ∀ y : 𝓞 K, p^2 * (finrank ℚ K).factorial ∣ Algebra.trace ℤ _ (x*y)) :
    (p : 𝓞 K) ∣ x := by
  rw [pow_two, mul_assoc] at h
  exact exceptional_trace_descent hp
    (fun z hz => ⟨_,exceptional_trace_power z hp hz⟩) x h
end Matrices
end
section -- IntegerBasisDet
namespace Matrices
open Module
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ (ι → ℤ))
set_option maxHeartbeats 1100000 in
theorem integer_basis_det_unit :
    IsUnit (Matrix.of fun i j => b j i).det := by
  have he : (Pi.basisFun ℤ ι).toMatrix b = Matrix.of fun i j => b j i := by
    ext i j
    rw [Basis.toMatrix_apply, Pi.basisFun_repr, Matrix.of_apply]
  rw [← he, ← Basis.det_apply]
  exact (Pi.basisFun ℤ ι).isUnit_det b
set_option maxHeartbeats 1100000 in
theorem integer_basis_det :
    (Matrix.of fun i j => b j i).det = 1 ∨ (Matrix.of fun i j => b j i).det = -1 :=
  Int.isUnit_eq_one_or (integer_basis_det_unit b)
end Matrices
end
section -- ExceptionalSmith
namespace Matrices
open Matrix Module Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 1100000 in
theorem exceptional_smith (A : Matrix ι ι ℤ) (ha : A.det ≠ 0) :
    ∃ (X Y : Basis ι ℤ (ι → ℤ)) (d : ι → ℤ), (∀ i, d i ≠ 0) ∧
      ∀ i, A *ᵥ X i = d i • Y i := by
  let f := A.toLin'
  let e := LinearEquiv.ofInjective f (show Function.Injective f from
    mulVec_injective_of_det_ne_zero ha)
  have he : finrank ℤ (LinearMap.range f) = finrank ℤ (ι → ℤ) := e.finrank_eq.symm
  let b := Pi.basisFun ℤ ι
  refine ⟨(Submodule.smithNormalFormBotBasis b he).map e.symm,
    Submodule.smithNormalFormTopBasis b he, Submodule.smithNormalFormCoeffs b he,
    Submodule.smithNormalFormCoeffs_ne_zero b he, ?_⟩
  intro i
  rw [Basis.map_apply, ← Submodule.smithNormalFormBotBasis_def b he]
  exact congrArg Subtype.val (e.apply_symm_apply _)
variable {A : Matrix ι ι ℤ} {X Y : Basis ι ℤ (ι → ℤ)} {d : ι → ℤ}
set_option maxHeartbeats 1100000 in
lemma exceptional_smith_matrix (he : ∀ i, A *ᵥ X i = d i • Y i) :
    A * (Matrix.of fun i j => X j i) = (Matrix.of fun i j => Y j i) * diagonal d := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.of_apply, mul_comm]
  exact congrFun (he j) i
set_option maxHeartbeats 1100000 in
lemma exceptional_smith_det (he : ∀ i, A *ᵥ X i = d i • Y i) :
    A.det.natAbs = ∏ i, (d i).natAbs := by
  have hh := congrArg (fun M => (Matrix.det M).natAbs) (exceptional_smith_matrix he)
  simp only [det_mul, Int.natAbs_mul, det_diagonal] at hh
  have hu (b : Basis ι ℤ (ι → ℤ)) : (Matrix.of fun i j => b j i).det.natAbs = 1 := by
    rcases integer_basis_det b with h|h <;> simp [h]
  rw [hu, hu, mul_one, one_mul] at hh
  rw [hh]
  exact map_prod Int.natAbsHom _ _
set_option maxHeartbeats 1100000 in
lemma exceptional_smith_rank (he : ∀ i, A *ᵥ X i = d i • Y i)
    (F : Type*) [Field F] [DecidableEq F] :
    (A.map (Int.castRingHom F)).rank = Fintype.card {i // (d i : F) ≠ 0} := by
  let φ := Int.castRingHom F
  have hh := congrArg φ.mapMatrix (exceptional_smith_matrix he)
  rw [map_mul, map_mul] at hh
  have hu (b : Basis ι ℤ (ι → ℤ)) : IsUnit (φ.mapMatrix (Matrix.of fun i j => b j i)).det := by
    rw [← RingHom.map_det]
    exact (integer_basis_det_unit b).map φ
  have hz : φ.mapMatrix (diagonal d) = diagonal (fun i => (d i:F)) := by
    ext i j
    simp [diagonal_apply, φ]
  rw [hz] at hh
  have hr := congrArg Matrix.rank hh
  rw [rank_mul_eq_left_of_isUnit_det _ _ (hu X), rank_mul_eq_right_of_isUnit_det _ _ (hu Y),
    rank_diagonal] at hr
  exact hr
end Matrices
end
section -- ExceptionalSmithBound
namespace Matrices
open Matrix Module Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p a : ℕ}
set_option maxHeartbeats 1100000 in
lemma exceptional_scalar_factor {d : ℤ} (hp : p.Prime) (ha : a ≠ 0) (hd : d ≠ 0)
    (h : ∀ u : ℤ, (p:ℤ)^2 * a ∣ u * d → (p:ℤ) ∣ u) :
    d.natAbs.factorization p ≤ 1 + a.factorization p := by
  by_contra! hle
  have hh : p^(2 + a.factorization p) ∣ d.natAbs :=
    (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hd)).mpr (by omega)
  let u := ordCompl[p] a
  have hu : p^2*a ∣ u*d.natAbs := by
    have he : p^2*a = u*p^(2+a.factorization p) := by
      rw [pow_add]
      calc
        _ = p^2 * (ordProj[p] a * u) := by rw [show ordProj[p] a * u = a from
            Nat.ordProj_mul_ordCompl_eq_self a p]
        _ = _ := by ring
    rw [he]
    exact mul_dvd_mul_left u hh
  have hz : (p:ℤ) ∣ (u:ℤ) := h u (Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using hu))
  exact Nat.not_dvd_ordCompl hp ha (by exact_mod_cast hz)
set_option maxHeartbeats 1100000 in
def ExceptionalSmithCondition (A : Matrix ι ι ℤ) (p a : ℕ) : Prop :=
  ∀ x : ι → ℤ, (∀ i, (p:ℤ)^2 * a ∣ (A *ᵥ x) i) → ∀ i, (p:ℤ) ∣ x i
set_option maxHeartbeats 1100000 in
omit [DecidableEq ι] in
theorem exceptional_smith_bound {A : Matrix ι ι ℤ} (hp : p.Prime) (ha : a ≠ 0)
    (h : ExceptionalSmithCondition A p a)
    {X Y : Basis ι ℤ (ι → ℤ)} {d : ι → ℤ}
    (hd : ∀ i, d i ≠ 0) (he : ∀ i, A *ᵥ X i = d i • Y i) (i : ι) :
    (d i).natAbs.factorization p ≤ 1 + a.factorization p := by
  apply exceptional_scalar_factor hp ha (hd i)
  intro u hu
  have hx : ∀ j, (p:ℤ) ∣ (u • X i) j := h _ (fun j => by
    rw [Matrix.mulVec_smul, he, smul_smul, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_of_dvd_left hu _)
  choose z hz using hx
  have hh : u • X i = (p:ℤ) • z := funext hz
  have hh' := congrArg (fun x => X.repr x i) hh
  simp only [map_smul, Finsupp.smul_apply, X.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at hh'
  exact ⟨_,hh'⟩
set_option maxHeartbeats 1100000 in
theorem exceptional_det_bound {A : Matrix ι ι ℤ} (hp : p.Prime) (ha : a ≠ 0)
    (hA : A.det ≠ 0) (h : ExceptionalSmithCondition A p a) :
    A.det.natAbs.factorization p ≤ Fintype.card ι * (1+a.factorization p) := by
  obtain ⟨X,Y,d,hd,he⟩ := exceptional_smith A hA
  rw [exceptional_smith_det he, Nat.factorization_prod_apply
    (fun i _ => Int.natAbs_ne_zero.mpr (hd i))]
  simpa using sum_le_sum (s := univ) (fun i _ => exceptional_smith_bound hp ha h hd he i)
set_option maxHeartbeats 1100000 in
theorem exceptional_det_rank {A : Matrix ι ι ℤ} (hp : p.Prime)
    (ha : ¬p ∣ a) (hA : A.det ≠ 0) (h : ExceptionalSmithCondition A p a)
    (F : Type*) [Field F] [CharP F p] :
    A.det.natAbs.factorization p + (A.map (Int.castRingHom F)).rank = Fintype.card ι := by
  classical
  obtain ⟨X,Y,d,hd,he⟩ := exceptional_smith A hA
  have ha0 : a ≠ 0 := by intro he'; simp [he'] at ha
  have hi (i : ι) : (d i).natAbs.factorization p = if (d i:F) = 0 then 1 else 0 := by
    have hu := exceptional_smith_bound hp ha0 h hd he i
    rw [Nat.factorization_eq_zero_of_not_dvd ha] at hu
    have hh : (d i:F) = 0 ↔ p ∣ (d i).natAbs := by
      rw [CharP.intCast_eq_zero_iff F p, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    split
    · exact Nat.le_antisymm hu ((hp.dvd_iff_one_le_factorization
        (Int.natAbs_ne_zero.mpr (hd i))).mp (hh.mp (by assumption)))
    · exact Nat.factorization_eq_zero_of_not_dvd (hh.not.mp (by assumption))
  rw [exceptional_smith_det he, Nat.factorization_prod_apply
    (fun i _ => Int.natAbs_ne_zero.mpr (hd i)), exceptional_smith_rank he F]
  simp_rw [hi]
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← Fintype.card_subtype]
  rw [Fintype.card_subtype_compl (fun i => (d i:F) = 0)]
  exact Nat.add_sub_of_le (Fintype.card_subtype_le _)
end Matrices
end
section -- ExceptionalDiscriminant
namespace Matrices
open NumberField Module Algebra Matrix
variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*} [Fintype ι] {p : ℕ}
set_option maxHeartbeats 1100000 in
theorem exceptional_trace_matrix (b : Basis ι ℤ (𝓞 K)) (hp : p.Prime) :
    ExceptionalSmithCondition (traceMatrix ℤ b) p (finrank ℚ K).factorial := by
  intro v hv i
  let x := b.equivFun.symm v
  have he : b.equivFun x = v := b.equivFun.apply_symm_apply _
  have hx : ((p:ℤ):𝓞 K) ∣ x := by
    refine exceptional_trace_divisible x (Int.natCast_ne_zero.mpr hp.ne_zero) ?_
    intro y
    rw [← b.sum_repr y, Finset.mul_sum, map_sum]
    refine Finset.dvd_sum fun j _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
    apply dvd_mul_of_dvd_right
    have hh := hv j
    rw [← he, traceMatrix_of_basis_mulVec] at hh
    exact hh
  obtain ⟨z,hz⟩ := hx
  rw [← he, hz, ← zsmul_eq_mul, map_smul, Pi.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _
variable (K)
set_option maxHeartbeats 1100000 in
theorem exceptional_discr_wild (hp : p.Prime) :
    (discr K).natAbs.factorization p ≤
      finrank ℚ K * (1+(finrank ℚ K).factorial.factorization p) := by
  have h := exceptional_det_bound hp (Nat.factorial_ne_zero _)
    (discr_ne_zero K) (exceptional_trace_matrix (RingOfIntegers.basis K) hp)
  rw [← finrank_eq_card_basis (RingOfIntegers.basis K), RingOfIntegers.rank] at h
  exact h
variable {K}
set_option maxHeartbeats 1100000 in
theorem exceptional_discr_rank (b : Basis ι ℤ (𝓞 K)) [DecidableEq ι]
    (hp : p.Prime) (hlarge : finrank ℚ K < p)
    (F : Type*) [Field F] [CharP F p] :
    (discr K).natAbs.factorization p +
      ((traceMatrix ℤ b).map (Int.castRingHom F)).rank = finrank ℚ K := by
  have hn : (traceMatrix ℤ b).det ≠ 0 := by
    rw [← Algebra.discr_def, NumberField.discr_eq_discr K b]
    exact discr_ne_zero K
  have ha : ¬p ∣ (finrank ℚ K).factorial := by
    rw [hp.dvd_factorial]
    exact not_le.mpr hlarge
  have hh := exceptional_det_rank hp ha hn (exceptional_trace_matrix b hp) F
  rw [← Algebra.discr_def, NumberField.discr_eq_discr K b, ← finrank_eq_card_basis b,
    RingOfIntegers.rank] at hh
  exact hh
end Matrices
end
section -- ExceptionalTraceRank
namespace Matrices
open Matrix Module Finset
variable {ι κ J A F : Type*} [Fintype ι] [Fintype κ] [Fintype J] [CommRing A] [Field F]
set_option maxHeartbeats 1100000 in
lemma exceptional_embedding_independent (b : Basis ι ℤ A) (ρ : κ → A →+* F)
    (hi : Function.Injective ρ) :
    LinearIndependent F (Matrix.of fun j i => ρ j (b i)).row := by
  have h : LinearIndependent F (fun j => (ρ j : A → F)) :=
    (linearIndependent_monoidHom A F).comp (fun j => (ρ j).toMonoidHom) fun _ _ he =>
      hi (RingHom.ext fun x => DFunLike.congr_fun he x)
  refine Fintype.linearIndependent_iff.mpr fun c hc => Fintype.linearIndependent_iff.mp h c ?_
  funext x
  have hh (i : ι) : ∑ j, c j * ρ j (b i) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row, of_apply, Pi.zero_apply]
      using congrFun hc i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  conv_lhs => arg 2; ext j; arg 2; rw [← b.sum_repr x]
  simp only [map_sum, map_mul, map_intCast, zsmul_eq_mul, mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => by
    simp_rw [mul_left_comm (c _) ((b.repr x i):F), ← mul_sum, hh, mul_zero]
set_option maxHeartbeats 1100000 in
lemma exceptional_weighted_rank [DecidableEq κ] (B : Matrix κ ι F)
    (hB : LinearIndependent F B.row) (w : κ → F) (hw : ∀ i, w i ≠ 0) :
    (B.transpose * diagonal w * B).rank = Fintype.card κ := by
  have h : Function.Injective B.transpose.mulVecLin := Matrix.mulVec_injective_iff.mpr
    (by rw [Matrix.col_transpose]; exact hB)
  have he : IsUnit (diagonal w).det := by
    rw [det_diagonal]
    exact isUnit_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ => hw i)
  rw [Matrix.mul_assoc, rank, mulVecLin_mul, LinearMap.range_comp,
    ← (Submodule.equivMapOfInjective B.transpose.mulVecLin h _).finrank_eq]
  exact (rank_mul_eq_right_of_isUnit_det _ _ he).trans hB.rank_matrix
set_option maxHeartbeats 1100000 in
theorem exceptional_trace_rank {p : ℕ} [CharP F p] (hp : Fintype.card J < p)
    (b : Basis ι ℤ A) (ρ : J → A →+* F)
    (T : Matrix ι ι F) (ht : ∀ i j, T i j = ∑ σ, ρ σ (b i * b j)) :
    T.rank = Nat.card (Set.range ρ) := by
  classical
  let R := Set.range ρ
  let : Fintype R := Set.fintypeRange ρ
  let r (σ : J) : R := ⟨ρ σ, Set.mem_range_self σ⟩
  let B : Matrix R ι F := Matrix.of fun j i => j.val (b i)
  let w (a : R) : F := ((univ.filter fun σ => r σ = a).card:ℕ)
  have hw (a : R) : w a ≠ 0 := by
    obtain ⟨σ,hσ⟩ := a.property
    have hh : r σ = a := Subtype.ext hσ
    unfold w
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (card_pos.mpr ⟨σ,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)
      ((card_le_univ _).trans_lt hp)
  have he : T = B.transpose * diagonal w * B := by
    ext i j
    rw [ht, Matrix.mul_apply, ← sum_fiberwise_of_maps_to (s := univ) (t := univ)
      (g := r) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun a _ => ?_
    have ha (σ : J) (hσ : σ ∈ univ.filter (fun t => r t = a)) :
        ρ σ (b i * b j) = B a i * B a j := by
      rw [← (mem_filter.mp hσ).2, map_mul]
      rfl
    rw [sum_congr rfl ha, sum_const, nsmul_eq_mul, Matrix.mul_diagonal, transpose_apply]
    unfold w
    ring
  rw [he,Nat.card_eq_fintype_card]
  exact exceptional_weighted_rank B (exceptional_embedding_independent b
    (fun a : R => a.val) Subtype.val_injective) w hw
end Matrices
end
section -- ExceptionalReductionRank
namespace Matrices
open NumberField Module Algebra Matrix
variable {K L F J : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field F] [Fintype J] {p : ℕ}
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalReduction (r : 𝓞 L →+* F) (σ : K →ₐ[ℚ] L) : 𝓞 K →+* F :=
  r.comp (RingOfIntegers.mapRingHom σ.toRingHom)
set_option maxHeartbeats 1100000 in
theorem exceptional_trace_reduction (σ : J → K →ₐ[ℚ] L) (hi : Function.Injective σ)
    (hc : Fintype.card J = finrank ℚ K) (r : 𝓞 L →+* F) (x : 𝓞 K) :
    (Algebra.trace ℤ (𝓞 K) x : F) = ∑ j, exceptionalReduction r (σ j) x := by
  let E := AlgebraicClosure L
  let θ := IsScalarTower.toAlgHom ℚ L E
  let f (j : J) := θ.comp (σ j)
  have hf : Function.Injective f := by
    intro i j h
    apply hi
    ext z
    exact θ.injective (DFunLike.congr_fun h z)
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by rw [AlgHom.card, hc]⟩
  have he : (Algebra.trace ℤ (𝓞 K) x : 𝓞 L) =
      ∑ j, RingOfIntegers.mapRingHom (σ j).toRingHom x := by
    apply RingOfIntegers.ext
    apply θ.injective
    change θ (algebraMap (𝓞 L) L _) = θ (algebraMap (𝓞 L) L _)
    rw [map_intCast, map_intCast, map_sum, map_sum, exceptional_trace_sum E,
      ← Equiv.sum_comp (Equiv.ofBijective f hb)]
    rfl
  rw [← map_intCast r, he, map_sum]
  rfl
set_option maxHeartbeats 1100000 in
theorem exceptional_reduction_card (σ : J → K →ₐ[ℚ] L) (hi : Function.Injective σ)
    (hc : Fintype.card J = finrank ℚ K) (r : 𝓞 L →+* F)
    [CharP F p] (hp : p.Prime) (hl : finrank ℚ K < p) :
    (discr K).natAbs.factorization p +
      Nat.card (Set.range (fun j => exceptionalReduction r (σ j))) = finrank ℚ K := by
  classical
  let b := RingOfIntegers.basis K
  have hh := exceptional_discr_rank b hp hl F
  have ht := exceptional_trace_rank (hc.trans_lt hl) b
    (fun j => exceptionalReduction r (σ j)) ((traceMatrix ℤ b).map (Int.castRingHom F))
    (fun i j => by
      rw [Matrix.map_apply, traceMatrix_apply, traceForm_apply]
      exact exceptional_trace_reduction σ hi hc r _)
  rw [ht] at hh
  exact hh
end Matrices
end
section -- ExceptionalInertia
namespace Matrices
open NumberField Module Algebra Matrix
variable {L F : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    [Field F] {p : ℕ} [CharP F p]
set_option maxHeartbeats 1100000 in
theorem exceptional_inertia_collision (r : 𝓞 L →+* F) (hp : (p:ℤ) ∣ discr L) :
    ¬ Function.Injective (fun g : Gal(L/ℚ) => exceptionalReduction r g.toAlgHom) := by
  classical
  intro hi
  have hc : Fintype.card Gal(L/ℚ) = finrank ℚ L := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  let b₀ := RingOfIntegers.basis L
  let e := Fintype.equivOfCardEq (α := Free.ChooseBasisIndex ℤ (𝓞 L)) (β := Gal(L/ℚ))
    (by rw [← finrank_eq_card_basis b₀, RingOfIntegers.rank, hc])
  let b := b₀.reindex e
  let ρ := fun g : Gal(L/ℚ) => exceptionalReduction r g.toAlgHom
  let B : Matrix Gal(L/ℚ) Gal(L/ℚ) F := Matrix.of fun g i => ρ g (b i)
  have he : (Int.castRingHom F).mapMatrix (traceMatrix ℤ b) = B.transpose * B := by
    ext i j
    rw [Matrix.mul_apply]
    have hu := exceptional_trace_reduction (fun g : Gal(L/ℚ) => g.toAlgHom)
      (by intro g h he; ext x; exact DFunLike.congr_fun he x) hc r (b i * b j)
    simp only [map_mul] at hu
    exact hu
  have hd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp (exceptional_embedding_independent b ρ hi))
  have hh := congrArg Matrix.det he
  rw [← RingHom.map_det, ← Algebra.discr_def, NumberField.discr_eq_discr L b, det_mul,
    det_transpose] at hh
  have hz : (Int.castRingHom F) (discr L) = 0 := (CharP.intCast_eq_zero_iff F p _).mpr hp
  exact mul_ne_zero hd.ne_zero hd.ne_zero (hh.symm.trans hz)
set_option maxHeartbeats 1100000 in
theorem exceptional_inertia_element (r : 𝓞 L →+* F) (hp : (p:ℤ) ∣ discr L) :
    ∃ g : Gal(L/ℚ), g ≠ 1 ∧ ∀ z : 𝓞 L, exceptionalReduction r g.toAlgHom z = r z := by
  have hh := exceptional_inertia_collision r hp
  unfold Function.Injective at hh
  push Not at hh
  obtain ⟨g,h,he,hn⟩ := hh
  refine ⟨g*h⁻¹, fun hgh => hn (mul_inv_eq_one.mp hgh), fun z => ?_⟩
  let u := RingOfIntegers.mapRingHom (h⁻¹).toAlgHom.toRingHom z
  have hz : RingOfIntegers.mapRingHom h.toAlgHom.toRingHom u = z := by
    apply RingOfIntegers.ext
    change h (h.symm (z:L)) = _
    exact h.apply_symm_apply _
  change exceptionalReduction r g.toAlgHom u = _
  rw [he]
  exact congrArg r hz
end Matrices
end
section -- ExceptionalSwap
namespace Matrices
open Equiv
set_option maxHeartbeats 1100000 in
theorem exceptional_one_collision {ι R : Type*} [Fintype ι] [DecidableEq ι] (ρ : ι → R)
    (hc : 1 + Nat.card (Set.range ρ) = Fintype.card ι)
    (σ : Perm ι) (hn : σ ≠ 1) (hs : ∀ i, ρ (σ i) = ρ i) :
    σ.IsSwap := by
  classical
  have hh : ∃ i, σ i ≠ i := by
    by_contra! h
    exact hn (Equiv.ext h)
  obtain ⟨i,hi⟩ := hh
  let : Fintype (Set.range ρ) := Set.fintypeRange ρ
  let g : {j // j ≠ i} → Set.range ρ := fun j => ⟨ρ j, Set.mem_range_self _⟩
  have hg : Function.Bijective g := by
    apply (Fintype.bijective_iff_surjective_and_card g).mpr
    constructor
    · rintro ⟨_,j,rfl⟩
      by_cases hj : j = i
      · subst j
        exact ⟨⟨σ i,hi⟩,Subtype.ext (hs i)⟩
      · exact ⟨⟨j,hj⟩,rfl⟩
    · rw [Nat.card_eq_fintype_card] at hc
      rw [Fintype.card_subtype_compl (fun j => j = i)]
      have he : Fintype.card {j // j = i} = 1 := Fintype.card_unique
      omega
  have hf (j : ι) (hj : j ≠ i) (hj' : σ j ≠ i) : σ j = j := by
    exact congrArg Subtype.val (hg.injective
      (show g ⟨σ j,hj'⟩ = g ⟨j,hj⟩ from Subtype.ext (hs j)))
  have he : σ (σ i) = i := by
    by_contra h
    exact hi (σ.injective (hf (σ i) hi h))
  have heq : σ = swap i (σ i) := by
    ext j
    by_cases hj : j = i
    · rw [hj, swap_apply_left]
    by_cases hj' : j = σ i
    · rw [hj', he, swap_apply_right]
    rw [swap_apply_of_ne_of_ne hj hj']
    exact hf _ hj (fun h => hj' (σ.injective (h.trans he.symm)))
  rw [heq]
  exact Perm.swap_isSwap_iff.mpr hi.symm
end Matrices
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
section -- ExceptionalTame
namespace Matrices
open scoped Classical
open NumberField Module MulAction
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalAction : Gal(L/ℚ) →* Equiv.Perm (K →ₐ[ℚ] L) where
  toFun g :=
    { toFun := fun σ => g.toAlgHom.comp σ
      invFun := fun σ => g.symm.toAlgHom.comp σ
      left_inv := fun σ => by ext; simp
      right_inv := fun σ => by ext; simp }
  map_one' := by ext; rfl
  map_mul' := by intros; ext; rfl
variable {K L} [IsGalois ℚ L] [Algebra K L] {p : ℕ}
set_option maxHeartbeats 1100000 in
theorem exceptional_tame_swap
    (hc : Fintype.card (K →ₐ[ℚ] L) = finrank ℚ K)
    (hi : Function.Injective (exceptionalAction K L))
    (hp : p.Prime) (hl : finrank ℚ K < p)
    (hd : (discr K).natAbs.factorization p = 1) :
    ∃ g : Gal(L/ℚ), (exceptionalAction K L g).IsSwap := by
  classical
  let inst : Fact p.Prime := ⟨hp⟩
  have hk : p ∣ (discr K).natAbs := (hp.dvd_iff_one_le_factorization
    (Int.natAbs_ne_zero.mpr (discr_ne_zero K))).mpr hd.ge
  have hl' : (p:ℤ) ∣ discr L := dvd_trans
    (show (p:ℤ) ∣ discr K from Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using hk))
    (NumberField.discr_dvd_discr K L)
  obtain ⟨r,_,_⟩ := exists_integral_frobenius L p
  obtain ⟨g,hg,hg'⟩ := exceptional_inertia_element r hl'
  have hr := exceptional_reduction_card id Function.injective_id hc r hp hl
  rw [hd, ← hc] at hr
  refine ⟨g, exceptional_one_collision (fun σ : K →ₐ[ℚ] L => exceptionalReduction r σ)
    hr _ (fun h => hg (hi (h.trans (map_one _).symm))) ?_⟩
  intro σ
  exact RingHom.ext fun x => hg' (RingOfIntegers.mapRingHom σ.toRingHom x)
set_option maxHeartbeats 1100000 in
theorem exceptional_tame_bounds
    (hc : Fintype.card (K →ₐ[ℚ] L) = finrank ℚ K)
    (hi : Function.Injective (exceptionalAction K L))
    (hprim : IsPreprimitive (exceptionalAction K L).range (K →ₐ[ℚ] L))
    (hproper : (exceptionalAction K L).range ≠ ⊤)
    (hp : p.Prime) (hl : finrank ℚ K < p) (hd : p ∣ (discr K).natAbs) :
    2 ≤ (discr K).natAbs.factorization p ∧ (discr K).natAbs.factorization p < finrank ℚ K := by
  classical
  have hk := (hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr (discr_ne_zero K))).mp hd
  constructor
  · by_contra! h
    obtain ⟨g,hg⟩ := exceptional_tame_swap hc hi hp hl (by omega)
    exact hproper (Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem
      hprim _ hg ⟨g,rfl⟩)
  · let inst : Fact p.Prime := ⟨hp⟩
    obtain ⟨r,_,_⟩ := exists_integral_frobenius L p
    have hr := exceptional_reduction_card id Function.injective_id hc r hp hl
    have hh : Nonempty (K →ₐ[ℚ] L) := Fintype.card_pos_iff.mp (hc.symm ▸ Module.finrank_pos)
    have hpos : 0 < Nat.card (Set.range (fun j : K →ₐ[ℚ] L => exceptionalReduction r (id j))) :=
      Nat.card_pos
    omega
end Matrices
end
section -- ExceptionalRootAction
namespace Matrices
open NumberField Module Polynomial MulAction
variable (f : ℚ[X]) [h : Fact (Irreducible f)]
set_option maxHeartbeats 1100000 in
instance exceptionalRootNumberField : NumberField (AdjoinRoot f) where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot f)).injective
  to_finiteDimensional := Module.Finite.of_basis (AdjoinRoot.powerBasis h.out.ne_zero).basis
set_option maxHeartbeats 1100000 in
omit h in
instance exceptionalSplitNumberField : NumberField f.SplittingField where
set_option maxHeartbeats 1100000 in
theorem exceptional_root_degree : finrank ℚ (AdjoinRoot f) = f.natDegree :=
  (AdjoinRoot.powerBasis h.out.ne_zero).finrank
set_option maxHeartbeats 1100000 in
theorem exceptional_embedding_card :
    Fintype.card (AdjoinRoot f →ₐ[ℚ] f.SplittingField) = finrank ℚ (AdjoinRoot f) := by
  rw [exceptional_root_degree f, ← Polynomial.card_rootSet_eq_natDegree h.out.separable
    (SplittingField.splits f)]
  refine Fintype.card_congr ((AdjoinRoot.equiv f.SplittingField ℚ f h.out.ne_zero).trans ?_)
  exact (Equiv.refl _).subtypeEquiv (fun _ => by simp [mem_rootSet]; intro _; exact Iff.rfl)
set_option maxHeartbeats 1100000 in
theorem exceptional_root_action_injective :
    Function.Injective (exceptionalAction (AdjoinRoot f) f.SplittingField) := by
  intro g h' hg
  apply Polynomial.Gal.ext (p := f)
  intro x hx
  let e := AdjoinRoot.equiv f.SplittingField ℚ f h.out.ne_zero
  obtain ⟨σ,he⟩ := e.surjective ⟨x,by simpa only [mem_aroots, mem_rootSet] using! hx⟩
  have hx' : σ (AdjoinRoot.root f) = x := congrArg Subtype.val he
  rw [← hx']
  exact DFunLike.congr_fun (Equiv.ext_iff.mp hg σ) (AdjoinRoot.root f)
set_option maxHeartbeats 1100000 in
theorem exceptional_root_tame
    (hprim : IsPreprimitive (exceptionalAction (AdjoinRoot f) f.SplittingField).range
      (AdjoinRoot f →ₐ[ℚ] f.SplittingField))
    (hproper : (exceptionalAction (AdjoinRoot f) f.SplittingField).range ≠ ⊤)
    {p : ℕ} (hp : p.Prime) (hl : f.natDegree < p) (hd : p ∣ (discr (AdjoinRoot f)).natAbs) :
    2 ≤ (discr (AdjoinRoot f)).natAbs.factorization p ∧
      (discr (AdjoinRoot f)).natAbs.factorization p < f.natDegree := by
  let e := exceptional_embedding_card f
  have hn : Nonempty (AdjoinRoot f →ₐ[ℚ] f.SplittingField) :=
    Fintype.card_pos_iff.mp (by rw [e]; exact finrank_pos)
  let σ := Classical.choice hn
  let : Algebra (AdjoinRoot f) f.SplittingField := σ.toRingHom.toAlgebra
  have : IsGalois ℚ f.SplittingField := by
    exact { to_normal := Polynomial.SplittingField.instNormal f }
  rw [← exceptional_root_degree f] at hl ⊢
  exact exceptional_tame_bounds e (exceptional_root_action_injective f) hprim hproper hp hl hd
end Matrices
end
section -- ExceptionalRootReduction
namespace Matrices
open NumberField Module Polynomial Finset
set_option maxHeartbeats 1100000 in
lemma exceptional_distinct_product {J R : Type*} [Fintype J] [CommRing R] [IsDomain R]
    (x : J → R) (hi : Function.Injective x) (P : R[X]) (hm : P.Monic)
    (hd : P.natDegree = Fintype.card J) (hr : ∀ i, P.IsRoot (x i)) :
    P = ∏ i, (X - C (x i)) := by
  classical
  have hh : univ.val.map x ≤ P.roots := by
    refine (Multiset.le_iff_subset (Multiset.Nodup.map hi univ.nodup)).mpr ?_
    intro z hz
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
    exact (mem_roots hm.ne_zero).mpr (hr i)
  have he := Multiset.eq_of_le_of_card_le hh (P.card_roots'.trans_eq (by simp [hd]))
  have hcard : P.roots.card = P.natDegree := by rw [← he]; simp [hd]
  have hx := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hcard
  rw [← he, Multiset.map_map] at hx
  exact hx.symm
variable {K L F J : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field F] [Fintype J] {p : ℕ}
set_option maxHeartbeats 1100000 in
theorem exceptional_root_reduction (σ : J → K →ₐ[ℚ] L) (hi : Function.Injective σ)
    (hc : Fintype.card J = finrank ℚ K) (r : 𝓞 L →+* F)
    [CharP F p] (hp : p.Prime) (hl : finrank ℚ K < p)
    (P : ℤ[X]) (hm : P.Monic) (hd : P.natDegree = finrank ℚ K)
    (a : 𝓞 K) (ha : aeval a P = 0)
    (hs : Function.Injective (fun j => σ j (a:K))) :
    ∃ x : J → F, P.map (Int.castRingHom F) = exceptionalRootProduct x ∧
      Nat.card (Set.range x) ≤ P.natDegree - (discr K).natAbs.factorization p := by
  classical
  let v (j : J) := RingOfIntegers.mapRingHom (σ j).toRingHom a
  have hv : Function.Injective v := fun i j he => hs (congrArg (fun z : 𝓞 L => (z:L)) he)
  have hr (j : J) : (P.map (algebraMap ℤ (𝓞 L))).IsRoot (v j) := by
    let ψ := RingOfIntegers.mapRingHom (σ j).toRingHom
    rw [IsRoot, eval_map_algebraMap]
    change aeval (ψ.toIntAlgHom a) P = 0
    rw [aeval_algHom_apply, ha, map_zero]
  have he := exceptional_distinct_product v hv _ (hm.map _) ((hm.natDegree_map _).trans
    (hd.trans hc.symm)) hr
  let ρ (j : J) := exceptionalReduction r (σ j)
  refine ⟨fun j => ρ j a, ?_, ?_⟩
  · have hh := congrArg (Polynomial.map r) he
    rw [Polynomial.map_map, Subsingleton.elim (r.comp (algebraMap ℤ (𝓞 L))) (Int.castRingHom F),
      Polynomial.map_prod] at hh
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hh
    exact hh
  · have hh : (discr K).natAbs.factorization p + Nat.card (Set.range ρ) = finrank ℚ K :=
      exceptional_reduction_card σ hi hc r hp hl
    have hu := Nat.card_image_le (f := fun z : 𝓞 K →+* F => z a) (Set.finite_range ρ)
    rw [← Set.range_comp] at hu
    exact hu.trans (by omega)
end Matrices
end
section -- ExceptionalModular
namespace Matrices
open NumberField Module Polynomial
set_option maxHeartbeats 1100000 in
theorem exceptional_modular {n p : ℕ} [hp : Fact p.Prime] (hl : n < p)
    (P : ℤ[X]) (hm : P.Monic) (hd : P.natDegree = n)
    (f : ℚ[X]) [h : Fact (Irreducible f)] (he : P.map (algebraMap ℤ ℚ) = f) :
    ∃ x : Fin n → AlgebraicClosure (ZMod p),
      P.map (Int.castRingHom _) = exceptionalRootProduct x ∧
      Nat.card (Set.range x) ≤ n - (discr (AdjoinRoot f)).natAbs.factorization p := by
  classical
  have hc : finrank ℚ (AdjoinRoot f) = n := by
    rw [exceptional_root_degree, ← he, hm.natDegree_map, hd]
  have hi : aeval (AdjoinRoot.root f) P = 0 := by
    rw [AdjoinRoot.aeval_eq_of_algebra, he, AdjoinRoot.mk_self]
  let a : 𝓞 (AdjoinRoot f) := ⟨_,⟨P,hm,hi⟩⟩
  have ha : aeval a P = 0 := by
    apply Subtype.ext
    change (IsScalarTower.toAlgHom ℤ (𝓞 (AdjoinRoot f)) (AdjoinRoot f)) (aeval a P) = 0
    rw [← aeval_algHom_apply]
    exact hi
  let e : Fin n ≃ (AdjoinRoot f →ₐ[ℚ] f.SplittingField) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, exceptional_embedding_card, hc])
  have hs : Function.Injective (fun j => e j (a:AdjoinRoot f)) :=
    fun _ _ heq => e.injective (AdjoinRoot.algHom_ext heq)
  let : IsGalois ℚ f.SplittingField := by
    exact { to_normal := Polynomial.SplittingField.instNormal f }
  obtain ⟨r,_,_⟩ := exists_integral_frobenius f.SplittingField p
  simpa only [hd] using exceptional_root_reduction e e.injective
    ((Fintype.card_fin _).trans hc.symm) r hp.out (hc.trans_lt hl)
    P hm (hd.trans hc.symm) a ha hs
end Matrices
end
section -- ExceptionalQ
namespace Matrices
open Polynomial
variable {K : Type*} [Field K] {n : ℕ} {g : K[X]}
set_option maxHeartbeats 1100000 in
lemma exceptional_derivative_degree (hm : g.Monic) (hd : g.natDegree = n)
    (hn : (n:K) ≠ 0) :
    (derivative g).natDegree = n-1 ∧ (derivative g).leadingCoeff = n := by
  have hp : 1 ≤ n := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
  have hc : (derivative g).coeff (n-1) = n := by
    rw [coeff_derivative, Nat.sub_add_cancel hp, ← hd, ← leadingCoeff, hm.leadingCoeff, one_mul, hd, ← Nat.cast_add_one, Nat.sub_add_cancel hp]
  have he : (derivative g).natDegree = n-1 :=
    le_antisymm ((natDegree_derivative_le g).trans_eq (by rw [hd]))
      (le_natDegree_of_ne_zero (hc.trans_ne hn))
  exact ⟨he,by rw [leadingCoeff, he, hc]⟩
set_option maxHeartbeats 1100000 in
theorem exceptionalCritical_roots (hm : g.Monic) (hd : g.natDegree = n)
    (hn : (n:K) ≠ 0) (hs : g.derivative.Splits) :
    exceptionalCritical n g = C ((n:K)^n) *
      (g.derivative.roots.map (fun x => X + C (g.eval x))).prod := by
  let G := g.map (C : K →+* K[X]) + C X
  have hg : G.natDegree ≤ n :=
    (natDegree_add_le _ _).trans (max_le (natDegree_map_le.trans hd.le) (by simp))
  obtain ⟨hu,hv⟩ := exceptional_derivative_degree hm hd hn
  let s := g.derivative.roots.map (C : K →+* K[X])
  have hc : s.card = n-1 := by rw [Multiset.card_map, ← hs.natDegree_eq_card_roots, hu]
  have hf : (derivative g).map C = C (C (n:K)) * (s.map (fun x => X - C x)).prod := by
    conv_lhs => rw [hs.eq_prod_roots]
    simp only [s, Polynomial.map_mul, Polynomial.map_C, hv, Polynomial.map_multiset_prod,
      Multiset.map_map, Function.comp_def, Polynomial.map_sub, Polynomial.map_X]
  rw [exceptionalCritical, hf, resultant_C_mul_left, ← map_pow, ← hc,
    exceptional_multiset_resultant s G n hg]
  simp only [G, s, Multiset.map_map, Function.comp_def, eval_add, eval_map_apply, eval_C,
    add_comm X]
set_option maxHeartbeats 1100000 in
theorem exceptionalCritical_degree (hm : g.Monic) (hd : g.natDegree = n)
    (hn : (n:K) ≠ 0) (hs : g.derivative.Splits) :
    (exceptionalCritical n g).natDegree = n-1 ∧
      (exceptionalCritical n g).leadingCoeff = (n:K)^n := by
  let s := g.derivative.roots.map (fun x => -g.eval x)
  have he : exceptionalCritical n g = C ((n:K)^n) * (s.map (fun x => X - C x)).prod := by
    rw [exceptionalCritical_roots hm hd hn hs]
    simp [s]
  have hmon := monic_multiset_prod_of_monic s (fun x => X - C x) (fun x _ => monic_X_sub_C x)
  rw [he, natDegree_C_mul (pow_ne_zero _ hn), natDegree_multiset_prod_X_sub_C_eq_card,
    leadingCoeff_mul, leadingCoeff_C, hmon.leadingCoeff, mul_one]
  refine ⟨?_,rfl⟩
  rw [Multiset.card_map, ← hs.natDegree_eq_card_roots, (exceptional_derivative_degree hm hd hn).1]
end Matrices
namespace Matrices
open Polynomial
variable {K : Type*} [Field K]
set_option maxHeartbeats 1100000 in
theorem exceptional_repeated [DecidableEq K] (f : K[X]) (hf : derivative f ≠ 0) :
    f.roots - f.roots.dedup ≤ f.derivative.roots := by
  apply Multiset.le_iff_count.mpr
  intro x
  rw [Multiset.count_sub, Multiset.count_dedup]
  split
  · rw [count_roots, count_roots]
    exact rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero f x hf
  · rename_i h
    rw [Multiset.count_eq_zero_of_notMem h]
    simp
set_option maxHeartbeats 1100000 in
theorem exceptional_critical_drop [DecidableEq K] {n : ℕ} {g : K[X]} (hm : g.Monic)
    (hd : g.natDegree = n) (hn : (n:K) ≠ 0) (hs : g.derivative.Splits)
    (a : K) :
    (X-C a)^((g+C a).roots.card - (g+C a).roots.toFinset.card) ∣ exceptionalCritical n g := by
  let f := g + C a
  let t := f.roots - f.roots.dedup
  have he : f.derivative = g.derivative := by simp [f]
  have hD : f.derivative ≠ 0 := by
    intro hz
    have hc := (exceptional_derivative_degree hm hd hn).2
    rw [← he, hz, leadingCoeff_zero] at hc
    exact hn hc.symm
  have ht : t ≤ g.derivative.roots := by rw [← he]; exact exceptional_repeated f hD
  have hh : t.map (fun x => X + C (g.eval x)) = t.map (Function.const K (X - C a)) := by
    refine Multiset.map_congr rfl ?_
    intro x hx
    have hx' : x ∈ f.roots := Multiset.mem_of_le (Multiset.sub_le_self _ _) hx
    have hv := (mem_roots (show f ≠ 0 from fun e => hD (by rw [e, derivative_zero]))).mp hx'
    rw [IsRoot, show f = g + C a from rfl, eval_add, eval_C] at hv
    rw [eq_neg_of_add_eq_zero_left hv, map_neg, ← sub_eq_add_neg]
    rfl
  rw [exceptionalCritical_roots hm hd hn hs]
  apply dvd_mul_of_dvd_right
  have h := Multiset.prod_dvd_prod_of_le
    (Multiset.map_le_map (f := fun x => X + C (g.eval x)) ht)
  rw [hh, Multiset.map_const, Multiset.prod_replicate, Multiset.card_sub (Multiset.dedup_le _)] at h
  exact h
end Matrices
namespace Matrices
open Polynomial Finset
set_option maxHeartbeats 1100000 in
lemma exceptional_vertical {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} {g : K[X]}
    (hm : g.Monic) (hd : g.natDegree = n) (hn : (n:K) ≠ 0)
    (a : K) (x : Fin n → K) (he : g + C a = exceptionalRootProduct x) :
    (X-C a)^(n - Nat.card (Set.range x)) ∣ exceptionalCritical n g := by
  classical
  have hh := exceptional_critical_drop hm hd hn (IsAlgClosed.splits _) a
  have hr : (g+C a).roots = univ.val.map x := by
    rw [he, ← roots_multiset_prod_X_sub_C (univ.val.map x), Multiset.map_map]
    rfl
  have hs : ((univ.val.map x).toFinset : Set K) = Set.range x := by
    ext z
    simp [Set.mem_range]
  rw [hr] at hh
  rw [← hs, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  simpa only [Multiset.card_map, Finset.card_val, card_univ, Fintype.card_fin] using hh
set_option maxHeartbeats 1100000 in
theorem exceptional_vertical_dvd {p : ℕ} (K : Type*) [Field K] [CharP K p]
    (P : ℤ[X]) (h : 0 < P.natDegree) (a : ℤ)
    (hd : (X-C (a:K))^2 ∣ P.map (Int.castRingHom K)) :
    (p:ℤ) ∣ P.eval a ∧ (p:ℤ) ∣ sieveResultant P := by
  let f := Int.castRingHom K
  have hv : (P.map f).IsRoot (a:K) ∧ (P.map f).derivative.IsRoot (a:K) := by
    by_cases hz : P.map f = 0
    · simp [hz]
    exact (one_lt_rootMultiplicity_iff_isRoot hz).mp ((le_rootMultiplicity_iff hz).mpr hd)
  obtain ⟨hy0,hy'⟩ := hv
  rw [IsRoot] at hy0 hy'
  obtain ⟨U,V,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant P (derivative P)
    le_rfl le_rfl (Or.inl h.ne')
  have h' := congrArg (fun Q => eval (a:K) (Q.map f)) he
  change eval (a:K) ((P * U + derivative P * V).map f) =
    eval (a:K) ((C (sieveResultant P)).map f) at h'
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
    eval_add, eval_mul, eval_mul, eval_C, ← derivative_map, hy0, hy', zero_mul,
    zero_mul, zero_add] at h'
  refine ⟨(CharP.intCast_eq_zero_iff K p _).mp ?_,(CharP.intCast_eq_zero_iff K p _).mp h'.symm⟩
  change f (P.eval a) = 0
  rw [← eval_map_apply]
  exact hy0
end Matrices
namespace Matrices
open NumberField Module Polynomial MulAction
set_option maxHeartbeats 1100000 in
theorem exceptionalCritical_int {n : ℕ} (hn : 0 < n) (g : ℤ[X]) (hm : g.Monic)
    (hd : g.natDegree = n) :
    (exceptionalCritical n g).natDegree = n-1 ∧
    (exceptionalCritical n g).leadingCoeff = (n:ℤ)^n := by
  let ψ := Int.castRingHom ℂ
  have hi : Function.Injective ψ := Int.cast_injective
  obtain ⟨hu,hv⟩ := exceptionalCritical_degree (hm.map ψ) ((hm.natDegree_map ψ).trans hd)
    (by exact_mod_cast hn.ne') (IsAlgClosed.splits _)
  rw [← exceptionalCritical_map, natDegree_map_eq_of_injective hi] at hu
  rw [← exceptionalCritical_map, leadingCoeff_map_of_injective hi] at hv
  refine ⟨hu,hi ?_⟩
  rw [map_pow, map_natCast, hv]
set_option maxHeartbeats 1100000 in
theorem exceptional_prime_dvd_Q {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hl : n < p)
    (g : ℤ[X]) (hm : g.Monic) (hd : g.natDegree = n) (a : ℤ)
    (f : ℚ[X]) [h : Fact (Irreducible f)] (he : (g+C a).map (algebraMap ℤ ℚ) = f)
    (hprim : IsPreprimitive (exceptionalAction (AdjoinRoot f) f.SplittingField).range
      (AdjoinRoot f →ₐ[ℚ] f.SplittingField))
    (hproper : (exceptionalAction (AdjoinRoot f) f.SplittingField).range ≠ ⊤)
    (hRam : p ∣ (discr (AdjoinRoot f)).natAbs) :
    (p:ℤ) ∣ (exceptionalCritical n g).eval a ∧
      (p:ℤ) ∣ sieveResultant (exceptionalCritical n g) := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have hc : (C a).natDegree < g.natDegree := by rw [natDegree_C, hd]; omega
  have hm' : (g + C a).Monic := hm.add_of_left (degree_lt_degree hc)
  have hd' : (g + C a).natDegree = n := (natDegree_add_eq_left_of_natDegree_lt hc).trans hd
  have hf : f.natDegree = n := by rw [← he, hm'.natDegree_map, hd']
  have hh := (exceptional_root_tame f hprim hproper hp (hf.trans_lt hl) hRam).1
  obtain ⟨x,hx,hb⟩ := exceptional_modular hl _ hm' hd' f he
  rw [Polynomial.map_add, Polynomial.map_C] at hx
  have hz : (n:K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hl
  have hdv := exceptional_vertical (hm.map (Int.castRingHom K))
    ((hm.natDegree_map _).trans hd) hz _ x hx
  have hdeg := (exceptionalCritical_int (by omega) g hm hd).1
  apply exceptional_vertical_dvd K _ (by omega)
  rw [exceptionalCritical_map]
  exact dvd_trans (pow_dvd_pow _ (show 2 ≤ n - Nat.card (Set.range x) by omega)) hdv
end Matrices
end
section -- ExceptionalDifference
namespace Matrices
open MvPolynomial Finset
variable {ι K : Type*} [Fintype ι] [Field K]
set_option maxHeartbeats 1100000 in
private lemma monomial_difference (d : ι →₀ ℕ) (c : K) (y : ι → K) :
    ∃ M : ι → MvPolynomial ι K, (∀ i, (M i).totalDegree ≤ d.degree) ∧
      monomial d c - C (eval y (monomial d c)) = ∑ i, M i * (X i - C (y i)) := by
  classical
  induction d using Finsupp.induction with
  | zero => exact ⟨0, by simp, by simp [← C_apply]⟩
  | single_add a n d ha hn ih =>
    clear ha hn
    induction n with
    | zero => simpa using ih
    | succ n ih' =>
      obtain ⟨M,hd,he⟩ := ih'
      let e := Finsupp.single a n + d
      have hh : Finsupp.single a (n+1) + d = Finsupp.single a 1 + e := by
        unfold e
        rw [add_comm n, Finsupp.single_add, add_assoc]
      rw [hh, monomial_single_add, pow_one]
      refine ⟨fun i => (if i = a then monomial e c else 0) + C (y a) * M i, ?_, ?_⟩
      · intro i
        rw [map_add, Finsupp.degree_single]
        refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · split
          · exact (totalDegree_monomial_le _ _).trans (Nat.le_add_left _ _)
          · simp
        · apply (totalDegree_mul _ _).trans
          rw [totalDegree_C, zero_add]
          exact (hd i).trans (Nat.le_add_left _ _)
      · simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq',
          mem_univ, ite_true, mul_assoc, ← mul_sum]
        rw [← he, map_mul, eval_X, map_mul]
        unfold e
        ring
set_option maxHeartbeats 1100000 in
theorem exceptional_difference (f : MvPolynomial ι K) (y : ι → K) :
    ∃ M : ι → MvPolynomial ι K, (∀ i, (M i).totalDegree ≤ f.totalDegree) ∧
      f - C (eval y f) = ∑ i, M i * (X i - C (y i)) ∧
      ∀ i, eval y (M i) = eval y (pderiv i f) := by
  classical
  choose M hd he using fun d => monomial_difference d (f.coeff d) y
  let G (i : ι) := ∑ d ∈ f.support, M d i
  have hg : f - C (eval y f) = ∑ i, G i * (X i - C (y i)) := by
    conv_lhs => rw [f.as_sum]
    simp only [G, map_sum, ← sum_sub_distrib, he, sum_mul]
    rw [sum_comm]
  refine ⟨G, fun i => totalDegree_finsetSum_le fun d h => (hd d i).trans (le_totalDegree h),
    hg, fun i => ?_⟩
  have ht := congrArg (fun p => eval y (pderiv i p)) hg
  simp only [map_sub, pderiv_C, sub_zero, map_sum, Derivation.leibniz,
    smul_eq_mul, map_add, map_mul, eval_X, eval_C, sub_self, zero_mul, add_zero] at ht
  rw [ht, sum_eq_single_of_mem i (mem_univ _) (by
    intro j _ hj
    simp [pderiv_X_of_ne hj])]
  simp
end Matrices
end
section -- ExceptionalRegular
namespace Matrices
open MvPolynomial Finset
variable {ι K : Type*} [Fintype ι] [Field K]
set_option maxHeartbeats 1100000 in
lemma exceptional_interpolation_bound {I : Type*} [Fintype I] (x : I → ι → K)
    (F : I → MvPolynomial ι K) {d : ℕ} (hd : ∀ i, (F i).totalDegree ≤ d)
    (h0 : ∀ i, eval (x i) (F i) ≠ 0)
    (hneq : ∀ i j, i ≠ j → eval (x j) (F i) = 0) :
    Fintype.card I ≤ (d+1)^Fintype.card ι := by
  classical
  let v (k : ι → Fin (d+1)) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (k i).val)
  let A (i : I) (k : ι → Fin (d+1)) := (F i).coeff (v k)
  have he : LinearIndependent K A := by
    refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
    have hf : ∑ i, C (c i) * F i = 0 := by
      ext t
      rw [MvPolynomial.coeff_zero, coeff_sum]
      simp only [coeff_C_mul]
      by_cases ht : ∀ a, t a ≤ d
      · let k : ι → Fin (d+1) := fun a => ⟨t a, Nat.lt_succ_of_le (ht a)⟩
        have hv : v k = t := by ext a; simp [v,k]
        have h := congrFun hc k
        simpa [Finset.sum_apply, A, hv] using h
      · push Not at ht
        obtain ⟨a,ha⟩ := ht
        refine sum_eq_zero fun i _ => ?_
        have h : (F i).coeff t = 0 := by
          by_contra hn
          exact (not_le.mpr ha) ((le_degreeOf_of_mem_support a (mem_support_iff.mpr hn)).trans
            ((degreeOf_le_totalDegree _ _).trans (hd i)))
        rw [h, mul_zero]
    have hi := congrArg (eval (x j)) hf
    rw [map_sum, map_zero, sum_eq_single_of_mem j (mem_univ _) (by
      intro i _ hij
      rw [map_mul, hneq i j hij, mul_zero]), map_mul, eval_C] at hi
    exact (mul_eq_zero.mp hi).resolve_right (h0 j)
  simpa [Module.finrank_pi] using he.fintype_card_le_finrank
variable [DecidableEq ι]
set_option maxHeartbeats 1100000 in
theorem exceptional_regular_bound (f : ι → MvPolynomial ι K) {D : ℕ}
    (hd : ∀ i, (f i).totalDegree ≤ D) (S : Finset (ι → K))
    (h0 : ∀ x ∈ S, ∀ i, eval x (f i) = 0)
    (hJ : ∀ x ∈ S, (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0) :
    S.card ≤ (Fintype.card ι * D + 1)^Fintype.card ι := by
  classical
  choose M hm he hp using fun (x : ↥S) (i : ι) => exceptional_difference (f i) x.val
  let B (x : ↥S) := Matrix.of (M x)
  rw [← Fintype.card_coe]
  apply exceptional_interpolation_bound (fun x : ↥S => x.val) (fun x => (B x).det)
  · intro x
    rw [Matrix.det_apply']
    refine totalDegree_finsetSum_le fun σ _ => ?_
    rw [← map_intCast (C : K →+* MvPolynomial ι K)]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    exact (sum_le_sum (g := fun _ => D)
      (fun i _ => (hm x (σ i) i).trans (hd (σ i)))).trans_eq (by simp)
  · intro x
    rw [RingHom.map_det]
    have hx : (eval x.val).mapMatrix (B x) =
        Matrix.of (fun i j => eval x.val (pderiv j (f i))) := by
      ext i j
      exact hp x i j
    rw [hx]
    exact hJ x x.property
  · intro x y hxy
    rw [RingHom.map_det]
    by_contra hn
    have hz : ((B x).map (eval y.val)).mulVec (y.val - x.val) = 0 := by
      ext i
      have hh := congrArg (eval y.val) (he x i)
      simp only [map_sub, eval_C, h0 x x.property i, h0 y y.property i,
        sub_zero, map_sum, map_mul, eval_X] at hh
      exact hh.symm
    exact hxy (Subtype.ext (sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hn hz)).symm)
end Matrices
end
section -- ExceptionalPairBound
namespace Matrices
open MvPolynomial Finset
open scoped Polynomial
variable {K ι : Type*} [Field K]
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalProbe (p : K[X]) (i : ι) : MvPolynomial ι K :=
  Polynomial.aeval (X i) p
set_option maxHeartbeats 1100000 in
theorem exceptionalProbe_eval (p : K[X]) (i : ι) (x : ι → K) :
    eval x (exceptionalProbe p i) = p.eval (x i) := by
  unfold exceptionalProbe
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | monomial n a _ => simp
set_option maxHeartbeats 1100000 in
theorem exceptionalProbe_degree (p : K[X]) (i : ι) :
    (exceptionalProbe p i).totalDegree ≤ p.natDegree := by
  unfold exceptionalProbe
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro j hj
  rw [map_mul, Polynomial.aeval_C,Polynomial.aeval_X_pow]
  refine (totalDegree_mul _ _).trans ?_
  simpa using Nat.le_of_lt_succ (mem_range.mp hj)
set_option maxHeartbeats 1100000 in
theorem exceptionalProbe_deriv [DecidableEq ι] (p : K[X]) (i j : ι) :
    pderiv j (exceptionalProbe p i) =
      if i = j then exceptionalProbe p.derivative i else 0 := by
  unfold exceptionalProbe
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, hp,hq,Polynomial.derivative_add,map_add]
    split <;> simp
  | monomial n a _ =>
    by_cases h : i = j
    · subst j
      simp
    simp [pderiv_X_of_ne h,h]
end Matrices
namespace Matrices
open Polynomial Finset
variable {K ι : Type*} [Field K]
set_option maxHeartbeats 1100000 in
abbrev CriticalIndex (ι : Type*) := Fin 2 ⊕ ι
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalPencil (p : K[X]) (l : ℕ) (a b : K) :=
  p + C a * X + C b * X^l
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalJet (p : K[X]) (l k : ℕ) (i : ι) :
    MvPolynomial (CriticalIndex ι) K :=
  exceptionalProbe (derivative^[k] p) (.inr i) +
    MvPolynomial.X (.inl 0) * exceptionalProbe (derivative^[k] X) (.inr i) +
    MvPolynomial.X (.inl 1) * exceptionalProbe (derivative^[k] (X^l)) (.inr i)
set_option maxHeartbeats 1100000 in
theorem exceptionalJet_eval (p : K[X]) (l k : ℕ) (i : ι) (x : CriticalIndex ι → K) :
    MvPolynomial.eval x (exceptionalJet p l k i) =
      (derivative^[k] (exceptionalPencil p l (x (.inl 0)) (x (.inl 1)))).eval (x (.inr i)) := by
  have ha (u v : K[X]) : derivative^[k] (u+v) = derivative^[k] u + derivative^[k] v := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, derivative_add,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
  simp [exceptionalJet,exceptionalProbe_eval,exceptionalPencil,ha,iterate_derivative_C_mul]
set_option maxHeartbeats 1100000 in
theorem exceptionalJet_degree {n : ℕ} (p : K[X]) (l k : ℕ) (i : ι) (hl : 1 ≤ l)
    (hu : l ≤ n) (hp : p.natDegree ≤ n) :
    (exceptionalJet p l k i).totalDegree ≤ n+1 := by
  have hh (q : K[X]) (hq : q.natDegree ≤ n) :
      (exceptionalProbe (derivative^[k] q) (Sum.inr i : CriticalIndex ι)).totalDegree ≤ n :=
    (exceptionalProbe_degree _ _).trans ((natDegree_iterate_derivative q k).trans
      ((Nat.sub_le _ _).trans hq))
  unfold exceptionalJet
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le
    ((MvPolynomial.totalDegree_add _ _).trans (max_le ((hh p hp).trans (Nat.le_succ n)) ?_)) ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X,add_comm]
    exact Nat.add_le_add_right (hh X (by simpa using hl.trans hu)) _
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X,add_comm]
    exact Nat.add_le_add_right (hh (X^l) (by simpa using hu)) _
set_option maxHeartbeats 1100000 in
theorem exceptionalJet_point [DecidableEq ι] (p : K[X]) (l k : ℕ) (i j : ι) :
    MvPolynomial.pderiv (.inr j) (exceptionalJet p l k i) =
      if i = j then exceptionalJet p l (k+1) i else 0 := by
  simp only [exceptionalJet,map_add,MvPolynomial.pderiv_mul,exceptionalProbe_deriv,
    MvPolynomial.pderiv_X_of_ne (Sum.inl_ne_inr),Function.iterate_succ_apply',
    Sum.inr.injEq,zero_mul,zero_add]
  split <;> simp
set_option maxHeartbeats 1100000 in
theorem exceptionalJet_left [DecidableEq ι] (p : K[X]) (l k : ℕ) (i : ι) :
    MvPolynomial.pderiv (.inl 0) (exceptionalJet p l k i) =
      exceptionalProbe (derivative^[k] X) (.inr i) := by
  simp [exceptionalJet,exceptionalProbe_deriv,
    MvPolynomial.pderiv_X_of_ne (by simp : (Sum.inl (1:Fin 2) : CriticalIndex ι) ≠ .inl 0)]
set_option maxHeartbeats 1100000 in
theorem exceptionalJet_right [DecidableEq ι] (p : K[X]) (l k : ℕ) (i : ι) :
    MvPolynomial.pderiv (.inl 1) (exceptionalJet p l k i) =
      exceptionalProbe (derivative^[k] (X^l)) (.inr i) := by
  simp [exceptionalJet,exceptionalProbe_deriv,
    MvPolynomial.pderiv_X_of_ne (by simp : (Sum.inl (0:Fin 2) : CriticalIndex ι) ≠ .inl 1)]
end Matrices
namespace Matrices
open MvPolynomial Finset
open scoped Polynomial
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 1100000 in
theorem exceptional_jacobian {n l : ℕ} (p : K[X]) (k : ι → ℕ)
    (hl : 1 ≤ l) (hu : l ≤ n) (hp : p.natDegree ≤ n)
    (A : Fin 2 → MvPolynomial (CriticalIndex ι) K)
    (ha : ∀ i, (A i).totalDegree ≤ n+1)
    (S : Finset (CriticalIndex ι → K))
    (hA : ∀ x ∈ S, ∀ i, eval x (A i) = 0)
    (hb : ∀ x ∈ S, ∀ i, eval x (exceptionalJet p l (k i) i) = 0)
    (hc : ∀ x ∈ S, ∀ i, eval x (exceptionalJet p l (k i+1) i) ≠ 0)
    (hd : ∀ x ∈ S, ∀ i j, eval x (pderiv (.inr j) (A i)) = 0)
    (he : ∀ x ∈ S,
      eval x (pderiv (.inl 0) (A 0)) * eval x (pderiv (.inl 1) (A 1)) -
      eval x (pderiv (.inl 1) (A 0)) * eval x (pderiv (.inl 0) (A 1)) ≠ 0) :
    S.card ≤ ((2+Fintype.card ι)*(n+1)+1)^(2+Fintype.card ι) := by
  let f : CriticalIndex ι → MvPolynomial (CriticalIndex ι) K :=
    Sum.elim A (fun i => exceptionalJet p l (k i) i)
  have hf (i : CriticalIndex ι) : (f i).totalDegree ≤ n+1 := by
    cases i with
    | inl i => exact ha i
    | inr i => exact exceptionalJet_degree p _ _ i hl hu hp
  have hz x (hx : x ∈ S) (i : CriticalIndex ι) : eval x (f i) = 0 := by
    cases i with
    | inl i => exact hA x hx i
    | inr i => exact hb x hx i
  have hJ x (hx : x ∈ S) :
      (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0 := by
    let B : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j => eval x (pderiv (.inl j) (A i))
    let C : Matrix ι (Fin 2) K :=
      Matrix.of fun i j => eval x (pderiv (.inl j) (exceptionalJet p l (k i) i))
    let d (i : ι) := eval x (exceptionalJet p l (k i+1) i)
    have hM : (Matrix.of fun i j => eval x (pderiv j (f i))) =
        Matrix.fromBlocks B 0 C (Matrix.diagonal d) := by
      ext i j
      cases i with
      | inl i =>
        cases j with
        | inl j => rfl
        | inr j => exact hd x hx i j
      | inr i =>
        cases j with
        | inl j => rfl
        | inr j =>
          by_cases hij : i = j <;> simp [f,d,exceptionalJet_point,hij]
    rw [hM,Matrix.det_fromBlocks_zero₁₂,Matrix.det_diagonal,Matrix.det_fin_two]
    exact mul_ne_zero (he x hx) (prod_ne_zero_iff.mpr (fun i _ => hc x hx i))
  simpa [CriticalIndex] using exceptional_regular_bound f hf S hz hJ
end Matrices
namespace Matrices
open MvPolynomial Finset
open scoped Polynomial
variable {K ι : Type*} [Field K] [DecidableEq ι]
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalPairRow (p : K[X]) (l : ℕ) (u v : ι) :=
  if u = v then exceptionalJet p l 1 u else exceptionalJet p l 0 u - exceptionalJet p l 0 v
set_option maxHeartbeats 1100000 in
theorem exceptionalPairRow_degree {n : ℕ} (p : K[X]) (l : ℕ) (u v : ι)
    (hl : 1 ≤ l) (hu : l ≤ n) (hp : p.natDegree ≤ n) :
    (exceptionalPairRow p l u v).totalDegree ≤ n+1 := by
  unfold exceptionalPairRow
  split
  · exact exceptionalJet_degree p _ _ _ hl hu hp
  · exact (totalDegree_sub _ _).trans (max_le (exceptionalJet_degree p _ _ _ hl hu hp)
      (exceptionalJet_degree p _ _ _ hl hu hp))
set_option maxHeartbeats 1100000 in
theorem exceptionalPairRow_point (p : K[X]) (l : ℕ) (u v j : ι) (x : CriticalIndex ι → K)
    (hu : eval x (exceptionalJet p l 1 u) = 0)
    (hv : eval x (exceptionalJet p l 1 v) = 0)
    (huv : u = v → eval x (exceptionalJet p l 2 u) = 0) :
    eval x (pderiv (.inr j) (exceptionalPairRow p l u v)) = 0 := by
  unfold exceptionalPairRow
  split
  · rename_i h
    rw [exceptionalJet_point]
    split
    · exact huv h
    · simp
  rw [map_sub,exceptionalJet_point,exceptionalJet_point]
  split <;> split <;> simp [hu,hv]
set_option maxHeartbeats 1100000 in
def exceptionalPairWeight (l : ℕ) (a b : K) :=
  if l = 2 then a+b else a^2+a*b+b^2
set_option maxHeartbeats 1100000 in
theorem exceptionalPairRow_left (p : K[X]) (l : ℕ) (u v : ι) (x : CriticalIndex ι → K) :
    eval x (pderiv (.inl 0) (exceptionalPairRow p l u v)) =
      if u = v then 1 else x (.inr u) - x (.inr v) := by
  unfold exceptionalPairRow
  split <;> simp [exceptionalJet_left,exceptionalProbe_eval]
set_option maxHeartbeats 1100000 in
theorem exceptionalPairRow_right (p : K[X]) (l : ℕ) (hl : l = 2 ∨ l = 3)
    (u v : ι) (x : CriticalIndex ι → K) :
    eval x (pderiv (.inl 1) (exceptionalPairRow p l u v)) =
      (if u = v then 1 else x (.inr u) - x (.inr v)) *
        exceptionalPairWeight l (x (.inr u)) (x (.inr v)) := by
  unfold exceptionalPairRow
  rcases hl with rfl|rfl <;> split
  all_goals try subst v
  all_goals simp [exceptionalJet_right,exceptionalProbe_eval,exceptionalPairWeight]
  all_goals ring
end Matrices
namespace Matrices
open MvPolynomial Finset
open scoped Polynomial
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 1100000 in
theorem exceptional_pair_bound {n l : ℕ} (p : K[X]) (k : ι → ℕ)
    (hl : l = 2 ∨ l = 3) (hu : l ≤ n) (hp : p.natDegree ≤ n)
    (u v : Fin 2 → ι) (S : Finset (CriticalIndex ι → K))
    (hA : ∀ x ∈ S, ∀ i, eval x (exceptionalPairRow p l (u i) (v i)) = 0)
    (hb : ∀ x ∈ S, ∀ i, eval x (exceptionalJet p l (k i) i) = 0)
    (hc : ∀ x ∈ S, ∀ i, eval x (exceptionalJet p l (k i+1) i) ≠ 0)
    (hd : ∀ x ∈ S, ∀ i, eval x (exceptionalJet p l 1 i) = 0)
    (he : ∀ x ∈ S, ∀ i, u i = v i → eval x (exceptionalJet p l 2 (u i)) = 0)
    (hf : ∀ x ∈ S, ∀ i, u i ≠ v i → x (.inr (u i)) ≠ x (.inr (v i)))
    (hw : ∀ x ∈ S,
      exceptionalPairWeight l (x (.inr (u 0))) (x (.inr (v 0))) ≠
      exceptionalPairWeight l (x (.inr (u 1))) (x (.inr (v 1)))) :
    S.card ≤ ((2+Fintype.card ι)*(n+1)+1)^(2+Fintype.card ι) := by
  refine exceptional_jacobian p k (by omega) hu hp
    (fun i => exceptionalPairRow p l (u i) (v i))
    (fun i => exceptionalPairRow_degree _ _ _ _ (by omega) hu hp)
    S hA hb hc ?_ ?_
  · intro x hx i j
    exact exceptionalPairRow_point _ _ _ _ _ _ (hd x hx _) (hd x hx _) (he x hx i)
  intro x hx
  let b (i : Fin 2) := if u i = v i then 1 else x (.inr (u i)) - x (.inr (v i))
  have hb' (i : Fin 2) : b i ≠ 0 := by
    unfold b
    split
    · exact one_ne_zero
    · exact sub_ne_zero.mpr (hf x hx i ‹_›)
  rw [exceptionalPairRow_left,exceptionalPairRow_right _ _ hl,
    exceptionalPairRow_right _ _ hl,exceptionalPairRow_left]
  convert (mul_ne_zero (mul_ne_zero (hb' 0) (hb' 1)) (sub_ne_zero.mpr (hw x hx).symm)) using 1
  unfold b
  ring
end Matrices
end
section -- SieveHalfMultiplicity
namespace Matrices
open Polynomial
variable {K : Type*} [Field K] {p : ℕ} [CharP K p]
set_option maxHeartbeats 1100000 in
theorem sieve_derivative_residue {D : ℕ} {f : K[X]} (hp : 0 < p) (hf : f ≠ 0)
    (h : derivative^[D] f = 0) (y : K) :
    f.rootMultiplicity y % p < D := by
  induction D generalizing f with
  | zero => exact (hf h).elim
  | succ D ih =>
    by_contra! hle
    have hm : 0 < f.rootMultiplicity y := lt_of_lt_of_le
      (show 0 < f.rootMultiplicity y % p by omega) (Nat.mod_le _ _)
    have hnd : (f.rootMultiplicity y : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      intro hpd
      rw [Nat.mod_eq_zero_of_dvd hpd] at hle
      omega
    have hr := (rootMultiplicity_pos hf).mp hm
    have hd := derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hr
      (mem_nonZeroDivisors_of_ne_zero hnd)
    have hn : derivative f ≠ 0 := by
      intro he
      have hh := (one_lt_rootMultiplicity_iff_isRoot hf).mpr
        ⟨hr, by rw [he]; simp [IsRoot]⟩
      rw [he, rootMultiplicity_zero] at hd
      omega
    rw [Function.iterate_succ_apply] at h
    have hh := ih hn h
    rw [hd] at hh
    let m := f.rootMultiplicity y
    have hs : (m-1) % p = m%p - 1 := by
      have ht : 1 ≤ m%p := by unfold m; omega
      have he : m-1 = (m%p - 1) + p * (m / p) := by
        have := Nat.mod_add_div m p
        omega
      rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt m hp; omega)]
    rw [hs] at hh
    unfold m at hh
    omega
set_option maxHeartbeats 1100000 in
lemma sieve_simple_power {f : K[X]} {y : K} (hy : f.rootMultiplicity y = 1)
    (e : ℕ) : (f^e).rootMultiplicity y = e := by
  have hf : f ≠ 0 := by intro he; simp [he] at hy
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hf) hf), ih, hy]
set_option maxHeartbeats 1100000 in
theorem sieve_auxiliary_ne {D e : ℕ} (hD : D ≤ e) (he : e+D ≤ p)
    {A B F : K[X]} {y : K} (hy : F.rootMultiplicity y = 1)
    (hA : derivative^[D] A = 0) (hB : derivative^[D] B = 0)
    (hne : A ≠ 0 ∨ B ≠ 0) (hp : 0 < p) :
    A + B * F^e ≠ 0 := by
  intro hh
  have hf : F ≠ 0 := by intro hz; simp [hz] at hy
  have hb : B ≠ 0 := by
    intro hz
    simp [hz] at hh
    exact hne.elim (fun h => h hh) (fun h => h hz)
  have heq : -A = B * F^e := (neg_eq_iff_add_eq_zero.mpr hh)
  have ha : -A ≠ 0 := heq ▸ mul_ne_zero hb (pow_ne_zero _ hf)
  have hx := sieve_derivative_residue hp ha
    (by rw [iterate_derivative_neg, hA, neg_zero] : derivative^[D] (-A) = 0) y
  have hz := sieve_derivative_residue hp hb hB y
  rw [heq, rootMultiplicity_mul (mul_ne_zero hb (pow_ne_zero _ hf)),
    sieve_simple_power hy, ← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)] at hx
  omega
end Matrices
end
section -- SieveHalfBlock
namespace Matrices
open Polynomial Finset
variable {K : Type*} [Field K] {p I D : ℕ}
set_option maxHeartbeats 1100000 in
noncomputable def sieveBlock (p : ℕ) (u : Fin I × Fin D → K) : K[X] :=
  ∑ a, C (u a) * X ^ (p * a.1.val + a.2.val)
set_option maxHeartbeats 1100000 in
lemma sieveBlock_degree (p : ℕ) (u : Fin I × Fin D → K) :
    (sieveBlock p u).natDegree ≤ p * I + D := by
  refine natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add, natDegree_X_pow]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ a.1.isLt.le) a.2.isLt.le
set_option maxHeartbeats 1100000 in
lemma sieveBlock_coeff (hp : D ≤ p) (u : Fin I × Fin D → K) (a : Fin I × Fin D) :
    (sieveBlock p u).coeff (p*a.1.val+a.2.val) = u a := by
  have hp0 : 0 < p := lt_of_lt_of_le (Nat.zero_lt_of_lt a.2.isLt) hp
  rw [sieveBlock, finsetSum_coeff, sum_eq_single_of_mem a (mem_univ _) ?_, coeff_C_mul_X_pow,
    if_pos rfl]
  intro b _ hba
  rw [coeff_C_mul_X_pow]
  apply if_neg
  intro he
  have ha := congrArg (fun n => n%p) he
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (a.2.isLt.trans_le hp),
    Nat.mod_eq_of_lt (b.2.isLt.trans_le hp)] at ha
  have ht := Nat.eq_of_mul_eq_mul_left hp0
    (show p*a.1.val=p*b.1.val by omega)
  exact hba (Prod.ext (Fin.ext ht.symm) (Fin.ext ha.symm))
set_option maxHeartbeats 1100000 in
lemma sieveBlock_ne (hp : D ≤ p) {u : Fin I × Fin D → K} (hu : u ≠ 0) :
    sieveBlock p u ≠ 0 := by
  intro he
  apply hu
  funext a
  rw [← sieveBlock_coeff hp u a, he, coeff_zero, Pi.zero_apply]
variable [CharP K p]
set_option maxHeartbeats 1100000 in
lemma sieve_derivative_p (i n : ℕ) (Q : K[X]) :
    derivative^[n] (X ^ (p*i) * Q) = X ^ (p*i) * derivative^[n] Q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, derivative_mul, derivative_X_pow,
      Nat.cast_mul, CharP.cast_eq_zero K p, zero_mul, map_zero, zero_mul, zero_mul, zero_add,
      Function.iterate_succ_apply']
set_option maxHeartbeats 1100000 in
lemma sieveBlock_zero_derivative (u : Fin I × Fin D → K) :
    derivative^[D] (sieveBlock p u) = 0 := by
  rw [sieveBlock, iterate_derivative_sum]
  refine sum_eq_zero fun a _ => ?_
  rw [iterate_derivative_C_mul, pow_add, sieve_derivative_p, iterate_derivative_eq_zero
    (by rw [natDegree_X_pow]; exact a.2.isLt), mul_zero, mul_zero]
end Matrices
end
section -- SieveHalfNormalized
namespace Matrices
open Polynomial Finset
variable {K : Type*} [Field K]
set_option maxHeartbeats 1100000 in
noncomputable def sieveNumerator (F Q : K[X]) (e : ℕ) : ℕ → K[X]
  | 0 => Q
  | j+1 => F * derivative (sieveNumerator F Q e j) +
      C ((e:K) - (j:K)) * (derivative F * sieveNumerator F Q e j)
set_option maxHeartbeats 1100000 in
lemma sieveNumerator_degree (F Q : K[X]) (e j : ℕ) :
    (sieveNumerator F Q e j).natDegree ≤ Q.natDegree + j * F.natDegree := by
  induction j with
  | zero => simp [sieveNumerator]
  | succ j ih =>
    rw [sieveNumerator, Nat.succ_mul]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have := natDegree_derivative_le (sieveNumerator F Q e j)
      omega
    · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
      have := natDegree_derivative_le F
      omega
set_option maxHeartbeats 1100000 in
private lemma sieve_pow_derivative (F : K[X]) (e : ℕ) :
    F * derivative (F^e) = C (e:K) * derivative F * F^e := by
  cases e with
  | zero => simp
  | succ e => rw [derivative_pow, Nat.add_sub_cancel, pow_succ]; ring
set_option maxHeartbeats 1100000 in
lemma sieveNumerator_spec (F Q : K[X]) (e j : ℕ) :
    F^j * derivative^[j] (Q * F^e) = sieveNumerator F Q e j * F^e := by
  induction j with
  | zero => simp [sieveNumerator]
  | succ j ih =>
    have hd := congrArg derivative ih
    rw [derivative_mul, derivative_mul] at hd
    rw [Function.iterate_succ_apply', pow_succ, sieveNumerator, map_sub]
    linear_combination F * hd - derivative^[j] (Q * F^e) * sieve_pow_derivative F j +
      sieveNumerator F Q e j * sieve_pow_derivative F e - C (j:K) * derivative F * ih
variable {p I D : ℕ} [CharP K p]
set_option maxHeartbeats 1100000 in
noncomputable def sieveRow (F : K[X]) (e j : ℕ) (a : Fin I × Fin D) : K[X] :=
  X ^ a.1.val * sieveNumerator F (X ^ a.2.val) e j
set_option maxHeartbeats 1100000 in
lemma sieveRow_degree (F : K[X]) (e j : ℕ) (a : Fin I × Fin D) :
    (sieveRow F e j a).natDegree ≤ I + D + j * F.natDegree := by
  refine natDegree_mul_le.trans ?_
  have h := sieveNumerator_degree F (X ^ a.2.val) e j
  rw [natDegree_X_pow] at h ⊢
  omega
set_option maxHeartbeats 1100000 in
lemma sieveRow_eval (F : K[X]) (e j : ℕ) (u : Fin I × Fin D → K)
    {x : K} (hx : x^p = x) (hF : F.eval x ^ e = 1) :
    F.eval x ^ j * (derivative^[j] (sieveBlock p u * F^e)).eval x =
      ∑ a, u a * (sieveRow F e j a).eval x := by
  rw [sieveBlock, sum_mul, iterate_derivative_sum, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [pow_add, mul_assoc, mul_assoc, iterate_derivative_C_mul, sieve_derivative_p,
    eval_mul, eval_C, eval_mul, eval_pow, eval_X, pow_mul, hx, sieveRow, eval_mul, eval_pow, eval_X]
  have hu := congrArg (eval x) (sieveNumerator_spec F (X ^ a.2.val) e j)
  rw [eval_mul, eval_pow, eval_mul, eval_pow, hF, mul_one] at hu
  rw [← hu]
  ring
end Matrices
end
section -- SieveHalfSystem
namespace Matrices
open Polynomial Finset
variable {K : Type*} [Field K] {I D M : ℕ}
set_option maxHeartbeats 1100000 in
theorem sieve_system (F : K[X]) (e : ℕ)
    (h : M * (I + D + M * F.natDegree + 1) < 2 * (I * D)) :
    ∃ u v : Fin I × Fin D → K, (u ≠ 0 ∨ v ≠ 0) ∧ ∀ j < M, ∀ x : K,
      (∑ a, u a * (sieveRow F 0 j a).eval x) +
        (∑ a, v a * (sieveRow F e j a).eval x) = 0 := by
  let L := I + D + M * F.natDegree
  let A := Fin I × Fin D
  let G (j : ℕ) : A ⊕ A → K[X] := Sum.elim (sieveRow F 0 j) (sieveRow F e j)
  have hg (j : ℕ) (hj : j < M) (b : A ⊕ A) : (G j b).natDegree ≤ L := by
    have hh := Nat.add_le_add_left (Nat.mul_le_mul_right F.natDegree hj.le) (I + D)
    cases b with
    | inl a => exact (sieveRow_degree F 0 j a).trans hh
    | inr a => exact (sieveRow_degree F e j a).trans hh
  let W (b : A ⊕ A) (t : Fin M × Fin (L+1)) := (G t.1.val b).coeff t.2.val
  have hn : ¬ LinearIndependent K W := by
    intro hi
    have hh := hi.fintype_card_le_finrank
    simp only [A, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_sum, L] at hh
    omega
  obtain ⟨c,hc,b,hb⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨fun a => c (.inl a), fun a => c (.inr a), ?_, fun j hj x => ?_⟩
  · cases b with
    | inl a => exact Or.inl fun he => hb (congrFun he a)
    | inr a => exact Or.inr fun he => hb (congrFun he a)
  have hz : ∑ b, C (c b) * G j b = 0 := by
    ext d
    rw [finsetSum_coeff, coeff_zero]
    simp only [coeff_C_mul]
    by_cases hd : d ≤ L
    · have h' := congrFun hc (⟨j,hj⟩, ⟨d,Nat.lt_succ_of_le hd⟩)
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, W] using h'
    · exact sum_eq_zero fun b _ => by
        rw [coeff_eq_zero_of_natDegree_lt ((hg j hj b).trans_lt (not_le.mp hd)), mul_zero]
  have hev := congrArg (eval x) hz
  simpa only [eval_add, eval_finsetSum, eval_mul, eval_C, eval_zero, Fintype.sum_sum_type, G,
    Sum.elim_inl, Sum.elim_inr] using hev
end Matrices
end
section -- SieveHalfStepanov
namespace Matrices
open Polynomial Finset
variable {K : Type*} [Field K] {p I D M e : ℕ}
set_option maxHeartbeats 1100000 in
lemma sieve_multiplicity_bound {P : K[X]} (S : Finset K)
    (h : ∀ x ∈ S, M ≤ P.rootMultiplicity x) : S.card * M ≤ P.natDegree := by
  classical
  calc
    _ = ∑ _x ∈ S, M := by simp
    _ ≤ ∑ x ∈ S, P.roots.count x := sum_le_sum fun x hx => by rw [count_roots]; exact h x hx
    _ ≤ ∑ x ∈ S ∪ P.roots.toFinset, P.roots.count x :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (by simp)
    _ = P.roots.card := Multiset.sum_count_eq_card (by
      intro x hx
      exact mem_union_right _ (Multiset.mem_toFinset.mpr hx))
    _ ≤ _ := P.card_roots'
variable [CharP K p]
set_option maxHeartbeats 1100000 in
lemma sieve_high_order {P : K[X]} {x : K} (hP : P ≠ 0) (hM : M ≤ p)
    (h : ∀ j < M, (derivative^[j] P).eval x = 0) : M ≤ P.rootMultiplicity x := by
  cases M with
  | zero => exact Nat.zero_le _
  | succ n =>
    refine lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors'
      hP (fun j hj => h j (Nat.lt_succ_iff.mpr hj)) ?_
    intro j hj hj0
    apply mem_nonZeroDivisors_of_ne_zero
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
set_option maxHeartbeats 1100000 in
theorem sieve_stepanov {F : K[X]} {y : K} (hy : F.rootMultiplicity y = 1)
    (hp : 0 < p) (hD : D ≤ e) (he : e + D ≤ p) (hM : M ≤ p)
    (h : M * (I + D + M * F.natDegree + 1) < 2 * (I * D))
    (S : Finset K) (hS : ∀ x ∈ S, x^p = x ∧ F.eval x ≠ 0 ∧ F.eval x ^ e = 1) :
    S.card * M ≤ p * I + D + e * F.natDegree := by
  obtain ⟨u,v,huv,hs⟩ := sieve_system F e h
  let P := sieveBlock p u + sieveBlock p v * F^e
  have hn : P ≠ 0 := sieve_auxiliary_ne hD he hy (sieveBlock_zero_derivative u)
    (sieveBlock_zero_derivative v) (huv.imp (sieveBlock_ne (by omega))
      (sieveBlock_ne (by omega))) hp
  have hd : P.natDegree ≤ p * I + D + e * F.natDegree := by
    refine (natDegree_add_le _ _).trans (max_le
      ((sieveBlock_degree p u).trans (Nat.le_add_right _ _)) ?_)
    apply natDegree_mul_le.trans
    rw [natDegree_pow]
    exact Nat.add_le_add_right (sieveBlock_degree p v) _
  refine le_trans (sieve_multiplicity_bound (P := P) S ?_) hd
  intro x hx
  obtain ⟨hx',hx0,hxe⟩ := hS x hx
  apply sieve_high_order hn hM
  intro j hj
  have hu := sieveRow_eval F 0 j u hx' (pow_zero _)
  rw [pow_zero, mul_one] at hu
  have hv := sieveRow_eval F e j v hx' hxe
  have hh := hs j hj x
  rw [← hu, ← hv, ← mul_add] at hh
  have hlin : derivative^[j] P = derivative^[j] (sieveBlock p u) +
      derivative^[j] (sieveBlock p v * F^e) := by
    simp only [P, ← Module.End.pow_apply, map_add]
  rw [hlin, eval_add]
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hx0)
end Matrices
end
section -- SieveHalfSquares
namespace Matrices
open Polynomial Finset
set_option maxHeartbeats 1100000 in
private lemma sieve_parameters {h : ℕ} (hh : 1 ≤ h) :
    6*h * (4*h + 100*h^2 + 6*h*h + 1) < 2 * (4*h * (100*h^2)) := by
  have ha : h ≤ h^2 := by nlinarith
  have hb : 6 * (4*h + 100*h^2 + 6*h*h + 1) < 800*h^2 := by nlinarith
  nlinarith [Nat.mul_lt_mul_of_pos_left hb hh]
set_option maxHeartbeats 1100000 in
private lemma sieve_square_count {h p e U V : ℕ} (hh : 1 ≤ h) (he : p = 2*e + 1)
    (hp : 1000*h^2 < p)
    (hu : U*(6*h) ≤ p*(4*h) + 100*h^2 + e*h) (hv : V ≤ h) :
    10 * (U+V) ≤ 9 * p := by
  have ha : h ≤ h^2 := by nlinarith
  have hb : 1000*h ≤ p := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 6*h by omega)
  nlinarith [Nat.mul_le_mul_left h hv, Nat.mul_le_mul_left h hb,
    congrArg (fun t => t*h) he]
set_option maxHeartbeats 1100000 in
theorem sieve_square_residues {K : Type*} [Field K] {p : ℕ} [CharP K p]
    {F : K[X]} {y : K} (hy : F.rootMultiplicity y = 1)
    (hp : Nat.Prime p) (hlarge : 1000*F.natDegree^2 < p)
    (S : Finset K)
    (hS : ∀ x ∈ S, x^p = x ∧ ∃ z : K, F.eval x = z^2 ∧ z^p = z) :
    10*S.card ≤ 9*p := by
  classical
  have hn : F ≠ 0 := by intro hf; simp [hf] at hy
  have hh : 1 ≤ F.natDegree := by
    have := sieve_multiplicity_bound (P := F) (M := 1) {y} (by simp [hy])
    simp at this
    omega
  have hb : F.natDegree ≤ F.natDegree ^ 2 := by nlinarith
  obtain ⟨e,he⟩ := hp.odd_of_ne_two (by omega)
  let A := S.filter fun x => F.eval x ≠ 0
  let B := S.filter fun x => ¬ F.eval x ≠ 0
  have hB : B.card ≤ F.natDegree := by
    have hb' : ∀ x ∈ B, 1 ≤ F.rootMultiplicity x := by
      intro x hx
      exact (rootMultiplicity_pos hn).mpr (not_not.mp (mem_filter.mp hx).2)
    simpa using sieve_multiplicity_bound B hb'
  have hA : ∀ x ∈ A, x^p = x ∧ F.eval x ≠ 0 ∧ F.eval x ^ e = 1 := by
    intro x hx
    obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
    obtain ⟨hx3,z,hz,hz'⟩ := hS x hx1
    refine ⟨hx3,hx2,?_⟩
    have hz0 : z ≠ 0 := by intro h; simp [h,hz] at hx2
    rw [hz, ← pow_mul]
    apply mul_right_cancel₀ hz0
    rw [← pow_succ, one_mul, ← he, hz']
  have hu := sieve_stepanov (I := 4*F.natDegree) (D := 100*F.natDegree^2) (M := 6*F.natDegree) hy hp.pos (e := e) (by omega) (by omega) (by omega)
    (sieve_parameters hh) A hA
  have heq : A.card + B.card = S.card := card_filter_add_card_filter_not _
  rw [← heq]
  exact sieve_square_count hh he hlarge hu hB
end Matrices
end
section -- SieveHalfProgression
namespace Matrices
open Polynomial Finset
set_option maxHeartbeats 1100000 in
noncomputable def sieveBadFactor (P : ℤ[X]) (d c : ℤ) : ℤ :=
  d * c * P.leadingCoeff * sieveResultant P
set_option maxHeartbeats 1100000 in
theorem sieve_progression_mod {P : ℤ[X]} (h : 0 < P.natDegree) {d a c : ℤ}
    (S : Finset ℕ) (hS : ∀ k ∈ S, ∃ z : ℤ, d * P.eval (a+c*k) = z^2)
    {p : ℕ} (hp : Nat.Prime p) (hlarge : 1000*P.natDegree^2 < p)
    (hgood : ¬ (p:ℤ) ∣ sieveBadFactor P d c) :
    10 * (S.image (fun k => k%p)).card ≤ 9 * p := by
  classical
  let inst : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (AlgebraicClosure (ZMod p))
  let F : (AlgebraicClosure (ZMod p))[X] := C (d:(AlgebraicClosure (ZMod p))) * P.map f
  have hn : (sieveBadFactor P d c:(AlgebraicClosure (ZMod p))) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod p)) p]
    exact hgood
  simp only [sieveBadFactor, Int.cast_mul, mul_ne_zero_iff] at hn
  obtain ⟨⟨⟨hd,hc⟩,hL⟩,hR⟩ := hn
  obtain ⟨y,hy⟩ := sieve_simple_map P h hd hL hR
  have hm : 1000*F.natDegree^2 < p := by
    have hu : F.natDegree ≤ P.natDegree :=
      (natDegree_C_mul_le _ _).trans natDegree_map_le
    exact lt_of_le_of_lt (by gcongr) hlarge
  let R := S.image (fun k => k%p)
  let g (t : ℕ) : (AlgebraicClosure (ZMod p)) := f (a + c*t)
  let φ := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have ht (z : ℤ) : f z ^ p = f z := by
    rw [show f z = φ (z:ZMod p) by rw [map_intCast]; rfl, ← map_pow, ZMod.pow_card]
  have hg (i j : ℕ) : g i = g j ↔ i%p = j%p := by
    have he (k : ℕ) : g k = (a:(AlgebraicClosure (ZMod p))) + (c:(AlgebraicClosure (ZMod p))) * φ (k:ZMod p) := by simp [g,f]
    rw [he, he, add_right_inj, mul_right_inj' hc, φ.injective.eq_iff,
      ZMod.natCast_eq_natCast_iff']
  have hi : Set.InjOn g R := by
    intro i hi j hj hij
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    obtain ⟨l,_,rfl⟩ := mem_image.mp hj
    simpa only [Nat.mod_mod] using (hg _ _).mp hij
  change 10 * R.card ≤ _
  rw [← card_image_of_injOn hi]
  apply sieve_square_residues (F := F) hy hp hm
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨z,hz⟩ := hS k hk
  rw [(hg (k%p) k).mpr (Nat.mod_mod _ _)]
  refine ⟨ht _, f z, ?_, ht z⟩
  unfold F g
  rw [eval_mul, eval_C, eval_map_apply, ← map_pow, ← hz, map_mul]
  rfl
end Matrices
end
section -- SieveHalfGram
namespace Matrices
open Finset ComplexConjugate
variable {ι : Type*} [Fintype ι] {H : ℕ} {C : ℝ}
set_option maxHeartbeats 1100000 in
lemma sieve_gram_estimate (f : ι → ℕ → ℂ)
    (h : ∀ i, ∑ j, ‖∑ k ∈ range H, f i k * conj (f j k)‖ ≤ C)
    (z : ι → ℂ) :
    ∑ k ∈ range H, ‖∑ i, z i * f i k‖ ^ 2 ≤ C * ∑ i, ‖z i‖ ^ 2 := by
  let G (i j : ι) := ∑ k ∈ range H, f i k * conj (f j k)
  have hs (i j : ι) : ‖G j i‖ = ‖G i j‖ := by
    have hc : G j i = conj (G i j) := by
      unfold G
      simp only [map_sum, map_mul, starRingEnd_self_apply]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [hc, Complex.norm_conj]
  have ha : ((∑ k ∈ range H, ‖∑ i, z i * f i k‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, z i * conj (z j) * G i j := by
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, map_mul]
    conv_rhs => rw [sum_comm]
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    unfold G
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  let A (i j : ι) := ‖z i‖ ^ 2 * ‖G i j‖
  have hb : ∑ i, ∑ j, A i j ≤ C * ∑ i, ‖z i‖ ^ 2 := by
    rw [mul_comm, sum_mul]
    refine sum_le_sum fun i _ => ?_
    unfold A
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
  have hc : ∑ i, ∑ j, A j i ≤ C * ∑ i, ‖z i‖ ^ 2 := by rw [sum_comm]; exact hb
  calc
    _ = ‖∑ i, ∑ j, z i * conj (z j) * G i j‖ := by
      rw [← ha, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    _ ≤ ∑ i, ‖∑ j, z i * conj (z j) * G i j‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖z i * conj (z j) * G i j‖ := sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, (A i j + A j i) / 2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      unfold A
      rw [norm_mul, norm_mul, Complex.norm_conj, hs i j]
      nlinarith [mul_nonneg (sq_nonneg (‖z i‖ - ‖z j‖)) (norm_nonneg (G i j))]
    _ ≤ _ := by simp only [div_eq_mul_inv, ← Finset.sum_mul, sum_add_distrib]; linarith
set_option maxHeartbeats 1100000 in
lemma sieve_duality (f : ι → ℕ → ℂ)
    (h : ∀ i, ∑ j, ‖∑ k ∈ range H, f i k * conj (f j k)‖ ≤ C)
    (hC : 0 ≤ C) (S : Finset ℕ) (hS : S ⊆ range H) :
    ∑ i, ‖∑ k ∈ S, f i k‖ ^ 2 ≤ C * S.card := by
  let z i := conj (∑ k ∈ S, f i k)
  let g k := ∑ i, z i * f i k
  let B : ℝ := ∑ i, ‖∑ k ∈ S, f i k‖ ^ 2
  have he : ∑ k ∈ S, g k = (B:ℂ) := by
    unfold B g z
    rw [sum_comm]
    simp only [← mul_sum, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
  have hb : ∑ k ∈ S, ‖g k‖ ^ 2 ≤ C * B := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)) ?_
    have hi := sieve_gram_estimate f h z
    simpa only [g, B, z, Complex.norm_conj] using hi
  have hB : 0 ≤ B := by unfold B; exact sum_nonneg fun _ _ => sq_nonneg _
  have h1 : B ≤ ∑ k ∈ S, ‖g k‖ := by
    simpa only [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB] using
      (norm_sum_le S g)
  have hc : B^2 ≤ S.card * (C*B) := calc
    _ ≤ (∑ k ∈ S, ‖g k‖)^2 := by gcongr
    _ ≤ S.card * ∑ k ∈ S, ‖g k‖ ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun k => ‖g k‖)
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  rcases hB.eq_or_lt with hz | hp
  · change B ≤ _
    rw [← hz]
    positivity
  · change B ≤ _
    exact le_of_mul_le_mul_right (by nlinarith) hp
end Matrices
end
section -- SieveHalfSpacing
namespace Matrices
open Finset
variable {ι : Type*} {H : ℕ} {x : ι → ℝ}
set_option maxHeartbeats 1100000 in
def SieveSeparated (H : ℕ) (x : ι → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ z : ℤ, 1 ≤ |(H:ℝ) * (x i - x j + z)|
set_option maxHeartbeats 1100000 in
lemma SieveSeparated.neg (h : SieveSeparated H x) :
    SieveSeparated H (fun i => -x i) := by
  intro i j hij z
  simpa only [neg_sub_neg] using h j i hij.symm z
set_option maxHeartbeats 1100000 in
lemma SieveSeparated.fract (h : SieveSeparated H x) {i j : ι} (hij : i ≠ j) :
    1 ≤ (H:ℝ) * Int.fract (x i - x j) := by
  have hh := h i j hij (-⌊x i - x j⌋)
  rw [Int.cast_neg, ← sub_eq_add_neg, ← Int.fract, abs_of_nonneg
    (mul_nonneg (by positivity) (Int.fract_nonneg _))] at hh
  exact hh
set_option maxHeartbeats 1100000 in
lemma SieveSeparated.label_inj (h : SieveSeparated H x) (i : ι) :
    Function.Injective (fun j => ⌊(H:ℝ) * Int.fract (x i - x j)⌋₊) := by
  intro j k he
  by_contra hjk
  let f (a : ι) := (H:ℝ) * Int.fract (x i - x a)
  have hlo (a : ι) := Nat.floor_le (show 0 ≤ f a from
    mul_nonneg (by positivity) (Int.fract_nonneg _))
  have hhi (a : ι) := Nat.lt_floor_add_one (f a)
  change ⌊f j⌋₊ = ⌊f k⌋₊ at he
  have hj := hlo j
  have hj' := hhi j
  rw [he] at hj hj'
  have sep := h j k hjk (⌊x i - x j⌋ - ⌊x i - x k⌋)
  rw [Int.cast_sub, show (H:ℝ) * (x j - x k + (↑⌊x i - x j⌋ - ↑⌊x i - x k⌋)) =
    f k - f j by unfold f Int.fract; ring] at sep
  exact not_lt.mpr sep (abs_lt.mpr ⟨by linarith [hhi k, hlo k], by linarith [hhi k, hlo k]⟩)
set_option maxHeartbeats 1100000 in
lemma SieveSeparated.sum_inv [Fintype ι] [DecidableEq ι] (h : SieveSeparated H x)
    (i : ι) :
    ∑ j ∈ univ.erase i, (Int.fract (x i - x j))⁻¹ ≤ H * (1 + Real.log H) := by
  let f (j : ι) := ⌊(H:ℝ) * Int.fract (x i - x j)⌋₊
  have hlo {j : ι} (hj : j ∈ univ.erase i) : 1 ≤ f j :=
    (Nat.one_le_floor_iff _).mpr (h.fract (mem_erase.mp hj).1.symm)
  have hsub : (univ.erase i).image f ⊆ Icc 1 H := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    refine mem_Icc.mpr ⟨hlo hj, Nat.floor_le_of_le ?_⟩
    exact mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le
  calc
    _ ≤ ∑ j ∈ univ.erase i, (H:ℝ) * (f j : ℝ)⁻¹ := by
      refine sum_le_sum fun j hj => ?_
      have hfj : 0 < (f j : ℝ) := by exact_mod_cast Nat.lt_of_succ_le (hlo hj)
      have hd := h.fract (mem_erase.mp hj).1.symm
      have hpos : 0 < Int.fract (x i - x j) := pos_of_mul_pos_right
        (lt_of_lt_of_le zero_lt_one hd) (by positivity)
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hpos hfj, one_mul]
      exact Nat.floor_le (by positivity)
    _ = H * ∑ k ∈ (univ.erase i).image f, (k:ℝ)⁻¹ := by
      rw [sum_image (h.label_inj i).injOn, mul_sum]
    _ ≤ H * ∑ k ∈ Icc 1 H, (k:ℝ)⁻¹ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_le_one_add_log H) (by positivity)
end Matrices
end
section -- SieveHalfPhase
namespace Matrices
open Finset ComplexConjugate
set_option maxHeartbeats 1100000 in
noncomputable def sievePhase (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))
set_option maxHeartbeats 1100000 in
lemma sievePhase_norm (t : ℝ) : ‖sievePhase t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _
set_option maxHeartbeats 1100000 in
lemma sievePhase_add (t s : ℝ) : sievePhase (t + s) = sievePhase t * sievePhase s := by
  unfold sievePhase
  rw [mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]
set_option maxHeartbeats 1100000 in
lemma sievePhase_conj (t : ℝ) : conj (sievePhase t) = sievePhase (-t) := by
  unfold sievePhase
  rw [← Complex.exp_conj]
  simp [map_ofNat]
set_option maxHeartbeats 1100000 in
lemma sievePhase_int (z : ℤ) : sievePhase z = 1 := by
  unfold sievePhase
  convert Complex.exp_int_mul_two_pi_mul_I z using 2
  push_cast
  ring
set_option maxHeartbeats 1100000 in
lemma sievePhase_fract (t : ℝ) : sievePhase (Int.fract t) = sievePhase t := by
  rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, sievePhase_add, sievePhase_int, mul_one]
set_option maxHeartbeats 1100000 in
lemma sievePhase_pow (t : ℝ) (k : ℕ) : sievePhase t ^ k = sievePhase (t*k) := by
  induction k with
  | zero => simp [sievePhase]
  | succ k ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, sievePhase_add]
set_option maxHeartbeats 1100000 in
lemma sievePhase_small {t : ℝ} (ht : Int.fract t ≤ 1/2) :
    4 * Int.fract t ≤ ‖sievePhase t - 1‖ := by
  rw [← sievePhase_fract t, sievePhase, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hp := Real.pi_pos
  have hd := Int.fract_nonneg t
  have h := Real.mul_le_sin (x := Real.pi * Int.fract t)
    (mul_nonneg hp.le hd) (by nlinarith)
  rw [show 2 / Real.pi * (Real.pi * Int.fract t) = 2 * Int.fract t by field_simp] at h
  simp only [show 2 * Real.pi * Int.fract t / 2 = Real.pi * Int.fract t by ring]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [le_abs_self (Real.sin (Real.pi * Int.fract t))]
set_option maxHeartbeats 1100000 in
lemma sievePhase_kernel (H : ℕ) {t : ℝ} (ht : 0 < Int.fract t) :
    ‖∑ k ∈ range H, sievePhase t ^ k‖ ≤ (Int.fract t)⁻¹ + (Int.fract (-t))⁻¹ := by
  let S := ∑ k ∈ range H, sievePhase t ^ k
  have hb : ‖S‖ * ‖sievePhase t - 1‖ ≤ 2 := by
    unfold S
    rw [← norm_mul, geom_sum_mul]
    exact (norm_sub_le _ _).trans (by rw [norm_pow, sievePhase_norm, one_pow, norm_one]; norm_num)
  have hc {a : ℝ} (ha : 0 < a) (h : 4 * a ≤ ‖sievePhase t - 1‖) : ‖S‖ ≤ a⁻¹ := by
    rw [← one_div, le_div_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg S)]
  have hn : 0 < Int.fract (-t) := by rw [Int.fract_neg ht.ne']; linarith [Int.fract_lt_one t]
  by_cases hm : Int.fract t ≤ 1/2
  · exact le_add_of_le_of_nonneg (hc ht (sievePhase_small hm)) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) (hc hn ?_)
    have h := sievePhase_small (t := -t) (by rw [Int.fract_neg ht.ne']; linarith)
    rw [← sievePhase_conj, show (1 : ℂ) = conj 1 by simp, ← map_sub, Complex.norm_conj] at h
    exact h
set_option maxHeartbeats 1100000 in
lemma SieveSeparated.kernel {ι : Type*} [Fintype ι] {H : ℕ} {x : ι → ℝ}
    (h : SieveSeparated H x) (i : ι) :
    ∑ j, ‖∑ k ∈ range H, sievePhase (x i) ^ k * conj (sievePhase (x j) ^ k)‖ ≤
      H * (3 + 2 * Real.log H) := by
  classical
  have ht := h.neg.sum_inv i
  simp only [show ∀ j, -x i - -x j = -(x i - x j) by intro j; ring] at ht
  simp_rw [map_pow, sievePhase_conj, ← mul_pow, ← sievePhase_add, ← sub_eq_add_neg]
  rw [← sum_erase_add _ _ (mem_univ i)]
  have he : sievePhase 0 = 1 := by simp [sievePhase]
  simp only [sub_self, he, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
  have hb : ∑ j ∈ univ.erase i, ‖∑ k ∈ range H, sievePhase (x i - x j) ^ k‖ ≤
      ∑ j ∈ univ.erase i, ((Int.fract (x i - x j))⁻¹ + (Int.fract (-(x i - x j)))⁻¹) := by
    refine sum_le_sum fun j hj => sievePhase_kernel H ?_
    exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one
      (h.fract (mem_erase.mp hj).1.symm)) (by positivity)
  rw [Finset.sum_add_distrib] at hb
  linarith [h.sum_inv i]
end Matrices
end
section -- SieveHalfParseval
namespace Matrices
open Finset ComplexConjugate
set_option maxHeartbeats 1100000 in
lemma sievePhase_one_iff {t : ℝ} : sievePhase t = 1 ↔ ∃ z : ℤ, t = z := by
  refine ⟨fun h => ?_, by rintro ⟨z,rfl⟩; exact sievePhase_int z⟩
  obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨z, Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_intCast]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  apply mul_left_cancel₀ (show (2 * Real.pi * Complex.I : ℂ) ≠ 0 by exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero)
  push_cast at hz
  linear_combination hz
set_option maxHeartbeats 1100000 in
lemma sieve_phase_orthogonal {p a b : ℕ} (ha : a < p) (hb : b < p) :
    ∑ j ∈ range p, sievePhase (j/(p:ℝ))^a * conj (sievePhase (j/(p:ℝ))^b) =
      if a=b then (p:ℂ) else 0 := by
  have hp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  let t := ((a:ℝ)-b) / p
  have he (j : ℕ) : sievePhase (j/(p:ℝ))^a * conj (sievePhase (j/(p:ℝ))^b) =
      sievePhase t ^ j := by
    rw [sievePhase_pow, sievePhase_pow, sievePhase_conj, ← sievePhase_add, sievePhase_pow]
    unfold t
    congr 1
    ring
  simp_rw [he]
  by_cases hab : a=b
  · subst b
    simp [t,sievePhase]
  rw [if_neg hab]
  have hne : sievePhase t ≠ 1 := by
    intro ht
    obtain ⟨z,hz⟩ := sievePhase_one_iff.mp ht
    have ha' : (a:ℝ) < p := by exact_mod_cast ha
    have hb' : (b:ℝ) < p := by exact_mod_cast hb
    have h1 : t < 1 := (div_lt_iff₀ hp).mpr (by linarith [(Nat.cast_nonneg (α:=ℝ) b)])
    have h2 : -1 < t := (lt_div_iff₀ hp).mpr (by linarith [(Nat.cast_nonneg (α:=ℝ) a)])
    rw [hz] at h1 h2
    have hz1 : z < 1 := by exact_mod_cast h1
    have hz2 : -1 < z := by exact_mod_cast h2
    rw [show z = 0 by omega, Int.cast_zero] at hz
    have hh := (div_eq_zero_iff.mp hz).resolve_right hp.ne'
    exact hab (by exact_mod_cast sub_eq_zero.mp hh)
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  rw [geom_sum_mul, sievePhase_pow, zero_mul, sub_eq_zero]
  exact sievePhase_one_iff.mpr ⟨(a:ℤ)-b, by unfold t; push_cast; field_simp⟩
set_option maxHeartbeats 1100000 in
lemma sieve_phase_mod {p : ℕ} (hp : 0 < p) (a j : ℕ) :
    sievePhase (j/(p:ℝ)) ^ a = sievePhase (j/(p:ℝ)) ^ (a%p) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have he : sievePhase (j/(p:ℝ))^p = 1 := by
    rw [sievePhase_pow]
    exact sievePhase_one_iff.mpr ⟨j, by push_cast; field_simp⟩
  conv_lhs => rw [← Nat.mod_add_div a p, pow_add, pow_mul, he, one_pow, mul_one]
set_option maxHeartbeats 1100000 in
lemma sieve_phase_parseval {p : ℕ} (R : Finset ℕ) (hR : ∀ a ∈ R, a < p)
    (w : ℕ → ℝ) :
    ∑ j ∈ range p, ‖∑ a ∈ R, w a * sievePhase (j/(p:ℝ))^a‖^2 =
      (p:ℝ) * ∑ a ∈ R, w a ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
    ← Complex.mul_conj', map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  have h (b : ℕ) (hb : b ∈ R) :
      ∑ j ∈ range p, (w b : ℂ) * sievePhase (j/(p:ℝ))^b *
        ((w a : ℂ) * conj (sievePhase (j/(p:ℝ))^a)) =
      (w a:ℂ) * w b * (if b=a then (p:ℂ) else 0) := by
    rw [← sieve_phase_orthogonal (hR b hb) (hR a ha), mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl h, sum_eq_single_of_mem a ha (by intros; simp_all)]
  simp [pow_two, mul_comm]
set_option maxHeartbeats 1100000 in
lemma sieve_phase_lower {p : ℕ} (hp : 0 < p) (S : Finset ℕ)
    (hr : 10 * (S.image (fun a => a%p)).card ≤ 9 * p) :
    (S.card:ℝ)^2 / 9 ≤ ∑ j ∈ Ico 1 p, ‖∑ k ∈ S, sievePhase (j/(p:ℝ))^k‖^2 := by
  let R := S.image (fun a => a%p)
  let w := fun a => ((S.filter (fun k => k%p = a)).card:ℝ)
  have hR : ∀ a ∈ R, a < p := by
    intro a ha
    obtain ⟨k, _, rfl⟩ := mem_image.mp ha
    exact Nat.mod_lt _ hp
  have hm : ∀ k ∈ S, k%p ∈ R := fun k hk => mem_image_of_mem _ hk
  have hw : ∑ a ∈ R, w a = (S.card:ℝ) := by
    simpa [w] using sum_fiberwise_of_maps_to hm (fun _ => (1:ℝ))
  have he (j : ℕ) : ∑ k ∈ S, sievePhase (j/(p:ℝ))^k =
      ∑ a ∈ R, w a * sievePhase (j/(p:ℝ))^a := by
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun a _ => ?_
    have ha (k : ℕ) (hk : k ∈ S.filter (fun t => t%p = a)) :
        sievePhase (j/(p:ℝ))^k = sievePhase (j/(p:ℝ))^a := by
      rw [sieve_phase_mod hp k j, (mem_filter.mp hk).2]
    rw [sum_congr rfl ha, sum_const, nsmul_eq_mul]
    simp [w]
  have hq := sieve_phase_parseval R hR w
  simp_rw [← he] at hq
  rw [← sum_range_add_sum_Ico _ (show 1 ≤ p from hp), sum_range_one] at hq
  have he0 : sievePhase (↑(0:ℕ) / (p:ℝ)) = 1 := by simp [sievePhase]
  simp only [he0, one_pow, sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast] at hq
  have hc : (S.card:ℝ)^2 ≤ R.card * ∑ a ∈ R, w a ^ 2 := by
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hw] using
      sum_mul_sq_le_sq_mul_sq R (fun _ => (1:ℝ)) w
  have hr' : 10 * (R.card:ℝ) ≤ 9 * p := by exact_mod_cast hr
  have hh := mul_le_mul_of_nonneg_right hr'
    (show 0 ≤ ∑ a ∈ R, w a ^ 2 from sum_nonneg fun _ _ => sq_nonneg _)
  nlinarith
end Matrices
end
section -- SieveHalfRational
namespace Matrices
open Finset
set_option maxHeartbeats 1100000 in
lemma rational_separation {p q a b H : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hh : p*q ≤ H) (ha : a ∈ Ico 1 p) (hb : b ∈ Ico 1 q)
    (hne : ¬(p = q ∧ a = b)) (z : ℤ) :
    1 ≤ |(H:ℝ) * (a / (p:ℝ) - b / (q:ℝ) + z)| := by
  obtain ⟨ha, ha'⟩ := mem_Ico.mp ha
  obtain ⟨hb, hb'⟩ := mem_Ico.mp hb
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hne' : (a:ℤ)*q - b*p + z*p*q ≠ 0 := by
    intro he
    have hz : z = 0 := by
      have h1 : (a:ℤ)*q < p*q := by exact_mod_cast Nat.mul_lt_mul_of_pos_right ha' hq0
      have h2 : (b:ℤ)*p < p*q := by
        rw [mul_comm (p:ℤ)]
        exact_mod_cast Nat.mul_lt_mul_of_pos_right hb' hp0
      rcases lt_trichotomy z 0 with hz|hz|hz
      · have : z ≤ -1 := by omega
        nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ (p:ℤ)*q by positivity),
          show 0 ≤ (b:ℤ)*p by positivity]
      · exact hz
      · have : 1 ≤ z := by omega
        nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ (p:ℤ)*q by positivity),
          show 0 ≤ (a:ℤ)*q by positivity]
    rw [hz, zero_mul, zero_mul, add_zero, sub_eq_zero] at he
    have h' : a*q = b*p := by exact_mod_cast he
    have hpq : p ∣ q := (hp.dvd_mul.mp (show p ∣ a*q by rw [h']; exact dvd_mul_left _ _)).resolve_left
      (Nat.not_dvd_of_pos_of_lt ha ha')
    have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    subst q
    exact hne ⟨rfl, Nat.eq_of_mul_eq_mul_right hp0 h'⟩
  have h0 : (1:ℝ) ≤ |(a:ℝ)*q - b*p + z*p*q| := by exact_mod_cast Int.one_le_abs hne'
  rw [show (a:ℝ)*q - b*p + z*p*q =
    ((p:ℝ)*q) * (a / (p:ℝ) - b / (q:ℝ) + z) by field_simp,
    abs_mul, abs_of_nonneg (show 0 ≤ (p:ℝ)*q by positivity)] at h0
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (H:ℝ) by positivity)]
  exact h0.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (abs_nonneg _))
set_option maxHeartbeats 1100000 in
def sieveFractions (P : Finset ℕ) := P.sigma (fun p => Ico 1 p)
set_option maxHeartbeats 1100000 in
lemma sieveFractions_separated {P : Finset ℕ} {H : ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p^2 ≤ H) :
    SieveSeparated H (fun x : ↥(sieveFractions P) => (x.val.2:ℝ)/x.val.1) := by
  rintro ⟨⟨p,a⟩,hpa⟩ ⟨⟨q,b⟩,hqb⟩ h z
  obtain ⟨hp',ha⟩ := mem_sigma.mp hpa
  obtain ⟨hq',hb⟩ := mem_sigma.mp hqb
  obtain ⟨h1,h2⟩ := hp p hp'
  obtain ⟨h3,h4⟩ := hp q hq'
  apply rational_separation h1 h3 (by rcases le_total p q with h|h <;> nlinarith) ha hb _ z
  rintro ⟨he,hf⟩
  apply h
  change a = b at hf
  subst q b
  rfl
end Matrices
end
section -- SieveHalfLarge
namespace Matrices
open Finset
set_option maxHeartbeats 1100000 in
theorem sieve_large {P S : Finset ℕ} {H : ℕ} (hH : 1 ≤ H)
    (hS : S ⊆ range H) (hp : ∀ p ∈ P, Nat.Prime p ∧ p^2 ≤ H)
    (hr : ∀ p ∈ P, 10 * (S.image (fun a => a%p)).card ≤ 9 * p) :
    (P.card:ℝ) * S.card ≤ 9 * H * (3 + 2 * Real.log H) := by
  let C := (H:ℝ) * (3 + 2 * Real.log H)
  have hl := Real.log_nonneg (show (1:ℝ) ≤ H by exact_mod_cast hH)
  have hC : 0 ≤ C := by unfold C; positivity
  let x (a : ↥(sieveFractions P)) : ℝ := a.val.2 / (a.val.1:ℝ)
  have h := sieve_duality (fun a k => sievePhase (x a) ^ k)
    (sieveFractions_separated hp).kernel hC S hS
  have hb : (P.card:ℝ) * ((S.card:ℝ)^2 / 9) ≤ C * S.card := by
    refine le_trans ?_ h
    let F (a : (Σ _ : ℕ, ℕ)) := ‖∑ k ∈ S, sievePhase (a.2 / (a.1:ℝ))^k‖^2
    change _ ≤ ∑ a : ↥(sieveFractions P), F a.val
    change _ ≤ ∑ a ∈ (sieveFractions P).attach, F a.val
    rw [sum_attach (sieveFractions P) F, sieveFractions, sum_sigma]
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun p hm => sieve_phase_lower (hp p hm).1.pos S (hr p hm)
  rcases Nat.eq_zero_or_pos S.card with hz | hz
  · rw [hz, Nat.cast_zero, mul_zero]; positivity
  · have hs : (0:ℝ) < S.card := by exact_mod_cast hz
    unfold C at hb
    exact le_of_mul_le_mul_right (by nlinarith) hs
end Matrices
end
section -- SieveHalfChebyshev
namespace Matrices
open Finset Real
set_option maxHeartbeats 1100000 in
theorem sieve_half {D S : Finset ℕ} {H : ℕ} (hH : 1 < H)
    (hS : S ⊆ range H) (hr : ∀ p : ℕ, Nat.Prime p → p^2 ≤ H → p ∉ D →
      10 * (S.image (fun a => a%p)).card ≤ 9 * p) :
    (S.card:ℝ) * log 2 ≤ √H *
      ((9 * (3 + 2 * log H) + D.card) * log (√H) + log 2 + log (√H + 2)) := by
  let Q := Nat.primesLE ⌊√(H:ℝ)⌋₊
  let P := Q \ D
  have hp (p : ℕ) (hm : p ∈ P) : p.Prime ∧ p^2 ≤ H := by
    obtain ⟨hl, ha⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hm).1
    refine ⟨ha, ?_⟩
    have hh := Nat.le_floor_iff (show 0 ≤ √(H:ℝ) by positivity) |>.mp hl
    have hh' : (p:ℝ)^2 ≤ H := by
      exact (pow_le_pow_left₀ (by positivity) hh 2).trans_eq (Real.sq_sqrt (by positivity))
    exact_mod_cast hh'
  have hu := sieve_large hH.le hS hp fun p hm =>
    hr p (hp p hm).1 (hp p hm).2 (mem_sdiff.mp hm).2
  have hcard : (S.card:ℝ) ≤ H := by
    exact_mod_cast (card_le_card hS).trans_eq (card_range _)
  have hc : (Q.card:ℝ) ≤ P.card + (D.card:ℝ) := by
    have : Q.card ≤ P.card + D.card := by
      have hh := card_sdiff_add_card_inter Q D
      have hi := card_le_card (inter_subset_right (s₁ := Q) (s₂ := D))
      unfold P
      omega
    exact_mod_cast this
  have hQ : (Q.card:ℝ) * S.card ≤ H * (9 * (3 + 2 * log H) + D.card) := by
    nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) S.card),
      mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg (α:=ℝ) D.card)]
  have hs : (1:ℝ) < √H := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ H by positivity), Real.sqrt_nonneg (H:ℝ), show (1:ℝ) < H by exact_mod_cast hH]
  have hlog := Real.log_pos hs
  have hlo : (√H - 1) * log 2 - log (√H + 2) ≤ (Q.card:ℝ) * log (√H) := by
    unfold Q
    rw [Nat.primesLE_card_eq_primeCounting]
    exact (div_le_iff₀ hlog).mp (Chebyshev.pi_ge' hs)
  have hpos : 0 ≤ log 2 + log (√H + 2) :=
    add_nonneg (log_nonneg (by norm_num)) (log_nonneg (by linarith))
  apply le_of_mul_le_mul_left _ (lt_trans zero_lt_one hs)
  rw [← mul_assoc (√H) (√H), ← pow_two, Real.sq_sqrt (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg (α:=ℝ) S.card),
    mul_le_mul_of_nonneg_right hQ hlog.le, mul_le_mul_of_nonneg_right hcard hpos]
end Matrices
end
section -- SieveHalfSquareCount
namespace Matrices
open Polynomial Finset Real
set_option maxHeartbeats 1100000 in
lemma sieve_prime_factor_bound {n : ℕ} (hn : n ≠ 0) :
    (n.primeFactors.card:ℝ) ≤ log n / log 2 := by
  have hh : 2^n.primeFactors.card ≤ n := by
    refine le_trans ?_ (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))
    rw [← prod_const]
    exact prod_le_prod (by intros; omega) fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
  rw [le_div_iff₀ (log_pos (by norm_num)), ← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast hh)
set_option maxHeartbeats 1100000 in
theorem sieve_square_count_explicit {P : ℤ[X]} (h : 0 < P.natDegree) {d a c : ℤ}
    (hn : sieveBadFactor P d c ≠ 0) {H : ℕ} (hH : 1 < H)
    (S : Finset ℕ) (hS : S ⊆ range H) (hs : ∀ k ∈ S, ∃ z : ℤ, d * P.eval (a+c*k) = z^2) :
    (S.card:ℝ) * log 2 ≤ √H *
      ((9 * (3 + 2 * log H) + (1000*(P.natDegree:ℝ)^2 + 1 +
        log (sieveBadFactor P d c).natAbs / log 2)) * log (√H) + log 2 + log (√H + 2)) := by
  let R := (sieveBadFactor P d c).natAbs
  let D := range (1000*P.natDegree^2 + 1) ∪ R.primeFactors
  have hR : R ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hc : (D.card:ℝ) ≤ 1000*(P.natDegree:ℝ)^2 + 1 + log R / log 2 := by
    have hh : D.card ≤ 1000*P.natDegree^2 + 1 + R.primeFactors.card :=
      (card_union_le _ _).trans_eq (by rw [card_range])
    exact le_trans (by exact_mod_cast hh)
      (add_le_add le_rfl (sieve_prime_factor_bound hR))
  have he (p : ℕ) (hp : Nat.Prime p) (_ : p^2 ≤ H) (hd : p ∉ D) :
      10 * (S.image (fun a => a%p)).card ≤ 9*p := by
    have hlarge : 1000*P.natDegree^2 < p := by
      by_contra! hh
      exact hd (mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le hh)))
    apply sieve_progression_mod h S hs hp hlarge
    intro hdiv
    apply hd
    exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdiv, hR⟩)
  have hsqrt : (1:ℝ) ≤ √H := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ H by positivity), Real.sqrt_nonneg (H:ℝ),
      show (1:ℝ) < H by exact_mod_cast hH]
  have hl := log_nonneg hsqrt
  refine (sieve_half hH hS he).trans ?_
  gcongr
end Matrices
end
section -- SieveHalfRadical
namespace Matrices
open Finset
noncomputable section
set_option maxHeartbeats 1100000 in
theorem ramification_weight {m k : ℕ} (hk : k ∈ Icc 2 m) :
    k*m ≤ ∑ j ∈ Icc 2 m, if m+2 ≤ j+k then 2*j else 0 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  let L := m+2-k
  have he : (Icc 2 m).filter (fun j => m+2 ≤ j+k) = Icc L m := by
    ext j
    simp only [mem_filter,mem_Icc]
    unfold L
    omega
  rw [← sum_filter,he,← mul_sum,two_mul]
  have hw : (∑ j ∈ Icc L m, j) = ∑ j ∈ Icc L m, (L+m-j) := by
    refine sum_bij (fun j _ => L+m-j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_Icc] at hj ⊢
      omega
    · intro i hi j hj h
      rw [mem_Icc] at hi hj
      omega
    · intro j hj
      rw [mem_Icc] at hj
      exact ⟨L+m-j,mem_Icc.mpr (by omega),by omega⟩
    · intro j hj
      rw [mem_Icc] at hj
      omega
  conv_rhs => rhs; rw [hw]
  rw [← sum_add_distrib]
  have hh : ∑ j ∈ Icc L m, (j+(L+m-j)) = ∑ _j ∈ Icc L m, (L+m) :=
    sum_congr rfl fun j hj => by have h := mem_Icc.mp hj;omega
  rw [hh,sum_const,smul_eq_mul,Nat.card_Icc]
  have he' : m+1-L = k-1 := by unfold L; omega
  rw [he']
  have hL : L+k = m+2 := by unfold L;omega
  have h1 : k-1+1=k := by omega
  have h2 : k-2+2=k := by omega
  have h3 : m+1-k+k=m+1 := by omega
  nlinarith [congrArg (fun x => (k-1)*x) hL,congrArg (fun x => x*k) h1,
    congrArg (fun x => x*m) h1,congrArg (fun x => x*(m+1-k)) h2,congrArg (fun x => k*x) h3]
set_option maxHeartbeats 1100000 in
theorem imprimitive_cost {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (h : 5 ≤ d*m) :
    m*(d*(d+1)/2)+d*(m*(m-1)/2) ≤ (d*m)*(d*m-1)/2 := by
  have hh : d+m+1 ≤ d*m := by
    by_cases h' : d = 2
    · subst d;omega
    · nlinarith
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  calc
    _ ≤ m*(d*(d+1))+d*(m*(m-1)) := by
      rw [add_mul,mul_assoc,mul_assoc d]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
        (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
    _ = d*m*(d+m) := by
      obtain _|m := m
      · omega
      rw [Nat.add_sub_cancel]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
end
end Matrices
end
section -- SeparationOrder
namespace Matrices
set_option maxHeartbeats 1100000 in
abbrev UpperPair (n : ℕ) := {a : Fin n × Fin n // a.1 < a.2}
variable {n : ℕ}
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
set_option maxHeartbeats 1100000 in
theorem rationalSection_span :
    span ℚ (castRatVec ι '' (rationalSection P : Set (ι → ℤ))) = P := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨z, hz, rfl⟩
    exact hz
  · intro x hx
    obtain ⟨d, hd, z, he⟩ := clear_vector_denominators x
    apply (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ) |>.mpr hd)).mp
    apply subset_span
    exact ⟨z, (mem_rationalSection P).mpr (he.symm ▸ P.smul_mem (d : ℚ) hx), he⟩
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
section -- SectionFull
namespace Matrices
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : Submodule ℤ E) (P : Submodule ℝ E)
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
end Matrices
end
section -- QRInvariantTriangular
namespace Matrices
open MeasureTheory Submodule Metric Set Module
open scoped ENNReal
noncomputable section
variable {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
end
end Matrices
end
section -- MatrixMeasure
namespace Matrices
open MeasureTheory
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
end Matrices
end
section -- MatrixQRIntegral
namespace Matrices
open MeasureTheory Matrix Module
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {n : ℕ}
end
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
section -- FlagOrderIndex
namespace Matrices
noncomputable section
variable {r : ℕ} (m : Fin r → ℕ)
set_option maxHeartbeats 1100000 in
def orderedBlockIndex : BlockIndex m ≃ Fin (∑ i, m i) :=
  toLex.trans (Fintype.orderIsoFinOfCardEq (Lex (BlockIndex m)) (by
    rw [← Fintype.card_congr (toLex : BlockIndex m ≃ Lex (BlockIndex m))]
    simp [BlockIndex, Fintype.card_sigma])).symm.toEquiv
end
end Matrices
end
section -- UpperCoordinateSplit
namespace Matrices
open MeasureTheory Matrix Set
open scoped ENNReal
noncomputable section
variable {k l : ℕ}
end
end Matrices
end
section -- MatrixCube
namespace Matrices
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
end Matrices.ReducedFrame
end
section -- RationalHeightBound
namespace Matrices
open Module Submodule MeasureTheory InnerProductSpace
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
end
variable {n k : ℕ} (P : Submodule ℚ (Fin n → ℚ))
set_option maxHeartbeats 1100000 in
noncomputable def euclideanIntVector (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  (euclideanCoordinates n).symm (castRealVec n z)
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
end FlagLifts
end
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
section -- Noncyclic
namespace Matrices
open Polynomial Matrix
variable {K : Type} [Field K] {n m : ℕ}
end Matrices
end
section -- Counts
namespace Matrices
open Polynomial Matrix
noncomputable section
set_option maxHeartbeats 1100000 in
def reducibleCount (n : ℕ) (b : Body) (T : ℝ) : ℕ :=
  (family b T (fun A : Mat n => ¬ Irreducible A.charpoly)).card
end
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
section -- ExceptionalCounts
namespace Matrices
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1100000 in
def FullSymmetric (n : ℕ) (f : ℚ[X]) : Prop :=
  RationalFullGalois (fun _ : Fin 1 => n) (fun _ => f)
set_option maxHeartbeats 1100000 in
def exceptionalCount (n : ℕ) (b : Body) (T : ℝ) : ℕ :=
  (family b T (fun A : Mat n => ¬FullSymmetric n A.charpoly)).card
set_option maxHeartbeats 1100000 in
def exceptionalIrreducibles (n : ℕ) (b : Body) (T : ℝ) : Finset (Mat n) :=
  family b T fun A => Irreducible A.charpoly ∧ ¬FullSymmetric n A.charpoly
set_option maxHeartbeats 1100000 in
def weightedIntegral (n : ℕ) (T : ℝ) (P : ℤ[X]) : Prop :=
  P.Monic ∧ P.natDegree = n ∧ ∀ k, |(P.coeff k : ℝ)| ≤
    (2 * max 1 (n : ℝ)) ^ n * T ^ (n - k)
set_option maxHeartbeats 1100000 in
lemma weightedIntegral_finite (n : ℕ) (T : ℝ) :
    {P | weightedIntegral n T P}.Finite := by
  let R (k : Fin (n+1)) := ⌊(2 * max 1 (n : ℝ)) ^ n * T ^ (n - k.val)⌋
  let v (P : ℤ[X]) (k : Fin (n+1)) := P.coeff k.val
  have hh : (Set.univ.pi fun k => Set.Icc (-(R k)) (R k)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  apply Set.Finite.of_finite_image (f := v) (hh.subset ?_)
  · intro P hP Q hQ he
    exact (ext_iff_natDegree_le hP.2.1.le hQ.2.1.le).mpr fun i hi =>
      congrFun he ⟨i,Nat.lt_succ_of_le hi⟩
  · rintro _ ⟨P,hP,rfl⟩ k _
    have hb := hP.2.2 k.val
    refine ⟨?_,Int.le_floor.mpr ((le_abs_self _).trans hb)⟩
    rw [neg_le, Int.le_floor, Int.cast_neg]
    exact (neg_le_abs _).trans hb
set_option maxHeartbeats 1100000 in
def exceptionalPolynomials (n : ℕ) (T : ℝ) : Finset ℚ[X] := by
  classical
  exact ((weightedIntegral_finite n T).toFinset.image
    (Polynomial.map (Int.castRingHom ℚ))).filter fun f => Irreducible f ∧ ¬FullSymmetric n f
set_option maxHeartbeats 1100000 in
lemma exceptional_decomposition {n : ℕ} (hn : 0 < n) (b : Body) (T : ℝ) :
    exceptionalCount n b T = reducibleCount n b T + (exceptionalIrreducibles n b T).card := by
  classical
  let A := family b T (fun A : Mat n => ¬ Irreducible A.charpoly)
  let B := exceptionalIrreducibles n b T
  have hd : Disjoint A B := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (mem_family.mp hx).2 (mem_family.mp hy).2.1
  have he : family b T (fun A : Mat n => ¬FullSymmetric n A.charpoly) = A ∪ B := by
    ext x
    have hh : FullSymmetric n x.charpoly → Irreducible x.charpoly :=
      fun h => RationalFullGalois.irreducible h (fun _ => ⟨x.charpoly_monic, by simp⟩) 0 hn
    simp only [A, B, exceptionalIrreducibles, mem_union, mem_family]
    tauto
  exact (congrArg card he).trans (card_union_of_disjoint hd)
set_option maxHeartbeats 1100000 in
lemma exceptional_image {n : ℕ} {b : Body} {T : ℝ} (hT : 0 ≤ T) {A : Mat n}
    (hA : A ∈ exceptionalIrreducibles n b T) : A.charpoly ∈ exceptionalPolynomials n T := by
  classical
  obtain ⟨h,hh⟩ := mem_family.mp hA
  obtain ⟨B,rfl⟩ := h.integer_lift
  have he (i j : Fin n) : |(B i j : ℝ)| ≤ T := by
    obtain ⟨z,hz,hb⟩ := h.1 i j
    have hz' : B i j = z := Int.cast_injective (α := ℚ) hz
    rwa [hz']
  refine mem_filter.mpr ⟨mem_image.mpr ⟨B.charpoly, ?_, (B.charpoly_map _).symm⟩,hh⟩
  refine (Set.Finite.mem_toFinset _).mpr ⟨B.charpoly_monic, by simp, fun k => ?_⟩
  simpa using factor_coefficient_bound hT he B.charpoly_monic (dvd_refl _) k
set_option maxHeartbeats 1100000 in
def charpolyMultiplicity (n : ℕ) (b : Body) (T : ℝ) (f : ℚ[X]) : ℕ :=
  (family b T fun A : Mat n => A.charpoly = f).card
set_option maxHeartbeats 1100000 in
theorem exceptional_count_exact {n : ℕ} (hn : 0 < n) (b : Body) {T : ℝ} (hT : 0 ≤ T) :
    exceptionalCount n b T - reducibleCount n b T =
      ∑ f ∈ exceptionalPolynomials n T, charpolyMultiplicity n b T f := by
  classical
  rw [exceptional_decomposition hn, Nat.add_sub_cancel_left]
  let S := exceptionalIrreducibles n b T
  have hh := sum_fiberwise_of_maps_to (s := S) (t := exceptionalPolynomials n T)
    (g := fun A => A.charpoly) (fun _ ha => exceptional_image hT ha) (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at hh
  rw [← hh]
  refine sum_congr rfl fun f hf => congrArg card ?_
  have hi := (mem_filter.mp hf).2
  ext A
  simp only [S, exceptionalIrreducibles, mem_filter, mem_family]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hi⟩,h.2⟩⟩
end
end Matrices
end
section -- ExceptionalProfile
namespace Matrices
open NumberField Module Polynomial
set_option maxHeartbeats 1100000 in
theorem exceptional_proper {n : ℕ} (f : ℚ[X]) [h : Fact (Irreducible f)]
    (hd : f.natDegree = n) (P : ℤ[X]) (he : P.map (algebraMap ℤ ℚ) = f)
    (hbad : ¬FullSymmetric n f) :
    (exceptionalAction (AdjoinRoot f) f.SplittingField).range ≠ ⊤ := by
  classical
  intro hf
  let e : Fin n ≃ (AdjoinRoot f →ₐ[ℚ] f.SplittingField) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, exceptional_embedding_card,
      exceptional_root_degree, hd])
  let a (_ : Fin 1) (j : Fin n) := e j (AdjoinRoot.root f)
  have hr : DistinctRoots (k := fun _ : Fin 1 => n) (fun _ => P) a := by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ heq
      have hh : x = y := e.injective (AdjoinRoot.algHom_ext heq)
      cases Subsingleton.elim i j
      cases hh
      rfl
    · intro i j
      rw [aeval_eq_aeval_map (φ := algebraMap ℤ ℚ) (by exact Subsingleton.elim _ _), he]
      exact AdjoinRoot.aeval_algHom_eq_zero f (e j)
  have ha : rootAction (k := fun _ : Fin 1 => n) a = ⊤ := by
    apply top_unique
    intro σ _
    let τ := (e.symm.trans (σ 0)).trans e
    obtain ⟨g,hg⟩ := (show τ ∈ (exceptionalAction (AdjoinRoot f) f.SplittingField).range
      by rw [hf]; trivial)
    refine ⟨g, fun i j => ?_⟩
    have hh := DFunLike.congr_fun (Equiv.ext_iff.mp hg (e j)) (AdjoinRoot.root f)
    simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply] at hh
    rw [Subsingleton.elim i 0]
    exact hh
  apply hbad
  refine ⟨fun _ => P,fun _ => he,?_⟩
  have hh (F : ℚ[X]) [NumberField F.SplittingField] (heq : F = f) :
      ∃ b : Fin 1 → Fin n → F.SplittingField,
        DistinctRoots (k := fun _ : Fin 1 => n) (fun _ => P) b ∧
        rootAction (k := fun _ : Fin 1 => n) b = ⊤ := by
    subst F
    exact ⟨a,hr,ha⟩
  exact hh ((∏ _i : Fin 1, P).map (algebraMap ℤ ℚ)) (by simpa using he)
end Matrices
namespace Matrices
open NumberField Module Polynomial Finset
set_option maxHeartbeats 1100000 in
theorem exceptional_index {K : Type*} [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (h : IsIntegral ℤ pb.gen) :
    ∃ z : ℤ, Algebra.discr ℚ pb.basis = (z:ℚ)^2 * (discr K:ℚ) := by
  classical
  let e := (integralBasis K).indexEquiv pb.basis
  let b := (integralBasis K).reindex e
  have hint : IsIntegral ℤ (b.toMatrix pb.basis).det := by
    apply IsIntegral.det
    intro i j
    rw [Basis.toMatrix_apply, pb.basis_eq_pow]
    let a : 𝓞 K := ⟨_,h.pow j.val⟩
    change IsIntegral ℤ (b.repr (algebraMap (𝓞 K) K a) i)
    simp only [b,Basis.repr_reindex_apply, integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨z,?_⟩
  rw [← b.toMatrix_map_vecMul pb.basis, Algebra.discr_of_matrix_vecMul, ← hz, coe_discr]
  unfold b
  rw [Basis.coe_reindex, Algebra.discr_reindex]
  rfl
set_option maxHeartbeats 1100000 in
theorem exceptional_resultant_norm (f : ℚ[X]) [h : Fact (Irreducible f)]
    (hm : f.Monic) (G : ℚ[X]) (k : ℕ) (hg : G.natDegree ≤ k) :
    resultant f G f.natDegree k = Algebra.norm ℚ (aeval (AdjoinRoot.root f) G) := by
  classical
  let J := AdjoinRoot f →ₐ[ℚ] ℂ
  let x (σ : J) := σ (AdjoinRoot.root f)
  let ψ := algebraMap ℚ ℂ
  have hc : Fintype.card J = f.natDegree := by
    rw [AlgHom.card, exceptional_root_degree]
  have hi : Function.Injective x := fun _ _ he => AdjoinRoot.algHom_ext he
  have hh := exceptional_distinct_product x hi _ (hm.map ψ)
    ((hm.natDegree_map ψ).trans hc.symm) fun i => by
      rw [IsRoot, eval_map_algebraMap]
      exact AdjoinRoot.aeval_algHom_eq_zero f i
  let s := univ.val.map x
  have he : f.map ψ = (s.map (fun x => X-C x)).prod := by
    rw [Multiset.map_map]; exact hh
  have hs : s.card = f.natDegree := by simp [s,hc]
  apply ψ.injective
  rw [← resultant_map_map, he, ← hs,
    exceptional_multiset_resultant s _ k (natDegree_map_le.trans hg),
    Algebra.norm_eq_prod_embeddings]
  simp only [s,Multiset.map_map,Function.comp_def,ψ,eval_map_algebraMap,x,
    aeval_algHom_apply,Finset.prod]
  rfl
end Matrices
namespace Matrices
open NumberField Module Polynomial
set_option maxHeartbeats 1100000 in
theorem exceptional_square_class {n : ℕ} (_hn : 0 < n) (g : ℤ[X]) (hm : g.Monic)
    (hd : g.natDegree = n) (a : ℤ)
    (f : ℚ[X]) [h : Fact (Irreducible f)] (he : (g+C a).map (algebraMap ℤ ℚ) = f) :
    ∃ z : ℤ, (exceptionalCritical n g).eval a =
      (-1)^(n*(n-1)/2) * discr (AdjoinRoot f) * z^2 := by
  have hc : (C a).natDegree < g.natDegree := by rw [natDegree_C, hd]; omega
  have hm' : (g + C a).Monic := hm.add_of_left (degree_lt_degree hc)
  have hd' : (g + C a).natDegree = n := (natDegree_add_eq_left_of_natDegree_lt hc).trans hd
  have hf : f.natDegree = n := by rw [← he, hm'.natDegree_map, hd']
  have hf' : f.Monic := he ▸ hm'.map _
  have hx : IsIntegral ℤ (AdjoinRoot.powerBasis h.out.ne_zero).gen := by
    refine ⟨g+C a,hm',?_⟩
    change aeval (AdjoinRoot.root f) (g+C a) = 0
    rw [AdjoinRoot.aeval_eq_of_algebra, he, AdjoinRoot.mk_self]
  obtain ⟨z,hz⟩ := exceptional_index _ hx
  refine ⟨z, Int.cast_injective (α := ℚ) ?_⟩
  have hnorm := exceptional_resultant_norm f hf' (derivative f) (n-1)
    ((natDegree_derivative_le f).trans_eq (by rw [hf]))
  erw [Algebra.discr_powerBasis_eq_norm ℚ (AdjoinRoot.powerBasis h.out.ne_zero), AdjoinRoot.minpoly_powerBasis_gen_of_monic hf',
    AdjoinRoot.powerBasis_gen, ← hnorm, exceptional_root_degree f, hf] at hz
  have hev : ((eval a (exceptionalCritical n g):ℤ):ℚ) = resultant f (derivative f) n (n-1) := by
    rw [exceptionalCritical_eval, resultant_comm, mul_comm (n-1) n, (Nat.even_mul_pred_self n).neg_one_pow,
      one_mul]
    change algebraMap ℤ ℚ _ = _
    rw [← resultant_map_map, he]
    have hder : derivative f = (derivative g).map (algebraMap ℤ ℚ) := by
      rw [← he,derivative_map,derivative_add, derivative_C, add_zero]
    rw [hder]
  rw [hev]
  push_cast
  let c := (-1:ℚ)^(n*(n-1)/2)
  have hs : c^2 = 1 := by unfold c; rw [pow_right_comm, neg_sq, one_pow, one_pow]
  calc
    _ = c * (c * resultant f (derivative f) n (n-1)) := by rw [← mul_assoc, ← sq, hs, one_mul]
    _ = _ := by rw [show c * resultant f (derivative f) n (n-1) = _ from hz]; unfold c; ring
end Matrices
namespace Matrices
open NumberField Module Finset
set_option maxHeartbeats 1100000 in
def exceptionalWildBound (n : ℕ) :=
  ∏ p ∈ Icc 1 n, p ^ (n * (1+n.factorial.factorization p))
set_option maxHeartbeats 1100000 in
def exceptionalPrimes (n D : ℕ) :=
  D.primeFactors.filter (fun p => n < p)
set_option maxHeartbeats 1100000 in
theorem mem_exceptionalPrimes {p n D : ℕ} (hD : D ≠ 0) :
    p ∈ exceptionalPrimes n D ↔ p.Prime ∧ p ∣ D ∧ n < p := by
  simp [exceptionalPrimes, Nat.mem_primeFactors, hD, and_assoc]
set_option maxHeartbeats 1100000 in
theorem exceptional_wild {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hd : finrank ℚ K = n) :
    ∃ b ∈ Icc 1 (exceptionalWildBound n), (discr K).natAbs =
      b * ∏ p ∈ exceptionalPrimes n (discr K).natAbs, p ^ (discr K).natAbs.factorization p := by
  let D := (discr K).natAbs
  have hn : D ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero K)
  let s := D.primeFactors.filter (fun p => ¬n < p)
  have hs : s ⊆ Icc 1 n := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp h).1.pos,le_of_not_gt h'⟩
  refine ⟨∏ p ∈ s, p^D.factorization p, mem_Icc.mpr ⟨?_,?_⟩,?_⟩
  · exact one_le_prod fun p hp => one_le_pow₀ (mem_Icc.mp (hs hp)).1
  · unfold exceptionalWildBound
    refine le_trans (b := ∏ p ∈ s, p^(n*(1+n.factorial.factorization p))) ?_
      (prod_le_prod_of_subset_of_one_le hs (fun _ _ => Nat.zero_le _)
        fun p hp _ => one_le_pow₀ (mem_Icc.mp hp).1)
    refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp =>
      Nat.pow_le_pow_right (mem_Icc.mp (hs hp)).1 ?_
    have hw := exceptional_discr_wild (K := K) (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
    rwa [hd] at hw
  · rw [mul_comm]
    exact (Nat.prod_primeFactors_pow_factorization hn).trans
      (prod_filter_mul_prod_filter_not (s := D.primeFactors) (fun p => n < p)
        (fun p => p^D.factorization p)).symm
set_option maxHeartbeats 1100000 in
theorem exceptional_prime_product_dvd {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime)
    {z : ℤ} (hz : ∀ p ∈ S, (p:ℤ) ∣ z) : ((∏ p ∈ S,p : ℕ):ℤ) ∣ z := by
  by_cases he : z = 0
  · simp [he]
  have sub : S ⊆ z.natAbs.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨hs p hp, Int.natCast_dvd.mp (hz p hp),
      Int.natAbs_ne_zero.mpr he⟩
  exact Int.natCast_dvd.mpr ((prod_dvd_prod_of_subset _ _ (fun x => x) sub).trans
    (Nat.prod_primeFactors_dvd z.natAbs))
end Matrices
namespace Matrices
open NumberField Module Polynomial MulAction Finset
set_option maxHeartbeats 1100000 in
def exceptionalRadical (n D : ℕ) := ∏ p ∈ exceptionalPrimes n D, p
set_option maxHeartbeats 1100000 in
structure ExceptionalProfile (n : ℕ) (g : ℤ[X]) (a : ℤ) (D : ℕ) : Prop where
  positive : 0 < D
  tame : ∀ p ∈ exceptionalPrimes n D, D.factorization p ∈ Icc 2 (n-1)
  wild : ∃ b ∈ Icc 1 (exceptionalWildBound n), D =
    b * ∏ p ∈ exceptionalPrimes n D, p ^ D.factorization p
  root : (exceptionalRadical n D:ℤ) ∣ (exceptionalCritical n g).eval a
  obstruction : (exceptionalRadical n D:ℤ) ∣ sieveResultant (exceptionalCritical n g)
  square : ∃ d : ℤ, d.natAbs = D ∧ ∃ z : ℤ, d * (exceptionalCritical n g).eval a = z^2
set_option maxHeartbeats 1100000 in
theorem exceptional_profile {n : ℕ} (hn : 2 ≤ n) (g : ℤ[X]) (hm : g.Monic)
    (hd : g.natDegree = n) (a : ℤ)
    (f : ℚ[X]) [h : Fact (Irreducible f)] (he : (g+C a).map (algebraMap ℤ ℚ) = f)
    (hprim : IsPreprimitive (exceptionalAction (AdjoinRoot f) f.SplittingField).range
      (AdjoinRoot f →ₐ[ℚ] f.SplittingField))
    (hbad : ¬FullSymmetric n f) :
    ExceptionalProfile n g a (discr (AdjoinRoot f)).natAbs := by
  have hc : (C a).natDegree < g.natDegree := by rw [natDegree_C, hd]; omega
  have hm' : (g + C a).Monic := hm.add_of_left (degree_lt_degree hc)
  have hd' : (g + C a).natDegree = n := (natDegree_add_eq_left_of_natDegree_lt hc).trans hd
  have hf : f.natDegree = n := by rw [← he, hm'.natDegree_map, hd']
  have hproper := exceptional_proper f hf _ he hbad
  let D := (discr (AdjoinRoot f)).natAbs
  have hnz : D ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero _)
  have hp (p : ℕ) (h : p ∈ exceptionalPrimes n D) :=
    (mem_exceptionalPrimes hnz).mp h
  have hq (p : ℕ) (h : p ∈ exceptionalPrimes n D) :=
    exceptional_prime_dvd_Q hn (hp p h).1 (hp p h).2.2 g hm hd a f he hprim hproper (hp p h).2.1
  refine ⟨Nat.pos_of_ne_zero hnz,?_,exceptional_wild ((exceptional_root_degree f).trans hf),
    exceptional_prime_product_dvd (fun p h => (hp p h).1) (fun p h => (hq p h).1),
    exceptional_prime_product_dvd (fun p h => (hp p h).1) (fun p h => (hq p h).2),?_⟩
  · intro p h
    obtain ⟨hl,hu⟩ := exceptional_root_tame f hprim hproper (hp p h).1
      (hf.trans_lt (hp p h).2.2) (hp p h).2.1
    exact mem_Icc.mpr ⟨hl,by omega⟩
  · obtain ⟨z,hz⟩ := exceptional_square_class (by omega) g hm hd a f he
    let d := (-1:ℤ)^(n*(n-1)/2) * discr (AdjoinRoot f)
    refine ⟨d,by simp [d, Int.natAbs_mul, Int.natAbs_pow],d*z,?_⟩
    rw [hz]
    unfold d
    ring
end Matrices
end
section -- ExceptionalPowerSums
namespace Matrices
open MvPolynomial Finset
set_option maxHeartbeats 1100000 in
theorem exceptional_power_sums {r : ℕ} {K : Type*} [Field K]
    (w s : Fin r → K) (hw : ∀ i, w i ≠ 0)
    (hc : ∀ i : Fin r, ((i.val+1:ℕ):K) ≠ 0)
    (S : Finset (Fin r → K)) (hi : ∀ x ∈ S, Function.Injective x)
    (hs : ∀ x ∈ S, ∀ i : Fin r, ∑ j, w j * x j ^ (i.val+1) = s i) :
    S.card ≤ (r*r+1)^r := by
  let f (i : Fin r) : MvPolynomial (Fin r) K :=
    (∑ j, C (w j) * X j ^ (i.val+1)) + C (-s i)
  have hd (i : Fin r) : (f i).totalDegree ≤ r := by
    refine (totalDegree_add _ _).trans (max_le (totalDegree_finsetSum_le fun j _ => ?_)
      (by simp))
    exact (totalDegree_mul _ _).trans (by simp)
  have he (x : Fin r → K) (hx : x ∈ S) (i : Fin r) : eval x (f i) = 0 := by
    simp [f, hs x hx i]
  have hJ (x : Fin r → K) (hx : x ∈ S) :
      (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0 := by
    let a (i : Fin r) : K := (i.val+1:ℕ)
    have hm : (Matrix.of fun i j => eval x (pderiv j (f i))) =
        Matrix.diagonal a * (Matrix.vandermonde x).transpose * Matrix.diagonal w := by
      ext i j
      simp only [Matrix.of_apply, f, map_add, pderiv_C, add_zero, map_sum,
        pderiv_C_mul, pderiv_pow, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.transpose_apply, Matrix.vandermonde_apply]
      rw [sum_eq_single_of_mem j (mem_univ _) (by
        intro k _ hkj
        simp [pderiv_X_of_ne hkj])]
      simp [a]
      ring
    rw [hm, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_diagonal, Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => hc i)
      (Matrix.det_vandermonde_ne_zero_iff.mpr (hi x hx)))
      (prod_ne_zero_iff.mpr fun i _ => hw i)
  simpa using exceptional_regular_bound f hd S he hJ
end Matrices
end
section -- ExceptionalCompletion
namespace Matrices
open Finset
variable {ι K : Type*} [Fintype ι] [Field K] {p : ℕ} [CharP K p] {l r : ℕ}
set_option maxHeartbeats 1100000 in
private theorem exceptional_repeated_power (q : ι → Fin r) (y : Fin r → K) (j : ℕ) :
    ∑ i, y (q i)^j = ∑ t, ((univ.filter fun i => q i = t).card:K) * y t ^ j := by
  rw [← sum_fiberwise univ q]
  refine sum_congr rfl fun t _ => ?_
  have he (i : ι) (hi : i ∈ univ.filter (fun i => q i = t)) :
      y (q i)^j = y t^j := by rw [(mem_filter.mp hi).2]
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
set_option maxHeartbeats 1100000 in
theorem exceptional_labeled_completions (hp : Fintype.card ι < p)
    (q : ι → Fin r) (hq : Function.Surjective q) (S : Finset (ι → K))
    (hS : ∀ x ∈ S, ∃ y : Fin r → K, Function.Injective y ∧ x = y ∘ q)
    (hc : ∀ x ∈ S, ∀ y ∈ S, ∀ j ≤ r,
      (exceptionalRootProduct x).coeff (Fintype.card ι-j) =
      (exceptionalRootProduct y).coeff (Fintype.card ι-j)) :
    S.card ≤ (r*r+1)^r := by
  classical
  rcases S.eq_empty_or_nonempty with h|⟨a,ha⟩
  · simp [h]
  choose y hy he using fun x : ↥S => hS x x.property
  have hi : Function.Injective y := by
    intro x z hh
    exact Subtype.ext ((he x).trans ((congrArg (fun t => t ∘ q) hh).trans (he z).symm))
  let w (t : Fin r) := ((univ.filter fun i => q i = t).card:K)
  let u (j : Fin r) := ∑ i, a i ^ (j.val+1)
  have hw (t : Fin r) : w t ≠ 0 := by
    obtain ⟨i,hi⟩ := hq t
    unfold w
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
      ((card_le_univ _).trans_lt hp)
  have hr : r ≤ Fintype.card ι := by simpa using Fintype.card_le_of_surjective q hq
  have hn (i : Fin r) : ((i.val+1:ℕ):K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [← Fintype.card_coe, ← card_univ, ← card_image_of_injective _ hi]
  apply exceptional_power_sums w u hw hn
  · intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact hy x
  · intro z hz j
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    have hh := exceptional_power_prefix x.val a r hr (hc x x.property a ha)
      (j.val+1) (by omega) j.isLt
    rw [he x, Function.comp_def, exceptional_repeated_power] at hh
    exact hh
set_option maxHeartbeats 1100000 in
def exceptionalCompletionBound (n : ℕ) : ℕ :=
  ∑ r ∈ range (n+1), r^n * (r*r+1)^r
set_option maxHeartbeats 1100000 in
theorem exceptional_completions (hp : Fintype.card ι < p)
    (S : Finset (ι → K)) (hS : ∀ x ∈ S, Nat.card (Set.range x) ≤ l)
    (hc : ∀ x ∈ S, ∀ y ∈ S, ∀ j ≤ l,
      (exceptionalRootProduct x).coeff (Fintype.card ι-j) =
      (exceptionalRootProduct y).coeff (Fintype.card ι-j)) :
    S.card ≤ exceptionalCompletionBound (Fintype.card ι) := by
  classical
  let T (r : ℕ) (q : ι → Fin r) := S.filter fun x =>
    r ≤ l ∧ Function.Surjective q ∧ ∃ y : Fin r → K, Function.Injective y ∧ x = y ∘ q
  have ht (r : ℕ) (q : ι → Fin r) : (T r q).card ≤ (r*r+1)^r := by
    rcases (T r q).eq_empty_or_nonempty with h|⟨a,ha⟩
    · simp [h]
    obtain ⟨_,hr,hq,_⟩ := mem_filter.mp ha
    exact exceptional_labeled_completions hp q hq _
      (fun _ hx => (mem_filter.mp hx).2.2.2)
      (fun x hx y hy j hj => hc x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 j (hj.trans hr))
  have hs : S ⊆ (range (Fintype.card ι + 1)).biUnion fun r => univ.biUnion (T r) := by
    intro x hx
    let inst : Fintype (Set.range x) := Set.fintypeRange x
    let e := Fintype.equivFin (Set.range x)
    let q := e ∘ Set.rangeFactorization x
    refine mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (Fintype.card_range_le x)),
      mem_biUnion.mpr ⟨q,mem_univ _,mem_filter.mpr ⟨hx,?_,?_,?_⟩⟩⟩
    · simpa only [Nat.card_eq_fintype_card] using hS x hx
    · exact e.surjective.comp Set.rangeFactorization_surjective
    · exact ⟨fun i => (e.symm i).val, Subtype.val_injective.comp e.symm.injective,
        funext fun i => by simp [q]⟩
  refine (card_le_card hs).trans ((card_biUnion_le).trans (sum_le_sum fun r _ =>
    card_biUnion_le.trans ?_))
  simpa using (sum_le_sum (s := univ) (fun q _ => ht r q))
end Matrices
end
section -- ExceptionalLocal
namespace Matrices
open NumberField Polynomial Finset
set_option maxHeartbeats 1100000 in
theorem exceptional_local {n p k : ℕ} [Fact p.Prime] (hl : n < p) (S : Finset ℤ[X])
    (hS : ∀ P ∈ S, P.Monic ∧ P.natDegree = n ∧
      ∃ f : ℚ[X], ∃ _h : Fact (Irreducible f), P.map (algebraMap ℤ ℚ) = f ∧
        k ≤ (discr (AdjoinRoot f)).natAbs.factorization p)
    (hc : ∀ P ∈ S, ∀ Q ∈ S, ∀ j ≤ n-k, P.coeff (n-j) = Q.coeff (n-j))
    (i : ℕ) :
    (S.image fun P => (P.coeff i : ZMod p)).card ≤ exceptionalCompletionBound n := by
  classical
  let F := AlgebraicClosure (ZMod p)
  have hh (P : ↥S) : ∃ x : Fin n → F, P.val.map (Int.castRingHom F) = exceptionalRootProduct x ∧
      Nat.card (Set.range x) ≤ n-k := by
    obtain ⟨hm,hd,f,h,he,hk⟩ := hS P P.property
    obtain ⟨x,hx,hb⟩ := exceptional_modular hl _ hm hd f he
    exact ⟨x,hx,hb.trans (Nat.sub_le_sub_left hk n)⟩
  choose v hv hb using hh
  let R := univ.image v
  have hr : R.card ≤ exceptionalCompletionBound n := by
    have hu : Fintype.card (Fin n) < p := by simpa
    conv_rhs => rw [← Fintype.card_fin n]
    apply exceptional_completions (l := n-k) hu R
    · intro x hx
      obtain ⟨P,_,rfl⟩ := mem_image.mp hx
      exact hb P
    · intro x hx y hy j hj
      obtain ⟨P,_,rfl⟩ := mem_image.mp hx
      obtain ⟨Q,_,rfl⟩ := mem_image.mp hy
      rw [← hv, ← hv, coeff_map, coeff_map, Fintype.card_fin, hc P P.property Q Q.property j hj]
  rw [← card_image_of_injective _ (algebraMap (ZMod p) F).injective]
  refine (card_le_card (t := R.image fun x => (exceptionalRootProduct x).coeff i) ?_).trans
    (card_image_le.trans hr)
  intro x hx
  obtain ⟨_,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨v ⟨P,hP⟩,mem_image_of_mem _ (mem_univ _),?_⟩
  rw [← hv, coeff_map, map_intCast]
  rfl
end Matrices
end
section -- ExceptionalFibreCount
namespace Matrices
open Finset Polynomial Real
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalLength (R : ℝ) (c : ℕ) : ℕ :=
  ⌊(2*R)/c⌋₊ + 2
set_option maxHeartbeats 1100000 in
theorem exceptional_progression {c : ℕ} (hc : 0 < c) {R : ℝ} (S : Finset ℤ)
    (hR : ∀ a ∈ S, |(a:ℝ)| ≤ R)
    (h : ∀ a ∈ S, ∀ b ∈ S, (a : ZMod c) = (b : ZMod c)) :
    ∃ (a : ℤ) (U : Finset ℕ), S.card = U.card ∧
      U ⊆ range (exceptionalLength R c) ∧ ∀ k ∈ U, a + c*k ∈ S := by
  classical
  rcases S.eq_empty_or_nonempty with hS|hS
  · exact ⟨0,∅,by simp [hS]⟩
  let a := S.min' hS
  have ha : a ∈ S := min'_mem S hS
  have hdiv (b : ↥S) : ∃ k : ℕ, b.val = a + c*k := by
    obtain ⟨z,hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (h a ha b b.property)
    have hz' : 0 ≤ z := nonneg_of_mul_nonneg_right
      (hz ▸ sub_nonneg.mpr (min'_le S b b.property)) (by exact_mod_cast hc : 0 < (c:ℤ))
    exact ⟨z.toNat,by rw [Int.toNat_of_nonneg hz', ← hz, add_sub_cancel]⟩
  choose v hv using hdiv
  have hi : Function.Injective v := by
    intro b d he
    apply Subtype.ext
    rw [hv b,hv d,he]
  refine ⟨a,univ.image v,by rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe],?_,?_⟩
  · intro j hj
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    have hh : (v b:ℝ) ≤ (2*R)/c := by
      rw [le_div_iff₀ (by positivity)]
      have he := congrArg (Int.cast (R := ℝ)) (hv b)
      push_cast at he
      nlinarith [(abs_le.mp (hR b b.property)).2,(abs_le.mp (hR a ha)).1]
    have hle := Nat.le_floor hh
    rw [mem_range, exceptionalLength]
    omega
  · intro j hj
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    rw [← hv]
    exact b.property
set_option maxHeartbeats 1100000 in
theorem exceptional_progression_count {c : ℕ} (hc : 0 < c) {R : ℝ} (S : Finset ℤ)
    (hR : ∀ a ∈ S, |(a:ℝ)| ≤ R)
    (h : ∀ a ∈ S, ∀ b ∈ S, (a : ZMod c) = (b : ZMod c)) :
    S.card ≤ exceptionalLength R c := by
  obtain ⟨_,U,he,hu,_⟩ := exceptional_progression hc S hR h
  exact he.trans_le ((card_le_card hu).trans_eq (card_range _))
end Matrices
namespace Matrices
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1100000 in
def exceptionalModulus (m : ℕ) (s : Finset ℕ) (e : ℕ → ℕ) (j : ℕ) : ℝ :=
  ∏ k ∈ s, if m+2 ≤ j+e k then (k:ℝ) else 1
set_option maxHeartbeats 1100000 in
theorem exceptional_savings {m : ℕ} (hm : 0 < m) {T : ℝ} (ht : 1 ≤ T)
    (s : Finset ℕ) (e : ℕ → ℕ) (he : ∀ p ∈ s, e p ∈ Icc 2 m)
    (hq : ∀ p ∈ s, 1 ≤ (p:ℝ)) (hc : ∏ p ∈ s,(p:ℝ) ≤ T^m) :
    (∏ k ∈ s, (k:ℝ)^e k) ≤ (∏ j ∈ Icc 2 m, min (T^j) (exceptionalModulus m s e j))^2 := by
  have ht0 := zero_le_one.trans ht
  have hn j : 1 ≤ exceptionalModulus m s e j := by
    apply one_le_prod
    intro k hk
    split
    · exact hq _ hk
    · exact le_rfl
  have hm' j : exceptionalModulus m s e j ≤ T^m := by
    refine le_trans (b := ∏ k ∈ s,(k:ℝ)) ?_ hc
    apply prod_le_prod
    · intro k hk
      split
      · exact zero_le_one.trans (hq k hk)
      · exact zero_le_one
    · intro k hk
      split
      · exact le_rfl
      · exact hq _ hk
  have hstep j (hj : j ∈ Icc 2 m) : exceptionalModulus m s e j ^ j ≤
      min (T^j) (exceptionalModulus m s e j)^m := by
    rcases le_total (T^j) (exceptionalModulus m s e j) with h|h
    · rw [min_eq_left h,← pow_mul,Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ (zero_le_one.trans (hn j)) (hm' j) _
    · rw [min_eq_right h]
      exact pow_le_pow_right₀ (hn _) (mem_Icc.mp hj).2
  apply le_of_pow_le_pow_left₀ hm.ne' (sq_nonneg _)
  rw [← pow_mul,Nat.mul_comm 2 m,pow_mul,← prod_pow,← prod_pow]
  refine le_trans (b := (∏ j ∈ Icc 2 m, exceptionalModulus m s e j ^ j)^2) ?_
    (pow_le_pow_left₀ (prod_nonneg fun j _ => pow_nonneg (zero_le_one.trans (hn j)) _)
      (prod_le_prod (fun j _ => pow_nonneg (zero_le_one.trans (hn j)) _) hstep) _)
  simp only [exceptionalModulus,← prod_pow,← pow_mul]
  rw [prod_comm (s := Icc 2 m) (t := s)]
  apply prod_le_prod (fun k hk => pow_nonneg (zero_le_one.trans (hq k hk)) _)
  intro k hk
  refine (pow_le_pow_right₀ (hq k hk) (ramification_weight (he k hk))).trans_eq ?_
  rw [← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro j hj
  by_cases hj' : m+2 ≤ j+e k
  · rw [if_pos hj',if_pos hj',Nat.mul_comm]
  · rw [if_neg hj',if_neg hj',pow_zero,one_pow]
set_option maxHeartbeats 1100000 in
def exceptionalPrefixPrimes (n D j : ℕ) :=
  (exceptionalPrimes n D).filter (fun p => n+1 ≤ j + D.factorization p)
set_option maxHeartbeats 1100000 in
def exceptionalPrefixRadical (n D j : ℕ) :=
  ∏ p ∈ exceptionalPrefixPrimes n D j,p
set_option maxHeartbeats 1100000 in
theorem exceptional_profile_savings {n D : ℕ} (hn : 2 ≤ n) {g : ℤ[X]} {a : ℤ}
    (h : ExceptionalProfile n g a D) {T : ℝ} (ht : 1 ≤ T)
    (hc : (exceptionalRadical n D:ℝ) ≤ T^(n-1)) :
    (D:ℝ) ≤ (exceptionalWildBound n:ℝ) *
      (∏ j ∈ Icc 2 (n-1), min (T^j) (exceptionalPrefixRadical n D j:ℝ))^2 := by
  obtain ⟨b,hb,hb'⟩ := h.wild
  have hh (p : ℕ) (hp : p ∈ exceptionalPrimes n D) : 1 ≤ (p:ℝ) :=
    by exact_mod_cast ((mem_exceptionalPrimes h.positive.ne').mp hp).1.pos
  have hrad : (∏ p ∈ exceptionalPrimes n D, (p:ℝ)) ≤ T^(n-1) := by
    simpa only [exceptionalRadical,Nat.cast_prod] using hc
  have he (j : ℕ) : exceptionalModulus (n-1) (exceptionalPrimes n D) D.factorization j =
      (exceptionalPrefixRadical n D j:ℝ) := by
    unfold exceptionalPrefixRadical exceptionalPrefixPrimes exceptionalModulus
    rw [Nat.cast_prod,prod_filter,show n-1+2=n+1 by omega]
  have hs := exceptional_savings (by omega : 0 < n-1) ht _ _ h.tame hh hrad
  simp only [he] at hs
  have hv := congrArg (Nat.cast (R := ℝ)) hb'
  simp only [Nat.cast_mul,Nat.cast_prod,Nat.cast_pow] at hv
  rw [hv]
  exact mul_le_mul (by exact_mod_cast (mem_Icc.mp hb).2) hs
    (prod_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)
end
end Matrices
namespace Matrices
open Finset NumberField Polynomial
set_option maxHeartbeats 1100000 in
theorem exceptional_crt {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    {A : Type*} (S : Finset A) (u : A → ℤ) (L : ℕ)
    (h : ∀ p ∈ s, (S.image (fun a => (u a : ZMod p))).card ≤ L) :
    (S.image (fun a => (u a : ZMod (∏ p ∈ s, p)))).card ≤ L^s.card := by
  classical
  let c := ∏ p ∈ s, p
  let V := S.image (fun a => (u a : ZMod c))
  let U (p : ↥s) := S.image (fun a => (u a : ZMod p.val))
  choose v hv he using fun x : ↥V => mem_image.mp x.property
  let w (x : ↥V) (p : ↥s) : ↥(U p) := ⟨(u (v x) : ZMod p.val),mem_image_of_mem _ (hv x)⟩
  have hw : Function.Injective w := by
    intro x y heq
    apply Subtype.ext
    rw [← he, ← he]
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    apply exceptional_prime_product_dvd hs
    intro p hp
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
      (congrArg Subtype.val (congrFun heq ⟨p,hp⟩))
  have hh := Fintype.card_le_of_injective w hw
  rw [Fintype.card_pi, Fintype.card_coe] at hh
  refine hh.trans (le_trans (b := ∏ _p : ↥s, L) ?_ (by simp))
  refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p _ => ?_
  rw [Fintype.card_coe]
  exact h p p.property
set_option maxHeartbeats 1100000 in
theorem exceptional_root_residues {n : ℕ} (hn : 0 < n) (g : ℤ[X]) (hm : g.Monic)
    (hd : g.natDegree = n) (D : ℕ) (S : Finset ℤ)
    (h : ∀ a ∈ S, ExceptionalProfile n g a D) :
    (S.image (fun a : ℤ => (a : ZMod (exceptionalRadical n D)))).card ≤
      (n-1)^(exceptionalPrimes n D).card := by
  classical
  have hp p (h : p ∈ exceptionalPrimes n D) :=
    (Nat.mem_primeFactors.mp (mem_filter.mp h).1).1
  apply exceptional_crt hp S id
  intro p hmem
  let : Fact p.Prime := ⟨hp p hmem⟩
  let ψ := Int.castRingHom (ZMod p)
  let P := exceptionalCritical n g
  have hP : P.map ψ ≠ 0 := by
    have hl : (n : ZMod p) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff (ZMod p) p]
      exact Nat.not_dvd_of_pos_of_lt hn (mem_filter.mp hmem).2
    intro he
    have hc := congrArg (fun Q => coeff Q P.natDegree) he
    change (P.map ψ).coeff P.natDegree = (0 : (ZMod p)[X]).coeff P.natDegree at hc
    rw [coeff_map, ← leadingCoeff, coeff_zero, (exceptionalCritical_int hn g hm hd).2,
      map_pow, map_natCast] at hc
    exact pow_ne_zero _ hl hc
  refine (card_le_card (t := (P.map ψ).roots.toFinset) ?_).trans
    ((Multiset.toFinset_card_le _).trans ((P.map ψ).card_roots'.trans
      (natDegree_map_le.trans_eq (exceptionalCritical_int hn g hm hd).1)))
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  rw [Multiset.mem_toFinset,mem_roots hP,IsRoot]
  change eval (ψ a) (P.map ψ) = 0
  rw [eval_map_apply]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  exact dvd_trans (Int.natCast_dvd_natCast.mpr
    (dvd_prod_of_mem (fun p => p) hmem)) (h a ha).root
end Matrices
namespace Matrices
open NumberField Finset Polynomial
set_option maxHeartbeats 1100000 in
theorem exceptional_fibres {α β : Type*} [DecidableEq β] (S : Finset α)
    (u : α → β) {L : ℝ} (h : ∀ b ∈ S.image u,
      ((S.filter (fun a => u a = b)).card:ℝ) ≤ L) :
    (S.card:ℝ) ≤ (S.image u).card * L := by
  classical
  have he := sum_fiberwise_of_maps_to (s := S) (t := S.image u)
    (g := u) (fun _ ha => mem_image_of_mem u ha) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [← he]
  exact (sum_le_sum h).trans_eq (by simp)
set_option maxHeartbeats 1100000 in
theorem exceptional_choices {c : ℕ} (hc : 0 < c) {R : ℝ} (S : Finset ℤ)
    (hR : ∀ a ∈ S, |(a:ℝ)| ≤ R) :
    (S.card:ℝ) ≤ (S.image (fun a : ℤ => (a:ZMod c))).card * (exceptionalLength R c:ℝ) := by
  refine exceptional_fibres S (fun a : ℤ => (a:ZMod c)) fun b _ => ?_
  apply Nat.cast_le.mpr
  exact exceptional_progression_count hc (R := R) (S.filter fun a => (a:ZMod c) = b) (fun a ha => hR a (mem_filter.mp ha).1)
    (fun a ha u hu => (mem_filter.mp ha).2.trans (mem_filter.mp hu).2.symm)
set_option maxHeartbeats 1100000 in
def ExceptionalDisc (n D : ℕ) (P : ℤ[X]) : Prop :=
  P.Monic ∧ P.natDegree = n ∧
    ∃ f : ℚ[X], ∃ _h : Fact (Irreducible f), P.map (algebraMap ℤ ℚ) = f ∧
      (discr (AdjoinRoot f)).natAbs = D
set_option maxHeartbeats 1100000 in
theorem exceptional_prefix_choices {n D j : ℕ} (hj : 0 < j)
    (S : Finset ℤ[X]) (h : ∀ P ∈ S, ExceptionalDisc n D P)
    (hc : ∀ P ∈ S, ∀ Q ∈ S, ∀ i < j, P.coeff (n-i) = Q.coeff (n-i))
    {R : ℝ} (hR : ∀ P ∈ S, |(P.coeff (n-j):ℝ)| ≤ R) :
    ((S.image fun P => P.coeff (n-j)).card:ℝ) ≤
      ((exceptionalCompletionBound n:ℝ) ^ (exceptionalPrefixPrimes n D j).card) *
      (exceptionalLength R (exceptionalPrefixRadical n D j):ℝ) := by
  classical
  let s := exceptionalPrefixPrimes n D j
  have hp p (h : p ∈ s) :=
    (Nat.mem_primeFactors.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have hpos : 0 < exceptionalPrefixRadical n D j := prod_pos fun p hv => (hp p hv).pos
  refine (exceptional_choices hpos _ ?_).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  · intro a ha
    obtain ⟨P,hP,rfl⟩ := mem_image.mp ha
    exact hR _ hP
  rw [image_image]
  have hw p (h : p ∈ s) := (mem_filter.mp (mem_filter.mp h).1).2
  have hh := exceptional_crt hp S (fun P => P.coeff (n-j)) (exceptionalCompletionBound n)
  rw [← Nat.cast_pow, Nat.cast_le]
  refine hh fun p hv => ?_
  let : Fact p.Prime := ⟨hp p hv⟩
  apply exceptional_local (k := D.factorization p) (hw p hv)
  · intro P hP
    obtain ⟨hm,hd,f,hf,he,hu⟩ := h P hP
    exact ⟨hm,hd,f,hf,he,by rw [hu]⟩
  · intro P hP Q hQ i hi
    have := (mem_filter.mp hv).2
    exact hc P hP Q hQ i (by omega)
end Matrices
namespace Matrices
open Finset Polynomial
set_option maxHeartbeats 1100000 in
theorem exceptional_prefix_count {n : ℕ} (S : Finset ℤ[X]) (B : ℕ → ℝ)
    (hB : ∀ i, 0 ≤ B i) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, 2 ≤ i → i < n → ∀ A ⊆ S,
      (∀ P ∈ A, ∀ Q ∈ A, ∀ k < i, P.coeff (n-k) = Q.coeff (n-k)) →
      ((A.image (fun P => P.coeff (n-i))).card:ℝ) ≤ B i)
    (he : ∀ A ⊆ S, (∀ P ∈ A, ∀ Q ∈ A, ∀ k < n,
      P.coeff (n-k) = Q.coeff (n-k)) → (A.card:ℝ) ≤ L)
    (j : ℕ) (hj : 2 ≤ j) (hu : j ≤ n)
    (A : Finset ℤ[X]) (ha : A ⊆ S)
    (hc : ∀ P ∈ A, ∀ Q ∈ A, ∀ k < j, P.coeff (n-k) = Q.coeff (n-k)) :
    (A.card:ℝ) ≤ (∏ i ∈ Icc j (n-1), B i)*L := by
  classical
  by_cases hh : j = n
  · subst j
    rw [Icc_eq_empty_of_lt (by omega : n-1 < n), prod_empty, one_mul]
    exact he A ha hc
  have hjn : j < n := by omega
  have hI : Icc j (n-1) = insert j (Icc (j+1) (n-1)) := by
    ext x; simp only [mem_Icc,mem_insert]; omega
  rw [hI, prod_insert (by simp),mul_assoc]
  refine (exceptional_fibres A (fun P => P.coeff (n-j)) ?_).trans
    (mul_le_mul_of_nonneg_right (h j hj hjn A ha hc)
      (mul_nonneg (prod_nonneg fun i _ => hB i) hL))
  intro b _
  refine exceptional_prefix_count S B hB hL h he (j+1) (by omega) hjn _ 
    (Subset.trans (filter_subset _ _) ha) ?_
  intro P hP Q hQ k hk
  by_cases hkj : k = j
  · rw [hkj]
    exact (mem_filter.mp hP).2.trans (mem_filter.mp hQ).2.symm
  exact hc P (mem_filter.mp hP).1 Q (mem_filter.mp hQ).1 k (by omega)
termination_by n-j
end Matrices
namespace Matrices
open Finset Polynomial Real
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalSieveCost (P : ℤ[X]) (D c : ℕ) (R : ℝ) : ℝ :=
  let H := exceptionalLength R c
  √H * ((9 * (3 + 2 * log H) + (1000*(P.natDegree:ℝ)^2 + 1 +
    log (D * c * P.leadingCoeff.natAbs * (sieveResultant P).natAbs:ℕ) / log 2)) *
    log (√H) + log 2 + log (√H + 2)) / log 2
set_option maxHeartbeats 1100000 in
theorem exceptional_one_progression {P : ℤ[X]} (hp : 0 < P.natDegree)
    (hq : sieveResultant P ≠ 0) {d : ℤ} (hd : d ≠ 0)
    {c : ℕ} (hc : 0 < c) {R : ℝ} (S : Finset ℤ)
    (hR : ∀ a ∈ S, |(a:ℝ)| ≤ R)
    (h : ∀ a ∈ S, ∀ b ∈ S, (a : ZMod c) = (b : ZMod c))
    (hs : ∀ a ∈ S, ∃ z : ℤ, d * P.eval a = z^2) :
    (S.card:ℝ) ≤ exceptionalSieveCost P d.natAbs c R := by
  obtain ⟨a,U,he,hu,hw⟩ := exceptional_progression hc S hR h
  have hn : sieveBadFactor P d c ≠ 0 := by
    have hl := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp)
    unfold sieveBadFactor
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (by positivity)) hl) hq
  have hh := sieve_square_count_explicit (a := a) hp hn
    (by unfold exceptionalLength; omega) U hu (fun k hk => hs _ (hw k hk))
  rw [he]
  unfold exceptionalSieveCost
  dsimp only
  rw [le_div_iff₀ (log_pos (by norm_num))]
  simpa only [sieveBadFactor,Int.natAbs_mul,Int.natAbs_natCast] using hh
set_option maxHeartbeats 1100000 in
theorem exceptional_constant_count {n D : ℕ} (hn : 2 ≤ n) (g : ℤ[X]) (hm : g.Monic)
    (hd : g.natDegree = n) (hq : sieveResultant (exceptionalCritical n g) ≠ 0)
    (hD : 0 < D) {R : ℝ} (S : Finset ℤ)
    (hR : ∀ a ∈ S, |(a:ℝ)| ≤ R)
    (hs : ∀ a ∈ S, ExceptionalProfile n g a D) :
    (S.card:ℝ) ≤ (n-1:ℕ)^(exceptionalPrimes n D).card *
      (2 * exceptionalSieveCost (exceptionalCritical n g) D (exceptionalRadical n D) R) := by
  classical
  let c := exceptionalRadical n D
  let P := exceptionalCritical n g
  let L := exceptionalSieveCost P D c R
  let f (z : ℤ) := (z : ZMod c)
  have hc : 0 < c := prod_pos fun p hv => ((mem_exceptionalPrimes hD.ne').mp hv).1.pos
  have hp : 0 < P.natDegree := by rw [(exceptionalCritical_int (by omega) g hm hd).1];omega
  have hL : 0 ≤ L := by
    have hh := exceptional_one_progression hp hq (Int.natCast_ne_zero.mpr hD.ne')
      hc (R := R) ∅ (by simp) (by simp) (by simp)
    simpa [L] using hh
  refine (exceptional_fibres S f (L := 2*L) ?_).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · intro b _
    let U := S.filter fun a => f a = b
    let V (d : ℤ) := U.filter fun a => ∃ z : ℤ, d * P.eval a = z^2
    have hv (d : ℤ) (he : d.natAbs = D) : ((V d).card:ℝ) ≤ L := by
      have hh := exceptional_one_progression hp hq
        (show d ≠ 0 by intro h; simp [h] at he;omega) hc (R := R) (V d)
        (fun a ha => hR a (mem_filter.mp (mem_filter.mp ha).1).1)
        (fun a ha u hu => (mem_filter.mp (mem_filter.mp ha).1).2.trans
          (mem_filter.mp (mem_filter.mp hu).1).2.symm)
        (fun a ha => (mem_filter.mp ha).2)
      rwa [he] at hh
    have hu : U ⊆ V D ∪ V (-D) := by
      intro a ha
      obtain ⟨d,hd,hz⟩ := (hs a (mem_filter.mp ha).1).square
      rcases Int.natAbs_eq d with h|h
      · rw [hd] at h
        exact mem_union_left _ (mem_filter.mpr ⟨ha,h ▸ hz⟩)
      · rw [hd] at h
        exact mem_union_right _ (mem_filter.mpr ⟨ha,h ▸ hz⟩)
    rw [two_mul]
    exact (Nat.cast_le.mpr ((card_le_card hu).trans (card_union_le _ _))).trans
      (by rw [Nat.cast_add]; exact add_le_add (hv _ (by simp)) (hv _ (by simp)))
  · exact_mod_cast exceptional_root_residues (by omega) g hm hd D S hs
end Matrices
namespace Matrices
open Finset NumberField Module Polynomial MulAction
set_option maxHeartbeats 1100000 in
def ExceptionalPrimitive (n D : ℕ) (g : ℤ[X]) (a : ℤ) : Prop :=
  g.Monic ∧ g.natDegree = n ∧ g.coeff 0 = 0 ∧ g.coeff (n-1) = 0 ∧
  ∃ f : ℚ[X], ∃ _h : Fact (Irreducible f), (g + C a).map (algebraMap ℤ ℚ) = f ∧
    (discr (AdjoinRoot f)).natAbs = D ∧
    IsPreprimitive (exceptionalAction (AdjoinRoot f) f.SplittingField).range
      (AdjoinRoot f →ₐ[ℚ] f.SplittingField) ∧ ¬ FullSymmetric n f
set_option maxHeartbeats 1100000 in
theorem ExceptionalPrimitive.profile {n D : ℕ} (hn : 2 ≤ n) {g : ℤ[X]} {a : ℤ}
    (h : ExceptionalPrimitive n D g a) : ExceptionalProfile n g a D := by
  obtain ⟨hm,hd,_,_,f,hf,he,rfl,hprim,hbad⟩ := h
  exact exceptional_profile hn g hm hd a f he hprim hbad
set_option maxHeartbeats 1100000 in
theorem ExceptionalPrimitive.disc {n D : ℕ} (hn : 2 ≤ n) {g : ℤ[X]} {a : ℤ}
    (h : ExceptionalPrimitive n D g a) : ExceptionalDisc n D (g+C a) := by
  obtain ⟨hm,hd,_,_,f,hf,he,hD,_⟩ := h
  have hc : (C a).natDegree < g.natDegree := by rw [natDegree_C, hd];omega
  exact ⟨hm.add_of_left (degree_lt_degree hc),
    (natDegree_add_eq_left_of_natDegree_lt hc).trans hd, f,hf,he,hD⟩
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalPrefixCost (n D : ℕ) (R : ℕ → ℝ) (j : ℕ) : ℝ :=
  (exceptionalCompletionBound n:ℝ) ^ (exceptionalPrefixPrimes n D j).card *
    exceptionalLength (R j) (exceptionalPrefixRadical n D j)
set_option maxHeartbeats 1100000 in
theorem exceptional_fibre_count {n D : ℕ} (hn : 2 ≤ n)
    (R : ℕ → ℝ) (S : Finset ℤ[X]) (h : ∀ P ∈ S, ExceptionalDisc n D P)
    (hR : ∀ P ∈ S, ∀ j ∈ Icc 2 (n-1), |(P.coeff (n-j):ℝ)| ≤ R j)
    (ht : ∀ P ∈ S, P.coeff (n-1) = 0)
    {L : ℝ} (hL : 0 ≤ L)
    (he : ∀ A ⊆ S, (∀ P ∈ A, ∀ Q ∈ A, ∀ k < n,
      P.coeff (n-k) = Q.coeff (n-k)) → (A.card:ℝ) ≤ L) :
    (S.card:ℝ) ≤ (∏ j ∈ Icc 2 (n-1), exceptionalPrefixCost n D R j) * L := by
  classical
  refine exceptional_prefix_count S _ (fun j => by unfold exceptionalPrefixCost; positivity)
    hL ?_ he 2 le_rfl hn S (Subset.refl _) ?_
  · intro j hj hu A ha hc
    exact exceptional_prefix_choices (by omega) A (fun P hP => h P (ha hP)) hc
      (fun P hP => hR P (ha hP) j (mem_Icc.mpr ⟨hj,by omega⟩))
  · intro P hP Q hQ k hk
    interval_cases k
    · obtain ⟨hm,hd,_⟩ := h P hP
      obtain ⟨hm',hd',_⟩ := h Q hQ
      rw [Nat.sub_zero, ← hd, ← leadingCoeff,hm.leadingCoeff,hd,← hd',← leadingCoeff,hm'.leadingCoeff]
    · rw [ht P hP, ht Q hQ]
end Matrices
end
section -- ExceptionalFixed
namespace Matrices
open NumberField Finset Polynomial
noncomputable section
set_option maxHeartbeats 1100000 in
def verticalBase (P : ℤ[X]) := P - C (P.coeff 0)
set_option maxHeartbeats 1100000 in
lemma verticalBase_recover (P : ℤ[X]) : verticalBase P + C (P.coeff 0) = P :=
  sub_add_cancel _ _
set_option maxHeartbeats 1100000 in
lemma verticalBase_eq {n : ℕ} (P Q : ℤ[X]) (hp : P.natDegree = n) (hq : Q.natDegree = n)
    (he : ∀ k < n, P.coeff (n-k) = Q.coeff (n-k)) : verticalBase P = verticalBase Q := by
  ext i
  simp only [verticalBase,coeff_sub, coeff_C]
  by_cases hi : i = 0
  · simp [hi]
  by_cases hn : i ≤ n
  · have hh := he (n-i) (by omega)
    rw [Nat.sub_sub_self hn] at hh
    simp [hh,hi]
  simp [hi, coeff_eq_zero_of_natDegree_lt (p := P) (show P.natDegree < i by omega),
    coeff_eq_zero_of_natDegree_lt (p := Q) (show Q.natDegree < i by omega)]
set_option maxHeartbeats 1100000 in
def verticalCost (n D : ℕ) (g : ℤ[X]) (R : ℝ) :=
  ((n-1:ℕ):ℝ)^(exceptionalPrimes n D).card *
    (2 * exceptionalSieveCost (exceptionalCritical n g) D (exceptionalRadical n D) R)
set_option maxHeartbeats 1100000 in
theorem exceptional_vertical_count {n D : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (S : Finset ℤ[X]) (g : ℤ[X]) (h : ∀ P ∈ S, ExceptionalPrimitive n D g (P.coeff 0))
    (he : ∀ P ∈ S, verticalBase P = g)
    (hR : ∀ P ∈ S, |(P.coeff 0:ℝ)| ≤ R)
    (hq : sieveResultant (exceptionalCritical n g) ≠ 0)
    (hs : S.Nonempty) : (S.card:ℝ) ≤ verticalCost n D g R := by
  classical
  obtain ⟨P,hP⟩ := hs
  have hp := h P hP
  let f (Q : ℤ[X]) := Q.coeff 0
  have hi : Set.InjOn f S := by
    intro x hx y hy hxy
    change x.coeff 0 = y.coeff 0 at hxy
    exact (verticalBase_recover x).symm.trans (by rw [he x hx,hxy,← he y hy,verticalBase_recover])
  rw [← card_image_of_injOn hi]
  apply exceptional_constant_count hn g hp.1 hp.2.1 hq (hp.profile hn).positive
  · intro a ha
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp ha
    exact hR _ hQ
  · intro a ha
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp ha
    exact (h Q hQ).profile hn
set_option maxHeartbeats 1100000 in
theorem exceptional_fixed {n D : ℕ} (hn : 2 ≤ n) (R : ℕ → ℝ)
    (S : Finset ℤ[X]) (hs : S.Nonempty)
    (h : ∀ P ∈ S, ExceptionalPrimitive n D (verticalBase P) (P.coeff 0))
    (hR : ∀ P ∈ S, ∀ j ∈ Icc 2 n, |(P.coeff (n-j):ℝ)| ≤ R j)
    (hq : ∀ P ∈ S, sieveResultant (exceptionalCritical n (verticalBase P)) ≠ 0) :
    ∃ P ∈ S, (S.card:ℝ) ≤ (∏ j ∈ Icc 2 (n-1), exceptionalPrefixCost n D R j) *
      verticalCost n D (verticalBase P) (R n) := by
  classical
  have hd (P : ℤ[X]) (hp : P ∈ S) : ExceptionalDisc n D P :=
    verticalBase_recover P ▸ (h P hp).disc hn
  have hr (P : ℤ[X]) (hp : P ∈ S) : |(P.coeff 0:ℝ)| ≤ R n := by
    simpa using hR P hp n (mem_Icc.mpr ⟨hn,le_rfl⟩)
  obtain ⟨P,hp,hmax⟩ := exists_max_image S (fun Q => verticalCost n D (verticalBase Q) (R n)) hs
  have hL : 0 ≤ verticalCost n D (verticalBase P) (R n) := by
    apply le_trans (Nat.cast_nonneg (α := ℝ) ({P} : Finset ℤ[X]).card)
    apply exceptional_vertical_count hn _ _ _ _ _ (hq P hp) (singleton_nonempty _)
    · simpa using h P hp
    · simp
    · simpa using hr P hp
  refine ⟨P,hp,exceptional_fibre_count hn R S hd ?_ ?_ hL ?_⟩
  · intro Q hQ j hj
    exact hR Q hQ j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans (Nat.sub_le _ _)⟩)
  · intro Q hQ
    simpa only [verticalBase,coeff_sub,coeff_C,if_neg (show n-1 ≠ 0 by omega),sub_zero] using (h Q hQ).2.2.2.1
  · intro A ha hc
    rcases A.eq_empty_or_nonempty with hA|hA
    · simpa [hA] using hL
    obtain ⟨Q,hQ⟩ := hA
    have hu U hU := verticalBase_eq U Q (hd U (ha hU)).2.1 (hd Q (ha hQ)).2.1 (hc U hU Q hQ)
    refine le_trans (exceptional_vertical_count hn A (verticalBase Q) ?_ hu
      (fun U hU => hr U (ha hU)) (hq Q (ha hQ)) ⟨Q,hQ⟩) (hmax _ (ha hQ))
    intro U hU
    rw [← hu U hU]
    exact h U (ha hU)
end
end Matrices
namespace Matrices
open Finset Polynomial
variable {n D : ℕ} {g : ℤ[X]} {a : ℤ}
set_option maxHeartbeats 1100000 in
def exceptionalBudget (n M : ℕ) := (exceptionalWildBound n).factorial * M^n
set_option maxHeartbeats 1100000 in
theorem ExceptionalProfile.dvd_budget (h : ExceptionalProfile n g a D) {M : ℕ}
    (hm : exceptionalRadical n D ∣ M) : D ∣ exceptionalBudget n M := by
  obtain ⟨b,hb,hb'⟩ := h.wild
  apply dvd_trans (b := exceptionalBudget n (exceptionalRadical n D)) _ 
    (mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd hm n))
  unfold exceptionalBudget exceptionalRadical
  rw [← prod_pow]
  conv_lhs => rw [hb']
  exact mul_dvd_mul (Nat.dvd_factorial (mem_Icc.mp hb).1 (mem_Icc.mp hb).2)
    (prod_dvd_prod_of_dvd _ _ fun p hp =>
      pow_dvd_pow p ((mem_Icc.mp (h.tame p hp)).2.trans (Nat.sub_le _ _)))
set_option maxHeartbeats 1100000 in
theorem ExceptionalProfile.mem_budget (h : ExceptionalProfile n g a D) {M : ℕ}
    (hm : exceptionalRadical n D ∣ M) (hM : 0 < M) :
    D ∈ (exceptionalBudget n M).divisors := by
  exact Nat.mem_divisors.mpr ⟨h.dvd_budget hm,
    mul_ne_zero (Nat.factorial_ne_zero _) (pow_ne_zero _ hM.ne')⟩
set_option maxHeartbeats 1100000 in
theorem ExceptionalProfile.mem_Q_budget (h : ExceptionalProfile n g a D)
    (hq : sieveResultant (exceptionalCritical n g) ≠ 0) :
    D ∈ (exceptionalBudget n (sieveResultant (exceptionalCritical n g)).natAbs).divisors :=
  h.mem_budget (Int.natCast_dvd.mp h.obstruction) (Int.natAbs_pos.mpr hq)
set_option maxHeartbeats 1100000 in
theorem exceptional_loss {s : Finset ℕ} (hD : 0 < D) (hs : s ⊆ D.primeFactors)
    (L : ℕ) : L^s.card ≤ D.divisors.card^L := by
  have he : 2^s.card ≤ D.divisors.card := by
    rw [Nat.card_divisors hD.ne', ← prod_const]
    apply le_trans (b := ∏ p ∈ s, (D.factorization p + 1))
    · apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      have hh := Nat.mem_primeFactors.mp (hs hp)
      have := (hh.1.dvd_iff_one_le_factorization hD.ne').mp hh.2.1
      omega
    · exact prod_le_prod_of_subset_of_one_le hs (fun _ _ => Nat.zero_le _)
        fun p _ _ => Nat.le_add_left _ _
  refine le_trans ?_ (Nat.pow_le_pow_left he L)
  rw [pow_right_comm]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
set_option maxHeartbeats 1100000 in
theorem exceptional_length_bound {X A : ℝ} (hx : 1 ≤ X) (ha : 0 ≤ A)
    {c : ℕ} (hc : 0 < c) :
    exceptionalLength (A*X) c * min X (c:ℝ) ≤ (2*A+2)*X := by
  have hx0 := zero_le_one.trans hx
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have hv := Nat.floor_le (show 0 ≤ (2*(A*X))/(c:ℝ) by positivity)
  have he : (⌊(2*(A*X))/(c:ℝ)⌋₊:ℝ)*min X (c:ℝ) ≤ 2*(A*X) := by
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)).trans
      ((le_div_iff₀ hc').mp hv)
  unfold exceptionalLength
  push_cast
  linarith [min_le_left X (c:ℝ)]
end Matrices
namespace Matrices
open Finset Polynomial Real
set_option maxHeartbeats 1100000 in
theorem exceptional_exponent {n : ℕ} (hn : 2 ≤ n) :
    (∑ j ∈ Icc 2 (n-1), j) + 1 = n*(n-1)/2 := by
  have he : range n = insert 0 (insert 1 (Icc 2 (n-1))) := by
    ext i
    simp only [mem_insert,mem_range,mem_Icc]
    omega
  rw [← sum_range_id n,he,sum_insert (by simp),sum_insert (by simp),zero_add,add_comm]
set_option maxHeartbeats 1100000 in
theorem exceptional_prefix_budget {n D : ℕ} (hn : 2 ≤ n) {g : ℤ[X]} {a : ℤ}
    (h : ExceptionalProfile n g a D) {T A : ℝ} (ht : 1 ≤ T) (ha : 0 ≤ A)
    (hc : (exceptionalRadical n D:ℝ) ≤ T^(n-1)) :
    (∏ j ∈ Icc 2 (n-1), exceptionalPrefixCost n D (fun i => A*T^i) j) * √D ≤
      √(exceptionalWildBound n) *
        (((D.divisors.card:ℝ)^(exceptionalCompletionBound n)) * (2*A+2))^(n-2) *
          T^(n*(n-1)/2-1) := by
  let B := ((D.divisors.card:ℝ)^(exceptionalCompletionBound n)) * (2*A+2)
  let u := exceptionalPrefixCost n D (fun i => A*T^i)
  let v (i : ℕ) := min (T^i) (exceptionalPrefixRadical n D i:ℝ)
  have ht0 := zero_le_one.trans ht
  have hstep j : u j * v j ≤ B * T^j := by
    have hc' : 0 < exceptionalPrefixRadical n D j :=
      prod_pos fun p hv => ((mem_exceptionalPrimes h.positive.ne').mp (mem_filter.mp hv).1).1.pos
    have he := exceptional_loss h.positive
      (show exceptionalPrefixPrimes n D j ⊆ D.primeFactors from
        fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1) (exceptionalCompletionBound n)
    unfold u exceptionalPrefixCost B v
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul (by exact_mod_cast he)
      (exceptional_length_bound (one_le_pow₀ ht) ha hc') (by positivity) (by positivity)
  have hprod : (∏ j ∈ Icc 2 (n-1), u j) * (∏ j ∈ Icc 2 (n-1), v j) ≤
      B^(n-2) * T^(n*(n-1)/2-1) := by
    rw [← prod_mul_distrib]
    apply le_trans (b := ∏ j ∈ Icc 2 (n-1), B*T^j)
    · apply prod_le_prod _ (fun j _ => hstep j)
      intro i _
      unfold u exceptionalPrefixCost v
      positivity
    rw [prod_mul_distrib,prod_const,Nat.card_Icc,prod_pow_eq_pow_sum,
      Nat.sub_add_cancel (by omega : 1 ≤ n),← exceptional_exponent hn, Nat.add_sub_cancel]
  have hs : √D ≤ √(exceptionalWildBound n) * ∏ j ∈ Icc 2 (n-1), v j := by
    have hl := sqrt_le_sqrt (exceptional_profile_savings hn h ht hc)
    rw [sqrt_mul (Nat.cast_nonneg _), sqrt_sq (show 0 ≤ ∏ j ∈ Icc 2 (n-1), v j by
      exact prod_nonneg fun j _ => by unfold v; positivity)] at hl
    exact hl
  refine le_trans (mul_le_mul_of_nonneg_left hs
    (prod_nonneg fun j _ => by unfold exceptionalPrefixCost; positivity)) ?_
  rw [mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left hprod (sqrt_nonneg _)
end Matrices
end
section -- ExceptionalCollision
namespace Matrices
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 1100000 in
structure CriticalCollision (f : K[X]) (u v : K) : Prop where
  left : f.derivative.eval u = 0
  right : f.derivative.eval v = 0
  value : f.eval u = f.eval v
  repeated : u = v → f.derivative.derivative.eval u = 0
set_option maxHeartbeats 1100000 in
theorem exceptional_collision (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    {n : ℕ} (hn : 2 ≤ n) (g : ℤ[X]) (hm : g.Monic) (hd : g.natDegree = n)
    (hq : sieveResultant (exceptionalCritical n g) = 0) :
    ∃ u v : K, CriticalCollision (g.map (algebraMap ℤ K)) u v := by
  classical
  let ψ := algebraMap ℤ K
  let f := g.map ψ
  let P := exceptionalCritical n g
  have hf : f.Monic := hm.map ψ
  have hf' : f.natDegree = n := (hm.natDegree_map ψ).trans hd
  have hn' : (n:K) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hi : Function.Injective ψ := Int.cast_injective
  have hD : f.derivative ≠ 0 := by
    intro he
    have hh := (exceptional_derivative_degree hf hf' hn').2
    rw [he,leadingCoeff_zero] at hh
    exact hn' hh.symm
  have hp : P.map ψ ≠ 0 := by
    rw [Polynomial.map_ne_zero_iff hi]
    apply ne_zero_of_natDegree_gt (n := 0)
    rw [(exceptionalCritical_int (by omega) g hm hd).1]
    omega
  have hR : resultant (P.map ψ) (P.map ψ).derivative = 0 := by
    rw [derivative_map,natDegree_map_eq_of_injective hi,natDegree_map_eq_of_injective hi,
      resultant_map_map]
    exact (congrArg ψ hq).trans (map_zero ψ)
  have hsep : ¬ (P.map ψ).roots.Nodup := by
    rw [nodup_roots_iff_of_splits hp (IsAlgClosed.splits _)]
    exact (resultant_eq_zero_iff.mp hR).2
  have hs : (P.map ψ).roots = f.derivative.roots.map (fun x => -f.eval x) := by
    let s := f.derivative.roots.map (fun x => -f.eval x)
    have he : P.map ψ = C ((n:K)^n) * (s.map (fun x => X - C x)).prod := by
      unfold P
      rw [exceptionalCritical_map,exceptionalCritical_roots hf hf' hn' (IsAlgClosed.splits _)]
      simp [s,f]
    rw [he,roots_C_mul _ (pow_ne_zero _ hn'),roots_multiset_prod_X_sub_C]
  rw [hs] at hsep
  by_cases h : f.derivative.roots.Nodup
  · rw [Multiset.nodup_map_iff_inj_on h] at hsep
    push Not at hsep
    obtain ⟨u,hu,v,hv,he,hne⟩ := hsep
    exact ⟨u,v,(mem_roots hD).mp hu,(mem_roots hD).mp hv,neg_injective he,
      fun heq => (hne heq).elim⟩
  rw [Multiset.nodup_iff_count_le_one] at h
  push Not at h
  obtain ⟨u,hu⟩ := h
  rw [count_roots] at hu
  obtain ⟨hl,hr⟩ := (one_lt_rootMultiplicity_iff_isRoot hD).mp hu
  exact ⟨u,u,hl,hl,rfl,fun _ => hr⟩
set_option maxHeartbeats 1100000 in
theorem critical_order {f : K[X]} (hd : f.derivative ≠ 0) {u : K}
    (hu : f.derivative.eval u = 0) :
    ∃ k ≤ f.natDegree, (derivative^[k] f).eval u = 0 ∧
      (derivative^[k+1] f).eval u ≠ 0 := by
  classical
  let k := rootMultiplicity u f.derivative
  have hk : 0 < k := (rootMultiplicity_pos hd).mpr hu
  have hu' : k ≤ f.natDegree := by
    unfold k
    rw [← count_roots]
    exact (Multiset.count_le_card _ _).trans (f.derivative.card_roots'.trans
      ((natDegree_derivative_le _).trans (Nat.sub_le _ _)))
  refine ⟨k,hu',?_,?_⟩
  · have he := isRoot_iterate_derivative_of_lt_rootMultiplicity
      (show k-1 < f.derivative.rootMultiplicity u by change k-1 < k;omega)
    rw [show k = k-1+1 by omega,Function.iterate_succ_apply]
    exact he
  rw [Function.iterate_succ_apply]
  intro hx
  have hh (i : ℕ) (hi : i ≤ k) : (derivative^[i] f.derivative).IsRoot u := by
    rcases hi.eq_or_lt with rfl|h
    · exact hx
    · exact isRoot_iterate_derivative_of_lt_rootMultiplicity h
  have hz : k < k := lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors
    hd hh (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k))
  exact lt_irrefl _ hz
end Matrices
namespace Matrices
open Polynomial
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxHeartbeats 1100000 in
theorem CriticalCollision.conjugate {g : ℤ[X]} {u v : K}
    (h : CriticalCollision (g.map (algebraMap ℤ K)) u v) (σ : Gal(K/ℚ)) :
    CriticalCollision (g.map (algebraMap ℤ K)) (σ u) (σ v) := by
  have he (f : ℤ[X]) (x : K) :
      eval (σ x) (f.map (algebraMap ℤ K)) = σ (eval x (f.map (algebraMap ℤ K))) := by
    rw [eval_map_algebraMap,eval_map_algebraMap]
    exact aeval_algHom_apply (σ.toAlgHom.restrictScalars ℤ) x f
  obtain ⟨hl,hr,hv,hd⟩ := h
  simp only [derivative_map] at hl hr hd
  refine ⟨?_,?_,?_,fun h' => ?_⟩
  · rw [derivative_map,he,hl,map_zero]
  · rw [derivative_map,he,hr,map_zero]
  · rw [he,he,hv]
  · rw [derivative_map,derivative_map,he,hd (σ.injective h'),map_zero]
set_option maxHeartbeats 1100000 in
theorem exceptional_fixed_integer [IsGalois ℚ K] {x : K} (hi : IsIntegral ℤ x)
    (h : ∀ σ : Gal(K/ℚ), σ x = x) : ∃ z : ℤ, x = z := by
  obtain ⟨r,hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr h
  rw [← hr] at hi ⊢
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp ((isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp hi)
  exact ⟨z,by rw [← hz];simp⟩
set_option maxHeartbeats 1100000 in
omit [Algebra ℚ K] in
theorem exceptional_critical_integral {n : ℕ} (g : ℤ[X]) (hm : g.Monic)
    (hd : g.natDegree = n) {x : K}
    (h : (g.map (algebraMap ℤ K)).derivative.eval x = 0) : IsIntegral ℤ ((n:K)*x) := by
  rw [derivative_map, eval_map_algebraMap] at h
  have hi := isIntegral_leadingCoeff_smul g.derivative x h
  simpa [leadingCoeff_derivative,hm.leadingCoeff,hd,zsmul_eq_mul] using hi
set_option maxHeartbeats 1100000 in
theorem exceptional_orbit [IsGalois ℚ K] {n : ℕ} (g : ℤ[X]) (hm : g.Monic)
    (hd : g.natDegree = n) {u v : K}
    (h : CriticalCollision (g.map (algebraMap ℤ K)) u v) :
    (∃ s t : ℤ, (n:K)*(u+v) = s ∧ (n:K)^2*(u*v) = t) ∨
    (∃ (l : ℕ) (u' v' : K), (l = 2 ∨ l = 3) ∧
      CriticalCollision (g.map (algebraMap ℤ K)) u' v' ∧
      (u = v ↔ u' = v') ∧
      exceptionalPairWeight l u v ≠ exceptionalPairWeight l u' v') := by
  classical
  by_cases hh : ∃ (l : ℕ) (σ : Gal(K/ℚ)), (l = 2 ∨ l = 3) ∧
      exceptionalPairWeight l u v ≠ exceptionalPairWeight l (σ u) (σ v)
  · obtain ⟨l,σ,hl,hσ⟩ := hh
    exact Or.inr ⟨l,σ u,σ v,hl,h.conjugate σ,σ.injective.eq_iff.symm,hσ⟩
  push Not at hh
  have hu := exceptional_critical_integral g hm hd h.left
  have hv := exceptional_critical_integral g hm hd h.right
  have hs (σ : Gal(K/ℚ)) : u+v = σ u+σ v := hh 2 σ (.inl rfl)
  have ht (σ : Gal(K/ℚ)) : u*v = σ u*σ v := by
    have he := hh 3 σ (.inr rfl)
    simp [exceptionalPairWeight] at he
    linear_combination congrArg (fun z : K => z^2) (hs σ) - he
  obtain ⟨s,hs'⟩ := exceptional_fixed_integer (hu.add hv)
    (fun σ => by rw [← mul_add,map_mul,map_natCast,map_add,← hs])
  obtain ⟨t,ht'⟩ := exceptional_fixed_integer (hu.mul hv)
    (fun σ => by rw [mul_mul_mul_comm,map_mul,map_mul,map_natCast,map_mul,← ht])
  exact Or.inl ⟨s,t,by rw [mul_add,hs'],by rw [← ht'];ring⟩
end Matrices
namespace Matrices
open Polynomial Finset
set_option maxHeartbeats 1100000 in
theorem exceptional_root_size {n : ℕ} (f : ℂ[X]) (hd : f.natDegree = n)
    (hl : 1 ≤ ‖f.coeff n‖) {A T : ℝ} (ha : 0 ≤ A) (ht : 1 ≤ T)
    (hc : ∀ i < n, ‖f.coeff i‖ ≤ A*T^(n-i)) {z : ℂ} (hz : f.eval z = 0) :
    ‖z‖ ≤ (n*A+1)*T := by
  by_contra! h
  have ht0 : 0 < T := by linarith
  have hu : T ≤ ‖z‖ := le_trans (le_mul_of_one_le_left ht0.le
    (le_add_of_nonneg_left (by positivity))) h.le
  have hz0 := ht0.trans_le hu
  have hh (i : ℕ) (hi : i ∈ range n) :
      ‖f.coeff i * z^i‖ * ‖z‖ ≤ (A*T)*‖z‖^n := by
    have hi' := mem_range.mp hi
    rw [norm_mul,norm_pow]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hc i hi') (by positivity)) hz0.le) ?_
    have he : T^(n-i) = T*T^(n-i-1) := by
      conv_lhs => rw [show n-i = n-i-1+1 by omega,pow_succ']
    rw [he,← mul_assoc, mul_assoc (A*T), mul_assoc (A*T)]
    calc
      _ ≤ A*T*(‖z‖^(n-i-1) * ‖z‖^i * ‖z‖) := by gcongr
      _ = _ := by rw [← pow_add,← pow_succ,show n-i-1+i+1=n by omega]
  rw [eval_eq_sum_range,hd,sum_range_succ] at hz
  have he := norm_sum_le (range n) (fun i => f.coeff i * z^i)
  rw [eq_neg_of_add_eq_zero_left hz,norm_neg,norm_mul,norm_pow] at he
  have hs := mul_le_mul_of_nonneg_right he hz0.le
  rw [sum_mul] at hs
  have hv := hs.trans (sum_le_sum hh)
  rw [sum_const,card_range,nsmul_eq_mul] at hv
  have hw := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
    (pow_nonneg hz0.le n) hl) hz0.le).trans hv
  exact (not_lt.mpr hw) (by nlinarith [mul_lt_mul_of_pos_left h (pow_pos hz0 n), mul_pos ht0 (pow_pos hz0 n)])
end Matrices
namespace Matrices
open Polynomial
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalRadius (n : ℕ) (A : ℝ) :=
  ((n-1:ℕ):ℝ) * (A*n) + 1
set_option maxHeartbeats 1100000 in
theorem exceptional_critical_size {K : Type*} [Field K] [Algebra ℚ K]
    (φ : K →ₐ[ℚ] ℂ) {n : ℕ} (hn : 2 ≤ n) (g : ℤ[X]) (hm : g.Monic)
    (hd : g.natDegree = n) {A T : ℝ} (ha : 0 ≤ A) (ht : 1 ≤ T)
    (hc : ∀ i ≤ n, |(g.coeff i:ℝ)| ≤ A*T^(n-i)) {z : K}
    (hz : (g.map (algebraMap ℤ K)).derivative.eval z = 0) :
    ‖φ z‖ ≤ exceptionalRadius n A*T := by
  let ψ := algebraMap ℤ ℂ
  let f := g.map ψ
  have hh := exceptional_derivative_degree (hm.map ψ) ((hm.natDegree_map ψ).trans hd)
    (by exact_mod_cast (by omega : n ≠ 0))
  have hl : 1 ≤ ‖f.derivative.coeff (n-1)‖ := by
    rw [← hh.1, ← leadingCoeff, hh.2, Complex.norm_natCast]
    exact_mod_cast (by omega : 1 ≤ n)
  have he : f.derivative.eval (φ z) = 0 := by
    rw [derivative_map,eval_map_algebraMap] at hz
    unfold f ψ
    rw [derivative_map,eval_map_algebraMap]
    exact (aeval_algHom_apply (φ.restrictScalars ℤ) z g.derivative).trans
      ((congrArg φ hz).trans (map_zero φ))
  refine exceptional_root_size f.derivative hh.1 hl (by positivity : 0 ≤ A*n) ht ?_ he
  intro i hi
  rw [coeff_derivative, norm_mul, ← Nat.cast_add_one, Complex.norm_natCast]
  have hb : ‖f.coeff (i+1)‖ ≤ A*T^(n-1-i) := by
    unfold f ψ
    rw [coeff_map]
    simpa [show n-(i+1) = n-1-i by omega] using hc (i+1) (by omega)
  rw [mul_right_comm A]
  exact mul_le_mul hb (by exact_mod_cast (by omega : i+1 ≤ n))
    (by positivity) (by have := zero_le_one.trans ht; positivity)
end Matrices
namespace Matrices
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 1100000 in
omit [CharZero K] in
lemma critical_double_dvd {f : K[X]} {u : K} (hu : f.eval u = 0)
    (hd : f.derivative.eval u = 0) : (X - C u)^2 ∣ f := by
  by_cases hf : f = 0
  · simp [hf]
  exact (le_rootMultiplicity_iff hf).mp ((one_lt_rootMultiplicity_iff_isRoot hf).mpr ⟨hu,hd⟩)
set_option maxHeartbeats 1100000 in
open scoped Classical in
theorem critical_common_unique {f g : K[X]} {u v : K}
    (hf : CriticalCollision f u v) (hg : CriticalCollision g u v)
    (hc : f.coeff 0 = g.coeff 0)
    (hd : (f-g).natDegree ≤ if u=v then 2 else 3) : f=g := by
  let p := f-g
  have hp : p.coeff 0 = 0 := by rw [coeff_sub,hc,sub_self]
  have hu : p.derivative.eval u = 0 := by
    rw [derivative_sub,eval_sub,hf.left,hg.left,sub_self]
  apply sub_eq_zero.mp
  suffices hh : p.derivative = 0 by
    exact (eq_C_of_derivative_eq_zero hh).trans (by rw [hp,map_zero])
  by_cases h : u=v
  · have h2 : p.derivative.derivative.eval u = 0 := by
      rw [derivative_sub,derivative_sub,eval_sub,hf.repeated h,hg.repeated h,sub_self]
    by_contra hn
    have hh := natDegree_le_of_dvd (critical_double_dvd hu h2) hn
    rw [natDegree_pow,natDegree_X_sub_C] at hh
    rw [if_pos h] at hd
    have ht := natDegree_derivative_le p
    change p.natDegree ≤ 2 at hd
    omega
  rw [if_neg h] at hd
  let q := p-C (p.eval u)
  have he : q.derivative = p.derivative := by simp [q]
  rw [← he]
  have hv : q.derivative.eval v = 0 := by
    rw [he,derivative_sub,eval_sub,hf.right,hg.right,sub_self]
  have h1 : q.eval u = 0 := by simp [q]
  have h2 : q.eval v = 0 := by simp [q,p,hf.value,hg.value]
  by_cases hz : q=0
  · rw [hz,derivative_zero]
  have hcop := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit
  have hdiv := hcop.pow.mul_dvd (critical_double_dvd h1 (he.symm ▸ hu))
    (critical_double_dvd h2 hv)
  have hh := natDegree_le_of_dvd hdiv hz
  rw [natDegree_mul (pow_ne_zero _ (monic_X_sub_C u).ne_zero) (pow_ne_zero _ (monic_X_sub_C v).ne_zero), natDegree_pow,natDegree_pow,
    natDegree_X_sub_C,natDegree_X_sub_C] at hh
  have ht : q.natDegree ≤ 3 := (natDegree_sub_le _ _).trans (max_le hd (by simp))
  omega
end Matrices
namespace Matrices
open Polynomial Finset
set_option maxHeartbeats 1100000 in
abbrev CriticalPoints := Fin 2 × Fin 2
set_option maxHeartbeats 1100000 in
def criticalFirst (i : Fin 2) : CriticalPoints := (i,0)
set_option maxHeartbeats 1100000 in
def criticalSecond (b : Bool) (i : Fin 2) : CriticalPoints := (i, if b then 0 else 1)
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 1100000 in
structure CriticalPairData (p : K[X]) (l : ℕ) (b : Bool) (z : CriticalPoints → K) : Prop where
  collision : ∀ i, CriticalCollision p (z (criticalFirst i)) (z (criticalSecond b i))
  distinct : ∀ i, criticalFirst i ≠ criticalSecond b i →
    z (criticalFirst i) ≠ z (criticalSecond b i)
  weight : exceptionalPairWeight l (z (criticalFirst 0)) (z (criticalSecond b 0)) ≠
    exceptionalPairWeight l (z (criticalFirst 1)) (z (criticalSecond b 1))
  root : ∀ j, p.derivative.eval (z j) = 0
set_option maxHeartbeats 1100000 in
def HasCriticalPair (p : K[X]) (l : ℕ) : Prop :=
  ∃ (b : Bool) (z : CriticalPoints → K), CriticalPairData p l b z
set_option maxHeartbeats 1100000 in
omit [CharZero K] in
theorem critical_pair_data {p : K[X]} {u v u' v' : K} {l : ℕ}
    (h : CriticalCollision p u v) (h' : CriticalCollision p u' v')
    (he : u = v ↔ u' = v') (hw : exceptionalPairWeight l u v ≠ exceptionalPairWeight l u' v') :
    HasCriticalPair p l := by
  let z (j : CriticalPoints) := if j.1 = 0 then (if j.2 = 0 then u else v)
    else (if j.2 = 0 then u' else v')
  have hz (j : CriticalPoints) : p.derivative.eval (z j) = 0 := by
    unfold z
    split <;> split
    · exact h.left
    · exact h.right
    · exact h'.left
    · exact h'.right
  by_cases hu : u = v
  · have hu' := he.mp hu
    subst v v'
    refine ⟨true,z,?_,?_,?_,hz⟩
    · intro i
      fin_cases i
      · exact h
      · exact h'
    · intro i
      simp [criticalFirst,criticalSecond]
    · exact hw
  refine ⟨false,z,?_,?_,hw,hz⟩
  · intro i
    fin_cases i
    · exact h
    · exact h'
  · intro i _
    fin_cases i
    · exact hu
    · exact mt he.mpr hu
set_option maxHeartbeats 1100000 in
def CriticalRegularData (p : K[X]) (l : ℕ) (b : Bool) (k : CriticalPoints → ℕ)
    (x : CriticalIndex CriticalPoints → K) : Prop :=
  let f := exceptionalPencil p l (x (.inl 0)) (x (.inl 1))
  CriticalPairData f l b (fun j => x (.inr j)) ∧ ∀ j,
    (derivative^[k j] f).eval (x (.inr j)) = 0 ∧
    (derivative^[k j + 1] f).eval (x (.inr j)) ≠ 0
set_option maxHeartbeats 1100000 in
omit [CharZero K] in
theorem critical_pair_card {n l : ℕ} (p : K[X]) (b : Bool) (k : CriticalPoints → ℕ)
    (hl : l = 2 ∨ l = 3) (hu : l ≤ n) (hp : p.natDegree ≤ n)
    (S : Finset (CriticalIndex CriticalPoints → K)) (h : ∀ x ∈ S, CriticalRegularData p l b k x) :
    S.card ≤ (6*(n+1)+1)^6 := by
  have hh : S.card ≤ ((2+Fintype.card CriticalPoints)*(n+1)+1)^(2+Fintype.card CriticalPoints) := by
    refine exceptional_pair_bound p k hl hu hp criticalFirst (criticalSecond b) S ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hx i
      have hh := (h x hx).1.collision i
      unfold exceptionalPairRow
      split
      · rw [exceptionalJet_eval]
        exact hh.left
      rw [map_sub,exceptionalJet_eval,exceptionalJet_eval]
      exact sub_eq_zero.mpr hh.value
    · intro x hx i
      rw [exceptionalJet_eval]
      exact ((h x hx).2 i).1
    · intro x hx i
      rw [exceptionalJet_eval]
      exact ((h x hx).2 i).2
    · intro x hx i
      rw [exceptionalJet_eval]
      exact (h x hx).1.root i
    · intro x hx i he
      rw [exceptionalJet_eval]
      exact ((h x hx).1.collision i).repeated (congrArg (fun j => x (.inr j)) he)
    · exact fun x hx => (h x hx).1.distinct
    · exact fun x hx => (h x hx).1.weight
  simpa [CriticalPoints] using hh
end Matrices
namespace Matrices
open Polynomial Finset
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 1100000 in
def criticalPairBound (n : ℕ) := 2 * (n+1)^4 * (6*(n+1)+1)^6
set_option maxHeartbeats 1100000 in
theorem exceptional_pair_count {n l : ℕ} (p : K[X])
    (hl : l = 2 ∨ l = 3) (hu : l ≤ n) (hp : p.natDegree ≤ n)
    (S : Finset (K × K))
    (h : ∀ a ∈ S, let f := exceptionalPencil p l a.1 a.2
      f.natDegree = n ∧ HasCriticalPair f l) :
    S.card ≤ criticalPairBound n := by
  classical
  let J := Bool × (CriticalPoints → Fin (n+1))
  let I := CriticalIndex CriticalPoints
  have hh (a : ↥S) : ∃ (j : J) (x : I → K), CriticalRegularData p l j.1
      (fun i => (j.2 i).val) x ∧ x (.inl 0) = a.val.1 ∧ x (.inl 1) = a.val.2 := by
    obtain ⟨hd,b,z,hz⟩ := h _ a.property
    let f := exceptionalPencil p l a.val.1 a.val.2
    have hg : f.derivative ≠ 0 := derivative_ne_zero.mpr (hd.trans_ne (by omega))
    choose k hk he using fun i => critical_order hg (hz.root i)
    let t (i : CriticalPoints) : Fin (n+1) := ⟨k i, Nat.lt_succ_of_le ((hk i).trans_eq hd)⟩
    exact ⟨(b,t),Sum.elim ![a.val.1,a.val.2] z,⟨hz,he⟩,rfl,rfl⟩
  choose j x hx he using hh
  have hi : Function.Injective x := by
    intro a b hab
    apply Subtype.ext
    apply Prod.ext
    · exact (he a).1.symm.trans ((congrFun hab (.inl 0)).trans (he b).1)
    · exact (he a).2.symm.trans ((congrFun hab (.inl 1)).trans (he b).2)
  let U (y : J) := (univ.filter fun a => j a = y).image x
  have hU (y : J) : (U y).card ≤ (6*(n+1)+1)^6 := by
    apply critical_pair_card p y.1 (fun i => (y.2 i).val) hl hu hp
    intro z hZ
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hZ
    rw [← (mem_filter.mp ha).2]
    exact hx a
  have hs : univ.image x ⊆ univ.biUnion U := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    exact mem_biUnion.mpr ⟨j a,mem_univ _,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)⟩
  have hv := (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum (fun y _ => hU y)))
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe,sum_const] at hv
  simpa [criticalPairBound,J,CriticalPoints,Fintype.card_fun] using hv
end Matrices
namespace Matrices
open Polynomial Finset
set_option maxHeartbeats 1100000 in
theorem exceptional_integer_count (S : Finset ℤ) {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ a ∈ S, |(a:ℝ)| ≤ R) : (S.card:ℝ) ≤ 2*R+2 := by
  have he := exceptional_choices (c := 1) (by omega) S h
  have hh : ((S.image fun a : ℤ => (a:ZMod 1)).card:ℝ) ≤ 1 := by
    exact_mod_cast card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _)
  refine he.trans ((mul_le_of_le_one_left (by positivity) hh).trans ?_)
  unfold exceptionalLength
  push_cast
  rw [div_one]
  exact add_le_add_left (Nat.floor_le (by positivity)) _
set_option maxHeartbeats 1100000 in
theorem exceptional_mask (S : Finset ℤ[X]) (s : Finset ℕ) {n : ℕ} {A T : ℝ}
    (ha : 0 ≤ A) (ht : 1 ≤ T)
    (h : ∀ P ∈ S, ∀ i ∈ s, |(P.coeff i:ℝ)| ≤ A*T^(n-i))
    {L : ℝ} (hl : 0 ≤ L)
    (hf : ∀ U ⊆ S, U.Nonempty → (∀ P ∈ U, ∀ Q ∈ U, ∀ i ∈ s, P.coeff i = Q.coeff i) →
      (U.card:ℝ) ≤ L) :
    (S.card:ℝ) ≤ ((2*A+2)^s.card * T^(∑ i ∈ s, (n-i))) * L := by
  classical
  have ht0 := zero_le_one.trans ht
  let f (P : ℤ[X]) (i : ↥s) := P.coeff i.val
  let V := S.image f
  let U (i : ↥s) := S.image (fun P => P.coeff i.val)
  choose g hg he using fun x : ↥V => mem_image.mp x.property
  let w (x : ↥V) (i : ↥s) : ↥(U i) := ⟨(g x).coeff i.val,mem_image_of_mem _ (hg x)⟩
  have hi : Function.Injective w := by
    intro x y heq
    apply Subtype.ext
    rw [← he, ← he]
    exact funext fun i => congrArg Subtype.val (congrFun heq i)
  have hc := Fintype.card_le_of_injective w hi
  rw [Fintype.card_pi,Fintype.card_coe] at hc
  simp only [Fintype.card_coe] at hc
  refine le_trans (exceptional_fibres S f (L := L) ?_) (mul_le_mul_of_nonneg_right ?_ hl)
  · intro b hb
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hb
    refine hf _ (filter_subset _ _) ⟨P,mem_filter.mpr ⟨hP,rfl⟩⟩ ?_
    intro Q hQ R hR i hi
    exact congrFun ((mem_filter.mp hQ).2.trans (mem_filter.mp hR).2.symm) ⟨i,hi⟩
  refine le_trans (Nat.cast_le.mpr hc) ?_
  rw [Nat.cast_prod]
  refine le_trans (b := ∏ i : ↥s, ((2*A+2)*T^(n-i.val))) ?_ ?_
  · apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    intro i _
    refine le_trans (exceptional_integer_count (U i) (R := A*T^(n-i.val)) (by positivity) ?_) ?_
    · intro a ha'
      obtain ⟨P,hP,rfl⟩ := mem_image.mp ha'
      exact h P hP i.val i.property
    linarith [one_le_pow₀ (n := n-i.val) ht]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,prod_pow_eq_pow_sum,
    ← s.sum_attach (fun i => n-i)]
  simp
end Matrices
namespace Matrices
open Polynomial Finset
set_option maxHeartbeats 1100000 in
def exceptionalMask (n : ℕ) (E : Finset ℕ) := Icc 0 (n-2) \ E
set_option maxHeartbeats 1100000 in
lemma exceptional_mask_weight {n : ℕ} (hn : 5 ≤ n) {E : Finset ℕ} (hE : E ⊆ Icc 0 (n-2)) :
    (∑ i ∈ exceptionalMask n E, (n-i)) + (∑ i ∈ E, (n-i)) = n*(n-1)/2-1+n := by
  rw [exceptionalMask,sum_sdiff hE]
  have he : (∑ i ∈ Icc 0 (n-2), (n-i)) = ∑ i ∈ Icc 2 n,i := by
    refine sum_bij (fun i _ => n-i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_Icc] at hi ⊢
      omega
    · intro i hi j hj hh
      rw [mem_Icc] at hi hj
      omega
    · intro j hj
      rw [mem_Icc] at hj
      exact ⟨n-j,mem_Icc.mpr (by omega),by omega⟩
    · intros
      rfl
  have hh : Icc 2 n = insert n (Icc 2 (n-1)) := by
    ext x; simp only [mem_Icc,mem_insert]; omega
  rw [he,hh,sum_insert (by simp;omega), ← exceptional_exponent (by omega : 2 ≤ n)]
  omega
set_option maxHeartbeats 1100000 in
structure ExceptionalCentered (n : ℕ) (A T : ℝ) (P : ℤ[X]) : Prop where
  monic : P.Monic
  degree : P.natDegree = n
  traceZero : P.coeff (n-1) = 0
  coeff : ∀ i ≤ n, |(P.coeff i:ℝ)| ≤ A*T^(n-i)
set_option maxHeartbeats 1100000 in
theorem exceptional_mask_count {n : ℕ} (hn : 5 ≤ n) {A T : ℝ} (ha : 0 ≤ A) (ht : 1 ≤ T)
    (S : Finset ℤ[X]) (h : ∀ P ∈ S, ExceptionalCentered n A T P)
    (E : Finset ℕ) (hE : E ⊆ Icc 0 (n-2)) {k : ℕ}
    (hk : n+k ≤ ∑ i ∈ E, (n-i))
    {L : ℝ} (hl : 0 ≤ L)
    (hf : ∀ U ⊆ S, U.Nonempty → (∀ P ∈ U, ∀ Q ∈ U, ∀ i ∉ E, P.coeff i = Q.coeff i) →
      (U.card:ℝ) ≤ L*T^k) :
    (S.card:ℝ) ≤ (2*A+2)^n * L * T^(n*(n-1)/2-1) := by
  classical
  have ht0 := zero_le_one.trans ht
  have hf' (U : Finset ℤ[X]) (hu : U ⊆ S) (hne : U.Nonempty)
      (hc : ∀ P ∈ U, ∀ Q ∈ U, ∀ i ∈ exceptionalMask n E, P.coeff i = Q.coeff i) :
      (U.card:ℝ) ≤ L*T^k := by
    apply hf U hu hne
    intro P hP Q hQ i hi
    have hp := h P (hu hP)
    have hq := h Q (hu hQ)
    by_cases hz : i ≤ n-2
    · exact hc P hP Q hQ i (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hz⟩,hi⟩)
    by_cases hv : i = n-1
    · rw [hv,hp.traceZero,hq.traceZero]
    by_cases hw : i = n
    · rw [hw,← hp.degree,← leadingCoeff,hp.monic.leadingCoeff,hp.degree,← hq.degree,
        ← leadingCoeff,hq.monic.leadingCoeff]
    rw [coeff_eq_zero_of_natDegree_lt (p := P) (by rw [hp.degree]; omega),
      coeff_eq_zero_of_natDegree_lt (p := Q) (by rw [hq.degree];omega)]
  have he := exceptional_mask_weight hn hE
  have hs : (exceptionalMask n E).card ≤ n := by
    refine le_trans (card_le_card (show exceptionalMask n E ⊆ Icc 0 (n-2) from sdiff_subset)) ?_
    rw [Nat.card_Icc];omega
  refine le_trans (exceptional_mask S _ ha ht (n := n) ?_ (by positivity) hf') ?_
  · intro P hP i hi
    exact (h P hP).coeff i ((mem_Icc.mp (mem_sdiff.mp hi).1).2.trans (Nat.sub_le _ _))
  rw [mul_mul_mul_comm,← pow_add]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hs) hl)
    (pow_le_pow_right₀ ht (by omega)) (by positivity) (by positivity)
end Matrices
namespace Matrices
open Polynomial Finset
variable {K : Type*} [Field K]
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalCut (P : K[X]) (l : ℕ) :=
  P-C (P.coeff 1)*X-C (P.coeff l)*X^l
set_option maxHeartbeats 1100000 in
theorem exceptional_cut_degree {n : ℕ} (p : K[X]) {l : ℕ} (hl : 1 ≤ l)
    (hu : l ≤ n) (hp : p.natDegree ≤ n) : (exceptionalCut p l).natDegree ≤ n := by
  apply (natDegree_sub_le _ _).trans
  refine max_le ((natDegree_sub_le _ _).trans (max_le hp ?_)) ?_
  · simpa using (natDegree_mul_le (p := C (p.coeff 1)) (q := X)).trans
      (show (C (p.coeff 1)).natDegree + (X : K[X]).natDegree ≤ n by simpa using hl.trans hu)
  exact natDegree_mul_le.trans (by simpa using hu)
set_option maxHeartbeats 1100000 in
theorem exceptional_cut_eq {l : ℕ} (hl : 1 < l) (p q : K[X])
    (h : ∀ i ∉ ({1,l} : Finset ℕ), p.coeff i = q.coeff i) :
    exceptionalCut p l = exceptionalCut q l := by
  ext i
  simp only [exceptionalCut,coeff_sub,coeff_C_mul,coeff_X]
  by_cases hi : i=1
  · simp [hi,hl.ne]
  by_cases hj : i=l
  · simp [hj,hl.ne]
  simp [Ne.symm hi,hj,h i (by simp [hi,hj])]
set_option maxHeartbeats 1100000 in
theorem exceptional_moving (K : Type*) [Field K] [CharZero K] {n l : ℕ} (hn : 5 ≤ n)
    (hl : l=2 ∨ l=3) {A T : ℝ} (ha : 0 ≤ A) (ht : 1 ≤ T)
    (S : Finset ℤ[X]) (h : ∀ P ∈ S, ExceptionalCentered n A T P)
    (hpair : ∀ P ∈ S, HasCriticalPair ((verticalBase P).map (algebraMap ℤ K)) l) :
    (S.card:ℝ) ≤ (2*A+2)^n * criticalPairBound n * T^(n*(n-1)/2-1) := by
  classical
  refine exceptional_mask_count hn ha ht S h {1,l} ?_ (k := 0) ?_ (Nat.cast_nonneg _) ?_
  · intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rw [mem_Icc];omega
  · rw [sum_insert (by simp;omega),sum_singleton]; omega
  intro U hu hne hc
  obtain ⟨P,hP⟩ := hne
  let f (Q : ℤ[X]) := (verticalBase Q).map (algebraMap ℤ K)
  let p := exceptionalCut (f P) l
  let v (Q : ℤ[X]) := ((f Q).coeff 1,(f Q).coeff l)
  have he (Q : ℤ[X]) (hQ : Q ∈ U) :
      exceptionalPencil p l (v Q).1 (v Q).2 = f Q := by
    have hh : p = exceptionalCut (f Q) l := by
      refine exceptional_cut_eq (by omega) _ _ ?_
      intro i hi
      simp only [f,coeff_map,verticalBase,coeff_sub,hc P hP Q hQ i hi,
        hc P hP Q hQ 0 (by simp;omega)]
    rw [hh]
    unfold v exceptionalCut exceptionalPencil
    simp only
    ring
  have hd (Q : ℤ[X]) (hQ : Q ∈ U) : (f Q).natDegree = n := by
    unfold f verticalBase
    rw [natDegree_map_eq_of_injective (show Function.Injective (algebraMap ℤ K) from Int.cast_injective),
      natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C,(h Q (hu hQ)).degree];omega),
      (h Q (hu hQ)).degree]
  have hi : Set.InjOn v U := by
    intro Q hQ R hR heq
    have hf := (he Q hQ).symm.trans (by rw [heq,he R hR] : _ = f R)
    have hv := Polynomial.map_injective (algebraMap ℤ K) Int.cast_injective hf
    exact (verticalBase_recover Q).symm.trans (by rw [hv,hc Q hQ R hR 0 (by simp;omega),verticalBase_recover])
  rw [pow_zero,mul_one,← card_image_of_injOn hi,Nat.cast_le]
  apply exceptional_pair_count p hl (by omega) (exceptional_cut_degree _ (by omega)
    (by omega) (hd P hP).le)
  intro x hx
  obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hx
  rw [he Q hQ]
  exact ⟨hd Q hQ,hpair Q (hu hQ)⟩
end Matrices
namespace Matrices
open Polynomial Finset
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 1100000 in
def rationalMask (b : Bool) : Finset ℕ := if b then {1,2} else {1,2,3}
set_option maxHeartbeats 1100000 in
def RationalCollision (K : Type*) [Field K] [CharZero K] (n : ℕ) (b : Bool) (P : ℤ[X]) : Prop :=
  ∃ (u v : K) (s t : ℤ), CriticalCollision ((verticalBase P).map (algebraMap ℤ K)) u v ∧
    (u = v ↔ b = true) ∧ (n:K)*(u+v) = s ∧ (n:K)^2*(u*v) = t
set_option maxHeartbeats 1100000 in
omit [CharZero K] in
theorem critical_swap {p : K[X]} {u v : K} (h : CriticalCollision p u v) :
    CriticalCollision p v u :=
  ⟨h.right,h.left,h.value.symm,fun he => by rw [he];exact h.repeated he.symm⟩
set_option maxHeartbeats 1100000 in
theorem critical_key_unique {n : ℕ} (hn : 5 ≤ n) {b : Bool}
    {P Q : ℤ[X]} {u v r s : K}
    (h : CriticalCollision ((verticalBase P).map (algebraMap ℤ K)) u v)
    (h' : CriticalCollision ((verticalBase Q).map (algebraMap ℤ K)) r s)
    (hb : u = v ↔ b = true) (hb' : r = s ↔ b = true)
    (hs : (n:K)*(u+v) = (n:K)*(r+s))
    (ht : b = false → (n:K)^2*(u*v) = (n:K)^2*(r*s))
    (he : ∀ i ∉ rationalMask b, P.coeff i = Q.coeff i) : P=Q := by
  classical
  have hn' : (n:K) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have heq := mul_left_cancel₀ hn' hs
  have hp : u*v = r*s := by
    cases b
    · exact mul_left_cancel₀ (pow_ne_zero _ hn') (ht rfl)
    · have h1 := hb.mpr rfl
      have h2 := hb'.mpr rfl
      subst v s
      have : u=r := by linear_combination heq / 2
      rw [this]
  have hor : (u-r)*(u-s) = 0 := by linear_combination u*heq - hp
  have hQ : CriticalCollision ((verticalBase Q).map (algebraMap ℤ K)) u v := by
    rcases mul_eq_zero.mp hor with h1|h1
    · have h2 := sub_eq_zero.mp h1
      subst r
      rw [add_left_cancel heq]
      exact h'
    have h2 := sub_eq_zero.mp h1
    subst s
    rw [add_comm r u] at heq
    rw [add_left_cancel heq]
    exact critical_swap h'
  have hc : P.coeff 0 = Q.coeff 0 := he 0 (by cases b <;> simp [rationalMask])
  have hg : verticalBase P = verticalBase Q := by
    apply Polynomial.map_injective (algebraMap ℤ K) Int.cast_injective
    refine critical_common_unique h hQ (by simp [verticalBase]) ?_
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    have hu : i ∉ rationalMask b := by
      cases b
      · rw [if_neg (mt hb.mp (by decide))] at hi
        simp [rationalMask];omega
      rw [if_pos (hb.mpr rfl)] at hi
      simp [rationalMask];omega
    simp only [coeff_sub,coeff_map,verticalBase,he i hu,hc,sub_self]
  exact (verticalBase_recover P).symm.trans (by rw [hg,hc,verticalBase_recover])
end Matrices
end
section -- DivisorBound
open Finset
namespace Matrices
set_option maxHeartbeats 1100000 in
theorem divisorBound_local {k p : ℕ} (hk : 0 < k) (hp : 2 ≤ p) (e : ℕ) :
    (e+1)^k ≤ (if p < 2^k then k^k else 1) * p^e := by
  split
  · have h : e+1 ≤ (e/k+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
    have h' : e/k + 1 ≤ p^(e/k) := Nat.lt_pow_self hp
    calc
      _ ≤ ((p^(e/k))*k)^k := Nat.pow_le_pow_left (le_trans h (Nat.mul_le_mul_right _ h')) _
      _ = k^k * p^((e/k)*k) := by rw [mul_pow, mul_comm, pow_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self e k))
  · rename_i h
    rw [one_mul]
    have h' : e+1 ≤ 2^e := Nat.lt_pow_self (by decide)
    calc
      _ ≤ (2^e)^k := Nat.pow_le_pow_left h' _
      _ = (2^k)^e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm e]
      _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt h) _
set_option maxHeartbeats 1100000 in
theorem divisorBound (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → n.divisors.card ^ k ≤ C * n := by
  refine ⟨(k^k)^(2^k), fun n hn => ?_⟩
  rw [Nat.card_divisors hn.ne', ← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < 2^k then k^k else 1) * p^(n.factorization p) := by
      exact prod_le_prod' fun p hp =>
        divisorBound_local hk (Nat.prime_of_mem_primeFactors hp).two_le _
    _ ≤ _ := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn.ne',
        ← prod_filter (fun p => p < 2^k) (fun _ => k^k), prod_const]
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right (Nat.pow_pos hk)
      apply le_trans (card_le_card (t := range (2^k)) _)
      · exact le_of_eq (card_range _)
      · intro p hp
        exact mem_range.mpr (mem_filter.mp hp).2
end Matrices
end
section -- PrescribedSubpower
namespace Matrices.Prescribed
open Finset
set_option maxHeartbeats 3000000 in
theorem subpower (b n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ {T : ℝ},2 ≤ T → ∀ {r : ℕ},r ≤ n → ∀ (m : Fin r → ℕ),
      (∀ i,0 < m i) → (∀ i,(m i : ℝ) ≤ ((2*n+1 : ℝ)*T)^(2*n*n)) →
      Real.log (2*T)^b * (∏ i,((m i).divisors.card : ℝ)^b) ≤ C*T^ε := by
  let d := 2*n*n
  obtain ⟨j,hj⟩ := exists_nat_gt (((d*n+1:ℕ):ℝ)/ε)
  have hj' : 0 < j := by exact_mod_cast (show (0:ℝ) < j from lt_of_le_of_lt (by positivity) hj)
  obtain ⟨D,hD⟩ := divisorBound (b*j+1) (by omega)
  let Y := (D:ℝ)*(2*n+1:ℝ)^d+1
  have hy : 1 ≤ Y := le_add_of_nonneg_left (by positivity)
  let L : ℝ := 2 * (Nat.factorial (b*j):ℝ)
  let C := L*Y^n+1
  have hl : 0 < L := by unfold L; positivity
  have hc : 1 ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨C,by positivity,?_⟩
  intro T ht r hr m hm hu
  have ht' : 1 ≤ T := by linarith
  have hy' : 1 ≤ Y*T^d := one_le_mul_of_one_le_of_one_le hy (one_le_pow₀ ht')
  have hf (i) : ((m i).divisors.card:ℝ)^(b*j) ≤ Y*T^d := by
    have hh : (m i).divisors.card^(b*j) ≤ D*(m i) := by
      have hh' : 0 < (m i).divisors.card := card_pos.mpr
        ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,(hm i).ne'⟩⟩
      exact (Nat.pow_le_pow_right hh' (Nat.le_succ _)).trans (hD _ (hm i))
    calc
      _ ≤ D*(m i:ℝ) := by exact_mod_cast hh
      _ ≤ D*((2*n+1:ℝ)*T)^d := mul_le_mul_of_nonneg_left (hu i) (by positivity)
      _ ≤ _ := by
        rw [mul_pow,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  have hp : (∏ i,((m i).divisors.card : ℝ)^(b*j)) ≤ (Y*T^d)^n := by
    refine (prod_le_prod (fun _ _ => by positivity) (fun i _ => hf i)).trans ?_
    rw [prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_right₀ hy' hr
  have hlog : Real.log (2*T)^(b*j) ≤ L*T := by
    have h := Real.pow_div_factorial_le_exp _ (Real.log_nonneg (show 1 ≤ 2*T by linarith)) (b*j)
    rw [Real.exp_log (by positivity)] at h
    exact ((div_le_iff₀ (by positivity)).mp h).trans_eq (by unfold L;ring)
  apply le_of_pow_le_pow_left₀ hj'.ne' (by positivity)
  rw [mul_pow,← pow_mul,← prod_pow]
  simp only [← pow_mul]
  have hlog' := Real.log_nonneg (show 1 ≤ 2*T by linarith)
  refine (mul_le_mul hlog hp (by positivity) (by positivity)).trans ?_
  rw [mul_pow,← pow_mul,mul_pow,← Real.rpow_mul_natCast (by positivity)]
  calc
    _ = L * Y^n * T^(d*n+1) := by rw [pow_succ];ring
    _ ≤ _ := by
      rw [← Real.rpow_natCast T (d*n+1)]
      exact mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ hc hj'.ne'))
        (Real.rpow_le_rpow_of_exponent_le ht' (by rw [mul_comm ε];exact ((div_lt_iff₀ he).mp hj).le))
        (by positivity) (by positivity)
end Matrices.Prescribed
end
section -- ExceptionalNorm
namespace Matrices
open Polynomial Finset
set_option maxHeartbeats 1100000 in
theorem exceptional_mv_bound {ι : Type*} (P : MvPolynomial ι ℤ)
    (n : ℕ) {A : ℝ} (ha : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∃ e : ℕ, ∀ {T : ℝ}, 1 ≤ T → ∀ v : ι → ℤ,
      (∀ i, |(v i:ℝ)| ≤ A*T^n) → |(MvPolynomial.eval v P:ℝ)| ≤ B*T^e := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨|(a:ℝ)|+1,by positivity,0,fun _ _ _ => ?_⟩
    simp
  | add p q hp hq =>
    obtain ⟨B,hb,d,hd⟩ := hp
    obtain ⟨C,hc,e,he⟩ := hq
    refine ⟨B+C,by positivity,d+e,fun {T} ht v hv => ?_⟩
    rw [map_add,Int.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add
      ((hd ht v hv).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) hb.le))
      ((he ht v hv).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) hc.le)))
  | mul_X p i hp =>
    obtain ⟨B,hb,d,hd⟩ := hp
    refine ⟨B*A+1,by positivity,d+n,fun {T} ht v hv => ?_⟩
    rw [map_mul,MvPolynomial.eval_X,Int.cast_mul,abs_mul]
    have ht0 := zero_le_one.trans ht
    refine (mul_le_mul (hd ht v hv) (hv i) (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm,pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalGeneric (n : ℕ) : (MvPolynomial (Fin (n+1)) ℤ)[X] :=
  ∑ i : Fin (n+1), C (MvPolynomial.X i) * X^i.val
set_option maxHeartbeats 1100000 in
theorem exceptionalGeneric_eval {n : ℕ} (g : ℤ[X]) (hd : g.natDegree = n) :
    (exceptionalGeneric n).map (MvPolynomial.eval (fun i => g.coeff i.val)) = g := by
  let ψ := MvPolynomial.eval (fun i : Fin (n+1) => g.coeff i.val)
  change Polynomial.mapRingHom ψ (exceptionalGeneric n) = g
  rw [exceptionalGeneric,map_sum]
  change ∑ i : Fin (n+1), (C (MvPolynomial.X i) * X^i.val).map ψ = g
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
    Polynomial.map_X,ψ,MvPolynomial.eval_X]
  rw [Fin.sum_univ_eq_sum_range (fun i => C (g.coeff i) * X^i)]
  exact (g.as_sum_range_C_mul_X_pow' (n := n+1) (by omega)).symm
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalGenericQ (n : ℕ) :=
  let P := exceptionalCritical n (exceptionalGeneric n)
  resultant P (derivative P) (n-1) (n-1-1)
set_option maxHeartbeats 1100000 in
theorem exceptionalGenericQ_eval {n : ℕ} (hn : 0 < n) (g : ℤ[X]) (hm : g.Monic)
    (hd : g.natDegree = n) :
    MvPolynomial.eval (fun i => g.coeff i.val) (exceptionalGenericQ n) =
      sieveResultant (exceptionalCritical n g) := by
  unfold exceptionalGenericQ sieveResultant
  dsimp only
  rw [← resultant_map_map,← derivative_map,exceptionalCritical_map,exceptionalGeneric_eval g hd,
    natDegree_derivative,(exceptionalCritical_int hn g hm hd).1]
set_option maxHeartbeats 1100000 in
theorem exceptional_Q_size {n : ℕ} (hn : 0 < n) {A : ℝ} (ha : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∃ e : ℕ, ∀ {T : ℝ}, 1 ≤ T → ∀ g : ℤ[X], g.Monic →
      g.natDegree = n → (∀ i ≤ n, |(g.coeff i:ℝ)| ≤ A*T^(n-i)) →
      ((sieveResultant (exceptionalCritical n g)).natAbs:ℝ) ≤ B*T^e := by
  obtain ⟨B,hb,e,he⟩ := exceptional_mv_bound (exceptionalGenericQ n) n ha
  refine ⟨B,hb,e,fun {T} ht g hm hd hc => ?_⟩
  rw [← exceptionalGenericQ_eval hn g hm hd,← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  exact he ht _ fun i => (hc i.val (by omega)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Nat.sub_le _ _)) ha)
end Matrices
namespace Matrices
open Real Polynomial
set_option maxHeartbeats 1100000 in
theorem exceptional_log_bound {e n : ℕ} (T H Y : ℝ) (ht : 2 ≤ T) (hh : 1 ≤ H)
    (hy : 0 < Y) (hu : H ≤ T^e) (hv : Y ≤ T^e) :
    ((9 * (3 + 2 * log H) + (1000*(n:ℝ)^2 + 1 + log Y / log 2)) *
       log (√H) + log 2 + log (√H + 2)) / log 2 ≤
      ((9 * (3 + 2 * e) + (1000*(n:ℝ)^2 + 1 + e)) * e + 1 + (2 + e)) *
        (log T / log 2)^2 := by
  have ht0 : 0 < T := by linarith
  have hh0 : 0 < H := by linarith
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h2' : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  let L := log T / log 2
  have hL : 1 ≤ L := (one_le_div h2).mpr (log_le_log (by norm_num) ht)
  have hL0 := zero_le_one.trans hL
  have hv' : log Y / log 2 ≤ e*L := by
    unfold L
    rw [← mul_div_assoc, ← log_pow]
    exact div_le_div_of_nonneg_right (log_le_log hy hv) h2.le
  have hh' : log H / log 2 ≤ e*L := by
    unfold L
    rw [← mul_div_assoc, ← log_pow]
    exact div_le_div_of_nonneg_right (log_le_log hh0 hu) h2.le
  have hh'' : log H ≤ e*L :=
    (le_div_self (log_nonneg hh) h2 h2').trans hh'
  have hs : √H ≤ H := (sqrt_le_iff.mpr ⟨hh0.le,by nlinarith⟩)
  have hs' : log (√H) / log 2 ≤ e*L :=
    (div_le_div_of_nonneg_right (log_le_log (by positivity) hs) h2.le).trans hh'
  have hu' : log (√H+2) / log 2 ≤ 2+e*L := by
    have hu'' := log_le_log (by positivity : 0 < √H+2) (show √H+2 ≤ 2^2*H by linarith)
    rw [log_mul (by norm_num) hh0.ne',log_pow] at hu''
    push_cast at hu''
    apply (div_le_iff₀ h2).mpr
    linarith [(div_le_iff₀ h2).mp hh']
  rw [add_div,add_div,div_self h2.ne',mul_div_assoc]
  have hs0 : 0 ≤ log (√H) / log 2 :=
    div_nonneg (log_nonneg (one_le_sqrt.mpr hh)) h2.le
  refine le_trans (b := ((9 * (3 + 2 * e) + (1000*(n:ℝ)^2 + 1 + e)) * L) *
    (e*L) + 1 + (2+e*L)) ?_ ?_
  · exact add_le_add (add_le_add_left
      (mul_le_mul (by nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr hL)])
        hs' hs0 (by positivity)) _) hu'
  change _ ≤ _ * L^2
  nlinarith [mul_nonneg (show 0 ≤ (e:ℝ) by positivity) (show 0 ≤ L^2-L by nlinarith)]
end Matrices
namespace Matrices
open Real Polynomial
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalLogConstant (n e : ℕ) : ℝ :=
  ((9 * (3 + 2 * (e:ℝ)) + (1000*(n:ℝ)^2 + 1 + e)) * e + 1 + (2 + e))
set_option maxHeartbeats 1100000 in
lemma exceptionalLogConstant_pos (n e : ℕ) : 0 < exceptionalLogConstant n e := by
  unfold exceptionalLogConstant
  positivity
set_option maxHeartbeats 1100000 in
theorem exceptional_cost_bound {P : ℤ[X]} (hq : sieveResultant P ≠ 0)
    {D c e : ℕ} (hD : 0 < D) (hc : 0 < c) {T R : ℝ} (ht : 2 ≤ T)
    (hH : (exceptionalLength R c:ℝ) ≤ T^e)
    (hv : ((D*c*P.leadingCoeff.natAbs*(sieveResultant P).natAbs:ℕ):ℝ) ≤ T^e)
    (hp : P ≠ 0) :
    exceptionalSieveCost P D c R ≤ √(exceptionalLength R c) *
      (exceptionalLogConstant P.natDegree e * (log T/log 2)^2) := by
  have hh : (1:ℝ) ≤ exceptionalLength R c := by
    exact_mod_cast (show 1 ≤ exceptionalLength R c by unfold exceptionalLength;omega)
  have hy : 0 < ((D*c*P.leadingCoeff.natAbs*(sieveResultant P).natAbs:ℕ):ℝ) := by
    have := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
    have := Int.natAbs_pos.mpr hq
    positivity
  unfold exceptionalSieveCost
  dsimp only
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (exceptional_log_bound (n := P.natDegree)
    T _ _ ht hh hy hH hv) (sqrt_nonneg _)
end Matrices
namespace Matrices
open Polynomial Finset Real
set_option maxHeartbeats 1100000 in
theorem exceptional_scale {n : ℕ} (hn : 2 ≤ n) {A : ℝ} (ha : 0 ≤ A) :
    ∃ e : ℕ, ∀ {T : ℝ}, 2 ≤ T → ∀ g : ℤ[X], g.Monic → g.natDegree = n →
      (∀ i ≤ n, |(g.coeff i:ℝ)| ≤ A*T^(n-i)) →
      ∀ a D, ExceptionalProfile n g a D →
      sieveResultant (exceptionalCritical n g) ≠ 0 →
      let P := exceptionalCritical n g
      let c := exceptionalRadical n D
      let Q := (sieveResultant P).natAbs
      (exceptionalBudget n Q:ℝ) ≤ T^e ∧ (exceptionalBudget n c:ℝ) ≤ T^e ∧
      (exceptionalLength (A*T^n) c:ℝ) ≤ T^e ∧
      ((D*c*P.leadingCoeff.natAbs*Q:ℕ):ℝ) ≤ T^e := by
  obtain ⟨B,hb,d,hd⟩ := exceptional_Q_size (n := n) (by omega) ha
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt
    (B + (exceptionalWildBound n).factorial + (2*A+2) + (n:ℝ)^n)
      (by norm_num : (1:ℝ) < 2)
  let u := k+d
  let v := k+u*n
  let e := v+u+k+u+n
  refine ⟨e,?_⟩
  intro T ht g hm hg hG a D hP hq
  let P := exceptionalCritical n g
  let Q := (sieveResultant P).natAbs
  let c := exceptionalRadical n D
  have ht1 : 1 ≤ T := by linarith
  have ht0 : 0 < T := by linarith
  have hK := hk.le.trans (pow_le_pow_left₀ (by norm_num) ht k)
  have hn0 := pow_nonneg (Nat.cast_nonneg (α := ℝ) n) n
  have hw := Nat.cast_nonneg (α := ℝ) (exceptionalWildBound n).factorial
  have hQ : (Q:ℝ) ≤ T^u := by
    refine le_trans (hd ht1 g hm hg hG) ?_
    rw [show u = k+d from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hbq : (exceptionalBudget n Q:ℝ) ≤ T^v := by
    unfold exceptionalBudget
    push_cast
    rw [show v = k+u*n from rfl, pow_add,pow_mul]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hQ n) (by positivity) (by positivity)
  have hc : c ∣ Q := Int.natCast_dvd.mp hP.obstruction
  have hq0 : 0 < Q := Int.natAbs_pos.mpr hq
  have hc' : (c:ℝ) ≤ T^u := le_trans (by exact_mod_cast Nat.le_of_dvd hq0 hc) hQ
  have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hc hq0
  have hD : (D:ℝ) ≤ T^v := le_trans (by exact_mod_cast Nat.le_of_dvd (show 0 < exceptionalBudget n Q by unfold exceptionalBudget; positivity) (hP.dvd_budget hc)) hbq
  have hbudget := hbq.trans (pow_le_pow_right₀ ht1 (by unfold e;omega : v ≤ e))
  refine ⟨hbudget,?_,?_,?_⟩
  · apply le_trans _ hbudget
    exact_mod_cast Nat.le_of_dvd (show 0 < exceptionalBudget n Q by unfold exceptionalBudget;positivity)
      (show exceptionalBudget n c ∣ exceptionalBudget n Q from
        mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd hc n))
  · have hh := exceptional_length_bound (one_le_pow₀ (n := n) ht1) ha hc0
    refine le_trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (le_min (one_le_pow₀ ht1) (by exact_mod_cast hc0))) hh) ?_
    refine le_trans (b := T^(k+n)) ?_ (pow_le_pow_right₀ ht1 (by unfold e;omega))
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · change ((D*c*P.leadingCoeff.natAbs*Q:ℕ):ℝ) ≤ T^e
    have hl : (P.leadingCoeff.natAbs:ℝ) ≤ T^k := by
      rw [(exceptionalCritical_int (by omega) g hm hg).2,Int.natAbs_pow,Int.natAbs_natCast,Nat.cast_pow]
      linarith
    push_cast
    refine le_trans (b := T^(v+u+k+u)) ?_ (pow_le_pow_right₀ ht1 (by unfold e;omega))
    rw [pow_add,pow_add,pow_add]
    gcongr
end Matrices
namespace Matrices
open Real Finset
set_option maxHeartbeats 1100000 in
theorem exceptional_subpower (b e : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ {M : ℕ}, 0 < M → (M:ℝ) ≤ T^e →
      ∀ {D : ℕ}, D ∣ M →
        (M.divisors.card:ℝ) * ((D.divisors.card:ℝ)^b * (log T/log 2)^2) ≤ C*T^ε := by
  obtain ⟨C,hc,h⟩ := Prescribed.subpower (b+2) (e+1) he
  refine ⟨C/(log 2)^2,by have := log_pos (by norm_num : (1:ℝ) < 2);positivity,?_⟩
  intro T ht M hm hu D hd
  have ht1 : 1 ≤ T := by linarith
  have ht0 : 0 < T := by linarith
  have hh : (M:ℝ) ≤ ((2*((e+1:ℕ):ℝ)+1)*T)^(2*(e+1)*(e+1)) := by
    refine hu.trans ((pow_le_pow_right₀ ht1 (by nlinarith : e ≤ 2*(e+1)*(e+1))).trans ?_)
    exact pow_le_pow_left₀ ht0.le (le_mul_of_one_le_left ht0.le (by linarith [Nat.cast_nonneg (α := ℝ) (e+1)])) _
  have hv := h ht (by omega : 1 ≤ e+1) (fun _ => M) (fun _ => hm) (fun _ => hh)
  rw [Fin.prod_univ_one] at hv
  have hcard : (1:ℝ) ≤ M.divisors.card := by
    exact_mod_cast (show 1 ≤ M.divisors.card from
      card_pos.mpr ⟨M,Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩⟩)
  have hc' : (D.divisors.card:ℝ) ≤ M.divisors.card := by
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hm.ne' hd)
  have hl : 1 ≤ log (2*T) := by
    rw [log_mul (by norm_num) ht0.ne']
    have hv := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hv
    linarith [log_le_log (by norm_num : (0:ℝ) < 2) ht]
  have hlog := log_nonneg ht1
  have hlog' := log_le_log ht0 (show T ≤ 2*T by linarith)
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (le_trans ?_ hv) (sq_nonneg _)
  rw [← mul_assoc, mul_comm _ (log T ^ 2)]
  have he1 : (M.divisors.card:ℝ) * (D.divisors.card:ℝ)^b ≤ (M.divisors.card:ℝ)^(b+2) := by
    refine le_trans ?_ (pow_le_pow_right₀ hcard (by omega : b+1 ≤ b+2))
    rw [pow_succ',mul_le_mul_iff_right₀ (by linarith : 0 < (M.divisors.card:ℝ))]
    exact pow_le_pow_left₀ (by positivity) hc' _
  exact mul_le_mul ((pow_le_pow_left₀ hlog hlog' 2).trans (pow_le_pow_right₀ hl (by omega)))
    he1 (by positivity) (by positivity)
end Matrices
namespace Matrices
open Real Polynomial Finset
set_option maxHeartbeats 1100000 in
theorem exceptional_vertical_cost {n D : ℕ} (hn : 2 ≤ n) {g : ℤ[X]} {a : ℤ}
    (hm : g.Monic) (hd : g.natDegree = n) (h : ExceptionalProfile n g a D)
    (hq : sieveResultant (exceptionalCritical n g) ≠ 0)
    {T R : ℝ} (ht : 2 ≤ T) {e : ℕ}
    (hh : (exceptionalLength R (exceptionalRadical n D):ℝ) ≤ T^e)
    (hy : ((D * exceptionalRadical n D * (exceptionalCritical n g).leadingCoeff.natAbs *
      (sieveResultant (exceptionalCritical n g)).natAbs:ℕ):ℝ) ≤ T^e) :
    verticalCost n D g R ≤ 2 * exceptionalLogConstant (n-1) e *
      ((D.divisors.card:ℝ)^(n-1) * (log T/log 2)^2) *
      √(exceptionalLength R (exceptionalRadical n D)) := by
  let c := exceptionalRadical n D
  have hc : 0 < c := prod_pos fun p hv => ((mem_exceptionalPrimes h.positive.ne').mp hv).1.pos
  have hd' := (exceptionalCritical_int (by omega) g hm hd).1
  have hp : exceptionalCritical n g ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (p := exceptionalCritical n g) (by rw [hd'];omega)
  have hs := exceptional_cost_bound hq h.positive hc ht hh hy hp
  rw [hd'] at hs
  have hl := exceptional_loss h.positive
    (show exceptionalPrimes n D ⊆ D.primeFactors from filter_subset _ _) (n-1)
  unfold verticalCost
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num))
    (by positivity)) ?_
  have hL := exceptionalLogConstant_pos (n-1) e
  have hv : ((n-1:ℕ):ℝ)^(exceptionalPrimes n D).card ≤ (D.divisors.card:ℝ)^(n-1) :=
    by exact_mod_cast hl
  refine le_trans (mul_le_mul_of_nonneg_right hv (by positivity)) ?_
  exact le_of_eq (by ring)
end Matrices
namespace Matrices
open Real Polynomial Finset
set_option maxHeartbeats 1100000 in
structure ExceptionalBox (n : ℕ) (A T : ℝ) (D : ℕ) (P : ℤ[X]) : Prop where
  primitive : ExceptionalPrimitive n D (verticalBase P) (P.coeff 0)
  coeff : ∀ i ≤ n, |(P.coeff i:ℝ)| ≤ A*T^(n-i)
  regular : sieveResultant (exceptionalCritical n (verticalBase P)) ≠ 0
set_option maxHeartbeats 1100000 in
def exceptionalLossPower (n : ℕ) := exceptionalCompletionBound n * (n-2) + (n-1)
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalLoss (n D : ℕ) (T : ℝ) :=
  (D.divisors.card:ℝ)^(exceptionalLossPower n) * (log T/log 2)^2
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalPrefixConstant (n : ℕ) (A : ℝ) :=
  √(exceptionalWildBound n) * (2*A+2)^(n-2)
set_option maxHeartbeats 1100000 in
structure ExceptionalScale (n e : ℕ) (A T : ℝ) (D : ℕ) (P : ℤ[X]) : Prop where
  qbudget : (exceptionalBudget n
    (sieveResultant (exceptionalCritical n (verticalBase P))).natAbs:ℝ) ≤ T^e
  cbudget : (exceptionalBudget n (exceptionalRadical n D):ℝ) ≤ T^e
  vertical : verticalCost n D (verticalBase P) (A*T^n) ≤ 2 * exceptionalLogConstant (n-1) e *
    ((D.divisors.card:ℝ)^(n-1) * (log T/log 2)^2) *
    √(exceptionalLength (A*T^n) (exceptionalRadical n D))
set_option maxHeartbeats 1100000 in
theorem exceptional_uniform {n : ℕ} (hn : 2 ≤ n) {A : ℝ} (ha : 0 ≤ A) :
    ∃ e : ℕ, ∀ {T : ℝ}, 2 ≤ T → ∀ {D P}, ExceptionalBox n A T D P →
      ExceptionalScale n e A T D P := by
  obtain ⟨e,he⟩ := exceptional_scale hn ha
  refine ⟨e,?_⟩
  intro T ht D P h
  have hh := h.primitive.profile hn
  have hb (i : ℕ) (hi : i ≤ n) : |((verticalBase P).coeff i:ℝ)| ≤ A*T^(n-i) := by
    by_cases hz : i = 0
    · have ht0 : 0 < T := by linarith
      rw [hz,h.primitive.2.2.1, Int.cast_zero,abs_zero]
      positivity
    simpa only [verticalBase,coeff_sub,coeff_C,if_neg hz,sub_zero] using h.coeff i hi
  obtain ⟨hu,hv,hw,hy⟩ :=
    he ht _ h.primitive.1 h.primitive.2.1 hb _ _ hh h.regular
  exact ⟨hu,hv, exceptional_vertical_cost hn h.primitive.1 h.primitive.2.1 hh h.regular ht hw hy⟩
set_option maxHeartbeats 1100000 in
theorem exceptional_small_normalized {n e D : ℕ} (hn : 2 ≤ n) {A T : ℝ}
    (ha : 0 ≤ A) (ht : 2 ≤ T) (S : Finset ℤ[X]) (hs : S.Nonempty)
    (h : ∀ P ∈ S, ExceptionalBox n A T D P)
    (hu : ∀ P ∈ S, ExceptionalScale n e A T D P)
    (hc : (exceptionalRadical n D:ℝ) ≤ T^(n-1)) :
    (S.card:ℝ) * √D ≤ exceptionalPrefixConstant n A *
      (2 * exceptionalLogConstant (n-1) e) * exceptionalLoss n D T *
        T^(n*(n-1)/2-1) * √(exceptionalLength (A*T^n) (exceptionalRadical n D)) := by
  have ht1 : 1 ≤ T := by linarith
  obtain ⟨P,hP,hv⟩ := exceptional_fixed hn (fun i => A*T^i) S hs
    (fun p hp => (h p hp).primitive)
    (fun p hp j hj => by
      have hh := (h p hp).coeff (n-j) (Nat.sub_le _ _)
      rwa [Nat.sub_sub_self (mem_Icc.mp hj).2] at hh)
    (fun p hp => (h p hp).regular)
  have hr := exceptional_prefix_budget hn ((h P hP).primitive.profile hn) ht1 ha hc
  have hx := (hu P hP).vertical
  have hL := exceptionalLogConstant_pos (n-1) e
  have hv' := hv.trans (mul_le_mul_of_nonneg_left hx
    (prod_nonneg fun i _ => by unfold exceptionalPrefixCost; positivity))
  refine le_trans (mul_le_mul_of_nonneg_right hv' (sqrt_nonneg _)) ?_
  rw [mul_right_comm]
  refine le_trans (mul_le_mul_of_nonneg_right hr (by positivity)) ?_
  unfold exceptionalPrefixConstant exceptionalLoss exceptionalLossPower
  rw [mul_pow,← pow_mul,pow_add]
  exact le_of_eq (by ring)
end Matrices
namespace Matrices
open Finset Polynomial Real
set_option maxHeartbeats 1100000 in
theorem exceptional_budget_sum {n e : ℕ} {ε C : ℝ} (hC : 0 < C)
    (hu : ∀ {T : ℝ}, 2 ≤ T → ∀ {M : ℕ}, 0 < M → (M:ℝ) ≤ T^e →
      ∀ {D : ℕ}, D ∣ M → (M.divisors.card:ℝ) * exceptionalLoss n D T ≤ C*T^ε)
    {T : ℝ} (ht : 2 ≤ T) {M : ℕ} (hm : 0 < M) (he : (M:ℝ) ≤ T^e)
    (S : Finset ℤ[X]) (v : ℤ[X] → ℕ) (h : ∀ P ∈ S, v P ∣ M)
    {B : ℝ} (hb : 0 ≤ B)
    (hD : ∀ A ⊆ S, A.Nonempty → ∀ D, (∀ P ∈ A, v P = D) →
      (A.card:ℝ) ≤ B * exceptionalLoss n D T) :
    (S.card:ℝ) ≤ B * (C*T^ε) := by
  classical
  have ht0 : 0 < T := by linarith
  have hs : S.image v ⊆ M.divisors := by
    intro D hd
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨h P hP,hm.ne'⟩
  have hh : 0 < (M.divisors.card:ℝ) := by
    exact_mod_cast card_pos.mpr ⟨M,Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩⟩
  refine (exceptional_fibres S v (L := B*(C*T^ε)/M.divisors.card) ?_).trans ?_
  · intro D hd
    obtain ⟨P,hP,heq⟩ := mem_image.mp hd
    refine le_trans (hD _ (filter_subset _ _) ⟨P,mem_filter.mpr ⟨hP,heq⟩⟩ D
      (fun p hp => (mem_filter.mp hp).2)) ?_
    rw [le_div_iff₀ hh,mul_assoc,mul_comm (exceptionalLoss _ _ _)]
    exact mul_le_mul_of_nonneg_left (hu ht hm he (heq ▸ h P hP)) hb
  · have hh' : ((S.image v).card:ℝ) ≤ M.divisors.card := by exact_mod_cast card_le_card hs
    refine (mul_le_mul_of_nonneg_right hh' (by positivity)).trans_eq ?_
    rw [mul_div_cancel₀ _ hh.ne']
set_option maxHeartbeats 1100000 in
lemma exceptional_small_length {T A : ℝ} {n c : ℕ} (_hn : 2 ≤ n) (ha : 0 ≤ A)
    (ht : 1 ≤ T) (hc : 0 < c) (hu : (c:ℝ) ≤ T^(n-1)) :
    √(exceptionalLength (A*T^n) c) * √c ≤ √(2*A+2) * √(T^n) := by
  rw [← sqrt_mul (by positivity),← sqrt_mul (by positivity)]
  have he := exceptional_length_bound (one_le_pow₀ (n := n) ht) ha hc
  rw [min_eq_right (hu.trans (pow_le_pow_right₀ ht (by omega)))] at he
  exact sqrt_le_sqrt he
set_option maxHeartbeats 1100000 in
lemma exceptional_large_length {T A : ℝ} {n c : ℕ} (hn : 2 ≤ n) (ha : 0 ≤ A)
    (ht : 1 ≤ T) (hc : 0 < c) (hu : T^(n-1) ≤ (c:ℝ)) :
    √(exceptionalLength (A*T^n) c) ≤ √(2*A+2) * √T := by
  have ht0 := zero_lt_one.trans_le ht
  rw [← sqrt_mul (by positivity)]
  apply sqrt_le_sqrt
  apply le_of_mul_le_mul_right _ (pow_pos ht0 (n-1))
  have he := exceptional_length_bound (one_le_pow₀ (n := n) ht) ha hc
  refine le_trans (mul_le_mul_of_nonneg_left
    (le_min (pow_le_pow_right₀ ht (by omega : n-1 ≤ n)) hu) (Nat.cast_nonneg _)) ?_
  rw [mul_assoc, ← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact he
end Matrices
end
section -- ExceptionalRegularBox
namespace Matrices
open Real Polynomial Finset
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalSmallCost (n e : ℕ) (A T : ℝ) :=
  exceptionalPrefixConstant n A * (2 * exceptionalLogConstant (n-1) e) *
    T^(n*(n-1)/2-1) * (√(2*A+2) * √(T^n))
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalLargeCost (n e : ℕ) (A T : ℝ) :=
  2 * exceptionalLogConstant (n-1) e * (√(2*A+2) * √T)
set_option maxHeartbeats 1100000 in
theorem exceptional_small_fibre {n e D : ℕ} (hn : 2 ≤ n) {A T X : ℝ}
    (ha : 0 ≤ A) (ht : 2 ≤ T) (S : Finset ℤ[X]) (hs : S.Nonempty)
    (h : ∀ P ∈ S, ExceptionalBox n A T D P)
    (hu : ∀ P ∈ S, ExceptionalScale n e A T D P)
    (hc : (exceptionalRadical n D:ℝ) ≤ T^(n-1))
    (hx : 0 < X) (hD : X ≤ √D) :
    (S.card:ℝ) ≤ (exceptionalSmallCost n e A T / (X*√(exceptionalRadical n D))) *
      exceptionalLoss n D T := by
  obtain ⟨P,hP⟩ := hs
  have ht1 : 1 ≤ T := by linarith
  have ht0 : 0 < T := by linarith
  have hr := (h P hP).primitive.profile hn
  have hc' : 0 < exceptionalRadical n D :=
    prod_pos fun p hv => ((mem_exceptionalPrimes hr.positive.ne').mp hv).1.pos
  have hv := exceptional_small_normalized hn ha ht S ⟨P,hP⟩ h hu hc
  have hl := exceptional_small_length hn ha ht1 hc' hc
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity),← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans hv) (sqrt_nonneg _)) ?_
  rw [mul_assoc]
  have hL := exceptionalLogConstant_pos (n-1) e
  refine le_trans (mul_le_mul_of_nonneg_left hl ?_) ?_
  · unfold exceptionalPrefixConstant exceptionalLoss
    positivity
  unfold exceptionalSmallCost
  exact le_of_eq (by ring)
set_option maxHeartbeats 1100000 in
theorem exceptional_large_fibre {n e D : ℕ} (hn : 2 ≤ n) {A T : ℝ}
    (ha : 0 ≤ A) (ht : 2 ≤ T) (S : Finset ℤ[X]) (hs : S.Nonempty)
    (h : ∀ P ∈ S, ExceptionalBox n A T D P)
    (hu : ∀ P ∈ S, ExceptionalScale n e A T D P)
    (hc : T^(n-1) ≤ (exceptionalRadical n D:ℝ))
    (g : ℤ[X]) (hg : ∀ P ∈ S, verticalBase P = g) :
    (S.card:ℝ) ≤ exceptionalLargeCost n e A T * exceptionalLoss n D T := by
  obtain ⟨P,hP⟩ := hs
  have ht1 : 1 ≤ T := by linarith
  have hr := (h P hP).primitive.profile hn
  have hc' : 0 < exceptionalRadical n D :=
    prod_pos fun p hv => ((mem_exceptionalPrimes hr.positive.ne').mp hv).1.pos
  have hv (Q : ℤ[X]) (hQ : Q ∈ S) : verticalBase Q = verticalBase P :=
    (hg Q hQ).trans (hg P hP).symm
  have hh := exceptional_vertical_count hn (R := A*T^n) S (verticalBase P)
    (fun Q hQ => by rw [← hv Q hQ]; exact (h Q hQ).primitive)
    hv (fun Q hQ => by simpa using (h Q hQ).coeff 0 (Nat.zero_le _))
    (h P hP).regular ⟨P,hP⟩
  have hl := exceptional_large_length hn ha ht1 hc' hc
  have hL := exceptionalLogConstant_pos (n-1) e
  have hm : (1:ℝ) ≤ D.divisors.card := by
    exact_mod_cast (show 1 ≤ D.divisors.card from
      card_pos.mpr ⟨D,Nat.mem_divisors.mpr ⟨dvd_refl _,hr.positive.ne'⟩⟩)
  refine (hh.trans (hu P hP).vertical).trans ?_
  unfold exceptionalLargeCost exceptionalLoss
  rw [mul_right_comm _ (√(2*A+2) * √T)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (by unfold exceptionalLossPower;omega))
      (sq_nonneg _)) (by positivity)) hl (by positivity) (by positivity)
end Matrices
namespace Matrices
open Real Polynomial Finset
set_option maxHeartbeats 1100000 in
structure ExceptionalConstants (n e : ℕ) (A ε C : ℝ) : Prop where
  positive : 0 < C
  scale : ∀ {T : ℝ}, 2 ≤ T → ∀ {D P}, ExceptionalBox n A T D P → ExceptionalScale n e A T D P
  loss : ∀ {T : ℝ}, 2 ≤ T → ∀ {M : ℕ}, 0 < M → (M:ℝ) ≤ T^e →
    ∀ {D : ℕ}, D ∣ M → (M.divisors.card:ℝ) * exceptionalLoss n D T ≤ C*T^ε
set_option maxHeartbeats 1100000 in
theorem exceptional_constants {n : ℕ} (hn : 2 ≤ n) {A ε : ℝ} (ha : 0 ≤ A) (he : 0 < ε) :
    ∃ (e : ℕ) (C : ℝ), ExceptionalConstants n e A ε C := by
  obtain ⟨e,hs⟩ := exceptional_uniform hn ha
  obtain ⟨C,hC,hu⟩ := exceptional_subpower (exceptionalLossPower n) e he
  exact ⟨e,C,hC,hs,hu⟩
set_option maxHeartbeats 1100000 in
theorem exceptional_small_bucket {n e : ℕ} (hn : 2 ≤ n) {A T X C ε : ℝ}
    (hc : ExceptionalConstants n e A ε C) (ha : 0 ≤ A) (ht : 2 ≤ T) (hx : 0 < X)
    (S : Finset ℤ[X]) (v : ℤ[X] → ℕ)
    (h : ∀ P ∈ S, ExceptionalBox n A T (v P) P)
    (hD : ∀ P ∈ S, X ≤ √(v P))
    {c : ℕ} (hr : ∀ P ∈ S, exceptionalRadical n (v P) = c)
    (hl : (c:ℝ) ≤ T^(n-1)) :
    (S.card:ℝ) ≤ (exceptionalSmallCost n e A T / (X*√c)) * (C*T^ε) := by
  have ht0 : 0 < T := by linarith
  have hL := exceptionalLogConstant_pos (n-1) e
  have hC := hc.positive
  have hb : 0 ≤ exceptionalSmallCost n e A T / (X*√c) := by
    unfold exceptionalSmallCost exceptionalPrefixConstant
    positivity
  rcases S.eq_empty_or_nonempty with hS|⟨P,hP⟩
  · rw [hS,card_empty,Nat.cast_zero]; positivity
  have hh := (h P hP).primitive.profile hn
  have hp : 0 < c := by
    rw [← hr P hP]
    exact prod_pos fun p hv => ((mem_exceptionalPrimes hh.positive.ne').mp hv).1.pos
  have hs := (hc.scale ht (h P hP)).cbudget
  rw [hr P hP] at hs
  refine exceptional_budget_sum hC hc.loss ht
    (by unfold exceptionalBudget; positivity) hs S v ?_ hb ?_
  · intro Q hQ
    exact ((h Q hQ).primitive.profile hn).dvd_budget (dvd_of_eq (hr Q hQ))
  intro B hB hne D hD'
  obtain ⟨Q,hQ⟩ := hne
  have hEq : exceptionalRadical n D = c := by rw [← hD' Q hQ]; exact hr Q (hB hQ)
  have h' (R : ℤ[X]) (hR : R ∈ B) : ExceptionalBox n A T D R := hD' R hR ▸ h R (hB hR)
  rw [← hEq]
  exact exceptional_small_fibre hn ha ht B ⟨Q,hQ⟩ h' (fun R hR => hc.scale ht (h' R hR))
    (hEq.symm ▸ hl) hx (hD' Q hQ ▸ hD Q (hB hQ))
set_option maxHeartbeats 1100000 in
theorem exceptional_large_bucket {n e : ℕ} (hn : 2 ≤ n) {A T C ε : ℝ}
    (hc : ExceptionalConstants n e A ε C) (ha : 0 ≤ A) (ht : 2 ≤ T)
    (S : Finset ℤ[X]) (v : ℤ[X] → ℕ)
    (h : ∀ P ∈ S, ExceptionalBox n A T (v P) P)
    (hl : ∀ P ∈ S, T^(n-1) ≤ (exceptionalRadical n (v P):ℝ))
    (g : ℤ[X]) (hg : ∀ P ∈ S, verticalBase P = g) :
    (S.card:ℝ) ≤ exceptionalLargeCost n e A T * (C*T^ε) := by
  have ht0 : 0 < T := by linarith
  have hL := exceptionalLogConstant_pos (n-1) e
  have hC := hc.positive
  have hb : 0 ≤ exceptionalLargeCost n e A T := by unfold exceptionalLargeCost;positivity
  rcases S.eq_empty_or_nonempty with hS|⟨P,hP⟩
  · rw [hS,card_empty,Nat.cast_zero]; positivity
  have hs := (hc.scale ht (h P hP)).qbudget
  have hq := Int.natAbs_pos.mpr (h P hP).regular
  rw [hg P hP] at hs hq
  refine exceptional_budget_sum hC hc.loss ht
    (by unfold exceptionalBudget; positivity) hs S v ?_ hb ?_
  · intro Q hQ
    have hu := ((h Q hQ).primitive.profile hn).mem_Q_budget (h Q hQ).regular
    rw [hg Q hQ] at hu
    exact (Nat.mem_divisors.mp hu).1
  intro B hB hne D hD'
  obtain ⟨Q,hQ⟩ := hne
  have h' (R : ℤ[X]) (hR : R ∈ B) : ExceptionalBox n A T D R := hD' R hR ▸ h R (hB hR)
  exact exceptional_large_fibre hn ha ht B ⟨Q,hQ⟩ h' (fun R hR => hc.scale ht (h' R hR))
    (hD' Q hQ ▸ hl Q (hB hQ)) g (fun R hR => hg R (hB hR))
end Matrices
namespace Matrices
open Real Polynomial Finset
set_option maxHeartbeats 1100000 in
lemma exceptional_sqrt_sum (N : ℕ) :
    (∑ j ∈ Icc 1 N, 1/√(j:ℝ)) ≤ 2*√(N:ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hp : (0:ℝ) < (↑(N+1:ℕ):ℝ) := by positivity
    have hs : √(N:ℝ) ≤ √((N+1:ℕ):ℝ) := sqrt_le_sqrt (by exact_mod_cast Nat.le_succ N)
    have hh : 1/√((N+1:ℕ):ℝ) ≤ 2*√((N+1:ℕ):ℝ)-2*√(N:ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have he := sq_sqrt hp.le
      have hv := sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
      push_cast at *
      nlinarith [sq_nonneg (√((N:ℝ)+1)-√(N:ℝ))]
    linarith
set_option maxHeartbeats 1100000 in
lemma exceptional_vertical_card {n : ℕ} (hn : 2 ≤ n) {A T : ℝ} (ha : 0 ≤ A)
    (ht : 1 ≤ T) (S : Finset ℤ[X]) (v : ℤ[X] → ℕ)
    (h : ∀ P ∈ S, ExceptionalBox n A T (v P) P) :
    ((S.image verticalBase).card:ℝ) ≤ (2*A+2)^(n-2) * T^(n*(n-1)/2-1) := by
  classical
  have ht0 := zero_le_one.trans ht
  have hg (g : ℤ[X]) (hg : g ∈ S.image verticalBase) :
      g.Monic ∧ g.natDegree = n ∧ g.coeff 0 = 0 ∧ g.coeff (n-1) = 0 ∧
        ∀ j < n, |(g.coeff (n-j):ℝ)| ≤ A*T^j := by
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hg
    obtain ⟨hm,hd,hz,ht,_⟩ := (h P hP).primitive
    refine ⟨hm,hd,hz,ht,fun j hj => ?_⟩
    have hh := (h P hP).coeff (n-j) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hj.le] at hh
    simpa only [verticalBase,coeff_sub,coeff_C,if_neg (by omega : n-j ≠ 0),sub_zero] using hh
  let B (i : ℕ) := (2*A+2)*T^i
  have hB (i : ℕ) : 0 ≤ B i := by unfold B;positivity
  have he : (∏ i ∈ Icc 2 (n-1), B i)*1 = (2*A+2)^(n-2) * T^(n*(n-1)/2-1) := by
    unfold B
    rw [mul_one, prod_mul_distrib,prod_const,Nat.card_Icc,prod_pow_eq_pow_sum,
      Nat.sub_add_cancel (by omega : 1 ≤ n),← exceptional_exponent hn, Nat.add_sub_cancel]
  rw [← he]
  refine exceptional_prefix_count _ B hB zero_le_one ?_ ?_ 2 le_rfl hn _ (Subset.refl _) ?_
  · intro j _ hj U hu _
    have hh := exceptional_choices (c := 1) (by omega) (R := A*T^j)
      (U.image fun g => g.coeff (n-j)) (by
        intro z hz
        obtain ⟨g,hg',rfl⟩ := mem_image.mp hz
        exact (hg g (hu hg')).2.2.2.2 j hj)
    have hlen := exceptional_length_bound (one_le_pow₀ (n := j) ht) ha (Nat.zero_lt_one)
    rw [Nat.cast_one,min_eq_right (one_le_pow₀ ht),mul_one] at hlen
    refine hh.trans (le_trans ?_ hlen)
    exact mul_le_of_le_one_left (by positivity)
      (by exact_mod_cast card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _))
  · intro U hu hc
    apply Nat.cast_le_one.mpr
    refine card_le_one.mpr fun g h1 f h2 => ?_
    have he := verticalBase_eq g f (hg g (hu h1)).2.1 (hg f (hu h2)).2.1 (hc g h1 f h2)
    simpa [verticalBase,(hg g (hu h1)).2.2.1,(hg f (hu h2)).2.2.1] using he
  intro g h1 f h2 k hk
  obtain ⟨hm,hd,_,ht',_⟩ := hg g h1
  obtain ⟨hm',hd',_,ht'',_⟩ := hg f h2
  interval_cases k
  · rw [Nat.sub_zero, ← hd, ← leadingCoeff,hm.leadingCoeff,hd,← hd',← leadingCoeff,hm'.leadingCoeff]
  · exact ht'.trans ht''.symm
end Matrices
namespace Matrices
open Real Polynomial Finset
set_option maxHeartbeats 1100000 in
theorem exceptional_small_count {n e : ℕ} (hn : 2 ≤ n) {A T C ε δ : ℝ}
    (hc : ExceptionalConstants n e A ε C) (ha : 0 ≤ A) (ht : 2 ≤ T) (hδ : 0 < δ)
    (S : Finset ℤ[X]) (v : ℤ[X] → ℕ)
    (h : ∀ P ∈ S, ExceptionalBox n A T (v P) P)
    (hD : ∀ P ∈ S, δ*T^(n-1) ≤ √(v P))
    (hl : ∀ P ∈ S, (exceptionalRadical n (v P):ℝ) ≤ T^(n-1)) :
    (S.card:ℝ) ≤
      (exceptionalPrefixConstant n A * (2 * exceptionalLogConstant (n-1) e) *
        √(2*A+2) * (2*C)/δ) * (T^(n*(n-1)/2-1) * √T * T^ε) := by
  classical
  have ht0 : 0 < T := by linarith
  have hL := exceptionalLogConstant_pos (n-1) e
  have hC := hc.positive
  let c (P : ℤ[X]) := exceptionalRadical n (v P)
  let N := ⌊T^(n-1)⌋₊
  let W := (exceptionalSmallCost n e A T / (δ*T^(n-1))) * (C*T^ε)
  have hw : 0 ≤ W := by unfold W exceptionalSmallCost exceptionalPrefixConstant; positivity
  have hs : ∀ P ∈ S, c P ∈ Icc 1 N := by
    intro P hP
    have hh := (h P hP).primitive.profile hn
    exact mem_Icc.mpr ⟨prod_pos fun p hv =>
      ((mem_exceptionalPrimes hh.positive.ne').mp hv).1.pos,Nat.le_floor (hl P hP)⟩
  have he := sum_fiberwise_of_maps_to (s := S) (t := Icc 1 N)
    (g := c) hs (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [← he]
  refine le_trans (b := ∑ j ∈ Icc 1 N, W * (1/√(j:ℝ))) ?_ ?_
  · apply sum_le_sum
    intro j hj
    have hu : (j:ℝ) ≤ T^(n-1) :=
      (Nat.cast_le.mpr (mem_Icc.mp hj).2).trans (Nat.floor_le (by positivity))
    refine le_trans (exceptional_small_bucket hn hc ha ht (by positivity : 0 < δ*T^(n-1))
      _ v (fun p hp => h p (mem_filter.mp hp).1) (fun p hp => hD p (mem_filter.mp hp).1)
      (fun p hp => (mem_filter.mp hp).2) hu) ?_
    unfold W
    exact le_of_eq (by ring)
  rw [← mul_sum]
  have hN : (N:ℝ) ≤ T^(n-1) := Nat.floor_le (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left ((exceptional_sqrt_sum N).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hN) (by norm_num))) hw) ?_
  have hpow : √(T^n) = √T * √(T^(n-1)) := by
    rw [← sqrt_mul ht0.le,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)]
  unfold W exceptionalSmallCost
  rw [hpow]
  have heq := sq_sqrt (show 0 ≤ T^(n-1) by positivity)
  apply le_of_eq
  field_simp
  ring_nf
  all_goals rw [heq]
set_option maxHeartbeats 1100000 in
theorem exceptional_large_count {n e : ℕ} (hn : 2 ≤ n) {A T C ε : ℝ}
    (hc : ExceptionalConstants n e A ε C) (ha : 0 ≤ A) (ht : 2 ≤ T)
    (S : Finset ℤ[X]) (v : ℤ[X] → ℕ)
    (h : ∀ P ∈ S, ExceptionalBox n A T (v P) P)
    (hl : ∀ P ∈ S, T^(n-1) ≤ (exceptionalRadical n (v P):ℝ)) :
    (S.card:ℝ) ≤
      ((2*A+2)^(n-2) * (2 * exceptionalLogConstant (n-1) e) * √(2*A+2) * C) *
        (T^(n*(n-1)/2-1) * √T * T^ε) := by
  classical
  have ht0 : 0 < T := by linarith
  have hL := exceptionalLogConstant_pos (n-1) e
  have hC := hc.positive
  refine le_trans (exceptional_fibres S verticalBase
    (L := exceptionalLargeCost n e A T * (C*T^ε)) ?_) ?_
  · intro g _
    exact exceptional_large_bucket hn hc ha ht _ v
      (fun p hp => h p (mem_filter.mp hp).1) (fun p hp => hl p (mem_filter.mp hp).1)
      g (fun p hp => (mem_filter.mp hp).2)
  refine le_trans (mul_le_mul_of_nonneg_right
    (exceptional_vertical_card hn ha (by linarith : 1 ≤ T) S v h)
    (by unfold exceptionalLargeCost; positivity)) ?_
  unfold exceptionalLargeCost
  exact le_of_eq (by ring)
end Matrices
namespace Matrices
open Real Polynomial Finset
set_option maxHeartbeats 1100000 in
theorem exceptional_regular_box {n : ℕ} (hn : 2 ≤ n) {A ε δ : ℝ} (ha : 0 ≤ A)
    (he : 0 < ε) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ S : Finset ℤ[X],
      (∀ P ∈ S, ∃ D, ExceptionalBox n A T D P ∧ δ*T^(n-1) ≤ √D) →
      (S.card:ℝ) ≤ B * T^((n:ℝ)*(n-1)/2-1/2+ε) := by
  classical
  obtain ⟨e,C,hc⟩ := exceptional_constants hn ha he
  let U := exceptionalPrefixConstant n A * (2 * exceptionalLogConstant (n-1) e) *
    √(2*A+2) * (2*C)/δ
  let V := (2*A+2)^(n-2) * (2 * exceptionalLogConstant (n-1) e) * √(2*A+2) * C
  have hL := exceptionalLogConstant_pos (n-1) e
  have hC := hc.positive
  have hu : 0 ≤ U := by unfold U exceptionalPrefixConstant; positivity
  have hv : 0 < V := by unfold V; positivity
  refine ⟨U+V,by positivity,?_⟩
  intro T ht S h
  have ht0 : 0 < T := by linarith
  choose! v hb hd using h
  let small (P : ℤ[X]) := (exceptionalRadical n (v P):ℝ) ≤ T^(n-1)
  have hsmall := exceptional_small_count hn hc ha ht hδ (S.filter small) v
    (fun P hp => hb P (mem_filter.mp hp).1) (fun P hp => hd P (mem_filter.mp hp).1)
    (fun _ hp => (mem_filter.mp hp).2)
  have hlarge := exceptional_large_count hn hc ha ht (S.filter fun P => ¬ small P) v
    (fun P hp => hb P (mem_filter.mp hp).1) (fun _ hp => le_of_not_ge (mem_filter.mp hp).2)
  have hh := add_le_add hsmall hlarge
  rw [← Nat.cast_add,card_filter_add_card_filter_not,← add_mul] at hh
  have hexp : ((n*(n-1)/2-1:ℕ):ℝ)+1/2+ε = (n:ℝ)*(n-1)/2-1/2+ε := by
    have hne : 1 ≤ n*(n-1)/2 := by rw [← exceptional_exponent hn];omega
    rw [Nat.cast_sub hne,Nat.cast_div n.even_mul_pred_self.two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  rw [← hexp,Real.rpow_add ht0,Real.rpow_add ht0, Real.rpow_natCast,← Real.sqrt_eq_rpow]
  exact hh
end Matrices
end
section -- ExceptionalCentered
namespace Matrices
open Polynomial Finset
set_option maxHeartbeats 1100000 in
noncomputable def criticalRationalConstant (n : ℕ) (A : ℝ) :=
  (2*(n*(exceptionalRadius n A + exceptionalRadius n A))+2) *
  (2*((n:ℝ)^2*exceptionalRadius n A^2)+2)
set_option maxHeartbeats 1100000 in
theorem ExceptionalCentered.base {n : ℕ} (hn : 5 ≤ n) {A T : ℝ} (ha : 0 ≤ A)
    (ht : 1 ≤ T) {P : ℤ[X]} (h : ExceptionalCentered n A T P) :
    (verticalBase P).Monic ∧ (verticalBase P).natDegree = n ∧
    ∀ i ≤ n, |((verticalBase P).coeff i:ℝ)| ≤ A*T^(n-i) := by
  have hc : (C (P.coeff 0)).natDegree < P.natDegree := by rw [natDegree_C,h.degree]; omega
  refine ⟨?_,(natDegree_sub_eq_left_of_natDegree_lt hc).trans h.degree,?_⟩
  · rw [verticalBase,Monic,leadingCoeff_sub_of_degree_lt (degree_lt_degree hc),h.monic.leadingCoeff]
  intro i hi
  by_cases hz : i = 0
  · have := zero_le_one.trans ht
    simpa [verticalBase,hz] using (show 0 ≤ A*T^n by positivity)
  simpa only [verticalBase, coeff_sub,coeff_C,if_neg hz,sub_zero] using h.coeff i hi
set_option maxHeartbeats 1100000 in
theorem exceptional_rational_count {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (φ : K →ₐ[ℚ] ℂ) {n : ℕ} (hn : 5 ≤ n)
    {A T : ℝ} (ha : 0 ≤ A) (ht : 1 ≤ T)
    (S : Finset ℤ[X]) (h : ∀ P ∈ S, ExceptionalCentered n A T P)
    (b : Bool) (hc : ∀ P ∈ S, RationalCollision K n b P) :
    (S.card:ℝ) ≤ (2*A+2)^n * criticalRationalConstant n A * T^(n*(n-1)/2-1) := by
  classical
  have ht0 := zero_le_one.trans ht
  let R := exceptionalRadius n A
  let L : ℝ := n*(R+R)
  let M : ℝ := (n:ℝ)^2*R^2
  have hR : 0 ≤ R := by unfold R exceptionalRadius; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  let d : ℕ := if b then 0 else 2
  refine exceptional_mask_count hn ha ht S h (rationalMask b) ?_ (k := 1+d) ?_
    (by change 0 ≤ (2*L+2)*(2*M+2); positivity) ?_
  · intro j hj
    rw [mem_Icc]
    cases b <;> simp [rationalMask] at hj <;> omega
  · cases b <;> simp [rationalMask,d] <;> omega
  intro U hu _ he
  choose u v s t hz hb hs ht' using fun P : ↥U => hc P (hu P.property)
  let w (P : ↥U) : ℤ := if b then 0 else t P
  let f (P : ↥U) := (s P,w P)
  have hi : Function.Injective f := by
    intro P Q heq
    have hs' : s P = s Q := congrArg Prod.fst heq
    have hw : w P = w Q := congrArg Prod.snd heq
    apply Subtype.ext
    apply critical_key_unique hn (hz P) (hz Q) (hb P) (hb Q) (by rw [hs,hs,hs']) _
      (he P P.property Q Q.property)
    intro hfalse
    simp [w,hfalse] at hw
    rw [ht',ht',hw]
  have hsize (P : ↥U) : ‖φ (u P)‖ ≤ R*T ∧ ‖φ (v P)‖ ≤ R*T := by
    obtain ⟨hm,hd,hc'⟩ := (h P (hu P.property)).base hn ha ht
    exact ⟨exceptional_critical_size φ (by omega : 2 ≤ n) _ hm hd ha ht hc' (hz P).left,
      exceptional_critical_size φ (by omega : 2 ≤ n) _ hm hd ha ht hc' (hz P).right⟩
  have h1 : ((univ.image s).card:ℝ) ≤ (2*L+2)*T := by
    refine le_trans (exceptional_integer_count _ (mul_nonneg hL ht0) ?_) (by linarith)
    intro z hZ
    obtain ⟨P,_,rfl⟩ := mem_image.mp hZ
    have hv := congrArg φ (hs P)
    rw [map_mul,map_natCast,map_add,map_intCast] at hv
    rw [← Complex.norm_intCast,← hv,norm_mul,Complex.norm_natCast]
    unfold L
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hsize P).1
      (hsize P).2)) (Nat.cast_nonneg _)).trans_eq (by ring)
  have h2 : ((univ.image w).card:ℝ) ≤ (2*M+2)*T^d := by
    refine le_trans (exceptional_integer_count _ (mul_nonneg hM (pow_nonneg ht0 d)) ?_)
      (by linarith [one_le_pow₀ (n := d) ht])
    intro z hZ
    obtain ⟨P,_,rfl⟩ := mem_image.mp hZ
    cases b
    · have hv := congrArg φ (ht' P)
      rw [map_mul,map_pow,map_natCast,map_mul,map_intCast] at hv
      change |(t P:ℝ)| ≤ M*T^2
      rw [← Complex.norm_intCast,← hv,norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
      unfold M
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (hsize P).1 (hsize P).2 (norm_nonneg _)
        (by positivity)) (by positivity)).trans_eq (by ring)
    simp [w,d,hM]
  have hv : univ.image f ⊆ (univ.image s) ×ˢ (univ.image w) := by
    intro z hZ
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hZ
    exact mem_product.mpr ⟨mem_image_of_mem _ hP,mem_image_of_mem _ hP⟩
  have he' := card_le_card hv
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe,card_product] at he'
  refine le_trans (Nat.cast_le.mpr he') ?_
  rw [Nat.cast_mul]
  refine le_trans (mul_le_mul h1 h2 (Nat.cast_nonneg _) (mul_nonneg (by positivity) ht0)) ?_
  change _ ≤ (2*L+2)*(2*M+2)*T^(1+d)
  exact le_of_eq (by rw [pow_add,pow_one];ring)
end Matrices
namespace Matrices
open Polynomial Finset
set_option maxHeartbeats 1100000 in
theorem exceptional_degenerate_box {n : ℕ} (hn : 5 ≤ n) {A : ℝ} (ha : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ {T : ℝ}, 1 ≤ T → ∀ S : Finset ℤ[X],
      (∀ P ∈ S, ExceptionalCentered n A T P) →
      (∀ P ∈ S, sieveResultant (exceptionalCritical n (verticalBase P)) = 0) →
      (S.card:ℝ) ≤ B*T^(n*(n-1)/2-1) := by
  classical
  let K := AlgebraicClosure ℚ
  letI : Algebra.IsAlgebraic ℚ K := AlgebraicClosure.isAlgebraic ℚ
  haveI : IsAlgClosure ℚ K := ⟨AlgebraicClosure.isAlgClosed ℚ, AlgebraicClosure.isAlgebraic ℚ⟩
  haveI : IsGalois ℚ K := IsAlgClosure.isGalois ℚ K
  let φ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let R := (2*A+2)^n * criticalRationalConstant n A
  let M := (2*A+2)^n * criticalPairBound n
  have hr : 0 < R := by unfold R criticalRationalConstant exceptionalRadius; positivity
  have hm : 0 ≤ M := by unfold M;positivity
  refine ⟨R+R+(M+M),by positivity,?_⟩
  intro T ht S h hq
  let U (b : Bool) := S.filter (RationalCollision K n b)
  let V (l : ℕ) := S.filter (fun P => HasCriticalPair ((verticalBase P).map (algebraMap ℤ K)) l)
  have he : S ⊆ U true ∪ U false ∪ (V 2 ∪ V 3) := by
    intro P hP
    obtain ⟨hm,hd,_⟩ := (h P hP).base hn ha ht
    obtain ⟨u,v,hv⟩ := exceptional_collision K (by omega : 2 ≤ n) _ hm hd (hq P hP)
    rcases exceptional_orbit _ hm hd hv with ⟨s,t,hs,ht⟩|⟨l,u',v',hl,hv',he,hw⟩
    · apply mem_union_left
      by_cases hh : u = v
      · exact mem_union_left _ (mem_filter.mpr ⟨hP,u,v,s,t,hv,by simp [hh],hs,ht⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hP,u,v,s,t,hv,by simp [hh],hs,ht⟩)
    · apply mem_union_right
      have hh := critical_pair_data hv hv' he hw
      rcases hl with rfl|rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨hP,hh⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hP,hh⟩)
  have hh := (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have hu (b : Bool) : ((U b).card:ℝ) ≤ R*T^(n*(n-1)/2-1) :=
    exceptional_rational_count φ hn ha ht _ (fun P hp => h P (mem_filter.mp hp).1) b
      (fun P hp => (mem_filter.mp hp).2)
  have hv (l : ℕ) (hl : l = 2 ∨ l = 3) : ((V l).card:ℝ) ≤ M*T^(n*(n-1)/2-1) :=
    exceptional_moving K hn hl ha ht _ (fun P hp => h P (mem_filter.mp hp).1)
      (fun P hp => (mem_filter.mp hp).2)
  refine (Nat.cast_le.mpr hh).trans ?_
  simp only [Nat.cast_add,add_mul]
  exact add_le_add (add_le_add (hu true) (hu false)) (add_le_add (hv 2 (.inl rfl)) (hv 3 (.inr rfl)))
end Matrices
namespace Matrices
open Polynomial Finset Real
set_option maxHeartbeats 1100000 in
theorem exceptional_centered_box {n : ℕ} (hn : 5 ≤ n) {A ε δ : ℝ} (ha : 0 ≤ A)
    (he : 0 < ε) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ S : Finset ℤ[X],
      (∀ P ∈ S, ExceptionalCentered n A T P) →
      (∀ P ∈ S, ∃ D, ExceptionalPrimitive n D (verticalBase P) (P.coeff 0) ∧
        δ*T^(n-1) ≤ √D) →
      (S.card:ℝ) ≤ B * T^((n:ℝ)*(n-1)/2-1/2+ε) := by
  classical
  obtain ⟨U,hu,hU⟩ := exceptional_regular_box (by omega : 2 ≤ n) ha he hδ
  obtain ⟨V,hv,hV⟩ := exceptional_degenerate_box hn ha
  refine ⟨V+U,by positivity,?_⟩
  intro T ht S h hh
  have ht1 : 1 ≤ T := by linarith
  let q (P : ℤ[X]) := sieveResultant (exceptionalCritical n (verticalBase P)) = 0
  have hd := hV ht1 (S.filter q) (fun P hp => h P (mem_filter.mp hp).1)
    (fun P hp => (mem_filter.mp hp).2)
  have hr := hU ht (S.filter fun P => ¬q P) (by
    intro P hp
    obtain ⟨hP,hq⟩ := mem_filter.mp hp
    obtain ⟨D,hD,he⟩ := hh P hP
    exact ⟨D,⟨hD,(h P hP).coeff,hq⟩,he⟩)
  have he' : ((n*(n-1)/2-1:ℕ):ℝ) ≤ (n:ℝ)*(n-1)/2-1/2+ε := by
    have hne : 1 ≤ n*(n-1)/2 := by rw [← exceptional_exponent (by omega)];omega
    rw [Nat.cast_sub hne,Nat.cast_div n.even_mul_pred_self.two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    linarith
  have hpow := rpow_le_rpow_of_exponent_le ht1 he'
  rw [Real.rpow_natCast] at hpow
  have hsum := add_le_add (hd.trans (mul_le_mul_of_nonneg_left hpow hv.le)) hr
  rw [← Nat.cast_add,card_filter_add_card_filter_not,← add_mul] at hsum
  exact hsum
end Matrices
end
section -- ExceptionalGenerator
namespace Matrices
open NumberField Module Polynomial MulAction
open scoped Pointwise
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
set_option maxHeartbeats 1100000 in
theorem exceptional_embedding_sep [IsGalois ℚ L]
    (hp : IsPreprimitive (exceptionalAction K L).range (K →ₐ[ℚ] L))
    {x : K} (hn : x ≠ 0) (ht : Algebra.trace ℚ K x = 0) :
    Function.Injective (fun σ : K →ₐ[ℚ] L => σ x) := by
  intro σ τ he
  let B := {ρ : K →ₐ[ℚ] L | ρ x = σ x}
  have hb : IsBlock (exceptionalAction K L).range B := by
    apply isBlock_iff_smul_eq_of_mem.mpr
    rintro ⟨_,g,rfl⟩ ρ (hr : ρ x = σ x) (hg : g (ρ x) = σ x)
    rw [hr] at hg
    ext υ
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change g.symm (υ x) = σ x ↔ υ x = σ x
    rw [AlgEquiv.symm_apply_eq,hg]
  rcases hp.isTrivialBlock_of_isBlock hb with h|h
  · exact h (show σ ∈ B from rfl) (show τ ∈ B from he.symm)
  obtain ⟨a,ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (σ x)).mpr
    (fun g => show g.toAlgHom.comp σ ∈ B from h.symm ▸ Set.mem_univ _)
  have heq : x = algebraMap ℚ K a := σ.injective (ha.symm.trans (σ.commutes a).symm)
  rw [heq, Algebra.trace_algebraMap, nsmul_eq_mul] at ht
  have ha0 := (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr finrank_pos.ne')
  exact (hn (by rw [heq,ha0,map_zero])).elim
set_option maxHeartbeats 1100000 in
theorem exceptional_generator_equiv {x : K} (h : ExceptionalShortest x)
    (hc : Fintype.card (K →ₐ[ℚ] L) = finrank ℚ K)
    [IsGalois ℚ L] (hp : IsPreprimitive (exceptionalAction K L).range (K →ₐ[ℚ] L)) :
    ∃ _h : Fact (Irreducible (minpoly ℚ x)), Nonempty (AdjoinRoot (minpoly ℚ x) ≃ₐ[ℚ] K) := by
  classical
  let p := minpoly ℚ x
  have hx := Algebra.IsIntegral.isIntegral (R := ℚ) x
  let hfact : Fact (Irreducible p) := ⟨minpoly.irreducible hx⟩
  let i := AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ K) x (minpoly.aeval ℚ x)
  have hi : Function.Injective (fun σ : K →ₐ[ℚ] L => σ.comp i) := by
    intro σ τ he
    apply exceptional_embedding_sep hp h.nonzero h.centered
    have hii : i (AdjoinRoot.root p) = x := AdjoinRoot.liftAlgHom_root _ _ _ _
    simpa only [AlgHom.comp_apply,hii] using DFunLike.congr_fun he (AdjoinRoot.root p)
  have hu : finrank ℚ K ≤ p.natDegree := by
    rw [← hc]
    let j (σ : K →ₐ[ℚ] L) : p.rootSet L := ⟨σ x,by
      rw [mem_rootSet]
      exact ⟨hfact.out.ne_zero,by rw [aeval_algHom_apply];simp [p]⟩⟩
    have hu := Fintype.card_le_of_injective j (fun _ _ he =>
      exceptional_embedding_sep hp h.nonzero h.centered (congrArg Subtype.val he))
    exact hu.trans (by simpa [Set.ncard, Nat.card_eq_fintype_card] using (ncard_rootSet_le p L))
  have he : finrank ℚ (AdjoinRoot p) = finrank ℚ K :=
    (exceptional_root_degree p).trans (le_antisymm (minpoly.natDegree_le x) hu)
  exact ⟨hfact,⟨AlgEquiv.ofBijective i ⟨i.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := i.toLinearMap) he).mp
      i.injective⟩⟩⟩
end Matrices
namespace Matrices
open NumberField Module Polynomial MulAction
variable {f g : ℚ[X]} [hf : Fact (Irreducible f)] [hg : Fact (Irreducible g)]
set_option maxHeartbeats 1100000 in
theorem exceptional_split_map (hm : f.Monic) (e : AdjoinRoot f ≃ₐ[ℚ] AdjoinRoot g) :
    Nonempty (f.SplittingField →ₐ[ℚ] g.SplittingField) := by
  have hn : Nonempty (AdjoinRoot g →ₐ[ℚ] g.SplittingField) :=
    Fintype.card_pos_iff.mp (by rw [exceptional_embedding_card]; exact finrank_pos)
  let i := (Classical.choice hn).comp e.toAlgHom
  have hv := Normal.splits (Polynomial.SplittingField.instNormal g) (i (AdjoinRoot.root f))
  erw [minpoly.algHom_eq i i.injective,AdjoinRoot.minpoly_root hf.out.ne_zero,hm.leadingCoeff,
    inv_one,map_one,mul_one] at hv
  letI : IsSplittingField ℚ f.SplittingField f := Polynomial.IsSplittingField.splittingField f
  exact ⟨IsSplittingField.lift f.SplittingField f hv⟩
set_option maxHeartbeats 1100000 in
theorem exceptional_split_equiv (hm : f.Monic) (hm' : g.Monic)
    (e : AdjoinRoot f ≃ₐ[ℚ] AdjoinRoot g) :
    Nonempty (f.SplittingField ≃ₐ[ℚ] g.SplittingField) := by
  obtain ⟨i⟩ := exceptional_split_map hm e
  obtain ⟨j⟩ := exceptional_split_map hm' e.symm
  exact ⟨AlgEquiv.ofBijective i ⟨i.injective,fun y => by
    obtain ⟨x,hx⟩ := (i.comp j).bijective.2 y
    exact ⟨j x,hx⟩⟩⟩
variable {K L K' L' : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field K'] [NumberField K'] [Field L'] [NumberField L']
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalEmbEquiv (e : K ≃ₐ[ℚ] K') (a : L ≃ₐ[ℚ] L') :
    (K →ₐ[ℚ] L) ≃ (K' →ₐ[ℚ] L') where
  toFun σ := a.toAlgHom.comp (σ.comp e.symm.toAlgHom)
  invFun σ := a.symm.toAlgHom.comp (σ.comp e.toAlgHom)
  left_inv σ := by ext;simp
  right_inv σ := by ext;simp
set_option maxHeartbeats 1100000 in
theorem exceptional_preprimitive_transfer (e : K ≃ₐ[ℚ] K') (a : L ≃ₐ[ℚ] L')
    (hp : IsPreprimitive (exceptionalAction K L).range (K →ₐ[ℚ] L)) :
    IsPreprimitive (exceptionalAction K' L').range (K' →ₐ[ℚ] L') := by
  classical
  let j := exceptionalEmbEquiv e a
  let φ (g : (exceptionalAction K L).range) : (exceptionalAction K' L').range :=
    ⟨(j.symm.trans g.val).trans j,by
      obtain ⟨_,u,rfl⟩ := g
      refine ⟨(a.symm.trans u).trans a,?_⟩
      ext σ x
      simp [exceptionalEmbEquiv,j,exceptionalAction]⟩
  let m : (K →ₐ[ℚ] L) →ₑ[φ] (K' →ₐ[ℚ] L') :=
    { toFun := j
      map_smul' := fun g x => by
        change j (g.val x) = j (g.val (j.symm (j x)))
        rw [j.symm_apply_apply] }
  exact IsPreprimitive.of_surjective (f := m) j.surjective
end Matrices
namespace Matrices
open NumberField Module Polynomial MulAction
set_option maxHeartbeats 1100000 in
theorem exceptional_full_order {n : ℕ} {f : ℚ[X]} (h : FullSymmetric n f) :
    n.factorial ≤ finrank ℚ f.SplittingField := by
  classical
  obtain ⟨P,he,a,ha,ht⟩ := h
  have heq : (∏ i,P i).map (algebraMap ℤ ℚ) = f := by simpa using he 0
  rw [← heq]
  change _ ≤ finrank ℚ (jointField P)
  have he' (σ : Equiv.Perm (Fin n)) :
      ∃ g : Gal(jointField P/ℚ), ∀ j, g (a 0 j) = a 0 (σ j) := by
    obtain ⟨g,hg⟩ := (show (fun _ => σ) ∈ rootAction (k := fun _ : Fin 1 => n) a
      by rw [ht];trivial)
    exact ⟨g,hg 0⟩
  choose v hv using he'
  have hi : Function.Injective v := by
    intro σ τ hst
    apply Equiv.ext;intro j
    have hh : a 0 (σ j) = a 0 (τ j) := by rw [←hv,←hv,hst]
    have hh' : (⟨0,σ j⟩ : Σ _ : Fin 1,Fin n) = ⟨0,τ j⟩ := ha.1 hh
    exact congrArg Sigma.snd hh'
  have hh := Nat.card_le_card_of_injective v hi
  rw [IsGalois.card_aut_eq_finrank,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin] at hh
  exact hh
set_option maxHeartbeats 1100000 in
theorem exceptional_proper_order {n : ℕ} {f : ℚ[X]} [h : Fact (Irreducible f)]
    (hd : f.natDegree = n) (P : ℤ[X]) (he : P.map (algebraMap ℤ ℚ) = f)
    (hbad : ¬FullSymmetric n f) : finrank ℚ f.SplittingField < n.factorial := by
  classical
  have : IsGalois ℚ f.SplittingField := by
    exact { to_normal := Polynomial.SplittingField.instNormal f }
  have hp := exceptional_proper f hd P he hbad
  have hh : ¬Function.Surjective (exceptionalAction (AdjoinRoot f) f.SplittingField) :=
    fun hs => hp (MonoidHom.range_eq_top.mpr hs)
  have hi := exceptional_root_action_injective f
  have hu := lt_of_le_of_ne (Fintype.card_le_of_injective _ hi)
    (fun h => hh ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,h⟩).2)
  rw [Fintype.card_perm,exceptional_embedding_card,exceptional_root_degree,hd,
    ← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank] at hu
  exact hu
end Matrices
namespace Matrices
open NumberField Module Polynomial MulAction
variable {K : Type*} [Field K] [NumberField K]
set_option maxHeartbeats 1100000 in
theorem exceptional_root_bound {x : K} {U : ℝ} (hb : house x ≤ U)
    (e : AdjoinRoot (minpoly ℚ x) ≃ₐ[ℚ] K) (z : ℂ)
    (hz : z ∈ ((minpoly ℚ x).map (algebraMap ℚ ℂ)).roots) : ‖z‖ ≤ U := by
  let p := minpoly ℚ x
  have hx := Algebra.IsIntegral.isIntegral (R := ℚ) x
  let hfact : Fact (Irreducible p) := ⟨minpoly.irreducible hx⟩
  let i := AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ K) x (minpoly.aeval ℚ x)
  have he : finrank ℚ (AdjoinRoot p) = finrank ℚ K := e.toLinearEquiv.finrank_eq
  let j := AlgEquiv.ofBijective i ⟨i.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := i.toLinearMap) he).mp
      i.injective⟩
  have hii : j (AdjoinRoot.root p) = x := AdjoinRoot.liftAlgHom_root p (Algebra.ofId ℚ K) x (minpoly.aeval ℚ x)
  obtain ⟨φ,hφ⟩ := (AdjoinRoot.equiv ℂ ℚ p hfact.out.ne_zero).surjective ⟨z,hz⟩
  have hh : φ (AdjoinRoot.root p) = z := congrArg Subtype.val hφ
  have hu := exceptional_house_iff.mp hb (φ.comp j.symm.toAlgHom).toRingHom
  change ‖φ (j.symm x)‖ ≤ U at hu
  rwa [← hii, j.symm_apply_apply,hh] at hu
set_option maxHeartbeats 1100000 in
theorem exceptional_vieta {x : K} {U : ℝ} (hu : 0 ≤ U) (hb : house x ≤ U)
    (hi : IsIntegral ℤ x) (e : AdjoinRoot (minpoly ℚ x) ≃ₐ[ℚ] K)
    (k : ℕ) :
    |((minpoly ℤ x).coeff k:ℝ)| ≤ 2^((minpoly ℤ x).natDegree) *
      U^((minpoly ℤ x).natDegree-k) := by
  have hr (z : ℂ) (hz : z ∈ ((minpoly ℤ x).map (Int.castRingHom ℂ)).roots) : ‖z‖ ≤ U := by
    apply exceptional_root_bound hb e
    erw [minpoly.isIntegrallyClosed_eq_field_fractions ℚ K hi,Polynomial.map_map]
    rwa [show (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ from Subsingleton.elim _ _]
  have hh := coeff_le_of_roots_le k (minpoly.monic hi) (IsAlgClosed.splits _) hr
  rw [coeff_map, Int.coe_castRingHom, Complex.norm_intCast,mul_comm] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast Nat.choose_le_two_pow _ _
end Matrices
end
section -- ExceptionalShortProfile
namespace Matrices
open NumberField Module Polynomial MulAction Real
variable {K : Type*} [Field K] [NumberField K]
set_option maxHeartbeats 1100000 in
theorem exceptional_minpoly_int {x : K} (hi : IsIntegral ℤ x) :
    (minpoly ℤ x).map (algebraMap ℤ ℚ) = minpoly ℚ x :=
  (minpoly.isIntegrallyClosed_eq_field_fractions ℚ K hi).symm
set_option maxHeartbeats 1100000 in
theorem exceptional_centered_trace {x : K} (h : ExceptionalShortest x)
    {n : ℕ} (hn : 0 < n) (hd : (minpoly ℚ x).natDegree = n) :
    (minpoly ℤ x).coeff (n-1) = 0 := by
  have he := h.centered
  rw [trace_eq_finrank_mul_minpoly_nextCoeff] at he
  have hv := neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr finrank_pos.ne'))
  rw [nextCoeff,hd,if_neg hn.ne', ← exceptional_minpoly_int h.integral,coeff_map] at hv
  simpa using hv
set_option maxHeartbeats 1100000 in
theorem exceptional_centered_minpoly {x : K} (h : ExceptionalShortest x)
    {n : ℕ} (hn : 0 < n) (hd : finrank ℚ K = n) (e : AdjoinRoot (minpoly ℚ x) ≃ₐ[ℚ] K)
    {T : ℝ} (ht : 0 ≤ T) (hb : house x ≤ T) :
    ExceptionalCentered n (2^n) T (minpoly ℤ x) := by
  let hi : Fact (Irreducible (minpoly ℚ x)) := ⟨minpoly.irreducible (.of_finite ℚ x)⟩
  have hd' : (minpoly ℚ x).natDegree = n :=
    (exceptional_root_degree _).symm.trans (e.toLinearEquiv.finrank_eq.trans hd)
  have he := exceptional_minpoly_int h.integral
  have hd'' := hd'
  rw [← he,(minpoly.monic h.integral).natDegree_map] at hd''
  exact ⟨minpoly.monic h.integral,hd'',exceptional_centered_trace h hn hd',
    fun k _ => by simpa only [hd''] using exceptional_vieta ht hb h.integral e k⟩
set_option maxHeartbeats 1100000 in
theorem exceptional_house_equiv {K' : Type*} [Field K'] [NumberField K']
    (e : K ≃ₐ[ℚ] K') (x : K) :
    house (e x) = house x := by
  refine le_antisymm (exceptional_house_iff.mpr fun φ =>
    norm_embedding_le_house x (φ.comp e.toRingEquiv.toRingHom)) ?_
  apply exceptional_house_iff.mpr
  intro φ
  have hh := norm_embedding_le_house (e x) (φ.comp e.symm.toRingEquiv.toRingHom)
  change ‖φ (e.symm (e x))‖ ≤ _ at hh
  rwa [e.symm_apply_apply] at hh
set_option maxHeartbeats 1100000 in
def ExceptionalLift (n : ℕ) (R r : ℝ) (P : ℚ[X]) (f : ℚ[X]) : Prop :=
  ∃ _hf : Fact (Irreducible P),
    let F := AdjoinRoot P
    finrank ℚ F = n ∧
    (∀ y : F, IsIntegral ℤ y → y ≠ 0 → Algebra.trace ℚ F y = 0 → r ≤ house y) ∧
    ∃ a : F, IsIntegral ℤ a ∧ house a ≤ R ∧ minpoly ℚ a = f
set_option maxHeartbeats 1100000 in
theorem exceptional_lift {n : ℕ} (hd : finrank ℚ K = n)
    {x : K} (h : ExceptionalShortest x) (e : AdjoinRoot (minpoly ℚ x) ≃ₐ[ℚ] K)
    {a : K} (hi : IsIntegral ℤ a) {R r : ℝ} (hb : house a ≤ R) (hr : r ≤ house x) :
    ExceptionalLift n R r ((minpoly ℤ x).map (algebraMap ℤ ℚ)) (minpoly ℚ a) := by
  rw [exceptional_minpoly_int h.integral]
  let hf : Fact (Irreducible (minpoly ℚ x)) := ⟨minpoly.irreducible (.of_finite ℚ x)⟩
  refine ⟨hf, e.toLinearEquiv.finrank_eq.trans hd, ?_, e.symm a,?_,?_,?_⟩
  · intro y hy hn ht
    rw [← exceptional_house_equiv e y]
    apply hr.trans; exact h.minimum (e y) (hy.map (e.toRingEquiv.toRingHom.toIntAlgHom))
      (by simpa using e.injective.ne hn)
      (by rw [Algebra.trace_eq_of_algEquiv]; exact ht)
  · exact hi.map e.symm.toRingEquiv.toRingHom.toIntAlgHom
  · exact (exceptional_house_equiv e.symm a).le.trans hb
  · exact minpoly.algHom_eq e.symm.toAlgHom e.symm.injective _
end Matrices
namespace Matrices
open NumberField Module Polynomial Finset
set_option maxHeartbeats 1100000 in
theorem exceptional_trace_pack {K : Type*} [Field K] [NumberField K]
    {I : Type*} [Fintype I] (x : I → 𝓞 K)
    {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hx : Function.Injective x) (hb : ∀ i, house (x i : K) ≤ R)
    (hl : ∀ y : K, IsIntegral ℤ y → y ≠ 0 → Algebra.trace ℚ K y = 0 → r ≤ house y) :
    (Fintype.card I:ℝ) ≤ (2*(finrank ℚ K * R)+2)*(1+2*R/r)^finrank ℚ K := by
  classical
  let t (i : I) := Algebra.trace ℤ (𝓞 K) (x i)
  have hc := exceptional_integer_count (univ.image t) (R := finrank ℚ K * R) (by positivity)
    (by rintro _ h;obtain ⟨i,_,rfl⟩ := mem_image.mp h
        exact (exceptional_house_trace (x i)).trans (mul_le_mul_of_nonneg_left (hb i) (by positivity)))
  rw [← card_univ]
  refine le_trans (exceptional_fibres univ t ?_) (mul_le_mul_of_nonneg_right hc (by positivity))
  intro z _
  let S := univ.filter (fun i => t i = z)
  rw [← Fintype.card_coe]
  apply exceptional_house_pack hr hR (fun i : S => (x i : K)) (fun i => hb i)
  intro i j hij
  refine hl _ ((x i).property.sub (x j).property) (sub_ne_zero.mpr ?_) ?_
  · exact (RingOfIntegers.coe_injective.comp hx).ne (Subtype.val_injective.ne hij)
  · have ht : t i = t j := (mem_filter.mp i.property).2.trans (mem_filter.mp j.property).2.symm
    rw [map_sub,←Algebra.coe_trace_int,←Algebra.coe_trace_int]
    unfold t at ht
    rw [ht,sub_self]
set_option maxHeartbeats 1100000 in
theorem exceptional_pack_lifts {n : ℕ} {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    {P : ℤ[X]} (S : Finset ℚ[X]) (h : ∀ f ∈ S, ExceptionalLift n R r (P.map (algebraMap ℤ ℚ)) f) :
    (S.card:ℝ) ≤ (2*(n*R)+2)*(1+2*R/r)^n := by
  classical
  rcases S.eq_empty_or_nonempty with h0|⟨f,hf⟩
  · rw [h0,card_empty,Nat.cast_zero]; positivity
  obtain ⟨hi,hd,hl,_⟩ := h f hf
  let K := AdjoinRoot (P.map (algebraMap ℤ ℚ))
  have he (g : S) : ∃ a : 𝓞 K, house (a : K) ≤ R ∧ minpoly ℚ (a : K) = g.val := by
    obtain ⟨_,_,_,a,hi',ha,hg⟩ := h g g.property
    exact ⟨⟨a,hi'⟩,ha,hg⟩
  choose x hx hv using he
  have hx' : Function.Injective x := by
    intro i j hij
    apply Subtype.ext
    rw [← hv, ← hv,hij]
  have hu := exceptional_trace_pack x hR hr hx' hx hl
  change finrank ℚ K = n at hd
  rwa [hd,Fintype.card_coe] at hu
end Matrices
namespace Matrices
open NumberField Module Polynomial MulAction Real
variable {f : ℚ[X]} [hf : Fact (Irreducible f)]
set_option maxHeartbeats 1100000 in
theorem exceptional_short_profile {n : ℕ} (hn : 5 ≤ n) (hm : f.Monic) (hd : f.natDegree = n)
    (hu : finrank ℚ f.SplittingField < n.factorial)
    (hp : IsPreprimitive (exceptionalAction (AdjoinRoot f) f.SplittingField).range
      (AdjoinRoot f →ₐ[ℚ] f.SplittingField))
    {x : AdjoinRoot f} (h : ExceptionalShortest x)
    {r : ℝ} (hr : 1 ≤ r) (hl : r ≤ house x) (hb : house x ≤ 2*r) :
    let P := minpoly ℤ x
    ExceptionalCentered n (2^n) (2*r) P ∧
    ∃ D, ExceptionalPrimitive n D (verticalBase P) (P.coeff 0) ∧
      (exceptionalCutoff n / 2^(n-1))*(2*r)^(n-1) ≤ √D := by
  have hi : IsGalois ℚ f.SplittingField := by
    exact { to_normal := Polynomial.SplittingField.instNormal f }
  obtain ⟨hg,⟨e⟩⟩ := exceptional_generator_equiv h (exceptional_embedding_card f) hp
  have he := (exceptional_root_degree f).trans hd
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hc := exceptional_centered_minpoly h (by omega : 0 < n) he e (by positivity) hb
  have hd' := hc.base hn (by positivity) (by linarith)
  obtain ⟨a⟩ := exceptional_split_equiv hm (minpoly.monic (.of_finite ℚ x)) e.symm
  refine ⟨hc, (discr (AdjoinRoot f)).natAbs,⟨hd'.1,hd'.2.1,by simp [verticalBase],?_,
    minpoly ℚ x,hg,?_,?_,exceptional_preprimitive_transfer e.symm a hp,?_⟩,?_⟩
  · rw [verticalBase,coeff_sub,coeff_C,if_neg (by omega : n-1 ≠ 0),sub_zero]; exact hc.traceZero
  · rw [verticalBase_recover]; exact exceptional_minpoly_int h.integral
  · rw [discr_eq_discr_of_algEquiv _ e]
  · intro hfull
    have hh := exceptional_full_order hfull
    rw [←a.toLinearEquiv.finrank_eq] at hh
    exact (not_le_of_gt hu) hh
  · rw [mul_pow,←mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hl _)
      (exceptionalCutoff_pos (by omega : 2 ≤ n)).le).trans (exceptional_minimum (by omega) he h)
end Matrices
namespace Matrices
open Real Finset
set_option maxHeartbeats 1100000 in
theorem exceptional_dyadic {I : Type*} (w : I → ℝ) (S : Finset I)
    {R C d : ℝ} (hd : 1 ≤ d) (hc : 0 ≤ C)
    (hl : ∀ i ∈ S, 1 ≤ w i)
    (hs : ∀ r : ℝ, 1 ≤ r → r ≤ R → ∀ A : Finset I, A ⊆ S →
      (∀ i ∈ A, r ≤ w i ∧ w i ≤ 2*r) → (A.card:ℝ) ≤ C*r^d)
    (hr : 1 ≤ R) (hu : ∀ i ∈ S, w i ≤ R) :
    (S.card:ℝ) ≤ 2*C*R^d := by
  classical
  have hh (k : ℕ) (T : ℝ) (ht : 1 ≤ T) (ht' : T ≤ R) (htk : T ≤ k)
      (A : Finset I) (ha : A ⊆ S) (hx : ∀ i ∈ A, w i ≤ T) :
      (A.card:ℝ) ≤ 2*C*T^d := by
    induction k generalizing T A with
    | zero => norm_num at htk;linarith
    | succ k ih =>
      have ht0 : 0 < T := by linarith
      by_cases h : T ≤ 2
      · have hb := hs 1 le_rfl hr A ha (fun i hi => ⟨hl i (ha hi),by linarith [hx i hi]⟩)
        rw [Real.one_rpow,mul_one] at hb
        exact hb.trans (le_trans (by linarith : C ≤ 2*C)
          (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow ht (by linarith))))
      have h := lt_of_not_ge h
      have ht2 : 1 ≤ T/2 := by linarith
      have hh := hs (T/2) ht2 (by linarith) (A.filter fun i => T/2 ≤ w i)
        (fun _ hi => ha (mem_filter.mp hi).1)
        (fun i hi => ⟨(mem_filter.mp hi).2,by linarith [hx i (mem_filter.mp hi).1]⟩)
      have hh' := ih _ ht2 (by linarith) (by push_cast at htk;linarith)
        (A.filter fun i => ¬T/2 ≤ w i) (fun _ hi => ha (mem_filter.mp hi).1)
        (fun i hi => le_of_not_ge (mem_filter.mp hi).2)
      have hs' := add_le_add hh hh'
      rw [← Nat.cast_add,card_filter_add_card_filter_not] at hs'
      have hpow : 2 * (T/2)^d ≤ T^d := by
        rw [Real.div_rpow ht0.le (by norm_num),←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
        exact mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le (by norm_num) hd) (by positivity)
      nlinarith only [hs',mul_le_mul_of_nonneg_left hpow hc,
        mul_nonneg hc (Real.rpow_nonneg (by positivity : 0 ≤ T/2) d)]
  exact hh ⌈R⌉₊ R hr le_rfl (Nat.le_ceil _) S (Subset.refl _) hu
end Matrices
end
section -- ExceptionalPrimitiveBound
namespace Matrices
open Polynomial Finset Module NumberField MulAction Real
set_option maxHeartbeats 1100000 in
def ExceptionalPrimitiveCase (f : ℚ[X]) : Prop :=
  ∃ _hf : Fact (Irreducible f), IsPreprimitive (exceptionalAction (AdjoinRoot f) f.SplittingField).range
    (AdjoinRoot f →ₐ[ℚ] f.SplittingField)
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalRootRadius (n : ℕ) : ℝ :=
  n * (2 * max 1 (n : ℝ)) ^ n + 1
set_option maxHeartbeats 1100000 in
theorem exceptionalRootRadius_one (n : ℕ) : 1 ≤ exceptionalRootRadius n := by
  unfold exceptionalRootRadius; exact le_add_of_nonneg_left (by positivity)
set_option maxHeartbeats 1100000 in
theorem exceptional_original {n : ℕ} (hn : 2 ≤ n) {T : ℝ} (ht : 1 ≤ T)
    {f : ℚ[X]} [hf : Fact (Irreducible f)] (h : f ∈ exceptionalPolynomials n T) :
    f.Monic ∧ f.natDegree = n ∧ finrank ℚ f.SplittingField < n.factorial ∧
    IsIntegral ℤ (AdjoinRoot.root f) ∧ (∀ z : ℤ, AdjoinRoot.root f ≠ z) ∧
    house (AdjoinRoot.root f) ≤ exceptionalRootRadius n * T := by
  classical
  obtain ⟨hp,_,hb⟩ := mem_filter.mp h
  obtain ⟨P,hP,he⟩ := mem_image.mp hp
  obtain ⟨hm,hd,hc⟩ := (Set.Finite.mem_toFinset _).mp hP
  change P.map (algebraMap ℤ ℚ) = f at he
  have hm' : f.Monic := he ▸ hm.map _
  have hd' : f.natDegree = n := by rw [← he,hm.natDegree_map,hd]
  have hi : IsIntegral ℤ (AdjoinRoot.root f) := by
    refine ⟨P,hm,?_⟩
    erw [← Polynomial.aeval_def,← aeval_map_algebraMap ℚ,he,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  refine ⟨hm',hd',exceptional_proper_order hd' P he hb,hi,?_,?_⟩
  · intro z hz
    have hh : minpoly ℚ (AdjoinRoot.root f) = f :=
      AdjoinRoot.minpoly_powerBasis_gen_of_monic hm'
    rw [hz,←map_intCast (algebraMap ℚ (AdjoinRoot f)),minpoly.eq_X_sub_C] at hh
    have hv := congrArg natDegree hh
    rw [natDegree_X_sub_C,hd'] at hv
    omega
  apply exceptional_house_iff.mpr
  intro φ
  have hh : (P.map (Int.castRingHom ℂ)).eval (φ (AdjoinRoot.root f)) = 0 := by
    have he' : aeval (AdjoinRoot.root f) P = 0 := by
      erw [← aeval_map_algebraMap ℚ,he,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
    change (P.map (algebraMap ℤ ℂ)).eval (φ.toIntAlgHom (AdjoinRoot.root f)) = 0
    erw [eval_map,← aeval_def,aeval_algHom_apply,he',map_zero]
  unfold exceptionalRootRadius; refine exceptional_root_size _ ((hm.natDegree_map _).trans hd) ?_ (by positivity) ht ?_ hh
  · rw [← hd,coeff_map,hm.coeff_natDegree,map_one,norm_one]
  · intro i _
    rw [coeff_map,Int.coe_castRingHom, Complex.norm_intCast]
    exact hc i
end Matrices
namespace Matrices
open Polynomial Finset Module NumberField MulAction Real
set_option maxHeartbeats 1100000 in
def ExceptionalSelected (n : ℕ) (R : ℝ) (f : ℚ[X]) (P : ℤ[X]) (w : ℝ) : Prop :=
  1 ≤ w ∧ w ≤ R ∧ ∀ r : ℝ, 1 ≤ r → r ≤ w → w ≤ 2*r →
    ExceptionalLift n R r (P.map (algebraMap ℤ ℚ)) f ∧
    ExceptionalCentered n (2^n) (2*r) P ∧
    ∃ D, ExceptionalPrimitive n D (verticalBase P) (P.coeff 0) ∧
      (exceptionalCutoff n / 2^(n-1))*(2*r)^(n-1) ≤ √D
set_option maxHeartbeats 1100000 in
theorem exceptional_select {n : ℕ} (hn : 5 ≤ n) {T : ℝ} (ht : 1 ≤ T)
    {f : ℚ[X]} (h : f ∈ exceptionalPolynomials n T) (hp : ExceptionalPrimitiveCase f) :
    ∃ P : ℤ[X], ∃ w : ℝ, ExceptionalSelected n ((2*n*exceptionalRootRadius n)*T) f P w := by
  obtain ⟨hf,hp⟩ := hp
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hm,hd,hu,hi,hz,hb⟩ := exceptional_original hn2 ht h
  have hdeg := (exceptional_root_degree f).trans hd
  obtain ⟨x,hx,hx'⟩ := exceptional_shortest hi hz
  have hi' : IsGalois ℚ f.SplittingField := by
    exact { to_normal := Polynomial.SplittingField.instNormal f }
  obtain ⟨_,⟨e⟩⟩ := exceptional_generator_equiv hx (exceptional_embedding_card f) hp
  refine ⟨minpoly ℤ x,house x,one_le_house_of_isIntegral hx.integral hx.nonzero,?_,?_⟩
  · rw [hdeg] at hx'
    rw [mul_assoc]
    exact hx'.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  intro r hr hl hh
  refine ⟨?_,exceptional_short_profile hn hm hd hu hp hx hr hl hh⟩
  have hu' : house (AdjoinRoot.root f) ≤ (2*n*exceptionalRootRadius n)*T := by
    rw [mul_assoc]
    exact hb.trans (le_mul_of_one_le_left ((house_nonneg _).trans hb) (by
      have hv : 2 ≤ (n:ℝ) := by exact_mod_cast hn2
      linarith))
  have ht' := exceptional_lift hdeg hx e hi hu' hl
  have he : minpoly ℚ (AdjoinRoot.root f) = f := AdjoinRoot.minpoly_powerBasis_gen_of_monic hm
  erw [he] at ht'; exact ht'
end Matrices
namespace Matrices
open Polynomial Finset Real
set_option maxHeartbeats 1100000 in
theorem exceptional_shell_numeric {n : ℕ} {R r B d : ℝ} (hb : 0 < B)
    (hr : 1 ≤ r) (hu : r ≤ R) :
    B * (2*r)^d * ((2*(n*R)+2)*(1+2*R/r)^n) ≤
      (B * 2^d * (2*n+2) * 3^n * R^(n+1)) * r^(d-n) := by
  have hr0 : 0 < r := by linarith
  have hR : 0 < R := by linarith
  have h1 : 2*(n*R)+2 ≤ (2*n+2)*R := by linarith
  have h2 : 1+2*R/r ≤ 3*R/r := by
    rw [← le_sub_iff_add_le,←sub_div, le_div_iff₀ hr0]
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 n) (by positivity) (by positivity))
      (by positivity : 0 ≤ B * (2*r)^d)) ?_
  rw [Real.mul_rpow (by norm_num) hr0.le,Real.rpow_sub hr0,Real.rpow_natCast,
    div_pow,mul_pow,pow_succ R]
  exact le_of_eq (by ring)
set_option maxHeartbeats 1100000 in
theorem exceptional_select_count {n : ℕ} (hn : 5 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ S : Finset ℚ[X],
      (∀ f ∈ S, ∃ P : ℤ[X], ∃ w : ℝ, ExceptionalSelected n R f P w) →
      (S.card:ℝ) ≤ B * R^((n:ℝ)*(n-1)/2+1/2+ε) := by
  classical
  have hδ := div_pos (exceptionalCutoff_pos (by omega : 2 ≤ n))
    (by positivity : (0:ℝ) < 2^(n-1))
  obtain ⟨B,hb,hc⟩ := exceptional_centered_box hn (by positivity : (0:ℝ) ≤ 2^n) he hδ
  let d := (n:ℝ)*(n-1)/2-1/2+ε
  let C := B*2^d*(2*n+2)*3^n
  have hC : 0 < C := by unfold C; positivity
  refine ⟨2*C,by positivity,?_⟩
  intro R hR S h
  have hR0 : 0 < R := by linarith
  choose! P w hw using h
  have hd : 1 ≤ d-n := by
    have hh : 5 ≤ (n:ℝ) := by exact_mod_cast hn
    unfold d
    nlinarith
  have hu := exceptional_dyadic w S hd (by positivity : 0 ≤ C*R^(n+1))
    (fun f hf => (hw f hf).1) (R := R)
  have heq : 2*(C*R^(n+1))*R^(d-n) = 2*C*R^((n:ℝ)*(n-1)/2+1/2+ε) := by
    rw [← mul_assoc,mul_assoc (2*C),← Real.rpow_natCast R (n+1), ← Real.rpow_add hR0]
    push_cast
    unfold d
    congr 2
    ring
  rw [←heq]
  refine hu ?_ hR (fun f hf => (hw f hf).2.1)
  intro r hr hr' A ha hh
  have hr0 : 0 < r := by linarith
  have hA (f) (hf : f ∈ A) := (hw f (ha hf)).2.2 r hr (hh f hf).1 (hh f hf).2
  have hp := hc (by linarith : 2 ≤ 2*r) (A.image P)
    (by intro Q hQ; obtain ⟨f,hf,rfl⟩ := mem_image.mp hQ; exact (hA f hf).2.1)
    (by intro Q hQ; obtain ⟨f,hf,rfl⟩ := mem_image.mp hQ; exact (hA f hf).2.2)
  have hl := exceptional_fibres A P (fun Q _ => exceptional_pack_lifts (n := n) hR0.le hr0
    (P := Q) _ (by intro f hf;obtain ⟨hf,hq⟩ := mem_filter.mp hf;rw [←hq];exact (hA f hf).1))
  exact hl.trans ((mul_le_mul_of_nonneg_right hp (by positivity)).trans
    (exceptional_shell_numeric hb hr hr'))
end Matrices
namespace Matrices
open Polynomial Finset Real
set_option maxHeartbeats 1100000 in
theorem exceptional_primitive_bound {n : ℕ} (hn : 5 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ S : Finset ℚ[X],
      S ⊆ exceptionalPolynomials n T → (∀ f ∈ S, ExceptionalPrimitiveCase f) →
      (S.card:ℝ) ≤ B * T^((n:ℝ)*(n-1)/2+1/2+ε) := by
  obtain ⟨B,hb,hc⟩ := exceptional_select_count hn he
  let L : ℝ := 2*n*exceptionalRootRadius n
  have hn' : 5 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl : 1 ≤ L := one_le_mul_of_one_le_of_one_le (by linarith) (exceptionalRootRadius_one n)
  have hl' : 0 < L := by linarith
  refine ⟨B * L^((n:ℝ)*(n-1)/2+1/2+ε),by positivity,?_⟩
  intro T ht S hs hh
  have ht' : 1 ≤ T := by linarith
  have hv := hc (one_le_mul_of_one_le_of_one_le hl ht') S
    (fun f hf => exceptional_select hn ht' (hs hf) (hh f hf))
  rwa [Real.mul_rpow hl'.le (by linarith : 0 ≤ T),←mul_assoc] at hv
end Matrices
end
section -- ExceptionalIntermediate
namespace Matrices
open Polynomial Finset Module NumberField MulAction IntermediateField
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [IsGalois ℚ L]
set_option maxHeartbeats 1100000 in
theorem exceptional_pretransitive :
    IsPretransitive (exceptionalAction K L).range (K →ₐ[ℚ] L) := by
  constructor
  intro σ τ
  let : Algebra K L := σ.toRingHom.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun a => (σ.commutes a).symm
  let g := τ.liftNormal L
  let e := AlgEquiv.ofBijective g g.bijective
  refine ⟨⟨exceptionalAction K L e,e,rfl⟩,?_⟩
  ext x
  exact τ.liftNormal_commutes L x
set_option maxHeartbeats 1100000 in
theorem exceptional_intermediate [Nontrivial (K →ₐ[ℚ] L)]
    (hp : ¬IsPreprimitive (exceptionalAction K L).range (K →ₐ[ℚ] L)) :
    ∃ F : IntermediateField ℚ K, 2 ≤ finrank ℚ F ∧ 2 ≤ finrank F K := by
  classical
  let G := exceptionalAction K L
  have ht := exceptional_pretransitive (K := K) (L := L)
  let σ : K →ₐ[ℚ] L := Classical.arbitrary _
  have hn : stabilizer G.range σ ≠ ⊤ := by
    intro he
    obtain ⟨τ,hτ⟩ := exists_ne σ
    obtain ⟨g,hg⟩ := ht.exists_smul_eq σ τ
    exact hτ (hg.symm.trans (mem_stabilizer_iff.mp
      (show g ∈ stabilizer G.range σ by rw [he];trivial)))
  have hh : ¬ IsCoatom (stabilizer G.range σ) :=
    fun h => hp ((isCoatom_stabilizer_iff_preprimitive _ σ).mp h)
  obtain ⟨H,hs,hH⟩ := not_forall.mp (show ¬∀ H, stabilizer G.range σ < H → H = ⊤
    from fun h => hh ⟨hn,h⟩) |>.imp fun _ h => Classical.not_imp.mp h
  let i := G.rangeRestrict
  have hi : Function.Surjective i := MonoidHom.rangeRestrict_surjective _
  have he : (stabilizer G.range σ).comap i = σ.fieldRange.fixingSubgroup := by
    ext g
    rw [Subgroup.mem_comap,mem_stabilizer_iff,IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · rintro h _ ⟨x,rfl⟩
      exact DFunLike.congr_fun h x
    · intro h
      ext x
      exact h (σ x) ⟨x,rfl⟩
  let W := fixedField (H.comap i)
  have hl := (Subgroup.comap_lt_comap_of_surjective hi).mpr hs
  rw [he] at hl
  have hw : W ≤ σ.fieldRange :=
    (fixedField_le hl.le).trans_eq (IsGalois.fixedField_fixingSubgroup σ.fieldRange)
  let F := W.comap σ
  have hm : F.map σ = W := map_comap_eq_self hw
  have hb : F ≠ ⊥ := by
    intro h
    rw [h,IntermediateField.map_bot] at hm
    have hu := congrArg fixingSubgroup hm
    unfold W at hu
    rw [fixingSubgroup_bot,fixingSubgroup_fixedField] at hu
    exact hH (Subgroup.comap_injective hi (by rw [Subgroup.comap_top];exact hu.symm))
  have htop : F ≠ ⊤ := by
    intro h
    rw [h] at hm
    have hf : (⊤ : IntermediateField ℚ K).map σ = σ.fieldRange := by
      ext y
      simp [IntermediateField.mem_map,AlgHom.mem_fieldRange]
    rw [hf] at hm
    have hu := congrArg fixingSubgroup hm
    unfold W at hu
    rw [fixingSubgroup_fixedField] at hu
    exact hl.ne hu
  have hl' : 0 < finrank ℚ F := finrank_pos
  have hr' : 0 < finrank F K := finrank_pos
  have hf : finrank ℚ F ≠ 1 := fun h => hb (IntermediateField.finrank_eq_one_iff.mp h)
  have hg : finrank F K ≠ 1 := fun h => htop (IntermediateField.finrank_eq_one_iff_eq_top.mp h)
  exact ⟨F,by omega,by omega⟩
end Matrices
namespace Matrices
open Polynomial Finset Module NumberField IntermediateField
variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K]
set_option maxHeartbeats 1100000 in
theorem exceptional_extend {x : K} (hg : F⟮x⟯ = ⊤)
    (σ : F →ₐ[ℚ] ℂ) {z : ℂ} (hz : z ∈ ((minpoly F x).map σ.toRingHom).roots) :
    ∃ φ : K →ₐ[ℚ] ℂ, φ x = z ∧ ∀ b : F, φ (algebraMap F K b) = σ b := by
  let : Algebra F ℂ := σ.toRingHom.toAlgebra
  have : IsScalarTower ℚ F ℂ := IsScalarTower.of_algebraMap_eq fun a => (σ.commutes a).symm
  let pb := (IntermediateField.adjoin.powerBasis (IsIntegral.of_finite F x)).map ((IntermediateField.equivOfEq hg).trans IntermediateField.topEquiv)
  have hgen : pb.gen = x := by simp [pb]
  have hv : aeval z (minpoly F pb.gen) = 0 := by
    rw [hgen,aeval_def,←eval_map]
    exact isRoot_of_mem_roots hz
  let φ := pb.lift z hv
  refine ⟨φ.restrictScalars ℚ,?_,fun b => φ.commutes b⟩
  change φ x = z
  exact (congrArg φ hgen.symm).trans (pb.lift_gen z hv)
set_option maxHeartbeats 1100000 in
theorem exceptional_relative_inj {x : K} (hg : ℚ⟮x⟯ = ⊤) :
    Function.Injective (fun σ : F →ₐ[ℚ] ℂ => (minpoly F x).map σ.toRingHom) := by
  have hg' : F⟮x⟯ = ⊤ := adjoin_eq_top_of_adjoin_eq_top _ hg
  intro σ τ he; dsimp only at he
  have hi := IsIntegral.of_finite F x
  have hn := (minpoly.monic hi).map σ.toRingHom
  have hd : ((minpoly F x).map σ.toRingHom).natDegree ≠ 0 := by
    rw [(minpoly.monic hi).natDegree_map];exact (minpoly.natDegree_pos hi).ne'
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ (degree_ne_of_natDegree_ne hd)
  have hv := (mem_roots hn.ne_zero).mpr hz
  obtain ⟨φ,hφ,hφ'⟩ := exceptional_extend hg' σ hv
  obtain ⟨ψ,hψ,hψ'⟩ := exceptional_extend hg' τ (he ▸ hv)
  have heq : φ = ψ := (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ
    (fun _ => IsAlgClosed.splits _) x).mp hg (hφ.trans hψ.symm)
  ext b
  rw [← hφ',← hψ',heq]
set_option maxHeartbeats 1100000 in
theorem exceptional_relative_coeff {x : K} (hg : F⟮x⟯ = ⊤)
    {R : ℝ} (hr : 0 ≤ R) (hx : house x ≤ R) (hi : IsIntegral ℤ x) (j : ℕ) :
    IsIntegral ℤ ((minpoly F x).coeff j) ∧
    house ((minpoly F x).coeff j) ≤ 2^(finrank F K) * R^(finrank F K - j) := by
  have hm := minpoly.monic (.of_finite F x)
  have hd := (Field.primitive_element_iff_minpoly_natDegree_eq F x).mp hg
  constructor
  · exact Polynomial.isIntegral_coeff_of_dvd _ _ (minpoly.monic hi) hm
      (minpoly.dvd_map_of_isScalarTower ℤ F x) j
  apply exceptional_house_iff.mpr
  intro σ
  let τ : F →ₐ[ℚ] ℂ := σ.toRatAlgHom
  have hh (z : ℂ) (hz : z ∈ ((minpoly F x).map σ).roots) : ‖z‖ ≤ R := by
    obtain ⟨φ,hφ,_⟩ := exceptional_extend hg τ hz
    rw [← hφ]
    exact (norm_embedding_le_house x φ.toRingHom).trans hx
  have hv := coeff_le_of_roots_le j hm (IsAlgClosed.splits _) hh
  rw [coeff_map,hd,mul_comm] at hv
  refine hv.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast Nat.choose_le_two_pow _ _
end Matrices
namespace Matrices
open Polynomial Finset Module NumberField IntermediateField
set_option maxHeartbeats 1100000 in
theorem exceptional_grid {I : Type*} [Fintype I] {m : ℕ} (u : I → ℂ[X])
    (hi : Function.Injective u) (hd : ∀ i, (u i).natDegree ≤ m) :
    ∃ c : ℕ, c ≤ (Fintype.card I)^2*m ∧ Function.Injective (fun i => (u i).eval (c:ℂ)) := by
  classical
  let V := (univ : Finset (I × I)).filter (fun a => a.1 ≠ a.2)
  let v (a : I × I) := u a.1 - u a.2
  let p := ∏ a ∈ V, v a
  have hn : p ≠ 0 := prod_ne_zero_iff.mpr (fun a ha =>
    sub_ne_zero.mpr (hi.ne (mem_filter.mp ha).2))
  have hl : p.natDegree ≤ (Fintype.card I)^2*m := calc
    _ ≤ ∑ a ∈ V, (v a).natDegree := natDegree_prod_le V v
    _ ≤ ∑ _ ∈ V,m := sum_le_sum (fun a _ => (natDegree_sub_le _ _).trans (max_le (hd a.1) (hd a.2)))
    _ ≤ _ := by
      have hh : V.card ≤ (Fintype.card I)^2 :=
        (card_filter_le _ _).trans_eq (by simp [pow_two])
      simpa using Nat.mul_le_mul_right m hh
  have h : ∃ c : ℕ, c ≤ (Fintype.card I)^2*m ∧ p.eval (c:ℂ) ≠ 0 := by
    by_contra! h
    let N := (Fintype.card I)^2*m
    have hh : (range (N+1)).image (Nat.cast : ℕ → ℂ) ⊆ p.roots.toFinset := by
      intro z hz
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
      exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (h c (Nat.lt_succ_iff.mp (mem_range.mp hc))))
    have he := (card_le_card hh).trans ((Multiset.toFinset_card_le _).trans (card_roots' p))
    rw [card_image_of_injective _ Nat.cast_injective,card_range] at he
    exact (Nat.not_succ_le_self N) (he.trans hl)
  obtain ⟨c,hc,hv⟩ := h
  refine ⟨c,hc,?_⟩
  intro i j hij
  by_contra hne
  unfold p at hv
  rw [eval_prod] at hv
  exact (prod_ne_zero_iff.mp hv (i,j) (mem_filter.mpr ⟨mem_univ _,hne⟩))
    (by unfold v;rw [eval_sub]; exact sub_eq_zero.mpr hij)
set_option maxHeartbeats 1100000 in
theorem exceptional_grid_generator {F : Type*} [Field F] [NumberField F]
    (p : F[X]) (hi : Function.Injective (fun σ : F →ₐ[ℚ] ℂ => p.map σ.toRingHom)) :
    ∃ c : ℕ, c ≤ (finrank ℚ F)^2 * p.natDegree ∧ ℚ⟮p.eval (c:F)⟯ = ⊤ := by
  classical
  obtain ⟨c,hc,hg⟩ := exceptional_grid _ hi (fun _ => natDegree_map_le)
  refine ⟨c,by rwa [AlgHom.card ℚ F ℂ] at hc,?_⟩
  apply (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ (fun _ => IsAlgClosed.splits _) _).mpr
  intro σ τ he
  apply hg
  have hh (φ : F →ₐ[ℚ] ℂ) : (p.map φ.toRingHom).eval (c:ℂ) = φ (p.eval (c:F)) := by
    have hh := eval_map_apply (p := p) φ.toRingHom (c:F); rw [map_natCast] at hh; exact hh
  exact (hh σ).trans (he.trans (hh τ).symm)
end Matrices
namespace Matrices
open Polynomial Finset Module NumberField IntermediateField
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalThetaConstant (d m : ℕ) : ℝ :=
  (m+1 : ℝ)*2^m*(1+(d:ℝ)^2*m)^m
set_option maxHeartbeats 1100000 in
theorem exceptional_theta_bound {F : Type*} [Field F] [NumberField F]
    {p : F[X]} {d m c : ℕ} (hd : p.natDegree = m) (hc : c ≤ d^2*m)
    {R : ℝ} (hr : 1 ≤ R)
    (hi : ∀ j, IsIntegral ℤ (p.coeff j) ∧ house (p.coeff j) ≤ 2^m*R^(m-j)) :
    IsIntegral ℤ (p.eval (c:F)) ∧ house (p.eval (c:F)) ≤ exceptionalThetaConstant d m * R^m := by
  have hr0 : 0 < R := by linarith
  rw [eval_eq_sum_range,hd]
  refine ⟨IsIntegral.sum _ (fun j _ => (hi j).1.mul ((isIntegral_natCast _).pow _)),?_⟩
  apply exceptional_house_iff.mpr
  intro σ
  rw [map_sum]
  let D := 1+(d:ℝ)^2*m
  have hd1 : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hc' : (c:ℝ) ≤ D := by
    have hh : (c:ℝ) ≤ (d:ℝ)^2*m := by exact_mod_cast hc
    unfold D;linarith
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (m+1), (2:ℝ)^m*R^m*D^m := by
      refine sum_le_sum (fun j hj => ?_)
      rw [map_mul,map_pow,map_natCast,norm_mul,norm_pow,Complex.norm_natCast]
      exact mul_le_mul ((norm_embedding_le_house _ _).trans ((hi j).2.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (Nat.sub_le _ _)) (by positivity))))
        ((pow_le_pow_left₀ (by positivity) hc' _).trans
          (pow_le_pow_right₀ hd1 (Nat.lt_succ_iff.mp (mem_range.mp hj)))) (by positivity) (by positivity)
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      unfold exceptionalThetaConstant D
      ring
end Matrices
end
section -- ExceptionalTowerSelect
namespace Matrices
open Polynomial Finset Module NumberField IntermediateField
set_option maxHeartbeats 1100000 in
def ExceptionalThetaWeight (d m : ℕ) (R : ℝ) (P : ℤ[X]) : Prop :=
  P.Monic ∧ P.natDegree = d ∧
  ∀ j, |(P.coeff j:ℝ)| ≤ 2^d * (exceptionalThetaConstant d m * R^m)^(d-j)
set_option maxHeartbeats 1100000 in
def ExceptionalTowerLift (d m c : ℕ) (R : ℝ) (q : ℚ[X]) (f : ℚ[X]) : Prop :=
  ∃ _hq : Fact (Irreducible q), let F := AdjoinRoot q
  finrank ℚ F = d ∧
  ∃ b : F[X], b.Monic ∧ b.natDegree = m ∧ b.eval (c:F) = AdjoinRoot.root q ∧
    b ∣ f.map (algebraMap ℚ F) ∧
    ∀ j, IsIntegral ℤ (b.coeff j) ∧ house (b.coeff j) ≤ 2^m * R^(m-j)
set_option maxHeartbeats 1100000 in
theorem exceptional_tower_lift {F : Type*} [Field F] [NumberField F]
    {f : ℚ[X]} {p : F[X]} (hm : p.Monic) (hdiv : p ∣ f.map (algebraMap ℚ F))
    {d m c : ℕ} (hF : finrank ℚ F = d) (hd : p.natDegree = m) (hc : c ≤ d^2*m)
    {R : ℝ} (hr : 1 ≤ R)
    (hi : ∀ j, IsIntegral ℤ (p.coeff j) ∧ house (p.coeff j) ≤ 2^m*R^(m-j))
    (hg : ℚ⟮p.eval (c:F)⟯ = ⊤) :
    ∃ P : ℤ[X], ExceptionalThetaWeight d m R P ∧
      ExceptionalTowerLift d m c R (P.map (algebraMap ℤ ℚ)) f := by
  let x := p.eval (c:F)
  let q := minpoly ℚ x
  have hx : IsIntegral ℚ x := .of_finite ℚ x
  have hq : Fact (Irreducible q) := ⟨minpoly.irreducible hx⟩
  let e : AdjoinRoot q ≃ₐ[ℚ] F := (adjoinRootEquivAdjoin ℚ hx).trans
    ((equivOfEq hg).trans topEquiv)
  have he : e (AdjoinRoot.root q) = x := by
    unfold e
    erw [AlgEquiv.trans_apply,adjoinRootEquivAdjoin_apply_root]
    rfl
  have hR : 0 < R := by linarith
  obtain ⟨ha,hb⟩ := exceptional_theta_bound hd hc hr hi
  have hdeg : finrank ℚ (AdjoinRoot q) = d := e.toLinearEquiv.finrank_eq.trans hF
  have hp : (minpoly ℤ x).natDegree = d := by
    rw [← (minpoly.monic ha).natDegree_map (algebraMap ℤ ℚ),exceptional_minpoly_int ha]
    exact (exceptional_root_degree q).symm.trans hdeg
  refine ⟨minpoly ℤ x,⟨minpoly.monic ha,hp,?_⟩,?_⟩
  · intro j
    have hh := exceptional_vieta (by unfold exceptionalThetaConstant;positivity) hb ha e j
    exact hp ▸ hh
  rw [exceptional_minpoly_int ha]
  let i := e.symm.toRingEquiv.toRingHom
  refine ⟨hq,hdeg,p.map i,hm.map _,(hm.natDegree_map _).trans hd,?_,?_,?_⟩
  · have hh := eval_map_apply (p := p) i (c:F)
    rw [map_natCast] at hh
    exact hh.trans (e.symm_apply_eq.mpr he.symm)
  · have hh := Polynomial.map_dvd i hdiv
    rw [Polynomial.map_map] at hh
    have hcomp : i.comp (algebraMap ℚ F) = algebraMap ℚ (AdjoinRoot q) := RingHom.ext e.symm.commutes
    rw [hcomp] at hh
    exact hh
  · intro j
    rw [coeff_map]
    exact ⟨(hi j).1.map i.toIntAlgHom,(exceptional_house_equiv e.symm (p.coeff j)).le.trans (hi j).2⟩
end Matrices
namespace Matrices
open Polynomial Finset Module NumberField
set_option maxHeartbeats 1100000 in
theorem exceptional_encode {A B : Type*} [DecidableEq B] {D l : ℕ} (S : Finset A)
    (u : A → ℕ → B) {C R : ℝ}
    (hi : ∀ a ∈ S, ∀ b ∈ S, (∀ j < D, u a j = u b j) → a = b)
    (hc : ∀ j < D, ((S.image fun a => u a j).card:ℝ) ≤ C * R^(l*(j+1))) :
    (S.card:ℝ) ≤ C^D * R^(l*((D+1)*D/2)) := by
  let V (j : Fin D) := S.image (fun a => u a j)
  let v (a : S) (j : Fin D) : ↥(V j) := ⟨u a j,mem_image_of_mem _ a.property⟩
  have hv : Function.Injective v := fun a b he => Subtype.ext (hi _ a.property _ b.property
    (fun j hj => congrArg Subtype.val (congrFun he ⟨j,hj⟩)))
  have hh := Fintype.card_le_of_injective v hv
  rw [Fintype.card_pi,Fintype.card_coe] at hh
  simp only [Fintype.card_coe] at hh
  refine le_trans (Nat.cast_le.mpr hh) ?_
  rw [Nat.cast_prod]
  refine le_trans (b := ∏ j : Fin D, C*R^(l*(j.val+1)))
    (prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j _ => hc j j.isLt)) ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,←mul_sum]
  have hs : ∑ j : Fin D,(j.val+1) = (D+1)*D/2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => j+1)]
    simpa only [sum_range_succ' (fun j => j) D,add_zero,Nat.add_sub_cancel] using sum_range_id (D+1)
  rw [hs]
end Matrices
namespace Matrices
open Polynomial Finset Module NumberField
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalThetaBox (d m : ℕ) : ℝ :=
  (2*(2^d * exceptionalThetaConstant d m ^ d)+2)^d
set_option maxHeartbeats 1100000 in
theorem exceptional_theta_count {d m : ℕ} {R : ℝ} (hr : 1 ≤ R)
    (S : Finset ℤ[X]) (h : ∀ P ∈ S, ExceptionalThetaWeight d m R P) :
    (S.card:ℝ) ≤ exceptionalThetaBox d m * R^(m*(d*(d+1)/2)) := by
  classical
  have hr' : 0 < R := by linarith
  have hC : 1 ≤ exceptionalThetaConstant d m := by
    unfold exceptionalThetaConstant
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_left (by positivity)) (one_le_pow₀ (by norm_num)))
        (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hC' : 0 < exceptionalThetaConstant d m := by linarith
  rw [Nat.mul_comm d (d+1)]
  refine exceptional_encode (D := d) S (fun P j => P.coeff (d-1-j)) ?_ ?_
  · intro P hp Q hq he
    obtain ⟨hm,hd,_⟩ := h P hp
    obtain ⟨hm',hd',_⟩ := h Q hq
    apply (ext_iff_natDegree_le hd.le hd'.le).mpr
    intro i hi
    by_cases h : i = d
    · rw [h,←hd,hm.coeff_natDegree,hd,←hd',hm'.coeff_natDegree]
    simpa only [show d-1-(d-1-i) = i by omega] using he (d-1-i) (by omega)
  intro j hj
  let Y := 2^d * exceptionalThetaConstant d m ^ d
  have hy : 0 < Y := by unfold Y; positivity
  have hu : 1 ≤ R^(m*(j+1)) := one_le_pow₀ hr
  refine (exceptional_integer_count _ (R := Y*R^(m*(j+1))) (by positivity) ?_).trans ?_
  · intro a ha
    obtain ⟨P,hp,rfl⟩ := mem_image.mp ha
    refine ((h P hp).2.2 (d-1-j)).trans ?_
    rw [show d-(d-1-j) = j+1 by omega,mul_pow,←pow_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC hj) (by positivity)) (by positivity)
  change 2*(Y*R^(m*(j+1)))+2 ≤ (2*Y+2)*R^(m*(j+1))
  linarith
set_option maxHeartbeats 1100000 in
theorem exceptional_poly_recover {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m)
    {p q : F[X]} (hp : p.Monic) (hq : q.Monic) (hd : p.natDegree = m) (hd' : q.natDegree = m)
    {x : F} (he : p.eval x = q.eval x)
    (hc : ∀ j < m-1,p.coeff (m-1-j) = q.coeff (m-1-j)) : p = q := by
  have hu (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ m) : p.coeff i = q.coeff i := by
    by_cases h : i = m
    · rw [h,←hd,hp.coeff_natDegree,hd,←hd',hq.coeff_natDegree]
    simpa only [show m-1-(m-1-i) = i by omega] using hc (m-1-i) (by omega)
  apply (ext_iff_natDegree_le hd.le hd'.le).mpr
  intro i hi
  by_cases hz : i = 0
  · rw [eval_eq_sum_range,eval_eq_sum_range,hd,hd',sum_range_succ',sum_range_succ'] at he
    have hh : ∑ j ∈ range m,p.coeff (j+1)*x^(j+1) =
        ∑ j ∈ range m,q.coeff (j+1)*x^(j+1) :=
      sum_congr rfl fun j hj => by rw [hu (j+1) (by omega) (mem_range.mp hj)]
    rw [hh] at he
    simpa [hz] using add_left_cancel he
  exact hu i (by omega) hi
end Matrices
namespace Matrices
open Polynomial Finset Module NumberField
set_option maxHeartbeats 1100000 in
theorem exceptional_same_factor {F : Type*} [Field F] [NumberField F]
    {f g : ℚ[X]} (hm : f.Monic) (hm' : g.Monic) (hd : f.natDegree = g.natDegree)
    (hi : Irreducible f) {p : F[X]} (hp : 0 < p.natDegree)
    (hx : p ∣ f.map (algebraMap ℚ F)) (hy : p ∣ g.map (algebraMap ℚ F)) : f = g := by
  rcases hi.isCoprime_or_dvd g with hc|hv
  · have hu := ((hc.map (Polynomial.mapRingHom (algebraMap ℚ F))).isUnit_of_dvd' hx hy)
    exact (hp.ne' (natDegree_eq_zero_of_isUnit hu)).elim
  exact (eq_of_monic_of_dvd_of_natDegree_le hm hm' hv hd.ge).symm
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalFibreBox (d m : ℕ) : ℝ := ((1+2*2^m)^d : ℝ)^(m-1)
set_option maxHeartbeats 1100000 in
theorem exceptional_tower_fibre {d m c n : ℕ} (hm : 2 ≤ m)
    {R : ℝ} (hr : 1 ≤ R) {q : ℚ[X]} (S : Finset ℚ[X])
    (h : ∀ f ∈ S, f.Monic ∧ f.natDegree = n ∧ Irreducible f ∧ ExceptionalTowerLift d m c R q f) :
    (S.card:ℝ) ≤ exceptionalFibreBox d m * R^(d*(m*(m-1)/2)) := by
  classical
  have hr' : 0 < R := by linarith
  rcases S.eq_empty_or_nonempty with h0|⟨f,hf⟩
  · rw [h0,card_empty,Nat.cast_zero]; unfold exceptionalFibreBox; positivity
  obtain ⟨hq,hd,_⟩ := (h f hf).2.2.2
  let F := AdjoinRoot q
  have hE (f) (hf : f ∈ S) : ∃ b : F[X], b.Monic ∧ b.natDegree = m ∧
      b.eval (c:F) = AdjoinRoot.root q ∧ b ∣ f.map (algebraMap ℚ F) ∧
      ∀ j, IsIntegral ℤ (b.coeff j) ∧ house (b.coeff j) ≤ 2^m * R^(m-j) := by
    obtain ⟨_,_,hb⟩ := (h f hf).2.2.2
    exact hb
  choose! b hb using hE
  let u (f : ℚ[X]) (j : ℕ) := (b f).coeff (m-1-j)
  have he : m*(m-1)/2 = (m-1+1)*(m-1)/2 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [he]
  refine exceptional_encode (D := m-1) S u ?_ ?_
  · intro f hf g hg heq
    obtain ⟨hmf,hdf,hif,_⟩ := h f hf
    obtain ⟨hmg,hdg,_⟩ := h g hg
    obtain ⟨hp,hp',he',hdiv,_⟩ := hb f hf
    obtain ⟨ht,ht',he'',hdiv',_⟩ := hb g hg
    have hh := exceptional_poly_recover (by omega : 1 ≤ m) hp ht hp' ht' (he'.trans he''.symm) heq
    rw [← hh] at hdiv'
    exact exceptional_same_factor hmf hmg (hdf.trans hdg.symm) hif (by omega : 0 < (b f).natDegree) hdiv hdiv'
  intro j hj
  let V := S.image (fun f => u f j)
  have hu (z : V) : IsIntegral ℤ z.val ∧ house z.val ≤ 2^m * R^(j+1) := by
    obtain ⟨f,hf,he⟩ := mem_image.mp z.property
    rw [←he,← show m-(m-1-j) = j+1 by omega]
    exact (hb f hf).2.2.2.2 _
  have hv := exceptional_integer_pack (by positivity : 0 ≤ 2^m * R^(j+1))
    (fun z : V => z.val) (fun z => (hu z).2) (fun z => (hu z).1) Subtype.val_injective
  change finrank ℚ F = d at hd
  rw [Fintype.card_coe,hd] at hv
  refine hv.trans ?_
  rw [Nat.mul_comm d (j+1),pow_mul,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  linarith [one_le_pow₀ (n := j+1) hr]
end Matrices
namespace Matrices
open Polynomial Finset Module NumberField IntermediateField
set_option maxHeartbeats 1100000 in
def ExceptionalTowerSelected (d m : ℕ) (R : ℝ) (f : ℚ[X]) : Prop :=
  ∃ c : ℕ, c ≤ d^2*m ∧ ∃ P : ℤ[X], ExceptionalThetaWeight d m R P ∧
    ExceptionalTowerLift d m c R (P.map (algebraMap ℤ ℚ)) f
set_option maxHeartbeats 1100000 in
theorem exceptional_tower_select {n : ℕ} (hn : 5 ≤ n) {T : ℝ} (ht : 1 ≤ T)
    {f : ℚ[X]} (h : f ∈ exceptionalPolynomials n T) (hp : ¬ExceptionalPrimitiveCase f) :
    f.Monic ∧ f.natDegree = n ∧ Irreducible f ∧
      ∃ d m : ℕ, 2 ≤ d ∧ 2 ≤ m ∧ d*m = n ∧
      ExceptionalTowerSelected d m (exceptionalRootRadius n * T) f := by
  classical
  have hf : Fact (Irreducible f) := ⟨(mem_filter.mp h).2.1⟩
  obtain ⟨hm,hd,_,hi,_,hb⟩ := exceptional_original (by omega : 2 ≤ n) ht h
  have he := (exceptional_root_degree f).trans hd
  have hL : IsGalois ℚ f.SplittingField := by
    exact { to_normal := Polynomial.SplittingField.instNormal f }
  have hh : Nontrivial (AdjoinRoot f →ₐ[ℚ] f.SplittingField) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [exceptional_embedding_card,he];omega)
  obtain ⟨F,hd',hm'⟩ := exceptional_intermediate (K := AdjoinRoot f) (L := f.SplittingField)
    (fun h => hp ⟨hf,h⟩)
  let x := AdjoinRoot.root f
  let d := finrank ℚ F
  let m := finrank F (AdjoinRoot f)
  refine ⟨hm,hd,hf.out,d,m,hd',hm',(finrank_mul_finrank ℚ F (AdjoinRoot f)).trans he,?_⟩
  have hg : ℚ⟮x⟯ = ⊤ := adjoin_root_eq_top f
  have hg' : F⟮x⟯ = ⊤ := adjoin_eq_top_of_adjoin_eq_top _ hg
  have hd'' := (Field.primitive_element_iff_minpoly_natDegree_eq F x).mp hg'
  obtain ⟨c,hc,hc'⟩ := exceptional_grid_generator (minpoly F x) (exceptional_relative_inj hg)
  rw [hd''] at hc
  have hR := one_le_mul_of_one_le_of_one_le (exceptionalRootRadius_one n) ht
  have hv : minpoly F x ∣ f.map (algebraMap ℚ F) := by
    have hh := minpoly.dvd_map_of_isScalarTower ℚ F x
    have hq : minpoly ℚ x = f := AdjoinRoot.minpoly_powerBasis_gen_of_monic hm
    erw [hq] at hh
    exact hh
  exact ⟨c,hc,exceptional_tower_lift (minpoly.monic (.of_finite F x)) hv rfl hd'' hc hR
    (exceptional_relative_coeff hg' (zero_le_one.trans hR) hb hi) hc'⟩
end Matrices
end
section -- PrescribedLayers
namespace Matrices
open Polynomial Module LinearMap Submodule
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
set_option maxHeartbeats 1100000 in
def columnLayer (F : Module.End K V) (j : ℕ) :=
  (ker (F^(j+1))).map (F^j)
variable [FiniteDimensional K V]
set_option maxHeartbeats 1100000 in
def primaryColumn (A : Module.End K V) (p : K[X]) (j : ℕ) :=
  finrank K (columnLayer (aeval A p) j) / p.natDegree
end
end Matrices
end
section -- PrescribedModel
namespace Matrices
open Polynomial Module LinearMap Finset
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
namespace Prescribed
variable {n r : ℕ}
set_option maxHeartbeats 1100000 in
structure Factors (n r : ℕ) where
  p : Fin r → ℚ[X]
  e : Fin r → ℕ
  monic : ∀ i,(p i).Monic
  integral : ∀ i, ∃ f : ℤ[X], f.Monic ∧ f.map (Int.castRingHom ℚ) = p i
  irred : ∀ i,Irreducible (p i)
  coprime : Pairwise fun i j => IsCoprime (p i) (p j)
  pos : ∀ i, 0 < e i
  degree : ∑ i,(p i).natDegree * e i = n
set_option maxHeartbeats 1100000 in
abbrev Columns (n r : ℕ) := Fin r → Fin n → ℕ
set_option maxHeartbeats 1100000 in
def Factors.profile (F : Factors n r) (A : Mat n) : Columns n r :=
  fun i j => primaryColumn A.toLin' (F.p i) j.val
set_option maxHeartbeats 1100000 in
def count (n : ℕ) (f : ℚ[X]) (T : ℝ) :=
  (family .box T (fun A : Mat n => A.charpoly = f)).card
set_option maxHeartbeats 1100000 in
def UniformBound (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ f : ℤ[X], f.Monic → f.natDegree = n →
    ∀ {T : ℝ}, 2 ≤ T → (count n (f.map (Int.castRingHom ℚ)) T : ℝ) ≤
      C * T^((n:ℝ)*(n-1)/2+ε)
end Prescribed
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
end
end Matrices
end
section -- ImageHeight
namespace Matrices
open Module Submodule
variable {n : ℕ} {ι : Type*} {R : ℝ}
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
end Matrices
end
section -- ExceptionalTransfer
namespace Matrices
open Polynomial Finset Filter Real
set_option maxHeartbeats 1100000 in
def ExceptionalPolynomialBound (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T →
    ((exceptionalPolynomials n T).card : ℝ) ≤ C * T^((n:ℝ)*(n-1)/2+1/2+ε)
set_option maxHeartbeats 1100000 in
theorem charpolyMultiplicity_le_box (n : ℕ) (b : Body) (T : ℝ) (f : ℚ[X]) :
    charpolyMultiplicity n b T f ≤ Prescribed.count n f T := by
  apply card_le_card
  intro A hA
  obtain ⟨⟨he,_⟩,hf⟩ := mem_family.mp hA
  exact mem_family.mpr ⟨⟨he,by simp⟩,hf⟩
set_option maxHeartbeats 1100000 in
theorem exceptional_transfer {n : ℕ} (hn : 5 ≤ n) (b : Body)
    (hu : Prescribed.UniformBound n) (hp : ExceptionalPolynomialBound n)
    (ε : ℝ) (he : 0 < ε) :
    (fun T => (exceptionalCount n b T : ℝ) - reducibleCount n b T)
      =O[atTop] (fun T : ℝ => T^(((n^2-n+1:ℕ):ℝ)-1/2+ε)) := by
  classical
  obtain ⟨U,hU,h1⟩ := hu (ε/2) (by linarith)
  obtain ⟨P,hP,h2⟩ := hp (ε/2) (by linarith)
  refine Asymptotics.isBigO_iff.mpr ⟨P*U,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with T ht
  have ht0 : 0 < T := by linarith
  have h3 (f : ℚ[X]) (hf : f ∈ exceptionalPolynomials n T) :
      (charpolyMultiplicity n b T f : ℝ) ≤ U * T^((n:ℝ)*(n-1)/2+ε/2) := by
    refine le_trans (Nat.cast_le.mpr (charpolyMultiplicity_le_box n b T f)) ?_
    obtain ⟨g,hg,rfl⟩ := mem_image.mp (mem_filter.mp hf).1
    have hg' := (Set.Finite.mem_toFinset _).mp hg
    exact h1 g hg'.1 hg'.2.1 ht
  have hle : reducibleCount n b T ≤ exceptionalCount n b T := by
    rw [exceptional_decomposition (by omega : 0 < n)]
    omega
  rw [← Nat.cast_sub hle, exceptional_count_exact (by omega : 0 < n) b ht0.le,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), Nat.cast_sum]
  refine (sum_le_sum h3).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (h2 ht) (by positivity)).trans_eq ?_
  have hsq : n ≤ n^2 := by nlinarith
  rw [mul_mul_mul_comm, ← Real.rpow_add ht0, Nat.cast_add, Nat.cast_sub hsq, Nat.cast_pow,
    Nat.cast_one]
  congr 2
  ring
end Matrices
end
section -- ExceptionalBound
namespace Matrices
open Polynomial Finset Module NumberField
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalTowerConstant (d m : ℕ) : ℝ :=
  (d^2*m+1 : ℕ)* (exceptionalThetaBox d m * exceptionalFibreBox d m)
set_option maxHeartbeats 1100000 in
theorem exceptional_tower_count {d m n : ℕ} (hn : 5 ≤ n) (hd : 2 ≤ d) (hm : 2 ≤ m)
    (hn' : d*m = n) {R : ℝ} (hr : 1 ≤ R) (S : Finset ℚ[X])
    (h : ∀ f ∈ S, f.Monic ∧ f.natDegree = n ∧ Irreducible f ∧ ExceptionalTowerSelected d m R f) :
    (S.card:ℝ) ≤ exceptionalTowerConstant d m * R^(n*(n-1)/2) := by
  classical
  have hr' : 0 < R := by linarith
  have hh (f) (hf : f ∈ S) : ∃ c : ℕ, ∃ P : ℤ[X], c ≤ d^2*m ∧
      ExceptionalThetaWeight d m R P ∧ ExceptionalTowerLift d m c R (P.map (algebraMap ℤ ℚ)) f := by
    obtain ⟨c,hc,P,hP,hL⟩ := (h f hf).2.2.2
    exact ⟨c,P,hc,hP,hL⟩
  choose! c P hv using hh
  have hcard : ((S.image c).card:ℝ) ≤ ((d^2*m+1:ℕ):ℝ) := by
    apply Nat.cast_le.mpr
    rw [←card_range (d^2*m+1)]
    refine card_le_card ?_
    intro z hz
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (hv f hf).1)
  have ht : 0 ≤ exceptionalThetaBox d m := by unfold exceptionalThetaBox exceptionalThetaConstant; positivity
  have hf : 0 ≤ exceptionalFibreBox d m := by unfold exceptionalFibreBox; positivity
  rw [exceptionalTowerConstant,mul_assoc]
  refine le_trans (exceptional_fibres S c ?_) (mul_le_mul_of_nonneg_right hcard (by positivity))
  intro z _
  let A := S.filter fun f => c f = z
  have hp := exceptional_theta_count (d := d) (m := m) hr (A.image P) (by
    intro Q hQ; obtain ⟨f,hf,rfl⟩ := mem_image.mp hQ; exact (hv f (mem_filter.mp hf).1).2.1)
  have hu := exceptional_fibres A P (fun Q _ => exceptional_tower_fibre (d := d) (n := n)
    (c := z) hm hr (q := Q.map (algebraMap ℤ ℚ)) _ (by
      intro f hf
      obtain ⟨hf,hq⟩ := mem_filter.mp hf
      obtain ⟨hf,hz⟩ := mem_filter.mp hf
      exact ⟨(h f hf).1,(h f hf).2.1,(h f hf).2.2.1,by rw [←hz,←hq];exact (hv f hf).2.2⟩))
  refine hu.trans ((mul_le_mul_of_nonneg_right hp (by positivity)).trans ?_)
  rw [mul_mul_mul_comm,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by
    subst n
    exact imprimitive_cost hd hm hn)) (by positivity)
end Matrices
namespace Matrices
open Polynomial Finset Module NumberField
set_option maxHeartbeats 1100000 in
noncomputable def exceptionalImprimitiveConstant (n : ℕ) : ℝ :=
  ∑ p ∈ range (n+1) ×ˢ range (n+1), exceptionalTowerConstant p.1 p.2
set_option maxHeartbeats 1100000 in
theorem exceptionalTowerConstant_nonneg (d m : ℕ) : 0 ≤ exceptionalTowerConstant d m := by
  unfold exceptionalTowerConstant exceptionalThetaBox exceptionalThetaConstant exceptionalFibreBox
  positivity
set_option maxHeartbeats 1100000 in
theorem exceptionalImprimitiveConstant_nonneg (n : ℕ) : 0 ≤ exceptionalImprimitiveConstant n :=
  sum_nonneg fun _ _ => exceptionalTowerConstant_nonneg _ _
set_option maxHeartbeats 1100000 in
theorem exceptional_imprimitive_bound {n : ℕ} (hn : 5 ≤ n) {T : ℝ} (ht : 1 ≤ T)
    (S : Finset ℚ[X]) (hs : S ⊆ exceptionalPolynomials n T)
    (hi : ∀ f ∈ S, ¬ExceptionalPrimitiveCase f) :
    (S.card:ℝ) ≤ exceptionalImprimitiveConstant n *
      (exceptionalRootRadius n * T)^(n*(n-1)/2) := by
  classical
  let R := exceptionalRootRadius n*T
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le (exceptionalRootRadius_one n) ht
  have hr' : 0 < R := by linarith
  have hh (f) (hf : f ∈ S) := exceptional_tower_select hn ht (hs hf) (hi f hf)
  choose! d m h using (fun f hf => (hh f hf).2.2.2)
  let u (f : ℚ[X]) := (d f,m f)
  let Z := range (n+1) ×ˢ range (n+1)
  have hu (f) (hf : f ∈ S) : u f ∈ Z := by
    obtain ⟨hd,hm,he,_⟩ := h f hf
    have hl := Nat.mul_le_mul_left (d f) (by omega : 1 ≤ m f)
    have hr := Nat.mul_le_mul_right (m f) (by omega : 1 ≤ d f)
    simp only [u,Z,mem_product,mem_range]
    omega
  have he := sum_fiberwise_of_maps_to (s := S) (t := Z) (g := u) hu (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [← he,exceptionalImprimitiveConstant,sum_mul]
  apply sum_le_sum
  rintro ⟨a,b⟩ _
  let A := S.filter fun f => u f = (a,b)
  rcases A.eq_empty_or_nonempty with h0|⟨f,hf⟩
  · have hc := exceptionalTowerConstant_nonneg a b
    change (A.card:ℝ) ≤ exceptionalTowerConstant a b * R^(n*(n-1)/2)
    rw [h0,card_empty,Nat.cast_zero]; positivity
  obtain ⟨hfS,he⟩ := mem_filter.mp hf
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  subst a b
  obtain ⟨hd,hm,he,_⟩ := h f hfS
  refine exceptional_tower_count hn hd hm he hr _ ?_
  intro g hg
  obtain ⟨hg,hfg⟩ := mem_filter.mp hg
  obtain ⟨ha,hb⟩ := Prod.mk.inj hfg
  exact ⟨(hh g hg).1,(hh g hg).2.1,(hh g hg).2.2.1,by
    rw [←ha,←hb];exact (h g hg).2.2.2⟩
end Matrices
namespace Matrices
open Polynomial Finset Filter Real
set_option maxHeartbeats 1100000 in
theorem exceptional_polynomial_bound {n : ℕ} (hn : 5 ≤ n) : ExceptionalPolynomialBound n := by
  classical
  intro ε he
  obtain ⟨B,hb,hp⟩ := exceptional_primitive_bound hn he
  have hc := exceptionalImprimitiveConstant_nonneg n
  have hL : 0 < exceptionalRootRadius n := zero_lt_one.trans_le (exceptionalRootRadius_one n)
  refine ⟨B + exceptionalImprimitiveConstant n * (exceptionalRootRadius n)^(n*(n-1)/2),
    by positivity,?_⟩
  intro T ht
  have ht1 : 1 ≤ T := by linarith
  let S := exceptionalPolynomials n T
  have hu := hp ht (S.filter ExceptionalPrimitiveCase)
    (filter_subset _ _) (fun _ hf => (mem_filter.mp hf).2)
  have hv := exceptional_imprimitive_bound hn ht1 (S.filter fun f => ¬ ExceptionalPrimitiveCase f)
    (filter_subset _ _) (fun _ hf => (mem_filter.mp hf).2)
  rw [mul_pow,←mul_assoc] at hv
  have he' : ((n*(n-1)/2:ℕ):ℝ) ≤ (n:ℝ)*(n-1)/2 + 1/2 + ε := by
    have hh : ((n*(n-1)/2:ℕ):ℝ)*2 ≤ ((n*(n-1):ℕ):ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (n*(n-1)) 2
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hh
    linarith
  have hh := Real.rpow_le_rpow_of_exponent_le ht1 he'
  rw [Real.rpow_natCast] at hh
  have hf := add_le_add hu (hv.trans (mul_le_mul_of_nonneg_left hh (by positivity)))
  rw [←Nat.cast_add,card_filter_add_card_filter_not,←add_mul] at hf
  exact hf
set_option maxHeartbeats 1100000 in
theorem exceptional_matrix_bound {n : ℕ} (hn : 5 ≤ n) (b : Body)
    (hu : Prescribed.UniformBound n) (ε : ℝ) (he : 0 < ε) :
    (fun T => (exceptionalCount n b T : ℝ) - reducibleCount n b T)
      =O[atTop] (fun T : ℝ => T^(((n^2-n+1:ℕ):ℝ)-1/2+ε)) :=
  exceptional_transfer hn b hu (exceptional_polynomial_bound hn) ε he
end Matrices
end
section -- QuarticWedge
namespace Matrices
open Matrix
set_option maxHeartbeats 1100000 in
abbrev IntSquare (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
set_option maxHeartbeats 1100000 in
def AlternatingMatrix {n : ℕ} (A : IntSquare n) : Prop :=
  ∀ i j, A i j = -A j i
set_option maxHeartbeats 1100000 in
theorem AlternatingMatrix.diag {n : ℕ} {A : IntSquare n} (ha : AlternatingMatrix A)
    (i : Fin n) : A i i = 0 := by linarith [ha i i]
set_option maxHeartbeats 1100000 in
def alternatingSix (a b c d e f g h i j k l m n p : ℤ) : IntSquare 6 :=
  !![0, a, b, c, d, e;
    -a, 0, f, g, h, i;
    -b, -f, 0, j, k, l;
    -c, -g, -j, 0, m, n;
    -d, -h, -k, -m, 0, p;
    -e, -i, -l, -n, -p, 0]
set_option maxHeartbeats 1100000 in
theorem alternatingSix_alt (a b c d e f g h i j k l m n p : ℤ) :
    AlternatingMatrix (alternatingSix a b c d e f g h i j k l m n p) := by
  intro u v
  fin_cases u <;> fin_cases v <;> simp [alternatingSix]
set_option maxHeartbeats 1100000 in
def quarticWedge (B : IntSquare 4) : IntSquare 6 :=
  alternatingSix (-B 3 0) (B 2 0) (-B 3 1) (B 2 1) (B 2 2+B 3 3)
    (-B 1 0) (-B 3 2) (-B 1 1-B 3 3) (-B 1 2) (B 1 1+B 2 2)
    (B 2 3) (-B 1 3) (B 0 1) (B 0 2) (B 0 3)
set_option maxHeartbeats 1100000 in
def quarticLift (A : IntSquare 6) : IntSquare 4 :=
  !![-A 0 5 + A 1 4 - A 2 3, 2*A 3 4, 2*A 3 5, 2*A 4 5;
    -2*A 1 2, -A 1 4 + A 2 3 - A 0 5, -2*A 1 5, -2*A 2 5;
    2*A 0 2, 2*A 0 4, A 0 5 + A 2 3 + A 1 4, 2*A 2 4;
    -2*A 0 1, -2*A 0 3, -2*A 1 3, A 0 5 - A 1 4 - A 2 3]
set_option maxHeartbeats 1100000 in
theorem quarticWedge_alt (B : IntSquare 4) : AlternatingMatrix (quarticWedge B) :=
  by apply alternatingSix_alt
set_option maxHeartbeats 1100000 in
theorem quarticLift_wedge {B : IntSquare 4} (hb : B.trace = 0) :
    quarticLift (quarticWedge B) = (2:ℤ) • B := by
  simp [Matrix.trace, Fin.sum_univ_succ] at hb
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quarticLift,quarticWedge,alternatingSix] <;> linarith
set_option maxHeartbeats 1100000 in
theorem quarticWedge_injective {A B : IntSquare 4} (ha : A.trace = 0) (hb : B.trace = 0)
    (he : quarticWedge A = quarticWedge B) : A = B := by
  have h := congrArg quarticLift he
  rw [quarticLift_wedge ha,quarticLift_wedge hb] at h
  ext i j
  exact mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) (congrArg (fun M => M i j) h)
end Matrices
end
section -- AlternatingPfaffian
namespace Matrices
open Matrix
set_option maxHeartbeats 1100000 in
def pfaffianSix (a b c d e f g h i j k l m n p : ℤ) :=
  a*(j*p-k*n+l*m)-b*(g*p-h*n+i*m)+c*(f*p-h*l+i*k)-
    d*(f*n-g*l+i*j)+e*(f*m-g*k+h*j)
set_option maxHeartbeats 1100000 in
def detThree (a b c d e f g h i : ℤ) :=
  a*e*i-a*f*h-b*d*i+b*f*g+c*d*h-c*e*g
set_option maxHeartbeats 1100000 in
theorem detThree_eq (A : IntSquare 3) : A.det =
    detThree (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2) :=
  Matrix.det_fin_three A
set_option maxHeartbeats 1100000 in
def detFour (x00 x01 x02 x03 x10 x11 x12 x13 x20 x21 x22 x23 x30 x31 x32 x33 : ℤ) : ℤ :=
  (-1)^0 * x00 * detThree x11 x12 x13 x21 x22 x23 x31 x32 x33 +
  (-1)^1 * x01 * detThree x10 x12 x13 x20 x22 x23 x30 x32 x33 +
  (-1)^2 * x02 * detThree x10 x11 x13 x20 x21 x23 x30 x31 x33 +
  (-1)^3 * x03 * detThree x10 x11 x12 x20 x21 x22 x30 x31 x32
set_option maxHeartbeats 1100000 in
theorem detFour_eq (A : IntSquare 4) : A.det = detFour
    (A 0 0) (A 0 1) (A 0 2) (A 0 3)
    (A 1 0) (A 1 1) (A 1 2) (A 1 3)
    (A 2 0) (A 2 1) (A 2 2) (A 2 3)
    (A 3 0) (A 3 1) (A 3 2) (A 3 3) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,detThree_eq,add_zero,← add_assoc]
  rfl
set_option maxHeartbeats 1100000 in
def detFive (x00 x01 x02 x03 x04 x10 x11 x12 x13 x14 x20 x21 x22 x23 x24 x30 x31 x32 x33 x34 x40 x41 x42 x43 x44 : ℤ) : ℤ :=
  (-1)^0 * x00 * detFour x11 x12 x13 x14 x21 x22 x23 x24 x31 x32 x33 x34 x41 x42 x43 x44 +
  (-1)^1 * x01 * detFour x10 x12 x13 x14 x20 x22 x23 x24 x30 x32 x33 x34 x40 x42 x43 x44 +
  (-1)^2 * x02 * detFour x10 x11 x13 x14 x20 x21 x23 x24 x30 x31 x33 x34 x40 x41 x43 x44 +
  (-1)^3 * x03 * detFour x10 x11 x12 x14 x20 x21 x22 x24 x30 x31 x32 x34 x40 x41 x42 x44 +
  (-1)^4 * x04 * detFour x10 x11 x12 x13 x20 x21 x22 x23 x30 x31 x32 x33 x40 x41 x42 x43
set_option maxHeartbeats 1100000 in
theorem detFive_eq (A : IntSquare 5) : A.det = detFive
    (A 0 0) (A 0 1) (A 0 2) (A 0 3) (A 0 4)
    (A 1 0) (A 1 1) (A 1 2) (A 1 3) (A 1 4)
    (A 2 0) (A 2 1) (A 2 2) (A 2 3) (A 2 4)
    (A 3 0) (A 3 1) (A 3 2) (A 3 3) (A 3 4)
    (A 4 0) (A 4 1) (A 4 2) (A 4 3) (A 4 4) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,detFour_eq,add_zero,← add_assoc]
  rfl
set_option maxHeartbeats 1100000 in
def detSix (x00 x01 x02 x03 x04 x05 x10 x11 x12 x13 x14 x15 x20 x21 x22 x23 x24 x25 x30 x31 x32 x33 x34 x35 x40 x41 x42 x43 x44 x45 x50 x51 x52 x53 x54 x55 : ℤ) : ℤ :=
  (-1)^0 * x00 * detFive x11 x12 x13 x14 x15 x21 x22 x23 x24 x25 x31 x32 x33 x34 x35 x41 x42 x43 x44 x45 x51 x52 x53 x54 x55 +
  (-1)^1 * x01 * detFive x10 x12 x13 x14 x15 x20 x22 x23 x24 x25 x30 x32 x33 x34 x35 x40 x42 x43 x44 x45 x50 x52 x53 x54 x55 +
  (-1)^2 * x02 * detFive x10 x11 x13 x14 x15 x20 x21 x23 x24 x25 x30 x31 x33 x34 x35 x40 x41 x43 x44 x45 x50 x51 x53 x54 x55 +
  (-1)^3 * x03 * detFive x10 x11 x12 x14 x15 x20 x21 x22 x24 x25 x30 x31 x32 x34 x35 x40 x41 x42 x44 x45 x50 x51 x52 x54 x55 +
  (-1)^4 * x04 * detFive x10 x11 x12 x13 x15 x20 x21 x22 x23 x25 x30 x31 x32 x33 x35 x40 x41 x42 x43 x45 x50 x51 x52 x53 x55 +
  (-1)^5 * x05 * detFive x10 x11 x12 x13 x14 x20 x21 x22 x23 x24 x30 x31 x32 x33 x34 x40 x41 x42 x43 x44 x50 x51 x52 x53 x54
set_option maxHeartbeats 1100000 in
theorem detSix_eq (A : IntSquare 6) : A.det = detSix
    (A 0 0) (A 0 1) (A 0 2) (A 0 3) (A 0 4) (A 0 5)
    (A 1 0) (A 1 1) (A 1 2) (A 1 3) (A 1 4) (A 1 5)
    (A 2 0) (A 2 1) (A 2 2) (A 2 3) (A 2 4) (A 2 5)
    (A 3 0) (A 3 1) (A 3 2) (A 3 3) (A 3 4) (A 3 5)
    (A 4 0) (A 4 1) (A 4 2) (A 4 3) (A 4 4) (A 4 5)
    (A 5 0) (A 5 1) (A 5 2) (A 5 3) (A 5 4) (A 5 5) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,detFive_eq,add_zero,← add_assoc]
  rfl
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem alternatingSix_det (a b c d e f g h i j k l m n p : ℤ) :
    (alternatingSix a b c d e f g h i j k l m n p).det =
      pfaffianSix a b c d e f g h i j k l m n p ^ 2 := by
  rw [detSix_eq]
  simp [alternatingSix]
  unfold detSix detFive detFour detThree pfaffianSix
  ring
end Matrices
end
section -- QuarticEven
namespace Matrices
open Matrix Polynomial
set_option maxHeartbeats 1100000 in
def quarticPf (B : IntSquare 4) : ℤ :=
  pfaffianSix (-B 3 0) (B 2 0) (-B 3 1) (B 2 1) (B 2 2+B 3 3)
    (-B 1 0) (-B 3 2) (-B 1 1-B 3 3) (-B 1 2) (B 1 1+B 2 2)
    (B 2 3) (-B 1 3) (B 0 1) (B 0 2) (B 0 3)
set_option maxHeartbeats 1100000 in
theorem quarticWedge_det (B : IntSquare 4) : (quarticWedge B).det = quarticPf B ^ 2 := by
  unfold quarticWedge quarticPf
  rw [alternatingSix_det]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem quartic_odd_part {B : IntSquare 4} (hb : B.trace = 0) (t : ℤ) :
    B.charpoly.eval (-t) - B.charpoly.eval t = 2*t*quarticPf B := by
  simp [Matrix.trace, Fin.sum_univ_succ] at hb
  have h00 : B 0 0 = -B 1 1 - B 2 2 - B 3 3 := by linarith
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, detFour_eq, detFour_eq]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,h00]
  simp only [if_pos rfl,show (0:Fin 4) ≠ 1 by decide,show (0:Fin 4) ≠ 2 by decide,show (0:Fin 4) ≠ 3 by decide,show (1:Fin 4) ≠ 0 by decide,show (1:Fin 4) ≠ 2 by decide,show (1:Fin 4) ≠ 3 by decide,show (2:Fin 4) ≠ 0 by decide,show (2:Fin 4) ≠ 1 by decide,show (2:Fin 4) ≠ 3 by decide,show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide,show (3:Fin 4) ≠ 2 by decide,if_false,if_true]
  unfold detFour detThree quarticPf pfaffianSix
  ring
set_option maxHeartbeats 1100000 in
theorem quartic_even_iff {B : IntSquare 4} (hb : B.trace = 0) :
    B.charpoly.comp (-X) = B.charpoly ↔ (quarticWedge B).det = 0 := by
  rw [quarticWedge_det, sq_eq_zero_iff]
  constructor
  · intro h
    have hh := congrArg (Polynomial.eval (1:ℤ)) h
    simp [Polynomial.eval_comp] at hh
    linarith [quartic_odd_part hb 1]
  · intro h
    apply Polynomial.funext
    intro t
    simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
    exact sub_eq_zero.mp (by rw [quartic_odd_part hb t,h,mul_zero])
end Matrices
end
section -- QuarticCenter
namespace Matrices
open Matrix Polynomial
set_option maxHeartbeats 1100000 in
def quarticCenter (A : IntSquare 4) := (4 : ℤ) • A - A.trace • (1 : IntSquare 4)
set_option maxHeartbeats 1100000 in
theorem quarticCenter_trace (A : IntSquare 4) : (quarticCenter A).trace = 0 := by
  rw [quarticCenter, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul]
  simp [mul_comm]
set_option maxHeartbeats 1100000 in
def CenteredEven (A : IntSquare 4) : Prop :=
  (quarticCenter A).charpoly.comp (-X) = (quarticCenter A).charpoly
set_option maxHeartbeats 1100000 in
theorem centeredEven_iff (A : IntSquare 4) :
    CenteredEven A ↔ (quarticWedge (quarticCenter A)).det = 0 :=
  quartic_even_iff (quarticCenter_trace A)
set_option maxHeartbeats 1100000 in
theorem centeredEven_encode_inj {A B : IntSquare 4} (ht : A.trace = B.trace)
    (he : quarticWedge (quarticCenter A) = quarticWedge (quarticCenter B)) : A = B := by
  have hc := quarticWedge_injective (quarticCenter_trace A) (quarticCenter_trace B) he
  rw [quarticCenter, quarticCenter, ht] at hc
  replace hc := sub_left_inj.mp hc
  ext i j
  exact mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0) (congrArg (fun M => M i j) hc)
end Matrices
end
section -- QuarticPolynomial
namespace Matrices
open Polynomial
noncomputable section
set_option maxHeartbeats 1100000 in
def quarticB (A : IntSquare 4) := (quarticCenter A).charpoly.coeff 2
set_option maxHeartbeats 1100000 in
def quarticD (A : IntSquare 4) := (quarticCenter A).charpoly.coeff 0
set_option maxHeartbeats 1100000 in
theorem quartic_eval_center (A : IntSquare 4) (x : ℚ) :
    ((quarticCenter A).map (Int.castRingHom ℚ)).charpoly.eval (4*x - A.trace) =
    256 * (A.map (Int.castRingHom ℚ)).charpoly.eval x := by
  rw [Matrix.eval_charpoly,Matrix.eval_charpoly]
  have he : Matrix.scalar (Fin 4) (4*x - (A.trace : ℚ)) -
        (quarticCenter A).map (Int.castRingHom ℚ) =
      (4:ℚ) • (Matrix.scalar (Fin 4) x - A.map (Int.castRingHom ℚ)) := by
    ext i j
    simp only [quarticCenter,Matrix.map_apply,Matrix.scalar_apply,Matrix.diagonal_apply,
      Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    split <;> simp; ring
  rw [he,Matrix.det_smul,Fintype.card_fin]
  norm_num
end
end Matrices
end
section -- AlternatingCoordinates
namespace Matrices
open Matrix
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {v w : Fin n → E} {u : Fin n → Fin n → ℝ}
set_option maxHeartbeats 1100000 in
def coordinateLoss (n : ℕ) : ℝ := n * ((n + 1 : ℝ)^n * 2^n)
set_option maxHeartbeats 1100000 in
theorem coordinateLoss_nonneg (n : ℕ) : 0 ≤ coordinateLoss n := by
  unfold coordinateLoss
  positivity
set_option maxHeartbeats 1100000 in
theorem ReducedFrame.int_coordinate_bound (h : ReducedFrame v w u) (c : Fin n → ℤ)
    (j : Fin n) : |(c j : ℝ)| * ‖w j‖ ≤ coordinateLoss n * ‖∑ i, c i • v i‖ := by
  let U := Matrix.of u
  obtain ⟨V,hl,hr,hi⟩ := unit_triangular_inverse (U := U) h.diag h.lower
  have hb (a b) : |U a b| ≤ 1 := by
    change |u a b| ≤ _
    rcases lt_trichotomy a b with hab|rfl|hab
    · exact (h.upper _ _ hab).trans (by norm_num)
    · rw [h.diag,abs_one]
    · rw [h.lower _ _ hab,abs_zero]; norm_num
  let y := U *ᵥ (fun i => (c i : ℝ))
  have hy (i) : |y i| * ‖w i‖ ≤ ‖∑ i, c i • v i‖ := by
    simpa only [y,U,Matrix.mulVec,dotProduct,Matrix.of_apply,mul_comm] using h.coordinate_bound c i
  have hc : (c j : ℝ) = ∑ i, V j i * y i := by
    change _ = (V *ᵥ (U *ᵥ (fun i => (c i : ℝ)))) j
    rw [Matrix.mulVec_mulVec,hi,Matrix.one_mulVec]
  rw [hc]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (norm_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  let R := ‖∑ i, c i • v i‖
  calc
    _ ≤ ∑ _i : Fin n, (n + 1 : ℝ)^n * (2^n * R) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hj : j ≤ i
      · rw [abs_mul,mul_assoc]
        apply mul_le_mul (unit_inverse_bound h.diag h.lower hb hr j i) _ (by positivity)
          (by positivity)
        have hw : ‖w j‖ ≤ 2^n * ‖w i‖ :=
          (h.norm_w_le hj).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (by omega)) (norm_nonneg _))
        refine (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hy i) (by positivity)
      · rw [hl _ _ (lt_of_not_ge hj),zero_mul,abs_zero,zero_mul]
        unfold R
        positivity
    _ = _ := by simp [coordinateLoss,R,mul_assoc]
end Matrices
end
section -- AlternatingBasis
namespace Matrices
open Matrix Module Submodule
noncomputable section
variable {n r : ℕ}
set_option maxHeartbeats 1100000 in
def alternatingLoss (n r : ℕ) : ℝ :=
  (r * (2:ℝ)^r * 2^r) * coordinateLoss r * Real.sqrt n
set_option maxHeartbeats 1100000 in
theorem alternatingLoss_nonneg (n r : ℕ) : 0 ≤ alternatingLoss n r := by
  have := coordinateLoss_nonneg r
  unfold alternatingLoss
  positivity
set_option maxHeartbeats 1100000 in
structure AlternatingBasis (P : Submodule ℚ (Fin n → ℚ)) (r : ℕ) where
  B : Matrix (Fin n) (Fin r) ℤ
  L : Fin r → ℝ
  mono : Monotone L
  low : ∀ i, 1 ≤ L i
  bound : ∀ j i, |(B j i : ℝ)| ≤ L i
  mem : ∀ i, castRatVec (Fin n) (B.col i) ∈ P
  lift : ∀ z : Fin n → ℤ, castRatVec (Fin n) z ∈ P → ∃ c : Fin r → ℤ, B *ᵥ c = z ∧
    ∀ R : ℝ, 0 ≤ R → (∀ j, |(z j : ℝ)| ≤ R) → ∀ i, |(c i : ℝ)| * L i ≤ alternatingLoss n r * R
set_option maxHeartbeats 1100000 in
theorem euclideanIntVector_mulVec (B : Matrix (Fin n) (Fin r) ℤ) (c : Fin r → ℤ) :
    euclideanIntVector (B *ᵥ c) = ∑ i, c i • euclideanIntVector (B.col i) := by
  ext j
  simp [euclideanIntVector_apply,Matrix.mulVec,dotProduct,Matrix.col,mul_comm]
set_option maxHeartbeats 1100000 in
theorem alternatingBasis_exists (P : Submodule ℚ (Fin n → ℚ)) (hd : finrank ℚ P = r) :
    Nonempty (AlternatingBasis P r) := by
  obtain ⟨v,w,u,h,hv,hs⟩ := exists_reduced_frame (euclideanSection P)
    (euclideanSection_span P) ((euclideanSpan_finrank P).trans hd)
  have hvL (i) : v i ∈ euclideanSection P := by rw [← hs]; exact subset_span (Set.mem_range_self i)
  choose b hb using fun i => mem_euclideanIntegerLattice_iff_vector.mp
    (show (v i).val ∈ euclideanIntegerLattice n from hvL i)
  let B : Matrix (Fin n) (Fin r) ℤ := Matrix.of fun j i => b i j
  let L (i : Fin r) := (r * (2:ℝ)^r) * 2^i.val * ‖w i‖
  have hL (i) : ‖v i‖ ≤ L i := by
    refine (h.norm_v_le i).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  refine ⟨B,L,?_,?_,?_,?_,?_⟩
  · intro i j hij
    unfold L
    refine (mul_le_mul_of_nonneg_left (h.norm_w_le hij) (by positivity)).trans_eq ?_
    rw [← mul_assoc, mul_assoc _ (_ ^ i.val), ← pow_add,Nat.add_sub_of_le hij]
  · intro i
    exact (section_minimum P (hvL i) (hv.ne_zero i)).trans (hL i)
  · intro j i
    change |(b i j : ℝ)| ≤ _
    rw [← euclideanIntVector_apply, hb, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans (hL i)
  · intro i
    apply (rationalToReal_mem_realSpan P).mp
    change euclideanCoordinates n (euclideanIntVector (b i)) ∈ realSpan P
    rw [hb]
    exact (v i).property
  · intro z hz
    have hm : euclideanIntVector z ∈ euclideanSpan P :=
      (rationalToReal_mem_realSpan P).mpr hz
    let x : euclideanSpan P := ⟨_,hm⟩
    have hx : x ∈ span ℤ (Set.range v) := by
      rw [hs]
      exact mem_euclideanIntegerLattice_iff_vector.mpr ⟨z,rfl⟩
    obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun _).mp hx
    refine ⟨c,?_,?_⟩
    · have he : euclideanIntVector (B *ᵥ c) = euclideanIntVector z := by
        rw [euclideanIntVector_mulVec]
        change ∑ i, c i • euclideanIntVector (b i) = (euclideanSpan P).subtype x
        rw [← hc,map_sum]
        simp only [hb,map_zsmul,Submodule.subtype_apply]
      funext i
      exact Int.cast_injective (α := ℝ) (by rw [← euclideanIntVector_apply,← euclideanIntVector_apply,he])
    · intro R hR hzR i
      have hh := h.int_coordinate_bound c i
      rw [hc] at hh
      have hxR : ‖x‖ ≤ Real.sqrt n * R := euclideanIntVector_norm_le z hR hzR
      calc
        _ = r * (2:ℝ)^r * 2^i.val * (|(c i : ℝ)| * ‖w i‖) := by unfold L; ring
        _ ≤ r * (2:ℝ)^r * 2^r * (coordinateLoss r * (Real.sqrt n * R)) := by
          apply mul_le_mul _ (hh.trans (mul_le_mul_of_nonneg_left hxR (coordinateLoss_nonneg r)))
            (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) i.isLt.le) (by positivity)
        _ = _ := by unfold alternatingLoss; ring
end
end Matrices
end
section -- AlternatingRank
namespace Matrices
open Matrix Module Submodule
variable {n r k : ℕ}
set_option maxHeartbeats 1100000 in
theorem alternating_of_full_rank (B : Matrix (Fin n) (Fin r) ℚ) (hb : B.rank = r) :
    Function.Injective B.mulVec := by
  rw [Matrix.mulVec_injective_iff, linearIndependent_iff_card_eq_finrank_span,
    Set.finrank, ← Matrix.rank_eq_finrank_span_cols,Fintype.card_fin,hb]
set_option maxHeartbeats 1100000 in
theorem alternating_det_ne_zero (B : Matrix (Fin r) (Fin r) ℚ) (hb : B.rank = r) :
    B.det ≠ 0 :=
  (B.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp
    (alternating_of_full_rank B hb))).ne_zero
set_option maxHeartbeats 1100000 in
theorem alternating_cancel {B : Matrix (Fin n) (Fin r) ℚ} (hb : B.rank = r)
    {C D : Matrix (Fin r) (Fin k) ℚ} (he : B * C = B * D) : C = D := by
  ext i j
  have hh : B *ᵥ C.col j = B *ᵥ D.col j := by
    rw [← col_mul_eq_mulVec_col,← col_mul_eq_mulVec_col,he]
  exact congrFun (alternating_of_full_rank B hb hh) i
set_option maxHeartbeats 1100000 in
theorem alternating_restrict {B : Matrix (Fin n) (Fin r) ℚ}
    {Z : Matrix (Fin r) (Fin r) ℚ} (ha : (B * Z * Bᵀ)ᵀ = -(B * Z * Bᵀ))
    (hr : (B * Z * Bᵀ).rank = r) : Zᵀ = -Z ∧ Z.det ≠ 0 := by
  have hb : B.rank = r := by
    rw [Matrix.mul_assoc] at hr
    exact le_antisymm B.rank_le_width (hr.ge.trans (Matrix.rank_mul_le_left _ _))
  have hz : Z.rank = r :=
    le_antisymm Z.rank_le_width (hr.ge.trans ((Matrix.rank_mul_le_left _ _).trans
      (Matrix.rank_mul_le_right _ _)))
  refine ⟨?_,alternating_det_ne_zero Z hz⟩
  rw [transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_neg,
    ← Matrix.neg_mul] at ha
  have hh := congrArg Matrix.transpose (alternating_cancel hb ha)
  rw [transpose_mul,transpose_mul,transpose_neg,transpose_transpose,transpose_transpose] at hh
  exact neg_injective (by rw [neg_neg]; exact (alternating_cancel hb hh).symm)
set_option maxHeartbeats 1100000 in
theorem alternating_col_span_mul (B : Matrix (Fin n) (Fin r) ℚ)
    (C : Matrix (Fin r) (Fin k) ℚ) :
    span ℚ (Set.range (B*C).col) ≤ span ℚ (Set.range B.col) := by
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  rw [col_mul_eq_mulVec_col,← Matrix.range_mulVecLin]
  exact ⟨C.col j,rfl⟩
set_option maxHeartbeats 1100000 in
theorem alternating_row_span (B : Matrix (Fin n) (Fin r) ℚ)
    (C : Matrix (Fin r) (Fin n) ℚ) (ha : (B*C)ᵀ = -(B*C))
    (hr : (B*C).rank = r) :
    span ℚ (Set.range Cᵀ.col) = span ℚ (Set.range (B*C).col) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · have hs := alternating_col_span_mul Cᵀ Bᵀ
    rw [← transpose_mul,ha] at hs
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hh := hs (subset_span (Set.mem_range_self (f := (-(B*C)).col) j))
    exact neg_mem_iff.mp hh
  · rw [← Matrix.rank_eq_finrank_span_cols,← Matrix.rank_eq_finrank_span_cols,hr]
    exact Cᵀ.rank_le_width
end Matrices
end
section -- QuarticBox
namespace Matrices
open Matrix
set_option maxHeartbeats 1100000 in
def IntEntryBound {n : ℕ} (T : ℝ) (A : IntSquare n) : Prop :=
  ∀ i j, |(A i j : ℝ)| ≤ T
set_option maxHeartbeats 1100000 in
theorem quartic_trace_le {A : IntSquare 4} {T : ℝ} (ha : IntEntryBound T A) :
    |(A.trace : ℝ)| ≤ 4*T := by
  simp [Matrix.trace, Fin.sum_univ_succ]
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp (ha 0 0), abs_le.mp (ha 1 1),
    abs_le.mp (ha 2 2), abs_le.mp (ha 3 3)]
set_option maxHeartbeats 1100000 in
theorem quarticCenter_bound {A : IntSquare 4} {T : ℝ} (ha : IntEntryBound T A) :
    IntEntryBound (8*T) (quarticCenter A) := by
  intro i j
  simp only [quarticCenter,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,one_apply]
  split <;> simp only [mul_zero,mul_one,sub_zero,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] <;>
    apply abs_le.mpr <;> constructor <;>
      linarith [abs_le.mp (ha i j), abs_le.mp (quartic_trace_le ha)]
set_option maxHeartbeats 1100000 in
theorem quarticWedge_bound {A : IntSquare 4} {T : ℝ} (ha : IntEntryBound T A) :
    IntEntryBound (2*T) (quarticWedge A) := by
  have ht := (abs_nonneg _).trans (ha 0 0)
  have he (i j) := (ha i j).trans (show T ≤ 2*T by linarith)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [quarticWedge,alternatingSix] <;>
    first | exact he _ _ | linarith | (apply abs_le.mpr; constructor <;> linarith [abs_le.mp (ha 1 1), abs_le.mp (ha 2 2), abs_le.mp (ha 3 3)])
end Matrices
end
section -- AlternatingFactor
namespace Matrices
open Matrix Module Submodule
noncomputable section
variable {n r : ℕ}
set_option maxHeartbeats 1100000 in
def alternatingSupport (A : IntSquare n) : Submodule ℚ (Fin n → ℚ) :=
  span ℚ (Set.range (A.map (Int.castRingHom ℚ)).col)
set_option maxHeartbeats 1100000 in
theorem alternatingSupport_dim (A : IntSquare n) :
    finrank ℚ (alternatingSupport A) = (A.map (Int.castRingHom ℚ)).rank :=
  (Matrix.rank_eq_finrank_span_cols _).symm
set_option maxHeartbeats 1100000 in
theorem AlternatingMatrix.rational {A : IntSquare n} (ha : AlternatingMatrix A) :
    (A.map (Int.castRingHom ℚ))ᵀ = -(A.map (Int.castRingHom ℚ)) := by
  ext i j
  simp only [transpose_apply, Matrix.map_apply, Matrix.neg_apply]
  rw [ha j i,map_neg]
set_option maxHeartbeats 1100000 in
theorem alternating_factor {A : IntSquare n} (ha : AlternatingMatrix A)
    (hr : finrank ℚ (alternatingSupport A) = r)
    (b : AlternatingBasis (alternatingSupport A) r)
    {T : ℝ} (ht : 0 ≤ T) (hA : IntEntryBound T A) :
    ∃ Z : IntSquare r, AlternatingMatrix Z ∧ Z.det ≠ 0 ∧ A = b.B * Z * b.Bᵀ ∧
      ∀ i j, |(Z i j : ℝ)| * (b.L i * b.L j) ≤ alternatingLoss n r ^ 2 * T := by
  rw [alternatingSupport_dim] at hr
  choose c hc hcb using fun j => b.lift (A.col j)
    (subset_span (Set.mem_range_self (f := (A.map (Int.castRingHom ℚ)).col) j))
  let C := (Matrix.of c)ᵀ
  have he : b.B * C = A := by
    ext i j
    exact congrFun (hc j) i
  have heQ : b.B.map (Int.castRingHom ℚ) * C.map (Int.castRingHom ℚ) =
      A.map (Int.castRingHom ℚ) := by rw [← Matrix.map_mul,he]
  have hs : span ℚ (Set.range (C.map (Int.castRingHom ℚ))ᵀ.col) = alternatingSupport A := by
    unfold alternatingSupport
    rw [← heQ]
    exact alternating_row_span _ _ (by rw [heQ]; exact ha.rational) (by rwa [heQ])
  have hm (i) : castRatVec (Fin n) (Cᵀ.col i) ∈ alternatingSupport A := by
    rw [← hs]
    exact subset_span (Set.mem_range_self (f := (C.map (Int.castRingHom ℚ))ᵀ.col) i)
  choose z hz hzb using fun i => b.lift (Cᵀ.col i) (hm i)
  let Z := Matrix.of z
  have hC : b.B * Zᵀ = Cᵀ := by
    ext i j
    exact congrFun (hz j) i
  have hC' : Z * b.Bᵀ = C := by
    have hh := congrArg Matrix.transpose hC
    rwa [transpose_mul,transpose_transpose,transpose_transpose] at hh
  have hf : b.B * Z * b.Bᵀ = A := by rw [Matrix.mul_assoc,hC',he]
  have hfQ : b.B.map (Int.castRingHom ℚ) * Z.map (Int.castRingHom ℚ) *
      (b.B.map (Int.castRingHom ℚ))ᵀ = A.map (Int.castRingHom ℚ) := by
    rw [← Matrix.map_mul]
    exact (Matrix.map_mul (L := b.B * Z) (M := b.Bᵀ) (f := Int.castRingHom ℚ)).symm.trans
      (congrArg (fun M => Matrix.map M (Int.castRingHom ℚ)) hf)
  have hsk := ha.rational
  rw [← hfQ] at hr hsk
  obtain ⟨hza,hzd⟩ := alternating_restrict hsk hr
  refine ⟨Z,?_,?_,hf.symm,?_⟩
  · intro i j
    have hh := congrArg (fun M => M j i) hza
    change (Z i j : ℚ) = -(Z j i : ℚ) at hh
    exact_mod_cast hh
  · intro hez
    apply hzd
    change ((Int.castRingHom ℚ).mapMatrix Z).det = 0
    rw [← RingHom.map_det,hez,map_zero]
  · intro i j
    have hpos : 0 < b.L i := zero_lt_one.trans_le (b.low i)
    have hR := alternatingLoss_nonneg n r
    have hbd (k) : |(Cᵀ.col i k : ℝ)| ≤ alternatingLoss n r * T / b.L i :=
      (le_div_iff₀ hpos).mpr (hcb k T ht (fun j => hA j k) i)
    have hh := hzb i _ (by positivity) hbd j
    change |(Z i j : ℝ)| * b.L j ≤ _ at hh
    rw [← mul_div_assoc,le_div_iff₀ hpos] at hh
    convert hh using 1 <;> first | rfl | ring
set_option maxHeartbeats 1100000 in
theorem alternating_factor_even {A : IntSquare n} (ha : AlternatingMatrix A)
    (hd : A.det ≠ 0) : Even n := by
  have he : Aᵀ = -A := by ext i j; exact ha j i
  by_contra hn
  have ho : Odd n := Nat.not_even_iff_odd.mp hn
  have hh := congrArg Matrix.det he
  rw [det_transpose,det_neg,Fintype.card_fin,ho.neg_one_pow] at hh
  exact hd (by linarith)
end
end Matrices
end
section -- QuarticTransfer
namespace Matrices
open Matrix
noncomputable section
set_option maxHeartbeats 1100000 in
def intInterval (R : ℝ) : Finset ℤ := Finset.Icc (-⌊R⌋) ⌊R⌋
set_option maxHeartbeats 1100000 in
@[simp] theorem mem_intInterval {R : ℝ} {a : ℤ} :
    a ∈ intInterval R ↔ |(a : ℝ)| ≤ R := by
  rw [intInterval, Finset.mem_Icc, abs_le, neg_le, Int.le_floor, Int.cast_neg,
    Int.le_floor, neg_le]
set_option maxHeartbeats 1100000 in
theorem intEntryBound_finite (n : ℕ) (R : ℝ) :
    {A : IntSquare n | IntEntryBound R A}.Finite := by
  have hr : (Set.univ.pi (fun _ : Fin n => (intInterval R : Set ℤ))).Finite :=
    Set.Finite.pi fun _ => Finset.finite_toSet _
  have hm := Set.Finite.pi (fun _ : Fin n => hr)
  refine (hm.image Matrix.of).subset ?_
  exact fun A h => ⟨fun i j => A i j,fun i _ j _ => mem_intInterval.mpr (h i j), rfl⟩
set_option maxHeartbeats 1100000 in
def singularAlternating (T : ℝ) : Finset (IntSquare 6) :=
  ((intEntryBound_finite 6 T).subset
    (show {A : IntSquare 6 | IntEntryBound T A ∧ AlternatingMatrix A ∧ A.det = 0} ⊆ _
      from fun _ h => h.1)).toFinset
set_option maxHeartbeats 1100000 in
@[simp] theorem mem_singularAlternating {T : ℝ} {A : IntSquare 6} :
    A ∈ singularAlternating T ↔ IntEntryBound T A ∧ AlternatingMatrix A ∧ A.det = 0 :=
  Set.Finite.mem_toFinset _
set_option maxHeartbeats 1100000 in
def centeredEvenFamily (b : Body) (T : ℝ) : Finset (IntSquare 4) :=
  ((intEntryBound_finite 4 T).subset
    (show {A : IntSquare 4 | IntEntryBound T A ∧ InRegion b T (A.map (Int.castRingHom ℚ)) ∧
      CenteredEven A} ⊆ _ from fun _ h => h.1)).toFinset
set_option maxHeartbeats 1100000 in
@[simp] theorem mem_centeredEvenFamily {b : Body} {T : ℝ} {A : IntSquare 4} :
    A ∈ centeredEvenFamily b T ↔ IntEntryBound T A ∧ InRegion b T (A.map (Int.castRingHom ℚ)) ∧
      CenteredEven A := Set.Finite.mem_toFinset _
set_option maxHeartbeats 1100000 in
theorem centeredEvenFamily_upper (b : Body) (T : ℝ) :
    (centeredEvenFamily b T).card ≤ (singularAlternating (16*T)).card * (intInterval (4*T)).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun A => (quarticWedge (quarticCenter A), A.trace))
  · intro A h
    obtain ⟨ha,_,he⟩ := mem_centeredEvenFamily.mp h
    refine Finset.mem_product.mpr ⟨mem_singularAlternating.mpr ⟨?_,quarticWedge_alt _,
      (centeredEven_iff A).mp he⟩,mem_intInterval.mpr (quartic_trace_le ha)⟩
    rw [show (16:ℝ)*T = 2*(8*T) by ring]
    exact quarticWedge_bound (quarticCenter_bound ha)
  · intro A _ B _ he
    exact centeredEven_encode_inj (congrArg Prod.snd he) (congrArg Prod.fst he)
end
end Matrices
end
section -- AlternatingShell
namespace Matrices
open Matrix Module Submodule
noncomputable section
variable {n r : ℕ}
set_option maxHeartbeats 1100000 in
def alternatingShell (x : ℝ) := Nat.log 2 ⌊x⌋₊
set_option maxHeartbeats 1100000 in
theorem alternatingShell_mono : Monotone alternatingShell :=
  Nat.log_monotone.comp Nat.floor_mono
set_option maxHeartbeats 1100000 in
theorem alternatingShell_le {x : ℝ} (hx : 1 ≤ x) : (2:ℝ)^alternatingShell x ≤ x := by
  have hh : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa)
  refine le_trans ?_ (Nat.floor_le (zero_le_one.trans hx))
  exact_mod_cast Nat.pow_log_le_self 2 (show ⌊x⌋₊ ≠ 0 by omega)
set_option maxHeartbeats 1100000 in
theorem alternatingShell_lt (x : ℝ) : x < 2*(2:ℝ)^alternatingShell x := by
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊x⌋₊
  rw [pow_succ'] at hh
  by_cases hx : 0 ≤ x
  · unfold alternatingShell; exact_mod_cast (Nat.floor_lt hx).mp hh
  · exact (lt_of_not_ge hx).trans (by positivity)
set_option maxHeartbeats 1100000 in
theorem alternatingShell_ge {x : ℝ} {a : ℕ} (h : (2:ℝ)^a ≤ x) :
    a ≤ alternatingShell x := by
  by_contra! hn
  have hh := pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) hn
  rw [pow_succ'] at hh
  exact (alternatingShell_lt x).not_ge (hh.trans h)
set_option maxHeartbeats 1100000 in
abbrev AltSpace (n r : ℕ) := {P : Submodule ℚ (Fin n → ℚ) // finrank ℚ P = r}
namespace AltSpace
set_option maxHeartbeats 1100000 in
def basis (P : AltSpace n r) := Classical.choice (alternatingBasis_exists P.val P.property)
set_option maxHeartbeats 1100000 in
def shell (P : AltSpace n r) : Fin r → ℕ := alternatingShell ∘ P.basis.L
set_option maxHeartbeats 1100000 in
theorem shell_mono (P : AltSpace n r) : Monotone P.shell :=
  alternatingShell_mono.comp P.basis.mono
set_option maxHeartbeats 1100000 in
theorem column_bound (P : AltSpace n r) (j i) :
    |(P.basis.B j i : ℝ)| ≤ 2*(2:ℝ)^P.shell i :=
  (P.basis.bound j i).trans (alternatingShell_lt _).le
set_option maxHeartbeats 1100000 in
theorem column_span (P : AltSpace n r) :
    span ℚ (Set.range (P.basis.B.map (Int.castRingHom ℚ)).col) = P.val := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact P.basis.mem i
  · refine (rationalSection_span P.val).symm.le.trans (span_le.mpr ?_)
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨c,rfl,_⟩ := P.basis.lift z hz
    rw [← Matrix.range_mulVecLin]
    refine ⟨castRatVec (Fin r) c, ?_⟩
    exact funext fun i => ((Int.castRingHom ℚ).map_mulVec P.basis.B c i).symm
set_option maxHeartbeats 1100000 in
theorem column_rank (P : AltSpace n r) : (P.basis.B.map (Int.castRingHom ℚ)).rank = r := by
  rw [Matrix.rank_eq_finrank_span_cols,P.column_span,P.property]
end AltSpace
set_option maxHeartbeats 1100000 in
theorem intInterval_card_dyadic (a m : ℕ) :
    (intInterval (a * (2:ℝ)^m)).card ≤ (2*a+1)*2^m := by
  have he : ⌊a * (2:ℝ)^m⌋ = ((a*2^m : ℕ) : ℤ) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow, ← Nat.cast_mul]
    exact Int.floor_natCast _
  rw [intInterval,he,Int.card_Icc]
  have h : 0 < (2:ℕ)^m := by positivity
  simp only [add_mul,one_mul,mul_assoc]
  omega
end
end Matrices
end
section -- AlternatingShear
namespace Matrices
open Matrix Module Submodule
noncomputable section
variable {n r : ℕ}
set_option maxHeartbeats 1100000 in
abbrev AltShear (m : Fin r → ℕ) := (i j : Fin r) → Fin (2^(m j-m i))
set_option maxHeartbeats 1100000 in
def altShearPower (m : Fin r → ℕ) := ∑ i, ∑ j, (m j-m i)
set_option maxHeartbeats 1100000 in
theorem altShear_card (m : Fin r → ℕ) : Fintype.card (AltShear m) = 2^altShearPower m := by
  simp only [AltShear,Fintype.card_pi,Fintype.card_fin,Finset.prod_pow_eq_pow_sum,altShearPower]
set_option maxHeartbeats 1100000 in
def altShearMatrix {m : Fin r → ℕ} (x : AltShear m) : IntSquare r :=
  Matrix.of fun i j => if i = j then 1 else (x i j).val
set_option maxHeartbeats 1100000 in
theorem altShearMatrix_inj {m : Fin r → ℕ} :
    Function.Injective (altShearMatrix (m := m)) := by
  intro x y he
  funext i j
  apply Fin.ext
  by_cases hij : i = j
  · subst j
    have hx := (x i i).isLt
    have hy := (y i i).isLt
    simp only [Nat.sub_self,pow_zero] at hx hy
    omega
  · have hh := congrArg (fun M => M i j) he
    simpa [altShearMatrix,hij] using hh
set_option maxHeartbeats 1100000 in
theorem altShearMatrix_lower {m : Fin r → ℕ} (hm : Monotone m) (x : AltShear m)
    (i j) (hji : j < i) : altShearMatrix x i j = 0 := by
  have hx := (x i j).isLt
  simp only [Nat.sub_eq_zero_of_le (hm hji.le),pow_zero] at hx
  simp [altShearMatrix,hji.ne',show (x i j).val = 0 by omega]
set_option maxHeartbeats 1100000 in
theorem altShearMatrix_det {m : Fin r → ℕ} (hm : Monotone m) (x : AltShear m) :
    ((altShearMatrix x).map (Int.castRingHom ℚ)).det ≠ 0 := by
  have hu : (altShearMatrix x).IsUpperTriangular := fun {i j} h => altShearMatrix_lower hm x i j h
  change ((Int.castRingHom ℚ).mapMatrix (altShearMatrix x)).det ≠ 0
  rw [← RingHom.map_det,Matrix.det_of_isUpperTriangular hu]
  simp [altShearMatrix]
set_option maxHeartbeats 1100000 in
theorem altShearMatrix_bound {m : Fin r → ℕ} (hm : Monotone m) (x : AltShear m)
    (i j) : (2:ℝ)^m i * |(altShearMatrix x i j : ℝ)| ≤ 2^m j := by
  rcases lt_trichotomy i j with hij|rfl|hji
  · have hx : ((x i j).val : ℝ) ≤ 2^(m j-m i) := by exact_mod_cast (x i j).isLt.le
    simp only [altShearMatrix,Matrix.of_apply,if_neg hij.ne,Int.cast_natCast,
      Nat.abs_cast]
    refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq ?_
    rw [← pow_add,Nat.add_sub_of_le (hm hij.le)]
  · simp [altShearMatrix]
  · rw [altShearMatrix_lower hm x i j hji,Int.cast_zero,abs_zero,mul_zero]
    positivity
namespace AltSpace
variable {m : Fin r → ℕ}
set_option maxHeartbeats 1100000 in
theorem shear_span (P : AltSpace n r) (hm : Monotone m) (x : AltShear m) :
    span ℚ (Set.range ((P.basis.B * altShearMatrix x).map (Int.castRingHom ℚ)).col) = P.val := by
  rw [Matrix.map_mul]
  apply Submodule.eq_of_le_of_finrank_le
  · exact (alternating_col_span_mul _ _).trans P.column_span.le
  · rw [← Matrix.rank_eq_finrank_span_cols,Matrix.rank_mul_eq_left_of_det_ne_zero _ _
      (altShearMatrix_det hm x),P.column_rank,P.property]
set_option maxHeartbeats 1100000 in
theorem shear_bound (P : AltSpace n r) (hp : P.shell = m) (x : AltShear m) (i j) :
    |((P.basis.B * altShearMatrix x) i j : ℝ)| ≤ (2*r : ℕ) * (2:ℝ)^m j := by
  have hm := P.shell_mono
  rw [hp] at hm
  rw [Matrix.mul_apply,Int.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _k : Fin r, 2 * (2:ℝ)^m j := by
      apply Finset.sum_le_sum
      intro k _
      rw [Int.cast_mul,abs_mul]
      have h := P.column_bound i k
      rw [hp] at h
      refine (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (altShearMatrix_bound hm x k j) (by norm_num)
    _ = _ := by simp;ring
set_option maxHeartbeats 1100000 in
theorem shear_inj (hm : Monotone m) {P Q : AltSpace n r} {x y : AltShear m}
    (h : P.basis.B * altShearMatrix x = Q.basis.B * altShearMatrix y) :
    P = Q ∧ x = y := by
  have hp : P = Q := Subtype.ext (by rw [← P.shear_span hm x,h,Q.shear_span hm y])
  subst Q
  refine ⟨rfl,altShearMatrix_inj ?_⟩
  have he := congrArg (fun M => Matrix.map M (Int.castRingHom ℚ)) h
  simp only [Matrix.map_mul] at he
  have hh := alternating_cancel P.column_rank he
  ext i j
  exact Int.cast_injective (α := ℚ) (congrArg (fun M => M i j) hh)
end AltSpace
end
end Matrices
end
section -- AlternatingShellCount
namespace Matrices
open Matrix Module Submodule
noncomputable section
variable {n r : ℕ}
set_option maxHeartbeats 1100000 in
abbrev AltFrameBox (n : ℕ) (m : Fin r → ℕ) :=
  (j : Fin r) → Fin n → ↥(intInterval ((2*r : ℕ) * (2:ℝ)^m j))
set_option maxHeartbeats 1100000 in
theorem altFrameBox_card (n : ℕ) (m : Fin r → ℕ) :
    Fintype.card (AltFrameBox n m) ≤ ((2*(2*r)+1)^r)^n * 2^(n * ∑ i, m i) := by
  simp only [AltFrameBox, Fintype.card_pi, Fintype.card_coe,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ ∏ j : Fin r, ((2*(2*r)+1)*2^m j)^n :=
      Finset.prod_le_prod' (fun j _ => Nat.pow_le_pow_left (intInterval_card_dyadic (2*r) (m j)) n)
    _ = _ := by
      rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.prod_pow_eq_pow_sum, mul_pow, ← pow_mul 2, Nat.mul_comm (∑ i, m i) n]
set_option maxHeartbeats 1100000 in
def altCoeffDegree (t : ℕ) (m : Fin r → ℕ) (i j : Fin r) : ℕ :=
  if i < j then t - (m i + m j) else 0
set_option maxHeartbeats 1100000 in
def altCoeffPower (t : ℕ) (m : Fin r → ℕ) : ℕ := ∑ i, ∑ j, altCoeffDegree t m i j
set_option maxHeartbeats 1100000 in
abbrev AltCoeffBox (t : ℕ) (m : Fin r → ℕ) :=
  (i j : Fin r) → ↥(intInterval (2 * (2:ℝ)^altCoeffDegree t m i j))
set_option maxHeartbeats 1100000 in
theorem altCoeffBox_card (t : ℕ) (m : Fin r → ℕ) :
    Fintype.card (AltCoeffBox t m) ≤ (5^r)^r * 2^altCoeffPower t m := by
  simp only [AltCoeffBox, Fintype.card_pi, Fintype.card_coe]
  calc
    _ ≤ ∏ i : Fin r, ∏ j : Fin r, 5*2^altCoeffDegree t m i j := by
      apply Finset.prod_le_prod'
      intro i _
      apply Finset.prod_le_prod'
      intro j _
      simpa using intInterval_card_dyadic 2 (altCoeffDegree t m i j)
    _ = _ := by
      simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
        Fintype.card_fin,Finset.prod_pow_eq_pow_sum,altCoeffPower]
set_option maxHeartbeats 1100000 in
def altCoeffEncode {t : ℕ} {m : Fin r → ℕ} (Z : IntSquare r)
    (hz : ∀ i j, |(Z i j : ℝ)| ≤ 2*(2:ℝ)^(t-(m i+m j))) : AltCoeffBox t m :=
  fun i j => ⟨if i < j then Z i j else 0,mem_intInterval.mpr (by
    unfold altCoeffDegree
    split
    · exact hz i j
    · norm_num)⟩
set_option maxHeartbeats 1100000 in
theorem altCoeffEncode_inj {t : ℕ} {m : Fin r → ℕ} {Z W : IntSquare r}
    (ha : AlternatingMatrix Z) (hb : AlternatingMatrix W)
    {hz : ∀ i j, |(Z i j : ℝ)| ≤ 2*(2:ℝ)^(t-(m i+m j))}
    {hw : ∀ i j, |(W i j : ℝ)| ≤ 2*(2:ℝ)^(t-(m i+m j))}
    (he : altCoeffEncode Z hz = altCoeffEncode W hw) : Z = W := by
  have hh (i j : Fin r) (h : i < j) : Z i j = W i j := by
    have hu := congrArg Subtype.val (congrFun (congrFun he i) j)
    simpa [altCoeffEncode,h] using hu
  ext i j
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact hh _ _ hij
  · rw [ha.diag,hb.diag]
  · rw [ha i j,hb i j,hh j i hji]
end
end Matrices
end
section -- AlternatingShellData
namespace Matrices
open Matrix Module Submodule Finset
noncomputable section
variable {n r : ℕ}
set_option maxHeartbeats 1100000 in
def AltAdmissible (t : ℕ) (m : Fin r → ℕ) := ∀ i, m i + m i.rev ≤ t
set_option maxHeartbeats 1100000 in
theorem altAdmissible_of_det {Z : IntSquare r} (hd : Z.det ≠ 0)
    {t : ℕ} {m : Fin r → ℕ} (hm : Monotone m)
    (hz : ∀ i j, Z i j ≠ 0 → m i + m j ≤ t) : AltAdmissible t m := by
  rw [Matrix.det_apply] at hd
  obtain ⟨σ,_,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hn (i) : Z (σ i) i ≠ 0 := by
    intro he
    exact hσ (by rw [Finset.prod_eq_zero (f := fun j => Z (σ j) j) (Finset.mem_univ i) he,smul_zero])
  intro i
  by_contra! h
  have hh : (Ici i).card ≤ (Iio i.rev).card := by
    apply Finset.card_le_card_of_injOn σ _ σ.injective.injOn
    intro j hj
    apply mem_Iio.mpr
    by_contra! h'
    have h₁ := hm (mem_Ici.mp hj)
    have h₂ := hm h'
    have h₃ := hz _ _ (hn j)
    omega
  rw [Fin.card_Ici,Fin.card_Iio,Fin.val_rev] at hh
  omega
set_option maxHeartbeats 1100000 in
def altBudget (n r : ℕ) (T : ℝ) := alternatingShell (alternatingLoss n r ^ 2 * T)
set_option maxHeartbeats 1100000 in
def altPlace (A : IntSquare n) (hr : finrank ℚ (alternatingSupport A) = r) : AltSpace n r :=
  ⟨_,hr⟩
set_option maxHeartbeats 1100000 in
theorem altPlace_factor {A : IntSquare n} (ha : AlternatingMatrix A)
    (hr : finrank ℚ (alternatingSupport A) = r)
    {T : ℝ} (ht : 0 ≤ T) (hA : IntEntryBound T A) :
    let P := altPlace A hr
    AltAdmissible (altBudget n r T) P.shell ∧
    ∃ Z : IntSquare r, AlternatingMatrix Z ∧ A = P.basis.B * Z * P.basis.Bᵀ ∧
      ∀ i j, |(Z i j : ℝ)| ≤ 2*(2:ℝ)^(altBudget n r T-(P.shell i+P.shell j)) := by
  let P := altPlace A hr
  obtain ⟨Z,hz,hd,hf,hb⟩ := alternating_factor ha hr P.basis ht hA
  have h (i j) : |(Z i j : ℝ)| * 2^(P.shell i + P.shell j) ≤ alternatingLoss n r ^ 2 * T := by
    rw [pow_add]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (hb i j)
    exact mul_le_mul (alternatingShell_le (P.basis.low i)) (alternatingShell_le (P.basis.low j))
      (by positivity) (zero_le_one.trans (P.basis.low i))
  refine ⟨altAdmissible_of_det hd P.shell_mono ?_,Z,hz,hf,?_⟩
  · intro i j hij
    apply alternatingShell_ge
    have hh : 1 ≤ |(Z i j : ℝ)| := by exact_mod_cast Int.one_le_abs hij
    exact (le_mul_of_one_le_left (by positivity) hh).trans (h i j)
  · intro i j
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^(P.shell i + P.shell j) by positivity)
    refine (h i j).trans ((alternatingShell_lt _).le.trans ?_)
    rw [mul_assoc, ← pow_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_right₀ (by norm_num)
    change altBudget n r T ≤ altBudget n r T - (P.shell i + P.shell j) + _
    omega
end
end Matrices
end
section -- AlternatingFixed
namespace Matrices
open Matrix Module Submodule
noncomputable section
variable {n r : ℕ}
set_option maxHeartbeats 1100000 in
def alternatingShellConst (n r : ℕ) : ℕ := ((2*(2*r)+1)^r)^n * (5^r)^r
set_option maxHeartbeats 1100000 in
theorem alternating_fixed_size {T : ℝ} (ht : 0 ≤ T) (s : Finset (IntSquare n))
    (ha : ∀ A ∈ s, AlternatingMatrix A ∧ IntEntryBound T A)
    (hr : ∀ A ∈ s, finrank ℚ (alternatingSupport A) = r)
    (m : Fin r → ℕ) (hm : Monotone m)
    (hs : ∀ A (h : A ∈ s), (altPlace A (hr A h)).shell = m) :
    s.card * 2^altShearPower m ≤ alternatingShellConst n r *
      2^(n * ∑ i, m i + altCoeffPower (altBudget n r T) m) := by
  let t := altBudget n r T
  let P (a : s) := altPlace a.val (hr _ a.property)
  have he (a : s) : (P a).shell = m := hs _ a.property
  have hh (a : s) : ∃ Z : IntSquare r, AlternatingMatrix Z ∧
      a.val = (P a).basis.B * Z * (P a).basis.Bᵀ ∧
      ∀ i j, |(Z i j : ℝ)| ≤ 2*(2:ℝ)^(t-(m i+m j)) := by
    obtain ⟨hal,hb⟩ := ha _ a.property
    have hu := (altPlace_factor hal (hr _ a.property) ht hb).2
    rw [hs _ a.property] at hu
    exact hu
  choose Z hz hf hb using hh
  let encode : s × AltShear m → AltFrameBox n m × AltCoeffBox t m := fun a =>
    (fun j i => ⟨_,mem_intInterval.mpr ((P a.1).shear_bound (he a.1) a.2 i j)⟩,
      altCoeffEncode (Z a.1) (hb a.1))
  have hi : Function.Injective encode := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have hx : (P a).basis.B * altShearMatrix x = (P b).basis.B * altShearMatrix y := by
      ext i j
      exact congrArg Subtype.val (congrFun (congrFun (congrArg Prod.fst h) j) i)
    obtain ⟨hp,hxy⟩ := AltSpace.shear_inj hm hx
    have hez := altCoeffEncode_inj (hz a) (hz b) (hz := hb a) (hw := hb b) (congrArg Prod.snd h)
    refine Prod.ext (Subtype.ext ?_) hxy
    change a.val = b.val
    exact (hf a).trans (by rw [hp,hez]; exact (hf b).symm)
  have hc := Fintype.card_le_of_injective encode hi
  rw [Fintype.card_prod,Fintype.card_coe,altShear_card,Fintype.card_prod] at hc
  refine hc.trans ((Nat.mul_le_mul (altFrameBox_card n m) (altCoeffBox_card t m)).trans_eq ?_)
  rw [pow_add 2,alternatingShellConst]
  unfold t
  ring
end
end Matrices
end
section -- AlternatingDecay
namespace Matrices
open Finset
variable {r : ℕ}
set_option maxHeartbeats 1100000 in
theorem altGeometric_sum (s : Finset (Fin r → ℕ)) :
    ∑ d ∈ s, (1/2:ℝ)^(∑ i, d i) ≤ 2^r := by
  let t (i : Fin r) := s.image (fun d => d i)
  have hs : s ⊆ Fintype.piFinset t :=
    fun d hd => Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hd
  have hh (i : Fin r) : ∑ j ∈ t i, (1/2:ℝ)^j ≤ 2 := by
    have ha := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    refine (ha.sum_le_tsum _ (by intros; positivity)).trans_eq ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  calc
    _ ≤ ∑ d ∈ Fintype.piFinset t, ∏ i, (1/2:ℝ)^(d i) := by
      simp only [Finset.prod_pow_eq_pow_sum]
      exact sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ = ∏ i, ∑ j ∈ t i, (1/2:ℝ)^j :=
      (Finset.prod_univ_sum t (fun _ j => (1/2:ℝ)^j)).symm
    _ ≤ ∏ _i : Fin r, (2:ℝ) :=
      Finset.prod_le_prod (fun _ _ => sum_nonneg (by intros; positivity)) (fun i _ => hh i)
    _ = _ := by simp
set_option maxHeartbeats 1100000 in
theorem altDecay_fixed {T : ℝ} (ht : 0 ≤ T) (s : Finset (IntSquare 6))
    (ha : ∀ A ∈ s, AlternatingMatrix A ∧ IntEntryBound T A)
    (hr : ∀ A ∈ s, Module.finrank ℚ (alternatingSupport A) = r)
    (m : Fin r → ℕ) (hm : Monotone m)
    (hs : ∀ A (h : A ∈ s), (altPlace A (hr A h)).shell = m)
    (d : Fin r → ℕ) (p : ℕ)
    (he : 6 * (∑ i, m i) + altCoeffPower (altBudget 6 r T) m + (∑ i, d i) ≤
      p * altBudget 6 r T + altShearPower m) :
    (s.card : ℝ) ≤ alternatingShellConst 6 r * 2^(p * altBudget 6 r T) *
      (1/2:ℝ)^(∑ i, d i) := by
  have hu := alternating_fixed_size ht s ha hr m hm hs
  have hh := Nat.mul_le_mul_right (2^(∑ i, d i)) hu
  rw [mul_assoc, ← pow_add,mul_assoc,← pow_add] at hh
  have hu' := hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) he))
  rw [add_comm (altShearPower m),pow_add,pow_add, ← mul_assoc,← mul_assoc] at hu'
  have hc := Nat.le_of_mul_le_mul_right hu' (by positivity)
  rw [div_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity)]
  exact_mod_cast hc
end Matrices
end
section -- AlternatingPowers
namespace Matrices
open Finset
set_option maxHeartbeats 1100000 in
def altDefectFour (t : ℕ) (m : Fin 4 → ℕ) : Fin 4 → ℕ :=
  ![m 1-m 0,m 2-m 1,m 3-m 2,2*t-(m 0+m 1+m 2+m 3)]
set_option maxHeartbeats 1100000 in
def altDefectTwo (t : ℕ) (m : Fin 2 → ℕ) : Fin 2 → ℕ :=
  ![m 1-m 0,t-(m 0+m 1)]
set_option maxHeartbeats 1100000 in
theorem altAdmissible_four {t : ℕ} {m : Fin 4 → ℕ} (hm : Monotone m)
    (ha : AltAdmissible t m) : m 0 ≤ m 1 ∧ m 1 ≤ m 2 ∧ m 2 ≤ m 3 ∧
      m 0+m 3 ≤ t ∧ m 1+m 2 ≤ t :=
  ⟨hm (by decide),hm (by decide),hm (by decide),ha 0,ha 1⟩
set_option maxHeartbeats 1100000 in
theorem altDefectFour_inj {t : ℕ} {m p : Fin 4 → ℕ} (hm : Monotone m)
    (ha : AltAdmissible t m) (hp : Monotone p) (hb : AltAdmissible t p)
    (he : altDefectFour t m = altDefectFour t p) : m = p := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := altAdmissible_four hm ha
  obtain ⟨k0,k1,k2,k3,k4⟩ := altAdmissible_four hp hb
  have he0 : m 1-m 0 = p 1-p 0 := congrFun he 0
  have he1 : m 2-m 1 = p 2-p 1 := congrFun he 1
  have he2 : m 3-m 2 = p 3-p 2 := congrFun he 2
  have he3 : 2*t-(m 0+m 1+m 2+m 3) = 2*t-(p 0+p 1+p 2+p 3) := congrFun he 3
  funext i
  fin_cases i
  · change m 0 = p 0; omega
  · change m 1 = p 1; omega
  · change m 2 = p 2; omega
  · change m 3 = p 3; omega
set_option maxHeartbeats 1100000 in
theorem altDefectTwo_inj {t : ℕ} {m p : Fin 2 → ℕ} (hm : Monotone m)
    (ha : AltAdmissible t m) (hp : Monotone p) (hb : AltAdmissible t p)
    (he : altDefectTwo t m = altDefectTwo t p) : m = p := by
  have h0 : m 0 ≤ m 1 := hm (by decide)
  have k0 : p 0 ≤ p 1 := hp (by decide)
  have h1 : m 0+m 1 ≤ t := ha 0
  have k1 : p 0+p 1 ≤ t := hb 0
  have he0 : m 1-m 0 = p 1-p 0 := congrFun he 0
  have he1 : t-(m 0+m 1) = t-(p 0+p 1) := congrFun he 1
  funext i
  fin_cases i <;> norm_num <;> omega
set_option maxHeartbeats 1100000 in
theorem altDefectTwo_le {t : ℕ} {m : Fin 2 → ℕ} (hm : Monotone m)
    (ha : AltAdmissible t m) :
    6 * (∑ i, m i) + altCoeffPower t m + (∑ i, altDefectTwo t m i) ≤
      6*t + altShearPower m := by
  have h0 : m 0 ≤ m 1 := hm (by decide)
  have h1 : m 0+m 1 ≤ t := ha 0
  norm_num [Fin.sum_univ_two,altCoeffPower,altCoeffDegree,altShearPower,altDefectTwo]
  omega
set_option maxHeartbeats 1500000 in
theorem altDefectFour_le {t : ℕ} {m : Fin 4 → ℕ} (hm : Monotone m)
    (ha : AltAdmissible t m) :
    6 * (∑ i, m i) + altCoeffPower t m + (∑ i, altDefectFour t m i) ≤
      12*t + altShearPower m := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := altAdmissible_four hm ha
  have h₀ : altDefectFour t m 0 = m 1-m 0 := rfl
  have h₁ : altDefectFour t m 1 = m 2-m 1 := rfl
  have h₂ : altDefectFour t m 2 = m 3-m 2 := rfl
  have h₃ : altDefectFour t m 3 = 2*t-(m 0+m 1+m 2+m 3) := rfl
  simp only [Fin.sum_univ_four,altCoeffPower,altCoeffDegree,altShearPower,h₀,h₁,h₂,h₃,if_neg (by decide : ¬(0:Fin 4) < 0),if_pos (by decide : (0:Fin 4) < 1),if_pos (by decide : (0:Fin 4) < 2),if_pos (by decide : (0:Fin 4) < 3),if_neg (by decide : ¬(1:Fin 4) < 0),if_neg (by decide : ¬(1:Fin 4) < 1),if_pos (by decide : (1:Fin 4) < 2),if_pos (by decide : (1:Fin 4) < 3),if_neg (by decide : ¬(2:Fin 4) < 0),if_neg (by decide : ¬(2:Fin 4) < 1),if_neg (by decide : ¬(2:Fin 4) < 2),if_pos (by decide : (2:Fin 4) < 3),if_neg (by decide : ¬(3:Fin 4) < 0),if_neg (by decide : ¬(3:Fin 4) < 1),if_neg (by decide : ¬(3:Fin 4) < 2),if_neg (by decide : ¬(3:Fin 4) < 3)]
  omega
end Matrices
end
section -- AlternatingSum
namespace Matrices
open Finset Module
noncomputable section
set_option maxHeartbeats 1100000 in
def altProfile (r : ℕ) (A : IntSquare 6) : Fin r → ℕ :=
  if h : finrank ℚ (alternatingSupport A) = r then (altPlace A h).shell else 0
set_option maxHeartbeats 1100000 in
def altRankConst (r p : ℕ) : ℝ :=
  (alternatingShellConst 6 r : ℝ) * (1 + alternatingLoss 6 r ^ 2)^p * 2^r
set_option maxHeartbeats 1100000 in
theorem altRankConst_nonneg (r p : ℕ) : 0 ≤ altRankConst r p := by
  unfold altRankConst
  positivity
set_option maxHeartbeats 1100000 in
theorem alternating_rank_size {r : ℕ} (p : ℕ) {T : ℝ} (ht : 1 ≤ T)
    (s : Finset (IntSquare 6)) (ha : ∀ A ∈ s, AlternatingMatrix A ∧ IntEntryBound T A)
    (hr : ∀ A ∈ s, finrank ℚ (alternatingSupport A) = r)
    (D : (Fin r → ℕ) → Fin r → ℕ)
    (hi : ∀ {m m'}, Monotone m → AltAdmissible (altBudget 6 r T) m →
      Monotone m' → AltAdmissible (altBudget 6 r T) m' → D m = D m' → m = m')
    (hd : ∀ {m}, Monotone m → AltAdmissible (altBudget 6 r T) m →
      6 * (∑ i, m i) + altCoeffPower (altBudget 6 r T) m + (∑ i, D m i) ≤
        p * altBudget 6 r T + altShearPower m) :
    (s.card : ℝ) ≤ altRankConst r p * T^p := by
  let t := altBudget 6 r T
  let u := s.image (altProfile r)
  have he (A) (h : A ∈ s) : altProfile r A = (altPlace A (hr A h)).shell := by
    rw [altProfile,dif_pos (hr A h)]
  have hu (m) (h : m ∈ u) : Monotone m ∧ AltAdmissible t m := by
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp h
    rw [he A hA]
    exact ⟨AltSpace.shell_mono _,(altPlace_factor (ha A hA).1 (hr A hA)
      (zero_le_one.trans ht) (ha A hA).2).1⟩
  have hj : Set.InjOn D (u : Set (Fin r → ℕ)) :=
    fun m h m' h' => hi (hu m h).1 (hu m h).2 (hu m' h').1 (hu m' h').2
  have hh : ∑ m ∈ u, (1/2:ℝ)^(∑ i, D m i) ≤ 2^r := by
    have hu' := altGeometric_sum (u.image D)
    rwa [Finset.sum_image hj] at hu'
  have ht' : (2:ℝ)^t ≤ (1 + alternatingLoss 6 r ^ 2)*T := by
    have hl := alternatingShell_mono (show alternatingLoss 6 r ^ 2*T ≤
      (1 + alternatingLoss 6 r ^ 2)*T by linarith)
    refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl).trans (alternatingShell_le ?_)
    exact one_le_mul_of_one_le_of_one_le (by nlinarith [sq_nonneg (alternatingLoss 6 r)]) ht
  calc
    _ = ∑ m ∈ u, ((s.filter (fun A => altProfile r A = m)).card : ℝ) := by
      simpa using (Finset.sum_fiberwise_of_maps_to (s := s) (t := u)
        (g := altProfile r) (fun _ h => Finset.mem_image_of_mem _ h) (fun _ => (1:ℝ))).symm
    _ ≤ ∑ m ∈ u, alternatingShellConst 6 r * 2^(p*t) * (1/2:ℝ)^(∑ i, D m i) := by
      apply Finset.sum_le_sum
      intro m h
      exact altDecay_fixed (zero_le_one.trans ht) _
        (fun A hA => ha A (mem_filter.mp hA).1) (fun A hA => hr A (mem_filter.mp hA).1)
        m (hu m h).1 (fun A hA => (he A (mem_filter.mp hA).1).symm.trans (mem_filter.mp hA).2)
        (D m) p (hd (hu m h).1 (hu m h).2)
    _ ≤ alternatingShellConst 6 r * ((1 + alternatingLoss 6 r ^ 2)*T)^p * (2:ℝ)^r := by
      rw [← Finset.mul_sum,Nat.mul_comm p t,pow_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht' p)
        (by positivity)) hh (sum_nonneg (by intros; positivity)) (by positivity)
    _ = _ := by unfold altRankConst; rw [mul_pow]; ring
end
end Matrices
end
section -- AlternatingUpper
namespace Matrices
open Finset Module Submodule Filter
noncomputable section
set_option maxHeartbeats 1100000 in
theorem singularAlternating_rank {T : ℝ} (ht : 0 ≤ T) {A : IntSquare 6}
    (h : A ∈ singularAlternating T) : A = 0 ∨ finrank ℚ (alternatingSupport A) = 2 ∨
      finrank ℚ (alternatingSupport A) = 4 := by
  obtain ⟨hb,ha,hd⟩ := mem_singularAlternating.mp h
  obtain ⟨Z,hz,hi,_⟩ := alternating_factor ha rfl (altPlace A rfl).basis ht hb
  obtain ⟨k,hk⟩ := alternating_factor_even hz hi
  have hle : finrank ℚ (alternatingSupport A) ≤ 6 := by
    rw [alternatingSupport_dim]
    exact Matrix.rank_le_width _
  have hn : finrank ℚ (alternatingSupport A) ≠ 6 := by
    rw [alternatingSupport_dim]
    intro he
    apply alternating_det_ne_zero _ he
    change ((Int.castRingHom ℚ).mapMatrix A).det = 0
    rw [← RingHom.map_det,hd,map_zero]
  by_cases he : finrank ℚ (alternatingSupport A) = 0
  · left
    have hh := Submodule.finrank_eq_zero.mp he
    ext i j
    have hm : (A.map (Int.castRingHom ℚ)).col j ∈ alternatingSupport A :=
      subset_span (Set.mem_range_self _)
    rw [hh,Submodule.mem_bot] at hm
    exact Int.cast_injective (α := ℚ) (by simpa using congrFun hm i)
  · omega
set_option maxHeartbeats 1100000 in
def singularAlternatingRank (r : ℕ) (T : ℝ) :=
  (singularAlternating T).filter (fun A => finrank ℚ (alternatingSupport A) = r)
set_option maxHeartbeats 1100000 in
theorem alternating_rank_four_upper {T : ℝ} (ht : 1 ≤ T) :
    ((singularAlternatingRank 4 T).card : ℝ) ≤ altRankConst 4 12 * T^12 := by
  apply alternating_rank_size 12 ht _ _ _ (altDefectFour (altBudget 6 4 T))
  · exact fun hm ha hp hb he => altDefectFour_inj hm ha hp hb he
  · exact fun hm ha => altDefectFour_le hm ha
  · intro A h
    obtain ⟨hb,ha,_⟩ := mem_singularAlternating.mp (mem_filter.mp h).1
    exact ⟨ha,hb⟩
  · exact fun _ h => (mem_filter.mp h).2
set_option maxHeartbeats 1100000 in
theorem alternating_rank_two_upper {T : ℝ} (ht : 1 ≤ T) :
    ((singularAlternatingRank 2 T).card : ℝ) ≤ altRankConst 2 6 * T^6 := by
  apply alternating_rank_size 6 ht _ _ _ (altDefectTwo (altBudget 6 2 T))
  · exact fun hm ha hp hb he => altDefectTwo_inj hm ha hp hb he
  · exact fun hm ha => altDefectTwo_le hm ha
  · intro A h
    obtain ⟨hb,ha,_⟩ := mem_singularAlternating.mp (mem_filter.mp h).1
    exact ⟨ha,hb⟩
  · exact fun _ h => (mem_filter.mp h).2
set_option maxHeartbeats 1100000 in
def alternatingSixConstant : ℝ := 1 + altRankConst 2 6 + altRankConst 4 12
set_option maxHeartbeats 1100000 in
theorem singularAlternating_upper {T : ℝ} (ht : 1 ≤ T) :
    ((singularAlternating T).card : ℝ) ≤ alternatingSixConstant * T^12 := by
  have hs : singularAlternating T ⊆ {0} ∪ singularAlternatingRank 2 T ∪
      singularAlternatingRank 4 T := by
    intro A h
    rcases singularAlternating_rank (zero_le_one.trans ht) h with h₀|h₂|h₄
    · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr h₀))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,h₂⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨h,h₄⟩)
  have he := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_singleton] at he
  have hR := Nat.cast_le (α := ℝ) |>.mpr he
  simp only [Nat.cast_add,Nat.cast_one] at hR
  unfold alternatingSixConstant
  rw [add_mul,add_mul,one_mul]
  exact hR.trans (add_le_add (add_le_add (one_le_pow₀ ht) ((alternating_rank_two_upper ht).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide)) (altRankConst_nonneg _ _))))
    (alternating_rank_four_upper ht))
end
end Matrices
end
section -- QuarticTheta
namespace Matrices
open Filter
noncomputable section
set_option maxHeartbeats 1100000 in
theorem intInterval_card_bound {x : ℝ} (hx : 1 ≤ x) :
    x ≤ ((intInterval x).card : ℝ) ∧ ((intInterval x).card : ℝ) ≤ 3*x := by
  have hh : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr (by linarith)
  rw [intInterval,Int.card_Icc,← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg (by omega)]
  push_cast
  constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]
set_option maxHeartbeats 1100000 in
theorem centeredEvenFamily_bound (b : Body) :
    (fun T => ((centeredEvenFamily b T).card : ℝ))  =O[atTop] (fun T : ℝ => T^13) := by
    refine Asymptotics.IsBigO.of_bound (alternatingSixConstant*16^12*12) ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
    have hc := Nat.cast_le (α := ℝ) |>.mpr (centeredEvenFamily_upper b T)
    rw [Nat.cast_mul] at hc
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (by positivity)]
    refine hc.trans ((mul_le_mul (singularAlternating_upper (show 1 ≤ 16*T by linarith))
      (intInterval_card_bound (show 1 ≤ 4*T by linarith)).2 (Nat.cast_nonneg _)
      ((Nat.cast_nonneg _).trans (singularAlternating_upper (show 1 ≤ 16*T by linarith)))).trans_eq ?_)
    ring
end
end Matrices
end
section -- QuarticFibers
namespace Matrices
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1100000 in
theorem integerCharpoly_bound {n : ℕ} (hu : Prescribed.UniformBound n) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ s : Finset (IntSquare n),
      (∀ A ∈ s, IntEntryBound T A) →
      (s.card : ℝ) ≤ ((s.image Matrix.charpoly).card : ℝ) *
        (C * T^((n:ℝ)*(n-1)/2+ε)) := by
  obtain ⟨C,hC,h⟩ := hu ε he
  refine ⟨C,hC,?_⟩
  intro T ht s hs
  have hh (f : ℤ[X]) (hf : f ∈ s.image Matrix.charpoly) :
      ((s.filter (fun A => A.charpoly = f)).card : ℝ) ≤ C * T^((n:ℝ)*(n-1)/2+ε) := by
    obtain ⟨B,_,rfl⟩ := mem_image.mp hf
    apply le_trans _ (h B.charpoly B.charpoly_monic (by simp) ht)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun A => A.map (Int.castRingHom ℚ))
    · intro A hA
      obtain ⟨ha,hb⟩ := mem_filter.mp hA
      exact mem_family.mpr ⟨⟨fun i j => ⟨A i j,rfl,hs _ ha i j⟩,fun h => nomatch h⟩,
        by rw [Matrix.charpoly_map,hb]⟩
    · intro A _ B _ hab
      ext i j
      exact Int.cast_injective (α := ℚ) (congrArg (fun M => M i j) hab)
  have heq := sum_fiberwise_of_maps_to (s := s) (t := s.image Matrix.charpoly)
    (g := Matrix.charpoly) (fun _ h => mem_image_of_mem _ h) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at heq
  rw [← heq,← nsmul_eq_mul,← Finset.sum_const]
  exact sum_le_sum hh
end
end Matrices
end
section -- CubicBinaryNorm
namespace Matrices.BinaryNorm
set_option maxHeartbeats 1100000 in
def norm (a : ℤ) (u : ℤ × ℤ) := u.1^2 + a*u.2^2
set_option maxHeartbeats 1100000 in
def det (u v : ℤ × ℤ) := u.1*v.2 - v.1*u.2
set_option maxHeartbeats 1100000 in
def dot (a : ℤ) (u v : ℤ × ℤ) := u.1*v.1 + a*u.2*v.2
set_option maxHeartbeats 1100000 in
def aux (u v : ℤ × ℤ) := u.1*v.2 + v.1*u.2
variable {a N : ℤ} {u v w : ℤ × ℤ}
set_option maxHeartbeats 1100000 in
theorem norm_identity (a : ℤ) (u v : ℤ × ℤ) :
    dot a u v ^ 2 + a * det u v ^ 2 = norm a u * norm a v := by
  unfold dot det norm
  ring
set_option maxHeartbeats 1100000 in
theorem det_aux_dvd (hv : norm a v = N) (hu : norm a u = N) :
    N ∣ det u v * aux u v := by
  refine ⟨v.2^2-u.2^2,?_⟩
  unfold norm at hv hu
  unfold det aux
  linear_combination v.2^2 * hu - u.2^2 * hv
set_option maxHeartbeats 1100000 in
theorem det_gcd_dvd (hv : norm a v = N) (hu : norm a u = N) :
    N ∣ (Int.gcd N (det u v) : ℤ) * aux u v := by
  rw [Int.gcd_eq_gcd_ab,add_mul,mul_right_comm (det u v)]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    (dvd_mul_of_dvd_left (det_aux_dvd hv hu) _)
set_option maxHeartbeats 1100000 in
theorem det_cross_dvd (hv : norm a v = N) (hu : norm a u = N)
    (he : Int.gcd N (det w v) = Int.gcd N (det u v)) : N ∣ det w v * aux u v := by
  obtain ⟨k,hk⟩ := Int.gcd_dvd_right N (det w v)
  rw [hk,he,mul_right_comm]
  exact dvd_mul_of_dvd_left (det_gcd_dvd hv hu) _
set_option maxHeartbeats 1100000 in
theorem det_dvd (hv : norm a v = N) (hp : IsCoprime v.1 v.2)
    (hu : norm a u = N) (hw : norm a w = N)
    (he : Int.gcd N (det u v) = Int.gcd N (det w v)) :
    N ∣ 2*a*det u w := by
  have hc : IsCoprime N v.2 := by
    rw [← hv,norm,sq,sq,← mul_assoc]
    exact (hp.mul_left hp).add_mul_right_left _
  have hh : N ∣ 2*v.1*v.2*det u w := by
    have h := dvd_sub (det_cross_dvd hv hw he) (det_cross_dvd hv hu he.symm)
    convert h using 1 <;> try rfl
    unfold det aux
    ring
  apply hc.dvd_of_dvd_mul_right
  apply hc.dvd_of_dvd_mul_right
  apply hc.dvd_of_dvd_mul_right
  have hh' := dvd_sub (dvd_mul_right N (2*v.2*det u w)) (dvd_mul_of_dvd_right hh v.1)
  convert hh' using 1 <;> try rfl
  rw [← hv]
  unfold norm
  ring
set_option maxHeartbeats 1100000 in
theorem det_bound (ha : 1 ≤ a) (hn : 0 < N) (hu : norm a u = N) (hv : norm a v = N) :
    |det u v| ≤ N := by
  have hh := norm_identity a u v
  rw [hu,hv] at hh
  have he : |det u v|^2 ≤ N^2 := by
    rw [sq_abs]
    nlinarith [sq_nonneg (dot a u v),mul_le_mul_of_nonneg_right ha (sq_nonneg (det u v))]
  nlinarith [abs_nonneg (det u v)]
set_option maxHeartbeats 1100000 in
theorem norm_injective (hn : 0 < N) (hv : norm a v = N)
    (hd : det u v = det w v) (hp : dot a u v = dot a w v) : u = w := by
  have h₁ : norm a v * u.1 = dot a u v * v.1 + a * det u v * v.2 := by unfold norm dot det;ring
  have h₂ : norm a v * u.2 = dot a u v * v.2 - det u v * v.1 := by unfold norm dot det;ring
  rw [hp,hd] at h₁ h₂
  apply Prod.ext
  · apply mul_left_cancel₀ (show norm a v ≠ 0 from hv.symm ▸ hn.ne')
    rw [h₁];unfold norm dot det;ring
  · apply mul_left_cancel₀ (show norm a v ≠ 0 from hv.symm ▸ hn.ne')
    rw [h₂];unfold norm dot det;ring
end Matrices.BinaryNorm
end
section -- CubicBinaryCount
namespace Matrices.BinaryNorm
open Finset
noncomputable section
set_option maxHeartbeats 1100000 in
theorem fiber_card_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → β) (hm : ∀ x ∈ s, f x ∈ t) (k : ℕ)
    (h : ∀ y ∈ t, (s.filter fun x => f x = y).card ≤ k) : s.card ≤ t.card*k := by
  have hh := sum_fiberwise_of_maps_to (s := s) (t := t) (g := f) hm (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hh
  rw [← hh]
  exact (sum_le_sum h).trans_eq (by simp)
variable {a : ℤ} {N : ℕ}
set_option maxHeartbeats 1100000 in
def classSize (a : ℤ) := (Icc (-(2*a)) (2*a)).card * 2
set_option maxHeartbeats 1100000 in
theorem area_fiber (ha : 1 ≤ a) (hn : 0 < (N:ℤ))
    (s : Finset (ℤ × ℤ)) (hs : ∀ u ∈ s, norm a u = N)
    (hd : ∀ u ∈ s, ∀ w ∈ s, (N:ℤ) ∣ 2*a*det u w) : s.card ≤ classSize a := by
  obtain h|⟨v,hv⟩ := s.eq_empty_or_nonempty
  · simp [h]
  choose k hk using fun u : s => hd u.val u.property v hv
  have hb (u : s) : |k u| ≤ 2*a := by
    apply le_of_mul_le_mul_left _ hn
    rw [← abs_of_pos hn,← abs_mul,← hk u,abs_mul,abs_of_pos hn,abs_of_pos (by linarith : 0 < 2*a),
      mul_comm (N : ℤ)]
    exact mul_le_mul_of_nonneg_left (det_bound ha hn (hs _ u.property) (hs _ hv)) (by linarith)
  let code : s → ↥(Icc (-(2*a)) (2*a)) × Bool :=
    fun u => (⟨k u,mem_Icc.mpr (abs_le.mp (hb u))⟩,decide (0 ≤ dot a u.val v))
  have hi : Function.Injective code := by
    intro u w he
    have hh : k u = k w := congrArg Subtype.val (congrArg Prod.fst he)
    have hdet : det u.val v = det w.val v := mul_left_cancel₀ (by linarith : 2*a ≠ 0)
      ((hk u).trans (by rw [hh];exact (hk w).symm))
    have hsign : 0 ≤ dot a u.val v ↔ 0 ≤ dot a w.val v := by
      simpa only [code,decide_eq_decide] using congrArg Prod.snd he
    apply Subtype.ext (norm_injective hn (hs _ hv) hdet ?_)
    have h₁ := norm_identity a u.val v
    have h₂ := norm_identity a w.val v
    rw [hs _ u.property,hdet] at h₁
    rw [hs _ w.property] at h₂
    have heq : dot a u.val v ^ 2 = dot a w.val v ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with heq|heq
    · exact heq
    · omega
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,classSize] using
    Fintype.card_le_of_injective code hi
set_option maxHeartbeats 1100000 in
theorem primitive_count (ha : 1 ≤ a) (hn : 0 < N)
    (s : Finset (ℤ × ℤ)) (hs : ∀ u ∈ s, norm a u = N ∧ IsCoprime u.1 u.2) :
    s.card ≤ N.divisors.card * classSize a := by
  obtain h|⟨v,hv⟩ := s.eq_empty_or_nonempty
  · simp [h]
  apply fiber_card_le s N.divisors (fun u => Int.gcd N (det u v)) _ (classSize a)
  · intro d _
    apply area_fiber ha (by exact_mod_cast hn) _ (fun u hu => (hs u (mem_filter.mp hu).1).1)
    intro u hu w hw
    exact det_dvd (hs _ hv).1 (hs _ hv).2 (hs u (mem_filter.mp hu).1).1 (hs w (mem_filter.mp hw).1).1
      ((mem_filter.mp hu).2.trans (mem_filter.mp hw).2.symm)
  · intro u _
    exact Nat.mem_divisors.mpr ⟨by exact_mod_cast Int.gcd_dvd_left (N : ℤ) (det u v),hn.ne'⟩
end
end Matrices.BinaryNorm
end
section -- CubicNormCount
namespace Matrices.BinaryNorm
open Finset
noncomputable section
set_option maxHeartbeats 1100000 in
def content (u : ℤ × ℤ) := Int.gcd u.1 u.2
set_option maxHeartbeats 1100000 in
def prim (u : ℤ × ℤ) := (u.1 / (content u : ℤ), u.2 / (content u : ℤ))
set_option maxHeartbeats 1100000 in
theorem prim_mul (u : ℤ × ℤ) :
    (prim u).1 * content u = u.1 ∧ (prim u).2 * content u = u.2 :=
  ⟨Int.ediv_mul_cancel (Int.gcd_dvd_left _ _),Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)⟩
set_option maxHeartbeats 1100000 in
theorem norm_prim (a : ℤ) (u : ℤ × ℤ) :
    norm a u = (content u : ℤ)^2 * norm a (prim u) := by
  calc
    _ = ((prim u).1 * (content u:ℤ))^2 + a*((prim u).2 * (content u:ℤ))^2 := by
      rw [(prim_mul u).1,(prim_mul u).2];rfl
    _ = _ := by unfold norm;ring
variable {a : ℤ} {N : ℕ}
set_option maxHeartbeats 1100000 in
theorem content_dvd (hn : 0 < N) {u : ℤ × ℤ} (hu : norm a u = N) :
    content u ∈ N.divisors := by
  rw [norm_prim,sq,mul_assoc] at hu
  have hh : (content u : ℤ) ∣ N := ⟨_,hu.symm⟩
  exact Nat.mem_divisors.mpr ⟨by exact_mod_cast hh,hn.ne'⟩
set_option maxHeartbeats 1100000 in
theorem norm_count (ha : 1 ≤ a) (hn : 0 < N)
    (s : Finset (ℤ × ℤ)) (hs : ∀ u ∈ s, norm a u = N) :
    s.card ≤ N.divisors.card ^ 2 * classSize a := by
  rw [sq,mul_assoc]
  apply fiber_card_le s N.divisors content (fun u h => content_dvd hn (hs u h))
  intro d hd
  let t := s.filter (fun u => content u = d)
  have he (u) (h : u ∈ t) := (mem_filter.mp h).2
  have hnorm (u) (h : u ∈ t) : (N:ℤ) = (d:ℤ)^2 * norm a (prim u) := by
    rw [← hs _ (mem_filter.mp h).1,norm_prim,he u h]
  have hi : Set.InjOn prim (t : Set (ℤ × ℤ)) := by
    intro u hu v hv huv
    have hh := prim_mul u
    rw [he u hu,← he v hv,huv,(prim_mul v).1,(prim_mul v).2] at hh
    exact Prod.ext hh.1.symm hh.2.symm
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  change t.card ≤ _
  obtain h|⟨v,hv⟩ := t.eq_empty_or_nonempty
  · simp [h]
  let M := (norm a (prim v)).toNat
  have hp : 0 < norm a (prim v) := by
    have hh : (0:ℤ) < (d:ℤ)^2 * norm a (prim v) := (hnorm v hv) ▸ (by exact_mod_cast hn)
    exact pos_of_mul_pos_right hh (sq_nonneg _)
  have hM : (M:ℤ) = norm a (prim v) := Int.toNat_of_nonneg hp.le
  have hdiv : M ∣ N := by
    have hh : (M:ℤ) ∣ (N:ℤ) := by rw [hM,hnorm v hv];exact dvd_mul_left _ _
    exact_mod_cast hh
  have hMp : 0 < M := by exact_mod_cast (show (0:ℤ)<M by rw [hM];exact hp)
  rw [← Finset.card_image_of_injOn hi]
  apply le_trans _ (Nat.mul_le_mul_right _ (Finset.card_le_card (Nat.divisors_subset_of_dvd hn.ne' hdiv)))
  apply primitive_count ha hMp
  intro u hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
  constructor
  · rw [hM]
    exact mul_left_cancel₀ (show (d:ℤ)^2 ≠ 0 by positivity) ((hnorm w hw).symm.trans (hnorm v hv))
  · have hh : 0 < content w := (he w hw).symm ▸ hdpos
    exact Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_ediv_gcd_ediv_gcd hh)
end
end Matrices.BinaryNorm
end
section -- CubicSubpower
namespace Matrices.BinaryNorm
open Finset
noncomputable section
set_option maxHeartbeats 1100000 in
theorem norm_count_subpower (a : ℤ) (ha : 1 ≤ a) (d : ℕ) {B ε : ℝ} (hb : 0 ≤ B)
    (he : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 1 ≤ T → ∀ {N : ℕ}, 0 < N →
      (N:ℝ) ≤ B*T^d → ∀ s : Finset (ℤ × ℤ), (∀ u ∈ s, norm a u = N) →
      (s.card : ℝ) ≤ C*T^ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((d:ℝ)/ε)
  have hk' : 0 < k := by exact_mod_cast (show (0:ℝ)<k from lt_of_le_of_lt (by positivity) hk)
  obtain ⟨D,hD⟩ := divisorBound (2*k) (by omega)
  let M := (D:ℝ)*B + 1
  have hm : 1 ≤ M := by unfold M;linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hb]
  refine ⟨M*(classSize a+1),by positivity,?_⟩
  intro T ht N hn hu s hs
  have hh : (N.divisors.card : ℝ)^2 ≤ M*T^ε := by
    apply le_of_pow_le_pow_left₀ hk'.ne' (by positivity)
    rw [← pow_mul,mul_pow,← Real.rpow_mul_natCast (by positivity)]
    calc
      _ ≤ D*(N:ℝ) := by exact_mod_cast hD N hn
      _ ≤ D*(B*T^d) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc,← Real.rpow_natCast]
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · exact (show (D:ℝ)*B ≤ M by unfold M;linarith).trans (le_self_pow₀ hm hk'.ne')
        · exact Real.rpow_le_rpow_of_exponent_le ht (by rw [mul_comm];exact ((div_lt_iff₀ he).mp hk).le)
  have hd := Nat.cast_le (α := ℝ) |>.mpr (norm_count ha hn s hs)
  rw [Nat.cast_mul,Nat.cast_pow] at hd
  exact hd.trans ((mul_le_mul hh (le_add_of_nonneg_right zero_le_one) (by positivity)
    (by positivity)).trans_eq (by ring))
set_option maxHeartbeats 1100000 in
theorem norm_equation_bound (a : ℤ) (ha : 1 ≤ a) (d : ℕ) {B ε : ℝ} (hb : 0 ≤ B)
    (he : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 1 ≤ T → ∀ {N : ℤ},
      (N:ℝ) ≤ B*T^d → ∀ s : Finset (ℤ × ℤ), (∀ u ∈ s, norm a u = N) →
      (s.card : ℝ) ≤ C*T^ε := by
  obtain ⟨C,hC,h⟩ := norm_count_subpower a ha d hb he
  refine ⟨C+1,by positivity,?_⟩
  intro T ht N hN s hs
  by_cases hn : 0 < N
  · have hh : (N.toNat:ℤ) = N := Int.toNat_of_nonneg hn.le
    have hu : (N.toNat:ℝ) ≤ B*T^d := by rw [← Int.cast_natCast,hh];exact hN
    exact (h ht (show 0 < N.toNat by omega) hu s (by rw [hh];exact hs)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hu : s ⊆ {(0,0)} := by
      intro u h
      have hh := hs u h
      unfold norm at hh
      have hl := mul_le_mul_of_nonneg_right ha (sq_nonneg u.2)
      exact mem_singleton.mpr (Prod.ext (by change u.1 = 0;nlinarith) (by change u.2 = 0;nlinarith))
    have hc : s.card ≤ 1 := (card_le_card hu).trans_eq (card_singleton _)
    exact (show (s.card:ℝ) ≤ 1 by exact_mod_cast hc).trans
      (one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow ht he.le))
end
end Matrices.BinaryNorm
end
section -- QuarticInvariants
namespace Matrices
open Polynomial Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000 in
theorem centeredEven_coeff_bound {A : IntSquare 4} {T : ℝ} (ht : 0 ≤ T)
    (hb : IntEntryBound T A) :
    |(quarticB A : ℝ)| ≤ 16777216*T^2 ∧ |(quarticD A : ℝ)| ≤ 16777216*T^4 := by
  have hh := factor_coefficient_bound (A := quarticCenter A) (by positivity)
    (quarticCenter_bound hb) (quarticCenter A).charpoly_monic (dvd_refl _)
  have h₂ := hh 2
  have h₀ := hh 0
  norm_num [mul_pow] at h₂ h₀
  unfold quarticB quarticD
  constructor <;> nlinarith [sq_nonneg T]
end
end Matrices
end
section -- QuarticPair
namespace Matrices.Quartic
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [IsGalois ℚ K] [FiniteDimensional ℚ K]
set_option maxHeartbeats 1100000 in
theorem integer_square_fixed {x : K} {d : ℤ} (he : x^2 = (d:K))
    (hf : ∀ g : Gal(K/ℚ), g x = x) : ∃ z : ℤ, z^2 = d := by
  obtain ⟨q,hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) x).mpr hf
  have hh : IsSquare (d:ℚ) := by
    refine ⟨q,(algebraMap ℚ K).injective ?_⟩
    rw [map_mul,hq,← sq,he]
    simp
  obtain ⟨z,hz⟩ := Rat.isSquare_intCast_iff.mp hh
  exact ⟨z,by rw [sq];exact hz.symm⟩
end
end Matrices.Quartic
end
section -- QuarticRoots
namespace Matrices.Quartic
open Polynomial
noncomputable section
set_option maxHeartbeats 1100000 in
abbrev RootField (f : ℤ[X]) := jointField (fun _ : Fin 1 => f)
variable {K : Type*} [Field K] [CharZero K]
end
end Matrices.Quartic
end
section -- QuarticVieta
namespace Matrices
open Polynomial
noncomputable section
set_option maxHeartbeats 1100000 in
def quarticC (A : IntSquare 4) := (quarticCenter A).charpoly.coeff 1
set_option maxHeartbeats 1100000 in
theorem quartic_expand_aux {f : ℤ[X]} (hm : f.Monic) (hd : f.natDegree = 4) (h₃ : f.coeff 3 = 0) :
    f = X^4+C (f.coeff 2)*X^2+C (f.coeff 1)*X+C (f.coeff 0) := by
  have hh := f.as_sum_range_C_mul_X_pow' (n := 5) (by omega)
  have hc : f.coeff 4 = 1 := hd ▸ hm.coeff_natDegree
  norm_num [Finset.sum_range_succ,hc,h₃] at hh
  exact hh.trans (by norm_num;ring)
set_option maxHeartbeats 1100000 in
theorem quartic_expand (A : IntSquare 4) :
    (quarticCenter A).charpoly =
      X^4+C (quarticB A)*X^2+C (quarticC A)*X+C (quarticD A) := by
  apply quartic_expand_aux (quarticCenter A).charpoly_monic (by simp)
  have hu := (quarticCenter A).trace_eq_neg_charpoly_coeff
  rw [quarticCenter_trace,Fintype.card_fin] at hu
  exact neg_eq_zero.mp hu.symm
set_option maxHeartbeats 1100000 in
theorem quarticC_zero {A : IntSquare 4} (h : quarticC A = 0) : CenteredEven A := by
  unfold CenteredEven
  rw [quartic_expand,h]
  simp [add_comp,mul_comp,pow_comp]
  ring
set_option maxHeartbeats 1100000 in
theorem quartic_eval (A : IntSquare 4) (x : ℚ) :
    256 * (A.map (Int.castRingHom ℚ)).charpoly.eval x =
      (4*x-A.trace)^4 + (quarticB A : ℚ)*(4*x-A.trace)^2 +
      (quarticC A : ℚ)*(4*x-A.trace) + (quarticD A : ℚ) := by
  rw [← quartic_eval_center,Matrix.charpoly_map,quartic_expand]
  simp
set_option maxHeartbeats 1100000 in
theorem quartic_same_poly {A B : IntSquare 4} (ht : A.trace = B.trace)
    (h₂ : quarticB A = quarticB B) (h₁ : quarticC A = quarticC B)
    (h₀ : quarticD A = quarticD B) : A.charpoly = B.charpoly := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
  apply Polynomial.funext
  intro x
  have hh := quartic_eval A x
  rw [ht,h₂,h₁,h₀] at hh
  exact mul_left_cancel₀ (by norm_num : (256:ℚ) ≠ 0) (hh.trans (quartic_eval B x).symm)
variable {K : Type*} [Field K]
set_option maxHeartbeats 1100000 in
theorem quartic_aeval [CharZero K] (A : IntSquare 4) {x : K}
    (hx : aeval x (A.charpoly.map (Int.castRingHom ℚ)) = 0) :
    (4*x-(A.trace:K))^4 + (quarticB A:K)*(4*x-A.trace)^2 +
    (quarticC A:K)*(4*x-A.trace) + (quarticD A:K) = 0 := by
  let l : ℚ[X] := C 4 * X - C (A.trace : ℚ)
  have hp : C 256 * A.charpoly.map (Int.castRingHom ℚ) =
      l^4 + C (quarticB A:ℚ)*l^2 + C (quarticC A:ℚ)*l + C (quarticD A:ℚ) := by
    apply Polynomial.funext
    intro y
    rw [← Matrix.charpoly_map]
    simpa only [l,eval_mul,eval_C,eval_add,eval_pow,eval_sub,eval_X] using quartic_eval A y
  have hh := congrArg (aeval x) hp
  simp only [l,map_mul,map_add,map_pow,map_sub,aeval_X,map_ofNat,map_intCast,hx,mul_zero] at hh
  exact hh.symm
namespace Quartic
variable {x y z w b c d : K}
set_option maxHeartbeats 1100000 in
def root (b c d x : K) := x^4+b*x^2+c*x+d = 0
set_option maxHeartbeats 1100000 in
theorem pair (hx : root b c d x) (hy : root b c d y) (hne : x ≠ y) :
    x^3+x^2*y+x*y^2+y^3+b*(x+y)+c = 0 := by
  unfold root at hx hy
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination hx-hy
set_option maxHeartbeats 1100000 in
theorem triple (hx : root b c d x) (hy : root b c d y) (hz : root b c d z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    x^2+y^2+z^2+x*y+x*z+y*z+b = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hyz)
  linear_combination pair hx hy hxy - pair hx hz hxz
set_option maxHeartbeats 1100000 in
theorem vieta {a : Fin 4 → K} (hi : Function.Injective a)
    (hr : ∀ i, root b c d (a i)) :
    let x := a 0
    let y := a 1
    let z := a 2
    let w := a 3
    w = -x-y-z ∧ b = -(x^2+y^2+z^2+x*y+x*z+y*z) ∧ c = (x+y)*(x+z)*(y+z) ∧ d = x*y*z*w := by
  have h₁ := triple (hr 0) (hr 1) (hr 2) (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  have h₂ := triple (hr 0) (hr 1) (hr 3) (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  have hw : a 3 = -a 0-a 1-a 2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne (by decide : (3:Fin 4) ≠ 2)))
    linear_combination h₂-h₁
  refine ⟨hw,?_,?_,?_⟩
  · linear_combination h₁
  · linear_combination pair (hr 0) (hr 1) (hi.ne (by decide)) - (a 0 + a 1)*h₁
  · have hh := hr 0
    unfold root at hh
    rw [hw]
    linear_combination hh - a 0 * pair (hr 0) (hr 1) (hi.ne (by decide)) + (a 0*a 1)*h₁
end Quartic
end
end Matrices
end
section -- QuarticResolvent
namespace Matrices.Quartic
open Polynomial Module Matrix
noncomputable section
set_option maxHeartbeats 1100000 in
def Paired (b c d : ℤ) : Prop := ∃ y : ℤ, (b-y)*(4*d-y^2) = c^2
set_option maxHeartbeats 1100000 in
def P (b d : ℤ) := -36*d-3*b^2
set_option maxHeartbeats 1100000 in
def Q (b c d : ℤ) := -8*b^3-2*b*P b d-27*c^2
set_option maxHeartbeats 1100000 in
def resolvent (b c d : ℤ) : ℤ[X] :=
  X^3 + (C (-b)*X^2 + C (-4*d)*X + C (4*b*d-c^2))
set_option maxHeartbeats 1100000 in
theorem resolvent_low (b c d : ℤ) :
    (C (-b)*X^2 + C (-4*d)*X + C (4*b*d-c^2)).natDegree ≤ 2 := by
  compute_degree!
set_option maxHeartbeats 1100000 in
theorem resolvent_monic (b c d : ℤ) : (resolvent b c d).Monic := by
  apply monic_X_pow_add
  exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le (resolvent_low b c d)))
set_option maxHeartbeats 1100000 in
theorem resolvent_degree (b c d : ℤ) : (resolvent b c d).natDegree = 3 := by
  rw [resolvent,natDegree_add_eq_left_of_natDegree_lt] <;> simp only [natDegree_X_pow]
  have h := resolvent_low b c d ; omega
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 1100000 in
def pairing (a : Fin 4 → K) : Fin 3 → K :=
  ![a 0*a 1+a 2*a 3,a 0*a 2+a 1*a 3,a 0*a 3+a 1*a 2]
set_option maxHeartbeats 1100000 in
omit [CharZero K] in
theorem pair_diff (a : Fin 4 → K) :
    pairing a 0 - pairing a 1 = (a 0-a 3)*(a 1-a 2) ∧
    pairing a 0 - pairing a 2 = (a 0-a 2)*(a 1-a 3) ∧
    pairing a 1 - pairing a 2 = (a 0-a 1)*(a 2-a 3) := by
  simp [pairing]
  constructor
  · ring
  · constructor <;> ring
set_option maxHeartbeats 1100000 in
omit [CharZero K] in
theorem pairing_injective {a : Fin 4 → K} (hi : Function.Injective a) :
    Function.Injective (pairing a) := by
  obtain ⟨h₁,h₂,h₃⟩ := pair_diff a
  have hn {i j k l : Fin 4} (h : i ≠ j) (h' : k ≠ l) :
      (a i-a j)*(a k-a l) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (hi.ne h)) (sub_ne_zero.mpr (hi.ne h'))
  have h01 : pairing a 0 ≠ pairing a 1 :=
    sub_ne_zero.mp (h₁ ▸ hn (by decide) (by decide))
  have h02 : pairing a 0 ≠ pairing a 2 :=
    sub_ne_zero.mp (h₂ ▸ hn (by decide) (by decide))
  have h12 : pairing a 1 ≠ pairing a 2 :=
    sub_ne_zero.mp (h₃ ▸ hn (by decide) (by decide))
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num <;> first | exact h01 | exact h02 | exact h12 | exact h01.symm | exact h02.symm | exact h12.symm
set_option maxHeartbeats 1100000 in
omit [CharZero K] in
theorem pairing_root {a : Fin 4 → K} {b c d : K} (hi : Function.Injective a)
    (hr : ∀ i, root b c d (a i)) (j : Fin 3) :
    (b-pairing a j)*(4*d-pairing a j^2) = c^2 := by
  obtain ⟨hw,hb,hc,hd⟩ := vieta hi hr
  fin_cases j <;> norm_num [pairing,hb,hc,hd,hw] <;> ring
set_option maxHeartbeats 1100000 in
omit [CharZero K] in
theorem pair_centered {a : Fin 4 → K} {b c d : ℤ} (hi : Function.Injective a)
    (hr : ∀ i, root (b:K) c d (a i)) (j : Fin 3) :
    (3*pairing a j-b)^3+(P b d:K)*(3*pairing a j-b)+(Q b c d:K) = 0 := by
  unfold Q P
  push_cast
  linear_combination 27 * pairing_root hi hr j
set_option maxHeartbeats 1100000 in
theorem rational_pair {a : Fin 4 → K} {b c d : ℤ} [FiniteDimensional ℚ K]
    (hi : Function.Injective a) (hr : ∀ i, root (b:K) c d (a i))
    (h : ¬3 ∣ finrank ℚ K) :
    ∃ y : ℤ, (b-y)*(4*d-y^2) = c^2 := by
  let f := resolvent b c d
  let p := f.map (Int.castRingHom ℚ)
  have hm : p.Monic := (resolvent_monic b c d).map _
  have hn : p.natDegree = 3 := ((resolvent_monic b c d).natDegree_map _).trans (resolvent_degree b c d)
  have hex : ∃ q : ℚ, p.IsRoot q := by
    by_contra! hno
    have hir : Irreducible p := irreducible_of_degree_le_three_of_not_isRoot
      (by rw [hn];decide) hno
    have hh : aeval (pairing a 0) p = 0 := by
      unfold p f resolvent
      simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
        Polynomial.map_C,map_mul,map_add,map_pow,aeval_X,Int.coe_castRingHom,map_intCast]
      push_cast
      linear_combination pairing_root hi hr 0
    have hd := minpoly.degree_dvd (show IsIntegral ℚ (pairing a 0) from ⟨p,hm,hh⟩)
    rw [← minpoly.eq_of_irreducible_of_monic hir hh hm,hn] at hd
    exact h hd
  obtain ⟨q,hq⟩ := hex
  have he : aeval q f = 0 := by
    rw [aeval_def,← eval_map]
    exact hq
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (show IsIntegral ℤ q from ⟨f,resolvent_monic _ _ _,he⟩)
  refine ⟨z,?_⟩
  apply Int.cast_injective (α := ℚ)
  rw [← hz] at he
  unfold f resolvent at he
  simp [algebraMap_int_eq,map_ofNat] at he
  push_cast
  linear_combination he
end
end Matrices.Quartic
end
section -- CubicAction
namespace Matrices
open Polynomial Module
noncomputable section
variable {n : ℕ} {f : ℤ[X]}
set_option maxHeartbeats 1100000 in
theorem exceptional_labels (hm : f.Monic) (hd : f.natDegree = n)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) :
    let K := Quartic.RootField f
    ∃ (a : Fin n → K) (φ : Gal(K/ℚ) →* Equiv.Perm (Fin n)),
      Function.Injective a ∧ (∀ i, aeval (a i) (f.map (Int.castRingHom ℚ)) = 0) ∧
      Function.Injective φ ∧ (∀ g i, g (a i) = a (φ g i)) ∧ n ∣ finrank ℚ K := by
  classical
  let K := Quartic.RootField f
  let p := f.map (Int.castRingHom ℚ)
  have he : (∏ _i : Fin 1, f).map (algebraMap ℤ ℚ) = p := by simp [p]
  have hs : (p.map (algebraMap ℚ K)).Splits := by
    rw [← he]; exact Polynomial.SplittingField.splits _
  have hn : p.natDegree = n := (hm.natDegree_map _).trans hd
  have hh : Fintype.card (p.rootSet K) = n :=
    (Polynomial.card_rootSet_eq_natDegree hi.separable hs).trans hn
  let e := (Fintype.equivFinOfCardEq hh).symm
  let a : Fin n → K := fun i => (e i).val
  have ha : Function.Injective a := fun _ _ h => e.injective (Subtype.ext h)
  have har (i) : aeval (a i) p = 0 := (mem_rootSet.mp (e i).property).2
  have hall (x : K) (hx : aeval x p = 0) : ∃ i, a i = x :=
    (distinct_roots_bound p (hm.map _) a ha har).2 hn x hx
  have hσ (σ : Gal(K/ℚ)) : ∃ u : Equiv.Perm (Fin n), ∀ j, σ (a j) = a (u j) := by
    choose u hu using fun j => hall (σ (a j)) (by rw [aeval_algHom_apply,har,map_zero])
    have hni : Function.Injective u := by
      intro j l h
      exact ha (σ.injective ((hu j).symm.trans ((congrArg a h).trans (hu l))))
    exact ⟨Equiv.ofBijective u (Finite.injective_iff_bijective.mp hni),fun j => (hu j).symm⟩
  choose u hu using hσ
  let φ : Gal(K/ℚ) →* Equiv.Perm (Fin n) :=
    { toFun := u
      map_one' := by
        ext j : 1
        exact ha (hu 1 j).symm
      map_mul' := by
        intro σ τ
        ext j : 1
        apply ha
        exact (hu (σ*τ) j).symm.trans ((congrArg σ (hu τ j)).trans (hu σ _)) }
  refine ⟨a,φ,ha,har,?_,hu,hn ▸ hi.natDegree_dvd_finrank hs⟩
  intro σ τ hστ
  apply Polynomial.Gal.ext (p := (∏ _i : Fin 1, f).map (algebraMap ℤ ℚ)) (σ := σ) (τ := τ)
  intro y hy
  have hz : aeval y p = 0 := by rw [← he];exact (mem_rootSet.mp hy).2
  obtain ⟨j,rfl⟩ := hall y hz
  change σ (a j) = τ (a j)
  rw [hu,hu,show u σ = u τ from hστ]
set_option maxHeartbeats 1100000 in
theorem exceptional_not_surjective {a : Fin n → Quartic.RootField f}
    (ha : Function.Injective a) (hr : ∀ i, aeval (a i) (f.map (Int.castRingHom ℚ)) = 0)
    {φ : Gal(Quartic.RootField f/ℚ) →* Equiv.Perm (Fin n)}
    (ht : ∀ g i, g (a i) = a (φ g i)) (hp : ¬FullSymmetric n (f.map (Int.castRingHom ℚ))) :
    ¬Function.Surjective φ := by
  intro h
  apply hp
  refine ⟨fun _ => f,fun _ => rfl,fun _ => a,⟨?_,?_⟩,?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ h'
    have h₀ : i = k := Subsingleton.elim _ _
    subst k
    exact congrArg (Sigma.mk i) (ha h')
  · intro _ j
    rw [aeval_eq_aeval_map (φ := Int.castRingHom ℚ) (by exact Subsingleton.elim _ _)]
    exact hr j
  · apply top_unique
    intro σ _
    obtain ⟨g,hg⟩ := h (σ 0)
    exact ⟨g,fun i j => by rw [ht,hg,show i = 0 from Subsingleton.elim _ _]⟩
end
end Matrices
end
section -- CubicVandermonde
namespace Matrices
open Polynomial Module Matrix
noncomputable section
variable {n : ℕ} {K : Type*} [Field K] [CharZero K] [IsGalois ℚ K] [FiniteDimensional ℚ K]
set_option maxHeartbeats 1100000 in
theorem exceptional_index_two {φ : Gal(K/ℚ) →* Equiv.Perm (Fin n)}
    (hi : Function.Injective φ) (hs : ¬ Function.Surjective φ)
    (hd : n.factorial ∣ 2*finrank ℚ K) :
    φ.range = alternatingGroup (Fin n) := by
  have hc : Nat.card φ.range = finrank ℚ K := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv,IsGalois.card_aut_eq_finrank]
  have he := φ.range.index_mul_card
  rw [hc,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin] at he
  have hh : φ.range.index ∣ 2 := by
    rw [← he] at hd
    exact (mul_dvd_mul_iff_right (Module.finrank_pos (R := ℚ) (M := K)).ne').mp hd
  have hn : φ.range.index ≠ 1 := fun h =>
    hs (MonoidHom.range_eq_top.mp (Subgroup.index_eq_one.mp h))
  apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
  exact ((Nat.dvd_prime Nat.prime_two).mp hh).resolve_left hn
set_option maxHeartbeats 1100000 in
omit [IsGalois ℚ K] [FiniteDimensional ℚ K] in
theorem vandermonde_fixed {a : Fin n → K} {φ : Gal(K/ℚ) →* Equiv.Perm (Fin n)}
    (ht : ∀ g i, g (a i) = a (φ g i)) (hp : φ.range = alternatingGroup (Fin n))
    (g : Gal(K/ℚ)) :
    g (vandermonde a).det = (vandermonde a).det := by
  have hh : Equiv.Perm.sign (φ g) = 1 :=
    Equiv.Perm.mem_alternatingGroup.mp (hp ▸ (show φ g ∈ φ.range from ⟨g,rfl⟩))
  have he : g.toRingEquiv.toRingHom.mapMatrix (vandermonde a) =
      (vandermonde a).submatrix (φ g) id := by
    ext i j
    change g (a i ^ j.val) = a (φ g i) ^ j.val
    rw [map_pow,ht]
  change g.toRingEquiv.toRingHom _ = _
  rw [RingHom.map_det,he,det_permute,hh]
  simp
end
end Matrices
end
section -- CubicDiscriminant
namespace Matrices
open Polynomial Matrix
noncomputable section
set_option maxHeartbeats 1100000 in
def cubicP (f : ℤ[X]) := 9*f.coeff 1 - 3*f.coeff 2 ^ 2
set_option maxHeartbeats 1100000 in
def cubicQ (f : ℤ[X]) := 27*f.coeff 0 - 9*f.coeff 1*f.coeff 2 + 2*f.coeff 2 ^ 3
set_option maxHeartbeats 1100000 in
theorem cubic_expand {f : ℤ[X]} (hm : f.Monic) (hd : f.natDegree = 3) :
    f = C (f.coeff 0) + C (f.coeff 1)*X + C (f.coeff 2)*X^2 + X^3 := by
  have hh := f.as_sum_range_C_mul_X_pow' (n := 4) (by omega)
  have hc : f.coeff 3 = 1 := hd ▸ hm.coeff_natDegree
  simpa [Finset.sum_range_succ,hc] using hh
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 1100000 in
theorem cubic_center {f : ℤ[X]} (hm : f.Monic) (hd : f.natDegree = 3)
    {x : K} (hx : aeval x (f.map (Int.castRingHom ℚ)) = 0) :
    (3*x+f.coeff 2)^3 + (cubicP f:K)*(3*x+f.coeff 2) + cubicQ f = 0 := by
  rw [← aeval_eq_aeval_map (by exact Subsingleton.elim _ _),cubic_expand hm hd] at hx
  simp only [map_add,map_mul,map_pow,aeval_X,aeval_C,algebraMap_int_eq] at hx
  unfold cubicP cubicQ
  push_cast
  linear_combination 27*hx
set_option maxHeartbeats 1100000 in
omit [CharZero K] in
theorem cubic_pair {u v p q : K} (hu : u^3+p*u+q = 0) (hv : v^3+p*v+q = 0)
    (hne : u ≠ v) : u^2+u*v+v^2+p = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination hu-hv
set_option maxHeartbeats 1100000 in
omit [CharZero K] in
theorem cubic_vandermonde {v : Fin 3 → K} {p q : K}
    (hi : Function.Injective v) (hv : ∀ i, v i^3+p*v i+q = 0) :
    (vandermonde v).det ^ 2 = -4*p^3-27*q^2 := by
  have h₁ := cubic_pair (hv 0) (hv 1) (hi.ne (by decide))
  have h₂ := cubic_pair (hv 0) (hv 2) (hi.ne (by decide))
  have he : v 2 = -v 0-v 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne (by decide : (1:Fin 3) ≠ 2)))
    linear_combination h₁-h₂
  have hp : p = -(v 0^2+v 0*v 1+v 1^2) := by linear_combination h₁
  have hq : q = v 0*v 1*(v 0+v 1) := by linear_combination hv 0 - v 0*h₁
  rw [det_fin_three]
  norm_num [vandermonde_apply,he,hp,hq]
  ring
set_option maxHeartbeats 1100000 in
theorem cubic_discriminant_square {f : ℤ[X]} (hm : f.Monic) (hd : f.natDegree = 3)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) (he : ¬FullSymmetric 3 (f.map (Int.castRingHom ℚ))) :
    ∃ z : ℤ, z^2+27*(cubicQ f)^2 = -4*(cubicP f)^3 := by
  obtain ⟨a,φ,ha,hr,hφ,ht,hk⟩ := exceptional_labels hm hd hi
  have hn := exceptional_not_surjective ha hr ht he
  have hu := exceptional_index_two hφ hn (by
    obtain ⟨k,hk⟩ := hk
    exact ⟨k,by rw [hk];norm_num;ring⟩)
  let v (i : Fin 3) := 3*a i+(f.coeff 2 : Quartic.RootField f)
  have hv : Function.Injective v := fun i j h =>
    ha (mul_left_cancel₀ (by norm_num : (3:Quartic.RootField f) ≠ 0) (add_right_cancel h))
  have hσ (g : Gal(Quartic.RootField f/ℚ)) (i) : g (v i) = v (φ g i) := by
    unfold v
    rw [map_add,map_mul,map_ofNat,map_intCast,ht]
  have hD : (vandermonde v).det ^ 2 = ((-4*(cubicP f)^3-27*(cubicQ f)^2:ℤ) :
      Quartic.RootField f) := by
    rw [cubic_vandermonde hv (fun i => cubic_center hm hd (hr i))]
    push_cast
    rfl
  obtain ⟨z,hz⟩ := Quartic.integer_square_fixed hD (vandermonde_fixed hσ hu)
  exact ⟨z,by linarith⟩
end
end Matrices
end
section -- QuarticCriterion
namespace Matrices.Quartic
open Polynomial Matrix Module Finset
noncomputable section
set_option maxHeartbeats 1100000 in
def SquareResolvent (b c d : ℤ) : Prop :=
  ∃ z : ℤ, z^2 + 27*Q b c d ^ 2 = -4 * P b d ^ 3
variable {K : Type*} [Field K]
set_option maxHeartbeats 1100000 in
theorem vandermonde_resolvent (a : Fin 4 → K) (b : K) :
    (vandermonde (fun i => 3*pairing a i-b)).det = -27*(vandermonde a).det := by
  rw [Matrix.det_vandermonde,Matrix.det_vandermonde,Fin.prod_univ_three,Fin.prod_univ_four,
    show Ioi (0:Fin 3) = {1,2} by decide,show Ioi (1:Fin 3) = {2} by decide,
    show Ioi (2:Fin 3) = ∅ by decide,show Ioi (0:Fin 4) = {1,2,3} by decide,
    show Ioi (1:Fin 4) = {2,3} by decide,show Ioi (2:Fin 4) = {3} by decide,
    show Ioi (3:Fin 4) = ∅ by decide]
  have h₀ : pairing a 0 = a 0*a 1+a 2*a 3 := rfl
  have h₁ : pairing a 1 = a 0*a 2+a 1*a 3 := rfl
  have h₂ : pairing a 2 = a 0*a 3+a 1*a 2 := rfl
  simp only [prod_insert (by decide : (1:Fin 3) ∉ ({2} : Finset (Fin 3))),
    prod_insert (by decide : (1:Fin 4) ∉ ({2,3} : Finset (Fin 4))),
    prod_insert (by decide : (2:Fin 4) ∉ ({3} : Finset (Fin 4))),
    prod_singleton,prod_empty,h₀,h₁,h₂]
  ring
set_option maxHeartbeats 1100000 in
theorem square_resolvent [CharZero K] [IsGalois ℚ K] [FiniteDimensional ℚ K]
    {a : Fin 4 → K} {b c d : ℤ} (hi : Function.Injective a)
    (hr : ∀ i, root (b:K) c d (a i))
    (hf : ∀ g : Gal(K/ℚ), g (vandermonde a).det = (vandermonde a).det) : SquareResolvent b c d := by
  let v (i : Fin 3) := 3*pairing a i-(b:K)
  have hv : Function.Injective v := fun i j h =>
    pairing_injective hi (mul_left_cancel₀ (by norm_num : (3:K) ≠ 0) (sub_left_inj.mp h))
  have hd : (vandermonde v).det ^ 2 = ((-4*P b d ^3-27*Q b c d ^2:ℤ):K) := by
    rw [cubic_vandermonde hv (pair_centered hi hr)]
    push_cast
    rfl
  have hh (g : Gal(K/ℚ)) : g (vandermonde v).det = (vandermonde v).det := by
    unfold v
    rw [vandermonde_resolvent,map_mul,map_neg,map_ofNat,hf]
  obtain ⟨z,hz⟩ := integer_square_fixed hd hh
  exact ⟨z,by linarith⟩
set_option maxHeartbeats 1100000 in
theorem exceptional_criterion {A : IntSquare 4}
    (hi : Irreducible (A.map (Int.castRingHom ℚ)).charpoly)
    (he : ¬ FullSymmetric 4 (A.map (Int.castRingHom ℚ)).charpoly) :
    Paired (quarticB A) (quarticC A) (quarticD A) ∨
      SquareResolvent (quarticB A) (quarticC A) (quarticD A) := by
  rw [Matrix.charpoly_map] at hi he
  obtain ⟨a,φ,ha,hr,hφ,ht,hk⟩ := exceptional_labels A.charpoly_monic
    (by simp : A.charpoly.natDegree = 4) hi
  let K := RootField A.charpoly
  let u (i : Fin 4) := 4*a i-(A.trace : K)
  have hu : Function.Injective u := fun i j h =>
    ha (mul_left_cancel₀ (by norm_num : (4:K) ≠ 0) (sub_left_inj.mp h))
  have hroot (i) : root (quarticB A:K) (quarticC A) (quarticD A) (u i) :=
    quartic_aeval A (hr i)
  by_cases h : 3 ∣ finrank ℚ K
  · have hn := exceptional_not_surjective ha hr ht he
    have hu' := exceptional_index_two hφ hn (by
      change 24 ∣ 2*finrank ℚ K
      change 4 ∣ finrank ℚ K at hk
      omega)
    have hσ (g : Gal(K/ℚ)) (i) : g (u i) = u (φ g i) := by
      unfold u
      rw [map_sub,map_mul,map_ofNat,map_intCast,ht]
    exact Or.inr (square_resolvent hu hroot (vandermonde_fixed hσ hu'))
  · exact Or.inl (rational_pair hu hroot h)
end
end Matrices.Quartic
end
section -- RegionIntegerMatrix
namespace Matrices
noncomputable section
set_option maxHeartbeats 1100000 in
def regionIntegerMatrix {n : ℕ} {b : Body} {T : ℝ}
    (A : {A : Mat n // InRegion b T A}) : Matrix (Fin n) (Fin n) ℤ :=
  A.property.integer_lift.choose
set_option maxHeartbeats 1100000 in
@[simp] theorem regionIntegerMatrix_map {n : ℕ} {b : Body} {T : ℝ}
    (A : {A : Mat n // InRegion b T A}) :
    (regionIntegerMatrix A).map (algebraMap ℤ ℚ) = A.val :=
  A.property.integer_lift.choose_spec
set_option maxHeartbeats 1100000 in
theorem regionIntegerMatrix_bound {n : ℕ} {b : Body} {T : ℝ}
    (A : {A : Mat n // InRegion b T A}) (i j : Fin n) :
    |((regionIntegerMatrix A i j : ℤ) : ℝ)| ≤ T := by
  obtain ⟨z, hz, hb⟩ := A.property.1 i j
  have he := congrArg (fun M : Mat n => M i j) (regionIntegerMatrix_map A)
  have he' : (regionIntegerMatrix A i j : ℚ) = z := he.trans hz
  have hez : regionIntegerMatrix A i j = z := Int.cast_injective he'
  simpa only [hez] using hb
end
end Matrices
end
section -- QuarticRemainder
namespace Matrices
open Polynomial Finset Filter Asymptotics
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000 in
def quarticAsymmetric (b : Body) (T : ℝ) :=
  (intEntryBound_finite 4 T).toFinset.filter fun A =>
    A.map (Int.castRingHom ℚ) ∈ exceptionalIrreducibles 4 b T ∧ ¬CenteredEven A
set_option maxHeartbeats 1100000 in
theorem quarticAsymmetric_criterion {b : Body} {T : ℝ} {A : IntSquare 4}
    (h : A ∈ quarticAsymmetric b T) :
    IntEntryBound T A ∧ ¬CenteredEven A ∧ (Quartic.Paired (quarticB A) (quarticC A) (quarticD A) ∨
      Quartic.SquareResolvent (quarticB A) (quarticC A) (quarticD A)) := by
  obtain ⟨hb,ha,he⟩ := mem_filter.mp h
  obtain ⟨_,hi,hg⟩ := mem_family.mp ha
  exact ⟨(Set.Finite.mem_toFinset _).mp hb,he,Quartic.exceptional_criterion hi hg⟩
set_option maxHeartbeats 1100000 in
theorem quartic_exceptional_cover (b : Body) (T : ℝ) :
    exceptionalCount 4 b T ≤ reducibleCount 4 b T +
      ((centeredEvenFamily b T).card + (quarticAsymmetric b T).card) := by
  rw [exceptional_decomposition (by decide : 0 < 4)]
  apply Nat.add_le_add_left
  let f (A : IntSquare 4) := A.map (Int.castRingHom ℚ)
  have hf : Function.Injective f := by
    intro A B hab
    ext i j
    exact Int.cast_injective (α := ℚ) (congrArg (fun M => M i j) hab)
  have he : exceptionalIrreducibles 4 b T ⊆
      (centeredEvenFamily b T ∪ quarticAsymmetric b T).image f := by
    intro A h
    obtain ⟨hr,hi,_⟩ := mem_family.mp h
    let x : {A : Mat 4 // InRegion b T A} := ⟨A,hr⟩
    let B := regionIntegerMatrix x
    have hb : IntEntryBound T B := regionIntegerMatrix_bound x
    have hm : f B = A := regionIntegerMatrix_map x
    refine mem_image.mpr ⟨B,mem_union.mpr ?_,hm⟩
    by_cases hv : CenteredEven B
    · exact Or.inl (mem_centeredEvenFamily.mpr ⟨hb,by change InRegion b T (f B);rwa [hm],hv⟩)
    · exact Or.inr (mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hb,by change f B ∈ exceptionalIrreducibles 4 b T;rwa [hm],hv⟩)
  exact (card_le_card he).trans (card_image_le.trans (card_union_le _ _))
end
end Matrices
end
section -- QuarticDivisors
namespace Matrices.Quartic
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1100000 in
theorem divisor_count_subpower (d : ℕ) {B ε : ℝ} (hb : 0 ≤ B)
    (he : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 1 ≤ T → ∀ {N : ℕ}, 0 < N →
      (N:ℝ) ≤ B*T^d → (N.divisors.card:ℝ) ≤ C*T^ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((d:ℝ)/ε)
  have hk' : 0 < k := by exact_mod_cast (show (0:ℝ)<k from lt_of_le_of_lt (by positivity) hk)
  obtain ⟨D,hD⟩ := divisorBound k hk'
  let M := (D:ℝ)*B + 1
  have hm : 1 ≤ M := by unfold M;linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hb]
  refine ⟨M,by positivity,?_⟩
  intro T ht N hn hu
  apply le_of_pow_le_pow_left₀ hk'.ne' (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity)]
  calc
    _ ≤ D*(N:ℝ) := by exact_mod_cast hD N hn
    _ ≤ D*(B*T^d) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,← Real.rpow_natCast]
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact (show (D:ℝ)*B ≤ M by unfold M;linarith).trans (le_self_pow₀ hm hk'.ne')
      · exact Real.rpow_le_rpow_of_exponent_le ht (by rw [mul_comm];exact ((div_lt_iff₀ he).mp hk).le)
set_option maxHeartbeats 1100000 in
theorem pairing_fiber {b c : ℤ} (hc : c ≠ 0) (s : Finset ℤ)
    (hs : ∀ d ∈ s, ∃ y : ℤ, (b-y)*(4*d-y^2) = c^2) :
    s.card ≤ (c^2 : ℤ).natAbs.divisors.card * 2 := by
  choose y hy using fun d : s => hs d.val d.property
  have hm (d : s) : (b-y d).natAbs ∈ (c^2 : ℤ).natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr ⟨_,(hy d).symm⟩,
      Int.natAbs_ne_zero.mpr (pow_ne_zero _ hc)⟩
  let code : s → ↥((c^2 : ℤ).natAbs.divisors) × Bool :=
    fun d => (⟨_,hm d⟩,decide (0 ≤ b-y d))
  have hi : Function.Injective code := by
    intro d e hde
    have hh : (b-y d).natAbs = (b-y e).natAbs := congrArg Subtype.val (congrArg Prod.fst hde)
    have hsign : 0 ≤ b-y d ↔ 0 ≤ b-y e := by
      simpa only [code,decide_eq_decide] using congrArg Prod.snd hde
    have he : y d = y e := by omega
    have hu := hy d
    rw [he] at hu
    have hn : b-y e ≠ 0 := left_ne_zero_of_mul (by rw [hu];exact pow_ne_zero _ hc)
    have h := mul_left_cancel₀ hn (hu.trans (hy e).symm)
    exact Subtype.ext (by linarith)
  simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] using
    Fintype.card_le_of_injective code hi
set_option maxHeartbeats 1100000 in
theorem coefficient_bounds {A : IntSquare 4} {T : ℝ} (ht : 0 ≤ T)
    (hb : IntEntryBound T A) :
    |(quarticB A : ℝ)| ≤ 16777216*T^2 ∧ |(quarticC A : ℝ)| ≤ 16777216*T^3 ∧
      |(quarticD A : ℝ)| ≤ 16777216*T^4 := by
  obtain ⟨h₁,h₂⟩ := centeredEven_coeff_bound ht hb
  refine ⟨h₁,?_,h₂⟩
  have hh := factor_coefficient_bound (A := quarticCenter A) (by positivity)
    (quarticCenter_bound hb) (quarticCenter A).charpoly_monic (dvd_refl _) 1
  norm_num [mul_pow] at hh
  unfold quarticC
  linarith [pow_nonneg ht 3]
end
end Matrices.Quartic
end
section -- QuarticSquareBox
namespace Matrices.Quartic
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1100000 in
def invariantBox (T : ℝ) :=
  intInterval (4*T) ×ˢ intInterval ((36*16777216+3*16777216^2)*T^4)
set_option maxHeartbeats 1100000 in
def curveEquation (p q : ℤ) : ℤ[X] :=
  C (-8)*X^3 + (C (-2*p)*X+C (-q))
set_option maxHeartbeats 1100000 in
theorem curveEquation_degree (p q : ℤ) : (curveEquation p q).natDegree = 3 := by
  have hh : (C (-2*p)*X+C (-q)).natDegree ≤ 1 := by compute_degree!
  have hm : (C (-8)*X^3:ℤ[X]).natDegree = 3 := by
    rw [natDegree_C_mul (by decide : (-8:ℤ) ≠ 0),natDegree_X_pow]
  exact (natDegree_add_eq_left_of_natDegree_lt (hh.trans_lt (by rw [hm];decide))).trans hm
set_option maxHeartbeats 1100000 in
theorem curveEquation_eval (b c d : ℤ) :
    (curveEquation (P b d) (Q b c d)).eval b = 27*c^2 := by
  simp only [curveEquation,eval_add,eval_mul,eval_C,eval_pow,eval_X,Q]
  ring
set_option maxHeartbeats 1100000 in
theorem invariantBox_mem {A : IntSquare 4} {T : ℝ} (ht : 0 ≤ T)
    (hb : IntEntryBound T A) : (A.trace,P (quarticB A) (quarticD A)) ∈ invariantBox T := by
  obtain ⟨hb',_,hd⟩ := coefficient_bounds ht hb
  refine mem_product.mpr ⟨mem_intInterval.mpr (quartic_trace_le hb),mem_intInterval.mpr ?_⟩
  have hs := pow_le_pow_left₀ (abs_nonneg _) hb' 2
  rw [sq_abs] at hs
  unfold P
  push_cast
  apply abs_le.mpr
  constructor <;> nlinarith [abs_le.mp hd,sq_nonneg (quarticB A:ℝ)]
set_option maxHeartbeats 1100000 in
theorem invariantBox_card {T : ℝ} (ht : 2 ≤ T) :
    ((invariantBox T).card : ℝ) ≤ 36*(36*16777216+3*16777216^2)*T^5 := by
  rw [invariantBox,card_product,Nat.cast_mul]
  have h₁ := (intInterval_card_bound (show 1 ≤ 4*T by linarith)).2
  have h₂ := (intInterval_card_bound (show 1 ≤ (36*16777216+3*16777216^2)*T^4 by
    linarith [one_le_pow₀ (show 1 ≤ T by linarith) (n := 4)])).2
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)
set_option maxHeartbeats 1100000 in
theorem invariantBox_norm {T : ℝ} {w : ℤ × ℤ} (hw : w ∈ invariantBox T) :
    ((-4*w.2^3:ℤ):ℝ) ≤ 4*(36*16777216+3*16777216^2)^3*T^12 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (mem_intInterval.mp (mem_product.mp hw).2) 3
  push_cast
  calc
    _ ≤ 4*|(w.2:ℝ)^3| := by linarith [neg_le_abs ((w.2:ℝ)^3)]
    _ ≤ _ := by rw [abs_pow];linarith
set_option maxHeartbeats 1100000 in
theorem fiber_card_real {α β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → β) (hm : ∀ x ∈ s, f x ∈ t) (k : ℝ)
    (h : ∀ y ∈ t, ((s.filter fun x => f x = y).card : ℝ) ≤ k) :
    (s.card : ℝ) ≤ t.card*k := by
  have hh := sum_fiberwise_of_maps_to (s := s) (t := t) (g := f) hm (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  rw [← hh]
  exact (sum_le_sum h).trans_eq (by simp)
end
end Matrices.Quartic
end
section -- QuarticThreePrimes
namespace Matrices.Quartic
set_option maxHeartbeats 1100000 in
theorem three_primes {X : ℝ} (hX : 54 ≤ X) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ X < p ∧ p < q ∧ q < r ∧ (r:ℝ) ≤ 8*X := by
  have hn : ⌊X⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by linarith : 1 ≤ X)).ne'
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn
  obtain ⟨q,hq,h₃,h₄⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  obtain ⟨r,hr,h₅,h₆⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
  refine ⟨p,q,r,hp,hq,hr,(Nat.floor_lt (by linarith : 0 ≤ X)).mp h₁,h₃,h₅,?_⟩
  have hh : r ≤ 8 * ⌊X⌋₊ := by omega
  exact (show (r:ℝ) ≤ 8*(⌊X⌋₊:ℝ) by exact_mod_cast hh).trans (by
    linarith [Nat.floor_le (by linarith : 0 ≤ X)])
set_option maxHeartbeats 1100000 in
theorem three_cover {X : ℝ} (hX : 0 ≤ X) {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (h₁ : X < p) (h₂ : p < q) (h₃ : q < r) {c : ℤ}
    (hc : c ≠ 0) (hy : |(c:ℝ)| ≤ X^3) :
    ¬(p:ℤ) ∣ c ∨ ¬(q:ℤ) ∣ c ∨ ¬(r:ℤ) ∣ c := by
  by_contra! h
  have hd {l : ℕ} (hl : (l:ℤ) ∣ c) : l ∣ c.natAbs := by
    exact_mod_cast (show (l:ℤ) ∣ (c.natAbs:ℤ) by rw [Int.natCast_natAbs];exact (dvd_abs _ _).mpr hl)
  have he := ((Nat.coprime_primes hp hq).mpr h₂.ne).mul_dvd_of_dvd_of_dvd
    (hd h.1) (hd h.2.1)
  have hm := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_primes hp hr).mpr (h₂.trans h₃).ne,(Nat.coprime_primes hq hr).mpr h₃.ne⟩
  have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (hm.mul_dvd_of_dvd_of_dvd he (hd h.2.2))
  have hl : (p:ℝ)*q*r ≤ |(c:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast hh
  have hpq : (p:ℝ) ≤ q := by exact_mod_cast h₂.le
  have hqr : (q:ℝ) ≤ r := by exact_mod_cast h₃.le
  have hh' : X^3 < (p:ℝ)^3 := pow_lt_pow_left₀ h₁ hX (by decide)
  apply (hl.trans hy).not_gt
  refine hh'.trans_le ?_
  rw [pow_succ,sq]
  gcongr
  exact (h₂.trans h₃).le
end Matrices.Quartic
end
section -- QuarticRows
namespace Matrices.Quartic
open Finset Matrix
noncomputable section
set_option maxHeartbeats 1100000 in
def curveRow (s : ℕ) (x y : ℤ) : Fin (s+s) → ℤ :=
  Fin.append (fun j : Fin s => x^j.val) (fun j : Fin s => x^j.val*y)
set_option maxHeartbeats 1100000 in
def weight (s : ℕ) : Fin (s+s) → ℕ :=
  Fin.append (fun j : Fin s => 2*j.val) (fun j : Fin s => 2*j.val+3)
set_option maxHeartbeats 1100000 in
def curveMatrix (s : ℕ) (z : Fin (s+s) → ℤ × ℤ) : Matrix (Fin (s+s)) (Fin (s+s)) ℤ :=
  Matrix.of fun i => curveRow s (z i).1 (z i).2
set_option maxHeartbeats 1100000 in
theorem weight_sum {s : ℕ} (hs : 0 < s) : (∑ j, weight s j) = s*(2*s+1) := by
  simp only [weight,Fin.sum_univ_add,Fin.append_left,Fin.append_right,sum_add_distrib,
    ← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => j),mul_comm 2,sum_range_id_mul_two]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]
  ring
set_option maxHeartbeats 1100000 in
theorem order_sum {s : ℕ} (_hs : 0 < s) : (∑ j : Fin (s+s), j.val) = s*(2*s-1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => j)]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
  rw [sum_range_id_mul_two,← two_mul s]
  ring
set_option maxHeartbeats 1100000 in
theorem row_le {s : ℕ} {R : ℝ} {x y : ℤ} (_hR : 0 ≤ R)
    (hx : |(x:ℝ)| ≤ R^2) (hy : |(y:ℝ)| ≤ R^3) (j : Fin (s+s)) :
    |(curveRow s x y j:ℝ)| ≤ R^(weight s j) := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [curveRow,weight,Fin.append_left,Int.cast_pow,abs_pow,pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  · simp only [curveRow,weight,Fin.append_right,Int.cast_mul,Int.cast_pow,abs_mul,abs_pow,
      pow_add,pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _) hy (abs_nonneg _) (by positivity)
set_option maxHeartbeats 1100000 in
theorem curve_det_bound {s : ℕ} (hs : 0 < s) {R : ℝ} (hR : 0 ≤ R)
    (z : Fin (s+s) → ℤ × ℤ)
    (hz : ∀ i, |((z i).1:ℝ)| ≤ R^2 ∧ |((z i).2:ℝ)| ≤ R^3) :
    |((curveMatrix s z).det:ℝ)| ≤ (Fintype.card (Equiv.Perm (Fin (s+s))) : ℝ)*R^(s*(2*s+1)) := by
  rw [det_apply',Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (σ : Equiv.Perm (Fin (s+s))) (_ : σ ∈ univ) :
      |(((Equiv.Perm.sign σ:ℤ)*∏ i, curveMatrix s z (σ i) i : ℤ):ℝ)| ≤ R^(s*(2*s+1)) := by
    have hu : |((Equiv.Perm.sign σ:ℤ):ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
    rw [Int.cast_mul,abs_mul,hu,one_mul,Int.cast_prod,Finset.abs_prod,← weight_sum hs,
      ← prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => row_le hR (hz (σ i)).1 (hz (σ i)).2 i
  exact (sum_le_sum h).trans_eq (by simp)
end
end Matrices.Quartic
end
section -- QuarticInterpolation
namespace Matrices.Quartic
open Polynomial Matrix Finset
noncomputable section
set_option maxHeartbeats 1100000 in
theorem poly_det_dvd {n : ℕ} (x : Fin n → ℤ) (F : Fin n → ℤ[X]) :
    (vandermonde x).det ∣ (Matrix.of fun i j => (F j).eval (x i)).det := by
  let q := ∏ i, (X-C (x i))
  have hm : q.Monic := monic_prod_X_sub_C x univ
  have hn : q.degree ≤ ↑n := degree_le_natDegree.trans_eq (by simp only [q,natDegree_finsetProd_X_sub_C_eq_card,card_univ,Fintype.card_fin])
  have he (i) : q.eval (x i) = 0 := by
    unfold q
    rw [eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  let A := Matrix.of fun (k j : Fin n) => (F j %ₘ q).coeff k
  have h : (Matrix.of fun i j => (F j).eval (x i)) = vandermonde x * A := by
    ext i j
    have hh : (F j %ₘ q).eval (x i) = (F j).eval (x i) :=
      eval₂_modByMonic_eq_self_of_root (f := RingHom.id ℤ) (q := q) (x := x i) (he i)
    rw [of_apply,← hh,← sum_modByMonic_coeff hm hn,eval_finsetSum,mul_apply]
    apply sum_congr rfl
    intro k _
    rw [eval_monomial,vandermonde_apply,mul_comm]
    rfl
  rw [h,det_mul]
  exact dvd_mul_right _ _
set_option maxHeartbeats 1100000 in
theorem residue_det_dvd {n : ℕ} (x : Fin n → ℤ) (p x₀ : ℤ)
    (hx : ∀ i, p ∣ x i-x₀) :
    p^(∑ i : Fin n, i.val) ∣ (vandermonde x).det := by
  choose z hz using hx
  rw [← det_vandermonde_sub x x₀]
  have h : (vandermonde fun i => x i-x₀) =
      Matrix.of (fun i (j : Fin n) => p^j.val * vandermonde z i j) := by
    ext i j
    rw [of_apply,vandermonde_apply,vandermonde_apply,hz,mul_pow]
  rw [h,det_mul_row (fun j : Fin n => p^j.val),prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _
set_option maxHeartbeats 1100000 in
theorem transfer_det_dvd {n : ℕ} {m : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ i j, (m:ℤ) ∣ A i j - B i j) (hb : (m:ℤ) ∣ B.det) : (m:ℤ) ∣ A.det := by
  let f := Int.castRingHom (ZMod m)
  have he : A.map f = B.map f := by
    ext i j
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (h i j)).symm
  have he' : (A.det : ZMod m) = (B.det : ZMod m) := by
    change f A.det = f B.det
    rw [RingHom.map_det,RingHom.map_det]
    exact congrArg Matrix.det he
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd A.det m).mp
    (he'.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd B.det m).mpr hb))
end
end Matrices.Quartic
end
section -- QuarticPicard
namespace Matrices.Quartic
open Polynomial
noncomputable section
set_option maxHeartbeats 1100000 in
theorem curve_approx (p c₀ : ℤ) (hp : IsCoprime (54*c₀) p) (R : ℤ[X]) (k : ℕ) :
    ∃ F : ℤ[X], ∀ x c : ℤ, p ∣ c-c₀ → R.eval x = 27*c^2 →
      p^(k+1) ∣ c-F.eval x := by
  induction k with
  | zero =>
    refine ⟨C c₀,?_⟩
    intro x c h _
    simpa using h
  | succ k ih =>
    obtain ⟨F,hF⟩ := ih
    obtain ⟨r,z,hr⟩ := hp.pow_right (n:=k+2)
    refine ⟨C c₀+C r*(R-C (27*c₀^2)-C 27*(F-C c₀)^2),?_⟩
    intro x c h he
    have hd := hF x c h he
    have hh : p ∣ c+F.eval x-2*c₀ := by
      rw [show c+F.eval x-2*c₀=(c-c₀)+(c-c₀)-(c-F.eval x) by ring]
      exact dvd_sub (dvd_add h h) (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) hd)
    simp only [eval_add,eval_C,eval_mul,eval_sub,eval_pow,he]
    rw [show c-(c₀+r*(27*c^2-27*c₀^2-27*(F.eval x-c₀)^2)) =
        (c-c₀)*z*p^(k+2) - 27*r*((c-F.eval x)*(c+F.eval x-2*c₀)) by
      linear_combination -(c-c₀)*hr]
    refine dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right ?_ _)
    rw [pow_succ p (k+1)]
    exact mul_dvd_mul hd hh
end
end Matrices.Quartic
end
section -- QuarticCurveDet
namespace Matrices.Quartic
open Polynomial Matrix
noncomputable section
set_option maxHeartbeats 1100000 in
theorem curve_det_dvd {s : ℕ} (hs : 0 < s) {p : ℕ} {x₀ c₀ : ℤ}
    (hp : IsCoprime (54*c₀) (p:ℤ)) (R : ℤ[X]) (z : Fin (s+s) → ℤ × ℤ)
    (hz : ∀ i, (p:ℤ) ∣ (z i).1-x₀ ∧ (p:ℤ) ∣ (z i).2-c₀ ∧ R.eval (z i).1 = 27*(z i).2^2) :
    (p:ℤ)^(s*(2*s-1)) ∣ (curveMatrix s z).det := by
  let m := s*(2*s-1)
  obtain ⟨F,hF⟩ := curve_approx p c₀ hp R m
  let H : Fin (s+s) → ℤ[X] :=
    Fin.append (fun j : Fin s => X^j.val) (fun j : Fin s => X^j.val*F)
  let x (i) := (z i).1
  let B := Matrix.of fun i j => (H j).eval (x i)
  have he : ((p^m:ℕ):ℤ) ∣ B.det := by
    rw [Nat.cast_pow]
    have h := residue_det_dvd x p x₀ (fun i => (hz i).1)
    rw [order_sum hs] at h
    exact h.trans (poly_det_dvd x H)
  rw [← Nat.cast_pow]
  refine transfer_det_dvd (B := B) ?_ he
  intro i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp [curveMatrix,curveRow,B,H,x]
  · simp only [curveMatrix,of_apply,curveRow,B,H,x,Fin.append_right,eval_mul,eval_pow,eval_X,
      ← mul_sub,Nat.cast_pow]
    exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (Nat.le_succ m))
      (hF _ _ (hz i).2.1 (hz i).2.2)) _
set_option maxHeartbeats 1100000 in
theorem curve_det_zero {s : ℕ} (hs : 0 < s) {p : ℕ} {x₀ c₀ : ℤ}
    (hp : IsCoprime (54*c₀) (p:ℤ)) (R : ℤ[X]) (z : Fin (s+s) → ℤ × ℤ)
    (hz : ∀ i, (p:ℤ) ∣ (z i).1-x₀ ∧ (p:ℤ) ∣ (z i).2-c₀ ∧ R.eval (z i).1 = 27*(z i).2^2)
    {Y : ℝ} (hY : 0 ≤ Y) (hy : ∀ i, |((z i).1:ℝ)| ≤ Y^2 ∧ |((z i).2:ℝ)| ≤ Y^3)
    (hb : (Fintype.card (Equiv.Perm (Fin (s+s))) : ℝ)*Y^(s*(2*s+1)) < (p:ℝ)^(s*(2*s-1))) :
    (curveMatrix s z).det = 0 := by
  by_contra hn
  have hh := Int.le_of_dvd (abs_pos.mpr hn)
    ((dvd_abs _ _).mpr (curve_det_dvd hs hp R z hz))
  have h := (curve_det_bound hs hY z hy).trans_lt hb
  exact h.not_ge (by exact_mod_cast hh)
end
end Matrices.Quartic
end
section -- QuarticCurveEliminate
namespace Matrices.Quartic
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1100000 in
def curvePoly {s : ℕ} (a : Fin s → ℚ) : ℚ[X] :=
  ∑ i, C (a i)*X^i.val
set_option maxHeartbeats 1100000 in
theorem curvePoly_coeff {s : ℕ} (a : Fin s → ℚ) (i : Fin s) :
    (curvePoly a).coeff i.val = a i := by
  simp [curvePoly,finsetSum_coeff,Fin.val_inj]
set_option maxHeartbeats 1100000 in
theorem curvePoly_le {s : ℕ} (a : Fin s → ℚ) : (curvePoly a).natDegree ≤ s := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_mul_le.trans (by simp : (C (a i)).natDegree+(X^i.val:ℚ[X]).natDegree ≤ i.val)).trans i.isLt.le
set_option maxHeartbeats 1100000 in
theorem curvePoly_eval {s : ℕ} (a : Fin s → ℚ) (x : ℤ) :
    (curvePoly a).eval (x:ℚ) = ∑ i, (x:ℚ)^i.val*a i := by
  simp only [curvePoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  exact sum_congr rfl fun _ _ => mul_comm _ _
set_option maxHeartbeats 1100000 in
theorem curve_eliminate {s : ℕ} (a : Fin (s+s) → ℚ) (ha : a ≠ 0)
    (R : ℤ[X]) (hr : R.natDegree = 3) :
    ∃ G : ℚ[X], G ≠ 0 ∧ G.natDegree ≤ 2*s+3 ∧ ∀ x y : ℤ, R.eval x = 27*y^2 →
      (∑ j, (curveRow s x y j:ℚ)*a j) = 0 → G.IsRoot (x:ℚ) := by
  let U := curvePoly (fun i : Fin s => a (i.castAdd s))
  let V := curvePoly (fun i : Fin s => a (i.natAdd s))
  let F := R.map (Int.castRingHom ℚ)
  have hF : F.natDegree = 3 := (natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ)
    (Int.cast_injective (α := ℚ)) R).trans hr
  have hf : F ≠ 0 := by intro h; rw [h,natDegree_zero] at hF; omega
  have hu : U.natDegree ≤ s := curvePoly_le _
  have hv : V.natDegree ≤ s := curvePoly_le _
  refine ⟨C 27*U^2-F*V^2,sub_ne_zero.mpr ?_,?_,?_⟩
  · intro h
    by_cases hV : V = 0
    · have hU : U = 0 := by simpa [hV] using h
      apply ha
      ext i
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · exact (curvePoly_coeff (fun j : Fin s => a (j.castAdd s)) k).symm.trans
          (by change U.coeff k.val = 0;rw [hU,coeff_zero])
      · exact (curvePoly_coeff (fun j : Fin s => a (j.natAdd s)) k).symm.trans
          (by change V.coeff k.val = 0;rw [hV,coeff_zero])
    have hd := congrArg natDegree h
    rw [natDegree_C_mul (by norm_num : (27:ℚ) ≠ 0),natDegree_mul hf (pow_ne_zero _ hV),
      hF,natDegree_pow,natDegree_pow] at hd
    omega
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_C_mul (by norm_num : (27:ℚ) ≠ 0),natDegree_pow]; omega
    · refine natDegree_mul_le.trans ?_
      rw [hF,natDegree_pow];omega
  · intro x y he hh
    have hxy : U.eval (x:ℚ) + (y:ℚ)*V.eval (x:ℚ) = 0 := by
      unfold U V
      rw [curvePoly_eval,curvePoly_eval,Finset.mul_sum]
      rw [Fin.sum_univ_add] at hh
      simp only [curveRow,Fin.append_left,Fin.append_right,Int.cast_mul,Int.cast_pow] at hh
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hh
    have he' : F.eval (x:ℚ) = 27*(y:ℚ)^2 := by
      unfold F
      rw [show (x:ℚ) = Int.castRingHom ℚ x from rfl,eval_map_apply,he]
      simp
    rw [IsRoot.def,eval_sub,eval_mul,eval_mul,eval_C,eval_pow,eval_pow,he',
      eq_neg_of_add_eq_zero_left hxy]
    ring
end
end Matrices.Quartic
end
section -- QuarticDependence
namespace Matrices.Quartic
open Module Matrix Submodule
set_option maxHeartbeats 1100000 in
theorem dependent_samples {n : ℕ} {ι : Type} [Fintype ι] (A : Matrix ι (Fin n) ℤ)
    (hd : ∀ f : Fin n → ι, (Matrix.of fun i j => A (f i) j).det = 0) :
    ∃ c : Fin n → ℚ, c ≠ 0 ∧ ∀ i, ∑ j, (A i j:ℚ)*c j = 0 := by
  let B := A.map (Int.castRingHom ℚ)
  have hn : ¬ Function.Injective B.mulVec := by
    intro hi
    have hr : finrank ℚ (span ℚ (Set.range Bᵀ.col)) = n := by
      rw [← rank_eq_finrank_span_cols,rank_transpose,rank_eq_finrank_span_cols]
      rw [Matrix.mulVec_injective_iff, linearIndependent_iff_card_eq_finrank_span,
        Set.finrank,Fintype.card_fin] at hi
      exact hi.symm
    have he := exists_fun_fin_finrank_span_eq ℚ (Set.range Bᵀ.col)
    rw [hr] at he
    obtain ⟨f,hf,_,hl⟩ := he
    choose g hg using hf
    let C : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => A (g i) j
    let D := C.map (Int.castRingHom ℚ)
    have hdf : Dᵀ.col = f := funext hg
    have hd' : Dᵀ.det ≠ 0 := by
      apply alternating_det_ne_zero
      rw [rank_eq_finrank_span_cols,hdf,← Set.finrank]
      exact ((linearIndependent_iff_card_eq_finrank_span.mp hl).symm.trans (Fintype.card_fin _))
    apply hd'
    rw [det_transpose]
    change ((Int.castRingHom ℚ).mapMatrix C).det = 0
    rw [← RingHom.map_det,show C.det = 0 from hd g,map_zero]
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨x,y,hxy,hne⟩ := hn
  refine ⟨x-y,sub_ne_zero.mpr hne,fun i => ?_⟩
  have hh : B *ᵥ (x-y) = 0 := by rw [mulVec_sub,hxy,sub_self]
  exact congrFun hh i
end Matrices.Quartic
end
section -- QuarticCurveClass
namespace Matrices.Quartic
open Polynomial Matrix Finset
noncomputable section
set_option maxHeartbeats 1100000 in
theorem curve_class {s : ℕ} (hs : 0 < s) {p : ℕ} {x₀ c₀ : ℤ}
    (hp : IsCoprime (54*c₀) (p:ℤ)) (R : ℤ[X]) (hr : R.natDegree = 3)
    {Y : ℝ} (hY : 0 ≤ Y)
    (hb : (Fintype.card (Equiv.Perm (Fin (s+s))) : ℝ)*Y^(s*(2*s+1)) < (p:ℝ)^(s*(2*s-1)))
    (S : Finset (ℤ × ℤ)) (hS : ∀ z ∈ S, (p:ℤ) ∣ z.1-x₀ ∧ (p:ℤ) ∣ z.2-c₀ ∧
        R.eval z.1 = 27*z.2^2 ∧ |(z.1:ℝ)| ≤ Y^2 ∧ |(z.2:ℝ)| ≤ Y^3) :
    S.card ≤ (2*s+3)*2 := by
  let A : Matrix S (Fin (s+s)) ℤ := Matrix.of fun z => curveRow s z.val.1 z.val.2
  obtain ⟨a,ha,hh⟩ := dependent_samples A (fun f =>
    curve_det_zero hs hp R (fun i => (f i).val) (fun i =>
      let h := hS _ (f i).property
      ⟨h.1,h.2.1,h.2.2.1⟩) hY (fun i => (hS _ (f i).property).2.2.2) hb)
  obtain ⟨G,hG,hg,hz⟩ := curve_eliminate a ha R hr
  let code : S → ↥G.roots.toFinset × Bool := fun z =>
    (⟨z.val.1,Multiset.mem_toFinset.mpr ((mem_roots hG).mpr
      (hz _ _ (hS _ z.property).2.2.1 (hh z)))⟩,decide (0 ≤ z.val.2))
  have hi : Function.Injective code := by
    intro x y he
    have hx : (x.val.1:ℚ) = y.val.1 := congrArg Subtype.val (congrArg Prod.fst he)
    have h₁ : x.val.1 = y.val.1 := Int.cast_injective hx
    have hh' : 0 ≤ x.val.2 ↔ 0 ≤ y.val.2 := by
      simpa only [code,decide_eq_decide] using congrArg Prod.snd he
    have h₂ := (hS _ x.property).2.2.1
    rw [h₁,(hS _ y.property).2.2.1] at h₂
    have hu := mul_left_cancel₀ (by decide : (27:ℤ) ≠ 0) h₂
    apply Subtype.ext (Prod.ext h₁ ?_)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with h|h <;> omega
  have hc := Fintype.card_le_of_injective code hi
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool] at hc
  exact hc.trans (Nat.mul_le_mul_right _ (G.roots.toFinset_card_le.trans ((card_roots' _).trans hg)))
end
end Matrices.Quartic
end
section -- QuarticCurvePrime
namespace Matrices.Quartic
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1100000 in
def pointResidue (p : ℕ) (z : ℤ × ℤ) : ZMod p × ZMod p := (z.1,z.2)
set_option maxHeartbeats 1100000 in
theorem residue_count {p : ℕ} (hp : p.Prime) (hp' : 54 < p) (R : ℤ[X]) (S : Finset (ℤ × ℤ))
    (hS : ∀ z ∈ S, R.eval z.1 = 27*z.2^2) : (S.image (pointResidue p)).card ≤ p*2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let U := S.image (pointResidue p)
  have he (z) (hz : z ∈ U) :
      (R.map (Int.castRingHom (ZMod p))).eval z.1 = 27*z.2^2 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    change (R.map (Int.castRingHom (ZMod p))).eval (Int.castRingHom _ x.1) = _
    rw [eval_map_apply,hS _ hx]
    simp [pointResidue]
  have hn : (27 : ZMod p) ≠ 0 := by
    have hh := (ZMod.natCast_eq_zero_iff 27 p).not.mpr (Nat.not_dvd_of_pos_of_lt
      (show 0 < 27 by decide) (by omega))
    norm_num at hh
    exact hh
  suffices h : U.card ≤ (univ : Finset (ZMod p)).card*2 by simpa [U,ZMod.card] using h
  refine BinaryNorm.fiber_card_le U univ Prod.fst (fun x _ => mem_univ _) 2 ?_
  intro x _
  let V := U.filter fun z => z.1 = x
  obtain h|⟨y,hy⟩ := V.eq_empty_or_nonempty
  · change V.card ≤ _;simp [h]
  have hv : V ⊆ {y,(x,-y.2)} := by
    intro w hw
    obtain ⟨hw',hx⟩ := mem_filter.mp hw
    obtain ⟨hy',hyx⟩ := mem_filter.mp hy
    have hh := he _ hw'
    rw [hx,← hyx,he y hy'] at hh
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hn hh) with ht|ht
    · exact mem_insert.mpr (Or.inl (Prod.ext (hx.trans hyx.symm) ht.symm))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext hx (by
        rw [show (x,-y.2).2 = -y.2 from rfl,ht,neg_neg]))))
  exact (card_le_card hv).trans ((card_insert_le _ _).trans (by simp))
set_option maxHeartbeats 1100000 in
theorem curve_prime {s : ℕ} (hs : 0 < s) {p : ℕ} (hp : p.Prime) (hp' : 54 < p)
    (R : ℤ[X]) (hr : R.natDegree = 3) {Y : ℝ} (hY : 0 ≤ Y)
    (hb : (Fintype.card (Equiv.Perm (Fin (s+s))) : ℝ)*Y^(s*(2*s+1)) < (p:ℝ)^(s*(2*s-1)))
    (S : Finset (ℤ × ℤ)) (hS : ∀ z ∈ S, R.eval z.1 = 27*z.2^2 ∧
        |(z.1:ℝ)| ≤ Y^2 ∧ |(z.2:ℝ)| ≤ Y^3) :
    (S.filter fun z => ¬(p:ℤ) ∣ z.2).card ≤ p*2*((2*s+3)*2) := by
  let V := S.filter fun z => ¬(p:ℤ) ∣ z.2
  let f := pointResidue p
  refine le_trans (BinaryNorm.fiber_card_le V (V.image f) f
    (fun z hz => mem_image_of_mem f hz) ((2*s+3)*2) ?_)
    (Nat.mul_le_mul_right _ (residue_count hp hp' R V (fun z hz => (hS z (mem_filter.mp hz).1).1)))
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have hn : ¬ (p:ℤ) ∣ 54 := by exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < 54) hp'
  have hpi : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hc : IsCoprime (54*x.2) (p:ℤ) :=
    ((hpi.irreducible.isCoprime_or_dvd _).resolve_right (fun h =>
      (hpi.dvd_or_dvd h).elim hn (mem_filter.mp hx).2)).symm
  apply curve_class hs (x₀:=x.1) hc R hr hY hb
  intro u hu
  obtain ⟨hu',he⟩ := mem_filter.mp hu
  exact ⟨(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrArg Prod.fst he.symm),
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrArg Prod.snd he.symm),
    hS _ (mem_filter.mp hu').1⟩
end
end Matrices.Quartic
end
section -- QuarticCurveScale
namespace Matrices.Quartic
open Finset
noncomputable section
set_option maxHeartbeats 1100000 in
theorem curve_order {ε : ℝ} (he : 0 < ε) :
    ∃ s : ℕ, 0 < s ∧ ((s*(2*s+1):ℕ):ℝ) ≤ (1+ε)*((s*(2*s-1):ℕ):ℝ) := by
  obtain ⟨s,hs⟩ := exists_nat_gt (2/ε)
  have hn : (0:ℝ) < s := lt_trans (by positivity) hs
  have hn' : 0 < s := by exact_mod_cast hn
  have h₁ : (1:ℝ) ≤ s := by exact_mod_cast hn'
  refine ⟨s,hn',?_⟩
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ 2*s)]
  push_cast
  rw [mul_left_comm (1+ε)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [(div_lt_iff₀ he).mp hs]) hn.le
set_option maxHeartbeats 1100000 in
theorem curve_scale {ε : ℝ} (he : 0 < ε) {M : ℝ} (hM : 1 ≤ M) :
    ∃ s : ℕ, 0 < s ∧ ∃ A : ℝ, 0 < A ∧ ∀ {T : ℝ}, 2 ≤ T →
      54 ≤ A*T^(1+ε) ∧ M*T ≤ A*T^(1+ε) ∧
      ∀ p : ℕ, A*T^(1+ε) < p →
        (Fintype.card (Equiv.Perm (Fin (s+s))) : ℝ)*(M*T)^(s*(2*s+1)) < (p:ℝ)^(s*(2*s-1)) := by
  obtain ⟨s,hs,h⟩ := curve_order he
  let m := s*(2*s-1)
  let d := s*(2*s+1)
  let F : ℝ := Fintype.card (Equiv.Perm (Fin (s+s)))
  let A := 54+M+F*M^d
  have hF : 0 ≤ F*M^d := by unfold F;positivity
  have ha : 54 ≤ A := by unfold A;linarith
  have hA : 1 ≤ A := by linarith
  refine ⟨s,hs,A,by linarith,?_⟩
  intro T ht
  have hy : 1 ≤ T := by linarith
  have hT : T ≤ T^(1+ε) := Real.self_le_rpow_of_one_le hy (by linarith)
  refine ⟨ha.trans (le_mul_of_one_le_right (by linarith) (hy.trans hT)),
    mul_le_mul (show M ≤ A by unfold A;linarith) hT (by linarith) (by linarith),?_⟩
  intro p hp
  have hm : 0 < m := Nat.mul_pos hs (by omega)
  calc
    _ = F*M^d*T^d := by rw [mul_pow,← mul_assoc]
    _ ≤ A^m * (T^(1+ε))^m := by
      refine mul_le_mul ((show F*M^d ≤ A by unfold A;linarith).trans
        (le_self_pow₀ hA hm.ne')) ?_ (by positivity) (by positivity)
      rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ T),← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hy h
    _ < _ := by
      rw [← mul_pow]
      exact pow_lt_pow_left₀ hp (by positivity) hm.ne'
end
end Matrices.Quartic
end
section -- QuarticCurveCount
namespace Matrices.Quartic
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1100000 in
theorem curve_count {ε : ℝ} (he : 0 < ε) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ R : ℤ[X], R.natDegree = 3 →
      ∀ S : Finset (ℤ × ℤ), (∀ z ∈ S, R.eval z.1 = 27*z.2^2 ∧ z.2 ≠ 0 ∧
        |(z.1:ℝ)| ≤ (M*T)^2 ∧ |(z.2:ℝ)| ≤ (M*T)^3) → (S.card:ℝ) ≤ C*T^(1+ε) := by
  obtain ⟨s,hs,A,hA,h⟩ := curve_scale he hM
  let k := (2*s+3)*2
  have hk : 0 < k := by unfold k;omega
  refine ⟨48*A*k,by positivity,?_⟩
  intro T ht R hr S hS
  obtain ⟨hb,hY,hp⟩ := h ht
  obtain ⟨p,q,r,h₁,h₂,h₃,hp',hpq,hqr,hr'⟩ := three_primes hb
  let U (l : ℕ) := S.filter fun z => ¬(l:ℤ) ∣ z.2
  have hc : S ⊆ U p ∪ (U q ∪ U r) := by
    intro z hz
    obtain ⟨_,hne,_,hy⟩ := hS z hz
    have hu := three_cover (by linarith : 0 ≤ A*T^(1+ε)) h₁ h₂ h₃ hp' hpq hqr hne
      (hy.trans (pow_le_pow_left₀ (by positivity) hY _))
    simpa only [U,mem_union,mem_filter,hz,true_and] using hu
  have hu (l : ℕ) (hl : l.Prime) (hp'' : p ≤ l) : (U l).card ≤ l*2*k := by
    have hh := hp'.trans_le (show (p:ℝ) ≤ l by exact_mod_cast hp'')
    exact curve_prime hs hl (by exact_mod_cast hb.trans_lt hh) R hr (by positivity : 0 ≤ M*T)
      (hp l hh) S (fun z hz => ⟨(hS _ hz).1,(hS _ hz).2.2⟩)
  have hc' := (card_le_card hc).trans ((card_union_le _ _).trans (Nat.add_le_add
    (hu p h₁ le_rfl) ((card_union_le _ _).trans (Nat.add_le_add
      (hu q h₂ hpq.le) (hu r h₃ (hpq.trans hqr).le)))))
  have hn : S.card ≤ 6*r*k := hc'.trans (by
    rw [← add_mul,← add_mul];exact Nat.mul_le_mul_right _ (by omega))
  exact (show (S.card:ℝ) ≤ 6*r*k by exact_mod_cast hn).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (by norm_num : (0:ℝ) ≤ 6))
      (Nat.cast_nonneg k)).trans_eq (by ring))
end
end Matrices.Quartic
end
section -- QuarticSquareCount
namespace Matrices.Quartic
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1100000 in
theorem square_charpoly_count {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ s : Finset (IntSquare 4),
      (∀ A ∈ s, IntEntryBound T A ∧ ¬CenteredEven A ∧
        SquareResolvent (quarticB A) (quarticC A) (quarticD A)) →
      ((s.image Matrix.charpoly).card : ℝ) ≤ C*T^6*T^ε := by
  obtain ⟨C,hC,h⟩ := BinaryNorm.norm_equation_bound 27 (by decide) 12
    (show (0:ℝ) ≤ 4*(36*16777216+3*16777216^2)^3 by norm_num) (half_pos he)
  obtain ⟨D,hD,hd⟩ := curve_count (half_pos he) (show (1:ℝ) ≤ 16777216 by norm_num)
  refine ⟨36*(36*16777216+3*16777216^2)*C*D,by positivity,?_⟩
  intro T ht s hs
  have ht' : 0 < T := by linarith
  let U := s.image Matrix.charpoly
  have he' (f : U) : ∃ A ∈ s, A.charpoly = f.val := mem_image.mp f.property
  choose A ha he' using he'
  let F (f : U) := ((A f).trace,P (quarticB (A f)) (quarticD (A f)))
  let H (f : U) := (quarticB (A f),quarticC (A f))
  choose z hz using fun f : U => (hs _ (ha f)).2.2
  let G (f : U) := (z f,Q (quarticB (A f)) (quarticC (A f)) (quarticD (A f)))
  have hb (p : ℤ × ℤ) (hp : p ∈ invariantBox T) :
      ((univ.filter (fun f => F f = p)).card : ℝ) ≤ C*T^(ε/2)*(D*T^(1+ε/2)) := by
    let V := univ.filter (fun f => F f = p)
    have hv (f) (hf : f ∈ V) : F f = p := (mem_filter.mp hf).2
    have hg : ((V.image G).card:ℝ) ≤ C*T^(ε/2) := by
      apply h (by linarith) (invariantBox_norm hp)
      intro u hu
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hu
      exact (hz f).trans (by rw [← hv f hf])
    refine (fiber_card_real V (V.image G) G (fun f hf => mem_image_of_mem G hf)
      (D*T^(1+ε/2)) ?_).trans (mul_le_mul_of_nonneg_right hg (by positivity))
    intro q _
    let W := V.filter (fun f => G f = q)
    have hw (f) (hf : f ∈ W) := hv f (mem_filter.mp hf).1
    have hi : Set.InjOn H (W : Set U) := by
      intro f hf g hg hh
      have h₁ := (hw f hf).trans (hw g hg).symm
      have h₂ := Prod.mk.inj hh
      have h₃ : quarticD (A f) = quarticD (A g) := by
        have h₄ := (Prod.mk.inj h₁).2
        unfold P at h₄
        rw [h₂.1] at h₄
        linarith
      exact Subtype.ext ((he' f).symm.trans ((quartic_same_poly (Prod.mk.inj h₁).1
        h₂.1 h₂.2 h₃).trans (he' g)))
    change (W.card:ℝ) ≤ _
    rw [← card_image_of_injOn hi]
    apply hd ht (curveEquation p.2 q.2) (curveEquation_degree _ _)
    intro w hw'
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hw'
    obtain ⟨h₁,h₂,_⟩ := coefficient_bounds ht'.le (hs _ (ha f)).1
    refine ⟨?_,fun hzero => (hs _ (ha f)).2.1 (quarticC_zero hzero),?_,?_⟩
    · rw [← hw f hf,← (mem_filter.mp hf).2]
      exact curveEquation_eval _ _ _
    · rw [mul_pow];exact h₁.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    · rw [mul_pow];exact h₂.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hu (f : U) (_ : f ∈ univ) : F f ∈ invariantBox T :=
    invariantBox_mem ht'.le (hs _ (ha f)).1
  have hsum := fiber_card_real univ (invariantBox T) F hu _ hb
  rw [card_univ,Fintype.card_coe] at hsum
  refine hsum.trans ((mul_le_mul_of_nonneg_right (invariantBox_card ht) (by positivity)).trans_eq ?_)
  rw [Real.rpow_add ht',Real.rpow_one,show T^ε = T^(ε/2)*T^(ε/2) by
    rw [← Real.rpow_add ht',add_halves]]
  ring
end
end Matrices.Quartic
end
section -- QuarticPaired
namespace Matrices.Quartic
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1100000 in
def pairBox (T : ℝ) :=
  intInterval (4*T) ×ˢ intInterval (16777216*T^2) ×ˢ intInterval (16777216*T^3)
set_option maxHeartbeats 1100000 in
theorem paired_charpoly_count {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ s : Finset (IntSquare 4),
      (∀ A ∈ s, IntEntryBound T A ∧ ¬CenteredEven A ∧ Paired (quarticB A) (quarticC A) (quarticD A)) →
      ((s.image Matrix.charpoly).card : ℝ) ≤ C*T^6*T^ε := by
  obtain ⟨C,hC,h⟩ := divisor_count_subpower 6 (show (0:ℝ) ≤ 16777216^2 by norm_num) he
  refine ⟨12*(3*16777216)*(3*16777216)*C*2,by positivity,?_⟩
  intro T ht s hs
  let U := s.image Matrix.charpoly
  have he' (f : U) : ∃ A ∈ s, A.charpoly = f.val := mem_image.mp f.property
  choose A ha he' using he'
  let F (f : U) := ((A f).trace, quarticB (A f),quarticC (A f))
  have hh (f : U) := coefficient_bounds (by linarith : 0 ≤ T) (hs _ (ha f)).1
  have hu (f : U) (_ : f ∈ univ) : F f ∈ pairBox T :=
    mem_product.mpr ⟨mem_intInterval.mpr (quartic_trace_le (hs _ (ha f)).1),
      mem_product.mpr ⟨mem_intInterval.mpr (hh f).1,mem_intInterval.mpr (hh f).2.1⟩⟩
  have hb (p : ℤ × ℤ × ℤ) (hp : p ∈ pairBox T) :
      ((univ.filter (fun f => F f = p)).card : ℝ) ≤ C*T^ε*2 := by
    let V := univ.filter (fun f => F f = p)
    have hv (f) (hf : f ∈ V) : F f = p := (mem_filter.mp hf).2
    have hi : Set.InjOn (fun f => quarticD (A f)) (V : Set U) := by
      intro f hf g hg hd
      have hh' := (hv f hf).trans (hv g hg).symm
      exact Subtype.ext ((he' f).symm.trans ((quartic_same_poly (congrArg Prod.fst hh')
        (congrArg (fun x => x.2.1) hh') (congrArg (fun x => x.2.2) hh') hd).trans (he' g)))
    change (V.card : ℝ) ≤ _
    obtain hV|⟨f,hf⟩ := V.eq_empty_or_nonempty
    · rw [hV,card_empty,Nat.cast_zero];positivity
    have hc : p.2.2 ≠ 0 := by
      intro hzero
      apply (hs _ (ha f)).2.1
      apply quarticC_zero
      exact (congrArg (fun x => x.2.2) (hv f hf)).trans hzero
    have hu' := mem_intInterval.mp (mem_product.mp (mem_product.mp hp).2).2
    have hm : (((p.2.2^2:ℤ).natAbs:ℕ):ℝ) ≤ 16777216^2*T^6 := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_pow,abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) hu' 2).trans_eq (by ring)
    rw [← card_image_of_injOn hi]
    have hz := pairing_fiber (b := p.2.1) hc (V.image fun f => quarticD (A f)) (by
      intro d hd
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hd
      rw [← hv g hg]
      exact (hs _ (ha g)).2.2)
    have hR := Nat.cast_le (α := ℝ) |>.mpr hz
    rw [Nat.cast_mul,Nat.cast_ofNat] at hR
    exact hR.trans (mul_le_mul_of_nonneg_right
      (h (by linarith) (Int.natAbs_pos.mpr (pow_ne_zero _ hc)) hm) (by norm_num))
  have hsum := Finset.sum_fiberwise_of_maps_to (s := univ) (t := pairBox T)
    (g := F) hu (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_coe] at hsum
  change (U.card : ℝ) ≤ _
  rw [← hsum]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul,pairBox,card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  have h₁ := (intInterval_card_bound (show 1 ≤ 4*T by linarith)).2
  have h₂ := (intInterval_card_bound (show 1 ≤ 16777216*T^2 by nlinarith)).2
  have h₃ := (intInterval_card_bound (show 1 ≤ 16777216*T^3 by
    linarith [one_le_pow₀ (show 1 ≤ T by linarith) (n := 3)])).2
  exact (mul_le_mul_of_nonneg_right (mul_le_mul h₁ (mul_le_mul h₂ h₃ (by positivity)
    (by positivity)) (by positivity) (by positivity)) (by positivity)).trans_eq (by ring)
end
end Matrices.Quartic
end
section -- QuarticAsymmetric
namespace Matrices
open Polynomial Finset Filter Asymptotics
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000 in
theorem quarticAsymmetric_polynomials (b : Body) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T →
      (((quarticAsymmetric b T).image Matrix.charpoly).card:ℝ) ≤ C*T^6*T^ε := by
  obtain ⟨C,hC,h⟩ := Quartic.paired_charpoly_count he
  obtain ⟨D,hD,hh⟩ := Quartic.square_charpoly_count he
  refine ⟨C+D,by positivity,?_⟩
  intro T ht
  let P (A : IntSquare 4) := Quartic.Paired (quarticB A) (quarticC A) (quarticD A)
  let U := (quarticAsymmetric b T).filter P
  let V := (quarticAsymmetric b T).filter (fun A => ¬P A)
  have hc : quarticAsymmetric b T = U ∪ V := (filter_union_filter_not_eq P _).symm
  have hp := h ht U (by
    intro A ha
    obtain ⟨ha',hp⟩ := mem_filter.mp ha
    obtain ⟨hx,hy,_⟩ := quarticAsymmetric_criterion ha'
    exact ⟨hx,hy,hp⟩)
  have hs := hh ht V (by
    intro A ha
    obtain ⟨ha',hp⟩ := mem_filter.mp ha
    obtain ⟨hx,hy,hz⟩ := quarticAsymmetric_criterion ha'
    exact ⟨hx,hy,hz.resolve_left hp⟩)
  rw [hc,image_union,add_mul,add_mul]
  exact (Nat.cast_le.mpr (card_union_le _ _)).trans (by rw [Nat.cast_add];exact add_le_add hp hs)
set_option maxHeartbeats 1100000 in
theorem quarticAsymmetric_upper (b : Body) (hu : Prescribed.UniformBound 4)
    (ε : ℝ) (he : 0 < ε) :
    (fun T => ((quarticAsymmetric b T).card : ℝ)) =O[atTop] (fun T : ℝ => T^(12+ε)) := by
  obtain ⟨C,hC,h⟩ := quarticAsymmetric_polynomials b (half_pos he)
  obtain ⟨U,hU,hh⟩ := integerCharpoly_bound hu (half_pos he)
  refine IsBigO.of_bound (C*U) ?_
  filter_upwards [eventually_ge_atTop (2:ℝ)] with T ht
  have ht' : 0 < T := by linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (by positivity)]
  have hs := hh ht (quarticAsymmetric b T) (fun _ ha => (quarticAsymmetric_criterion ha).1)
  refine hs.trans ((mul_le_mul_of_nonneg_right (h ht) (by positivity)).trans_eq ?_)
  rw [show ((4:ℕ):ℝ)*(((4:ℕ):ℝ)-1)/2+ε/2 = 6+ε/2 by norm_num,
    Real.rpow_add ht',Real.rpow_add ht',Real.rpow_ofNat,Real.rpow_ofNat,
    show T^ε = T^(ε/2)*T^(ε/2) by rw [← Real.rpow_add ht',add_halves]]
  ring
end
end Matrices
end
section -- CubicPolynomialCount
namespace Matrices
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1100000 in
theorem cubic_invariants_inj {f g : ℤ[X]} (hf : f.Monic) (hg : g.Monic)
    (df : f.natDegree = 3) (dg : g.natDegree = 3) (ht : f.coeff 2 = g.coeff 2)
    (hp : cubicP f = cubicP g) (hq : cubicQ f = cubicQ g) : f = g := by
  unfold cubicP at hp
  unfold cubicQ at hq
  rw [ht] at hp hq
  have h₁ : f.coeff 1 = g.coeff 1 := by linarith
  rw [h₁] at hq
  have h₀ : f.coeff 0 = g.coeff 0 := by linarith
  exact (cubic_expand hf df).trans (by rw [ht,h₁,h₀];exact (cubic_expand hg dg).symm)
set_option maxHeartbeats 1100000 in
theorem cubic_invariants_bound {T : ℝ} {f : ℤ[X]} (hf : weightedIntegral 3 T f) :
    |(f.coeff 2:ℝ)| ≤ 216*T ∧ |(cubicP f:ℝ)| ≤ 141912*T^2 := by
  have h₂ := hf.2.2 2
  have h₁ := hf.2.2 1
  norm_num at h₁ h₂
  refine ⟨h₂,?_⟩
  have hs := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at hs
  unfold cubicP
  push_cast
  apply abs_le.mpr
  constructor <;> nlinarith [abs_le.mp h₁,sq_nonneg (f.coeff 2:ℝ)]
set_option maxHeartbeats 1100000 in
def cubicCodeBox (T : ℝ) :=
  intInterval (216*T) ×ˢ intInterval (141912*T^2)
set_option maxHeartbeats 1100000 in
theorem cubic_polynomial_count {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ s : Finset ℤ[X],
      (∀ f ∈ s, weightedIntegral 3 T f ∧ Irreducible (f.map (Int.castRingHom ℚ)) ∧
        ¬FullSymmetric 3 (f.map (Int.castRingHom ℚ))) →
      (s.card : ℝ) ≤ C*T^3*T^ε := by
  obtain ⟨C,hC,h⟩ := BinaryNorm.norm_equation_bound 27 (by decide) 6
    (show (0:ℝ) ≤ 4*141912^3 by norm_num) he
  refine ⟨3*216*(3*141912)*C,by positivity,?_⟩
  intro T ht s hs
  let F (f : ℤ[X]) := (f.coeff 2,cubicP f)
  have hu (f) (hf : f ∈ s) : F f ∈ cubicCodeBox T := by
    obtain ⟨h₁,h₂⟩ := cubic_invariants_bound (hs _ hf).1
    exact mem_product.mpr ⟨mem_intInterval.mpr h₁,mem_intInterval.mpr h₂⟩
  have hb (p : ℤ × ℤ) (hp : p ∈ cubicCodeBox T) :
      ((s.filter (fun f => F f = p)).card : ℝ) ≤ C*T^ε := by
    let V := s.filter (fun f => F f = p)
    have hv (f : V) : f.val.coeff 2 = p.1 ∧ cubicP f.val = p.2 :=
      Prod.mk.inj (mem_filter.mp f.property).2
    have hh (f : V) := hs f.val (mem_filter.mp f.property).1
    choose z hz using fun f : V => cubic_discriminant_square (hh f).1.1 (hh f).1.2.1
      (hh f).2.1 (hh f).2.2
    let E (f : V) := (z f,cubicQ f.val)
    have hi : Function.Injective E := by
      intro f g hfg
      exact Subtype.ext (cubic_invariants_inj (hh f).1.1 (hh g).1.1 (hh f).1.2.1
        (hh g).1.2.1 ((hv f).1.trans (hv g).1.symm) ((hv f).2.trans (hv g).2.symm)
        (congrArg Prod.snd hfg))
    have hx : ((-4*p.2^3:ℤ):ℝ) ≤ 4*141912^3*T^6 := by
      have hh' := pow_le_pow_left₀ (abs_nonneg _) (mem_intInterval.mp (mem_product.mp hp).2) 3
      push_cast
      calc
        _ ≤ 4*|(p.2:ℝ)^3| := by linarith [neg_le_abs ((p.2:ℝ)^3)]
        _ ≤ _ := by rw [abs_pow];linarith
    have h' := h (by linarith) hx (univ.image E) (by
      intro u hu
      obtain ⟨f,_,rfl⟩ := mem_image.mp hu
      exact (hz f).trans (by rw [(hv f).2]))
    rwa [card_image_of_injective _ hi,card_univ,Fintype.card_coe] at h'
  have hsum := Finset.sum_fiberwise_of_maps_to (s := s) (t := cubicCodeBox T)
    (g := F) hu (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hsum
  rw [← hsum]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul,cubicCodeBox,card_product,Nat.cast_mul]
  have h₁ := (intInterval_card_bound (show 1 ≤ 216*T by linarith)).2
  have h₂ := (intInterval_card_bound (show 1 ≤ 141912*T^2 by nlinarith)).2
  exact (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    (by positivity)).trans_eq (by ring)
end
end Matrices
end
section -- CubicMain
namespace Matrices
open Polynomial Finset Filter Real
noncomputable section
set_option maxHeartbeats 1100000 in
theorem cubic_exceptional_polynomials {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T →
      ((exceptionalPolynomials 3 T).card : ℝ) ≤ C*T^(3+ε) := by
  classical
  obtain ⟨C,hC,h⟩ := cubic_polynomial_count he
  refine ⟨C,hC,?_⟩
  intro T ht
  let S := (weightedIntegral_finite 3 T).toFinset.filter fun f =>
    Irreducible (f.map (Int.castRingHom ℚ)) ∧ ¬FullSymmetric 3 (f.map (Int.castRingHom ℚ))
  have hs : exceptionalPolynomials 3 T ⊆ S.image (Polynomial.map (Int.castRingHom ℚ)) := by
    intro f hf
    obtain ⟨hg,hi⟩ := mem_filter.mp hf
    obtain ⟨g,hmem,rfl⟩ := mem_image.mp hg
    exact mem_image.mpr ⟨g,mem_filter.mpr ⟨hmem,hi⟩,rfl⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans ?_
  rw [Real.rpow_add (by linarith),Real.rpow_ofNat,← mul_assoc]
  apply h ht
  intro f hf
  obtain ⟨hg,hi⟩ := mem_filter.mp hf
  exact ⟨(Set.Finite.mem_toFinset (weightedIntegral_finite 3 T)).mp hg,hi⟩
set_option maxHeartbeats 1100000 in
theorem cubic_exceptional_upper (b : Body) (hu : Prescribed.UniformBound 3)
    (ε : ℝ) (he : 0 < ε) :
    (fun T => (exceptionalCount 3 b T : ℝ) - reducibleCount 3 b T)
      =O[atTop] (fun T : ℝ => T^(6+ε)) := by
  classical
  obtain ⟨U,hU,h1⟩ := hu (ε/2) (by linarith)
  obtain ⟨P,_,h2⟩ := cubic_exceptional_polynomials (show 0 < ε/2 by linarith)
  refine Asymptotics.isBigO_iff.mpr ⟨P*U,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with T ht
  have ht0 : 0 < T := by linarith
  have h3 (f : ℚ[X]) (hf : f ∈ exceptionalPolynomials 3 T) :
      (charpolyMultiplicity 3 b T f : ℝ) ≤ U * T^(3+ε/2) := by
    refine le_trans (Nat.cast_le.mpr (charpolyMultiplicity_le_box 3 b T f)) ?_
    obtain ⟨g,hg,rfl⟩ := mem_image.mp (mem_filter.mp hf).1
    have hg' := (Set.Finite.mem_toFinset _).mp hg
    convert h1 g hg'.1 hg'.2.1 ht using 3 <;> first | rfl | norm_num
  have hle : reducibleCount 3 b T ≤ exceptionalCount 3 b T := by
    rw [exceptional_decomposition (by decide : 0 < 3)]
    omega
  rw [← Nat.cast_sub hle, exceptional_count_exact (by decide : 0 < 3) b ht0.le,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), Nat.cast_sum]
  refine (sum_le_sum h3).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (h2 ht) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.rpow_add ht0]
  congr 2
  ring
end
end Matrices
end
section -- JointGaloisEquiv
open Polynomial NumberField
namespace Matrices
variable {r : ℕ} {m : Fin r → ℕ} {f : Fin r → ℚ[X]}
set_option maxHeartbeats 1100000 in
theorem RationalFullGalois.mulEquiv (h : RationalFullGalois m f)
    (hf : ∀ i, (f i).Monic ∧ (f i).natDegree = m i) :
    let K := (∏ i, f i).SplittingField
    ∃ (a : ∀ i, Fin (m i) → K)
      (e : Gal(K/ℚ) ≃* (∀ i, Equiv.Perm (Fin (m i)))),
      Function.Injective (fun x : Σ i, Fin (m i) => a x.1 x.2) ∧
      (∀ i j, aeval (a i j) (f i) = 0) ∧
      ∀ (σ : Gal(K/ℚ)) i j, σ (a i j) = a i (e σ i j) := by
  classical
  obtain ⟨g,he,a,ha,ht⟩ := h
  have he' : (∏ i, f i) = (∏ i, g i).map (algebraMap ℤ ℚ) := by
    rw [Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ => (he i).symm
  dsimp only
  rw [he']
  let K := jointField g
  have hi (i) : Function.Injective (a i) := fun j l hh => by
    simpa using ha.1 (a₁ := ⟨i,j⟩) (a₂ := ⟨i,l⟩) hh
  have hr (i j) : aeval (a i j) (f i) = 0 := by
    rw [← he i, ← aeval_eq_aeval_map (by exact Subsingleton.elim _ _)]
    exact ha.2 i j
  have hall (i) (x : K) (hx : aeval x (f i) = 0) : ∃ j, a i j = x :=
    (distinct_roots_bound (f i) (hf i).1 (a i) (hi i) (hr i)).2 (hf i).2 x hx
  have hσ (σ : Gal(K/ℚ)) (i) : ∃ u : Equiv.Perm (Fin (m i)),
      ∀ j, σ (a i j) = a i (u j) := by
    choose u hu using fun j => hall i (σ (a i j)) (by
      rw [aeval_algHom_apply,hr,map_zero])
    have hni : Function.Injective u := by
      intro j l h
      exact hi i (σ.injective ((hu j).symm.trans ((congrArg (a i) h).trans (hu l))))
    exact ⟨Equiv.ofBijective u (Finite.injective_iff_bijective.mp hni),fun j => (hu j).symm⟩
  choose u hu using hσ
  let e : Gal(K/ℚ) →* (∀ i, Equiv.Perm (Fin (m i))) :=
    { toFun := u
      map_one' := by
        ext i j : 2
        exact hi i (hu 1 i j).symm
      map_mul' := by
        intro σ τ
        ext i j : 2
        apply hi i
        exact (hu (σ*τ) i j).symm.trans ((congrArg σ (hu τ i j)).trans (hu σ i _)) }
  have hinj : Function.Injective e := by
    intro σ τ hστ
    apply Polynomial.Gal.ext (p := (∏ i, g i).map (algebraMap ℤ ℚ)) (σ := σ) (τ := τ)
    intro y hy
    have hz : aeval y (∏ i, f i) = 0 := by
      rw [he']
      exact (mem_rootSet.mp hy).2
    rw [map_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨i,_,hyi⟩ := hz
    obtain ⟨j,rfl⟩ := hall i y hyi
    change σ (a i j) = τ (a i j)
    rw [hu,hu,show u σ = u τ from hστ]
  have hsurj : Function.Surjective e := by
    intro π
    have hπ : π ∈ rootAction a := ht.symm ▸ Subgroup.mem_top π
    obtain ⟨σ,hσ'⟩ := hπ
    refine ⟨σ,?_⟩
    ext i j : 2
    exact hi i ((hu σ i j).symm.trans (hσ' i j))
  exact ⟨a,MulEquiv.ofBijective e ⟨hinj,hsurj⟩,ha.1,hr,hu⟩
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
theorem box_le_supplement (n : ℕ) (T : ℝ) :
    OMA.S_arxiv_2506_06463.exceptionalCount n T ≤ Matrices.exceptionalCount n .box T := by
  let S := {A : Matrix (Fin n) (Fin n) ℤ //
    (∀ i j, |(A i j : ℝ)| ≤ T) ∧ OMA.S_arxiv_2506_06463.Exceptional A}
  let F := Matrices.family .box T
    (fun A : Matrices.Mat n => ¬Matrices.FullSymmetric n A.charpoly)
  have key (A : S) : A.val.map (fun z : ℤ => (z : ℚ)) ∈ F := by
    let B := A.val.map (fun z : ℤ => (z : ℚ))
    refine Matrices.mem_family.mpr ⟨⟨fun i j => ⟨A.val i j,rfl,A.property.1 i j⟩,
      fun h => by cases h⟩, ?_⟩
    intro h
    have e := Matrices.RationalFullGalois.mulEquiv
      (m := fun _ : Fin 1 => n) (f := fun _ => B.charpoly) h
      (fun _ => ⟨B.charpoly_monic, by simp⟩)
    rw [Fin.prod_univ_one] at e
    obtain ⟨_,φ,_⟩ := e
    exact A.property.2 ⟨φ.trans (MulEquiv.piUnique (fun _ : Fin 1 => Equiv.Perm (Fin n)))⟩
  let f : S → ↥F := fun A => ⟨_,key A⟩
  have inj : Function.Injective f := by
    intro A B e
    apply Subtype.ext
    ext i j
    exact Int.cast_injective (α := ℚ) (congrArg (fun a : ↥F => a.val i j) e)
  have hc := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α := ↥F), Fintype.card_coe] at hc
  exact hc


namespace Matrices
set_option maxHeartbeats 1100000 in
theorem irreducibleContribution {n : ℕ} (hn : 3 ≤ n) (hu : Prescribed.UniformBound n) :
    (fun T => (exceptionalCount n .box T : ℝ) - reducibleCount n .box T)
      =O[atTop] (fun T : ℝ => T^(n^2-n+1)) := by
  rcases Nat.eq_or_lt_of_le hn with h|h
  · subst n
    have hh := cubic_exceptional_upper .box hu 1 (by norm_num)
    rw [show (6:ℝ)+1 = ((7:ℕ):ℝ) by norm_num] at hh
    simp only [Real.rpow_natCast] at hh
    exact hh
  rcases Nat.eq_or_lt_of_le (show 4 ≤ n from h) with h'|h'
  · subst n
    have hh := quarticAsymmetric_upper .box hu 1 (by norm_num)
    rw [show (12:ℝ)+1 = ((13:ℕ):ℝ) by norm_num] at hh
    simp only [Real.rpow_natCast] at hh
    refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_bound 1 ?_)
      ((centeredEvenFamily_bound .box).add hh)
    filter_upwards with T
    have hc := Nat.cast_le (α := ℝ) |>.mpr (quartic_exceptional_cover .box T)
    simp only [Nat.cast_add] at hc
    have hl : (reducibleCount 4 .box T : ℝ) ≤ exceptionalCount 4 .box T := by
      rw [exceptional_decomposition (by decide : 0 < 4), Nat.cast_add]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hl), Real.norm_of_nonneg (by positivity),one_mul]
    linarith only [hc]
  have hh := exceptional_matrix_bound h' .box hu (1/2) (by norm_num)
  simp only [sub_add_cancel,Real.rpow_natCast] at hh
  exact hh
end Matrices

set_option maxHeartbeats 1100000 in
theorem OMA.solution : OMA.R_arxiv_2506_06463_R3.H2 := by
  intro n hn h
  have hu : Matrices.Prescribed.UniformBound n := by
    intro ε he
    obtain ⟨C,hC,hf⟩ := h ε he
    refine ⟨C,hC,?_⟩
    intro f hm hd T ht
    have hs := hf f hm hd ht
    rw [cardBox n T (fun A => A.charpoly = f.map (Int.castRingHom ℚ))] at hs
    exact hs
  obtain ⟨K,hK,hb⟩ := (Matrices.irreducibleContribution hn hu).exists_pos
  refine ⟨K,hK,?_⟩
  filter_upwards [hb.bound,eventually_ge_atTop (0:ℝ)] with T hx hT
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hT _)] at hx
  rw [cardBox n T (fun A => ¬Irreducible A.charpoly)]
  change _ ≤ (Matrices.reducibleCount n .box T : ℝ) + _
  exact (Nat.cast_le.mpr (box_le_supplement n T)).trans
    (sub_le_iff_le_add'.mp ((le_abs_self _).trans hx))
