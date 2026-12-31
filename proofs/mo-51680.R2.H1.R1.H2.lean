import OMAReductions.R_mo_51680_R2_H1_R1
/- 改编自 OpenAI 的 Lean 形式化项目 https://github.com/openai/math
   版本 0364b3e06d1c3b91010358658966a9ae79491f15，Apache License 2.0。
   引用模块来自 OAI.Analysis.Commutator 及 OAI.Analysis.Unitarizability。
   本版提取并合并相关引理，适配 Lean 4.33.1，改写了因子估计和正则表示的衔接证明。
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
-- BicommutantRange
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexStarModule CStarAlgebra
open ComplexStarModule
namespace Kadison.BicommutantRange
variable {B : Type*} [CStarAlgebra B]
lemma eq_of_selfAdjoint_contractions (S : StarSubalgebra ℂ B)
    (h : ∀ T∈Set.centralizer (Set.centralizer (S : Set B)),
      IsSelfAdjoint T → ‖T‖≤1 → T∈S) :
    Set.centralizer (Set.centralizer (S : Set B))=(S : Set B) := by
  have hs : ∀ T∈Set.centralizer (Set.centralizer (S : Set B)), IsSelfAdjoint T → T∈S := by
    intro T hT hsT
    by_cases hz : T=0
    · rw [hz]; exact S.zero_mem
    have hn : ‖T‖≠0 := norm_ne_zero_iff.mpr hz
    have hm : (‖T‖⁻¹:ℝ) • T∈Set.centralizer (Set.centralizer (S : Set B)) := by
      intro b hb
      simp only [mul_smul_comm,smul_mul_assoc,hT b hb]
    have hs' : IsSelfAdjoint ((‖T‖⁻¹:ℝ) • T) := (IsSelfAdjoint.all _).smul hsT
    have hnorm : ‖(‖T‖⁻¹:ℝ) • T‖≤1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg T)),inv_mul_cancel₀ hn]
    have hd := S.smul_mem (h _ hm hs' hnorm) (‖T‖:ℂ)
    simpa only [Complex.coe_smul,smul_smul,mul_inv_cancel₀ hn,one_smul] using hd
  let D := StarSubalgebra.centralizer ℂ ((StarSubalgebra.centralizer ℂ (S : Set B)) : Set B)
  have he : (D : Set B)=Set.centralizer (Set.centralizer (S : Set B)) := by
    simp only [D,StarSubalgebra.coe_centralizer_centralizer,StarMemClass.star_coe_eq,Set.union_self]
  apply Set.Subset.antisymm
  · intro T hT
    have hTD : T∈D := by rw [←SetLike.mem_coe,he]; exact hT
    let r : ℝ := 2⁻¹
    have hr : (ℜ T : B)∈D := by
      have h := D.smul_mem (D.add_mem hTD (D.star_mem' hTD)) (r:ℂ)
      rw [Complex.coe_smul] at h
      exact h
    have hi : (ℑ T : B)∈D := by
      have h := D.smul_mem (D.smul_mem (D.sub_mem hTD (D.star_mem' hTD)) (r:ℂ)) (-Complex.I)
      rw [Complex.coe_smul] at h
      exact h
    have hr' := hs (ℜ T) (by rw [←he]; exact hr) (ℜ T).property
    have hi' := hs (ℑ T) (by rw [←he]; exact hi) (ℑ T).property
    change T∈S
    have ht : (ℜ T:B)+Complex.I • (ℑ T:B)∈S := S.add_mem hr' (S.smul_mem hi' Complex.I)
    rw [realPart_add_I_smul_imaginaryPart] at ht
    exact ht
  · exact Set.subset_centralizer_centralizer
lemma starHom_range {A : Type*} [CStarAlgebra A] (φ : A →⋆ₐ[ℂ] B)
    (h : ∀ T∈Set.centralizer (Set.centralizer (Set.range φ)),
      IsSelfAdjoint T → ‖T‖≤1 → T∈Set.range φ) :
    Set.centralizer (Set.centralizer (Set.range φ))=Set.range φ :=
  eq_of_selfAdjoint_contractions φ.range h
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma operatorHom_range {A : Type*} [CStarAlgebra A] (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (h : ∀ T∈Set.centralizer (Set.centralizer (Set.range φ)),
      IsSelfAdjoint T → ‖T‖≤1 → T∈Set.range φ) :
    Set.centralizer (Set.centralizer (Set.range φ))=Set.range φ :=
  starHom_range φ h
def ofStarHom {A : Type*} [CStarAlgebra A] (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hφ : Set.centralizer (Set.centralizer (Set.range φ))=Set.range φ) : VonNeumannAlgebra H where
  toStarSubalgebra := φ.range
  centralizer_centralizer' := hφ
end Kadison.BicommutantRange
end
end
end
end OAI
-- KaplanskyRational
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace
namespace Kadison.Kaplansky
def rationalClip (t : ℝ) : ℝ := 2*t/(1+t^2)
def rationalKernel (t : ℝ) : ℝ := (1+t^2)⁻¹
lemma denom_pos (t : ℝ) : 0<1+t^2 := by positivity
lemma continuous_rationalKernel : Continuous rationalKernel := by
  unfold rationalKernel
  exact (continuous_const.add (continuous_id.pow 2)).inv₀ (fun t => ne_of_gt (denom_pos t))
lemma continuous_rationalClip : Continuous rationalClip := by
  unfold rationalClip
  exact (continuous_const.mul continuous_id).div
    (continuous_const.add (continuous_id.pow 2)) (fun t => ne_of_gt (denom_pos t))
lemma rationalKernel_bound (t : ℝ) : ‖rationalKernel t‖≤1 := by
  rw [rationalKernel,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (denom_pos t))]
  exact (inv_le_one₀ (denom_pos t)).mpr (by nlinarith [sq_nonneg t])
lemma rationalClip_bound (t : ℝ) : ‖rationalClip t‖≤1 := by
  rw [rationalClip,Real.norm_eq_abs,abs_div,abs_of_pos (denom_pos t)]
  apply (div_le_one (denom_pos t)).mpr
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [sq_nonneg (|t|-1),sq_abs t]
def rationalLift (t : ℝ) : ℝ := t/(1+Real.sqrt (1-t^2))
lemma lift_denom_pos (t : ℝ) : 0<1+Real.sqrt (1-t^2) := by positivity
lemma continuous_rationalLift : Continuous rationalLift := by
  unfold rationalLift
  exact continuous_id.div
    (continuous_const.add ((continuous_const.sub (continuous_id.pow 2)).sqrt))
    (fun t => ne_of_gt (lift_denom_pos t))
lemma rationalClip_lift {t : ℝ} (ht : |t|≤1) :
    rationalClip (rationalLift t)=t := by
  have ht2 : 0≤1-t^2 := by
    have := sq_abs t
    nlinarith [abs_nonneg t]
  have hs := Real.sq_sqrt ht2
  have hd := ne_of_gt (lift_denom_pos t)
  unfold rationalClip rationalLift
  apply (div_eq_iff (ne_of_gt (denom_pos _))).mpr
  field_simp
  have he : (1+Real.sqrt (1-t^2))^2+t^2=2*(1+Real.sqrt (1-t^2)) := by nlinarith
  rw [he]
  ring
variable {A : Type*} [CStarAlgebra A]
def kernel (a : A) : A := cfc rationalKernel a
def clip (a : A) : A := cfc rationalClip a
lemma kernel_norm_le (a : A) : ‖kernel a‖≤1 :=
  norm_cfc_le (by norm_num) (fun t _ => rationalKernel_bound t)
lemma clip_norm_le (a : A) : ‖clip a‖≤1 :=
  norm_cfc_le (by norm_num) (fun t _ => rationalClip_bound t)
lemma clip_selfAdjoint (a : A) : IsSelfAdjoint (clip a) := cfc_predicate _ _
lemma kernel_selfAdjoint (a : A) : IsSelfAdjoint (kernel a) := cfc_predicate _ _
lemma clip_formula {a : A} (ha : IsSelfAdjoint a) :
    clip a=(2:ℝ) • (a*kernel a) := by
  unfold clip rationalClip kernel
  have he : (fun t : ℝ => 2*t/(1+t^2))=(fun t => 2*(t*rationalKernel t)) := by
    funext t
    simp only [rationalKernel,div_eq_mul_inv,mul_assoc]
  rw [he,cfc_const_mul (2:ℝ) (fun t => t*rationalKernel t) a
    (continuous_id.mul continuous_rationalKernel).continuousOn,
    cfc_mul (fun t:ℝ=>t) rationalKernel a continuous_id.continuousOn
      continuous_rationalKernel.continuousOn,cfc_id' ℝ a ha]
lemma kernel_commute {a : A} (ha : IsSelfAdjoint a) : Commute a (kernel a) := by
  have h := cfc_commute_cfc (fun t : ℝ => t) rationalKernel a
  rwa [cfc_id' ℝ a ha] at h
lemma kernel_den {a : A} (ha : IsSelfAdjoint a) : kernel a*(1+a*a)=1 := by
  have hden : cfc (fun t : ℝ => 1+t^2) a=1+a*a := by
    rw [cfc_const_add (1:ℝ) (fun t => t^2) a (continuous_id.pow 2).continuousOn ha,
      cfc_pow_id a 2 ha,pow_two,map_one]
  rw [←hden, kernel,←cfc_mul rationalKernel (fun t : ℝ => 1+t^2) a
    continuous_rationalKernel.continuousOn (continuous_const.add (continuous_id.pow 2)).continuousOn]
  have he : (fun t : ℝ => rationalKernel t*(1+t^2))=(fun _ => 1) := by
    funext t
    exact inv_mul_cancel₀ (ne_of_gt (denom_pos t))
  rw [he,cfc_const_one ℝ a ha]
lemma den_kernel {a : A} (ha : IsSelfAdjoint a) : (1+a*a)*kernel a=1 := by
  have h := congrArg star (kernel_den ha)
  simpa only [star_mul,star_add,star_one,ha.star_eq,(kernel_selfAdjoint a).star_eq] using h
lemma clip_difference {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    clip a-clip b=(2:ℝ) • (kernel a*(a-b)*kernel b)-
      clip a*(a-b)*b*kernel b := by
  have hka := kernel_commute ha
  have hab : a*kernel a-b*kernel b=
      kernel a*(a-b)*kernel b-a*kernel a*(a-b)*b*kernel b := by
    calc
      a*kernel a-b*kernel b =
        a*kernel a*((1+b*b)*kernel b)-(kernel a*(1+a*a))*b*kernel b := by
          rw [den_kernel hb,kernel_den ha,mul_one,one_mul]
      _ = _ := by noncomm_ring [hka.eq]
  rw [clip_formula ha,clip_formula hb,←smul_sub,hab,smul_sub]
  simp only [smul_mul_assoc]
def lift (a : A) : A := cfc rationalLift a
lemma lift_selfAdjoint (a : A) : IsSelfAdjoint (lift a) := cfc_predicate _ _
lemma clip_lift {a : A} (ha : IsSelfAdjoint a) (hn : ‖a‖≤1) : clip (lift a)=a := by
  nontriviality A
  rw [clip,lift,←cfc_comp rationalClip rationalLift a ha
    continuous_rationalClip.continuousOn continuous_rationalLift.continuousOn]
  calc
    cfc (rationalClip ∘ rationalLift) a = cfc (fun t:ℝ=>t) a := by
      apply cfc_congr
      intro t ht
      exact rationalClip_lift ((spectrum.norm_le_norm_of_mem ht).trans hn)
    _=a := cfc_id' ℝ a ha
end Kadison.Kaplansky
end
end
end
end OAI
-- CStarRangeLifts
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexStarModule CStarAlgebra
namespace Kadison.CStarRangeLifts
open Kaplansky ComplexStarModule
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
variable (φ : A →⋆ₐ[ℂ] B)
theorem selfAdjoint_contraction {b : B} (hb : IsSelfAdjoint b) (hn : ‖b‖≤1)
    (hr : b∈Set.range φ) : ∃ a : A, IsSelfAdjoint a ∧ ‖a‖≤1 ∧ φ a=b := by
  obtain ⟨a,ha⟩ := hr
  let a₀ : A := ℜ a
  have ha₀ : IsSelfAdjoint a₀ := (ℜ a).property
  have he : φ a₀=b := by rw [show a₀=(ℜ a:A) from rfl,map_realPart,ha,hb.coe_realPart]
  refine ⟨clip (lift a₀),clip_selfAdjoint _,clip_norm_le _,?_⟩
  rw [clip,φ.map_cfc rationalClip (lift a₀) continuous_rationalClip.continuousOn
    (by fun_prop) (lift_selfAdjoint _) ((lift_selfAdjoint a₀).map φ),lift,
    φ.map_cfc rationalLift a₀ continuous_rationalLift.continuousOn (by fun_prop) ha₀ (ha₀.map φ),he]
  exact clip_lift hb hn
theorem contraction {b : B} (hn : ‖b‖≤1) (hr : b∈Set.range φ) :
    ∃ a : A, ‖a‖≤2 ∧ φ a=b := by
  obtain ⟨a,ha⟩ := hr
  obtain ⟨x,hx,hnx,hex⟩ := selfAdjoint_contraction φ (ℜ b).property
    ((realPart.norm_le b).trans hn) ⟨(ℜ a:A),by rw [map_realPart,ha]⟩
  obtain ⟨y,hy,hny,hey⟩ := selfAdjoint_contraction φ (ℑ b).property
    ((imaginaryPart.norm_le b).trans hn) ⟨(ℑ a:A),by rw [map_imaginaryPart,ha]⟩
  refine ⟨x+Complex.I • y,?_,?_⟩
  · calc
      _≤‖x‖+‖Complex.I • y‖ := norm_add_le _ _
      _=‖x‖+‖y‖ := by rw [norm_smul,Complex.norm_I,one_mul]
      _≤2 := by linarith
  · rw [map_add,map_smul,hex,hey,realPart_add_I_smul_imaginaryPart]
end Kadison.CStarRangeLifts
end
end
end
end OAI
-- BicommutantOrbit
namespace OAI
noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
open scoped InnerProductSpace
open scoped TensorProduct
open scoped TensorProduct InnerProductSpace Topology
open UniformSpace Completion Filter
open scoped TensorProduct
open UniformSpace Completion
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Kadison
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def orbitSubmodule (S : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) : Submodule ℂ H where
  carrier := {x | ∃ a : H →L[ℂ] H, a ∈ S ∧ a ξ = x}
  zero_mem' := ⟨0, S.zero_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, S.add_mem ha hb, rfl⟩
  smul_mem' := by
    rintro c x ⟨a, ha, rfl⟩
    exact ⟨c • a, S.smul_mem ha c, rfl⟩
def cyclicSubspace (S : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) : Submodule ℂ H :=
  (orbitSubmodule S ξ).topologicalClosure
instance (S : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) : IsClosed ((cyclicSubspace S ξ : Submodule ℂ H) : Set H) :=
  (orbitSubmodule S ξ).isClosed_topologicalClosure
lemma mem_cyclicSubspace_self (S : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) :
    ξ ∈ cyclicSubspace S ξ := by
  exact (orbitSubmodule S ξ).le_topologicalClosure ⟨1, S.one_mem, by simp⟩
lemma cyclicSubspace_invariant (S : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H)
    {a : H →L[ℂ] H} (ha : a ∈ S) :
    ∀ x ∈ cyclicSubspace S ξ, a x ∈ cyclicSubspace S ξ := by
  intro x hx
  apply closure_minimal (t := {x | a x ∈ cyclicSubspace S ξ}) ?_ ?_ hx
  · rintro y ⟨b, hb, rfl⟩
    exact (orbitSubmodule S ξ).le_topologicalClosure
      ⟨a * b, S.mul_mem ha hb, rfl⟩
  · exact (orbitSubmodule S ξ).isClosed_topologicalClosure.preimage a.continuous
lemma projection_commutes_of_invariant (P : Submodule ℂ H) [P.HasOrthogonalProjection]
    (a : H →L[ℂ] H)
    (ha : ∀ x ∈ P, a x ∈ P) (hstar : ∀ x ∈ P, (star a) x ∈ P) :
    P.starProjection * a = a * P.starProjection := by
  ext x
  change P.starProjection (a x) = a (P.starProjection x)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ha _ (P.starProjection_apply_mem x)
  · intro w hw
    rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right]
    exact Submodule.starProjection_inner_eq_zero x _ (hstar w hw)
lemma cyclic_projection_mem_commutant (S : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) :
    (cyclicSubspace S ξ).starProjection ∈ Set.centralizer (S : Set (H →L[ℂ] H)) := by
  intro a ha
  exact (projection_commutes_of_invariant (cyclicSubspace S ξ) a
    (cyclicSubspace_invariant S ξ ha) (cyclicSubspace_invariant S ξ (star_mem ha))).symm
theorem bicommutant_mem_cyclicSubspace (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : H →L[ℂ] H} (hT : T ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (ξ : H) : T ξ ∈ cyclicSubspace S ξ := by
  apply Submodule.starProjection_eq_self_iff.mp
  have h := congrArg (fun R : H →L[ℂ] H => R ξ)
    (hT _ (cyclic_projection_mem_commutant S ξ))
  simpa only [mul_apply_eq_comp,
    Submodule.starProjection_eq_self_iff.mpr (mem_cyclicSubspace_self S ξ)] using h
end Kadison
end
end OAI
-- CyclicMatrix
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators ComplexOrder InnerProductSpace
namespace Kadison.CyclicColumns
variable {A H F ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Fintype ι]
local instance : DecidableEq ι := Classical.decEq ι
def matrixAction (X : ι → ι → H →L[ℂ] F) :
    PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => F) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => F)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => ∑ j : ι,
      (X i j).comp (PiLp.proj 2 (fun _ : ι => H) j)))
omit [CompleteSpace H] [CompleteSpace F] in
@[simp] lemma matrixAction_apply (X : ι → ι → H →L[ℂ] F)
    (x : PiLp 2 (fun _ : ι => H)) (i : ι) :
    matrixAction X x i=∑ j, X i j (x j) := by
  simp [matrixAction]
def matrixRepresentation (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    CStarMatrix ι ι A →⋆ₐ[ℂ] (PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H)) where
  toFun X := matrixAction (fun i j => σ (X i j))
  map_zero' := by ext x i; simp
  map_one' := by
    classical
    ext x i
    rw [matrixAction_apply]
    change ∑ j, σ ((1 : CStarMatrix ι ι A) i j) (x j)=x i
    have he (j : ι) : σ ((1 : CStarMatrix ι ι A) i j) (x j)=if i=j then x j else 0 := by
      by_cases h : i=j <;> simp [CStarMatrix.one_apply,h]
    simp_rw [he]
    simp
  map_add' X Y := by
    ext x i
    simp [CStarMatrix.add_apply,Finset.sum_add_distrib]
  map_mul' X Y := by
    ext x i
    simp only [matrixAction_apply,CStarMatrix.mul_apply,map_sum,map_mul,sum_apply,
      mul_apply_eq_comp,map_sum]
    rw [Finset.sum_comm]
  commutes' c := by
    classical
    ext x i
    rw [matrixAction_apply]
    change ∑ j, σ ((algebraMap ℂ (CStarMatrix ι ι A) c) i j) (x j)=c • x i
    have he (j : ι) : σ ((algebraMap ℂ (CStarMatrix ι ι A) c) i j) (x j)=
        if i=j then c • x j else 0 := by
      by_cases h : i=j <;> simp [CStarMatrix.algebraMap_apply,h,Algebra.algebraMap_eq_smul_one]
    simp_rw [he]
    simp
  map_star' X := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro x y
    simp only [PiLp.inner_apply,matrixAction_apply,CStarMatrix.star_apply,map_star,
      ContinuousLinearMap.star_eq_adjoint,sum_inner,
      ContinuousLinearMap.adjoint_inner_left,inner_sum]
    rw [Finset.sum_comm]
lemma matrixRepresentation_norm_le (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (X : CStarMatrix ι ι A) :
    ‖matrixRepresentation σ X‖ ≤ ‖X‖ :=
  NonUnitalStarAlgHom.norm_apply_le (matrixRepresentation σ) X
def columnNorm (v : ι → A) : ℝ :=
  ‖(WithCStarModule.equiv A (ι → A)).symm (fun i => star (v i))‖
lemma columnNorm_sq (v : ι → A) :
    columnNorm v ^ 2 = ‖∑ i, star (v i)*v i‖ := by
  rw [columnNorm,WithCStarModule.pi_norm_sq]
  simp only [WithCStarModule.equiv_symm_pi_apply,WithCStarModule.inner_def,star_star]
lemma columnNorm_nonneg (v : ι → A) : 0 ≤ columnNorm v := norm_nonneg _
lemma columnNorm_le_one (v : ι → A) (hv : (∑ i,star (v i)*v i)≤1) :
    columnNorm v ≤ 1 := by
  have hp : 0 ≤ ∑ i,star (v i)*v i := Finset.sum_nonneg (fun i _ => star_mul_self_nonneg _)
  have hn : ‖∑ i,star (v i)*v i‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ hp).mpr hv
  rw [←columnNorm_sq] at hn
  nlinarith [columnNorm_nonneg v]
lemma columnNorm_matmul_le (X : CStarMatrix ι ι A) (v : ι → A) :
    columnNorm (fun i => ∑ j, X i j*v j) ≤ ‖X‖*columnNorm v := by
  let r := (WithCStarModule.equiv A (ι → A)).symm (fun i => star (v i))
  have heq : (WithCStarModule.equiv A (ι → A)).symm
      (fun i => star (∑ j, X i j*v j)) = CStarMatrix.toCLM (star X) r := by
    ext i
    simp [CStarMatrix.toCLM_apply_eq_sum,CStarMatrix.star_apply,r,star_sum,star_mul]
  dsimp only [columnNorm]
  rw [heq]
  calc ‖CStarMatrix.toCLM (star X) r‖ ≤ ‖CStarMatrix.toCLM (star X)‖*‖r‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖X‖*‖r‖ := by rw [←CStarMatrix.norm_def,norm_star]
end Kadison.CyclicColumns
end
end
end
end OAI
-- OperatorAmplification
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace
namespace Kadison.OperatorAmplification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type*) [Fintype ι] [DecidableEq ι]
abbrev SumSpace := PiLp 2 (fun _ : ι => H)
def single (i : ι) : H →L[ℂ] SumSpace (H:=H) ι :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : ι => H) i)
omit [CompleteSpace H] [Fintype ι] in
@[simp] lemma single_apply (i : ι) (x : H) (j : ι) :
    single ι i x j=if j=i then x else 0 := by
  simp [single]
def diagonal : (H →L[ℂ] H) →⋆ₐ[ℂ] (SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) where
  toFun T := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => T.comp (PiLp.proj 2 (fun _ : ι => H) i)))
  map_zero' := by ext x i; simp
  map_one' := by ext x i; simp
  map_add' _ _ := by ext x i; simp
  map_mul' _ _ := by ext x i; simp
  commutes' _ := by ext x i; simp [Algebra.algebraMap_eq_smul_one]
  map_star' T := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro x y
    simp [PiLp.inner_apply,
      ContinuousLinearMap.adjoint_inner_left]
omit [DecidableEq ι] in
@[simp] lemma diagonal_apply (T : H →L[ℂ] H) (x : SumSpace (H:=H) ι) (i : ι) :
    diagonal (H:=H) ι T x i=T (x i) := by simp [diagonal]
lemma diagonal_single (T : H →L[ℂ] H) (i : ι) (x : H) :
    diagonal (H:=H) ι T (single ι i x)=single ι i (T x) := by
  ext j
  by_cases h : j=i <;> simp [h]
omit [CompleteSpace H] in
lemma sum_single (x : SumSpace (H:=H) ι) : ∑ i, single ι i (x i)=x := by
  ext j
  simp
def entry (T : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) (i j : ι) : H →L[ℂ] H :=
  (PiLp.proj 2 (fun _ : ι => H) i).comp (T.comp (single ι j))
omit [CompleteSpace H] [Fintype ι] in
@[simp] lemma entry_apply (T : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)
    (i j : ι) (x : H) : entry ι T i j x=T (single ι j x) i := rfl
omit [CompleteSpace H] in
lemma apply_eq_sum_entries (T : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)
    (x : SumSpace (H:=H) ι) (i : ι) : T x i=∑ j, entry ι T i j (x j) := by
  conv_lhs => rw [←sum_single ι x]
  simp
omit [CompleteSpace H] in
lemma reconstruct (T : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) :
    CyclicColumns.matrixAction (entry ι T)=T := by
  ext x i
  simpa only [CyclicColumns.matrixAction_apply] using (apply_eq_sum_entries ι T x i).symm
lemma entry_commutes (T : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)
    (a : H →L[ℂ] H) (h : diagonal (H:=H) ι a*T=T*diagonal (H:=H) ι a) (i j : ι) :
    a*entry ι T i j=entry ι T i j*a := by
  ext x
  have he := congrArg (fun R : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι => R (single ι j x) i) h
  simpa only [mul_apply_eq_comp,diagonal_apply,diagonal_single,entry_apply] using he
lemma commutes_of_entries (T : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)
    (a : H →L[ℂ] H) (h : ∀ i j, a*entry ι T i j=entry ι T i j*a) :
    diagonal (H:=H) ι a*T=T*diagonal (H:=H) ι a := by
  ext x i
  change a (T x i)=T (diagonal (H:=H) ι a x) i
  rw [apply_eq_sum_entries ι T x,apply_eq_sum_entries ι T]
  simp only [map_sum,diagonal_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun R : H →L[ℂ] H => R (x j)) (h i j)
lemma diagonal_bicommutant (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : H →L[ℂ] H} (hT : T ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H)))) :
    diagonal (H:=H) ι T ∈ Set.centralizer (Set.centralizer ((S.map (diagonal (H:=H) ι)) : Set (SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι))) := by
  intro R hR
  apply (commutes_of_entries ι R T ?_).symm
  intro i j
  apply (hT _ ?_).symm
  intro a ha
  exact entry_commutes ι R a (hR (diagonal (H:=H) ι a) ⟨a,ha,rfl⟩) i j
theorem bicommutant_finite_approx (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : H →L[ℂ] H} (hT : T ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (x : SumSpace (H:=H) ι) (ε : ℝ) (hε : 0<ε) :
    ∃ a : H →L[ℂ] H, a∈S ∧ ‖diagonal (H:=H) ι a x-diagonal (H:=H) ι T x‖<ε := by
  have h := bicommutant_mem_cyclicSubspace (S.map (diagonal (H:=H) ι))
    (diagonal_bicommutant ι S hT) x
  change diagonal (H:=H) ι T x ∈ closure
    (orbitSubmodule (S.map (diagonal (H:=H) ι)) x : Set (SumSpace (H:=H) ι)) at h
  obtain ⟨y,⟨a,⟨b,hb,hba⟩,hay⟩,hy⟩ := Metric.mem_closure_iff.mp h ε hε
  subst a
  subst y
  refine ⟨b,hb,?_⟩
  rw [dist_eq_norm,norm_sub_rev] at hy
  exact hy
end Kadison.OperatorAmplification
end
end
end
end OAI
-- KaplanskySelfAdjoint
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace BigOperators
namespace Kadison.Kaplansky
open OperatorAmplification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance kaplanskySelfAdjointRealInnerProductSpace : InnerProductSpace ℝ H :=
  InnerProductSpace.rclikeToReal ℂ H
def selfAdjointOrbit (S : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) : Submodule ℝ H where
  carrier := {y | ∃ a : H →L[ℂ] H, a∈S ∧ IsSelfAdjoint a ∧ a x=y}
  zero_mem' := ⟨0,S.zero_mem,IsSelfAdjoint.zero _,rfl⟩
  add_mem' := by
    rintro y z ⟨a,ha,hsa,rfl⟩ ⟨b,hb,hsb,rfl⟩
    exact ⟨a+b,S.add_mem ha hb,hsa.add hsb,rfl⟩
  smul_mem' := by
    rintro c y ⟨a,ha,hsa,rfl⟩
    refine ⟨c • a,?_,(IsSelfAdjoint.all c).smul hsa,rfl⟩
    simpa only [Complex.coe_smul] using S.smul_mem ha (c:ℂ)
def symmetrize (a : H →L[ℂ] H) : H →L[ℂ] H := (1/2:ℝ) • (a+star a)
lemma symmetrize_selfAdjoint (a : H →L[ℂ] H) : IsSelfAdjoint (symmetrize a) := by
  simp [IsSelfAdjoint,symmetrize,star_smul,add_comm]
lemma symmetrize_eq {a : H →L[ℂ] H} (ha : IsSelfAdjoint a) : symmetrize a=a := by
  rw [symmetrize,ha.star_eq,←two_smul ℝ a,smul_smul]
  norm_num
lemma symmetrize_mem (S : StarSubalgebra ℂ (H →L[ℂ] H)) {a : H →L[ℂ] H} (ha : a∈S) :
    symmetrize a∈S := by
  have h := S.smul_mem (S.add_mem ha (S.star_mem' ha)) ((1/2:ℝ):ℂ)
  simpa only [symmetrize, Complex.coe_smul] using h
def pair (x y : H) : SumSpace (H:=H) (Fin 2) := WithLp.toLp 2 ![x,y]
omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
@[simp] lemma pair_zero (x y : H) : pair x y 0=x := rfl
omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
@[simp] lemma pair_one (x y : H) : pair x y 1=y := rfl
lemma crossed_pairing (a : H →L[ℂ] H) (x z : H) :
    inner ℝ (pair z x) (diagonal (H:=H) (Fin 2) a (pair x z))=
      2*inner ℝ z (symmetrize a x) := by
  change (inner ℂ (pair z x) (diagonal (H:=H) (Fin 2) a (pair x z))).re =
    2 * (inner ℂ z (symmetrize a x)).re
  simp only [PiLp.inner_apply,Fin.sum_univ_two,diagonal_apply,pair_zero,pair_one,
    symmetrize,smul_apply,add_apply]
  rw [←Complex.coe_smul,inner_smul_right,inner_add_right]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.add_re]
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  have hi := inner_re_symm (𝕜:=ℂ) (a z) x
  dsimp only [RCLike.re_eq_complex_re] at hi
  simpa only [smul_eq_mul] using (by linarith :
    (inner ℂ z (a x)).re + (inner ℂ x (a z)).re =
    2 * ((1/2:ℝ) * ((inner ℂ z (a x)).re + (inner ℂ (a z) x).re)))
lemma selfAdjoint_mem_orbit_closure (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : H →L[ℂ] H} (hT : T∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (hsT : IsSelfAdjoint T) (x : H) :
    T x∈(selfAdjointOrbit S x).topologicalClosure := by
  rw [←Submodule.orthogonal_orthogonal_eq_closure]
  intro z hz
  let X := pair x z
  let Z := pair z x
  have horbit : ∀ b : H →L[ℂ] H, b∈S →
      inner ℝ Z (diagonal (H:=H) (Fin 2) b X)=0 := by
    intro b hb
    rw [crossed_pairing]
    have he := hz (symmetrize b x)
      ⟨symmetrize b,symmetrize_mem S hb,symmetrize_selfAdjoint b,rfl⟩
    rw [real_inner_comm] at he
    rw [he,mul_zero]
  have hcl := bicommutant_mem_cyclicSubspace (S.map (diagonal (H:=H) (Fin 2)))
    (diagonal_bicommutant (Fin 2) S hT) X
  change diagonal (H:=H) (Fin 2) T X∈closure
    (orbitSubmodule (S.map (diagonal (H:=H) (Fin 2))) X : Set (SumSpace (H:=H) (Fin 2))) at hcl
  have hzT : inner ℝ Z (diagonal (H:=H) (Fin 2) T X)=0 := by
    apply (closure_minimal ?_ (isClosed_eq (continuous_const.inner continuous_id) continuous_const)) hcl
    rintro y ⟨a,⟨b,hb,rfl⟩,rfl⟩
    exact horbit b hb
  rw [crossed_pairing] at hzT
  have hs : symmetrize T=T := symmetrize_eq hsT
  rw [hs] at hzT
  linarith
variable (ι : Type*) [Fintype ι] [DecidableEq ι]
theorem selfAdjoint_finite_approx (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : H →L[ℂ] H} (hT : T∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (hsT : IsSelfAdjoint T) (x : SumSpace (H:=H) ι) (ε : ℝ) (hε : 0<ε) :
    ∃ a : H →L[ℂ] H, a∈S ∧ IsSelfAdjoint a ∧
      ‖diagonal (H:=H) ι a x-diagonal (H:=H) ι T x‖<ε := by
  have h := selfAdjoint_mem_orbit_closure (S.map (diagonal (H:=H) ι))
    (diagonal_bicommutant ι S hT) (hsT.map (diagonal (H:=H) ι)) x
  change diagonal (H:=H) ι T x∈closure
    (selfAdjointOrbit (S.map (diagonal (H:=H) ι)) x : Set (SumSpace (H:=H) ι)) at h
  obtain ⟨y,⟨a,⟨b,hb,hba⟩,hsa,hay⟩,hy⟩ := Metric.mem_closure_iff.mp h ε hε
  refine ⟨symmetrize b,symmetrize_mem S hb,symmetrize_selfAdjoint b,?_⟩
  change diagonal (H:=H) ι b=a at hba
  have he : diagonal (H:=H) ι (symmetrize b)=a := by
    have : diagonal (H:=H) ι (symmetrize b)=symmetrize (diagonal (H:=H) ι b) := by
      have hs : diagonal (H:=H) ι (star b)=star (diagonal (H:=H) ι b) := map_star _ _
      rw [symmetrize,symmetrize,←hs]
      ext v i
      simp only [diagonal_apply,smul_apply,add_apply,PiLp.smul_apply,PiLp.add_apply]
    rw [this,hba,symmetrize_eq hsa]
  rw [he,hay]
  rwa [dist_eq_norm,norm_sub_rev] at hy
end Kadison.Kaplansky
end
end
end
end OAI
-- KaplanskyDensity
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace
namespace Kadison.Kaplansky
open OperatorAmplification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in
lemma contraction_apply {a : H →L[ℂ] H} (ha : ‖a‖≤1) (x : H) : ‖a x‖≤‖x‖ := by
  calc
    ‖a x‖≤‖a‖*‖x‖ := a.le_opNorm x
    _≤1*‖x‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg x)
    _=‖x‖ := one_mul _
lemma clip_difference_apply {a b : H →L[ℂ] H} (ha : IsSelfAdjoint a)
    (hb : IsSelfAdjoint b) (x : H) :
    ‖clip a x-clip b x‖≤2*‖(a-b) (kernel b x)‖+‖(a-b) (b (kernel b x))‖ := by
  rw [←sub_apply,clip_difference ha hb]
  simp only [sub_apply,smul_apply,mul_apply_eq_comp]
  calc
    ‖(2:ℝ) • (kernel a ((a-b) (kernel b x)))-clip a ((a-b) (b (kernel b x)))‖
      ≤‖(2:ℝ) • (kernel a ((a-b) (kernel b x)))‖+
        ‖clip a ((a-b) (b (kernel b x)))‖ := norm_sub_le _ _
    _≤2*‖(a-b) (kernel b x)‖+‖(a-b) (b (kernel b x))‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (contraction_apply (kernel_norm_le a) _) (by norm_num))
        (contraction_apply (clip_norm_le a) _)
lemma cfc_bicommutant (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : H →L[ℂ] H} (hT : T∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (f : ℝ → ℝ) : cfc f T∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) := by
  intro c hc
  exact ((show Commute c T from hT c hc).symm.cfc_real f).symm.eq
variable (ι : Type*) [Fintype ι] [DecidableEq ι]
theorem selfAdjoint_contraction_finite_approx
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (hS : IsClosed (S : Set (H →L[ℂ] H)))
    {T : H →L[ℂ] H} (hT : T∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (hsT : IsSelfAdjoint T) (hnT : ‖T‖≤1) (x : ι → H) (ε : ℝ) (hε : 0<ε) :
    ∃ a : H →L[ℂ] H, a∈S ∧ IsSelfAdjoint a ∧ ‖a‖≤1 ∧ ∀ i, ‖a (x i)-T (x i)‖<ε := by
  let : IsClosed (S : Set (H →L[ℂ] H)) := hS
  let b := lift T
  have hb : b∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) :=
    cfc_bicommutant S hT rationalLift
  have hsb : IsSelfAdjoint b := lift_selfAdjoint T
  have hcb : clip b=T := clip_lift hsT hnT
  let v : SumSpace (H:=H) (ι⊕ι) := WithLp.toLp 2
    (Sum.elim (fun i => kernel b (x i)) (fun i => b (kernel b (x i))))
  obtain ⟨a,ha,hsa,he⟩ := selfAdjoint_finite_approx (ι⊕ι) S hb hsb v (ε/3) (by positivity)
  refine ⟨clip a,?_,clip_selfAdjoint a,clip_norm_le a,?_⟩
  · exact cfc_mem (𝕜:=ℝ) (𝕜':=ℂ) (s:=S) rationalClip ha
  · intro i
    have h₁ : ‖(a-b) (kernel b (x i))‖<ε/3 := by
      have h := (PiLp.norm_apply_le (p:=2)
        (diagonal (H:=H) (ι⊕ι) a v-diagonal (H:=H) (ι⊕ι) b v) (Sum.inl i)).trans_lt he
      simpa only [PiLp.sub_apply,diagonal_apply,v,WithLp.ofLp_toLp,
        Sum.elim_inl,sub_apply] using h
    have h₂ : ‖(a-b) (b (kernel b (x i)))‖<ε/3 := by
      have h := (PiLp.norm_apply_le (p:=2)
        (diagonal (H:=H) (ι⊕ι) a v-diagonal (H:=H) (ι⊕ι) b v) (Sum.inr i)).trans_lt he
      simpa only [PiLp.sub_apply,diagonal_apply,v,WithLp.ofLp_toLp,
        Sum.elim_inr,sub_apply] using h
    rw [←hcb]
    exact (clip_difference_apply hsa hsb (x i)).trans_lt (by linarith)
end Kadison.Kaplansky
end
end
end
end OAI
-- KaplanskyRange
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace CStarAlgebra ComplexStarModule
namespace Kadison.Kaplansky
open OperatorAmplification ComplexStarModule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type*) [Fintype ι] [DecidableEq ι]
theorem selfAdjoint_contraction_finite_approx_of_clip
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (hclip : ∀ a∈S, IsSelfAdjoint a → clip a∈S)
    {T : H →L[ℂ] H} (hT : T∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (hsT : IsSelfAdjoint T) (hnT : ‖T‖≤1) (x : ι → H) (ε : ℝ) (hε : 0<ε) :
    ∃ a : H →L[ℂ] H, a∈S ∧ IsSelfAdjoint a ∧ ‖a‖≤1 ∧ ∀ i, ‖a (x i)-T (x i)‖<ε := by
  let b := lift T
  have hb : b∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) :=
    cfc_bicommutant S hT rationalLift
  have hsb : IsSelfAdjoint b := lift_selfAdjoint T
  have hcb : clip b=T := clip_lift hsT hnT
  let v : SumSpace (H:=H) (ι⊕ι) := WithLp.toLp 2
    (Sum.elim (fun i => kernel b (x i)) (fun i => b (kernel b (x i))))
  obtain ⟨a,ha,hsa,he⟩ := selfAdjoint_finite_approx (ι⊕ι) S hb hsb v (ε/3) (by positivity)
  refine ⟨clip a,?_,clip_selfAdjoint a,clip_norm_le a,?_⟩
  · exact hclip a ha hsa
  · intro i
    have h₁ : ‖(a-b) (kernel b (x i))‖<ε/3 := by
      have h := (PiLp.norm_apply_le (p:=2)
        (diagonal (H:=H) (ι⊕ι) a v-diagonal (H:=H) (ι⊕ι) b v) (Sum.inl i)).trans_lt he
      simpa only [PiLp.sub_apply,diagonal_apply,v,WithLp.ofLp_toLp,
        Sum.elim_inl,sub_apply] using h
    have h₂ : ‖(a-b) (b (kernel b (x i)))‖<ε/3 := by
      have h := (PiLp.norm_apply_le (p:=2)
        (diagonal (H:=H) (ι⊕ι) a v-diagonal (H:=H) (ι⊕ι) b v) (Sum.inr i)).trans_lt he
      simpa only [PiLp.sub_apply,diagonal_apply,v,WithLp.ofLp_toLp,
        Sum.elim_inr,sub_apply] using h
    rw [←hcb]
    exact (clip_difference_apply hsa hsb (x i)).trans_lt (by linarith)
variable {A : Type*} [CStarAlgebra A]
variable (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
lemma clip_mem_range {b : H →L[ℂ] H} (hb : IsSelfAdjoint b)
    (hr : b∈φ.range) : clip b∈φ.range := by
  obtain ⟨a,ha⟩ := hr
  change φ a=b at ha
  let a₀ : A := ℜ a
  have ha₀ : IsSelfAdjoint a₀ := (ℜ a).property
  have he : φ a₀=b := by rw [show a₀=(ℜ a:A) from rfl,map_realPart,ha,hb.coe_realPart]
  refine ⟨clip a₀,?_⟩
  change φ (clip a₀)=clip b
  rw [clip,φ.map_cfc rationalClip a₀ continuous_rationalClip.continuousOn
    (by fun_prop) ha₀ (ha₀.map φ),he]
  rfl
theorem range_selfAdjoint_contraction_finite_approx
    {T : H →L[ℂ] H} (hT : T∈Set.centralizer (Set.centralizer (φ.range : Set (H →L[ℂ] H))))
    (hsT : IsSelfAdjoint T) (hnT : ‖T‖≤1) (x : ι → H) (ε : ℝ) (hε : 0<ε) :
    ∃ a : A, IsSelfAdjoint a ∧ ‖a‖≤1 ∧ ∀ i, ‖φ a (x i)-T (x i)‖<ε := by
  obtain ⟨b,hb,hsb,hnb,he⟩ := selfAdjoint_contraction_finite_approx_of_clip ι φ.range
    (fun _ hr hs => clip_mem_range φ hs hr) hT hsT hnT x ε hε
  obtain ⟨a,hsa,hna,ha⟩ := CStarRangeLifts.selfAdjoint_contraction φ hsb hnb hb
  exact ⟨a,hsa,hna,by simpa only [ha] using he⟩
end Kadison.Kaplansky
end
end
end
end OAI
-- TracialDevelopment
namespace OAI
noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
namespace Kadison
namespace TracialGNS
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A, τ (a * b) = τ (b * a))
include hτ in
lemma norm_star_preGNS (a : A) : ‖τ.toPreGNS (star a)‖ = ‖τ.toPreGNS a‖ := by
  simp only [PositiveLinearMap.preGNS_norm_def, PositiveLinearMap.ofPreGNS_toPreGNS,
    star_star]
  rw [hτ]
noncomputable def rightMulPre (a : A) : τ.PreGNS →L[ℂ] τ.PreGNS :=
  (τ.toPreGNS.toLinearMap ∘ₗ LinearMap.mulRight ℂ a ∘ₗ τ.ofPreGNS.toLinearMap).mkContinuous
    ‖a‖ (fun x => by
      change ‖τ.toPreGNS (τ.ofPreGNS x * a)‖ ≤ ‖a‖ * ‖x‖
      calc
        _ = ‖τ.toPreGNS (star (τ.ofPreGNS x * a))‖ :=
          (norm_star_preGNS τ hτ _).symm
        _ = ‖τ.leftMulMapPreGNS (star a) (τ.toPreGNS (star (τ.ofPreGNS x)))‖ := by
          simp only [star_mul, PositiveLinearMap.leftMulMapPreGNS_apply,
            PositiveLinearMap.ofPreGNS_toPreGNS]
        _ ≤ ‖star a‖ * ‖τ.toPreGNS (star (τ.ofPreGNS x))‖ := by
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right
              (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _) (norm_nonneg _))
        _ = ‖a‖ * ‖x‖ := by
          rw [norm_star, norm_star_preGNS τ hτ, PositiveLinearMap.toPreGNS_ofPreGNS])
@[simp] lemma rightMulPre_apply (a : A) (x : τ.PreGNS) :
    rightMulPre τ hτ a x = τ.toPreGNS (τ.ofPreGNS x * a) := rfl
lemma norm_rightMulPre_le (a : A) : ‖rightMulPre τ hτ a‖ ≤ ‖a‖ := by
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
noncomputable def rightMul (a : A) : τ.GNS →L[ℂ] τ.GNS :=
  (rightMulPre τ hτ a).completion
@[simp] lemma rightMul_coe (a : A) (x : τ.PreGNS) :
    rightMul τ hτ a (x : τ.GNS) = (τ.toPreGNS (τ.ofPreGNS x * a) : τ.GNS) := by
  simp [rightMul]
lemma rightMul_mul (a b : A) :
    rightMul τ hτ (a * b) = rightMul τ hτ b * rightMul τ hτ a := by
  ext x
  induction x using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih x => simp [mul_apply_eq_comp, mul_assoc]
lemma rightMul_one : rightMul τ hτ 1 = 1 := by
  ext x
  induction x using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih x => simp
lemma left_right_commute (a b : A) :
    τ.gnsStarAlgHom a * rightMul τ hτ b = rightMul τ hτ b * τ.gnsStarAlgHom a := by
  ext x
  induction x using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih x => simp [mul_apply_eq_comp, PositiveLinearMap.gnsStarAlgHom,
      PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe, mul_assoc]
lemma rightMul_star (a : A) : rightMul τ hτ (star a) = (rightMul τ hτ a).adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  induction x, y using Completion.induction_on₂ with
  | hp => apply isClosed_eq <;> fun_prop
  | ih x y =>
    simp only [rightMul_coe, Completion.inner_coe, PositiveLinearMap.preGNS_inner_def,
      PositiveLinearMap.ofPreGNS_toPreGNS, star_mul, star_star]
    rw [mul_assoc, hτ, mul_assoc]
noncomputable def vacuum : τ.GNS := (τ.toPreGNS 1 : τ.GNS)
lemma left_vacuum (a : A) : τ.gnsStarAlgHom a (vacuum τ) = (τ.toPreGNS a : τ.GNS) := by
  simp [vacuum, PositiveLinearMap.gnsStarAlgHom]
lemma right_vacuum (a : A) : rightMul τ hτ a (vacuum τ) = (τ.toPreGNS a : τ.GNS) := by
  simp [vacuum]
lemma vacuum_norm_sq : ‖vacuum τ‖ ^ 2 = (τ 1).re := by
  simp only [vacuum, Completion.norm_coe, PositiveLinearMap.preGNS_norm_def,
    PositiveLinearMap.ofPreGNS_toPreGNS, star_one, one_mul]
  exact Real.sq_sqrt (τ.map_nonneg (show (0 : A) ≤ 1 from zero_le_one)).1
lemma vacuum_norm (h1 : τ 1 = 1) : ‖vacuum τ‖ = 1 := by
  have h := vacuum_norm_sq τ
  rw [h1] at h
  have := norm_nonneg (vacuum τ)
  change ‖vacuum τ‖ ^ 2 = 1 at h
  nlinarith
lemma dense_cyclic_orbit : DenseRange (fun a : A => τ.gnsStarAlgHom a (vacuum τ)) := by
  have hd := Completion.denseRange_coe (α := τ.PreGNS)
  have he : (fun a : A => τ.gnsStarAlgHom a (vacuum τ)) =
      (fun x : τ.PreGNS => (x : τ.GNS)) ∘ τ.toPreGNS := by
    funext a
    exact left_vacuum τ a
  rw [he]
  exact hd.comp τ.toPreGNS.surjective.denseRange (Completion.continuous_coe _)
noncomputable def rightStarAlgHom : Aᵐᵒᵖ →⋆ₐ[ℂ] (τ.GNS →L[ℂ] τ.GNS) where
  toFun a := rightMul τ hτ a.unop
  map_one' := rightMul_one τ hτ
  map_zero' := by
    ext x
    induction x using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x => simp [Completion.coe_zero]
  map_add' a b := by
    ext x
    induction x using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x => simp [mul_add, Completion.coe_add]
  map_mul' a b := rightMul_mul τ hτ b.unop a.unop
  commutes' c := by
    ext x
    induction x using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x => simp [Algebra.algebraMap_eq_smul_one, Completion.coe_smul]
  map_star' a := rightMul_star τ hτ a.unop
lemma rightMul_opNorm_le (a : A) : ‖rightMul τ hτ a‖ ≤ ‖a‖ := by
  exact NonUnitalStarAlgHom.norm_apply_le (rightStarAlgHom τ hτ) (MulOpposite.op a)
lemma coe_preGNS_eq_zero_iff
    (hfaith : ∀ a : A, τ (star a * a) = 0 → a = 0) (a : A) :
    (τ.toPreGNS a : τ.GNS) = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply hfaith a
    have hn : ‖τ.toPreGNS a‖ = 0 := by
      rw [← Completion.norm_coe, h, norm_zero]
    have := τ.preGNS_norm_sq (τ.toPreGNS a)
    simpa [hn] using this.symm
  · rintro rfl
    simp [Completion.coe_zero]
lemma left_faithful (hfaith : ∀ a : A, τ (star a * a) = 0 → a = 0) :
    Function.Injective τ.gnsStarAlgHom := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  apply (coe_preGNS_eq_zero_iff τ hfaith a).mp
  rw [← left_vacuum τ a, ha, zero_apply]
lemma right_faithful (hfaith : ∀ a : A, τ (star a * a) = 0 → a = 0) :
    Function.Injective (rightStarAlgHom τ hτ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  apply MulOpposite.unop_injective
  apply (coe_preGNS_eq_zero_iff τ hfaith a.unop).mp
  rw [← right_vacuum τ hτ a.unop]
  change (rightStarAlgHom τ hτ a) (vacuum τ) = 0
  rw [ha, zero_apply]
lemma norm_left_eq (hfaith : ∀ a : A, τ (star a * a) = 0 → a = 0) (a : A) :
    ‖τ.gnsStarAlgHom a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map _ (left_faithful τ hfaith) a
lemma norm_right_eq (hfaith : ∀ a : A, τ (star a * a) = 0 → a = 0) (a : A) :
    ‖rightMul τ hτ a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map _ (right_faithful τ hτ hfaith) (MulOpposite.op a)
lemma coe_norm_sq (a : A) : ‖(τ.toPreGNS a : τ.GNS)‖ ^ 2 = (τ (star a * a)).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), Completion.inner_coe]
  rfl
lemma projection_norm_sq {p : A} (hp : IsStarProjection p) :
    ‖(τ.toPreGNS p : τ.GNS)‖ ^ 2 = (τ p).re := by
  rw [coe_norm_sq, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
lemma norm_right_partial_isometry {v r : A} (hv : star v * v = r)
    {ξ : τ.GNS} (hξ : rightMul τ hτ r ξ = ξ) :
    ‖rightMul τ hτ (star v) ξ‖ = ‖ξ‖ := by
  have hcomp : (rightMul τ hτ (star v)).adjoint.comp (rightMul τ hτ (star v)) =
      rightMul τ hτ r := by
    change (rightMul τ hτ (star v)).adjoint * rightMul τ hτ (star v) = _
    rw [← rightMul_star, star_star, ← rightMul_mul, hv]
  have hs := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left
    (rightMul τ hτ (star v)) ξ
  rw [hcomp, hξ, ← norm_sq_eq_re_inner (𝕜 := ℂ)] at hs
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
@[simp] lemma left_coe (a b : A) :
    τ.gnsStarAlgHom a (τ.toPreGNS b : τ.GNS) = (τ.toPreGNS (a * b) : τ.GNS) := by
  simp [PositiveLinearMap.gnsStarAlgHom]
lemma mem_closure_corner_orbit {e r : A} (her : e * r = r)
    {ξ : τ.GNS} (heξ : τ.gnsStarAlgHom e ξ = ξ)
    (hrξ : rightMul τ hτ r ξ = ξ) :
    ξ ∈ closure (Set.range (fun a : A =>
      τ.gnsStarAlgHom (e * a * e) (τ.toPreGNS r : τ.GNS))) := by
  let F : τ.GNS →L[ℂ] τ.GNS := (τ.gnsStarAlgHom e).comp (rightMul τ hτ r)
  have hF : F ξ = ξ := by
    change τ.gnsStarAlgHom e (rightMul τ hτ r ξ) = ξ
    rw [hrξ, heξ]
  rw [← hF]
  apply map_mem_closure F.continuous (dense_cyclic_orbit τ ξ)
  rintro x ⟨a, rfl⟩
  refine ⟨a, ?_⟩
  change τ.gnsStarAlgHom (e * a * e) (τ.toPreGNS r : τ.GNS) =
    τ.gnsStarAlgHom e (rightMul τ hτ r (τ.gnsStarAlgHom a (vacuum τ)))
  simp only [left_vacuum, rightMul_coe, PositiveLinearMap.ofPreGNS_toPreGNS,
    left_coe, mul_assoc, her]
end TracialGNS
end Kadison
end
end OAI
-- TracialConjugation
namespace OAI
noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
namespace Kadison.TracialGNS
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A, τ (a * b) = τ (b * a))
lemma rightMul_mem_unitary (u : unitary A) :
    rightMul τ hτ (u : A) ∈ unitary (τ.GNS →L[ℂ] τ.GNS) := by
  rw [Unitary.mem_iff]
  constructor
  · change (rightMul τ hτ (u : A)).adjoint * rightMul τ hτ (u : A) = 1
    rw [← rightMul_star, ← rightMul_mul, Unitary.mul_star_self_of_mem u.property, rightMul_one]
  · change rightMul τ hτ (u : A) * (rightMul τ hτ (u : A)).adjoint = 1
    rw [← rightMul_star, ← rightMul_mul, Unitary.coe_star_mul_self, rightMul_one]
noncomputable def conjugation (u : unitary A) : τ.GNS →ₗᵢ[ℂ] τ.GNS where
  toLinearMap := ((τ.gnsStarAlgHom (u : A)).comp
    (rightMul τ hτ (star u : A))).toLinearMap
  norm_map' x := by
    change ‖τ.gnsStarAlgHom (u : A) (rightMul τ hτ (star u : A) x)‖ = ‖x‖
    rw [ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.map_mem _ u.property)]
    exact ContinuousLinearMap.norm_map_of_mem_unitary
      (rightMul_mem_unitary τ hτ (star u)) x
@[simp] lemma conjugation_coe (u : unitary A) (a : A) :
    conjugation τ hτ u (τ.toPreGNS a : τ.GNS) =
      (τ.toPreGNS ((u : A) * a * (star u : A)) : τ.GNS) := by
  change τ.gnsStarAlgHom (u : A) (rightMul τ hτ (star u : A)
    (τ.toPreGNS a : τ.GNS)) = _
  rw [rightMul_coe, PositiveLinearMap.ofPreGNS_toPreGNS, left_coe, mul_assoc]
@[simp] lemma conjugation_vacuum (u : unitary A) :
    conjugation τ hτ u (vacuum τ) = vacuum τ := by
  rw [vacuum, conjugation_coe, mul_one, Unitary.mul_star_self_of_mem u.property]
noncomputable def algebraVector : A →ₗ[ℂ] τ.GNS :=
  (Completion.toComplL : τ.PreGNS →L[ℂ] τ.GNS).toLinearMap.comp τ.toPreGNS.toLinearMap
@[simp] lemma algebraVector_apply (a : A) : algebraVector τ a = (τ.toPreGNS a : τ.GNS) := rfl
lemma inner_algebraVector (a b : A) :
    inner ℂ (algebraVector τ a) (algebraVector τ b) = τ (star a * b) := by
  simp only [algebraVector_apply, Completion.inner_coe, PositiveLinearMap.preGNS_inner_def,
    PositiveLinearMap.ofPreGNS_toPreGNS]
lemma inner_vacuum_algebraVector (a : A) :
    inner ℂ (vacuum τ) (algebraVector τ a) = τ a := by
  change inner ℂ (algebraVector τ 1) (algebraVector τ a) = _
  rw [inner_algebraVector, star_one, one_mul]
lemma algebraVector_dense : DenseRange (algebraVector τ) := by
  have h := dense_cyclic_orbit τ
  change DenseRange (fun a => (τ.toPreGNS a : τ.GNS))
  simpa only [left_vacuum] using h
end Kadison.TracialGNS
end
end OAI
-- TracialCommutation
namespace OAI
noncomputable section
section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
namespace Kadison.TracialGNS
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A, τ (a * b) = τ (b * a))
noncomputable def starPre : τ.PreGNS →L⋆[ℂ] τ.PreGNS :=
  (τ.toPreGNS.toLinearMap.comp
    ((starLinearEquiv ℂ : A ≃ₗ⋆[ℂ] A).toLinearMap.comp τ.ofPreGNS.toLinearMap)).mkContinuous
    1 (fun x => by
      change ‖τ.toPreGNS (star (τ.ofPreGNS x))‖ ≤ 1 * ‖x‖
      rw [norm_star_preGNS τ hτ, PositiveLinearMap.toPreGNS_ofPreGNS, one_mul])
@[simp] lemma starPre_apply (x : τ.PreGNS) :
    starPre τ hτ x = τ.toPreGNS (star (τ.ofPreGNS x)) := rfl
noncomputable def starMap : τ.GNS →L⋆[ℂ] τ.GNS := (starPre τ hτ).completion
@[simp] lemma starMap_algebra (a : A) :
    starMap τ hτ (algebraVector τ a) = algebraVector τ (star a) := by
  simp only [algebraVector_apply, starMap, ContinuousLinearMap.completion_apply_coe,
    starPre_apply, PositiveLinearMap.ofPreGNS_toPreGNS]
lemma starMap_norm (x : τ.GNS) : ‖starMap τ hτ x‖ = ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih a =>
    change ‖starMap τ hτ (algebraVector τ (τ.ofPreGNS a))‖ = ‖(a : τ.GNS)‖
    rw [starMap_algebra]
    simp only [algebraVector_apply, Completion.norm_coe, norm_star_preGNS τ hτ,
      PositiveLinearMap.toPreGNS_ofPreGNS]
lemma starMap_involutive : Function.Involutive (starMap τ hτ) := by
  intro x
  induction x using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih a =>
    change starMap τ hτ (starMap τ hτ (algebraVector τ (τ.ofPreGNS a))) = _
    rw [starMap_algebra, starMap_algebra, star_star]
    rfl
lemma starMap_inner (x y : τ.GNS) :
    inner ℂ (starMap τ hτ x) (starMap τ hτ y) = inner ℂ y x := by
  induction x, y using Completion.induction_on₂ with
  | hp => apply isClosed_eq <;> fun_prop
  | ih a b =>
    change inner ℂ (starMap τ hτ (algebraVector τ (τ.ofPreGNS a)))
      (starMap τ hτ (algebraVector τ (τ.ofPreGNS b))) = _
    rw [starMap_algebra, starMap_algebra, inner_algebraVector, star_star, hτ]
    simp only [Completion.inner_coe, PositiveLinearMap.preGNS_inner_def]
@[simp] lemma starMap_vacuum : starMap τ hτ (vacuum τ) = vacuum τ := by
  change starMap τ hτ (algebraVector τ 1) = _
  rw [starMap_algebra, star_one]
  rfl
@[simp] lemma starMap_starMap (x : τ.GNS) : starMap τ hτ (starMap τ hτ x)=x :=
  starMap_involutive τ hτ x
noncomputable def operatorConjugate (T : τ.GNS →L[ℂ] τ.GNS) : τ.GNS →L[ℂ] τ.GNS :=
  (starMap τ hτ).comp (T.comp (starMap τ hτ))
@[simp] lemma operatorConjugate_apply (T : τ.GNS →L[ℂ] τ.GNS) (x : τ.GNS) :
    operatorConjugate τ hτ T x=starMap τ hτ (T (starMap τ hτ x)) := rfl
lemma operatorConjugate_involutive : Function.Involutive (operatorConjugate τ hτ) := by
  intro T
  ext x
  simp only [operatorConjugate_apply,starMap_starMap]
lemma commutant_star {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.range τ.gnsStarAlgHom)) :
    star T∈Set.centralizer (Set.range τ.gnsStarAlgHom) := by
  rintro _ ⟨a,rfl⟩
  have h := congrArg star (hT _ ⟨star a,rfl⟩)
  simpa only [star_mul,map_star,star_star] using h.symm
lemma starMap_commutant_vacuum {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.range τ.gnsStarAlgHom)) :
    starMap τ hτ (T (vacuum τ))=star T (vacuum τ) := by
  apply (algebraVector_dense τ).eq_of_inner_right ℂ
  intro a
  have hc : τ.gnsStarAlgHom a (T (vacuum τ))=T (algebraVector τ a) := by
    have he := congrArg (fun V : τ.GNS →L[ℂ] τ.GNS => V (vacuum τ)) (hT _ ⟨a,rfl⟩)
    simpa only [mul_apply_eq_comp,left_vacuum,algebraVector_apply] using he
  calc
    _ = inner ℂ (T (vacuum τ)) (starMap τ hτ (algebraVector τ a)) := by
      simpa only [starMap_starMap] using
        (starMap_inner τ hτ (starMap τ hτ (algebraVector τ a)) (T (vacuum τ)))
    _ = inner ℂ (T (vacuum τ)) (τ.gnsStarAlgHom (star a) (vacuum τ)) := by
      rw [starMap_algebra,left_vacuum]; rfl
    _ = inner ℂ (τ.gnsStarAlgHom a (T (vacuum τ))) (vacuum τ) := by
      rw [map_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    _ = inner ℂ (T (algebraVector τ a)) (vacuum τ) := by rw [hc]
    _ = inner ℂ (algebraVector τ a) (star T (vacuum τ)) := by
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
lemma operatorConjugate_commutant_orbit {T R : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.range τ.gnsStarAlgHom))
    (hR : R∈Set.centralizer (Set.range τ.gnsStarAlgHom)) :
    operatorConjugate τ hτ T (R (vacuum τ))=R (star T (vacuum τ)) := by
  rw [operatorConjugate_apply,starMap_commutant_vacuum τ hτ hR]
  change starMap τ hτ ((T*star R) (vacuum τ))=_
  rw [starMap_commutant_vacuum τ hτ (Set.mul_mem_centralizer hT (commutant_star τ hR)),star_mul,star_star]
  rfl
lemma rightMul_mem_commutant (a : A) :
    rightMul τ hτ a∈Set.centralizer (Set.range τ.gnsStarAlgHom) := by
  rintro _ ⟨b,rfl⟩
  exact left_right_commute τ hτ b a
theorem operatorConjugate_commutant_mem_bicommutant {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.range τ.gnsStarAlgHom)) :
    operatorConjugate τ hτ T∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom)) := by
  intro R hR
  apply ContinuousLinearMap.ext
  have he : ∀ a : A, (R*operatorConjugate τ hτ T) (algebraVector τ a)=
      (operatorConjugate τ hτ T*R) (algebraVector τ a) := by
    intro a
    rw [←show rightMul τ hτ a (vacuum τ)=algebraVector τ a from right_vacuum τ hτ a]
    have ha := rightMul_mem_commutant τ hτ a
    change R (operatorConjugate τ hτ T (rightMul τ hτ a (vacuum τ)))=
      operatorConjugate τ hτ T ((R*rightMul τ hτ a) (vacuum τ))
    rw [operatorConjugate_commutant_orbit τ hτ hT ha,
      operatorConjugate_commutant_orbit τ hτ hT (Set.mul_mem_centralizer hR ha)]
    rfl
  exact fun x => congrFun ((algebraVector_dense τ).equalizer
    (R*operatorConjugate τ hτ T).continuous (operatorConjugate τ hτ T*R).continuous (funext he)) x
end Kadison.TracialGNS
end
end
end OAI
-- TracialRightClosure
namespace OAI
noncomputable section
section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
noncomputable section
namespace Kadison.TracialGNS
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A, τ (a*b)=τ (b*a))
lemma operatorConjugate_mul (T R : τ.GNS →L[ℂ] τ.GNS) :
    operatorConjugate τ hτ (T*R)=operatorConjugate τ hτ T*operatorConjugate τ hτ R := by
  ext x
  simp only [operatorConjugate_apply,mul_apply_eq_comp,starMap_starMap]
lemma operatorConjugate_norm_le (T : τ.GNS →L[ℂ] τ.GNS) :
    ‖operatorConjugate τ hτ T‖≤‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  simp only [operatorConjugate_apply,starMap_norm]
  exact (T.le_opNorm _).trans_eq (by rw [starMap_norm])
lemma operatorConjugate_norm (T : τ.GNS →L[ℂ] τ.GNS) :
    ‖operatorConjugate τ hτ T‖=‖T‖ := by
  apply le_antisymm (operatorConjugate_norm_le τ hτ T)
  have h := operatorConjugate_norm_le τ hτ (operatorConjugate τ hτ T)
  rw [operatorConjugate_involutive τ hτ T] at h
  exact h
lemma operatorConjugate_left (a : A) :
    operatorConjugate τ hτ (τ.gnsStarAlgHom a)=rightMul τ hτ (star a) := by
  apply ContinuousLinearMap.ext
  have he : ∀ b : A, operatorConjugate τ hτ (τ.gnsStarAlgHom a) (algebraVector τ b)=
      rightMul τ hτ (star a) (algebraVector τ b) := by
    intro b
    rw [operatorConjugate_apply,starMap_algebra]
    change starMap τ hτ (τ.gnsStarAlgHom a (τ.toPreGNS (star b) : τ.GNS))=_
    rw [left_coe]
    change starMap τ hτ (algebraVector τ (a*star b))=rightMul τ hτ (star a) (τ.toPreGNS b : τ.GNS)
    rw [starMap_algebra,rightMul_coe]
    simp only [star_mul,star_star,PositiveLinearMap.ofPreGNS_toPreGNS,algebraVector_apply]
  exact fun x => congrFun ((algebraVector_dense τ).equalizer
    (operatorConjugate τ hτ (τ.gnsStarAlgHom a)).continuous
    (rightMul τ hτ (star a)).continuous (funext he)) x
lemma operatorConjugate_right (a : A) :
    operatorConjugate τ hτ (rightMul τ hτ a)=τ.gnsStarAlgHom (star a) := by
  have h := congrArg (operatorConjugate τ hτ) (operatorConjugate_left τ hτ (star a))
  simpa only [operatorConjugate_involutive τ hτ _,star_star] using h.symm
lemma bicommutant_star {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom))) :
    star T∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom)) := by
  intro R hR
  have h := congrArg star (hT _ (commutant_star τ hR))
  simpa only [star_mul,star_star] using h.symm
lemma operatorConjugate_bicommutant_mem_commutant {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom))) :
    operatorConjugate τ hτ T∈Set.centralizer (Set.range τ.gnsStarAlgHom) := by
  rintro _ ⟨a,rfl⟩
  have h := congrArg (operatorConjugate τ hτ)
    (hT _ (rightMul_mem_commutant τ hτ (star a)))
  simpa only [operatorConjugate_mul,operatorConjugate_right,star_star] using h
def rightOperator (T : τ.GNS →L[ℂ] τ.GNS) : τ.GNS →L[ℂ] τ.GNS :=
  operatorConjugate τ hτ (star T)
lemma rightOperator_original (a : A) :
    rightOperator τ hτ (τ.gnsStarAlgHom a)=rightMul τ hτ a := by
  rw [rightOperator,←map_star,operatorConjugate_left,star_star]
lemma rightOperator_norm (T : τ.GNS →L[ℂ] τ.GNS) : ‖rightOperator τ hτ T‖=‖T‖ := by
  rw [rightOperator,operatorConjugate_norm]
  exact ContinuousLinearMap.adjoint.norm_map T
lemma rightOperator_mul (T R : τ.GNS →L[ℂ] τ.GNS) :
    rightOperator τ hτ (T*R)=rightOperator τ hτ R*rightOperator τ hτ T := by
  rw [rightOperator,star_mul,operatorConjugate_mul]
  rfl
theorem commutation {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.range τ.gnsStarAlgHom)) :
    ∃ b : τ.GNS →L[ℂ] τ.GNS,
      b∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom)) ∧
      T=rightOperator τ hτ b ∧ ‖b‖=‖T‖ := by
  refine ⟨star (operatorConjugate τ hτ T),
    bicommutant_star τ (operatorConjugate_commutant_mem_bicommutant τ hτ hT),?_,?_⟩
  · simp only [rightOperator,star_star]
    exact (operatorConjugate_involutive τ hτ T).symm
  · change ‖ContinuousLinearMap.adjoint (operatorConjugate τ hτ T)‖=‖T‖
    rw [ContinuousLinearMap.adjoint.norm_map,operatorConjugate_norm]
lemma starMap_bicommutant_vacuum {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom))) :
    starMap τ hτ (T (vacuum τ))=star T (vacuum τ) := by
  apply (algebraVector_dense τ).eq_of_inner_right ℂ
  intro a
  have hc : rightMul τ hτ a (T (vacuum τ))=T (algebraVector τ a) := by
    have he := congrArg (fun V : τ.GNS →L[ℂ] τ.GNS => V (vacuum τ))
      (hT _ (rightMul_mem_commutant τ hτ a))
    simpa only [mul_apply_eq_comp,right_vacuum,algebraVector_apply] using he
  calc
    _ = inner ℂ (T (vacuum τ)) (starMap τ hτ (algebraVector τ a)) := by
      simpa only [starMap_starMap] using
        (starMap_inner τ hτ (starMap τ hτ (algebraVector τ a)) (T (vacuum τ)))
    _ = inner ℂ (T (vacuum τ)) (rightMul τ hτ (star a) (vacuum τ)) := by
      rw [starMap_algebra,right_vacuum]; rfl
    _ = inner ℂ (rightMul τ hτ a (T (vacuum τ))) (vacuum τ) := by
      rw [rightMul_star,ContinuousLinearMap.adjoint_inner_right]
    _ = inner ℂ (T (algebraVector τ a)) (vacuum τ) := by rw [hc]
    _ = inner ℂ (algebraVector τ a) (star T (vacuum τ)) := by
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
include hτ in
lemma bicommutant_vacuum_separating {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom)))
    (hz : T (vacuum τ)=0) : T=0 := by
  apply ContinuousLinearMap.ext
  have he : ∀ a : A, T (algebraVector τ a)=0 := by
    intro a
    have hh := congrArg (fun V : τ.GNS →L[ℂ] τ.GNS => V (vacuum τ))
      (hT _ (rightMul_mem_commutant τ hτ a))
    simpa only [mul_apply_eq_comp,right_vacuum,algebraVector_apply,hz,map_zero] using hh.symm
  exact fun x => congrFun ((algebraVector_dense τ).equalizer T.continuous continuous_const (funext he)) x
include hτ in
lemma bicommutant_trace {T R : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom)))
    (hR : R∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom))) :
    inner ℂ (vacuum τ) ((T*R) (vacuum τ))=
      inner ℂ (vacuum τ) ((R*T) (vacuum τ)) := by
  calc
    _ = inner ℂ (star T (vacuum τ)) (R (vacuum τ)) := by
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
      rfl
    _ = inner ℂ (starMap τ hτ (T (vacuum τ))) (R (vacuum τ)) := by
      rw [starMap_bicommutant_vacuum τ hτ hT]
    _ = inner ℂ (starMap τ hτ (R (vacuum τ))) (T (vacuum τ)) := by
      simpa only [starMap_starMap] using
        (starMap_inner τ hτ (T (vacuum τ)) (starMap τ hτ (R (vacuum τ))))
    _ = inner ℂ (star R (vacuum τ)) (T (vacuum τ)) := by
      rw [starMap_bicommutant_vacuum τ hτ hR]
    _ = _ := by
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
      rfl
end Kadison.TracialGNS
end
end
end
end OAI
-- VonNeumannCStar
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison.VonNeumannCStar
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
instance isClosed (M : VonNeumannAlgebra H) : IsClosed (M : Set (H →L[ℂ] H)) := by
  change IsClosed M.carrier
  rw [←M.centralizer_centralizer']
  exact Set.isClosed_centralizer _
instance smulMemClass : SMulMemClass (VonNeumannAlgebra H) ℂ (H →L[ℂ] H) where
  smul_mem {s} c _ hx := s.toStarSubalgebra.smul_mem hx c
instance cstarAlgebra (M : VonNeumannAlgebra H) : CStarAlgebra M :=
  StarSubalgebra.cstarAlgebra M
lemma sqrt_mem (M : VonNeumannAlgebra H) {T : H →L[ℂ] H} (hT : T∈M) : CFC.sqrt T∈M := by
  change CFC.sqrt T∈M.carrier
  rw [←M.centralizer_centralizer']
  intro B hB
  exact ((show Commute T B from hB T hT).cfcₙ_nnreal NNReal.sqrt).eq.symm
instance starOrderedRing (M : VonNeumannAlgebra H) : StarOrderedRing M :=
  StarOrderedRing.of_nonneg_iff' (fun {x y} h z => (show (z : H →L[ℂ] H)+(x : H →L[ℂ] H)≤(z : H →L[ℂ] H)+(y : H →L[ℂ] H) from add_le_add_right (show (x : H →L[ℂ] H)≤(y : H →L[ℂ] H) from h) _)) (by
    intro T
    constructor
    · intro hT
      refine ⟨⟨CFC.sqrt (T : H →L[ℂ] H),sqrt_mem M T.property⟩,?_⟩
      apply Subtype.ext
      change (T : H →L[ℂ] H)=star (CFC.sqrt (T : H →L[ℂ] H))*CFC.sqrt (T : H →L[ℂ] H)
      rw [(CFC.sqrt_nonneg (T : H →L[ℂ] H)).star_eq,CFC.sqrt_mul_sqrt_self (T : H →L[ℂ] H) hT]
    · rintro ⟨S,rfl⟩
      exact (star_mul_self_nonneg (S : H →L[ℂ] H)))
end Kadison.VonNeumannCStar
end
end
end
end OAI
-- WeakOperatorAlgebra
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace Topology
open Filter
namespace Kadison.WeakOperatorLimit
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {l : Filter ι} [l.NeBot] {T : ι → H →L[ℂ] H} {W : H →L[ℂ] H}
variable (hlim : ∀ x y, Tendsto (fun i => inner ℂ (T i x) y) l (𝓝 (inner ℂ (W x) y)))
include hlim
omit [CompleteSpace H] in
lemma right_eq (A B : H →L[ℂ] H) (h : ∀ᶠ i in l, T i*A=B) : W*A=B := by
  ext x
  apply ext_inner_right ℂ
  intro y
  exact tendsto_nhds_unique (hlim (A x) y) (tendsto_const_nhds.congr' (by
    filter_upwards [h] with i hi
    exact congrArg (fun U : H →L[ℂ] H => inner ℂ (U x) y) hi.symm))
lemma intertwine (A B : H →L[ℂ] H) (h : ∀ᶠ i in l, T i*A=B*T i) : W*A=B*W := by
  ext x
  apply ext_inner_right ℂ
  intro y
  have he : ∀ᶠ i in l, inner ℂ (T i (A x)) y=inner ℂ (T i x) (star B y) := by
    filter_upwards [h] with i hi
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun U : H →L[ℂ] H => inner ℂ (U x) y) hi
  have hl := (hlim x (star B y)).congr' (he.mono fun _ hi => hi.symm)
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right] at hl
  exact tendsto_nhds_unique (hlim (A x) y) hl
lemma mem_vonNeumann (M : VonNeumannAlgebra H) (hM : ∀ᶠ i in l, T i∈M) : W∈M := by
  change W∈M.carrier
  rw [←M.centralizer_centralizer']
  intro a ha
  exact (intertwine hlim a a (hM.mono fun i hi => ha (T i) hi)).symm
end Kadison.WeakOperatorLimit
end
end
end
end OAI
-- WeakOperatorLimit
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace
open Filter
namespace Kadison.WeakOperatorLimit
variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
theorem exists_ultralimit (ω : Ultrafilter ι) (T : ι → E →L[ℂ] F)
    (C : ℝ) (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C) :
    ∃ V : E →L[ℂ] F, ‖V‖ ≤ C ∧ ∀ x y,
      Tendsto (fun i => inner ℂ (T i x) y) (ω : Filter ι) (𝓝 (inner ℂ (V x) y)) := by
  have he : ∀ x : E, ∀ y : F, ∃ c : ℂ, ‖c‖ ≤ C*‖x‖*‖y‖ ∧
      Tendsto (fun i => inner ℂ (T i x) y) (ω : Filter ι) (𝓝 c) := by
    intro x y
    let f : ι → ℂ := fun i => inner ℂ (T i x) y
    have hf : ∀ i, f i ∈ Metric.closedBall (0 : ℂ) (C*‖x‖*‖y‖) := by
      intro i
      simp only [Metric.mem_closedBall,dist_zero_right]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (((T i).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg x))) (norm_nonneg y))
    obtain ⟨c,hc,hl⟩ := (isCompact_closedBall (0 : ℂ) (C*‖x‖*‖y‖)).ultrafilter_le_nhds
      (ω.map f) (by
        rw [Ultrafilter.coe_map,Filter.map_le_iff_le_comap,Filter.comap_principal]
        exact Filter.le_principal_iff.mpr (Filter.Eventually.of_forall hf))
    exact ⟨c,by simpa only [Metric.mem_closedBall,dist_zero_right] using hc,hl⟩
  choose L hL hlim using he
  have haddY : ∀ x y z, L x (y+z)=L x y+L x z := by
    intro x y z
    apply tendsto_nhds_unique (hlim x (y+z))
    simpa only [inner_add_right] using (hlim x y).add (hlim x z)
  have hsmulY : ∀ x (a : ℂ) y, L x (a • y)=a * L x y := by
    intro x a y
    apply tendsto_nhds_unique (hlim x (a • y))
    simpa only [inner_smul_right] using tendsto_const_nhds.mul (hlim x y)
  let q : E → StrongDual ℂ F := fun x =>
    ({ toFun := L x
       map_add' := haddY x
       map_smul' := fun a y => hsmulY x a y } : F →ₗ[ℂ] ℂ).mkContinuous
      (C*‖x‖) (hL x)
  have hq : ∀ x y, q x y=L x y := fun _ _ => rfl
  have haddX : ∀ x z y, L (x+z) y=L x y+L z y := by
    intro x z y
    apply tendsto_nhds_unique (hlim (x+z) y)
    simpa only [map_add,inner_add_left] using (hlim x y).add (hlim z y)
  have hsmulX : ∀ (a : ℂ) x y, L (a • x) y=star a * L x y := by
    intro a x y
    apply tendsto_nhds_unique (hlim (a • x) y)
    simpa only [map_smul,inner_smul_left,RCLike.star_def] using
      tendsto_const_nhds.mul (hlim x y)
  let V₀ : E →ₗ[ℂ] F :=
    { toFun := fun x => (InnerProductSpace.toDual ℂ F).symm (q x)
      map_add' := by
        intro x z
        apply ext_inner_right ℂ
        intro y
        simp only [inner_add_left,InnerProductSpace.toDual_symm_apply,hq,haddX]
      map_smul' := by
        intro a x
        apply ext_inner_right ℂ
        intro y
        simp only [inner_smul_left,InnerProductSpace.toDual_symm_apply,hq,hsmulX,
          RingHom.id_apply,RCLike.star_def] }
  have hV : ∀ x, ‖V₀ x‖ ≤ C*‖x‖ := by
    intro x
    change ‖(InnerProductSpace.toDual ℂ F).symm (q x)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hC (norm_nonneg x)) (hL x)
  refine ⟨V₀.mkContinuous C hV,LinearMap.mkContinuous_norm_le _ hC hV,?_⟩
  intro x y
  change Tendsto _ _ (𝓝 (inner ℂ ((InnerProductSpace.toDual ℂ F).symm (q x)) y))
  rw [InnerProductSpace.toDual_symm_apply,hq]
  exact hlim x y
omit [CompleteSpace F] in
theorem norm_le_of_tendsto {l : Filter ι} [l.NeBot] {T : ι → E →L[ℂ] F}
    {V : E →L[ℂ] F} (hlim : ∀ x y, Tendsto (fun i => inner ℂ (T i x) y) l
      (𝓝 (inner ℂ (V x) y))) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ᶠ i in l, ‖T i‖ ≤ C) : ‖V‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound V hC
  intro x
  have hi : ‖inner ℂ (V x) (V x)‖ ≤ C*‖x‖*‖V x‖ := by
    apply le_of_tendsto (hlim x (V x)).norm
    filter_upwards [hT] with i hi
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (((T i).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hi (norm_nonneg x))) (norm_nonneg _))
  rw [← inner_self_re_eq_norm,inner_self_eq_norm_mul_norm] at hi
  by_cases hv : ‖V x‖=0
  · rw [hv]; positivity
  · have hp : 0 < ‖V x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    exact (mul_le_mul_iff_left₀ hp).mp (by simpa [pow_two,mul_comm,mul_left_comm,mul_assoc] using hi)
end Kadison.WeakOperatorLimit
end
end
end
end OAI
-- NormalGNS
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace Topology ComplexOrder
open Filter ContinuousLinearMapWOT
namespace Kadison.NormalGNS
open TracialGNS
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
def BoundedWOTContinuous : Prop :=
  ∀ C : ℝ, Continuous (fun a : {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C} =>
    τ ⟨a.val.toCLM,a.property.1⟩)
lemma tendsto_trace (hnormal : BoundedWOTContinuous M τ)
    {ι : Type*} {l : Filter ι} (a : ι → M) (b : M) (C : ℝ)
    (ha : ∀ i, ‖a i‖≤C) (hb : ‖b‖≤C)
    (hlim : ∀ x y, Tendsto (fun i => inner ℂ ((a i : H →L[ℂ] H) x) y) l
      (𝓝 (inner ℂ ((b : H →L[ℂ] H) x) y))) :
    Tendsto (fun i => τ (a i)) l (𝓝 (τ b)) := by
  let f : ι → {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C} :=
    fun i => ⟨ofCLM (a i), (a i).property, ha i⟩
  let z : {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C} :=
    ⟨ofCLM b,b.property,hb⟩
  have hf : Tendsto f l (𝓝 z) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_iff_forall_inner_apply_tendsto.mpr
    intro x y
    simpa only [f,z,RCLike.star_def,inner_conj_symm,ofCLM_apply] using (hlim x y).star
  exact ((hnormal C).tendsto z).comp hf
theorem vector_unitball_isClosed (hnormal : BoundedWOTContinuous M τ) :
    IsClosed {x : τ.GNS | ∃ a : M, ‖a‖≤1 ∧ algebraVector τ a=x} := by
  apply IsSeqClosed.isClosed
  intro v x hv hx
  choose a ha hav using hv
  let ω : Ultrafilter ℕ := Ultrafilter.of atTop
  have hω : (ω : Filter ℕ)≤atTop := Ultrafilter.of_le _
  obtain ⟨W,hW,hlim⟩ := WeakOperatorLimit.exists_ultralimit ω
    (fun i => (a i : H →L[ℂ] H)) 1 (by norm_num) ha
  have hWM : W∈M := WeakOperatorLimit.mem_vonNeumann hlim M
    (Eventually.of_forall fun i => (a i).property)
  let b : M := ⟨W,hWM⟩
  refine ⟨b,hW,?_⟩
  apply (algebraVector_dense τ).eq_of_inner_right ℂ
  intro c
  have htr : Tendsto (fun i => τ (star c*a i)) (ω : Filter ℕ) (𝓝 (τ (star c*b))) := by
    apply tendsto_trace M τ hnormal (fun i => star c*a i) (star c*b) ‖c‖
    · intro i
      exact (norm_mul_le _ _).trans (by simpa only [norm_star,mul_one] using mul_le_mul_of_nonneg_left (ha i) (norm_nonneg (star c)))
    · exact (norm_mul_le _ _).trans (by simpa only [norm_star,mul_one] using mul_le_mul_of_nonneg_left (show ‖b‖≤1 from hW) (norm_nonneg (star c)))
    · intro ξ η
      change Tendsto (fun i => inner ℂ ((star (c : H →L[ℂ] H)) ((a i : H →L[ℂ] H) ξ)) η)
        (ω : Filter ℕ) (𝓝 (inner ℂ ((star (c : H →L[ℂ] H)) (W ξ)) η))
      simpa only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left] using hlim ξ ((c : H →L[ℂ] H) η)
  have hvec : Tendsto (fun i => inner ℂ (algebraVector τ c) (algebraVector τ (a i)))
      (ω : Filter ℕ) (𝓝 (inner ℂ (algebraVector τ c) x)) := by
    have ht : Tendsto (fun z : τ.GNS => inner ℂ (algebraVector τ c) z)
        (𝓝 x) (𝓝 (inner ℂ (algebraVector τ c) x)) :=
      (continuous_const.inner continuous_id).tendsto x
    exact ht.comp ((hx.mono_left hω).congr' (Eventually.of_forall fun i => (hav i).symm))
  rw [inner_algebraVector]
  simp only [inner_algebraVector] at hvec
  exact tendsto_nhds_unique htr hvec
variable (hτ : ∀ a b : M, τ (a*b)=τ (b*a))
include hτ
lemma eq_of_vacuum {S T : τ.GNS →L[ℂ] τ.GNS}
    (hS : S∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom)))
    (hT : T∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom)))
    (he : S (vacuum τ)=T (vacuum τ)) : S=T := by
  apply sub_eq_zero.mp
  apply bicommutant_vacuum_separating τ hτ
  · intro a ha
    simp only [mul_sub,sub_mul,hS a ha,hT a ha]
  · exact sub_eq_zero.mpr he
theorem bicommutant_selfAdjoint_contraction (hnormal : BoundedWOTContinuous M τ)
    {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom)))
    (hsT : IsSelfAdjoint T) (hnT : ‖T‖≤1) :
    ∃ a : M, ‖a‖≤1 ∧ τ.gnsStarAlgHom a=T := by
  have hx : T (vacuum τ)∈closure {x : τ.GNS | ∃ a : M, ‖a‖≤1 ∧ algebraVector τ a=x} := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨a,_,hna,he⟩ := Kaplansky.range_selfAdjoint_contraction_finite_approx
      Unit τ.gnsStarAlgHom hT hsT hnT (fun _ => vacuum τ) ε hε
    refine ⟨algebraVector τ a,⟨a,hna,rfl⟩,?_⟩
    simpa only [dist_eq_norm,norm_sub_rev,left_vacuum,algebraVector_apply] using he ()
  rw [(vector_unitball_isClosed M τ hnormal).closure_eq] at hx
  obtain ⟨a,ha,he⟩ := hx
  refine ⟨a,ha,eq_of_vacuum M τ hτ (Set.subset_centralizer_centralizer (Set.mem_range_self a)) hT ?_⟩
  simpa only [left_vacuum,algebraVector_apply] using he
theorem range_bicommutant (hnormal : BoundedWOTContinuous M τ) :
    Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom))=Set.range τ.gnsStarAlgHom := by
  apply BicommutantRange.operatorHom_range
  intro T hT hsT hnT
  obtain ⟨a,_,ha⟩ := bicommutant_selfAdjoint_contraction M τ hτ hnormal hT hsT hnT
  exact ⟨a,ha⟩
end Kadison.NormalGNS
end
end
end
end OAI
-- NormalGNSContinuity
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace Topology ComplexOrder NNReal
open Filter
namespace Kadison.NormalGNS
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
lemma wot_tendsto_of_dense {ι B : Type*} {l : Filter ι} (v : B → E) (hv : DenseRange v)
    (T : ι → E →L[ℂ] E) (S : E →L[ℂ] E) (C : ℝ≥0) (hT : ∀ i,‖T i‖≤C)
    (hlim : ∀ a b,Tendsto (fun i => inner ℂ (v a) (T i (v b))) l
      (𝓝 (inner ℂ (v a) (S (v b))))) (x y : E) :
    Tendsto (fun i => inner ℂ x (T i y)) l (𝓝 (inner ℂ x (S y))) := by
  have hfirst (b : B) (x : E) : Tendsto (fun i => inner ℂ x (T i (v b))) l
      (𝓝 (inner ℂ x (S (v b)))) := by
    have hequi : Equicontinuous (fun i x => inner ℂ x (T i (v b))) := by
      apply (LipschitzWith.uniformEquicontinuous _ (C*‖v b‖₊) ?_).equicontinuous
      intro i
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm,←inner_sub_left]
      apply (norm_inner_le_norm _ _).trans
      have hn : ‖T i (v b)‖≤C*‖v b‖ :=
        (T i).le_opNorm (v b) |>.trans (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _))
      simpa only [NNReal.coe_mul,coe_nnnorm,dist_eq_norm,mul_comm] using
        mul_le_mul_of_nonneg_left hn (norm_nonneg (x-y))
    exact (hequi x).tendsto_of_mem_closure
      ((continuous_id.inner continuous_const).continuousAt.mono_left inf_le_left)
      (by rintro _ ⟨a,rfl⟩; exact hlim a b) (hv x)
  have hequi : Equicontinuous (fun i y => inner ℂ x (T i y)) := by
    apply (LipschitzWith.uniformEquicontinuous _ (‖x‖₊*C) ?_).equicontinuous
    intro i
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [dist_eq_norm,←inner_sub_right,←map_sub]
    apply (norm_inner_le_norm _ _).trans
    have hn : ‖T i (y-z)‖≤C*‖y-z‖ :=
      (T i).le_opNorm (y-z) |>.trans (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _))
    simpa only [NNReal.coe_mul,coe_nnnorm,dist_eq_norm,mul_assoc] using
      mul_le_mul_of_nonneg_left hn (norm_nonneg x)
  exact (hequi y).tendsto_of_mem_closure
    ((continuous_const.inner S.continuous).continuousAt.mono_left inf_le_left)
    (by rintro _ ⟨b,rfl⟩; exact hfirst b x) (hv y)
open TracialGNS
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
lemma tendsto_gns (hnormal : BoundedWOTContinuous M τ)
    {ι : Type*} {l : Filter ι} (a : ι → M) (b : M) (C : ℝ≥0)
    (ha : ∀ i,‖a i‖≤C) (hb : ‖b‖≤C)
    (hlim : ∀ x y,Tendsto (fun i => inner ℂ ((a i:H →L[ℂ] H) x) y) l
      (𝓝 (inner ℂ ((b:H →L[ℂ] H) x) y))) (x y : τ.GNS) :
    Tendsto (fun i => inner ℂ x (τ.gnsStarAlgHom (a i) y)) l
      (𝓝 (inner ℂ x (τ.gnsStarAlgHom b y))) := by
  apply wot_tendsto_of_dense (algebraVector τ) (algebraVector_dense τ)
    (fun i => τ.gnsStarAlgHom (a i)) (τ.gnsStarAlgHom b) C
    (fun i => (NonUnitalStarAlgHom.norm_apply_le τ.gnsStarAlgHom (a i)).trans (ha i))
  intro c d
  have he : ∀ z : M, inner ℂ (algebraVector τ c) (τ.gnsStarAlgHom z (algebraVector τ d))=
      τ (star c*z*d) := by
    intro z
    have hz : τ.gnsStarAlgHom z (algebraVector τ d)=algebraVector τ (z*d) := left_coe τ z d
    rw [hz,inner_algebraVector,mul_assoc]
  simp_rw [he]
  apply tendsto_trace M τ hnormal (fun i => star c*a i*d) (star c*b*d) (‖c‖*C*‖d‖)
  · intro i
    have hn : ‖star c*a i‖≤‖c‖*C := (norm_mul_le _ _).trans
      (by simpa only [norm_star] using mul_le_mul_of_nonneg_left (ha i) (norm_nonneg (star c)))
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg d))
  · have hn : ‖star c*b‖≤‖c‖*C := (norm_mul_le _ _).trans
      (by simpa only [norm_star] using mul_le_mul_of_nonneg_left hb (norm_nonneg (star c)))
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg d))
  · intro ξ η
    change Tendsto (fun i => inner ℂ ((star (c:H →L[ℂ] H)) ((a i:H →L[ℂ] H) ((d:H →L[ℂ] H) ξ))) η)
      l (𝓝 (inner ℂ ((star (c:H →L[ℂ] H)) ((b:H →L[ℂ] H) ((d:H →L[ℂ] H) ξ))) η))
    simpa only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left] using
      hlim ((d:H →L[ℂ] H) ξ) ((c:H →L[ℂ] H) η)
end Kadison.NormalGNS
end
end
end
end OAI
-- WOTCompact
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace Pointwise
open Filter ContinuousLinearMapWOT
namespace Kadison.WOTDistance
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def normBall (C : ℝ) : Set (H →WOT[ℂ] H) := {T | ‖T.toCLM‖≤C}
lemma isCompact_normBall {C : ℝ} (hC : 0≤C) : IsCompact (normBall (H:=H) C) := by
  classical
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro ω hω
  let T : (H →WOT[ℂ] H) → H →L[ℂ] H := fun U => if ‖U.toCLM‖≤C then U.toCLM else 0
  have hT : ∀ U, ‖T U‖≤C := by
    intro U
    dsimp [T]
    split_ifs with h
    · exact h
    · simpa using hC
  obtain ⟨V,hV,hlim⟩ := WeakOperatorLimit.exists_ultralimit ω T C hC hT
  refine ⟨ofCLM V,hV,?_⟩
  apply (tendsto_iff_forall_inner_apply_tendsto (f:=id)).mpr
  intro x y
  have hh : Tendsto (fun U => inner ℂ y (T U x)) (ω : Filter (H →WOT[ℂ] H))
      (𝓝 (inner ℂ y (V x))) := by
    simpa only [RCLike.star_def,inner_conj_symm] using (hlim x y).star
  apply hh.congr'
  filter_upwards [Filter.le_principal_iff.mp hω] with U hU
  change inner ℂ y (T U x)=inner ℂ y (U x)
  change ‖U.toCLM‖≤C at hU
  dsimp [T]
  rw [if_pos hU]
  rfl
lemma isClosed_normBall {C : ℝ} (hC : 0≤C) : IsClosed (normBall (H:=H) C) :=
  (isCompact_normBall hC).isClosed
omit [CompleteSpace H] in
lemma convex_normBall (C : ℝ) : Convex ℝ (normBall (H:=H) C) := by
  intro x hx y hy a b ha hb hab
  change ‖a • x.toCLM+b • y.toCLM‖≤C
  calc
    _ ≤ ‖a • x.toCLM‖+‖b • y.toCLM‖ := norm_add_le _ _
    _ = a*‖x.toCLM‖+b*‖y.toCLM‖ := by simp [norm_smul,abs_of_nonneg ha,abs_of_nonneg hb]
    _ ≤ a*C+b*C := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = C := by rw [←add_mul,hab,one_mul]
def commutant (S : Set (H →L[ℂ] H)) : Submodule ℂ (H →WOT[ℂ] H) where
  carrier := {T | ∀ a∈S, ofCLM a*T=T*ofCLM a}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy a ha; simp [mul_add,add_mul,hx a ha,hy a ha]
  smul_mem' := by
    intro z x hx a ha
    apply toCLM_injective
    change a*(z • x.toCLM)=(z • x.toCLM)*a
    have hh : a*x.toCLM=x.toCLM*a := congrArg toCLM (hx a ha)
    rw [mul_smul_comm,smul_mul_assoc,hh]
omit [CompleteSpace H] in
lemma isClosed_commutant (S : Set (H →L[ℂ] H)) :
    IsClosed (commutant S : Set (H →WOT[ℂ] H)) := by
  change IsClosed {T | ∀ a∈S, ofCLM a*T=T*ofCLM a}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro a
  apply isClosed_iInter
  intro _
  exact isClosed_eq (continuous_const_mul _) (continuous_mul_const _)
lemma isClosed_commutant_add_ball (S : Set (H →L[ℂ] H)) {C : ℝ} (hC : 0≤C) :
    IsClosed ((commutant S : Set (H →WOT[ℂ] H))+normBall C) := by
  exact (isClosed_commutant S).add_right_of_isCompact (isCompact_normBall hC)
end Kadison.WOTDistance
end
end
end
end OAI
-- WOTBallSeparable
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace Topology
open ContinuousLinearMapWOT
namespace Kadison.WOTDistance
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma isClosed_vonNeumann (M : VonNeumannAlgebra H) :
    IsClosed {T : H →WOT[ℂ] H | T.toCLM∈M} := by
  have he : {T : H →WOT[ℂ] H | T.toCLM∈M}=
      (commutant (Set.centralizer (M : Set (H →L[ℂ] H))) : Set (H →WOT[ℂ] H)) := by
    ext T
    change T.toCLM∈M.carrier ↔ ∀ a∈Set.centralizer (M : Set (H →L[ℂ] H)),ofCLM a*T=T*ofCLM a
    rw [←M.centralizer_centralizer']
    constructor
    · intro h a ha
      exact congrArg ofCLM (h a ha)
    · intro h a ha
      exact congrArg toCLM (h a ha)
  rw [he]
  exact isClosed_commutant _
abbrev AlgebraBall (M : VonNeumannAlgebra H) (C : ℝ) :=
  {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C}
lemma compact_algebraBall (M : VonNeumannAlgebra H) {C : ℝ} (hC : 0≤C) :
    CompactSpace (AlgebraBall M C) := by
  apply isCompact_iff_compactSpace.mp
  exact (isCompact_normBall hC).inter_left (isClosed_vonNeumann M)
theorem secondCountable_algebraBall [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) {C : ℝ} (hC : 0≤C) :
    SecondCountableTopology (AlgebraBall M C) := by
  classical
  let : CompactSpace (AlgebraBall M C) := compact_algebraBall M hC
  obtain ⟨v,hv⟩ := TopologicalSpace.exists_dense_seq H
  let f : AlgebraBall M C → (ℕ×ℕ → ℂ) := fun T ij => inner ℂ (v ij.1) (T.val (v ij.2))
  have hf : Continuous f := by
    apply continuous_pi
    intro ij
    exact ContinuousLinearMapWOT.continuous_inner_apply continuous_subtype_val _ _
  have hi : Function.Injective f := by
    intro T S he
    apply Subtype.ext
    apply ContinuousLinearMapWOT.toCLM_injective
    apply ContinuousLinearMap.ext
    intro x
    have hcoeff (n m : ℕ) : inner ℂ (v n) (T.val.toCLM (v m))=
        inner ℂ (v n) (S.val.toCLM (v m)) := congrFun he (n,m)
    have hx (m : ℕ) : T.val.toCLM (v m)=S.val.toCLM (v m) :=
      hv.eq_of_inner_right ℂ (fun n => hcoeff n m)
    exact hv.induction_on x (isClosed_eq T.val.toCLM.continuous S.val.toCLM.continuous) hx
  exact (hf.isClosedEmbedding hi).isEmbedding.secondCountableTopology
end Kadison.WOTDistance
end
end
end
end OAI
-- NormalGNSSeparable
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped InnerProductSpace Topology NNReal ComplexOrder
namespace Kadison.NormalGNS
open TracialGNS WOTDistance
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
lemma continuous_ball_coefficient (hnormal : BoundedWOTContinuous M τ) (x : τ.GNS) :
    Continuous (fun a : AlgebraBall M 1 => inner ℂ x (algebraVector τ ⟨a.val.toCLM,a.property.1⟩)) := by
  rw [continuous_iff_continuousAt]
  intro b
  have ht := tendsto_gns M τ hnormal
    (fun a : AlgebraBall M 1 => (⟨a.val.toCLM,a.property.1⟩ : M))
    (⟨b.val.toCLM,b.property.1⟩ : M) 1 (fun a => a.property.2) b.property.2
    (l := 𝓝 b) (fun ξ η => ?_) x (vacuum τ)
  · simp only [left_vacuum] at ht
    convert ht using 1
    rfl
  · have hc := ContinuousLinearMapWOT.continuous_inner_apply
      (continuous_subtype_val : Continuous (fun a : AlgebraBall M 1 => a.val)) ξ η
    have hh := (hc.tendsto b).star
    simp only [RCLike.star_def,inner_conj_symm] at hh
    exact hh
theorem separable_gns [TopologicalSpace.SeparableSpace H]
    (hnormal : BoundedWOTContinuous M τ) : TopologicalSpace.SeparableSpace τ.GNS := by
  classical
  let : SecondCountableTopology (AlgebraBall M 1) := secondCountable_algebraBall M zero_le_one
  let : Nonempty (AlgebraBall M 1) := ⟨⟨0,M.zero_mem,by simp⟩⟩
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq (AlgebraBall M 1)
  let v : ℕ → τ.GNS := fun n => algebraVector τ ⟨(a n).val.toCLM,(a n).property.1⟩
  let K : Submodule ℂ τ.GNS := Submodule.span ℂ (Set.range v)
  have hK : K.topologicalClosure=⊤ := by
    apply Submodule.topologicalClosure_eq_top_iff.mpr
    apply le_antisymm ?_ bot_le
    intro x hx
    have hv (n : ℕ) : inner ℂ x (v n)=0 := (K.mem_orthogonal' x).mp hx _
      (Submodule.subset_span (Set.mem_range_self n))
    have hball (b : AlgebraBall M 1) : inner ℂ x (algebraVector τ ⟨b.val.toCLM,b.property.1⟩)=0 := by
      exact ha.induction_on b (isClosed_eq (continuous_ball_coefficient M τ hnormal x) continuous_const) hv
    have hall (b : M) : inner ℂ x (algebraVector τ b)=0 := by
      by_cases hb : b=0
      · simp only [hb,map_zero,inner_zero_right]
      have hb' : (‖b‖ : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)
      let c : M := (‖b‖ : ℂ)⁻¹ • b
      have hn : ‖c‖≤1 := by
        dsimp only [c]
        rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg b)]
        exact le_of_eq (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb))
      have hc := hball ⟨ContinuousLinearMapWOT.ofCLM c,c.property,hn⟩
      have hbc : b=(‖b‖ : ℂ) • c := by
        dsimp only [c]
        rw [smul_smul,mul_inv_cancel₀ hb',one_smul]
      rw [hbc,map_smul,inner_smul_right,hc,mul_zero]
    have hx0 : x=0 := (algebraVector_dense τ).eq_of_inner_left ℂ
      (fun b => by simpa only [inner_zero_left] using hall b)
    simpa only [Submodule.mem_bot] using hx0
  have hs : TopologicalSpace.IsSeparable (K.topologicalClosure : Set τ.GNS) :=
    ((Set.countable_range v).isSeparable.span (R := ℂ)).closure
  rw [hK] at hs
  exact TopologicalSpace.isSeparable_univ_iff.mp hs
end Kadison.NormalGNS
end
end
end
end OAI
-- Definitions
namespace OAI
noncomputable section
section
noncomputable section
universe u v
namespace Kadison
variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K]
def commutatorSeminorm (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) : ℝ :=
  sSup {r : ℝ | ∃ a : K →L[ℂ] K, a ∈ P ∧ ‖a‖ ≤ 1 ∧ r = ‖Y * a - a * Y‖}
def matrixOperator (h : ℕ) (X : Matrix (Fin h) (Fin h) (K →L[ℂ] K)) :
    (PiLp 2 fun _ : Fin h => K) →L[ℂ] (PiLp 2 fun _ : Fin h => K) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin h => K)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => ∑ j : Fin h,
      (X i j).comp (PiLp.proj 2 (fun _ : Fin h => K) j)))
def diagonalAmplification (h : ℕ) (Y : K →L[ℂ] K) :
    (PiLp 2 fun _ : Fin h => K) →L[ℂ] (PiLp 2 fun _ : Fin h => K) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin h => K)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => Y.comp (PiLp.proj 2 (fun _ : Fin h => K) i)))
end Kadison
end
end
end
end OAI
-- StrongContractionLimit
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology
open Filter
namespace Kadison.StrongContractionLimit
variable {ι H G : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {l : Filter ι}
lemma apply_tendsto (P : ι → H →L[ℂ] G) (Q : H →L[ℂ] G)
    (hP : ∀ i,‖P i‖≤1) (hstrong : ∀ x,Tendsto (fun i => P i x) l (𝓝 (Q x)))
    {u : ι → H} {x : H} (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun i => P i (u i)) l (𝓝 (Q x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun i => ‖u i-x‖+‖P i x-Q x‖) l (𝓝 0) := by
    simpa only [sub_self,norm_zero,zero_add] using
      ((hu.sub (tendsto_const_nhds (x := x))).norm.add
        (((hstrong x).sub (tendsto_const_nhds (x := Q x))).norm))
  apply squeeze_zero (fun i => norm_nonneg _) _ hlim
  intro i
  calc
    ‖P i (u i)-Q x‖=‖P i (u i-x)+(P i x-Q x)‖ := by rw [map_sub]; congr 1; abel
    _≤‖P i (u i-x)‖+‖P i x-Q x‖ := norm_add_le _ _
    _≤‖u i-x‖+‖P i x-Q x‖ := by
      apply add_le_add _ le_rfl
      exact ((P i).le_opNorm (u i-x)).trans (by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hP i) (norm_nonneg (u i-x)))
lemma sandwich_tendsto (P : ι → H →L[ℂ] H) (hP : ∀ i,‖P i‖≤1)
    (hstrong : ∀ x,Tendsto (fun i => P i x) l (𝓝 x)) (Y : H →L[ℂ] H) (x : H) :
    Tendsto (fun i => (P i*Y*P i) x) l (𝓝 (Y x)) := by
  exact apply_tendsto P (ContinuousLinearMap.id ℂ H) hP hstrong
    (Y.continuous.tendsto x |>.comp (hstrong x))
lemma norm_le_of_strong [l.NeBot] (T : ι → H →L[ℂ] G) (Y : H →L[ℂ] G)
    (hstrong : ∀ x,Tendsto (fun i => T i x) l (𝓝 (Y x))) {C : ℝ} (hC : 0≤C)
    (hbound : ∀ᶠ i in l,‖T i‖≤C) : ‖Y‖≤C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  apply le_of_tendsto (hstrong x |>.norm)
  filter_upwards [hbound] with i hi
  exact ((T i).le_opNorm x).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg x))
end Kadison.StrongContractionLimit
end
end
end
end OAI
-- HilbertBiprod
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology
namespace Kadison.HilbertBiprod
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
abbrev Space (H G : Type*) := WithLp 2 (H × G)
def inlL : H →L[ℂ] Space H G :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H G).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℂ H).prod 0)
def inrL : G →L[ℂ] Space H G :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H G).symm.toContinuousLinearMap.comp
    ((0 : G →L[ℂ] H).prod (ContinuousLinearMap.id ℂ G))
@[simp] lemma inlL_apply (x : H) : inlL (G:=G) x=WithLp.toLp 2 (x,0) := rfl
@[simp] lemma inrL_apply (y : G) : inrL (H:=H) y=WithLp.toLp 2 (0,y) := rfl
def inl : H →ₗᵢ[ℂ] Space H G :=
  (inlL (H:=H) (G:=G)).toLinearMap.isometryOfInner (by
    intro x y
    simp [WithLp.prod_inner_apply])
def inr : G →ₗᵢ[ℂ] Space H G :=
  (inrL (H:=H) (G:=G)).toLinearMap.isometryOfInner (by
    intro x y
    simp [WithLp.prod_inner_apply])
@[simp] lemma inl_apply (x : H) : inl (G:=G) x=WithLp.toLp 2 (x,0) := rfl
@[simp] lemma inr_apply (y : G) : inr (H:=H) y=WithLp.toLp 2 (0,y) := rfl
def block (S : H →L[ℂ] H) (T : G →L[ℂ] G) : Space H G →L[ℂ] Space H G :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H G).symm.toContinuousLinearMap.comp
    ((S.prodMap T).comp (WithLp.prodContinuousLinearEquiv 2 ℂ H G).toContinuousLinearMap)
@[simp] lemma block_apply (S : H →L[ℂ] H) (T : G →L[ℂ] G) (x : Space H G) :
    block S T x=WithLp.toLp 2 (S x.ofLp.1,T x.ofLp.2) := rfl
lemma ext {S T : Space H G →L[ℂ] Space H G}
    (h : ∀ x,(S x).ofLp=(T x).ofLp) : S=T := by
  ext x
  exact WithLp.ofLp_injective 2 (h x)
@[simp] lemma block_zero : block (0:H →L[ℂ] H) (0:G →L[ℂ] G)=0 := by
  apply ext
  intro x
  rfl
@[simp] lemma block_one : block (1:H →L[ℂ] H) (1:G →L[ℂ] G)=1 := by
  apply ext
  intro x
  rfl
lemma block_mul (S S' : H →L[ℂ] H) (T T' : G →L[ℂ] G) :
    block (S*S') (T*T')=block S T*block S' T' := by
  apply ext
  intro x
  rfl
lemma block_add (S S' : H →L[ℂ] H) (T T' : G →L[ℂ] G) :
    block (S+S') (T+T')=block S T+block S' T' := by
  apply ext
  intro x
  rfl
lemma block_smul (z : ℂ) (S : H →L[ℂ] H) (T : G →L[ℂ] G) :
    block (z • S) (z • T)=z • block S T := by
  apply ext
  intro x
  rfl
variable [CompleteSpace H] [CompleteSpace G]
lemma block_star (S : H →L[ℂ] H) (T : G →L[ℂ] G) :
    block (star S) (star T)=star (block S T) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  simp only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    block_apply,WithLp.prod_inner_apply]
variable {A : Type*} [CStarAlgebra A]
def diagHom (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ψ : A →⋆ₐ[ℂ] (G →L[ℂ] G)) :
    A →⋆ₐ[ℂ] (Space H G →L[ℂ] Space H G) where
  toFun a := block (φ a) (ψ a)
  map_one' := by simp
  map_mul' a b := by simp only [map_mul,block_mul]
  map_zero' := by simp
  map_add' a b := by simp only [map_add,block_add]
  commutes' z := by
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, block_smul, block_one]
  map_star' a := by simp only [map_star,block_star]
@[simp] lemma diagHom_apply (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ψ : A →⋆ₐ[ℂ] (G →L[ℂ] G))
    (a : A) : diagHom φ ψ a=block (φ a) (ψ a) := rfl
omit [CompleteSpace H] [CompleteSpace G] in
lemma block_inl (S : H →L[ℂ] H) (T : G →L[ℂ] G) (x : H) :
    block S T (inl x)=inl (S x) := by simp
omit [CompleteSpace H] [CompleteSpace G] in
lemma block_inr (S : H →L[ℂ] H) (T : G →L[ℂ] G) (y : G) :
    block S T (inr y)=inr (T y) := by simp
lemma diagHom_injective (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ψ : A →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hφ : Function.Injective φ) : Function.Injective (diagHom φ ψ) := by
  intro a b hab
  apply hφ
  apply ContinuousLinearMap.ext
  intro x
  have h := congrArg (fun U : Space H G →L[ℂ] Space H G => (U (inl x)).ofLp.1) hab
  simpa using h
end Kadison.HilbertBiprod
end
end
end
end OAI
-- HilbertBiprodProjections
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.HilbertBiprod
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
abbrev left : Space H G →L[ℂ] Space H G := block 1 0
abbrev right : Space H G →L[ℂ] Space H G := block 0 1
lemma left_projection : IsStarProjection (left (H:=H) (G:=G)) := by
  constructor
  · change block 1 0*block 1 0=block 1 0
    rw [←block_mul,one_mul,zero_mul]
  · change star (block (1:H →L[ℂ] H) (0:G →L[ℂ] G))=block 1 0
    rw [←block_star,star_one,star_zero]
lemma right_projection : IsStarProjection (right (H:=H) (G:=G)) := by
  constructor
  · change block 0 1*block 0 1=block 0 1
    rw [←block_mul,one_mul,zero_mul]
  · change star (block (0:H →L[ℂ] H) (1:G →L[ℂ] G))=block 0 1
    rw [←block_star,star_one,star_zero]
omit [CompleteSpace H] [CompleteSpace G] in
lemma left_add_right : left (H:=H) (G:=G)+right=1 := by
  rw [left,right,←block_add]
  simp
omit [CompleteSpace H] [CompleteSpace G] in
lemma left_mul_right : left (H:=H) (G:=G)*right=0 := by
  rw [left,right,←block_mul]
  simp
omit [CompleteSpace H] [CompleteSpace G] in
lemma left_commutes (S : H →L[ℂ] H) (T : G →L[ℂ] G) :
    block S T*left=left*block S T := by
  rw [left,←block_mul,←block_mul]
  simp
omit [CompleteSpace H] [CompleteSpace G] in
lemma right_commutes (S : H →L[ℂ] H) (T : G →L[ℂ] G) :
    block S T*right=right*block S T := by
  rw [right,←block_mul,←block_mul]
  simp
lemma adjoint_inlL : (inlL (H:=H) (G:=G)).adjoint=WithLp.fstL 2 ℂ H G := by
  ext x
  apply ext_inner_right ℂ
  intro y
  simp only [ContinuousLinearMap.adjoint_inner_left,inlL_apply,WithLp.prod_inner_apply,
    inner_zero_right,add_zero]
  rfl
lemma adjoint_inrL : (inrL (H:=H) (G:=G)).adjoint=WithLp.sndL 2 ℂ H G := by
  ext x
  apply ext_inner_right ℂ
  intro y
  simp only [ContinuousLinearMap.adjoint_inner_left,inrL_apply,WithLp.prod_inner_apply,
    inner_zero_right,zero_add]
  rfl
lemma inl_adjoint : (inlL (H:=H) (G:=G)).comp inlL.adjoint=left := by
  rw [adjoint_inlL]
  apply ext
  intro x
  rfl
lemma inr_adjoint : (inrL (H:=H) (G:=G)).comp inrL.adjoint=right := by
  rw [adjoint_inrL]
  apply ext
  intro x
  rfl
omit [CompleteSpace H] [CompleteSpace G] in
lemma right_ne_zero [Nontrivial G] : right (H:=H) (G:=G)≠0 := by
  obtain ⟨x,hx⟩ := exists_ne (0:G)
  intro hz
  apply hx
  have he := congrArg (fun T : Space H G →L[ℂ] Space H G => (T (inr x)).ofLp.2) hz
  change x=0 at he
  exact he
end Kadison.HilbertBiprod
end
end
end
end OAI
-- HilbertFiniteMaps
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace Topology
namespace Kadison.HilbertFiniteMaps
variable {H G K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (ι : Type*) [Fintype ι]
abbrev Copies (H ι : Type*) := PiLp 2 (fun _ : ι => H)
def column (T : ι → H →L[ℂ] G) : H →L[ℂ] Copies G ι :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => G)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi T)
omit [CompleteSpace H] [CompleteSpace G] [Fintype ι] in
@[simp] lemma column_apply (T : ι → H →L[ℂ] G) (x : H) (i : ι) : column ι T x i=T i x := rfl
lemma adjoint_column_apply (T : ι → H →L[ℂ] G) (y : Copies G ι) :
    (column ι T).adjoint y=∑ i,(T i).adjoint (y i) := by
  apply ext_inner_right ℂ
  intro x
  simp only [ContinuousLinearMap.adjoint_inner_left,PiLp.inner_apply,column_apply,sum_inner]
lemma adjoint_column_comp (T : ι → H →L[ℂ] G) :
    (column ι T).adjoint.comp (column ι T)=∑ i,(T i).adjoint.comp (T i) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply,adjoint_column_apply,column_apply,sum_apply]
lemma column_norm_le_one (T : ι → H →L[ℂ] G)
    (hT : ‖∑ i,(T i).adjoint.comp (T i)‖≤1) : ‖column ι T‖≤1 := by
  rw [←adjoint_column_comp,ContinuousLinearMap.norm_adjoint_comp_self] at hT
  nlinarith [norm_nonneg (column ι T)]
def amplify (T : H →L[ℂ] G) : Copies H ι →L[ℂ] Copies G ι :=
  column ι (fun i => T.comp (PiLp.proj 2 (fun _ : ι => H) i))
omit [CompleteSpace H] [CompleteSpace G] in
@[simp] lemma amplify_apply (T : H →L[ℂ] G) (x : Copies H ι) (i : ι) :
    amplify ι T x i=T (x i) := rfl
omit [CompleteSpace H] [CompleteSpace G] in
lemma amplify_norm_le (T : H →L[ℂ] G) : ‖amplify ι T‖≤‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have hs : ‖amplify ι T x‖^2≤(‖T‖*‖x‖)^2 := by
    rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by
      rw [amplify_apply,←mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (x i)) 2)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg x))).mp hs
omit [CompleteSpace H] [CompleteSpace G] [CompleteSpace K] in
lemma amplify_comp (T : H →L[ℂ] G) (U : G →L[ℂ] K) :
    amplify ι (U.comp T)=(amplify ι U).comp (amplify ι T) := by ext x i; rfl
lemma amplify_adjoint (T : H →L[ℂ] G) : amplify ι T.adjoint=(amplify ι T).adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp only [PiLp.inner_apply,amplify_apply,ContinuousLinearMap.adjoint_inner_left]
omit [CompleteSpace H] [CompleteSpace G] in
lemma amplify_sub (T U : H →L[ℂ] G) : amplify ι (T-U)=amplify ι T-amplify ι U := by
  ext x i
  rfl
end Kadison.HilbertFiniteMaps
end
end
end
end OAI
-- PolarDecomposition
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder Topology
namespace Kadison.Polar
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma norm_abs_apply (T : H →L[ℂ] H) (x : H) : ‖CFC.abs T x‖=‖T x‖ := by
  have hs : star (CFC.abs T)=CFC.abs T := (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg T)).star_eq
  have he : inner ℂ (CFC.abs T x) (CFC.abs T x)=inner ℂ (T x) (T x) := by
    rw [←ContinuousLinearMap.adjoint_inner_right,←ContinuousLinearMap.star_eq_adjoint,hs]
    change inner ℂ x ((CFC.abs T*CFC.abs T) x)=_
    rw [CFC.abs_mul_abs,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hn : ‖CFC.abs T x‖^2=‖T x‖^2 := by
    rw [@norm_sq_eq_re_inner ℂ H _ _,@norm_sq_eq_re_inner ℂ H _ _]
    exact congrArg RCLike.re he
  nlinarith [norm_nonneg (CFC.abs T x),norm_nonneg (T x)]
def initial (T : H →L[ℂ] H) : Submodule ℂ H :=
  (LinearMap.range (CFC.abs T).toLinearMap).topologicalClosure
instance (T : H →L[ℂ] H) : CompleteSpace (initial T) :=
  (LinearMap.range (CFC.abs T).toLinearMap).isClosed_topologicalClosure.completeSpace_coe
def absToInitial (T : H →L[ℂ] H) : H →ₗ[ℂ] initial T :=
  (CFC.abs T).toLinearMap.codRestrict (initial T) (fun x =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x))
lemma absToInitial_dense (T : H →L[ℂ] H) : DenseRange (absToInitial T) := by
  let inc : LinearMap.range (CFC.abs T).toLinearMap → initial T :=
    fun x => ⟨x.val,Submodule.le_topologicalClosure _ x.property⟩
  have hi : DenseRange inc := by
    change DenseRange (Set.inclusion (Submodule.le_topologicalClosure _))
    apply (denseRange_inclusion_iff _).2
    exact fun _ h => h
  have hs : Function.Surjective (CFC.abs T).toLinearMap.rangeRestrict := by
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  exact hi.comp hs.denseRange (continuous_inclusion (Submodule.le_topologicalClosure _))
def initialMap (T : H →L[ℂ] H) : initial T →L[ℂ] H :=
  T.toLinearMap.extendOfNorm (absToInitial T)
lemma initialMap_abs (T : H →L[ℂ] H) (x : H) :
    initialMap T (absToInitial T x)=T x := by
  apply LinearMap.extendOfNorm_eq (absToInitial_dense T)
  refine ⟨1,fun x => ?_⟩
  change ‖T x‖≤1*‖CFC.abs T x‖
  rw [one_mul,norm_abs_apply]
lemma initialMap_norm (T : H →L[ℂ] H) (x : initial T) : ‖initialMap T x‖=‖x‖ := by
  refine (absToInitial_dense T).induction_on x
    (isClosed_eq (initialMap T).continuous.norm continuous_norm) ?_
  intro y
  rw [initialMap_abs]
  exact (norm_abs_apply T y).symm
def partialIsometry (T : H →L[ℂ] H) : H →L[ℂ] H :=
  (initialMap T).comp (initial T).orthogonalProjectionOnto
lemma partialIsometry_mem (T : H →L[ℂ] H) (x : initial T) :
    partialIsometry T x=initialMap T x := by
  exact congrArg (initialMap T)
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x)
lemma factorization (T : H →L[ℂ] H) : partialIsometry T*CFC.abs T=T := by
  ext x
  change partialIsometry T (absToInitial T x)=T x
  rw [partialIsometry_mem,initialMap_abs]
lemma initialMap_adjoint_comp (T : H →L[ℂ] H) :
    (initialMap T).adjoint.comp (initialMap T)=1 :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp (initialMap_norm T)
lemma partialIsometry_initial (T : H →L[ℂ] H) :
    star (partialIsometry T)*partialIsometry T=(initial T).starProjection := by
  change (partialIsometry T).adjoint.comp (partialIsometry T)=_
  rw [partialIsometry,ContinuousLinearMap.adjoint_comp,Submodule.adjoint_orthogonalProjectionOnto,
    ContinuousLinearMap.comp_assoc,←ContinuousLinearMap.comp_assoc (initialMap T).adjoint,
    initialMap_adjoint_comp]
  simp only [ContinuousLinearMap.one_def,ContinuousLinearMap.id_comp]
  rfl
lemma partialIsometry_mul_initial (T : H →L[ℂ] H) :
    partialIsometry T*(initial T).starProjection=partialIsometry T := by
  ext x
  change initialMap T ((initial T).orthogonalProjectionOnto ((initial T).starProjection x))=_
  rw [Submodule.starProjection_apply,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rfl
lemma partialIsometry_final_projection (T : H →L[ℂ] H) :
    IsStarProjection (partialIsometry T*star (partialIsometry T)) := by
  constructor
  · change (partialIsometry T*star (partialIsometry T))*(partialIsometry T*star (partialIsometry T))=_
    calc
      _=(partialIsometry T*(star (partialIsometry T)*partialIsometry T))*star (partialIsometry T) := by noncomm_ring
      _=partialIsometry T*star (partialIsometry T) := by rw [partialIsometry_initial,partialIsometry_mul_initial]
  · exact IsSelfAdjoint.mul_star_self _
lemma initial_invariant (T B : H →L[ℂ] H) (hB : Commute (CFC.abs T) B) :
    ∀ x∈initial T, B x∈initial T := by
  intro x hx
  apply closure_minimal (t := {x : H | B x∈initial T}) ?_ ?_ hx
  · rintro y ⟨z,rfl⟩
    apply Submodule.le_topologicalClosure
    exact ⟨B z,congrArg (fun R : H →L[ℂ] H => R z) hB.eq⟩
  · exact (LinearMap.range (CFC.abs T).toLinearMap).isClosed_topologicalClosure.preimage B.continuous
lemma projection_commutes (P : Submodule ℂ H) [P.HasOrthogonalProjection]
    (B : H →L[ℂ] H) (hB : ∀ x∈P, B x∈P) (hsB : ∀ x∈P, star B x∈P) :
    P.starProjection*B=B*P.starProjection := by
  ext x
  change P.starProjection (B x)=B (P.starProjection x)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hB _ (P.starProjection_apply_mem x)
  · intro w hw
    rw [←map_sub,←ContinuousLinearMap.adjoint_inner_right]
    exact Submodule.starProjection_inner_eq_zero x _ (hsB w hw)
lemma partialIsometry_commutes (T B : H →L[ℂ] H)
    (hB : Commute T B) (hsB : Commute T (star B)) :
    Commute (partialIsometry T) B := by
  have hab : Commute (CFC.abs T) B := hB.cfcAbs_left hsB
  have habs : Commute (CFC.abs T) (star B) := hsB.cfcAbs_left (by simpa using hB)
  have hp := projection_commutes (initial T) B (initial_invariant T B hab)
    (initial_invariant T (star B) habs)
  have hgen : ∀ x : initial T, partialIsometry T (B x)=B (partialIsometry T x) := by
    intro x
    refine (absToInitial_dense T).induction_on x
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    · intro y
      have haby := congrArg (fun R : H →L[ℂ] H => R y) hab.eq
      change CFC.abs T (B y)=B (CFC.abs T y) at haby
      have ht := congrArg (fun R : H →L[ℂ] H => R y) hB.eq
      change T (B y)=B (T y) at ht
      have hf : ∀ z, partialIsometry T (CFC.abs T z)=T z := fun z =>
        congrArg (fun R : H →L[ℂ] H => R z) (factorization T)
      change partialIsometry T (B (CFC.abs T y))=B (partialIsometry T (CFC.abs T y))
      rw [←haby,hf,hf]
      exact ht
  have hvp : ∀ x : H, partialIsometry T ((initial T).starProjection x)=partialIsometry T x :=
    fun x => congrArg (fun R : H →L[ℂ] H => R x) (partialIsometry_mul_initial T)
  change partialIsometry T*B=B*partialIsometry T
  ext x
  change partialIsometry T (B x)=B (partialIsometry T x)
  rw [←hvp (B x)]
  rw [show (initial T).starProjection (B x)=B ((initial T).starProjection x) from
    congrArg (fun R : H →L[ℂ] H => R x) hp]
  rw [hgen ⟨(initial T).starProjection x,(initial T).starProjection_apply_mem x⟩,hvp]
theorem partialIsometry_mem_vonNeumann (M : VonNeumannAlgebra H)
    {T : H →L[ℂ] H} (hT : T∈M) : partialIsometry T∈M := by
  change partialIsometry T∈M.carrier
  rw [←M.centralizer_centralizer']
  intro B hB
  have hb : Commute T B := hB T hT
  have hs : Commute T (star B) := by
    simpa only [star_star] using (show Commute (star T) B from hB (star T) (star_mem hT)).star_star
  exact (partialIsometry_commutes T B hb hs).eq.symm
end Kadison.Polar
end
end
end
end OAI
-- PolarSupport
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder Topology
namespace Kadison.Polar
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def leftSupport (T : H →L[ℂ] H) : H →L[ℂ] H :=
  partialIsometry T*star (partialIsometry T)
def rightSupport (T : H →L[ℂ] H) : H →L[ℂ] H := (initial T).starProjection
lemma isProjection_leftSupport (T : H →L[ℂ] H) : IsStarProjection (leftSupport T) :=
  partialIsometry_final_projection T
lemma isProjection_rightSupport (T : H →L[ℂ] H) : IsStarProjection (rightSupport T) :=
  isStarProjection_starProjection
lemma initial_mul_abs (T : H →L[ℂ] H) : rightSupport T*CFC.abs T=CFC.abs T := by
  ext x
  apply Submodule.starProjection_eq_self_iff.mpr
  exact (absToInitial T x).property
lemma abs_mul_initial (T : H →L[ℂ] H) : CFC.abs T*rightSupport T=CFC.abs T := by
  have hs : star (CFC.abs T)=CFC.abs T := (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg T)).star_eq
  simpa only [star_mul,hs,(isProjection_rightSupport T).isSelfAdjoint.star_eq] using
    congrArg star (initial_mul_abs T)
lemma mul_rightSupport (T : H →L[ℂ] H) : T*rightSupport T=T := by
  calc
    _=(partialIsometry T*CFC.abs T)*rightSupport T := by rw [factorization]
    _=partialIsometry T*CFC.abs T := by rw [mul_assoc,abs_mul_initial]
    _=T := factorization T
lemma partialIsometry_triple (T : H →L[ℂ] H) :
    partialIsometry T*star (partialIsometry T)*partialIsometry T=partialIsometry T := by
  rw [mul_assoc,partialIsometry_initial,partialIsometry_mul_initial]
lemma leftSupport_mul (T : H →L[ℂ] H) : leftSupport T*T=T := by
  calc
    _=(partialIsometry T*star (partialIsometry T))*(partialIsometry T*CFC.abs T) := by
      rw [factorization]; rfl
    _=partialIsometry T*CFC.abs T := by rw [←mul_assoc,partialIsometry_triple]
    _=T := factorization T
lemma mul_partialIsometry_of_mul (T e : H →L[ℂ] H) (he : e*T=T) :
    e*partialIsometry T=partialIsometry T := by
  have h : ∀ x : initial T, e (initialMap T x)=initialMap T x := by
    intro x
    refine (absToInitial_dense T).induction_on x
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro y
    rw [initialMap_abs]
    exact congrArg (fun R : H →L[ℂ] H => R y) he
  ext x
  exact h ((initial T).orthogonalProjectionOnto x)
lemma leftSupport_le (T e : H →L[ℂ] H) (he : IsStarProjection e) (hT : e*T=T) :
    leftSupport T≤e := by
  apply ((isProjection_leftSupport T).le_iff_mul_eq_right he).mpr
  change e*(partialIsometry T*star (partialIsometry T))=_
  rw [←mul_assoc,mul_partialIsometry_of_mul T e hT]
  rfl
lemma abs_mul_of_mul (T e : H →L[ℂ] H) (hT : T*e=T) : CFC.abs T*e=CFC.abs T := by
  ext x
  have ht : T (e x-x)=0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg (fun R : H →L[ℂ] H => R x) hT)
  have ha : CFC.abs T (e x-x)=0 := by
    apply norm_eq_zero.mp
    rw [norm_abs_apply,ht,norm_zero]
  change CFC.abs T (e x)=CFC.abs T x
  exact sub_eq_zero.mp (by simpa only [map_sub] using ha)
lemma rightSupport_le (T e : H →L[ℂ] H) (he : IsStarProjection e) (hT : T*e=T) :
    rightSupport T≤e := by
  have hs : star (CFC.abs T)=CFC.abs T := (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg T)).star_eq
  have hea : e*CFC.abs T=CFC.abs T := by
    simpa only [star_mul,hs,he.isSelfAdjoint.star_eq] using congrArg star (abs_mul_of_mul T e hT)
  have hfix : ∀ x : initial T, e x=x := by
    intro x
    refine (absToInitial_dense T).induction_on x
      (isClosed_eq (e.continuous.comp continuous_subtype_val) continuous_subtype_val) ?_
    intro y
    exact congrArg (fun R : H →L[ℂ] H => R y) hea
  apply ((isProjection_rightSupport T).le_iff_mul_eq_right he).mpr
  ext x
  exact hfix ⟨(initial T).starProjection x,(initial T).starProjection_apply_mem x⟩
lemma leftSupport_mem (M : VonNeumannAlgebra H) {T : H →L[ℂ] H} (hT : T∈M) :
    leftSupport T∈M :=
  M.mul_mem (partialIsometry_mem_vonNeumann M hT) (M.star_mem' (partialIsometry_mem_vonNeumann M hT))
lemma rightSupport_mem (M : VonNeumannAlgebra H) {T : H →L[ℂ] H} (hT : T∈M) :
    rightSupport T∈M := by
  rw [rightSupport,←partialIsometry_initial]
  exact M.mul_mem (M.star_mem' (partialIsometry_mem_vonNeumann M hT)) (partialIsometry_mem_vonNeumann M hT)
lemma trace_supports (τ : (H →L[ℂ] H) →ₗ[ℂ] ℂ) (M : VonNeumannAlgebra H)
    (hτ : ∀ a∈M, ∀ b∈M, τ (a*b)=τ (b*a)) {T : H →L[ℂ] H} (hT : T∈M) :
    τ (rightSupport T)=τ (leftSupport T) := by
  rw [rightSupport,←partialIsometry_initial,leftSupport]
  exact hτ _ (M.star_mem' (partialIsometry_mem_vonNeumann M hT)) _ (partialIsometry_mem_vonNeumann M hT)
end Kadison.Polar
end
end
end
end OAI
-- FactorCorner
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder Topology
namespace Kadison.FactorCorner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def supportSpace (M : VonNeumannAlgebra H) (e : H →L[ℂ] H) : Submodule ℂ H :=
  (Submodule.span ℂ {x | ∃ a∈M, ∃ ξ : H, a (e ξ)=x}).topologicalClosure
instance (M : VonNeumannAlgebra H) (e : H →L[ℂ] H) : CompleteSpace (supportSpace M e) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe
lemma generator_mem (M : VonNeumannAlgebra H) (e : H →L[ℂ] H)
    {a : H →L[ℂ] H} (ha : a∈M) (ξ : H) : a (e ξ)∈supportSpace M e :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a,ha,ξ,rfl⟩)
lemma supportSpace_invariant (M : VonNeumannAlgebra H) (e B : H →L[ℂ] H)
    (hB : ∀ a∈M, ∀ ξ : H, B (a (e ξ))∈supportSpace M e) :
    ∀ x∈supportSpace M e, B x∈supportSpace M e := by
  intro x hx
  apply closure_minimal (t := {x | B x∈supportSpace M e}) ?_
    ((Submodule.isClosed_topologicalClosure _).preimage B.continuous) hx
  exact (Submodule.span_le.mpr (by rintro y ⟨a,ha,ξ,rfl⟩; exact hB a ha ξ) :
    Submodule.span ℂ {x | ∃ a∈M, ∃ ξ : H, a (e ξ)=x} ≤ (supportSpace M e).comap B.toLinearMap)
lemma invariant_of_mem (M : VonNeumannAlgebra H) (e : H →L[ℂ] H)
    {B : H →L[ℂ] H} (hB : B∈M) :
    ∀ x∈supportSpace M e, B x∈supportSpace M e := by
  apply supportSpace_invariant
  intro a ha ξ
  exact generator_mem M e (M.mul_mem hB ha) ξ
lemma invariant_of_commutant (M : VonNeumannAlgebra H) {e B : H →L[ℂ] H}
    (he : e∈M) (hB : B∈Set.centralizer (M : Set (H →L[ℂ] H))) :
    ∀ x∈supportSpace M e, B x∈supportSpace M e := by
  apply supportSpace_invariant
  intro a ha ξ
  have hba : B*a=a*B := (hB a ha).symm
  have hbe : B*e=e*B := (hB e he).symm
  change B (a (e ξ))∈supportSpace M e
  rw [show B (a (e ξ))=a (B (e ξ)) from congrArg (fun T : H →L[ℂ] H => T (e ξ)) hba,
    show B (e ξ)=e (B ξ) from congrArg (fun T : H →L[ℂ] H => T ξ) hbe]
  exact generator_mem M e ha (B ξ)
lemma projection_commutant (M : VonNeumannAlgebra H) (e : H →L[ℂ] H) :
    (supportSpace M e).starProjection∈Set.centralizer (M : Set (H →L[ℂ] H)) := by
  intro a ha
  exact (projection_commutes_of_invariant _ a (invariant_of_mem M e ha)
    (invariant_of_mem M e (M.star_mem' ha))).symm
lemma projection_mem (M : VonNeumannAlgebra H) {e : H →L[ℂ] H} (he : e∈M) :
    (supportSpace M e).starProjection∈M := by
  change (supportSpace M e).starProjection∈M.carrier
  rw [←M.centralizer_centralizer']
  intro a ha
  have hsa : star a∈Set.centralizer (M : Set (H →L[ℂ] H)) := by
    intro b hb
    simpa only [star_mul,star_star] using congrArg star (ha (star b) (M.star_mem' hb)).symm
  exact (projection_commutes_of_invariant _ a (invariant_of_commutant M he ha)
    (invariant_of_commutant M he hsa)).symm
def IsFactor (M : VonNeumannAlgebra H) : Prop :=
  ∀ z∈M, z∈Set.centralizer (M : Set (H →L[ℂ] H)) → ∃ c : ℂ, z=c • (1 : H →L[ℂ] H)
lemma centralSupport_eq_one (M : VonNeumannAlgebra H) (hf : IsFactor M)
    {e : H →L[ℂ] H} (he : e∈M) (hne : e≠0) :
    (supportSpace M e).starProjection=1 := by
  obtain ⟨c,hc⟩ := hf _ (projection_mem M he) (projection_commutant M e)
  have hex : ∃ ξ : H, e ξ≠0 := by
    by_contra! h
    apply hne
    ext ξ
    exact h ξ
  obtain ⟨ξ,hξ⟩ := hex
  have hg : e ξ∈supportSpace M e := by simpa using generator_mem M e M.one_mem ξ
  have hfix := Submodule.starProjection_eq_self_iff.mpr hg
  rw [hc] at hfix
  change c • e ξ=e ξ at hfix
  have hzero : (c-1) • e ξ=0 := by rw [sub_smul,one_smul,hfix,sub_self]
  have hcone : c=1 := sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hξ)
  rw [hc,hcone,one_smul]
theorem exists_nonzero_corner (M : VonNeumannAlgebra H) (hf : IsFactor M)
    {e f : H →L[ℂ] H} (he : e∈M) (hee : e≠0) (hff : f≠0) :
    ∃ a∈M, f*a*e≠0 := by
  by_contra! h
  have hz : ∀ x∈supportSpace M e, f x=0 := by
    intro x hx
    apply closure_minimal (t := {x | f x=0}) ?_
      (isClosed_eq f.continuous continuous_const) hx
    have hspan : Submodule.span ℂ {x | ∃ a∈M, ∃ ξ : H, a (e ξ)=x} ≤ LinearMap.ker f.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro y ⟨a,ha,ξ,rfl⟩
      exact congrArg (fun T : H →L[ℂ] H => T ξ) (h a ha)
    exact hspan
  apply hff
  ext x
  have hm := (supportSpace M e).starProjection_apply_mem x
  rw [centralSupport_eq_one M hf he hee] at hm
  exact hz x hm
theorem exists_linking_partialIsometry (M : VonNeumannAlgebra H) (hf : IsFactor M)
    {e f : H →L[ℂ] H} (he : e∈M) (hfM : f∈M)
    (hpe : IsStarProjection e) (hpf : IsStarProjection f) (hne : e≠0) (hnf : f≠0) :
    ∃ v∈M, v≠0 ∧ v*star v*v=v ∧ star v*v≤e ∧ v*star v≤f := by
  obtain ⟨a,ha,hna⟩ := exists_nonzero_corner M hf he hne hnf
  let x := f*a*e
  have hx : x∈M := M.mul_mem (M.mul_mem hfM ha) he
  have hfx : f*x=x := by dsimp only [x]; rw [←mul_assoc,←mul_assoc,hpf.isIdempotentElem.eq]
  have hxe : x*e=x := by dsimp only [x]; rw [mul_assoc,hpe.isIdempotentElem.eq]
  refine ⟨Polar.partialIsometry x,Polar.partialIsometry_mem_vonNeumann M hx,?_,
    Polar.partialIsometry_triple x,?_,?_⟩
  · intro hzero
    apply hna
    have hfact := Polar.factorization x
    rw [hzero,zero_mul] at hfact
    exact hfact.symm
  · rw [Polar.partialIsometry_initial]
    exact Polar.rightSupport_le x e hpe hxe
  · exact Polar.leftSupport_le x f hpf hfx
end Kadison.FactorCorner
end
end
end
end OAI
-- PartialIsometryOrder
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology
open Filter
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
structure Link (M : VonNeumannAlgebra H) (e f : H →L[ℂ] H) where
  val : H →L[ℂ] H
  mem : val∈M
  triple : val*star val*val=val
  source_le : star val*val≤e
  target_le : val*star val≤f
namespace Link
variable {M : VonNeumannAlgebra H} {e f : H →L[ℂ] H}
lemma ext {v w : Link M e f} (h : v.val=w.val) : v=w := by
  cases v; cases w; cases h; rfl
def initial (v : Link M e f) : H →L[ℂ] H := star v.val*v.val
def final (v : Link M e f) : H →L[ℂ] H := v.val*star v.val
lemma initial_projection (v : Link M e f) : IsStarProjection v.initial := by
  constructor
  · change (star v.val*v.val)*(star v.val*v.val)=star v.val*v.val
    calc
      _=star v.val*(v.val*star v.val*v.val) := by noncomm_ring
      _=star v.val*v.val := by rw [v.triple]
  · exact IsSelfAdjoint.star_mul_self v.val
lemma final_projection (v : Link M e f) : IsStarProjection v.final := by
  constructor
  · change (v.val*star v.val)*(v.val*star v.val)=v.val*star v.val
    calc
      _=(v.val*star v.val*v.val)*star v.val := by noncomm_ring
      _=v.val*star v.val := by rw [v.triple]
  · exact IsSelfAdjoint.mul_star_self v.val
lemma mul_initial (v : Link M e f) : v.val*v.initial=v.val := by
  rw [initial,←mul_assoc,v.triple]
lemma final_mul (v : Link M e f) : v.final*v.val=v.val := v.triple
lemma norm_le_one (v : Link M e f) : ‖v.val‖≤1 := by
  have h := (v.initial_projection).norm_le v.initial
  change ‖star v.val*v.val‖≤1 at h
  rw [CStarRing.norm_star_mul_self] at h
  nlinarith [norm_nonneg v.val]
lemma mul_source (v : Link M e f) (he : IsStarProjection e) : v.val*e=v.val := by
  have h := (v.initial_projection.le_iff_mul_eq_left he).mp v.source_le
  calc
    _=(v.val*v.initial)*e := by rw [v.mul_initial]
    _=v.val := by rw [mul_assoc,h,v.mul_initial]
lemma target_mul (v : Link M e f) (hf : IsStarProjection f) : f*v.val=v.val := by
  have h := (v.final_projection.le_iff_mul_eq_right hf).mp v.target_le
  calc
    _=f*(v.final*v.val) := by rw [v.final_mul]
    _=v.val := by rw [←mul_assoc,h,v.final_mul]
instance : PartialOrder (Link M e f) where
  le v w := v.initial≤w.initial ∧ w.val*v.initial=v.val
  le_refl v := ⟨le_rfl,v.mul_initial⟩
  le_trans v w u hvw hwu := by
    refine ⟨hvw.1.trans hwu.1,?_⟩
    have h := (v.initial_projection.le_iff_mul_eq_right w.initial_projection).mp hvw.1
    calc
      _=u.val*(w.initial*v.initial) := by rw [h]
      _=v.val := by rw [←mul_assoc,hwu.2,hvw.2]
  le_antisymm v w hvw hwv := by
    apply ext
    have h := le_antisymm hvw.1 hwv.1
    calc
      v.val=w.val*v.initial := hvw.2.symm
      _=w.val := by rw [h,w.mul_initial]
lemma le_def (v w : Link M e f) : v≤w ↔ v.initial≤w.initial ∧ w.val*v.initial=v.val := Iff.rfl
end Link
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- OrthogonalLinkFamily
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (e f : H →L[ℂ] H)
def OrthogonalLinks (S : Set (Link M e f)) : Prop :=
  S.Pairwise (fun v w => star v.val*w.val=0)
lemma exists_maximal_orthogonalLinks :
    ∃ S : Set (Link M e f),Maximal (OrthogonalLinks M e f) S := by
  apply zorn_subset
  intro c hc hchain
  refine ⟨⋃₀ c,?_,fun s hs => Set.subset_sUnion_of_mem hs⟩
  intro v hv w hw hne
  obtain ⟨s,hs,hvs⟩ := hv
  obtain ⟨t,ht,hwt⟩ := hw
  rcases hchain.total hs ht with hst|hts
  · exact hc ht (hst hvs) hwt hne
  · exact hc hs hvs (hts hwt) hne
def familySpace (S : Set (Link M e f)) : Submodule ℂ H :=
  (Submodule.span ℂ {x : H | ∃ v∈S,∃ ξ : H,v.val ξ=x}).topologicalClosure
instance (S : Set (Link M e f)) : CompleteSpace (familySpace M e f S) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe
lemma familySpace_generator (S : Set (Link M e f)) {v : Link M e f} (hv : v∈S) (ξ : H) :
    v.val ξ∈familySpace M e f S :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v,hv,ξ,rfl⟩)
lemma familySpace_invariant (S : Set (Link M e f)) {a : H →L[ℂ] H}
    (ha : a∈Set.centralizer (M : Set (H →L[ℂ] H))) :
    ∀ x∈familySpace M e f S,a x∈familySpace M e f S := by
  intro x hx
  apply closure_minimal (t:={x | a x∈familySpace M e f S}) ?_
    ((Submodule.isClosed_topologicalClosure _).preimage a.continuous) hx
  change Submodule.span ℂ {x : H | ∃ v∈S,∃ ξ : H,v.val ξ=x} ≤
    (familySpace M e f S).comap a.toLinearMap
  apply Submodule.span_le.mpr
  rintro y ⟨v,hv,ξ,rfl⟩
  have he : a (v.val ξ)=v.val (a ξ) :=
    congrArg (fun T : H →L[ℂ] H => T ξ) (ha v.val v.mem).symm
  change a (v.val ξ)∈familySpace M e f S
  rw [he]
  exact familySpace_generator M e f S hv _
lemma familySpace_projection_mem (S : Set (Link M e f)) :
    (familySpace M e f S).starProjection∈M := by
  change (familySpace M e f S).starProjection∈M.carrier
  rw [←M.centralizer_centralizer']
  intro a ha
  have hsa : star a∈Set.centralizer (M : Set (H →L[ℂ] H)) := by
    intro b hb
    simpa only [star_mul,star_star] using congrArg star (ha (star b) (M.star_mem' hb)).symm
  exact (projection_commutes_of_invariant _ a (familySpace_invariant M e f S ha)
    (familySpace_invariant M e f S hsa)).symm
lemma familySpace_projection_mul (S : Set (Link M e f)) {v : Link M e f} (hv : v∈S) :
    (familySpace M e f S).starProjection*v.val=v.val := by
  ext ξ
  exact Submodule.starProjection_eq_self_iff.mpr (familySpace_generator M e f S hv ξ)
lemma familySpace_target_mul (S : Set (Link M e f)) (hf : IsStarProjection f) :
    f*(familySpace M e f S).starProjection=(familySpace M e f S).starProjection := by
  have hfix : ∀ x∈familySpace M e f S,f x=x := by
    intro x hx
    apply closure_minimal (t:={x | f x=x}) ?_
      (isClosed_eq f.continuous continuous_id) hx
    have hspan : Submodule.span ℂ {x : H | ∃ v∈S,∃ ξ : H,v.val ξ=x} ≤
        LinearMap.ker (f-1).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro y ⟨v,hv,ξ,rfl⟩
      change f (v.val ξ)-v.val ξ=0
      rw [show f (v.val ξ)=v.val ξ from congrArg (fun T : H →L[ℂ] H => T ξ) (v.target_mul hf),sub_self]
    intro y hy
    have he := hspan hy
    exact sub_eq_zero.mp he
  ext x
  exact hfix _ ((familySpace M e f S).starProjection_apply_mem x)
theorem maximal_family_spans (hM : FactorCorner.IsFactor M)
    (heM : e∈M) (hfM : f∈M) (he : IsStarProjection e) (hf : IsStarProjection f) (hne : e≠0)
    (S : Set (Link M e f)) (hS : Maximal (OrthogonalLinks M e f) S) :
    (familySpace M e f S).starProjection=f := by
  let q := (familySpace M e f S).starProjection
  have hq : IsStarProjection q := isStarProjection_starProjection
  have hqM : q∈M := familySpace_projection_mem M e f S
  have hfq : f*q=q := familySpace_target_mul M e f S hf
  have hqf : q*f=q := by simpa only [star_mul,hq.isSelfAdjoint.star_eq,hf.isSelfAdjoint.star_eq] using congrArg star hfq
  have hr : IsStarProjection (f-q) := hq.sub_of_mul_eq_left hf hqf
  by_contra hqne
  have hrne : f-q≠0 := by
    intro hz
    exact hqne (sub_eq_zero.mp hz).symm
  obtain ⟨w,hwM,hwne,hwtr,hwsrc,hwtgt⟩ :=
    FactorCorner.exists_linking_partialIsometry M hM heM (M.sub_mem hfM hqM) he hr hne hrne
  let w' : Link M e (f-q) := ⟨w,hwM,hwtr,hwsrc,hwtgt⟩
  have hrw : (f-q)*w=w := w'.target_mul hr
  have hwf : w*star w≤f := hwtgt.trans (sub_le_self _ hq.nonneg)
  let v : Link M e f := ⟨w,hwM,hwtr,hwsrc,hwf⟩
  have hvorth (u : Link M e f) (hu : u∈S) : star u.val*w=0 := by
    have hqu : q*u.val=u.val := familySpace_projection_mul M e f S hu
    have hsuq : star u.val*q=star u.val := by
      simpa only [star_mul,hq.isSelfAdjoint.star_eq] using congrArg star hqu
    have huf : star u.val*f=star u.val := by
      simpa only [star_mul,hf.isSelfAdjoint.star_eq] using congrArg star (u.target_mul hf)
    calc
      _=star u.val*((f-q)*w) := by rw [hrw]
      _=0 := by rw [←mul_assoc,mul_sub,huf,hsuq,sub_self,zero_mul]
  have hins : OrthogonalLinks M e f (insert v S) := by
    intro a ha b hb hne'
    rcases ha with rfl|ha <;> rcases hb with rfl|hb
    · exact (hne' rfl).elim
    · simpa only [star_mul,star_star,star_zero] using congrArg star (hvorth b hb)
    · exact hvorth a ha
    · exact hS.1 ha hb hne'
  have hvS : v∈S := hS.2 hins (Set.subset_insert v S) (Set.mem_insert v S)
  have hqw : q*w=w := familySpace_projection_mul M e f S hvS
  have hqr : q*(f-q)=0 := by rw [mul_sub,hqf,hq.isIdempotentElem.eq,sub_self]
  have : q*w=0 := by calc
    _=q*((f-q)*w) := by rw [hrw]
    _=0 := by rw [←mul_assoc,hqr,zero_mul]
  exact hwne (hqw.symm.trans this)
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- OrthogonalLinkSums
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology
open Filter
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (e f : H →L[ℂ] H)
variable (S : Set (Link M e f)) (hS : OrthogonalLinks M e f S)
def finiteProjection (s : Finset S) : H →L[ℂ] H := ∑ v∈s,v.val.final
include hS
lemma family_cross {v w : S} (hne : v≠w) : star v.val.val*w.val.val=0 :=
  hS v.property w.property (fun h => hne (Subtype.ext h))
lemma family_final_cross {v w : S} (hne : v≠w) : v.val.final*w.val.final=0 := by
  change (v.val.val*star v.val.val)*(w.val.val*star w.val.val)=0
  calc
    _=v.val.val*(star v.val.val*w.val.val)*star w.val.val := by noncomm_ring
    _=0 := by rw [family_cross M e f S hS hne,mul_zero,zero_mul]
lemma finiteProjection_projection (s : Finset S) : IsStarProjection (finiteProjection M e f S s) := by
  classical
  constructor
  · change (∑ v∈s,v.val.final)*(∑ v∈s,v.val.final)=∑ v∈s,v.val.final
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mul_sum,Finset.sum_eq_single_of_mem v hv]
    · exact v.val.final_projection.isIdempotentElem.eq
    · intro w hw hne
      exact family_final_cross M e f S hS hne.symm
  · change star (∑ v∈s,v.val.final)=∑ v∈s,v.val.final
    rw [star_sum]
    exact Finset.sum_congr rfl (fun v hv => v.val.final_projection.isSelfAdjoint.star_eq)
lemma finiteProjection_norm_le (s : Finset S) : ‖finiteProjection M e f S s‖≤1 :=
  (finiteProjection_projection M e f S hS s).norm_le _
omit hS in
lemma finiteProjection_mem (s : Finset S) : finiteProjection M e f S s∈M :=
  M.sum_mem (fun v _ => M.mul_mem v.val.mem (M.star_mem' v.val.mem))
lemma finiteProjection_mul_val (s : Finset S) {v : S} (hv : v∈s) :
    finiteProjection M e f S s*v.val.val=v.val.val := by
  classical
  rw [finiteProjection,Finset.sum_mul,Finset.sum_eq_single_of_mem v hv]
  · exact v.val.final_mul
  · intro w hw hne
    change (w.val.val*star w.val.val)*v.val.val=0
    rw [mul_assoc,family_cross M e f S hS hne,mul_zero]
omit hS in
lemma finiteProjection_target (s : Finset S) (hf : IsStarProjection f) :
    finiteProjection M e f S s*f=finiteProjection M e f S s := by
  rw [finiteProjection,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  exact (v.val.final_projection.le_iff_mul_eq_left hf).mp v.val.target_le
lemma finiteProjection_tendsto_generator (v : S) (x : H) :
    Tendsto (fun s : Finset S => finiteProjection M e f S s (v.val.val x)) atTop
      (𝓝 (v.val.val x)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({v}:Finset S)] with s hs
  exact (congrArg (fun T : H →L[ℂ] H => T x)
    (finiteProjection_mul_val M e f S hS s (hs (by simp)))).symm
lemma finiteProjection_tendsto_space {x : H} (hx : x∈familySpace M e f S) :
    Tendsto (fun s : Finset S => finiteProjection M e f S s x) atTop (𝓝 x) := by
  have hspan : ∀ y∈Submodule.span ℂ {x : H | ∃ v∈S,∃ ξ : H,v.val ξ=x},
      Tendsto (fun s : Finset S => finiteProjection M e f S s y) atTop (𝓝 y) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v,hv,ξ,rfl⟩ := hy
      exact finiteProjection_tendsto_generator M e f S hS ⟨v,hv⟩ ξ
    | zero => simpa only [map_zero] using (tendsto_const_nhds (x:=(0:H)) (f:=atTop (α:=Finset S)))
    | add x y hx hy hxlim hylim =>
      simpa only [map_add] using hxlim.add hylim
    | smul c x hx hxlim =>
      simpa only [map_smul] using hxlim.const_smul c
  have hequi : Equicontinuous (fun s : Finset S => fun x : H => finiteProjection M e f S s x) :=
    (LipschitzWith.uniformEquicontinuous _ 1 (fun s =>
      ContinuousLinearMap.lipschitzWith_of_opNorm_le (finiteProjection_norm_le M e f S hS s))).equicontinuous
  exact (hequi x).tendsto_of_mem_closure
    (continuous_id.continuousAt.mono_left inf_le_left) hspan hx
theorem finiteProjection_tendsto (hf : IsStarProjection f)
    (hspan : (familySpace M e f S).starProjection=f) (x : H) :
    Tendsto (fun s : Finset S => finiteProjection M e f S s x) atTop (𝓝 (f x)) := by
  have hx : f x∈familySpace M e f S := by
    simpa only [hspan] using (familySpace M e f S).starProjection_apply_mem x
  have ht := finiteProjection_tendsto_space M e f S hS hx
  have he (s : Finset S) : finiteProjection M e f S s (f x)=finiteProjection M e f S s x :=
    congrArg (fun T : H →L[ℂ] H => T x) (finiteProjection_target M e f S s hf)
  simpa only [he] using ht
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- BiprodLinkColumn
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology
open Filter
namespace Kadison.BiprodLinkColumn
open HilbertBiprod PartialIsometryOrder HilbertFiniteMaps
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable (N : VonNeumannAlgebra (Space H G))
abbrev Intertwiner := Link N (right (H:=H) (G:=G)) left
omit [CompleteSpace H] [CompleteSpace G] in
lemma inl_norm_le : ‖inlL (H:=H) (G:=G)‖≤1 :=
  (inl (H:=H) (G:=G)).norm_toContinuousLinearMap_le
omit [CompleteSpace H] [CompleteSpace G] in
lemma inr_norm_le : ‖inrL (H:=H) (G:=G)‖≤1 :=
  (inr (H:=H) (G:=G)).norm_toContinuousLinearMap_le
def component (v : Intertwiner N) : H →L[ℂ] G :=
  (inrL (H:=H) (G:=G)).adjoint.comp (v.val.adjoint.comp inlL)
lemma component_adjoint (v : Intertwiner N) :
    (component N v).adjoint=(inlL (H:=H) (G:=G)).adjoint.comp (v.val.comp inrL) := by
  simp only [component,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]
lemma source_adjoint (v : Intertwiner N) :
    (right (H:=H) (G:=G)).comp v.val.adjoint=v.val.adjoint := by
  have hv : v.val.comp (right (H:=H) (G:=G))=v.val := by
    simpa only [ContinuousLinearMap.mul_def] using v.mul_source right_projection
  have h := congrArg (fun T : Space H G →L[ℂ] Space H G => T.adjoint) hv
  rw [ContinuousLinearMap.adjoint_comp] at h
  have hr : (right (H:=H) (G:=G)).adjoint=right := right_projection.isSelfAdjoint.star_eq
  simpa only [hr] using h
lemma inr_component (v : Intertwiner N) :
    (inrL (H:=H) (G:=G)).comp (component N v)=v.val.adjoint.comp inlL := by
  rw [component,←ContinuousLinearMap.comp_assoc,inr_adjoint,
    ←ContinuousLinearMap.comp_assoc,source_adjoint N v]
lemma component_square (v : Intertwiner N) :
    (component N v).adjoint.comp (component N v)=
      (inlL (H:=H) (G:=G)).adjoint.comp (v.final.comp inlL) := by
  rw [component_adjoint,ContinuousLinearMap.comp_assoc,ContinuousLinearMap.comp_assoc,
    inr_component]
  rfl
variable (S : Set (Intertwiner N)) (hS : OrthogonalLinks N right left S)
def finiteColumn (s : Finset S) : H →L[ℂ] Copies G s :=
  column s (fun v => component N v.val.val)
def compression (s : Finset S) : H →L[ℂ] H :=
  (inlL (H:=H) (G:=G)).adjoint.comp ((finiteProjection N right left S s).comp inlL)
lemma column_square (s : Finset S) :
    (finiteColumn N S s).adjoint.comp (finiteColumn N S s)=compression N S s := by
  classical
  rw [finiteColumn,adjoint_column_comp]
  simp only [component_square]
  ext x
  simp [compression,finiteProjection,ContinuousLinearMap.comp_apply]
  exact Finset.sum_attach s (fun v => (inlL (H:=H) (G:=G)).adjoint (v.val.final (inlL x)))
include hS
lemma compression_norm_le (s : Finset S) : ‖compression N S s‖≤1 := by
  calc
    _≤‖(inlL (H:=H) (G:=G)).adjoint‖*
        (‖finiteProjection N right left S s‖*‖inlL (H:=H) (G:=G)‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _≤1*(1*1) := mul_le_mul (by simpa only [ContinuousLinearMap.adjoint.norm_map] using inl_norm_le (H:=H) (G:=G))
      (mul_le_mul (finiteProjection_norm_le N right left S hS s) (inl_norm_le (H:=H) (G:=G))
        (norm_nonneg (inlL (H:=H) (G:=G))) (by norm_num))
      (mul_nonneg (norm_nonneg (finiteProjection N right left S s)) (norm_nonneg (inlL (H:=H) (G:=G)))) (by norm_num)
    _=1 := by norm_num
lemma column_norm_le (s : Finset S) : ‖finiteColumn N S s‖≤1 := by
  have h := compression_norm_le N S hS s
  rw [←column_square N S s,ContinuousLinearMap.norm_adjoint_comp_self] at h
  nlinarith [norm_nonneg (finiteColumn N S s)]
lemma compression_tendsto (hspan : (familySpace N right left S).starProjection=left) (x : H) :
    Tendsto (fun s : Finset S => compression N S s x) atTop (𝓝 x) := by
  have h := (inlL (H:=H) (G:=G)).adjoint.continuous.tendsto
    (left (inlL (H:=H) (G:=G) x))
  have ht := h.comp (finiteProjection_tendsto N right left S hS left_projection hspan (inlL x))
  have he : (inlL (H:=H) (G:=G)).adjoint (left (inlL x))=x := by
    rw [adjoint_inlL]
    rfl
  rw [he] at ht
  exact ht
omit hS
lemma component_intertwines {A : Type*} [CStarAlgebra A]
    (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ψ : A →⋆ₐ[ℂ] (G →L[ℂ] G))
    (v : Intertwiner N) (a : A)
    (hv : block (φ a) (ψ a)*star v.val=star v.val*block (φ a) (ψ a)) :
    (component N v).comp (φ a)=(ψ a).comp (component N v) := by
  ext x
  have h := congrArg (fun T : Space H G →L[ℂ] Space H G => (T (inlL x)).ofLp.2) hv
  simpa only [component,ContinuousLinearMap.comp_apply,adjoint_inrL,WithLp.sndL_apply,
    mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,block_apply,
    inlL_apply,WithLp.ofLp_toLp,WithLp.snd,map_zero] using h.symm
end Kadison.BiprodLinkColumn
end
end
end
end OAI
-- ProjectionChains
namespace OAI
noncomputable section
section
noncomputable section
open Filter ContinuousLinearMapWOT
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.ProjectionChains
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem monotone_ultralimit [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (ω : Ultrafilter ι) (hω : (ω : Filter ι)≤atTop)
    (P : ι → H →L[ℂ] H) (hp : ∀ i, IsStarProjection (P i)) (hmono : Monotone P) :
    ∃ W : H →L[ℂ] H, IsStarProjection W ∧ (∀ i, P i≤W) ∧
      Tendsto (fun i => ofCLM (P i)) (ω : Filter ι) (𝓝 (ofCLM W)) ∧
      ∀ Q : H →L[ℂ] H, IsStarProjection Q → (∀ i, P i≤Q) → W≤Q := by
  obtain ⟨W,_,hlim⟩ := WeakOperatorLimit.exists_ultralimit ω P 1 zero_le_one
    (fun i => (hp i).norm_le (P i))
  have hWot : Tendsto (fun i => ofCLM (P i)) (ω : Filter ι) (𝓝 (ofCLM W)) := by
    apply tendsto_iff_forall_inner_apply_tendsto.mpr
    intro x y
    simpa only [RCLike.star_def,inner_conj_symm,ofCLM_apply] using (hlim x y).star
  have hself : IsSelfAdjoint W := by
    have heq : star (ofCLM W)=ofCLM W := tendsto_nhds_unique hWot.star
      (hWot.congr' (Filter.Eventually.of_forall fun i => by
        change ofCLM (P i)=star (ofCLM (P i))
        apply toCLM_injective
        exact (hp i).isSelfAdjoint.star_eq.symm))
    exact congrArg toCLM heq
  have hWP : ∀ i, W*P i=P i := by
    intro i
    apply WeakOperatorLimit.right_eq hlim
    apply ((eventually_ge_atTop i).filter_mono hω).mono
    intro j hij
    exact ((hp i).le_iff_mul_eq_right (hp j)).mp (hmono hij)
  have hWsq : W*W=W := by
    have hh := WeakOperatorLimit.intertwine hlim 1 W (Filter.Eventually.of_forall
      fun i => by simpa only [mul_one] using (hWP i).symm)
    simpa only [mul_one] using hh.symm
  have hproj : IsStarProjection W := ⟨hWsq,hself⟩
  refine ⟨W,hproj,fun i => ((hp i).le_iff_mul_eq_right hproj).mpr (hWP i),hWot,?_⟩
  intro Q hQ hPQ
  have hh := WeakOperatorLimit.intertwine hlim Q 1 (Filter.Eventually.of_forall
    fun i => by simpa only [one_mul] using ((hp i).le_iff_mul_eq_left hQ).mp (hPQ i))
  apply (hproj.le_iff_mul_eq_left hQ).mpr
  simpa only [one_mul] using hh
variable (M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) →ₚ[ℂ] ℂ)
variable (e : H →L[ℂ] H) (t : ℝ)
abbrev TraceCut := {p : H →L[ℂ] H // p∈M ∧ IsStarProjection p ∧ p≤e ∧ (τ p).re≤t}
theorem cut_chain_upper (he : IsStarProjection e)
    (hτ : Continuous (fun T : H →WOT[ℂ] H => (τ T.toCLM).re))
    (c : Set (TraceCut M τ e t)) (hc : IsChain (·≤·) c) (hne : c.Nonempty) : BddAbove c := by
  let : Nonempty c := hne.to_subtype
  let : IsDirectedOrder c := hc.directedOn.isDirectedOrder
  let ω : Ultrafilter c := Ultrafilter.of atTop
  have hω : (ω : Filter c)≤atTop := Ultrafilter.of_le atTop
  let P : c → H →L[ℂ] H := fun v => v.val.val
  obtain ⟨W,hW,hPW,hlim,hLeast⟩ := monotone_ultralimit ω hω P (fun i => i.val.property.2.1)
    (fun _ _ h => h)
  have hscalar : ∀ x y, Tendsto (fun i => inner ℂ (P i x) y) (ω : Filter c)
      (𝓝 (inner ℂ (W x) y)) := by
    intro x y
    have h := tendsto_iff_forall_inner_apply_tendsto.mp hlim x y
    simpa only [RCLike.star_def,inner_conj_symm,ofCLM_apply] using h.star
  have hWM : W∈M := WeakOperatorLimit.mem_vonNeumann hscalar M
    (Filter.Eventually.of_forall fun i => i.val.property.1)
  have hWe : W≤e := hLeast e he (fun i => i.val.property.2.2.1)
  have htrace : (τ W).re≤t := le_of_tendsto ((hτ.tendsto (ofCLM W)).comp hlim)
    (Filter.Eventually.of_forall fun i : c => i.val.property.2.2.2)
  refine ⟨⟨W,hWM,hW,hWe,htrace⟩,?_⟩
  intro p hp
  exact hPW ⟨p,hp⟩
end Kadison.ProjectionChains
end
end
end
end OAI
-- DiffuseProjection
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.DiffuseProjection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def HasNoMinimalProjections (M : VonNeumannAlgebra H) : Prop :=
  ∀ p∈M, IsStarProjection p → p≠0 →
    ∃ q∈M, IsStarProjection q ∧ q≠0 ∧ q≠p ∧ q≤p
variable (M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) →ₚ[ℂ] ℂ)
variable (hM : HasNoMinimalProjections M)
include hM
lemma exists_half {p : H →L[ℂ] H} (hpM : p∈M) (hp : IsStarProjection p) (hpn : p≠0) :
    ∃ q∈M, IsStarProjection q ∧ q≠0 ∧ q≤p ∧ (τ q).re≤(τ p).re/2 := by
  obtain ⟨q,hqM,hq,hqn,hqp,hqle⟩ := hM p hpM hp hpn
  by_cases hsmall : (τ q).re≤(τ p).re/2
  · exact ⟨q,hqM,hq,hqn,hqle,hsmall⟩
  · have hr : IsStarProjection (p-q) := hq.sub_of_mul_eq_left hp
      ((hq.le_iff_mul_eq_left hp).mp hqle)
    refine ⟨p-q,M.sub_mem hpM hqM,hr,?_,?_,?_⟩
    · exact fun h => hqp (sub_eq_zero.mp h).symm
    · exact sub_le_self p hq.nonneg
    · rw [map_sub,Complex.sub_re]
      linarith
lemma exists_geometric {p : H →L[ℂ] H} (hpM : p∈M) (hp : IsStarProjection p) (hpn : p≠0)
    (n : ℕ) : ∃ q∈M, IsStarProjection q ∧ q≠0 ∧ q≤p ∧ (τ q).re≤(1/2:ℝ)^n*(τ p).re := by
  induction n with
  | zero => exact ⟨p,hpM,hp,hpn,le_rfl,by simp⟩
  | succ n ih =>
    obtain ⟨q,hqM,hq,hqn,hqle,hqtrace⟩ := ih
    obtain ⟨r,hrM,hr,hrn,hrle,hrtrace⟩ := exists_half M τ hM hqM hq hqn
    refine ⟨r,hrM,hr,hrn,hrle.trans hqle,?_⟩
    rw [pow_succ]
    nlinarith
theorem exists_small {p : H →L[ℂ] H} (hpM : p∈M) (hp : IsStarProjection p) (hpn : p≠0)
    {ε : ℝ} (hε : 0<ε) : ∃ q∈M, IsStarProjection q ∧ q≠0 ∧ q≤p ∧ (τ q).re<ε := by
  have hlim : Tendsto (fun n : ℕ => (1/2:ℝ)^n*(τ p).re) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).mul_const (τ p).re
  obtain ⟨n,hn⟩ := (hlim.eventually_lt_const hε).exists
  obtain ⟨q,hqM,hq,hqn,hqle,hqtrace⟩ := exists_geometric M τ hM hpM hp hpn n
  exact ⟨q,hqM,hq,hqn,hqle,hqtrace.trans_lt hn⟩
theorem exists_prescribed_trace
    (hτ : Continuous (fun T : H →WOT[ℂ] H => (τ T.toCLM).re))
    {e : H →L[ℂ] H} (heM : e∈M) (he : IsStarProjection e)
    {t : ℝ} (ht : 0≤t) (hte : t≤(τ e).re) :
    ∃ p∈M, IsStarProjection p ∧ p≤e ∧ (τ p).re=t := by
  let p0 : ProjectionChains.TraceCut M τ e t :=
    ⟨0,M.zero_mem,IsStarProjection.zero _,he.nonneg,by simpa using ht⟩
  let : Nonempty (ProjectionChains.TraceCut M τ e t) := ⟨p0⟩
  obtain ⟨p,hmax⟩ := zorn_le_nonempty
    (ProjectionChains.cut_chain_upper M τ e t he hτ)
  have hpM := p.property.1
  have hp := p.property.2.1
  have hpe := p.property.2.2.1
  have hpt := p.property.2.2.2
  refine ⟨p.val,hpM,hp,hpe,?_⟩
  apply le_antisymm hpt
  by_contra! hlt
  have hres : IsStarProjection (e-p.val) := hp.sub_of_mul_eq_left he
    ((hp.le_iff_mul_eq_left he).mp hpe)
  have hresM : e-p.val∈M := M.sub_mem heM hpM
  have hresn : e-p.val≠0 := by
    intro hz
    have hpE := sub_eq_zero.mp hz
    rw [hpE] at hte
    exact (not_lt_of_ge hte) hlt
  obtain ⟨q,hqM,hq,hqn,hqle,hqtrace⟩ := exists_small M τ hM hresM hres hresn
    (sub_pos.mpr hlt)
  have hpq : p.val*q=0 := by
    have hqfix := (hq.le_iff_mul_eq_right hres).mp hqle
    have hpefix := (hp.le_iff_mul_eq_left he).mp hpe
    calc
      _=p.val*((e-p.val)*q) := by rw [hqfix]
      _=0 := by rw [←mul_assoc,mul_sub,hpefix,hp.isIdempotentElem.eq,sub_self,zero_mul]
  have hsumproj : IsStarProjection (p.val+q) := hp.add hq hpq
  have hsume : p.val+q≤e := by
    calc
      _≤p.val+(e-p.val) := add_le_add_right hqle _
      _=e := by abel
  have hsumtrace : (τ (p.val+q)).re≤t := by
    rw [map_add,Complex.add_re]
    linarith
  let r : ProjectionChains.TraceCut M τ e t :=
    ⟨p.val+q,M.add_mem hpM hqM,hsumproj,hsume,hsumtrace⟩
  have hpr : p≤r := le_add_of_nonneg_right hq.nonneg
  have heq : r=p := le_antisymm (hmax hpr) hpr
  have hval := congrArg Subtype.val heq
  change p.val+q=p.val at hval
  exact hqn (add_left_cancel (hval.trans (add_zero p.val).symm))
end Kadison.DiffuseProjection
end
end
end
end OAI
namespace OAI.Kadison
open scoped ComplexOrder InnerProductSpace
def TracedEstimate : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (M : VonNeumannAlgebra H) [Nontrivial M]
    (τ : M →ₚ[ℂ] ℂ),
    (∀ a b : M, τ (a*b) = τ (b*a)) →
    NormalGNS.BoundedWOTContinuous M τ →
    (∀ a : M, τ (star a*a) = 0 → a = 0) → τ 1 = 1 →
    FactorCorner.IsFactor M → DiffuseProjection.HasNoMinimalProjections M →
    ∀ (h : ℕ), 1 ≤ h → ∀ (Y : H →L[ℂ] H)
      (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H)), (∀ i j, X i j ∈ M) →
      ‖diagonalAmplification h Y * matrixOperator h X -
        matrixOperator h X * diagonalAmplification h Y‖ ≤
        (3122 * commutatorSeminorm M Y) * ‖matrixOperator h X‖

def Approximation : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (Y : H →L[ℂ] H),
    ∃ T : H →L[ℂ] H, T ∈ M.commutant ∧ ‖Y-T‖ ≤ 9368 * commutatorSeminorm M Y
end OAI.Kadison
theorem OAI.tensor_induction {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    {motive : TensorProduct R M N → Prop} (z : TensorProduct R M N)
    (tmul : ∀ x y, motive (TensorProduct.tmul R x y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa using tmul 0 0) tmul add

-- HilbertTensors
namespace OAI
noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
open scoped InnerProductSpace
open scoped TensorProduct
namespace Kadison
structure PreHilbert where
  carrier : Type
  [normed : NormedAddCommGroup carrier]
  [ipSpace : InnerProductSpace ℂ carrier]
instance (E : PreHilbert) : NormedAddCommGroup E.carrier := E.normed
instance (E : PreHilbert) : InnerProductSpace ℂ E.carrier := E.ipSpace
instance : CoeSort PreHilbert Type := ⟨PreHilbert.carrier⟩
namespace PreHilbert
abbrev scalar : PreHilbert := ⟨ℂ⟩
abbrev tensor (E F : PreHilbert) : PreHilbert := ⟨E ⊗[ℂ] F⟩
abbrev power (E : PreHilbert) : ℕ → PreHilbert
  | 0 => scalar
  | n + 1 => tensor E (power E n)
def pure (E : PreHilbert) : ∀ n, (Fin n → E) → power E n
  | 0, _ => (1 : ℂ)
  | n + 1, v => v 0 ⊗ₜ[ℂ] pure E n (Fin.tail v)
@[simp] theorem pure_zero (E : PreHilbert) (v : Fin 0 → E) :
    pure E 0 v = (1 : ℂ) := rfl
@[simp] theorem pure_succ (E : PreHilbert) (n : ℕ) (v : Fin (n+1) → E) :
    pure E (n+1) v = v 0 ⊗ₜ[ℂ] pure E n (Fin.tail v) := rfl
@[simp] theorem norm_pure (E : PreHilbert) (n : ℕ) (v : Fin n → E) :
    ‖pure E n v‖ = ∏ i, ‖v i‖ := by
  induction n with
  | zero => simp [pure, power, scalar]
  | succ n ih =>
    rw [pure_succ, TensorProduct.norm_tmul, ih, Fin.prod_univ_succ]
    rfl
@[simp] theorem inner_pure (E : PreHilbert) (n : ℕ) (v w : Fin n → E) :
    inner ℂ (pure E n v) (pure E n w) = ∏ i, inner ℂ (v i) (w i) := by
  induction n with
  | zero => simp [pure, power, scalar]
  | succ n ih =>
    rw [pure_succ, pure_succ, TensorProduct.inner_tmul, ih, Fin.prod_univ_succ]
    rfl
theorem span_pure (E : PreHilbert) (n : ℕ) :
    Submodule.span ℂ (Set.range (pure E n)) = ⊤ := by
  induction n with
  | zero =>
    apply Submodule.eq_top_iff'.mpr
    intro z
    have h : (1 : ℂ) ∈ Submodule.span ℂ (Set.range (pure E 0)) :=
      Submodule.subset_span ⟨Fin.elim0, rfl⟩
    simpa using (Submodule.span ℂ (Set.range (pure E 0))).smul_mem z h
  | succ n ih =>
    apply Submodule.eq_top_iff'.mpr
    intro z
    induction z using OAI.tensor_induction with
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul x y =>
      have hy : y ∈ Submodule.span ℂ (Set.range (pure E n)) := by rw [ih]; trivial
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, rfl⟩ := hy
        apply Submodule.subset_span
        exact ⟨Fin.cons x v, by simp [pure]⟩
      | zero => simp only [TensorProduct.tmul_zero, Submodule.zero_mem]
      | add y z _ _ hy hz =>
        simpa only [TensorProduct.tmul_add] using
          (Submodule.span ℂ (Set.range (pure E (n+1)))).add_mem hy hz
      | smul c y _ hy =>
        simpa only [TensorProduct.tmul_smul] using
          (Submodule.span ℂ (Set.range (pure E (n+1)))).smul_mem c hy
end PreHilbert
end Kadison
end
end OAI
-- HilbertTensors2
namespace OAI
noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
open scoped InnerProductSpace
open scoped TensorProduct
namespace Kadison.PreHilbert
theorem pure_orthonormal (E : PreHilbert) {ι : Type*} (v : ι → E)
    (hv : Orthonormal ℂ v) (n : ℕ) :
    Orthonormal ℂ (fun b : Fin n → ι => pure E n (fun i => v (b i))) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro b c
  rw [inner_pure]
  simp_rw [orthonormal_iff_ite.mp hv]
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, forall_const, Finset.prod_const_one]
  congr 1
  exact propext funext_iff.symm
abbrev hilbertPower (E : PreHilbert) (n : ℕ) := UniformSpace.Completion (power E n)
def hilbertPure (E : PreHilbert) (n : ℕ) (v : Fin n → E) : hilbertPower E n :=
  (pure E n v : UniformSpace.Completion (power E n))
@[simp] theorem norm_hilbertPure (E : PreHilbert) (n : ℕ) (v : Fin n → E) :
    ‖hilbertPure E n v‖ = ∏ i, ‖v i‖ := by
  rw [hilbertPure, UniformSpace.Completion.norm_coe, norm_pure]
@[simp] theorem inner_hilbertPure (E : PreHilbert) (n : ℕ) (v w : Fin n → E) :
    inner ℂ (hilbertPure E n v) (hilbertPure E n w) = ∏ i, inner ℂ (v i) (w i) := by
  rw [hilbertPure, hilbertPure, UniformSpace.Completion.inner_coe, inner_pure]
theorem hilbertPure_orthonormal (E : PreHilbert) {ι : Type*} (v : ι → E)
    (hv : Orthonormal ℂ v) (n : ℕ) :
    Orthonormal ℂ (fun b : Fin n → ι => hilbertPure E n (fun i => v (b i))) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro b c
  rw [hilbertPure, hilbertPure, UniformSpace.Completion.inner_coe]
  exact orthonormal_iff_ite.mp (pure_orthonormal E v hv n) b c
end Kadison.PreHilbert
end
end OAI
-- MultilinearTensors
namespace OAI
noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
open scoped InnerProductSpace
open scoped TensorProduct
namespace Kadison.PreHilbert
open Function
lemma pure_update_add (E : PreHilbert) (n : ℕ) (v : Fin n → E) (i : Fin n) (x y : E) :
    pure E n (update v i (x + y)) =
      pure E n (update v i x) + pure E n (update v i y) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [pure_succ, Fin.tail_update_zero, TensorProduct.add_tmul]
    | succ i =>
      simp only [pure_succ, Fin.tail_update_succ, update_of_ne (Fin.succ_ne_zero i).symm]
      rw [ih, TensorProduct.tmul_add]
lemma pure_update_smul (E : PreHilbert) (n : ℕ) (v : Fin n → E) (i : Fin n) (c : ℂ) (x : E) :
    pure E n (update v i (c • x)) = c • pure E n (update v i x) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [pure_succ, Fin.tail_update_zero, TensorProduct.smul_tmul']
    | succ i =>
      simp only [pure_succ, Fin.tail_update_succ, update_of_ne (Fin.succ_ne_zero i).symm]
      rw [ih, TensorProduct.tmul_smul]
def pureMultilinear (E : PreHilbert) (n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => E) (power E n) where
  toFun := pure E n
  map_update_add' := by
    intro inst v i x y
    have hi : inst = instDecidableEqFin n := Subsingleton.elim _ _
    subst inst
    exact pure_update_add E n v i x y
  map_update_smul' := by
    intro inst v i c x
    have hi : inst = instDecidableEqFin n := Subsingleton.elim _ _
    subst inst
    exact pure_update_smul E n v i c x
def hilbertPureMultilinear (E : PreHilbert) (n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => E) (hilbertPower E n) :=
  (UniformSpace.Completion.toComplL : power E n →L[ℂ] hilbertPower E n).toLinearMap.compMultilinearMap
    (pureMultilinear E n)
end Kadison.PreHilbert
end
end OAI
-- CoefficientForm
namespace OAI
noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
open scoped InnerProductSpace
open scoped TensorProduct
namespace Kadison.PreHilbert
open UniformSpace Function
abbrev wordSpace (E F : PreHilbert) (n : ℕ) := Completion (E ⊗[ℂ] power F n)
def word (E F : PreHilbert) (n : ℕ) (d : E) (x : Fin n → F) : wordSpace E F n :=
  (d ⊗ₜ[ℂ] pure F n x : E ⊗[ℂ] power F n)
@[simp] lemma norm_word (E F : PreHilbert) (n : ℕ) (d : E) (x : Fin n → F) :
    ‖word E F n d x‖ = ‖d‖ * ∏ i, ‖x i‖ := by
  simp only [word, Completion.norm_coe, TensorProduct.norm_tmul, norm_pure]
@[simp] lemma inner_word (E F : PreHilbert) (n : ℕ) (d e : E) (x y : Fin n → F) :
    inner ℂ (word E F n d x) (word E F n e y) =
      inner ℂ d e * ∏ i, inner ℂ (x i) (y i) := by
  simp only [word, Completion.inner_coe, TensorProduct.inner_tmul, inner_pure]
lemma word_add_left (E F : PreHilbert) (n : ℕ) (d e : E) (x : Fin n → F) :
    word E F n (d + e) x = word E F n d x + word E F n e x := by
  simp only [word, TensorProduct.add_tmul, Completion.coe_add]
lemma word_smul_left (E F : PreHilbert) (n : ℕ) (c : ℂ) (d : E) (x : Fin n → F) :
    word E F n (c • d) x = c • word E F n d x := by
  simp only [word, ← TensorProduct.smul_tmul', Completion.coe_smul]
lemma word_update_add (E F : PreHilbert) (n : ℕ) (d : E) (v : Fin n → F)
    (i : Fin n) (x y : F) :
    word E F n d (update v i (x + y)) =
      word E F n d (update v i x) + word E F n d (update v i y) := by
  simp only [word, pure_update_add, TensorProduct.tmul_add, Completion.coe_add]
lemma word_update_smul (E F : PreHilbert) (n : ℕ) (d : E) (v : Fin n → F)
    (i : Fin n) (c : ℂ) (x : F) :
    word E F n d (update v i (c • x)) = c • word E F n d (update v i x) := by
  simp only [word, pure_update_smul, TensorProduct.tmul_smul, Completion.coe_smul]
end Kadison.PreHilbert
end
end OAI
-- CoefficientForm2
namespace OAI
noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
open scoped InnerProductSpace
open scoped TensorProduct
namespace Kadison
open PreHilbert Function
variable (E F : PreHilbert) (k l : ℕ)
variable {M : Type*} [AddCommGroup M] [Module ℂ M] [StarAddMonoid M] [StarModule ℂ M]
def coefficient (Y : wordSpace E F k →L[ℂ] wordSpace E F l) (Ω : E)
    (v₀ : M →ₗ[ℂ] E) (v₁ : M →ₗ[ℂ] F) (A : Option (Fin k ⊕ Fin l) → M) : ℂ :=
  inner ℂ (word E F l (v₀ (star (A none))) (fun j => v₁ (star (A (some (.inr j))))))
    (Y (word E F k Ω (fun i => v₁ (A (some (.inl i))))))
variable [DecidableEq (Option (Fin k ⊕ Fin l))]
omit [StarModule ℂ M] in
lemma coefficient_update_none_add
    (Y : wordSpace E F k →L[ℂ] wordSpace E F l) (Ω : E)
    (v₀ : M →ₗ[ℂ] E) (v₁ : M →ₗ[ℂ] F) (A : Option (Fin k ⊕ Fin l) → M) (x y : M) :
    coefficient E F k l Y Ω v₀ v₁ (update A none (x+y)) =
      coefficient E F k l Y Ω v₀ v₁ (update A none x) +
      coefficient E F k l Y Ω v₀ v₁ (update A none y) := by
  simp only [coefficient, update_self, update_of_ne (Option.some_ne_none _),
    star_add, map_add, word_add_left, inner_add_left]
lemma coefficient_update_none_smul
    (Y : wordSpace E F k →L[ℂ] wordSpace E F l) (Ω : E)
    (v₀ : M →ₗ[ℂ] E) (v₁ : M →ₗ[ℂ] F) (A : Option (Fin k ⊕ Fin l) → M) (c : ℂ) (x : M) :
    coefficient E F k l Y Ω v₀ v₁ (update A none (c • x)) =
      c • coefficient E F k l Y Ω v₀ v₁ (update A none x) := by
  simp only [coefficient, update_self, update_of_ne (Option.some_ne_none _),
    star_smul, map_smul, word_smul_left, inner_smul_left]
  simp
omit [StarModule ℂ M] in
lemma coefficient_update_inl
    (Y : wordSpace E F k →L[ℂ] wordSpace E F l) (Ω : E)
    (v₀ : M →ₗ[ℂ] E) (v₁ : M →ₗ[ℂ] F) (A : Option (Fin k ⊕ Fin l) → M)
    (i : Fin k) (x : M) :
    coefficient E F k l Y Ω v₀ v₁ (update A (some (.inl i)) x) =
      inner ℂ (word E F l (v₀ (star (A none))) (fun j => v₁ (star (A (some (.inr j))))))
        (Y (word E F k Ω (update (fun a => v₁ (A (some (.inl a)))) i (v₁ x)))) := by
  have he : (fun a => v₁ (update A (some (.inl i)) x (some (.inl a)))) =
      update (fun a => v₁ (A (some (.inl a)))) i (v₁ x) := by
    funext a
    by_cases ha : a = i <;> simp [ha]
  have hn : (none : Option (Fin k ⊕ Fin l)) ≠ some (.inl i) := by simp
  have hr : ∀ j : Fin l, (some (.inr j) : Option (Fin k ⊕ Fin l)) ≠ some (.inl i) := by simp
  simp only [coefficient, update_of_ne hn, update_of_ne (hr _), he]
omit [StarModule ℂ M] in
lemma coefficient_update_inr
    (Y : wordSpace E F k →L[ℂ] wordSpace E F l) (Ω : E)
    (v₀ : M →ₗ[ℂ] E) (v₁ : M →ₗ[ℂ] F) (A : Option (Fin k ⊕ Fin l) → M)
    (j : Fin l) (x : M) :
    coefficient E F k l Y Ω v₀ v₁ (update A (some (.inr j)) x) =
      inner ℂ (word E F l (v₀ (star (A none)))
        (update (fun b => v₁ (star (A (some (.inr b))))) j (v₁ (star x))))
        (Y (word E F k Ω (fun a => v₁ (A (some (.inl a)))))) := by
  have he : (fun b => v₁ (star (update A (some (.inr j)) x (some (.inr b))))) =
      update (fun b => v₁ (star (A (some (.inr b))))) j (v₁ (star x)) := by
    funext b
    by_cases hb : b = j <;> simp [hb]
  have hn : (none : Option (Fin k ⊕ Fin l)) ≠ some (.inr j) := by simp
  have hr : ∀ i : Fin k, (some (.inl i) : Option (Fin k ⊕ Fin l)) ≠ some (.inr j) := by simp
  simp only [coefficient, update_of_ne hn, update_of_ne (hr _), he]
def coefficientMultilinear
    (Y : wordSpace E F k →L[ℂ] wordSpace E F l) (Ω : E)
    (v₀ : M →ₗ[ℂ] E) (v₁ : M →ₗ[ℂ] F) :
    MultilinearMap ℂ (fun _ : Option (Fin k ⊕ Fin l) => M) ℂ where
  toFun := coefficient E F k l Y Ω v₀ v₁
  map_update_add' := by
    intro inst A i x y
    cases i with
    | none => exact coefficient_update_none_add E F k l Y Ω v₀ v₁ A x y
    | some i =>
      cases i with
      | inl i =>
        simp only [coefficient_update_inl, map_add, word_update_add, inner_add_right]
      | inr j =>
        simp only [coefficient_update_inr, star_add, map_add, word_update_add, inner_add_left]
  map_update_smul' := by
    intro inst A i c x
    cases i with
    | none => exact coefficient_update_none_smul E F k l Y Ω v₀ v₁ A c x
    | some i =>
      cases i with
      | inl i =>
        simp only [coefficient_update_inl, map_smul, word_update_smul, inner_smul_right,
          smul_eq_mul]
      | inr j =>
        simp only [coefficient_update_inr, star_smul, map_smul, word_update_smul,
          inner_smul_left, starRingEnd_apply, star_star, smul_eq_mul]
end Kadison
end
end OAI
-- FiniteFunctionalFactorization
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace
namespace Kadison.OperatorFunctionals
open InnerProductSpace ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def coefficientDual (φ : StrongDual ℂ (H →L[ℂ] H)) (b : H) : StrongDual ℂ H :=
  φ.comp ((rankOne ℂ : H →L[ℂ] H →L⋆[ℂ] H →L[ℂ] H).flip b)
@[simp] lemma coefficientDual_apply (φ : StrongDual ℂ (H →L[ℂ] H)) (a b : H) :
    coefficientDual φ b a=φ (rankOne ℂ a b) := rfl
def coefficient (φ : StrongDual ℂ (H →L[ℂ] H)) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun b => (toDual ℂ H).symm (coefficientDual φ b)
      map_add' := by
        intro b c
        apply ext_inner_right ℂ
        intro a
        simp only [inner_add_left,toDual_symm_apply,coefficientDual_apply,
          map_add]
      map_smul' := by
        intro z b
        apply ext_inner_right ℂ
        intro a
        simp only [inner_smul_left,toDual_symm_apply,coefficientDual_apply,
          map_smulₛₗ,RingHom.id_apply,smul_eq_mul] }
    ‖φ‖ (by
      intro b
      change ‖(toDual ℂ H).symm (coefficientDual φ b)‖≤_
      rw [LinearIsometryEquiv.norm_map]
      apply opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      intro a
      change ‖φ (rankOne ℂ a b)‖≤_
      exact (φ.le_opNorm (rankOne ℂ a b)).trans_eq (by simp [mul_comm,mul_left_comm,mul_assoc]))
@[simp] lemma inner_coefficient (φ : StrongDual ℂ (H →L[ℂ] H)) (a b : H) :
    inner ℂ (coefficient φ b) a=φ (rankOne ℂ a b) := by
  change inner ℂ ((toDual ℂ H).symm (coefficientDual φ b)) a=_
  rw [toDual_symm_apply,coefficientDual_apply]
variable {ι : Type*} [Fintype ι]
lemma eq_sum_coefficients (φ : StrongDual ℂ (H →L[ℂ] H))
    (b : OrthonormalBasis ι ℂ H) (T : H →L[ℂ] H) :
    φ T=∑ i, inner ℂ (coefficient φ (b i)) (T (b i)) := by
  simp only [inner_coefficient,←map_sum]
  congr 1
  ext x
  simp only [sum_apply,rankOne_apply]
  simpa only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply] using congrArg T (b.sum_repr x).symm
omit [CompleteSpace H] in
lemma norm_sq_sum_of_orthogonal (v : ι → H)
    (hv : Pairwise (fun i j => inner ℂ (v i) (v j)=0)) :
    ‖∑ i, v i‖^2=∑ i, ‖v i‖^2 := by
  classical
  simp only [@norm_sq_eq_re_inner ℂ H, sum_inner,inner_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  refine Finset.sum_eq_single i ?_ ?_
  · intro j _ hji
    simp [hv hji]
  · simp
omit [CompleteSpace H] [Fintype ι] in
lemma inner_normalized_of_ne (v : ι → H)
    (hv : Pairwise (fun i j => inner ℂ (v i) (v j)=0)) :
    Pairwise (fun i j => inner ℂ ((‖v i‖⁻¹ : ℝ) • v i)
      ((‖v j‖⁻¹ : ℝ) • v j)=0) := by
  intro i j hij
  simp [hv hij]
omit [CompleteSpace H] in
lemma orthogonalColumn_norm_le (b : OrthonormalBasis ι ℂ H) (u : ι → H)
    (hu : Pairwise (fun i j => inner ℂ (u i) (u j)=0))
    (hn : ∀ i, ‖u i‖≤1) : ‖∑ i, rankOne ℂ (u i) (b i)‖≤1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  simp only [one_mul,sum_apply,rankOne_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_sum_of_orthogonal _ (by
    intro i j hij
    simp [hu hij])]
  calc
    _ ≤ ∑ i, ‖inner ℂ (b i) x‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [norm_nonneg (u i),hn i])
    _ ≤ ‖x‖^2 := b.orthonormal.sum_inner_products_le x
omit [CompleteSpace H] in
lemma orthogonalColumn_apply_basis (b : OrthonormalBasis ι ℂ H) (u : ι → H) (j : ι) :
    (∑ i, rankOne ℂ (u i) (b i)) (b j)=u j := by
  classical
  simp [sum_apply,rankOne_apply,b.inner_eq_ite]
variable [FiniteDimensional ℂ H]
def singularBasis (R : H →L[ℂ] H) :
    OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H :=
  (R.toLinearMap.isSymmetric_adjoint_comp_self).eigenvectorBasis rfl
lemma singularBasis_orthogonal (R : H →L[ℂ] H) :
    Pairwise (fun i j => inner ℂ (R (singularBasis R i)) (R (singularBasis R j))=0) := by
  intro i j hij
  rw [←ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ ((R.toLinearMap.adjoint ∘ₗ R.toLinearMap) (singularBasis R i))
    (singularBasis R j)=0
  have he : (R.toLinearMap.adjoint ∘ₗ R.toLinearMap) (singularBasis R i)=
      (R.toLinearMap.isSymmetric_adjoint_comp_self.eigenvalues rfl i : ℂ) • singularBasis R i :=
    R.toLinearMap.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl i
  rw [he]
  simp [(singularBasis R).inner_eq_zero hij]
omit [CompleteSpace H] [FiniteDimensional ℂ H] in
lemma norm_inv_smul_norm_le_one (v : H) : ‖(‖v‖⁻¹ : ℝ) • v‖≤1 := by
  by_cases hv : v=0
  · simp [hv]
  · have hn : ‖v‖≠0 := norm_ne_zero_iff.mpr hv
    simp [norm_smul,hn]
omit [CompleteSpace H] [FiniteDimensional ℂ H] in
lemma inner_norm_inv_smul (v : H) :
    inner ℂ v ((‖v‖⁻¹ : ℝ) • v)=(‖v‖ : ℂ) := by
  by_cases hv : v=0
  · simp [hv]
  · have hn : ‖v‖≠0 := norm_ne_zero_iff.mpr hv
    rw [inner_smul_right_eq_smul,inner_self_eq_norm_sq_to_K,Complex.real_smul]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hn]
    rfl
lemma sum_singular_coefficients_le (φ : StrongDual ℂ (H →L[ℂ] H)) :
    ∑ i, ‖coefficient φ (singularBasis (coefficient φ) i)‖≤‖φ‖ := by
  let b := singularBasis (coefficient φ)
  let v := fun i => coefficient φ (b i)
  let u := fun i => (‖v i‖⁻¹ : ℝ) • v i
  let P := ∑ i, rankOne ℂ (u i) (b i)
  have hP : ‖P‖≤1 := orthogonalColumn_norm_le b u
    (inner_normalized_of_ne v (singularBasis_orthogonal (coefficient φ)))
    (fun i => norm_inv_smul_norm_le_one (v i))
  have hφP : φ P=(∑ i, ‖v i‖ : ℝ) := by
    rw [eq_sum_coefficients φ b P,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℂ (v i) (P (b i))=_
    change inner ℂ (v i) ((∑ j, rankOne ℂ (u j) (b j)) (b i))=_
    rw [orthogonalColumn_apply_basis]
    exact inner_norm_inv_smul (v i)
  have hh := (φ.le_opNorm P).trans (mul_le_of_le_one_right (norm_nonneg φ) hP)
  rw [hφP,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))] at hh
  exact hh
omit [CompleteSpace H] [FiniteDimensional ℂ H] in
lemma balanced_inner (v b : H) (T : H →L[ℂ] H) :
    inner ℂ ((Real.sqrt ‖v‖)⁻¹ • v) (T (Real.sqrt ‖v‖ • b))=inner ℂ v (T b) := by
  by_cases hv : v=0
  · simp [hv]
  have hs : Real.sqrt ‖v‖≠0 := Real.sqrt_ne_zero'.mpr (norm_pos_iff.mpr hv)
  rw [map_smul_of_tower,inner_smul_left_eq_smul,inner_smul_right_eq_smul,
    smul_smul,inv_mul_cancel₀ hs,one_smul]
omit [CompleteSpace H] [FiniteDimensional ℂ H] in
lemma balanced_right_norm_sq (v : H) : ‖(Real.sqrt ‖v‖)⁻¹ • v‖^2=‖v‖ := by
  by_cases hv : v=0
  · simp [hv]
  have hs : Real.sqrt ‖v‖≠0 := Real.sqrt_ne_zero'.mpr (norm_pos_iff.mpr hv)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),mul_pow,inv_pow]
  rw [Real.sq_sqrt (norm_nonneg v)]
  field_simp [norm_ne_zero_iff.mpr hv]
omit [CompleteSpace H] [FiniteDimensional ℂ H] in
lemma balanced_left_norm_sq (v b : H) (hb : ‖b‖=1) :
    ‖Real.sqrt ‖v‖ • b‖^2=‖v‖ := by
  simp [norm_smul,hb,Real.sq_sqrt (norm_nonneg v)]
theorem exists_finite_factorization (φ : StrongDual ℂ (H →L[ℂ] H)) :
    ∃ x y : PiLp 2 (fun _ : Fin (Module.finrank ℂ H) => H),
      (∀ T : H →L[ℂ] H, φ T=∑ i, inner ℂ (y i) (T (x i))) ∧ ‖x‖*‖y‖≤‖φ‖ := by
  let b := singularBasis (coefficient φ)
  let v := fun i => coefficient φ (b i)
  let x : PiLp 2 (fun _ : Fin (Module.finrank ℂ H) => H) :=
    WithLp.toLp 2 (fun i => Real.sqrt ‖v i‖ • b i)
  let y : PiLp 2 (fun _ : Fin (Module.finrank ℂ H) => H) :=
    WithLp.toLp 2 (fun i => (Real.sqrt ‖v i‖)⁻¹ • v i)
  refine ⟨x,y,?_,?_⟩
  · intro T
    rw [eq_sum_coefficients φ b T]
    apply Finset.sum_congr rfl
    intro i _
    exact (balanced_inner (v i) (b i) T).symm
  · have hx : ‖x‖^2=∑ i, ‖v i‖ := by
      rw [PiLp.norm_sq_eq_of_L2]
      apply Finset.sum_congr rfl
      intro i _
      exact balanced_left_norm_sq (v i) (b i) (b.orthonormal.1 i)
    have hy : ‖y‖^2=∑ i, ‖v i‖ := by
      rw [PiLp.norm_sq_eq_of_L2]
      apply Finset.sum_congr rfl
      intro i _
      exact balanced_right_norm_sq (v i)
    have hxy : ‖x‖=‖y‖ := (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg y)).mp (hx.trans hy.symm)
    rw [←hxy,←pow_two,hx]
    exact sum_singular_coefficients_le φ
end Kadison.OperatorFunctionals
end
end
end
end OAI
-- FiniteSupportFactorization
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace
namespace Kadison.OperatorFunctionals
open ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (K : Submodule ℂ H) [K.HasOrthogonalProjection]
def extendOperator : (K →L[ℂ] K) →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := fun (R : K →L[ℂ] K) => K.subtypeL.comp (R.comp K.orthogonalProjectionOnto)
      map_add' := by intro R S; ext x; rfl
      map_smul' := by intro z R; ext x; rfl }
    1 (by
      intro R
      rw [one_mul]
      apply opNorm_le_bound _ (norm_nonneg R)
      intro x
      change ‖R (K.orthogonalProjectionOnto x)‖≤‖R‖*‖x‖
      exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (K.norm_orthogonalProjectionOnto_apply_le x) (norm_nonneg R)))
omit [CompleteSpace H] in
@[simp] lemma extendOperator_apply (R : K →L[ℂ] K) (x : H) :
    extendOperator K R x=(R (K.orthogonalProjectionOnto x) : H) := rfl
local instance : NormedSpace ℂ (K →L[ℂ] K) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (K →L[ℂ] K) := ContinuousLinearMap.toNormedAddCommGroup
lemma extendOperator_norm : ‖extendOperator K‖≤1 := by
  apply LinearMap.mkContinuous_norm_le _ zero_le_one
variable {ι : Type*} [Fintype ι]
def finiteFunctional (x y : ι → H) : StrongDual ℂ (H →L[ℂ] H) :=
  ∑ i, (innerSL ℂ (y i)).comp (ContinuousLinearMap.apply ℂ H (x i))
omit [CompleteSpace H] in
@[simp] lemma finiteFunctional_apply (x y : ι → H) (T : H →L[ℂ] H) :
    finiteFunctional x y T=∑ i, inner ℂ (y i) (T (x i)) := by
  simp [finiteFunctional]
omit [CompleteSpace H] [K.HasOrthogonalProjection] in
lemma tuple_coe_norm {n : ℕ} (x : PiLp 2 (fun _ : Fin n => K)) :
    ‖(WithLp.toLp 2 (fun i => (x i : H)) : PiLp 2 (fun _ : Fin n => H))‖=‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2]
  rfl
theorem exists_finite_support_factorization (a b : ι → H) :
    ∃ (n : ℕ) (x y : PiLp 2 (fun _ : Fin n => H)),
      (∀ T : H →L[ℂ] H, finiteFunctional a b T=∑ i, inner ℂ (y i) (T (x i))) ∧
        ‖x‖*‖y‖≤‖finiteFunctional a b‖ := by
  let L : Submodule ℂ H := Submodule.span ℂ (Set.range a ∪ Set.range b)
  let : FiniteDimensional ℂ L := FiniteDimensional.span_of_finite ℂ
    ((Set.finite_range a).union (Set.finite_range b))
  have ha : ∀ i, a i∈L := fun i => Submodule.subset_span (Or.inl ⟨i,rfl⟩)
  have hb : ∀ i, b i∈L := fun i => Submodule.subset_span (Or.inr ⟨i,rfl⟩)
  let ψ := (finiteFunctional a b).comp (extendOperator L)
  obtain ⟨x,y,hxy,hn⟩ := exists_finite_factorization ψ
  let x' : PiLp 2 (fun _ : Fin (Module.finrank ℂ L) => H) := WithLp.toLp 2 (fun i => (x i : H))
  let y' : PiLp 2 (fun _ : Fin (Module.finrank ℂ L) => H) := WithLp.toLp 2 (fun i => (y i : H))
  refine ⟨Module.finrank ℂ L,x',y',?_,?_⟩
  · intro T
    let Tc : L →L[ℂ] L := L.orthogonalProjectionOnto.comp (T.comp L.subtypeL)
    have he : ψ Tc=finiteFunctional a b T := by
      change finiteFunctional a b (extendOperator L Tc)=finiteFunctional a b T
      simp only [finiteFunctional_apply,extendOperator_apply]
      apply Finset.sum_congr rfl
      intro i _
      have hpa : L.orthogonalProjectionOnto (a i)=⟨a i,ha i⟩ :=
        L.orthogonalProjectionOnto_mem_subspace_eq_self ⟨a i,ha i⟩
      rw [hpa]
      change inner ℂ (⟨b i,hb i⟩ : L) (L.orthogonalProjectionOnto (T (a i)))=_
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨b i,hb i⟩ _
    rw [←he,hxy Tc]
    apply Finset.sum_congr rfl
    intro i _
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (y i) (T (x i))
  · rw [tuple_coe_norm L x,tuple_coe_norm L y]
    exact hn.trans ((opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (extendOperator_norm L)))
end Kadison.OperatorFunctionals
end
end
end
end OAI
-- WOTFunctionals
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace
open ContinuousLinearMapWOT
namespace Kadison.WOTDistance
open OperatorFunctionals
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def coeffLM (p : H × StrongDual ℂ H) : (H →WOT[ℂ] H) →ₗ[ℂ] ℂ :=
  (LinearMap.proj p).comp (inducingFn (RingHom.id ℂ) H H)
omit [CompleteSpace H] in
@[simp] lemma coeffLM_apply (p : H × StrongDual ℂ H) (T : H →L[ℂ] H) :
    coeffLM p (ofCLM T)=p.2 (T p.1) := rfl
omit [CompleteSpace H] in
lemma wot_topology : (inferInstance : TopologicalSpace (H →WOT[ℂ] H))=
    ⨅ p : H × StrongDual ℂ H, TopologicalSpace.induced (coeffLM p) inferInstance := by
  change TopologicalSpace.induced (inducingFn (RingHom.id ℂ) H H) Pi.topologicalSpace=_
  rw [induced_to_pi]
  rfl
theorem factorization (φ : (H →WOT[ℂ] H) →L[ℂ] ℂ) :
    ∃ (n : ℕ) (x y : PiLp 2 (fun _ : Fin n => H)),
      (∀ T : H →L[ℂ] H, φ (ofCLM T)=∑ i, inner ℂ (y i) (T (x i))) ∧
        ‖x‖*‖y‖≤‖φ.comp ContinuousLinearMap.WOTofCLM‖ := by
  classical
  have hm : φ.toLinearMap ∈ Submodule.span ℂ (Set.range (coeffLM (H:=H))) := by
    apply (LinearMap.mem_span_iff_continuous _).mpr
    rw [←wot_topology]
    exact φ.continuous
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  let a : c.support → H := fun i => i.1.1
  let b : c.support → H := fun i => star (c i.1) • (InnerProductSpace.toDual ℂ H).symm i.1.2
  have he : φ.comp ContinuousLinearMap.WOTofCLM=finiteFunctional a b := by
    ext T
    change φ.toLinearMap (ofCLM T)=finiteFunctional a b T
    rw [←hc]
    simp only [Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      finiteFunctional_apply,coeffLM_apply]
    rw [←Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro i _
    simp [a,b,InnerProductSpace.toDual_symm_apply,mul_comm]
  obtain ⟨n,x,y,hxy,hn⟩ := exists_finite_support_factorization a b
  refine ⟨n,x,y,?_,?_⟩
  · intro T
    have hh := congrArg (fun f : StrongDual ℂ (H →L[ℂ] H) => f T) he
    exact hh.trans (hxy T)
  · rwa [he]
end Kadison.WOTDistance
end
end
end
end OAI
-- ArvesonAnnihilator
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace
open ContinuousLinearMapWOT
namespace Kadison.WOTDistance
open OperatorAmplification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def AmplifiedBound (M : VonNeumannAlgebra H) (G : H →L[ℂ] H) (c : ℝ) : Prop :=
  ∀ (n : ℕ) (T : SumSpace (H:=H) (Fin n) →L[ℂ] SumSpace (H:=H) (Fin n)),
    (∀ i j, entry (Fin n) T i j∈M) →
      ‖diagonal (H:=H) (Fin n) G*T-T*diagonal (H:=H) (Fin n) G‖≤c*‖T‖
theorem annihilator_bound (M : VonNeumannAlgebra H) (G : H →L[ℂ] H)
    {c : ℝ} (hc : 0≤c) (hcb : AmplifiedBound M G c)
    (φ : (H →WOT[ℂ] H) →L[ℂ] ℂ)
    (hφ : ∀ T∈M.commutant, φ (ofCLM T)=0) :
    ‖φ (ofCLM G)‖≤c*‖φ.comp ContinuousLinearMap.WOTofCLM‖ := by
  classical
  obtain ⟨n,x,y,hxy,hn⟩ := factorization φ
  let S := M.commutant.toStarSubalgebra.map (diagonal (H:=H) (Fin n))
  let K := cyclicSubspace S x
  let Q := K.starProjection
  have hzero : ∀ z∈K, inner ℂ y z=0 := by
    apply closure_minimal (s:=(orbitSubmodule S x : Set (SumSpace (H:=H) (Fin n))))
      (t:={z | inner ℂ y z=0}) ?_ ?_
    · rintro z ⟨a,⟨b,hb,rfl⟩,rfl⟩
      change inner ℂ y (diagonal (H:=H) (Fin n) b x)=0
      simpa only [PiLp.inner_apply,diagonal_apply,←hxy b] using hφ b hb
    · exact isClosed_eq (innerSL ℂ y).continuous continuous_const
  have hQx : Q x=x :=
    Submodule.starProjection_eq_self_iff.mpr (mem_cyclicSubspace_self S x)
  have hQmem : ∀ i j, entry (Fin n) Q i j∈M := by
    intro i j
    rw [←SetLike.mem_coe,←M.centralizer_centralizer]
    intro a ha
    apply entry_commutes (Fin n) Q a
    have ha' : a∈M.commutant := by
      rwa [←SetLike.mem_coe,VonNeumannAlgebra.coe_commutant]
    exact cyclic_projection_mem_commutant S x (diagonal (H:=H) (Fin n) a) ⟨a,ha',rfl⟩
  have hQnorm : ‖diagonal (H:=H) (Fin n) G*Q-Q*diagonal (H:=H) (Fin n) G‖≤c :=
    (hcb n Q hQmem).trans (mul_le_of_le_one_right hc K.starProjection_norm_le)
  have hid : inner ℂ y ((diagonal (H:=H) (Fin n) G*Q-Q*diagonal (H:=H) (Fin n) G) x)=
      φ (ofCLM G) := by
    simp only [_root_.sub_apply,mul_apply_eq_comp,inner_sub_right,hQx]
    rw [hzero _ (K.starProjection_apply_mem _),sub_zero]
    simpa only [PiLp.inner_apply,diagonal_apply] using (hxy G).symm
  rw [←hid]
  calc
    _ ≤ ‖y‖*‖(diagonal (H:=H) (Fin n) G*Q-Q*diagonal (H:=H) (Fin n) G) x‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖y‖*(c*‖x‖) := mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hQnorm (norm_nonneg x))) (norm_nonneg y)
    _ = c*(‖x‖*‖y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn hc
end Kadison.WOTDistance
end
end
end
end OAI
-- ArvesonDistance
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace Pointwise
open ContinuousLinearMapWOT
namespace Kadison.WOTDistance
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma commutant_membership (M : VonNeumannAlgebra H) (T : H →WOT[ℂ] H) :
    T∈commutant (M : Set (H →L[ℂ] H)) ↔ T.toCLM∈M.commutant := by
  change (∀ a∈M,ofCLM a*T=T*ofCLM a) ↔ _
  rw [VonNeumannAlgebra.mem_commutant_iff]
  constructor <;> intro h a ha
  · exact congrArg toCLM (h a ha)
  · apply toCLM_injective
    exact h a ha
lemma ball_functional_bound (φ : (H →WOT[ℂ] H) →L[ℂ] ℂ)
    {c u : ℝ} (hc : 0<c) (hu : 0≤u)
    (hφ : ∀ T∈normBall (H:=H) c, (φ T).re≤u) :
    c*‖φ.comp ContinuousLinearMap.WOTofCLM‖≤u := by
  let ψ : StrongDual ℂ (H →L[ℂ] H) := φ.comp ContinuousLinearMap.WOTofCLM
  let ψr : StrongDual ℝ (H →L[ℂ] H) := (StrongDual.extendRCLikeₗᵢ (𝕜:=ℂ)).symm ψ
  have hn : ‖ψr‖=‖ψ‖ := LinearIsometryEquiv.norm_map _ _
  have hnorm : ‖ψr‖≤u/c := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hu hc.le)
    intro T hT
    have hp := hφ (ofCLM (c • T)) (by
      change ‖c • T‖≤c
      simp [norm_smul,hT,abs_of_pos hc])
    have hm := hφ (ofCLM ((-c) • T)) (by
      change ‖(-c) • T‖≤c
      simp [norm_smul,hT,abs_of_pos hc])
    have hp' : c*ψr T≤u := by
      change ψr (c • T)≤u at hp
      simpa only [map_smul,smul_eq_mul] using hp
    have hm' : -(c*ψr T)≤u := by
      change ψr ((-c) • T)≤u at hm
      simpa only [map_smul,smul_eq_mul,neg_mul] using hm
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · apply (le_of_mul_le_mul_left ?_ hc)
      rw [mul_neg, mul_div_cancel₀ _ hc.ne']
      linarith
    · exact (le_div_iff₀ hc).mpr (by simpa [mul_comm] using hp')
  rw [hn] at hnorm
  simpa only [mul_comm] using (le_div_iff₀ hc).mp hnorm
theorem exists_commutant_approximation (M : VonNeumannAlgebra H) (G : H →L[ℂ] H)
    {c : ℝ} (hc : 0≤c) (hcb : AmplifiedBound M G c) :
    ∃ T : H →L[ℂ] H, T∈M.commutant ∧ ‖G-T‖≤c := by
  classical
  let s := (commutant (M : Set (H →L[ℂ] H)) : Set (H →WOT[ℂ] H))+normBall c
  have hs0 : (0 : H →WOT[ℂ] H)∈s := by
    exact Set.mem_add.mpr ⟨0,(commutant _).zero_mem,0,by simpa [normBall] using hc,add_zero _⟩
  have hs : ofCLM G∈s := by
    by_contra hG
    have hsv : Convex ℝ s := ((commutant _).restrictScalars ℝ).convex.add (convex_normBall c)
    have hsc : IsClosed s := isClosed_commutant_add_ball _ hc
    obtain ⟨φ,u,hφ,hu⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜:=ℂ) hsv hsc hG
    have hu0 : 0<u := by simpa using hφ 0 hs0
    have hzero : ∀ T∈M.commutant,φ (ofCLM T)=0 := by
      intro T hT
      by_contra hn
      let z : ℂ := ((u+1 : ℝ) : ℂ)/φ (ofCLM T)
      have hz : z • ofCLM T∈s := by
        apply Set.mem_add.mpr
        refine ⟨z • ofCLM T, (commutant _).smul_mem z ?_,0,?_,add_zero _⟩
        · exact (commutant_membership M _).mpr hT
        · simpa [normBall] using hc
      have hh := hφ (z • ofCLM T) hz
      rw [map_smul,smul_eq_mul] at hh
      dsimp [z] at hh
      rw [div_mul_cancel₀ _ hn,Complex.ofReal_re] at hh
      linarith
    have hb : ∀ V∈normBall (H:=H) c,(φ V).re≤u := by
      intro V hV
      exact (hφ V (Set.mem_add.mpr ⟨0,(commutant _).zero_mem,V,hV,zero_add _⟩)).le
    have hnorm := annihilator_bound M G hc hcb φ hzero
    have hup : c*‖φ.comp ContinuousLinearMap.WOTofCLM‖≤u := by
      rcases hc.eq_or_lt with h|h
      · simp [←h,hu0.le]
      · exact ball_functional_bound φ h hu0.le hb
    change u < (φ (ofCLM G)).re at hu
    have hre := Complex.re_le_norm (φ (ofCLM G))
    linarith
  obtain ⟨T,hT,V,hV,hTV⟩ := Set.mem_add.mp hs
  refine ⟨T.toCLM,(commutant_membership M T).mp hT,?_⟩
  have hG : G-T.toCLM=V.toCLM := by
    have hh := congrArg toCLM hTV
    change T.toCLM+V.toCLM=G at hh
    rw [←hh,add_sub_cancel_left]
  rw [hG]
  exact hV
end Kadison.WOTDistance
end
end
end
end OAI
-- CyclicColumnFactorization
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators ComplexOrder InnerProductSpace
namespace Kadison.CyclicColumns
variable {A H ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype ι]
theorem regularized_factorization (a : ι → A) (η : ℝ) (hη : 0 < η) :
    ∃ (b : A) (v : ι → A), star b=b ∧
      b*b=(∑ i, star (a i)*a i)+η • (1:A) ∧
      (∑ i, star (v i)*v i) ≤ 1 ∧ ∀ i, v i*b=a i := by
  let q : A := (∑ i, star (a i)*a i)+η • (1:A)
  have hp : IsStrictlyPositive q :=
    IsStrictlyPositive.nonneg_add (Finset.sum_nonneg (fun i _ => star_mul_self_nonneg (a i)))
      (isStrictlyPositive_one.smul hη)
  let b : A := CFC.sqrt q
  have hb : star b=b := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg q)).star_eq
  have hbb : b*b=q := CFC.sqrt_mul_sqrt_self q hp.nonneg
  have hu : IsUnit b := (CFC.isUnit_sqrt_iff q hp.nonneg).mpr hp.isUnit
  let c : A := Ring.inverse b
  have hcb : c*b=1 := Ring.inverse_mul_cancel b hu
  have hbc : b*c=1 := Ring.mul_inverse_cancel b hu
  have hc : star c=c := by dsimp [c]; rw [←Ring.inverse_star,hb]
  let v : ι → A := fun i => a i*c
  refine ⟨b,v,hb,hbb,?_,?_⟩
  · have hle : (∑ i,star (a i)*a i) ≤ q :=
      le_add_of_nonneg_right (smul_nonneg hη.le zero_le_one)
    have h := star_left_conjugate_le_conjugate hle c
    have hright : star c*q*c=1 := by rw [hc,←hbb,←mul_assoc,hcb,one_mul,hbc]
    rw [hright] at h
    convert h using 1
    dsimp only [v]
    simp only [star_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  · intro i
    dsimp only [v]
    rw [mul_assoc,hcb,mul_one]
omit [PartialOrder A] [StarOrderedRing A] in
lemma norm_image_sq (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : A) (Ω : H) :
    ‖σ a Ω‖^2 = (inner ℂ Ω (σ (star a*a) Ω)).re := by
  rw [map_mul,map_star,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact (inner_self_eq_norm_sq (𝕜:=ℂ) (σ a Ω)).symm
theorem regularized_vector_factorization (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (Ω : H) (a : ι → A) (η : ℝ) (hη : 0 < η) :
    ∃ (ζ : H) (v : ι → A), (∑ i, star (v i)*v i) ≤ 1 ∧
      (∀ i, σ (v i) ζ=σ (a i) Ω) ∧
      ‖ζ‖^2=(∑ i, ‖σ (a i) Ω‖^2)+η*‖Ω‖^2 := by
  obtain ⟨b,v,hb,hbb,hv,hvb⟩ := regularized_factorization a η hη
  refine ⟨σ b Ω,v,hv,?_,?_⟩
  · intro i
    rw [←mul_apply_eq_comp,←map_mul,hvb]
  · rw [norm_image_sq,hb,hbb,map_add,map_sum]
    have hsmul : σ (η • (1:A))=η • (1:H →L[ℂ] H) := by
      change σ ((η:ℂ) • (1:A))=(η:ℂ) • (1:H →L[ℂ] H)
      rw [map_smul,map_one]
    rw [hsmul]
    simp only [add_apply,sum_apply,
      smul_apply,one_apply_eq_self,inner_add_right,
      inner_sum,Complex.add_re,Complex.re_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      exact (norm_image_sq σ (a i) Ω).symm
    · change (inner ℂ Ω ((η:ℂ) • Ω)).re=η*‖Ω‖^2
      rw [inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
      simp only [zero_mul,sub_zero]
      congr 1
      exact inner_self_eq_norm_sq (𝕜:=ℂ) Ω
theorem bounded_vector_factorization (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (Ω : H) (a : ι → A) (ha : (∑ i, ‖σ (a i) Ω‖^2) ≤ 2) :
    ∃ (ζ : H) (v : ι → A), ‖ζ‖ ≤ 2 ∧ (∑ i, star (v i)*v i) ≤ 1 ∧
      ∀ i, σ (v i) ζ=σ (a i) Ω := by
  let η : ℝ := 1/(‖Ω‖^2+1)
  have ht : 0 < ‖Ω‖^2+1 := by positivity
  have hη : 0 < η := one_div_pos.mpr ht
  obtain ⟨ζ,v,hv,hva,hζ⟩ := regularized_vector_factorization σ Ω a η hη
  have hr : η*‖Ω‖^2 ≤ 1 := by
    dsimp only [η]
    rw [one_div_mul_eq_div]
    exact (div_le_one ht).mpr (by linarith)
  refine ⟨ζ,v,?_,hv,hva⟩
  have hn := norm_nonneg ζ
  nlinarith
omit [PartialOrder A] [StarOrderedRing A] [Fintype ι] in
lemma denseRange_cyclic_columns (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (Ω : H) (hΩ : DenseRange (fun a : A => σ a Ω)) :
    DenseRange (fun a : ι → A => WithLp.toLp 2 (fun i => σ (a i) Ω)) := by
  have hpi : DenseRange (Pi.map (fun (_ : ι) (a : A) => σ a Ω)) :=
    DenseRange.piMap (fun _ => hΩ)
  exact (PiLp.homeomorph 2 (fun _ : ι => H)).symm.surjective.denseRange.comp hpi
    (PiLp.homeomorph 2 (fun _ : ι => H)).symm.continuous
theorem approximate_unit_column (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (Ω : H) (hΩ : DenseRange (fun a : A => σ a Ω))
    (ξ : PiLp 2 (fun _ : ι => H)) (hξ : ‖ξ‖=1) (ε : ℝ) (hε : 0<ε) :
    ∃ (ζ : H) (v : ι → A), ‖ζ‖ ≤ 2 ∧ (∑ i, star (v i)*v i) ≤ 1 ∧
      ‖ξ-WithLp.toLp 2 (fun i => σ (v i) ζ)‖ < ε := by
  obtain ⟨a,ha⟩ := Metric.denseRange_iff.mp (denseRange_cyclic_columns σ Ω hΩ)
    ξ (min ε (1/4)) (lt_min hε (by norm_num))
  rw [dist_eq_norm] at ha
  have hnorm : ‖WithLp.toLp 2 (fun i => σ (a i) Ω)‖ < 5/4 := by
    have hh := norm_le_norm_add_norm_sub ξ (WithLp.toLp 2 (fun i => σ (a i) Ω))
    rw [hξ] at hh
    have ht := lt_of_lt_of_le ha (min_le_right ε (1/4))
    linarith
  have hb : (∑ i, ‖σ (a i) Ω‖^2) ≤ 2 := by
    rw [←PiLp.norm_sq_eq_of_L2 (fun _ : ι => H) (WithLp.toLp 2 (fun i => σ (a i) Ω))]
    have hn := norm_nonneg (WithLp.toLp 2 (fun i => σ (a i) Ω))
    nlinarith
  obtain ⟨ζ,v,hζ,hv,heq⟩ := bounded_vector_factorization σ Ω a hb
  refine ⟨ζ,v,hζ,hv,?_⟩
  simpa only [heq] using lt_of_lt_of_le ha (min_le_left ε (1/4))
end Kadison.CyclicColumns
end
end
end
end OAI
-- CyclicCb
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators ComplexOrder InnerProductSpace
namespace Kadison.CyclicColumns
variable {A H F ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Fintype ι]
local instance cyclicCbDecidableEq : DecidableEq ι := Classical.decEq ι
omit [PartialOrder A] [StarOrderedRing A] in
lemma derivation_matrix_column (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (lam : A →⋆ₐ[ℂ] (F →L[ℂ] F)) (Δ : A →L[ℂ] (H →L[ℂ] F))
    (hΔ : ∀ a b, Δ (a*b)=(Δ a).comp (σ b)+(lam a).comp (Δ b))
    (X : CStarMatrix ι ι A) (v : ι → A) (ζ : H) :
    matrixAction (fun i j => Δ (X i j)) (WithLp.toLp 2 (fun i => σ (v i) ζ)) =
      WithLp.toLp 2 (fun i => Δ (∑ j, X i j*v j) ζ)-
        matrixAction (fun i j => lam (X i j)) (WithLp.toLp 2 (fun i => Δ (v i) ζ)) := by
  ext i
  simp only [matrixAction_apply,PiLp.sub_apply,map_sum,hΔ,
    sum_apply,add_apply,ContinuousLinearMap.comp_apply]
  simp only [Finset.sum_add_distrib,add_sub_cancel_right]
theorem cyclic_matrix_bound (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (lam : A →⋆ₐ[ℂ] (F →L[ℂ] F)) (Δ : A →L[ℂ] (H →L[ℂ] F))
    (hΔ : ∀ a b, Δ (a*b)=(Δ a).comp (σ b)+(lam a).comp (Δ b))
    (Ω : H) (hΩ : DenseRange (fun a : A => σ a Ω)) (c : ℝ) (hc : 0≤c)
    (hcol : ∀ (v : ι → A) (ζ : H),
      ‖WithLp.toLp 2 (fun i => Δ (v i) ζ)‖ ≤ c*columnNorm v*‖ζ‖)
    (X : CStarMatrix ι ι A) :
    ‖matrixAction (fun i j => Δ (X i j))‖ ≤ 4*c*‖X‖ := by
  let D := matrixAction (fun i j => Δ (X i j))
  have hbound (ζ : H) (v : ι → A) (hζ : ‖ζ‖≤2) (hv : (∑ i,star (v i)*v i)≤1) :
      ‖D (WithLp.toLp 2 (fun i => σ (v i) ζ))‖ ≤ 4*c*‖X‖ := by
    have hn : columnNorm v≤1 := columnNorm_le_one v hv
    have hm : columnNorm (fun i => ∑ j,X i j*v j)≤‖X‖ := by
      exact (columnNorm_matmul_le X v).trans (by simpa using mul_le_mul_of_nonneg_left hn (norm_nonneg X))
    have hdv : ‖WithLp.toLp 2 (fun i => Δ (v i) ζ)‖≤2*c := by
      calc _ ≤ c*columnNorm v*‖ζ‖ := hcol v ζ
        _ ≤ c*1*2 := by gcongr
        _ = 2*c := by ring
    have hdxv : ‖WithLp.toLp 2 (fun i => Δ (∑ j, X i j*v j) ζ)‖≤2*c*‖X‖ := by
      calc _ ≤ c*columnNorm (fun i => ∑ j, X i j*v j)*‖ζ‖ := hcol _ ζ
        _ ≤ c*‖X‖*2 := by gcongr
        _ = 2*c*‖X‖ := by ring
    have hlam : ‖matrixAction (fun i j => lam (X i j))
        (WithLp.toLp 2 (fun i => Δ (v i) ζ))‖≤2*c*‖X‖ := by
      calc _ ≤ ‖matrixRepresentation lam X‖*‖WithLp.toLp 2 (fun i => Δ (v i) ζ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖X‖*(2*c) := by gcongr; exact matrixRepresentation_norm_le lam X
        _ = 2*c*‖X‖ := by ring
    dsimp only [D]
    rw [derivation_matrix_column σ lam Δ hΔ]
    exact (norm_sub_le _ _).trans (by linarith)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro ξ hξ
  have hclosed : IsClosed {x : PiLp 2 (fun _ : ι => H) | ‖D x‖≤4*c*‖X‖} :=
    isClosed_le (D.continuous.norm) continuous_const
  apply hclosed.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨ζ,v,hζ,hv,ha⟩ := approximate_unit_column σ Ω hΩ ξ hξ ε hε
  exact ⟨WithLp.toLp 2 (fun i => σ (v i) ζ),hbound ζ v hζ hv,by rwa [dist_eq_norm]⟩
end Kadison.CyclicColumns
end
end
end
end OAI
-- CornerAlgebra
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison
variable {A : Type*} [CStarAlgebra A] {p : A} (hp : IsStarProjection p)
def cornerSubalgebra : NonUnitalStarSubalgebra ℂ A where
  carrier := {a | p*a=a ∧ a*p=a}
  zero_mem' := by simp
  add_mem' := by rintro a b ⟨ha, ha'⟩ ⟨hb,hb'⟩; simp [mul_add, add_mul, ha, ha', hb, hb']
  mul_mem' := by rintro a b ⟨ha, ha'⟩ ⟨hb,hb'⟩; exact ⟨by rw [←mul_assoc, ha], by rw [mul_assoc, hb']⟩
  smul_mem' := by rintro c a ⟨ha,ha'⟩; simp [ha, ha']
  star_mem' := by
    rintro a ⟨ha,ha'⟩
    constructor
    · simpa only [star_mul, hp.isSelfAdjoint.star_eq] using congrArg star ha'
    · simpa only [star_mul, hp.isSelfAdjoint.star_eq] using congrArg star ha
def Corner : Type _ := ↥(cornerSubalgebra hp)
instance : CoeOut (Corner hp) A := ⟨Subtype.val⟩
instance : Ring (Corner hp) where
  __ : NonUnitalRing (Corner hp) := inferInstanceAs (NonUnitalRing (cornerSubalgebra hp))
  one := ⟨p, hp.isIdempotentElem.eq, hp.isIdempotentElem.eq⟩
  one_mul a := Subtype.ext a.property.1
  mul_one a := Subtype.ext a.property.2
instance : NormedRing (Corner hp) where
  __ : Ring (Corner hp) := inferInstance
  __ : NonUnitalNormedRing (Corner hp) := inferInstanceAs (NonUnitalNormedRing (cornerSubalgebra hp))
instance : StarRing (Corner hp) := inferInstanceAs (StarRing (cornerSubalgebra hp))
instance : Module ℂ (Corner hp) := inferInstanceAs (Module ℂ (cornerSubalgebra hp))
instance : NormedSpace ℂ (Corner hp) := inferInstanceAs (NormedSpace ℂ (cornerSubalgebra hp))
instance : IsScalarTower ℂ (Corner hp) (Corner hp) :=
  inferInstanceAs (IsScalarTower ℂ (cornerSubalgebra hp) (cornerSubalgebra hp))
instance : SMulCommClass ℂ (Corner hp) (Corner hp) :=
  inferInstanceAs (SMulCommClass ℂ (cornerSubalgebra hp) (cornerSubalgebra hp))
instance : Algebra ℂ (Corner hp) := Algebra.ofModule smul_mul_assoc mul_smul_comm
instance : NormedAlgebra ℂ (Corner hp) where
  norm_smul_le := norm_smul_le
instance : StarModule ℂ (Corner hp) := inferInstanceAs (StarModule ℂ (cornerSubalgebra hp))
instance : CStarRing (Corner hp) where
  norm_mul_self_le x := (CStarRing.norm_star_mul_self (x := (x : A))).symm.le
lemma cornerSubalgebra_closed : IsClosed ((cornerSubalgebra hp : NonUnitalStarSubalgebra ℂ A) : Set A) :=
  (isClosed_eq (by fun_prop : Continuous (fun a : A => p*a)) continuous_id).inter
    (isClosed_eq (by fun_prop : Continuous (fun a : A => a*p)) continuous_id)
instance : CompleteSpace (Corner hp) := (cornerSubalgebra_closed hp).completeSpace_coe
instance : CStarAlgebra (Corner hp) where
@[simp] lemma corner_one : ((1 : Corner hp) : A) = p := rfl
@[simp] lemma corner_add (a b : Corner hp) : ((a+b : Corner hp) : A) = (a : A)+(b : A) := rfl
@[simp] lemma corner_mul (a b : Corner hp) : ((a*b : Corner hp) : A) = (a : A)*(b : A) := rfl
@[simp] lemma corner_star (a : Corner hp) : ((star a : Corner hp) : A) = star (a : A) := rfl
@[simp] lemma corner_norm (a : Corner hp) : ‖a‖=‖(a : A)‖ := rfl
end Kadison
namespace Kadison
variable {A : Type*} [CStarAlgebra A] {p : A} (hp : IsStarProjection p)
instance cornerOrder : PartialOrder (Corner hp) := CStarAlgebra.spectralOrder (Corner hp)
instance cornerStarOrdered : StarOrderedRing (Corner hp) := CStarAlgebra.spectralOrderedRing (Corner hp)
def cornerInclusion : Corner hp →⋆ₙₐ[ℂ] A := NonUnitalStarSubalgebraClass.subtype (cornerSubalgebra hp)
@[simp] lemma cornerInclusion_apply (a : Corner hp) : cornerInclusion hp a = (a : A) := rfl
variable [PartialOrder A] [StarOrderedRing A]
open scoped ComplexOrder
def cornerFunctional (τ : A →ₚ[ℂ] ℂ) (r : ℝ) (hr : 0<r) : Corner hp →ₚ[ℂ] ℂ where
  toLinearMap := r⁻¹ • (τ.toLinearMap.comp (cornerSubalgebra hp).toSubmodule.subtype)
  monotone' := by
    intro a b hab
    have hc : (a : A) ≤ (b : A) :=
      @NonUnitalStarRingHom.map_le_map_of_map_star (Corner hp) A _ (cornerOrder hp)
        _ (cornerStarOrdered hp) _ _ _ _ (NonUnitalStarRingHomClass.toNonUnitalStarRingHom (cornerInclusion hp)) a b hab
    exact smul_le_smul_of_nonneg_left (τ.monotone hc) (inv_nonneg.mpr hr.le)
@[simp] lemma cornerFunctional_apply (τ : A →ₚ[ℂ] ℂ) {r : ℝ} (hr : 0<r) (a : Corner hp) :
    cornerFunctional hp τ r hr a = r⁻¹ • τ (a : A) := rfl
lemma cornerFunctional_normalized (τ : A →ₚ[ℂ] ℂ) {r : ℝ} (hr : 0<r)
    (hτ : τ p = (r : ℂ)) : cornerFunctional hp τ r hr 1=1 := by
  simp only [cornerFunctional_apply, corner_one, hτ, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one]
lemma cornerFunctional_tracial (τ : A →ₚ[ℂ] ℂ) {r : ℝ} (hr : 0<r)
    (hτ : ∀ a b : A, τ (a*b)=τ (b*a)) (a b : Corner hp) :
    cornerFunctional hp τ r hr (a*b)=cornerFunctional hp τ r hr (b*a) := by
  simp only [cornerFunctional_apply, corner_mul, hτ (a : A) (b : A)]
lemma cornerFunctional_faithful (τ : A →ₚ[ℂ] ℂ) {r : ℝ} (hr : 0<r)
    (hτ : ∀ a : A, τ (star a*a)=0 → a=0) (a : Corner hp)
    (ha : cornerFunctional hp τ r hr (star a*a)=0) : a=0 := by
  apply Subtype.ext
  apply hτ
  simpa only [cornerFunctional_apply, corner_mul, corner_star,
    smul_eq_zero, inv_eq_zero, hr.ne', false_or] using ha
end Kadison
end
end
end
end OAI
-- MatrixCornerHilbert
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap
namespace Kadison.MatrixCornerHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def fixedSpace (p : H →L[ℂ] H) : Submodule ℂ H := (p-1).ker
omit [CompleteSpace H] in
@[simp] lemma mem_fixedSpace (p : H →L[ℂ] H) (x : H) : x∈fixedSpace p ↔ p x=x := by
  change p x-x=0 ↔ p x=x
  exact sub_eq_zero
instance (p : H →L[ℂ] H) : IsClosed ((fixedSpace p : Submodule ℂ H) : Set H) :=
  (p-1).isClosed_ker
instance (p : H →L[ℂ] H) : CompleteSpace (fixedSpace p) :=
  (p-1).isClosed_ker.completeSpace_coe
omit [CompleteSpace H] in
lemma fixed_apply (p : H →L[ℂ] H) (x : fixedSpace p) : p x=x :=
  (mem_fixedSpace p x).mp x.property
def insert (p v : H →L[ℂ] H) (hv : star v*v=p) : fixedSpace p →ₗᵢ[ℂ] H where
  toLinearMap := v.toLinearMap.comp (fixedSpace p).subtype
  norm_map' x := by
    have he : ‖v x‖^2=‖(x:H)‖^2 := by
      rw [@norm_sq_eq_re_inner ℂ H _ _, @norm_sq_eq_re_inner ℂ H _ _,←adjoint_inner_right]
      have hx : v.adjoint (v x)=p x := congrArg (fun T : H →L[ℂ] H => T x) hv
      rw [hx,fixed_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
@[simp] lemma insert_apply (p v : H →L[ℂ] H) (hv : star v*v=p) (x : fixedSpace p) :
    insert p v hv x=v x := rfl
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (p : H →L[ℂ] H) (v : ι → H →L[ℂ] H)
  (hcol : ∀ i j, star (v i)*v j=if i=j then p else 0)
  (hinit : ∀ i, p*star (v i)=star (v i))
  (htotal : ∑ i, v i*star (v i)=1)
def matrixInsert (i : ι) : fixedSpace p →ₗᵢ[ℂ] H :=
  insert p (v i) (by simpa using hcol i i)
include hinit in
omit [Fintype ι] [DecidableEq ι] in
lemma adjoint_mem_fixed (i : ι) (x : H) : (star (v i)) x∈fixedSpace p := by
  rw [mem_fixedSpace]
  exact congrArg (fun T : H →L[ℂ] H => T x) (hinit i)
include hcol in
omit [Fintype ι] in
lemma matrixInsert_orthogonal : OrthogonalFamily ℂ (fun _ : ι => fixedSpace p)
    (matrixInsert p v hcol) := by
  intro i j hij x y
  change inner ℂ (v i x) (v j y)=0
  rw [←adjoint_inner_right]
  have he : (v i).adjoint (v j y)=0 := by
    simpa only [if_neg hij,zero_apply,mul_apply_eq_comp,star_eq_adjoint] using congrArg (fun T : H →L[ℂ] H => T y) (hcol i j)
  rw [he,inner_zero_right]
include hinit in
omit [Fintype ι] in
lemma matrixInsert_adjoint (i : ι) (x : H) :
    (((matrixInsert p v hcol i).toContinuousLinearMap.adjoint x : fixedSpace p) : H)=
      (star (v i)) x := by
  have he : (matrixInsert p v hcol i).toContinuousLinearMap.adjoint x=
      (⟨(star (v i)) x,adjoint_mem_fixed p v hinit i x⟩ : fixedSpace p) := by
    apply ext_inner_left ℂ
    intro y
    rw [adjoint_inner_right]
    change inner ℂ (v i (y:H)) x=inner ℂ (y:H) ((v i).adjoint x)
    rw [adjoint_inner_right]
  exact congrArg (fun y : fixedSpace p => (y:H)) he
include hinit htotal in
lemma matrixInsert_isHilbertSum : IsHilbertSum ℂ (fun _ : ι => fixedSpace p)
    (matrixInsert p v hcol) := by
  apply IsHilbertSum.mk (matrixInsert_orthogonal p v hcol)
  intro x _
  have hx : ∑ i, v i ((star (v i)) x)=x := by
    simpa only [sum_apply,mul_apply_eq_comp,one_apply_eq_self] using
      congrArg (fun T : H →L[ℂ] H => T x) htotal
  rw [←hx]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.le_topologicalClosure
  apply Submodule.mem_iSup_of_mem i
  exact ⟨⟨(star (v i)) x,adjoint_mem_fixed p v hinit i x⟩,rfl⟩
end Kadison.MatrixCornerHilbert
end
end
end
end OAI
-- ReducingRepresentation
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap
namespace Kadison.ReducingRepresentation
variable {A H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (K : Submodule ℂ H) [CompleteSpace K]
  (hinv : ∀ (a : A) (x : H), x∈K → σ a x∈K)
def restrict : A →⋆ₐ[ℂ] (K →L[ℂ] K) where
  toFun a := (σ a).restrict (hinv a)
  map_one' := by ext x; change σ 1 (x:H)=x; simp
  map_mul' a b := by ext x; change σ (a*b) (x:H)=σ a (σ b x); rw [map_mul]; rfl
  map_add' a b := by ext x; change σ (a+b) (x:H)=σ a x+σ b x; rw [map_add]; rfl
  map_zero' := by ext x; change σ 0 (x:H)=0; simp
  commutes' c := by
    ext x
    change σ (algebraMap ℂ A c) (x:H)=c • (x:H)
    simp only [Algebra.algebraMap_eq_smul_one,map_smul,map_one,smul_apply,one_apply_eq_self]
  map_star' a := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    change inner ℂ (y:H) (σ (star a) (x:H)) = inner ℂ y (((σ a).restrict (hinv a)).adjoint x)
    rw [adjoint_inner_right]
    change inner ℂ (y:H) (σ (star a) (x:H))=inner ℂ (σ a (y:H)) (x:H)
    rw [map_star,star_eq_adjoint,adjoint_inner_right]
@[simp] lemma restrict_apply (a : A) (x : K) :
    (restrict σ K hinv a x:H)=σ a x := rfl
variable {p : A} (hp : IsStarProjection p)
def corner : Corner hp →⋆ₐ[ℂ] (MatrixCornerHilbert.fixedSpace (σ p) →L[ℂ]
    MatrixCornerHilbert.fixedSpace (σ p)) where
  toFun a := (σ (a:A)).restrict (by
    intro x hx
    rw [MatrixCornerHilbert.mem_fixedSpace] at hx ⊢
    change (σ p*σ (a:A)) x=σ (a:A) x
    rw [←map_mul,a.property.1])
  map_one' := by
    ext x
    exact MatrixCornerHilbert.fixed_apply (σ p) x
  map_mul' a b := by ext x; change σ ((a:A)*(b:A)) (x:H)=σ (a:A) (σ (b:A) x); rw [map_mul]; rfl
  map_add' a b := by ext x; change σ ((a:A)+(b:A)) (x:H)=σ (a:A) x+σ (b:A) x; rw [map_add]; rfl
  map_zero' := by ext x; change σ 0 (x:H)=0; simp
  commutes' c := by
    ext x
    change σ (c • p) (x:H)=c • (x:H)
    rw [map_smul,smul_apply,MatrixCornerHilbert.fixed_apply]
  map_star' a := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [star_eq_adjoint,adjoint_inner_right]
    change inner ℂ (y:H) (σ (star (a:A)) (x:H))=inner ℂ (σ (a:A) (y:H)) (x:H)
    rw [map_star,star_eq_adjoint,adjoint_inner_right]
@[simp] lemma corner_apply (a : Corner hp) (x : MatrixCornerHilbert.fixedSpace (σ p)) :
    (corner σ hp a x:H)=σ (a:A) x := rfl
end Kadison.ReducingRepresentation
end
end
end
end OAI
-- ModuleZeroExtension
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap
namespace Kadison.ReducingRepresentation
variable {A H F : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (F →L[ℂ] F))
variable (K : Submodule ℂ H) [CompleteSpace K]
  (hinv : ∀ (a : A) (x : H), x∈K → σ a x∈K)
lemma project_intertwines (a : A) (x : H) :
    K.orthogonalProjectionOnto (σ a x)=restrict σ K hinv a (K.orthogonalProjectionOnto x) := by
  apply Subtype.ext
  have hm : K.starProjection*σ a=σ a*K.starProjection :=
    projection_commutes_of_invariant K (σ a) (hinv a)
      (by simpa only [←map_star] using hinv (star a))
  exact congrArg (fun T : H →L[ℂ] H => T x) hm
def extendZero (T : K →L[ℂ] F) : H →L[ℂ] F := T.comp K.orthogonalProjectionOnto
omit [CompleteSpace H] [CompleteSpace F] in
@[simp] lemma extendZero_subtype (T : K →L[ℂ] F) (x : K) :
    extendZero (K := K) T (x:H)=T x := by simp [extendZero]
include hinv in
lemma extendZero_intertwines (T : K →L[ℂ] F)
    (hT : ∀ a : A, T.comp (restrict σ K hinv a)=(ρ a).comp T) (a : A) :
    (extendZero (K := K) T).comp (σ a)=(ρ a).comp (extendZero (K := K) T) := by
  ext x
  change T (K.orthogonalProjectionOnto (σ a x))=ρ a (T (K.orthogonalProjectionOnto x))
  rw [project_intertwines σ K hinv]
  exact congrArg (fun L : K →L[ℂ] F => L (K.orthogonalProjectionOnto x)) (hT a)
omit [CompleteSpace H] [CompleteSpace F] in
lemma norm_sub_extendZero_apply_le (G : H →L[ℂ] F) (T : K →L[ℂ] F)
    (δ : ℝ) (hδ : ‖G.comp K.subtypeL-T‖≤δ) (x : K) :
    ‖G (x:H)-extendZero (K := K) T (x:H)‖≤δ*‖(x:H)‖ := by
  rw [extendZero_subtype]
  exact ((G.comp K.subtypeL-T).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hδ (norm_nonneg x))
end Kadison.ReducingRepresentation
end
end
end
end OAI
-- CyclicSpatialImplementation
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace
namespace Kadison.CyclicSpatial
open OperatorAmplification CyclicColumns ReducingRepresentation
variable {A H ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι]
local instance : DecidableEq ι := Classical.decEq ι
@[simp] lemma represented_matrix_apply (lam : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (X : CStarMatrix ι ι A) (x : SumSpace (H:=H) ι) (i : ι) :
    matrixRepresentation lam X x i=∑ j,lam (X i j) (x j) :=
  matrixAction_apply _ _ _
lemma matrixRepresentation_injective (lam : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hlam : Function.Injective lam) :
    Function.Injective (matrixRepresentation (ι:=ι) lam) := by
  intro X Y h
  apply CStarMatrix.ext
  intro i j
  apply hlam
  ext x
  have hh := congrArg (fun T : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι =>
    T (single ι j x) i) h
  simpa [matrixRepresentation,matrixAction_apply,single_apply,apply_ite] using hh
lemma matrixRepresentation_norm_eq (lam : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hlam : Function.Injective lam) (X : CStarMatrix ι ι A) :
    ‖matrixRepresentation lam X‖=‖X‖ :=
  NonUnitalStarAlgHom.norm_map (matrixRepresentation (ι:=ι) lam).toNonUnitalStarAlgHom
    (matrixRepresentation_injective lam hlam) X
variable (lam : A →⋆ₐ[ℂ] (H →L[ℂ] H))
  (K : Submodule ℂ H) [CompleteSpace K]
  (hinv : ∀ (a : A) (x : H), x∈K → lam a x∈K)
local instance : NormedAddCommGroup (K →L[ℂ] H) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℂ (K →L[ℂ] H) := ContinuousLinearMap.toNormedSpace
def delta (G : K →L[ℂ] H) : A →L[ℂ] (K →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun a := G.comp (restrict lam K hinv a)-(lam a).comp G
      map_add' a b := by simp [map_add,ContinuousLinearMap.comp_add,
        ContinuousLinearMap.add_comp,add_sub_add_comm]
      map_smul' z a := by simp [map_smul,ContinuousLinearMap.smul_comp,smul_sub] }
    (2*‖G‖) (by
      intro a
      change ‖G.comp (restrict lam K hinv a)-(lam a).comp G‖≤(2*‖G‖)*‖a‖
      calc
        _ ≤ ‖G.comp (restrict lam K hinv a)‖+‖(lam a).comp G‖ := norm_sub_le _ _
        _ ≤ ‖G‖*‖restrict lam K hinv a‖+‖lam a‖*‖G‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
        _ ≤ ‖G‖*‖a‖+‖a‖*‖G‖ := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le (restrict lam K hinv) a) (norm_nonneg G))
            (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le lam a) (norm_nonneg G))
        _ = (2*‖G‖)*‖a‖ := by ring)
@[simp] lemma delta_apply (G : K →L[ℂ] H) (a : A) :
    delta lam K hinv G a=G.comp (restrict lam K hinv a)-(lam a).comp G := rfl
lemma delta_derivation (G : K →L[ℂ] H) (a b : A) :
    delta lam K hinv G (a*b)=(delta lam K hinv G a).comp (restrict lam K hinv b)+
      (lam a).comp (delta lam K hinv G b) := by
  ext x
  simp only [delta_apply,map_mul,_root_.sub_apply,_root_.add_apply,
    ContinuousLinearMap.comp_apply,mul_apply_eq_comp,map_sub]
  abel
omit [CompleteSpace H] in
lemma projection_tuple_norm_le (x : SumSpace (H:=H) ι) :
    ‖WithLp.toLp 2 (fun i => K.orthogonalProjectionOnto (x i))‖≤‖x‖ := by
  have hh : ‖WithLp.toLp 2 (fun i => K.orthogonalProjectionOnto (x i))‖^2≤‖x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (K.norm_orthogonalProjectionOnto_apply_le (x i)) 2)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh
lemma extension_matrix_commutator (G : K →L[ℂ] H) (X : CStarMatrix ι ι A)
    (x : SumSpace (H:=H) ι) :
    (diagonal (H:=H) ι (extendZero (K:=K) G)*matrixRepresentation lam X-
      matrixRepresentation lam X*diagonal (H:=H) ι (extendZero (K:=K) G)) x =
    matrixAction (fun i j => delta lam K hinv G (X i j))
      (WithLp.toLp 2 (fun i => K.orthogonalProjectionOnto (x i))) := by
  ext i
  simp only [_root_.sub_apply,mul_apply_eq_comp,PiLp.sub_apply,diagonal_apply,
    represented_matrix_apply,matrixAction_apply,extendZero,ContinuousLinearMap.comp_apply,
    map_sum,delta_apply,Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [project_intertwines lam K hinv]
lemma extension_matrix_norm_bound
    (G : K →L[ℂ] H) (Ω : K)
    (hΩ : DenseRange (fun a : A => restrict lam K hinv a Ω))
    {c : ℝ} (hc : 0≤c)
    (hcol : ∀ (v : ι → A) (ζ : K),
      ‖WithLp.toLp 2 (fun i => delta lam K hinv G (v i) ζ)‖≤c*columnNorm v*‖ζ‖)
    (X : CStarMatrix ι ι A) :
    ‖diagonal (H:=H) ι (extendZero (K:=K) G)*matrixRepresentation lam X-
      matrixRepresentation lam X*diagonal (H:=H) ι (extendZero (K:=K) G)‖≤4*c*‖X‖ := by
  have hcb := cyclic_matrix_bound (restrict lam K hinv) lam (delta lam K hinv G)
    (delta_derivation lam K hinv G) Ω hΩ c hc hcol X
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [extension_matrix_commutator lam K hinv]
  calc
    _ ≤ ‖matrixAction (fun i j => delta lam K hinv G (X i j))‖*
        ‖WithLp.toLp 2 (fun i => K.orthogonalProjectionOnto (x i))‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ (4*c*‖X‖)*‖x‖ := mul_le_mul hcb (projection_tuple_norm_le K x)
      (norm_nonneg _) (by positivity)
theorem extension_amplified_bound (M : VonNeumannAlgebra H)
    (hlam : Function.Injective lam) (hrange : Set.range lam=(M : Set (H →L[ℂ] H)))
    (G : K →L[ℂ] H) (Ω : K)
    (hΩ : DenseRange (fun a : A => restrict lam K hinv a Ω))
    {c : ℝ} (hc : 0≤c)
    (hcol : ∀ (n : ℕ) (v : Fin n → A) (ζ : K),
      ‖WithLp.toLp 2 (fun i => delta lam K hinv G (v i) ζ)‖≤c*columnNorm v*‖ζ‖) :
    WOTDistance.AmplifiedBound M (extendZero (K:=K) G) (4*c) := by
  classical
  intro n T hT
  have hex : ∀ i j,∃ a : A,lam a=entry (Fin n) T i j := by
    intro i j
    change entry (Fin n) T i j∈Set.range lam
    rw [hrange]
    exact hT i j
  choose a ha using hex
  let X : CStarMatrix (Fin n) (Fin n) A := CStarMatrix.ofMatrix a
  have hX : matrixRepresentation lam X=T := by
    rw [←reconstruct (Fin n) T]
    change matrixAction (fun i j => lam (X i j)) = matrixAction (entry (Fin n) T)
    congr 1
    funext i j
    exact ha i j
  have hcb := extension_matrix_norm_bound lam K hinv G Ω hΩ hc (hcol n) X
  rw [←matrixRepresentation_norm_eq lam hlam X,hX] at hcb
  exact hcb
omit [PartialOrder A] [StarOrderedRing A] [CompleteSpace H] in
lemma restriction_distance_bound (G : K →L[ℂ] H) (T : H →L[ℂ] H)
    {c : ℝ} (hc : 0≤c) (hn : ‖extendZero (K:=K) G-T‖≤c) :
    ‖G-T.comp K.subtypeL‖≤c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  have he : (G-T.comp K.subtypeL) x=(extendZero (K:=K) G-T) (x:H) := by
    change G x-T (x:H)=extendZero (K:=K) G (x:H)-T (x:H)
    rw [extendZero_subtype]
  rw [he]
  exact ((extendZero (K:=K) G-T).le_opNorm (x:H)).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
theorem exists_cyclic_intertwiner (M : VonNeumannAlgebra H)
    (hlam : Function.Injective lam) (hrange : Set.range lam=(M : Set (H →L[ℂ] H)))
    (G : K →L[ℂ] H) (Ω : K)
    (hΩ : DenseRange (fun a : A => restrict lam K hinv a Ω))
    {c : ℝ} (hc : 0≤c)
    (hcol : ∀ (n : ℕ) (v : Fin n → A) (ζ : K),
      ‖WithLp.toLp 2 (fun i => delta lam K hinv G (v i) ζ)‖≤c*columnNorm v*‖ζ‖) :
    ∃ T : K →L[ℂ] H, (∀ a : A,T.comp (restrict lam K hinv a)=(lam a).comp T) ∧
      ‖G-T‖≤4*c := by
  obtain ⟨T,hT,hn⟩ := WOTDistance.exists_commutant_approximation M
    (extendZero (K:=K) G) (by positivity)
    (extension_amplified_bound lam K hinv M hlam hrange G Ω hΩ hc hcol)
  refine ⟨T.comp K.subtypeL,?_,?_⟩
  · intro a
    ext x
    have ha : lam a∈M := by
      change lam a ∈ (M : Set (H →L[ℂ] H))
      rw [←hrange]
      exact Set.mem_range_self a
    have he := (VonNeumannAlgebra.mem_commutant_iff.mp hT) (lam a) ha
    exact (congrArg (fun R : H →L[ℂ] H => R (x:H)) he).symm
  · exact restriction_distance_bound K G T (by positivity) hn
end Kadison.CyclicSpatial
end
end
end
end OAI
-- ScalarUltralimit
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace BoundedContinuousFunction
open Filter
namespace Kadison.ScalarUltralimit
variable {ι : Type*}
lemma exists_limit (ω : Ultrafilter ι) (f : ι → ℂ) (C : ℝ)
    (hf : ∀ i, ‖f i‖≤C) : ∃ z : ℂ, ‖z‖≤C ∧ Tendsto f (ω : Filter ι) (𝓝 z) := by
  obtain ⟨z,hz,hl⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds
    (ω.map f) (by
      rw [Ultrafilter.coe_map,Filter.map_le_iff_le_comap,Filter.comap_principal]
      exact Filter.le_principal_iff.mpr (Filter.Eventually.of_forall (fun i => by
        simpa only [Metric.mem_closedBall,dist_zero_right] using hf i)))
  exact ⟨z,by simpa only [Metric.mem_closedBall,dist_zero_right] using hz,hl⟩
def limit (ω : Ultrafilter ι) (f : ι → ℂ) (hf : ∃ C : ℝ, ∀ i, ‖f i‖≤C) : ℂ :=
  (exists_limit ω f hf.choose hf.choose_spec).choose
lemma tendsto_limit (ω : Ultrafilter ι) (f : ι → ℂ) (hf : ∃ C : ℝ, ∀ i, ‖f i‖≤C) :
    Tendsto f (ω : Filter ι) (𝓝 (limit ω f hf)) :=
  (exists_limit ω f hf.choose hf.choose_spec).choose_spec.2
lemma norm_limit_le (ω : Ultrafilter ι) (f : ι → ℂ) (hf : ∃ C : ℝ, ∀ i, ‖f i‖≤C)
    (C : ℝ) (hC : ∀ᶠ i in (ω : Filter ι), ‖f i‖≤C) : ‖limit ω f hf‖≤C :=
  le_of_tendsto (tendsto_limit ω f hf).norm hC
lemma limit_eq_of_tendsto (ω : Ultrafilter ι) (f : ι → ℂ)
    (hf : ∃ C : ℝ, ∀ i, ‖f i‖≤C) {z : ℂ} (hz : Tendsto f (ω : Filter ι) (𝓝 z)) :
    limit ω f hf=z := tendsto_nhds_unique (tendsto_limit ω f hf) hz
variable (ω : Ultrafilter ι)
variable [TopologicalSpace ι]
def value (f : ι →ᵇ ℂ) : ℂ := limit ω f ⟨‖f‖,fun i => f.norm_coe_le_norm i⟩
lemma tendsto_value (f : ι →ᵇ ℂ) : Tendsto f (ω : Filter ι) (𝓝 (value ω f)) :=
  tendsto_limit ω f _
lemma value_add (f g : ι →ᵇ ℂ) : value ω (f+g)=value ω f+value ω g := by
  exact tendsto_nhds_unique (tendsto_value ω _) ((tendsto_value ω f).add (tendsto_value ω g))
lemma value_mul (f g : ι →ᵇ ℂ) : value ω (f*g)=value ω f*value ω g := by
  exact tendsto_nhds_unique (tendsto_value ω _) ((tendsto_value ω f).mul (tendsto_value ω g))
lemma value_smul (a : ℂ) (f : ι →ᵇ ℂ) : value ω (a • f)=a • value ω f := by
  exact tendsto_nhds_unique (tendsto_value ω _) (tendsto_const_nhds.smul (tendsto_value ω f))
lemma value_star (f : ι →ᵇ ℂ) : value ω (star f)=star (value ω f) := by
  exact tendsto_nhds_unique (tendsto_value ω _) (tendsto_value ω f).star
lemma value_const (a : ℂ) : value ω (BoundedContinuousFunction.const ι a)=a := by
  exact tendsto_nhds_unique (tendsto_value ω _) tendsto_const_nhds
lemma value_norm_le (f : ι →ᵇ ℂ) : ‖value ω f‖≤‖f‖ :=
  norm_limit_le ω _ _ _ (Filter.Eventually.of_forall (fun i => f.norm_coe_le_norm i))
def hom : (ι →ᵇ ℂ) →⋆ₐ[ℂ] ℂ where
  toFun := value ω
  map_one' := value_const ω 1
  map_zero' := value_const ω 0
  map_add' := value_add ω
  map_mul' := value_mul ω
  commutes' := fun a => value_const ω a
  map_star' := value_star ω
lemma nonneg_value_re (f : ι →ᵇ ℂ) (hf : ∀ᶠ i in (ω : Filter ι), 0≤(f i).re) :
    0≤(value ω f).re := ge_of_tendsto (Complex.continuous_re.tendsto _ |>.comp (tendsto_value ω f)) hf
end Kadison.ScalarUltralimit
end
end
end
end OAI
-- HilbertSequence
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace BoundedContinuousFunction
open Filter UniformSpace Completion
namespace Kadison.HilbertSequence
variable (ω : Ultrafilter ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
structure Pre (ω : Ultrafilter ℕ) (H : Type*) [NormedAddCommGroup H] where
  seq : ℕ →ᵇ H
def equiv : Pre ω H ≃ (ℕ →ᵇ H) where
  toFun := Pre.seq
  invFun := Pre.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
instance : AddCommGroup (Pre ω H) := (equiv ω H).addCommGroup
instance : Module ℂ (Pre ω H) := (equiv ω H).addEquiv.module ℂ
omit [InnerProductSpace ℂ H] in
@[simp] lemma seq_add (x y : Pre ω H) (i : ℕ) : (x+y).seq i=x.seq i+y.seq i := rfl
@[simp] lemma seq_smul (r : ℂ) (x : Pre ω H) (i : ℕ) : (r • x).seq i=r • x.seq i := rfl
omit [InnerProductSpace ℂ H] in
@[simp] lemma seq_zero (i : ℕ) : (0 : Pre ω H).seq i=0 := rfl
lemma inner_bounded (x y : Pre ω H) : ∃ C : ℝ, ∀ i,
    ‖inner ℂ (x.seq i) (y.seq i)‖≤C := by
  refine ⟨‖x.seq‖*‖y.seq‖,fun i => ?_⟩
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (x.seq.norm_coe_le_norm i)
    (y.seq.norm_coe_le_norm i) (norm_nonneg _) (norm_nonneg _))
def form (x y : Pre ω H) : ℂ :=
  ScalarUltralimit.limit ω (fun i => inner ℂ (x.seq i) (y.seq i)) (inner_bounded ω H x y)
lemma tendsto_form (x y : Pre ω H) :
    Tendsto (fun i => inner ℂ (x.seq i) (y.seq i)) (ω : Filter ℕ) (𝓝 (form ω H x y)) :=
  ScalarUltralimit.tendsto_limit ω _ _
instance core : PreInnerProductSpace.Core ℂ (Pre ω H) where
  inner := form ω H
  conj_inner_symm x y := by
    apply tendsto_nhds_unique _ (tendsto_form ω H x y)
    simpa only [RCLike.star_def,inner_conj_symm] using (tendsto_form ω H y x).star
  re_inner_nonneg x := by
    apply ge_of_tendsto (Complex.continuous_re.tendsto _ |>.comp (tendsto_form ω H x x))
    exact Filter.Eventually.of_forall (fun i => (inner_self_nonneg (𝕜 := ℂ) (x := x.seq i)))
  add_left x y z := by
    apply tendsto_nhds_unique (tendsto_form ω H (x+y) z)
    simpa only [seq_add,inner_add_left] using (tendsto_form ω H x z).add (tendsto_form ω H y z)
  smul_left x y r := by
    apply tendsto_nhds_unique (tendsto_form ω H (r • x) y)
    simpa only [seq_smul,inner_smul_left] using tendsto_const_nhds.mul (tendsto_form ω H x y)
instance : SeminormedAddCommGroup (Pre ω H) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := core ω H)
instance : InnerProductSpace ℂ (Pre ω H) := InnerProductSpace.ofCore (core ω H)
@[simp] lemma pre_inner (x y : Pre ω H) : inner ℂ x y=form ω H x y := rfl
lemma tendsto_inner (x y : Pre ω H) :
    Tendsto (fun i => inner ℂ (x.seq i) (y.seq i)) (ω : Filter ℕ) (𝓝 (inner ℂ x y)) :=
  tendsto_form ω H x y
lemma tendsto_norm (x : Pre ω H) :
    Tendsto (fun i => ‖x.seq i‖) (ω : Filter ℕ) (𝓝 ‖x‖) := by
  have h := (Complex.continuous_re.tendsto _ |>.comp (tendsto_inner ω H x x)).sqrt
  simpa only [Function.comp_apply, ← RCLike.re_to_complex, inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] using h
abbrev Space := Completion (Pre ω H)
lemma norm_coe_tendsto (x : Pre ω H) :
    Tendsto (fun i => ‖x.seq i‖) (ω : Filter ℕ) (𝓝 ‖(x : Space ω H)‖) := by
  rw [Completion.norm_coe]
  exact tendsto_norm ω H x
lemma coe_eq_zero_iff (x : Pre ω H) : (x : Space ω H)=0 ↔
    Tendsto (fun i => ‖x.seq i‖) (ω : Filter ℕ) (𝓝 0) := by
  constructor
  · intro hx
    simpa only [hx,norm_zero] using norm_coe_tendsto ω H x
  · intro hx
    apply norm_eq_zero.mp
    exact tendsto_nhds_unique (norm_coe_tendsto ω H x) hx
def constantPre (x : H) : Pre ω H := ⟨BoundedContinuousFunction.const ℕ x⟩
lemma norm_constantPre (x : H) : ‖constantPre ω H x‖=‖x‖ :=
  tendsto_nhds_unique (tendsto_norm ω H _) tendsto_const_nhds
def constantPreMap : H →ₗᵢ[ℂ] Pre ω H where
  toFun := constantPre ω H
  map_add' := by
    intro x y
    apply (equiv ω H).injective
    apply BoundedContinuousFunction.ext
    intro i
    rfl
  map_smul' := by
    intro r x
    apply (equiv ω H).injective
    apply BoundedContinuousFunction.ext
    intro i
    rfl
  norm_map' := norm_constantPre ω H
def constant : H →ₗᵢ[ℂ] Space ω H :=
  (toComplₗᵢ : Pre ω H →ₗᵢ[ℂ] Space ω H).comp (constantPreMap ω H)
@[simp] lemma constant_apply (x : H) : constant ω H x=(constantPre ω H x : Space ω H) := rfl
end Kadison.HilbertSequence
end
end
end
end OAI
-- LittleGrothendieck
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace
open Filter Set
namespace Kadison.LittleGrothendieck
lemma second_deriv_nonpos {f : ℝ → ℝ} {t d : ℝ}
    (hm : IsLocalMax f t) (hc : ContinuousAt f t)
    (h : HasDerivAt (deriv f) d t) : d ≤ 0 := by
  by_contra! hd
  have hmin := isLocalMin_of_deriv_deriv_pos (by rwa [h.deriv]) hm.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 t] fun _ => f t := by
    filter_upwards [hm,hmin] with x hx hy
    exact le_antisymm hx hy
  have hz := heq.deriv.deriv_eq
  rw [h.deriv, deriv_const', deriv_const] at hz
  exact (ne_of_gt hd) hz
variable {A E : Type*} [CStarAlgebra A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem selfAdjoint_square_at_unitary_max
    (T : A →L[ℂ] E) (u : unitary A)
    (hu : ∀ v : unitary A, ‖T (v:A)‖ ≤ ‖T (u:A)‖)
    (a : A) (ha : IsSelfAdjoint a) :
    ‖T ((u:A)*a)‖^2 ≤ (inner ℂ (T (u:A)) (T ((u:A)*(a*a)))).re := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let b : A := Complex.I • a
  let c : ℝ → A := fun t => (u:A)*NormedSpace.exp (t • b)
  have hc (t : ℝ) : HasDerivAt c (c t*b) t := by
    simpa only [c, mul_assoc] using (hasDerivAt_exp_smul_const b t).const_mul (u:A)
  let v : ℝ → E := fun t => T (c t)
  let v' : ℝ → E := fun t => T (c t*b)
  have hv (t : ℝ) : HasDerivAt v (v' t) t := by
    exact (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hc t)
  have hv' (t : ℝ) : HasDerivAt v' (T (c t*b*b)) t := by
    exact (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t ((hc t).mul_const b)
  let f : ℝ → ℝ := fun t => ‖v t‖^2
  have hf (t : ℝ) : HasDerivAt f (2*(inner ℂ (v t) (v' t)).re) t := by
    simpa only [f, real_inner_eq_re_inner ℂ, ← RCLike.re_to_complex] using (hv t).norm_sq
  have hfun : deriv f=fun t => 2*(inner ℂ (v t) (v' t)).re := by
    funext t
    exact (hf t).deriv
  have hsecond : HasDerivAt (deriv f)
      (2*((inner ℂ (v' 0) (v' 0)).re+
          (inner ℂ (v 0) (T (c 0*b*b))).re)) 0 := by
    rw [hfun]
    simpa only [Function.comp_apply, Complex.reCLM_apply, Complex.add_re, add_comm] using
      ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
        ((hv 0).inner ℂ (hv' 0))).const_mul 2)
  have hmax : IsLocalMax f 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have ht : NormedSpace.exp (t • b) ∈ unitary A := by
      change NormedSpace.exp (t • (Complex.I • a)) ∈ unitary A
      have hs : IsSelfAdjoint (t • a) := (IsSelfAdjoint.all t).smul ha
      rw [smul_comm t Complex.I a]
      exact (selfAdjoint.expUnitary (⟨t • a,hs⟩ : selfAdjoint A)).property
    have hh := hu (u*⟨NormedSpace.exp (t • b),ht⟩)
    apply pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simpa only [f,v,c,zero_smul,NormedSpace.exp_zero,mul_one,Submonoid.coe_mul] using hh
  have hs := second_deriv_nonpos hmax (hf 0).continuousAt hsecond
  have hzero : c 0=(u:A) := by simp [c]
  have hbb : b*b=-(a*a) := by
    simp only [b,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul]
  have hb2 : c 0*b*b=-((u:A)*(a*a)) := by rw [hzero,mul_assoc,hbb,mul_neg]
  have hvzero : v 0=T (u:A) := by simp only [v,hzero]
  have hv'zero : v' 0=Complex.I • T ((u:A)*a) := by
    simp only [v',hzero,b,mul_smul_comm,map_smul]
  rw [hvzero,hv'zero,hb2,map_neg,inner_neg_right,Complex.neg_re] at hs
  have hi : (inner ℂ (Complex.I • T ((u:A)*a)) (Complex.I • T ((u:A)*a))).re =
      ‖T ((u:A)*a)‖^2 := by simp [norm_smul, ← Complex.ofReal_pow]
  rw [hi] at hs
  linarith
theorem square_at_unitary_max
    (T : A →L[ℂ] E) (u : unitary A)
    (hu : ∀ v : unitary A, ‖T (v:A)‖ ≤ ‖T (u:A)‖) (a : A) :
    ‖T ((u:A)*a)‖^2 ≤
      (inner ℂ (T (u:A)) (T ((u:A)*(star a*a+a*star a)))).re := by
  let h : A := realPart a
  let k : A := imaginaryPart a
  have hh := selfAdjoint_square_at_unitary_max T u hu h (realPart a).property
  have hk := selfAdjoint_square_at_unitary_max T u hu k (imaginaryPart a).property
  have hsplit : T ((u:A)*a)=T ((u:A)*h)+Complex.I • T ((u:A)*k) := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart a]
    simp only [mul_add, mul_smul_comm, map_add, map_smul, h, k]
  have hn : ‖T ((u:A)*a)‖ ≤ ‖T ((u:A)*h)‖+‖T ((u:A)*k)‖ := by
    rw [hsplit]
    simpa only [norm_smul, Complex.norm_I, one_mul] using
      norm_add_le (T ((u:A)*h)) (Complex.I • T ((u:A)*k))
  have hs : ‖T ((u:A)*a)‖^2 ≤ 2*(‖T ((u:A)*h)‖^2+‖T ((u:A)*k)‖^2) := by
    nlinarith [norm_nonneg (T ((u:A)*h)), norm_nonneg (T ((u:A)*k)),
      norm_nonneg (T ((u:A)*a)), sq_nonneg (‖T ((u:A)*h)‖-‖T ((u:A)*k)‖)]
  have heq : (inner ℂ (T (u:A)) (T ((u:A)*(star a*a+a*star a)))).re =
      2*((inner ℂ (T (u:A)) (T ((u:A)*(h*h)))).re+
         (inner ℂ (T (u:A)) (T ((u:A)*(k*k)))).re) := by
    rw [star_mul_self_add_self_mul_star]
    simp only [two_smul, mul_add, map_add, inner_add_right, Complex.add_re, h, k]
    ring
  rw [heq]
  linarith
theorem sum_sq_le_at_unitary_max {ι : Type*} [Fintype ι]
    (T : A →L[ℂ] E) (u : unitary A)
    (hu : ∀ v : unitary A, ‖T (v:A)‖ ≤ ‖T (u:A)‖) (a : ι → A) :
    ∑ i, ‖T (a i)‖^2 ≤ ‖T‖^2 * (‖∑ i, star (a i)*a i‖+‖∑ i, a i*star (a i)‖) := by
  classical
  let b : ι → A := fun i => (star u:A)*a i
  have hb (i : ι) : (u:A)*b i=a i := by
    simp only [b, ← mul_assoc, Unitary.mul_star_self_of_mem u.property, one_mul]
  have hpoint (i : ι) := square_at_unitary_max T u hu (b i)
  simp only [hb] at hpoint
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  have hinner : (∑ i, (inner ℂ (T (u:A))
      (T ((u:A)*(star (b i)*b i+b i*star (b i))))).re) =
      (inner ℂ (T (u:A)) (T ((u:A)*∑ i, (star (b i)*b i+b i*star (b i))))).re := by
    simp only [Finset.mul_sum, map_sum, inner_sum, Complex.re_sum]
  rw [hinner] at hsum
  have hub : ‖T (u:A)‖ ≤ ‖T‖ := by
    calc
      _ ≤ ‖T‖*‖(u:A)‖ := T.le_opNorm _
      _ ≤ ‖T‖*1 := mul_le_mul_of_nonneg_left (by
        cases subsingleton_or_nontrivial A with
        | inl h => simpa only [Subsingleton.elim (u:A) 0, norm_zero] using (zero_le_one : (0:ℝ)≤1)
        | inr h => exact le_of_eq (CStarRing.norm_coe_unitary u)) (norm_nonneg _)
      _ = _ := mul_one _
  have hc : ‖∑ i, star (b i)*b i‖ = ‖∑ i, star (a i)*a i‖ := by
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [b, star_mul, star_star, mul_assoc]
    rw [← mul_assoc (u:A), Unitary.mul_star_self_of_mem u.property, one_mul]
  have hr : ‖∑ i, b i*star (b i)‖ = ‖∑ i, a i*star (a i)‖ := by
    have heq : (∑ i, b i*star (b i))=(star u:A)*(∑ i, a i*star (a i))*(u:A) := by
      simp only [Finset.mul_sum, Finset.sum_mul, b, star_mul, star_star, mul_assoc]
    rw [heq, CStarRing.norm_mul_coe_unitary]
    exact CStarRing.norm_coe_unitary_mul (star u) _
  calc
    _ ≤ (inner ℂ (T (u:A)) (T ((u:A)*∑ i, (star (b i)*b i+b i*star (b i))))).re := hsum
    _ ≤ ‖T (u:A)‖*‖T ((u:A)*∑ i, (star (b i)*b i+b i*star (b i)))‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖T‖*(‖T‖*‖(u:A)*∑ i, (star (b i)*b i+b i*star (b i))‖) :=
      mul_le_mul hub (T.le_opNorm _) (norm_nonneg _) (norm_nonneg _)
    _ = ‖T‖^2*‖∑ i, (star (b i)*b i+b i*star (b i))‖ := by
      rw [CStarRing.norm_coe_unitary_mul]; ring
    _ ≤ ‖T‖^2*(‖∑ i, star (b i)*b i‖+‖∑ i, b i*star (b i)‖) := by
      rw [Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)
    _ = _ := by rw [hc,hr]
end Kadison.LittleGrothendieck
end
end
end
end OAI
-- LittleGrothendieckSequence
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace BoundedContinuousFunction
open Filter Set UniformSpace Completion
namespace Kadison.LittleGrothendieck
open HilbertSequence
variable {A E : Type*} [CStarAlgebra A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
def sequenceLinear (ω : Ultrafilter ℕ) (T : A →L[ℂ] E) :
    (ℕ →ᵇ A) →ₗ[ℂ] Pre ω E where
  toFun x := ⟨T.compLeftContinuousBounded ℕ x⟩
  map_add' x y := by
    apply (equiv ω E).injective
    exact map_add (T.compLeftContinuousBounded ℕ) x y
  map_smul' z x := by
    apply (equiv ω E).injective
    exact map_smul (T.compLeftContinuousBounded ℕ) z x
@[simp] lemma sequenceLinear_seq (ω : Ultrafilter ℕ) (T : A →L[ℂ] E)
    (x : ℕ →ᵇ A) (n : ℕ) : (sequenceLinear ω T x).seq n=T (x n) := rfl
lemma sequenceLinear_bound (ω : Ultrafilter ℕ) (T : A →L[ℂ] E) (x : ℕ →ᵇ A) :
    ‖sequenceLinear ω T x‖≤‖T‖*‖x‖ := by
  apply le_of_tendsto (tendsto_norm ω E (sequenceLinear ω T x))
  exact Filter.Eventually.of_forall (fun n => (T.le_opNorm (x n)).trans
    (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm n) (norm_nonneg _)))
def sequenceMap (ω : Ultrafilter ℕ) (T : A →L[ℂ] E) :
    (ℕ →ᵇ A) →L[ℂ] Space ω E :=
  (toComplₗᵢ : Pre ω E →ₗᵢ[ℂ] Space ω E).toContinuousLinearMap.comp
    ((sequenceLinear ω T).mkContinuous ‖T‖ (sequenceLinear_bound ω T))
@[simp] lemma sequenceMap_apply (ω : Ultrafilter ℕ) (T : A →L[ℂ] E)
    (x : ℕ →ᵇ A) : sequenceMap ω T x=(sequenceLinear ω T x : Space ω E) := rfl
lemma sequenceMap_norm_le (ω : Ultrafilter ℕ) (T : A →L[ℂ] E) :
    ‖sequenceMap ω T‖≤‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [sequenceMap_apply, Completion.norm_coe]
  exact sequenceLinear_bound ω T x
lemma sequenceMap_norm_tendsto (ω : Ultrafilter ℕ) (T : A →L[ℂ] E) (x : ℕ →ᵇ A) :
    Tendsto (fun n => ‖T (x n)‖) (ω : Filter ℕ) (𝓝 ‖sequenceMap ω T x‖) :=
  norm_coe_tendsto ω E (sequenceLinear ω T x)
lemma sequenceMap_const (ω : Ultrafilter ℕ) (T : A →L[ℂ] E) (x : A) :
    sequenceMap ω T (BoundedContinuousFunction.const ℕ x)=constant ω E (T x) := rfl
lemma unitary_norm_le_one (u : unitary A) : ‖(u:A)‖≤1 := by
  cases subsingleton_or_nontrivial A with
  | inl h => simpa only [Subsingleton.elim (u:A) 0,norm_zero] using (zero_le_one : (0:ℝ)≤1)
  | inr h => exact le_of_eq (CStarRing.norm_coe_unitary u)
theorem exists_sequence_unitary_max (T : A →L[ℂ] E) :
    ∃ (ω : Ultrafilter ℕ) (u : unitary (ℕ →ᵇ A)),
      ∀ v : unitary (ℕ →ᵇ A), ‖sequenceMap ω T (v:ℕ →ᵇ A)‖ ≤
        ‖sequenceMap ω T (u:ℕ →ᵇ A)‖ := by
  classical
  let S : Set ℝ := range (fun u : unitary A => ‖T (u:A)‖)
  have hSne : S.Nonempty := ⟨‖T (1:A)‖,1,rfl⟩
  have hSb : BddAbove S := ⟨‖T‖,by
    rintro r ⟨u,rfl⟩
    exact (T.le_opNorm _).trans (by nlinarith [unitary_norm_le_one u, norm_nonneg T])⟩
  obtain ⟨r,_,hr,hmem⟩ := exists_seq_tendsto_sSup hSne hSb
  choose u hu using hmem
  let U : ℕ →ᵇ A := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => (u n:A)) 1 (fun n => unitary_norm_le_one (u n))
  have hU : U ∈ unitary (ℕ →ᵇ A) := by
    constructor <;> apply BoundedContinuousFunction.ext <;> intro n
    · exact Unitary.coe_star_mul_self (u n)
    · exact Unitary.coe_mul_star_self (u n)
  let ω : Ultrafilter ℕ := Ultrafilter.of atTop
  have hω : (ω : Filter ℕ)≤atTop := Ultrafilter.of_le _
  have hlim : ‖sequenceMap ω T U‖=sSup S := by
    apply tendsto_nhds_unique (sequenceMap_norm_tendsto ω T U)
    change Tendsto (fun n => ‖T (u n:A)‖) (ω : Filter ℕ) (𝓝 (sSup S))
    simpa only [hu] using hr.mono_left hω
  refine ⟨ω,⟨U,hU⟩,fun v => ?_⟩
  rw [show (⟨U,hU⟩ : unitary (ℕ →ᵇ A)).val=U from rfl,hlim]
  apply le_of_tendsto (sequenceMap_norm_tendsto ω T (v:ℕ →ᵇ A))
  apply Filter.Eventually.of_forall
  intro n
  have hv : (v:ℕ →ᵇ A) n ∈ unitary A := by
    constructor
    · exact congrArg (fun f : ℕ →ᵇ A => f n) (Unitary.coe_star_mul_self v)
    · exact congrArg (fun f : ℕ →ᵇ A => f n) (Unitary.coe_mul_star_self v)
  exact le_csSup hSb ⟨⟨(v:ℕ →ᵇ A) n,hv⟩,rfl⟩
theorem sum_norm_sq_le {ι : Type*} [Fintype ι] (T : A →L[ℂ] E) (a : ι → A) :
    ∑ i, ‖T (a i)‖^2 ≤ ‖T‖^2*(‖∑ i, star (a i)*a i‖+‖∑ i, a i*star (a i)‖) := by
  classical
  obtain ⟨ω,u,hu⟩ := exists_sequence_unitary_max T
  have h := sum_sq_le_at_unitary_max (sequenceMap ω T) u hu
    (fun i => BoundedContinuousFunction.const ℕ (a i))
  simp only [sequenceMap_const, LinearIsometry.norm_map] at h
  have hc : (∑ i, star (BoundedContinuousFunction.const ℕ (a i))*
      BoundedContinuousFunction.const ℕ (a i))=
      BoundedContinuousFunction.const ℕ (∑ i, star (a i)*a i) := by
    ext n
    simp
  have hr : (∑ i, BoundedContinuousFunction.const ℕ (a i)*
      star (BoundedContinuousFunction.const ℕ (a i)))=
      BoundedContinuousFunction.const ℕ (∑ i, a i*star (a i)) := by
    ext n
    simp
  rw [hc,hr,BoundedContinuousFunction.norm_const_eq,BoundedContinuousFunction.norm_const_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (sequenceMap_norm_le ω T) 2)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)))
end Kadison.LittleGrothendieck
end
end
end
end OAI
-- HilbertSequenceOperator
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace BoundedContinuousFunction
open Filter UniformSpace Completion
namespace Kadison.HilbertSequence
variable (ω : Ultrafilter ℕ)
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
lemma point_action_bound (T : ℕ →ᵇ (E →L[ℂ] F)) (x : Pre ω E) (i : ℕ) :
    ‖T i (x.seq i)‖≤‖T‖*‖x.seq‖ :=
  (T i).le_of_opNorm_le (T.norm_coe_le_norm i) _ |>.trans
    (mul_le_mul_of_nonneg_left (x.seq.norm_coe_le_norm i) (norm_nonneg _))
def actPreLinear (T : ℕ →ᵇ (E →L[ℂ] F)) : Pre ω E →ₗ[ℂ] Pre ω F where
  toFun x := ⟨BoundedContinuousFunction.mkOfDiscrete (fun i => T i (x.seq i))
    (2*(‖T‖*‖x.seq‖)) (by
      intro i j
      exact (dist_le_norm_add_norm _ _).trans (by
        have hi := point_action_bound ω T x i
        have hj := point_action_bound ω T x j
        linarith))⟩
  map_add' x y := by
    apply (equiv ω F).injective
    apply BoundedContinuousFunction.ext
    intro i
    exact map_add (T i) _ _
  map_smul' r x := by
    apply (equiv ω F).injective
    apply BoundedContinuousFunction.ext
    intro i
    exact map_smul (T i) r _
@[simp] lemma actPreLinear_seq (T : ℕ →ᵇ (E →L[ℂ] F)) (x : Pre ω E) (i : ℕ) :
    (actPreLinear ω T x).seq i=T i (x.seq i) := rfl
lemma norm_actPreLinear_le (T : ℕ →ᵇ (E →L[ℂ] F)) (x : Pre ω E) :
    ‖actPreLinear ω T x‖≤‖T‖*‖x‖ := by
  apply le_of_tendsto_of_tendsto (tendsto_norm ω F (actPreLinear ω T x))
    (tendsto_const_nhds.mul (tendsto_norm ω E x))
  exact Filter.Eventually.of_forall (fun i => (T i).le_of_opNorm_le (T.norm_coe_le_norm i) _)
def actPre (T : ℕ →ᵇ (E →L[ℂ] F)) : Pre ω E →L[ℂ] Pre ω F :=
  (actPreLinear ω T).mkContinuous ‖T‖ (norm_actPreLinear_le ω T)
def act (T : ℕ →ᵇ (E →L[ℂ] F)) : Space ω E →L[ℂ] Space ω F :=
  (actPre ω T).completion
@[simp] lemma act_coe (T : ℕ →ᵇ (E →L[ℂ] F)) (x : Pre ω E) :
    act ω T x=(actPreLinear ω T x : Space ω F) :=
  ContinuousLinearMap.completion_apply_coe _ _
lemma norm_act_apply_le (T : ℕ →ᵇ (E →L[ℂ] F)) (x : Space ω E) :
    ‖act ω T x‖≤‖T‖*‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x => simpa only [act_coe,Completion.norm_coe] using norm_actPreLinear_le ω T x
lemma norm_act_le (T : ℕ →ᵇ (E →L[ℂ] F)) : ‖act ω T‖≤‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) (norm_act_apply_le ω T)
lemma act_eq_of_coe (S T : Space ω E →L[ℂ] Space ω F)
    (h : ∀ x : Pre ω E, S x=T x) : S=T := by
  ext x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x => exact h x
lemma act_add (S T : ℕ →ᵇ (E →L[ℂ] F)) : act ω (S+T)=act ω S+act ω T := by
  apply act_eq_of_coe ω
  intro x
  rw [add_apply,act_coe,act_coe,act_coe,← Completion.coe_add]
  congr 1
lemma act_smul (r : ℂ) (T : ℕ →ᵇ (E →L[ℂ] F)) : act ω (r • T)=r • act ω T := by
  apply act_eq_of_coe ω
  intro x
  rw [smul_apply,act_coe,act_coe,← Completion.coe_smul]
  congr 1
lemma act_constant (T : E →L[ℂ] F) (x : E) :
    act ω (BoundedContinuousFunction.const ℕ T) (constant ω E x)=constant ω F (T x) := by
  rw [constant_apply,act_coe,constant_apply]
  congr 1
lemma norm_act_constant (T : E →L[ℂ] F) :
    ‖act ω (BoundedContinuousFunction.const ℕ T)‖=‖T‖ := by
  apply le_antisymm
  · simpa using norm_act_le ω (BoundedContinuousFunction.const ℕ T)
  · apply ContinuousLinearMap.opNorm_le_bound T (norm_nonneg (act ω (BoundedContinuousFunction.const ℕ T)))
    intro x
    have h := (act ω (BoundedContinuousFunction.const ℕ T)).le_opNorm (constant ω E x)
    simpa only [act_constant,LinearIsometry.norm_map] using h
lemma act_zero : act ω (0 : ℕ →ᵇ (E →L[ℂ] F))=0 := by
  apply act_eq_of_coe ω
  intro x
  rw [act_coe,zero_apply,← Completion.coe_zero]
  congr 1
lemma act_mul (S T : ℕ →ᵇ (E →L[ℂ] E)) : act ω (S*T)=act ω S*act ω T := by
  apply act_eq_of_coe ω
  intro x
  rw [mul_apply_eq_comp,act_coe,act_coe,act_coe]
  congr 1
lemma act_one : act ω (1 : ℕ →ᵇ (E →L[ℂ] E))=1 := by
  apply act_eq_of_coe ω
  intro x
  rw [act_coe,one_apply_eq_self]
  congr 1
variable [CompleteSpace E]
lemma act_star (T : ℕ →ᵇ (E →L[ℂ] E)) : act ω (star T)=star (act ω T) := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    induction y using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih y =>
      rw [act_coe,act_coe,Completion.inner_coe,Completion.inner_coe]
      apply tendsto_nhds_unique (tendsto_inner ω E (actPreLinear ω (star T) x) y)
      have h := tendsto_inner ω E x (actPreLinear ω T y)
      simpa only [actPreLinear_seq,BoundedContinuousFunction.star_apply,
        ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left] using h
def actionHom : (ℕ →ᵇ (E →L[ℂ] E)) →⋆ₐ[ℂ] (Space ω E →L[ℂ] Space ω E) where
  toFun := act ω
  map_one' := act_one ω
  map_zero' := act_zero ω
  map_add' := act_add ω
  map_mul' := act_mul ω
  map_star' := act_star ω
  commutes' r := by
    change act ω (r • (1 : ℕ →ᵇ (E →L[ℂ] E)))=r • (1 : Space ω E →L[ℂ] Space ω E)
    rw [act_smul,act_one]
end Kadison.HilbertSequence
end
end
end
end OAI
-- TracialSequence
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace BoundedContinuousFunction ComplexOrder
open Filter UniformSpace Completion
namespace Kadison.TracialSequence
open TracialGNS HilbertSequence
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
def vectorCLM : A →L[ℂ] τ.GNS :=
  (algebraVector τ).mkContinuous ‖vacuum τ‖ (fun a => by
    rw [algebraVector_apply,←left_vacuum]
    exact ((τ.gnsStarAlgHom a).le_opNorm _).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le τ.gnsStarAlgHom a)
        (norm_nonneg _)))
@[simp] lemma vectorCLM_apply (a : A) : vectorCLM τ a=algebraVector τ a := rfl
def vectorPre (a : ℕ →ᵇ A) : Pre ω τ.GNS :=
  ⟨BoundedContinuousFunction.comp (vectorCLM τ) (vectorCLM τ).lipschitz a⟩
@[simp] lemma vectorPre_seq (a : ℕ →ᵇ A) (i : ℕ) :
    (vectorPre τ ω a).seq i=algebraVector τ (a i) := rfl
def vector : (ℕ →ᵇ A) →ₗ[ℂ] Space ω τ.GNS where
  toFun a := (vectorPre τ ω a : Space ω τ.GNS)
  map_add' a b := by
    rw [←Completion.coe_add]
    congr 1
    apply (equiv ω τ.GNS).injective
    apply BoundedContinuousFunction.ext
    intro i
    exact map_add (algebraVector τ) _ _
  map_smul' r a := by
    rw [←Completion.coe_smul]
    congr 1
    apply (equiv ω τ.GNS).injective
    apply BoundedContinuousFunction.ext
    intro i
    exact map_smul (algebraVector τ) _ _
lemma vector_eq_zero_iff (a : ℕ →ᵇ A) : vector τ ω a=0 ↔
    Tendsto (fun i => ‖algebraVector τ (a i)‖) (ω : Filter ℕ) (𝓝 0) :=
  coe_eq_zero_iff ω τ.GNS (vectorPre τ ω a)
def boundedSubspace : Submodule ℂ (Space ω τ.GNS) := (LinearMap.range (vector τ ω)).topologicalClosure
instance : CompleteSpace (boundedSubspace τ ω) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe
lemma vector_mem (a : ℕ →ᵇ A) : vector τ ω a∈boundedSubspace τ ω :=
  Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ a)
def leftFamily (a : ℕ →ᵇ A) : ℕ →ᵇ (τ.GNS →L[ℂ] τ.GNS) :=
  BoundedContinuousFunction.mkOfDiscrete (fun i => τ.gnsStarAlgHom (a i)) (2*‖a‖)
    (fun i j => (dist_le_norm_add_norm _ _).trans (by
      have hi := (NonUnitalStarAlgHom.norm_apply_le τ.gnsStarAlgHom (a i)).trans (a.norm_coe_le_norm i)
      have hj := (NonUnitalStarAlgHom.norm_apply_le τ.gnsStarAlgHom (a j)).trans (a.norm_coe_le_norm j)
      linarith))
@[simp] lemma leftFamily_apply (a : ℕ →ᵇ A) (i : ℕ) : leftFamily τ a i=τ.gnsStarAlgHom (a i) := rfl
lemma norm_leftFamily_le (a : ℕ →ᵇ A) : ‖leftFamily τ a‖≤‖a‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg a)).mpr
  intro i
  exact (NonUnitalStarAlgHom.norm_apply_le τ.gnsStarAlgHom (a i)).trans (a.norm_coe_le_norm i)
def leftHom : (ℕ →ᵇ A) →⋆ₐ[ℂ] (Space ω τ.GNS →L[ℂ] Space ω τ.GNS) :=
  (actionHom ω).comp {
    toFun := leftFamily τ
    map_one' := by apply BoundedContinuousFunction.ext; intro i; exact map_one τ.gnsStarAlgHom
    map_zero' := by apply BoundedContinuousFunction.ext; intro i; exact map_zero τ.gnsStarAlgHom
    map_add' := by intro a b; apply BoundedContinuousFunction.ext; intro i; exact map_add τ.gnsStarAlgHom _ _
    map_mul' := by intro a b; apply BoundedContinuousFunction.ext; intro i; exact map_mul τ.gnsStarAlgHom _ _
    map_star' := by intro a; apply BoundedContinuousFunction.ext; intro i; exact map_star τ.gnsStarAlgHom _
    commutes' := by intro r; apply BoundedContinuousFunction.ext; intro i; exact τ.gnsStarAlgHom.commutes r }
lemma leftHom_vector (a b : ℕ →ᵇ A) : leftHom τ ω a (vector τ ω b)=vector τ ω (a*b) := by
  change act ω (leftFamily τ a) (vectorPre τ ω b : Space ω τ.GNS)=_
  rw [act_coe]
  change (actPreLinear ω (leftFamily τ a) (vectorPre τ ω b) : Space ω τ.GNS)=
    (vectorPre τ ω (a*b) : Space ω τ.GNS)
  congr 1
  apply (equiv ω τ.GNS).injective
  apply BoundedContinuousFunction.ext
  intro i
  change τ.gnsStarAlgHom (a i) (algebraVector τ (b i))=algebraVector τ (a i*b i)
  exact left_coe τ _ _
lemma leftHom_preserves (a : ℕ →ᵇ A) (x : Space ω τ.GNS) (hx : x∈boundedSubspace τ ω) :
    leftHom τ ω a x∈boundedSubspace τ ω := by
  apply (Submodule.topologicalClosure_minimal (LinearMap.range (vector τ ω))
    (t := (boundedSubspace τ ω).comap (leftHom τ ω a).toLinearMap) ?_
    ((Submodule.isClosed_topologicalClosure _).preimage (leftHom τ ω a).continuous)) hx
  rintro _ ⟨b,rfl⟩
  change leftHom τ ω a (vector τ ω b)∈boundedSubspace τ ω
  rw [leftHom_vector]
  exact vector_mem τ ω _
def leftRestricted : (ℕ →ᵇ A) →⋆ₐ[ℂ] (boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω) :=
  ReducingRepresentation.restrict (leftHom τ ω) (boundedSubspace τ ω) (leftHom_preserves τ ω)
@[simp] lemma leftRestricted_apply (a : ℕ →ᵇ A) (x : boundedSubspace τ ω) :
    (leftRestricted τ ω a x:Space ω τ.GNS)=leftHom τ ω a x := rfl
variable (hτ : ∀ a b : A, τ (a*b)=τ (b*a))
include hτ in
lemma vector_mul_norm (a b : A) : ‖algebraVector τ (a*b)‖≤‖b‖*‖algebraVector τ a‖ := by
  change ‖(τ.toPreGNS (a*b) : τ.GNS)‖≤‖b‖*‖(τ.toPreGNS a : τ.GNS)‖
  simp only [Completion.norm_coe]
  change ‖rightMulPre τ hτ b (τ.toPreGNS a)‖≤_
  exact (rightMulPre τ hτ b).le_of_opNorm_le (norm_rightMulPre_le τ hτ b) _
include hτ in
lemma vector_mul_zero {a : ℕ →ᵇ A} (ha : vector τ ω a=0) (b : ℕ →ᵇ A) :
    vector τ ω (a*b)=0 := by
  rw [vector_eq_zero_iff] at ha ⊢
  have hlim := (tendsto_const_nhds (x := ‖b‖)).mul ha
  apply squeeze_zero (fun i => norm_nonneg _) (fun i =>
    (vector_mul_norm τ hτ (a i) (b i)).trans
      (mul_le_mul_of_nonneg_right (b.norm_coe_le_norm i) (norm_nonneg _)))
  simpa only [mul_zero] using hlim
include hτ in
lemma left_null {a : ℕ →ᵇ A} (ha : vector τ ω a=0) : leftRestricted τ ω a=0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change leftHom τ ω a (x:Space ω τ.GNS)=0
  have hclosed : IsClosed {y : Space ω τ.GNS | leftHom τ ω a y=0} :=
    isClosed_eq (leftHom τ ω a).continuous continuous_const
  apply closure_minimal (t := {y : Space ω τ.GNS | leftHom τ ω a y=0}) ?_ hclosed x.property
  rintro _ ⟨b,rfl⟩
  change leftHom τ ω a (vector τ ω b)=0
  rw [leftHom_vector]
  exact vector_mul_zero τ ω hτ ha b
end Kadison.TracialSequence
end
end
end
end OAI
-- TracialSequenceRight
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace BoundedContinuousFunction ComplexOrder
open Filter UniformSpace Completion
namespace Kadison.TracialSequence
open TracialGNS HilbertSequence
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
def vectorIn (a : ℕ →ᵇ A) : boundedSubspace τ ω := ⟨vector τ ω a,vector_mem τ ω a⟩
@[simp] lemma vectorIn_coe (a : ℕ →ᵇ A) : (vectorIn τ ω a : Space ω τ.GNS)=vector τ ω a := rfl
lemma leftRestricted_vector (a b : ℕ →ᵇ A) :
    leftRestricted τ ω a (vectorIn τ ω b)=vectorIn τ ω (a*b) := by
  apply Subtype.ext
  exact leftHom_vector τ ω a b
lemma operator_ext (S T : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)
    (h : ∀ a : ℕ →ᵇ A, S (vectorIn τ ω a)=T (vectorIn τ ω a)) : S=T := by
  apply ContinuousLinearMap.ext
  intro x
  let P := (boundedSubspace τ ω).orthogonalProjectionOnto
  have hc : IsClosed {y : Space ω τ.GNS | S (P y)=T (P y)} :=
    isClosed_eq (S.continuous.comp P.continuous) (T.continuous.comp P.continuous)
  have hm : (LinearMap.range (vector τ ω) : Set (Space ω τ.GNS))⊆
      {y | S (P y)=T (P y)} := by
    rintro _ ⟨a,rfl⟩
    have hp : P (vector τ ω a)=vectorIn τ ω a :=
      (boundedSubspace τ ω).orthogonalProjectionOnto_mem_subspace_eq_self (vectorIn τ ω a)
    simpa only [Set.mem_ofPred_eq,hp] using h a
  have hx := closure_minimal hm hc x.property
  change S (P (x:Space ω τ.GNS))=T (P (x:Space ω τ.GNS)) at hx
  simpa only [P,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] using hx
def sequenceVacuum : boundedSubspace τ ω := vectorIn τ ω 1
@[simp] lemma leftRestricted_vacuum (a : ℕ →ᵇ A) :
    leftRestricted τ ω a (sequenceVacuum τ ω)=vectorIn τ ω a := by
  rw [sequenceVacuum,leftRestricted_vector,mul_one]
variable (hτ : ∀ a b : A, τ (a*b)=τ (b*a))
def rightFamily (a : ℕ →ᵇ A) : ℕ →ᵇ (τ.GNS →L[ℂ] τ.GNS) :=
  BoundedContinuousFunction.mkOfDiscrete (fun i => rightMul τ hτ (a i)) (2*‖a‖)
    (fun i j => (dist_le_norm_add_norm _ _).trans (by
      have hi := (rightMul_opNorm_le τ hτ (a i)).trans (a.norm_coe_le_norm i)
      have hj := (rightMul_opNorm_le τ hτ (a j)).trans (a.norm_coe_le_norm j)
      linarith))
@[simp] lemma rightFamily_apply (a : ℕ →ᵇ A) (i : ℕ) :
    rightFamily τ hτ a i=rightMul τ hτ (a i) := rfl
def rightAction (a : ℕ →ᵇ A) : Space ω τ.GNS →L[ℂ] Space ω τ.GNS :=
  act ω (rightFamily τ hτ a)
lemma rightAction_vector (a b : ℕ →ᵇ A) :
    rightAction τ ω hτ a (vector τ ω b)=vector τ ω (b*a) := by
  change act ω (rightFamily τ hτ a) (vectorPre τ ω b : Space ω τ.GNS)=_
  rw [act_coe]
  change (actPreLinear ω (rightFamily τ hτ a) (vectorPre τ ω b) : Space ω τ.GNS)=
    (vectorPre τ ω (b*a) : Space ω τ.GNS)
  congr 1
  apply (equiv ω τ.GNS).injective
  apply BoundedContinuousFunction.ext
  intro i
  change rightMul τ hτ (a i) (algebraVector τ (b i))=algebraVector τ (b i*a i)
  exact rightMul_coe τ hτ (a i) (τ.toPreGNS (b i))
lemma rightAction_preserves (a : ℕ →ᵇ A) (x : Space ω τ.GNS) (hx : x∈boundedSubspace τ ω) :
    rightAction τ ω hτ a x∈boundedSubspace τ ω := by
  apply (Submodule.topologicalClosure_minimal (LinearMap.range (vector τ ω))
    (t := (boundedSubspace τ ω).comap (rightAction τ ω hτ a).toLinearMap) ?_
    ((Submodule.isClosed_topologicalClosure _).preimage (rightAction τ ω hτ a).continuous)) hx
  rintro _ ⟨b,rfl⟩
  change rightAction τ ω hτ a (vector τ ω b)∈boundedSubspace τ ω
  rw [rightAction_vector]
  exact vector_mem τ ω _
def rightRestricted (a : ℕ →ᵇ A) : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω :=
  (rightAction τ ω hτ a).restrict (rightAction_preserves τ ω hτ a)
lemma rightRestricted_vector (a b : ℕ →ᵇ A) :
    rightRestricted τ ω hτ a (vectorIn τ ω b)=vectorIn τ ω (b*a) := by
  apply Subtype.ext
  exact rightAction_vector τ ω hτ a b
@[simp] lemma rightRestricted_vacuum (a : ℕ →ᵇ A) :
    rightRestricted τ ω hτ a (sequenceVacuum τ ω)=vectorIn τ ω a := by
  rw [sequenceVacuum,rightRestricted_vector,one_mul]
lemma left_right (a b : ℕ →ᵇ A) :
    leftRestricted τ ω a*rightRestricted τ ω hτ b=
      rightRestricted τ ω hτ b*leftRestricted τ ω a := by
  apply operator_ext τ ω
  intro c
  simp only [mul_apply_eq_comp,leftRestricted_vector,rightRestricted_vector,mul_assoc]
lemma right_mem_commutant (a : ℕ →ᵇ A) :
    rightRestricted τ ω hτ a∈Set.centralizer (Set.range (leftRestricted τ ω)) := by
  rintro _ ⟨b,rfl⟩
  exact left_right τ ω hτ b a
include hτ in
lemma bicommutant_eq_of_vacuum (S T : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)
    (hS : S∈Set.centralizer (Set.centralizer (Set.range (leftRestricted τ ω))))
    (hT : T∈Set.centralizer (Set.centralizer (Set.range (leftRestricted τ ω))))
    (h : S (sequenceVacuum τ ω)=T (sequenceVacuum τ ω)) : S=T := by
  apply operator_ext τ ω
  intro a
  have hs := congrArg (fun R : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω =>
    R (sequenceVacuum τ ω)) (hS _ (right_mem_commutant τ ω hτ a))
  have ht := congrArg (fun R : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω =>
    R (sequenceVacuum τ ω)) (hT _ (right_mem_commutant τ ω hτ a))
  simp only [mul_apply_eq_comp,rightRestricted_vacuum] at hs ht
  rw [h] at hs
  exact hs.symm.trans ht
end Kadison.TracialSequence
end
end
end
end OAI
-- TracialSequenceTrace
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace BoundedContinuousFunction ComplexOrder
open Filter UniformSpace Completion
namespace Kadison
namespace VectorFunctional
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def functional (x : H) : (H →L[ℂ] H) →ₚ[ℂ] ℂ where
  toLinearMap := {
    toFun T := inner ℂ x (T x)
    map_add' := by intro S T; simp only [add_apply,inner_add_right]
    map_smul' := by intro c T; simp only [smul_apply,inner_smul_right,smul_eq_mul,RingHom.id_apply] }
  monotone' := by
    intro S T hST
    apply sub_nonneg.mp
    rw [←inner_sub_right,←sub_apply]
    exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (sub_nonneg.mpr hST)).inner_nonneg_right x
@[simp] lemma functional_apply (x : H) (T : H →L[ℂ] H) :
    functional x T=inner ℂ x (T x) := rfl
lemma functional_star_mul (x : H) (T : H →L[ℂ] H) :
    functional x (star T*T)=inner ℂ (T x) (T x) := by
  rw [functional_apply,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
omit [CompleteSpace H] in
lemma continuous_functional_wot (x : H) :
    Continuous (fun T : H →WOT[ℂ] H => inner ℂ x (T x)) :=
  ContinuousLinearMapWOT.continuous_dual_apply x (innerSL ℂ x)
end VectorFunctional
namespace TracialSequence
open TracialGNS HilbertSequence
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
def sequenceTrace : (boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω) →ₚ[ℂ] ℂ :=
  VectorFunctional.functional (sequenceVacuum τ ω)
lemma tendsto_trace (a : ℕ →ᵇ A) : Tendsto (fun i => τ (a i)) (ω : Filter ℕ)
    (𝓝 (sequenceTrace τ ω (leftRestricted τ ω a))) := by
  change Tendsto _ _ (𝓝 (inner ℂ (sequenceVacuum τ ω) (leftRestricted τ ω a (sequenceVacuum τ ω))))
  rw [leftRestricted_vacuum]
  change Tendsto _ _ (𝓝 (inner ℂ (vector τ ω 1) (vector τ ω a)))
  change Tendsto _ _ (𝓝 (inner ℂ (vectorPre τ ω 1 : Space ω τ.GNS) (vectorPre τ ω a : Space ω τ.GNS)))
  rw [Completion.inner_coe]
  simpa only [vectorPre_seq,BoundedContinuousFunction.coe_one,Pi.one_apply,inner_algebraVector,star_one,one_mul] using
    tendsto_inner ω τ.GNS (vectorPre τ ω 1) (vectorPre τ ω a)
lemma trace_one : sequenceTrace τ ω 1=τ 1 := by
  have h := tendsto_trace τ ω (1 : ℕ →ᵇ A)
  simp only [map_one] at h
  exact tendsto_nhds_unique h tendsto_const_nhds
variable (hτ : ∀ a b : A, τ (a*b)=τ (b*a))
include hτ in
lemma trace_mul (a b : ℕ →ᵇ A) : sequenceTrace τ ω (leftRestricted τ ω (a*b))=
    sequenceTrace τ ω (leftRestricted τ ω (b*a)) := by
  apply tendsto_nhds_unique (tendsto_trace τ ω (a*b))
  simpa only [BoundedContinuousFunction.mul_apply,hτ] using tendsto_trace τ ω (b*a)
include hτ in
lemma trace_faithful {T : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range (leftRestricted τ ω))))
    (hz : sequenceTrace τ ω (star T*T)=0) : T=0 := by
  have hv : T (sequenceVacuum τ ω)=0 := by
    rw [sequenceTrace,VectorFunctional.functional_star_mul] at hz
    exact inner_self_eq_zero.mp hz
  apply bicommutant_eq_of_vacuum τ ω hτ T 0 hT
  · intro b _; simp
  · simpa only [zero_apply] using hv
end TracialSequence
end Kadison
end
end
end
end OAI
-- MatrixVectorTrace
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace ComplexOrder
open ContinuousLinearMap
namespace Kadison.MatrixGNS
variable {A ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Fintype ι]
local instance matrixVectorTraceDecidableEq : DecidableEq ι := Classical.decEq ι
variable (τ : A →ₚ[ℂ] ℂ)
abbrev ArraySpace := PiLp 2 (fun _ : ι => PiLp 2 (fun _ : ι => τ.GNS))
def representation : CStarMatrix ι ι A →⋆ₐ[ℂ] (ArraySpace (ι:=ι) τ →L[ℂ] ArraySpace (ι:=ι) τ) :=
  CyclicColumns.matrixRepresentation ((OperatorAmplification.diagonal ι).comp τ.gnsStarAlgHom)
@[simp] lemma representation_apply (X : CStarMatrix ι ι A) (v : ArraySpace (ι:=ι) τ) (i j : ι) :
    representation τ X v i j=∑ k, τ.gnsStarAlgHom (X i k) (v k j) := by
  simp [representation,CyclicColumns.matrixRepresentation,CyclicColumns.matrixAction_apply]
def algebraArray (X : CStarMatrix ι ι A) : ArraySpace (ι:=ι) τ :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => TracialGNS.algebraVector τ (X i j)))
omit [Fintype ι] in
@[simp] lemma algebraArray_apply (X : CStarMatrix ι ι A) (i j : ι) :
    algebraArray τ X i j=TracialGNS.algebraVector τ (X i j) := rfl
lemma representation_oneArray (X : CStarMatrix ι ι A) :
    representation τ X (algebraArray τ 1)=algebraArray τ X := by
  ext i j
  simp only [representation_apply,algebraArray_apply,CStarMatrix.one_apply]
  classical
  simp [apply_ite,TracialGNS.algebraVector,map_zero]
def scale (ι : Type*) [Fintype ι] : ℂ := ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ)
lemma scale_ne_zero [Nonempty ι] : scale ι≠0 := by
  simp only [scale,ne_eq,Complex.ofReal_eq_zero,inv_eq_zero]
  exact Real.sqrt_ne_zero'.mpr (by exact_mod_cast (Fintype.card_pos (α:=ι)))
def vacuum : ArraySpace (ι:=ι) τ := scale ι • algebraArray τ 1
lemma representation_vacuum (X : CStarMatrix ι ι A) :
    representation τ X (vacuum (ι:=ι) τ)=scale ι • algebraArray τ X := by
  rw [vacuum,map_smul,representation_oneArray]
def trace : CStarMatrix ι ι A →ₚ[ℂ] ℂ where
  toLinearMap := (VectorFunctional.functional (vacuum (ι:=ι) τ)).toLinearMap.comp
    (representation τ).toLinearMap
  monotone' := by
    have hmono : Monotone (representation (ι:=ι) τ) := by
      intro first second hle
      exact (NonUnitalStarRingHomClass.toNonUnitalStarRingHom (representation τ)).map_le_map_of_map_star hle
    exact (VectorFunctional.functional (vacuum (ι:=ι) τ)).monotone.comp hmono
lemma trace_vector (X : CStarMatrix ι ι A) :
    trace (ι:=ι) τ X=inner ℂ (vacuum τ) (representation τ X (vacuum τ)) := rfl
lemma diagonal_inner (X : CStarMatrix ι ι A) :
    inner ℂ (algebraArray τ (1:CStarMatrix ι ι A)) (algebraArray τ X)=∑ i,τ (X i i) := by
  simp only [PiLp.inner_apply,algebraArray_apply,TracialGNS.inner_algebraVector,CStarMatrix.one_apply]
  simp [apply_ite]
lemma trace_apply (X : CStarMatrix ι ι A) :
    trace (ι:=ι) τ X=(Fintype.card ι : ℂ)⁻¹ * ∑ i,τ (X i i) := by
  rw [trace_vector,representation_vacuum,vacuum,inner_smul_left,inner_smul_right,diagonal_inner]
  have hs : starRingEnd ℂ (scale ι)*scale ι=(Fintype.card ι : ℂ)⁻¹ := by
    change star (((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ)=_
    rw [Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul,←mul_inv_rev,
      Real.mul_self_sqrt (Nat.cast_nonneg _),Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [←mul_assoc,hs]
lemma trace_one [Nonempty ι] (h1 : τ 1=1) : trace (ι:=ι) τ 1=1 := by
  rw [trace_apply]
  simp only [CStarMatrix.one_apply,ite_true,h1,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
lemma trace_mul (hτ : ∀ a b : A,τ (a*b)=τ (b*a)) (X Y : CStarMatrix ι ι A) :
    trace (ι:=ι) τ (X*Y)=trace (ι:=ι) τ (Y*X) := by
  simp only [trace_apply,CStarMatrix.mul_apply,map_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact hτ _ _
end Kadison.MatrixGNS
end
end
end
end OAI
-- PolarExtension
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.Polar
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma positive_kills_of_compression {D P : H →L[ℂ] H} (hD : 0≤D)
    (hP : IsSelfAdjoint P) (h : P*D*P=0) : D*P=0 := by
  have hs : star (CFC.sqrt D*P)*(CFC.sqrt D*P)=0 := by
    rw [star_mul,hP.star_eq,(CFC.sqrt_nonneg D).star_eq]
    calc
      _=P*(CFC.sqrt D*CFC.sqrt D)*P := by noncomm_ring
      _=0 := by rw [CFC.sqrt_mul_sqrt_self D hD,h]
  have hz := (CStarRing.star_mul_self_eq_zero_iff _).mp hs
  calc
    _=(CFC.sqrt D*CFC.sqrt D)*P := by rw [CFC.sqrt_mul_sqrt_self D hD]
    _=0 := by rw [mul_assoc,hz,mul_zero]
lemma abs_fixes_of_square_fixes {W P : H →L[ℂ] H}
    (h : (star W*W)*P=P) : CFC.abs W*P=P := by
  let A := CFC.abs W
  have hA : 0≤A := CFC.abs_nonneg W
  have hu : IsUnit (A+1) := (IsStrictlyPositive.nonneg_add hA isStrictlyPositive_one).isUnit
  have hsq : A*A=star W*W := CFC.abs_mul_abs W
  have he : (A+1)*(A*P-P)=0 := by
    calc
      _=(A*A)*P-P := by noncomm_ring
      _=0 := by rw [hsq,h,sub_self]
  have hz : A*P-P=0 := by
    exact hu.mul_left_cancel (by simpa using he : (A+1)*(A*P-P)=(A+1)*0)
  exact sub_eq_zero.mp hz
lemma partialIsometry_extends {W V : H →L[ℂ] H} (hW : ‖W‖≤1)
    (hV : V*star V*V=V) (hext : W*(star V*V)=V) :
    partialIsometry W*(star V*V)=V ∧ star V*V≤rightSupport W := by
  let P := star V*V
  have hP : IsStarProjection P := by
    constructor
    · change (star V*V)*(star V*V)=star V*V
      calc
        _=star V*(V*star V*V) := by noncomm_ring
        _=star V*V := by rw [hV]
    · exact IsSelfAdjoint.star_mul_self V
  have hwpos : 0≤1-star W*W := by
    apply sub_nonneg.mpr
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg W)).mp
    rw [CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg W]
  have hcomp : P*(1-star W*W)*P=0 := by
    have hextstar : P*star W=star V := by
      simpa only [star_mul,star_star] using congrArg star hext
    calc
      _=P*P-(P*star W)*(W*P) := by noncomm_ring
      _=0 := by rw [hP.isIdempotentElem.eq,hextstar,hext]; exact sub_self P
  have hz := positive_kills_of_compression hwpos hP.isSelfAdjoint hcomp
  have hsq : (star W*W)*P=P := by
    rw [sub_mul,one_mul,sub_eq_zero] at hz
    exact hz.symm
  have hAP : CFC.abs W*P=P := abs_fixes_of_square_fixes hsq
  constructor
  · change partialIsometry W*P=V
    calc
      _=partialIsometry W*(CFC.abs W*P) := by rw [hAP]
      _=V := by rw [←mul_assoc,factorization,hext]
  · apply (hP.le_iff_mul_eq_right (isProjection_rightSupport W)).mpr
    change rightSupport W*P=P
    calc
      _=rightSupport W*(CFC.abs W*P) := by rw [hAP]
      _=P := by rw [←mul_assoc,initial_mul_abs,hAP]
end Kadison.Polar
end
end
end
end OAI
-- PartialIsometryMaximal
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) {e f : H →L[ℂ] H}
variable (he : IsStarProjection e) (hf : IsStarProjection f)
include he hf
theorem chain_has_upper (c : Set (Link M e f)) (hc : IsChain (·≤·) c) (hne : c.Nonempty) :
    BddAbove c := by
  let : Nonempty c := hne.to_subtype
  let : IsDirectedOrder c := hc.directedOn.isDirectedOrder
  let ω : Ultrafilter c := Ultrafilter.of atTop
  have hω : (ω : Filter c)≤atTop := Ultrafilter.of_le atTop
  obtain ⟨W,hnW,hlim⟩ := WeakOperatorLimit.exists_ultralimit ω (fun v : c => v.val.val)
    1 zero_le_one (fun v => v.val.norm_le_one)
  have hWM : W∈M := WeakOperatorLimit.mem_vonNeumann hlim M
    (Filter.Eventually.of_forall fun v => v.val.mem)
  have hWe : W*e=W := by
    have h := WeakOperatorLimit.intertwine hlim e 1 (Filter.Eventually.of_forall
      fun v => by simpa only [one_mul] using v.val.mul_source he)
    simpa only [one_mul] using h
  have hfW : f*W=W := by
    have h := WeakOperatorLimit.intertwine hlim 1 f (Filter.Eventually.of_forall
      fun v => by simpa only [mul_one] using (v.val.target_mul hf).symm)
    simpa only [mul_one] using h.symm
  let u : Link M e f :=
    { val := Polar.partialIsometry W
      mem := Polar.partialIsometry_mem_vonNeumann M hWM
      triple := Polar.partialIsometry_triple W
      source_le := by rw [Polar.partialIsometry_initial]; exact Polar.rightSupport_le W e he hWe
      target_le := Polar.leftSupport_le W f hf hfW }
  refine ⟨u,?_⟩
  intro v hv
  have hev : ∀ᶠ w : c in (ω : Filter c), v≤w.val :=
    (Filter.eventually_ge_atTop (⟨v,hv⟩ : c)).filter_mono hω
  have hWv : W*v.initial=v.val := WeakOperatorLimit.right_eq hlim v.initial v.val
    (hev.mono fun w hw => (Link.le_def v w.val).mp hw |>.2)
  have hExt := Polar.partialIsometry_extends hnW v.triple hWv
  apply (Link.le_def v u).mpr
  constructor
  · change v.initial ≤ star (Polar.partialIsometry W)*Polar.partialIsometry W
    rw [Polar.partialIsometry_initial]
    exact hExt.2
  · exact hExt.1
theorem exists_maximal : ∃ v : Link M e f, IsMax v := by
  let v0 : Link M e f :=
    { val := 0
      mem := M.zero_mem
      triple := by simp
      source_le := by simpa using he.nonneg
      target_le := by simpa using hf.nonneg }
  let : Nonempty (Link M e f) := ⟨v0⟩
  exact zorn_le_nonempty (fun c hc hn => chain_has_upper M he hf c hc hn)
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- FactorComparison
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Link
variable {M : VonNeumannAlgebra H} {e f : H →L[ℂ] H}
lemma residual_source_projection (v : Link M e f) (he : IsStarProjection e) :
    IsStarProjection (e-v.initial) :=
  v.initial_projection.sub_of_mul_eq_left he
    ((v.initial_projection.le_iff_mul_eq_left he).mp v.source_le)
lemma residual_target_projection (v : Link M e f) (hf : IsStarProjection f) :
    IsStarProjection (f-v.final) :=
  v.final_projection.sub_of_mul_eq_left hf
    ((v.final_projection.le_iff_mul_eq_left hf).mp v.target_le)
lemma residual_mul_initial (v : Link M e f) (he : IsStarProjection e)
    (w : Link M (e-v.initial) (f-v.final)) : w.val*v.initial=0 := by
  have hep := (v.initial_projection.le_iff_mul_eq_right he).mp v.source_le
  calc
    _=(w.val*(e-v.initial))*v.initial := by
      rw [w.mul_source (v.residual_source_projection he)]
    _=0 := by rw [mul_assoc,sub_mul,hep,v.initial_projection.isIdempotentElem.eq,sub_self,mul_zero]
lemma final_mul_residual (v : Link M e f) (hf : IsStarProjection f)
    (w : Link M (e-v.initial) (f-v.final)) : v.final*w.val=0 := by
  have hqf := (v.final_projection.le_iff_mul_eq_left hf).mp v.target_le
  calc
    _=v.final*((f-v.final)*w.val) := by
      rw [w.target_mul (v.residual_target_projection hf)]
    _=0 := by rw [←mul_assoc,mul_sub,hqf,v.final_projection.isIdempotentElem.eq,sub_self,zero_mul]
lemma residual_cross (v : Link M e f) (he : IsStarProjection e) (hf : IsStarProjection f)
    (w : Link M (e-v.initial) (f-v.final)) :
    star v.val*w.val=0 ∧ v.val*star w.val=0 := by
  constructor
  · have hstar := congrArg star v.final_mul
    simp only [star_mul,v.final_projection.isSelfAdjoint.star_eq] at hstar
    calc
      _=(star v.val*v.final)*w.val := by rw [hstar]
      _=0 := by rw [mul_assoc,v.final_mul_residual hf w,mul_zero]
  · have hstar := congrArg star (v.residual_mul_initial he w)
    simp only [star_mul,v.initial_projection.isSelfAdjoint.star_eq,star_zero] at hstar
    calc
      _=(v.val*v.initial)*star w.val := by rw [v.mul_initial]
      _=0 := by rw [mul_assoc,hstar,mul_zero]
def extend (v : Link M e f) (he : IsStarProjection e) (hf : IsStarProjection f)
    (w : Link M (e-v.initial) (f-v.final)) : Link M e f := by
  have hvw := (v.residual_cross he hf w).1
  have hvw' := (v.residual_cross he hf w).2
  have hwv : star w.val*v.val=0 := by simpa only [star_mul,star_star,star_zero] using congrArg star hvw
  have hwv' : w.val*star v.val=0 := by simpa only [star_mul,star_star,star_zero] using congrArg star hvw'
  have hinit : star (v.val+w.val)*(v.val+w.val)=v.initial+w.initial := by
    simp only [star_add,add_mul,mul_add,hvw,hwv,add_zero,zero_add,initial]
  have hfinal : (v.val+w.val)*star (v.val+w.val)=v.final+w.final := by
    simp only [star_add,add_mul,mul_add,hvw',hwv',add_zero,zero_add,final]
  refine ⟨v.val+w.val,M.add_mem v.mem w.mem,?_,?_,?_⟩
  · rw [star_add]
    simp only [add_mul,mul_add,hvw',hwv',zero_add,add_zero]
    rw [v.triple,w.triple]
    have h1 : v.val*star v.val*w.val=0 := by rw [mul_assoc,hvw,mul_zero]
    have h2 : w.val*star w.val*v.val=0 := by rw [mul_assoc,hwv,mul_zero]
    rw [h1,h2,add_zero,zero_add]
  · rw [hinit]
    calc
      _ ≤ v.initial+(e-v.initial) := add_le_add_right w.source_le _
      _=e := by abel
  · rw [hfinal]
    calc
      _ ≤ v.final+(f-v.final) := add_le_add_right w.target_le _
      _=f := by abel
@[simp] lemma extend_val (v : Link M e f) (he : IsStarProjection e) (hf : IsStarProjection f)
    (w : Link M (e-v.initial) (f-v.final)) : (v.extend he hf w).val=v.val+w.val := rfl
lemma le_extend (v : Link M e f) (he : IsStarProjection e) (hf : IsStarProjection f)
    (w : Link M (e-v.initial) (f-v.final)) : v≤v.extend he hf w := by
  obtain ⟨hvw,_⟩ := v.residual_cross he hf w
  have hwv : star w.val*v.val=0 := by simpa only [star_mul,star_star,star_zero] using congrArg star hvw
  apply (le_def _ _).mpr
  constructor
  · change v.initial ≤ star (v.val+w.val)*(v.val+w.val)
    simp only [star_add,add_mul,mul_add,hvw,hwv,add_zero,zero_add]
    exact le_add_of_nonneg_right w.initial_projection.nonneg
  · change (v.val+w.val)*v.initial=v.val
    rw [add_mul,v.mul_initial,v.residual_mul_initial he w,add_zero]
end Link
theorem factor_comparison (M : VonNeumannAlgebra H) (hM : FactorCorner.IsFactor M)
    {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f) :
    ∃ v : Link M e f, v.initial=e ∨ v.final=f := by
  obtain ⟨v,hv⟩ := exists_maximal M he hf
  refine ⟨v,?_⟩
  by_contra h
  have hresE : e-v.initial≠0 := fun hh => h (Or.inl (sub_eq_zero.mp hh).symm)
  have hresF : f-v.final≠0 := fun hh => h (Or.inr (sub_eq_zero.mp hh).symm)
  have hmemE : e-v.initial∈M := M.sub_mem heM (M.mul_mem (M.star_mem' v.mem) v.mem)
  have hmemF : f-v.final∈M := M.sub_mem hfM (M.mul_mem v.mem (M.star_mem' v.mem))
  obtain ⟨w,hwM,hwn,hwt,hwi,hwf⟩ := FactorCorner.exists_linking_partialIsometry M hM
    hmemE hmemF (v.residual_source_projection he) (v.residual_target_projection hf) hresE hresF
  let w' : Link M (e-v.initial) (f-v.final) := ⟨w,hwM,hwt,hwi,hwf⟩
  have hvu := v.le_extend he hf w'
  have heq : v.extend he hf w'=v := le_antisymm (hv hvu) hvu
  have hval := congrArg Link.val heq
  change v.val+w=v.val at hval
  exact hwn (add_left_cancel (hval.trans (add_zero v.val).symm))
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- FiniteFactorComparison
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Link
variable {M : VonNeumannAlgebra H} {e f : H →L[ℂ] H}
lemma initial_mem (v : Link M e f) : v.initial∈M := M.mul_mem (M.star_mem' v.mem) v.mem
lemma final_mem (v : Link M e f) : v.final∈M := M.mul_mem v.mem (M.star_mem' v.mem)
lemma trace_initial_final (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M, τ (a*b)=τ (b*a))
    (v : Link M e f) : τ ⟨v.initial,v.initial_mem⟩=τ ⟨v.final,v.final_mem⟩ :=
  hτ (star (⟨v.val,v.mem⟩ : M)) ⟨v.val,v.mem⟩
end Link
lemma faithful_projection (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0)
    {p : H →L[ℂ] H} (hpM : p∈M) (hp : IsStarProjection p)
    (hz : τ ⟨p,hpM⟩=0) : p=0 := by
  have hsq : star (⟨p,hpM⟩ : M)*⟨p,hpM⟩=⟨p,hpM⟩ := by
    apply Subtype.ext
    change star p*p=p
    rw [hp.isSelfAdjoint.star_eq,hp.isIdempotentElem.eq]
  have hzero := hfaith ⟨p,hpM⟩ (by rw [hsq]; exact hz)
  exact congrArg Subtype.val hzero
theorem finite_factor_comparison (M : VonNeumannAlgebra H) (hM : FactorCorner.IsFactor M)
    (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M, τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0)
    {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (hle : τ ⟨e,heM⟩≤τ ⟨f,hfM⟩) :
    ∃ v : Link M e f, v.initial=e := by
  obtain ⟨v,hv⟩ := factor_comparison M hM heM hfM he hf
  refine ⟨v,?_⟩
  rcases hv with hv|hv
  · exact hv
  · have htf : (⟨v.final,v.final_mem⟩ : M)=⟨f,hfM⟩ := Subtype.ext hv
    have hti : τ ⟨v.initial,v.initial_mem⟩=τ ⟨f,hfM⟩ := by
      rw [v.trace_initial_final τ hτ,htf]
    have hmem : e-v.initial∈M := M.sub_mem heM v.initial_mem
    have hnonneg : 0≤τ ⟨e-v.initial,hmem⟩ := τ.map_nonneg
      (show (0 : M)≤⟨e-v.initial,hmem⟩ from sub_nonneg.mpr v.source_le)
    have hzero : τ ⟨e-v.initial,hmem⟩=0 := by
      apply le_antisymm ?_ hnonneg
      change τ ((⟨e,heM⟩ : M)-⟨v.initial,v.initial_mem⟩)≤0
      rw [map_sub,hti]
      exact sub_nonpos.mpr hle
    exact (sub_eq_zero.mp (faithful_projection M τ hfaith hmem
      (v.residual_source_projection he) hzero)).symm
theorem finite_factor_equivalence (M : VonNeumannAlgebra H) (hM : FactorCorner.IsFactor M)
    (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M, τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0)
    {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (heq : τ ⟨e,heM⟩=τ ⟨f,hfM⟩) :
    ∃ v∈M, star v*v=e ∧ v*star v=f := by
  obtain ⟨v,hvi⟩ := finite_factor_comparison M hM τ hτ hfaith heM hfM he hf heq.le
  have hti : τ ⟨v.initial,v.initial_mem⟩=τ ⟨e,heM⟩ :=
    congrArg τ (Subtype.ext hvi)
  have htf : τ ⟨v.final,v.final_mem⟩=τ ⟨f,hfM⟩ :=
    (v.trace_initial_final τ hτ).symm.trans (hti.trans heq)
  have hmem : f-v.final∈M := M.sub_mem hfM v.final_mem
  have hzero : τ ⟨f-v.final,hmem⟩=0 := by
    change τ ((⟨f,hfM⟩ : M)-⟨v.final,v.final_mem⟩)=0
    rw [map_sub,htf,sub_self]
  have hvf := (sub_eq_zero.mp (faithful_projection M τ hfaith hmem
    (v.residual_target_projection hf) hzero)).symm
  exact ⟨v.val,v.mem,hvi,hvf⟩
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- MatrixUnits
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators
namespace Kadison.MatrixUnits
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [StarRing A]
  [Algebra ℂ A] [StarModule ℂ A]
def representation (e : ι → ι → A)
    (hmul : ∀ i j k l, e i j * e k l = if j=k then e i l else 0)
    (hstar : ∀ i j, star (e i j)=e j i)
    (hone : ∑ i,e i i=1) : Matrix ι ι ℂ →⋆ₐ[ℂ] A where
  toFun x := ∑ i,∑ j,x i j • e i j
  map_zero' := by simp
  map_one' := by simpa [Matrix.one_apply] using hone
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_mul' x y := by
    simp only [Matrix.mul_apply,Finset.sum_smul,Finset.sum_mul,Finset.mul_sum,
      smul_mul_smul_comm,hmul,smul_ite,smul_zero]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2
      ext j
      rw [Finset.sum_comm]
    exact Finset.sum_comm
  commutes' c := by
    change (∑ i,∑ j,(algebraMap ℂ (Matrix ι ι ℂ) c) i j • e i j)=_
    simp [Matrix.algebraMap_matrix_apply,←Finset.smul_sum,hone,Algebra.algebraMap_eq_smul_one]
  map_star' x := by
    simp only [Matrix.star_apply,star_sum,star_smul,hstar]
    exact Finset.sum_comm
@[simp] lemma representation_apply (e : ι → ι → A) (hmul) (hstar) (hone)
    (x : Matrix ι ι ℂ) : representation e hmul hstar hone x=∑ i,∑ j,x i j • e i j := rfl
omit [Fintype ι] [Algebra ℂ A] [StarModule ℂ A] in
lemma partialIsometry_cross (q : A) (p v : ι → A)
    (hsource : ∀ i, star (v i)*v i=q)
    (htarget : ∀ i, p i*v i=v i)
    (hself : ∀ i, star (p i)=p i)
    (horth : ∀ i j, i≠j → p i*p j=0) (i j : ι) :
    star (v i)*v j=if i=j then q else 0 := by
  split_ifs with h
  · subst j
    exact hsource i
  · have hleft : star (v i)*p i=star (v i) := by
      simpa only [star_mul,hself] using congrArg star (htarget i)
    calc
      _=(star (v i)*p i)*(p j*v j) := by rw [hleft,htarget]
      _=star (v i)*(p i*p j)*v j := by noncomm_ring
      _=0 := by rw [horth i j h,mul_zero,zero_mul]
def ofPartialIsometries (q : A) (p v : ι → A)
    (hsource : ∀ i, star (v i)*v i=q)
    (hfinal : ∀ i, v i*star (v i)=p i)
    (hfix : ∀ i, v i*q=v i)
    (htarget : ∀ i, p i*v i=v i)
    (hself : ∀ i, star (p i)=p i)
    (horth : ∀ i j, i≠j → p i*p j=0)
    (hone : ∑ i,p i=1) : Matrix ι ι ℂ →⋆ₐ[ℂ] A :=
  representation (fun i j => v i*star (v j)) (by
    intro i j k l
    calc
      _=v i*(star (v j)*v k)*star (v l) := by noncomm_ring
      _=if j=k then v i*star (v l) else 0 := by
        rw [partialIsometry_cross q p v hsource htarget hself horth]
        split_ifs
        · rw [hfix]
        · rw [mul_zero,zero_mul])
    (by intro i j; simp only [star_mul,star_star])
    (by simpa only [hfinal] using hone)
@[simp] lemma ofPartialIsometries_single (q : A) (p v : ι → A)
    (hsource) (hfinal) (hfix) (htarget) (hself) (horth) (hone)
    (i j : ι) :
    ofPartialIsometries q p v hsource hfinal hfix htarget hself horth hone
      (Matrix.single i j (1:ℂ))=v i*star (v j) := by
  classical
  simp [ofPartialIsometries,representation,Matrix.single_apply,ite_and]
end Kadison.MatrixUnits
end
end
end
end OAI
-- StandardTrace
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace Topology ComplexOrder
namespace Kadison.NormalGNS
open TracialGNS
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
lemma gns_injective (hfaith : ∀ a : M, τ (star a*a)=0 → a=0) :
    Function.Injective τ.gnsStarAlgHom := by
  intro a b hab
  have hz : τ.gnsStarAlgHom (a-b)=0 :=
    (map_sub τ.gnsStarAlgHom a b).trans (sub_eq_zero.mpr hab)
  have hv : algebraVector τ (a-b)=0 := by
    have h := congrArg (fun T : τ.GNS →L[ℂ] τ.GNS => T (vacuum τ)) hz
    simpa only [left_vacuum,algebraVector_apply,zero_apply] using h
  apply sub_eq_zero.mp
  apply hfaith (a-b)
  rw [←inner_algebraVector,hv,inner_zero_left]
lemma gns_norm (hfaith : ∀ a : M, τ (star a*a)=0 → a=0) (a : M) :
    ‖τ.gnsStarAlgHom a‖=‖a‖ :=
  NonUnitalStarAlgHom.norm_map _ (gns_injective M τ hfaith) a
variable (hτ : ∀ a b : M, τ (a*b)=τ (b*a)) (hnormal : BoundedWOTContinuous M τ)
def algebra : VonNeumannAlgebra τ.GNS :=
  BicommutantRange.ofStarHom τ.gnsStarAlgHom (range_bicommutant M τ hτ hnormal)
@[simp] lemma mem_algebra (T : τ.GNS →L[ℂ] τ.GNS) :
    T∈algebra M τ hτ hnormal ↔ ∃ a : M, τ.gnsStarAlgHom a=T := Iff.rfl
def equivalence (hfaith : ∀ a : M, τ (star a*a)=0 → a=0) :
    M ≃⋆ₐ[ℂ] algebra M τ hτ hnormal :=
  StarAlgEquiv.ofInjective τ.gnsStarAlgHom (gns_injective M τ hfaith)
@[simp] lemma equivalence_apply (hfaith : ∀ a : M, τ (star a*a)=0 → a=0) (a : M) :
    (equivalence M τ hτ hnormal hfaith a : τ.GNS →L[ℂ] τ.GNS)=τ.gnsStarAlgHom a := rfl
def trace : (τ.GNS →L[ℂ] τ.GNS) →ₚ[ℂ] ℂ := VectorFunctional.functional (vacuum τ)
@[simp] lemma trace_gns (a : M) : trace M τ (τ.gnsStarAlgHom a)=τ a := by
  change inner ℂ (vacuum τ) (τ.gnsStarAlgHom a (vacuum τ))=τ a
  rw [left_vacuum]
  exact inner_vacuum_algebraVector τ a
lemma trace_continuous : Continuous (fun T : τ.GNS →WOT[ℂ] τ.GNS => trace M τ T.toCLM) :=
  VectorFunctional.continuous_functional_wot (vacuum τ)
include hτ hnormal in
lemma trace_tracial : ∀ S∈algebra M τ hτ hnormal, ∀ T∈algebra M τ hτ hnormal,
    trace M τ (S*T)=trace M τ (T*S) := by
  rintro S ⟨a,rfl⟩ T ⟨b,rfl⟩
  change trace M τ (τ.gnsStarAlgHom a*τ.gnsStarAlgHom b)=
    trace M τ (τ.gnsStarAlgHom b*τ.gnsStarAlgHom a)
  calc
    trace M τ (τ.gnsStarAlgHom a*τ.gnsStarAlgHom b) =
        trace M τ (τ.gnsStarAlgHom (a*b)) :=
      congrArg (trace M τ) (τ.gnsStarAlgHom.map_mul' a b).symm
    _ = τ (a*b) := trace_gns M τ (a*b)
    _ = τ (b*a) := hτ a b
    _ = trace M τ (τ.gnsStarAlgHom (b*a)) := (trace_gns M τ (b*a)).symm
    _ = trace M τ (τ.gnsStarAlgHom b*τ.gnsStarAlgHom a) :=
      congrArg (trace M τ) (τ.gnsStarAlgHom.map_mul' b a)
include hτ hnormal in
lemma trace_faithful : ∀ T∈algebra M τ hτ hnormal, trace M τ (star T*T)=0 → T=0 := by
  intro T hT hz
  have hb : T∈Set.centralizer (Set.centralizer (Set.range τ.gnsStarAlgHom)) := by
    rw [range_bicommutant M τ hτ hnormal]
    exact hT
  apply bicommutant_vacuum_separating τ hτ hb
  rw [trace,VectorFunctional.functional_star_mul] at hz
  exact inner_self_eq_zero.mp hz
lemma trace_one : trace M τ 1=τ 1 := by
    exact (congrArg (trace M τ) τ.gnsStarAlgHom.map_one').symm.trans (trace_gns M τ 1)
include hτ hnormal in
theorem isFactor (hM : FactorCorner.IsFactor M)
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0) :
    FactorCorner.IsFactor (algebra M τ hτ hnormal) := by
  intro z hz hc
  obtain ⟨a,rfl⟩ := hz
  have hca : (a : H →L[ℂ] H)∈Set.centralizer (M : Set (H →L[ℂ] H)) := by
    intro b hb
    let b' : M := ⟨b,hb⟩
    have he : b'*a=a*b' := by
      apply gns_injective M τ hfaith
      exact (τ.gnsStarAlgHom.map_mul' b' a).trans
        ((hc (τ.gnsStarAlgHom b') ⟨b',rfl⟩).trans (τ.gnsStarAlgHom.map_mul' a b').symm)
    exact congrArg Subtype.val he
  obtain ⟨c,hc⟩ := hM a a.property hca
  have he : a=c • (1 : M) := Subtype.ext hc
  refine ⟨c,?_⟩
  change τ.gnsStarAlgHom a=c • (1 : τ.GNS →L[ℂ] τ.GNS)
  calc
    τ.gnsStarAlgHom a = τ.gnsStarAlgHom (c • (1 : M)) := congrArg τ.gnsStarAlgHom he
    _ = c • τ.gnsStarAlgHom 1 := τ.gnsStarAlgHom.toAlgHom.toLinearMap.map_smul c 1
    _ = c • (1 : τ.GNS →L[ℂ] τ.GNS) :=
      congrArg (fun T : τ.GNS →L[ℂ] τ.GNS => c • T) τ.gnsStarAlgHom.map_one'
end Kadison.NormalGNS
end
end
end
end OAI
-- NormalTraceProjection
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology BigOperators
namespace Kadison.NormalGNS
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
variable (hτ : ∀ a b : M, τ (a*b)=τ (b*a)) (hnormal : BoundedWOTContinuous M τ)
variable (hfaith : ∀ a : M, τ (star a*a)=0 → a=0)
lemma projection_subtype {p : H →L[ℂ] H} (hpM : p∈M) (hp : IsStarProjection p) :
    IsStarProjection (⟨p,hpM⟩ : M) := by
  constructor
  · exact Subtype.ext hp.isIdempotentElem.eq
  · exact Subtype.ext hp.isSelfAdjoint.star_eq
include hfaith in
lemma gns_projection_iff (a : M) :
    IsStarProjection (τ.gnsStarAlgHom a) ↔ IsStarProjection a := by
  constructor
  · intro h
    constructor
    · apply gns_injective M τ hfaith
      simpa only [map_mul τ.gnsStarAlgHom a a] using h.isIdempotentElem.eq
    · apply gns_injective M τ hfaith
      simpa only [map_star τ.gnsStarAlgHom a] using h.isSelfAdjoint.star_eq
  · exact fun h => h.map τ.gnsStarAlgHom
include hfaith in
lemma gns_projection_le_iff {a b : M} (ha : IsStarProjection a) (hb : IsStarProjection b) :
    τ.gnsStarAlgHom a ≤ τ.gnsStarAlgHom b ↔ a≤b := by
  have hsource : a≤b ↔ a*b=a := ha.le_iff_mul_eq_left hb
  have htarget : τ.gnsStarAlgHom a ≤ τ.gnsStarAlgHom b ↔
      τ.gnsStarAlgHom a * τ.gnsStarAlgHom b = τ.gnsStarAlgHom a :=
    (ha.map τ.gnsStarAlgHom).le_iff_mul_eq_left (hb.map τ.gnsStarAlgHom)
  constructor
  · intro hab
    exact hsource.mpr ((gns_injective M τ hfaith)
      ((map_mul τ.gnsStarAlgHom a b).trans (htarget.mp hab)))
  · intro hab
    exact htarget.mpr ((map_mul τ.gnsStarAlgHom a b).symm.trans
      (congrArg τ.gnsStarAlgHom (hsource.mp hab)))
include hfaith in
theorem gns_noMinimal (hM : DiffuseProjection.HasNoMinimalProjections M) :
    DiffuseProjection.HasNoMinimalProjections (algebra M τ hτ hnormal) := by
  let representation := τ.gnsStarAlgHom
  intro p hpM hp hpn
  obtain ⟨a,rfl⟩ := hpM
  have ha := (gns_projection_iff M τ hfaith a).mp hp
  have han : (a : H →L[ℂ] H)≠0 := by
    intro hz
    have haz : a=0 := Subtype.ext hz
    exact hpn (by rw [haz,map_zero])
  have hap : IsStarProjection (a : H →L[ℂ] H) := ha.map M.toStarSubalgebra.subtype
  obtain ⟨q,hqM,hq,hqn,hqa,hqle⟩ := hM a a.property hap han
  let b : M := ⟨q,hqM⟩
  have hb : IsStarProjection b := projection_subtype M hqM hq
  have hble : representation b ≤ representation a :=
    (gns_projection_le_iff M τ hfaith hb ha).mpr hqle
  refine ⟨representation b,⟨b,rfl⟩,hb.map representation,?_,?_,hble⟩
  · intro hz
    have hbz : b=0 := (gns_injective M τ hfaith)
      (hz.trans (map_zero representation).symm)
    exact hqn (congrArg Subtype.val hbz)
  · intro he
    exact hqa (congrArg Subtype.val ((gns_injective M τ hfaith) he))
include hτ hnormal hfaith in
theorem exists_prescribed_projection_trace
    (hM : DiffuseProjection.HasNoMinimalProjections M)
    (e : M) (he : IsStarProjection e) {t : ℝ} (ht : 0≤t) (hte : t≤(τ e).re) :
    ∃ p : M, IsStarProjection p ∧ p≤e ∧ (τ p).re=t := by
  have htG : t≤(trace M τ (τ.gnsStarAlgHom e)).re := by rwa [trace_gns]
  obtain ⟨p,⟨a,ha⟩,hp,hpe,hpt⟩ := DiffuseProjection.exists_prescribed_trace
    (algebra M τ hτ hnormal) (trace M τ)
    (gns_noMinimal M τ hτ hnormal hfaith hM)
    (Complex.continuous_re.comp (trace_continuous M τ))
    (show τ.gnsStarAlgHom e ∈ algebra M τ hτ hnormal from ⟨e,rfl⟩)
    (he.map τ.gnsStarAlgHom) ht htG
  subst p
  have hpa := (gns_projection_iff M τ hfaith a).mp hp
  refine ⟨a,hpa,(gns_projection_le_iff M τ hfaith hpa he).mp hpe,?_⟩
  change (trace M τ (τ.gnsStarAlgHom a)).re=t at hpt
  simpa only [trace_gns] using hpt
include hfaith in
lemma projection_zero_of_trace_re_zero (e : M) (he : IsStarProjection e)
    (ht : (τ e).re=0) : e=0 := by
  apply hfaith
  rw [he.isSelfAdjoint.star_eq,he.isIdempotentElem.eq]
  have hn := τ.map_nonneg he.nonneg
  exact Complex.ext ht hn.2.symm
include hτ hnormal hfaith in
theorem exists_projection_partition (hM : DiffuseProjection.HasNoMinimalProjections M)
    (n : ℕ) (e : M) (he : IsStarProjection e) {t : ℝ} (ht : 0≤t)
    (htrace : (τ e).re=(n:ℝ)*t) :
    ∃ p : Fin n → M, (∀ i, IsStarProjection (p i) ∧ p i≤e ∧ (τ (p i)).re=t) ∧
      (∀ i j, i≠j → p i*p j=0) ∧ ∑ i,p i=e := by
  induction n generalizing e with
  | zero =>
    have hez : e=0 := projection_zero_of_trace_re_zero M τ hfaith e he (by simpa using htrace)
    subst e
    refine ⟨Fin.elim0,?_,?_,?_⟩
    · exact fun i => Fin.elim0 i
    · exact fun i => Fin.elim0 i
    · simp
  | succ n ih =>
    have hte : t≤(τ e).re := by rw [htrace,Nat.cast_succ]; nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    obtain ⟨p,hp,hple,hpt⟩ := exists_prescribed_projection_trace M τ hτ hnormal hfaith hM e he ht hte
    have her : IsStarProjection (e-p) := (hp.le_iff_sub he).mp hple
    have htr : (τ (e-p)).re=(n:ℝ)*t := by
      rw [map_sub,Complex.sub_re,htrace,hpt,Nat.cast_succ]
      ring
    obtain ⟨q,hq,hqq,hqsum⟩ := ih (e-p) her htr
    have hpq : ∀ i, p*q i=0 := by
      intro i
      have hfix := ((hq i).1.le_iff_mul_eq_right her).mp (hq i).2.1
      calc
        _=p*((e-p)*q i) := by rw [hfix]
        _=0 := by rw [←mul_assoc,mul_sub,(hp.le_iff_mul_eq_left he).mp hple,hp.isIdempotentElem.eq,sub_self,zero_mul]
    have hqp : ∀ i, q i*p=0 := by
      intro i
      simpa only [star_mul,hp.isSelfAdjoint.star_eq,(hq i).1.isSelfAdjoint.star_eq,star_zero] using congrArg star (hpq i)
    refine ⟨Fin.cons p q,?_,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨hp,hple,hpt⟩
      · exact ⟨(hq j).1,(hq j).2.1.trans (sub_le_self e hp.nonneg),(hq j).2.2⟩
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j _ => hpq j) j
        exact fun h => (h rfl).elim
      · refine Fin.cases (fun _ => hqp i) (fun j h => hqq i j (by simpa using h)) j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,hqsum]
      abel
end Kadison.NormalGNS
end
end
end
end OAI
-- FiniteFactorMatrices
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology BigOperators
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem finite_factor_equivalence_link (M : VonNeumannAlgebra H) (hM : FactorCorner.IsFactor M)
    (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M, τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0)
    {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (heq : τ ⟨e,heM⟩=τ ⟨f,hfM⟩) :
    ∃ v : Link M e f, v.initial=e ∧ v.final=f := by
  obtain ⟨v,hvi⟩ := finite_factor_comparison M hM τ hτ hfaith heM hfM he hf heq.le
  have hti : τ ⟨v.initial,v.initial_mem⟩=τ ⟨e,heM⟩ := congrArg τ (Subtype.ext hvi)
  have htf : τ ⟨v.final,v.final_mem⟩=τ ⟨f,hfM⟩ :=
    (v.trace_initial_final τ hτ).symm.trans (hti.trans heq)
  have hmem : f-v.final∈M := M.sub_mem hfM v.final_mem
  have hzero : τ ⟨f-v.final,hmem⟩=0 := by
    change τ ((⟨f,hfM⟩ : M)-⟨v.final,v.final_mem⟩)=0
    rw [map_sub,htf,sub_self]
  have hvf := (sub_eq_zero.mp (faithful_projection M τ hfaith hmem
    (v.residual_target_projection hf) hzero)).symm
  exact ⟨v,hvi,hvf⟩
end Kadison.PartialIsometryOrder
namespace Kadison.FiniteFactorMatrices
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
theorem partition_representation (M : VonNeumannAlgebra H) (hM : FactorCorner.IsFactor M)
    (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M, τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0)
    (p : I→M) (hp : ∀ i, IsStarProjection (p i))
    (heq : ∀ i j, τ (p i)=τ (p j))
    (horth : ∀ i j, i≠j → p i*p j=0) (hone : ∑ i,p i=1) :
    ∃ φ : Matrix I I ℂ →⋆ₐ[ℂ] M,
      ∀ i, φ (Matrix.single i i (1:ℂ))=p i := by
  let i₀ : I := Classical.choice inferInstance
  have hv : ∀ i, ∃ v : PartialIsometryOrder.Link M (p i₀) (p i),
      v.initial=p i₀ ∧ v.final=p i := by
    intro i
    exact PartialIsometryOrder.finite_factor_equivalence_link M hM τ hτ hfaith
      (p i₀).property (p i).property
      ((hp i₀).map M.toStarSubalgebra.subtype) ((hp i).map M.toStarSubalgebra.subtype)
      (heq i₀ i)
  choose v hvi hvf using hv
  let u : I→M := fun i => ⟨(v i).val,(v i).mem⟩
  have hsource : ∀ i, star (u i)*u i=p i₀ := fun i => Subtype.ext (hvi i)
  have hfinal : ∀ i, u i*star (u i)=p i := fun i => Subtype.ext (hvf i)
  have hfix : ∀ i, u i*p i₀=u i := by
    intro i
    apply Subtype.ext
    change (v i).val*(p i₀ : H →L[ℂ] H)=(v i).val
    simpa only [hvi i] using (v i).mul_initial
  have htarget : ∀ i, p i*u i=u i := by
    intro i
    apply Subtype.ext
    change (p i : H →L[ℂ] H)*(v i).val=(v i).val
    simpa only [hvf i] using (v i).final_mul
  refine ⟨MatrixUnits.ofPartialIsometries (p i₀) p u hsource hfinal hfix htarget
    (fun i => (hp i).isSelfAdjoint.star_eq) horth hone,?_⟩
  intro i
  rw [MatrixUnits.ofPartialIsometries_single,hfinal]
theorem exists_matrix_embedding (M : VonNeumannAlgebra H) (hM : FactorCorner.IsFactor M)
    (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M, τ (a*b)=τ (b*a))
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0)
    (hone : τ 1=1) (hdiffuse : DiffuseProjection.HasNoMinimalProjections M)
    (n : ℕ) (hn : 0<n) :
    ∃ φ : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] M, Function.Injective φ := by
  have hnR : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have htr : (τ 1).re=(n:ℝ)*(1/(n:ℝ)) := by rw [hone,Complex.one_re]; field_simp
  obtain ⟨p,hp,horth,hpsum⟩ := NormalGNS.exists_projection_partition M τ hτ hnormal hfaith
    hdiffuse n 1 (IsStarProjection.one _) (by positivity : 0≤1/(n:ℝ)) htr
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have heq : ∀ i j, τ (p i)=τ (p j) := by
    intro i j
    apply Complex.ext
    · rw [(hp i).2.2,(hp j).2.2]
    · exact (τ.map_nonneg (hp i).1.nonneg).2.symm.trans (τ.map_nonneg (hp j).1.nonneg).2
  obtain ⟨φ,_⟩ := partition_representation M hM τ hτ hfaith p (fun i => (hp i).1)
    heq horth hpsum
  have hneq : (0:M)≠1 := by
    intro h
    have hbad := congrArg τ h
    rw [map_zero,hone] at hbad
    exact zero_ne_one hbad
  let : Nontrivial M := ⟨⟨0,1,hneq⟩⟩
  exact ⟨φ,φ.toAlgHom.toRingHom.injective⟩
end Kadison.FiniteFactorMatrices
end
end
end
end OAI
-- DiagonalVonNeumann
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace
namespace Kadison.OperatorAmplification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type*) [Fintype ι] [DecidableEq ι]
def matrixUnit (i j : ι) : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι :=
  (single ι i).comp (PiLp.proj 2 (fun _ : ι => H) j)
omit [CompleteSpace H] [Fintype ι] in
@[simp] lemma matrixUnit_apply (i j : ι) (x : SumSpace (H:=H) ι) :
    matrixUnit ι i j x=single ι i (x j) := rfl
omit [CompleteSpace H] [Fintype ι] in
lemma matrixUnit_single (i j : ι) (x : H) :
    matrixUnit ι i j (single ι j x)=single ι i x := by
  simp
lemma matrixUnit_commutes (i j : ι) (T : H →L[ℂ] H) :
    matrixUnit ι (H:=H) i j*diagonal (H:=H) ι T=
      diagonal (H:=H) ι T*matrixUnit ι i j := by
  ext x k
  simp [mul_apply_eq_comp,diagonal_single]
lemma diagonal_of_matrixUnits (i₀ : ι) (T : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)
    (hT : ∀ i j, matrixUnit ι i j*T=T*matrixUnit ι i j) :
    T=diagonal (H:=H) ι (entry ι T i₀ i₀) := by
  have hs : ∀ j x, T (single ι j x)=single ι j (entry ι T i₀ i₀ x) := by
    intro j x
    have he := congrArg (fun R : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι => R (single ι i₀ x)) (hT j i₀)
    simpa [mul_apply_eq_comp,entry_apply] using he.symm
  ext x j
  conv_lhs => rw [←sum_single ι x]
  simp only [map_sum,hs]
  simp
def diagonalVonNeumann (i₀ : ι) (M : VonNeumannAlgebra H) : VonNeumannAlgebra (SumSpace (H:=H) ι) where
  toStarSubalgebra := M.toStarSubalgebra.map (diagonal (H:=H) ι)
  centralizer_centralizer' := by
    ext T
    constructor
    · intro hT
      have hU : ∀ i j, matrixUnit ι i j*T=T*matrixUnit ι i j := by
        intro i j
        apply hT
        rintro R ⟨a,ha,rfl⟩
        exact (matrixUnit_commutes ι i j a).symm
      let a := entry ι T i₀ i₀
      have he : T=diagonal (H:=H) ι a := diagonal_of_matrixUnits ι i₀ T hU
      have ha : a∈M := by
        rw [←SetLike.mem_coe,←M.centralizer_centralizer]
        intro b hb
        apply entry_commutes ι T b
        apply hT
        rintro R ⟨d,hd,rfl⟩
        have hh : d*b=b*d := hb d hd
        change diagonal (H:=H) ι d * diagonal (H:=H) ι b =
          diagonal (H:=H) ι b * diagonal (H:=H) ι d
        exact (map_mul (diagonal (H:=H) ι) d b).symm.trans
          ((congrArg (diagonal (H:=H) ι) hh).trans (map_mul (diagonal (H:=H) ι) b d))
      exact ⟨a,ha,he.symm⟩
    · rintro ⟨a,ha,rfl⟩
      apply diagonal_bicommutant ι M.toStarSubalgebra
      change a ∈ Set.centralizer (Set.centralizer (M : Set (H →L[ℂ] H)))
      rw [M.centralizer_centralizer]
      exact ha
@[simp] lemma mem_diagonalVonNeumann (i₀ : ι) (M : VonNeumannAlgebra H)
    (T : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) :
    T∈diagonalVonNeumann ι i₀ M ↔ ∃ a∈M,diagonal (H:=H) ι a=T := Iff.rfl
end Kadison.OperatorAmplification
end
end
end
end OAI
-- MatrixEntryWOT
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace Topology
open ContinuousLinearMapWOT
namespace Kadison.OperatorAmplification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type*) [Fintype ι] [DecidableEq ι]
omit [CompleteSpace H] in
lemma norm_single_eq (i : ι) (x : H) : ‖single ι i x‖=‖x‖ := by
  have he : single ι i x=PiLp.single 2 i x := by
    ext j
    simp [PiLp.single_apply]
  rw [he,PiLp.norm_single]
omit [CompleteSpace H] in
lemma norm_entry_le (T : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) (i j : ι) :
    ‖entry ι T i j‖≤‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (entry ι T i j) (norm_nonneg T)
  intro x
  change ‖T (single ι j x) i‖≤‖T‖*‖x‖
  calc
    _ ≤ ‖T (single ι j x)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖T‖*‖single ι j x‖ := T.le_opNorm _
    _ = ‖T‖*‖x‖ := by rw [norm_single_eq]
omit [CompleteSpace H] in
lemma continuous_entryWOT (i j : ι) :
    Continuous (fun T : SumSpace (H:=H) ι →WOT[ℂ] SumSpace (H:=H) ι =>
      ofCLM (entry ι T.toCLM i j)) := by
  change Continuous (fun T : SumSpace (H:=H) ι →WOT[ℂ] SumSpace (H:=H) ι =>
    (ofCLM (PiLp.proj 2 (fun _ : ι => H) i)).comp ((T).comp (ofCLM (single ι j))))
  exact (continuous_postcomp _).comp (continuous_precomp _)
end Kadison.OperatorAmplification
end
end
end
end OAI
-- CFCIntertwiner
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder ContinuousFunctionalCalculus
namespace Kadison.CFCIntertwiner
variable {A : Type*} [CStarAlgebra A]
local instance : ContinuousFunctionalCalculus ℂ (A × A) IsStarNormal :=
  IsStarNormal.instContinuousFunctionalCalculus
local instance : ContinuousFunctionalCalculus ℝ (A × A) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus
lemma semiconj_cfc (x a b : A) (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (h : x*a=b*x) (f : ℝ → ℝ) (hf : Continuous f) :
    x*cfc f a=cfc f b*x := by
  have hab : IsSelfAdjoint (a,b) := Prod.ext ha hb
  have hc : ∀ g : C(spectrum ℝ (a,b),ℝ),
      x*(cfcHom hab g).1=(cfcHom hab g).2*x := by
    intro g
    induction g using ContinuousMap.induction_on_of_compact with
    | const r =>
      change x*((cfcHom hab) (algebraMap ℝ _ r)).1=((cfcHom hab) (algebraMap ℝ _ r)).2*x
      rw [AlgHomClass.commutes]
      change x*algebraMap ℝ A r=algebraMap ℝ A r*x
      exact (Algebra.commutes r x).symm
    | id => simpa only [cfcHom_id] using h
    | star_id => simpa only [map_star,cfcHom_id,Prod.fst_star,Prod.snd_star,ha.star_eq,hb.star_eq] using h
    | add g k hg hk => simp only [map_add,Prod.fst_add,Prod.snd_add,mul_add,add_mul,hg,hk]
    | mul g k hg hk =>
      simp only [map_mul,Prod.fst_mul,Prod.snd_mul]
      calc
        x*((cfcHom hab g).1*(cfcHom hab k).1)=
          (x*(cfcHom hab g).1)*(cfcHom hab k).1 := (mul_assoc ..).symm
        _=((cfcHom hab g).2*x)*(cfcHom hab k).1 := by rw [hg]
        _=(cfcHom hab g).2*((cfcHom hab k).2*x) := by rw [mul_assoc,hk]
        _=((cfcHom hab g).2*(cfcHom hab k).2)*x := (mul_assoc ..).symm
    | frequently g hg =>
      have closed : IsClosed {k : C(spectrum ℝ (a,b),ℝ) |
          x*(cfcHom hab k).1=(cfcHom hab k).2*x} :=
        isClosed_eq ((cfcHom_continuous hab).fst.const_mul x)
          ((cfcHom_continuous hab).snd.mul_const x)
      exact closed.mem_of_frequently_of_tendsto hg Filter.tendsto_id
  have hh : x*(cfc f (a,b)).1=(cfc f (a,b)).2*x := by
    rw [cfc_apply f (a,b) hab hf.continuousOn]
    exact hc _
  rw [cfc_map_prod (S := ℂ) f a b hf.continuousOn hab ha hb] at hh
  exact hh
end Kadison.CFCIntertwiner
end
end
end
end OAI
-- CFCTraceMoments
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder ContinuousFunctionalCalculus
namespace Kadison.CFCTraceMoments
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
local instance : ContinuousFunctionalCalculus ℂ (A × A) IsStarNormal :=
  IsStarNormal.instContinuousFunctionalCalculus
local instance : ContinuousFunctionalCalculus ℝ (A × A) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus
lemma trace_cfc_of_powers (τ : A →ₚ[ℂ] ℂ) (a b : A)
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (hpow : ∀ n : ℕ,τ (a^n)=τ (b^n)) (f : ℝ → ℝ) (hf : Continuous f) :
    τ (cfc f a)=τ (cfc f b) := by
  have hab : IsSelfAdjoint (a,b) := Prod.ext ha hb
  have hpoly (p : Polynomial ℝ) : τ (Polynomial.aeval a p)=τ (Polynomial.aeval b p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,hp,hq]
    | monomial n r =>
      simp only [Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
      change τ.toLinearMap (r • a^n)=τ.toLinearMap (r • b^n)
      rw [LinearMap.map_smul_of_tower,LinearMap.map_smul_of_tower]
      exact congrArg (fun z : ℂ => r • z) (hpow n)
  let S : Set C(spectrum ℝ (a,b),ℝ) :=
    {g | τ (cfcHom hab g).1=τ (cfcHom hab g).2}
  have hS : IsClosed S := isClosed_eq
    ((map_continuous τ).comp (cfcHom_continuous hab).fst)
    ((map_continuous τ).comp (cfcHom_continuous hab).snd)
  have hsub : (polynomialFunctions (spectrum ℝ (a,b)) : Set C(spectrum ℝ (a,b),ℝ))⊆S := by
    rw [polynomialFunctions_coe]
    rintro g ⟨p,rfl⟩
    change τ (cfcHom hab (Polynomial.toContinuousMapOnAlgHom (spectrum ℝ (a,b)) p)).1=
      τ (cfcHom hab (Polynomial.toContinuousMapOnAlgHom (spectrum ℝ (a,b)) p)).2
    have he : cfcHom hab (Polynomial.toContinuousMapOnAlgHom (spectrum ℝ (a,b)) p)=
        Polynomial.aeval (a,b) p := by
      rw [← cfc_polynomial p (a,b) hab,cfc_apply p.eval (a,b) hab p.continuous.continuousOn]
      rfl
    rw [he,Polynomial.aeval_prod_apply]
    exact hpoly p
  have hd : closure (polynomialFunctions (spectrum ℝ (a,b)) : Set C(spectrum ℝ (a,b),ℝ))=Set.univ := by
    rw [←Subalgebra.topologicalClosure_coe,polynomialFunctions.topologicalClosure]
    rfl
  have all : ∀ g : C(spectrum ℝ (a,b),ℝ),g∈S :=
    fun g => closure_minimal hsub hS (hd.symm ▸ Set.mem_univ g)
  have hm : τ (cfc f (a,b)).1=τ (cfc f (a,b)).2 := by
    rw [cfc_apply f (a,b) hab hf.continuousOn]
    exact all _
  rw [cfc_map_prod (S := ℂ) f a b hf.continuousOn hab ha hb] at hm
  exact hm
omit [StarOrderedRing A] in
lemma trace_cyclic_powers (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A,τ (a*b)=τ (b*a))
    (a b : A) (n : ℕ) : τ ((a*b)^n)=τ ((b*a)^n) := by
  cases n with
  | zero => simp
  | succ n =>
    have h : SemiconjBy a (b*a) (a*b) := (mul_assoc a b a).symm
    have hn := h.pow_right n
    change a*(b*a)^n=(a*b)^n*a at hn
    calc
      τ ((a*b)^(n+1))=τ (((a*b)^n*a)*b) := by rw [pow_succ,mul_assoc]
      _=τ ((a*(b*a)^n)*b) := by rw [hn]
      _=τ ((b*a)^n*(b*a)) := by rw [mul_assoc,hτ a ((b*a)^n*b),mul_assoc]
      _=τ ((b*a)^(n+1)) := by rw [pow_succ]
end Kadison.CFCTraceMoments
end
end
end
end OAI
-- BalancedDefect
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.BalancedDilation
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
lemma sqrt_eq_real_cfc (a : A) (ha : 0≤a) : CFC.sqrt a=cfc Real.sqrt a := by
  rw [CFC.sqrt_eq_real_sqrt a ha,cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
lemma defect_nonneg (x : A) (hx : ‖x‖≤1) : 0≤1-x*star x := by
  apply sub_nonneg.mpr
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg (x*star x) (mul_star_self_nonneg x)).mp
  rw [CStarRing.norm_self_mul_star]
  exact (mul_le_mul_of_nonneg_right hx (norm_nonneg x)).trans (by simpa using hx)
lemma defect_intertwines (x : A) (hx : ‖x‖≤1) :
    CFC.sqrt (1-x*star x)*x=x*CFC.sqrt (1-star x*x) := by
  have h₁ := defect_nonneg x hx
  have h₂ : 0≤1-star x*x := by simpa only [star_star] using defect_nonneg (star x) (by simpa using hx)
  rw [sqrt_eq_real_cfc _ h₁,sqrt_eq_real_cfc _ h₂]
  exact (CFCIntertwiner.semiconj_cfc x (1-star x*x) (1-x*star x)
    (IsSelfAdjoint.of_nonneg h₂) (IsSelfAdjoint.of_nonneg h₁)
    (by noncomm_ring) Real.sqrt Real.continuous_sqrt).symm
lemma sqrt_sub_one_cfc (a : A) (ha : IsSelfAdjoint a) (hpos : 0≤1-a) :
    CFC.sqrt (1-a)=cfc (fun r : ℝ => Real.sqrt (1-r)) a := by
  have he : cfc (fun r : ℝ => 1-r) a=1-a := by
    simpa only [cfc_const (1 : ℝ) a ha,map_one,cfc_id' ℝ a ha] using
      cfc_sub (fun _ : ℝ => 1) (fun r : ℝ => r) a
  rw [sqrt_eq_real_cfc _ hpos,←he,←cfc_comp Real.sqrt (fun r : ℝ => 1-r) a]
  rfl
lemma defect_trace (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A,τ (a*b)=τ (b*a))
    (x : A) (hx : ‖x‖≤1) : τ (CFC.sqrt (1-x*star x))=τ (CFC.sqrt (1-star x*x)) := by
  have h₁ := defect_nonneg x hx
  have h₂ : 0≤1-star x*x := by simpa only [star_star] using defect_nonneg (star x) (by simpa using hx)
  rw [sqrt_sub_one_cfc _ (by cfc_tac) h₁,sqrt_sub_one_cfc _ (by cfc_tac) h₂]
  apply CFCTraceMoments.trace_cfc_of_powers τ (x*star x) (star x*x)
    (by cfc_tac) (by cfc_tac)
    (fun n => CFCTraceMoments.trace_cyclic_powers τ hτ x (star x) n)
  fun_prop
end Kadison.BalancedDilation
end
end
end
end OAI
-- BalancedSymmetry
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder Matrix
namespace Kadison.BalancedDilation
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
def symmetry (x : A) : CStarMatrix (Fin 2) (Fin 2) A :=
  CStarMatrix.ofMatrix !![CFC.sqrt (1-x*star x), x; star x, -CFC.sqrt (1-star x*x)]
lemma symmetry_selfAdjoint (x : A) : IsSelfAdjoint (symmetry x) := by
  apply CStarMatrix.ext
  intro i j
  have hl := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (1-x*star x))).star_eq
  have hr := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (1-star x*x))).star_eq
  fin_cases i <;> fin_cases j <;> simp [symmetry,CStarMatrix.star_apply,hl,hr]
lemma symmetry_mul_self (x : A) (hx : ‖x‖≤1) : symmetry x*symmetry x=1 := by
  have h₁ := defect_nonneg x hx
  have h₂ : 0≤1-star x*x := by
    simpa only [star_star] using defect_nonneg (star x) (by simpa using hx)
  have hl := CFC.sqrt_mul_sqrt_self (1-x*star x) h₁
  have hr := CFC.sqrt_mul_sqrt_self (1-star x*x) h₂
  have hi := defect_intertwines x hx
  have hi' := defect_intertwines (star x) (by simpa using hx)
  simp only [star_star] at hi'
  apply CStarMatrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [symmetry,CStarMatrix.mul_apply,Fin.sum_univ_two,hl,hr,hi,hi']
lemma symmetry_unitary (x : A) (hx : ‖x‖≤1) : symmetry x∈unitary (CStarMatrix (Fin 2) (Fin 2) A) := by
  rw [Unitary.mem_iff]
  rw [(symmetry_selfAdjoint x).star_eq,symmetry_mul_self x hx]
  exact ⟨rfl,rfl⟩
lemma symmetry_diagonal_trace (τ : A →ₚ[ℂ] ℂ)
    (hτ : ∀ a b : A,τ (a*b)=τ (b*a)) (x : A) (hx : ‖x‖≤1) :
    ∑ i : Fin 2,τ (symmetry x i i)=0 := by
  simp [Fin.sum_univ_two,symmetry,defect_trace τ hτ x hx]
end Kadison.BalancedDilation
end
end
end
end OAI
-- MatrixTraceFaithful
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace ComplexOrder
namespace Kadison.MatrixGNS
variable {A ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Fintype ι]
local instance : DecidableEq ι := Classical.decEq ι
variable (τ : A →ₚ[ℂ] ℂ)
omit [Fintype ι] in
lemma algebraArray_eq_zero_iff
    (hfaith : ∀ a : A, τ (star a*a)=0 → a=0) (X : CStarMatrix ι ι A) :
    algebraArray τ X=0 ↔ X=0 := by
  constructor
  · intro h
    apply CStarMatrix.ext
    intro i j
    have hv := congrArg (fun v : ArraySpace (ι:=ι) τ => v i j) h
    exact (TracialGNS.coe_preGNS_eq_zero_iff τ hfaith (X i j)).mp hv
  · rintro rfl
    ext i j
    change (τ.toPreGNS 0 : τ.GNS)=0
    exact (TracialGNS.coe_preGNS_eq_zero_iff τ hfaith 0).mpr rfl
lemma trace_faithful [Nonempty ι]
    (hfaith : ∀ a : A, τ (star a*a)=0 → a=0) (X : CStarMatrix ι ι A)
    (hz : trace (ι:=ι) τ (star X*X)=0) : X=0 := by
  have hv : representation τ X (vacuum (ι:=ι) τ)=0 := by
    change VectorFunctional.functional (vacuum (ι:=ι) τ)
      (representation τ (star X*X))=0 at hz
    rw [map_mul,map_star,VectorFunctional.functional_star_mul] at hz
    exact inner_self_eq_zero.mp hz
  rw [representation_vacuum] at hv
  apply (algebraArray_eq_zero_iff τ hfaith X).mp
  exact (smul_eq_zero.mp hv).resolve_left (scale_ne_zero (ι:=ι))
omit [Fintype ι] in
lemma balanced_symmetry_trace_zero
    (hτ : ∀ a b : A, τ (a*b)=τ (b*a)) (x : A) (hx : ‖x‖≤1) :
    trace (ι:=Fin 2) τ (BalancedDilation.symmetry x)=0 := by
  rw [trace_apply]
  rw [BalancedDilation.symmetry_diagonal_trace τ hτ x hx,mul_zero]
end Kadison.MatrixGNS
end
end
end
end OAI
-- NormalSubalgebra
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder Topology InnerProductSpace
namespace Kadison.NormalSubalgebra
open TracialGNS
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M N : VonNeumannAlgebra H) (hNM : N≤M)
def inclusion : N →⋆ₐ[ℂ] M := StarSubalgebra.inclusion hNM
@[simp] lemma inclusion_apply (a : N) : (inclusion M N hNM a:H →L[ℂ] H)=(a:H →L[ℂ] H) := rfl
variable (τ : M →ₚ[ℂ] ℂ)
def trace : N →ₚ[ℂ] ℂ where
  toLinearMap := τ.toLinearMap.comp (inclusion M N hNM).toLinearMap
  monotone' := fun _ _ h => τ.monotone h
@[simp] lemma trace_apply (a : N) : trace M N hNM τ a=τ (inclusion M N hNM a) := rfl
lemma normal (hτ : NormalGNS.BoundedWOTContinuous M τ) :
    NormalGNS.BoundedWOTContinuous N (trace M N hNM τ) := by
  intro C
  let f : {T : H →WOT[ℂ] H // T.toCLM∈N ∧ ‖T.toCLM‖≤C} →
      {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C} :=
    fun a => ⟨a.val,hNM a.property.1,a.property.2⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  exact (hτ C).comp hf
lemma tracial (hτ : ∀ a b : M,τ (a*b)=τ (b*a)) (a b : N) :
    trace M N hNM τ (a*b)=trace M N hNM τ (b*a) := by
  simpa only [trace_apply,map_mul] using hτ (inclusion M N hNM a) (inclusion M N hNM b)
lemma one (hone : τ 1=1) : trace M N hNM τ 1=1 := by rw [trace_apply,map_one,hone]
lemma faithful (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (a : N)
    (ha : trace M N hNM τ (star a*a)=0) : a=0 := by
  have he := hfaith (inclusion M N hNM a) (by simpa only [trace_apply,map_mul,map_star] using ha)
  apply Subtype.ext
  exact congrArg (fun x : M => (x : H →L[ℂ] H)) he
lemma vector_norm (a : N) :
    ‖algebraVector (trace M N hNM τ) a‖=‖algebraVector τ (inclusion M N hNM a)‖ := by
  have hi : inner ℂ (algebraVector (trace M N hNM τ) a) (algebraVector (trace M N hNM τ) a)=
      inner ℂ (algebraVector τ (inclusion M N hNM a)) (algebraVector τ (inclusion M N hNM a)) := by
    exact (inner_algebraVector (trace M N hNM τ) a a).trans
      (inner_algebraVector τ (inclusion M N hNM a) (inclusion M N hNM a)).symm
  have hr := congrArg (RCLike.re : ℂ → ℝ) hi
  have hs := (norm_sq_eq_re_inner (𝕜:=ℂ) (algebraVector (trace M N hNM τ) a)).trans
    (hr.trans (norm_sq_eq_re_inner (𝕜:=ℂ) (algebraVector τ (inclusion M N hNM a))).symm)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
end Kadison.NormalSubalgebra
end
end
end
end OAI
-- FejerTest
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace ComplexOrder
namespace Kadison.FejerTest
lemma sum_fin_val (n : ℕ) :
    (∑ i : Fin n, (i.val : ℝ)) = (n : ℝ) * ((n : ℝ)-1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_add, Nat.cast_one]
    ring
lemma hankel_average (N : ℕ) (hN : 0 < N) :
    (N : ℝ)⁻¹ * ∑ j : Fin N, ∑ k : Fin N,
      (((2*N : ℝ) - j.val - k.val - 1) / (2*N : ℝ)^2) = 1/4 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_fin_val]
  simp only [← Finset.mul_sum, sum_fin_val]
  field_simp [hn]
  ring
lemma triangular_count (m l : ℕ) :
    (∑ j ∈ Finset.range m, ∑ i ∈ Finset.range m,
      if i = j+l then (1 : ℂ) else 0) = ((m-l : ℕ) : ℂ) := by
  have hs (j : ℕ) : (∑ i ∈ Finset.range m, if i = j+l then (1 : ℂ) else 0) =
      if j+l < m then 1 else 0 := by simp [Finset.mem_range]
  simp only [hs]
  have he : ∀ j : ℕ, j+l < m ↔ j < m-l := by omega
  simp only [he]
  rw [← Finset.sum_filter]
  have hf : (Finset.range m).filter (fun j => j < m-l) = Finset.range (m-l) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp [hf]
variable {A : Type*} [CStarAlgebra A]
def powerAverage (w : A) (m : ℕ) : A :=
  ((m : ℂ)⁻¹) • ∑ i ∈ Finset.range m, w^i
def testPolynomial (w : A) (m : ℕ) : A :=
  star (powerAverage w m) * powerAverage w m - ((m : ℂ)⁻¹) • (1 : A)
lemma norm_powerAverage_le (w : A) (m : ℕ) (hm : 0 < m) (hw : ‖w‖ ≤ 1) :
    ‖powerAverage w m‖ ≤ 1 := by
  nontriviality A
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold powerAverage
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (m : ℝ)⁻¹ * ∑ _i ∈ Finset.range m, (1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (le_of_lt hm'))
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      cases i with
      | zero => simp
      | succ i =>
        exact (norm_pow_le' w (Nat.succ_pos i)).trans
          ((pow_le_pow_left₀ (norm_nonneg _) hw _).trans_eq (one_pow _))
    _ = 1 := by simp [ne_of_gt hm']
lemma testPolynomial_selfAdjoint (w : A) (m : ℕ) :
    IsSelfAdjoint (testPolynomial w m) := by
  unfold testPolynomial
  exact (IsSelfAdjoint.star_mul_self _).sub
    (IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (IsSelfAdjoint.one A))
lemma norm_testPolynomial_le (w : A) (m : ℕ) (hm : 0 < m) (hw : ‖w‖ ≤ 1) :
    ‖testPolynomial w m‖ ≤ 2 := by
  nontriviality A
  have hq := norm_powerAverage_le w m hm hw
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc
    _ ≤ ‖star (powerAverage w m) * powerAverage w m‖ + ‖((m : ℂ)⁻¹) • (1 : A)‖ :=
      norm_sub_le _ _
    _ ≤ 1+1 := by
      apply add_le_add
      · apply (norm_mul_le _ _).trans
        simpa only [norm_star, mul_one] using
          (mul_le_mul hq hq (norm_nonneg _) zero_le_one)
      · rw [norm_smul, norm_inv, Complex.norm_natCast]
        exact (mul_le_mul_of_nonneg_left (le_of_eq (norm_one (α := A))) (by positivity)).trans
          (by simpa using (inv_le_one₀ (by positivity : (0 : ℝ) < m)).mpr hm')
    _ = 2 := by norm_num
variable [PartialOrder A] [StarOrderedRing A]
variable (φ : A →ₚ[ℂ] ℂ) (w : A)
def HaarMoments : Prop :=
  ∀ i j : ℕ, φ (star (w^i) * w^j) = if i=j then 1 else 0
variable (hhaar : HaarMoments φ w)
include hhaar
omit [StarOrderedRing A] in
lemma moment_power (l : ℕ) : φ (w^l) = if l=0 then 1 else 0 := by
  simpa [eq_comm] using hhaar 0 l
omit [StarOrderedRing A] in
lemma moment_square_shift (m l : ℕ) :
    φ (star (powerAverage w m) * powerAverage w m * w^l) =
      (m : ℂ)⁻¹ * (m : ℂ)⁻¹ * ((m-l : ℕ) : ℂ) := by
  change ∀ i j : ℕ, φ (star (w^i) * w^j) = if i=j then 1 else 0 at hhaar
  have hs : star ((m : ℂ)⁻¹) = (m : ℂ)⁻¹ := by simp
  simp only [powerAverage, star_smul, hs, star_sum,
    smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum, map_smul,
    map_sum, smul_eq_mul, mul_assoc, ← pow_add, hhaar]
  simp only [← Finset.mul_sum, ← mul_assoc]
  rw [triangular_count]
omit [StarOrderedRing A] in
lemma moment_square (m : ℕ) (hm : 0 < m) :
    φ (star (powerAverage w m) * powerAverage w m) = (m : ℂ)⁻¹ := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  simpa [hm'] using moment_square_shift φ w hhaar m 0
omit [StarOrderedRing A] in
lemma moment_testPolynomial (h1 : φ 1 = 1) (m : ℕ) (hm : 0 < m) :
    φ (testPolynomial w m) = 0 := by
  simp [testPolynomial, moment_square φ w hhaar m hm, h1]
omit [StarOrderedRing A] in
lemma positive_coefficient (m l : ℕ) (hm : 0 < m)
    (hl : 0 < l) (hlm : l < m) :
    φ (testPolynomial w m * w^l) = ((m : ℂ) - (l : ℂ)) / (m : ℂ)^2 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  simp only [testPolynomial, sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul,
    moment_square_shift φ w hhaar, moment_power φ w hhaar,
    if_neg (Nat.ne_of_gt hl), smul_zero, sub_zero]
  rw [Nat.cast_sub (Nat.le_of_lt hlm)]
  field_simp
omit hhaar in
lemma preGNS_mul_norm_le (a b : A) :
    ‖φ.toPreGNS (a*b)‖ ≤ ‖a‖ * ‖φ.toPreGNS b‖ := by
  have hn : ‖φ.leftMulMapPreGNS a‖ ≤ ‖a‖ :=
    LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  exact ((φ.leftMulMapPreGNS a).le_opNorm (φ.toPreGNS b)).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
omit hhaar in
lemma norm_preGNS_one (h1 : φ 1 = 1) : ‖φ.toPreGNS 1‖ = 1 := by
  simp [PositiveLinearMap.preGNS_norm_def, h1]
lemma norm_preGNS_powerAverage (m : ℕ) (hm : 0 < m) :
    ‖φ.toPreGNS (powerAverage w m)‖ = Real.sqrt ((m : ℝ)⁻¹) := by
  rw [PositiveLinearMap.preGNS_norm_def]
  change Real.sqrt (φ (star (powerAverage w m) * powerAverage w m)).re = _
  rw [moment_square φ w hhaar m hm]
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
lemma norm_preGNS_testPolynomial (h1 : φ 1 = 1) (m : ℕ) (hm : 0 < m)
    (hw : ‖w‖ ≤ 1) :
    ‖φ.toPreGNS (testPolynomial w m)‖ ≤ 2 * Real.sqrt ((m : ℝ)⁻¹) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs := norm_preGNS_powerAverage φ w hhaar m hm
  have hq := norm_powerAverage_le w m hm hw
  have hi : (m : ℝ)⁻¹ ≤ Real.sqrt ((m : ℝ)⁻¹) := by
    have hp : 0 ≤ (m : ℝ)⁻¹ := by positivity
    have hu : (m : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr hm'
    have hh := Real.sq_sqrt hp
    have := Real.sqrt_nonneg ((m : ℝ)⁻¹)
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hu)]
  calc
    _ ≤ ‖φ.toPreGNS (star (powerAverage w m) * powerAverage w m)‖ +
        ‖φ.toPreGNS (((m : ℂ)⁻¹) • (1 : A))‖ := by
      simpa only [testPolynomial, map_sub] using
        norm_sub_le (φ.toPreGNS (star (powerAverage w m) * powerAverage w m))
          (φ.toPreGNS (((m : ℂ)⁻¹) • (1 : A)))
    _ ≤ Real.sqrt ((m : ℝ)⁻¹) + (m : ℝ)⁻¹ := by
      apply add_le_add
      · apply (preGNS_mul_norm_le φ _ _).trans
        rw [norm_star, hs]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)
      · simp only [map_smul, norm_smul, norm_inv, Complex.norm_natCast,
          norm_preGNS_one φ h1, mul_one, le_refl]
    _ ≤ _ := by linarith
end Kadison.FejerTest
end
end
end
end OAI
-- FiniteHankel
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap
namespace Kadison.FreeCorner
variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
def compress (V : K →ₗᵢ[ℂ] H) (T : H →L[ℂ] H) : K →L[ℂ] K :=
  (V.toContinuousLinearMap.adjoint.comp T).comp V.toContinuousLinearMap
lemma norm_compress_le (V : K →ₗᵢ[ℂ] H) (T : H →L[ℂ] H) :
    ‖compress V T‖ ≤ ‖T‖ := by
  have hv : ‖V.toContinuousLinearMap‖ ≤ 1 := V.norm_toContinuousLinearMap_le
  have hv' : ‖V.toContinuousLinearMap.adjoint‖ ≤ 1 := by rw [adjoint.norm_map]; exact hv
  calc
    ‖compress V T‖ ≤ ‖V.toContinuousLinearMap.adjoint‖ * ‖T‖ *
        ‖V.toContinuousLinearMap‖ := (opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖T‖ * 1 := mul_le_mul
      (mul_le_mul_of_nonneg_right hv' (norm_nonneg _)) hv (norm_nonneg _)
      (by positivity)
    _ = ‖T‖ := by ring
lemma compression_commutator_identity (V : K →ₗᵢ[ℂ] H)
    (G L : H →L[ℂ] H) (J : K →L[ℂ] K) :
    compress V (G * L - L * G) =
      J * compress V L - compress V L * J +
      (G.adjoint.comp V.toContinuousLinearMap -
        V.toContinuousLinearMap.comp J.adjoint).adjoint.comp
        (L.comp V.toContinuousLinearMap) -
      V.toContinuousLinearMap.adjoint.comp
        (L.comp (G.comp V.toContinuousLinearMap - V.toContinuousLinearMap.comp J)) := by
  simp only [compress, mul_def, comp_sub, sub_comp, map_sub,
    adjoint_comp, adjoint_adjoint, comp_assoc]
  abel
lemma norm_compression_commutator_le (V : K →ₗᵢ[ℂ] H)
    (G L : H →L[ℂ] H) (J : K →L[ℂ] K) {d d' : ℝ}
    (hd : ‖G.comp V.toContinuousLinearMap - V.toContinuousLinearMap.comp J‖ ≤ d)
    (hd' : ‖G.adjoint.comp V.toContinuousLinearMap -
      V.toContinuousLinearMap.comp J.adjoint‖ ≤ d') :
    ‖J * compress V L - compress V L * J‖ ≤
      ‖G * L - L * G‖ + (d + d') * ‖L‖ := by
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have hd0' : 0 ≤ d' := (norm_nonneg _).trans hd'
  let R := G.comp V.toContinuousLinearMap - V.toContinuousLinearMap.comp J
  let R' := G.adjoint.comp V.toContinuousLinearMap - V.toContinuousLinearMap.comp J.adjoint
  have hv : ‖V.toContinuousLinearMap‖ ≤ 1 := V.norm_toContinuousLinearMap_le
  have hv' : ‖V.toContinuousLinearMap.adjoint‖ ≤ 1 := by rw [adjoint.norm_map]; exact hv
  have h1 : ‖R'.adjoint.comp (L.comp V.toContinuousLinearMap)‖ ≤ d' * ‖L‖ := by
    calc
      _ ≤ ‖R'.adjoint‖ * (‖L‖ * ‖V.toContinuousLinearMap‖) :=
        (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ d' * (‖L‖ * 1) := mul_le_mul
        (by simpa only [adjoint.norm_map, R'] using hd')
        (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) (by positivity) hd0'
      _ = d' * ‖L‖ := by ring
  have h2 : ‖V.toContinuousLinearMap.adjoint.comp (L.comp R)‖ ≤ d * ‖L‖ := by
    calc
      _ ≤ ‖V.toContinuousLinearMap.adjoint‖ * (‖L‖ * ‖R‖) :=
        (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (‖L‖ * d) := mul_le_mul hv'
        (mul_le_mul_of_nonneg_left hd (norm_nonneg _)) (by positivity) (by positivity)
      _ = d * ‖L‖ := by ring
  have heq : J * compress V L - compress V L * J =
      compress V (G * L - L * G) - R'.adjoint.comp (L.comp V.toContinuousLinearMap) +
        V.toContinuousLinearMap.adjoint.comp (L.comp R) := by
    rw [compression_commutator_identity]
    dsimp [R, R']
    abel
  rw [heq]
  calc
    _ ≤ ‖compress V (G * L - L * G)‖ +
        ‖R'.adjoint.comp (L.comp V.toContinuousLinearMap)‖ +
        ‖V.toContinuousLinearMap.adjoint.comp (L.comp R)‖ := (norm_add_le _ _).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ‖G * L - L * G‖ + d' * ‖L‖ + d * ‖L‖ :=
      add_le_add (add_le_add (norm_compress_le V _) h1) h2
    _ = _ := by ring
lemma compressed_commutator_bound (V : K →ₗᵢ[ℂ] H)
    (G L : H →L[ℂ] H) (J : K →L[ℂ] K) {c ε : ℝ}
    (hG : ‖G * L - L * G‖ ≤ ε * ‖L‖)
    (hR : ‖G.comp V.toContinuousLinearMap - V.toContinuousLinearMap.comp J‖ ≤ 2*c*ε)
    (hR' : ‖G.adjoint.comp V.toContinuousLinearMap -
      V.toContinuousLinearMap.comp J.adjoint‖ ≤ 2*c*ε) :
    ‖J * compress V L - compress V L * J‖ ≤ (1+4*c)*ε*‖L‖ := by
  calc
    _ ≤ ‖G * L - L * G‖ + (2*c*ε + 2*c*ε)*‖L‖ :=
      norm_compression_commutator_le V G L J hR hR'
    _ ≤ ε*‖L‖ + (2*c*ε + 2*c*ε)*‖L‖ := add_le_add hG le_rfl
    _ = _ := by ring
end Kadison.FreeCorner
namespace Kadison.FiniteCompression
open scoped BigOperators InnerProductSpace
open ContinuousLinearMap
variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {I : Type*} [Fintype I] [DecidableEq I]
omit [CompleteSpace H] [DecidableEq I] in
lemma inner_sum_diagonal (x y : I → H)
    (h : ∀ i j, i ≠ j → inner ℂ (x i) (y j) = 0) :
    inner ℂ (∑ i, x i) (∑ i, y i) = ∑ i, inner ℂ (x i) (y i) := by
  simp only [sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_eq_single i (fun j _ hji => h j i hji) (by simp)
omit [CompleteSpace H] [DecidableEq I] in
lemma norm_sum_sq (x : I → H) (h : ∀ i j, i ≠ j → inner ℂ (x i) (x j) = 0) :
    ‖∑ i, x i‖^2 = ∑ i, ‖x i‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_sum_diagonal x x h, map_sum]
  exact Finset.sum_congr rfl (fun i _ => (norm_sq_eq_re_inner (𝕜 := ℂ) (x i)).symm)
def average (c : ℝ) (U : I → K →L[ℂ] H) : K →L[ℂ] H :=
  (c : ℂ) • ∑ i, U i
omit [CompleteSpace H] [CompleteSpace K] [DecidableEq I] in
@[simp] lemma average_apply (c : ℝ) (U : I → K →L[ℂ] H) (x : K) :
    average c U x = (c : ℂ) • ∑ i, U i x := by simp [average]
omit [CompleteSpace H] [CompleteSpace K] [DecidableEq I] in
lemma average_inner (c : ℝ) (U : I → K →ₗᵢ[ℂ] H)
    (horth : ∀ i j, i ≠ j → ∀ x y : K, inner ℂ (U i x) (U j y) = 0)
    (hscale : c^2 * Fintype.card I = 1) (x y : K) :
    inner ℂ (average c (fun i => (U i).toContinuousLinearMap) x)
      (average c (fun i => (U i).toContinuousLinearMap) y) = inner ℂ x y := by
  simp only [average_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, LinearIsometry.coe_toContinuousLinearMap]
  rw [inner_sum_diagonal (fun i => U i x) (fun i => U i y)
    (fun i j hij => horth i j hij x y)]
  simp only [LinearIsometry.inner_map_map, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hs : (c : ℂ)^2 * (Fintype.card I : ℂ) = 1 := by exact_mod_cast hscale
  calc
    _ = ((c : ℂ)^2 * (Fintype.card I : ℂ)) * inner ℂ x y := by ring
    _ = _ := by rw [hs, one_mul]
def averageIsometry (c : ℝ) (U : I → K →ₗᵢ[ℂ] H)
    (horth : ∀ i j, i ≠ j → ∀ x y : K, inner ℂ (U i x) (U j y) = 0)
    (hscale : c^2 * Fintype.card I = 1) : K →ₗᵢ[ℂ] H where
  toLinearMap := (average c (fun i => (U i).toContinuousLinearMap)).toLinearMap
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact congrArg Complex.re (average_inner c U horth hscale x x)
omit [CompleteSpace H] [CompleteSpace K] [DecidableEq I] in
@[simp] lemma averageIsometry_toCLM (c : ℝ) (U : I → K →ₗᵢ[ℂ] H) horth hscale :
    (averageIsometry c U horth hscale).toContinuousLinearMap =
      average c (fun i => (U i).toContinuousLinearMap) := rfl
omit [CompleteSpace H] [CompleteSpace K] [DecidableEq I] in
lemma norm_average_le (c : ℝ) (U : I → K →L[ℂ] H)
    (horth : ∀ i j, i ≠ j → ∀ x : K, inner ℂ (U i x) (U j x) = 0)
    (hscale : c^2 * Fintype.card I = 1) {d : ℝ} (hd : 0 ≤ d)
    (hU : ∀ i, ‖U i‖ ≤ d) : ‖average c U‖ ≤ d := by
  apply (average c U).opNorm_le_bound hd
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg x))).mp
  rw [average_apply, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, norm_sum_sq _ (fun i j hij => horth i j hij x)]
  calc
    c^2 * ∑ i, ‖U i x‖^2 ≤ c^2 * ∑ _i : I, (d*‖x‖)^2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
      apply Finset.sum_le_sum
      intro i _
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg x))).mpr
      exact ((U i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hU i) (norm_nonneg x))
    _ = (d*‖x‖)^2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, hscale, one_mul]
omit [CompleteSpace H] [CompleteSpace K] [DecidableEq I] in
lemma comp_sum' (U : I → K →L[ℂ] H) (G : H →L[ℂ] H) :
    G.comp (∑ i, U i) = ∑ i, G.comp (U i) := by
  ext x
  simp
omit [CompleteSpace H] [CompleteSpace K] [DecidableEq I] in
lemma sum_comp' (U : I → K →L[ℂ] H) (B : K →L[ℂ] K) :
    (∑ i, U i).comp B = ∑ i, (U i).comp B := by
  ext x
  simp
omit [CompleteSpace H] [CompleteSpace K] [DecidableEq I] in
lemma average_error (c : ℝ) (U : I → K →L[ℂ] H) (G : H →L[ℂ] H) (B : K →L[ℂ] K) :
    G.comp (average c U) - (average c U).comp B =
      average c (fun i => G.comp (U i) - (U i).comp B) := by
  simp only [average, comp_smul, smul_comp, comp_sum', sum_comp',
    Finset.sum_sub_distrib, smul_sub]
omit [DecidableEq I] in
lemma average_compression (c : ℝ) (U : I → K →L[ℂ] H) (T : H →L[ℂ] H) :
    ((average c U).adjoint.comp T).comp (average c U) =
      ((c : ℂ)^2) • ∑ i, ∑ j, ((U i).adjoint.comp T).comp (U j) := by
  unfold average
  rw [map_smulₛₗ, map_sum]
  have hc : starRingEnd ℂ (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  rw [hc]
  ext x
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    sum_apply, map_smul, map_sum]
  simp only [Finset.smul_sum, smul_smul, pow_two]
  rw [Finset.sum_comm]
omit [DecidableEq I] in
lemma average_compression_entries (c : ℝ) (U : I → K →ₗᵢ[ℂ] H)
    (horth : ∀ i j, i ≠ j → ∀ x y : K, inner ℂ (U i x) (U j y) = 0)
    (hscale : c^2 * Fintype.card I = 1)
    (T : H →L[ℂ] H) (S : K →L[ℂ] K) (u : ℂ) (a b : I → I → ℂ)
    (hentry : ∀ i j, ((U i).toContinuousLinearMap.adjoint.comp T).comp
      (U j).toContinuousLinearMap = u • (a i j • 1 + b i j • S)) :
    FreeCorner.compress (averageIsometry c U horth hscale) T =
      u • (((c : ℂ)^2 * ∑ i, ∑ j, a i j) • 1 +
          ((c : ℂ)^2 * ∑ i, ∑ j, b i j) • S) := by
  rw [FreeCorner.compress, averageIsometry_toCLM, average_compression]
  simp only [hentry, smul_add, smul_smul, Finset.sum_add_distrib,
    ← Finset.sum_smul, ← Finset.mul_sum]
  module
end Kadison.FiniteCompression
namespace Kadison.FiniteHankel
open scoped BigOperators InnerProductSpace
open ContinuousLinearMap FiniteCompression
variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
theorem norm_commutator_le_of_finite_entries
    (N : ℕ) (hN : 0 < N) (U : Fin N → K →ₗᵢ[ℂ] H)
    (horth : ∀ i j, i ≠ j → ∀ x y : K, inner ℂ (U i x) (U j y) = 0)
    (G L : H →L[ℂ] H) (B S : K →L[ℂ] K) (u c ε : ℝ)
    (hu : 0 < u) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hL : ‖L‖ ≤ 4*u)
    (hG : ‖G*L-L*G‖ ≤ ε*‖L‖)
    (hR : ∀ i, ‖G.comp (U i).toContinuousLinearMap -
      (U i).toContinuousLinearMap.comp B‖ ≤ 2*c*ε)
    (hR' : ∀ i, ‖G.adjoint.comp (U i).toContinuousLinearMap -
      (U i).toContinuousLinearMap.comp B.adjoint‖ ≤ 2*c*ε)
    (hRorth : ∀ i j, i ≠ j → ∀ x : K,
      inner ℂ (G (U i x) - U i (B x)) (G (U j x) - U j (B x)) = 0)
    (hRorth' : ∀ i j, i ≠ j → ∀ x : K,
      inner ℂ (G.adjoint (U i x) - U i (B.adjoint x))
        (G.adjoint (U j x) - U j (B.adjoint x)) = 0)
    (a : Fin N → Fin N → ℂ)
    (hentry : ∀ i j, ((U i).toContinuousLinearMap.adjoint.comp L).comp
      (U j).toContinuousLinearMap = (u : ℂ) • (a i j • 1 +
        (Complex.ofReal (((2*N : ℝ) - i.val - j.val - 1)/(2*N : ℝ)^2)) • S)) :
    ‖B*S-S*B‖ ≤ 16*(1+4*c)*ε := by
  let v : ℝ := (Real.sqrt (N : ℝ))⁻¹
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hv2 : v^2 = (N : ℝ)⁻¹ := by
    dsimp [v]
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hscale : v^2 * Fintype.card (Fin N) = 1 := by
    rw [hv2, Fintype.card_fin, inv_mul_cancel₀ hn]
  let V := averageIsometry v U horth hscale
  have hRV : ‖G.comp V.toContinuousLinearMap - V.toContinuousLinearMap.comp B‖ ≤ 2*c*ε := by
    rw [averageIsometry_toCLM, average_error]
    exact norm_average_le v _ (fun i j hij x => hRorth i j hij x) hscale (by positivity) hR
  have hRV' : ‖G.adjoint.comp V.toContinuousLinearMap -
      V.toContinuousLinearMap.comp B.adjoint‖ ≤ 2*c*ε := by
    rw [averageIsometry_toCLM, average_error]
    exact norm_average_le v _ (fun i j hij x => hRorth' i j hij x) hscale (by positivity) hR'
  have hb : (v : ℂ)^2 * ∑ i : Fin N, ∑ j : Fin N,
      (Complex.ofReal (((2*N : ℝ) - i.val - j.val - 1)/(2*N : ℝ)^2)) = 1/4 := by
    have h : v^2 * ∑ i : Fin N, ∑ j : Fin N,
        (((2*N : ℝ) - i.val - j.val - 1)/(2*N : ℝ)^2) = 1/4 := by
      rw [hv2]
      exact FejerTest.hankel_average N hN
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      congrArg Complex.ofReal h
  have hcomp : FreeCorner.compress V L = (u : ℂ) •
      (((v : ℂ)^2 * ∑ i, ∑ j, a i j) • 1 + (1/4 : ℂ) • S) := by
    have h := average_compression_entries v U horth hscale L S (u : ℂ) a
      (fun i j => (Complex.ofReal (((2*N : ℝ) - i.val - j.val - 1)/(2*N : ℝ)^2))) hentry
    rw [hb] at h
    exact h
  have heq : B * FreeCorner.compress V L - FreeCorner.compress V L * B =
      ((u/4 : ℝ) : ℂ) • (B*S-S*B) := by
    rw [hcomp]
    simp only [smul_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      one_mul, smul_sub, smul_smul, Complex.ofReal_div, Complex.ofReal_ofNat]
    module
  have hbound := FreeCorner.compressed_commutator_bound V G L B hG hRV hRV'
  rw [heq, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos hu (by norm_num))] at hbound
  have hbound' : (u/4)*‖B*S-S*B‖ ≤ (1+4*c)*ε*(4*u) :=
    hbound.trans (mul_le_mul_of_nonneg_left hL (by positivity))
  apply (mul_le_mul_iff_right₀ (div_pos hu (by norm_num : (0 : ℝ) < 4))).mp
  calc
    _ ≤ (1+4*c)*ε*(4*u) := hbound'
    _ = (u/4)*(16*(1+4*c)*ε) := by ring
end Kadison.FiniteHankel
end
end
end
end OAI
-- GNSVectorEmbedding
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder
open UniformSpace ContinuousLinearMap
namespace Kadison.VectorGNS
variable {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (τ : A →ₚ[ℂ] ℂ) (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
  (hτ : ∀ a,τ a=inner ℂ ξ (φ a ξ))
def preMap : τ.PreGNS →ₗ[ℂ] H where
  toFun x := φ (τ.ofPreGNS x) ξ
  map_add' x y := by simp only [map_add,add_apply]
  map_smul' c x := by simp only [map_smul,smul_apply,RingHom.id_apply]
include hτ in
lemma inner_preMap (x y : τ.PreGNS) :
    inner ℂ (preMap τ φ ξ x) (preMap τ φ ξ y)=inner ℂ x y := by
  rw [PositiveLinearMap.preGNS_inner_def,hτ,map_mul,map_star]
  change inner ℂ (φ (τ.ofPreGNS x) ξ) (φ (τ.ofPreGNS y) ξ)=
    inner ℂ ξ ((φ (τ.ofPreGNS x)).adjoint (φ (τ.ofPreGNS y) ξ))
  exact (adjoint_inner_right _ _ _).symm
def preIsometry : τ.PreGNS →ₗᵢ[ℂ] H :=
  (preMap τ φ ξ).isometryOfInner (inner_preMap τ φ ξ hτ)
def embedding : τ.GNS →ₗᵢ[ℂ] H where
  toLinearMap := ((preIsometry τ φ ξ hτ).toContinuousLinearMap.extend
    (Completion.toComplL : τ.PreGNS →L[ℂ] τ.GNS)).toLinearMap
  norm_map' x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x =>
      change ‖((preIsometry τ φ ξ hτ).toContinuousLinearMap.extend
        (Completion.toComplL : τ.PreGNS →L[ℂ] τ.GNS))
        ((Completion.toComplL : τ.PreGNS →L[ℂ] τ.GNS) x)‖=‖(x:τ.GNS)‖
      rw [extend_eq _ Completion.denseRange_coe (Completion.isUniformInducing_coe _),
        LinearIsometry.coe_toContinuousLinearMap,LinearIsometry.norm_map,Completion.norm_coe]
@[simp] lemma embedding_coe (a : A) :
    embedding τ φ ξ hτ (TracialGNS.algebraVector τ a)=φ a ξ := by
  change ((preIsometry τ φ ξ hτ).toContinuousLinearMap.extend
    (Completion.toComplL : τ.PreGNS →L[ℂ] τ.GNS))
    ((Completion.toComplL : τ.PreGNS →L[ℂ] τ.GNS) (τ.toPreGNS a))=_
  rw [extend_eq _ Completion.denseRange_coe (Completion.isUniformInducing_coe _)]
  rfl
lemma embedding_vacuum : embedding τ φ ξ hτ (TracialGNS.vacuum τ)=ξ := by
  change embedding τ φ ξ hτ (TracialGNS.algebraVector τ 1)=ξ
  rw [embedding_coe,map_one,one_apply_eq_self]
lemma intertwines (a : A) :
    (embedding τ φ ξ hτ).toContinuousLinearMap.comp (τ.gnsStarAlgHom a)=
      (φ a).comp (embedding τ φ ξ hτ).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  refine (TracialGNS.algebraVector_dense τ).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro b
  have hl : τ.gnsStarAlgHom a (TracialGNS.algebraVector τ b)=
      TracialGNS.algebraVector τ (a*b) := TracialGNS.left_coe τ a b
  simp only [comp_apply,LinearIsometry.coe_toContinuousLinearMap,hl,embedding_coe,
    map_mul,mul_apply_eq_comp]
lemma adjoint_intertwines (a : A) :
    (τ.gnsStarAlgHom a).comp (embedding τ φ ξ hτ).toContinuousLinearMap.adjoint=
      (embedding τ φ ξ hτ).toContinuousLinearMap.adjoint.comp (φ a) := by
  have he := congrArg (fun T : τ.GNS →L[ℂ] H => T.adjoint) (intertwines τ φ ξ hτ (star a))
  simpa only [adjoint_comp,map_star,star_eq_adjoint,adjoint_adjoint] using he
def compression (T : H →L[ℂ] H) : τ.GNS →L[ℂ] τ.GNS :=
  FreeCorner.compress (embedding τ φ ξ hτ) T
lemma compression_commutator (T : H →L[ℂ] H) (a : A) :
    compression τ φ ξ hτ T*τ.gnsStarAlgHom a-τ.gnsStarAlgHom a*compression τ φ ξ hτ T=
      compression τ φ ξ hτ (T*φ a-φ a*T) := by
  simp only [compression,FreeCorner.compress,mul_def,comp_sub,sub_comp]
  congr 1
  · simp only [comp_assoc]
    rw [intertwines τ φ ξ hτ a]
  · simp only [←comp_assoc]
    rw [adjoint_intertwines τ φ ξ hτ a]
lemma norm_commutator_compression_le (T : H →L[ℂ] H) (a : A) :
    ‖compression τ φ ξ hτ T*τ.gnsStarAlgHom a-τ.gnsStarAlgHom a*compression τ φ ξ hτ T‖≤
      ‖T*φ a-φ a*T‖ := by
  rw [compression_commutator]
  exact FreeCorner.norm_compress_le _ _
lemma compression_on_preserved (T : H →L[ℂ] H) (x y : τ.GNS)
    (hxy : T (embedding τ φ ξ hτ x)=embedding τ φ ξ hτ y) :
    compression τ φ ξ hτ T x=y := by
  change (embedding τ φ ξ hτ).toContinuousLinearMap.adjoint
    (T (embedding τ φ ξ hτ x))=y
  rw [hxy]
  have he := congrArg (fun B : τ.GNS →L[ℂ] τ.GNS => B y)
    (LinearIsometry.adjoint_comp_self (embedding τ φ ξ hτ))
  exact he
end Kadison.VectorGNS
end
end
end
end OAI
-- IsometryCompression
namespace OAI
noncomputable section
section
noncomputable section
open ContinuousLinearMap
namespace Kadison.FreeCorner
variable {H K L : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
lemma isometry_adjoint_apply (F : K →ₗᵢ[ℂ] H) (x : K) :
    F.toContinuousLinearMap.adjoint (F x)=x :=
  congrArg (fun T : K →L[ℂ] K => T x) F.adjoint_comp_self
omit [CompleteSpace L] in
lemma isometry_project_range (E : L →ₗᵢ[ℂ] H) (F : K →ₗᵢ[ℂ] H)
    (hEF : Set.range E⊆Set.range F) (x : L) :
    F (F.toContinuousLinearMap.adjoint (E x))=E x := by
  obtain ⟨y,hy⟩ := hEF (Set.mem_range_self x)
  rw [←hy,isometry_adjoint_apply]
def factorIsometry (E : L →ₗᵢ[ℂ] H) (F : K →ₗᵢ[ℂ] H)
    (hEF : Set.range E⊆Set.range F) : L →ₗᵢ[ℂ] K where
  toLinearMap := (F.toContinuousLinearMap.adjoint.comp E.toContinuousLinearMap).toLinearMap
  norm_map' x := by
    change ‖F.toContinuousLinearMap.adjoint (E x)‖=‖x‖
    rw [←F.norm_map,isometry_project_range E F hEF,E.norm_map]
omit [CompleteSpace L] in
lemma factorIsometry_comp (E : L →ₗᵢ[ℂ] H) (F : K →ₗᵢ[ℂ] H)
    (hEF : Set.range E⊆Set.range F) :
    F.toContinuousLinearMap.comp (factorIsometry E F hEF).toContinuousLinearMap=
      E.toContinuousLinearMap := by
  ext x
  exact isometry_project_range E F hEF x
lemma compress_factorIsometry (E : L →ₗᵢ[ℂ] H) (F : K →ₗᵢ[ℂ] H)
    (hEF : Set.range E⊆Set.range F) (T : H →L[ℂ] H) :
    compress E T=compress (factorIsometry E F hEF) (compress F T) := by
  have he := factorIsometry_comp E F hEF
  conv_lhs => rw [compress,←he,adjoint_comp]
  simp only [compress,comp_assoc]
lemma norm_compress_le_of_range_subset (E : L →ₗᵢ[ℂ] H) (F : K →ₗᵢ[ℂ] H)
    (hEF : Set.range E⊆Set.range F) (T : H →L[ℂ] H) :
    ‖compress E T‖≤‖compress F T‖ := by
  rw [compress_factorIsometry E F hEF T]
  exact norm_compress_le _ _
end Kadison.FreeCorner
end
end
end
end OAI
-- MainMatrix
namespace OAI
noncomputable section
section
noncomputable section
universe u
open scoped InnerProductSpace BigOperators ComplexOrder
namespace Kadison
variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
lemma commutator_ball_bdd (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) :
    BddAbove {r : ℝ | ∃ a : K →L[ℂ] K, a∈P ∧ ‖a‖ ≤ 1 ∧ r=‖Y*a-a*Y‖} := by
  refine ⟨2*‖Y‖,?_⟩
  rintro r ⟨a,_,ha,rfl⟩
  calc
    ‖Y*a-a*Y‖ ≤ ‖Y*a‖+‖a*Y‖ := norm_sub_le _ _
    _ ≤ ‖Y‖*‖a‖+‖a‖*‖Y‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ 2*‖Y‖ := by nlinarith [norm_nonneg Y]
lemma commutatorSeminorm_nonneg (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) :
    0 ≤ commutatorSeminorm P Y :=
  le_csSup (commutator_ball_bdd P Y) ⟨0,zero_mem P,by simp,by simp⟩
lemma commutator_bound_unitball (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K)
    {a : K →L[ℂ] K} (ha : a∈P) (hn : ‖a‖ ≤ 1) :
    ‖Y*a-a*Y‖ ≤ commutatorSeminorm P Y :=
  le_csSup (commutator_ball_bdd P Y) ⟨a,ha,hn,rfl⟩
lemma commutator_bound (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K)
    {a : K →L[ℂ] K} (ha : a∈P) :
    ‖Y*a-a*Y‖ ≤ commutatorSeminorm P Y*‖a‖ := by
  by_cases hz : a=0
  · simp [hz]
  have hpos := norm_pos_iff.mpr hz
  have hn : ‖((‖a‖⁻¹:ℝ):ℂ) • a‖ ≤ 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne']
  have hb := commutator_bound_unitball P Y (P.toStarSubalgebra.smul_mem ha (((‖a‖⁻¹:ℝ):ℂ))) hn
  have he : Y*(((‖a‖⁻¹:ℝ):ℂ) • a)-(((‖a‖⁻¹:ℝ):ℂ) • a)*Y=((‖a‖⁻¹:ℝ):ℂ) • (Y*a-a*Y) := by
    simp only [mul_smul_comm,smul_mul_assoc,smul_sub]
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos)] at hb
  have hh := mul_le_mul_of_nonneg_left hb hpos.le
  rw [←mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul] at hh
  simpa only [mul_comm ‖a‖] using hh
def innerDerivation (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) :
    P →L[ℂ] (K →L[ℂ] K) :=
  ({ toFun := fun a => Y*(a:K →L[ℂ] K)-(a:K →L[ℂ] K)*Y
     map_add' := by
       intro a b
       change Y*((a:K →L[ℂ] K)+b)-((a:K →L[ℂ] K)+b)*Y=
         (Y*a-(a:K →L[ℂ] K)*Y)+(Y*b-(b:K →L[ℂ] K)*Y)
       noncomm_ring
     map_smul' := by
       intro c a
       change Y*(c • (a:K →L[ℂ] K))-(c • (a:K →L[ℂ] K))*Y=c • (Y*a-(a:K →L[ℂ] K)*Y)
       simp only [mul_smul_comm,smul_mul_assoc,smul_sub] } :
    P →ₗ[ℂ] (K →L[ℂ] K)).mkContinuous (commutatorSeminorm P Y)
      (fun a => commutator_bound P Y a.property)
@[simp] lemma innerDerivation_apply (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) (a : P) :
    innerDerivation P Y a=Y*(a:K →L[ℂ] K)-(a:K →L[ℂ] K)*Y := rfl
lemma innerDerivation_norm_le (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) :
    ‖innerDerivation P Y‖ ≤ commutatorSeminorm P Y :=
  ContinuousLinearMap.opNorm_le_bound _ (commutatorSeminorm_nonneg P Y)
    (fun a => commutator_bound P Y a.property)
lemma innerDerivation_mul (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) (a b : P) :
    innerDerivation P Y (a*b)=(innerDerivation P Y a).comp (b:K →L[ℂ] K)+
      (a:K →L[ℂ] K).comp (innerDerivation P Y b) := by
  change Y*((a:K →L[ℂ] K)*b)-(a:K →L[ℂ] K)*b*Y=
    (Y*a-(a:K →L[ℂ] K)*Y)*b+(a:K →L[ℂ] K)*(Y*b-(b:K →L[ℂ] K)*Y)
  noncomm_ring
omit [CompleteSpace K] in
@[simp] lemma diagonalAmplification_apply (h : ℕ) (Y : K →L[ℂ] K)
    (x : PiLp 2 (fun _ : Fin h => K)) (i : Fin h) : diagonalAmplification h Y x i=Y (x i) := by
  simp [diagonalAmplification]
omit [CompleteSpace K] in
@[simp] lemma matrixOperator_apply (h : ℕ) (X : Matrix (Fin h) (Fin h) (K →L[ℂ] K))
    (x : PiLp 2 (fun _ : Fin h => K)) (i : Fin h) : matrixOperator h X x i=∑ j,X i j (x j) := by
  simp [matrixOperator]
lemma diagonalAmplification_adjoint (h : ℕ) (Y : K →L[ℂ] K) :
    (diagonalAmplification h Y).adjoint=diagonalAmplification h Y.adjoint := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp only [PiLp.inner_apply,diagonalAmplification_apply,ContinuousLinearMap.adjoint_inner_left]
end Kadison
end
end
end
end OAI
-- ReducingCompression
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap
namespace Kadison.ReducingRepresentation
variable {A H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (K : Submodule ℂ H) [CompleteSpace K]
  (hinv : ∀ (a : A) (x : H), x∈K → σ a x∈K)
lemma inclusion_intertwines (a : A) : (σ a).comp K.subtypeL=
    K.subtypeL.comp (restrict σ K hinv a) := rfl
lemma projection_intertwines (a : A) : K.orthogonalProjectionOnto.comp (σ a)=
    (restrict σ K hinv a).comp K.orthogonalProjectionOnto := by
  have h := congrArg (fun T : K →L[ℂ] H => T.adjoint) (inclusion_intertwines σ K hinv (star a))
  simpa only [adjoint_comp,Submodule.adjoint_subtypeL,map_star,star_eq_adjoint,adjoint_adjoint] using h
def compression (S : H →L[ℂ] H) : K →L[ℂ] K :=
  K.orthogonalProjectionOnto.comp (S.comp K.subtypeL)
lemma compression_eq (S : H →L[ℂ] H) : compression K S=FreeCorner.compress K.subtypeₗᵢ S := by
  change K.orthogonalProjectionOnto.comp (S.comp K.subtypeL)=
    (K.subtypeL.adjoint.comp S).comp K.subtypeL
  rw [Submodule.adjoint_subtypeL]
  rfl
lemma norm_compression_le (S : H →L[ℂ] H) : ‖compression K S‖≤‖S‖ := by
  rw [compression_eq]
  exact FreeCorner.norm_compress_le _ S
lemma compression_left (S : H →L[ℂ] H) (a : A) :
    compression K (σ a*S)=restrict σ K hinv a*compression K S := by
  simp only [compression,mul_def,←comp_assoc]
  rw [projection_intertwines σ K hinv]
lemma compression_right (S : H →L[ℂ] H) (a : A) :
    compression K (S*σ a)=compression K S*restrict σ K hinv a := by
  simp only [compression,mul_def,comp_assoc]
  rw [inclusion_intertwines σ K hinv]
omit [CompleteSpace H] in
lemma compression_sub (S T : H →L[ℂ] H) : compression K (S-T)=compression K S-compression K T := by
  simp only [compression,comp_sub,sub_comp]
lemma compression_commutator (S : H →L[ℂ] H) (a : A) :
    compression K (S*σ a-σ a*S)=
      compression K S*restrict σ K hinv a-restrict σ K hinv a*compression K S := by
  rw [compression_sub,compression_left σ K hinv,compression_right σ K hinv]
lemma norm_commutator_compression_le (S : H →L[ℂ] H) (a : A) :
    ‖compression K S*restrict σ K hinv a-restrict σ K hinv a*compression K S‖≤‖S*σ a-σ a*S‖ := by
  rw [←compression_commutator σ K hinv]
  exact norm_compression_le K _
end Kadison.ReducingRepresentation
end
end
end
end OAI
-- SpectralCutoff
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder Topology
namespace Kadison.Polar
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma partialIsometry_of_nonneg {T : H →L[ℂ] H} (hT : 0≤T) :
    partialIsometry T=rightSupport T := by
  have h : ∀ x : initial T, initialMap T x=(x : H) := by
    intro x
    refine (absToInitial_dense T).induction_on x
      (isClosed_eq (initialMap T).continuous continuous_subtype_val) ?_
    intro y
    rw [initialMap_abs]
    change T y=CFC.abs T y
    rw [CFC.abs_of_nonneg T hT]
  ext x
  exact h ((initial T).orthogonalProjectionOnto x)
lemma mul_rightSupport_eq_zero_of_nonneg {T B : H →L[ℂ] H} (hT : 0≤T)
    (hBT : B*T=0) : B*rightSupport T=0 := by
  have h : ∀ x : initial T, B x=0 := by
    intro x
    refine (absToInitial_dense T).induction_on x
      (isClosed_eq (B.continuous.comp continuous_subtype_val) continuous_const) ?_
    intro y
    change B (CFC.abs T y)=0
    rw [CFC.abs_of_nonneg T hT]
    exact congrArg (fun R : H →L[ℂ] H => R y) hBT
  ext x
  exact h ((initial T).orthogonalProjectionOnto x)
lemma rightSupport_mul_eq_zero_of_nonneg {T B : H →L[ℂ] H} (hT : 0≤T)
    (hTB : T*B=0) : rightSupport T*B=0 := by
  have hs : star B*T=0 := by
    simpa only [star_mul,(IsSelfAdjoint.of_nonneg hT).star_eq,star_zero] using congrArg star hTB
  simpa only [star_mul,star_star,(isProjection_rightSupport T).isSelfAdjoint.star_eq,star_zero] using
    congrArg star (mul_rightSupport_eq_zero_of_nonneg hT hs)
lemma posPart_mem (M : VonNeumannAlgebra H) {T : H →L[ℂ] H} (hT : T∈M) : T⁺∈M := by
  change T⁺∈M.carrier
  rw [←M.centralizer_centralizer']
  intro B hB
  exact ((show Commute T B from hB T hT).cfcₙ_real (·⁺)).eq.symm
def halfCut (T : H →L[ℂ] H) : H →L[ℂ] H :=
  rightSupport (T+T-(1 : H →L[ℂ] H))⁺
lemma isProjection_halfCut (T : H →L[ℂ] H) : IsStarProjection (halfCut T) :=
  isProjection_rightSupport _
lemma halfCut_mem (M : VonNeumannAlgebra H) {T : H →L[ℂ] H} (hT : T∈M) : halfCut T∈M := by
  apply rightSupport_mem M
  apply posPart_mem M
  exact M.toStarSubalgebra.sub_mem (M.add_mem hT hT) M.one_mem
lemma halfCut_mul_shift {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    halfCut T*(T+T-(1 : H →L[ℂ] H))=(T+T-(1 : H →L[ℂ] H))⁺ := by
  let b := T+T-(1 : H →L[ℂ] H)
  have hb : IsSelfAdjoint b := (hT.add hT).sub (IsSelfAdjoint.one _)
  change rightSupport b⁺*b=b⁺
  have hp : rightSupport b⁺*b⁺=b⁺ := by
    simpa only [CFC.abs_of_nonneg _ (CFC.posPart_nonneg b)] using initial_mul_abs b⁺
  have hn : rightSupport b⁺*b⁻=0 :=
    rightSupport_mul_eq_zero_of_nonneg (CFC.posPart_nonneg b) (CFC.posPart_mul_negPart b)
  nth_rw 2 [←CFC.posPart_sub_negPart b hb]
  rw [mul_sub,hp,hn,sub_zero]
lemma halfCut_commute {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) : Commute (halfCut T) T := by
  let b := T+T-(1 : H →L[ℂ] H)
  have hb : Commute b T := ((Commute.refl T).add_left (Commute.refl T)).sub_left (Commute.one_left T)
  have hbp : Commute b⁺ T := hb.cfcₙ_real (·⁺)
  have hs : Commute b⁺ (star T) := by rwa [hT.star_eq]
  change Commute (rightSupport b⁺) T
  simpa only [partialIsometry_of_nonneg (CFC.posPart_nonneg b)] using partialIsometry_commutes b⁺ T hbp hs
lemma halfCut_rounding {T : H →L[ℂ] H} (hT : 0≤T) (hT1 : T≤1) :
    star (halfCut T-T)*(halfCut T-T)≤T-T*T := by
  let b := T+T-(1 : H →L[ℂ] H)
  let q := halfCut T
  have hb : IsSelfAdjoint b := ((IsSelfAdjoint.of_nonneg hT).add (IsSelfAdjoint.of_nonneg hT)).sub (IsSelfAdjoint.one _)
  have hc : Commute b T := ((Commute.refl T).add_left (Commute.refl T)).sub_left (Commute.one_left T)
  have hp : Commute b⁺ T := hc.cfcₙ_real (·⁺)
  have hn : Commute b⁻ T := hc.cfcₙ_real (·⁻)
  have hpos : 0≤(1-T)*b⁺+T*b⁻ := add_nonneg
    (Commute.mul_nonneg (sub_nonneg.mpr hT1) (CFC.posPart_nonneg b)
      ((Commute.one_left b⁺).sub_left hp.symm))
    (Commute.mul_nonneg hT (CFC.negPart_nonneg b) hn.symm)
  have hqb : q*b=b⁺ := halfCut_mul_shift (IsSelfAdjoint.of_nonneg hT)
  have hq : q*q=q := (isProjection_halfCut T).isIdempotentElem.eq
  have hcq : q*T=T*q := (halfCut_commute (IsSelfAdjoint.of_nonneg hT)).eq
  have hnb : b⁻=q*b-b := by
    rw [hqb]
    calc
      b⁻=b⁺-(b⁺-b⁻) := by abel
      _=b⁺-b := by rw [CFC.posPart_sub_negPart b hb]
  have he : T-T*T-(q-T)*(q-T)=(1-T)*b⁺+T*b⁻ := by
    rw [hnb,←hqb]
    dsimp only [b]
    noncomm_ring [hq,hcq]
  rw [star_sub,(isProjection_halfCut T).isSelfAdjoint.star_eq,(IsSelfAdjoint.of_nonneg hT).star_eq]
  exact sub_nonneg.mp (he.symm ▸ hpos)
end Kadison.Polar
end
end
end
end OAI
-- Average
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace
open MeasureTheory Filter
namespace Kadison.WeakOperatorIntegral
variable {ι H : Type*} [MeasurableSpace ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (μ : Measure ι) [IsProbabilityMeasure μ] (T : ι → H →L[ℂ] H)
  (hI : ∀ x y, Integrable (fun i => inner ℂ (T i x) y) μ)
  (V : H →L[ℂ] H)
  (hV : ∀ x y, inner ℂ (V x) y = ∫ i, inner ℂ (T i x) y ∂μ)
omit [CompleteSpace H] in
include hV in
lemma norm_le_of_integral {C : ℝ} (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C) : ‖V‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound V hC
  intro x
  have hi : ‖inner ℂ (V x) (V x)‖ ≤ C*‖x‖*‖V x‖ := by
    rw [hV]
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun i => inner ℂ (T i x) (V x)) (C := C*‖x‖*‖V x‖)
      (Eventually.of_forall (fun i => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (((T i).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg x))) (norm_nonneg _))))
    simpa only [probReal_univ,mul_one] using h
  rw [← inner_self_re_eq_norm,inner_self_eq_norm_mul_norm] at hi
  by_cases hv : ‖V x‖=0
  · rw [hv]; positivity
  · have hp : 0 < ‖V x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    exact (mul_le_mul_iff_left₀ hp).mp (by simpa [mul_comm,mul_left_comm,mul_assoc] using hi)
omit [IsProbabilityMeasure μ] in
include hI hV in
lemma commutator_coeff (a : H →L[ℂ] H) (x y : H) :
    inner ℂ ((V*a-a*V) x) y = ∫ i, inner ℂ ((T i*a-a*T i) x) y ∂μ := by
  simp only [sub_apply,mul_apply_eq_comp,inner_sub_left]
  simp only [← ContinuousLinearMap.adjoint_inner_right a]
  rw [hV,hV,integral_sub (hI (a x) y) (hI x (a.adjoint y))]
include hI hV in
lemma commutator_norm (a : H →L[ℂ] H) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i, ‖T i*a-a*T i‖ ≤ C) : ‖V*a-a*V‖ ≤ C := by
  exact norm_le_of_integral μ (fun i => T i*a-a*T i) (V*a-a*V)
    (commutator_coeff μ T hI V hV a) hC hb
include hI hV in
lemma commutes (a : H →L[ℂ] H) (hb : ∀ i, T i*a=a*T i) : V*a=a*V := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact le_antisymm (commutator_norm μ T hI V hV a le_rfl (by intro i; rw [hb i,sub_self,norm_zero]))
    (norm_nonneg _)
omit [IsProbabilityMeasure μ] in
include hV in
lemma sandwich_coeff (a b : H →L[ℂ] H) (x y : H) :
    inner ℂ ((a*V*b) x) y = ∫ i, inner ℂ ((a*T i*b) x) y ∂μ := by
  simp only [mul_apply_eq_comp]
  simp only [← ContinuousLinearMap.adjoint_inner_right a]
  exact hV _ _
include hV in
lemma preserves_sandwich (a b Z : H →L[ℂ] H) (hZ : ∀ i, a*T i*b=Z) : a*V*b=Z := by
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [sandwich_coeff μ T V hV]
  simp_rw [hZ]
  simp only [integral_const,probReal_univ,one_smul]
end Kadison.WeakOperatorIntegral
namespace Kadison.WeakOperatorIntegral
open MeasureTheory Filter
variable {ι H : Type*} [MeasurableSpace ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (μ : Measure ι) [IsProbabilityMeasure μ] (T : ι → H →L[ℂ] H)
  (hI : ∀ x y, Integrable (fun i => inner ℂ (T i x) y) μ)
  (V : H →L[ℂ] H)
  (hV : ∀ x y, inner ℂ (V x) y = ∫ i, inner ℂ (T i x) y ∂μ)
omit [CompleteSpace H] in
include hI hV in
lemma difference_coeff (W : H →L[ℂ] H) (x y : H) :
    inner ℂ ((V-W) x) y = ∫ i, inner ℂ ((T i-W) x) y ∂μ := by
  simp only [sub_apply,inner_sub_left]
  rw [hV,integral_sub (hI x y) (integrable_const _)]
  simp only [integral_const,MeasureTheory.probReal_univ,one_smul]
omit [CompleteSpace H] in
include hI hV in
lemma difference_norm (W : H →L[ℂ] H) {C : ℝ} (hC : 0≤C)
    (hb : ∀ i, ‖T i-W‖≤C) : ‖V-W‖≤C :=
  norm_le_of_integral μ (fun i => T i-W) (V-W) (difference_coeff μ T hI V hV W) hC hb
omit [IsProbabilityMeasure μ] in
include hI hV in
lemma compressed_commutator_coeff (a b s : H →L[ℂ] H) (x y : H) :
    inner ℂ ((a*(V*s-s*V)*b) x) y = ∫ i, inner ℂ ((a*(T i*s-s*T i)*b) x) y ∂μ :=
  sandwich_coeff μ _ (V*s-s*V) (commutator_coeff μ T hI V hV s) a b x y
include hI hV in
lemma preserves_compressed_commutator (a b s W : H →L[ℂ] H)
    (hb : ∀ i, a*(T i*s-s*T i)*b=W) : a*(V*s-s*V)*b=W :=
  preserves_sandwich μ _ _ (commutator_coeff μ T hI V hV s) a b W hb
end Kadison.WeakOperatorIntegral
end
end
end
end OAI
-- StrongContinuity
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology
open Filter
namespace Kadison.StrongContinuity
variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (T : X → E →ₗᵢ[ℂ] E)
def vectors : Submodule ℂ E where
  carrier := {x | Continuous (fun g => T g x)}
  zero_mem' := by
    change Continuous (fun g => T g (0:E))
    simpa only [map_zero] using (continuous_const : Continuous (fun _ : X => (0:E)))
  add_mem' := by
    intro x y hx hy
    change Continuous (fun g => T g x) at hx
    change Continuous (fun g => T g y) at hy
    change Continuous (fun g => T g (x+y))
    simp only [map_add]
    exact hx.add hy
  smul_mem' := by
    intro a x hx
    change Continuous (fun g => T g x) at hx
    change Continuous (fun g => T g (a • x))
    simp only [map_smul]
    exact continuous_const.smul hx
lemma isClosed_vectors : IsClosed (vectors T : Set E) := by
  apply IsSeqClosed.isClosed
  intro u x hu hux
  have hl : TendstoUniformly (fun n g => T g (u n)) (fun g => T g x) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hux ε hε] with n hn
    intro g
    simpa only [LinearIsometry.dist_map,dist_comm] using hn
  exact hl.continuous (Eventually.of_forall hu).frequently
lemma of_denseRange {ι : Type*} (v : ι → E) (hd : DenseRange v)
    (hv : ∀ i, Continuous fun g => T g (v i)) (x : E) : Continuous fun g => T g x := by
  have hs : Set.range v ⊆ (vectors T : Set E) := by rintro _ ⟨i,rfl⟩; exact hv i
  have he : (Set.univ : Set E) ⊆ (vectors T : Set E) := by
    rw [← hd.closure_range]
    exact (isClosed_vectors T).closure_subset_iff.mpr hs
  exact he (Set.mem_univ x)
lemma of_total {S : Set E} (hS : (Submodule.span ℂ S).topologicalClosure=⊤)
    (hv : ∀ x ∈ S, Continuous fun g => T g x) (x : E) : Continuous fun g => T g x := by
  have hs : Submodule.span ℂ S ≤ vectors T := Submodule.span_le.mpr hv
  have ht : (Submodule.span ℂ S).topologicalClosure ≤ vectors T :=
    Submodule.topologicalClosure_minimal _ hs (isClosed_vectors T)
  rw [hS] at ht
  exact ht (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ E))
lemma joint (h : ∀ x, Continuous fun g => T g x) : Continuous (fun p : X × E => T p.1 p.2) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1
  · intro g
    exact (T g).isometry.lipschitz
  · exact h
end Kadison.StrongContinuity
end
end
end
end OAI
-- WeakOperatorIntegral
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace
open MeasureTheory Filter
namespace Kadison.WeakOperatorIntegral
variable {ι E F : Type*} [MeasurableSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
theorem exists_integral (μ : Measure ι) [IsProbabilityMeasure μ]
    (T : ι → E →L[ℂ] F) (hI : ∀ x y, Integrable (fun i => inner ℂ (T i x) y) μ)
    (C : ℝ) (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C) :
    ∃ V : E →L[ℂ] F, ‖V‖ ≤ C ∧ ∀ x y,
      inner ℂ (V x) y = ∫ i, inner ℂ (T i x) y ∂μ := by
  let L : E → F → ℂ := fun x y => ∫ i, inner ℂ (T i x) y ∂μ
  have hL : ∀ x y, ‖L x y‖ ≤ C*‖x‖*‖y‖ := by
    intro x y
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun i => inner ℂ (T i x) y)
      (C := C*‖x‖*‖y‖) (Eventually.of_forall (fun i =>
        (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (((T i).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg x))) (norm_nonneg y))))
    simpa only [probReal_univ,mul_one] using h
  have haddY : ∀ x y z, L x (y+z)=L x y+L x z := by
    intro x y z
    simp only [L,inner_add_right,integral_add (hI x y) (hI x z)]
  have hsmulY : ∀ x (a : ℂ) y, L x (a • y)=a * L x y := by
    intro x a y
    simp only [L,inner_smul_right,integral_const_mul]
  let q : E → StrongDual ℂ F := fun x =>
    ({ toFun := L x
       map_add' := haddY x
       map_smul' := fun a y => hsmulY x a y } : F →ₗ[ℂ] ℂ).mkContinuous
      (C*‖x‖) (hL x)
  have hq : ∀ x y, q x y=L x y := fun _ _ => rfl
  have haddX : ∀ x z y, L (x+z) y=L x y+L z y := by
    intro x z y
    simp only [L,map_add,inner_add_left,integral_add (hI x y) (hI z y)]
  have hsmulX : ∀ (a : ℂ) x y, L (a • x) y=star a * L x y := by
    intro a x y
    simp only [L,map_smul,inner_smul_left,RCLike.star_def,integral_const_mul]
  let V₀ : E →ₗ[ℂ] F :=
    { toFun := fun x => (InnerProductSpace.toDual ℂ F).symm (q x)
      map_add' := by
        intro x z
        apply ext_inner_right ℂ
        intro y
        simp only [inner_add_left,InnerProductSpace.toDual_symm_apply,hq,haddX]
      map_smul' := by
        intro a x
        apply ext_inner_right ℂ
        intro y
        simp only [inner_smul_left,InnerProductSpace.toDual_symm_apply,hq,hsmulX,
          RingHom.id_apply,RCLike.star_def] }
  have hV : ∀ x, ‖V₀ x‖ ≤ C*‖x‖ := by
    intro x
    change ‖(InnerProductSpace.toDual ℂ F).symm (q x)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hC (norm_nonneg x)) (hL x)
  refine ⟨V₀.mkContinuous C hV,LinearMap.mkContinuous_norm_le _ hC hV,?_⟩
  intro x y
  exact InnerProductSpace.toDual_symm_apply
omit [CompleteSpace F] in
theorem integral_unique (μ : Measure ι) (T : ι → E →L[ℂ] F)
    {V W : E →L[ℂ] F}
    (hV : ∀ x y, inner ℂ (V x) y = ∫ i, inner ℂ (T i x) y ∂μ)
    (hW : ∀ x y, inner ℂ (W x) y = ∫ i, inner ℂ (T i x) y ∂μ) : V = W := by
  ext x
  apply ext_inner_right ℂ
  intro y
  exact (hV x y).trans (hW x y).symm
end Kadison.WeakOperatorIntegral
end
end
end
end OAI
-- CompactAverage
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace
open MeasureTheory MeasureTheory.Measure
namespace Kadison.CompactAverage
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : G →* (H ≃ₗᵢ[ℂ] H)) (hU : ∀ x : H, Continuous fun g => U g x)
variable (Y : H →L[ℂ] H)
def conjugate (g : G) : H →L[ℂ] H := (U g).conjStarAlgEquiv Y
omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
include hU in
lemma conjugate_continuous (x : H) : Continuous fun g => conjugate U Y g x := by
  have hi : Continuous fun g => (U g).symm x := by
    simpa only [Function.comp_def, map_inv,LinearIsometryEquiv.coe_inv] using (hU x).comp continuous_inv
  have hj := StrongContinuity.joint (fun g => (U g).toLinearIsometry) hU
  exact hj.comp (continuous_id.prodMk (Y.continuous.comp hi))
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma conjugate_norm (g : G) : ‖conjugate U Y g‖ = ‖Y‖ := by
  exact StarAlgEquiv.norm_map (U g).conjStarAlgEquiv Y
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma conjugate_covariant (g k : G) :
    (U g : H →L[ℂ] H) * conjugate U Y k = conjugate U Y (g*k) * (U g : H →L[ℂ] H) := by
  ext x
  simp [conjugate,mul_apply_eq_comp,map_mul,LinearIsometryEquiv.mul_def]
include hU in
theorem exists_average (μ : Measure G) [IsProbabilityMeasure μ] [IsMulLeftInvariant μ] :
    ∃ V : H →L[ℂ] H, ‖V‖ ≤ ‖Y‖ ∧
      (∀ g, V * (U g : H →L[ℂ] H) = (U g : H →L[ℂ] H) * V) ∧
      (∀ x y, inner ℂ (V x) y = ∫ g, inner ℂ (conjugate U Y g x) y ∂μ) := by
  have hI : ∀ x y, Integrable (fun g => inner ℂ (conjugate U Y g x) y) μ := by
    intro x y
    exact ((conjugate_continuous U hU Y x).inner continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨V,hb,hV⟩ := WeakOperatorIntegral.exists_integral μ (conjugate U Y) hI ‖Y‖
    (norm_nonneg _) (fun g => (conjugate_norm U Y g).le)
  refine ⟨V,hb,?_,hV⟩
  intro g
  ext x
  apply ext_inner_right ℂ
  intro y
  simp only [mul_apply_eq_comp]
  rw [← ContinuousLinearMap.adjoint_inner_right (U g : H →L[ℂ] H),hV,hV]
  have hc : ∀ k, inner ℂ (conjugate U Y k x) ((U g : H →L[ℂ] H).adjoint y) =
      inner ℂ (conjugate U Y (g*k) ((U g) x)) y := by
    intro k
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun A : H →L[ℂ] H => inner ℂ (A x) y) (conjugate_covariant U Y g k)
  simp_rw [hc]
  exact (integral_mul_left_eq_self (fun k => inner ℂ (conjugate U Y k ((U g) x)) y) g).symm
end Kadison.CompactAverage
end
end
end
end OAI
-- CenteredSpace
namespace OAI
noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
open scoped InnerProductSpace
namespace Kadison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
abbrev centeredSpace (Ω : E) : Submodule ℂ E := (ℂ ∙ Ω)ᗮ
def center (Ω : E) : E →L[ℂ] centeredSpace Ω :=
  (centeredSpace Ω).orthogonalProjectionOnto
lemma norm_center_le (Ω x : E) : ‖center Ω x‖ ≤ ‖x‖ :=
  (centeredSpace Ω).norm_orthogonalProjectionOnto_apply_le x
lemma coe_center (Ω : E) (hΩ : ‖Ω‖ = 1) (x : E) :
    (center Ω x : E) = x - inner ℂ Ω x • Ω := by
  change (ℂ ∙ Ω)ᗮ.starProjection x = _
  rw [Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton ℂ hΩ]
lemma center_vacuum (Ω : E) : center Ω Ω = 0 := by
  apply Subtype.ext
  change (ℂ ∙ Ω)ᗮ.starProjection Ω = (0 : E)
  exact Submodule.starProjection_orthogonalComplement_singleton_eq_zero Ω
lemma center_centered (Ω : E) (x : centeredSpace Ω) : center Ω (x : E) = x :=
  (centeredSpace Ω).orthogonalProjectionOnto_mem_subspace_eq_self x
lemma denseRange_center {M : Type*} [TopologicalSpace M] (Ω : E) (v : M → E)
    (hv : DenseRange v) : DenseRange (fun a => center Ω (v a)) := by
  have hc : Function.Surjective (center Ω) := fun x => ⟨x, center_centered Ω x⟩
  exact hc.denseRange.comp hv (center Ω).continuous
lemma center_isometry (Ω : E) (hΩ : ‖Ω‖ = 1) (U : E →ₗᵢ[ℂ] E) (hU : U Ω = Ω)
    (x : E) : U (center Ω x : E) = (center Ω (U x) : E) := by
  rw [coe_center Ω hΩ, coe_center Ω hΩ, map_sub, map_smul, hU]
  congr 2
  have h := U.inner_map_map Ω x
  rw [hU] at h
  exact h.symm
def centeredIsometry (Ω : E) (U : E →ₗᵢ[ℂ] E) (hU : U Ω = Ω) :
    centeredSpace Ω →ₗᵢ[ℂ] centeredSpace Ω :=
  { U.toLinearMap.domRestrict (centeredSpace Ω) |>.codRestrict (centeredSpace Ω)
      (fun x => by
        change U (x : E) ∈ (ℂ ∙ Ω)ᗮ
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        have h := U.inner_map_map Ω (x : E)
        rw [hU] at h
        rw [h]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property) with
    norm_map' := fun x => U.norm_map x }
@[simp] lemma centeredIsometry_apply (Ω : E) (U : E →ₗᵢ[ℂ] E) (hU : U Ω = Ω)
    (x : centeredSpace Ω) : (centeredIsometry Ω U hU x : E) = U (x : E) := rfl
lemma centeredIsometry_center (Ω : E) (hΩ : ‖Ω‖ = 1)
    (U : E →ₗᵢ[ℂ] E) (hU : U Ω = Ω) (x : E) :
    centeredIsometry Ω U hU (center Ω x) = center Ω (U x) := by
  apply Subtype.ext
  exact center_isometry Ω hΩ U hU x
end Kadison
end
end OAI
-- MatrixTrace
namespace OAI
noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
open scoped InnerProductSpace
namespace Kadison.MatrixTrace
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (φ : Matrix I I ℂ →ₗ[ℂ] ℂ)
variable (htr : ∀ x y, φ (x * y) = φ (y * x)) (hunit : φ 1 = 1)
include htr
lemma off_diagonal (i j : I) (hij : i ≠ j) : φ (single i j 1) = 0 := by
  have h := htr (single i i 1) (single i j 1)
  have hz : (single i j (1 : ℂ)) * single i i 1 = 0 :=
    Matrix.single_mul_single_of_ne 1 i j i hij.symm 1
  simpa [hz] using h
lemma diagonal_eq (i j : I) : φ (single i i 1) = φ (single j j 1) := by
  simpa using htr (single i j 1) (single j i 1)
variable [Nonempty I]
include hunit
lemma diagonal (i : I) : φ (single i i 1) = (Fintype.card I : ℂ)⁻¹ := by
  have hcard : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : (Fintype.card I : ℂ) * φ (single i i 1) = 1 := by
    calc
      _ = ∑ j : I, φ (single j j 1) := by
        simp only [← diagonal_eq φ htr i, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
      _ = φ 1 := by rw [← map_sum, Matrix.sum_single_one]
      _ = 1 := hunit
  apply (mul_left_cancel₀ hcard)
  rw [h, mul_inv_cancel₀ hcard]
lemma unique (a : Matrix I I ℂ) : φ a = (Fintype.card I : ℂ)⁻¹ * a.trace := by
  have hsingle (i j : I) : φ (single i j (a i j)) =
      if i = j then (Fintype.card I : ℂ)⁻¹ * a i j else 0 := by
    have hs : single i j (a i j) = a i j • (single i j (1 : ℂ)) := by
      ext k l
      simp [Matrix.single]
    rw [hs, map_smul]
    by_cases hij : i = j
    · subst j
      rw [diagonal φ htr hunit, if_pos rfl]
      exact mul_comm _ _
    · rw [off_diagonal φ htr i j hij, if_neg hij, smul_zero]
  calc
    φ a = ∑ i : I, ∑ j : I, φ (single i j (a i j)) := by
      nth_rw 1 [Matrix.matrix_eq_sum_single a]
      simp only [map_sum]
    _ = (Fintype.card I : ℂ)⁻¹ * a.trace := by
      simp [hsingle, Matrix.trace, ← Finset.mul_sum]
end Kadison.MatrixTrace
end
end OAI
-- MatrixGNS
namespace OAI
noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
open scoped InnerProductSpace
namespace Kadison.TracialGNS
open Matrix
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A, τ (a * b) = τ (b * a)) (h1 : τ 1 = 1)
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable (φ : Matrix I I ℂ →⋆ₐ[ℂ] A)
noncomputable def stageVector : Matrix I I ℂ →ₗ[ℂ] τ.GNS :=
  (algebraVector τ).comp φ.toLinearMap
noncomputable def centeredStageVector : Matrix I I ℂ →ₗ[ℂ] centeredSpace (vacuum τ) :=
  (center (vacuum τ)).toLinearMap.comp (stageVector τ φ)
omit [StarOrderedRing A] in
include hτ h1 in
lemma stage_trace (a : Matrix I I ℂ) :
    τ (φ a) = (Fintype.card I : ℂ)⁻¹ * a.trace := by
  apply MatrixTrace.unique (τ.toLinearMap.comp φ.toLinearMap)
  · intro x y
    change τ (φ (x*y)) = τ (φ (y*x))
    simpa only [map_mul] using hτ (φ x) (φ y)
  · change τ (φ 1) = 1
    simpa using h1
include hτ h1 in
lemma stage_inner (a b : Matrix I I ℂ) :
    inner ℂ (stageVector τ φ a) (stageVector τ φ b) =
      (Fintype.card I : ℂ)⁻¹ * (star a * b).trace := by
  change inner ℂ (algebraVector τ (φ a)) (algebraVector τ (φ b)) = _
  rw [inner_algebraVector, ← map_star, ← map_mul, stage_trace τ hτ h1 φ]
omit [Nonempty I] in
lemma stage_vacuum : stageVector τ φ 1 = vacuum τ := by
  change algebraVector τ (φ 1) = vacuum τ
  rw [map_one]
  rfl
include hτ h1 in
lemma stage_centered (a : Matrix I I ℂ) :
    (centeredStageVector τ φ a : τ.GNS) =
      stageVector τ φ a - ((Fintype.card I : ℂ)⁻¹ * a.trace) • vacuum τ := by
  change (center (vacuum τ) (algebraVector τ (φ a)) : τ.GNS) = _
  rw [coe_center _ (vacuum_norm τ h1), inner_vacuum_algebraVector,
    stage_trace τ hτ h1 φ]
  rfl
def stageUnitary (u : unitary (Matrix I I ℂ)) : unitary A :=
  ⟨φ u, Unitary.map_mem φ u.property⟩
omit [Nonempty I] in
lemma stage_conjugation (u : unitary (Matrix I I ℂ)) (a : Matrix I I ℂ) :
    conjugation τ hτ (stageUnitary φ u) (stageVector τ φ a) =
      stageVector τ φ ((u : Matrix I I ℂ) * a * star (u : Matrix I I ℂ)) := by
  change conjugation τ hτ (stageUnitary φ u)
    (τ.toPreGNS (φ a) : τ.GNS) = (_ : τ.GNS)
  rw [conjugation_coe]
  change (τ.toPreGNS ((φ (u : Matrix I I ℂ)) * φ a * star (φ (u : Matrix I I ℂ))) : τ.GNS) =
    (τ.toPreGNS (φ ((u : Matrix I I ℂ) * a * star (u : Matrix I I ℂ))) : τ.GNS)
  simp only [map_mul, map_star]
omit [Nonempty I] in
include h1 in
lemma centered_stage_conjugation (u : unitary (Matrix I I ℂ)) (a : Matrix I I ℂ) :
    centeredIsometry (vacuum τ) (conjugation τ hτ (stageUnitary φ u))
      (conjugation_vacuum τ hτ _) (centeredStageVector τ φ a) =
      centeredStageVector τ φ ((u : Matrix I I ℂ) * a * star (u : Matrix I I ℂ)) := by
  change centeredIsometry _ _ _ (center _ (stageVector τ φ a)) = _
  rw [centeredIsometry_center _ (vacuum_norm τ h1), stage_conjugation]
  rfl
end Kadison.TracialGNS
end
end OAI
-- StageDensity
namespace OAI
noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
open scoped InnerProductSpace
open scoped TensorProduct
open scoped TensorProduct InnerProductSpace Topology
open UniformSpace Completion Filter
open scoped TensorProduct
open UniformSpace Completion
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Kadison.TracialGNS
open Matrix
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A, τ (a*b) = τ (b*a)) (h1 : τ 1 = 1)
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
omit [Nonempty I] in
lemma centeredStageVector_sub_trace (φ : Matrix I I ℂ →⋆ₐ[ℂ] A)
    (a : Matrix I I ℂ) :
    centeredStageVector τ φ (a - ((Fintype.card I : ℂ)⁻¹ * a.trace) • 1) =
      centeredStageVector τ φ a := by
  rw [map_sub, map_smul]
  have hz : centeredStageVector τ φ 1 = 0 := by
    change center (vacuum τ) (stageVector τ φ 1) = 0
    rw [stage_vacuum, center_vacuum]
  rw [hz, smul_zero, sub_zero]
lemma trace_sub_normalized_trace (a : Matrix I I ℂ) :
    (a - ((Fintype.card I : ℂ)⁻¹ * a.trace) • 1).trace = 0 := by
  have hn : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  field_simp
  simp
variable (I : ℕ → Type*) [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
  [∀ n, Nonempty (I n)]
variable (φ : ∀ n, Matrix (I n) (I n) ℂ →⋆ₐ[ℂ] A)
def stageSet (n : ℕ) : Set τ.GNS := Set.range (stageVector τ (φ n))
def centeredStageSet (n : ℕ) : Set (centeredSpace (vacuum τ)) :=
  {x | ∃ a : Matrix (I n) (I n) ℂ, a.trace = 0 ∧ centeredStageVector τ (φ n) a = x}
lemma centeredStageSet_eq (n : ℕ) :
    centeredStageSet τ I φ n = (center (vacuum τ)) '' stageSet τ I φ n := by
  ext x
  constructor
  · rintro ⟨a, _, rfl⟩
    exact ⟨stageVector τ (φ n) a, ⟨a, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a - ((Fintype.card (I n) : ℂ)⁻¹ * a.trace) • 1,
      trace_sub_normalized_trace a, centeredStageVector_sub_trace τ (φ n) a⟩
lemma dense_centeredStageSet (hd : Dense (⋃ n, stageSet τ I φ n)) :
    Dense (⋃ n, centeredStageSet τ I φ n) := by
  have hs : Function.Surjective (center (vacuum τ)) :=
    fun x => ⟨x, center_centered (vacuum τ) x⟩
  have hi : (⋃ n, centeredStageSet τ I φ n) =
      (center (vacuum τ)) '' (⋃ n, stageSet τ I φ n) := by
    simp only [centeredStageSet_eq, Set.image_iUnion]
  rw [hi]
  exact hs.denseRange.dense_image (center (vacuum τ)).continuous hd
variable (e : ∀ {n m : ℕ}, n ≤ m → Matrix (I n) (I n) ℂ →⋆ₐ[ℂ] Matrix (I m) (I m) ℂ)
variable (he : ∀ n m (h : n ≤ m) a, φ m (e h a) = φ n a)
omit [∀ n, Nonempty (I n)] in
include e he in
lemma stageSet_mono : Monotone (stageSet τ I φ) := by
  intro n m hnm x hx
  obtain ⟨a, rfl⟩ := hx
  refine ⟨e hnm a, ?_⟩
  change algebraVector τ (φ m (e hnm a)) = algebraVector τ (φ n a)
  rw [he]
include e he in
lemma centeredStageSet_mono : Monotone (centeredStageSet τ I φ) := by
  intro n m hnm
  rw [centeredStageSet_eq, centeredStageSet_eq]
  exact Set.image_mono (stageSet_mono τ I φ e he hnm)
end Kadison.TracialGNS
end
end OAI
-- StageGeneration
namespace OAI
noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
open scoped InnerProductSpace
open scoped TensorProduct
open scoped TensorProduct InnerProductSpace Topology
open UniformSpace Completion Filter
open scoped TensorProduct
open UniformSpace Completion
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Kadison.TracialGNS
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ)
variable (I : ℕ → Type*) [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
variable (φ : ∀ n, Matrix (I n) (I n) ℂ →⋆ₐ[ℂ] A)
def operatorStage (n : ℕ) : StarSubalgebra ℂ (τ.GNS →L[ℂ] τ.GNS) :=
  (τ.gnsStarAlgHom.comp (φ n)).range
def stageAlgebra : StarSubalgebra ℂ (τ.GNS →L[ℂ] τ.GNS) :=
  ⨆ n, operatorStage τ I φ n
variable (e : ∀ {n m : ℕ}, n ≤ m → Matrix (I n) (I n) ℂ →⋆ₐ[ℂ] Matrix (I m) (I m) ℂ)
variable (he : ∀ n m (h : n ≤ m) a, φ m (e h a) = φ n a)
include e he in
lemma operatorStage_mono : Monotone (operatorStage τ I φ) := by
  intro n m hnm x hx
  obtain ⟨a, rfl⟩ := hx
  refine ⟨e hnm a, ?_⟩
  change τ.gnsStarAlgHom (φ m (e hnm a)) = τ.gnsStarAlgHom (φ n a)
  rw [he]
include e he in
lemma orbit_stageAlgebra :
    (orbitSubmodule (stageAlgebra τ I φ) (vacuum τ) : Set τ.GNS) =
      ⋃ n, stageSet τ I φ n := by
  have hS : (stageAlgebra τ I φ : Set (τ.GNS →L[ℂ] τ.GNS)) =
      ⋃ n, (operatorStage τ I φ n : Set (τ.GNS →L[ℂ] τ.GNS)) :=
    StarSubalgebra.coe_iSup_of_directed (operatorStage_mono τ I φ e he).directed_le
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    change a ∈ (stageAlgebra τ I φ : Set (τ.GNS →L[ℂ] τ.GNS)) at ha
    rw [hS] at ha
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
    obtain ⟨b, rfl⟩ := hn
    refine Set.mem_iUnion.mpr ⟨n, b, ?_⟩
    exact (left_vacuum τ (φ n b)).symm
  · intro hx
    obtain ⟨n, b, rfl⟩ := Set.mem_iUnion.mp hx
    refine ⟨τ.gnsStarAlgHom (φ n b), ?_, left_vacuum τ (φ n b)⟩
    change τ.gnsStarAlgHom (φ n b) ∈ (stageAlgebra τ I φ : Set (τ.GNS →L[ℂ] τ.GNS))
    rw [hS]
    exact Set.mem_iUnion.mpr ⟨n, b, rfl⟩
include e he in
theorem dense_stages_of_bicommutant_generation
    (hgen : ∀ a : A, τ.gnsStarAlgHom a ∈
      Set.centralizer (Set.centralizer
        (stageAlgebra τ I φ : Set (τ.GNS →L[ℂ] τ.GNS)))) :
    Dense (⋃ n, stageSet τ I φ n) := by
  have hbase (a : A) : algebraVector τ a ∈ closure (⋃ n, stageSet τ I φ n) := by
    have h := bicommutant_mem_cyclicSubspace (stageAlgebra τ I φ) (hgen a) (vacuum τ)
    rw [left_vacuum] at h
    change algebraVector τ a ∈ closure (orbitSubmodule (stageAlgebra τ I φ) (vacuum τ) : Set τ.GNS) at h
    rwa [orbit_stageAlgebra τ I φ e he] at h
  intro x
  exact (algebraVector_dense τ).induction (fun _ ⟨a, ha⟩ => ha ▸ hbase a) isClosed_closure x
end Kadison.TracialGNS
end
end OAI
-- MatrixAlgebraDensity
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace
namespace Kadison.OperatorAmplification
open CyclicColumns CyclicSpatial
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type*) [Fintype ι]
local instance matrixAlgebraDensityDecidableEq : DecidableEq ι := Classical.decEq ι
variable (S : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (S : Set (H →L[ℂ] H))]
local instance : PartialOrder S := CStarAlgebra.spectralOrder S
local instance : StarOrderedRing S := CStarAlgebra.spectralOrderedRing S
def fullMatrixAlgebra : StarSubalgebra ℂ (SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) :=
  (matrixRepresentation (ι:=ι) S.subtype).range
lemma fullMatrixAlgebra_closed : IsClosed (fullMatrixAlgebra ι S :
    Set (SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)) := by
  exact (NonUnitalStarAlgHom.isometry (matrixRepresentation (ι:=ι) S.subtype)
    (matrixRepresentation_injective S.subtype Subtype.val_injective)).isClosedEmbedding.isClosed_range
lemma entry_represented (X : CStarMatrix ι ι S) (i j : ι) :
    entry ι (matrixRepresentation S.subtype X) i j=(X i j:H →L[ℂ] H) := by
  ext x
  simp [entry_apply,represented_matrix_apply,single_apply,apply_ite]
lemma mem_fullMatrixAlgebra_iff (T : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) :
    T∈fullMatrixAlgebra ι S ↔ ∀ i j, entry ι T i j∈S := by
  constructor
  · rintro ⟨X,rfl⟩ i j
    change entry ι (matrixRepresentation S.subtype X) i j ∈ S
    rw [entry_represented]
    exact (X i j).property
  · intro h
    let X : CStarMatrix ι ι S := CStarMatrix.ofMatrix (fun i j => ⟨entry ι T i j,h i j⟩)
    refine ⟨X,?_⟩
    change CyclicColumns.matrixAction (entry ι T)=T
    exact reconstruct ι T
lemma diagonal_mem_fullMatrixAlgebra {a : H →L[ℂ] H} (ha : a∈S) :
    diagonal (H:=H) ι a∈fullMatrixAlgebra ι S := by
  rw [mem_fullMatrixAlgebra_iff]
  intro i j
  have he : entry ι (diagonal (H:=H) ι a) i j=if i=j then a else 0 := by
    ext x
    by_cases hij : i=j <;> simp [entry_apply,diagonal_apply,single_apply,hij]
  rw [he]
  split_ifs <;> simp_all
lemma matrixUnit_mem_fullMatrixAlgebra (i j : ι) :
    matrixUnit (H:=H) ι i j∈fullMatrixAlgebra ι S := by
  rw [mem_fullMatrixAlgebra_iff]
  intro k l
  have he : entry ι (matrixUnit (H:=H) ι i j) k l=if k=i ∧ j=l then 1 else 0 := by
    ext x
    by_cases hki : k=i <;> by_cases hjl : j=l <;>
      simp [entry_apply,matrixUnit_apply,single_apply,hki,hjl]
  rw [he]
  split_ifs <;> simp
lemma bicommutant_fullMatrix_of_entries (i₀ : ι)
    (T : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)
    (hT : ∀ i j, entry ι T i j∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H)))) :
    T∈Set.centralizer (Set.centralizer (fullMatrixAlgebra ι S :
      Set (SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι))) := by
  intro R hR
  have hU : ∀ i j, matrixUnit ι i j*R=R*matrixUnit ι i j :=
    fun i j => hR _ (matrixUnit_mem_fullMatrixAlgebra ι S i j)
  have he := diagonal_of_matrixUnits ι i₀ R hU
  let a := entry ι R i₀ i₀
  have ha : a∈Set.centralizer (S : Set (H →L[ℂ] H)) := by
    intro b hb
    exact entry_commutes ι R b (hR _ (diagonal_mem_fullMatrixAlgebra ι S hb)) i₀ i₀
  rw [he]
  exact commutes_of_entries ι T a (fun i j => hT i j a ha)
end Kadison.OperatorAmplification
end
end
end
end OAI
-- KaplanskyFull
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace
namespace Kadison.Kaplansky
open OperatorAmplification
local instance : DecidableEq (Fin 2) := Classical.decEq (Fin 2)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def offDiagonal (a : H →L[ℂ] H) : SumSpace (H:=H) (Fin 2) →L[ℂ] SumSpace (H:=H) (Fin 2) :=
  matrixUnit (Fin 2) 0 1*diagonal (H:=H) (Fin 2) a+
    matrixUnit (Fin 2) 1 0*diagonal (H:=H) (Fin 2) (star a)
@[simp] lemma offDiagonal_zero (a : H →L[ℂ] H) (x : SumSpace (H:=H) (Fin 2)) :
    offDiagonal a x 0=a (x 1) := by
  simp [offDiagonal,mul_apply_eq_comp,matrixUnit_apply,single_apply]
@[simp] lemma offDiagonal_one (a : H →L[ℂ] H) (x : SumSpace (H:=H) (Fin 2)) :
    offDiagonal a x 1=star a (x 0) := by
  simp [offDiagonal,mul_apply_eq_comp,matrixUnit_apply,single_apply]
lemma offDiagonal_selfAdjoint (a : H →L[ℂ] H) : IsSelfAdjoint (offDiagonal a) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  simp only [ContinuousLinearMap.coe_coe,PiLp.inner_apply,Fin.sum_univ_two,
    offDiagonal_zero,offDiagonal_one,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right]
  exact add_comm _ _
lemma offDiagonal_norm_le {a : H →L[ℂ] H} (ha : ‖a‖≤1) : ‖offDiagonal a‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_two,offDiagonal_zero,offDiagonal_one]
  have h₀ := contraction_apply ha (x 1)
  have h₁ := contraction_apply (a:=star a) (by simpa only [norm_star] using ha) (x 0)
  nlinarith [norm_nonneg (a (x 1)),norm_nonneg (star a (x 0)),norm_nonneg (x 0),norm_nonneg (x 1)]
lemma entry_offDiagonal (a : H →L[ℂ] H) (i j : Fin 2) :
    entry (Fin 2) (offDiagonal a) i j=if i=0 ∧ j=1 then a else if i=1 ∧ j=0 then star a else 0 := by
  ext x
  fin_cases i <;> fin_cases j <;>
    simp [entry_apply,single_apply]
lemma star_bicommutant (S : StarSubalgebra ℂ (H →L[ℂ] H)) {a : H →L[ℂ] H}
    (ha : a∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H)))) :
    star a∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) := by
  let B := StarSubalgebra.centralizer ℂ ((StarSubalgebra.centralizer ℂ (S : Set (H →L[ℂ] H))) : Set (H →L[ℂ] H))
  have he : (B : Set (H →L[ℂ] H))=Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) := by
    simp only [B,StarSubalgebra.coe_centralizer_centralizer,StarMemClass.star_coe_eq,Set.union_self]
  have hm : a∈B := by
    change a∈(B : Set (H →L[ℂ] H))
    rw [he]
    exact ha
  rw [←he]
  exact B.star_mem' hm
lemma offDiagonal_bicommutant (S : StarSubalgebra ℂ (H →L[ℂ] H))
    [IsClosed (S : Set (H →L[ℂ] H))] {a : H →L[ℂ] H}
    (ha : a∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H)))) :
    offDiagonal a∈Set.centralizer (Set.centralizer (fullMatrixAlgebra (Fin 2) S :
      Set (SumSpace (H:=H) (Fin 2) →L[ℂ] SumSpace (H:=H) (Fin 2)))) := by
  apply bicommutant_fullMatrix_of_entries (Fin 2) S 0
  intro i j
  rw [entry_offDiagonal]
  split_ifs
  · exact ha
  · exact star_bicommutant S ha
  · intro T _
    simp
omit [CompleteSpace H] in
lemma single_norm (i : Fin 2) (x : H) : ‖single (Fin 2) i x‖=‖x‖ := by
  have he : single (Fin 2) i x=PiLp.single 2 i x := by
    ext j
    simp [single_apply,PiLp.single_apply]
  rw [he,PiLp.norm_single]
lemma entry_norm_le (T : SumSpace (H:=H) (Fin 2) →L[ℂ] SumSpace (H:=H) (Fin 2)) (i j : Fin 2) :
    ‖entry (Fin 2) T i j‖≤‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  calc
    _≤‖T (single (Fin 2) j x)‖ := PiLp.norm_apply_le _ _
    _≤‖T‖*‖single (Fin 2) j x‖ := T.le_opNorm _
    _=‖T‖*‖x‖ := by rw [single_norm]
variable (ι : Type*) [Fintype ι] [DecidableEq ι]
theorem contraction_finite_approx
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (hS : IsClosed (S : Set (H →L[ℂ] H)))
    {T : H →L[ℂ] H} (hT : T∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (hnT : ‖T‖≤1) (x : ι → H) (ε : ℝ) (hε : 0<ε) :
    ∃ a : H →L[ℂ] H, a∈S ∧ ‖a‖≤1 ∧ ∀ i, ‖a (x i)-T (x i)‖<ε := by
  let : IsClosed (S : Set (H →L[ℂ] H)) := hS
  obtain ⟨A,hA,_,hnA,he⟩ := selfAdjoint_contraction_finite_approx ι
    (fullMatrixAlgebra (Fin 2) S) (fullMatrixAlgebra_closed (Fin 2) S)
    (offDiagonal_bicommutant S hT) (offDiagonal_selfAdjoint T) (offDiagonal_norm_le hnT)
    (fun i => single (Fin 2) 1 (x i)) ε hε
  refine ⟨entry (Fin 2) A 0 1,(mem_fullMatrixAlgebra_iff (Fin 2) S A).mp hA 0 1,
    (entry_norm_le A 0 1).trans hnA,?_⟩
  intro i
  have h := (PiLp.norm_apply_le
    (A (single (Fin 2) 1 (x i))-offDiagonal T (single (Fin 2) 1 (x i))) 0).trans_lt (he i)
  simpa only [entry_apply,PiLp.sub_apply,offDiagonal_zero,single_apply,ite_true] using h
end Kadison.Kaplansky
end
end
end
end OAI
-- AmplifiedStrongLimit
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace Topology
open Filter
namespace Kadison.StrongContractionLimit
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {l : Filter ι}
omit [CompleteSpace H] in
lemma piLp_tendsto {κ : Type*} [Fintype κ] (u : ι → PiLp 2 (fun _ : κ => H))
    (x : PiLp 2 (fun _ : κ => H)) (hu : ∀ k,Tendsto (fun i => u i k) l (𝓝 (x k))) :
    Tendsto u l (𝓝 x) := by
  have h := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : κ => H)).symm.continuous.tendsto
    (fun k => x k)
  exact h.comp (tendsto_pi_nhds.mpr hu)
omit [CompleteSpace H] in
lemma diagonal_tendsto (P : ι → H →L[ℂ] H) (Y : H →L[ℂ] H)
    (hstrong : ∀ x,Tendsto (fun i => P i x) l (𝓝 (Y x)))
    (h : ℕ) (x : PiLp 2 (fun _ : Fin h => H)) :
    Tendsto (fun i => diagonalAmplification h (P i) x) l (𝓝 (diagonalAmplification h Y x)) := by
  apply piLp_tendsto
  intro k
  exact hstrong (x k)
omit [CompleteSpace H] in
lemma commutator_tendsto (P : ι → H →L[ℂ] H) (Y : H →L[ℂ] H)
    (hstrong : ∀ x,Tendsto (fun i => P i x) l (𝓝 (Y x)))
    (h : ℕ) (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H))
    (x : PiLp 2 (fun _ : Fin h => H)) :
    Tendsto (fun i => (diagonalAmplification h (P i)*matrixOperator h X-
      matrixOperator h X*diagonalAmplification h (P i)) x) l
      (𝓝 ((diagonalAmplification h Y*matrixOperator h X-
        matrixOperator h X*diagonalAmplification h Y) x)) := by
  exact (diagonal_tendsto P Y hstrong h (matrixOperator h X x)).sub
    (((matrixOperator h X).continuous.tendsto (diagonalAmplification h Y x)).comp
      (diagonal_tendsto P Y hstrong h x))
omit [CompleteSpace H] in
lemma commutator_bound_limit [l.NeBot] (P : ι → H →L[ℂ] H) (Y : H →L[ℂ] H)
    (hstrong : ∀ x,Tendsto (fun i => P i x) l (𝓝 (Y x)))
    (h : ℕ) (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H)) (C : ℝ) (hC : 0≤C)
    (hbound : ∀ᶠ i in l,‖diagonalAmplification h (P i)*matrixOperator h X-
      matrixOperator h X*diagonalAmplification h (P i)‖≤C) :
    ‖diagonalAmplification h Y*matrixOperator h X-
      matrixOperator h X*diagonalAmplification h Y‖≤C :=
  norm_le_of_strong _ _ (commutator_tendsto P Y hstrong h X) hC hbound
end Kadison.StrongContractionLimit
end
end
end
end OAI
-- BiprodLinkEmpty
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison.BiprodLinkColumn
open HilbertBiprod PartialIsometryOrder
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable (N : VonNeumannAlgebra (Space H G)) (S : Set (Intertwiner N))
lemma compression_empty : compression N S ∅=0 := by
  simp only [compression,finiteProjection,Finset.sum_empty,ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero]
end Kadison.BiprodLinkColumn
end
end
end
end OAI
-- FiniteFactorUnitary
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology BigOperators
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Link
variable {M : VonNeumannAlgebra H} {e f e' f' : H →L[ℂ] H}
lemma source_cross_zero (v : Link M e f) (w : Link M e' f')
    (h : v.initial*w.initial=0) : v.val*star w.val=0 := by
  have hw : w.initial*star w.val=star w.val := by
    simpa only [star_mul,w.initial_projection.isSelfAdjoint.star_eq] using congrArg star w.mul_initial
  calc
    _=(v.val*v.initial)*(w.initial*star w.val) := by rw [v.mul_initial,hw]
    _=v.val*(v.initial*w.initial)*star w.val := by noncomm_ring
    _=0 := by rw [h,mul_zero,zero_mul]
lemma target_cross_zero (v : Link M e f) (w : Link M e' f')
    (h : v.final*w.final=0) : star v.val*w.val=0 := by
  have hv : star v.val*v.final=star v.val := by
    simpa only [star_mul,v.final_projection.isSelfAdjoint.star_eq] using congrArg star v.final_mul
  calc
    _=(star v.val*v.final)*(w.final*w.val) := by rw [hv,w.final_mul]
    _=star v.val*(v.final*w.final)*w.val := by noncomm_ring
    _=0 := by rw [h,mul_zero,zero_mul]
end Link
theorem finite_factor_unitary_equivalence (M : VonNeumannAlgebra H) (hM : FactorCorner.IsFactor M)
    (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M, τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0)
    (e f : M) (he : IsStarProjection e) (hf : IsStarProjection f)
    (heq : τ e=τ f) : ∃ u : unitary M, (u:M)*e*star (u:M)=f := by
  have hep := he.map M.toStarSubalgebra.subtype
  have hfp := hf.map M.toStarSubalgebra.subtype
  have heid : (e:H →L[ℂ] H)*(e:H →L[ℂ] H)=(e:H →L[ℂ] H) := hep.isIdempotentElem.eq
  have hfid : (f:H →L[ℂ] H)*(f:H →L[ℂ] H)=(f:H →L[ℂ] H) := hfp.isIdempotentElem.eq
  obtain ⟨v,hvi,hvf⟩ := finite_factor_equivalence_link M hM τ hτ hfaith
    e.property f.property hep hfp heq
  have hcomp : τ (1-e)=τ (1-f) := by simp only [map_sub,heq]
  obtain ⟨w,hwi,hwf⟩ := finite_factor_equivalence_link M hM τ hτ hfaith
    (1-e).property (1-f).property
    ((he.one_sub).map M.toStarSubalgebra.subtype) ((hf.one_sub).map M.toStarSubalgebra.subtype) hcomp
  have hscross : v.val*star w.val=0 := v.source_cross_zero w (by
    rw [hvi,hwi]
    change (e:H →L[ℂ] H)*(1-(e:H →L[ℂ] H))=0
    rw [mul_sub,mul_one,heid,sub_self])
  have htcross : star v.val*w.val=0 := v.target_cross_zero w (by
    rw [hvf,hwf]
    change (f:H →L[ℂ] H)*(1-(f:H →L[ℂ] H))=0
    rw [mul_sub,mul_one,hfid,sub_self])
  have hscross' : w.val*star v.val=0 := by simpa using congrArg star hscross
  have htcross' : star w.val*v.val=0 := by simpa using congrArg star htcross
  let U : M := ⟨v.val+w.val,M.add_mem v.mem w.mem⟩
  have hU : U∈unitary M := by
    constructor
    · apply Subtype.ext
      change star (v.val+w.val)*(v.val+w.val)=1
      rw [star_add,add_mul,mul_add,mul_add,htcross,htcross',add_zero,zero_add]
      change v.initial+w.initial=1
      rw [hvi,hwi]
      change (e:H →L[ℂ] H)+(1-(e:H →L[ℂ] H))=1
      abel
    · apply Subtype.ext
      change (v.val+w.val)*star (v.val+w.val)=1
      rw [star_add,add_mul,mul_add,mul_add,hscross,hscross',add_zero,zero_add]
      change v.final+w.final=1
      rw [hvf,hwf]
      change (f:H →L[ℂ] H)+(1-(f:H →L[ℂ] H))=1
      abel
  refine ⟨⟨U,hU⟩,?_⟩
  apply Subtype.ext
  change (v.val+w.val)*(e:H →L[ℂ] H)*star (v.val+w.val)=(f:H →L[ℂ] H)
  have hve : v.val*(e:H →L[ℂ] H)=v.val := by simpa only [hvi] using v.mul_initial
  have hwe : w.val*(e:H →L[ℂ] H)=0 := by
    calc
      _=(w.val*w.initial)*(e:H →L[ℂ] H) := by rw [w.mul_initial]
      _=w.val*((1-(e:H →L[ℂ] H))*(e:H →L[ℂ] H)) := by rw [hwi,mul_assoc]; rfl
      _=0 := by rw [sub_mul,one_mul,heid,sub_self,mul_zero]
  rw [add_mul,hve,hwe,add_zero,star_add,mul_add,hscross,add_zero]
  exact hvf
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- FiniteFactorCornerTransport
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem finite_factor_unitary_subequivalence (M : VonNeumannAlgebra H) (hM : FactorCorner.IsFactor M)
    (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0)
    (e f : M) (he : IsStarProjection e) (hf : IsStarProjection f)
    (hle : τ e≤τ f) : ∃ u : unitary M,(u:M)*e*star (u:M)≤f := by
  obtain ⟨v,hvi⟩ := finite_factor_comparison M hM τ hτ hfaith e.property f.property
    (he.map M.toStarSubalgebra.subtype) (hf.map M.toStarSubalgebra.subtype) hle
  let p : M := ⟨v.final,v.final_mem⟩
  have hp : IsStarProjection p := by
    constructor
    · apply Subtype.ext
      exact v.final_projection.isIdempotentElem.eq
    · apply Subtype.ext
      exact v.final_projection.isSelfAdjoint.star_eq
  have htrace : τ e=τ p := by
    have hi : (⟨v.initial,v.initial_mem⟩:M)=e := Subtype.ext hvi
    exact (congrArg τ hi).symm.trans (v.trace_initial_final τ hτ)
  obtain ⟨u,hu⟩ := finite_factor_unitary_equivalence M hM τ hτ hfaith e p he hp htrace
  exact ⟨u,hu.le.trans v.target_le⟩
end Kadison.PartialIsometryOrder
namespace Kadison.CornerTransport
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
lemma conjugate_corner (e f : A) (he : IsStarProjection e) (hf : IsStarProjection f)
    (u : unitary A) (hle : (u:A)*f*star (u:A)≤e) (z : A) (hz : f*z*f=z) :
    e*((u:A)*z*star (u:A))*e=(u:A)*z*star (u:A) := by
  have hu : star (u:A)*(u:A)=1 := u.property.1
  have hp : IsStarProjection ((u:A)*f*star (u:A)) := by
    constructor
    · calc
        _=(u:A)*f*(star (u:A)*(u:A))*f*star (u:A) := by noncomm_ring
        _=(u:A)*f*star (u:A) := by rw [hu,mul_one,mul_assoc (u:A) f f,hf.isIdempotentElem.eq]
    · change star ((u:A)*f*star (u:A))=(u:A)*f*star (u:A)
      simp only [star_mul,star_star,hf.isSelfAdjoint.star_eq,mul_assoc]
  have hleft := (hp.le_iff_mul_eq_right he).mp hle
  have hef : e*(u:A)*f=(u:A)*f := by
    have h := congrArg (fun x : A => x*(u:A)) hleft
    simpa only [mul_assoc,hu,mul_one] using h
  have hfue : f*star (u:A)*e=f*star (u:A) := by
    simpa only [star_mul,he.isSelfAdjoint.star_eq,hf.isSelfAdjoint.star_eq,mul_assoc] using congrArg star hef
  calc
    _=e*((u:A)*(f*z*f)*star (u:A))*e := by rw [hz]
    _=(e*(u:A)*f)*z*(f*star (u:A)*e) := by noncomm_ring
    _=((u:A)*f)*z*(f*star (u:A)) := by rw [hef,hfue]
    _=(u:A)*(f*z*f)*star (u:A) := by noncomm_ring
    _=(u:A)*z*star (u:A) := by rw [hz]
omit [PartialOrder A] [StarOrderedRing A] in
lemma bound_under_unitary (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (T : K →L[ℂ] K)
    (u : unitary A) (hTu : T*ρ (u:A)=ρ (u:A)*T)
    (hTu' : T*ρ (star (u:A))=ρ (star (u:A))*T) (z : A) {c : ℝ}
    (h : ‖T*ρ ((u:A)*z*star (u:A))-ρ ((u:A)*z*star (u:A))*T‖≤c*‖(u:A)*z*star (u:A)‖) :
    ‖T*ρ z-ρ z*T‖≤c*‖z‖ := by
  have he : T*ρ ((u:A)*z*star (u:A))-ρ ((u:A)*z*star (u:A))*T=
      ρ (u:A)*(T*ρ z-ρ z*T)*ρ (star (u:A)) := by
    simp only [map_mul]
    calc
      _=(T*ρ (u:A))*ρ z*ρ (star (u:A))-ρ (u:A)*ρ z*(ρ (star (u:A))*T) := by noncomm_ring
      _=(ρ (u:A)*T)*ρ z*ρ (star (u:A))-ρ (u:A)*ρ z*(T*ρ (star (u:A))) := by rw [hTu,←hTu']
      _=_ := by noncomm_ring
  have hU := Unitary.map_mem ρ u.property
  have hU' := Unitary.map_mem ρ (Unitary.star_mem u.property)
  rw [he,CStarRing.norm_mul_mem_unitary _ hU',CStarRing.norm_mem_unitary_mul _ hU,
    CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem u.property),CStarRing.norm_mem_unitary_mul _ u.property] at h
  exact h
end Kadison.CornerTransport
end
end
end
end OAI
-- FiniteSmallCorner
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.CornerTransport
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
theorem finite_small_corner_bound (Q : VonNeumannAlgebra H) (hQ : FactorCorner.IsFactor Q)
    (σ : Q →ₚ[ℂ] ℂ) (hσ : ∀ a b : Q,σ (a*b)=σ (b*a))
    (hfaith : ∀ a : Q,σ (star a*a)=0 → a=0)
    (j : Q →⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (T : K →L[ℂ] K) (hT : ∀ q : Q,T*ρ (j q)=ρ (j q)*T)
    (e : Q) (he : IsStarProjection e) {c : ℝ}
    (hbound : ∀ z : A,j e*z*j e=z → ‖T*ρ z-ρ z*T‖≤c*‖z‖)
    (f : Q) (hf : IsStarProjection f) (htrace : σ f≤σ e)
    (z : A) (hz : j f*z*j f=z) : ‖T*ρ z-ρ z*T‖≤c*‖z‖ := by
  obtain ⟨u,hu⟩ := PartialIsometryOrder.finite_factor_unitary_subequivalence Q hQ σ hσ hfaith f e hf he htrace
  let v : unitary A := ⟨j (u:Q),Unitary.map_mem j u.property⟩
  have hv : (v:A)*j f*star (v:A)≤j e := by
    change j (u:Q)*j f*star (j (u:Q))≤j e
    rw [←map_star,←map_mul,←map_mul]
    exact OrderHomClass.monotone j hu
  have hcorner := conjugate_corner (j e) (j f) (he.map j) (hf.map j) v hv z hz
  apply bound_under_unitary ρ T v (hT (u:Q)) ?_ z (hbound _ hcorner)
  change T*ρ (star (j (u:Q)))=ρ (star (j (u:Q)))*T
  rw [←map_star]
  exact hT (star (u:Q))
end Kadison.CornerTransport
end
end
end
end OAI
-- MatrixCommute
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace
namespace Kadison.CyclicColumns
variable {A ι H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance : DecidableEq ι := Classical.decEq ι
lemma diagonal_commutes_matrixRepresentation (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (T : H →L[ℂ] H) (X : CStarMatrix ι ι A)
    (hT : ∀ i j,T*σ (X i j)=σ (X i j)*T) :
    OperatorAmplification.diagonal (H:=H) ι T*matrixRepresentation σ X=
      matrixRepresentation σ X*OperatorAmplification.diagonal (H:=H) ι T := by
  ext v i
  simp only [mul_apply_eq_comp,OperatorAmplification.diagonal_apply,matrixRepresentation,
    StarAlgHom.coe_mk,matrixAction_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun R : H →L[ℂ] H => R (v j)) (hT i j)
end Kadison.CyclicColumns
end
end
end
end OAI
-- MatrixVonNeumann
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace
namespace Kadison.OperatorAmplification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type*) [Fintype ι] [DecidableEq ι] (i₀ : ι)
def matrixVonNeumann (M : VonNeumannAlgebra H) : VonNeumannAlgebra (SumSpace (H:=H) ι) :=
  (diagonalVonNeumann ι i₀ M.commutant).commutant
lemma mem_matrixVonNeumann (M : VonNeumannAlgebra H)
    (T : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) :
    T∈matrixVonNeumann ι i₀ M ↔ ∀ i j,entry ι T i j∈M := by
  change T∈(diagonalVonNeumann ι i₀ M.commutant).commutant ↔ _
  rw [VonNeumannAlgebra.mem_commutant_iff]
  constructor
  · intro h i j
    rw [←SetLike.mem_coe,←M.centralizer_centralizer]
    intro b hb
    exact entry_commutes ι T b (h (diagonal (H:=H) ι b) ⟨b,VonNeumannAlgebra.mem_commutant_iff.mpr hb,rfl⟩) i j
  · intro h
    rintro _ ⟨b,hb,rfl⟩
    apply commutes_of_entries ι T b
    intro i j
    exact ((VonNeumannAlgebra.mem_commutant_iff.mp hb) _ (h i j)).symm
lemma matrixUnit_mem (M : VonNeumannAlgebra H) (i j : ι) :
    matrixUnit (H:=H) ι i j∈matrixVonNeumann ι i₀ M := by
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  rintro _ ⟨b,_,rfl⟩
  exact (matrixUnit_commutes ι i j b).symm
lemma diagonal_mem_matrixVonNeumann (M : VonNeumannAlgebra H) {a : H →L[ℂ] H} (ha : a∈M) :
    diagonal (H:=H) ι a∈matrixVonNeumann ι i₀ M := by
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  rintro _ ⟨b,hb,rfl⟩
  exact (map_mul (diagonal (H:=H) ι) b a).symm.trans
    ((congrArg (diagonal (H:=H) ι) ((VonNeumannAlgebra.mem_commutant_iff.mp hb) a ha).symm).trans (map_mul (diagonal (H:=H) ι) a b))
lemma matrix_representation_mem (M : VonNeumannAlgebra H) (X : CStarMatrix ι ι M) :
    CyclicColumns.matrixRepresentation (A:=M) (H:=H) M.toStarSubalgebra.subtype X∈matrixVonNeumann ι i₀ M := by
  rw [mem_matrixVonNeumann]
  intro i j
  have he : entry ι (CyclicColumns.matrixRepresentation (A:=M) (H:=H) M.toStarSubalgebra.subtype X) i j=
      (X i j:H →L[ℂ] H) := by
    ext x
    simp only [entry_apply,CyclicColumns.matrixRepresentation,CyclicColumns.matrixAction_apply,
      StarAlgHom.coe_mk]
    simp [apply_ite]
    rfl
  rw [he]
  exact (X i j).property
lemma matrixVonNeumann_is_range (M : VonNeumannAlgebra H)
    (T : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) (hT : T∈matrixVonNeumann ι i₀ M) :
    ∃ X : CStarMatrix ι ι M,CyclicColumns.matrixRepresentation (A:=M) (H:=H) M.toStarSubalgebra.subtype X=T := by
  have h := (mem_matrixVonNeumann ι i₀ M T).mp hT
  let X : CStarMatrix ι ι M := CStarMatrix.ofMatrix (fun i j => ⟨entry ι T i j,h i j⟩)
  exact ⟨X,reconstruct ι T⟩
lemma factor_matrixVonNeumann (M : VonNeumannAlgebra H) (hM : FactorCorner.IsFactor M) :
    FactorCorner.IsFactor (matrixVonNeumann ι i₀ M) := by
  intro Z hZ hc
  have he : Z=diagonal (H:=H) ι (entry ι Z i₀ i₀) :=
    diagonal_of_matrixUnits ι i₀ Z (fun i j => hc _ (matrixUnit_mem ι i₀ M i j))
  have ha := (mem_matrixVonNeumann ι i₀ M Z).mp hZ i₀ i₀
  have hca : entry ι Z i₀ i₀∈Set.centralizer (M:Set (H →L[ℂ] H)) := by
    intro a ha
    exact entry_commutes ι Z a (hc _ (diagonal_mem_matrixVonNeumann ι i₀ M ha)) i₀ i₀
  obtain ⟨c,hc⟩ := hM _ ha hca
  refine ⟨c,?_⟩
  rw [he,hc,map_smul,map_one]
end Kadison.OperatorAmplification
end
end
end
end OAI
-- MatrixInclusion
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace
namespace Kadison.OperatorAmplification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type*) [Fintype ι] [DecidableEq ι] (i₀ : ι)
lemma matrixVonNeumann_mono {Q M : VonNeumannAlgebra H} (hQM : Q≤M) :
    matrixVonNeumann ι i₀ Q ≤ matrixVonNeumann ι i₀ M := by
  intro X hX
  rw [mem_matrixVonNeumann] at hX ⊢
  exact fun i j => hQM (hX i j)
lemma matrixVonNeumann_irreducible (Q M : VonNeumannAlgebra H)
    (hirred : ∀ z∈M, z∈Set.centralizer (Q:Set (H →L[ℂ] H)) →
      ∃ c : ℂ,z=c • (1 : H →L[ℂ] H))
    (Z : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)
    (hZ : Z∈matrixVonNeumann ι i₀ M)
    (hc : Z∈Set.centralizer (matrixVonNeumann ι i₀ Q:Set _)) :
    ∃ c : ℂ,Z=c • (1 : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) := by
  have he : Z=diagonal (H:=H) ι (entry ι Z i₀ i₀) :=
    diagonal_of_matrixUnits ι i₀ Z (fun i j => hc _ (matrixUnit_mem ι i₀ Q i j))
  have ha := (mem_matrixVonNeumann ι i₀ M Z).mp hZ i₀ i₀
  have hca : entry ι Z i₀ i₀∈Set.centralizer (Q:Set (H →L[ℂ] H)) := by
    intro a ha
    exact entry_commutes ι Z a (hc _ (diagonal_mem_matrixVonNeumann ι i₀ Q ha)) i₀ i₀
  obtain ⟨c,hc⟩ := hirred _ ha hca
  refine ⟨c,?_⟩
  rw [he,hc,map_smul,map_one]
lemma diagonal_commutes_matrixVonNeumann (Q : VonNeumannAlgebra H)
    (Y : H →L[ℂ] H) (hY : Y∈Set.centralizer (Q:Set (H →L[ℂ] H)))
    (X : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)
    (hX : X∈matrixVonNeumann ι i₀ Q) :
    diagonal (H:=H) ι Y*X=X*diagonal (H:=H) ι Y := by
  apply commutes_of_entries
  intro i j
  exact (hY _ ((mem_matrixVonNeumann ι i₀ Q X).mp hX i j)).symm
end Kadison.OperatorAmplification
end
end
end
end OAI
-- MatrixAlgebraEquiv
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace
namespace Kadison.OperatorAmplification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def rangeRestriction {B : Type*} [CStarAlgebra B]
    (P : VonNeumannAlgebra H) (φ : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hφ : ∀ b,φ b∈P) : B →⋆ₐ[ℂ] P :=
  φ.codRestrict P.toStarSubalgebra hφ
variable (ι : Type*) [Fintype ι] (i₀ : ι) (M : VonNeumannAlgebra H)
local instance : DecidableEq ι := Classical.decEq ι
lemma entry_matrixRepresentation (X : CStarMatrix ι ι M) (i j : ι) :
    entry ι (CyclicColumns.matrixRepresentation (A:=M) (H:=H) M.toStarSubalgebra.subtype X) i j=
      (X i j:H →L[ℂ] H) := by
  ext x
  simp only [entry_apply,CyclicColumns.matrixRepresentation,CyclicColumns.matrixAction_apply,
    StarAlgHom.coe_mk]
  simp [apply_ite]
  rfl
def matrixHom : CStarMatrix ι ι M →⋆ₐ[ℂ] matrixVonNeumann ι i₀ M :=
  rangeRestriction (matrixVonNeumann ι i₀ M)
    (CyclicColumns.matrixRepresentation (A:=M) (H:=H) M.toStarSubalgebra.subtype)
    (matrix_representation_mem ι i₀ M)
lemma coe_matrixHom (X : CStarMatrix ι ι M) :
    (matrixHom ι i₀ M X:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)=
      CyclicColumns.matrixRepresentation (A:=M) (H:=H) M.toStarSubalgebra.subtype X := rfl
lemma matrixHom_bijective : Function.Bijective (matrixHom ι i₀ M) := by
  constructor
  · intro X Y h
    apply CStarMatrix.ext
    intro i j
    apply Subtype.ext
    have he := congrArg (fun T : matrixVonNeumann ι i₀ M =>
      entry ι (T:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) i j) h
    simpa only [coe_matrixHom,entry_matrixRepresentation] using he
  · intro T
    obtain ⟨X,hX⟩ := matrixVonNeumann_is_range ι i₀ M T T.property
    exact ⟨X,Subtype.ext hX⟩
def matrixEquiv : CStarMatrix ι ι M ≃⋆ₐ[ℂ] matrixVonNeumann ι i₀ M :=
  StarAlgEquiv.ofBijective (matrixHom ι i₀ M) (matrixHom_bijective ι i₀ M)
lemma matrixEquiv_apply (X : CStarMatrix ι ι M) :
    matrixEquiv ι i₀ M X=matrixHom ι i₀ M X := rfl
lemma matrixEquiv_symm_entry (T : matrixVonNeumann ι i₀ M) (i j : ι) :
    ((matrixEquiv ι i₀ M).symm T i j:H →L[ℂ] H)=
      entry ι (T:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) i j := by
  rw [←entry_matrixRepresentation]
  have h := congrArg (fun X : matrixVonNeumann ι i₀ M =>
    entry ι (X:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) i j)
    ((matrixEquiv ι i₀ M).apply_symm_apply T)
  exact h
end Kadison.OperatorAmplification
end
end
end
end OAI
-- MatrixNormalTrace
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace ComplexOrder Topology
open ContinuousLinearMapWOT
namespace Kadison.OperatorAmplification
lemma equiv_star_mul {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]
    (e : B ≃⋆ₐ[ℂ] C) (x : B) : e (star x*x)=star (e x)*e x := by
  rw [map_mul,map_star]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type*) [Fintype ι] (i₀ : ι) (M : VonNeumannAlgebra H)
local instance : DecidableEq ι := Classical.decEq ι
variable (τ : M →ₚ[ℂ] ℂ)
def matrixTrace : matrixVonNeumann ι i₀ M →ₚ[ℂ] ℂ where
  toLinearMap := (MatrixGNS.trace (ι:=ι) τ).toLinearMap.comp
    (matrixEquiv ι i₀ M).symm.toStarAlgHom.toLinearMap
  monotone' := (MatrixGNS.trace (ι:=ι) τ).monotone.comp
    (OrderHomClass.monotone (matrixEquiv ι i₀ M).symm.toStarAlgHom)
lemma matrixTrace_equiv (X : CStarMatrix ι ι M) :
    matrixTrace ι i₀ M τ (matrixEquiv ι i₀ M X)=MatrixGNS.trace (ι:=ι) τ X := by
  change MatrixGNS.trace (ι:=ι) τ ((matrixEquiv ι i₀ M).symm (matrixEquiv ι i₀ M X))=_
  rw [StarAlgEquiv.symm_apply_apply]
lemma matrixTrace_apply (T : matrixVonNeumann ι i₀ M) :
    matrixTrace ι i₀ M τ T=(Fintype.card ι : ℂ)⁻¹ * ∑ i,
      τ ⟨entry ι (T:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) i i,
        (mem_matrixVonNeumann ι i₀ M T).mp T.property i i⟩ := by
  change MatrixGNS.trace (ι:=ι) τ ((matrixEquiv ι i₀ M).symm T)=_
  rw [MatrixGNS.trace_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Subtype.ext
  exact matrixEquiv_symm_entry ι i₀ M T i i
lemma matrixTrace_one (h1 : τ 1=1) : matrixTrace ι i₀ M τ 1=1 := by
  let : Nonempty ι := ⟨i₀⟩
  change MatrixGNS.trace (ι:=ι) τ ((matrixEquiv ι i₀ M).symm 1)=1
  rw [map_one,MatrixGNS.trace_one τ h1]
lemma matrixTrace_tracial (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (X Y : matrixVonNeumann ι i₀ M) :
    matrixTrace ι i₀ M τ (X*Y)=matrixTrace ι i₀ M τ (Y*X) := by
  change MatrixGNS.trace (ι:=ι) τ ((matrixEquiv ι i₀ M).symm (X*Y))=
    MatrixGNS.trace (ι:=ι) τ ((matrixEquiv ι i₀ M).symm (Y*X))
  simp only [map_mul]
  exact MatrixGNS.trace_mul (ι:=ι) τ hτ _ _
lemma matrixTrace_faithful (hfaith : ∀ a : M,τ (star a*a)=0 → a=0)
    (X : matrixVonNeumann ι i₀ M) (hX : matrixTrace ι i₀ M τ (star X*X)=0) : X=0 := by
  let : Nonempty ι := ⟨i₀⟩
  apply (matrixEquiv ι i₀ M).symm.injective
  rw [map_zero]
  apply MatrixGNS.trace_faithful (ι:=ι) τ hfaith
  change MatrixGNS.trace (ι:=ι) τ ((matrixEquiv ι i₀ M).symm (star X*X))=0 at hX
  rw [equiv_star_mul] at hX
  exact hX
lemma matrixTrace_normal (hnormal : NormalGNS.BoundedWOTContinuous M τ) :
    NormalGNS.BoundedWOTContinuous (matrixVonNeumann ι i₀ M) (matrixTrace ι i₀ M τ) := by
  intro C
  let F := {T : SumSpace (H:=H) ι →WOT[ℂ] SumSpace (H:=H) ι //
    T.toCLM∈matrixVonNeumann ι i₀ M ∧ ‖T.toCLM‖≤C}
  let f (i : ι) : F → {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C} :=
    fun a => ⟨ofCLM (entry ι a.val.toCLM i i),
      (mem_matrixVonNeumann ι i₀ M a.val.toCLM).mp a.property.1 i i,
      (norm_entry_le ι a.val.toCLM i i).trans a.property.2⟩
  have hf (i : ι) : Continuous (f i) :=
    ((continuous_entryWOT ι i i).comp continuous_subtype_val).subtype_mk _
  have ht (i : ι) : Continuous (fun a : F => τ ⟨(f i a).val.toCLM,(f i a).property.1⟩) :=
    (hnormal C).comp (hf i)
  convert continuous_const.mul (continuous_finsetSum Finset.univ (fun i _ => ht i)) using 1
  ext a
  exact matrixTrace_apply ι i₀ M τ _
end Kadison.OperatorAmplification
end
end
end
end OAI
-- RowOperator
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace
namespace Kadison.OperatorAmplification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type*) [Fintype ι] [DecidableEq ι]
def position (i j : ι) (a : H →L[ℂ] H) : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι :=
  (single ι i).comp (a.comp (PiLp.proj 2 (fun _ : ι => H) j))
omit [CompleteSpace H] [Fintype ι] in
@[simp] lemma position_apply (i j : ι) (a : H →L[ℂ] H) (v : SumSpace (H:=H) ι) :
    position ι i j a v=single ι i (a (v j)) := rfl
omit [CompleteSpace H] in
lemma norm_position_le (i j : ι) (a : H →L[ℂ] H) : ‖position ι i j a‖≤‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
  intro v
  rw [position_apply,norm_single_eq]
  exact (a.le_opNorm _).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (norm_nonneg a))
omit [CompleteSpace H] [Fintype ι] in
lemma entry_position (i j : ι) (a : H →L[ℂ] H) :
    entry ι (position ι i j a) i j=a := by
  ext x
  simp
omit [CompleteSpace H] in
lemma norm_position (i j : ι) (a : H →L[ℂ] H) : ‖position ι i j a‖=‖a‖ := by
  apply le_antisymm (norm_position_le ι i j a)
  simpa only [entry_position] using norm_entry_le ι (position ι i j a) i j
lemma diagonal_commutator_position (T a : H →L[ℂ] H) (i j : ι) :
    diagonal (H:=H) ι T*position ι i j a-position ι i j a*diagonal (H:=H) ι T=
      position ι i j (T*a-a*T) := by
  ext v k
  simp only [sub_apply,mul_apply_eq_comp,position_apply,diagonal_single,
    diagonal_apply]
  simp only [single_apply]
  by_cases h : k=i <;> simp [h]
lemma norm_diagonal_commutator_position (T a : H →L[ℂ] H) (i j : ι) :
    ‖diagonal (H:=H) ι T*position ι i j a-position ι i j a*diagonal (H:=H) ι T‖=‖T*a-a*T‖ := by
  rw [diagonal_commutator_position,norm_position]
end Kadison.OperatorAmplification
end
end
end
end OAI
-- MatrixRowCorner
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace ComplexOrder
namespace Kadison.MatrixGNS
variable {A ι : Type*} [CStarAlgebra A] [Fintype ι]
local instance matrixRowCornerDecidableEq : DecidableEq ι := Classical.decEq ι
def rowMatrix (i : ι) (a : A) : CStarMatrix ι ι A :=
  CStarMatrix.ofMatrix (fun j k => if j=i ∧ k=i then a else 0)
omit [Fintype ι] in
@[simp] lemma rowMatrix_apply (i : ι) (a : A) (j k : ι) :
    rowMatrix i a j k=if j=i ∧ k=i then a else 0 := rfl
lemma rowMatrix_corner (i : ι) (X : CStarMatrix ι ι A) :
    rowMatrix i (1:A)*X*rowMatrix i (1:A)=rowMatrix i (X i i) := by
  ext j k
  simp only [CStarMatrix.mul_apply,rowMatrix_apply]
  by_cases hj : j=i <;> by_cases hk : k=i <;> simp [hj,hk]
lemma rowMatrix_mul (i : ι) (a b : A) : rowMatrix i a*rowMatrix i b=rowMatrix i (a*b) := by
  ext j k
  simp only [CStarMatrix.mul_apply,rowMatrix_apply]
  by_cases hj : j=i <;> by_cases hk : k=i <;> simp [hj,hk]
omit [Fintype ι] in
lemma rowMatrix_star (i : ι) (a : A) : star (rowMatrix i a)=rowMatrix i (star a) := by
  ext j k
  simp only [CStarMatrix.star_apply,rowMatrix_apply]
  by_cases hj : j=i <;> by_cases hk : k=i <;> simp [hj,hk]
lemma rowMatrix_projection (i : ι) : IsStarProjection (rowMatrix i (1:A)) := by
  constructor
  · change rowMatrix i (1:A)*rowMatrix i (1:A)=rowMatrix i 1
    rw [rowMatrix_mul,one_mul]
  · change star (rowMatrix i (1:A))=rowMatrix i 1
    rw [rowMatrix_star,star_one]
variable [PartialOrder A] [StarOrderedRing A]
lemma rowMatrix_trace (τ : A →ₚ[ℂ] ℂ) (h1 : τ 1=1) (i : ι) :
    trace (ι:=ι) τ (rowMatrix i (1:A))=(Fintype.card ι : ℂ)⁻¹ := by
  rw [trace_apply]
  simp [rowMatrix_apply,apply_ite,h1]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma rowMatrix_representation (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (i : ι) (a : A) :
    CyclicColumns.matrixRepresentation σ (rowMatrix i a)=
      OperatorAmplification.position ι i i (σ a) := by
  ext v j
  simp only [CyclicColumns.matrixRepresentation,CyclicColumns.matrixAction_apply,
    StarAlgHom.coe_mk,rowMatrix_apply,OperatorAmplification.position_apply,
    OperatorAmplification.single_apply]
  by_cases hj : j=i <;> simp [hj,apply_ite,ite_apply]
lemma row_corner_commutator_bound (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (T : H →L[ℂ] H) {c : ℝ} (hc : 0≤c)
    (hT : ∀ a : A,‖T*σ a-σ a*T‖≤c*‖a‖) (i : ι)
    (X : CStarMatrix ι ι A) (hX : rowMatrix i (1:A)*X*rowMatrix i (1:A)=X) :
    ‖OperatorAmplification.diagonal (H:=H) ι T*CyclicColumns.matrixRepresentation σ X-
      CyclicColumns.matrixRepresentation σ X*OperatorAmplification.diagonal (H:=H) ι T‖≤c*‖X‖ := by
  have he : X=rowMatrix i (X i i) := hX.symm.trans (rowMatrix_corner i X)
  calc
    _ = ‖T*σ (X i i)-σ (X i i)*T‖ := by
      conv_lhs => rw [he,rowMatrix_representation,
        OperatorAmplification.norm_diagonal_commutator_position]
    _ ≤ c*‖X i i‖ := hT _
    _ ≤ c*‖X‖ := mul_le_mul_of_nonneg_left CStarMatrix.norm_entry_le_norm hc
end Kadison.MatrixGNS
end
end
end
end OAI
-- MatrixCornerInclusion
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace ComplexOrder
namespace Kadison.OperatorAmplification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type*) [Fintype ι] (i₀ : ι) (M Q : VonNeumannAlgebra H) (hQM : Q≤M)
local instance matrixCornerInclusionDecidableEq : DecidableEq ι := Classical.decEq ι
def matrixInclusion : matrixVonNeumann ι i₀ Q →⋆ₐ[ℂ] CStarMatrix ι ι M :=
  (matrixEquiv ι i₀ M).symm.toStarAlgHom.comp
    (NormalSubalgebra.inclusion (matrixVonNeumann ι i₀ M) (matrixVonNeumann ι i₀ Q)
      (matrixVonNeumann_mono ι i₀ hQM))
lemma matrixInclusion_entry (X : matrixVonNeumann ι i₀ Q) (i j : ι) :
    (matrixInclusion ι i₀ M Q hQM X i j:H →L[ℂ] H)=
      entry ι (X:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) i j := by
  exact matrixEquiv_symm_entry ι i₀ M _ i j
lemma matrixInclusion_row (i : ι) :
    matrixInclusion ι i₀ M Q hQM (matrixEquiv ι i₀ Q (MatrixGNS.rowMatrix i (1:Q)))=
      MatrixGNS.rowMatrix i (1:M) := by
  apply CStarMatrix.ext
  intro j k
  apply Subtype.ext
  rw [matrixInclusion_entry]
  change entry ι (CyclicColumns.matrixRepresentation (A:=Q) (H:=H) Q.toStarSubalgebra.subtype
    (MatrixGNS.rowMatrix i (1:Q))) j k=_
  rw [entry_matrixRepresentation]
  simp only [MatrixGNS.rowMatrix_apply]
  split_ifs <;> rfl
lemma matrixTrace_restrict (τ : M →ₚ[ℂ] ℂ) (X : matrixVonNeumann ι i₀ Q) :
    MatrixGNS.trace (ι:=ι) τ (matrixInclusion ι i₀ M Q hQM X)=
      matrixTrace ι i₀ Q (NormalSubalgebra.trace M Q hQM τ) X := by
  rw [MatrixGNS.trace_apply,matrixTrace_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [NormalSubalgebra.trace_apply]
  congr 1
  apply Subtype.ext
  exact matrixInclusion_entry ι i₀ M Q hQM X i i
end Kadison.OperatorAmplification
end
end
end
end OAI
-- FiniteMatrixSmallCorner
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace ComplexOrder
namespace Kadison.OperatorAmplification
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (ι : Type) [Fintype ι] (i₀ : ι) (M Q : VonNeumannAlgebra H) (hQM : Q≤M)
local instance : DecidableEq ι := Classical.decEq ι
lemma matrixInclusion_commutes (ρ : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (T : K →L[ℂ] K)
    (hT : ∀ q : Q,T*ρ (NormalSubalgebra.inclusion M Q hQM q)=
      ρ (NormalSubalgebra.inclusion M Q hQM q)*T)
    (X : matrixVonNeumann ι i₀ Q) :
    diagonal (H:=K) ι T*CyclicColumns.matrixRepresentation ρ (matrixInclusion ι i₀ M Q hQM X)=
      CyclicColumns.matrixRepresentation ρ (matrixInclusion ι i₀ M Q hQM X)*diagonal (H:=K) ι T := by
  apply CyclicColumns.diagonal_commutes_matrixRepresentation
  intro i j
  let q : Q := ⟨entry ι (X:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) i j,
    (mem_matrixVonNeumann ι i₀ Q X).mp X.property i j⟩
  have he : matrixInclusion ι i₀ M Q hQM X i j=NormalSubalgebra.inclusion M Q hQM q := by
    apply Subtype.ext
    exact matrixInclusion_entry ι i₀ M Q hQM X i j
  rw [he]
  exact hT q
theorem matrix_small_corner_bound (hQ : FactorCorner.IsFactor Q)
    (σ : Q →ₚ[ℂ] ℂ) (hσ : ∀ a b : Q,σ (a*b)=σ (b*a))
    (hfaith : ∀ a : Q,σ (star a*a)=0 → a=0) (h1 : σ 1=1)
    (ρ : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (T : K →L[ℂ] K)
    (hT : ∀ q : Q,T*ρ (NormalSubalgebra.inclusion M Q hQM q)=
      ρ (NormalSubalgebra.inclusion M Q hQM q)*T)
    {c : ℝ} (hc : 0≤c) (hbound : ∀ a : M,‖T*ρ a-ρ a*T‖≤c*‖a‖)
    (f : matrixVonNeumann ι i₀ Q) (hf : IsStarProjection f)
    (htrace : matrixTrace ι i₀ Q σ f≤(Fintype.card ι : ℂ)⁻¹)
    (X : CStarMatrix ι ι M)
    (hX : matrixInclusion ι i₀ M Q hQM f*X*matrixInclusion ι i₀ M Q hQM f=X) :
    ‖diagonal (H:=K) ι T*CyclicColumns.matrixRepresentation ρ X-
      CyclicColumns.matrixRepresentation ρ X*diagonal (H:=K) ι T‖≤c*‖X‖ := by
  let e : matrixVonNeumann ι i₀ Q := matrixEquiv ι i₀ Q (MatrixGNS.rowMatrix i₀ (1:Q))
  have he : IsStarProjection e :=
    (MatrixGNS.rowMatrix_projection (A:=Q) i₀).map (matrixEquiv ι i₀ Q).toStarAlgHom
  have hje : matrixInclusion ι i₀ M Q hQM e=MatrixGNS.rowMatrix i₀ (1:M) :=
    matrixInclusion_row ι i₀ M Q hQM i₀
  have hte : matrixTrace ι i₀ Q σ e=(Fintype.card ι : ℂ)⁻¹ := by
    change matrixTrace ι i₀ Q σ (matrixEquiv ι i₀ Q (MatrixGNS.rowMatrix i₀ (1:Q)))=_
    rw [matrixTrace_equiv,MatrixGNS.rowMatrix_trace σ h1]
  refine CornerTransport.finite_small_corner_bound (matrixVonNeumann ι i₀ Q)
    (factor_matrixVonNeumann ι i₀ Q hQ) (matrixTrace ι i₀ Q σ)
    (matrixTrace_tracial ι i₀ Q σ hσ) (matrixTrace_faithful ι i₀ Q σ hfaith)
    (matrixInclusion ι i₀ M Q hQM) (CyclicColumns.matrixRepresentation ρ)
    (diagonal (H:=K) ι T) (matrixInclusion_commutes ι i₀ M Q hQM ρ T hT)
    e he ?_ f hf (by rw [hte]; exact htrace) X hX
  intro Z hZ
  rw [hje] at hZ
  exact MatrixGNS.row_corner_commutator_bound ρ T hc hbound i₀ Z hZ
end Kadison.OperatorAmplification
end
end
end
end OAI
-- GNSVectorUnitary
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder
namespace Kadison.VectorGNS
variable {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (τ : A →ₚ[ℂ] ℂ) (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
  (hτ : ∀ a,τ a=inner ℂ ξ (φ a ξ)) (hcyc : DenseRange (fun a : A => φ a ξ))
include hcyc in
lemma embedding_surjective : Function.Surjective (embedding τ φ ξ hτ) := by
  have hd : DenseRange (embedding τ φ ξ hτ) := by
    apply hcyc.mono
    rintro y ⟨a,rfl⟩
    exact ⟨TracialGNS.algebraVector τ a,embedding_coe τ φ ξ hτ a⟩
  intro y
  exact (embedding τ φ ξ hτ).isometry.isClosedEmbedding.isClosed_range.closure_subset (hd y)
def equivalence : τ.GNS ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective (embedding τ φ ξ hτ) (embedding_surjective τ φ ξ hτ hcyc)
lemma equivalence_algebraVector (a : A) :
    equivalence τ φ ξ hτ hcyc (TracialGNS.algebraVector τ a)=φ a ξ :=
  embedding_coe τ φ ξ hτ a
lemma equivalence_intertwines (a : A) (v : τ.GNS) :
    equivalence τ φ ξ hτ hcyc (τ.gnsStarAlgHom a v)=φ a (equivalence τ φ ξ hτ hcyc v) :=
  congrArg (fun T : τ.GNS →L[ℂ] H => T v) (intertwines τ φ ξ hτ a)
lemma equivalence_conjugates (a : A) :
    (equivalence τ φ ξ hτ hcyc).conjStarAlgEquiv (τ.gnsStarAlgHom a)=φ a := by
  ext v
  change equivalence τ φ ξ hτ hcyc
    (τ.gnsStarAlgHom a ((equivalence τ φ ξ hτ hcyc).symm v))=φ a v
  rw [equivalence_intertwines,LinearIsometryEquiv.apply_symm_apply]
end Kadison.VectorGNS
end
end
end
end OAI
-- MatrixGNSUnitary
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace ComplexOrder
namespace Kadison.MatrixGNS
variable {A ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Fintype ι]
local instance matrixGNSUnitaryDecidableEq : DecidableEq ι := Classical.decEq ι
variable (τ : A →ₚ[ℂ] ℂ)
omit [Fintype ι] in
lemma dense_algebraArray : DenseRange (algebraArray (ι:=ι) τ) := by
  have hd₁ : DenseRange (fun a : ι → A =>
      WithLp.toLp 2 (fun i => TracialGNS.algebraVector τ (a i))) := by
    let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => τ.GNS)).symm
    exact e.surjective.denseRange.comp
      (DenseRange.piMap (fun _ : ι => TracialGNS.algebraVector_dense τ)) e.continuous
  have hd₂ : DenseRange (fun a : ι → ι → A =>
      WithLp.toLp 2 (fun i => WithLp.toLp 2
        (fun j => TracialGNS.algebraVector τ (a i j)))) := by
    let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => PiLp 2 (fun _ : ι => τ.GNS))).symm
    exact e.surjective.denseRange.comp (DenseRange.piMap (fun _ : ι => hd₁)) e.continuous
  apply hd₂.mono
  rintro y ⟨a,rfl⟩
  exact ⟨CStarMatrix.ofMatrix a,rfl⟩
lemma dense_vacuumOrbit [Nonempty ι] :
    DenseRange (fun X : CStarMatrix ι ι A => representation (ι:=ι) τ X (vacuum (ι:=ι) τ)) := by
  have hs : Function.Surjective (fun v : ArraySpace (ι:=ι) τ => scale ι • v) := by
    intro v
    exact ⟨(scale ι)⁻¹ • v,by simp only [smul_smul,mul_inv_cancel₀ (scale_ne_zero (ι:=ι)),one_smul]⟩
  have hd := hs.denseRange.comp (dense_algebraArray (ι:=ι) τ)
    (continuous_const_smul (scale ι))
  apply hd.mono
  rintro y ⟨X,rfl⟩
  exact ⟨X,representation_vacuum τ X⟩
noncomputable def unitary [Nonempty ι] :=
  VectorGNS.equivalence (A:=CStarMatrix ι ι A) (H:=ArraySpace (ι:=ι) τ)
    (trace (ι:=ι) τ) (representation (ι:=ι) τ) (vacuum (ι:=ι) τ)
    (trace_vector (ι:=ι) τ) (dense_vacuumOrbit (ι:=ι) τ)
lemma unitary_algebraVector [Nonempty ι] (X : CStarMatrix ι ι A) :
    unitary (ι:=ι) τ (TracialGNS.algebraVector (trace (ι:=ι) τ) X)=scale ι • algebraArray τ X := by
  rw [unitary,VectorGNS.equivalence_algebraVector,representation_vacuum]
lemma unitary_intertwines [Nonempty ι] (X : CStarMatrix ι ι A)
    (v : (trace (ι:=ι) τ).GNS) :
    unitary (ι:=ι) τ ((trace (ι:=ι) τ).gnsStarAlgHom X v)=
      representation τ X (unitary (ι:=ι) τ v) :=
  VectorGNS.equivalence_intertwines _ _ _ _ _ _ _
lemma unitary_conjugates [Nonempty ι] (X : CStarMatrix ι ι A) :
    (unitary (ι:=ι) τ).conjStarAlgEquiv ((trace (ι:=ι) τ).gnsStarAlgHom X)=representation τ X :=
  VectorGNS.equivalence_conjugates _ _ _ _ _ _
end Kadison.MatrixGNS
end
end
end
end OAI
-- UnitaryCommuteNorm
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison.UnitaryTransport
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (U : H ≃ₗᵢ[ℂ] K)
lemma conjugate_inverse (T : K →L[ℂ] K) :
    U.conjStarAlgEquiv (U.symm.conjStarAlgEquiv T)=T := by
  ext v
  simp
lemma conjugate_commutator (T : K →L[ℂ] K) (a : H →L[ℂ] H) :
    U.conjStarAlgEquiv (U.symm.conjStarAlgEquiv T*a-a*U.symm.conjStarAlgEquiv T)=
      T*U.conjStarAlgEquiv a-U.conjStarAlgEquiv a*T := by
  rw [map_sub,map_mul,map_mul,conjugate_inverse]
lemma commutator_norm (T : K →L[ℂ] K) (a : H →L[ℂ] H) :
    ‖U.symm.conjStarAlgEquiv T*a-a*U.symm.conjStarAlgEquiv T‖=
      ‖T*U.conjStarAlgEquiv a-U.conjStarAlgEquiv a*T‖ := by
  have : StarHomClass ((H →L[ℂ] H) ≃⋆ₐ[ℂ] (K →L[ℂ] K))
      (H →L[ℂ] H) (K →L[ℂ] K) :=
    ⟨fun equivalence => equivalence.map_star'⟩
  rw [←conjugate_commutator,
    StarAlgEquiv.norm_map (A := H →L[ℂ] H) (B := K →L[ℂ] K) U.conjStarAlgEquiv]
lemma commutes_iff (T : K →L[ℂ] K) (a : H →L[ℂ] H) :
    U.symm.conjStarAlgEquiv T*a=a*U.symm.conjStarAlgEquiv T ↔
      T*U.conjStarAlgEquiv a=U.conjStarAlgEquiv a*T := by
  constructor
  · intro h
    simpa only [map_mul,conjugate_inverse] using congrArg U.conjStarAlgEquiv h
  · intro h
    apply U.conjStarAlgEquiv.injective
    change U.conjStarAlgEquiv (U.symm.conjStarAlgEquiv T*a)=
      U.conjStarAlgEquiv (a*U.symm.conjStarAlgEquiv T)
    simpa only [map_mul,conjugate_inverse] using h
lemma commutator_norm_of_conjugates (T b : K →L[ℂ] K) (a : H →L[ℂ] H)
    (h : U.conjStarAlgEquiv a=b) :
    ‖U.symm.conjStarAlgEquiv T*a-a*U.symm.conjStarAlgEquiv T‖=‖T*b-b*T‖ := by
  rw [commutator_norm,h]
lemma commutes_of_conjugates (T b : K →L[ℂ] K) (a : H →L[ℂ] H)
    (h : U.conjStarAlgEquiv a=b) (hc : T*b=b*T) :
    U.symm.conjStarAlgEquiv T*a=a*U.symm.conjStarAlgEquiv T := by
  rw [commutes_iff,h]
  exact hc
end Kadison.UnitaryTransport
end
end
end
end OAI
-- MatrixGNSCornerBound
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace ComplexOrder
namespace Kadison.OperatorAmplification
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type) [Fintype ι] [Nonempty ι] (i₀ : ι) (M Q : VonNeumannAlgebra H) (hQM : Q≤M)
local instance : DecidableEq ι := Classical.decEq ι
variable (τ : M →ₚ[ℂ] ℂ)
def matrixGNSOperator (T : SumSpace (H:=τ.GNS) ι →L[ℂ] SumSpace (H:=τ.GNS) ι) :
    (MatrixGNS.trace (ι:=ι) τ).GNS →L[ℂ] (MatrixGNS.trace (ι:=ι) τ).GNS :=
  (MatrixGNS.unitary (ι:=ι) τ).symm.conjStarAlgEquiv
    (diagonal (H:=SumSpace (H:=τ.GNS) ι) ι T)
lemma matrixGNSOperator_commutator_norm
    (T : SumSpace (H:=τ.GNS) ι →L[ℂ] SumSpace (H:=τ.GNS) ι)
    (X : CStarMatrix ι ι M) :
    ‖matrixGNSOperator ι M τ T*(MatrixGNS.trace (ι:=ι) τ).gnsStarAlgHom X-
      (MatrixGNS.trace (ι:=ι) τ).gnsStarAlgHom X*matrixGNSOperator ι M τ T‖=
    ‖diagonal (H:=SumSpace (H:=τ.GNS) ι) ι T*MatrixGNS.representation τ X-
      MatrixGNS.representation τ X*diagonal (H:=SumSpace (H:=τ.GNS) ι) ι T‖ := by
  exact UnitaryTransport.commutator_norm_of_conjugates (MatrixGNS.unitary (ι:=ι) τ)
    (diagonal (H:=SumSpace (H:=τ.GNS) ι) ι T) (MatrixGNS.representation τ X)
    ((MatrixGNS.trace (ι:=ι) τ).gnsStarAlgHom X) (MatrixGNS.unitary_conjugates τ X)
lemma matrixGNSOperator_commutes
    (T : SumSpace (H:=τ.GNS) ι →L[ℂ] SumSpace (H:=τ.GNS) ι)
    (hT : ∀ q : Q,T*diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom (NormalSubalgebra.inclusion M Q hQM q))=
      diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom (NormalSubalgebra.inclusion M Q hQM q))*T)
    (X : matrixVonNeumann ι i₀ Q) :
    matrixGNSOperator ι M τ T*(MatrixGNS.trace (ι:=ι) τ).gnsStarAlgHom (matrixInclusion ι i₀ M Q hQM X)=
      (MatrixGNS.trace (ι:=ι) τ).gnsStarAlgHom (matrixInclusion ι i₀ M Q hQM X)*matrixGNSOperator ι M τ T := by
  apply UnitaryTransport.commutes_of_conjugates (MatrixGNS.unitary (ι:=ι) τ)
    (diagonal (H:=SumSpace (H:=τ.GNS) ι) ι T)
    (MatrixGNS.representation τ (matrixInclusion ι i₀ M Q hQM X))
    ((MatrixGNS.trace (ι:=ι) τ).gnsStarAlgHom (matrixInclusion ι i₀ M Q hQM X))
    (MatrixGNS.unitary_conjugates τ (matrixInclusion ι i₀ M Q hQM X))
  exact matrixInclusion_commutes ι i₀ M Q hQM
    ((diagonal (H:=τ.GNS) ι).comp τ.gnsStarAlgHom) T hT X
theorem matrixGNSOperator_small_corner (hQ : FactorCorner.IsFactor Q)
    (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (h1 : τ 1=1)
    (T : SumSpace (H:=τ.GNS) ι →L[ℂ] SumSpace (H:=τ.GNS) ι)
    (hTQ : ∀ q : Q,T*diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom (NormalSubalgebra.inclusion M Q hQM q))=
      diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom (NormalSubalgebra.inclusion M Q hQM q))*T)
    {c : ℝ} (hc : 0≤c)
    (hbound : ∀ a : M,‖T*diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)-
      diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)*T‖≤c*‖a‖)
    (f : matrixVonNeumann ι i₀ Q) (hf : IsStarProjection f)
    (htrace : MatrixGNS.trace (ι:=ι) τ (matrixInclusion ι i₀ M Q hQM f)≤(Fintype.card ι : ℂ)⁻¹)
    (X : CStarMatrix ι ι M) (hX : matrixInclusion ι i₀ M Q hQM f*X*matrixInclusion ι i₀ M Q hQM f=X) :
    ‖matrixGNSOperator ι M τ T*(MatrixGNS.trace (ι:=ι) τ).gnsStarAlgHom X-
      (MatrixGNS.trace (ι:=ι) τ).gnsStarAlgHom X*matrixGNSOperator ι M τ T‖≤c*‖X‖ := by
  apply (matrixGNSOperator_commutator_norm ι M τ T X).le.trans
  rw [matrixTrace_restrict] at htrace
  exact matrix_small_corner_bound ι i₀ M Q hQM hQ (NormalSubalgebra.trace M Q hQM τ)
    (NormalSubalgebra.tracial M Q hQM τ hτ) (NormalSubalgebra.faithful M Q hQM τ hfaith)
    (NormalSubalgebra.one M Q hQM τ h1) ((diagonal (H:=τ.GNS) ι).comp τ.gnsStarAlgHom)
    T hTQ hc hbound f hf htrace X hX
end Kadison.OperatorAmplification
end
end
end
end OAI
-- MatrixGNSRealCorner
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace ComplexOrder
namespace Kadison
lemma positive_re_le_nat_inv {z : ℂ} (hz : 0≤z) (n : ℕ)
    (h : z.re≤(n:ℝ)⁻¹) : z≤(n:ℂ)⁻¹ := by
  rw [show (n:ℂ)=((n:ℝ):ℂ) by simp,←Complex.ofReal_inv]
  exact ⟨h,hz.2.symm⟩
namespace OperatorAmplification
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type) [Fintype ι] [Nonempty ι] (i₀ : ι) (M Q : VonNeumannAlgebra H) (hQM : Q≤M)
local instance : DecidableEq ι := Classical.decEq ι
variable (τ : M →ₚ[ℂ] ℂ)
theorem matrixGNSOperator_small_real_corner (hQ : FactorCorner.IsFactor Q)
    (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (h1 : τ 1=1)
    (T : SumSpace (H:=τ.GNS) ι →L[ℂ] SumSpace (H:=τ.GNS) ι)
    (hTQ : ∀ q : Q,T*diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom (NormalSubalgebra.inclusion M Q hQM q))=
      diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom (NormalSubalgebra.inclusion M Q hQM q))*T)
    {c : ℝ} (hc : 0≤c)
    (hbound : ∀ a : M,‖T*diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)-
      diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)*T‖≤c*‖a‖)
    (f : matrixVonNeumann ι i₀ Q) (hf : IsStarProjection f)
    (htrace : (MatrixGNS.trace (ι:=ι) τ (matrixInclusion ι i₀ M Q hQM f)).re≤(Fintype.card ι : ℝ)⁻¹)
    (X : CStarMatrix ι ι M) (hX : matrixInclusion ι i₀ M Q hQM f*X*matrixInclusion ι i₀ M Q hQM f=X) :
    ‖matrixGNSOperator ι M τ T*(MatrixGNS.trace (ι:=ι) τ).gnsStarAlgHom X-
      (MatrixGNS.trace (ι:=ι) τ).gnsStarAlgHom X*matrixGNSOperator ι M τ T‖≤c*‖X‖ := by
  apply matrixGNSOperator_small_corner ι i₀ M Q hQM τ hQ hτ hfaith h1 T hTQ hc hbound f hf _ X hX
  exact positive_re_le_nat_inv
    ((MatrixGNS.trace (ι:=ι) τ).map_nonneg ((hf.map (matrixInclusion ι i₀ M Q hQM)).nonneg))
    (Fintype.card ι) htrace
end OperatorAmplification
end Kadison
end
end
end
end OAI
-- FreeMoments
namespace OAI
noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
open scoped InnerProductSpace
open scoped TensorProduct
open scoped TensorProduct InnerProductSpace Topology
open UniformSpace Completion Filter
open scoped TensorProduct
open UniformSpace Completion
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Kadison.FreeMoments
open scoped Classical
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
variable {ι : Type*} (S : ι → StarSubalgebra ℂ A) (τ : A →ₗ[ℂ] ℂ)
structure Letter where
  color : ι
  val : A
  mem : val ∈ S color
  centered : τ val = 0
variable {S τ}
def word (w : List (Letter S τ)) : A := (w.map Letter.val).prod
def Reduced (w : List (Letter S τ)) : Prop :=
  w.IsChain (fun a b => a.color ≠ b.color)
def Free (S : ι → StarSubalgebra ℂ A) (τ : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ w : List (Letter S τ), Reduced w → w ≠ [] → τ (word w) = 0
@[simp] lemma word_nil : word ([] : List (Letter S τ)) = 1 := rfl
@[simp] lemma word_cons (a : Letter S τ) (w : List (Letter S τ)) :
    word (a :: w) = a.val * word w := rfl
@[simp] lemma word_append (w z : List (Letter S τ)) :
    word (w ++ z) = word w * word z := by simp [word, List.prod_append]
@[simp] lemma reduced_nil : Reduced ([] : List (Letter S τ)) := List.isChain_nil
@[simp] lemma reduced_singleton (a : Letter S τ) : Reduced [a] := List.IsChain.singleton a
lemma Reduced.tail {a : Letter S τ} {w : List (Letter S τ)}
    (h : Reduced (a :: w)) : Reduced w := List.IsChain.tail h
variable (hstar : ∀ a : A, τ (star a) = star (τ a))
def Letter.conj (a : Letter S τ) : Letter S τ where
  color := a.color
  val := star a.val
  mem := star_mem a.mem
  centered := by rw [hstar, a.centered, star_zero]
@[simp] lemma star_color (a : Letter S τ) : (a.conj hstar).color = a.color := rfl
@[simp] lemma star_val (a : Letter S τ) : (a.conj hstar).val = star a.val := rfl
def reverseStar (w : List (Letter S τ)) : List (Letter S τ) :=
  (w.map (Letter.conj hstar)).reverse
@[simp] lemma word_reverseStar (w : List (Letter S τ)) :
    word (reverseStar hstar w) = star (word w) := by
  induction w with
  | nil => simp [reverseStar]
  | cons a w ih =>
    rw [show reverseStar hstar (a :: w) = reverseStar hstar w ++ [a.conj hstar] by
      simp only [reverseStar, List.map_cons, List.reverse_cons]]
    simp [ih, star_mul]
lemma Reduced.reverseStar {w : List (Letter S τ)} (h : Reduced w) :
    Reduced (reverseStar hstar w) := by
  apply List.isChain_reverse.mpr
  apply (List.isChain_map _).mpr
  exact h.imp (fun _ _ hab => hab.symm)
lemma reduced_join {a b : Letter S τ} {w z : List (Letter S τ)}
    (hw : Reduced (a :: w)) (hz : Reduced (b :: z)) (hab : a.color ≠ b.color) :
    Reduced (reverseStar hstar (a :: w) ++ b :: z) := by
  apply (Reduced.reverseStar hstar hw).append hz
  intro x hx y hy
  simp only [List.head?_cons, Option.mem_some_iff] at hy
  subst y
  have hx' : x = a.conj hstar := by
    exact (by simpa [reverseStar, List.getLast?_reverse] using hx : _ = x).symm
  subst x
  exact hab
include hstar in
lemma gram_different_head (hfree : Free S τ) {a b : Letter S τ}
    {w z : List (Letter S τ)} (hw : Reduced (a :: w)) (hz : Reduced (b :: z))
    (hab : a.color ≠ b.color) :
    τ (star (word (a :: w)) * word (b :: z)) = 0 := by
  have h := hfree (reverseStar hstar (a :: w) ++ b :: z)
    (reduced_join hstar hw hz hab) (by simp)
  simpa using h
variable (h1 : τ 1 = 1)
def centeredPair (a b : Letter S τ) (hab : a.color = b.color) : Letter S τ where
  color := a.color
  val := star a.val * b.val - τ (star a.val * b.val) • (1 : A)
  mem := sub_mem
    (mul_mem (star_mem a.mem) (by simpa [hab] using b.mem))
    (SMulMemClass.smul_mem _ (one_mem (S a.color)))
  centered := by simp [map_sub, map_smul, h1]
lemma reduced_pair_join {a b : Letter S τ} {w z : List (Letter S τ)}
    (hw : Reduced (a :: w)) (hz : Reduced (b :: z)) (hab : a.color = b.color) :
    Reduced (reverseStar hstar w ++ centeredPair h1 a b hab :: z) := by
  have hz' : Reduced (centeredPair h1 a b hab :: z) := by
    apply hz.imp_head
    intro c hc
    exact hab ▸ hc
  apply (Reduced.reverseStar hstar hw.tail).append hz'
  intro x hx y hy
  simp only [List.head?_cons, Option.mem_some_iff] at hy
  subst y
  cases w with
  | nil => simp [reverseStar] at hx
  | cons c w =>
    have hx' : x = c.conj hstar := by
      exact (by simpa [reverseStar, List.getLast?_reverse] using hx : _ = x).symm
    subst x
    exact hw.rel.symm
include hstar h1 in
lemma gram_same_head (hfree : Free S τ) {a b : Letter S τ}
    {w z : List (Letter S τ)} (hw : Reduced (a :: w)) (hz : Reduced (b :: z))
    (hab : a.color = b.color) :
    τ (star (word (a :: w)) * word (b :: z)) =
      τ (star a.val * b.val) * τ (star (word w) * word z) := by
  have h := hfree (reverseStar hstar w ++ centeredPair h1 a b hab :: z)
    (reduced_pair_join hstar h1 hw hz hab) (by simp)
  have hid : star (word w) * (star a.val * b.val - τ (star a.val * b.val) • (1 : A)) * word z =
      star (word (a :: w)) * word (b :: z) -
        τ (star a.val * b.val) • (star (word w) * word z) := by
    simp only [word_cons, star_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, mul_assoc]
  simp only [word_append, word_reverseStar, word_cons, centeredPair] at h
  rw [← mul_assoc, hid, map_sub, map_smul] at h
  exact sub_eq_zero.mp h
def gram : List (Letter S τ) → List (Letter S τ) → ℂ
  | [], [] => 1
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | a :: w, b :: z => if a.color = b.color then τ (star a.val * b.val) * gram w z else 0
include hstar h1 in
theorem gram_word (hfree : Free S τ) (w z : List (Letter S τ))
    (hw : Reduced w) (hz : Reduced z) :
    τ (star (word w) * word z) = gram w z := by
  classical
  induction w generalizing z with
  | nil =>
    cases z with
    | nil => simpa [gram] using h1
    | cons b z => simpa [gram] using hfree (b :: z) hz (by simp)
  | cons a w ih =>
    cases z with
    | nil =>
      rw [word_nil, mul_one, hstar, hfree (a :: w) hw (by simp)]
      simp only [star_zero, gram]
    | cons b z =>
      by_cases hab : a.color = b.color
      · rw [gram, if_pos hab, gram_same_head hstar h1 hfree hw hz hab,
          ih z hw.tail hz.tail]
      · rw [gram, if_neg hab, gram_different_head hstar hfree hw hz hab]
lemma gram_zero_of_colors_ne (w z : List (Letter S τ))
    (h : w.map Letter.color ≠ z.map Letter.color) : gram w z = 0 := by
  induction w generalizing z with
  | nil => cases z <;> simp_all [gram]
  | cons a w ih =>
    cases z with
    | nil => rfl
    | cons b z =>
      by_cases hab : a.color = b.color
      · rw [gram, if_pos hab]
        have ht : w.map Letter.color ≠ z.map Letter.color := by
          intro ht
          exact h (by simp [hab, ht])
        rw [ih z ht, mul_zero]
      · simp only [gram, if_neg hab]
lemma gram_ofFn {n : ℕ} (v w : Fin n → Letter S τ)
    (hc : ∀ i, (v i).color = (w i).color) :
    gram (List.ofFn v) (List.ofFn w) = ∏ i, τ (star (v i).val * (w i).val) := by
  induction n with
  | zero => simp [gram]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, gram, if_pos (hc 0),
      ih (fun i => v i.succ) (fun i => w i.succ) (fun i => hc i.succ), Fin.prod_univ_succ]
include hstar h1 in
lemma reduced_word_orthogonal (hfree : Free S τ) (w z : List (Letter S τ))
    (hw : Reduced w) (hz : Reduced z) (hc : w.map Letter.color ≠ z.map Letter.color) :
    τ (star (word w) * word z) = 0 := by
  rw [gram_word hstar h1 hfree w z hw hz, gram_zero_of_colors_ne w z hc]
include hstar h1 in
lemma reduced_word_inner {n : ℕ} (hfree : Free S τ) (v w : Fin n → Letter S τ)
    (hv : Reduced (List.ofFn v)) (hw : Reduced (List.ofFn w))
    (hc : ∀ i, (v i).color = (w i).color) :
    τ (star (word (List.ofFn v)) * word (List.ofFn w)) =
      ∏ i, τ (star (v i).val * (w i).val) := by
  rw [gram_word hstar h1 hfree _ _ hv hw, gram_ofFn v w hc]
def centerLetter (i : ι) (a : A) (ha : a ∈ S i) : Letter S τ where
  color := i
  val := a - τ a • (1 : A)
  mem := sub_mem ha (SMulMemClass.smul_mem _ (one_mem (S i)))
  centered := by simp [map_sub, map_smul, h1]
def wordSpan (S : ι → StarSubalgebra ℂ A) (τ : A →ₗ[ℂ] ℂ) : Submodule ℂ A :=
  Submodule.span ℂ {a | ∃ w : List (Letter S τ), Reduced w ∧ word w = a}
lemma word_mem_span {w : List (Letter S τ)} (hw : Reduced w) :
    word w ∈ wordSpan S τ := Submodule.subset_span ⟨w, hw, rfl⟩
lemma one_mem_wordSpan : (1 : A) ∈ wordSpan S τ :=
  word_mem_span (w := []) reduced_nil
include h1 in
lemma generator_mem_wordSpan (i : ι) (a : A) (ha : a ∈ S i) : a ∈ wordSpan S τ := by
  have hc := word_mem_span (reduced_singleton (centerLetter h1 i a ha))
  have hs := (wordSpan S τ).smul_mem (τ a) one_mem_wordSpan
  have hd : word [centerLetter h1 i a ha] + τ a • (1 : A) = a := by
    simp [centerLetter]
  rw [← hd]
  exact (wordSpan S τ).add_mem hc hs
include h1 in
lemma generator_mul_word (i : ι) (a : A) (ha : a ∈ S i)
    (w : List (Letter S τ)) (hw : Reduced w) : a * word w ∈ wordSpan S τ := by
  cases w with
  | nil => simpa using generator_mem_wordSpan h1 i a ha
  | cons b w =>
    by_cases hc : i = b.color
    · have hab : a * b.val ∈ S i := mul_mem ha (by simpa [hc] using b.mem)
      let c := centerLetter h1 i (a * b.val) hab
      have hw' : Reduced (c :: w) := by
        apply hw.imp_head
        intro z hz
        change i ≠ z.color
        simpa [hc] using hz
      have hmem := (wordSpan S τ).add_mem (word_mem_span hw')
        ((wordSpan S τ).smul_mem (τ (a * b.val)) (word_mem_span hw.tail))
      have heq : word (c :: w) + τ (a * b.val) • word w = a * word (b :: w) := by
        simp only [word_cons, c, centerLetter, sub_mul, smul_mul_assoc, one_mul, mul_assoc]
        exact sub_add_cancel _ _
      rwa [heq] at hmem
    · let c := centerLetter h1 i a ha
      have hw' : Reduced (c :: b :: w) := List.isChain_cons_cons.mpr ⟨hc, hw⟩
      have hmem := (wordSpan S τ).add_mem (word_mem_span hw')
        ((wordSpan S τ).smul_mem (τ a) (word_mem_span hw))
      have heq : word (c :: b :: w) + τ a • word (b :: w) = a * word (b :: w) := by
        change (a - τ a • (1 : A)) * word (b :: w) + τ a • word (b :: w) = _
        simp only [sub_mul, smul_mul_assoc, one_mul, sub_add_cancel]
      rwa [heq] at hmem
include h1 in
lemma generator_mul_span (i : ι) (a : A) (ha : a ∈ S i)
    {b : A} (hb : b ∈ wordSpan S τ) : a * b ∈ wordSpan S τ := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨w, hw, rfl⟩ := hb
    exact generator_mul_word h1 i a ha w hw
  | zero => simp only [mul_zero, Submodule.zero_mem]
  | add b c _ _ hb hc => simpa only [mul_add] using (wordSpan S τ).add_mem hb hc
  | smul z b _ hb => simpa only [mul_smul_comm] using (wordSpan S τ).smul_mem z hb
include h1 in
lemma word_mul_span (w : List (Letter S τ)) {b : A} (hb : b ∈ wordSpan S τ) :
    word w * b ∈ wordSpan S τ := by
  induction w with
  | nil => simpa using hb
  | cons a w ih =>
    simpa only [word_cons, mul_assoc] using generator_mul_span h1 a.color a.val a.mem ih
include h1 in
lemma mul_mem_wordSpan {a b : A} (ha : a ∈ wordSpan S τ) (hb : b ∈ wordSpan S τ) :
    a * b ∈ wordSpan S τ := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w, _, rfl⟩ := ha
    exact word_mul_span h1 w hb
  | zero => simp only [zero_mul, Submodule.zero_mem]
  | add a c _ _ ha hc => simpa only [add_mul] using (wordSpan S τ).add_mem ha hc
  | smul z a _ ha => simpa only [smul_mul_assoc] using (wordSpan S τ).smul_mem z ha
include hstar in
lemma star_mem_wordSpan {a : A} (ha : a ∈ wordSpan S τ) : star a ∈ wordSpan S τ := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w, hw, rfl⟩ := ha
    rw [← word_reverseStar hstar]
    exact word_mem_span (Reduced.reverseStar hstar hw)
  | zero => simp only [star_zero, Submodule.zero_mem]
  | add a c _ _ ha hc => simpa only [star_add] using (wordSpan S τ).add_mem ha hc
  | smul z a _ ha => simpa only [star_smul] using (wordSpan S τ).smul_mem (star z) ha
variable (S) in
def reducedAlgebra : StarSubalgebra ℂ A where
  carrier := wordSpan S τ
  zero_mem' := (wordSpan S τ).zero_mem
  add_mem' := (wordSpan S τ).add_mem
  one_mem' := one_mem_wordSpan
  mul_mem' := mul_mem_wordSpan h1
  algebraMap_mem' z := by
    change algebraMap ℂ A z ∈ wordSpan S τ
    rw [Algebra.algebraMap_eq_smul_one]
    exact (wordSpan S τ).smul_mem z one_mem_wordSpan
  star_mem' := star_mem_wordSpan hstar
include hstar h1 in
lemma generator_le_reducedAlgebra (i : ι) : S i ≤ reducedAlgebra S hstar h1 :=
  fun a ha => generator_mem_wordSpan h1 i a ha
lemma reducedAlgebra_eq_iSup : reducedAlgebra S hstar h1 = ⨆ i, S i := by
  apply le_antisymm
  · intro a ha
    change a ∈ wordSpan S τ at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨w, hw, rfl⟩ := ha
      clear hw
      induction w with
      | nil => exact one_mem _
      | cons b w ih =>
        exact mul_mem ((le_iSup S b.color) b.mem) ih
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul z a _ ha => exact SMulMemClass.smul_mem z ha
  · exact iSup_le (fun i => generator_le_reducedAlgebra (S := S) (hstar := hstar) (h1 := h1) i)
end Kadison.FreeMoments
end
end OAI
-- CStarContractiveLifts
namespace OAI
noncomputable section
section
noncomputable section
open scoped CStarAlgebra
namespace Kadison.CStarContractiveLifts
def radial (t : ℝ) : ℝ := (Real.sqrt (max 1 |t|))⁻¹
lemma radial_continuous : Continuous radial := by
  unfold radial
  exact (continuous_const.max continuous_abs).sqrt.inv₀ (fun t =>
    ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 |t|))))
lemma radial_eq_one {t : ℝ} (ht : |t|≤1) : radial t=1 := by
  simp only [radial,max_eq_left ht,Real.sqrt_one,inv_one]
lemma radial_square (t : ℝ) : radial t*radial t=(max 1 |t|)⁻¹ := by
  rw [radial,←mul_inv,←pow_two,Real.sq_sqrt (zero_le_one.trans (le_max_left 1 |t|))]
lemma radial_bound (t : ℝ) : ‖radial t * t * radial t‖≤1 := by
  have hd : 0 < max 1 |t| := lt_of_lt_of_le zero_lt_one (le_max_left 1 |t|)
  rw [show radial t*t*radial t=t*(radial t*radial t) by ring,radial_square,
    Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos hd,←div_eq_mul_inv]
  exact (div_le_one hd).mpr (le_max_right 1 |t|)
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
def clip (a : A) : A := a*cfc radial (star a*a)
lemma clip_norm_le (a : A) : ‖clip a‖≤1 := by
  have hs : IsSelfAdjoint (star a*a) := IsSelfAdjoint.star_mul_self a
  have hk : IsSelfAdjoint (cfc radial (star a*a)) := cfc_predicate _ _
  have he : star (clip a)*clip a=cfc (fun t : ℝ => radial t*t*radial t) (star a*a) := by
    rw [clip,star_mul,hk.star_eq]
    calc
      _=cfc radial (star a*a)*(star a*a)*cfc radial (star a*a) := by noncomm_ring
      _=cfc radial (star a*a)*cfc (fun t : ℝ => t) (star a*a)*cfc radial (star a*a) := by
        rw [cfc_id' ℝ _ hs]
      _=_ := by
        rw [←cfc_mul radial (fun t : ℝ => t) _ radial_continuous.continuousOn continuous_id.continuousOn,
          ←cfc_mul (fun t : ℝ => radial t*t) radial _
            (radial_continuous.mul continuous_id).continuousOn radial_continuous.continuousOn]
  have hn : ‖star (clip a)*clip a‖≤1 := by
    rw [he]
    exact norm_cfc_le zero_le_one (fun t _ => radial_bound t)
  rw [CStarRing.norm_star_mul_self] at hn
  nlinarith [norm_nonneg (clip a)]
lemma clip_fix {a : A} (ha : ‖a‖≤1) : clip a=a := by
  nontriviality A
  have hn : ‖star a*a‖≤1 := by rw [CStarRing.norm_star_mul_self]; nlinarith [norm_nonneg a]
  have he : cfc radial (star a*a)=1 := by
    rw [cfc_congr (g := fun _ : ℝ => 1) (fun t ht =>
      radial_eq_one ((show |t|≤‖star a*a‖ from spectrum.norm_le_norm_of_mem ht).trans hn)),
      cfc_const_one ℝ _ (IsSelfAdjoint.star_mul_self a)]
  rw [clip,he,mul_one]
lemma map_clip (φ : A →⋆ₐ[ℂ] B) (a : A) : φ (clip a)=clip (φ a) := by
  rw [clip,map_mul,φ.map_cfc radial (star a*a) radial_continuous.continuousOn
    (by fun_prop) (IsSelfAdjoint.star_mul_self a)
    ((IsSelfAdjoint.star_mul_self a).map φ),map_mul,map_star]
  rfl
theorem contraction (φ : A →⋆ₐ[ℂ] B) {b : B} (hb : ‖b‖≤1)
    (hr : b∈Set.range φ) : ∃ a : A, ‖a‖≤1 ∧ φ a=b := by
  obtain ⟨a,rfl⟩ := hr
  exact ⟨clip a,clip_norm_le a,by rw [map_clip,clip_fix hb]⟩
theorem norm_lift (φ : A →⋆ₐ[ℂ] B) {b : B} (hr : b∈Set.range φ) :
    ∃ a : A, ‖a‖≤‖b‖ ∧ φ a=b := by
  by_cases hb : b=0
  · exact ⟨0,by simp [hb],by simp [hb]⟩
  have hn : ‖b‖≠0 := norm_ne_zero_iff.mpr hb
  obtain ⟨y,hy⟩ := hr
  let z : ℂ := (‖b‖⁻¹:ℝ)
  have hz : ‖z • b‖≤1 := by
    rw [norm_smul,show ‖z‖=‖b‖⁻¹ by simp [z],
      inv_mul_cancel₀ hn]
  obtain ⟨x,hx,hex⟩ := contraction φ hz ⟨z • y,by rw [map_smul,hy]⟩
  refine ⟨(‖b‖:ℂ) • x,?_,?_⟩
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg b)]
    exact (mul_le_mul_of_nonneg_left hx (norm_nonneg b)).trans_eq (mul_one _)
  · rw [map_smul,hex,smul_smul]
    have he : (‖b‖:ℂ)*z=1 := by
      simp only [z,←Complex.ofReal_mul,mul_inv_cancel₀ hn,Complex.ofReal_one]
    rw [he,one_smul]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma operator_norm_lift (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {T : H →L[ℂ] H}
    (hT : T∈Set.range φ) : ∃ a : A, ‖a‖≤‖T‖ ∧ φ a=T := norm_lift φ hT
end Kadison.CStarContractiveLifts
end
end
end
end OAI
-- TracialSequenceCompression
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace BoundedContinuousFunction ComplexOrder
open Filter UniformSpace Completion
namespace Kadison.TracialSequence
open TracialGNS HilbertSequence ReducingRepresentation
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
lemma vector_const (a : A) : vector τ ω (BoundedContinuousFunction.const ℕ a)=
    constant ω τ.GNS (algebraVector τ a) := by
  rw [constant_apply]
  change (vectorPre τ ω _ : Space ω τ.GNS)=(constantPre ω τ.GNS _ : Space ω τ.GNS)
  congr 1
lemma constant_mem (x : τ.GNS) : constant ω τ.GNS x∈boundedSubspace τ ω := by
  refine (algebraVector_dense τ).induction_on
    (p := fun y => constant ω τ.GNS y∈boundedSubspace τ ω) x ?_ ?_
  · exact (Submodule.isClosed_topologicalClosure _).preimage (constant ω τ.GNS).continuous
  · intro a
    rw [←vector_const]
    exact vector_mem τ ω _
def constantIn : τ.GNS →ₗᵢ[ℂ] boundedSubspace τ ω where
  toFun x := ⟨constant ω τ.GNS x,constant_mem τ ω x⟩
  map_add' := by intro x y; apply Subtype.ext; exact map_add (constant ω τ.GNS) x y
  map_smul' := by intro r x; apply Subtype.ext; exact map_smul (constant ω τ.GNS) r x
  norm_map' := (constant ω τ.GNS).norm_map
@[simp] lemma constantIn_coe (x : τ.GNS) : (constantIn τ ω x:Space ω τ.GNS)=constant ω τ.GNS x := rfl
def compressed (S : τ.GNS →L[ℂ] τ.GNS) : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω :=
  compression (boundedSubspace τ ω) (act ω (BoundedContinuousFunction.const ℕ S))
lemma norm_compressed_le (S : τ.GNS →L[ℂ] τ.GNS) : ‖compressed τ ω S‖≤‖S‖ := by
  exact (norm_compression_le _ _).trans (le_of_eq (norm_act_constant ω S))
lemma compressed_constant (S : τ.GNS →L[ℂ] τ.GNS) (x : τ.GNS) :
    compressed τ ω S (constantIn τ ω x)=constantIn τ ω (S x) := by
  change (boundedSubspace τ ω).orthogonalProjectionOnto
    (act ω (BoundedContinuousFunction.const ℕ S) (constant ω τ.GNS x))=_
  rw [act_constant]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (constantIn τ ω (S x))
lemma leftFamily_const (a : A) : leftFamily τ (BoundedContinuousFunction.const ℕ a)=
    BoundedContinuousFunction.const ℕ (τ.gnsStarAlgHom a) := rfl
lemma leftRestricted_constant (a : A) (x : τ.GNS) :
    leftRestricted τ ω (BoundedContinuousFunction.const ℕ a) (constantIn τ ω x)=
      constantIn τ ω (τ.gnsStarAlgHom a x) := by
  apply Subtype.ext
  change act ω (leftFamily τ (BoundedContinuousFunction.const ℕ a)) (constant ω τ.GNS x)=_
  rw [leftFamily_const,act_constant]
  rfl
lemma leftRestricted_eq_zero_iff (hτ : ∀ a b : A, τ (a*b)=τ (b*a)) (a : ℕ →ᵇ A) :
    leftRestricted τ ω a=0 ↔ vector τ ω a=0 := by
  constructor
  · intro h
    let v : boundedSubspace τ ω := ⟨vector τ ω 1,vector_mem τ ω 1⟩
    have he := congrArg (fun T : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω =>
      (T v:Space ω τ.GNS)) h
    change leftHom τ ω a (vector τ ω 1)=0 at he
    simpa only [leftHom_vector,mul_one] using he
  · exact left_null τ ω hτ
lemma commutator_bound (S : τ.GNS →L[ℂ] τ.GNS) (a : ℕ →ᵇ A) (c : ℝ)
    (hc : ∀ i, ‖S*τ.gnsStarAlgHom (a i)-τ.gnsStarAlgHom (a i)*S‖≤c) :
    ‖compressed τ ω S*leftRestricted τ ω a-leftRestricted τ ω a*compressed τ ω S‖≤c := by
  have hc0 : 0≤c := (norm_nonneg _).trans (hc 0)
  let T : ℕ →ᵇ (τ.GNS →L[ℂ] τ.GNS) :=
    BoundedContinuousFunction.const ℕ S*leftFamily τ a-leftFamily τ a*BoundedContinuousFunction.const ℕ S
  have hT : ‖T‖≤c := (BoundedContinuousFunction.norm_le hc0).mpr hc
  have hid : act ω T=act ω (BoundedContinuousFunction.const ℕ S)*leftHom τ ω a-
      leftHom τ ω a*act ω (BoundedContinuousFunction.const ℕ S) := by
    change actionHom ω (_*_ - _*_) = _
    rw [map_sub,map_mul,map_mul]
    rfl
  calc
    _ ≤ ‖act ω (BoundedContinuousFunction.const ℕ S)*leftHom τ ω a-
        leftHom τ ω a*act ω (BoundedContinuousFunction.const ℕ S)‖ :=
      norm_commutator_compression_le (leftHom τ ω) (boundedSubspace τ ω)
        (leftHom_preserves τ ω) _ a
    _ = ‖act ω T‖ := congrArg norm hid.symm
    _ ≤ ‖T‖ := norm_act_le ω T
    _ ≤ c := hT
lemma commutator_zero (S : τ.GNS →L[ℂ] τ.GNS) (a : ℕ →ᵇ A)
    (ha : ∀ i, S*τ.gnsStarAlgHom (a i)=τ.gnsStarAlgHom (a i)*S) :
    compressed τ ω S*leftRestricted τ ω a=leftRestricted τ ω a*compressed τ ω S := by
  apply sub_eq_zero.mp
  exact (@norm_le_zero_iff (boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω) _ _).mp
    (commutator_bound τ ω S a 0 (fun i => by rw [ha i,sub_self,norm_zero]))
lemma norm_original_commutator_le (S : τ.GNS →L[ℂ] τ.GNS) (a : A) :
    ‖S*τ.gnsStarAlgHom a-τ.gnsStarAlgHom a*S‖≤
      ‖compressed τ ω S*leftRestricted τ ω (BoundedContinuousFunction.const ℕ a)-
        leftRestricted τ ω (BoundedContinuousFunction.const ℕ a)*compressed τ ω S‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg
    (compressed τ ω S*leftRestricted τ ω (BoundedContinuousFunction.const ℕ a)-
      leftRestricted τ ω (BoundedContinuousFunction.const ℕ a)*compressed τ ω S))
  intro x
  have h := (compressed τ ω S*leftRestricted τ ω (BoundedContinuousFunction.const ℕ a)-
    leftRestricted τ ω (BoundedContinuousFunction.const ℕ a)*compressed τ ω S).le_opNorm
      (constantIn τ ω x)
  simpa only [sub_apply,mul_apply_eq_comp,leftRestricted_constant,compressed_constant,
    ←map_sub,LinearIsometry.norm_map] using h
end Kadison.TracialSequence
end
end
end
end OAI
-- UltrafilterDiagonal
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology
open Filter
namespace Kadison.UltrafilterDiagonal
theorem depth {l : Filter ℕ} (hl : l≤atTop) (p : ℕ → ℕ → Prop)
    (hp : ∀ n, ∀ᶠ i in l, p n i) :
    ∃ d : ℕ → ℕ, Tendsto d l atTop ∧ ∀ i j, j<d i → p j i := by
  classical
  let d (i : ℕ) := Nat.findGreatest (fun n => ∀ j<n, p j i) i
  have hd (i : ℕ) : ∀ j<d i, p j i :=
    Nat.findGreatest_spec (P := fun n => ∀ j<n, p j i) (Nat.zero_le i) (by intro j hj; omega)
  refine ⟨d,?_,hd⟩
  apply tendsto_atTop.2
  intro n
  have hn : ∀ᶠ i in l, ∀ j<n, p j i := by
    simpa only [Finset.mem_range] using
      (eventually_all_finset (Finset.range n)).mpr (fun j _ => hp j)
  filter_upwards [hn,hl (eventually_ge_atTop n)] with i hi hin
  exact Nat.le_findGreatest hin hi
lemma nonprincipal_le_atTop (ω : Ultrafilter ℕ) (hω : ∀ n, ω≠pure n) :
    (ω : Filter ℕ)≤atTop := by
  rcases ω.le_cofinite_or_eq_pure with h|⟨n,hn⟩
  · exact h.trans_eq Nat.cofinite_eq_atTop
  · exact (hω n hn).elim
end Kadison.UltrafilterDiagonal
end
end
end
end OAI
-- BoundedSequenceClosed
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace BoundedContinuousFunction
open Filter UniformSpace Completion
namespace Kadison.HilbertSequence
variable {A H : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (ω : Ultrafilter ℕ) (v : A →L[ℂ] H)
def mapPre (a : ℕ →ᵇ A) : Pre ω H :=
  ⟨BoundedContinuousFunction.comp v v.lipschitz a⟩
def mapVector (a : ℕ →ᵇ A) : Space ω H := (mapPre ω v a : Space ω H)
omit [InnerProductSpace ℂ H] in
@[simp] lemma seq_sub' (a b : Pre ω H) (i : ℕ) : (a-b).seq i=a.seq i-b.seq i := rfl
lemma norm_map_difference_tendsto (a b : ℕ →ᵇ A) :
    Tendsto (fun i => ‖v (a i)-v (b i)‖) (ω : Filter ℕ)
      (𝓝 ‖mapVector ω v a-mapVector ω v b‖) := by
  simpa only [mapVector,←Completion.coe_sub,Completion.norm_coe,seq_sub',mapPre,BoundedContinuousFunction.comp_apply] using
    tendsto_norm ω H (mapPre ω v a-mapPre ω v b)
theorem bounded_image_isClosed (hω : (ω : Filter ℕ)≤atTop)
    (K : Set A) (C : ℝ) (hK : ∀ a∈K, ‖a‖≤C) :
    IsClosed {x : Space ω H | ∃ a : ℕ →ᵇ A, (∀ i, a i∈K) ∧ mapVector ω v a=x} := by
  classical
  apply isClosed_of_closure_subset
  intro x hx
  let ε (n : ℕ) : ℝ := (1/2:ℝ)^n
  have hε (n : ℕ) : 0<ε n := pow_pos (by norm_num) n
  have hanti {j k : ℕ} (hjk : j≤k) : ε k≤ε j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk
  have hn (n : ℕ) : ∃ a : ℕ →ᵇ A, (∀ i, a i∈K) ∧ ‖mapVector ω v a-x‖<ε n := by
    obtain ⟨y,⟨a,ha,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp hx (ε n) (hε n)
    exact ⟨a,ha,by simpa only [dist_eq_norm,norm_sub_rev] using hy⟩
  choose f hf he using hn
  have hpair (j k : ℕ) (hjk : j≤k) :
      ∀ᶠ i in (ω : Filter ℕ), ‖v (f j i)-v (f k i)‖≤3*ε j := by
    have hlt : ‖mapVector ω v (f j)-mapVector ω v (f k)‖<3*ε j := by
      have h := norm_sub_le_norm_sub_add_norm_sub (mapVector ω v (f j)) x (mapVector ω v (f k))
      rw [norm_sub_rev x] at h
      have hj := he j
      have hk := he k
      have hk' := hanti hjk
      have hp := hε j
      linarith
    exact (norm_map_difference_tendsto ω v (f j) (f k)).eventually (gt_mem_nhds hlt) |>.mono
      (fun _ hi => le_of_lt hi)
  let p (n i : ℕ) : Prop := ∀ j≤n, ∀ k≤n, j≤k → ‖v (f j i)-v (f k i)‖≤3*ε j
  have hp (n : ℕ) : ∀ᶠ i in (ω : Filter ℕ), p n i := by
    have hh : ∀ᶠ i in (ω : Filter ℕ), ∀ j∈Finset.range (n+1),
        ∀ k∈Finset.range (n+1), j≤k → ‖v (f j i)-v (f k i)‖≤3*ε j := by
      apply (eventually_all_finset (Finset.range (n+1))).mpr
      intro j _
      apply (eventually_all_finset (Finset.range (n+1))).mpr
      intro k _
      by_cases hjk : j≤k
      · exact (hpair j k hjk).mono (fun _ hi _ => hi)
      · exact Eventually.of_forall (fun _ hi => (hjk hi).elim)
    filter_upwards [hh] with i hi
    intro j hj k hk hjk
    exact hi j (Finset.mem_range.mpr (by omega)) k (Finset.mem_range.mpr (by omega)) hjk
  obtain ⟨d,hd,hreq⟩ := UltrafilterDiagonal.depth hω p hp
  let a : ℕ →ᵇ A := BoundedContinuousFunction.mkOfDiscrete (fun i => f (d i/2) i) (2*C)
    (fun i j => (dist_le_norm_add_norm _ _).trans (by
      have hi := hK _ (hf (d i/2) i)
      have hj := hK _ (hf (d j/2) j)
      linarith))
  have ha (i : ℕ) : a i∈K := hf (d i/2) i
  have hnorm (j : ℕ) : ‖mapVector ω v a-mapVector ω v (f j)‖≤3*ε j := by
    apply le_of_tendsto (norm_map_difference_tendsto ω v a (f j))
    filter_upwards [hd.eventually (eventually_ge_atTop (2*j+2))] with i hi
    have hleft : j≤d i/2 := by omega
    have hright : d i/2<d i := by omega
    have hh := hreq i (d i/2) hright j hleft (d i/2) (le_refl _) hleft
    simpa only [a,BoundedContinuousFunction.mkOfDiscrete_apply,norm_sub_rev] using hh
  have hnorm' (j : ℕ) : ‖mapVector ω v a-x‖≤4*ε j := by
    have h := norm_sub_le_norm_sub_add_norm_sub (mapVector ω v a) (mapVector ω v (f j)) x
    have h1 := hnorm j
    have h2 := he j
    linarith
  have hlim : Tendsto (fun j => 4*ε j) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)))
  have hz : ‖mapVector ω v a-x‖≤0 := ge_of_tendsto hlim (Eventually.of_forall hnorm')
  exact ⟨a,ha,sub_eq_zero.mp (norm_le_zero_iff.mp hz)⟩
end Kadison.HilbertSequence
end
end
end
end OAI
-- TracialUltrapower
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace BoundedContinuousFunction ComplexOrder ComplexStarModule
open Filter UniformSpace Completion
namespace Kadison.TracialSequence
open TracialGNS HilbertSequence ComplexStarModule
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
lemma vector_unitball_isClosed (hω : (ω : Filter ℕ)≤atTop) :
    IsClosed {x : boundedSubspace τ ω | ∃ a : ℕ →ᵇ A, ‖a‖≤1 ∧ vectorIn τ ω a=x} := by
  have hc := (bounded_image_isClosed ω (vectorCLM τ) hω {a : A | ‖a‖≤1} 1
    (fun _ h => h)).preimage (continuous_subtype_val (p := fun x => x∈boundedSubspace τ ω))
  convert hc using 1
  ext x
  constructor
  · rintro ⟨a,ha,hax⟩
    refine ⟨a,fun i => (a.norm_coe_le_norm i).trans ha,?_⟩
    exact congrArg Subtype.val hax
  · rintro ⟨a,ha,hax⟩
    refine ⟨a,(BoundedContinuousFunction.norm_le (by norm_num : (0:ℝ)≤1)).mpr ha,?_⟩
    exact Subtype.ext hax
variable (hτ : ∀ a b : A, τ (a*b)=τ (b*a))
include hτ in
theorem bicommutant_selfAdjoint_contraction (hω : (ω : Filter ℕ)≤atTop)
    {T : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range (leftRestricted τ ω))))
    (hsT : IsSelfAdjoint T) (hnT : ‖T‖≤1) :
    ∃ a : ℕ →ᵇ A, ‖a‖≤1 ∧ leftRestricted τ ω a=T := by
  have hx : T (sequenceVacuum τ ω)∈closure
      {x : boundedSubspace τ ω | ∃ a : ℕ →ᵇ A, ‖a‖≤1 ∧ vectorIn τ ω a=x} := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨a,_,hna,ha⟩ := Kaplansky.range_selfAdjoint_contraction_finite_approx
      Unit (leftRestricted τ ω) hT hsT hnT (fun _ => sequenceVacuum τ ω) ε hε
    refine ⟨vectorIn τ ω a,⟨a,hna,rfl⟩,?_⟩
    simpa only [dist_eq_norm,norm_sub_rev,leftRestricted_vacuum] using ha ()
  rw [(vector_unitball_isClosed τ ω hω).closure_eq] at hx
  obtain ⟨a,hna,ha⟩ := hx
  refine ⟨a,hna,bicommutant_eq_of_vacuum τ ω hτ _ _ ?_ hT ?_⟩
  · exact Set.subset_centralizer_centralizer (Set.mem_range_self a)
  · simpa only [leftRestricted_vacuum] using ha
include hτ in
theorem range_bicommutant (hω : (ω : Filter ℕ)≤atTop) :
    Set.centralizer (Set.centralizer (Set.range (leftRestricted τ ω)))=
      Set.range (leftRestricted τ ω) := by
  let φ : (ℕ →ᵇ A) →⋆ₐ[ℂ] (boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω) := leftRestricted τ ω
  have h : ∀ T∈Set.centralizer (Set.centralizer (Set.range φ)),
      IsSelfAdjoint T → ‖T‖≤1 → T∈Set.range φ := by
    intro T hT hsT hnT
    obtain ⟨a,_,ha⟩ := bicommutant_selfAdjoint_contraction τ ω hτ hω hT hsT hnT
    exact ⟨a,ha⟩
  exact BicommutantRange.operatorHom_range φ h
def ultrapower (hω : (ω : Filter ℕ)≤atTop) : VonNeumannAlgebra (boundedSubspace τ ω) :=
  BicommutantRange.ofStarHom (leftRestricted τ ω) (range_bicommutant τ ω hτ hω)
end Kadison.TracialSequence
end
end
end
end OAI
-- TracialUltrapowerTransfer
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace BoundedContinuousFunction ComplexOrder
open Filter UniformSpace Completion
namespace Kadison.TracialSequence
open TracialGNS HilbertSequence
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
variable (hτ : ∀ a b : A, τ (a*b)=τ (b*a)) (hω : (ω : Filter ℕ)≤atTop)
include hτ hω in
theorem bicommutant_norm_lift {T : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range (leftRestricted τ ω)))) :
    ∃ a : ℕ →ᵇ A, ‖a‖≤‖T‖ ∧ leftRestricted τ ω a=T := by
  rw [range_bicommutant τ ω hτ hω] at hT
  exact CStarContractiveLifts.operator_norm_lift (leftRestricted τ ω) hT
include hτ hω in
theorem bicommutant_trace_mul
    {S T : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω}
    (hS : S∈Set.centralizer (Set.centralizer (Set.range (leftRestricted τ ω))))
    (hT : T∈Set.centralizer (Set.centralizer (Set.range (leftRestricted τ ω)))) :
    sequenceTrace τ ω (S*T)=sequenceTrace τ ω (T*S) := by
  rw [range_bicommutant τ ω hτ hω] at hS hT
  obtain ⟨a,rfl⟩ := hS
  obtain ⟨b,rfl⟩ := hT
  simpa only [map_mul] using trace_mul τ ω hτ a b
include hτ hω in
theorem bicommutant_commutator_bound (S : τ.GNS →L[ℂ] τ.GNS) (c : ℝ)
    (hc : 0≤c)
    (hS : ∀ a : A, ‖S*τ.gnsStarAlgHom a-τ.gnsStarAlgHom a*S‖≤c*‖a‖)
    {T : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range (leftRestricted τ ω)))) :
    ‖compressed τ ω S*T-T*compressed τ ω S‖≤c*‖T‖ := by
  obtain ⟨a,hna,rfl⟩ := bicommutant_norm_lift τ ω hτ hω hT
  apply commutator_bound τ ω S a (c*‖leftRestricted τ ω a‖)
  intro i
  exact (hS (a i)).trans (mul_le_mul_of_nonneg_left ((a.norm_coe_le_norm i).trans hna) hc)
end Kadison.TracialSequence
end
end
end
end OAI
-- TracialVectorSubalgebra
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder
namespace Kadison.VectorGNS
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def subalgebraTrace (M : VonNeumannAlgebra H) (ξ : H) : M →ₚ[ℂ] ℂ where
  toLinearMap := (VectorFunctional.functional ξ).toLinearMap.comp M.toStarSubalgebra.subtype.toLinearMap
  monotone' := fun _ _ h => (VectorFunctional.functional ξ).monotone h
@[simp] lemma subalgebraTrace_apply (M : VonNeumannAlgebra H) (ξ : H) (a : M) :
    subalgebraTrace M ξ a=inner ℂ ξ ((a:H →L[ℂ] H) ξ) := rfl
lemma subalgebraTrace_subtype (M : VonNeumannAlgebra H) (ξ : H) (a : M) :
    subalgebraTrace M ξ a=inner ℂ ξ (M.toStarSubalgebra.subtype a ξ) := rfl
lemma subalgebraTrace_normal (M : VonNeumannAlgebra H) (ξ : H) :
    NormalGNS.BoundedWOTContinuous M (subalgebraTrace M ξ) := by
  intro C
  exact (VectorFunctional.continuous_functional_wot ξ).comp continuous_subtype_val
abbrev subalgebraEmbedding (M : VonNeumannAlgebra H) (ξ : H) :
    (subalgebraTrace M ξ).GNS →ₗᵢ[ℂ] H :=
  embedding (subalgebraTrace M ξ) M.toStarSubalgebra.subtype ξ (subalgebraTrace_subtype M ξ)
abbrev subalgebraCompression (M : VonNeumannAlgebra H) (ξ : H) (T : H →L[ℂ] H) :
    (subalgebraTrace M ξ).GNS →L[ℂ] (subalgebraTrace M ξ).GNS :=
  compression (subalgebraTrace M ξ) M.toStarSubalgebra.subtype ξ
    (subalgebraTrace_subtype M ξ) T
@[simp] lemma subalgebraEmbedding_coe (M : VonNeumannAlgebra H) (ξ : H) (a : M) :
    subalgebraEmbedding M ξ (TracialGNS.algebraVector (subalgebraTrace M ξ) a)=
      (a:H →L[ℂ] H) ξ :=
  embedding_coe (subalgebraTrace M ξ) M.toStarSubalgebra.subtype ξ
    (subalgebraTrace_subtype M ξ) a
lemma subalgebraCompression_on_preserved (M : VonNeumannAlgebra H) (ξ : H)
    (T : H →L[ℂ] H) (x y : (subalgebraTrace M ξ).GNS)
    (hxy : T (subalgebraEmbedding M ξ x)=subalgebraEmbedding M ξ y) :
    compression (subalgebraTrace M ξ) M.toStarSubalgebra.subtype ξ
      (subalgebraTrace_subtype M ξ) T x=y :=
  compression_on_preserved _ _ _ _ T x y hxy
end Kadison.VectorGNS
namespace Kadison.TracialSequence
open TracialGNS
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
variable (hτ : ∀ a b : A,τ (a*b)=τ (b*a)) (hω : (ω : Filter ℕ)≤Filter.atTop)
variable (M : VonNeumannAlgebra (boundedSubspace τ ω))
  (hM : ∀ a : M,(a:boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω) ∈
    Set.centralizer (Set.centralizer (Set.range (leftRestricted τ ω))))
include hτ hω hM in
lemma subalgebra_tracial (a b : M) :
    VectorGNS.subalgebraTrace M (sequenceVacuum τ ω) (a*b)=
      VectorGNS.subalgebraTrace M (sequenceVacuum τ ω) (b*a) :=
  bicommutant_trace_mul τ ω hτ hω (hM a) (hM b)
include hτ hM in
lemma subalgebra_faithful (a : M)
    (ha : VectorGNS.subalgebraTrace M (sequenceVacuum τ ω) (star a*a)=0) : a=0 := by
  apply Subtype.ext
  exact trace_faithful τ ω hτ (hM a) ha
lemma subalgebra_normalized (hone : τ 1=1) :
    VectorGNS.subalgebraTrace M (sequenceVacuum τ ω) 1=1 :=
  (trace_one τ ω).trans hone
end Kadison.TracialSequence
end
end
end
end OAI
-- TracialDoubleCompression
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder BoundedContinuousFunction
open Filter UniformSpace ContinuousLinearMap
namespace Kadison.TracialSequence
open TracialGNS
def constantSequence {A : Type} [CStarAlgebra A] : A →⋆ₐ[ℂ] (ℕ →ᵇ A) where
  toFun := BoundedContinuousFunction.const ℕ
  map_one' := by ext i; rfl
  map_mul' a b := by ext i; rfl
  map_zero' := by ext i; rfl
  map_add' a b := by ext i; rfl
  commutes' z := by ext i; rfl
  map_star' a := by ext i; rfl
@[simp] lemma constantSequence_apply {A : Type} [CStarAlgebra A] (a : A) :
    constantSequence a=BoundedContinuousFunction.const ℕ a := rfl
lemma trace_constant {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ) (a : A) :
    sequenceTrace τ ω (leftRestricted τ ω (constantSequence a))=τ a := by
  exact (tendsto_nhds_unique (tendsto_trace τ ω (constantSequence a)) tendsto_const_nhds)
def constantHom {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
  (M : VonNeumannAlgebra (boundedSubspace τ ω))
  (hconst : ∀ a : A,leftRestricted τ ω (constantSequence a)∈M) : A →⋆ₐ[ℂ] M :=
  ((leftRestricted τ ω).comp constantSequence).codRestrict M.toStarSubalgebra hconst
@[simp] lemma constantHom_coe {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
  (M : VonNeumannAlgebra (boundedSubspace τ ω))
  (hconst : ∀ a : A,leftRestricted τ ω (constantSequence a)∈M) (a : A) :
    (constantHom τ ω M hconst a : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)=
      leftRestricted τ ω (constantSequence a) := rfl
lemma constant_trace {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
  (M : VonNeumannAlgebra (boundedSubspace τ ω))
  (hconst : ∀ a : A,leftRestricted τ ω (constantSequence a)∈M) (a : A) :
    τ a=VectorGNS.subalgebraTrace M (sequenceVacuum τ ω) (constantHom τ ω M hconst a) :=
  (trace_constant τ ω a).symm
end Kadison.TracialSequence
end
end
end
end OAI
-- BoundedPositiveSequence
namespace OAI
noncomputable section
section
noncomputable section
open scoped BoundedContinuousFunction
namespace Kadison.BoundedPositiveSequence
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
theorem squareRoot (d : ι →ᵇ A) (hd : ∀ i, 0≤d i) :
    ∃ z : ι →ᵇ A, d=star z*z := by
  let z : ι →ᵇ A := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun i => CFC.sqrt (d i)) (Real.sqrt ‖d‖) (fun i => by
      rw [CFC.norm_sqrt _ (hd i)]
      exact Real.sqrt_le_sqrt (d.norm_coe_le_norm i))
  refine ⟨z,?_⟩
  apply BoundedContinuousFunction.ext
  intro i
  change d i=star (CFC.sqrt (d i))*CFC.sqrt (d i)
  rw [(CFC.sqrt_nonneg (d i)).star_eq,CFC.sqrt_mul_sqrt_self _ (hd i)]
lemma map_nonneg {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : (ι →ᵇ A) →⋆ₐ[ℂ] B) (d : ι →ᵇ A) (hd : ∀ i, 0≤d i) : 0≤φ d := by
  obtain ⟨z,rfl⟩ := squareRoot d hd
  simpa only [map_mul,map_star] using star_mul_self_nonneg (φ z)
end Kadison.BoundedPositiveSequence
end
end
end
end OAI
-- ProjectionLifts
namespace OAI
noncomputable section
section
noncomputable section
open scoped BoundedContinuousFunction ComplexOrder
namespace Kadison.ProjectionLifts
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H)
def halfCut (a : M) : M := ⟨Polar.halfCut (a : H →L[ℂ] H),Polar.halfCut_mem M a.property⟩
lemma isProjection_halfCut (a : M) : IsStarProjection (halfCut M a) := by
  constructor
  · apply Subtype.ext
    exact (Polar.isProjection_halfCut (a : H →L[ℂ] H)).isIdempotentElem.eq
  · apply Subtype.ext
    exact (Polar.isProjection_halfCut (a : H →L[ℂ] H)).isSelfAdjoint.star_eq
lemma rounding (a : M) (h0 : 0≤a) (h1 : a≤1) :
    star (halfCut M a-a)*(halfCut M a-a)≤a-a*a :=
  Polar.halfCut_rounding h0 h1
variable {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
def roundedSequence (c : ι →ᵇ M) : ι →ᵇ M :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun i => halfCut M (c i)) 1
    (fun i => (isProjection_halfCut M (c i)).norm_le _)
@[simp] lemma roundedSequence_apply (c : ι →ᵇ M) (i : ι) :
    roundedSequence M c i=halfCut M (c i) := rfl
lemma roundedSequence_projection (c : ι →ᵇ M) : IsStarProjection (roundedSequence M c) := by
  constructor
  · apply BoundedContinuousFunction.ext
    intro i
    exact (isProjection_halfCut M (c i)).isIdempotentElem.eq
  · apply BoundedContinuousFunction.ext
    intro i
    exact (isProjection_halfCut M (c i)).isSelfAdjoint.star_eq
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
theorem projection_lift (φ : (ι →ᵇ M) →⋆ₐ[ℂ] B) {p : B} (hp : IsStarProjection p)
    (hr : p∈Set.range φ) : ∃ q : ι →ᵇ M, (∀ i, IsStarProjection (q i)) ∧ φ q=p := by
  obtain ⟨b,hb,hbp⟩ := CStarContractiveLifts.contraction φ (hp.norm_le p) hr
  let c : ι →ᵇ M := star b*b
  have hc (i : ι) : 0≤c i := star_mul_self_nonneg (b i)
  have hc1 (i : ι) : c i≤1 := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (hc i)).mp
    change ‖star (b i)*b i‖≤1
    rw [CStarRing.norm_star_mul_self]
    have hbi : ‖b i‖≤1 := (b.norm_coe_le_norm i).trans hb
    nlinarith [norm_nonneg (b i)]
  have hcp : φ c=p := by
    dsimp only [c]
    rw [map_mul,map_star,hbp,hp.isSelfAdjoint.star_eq,hp.isIdempotentElem.eq]
  let q := roundedSequence M c
  let d := c-c*c-star (q-c)*(q-c)
  have hd (i : ι) : 0≤d i := by
    change 0≤c i-c i*c i-star (halfCut M (c i)-c i)*(halfCut M (c i)-c i)
    exact sub_nonneg.mpr (rounding M (c i) (hc i) (hc1 i))
  have hφd := BoundedPositiveSequence.map_nonneg φ d hd
  have hneg : star (φ q-p)*(φ q-p)≤0 := by
    dsimp only [d] at hφd
    simpa only [map_sub,map_mul,map_star,hcp,hp.isIdempotentElem.eq,sub_self,
      zero_sub,neg_nonneg] using hφd
  have he : φ q-p=0 := (CStarRing.star_mul_self_eq_zero_iff _).mp
    (le_antisymm hneg (star_mul_self_nonneg _))
  exact ⟨q,fun i => isProjection_halfCut M (c i),sub_eq_zero.mp he⟩
end Kadison.ProjectionLifts
end
end
end
end OAI
-- TracialSmallCorners
namespace OAI
noncomputable section
open scoped Classical
open scoped Topology InnerProductSpace BoundedContinuousFunction ComplexOrder
open Filter UniformSpace Completion
namespace Kadison.TracialSequence
open TracialGNS HilbertSequence
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
def mapSequence (f : A →⋆ₐ[ℂ] B) : (ℕ →ᵇ A) →⋆ₐ[ℂ] (ℕ →ᵇ B) where
  toFun a := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun i => f (a i))
    ‖a‖ (fun i => (NonUnitalStarAlgHom.norm_apply_le f (a i)).trans (a.norm_coe_le_norm i))
  map_one' := by ext i; exact map_one f
  map_mul' a b := by ext i; exact map_mul f (a i) (b i)
  map_zero' := by ext i; exact map_zero f
  map_add' a b := by ext i; exact map_add f (a i) (b i)
  commutes' z := by ext i; exact AlgHom.commutes f.toAlgHom z
  map_star' a := by ext i; exact map_star f (a i)
@[simp] lemma mapSequence_apply (f : A →⋆ₐ[ℂ] B) (a : ℕ →ᵇ A) (i : ℕ) :
    mapSequence f a i=f (a i) := rfl
variable [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
variable (hτ : ∀ a b : A, τ (a*b)=τ (b*a))
include hτ in
lemma leftRestricted_eq_of_eventuallyEq {a b : ℕ →ᵇ A}
    (hab : (a : ℕ → A)=ᶠ[ω] b) : leftRestricted τ ω a=leftRestricted τ ω b := by
  apply sub_eq_zero.mp
  rw [←map_sub,leftRestricted_eq_zero_iff τ ω hτ]
  change ((vectorPre τ ω (a-b)) : Space ω τ.GNS)=0
  apply (coe_eq_zero_iff ω τ.GNS _).mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [hab] with i hi
  simp only [vectorPre_seq,BoundedContinuousFunction.sub_apply,hi,sub_self,
    map_zero,norm_zero]
def cutSequence {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (N : VonNeumannAlgebra G) (q : ℕ →ᵇ N)
    (good : ℕ → Prop) : ℕ →ᵇ N :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun i => if good i then q i else 0) ‖q‖ (fun i => by
      split_ifs
      · exact q.norm_coe_le_norm i
      · simpa only [norm_zero] using norm_nonneg q)
@[simp] lemma cutSequence_apply {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (N : VonNeumannAlgebra G) (q : ℕ →ᵇ N)
    (good : ℕ → Prop) (i : ℕ) :
    cutSequence N q good i=if good i then q i else 0 := rfl
lemma projection_operator_lift {G K : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : VonNeumannAlgebra G) (φ : (ℕ →ᵇ N) →⋆ₐ[ℂ] (K →L[ℂ] K))
    {e : K →L[ℂ] K} (he : IsStarProjection e) (her : e∈Set.range φ) :
    ∃ q : ℕ →ᵇ N, (∀ i, IsStarProjection (q i)) ∧ φ q=e :=
  ProjectionLifts.projection_lift (ι:=ℕ) (B:=(K →L[ℂ] K)) N φ he her
lemma projection_rep_lift {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (N : VonNeumannAlgebra G) (f : N →⋆ₐ[ℂ] A)
    {e : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω}
    (he : IsStarProjection e)
    (her : e∈Set.range ((leftRestricted τ ω).comp (mapSequence f))) :
    ∃ q : ℕ →ᵇ N, (∀ i, IsStarProjection (q i)) ∧ leftRestricted τ ω (mapSequence f q)=e :=
  projection_operator_lift N
    ((leftRestricted τ ω).comp (mapSequence f)) he her
include hτ in
theorem small_projection_lift {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (N : VonNeumannAlgebra G) (f : N →⋆ₐ[ℂ] A)
    {b : ℝ} (hb : 0≤b)
    {e : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω}
    (he : IsStarProjection e)
    (her : e∈Set.range ((leftRestricted τ ω).comp (mapSequence f)))
    (het : (sequenceTrace τ ω e).re<b) :
    ∃ r : ℕ →ᵇ N, (∀ i, IsStarProjection (r i)) ∧
      (∀ i, (τ (f (r i))).re≤b) ∧ leftRestricted τ ω (mapSequence f r)=e := by
  classical
  obtain ⟨q,hq,hqe⟩ := projection_rep_lift τ ω N f he her
  have ht := Complex.continuous_re.tendsto _ |>.comp (tendsto_trace τ ω (mapSequence f q))
  change Tendsto (fun i => (τ (f (q i))).re) (ω : Filter ℕ)
    (𝓝 (sequenceTrace τ ω (leftRestricted τ ω (mapSequence f q))).re) at ht
  have hlim : (sequenceTrace τ ω (leftRestricted τ ω (mapSequence f q))).re < b :=
    lt_of_eq_of_lt (congrArg (fun T => (sequenceTrace τ ω T).re) hqe) het
  have hg : ∀ᶠ i in (ω : Filter ℕ), (τ (f (q i))).re≤b :=
    (ht.eventually (gt_mem_nhds hlim)).mono (fun _ h => h.le)
  let r := cutSequence N q (fun i => (τ (f (q i))).re≤b)
  have hrq : (r : ℕ → N)=ᶠ[ω] q := by
    filter_upwards [hg] with i hi
    exact if_pos hi
  have hre : leftRestricted τ ω (mapSequence f r)=e := by
    exact (leftRestricted_eq_of_eventuallyEq τ ω hτ
      (a := mapSequence f r) (b := mapSequence f q)
      (hrq.mono (fun _ hi => congrArg f hi))).trans hqe
  have hr (i : ℕ) : IsStarProjection (r i) := by
    change IsStarProjection (if _ then q i else 0)
    split_ifs
    · exact hq i
    · exact IsStarProjection.zero _
  have hrt (i : ℕ) : (τ (f (r i))).re≤b := by
    change (τ (f (if _ then q i else 0))).re≤b
    split_ifs with hi
    · exact hi
    · simpa only [map_zero,Complex.zero_re] using hb
  exact ⟨r,hr,hrt,hre⟩
include hτ in
theorem small_corner_bound {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (N : VonNeumannAlgebra G) (f : N →⋆ₐ[ℂ] A)
    (hω : (ω : Filter ℕ)≤atTop)
    (S : τ.GNS →L[ℂ] τ.GNS) {b c : ℝ} (hb : 0≤b) (hc : 0≤c)
    (hS : ∀ (q : N), IsStarProjection q → (τ (f q)).re≤b →
      ∀ a : A, f q*a*f q=a →
        ‖S*τ.gnsStarAlgHom a-τ.gnsStarAlgHom a*S‖≤c*‖a‖)
    {e T : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω}
    (he : IsStarProjection e)
    (her : e∈Set.range ((leftRestricted τ ω).comp (mapSequence f)))
    (het : (sequenceTrace τ ω e).re<b)
    (hT : T∈Set.centralizer (Set.centralizer (Set.range (leftRestricted τ ω))))
    (heT : e*T*e=T) :
    ‖compressed τ ω S*T-T*compressed τ ω S‖≤c*‖T‖ := by
  obtain ⟨r,hr,hrt,hre⟩ := small_projection_lift τ ω hτ N f hb he her het
  obtain ⟨a,hna,haT⟩ := bicommutant_norm_lift τ ω hτ hω hT
  let z := mapSequence f r*a*mapSequence f r
  have hzT : leftRestricted τ ω z=T := by
    simp only [z,map_mul,hre,haT,heT]
  rw [←hzT]
  apply commutator_bound τ ω S z
  intro i
  have hfi : IsStarProjection (f (r i)) := (hr i).map f
  have hz : f (r i)*z i*f (r i)=z i := by
    change f (r i)*(f (r i)*a i*f (r i))*f (r i)=f (r i)*a i*f (r i)
    simp only [←mul_assoc,hfi.isIdempotentElem.eq]
    rw [mul_assoc _ (f (r i)) (f (r i)),hfi.isIdempotentElem.eq]
  have hn : ‖z i‖≤‖T‖ := by
    change ‖f (r i)*a i*f (r i)‖≤‖T‖
    calc
      _ ≤ ‖f (r i)‖*‖a i‖*‖f (r i)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1*‖a i‖*1 := by gcongr <;> exact hfi.norm_le _
      _ ≤ ‖T‖ := by simpa only [one_mul,mul_one] using (a.norm_coe_le_norm i).trans hna
  exact (hS (r i) (hr i) (hrt i) (z i) hz).trans
    (by rw [hzT]; exact mul_le_mul_of_nonneg_left hn hc)
end Kadison.TracialSequence
end
end OAI
-- TracialRangeCommutation
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.TracialSequence
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (Q : VonNeumannAlgebra K) (j : Q →⋆ₐ[ℂ] A)
lemma compressed_commutes_of_range (T : τ.GNS →L[ℂ] τ.GNS)
    (hT : ∀ q : Q,T*τ.gnsStarAlgHom (j q)=τ.gnsStarAlgHom (j q)*T)
    (d : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)
    (hd : d∈Set.range ((leftRestricted τ ω).comp (mapSequence j))) :
    compressed τ ω T*d=d*compressed τ ω T := by
  obtain ⟨a,rfl⟩ := hd
  exact commutator_zero τ ω T (mapSequence j a) (fun i => hT (a i))
end Kadison.TracialSequence
end
end
end
end OAI
-- WeakConvergence
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace
open Filter
namespace Kadison.WeakOperatorLimit
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {l : Filter ι} {T : ι → H →L[ℂ] H} {V : H →L[ℂ] H}
def Converges (T : ι → H →L[ℂ] H) (V : H →L[ℂ] H) (l : Filter ι) : Prop :=
  ∀ x y, Tendsto (fun i => inner ℂ (T i x) y) l (𝓝 (inner ℂ (V x) y))
lemma Converges.add {S : ι → H →L[ℂ] H} {W : H →L[ℂ] H}
    (hT : Converges T V l) (hS : Converges S W l) : Converges (T+S) (V+W) l := by
  intro x y
  simpa only [Pi.add_apply,add_apply,inner_add_left] using (hT x y).add (hS x y)
lemma Converges.sub {S : ι → H →L[ℂ] H} {W : H →L[ℂ] H}
    (hT : Converges T V l) (hS : Converges S W l) : Converges (T-S) (V-W) l := by
  intro x y
  simpa only [Pi.sub_apply,sub_apply,inner_sub_left] using (hT x y).sub (hS x y)
lemma converges_const (V : H →L[ℂ] H) : Converges (fun _ : ι => V) V l := fun _ _ => tendsto_const_nhds
lemma Converges.mul_right (hT : Converges T V l) (a : H →L[ℂ] H) :
    Converges (fun i => T i*a) (V*a) l := by
  intro x y
  exact hT (a x) y
lemma Converges.mul_left [CompleteSpace H] (hT : Converges T V l) (a : H →L[ℂ] H) :
    Converges (fun i => a*T i) (a*V) l := by
  intro x y
  simpa only [mul_apply_eq_comp,← ContinuousLinearMap.adjoint_inner_right a] using hT x (a.adjoint y)
lemma Converges.commutator [CompleteSpace H] (hT : Converges T V l) (a : H →L[ℂ] H) :
    Converges (fun i => T i*a-a*T i) (V*a-a*V) l :=
  (hT.mul_right a).sub (hT.mul_left a)
lemma Converges.unique [l.NeBot] {W : H →L[ℂ] H}
    (hT : Converges T V l) (hW : Converges T W l) : V=W := by
  ext x
  exact ext_inner_right ℂ (fun y => tendsto_nhds_unique (hT x y) (hW x y))
lemma Converges.eq_const [l.NeBot] (hT : Converges T V l) (W : H →L[ℂ] H)
    (hW : ∀ᶠ i in l, T i=W) : V=W := by
  apply hT.unique
  intro x y
  exact tendsto_const_nhds.congr' (hW.mono fun i h => by change inner ℂ (W x) y = inner ℂ (T i x) y; rw [h])
lemma Converges.norm [l.NeBot] (hT : Converges T V l) {C : ℝ} (hC : 0≤C)
    (hb : ∀ᶠ i in l, ‖T i‖≤C) : ‖V‖≤C := norm_le_of_tendsto hT hC hb
lemma Converges.commutes [CompleteSpace H] [l.NeBot] (hT : Converges T V l) (a : H →L[ℂ] H)
    (hb : ∀ᶠ i in l, T i*a=a*T i) : V*a=a*V := by
  apply sub_eq_zero.mp
  exact (hT.commutator a).eq_const 0 (hb.mono fun _ h => sub_eq_zero.mpr h)
lemma Converges.commutator_norm [CompleteSpace H] [l.NeBot] (hT : Converges T V l) (a : H →L[ℂ] H)
    {C : ℝ} (hC : 0≤C) (hb : ∀ᶠ i in l, ‖T i*a-a*T i‖≤C) : ‖V*a-a*V‖≤C :=
  (hT.commutator a).norm hC hb
lemma Converges.preserves_sandwich [CompleteSpace H] [l.NeBot] (hT : Converges T V l) (a b W : H →L[ℂ] H)
    (hb : ∀ᶠ i in l, a*T i*b=W) : a*V*b=W :=
  ((hT.mul_left a).mul_right b).eq_const W hb
lemma Converges.dist [l.NeBot] (hT : Converges T V l) (W : H →L[ℂ] H)
    {C : ℝ} (hC : 0≤C) (hb : ∀ᶠ i in l, ‖T i-W‖≤C) : ‖V-W‖≤C :=
  (hT.sub (converges_const W)).norm hC hb
end Kadison.WeakOperatorLimit
end
end
end
end OAI
-- KaplanskyNet
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology
open Filter
namespace Kadison.Kaplansky
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : StarSubalgebra ℂ (H →L[ℂ] H)) (hS : IsClosed (S : Set (H →L[ℂ] H)))
variable (T : H →L[ℂ] H)
  (hT : T∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H)))) (hnT : ‖T‖≤1)
include hS hT hnT
lemma net_approx_exists (j : Finset H × ℕ) : ∃ a : H →L[ℂ] H,
    a∈S ∧ ‖a‖≤1 ∧ ∀ x∈j.1,‖a x-T x‖<(j.2+1:ℝ)⁻¹ := by
  classical
  obtain ⟨a,ha,hna,he⟩ := contraction_finite_approx j.1 S hS hT hnT
    (fun x => (x:H)) ((j.2+1:ℝ)⁻¹) (by positivity)
  exact ⟨a,ha,hna,fun x hx => he ⟨x,hx⟩⟩
def approximationNet (j : Finset H × ℕ) : H →L[ℂ] H :=
  (net_approx_exists S hS T hT hnT j).choose
lemma approximationNet_spec (j : Finset H × ℕ) :
    approximationNet S hS T hT hnT j∈S ∧ ‖approximationNet S hS T hT hnT j‖≤1 ∧
      ∀ x∈j.1,‖approximationNet S hS T hT hnT j x-T x‖<(j.2+1:ℝ)⁻¹ :=
  (net_approx_exists S hS T hT hnT j).choose_spec
lemma approximationNet_tendsto (x : H) :
    Tendsto (fun j => approximationNet S hS T hT hnT j x) atTop (𝓝 (T x)) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop (({x}:Finset H),N)] with j hj
  rw [dist_eq_norm]
  have hxj : x∈j.1 := hj.1 (Finset.mem_singleton_self x)
  apply (approximationNet_spec S hS T hT hnT j).2.2 x hxj |>.trans_le
  have hnj : (N+1:ℝ)≤j.2+1 := by exact_mod_cast Nat.succ_le_succ hj.2
  exact (inv_anti₀ (by positivity) hnj).trans (by simpa only [one_div] using hN.le)
end Kadison.Kaplansky
end
end
end
end OAI
-- NormalGNSClosure
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace Topology ComplexOrder
open Filter
namespace Kadison.NormalGNS
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
  (hnormal : BoundedWOTContinuous M τ)
  (S : StarSubalgebra ℂ (H →L[ℂ] H)) (hS : IsClosed (S : Set (H →L[ℂ] H)))
  (hSM : S≤M.toStarSubalgebra)
  (N : VonNeumannAlgebra τ.GNS)
  (hSN : ∀ a : M,(a:H →L[ℂ] H)∈S → τ.gnsStarAlgHom a∈N)
include hnormal hS hSM hSN in
lemma contraction_image_bicommutant (a : M)
    (ha : (a:H →L[ℂ] H)∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (hna : ‖a‖≤1) : τ.gnsStarAlgHom a∈N := by
  classical
  let net := Kaplansky.approximationNet S hS (a:H →L[ℂ] H) ha hna
  have hnet (j : Finset H × ℕ) := Kaplansky.approximationNet_spec S hS (a:H →L[ℂ] H) ha hna j
  let u : Finset H × ℕ → M := fun j => ⟨net j,hSM (hnet j).1⟩
  have hu : ∀ j,‖u j‖≤1 := fun j => (hnet j).2.1
  have hlim (x y : H) : Tendsto (fun j => inner ℂ ((u j:H →L[ℂ] H) x) y) atTop
      (𝓝 (inner ℂ ((a:H →L[ℂ] H) x) y)) :=
    (Kaplansky.approximationNet_tendsto S hS (a:H →L[ℂ] H) ha hna x).inner tendsto_const_nhds
  have hgns (x y : τ.GNS) : Tendsto (fun j => inner ℂ (τ.gnsStarAlgHom (u j) x) y) atTop
      (𝓝 (inner ℂ (τ.gnsStarAlgHom a x) y)) := by
    simpa only [RCLike.star_def,inner_conj_symm] using
      (tendsto_gns M τ hnormal u a 1 hu hna hlim y x).star
  exact WeakOperatorLimit.mem_vonNeumann hgns N (Eventually.of_forall fun j => hSN (u j) (hnet j).1)
include hnormal hS hSM hSN in
lemma image_bicommutant (a : M)
    (ha : (a:H →L[ℂ] H)∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H)))) :
    τ.gnsStarAlgHom a∈N := by
  by_cases hz : a=0
  · subst a
    exact hSN 0 S.zero_mem
  let c : ℂ := (‖a‖:ℂ)
  have hc : c≠0 := by
    dsimp [c]
    exact_mod_cast (norm_ne_zero_iff.mpr hz)
  let b : M := c⁻¹ • a
  have hb : (b:H →L[ℂ] H)∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) := by
    intro x hx
    change x*(c⁻¹ • (a:H →L[ℂ] H))=(c⁻¹ • (a:H →L[ℂ] H))*x
    rw [mul_smul_comm,smul_mul_assoc,ha x hx]
  have hnb : ‖b‖≤1 := by
    change ‖c⁻¹ • a‖≤1
    rw [norm_smul,norm_inv]
    change ‖(‖a‖:ℂ)‖⁻¹ * ‖a‖≤1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg a),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hN := contraction_image_bicommutant M τ hnormal S hS hSM N hSN b hb hnb
  have hab : c • b=a := by dsimp [b]; rw [smul_smul,mul_inv_cancel₀ hc,one_smul]
  rw [←hab]
  exact (N.toStarSubalgebra.comap τ.gnsStarAlgHom).smul_mem hN c
include hnormal hSM hSN in
lemma image_bicommutant_general (a : M)
    (ha : (a:H →L[ℂ] H)∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H)))) :
    τ.gnsStarAlgHom a∈N := by
  let C : Set M := {a | τ.gnsStarAlgHom a∈N}
  have hC : IsClosed C := (VonNeumannCStar.isClosed N).preimage (map_continuous τ.gnsStarAlgHom)
  have hvalC : IsClosed ((Subtype.val : M → (H →L[ℂ] H)) '' C) :=
    (VonNeumannCStar.isClosed M).isClosedMap_subtype_val C hC
  have hSC : (S : Set (H →L[ℂ] H)) ⊆ (Subtype.val : M → (H →L[ℂ] H)) '' C := by
    intro a ha
    exact ⟨⟨a,hSM ha⟩,hSN ⟨a,hSM ha⟩ ha,rfl⟩
  have hcl := closure_minimal hSC hvalC
  have hSM' : S.topologicalClosure≤M.toStarSubalgebra :=
    S.topologicalClosure_minimal hSM (VonNeumannCStar.isClosed M)
  have hSN' (b : M) (hb : (b:H →L[ℂ] H)∈S.topologicalClosure) : τ.gnsStarAlgHom b∈N := by
    have hbcl : (b:H →L[ℂ] H)∈closure (S : Set (H →L[ℂ] H)) := hb
    obtain ⟨c,hc,hcb⟩ := hcl hbcl
    have he : c=b := Subtype.ext hcb
    change τ.gnsStarAlgHom c∈N at hc
    simpa only [he] using hc
  apply image_bicommutant M τ hnormal S.topologicalClosure S.isClosed_topologicalClosure hSM' N hSN' a
  intro T hT
  apply ha T
  intro b hb
  exact hT b (S.le_topologicalClosure hb)
end Kadison.NormalGNS
end
end
end
end OAI
-- CornerCyclic
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap
namespace Kadison.ReducingRepresentation
open MatrixCornerHilbert
variable {A H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
lemma range_cyclic_apply (a : A) : σ a ξ∈cyclicSubspace σ.range ξ := by
  exact (orbitSubmodule σ.range ξ).le_topologicalClosure ⟨σ a,Set.mem_range_self a,rfl⟩
theorem restrict_cyclic (K : Submodule ℂ H) [CompleteSpace K]
    (hinv : ∀ a x, x∈K → σ a x∈K) (hξ : ξ∈K)
    (hK : K≤cyclicSubspace σ.range ξ) :
    cyclicSubspace (H := K) (restrict σ K hinv).range (⟨ξ,hξ⟩ : K)=(⊤ : Submodule ℂ K) := by
  let ρ := restrict σ K hinv
  let ζ : K := ⟨ξ,hξ⟩
  let F := cyclicSubspace ρ.range ζ
  change F=⊤
  apply top_unique
  intro z _
  have hz : (z:H)∈cyclicSubspace σ.range ξ := hK z.property
  have hF : IsClosed (F : Set K) := inferInstance
  have hc : IsClosed {x : H | K.orthogonalProjectionOnto x ∈ F} :=
    hF.preimage K.orthogonalProjectionOnto.continuous
  have ho : (orbitSubmodule σ.range ξ : Set H) ⊆ {x : H | K.orthogonalProjectionOnto x ∈ F} := by
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    change K.orthogonalProjectionOnto (σ a ξ) ∈ F
    rw [project_intertwines σ K hinv]
    have hζ : K.orthogonalProjectionOnto ξ=ζ := by
      apply Subtype.ext
      exact Submodule.starProjection_eq_self_iff.mpr ζ.property
    rw [hζ]
    exact range_cyclic_apply ρ ζ a
  have he := closure_minimal ho hc hz
  change K.orthogonalProjectionOnto (z:H)∈F at he
  simpa only [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] using he
variable {p : A} (hp : IsStarProjection p)
def cornerProjection : H →L[ℂ] fixedSpace (σ p) :=
  (σ p).codRestrict (fixedSpace (σ p)) (by
    intro x
    rw [mem_fixedSpace]
    change (σ p*σ p) x=σ p x
    rw [←map_mul,hp.isIdempotentElem.eq])
@[simp] lemma cornerProjection_fixed (x : fixedSpace (σ p)) :
    cornerProjection σ hp (x:H)=x := by
  apply Subtype.ext
  exact fixed_apply (σ p) x
theorem corner_cyclic (hξ : σ p ξ=ξ) (hcyc : cyclicSubspace σ.range ξ=⊤) :
    cyclicSubspace (H := fixedSpace (σ p)) (corner σ hp).range
      (⟨ξ,(mem_fixedSpace (σ p) ξ).mpr hξ⟩ : fixedSpace (σ p))=⊤ := by
  let ζ : fixedSpace (σ p) := ⟨ξ,(mem_fixedSpace (σ p) ξ).mpr hξ⟩
  let F := cyclicSubspace (corner σ hp).range ζ
  change F=⊤
  apply top_unique
  intro z _
  have hz : (z:H)∈cyclicSubspace σ.range ξ := by rw [hcyc]; trivial
  have hF : IsClosed (F : Set (fixedSpace (σ p))) := inferInstance
  have hc : IsClosed {x : H | cornerProjection σ hp x ∈ F} :=
    hF.preimage (cornerProjection σ hp).continuous
  have ho : (orbitSubmodule σ.range ξ : Set H) ⊆ {x : H | cornerProjection σ hp x ∈ F} := by
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    let b : Corner hp := ⟨p*a*p,by rw [←mul_assoc,←mul_assoc,hp.isIdempotentElem.eq],
      by rw [mul_assoc _ p p,hp.isIdempotentElem.eq]⟩
    have he : cornerProjection σ hp (σ a ξ)=corner σ hp b ζ := by
      apply Subtype.ext
      change σ p (σ a ξ)=σ (p*a*p) ξ
      simp only [map_mul,mul_apply_eq_comp]
      rw [hξ]
    change cornerProjection σ hp (σ a ξ)∈F
    rw [he]
    exact range_cyclic_apply (corner σ hp) ζ b
  have he := closure_minimal ho hc hz
  change cornerProjection σ hp (z:H)∈F at he
  simpa only [cornerProjection_fixed] using he
end Kadison.ReducingRepresentation
end
end
end
end OAI
-- ConcreteCornerVonNeumann
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace
namespace Kadison.ConcreteCorner
open MatrixCornerHilbert ReducingRepresentation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H)
instance closedCarrier : IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  change IsClosed (M : Set (H →L[ℂ] H))
  rw [←M.centralizer_centralizer]
  exact Set.isClosed_centralizer _
abbrev Algebra := M.toStarSubalgebra
def inclusion : Algebra M →⋆ₐ[ℂ] (H →L[ℂ] H) := M.toStarSubalgebra.subtype
@[simp] lemma inclusion_apply (a : Algebra M) : inclusion M a=(a:H →L[ℂ] H) := rfl
lemma inclusion_injective : Function.Injective (inclusion M) := Subtype.val_injective
lemma inclusion_range : Set.range (inclusion M)=(M : Set (H →L[ℂ] H)) := by
  ext a
  exact ⟨fun ⟨b,h⟩ => h ▸ b.property, fun h => ⟨⟨a,h⟩,rfl⟩⟩
variable {M} {p : Algebra M} (hp : IsStarProjection p)
abbrev Space (_hp : IsStarProjection p) := fixedSpace (inclusion M p)
abbrev representation := corner (inclusion M) hp
abbrev project : H →L[ℂ] Space hp := cornerProjection (inclusion M) hp
@[simp] lemma project_apply (x : H) : (project hp x:H)=(p:H →L[ℂ] H) x := rfl
lemma representation_project (a : Corner hp) (x : H) :
    (representation hp a (project hp x):H)=((a:Algebra M):H →L[ℂ] H) x := by
  change ((a:Algebra M):H →L[ℂ] H) ((p:H →L[ℂ] H) x)=((a:Algebra M):H →L[ℂ] H) x
  exact congrArg (fun b : Algebra M => (b:H →L[ℂ] H) x) a.property.2
lemma representation_injective : Function.Injective (representation hp) := by
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  ext x
  have he := congrArg (fun T : Space hp →L[ℂ] Space hp => (T (project hp x):H)) h
  simpa only [representation_project] using he
def lift (T : Space hp →L[ℂ] Space hp) : H →L[ℂ] H :=
  (fixedSpace (inclusion M p)).subtypeL.comp (T.comp (project hp))
@[simp] lemma lift_apply (T : Space hp →L[ℂ] Space hp) (x : H) :
    lift hp T x=(T (project hp x):H) := rfl
@[simp] lemma project_fixed (x : Space hp) : project hp (x:H)=x :=
  cornerProjection_fixed (inclusion M) hp x
lemma lift_left (T : Space hp →L[ℂ] Space hp) : (p:H →L[ℂ] H)*lift hp T=lift hp T := by
  ext x
  exact fixed_apply _ _
lemma lift_right (T : Space hp →L[ℂ] Space hp) : lift hp T*(p:H →L[ℂ] H)=lift hp T := by
  ext x
  change (T (project hp (project hp x:H)):H)=(T (project hp x):H)
  rw [project_fixed]
variable (R : H →L[ℂ] H) (hR : R∈M.commutant)
include hR in
lemma commutant_preserves (x : H) (hx : x∈Space hp) : R x∈Space hp := by
  rw [mem_fixedSpace] at hx ⊢
  have he := VonNeumannAlgebra.mem_commutant_iff.mp hR (p:H →L[ℂ] H) p.property
  calc
    inclusion M p (R x) = R (inclusion M p x) := congrArg (fun T : H →L[ℂ] H => T x) he
    _ = R x := by rw [hx]
def restrictCommutant : Space hp →L[ℂ] Space hp := R.restrict (commutant_preserves hp R hR)
@[simp] lemma restrictCommutant_apply (x : Space hp) : (restrictCommutant hp R hR x:H)=R x := rfl
lemma project_commutant (x : H) : project hp (R x)=restrictCommutant hp R hR (project hp x) := by
  apply Subtype.ext
  exact congrArg (fun T : H →L[ℂ] H => T x)
    (VonNeumannAlgebra.mem_commutant_iff.mp hR (p:H →L[ℂ] H) p.property)
lemma restrictCommutant_centralizer : restrictCommutant hp R hR ∈
    Set.centralizer (Set.range (representation hp)) := by
  rintro _ ⟨a,rfl⟩
  ext x
  exact congrArg (fun T : H →L[ℂ] H => T (x:H))
    (VonNeumannAlgebra.mem_commutant_iff.mp hR
      ((a:Algebra M):H →L[ℂ] H) (a:Algebra M).property)
include hR in
lemma lift_commutes {T : Space hp →L[ℂ] Space hp}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range (representation hp)))) :
    R*lift hp T=lift hp T*R := by
  have he := hT _ (restrictCommutant_centralizer hp R hR)
  ext x
  change R (T (project hp x):H)=(T (project hp (R x)):H)
  rw [project_commutant hp R hR]
  exact congrArg (fun F : Space hp →L[ℂ] Space hp => (F (project hp x):H)) he
lemma lift_mem {T : Space hp →L[ℂ] Space hp}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range (representation hp)))) :
    lift hp T∈M := by
  rw [← SetLike.mem_coe,←M.centralizer_centralizer]
  intro R hR
  exact lift_commutes hp R (VonNeumannAlgebra.mem_commutant_iff.mpr hR) hT
lemma corner_bicommutant :
    Set.centralizer (Set.centralizer (Set.range (representation hp)))=
      Set.range (representation hp) := by
  apply Set.Subset.antisymm
  · intro T hT
    let a : Algebra M := ⟨lift hp T,lift_mem hp hT⟩
    let b : Corner hp := ⟨a,Subtype.ext (lift_left hp T),Subtype.ext (lift_right hp T)⟩
    refine ⟨b,?_⟩
    ext x
    change (T (project hp (x:H)):H)=(T x:H)
    rw [project_fixed]
  · intro T hT R hR
    exact (hR T hT).symm
def vonNeumann : VonNeumannAlgebra (Space hp) where
  toStarSubalgebra := (representation hp).range
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (Set.range (representation hp))) =
      Set.range (representation hp)
    exact corner_bicommutant hp
lemma vonNeumann_range : Set.range (representation hp)=
    (vonNeumann hp : Set (Space hp →L[ℂ] Space hp)) := rfl
end Kadison.ConcreteCorner
end
end
end
end OAI
-- FiniteTrace
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.FiniteTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) →ₚ[ℂ] ℂ)
def restrict : M →ₚ[ℂ] ℂ where
  toLinearMap := τ.toLinearMap.comp M.toStarSubalgebra.subtype.toLinearMap
  monotone' := fun _ _ h => τ.monotone h
@[simp] lemma restrict_apply (a : M) : restrict M τ a=τ (a : H →L[ℂ] H) := rfl
lemma projection_trace_pos
    (hfaith : ∀ a∈M, τ (star a*a)=0 → a=0)
    {p : H →L[ℂ] H} (hpM : p∈M) (hp : IsStarProjection p) (hpn : p≠0) : 0<(τ p).re := by
  have hn := τ.map_nonneg hp.nonneg
  apply lt_of_le_of_ne hn.1
  intro heq
  have hz : τ p=0 := Complex.ext heq.symm hn.2.symm
  apply hpn
  apply hfaith p hpM
  rwa [hp.isSelfAdjoint.star_eq,hp.isIdempotentElem.eq]
lemma restrict_tracial (hτ : ∀ a∈M, ∀ b∈M, τ (a*b)=τ (b*a)) :
    ∀ a b : M, restrict M τ (a*b)=restrict M τ (b*a) :=
  fun a b => hτ a a.property b b.property
lemma restrict_faithful (hfaith : ∀ a∈M, τ (star a*a)=0 → a=0) :
    ∀ a : M, restrict M τ (star a*a)=0 → a=0 :=
  fun a ha => Subtype.ext (hfaith a a.property ha)
theorem noMinimal_of_small (hM : FactorCorner.IsFactor M)
    (hτ : ∀ a∈M, ∀ b∈M, τ (a*b)=τ (b*a))
    (hfaith : ∀ a∈M, τ (star a*a)=0 → a=0)
    (hsmall : ∀ ε : ℝ, 0<ε → ∃ q∈M, IsStarProjection q ∧ q≠0 ∧ (τ q).re<ε) :
    DiffuseProjection.HasNoMinimalProjections M := by
  intro p hpM hp hpn
  obtain ⟨q,hqM,hq,hqn,hqt⟩ := hsmall (τ p).re (projection_trace_pos M τ hfaith hpM hp hpn)
  have hle : τ q≤τ p := ⟨hqt.le,(τ.map_nonneg hq.nonneg).2.symm.trans (τ.map_nonneg hp.nonneg).2⟩
  obtain ⟨v,hvi⟩ := PartialIsometryOrder.finite_factor_comparison M hM (restrict M τ)
    (restrict_tracial M τ hτ) (restrict_faithful M τ hfaith) hqM hpM hq hp hle
  have htrace : τ v.final=τ q := by
    have h := (v.trace_initial_final (restrict M τ) (restrict_tracial M τ hτ)).symm
    change τ v.final=τ v.initial at h
    rwa [hvi] at h
  have hpos : 0<(τ v.final).re := by rw [htrace]; exact projection_trace_pos M τ hfaith hqM hq hqn
  refine ⟨v.final,v.final_mem,v.final_projection,?_,?_,v.target_le⟩
  · intro hz
    rw [hz,map_zero] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  · intro heq
    rw [heq] at htrace
    exact (ne_of_lt hqt) (congrArg Complex.re htrace.symm)
end Kadison.FiniteTrace
end
end
end
end OAI
-- MatrixDiffuse
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.MatrixDiffuse
open Matrix
lemma diagonal_trace {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (φ : Matrix I I ℂ →ₗ[ℂ] ℂ) (htr : ∀ x y, φ (x*y)=φ (y*x)) (hunit : φ 1=1)
    (i : I) : φ (single i i 1)=(Fintype.card I : ℂ)⁻¹ := by
  have hdiag : ∀ j : I, φ (single i i 1)=φ (single j j 1) := by
    intro j
    simpa using htr (single i j 1) (single j i 1)
  have hcard : (Fintype.card I : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have h : (Fintype.card I : ℂ)*φ (single i i 1)=1 := by
    calc
      _=∑ j : I, φ (single j j 1) := by
        simp only [←hdiag,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _=φ 1 := by rw [←map_sum,Matrix.sum_single_one]
      _=1 := hunit
  apply mul_left_cancel₀ hcard
  rw [h,mul_inv_cancel₀ hcard]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) →ₚ[ℂ] ℂ)
variable (hτ : ∀ a∈M, ∀ b∈M, τ (a*b)=τ (b*a)) (h1 : τ 1=1)
include hτ h1
lemma exists_matrix_projection {n : ℕ} (hn : 0<n)
    (φ : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] M) :
    ∃ q∈M, IsStarProjection q ∧ q≠0 ∧ (τ q).re=(n : ℝ)⁻¹ := by
  let i : Fin n := ⟨0,hn⟩
  let : Nonempty (Fin n) := ⟨i⟩
  let ψ := M.toStarSubalgebra.subtype.comp φ
  have hdiag : τ (ψ (single i i 1))=(n : ℂ)⁻¹ := by
    have hd := diagonal_trace (τ.toLinearMap.comp ψ.toLinearMap)
      (fun x y => by
        change τ (ψ (x*y))=τ (ψ (y*x))
        simp only [map_mul]
        exact hτ _ (φ x).property _ (φ y).property)
      (by change τ (ψ 1)=1; simpa only [map_one] using h1) i
    change τ (ψ (single i i 1))=(Fintype.card (Fin n) : ℂ)⁻¹ at hd
    simpa only [Fintype.card_fin] using hd
  have hp : IsStarProjection (single i i (1 : ℂ)) := by
    constructor
    · change single i i (1 : ℂ)*single i i 1=single i i 1
      simp
    · change star (single i i (1 : ℂ))=single i i 1
      simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single,star_one]
  refine ⟨ψ (single i i 1),(φ (single i i 1)).property,hp.map ψ,?_,?_⟩
  · intro hz
    have h := hdiag
    rw [hz,map_zero] at h
    have hnn : (n : ℂ)≠0 := by exact_mod_cast Nat.ne_of_gt hn
    exact (inv_ne_zero hnn) h.symm
  · rw [hdiag]
    have hcast : (n : ℂ)=(n : ℝ) := by simp
    rw [hcast,←Complex.ofReal_inv,Complex.ofReal_re]
theorem exists_small_of_matrix_stages (n : ℕ → ℕ)
    (φ : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ →⋆ₐ[ℂ] M)
    (hsize : ∀ N : ℕ, ∃ j, N<n j) {ε : ℝ} (hε : 0<ε) :
    ∃ q∈M, IsStarProjection q ∧ q≠0 ∧ (τ q).re<ε := by
  obtain ⟨N,hN,hNε⟩ := Real.exists_nat_pos_inv_lt hε
  obtain ⟨j,hj⟩ := hsize N
  obtain ⟨q,hqM,hq,hqn,hqt⟩ := exists_matrix_projection M τ hτ h1 (hN.trans hj) (φ j)
  refine ⟨q,hqM,hq,hqn,?_⟩
  rw [hqt]
  have hcastN : (0 : ℝ)<N := by exact_mod_cast hN
  have hcastj : (N : ℝ)<n j := by exact_mod_cast hj
  exact (inv_anti₀ hcastN hcastj.le).trans_lt hNε
theorem noMinimal_of_matrix_stages (hM : FactorCorner.IsFactor M)
    (hfaith : ∀ a∈M, τ (star a*a)=0 → a=0)
    (n : ℕ → ℕ) (φ : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ →⋆ₐ[ℂ] M)
    (hsize : ∀ N : ℕ, ∃ j, N<n j) : DiffuseProjection.HasNoMinimalProjections M := by
  apply FiniteTrace.noMinimal_of_small M τ hM hτ hfaith
  intro ε hε
  exact exists_small_of_matrix_stages M τ hτ h1 n φ hsize hε
end Kadison.MatrixDiffuse
end
end
end
end OAI
-- MatrixColumnCorner
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace Kadison.MatrixColumnCorner
variable {I D : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [CStarAlgebra D]
omit [Nonempty I] in
lemma minimal_projection (i : I) : IsStarProjection (Matrix.single i i (1:ℂ)) := by
  constructor <;> simp [IsIdempotentElem,IsSelfAdjoint,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single]
omit [Nonempty I] in
lemma full_column (φ : Matrix I I ℂ →⋆ₐ[ℂ] D) (i0 : I) :
    (∀ i j, star (φ (Matrix.single i i0 1))*φ (Matrix.single j i0 1)=
      if i=j then φ (Matrix.single i0 i0 1) else 0) ∧
    (∀ i, φ (Matrix.single i0 i0 1)*star (φ (Matrix.single i i0 1))=
      star (φ (Matrix.single i i0 1))) ∧
    ∑ i,φ (Matrix.single i i0 1)*star (φ (Matrix.single i i0 1))=1 := by
  constructor
  · intro i j
    rw [←map_star,←map_mul]
    by_cases hij : i=j
    · subst j; simp [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single]
    · simp [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single,hij]
  constructor
  · intro i
    rw [←map_star,←map_mul]
    simp [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single]
  · simp only [←map_star,←map_mul,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single,star_one,
      Matrix.single_mul_single_same,one_mul,←map_sum,Matrix.sum_single_one,map_one]
lemma trace_minimal [PartialOrder D] [StarOrderedRing D]
    (τ : D →ₚ[ℂ] ℂ) (hτ : ∀ a b, τ (a*b)=τ (b*a)) (h1 : τ 1=1)
    (φ : Matrix I I ℂ →⋆ₐ[ℂ] D) (i : I) :
    τ (φ (Matrix.single i i 1))=(Fintype.card I : ℂ)⁻¹ :=
  MatrixDiffuse.diagonal_trace (τ.toLinearMap.comp φ.toLinearMap)
    (fun x y => by change τ (φ (x*y))=τ (φ (y*x)); simpa only [map_mul] using hτ (φ x) (φ y))
    (by change τ (φ 1)=1; simpa only [map_one] using h1) i
lemma exists_small_stage (J : ℕ → Type*) [∀ n, Fintype (J n)] [∀ n, Nonempty (J n)]
    (hsize : ∀ n q : ℕ, ∃ m, n ≤ m ∧ q ≤ Fintype.card (J m)) {β : ℝ} (hβ : 0<β) :
    ∃ n, (Fintype.card (J n) : ℝ)⁻¹ ≤ β := by
  obtain ⟨q,hq⟩ := exists_nat_gt β⁻¹
  obtain ⟨n,_,hn⟩ := hsize 0 q
  refine ⟨n,?_⟩
  have hcard : (0:ℝ)<Fintype.card (J n) := by exact_mod_cast Fintype.card_pos
  apply (inv_le_comm₀ hcard hβ).mpr
  exact hq.le.trans (by exact_mod_cast hn)
end Kadison.MatrixColumnCorner
namespace Kadison
variable {A : Type*} [CStarAlgebra A] {p : A} (hp : IsStarProjection p)
include hp
lemma projection_symmetry_square : (p+p-1)*(p+p-1)=1 := by
  have h := hp.isIdempotentElem.eq
  noncomm_ring [h]
lemma projection_symmetry_selfadjoint : star (p+p-1)=p+p-1 := by
  simp only [star_sub,star_add,star_one,hp.isSelfAdjoint.star_eq]
def projectionSymmetry : unitary A :=
  ⟨p+p-1,by constructor <;> rw [projection_symmetry_selfadjoint hp,projection_symmetry_square hp]⟩
@[simp] lemma projectionSymmetry_coe : (projectionSymmetry hp : A)=p+p-1 := rfl
lemma projectionSymmetry_half : p=(1/2:ℂ) • (1+(projectionSymmetry hp:A)) := by
  rw [projectionSymmetry_coe,show (1:A)+(p+p-1)=p+p by abel,←two_smul ℂ p,smul_smul]
  norm_num
lemma projectionSymmetry_left : p*(projectionSymmetry hp:A)=p := by
  rw [projectionSymmetry_coe,mul_sub,mul_add,hp.isIdempotentElem.eq,mul_one]
  abel
lemma projectionSymmetry_right : (projectionSymmetry hp:A)*p=p := by
  rw [projectionSymmetry_coe,sub_mul,add_mul,hp.isIdempotentElem.eq,one_mul]
  abel
omit hp in
lemma unitary_dihedral {d s : unitary A} (hd : (d:A)*(d:A)=1) (hs : (s:A)*(s:A)=1) :
    MulAut.conj d (d*s)=(d*s)⁻¹ := by
  have hd' : d*d=1 := Subtype.ext hd
  have hs' : s*s=1 := Subtype.ext hs
  have hdi : d⁻¹=d := inv_eq_of_mul_eq_one_right hd'
  have hsi : s⁻¹=s := inv_eq_of_mul_eq_one_right hs'
  simp only [MulAut.conj_apply,mul_inv_rev,hdi,hsi]
  rw [←mul_assoc,hd',one_mul]
lemma isStarProjection_corner {e : Corner hp} (he : IsStarProjection (e:A)) :
    IsStarProjection e := by
  constructor
  · exact Subtype.ext he.isIdempotentElem.eq
  · exact Subtype.ext he.isSelfAdjoint.star_eq
end Kadison
end
end
end
end OAI
-- RepresentedCornerBound
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder
namespace Kadison.VectorGNS

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (ξ : H)
  (htr : ∀ a b : M,subalgebraTrace M ξ (a*b)=subalgebraTrace M ξ (b*a))
  (hfaith : ∀ a : M,subalgebraTrace M ξ (star a*a)=0 → a=0)
  (hone : subalgebraTrace M ξ 1=1)
variable (D : VonNeumannAlgebra H) (hDM : D.toStarSubalgebra≤M.toStarSubalgebra)
  (R : Bool → StarSubalgebra ℂ M)
abbrev inclusion (D : VonNeumannAlgebra H) (hDM : D.toStarSubalgebra≤M.toStarSubalgebra) :
    D →⋆ₐ[ℂ] M := StarSubalgebra.inclusion hDM
lemma inclusion_projection (q : D) (hq : IsStarProjection (inclusion M D hDM q)) :
    IsStarProjection (q:H →L[ℂ] H) :=
  hq.map M.toStarSubalgebra.subtype
def RepresentedCornerBound (U : H →L[ℂ] H) (c : ℝ) (β : ℂ) : Prop :=
  ∀ q : D,IsStarProjection (q:H →L[ℂ] H) →
    subalgebraTrace D ξ q=β → ∀ a : M,
    (q:H →L[ℂ] H)*a*q=a →
    ‖U*(a:H →L[ℂ] H)-(a:H →L[ℂ] H)*U‖≤c*‖a‖
end Kadison.VectorGNS
end
end
end
end OAI
-- TracialRepresentedCorner
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder
open Filter
namespace Kadison.TracialSequence
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
  (hτ : ∀ a b : A,τ (a*b)=τ (b*a)) (hω : (ω : Filter ℕ)≤atTop)
variable (M : VonNeumannAlgebra (boundedSubspace τ ω))
  (hM : ∀ a : M,(a:boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)∈
    Set.centralizer (Set.centralizer (Set.range (leftRestricted τ ω))))
variable (D : VonNeumannAlgebra (boundedSubspace τ ω))
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (Q : VonNeumannAlgebra K) (j : Q →⋆ₐ[ℂ] A)
  (hDQ : ∀ d : D,(d:boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)∈
    Set.range ((leftRestricted τ ω).comp (mapSequence j)))
include hτ hω hM hDQ in
lemma represented_corner_bound (T : τ.GNS →L[ℂ] τ.GNS)
    {b c β : ℝ} (hb : 0≤b) (hc : 0≤c) (hβ : β<b)
    (hT : ∀ q : Q,IsStarProjection q → (τ (j q)).re≤b →
      ∀ a : A,j q*a*j q=a → ‖T*τ.gnsStarAlgHom a-τ.gnsStarAlgHom a*T‖≤c*‖a‖) :
    VectorGNS.RepresentedCornerBound M (sequenceVacuum τ ω) D (compressed τ ω T) c (β:ℂ) := by
  intro q hq hqt a ha
  have ht : (sequenceTrace τ ω (q:boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)).re<b := by
    change (VectorGNS.subalgebraTrace D (sequenceVacuum τ ω) q).re<b
    rw [hqt,Complex.ofReal_re]
    exact hβ
  exact small_corner_bound τ ω hτ Q j hω T hb hc hT hq (hDQ q) ht (hM a) ha
end Kadison.TracialSequence
end
end
end
end OAI
-- MatrixExpectation
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder BigOperators InnerProductSpace
namespace Kadison.MatrixExpectation
open Matrix TracialGNS
variable {A I : Type*} [CStarAlgebra A] [Fintype I] [DecidableEq I]
variable (φ : Matrix I I ℂ →⋆ₐ[ℂ] A)
def expectation : A →ₗ[ℂ] A :=
  (Fintype.card I:ℂ)⁻¹ • ∑ i,∑ j,
    (LinearMap.mulLeft ℂ (φ (single i j 1))).comp (LinearMap.mulRight ℂ (φ (single j i 1)))
lemma expectation_apply (a : A) : expectation φ a=
    (Fintype.card I:ℂ)⁻¹ • ∑ i,∑ j,φ (single i j 1)*a*φ (single j i 1) := by
  simp only [expectation,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.mulLeft_apply,LinearMap.mulRight_apply,mul_assoc]
lemma star_expectation (a : A) : star (expectation φ a)=expectation φ (star a) := by
  rw [expectation_apply,expectation_apply]
  simp only [star_smul,star_sum,star_mul,←map_star,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_single,star_one,star_inv₀,star_natCast,mul_assoc]
lemma selfAdjoint {a : A} (ha : IsSelfAdjoint a) : IsSelfAdjoint (expectation φ a) := by
  change star (expectation φ a)=expectation φ a
  rw [star_expectation,ha.star_eq]
lemma single_left (a : A) (k l : I) :
    φ (single k l 1)*expectation φ a=
      (Fintype.card I:ℂ)⁻¹ • ∑ j,φ (single k j 1)*a*φ (single j l 1) := by
  rw [expectation_apply,mul_smul_comm,Finset.mul_sum]
  simp only [Finset.mul_sum,←mul_assoc,←map_mul]
  rw [Finset.sum_eq_single l]
  · simp only [single_mul_single_same,one_mul]
  · intro i hi hil
    apply Finset.sum_eq_zero
    intro j hj
    rw [single_mul_single_of_ne 1 k l i hil.symm 1,map_zero,zero_mul,zero_mul]
  · simp
lemma single_right (a : A) (k l : I) :
    expectation φ a*φ (single k l 1)=
      (Fintype.card I:ℂ)⁻¹ • ∑ j,φ (single k j 1)*a*φ (single j l 1) := by
  rw [expectation_apply,smul_mul_assoc,Finset.sum_mul]
  simp only [Finset.sum_mul,mul_assoc,←map_mul]
  rw [Finset.sum_eq_single k]
  · simp only [single_mul_single_same,one_mul]
  · intro i hi hik
    apply Finset.sum_eq_zero
    intro j hj
    rw [single_mul_single_of_ne 1 j i k hik 1,map_zero,mul_zero,mul_zero]
  · simp
lemma commutes (a : A) (x : Matrix I I ℂ) : φ x*expectation φ a=expectation φ a*φ x := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single x]
  conv_rhs => rw [Matrix.matrix_eq_sum_single x]
  simp only [map_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  have hs : single k l (x k l)=(x k l) • single k l (1:ℂ) := by simp
  rw [hs,map_smul,smul_mul_assoc,mul_smul_comm,single_left,single_right]
lemma matrixSandwich (x : Matrix I I ℂ) (i j : I) :
    single i j 1*x*single j i 1=x j j • single i i 1 := by
  ext k l
  by_cases hik : i=k
  · subst k
    by_cases hil : i=l
    · subst l; simp [Matrix.mul_apply,Matrix.single,smul_eq_mul]
    · simp [Matrix.mul_apply,Matrix.single,smul_eq_mul,hil]
  · simp [Matrix.mul_apply,Matrix.single,smul_eq_mul,hik]
lemma matrixSum (x : Matrix I I ℂ) :
    (∑ i,∑ j,single i j 1*x*single j i 1)=x.trace • (1:Matrix I I ℂ) := by
  simp only [matrixSandwich,←Finset.sum_smul]
  simp only [Matrix.trace,Matrix.diag,←Finset.smul_sum,Matrix.sum_single_one]
lemma on_matrix (x : Matrix I I ℂ) :
    expectation φ (φ x)=((Fintype.card I:ℂ)⁻¹*x.trace) • (1:A) := by
  rw [expectation_apply]
  simp only [←map_mul,←map_sum]
  rw [matrixSum,map_smul,map_one,smul_smul]
variable [Nonempty I]
omit [DecidableEq I] in
lemma card_ne : (Fintype.card I:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
lemma fixes (a : A) (ha : ∀ x : Matrix I I ℂ,φ x*a=a*φ x) : expectation φ a=a := by
  rw [expectation_apply]
  have he (i j : I) : φ (single i j 1)*a*φ (single j i 1)=a*φ (single i i 1) := by
    rw [ha,mul_assoc,←map_mul,single_mul_single_same,one_mul]
  have hsum : (∑ i,a*φ (single i i 1))=a := by
    rw [←Finset.mul_sum,←map_sum,Matrix.sum_single_one,map_one,mul_one]
  simp only [he,Finset.sum_const,Finset.card_univ]
  rw [←Finset.smul_sum,hsum,←Nat.cast_smul_eq_nsmul ℂ,smul_smul,
    inv_mul_cancel₀ (card_ne (I:=I)),one_smul]
lemma idempotent (a : A) : expectation φ (expectation φ a)=expectation φ a :=
  fixes φ _ (commutes φ a)
variable [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A,τ (a*b)=τ (b*a))
omit [Nonempty I] in
include hτ in
lemma inner_symm (a b : A) :
    inner ℂ (algebraVector τ (expectation φ a)) (algebraVector τ b)=
      inner ℂ (algebraVector τ a) (algebraVector τ (expectation φ b)) := by
  rw [inner_algebraVector,inner_algebraVector,expectation_apply,expectation_apply]
  simp only [star_smul,star_sum,star_mul,←map_star,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_single,star_one,smul_mul_assoc,mul_smul_comm,
    Finset.sum_mul,Finset.mul_sum,map_smul,map_sum]
  congr 1
  · simp
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    simpa only [mul_assoc] using
      hτ (φ (single j i 1)) (star a*φ (single i j 1)*b)
include hτ in
lemma norm_vector_le (a : A) : ‖algebraVector τ (expectation φ a)‖≤‖algebraVector τ a‖ := by
  have hi := inner_symm φ τ hτ a (expectation φ a)
  rw [idempotent] at hi
  have hr := congrArg (RCLike.re : ℂ → ℝ) hi
  rw [←norm_sq_eq_re_inner (𝕜:=ℂ)] at hr
  have hb := re_inner_le_norm (𝕜:=ℂ) (algebraVector τ a) (algebraVector τ (expectation φ a))
  have h0 := norm_nonneg (algebraVector τ (expectation φ a))
  nlinarith [norm_nonneg (algebraVector τ a)]
include hτ in
lemma trace_preserving (a : A) : τ (expectation φ a)=τ a := by
  have he := fixes φ (1:A) (fun x => by rw [mul_one,one_mul])
  have hi := inner_symm φ τ hτ 1 a
  rw [he] at hi
  simpa only [inner_algebraVector,star_one,one_mul] using hi.symm
include hτ in
lemma on_matrix_trace (hone : τ 1=1) (x : Matrix I I ℂ) :
    expectation φ (φ x)=τ (φ x) • (1:A) := by
  have ht := trace_preserving φ τ hτ (φ x)
  rw [on_matrix,map_smul,hone,smul_eq_mul,mul_one] at ht
  rw [on_matrix,ht]
end Kadison.MatrixExpectation
end
end
end
end OAI
-- MatrixExpectationNested
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder BigOperators InnerProductSpace
namespace Kadison.MatrixExpectation
open TracialGNS
variable {A I J : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]
variable (φ : Matrix I I ℂ →⋆ₐ[ℂ] A) (ψ : Matrix J J ℂ →⋆ₐ[ℂ] A)
  (hsub : φ.range≤ψ.range)
omit [PartialOrder A] [StarOrderedRing A] [Nonempty J] in
include hsub in
lemma nested_fixed (a : A) : expectation φ (expectation ψ a)=expectation ψ a := by
  apply fixes
  intro x
  obtain ⟨y,hy⟩ := hsub (show φ x∈φ.range from ⟨x,rfl⟩)
  change ψ y=φ x at hy
  rw [←hy]
  exact commutes ψ a y
variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A,τ (a*b)=τ (b*a))
omit [Nonempty J] in
include hsub hτ in
lemma nested_vector (a : A) :
    algebraVector τ (expectation ψ (expectation φ a))=algebraVector τ (expectation ψ a) := by
  apply (algebraVector_dense τ).eq_of_inner_left ℂ
  intro b
  rw [inner_symm ψ τ hτ,inner_symm φ τ hτ,nested_fixed φ ψ hsub,inner_symm ψ τ hτ]
omit [PartialOrder A] [StarOrderedRing A] in
lemma fixes_scalar (z : ℂ) : expectation φ (z • (1:A))=z • (1:A) := by
  rw [map_smul,fixes φ 1 (fun x => by rw [mul_one,one_mul])]
include hsub hτ in
lemma nested_norm_le (a : A) (z : ℂ) :
    ‖algebraVector τ (expectation ψ a-z • (1:A))‖≤
      ‖algebraVector τ (expectation φ a-z • (1:A))‖ := by
  have he : algebraVector τ (expectation ψ (expectation φ a-z • (1:A)))=
      algebraVector τ (expectation ψ a-z • (1:A)) := by
    rw [map_sub,fixes_scalar,map_sub,map_sub,nested_vector φ ψ hsub τ hτ]
  rw [←he]
  exact norm_vector_le ψ τ hτ _
end Kadison.MatrixExpectation
end
end
end
end OAI
-- ProjectionRounding
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology BigOperators
namespace Kadison.NormalGNS
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
variable (hτ : ∀ a b : M, τ (a*b)=τ (b*a)) (hnormal : BoundedWOTContinuous M τ)
variable (hfaith : ∀ a : M, τ (star a*a)=0 → a=0)
include hτ hnormal hfaith in
theorem exists_rational_subprojection (hM : DiffuseProjection.HasNoMinimalProjections M)
    (e : M) (he : IsStarProjection e) (b : ℕ) (hb : 0<b) :
    ∃ (n : ℕ) (p : M), IsStarProjection p ∧ p≤e ∧
      (τ p).re=(n:ℝ)/(b:ℝ) ∧ (τ (e-p)).re<1/(b:ℝ) := by
  let n := ⌊(b:ℝ)*(τ e).re⌋₊
  have hbR : (0:ℝ)<b := Nat.cast_pos.mpr hb
  have he0 : 0≤(τ e).re := (τ.map_nonneg he.nonneg).1
  have hn : (n:ℝ)≤(b:ℝ)*(τ e).re := Nat.floor_le (mul_nonneg hbR.le he0)
  have hnt : (n:ℝ)/(b:ℝ)≤(τ e).re := (div_le_iff₀ hbR).mpr (by simpa only [mul_comm] using hn)
  obtain ⟨p,hp,hpe,hpt⟩ := exists_prescribed_projection_trace M τ hτ hnormal hfaith
    hM e he (div_nonneg (Nat.cast_nonneg _) hbR.le) hnt
  refine ⟨n,p,hp,hpe,hpt,?_⟩
  rw [map_sub,Complex.sub_re,hpt]
  apply (lt_div_iff₀ hbR).mpr
  have hlt : (b:ℝ)*(τ e).re<(n:ℝ)+1 := Nat.lt_floor_add_one _
  have hcancel : (n:ℝ)/(b:ℝ)*(b:ℝ)=(n:ℝ) := div_mul_cancel₀ _ hbR.ne'
  nlinarith
end Kadison.NormalGNS
namespace Kadison.ProjectionSum
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {I : Type*} [Fintype I]
omit [PartialOrder A] [StarOrderedRing A] in
lemma projection_sum (p : I → A) (hp : ∀ i,IsStarProjection (p i))
    (ho : ∀ i j,i≠j → p i*p j=0) : IsStarProjection (∑ i,p i) := by
  classical
  constructor
  · change (∑ i,p i)*(∑ i,p i)=∑ i,p i
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum,Finset.sum_eq_single i]
    · exact (hp i).isIdempotentElem.eq
    · intro j hj hji; exact ho i j hji.symm
    · simp
  · change star (∑ i,p i)=∑ i,p i
    simp only [star_sum]
    exact Finset.sum_congr rfl (fun i _ => (hp i).isSelfAdjoint.star_eq)
lemma subprojections_orthogonal {p q e f : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (hpe : p≤e) (hqf : q≤f) (hef : e*f=0) : p*q=0 := by
  have hb := (hp.le_iff_mul_eq_left he).mp hpe
  have hc := (hq.le_iff_mul_eq_right hf).mp hqf
  calc
    p*q=(p*e)*(f*q) := by rw [hb,hc]
    _=p*(e*f)*q := by simp only [mul_assoc]
    _=0 := by rw [hef,mul_zero,zero_mul]
lemma projection_sum_le (p q : I → A) (h : ∀ i,p i≤q i) : ∑ i,p i≤∑ i,q i :=
  Finset.sum_le_sum (fun i _ => h i)
lemma vector_projection_norm_sq (τ : A →ₚ[ℂ] ℂ) {p : A} (hp : IsStarProjection p) :
    ‖TracialGNS.algebraVector τ p‖^2=(τ p).re := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),TracialGNS.inner_algebraVector,
    hp.isSelfAdjoint.star_eq,hp.isIdempotentElem.eq]
  rfl
end Kadison.ProjectionSum
end
end
end
end OAI
-- EqualTraceRefinement
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder BigOperators
namespace Kadison.NormalGNS
open ProjectionSum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
variable (hτ : ∀ a b : M, τ (a*b)=τ (b*a)) (hnormal : BoundedWOTContinuous M τ)
variable (hfaith : ∀ a : M, τ (star a*a)=0 → a=0) (hone : τ 1=1)
variable {J : Type} [Fintype J]
include hτ hnormal hfaith hone in
theorem equal_trace_refinement (hM : DiffuseProjection.HasNoMinimalProjections M)
    (p : J → M) (hp : ∀ j,IsStarProjection (p j))
    (horth : ∀ j k,j≠k → p j*p k=0) (hsum : ∑ j,p j=1)
    (b : ℕ) (hb : 0<b) :
    ∃ (I : Type) (_ : Fintype I) (q : I → M) (s : J → M),
      (∀ i,IsStarProjection (q i) ∧ (τ (q i)).re=1/(b:ℝ)) ∧
      (∀ i k,i≠k → q i*q k=0) ∧ (∑ i,q i)=1 ∧
      (∀ j,IsStarProjection (s j) ∧ s j≤p j ∧ (τ (p j-s j)).re<1/(b:ℝ) ∧
        s j∈StarAlgebra.adjoin ℂ (Set.range q)) := by
  classical
  have hbR : (0:ℝ)<b := Nat.cast_pos.mpr hb
  choose n s hs hsp hts herror using fun j =>
    exists_rational_subprojection M τ hτ hnormal hfaith hM (p j) (hp j) b hb
  have hsorth : ∀ j k,j≠k → s j*s k=0 := fun j k hjk =>
    subprojections_orthogonal (hs j) (hs k) (hp j) (hp k) (hsp j) (hsp k) (horth j k hjk)
  let S : M := ∑ j,s j
  have hS : IsStarProjection S := projection_sum s hs hsorth
  have hSle : S≤1 := by simpa only [hsum] using projection_sum_le s p hsp
  have htS : (τ S).re=(∑ j,n j : ℕ)/(b:ℝ) := by
    change (τ (∑ j,s j)).re=_
    rw [map_sum]
    change Complex.reAddGroupHom (∑ j,τ (s j))=_
    rw [map_sum]
    change (∑ j,(τ (s j)).re)=_
    simp only [hts,←Finset.sum_div,Nat.cast_sum]
  have hN : (∑ j,n j)≤b := by
    have hnonneg := (τ.map_nonneg (sub_nonneg.mpr hSle)).1
    rw [map_sub,Complex.sub_re,hone,Complex.one_re,Complex.zero_re,htS] at hnonneg
    have h : ((∑ j,n j : ℕ):ℝ)≤(b:ℝ) := by
      have hh := (div_le_iff₀ hbR).mp (show ((∑ j,n j : ℕ):ℝ)/(b:ℝ)≤1 by linarith)
      simpa only [one_mul] using hh
    exact_mod_cast h
  let m : ℕ := b-∑ j,n j
  have hrem : IsStarProjection (1-S) := hS.one_sub
  have htrem : (τ (1-S)).re=(m:ℝ)*(1/(b:ℝ)) := by
    rw [map_sub,Complex.sub_re,hone,Complex.one_re,htS]
    dsimp [m]
    rw [Nat.cast_sub hN]
    field_simp
  have hpart (j : J) : ∃ r : Fin (n j) → M,
      (∀ k,IsStarProjection (r k) ∧ r k ≤ s j ∧ (τ (r k)).re=1/(b:ℝ)) ∧
      (∀ k l,k≠l → r k*r l=0) ∧ ∑ k,r k=s j := by
    apply exists_projection_partition M τ hτ hnormal hfaith hM (n j) (s j) (hs j)
      (by positivity : (0:ℝ)≤1/(b:ℝ))
    rw [hts]; ring
  choose r hr hrorth hrsum using hpart
  obtain ⟨z,hz,hzorth,hzsum⟩ := exists_projection_partition M τ hτ hnormal hfaith hM
    m (1-S) hrem (by positivity : (0:ℝ)≤1/(b:ℝ)) htrem
  let I := (Σ j : J,Fin (n j)) ⊕ Fin m
  let q : I → M := Sum.elim (fun i => r i.1 i.2) z
  have hleS (j : J) (k : Fin (n j)) : r j k≤S :=
    (hr j k).2.1.trans (Finset.single_le_sum (fun l _ => (hs l).nonneg) (Finset.mem_univ j))
  have hcross (j : J) (k : Fin (n j)) (l : Fin m) : r j k*z l=0 :=
    subprojections_orthogonal (hr j k).1 (hz l).1 hS hrem (hleS j k) (hz l).2.1
      hS.mul_one_sub_self
  refine ⟨I,inferInstance,q,s,?_,?_,?_,?_⟩
  · intro i
    cases i with
    | inl i => exact ⟨(hr i.1 i.2).1,(hr i.1 i.2).2.2⟩
    | inr i => exact ⟨(hz i).1,(hz i).2.2⟩
  · intro i k hik
    cases i with
    | inl i =>
      cases k with
      | inl k =>
        obtain ⟨j,a⟩ := i
        obtain ⟨l,c⟩ := k
        change r j a*r l c=0
        by_cases hjl : j=l
        · subst l
          exact hrorth j a c (fun hac => hik (by subst c; rfl))
        · exact subprojections_orthogonal (hr j a).1 (hr l c).1 (hs j) (hs l)
            (hr j a).2.1 (hr l c).2.1 (hsorth j l hjl)
      | inr k => exact hcross i.1 i.2 k
    | inr i =>
      cases k with
      | inl k =>
        change z i*r k.1 k.2=0
        simpa only [star_mul,(hr k.1 k.2).1.isSelfAdjoint.star_eq,
          (hz i).1.isSelfAdjoint.star_eq,star_zero] using congrArg star (hcross k.1 k.2 i)
      | inr k => exact hzorth i k (fun he => hik (congrArg Sum.inr he))
  · change (∑ i : (Σ j : J,Fin (n j)) ⊕ Fin m,Sum.elim (fun i => r i.1 i.2) z i)=1
    rw [Fintype.sum_sum_type,Fintype.sum_sigma]
    change (∑ j,∑ k,r j k)+(∑ k,z k)=1
    simp only [hrsum,hzsum]
    change S+(1-S)=1
    abel
  · intro j
    refine ⟨hs j,hsp j,herror j,?_⟩
    rw [←hrsum j]
    apply (StarAlgebra.adjoin ℂ (Set.range q)).sum_mem
    intro k hk
    exact StarAlgebra.subset_adjoin ℂ (Set.range q) ⟨Sum.inl ⟨j,k⟩,rfl⟩
end Kadison.NormalGNS
end
end
end
end OAI
-- ProjectionPartition
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators
namespace Kadison.SpectralPartition
variable {R : Type*} [Ring R] [StarRing R]
omit [StarRing R] in
lemma swap_middle (a b c d : R) (hc : Commute b c) :
    (a*b)*(c*d)=(a*c)*(b*d) := by
  calc
    (a*b)*(c*d)=a*((b*c)*d) := by simp only [mul_assoc]
    _=a*((c*b)*d) := by rw [hc.eq]
    _=(a*c)*(b*d) := by simp only [mul_assoc]
def splitPiece (p : R) (b : Bool) : R := if b then p else 1-p
lemma splitPiece_projection {p : R} (hp : IsStarProjection p) (b : Bool) :
    IsStarProjection (splitPiece p b) := by
  cases b
  · exact hp.one_sub
  · exact hp
omit [StarRing R] in
lemma splitPiece_commute {p a : R} (h : Commute a p) (b : Bool) :
    Commute a (splitPiece p b) := by
  cases b
  · exact (Commute.one_right a).sub_right h
  · exact h
lemma splitPiece_orthogonal {p : R} (hp : IsStarProjection p) {b c : Bool} (h : b≠c) :
    splitPiece p b*splitPiece p c=0 := by
  cases b <;> cases c <;> simp_all [splitPiece,mul_sub,sub_mul,hp.isIdempotentElem.eq]
omit [StarRing R] in
lemma splitPiece_sum (p : R) : (∑ b : Bool,splitPiece p b)=1 := by
  simp [splitPiece]
theorem exists_partition (n : ℕ) (p : Fin n → R)
    (hp : ∀ i,IsStarProjection (p i)) (hc : ∀ i j,Commute (p i) (p j)) :
    ∃ (J : Type) (_ : Fintype J) (e : J → R),
      (∀ j,IsStarProjection (e j)) ∧
      (∀ j k,j≠k → e j*e k=0) ∧
      (∑ j,e j)=1 ∧
      (∀ i,∃ χ : J → Bool,p i=∑ j,if χ j then e j else 0) ∧
      (∀ a : R,(∀ i,Commute a (p i)) → ∀ j,Commute a (e j)) := by
  classical
  induction n with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => 1,fun _ => IsStarProjection.one R,?_,?_,?_,?_⟩
    · intro j k h; exact (h (Subsingleton.elim _ _)).elim
    · simp
    · intro i; exact Fin.elim0 i
    · intro a h j; exact Commute.one_right a
  | succ n ih =>
    obtain ⟨J,hJ,e,he,ho,hs,hr,ha⟩ := ih (fun i => p i.succ)
      (fun i => hp i.succ) (fun i j => hc i.succ j.succ)
    let : Fintype J := hJ
    have hpe (j : J) : Commute (p 0) (e j) := ha (p 0) (fun i => hc 0 i.succ) j
    let f : Bool × J → R := fun j => splitPiece (p 0) j.1*e j.2
    refine ⟨Bool×J,inferInstance,f,?_,?_,?_,?_,?_⟩
    · intro j
      exact (splitPiece_projection (hp 0) j.1).mul (he j.2)
        (splitPiece_commute (hpe j.2).symm j.1).symm
    · rintro ⟨b,j⟩ ⟨c,k⟩ h
      change (splitPiece (p 0) b*e j)*(splitPiece (p 0) c*e k)=0
      rw [swap_middle _ _ _ _ (splitPiece_commute (hpe j).symm c)]
      by_cases hj : j=k
      · have hbc : b≠c := fun hb => h (Prod.ext hb hj)
        rw [splitPiece_orthogonal (hp 0) hbc,zero_mul]
      · rw [ho j k hj,mul_zero]
    · change (∑ j : Bool×J,splitPiece (p 0) j.1*e j.2)=1
      rw [Fintype.sum_prod_type]
      simp only [←Finset.mul_sum,hs,mul_one]
      exact splitPiece_sum _
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · refine ⟨fun j => j.1,?_⟩
        change p 0=∑ j : Bool×J,if j.1 then splitPiece (p 0) j.1*e j.2 else 0
        rw [Fintype.sum_prod_type,Fintype.sum_bool]
        simp only [Bool.false_eq_true,↓reduceIte,Finset.sum_const_zero,add_zero,splitPiece]
        rw [←Finset.mul_sum,hs,mul_one]
      · obtain ⟨χ,hχ⟩ := hr i
        refine ⟨fun j => χ j.2,?_⟩
        change p i.succ=∑ j : Bool×J,if χ j.2 then splitPiece (p 0) j.1*e j.2 else 0
        rw [Fintype.sum_prod_type,Fintype.sum_bool]
        simp only [splitPiece,↓reduceIte]
        rw [←Finset.sum_add_distrib,hχ]
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hh : χ j=true
        · simp only [hh,Bool.false_eq_true,↓reduceIte,←add_mul]
          have hz : p 0+(1-p 0)=1 := by abel
          rw [hz,one_mul]
        · simp [hh]
    · intro a h j
      exact (splitPiece_commute (h 0) j.1).mul_right
        (ha a (fun i => h i.succ) j.2)
end Kadison.SpectralPartition
end
end
end
end OAI
-- ProjectionWeighted
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators
namespace Kadison.SpectralPartition
variable {R : Type*} [Ring R] [StarRing R] [Module ℝ R]
theorem exists_weighted_partition (n : ℕ) (p : Fin n → R) (c : Fin n → ℝ)
    (hp : ∀ i,IsStarProjection (p i)) (hc : ∀ i j,Commute (p i) (p j)) :
    ∃ (J : Type) (_ : Fintype J) (e : J → R) (d : J → ℝ),
      (∀ j,IsStarProjection (e j)) ∧
      (∀ j k,j≠k → e j*e k=0) ∧ (∑ j,e j)=1 ∧
      (∑ i,c i • p i)=∑ j,d j • e j ∧
      (∀ a : R,(∀ i,Commute a (p i)) → ∀ j,Commute a (e j)) := by
  classical
  obtain ⟨J,hJ,e,he,ho,hs,hr,ha⟩ := exists_partition n p hp hc
  let : Fintype J := hJ
  choose χ hχ using hr
  refine ⟨J,hJ,e,(fun j => ∑ i,if χ i j then c i else 0),he,ho,hs,?_,ha⟩
  calc
    (∑ i,c i • p i)=∑ i,∑ j,if χ i j then c i • e j else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hχ i,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hh : χ i j=true <;> simp [hh]
    _=∑ j,∑ i,if χ i j then c i • e j else 0 := Finset.sum_comm
    _=∑ j,(∑ i,if χ i j then c i else 0) • e j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hh : χ i j=true <;> simp [hh]
end Kadison.SpectralPartition
end
end
end
end OAI
-- DyadicSpectral
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder Topology BigOperators
namespace Kadison.Polar
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def binaryRemainder (T : H →L[ℂ] H) : H →L[ℂ] H := T+T-halfCut T
lemma binaryRemainder_nonneg {T : H →L[ℂ] H} (hT : 0≤T) : 0≤binaryRemainder T := by
  let p := halfCut T
  have hp := isProjection_halfCut T
  have hc := halfCut_commute (IsSelfAdjoint.of_nonneg hT)
  have he : binaryRemainder T=(T+T-1)⁺+(1-p)*(T+T) := by
    rw [←halfCut_mul_shift (IsSelfAdjoint.of_nonneg hT)]
    change T+T-p=p*(T+T-1)+(1-p)*(T+T)
    noncomm_ring
  rw [he]
  exact add_nonneg (CFC.posPart_nonneg _) (Commute.mul_nonneg
    (sub_nonneg.mpr hp.le_one) (add_nonneg hT hT)
    (((Commute.one_left T).sub_left hc).add_right ((Commute.one_left T).sub_left hc)))
lemma binaryRemainder_le_one {T : H →L[ℂ] H} (hT : 0≤T) (hT1 : T≤1) :
    binaryRemainder T≤1 := by
  let b := T+T-1
  let p := halfCut T
  have hb : IsSelfAdjoint b := ((IsSelfAdjoint.of_nonneg hT).add
    (IsSelfAdjoint.of_nonneg hT)).sub (IsSelfAdjoint.one _)
  have hp := isProjection_halfCut T
  have hc := halfCut_commute (IsSelfAdjoint.of_nonneg hT)
  have hnb : b⁻=p*b-b := by
    rw [show p*b=b⁺ from halfCut_mul_shift (IsSelfAdjoint.of_nonneg hT)]
    calc
      b⁻=b⁺-(b⁺-b⁻) := by abel
      _=b⁺-b := by rw [CFC.posPart_sub_negPart b hb]
  have he : 1-binaryRemainder T=p*((1-T)+(1-T))+b⁻ := by
    rw [hnb]
    change 1-(T+T-p)=p*((1-T)+(1-T))+(p*(T+T-1)-(T+T-1))
    noncomm_ring
  apply sub_nonneg.mp
  rw [he]
  exact add_nonneg (Commute.mul_nonneg hp.nonneg (add_nonneg (sub_nonneg.mpr hT1)
    (sub_nonneg.mpr hT1)) ((Commute.one_right p).sub_right hc |>.add_right
      ((Commute.one_right p).sub_right hc))) (CFC.negPart_nonneg b)
lemma halfCut_commutes {T A : H →L[ℂ] H} (hTA : Commute T A) (hTAstar : Commute T (star A)) :
    Commute (halfCut T) A := by
  let b := T+T-1
  have hb : Commute b A := (hTA.add_left hTA).sub_left (Commute.one_left A)
  have hbs : Commute b (star A) := (hTAstar.add_left hTAstar).sub_left (Commute.one_left (star A))
  change Commute (rightSupport b⁺) A
  simpa only [partialIsometry_of_nonneg (CFC.posPart_nonneg b)] using
    partialIsometry_commutes b⁺ A (hb.cfcₙ_real (·⁺)) (hbs.cfcₙ_real (·⁺))
def dyadicRemainder (T : H →L[ℂ] H) : ℕ → H →L[ℂ] H
  | 0 => T
  | n+1 => binaryRemainder (dyadicRemainder T n)
lemma dyadicRemainder_bounds {T : H →L[ℂ] H} (hT : 0≤T) (hT1 : T≤1) (n : ℕ) :
    0≤dyadicRemainder T n ∧ dyadicRemainder T n≤1 := by
  induction n with
  | zero => exact ⟨hT,hT1⟩
  | succ n ih => exact ⟨binaryRemainder_nonneg ih.1,binaryRemainder_le_one ih.1 ih.2⟩
lemma dyadicRemainder_mem (M : VonNeumannAlgebra H) {T : H →L[ℂ] H} (hT : T∈M) (n : ℕ) :
    dyadicRemainder T n∈M := by
  induction n with
  | zero => exact hT
  | succ n ih => exact M.toStarSubalgebra.sub_mem (M.add_mem ih ih) (halfCut_mem M ih)
def dyadicStep (T : H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  ∑ i∈Finset.range n, ((2:ℝ)⁻¹^(i+1)) • halfCut (dyadicRemainder T i)
lemma dyadicStep_remainder (T : H →L[ℂ] H) (n : ℕ) :
    T-dyadicStep T n=((2:ℝ)⁻¹^n) • dyadicRemainder T n := by
  induction n with
  | zero => simp [dyadicStep,dyadicRemainder]
  | succ n ih =>
    rw [dyadicStep,Finset.sum_range_succ]
    rw [←dyadicStep]
    change T-(dyadicStep T n+_)=_
    rw [sub_add_eq_sub_sub,ih]
    simp only [dyadicRemainder,binaryRemainder,smul_sub,smul_add,pow_succ]
    module
lemma dyadicStep_norm_error {T : H →L[ℂ] H} (hT : 0≤T) (hT1 : T≤1) (n : ℕ) :
    ‖T-dyadicStep T n‖≤(2:ℝ)⁻¹^n := by
  rw [dyadicStep_remainder,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hb := dyadicRemainder_bounds hT hT1 n
  exact mul_le_of_le_one_right (by positivity) ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hb.1).mpr hb.2)
lemma dyadicRemainder_commutes {T A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hTA : Commute T A) (n : ℕ) : Commute (dyadicRemainder T n) A := by
  induction n with
  | zero => exact hTA
  | succ n ih =>
    exact (ih.add_left ih).sub_left (halfCut_commutes ih (by simpa only [hA.star_eq] using ih))
lemma dyadicCut_commutes_original {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (n : ℕ) :
    Commute (halfCut (dyadicRemainder T n)) T := by
  have hc := dyadicRemainder_commutes hT (Commute.refl T) n
  exact halfCut_commutes hc (by simpa only [hT.star_eq] using hc)
lemma dyadicCuts_commute {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (n m : ℕ) :
    Commute (halfCut (dyadicRemainder T n)) (halfCut (dyadicRemainder T m)) := by
  have hp : IsSelfAdjoint (halfCut (dyadicRemainder T m)) :=
    (isProjection_halfCut _).isSelfAdjoint
  have hc := dyadicRemainder_commutes hp (dyadicCut_commutes_original hT m).symm n
  exact halfCut_commutes hc (by simpa only [hp.star_eq] using hc)
theorem exists_positive_spectral_sum (M : VonNeumannAlgebra H)
    {T : H →L[ℂ] H} (hTM : T∈M) (hT : 0≤T) (hT1 : T≤1) {ε : ℝ} (hε : 0<ε) :
    ∃ n : ℕ, ∃ p : Fin n → H →L[ℂ] H, ∃ c : Fin n → ℝ,
      (∀ i,p i∈M ∧ IsStarProjection (p i)) ∧
      (∀ i j,Commute (p i) (p j)) ∧ ‖T-∑ i,c i • p i‖<ε := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2:ℝ)⁻¹<1)
  refine ⟨n,fun i => halfCut (dyadicRemainder T i.val),fun i => (2:ℝ)⁻¹^(i.val+1),
    fun i => ⟨halfCut_mem M (dyadicRemainder_mem M hTM i.val),isProjection_halfCut _⟩,
    fun i j => dyadicCuts_commute (IsSelfAdjoint.of_nonneg hT) i.val j.val,?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    (2:ℝ)⁻¹^(i+1) • halfCut (dyadicRemainder T i))]
  exact (dyadicStep_norm_error hT hT1 n).trans_lt hn
end Kadison.Polar
end
end
end
end OAI
-- SelfAdjointSpectral
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder BigOperators
namespace Kadison.Polar
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma normalized_positive_general {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {T : A} (hT : IsSelfAdjoint T) :
    0≤(2*‖T‖+1)⁻¹ • (T+‖T‖ • (1 : A)) ∧
    (2*‖T‖+1)⁻¹ • (T+‖T‖ • (1 : A))≤1 := by
  have hn : 0<2*‖T‖+1 := by positivity
  have hlo : -(‖T‖ • (1 : A))≤T := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hT.neg_algebraMap_norm_le_self
  have hhi : T≤‖T‖ • (1 : A) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hT.le_algebraMap_norm_self
  have hpos : 0≤T+‖T‖ • (1 : A) := by
    simpa only [neg_add_cancel] using _root_.add_le_add_left hlo (‖T‖ • (1 : A))
  refine ⟨smul_nonneg (inv_nonneg.mpr hn.le) hpos,?_⟩
  have hbound : T+‖T‖ • (1 : A)≤(2*‖T‖+1) • (1 : A) := by
    calc
      T+‖T‖ • (1 : A)≤‖T‖ • (1 : A)+‖T‖ • (1 : A) := _root_.add_le_add_left hhi _
      _=(2*‖T‖) • (1 : A) := by module
      _≤(2*‖T‖+1) • (1 : A) := smul_le_smul_of_nonneg_right (by linarith) zero_le_one
  have h := smul_le_smul_of_nonneg_left hbound (inv_nonneg.mpr hn.le)
  simpa only [smul_smul,inv_mul_cancel₀ hn.ne',one_smul] using h
theorem exists_selfadjoint_spectral_sum (M : VonNeumannAlgebra H)
    {T : H →L[ℂ] H} (hTM : T∈M) (hT : IsSelfAdjoint T) {ε : ℝ} (hε : 0<ε) :
    ∃ n : ℕ, ∃ p : Fin n → H →L[ℂ] H, ∃ c : Fin n → ℝ,
      (∀ i,p i∈M ∧ IsStarProjection (p i)) ∧
      (∀ i j,Commute (p i) (p j)) ∧ ‖T-∑ i,c i • p i‖<ε := by
  classical
  let r : ℝ := 2*‖T‖+1
  have hr : 0<r := by dsimp [r]; positivity
  let S : H →L[ℂ] H := r⁻¹ • (T+‖T‖ • (1 : H →L[ℂ] H))
  have hh : ‖T‖ • (1 : H →L[ℂ] H)∈M :=
    (M.toSubalgebra.restrictScalars ℝ).smul_mem M.one_mem ‖T‖
  have hSM : S∈M :=
    (M.toSubalgebra.restrictScalars ℝ).smul_mem (M.add_mem hTM hh) r⁻¹
  have hb := normalized_positive_general hT
  obtain ⟨n,p,c,hp,hc,he⟩ := exists_positive_spectral_sum M hSM hb.1 hb.2 (div_pos hε hr)
  let q : Fin (n+1) → H →L[ℂ] H := Fin.cons 1 p
  let d : Fin (n+1) → ℝ := Fin.cons (-‖T‖) (fun i => r*c i)
  refine ⟨n+1,q,d,?_,?_,?_⟩
  · intro i
    refine Fin.cases ⟨M.one_mem,IsStarProjection.one _⟩ (fun j => hp j) i
  · intro i j
    refine Fin.cases (Commute.one_left _) (fun i => ?_) i
    exact Fin.cases (Commute.one_right _) (fun j => hc i j) j
  · have heq : T-∑ i,d i • q i=r • (S-∑ i,c i • p i) := by
      rw [Fin.sum_univ_succ]
      simp only [d,q,Fin.cons_zero,Fin.cons_succ,smul_sub,Finset.smul_sum,smul_smul]
      have hid : r • S=T+‖T‖ • (1 : H →L[ℂ] H) := by
        dsimp [S]; rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
      rw [hid]
      module
    rw [heq,norm_smul,Real.norm_of_nonneg hr.le]
    exact (mul_lt_mul_of_pos_left he hr).trans_eq (mul_div_cancel₀ ε hr.ne')
end Kadison.Polar
end
end
end
end OAI
-- SpectralStep
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder BigOperators
namespace Kadison.SpectralPartition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem exists_spectral_step (M : VonNeumannAlgebra H) (T : H →L[ℂ] H)
    (hTM : T∈M) (hT : IsSelfAdjoint T) {ε : ℝ} (hε : 0<ε) :
    ∃ (J : Type) (_ : Fintype J) (p : J → H →L[ℂ] H) (c : J → ℝ),
      (∀ j,p j∈M ∧ IsStarProjection (p j)) ∧
      (∀ j k,j≠k → p j*p k=0) ∧ (∑ j,p j)=1 ∧
      ‖T-∑ j,c j • p j‖<ε := by
  classical
  obtain ⟨n,p,c,hp,hc,he⟩ := Polar.exists_selfadjoint_spectral_sum M hTM hT hε
  obtain ⟨J,hJ,e,d,hproj,horth,hsum,heq,hcomm⟩ := exists_weighted_partition n p c
    (fun i => (hp i).2) hc
  let : Fintype J := hJ
  refine ⟨J,hJ,e,d,?_,horth,hsum,?_⟩
  · intro j
    refine ⟨?_,hproj j⟩
    change e j∈M.toStarSubalgebra.carrier
    rw [←M.centralizer_centralizer']
    intro a ha
    exact (hcomm a (fun i => (ha (p i) (hp i).1).symm) j).eq
  · rwa [←heq]
theorem exists_spectral_step_subtype (M : VonNeumannAlgebra H) (T : M)
    (hT : IsSelfAdjoint T) {ε : ℝ} (hε : 0<ε) :
    ∃ (J : Type) (_ : Fintype J) (p : J → M) (c : J → ℝ),
      (∀ j,IsStarProjection (p j)) ∧
      (∀ j k,j≠k → p j*p k=0) ∧ (∑ j,p j)=1 ∧
      ‖T-∑ j,(c j:ℂ) • p j‖<ε := by
  classical
  obtain ⟨J,hJ,p,c,hp,ho,hs,he⟩ := exists_spectral_step M T T.property
    (hT.map M.toStarSubalgebra.subtype) hε
  let : Fintype J := hJ
  let q : J → M := fun j => ⟨p j,(hp j).1⟩
  refine ⟨J,hJ,q,c,?_,?_,?_,?_⟩
  · intro j
    constructor
    · exact Subtype.ext (hp j).2.isIdempotentElem.eq
    · exact Subtype.ext (hp j).2.isSelfAdjoint.star_eq
  · intro j k hjk
    exact Subtype.ext (ho j k hjk)
  · apply Subtype.ext
    change M.toStarSubalgebra.subtype (∑ j,q j)=M.toStarSubalgebra.subtype 1
    rw [map_sum,map_one]
    exact hs
  · change ‖(T : H →L[ℂ] H)-((∑ j,(c j:ℂ) • q j : M) : H →L[ℂ] H)‖<ε
    change ‖(T : H →L[ℂ] H)-M.toStarSubalgebra.subtype (∑ j,(c j:ℂ) • q j)‖<ε
    simp only [map_sum,Complex.coe_smul]
    exact he
end Kadison.SpectralPartition
end
end
end
end OAI
-- MatrixApproximation
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder BigOperators
namespace Kadison.MatrixApproximation
open TracialGNS ProjectionSum
section Norm
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ)
lemma vector_norm_le (hone : τ 1=1) (a : A) : ‖algebraVector τ a‖≤‖a‖ := by
  rw [algebraVector_apply,←left_vacuum]
  calc
    _≤‖τ.gnsStarAlgHom a‖*‖vacuum τ‖ := ContinuousLinearMap.le_opNorm _ _
    _≤‖a‖ := by rw [vacuum_norm τ hone,mul_one]; exact NonUnitalStarAlgHom.norm_apply_le _ a
lemma step_error {J : Type*} [Fintype J] (p s : J → A) (c : J → ℝ)
    (hp : ∀ j,IsStarProjection (p j)) (hs : ∀ j,IsStarProjection (s j))
    (hsp : ∀ j,s j ≤ p j) {d : ℝ} (hd : 0≤d)
    (ht : ∀ j,(τ (p j-s j)).re≤d^2) :
    ‖algebraVector τ ((∑ j,(c j:ℂ) • p j)-(∑ j,(c j:ℂ) • s j))‖≤(∑ j,‖c j‖)*d := by
  have hn (j : J) : ‖algebraVector τ (p j-s j)‖≤d := by
    have hproj := ((hs j).le_iff_sub (hp j)).mp (hsp j)
    have hsq := vector_projection_norm_sq τ hproj
    have hn0 := norm_nonneg (algebraVector τ (p j-s j))
    nlinarith [ht j]
  rw [←Finset.sum_sub_distrib]
  simp only [←smul_sub,map_sum,map_smul]
  calc
    _≤∑ j,‖(c j:ℂ) • algebraVector τ (p j-s j)‖ := norm_sum_le _ _
    _≤∑ j,‖c j‖*d := Finset.sum_le_sum (fun j _ => by
      rw [norm_smul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hn j) (norm_nonneg _))
    _=(∑ j,‖c j‖)*d := (Finset.sum_mul _ _ _).symm
end Norm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
variable (hτ : ∀ a b : M,τ (a*b)=τ (b*a)) (hnormal : NormalGNS.BoundedWOTContinuous M τ)
  (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (hone : τ 1=1)
include hτ hnormal hfaith hone in
theorem exists_matrix_approximation (hfac : FactorCorner.IsFactor M)
    (hdiffuse : DiffuseProjection.HasNoMinimalProjections M) (y : M) (hy : IsSelfAdjoint y)
    {ε : ℝ} (hε : 0<ε) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I)
      (φ : Matrix I I ℂ →⋆ₐ[ℂ] M) (x : Matrix I I ℂ),
      Function.Injective φ ∧ 2≤Fintype.card I ∧ ‖algebraVector τ (y-φ x)‖<ε := by
  classical
  obtain ⟨J,hJ,p,c,hp,ho,hpsum,he⟩ :=
    SpectralPartition.exists_spectral_step_subtype M y hy (half_pos hε)
  let : Fintype J := hJ
  let C : ℝ := ∑ j,‖c j‖
  let d : ℝ := ε/(2*(C+1))
  have hC : 0≤C := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hd : 0<d := div_pos hε (by positivity)
  obtain ⟨b,hb⟩ := exists_nat_gt (max (1:ℝ) (1/d^2))
  have hb1 : (1:ℝ)<b := (le_max_left _ _).trans_lt hb
  have hbNat : 1<b := by exact_mod_cast hb1
  have hb0 : 0<b := lt_trans Nat.zero_lt_one hbNat
  have hbR : (0:ℝ)<b := Nat.cast_pos.mpr hb0
  have hbd : 1/(b:ℝ)<d^2 := by
    have hlt : 1/d^2<(b:ℝ) := (le_max_right _ _).trans_lt hb
    have hs : 0<d^2 := sq_pos_of_pos hd
    exact (div_lt_iff₀ hbR).mpr (by
      have hh := (div_lt_iff₀ hs).mp hlt
      nlinarith)
  obtain ⟨I,hI,q,s,hq,hqo,hqs,hs⟩ :=
    NormalGNS.equal_trace_refinement M τ hτ hnormal hfaith hone hdiffuse p hp ho hpsum b hb0
  let : Fintype I := hI
  have hcard : (Fintype.card I:ℝ)/(b:ℝ)=1 := by
    have hh := congrArg (fun a : M => (τ a).re) hqs
    rw [map_sum,hone,Complex.one_re] at hh
    change Complex.reAddGroupHom (∑ i,τ (q i))=1 at hh
    rw [map_sum] at hh
    change (∑ i,(τ (q i)).re)=1 at hh
    simpa only [hq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one_div] using hh
  have hcardNat : Fintype.card I=b := by
    have hh := (div_eq_one_iff_eq (ne_of_gt hbR)).mp hcard
    exact_mod_cast hh
  have hcard0 : 0<Fintype.card I := by rw [hcardNat]; exact hb0
  let : Nonempty I := Fintype.card_pos_iff.mp hcard0
  have heq : ∀ i j,τ (q i)=τ (q j) := by
    intro i j
    apply Complex.ext
    · rw [(hq i).2,(hq j).2]
    · exact (τ.map_nonneg (hq i).1.nonneg).2.symm.trans (τ.map_nonneg (hq j).1.nonneg).2
  obtain ⟨φ,hφ⟩ := FiniteFactorMatrices.partition_representation M hfac τ hτ hfaith q
    (fun i => (hq i).1) heq hqo hqs
  have hadj : StarAlgebra.adjoin ℂ (Set.range q)≤φ.range := by
    apply StarAlgebra.adjoin_le
    rintro a ⟨i,rfl⟩
    exact ⟨Matrix.single i i 1,hφ i⟩
  have hmem : (∑ j,(c j:ℂ) • s j)∈φ.range := by
    apply φ.range.sum_mem
    intro j hj
    exact φ.range.smul_mem (hadj (hs j).2.2.2) _
  obtain ⟨x,hx⟩ := hmem
  change φ x=(∑ j,(c j:ℂ) • s j) at hx
  have hneq : (0:M)≠1 := by
    intro hz
    have ht := congrArg τ hz
    rw [map_zero,hone] at ht
    exact zero_ne_one ht
  let : Nontrivial M := ⟨⟨0,1,hneq⟩⟩
  refine ⟨I,hI,inferInstance,inferInstance,φ,x,φ.toAlgHom.toRingHom.injective,?_,?_⟩
  · rw [hcardNat]; omega
  · rw [hx]
    have herr := step_error τ p s c hp (fun j => (hs j).1) (fun j => (hs j).2.1)
      hd.le (fun j => ((hs j).2.2.1.trans hbd).le)
    have hCd : C*d<ε/2 := by
      have hh : d*(2*(C+1))=ε := div_mul_cancel₀ _ (by positivity)
      nlinarith
    calc
      _≤‖algebraVector τ (y-∑ j,(c j:ℂ) • p j)‖+
          ‖algebraVector τ ((∑ j,(c j:ℂ) • p j)-(∑ j,(c j:ℂ) • s j))‖ := by
        rw [map_sub,map_sub,map_sub]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _≤‖y-∑ j,(c j:ℂ) • p j‖+C*d := add_le_add (vector_norm_le τ hone _) herr
      _<ε := by linarith
end Kadison.MatrixApproximation
end
end
end
end OAI
-- MatrixScalarApproximation
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder BigOperators InnerProductSpace
namespace Kadison.MatrixApproximation
open TracialGNS
section Norm
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ)
lemma trace_norm_le_vector (hone : τ 1=1) (a : A) : ‖τ a‖≤‖algebraVector τ a‖ := by
  have hi : inner ℂ (algebraVector τ 1) (algebraVector τ a)=τ a := by
    simp only [inner_algebraVector,star_one,one_mul]
  rw [←hi]
  have h1 : ‖algebraVector τ 1‖=1 := by
    exact vacuum_norm τ hone
  simpa only [h1,one_mul] using norm_inner_le_norm (𝕜:=ℂ) (algebraVector τ 1) (algebraVector τ a)
end Norm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
variable (hτ : ∀ a b : M,τ (a*b)=τ (b*a)) (hnormal : NormalGNS.BoundedWOTContinuous M τ)
  (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (hone : τ 1=1)
include hτ hnormal hfaith hone in
theorem exists_scalar_expectation (hfac : FactorCorner.IsFactor M)
    (hdiffuse : DiffuseProjection.HasNoMinimalProjections M) (y : M) (hy : IsSelfAdjoint y)
    {ε : ℝ} (hε : 0<ε) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I)
      (φ : Matrix I I ℂ →⋆ₐ[ℂ] M),
      Function.Injective φ ∧ 2≤Fintype.card I ∧
      ‖algebraVector τ (MatrixExpectation.expectation φ y-τ y • (1:M))‖<ε := by
  obtain ⟨I,hI,hdec,hne,φ,x,hφ,hcard,he⟩ :=
    exists_matrix_approximation M τ hτ hnormal hfaith hone hfac hdiffuse y hy (half_pos hε)
  let : Fintype I := hI
  let : DecidableEq I := hdec
  let : Nonempty I := hne
  refine ⟨I,hI,hdec,hne,φ,hφ,hcard,?_⟩
  have heq : MatrixExpectation.expectation φ y-τ y • (1:M)=
      MatrixExpectation.expectation φ (y-φ x)-τ (y-φ x) • (1:M) := by
    rw [map_sub,MatrixExpectation.on_matrix_trace φ τ hτ hone,map_sub,sub_smul]
    abel
  have hn : ‖algebraVector τ (τ (y-φ x) • (1:M))‖≤‖algebraVector τ (y-φ x)‖ := by
    rw [map_smul,norm_smul]
    have h1 : ‖algebraVector τ (1:M)‖=1 := by
      exact vacuum_norm τ hone
    rw [h1,mul_one]
    exact trace_norm_le_vector τ hone _
  rw [heq,map_sub]
  calc
    _≤‖algebraVector τ (MatrixExpectation.expectation φ (y-φ x))‖+
        ‖algebraVector τ (τ (y-φ x) • (1:M))‖ := norm_sub_le _ _
    _≤2*‖algebraVector τ (y-φ x)‖ := by
      linarith [MatrixExpectation.norm_vector_le φ τ hτ (y-φ x)]
    _<ε := by linarith
end Kadison.MatrixApproximation
end
end
end
end OAI
-- MatrixTensor
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators
namespace Kadison.MatrixTensor
open Matrix
variable {A I J : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (φ : Matrix I I ℂ →⋆ₐ[ℂ] A) (ψ : Matrix J J ℂ →⋆ₐ[ℂ] A)
  (hc : ∀ x y,Commute (φ x) (ψ y))
omit [StarModule ℂ A] in
include hc in
lemma units_mul (i j k l : I×J) :
    (φ (single i.1 j.1 1)*ψ (single i.2 j.2 1))*(φ (single k.1 l.1 1)*ψ (single k.2 l.2 1))=
      if j=k then φ (single i.1 l.1 1)*ψ (single i.2 l.2 1) else 0 := by
  have he : (φ (single i.1 j.1 1)*ψ (single i.2 j.2 1))*(φ (single k.1 l.1 1)*ψ (single k.2 l.2 1))=
      (φ (single i.1 j.1 1)*φ (single k.1 l.1 1))*(ψ (single i.2 j.2 1)*ψ (single k.2 l.2 1)) := by
    simp only [mul_assoc]
    rw [←mul_assoc (ψ (single i.2 j.2 1)),(hc (single k.1 l.1 1) (single i.2 j.2 1)).eq.symm]
    simp only [mul_assoc]
  rw [he,←map_mul,←map_mul]
  by_cases h1 : j.1=k.1 <;> by_cases h2 : j.2=k.2
  · have hjk : j=k := Prod.ext h1 h2
    subst k
    simp only [single_mul_single_same,one_mul,ite_true]
  · have hjk : j≠k := fun h => h2 (congrArg Prod.snd h)
    rw [single_mul_single_of_ne 1 i.2 j.2 k.2 h2 1,map_zero,mul_zero,if_neg hjk]
  · have hjk : j≠k := fun h => h1 (congrArg Prod.fst h)
    rw [single_mul_single_of_ne 1 i.1 j.1 k.1 h1 1,map_zero,zero_mul,if_neg hjk]
  · have hjk : j≠k := fun h => h1 (congrArg Prod.fst h)
    rw [single_mul_single_of_ne 1 i.1 j.1 k.1 h1 1,map_zero,zero_mul,if_neg hjk]
omit [StarModule ℂ A] in
include hc in
lemma units_star (i j : I×J) :
    star (φ (single i.1 j.1 1)*ψ (single i.2 j.2 1))=
      φ (single j.1 i.1 1)*ψ (single j.2 i.2 1) := by
  simp only [star_mul,←map_star,Matrix.star_eq_conjTranspose,conjTranspose_single,star_one]
  exact (hc _ _).eq.symm
omit [StarModule ℂ A] in
lemma units_one : (∑ i : I×J,φ (single i.1 i.1 1)*ψ (single i.2 i.2 1))=1 := by
  rw [Fintype.sum_prod_type]
  simp only [←Finset.mul_sum,←map_sum,sum_single_one,map_one,mul_one]
def representation : Matrix (I×J) (I×J) ℂ →⋆ₐ[ℂ] A :=
  MatrixUnits.representation (fun i j => φ (single i.1 j.1 1)*ψ (single i.2 j.2 1))
    (units_mul φ ψ hc) (units_star φ ψ hc) (units_one φ ψ)
@[simp] lemma representation_single (i j : I×J) :
    representation φ ψ hc (single i j 1)=φ (single i.1 j.1 1)*ψ (single i.2 j.2 1) := by
  simp [representation,MatrixUnits.representation,Matrix.single_apply,ite_and]
lemma left_mem (x : Matrix I I ℂ) : φ x∈(representation φ ψ hc).range := by
  have hu (i j : I) : φ (single i j 1)∈(representation φ ψ hc).range := by
    have he : φ (single i j 1)=∑ k : J,representation φ ψ hc (single (i,k) (j,k) 1) := by
      simp only [representation_single,←Finset.mul_sum,←map_sum,sum_single_one,map_one,mul_one]
    rw [he]
    exact (representation φ ψ hc).range.sum_mem (fun k _ => ⟨single (i,k) (j,k) 1,rfl⟩)
  rw [Matrix.matrix_eq_sum_single x,map_sum]
  apply (representation φ ψ hc).range.sum_mem
  intro i hi
  rw [map_sum]
  apply (representation φ ψ hc).range.sum_mem
  intro j hj
  have he : single i j (x i j)=x i j • single i j 1 := by simp
  rw [he,map_smul]
  exact (representation φ ψ hc).range.smul_mem (hu i j) _
lemma right_mem (x : Matrix J J ℂ) : ψ x∈(representation φ ψ hc).range := by
  have hu (i j : J) : ψ (single i j 1)∈(representation φ ψ hc).range := by
    have he : ψ (single i j 1)=∑ k : I,representation φ ψ hc (single (k,i) (k,j) 1) := by
      simp only [representation_single,←Finset.sum_mul,←map_sum,sum_single_one,map_one,one_mul]
    rw [he]
    exact (representation φ ψ hc).range.sum_mem (fun k _ => ⟨single (k,i) (k,j) 1,rfl⟩)
  rw [Matrix.matrix_eq_sum_single x,map_sum]
  apply (representation φ ψ hc).range.sum_mem
  intro i hi
  rw [map_sum]
  apply (representation φ ψ hc).range.sum_mem
  intro j hj
  have he : single i j (x i j)=x i j • single i j 1 := by simp
  rw [he,map_smul]
  exact (representation φ ψ hc).range.smul_mem (hu i j) _
end Kadison.MatrixTensor
end
end
end
end OAI
-- MatrixDiagonal
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators ComplexOrder
namespace Kadison.MatrixDiagonal
open Matrix
variable {A I : Type*} [CStarAlgebra A] [Fintype I] [DecidableEq I]
variable (φ : Matrix I I ℂ →⋆ₐ[ℂ] A) (o : I)
def diagonal : A →ₗ[ℂ] A :=
  ∑ i,(LinearMap.mulLeft ℂ (φ (single i o 1))).comp (LinearMap.mulRight ℂ (φ (single o i 1)))
lemma diagonal_apply (a : A) : diagonal φ o a=∑ i,φ (single i o 1)*a*φ (single o i 1) := by
  simp only [diagonal,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.mulLeft_apply,LinearMap.mulRight_apply,mul_assoc]
lemma single_left (a : A) (k l : I) :
    φ (single k l 1)*diagonal φ o a=φ (single k o 1)*a*φ (single o l 1) := by
  rw [diagonal_apply,Finset.mul_sum,Finset.sum_eq_single l]
  · rw [←mul_assoc,←mul_assoc,←map_mul,single_mul_single_same,one_mul]
  · intro i hi hil
    rw [←mul_assoc,←mul_assoc,←map_mul,single_mul_single_of_ne 1 k l i hil.symm 1,
      map_zero,zero_mul,zero_mul]
  · simp
lemma single_right (a : A) (k l : I) :
    diagonal φ o a*φ (single k l 1)=φ (single k o 1)*a*φ (single o l 1) := by
  rw [diagonal_apply,Finset.sum_mul,Finset.sum_eq_single k]
  · rw [mul_assoc,mul_assoc,←map_mul,single_mul_single_same,one_mul,mul_assoc]
  · intro i hi hik
    rw [mul_assoc,mul_assoc,←map_mul,single_mul_single_of_ne 1 o i k hik 1,
      map_zero,mul_zero,mul_zero]
  · simp
lemma commutes (a : A) (x : Matrix I I ℂ) :
    φ x*diagonal φ o a=diagonal φ o a*φ x := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single x]
  conv_rhs => rw [Matrix.matrix_eq_sum_single x]
  simp only [map_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  have hs : single k l (x k l)=(x k l) • single k l (1:ℂ) := by simp
  rw [hs,map_smul,smul_mul_assoc,mul_smul_comm,single_left,single_right]
lemma cut (a : A) :
    φ (single o o 1)*diagonal φ o a*φ (single o o 1)=
      φ (single o o 1)*a*φ (single o o 1) := by
  rw [single_left,mul_assoc,←map_mul,single_mul_single_same,one_mul]
lemma star_diagonal (a : A) : star (diagonal φ o a)=diagonal φ o (star a) := by
  simp only [diagonal_apply,star_sum,star_mul,←map_star,Matrix.star_eq_conjTranspose,
    conjTranspose_single,star_one,mul_assoc]
lemma mul_diagonal (a b : A) (ha : a*φ (single o o 1)=a) :
    diagonal φ o a*diagonal φ o b=diagonal φ o (a*b) := by
  conv_lhs => lhs; rw [diagonal_apply]
  rw [Finset.sum_mul]
  conv_rhs => rw [diagonal_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_assoc,single_left]
  simp only [mul_assoc]
  rw [←mul_assoc a,ha]
lemma projection {p : A} (hp : IsStarProjection p) (hpr : p*φ (single o o 1)=p) :
    IsStarProjection (diagonal φ o p) := by
  constructor
  · change diagonal φ o p*diagonal φ o p=diagonal φ o p
    rw [mul_diagonal φ o p p hpr,hp.isIdempotentElem.eq]
  · change star (diagonal φ o p)=diagonal φ o p
    rw [star_diagonal,hp.isSelfAdjoint.star_eq]
lemma at_unit : diagonal φ o (φ (single o o 1))=1 := by
  rw [diagonal_apply]
  simp only [←map_mul,single_mul_single_same,one_mul,←map_sum,sum_single_one,map_one]
lemma fixed (a : A) (ha : ∀ x : Matrix I I ℂ,φ x*a=a*φ x) :
    diagonal φ o (φ (single o o 1)*a*φ (single o o 1))=a := by
  rw [diagonal_apply]
  have hpoint (i : I) :
      φ (single i o 1)*(φ (single o o 1)*a*φ (single o o 1))*φ (single o i 1)=
        φ (single i i 1)*a := by
    calc
      _=(φ (single i o 1)*φ (single o o 1))*a*(φ (single o o 1)*φ (single o i 1)) := by simp only [mul_assoc]
      _=φ (single i o 1)*a*φ (single o i 1) := by simp only [←map_mul,single_mul_single_same,one_mul]
      _=a*φ (single i i 1) := by rw [ha,mul_assoc,←map_mul,single_mul_single_same,one_mul]
      _=φ (single i i 1)*a := (ha _).symm
  simp only [hpoint,←Finset.sum_mul,←map_sum,sum_single_one,map_one,one_mul]
lemma matrix_block (a : A) (i j : I) :
    φ (single i o 1)*(φ (single o o 1)*(φ (single o i 1)*a*φ (single j o 1))*
      φ (single o o 1))*φ (single o j 1)=φ (single i i 1)*a*φ (single j j 1) := by
  calc
    _=(φ (single i o 1)*φ (single o o 1)*φ (single o i 1))*a*
        (φ (single j o 1)*φ (single o o 1)*φ (single o j 1)) := by simp only [mul_assoc]
    _=_ := by simp only [←map_mul,single_mul_single_same,one_mul]
lemma central_of_commutes_diagonal (c : A)
    (hc : ∀ x : Matrix I I ℂ,Commute (φ x) c)
    (hd : ∀ a : A,Commute (diagonal φ o a) c) (a : A) : Commute a c := by
  have hcorner (b : A) : Commute (φ (single o o 1)*b*φ (single o o 1)) c := by
    have he := ((hc (single o o 1)).mul_left (hd b)).mul_left (hc (single o o 1))
    rwa [cut] at he
  have hblock (i j : I) : Commute (φ (single i i 1)*a*φ (single j j 1)) c := by
    have he := ((hc (single i o 1)).mul_left
      (hcorner (φ (single o i 1)*a*φ (single j o 1)))).mul_left (hc (single o j 1))
    rwa [matrix_block] at he
  have hs := Commute.sum_left Finset.univ
    (fun i => ∑ j,φ (single i i 1)*a*φ (single j j 1)) c
    (fun i _ => Commute.sum_left Finset.univ _ c (fun j _ => hblock i j))
  simpa only [←Finset.mul_sum,←Finset.sum_mul,←map_sum,sum_single_one,map_one,
    mul_one,one_mul] using hs
end Kadison.MatrixDiagonal
end
end
end
end OAI
-- RelativeMatrix
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators ComplexOrder
namespace Kadison.RelativeMatrix
open Matrix
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I]
variable (M : VonNeumannAlgebra H) (φ : Matrix I I ℂ →⋆ₐ[ℂ] M)
abbrev concrete : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H) := M.toStarSubalgebra.subtype.comp φ
def relativeStar : StarSubalgebra ℂ (H →L[ℂ] H) :=
  M.toStarSubalgebra ⊓ StarSubalgebra.centralizer ℂ (Set.range (concrete M φ))
lemma mem_relativeStar (a : H →L[ℂ] H) : a∈relativeStar M φ ↔
    a∈M ∧ ∀ x : Matrix I I ℂ,concrete M φ x*a=a*concrete M φ x := by
  constructor
  · intro ha
    refine ⟨ha.1,fun x => ?_⟩
    exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp ha.2 _ ⟨x,rfl⟩).1
  · rintro ⟨ha,hc⟩
    refine ⟨ha,(StarSubalgebra.mem_centralizer_iff ℂ).mpr ?_⟩
    rintro b ⟨x,rfl⟩
    exact ⟨hc x,by simpa only [map_star] using hc (star x)⟩
def relative : VonNeumannAlgebra H where
  toStarSubalgebra := relativeStar M φ
  centralizer_centralizer' := by
    apply Set.Subset.antisymm
    · intro a ha
      apply (mem_relativeStar M φ a).mpr
      constructor
      · change a∈(M : Set (H →L[ℂ] H))
        rw [←M.centralizer_centralizer]
        intro c hc
        apply ha c
        intro b hb
        exact hc b ((mem_relativeStar M φ b).mp hb).1
      · intro x
        apply ha (concrete M φ x)
        intro b hb
        exact (((mem_relativeStar M φ b).mp hb).2 x).symm
    · exact Set.subset_centralizer_centralizer
lemma mem_relative (a : H →L[ℂ] H) : a∈relative M φ ↔
    a∈M ∧ ∀ x : Matrix I I ℂ,concrete M φ x*a=a*concrete M φ x :=
  mem_relativeStar M φ a
lemma le_original : relative M φ≤M := fun a ha => ((mem_relative M φ a).mp ha).1
lemma diagonal_mem (o : I) (a : M) :
    (MatrixDiagonal.diagonal φ o a:H →L[ℂ] H)∈relative M φ := by
  apply (mem_relative M φ _).mpr
  exact ⟨(MatrixDiagonal.diagonal φ o a).property,fun x =>
    congrArg Subtype.val (MatrixDiagonal.commutes φ o a x)⟩
lemma isFactor (hM : FactorCorner.IsFactor M) (o : I) :
    FactorCorner.IsFactor (relative M φ) := by
  intro c hc hcentral
  have hcM := (mem_relative M φ c).mp hc
  let cM : M := ⟨c,hcM.1⟩
  apply hM c hcM.1
  intro a ha
  have hcomm : Commute (⟨a,ha⟩:M) cM :=
    MatrixDiagonal.central_of_commutes_diagonal φ o cM
      (fun x => Subtype.ext (hcM.2 x))
      (fun b => Subtype.ext (hcentral _ (diagonal_mem M φ o b))) ⟨a,ha⟩
  exact congrArg Subtype.val hcomm.eq
lemma noMinimal (hdiffuse : DiffuseProjection.HasNoMinimalProjections M) (o : I) :
    DiffuseProjection.HasNoMinimalProjections (relative M φ) := by
  intro p hpN hp hpn
  have hpMem := (mem_relative M φ p).mp hpN
  let a : M := ⟨p,hpMem.1⟩
  have ha : IsStarProjection a :=
    ⟨Subtype.ext hp.isIdempotentElem.eq,Subtype.ext hp.isSelfAdjoint.star_eq⟩
  let e : M := φ (single o o 1)
  have he : IsStarProjection e := by
    apply IsStarProjection.map _ φ
    constructor
    · simp only [IsIdempotentElem,single_mul_single_same,one_mul]
    · change star (single o o (1:ℂ))=single o o 1
      simp only [Matrix.star_eq_conjTranspose,conjTranspose_single,star_one]
  have hcomm : Commute e a := Subtype.ext (hpMem.2 (single o o 1))
  have hep : IsStarProjection (e*a) := he.mul ha hcomm
  have hcut : e*a*e=e*a := by
    rw [hcomm.eq,mul_assoc,he.isIdempotentElem.eq,←hcomm.eq]
  have hd : MatrixDiagonal.diagonal φ o (e*a)=a := by
    rw [←hcut]
    exact MatrixDiagonal.fixed φ o a (fun x => Subtype.ext (hpMem.2 x))
  have hen : (↑(e*a):H →L[ℂ] H)≠0 := by
    intro hz
    have hzero : e*a=0 := Subtype.ext hz
    rw [hzero,map_zero] at hd
    exact hpn (congrArg Subtype.val hd.symm)
  obtain ⟨q,hqM,hq,hqn,hqp,hqle⟩ := hdiffuse (e*a) (e*a).property
    (hep.map M.toStarSubalgebra.subtype) hen
  let b : M := ⟨q,hqM⟩
  have hb : IsStarProjection b :=
    ⟨Subtype.ext hq.isIdempotentElem.eq,Subtype.ext hq.isSelfAdjoint.star_eq⟩
  have hbe : b≤e*a := hqle
  have hepe : e*a≤e := (hep.le_iff_mul_eq_left he).mpr hcut
  have hbr : b*e=b := (hb.le_iff_mul_eq_left he).mp (hbe.trans hepe)
  have hbl : e*b=b := (hb.le_iff_mul_eq_right he).mp (hbe.trans hepe)
  let r : M := MatrixDiagonal.diagonal φ o b
  have hr : IsStarProjection r := MatrixDiagonal.projection φ o hb hbr
  have hcutr : e*r*e=b := by rw [MatrixDiagonal.cut,hbl,hbr]
  have hrne : (r:H →L[ℂ] H)≠0 := by
    intro hz
    have hzero : r=0 := Subtype.ext hz
    rw [hzero,mul_zero,zero_mul] at hcutr
    exact hqn (congrArg Subtype.val hcutr.symm)
  have hrp : (r:H →L[ℂ] H)≠p := by
    intro hz
    have hzero : r=a := Subtype.ext hz
    rw [hzero,hcut] at hcutr
    exact hqp (congrArg Subtype.val hcutr.symm)
  have hrle : r≤a := by
    apply (hr.le_iff_mul_eq_left ha).mpr
    rw [←hd,MatrixDiagonal.mul_diagonal φ o b (e*a) hbr,
      (hb.le_iff_mul_eq_left hep).mp hbe]
  exact ⟨r,diagonal_mem M φ o b,hr.map M.toStarSubalgebra.subtype,hrne,hrp,hrle⟩
end Kadison.RelativeMatrix
end
end
end
end OAI
-- MatrixStageExtension
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder BigOperators InnerProductSpace
namespace Kadison.MatrixStageExtension
open TracialGNS MatrixExpectation
lemma expectation_map {A B I : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [Fintype I] [DecidableEq I] (f : A →⋆ₐ[ℂ] B)
    (φ : Matrix I I ℂ →⋆ₐ[ℂ] A) (a : A) :
    f (expectation φ a)=expectation (f.comp φ) (f a) := by
  rw [expectation_apply,expectation_apply]
  simp only [map_smul,map_sum,map_mul,StarAlgHom.comp_apply]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
variable (hτ : ∀ a b : M,τ (a*b)=τ (b*a)) (hnormal : NormalGNS.BoundedWOTContinuous M τ)
  (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (hone : τ 1=1)
include hτ hnormal hfaith hone in
theorem exists_extension (hfac : FactorCorner.IsFactor M)
    (hdiffuse : DiffuseProjection.HasNoMinimalProjections M)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (φ : Matrix I I ℂ →⋆ₐ[ℂ] M) (x : M) (hx : IsSelfAdjoint x)
    {ε : ℝ} (hε : 0<ε) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
      (θ : Matrix J J ℂ →⋆ₐ[ℂ] M),
      Function.Injective θ ∧ 2*Fintype.card I≤Fintype.card J ∧ φ.range≤θ.range ∧
      ‖algebraVector τ (expectation θ x-τ x • (1:M))‖<ε := by
  classical
  let N := RelativeMatrix.relative M φ
  have hNM : N≤M := RelativeMatrix.le_original M φ
  let inc := NormalSubalgebra.inclusion M N hNM
  let σ := NormalSubalgebra.trace M N hNM τ
  have hσ : ∀ a b : N,σ (a*b)=σ (b*a) := NormalSubalgebra.tracial M N hNM τ hτ
  have hσone : σ 1=1 := NormalSubalgebra.one M N hNM τ hone
  let y : N := ⟨(expectation φ x : H →L[ℂ] H),
    (RelativeMatrix.mem_relative M φ _).mpr ⟨(expectation φ x).property,
      fun a => congrArg Subtype.val (commutes φ x a)⟩⟩
  have hy : IsSelfAdjoint y := by
    change star y=y
    apply Subtype.ext
    exact congrArg (fun a : M => (a : H →L[ℂ] H)) (selfAdjoint φ hx).star_eq
  let o : I := Classical.choice inferInstance
  obtain ⟨J,hJ,hdec,hne,ψ,hψ,hcard,happrox⟩ :=
    MatrixApproximation.exists_scalar_expectation N σ hσ
      (NormalSubalgebra.normal M N hNM τ hnormal)
      (NormalSubalgebra.faithful M N hNM τ hfaith) hσone
      (RelativeMatrix.isFactor M φ hfac o) (RelativeMatrix.noMinimal M φ hdiffuse o) y hy hε
  let : Fintype J := hJ
  let : DecidableEq J := hdec
  let : Nonempty J := hne
  let χ := inc.comp ψ
  have hc : ∀ a b,Commute (φ a) (χ b) := by
    intro a b
    exact Subtype.ext (((RelativeMatrix.mem_relative M φ _).mp (ψ b).property).2 a)
  let θ := MatrixTensor.representation φ χ hc
  have hleft : φ.range≤θ.range := by
    rintro a ⟨b,rfl⟩
    exact MatrixTensor.left_mem φ χ hc b
  have hright : χ.range≤θ.range := by
    rintro a ⟨b,rfl⟩
    exact MatrixTensor.right_mem φ χ hc b
  have hty : σ y=τ x := trace_preserving φ τ hτ x
  have hi : inc y=expectation φ x := rfl
  have hsmall : ‖algebraVector τ (expectation χ (expectation φ x)-τ x • (1:M))‖<ε := by
    rw [NormalSubalgebra.vector_norm] at happrox
    change ‖algebraVector τ (inc (expectation ψ y-σ y • (1:N)))‖<ε at happrox
    have he : inc (expectation ψ y-σ y • (1:N))=
        expectation χ (expectation φ x)-τ x • (1:M) := by
      rw [map_sub,map_smul,map_one,expectation_map,hi,hty]
    rwa [he] at happrox
  have hcenter : algebraVector τ (expectation θ (expectation φ x)-τ x • (1:M))=
      algebraVector τ (expectation θ x-τ x • (1:M)) := by
    rw [map_sub,map_sub,nested_vector φ θ hleft τ hτ]
  have : Nontrivial M := nontrivial_of_ne (1:M) 0 (by
    intro h
    have he := congrArg τ h
    rw [hone,map_zero] at he
    exact one_ne_zero he)
  refine ⟨I×J,inferInstance,inferInstance,inferInstance,θ,
    θ.toAlgHom.toRingHom.injective,?_,hleft,?_⟩
  · rw [Fintype.card_prod]
    nlinarith [Fintype.card_pos (α:=I)]
  · rw [←hcenter]
    exact (nested_norm_le χ θ hright τ hτ (expectation φ x) (τ x)).trans_lt hsmall
end Kadison.MatrixStageExtension
end
end
end
end OAI
-- MatrixTower
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder BigOperators InnerProductSpace
namespace Kadison.MatrixTower
open TracialGNS MatrixExpectation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
structure Stage (M : VonNeumannAlgebra H) where
  I : Type
  finite : Fintype I
  dec : DecidableEq I
  nonempty : Nonempty I
  hom : Matrix I I ℂ →⋆ₐ[ℂ] M
instance {M : VonNeumannAlgebra H} (F : Stage M) : Fintype F.I := F.finite
instance {M : VonNeumannAlgebra H} (F : Stage M) : DecidableEq F.I := F.dec
instance {M : VonNeumannAlgebra H} (F : Stage M) : Nonempty F.I := F.nonempty
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
variable (hτ : ∀ a b : M,τ (a*b)=τ (b*a)) (hnormal : NormalGNS.BoundedWOTContinuous M τ)
  (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (hone : τ 1=1)
  (hfac : FactorCorner.IsFactor M) (hdiffuse : DiffuseProjection.HasNoMinimalProjections M)
include hτ hnormal hfaith hone hfac hdiffuse in
lemma exists_stage_extension (F : Stage M) (x : M) (hx : IsSelfAdjoint x)
    {ε : ℝ} (hε : 0<ε) :
    ∃ G : Stage M, 2*Fintype.card F.I≤Fintype.card G.I ∧ F.hom.range≤G.hom.range ∧
      ‖algebraVector τ (expectation G.hom x-τ x • (1:M))‖<ε := by
  obtain ⟨I,hI,hd,hn,φ,_,hc,hi,he⟩ :=
    MatrixStageExtension.exists_extension M τ hτ hnormal hfaith hone hfac hdiffuse F.hom x hx hε
  exact ⟨⟨I,hI,hd,hn,φ⟩,hc,hi,he⟩
def scalarStage : Stage M where
  I := Unit
  finite := inferInstance
  dec := inferInstance
  nonempty := inferInstance
  hom := MatrixUnits.representation (fun _ _ => (1:M)) (by intros; simp)
    (by intros; simp) (by simp)
variable (x : ℕ → M) (hx : ∀ j,IsSelfAdjoint (x j))
def next (n : ℕ) (F : Stage M) : Stage M :=
  Classical.choose (exists_stage_extension M τ hτ hnormal hfaith hone hfac hdiffuse F
    (x (Nat.unpair n).1) (hx _) (show 0<((Nat.unpair n).2+1:ℝ)⁻¹ by positivity))
lemma next_spec (n : ℕ) (F : Stage M) :
    2*Fintype.card F.I≤Fintype.card (next M τ hτ hnormal hfaith hone hfac hdiffuse x hx n F).I ∧
    F.hom.range≤(next M τ hτ hnormal hfaith hone hfac hdiffuse x hx n F).hom.range ∧
    ‖algebraVector τ (expectation (next M τ hτ hnormal hfaith hone hfac hdiffuse x hx n F).hom
      (x (Nat.unpair n).1)-τ (x (Nat.unpair n).1) • (1:M))‖<((Nat.unpair n).2+1:ℝ)⁻¹ :=
  Classical.choose_spec (exists_stage_extension M τ hτ hnormal hfaith hone hfac hdiffuse F
    (x (Nat.unpair n).1) (hx _) (show 0<((Nat.unpair n).2+1:ℝ)⁻¹ by positivity))
def tower : ℕ → Stage M
  | 0 => scalarStage M
  | n+1 => next M τ hτ hnormal hfaith hone hfac hdiffuse x hx n
      (tower n)
lemma tower_increasing : Monotone (fun n =>
    (tower M τ hτ hnormal hfaith hone hfac hdiffuse x hx n).hom.range) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (next_spec M τ hτ hnormal hfaith hone hfac hdiffuse x hx n _).2.1
lemma tower_size (n : ℕ) : n+1≤
    Fintype.card (tower M τ hτ hnormal hfaith hone hfac hdiffuse x hx n).I := by
  induction n with
  | zero => exact Fintype.card_pos (α:=Unit)
  | succ n ih =>
    have he := (next_spec M τ hτ hnormal hfaith hone hfac hdiffuse x hx n
      (tower M τ hτ hnormal hfaith hone hfac hdiffuse x hx n)).1
    change 2*Fintype.card (tower M τ hτ hnormal hfaith hone hfac hdiffuse x hx n).I≤
      Fintype.card (tower M τ hτ hnormal hfaith hone hfac hdiffuse x hx (n+1)).I at he
    omega
lemma tower_requirement (j : ℕ) {ε : ℝ} (hε : 0<ε) : ∃ n,
    ‖algebraVector τ (expectation (tower M τ hτ hnormal hfaith hone hfac hdiffuse x hx n).hom
      (x j)-τ (x j) • (1:M))‖<ε := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  refine ⟨Nat.pair j k+1,?_⟩
  have he := (next_spec M τ hτ hnormal hfaith hone hfac hdiffuse x hx (Nat.pair j k)
    (tower M τ hτ hnormal hfaith hone hfac hdiffuse x hx (Nat.pair j k))).2.2
  simp only [Nat.unpair_pair] at he
  exact he.trans (by simpa only [one_div] using hk)
end Kadison.MatrixTower
end
end
end
end OAI
-- MatrixTowerClosure
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder BigOperators
namespace Kadison.MatrixTower
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (F : ℕ → Stage M)
abbrev concreteStage (n : ℕ) : Matrix (F n).I (F n).I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  M.toStarSubalgebra.subtype.comp (F n).hom
def stageAlgebra : StarSubalgebra ℂ (H →L[ℂ] H) := ⨆ n,(concreteStage M F n).range
def generated : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (stageAlgebra M F : Set (H →L[ℂ] H)))
  centralizer_centralizer' := by
    have h : ((StarSubalgebra.centralizer ℂ
        (StarSubalgebra.centralizer ℂ (stageAlgebra M F : Set (H →L[ℂ] H)))) :
        StarSubalgebra ℂ (H →L[ℂ] H)).carrier =
        Set.centralizer (Set.centralizer (stageAlgebra M F : Set (H →L[ℂ] H))) := by
      exact (StarSubalgebra.coe_centralizer_centralizer ℂ _).trans (by
        rw [StarMemClass.star_coe_eq,Set.union_self])
    change _ = ((StarSubalgebra.centralizer ℂ
      (StarSubalgebra.centralizer ℂ (stageAlgebra M F : Set (H →L[ℂ] H)))) :
      StarSubalgebra ℂ (H →L[ℂ] H)).carrier
    rw [h]
    simp only [Set.centralizer_centralizer_centralizer]
lemma mem_generated (a : H →L[ℂ] H) : a∈generated M F ↔
    a∈Set.centralizer (Set.centralizer (stageAlgebra M F : Set (H →L[ℂ] H))) := by
  change a∈(StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (stageAlgebra M F : Set (H →L[ℂ] H)))) ↔ _
  rw [←SetLike.mem_coe,StarSubalgebra.coe_centralizer_centralizer,
    StarMemClass.star_coe_eq,Set.union_self]
lemma stageAlgebra_le : stageAlgebra M F≤M.toStarSubalgebra := by
  apply iSup_le
  intro n
  rintro a ⟨b,rfl⟩
  exact ((F n).hom b).property
lemma generated_le : generated M F≤M := by
  intro a ha
  change a∈(M : Set (H →L[ℂ] H))
  rw [←M.centralizer_centralizer]
  intro c hc
  apply (mem_generated M F a).mp ha c
  intro b hb
  exact hc b (stageAlgebra_le M F hb)
lemma stage_mem (n : ℕ) (a : Matrix (F n).I (F n).I ℂ) : concreteStage M F n a∈generated M F := by
  apply (mem_generated M F _).mpr
  apply Set.subset_centralizer_centralizer
  exact (le_iSup (fun n => (concreteStage M F n).range) n) ⟨a,rfl⟩
def stageHom (n : ℕ) : Matrix (F n).I (F n).I ℂ →⋆ₐ[ℂ] generated M F :=
  (concreteStage M F n).codRestrict (generated M F).toStarSubalgebra (stage_mem M F n)
variable (hirr : ∀ a : M,(∀ n b,(F n).hom b*a=a*(F n).hom b) → ∃ z : ℂ,a=z • (1:M))
include hirr in
lemma generated_irreducible (a : H →L[ℂ] H) (ha : a∈M)
    (hc : a∈Set.centralizer (generated M F : Set (H →L[ℂ] H))) :
    ∃ z : ℂ,a=z • (1:H →L[ℂ] H) := by
  obtain ⟨z,hz⟩ := hirr ⟨a,ha⟩ (fun n b => Subtype.ext (hc _ (stage_mem M F n b)))
  exact ⟨z,congrArg Subtype.val hz⟩
include hirr in
lemma generated_factor : FactorCorner.IsFactor (generated M F) := by
  intro a ha hc
  exact generated_irreducible M F hirr a (generated_le M F ha) hc
end Kadison.MatrixTower
end
end
end
end OAI
-- MatrixTowerGNS
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.NormalGNS
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
def bicommutant (S : StarSubalgebra ℂ (K →L[ℂ] K)) : VonNeumannAlgebra K where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ (S : Set (K →L[ℂ] K)))
  centralizer_centralizer' := by
    have h : ((StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ (S : Set (K →L[ℂ] K)))) :
        StarSubalgebra ℂ (K →L[ℂ] K)).carrier =
        Set.centralizer (Set.centralizer (S : Set (K →L[ℂ] K))) := by
      exact (StarSubalgebra.coe_centralizer_centralizer ℂ _).trans (by
        rw [StarMemClass.star_coe_eq,Set.union_self])
    change _ = ((StarSubalgebra.centralizer ℂ
      (StarSubalgebra.centralizer ℂ (S : Set (K →L[ℂ] K)))) : StarSubalgebra ℂ (K →L[ℂ] K)).carrier
    rw [h]
    simp only [Set.centralizer_centralizer_centralizer]
lemma mem_bicommutant (S : StarSubalgebra ℂ (K →L[ℂ] K)) (a : K →L[ℂ] K) :
    a∈bicommutant S ↔ a∈Set.centralizer (Set.centralizer (S : Set (K →L[ℂ] K))) := by
  change a∈(StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ (S : Set (K →L[ℂ] K)))) ↔ _
  rw [←SetLike.mem_coe,StarSubalgebra.coe_centralizer_centralizer,StarMemClass.star_coe_eq,Set.union_self]
lemma subset_bicommutant (S : StarSubalgebra ℂ (K →L[ℂ] K)) : S≤(bicommutant S).toStarSubalgebra := by
  intro a ha
  exact (mem_bicommutant S a).mpr (Set.subset_centralizer_centralizer ha)
end Kadison.NormalGNS
end
end
end
end OAI
-- MatrixStageGNSGeneration
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace Kadison.NormalGNS
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
  (hnormal : BoundedWOTContinuous M τ)
  (I : ℕ → Type*) [∀ n,Fintype (I n)] [∀ n,DecidableEq (I n)]
  (φ : ∀ n,Matrix (I n) (I n) ℂ →⋆ₐ[ℂ] M)
def representedStages : StarSubalgebra ℂ (H →L[ℂ] H) :=
  iSup fun n => (M.toStarSubalgebra.subtype.comp (φ n)).range
lemma representedStages_le : representedStages M I φ≤M.toStarSubalgebra := by
  apply iSup_le
  intro n
  rintro a ⟨b,rfl⟩
  exact (φ n b).property
include hnormal in
theorem matrix_stages_gns (a : M)
    (ha : (a:H →L[ℂ] H)∈Set.centralizer (Set.centralizer
      (representedStages M I φ : Set (H →L[ℂ] H)))) :
    τ.gnsStarAlgHom a∈Set.centralizer (Set.centralizer
      (TracialGNS.stageAlgebra τ I φ : Set _)) := by
  let S := TracialGNS.stageAlgebra τ I φ
  let N := bicommutant S
  let T := (N.toStarSubalgebra.comap τ.gnsStarAlgHom).map M.toStarSubalgebra.subtype
  have hST : representedStages M I φ≤T := by
    apply iSup_le
    intro n
    rintro x ⟨b,rfl⟩
    refine ⟨φ n b,?_,rfl⟩
    exact subset_bicommutant S
      ((le_iSup (TracialGNS.operatorStage τ I φ) n) ⟨b,rfl⟩)
  have hSN (b : M) (hb : (b:H →L[ℂ] H)∈representedStages M I φ) :
      τ.gnsStarAlgHom b∈N := by
    obtain ⟨c,hc,hcb⟩ := hST hb
    have he : c=b := Subtype.ext hcb
    change τ.gnsStarAlgHom c∈N at hc
    simpa only [he] using hc
  exact (mem_bicommutant S _).mp
    (image_bicommutant_general M τ hnormal (representedStages M I φ)
      (representedStages_le M I φ) N hSN a ha)
end Kadison.NormalGNS
end
end
end
end OAI
-- TracialFreeOriginal
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
open Filter
namespace Kadison.TracialSequence
open FreeMoments
private lemma free_pairs {X : Type} [Ring X] [Algebra ℂ X] [StarRing X] [StarModule ℂ X]
    {R : Bool → StarSubalgebra ℂ X} {t : X →ₗ[ℂ] ℂ} (hfree : Free R t)
    (l : List (Bool × X)) (hl : l.IsChain (fun x y => x.1 ≠ y.1)) (hn : l ≠ [])
    (hm : ∀ x ∈ l, x.2 ∈ R x.1 ∧ t x.2 = 0) :
    t (l.map Prod.snd).prod = 0 := by
  let f := fun x : {p // p ∈ l} =>
    (⟨x.val.1,x.val.2,(hm _ x.property).1,(hm _ x.property).2⟩ :
      Letter R t)
  have hr : Reduced (l.attach.map f) := by
    apply (List.isChain_map f).mpr
    have ht : (l.attach.map Subtype.val).IsChain (fun x y => x.1 ≠ y.1) := by rw [List.attach_map_subtype_val]; exact hl
    exact (List.isChain_map Subtype.val).mp ht
  have h := hfree _ hr (by
    intro he
    have ha := List.map_eq_nil_iff.mp he
    apply hn
    exact (List.attach_map_subtype_val l).symm.trans (congrArg (List.map Subtype.val) ha))
  unfold word at h
  rw [List.map_map] at h
  have he : l.attach.map (Letter.val ∘ f) = l.map Prod.snd := by
    calc
      _ = (l.attach.map Subtype.val).map Prod.snd := by rw [List.map_map]; rfl
      _ = _ := by rw [List.attach_map_subtype_val]
  rw [he] at h
  exact h
open VectorGNS
section
variable {H B : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable (M : VonNeumannAlgebra H) (ξ : H)
  (htr : ∀ a b : M,subalgebraTrace M ξ (a*b)=subalgebraTrace M ξ (b*a))
  (hfaith : ∀ a : M,subalgebraTrace M ξ (star a*a)=0 → a=0)
  (hone : subalgebraTrace M ξ 1=1)
variable (D : VonNeumannAlgebra H) (hDM : D.toStarSubalgebra≤M.toStarSubalgebra)
  (R : Bool → StarSubalgebra ℂ M) (hR : R false=(inclusion M D hDM).range)
  (hfree : Free R (subalgebraTrace M ξ).toLinearMap)
  (hgen : ∀ a : M,(a:H →L[ℂ] H)∈Set.centralizer (Set.centralizer
    (((iSup R).map M.toStarSubalgebra.subtype) : Set (H →L[ℂ] H))))
variable (I : ℕ → Type) [∀ n,Fintype (I n)] [∀ n,DecidableEq (I n)] [∀ n,Nonempty (I n)]
  (φ : ∀ n,Matrix (I n) (I n) ℂ →⋆ₐ[ℂ] D)
  (inc : ∀ {n m : ℕ},n ≤ m → Matrix (I n) (I n) ℂ →⋆ₐ[ℂ] Matrix (I m) (I m) ℂ)
  (hinc : ∀ n m (h : n ≤ m) a,φ m (inc h a)=φ n a)
  (hsize : ∀ n q : ℕ,∃ m,n ≤ m ∧ q ≤ Fintype.card (I m))
  (hDgen : ∀ a : D, (a:H →L[ℂ] H) ∈ Set.centralizer (Set.centralizer (NormalGNS.representedStages D I φ : Set _)))
set_option maxHeartbeats 600000 in
include htr hR hfree hgen hinc hsize hDgen hfaith hone in
private lemma scalar_rate [hcst : Fact (Classical.choose OMA.R_mo_51680_R2_H1_R1.optimal ≤ ENNReal.ofReal 1040)]
    (hdiffuse : DiffuseProjection.HasNoMinimalProjections D)
    (τ : B →ₚ[ℂ] ℂ) (j : B →⋆ₐ[ℂ] M) (htrace : ∀ a,τ a=subalgebraTrace M ξ (j a))
    (hj : ∀ a : B,j a∈R true)
    (U : H →L[ℂ] H) (T : τ.GNS →L[ℂ] τ.GNS) (V : τ.GNS →ₗᵢ[ℂ] H)
    (hv : ∀ a, V (TracialGNS.algebraVector τ a) = (j a : H →L[ℂ] H) ξ)
    (hGT : ∀ x, U (V x)=V (T x))
    (hGD : ∀ d : D,U*(d:H →L[ℂ] H)=(d:H →L[ℂ] H)*U)
    (s : unitary B) (hs0 : τ (s:B)=0) (hs2 : (s:B)*(s:B)=1)
    {c β : ℝ} (hc : 0≤c) (hβ : 0<β) (hβ1 : β≤1)
    (hC : RepresentedCornerBound M ξ D U c (β:ℂ)) :
    ‖T*τ.gnsStarAlgHom (s:B)-τ.gnsStarAlgHom (s:B)*T‖≤1040*c := by
  have hh := (Classical.choose_spec OMA.R_mo_51680_R2_H1_R1.optimal 1040 (by norm_num)).mp hcst.out (H := H) (B := B) M
  refine hh ξ htr hfaith hone D hDM R hR (free_pairs hfree) hgen I φ @inc hinc hsize
    hDgen hdiffuse τ j htrace hj U T V hv hGT (fun d hd => hGD ⟨d,hd⟩) s hs0 hs2 c β hc hβ hβ1 ?_
  intro q hq hqp hqt a ha hqa
  exact hC ⟨q,hq⟩ hqp hqt ⟨a,ha⟩ hqa
end
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
  (hτ : ∀ a b : A,τ (a*b)=τ (b*a)) (hω : (ω : Filter ℕ)≤atTop)
variable (M : VonNeumannAlgebra (boundedSubspace τ ω))
  (hM : ∀ a : M,(a:boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)∈
    Set.centralizer (Set.centralizer (Set.range (leftRestricted τ ω))))
  (hone : τ 1=1)
  (hconst : ∀ a : A,leftRestricted τ ω (constantSequence a)∈M)
variable (D : VonNeumannAlgebra (boundedSubspace τ ω))
  (hDM : D.toStarSubalgebra≤M.toStarSubalgebra)
variable (R : Bool → StarSubalgebra ℂ M)
  (hR : R false=(VectorGNS.inclusion M D hDM).range)
  (hP : ∀ a : A,constantHom τ ω M hconst a∈R true)
  (hfree : Free R (VectorGNS.subalgebraTrace M (sequenceVacuum τ ω)).toLinearMap)
  (hgen : ∀ a : M,(a:boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)∈
    Set.centralizer (Set.centralizer (((iSup R).map M.toStarSubalgebra.subtype) : Set _)))
variable (I : ℕ → Type) [∀ n,Fintype (I n)] [∀ n,DecidableEq (I n)] [∀ n,Nonempty (I n)]
  (φ : ∀ n,Matrix (I n) (I n) ℂ →⋆ₐ[ℂ] D)
  (inc : ∀ {n m : ℕ},n ≤ m → Matrix (I n) (I n) ℂ →⋆ₐ[ℂ] Matrix (I m) (I m) ℂ)
  (hinc : ∀ n m (h : n ≤ m) a,φ m (inc h a)=φ n a)
  (hsize : ∀ n q : ℕ,∃ m,n ≤ m ∧ q ≤ Fintype.card (I m))
variable (hDgen : ∀ a : D, (a : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω) ∈ Set.centralizer (Set.centralizer (NormalGNS.representedStages D I φ : Set _)))
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (Q : VonNeumannAlgebra K) (j : Q →⋆ₐ[ℂ] A)
  (hDQ : ∀ d : D,(d:boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)∈
    Set.range ((leftRestricted τ ω).comp (mapSequence j)))
set_option maxHeartbeats 2000000 in
include hτ hω hM hone hconst hR hP hfree hgen hinc hsize hDgen hDQ in
theorem small_bound [hcst : Fact (Classical.choose OMA.R_mo_51680_R2_H1_R1.optimal ≤ ENNReal.ofReal 1040)]
    (hdiffuse : DiffuseProjection.HasNoMinimalProjections D)
    (T : τ.GNS →L[ℂ] τ.GNS)
    (hTQ : ∀ q : Q,T*τ.gnsStarAlgHom (j q)=τ.gnsStarAlgHom (j q)*T)
    {b c β : ℝ} (hb : 0≤b) (hc : 0≤c) (hβ : 0<β) (hβ1 : β≤1) (hβb : β<b)
    (hTC : ∀ q : Q,IsStarProjection q → (τ (j q)).re≤b →
      ∀ a : A,j q*a*j q=a → ‖T*τ.gnsStarAlgHom a-τ.gnsStarAlgHom a*T‖≤c*‖a‖)
    (s : unitary A) (hs0 : τ (s:A)=0) (hs2 : (s:A)*(s:A)=1) :
    ‖T*τ.gnsStarAlgHom (s:A)-τ.gnsStarAlgHom (s:A)*T‖≤1040*c := by
  refine scalar_rate M (sequenceVacuum τ ω)
    (subalgebra_tracial τ ω hτ hω M hM)
    (subalgebra_faithful τ ω hτ M hM) (subalgebra_normalized τ ω M hone)
    D hDM R hR hfree hgen I φ inc hinc hsize hDgen hdiffuse
    τ (constantHom τ ω M hconst) (constant_trace τ ω M hconst) hP
    (compressed τ ω T) T (constantIn τ ω) ?_ (compressed_constant τ ω T)
    (fun d => compressed_commutes_of_range τ ω Q j T hTQ d (hDQ d))
    s hs0 hs2 hc hβ hβ1 ?_
  · intro a
    change constantIn τ ω (TracialGNS.algebraVector τ a) =
      leftRestricted τ ω (constantSequence a) (sequenceVacuum τ ω)
    rw [leftRestricted_vacuum]
    apply Subtype.ext
    exact (vector_const τ ω a).symm
  · exact represented_corner_bound τ ω hτ hω M hM D Q j hDQ T hb hc hβb hTC
end Kadison.TracialSequence
end
end
end
end OAI
-- FreeMomentsTransport
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison.FreeMoments
variable {A B : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
variable {ι : Type*} (S : ι → StarSubalgebra ℂ A) (U : ι → StarSubalgebra ℂ B)
  (τ : A →ₗ[ℂ] ℂ) (ρ : B →ₗ[ℂ] ℂ)
  (j : A →⋆ₐ[ℂ] B) (htrace : ∀ a,ρ (j a)=τ a)
  (hSU : ∀ i a,a∈S i → j a∈U i)
def Letter.transport (a : Letter S τ) : Letter U ρ where
  color := a.color
  val := j a.val
  mem := hSU _ _ a.mem
  centered := (htrace _).trans a.centered
lemma word_transport (w : List (Letter S τ)) :
    word (w.map (Letter.transport S U τ ρ j htrace hSU))=j (word w) := by
  induction w with
  | nil => simp
  | cons a w ih => simp only [List.map_cons,word_cons,Letter.transport,ih,map_mul]
include htrace hSU in
theorem free_of_map (hfree : Free U ρ) : Free S τ := by
  intro w hw hne
  let F := Letter.transport S U τ ρ j htrace hSU
  have hr : Reduced (w.map F) := by
    simpa only [Reduced,List.isChain_map,F,Letter.transport] using hw
  have hn : w.map F≠[] := fun h => hne (List.map_eq_nil_iff.mp h)
  have hz := hfree (w.map F) hr hn
  rw [word_transport,htrace] at hz
  exact hz
end Kadison.FreeMoments
end
end
end
end OAI
-- GeneratedFreePair
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.GeneratedFreePair
open FreeMoments
variable {H A : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [CStarAlgebra A]
variable (D : VonNeumannAlgebra H) (k : A →⋆ₐ[ℂ] (H →L[ℂ] H))
def algebra : VonNeumannAlgebra H := NormalGNS.bicommutant (D.toStarSubalgebra⊔k.range)
lemma left_mem (d : D) : (d:H →L[ℂ] H)∈algebra D k :=
  NormalGNS.subset_bicommutant _ ((show D.toStarSubalgebra ≤ D.toStarSubalgebra ⊔ k.range from le_sup_left) d.property)
lemma right_mem (a : A) : k a∈algebra D k :=
  NormalGNS.subset_bicommutant _ ((show k.range ≤ D.toStarSubalgebra ⊔ k.range from le_sup_right) ⟨a,rfl⟩)
lemma left_le : D.toStarSubalgebra≤(algebra D k).toStarSubalgebra := fun a ha =>
  left_mem D k ⟨a,ha⟩
abbrev leftHom : D →⋆ₐ[ℂ] algebra D k := VectorGNS.inclusion (algebra D k) D (left_le D k)
def rightHom : A →⋆ₐ[ℂ] algebra D k := k.codRestrict (algebra D k).toStarSubalgebra (right_mem D k)
def ambient (b : Bool) : StarSubalgebra ℂ (H →L[ℂ] H) :=
  if b then k.range else D.toStarSubalgebra
def factors (b : Bool) : StarSubalgebra ℂ (algebra D k) :=
  (ambient D k b).comap (algebra D k).toStarSubalgebra.subtype
lemma false_range : factors D k false=(leftHom D k).range := by
  ext a
  change (a:H →L[ℂ] H)∈D ↔ ∃ d : D,leftHom D k d=a
  constructor
  · intro ha
    exact ⟨⟨a,ha⟩,Subtype.ext rfl⟩
  · rintro ⟨d,rfl⟩
    exact d.property
lemma right_factor (a : A) : rightHom D k a∈factors D k true := by
  change k a∈k.range
  exact ⟨a,rfl⟩
lemma original_generation (a : algebra D k) : (a:H →L[ℂ] H)∈Set.centralizer
    (Set.centralizer (((iSup (factors D k)).map (algebra D k).toStarSubalgebra.subtype) : Set _)) := by
  have hj : D.toStarSubalgebra⊔k.range≤
      (iSup (factors D k)).map (algebra D k).toStarSubalgebra.subtype := by
    apply sup_le
    · intro d hd
      exact ⟨leftHom D k ⟨d,hd⟩,(le_iSup (factors D k) false) hd,rfl⟩
    · rintro b ⟨x,rfl⟩
      exact ⟨rightHom D k x,(le_iSup (factors D k) true) (right_factor D k x),rfl⟩
  have hb := (NormalGNS.mem_bicommutant _ _).mp a.property
  intro T hT
  apply hb T
  intro x hx
  exact hT x (hj hx)
lemma le_ambient (M : VonNeumannAlgebra H) (hDM : D.toStarSubalgebra≤M.toStarSubalgebra)
    (hkM : ∀ a : A,k a∈M) : (algebra D k).toStarSubalgebra≤M.toStarSubalgebra := by
  intro a ha
  change a∈(M : Set (H →L[ℂ] H))
  rw [←M.centralizer_centralizer]
  have hb := (NormalGNS.mem_bicommutant _ _).mp ha
  have hj : D.toStarSubalgebra⊔k.range≤M.toStarSubalgebra := sup_le hDM (by
    rintro b ⟨x,rfl⟩
    exact hkM x)
  intro T hT
  apply hb T
  intro x hx
  exact hT x (hj hx)
include D k in
theorem free_in_generated (ξ : H)
    (hfree : Free (ambient D k) (VectorFunctional.functional ξ).toLinearMap) :
    Free (factors D k) (VectorGNS.subalgebraTrace (algebra D k) ξ).toLinearMap := by
  apply free_of_map (factors D k) (ambient D k)
    (VectorGNS.subalgebraTrace (algebra D k) ξ).toLinearMap
    (VectorFunctional.functional ξ).toLinearMap (algebra D k).toStarSubalgebra.subtype
    (fun _ => rfl) (fun _ _ ha => ha) hfree
lemma in_bicommutant (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (hD : ∀ d : D,(d:H →L[ℂ] H)∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (hk : ∀ a : A,k a∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (a : algebra D k) : (a:H →L[ℂ] H)∈Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) := by
  have hle := le_ambient D k (NormalGNS.bicommutant S)
    (fun d hd => (NormalGNS.mem_bicommutant _ _).mpr (hD ⟨d,hd⟩))
    (fun b => (NormalGNS.mem_bicommutant _ _).mpr (hk b))
  exact (NormalGNS.mem_bicommutant _ _).mp (hle a.property)
lemma in_range_bicommutant {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    (l : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hD : ∀ d : D,(d:H →L[ℂ] H)∈Set.centralizer (Set.centralizer (Set.range l)))
    (hk : ∀ a : A,k a∈Set.range l)
    (a : algebra D k) : (a:H →L[ℂ] H)∈Set.centralizer (Set.centralizer (Set.range l)) := by
  exact in_bicommutant D k l.range hD
    (fun b => Set.subset_centralizer_centralizer (hk b)) a
end Kadison.GeneratedFreePair
end
end
end
end OAI
-- TracialGeneratedAlgebra
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.TracialSequence
def constantAction {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ) :
    A →⋆ₐ[ℂ] (boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω) :=
  (leftRestricted τ ω).comp constantSequence
lemma constantAction_apply {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ) (value : A) :
    constantAction τ ω value = leftRestricted τ ω (constantSequence value) := rfl
abbrev generatedFreeAlgebra {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
    (D : VonNeumannAlgebra (boundedSubspace τ ω)) :
    VonNeumannAlgebra (boundedSubspace τ ω) :=
  GeneratedFreePair.algebra (H := boundedSubspace τ ω) (A := A) D (constantAction τ ω)
lemma generatedFreeAlgebra_constants
    {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
    (D : VonNeumannAlgebra (boundedSubspace τ ω)) (a : A) :
    leftRestricted τ ω (constantSequence a)∈generatedFreeAlgebra τ ω D := by
  rw [← constantAction_apply]
  with_reducible
    exact GeneratedFreePair.right_mem (H := boundedSubspace τ ω) (A := A)
      D (constantAction τ ω) a
lemma generatedFreeAlgebra_natural
    {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
    (D : VonNeumannAlgebra (boundedSubspace τ ω))
    (hD : ∀ d : D,(d:boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)∈
      Set.centralizer (Set.centralizer (Set.range (leftRestricted τ ω))))
    (a : generatedFreeAlgebra τ ω D) :
    (a:boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)∈
      Set.centralizer (Set.centralizer (Set.range (leftRestricted τ ω))) := by
  dsimp only [generatedFreeAlgebra] at a
  have constant_range (value : A) : constantAction τ ω value ∈ Set.range (leftRestricted τ ω) :=
    ⟨constantSequence value, (constantAction_apply τ ω value).symm⟩
  with_reducible
    exact GeneratedFreePair.in_range_bicommutant (H := boundedSubspace τ ω) (A := A)
      (B := BoundedContinuousFunction ℕ A) D (constantAction τ ω) (leftRestricted τ ω)
      hD constant_range a
lemma generatedFreeAlgebra_natural_of_range
    {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
    (D : VonNeumannAlgebra (boundedSubspace τ ω))
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : VonNeumannAlgebra K) (j : Q →⋆ₐ[ℂ] A)
    (hD : ∀ d : D,(d:boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)∈
      Set.range ((leftRestricted τ ω).comp (mapSequence j)))
    (a : generatedFreeAlgebra τ ω D) :
    (a:boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)∈
      Set.centralizer (Set.centralizer (Set.range (leftRestricted τ ω))) := by
  apply generatedFreeAlgebra_natural τ ω D
  intro operator
  apply Set.subset_centralizer_centralizer
  exact Set.range_comp_subset_range (mapSequence j) (leftRestricted τ ω) (hD operator)
end Kadison.TracialSequence
end
end
end
end OAI
-- TracialGeneratedFreeBound
namespace OAI
noncomputable section
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
open Filter
namespace Kadison.TracialSequence
open FreeMoments
private theorem mem_generated_factor {H B : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra B]
    (D : VonNeumannAlgebra H) (k : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (x : GeneratedFreePair.algebra D k) (b : B)
    (hx : (x : H →L[ℂ] H) = k b) :
    x ∈ GeneratedFreePair.factors D k true := by
  change (x : H →L[ℂ] H) ∈ k.range
  exact ⟨b, hx.symm⟩
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
  (hτ : ∀ a b : A,τ (a*b)=τ (b*a)) (hω : (ω : Filter ℕ)≤atTop) (hone : τ 1=1)
variable (D : VonNeumannAlgebra (boundedSubspace τ ω))
variable (I : ℕ → Type) [∀ n,Fintype (I n)] [∀ n,DecidableEq (I n)] [∀ n,Nonempty (I n)]
  (φ : ∀ n,Matrix (I n) (I n) ℂ →⋆ₐ[ℂ] D)
  (inc : ∀ {n m : ℕ},n ≤ m → Matrix (I n) (I n) ℂ →⋆ₐ[ℂ] Matrix (I m) (I m) ℂ)
  (hinc : ∀ n m (h : n ≤ m) a,φ m (inc h a)=φ n a)
  (hsize : ∀ n q : ℕ,∃ m,n ≤ m ∧ q ≤ Fintype.card (I m))
  (hDgen : ∀ a : D, (a : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω) ∈ Set.centralizer (Set.centralizer (NormalGNS.representedStages D I φ : Set _)))
  (hfree : Free (GeneratedFreePair.ambient D (constantAction τ ω))
    (VectorFunctional.functional (sequenceVacuum τ ω)).toLinearMap)
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (Q : VonNeumannAlgebra K) (j : Q →⋆ₐ[ℂ] A)
  (hDQ : ∀ d : D,(d:boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)∈
    Set.range ((leftRestricted τ ω).comp (mapSequence j)))
include hτ hω hone hinc hsize hDgen hfree hDQ in
theorem generated_free_small_corners_bound [hcst : Fact (Classical.choose OMA.R_mo_51680_R2_H1_R1.optimal ≤ ENNReal.ofReal 1040)]
    (hdiffuse : DiffuseProjection.HasNoMinimalProjections D)
    (T : τ.GNS →L[ℂ] τ.GNS)
    (hTQ : ∀ q : Q,T*τ.gnsStarAlgHom (j q)=τ.gnsStarAlgHom (j q)*T)
    {b c β : ℝ} (hb : 0≤b) (hc : 0≤c) (hβ : 0<β) (hβ1 : β≤1) (hβb : β<b)
    (hTC : ∀ q : Q,IsStarProjection q → (τ (j q)).re≤b →
      ∀ a : A,j q*a*j q=a → ‖T*τ.gnsStarAlgHom a-τ.gnsStarAlgHom a*T‖≤c*‖a‖)
    (s : unitary A) (hs0 : τ (s:A)=0) (hs2 : (s:A)*(s:A)=1) :
    ‖T*τ.gnsStarAlgHom (s:A)-τ.gnsStarAlgHom (s:A)*T‖≤1040*c := by
  let N := generatedFreeAlgebra τ ω D
  have hN := generatedFreeAlgebra_natural_of_range τ ω D Q j hDQ
  with_reducible
    have hright (value : A) :
        constantHom τ ω N (generatedFreeAlgebra_constants τ ω D) value ∈
          GeneratedFreePair.factors D (constantAction τ ω) true := by
      exact mem_generated_factor D (constantAction τ ω) _ value
        ((constantHom_coe τ ω N (generatedFreeAlgebra_constants τ ω D) value).trans
          (constantAction_apply τ ω value).symm)
    exact small_bound τ ω hτ hω N hN hone
      (generatedFreeAlgebra_constants τ ω D) D
      (GeneratedFreePair.left_le D (constantAction τ ω))
      (GeneratedFreePair.factors D (constantAction τ ω))
      (GeneratedFreePair.false_range D (constantAction τ ω))
      hright
      (GeneratedFreePair.free_in_generated D (constantAction τ ω) (sequenceVacuum τ ω) hfree)
      (GeneratedFreePair.original_generation D (constantAction τ ω))
      I φ inc hinc hsize hDgen Q j hDQ hdiffuse T hTQ hb hc hβ hβ1 hβb hTC s hs0 hs2
end Kadison.TracialSequence
end
end OAI
-- TracialFreePositionCriterion
namespace OAI
noncomputable section
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
open Filter
namespace Kadison.TracialSequence
open FreeMoments
variable {A K : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
structure FreeCornerPositionData {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ξ : H)
    (action : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (operatorRange : Set (H →L[ℂ] H)) where
  algebra : VonNeumannAlgebra H
  size : ℕ → ℕ
  stage : ∀ n,Matrix (Fin (size n+1)) (Fin (size n+1)) ℂ →⋆ₐ[ℂ] algebra
  inclusion : ∀ {n m : ℕ}, n ≤ m →
    Matrix (Fin (size n+1)) (Fin (size n+1)) ℂ →⋆ₐ[ℂ]
      Matrix (Fin (size m+1)) (Fin (size m+1)) ℂ
  compatible : ∀ n m (h : n ≤ m) a,stage m (inclusion h a)=stage n a
  unbounded : ∀ n q : ℕ,∃ m, n ≤ m ∧ q ≤ size m+1
  generated : ∀ a : algebra, (a : H →L[ℂ] H) ∈ Set.centralizer (Set.centralizer
    (NormalGNS.representedStages algebra (fun n => Fin (size n+1)) stage : Set _))
  free : Free (GeneratedFreePair.ambient algebra action)
    (VectorFunctional.functional ξ).toLinearMap
  in_range : ∀ d : algebra,(d:H →L[ℂ] H)∈operatorRange
  diffuse : DiffuseProjection.HasNoMinimalProjections algebra
abbrev FreeCornerPosition (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
    (Q : VonNeumannAlgebra K) (j : Q →⋆ₐ[ℂ] A) :=
  FreeCornerPositionData (sequenceVacuum τ ω) (constantAction τ ω)
    (Set.range ((leftRestricted τ ω).comp (mapSequence j)))
variable (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
  (Q : VonNeumannAlgebra K) (j : Q →⋆ₐ[ℂ] A)
def SymmetryEstimate : Prop :=
  ∀ {A K : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
    (Q : VonNeumannAlgebra K) (j : Q →⋆ₐ[ℂ] A)
    (F : FreeCornerPosition τ ω Q j)
    (hτ : ∀ a b : A,τ (a*b)=τ (b*a)) (hω : (ω : Filter ℕ) ≤ atTop) (hone : τ 1=1)
    (T : τ.GNS →L[ℂ] τ.GNS)
    (hTQ : ∀ q : Q,T*τ.gnsStarAlgHom (j q)=τ.gnsStarAlgHom (j q)*T)
    {b c β : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hβ : 0<β) (hβ1 : β ≤ 1) (hβb : β<b)
    (hTC : ∀ q : Q,IsStarProjection q → (τ (j q)).re ≤ b →
      ∀ a : A,j q*a*j q=a → ‖T*τ.gnsStarAlgHom a-τ.gnsStarAlgHom a*T‖ ≤ c*‖a‖)
    (s : unitary A) (hs0 : τ (s:A)=0) (hs2 : (s:A)*(s:A)=1),
    ‖T*τ.gnsStarAlgHom (s:A)-τ.gnsStarAlgHom (s:A)*T‖ ≤ 1040*c
theorem FreeCornerPosition.symmetry_bound [hcst : Fact (Classical.choose OMA.R_mo_51680_R2_H1_R1.optimal ≤ ENNReal.ofReal 1040)] (F : FreeCornerPosition τ ω Q j)
    (hτ : ∀ a b : A,τ (a*b)=τ (b*a)) (hω : (ω : Filter ℕ) ≤ atTop) (hone : τ 1=1)
    (T : τ.GNS →L[ℂ] τ.GNS)
    (hTQ : ∀ q : Q,T*τ.gnsStarAlgHom (j q)=τ.gnsStarAlgHom (j q)*T)
    {b c β : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hβ : 0<β) (hβ1 : β ≤ 1) (hβb : β<b)
    (hTC : ∀ q : Q,IsStarProjection q → (τ (j q)).re ≤ b →
      ∀ a : A,j q*a*j q=a → ‖T*τ.gnsStarAlgHom a-τ.gnsStarAlgHom a*T‖ ≤ c*‖a‖)
    (s : unitary A) (hs0 : τ (s:A)=0) (hs2 : (s:A)*(s:A)=1) :
    ‖T*τ.gnsStarAlgHom (s:A)-τ.gnsStarAlgHom (s:A)*T‖ ≤ 1040*c := by
  change FreeCornerPositionData (sequenceVacuum τ ω) (constantAction τ ω)
    (Set.range ((leftRestricted τ ω).comp (mapSequence j))) at F
  apply generated_free_small_corners_bound τ ω hτ hω hone F.algebra
    (fun n => Fin (F.size n+1)) F.stage F.inclusion F.compatible
    _ F.generated F.free Q j F.in_range F.diffuse T hTQ hb hc hβ hβ1 hβb hTC s hs0 hs2
  intro n q
  simpa only [Fintype.card_fin] using F.unbounded n q
end Kadison.TracialSequence
end
end OAI
-- MatrixFreeSymmetry
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
open Filter
namespace Kadison.OperatorAmplification
open TracialSequence FreeMoments
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type) [Fintype ι] [Nonempty ι] (i₀ : ι) (M Q : VonNeumannAlgebra H) (hQM : Q≤M)
local instance matrixFreeSymmetryDecidableEq : DecidableEq ι := Classical.decEq ι
variable (τ : M →ₚ[ℂ] ℂ)
variable (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ)≤atTop)
variable (F : FreeCornerPosition (MatrixGNS.trace (ι:=ι) τ) ω (matrixVonNeumann ι i₀ Q) (matrixInclusion ι i₀ M Q hQM))
include hω F in
theorem matrix_free_symmetry_bound [hsym : Fact OAI.Kadison.TracialSequence.SymmetryEstimate] (hQ : FactorCorner.IsFactor Q)
    (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (h1 : τ 1=1)
    (T : SumSpace (H:=τ.GNS) ι →L[ℂ] SumSpace (H:=τ.GNS) ι)
    (hTQ : ∀ q : Q,T*diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom (NormalSubalgebra.inclusion M Q hQM q))=
      diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom (NormalSubalgebra.inclusion M Q hQM q))*T)
    {c : ℝ} (hc : 0≤c)
    (hbound : ∀ a : M,‖T*diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)-
      diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)*T‖≤c*‖a‖)
    (s : unitary (CStarMatrix ι ι M)) (hs0 : (MatrixGNS.trace (ι:=ι) τ) (s:CStarMatrix ι ι M)=0)
    (hs2 : (s:CStarMatrix ι ι M)*(s:CStarMatrix ι ι M)=1) :
    ‖diagonal (H:=SumSpace (H:=τ.GNS) ι) ι T*MatrixGNS.representation τ (s:CStarMatrix ι ι M)-
      MatrixGNS.representation τ (s:CStarMatrix ι ι M)*diagonal (H:=SumSpace (H:=τ.GNS) ι) ι T‖≤1040*c := by
  let b : ℝ := (Fintype.card ι : ℝ)⁻¹
  have hn : (1:ℝ)≤Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hb : 0<b := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
  have hb1 : b≤1 := (inv_le_one₀ (lt_of_lt_of_le zero_lt_one hn)).mpr hn
  have hg := hsym.out (MatrixGNS.trace (ι:=ι) τ) ω (matrixVonNeumann ι i₀ Q) (matrixInclusion ι i₀ M Q hQM) F
    (MatrixGNS.trace_mul τ hτ) hω (MatrixGNS.trace_one τ h1) (matrixGNSOperator ι M τ T)
    (matrixGNSOperator_commutes ι i₀ M Q hQM τ T hTQ)
    hb.le hc (show 0<b/2 by positivity) (show b/2≤1 by linarith)
    (show b/2<b by linarith)
    (matrixGNSOperator_small_real_corner ι i₀ M Q hQM τ hQ hτ hfaith h1 T hTQ hc hbound)
    s hs0 hs2
  exact (matrixGNSOperator_commutator_norm ι M τ T (s:CStarMatrix ι ι M)).ge.trans hg
end Kadison.OperatorAmplification
end
end
end
end OAI
-- MainCommutantDistance
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace BigOperators
open ContinuousLinearMap
universe u
namespace Kadison
variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
omit [CompleteSpace K] in
lemma diagonalAmplification_norm_le (h : ℕ) (Y : K →L[ℂ] K) :
    ‖diagonalAmplification h Y‖≤‖Y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Y)
  intro x
  have hs : ‖diagonalAmplification h Y x‖^2≤(‖Y‖*‖x‖)^2 := by
    rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by
      rw [diagonalAmplification_apply,←mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_opNorm Y (x i)) 2)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg Y) (norm_nonneg x))).mp hs
omit [CompleteSpace K] in
@[simp] lemma diagonalAmplification_sub (h : ℕ) (Y Z : K →L[ℂ] K) :
    diagonalAmplification h (Y-Z)=diagonalAmplification h Y-diagonalAmplification h Z := by
  ext x i
  simp
omit [CompleteSpace K] in
lemma diagonal_matrix_commute (h : ℕ) (Z : K →L[ℂ] K)
    (X : Matrix (Fin h) (Fin h) (K →L[ℂ] K))
    (hZ : ∀ i j,Z*X i j=X i j*Z) :
    diagonalAmplification h Z*matrixOperator h X=matrixOperator h X*diagonalAmplification h Z := by
  ext x i
  simp only [mul_apply_eq_comp,diagonalAmplification_apply,matrixOperator_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun A : K →L[ℂ] K => A (x j)) (hZ i j)
omit [CompleteSpace K] in
lemma operator_commutator_norm_le (Y Z : K →L[ℂ] K) : ‖Y*Z-Z*Y‖≤2*‖Y‖*‖Z‖ := by
  calc
    _ ≤ ‖Y*Z‖+‖Z*Y‖ := norm_sub_le _ _
    _ ≤ ‖Y‖*‖Z‖+‖Z‖*‖Y‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring
theorem matrix_commutator_bound_of_commutant_approximation
    (P : VonNeumannAlgebra K) (Y Z : K →L[ℂ] K) {c : ℝ} (hc : ‖Y-Z‖≤c)
    (hZ : ∀ a : P,Z*(a:K →L[ℂ] K)=(a:K →L[ℂ] K)*Z)
    (h : ℕ) (X : Matrix (Fin h) (Fin h) (K →L[ℂ] K)) (hX : ∀ i j,X i j∈P) :
    ‖diagonalAmplification h Y*matrixOperator h X-matrixOperator h X*diagonalAmplification h Y‖ ≤
      2*c*‖matrixOperator h X‖ := by
  have hcomm := diagonal_matrix_commute h Z X (fun i j => hZ ⟨X i j,hX i j⟩)
  have he : diagonalAmplification h Y*matrixOperator h X-matrixOperator h X*diagonalAmplification h Y=
      diagonalAmplification h (Y-Z)*matrixOperator h X-matrixOperator h X*diagonalAmplification h (Y-Z) := by
    rw [diagonalAmplification_sub,sub_mul,mul_sub,hcomm]
    abel
  rw [he]
  exact (operator_commutator_norm_le _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((diagonalAmplification_norm_le h (Y-Z)).trans hc) (by norm_num))
    (norm_nonneg _))
end Kadison
end
end
end
end OAI
-- NormalOriginalTower
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace Kadison.MatrixTower
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (F : ℕ → Stage M)
variable (τ : M →ₚ[ℂ] ℂ) (hnormal : NormalGNS.BoundedWOTContinuous M τ)
include hnormal in
theorem original_gns_generated (a : M) (ha : (a:H →L[ℂ] H)∈generated M F) :
    τ.gnsStarAlgHom a∈Set.centralizer (Set.centralizer
      ((⨆ n,(τ.gnsStarAlgHom.comp (F n).hom).range : StarSubalgebra ℂ (τ.GNS →L[ℂ] τ.GNS)) : Set _)) := by
  let S : StarSubalgebra ℂ (τ.GNS →L[ℂ] τ.GNS) := ⨆ n,(τ.gnsStarAlgHom.comp (F n).hom).range
  let N := NormalGNS.bicommutant S
  let T := (N.toStarSubalgebra.comap τ.gnsStarAlgHom).map M.toStarSubalgebra.subtype
  have hST : stageAlgebra M F≤T := by
    apply iSup_le
    intro n
    rintro x ⟨b,rfl⟩
    refine ⟨(F n).hom b,?_,rfl⟩
    exact NormalGNS.subset_bicommutant S
      ((le_iSup (fun n => (τ.gnsStarAlgHom.comp (F n).hom).range) n) ⟨b,rfl⟩)
  have hSN (b : M) (hb : (b:H →L[ℂ] H)∈stageAlgebra M F) : τ.gnsStarAlgHom b∈N := by
    have hbT := hST hb
    obtain ⟨c,hc,hcb⟩ := hbT
    have he : c=b := Subtype.ext hcb
    change τ.gnsStarAlgHom c∈N at hc
    simpa only [he] using hc
  exact (NormalGNS.mem_bicommutant S _).mp
    (NormalGNS.image_bicommutant_general M τ hnormal (stageAlgebra M F)
      (stageAlgebra_le M F) N hSN a ((mem_generated M F a).mp ha))
private lemma map_stage_range_le {A B : Type*}
    [Semiring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Semiring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (φ : M →⋆ₐ[ℂ] A) (ψ : A →⋆ₐ[ℂ] B) :
    (⨆ n,(φ.comp (F n).hom).range).map ψ≤
      ⨆ n,(ψ.comp (φ.comp (F n).hom)).range := by
  rw [StarSubalgebra.map_le_iff_le_comap]
  apply iSup_le
  intro n
  rintro x ⟨b,rfl⟩
  exact (le_iSup (fun n => (ψ.comp (φ.comp (F n).hom)).range) n) ⟨b,rfl⟩
variable (ι : Type*) [Fintype ι] [DecidableEq ι]
private lemma copies_generated_of {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (φ : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (a : M)
    (ha : φ a∈Set.centralizer (Set.centralizer
      ((⨆ n,(φ.comp (F n).hom).range : StarSubalgebra ℂ (K →L[ℂ] K)) : Set _))) :
    OperatorAmplification.diagonal (H:=K) ι (φ a)∈Set.centralizer (Set.centralizer
      ((⨆ n,((OperatorAmplification.diagonal (H:=K) ι).comp (φ.comp (F n).hom)).range :
        StarSubalgebra ℂ (OperatorAmplification.SumSpace (H:=K) ι →L[ℂ]
          OperatorAmplification.SumSpace (H:=K) ι)) : Set _)) := by
  let S : StarSubalgebra ℂ (K →L[ℂ] K) := ⨆ n,(φ.comp (F n).hom).range
  let ρ := OperatorAmplification.diagonal (H:=K) ι
  have hSR := map_stage_range_le M F φ ρ
  have h := OperatorAmplification.diagonal_bicommutant ι S ha
  intro T hT
  exact h T (fun x hx => hT x (hSR hx))
include hnormal in
theorem original_copies_generated (a : M) (ha : (a:H →L[ℂ] H)∈generated M F) :
    OperatorAmplification.diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)∈
      Set.centralizer (Set.centralizer
        ((⨆ n,((OperatorAmplification.diagonal (H:=τ.GNS) ι).comp
          (τ.gnsStarAlgHom.comp (F n).hom)).range :
          StarSubalgebra ℂ (OperatorAmplification.SumSpace (H:=τ.GNS) ι →L[ℂ]
            OperatorAmplification.SumSpace (H:=τ.GNS) ι)) : Set _)) := by
  exact copies_generated_of M F ι (K:=τ.GNS) τ.gnsStarAlgHom a
    (original_gns_generated M F τ hnormal a ha)
end Kadison.MatrixTower
end
end
end
end OAI
-- UnitaryHaar
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory MeasureTheory.Measure TopologicalSpace
namespace Kadison.UnitaryHaar
variable (A : Type*) [CStarAlgebra A] [FiniteDimensional ℂ A] [Nontrivial A]
abbrev compactUnitary : CompactSpace (unitary A) := by
  let : ProperSpace A := FiniteDimensional.proper ℂ A
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0:A) 1).of_isClosed_subset isClosed_unitary
  intro a ha
  simp only [Metric.mem_closedBall,dist_zero_right]
  exact (CStarRing.norm_of_mem_unitary ha).le
variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
def whole : PositiveCompacts G where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp
def probability : Measure G := haarMeasure (whole G)
instance : IsProbabilityMeasure (probability G) where
  measure_univ := haarMeasure_self
instance : IsMulLeftInvariant (probability G) := by
  dsimp only [probability]
  infer_instance
end Kadison.UnitaryHaar
end
end
end
end OAI
-- RepresentedTowerAverage
namespace OAI
noncomputable section
section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology
open MeasureTheory Filter
namespace Kadison.RepresentedTower
variable {A K : Type*} [CStarAlgebra A]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
def unitaryRepresentation : unitary A →* (K ≃ₗᵢ[ℂ] K) :=
  Unitary.linearIsometryEquiv.toMonoidHom.comp
    { toFun := fun u => ⟨ρ (u:A),Unitary.map_mem ρ u.property⟩
      map_one' := Subtype.ext (map_one ρ)
      map_mul' u v := Subtype.ext (map_mul ρ (u:A) (v:A)) }
lemma conjugate_distance (Y : K →L[ℂ] K) (u : unitary A) :
    ‖CompactAverage.conjugate (unitaryRepresentation ρ) Y u-Y‖=‖Y*ρ (u:A)-ρ (u:A)*Y‖ := by
  let w : unitary (K →L[ℂ] K) := ⟨ρ (u:A),Unitary.map_mem ρ u.property⟩
  have he : CompactAverage.conjugate (unitaryRepresentation ρ) Y u-Y=
      ((w:K →L[ℂ] K)*Y-Y*(w:K →L[ℂ] K))*star (w:K →L[ℂ] K) := by
    change (w:K →L[ℂ] K)*Y*star (w:K →L[ℂ] K)-Y=_
    rw [sub_mul,mul_assoc Y (w:K →L[ℂ] K) (star (w:K →L[ℂ] K)),w.property.2,mul_one]
  rw [he,CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem w.property),norm_sub_rev]
variable (I : ℕ → Type*) [∀ n,Fintype (I n)] [∀ n,DecidableEq (I n)] [∀ n,Nonempty (I n)]
variable (φ : ∀ n,Matrix (I n) (I n) ℂ →⋆ₐ[ℂ] A)
def stageUnitaryMap (n : ℕ) : unitary (Matrix (I n) (I n) ℂ) →* unitary A where
  toFun u := ⟨φ n (u : Matrix (I n) (I n) ℂ),Unitary.map_mem (φ n) u.property⟩
  map_one' := Subtype.ext (map_one (φ n))
  map_mul' u v := Subtype.ext (map_mul (φ n) (u:Matrix (I n) (I n) ℂ) (v:Matrix (I n) (I n) ℂ))
def stageUnitaryRepresentation (n : ℕ) : unitary (Matrix (I n) (I n) ℂ) →* (K ≃ₗᵢ[ℂ] K) :=
  (unitaryRepresentation ρ).comp (stageUnitaryMap I φ n)
omit [∀ (n : ℕ), Nonempty (I n)] in
lemma stageUnitary_continuous (n : ℕ) (x : K) :
    Continuous fun u => stageUnitaryRepresentation ρ I φ n u x := by
  change Continuous fun u : unitary (Matrix (I n) (I n) ℂ) => ρ (φ n (u:_)) x
  exact (((ρ.comp (φ n)).toLinearMap.continuous_of_finiteDimensional).comp
    continuous_subtype_val).clm_apply continuous_const
lemma exists_stage_average (Y : K →L[ℂ] K) {δ : ℝ} (hδ : 0≤δ)
    (hb : ∀ u : unitary A,‖Y*ρ (u:A)-ρ (u:A)*Y‖≤δ) (n : ℕ) :
    ∃ Z : K →L[ℂ] K,‖Z‖≤‖Y‖ ∧ ‖Z-Y‖≤δ ∧
      ∀ a,Z*ρ (φ n a)=ρ (φ n a)*Z := by
  classical
  let := UnitaryHaar.compactUnitary (Matrix (I n) (I n) ℂ)
  let : MeasurableSpace (unitary (Matrix (I n) (I n) ℂ)) := borel _
  let : BorelSpace (unitary (Matrix (I n) (I n) ℂ)) := ⟨rfl⟩
  let U := stageUnitaryRepresentation ρ I φ n
  let μ := UnitaryHaar.probability (unitary (Matrix (I n) (I n) ℂ))
  obtain ⟨Z,hZ,hcomm,hcoeff⟩ := CompactAverage.exists_average U (stageUnitary_continuous ρ I φ n) Y μ
  refine ⟨Z,hZ,?_,?_⟩
  · apply WeakOperatorIntegral.difference_norm μ (CompactAverage.conjugate U Y) _ Z hcoeff Y hδ
    · intro u
      exact (conjugate_distance ρ Y (stageUnitaryMap I φ n u)).le.trans (hb _)
    · intro x y
      exact ((CompactAverage.conjugate_continuous U (stageUnitary_continuous ρ I φ n) Y x).inner
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · let D : Matrix (I n) (I n) ℂ →ₗ[ℂ] (K →L[ℂ] K) :=
      { toFun := fun a => Z*ρ (φ n a)-ρ (φ n a)*Z
        map_add' := by intro a b; simp only [map_add,mul_add,add_mul]; abel
        map_smul' := by intro z a; simp only [map_smul,mul_smul_comm,smul_mul_assoc,smul_sub]; rfl }
    have hD : D=0 := by
      apply LinearMap.ext_on (CStarAlgebra.span_unitary (Matrix (I n) (I n) ℂ))
      intro u hu
      exact sub_eq_zero.mpr (hcomm ⟨u,hu⟩)
    intro a
    exact sub_eq_zero.mp (congrArg (fun D : Matrix (I n) (I n) ℂ →ₗ[ℂ] (K →L[ℂ] K) => D a) hD)
theorem exists_tower_average (hφ : Monotone (fun n => (φ n).range))
    (Y : K →L[ℂ] K) {δ : ℝ} (hδ : 0≤δ)
    (hb : ∀ u : unitary A,‖Y*ρ (u:A)-ρ (u:A)*Y‖≤δ) :
    ∃ Z : K →L[ℂ] K,‖Z‖≤‖Y‖ ∧ ‖Z-Y‖≤δ ∧
      ∀ a : K →L[ℂ] K,a∈Set.centralizer (Set.centralizer
        ((iSup fun n => (ρ.comp (φ n)).range : StarSubalgebra ℂ (K →L[ℂ] K)) : Set (K →L[ℂ] K))) → Z*a=a*Z := by
  choose T hn hd hc using exists_stage_average ρ I φ Y hδ hb
  let ω : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨Z,hZ,hlim⟩ := WeakOperatorLimit.exists_ultralimit ω T ‖Y‖ (norm_nonneg Y) hn
  have hconv : WeakOperatorLimit.Converges T Z (ω:Filter ℕ) := hlim
  refine ⟨Z,hZ,hconv.dist Y hδ (Eventually.of_forall hd),?_⟩
  have hstage (n : ℕ) (a : Matrix (I n) (I n) ℂ) : Z*ρ (φ n a)=ρ (φ n a)*Z := by
    apply hconv.commutes
    apply (Ultrafilter.of_le atTop)
    filter_upwards [eventually_ge_atTop n] with m hm
    obtain ⟨b,hb⟩ := hφ hm (show φ n a∈(φ n).range from ⟨a,rfl⟩)
    rw [←hb]
    exact hc m b
  have hcent : Z∈Set.centralizer ((iSup fun n => (ρ.comp (φ n)).range : StarSubalgebra ℂ (K →L[ℂ] K)) : Set (K →L[ℂ] K)) := by
    have hcomm : (iSup fun n => (ρ.comp (φ n)).range)≤StarSubalgebra.centralizer ℂ ({Z} : Set (K →L[ℂ] K)) := by
      apply iSup_le
      intro n
      rintro a ⟨b,rfl⟩
      rw [StarSubalgebra.mem_centralizer_iff]
      intro z hz
      have he : z=Z := Set.mem_singleton_iff.mp hz
      subst z
      constructor
      · exact hstage n b
      · have hh := congrArg star (hstage n (star b))
        simpa only [star_mul,←map_star,star_star] using! hh.symm
    intro a ha
    exact (((StarSubalgebra.mem_centralizer_iff ℂ).mp (hcomm ha)) Z (Set.mem_singleton Z)).1.symm
  intro a ha
  exact ha Z hcent
end Kadison.RepresentedTower
end
end
end
end OAI
-- NormalCopiesAverage
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace Kadison
namespace RepresentedTower
variable {A K : Type*} [CStarAlgebra A]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
lemma perturbation_bound (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (Y Z : K →L[ℂ] K)
    {δ : ℝ} (hδ : 0≤δ) (hd : ‖Z-Y‖≤δ)
    (hY : ∀ a : A,‖Y*ρ a-ρ a*Y‖≤δ*‖a‖) (a : A) :
    ‖Z*ρ a-ρ a*Z‖≤(3*δ)*‖a‖ := by
  have he : Z*ρ a-ρ a*Z=(Z-Y)*ρ a-ρ a*(Z-Y)+(Y*ρ a-ρ a*Y) := by
    simp only [sub_mul,mul_sub]; abel
  calc
    _ ≤ ‖(Z-Y)*ρ a-ρ a*(Z-Y)‖+‖Y*ρ a-ρ a*Y‖ := by rw [he]; exact norm_add_le _ _
    _ ≤ 2*‖Z-Y‖*‖ρ a‖+δ*‖a‖ := add_le_add (operator_commutator_norm_le _ _) (hY a)
    _ ≤ 2*δ*‖a‖+δ*‖a‖ := by
      gcongr
      exact NonUnitalStarAlgHom.norm_apply_le ρ a
    _ = _ := by ring
end RepresentedTower
namespace MatrixTower
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) [Nontrivial M] (F : ℕ → Stage M)
variable (τ : M →ₚ[ℂ] ℂ) (hnormal : NormalGNS.BoundedWOTContinuous M τ)
variable (ι : Type*) [Fintype ι] [DecidableEq ι]
include hnormal in
theorem original_copies_average (hF : Monotone (fun n => (F n).hom.range))
    (Y : OperatorAmplification.SumSpace (H:=τ.GNS) ι →L[ℂ]
      OperatorAmplification.SumSpace (H:=τ.GNS) ι) {δ : ℝ} (hδ : 0≤δ)
    (hY : ∀ a : M,‖Y*OperatorAmplification.diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)-
      OperatorAmplification.diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)*Y‖≤δ*‖a‖) :
    ∃ Z : OperatorAmplification.SumSpace (H:=τ.GNS) ι →L[ℂ]
      OperatorAmplification.SumSpace (H:=τ.GNS) ι,
      ‖Z‖≤‖Y‖ ∧ ‖Z-Y‖≤δ ∧
      (∀ a : M,(a:H →L[ℂ] H)∈generated M F →
        Z*OperatorAmplification.diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)=
          OperatorAmplification.diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)*Z) ∧
      (∀ a : M,‖Z*OperatorAmplification.diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)-
        OperatorAmplification.diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)*Z‖≤(3*δ)*‖a‖) := by
  let ρ := (OperatorAmplification.diagonal (H:=τ.GNS) ι).comp τ.gnsStarAlgHom
  have hb (u : unitary M) : ‖Y*ρ (u:M)-ρ (u:M)*Y‖≤δ := by
    simpa only [ρ,StarAlgHom.comp_apply,CStarRing.norm_of_mem_unitary u.property,mul_one] using hY (u:M)
  have havg := RepresentedTower.exists_tower_average ρ (fun n => (F n).I)
    (fun n => (F n).hom) hF Y hδ hb
  obtain ⟨Z,hZ,hd,hc⟩ := havg
  refine ⟨Z,hZ,hd,?_,?_⟩
  · intro a ha
    exact hc _ (original_copies_generated M F τ hnormal ι a ha)
  · exact RepresentedTower.perturbation_bound ρ Y Z hδ hd hY
end MatrixTower
end Kadison
end
end
end
end OAI
-- FiniteSquareConditionalBound
namespace OAI
noncomputable section
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
open Filter
namespace Kadison
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
omit [CompleteSpace K] in
lemma commutator_perturbation_unitball (Y Z A : K →L[ℂ] K) {b e : ℝ}
    (hb : ‖Z*A-A*Z‖ ≤ b) (he : ‖Y-Z‖ ≤ e) (hA : ‖A‖ ≤ 1) :
    ‖Y*A-A*Y‖ ≤ b+2*e := by
  have hid : Y*A-A*Y=(Z*A-A*Z)+((Y-Z)*A-A*(Y-Z)) := by
    simp only [sub_mul,mul_sub]; abel
  rw [hid]
  have hn : 0 ≤ e := (norm_nonneg _).trans he
  calc
    _ ≤ ‖Z*A-A*Z‖+‖(Y-Z)*A-A*(Y-Z)‖ := norm_add_le _ _
    _ ≤ b+2*‖Y-Z‖*‖A‖ := add_le_add hb (operator_commutator_norm_le _ _)
    _ ≤ b+2*e := by nlinarith [norm_nonneg (Y-Z),norm_nonneg A]
private lemma commutator_perturbation_starHom
    {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (g : B →⋆ₐ[ℂ] (K →L[ℂ] K))
    (Y Z : A) (s : unitary B) {b e : ℝ}
    (hb : ‖f Z*g (s:B)-g (s:B)*f Z‖ ≤ b) (he : ‖Z-Y‖ ≤ e) :
    ‖f Y*g (s:B)-g (s:B)*f Y‖ ≤ b+2*e := by
  apply commutator_perturbation_unitball (f Y) (f Z) (g (s:B)) hb
  · rw [← map_sub]
    exact (NonUnitalStarAlgHom.norm_apply_le f (Y-Z)).trans
      (by simpa only [norm_sub_rev] using he)
  · exact (NonUnitalStarAlgHom.norm_apply_le g (s:B)).trans
      (LittleGrothendieck.unitary_norm_le_one s)
namespace MatrixTower
open OperatorAmplification TracialSequence
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type) [Fintype ι] [Nonempty ι] (i₀ : ι)
local instance finiteSquareConditionalBoundDecidableEq : DecidableEq ι := Classical.decEq ι
variable (M : VonNeumannAlgebra H) [Nontrivial M] (E : ℕ → Stage M)
variable (τ : M →ₚ[ℂ] ℂ) (hnormal : NormalGNS.BoundedWOTContinuous M τ)
variable (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ atTop)
variable (F : FreeCornerPosition (MatrixGNS.trace (ι:=ι) τ) ω
  (matrixVonNeumann ι i₀ (generated M E))
  (matrixInclusion ι i₀ M (generated M E) (generated_le M E)))
omit [Nonempty ι] in
include hnormal in
private theorem square_original_copies_average
    (hE : Monotone (fun n => (E n).hom.range))
    (Y : SumSpace (H:=τ.GNS) ι →L[ℂ] SumSpace (H:=τ.GNS) ι)
    {δ : ℝ} (hδ : 0≤δ)
    (hY : ∀ a : M, ‖Y*diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)-
      diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)*Y‖≤δ*‖a‖) :
    ∃ Z : SumSpace (H:=τ.GNS) ι →L[ℂ] SumSpace (H:=τ.GNS) ι,
      ‖Z‖≤‖Y‖ ∧ ‖Z-Y‖≤δ ∧
      (∀ a : M, (a:H →L[ℂ] H)∈generated M E →
        Z*diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)=
        diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)*Z) ∧
      (∀ a : M, ‖Z*diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)-
        diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)*Z‖≤(3*δ)*‖a‖) := by
  exact original_copies_average (H:=H) M E τ hnormal ι hE Y hδ hY
include hnormal hω F in
theorem square_symmetry_after_average [hsym : Fact OAI.Kadison.TracialSequence.SymmetryEstimate]
    (hE : Monotone (fun n => (E n).hom.range))
    (hirr : ∀ a : M,(∀ n b,(E n).hom b*a=a*(E n).hom b) → ∃ z : ℂ,a=z • (1:M))
    (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (h1 : τ 1=1)
    (Y : SumSpace (H:=τ.GNS) ι →L[ℂ] SumSpace (H:=τ.GNS) ι)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hY : ∀ a : M,‖Y*diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)-
      diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)*Y‖ ≤ δ*‖a‖)
    (s : unitary (CStarMatrix ι ι M)) (hs0 : MatrixGNS.trace (ι:=ι) τ (s:CStarMatrix ι ι M)=0)
    (hs2 : (s:CStarMatrix ι ι M)*(s:CStarMatrix ι ι M)=1) :
    ‖diagonal (H:=SumSpace (H:=τ.GNS) ι) ι Y*MatrixGNS.representation τ (s:CStarMatrix ι ι M)-
      MatrixGNS.representation τ (s:CStarMatrix ι ι M)*diagonal (H:=SumSpace (H:=τ.GNS) ι) ι Y‖ ≤ 3122*δ := by
  have havg := square_original_copies_average ι M E τ hnormal hE Y hδ hY
  obtain ⟨Z, _, hd, hZQ, hZ⟩ := havg
  have symmetry := matrix_free_symmetry_bound (H := H) ι i₀ M
  have atGenerated := symmetry (generated M E) (generated_le M E) τ
  have atFilter := atGenerated ω hω
  change _ at *
  delta finiteSquareConditionalBoundDecidableEq matrixFreeSymmetryDecidableEq at *
  have inFreePosition := atFilter F
  have inFactor := inFreePosition (generated_factor M E hirr) hτ hfaith h1
  have forAverage := inFactor Z
  have hs := forAverage (fun q => hZQ _ q.property) (mul_nonneg (by norm_num) hδ) hZ s hs0 hs2
  have h := commutator_perturbation_starHom
    (diagonal (H:=SumSpace (H:=τ.GNS) ι) ι)
    (MatrixGNS.representation (ι:=ι) τ) Y Z s hs hd
  convert h using 1; ring
end MatrixTower
end Kadison
end
end OAI
-- MatrixFlatten
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace ComplexOrder
namespace Kadison.MatrixGNS
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
local instance : DecidableEq ι := Classical.decEq ι
local instance : DecidableEq κ := Classical.decEq κ
local instance : DecidableEq (κ×ι) := Classical.decEq (κ×ι)
def flattenHom : CStarMatrix κ κ (CStarMatrix ι ι A) →⋆ₐ[ℂ] CStarMatrix (κ×ι) (κ×ι) A where
  toFun X := CStarMatrix.ofMatrix (fun p q => X p.1 q.1 p.2 q.2)
  map_zero' := rfl
  map_add' X Y := rfl
  map_mul' X Y := by
    ext p q
    change (X*Y) p.1 q.1 p.2 q.2=∑ r : κ×ι,X p.1 r.1 p.2 r.2*Y r.1 q.1 r.2 q.2
    rw [CStarMatrix.mul_apply]
    change (∑ j, (X p.1 j * Y j q.1 : CStarMatrix ι ι A)) p.2 q.2=_
    have heval (Z : κ → CStarMatrix ι ι A) :
        (∑ j,Z j) p.2 q.2=∑ j,Z j p.2 q.2 := by
      suffices ∀ s : Finset κ,(∑ j ∈ s,Z j) p.2 q.2=∑ j∈s,Z j p.2 q.2 from
        this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha,Finset.sum_insert ha]
        change Z a p.2 q.2+(∑ j∈s,Z j) p.2 q.2=Z a p.2 q.2+_
        rw [ih]
    rw [heval]
    simp only [CStarMatrix.mul_apply,Fintype.sum_prod_type]
  map_one' := by
    ext p q
    change (1:CStarMatrix κ κ (CStarMatrix ι ι A)) p.1 q.1 p.2 q.2=
      (1:CStarMatrix (κ×ι) (κ×ι) A) p q
    by_cases hp : p.1=q.1 <;> by_cases hq : p.2=q.2 <;>
      simp [CStarMatrix.one_apply,hp,hq,Prod.ext_iff]
  commutes' z := by
    ext p q
    change (algebraMap ℂ (CStarMatrix κ κ (CStarMatrix ι ι A)) z) p.1 q.1 p.2 q.2=
      (algebraMap ℂ (CStarMatrix (κ×ι) (κ×ι) A) z) p q
    by_cases hp : p.1=q.1 <;> by_cases hq : p.2=q.2 <;>
      simp [CStarMatrix.algebraMap_apply,hp,hq,Prod.ext_iff]
  map_star' X := rfl
omit [PartialOrder A] [StarOrderedRing A] in
lemma flattenHom_bijective : Function.Bijective (flattenHom (A:=A) ι κ) := by
  constructor
  · intro X Y h
    ext i j k l
    exact congrArg (fun Z : CStarMatrix (κ×ι) (κ×ι) A => Z (i,k) (j,l)) h
  · intro X
    refine ⟨CStarMatrix.ofMatrix (fun i j => CStarMatrix.ofMatrix (fun k l => X (i,k) (j,l))),?_⟩
    rfl
def flatten : CStarMatrix κ κ (CStarMatrix ι ι A) ≃⋆ₐ[ℂ] CStarMatrix (κ×ι) (κ×ι) A :=
  StarAlgEquiv.ofBijective (flattenHom ι κ) (flattenHom_bijective ι κ)
omit [PartialOrder A] [StarOrderedRing A] in
@[simp] lemma flatten_apply (X : CStarMatrix κ κ (CStarMatrix ι ι A)) (p q : κ×ι) :
    flatten ι κ X p q=X p.1 q.1 p.2 q.2 := rfl
lemma trace_flatten (τ : A →ₚ[ℂ] ℂ) (X : CStarMatrix κ κ (CStarMatrix ι ι A)) :
    trace (ι:=κ×ι) τ (flatten ι κ X)=trace (ι:=κ) (trace (ι:=ι) τ) X := by
  simp only [trace_apply,flatten_apply,Fintype.sum_prod_type,Fintype.card_prod,
    Nat.cast_mul,mul_inv_rev]
  rw [←Finset.mul_sum]
  ring
def flatBalancedUnitary (X : CStarMatrix ι ι A) (hX : ‖X‖≤1) :
    _root_.unitary (CStarMatrix ((Fin 2)×ι) ((Fin 2)×ι) A) :=
  ⟨flatten ι (Fin 2) (BalancedDilation.symmetry X),
    by
      rw [Unitary.mem_iff]
      have h := (Unitary.mem_iff.mp (BalancedDilation.symmetry_unitary X hX))
      constructor
      · rw [←map_star,←map_mul,h.1,map_one]
      · rw [←map_star,←map_mul,h.2,map_one]⟩
lemma flatBalancedUnitary_sq (X : CStarMatrix ι ι A) (hX : ‖X‖≤1) :
    (flatBalancedUnitary ι X hX:CStarMatrix ((Fin 2)×ι) ((Fin 2)×ι) A)*
      (flatBalancedUnitary ι X hX:CStarMatrix ((Fin 2)×ι) ((Fin 2)×ι) A)=1 := by
  change flatten ι (Fin 2) (BalancedDilation.symmetry X)*
    flatten ι (Fin 2) (BalancedDilation.symmetry X)=1
  rw [←map_mul,BalancedDilation.symmetry_mul_self X hX,map_one]
lemma flatBalancedUnitary_trace (τ : A →ₚ[ℂ] ℂ)
    (hτ : ∀ a b : A,τ (a*b)=τ (b*a)) (X : CStarMatrix ι ι A) (hX : ‖X‖≤1) :
    trace (ι:=(Fin 2)×ι) τ (flatBalancedUnitary ι X hX:
      CStarMatrix ((Fin 2)×ι) ((Fin 2)×ι) A)=0 := by
  change trace (ι:=(Fin 2)×ι) τ (flatten ι (Fin 2) (BalancedDilation.symmetry X))=0
  rw [trace_flatten]
  exact balanced_symmetry_trace_zero (trace (ι:=ι) τ) (trace_mul τ hτ) X hX
end Kadison.MatrixGNS
end
end
end
end OAI
-- BlockDilationBound
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace ComplexOrder
namespace Kadison.OperatorAmplification
variable {A H ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype ι]
local instance blockDilationIndexDecidableEq : DecidableEq ι := Classical.decEq ι
local instance blockDilationFinTwoDecidableEq : DecidableEq (Fin 2) := Classical.decEq (Fin 2)
lemma entry_starHom_matrixRepresentation (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (X : CStarMatrix ι ι A) (i j : ι) :
    entry ι (CyclicColumns.matrixRepresentation ρ X) i j=ρ (X i j) := by
  ext x
  change CyclicColumns.matrixAction (fun i j => ρ (X i j)) (single ι j x) i=ρ (X i j) x
  simp only [CyclicColumns.matrixAction_apply, single_apply]
  simp only [apply_ite, map_zero, Finset.sum_ite_eq',Finset.mem_univ,ite_true]
lemma entry_diagonal_commutator (T : H →L[ℂ] H)
    (X : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) (i j : ι) :
    entry ι (diagonal (H:=H) ι T*X-X*diagonal (H:=H) ι T) i j=
      T*entry ι X i j-entry ι X i j*T := by
  ext v
  simp [entry_apply,mul_apply_eq_comp,diagonal_single]
lemma commutator_entry_norm_le (T : H →L[ℂ] H)
    (X : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) (i j : ι) :
    ‖T*entry ι X i j-entry ι X i j*T‖≤
      ‖diagonal (H:=H) ι T*X-X*diagonal (H:=H) ι T‖ := by
  rw [←entry_diagonal_commutator]
  exact norm_entry_le ι _ i j
theorem balanced_symmetry_commutator_dominates
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Y : H →L[ℂ] H) (X : A) :
    ‖Y*ρ X-ρ X*Y‖≤
      ‖diagonal (H:=H) (Fin 2) Y*
          CyclicColumns.matrixRepresentation ρ (BalancedDilation.symmetry X)-
        CyclicColumns.matrixRepresentation ρ (BalancedDilation.symmetry X)*
          diagonal (H:=H) (Fin 2) Y‖ := by
  have he : entry (Fin 2) (CyclicColumns.matrixRepresentation ρ (BalancedDilation.symmetry X)) 0 1=ρ X := by
    rw [entry_starHom_matrixRepresentation]
    rfl
  simpa only [he] using commutator_entry_norm_le Y
    (CyclicColumns.matrixRepresentation ρ (BalancedDilation.symmetry X)) (0:Fin 2) 1
end Kadison.OperatorAmplification
end
end
end
end OAI
-- MatrixFlattenRepresentation
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace
open ContinuousLinearMap
namespace Kadison.MatrixGNS
open OperatorAmplification CyclicColumns
lemma norm_conjugation {K L : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (U : K ≃ₗᵢ[ℂ] L) (T : K →L[ℂ] K) : ‖U.conjStarAlgEquiv T‖=‖T‖ :=
  StarAlgEquiv.norm_map U.conjStarAlgEquiv T
variable {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
local instance matrixFlattenRepresentationIndexDecidableEq : DecidableEq ι := Classical.decEq ι
local instance matrixFlattenRepresentationCopiesDecidableEq : DecidableEq κ := Classical.decEq κ
def flattenCopies : SumSpace (H:=SumSpace (H:=H) ι) κ ≃ₗᵢ[ℂ] SumSpace (H:=H) (κ×ι) where
  toFun v := WithLp.toLp 2 (fun p => v p.1 p.2)
  invFun v := WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => v (i,j)))
  left_inv v := rfl
  right_inv v := rfl
  map_add' v w := by ext p; rfl
  map_smul' z v := by ext p; rfl
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
omit [CompleteSpace H] in
@[simp] lemma flattenCopies_apply (v : SumSpace (H:=SumSpace (H:=H) ι) κ) (p : κ×ι) :
    flattenCopies ι κ v p=v p.1 p.2 := rfl
omit [CompleteSpace H] in
@[simp] lemma flattenCopies_symm_apply (v : SumSpace (H:=H) (κ×ι)) (i : κ) (j : ι) :
    (flattenCopies (H:=H) ι κ).symm v i j=v (i,j) := rfl
lemma flattenCopies_diagonal (Y : H →L[ℂ] H) :
    (flattenCopies (H:=H) ι κ).conjStarAlgEquiv
      (diagonal (H:=SumSpace (H:=H) ι) κ (diagonal (H:=H) ι Y))=diagonal (H:=H) (κ×ι) Y := by
  ext v p
  rfl
lemma flattenCopies_matrix (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (X : CStarMatrix κ κ (CStarMatrix ι ι A)) :
    (flattenCopies (H:=H) ι κ).conjStarAlgEquiv
      (matrixRepresentation (ι:=κ) (H:=SumSpace (H:=H) ι) (matrixRepresentation (ι:=ι) ρ) X)=matrixRepresentation ρ (flatten ι κ X) := by
  ext v p
  change matrixAction (fun i j => matrixRepresentation ρ (X i j))
    ((flattenCopies (H:=H) ι κ).symm v) p.1 p.2=
      matrixAction (fun i j => ρ (flatten ι κ X i j)) v p
  simp only [matrixAction_apply,WithLp.ofLp_sum,Finset.sum_apply,
    Fintype.sum_prod_type,flatten_apply]
  apply Finset.sum_congr rfl
  intro j _
  change matrixAction (fun i k => ρ (X p.1 j i k))
    ((flattenCopies (H:=H) ι κ).symm v j) p.2=_
  simp only [matrixAction_apply,flattenCopies_symm_apply]
lemma flattenCopies_commutator_norm (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (Y : H →L[ℂ] H) (X : CStarMatrix κ κ (CStarMatrix ι ι A)) :
    ‖diagonal (H:=SumSpace (H:=H) ι) κ (diagonal (H:=H) ι Y)*
        matrixRepresentation (ι:=κ) (H:=SumSpace (H:=H) ι) (matrixRepresentation (ι:=ι) ρ) X-
      matrixRepresentation (ι:=κ) (H:=SumSpace (H:=H) ι) (matrixRepresentation (ι:=ι) ρ) X*
        diagonal (H:=SumSpace (H:=H) ι) κ (diagonal (H:=H) ι Y)‖=
    ‖diagonal (H:=H) (κ×ι) Y*matrixRepresentation ρ (flatten ι κ X)-
        matrixRepresentation ρ (flatten ι κ X)*diagonal (H:=H) (κ×ι) Y‖ := by
  have hn := norm_conjugation (flattenCopies (H:=H) ι κ)
    (diagonal (H:=SumSpace (H:=H) ι) κ (diagonal (H:=H) ι Y)*
        matrixRepresentation (ι:=κ) (H:=SumSpace (H:=H) ι) (matrixRepresentation (ι:=ι) ρ) X-
      matrixRepresentation (ι:=κ) (H:=SumSpace (H:=H) ι) (matrixRepresentation (ι:=ι) ρ) X*
        diagonal (H:=SumSpace (H:=H) ι) κ (diagonal (H:=H) ι Y))
  simpa only [map_sub,map_mul,flattenCopies_diagonal,flattenCopies_matrix] using hn.symm
theorem flatBalanced_commutator_dominates (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (Y : H →L[ℂ] H) (X : CStarMatrix ι ι A) (hX : ‖X‖≤1) :
    ‖diagonal (H:=H) ι Y*matrixRepresentation ρ X-
      matrixRepresentation ρ X*diagonal (H:=H) ι Y‖ ≤
    ‖diagonal (H:=H) ((Fin 2)×ι) Y*
        matrixRepresentation ρ (flatBalancedUnitary ι X hX:CStarMatrix ((Fin 2)×ι) ((Fin 2)×ι) A)-
      matrixRepresentation ρ (flatBalancedUnitary ι X hX:CStarMatrix ((Fin 2)×ι) ((Fin 2)×ι) A)*
        diagonal (H:=H) ((Fin 2)×ι) Y‖ := by
  have h := balanced_symmetry_commutator_dominates (matrixRepresentation ρ) (diagonal (H:=H) ι Y) X
  rw [flattenCopies_commutator_norm] at h
  exact h
end Kadison.MatrixGNS
end
end
end
end OAI
-- HilbertPadding
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace
open ContinuousLinearMap
namespace Kadison.HilbertPadding
variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
def extend (E : H →ₗᵢ[ℂ] K) (T : H →L[ℂ] H) : K →L[ℂ] K :=
  (E.toContinuousLinearMap.comp T).comp E.toContinuousLinearMap.adjoint
lemma norm_extend_le (E : H →ₗᵢ[ℂ] K) (T : H →L[ℂ] H) : ‖extend E T‖ ≤ ‖T‖ := by
  have he : ‖E.toContinuousLinearMap‖ ≤ 1 := E.norm_toContinuousLinearMap_le
  have he' : ‖E.toContinuousLinearMap.adjoint‖ ≤ 1 := by rw [adjoint.norm_map]; exact he
  calc
    _ ≤ ‖E.toContinuousLinearMap‖*‖T‖*‖E.toContinuousLinearMap.adjoint‖ :=
      (opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1*‖T‖*1 := mul_le_mul (mul_le_mul_of_nonneg_right he (norm_nonneg _))
      he' (norm_nonneg _) (by positivity)
    _ = ‖T‖ := by ring
lemma compress_extend (E : H →ₗᵢ[ℂ] K) (T : H →L[ℂ] H) :
    FreeCorner.compress E (extend E T)=T := by
  ext x
  change E.toContinuousLinearMap.adjoint (E (T (E.toContinuousLinearMap.adjoint (E x))))=T x
  simp only [FreeCorner.isometry_adjoint_apply]
lemma norm_extend (E : H →ₗᵢ[ℂ] K) (T : H →L[ℂ] H) : ‖extend E T‖=‖T‖ := by
  apply le_antisymm (norm_extend_le E T)
  simpa only [compress_extend] using FreeCorner.norm_compress_le E (extend E T)
lemma extend_commutator (E : H →ₗᵢ[ℂ] K) (T a : H →L[ℂ] H) (b : K →L[ℂ] K)
    (hl : b.comp E.toContinuousLinearMap=E.toContinuousLinearMap.comp a)
    (hr : E.toContinuousLinearMap.adjoint.comp b=a.comp E.toContinuousLinearMap.adjoint) :
    extend E T*b-b*extend E T=extend E (T*a-a*T) := by
  simp only [extend,mul_def,comp_sub,sub_comp,comp_assoc]
  rw [hr,←comp_assoc b,hl]
  simp only [comp_assoc]
lemma norm_extend_commutator (E : H →ₗᵢ[ℂ] K) (T a : H →L[ℂ] H) (b : K →L[ℂ] K)
    (hl : b.comp E.toContinuousLinearMap=E.toContinuousLinearMap.comp a)
    (hr : E.toContinuousLinearMap.adjoint.comp b=a.comp E.toContinuousLinearMap.adjoint) :
    ‖extend E T*b-b*extend E T‖=‖T*a-a*T‖ := by
  rw [extend_commutator E T a b hl hr,norm_extend]
open OperatorAmplification
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
def leftCopies : SumSpace (H:=H) ι →ₗᵢ[ℂ] SumSpace (H:=H) (ι⊕κ) where
  toFun v := WithLp.toLp 2 (Sum.elim (fun i => v i) (fun _ => 0))
  map_add' v w := by ext i; cases i <;> simp
  map_smul' z v := by ext i; cases i <;> simp
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
omit [CompleteSpace H] in
@[simp] lemma leftCopies_inl (v : SumSpace (H:=H) ι) (i : ι) :
    leftCopies ι κ v (Sum.inl i)=v i := rfl
omit [CompleteSpace H] in
@[simp] lemma leftCopies_inr (v : SumSpace (H:=H) ι) (k : κ) :
    leftCopies ι κ v (Sum.inr k)=0 := rfl
local instance : DecidableEq ι := Classical.decEq ι
local instance : DecidableEq κ := Classical.decEq κ
lemma leftCopies_diagonal (a : H →L[ℂ] H) :
    (diagonal (H:=H) (ι⊕κ) a).comp (leftCopies (H:=H) ι κ).toContinuousLinearMap=
      (leftCopies (H:=H) ι κ).toContinuousLinearMap.comp (diagonal (H:=H) ι a) := by
  ext v i
  cases i <;> simp
lemma adjoint_leftCopies_diagonal (a : H →L[ℂ] H) :
    (leftCopies (H:=H) ι κ).toContinuousLinearMap.adjoint.comp (diagonal (H:=H) (ι⊕κ) a)=
      (diagonal (H:=H) ι a).comp (leftCopies (H:=H) ι κ).toContinuousLinearMap.adjoint := by
  have h := congrArg (fun T => T.adjoint) (leftCopies_diagonal ι κ (star a))
  simpa only [adjoint_comp, ←star_eq_adjoint, ←map_star, star_star] using h
theorem copy_padding_commutator_norm
    (Y : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) (a : H →L[ℂ] H) :
    ‖extend (leftCopies ι κ) Y*diagonal (H:=H) (ι⊕κ) a-
      diagonal (H:=H) (ι⊕κ) a*extend (leftCopies ι κ) Y‖=
        ‖Y*diagonal (H:=H) ι a-diagonal (H:=H) ι a*Y‖ :=
  norm_extend_commutator _ _ _ _ (leftCopies_diagonal ι κ a) (adjoint_leftCopies_diagonal ι κ a)
end Kadison.HilbertPadding
end
end
end
end OAI
-- DoubleCopies
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace
open ContinuousLinearMap
namespace Kadison.HilbertPadding
open OperatorAmplification CyclicColumns
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type*) [Fintype ι]
local instance doubleCopiesIndexDecidableEq : DecidableEq ι := Classical.decEq ι
def doubleCopies : SumSpace (H:=H) ι →ₗᵢ[ℂ] SumSpace (H:=H) ((Fin 2)×ι) where
  toFun v := WithLp.toLp 2 (fun p => if p.1=0 then v p.2 else 0)
  map_add' v w := by ext p; by_cases h : p.1=0 <;> simp [h]
  map_smul' z v := by ext p; by_cases h : p.1=0 <;> simp [h]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,Fin.sum_univ_two]
omit [CompleteSpace H] in
@[simp] lemma doubleCopies_apply (v : SumSpace (H:=H) ι) (p : (Fin 2)×ι) :
    doubleCopies ι v p=if p.1=0 then v p.2 else 0 := rfl
lemma doubleCopies_diagonal (a : H →L[ℂ] H) :
    (diagonal (H:=H) ((Fin 2)×ι) a).comp (doubleCopies (H:=H) ι).toContinuousLinearMap=
      (doubleCopies (H:=H) ι).toContinuousLinearMap.comp (diagonal (H:=H) ι a) := by
  ext v p
  simp only [comp_apply,diagonal_apply,LinearIsometry.coe_toContinuousLinearMap,doubleCopies_apply]
  by_cases h : p.1=0 <;> simp [h]
lemma doubleCopies_adjoint_diagonal (a : H →L[ℂ] H) :
    (doubleCopies (H:=H) ι).toContinuousLinearMap.adjoint.comp (diagonal (H:=H) ((Fin 2)×ι) a)=
      (diagonal (H:=H) ι a).comp (doubleCopies (H:=H) ι).toContinuousLinearMap.adjoint := by
  have h := congrArg (fun T => T.adjoint) (doubleCopies_diagonal ι (star a))
  simpa only [adjoint_comp,←star_eq_adjoint,←map_star,star_star] using h
theorem doubleCopies_commutator_norm
    (Y : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) (a : H →L[ℂ] H) :
    ‖extend (doubleCopies ι) Y*diagonal (H:=H) ((Fin 2)×ι) a-
      diagonal (H:=H) ((Fin 2)×ι) a*extend (doubleCopies ι) Y‖=
        ‖Y*diagonal (H:=H) ι a-diagonal (H:=H) ι a*Y‖ :=
  norm_extend_commutator _ _ _ _ (doubleCopies_diagonal ι a) (doubleCopies_adjoint_diagonal ι a)
end Kadison.HilbertPadding
end
end
end
end OAI
-- AmplificationIsometry
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace
open ContinuousLinearMap
namespace Kadison.HilbertPadding
open OperatorAmplification CyclicColumns
variable {A H K : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (ι : Type*) [Fintype ι]
local instance : DecidableEq ι := Classical.decEq ι
def amplifyIsometry (E : H →ₗᵢ[ℂ] K) : SumSpace (H:=H) ι →ₗᵢ[ℂ] SumSpace (H:=K) ι where
  toFun v := WithLp.toLp 2 (fun i => E (v i))
  map_add' v w := by ext i; simp
  map_smul' z v := by ext i; simp
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [PiLp.norm_sq_eq_of_L2]
omit [CompleteSpace H] [CompleteSpace K] in
@[simp] lemma amplifyIsometry_apply (E : H →ₗᵢ[ℂ] K) (v : SumSpace (H:=H) ι) (i : ι) :
    amplifyIsometry ι E v i=E (v i) := rfl
lemma amplifyIsometry_adjoint (E : H →ₗᵢ[ℂ] K) (v : SumSpace (H:=K) ι) :
    (amplifyIsometry ι E).toContinuousLinearMap.adjoint v=
      WithLp.toLp 2 (fun i => E.toContinuousLinearMap.adjoint (v i)) := by
  apply ext_inner_left ℂ
  intro w
  rw [adjoint_inner_right]
  simp only [PiLp.inner_apply,amplifyIsometry_apply,adjoint_inner_right,
    LinearIsometry.coe_toContinuousLinearMap]
lemma diagonal_extend (E : H →ₗᵢ[ℂ] K) (Y : H →L[ℂ] H) :
    diagonal (H:=K) ι (extend E Y)=extend (amplifyIsometry ι E) (diagonal (H:=H) ι Y) := by
  ext v i
  simp [extend,amplifyIsometry_adjoint]
lemma amplifyIsometry_matrix_intertwines (E : H →ₗᵢ[ℂ] K)
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hE : ∀ a,(σ a).comp E.toContinuousLinearMap=E.toContinuousLinearMap.comp (ρ a))
    (X : CStarMatrix ι ι A) :
    (matrixRepresentation σ X).comp (amplifyIsometry ι E).toContinuousLinearMap=
      (amplifyIsometry ι E).toContinuousLinearMap.comp (matrixRepresentation ρ X) := by
  ext v i
  change matrixAction (fun i j => σ (X i j)) (amplifyIsometry ι E v) i=
    E (matrixAction (fun i j => ρ (X i j)) v i)
  simp only [matrixAction_apply,amplifyIsometry_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun T : H →L[ℂ] K => T (v j)) (hE (X i j))
lemma amplifyIsometry_adjoint_matrix_intertwines (E : H →ₗᵢ[ℂ] K)
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hE : ∀ a,(σ a).comp E.toContinuousLinearMap=E.toContinuousLinearMap.comp (ρ a))
    (X : CStarMatrix ι ι A) :
    (amplifyIsometry ι E).toContinuousLinearMap.adjoint.comp (matrixRepresentation σ X)=
      (matrixRepresentation ρ X).comp (amplifyIsometry ι E).toContinuousLinearMap.adjoint := by
  have h := congrArg (fun T => T.adjoint) (amplifyIsometry_matrix_intertwines ι E ρ σ hE (star X))
  simpa only [adjoint_comp,←star_eq_adjoint,←map_star,star_star] using h
theorem amplified_extension_commutator_norm (E : H →ₗᵢ[ℂ] K)
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hE : ∀ a,(σ a).comp E.toContinuousLinearMap=E.toContinuousLinearMap.comp (ρ a))
    (Y : H →L[ℂ] H) (X : CStarMatrix ι ι A) :
    ‖diagonal (H:=K) ι (extend E Y)*matrixRepresentation σ X-
      matrixRepresentation σ X*diagonal (H:=K) ι (extend E Y)‖=
    ‖diagonal (H:=H) ι Y*matrixRepresentation ρ X-
      matrixRepresentation ρ X*diagonal (H:=H) ι Y‖ := by
  rw [diagonal_extend]
  exact norm_extend_commutator _ _ _ _ (amplifyIsometry_matrix_intertwines ι E ρ σ hE X)
    (amplifyIsometry_adjoint_matrix_intertwines ι E ρ σ hE X)
end Kadison.HilbertPadding
end
end
end
end OAI
-- FiniteSquareContraction
namespace OAI
noncomputable section
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
open Filter
namespace Kadison.MatrixTower
open OperatorAmplification TracialSequence CyclicColumns HilbertPadding
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type) [Fintype ι] [Nonempty ι] (i₀ : ι)
local instance : DecidableEq ι := Classical.decEq ι
local instance finiteSquareContractionDoubledIndexDecidableEq : DecidableEq ((Fin 2)×ι) := Classical.decEq _
omit [Fintype ι] [Nonempty ι] in
private theorem square_index_decidable_eq :
    (inferInstance : DecidableEq ((Fin 2)×ι)) = Classical.decEq _ := rfl
omit [Nonempty ι] in
private lemma square_contraction_norm_le
    {A K : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (Y : SumSpace (H:=K) ι →L[ℂ] SumSpace (H:=K) ι)
    (X : CStarMatrix ι ι A) (hX : ‖X‖ ≤ 1) :
    ‖diagonal (H:=SumSpace (H:=K) ι) ι Y*
        matrixRepresentation ((diagonal (H:=K) ι).comp π) X-
      matrixRepresentation ((diagonal (H:=K) ι).comp π) X*
        diagonal (H:=SumSpace (H:=K) ι) ι Y‖ ≤
    ‖diagonal (H:=SumSpace (H:=K) ((Fin 2)×ι)) ((Fin 2)×ι)
        (extend (doubleCopies (H:=K) ι) Y)*
        matrixRepresentation ((diagonal (H:=K) ((Fin 2)×ι)).comp π)
          (MatrixGNS.flatBalancedUnitary ι X hX)-
      matrixRepresentation ((diagonal (H:=K) ((Fin 2)×ι)).comp π)
          (MatrixGNS.flatBalancedUnitary ι X hX)*
        diagonal (H:=SumSpace (H:=K) ((Fin 2)×ι)) ((Fin 2)×ι)
          (extend (doubleCopies (H:=K) ι) Y)‖ := by
  let ρ := (diagonal (H:=K) ι).comp π
  let σ := (diagonal (H:=K) ((Fin 2)×ι)).comp π
  let Z := extend (doubleCopies (H:=K) ι) Y
  have hd := MatrixGNS.flatBalanced_commutator_dominates ι σ Z X hX
  have hreduce (a : A) := doubleCopies_diagonal ι (π a)
  have hr := amplified_extension_commutator_norm ι (doubleCopies (H:=K) ι) ρ σ hreduce Y X
  rw [hr] at hd
  exact hd
variable (M : VonNeumannAlgebra H) [Nontrivial M] (E : ℕ → Stage M)
variable (τ : M →ₚ[ℂ] ℂ) (hnormal : NormalGNS.BoundedWOTContinuous M τ)
variable (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ atTop)
variable (F : FreeCornerPosition (MatrixGNS.trace (ι:=(Fin 2)×ι) τ) ω
  (matrixVonNeumann ((Fin 2)×ι) (0,i₀) (generated M E))
  (matrixInclusion ((Fin 2)×ι) (0,i₀) M (generated M E) (generated_le M E)))
include hnormal hω F in
theorem square_contraction_after_average [hsym : Fact OAI.Kadison.TracialSequence.SymmetryEstimate]
    (hE : Monotone (fun n => (E n).hom.range))
    (hirr : ∀ a : M,(∀ n b,(E n).hom b*a=a*(E n).hom b) → ∃ z : ℂ,a=z • (1:M))
    (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (h1 : τ 1=1)
    (Y : SumSpace (H:=τ.GNS) ι →L[ℂ] SumSpace (H:=τ.GNS) ι)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hY : ∀ a : M,‖Y*diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)-
      diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)*Y‖ ≤ δ*‖a‖)
    (X : CStarMatrix ι ι M) (hX : ‖X‖≤1) :
    ‖diagonal (H:=SumSpace (H:=τ.GNS) ι) ι Y*MatrixGNS.representation τ X-
      MatrixGNS.representation τ X*diagonal (H:=SumSpace (H:=τ.GNS) ι) ι Y‖ ≤ 3122*δ := by
  let J := (Fin 2)×ι
  let Z := extend (doubleCopies (H:=τ.GNS) ι) Y
  have hZ (a : M) :=
    (doubleCopies_commutator_norm ι Y (τ.gnsStarAlgHom a)).le.trans (hY a)
  have boundRule := square_symmetry_after_average J (0,i₀) M E τ hnormal ω hω
  change _ at boundRule F
  dsimp (config := { instances := true }) only [J, finiteSquareConditionalBoundDecidableEq] at boundRule
  dsimp (config := { instances := true }) only
    [square_index_decidable_eq ι] at F
  have positioned := boundRule F
  have towerBound := positioned hE hirr hτ hfaith h1
  have forZ := towerBound Z hδ hZ
  have hbound := forZ
    (MatrixGNS.flatBalancedUnitary ι X hX)
    (MatrixGNS.flatBalancedUnitary_trace ι τ hτ X hX)
    (MatrixGNS.flatBalancedUnitary_sq ι X hX)
  have h := square_contraction_norm_le ι τ.gnsStarAlgHom Y X hX
  exact h.trans hbound
end Kadison.MatrixTower
end
end OAI
-- RightCopies
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace
open ContinuousLinearMap
namespace Kadison.HilbertPadding
open OperatorAmplification CyclicColumns
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
local instance rightCopiesSourceDecidableEq : DecidableEq ι := Classical.decEq ι
local instance rightCopiesPaddingDecidableEq : DecidableEq κ := Classical.decEq κ
def rightCopies : SumSpace (H:=H) ι →ₗᵢ[ℂ] SumSpace (H:=H) (κ⊕ι) where
  toFun v := WithLp.toLp 2 (Sum.elim (fun _ => 0) (fun i => v i))
  map_add' v w := by ext i; cases i <;> simp
  map_smul' z v := by ext i; cases i <;> simp
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type]
omit [CompleteSpace H] in
@[simp] lemma rightCopies_inl (v : SumSpace (H:=H) ι) (k : κ) :
    rightCopies ι κ v (Sum.inl k)=0 := rfl
omit [CompleteSpace H] in
@[simp] lemma rightCopies_inr (v : SumSpace (H:=H) ι) (i : ι) :
    rightCopies ι κ v (Sum.inr i)=v i := rfl
lemma rightCopies_diagonal (a : H →L[ℂ] H) :
    (diagonal (H:=H) (κ⊕ι) a).comp (rightCopies (H:=H) ι κ).toContinuousLinearMap=
      (rightCopies (H:=H) ι κ).toContinuousLinearMap.comp (diagonal (H:=H) ι a) := by
  ext v i
  cases i <;> simp
lemma rightCopies_adjoint_diagonal (a : H →L[ℂ] H) :
    (rightCopies (H:=H) ι κ).toContinuousLinearMap.adjoint.comp (diagonal (H:=H) (κ⊕ι) a)=
      (diagonal (H:=H) ι a).comp (rightCopies (H:=H) ι κ).toContinuousLinearMap.adjoint := by
  have h := congrArg (fun T => T.adjoint) (rightCopies_diagonal ι κ (star a))
  simpa only [adjoint_comp,←star_eq_adjoint,←map_star,star_star] using h
lemma rightCopies_commutator_norm
    (Y : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) (a : H →L[ℂ] H) :
    ‖extend (rightCopies ι κ) Y*diagonal (H:=H) (κ⊕ι) a-
      diagonal (H:=H) (κ⊕ι) a*extend (rightCopies ι κ) Y‖=
        ‖Y*diagonal (H:=H) ι a-diagonal (H:=H) ι a*Y‖ :=
  norm_extend_commutator _ _ _ _ (rightCopies_diagonal ι κ a) (rightCopies_adjoint_diagonal ι κ a)
end Kadison.HilbertPadding
end
end
end
end OAI
-- MatrixPadding
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace
open ContinuousLinearMap
namespace Kadison.HilbertPadding
open OperatorAmplification CyclicColumns
variable {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
local instance matrixPaddingSourceDecidableEq : DecidableEq ι := Classical.decEq ι
local instance matrixPaddingComplementDecidableEq : DecidableEq κ := Classical.decEq κ
lemma leftCopies_adjoint_apply (v : SumSpace (H:=H) (ι⊕κ)) :
    (leftCopies (H:=H) ι κ).toContinuousLinearMap.adjoint v=
      WithLp.toLp 2 (fun i => v (Sum.inl i)) := by
  apply ext_inner_left ℂ
  intro w
  rw [adjoint_inner_right]
  simp [PiLp.inner_apply,Fintype.sum_sum_type]
def padMatrix : CStarMatrix ι ι A →⋆ₙₐ[ℂ] CStarMatrix (ι⊕κ) (ι⊕κ) A where
  toFun X := CStarMatrix.ofMatrix (Matrix.fromBlocks (fun i j => X i j) 0 0 0)
  map_zero' := by ext i j; cases i <;> cases j <;> simp [Matrix.fromBlocks]
  map_add' X Y := by ext i j; cases i <;> cases j <;> simp [Matrix.fromBlocks]
  map_smul' z X := by ext i j; cases i <;> cases j <;> simp [Matrix.fromBlocks]
  map_mul' X Y := by
    ext i j
    cases i <;> cases j <;>
      simp [CStarMatrix.mul_apply,Fintype.sum_sum_type,Matrix.fromBlocks]
  map_star' X := by
    ext i j
    cases i <;> cases j <;> simp [CStarMatrix.star_apply,Matrix.fromBlocks]
lemma norm_padMatrix_le (X : CStarMatrix ι ι A) : ‖padMatrix ι κ X‖ ≤ ‖X‖ :=
  NonUnitalStarAlgHom.norm_apply_le (padMatrix ι κ) X
lemma representation_padMatrix (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (X : CStarMatrix ι ι A) :
    matrixRepresentation ρ (padMatrix ι κ X)=
      extend (leftCopies (H:=H) ι κ) (matrixRepresentation ρ X) := by
  ext v i
  change matrixAction (fun i j => ρ (padMatrix ι κ X i j)) v i=
    leftCopies (H:=H) ι κ
      (matrixRepresentation ρ X ((leftCopies (H:=H) ι κ).toContinuousLinearMap.adjoint v)) i
  rw [leftCopies_adjoint_apply]
  cases i <;> simp [padMatrix,Fintype.sum_sum_type,matrixRepresentation,matrixAction_apply,Matrix.fromBlocks]
lemma diagonal_commutator_extend (Y : H →L[ℂ] H)
    (T : SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) :
    diagonal (H:=H) (ι⊕κ) Y*extend (leftCopies ι κ) T-
      extend (leftCopies ι κ) T*diagonal (H:=H) (ι⊕κ) Y=
        extend (leftCopies ι κ) (diagonal (H:=H) ι Y*T-T*diagonal (H:=H) ι Y) := by
  have h := extend_commutator (leftCopies (H:=H) ι κ) T (diagonal (H:=H) ι Y)
    (diagonal (H:=H) (ι⊕κ) Y) (leftCopies_diagonal ι κ Y) (adjoint_leftCopies_diagonal ι κ Y)
  have hn := congrArg Neg.neg h
  simpa only [neg_sub,extend,comp_sub,sub_comp] using hn
theorem matrix_padding_commutator_norm (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (Y : H →L[ℂ] H) (X : CStarMatrix ι ι A) :
    ‖diagonal (H:=H) (ι⊕κ) Y*matrixRepresentation ρ (padMatrix ι κ X)-
        matrixRepresentation ρ (padMatrix ι κ X)*diagonal (H:=H) (ι⊕κ) Y‖=
      ‖diagonal (H:=H) ι Y*matrixRepresentation ρ X-
        matrixRepresentation ρ X*diagonal (H:=H) ι Y‖ := by
  rw [representation_padMatrix,diagonal_commutator_extend,norm_extend]
end Kadison.HilbertPadding
end
end
end
end OAI
-- FiniteRectangularContraction
namespace OAI
noncomputable section
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
open Filter
namespace Kadison.MatrixTower
open OperatorAmplification TracialSequence CyclicColumns HilbertPadding
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι κ : Type) [Fintype ι] [Fintype κ] [Nonempty κ] (k₀ : κ)
local instance finiteRectangularContractionIndexDecidableEq : DecidableEq ι := Classical.decEq ι
local instance finiteRectangularContractionColumnDecidableEq : DecidableEq κ := Classical.decEq κ
local instance finiteRectangularContractionSumDecidableEq : DecidableEq (κ⊕ι) := Classical.decEq _
local instance finiteRectangularContractionDoubledSumDecidableEq : DecidableEq ((Fin 2)×(κ⊕ι)) := Classical.decEq _
omit [Fintype ι] [Fintype κ] [Nonempty κ] in
private theorem rectangular_index_decidable_eq :
    (inferInstance : DecidableEq ((Fin 2)×(κ⊕ι))) = Classical.decEq _ := rfl
omit [Nonempty κ] in
private lemma rectangular_contraction_norm_eq
    {A K : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (Y : SumSpace (H:=K) ι →L[ℂ] SumSpace (H:=K) ι)
    (X : CStarMatrix κ κ A) :
    ‖diagonal (H:=SumSpace (H:=K) ι) κ Y *
        matrixRepresentation ((diagonal (H:=K) ι).comp π) X -
      matrixRepresentation ((diagonal (H:=K) ι).comp π) X *
        diagonal (H:=SumSpace (H:=K) ι) κ Y‖ =
    ‖diagonal (H:=SumSpace (H:=K) (κ⊕ι)) (κ⊕ι)
        (extend (rightCopies (H:=K) ι κ) Y) *
        matrixRepresentation ((diagonal (H:=K) (κ⊕ι)).comp π) (padMatrix κ ι X) -
      matrixRepresentation ((diagonal (H:=K) (κ⊕ι)).comp π) (padMatrix κ ι X) *
        diagonal (H:=SumSpace (H:=K) (κ⊕ι)) (κ⊕ι)
          (extend (rightCopies (H:=K) ι κ) Y)‖ := by
  let ρ := (diagonal (H:=K) ι).comp π
  let σ := (diagonal (H:=K) (κ⊕ι)).comp π
  let Z := extend (rightCopies (H:=K) ι κ) Y
  have hp := matrix_padding_commutator_norm κ ι σ Z X
  have hreduce (a : A) := rightCopies_diagonal ι κ (π a)
  have hr := amplified_extension_commutator_norm κ (rightCopies (H:=K) ι κ) ρ σ hreduce Y X
  exact (hp.trans hr).symm
variable (M : VonNeumannAlgebra H) [Nontrivial M] (E : ℕ → Stage M)
variable (τ : M →ₚ[ℂ] ℂ) (hnormal : NormalGNS.BoundedWOTContinuous M τ)
variable (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ atTop)
variable (F : FreeCornerPosition (MatrixGNS.trace (ι:=(Fin 2)×(κ⊕ι)) τ) ω
  (matrixVonNeumann ((Fin 2)×(κ⊕ι)) (0,Sum.inl k₀) (generated M E))
  (matrixInclusion ((Fin 2)×(κ⊕ι)) (0,Sum.inl k₀) M (generated M E) (generated_le M E)))
include hnormal hω F in
theorem rectangular_contraction_after_average [hsym : Fact OAI.Kadison.TracialSequence.SymmetryEstimate]
    (hE : Monotone (fun n => (E n).hom.range))
    (hirr : ∀ a : M,(∀ n b,(E n).hom b*a=a*(E n).hom b) → ∃ z : ℂ,a=z • (1:M))
    (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (h1 : τ 1=1)
    (Y : SumSpace (H:=τ.GNS) ι →L[ℂ] SumSpace (H:=τ.GNS) ι)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hY : ∀ a : M,‖Y*diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)-
      diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)*Y‖ ≤ δ*‖a‖)
    (X : CStarMatrix κ κ M) (hX : ‖X‖≤1) :
    ‖diagonal (H:=SumSpace (H:=τ.GNS) ι) κ Y*
        matrixRepresentation ((diagonal (H:=τ.GNS) ι).comp τ.gnsStarAlgHom) X-
      matrixRepresentation ((diagonal (H:=τ.GNS) ι).comp τ.gnsStarAlgHom) X*
        diagonal (H:=SumSpace (H:=τ.GNS) ι) κ Y‖ ≤ 3122*δ := by
  let J := κ⊕ι
  let Z := extend (rightCopies (H:=τ.GNS) ι κ) Y
  have hZ (a : M) :=
    (rightCopies_commutator_norm ι κ Y (τ.gnsStarAlgHom a)).le.trans (hY a)
  have preF := square_contraction_after_average (H:=H) J (Sum.inl k₀) M E τ hnormal ω hω
  -- Normalize index dictionaries before comparing the matrix algebra parameters.
  change _ at preF F
  dsimp (config := {instances := true}) only
    [J, finiteSquareContractionDoubledIndexDecidableEq] at preF
  dsimp (config := {instances := true}) only [rectangular_index_decidable_eq ι κ] at F
  have withF := preF F
  have withData := withF hE hirr hτ hfaith h1
  have withY := withData Z hδ hZ
  have hbound := withY (padMatrix κ ι X) ((norm_padMatrix_le κ ι X).trans hX)
  have h := rectangular_contraction_norm_eq ι κ τ.gnsStarAlgHom Y X
  exact h.le.trans hbound
end Kadison.MatrixTower
end
end OAI
-- HomogeneousBound
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison
variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
lemma linear_norm_bound_from_unitball (f : V →ₗ[ℂ] W) (C : ℝ)
    (h : ∀ x : V,‖x‖≤1 → ‖f x‖≤C) (x : V) : ‖f x‖≤C*‖x‖ := by
  by_cases hx : x=0
  · simp [hx]
  have hp : 0<‖x‖ := norm_pos_iff.mpr hx
  let z : ℂ := ((‖x‖⁻¹ : ℝ) : ℂ)
  have hz : ‖z‖=‖x‖⁻¹ := by simp [z]
  have hu : ‖z • x‖≤1 := by
    rw [norm_smul,hz,inv_mul_cancel₀ hp.ne']
  have hb : ‖x‖⁻¹*‖f x‖≤C := by
    simpa only [map_smul,norm_smul,hz] using h (z • x) hu
  have hb' := (inv_mul_le_iff₀ hp).mp hb
  simpa only [mul_comm] using hb'
section Algebra
variable {A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] [Star A] [Star B]
def representedCommutator (ρ : A →⋆ₐ[ℂ] B) (Y : B) : A →ₗ[ℂ] B where
  toFun x := Y*ρ x-ρ x*Y
  map_add' x y := by
    simp only [map_add,mul_add,add_mul]
    abel
  map_smul' z x := by
    simp only [map_smul,mul_smul_comm,smul_mul_assoc,smul_sub,RingHom.id_apply]
end Algebra
end Kadison
end
end
end
end OAI
-- FiniteRectangularBound
namespace OAI
noncomputable section
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
open Filter
namespace Kadison.MatrixTower
open OperatorAmplification TracialSequence CyclicColumns HilbertPadding
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι κ : Type) [Fintype ι] [Fintype κ] [Nonempty κ] (k₀ : κ)
local instance finiteRectangularBoundIndexDecidableEq : DecidableEq ι := Classical.decEq ι
local instance finiteRectangularBoundColumnDecidableEq : DecidableEq κ := Classical.decEq κ
local instance finiteRectangularBoundSumDecidableEq : DecidableEq (κ⊕ι) := Classical.decEq _
local instance finiteRectangularBoundDoubledSumDecidableEq : DecidableEq ((Fin 2)×(κ⊕ι)) := Classical.decEq _
omit [Nonempty κ] in
private lemma rectangular_bound_from_unitball
    {A K : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (Y : SumSpace (H:=K) ι →L[ℂ] SumSpace (H:=K) ι)
    (C : ℝ)
    (h : ∀ X : CStarMatrix κ κ A, ‖X‖ ≤ 1 →
      ‖diagonal (H:=SumSpace (H:=K) ι) κ Y *
          matrixRepresentation ((diagonal (H:=K) ι).comp π) X -
        matrixRepresentation ((diagonal (H:=K) ι).comp π) X *
          diagonal (H:=SumSpace (H:=K) ι) κ Y‖ ≤ C)
    (X : CStarMatrix κ κ A) :
    ‖diagonal (H:=SumSpace (H:=K) ι) κ Y *
        matrixRepresentation ((diagonal (H:=K) ι).comp π) X -
      matrixRepresentation ((diagonal (H:=K) ι).comp π) X *
        diagonal (H:=SumSpace (H:=K) ι) κ Y‖ ≤ C * ‖X‖ := by
  let ρ := (diagonal (H:=K) ι).comp π
  let f := representedCommutator (matrixRepresentation (ι:=κ) ρ)
    (diagonal (H:=SumSpace (H:=K) ι) κ Y)
  exact linear_norm_bound_from_unitball f C h X
variable (M : VonNeumannAlgebra H) [Nontrivial M] (E : ℕ → Stage M)
variable (τ : M →ₚ[ℂ] ℂ) (hnormal : NormalGNS.BoundedWOTContinuous M τ)
variable (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ atTop)
variable (F : FreeCornerPosition (MatrixGNS.trace (ι:=(Fin 2)×(κ⊕ι)) τ) ω
  (matrixVonNeumann ((Fin 2)×(κ⊕ι)) (0,Sum.inl k₀) (generated M E))
  (matrixInclusion ((Fin 2)×(κ⊕ι)) (0,Sum.inl k₀) M (generated M E) (generated_le M E)))
include hnormal hω F in
theorem rectangular_bound_after_average [hsym : Fact OAI.Kadison.TracialSequence.SymmetryEstimate]
    (hE : Monotone (fun n => (E n).hom.range))
    (hirr : ∀ a : M,(∀ n b,(E n).hom b*a=a*(E n).hom b) → ∃ z : ℂ,a=z • (1:M))
    (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (h1 : τ 1=1)
    (Y : SumSpace (H:=τ.GNS) ι →L[ℂ] SumSpace (H:=τ.GNS) ι)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hY : ∀ a : M,‖Y*diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)-
      diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)*Y‖ ≤ δ*‖a‖)
    (X : CStarMatrix κ κ M) :
    ‖diagonal (H:=SumSpace (H:=τ.GNS) ι) κ Y*
        matrixRepresentation ((diagonal (H:=τ.GNS) ι).comp τ.gnsStarAlgHom) X-
      matrixRepresentation ((diagonal (H:=τ.GNS) ι).comp τ.gnsStarAlgHom) X*
        diagonal (H:=SumSpace (H:=τ.GNS) ι) κ Y‖ ≤ (3122*δ)*‖X‖ := by
  have preF := rectangular_contraction_after_average ι κ k₀ M E τ hnormal ω hω
  change _ at preF F
  delta finiteRectangularContractionDoubledSumDecidableEq at preF
  delta finiteRectangularBoundDoubledSumDecidableEq at F
  have withF := preF F
  have withData := withF hE hirr hτ hfaith h1
  have withY := withData Y hδ hY
  exact rectangular_bound_from_unitball ι κ τ.gnsStarAlgHom Y (3122*δ) withY X
end Kadison.MatrixTower
end
end OAI
-- FiniteStandardGauge
namespace OAI
noncomputable section
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
open Filter
namespace Kadison.MatrixTower
open OperatorAmplification TracialSequence CyclicColumns HilbertPadding
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι κ : Type) [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (k₀ : κ)
local instance finiteStandardGaugeIndexDecidableEq : DecidableEq ι := Classical.decEq ι
local instance finiteStandardGaugeColumnDecidableEq : DecidableEq κ := Classical.decEq κ
local instance finiteStandardGaugeSumDecidableEq : DecidableEq (κ⊕ι) := Classical.decEq _
local instance finiteStandardGaugeDoubledSumDecidableEq : DecidableEq ((Fin 2)×(κ⊕ι)) := Classical.decEq _
omit [Nonempty κ] in
private theorem finite_standard_representation_estimates
    {A K : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (hπ : Function.Injective π)
    (Y : SumSpace (H:=K) ι →L[ℂ] SumSpace (H:=K) ι)
    (X : CStarMatrix κ κ A) :
    ‖matrixRepresentation ((diagonal (H:=K) ι).comp π) X‖ = ‖X‖ ∧
      ∀ a : A,
        ‖Y * ((diagonal (H:=K) ι).comp π) a - ((diagonal (H:=K) ι).comp π) a * Y‖ ≤
          commutatorSeminorm (NormalGNS.bicommutant (((diagonal (H:=K) ι).comp π).range)) Y * ‖a‖ := by
  let ρ := (diagonal (H:=K) ι).comp π
  let P := NormalGNS.bicommutant ρ.range
  have hdiag : Function.Injective (diagonal (H:=K) ι) := by
    intro a b hab
    ext x
    let i : ι := Classical.choice (inferInstance : Nonempty ι)
    have hh := congrArg (fun T : SumSpace (H:=K) ι →L[ℂ] SumSpace (H:=K) ι =>
      T (single ι i x) i) hab
    simpa only [diagonal_apply,single_apply,ite_true] using hh
  constructor
  · exact CyclicSpatial.matrixRepresentation_norm_eq ρ (hdiag.comp hπ) X
  · intro a
    have hmem : ρ a ∈ P := NormalGNS.subset_bicommutant ρ.range ⟨a,rfl⟩
    exact (commutator_bound P Y hmem).trans
      (mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le ρ a)
        (commutatorSeminorm_nonneg P Y))
variable (M : VonNeumannAlgebra H) [Nontrivial M] (E : ℕ → Stage M)
variable (τ : M →ₚ[ℂ] ℂ) (hnormal : NormalGNS.BoundedWOTContinuous M τ)
variable (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ atTop)
variable (F : FreeCornerPosition (MatrixGNS.trace (ι:=(Fin 2)×(κ⊕ι)) τ) ω
  (matrixVonNeumann ((Fin 2)×(κ⊕ι)) (0,Sum.inl k₀) (generated M E))
  (matrixInclusion ((Fin 2)×(κ⊕ι)) (0,Sum.inl k₀) M (generated M E) (generated_le M E)))
def finiteStandardAlgebra : VonNeumannAlgebra (SumSpace (H:=τ.GNS) ι) :=
  NormalGNS.bicommutant (((diagonal (H:=τ.GNS) ι).comp τ.gnsStarAlgHom).range)
include hnormal hω F in
theorem finite_standard_gauge_bound [hsym : Fact OAI.Kadison.TracialSequence.SymmetryEstimate]
    (hE : Monotone (fun n => (E n).hom.range))
    (hirr : ∀ a : M,(∀ n b,(E n).hom b*a=a*(E n).hom b) → ∃ z : ℂ,a=z • (1:M))
    (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (h1 : τ 1=1)
    (Y : SumSpace (H:=τ.GNS) ι →L[ℂ] SumSpace (H:=τ.GNS) ι)
    (X : CStarMatrix κ κ M) :
    ‖diagonal (H:=SumSpace (H:=τ.GNS) ι) κ Y*
        matrixRepresentation ((diagonal (H:=τ.GNS) ι).comp τ.gnsStarAlgHom) X-
      matrixRepresentation ((diagonal (H:=τ.GNS) ι).comp τ.gnsStarAlgHom) X*
        diagonal (H:=SumSpace (H:=τ.GNS) ι) κ Y‖ ≤
      (3122*commutatorSeminorm (finiteStandardAlgebra ι M τ) Y)*
        ‖matrixRepresentation ((diagonal (H:=τ.GNS) ι).comp τ.gnsStarAlgHom) X‖ := by
  have estimates := finite_standard_representation_estimates ι κ τ.gnsStarAlgHom
    (TracialGNS.left_faithful τ hfaith) Y X
  have hδ := commutatorSeminorm_nonneg (finiteStandardAlgebra ι M τ) Y
  have preF := rectangular_bound_after_average ι κ k₀ M E τ hnormal ω hω
  change _ at preF F
  delta finiteRectangularBoundDoubledSumDecidableEq finiteStandardGaugeDoubledSumDecidableEq at preF F
  have withF := preF F
  have withData := withF hE hirr hτ hfaith h1
  have withY := withData Y hδ estimates.2
  exact (withY X).trans_eq (congrArg
    (fun r : ℝ => (3122 * commutatorSeminorm (finiteStandardAlgebra ι M τ) Y) * r)
    estimates.1.symm)
end Kadison.MatrixTower
end
end OAI
-- FiniteStandardRange
namespace OAI
noncomputable section
open scoped InnerProductSpace ComplexOrder
namespace Kadison.MatrixTower
open OperatorAmplification
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type) [Fintype ι] [Nonempty ι]
local instance finiteStandardRangeIndexDecidableEq : DecidableEq ι := Classical.decEq ι
private lemma diagonal_range_of_closed_range
    {A K : Type*} [CStarAlgebra A]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (N : VonNeumannAlgebra K)
    (hN : ∀ b : K →L[ℂ] K, b∈N ↔ ∃ a : A, π a=b)
    (T : SumSpace (H:=K) ι →L[ℂ] SumSpace (H:=K) ι) :
    T∈NormalGNS.bicommutant (((diagonal (H:=K) ι).comp π).range) ↔
      ∃ a : A, diagonal (H:=K) ι (π a)=T := by
  let ρ := (diagonal (H:=K) ι).comp π
  let i₀ : ι := Classical.choice (inferInstance : Nonempty ι)
  let Q := diagonalVonNeumann ι i₀ N
  have hQ : (Q : Set (SumSpace (H:=K) ι →L[ℂ] SumSpace (H:=K) ι))=Set.range ρ := by
    ext S
    change (∃ b∈N,diagonal (H:=K) ι b=S) ↔ ∃ a : A,ρ a=S
    constructor
    · rintro ⟨b,hb,hbS⟩
      obtain ⟨a,rfl⟩ := (hN b).mp hb
      exact ⟨a,hbS⟩
    · rintro ⟨a,rfl⟩
      exact ⟨π a,(hN _).mpr ⟨a,rfl⟩,rfl⟩
  change T∈NormalGNS.bicommutant ρ.range ↔ ∃ a : A,ρ a=T
  rw [NormalGNS.mem_bicommutant]
  change T∈Set.centralizer (Set.centralizer (Set.range ρ)) ↔ T∈Set.range ρ
  rw [←hQ,Q.centralizer_centralizer]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
theorem finiteStandard_range
    (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (T : SumSpace (H:=τ.GNS) ι →L[ℂ] SumSpace (H:=τ.GNS) ι) :
    T∈finiteStandardAlgebra ι M τ ↔
      ∃ a : M,diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)=T := by
  let N := NormalGNS.bicommutant τ.gnsStarAlgHom.range
  have hrange := NormalGNS.range_bicommutant M τ hτ hnormal
  have hN := fun b => (NormalGNS.mem_bicommutant τ.gnsStarAlgHom.range b).trans
    (Set.ext_iff.mp hrange b)
  exact diagonal_range_of_closed_range ι τ.gnsStarAlgHom N hN T
end Kadison.MatrixTower
end
end OAI
-- FiniteStandardRepresented
namespace OAI
noncomputable section
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
open Filter
namespace Kadison.MatrixTower
open OperatorAmplification TracialSequence CyclicColumns HilbertPadding
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι κ : Type) [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (k₀ : κ)
local instance finiteStandardRepresentedIndexDecidableEq : DecidableEq ι := Classical.decEq ι
local instance finiteStandardRepresentedColumnDecidableEq : DecidableEq κ := Classical.decEq κ
local instance finiteStandardRepresentedSumDecidableEq : DecidableEq (κ⊕ι) := Classical.decEq _
local instance finiteStandardRepresentedDoubledSumDecidableEq : DecidableEq ((Fin 2)×(κ⊕ι)) := Classical.decEq _
variable (M : VonNeumannAlgebra H) [Nontrivial M] (E : ℕ → Stage M)
variable (τ : M →ₚ[ℂ] ℂ) (hnormal : NormalGNS.BoundedWOTContinuous M τ)
variable (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ atTop)
variable (F : FreeCornerPosition (MatrixGNS.trace (ι:=(Fin 2)×(κ⊕ι)) τ) ω
  (matrixVonNeumann ((Fin 2)×(κ⊕ι)) (0,Sum.inl k₀) (generated M E))
  (matrixInclusion ((Fin 2)×(κ⊕ι)) (0,Sum.inl k₀) M (generated M E) (generated_le M E)))
include hnormal hω F in
theorem finite_standard_entrywise_bound [hsym : Fact OAI.Kadison.TracialSequence.SymmetryEstimate]
    (hE : Monotone (fun n => (E n).hom.range))
    (hirr : ∀ a : M,(∀ n b,(E n).hom b*a=a*(E n).hom b) → ∃ z : ℂ,a=z • (1:M))
    (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (h1 : τ 1=1)
    (Y : SumSpace (H:=τ.GNS) ι →L[ℂ] SumSpace (H:=τ.GNS) ι)
    (X : Matrix κ κ (SumSpace (H:=τ.GNS) ι →L[ℂ] SumSpace (H:=τ.GNS) ι))
    (hX : ∀ i j,X i j∈finiteStandardAlgebra ι M τ) :
    ‖diagonal (H:=SumSpace (H:=τ.GNS) ι) κ Y*matrixAction X-
      matrixAction X*diagonal (H:=SumSpace (H:=τ.GNS) ι) κ Y‖ ≤
      (3122*commutatorSeminorm (finiteStandardAlgebra ι M τ) Y)*‖matrixAction X‖ := by
  have hlift (i j : κ) := (finiteStandard_range ι M τ hτ hnormal (X i j)).mp (hX i j)
  let A : CStarMatrix κ κ M := CStarMatrix.ofMatrix (fun i j => Classical.choose (hlift i j))
  have hA (i j : κ) : diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom (A i j))=X i j :=
    Classical.choose_spec (hlift i j)
  have hrep : matrixRepresentation ((diagonal (H:=τ.GNS) ι).comp τ.gnsStarAlgHom) A=matrixAction X := by
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    simp only [CyclicSpatial.represented_matrix_apply,StarAlgHom.comp_apply,hA]
    exact (CyclicColumns.matrixAction_apply X v i).symm
  have gauge := finite_standard_gauge_bound ι κ k₀ M E τ hnormal ω hω
  change _ at gauge F
  delta finiteStandardGaugeDoubledSumDecidableEq finiteStandardRepresentedDoubledSumDecidableEq at gauge F
  have hb := gauge F hE hirr hτ hfaith h1 Y A
  simpa only [hrep] using hb
end Kadison.MatrixTower
end
end OAI
-- FiniteStandardMainInterface
namespace OAI
noncomputable section
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
open Filter
namespace Kadison.MatrixTower
open OperatorAmplification TracialSequence CyclicColumns HilbertPadding
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type) [Fintype ι] [Nonempty ι] (h : ℕ) (hh : 1 ≤ h)
local instance finiteStandardMainInterfaceIndexDecidableEq : DecidableEq ι := Classical.decEq ι
local instance finiteStandardMainInterfaceColumnDecidableEq : DecidableEq (Fin h) := Classical.decEq (Fin h)
local instance finiteStandardMainInterfaceSumDecidableEq : DecidableEq (Fin h⊕ι) := Classical.decEq _
local instance finiteStandardMainInterfaceDoubledSumDecidableEq : DecidableEq ((Fin 2)×(Fin h⊕ι)) := Classical.decEq _
variable (M : VonNeumannAlgebra H) [Nontrivial M] (E : ℕ → Stage M)
variable (τ : M →ₚ[ℂ] ℂ) (hnormal : NormalGNS.BoundedWOTContinuous M τ)
variable (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ atTop)
variable (F : FreeCornerPosition (MatrixGNS.trace (ι:=(Fin 2)×(Fin h⊕ι)) τ) ω
  (matrixVonNeumann ((Fin 2)×(Fin h⊕ι)) (0,Sum.inl (⟨0,lt_of_lt_of_le Nat.zero_lt_one hh⟩ : Fin h)) (generated M E))
  (matrixInclusion ((Fin 2)×(Fin h⊕ι)) (0,Sum.inl (⟨0,lt_of_lt_of_le Nat.zero_lt_one hh⟩ : Fin h)) M (generated M E) (generated_le M E)))
include hnormal hω F in
theorem finite_standard_matrixOperator_bound [hsym : Fact OAI.Kadison.TracialSequence.SymmetryEstimate]
    (hE : Monotone (fun n => (E n).hom.range))
    (hirr : ∀ a : M,(∀ n b,(E n).hom b*a=a*(E n).hom b) → ∃ z : ℂ,a=z • (1:M))
    (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (h1 : τ 1=1)
    (Y : SumSpace (H:=τ.GNS) ι →L[ℂ] SumSpace (H:=τ.GNS) ι)
    (X : Matrix (Fin h) (Fin h) (SumSpace (H:=τ.GNS) ι →L[ℂ] SumSpace (H:=τ.GNS) ι))
    (hX : ∀ i j,X i j∈finiteStandardAlgebra ι M τ) :
    ‖diagonalAmplification h Y*matrixOperator h X-
      matrixOperator h X*diagonalAmplification h Y‖ ≤
      (3122*commutatorSeminorm (finiteStandardAlgebra ι M τ) Y)*‖matrixOperator h X‖ := by
  let k₀ : Fin h := ⟨0,lt_of_lt_of_le Nat.zero_lt_one hh⟩
  let : Nonempty (Fin h) := ⟨k₀⟩
  have represented := finite_standard_entrywise_bound ι (Fin h) k₀ M E τ hnormal ω hω
  change _ at represented F
  delta finiteStandardRepresentedDoubledSumDecidableEq
    finiteStandardMainInterfaceDoubledSumDecidableEq at represented F
  exact represented F hE hirr hτ hfaith h1 Y X hX
end Kadison.MatrixTower
end
end OAI
-- MatrixTowerDiffuse
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.MatrixTower
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
variable (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
  (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (hone : τ 1=1)
include hfaith in
lemma projection_trace_positive {p : M} (hp : IsStarProjection p) (hpn : p≠0) :
    0<(τ p).re := by
  have hn := τ.map_nonneg hp.nonneg
  apply lt_of_le_of_ne hn.1
  intro heq
  apply hpn
  apply hfaith
  rw [hp.isSelfAdjoint.star_eq,hp.isIdempotentElem.eq]
  exact Complex.ext heq.symm hn.2.symm
include hτ hfaith in
lemma diffuse_of_small (hfac : FactorCorner.IsFactor M)
    (hsmall : ∀ ε : ℝ,0<ε → ∃ q : M,IsStarProjection q ∧ q≠0 ∧ (τ q).re<ε) :
    DiffuseProjection.HasNoMinimalProjections M := by
  intro p hpM hp hpn
  let p' : M := ⟨p,hpM⟩
  have hp' : IsStarProjection p' := ⟨Subtype.ext hp.isIdempotentElem.eq,Subtype.ext hp.isSelfAdjoint.star_eq⟩
  have hpn' : p'≠0 := fun h => hpn (congrArg Subtype.val h)
  obtain ⟨q,hq,hqn,hqt⟩ := hsmall (τ p').re (projection_trace_positive M τ hfaith hp' hpn')
  have hle : τ q≤τ p' := ⟨hqt.le,(τ.map_nonneg hq.nonneg).2.symm.trans (τ.map_nonneg hp'.nonneg).2⟩
  have hq' : IsStarProjection (q : H →L[ℂ] H) := hq.map M.toStarSubalgebra.subtype
  obtain ⟨v,hvi⟩ := PartialIsometryOrder.finite_factor_comparison M hfac τ hτ hfaith
    q.property hpM hq' hp hle
  have htrace : τ ⟨v.final,v.final_mem⟩=τ q := by
    rw [←v.trace_initial_final τ hτ]
    exact congrArg τ (Subtype.ext hvi)
  have hpos : 0<(τ ⟨v.final,v.final_mem⟩).re := by
    rw [htrace]; exact projection_trace_positive M τ hfaith hq hqn
  refine ⟨v.final,v.final_mem,v.final_projection,?_,?_,v.target_le⟩
  · intro hz
    have hz' : (⟨v.final,v.final_mem⟩:M)=0 := Subtype.ext hz
    rw [hz',map_zero] at hpos
    exact lt_irrefl _ hpos
  · intro heq
    have heq' : (⟨v.final,v.final_mem⟩:M)=p' := Subtype.ext heq
    rw [heq'] at htrace
    exact (ne_of_lt hqt) (congrArg Complex.re htrace.symm)
include hτ hone in
lemma small_of_stages (F : ℕ → Stage M)
    (hsize : ∀ N : ℕ,∃ n,N<Fintype.card (F n).I) {ε : ℝ} (hε : 0<ε) :
    ∃ q : M,IsStarProjection q ∧ q≠0 ∧ (τ q).re<ε := by
  obtain ⟨N,hN,hNε⟩ := Real.exists_nat_pos_inv_lt hε
  obtain ⟨n,hn⟩ := hsize N
  let i : (F n).I := Classical.choice inferInstance
  let q := (F n).hom (Matrix.single i i 1)
  have hqt : τ q=(Fintype.card (F n).I:ℂ)⁻¹ :=
    MatrixColumnCorner.trace_minimal τ hτ hone (F n).hom i
  have hq : IsStarProjection q := (MatrixColumnCorner.minimal_projection i).map (F n).hom
  refine ⟨q,hq,?_,?_⟩
  · intro hz
    rw [hz,map_zero] at hqt
    exact (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero (α:=(F n).I))) hqt.symm
  · rw [hqt,show (Fintype.card (F n).I:ℂ)=((Fintype.card (F n).I:ℝ):ℂ) by simp,
      ←Complex.ofReal_inv,Complex.ofReal_re]
    exact (inv_anti₀ (by exact_mod_cast hN) (by exact_mod_cast hn.le)).trans_lt hNε
include hτ hfaith hone in
lemma diffuse_of_stages (hfac : FactorCorner.IsFactor M) (F : ℕ → Stage M)
    (hsize : ∀ N : ℕ,∃ n,N<Fintype.card (F n).I) :
    DiffuseProjection.HasNoMinimalProjections M :=
  diffuse_of_small M τ hτ hfaith hfac (fun _ hε => small_of_stages M τ hτ hone F hsize hε)
end Kadison.MatrixTower
end
end
end
end OAI
-- MatrixDiffuseTransfer
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace ComplexOrder
namespace Kadison.OperatorAmplification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type*) [Fintype ι] (i₀ : ι) (M : VonNeumannAlgebra H)
local instance matrixDiffuseTransferIndexDecidableEq : DecidableEq ι := Classical.decEq ι
lemma entry_diagonal (a : H →L[ℂ] H) (i : ι) :
    entry ι (diagonal (H:=H) ι a) i i=a := by
  ext x
  simp only [entry_apply,diagonal_single,single_apply,ite_true]
def diagonalHom : M →⋆ₐ[ℂ] matrixVonNeumann ι i₀ M :=
  rangeRestriction (matrixVonNeumann ι i₀ M)
    ((diagonal (H:=H) ι).comp M.toStarSubalgebra.subtype)
    (fun a => diagonal_mem_matrixVonNeumann ι i₀ M a.property)
lemma coe_diagonalHom (a : M) :
    (diagonalHom ι i₀ M a:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)=
      diagonal (H:=H) ι (a:H →L[ℂ] H) := rfl
lemma diagonalHom_injective : Function.Injective (diagonalHom ι i₀ M) := by
  intro a b h
  apply Subtype.ext
  have he := congrArg (fun T : matrixVonNeumann ι i₀ M =>
    entry ι (T:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) i₀ i₀) h
  simpa only [coe_diagonalHom,entry_diagonal] using he
lemma matrixTrace_diagonal (τ : M →ₚ[ℂ] ℂ) (a : M) :
    matrixTrace ι i₀ M τ (diagonalHom ι i₀ M a)=τ a := by
  rw [matrixTrace_apply]
  have he (i : ι) : (⟨entry ι ((diagonalHom ι i₀ M a):SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) i i,
    (mem_matrixVonNeumann ι i₀ M _).mp (diagonalHom ι i₀ M a).property i i⟩:M)=a := by
    apply Subtype.ext
    exact entry_diagonal ι (a:H →L[ℂ] H) i
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  let : Nonempty ι := ⟨i₀⟩
  rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α:=ι)),one_mul]
theorem matrix_diffuse_of_stages (hM : FactorCorner.IsFactor M)
    (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (h1 : τ 1=1)
    (F : ℕ → MatrixTower.Stage M) (hsize : ∀ N : ℕ,∃ n,N<Fintype.card (F n).I) :
    DiffuseProjection.HasNoMinimalProjections (matrixVonNeumann ι i₀ M) := by
  apply MatrixTower.diffuse_of_small (matrixVonNeumann ι i₀ M) (matrixTrace ι i₀ M τ)
    (matrixTrace_tracial ι i₀ M τ hτ) (matrixTrace_faithful ι i₀ M τ hfaith)
    (factor_matrixVonNeumann ι i₀ M hM)
  intro ε hε
  obtain ⟨q,hq,hqn,hqt⟩ := MatrixTower.small_of_stages M τ hτ h1 F hsize hε
  refine ⟨diagonalHom ι i₀ M q,hq.map (diagonalHom ι i₀ M),?_,?_⟩
  · intro h
    apply hqn
    apply diagonalHom_injective ι i₀ M
    simpa only [map_zero] using h
  · rwa [matrixTrace_diagonal]
end Kadison.OperatorAmplification
end
end
end
end OAI
-- AmplifiedTowerStage
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
namespace Kadison.OperatorAmplification
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type) [Fintype ι] (i₀ : ι) (M : VonNeumannAlgebra H)
local instance amplifiedTowerStageDecidableEq : DecidableEq ι := Classical.decEq ι
omit [CompleteSpace H] [Fintype ι] in
lemma matrixUnit_mul (i j k l : ι) : matrixUnit (H:=H) ι i j*matrixUnit ι k l=
    if j=k then matrixUnit ι i l else 0 := by
  ext x a
  by_cases h : j=k
  · subst k
    simp [mul_apply_eq_comp]
  · simp [mul_apply_eq_comp,single_apply,h]
lemma matrixUnit_star (i j : ι) : star (matrixUnit (H:=H) ι i j)=matrixUnit ι j i := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp only [matrixUnit_apply,PiLp.inner_apply,single_apply]
  have hl : (∑ k : ι,inner ℂ (if k=j then x i else 0) (y k))=inner ℂ (x i) (y j) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  have hr : (∑ k : ι,inner ℂ (x k) (if k=i then y j else 0))=inner ℂ (x i) (y j) := by
    simp [apply_ite]
  exact hl.trans hr.symm
omit [CompleteSpace H] in
lemma sum_matrixUnit : (∑ i : ι,matrixUnit (H:=H) ι i i)=1 := by
  ext x a
  simp [matrixUnit_apply,single_apply]
def scalarMatrixHom : Matrix ι ι ℂ →⋆ₐ[ℂ] matrixVonNeumann ι i₀ M :=
  MatrixUnits.representation (fun i j => ⟨matrixUnit ι i j,matrixUnit_mem ι i₀ M i j⟩)
    (by
      intro i j k l
      apply Subtype.ext
      change matrixUnit ι i j*matrixUnit ι k l=_
      rw [matrixUnit_mul]
      split_ifs <;> rfl)
    (by intro i j; apply Subtype.ext; exact matrixUnit_star ι i j)
    (by
      apply Subtype.ext
      change (matrixVonNeumann ι i₀ M).toStarSubalgebra.subtype
        (∑ i : ι,⟨matrixUnit ι i i,matrixUnit_mem ι i₀ M i i⟩)=1
      rw [map_sum]
      exact sum_matrixUnit (H:=H) ι)
lemma scalarMatrixHom_single (i j : ι) :
    (scalarMatrixHom ι i₀ M (Matrix.single i j 1):SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)=matrixUnit ι i j := by
  simp [scalarMatrixHom,MatrixUnits.representation,Matrix.single_apply,ite_and]
lemma scalarMatrixHom_coe (x : Matrix ι ι ℂ) :
    (scalarMatrixHom ι i₀ M x:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)=
      ∑ i,∑ j,x i j • matrixUnit ι i j := by
  change (matrixVonNeumann ι i₀ M).toStarSubalgebra.subtype
    (∑ i,∑ j,x i j • ⟨matrixUnit ι i j,matrixUnit_mem ι i₀ M i j⟩)=_
  simp only [map_sum,map_smul]
  rfl
lemma scalar_diagonal_commute (x : Matrix ι ι ℂ) (a : M) :
    Commute (scalarMatrixHom ι i₀ M x) (diagonalHom ι i₀ M a) := by
  change _*_=_*_
  apply Subtype.ext
  change (scalarMatrixHom ι i₀ M x:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)*
    (diagonalHom ι i₀ M a:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)=
    (diagonalHom ι i₀ M a:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)*
    (scalarMatrixHom ι i₀ M x:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)
  rw [scalarMatrixHom_coe,coe_diagonalHom]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,matrixUnit_commutes]
variable (E : MatrixTower.Stage M)
def amplifiedStage : MatrixTower.Stage (matrixVonNeumann ι i₀ M) where
  I := ι×E.I
  finite := inferInstance
  dec := inferInstance
  nonempty := ⟨(i₀,Classical.choice inferInstance)⟩
  hom := MatrixTensor.representation (scalarMatrixHom ι i₀ M) ((diagonalHom ι i₀ M).comp E.hom)
    (fun x y => scalar_diagonal_commute ι i₀ M x (E.hom y))
lemma amplifiedStage_scalar (a : Matrix ι ι ℂ) :
    scalarMatrixHom ι i₀ M a∈(amplifiedStage ι i₀ M E).hom.range := by
  have hh := MatrixTensor.left_mem (A := matrixVonNeumann ι i₀ M)
    (I := ι) (J := E.I) (scalarMatrixHom ι i₀ M) ((diagonalHom ι i₀ M).comp E.hom)
    (fun x y => scalar_diagonal_commute ι i₀ M x (E.hom y)) a
  obtain ⟨b,hb⟩ := hh
  exact ⟨b,hb⟩
lemma amplifiedStage_diagonal (a : Matrix E.I E.I ℂ) :
    diagonalHom ι i₀ M (E.hom a)∈(amplifiedStage ι i₀ M E).hom.range := by
  have hh := MatrixTensor.right_mem (A := matrixVonNeumann ι i₀ M)
    (I := ι) (J := E.I) (scalarMatrixHom ι i₀ M) ((diagonalHom ι i₀ M).comp E.hom)
    (fun x y => scalar_diagonal_commute ι i₀ M x (E.hom y)) a
  obtain ⟨b,hb⟩ := hh
  exact ⟨b,hb⟩
end Kadison.OperatorAmplification
end
end
end
end OAI
-- MatrixTensorRange
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators
namespace Kadison.MatrixTensor
variable {A I J : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (φ : Matrix I I ℂ →⋆ₐ[ℂ] A) (ψ : Matrix J J ℂ →⋆ₐ[ℂ] A)
  (hc : ∀ x y,Commute (φ x) (ψ y))
lemma range_le (S : StarSubalgebra ℂ A) (hφ : φ.range≤S) (hψ : ψ.range≤S) :
    (representation φ ψ hc).range≤S := by
  rintro a ⟨x,rfl⟩
  change (∑ i,∑ j,x i j • (φ (Matrix.single i.1 j.1 1)*ψ (Matrix.single i.2 j.2 1)))∈S
  apply S.sum_mem
  intro i _
  apply S.sum_mem
  intro j _
  exact S.smul_mem (S.mul_mem (hφ ⟨_,rfl⟩) (hψ ⟨_,rfl⟩)) _
end Kadison.MatrixTensor
end
end
end
end OAI
-- AmplifiedTowerGeometry
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
namespace Kadison.OperatorAmplification
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type) [Fintype ι] (i₀ : ι) (M : VonNeumannAlgebra H)
local instance amplifiedTowerGeometryIndexDecidableEq : DecidableEq ι := Classical.decEq ι
variable (E : ℕ → MatrixTower.Stage M)
lemma amplifiedStage_monotone (hE : Monotone (fun n => (E n).hom.range)) :
    Monotone (fun n => (amplifiedStage ι i₀ M (E n)).hom.range) := by
  intro n m h
  apply MatrixTensor.range_le (scalarMatrixHom ι i₀ M) ((diagonalHom ι i₀ M).comp (E n).hom)
    (fun x y => scalar_diagonal_commute ι i₀ M x ((E n).hom y))
    ((amplifiedStage ι i₀ M (E m)).hom.range)
  · rintro a ⟨b,rfl⟩
    exact amplifiedStage_scalar ι i₀ M (E m) b
  · rintro a ⟨b,rfl⟩
    obtain ⟨c,hc⟩ := hE h (show (E n).hom b∈(E n).hom.range from ⟨b,rfl⟩)
    change diagonalHom ι i₀ M ((E n).hom b)∈_
    rw [←hc]
    exact amplifiedStage_diagonal ι i₀ M (E m) c
lemma amplifiedStage_irreducible
    (hirr : ∀ a : M,(∀ n b,(E n).hom b*a=a*(E n).hom b) → ∃ c : ℂ,a=c • (1:M))
    (Z : matrixVonNeumann ι i₀ M)
    (hZ : ∀ n b,(amplifiedStage ι i₀ M (E n)).hom b*Z=Z*(amplifiedStage ι i₀ M (E n)).hom b) :
    ∃ c : ℂ,Z=algebraMap ℂ (matrixVonNeumann ι i₀ M) c := by
  have hs (i j : ι) : matrixUnit (H:=H) ι i j*(Z:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)=
      (Z:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)*matrixUnit ι i j := by
    obtain ⟨b,hb⟩ := amplifiedStage_scalar ι i₀ M (E 0) (Matrix.single i j 1)
    change (amplifiedStage ι i₀ M (E 0)).hom b=scalarMatrixHom ι i₀ M (Matrix.single i j 1) at hb
    have hh := hZ 0 b
    rw [hb] at hh
    have hh' := congrArg (matrixVonNeumann ι i₀ M).toStarSubalgebra.subtype hh
    change (scalarMatrixHom ι i₀ M (Matrix.single i j 1):SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)*
      (Z:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)=
      (Z:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)*
      (scalarMatrixHom ι i₀ M (Matrix.single i j 1):SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) at hh'
    rw [scalarMatrixHom_single] at hh'
    exact hh' 
  let a : M := ⟨entry ι (Z:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) i₀ i₀,
    (mem_matrixVonNeumann ι i₀ M Z).mp Z.property i₀ i₀⟩
  have ha (n : ℕ) (b : Matrix (E n).I (E n).I ℂ) : (E n).hom b*a=a*(E n).hom b := by
    obtain ⟨c,hc⟩ := amplifiedStage_diagonal ι i₀ M (E n) b
    apply Subtype.ext
    apply entry_commutes ι (Z:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)
    change (amplifiedStage ι i₀ M (E n)).hom c=diagonalHom ι i₀ M ((E n).hom b) at hc
    have hh := hZ n c
    rw [hc] at hh
    exact congrArg (matrixVonNeumann ι i₀ M).toStarSubalgebra.subtype hh
  obtain ⟨c,hc⟩ := hirr a ha
  refine ⟨c,?_⟩
  apply Subtype.ext
  have hdiag := diagonal_of_matrixUnits ι i₀ (Z:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι) hs
  change (Z:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)=c • 1
  rw [hdiag]
  change diagonal (H:=H) ι (a:H →L[ℂ] H)=_
  rw [hc]
  change diagonal (H:=H) ι (c • 1)=c • 1
  rw [map_smul,map_one]
lemma amplifiedStage_in_relative (R : VonNeumannAlgebra H)
    (hE : ∀ n a,((E n).hom a:H →L[ℂ] H)∈R) (n : ℕ)
    (a : Matrix (amplifiedStage ι i₀ M (E n)).I (amplifiedStage ι i₀ M (E n)).I ℂ) :
    ((amplifiedStage ι i₀ M (E n)).hom a:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)∈matrixVonNeumann ι i₀ R := by
  let S : StarSubalgebra ℂ (matrixVonNeumann ι i₀ M) :=
    (matrixVonNeumann ι i₀ R).toStarSubalgebra.comap (matrixVonNeumann ι i₀ M).toStarSubalgebra.subtype
  apply MatrixTensor.range_le (scalarMatrixHom ι i₀ M) ((diagonalHom ι i₀ M).comp (E n).hom)
    (fun x y => scalar_diagonal_commute ι i₀ M x ((E n).hom y)) S _ _ ⟨a,rfl⟩
  · rintro b ⟨x,rfl⟩
    change (scalarMatrixHom ι i₀ M x:SumSpace (H:=H) ι →L[ℂ] SumSpace (H:=H) ι)∈matrixVonNeumann ι i₀ R
    rw [scalarMatrixHom_coe]
    apply (matrixVonNeumann ι i₀ R).sum_mem
    intro i _
    apply (matrixVonNeumann ι i₀ R).sum_mem
    intro j _
    exact (matrixVonNeumann ι i₀ R).smul_mem (matrixUnit_mem ι i₀ R i j) _
  · rintro b ⟨x,rfl⟩
    exact diagonal_mem_matrixVonNeumann ι i₀ R (hE n x)
lemma amplifiedStage_size (n : ℕ) :
    Fintype.card (amplifiedStage ι i₀ M (E n)).I=Fintype.card ι*Fintype.card (E n).I :=
  Fintype.card_prod ι (E n).I
end Kadison.OperatorAmplification
end
end
end
end OAI
-- MatrixTowerIrreducible
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder BigOperators InnerProductSpace ComplexStarModule
namespace Kadison.MatrixTower
open TracialGNS MatrixExpectation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
lemma exists_selfAdjoint_dense_sequence [TopologicalSpace.SeparableSpace τ.GNS] :
    ∃ x : ℕ → M, (∀ j,IsSelfAdjoint (x j)) ∧
      ∀ a : M,IsSelfAdjoint a → ∀ ε : ℝ,0<ε → ∃ j,‖algebraVector τ (a-x j)‖<ε := by
  classical
  let S : Set τ.GNS := Set.range (fun a : selfAdjoint M => algebraVector τ (a:M))
  have : Nonempty S := ⟨⟨algebraVector τ 0,⟨⟨0,IsSelfAdjoint.zero M⟩,rfl⟩⟩⟩
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq S
  choose x hx using (fun n => (u n).property)
  refine ⟨fun n => (x n:M),fun n => (x n).property,?_⟩
  intro a ha ε hε
  obtain ⟨j,hj⟩ := hu.exists_dist_lt ⟨algebraVector τ a,⟨⟨a,ha⟩,rfl⟩⟩ hε
  refine ⟨j,?_⟩
  change dist (algebraVector τ a) (u j).val<ε at hj
  rwa [←hx j,dist_eq_norm,←map_sub] at hj
variable (hτ : ∀ a b : M,τ (a*b)=τ (b*a)) (hone : τ 1=1)
include hτ hone in
lemma centered_approximation (F : Stage M) (a b : M) :
    ‖algebraVector τ (expectation F.hom a-τ a • (1:M))‖≤
    2*‖algebraVector τ (a-b)‖+‖algebraVector τ (expectation F.hom b-τ b • (1:M))‖ := by
  have he : expectation F.hom a-τ a • (1:M)=
      (expectation F.hom (a-b)-τ (a-b) • (1:M))+
        (expectation F.hom b-τ b • (1:M)) := by
    rw [map_sub,map_sub,sub_smul]
    abel
  have ht : ‖algebraVector τ (τ (a-b) • (1:M))‖≤‖algebraVector τ (a-b)‖ := by
    rw [map_smul,norm_smul]
    have h1 : ‖algebraVector τ (1:M)‖=1 := vacuum_norm τ hone
    rw [h1,mul_one]
    exact MatrixApproximation.trace_norm_le_vector τ hone _
  rw [he,map_add]
  apply (norm_add_le _ _).trans
  apply add_le_add _ le_rfl
  rw [map_sub]
  exact (norm_sub_le _ _).trans (by linarith [norm_vector_le F.hom τ hτ (a-b)])
variable (x : ℕ → M)
  (hxden : ∀ a : M,IsSelfAdjoint a → ∀ ε : ℝ,0<ε → ∃ j,‖algebraVector τ (a-x j)‖<ε)
  (F : ℕ → Stage M)
  (hreq : ∀ j : ℕ,∀ ε : ℝ,0<ε → ∃ n,
    ‖algebraVector τ (expectation (F n).hom (x j)-τ (x j) • (1:M))‖<ε)
  (hfaith : ∀ a : M,τ (star a*a)=0 → a=0)
include hτ hone hxden hreq hfaith in
lemma scalar_of_selfAdjoint_commutes (a : M) (ha : IsSelfAdjoint a)
    (hc : ∀ n b,(F n).hom b*a=a*(F n).hom b) : a=τ a • (1:M) := by
  have hz : algebraVector τ (a-τ a • (1:M))=0 := by
    apply norm_eq_zero.mp
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨j,hj⟩ := hxden a ha (ε/4) (by positivity)
      obtain ⟨n,hn⟩ := hreq j (ε/2) (half_pos hε)
      have he := centered_approximation M τ hτ hone (F n) a (x j)
      rw [fixes (F n).hom a (hc n)] at he
      linarith
    · exact norm_nonneg _
  apply sub_eq_zero.mp
  apply hfaith
  rw [←inner_algebraVector,hz,inner_zero_left]
include hτ hone hxden hreq hfaith in
theorem scalar_of_commutes (a : M)
    (hc : ∀ n b,(F n).hom b*a=a*(F n).hom b) : a=τ a • (1:M) := by
  have hcs : ∀ n b,(F n).hom b*star a=star a*(F n).hom b := by
    intro n b
    have he := congrArg star (hc n (star b))
    simpa only [star_mul,←map_star,star_star] using he.symm
  have hr : (ℜ a:M)=τ (ℜ a:M) • (1:M) := by
    apply scalar_of_selfAdjoint_commutes M τ hτ hone x hxden F hreq hfaith _ (ℜ a).property
    intro n b
    simp only [realPart_apply_coe,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,hc,hcs]
  have hi : (ℑ a:M)=τ (ℑ a:M) • (1:M) := by
    apply scalar_of_selfAdjoint_commutes M τ hτ hone x hxden F hreq hfaith _ (ℑ a).property
    intro n b
    simp only [imaginaryPart_apply_coe,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,hc,hcs]
  have ht : τ a=τ (ℜ a:M)+Complex.I*τ (ℑ a:M) := by
    conv_lhs => rw [←realPart_add_I_smul_imaginaryPart a]
    rw [map_add,map_smul,smul_eq_mul]
  calc
    a=(ℜ a:M)+Complex.I • (ℑ a:M) := (realPart_add_I_smul_imaginaryPart a).symm
    _=τ (ℜ a:M) • (1:M)+Complex.I • (τ (ℑ a:M) • (1:M)) :=
      congrArg₂ (·+·) hr (congrArg (fun z : M => Complex.I • z) hi)
    _=(τ (ℜ a:M)+Complex.I*τ (ℑ a:M)) • (1:M) := by rw [smul_smul,add_smul]
    _=τ a • (1:M) := by rw [←ht]
end Kadison.MatrixTower
end
end
end
end OAI
-- IrreducibleMatrixTower
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.MatrixTower
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H)
def generatedStage (F : ℕ → Stage M) (n : ℕ) : Stage (generated M F) where
  I := (F n).I
  finite := (F n).finite
  dec := (F n).dec
  nonempty := (F n).nonempty
  hom := stageHom M F n
lemma generatedStage_monotone (F : ℕ → Stage M)
    (hF : Monotone (fun n => (F n).hom.range)) :
    Monotone (fun n => (generatedStage M F n).hom.range) := by
  intro n m hnm a ha
  rcases ha with ⟨b,rfl⟩
  obtain ⟨c,hc⟩ := hF hnm (show (F n).hom b∈(F n).hom.range from ⟨b,rfl⟩)
  exact ⟨c,Subtype.ext (congrArg (fun a : M => (a:H →L[ℂ] H)) hc)⟩
variable (τ : M →ₚ[ℂ] ℂ)
variable (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
  (hnormal : NormalGNS.BoundedWOTContinuous M τ)
  (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (hone : τ 1=1)
  (hfac : FactorCorner.IsFactor M) (hdiffuse : DiffuseProjection.HasNoMinimalProjections M)
include hτ hnormal hfaith hone hfac hdiffuse in
theorem exists_irreducible_tower [TopologicalSpace.SeparableSpace τ.GNS] :
    ∃ F : ℕ → Stage M,
      Monotone (fun n => (F n).hom.range) ∧
      (∀ n,n+1≤Fintype.card (F n).I) ∧
      (∀ a : H →L[ℂ] H,a∈M → a∈Set.centralizer (generated M F : Set (H →L[ℂ] H)) →
        ∃ z : ℂ,a=z • (1:H →L[ℂ] H)) ∧
      FactorCorner.IsFactor (generated M F) ∧
      DiffuseProjection.HasNoMinimalProjections (generated M F) := by
  obtain ⟨x,hx,hxden⟩ := exists_selfAdjoint_dense_sequence M τ
  let F := tower M τ hτ hnormal hfaith hone hfac hdiffuse x hx
  have hsize : ∀ n,n+1≤Fintype.card (F n).I := tower_size M τ hτ hnormal hfaith hone hfac hdiffuse x hx
  have hirr : ∀ a : M,(∀ n b,(F n).hom b*a=a*(F n).hom b) → ∃ z : ℂ,a=z • (1:M) := by
    intro a ha
    refine ⟨τ a,?_⟩
    exact scalar_of_commutes M τ hτ hone x hxden F
      (fun j _ hε => tower_requirement M τ hτ hnormal hfaith hone hfac hdiffuse x hx j hε) hfaith a ha
  have hR := generated_factor M F hirr
  refine ⟨F,tower_increasing M τ hτ hnormal hfaith hone hfac hdiffuse x hx,hsize,
    generated_irreducible M F hirr,hR,?_⟩
  let ρ := NormalSubalgebra.trace M (generated M F) (generated_le M F) τ
  apply diffuse_of_stages (generated M F) ρ
    (NormalSubalgebra.tracial M _ _ τ hτ)
    (NormalSubalgebra.faithful M _ _ τ hfaith)
    (NormalSubalgebra.one M _ _ τ hone) hR (generatedStage M F)
  intro N
  exact ⟨N,lt_of_lt_of_le (Nat.lt_succ_self N) (hsize N)⟩
end Kadison.MatrixTower
end
end
end
end OAI
-- MatrixStandardForm
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace ComplexOrder
namespace Kadison.OperatorAmplification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type*) [Fintype ι] (i₀ : ι) (M : VonNeumannAlgebra H)
local instance matrixStandardFormDecidableEq : DecidableEq ι := Classical.decEq ι
variable (τ : M →ₚ[ℂ] ℂ)
def standardMatrixRepresentation : matrixVonNeumann ι i₀ M →⋆ₐ[ℂ]
    (MatrixGNS.ArraySpace (ι:=ι) τ →L[ℂ] MatrixGNS.ArraySpace (ι:=ι) τ) :=
  (MatrixGNS.representation (ι:=ι) τ).comp (matrixEquiv ι i₀ M).symm.toStarAlgHom
lemma standardMatrixRepresentation_equiv (X : CStarMatrix ι ι M) :
    standardMatrixRepresentation ι i₀ M τ (matrixEquiv ι i₀ M X)=
      MatrixGNS.representation (ι:=ι) τ X := by
  change MatrixGNS.representation (ι:=ι) τ
    ((matrixEquiv ι i₀ M).symm (matrixEquiv ι i₀ M X))=_
  exact congrArg (MatrixGNS.representation (ι:=ι) τ) ((matrixEquiv ι i₀ M).symm_apply_apply X)
lemma standardMatrixTrace_vector (X : matrixVonNeumann ι i₀ M) :
    matrixTrace ι i₀ M τ X=inner ℂ (MatrixGNS.vacuum (ι:=ι) τ)
      (standardMatrixRepresentation ι i₀ M τ X (MatrixGNS.vacuum (ι:=ι) τ)) := rfl
lemma standardMatrix_vacuum_cyclic : DenseRange (fun X : matrixVonNeumann ι i₀ M =>
    standardMatrixRepresentation ι i₀ M τ X (MatrixGNS.vacuum (ι:=ι) τ)) := by
  let : Nonempty ι := ⟨i₀⟩
  apply (MatrixGNS.dense_vacuumOrbit (ι:=ι) τ).mono
  rintro y ⟨X,rfl⟩
  exact ⟨matrixEquiv ι i₀ M X,congrArg (fun T => T (MatrixGNS.vacuum (ι:=ι) τ))
    (standardMatrixRepresentation_equiv ι i₀ M τ X)⟩
def standardMatrixUnitary :=
  VectorGNS.equivalence (matrixTrace ι i₀ M τ) (standardMatrixRepresentation ι i₀ M τ)
    (MatrixGNS.vacuum (ι:=ι) τ) (standardMatrixTrace_vector ι i₀ M τ)
    (standardMatrix_vacuum_cyclic ι i₀ M τ)
lemma standardMatrixUnitary_intertwines (X : matrixVonNeumann ι i₀ M)
    (v : (matrixTrace ι i₀ M τ).GNS) :
    standardMatrixUnitary ι i₀ M τ ((matrixTrace ι i₀ M τ).gnsStarAlgHom X v)=
      standardMatrixRepresentation ι i₀ M τ X (standardMatrixUnitary ι i₀ M τ v) :=
  VectorGNS.equivalence_intertwines _ _ _ _ _ _ _
lemma standardMatrixUnitary_algebraVector (X : CStarMatrix ι ι M) :
    standardMatrixUnitary ι i₀ M τ
      (TracialGNS.algebraVector (matrixTrace ι i₀ M τ) (matrixEquiv ι i₀ M X))=
    MatrixGNS.scale ι • MatrixGNS.algebraArray τ X := by
  rw [standardMatrixUnitary,VectorGNS.equivalence_algebraVector,
    standardMatrixRepresentation_equiv,MatrixGNS.representation_vacuum]
end Kadison.OperatorAmplification
end
end
end
end OAI
-- MatrixTowerInclusion
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.MatrixTower
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (F : ℕ → Stage M)
variable [Nontrivial M] (hF : Monotone (fun n => (F n).hom.range))
lemma stage_injective (n : ℕ) : Function.Injective (F n).hom :=
  (F n).hom.toAlgHom.toRingHom.injective
def stageInclusion {n m : ℕ} (h : n ≤ m) :
    Matrix (F n).I (F n).I ℂ →⋆ₐ[ℂ] Matrix (F m).I (F m).I ℂ :=
  (StarAlgEquiv.ofInjective (F m).hom (stage_injective M F m)).symm.toStarAlgHom.comp
    ((StarSubalgebra.inclusion (hF h)).comp (F n).hom.rangeRestrict)
lemma stageInclusion_commutes {n m : ℕ} (h : n ≤ m) (a : Matrix (F n).I (F n).I ℂ) :
    (F m).hom (stageInclusion M F hF h a)=(F n).hom a := by
  let e := StarAlgEquiv.ofInjective (F m).hom (stage_injective M F m)
  let b : (F m).hom.range := ⟨(F n).hom a,hF h ⟨a,rfl⟩⟩
  exact congrArg Subtype.val (e.apply_symm_apply b)
omit [Nontrivial M] in
lemma unbounded_above_of_sizes (hsize : ∀ n,n+1 ≤ Fintype.card (F n).I) (n q : ℕ) :
    ∃ m,n ≤ m ∧ q ≤ Fintype.card (F m).I := by
  refine ⟨max n q,le_max_left _ _,?_⟩
  exact (le_max_right n q).trans ((Nat.le_succ _).trans (hsize _))
end Kadison.MatrixTower
end
end
end
end OAI
-- MatrixIndexEquiv
namespace OAI
noncomputable section
section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Kadison.MatrixTower
def matrixIndexEquiv {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) : Matrix I I ℂ ≃⋆ₐ[ℂ] Matrix J J ℂ where
  __ := (Matrix.reindexAlgEquiv ℂ ℂ e).toRingEquiv
  map_smul' c a := by ext i j; rfl
  map_star' a := by
    change Matrix.reindex e e a.conjTranspose=(Matrix.reindex e e a).conjTranspose
    exact (Matrix.conjTranspose_reindex e e a).symm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (F : ℕ → Stage M)
def normalizedSize (n : ℕ) : ℕ := Fintype.card (F n).I-1
lemma normalizedSize_succ (n : ℕ) : normalizedSize M F n+1=Fintype.card (F n).I := by
  have h := Fintype.card_pos (α := (F n).I)
  unfold normalizedSize
  omega
def normalizedIndex (n : ℕ) : Fin (normalizedSize M F n+1) ≃ (F n).I :=
  (finCongr (normalizedSize_succ M F n)).trans (Fintype.equivFin (F n).I).symm
def normalizedStage (n : ℕ) : Matrix (Fin (normalizedSize M F n+1)) (Fin (normalizedSize M F n+1)) ℂ →⋆ₐ[ℂ] M :=
  (F n).hom.comp (matrixIndexEquiv (normalizedIndex M F n)).toStarAlgHom
lemma normalizedStage_range (n : ℕ) : (normalizedStage M F n).range=(F n).hom.range := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨matrixIndexEquiv (normalizedIndex M F n) b,rfl⟩
  · rintro ⟨b,rfl⟩
    refine ⟨(matrixIndexEquiv (normalizedIndex M F n)).symm b,?_⟩
    change (F n).hom (matrixIndexEquiv (normalizedIndex M F n) ((matrixIndexEquiv (normalizedIndex M F n)).symm b))=_
    rw [StarAlgEquiv.apply_symm_apply]
    rfl
variable [Nontrivial M] (hF : Monotone (fun n => (F n).hom.range))
def normalizedInclusion {n m : ℕ} (h : n ≤ m) :
    Matrix (Fin (normalizedSize M F n+1)) (Fin (normalizedSize M F n+1)) ℂ →⋆ₐ[ℂ]
    Matrix (Fin (normalizedSize M F m+1)) (Fin (normalizedSize M F m+1)) ℂ :=
  (matrixIndexEquiv (normalizedIndex M F m)).symm.toStarAlgHom.comp
    ((stageInclusion M F hF h).comp (matrixIndexEquiv (normalizedIndex M F n)).toStarAlgHom)
lemma normalizedInclusion_commutes {n m : ℕ} (h : n ≤ m) (a) :
    normalizedStage M F m (normalizedInclusion M F hF h a)=normalizedStage M F n a := by
  change (F m).hom (matrixIndexEquiv (normalizedIndex M F m)
    ((matrixIndexEquiv (normalizedIndex M F m)).symm
      (stageInclusion M F hF h (matrixIndexEquiv (normalizedIndex M F n) a))))=_
  rw [StarAlgEquiv.apply_symm_apply,stageInclusion_commutes]
  rfl
end Kadison.MatrixTower
end
end
end
end OAI
-- PartialUnitaryAlgebra
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.FinitePatching
variable (A : Type*) [CStarAlgebra A]
structure PartialUnitary where
  val : A
  support : A
  projection : IsStarProjection support
  star_mul : star val*val=support
  mul_star : val*star val=support
  mul_support : val*support=val
  support_mul : support*val=val
namespace PartialUnitary
variable {A}
lemma norm_le_one (v : PartialUnitary A) : ‖v.val‖ ≤ 1 := by
  have h := v.projection.norm_le v.support
  rw [←v.star_mul,CStarRing.norm_star_mul_self] at h
  nlinarith [_root_.norm_nonneg v.val]
@[simp] lemma star_mul_support (v : PartialUnitary A) : star v.val*v.support=star v.val := by
  simpa only [StarMul.star_mul,v.projection.isSelfAdjoint.star_eq,star_star] using
    congrArg star v.support_mul
@[simp] lemma support_mul_star (v : PartialUnitary A) : v.support*star v.val=star v.val := by
  simpa only [StarMul.star_mul,v.projection.isSelfAdjoint.star_eq,star_star] using
    congrArg star v.mul_support
def power (v : PartialUnitary A) : ℤ → A
  | .ofNat 0 => v.support
  | .ofNat (n+1) => v.val^(n+1)
  | .negSucc n => (star v.val)^(n+1)
@[simp] lemma power_zero (v : PartialUnitary A) : v.power 0=v.support := rfl
@[simp] lemma power_nat_succ (v : PartialUnitary A) (n : ℕ) :
    v.power (n+1 : ℕ)=v.val^(n+1) := rfl
@[simp] lemma power_negSucc (v : PartialUnitary A) (n : ℕ) :
    v.power (.negSucc n)=(star v.val)^(n+1) := rfl
lemma power_support (v : PartialUnitary A) (k : ℤ) : v.power k*v.support=v.power k := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact v.projection.isIdempotentElem.eq
    | succ n =>
      simp only [power,pow_succ,mul_assoc,v.mul_support]
  | negSucc n => simp only [power,pow_succ,mul_assoc,v.star_mul_support]
lemma support_power (v : PartialUnitary A) (k : ℤ) : v.support*v.power k=v.power k := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact v.projection.isIdempotentElem.eq
    | succ n => simp only [power,pow_succ',←mul_assoc,v.support_mul]
  | negSucc n => simp only [power,pow_succ',←mul_assoc,v.support_mul_star]
lemma power_norm (v : PartialUnitary A) (k : ℤ) : ‖v.power k‖ ≤ 1 := by
  have hp (a : A) (ha : ‖a‖ ≤ 1) (n : ℕ) : ‖a^(n+1)‖ ≤ 1 :=
    (norm_pow_le' a (Nat.succ_pos n)).trans (pow_le_one₀ (_root_.norm_nonneg _) ha)
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact v.projection.norm_le _
    | succ n => exact hp _ v.norm_le_one _
  | negSucc n => exact hp _ (by simpa using v.norm_le_one) _
lemma star_power (v : PartialUnitary A) (k : ℤ) : star (v.power k)=v.power (-k) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact v.projection.isSelfAdjoint.star_eq
    | succ n => simp only [power,star_pow]; rfl
  | negSucc n => simp only [power,star_pow,star_star]; rfl
lemma orthogonal_support_symm {v w : PartialUnitary A}
    (h : v.support*w.support=0) : w.support*v.support=0 := by
  simpa only [StarMul.star_mul,v.projection.isSelfAdjoint.star_eq,w.projection.isSelfAdjoint.star_eq,
    star_zero] using congrArg star h
lemma power_mul_power_zero {v w : PartialUnitary A} (h : v.support*w.support=0)
    (k l : ℤ) : v.power k*w.power l=0 := by
  calc
    _=(v.power k*v.support)*(w.support*w.power l) := by rw [power_support,support_power]
    _=0 := by rw [mul_assoc,←mul_assoc v.support,h,zero_mul,mul_zero]
lemma val_mul_zero {v w : PartialUnitary A} (h : v.support*w.support=0) : v.val*w.val=0 :=
  by simpa [power] using power_mul_power_zero h 1 1
lemma star_val_mul_zero {v w : PartialUnitary A} (h : v.support*w.support=0) :
    star v.val*w.val=0 := by simpa [power] using power_mul_power_zero h (Int.negSucc 0) 1
lemma val_mul_star_zero {v w : PartialUnitary A} (h : v.support*w.support=0) :
    v.val*star w.val=0 := by simpa [power] using power_mul_power_zero h 1 (Int.negSucc 0)
def add (v w : PartialUnitary A) (h : v.support*w.support=0) : PartialUnitary A where
  val := v.val+w.val
  support := v.support+w.support
  projection := by
    constructor
    · dsimp [IsIdempotentElem]
      rw [add_mul,mul_add,mul_add,v.projection.isIdempotentElem.eq,
        w.projection.isIdempotentElem.eq,h,orthogonal_support_symm h]
      simp
    · exact v.projection.isSelfAdjoint.add w.projection.isSelfAdjoint
  star_mul := by
    rw [star_add,add_mul,mul_add,mul_add,v.star_mul,w.star_mul,
      star_val_mul_zero h,star_val_mul_zero (orthogonal_support_symm h)]
    simp
  mul_star := by
    rw [star_add,add_mul,mul_add,mul_add,v.mul_star,w.mul_star,
      val_mul_star_zero h,val_mul_star_zero (orthogonal_support_symm h)]
    simp
  mul_support := by
    have h1 := power_mul_power_zero h 1 0
    have h2 := power_mul_power_zero (orthogonal_support_symm h) 1 0
    simp [power] at h1 h2
    rw [add_mul,mul_add,mul_add,v.mul_support,w.mul_support,h1,h2]
    simp
  support_mul := by
    have h1 := power_mul_power_zero h 0 1
    have h2 := power_mul_power_zero (orthogonal_support_symm h) 0 1
    simp [power] at h1 h2
    rw [add_mul,mul_add,mul_add,v.support_mul,w.support_mul,h1,h2]
    simp
lemma pow_add_of_mul_zero {a b : A} (hab : a*b=0) (hba : b*a=0) (n : ℕ) :
    (a+b)^(n+1)=a^(n+1)+b^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : a^(n+1)*b=0 := by rw [pow_succ,mul_assoc,hab,mul_zero]
    have h2 : b^(n+1)*a=0 := by rw [pow_succ,mul_assoc,hba,mul_zero]
    rw [pow_succ,ih,add_mul,mul_add,mul_add,h1,h2]
    simp only [add_zero,zero_add,←pow_succ]
lemma add_power (v w : PartialUnitary A) (h : v.support*w.support=0) (k : ℤ) :
    (v.add w h).power k=v.power k+w.power k := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      exact pow_add_of_mul_zero (val_mul_zero h) (val_mul_zero (orthogonal_support_symm h)) n
  | negSucc n =>
    change (star (v.val+w.val))^(n+1)=(star v.val)^(n+1)+(star w.val)^(n+1)
    rw [star_add]
    apply pow_add_of_mul_zero
    · simpa only [StarMul.star_mul,star_zero] using congrArg star (val_mul_zero (orthogonal_support_symm h))
    · simpa only [StarMul.star_mul,star_zero] using congrArg star (val_mul_zero h)
def zero : PartialUnitary A where
  val := 0
  support := 0
  projection := IsStarProjection.zero A
  star_mul := by simp
  mul_star := by simp
  mul_support := by simp
  support_mul := by simp
@[simp] lemma zero_power (k : ℤ) : (zero : PartialUnitary A).power k=0 := by
  cases k with
  | ofNat n => cases n <;> simp [power,zero]
  | negSucc n => simp [power,zero]
end PartialUnitary
end Kadison.FinitePatching
end
end
end
end OAI
-- TracialL2Tools
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.TracialL2
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ)
def norm (a : A) : ℝ := ‖τ.toPreGNS a‖
lemma norm_nonneg (a : A) : 0≤norm τ a := _root_.norm_nonneg _
lemma norm_sq (a : A) : norm τ a^2=(τ (star a*a)).re := by
  rw [norm,InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl
@[simp] lemma norm_zero : norm τ 0=0 := by simp [norm]
lemma norm_add (a b : A) : norm τ (a+b)≤norm τ a+norm τ b := by
  simpa only [norm,map_add] using norm_add_le (τ.toPreGNS a) (τ.toPreGNS b)
lemma norm_sub (a b : A) : norm τ (a-b)≤norm τ a+norm τ b := by
  simpa only [norm,map_sub] using norm_sub_le (τ.toPreGNS a) (τ.toPreGNS b)
lemma norm_smul (c : ℂ) (a : A) : norm τ (c • a)=‖c‖*norm τ a := by
  simp only [norm,map_smul,_root_.norm_smul]
lemma norm_real_smul (c : ℝ) (a : A) : norm τ (c • a)=|c| *norm τ a := by
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),norm_smul]
  congr 1
  exact RCLike.norm_ofReal _
lemma norm_mul_left (a b : A) : norm τ (a*b)≤‖a‖*norm τ b := by
  change ‖τ.leftMulMapPreGNS a (τ.toPreGNS b)‖≤‖a‖*‖τ.toPreGNS b‖
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (_root_.norm_nonneg _) _) (_root_.norm_nonneg _))
variable (hτ : ∀ a b : A,τ (a*b)=τ (b*a))
include hτ in
lemma norm_star (a : A) : norm τ (star a)=norm τ a := by
  apply (sq_eq_sq₀ (norm_nonneg τ _) (norm_nonneg τ _)).mp
  rw [norm_sq,norm_sq,star_star,hτ]
include hτ in
lemma norm_mul_right (a b : A) : norm τ (a*b)≤norm τ a*‖b‖ := by
  calc
    _=norm τ (star b*star a) := by rw [←star_mul,norm_star τ hτ]
    _≤‖star b‖*norm τ (star a) := norm_mul_left τ _ _
    _=_ := by rw [_root_.norm_star,norm_star τ hτ,mul_comm]
include hτ in
lemma norm_trace_mul (a b : A) : ‖τ (a*b)‖≤norm τ a*norm τ b := by
  have h := norm_inner_le_norm (𝕜:=ℂ) (τ.toPreGNS (star a)) (τ.toPreGNS b)
  change ‖τ (star (star a)*b)‖≤norm τ (star a)*norm τ b at h
  simpa only [star_star,norm_star τ hτ] using h
lemma norm_projection_sq {p : A} (hp : IsStarProjection p) : norm τ p^2=(τ p).re := by
  rw [norm_sq,hp.isSelfAdjoint.star_eq,hp.isIdempotentElem.eq]
lemma norm_mono_square {a b : A} (hab : star a*a ≤ star b*b) : norm τ a≤norm τ b := by
  apply (sq_le_sq₀ (norm_nonneg τ _) (norm_nonneg τ _)).mp
  rw [norm_sq,norm_sq]
  exact (τ.monotone hab).1
lemma norm_le_opnorm (hone : τ 1=1) (a : A) : norm τ a≤‖a‖ := by
  have h1 : norm τ (1:A)=1 := by
    have h := norm_sq τ (1:A)
    simp only [star_one,mul_one,hone,Complex.one_re] at h
    nlinarith [norm_nonneg τ (1:A)]
  simpa only [mul_one,h1] using norm_mul_left τ a 1
include hτ in
lemma trace_two_corner_letters {q a b c w z : A} (_hq : IsStarProjection q)
    (hw : w*q=w) (hz : q*z=z)
    (ha : ‖a‖≤1) (hc : ‖c‖≤1) (hwn : ‖w‖≤1) (hzn : ‖z‖≤1) :
    ‖τ (a*w*b*z*c)‖≤norm τ (q*b*q)*norm τ q := by
  have he : τ (a*w*b*z*c)=τ ((q*b*q)*(z*c*a*w)) := by
    calc
      _=τ ((a*w)*(b*(z*c))) := by simp only [mul_assoc]
      _=τ ((b*(z*c))*(a*w)) := hτ _ _
      _=τ (b*(z*c*a*w)) := by simp only [mul_assoc]
      _=τ (q*(b*(z*c*a*w))) := by
        rw [hτ q]
        congr 1
        rw [mul_assoc b, mul_assoc (z*c*a) w q,hw]
      _=_ := by
        congr 1
        have hqR : q*(z*c*a*w)=z*c*a*w := by
          rw [←mul_assoc,←mul_assoc,←mul_assoc,hz]
        rw [mul_assoc (q*b) q,hqR,mul_assoc q b]
  have hnorm : norm τ (z*c*a*w)≤norm τ q := by
    have hzq : z=q*z := hz.symm
    calc
      _≤norm τ (z*c*a)*‖w‖ := norm_mul_right τ hτ _ _
      _≤norm τ (z*c*a) := mul_le_of_le_one_right (norm_nonneg τ _) hwn
      _≤norm τ (z*c)*‖a‖ := norm_mul_right τ hτ _ _
      _≤norm τ (z*c) := mul_le_of_le_one_right (norm_nonneg τ _) ha
      _≤norm τ z*‖c‖ := norm_mul_right τ hτ _ _
      _≤norm τ z := mul_le_of_le_one_right (norm_nonneg τ _) hc
      _=norm τ (q*z) := congrArg (norm τ) hzq
      _≤norm τ q*‖z‖ := norm_mul_right τ hτ _ _
      _≤norm τ q := mul_le_of_le_one_right (norm_nonneg τ _) hzn
  rw [he]
  exact (norm_trace_mul τ hτ _ _).trans
    (mul_le_mul_of_nonneg_left hnorm (norm_nonneg τ _))
end Kadison.TracialL2
end
end
end
end OAI
-- PartialUnitaryOrder
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.FinitePatching.PartialUnitary
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
omit [PartialOrder A] [StarOrderedRing A] in
lemma ext {v w : PartialUnitary A} (h : v.val=w.val) : v=w := by
  have hp : v.support=w.support := by rw [←v.star_mul,←w.star_mul,h]
  cases v
  cases w
  cases h
  cases hp
  rfl
instance : PartialOrder (PartialUnitary A) where
  le v w := v.support ≤ w.support ∧ w.val*v.support=v.val
  le_refl v := ⟨le_rfl,v.mul_support⟩
  le_trans v w u hvw hwu := by
    refine ⟨hvw.1.trans hwu.1,?_⟩
    have h := (v.projection.le_iff_mul_eq_right w.projection).mp hvw.1
    calc
      _=u.val*(w.support*v.support) := by rw [h]
      _=v.val := by rw [←mul_assoc,hwu.2,hvw.2]
  le_antisymm v w hvw hwv := by
    apply ext
    have h := le_antisymm hvw.1 hwv.1
    calc
      v.val=w.val*v.support := hvw.2.symm
      _=w.val := by rw [h,w.mul_support]
lemma le_def (v w : PartialUnitary A) : v ≤ w ↔
    v.support ≤ w.support ∧ w.val*v.support=v.val := Iff.rfl
lemma star_mul_of_le {v w : PartialUnitary A} (h : v ≤ w) :
    star v.val*w.val=v.support := by
  calc
    _=star (w.val*v.support)*w.val := by rw [h.2]
    _=v.support*w.support := by
      rw [StarMul.star_mul,v.projection.isSelfAdjoint.star_eq,mul_assoc,w.star_mul]
    _=v.support := (v.projection.le_iff_mul_eq_left w.projection).mp h.1
lemma mul_star_of_le {v w : PartialUnitary A} (h : v ≤ w) :
    w.val*star v.val=v.support := by
  calc
    _=w.val*(v.support*star v.val) := by rw [v.support_mul_star]
    _=v.support := by rw [←mul_assoc,h.2,v.mul_star]
lemma support_mul_of_le {v w : PartialUnitary A} (h : v ≤ w) :
    v.support*w.val=v.val := by
  rw [←v.mul_star,mul_assoc,star_mul_of_le h,v.mul_support]
lemma star_sub_mul_sub {v w : PartialUnitary A} (h : v ≤ w) :
    star (w.val-v.val)*(w.val-v.val)=w.support-v.support := by
  have h' : star w.val*v.val=v.support := by
    simpa only [StarMul.star_mul,star_star,v.projection.isSelfAdjoint.star_eq] using
      congrArg star (star_mul_of_le h)
  rw [star_sub,sub_mul,mul_sub,mul_sub,w.star_mul,v.star_mul,star_mul_of_le h,h']
  noncomm_ring
lemma norm_sub_sq (τ : A →ₚ[ℂ] ℂ) {v w : PartialUnitary A} (h : v ≤ w) :
    TracialL2.norm τ (w.val-v.val)^2=(τ w.support).re-(τ v.support).re := by
  rw [TracialL2.norm_sq,star_sub_mul_sub h,map_sub,Complex.sub_re]
lemma le_add (v w : PartialUnitary A) (h : v.support*w.support=0) : v ≤ v.add w h := by
  refine ⟨le_add_of_nonneg_right w.projection.nonneg,?_⟩
  change (v.val+w.val)*v.support=v.val
  have hz := power_mul_power_zero (orthogonal_support_symm h) 1 0
  simp [power] at hz
  rw [add_mul,v.mul_support,hz,add_zero]
lemma zero_le (v : PartialUnitary A) : PartialUnitary.zero ≤ v := by
  exact ⟨v.projection.nonneg,by simp [PartialUnitary.zero]⟩
end Kadison.FinitePatching.PartialUnitary
end
end
end
end OAI
-- PartialUnitaryCompletion
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.FinitePatching.PartialUnitary
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
def ofUnitary (u : unitary A) : PartialUnitary A where
  val := u
  support := 1
  projection := IsStarProjection.one A
  star_mul := u.property.1
  mul_star := u.property.2
  mul_support := mul_one _
  support_mul := one_mul _
def complement (v : PartialUnitary A) : PartialUnitary A where
  val := 1-v.support
  support := 1-v.support
  projection := v.projection.one_sub
  star_mul := by rw [v.projection.one_sub.isSelfAdjoint.star_eq]; exact v.projection.one_sub.isIdempotentElem.eq
  mul_star := by rw [v.projection.one_sub.isSelfAdjoint.star_eq]; exact v.projection.one_sub.isIdempotentElem.eq
  mul_support := v.projection.one_sub.isIdempotentElem.eq
  support_mul := v.projection.one_sub.isIdempotentElem.eq
omit [PartialOrder A] [StarOrderedRing A] in
lemma support_complement_zero (v : PartialUnitary A) : v.support*v.complement.support=0 := by
  change v.support*(1-v.support)=0
  rw [mul_sub,mul_one,v.projection.isIdempotentElem.eq,sub_self]
def completed (v : PartialUnitary A) : PartialUnitary A := v.add v.complement v.support_complement_zero
omit [PartialOrder A] [StarOrderedRing A] in
@[simp] lemma completed_val (v : PartialUnitary A) : v.completed.val=v.val+(1-v.support) := rfl
omit [PartialOrder A] [StarOrderedRing A] in
@[simp] lemma completed_support (v : PartialUnitary A) : v.completed.support=1 := by
  change v.support+(1-v.support)=1
  abel
lemma le_completed (v : PartialUnitary A) : v ≤ v.completed := v.le_add _ _
def completion (v : PartialUnitary A) : unitary A :=
  ⟨v.completed.val,by constructor <;> simp only [v.completed.star_mul,v.completed.mul_star,completed_support]⟩
omit [PartialOrder A] [StarOrderedRing A] in
@[simp] lemma completion_val (v : PartialUnitary A) : (v.completion:A)=v.val+(1-v.support) := rfl
omit [PartialOrder A] [StarOrderedRing A] in
lemma ofUnitary_completion (v : PartialUnitary A) : ofUnitary v.completion=v.completed := by
  apply ext
  rfl
lemma completion_norm_sub (τ : A →ₚ[ℂ] ℂ) (hone : τ 1=1) (v : PartialUnitary A) :
    TracialL2.norm τ (v.completed.val-v.val)=Real.sqrt (1-(τ v.support).re) := by
  have hh := norm_sub_sq τ v.le_completed
  rw [completed_support,hone,Complex.one_re] at hh
  rw [←hh,Real.sqrt_sq (TracialL2.norm_nonneg τ _)]
lemma completed_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M R : VonNeumannAlgebra H) (v : PartialUnitary M) (hv : (v.val : H →L[ℂ] H)∈R) :
    (v.completed.val : H →L[ℂ] H)∈R := by
  have hs : (v.support : H →L[ℂ] H)∈R := by
    rw [←v.star_mul]
    exact R.mul_mem (R.star_mem' hv) hv
  exact R.add_mem hv (R.sub_mem R.one_mem hs)
end Kadison.FinitePatching.PartialUnitary
end
end
end
end OAI
-- FiniteWordTelescoping
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators
namespace Kadison.FinitePatching
variable {A I : Type*} [NormedRing A]
def wordProduct (a : I → A) (l : List I) : A := (l.map a).prod
@[simp] lemma wordProduct_nil (a : I → A) : wordProduct a []=1 := rfl
@[simp] lemma wordProduct_cons (a : I → A) (i : I) (l : List I) :
    wordProduct a (i::l)=a i*wordProduct a l := rfl
lemma wordProduct_append (a : I → A) (l r : List I) :
    wordProduct a (l++r)=wordProduct a l*wordProduct a r := by
  simp [wordProduct,List.map_append,List.prod_append]
lemma wordProduct_norm [NormOneClass A] (a : I → A) (l : List I)
    (ha : ∀ i∈l,‖a i‖ ≤ 1) : ‖wordProduct a l‖ ≤ 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [wordProduct_cons]
    exact (norm_mul_le _ _).trans
      ((mul_le_mul (ha i (by simp)) (ih (fun j hj => ha j (by simp [hj])))
        (norm_nonneg _) (by norm_num)).trans_eq (one_mul (1:ℝ)))
variable [NormedAlgebra ℂ A]
lemma trace_word_difference_bound (τ : A →ₗ[ℂ] ℂ) (old new : I → A)
    (l : List I) (a : A) {B : ℝ} (_hB : 0 ≤ B)
    (h : ∀ s i t, l=s++i::t →
      ‖τ (a*wordProduct old s*new i*wordProduct (fun j => old j+new j) t)‖ ≤ B) :
    ‖τ (a*wordProduct (fun j => old j+new j) l)-τ (a*wordProduct old l)‖ ≤
      (l.length:ℝ)*B := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih =>
    have hi := h [] i l rfl
    simp only [wordProduct_nil,mul_one] at hi
    have ht := ih (a*old i) (by
      intro s j t he
      have hh := h (i::s) j t (by simp only [List.cons_append,he])
      simpa only [wordProduct_cons,mul_assoc] using hh)
    have he : τ (a*wordProduct (fun j => old j+new j) (i::l))-
        τ (a*wordProduct old (i::l))=
        τ (a*new i*wordProduct (fun j => old j+new j) l)+
        (τ ((a*old i)*wordProduct (fun j => old j+new j) l)-
          τ ((a*old i)*wordProduct old l)) := by
      simp only [wordProduct_cons,←mul_assoc,add_mul,mul_add,map_add]
      ring
    rw [he]
    calc
      _ ≤ ‖τ (a*new i*wordProduct (fun j => old j+new j) l)‖+
          ‖τ ((a*old i)*wordProduct (fun j => old j+new j) l)-
            τ ((a*old i)*wordProduct old l)‖ := norm_add_le _ _
      _ ≤ B+(l.length:ℝ)*B := add_le_add hi ht
      _=_ := by simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; ring
lemma trace_word_second_order_bound (τ : A →ₗ[ℂ] ℂ) (old new : I → A)
    (l : List I) {S D : ℝ} (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hsingle : ∀ s i t, l=s++i::t →
      ‖τ (wordProduct old s*new i*wordProduct old t)‖ ≤ S)
    (hdouble : ∀ s i t j r, l=s++i::(t++j::r) →
      ‖τ (wordProduct old s*new i*wordProduct old t*new j*
        wordProduct (fun k => old k+new k) r)‖ ≤ D) :
    ‖τ (wordProduct (fun i => old i+new i) l)-τ (wordProduct old l)‖ ≤
      (l.length:ℝ)*S+(l.length:ℝ)^2*D := by
  have hh : ∀ s i t, l=s++i::t →
      ‖τ (wordProduct old s*new i*wordProduct (fun j => old j+new j) t)‖ ≤
        S+(l.length:ℝ)*D := by
    intro s i t he
    have ht := trace_word_difference_bound τ old new t (wordProduct old s*new i) hD (by
      intro u j r ht
      exact hdouble s i u j r (by rw [he,ht]))
    have hlen : (t.length:ℝ) ≤ (l.length:ℝ) := by
      apply Nat.cast_le.mpr
      rw [he,List.length_append,List.length_cons]
      omega
    calc
      _ ≤ ‖τ (wordProduct old s*new i*wordProduct old t)‖+
          ‖τ (wordProduct old s*new i*wordProduct (fun j => old j+new j) t)-
            τ (wordProduct old s*new i*wordProduct old t)‖ := by
        simpa only [norm_sub_rev] using norm_le_insert
          (τ (wordProduct old s*new i*wordProduct old t))
          (τ (wordProduct old s*new i*wordProduct (fun j => old j+new j) t))
      _ ≤ S+(t.length:ℝ)*D := add_le_add (hsingle s i t he) ht
      _ ≤ S+(l.length:ℝ)*D := add_le_add le_rfl (mul_le_mul_of_nonneg_right hlen hD)
  have h := trace_word_difference_bound τ old new l 1
    (show 0 ≤ S+(l.length:ℝ)*D by positivity) (by
      intro s i t he
      simpa only [one_mul] using hh s i t he)
  simpa only [one_mul,mul_add,←mul_assoc,←pow_two] using h
end Kadison.FinitePatching
end
end
end
end OAI
-- PartialUnitaryWords
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder BigOperators
namespace Kadison.FinitePatching
namespace Words
variable {A J K : Type*} [CStarAlgebra A]
abbrev Slot (K : Type*) := Option (Option K)
abbrev Letter (J K : Type*) := J × Slot K
def NonzeroSlot (s : Slot K) : Prop := ∃ k,s=some (some k)
def Valid (l : List (Letter J K)) : Prop :=
  ∀ s i t,l=s++i::t → t≠[] → NonzeroSlot i.2
lemma valid_of_internal (s : List (Letter J K)) (i : Letter J K)
    (hs : ∀ j∈s,NonzeroSlot j.2) : Valid (s++[i]) := by
  revert hs
  induction s with
  | nil =>
    intro hs a b c he hc
    have hlen := congrArg List.length he
    simp only [List.nil_append,List.length_cons,List.length_nil,List.length_append] at hlen
    have hcl : 0<c.length := List.length_pos_iff.mpr hc
    omega
  | cons j s ih =>
    intro hs a b c he hc
    cases a with
    | nil =>
      have hh := List.cons.inj he
      have hb : j=b := hh.1
      subst b
      exact hs j (by simp)
    | cons a t =>
      have hh := List.cons.inj he
      exact ih (fun z hz => hs z (by simp [hz])) t b c hh.2 hc
lemma internal_prefix {l s t : List (Letter J K)} {i : Letter J K}
    (hv : Valid l) (he : l=s++i::t) : ∀ j∈s,NonzeroSlot j.2 := by
  intro j hj
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hj
  apply hv a j (b++i::t)
  · simpa only [List.append_assoc,List.cons_append] using he
  · simp
lemma internal_middle {l s t r : List (Letter J K)} {i j : Letter J K}
    (hv : Valid l) (he : l=s++i::(t++j::r)) : ∀ b∈t,NonzeroSlot b.2 := by
  intro b hb
  have hp := internal_prefix hv (show l=(s++[i]++t)++j::r by
    simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using he)
  exact hp b (by simp [hb])
lemma tail_nil_of_not_nonzero {l s t : List (Letter J K)} {i : Letter J K}
    (hv : Valid l) (he : l=s++i::t) (hi : ¬NonzeroSlot i.2) : t=[] := by
  by_contra ht
  exact hi (hv s i t he ht)
variable (x : J → A) (k : K → ℤ)
def slotPower (v : PartialUnitary A) : Slot K → A
  | none => 1
  | some none => v.support
  | some (some i) => v.power (k i)
def slotIncrement (w : PartialUnitary A) : Slot K → A
  | none => 0
  | some none => w.support
  | some (some i) => w.power (k i)
def letter (v : PartialUnitary A) (i : Letter J K) : A := x i.1*slotPower k v i.2
def newLetter (w : PartialUnitary A) (i : Letter J K) : A := x i.1*slotIncrement k w i.2
def word (v : PartialUnitary A) (l : List (Letter J K)) : A := wordProduct (letter x k v) l
@[simp] lemma word_nil (v : PartialUnitary A) : word x k v []=1 := rfl
@[simp] lemma word_cons (v : PartialUnitary A) (i : Letter J K) (l : List (Letter J K)) :
    word x k v (i::l)=letter x k v i*word x k v l := rfl
lemma word_append (v : PartialUnitary A) (s t : List (Letter J K)) :
    word x k v (s++t)=word x k v s*word x k v t := wordProduct_append _ _ _
@[simp] lemma word_open_last (v : PartialUnitary A) (s : List (Letter J K)) (j : J) :
    word x k v (s++[(j,none)])=word x k v s*x j := by
  simp [word_append,letter,slotPower]
@[simp] lemma word_support_last (v : PartialUnitary A) (s : List (Letter J K)) (j : J) :
    word x k v (s++[(j,some none)])=word x k v s*x j*v.support := by
  simp [word_append,letter,slotPower,mul_assoc]
lemma slotPower_norm (v : PartialUnitary A) (s : Slot K) : ‖slotPower k v s‖ ≤ 1 := by
  cases s with
  | none => exact (IsStarProjection.one A).norm_le _
  | some s =>
    cases s with
    | none => exact v.projection.norm_le _
    | some i => exact v.power_norm _
lemma letter_norm (hx : ∀ j,‖x j‖ ≤ 1) (v : PartialUnitary A) (i : Letter J K) :
    ‖letter x k v i‖ ≤ 1 :=
  (_root_.norm_mul_le _ _).trans ((mul_le_mul (hx _) (slotPower_norm k v _)
    (_root_.norm_nonneg _) (by norm_num)).trans_eq (one_mul (1:ℝ)))
lemma word_norm (hx : ∀ j,‖x j‖ ≤ 1) (v : PartialUnitary A) (l : List (Letter J K)) :
    ‖word x k v l‖ ≤ 1 := by
  induction l with
  | nil => exact (IsStarProjection.one A).norm_le _
  | cons i l ih =>
    rw [word_cons]
    exact (_root_.norm_mul_le _ _).trans ((mul_le_mul (letter_norm x k hx v i) ih
      (_root_.norm_nonneg _) (by norm_num)).trans_eq (one_mul (1:ℝ)))
lemma slotPower_add (v w : PartialUnitary A) (h : v.support*w.support=0) (s : Slot K) :
    slotPower k (v.add w h) s=slotPower k v s+slotIncrement k w s := by
  cases s with
  | none => simp [slotPower,slotIncrement]
  | some s =>
    cases s with
    | none => rfl
    | some i => exact v.add_power w h _
lemma letter_add (v w : PartialUnitary A) (h : v.support*w.support=0) (i : Letter J K) :
    letter x k (v.add w h) i=letter x k v i+newLetter x k w i := by
  simp only [letter,newLetter,slotPower_add,mul_add]
lemma word_add (v w : PartialUnitary A) (h : v.support*w.support=0) (l : List (Letter J K)) :
    word x k (v.add w h) l=wordProduct (fun i => letter x k v i+newLetter x k w i) l := by
  unfold word
  congr 1
  funext i
  exact letter_add x k v w h i
end Words
end Kadison.FinitePatching
end
end
end
end OAI
-- PartialUnitaryHom
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.FinitePatching
variable {A B J K : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
namespace PartialUnitary
def map (φ : A →⋆ₐ[ℂ] B) (v : PartialUnitary A) : PartialUnitary B where
  val := φ v.val
  support := φ v.support
  projection := v.projection.map φ
  star_mul := by rw [←map_star,←map_mul,v.star_mul]
  mul_star := by rw [←map_star,←map_mul,v.mul_star]
  mul_support := by rw [←map_mul,v.mul_support]
  support_mul := by rw [←map_mul,v.support_mul]
omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
lemma map_power (φ : A →⋆ₐ[ℂ] B) (v : PartialUnitary A) (k : ℤ) :
    φ (v.power k)=(v.map φ).power k := by
  cases k with
  | ofNat n => cases n <;> simp [power,map]
  | negSucc n => simp [power,map,map_star]
omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
lemma map_ofUnitary (φ : A →⋆ₐ[ℂ] B) (u : unitary A) :
    (ofUnitary u).map φ=ofUnitary ⟨φ u,Unitary.map_mem φ u.property⟩ := by
  apply ext
  rfl
omit [PartialOrder A] [StarOrderedRing A] in
lemma ofUnitary_power_one (u : unitary A) : (ofUnitary u).power 1=(u:A) := by
  simp [power,ofUnitary]
omit [PartialOrder A] [StarOrderedRing A] in
lemma ofUnitary_power_neg_one (u : unitary A) : (ofUnitary u).power (-1)=star (u:A) := by
  change star (u:A)^1=star (u:A)
  simp
end PartialUnitary
namespace Words
omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
lemma map_slotPower (φ : A →⋆ₐ[ℂ] B) (k : K → ℤ) (v : PartialUnitary A) (s : Slot K) :
    φ (slotPower k v s)=slotPower k (v.map φ) s := by
  cases s with
  | none => exact map_one φ
  | some s =>
    cases s with
    | none => rfl
    | some i => exact v.map_power φ (k i)
omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
lemma map_letter (φ : A →⋆ₐ[ℂ] B) (x : J → A) (k : K → ℤ) (v : PartialUnitary A) (i : Letter J K) :
    φ (letter x k v i)=letter (φ ∘ x) k (v.map φ) i := by
  simp only [letter,map_mul,map_slotPower,Function.comp_apply]
omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
lemma map_word (φ : A →⋆ₐ[ℂ] B) (x : J → A) (k : K → ℤ) (v : PartialUnitary A) (l : List (Letter J K)) :
    φ (word x k v l)=word (φ ∘ x) k (v.map φ) l := by
  induction l with
  | nil => exact map_one φ
  | cons i l ih => simp only [word_cons,map_mul,map_letter,ih]
end Words
end Kadison.FinitePatching
namespace Kadison.FinitePatching
variable {A B J K : Type*} [CStarAlgebra A] [CStarAlgebra B]
namespace PartialUnitary
lemma map_power_algebra (φ : A →⋆ₐ[ℂ] B) (v : PartialUnitary A) (k : ℤ) :
    φ (v.power k)=(v.map φ).power k := by
  cases k with
  | ofNat n => cases n <;> simp [power,map]
  | negSucc n => simp [power,map,map_star]
lemma map_ofUnitary_algebra (φ : A →⋆ₐ[ℂ] B) (u : unitary A) :
    (ofUnitary u).map φ=ofUnitary ⟨φ u,Unitary.map_mem φ u.property⟩ := by
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  apply ext
  rfl
end PartialUnitary
namespace Words
lemma map_word_algebra (φ : A →⋆ₐ[ℂ] B) (x : J → A) (k : K → ℤ) (v : PartialUnitary A)
    (l : List (Letter J K)) : φ (word x k v l)=word (φ ∘ x) k (v.map φ) l := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  exact map_word φ x k v l
end Words
end Kadison.FinitePatching
end
end
end
end OAI
-- CornerCenteredEstimates
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.FinitePatching
open TracialL2
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A,τ (a*b)=τ (b*a))
def cornerScalar (p b : A) : ℂ := τ (p*b)/τ p
def cornerCenter (p b : A) : A := p*b*p-cornerScalar τ p b • p
lemma projection_trace_real {p : A} (hp : IsStarProjection p) : τ p=((τ p).re:ℂ) := by
  apply Complex.ext
  · rfl
  have h := (τ.map_nonneg hp.nonneg).2
  simpa only [Complex.zero_im,Complex.ofReal_im] using h.symm
lemma projection_trace_norm {p : A} (hp : IsStarProjection p) : ‖τ p‖=(τ p).re := by
  calc
    _=‖((τ p).re:ℂ)‖ := congrArg (fun z : ℂ => ‖z‖) (projection_trace_real τ hp)
    _=(τ p).re := by
      rw [Complex.norm_real,Real.norm_of_nonneg (τ.map_nonneg hp.nonneg).1]
omit [StarOrderedRing A] in
lemma cornerCenter_left {p : A} (hp : IsStarProjection p) (b : A) :
    p*cornerCenter τ p b=cornerCenter τ p b := by
  simp only [cornerCenter,mul_sub,mul_smul_comm,←mul_assoc,hp.isIdempotentElem.eq]
omit [StarOrderedRing A] in
lemma cornerCenter_right {p : A} (hp : IsStarProjection p) (b : A) :
    cornerCenter τ p b*p=cornerCenter τ p b := by
  simp only [cornerCenter,sub_mul,smul_mul_assoc,mul_assoc,hp.isIdempotentElem.eq]
include hτ in
omit [StarOrderedRing A] in
lemma cornerCenter_trace {p : A} (hp : IsStarProjection p) (ht : 0<(τ p).re) (b : A) :
    τ (cornerCenter τ p b)=0 := by
  have ht0 : τ p≠0 := fun h => by rw [h,Complex.zero_re] at ht; exact lt_irrefl _ ht
  have he : τ (p*b*p)=τ (p*b) := by rw [hτ (p*b),←mul_assoc,hp.isIdempotentElem.eq]
  simp only [cornerCenter,map_sub,map_smul,smul_eq_mul,cornerScalar,he]
  rw [div_mul_cancel₀ _ ht0,sub_self]
lemma compress_center {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hqp : q ≤ p) (b : A) :
    q*b*q=q*cornerCenter τ p b*q+cornerScalar τ p b • q := by
  have h1 := (hq.le_iff_mul_eq_left hp).mp hqp
  have h2 := (hq.le_iff_mul_eq_right hp).mp hqp
  simp only [cornerCenter,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc]
  have h3 : q*(p*b*p)*q=q*b*q := by
    calc
      _=(q*p)*b*(p*q) := by noncomm_ring
      _=_ := by rw [h1,h2]
  rw [h3,h1,hq.isIdempotentElem.eq,sub_add_cancel]
lemma compressed_bound {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hqp : q ≤ p) (b : A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : norm τ (q*cornerCenter τ p b*q)^2 ≤ δ^2*(τ q).re) :
    norm τ (q*b*q)*norm τ q ≤ (δ+‖cornerScalar τ p b‖)*(τ q).re := by
  have hsmall' : norm τ (q*cornerCenter τ p b*q) ≤ δ*norm τ q := by
    apply (sq_le_sq₀ (norm_nonneg τ _) (mul_nonneg hδ (norm_nonneg τ _))).mp
    rw [mul_pow,norm_projection_sq τ hq]
    exact hsmall
  have hh : norm τ (q*b*q) ≤ (δ+‖cornerScalar τ p b‖)*norm τ q := by
    rw [compress_center τ hp hq hqp b]
    calc
      _ ≤ norm τ (q*cornerCenter τ p b*q)+norm τ (cornerScalar τ p b • q) :=
        norm_add τ _ _
      _ ≤ δ*norm τ q+‖cornerScalar τ p b‖*norm τ q := by
        rw [TracialL2.norm_smul]
        exact add_le_add hsmall' le_rfl
      _=_ := by ring
  calc
    _ ≤ ((δ+‖cornerScalar τ p b‖)*norm τ q)*norm τ q :=
      mul_le_mul_of_nonneg_right hh (norm_nonneg τ _)
    _ = (δ+‖cornerScalar τ p b‖)*(norm τ q)^2 := by ring
    _ = _ := by rw [norm_projection_sq τ hq]
include hτ in
lemma trace_centered_compression_bound {p q b a c w z : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hqp : q ≤ p)
    (hw : w*q=w) (hz : q*z=z)
    (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hwn : ‖w‖ ≤ 1) (hzn : ‖z‖ ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : norm τ (q*cornerCenter τ p b*q)^2 ≤ δ^2*(τ q).re) :
    ‖τ (a*w*b*z*c)‖ ≤ (δ+‖cornerScalar τ p b‖)*(τ q).re :=
  (trace_two_corner_letters τ hτ hq hw hz ha hc hwn hzn).trans
    (compressed_bound τ hp hq hqp b hδ hsmall)
include hτ in
lemma trace_single_support_bound {p q : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hqp : q ≤ p) (b : A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : norm τ (q*cornerCenter τ p b*q)^2 ≤ δ^2*(τ q).re) :
    ‖τ (q*b)‖ ≤ (δ+‖cornerScalar τ p b‖)*(τ q).re := by
  have he : τ (q*b)=τ ((q*b*q)*q) := by
    rw [mul_assoc (q*b),hq.isIdempotentElem.eq,hτ (q*b),←mul_assoc,hq.isIdempotentElem.eq]
  rw [he]
  exact (norm_trace_mul τ hτ _ _).trans (compressed_bound τ hp hq hqp b hδ hsmall)
lemma cornerScalar_complement_bound {f : A} (hf : IsStarProjection f) (b : A)
    {t B : ℝ} (ht : 0<t) (htr : t ≤ (τ (1-f)).re)
    (hb : ‖τ b‖ ≤ B) (hfb : ‖τ (f*b)‖ ≤ B) :
    ‖cornerScalar τ (1-f) b‖ ≤ 2*B/t := by
  have hnum : ‖τ ((1-f)*b)‖ ≤ 2*B := by
    rw [sub_mul,one_mul,map_sub]
    exact (norm_sub_le _ _).trans (by linarith)
  have hden : 0<(τ (1-f)).re := ht.trans_le htr
  rw [cornerScalar,norm_div,projection_trace_norm τ hf.one_sub]
  exact (div_le_div_of_nonneg_right hnum hden.le).trans
    (div_le_div_of_nonneg_left (by linarith [_root_.norm_nonneg (τ b)]) ht htr)
end Kadison.FinitePatching
end
end
end
end OAI
-- PartialWordPerturbation
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.FinitePatching
namespace Words
variable {A J K : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A,τ (a*b)=τ (b*a))
variable (x : J → A) (k : K → ℤ)
def MomentBound (v : PartialUnitary A) (N : ℕ) (B : ℝ) : Prop :=
  (∀ i,‖τ (v.power (k i))‖ ≤ B) ∧
    ∀ l : List (Letter J K), l≠[] → l.length ≤ N → Valid l → ‖τ (word x k v l)‖ ≤ B
include hτ in
lemma open_scalar_bound {v : PartialUnitary A} {N : ℕ} {B η : ℝ}
    (hbound : MomentBound τ x k v N B) (hη : 0<η) (hrest : η ≤ (τ (1-v.support)).re)
    (s : List (Letter J K)) (j : J) (hlen : s.length+1 ≤ N)
    (hs : ∀ i∈s,NonzeroSlot i.2) :
    ‖cornerScalar τ (1-v.support) (word x k v s*x j)‖ ≤ 2*B/η := by
  apply cornerScalar_complement_bound τ v.projection _ hη hrest
  · have hh := hbound.2 (s++[(j,none)]) (by simp)
      (by simpa only [List.length_append,List.length_singleton] using hlen)
      (valid_of_internal s _ hs)
    simpa only [word_open_last] using hh
  · have hh := hbound.2 (s++[(j,some none)]) (by simp)
      (by simpa only [List.length_append,List.length_singleton] using hlen)
      (valid_of_internal s _ hs)
    rw [word_support_last,hτ] at hh
    exact hh
omit [PartialOrder A] [StarOrderedRing A] in
lemma slotIncrement_left (w : PartialUnitary A) (s : Slot K) :
    w.support*slotIncrement k w s=slotIncrement k w s := by
  cases s with
  | none => simp [slotIncrement]
  | some s =>
    cases s with
    | none => exact w.projection.isIdempotentElem.eq
    | some i => exact w.support_power _
omit [PartialOrder A] [StarOrderedRing A] in
lemma slotIncrement_right (w : PartialUnitary A) (s : Slot K) :
    slotIncrement k w s*w.support=slotIncrement k w s := by
  cases s with
  | none => simp [slotIncrement]
  | some s =>
    cases s with
    | none => exact w.projection.isIdempotentElem.eq
    | some i => exact w.power_support _
omit [PartialOrder A] [StarOrderedRing A] in
lemma slotIncrement_norm (w : PartialUnitary A) (s : Slot K) :
    ‖slotIncrement k w s‖ ≤ 1 := by
  cases s with
  | none => simp [slotIncrement]
  | some s =>
    cases s with
    | none => exact w.projection.norm_le _
    | some i => exact w.power_norm _
include hτ in
theorem word_perturbation_bound (hx : ∀ j,‖x j‖ ≤ 1)
    (v w : PartialUnitary A) (horth : v.support*w.support=0)
    (hqp : w.support ≤ 1-v.support) {N : ℕ} {B δ η : ℝ}
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hη : 0<η) (hrest : η ≤ (τ (1-v.support)).re)
    (hbound : MomentBound τ x k v N B)
    (hsmall : ∀ (s : List (Letter J K)) (j : J), s.length ≤ N →
      TracialL2.norm τ (w.support*cornerCenter τ (1-v.support) (word x k v s*x j)*w.support)^2 ≤
        δ^2*(τ w.support).re)
    (hphase : ∀ (s t : List (Letter J K)) (j : J) (i : K),
      s.length ≤ N → t.length ≤ N →
      ‖τ (w.power (k i)*(word x k v t*word x k v s*x j))‖ ≤ δ*(τ w.support).re)
    (l : List (Letter J K)) (hlen : l.length ≤ N) (hv : Valid l) :
    ‖τ (word x k (v.add w horth) l)-τ (word x k v l)‖ ≤
      ((l.length:ℝ)+(l.length:ℝ)^2)*(δ+2*B/η)*(τ w.support).re := by
  have hqt : 0 ≤ (τ w.support).re := (τ.map_nonneg w.projection.nonneg).1
  have hc : 0 ≤ δ+2*B/η := by positivity
  have hS : 0 ≤ (δ+2*B/η)*(τ w.support).re := mul_nonneg hc hqt
  have hlen1 : ∀ s i t,l=s++i::t → s.length+1 ≤ N ∧ t.length ≤ N := by
    intro s i t he
    have hh : s.length+1+t.length ≤ N := by
      simpa only [he,List.length_append,List.length_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hlen
    omega
  have hsingle : ∀ s i t,l=s++i::t →
      ‖τ (wordProduct (letter x k v) s*newLetter x k w i*wordProduct (letter x k v) t)‖ ≤
        (δ+2*B/η)*(τ w.support).re := by
    intro s i t he
    rcases i with ⟨j,i⟩
    cases i with
    | none => simp [newLetter,slotIncrement,hS]
    | some i =>
      cases i with
      | none =>
        have ht : t=[] := tail_nil_of_not_nonzero hv he (by simp [NonzeroSlot])
        subst t
        have hs := internal_prefix hv he
        have hsc := open_scalar_bound τ hτ x k hbound hη hrest s j (hlen1 s _ [] he).1 hs
        have hh := trace_single_support_bound τ hτ v.projection.one_sub w.projection hqp
          (word x k v s*x j) hδ (hsmall s j (by have hh := (hlen1 s _ [] he).1; omega))
        have hcq := mul_le_mul_of_nonneg_right (add_le_add (le_refl δ) hsc) hqt
        calc
          _=‖τ (w.support*(word x k v s*x j))‖ := by
            simp only [wordProduct_nil,mul_one,newLetter,slotIncrement,←mul_assoc]
            rw [hτ]
            simp only [word,mul_assoc]
          _ ≤ (δ+‖cornerScalar τ (1-v.support) (word x k v s*x j)‖)*(τ w.support).re := hh
          _ ≤ _ := hcq
      | some i =>
        have hp := hphase s t j i (by have hh := (hlen1 s _ t he).1; omega)
          (hlen1 s _ t he).2
        have heq : τ (wordProduct (letter x k v) s*newLetter x k w (j,some (some i))*
            wordProduct (letter x k v) t)=
            τ (w.power (k i)*(word x k v t*word x k v s*x j)) := by
          change τ (word x k v s*(x j*w.power (k i))*word x k v t)=_
          calc
            _=τ ((word x k v s*x j)*(w.power (k i)*word x k v t)) := by congr 1; noncomm_ring
            _=τ ((w.power (k i)*word x k v t)*(word x k v s*x j)) := hτ _ _
            _=_ := by congr 1; noncomm_ring
        rw [heq]
        exact hp.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hqt)
  have hdouble : ∀ s i t j r,l=s++i::(t++j::r) →
      ‖τ (wordProduct (letter x k v) s*newLetter x k w i*
        wordProduct (letter x k v) t*newLetter x k w j*
        wordProduct (fun b => letter x k v b+newLetter x k w b) r)‖ ≤
          (δ+2*B/η)*(τ w.support).re := by
    intro s i t j r he
    have htlen : t.length+1 ≤ N := by
      have hh := hlen
      rw [he,List.length_append,List.length_cons,List.length_append,List.length_cons] at hh
      omega
    have hts := internal_middle hv he
    have hsc := open_scalar_bound τ hτ x k hbound hη hrest t j.1 htlen hts
    have han : ‖word x k v s*x i.1‖ ≤ 1 :=
      (_root_.norm_mul_le _ _).trans ((mul_le_mul (word_norm x k hx v s) (hx _)
        (_root_.norm_nonneg _) (by norm_num)).trans_eq (one_mul (1:ℝ)))
    have hh := trace_centered_compression_bound τ hτ v.projection.one_sub w.projection hqp
      (slotIncrement_right k w i.2) (slotIncrement_left k w j.2)
      han (word_norm x k hx (v.add w horth) r)
      (slotIncrement_norm k w i.2) (slotIncrement_norm k w j.2)
      hδ (hsmall t j.1 (by omega))
    have heq : wordProduct (letter x k v) s*newLetter x k w i*
        wordProduct (letter x k v) t*newLetter x k w j*
        wordProduct (fun b => letter x k v b+newLetter x k w b) r=
        (word x k v s*x i.1)*slotIncrement k w i.2*(word x k v t*x j.1)*
          slotIncrement k w j.2*word x k (v.add w horth) r := by
      rw [word_add]
      simp only [newLetter,word,mul_assoc]
    rw [heq]
    exact hh.trans (mul_le_mul_of_nonneg_right (add_le_add (le_refl δ) hsc) hqt)
  rw [word_add]
  exact (trace_word_second_order_bound τ.toLinearMap (letter x k v) (newLetter x k w)
    l hS hS hsingle hdouble).trans_eq (by ring)
end Words
end Kadison.FinitePatching
end
end
end
end OAI
-- PartialWordReindex
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.FinitePatching.Words
variable {A J K J' K' : Type*} [CStarAlgebra A]
def mapLetter (f : J' → J) (g : K' → K) (i : Letter J' K') : Letter J K :=
  (f i.1,i.2.map (Option.map g))
lemma valid_cons_iff (i : Letter J K) (l : List (Letter J K)) :
    Valid (i::l) ↔ Valid l ∧ (l≠[] → NonzeroSlot i.2) := by
  constructor
  · intro h
    constructor
    · intro s j t he ht
      exact h (i::s) j t (by simpa only [List.cons_append] using congrArg (List.cons i) he) ht
    · intro hl
      exact h [] i l rfl hl
  · rintro ⟨hl,hi⟩ s j t he ht
    cases s with
    | nil =>
      have hh := List.cons.inj he
      obtain ⟨rfl,rfl⟩ := hh
      exact hi ht
    | cons a s =>
      have hh := List.cons.inj he
      exact hl s j t hh.2 ht
lemma valid_map (f : J' → J) (g : K' → K) {l : List (Letter J' K')} (h : Valid l) :
    Valid (l.map (mapLetter f g)) := by
  induction l with
  | nil =>
    intro s i t he ht
    have hh := congrArg List.length he
    simp only [List.map_nil,List.length_nil,List.length_append,List.length_cons] at hh
    omega
  | cons i l ih =>
    rw [List.map_cons,valid_cons_iff]
    have hh := (valid_cons_iff i l).mp h
    refine ⟨ih hh.1,?_⟩
    intro hn
    have hl : l≠[] := by intro he; subst l; exact hn rfl
    obtain ⟨k,hk⟩ := hh.2 hl
    refine ⟨g k,?_⟩
    simp [mapLetter,hk]
lemma slotPower_reindex (k : K → ℤ) (g : K' → K) (v : PartialUnitary A) (s : Slot K') :
    slotPower k v (s.map (Option.map g))=slotPower (k ∘ g) v s := by
  cases s with
  | none => rfl
  | some s => cases s <;> rfl
lemma letter_reindex (x : J → A) (k : K → ℤ) (f : J' → J) (g : K' → K)
    (v : PartialUnitary A) (i : Letter J' K') :
    letter x k v (mapLetter f g i)=letter (x ∘ f) (k ∘ g) v i := by
  exact congrArg (x (f i.1)*·) (slotPower_reindex k g v i.2)
lemma word_reindex (x : J → A) (k : K → ℤ) (f : J' → J) (g : K' → K)
    (v : PartialUnitary A) (l : List (Letter J' K')) :
    word x k v (l.map (mapLetter f g))=word (x ∘ f) (k ∘ g) v l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,word_cons,letter_reindex,ih]
variable [PartialOrder A]
lemma momentBound_reindex (τ : A →ₚ[ℂ] ℂ) (x : J → A) (k : K → ℤ)
    (f : J' → J) (g : K' → K) (v : PartialUnitary A) {N : ℕ} {B : ℝ}
    (h : MomentBound τ x k v N B) : MomentBound τ (x ∘ f) (k ∘ g) v N B := by
  refine ⟨fun i => h.1 (g i),?_⟩
  intro l hn hl hv
  rw [←word_reindex]
  exact h.2 _ (by intro he; apply hn; exact List.length_eq_zero_iff.mp (by simpa only [List.length_map,List.length_nil] using congrArg List.length he)) (by simpa only [List.length_map] using hl)
    (valid_map f g hv)
end Kadison.FinitePatching.Words
end
end
end
end OAI
-- ConjugatedWordAlgebra
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.FinitePatching.ConjugatedWords
open Words
variable {B J : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
def signPower (c : Bool) : ℤ := if c then 1 else -1
def leftUnitary (u : unitary B) (c : Bool) : unitary B := if c then 1 else u
def transition (c d : Bool) : Slot Bool := if c=d then none else some (some c)
def front (color : J → Bool) (σ : Bool) : List J → Bool
  | [] => σ
  | a::_ => color a
def encode (color : J → Bool) (σ : Bool) : List J → List (Letter J Bool)
  | [] => []
  | a::l => (a,transition (color a) (front color σ l))::encode color σ l
omit [PartialOrder B] [StarOrderedRing B] in
lemma transition_power (u : unitary B) (c d : Bool) :
    slotPower signPower (PartialUnitary.ofUnitary u) (transition c d)=
      star (leftUnitary u c:B)*(leftUnitary u d:B) := by
  cases c <;> cases d <;>
    simp [transition,signPower,slotPower,leftUnitary,
      PartialUnitary.ofUnitary_power_one,PartialUnitary.ofUnitary_power_neg_one,
      u.property.1]
@[simp] lemma encode_length (color : J → Bool) (σ : Bool) (l : List J) :
    (encode color σ l).length=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [encode,ih]
lemma encode_ne_nil (color : J → Bool) (σ : Bool) {l : List J} (hl : l≠[]) :
    encode color σ l≠[] := by
  intro he
  have hh := congrArg List.length he
  simp only [encode_length,List.length_nil,List.length_eq_zero_iff] at hh
  exact hl hh
lemma encode_valid (color : J → Bool) (σ : Bool) {l : List J}
    (hl : l.IsChain (fun a b => color a≠color b)) : Valid (encode color σ l) := by
  induction l with
  | nil =>
    intro s i t he ht
    have hh := congrArg List.length he
    simp only [encode,List.length_nil,List.length_append,List.length_cons] at hh
    omega
  | cons a l ih =>
    rw [encode,valid_cons_iff]
    refine ⟨ih hl.tail,?_⟩
    intro hne
    cases l with
    | nil => exact (hne rfl).elim
    | cons b l =>
      have hab := (List.isChain_cons_cons.mp hl).1
      refine ⟨color a,?_⟩
      change (if color a=color b then (none : Slot Bool) else some (some (color a)))=some (some (color a))
      exact if_neg hab
omit [PartialOrder B] [StarOrderedRing B] in
lemma word_encode (u : unitary B) (x : J → B) (color : J → Bool)
    (σ : Bool) (l : List J) :
    word x signPower (PartialUnitary.ofUnitary u) (encode color σ l)=
      star (leftUnitary u (front color σ l):B)*
        (l.map (fun a => (leftUnitary u (color a):B)*x a*star (leftUnitary u (color a):B))).prod*
        (leftUnitary u σ:B) := by
  induction l with
  | nil => simp only [encode,word_nil,List.map_nil,List.prod_nil,front,mul_one]; exact (leftUnitary u σ).property.1.symm
  | cons a l ih =>
    simp only [encode,word_cons,letter,transition_power,ih,List.map_cons,List.prod_cons,front]
    let v := leftUnitary u (color a)
    let w := leftUnitary u (front color σ l)
    let z := (l.map (fun a => (leftUnitary u (color a):B)*x a*star (leftUnitary u (color a):B))).prod
    change x a*(star (v:B)*(w:B))*(star (w:B)*z*(leftUnitary u σ:B))=
      star (v:B)*((v:B)*x a*star (v:B)*z)*(leftUnitary u σ:B)
    calc
      _=x a*star (v:B)*((w:B)*star (w:B))*z*(leftUnitary u σ:B) := by noncomm_ring
      _=x a*star (v:B)*z*(leftUnitary u σ:B) := by rw [w.property.2,mul_one]
      _=(star (v:B)*(v:B))*(x a*star (v:B)*z)*(leftUnitary u σ:B) := by rw [v.property.1,one_mul]
      _=_ := by noncomm_ring
end Kadison.FinitePatching.ConjugatedWords
end
end
end
end OAI
-- ConjugatedFreeness
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.FinitePatching.ConjugatedWords
open Words
variable {A B : Type} [CStarAlgebra A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable (φ : A →⋆ₐ[ℂ] B) (u : unitary B)
def pair (c : Bool) : StarSubalgebra ℂ B :=
  if c then φ.range else ((Unitary.conjStarAlgAut ℂ B u).toStarAlgHom.comp φ).range
variable (S : StarSubalgebra ℂ B) (ρ : B →ₗ[ℂ] ℂ)
omit [PartialOrder B] [StarOrderedRing B] in
lemma trace_unitary_conjugation (hρ : ∀ a∈S,∀ b∈S,ρ (a*b)=ρ (b*a))
    (v : unitary B) (hv : (v:B)∈S) (a : B) (ha : a∈S) :
    ρ ((v:B)*a*star (v:B))=ρ a := by
  calc
    _ = ρ ((a*star (v:B))*(v:B)) := by
      rw [mul_assoc]
      exact hρ _ hv _ (S.mul_mem ha (S.star_mem' hv))
    _ = ρ a := by rw [mul_assoc,v.property.1,mul_one]
omit [PartialOrder B] [StarOrderedRing B] in
include S in
theorem free_of_centered_unitary_words (τ : A →ₗ[ℂ] ℂ)
    (hu : (u:B)∈S) (hφ : ∀ a,φ a∈S)
    (hρ : ∀ a∈S,∀ b∈S,ρ (a*b)=ρ (b*a))
    (htrace : ∀ a,ρ (φ a)=τ a)
    (hword : ∀ (J : Type) (x : J → A),(∀ j,τ (x j)=0) →
      ∀ l : List (Letter J Bool),l≠[] → Valid l →
        ρ (word (φ ∘ x) signPower (PartialUnitary.ofUnitary u) l)=0) :
    FreeMoments.Free (pair φ u) ρ := by
  classical
  let J := FreeMoments.Letter (pair φ u) ρ
  have hpre (a : J) : ∃ x : A,τ x=0 ∧
      a.val=if a.color then φ x else (u:B)*φ x*star (u:B) := by
    cases hc : a.color with
    | false =>
      obtain ⟨x,hx⟩ := (show a.val∈((Unitary.conjStarAlgAut ℂ B u).toStarAlgHom.comp φ).range from by
        simpa only [pair,hc,Bool.false_eq_true,ite_false] using a.mem)
      have he : (u:B)*φ x*star (u:B)=a.val := hx
      refine ⟨x,?_,by simpa only [hc,Bool.false_eq_true,ite_false] using he.symm⟩
      rw [←htrace,←trace_unitary_conjugation S ρ hρ u hu (φ x) (hφ x),he]
      exact a.centered
    | true =>
      obtain ⟨x,hx⟩ := (show a.val∈φ.range from by simpa only [pair,hc,ite_true] using a.mem)
      change φ x=a.val at hx
      refine ⟨x,?_,by simpa only [hc,ite_true] using hx.symm⟩
      rw [←htrace,hx]
      exact a.centered
  choose x hxc hx using hpre
  have hval (a : J) : (leftUnitary u a.color:B)*φ (x a)*star (leftUnitary u a.color:B)=a.val := by
    cases hc : a.color <;> simpa [leftUnitary,hc] using (hx a).symm
  have hmem (a : J) : a.val∈S := by
    rw [←hval a]
    have hleft : (leftUnitary u a.color:B)∈S := by
      cases a.color <;> simp only [leftUnitary] <;> first | exact hu | exact S.one_mem
    exact S.mul_mem (S.mul_mem hleft (hφ _)) (S.star_mem' hleft)
  intro w hw hne
  have hwmem : FreeMoments.word w∈S := by
    clear hw hne
    induction w with
    | nil => exact S.one_mem
    | cons a l ih => exact S.mul_mem (hmem a) ih
  cases w with
  | nil => exact (hne rfl).elim
  | cons a l =>
    let σ := a.color
    let c : J → Bool := FreeMoments.Letter.color
    have hv := encode_valid c σ (show (a::l).IsChain (fun a b : J => c a≠c b) from hw)
    have hz := hword J x hxc (encode c σ (a::l)) (encode_ne_nil c σ (by simp)) hv
    rw [word_encode] at hz
    have he : ((a::l).map (fun a => (leftUnitary u (c a):B)*(φ ∘ x) a*star (leftUnitary u (c a):B))).prod=
        FreeMoments.word (a::l) := by
      apply congrArg List.prod
      apply List.map_congr_left
      intro j _
      exact hval j
    rw [he] at hz
    change ρ (star (leftUnitary u σ:B)*FreeMoments.word (a::l)*(leftUnitary u σ:B))=0 at hz
    have hleft : (star (leftUnitary u σ):B)∈S := by
      apply S.star_mem'
      cases σ <;> simp only [leftUnitary] <;> first | exact hu | exact S.one_mem
    have ht := trace_unitary_conjugation S ρ hρ (star (leftUnitary u σ)) hleft _ hwmem
    simp only [Unitary.coe_star,star_star] at ht
    exact ht.symm.trans hz
end Kadison.FinitePatching.ConjugatedWords
end
end
end
end OAI
-- FreeMomentsMonotone
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison.FreeMoments
variable {A ι : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
variable {S T : ι → StarSubalgebra ℂ A} {τ : A →ₗ[ℂ] ℂ}
lemma Free.mono (hfree : Free T τ) (hle : ∀ i,S i≤T i) : Free S τ := by
  let f : Letter S τ → Letter T τ := fun a => ⟨a.color,a.val,hle _ a.mem,a.centered⟩
  intro w hw hne
  have hr : Reduced (w.map f) := (List.isChain_map _).mpr hw
  have hn : w.map f≠[] := by
    cases w with
    | nil => exact (hne rfl).elim
    | cons a w => intro h; cases h
  have h := hfree (w.map f) hr hn
  simpa only [word,List.map_map,Function.comp_def] using h
end Kadison.FreeMoments
end
end
end
end OAI
-- EquivariantBicommutant
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison.EquivariantBicommutant
variable {A B : Type*} [Monoid A] [Monoid B]
lemma mem_centralizer_image (e : A ≃* B) (s : Set A) (x : A) :
    e x∈Set.centralizer (e '' s) ↔ x∈Set.centralizer s := by
  constructor
  · intro h y hy
    apply e.injective
    simpa only [map_mul] using h (e y) ⟨y,hy,rfl⟩
  · rintro h _ ⟨y,hy,rfl⟩
    simpa only [map_mul] using congrArg e (h y hy)
lemma centralizer_image (e : A ≃* B) (s : Set A) :
    Set.centralizer (e '' s)=e '' Set.centralizer s := by
  ext x
  constructor
  · intro hx
    refine ⟨e.symm x,?_,e.apply_symm_apply x⟩
    apply (mem_centralizer_image e s (e.symm x)).mp
    simpa only [e.apply_symm_apply] using hx
  · rintro ⟨y,hy,rfl⟩
    exact (mem_centralizer_image e s y).mpr hy
lemma bicommutant_image (e : A ≃* B) (s : Set A) :
    Set.centralizer (Set.centralizer (e '' s))=e '' Set.centralizer (Set.centralizer s) := by
  rw [centralizer_image,centralizer_image]
lemma bicommutant_range {C : Type*} (e : A ≃* B) (f : C → A)
    (hf : Set.centralizer (Set.centralizer (Set.range f))=Set.range f) :
    Set.centralizer (Set.centralizer (Set.range (e ∘ f)))=Set.range (e ∘ f) := by
  rw [Set.range_comp,bicommutant_image,hf]
lemma bicommutant_mono {s t : Set A} (h : s⊆t) :
    Set.centralizer (Set.centralizer s)⊆Set.centralizer (Set.centralizer t) := by
  intro x hx y hy
  exact hx y (fun z hz => hy z (h hz))
end Kadison.EquivariantBicommutant
end
end
end
end OAI
-- GeneratedMatrixBicommutant
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace Kadison.GeneratedMatrixBicommutant
variable {H A : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [CStarAlgebra A]
variable (size : ℕ → ℕ)
variable (stage : ∀ n,Matrix (Fin (size n+1)) (Fin (size n+1)) ℂ →⋆ₐ[ℂ] A)
variable (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
def stages : StarSubalgebra ℂ (H →L[ℂ] H) := ⨆ n,(φ.comp (stage n)).range
def algebra : VonNeumannAlgebra H := NormalGNS.bicommutant (stages size stage φ)
lemma stage_mem (n : ℕ) (a : Matrix (Fin (size n+1)) (Fin (size n+1)) ℂ) :
    φ (stage n a)∈algebra size stage φ :=
  NormalGNS.subset_bicommutant _ ((le_iSup (fun n => (φ.comp (stage n)).range) n) ⟨a,rfl⟩)
def stageHom (n : ℕ) : Matrix (Fin (size n+1)) (Fin (size n+1)) ℂ →⋆ₐ[ℂ] algebra size stage φ :=
  (φ.comp (stage n)).codRestrict (algebra size stage φ).toStarSubalgebra (stage_mem size stage φ n)
lemma representedStages_eq : NormalGNS.representedStages (algebra size stage φ)
    (fun n => Fin (size n+1)) (stageHom size stage φ)=stages size stage φ := by
  apply iSup_congr
  intro n
  rfl
lemma in_represented (a : algebra size stage φ) :
    (a:H →L[ℂ] H)∈Set.centralizer (Set.centralizer
      (NormalGNS.representedStages (algebra size stage φ) (fun n => Fin (size n+1))
        (stageHom size stage φ) : Set (H →L[ℂ] H))) := by
  rw [representedStages_eq]
  exact (NormalGNS.mem_bicommutant _ _).mp a.property
lemma le_vonNeumann (N : VonNeumannAlgebra H)
    (hstage : ∀ n a,φ (stage n a)∈N) : algebra size stage φ≤N := by
  have hle : stages size stage φ≤N.toStarSubalgebra := by
    apply iSup_le
    intro n
    rintro a ⟨b,rfl⟩
    exact hstage n b
  intro a ha
  have hd := EquivariantBicommutant.bicommutant_mono hle ((NormalGNS.mem_bicommutant _ _).mp ha)
  change a∈N.carrier
  rw [←N.centralizer_centralizer']
  exact hd
lemma in_range (hφ : Set.centralizer (Set.centralizer (Set.range φ))=Set.range φ)
    (a : algebra size stage φ) : (a:H →L[ℂ] H)∈Set.range φ := by
  have hle : stages size stage φ≤φ.range := by
    apply iSup_le
    intro n
    rintro a ⟨b,rfl⟩
    exact ⟨stage n b,rfl⟩
  have hd := EquivariantBicommutant.bicommutant_mono hle ((NormalGNS.mem_bicommutant _ _).mp a.property)
  rw [show (φ.range : Set (H →L[ℂ] H))=Set.range φ from rfl,hφ] at hd
  exact hd
lemma factor (hφ : Set.centralizer (Set.centralizer (Set.range φ))=Set.range φ)
    (hinj : Function.Injective φ)
    (hirr : ∀ b : A,(∀ n (a : Matrix (Fin (size n+1)) (Fin (size n+1)) ℂ),
      stage n a*b=b*stage n a) → ∃ c : ℂ,b=algebraMap ℂ A c) :
    FactorCorner.IsFactor (algebra size stage φ) := by
  intro z hz hcentral
  obtain ⟨b,hb⟩ := in_range size stage φ hφ ⟨z,hz⟩
  change φ b=z at hb
  obtain ⟨c,hc⟩ := hirr b (by
    intro n a
    apply hinj
    simp only [map_mul,hb]
    exact hcentral _ (stage_mem size stage φ n a))
  refine ⟨c,?_⟩
  rw [←hb,hc,Algebra.algebraMap_eq_smul_one,map_smul,map_one]
end Kadison.GeneratedMatrixBicommutant
end
end
end
end OAI
-- RelativeSequenceRange
namespace OAI
noncomputable section
open scoped ComplexOrder Topology BoundedContinuousFunction
open Filter
namespace Kadison.TracialSequence
open HilbertSequence
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B]
variable (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ) (j : B →⋆ₐ[ℂ] A)
def relativeVectorCLM : B →L[ℂ] τ.GNS :=
  (vectorCLM τ).comp (j.toLinearMap.mkContinuous 1 (fun b => by
    change ‖j b‖≤1*‖b‖
    simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le j b))
lemma relative_vector_unitball_isClosed (hω : (ω : Filter ℕ)≤atTop) :
    IsClosed {x : boundedSubspace τ ω | ∃ a : ℕ →ᵇ B, ‖a‖≤1 ∧
      vectorIn τ ω (mapSequence j a)=x} := by
  have hc := (bounded_image_isClosed ω (relativeVectorCLM τ j) hω {b : B | ‖b‖≤1} 1
    (fun _ h => h)).preimage (continuous_subtype_val (p := fun x => x∈boundedSubspace τ ω))
  convert hc using 1
  ext x
  constructor
  · rintro ⟨a,ha,hax⟩
    refine ⟨a,fun i => (a.norm_coe_le_norm i).trans ha,?_⟩
    exact congrArg Subtype.val hax
  · rintro ⟨a,ha,hax⟩
    refine ⟨a,(BoundedContinuousFunction.norm_le (by norm_num : (0:ℝ)≤1)).mpr ha,?_⟩
    exact Subtype.ext hax
lemma relative_bicommutant_natural {T : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range ((leftRestricted τ ω).comp (mapSequence j))))) :
    T∈Set.centralizer (Set.centralizer (Set.range (leftRestricted τ ω))) := by
  intro c hc
  apply hT c
  rintro _ ⟨a,rfl⟩
  exact hc _ ⟨mapSequence j a,rfl⟩
variable (hτ : ∀ a b : A,τ (a*b)=τ (b*a))
include hτ in
lemma relative_bicommutant_contraction (hω : (ω : Filter ℕ)≤atTop)
    {T : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range ((leftRestricted τ ω).comp (mapSequence j)))))
    (hsT : IsSelfAdjoint T) (hnT : ‖T‖≤1) :
    ∃ a : ℕ →ᵇ B, ‖a‖≤1 ∧ leftRestricted τ ω (mapSequence j a)=T := by
  let φ := (leftRestricted τ ω).comp (mapSequence j)
  have hx : T (sequenceVacuum τ ω)∈closure
      {x : boundedSubspace τ ω | ∃ a : ℕ →ᵇ B, ‖a‖≤1 ∧ vectorIn τ ω (mapSequence j a)=x} := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨a,_,hna,ha⟩ := Kaplansky.range_selfAdjoint_contraction_finite_approx
      Unit φ hT hsT hnT (fun _ => sequenceVacuum τ ω) ε hε
    refine ⟨vectorIn τ ω (mapSequence j a),⟨a,hna,rfl⟩,?_⟩
    simpa only [dist_eq_norm,norm_sub_rev,φ,StarAlgHom.comp_apply,leftRestricted_vacuum] using ha ()
  rw [(relative_vector_unitball_isClosed τ ω j hω).closure_eq] at hx
  obtain ⟨a,hna,ha⟩ := hx
  refine ⟨a,hna,bicommutant_eq_of_vacuum τ ω hτ _ _ ?_
    (relative_bicommutant_natural τ ω j hT) ?_⟩
  · exact Set.subset_centralizer_centralizer (Set.mem_range_self (mapSequence j a))
  · simpa only [leftRestricted_vacuum] using ha
include hτ in
lemma relative_range_bicommutant (hω : (ω : Filter ℕ)≤atTop) :
    Set.centralizer (Set.centralizer (Set.range ((leftRestricted τ ω).comp (mapSequence j))))=
      Set.range ((leftRestricted τ ω).comp (mapSequence j)) := by
  exact BicommutantRange.operatorHom_range
    ((leftRestricted τ ω).comp (mapSequence j)) fun T hT hsT hnT =>
      let h := relative_bicommutant_contraction τ ω j hτ hω hT hsT hnT
      ⟨h.choose, h.choose_spec.2⟩
def relativeUltrapower (hω : (ω : Filter ℕ)≤atTop) : VonNeumannAlgebra (boundedSubspace τ ω) :=
  BicommutantRange.ofStarHom ((leftRestricted τ ω).comp (mapSequence j))
    (relative_range_bicommutant τ ω j hτ hω)
end Kadison.TracialSequence
end
end OAI
-- TraceFaithfulHomInjective
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison
variable {A B : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
omit [StarModule ℂ A] [StarModule ℂ B] in
lemma traceFaithfulHom_injective (φ : A →⋆ₐ[ℂ] B) (τ : A →ₗ[ℂ] ℂ) (ρ : B →ₗ[ℂ] ℂ)
    (hfaith : ∀ a : A,τ (star a*a)=0 → a=0) (htrace : ∀ a,ρ (φ a)=τ a) :
    Function.Injective φ := by
  intro a b hab
  apply sub_eq_zero.mp
  apply hfaith
  rw [←htrace,map_mul,map_star,map_sub,hab,sub_self,star_zero,mul_zero,map_zero]
end Kadison
end
end
end
end OAI
-- AbstractFreeCornerFromUnitary
namespace OAI
noncomputable section
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
open Filter
namespace Kadison.TracialSequence
open FinitePatching.ConjugatedWords
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (R : VonNeumannAlgebra H) (j : R →⋆ₐ[ℂ] A)
variable (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
variable (size : ℕ → ℕ)
variable (stage : ∀ n,Matrix (Fin (size n+1)) (Fin (size n+1)) ℂ →⋆ₐ[ℂ] A)
variable (inc : ∀ {n m : ℕ},n ≤ m → Matrix (Fin (size n+1)) (Fin (size n+1)) ℂ →⋆ₐ[ℂ]
  Matrix (Fin (size m+1)) (Fin (size m+1)) ℂ)
theorem freeCornerPosition_of_unitary_abstract
    (hτ : ∀ a b : A,τ (a*b)=τ (b*a)) (hω : (ω : Filter ℕ)≤atTop)
    (hconstantclosed : Set.centralizer (Set.centralizer (Set.range (constantAction τ ω)))=
      Set.range (constantAction τ ω))
    (hfaith : ∀ a : A,τ (star a*a)=0 → a=0) (hone : τ 1=1)
    (hirr : ∀ b : A,(∀ n (a : Matrix (Fin (size n+1)) (Fin (size n+1)) ℂ),
      stage n a*b=b*stage n a) → ∃ c : ℂ,b=algebraMap ℂ A c)
    (hstage : ∀ n a,stage n a∈Set.range j)
    (hinc : ∀ n m (h : n ≤ m) a,stage m (inc h a)=stage n a)
    (hsize : ∀ n q : ℕ,∃ m,n ≤ m ∧ q ≤ size m+1)
    (U : unitary (boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω))
    (hu : (U:boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)∈
      Set.range ((leftRestricted τ ω).comp (mapSequence j)))
    (hfree : FreeMoments.Free (pair (A := A) (B := boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω) (constantAction τ ω) U) (sequenceTrace τ ω).toLinearMap) :
    Nonempty (FreeCornerPosition τ ω R j) := by
  change Nonempty (FreeCornerPositionData (sequenceVacuum τ ω) (constantAction τ ω)
    (Set.range ((leftRestricted τ ω).comp (mapSequence j))))
  classical
  let : Algebra ℂ (boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω) :=
    ContinuousLinearMap.algebra
  let α : (boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω) ≃⋆ₐ[ℂ]
      (boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω) :=
    (Unitary.linearIsometryEquiv U).conjStarAlgEquiv
  let φ : A →⋆ₐ[ℂ] (boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω) := by
    with_reducible
      exact α.toStarAlgHom.comp (constantAction τ ω)
  let D := GeneratedMatrixBicommutant.algebra size stage φ
  let ψ := GeneratedMatrixBicommutant.stageHom size stage φ
  have hclosed : Set.centralizer (Set.centralizer (Set.range φ))=Set.range φ := by
    exact EquivariantBicommutant.bicommutant_range α.toMulEquiv (constantAction τ ω)
      hconstantclosed
  have hconstantinj : Function.Injective (constantAction τ ω) := by
    with_reducible
      refine traceFaithfulHom_injective (A := A)
        (B := boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω) (constantAction τ ω)
        τ.toLinearMap (sequenceTrace τ ω).toLinearMap ?_ ?_
    · exact hfaith
    · intro a
      change sequenceTrace τ ω (leftRestricted τ ω (constantSequence a))=τ a
      exact trace_constant τ ω a
  have hφinj : Function.Injective φ := α.injective.comp hconstantinj
  have hfactor : FactorCorner.IsFactor D :=
    GeneratedMatrixBicommutant.factor size stage φ hclosed hφinj hirr
  let N := relativeUltrapower τ ω j hτ hω
  have hUN : (U:boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)∈N := hu
  have hstageN (n : ℕ) (a : Matrix (Fin (size n+1)) (Fin (size n+1)) ℂ) : φ (stage n a)∈N := by
    have hc : constantAction τ ω (stage n a)∈N := by
      let q := Classical.choose (hstage n a)
      have hq := Classical.choose_spec (hstage n a)
      refine ⟨constantSequence q,?_⟩
      change constantAction τ ω (j q) = constantAction τ ω (stage n a)
      exact congrArg (constantAction τ ω) hq
    change (U:boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)*
      constantAction τ ω (stage n a)*star (U:boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)∈N
    exact N.mul_mem (N.mul_mem hUN hc) (N.star_mem' hUN)
  have hDN : D≤N := GeneratedMatrixBicommutant.le_vonNeumann size stage φ N hstageN
  have hrange (a : D) : (a:boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)∈
      Set.range ((leftRestricted τ ω).comp (mapSequence j)) :=
    hDN a.property
  have hnatural (a : D) : (a:boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)∈
      Set.centralizer (Set.centralizer (Set.range (leftRestricted τ ω))) := by
    let v := Classical.choose (hrange a)
    have hv := Classical.choose_spec (hrange a)
    exact Set.subset_centralizer_centralizer ⟨mapSequence j v,hv⟩
  have hfreeD : FreeMoments.Free (GeneratedFreePair.ambient D (constantAction τ ω))
      (sequenceTrace τ ω).toLinearMap := by
    apply hfree.mono
    intro c
    cases c with
    | false =>
      intro a ha
      exact GeneratedMatrixBicommutant.in_range size stage φ hclosed ⟨a,ha⟩
    | true => exact le_refl _
  have hdiffuse : DiffuseProjection.HasNoMinimalProjections D := by
    apply MatrixDiffuse.noMinimal_of_matrix_stages D (sequenceTrace τ ω)
      (fun a ha b hb => bicommutant_trace_mul τ ω hτ hω (hnatural ⟨a,ha⟩) (hnatural ⟨b,hb⟩))
      ((trace_one τ ω).trans hone) hfactor
      (fun a ha hz => trace_faithful τ ω hτ (hnatural ⟨a,ha⟩) hz)
      (fun n => size n+1) ψ
    intro q
    obtain ⟨m,_,hm⟩ := hsize 0 (q+1)
    exact ⟨m,by omega⟩
  refine ⟨{ algebra := D
            size := size
            stage := ψ
            inclusion := inc
            compatible := ?_
            unbounded := hsize
            generated := ?_
            free := hfreeD
            in_range := hrange
            diffuse := hdiffuse }⟩
  · intro n m h a
    apply Subtype.ext
    change φ (stage m (inc h a))=φ (stage n a)
    rw [hinc]
  · exact GeneratedMatrixBicommutant.in_represented size stage φ
end Kadison.TracialSequence
end
end OAI
-- CenteredContractionDensity
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.TracialL2
open TracialGNS
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ)
lemma exists_centered_contraction_dense_sequence [TopologicalSpace.SeparableSpace τ.GNS] :
    ∃ x : ℕ → A, (∀ j,‖x j‖ ≤ 1) ∧ (∀ j,τ (x j)=0) ∧
      ∀ a : A,‖a‖ ≤ 1 → τ a=0 → ∀ ε : ℝ,0<ε → ∃ j,norm τ (a-x j)<ε := by
  classical
  let C := {a : A // ‖a‖ ≤ 1 ∧ τ a=0}
  let S : Set τ.GNS := Set.range (fun a : C => algebraVector τ a.val)
  have : Nonempty S :=
    ⟨⟨algebraVector τ 0,⟨⟨0,by simp⟩,rfl⟩⟩⟩
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq S
  choose x hx using (fun n => (u n).property)
  refine ⟨fun n => (x n).val,fun n => (x n).property.1,fun n => (x n).property.2,?_⟩
  intro a ha hc ε hε
  obtain ⟨j,hj⟩ := hu.exists_dist_lt ⟨algebraVector τ a,⟨⟨a,ha,hc⟩,rfl⟩⟩ hε
  refine ⟨j,?_⟩
  change dist (algebraVector τ a) (u j).val<ε at hj
  rw [←hx j,dist_eq_norm,←map_sub] at hj
  simpa only [algebraVector_apply,UniformSpace.Completion.norm_coe,norm] using hj
end Kadison.TracialL2
end
end
end
end OAI
-- ExponentialMomentBudget
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison.FinitePatching
def momentBudget (ε K t : ℝ) : ℝ := ε*Real.exp (K*t)
def budgetSlope (N : ℕ) (η : ℝ) : ℝ := ((N:ℝ)+1)^2*(1+2/η)
lemma budgetSlope_ge_one (N : ℕ) {η : ℝ} (hη : 0<η) : 1 ≤ budgetSlope N η := by
  have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hd : 0 ≤ 2/η := by positivity
  have h1 : 1 ≤ ((N:ℝ)+1)^2 := by nlinarith
  exact (one_mul (1:ℝ)).symm ▸ mul_le_mul h1 (by linarith : 1 ≤ 1+2/η)
    (by norm_num) (by positivity)
lemma momentBudget_nonneg {ε : ℝ} (hε : 0 ≤ ε) (K t : ℝ) : 0 ≤ momentBudget ε K t :=
  mul_nonneg hε (Real.exp_pos _).le
lemma le_momentBudget {ε K t : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) (ht : 0 ≤ t) :
    ε ≤ momentBudget ε K t := by
  exact le_mul_of_one_le_right hε (Real.one_le_exp (mul_nonneg hK ht))
lemma momentBudget_step {ε K t q : ℝ} (hε : 0 ≤ ε) :
    momentBudget ε K t+K*momentBudget ε K t*q ≤ momentBudget ε K (t+q) := by
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (K*q))
    (momentBudget_nonneg hε K t)
  calc
    _=momentBudget ε K t*(K*q+1) := by ring
    _ ≤ momentBudget ε K t*Real.exp (K*q) := hh
    _=momentBudget ε K (t+q) := by simp only [momentBudget,mul_add,Real.exp_add,mul_assoc]
lemma word_momentBudget_step {ε η t q : ℝ} (hε : 0 ≤ ε) (hη : 0<η)
    (ht : 0 ≤ t) (hq : 0 ≤ q) {n N : ℕ} (hn : n ≤ N) :
    momentBudget ε (budgetSlope N η) t+
      ((n:ℝ)+(n:ℝ)^2)*(ε+2*momentBudget ε (budgetSlope N η) t/η)*q ≤
      momentBudget ε (budgetSlope N η) (t+q) := by
  let B := momentBudget ε (budgetSlope N η) t
  have hB : 0 ≤ B := momentBudget_nonneg hε _ _
  have hK : 0 ≤ budgetSlope N η := (by norm_num : (0:ℝ) ≤ 1).trans (budgetSlope_ge_one N hη)
  have hεB : ε ≤ B := le_momentBudget hε hK ht
  have hn' : (n:ℝ) ≤ (N:ℝ) := Nat.cast_le.mpr hn
  have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hN0 : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hf : (n:ℝ)+(n:ℝ)^2 ≤ ((N:ℝ)+1)^2 := by nlinarith
  have hd : ε+2*B/η ≤ (1+2/η)*B := by
    calc
      _ ≤ B+2*B/η := add_le_add hεB le_rfl
      _=_ := by ring
  have hh : ((n:ℝ)+(n:ℝ)^2)*(ε+2*B/η) ≤ budgetSlope N η*B := by
    calc
      _ ≤ ((N:ℝ)+1)^2*((1+2/η)*B) := mul_le_mul hf hd (by positivity) (by positivity)
      _=_ := by dsimp [budgetSlope]; ring
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh hq)).trans (momentBudget_step hε)
lemma pure_momentBudget_step {ε η t q : ℝ} (hε : 0 ≤ ε) (hη : 0<η)
    (ht : 0 ≤ t) (hq : 0 ≤ q) (N : ℕ) :
    momentBudget ε (budgetSlope N η) t+ε*q ≤ momentBudget ε (budgetSlope N η) (t+q) := by
  have hK := budgetSlope_ge_one N hη
  have hB := momentBudget_nonneg hε (budgetSlope N η) t
  have hεB := le_momentBudget hε ((by norm_num : (0:ℝ) ≤ 1).trans hK) ht
  have hh : ε ≤ budgetSlope N η*momentBudget ε (budgetSlope N η) t :=
    hεB.trans (le_mul_of_one_le_left hB hK)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh hq)).trans (momentBudget_step hε)
end Kadison.FinitePatching
end
end
end
end OAI
-- BoundedWordPool
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison.FinitePatching
variable (I : Type*) [Fintype I]
def listPool (N : ℕ) : Finset (List I) := by
  classical
  exact Finset.univ.biUnion (fun n : Fin (N+1) =>
    Finset.univ.image (fun f : Fin n → I => List.ofFn f))
lemma mem_listPool (N : ℕ) (l : List I) : l∈listPool I N ↔ l.length ≤ N := by
  classical
  constructor
  · intro h
    simp only [listPool,Finset.mem_biUnion,Finset.mem_univ,Finset.mem_image,true_and] at h
    obtain ⟨n,f,rfl⟩ := h
    simpa only [List.length_ofFn] using Nat.le_of_lt_succ n.isLt
  · intro h
    simp only [listPool,Finset.mem_biUnion,Finset.mem_univ,Finset.mem_image,true_and]
    exact ⟨⟨l.length,Nat.lt_succ_of_le h⟩,l.get,List.ofFn_get l⟩
abbrev SmallList (N : ℕ) := ↥(listPool I N)
def smallList {N : ℕ} (l : List I) (h : l.length ≤ N) : SmallList I N :=
  ⟨l,(mem_listPool I N l).mpr h⟩
lemma SmallList.length_le {N : ℕ} (l : SmallList I N) : l.val.length ≤ N :=
  (mem_listPool I N l.val).mp l.property
end Kadison.FinitePatching
end
end
end
end OAI
-- CornerPhaseAveraging
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators ComplexOrder
namespace Kadison.CornerPhase
section Fourier
variable {N : ℕ} [NeZero N]
lemma character_sum (a : ZMod N) :
    (∑ m : ZMod N, ZMod.stdAddChar (a*m))=if a=0 then (N:ℂ) else 0 := by
  classical
  split_ifs with ha
  · simp [ha]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N ha)
lemma character_orthogonality (i j : ZMod N) :
    (∑ m : ZMod N, star (ZMod.stdAddChar (i*m))*ZMod.stdAddChar (j*m))=
      if i=j then (N:ℂ) else 0 := by
  classical
  have hs (a : ZMod N) : star (ZMod.stdAddChar a)=ZMod.stdAddChar (-a) := by
    rw [AddChar.map_neg_eq_inv]
    exact ((ZMod.stdAddChar : AddChar (ZMod N) ℂ).inv_apply_eq_conj a).symm
  simp only [hs,←AddChar.map_add_eq_mul,←sub_eq_neg_add,←sub_mul]
  rw [character_sum]
  congr 1
  exact propext (sub_eq_zero.trans eq_comm)
def phaseSum (b : ZMod N → ℂ) (m : ZMod N) : ℂ :=
  ∑ j, ZMod.stdAddChar (j*m)*b j
lemma phase_parseval (b : ZMod N → ℂ) :
    (∑ m : ZMod N, ‖phaseSum b m‖^2)=(N:ℝ)*∑ j, ‖b j‖^2 := by
  classical
  have h : (∑ m : ZMod N, star (phaseSum b m)*phaseSum b m)=
      (N:ℂ)*∑ j, star (b j)*b j := by
    simp only [phaseSum,star_sum,star_mul,Finset.sum_mul_sum]
    calc
      _=∑ i : ZMod N, ∑ j : ZMod N,
          (star (b i)*b j)*(∑ m : ZMod N, star (ZMod.stdAddChar (i*m))*ZMod.stdAddChar (j*m)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        ring
      _=(N:ℂ)*∑ j, star (b j)*b j := by
        simp only [character_orthogonality]
        simp [Finset.sum_ite_eq,Finset.mul_sum,mul_comm]
  have hnorm (z : ℂ) : star z*z=((‖z‖^2:ℝ):ℂ) := by
    rw [Complex.sq_norm]
    exact Complex.normSq_eq_conj_mul_self.symm
  simp only [hnorm,←Complex.ofReal_sum,←Complex.ofReal_natCast,←Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h
lemma phase_parseval_mul [Fact N.Prime] (b : ZMod N → ℂ) (k : ZMod N) (hk : k≠0) :
    (∑ m : ZMod N, ‖phaseSum b (k*m)‖^2)=(N:ℝ)*∑ j, ‖b j‖^2 := by
  rw [←phase_parseval b]
  exact Fintype.sum_equiv (Equiv.mulLeft₀ k hk) _ _ (fun _ => rfl)
end Fourier
section Algebra
variable {A : Type*} [CStarAlgebra A]
variable {I : Type*} [Fintype I]
variable (e : I → A) (he : ∀ i, IsStarProjection (e i))
  (ho : ∀ i j, i≠j → e i*e j=0)
def diagonal (c : I → ℂ) : A := ∑ i,c i • e i
include he ho in
lemma diagonal_mul (c d : I → ℂ) :
    diagonal e c*diagonal e d=diagonal e (fun i => c i*d i) := by
  simp only [diagonal,Finset.sum_mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [(he i).isIdempotentElem.eq,mul_comm]
  · intro j _ hji
    rw [ho i j hji.symm,smul_zero]
  · simp
include he in
lemma diagonal_star (c : I → ℂ) : star (diagonal e c)=diagonal e (fun i => star (c i)) := by
  simp only [diagonal,star_sum,star_smul,(he _).isSelfAdjoint.star_eq]
include he ho in
lemma diagonal_pow_succ (c : I → ℂ) (k : ℕ) :
    diagonal e c^(k+1)=diagonal e (fun i => c i^(k+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih,diagonal_mul e he ho]
    simp only [pow_succ]
include he ho in
lemma diagonal_support (c : I → ℂ) :
    diagonal e c*(∑ i,e i)=diagonal e c ∧ (∑ i,e i)*diagonal e c=diagonal e c := by
  have hq : (∑ i,e i)=diagonal e (fun _ => 1) := by simp [diagonal]
  rw [hq,diagonal_mul e he ho,diagonal_mul e he ho]
  simp
include he ho in
lemma diagonal_unitary (c : I → ℂ) (hc : ∀ i, ‖c i‖=1) :
    star (diagonal e c)*diagonal e c=∑ i,e i ∧
      diagonal e c*star (diagonal e c)=∑ i,e i := by
  have hc' (i : I) : star (c i)*c i=1 := by
    change (starRingEnd ℂ) (c i)*c i=1
    rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hc i]
    norm_num
  rw [diagonal_star e he,diagonal_mul e he ho,diagonal_mul e he ho]
  constructor
  · simp only [hc',diagonal,one_smul]
  · simp only [mul_comm (c _) (star (c _)),hc',diagonal,one_smul]
end Algebra
end Kadison.CornerPhase
end
end
end
end OAI
-- CornerPhaseSelectionCore
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder BigOperators
namespace Kadison.CornerPhase
open TracialL2
section Trace
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A, τ (a*b)=τ (b*a))
include hτ in
lemma trace_projection_mul_le (e a : A) (he : IsStarProjection e) :
    ‖τ (e*a)‖ ≤ (τ e).re*‖a‖ := by
  have ht : τ (e*a)=τ (e*(a*e)) := by
    calc
      _=τ (a*e) := hτ _ _
      _=τ ((a*e)*e) := by rw [mul_assoc,he.isIdempotentElem.eq]
      _=_ := hτ _ _
  rw [ht]
  calc
    _ ≤ norm τ e*norm τ (a*e) := norm_trace_mul τ hτ _ _
    _ ≤ norm τ e*(‖a‖*norm τ e) :=
      mul_le_mul_of_nonneg_left (norm_mul_left τ a e) (norm_nonneg τ e)
    _ = (norm τ e)^2*‖a‖ := by ring
    _ = (τ e).re*‖a‖ := by rw [norm_projection_sq τ he]
variable {N : ℕ} [NeZero N]
variable (e : ZMod N → A) (he : ∀ i,IsStarProjection (e i))
  (ho : ∀ i j,i≠j → e i*e j=0)
def phaseElement (m : ZMod N) : A := diagonal e (fun j => ZMod.stdAddChar (j*m))
omit [PartialOrder A] [StarOrderedRing A] in
include he ho in
lemma phaseElement_corner (m : ZMod N) :
    star (phaseElement e m)*phaseElement e m=∑ j,e j ∧
      phaseElement e m*star (phaseElement e m)=∑ j,e j ∧
      phaseElement e m*(∑ j,e j)=phaseElement e m ∧
      (∑ j,e j)*phaseElement e m=phaseElement e m := by
  obtain ⟨h1,h2⟩ := diagonal_unitary e he ho (fun j => ZMod.stdAddChar (j*m))
    (fun _ => AddChar.norm_apply _ _)
  exact ⟨h1,h2,diagonal_support e he ho _⟩
omit [StarOrderedRing A] in
include he ho in
lemma phaseElement_power_trace (m : ZMod N) (k : ℕ) (hk : 0<k) (a : A) :
    τ (phaseElement e m^k*a)=phaseSum (fun j => τ (e j*a)) ((k:ZMod N)*m) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [phaseElement,diagonal_pow_succ e he ho]
  simp only [diagonal,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,phaseSum]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
  congr 1
  ring
include hτ he ho in
lemma phaseElement_mean_bound [Fact N.Prime] (q : A) (hq : IsStarProjection q)
    (hpart : ∑ j,e j=q) (ht : ∀ i,(τ (e i)).re=(τ q).re/(N:ℝ))
    (a : A) (k : ℕ) (hk : 0<k) (hkN : k<N) :
    (∑ m : ZMod N, ‖τ (phaseElement e m^k*a)‖^2) ≤ (τ q).re^2*‖a‖^2 := by
  rcases hpart with rfl
  have hkz : (k:ZMod N)≠0 := by
    intro hz
    have hh := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hkN,ZMod.val_zero] at hh
    omega
  simp only [phaseElement_power_trace τ e he ho _ k hk a]
  rw [phase_parseval_mul _ _ hkz]
  have htq : 0 ≤ (τ (∑ index,e index)).re := (τ.map_nonneg hq.nonneg).1
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  calc
    _ ≤ (N:ℝ)*∑ _i : ZMod N, ((τ (∑ index,e index)).re/(N:ℝ)*‖a‖)^2 := by
      apply mul_le_mul_of_nonneg_left _ hN.le
      apply Finset.sum_le_sum
      intro i _
      apply (sq_le_sq₀ (_root_.norm_nonneg _) (by positivity)).mpr
      simpa only [ht] using trace_projection_mul_le τ hτ (e i) a (he i)
    _ = (τ (∑ index,e index)).re^2*‖a‖^2 := by
      simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
      field_simp
include hτ he ho in
theorem exists_phase_finite {J : Type*} [Fintype J] [Fact N.Prime]
    (q : A) (hq : IsStarProjection q) (hpart : ∑ j,e j=q)
    (ht : ∀ i,(τ (e i)).re=(τ q).re/(N:ℝ)) (hqt : 0<(τ q).re)
    (a : J → A) (k : J → ℕ) (hk : ∀ j,0<k j ∧ k j<N)
    {ε : ℝ} (hε : 0<ε) (hbudget : (∑ j,‖a j‖^2)<(N:ℝ)*ε^2) :
    ∃ u : A, star u*u=q ∧ u*star u=q ∧ u*q=u ∧ q*u=u ∧ ‖u‖ ≤ 1 ∧
      (∀ j,‖τ (u^k j*a j)‖<ε*(τ q).re) ∧
      (∀ S : StarSubalgebra ℂ A, (∀ i,e i∈S) → u∈S) := by
  classical
  have hsum : (∑ m : ZMod N, ∑ j,‖τ (phaseElement e m^k j*a j)‖^2)<
      ∑ _m : ZMod N,(ε*(τ q).re)^2 := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ j,(τ q).re^2*‖a j‖^2 :=
        Finset.sum_le_sum (fun j _ => phaseElement_mean_bound τ hτ e he ho q hq hpart ht
          (a j) (k j) (hk j).1 (hk j).2)
      _ = (τ q).re^2*(∑ j,‖a j‖^2) := (Finset.mul_sum _ _ _).symm
      _ < (τ q).re^2*((N:ℝ)*ε^2) := mul_lt_mul_of_pos_left hbudget (sq_pos_of_pos hqt)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]; ring
  obtain ⟨m,_,hm⟩ := Finset.exists_lt_of_sum_lt hsum
  obtain ⟨hu1,hu2,hu3,hu4⟩ := phaseElement_corner e he ho m
  rw [hpart] at hu1 hu2 hu3 hu4
  refine ⟨phaseElement e m,hu1,hu2,hu3,hu4,?_,?_,?_⟩
  · have hn : ‖phaseElement e m‖^2=‖q‖ := by
      rw [←hu1,CStarRing.norm_star_mul_self,pow_two]
    have hqnorm := hq.norm_le q
    nlinarith [_root_.norm_nonneg (phaseElement e m)]
  · intro j
    have hj : ‖τ (phaseElement e m^k j*a j)‖^2 < (ε*(τ q).re)^2 :=
      (Finset.single_le_sum (fun i _ => sq_nonneg ‖τ (phaseElement e m^k i*a i)‖)
        (Finset.mem_univ j)).trans_lt hm
    exact (sq_lt_sq₀ (_root_.norm_nonneg _) (mul_nonneg hε.le hqt.le)).mp hj
  · intro S hS
    exact S.sum_mem (fun i _ => S.smul_mem (hS i) _)
end Trace
end Kadison.CornerPhase
end
end
end
end OAI
-- TracialL2Continuity
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology
open Filter
namespace Kadison.TracialL2
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ)
lemma trace_star (a : A) : τ (star a)=star (τ a) := by
  have h := inner_conj_symm (𝕜:=ℂ) (τ.toPreGNS a) (τ.toPreGNS 1)
  change star (τ (star (1:A)*a))=τ (star a*1) at h
  simpa only [star_one,one_mul,mul_one] using h.symm
lemma norm_trace_star (a : A) : ‖τ (star a)‖=‖τ a‖ := by
  rw [trace_star,_root_.norm_star]
variable (hτ : ∀ a b : A,τ (a*b)=τ (b*a))
include hτ in
lemma norm_trace_star_mul (a b : A) : ‖τ (star a*b)‖=‖τ (a*star b)‖ := by
  rw [←norm_trace_star τ (star a*b),star_mul,star_star,hτ]
include hτ in
lemma norm_mul_sub_mul (a b c d : A) :
    norm τ (a*b-c*d) ≤ norm τ (a-c)*‖b‖+‖c‖*norm τ (b-d) := by
  have he : a*b-c*d=(a-c)*b+c*(b-d) := by noncomm_ring
  rw [he]
  exact (norm_add τ _ _).trans
    (add_le_add (norm_mul_right τ hτ _ _) (norm_mul_left τ _ _))
lemma norm_one (hone : τ 1=1) : norm τ (1:A)=1 := by
  have hh := norm_sq τ (1:A)
  simp only [star_one,mul_one,hone,Complex.one_re] at hh
  nlinarith [norm_nonneg τ (1:A)]
include hτ in
lemma norm_trace_le (hone : τ 1=1) (a : A) : ‖τ a‖ ≤ norm τ a := by
  simpa only [mul_one,norm_one τ hone] using norm_trace_mul τ hτ a 1
include hτ in
lemma norm_pow_sub_pow (a b : A) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    norm τ (a^n-b^n) ≤ (n:ℝ)*norm τ (a-b) := by
  induction n with
  | zero => simp [norm]
  | succ n ih =>
    have hbn : ‖b^n‖ ≤ 1 := by
      cases n with
      | zero => simpa only [pow_zero] using (IsStarProjection.one A).norm_le 1
      | succ n =>
        exact (norm_pow_le' b (Nat.succ_pos n)).trans
          (pow_le_one₀ (_root_.norm_nonneg _) hb)
    calc
      _=norm τ (a^n*a-b^n*b) := by rw [pow_succ,pow_succ]
      _ ≤ norm τ (a^n-b^n)*‖a‖+‖b^n‖*norm τ (a-b) := norm_mul_sub_mul τ hτ _ _ _ _
      _ ≤ (n:ℝ)*norm τ (a-b)+norm τ (a-b) := by
        exact add_le_add
          ((mul_le_mul_of_nonneg_left ha (norm_nonneg τ _)).trans (by simpa using ih))
          (mul_le_of_le_one_left (norm_nonneg τ _) hbn)
      _=_ := by rw [Nat.cast_succ]; ring
lemma tendsto_of_norm_sub_le {ι : Type*} {l : Filter ι} (f : ι → A) (a : A)
    (b : ι → ℝ) (hb : Tendsto b l (𝓝 0)) (h : ∀ i,norm τ (f i-a) ≤ b i) :
    Tendsto (fun i => norm τ (f i-a)) l (𝓝 0) :=
  squeeze_zero (fun index => norm_nonneg τ (f index-a)) h hb
include hτ in
lemma tendsto_mul {ι : Type*} {l : Filter ι} {a b : ι → A} {x y : A}
    (ha : Tendsto (fun i => norm τ (a i-x)) l (𝓝 0))
    (hb : Tendsto (fun i => norm τ (b i-y)) l (𝓝 0))
    {B : ℝ} (hB : ∀ i,‖b i‖ ≤ B) :
    Tendsto (fun i => norm τ (a i*b i-x*y)) l (𝓝 0) := by
  have hh := (ha.mul_const B).add (hb.const_mul ‖x‖)
  simp only [zero_mul,mul_zero,add_zero] at hh
  exact squeeze_zero (fun i => norm_nonneg τ _) (fun i =>
    (norm_mul_sub_mul τ hτ _ _ _ _).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hB i) (norm_nonneg τ _)) le_rfl)) hh
include hτ in
lemma tendsto_trace {ι : Type*} {l : Filter ι} {a : ι → A} {x : A}
    (hone : τ 1=1) (ha : Tendsto (fun i => norm τ (a i-x)) l (𝓝 0)) :
    Tendsto (fun i => τ (a i)) l (𝓝 (τ x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun i => _root_.norm_nonneg _) (fun i => by
    simpa only [map_sub] using norm_trace_le τ hτ hone (a i-x)) ha
end Kadison.TracialL2
end
end
end
end OAI
-- RelativeCornerPhase
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder BigOperators InnerProductSpace
namespace Kadison.CornerPhase
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M N : VonNeumannAlgebra H) (hNM : N ≤ M)
variable (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M, τ (a*b)=τ (b*a))
include hτ hNM in
theorem exists_relative_corner_phase {J : Type*} [Fintype J]
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0)
    (hN : DiffuseProjection.HasNoMinimalProjections N)
    (q : M) (hq : IsStarProjection q) (hqN : (q : H →L[ℂ] H)∈N)
    (hqt : 0<(τ q).re)
    (a : J → M) (k : J → ℕ) (hk : ∀ j,0<k j) {ε : ℝ} (hε : 0<ε) :
    ∃ u : M, star u*u=q ∧ u*star u=q ∧ u*q=u ∧ q*u=u ∧ ‖u‖ ≤ 1 ∧
      (∀ j, ‖τ (u^k j*a j)‖<ε*(τ q).re) ∧ (u : H →L[ℂ] H)∈N := by
  classical
  obtain ⟨L,hL⟩ := exists_nat_gt ((∑ j,‖a j‖^2)/ε^2)
  obtain ⟨n,hn,hprime⟩ := Nat.exists_infinite_primes (max L (1+Finset.univ.sup k))
  have hLn : L ≤ n := (le_max_left _ _).trans hn
  have hkn (j : J) : k j<n := by
    have hj := Finset.le_sup (s:=Finset.univ) (f:=k) (Finset.mem_univ j)
    have hh : 1+Finset.univ.sup k ≤ n := (le_max_right _ _).trans hn
    omega
  let : Fact n.Prime := ⟨hprime⟩
  let : NeZero n := ⟨hprime.ne_zero⟩
  have hnpos : 0<(n:ℝ) := Nat.cast_pos.mpr hprime.pos
  have hbudget : (∑ j,‖a j‖^2)<(n:ℝ)*ε^2 := by
    apply (div_lt_iff₀ (sq_pos_of_pos hε)).mp
    exact hL.trans_le (by exact_mod_cast hLn)
  let ι := NormalSubalgebra.inclusion M N hNM
  let σ := NormalSubalgebra.trace M N hNM τ
  let qN : N := ⟨q,hqN⟩
  have hqNproj : IsStarProjection qN := by
    constructor
    · exact Subtype.ext (congrArg (fun a : M => (a : H →L[ℂ] H)) hq.isIdempotentElem.eq)
    · exact Subtype.ext (congrArg (fun a : M => (a : H →L[ℂ] H)) hq.isSelfAdjoint.star_eq)
  obtain ⟨p,hp,ho,hsum⟩ := NormalGNS.exists_projection_partition N σ
    (NormalSubalgebra.tracial M N hNM τ hτ)
    (NormalSubalgebra.normal M N hNM τ hnormal)
    (NormalSubalgebra.faithful M N hNM τ hfaith) hN
    n qN hqNproj (t:=(τ q).re/n) (by positivity) (by change (τ q).re=_; field_simp)
  let e : ZMod n → M := fun i => ι (p ((ZMod.finEquiv n).symm i))
  have he : ∀ i,IsStarProjection (e i) := fun i => (hp _).1.map ι
  have heo : ∀ i j,i≠j → e i*e j=0 := by
    intro i j hij
    change ι (p _)*ι (p _)=0
    rw [←map_mul,ho _ _ (fun hh => hij ((ZMod.finEquiv n).symm.injective hh)),map_zero]
  have hep : ∑ i,e i=q := by
    change ∑ i,ι (p ((ZMod.finEquiv n).symm i))=ι qN
    rw [←map_sum,←hsum]
    congr 1
    exact Fintype.sum_equiv (ZMod.finEquiv n).symm.toEquiv _ _ (fun _ => rfl)
  obtain ⟨u,h1,h2,h3,h4,h5,h6,hmem⟩ := exists_phase_finite τ hτ e he heo q hq hep
    (fun _ => (hp _).2.2) hqt a k (fun j => ⟨hk j,hkn j⟩) hε hbudget
  refine ⟨u,h1,h2,h3,h4,h5,h6,?_⟩
  exact hmem (N.toStarSubalgebra.comap M.toStarSubalgebra.subtype)
    (fun i => (p _).property)
include hτ hNM in
theorem exists_relative_signed_phase {J : Type*} [Fintype J]
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0)
    (hN : DiffuseProjection.HasNoMinimalProjections N)
    (q : M) (hq : IsStarProjection q) (hqN : (q : H →L[ℂ] H)∈N)
    (hqt : 0<(τ q).re)
    (a : J → M) (k : J → ℤ) (hk : ∀ j,k j≠0) {ε : ℝ} (hε : 0<ε) :
    ∃ u : FinitePatching.PartialUnitary M, u.support=q ∧
      (∀ j, ‖τ (u.power (k j)*a j)‖<ε*(τ q).re) ∧ (u.val : H →L[ℂ] H)∈N := by
  let b : J → M := fun j => match k j with
    | .ofNat _ => a j
    | .negSucc _ => star (a j)
  obtain ⟨u,h1,h2,h3,h4,_,hu,hmem⟩ := exists_relative_corner_phase M N hNM τ hτ
    hnormal hfaith hN q hq hqN hqt b (fun j => (k j).natAbs)
    (fun j => Int.natAbs_pos.mpr (hk j)) hε
  let v : FinitePatching.PartialUnitary M := ⟨u,q,hq,h1,h2,h3,h4⟩
  refine ⟨v,rfl,?_,hmem⟩
  intro j
  have hj := hu j
  cases he : k j with
  | ofNat n =>
    cases n with
    | zero => exact (hk j he).elim
    | succ n =>
      change ‖τ (u^(n+1)*a j)‖<ε*(τ q).re
      simpa only [b,he,Int.natAbs_ofNat',Int.natAbs_negSucc] using hj
  | negSucc n =>
    change ‖τ ((star u)^(n+1)*a j)‖<ε*(τ q).re
    rw [←star_pow,TracialL2.norm_trace_star_mul τ hτ]
    simpa only [b,he,Int.natAbs_ofNat',Int.natAbs_negSucc] using hj
end Kadison.CornerPhase
end
end
end
end OAI
-- CornerPolarAlgebra
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.CornerPolarAlgebra
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
lemma square_root_defect_le {q a : A} (hq : IsStarProjection q)
    (ha : 0≤a) (haq : a*q=a) :
    star (q-a)*(q-a) ≤ star (q-a*a)*(q-a*a) := by
  have has := (IsSelfAdjoint.of_nonneg ha).star_eq
  have hqa : q*a=a := by
    simpa only [star_mul,has,hq.isSelfAdjoint.star_eq] using congrArg star haq
  have hc : Commute q a := hqa.trans haq.symm
  have hsub : IsSelfAdjoint (q-a) := hq.isSelfAdjoint.sub (IsSelfAdjoint.of_nonneg ha)
  have hs : 0≤(q-a)*(q-a) := by
    simpa only [hsub.star_eq] using star_mul_self_nonneg (q-a)
  have hasc : Commute a ((q-a)*(q-a)) :=
    (hc.symm.sub_right (Commute.refl a)).mul_right (hc.symm.sub_right (Commute.refl a))
  have hqa' : Commute (q-a) q := (Commute.refl q).sub_left hc.symm
  have hscq : Commute ((q-a)*(q-a)) q := hqa'.mul_left hqa'
  have hc' : Commute (a*((q-a)*(q-a))) (a+(q+q)) :=
    ((Commute.refl a).mul_left hasc.symm).add_right
      ((hc.symm.mul_left hscq).add_right (hc.symm.mul_left hscq))
  have hpos : 0≤a*((q-a)*(q-a))*(a+(q+q)) :=
    Commute.mul_nonneg (Commute.mul_nonneg ha hs hasc)
      (add_nonneg ha (add_nonneg hq.nonneg hq.nonneg)) hc'
  have he : star (q-a*a)*(q-a*a)-star (q-a)*(q-a)=
      a*((q-a)*(q-a))*(a+(q+q)) := by
    simp only [star_sub,star_mul,has,hq.isSelfAdjoint.star_eq]
    have hqaa : q*(a*a)=a*a := by rw [←mul_assoc,hqa]
    noncomm_ring [hq.isIdempotentElem.eq,hqa,haq,hqaa]
  exact sub_nonneg.mp (he.symm ▸ hpos)
lemma polar_defect_le {q r a v : A} (hq : IsStarProjection q)
    (hr : IsStarProjection r) (hrq : r≤q) (ha : 0≤a)
    (hra : r*a=a) (haq : a*q=a) (hv : star v*v=r) :
    star (v-v*a)*(v-v*a) ≤ star (q-a*a)*(q-a*a) := by
  have has := (IsSelfAdjoint.of_nonneg ha).star_eq
  have har : a*r=a := by
    simpa only [star_mul,has,hr.isSelfAdjoint.star_eq] using congrArg star hra
  have hqa : q*a=a := by
    simpa only [star_mul,has,hq.isSelfAdjoint.star_eq] using congrArg star haq
  have he : star (v-v*a)*(v-v*a)=star (q-a)*(q-a)-(q-r) := by
    simp only [star_sub,star_mul,has,hq.isSelfAdjoint.star_eq]
    have hva : star v*(v*a)=a := by rw [←mul_assoc,hv,hra]
    noncomm_ring [hq.isIdempotentElem.eq,hra,har,hqa,haq,hv,hva]
  rw [he]
  exact (sub_le_self _ (sub_nonneg.mpr hrq)).trans (square_root_defect_le hq ha haq)
lemma kernel_defect_le {q r a : A} (hq : IsStarProjection q)
    (hr : IsStarProjection r) (ha : 0≤a) (hra : r*a=a) (haq : a*q=a) :
    q-r ≤ star (q-a*a)*(q-a*a) := by
  have has := (IsSelfAdjoint.of_nonneg ha).star_eq
  have har : a*r=a := by
    simpa only [star_mul,has,hr.isSelfAdjoint.star_eq] using congrArg star hra
  have hqa : q*a=a := by
    simpa only [star_mul,has,hq.isSelfAdjoint.star_eq] using congrArg star haq
  have he : star (q-a*a)*(q-a*a)-(q-r)=star (r-a*a)*(r-a*a) := by
    simp only [star_sub,star_mul,has,hq.isSelfAdjoint.star_eq,hr.isSelfAdjoint.star_eq]
    have hqaa : q*(a*a)=a*a := by rw [←mul_assoc,hqa]
    have hraa : r*(a*a)=a*a := by rw [←mul_assoc,hra]
    noncomm_ring [hq.isIdempotentElem.eq,hr.isIdempotentElem.eq,hqa,haq,hra,har,hqaa,hraa]
  exact sub_nonneg.mp (he.symm ▸ star_mul_self_nonneg (r-a*a))
omit [PartialOrder A] [StarOrderedRing A] in
lemma norm_partial_isometry_le {r v : A} (hr : IsStarProjection r)
    (hv : star v*v=r) : ‖v‖≤1 := by
  have hnorm : ‖star v*v‖=‖v‖*‖v‖ := CStarRing.norm_star_mul_self
  rw [hv] at hnorm
  have hrnorm := hr.norm_le r
  nlinarith [norm_nonneg v]
end Kadison.CornerPolarAlgebra
end
end
end
end OAI
-- CornerPolarTransfer
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.CornerPolarTransfer
open TracialL2
section Estimates
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A, τ (a*b)=τ (b*a))
include hτ in
lemma conjugation_difference (v b y : A) (hv : ‖v‖≤1) :
    norm τ (star v*y*v) ≤ norm τ (star b*y*b)+
      (1+‖b‖)*‖y‖*norm τ (v-b) := by
  have he : star v*y*v=star b*y*b+star (v-b)*y*v+star b*y*(v-b) := by
    simp only [star_sub,sub_mul,mul_sub]
    abel
  have h1 : norm τ (star (v-b)*y*v)≤‖y‖*norm τ (v-b) := by
    calc
      _≤norm τ (star (v-b)*y)*‖v‖ := norm_mul_right τ hτ _ _
      _≤norm τ (star (v-b)*y) := mul_le_of_le_one_right (norm_nonneg τ _) hv
      _≤norm τ (star (v-b))*‖y‖ := norm_mul_right τ hτ _ _
      _=_ := by rw [norm_star τ hτ,mul_comm]
  have h2 : norm τ (star b*y*(v-b))≤‖b‖*‖y‖*norm τ (v-b) := by
    calc
      _≤‖star b*y‖*norm τ (v-b) := norm_mul_left τ _ _
      _≤(‖star b‖*‖y‖)*norm τ (v-b) :=
        mul_le_mul_of_nonneg_right (_root_.norm_mul_le _ _) (norm_nonneg τ _)
      _=_ := by rw [_root_.norm_star]
  calc
    _=norm τ (star b*y*b+star (v-b)*y*v+star b*y*(v-b)) := congrArg (norm τ) he
    _≤norm τ (star b*y*b)+norm τ (star (v-b)*y*v)+norm τ (star b*y*(v-b)) :=
      (norm_add τ (star b*y*b+star (v-b)*y*v) (star b*y*(v-b))).trans
        (add_le_add (norm_add τ (star b*y*b) (star (v-b)*y*v)) le_rfl)
    _≤norm τ (star b*y*b)+‖y‖*norm τ (v-b)+‖b‖*‖y‖*norm τ (v-b) :=
      add_le_add (add_le_add le_rfl h1) h2
    _=_ := by simp only [add_mul,one_mul,add_assoc]
include hτ in
lemma range_compression (v y : A) (hv : ‖v‖≤1) :
    norm τ ((v*star v)*y*(v*star v))≤norm τ (star v*y*v) := by
  calc
    _=norm τ (v*(star v*y*v)*star v) := by simp only [mul_assoc]
    _≤norm τ (v*(star v*y*v))*‖star v‖ := norm_mul_right τ hτ _ _
    _≤norm τ (v*(star v*y*v)) :=
      mul_le_of_le_one_right (norm_nonneg τ _) (by simpa using hv)
    _≤‖v‖*norm τ (star v*y*v) := norm_mul_left τ _ _
    _≤norm τ (star v*y*v) := mul_le_of_le_one_left (norm_nonneg τ _) hv
lemma defect_bound {q r a v : A} (hq : IsStarProjection q)
    (hr : IsStarProjection r) (hrq : r≤q) (ha : 0≤a)
    (hra : r*a=a) (haq : a*q=a) (hv : star v*v=r) :
    norm τ (v-v*a) ≤ norm τ (q-a*a) :=
  norm_mono_square τ (CornerPolarAlgebra.polar_defect_le hq hr hrq ha hra haq hv)
lemma trace_kernel_bound {q r a : A} (hq : IsStarProjection q)
    (hr : IsStarProjection r) (ha : 0≤a) (hra : r*a=a) (haq : a*q=a) :
    (τ q).re-(τ r).re≤norm τ (q-a*a)^2 := by
  have h := (τ.monotone (CornerPolarAlgebra.kernel_defect_le hq hr ha hra haq)).1
  change (τ (q-r)).re≤(τ (star (q-a*a)*(q-a*a))).re at h
  simpa only [map_sub,Complex.sub_re,←norm_sq] using h
include hτ in
lemma compressed_scalar_polar {p q v b y : A} {c : ℝ}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpy : p*y=y) (hyp : y*p=y)
    (hb : b=c • (p*q)) (hv : ‖v‖≤1) :
    norm τ ((v*star v)*y*(v*star v)) ≤ c^2*norm τ (q*y*q)+
      (1+‖b‖)*‖y‖*norm τ (v-b) := by
  have he : star b*y*b=(c*c) • (q*y*q) := by
    rw [hb]
    simp only [star_smul,star_mul,star_trivial,hp.isSelfAdjoint.star_eq,
      hq.isSelfAdjoint.star_eq,smul_mul_assoc,mul_smul_comm,smul_smul]
    congr 1
    rw [mul_assoc q p y,hpy,←mul_assoc,mul_assoc q y p,hyp]
  have hn : norm τ (star b*y*b)=c^2*norm τ (q*y*q) := by
    rw [he,norm_real_smul,abs_of_nonneg (mul_self_nonneg c),pow_two]
  exact (range_compression τ hτ v y hv).trans ((conjugation_difference τ hτ v b y hv).trans_eq
    (by rw [hn]))
omit [PartialOrder A] [StarOrderedRing A] in
lemma scaled_projection_defect {p q : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) {c t : ℝ} (hct : c*c*t=1) :
    q-star (c • (p*q))*(c • (p*q))=(-c*c) • (q*(p-t • (1:A))*q) := by
  have hpc : star (p*q)*(p*q)=q*p*q := by
    simp only [star_mul,hp.isSelfAdjoint.star_eq,hq.isSelfAdjoint.star_eq]
    rw [mul_assoc q p,←mul_assoc p p q,hp.isIdempotentElem.eq,←mul_assoc]
  have hcen : q*(p-t • (1:A))*q=q*p*q-t • q := by
    simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,
      hq.isIdempotentElem.eq]
  have hct' : (-c*c)*t=-1 := by nlinarith only [hct]
  rw [hcen,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,smul_smul,hpc,
    smul_sub,smul_smul,hct',neg_one_smul,sub_neg_eq_add,neg_mul,neg_smul,add_comm]
  exact sub_eq_add_neg _ _
lemma norm_scaled_projection_defect {p q : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) {c t : ℝ} (hct : c*c*t=1) :
    norm τ (q-star (c • (p*q))*(c • (p*q)))=
      c^2*norm τ (q*(p-t • (1:A))*q) := by
  rw [scaled_projection_defect hp hq hct,norm_real_smul,
    neg_mul,abs_neg,abs_of_nonneg (mul_self_nonneg c),pow_two]
end Estimates
section Represented
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H)
lemma abs_coe (b : M) : CFC.abs (b : H →L[ℂ] H)=(CFC.abs b : M) := by
  apply CFC.sqrt_unique
  · exact congrArg (fun x : M => (x : H →L[ℂ] H)) (CFC.abs_mul_abs b)
  · exact CFC.abs_nonneg b
lemma projection_of_coe {p : M} (hp : IsStarProjection (p : H →L[ℂ] H)) :
    IsStarProjection p := by
  exact ⟨Subtype.ext hp.isIdempotentElem.eq,Subtype.ext hp.isSelfAdjoint.star_eq⟩
theorem exists_polar_data (b : M) :
    ∃ v : M, v*CFC.abs b=b ∧
      IsStarProjection (star v*v) ∧ IsStarProjection (v*star v) ∧
      (star v*v)*CFC.abs b=CFC.abs b ∧
      ‖v‖≤1 ∧ (∀ (N : VonNeumannAlgebra H), (b : H →L[ℂ] H)∈N → (v : H →L[ℂ] H)∈N) ∧
      (∀ e : M, IsStarProjection e → e*b=b → v*star v≤e) ∧
      (∀ e : M, IsStarProjection e → b*e=b → star v*v≤e) := by
  let v : M := ⟨Polar.partialIsometry (b : H →L[ℂ] H),
    Polar.partialIsometry_mem_vonNeumann M b.property⟩
  have hi : ((star v*v : M) : H →L[ℂ] H)=Polar.rightSupport (b : H →L[ℂ] H) :=
    Polar.partialIsometry_initial _
  have hp : IsStarProjection (star v*v) := projection_of_coe M
    (hi.symm ▸ Polar.isProjection_rightSupport _)
  refine ⟨v,?_,hp,projection_of_coe M (Polar.isProjection_leftSupport _),?_,
    CornerPolarAlgebra.norm_partial_isometry_le hp rfl,?_,?_,?_⟩
  · apply Subtype.ext
    change Polar.partialIsometry _*((CFC.abs b : M) : H →L[ℂ] H)=_
    rw [←abs_coe M,Polar.factorization]
  · apply Subtype.ext
    change ((star v*v : M) : H →L[ℂ] H)*((CFC.abs b : M) : H →L[ℂ] H)=_
    rw [hi,←abs_coe M,Polar.initial_mul_abs]
  · intro N hb
    exact Polar.partialIsometry_mem_vonNeumann N hb
  · intro e he heb
    change Polar.leftSupport (b : H →L[ℂ] H)≤(e : H →L[ℂ] H)
    exact Polar.leftSupport_le _ _ (he.map M.toStarSubalgebra.subtype)
      (congrArg (fun x : M => (x : H →L[ℂ] H)) heb)
  · intro e he hbe
    change ((star v*v : M) : H →L[ℂ] H)≤(e : H →L[ℂ] H)
    rw [hi]
    exact Polar.rightSupport_le _ _ (he.map M.toStarSubalgebra.subtype)
      (congrArg (fun x : M => (x : H →L[ℂ] H)) hbe)
end Represented
end Kadison.CornerPolarTransfer
end
end
end
end OAI
-- FiniteTestPatching
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace
namespace Kadison.FiniteTest
section Signs
variable {I : Type*} [DecidableEq I]
def sign (b : Bool) : ℝ := if b then -1 else 1
@[simp] lemma sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]
@[simp] lemma sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]
def flip (i : I) (σ : I → Bool) : I → Bool := Function.update σ i (!(σ i))
lemma flip_involutive (i : I) : Function.Involutive (flip i) := by
  intro σ
  funext j
  by_cases h : j = i
  · subst j; simp [flip]
  · simp [flip, h]
def flipEquiv (i : I) : (I → Bool) ≃ (I → Bool) := (flip_involutive i).toPerm
def character (s : Finset I) (σ : I → Bool) : ℝ := ∏ i ∈ s, sign (σ i)
omit [DecidableEq I] in
@[simp] lemma character_empty (σ : I → Bool) : character ∅ σ = 1 := by simp [character]
omit [DecidableEq I] in
lemma character_sq (s : Finset I) (σ : I → Bool) : character s σ * character s σ = 1 := by
  rw [character, ← Finset.prod_mul_distrib]
  simp
lemma character_flip (s : Finset I) (i : I) (σ : I → Bool) :
    character s (flip i σ) = (if i ∈ s then -1 else 1) * character s σ := by
  have hfun : (fun j => sign (flip i σ j)) = Function.update (fun j => sign (σ j)) i (-sign (σ i)) := by
    funext j
    by_cases h : j = i
    · subst j; simp [flip]
    · simp [flip, h]
  rw [character, hfun]
  by_cases hi : i ∈ s
  · rw [Finset.prod_update_of_mem hi]
    rw [if_pos hi]
    have hprod := Finset.mul_prod_erase s (fun j => sign (σ j)) hi
    simp only [Finset.sdiff_singleton_eq_erase]
    simpa only [character, neg_mul, neg_one_mul, one_mul] using congrArg Neg.neg hprod
  · rw [Finset.prod_update_of_notMem hi, if_neg hi, one_mul]
    rfl
variable [Fintype I]
lemma character_sum_zero (s : Finset I) (hs : s.Nonempty) :
    ∑ σ : I → Bool, character s σ = 0 := by
  obtain ⟨i, hi⟩ := hs
  have h := (flipEquiv i).sum_comp (character s)
  simp only [flipEquiv, Function.Involutive.coe_toPerm, character_flip, if_pos hi,
    neg_one_mul, Finset.sum_neg_distrib] at h
  linarith
lemma different_character_sum (s t : Finset I) (hst : s ≠ t) :
    ∑ σ : I → Bool, character s σ * character t σ = 0 := by
  have hex : ∃ i, (i ∈ s ∧ i ∉ t) ∨ (i ∉ s ∧ i ∈ t) := by
    by_contra! h
    apply hst
    ext i
    specialize h i
    tauto
  obtain ⟨i, hi⟩ := hex
  have h := (flipEquiv i).sum_comp (fun σ => character s σ * character t σ)
  simp only [flipEquiv, Function.Involutive.coe_toPerm, character_flip] at h
  rcases hi with hi | hi
  · simp only [if_pos hi.1, if_neg hi.2, one_mul, neg_mul,
      Finset.sum_neg_distrib] at h
    linarith
  · simp only [if_neg hi.1, if_pos hi.2, neg_one_mul, one_mul, mul_neg,
      Finset.sum_neg_distrib] at h
    linarith
lemma character_gram (s t : Finset I) :
    ∑ σ : I → Bool, character s σ * character t σ =
      if s = t then (Fintype.card (I → Bool) : ℝ) else 0 := by
  by_cases h : s = t
  · subst t
    simp [character_sq]
  · rw [if_neg h]
    exact different_character_sum s t h
end Signs
section Hilbert
variable {I J H : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
lemma sign_parseval (f : J → Finset I) (hf : Function.Injective f) (x : J → H) :
    (∑ σ : I → Bool, ‖∑ j, character (f j) σ • x j‖ ^ 2) =
      (Fintype.card (I → Bool) : ℝ) * ∑ j, ‖x j‖ ^ 2 := by
  classical
  have he (σ : I → Bool) : ‖∑ j, character (f j) σ • x j‖ ^ 2 =
      ∑ j, ∑ k, (character (f j) σ * character (f k) σ) * inner ℝ (x j) (x k) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    simp only [mul_assoc]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    rw [real_inner_comm (x k) (x j)]
  simp_rw [he]
  calc
    (∑ σ : I → Bool, ∑ j, ∑ k,
        (character (f j) σ * character (f k) σ) * inner ℝ (x j) (x k)) =
        ∑ j, ∑ k, (∑ σ : I → Bool, character (f j) σ * character (f k) σ) *
          inner ℝ (x j) (x k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp [character_gram, hf.eq_iff, Finset.mul_sum]
end Hilbert
section UpperTriangle
variable {I : Type*} [Fintype I] [LinearOrder I]
abbrev Upper := {p : I × I // p.1 < p.2}
def label : Option (Upper (I := I)) → Finset I
  | none => ∅
  | some p => {p.val.1, p.val.2}
omit [Fintype I] in
lemma label_injective : Function.Injective (label (I := I)) := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      have hb : b.val.1 ∈ label (some b) := by simp [label]
      rw [← hab] at hb
      simp [label] at hb
  | some a =>
    cases b with
    | none =>
      have ha : a.val.1 ∈ label (some a) := by simp [label]
      rw [hab] at ha
      simp [label] at ha
    | some b =>
      have h₁ : a.val.1 = b.val.1 ∨ a.val.1 = b.val.2 := by
        have ha : a.val.1 ∈ label (some a) := by simp [label]
        rw [hab] at ha
        simpa [label] using ha
      have h₂ : b.val.1 = a.val.1 ∨ b.val.1 = a.val.2 := by
        have hb : b.val.1 ∈ label (some b) := by simp [label]
        rw [← hab] at hb
        simpa [label] using hb
      have he₁ : a.val.1 = b.val.1 := by
        rcases h₁ with h₁ | h₁
        · exact h₁
        rcases h₂ with h₂ | h₂
        · exact h₂.symm
        · have ha := a.property
          have hb := b.property
          rw [h₁, ← h₂] at ha
          exact (lt_asymm ha hb).elim
      have he₂ : a.val.2 = b.val.2 := by
        have ha : a.val.2 ∈ label (some a) := by simp [label]
        rw [hab] at ha
        have hh : a.val.2 = b.val.1 ∨ a.val.2 = b.val.2 := by simpa [label] using ha
        rcases hh with hh | hh
        · exact ((ne_of_gt a.property) (hh.trans he₁.symm)).elim
        · exact hh
      congr 1
      exact Subtype.ext (Prod.ext he₁ he₂)
variable {V : Type*} [AddCommMonoid V]
lemma sum_upper (f : I × I → V) :
    (∑ p : Upper (I := I), f p.val) = ∑ i, ∑ j, if i < j then f (i,j) else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun p : I × I => p.1 < p.2))
    (by simp) f, Finset.sum_filter, Fintype.sum_prod_type]
lemma sum_matrix_split (x : I → I → V) :
    (∑ i, ∑ j, x i j) = (∑ i, x i i) +
      ∑ p : Upper (I := I), (x p.val.1 p.val.2 + x p.val.2 p.val.1) := by
  have he (i j : I) : x i j = (if i = j then x i j else 0) +
      (if i < j then x i j else 0) + (if j < i then x i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_ge h.le]
    · subst j; simp
    · simp [h, ne_of_gt h, not_lt_of_ge h.le]
  calc
    (∑ i, ∑ j, x i j) = (∑ i, x i i) +
        (∑ i, ∑ j, if i < j then x i j else 0) +
        (∑ i, ∑ j, if j < i then x i j else 0) := by
      conv_lhs => arg 2; ext i; arg 2; ext j; rw [he i j]
      simp only [Finset.sum_add_distrib]
      simp
    _ = _ := by
      rw [sum_upper (fun p : I × I => x p.1 p.2 + x p.2 p.1)]
      rw [Finset.sum_comm (f := fun i j => if j < i then x i j else 0)]
      have hh (i j : I) : (if i < j then x i j + x j i else 0) =
          (if i < j then x i j else 0) + (if i < j then x j i else 0) := by
        split_ifs <;> simp
      simp_rw [hh]
      simp only [Finset.sum_add_distrib, add_assoc]
end UpperTriangle
section MatrixSigns
variable {I H : Type*} [Fintype I] [LinearOrder I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def matrixSignSum (x : I → I → H) (σ : I → Bool) : H :=
  ∑ i, ∑ j, (sign (σ i) * sign (σ j)) • x i j
def matrixCoefficient (x : I → I → H) : Option (Upper (I := I)) → H
  | none => ∑ i, x i i
  | some p => x p.val.1 p.val.2 + x p.val.2 p.val.1
lemma matrixSignSum_eq (x : I → I → H) (σ : I → Bool) :
    matrixSignSum x σ =
      ∑ p : Option (Upper (I := I)), character (label p) σ • matrixCoefficient x p := by
  rw [Fintype.sum_option, matrixSignSum, sum_matrix_split]
  simp only [label, character_empty, matrixCoefficient, one_smul, sign_sq]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have hne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
  simp [character, hne, smul_add, mul_comm]
omit [InnerProductSpace ℝ H] in
lemma norm_add_sq_bound (a b : H) : ‖a+b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
  have h := norm_add_le a b
  nlinarith [norm_nonneg (a+b), norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖-‖b‖)]
omit [InnerProductSpace ℝ H] in
lemma upper_norm_sum_bound (x : I → I → H) :
    (∑ p : Upper (I := I), ‖x p.val.1 p.val.2 + x p.val.2 p.val.1‖^2) ≤
      2 * ∑ i, ∑ j, ‖x i j‖^2 := by
  calc
    _ ≤ ∑ p : Upper (I := I), 2*(‖x p.val.1 p.val.2‖^2+‖x p.val.2 p.val.1‖^2) :=
      Finset.sum_le_sum (fun _ _ => norm_add_sq_bound _ _)
    _ = 2 * ∑ p : Upper (I := I), (‖x p.val.1 p.val.2‖^2+‖x p.val.2 p.val.1‖^2) :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := by
      rw [sum_matrix_split (fun i j => ‖x i j‖^2)]
      have h : 0 ≤ ∑ i, ‖x i i‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      linarith
theorem exists_matrix_sign_bound (x : I → I → H) :
    ∃ σ : I → Bool, ‖matrixSignSum x σ‖^2 ≤
      ‖∑ i, x i i‖^2 + 2 * ∑ i, ∑ j, ‖x i j‖^2 := by
  let B := ‖∑ i, x i i‖^2 + 2 * ∑ i, ∑ j, ‖x i j‖^2
  have he := sign_parseval (label (I := I)) label_injective (matrixCoefficient x)
  simp_rw [← matrixSignSum_eq] at he
  rw [Fintype.sum_option] at he
  simp only [matrixCoefficient] at he
  have hle : (∑ σ : I → Bool, ‖matrixSignSum x σ‖^2) ≤ ∑ _σ : I → Bool, B := by
    rw [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (upper_norm_sum_bound x)) (Nat.cast_nonneg _)
  obtain ⟨σ, _, hσ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle
  exact ⟨σ, hσ⟩
end MatrixSigns
section MatrixAlgebra
open Matrix
variable {A I : Type*} [CStarAlgebra A] [Fintype I] [DecidableEq I]
variable (φ : Matrix I I ℂ →⋆ₐ[ℂ] A)
def unit (i j : I) : A := φ (single i j 1)
@[simp] lemma unit_star (i j : I) : star (unit φ i j) = unit φ j i := by
  simp [unit, ← map_star, Matrix.star_eq_conjTranspose]
@[simp] lemma unit_mul (i j k l : I) :
    unit φ i j * unit φ k l = if j = k then unit φ i l else 0 := by
  by_cases h : j = k
  · subst k; simp [unit, ← map_mul]
  · simp [unit, ← map_mul, h]
@[simp] lemma unit_sum : ∑ i, unit φ i i = 1 := by
  simp only [unit, ← map_sum, Matrix.sum_single_one, map_one]
def column (i₀ : I) (σ : I → Bool) : A := ∑ i, sign (σ i) • unit φ i i₀
lemma star_column (i₀ : I) (σ : I → Bool) :
    star (column φ i₀ σ) = ∑ i, sign (σ i) • unit φ i₀ i := by
  simp only [column, star_sum, star_smul, star_trivial, unit_star]
lemma column_right (i₀ : I) (σ : I → Bool) :
    column φ i₀ σ * unit φ i₀ i₀ = column φ i₀ σ := by
  simp [column, Finset.sum_mul]
lemma column_inner (i₀ : I) (σ : I → Bool) :
    star (column φ i₀ σ) * column φ i₀ σ = (Fintype.card I : ℝ) • unit φ i₀ i₀ := by
  rw [star_column, column, Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, unit_mul]
  have hs (i : I) :
      (∑ j, sign (σ j) • sign (σ i) • (if i = j then unit φ i₀ i₀ else 0)) =
      unit φ i₀ i₀ := by
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl, smul_smul, sign_sq, one_smul]
    · intro j hj hji
      simp [Ne.symm hji]
    · simp
  simp only [hs, Finset.sum_const, Finset.card_univ]
  exact (Nat.cast_smul_eq_nsmul ℝ ..).symm
lemma column_sandwich (i₀ : I) (σ : I → Bool) (x : A) :
    star (column φ i₀ σ) * x * column φ i₀ σ =
      ∑ i, ∑ j, (sign (σ i) * sign (σ j)) • (unit φ i₀ i * x * unit φ j i₀) := by
  rw [star_column, column]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  congr 1
  ext i
  congr 1
  ext j
  rw [mul_comm]
def traceSquare (τ : A →ₗ[ℝ] ℝ) (x : A) : ℝ := τ (star x * x)
lemma traceSquare_smul (τ : A →ₗ[ℝ] ℝ) (r : ℝ) (x : A) :
    traceSquare τ (r • x) = r^2 * traceSquare τ x := by
  simp [traceSquare, star_smul, smul_smul, pow_two,
    mul_assoc]
variable (τ : A →ₗ[ℝ] ℝ) (hτ : ∀ a b : A, τ (a*b) = τ (b*a))
include hτ in
lemma trace_rotate (a b c : A) : τ (a*b*c) = τ (b*c*a) := by
  rw [mul_assoc, hτ]
include hτ in
lemma unit_trace_eq (i j : I) : τ (unit φ i i) = τ (unit φ j j) := by
  simpa only [unit_mul, ite_true] using hτ (unit φ i j) (unit φ j i)
include hτ in
lemma unit_trace (h1 : τ 1 = 1) (i : I) : τ (unit φ i i) = (Fintype.card I : ℝ)⁻¹ := by
  have : Nonempty I := ⟨i⟩
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : (Fintype.card I : ℝ) * τ (unit φ i i) = 1 := by
    calc
      _ = ∑ j, τ (unit φ j j) := by
        simp only [← unit_trace_eq φ τ hτ i, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
      _ = τ 1 := by rw [← map_sum, unit_sum]
      _ = 1 := h1
  apply mul_left_cancel₀ hc
  rw [he, mul_inv_cancel₀ hc]
def signProjection (i₀ : I) (σ : I → Bool) : A :=
  (Fintype.card I : ℝ)⁻¹ • (column φ i₀ σ * star (column φ i₀ σ))
lemma signProjection_star (i₀ : I) (σ : I → Bool) :
    star (signProjection φ i₀ σ) = signProjection φ i₀ σ := by
  simp [signProjection]
lemma signProjection_idem (i₀ : I) (σ : I → Bool) :
    signProjection φ i₀ σ * signProjection φ i₀ σ = signProjection φ i₀ σ := by
  have : Nonempty I := ⟨i₀⟩
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : (column φ i₀ σ * star (column φ i₀ σ)) *
      (column φ i₀ σ * star (column φ i₀ σ)) =
      (Fintype.card I : ℝ) • (column φ i₀ σ * star (column φ i₀ σ)) := by
    rw [mul_assoc, ← mul_assoc (star _), column_inner, smul_mul_assoc,
      mul_smul_comm, ← mul_assoc, column_right]
  simp only [signProjection, smul_mul_assoc, mul_smul_comm, he, smul_smul]
  congr 1
  field_simp
lemma isStarProjection_signProjection (i₀ : I) (σ : I → Bool) :
    IsStarProjection (signProjection φ i₀ σ) :=
  ⟨signProjection_idem φ i₀ σ, signProjection_star φ i₀ σ⟩
include hτ in
lemma signProjection_trace (h1 : τ 1 = 1) (i₀ : I) (σ : I → Bool) :
    τ (signProjection φ i₀ σ) = (Fintype.card I : ℝ)⁻¹ := by
  have : Nonempty I := ⟨i₀⟩
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [signProjection, map_smul, smul_eq_mul, hτ, column_inner, map_smul,
    smul_eq_mul, unit_trace φ τ hτ h1]
  field_simp
include hτ in
lemma block_traceSquare (i₀ i j : I) (x : A) :
    traceSquare τ (unit φ i₀ i * x * unit φ j i₀) =
      τ (star x * unit φ i i * x * unit φ j j) := by
  have he : star (unit φ i₀ i * x * unit φ j i₀) *
      (unit φ i₀ i * x * unit φ j i₀) =
      unit φ i₀ j * (star x * unit φ i i * x * unit φ j i₀) := by
    simp only [star_mul, unit_star, mul_assoc]
    rw [← mul_assoc (unit φ i i₀), unit_mul, if_pos rfl]
  rw [traceSquare, he, hτ, mul_assoc (star x * unit φ i i * x), unit_mul, if_pos rfl]
include hτ in
lemma sum_block_traceSquare (i₀ : I) (x : A) :
    (∑ i, ∑ j, traceSquare τ (unit φ i₀ i * x * unit φ j i₀)) = traceSquare τ x := by
  simp_rw [block_traceSquare φ τ hτ]
  simp only [← map_sum, ← Finset.mul_sum, unit_sum, mul_one]
  rw [← Finset.sum_mul, ← Finset.mul_sum, unit_sum, mul_one]
  rfl
lemma column_left_star (i₀ : I) (σ : I → Bool) :
    unit φ i₀ i₀ * star (column φ i₀ σ) = star (column φ i₀ σ) := by
  simpa only [star_mul, unit_star] using congrArg star (column_right φ i₀ σ)
lemma column_compression_left (i₀ : I) (σ : I → Bool) (x : A) :
    unit φ i₀ i₀ * (star (column φ i₀ σ) * x * column φ i₀ σ) =
      star (column φ i₀ σ) * x * column φ i₀ σ := by
  rw [← mul_assoc, ← mul_assoc, column_left_star]
lemma column_compression_right (i₀ : I) (σ : I → Bool) (x : A) :
    (star (column φ i₀ σ) * x * column φ i₀ σ) * unit φ i₀ i₀ =
      star (column φ i₀ σ) * x * column φ i₀ σ := by
  rw [mul_assoc _ (column _ _ _), column_right]
include hτ in
lemma column_outer_traceSquare (i₀ : I) (σ : I → Bool) (z : A)
    (hzl : unit φ i₀ i₀ * z = z) (hzr : z * unit φ i₀ i₀ = z) :
    traceSquare τ (column φ i₀ σ * z * star (column φ i₀ σ)) =
      (Fintype.card I : ℝ)^2 * traceSquare τ z := by
  have he : star (column φ i₀ σ * z * star (column φ i₀ σ)) *
      (column φ i₀ σ * z * star (column φ i₀ σ)) =
      (Fintype.card I : ℝ) •
        (column φ i₀ σ * (star z * z) * star (column φ i₀ σ)) := by
    simp only [star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star (column φ i₀ σ)), column_inner, smul_mul_assoc,
      ← mul_assoc (unit φ i₀ i₀), hzl, mul_smul_comm, mul_smul_comm]
  rw [traceSquare, he, map_smul, smul_eq_mul,
    trace_rotate τ hτ, mul_assoc, column_inner, mul_smul_comm, map_smul,
    smul_eq_mul, mul_assoc (star z), hzr, traceSquare, pow_two]
  ring
include hτ in
lemma signProjection_compression_traceSquare (i₀ : I) (σ : I → Bool) (x : A) :
    traceSquare τ (signProjection φ i₀ σ * x * signProjection φ i₀ σ) =
      (Fintype.card I : ℝ)⁻¹^2 *
        traceSquare τ (star (column φ i₀ σ) * x * column φ i₀ σ) := by
  have : Nonempty I := ⟨i₀⟩
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : signProjection φ i₀ σ * x * signProjection φ i₀ σ =
      (Fintype.card I : ℝ)⁻¹^2 •
        (column φ i₀ σ * (star (column φ i₀ σ) * x * column φ i₀ σ) *
          star (column φ i₀ σ)) := by
    simp only [signProjection, smul_mul_assoc, mul_smul_comm, smul_smul,
      pow_two, mul_assoc]
  rw [he, traceSquare_smul, column_outer_traceSquare φ τ hτ _ _ _
    (column_compression_left φ i₀ σ x) (column_compression_right φ i₀ σ x)]
  field_simp
def expectation (x : A) : A :=
  (Fintype.card I : ℝ)⁻¹ • ∑ i, ∑ j, unit φ i j * x * unit φ j i
lemma expectation_left (x : A) (k l : I) :
    unit φ k l * expectation φ x =
      (Fintype.card I : ℝ)⁻¹ • ∑ j, unit φ k j * x * unit φ j l := by
  rw [expectation, mul_smul_comm, Finset.mul_sum]
  simp only [Finset.mul_sum, ← mul_assoc, unit_mul]
  rw [Finset.sum_eq_single l]
  · simp only [ite_true]
  · intro i hi hil
    simp [Ne.symm hil]
  · simp
lemma expectation_right (x : A) (k l : I) :
    expectation φ x * unit φ k l =
      (Fintype.card I : ℝ)⁻¹ • ∑ j, unit φ k j * x * unit φ j l := by
  rw [expectation, smul_mul_assoc, Finset.sum_mul]
  simp only [Finset.sum_mul, mul_assoc, unit_mul]
  rw [Finset.sum_eq_single k]
  · simp only [ite_true, ← mul_assoc]
  · intro i hi hik
    simp [hik]
  · simp
lemma expectation_commutes (x : A) (k l : I) :
    unit φ k l * expectation φ x = expectation φ x * unit φ k l := by
  rw [expectation_left, expectation_right]
lemma expectation_star (x : A) : star (expectation φ x) = expectation φ (star x) := by
  simp only [expectation, star_smul, star_trivial,
    star_sum, star_mul, unit_star, mul_assoc]
include hτ in
lemma unit_mul_trace (w : A) (hw : ∀ i j, unit φ i j * w = w * unit φ i j) (i₀ : I) :
    τ (unit φ i₀ i₀ * w) = (Fintype.card I : ℝ)⁻¹ * τ w := by
  have : Nonempty I := ⟨i₀⟩
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he (i j : I) : τ (unit φ i i * w) = τ (unit φ j j * w) := by
    have h := hτ (unit φ i j) (unit φ j i * w)
    rw [← mul_assoc, unit_mul, if_pos rfl, mul_assoc, ← hw,
      ← mul_assoc, unit_mul, if_pos rfl] at h
    exact h
  have hs : (Fintype.card I : ℝ) * τ (unit φ i₀ i₀ * w) = τ w := by
    calc
      _ = ∑ i, τ (unit φ i i * w) := by
        simp only [← he i₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = τ ((∑ i, unit φ i i) * w) := by rw [Finset.sum_mul, map_sum]
      _ = τ w := by rw [unit_sum, one_mul]
  apply mul_left_cancel₀ hc
  rw [hs, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
lemma expectation_star_commutes (x : A) (i j : I) :
    unit φ i j * star (expectation φ x) = star (expectation φ x) * unit φ i j := by
  rw [expectation_star]
  exact expectation_commutes φ (star x) i j
include hτ in
lemma diagonal_traceSquare (i₀ : I) (x : A) :
    traceSquare τ (∑ i, unit φ i₀ i * x * unit φ i i₀) =
      (Fintype.card I : ℝ) * traceSquare τ (expectation φ x) := by
  have : Nonempty I := ⟨i₀⟩
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : (∑ i, unit φ i₀ i * x * unit φ i i₀) =
      (Fintype.card I : ℝ) • (unit φ i₀ i₀ * expectation φ x) := by
    rw [expectation_left, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hw : ∀ i j, unit φ i j * (star (expectation φ x) * expectation φ x) =
      (star (expectation φ x) * expectation φ x) * unit φ i j := by
    intro i j
    rw [← mul_assoc, expectation_star_commutes, mul_assoc, expectation_commutes,
      ← mul_assoc]
  have ht : traceSquare τ (unit φ i₀ i₀ * expectation φ x) =
      (Fintype.card I : ℝ)⁻¹ * traceSquare τ (expectation φ x) := by
    rw [traceSquare, star_mul, unit_star, mul_assoc,
      ← mul_assoc (unit φ i₀ i₀), unit_mul, if_pos rfl,
      ← mul_assoc, ← expectation_star_commutes, mul_assoc, unit_mul_trace φ τ hτ _ hw]
    rfl
  rw [he, traceSquare_smul, ht]
  field_simp
end MatrixAlgebra
section CompressionBound
open Matrix
variable {A I H : Type*} [CStarAlgebra A] [Fintype I] [LinearOrder I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (φ : Matrix I I ℂ →⋆ₐ[ℂ] A) (τ : A →ₗ[ℝ] ℝ)
  (hτ : ∀ a b : A, τ (a*b) = τ (b*a))
  (v : A →ₗ[ℝ] H) (hv : ∀ a, ‖v a‖^2 = traceSquare τ a)
lemma matrixSignSum_vector (i₀ : I) (x : A) (σ : I → Bool) :
    matrixSignSum (fun i j => v (unit φ i₀ i * x * unit φ j i₀)) σ =
      v (star (column φ i₀ σ) * x * column φ i₀ σ) := by
  rw [column_sandwich]
  simp only [matrixSignSum, map_sum, map_smul]
include hτ hv in
theorem exists_signProjection_bound (i₀ : I) (x : A) :
    ∃ σ : I → Bool,
      traceSquare τ (signProjection φ i₀ σ * x * signProjection φ i₀ σ) ≤
        (Fintype.card I : ℝ)⁻¹ * traceSquare τ (expectation φ x) +
        2 * (Fintype.card I : ℝ)⁻¹^2 * traceSquare τ x := by
  have : Nonempty I := ⟨i₀⟩
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨σ, hσ⟩ := exists_matrix_sign_bound
    (fun i j => v (unit φ i₀ i * x * unit φ j i₀))
  rw [matrixSignSum_vector, ← map_sum, hv, hv, diagonal_traceSquare φ τ hτ] at hσ
  simp_rw [hv] at hσ
  rw [sum_block_traceSquare φ τ hτ] at hσ
  refine ⟨σ, ?_⟩
  rw [signProjection_compression_traceSquare φ τ hτ]
  calc
    _ ≤ (Fintype.card I : ℝ)⁻¹^2 *
        ((Fintype.card I : ℝ) * traceSquare τ (expectation φ x) + 2 * traceSquare τ x) :=
      mul_le_mul_of_nonneg_left hσ (sq_nonneg _)
    _ = _ := by field_simp
end CompressionBound
section FiniteFamily
open Matrix
variable {A I J H : Type*} [CStarAlgebra A] [Fintype I] [LinearOrder I]
  [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (φ : Matrix I I ℂ →⋆ₐ[ℂ] A) (τ : A →ₗ[ℝ] ℝ)
  (hτ : ∀ a b : A, τ (a*b) = τ (b*a))
  (v : A →ₗ[ℝ] H) (hv : ∀ a, ‖v a‖^2 = traceSquare τ a)
def familyVector : (J → A) →ₗ[ℝ] PiLp 2 (fun _ : J => H) :=
  (WithLp.linearEquiv 2 ℝ (J → H)).symm.toLinearMap.comp
    (LinearMap.pi (fun j => v.comp (LinearMap.proj j)))
omit [Fintype J] in
@[simp] lemma familyVector_apply (x : J → A) (j : J) :
    (familyVector v x).ofLp j = v (x j) := rfl
def familyTrace : (J → A) →ₗ[ℝ] ℝ := ∑ j, τ.comp (LinearMap.proj j)
@[simp] lemma familyTrace_apply (x : J → A) : familyTrace τ x = ∑ j, τ (x j) := by
  simp [familyTrace]
include hτ in
lemma familyTrace_tracial (x y : J → A) :
    familyTrace τ (x*y) = familyTrace τ (y*x) := by
  simp only [familyTrace_apply, Pi.mul_apply, hτ]
include hv in
lemma familyVector_norm_sq (x : J → A) :
    ‖familyVector v x‖^2 = traceSquare (familyTrace τ) x := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [familyVector_apply, hv, traceSquare, familyTrace_apply,
    Pi.mul_apply, Pi.star_apply]
def familyHom : Matrix I I ℂ →⋆ₐ[ℂ] (J → A) :=
  ({ Pi.constAlgHom ℂ J A with map_star' := fun _ => rfl } : A →⋆ₐ[ℂ] (J → A)).comp φ
omit [Fintype J] in
@[simp] lemma familyHom_apply (a : Matrix I I ℂ) (j : J) : familyHom φ a j = φ a := rfl
@[simp] lemma unit_family (i j : I) (t : J) : unit (familyHom (J := J) φ) i j t = unit φ i j := rfl
@[simp] lemma column_family (i₀ : I) (σ : I → Bool) (t : J) :
    column (familyHom (J := J) φ) i₀ σ t = column φ i₀ σ := by
  simp [column]
@[simp] lemma signProjection_family (i₀ : I) (σ : I → Bool) (t : J) :
    signProjection (familyHom (J := J) φ) i₀ σ t = signProjection φ i₀ σ := by
  simp only [signProjection, Pi.smul_apply, Pi.mul_apply, Pi.star_apply, column_family]
@[simp] lemma expectation_family (x : J → A) (t : J) :
    expectation (familyHom (J := J) φ) x t = expectation φ (x t) := by
  simp only [expectation, Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, unit_family]
include hτ hv in
theorem exists_signProjection_family_bound (i₀ : I) (x : J → A) :
    ∃ σ : I → Bool,
      (∑ j, traceSquare τ (signProjection φ i₀ σ * x j * signProjection φ i₀ σ)) ≤
        (Fintype.card I : ℝ)⁻¹ * (∑ j, traceSquare τ (expectation φ (x j))) +
        2 * (Fintype.card I : ℝ)⁻¹^2 * ∑ j, traceSquare τ (x j) := by
  obtain ⟨σ, hσ⟩ := exists_signProjection_bound (familyHom (J := J) φ) (familyTrace τ)
    (familyTrace_tracial τ hτ) (familyVector v) (familyVector_norm_sq τ v hv) i₀ x
  refine ⟨σ, ?_⟩
  simpa only [traceSquare, familyTrace_apply, Pi.mul_apply, Pi.star_apply,
    signProjection_family, expectation_family] using hσ
end FiniteFamily
section ActualGNS
open scoped ComplexOrder
open UniformSpace
variable {A I J : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Fintype I] [LinearOrder I] [Fintype J]
variable (τ : A →ₚ[ℂ] ℂ)
def realTrace : A →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp (τ.toLinearMap.restrictScalars ℝ)
omit [StarOrderedRing A] in
@[simp] lemma realTrace_apply (a : A) : realTrace τ a = (τ a).re := rfl
def vector : A →ₗ[ℝ] τ.GNS :=
  ((Completion.toComplL : τ.PreGNS →L[ℂ] τ.GNS).toLinearMap.comp
    τ.toPreGNS.toLinearMap).restrictScalars ℝ
@[simp] lemma vector_apply (a : A) : vector τ a = (τ.toPreGNS a : τ.GNS) := rfl
lemma vector_norm_sq (a : A) : ‖vector τ a‖^2 = traceSquare (realTrace τ) a := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [vector_apply, Completion.inner_coe, PositiveLinearMap.preGNS_inner_def,
    PositiveLinearMap.ofPreGNS_toPreGNS, traceSquare, realTrace_apply]
  rfl
variable (φ : Matrix I I ℂ →⋆ₐ[ℂ] A)
omit [PartialOrder A] [StarOrderedRing A] in
lemma real_smul_mem_range (r : ℝ) {a : A} (ha : a ∈ φ.range) : r • a ∈ φ.range := by
  obtain ⟨b, rfl⟩ := ha
  exact ⟨r • b, φ.toLinearMap.map_smul_of_tower r b⟩
omit [PartialOrder A] [StarOrderedRing A] in
lemma signProjection_mem_range (i₀ : I) (σ : I → Bool) :
    signProjection φ i₀ σ ∈ φ.range := by
  have hu (i j : I) : unit φ i j ∈ φ.range := ⟨_, rfl⟩
  have hc : column φ i₀ σ ∈ φ.range :=
    Subalgebra.sum_mem _ (fun i _ => real_smul_mem_range φ _ (hu i i₀))
  have hcs : star (column φ i₀ σ) ∈ φ.range := φ.range.star_mem' hc
  exact real_smul_mem_range φ _ (φ.range.mul_mem hc hcs)
theorem exists_rankOne_finite_test (hτ : ∀ a b : A, τ (a*b) = τ (b*a))
    (hone : τ 1 = 1) (i₀ : I) (x : J → A) :
    ∃ q : A, q ∈ φ.range ∧ IsStarProjection q ∧
      (τ q).re = (Fintype.card I : ℝ)⁻¹ ∧
      (∑ j, ‖vector τ (q * x j * q)‖^2) ≤
        (Fintype.card I : ℝ)⁻¹ * (∑ j, ‖vector τ (expectation φ (x j))‖^2) +
        2 * (Fintype.card I : ℝ)⁻¹^2 * (∑ j, ‖vector τ (x j)‖^2) := by
  let : InnerProductSpace ℝ τ.GNS := InnerProductSpace.complexToReal
  have hr : ∀ a b : A, realTrace τ (a*b) = realTrace τ (b*a) :=
    fun a b => congrArg Complex.re (hτ a b)
  obtain ⟨σ, hσ⟩ := exists_signProjection_family_bound φ (realTrace τ) hr
    (vector τ) (vector_norm_sq τ) i₀ x
  refine ⟨signProjection φ i₀ σ, signProjection_mem_range φ i₀ σ,
    isStarProjection_signProjection φ i₀ σ, ?_, ?_⟩
  · exact signProjection_trace φ (realTrace τ) hr (by simp [hone]) i₀ σ
  · simpa only [vector_norm_sq] using hσ
end ActualGNS
end Kadison.FiniteTest
end
end
end
end OAI
-- ConvexIsometryFix
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace
namespace Kadison.ConvexIsometry
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem exists_fixed (K : Set H) (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) :
    ∃ z∈K, ∀ U : H →ₗᵢ[ℂ] H, (∀ x∈K, U x∈K) → U z=z := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  obtain ⟨z,hz,hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv (0:H)
  refine ⟨z,hz,?_⟩
  intro U hUK
  have huz := hUK z hz
  have hmin' : ‖(0:H)-U z‖=⨅ w : K, ‖(0:H)-(w:H)‖ := by
    simpa only [zero_sub,norm_neg,U.norm_map] using hmin
  have ha := (norm_eq_iInf_iff_real_inner_le_zero hconv hz).mp hmin (U z) huz
  have hb := (norm_eq_iInf_iff_real_inner_le_zero hconv huz).mp hmin' z hz
  have hc : ‖U z-z‖^2=‖U z‖^2-2*inner ℝ (U z) z+‖z‖^2 := norm_sub_sq_real _ _
  simp only [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at ha hb
  have he : inner ℝ z (U z)=inner ℝ (U z) z := real_inner_comm _ _
  rw [he] at ha
  have hd : ‖U z-z‖=0 := by nlinarith [norm_nonneg (U z-z)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hd)
omit [CompleteSpace H] in
lemma maps_closedConvexHull (U : H →ₗᵢ[ℂ] H) (S : Set H)
    (hU : ∀ x∈S, U x∈S) :
    ∀ x∈closedConvexHull ℝ S, U x∈closedConvexHull ℝ S := by
  have hconv : Convex ℝ (U ⁻¹' closedConvexHull ℝ S) :=
    convex_closedConvexHull.linear_preimage (U.toLinearMap.restrictScalars ℝ)
  have hcl : IsClosed (U ⁻¹' closedConvexHull ℝ S) :=
    isClosed_closedConvexHull.preimage U.continuous
  exact closedConvexHull_min (fun x hx => subset_closedConvexHull (hU x hx)) hconv hcl
end Kadison.ConvexIsometry
end
end
end
end OAI
-- NormalRelativeCommutant
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder
namespace Kadison.NormalRelativeCommutant
open TracialGNS NormalGNS
variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [CStarAlgebra D]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
  (hτ : ∀ a b : M, τ (a*b)=τ (b*a)) (π : D →⋆ₐ[ℂ] M)
def liftedUnitary (u : unitary D) : unitary M := ⟨π (u:D), Unitary.map_mem π u.property⟩
def orbit (a : M) : Set τ.GNS :=
  Set.range (fun u : unitary D => algebraVector τ (π (u:D)*a*star (π (u:D))))
lemma orbit_self (a : M) : algebraVector τ a∈orbit M τ π a := by
  refine ⟨1,?_⟩
  simp
lemma conjugation_orbit (a : M) (u : unitary D) :
    ∀ x∈orbit M τ π a, conjugation τ hτ (liftedUnitary M π u) x∈orbit M τ π a := by
  rintro x ⟨v,rfl⟩
  refine ⟨u*v,?_⟩
  simp only [algebraVector_apply,conjugation_coe,liftedUnitary,Submonoid.coe_mul,
    map_mul,star_mul,mul_assoc]
lemma vector_injective (hfaith : ∀ a : M, τ (star a*a)=0 → a=0) :
    Function.Injective (algebraVector τ) := by
  intro a b hab
  apply sub_eq_zero.mp
  apply hfaith
  have hv : algebraVector τ (a-b)=0 := by rw [map_sub,hab,sub_self]
  rw [←inner_algebraVector,hv,inner_zero_left]
lemma vector_unitball_convex :
    Convex ℝ {x : τ.GNS | ∃ a : M, ‖a‖≤1 ∧ algebraVector τ a=x} := by
  have hh := (convex_closedBall (0:M) 1).linear_image ((algebraVector τ).restrictScalars ℝ)
  simpa only [Metric.closedBall,dist_zero_right,LinearMap.coe_restrictScalars,Set.mem_ofPred_eq,
    Set.image,exists_prop] using hh
lemma hull_bounded (hnormal : BoundedWOTContinuous M τ) (a : M) (ha : ‖a‖≤1) :
    closedConvexHull ℝ (orbit M τ π a) ⊆
      {x : τ.GNS | ∃ b : M, ‖b‖≤1 ∧ algebraVector τ b=x} := by
  apply closedConvexHull_min _ (vector_unitball_convex M τ) (vector_unitball_isClosed M τ hnormal)
  rintro x ⟨u,rfl⟩
  refine ⟨π (u:D)*a*star (π (u:D)),?_,rfl⟩
  have hn : ‖π (u:D)*a*star (π (u:D))‖=‖a‖ := by
    exact (CStarRing.norm_mul_coe_unitary _ (star (liftedUnitary M π u))).trans
      (CStarRing.norm_coe_unitary_mul (liftedUnitary M π u) a)
  rwa [hn]
include hτ in
lemma hull_trace (a : M) :
    ∀ x∈closedConvexHull ℝ (orbit M τ π a), inner ℂ (vacuum τ) x=τ a := by
  apply closedConvexHull_min
  · rintro x ⟨u,rfl⟩
    change inner ℂ (vacuum τ) (algebraVector τ (π (u:D)*a*star (π (u:D))))=τ a
    rw [inner_vacuum_algebraVector,hτ,←mul_assoc]
    have hu : star (π (u:D))*π (u:D)=1 := (liftedUnitary M π u).property.1
    rw [hu,one_mul]
  · exact (convex_singleton (τ a)).linear_preimage ((innerSL ℂ (vacuum τ)).toLinearMap.restrictScalars ℝ)
  · exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
lemma commutes_of_fixed (b : M) (hfaith : ∀ a : M, τ (star a*a)=0 → a=0)
    (hfix : ∀ u : unitary D,
      conjugation τ hτ (liftedUnitary M π u) (algebraVector τ b)=algebraVector τ b) :
    ∀ a : D, π a*b=b*π a := by
  have hu (u : unitary D) : π (u:D)*b=b*π (u:D) := by
    have hh0 := hfix u
    rw [algebraVector_apply,conjugation_coe] at hh0
    have he : π (u:D)*b*star (π (u:D))=b := vector_injective M τ hfaith hh0
    have hh := congrArg (fun x : M => x*π (u:D)) he
    have hut : star (π (u:D))*π (u:D)=1 := (liftedUnitary M π u).property.1
    simpa only [mul_assoc,hut,mul_one] using hh
  intro a
  have ha : a∈Submodule.span ℂ (unitary D:Set D) := by rw [CStarAlgebra.span_unitary]; trivial
  induction ha using Submodule.span_induction with
  | mem a ha => exact hu ⟨a,ha⟩
  | zero => simp
  | add a b ha hb h1 h2 => simp only [map_add,add_mul,mul_add,h1,h2]
  | smul c a ha h1 => simp only [map_smul,smul_mul_assoc,mul_smul_comm,h1]
include hτ in
theorem scalar_mem_hull_contraction
    (hnormal : BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0) (hone : τ 1=1)
    (hirr : ∀ b : M, (∀ a : D, π a*b=b*π a) → ∃ c : ℂ, b=algebraMap ℂ M c)
    (a : M) (ha : ‖a‖≤1) :
    (τ a) • vacuum τ∈closedConvexHull ℝ (orbit M τ π a) := by
  obtain ⟨z,hz,hfix⟩ := ConvexIsometry.exists_fixed (closedConvexHull ℝ (orbit M τ π a))
    ⟨algebraVector τ a,subset_closedConvexHull (orbit_self M τ π a)⟩
    isClosed_closedConvexHull convex_closedConvexHull
  obtain ⟨b,_,hb⟩ := hull_bounded M τ π hnormal a ha hz
  have hf : ∀ u : unitary D,
      conjugation τ hτ (liftedUnitary M π u) (algebraVector τ b)=algebraVector τ b := by
    intro u
    rw [hb]
    exact hfix _ (ConvexIsometry.maps_closedConvexHull _ _ (conjugation_orbit M τ hτ π a u))
  obtain ⟨c,hc⟩ := hirr b (commutes_of_fixed M τ hτ π b hfaith hf)
  have htc : τ b=c := by rw [hc,Algebra.algebraMap_eq_smul_one,map_smul,hone,smul_eq_mul,mul_one]
  have hta : τ b=τ a := by rw [←inner_vacuum_algebraVector,hb]; exact hull_trace M τ hτ π a z hz
  have hz' : z=(τ a) • vacuum τ := by
    rw [←hb,hc,Algebra.algebraMap_eq_smul_one,map_smul,←hta,htc]
    rfl
  rwa [hz'] at hz
include hτ in
theorem scalar_distance_le
    (hnormal : BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0) (hone : τ 1=1)
    (hirr : ∀ b : M, (∀ a : D, π a*b=b*π a) → ∃ c : ℂ, b=algebraMap ℂ M c)
    (a : M) (ha : ‖a‖≤1) (c : ℝ)
    (hc : ∀ u : unitary D,
      ‖algebraVector τ (π (u:D)*a*star (π (u:D))-a)‖≤c) :
    ‖algebraVector τ (a-algebraMap ℂ M (τ a))‖≤c := by
  have hh : closedConvexHull ℝ (orbit M τ π a) ⊆
      Metric.closedBall (algebraVector τ a) c := by
    apply closedConvexHull_min _ (convex_closedBall _ _) Metric.isClosed_closedBall
    rintro x ⟨u,rfl⟩
    simpa only [Metric.mem_closedBall,dist_eq_norm,map_sub] using hc u
  have hm := hh (scalar_mem_hull_contraction M τ hτ π hnormal hfaith hone hirr a ha)
  rw [Metric.mem_closedBall,dist_comm,dist_eq_norm] at hm
  simpa only [map_sub,Algebra.algebraMap_eq_smul_one,map_smul,algebraVector_apply,vacuum] using hm
include hτ in
theorem exists_unitary_witness
    (hnormal : BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0) (hone : τ 1=1)
    (hirr : ∀ b : M, (∀ a : D, π a*b=b*π a) → ∃ c : ℂ, b=algebraMap ℂ M c)
    (a : M) (ha : ‖a‖≤1) :
    ∃ u : unitary D,
      ‖algebraVector τ (a-algebraMap ℂ M (τ a))‖≤
        2*‖algebraVector τ (π (u:D)*a*star (π (u:D))-a)‖ := by
  by_cases hz : ‖algebraVector τ (a-algebraMap ℂ M (τ a))‖=0
  · exact ⟨1,by rw [hz]; positivity⟩
  by_contra hn
  push Not at hn
  have hb : ∀ u : unitary D,
      ‖algebraVector τ (π (u:D)*a*star (π (u:D))-a)‖≤
        ‖algebraVector τ (a-algebraMap ℂ M (τ a))‖/2 := by
    intro u
    have hi := hn u
    linarith
  have hh := scalar_distance_le M τ hτ π hnormal hfaith hone hirr a ha _ hb
  have hp := (norm_nonneg (algebraVector τ (a-algebraMap ℂ M (τ a)))).lt_of_ne' hz
  linarith
end Kadison.NormalRelativeCommutant
end
end
end
end OAI
-- IrreducibleTowerAveraging
namespace OAI
noncomputable section
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator Topology
open Filter
namespace Kadison.IrreducibleTowerAveraging
open TracialGNS NormalGNS MatrixExpectation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
  (hτ : ∀ a b : M, τ (a*b)=τ (b*a))
variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  [∀ n, Nonempty (ι n)]
variable (stage : ∀ n, Matrix (ι n) (ι n) ℂ →⋆ₐ[ℂ] M)
variable (hmono : ∀ {n m : ℕ}, n ≤ m → (stage n).range ≤ (stage m).range)
def stageUnitaries : Submonoid (unitary M) where
  carrier := {u | ∃ n, (u:M) ∈ (stage n).range}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro u v ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨max n m, (stage (max n m)).range.mul_mem
      (hmono (Nat.le_max_left _ _) hn) (hmono (Nat.le_max_right _ _) hm)⟩
def orbit (a : M) : Set τ.GNS :=
  Set.range (fun u : stageUnitaries M stage hmono =>
    algebraVector τ ((u.val:M)*a*star (u.val:M)))
omit [∀ n, Nonempty (ι n)] in
lemma orbit_self (a : M) : algebraVector τ a ∈ orbit M τ stage hmono a := by
  refine ⟨1,?_⟩
  simp
omit [∀ n, Nonempty (ι n)] in
lemma conjugation_orbit (a : M) (u : stageUnitaries M stage hmono) :
    ∀ x∈orbit M τ stage hmono a,
      conjugation τ hτ u.val x∈orbit M τ stage hmono a := by
  rintro x ⟨v,rfl⟩
  refine ⟨u*v,?_⟩
  simp only [algebraVector_apply,conjugation_coe,Submonoid.coe_mul,
    star_mul,mul_assoc]
omit [∀ n, Nonempty (ι n)] in
lemma hull_bounded (hnormal : BoundedWOTContinuous M τ) (a : M) (ha : ‖a‖≤1) :
    closedConvexHull ℝ (orbit M τ stage hmono a) ⊆
      {x : τ.GNS | ∃ b : M, ‖b‖≤1 ∧ algebraVector τ b=x} := by
  apply closedConvexHull_min _ (NormalRelativeCommutant.vector_unitball_convex M τ)
    (vector_unitball_isClosed M τ hnormal)
  rintro x ⟨u,rfl⟩
  refine ⟨(u.val:M)*a*star (u.val:M),?_,rfl⟩
  have hn : ‖(u.val:M)*a*star (u.val:M)‖=‖a‖ := by
    exact (CStarRing.norm_mul_coe_unitary _ (star u.val)).trans
      (CStarRing.norm_coe_unitary_mul u.val a)
  rwa [hn]
include hτ in
omit [∀ n, Nonempty (ι n)] in
lemma hull_trace (a : M) :
    ∀ x∈closedConvexHull ℝ (orbit M τ stage hmono a), inner ℂ (vacuum τ) x=τ a := by
  apply closedConvexHull_min
  · rintro x ⟨u,rfl⟩
    change inner ℂ (vacuum τ) (algebraVector τ ((u.val:M)*a*star (u.val:M)))=τ a
    rw [inner_vacuum_algebraVector,hτ,←mul_assoc]
    rw [u.val.property.1,one_mul]
  · exact (convex_singleton (τ a)).linear_preimage
      ((innerSL ℂ (vacuum τ)).toLinearMap.restrictScalars ℝ)
  · exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
include hτ in
omit [∀ n, Nonempty (ι n)] in
theorem scalar_mem_hull
    (hnormal : BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0) (hone : τ 1=1)
    (hirr : ∀ b : M, (∀ n (x : Matrix (ι n) (ι n) ℂ), stage n x*b=b*stage n x) →
      ∃ c : ℂ, b=algebraMap ℂ M c)
    (a : M) (ha : ‖a‖≤1) :
    (τ a) • vacuum τ ∈ closedConvexHull ℝ (orbit M τ stage hmono a) := by
  obtain ⟨z,hz,hfix⟩ := ConvexIsometry.exists_fixed
    (closedConvexHull ℝ (orbit M τ stage hmono a))
    ⟨algebraVector τ a,subset_closedConvexHull (orbit_self M τ stage hmono a)⟩
    isClosed_closedConvexHull convex_closedConvexHull
  obtain ⟨b,_,hb⟩ := hull_bounded M τ stage hmono hnormal a ha hz
  have hcomm (n : ℕ) (x : Matrix (ι n) (ι n) ℂ) : stage n x*b=b*stage n x := by
    apply NormalRelativeCommutant.commutes_of_fixed M τ hτ (stage n) b hfaith _ x
    intro u
    let v : stageUnitaries M stage hmono :=
      ⟨NormalRelativeCommutant.liftedUnitary M (stage n) u, n, ⟨u,rfl⟩⟩
    rw [hb]
    exact hfix _ (ConvexIsometry.maps_closedConvexHull _ _
      (conjugation_orbit M τ hτ stage hmono a v))
  obtain ⟨c,hc⟩ := hirr b hcomm
  have htc : τ b=c := by
    rw [hc,Algebra.algebraMap_eq_smul_one,map_smul,hone,smul_eq_mul,mul_one]
  have hta : τ b=τ a := by
    rw [←inner_vacuum_algebraVector,hb]
    exact hull_trace M τ hτ stage hmono a z hz
  have hz' : z=(τ a) • vacuum τ := by
    rw [←hb,hc,Algebra.algebraMap_eq_smul_one,map_smul,←hta,htc]
    rfl
  rwa [hz'] at hz
section SingleStage
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Fintype I] [DecidableEq I] [Nonempty I]
variable (φ : Matrix I I ℂ →⋆ₐ[ℂ] A) (ρ : A →ₚ[ℂ] ℂ)
  (hρ : ∀ a b : A, ρ (a*b)=ρ (b*a))
include hρ in
omit [Nonempty I] in
lemma vector_expectation_conjugation (u : unitary A) (hu : (u:A)∈φ.range) (a : A) :
    algebraVector ρ (expectation φ ((u:A)*a*star (u:A)))=
      algebraVector ρ (expectation φ a) := by
  apply (algebraVector_dense ρ).eq_of_inner_left ℂ
  intro b
  rw [inner_symm φ ρ hρ,inner_symm φ ρ hρ,inner_algebraVector,inner_algebraVector]
  obtain ⟨v,hv⟩ := hu
  change φ v=(u:A) at hv
  have hc : (u:A)*expectation φ b=expectation φ b*(u:A) := by
    rw [←hv]
    exact commutes φ b v
  simp only [star_mul,star_star]
  have he : star (u:A)*expectation φ b*(u:A)=expectation φ b := by
    rw [mul_assoc,←hc,←mul_assoc,u.property.1,one_mul]
  calc
    _ = ρ ((u:A)*(star a*(star (u:A)*expectation φ b))) := by
      simp only [mul_assoc]
    _ = ρ ((star a*(star (u:A)*expectation φ b))*(u:A)) := hρ _ _
    _ = ρ (star a*(star (u:A)*expectation φ b*(u:A))) := by
      simp only [mul_assoc]
    _ = _ := by rw [he]
end SingleStage
def eventualFiber (a : M) : Set τ.GNS :=
  {v | ∃ b : M, algebraVector τ b=v ∧ ∀ᶠ n in atTop,
    algebraVector τ (expectation (stage n) b)=algebraVector τ (expectation (stage n) a)}
omit [∀ n, Nonempty (ι n)] in
lemma eventualFiber_convex (a : M) : Convex ℝ (eventualFiber M τ stage a) := by
  rintro x ⟨b,rfl,hb⟩ y ⟨c,rfl,hc⟩ r s _ _ hrs
  have hvec (t : ℝ) (d : M) :
      algebraVector τ (t • d) = t • algebraVector τ d := by
    rw [← Complex.coe_smul, (algebraVector τ).map_smul, Complex.coe_smul]
  have hexp (n : ℕ) (t : ℝ) (d : M) :
      expectation (stage n) (t • d) = t • expectation (stage n) d := by
    rw [← Complex.coe_smul, (expectation (stage n)).map_smul, Complex.coe_smul]
  refine ⟨r • b+s • c,?_,?_⟩
  · simp only [map_add, hvec]
  · filter_upwards [hb,hc] with n hn kn
    simp only [map_add, hexp, hvec, hn, kn, ←add_smul, hrs, one_smul]
include hτ in
omit [∀ n, Nonempty (ι n)] in
lemma orbit_subset_eventualFiber (a : M) :
    orbit M τ stage hmono a ⊆ eventualFiber M τ stage a := by
  rintro x ⟨u,rfl⟩
  refine ⟨(u.val:M)*a*star (u.val:M),rfl,?_⟩
  obtain ⟨N,hN⟩ := u.property
  filter_upwards [eventually_ge_atTop N] with n hn
  exact vector_expectation_conjugation (stage n) τ hτ u.val (hmono hn hN) a
include hτ hmono in
theorem expectation_tendsto
    (hnormal : BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0) (hone : τ 1=1)
    (hirr : ∀ b : M, (∀ n (x : Matrix (ι n) (ι n) ℂ), stage n x*b=b*stage n x) →
      ∃ c : ℂ, b=algebraMap ℂ M c)
    (a : M) (ha : ‖a‖≤1) :
    Tendsto (fun n => algebraVector τ (expectation (stage n) a)) atTop
      (𝓝 ((τ a) • vacuum τ)) := by
  have hh := scalar_mem_hull M τ hτ stage hmono hnormal hfaith hone hirr a ha
  rw [closedConvexHull_eq_closure_convexHull] at hh
  have hf : convexHull ℝ (orbit M τ stage hmono a) ⊆ eventualFiber M τ stage a :=
    convexHull_min (orbit_subset_eventualFiber M τ hτ stage hmono a)
      (eventualFiber_convex M τ stage a)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨v,hv,hd⟩ := Metric.mem_closure_iff.mp hh ε hε
  obtain ⟨b,hb,hba⟩ := hf hv
  filter_upwards [hba] with n hn
  rw [dist_comm] at hd
  have hvac : algebraVector τ ((τ a) • (1:M)) = (τ a) • vacuum τ :=
    (algebraVector τ).map_smul (τ a) 1
  have hsub : algebraVector τ (b-(τ a) • (1:M)) =
      algebraVector τ b - (τ a) • vacuum τ := by
    rw [(algebraVector τ).map_sub b ((τ a) • (1:M)), hvac]
  have hsmall : ‖algebraVector τ (b-(τ a) • (1:M))‖<ε := by
    simpa only [dist_eq_norm, hsub, hb] using hd
  have he : algebraVector τ (expectation (stage n) (b-(τ a) • (1:M)))=
      algebraVector τ (expectation (stage n) a)-(τ a) • vacuum τ := by
    have hexp : expectation (stage n) (b-(τ a) • (1:M)) =
        expectation (stage n) b - (τ a) • (1:M) :=
      ((expectation (stage n)).map_sub b ((τ a) • (1:M))).trans
        (congrArg (fun d : M => expectation (stage n) b - d)
          (fixes_scalar (stage n) (τ a)))
    have hvec : algebraVector τ (expectation (stage n) b - (τ a) • (1:M)) =
        algebraVector τ (expectation (stage n) b) - (τ a) • vacuum τ :=
      ((algebraVector τ).map_sub (expectation (stage n) b) ((τ a) • (1:M))).trans
        (congrArg (fun v : τ.GNS => algebraVector τ (expectation (stage n) b) - v) hvac)
    exact (congrArg (algebraVector τ) hexp).trans
      (hvec.trans (congrArg (fun v : τ.GNS => v - (τ a) • vacuum τ) hn))
  rw [dist_eq_norm,←he]
  exact (norm_vector_le (stage n) τ hτ _).trans_lt hsmall
include hτ hmono in
theorem expectation_tendsto_any
    (hnormal : BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0) (hone : τ 1=1)
    (hirr : ∀ b : M, (∀ n (x : Matrix (ι n) (ι n) ℂ), stage n x*b=b*stage n x) →
      ∃ c : ℂ, b=algebraMap ℂ M c)
    (a : M) :
    Tendsto (fun n => algebraVector τ (expectation (stage n) a)) atTop
      (𝓝 ((τ a) • vacuum τ)) := by
  let c : ℝ := ‖a‖+1
  have hc : 0<c := by dsimp [c]; positivity
  have hci : 0≤c⁻¹ := le_of_lt (inv_pos.mpr hc)
  have hb : ‖c⁻¹ • a‖≤1 := by
    rw [norm_smul,Real.norm_of_nonneg hci]
    exact (inv_mul_le_one₀ hc).mpr (by dsimp [c]; linarith)
  have h := expectation_tendsto M τ hτ stage hmono hnormal hfaith hone hirr
    (c⁻¹ • a) hb
  have h' := tendsto_const_nhds.smul h (c:=c)
  simpa only [LinearMap.map_smul_of_tower,PositiveLinearMap.map_smul_of_tower,
    ←smul_assoc,smul_smul,smul_eq_mul,mul_inv_cancel₀ (ne_of_gt hc),one_smul] using h'
end Kadison.IrreducibleTowerAveraging
end
end OAI
-- LocalQuantization
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder Topology BigOperators
open Filter
namespace Kadison.LocalQuantization
open TracialGNS
section Bridge
variable {A I : Type*} [CStarAlgebra A] [Fintype I] [DecidableEq I]
variable (φ : Matrix I I ℂ →⋆ₐ[ℂ] A)
lemma expectation_eq (x : A) :
    FiniteTest.expectation φ x=MatrixExpectation.expectation φ x := by
  rw [FiniteTest.expectation,MatrixExpectation.expectation_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp only [FiniteTest.unit]
  congr 1
  change Complex.ofReal ((Fintype.card I : ℝ)⁻¹)=(Fintype.card I : ℂ)⁻¹
  simp
variable [PartialOrder A] [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ)
lemma vector_eq (a : A) : FiniteTest.vector τ a=algebraVector τ a := rfl
end Bridge
section FiniteTests
variable {A J : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Fintype J]
variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A, τ (a*b)=τ (b*a)) (hone : τ 1=1)
variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, LinearOrder (ι n)]
  [∀ n, Nonempty (ι n)]
variable (stage : ∀ n, Matrix (ι n) (ι n) ℂ →⋆ₐ[ℂ] A)
include hτ hone in
theorem exists_small_projection
    (hgrow : Tendsto (fun n => (Fintype.card (ι n):ℝ)) atTop atTop)
    (x : J → A)
    (hx : ∀ j, Tendsto (fun n => algebraVector τ (MatrixExpectation.expectation (stage n) (x j)))
      atTop (𝓝 0))
    {ε η : ℝ} (hε : 0<ε) (hη : 0<η) :
    ∃ (n : ℕ) (q : A), q∈(stage n).range ∧ IsStarProjection q ∧
      0<(τ q).re ∧ (τ q).re<η ∧
      (∑ j, ‖algebraVector τ (q*x j*q)‖^2)<ε^2*(τ q).re := by
  have hinv : Tendsto (fun n => (Fintype.card (ι n):ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hgrow
  have hsum : Tendsto
      (fun n => ∑ j, ‖algebraVector τ (MatrixExpectation.expectation (stage n) (x j))‖^2)
      atTop (𝓝 0) := by
    simpa only [norm_zero,zero_pow (by omega : 2≠0),Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun j _ => (hx j).norm.pow 2)
  have herr : Tendsto
      (fun n => (∑ j, ‖algebraVector τ (MatrixExpectation.expectation (stage n) (x j))‖^2) +
        2*(Fintype.card (ι n):ℝ)⁻¹*(∑ j, ‖algebraVector τ (x j)‖^2)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul,add_zero] using
      hsum.add ((tendsto_const_nhds.mul hinv).mul_const (∑ j, ‖algebraVector τ (x j)‖^2))
  have hev := (hinv.eventually (gt_mem_nhds hη)).and
    (herr.eventually (gt_mem_nhds (sq_pos_of_pos hε)))
  obtain ⟨n,hn,herrn⟩ := hev.exists
  obtain ⟨q,hq,hproj,htrace,hbound⟩ :=
    FiniteTest.exists_rankOne_finite_test τ (stage n) hτ hone (Classical.arbitrary (ι n)) x
  simp only [vector_eq,expectation_eq] at hbound
  have hp : 0<(Fintype.card (ι n):ℝ)⁻¹ := by
    exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  refine ⟨n,q,hq,hproj,htrace ▸ hp,htrace ▸ hn,?_⟩
  rw [htrace]
  calc
    _ ≤ (Fintype.card (ι n):ℝ)⁻¹ *
        ((∑ j, ‖algebraVector τ (MatrixExpectation.expectation (stage n) (x j))‖^2) +
          2*(Fintype.card (ι n):ℝ)⁻¹*(∑ j, ‖algebraVector τ (x j)‖^2)) := by
      nlinarith [hbound]
    _ < (Fintype.card (ι n):ℝ)⁻¹*ε^2 := mul_lt_mul_of_pos_left herrn hp
    _ = _ := mul_comm _ _
end FiniteTests
section ActualGeometry
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype J]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
  (hτ : ∀ a b : M, τ (a*b)=τ (b*a))
variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, LinearOrder (ι n)]
  [∀ n, Nonempty (ι n)]
variable (stage : ∀ n, Matrix (ι n) (ι n) ℂ →⋆ₐ[ℂ] M)
variable (hmono : ∀ {n m : ℕ}, n ≤ m → (stage n).range ≤ (stage m).range)
include hτ hmono in
theorem exists_centered_compression
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0) (hone : τ 1=1)
    (hirr : ∀ b : M, (∀ n (x : Matrix (ι n) (ι n) ℂ), stage n x*b=b*stage n x) →
      ∃ c : ℂ, b=algebraMap ℂ M c)
    (hgrow : Tendsto (fun n => (Fintype.card (ι n):ℝ)) atTop atTop)
    (x : J → M) (hx : ∀ j, τ (x j)=0)
    {ε η : ℝ} (hε : 0<ε) (hη : 0<η) :
    ∃ (n : ℕ) (q : M), q∈(stage n).range ∧ IsStarProjection q ∧
      0<(τ q).re ∧ (τ q).re<η ∧
      (∑ j, ‖algebraVector τ (q*x j*q)‖^2)<ε^2*(τ q).re := by
  apply exists_small_projection τ hτ hone stage hgrow x _ hε hη
  intro j
  simpa only [hx,zero_smul] using
    IrreducibleTowerAveraging.expectation_tendsto_any M τ hτ stage hmono
      hnormal hfaith hone hirr (x j)
end ActualGeometry
end Kadison.LocalQuantization
end
end
end
end OAI
-- RelativeCornerQuantization
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology BigOperators
open Filter
namespace Kadison.RelativeCornerQuantization
open TracialL2 CornerPolarTransfer
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
  (hτ : ∀ a b : M, τ (a*b)=τ (b*a))
include hτ in
theorem exists_polar_cut (p q : M) (hp : IsStarProjection p) (hq : IsStarProjection q)
    {c t : ℝ} (hc : 0 ≤ c) (hct : c*c*t=1) :
    ∃ f : M, IsStarProjection f ∧ f ≤ p ∧ (τ f).re ≤ (τ q).re ∧
      (τ q).re-(τ f).re ≤ (c^2*norm τ (q*(p-t • (1:M))*q))^2 ∧
      (∀ y : M, p*y=y → y*p=y → norm τ (f*y*f) ≤ 
        c^2*norm τ (q*y*q)+(1+c)*‖y‖*c^2*norm τ (q*(p-t • (1:M))*q)) ∧
      (∀ N : VonNeumannAlgebra H, (p : H →L[ℂ] H)∈N → (q : H →L[ℂ] H)∈N →
        (f : H →L[ℂ] H)∈N) := by
  let b : M := c • (p*q)
  have hpb : p*b=b := by dsimp [b]; rw [mul_smul_comm,←mul_assoc,hp.isIdempotentElem.eq]
  have hbq : b*q=b := by dsimp [b]; rw [smul_mul_assoc,mul_assoc,hq.isIdempotentElem.eq]
  obtain ⟨v,hva,hr,hf,hra,hvn,hvN,hleft,hright⟩ := exists_polar_data M b
  have hrq : star v*v ≤ q := hright q hq hbq
  have haq : CFC.abs b*q=CFC.abs b := by
    apply Subtype.ext
    change ((CFC.abs b : M) : H →L[ℂ] H)*(q : H →L[ℂ] H)=((CFC.abs b : M) : H →L[ℂ] H)
    rw [←abs_coe M]
    exact Polar.abs_mul_of_mul _ _ (congrArg (fun a : M => (a : H →L[ℂ] H)) hbq)
  have hdef : norm τ (v-b) ≤ c^2*norm τ (q*(p-t • (1:M))*q) := by
    have h := defect_bound τ hq hr hrq (CFC.abs_nonneg b) hra haq rfl
    rw [hva,CFC.abs_mul_abs] at h
    exact h.trans_eq (norm_scaled_projection_defect τ hp hq hct)
  have hker : (τ q).re-(τ (star v*v)).re ≤ (c^2*norm τ (q*(p-t • (1:M))*q))^2 := by
    have h := trace_kernel_bound τ hq hr (CFC.abs_nonneg b) hra haq
    rw [CFC.abs_mul_abs,norm_scaled_projection_defect τ hp hq hct] at h
    exact h
  have htr : τ (star v*v)=τ (v*star v) := hτ _ _
  have hbn : ‖b‖ ≤ c := by
    dsimp [b]
    rw [_root_.norm_smul,Real.norm_of_nonneg hc]
    have hpqn : ‖p*q‖ ≤ 1 := (_root_.norm_mul_le _ _).trans
      ((mul_le_mul (hp.norm_le p) (hq.norm_le q) (_root_.norm_nonneg _) (by norm_num)).trans_eq
        (one_mul (1:ℝ)))
    exact mul_le_of_le_one_right hc hpqn
  refine ⟨v*star v,hf,hleft p hp hpb,?_,by simpa only [htr] using hker,?_,?_⟩
  · have h := (τ.monotone hrq).1
    change (τ (star v*v)).re ≤ (τ q).re at h
    simpa only [htr] using h
  · intro y hpy hyp
    calc
      _ ≤ c^2*norm τ (q*y*q)+(1+‖b‖)*‖y‖*norm τ (v-b) :=
        compressed_scalar_polar τ hτ hp hq hpy hyp rfl hvn
      _ ≤ c^2*norm τ (q*y*q)+(1+c)*‖y‖*(c^2*norm τ (q*(p-t • (1:M))*q)) := by
        apply add_le_add le_rfl
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (add_le_add le_rfl hbn) (_root_.norm_nonneg y))
          hdef (norm_nonneg τ _) (mul_nonneg (by positivity) (_root_.norm_nonneg y))
      _=_ := by rw [mul_assoc ((1+c)*‖y‖)]
  · intro N hpN hqN
    have hbN : (b : H →L[ℂ] H)∈N := by
      change ((c:ℂ) • ((p : H →L[ℂ] H)*(q : H →L[ℂ] H)))∈N
      exact N.toStarSubalgebra.smul_mem (N.mul_mem hpN hqN) _
    exact N.mul_mem (hvN N hbN) (N.star_mem' (hvN N hbN))
section Quantization
variable {J : Type*} [Fintype J]
variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, LinearOrder (ι n)]
  [∀ n, Nonempty (ι n)]
variable (stage : ∀ n, Matrix (ι n) (ι n) ℂ →⋆ₐ[ℂ] M)
variable (hmono : ∀ {n m : ℕ}, n ≤ m → (stage n).range ≤ (stage m).range)
include hτ hmono in
theorem exists_relative_centered_compression
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M, τ (star a*a)=0 → a=0) (hone : τ 1=1)
    (hirr : ∀ b : M, (∀ n (x : Matrix (ι n) (ι n) ℂ), stage n x*b=b*stage n x) →
      ∃ c : ℂ, b=algebraMap ℂ M c)
    (hgrow : Tendsto (fun n => (Fintype.card (ι n):ℝ)) atTop atTop)
    (N : VonNeumannAlgebra H)
    (hstage : ∀ n a, (stage n a : H →L[ℂ] H)∈N)
    (p : M) (hpN : (p : H →L[ℂ] H)∈N) (hp : IsStarProjection p)
    (hpt : 0<(τ p).re)
    (x : J → M) (hx : ∀ j, τ (x j)=0) (hpx : ∀ j,p*x j=x j) (hxp : ∀ j,x j*p=x j)
    {ε η : ℝ} (hε : 0<ε) (hη : 0<η) :
    ∃ f : M, (f : H →L[ℂ] H)∈N ∧ IsStarProjection f ∧ f ≤ p ∧
      0<(τ f).re ∧ (τ f).re<η ∧ ∀ j, norm τ (f*x j*f)^2<ε^2*(τ f).re := by
  classical
  let t : ℝ := (τ p).re
  have ht : 0<t := hpt
  let c : ℝ := (Real.sqrt t)⁻¹
  have hc : 0<c := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  have hct : c*c*t=1 := by
    dsimp [c]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr ht)]
    nlinarith only [Real.sq_sqrt ht.le]
  let B : ℝ := ∑ j, ‖x j‖
  have hB : 0 ≤ B := Finset.sum_nonneg (fun j _ => _root_.norm_nonneg (x j))
  have hxB (j : J) : ‖x j‖ ≤ B :=
    Finset.single_le_sum (fun i _ => _root_.norm_nonneg (x i)) (Finset.mem_univ j)
  let K : ℝ := c^2+(1+c)*B*c^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let δ : ℝ := min (1/(2*(c^2+1))) (ε/(2*(K+1)))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδc : c^2*δ ≤ 1/2 := by
    have h := (le_div_iff₀ (by positivity : 0<2*(c^2+1))).mp (min_le_left
      (1/(2*(c^2+1))) (ε/(2*(K+1))))
    change δ*(2*(c^2+1)) ≤ 1 at h
    nlinarith only [h,hδ]
  have hδK : K*δ ≤ ε/2 := by
    have h := (le_div_iff₀ (by positivity : 0<2*(K+1))).mp (min_le_right
      (1/(2*(c^2+1))) (ε/(2*(K+1))))
    change δ*(2*(K+1)) ≤ ε at h
    nlinarith only [h,hδ]
  let z : Option J → M := fun j => match j with
    | none => p-t • (1:M)
    | some j => x j
  have htrace : τ p=(t:ℂ) := Complex.ext rfl (τ.map_nonneg hp.nonneg).2.symm
  have hz : ∀ j,τ (z j)=0 := by
    intro j
    cases j with
    | none => simp [z,map_sub,PositiveLinearMap.map_smul_of_tower,hone,htrace]
    | some j => exact hx j
  obtain ⟨n,q,hqstage,hq,hqt,hqη,hsum⟩ :=
    LocalQuantization.exists_centered_compression M τ hτ stage hmono hnormal hfaith hone hirr
      hgrow z hz hδ hη
  have hqN : (q : H →L[ℂ] H)∈N := by
    obtain ⟨a,rfl⟩ := hqstage
    exact hstage n a
  have hsum' : (∑ j, norm τ (q*z j*q)^2)<δ^2*(τ q).re := by
    simpa only [TracialGNS.algebraVector_apply,UniformSpace.Completion.norm_coe,TracialL2.norm] using hsum
  let s : ℝ := Real.sqrt (τ q).re
  have hs : 0<s := Real.sqrt_pos.mpr hqt
  have hs2 : s^2=(τ q).re := Real.sq_sqrt hqt.le
  have hsmall (j : Option J) : norm τ (q*z j*q) ≤ δ*s := by
    apply (sq_le_sq₀ (norm_nonneg τ _) (mul_nonneg hδ.le hs.le)).mp
    have hj : norm τ (q*z j*q)^2 ≤ ∑ i,norm τ (q*z i*q)^2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (norm τ (q*z i*q))) (Finset.mem_univ j)
    rw [mul_pow,hs2]
    exact hj.trans hsum'.le
  obtain ⟨f,hf,hfp,hfq,hker,hcomp,hN⟩ := exists_polar_cut M τ hτ p q hp hq hc.le hct
  have hd : c^2*norm τ (q*(p-t • (1:M))*q) ≤ s/2 := by
    calc
      _ ≤ c^2*(δ*s) := mul_le_mul_of_nonneg_left (hsmall none) (sq_nonneg c)
      _=(c^2*δ)*s := by ring
      _ ≤ (1/2)*s := mul_le_mul_of_nonneg_right hδc hs.le
      _=_ := by ring
  have hd2 : (c^2*norm τ (q*(p-t • (1:M))*q))^2 ≤ s^2/4 := by
    calc
      _ ≤ (s/2)^2 := (sq_le_sq₀ (mul_nonneg (sq_nonneg c) (norm_nonneg τ _)) (by positivity)).mpr hd
      _=_ := by ring
  have hqt4 : (τ q).re/4<(τ f).re := by
    rw [hs2] at hd2
    have hh := hker.trans hd2
    linarith only [hh,hqt]
  refine ⟨f,hN N hpN hqN,hf,hfp,lt_trans (by positivity) hqt4,hfq.trans_lt hqη,?_⟩
  intro j
  have hnorm : norm τ (f*x j*f) ≤ (ε/2)*s := by
    calc
      _ ≤ c^2*norm τ (q*x j*q)+(1+c)*‖x j‖*c^2*norm τ (q*(p-t • (1:M))*q) :=
        hcomp (x j) (hpx j) (hxp j)
      _ ≤ c^2*(δ*s)+(1+c)*B*c^2*(δ*s) := by
        gcongr
        · exact hsmall (some j)
        · exact norm_nonneg τ _
        · exact hxB j
        · exact hsmall none
      _=(K*δ)*s := by dsimp [K]; ring
      _ ≤ (ε/2)*s := mul_le_mul_of_nonneg_right hδK hs.le
  calc
    _ ≤ ((ε/2)*s)^2 := (sq_le_sq₀ (norm_nonneg τ _) (by positivity)).mpr hnorm
    _=ε^2*((τ q).re/4) := by rw [mul_pow,hs2]; ring
    _<ε^2*(τ f).re := mul_lt_mul_of_pos_left hqt4 (sq_pos_of_pos hε)
end Quantization
end Kadison.RelativeCornerQuantization
end
end
end
end OAI
-- FiniteWordPatchProducer
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder Topology
open Filter
namespace Kadison.FinitePatching
open Words
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M R : VonNeumannAlgebra H) (hRM : R ≤ M)
variable (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
variable {ι : ℕ → Type*} [∀ n,Fintype (ι n)] [∀ n,LinearOrder (ι n)]
  [∀ n,Nonempty (ι n)]
variable (stage : ∀ n,Matrix (ι n) (ι n) ℂ →⋆ₐ[ℂ] M)
variable (hmono : ∀ {n m : ℕ},n ≤ m → (stage n).range ≤ (stage m).range)
include hRM hτ hmono in
theorem exists_finite_word_patch {J K : Type*} [Fintype J] [Fintype K]
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (hone : τ 1=1)
    (hirr : ∀ b : M,(∀ n (a : Matrix (ι n) (ι n) ℂ),stage n a*b=b*stage n a) →
      ∃ c : ℂ,b=algebraMap ℂ M c)
    (hgrow : Tendsto (fun n => (Fintype.card (ι n):ℝ)) atTop atTop)
    (hstage : ∀ n a,(stage n a : H →L[ℂ] H)∈R)
    (hdiffuse : DiffuseProjection.HasNoMinimalProjections R)
    (x : J → M) (k : K → ℤ) (hk : ∀ i,k i≠0)
    (v : PartialUnitary M) (hvR : (v.support : H →L[ℂ] H)∈R)
    (hrest : 0<(τ (1-v.support)).re) (N : ℕ) {δ ζ : ℝ} (hδ : 0<δ) (hζ : 0<ζ) :
    ∃ w : PartialUnitary M, (w.val : H →L[ℂ] H)∈R ∧
      (w.support : H →L[ℂ] H)∈R ∧ w.support ≤ 1-v.support ∧
      v.support*w.support=0 ∧ 0<(τ w.support).re ∧ (τ w.support).re<ζ ∧
      (∀ i,‖τ (w.power (k i))‖ ≤ δ*(τ w.support).re) ∧
      (∀ (s : List (Letter J K)) (j : J),s.length ≤ N →
        TracialL2.norm τ (w.support*cornerCenter τ (1-v.support)
          (word x k v s*x j)*w.support)^2 ≤ δ^2*(τ w.support).re) ∧
      (∀ (s t : List (Letter J K)) (j : J) (i : K),s.length ≤ N → t.length ≤ N →
        ‖τ (w.power (k i)*(word x k v t*word x k v s*x j))‖ ≤ δ*(τ w.support).re) := by
  classical
  let L := SmallList (Letter J K) N
  let c : L×J → M := fun a => cornerCenter τ (1-v.support) (word x k v a.1.val*x a.2)
  have hpR : ((1-v.support:M) : H →L[ℂ] H)∈R := R.sub_mem R.one_mem hvR
  obtain ⟨q,hqR,hq,hqp,hqt,hqζ,hsmall⟩ :=
    RelativeCornerQuantization.exists_relative_centered_compression M τ hτ stage hmono
      hnormal hfaith hone hirr hgrow R hstage (1-v.support) hpR v.projection.one_sub hrest
      c (fun a => cornerCenter_trace τ hτ v.projection.one_sub hrest _)
      (fun a => cornerCenter_left τ v.projection.one_sub _)
      (fun a => cornerCenter_right τ v.projection.one_sub _) hδ hζ
  let a : Option (L×L×J)×K → M := fun i => match i.1 with
    | none => 1
    | some t => word x k v t.2.1.val*word x k v t.1.val*x t.2.2
  obtain ⟨w,hwq,hphase,hwR⟩ := CornerPhase.exists_relative_signed_phase M R hRM τ hτ
    hnormal hfaith hdiffuse q hq hqR hqt a (fun i => k i.2) (fun i => hk i.2) hδ
  have horth : v.support*w.support=0 := by
    rw [hwq]
    have hh := (hq.le_iff_mul_eq_right v.projection.one_sub).mp hqp
    rw [sub_mul,one_mul] at hh
    exact sub_eq_self.mp hh
  refine ⟨w,hwR,by simpa only [hwq] using hqR,by simpa only [hwq] using hqp,
    horth,by simpa only [hwq] using hqt,by simpa only [hwq] using hqζ,?_,?_,?_⟩
  · intro i
    have hh := (hphase (none,i)).le
    simpa only [a,mul_one,hwq] using hh
  · intro s j hs
    have hh := (hsmall (smallList (Letter J K) s hs,j)).le
    simpa only [c,smallList,hwq] using hh
  · intro s t j i hs ht
    have hh := (hphase (some (smallList (Letter J K) s hs,smallList (Letter J K) t ht,j),i)).le
    simpa only [a,smallList,hwq] using hh
end Kadison.FinitePatching
end
end
end
end OAI
-- PartialMomentBudget
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.FinitePatching.Words
variable {A J K : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A,τ (a*b)=τ (b*a))
variable (x : J → A) (k : K → ℤ)
omit [StarOrderedRing A] in
lemma zero_word_trace (hcenter : ∀ j,τ (x j)=0) (l : List (Letter J K))
    (hne : l≠[]) (hv : Valid l) : τ (word x k PartialUnitary.zero l)=0 := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons i l =>
    cases l with
    | nil =>
      rcases i with ⟨j,s⟩
      cases s with
      | none => simpa [letter,slotPower] using hcenter j
      | some s =>
        cases s <;> simp only [word_cons,word_nil,letter,slotPower,PartialUnitary.zero_power,
          mul_zero,mul_one,map_zero]
        simp [PartialUnitary.zero]
    | cons j l =>
      obtain ⟨a,ha⟩ := hv [] i (j::l) rfl (by simp)
      simp [word_cons,letter,ha,slotPower]
omit [StarOrderedRing A] in
lemma zero_momentBound (hcenter : ∀ j,τ (x j)=0) (N : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    MomentBound τ x k PartialUnitary.zero N B := by
  constructor
  · intro i; simpa using hB
  · intro l hl hlen hv
    simpa only [zero_word_trace τ x k hcenter l hl hv,norm_zero] using hB
include hτ in
theorem momentBound_add (hx : ∀ j,‖x j‖ ≤ 1)
    (v w : PartialUnitary A) (horth : v.support*w.support=0)
    (hqp : w.support ≤ 1-v.support) {N : ℕ} {ε η : ℝ}
    (hε : 0 ≤ ε) (hη : 0<η) (hrest : η ≤ (τ (1-v.support)).re)
    (hbound : MomentBound τ x k v N (momentBudget ε (budgetSlope N η) (τ v.support).re))
    (hpure : ∀ i,‖τ (w.power (k i))‖ ≤ ε*(τ w.support).re)
    (hsmall : ∀ (s : List (Letter J K)) (j : J),s.length ≤ N →
      TracialL2.norm τ (w.support*cornerCenter τ (1-v.support) (word x k v s*x j)*w.support)^2 ≤
        ε^2*(τ w.support).re)
    (hphase : ∀ (s t : List (Letter J K)) (j : J) (i : K),s.length ≤ N → t.length ≤ N →
      ‖τ (w.power (k i)*(word x k v t*word x k v s*x j))‖ ≤ ε*(τ w.support).re) :
    MomentBound τ x k (v.add w horth) N
      (momentBudget ε (budgetSlope N η) (τ (v.add w horth).support).re) := by
  have ht : 0 ≤ (τ v.support).re := (τ.map_nonneg v.projection.nonneg).1
  have hq : 0 ≤ (τ w.support).re := (τ.map_nonneg w.projection.nonneg).1
  have he : (τ (v.add w horth).support).re=(τ v.support).re+(τ w.support).re := by
    change (τ (v.support+w.support)).re=_
    rw [map_add,Complex.add_re]
  constructor
  · intro i
    rw [v.add_power w horth,map_add]
    exact (norm_add_le _ _).trans ((add_le_add (hbound.1 i) (hpure i)).trans
      (by rw [he]; exact pure_momentBudget_step hε hη ht hq N))
  · intro l hl hlen hv
    have hh := word_perturbation_bound τ hτ x k hx v w horth hqp
      (momentBudget_nonneg hε _ _) hε hη hrest hbound hsmall hphase l hlen hv
    calc
      _ ≤ ‖τ (word x k v l)‖+‖τ (word x k (v.add w horth) l)-τ (word x k v l)‖ := by
        simpa only [norm_sub_rev] using norm_le_insert (τ (word x k v l))
          (τ (word x k (v.add w horth) l))
      _ ≤ momentBudget ε (budgetSlope N η) (τ v.support).re+
          ((l.length:ℝ)+(l.length:ℝ)^2)*
            (ε+2*momentBudget ε (budgetSlope N η) (τ v.support).re/η)*(τ w.support).re :=
        add_le_add (hbound.2 l hl hlen hv) hh
      _ ≤ _ := by rw [he]; exact word_momentBudget_step hε hη ht hq hlen
end Kadison.FinitePatching.Words
end
end
end
end OAI
-- PartialUnitaryChain
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology
open Filter ContinuousLinearMapWOT
namespace Kadison.FinitePatching
namespace PartialUnitary
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H)
def toLink (v : PartialUnitary M) : PartialIsometryOrder.Link M 1 1 where
  val := v.val
  mem := v.val.property
  triple := congrArg Subtype.val (show v.val*star v.val*v.val=v.val by
    rw [v.mul_star,v.support_mul])
  source_le := by
    have he : star (v.val : H →L[ℂ] H)*(v.val : H →L[ℂ] H)=v.support :=
      congrArg Subtype.val v.star_mul
    rw [he]
    exact (v.projection.map M.toStarSubalgebra.subtype).le_one
  target_le := by
    have he : (v.val : H →L[ℂ] H)*star (v.val : H →L[ℂ] H)=v.support :=
      congrArg Subtype.val v.mul_star
    rw [he]
    exact (v.projection.map M.toStarSubalgebra.subtype).le_one
lemma toLink_initial (v : PartialUnitary M) :
    (toLink M v).initial=(v.support : H →L[ℂ] H) := by
  change (star v.val*v.val : M).val=v.support.val
  exact congrArg Subtype.val v.star_mul
lemma toLink_mono : Monotone (toLink M) := by
  intro v w h
  apply (PartialIsometryOrder.Link.le_def _ _).mpr
  rw [toLink_initial,toLink_initial]
  constructor
  · exact h.1
  · change (w.val*v.support : M).val=v.val.val
    exact congrArg Subtype.val h.2
theorem chain_upper_with_L2_and_membership (τ : M →ₚ[ℂ] ℂ)
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (c : Set (PartialUnitary M)) (hc : IsChain (·≤·) c) (hne : c.Nonempty) :
    ∃ v : PartialUnitary M, (∀ w∈c,w ≤ v) ∧
      (∀ R : VonNeumannAlgebra H, (∀ w∈c,(w.val : H →L[ℂ] H)∈R) →
        (v.val : H →L[ℂ] H)∈R) ∧
      ∃ ω : Ultrafilter c, (ω : Filter c) ≤ atTop ∧
        Tendsto (fun w : c => (τ w.val.support).re) (ω : Filter c) (𝓝 (τ v.support).re) ∧
        Tendsto (fun w : c => TracialL2.norm τ (v.val-w.val.val)) (ω : Filter c) (𝓝 0) := by
  classical
  let : Nonempty c := hne.to_subtype
  let : IsDirectedOrder c := hc.directedOn.isDirectedOrder
  let ω : Ultrafilter c := Ultrafilter.of atTop
  have hω : (ω : Filter c) ≤ atTop := Ultrafilter.of_le _
  let P : c → H →L[ℂ] H := fun w => w.val.support
  obtain ⟨p,hp,hPp,hlim,hLeast⟩ := ProjectionChains.monotone_ultralimit ω hω P
    (fun w => w.val.projection.map M.toStarSubalgebra.subtype)
    (fun _ _ h => h.1)
  have hscalar : ∀ x y, Tendsto (fun w : c => inner ℂ (P w x) y) (ω : Filter c)
      (𝓝 (inner ℂ (p x) y)) := by
    intro x y
    have hh := tendsto_iff_forall_inner_apply_tendsto.mp hlim x y
    simpa only [RCLike.star_def,inner_conj_symm,ofCLM_apply] using hh.star
  have hpM : p∈M := WeakOperatorLimit.mem_vonNeumann hscalar M
    (Eventually.of_forall fun w => w.val.support.property)
  let ps : M := ⟨p,hpM⟩
  have hps : IsStarProjection ps := by
    constructor
    · exact Subtype.ext hp.isIdempotentElem.eq
    · exact Subtype.ext hp.isSelfAdjoint.star_eq
  have hcl : IsChain (·≤·) (toLink M '' c) :=
    hc.image_of_map_rel (·≤·) (·≤·) (toLink M) (fun _ _ h => toLink_mono M h)
  obtain ⟨U,hU⟩ := PartialIsometryOrder.chain_has_upper M
    (IsStarProjection.one _) (IsStarProjection.one _) (toLink M '' c) hcl
    (hne.image (toLink M))
  have hUw (w : c) : toLink M w.val ≤ U := hU ⟨w.val,w.property,rfl⟩
  have hUP (w : c) : U.val*P w=(w.val.val : H →L[ℂ] H) := by
    have hh := (PartialIsometryOrder.Link.le_def _ _).mp (hUw w) |>.2
    rw [toLink_initial] at hh
    exact hh
  have hpU : p ≤ U.initial := hLeast U.initial U.initial_projection (fun w => by
    have hh := (PartialIsometryOrder.Link.le_def _ _).mp (hUw w) |>.1
    simpa only [toLink_initial] using hh)
  have htarget (w : c) : U.val*P w*star U.val=P w := by
    have hleft : U.val*star (w.val.val : H →L[ℂ] H)=P w := by
      calc
        _=U.val*((P w)*star (w.val.val : H →L[ℂ] H)) := by
          rw [show P w*star (w.val.val : H →L[ℂ] H)=star (w.val.val : H →L[ℂ] H) from
            congrArg Subtype.val w.val.support_mul_star]
        _=P w := by
          rw [←mul_assoc,hUP]
          exact congrArg Subtype.val w.val.mul_star
    have hright : (w.val.val : H →L[ℂ] H)*star U.val=P w := by
      have hh := congrArg star hleft
      have hpw : star (P w)=P w :=
        (w.val.projection.map M.toStarSubalgebra.subtype).isSelfAdjoint.star_eq
      simpa only [StarMul.star_mul,star_star,hpw] using hh
    rw [hUP,hright]
  have hUpU : U.val*p*star U.val=p := by
    ext x
    apply ext_inner_right ℂ
    intro y
    have hl := hscalar (star U.val x) (star U.val y)
    simp only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right] at hl
    have he : ∀ᶠ w : c in (ω : Filter c),
        inner ℂ (U.val (P w (star U.val x))) y=inner ℂ (P w x) y :=
      Eventually.of_forall fun w => congrArg (fun T : H →L[ℂ] H => inner ℂ (T x) y) (htarget w)
    exact tendsto_nhds_unique (hl.congr' he) (hscalar x y)
  let a : M := ⟨U.val*p,M.mul_mem U.mem hpM⟩
  have hpa : star a*a=ps := by
    apply Subtype.ext
    change star (U.val*p)*(U.val*p)=p
    rw [StarMul.star_mul,hp.isSelfAdjoint.star_eq]
    have he := (hp.le_iff_mul_eq_left U.initial_projection).mp hpU
    change p*(star U.val*U.val)=p at he
    calc
      _=(p*(star U.val*U.val))*p := by noncomm_ring
      _=p := by rw [he,hp.isIdempotentElem.eq]
  have hap : a*star a=ps := by
    apply Subtype.ext
    change (U.val*p)*star (U.val*p)=p
    rw [StarMul.star_mul,hp.isSelfAdjoint.star_eq]
    calc
      _=U.val*(p*p)*star U.val := by noncomm_ring
      _=p := by rw [hp.isIdempotentElem.eq,hUpU]
  have haP : a*ps=a := by
    apply Subtype.ext
    change (U.val*p)*p=U.val*p
    rw [mul_assoc,hp.isIdempotentElem.eq]
  have hPa : ps*a=a := by rw [←hap,mul_assoc,hpa,haP]
  let v : PartialUnitary M := ⟨a,ps,hps,hpa,hap,haP,hPa⟩
  have hupper (w : c) : w.val ≤ v := by
    refine ⟨hPp w,?_⟩
    apply Subtype.ext
    change (U.val*p)*P w=(w.val.val : H →L[ℂ] H)
    have hm : p*P w=P w :=
      ((w.val.projection.map M.toStarSubalgebra.subtype).le_iff_mul_eq_right hp).mp (hPp w)
    rw [mul_assoc,hm,hUP]
  have htrace : Tendsto (fun w : c => (τ w.val.support).re) (ω : Filter c) (𝓝 (τ v.support).re) := by
    exact (Complex.continuous_re.tendsto _).comp
      (NormalGNS.tendsto_trace M τ hnormal (fun w : c => w.val.support) ps 1
        (fun w => w.val.projection.norm_le _) (hps.norm_le _) hscalar)
  have hmember (R : VonNeumannAlgebra H) (hR : ∀ w∈c,(w.val : H →L[ℂ] H)∈R) :
      (v.val : H →L[ℂ] H)∈R := by
    apply WeakOperatorLimit.mem_vonNeumann (l:=(ω : Filter c))
      (T:=fun w : c => (w.val.val : H →L[ℂ] H)) _ R
      (Eventually.of_forall fun w => hR w.val w.property)
    intro x y
    have hl := hscalar x (star U.val y)
    simp only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right] at hl
    simpa only [←mul_apply_eq_comp,hUP] using hl
  refine ⟨v,fun w hw => hupper ⟨w,hw⟩,hmember,ω,hω,htrace,?_⟩
  have hs : Tendsto (fun w : c => TracialL2.norm τ (v.val-w.val.val)^2)
      (ω : Filter c) (𝓝 0) := by
    have hh := (tendsto_const_nhds (x:=(τ v.support).re)).sub htrace
    simp only [sub_self] at hh
    exact hh.congr' (Eventually.of_forall fun w => (norm_sub_sq τ (hupper w)).symm)
  have hh := hs.sqrt
  simpa only [Real.sqrt_sq (TracialL2.norm_nonneg τ _),Real.sqrt_zero] using hh
theorem chain_upper_with_L2 (τ : M →ₚ[ℂ] ℂ)
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (c : Set (PartialUnitary M)) (hc : IsChain (·≤·) c) (hne : c.Nonempty) :
    ∃ v : PartialUnitary M, (∀ w∈c,w ≤ v) ∧
      ∃ ω : Ultrafilter c, (ω : Filter c) ≤ atTop ∧
        Tendsto (fun w : c => (τ w.val.support).re) (ω : Filter c) (𝓝 (τ v.support).re) ∧
        Tendsto (fun w : c => TracialL2.norm τ (v.val-w.val.val)) (ω : Filter c) (𝓝 0) := by
  obtain ⟨v,hv,_,hlim⟩ := chain_upper_with_L2_and_membership M τ hnormal c hc hne
  exact ⟨v,hv,hlim⟩
end PartialUnitary
end Kadison.FinitePatching
end
end
end
end OAI
-- PartialWordContinuity
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder Topology
open Filter
namespace Kadison.FinitePatching
variable {A J K : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A,τ (a*b)=τ (b*a))
include hτ in
lemma PartialUnitary.support_norm_sub (v w : PartialUnitary A) :
    TracialL2.norm τ (v.support-w.support) ≤ 2*TracialL2.norm τ (v.val-w.val) := by
  rw [←v.star_mul,←w.star_mul]
  have hh := TracialL2.norm_mul_sub_mul τ hτ (star v.val) v.val (star w.val) w.val
  rw [←star_sub,TracialL2.norm_star τ hτ,_root_.norm_star] at hh
  exact hh.trans (by
    have h1 := mul_le_of_le_one_right (TracialL2.norm_nonneg τ (v.val-w.val)) v.norm_le_one
    have h2 := mul_le_of_le_one_left (TracialL2.norm_nonneg τ (v.val-w.val)) w.norm_le_one
    linarith)
include hτ in
lemma PartialUnitary.power_norm_sub (v w : PartialUnitary A) (k : ℤ) :
    TracialL2.norm τ (v.power k-w.power k) ≤ ((k.natAbs:ℝ)+2)*TracialL2.norm τ (v.val-w.val) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => simpa only [PartialUnitary.power,Int.natAbs_ofNat',Nat.cast_zero,zero_add] using
        support_norm_sub τ hτ v w
    | succ n =>
      have hh := TracialL2.norm_pow_sub_pow τ hτ v.val w.val v.norm_le_one w.norm_le_one (n+1)
      change TracialL2.norm τ (v.val^(n+1)-w.val^(n+1)) ≤ _
      simp only [Int.natAbs_ofNat']
      exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (TracialL2.norm_nonneg τ _))
  | negSucc n =>
    have hh := TracialL2.norm_pow_sub_pow τ hτ (star v.val) (star w.val)
      (by simpa using v.norm_le_one) (by simpa using w.norm_le_one) (n+1)
    rw [←star_sub,TracialL2.norm_star τ hτ] at hh
    change TracialL2.norm τ ((star v.val)^(n+1)-(star w.val)^(n+1)) ≤ _
    simp only [Int.natAbs_negSucc]
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (TracialL2.norm_nonneg τ _))
namespace Words
variable (x : J → A) (k : K → ℤ)
def slotCost : Slot K → ℕ
  | none => 0
  | some none => 2
  | some (some i) => (k i).natAbs+2
def wordCost (l : List (Letter J K)) : ℕ := (l.map (fun i => slotCost k i.2)).sum
include hτ in
lemma slotPower_norm_sub (v w : PartialUnitary A) (s : Slot K) :
    TracialL2.norm τ (slotPower k v s-slotPower k w s) ≤
      (slotCost k s:ℝ)*TracialL2.norm τ (v.val-w.val) := by
  cases s with
  | none => simp [slotPower,slotCost,TracialL2.norm]
  | some s =>
    cases s with
    | none => exact v.support_norm_sub τ hτ w
    | some i => simpa only [slotPower,slotCost,Nat.cast_add,Nat.cast_ofNat] using
        v.power_norm_sub τ hτ w (k i)
include hτ in
lemma letter_norm_sub (hx : ∀ j,‖x j‖ ≤ 1) (v w : PartialUnitary A) (i : Letter J K) :
    TracialL2.norm τ (letter x k v i-letter x k w i) ≤
      (slotCost k i.2:ℝ)*TracialL2.norm τ (v.val-w.val) := by
  simp only [letter,←mul_sub]
  exact (TracialL2.norm_mul_left τ _ _).trans
    ((mul_le_of_le_one_left (TracialL2.norm_nonneg τ _) (hx i.1)).trans
      (slotPower_norm_sub τ hτ k v w i.2))
include hτ in
lemma word_norm_sub (hx : ∀ j,‖x j‖ ≤ 1) (v w : PartialUnitary A) (l : List (Letter J K)) :
    TracialL2.norm τ (word x k v l-word x k w l) ≤
      (wordCost k l:ℝ)*TracialL2.norm τ (v.val-w.val) := by
  induction l with
  | nil => simp [wordCost,TracialL2.norm]
  | cons i l ih =>
    rw [word_cons,word_cons]
    have hh := TracialL2.norm_mul_sub_mul τ hτ (letter x k v i) (word x k v l)
      (letter x k w i) (word x k w l)
    have h1 := (mul_le_of_le_one_right (TracialL2.norm_nonneg τ _)
      (word_norm x k hx v l)).trans (letter_norm_sub τ hτ x k hx v w i)
    have h2 := (mul_le_of_le_one_left (TracialL2.norm_nonneg τ _)
      (letter_norm x k hx w i)).trans ih
    exact hh.trans ((add_le_add h1 h2).trans_eq (by
      simp only [wordCost,List.map_cons,List.sum_cons,Nat.cast_add]; ring))
include hτ in
lemma trace_word_norm_sub (hone : τ 1=1) (hx : ∀ j,‖x j‖ ≤ 1)
    (v w : PartialUnitary A) (l : List (Letter J K)) :
    ‖τ (word x k v l)-τ (word x k w l)‖ ≤
      (wordCost k l:ℝ)*TracialL2.norm τ (v.val-w.val) := by
  rw [←map_sub]
  exact (TracialL2.norm_trace_le τ hτ hone _).trans (word_norm_sub τ hτ x k hx v w l)
include hτ in
lemma momentBound_limit {I : Type*} {f : Filter I} [NeBot f]
    (hone : τ 1=1) (hx : ∀ j,‖x j‖ ≤ 1)
    (v : I → PartialUnitary A) (w : PartialUnitary A) (B : I → ℝ) (b : ℝ) (N : ℕ)
    (hv : Tendsto (fun i => TracialL2.norm τ ((v i).val-w.val)) f (𝓝 0))
    (hB : Tendsto B f (𝓝 b)) (hb : ∀ i,MomentBound τ x k (v i) N (B i)) :
    MomentBound τ x k w N b := by
  have hpow (i : K) : Tendsto (fun j => τ ((v j).power (k i))) f (𝓝 (τ (w.power (k i)))) := by
    apply TracialL2.tendsto_trace τ hτ hone
    have hh := hv.const_mul ((k i).natAbs+2:ℝ)
    rw [mul_zero] at hh
    exact squeeze_zero (fun _ => TracialL2.norm_nonneg τ _) (fun j =>
      (v j).power_norm_sub τ hτ w (k i)) hh
  refine ⟨fun i => le_of_tendsto_of_tendsto (hpow i |>.norm) hB
    (Eventually.of_forall fun j => (hb j).1 i),?_⟩
  intro l hl hlen hvalid
  have hw : Tendsto (fun j => τ (word x k (v j) l)) f (𝓝 (τ (word x k w l))) := by
    apply TracialL2.tendsto_trace τ hτ hone
    have hh := hv.const_mul (wordCost k l:ℝ)
    rw [mul_zero] at hh
    exact squeeze_zero (fun _ => TracialL2.norm_nonneg τ _) (fun j => word_norm_sub τ hτ x k hx
      (v j) w l) hh
  exact le_of_tendsto_of_tendsto hw.norm hB (Eventually.of_forall fun j => (hb j).2 l hl hlen hvalid)
end Words
end Kadison.FinitePatching
end
end
end
end OAI
-- FiniteWordMaximalPatching
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder Topology
open Filter
namespace Kadison.FinitePatching
open Words
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M R : VonNeumannAlgebra H)
variable (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
variable {J K : Type*} (x : J → M) (k : K → ℤ)
def Admissible (N : ℕ) (ε η : ℝ) : Set (PartialUnitary M) :=
  {v | (v.val : H →L[ℂ] H)∈R ∧ (τ v.support).re ≤ 1-η ∧
    MomentBound τ x k v N (momentBudget ε (budgetSlope N η) (τ v.support).re)}
lemma zero_admissible (hcenter : ∀ j,τ (x j)=0) (N : ℕ) {ε η : ℝ}
    (hε : 0 ≤ ε) (hη : η ≤ 1) : PartialUnitary.zero∈Admissible M R τ x k N ε η := by
  refine ⟨R.zero_mem,?_,zero_momentBound τ x k hcenter N (momentBudget_nonneg hε _ _)⟩
  change (τ 0).re ≤ 1-η
  simp only [map_zero,Complex.zero_re]
  linarith
include hτ in
lemma admissible_chain_upper (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hone : τ 1=1) (hx : ∀ j,‖x j‖ ≤ 1)
    (N : ℕ) (ε η : ℝ) (c : Set (PartialUnitary M))
    (hcs : c ⊆ Admissible M R τ x k N ε η) (hc : IsChain (·≤·) c) (hne : c.Nonempty) :
    ∃ v∈Admissible M R τ x k N ε η,∀ w∈c,w ≤ v := by
  obtain ⟨v,hv,hmem,ω,hω,htr,hl2⟩ :=
    PartialUnitary.chain_upper_with_L2_and_membership M τ hnormal c hc hne
  have hl2' : Tendsto (fun w : c => TracialL2.norm τ (w.val.val-v.val)) (ω : Filter c) (𝓝 0) := by
    apply hl2.congr'
    exact Eventually.of_forall fun w => by
      simp only [TracialL2.norm,map_sub,norm_sub_rev]
  have hB : Tendsto (fun w : c => momentBudget ε (budgetSlope N η) (τ w.val.support).re)
      (ω : Filter c) (𝓝 (momentBudget ε (budgetSlope N η) (τ v.support).re)) := by
    exact ((Real.continuous_exp.tendsto _).comp (htr.const_mul (budgetSlope N η))).const_mul ε
  refine ⟨v,⟨hmem R (fun w hw => (hcs hw).1),?_,?_⟩,hv⟩
  · exact le_of_tendsto_of_tendsto htr tendsto_const_nhds
      (Eventually.of_forall fun w : c => (hcs w.property).2.1)
  · exact momentBound_limit τ hτ x k hone hx (fun w : c => w.val) v _ _ N hl2' hB
      (fun w => (hcs w.property).2.2)
variable [Fintype J] [Fintype K]
variable {ι : ℕ → Type*} [∀ n,Fintype (ι n)] [∀ n,LinearOrder (ι n)]
  [∀ n,Nonempty (ι n)]
variable (stage : ∀ n,Matrix (ι n) (ι n) ℂ →⋆ₐ[ℂ] M)
variable (hmono : ∀ {n m : ℕ},n ≤ m → (stage n).range ≤ (stage m).range)
include hτ hmono in
theorem exists_almost_full_finite_tests (hRM : R ≤ M)
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (hone : τ 1=1)
    (hirr : ∀ b : M,(∀ n (a : Matrix (ι n) (ι n) ℂ),stage n a*b=b*stage n a) →
      ∃ c : ℂ,b=algebraMap ℂ M c)
    (hgrow : Tendsto (fun n => (Fintype.card (ι n):ℝ)) atTop atTop)
    (hstage : ∀ n a,(stage n a : H →L[ℂ] H)∈R)
    (hdiffuse : DiffuseProjection.HasNoMinimalProjections R)
    (hx : ∀ j,‖x j‖ ≤ 1) (hcenter : ∀ j,τ (x j)=0) (hk : ∀ i,k i≠0)
    (N : ℕ) {ε η : ℝ} (hε : 0<ε) (hη : 0<η) (hη1 : η ≤ 1) :
    ∃ v : PartialUnitary M, (v.val : H →L[ℂ] H)∈R ∧ (τ v.support).re=1-η ∧
      MomentBound τ x k v N (momentBudget ε (budgetSlope N η) (1-η)) := by
  have hzero := zero_admissible M R τ x k hcenter N hε.le hη1
  obtain ⟨v,hv⟩ := zorn_le₀ (Admissible M R τ x k N ε η) (by
    intro c hcs hc
    rcases c.eq_empty_or_nonempty with he | hne
    · exact ⟨PartialUnitary.zero,hzero,fun w hw => (he ▸ hw : w∈(∅ : Set (PartialUnitary M))).elim⟩
    · exact admissible_chain_upper M R τ hτ x k hnormal hone hx N ε η c hcs hc hne)
  have hcut : (τ v.support).re=1-η := by
    apply le_antisymm hv.1.2.1
    by_contra hn
    have hlt : (τ v.support).re<1-η := lt_of_not_ge hn
    have hrest : η ≤ (τ (1-v.support)).re := by
      rw [map_sub,hone,Complex.sub_re,Complex.one_re]
      linarith [hv.1.2.1]
    have hvR : (v.support : H →L[ℂ] H)∈R := by
      rw [←v.star_mul]
      exact R.mul_mem (R.star_mem' hv.1.1) hv.1.1
    obtain ⟨w,hwR,_,hqp,horth,hqt,hqsmall,hpure,hsmall,hphase⟩ :=
      exists_finite_word_patch M R hRM τ hτ stage hmono hnormal hfaith hone hirr hgrow hstage
        hdiffuse x k hk v hvR (hη.trans_le hrest) N hε
        (show 0<1-η-(τ v.support).re by linarith)
    have hnew : v.add w horth∈Admissible M R τ x k N ε η := by
      refine ⟨R.add_mem hv.1.1 hwR,?_,?_⟩
      · change (τ (v.support+w.support)).re ≤ 1-η
        rw [map_add,Complex.add_re]
        linarith
      · exact momentBound_add τ hτ x k hx v w horth hqp hε.le hη hrest hv.1.2.2
          hpure hsmall hphase
    have hp := (hv.2 hnew (v.le_add w horth)).1
    have htp := (τ.monotone hp).1
    change (τ (v.support+w.support)).re ≤ (τ v.support).re at htp
    rw [map_add,Complex.add_re] at htp
    linarith
  exact ⟨v,hv.1.1,hcut,by simpa only [hcut] using hv.1.2.2⟩
end Kadison.FinitePatching
end
end
end
end OAI
-- FiniteTestCompletion
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder
namespace Kadison.FinitePatching.Words
variable {A J K : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A,τ (a*b)=τ (b*a))
variable (x : J → A) (k : K → ℤ)
lemma slotCost_le {m : ℕ} (hk : ∀ i,(k i).natAbs ≤ m) (s : Slot K) : slotCost k s ≤ m+2 := by
  cases s with
  | none => simp [slotCost]
  | some s =>
    cases s with
    | none => simp [slotCost]
    | some i => exact Nat.add_le_add_right (hk i) 2
lemma wordCost_le {m : ℕ} (hk : ∀ i,(k i).natAbs ≤ m) (l : List (Letter J K)) :
    wordCost k l ≤ l.length*(m+2) := by
  induction l with
  | nil => simp [wordCost]
  | cons i l ih =>
    have hh := Nat.add_le_add (slotCost_le k hk i.2) ih
    simpa only [wordCost,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,
      one_mul,Nat.add_comm] using hh
include hτ in
lemma momentBound_completed (hone : τ 1=1) (hx : ∀ j,‖x j‖ ≤ 1)
    (v : PartialUnitary A) {N : ℕ} {B C : ℝ}
    (hB : MomentBound τ x k v N B)
    (hpower : ∀ i,((k i).natAbs:ℝ)+2 ≤ C)
    (hword : ∀ l : List (Letter J K),l.length ≤ N → (wordCost k l:ℝ) ≤ C) :
    MomentBound τ x k v.completed N (B+C*Real.sqrt (1-(τ v.support).re)) := by
  have he := v.completion_norm_sub τ hone
  constructor
  · intro i
    have hd : ‖τ (v.completed.power (k i))-τ (v.power (k i))‖ ≤
        C*Real.sqrt (1-(τ v.support).re) := by
      rw [←map_sub]
      exact (TracialL2.norm_trace_le τ hτ hone _).trans
        ((v.completed.power_norm_sub τ hτ v (k i)).trans (by
          rw [he]
          exact mul_le_mul_of_nonneg_right (hpower i) (Real.sqrt_nonneg _)))
    exact (norm_le_insert (τ (v.power (k i))) (τ (v.completed.power (k i)))).trans
      (by simpa only [norm_sub_rev] using add_le_add (hB.1 i) hd)
  · intro l hl hlen hvalid
    have hd : ‖τ (word x k v.completed l)-τ (word x k v l)‖ ≤
        C*Real.sqrt (1-(τ v.support).re) := by
      exact (trace_word_norm_sub τ hτ x k hone hx v.completed v l).trans (by
        rw [he]
        exact mul_le_mul_of_nonneg_right (hword l hlen) (Real.sqrt_nonneg _))
    exact (norm_le_insert (τ (word x k v l)) (τ (word x k v.completed l))).trans
      (by simpa only [norm_sub_rev] using add_le_add (hB.2 l hl hlen hvalid) hd)
omit [StarOrderedRing A] in
lemma momentBound_mono {v : PartialUnitary A} {N : ℕ} {B C : ℝ}
    (hB : MomentBound τ x k v N B) (hBC : B ≤ C) : MomentBound τ x k v N C :=
  ⟨fun i => (hB.1 i).trans hBC,fun l hl hn hv => (hB.2 l hl hn hv).trans hBC⟩
end Kadison.FinitePatching.Words
end
end
end
end OAI
-- FiniteFullUnitaryTests
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder Topology
open Filter
namespace Kadison.FinitePatching
open Words
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M R : VonNeumannAlgebra H) (hRM : R ≤ M)
variable (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
variable {ι : ℕ → Type*} [∀ n,Fintype (ι n)] [∀ n,LinearOrder (ι n)]
  [∀ n,Nonempty (ι n)]
variable (stage : ∀ n,Matrix (ι n) (ι n) ℂ →⋆ₐ[ℂ] M)
variable (hmono : ∀ {n m : ℕ},n ≤ m → (stage n).range ≤ (stage m).range)
include hRM hτ hmono in
theorem exists_full_unitary_finite_tests {J K : Type*} [Fintype J] [Fintype K]
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (hone : τ 1=1)
    (hirr : ∀ b : M,(∀ n (a : Matrix (ι n) (ι n) ℂ),stage n a*b=b*stage n a) →
      ∃ c : ℂ,b=algebraMap ℂ M c)
    (hgrow : Tendsto (fun n => (Fintype.card (ι n):ℝ)) atTop atTop)
    (hstage : ∀ n a,(stage n a : H →L[ℂ] H)∈R)
    (hdiffuse : DiffuseProjection.HasNoMinimalProjections R)
    (x : J → M) (k : K → ℤ) (hx : ∀ j,‖x j‖ ≤ 1)
    (hcenter : ∀ j,τ (x j)=0) (hk : ∀ i,k i≠0)
    (N : ℕ) {α : ℝ} (hα : 0<α) :
    ∃ u : unitary M, ((u:M) : H →L[ℂ] H)∈R ∧
      MomentBound τ x k (PartialUnitary.ofUnitary u) N α := by
  classical
  let m := Finset.univ.sup (fun i => (k i).natAbs)
  have hkm (i : K) : (k i).natAbs ≤ m := Finset.le_sup (f := fun i : K => (k i).natAbs) (s:=Finset.univ) (by simp)
  let C : ℝ := ((N+1)*(m+2):ℕ)
  have hC : 0<C := by dsimp [C]; positivity
  have hp (i : K) : ((k i).natAbs:ℝ)+2 ≤ C := by
    have h1 := Nat.add_le_add_right (hkm i) 2
    have h2 : m+2 ≤ (N+1)*(m+2) := by nlinarith
    dsimp [C]
    exact_mod_cast h1.trans h2
  have hw (l : List (Letter J K)) (hl : l.length ≤ N) : (wordCost k l:ℝ) ≤ C := by
    apply Nat.cast_le.mpr
    exact (wordCost_le k hkm l).trans (Nat.mul_le_mul_right (m+2) (hl.trans (Nat.le_succ N)))
  let r : ℝ := min 1 (α/(4*C))
  have hr : 0<r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := min_le_left _ _
  have hCr : C*r ≤ α/4 := by
    have hh := (le_div_iff₀ (by positivity : 0<4*C)).mp (min_le_right 1 (α/(4*C)))
    change r*(4*C) ≤ α at hh
    nlinarith
  let η := r^2
  have hη : 0<η := sq_pos_of_pos hr
  have hη1 : η ≤ 1 := by dsimp [η]; nlinarith
  let ε := α/(4*Real.exp (budgetSlope N η*(1-η)))
  have hε : 0<ε := by dsimp [ε]; positivity
  have hbudget : momentBudget ε (budgetSlope N η) (1-η)=α/4 := by
    dsimp [momentBudget,ε]
    field_simp
  obtain ⟨v,hvR,hcut,hbound⟩ := exists_almost_full_finite_tests M R τ hτ x k stage hmono
    hRM hnormal hfaith hone hirr hgrow hstage hdiffuse hx hcenter hk N hε hη hη1
  have hfull := momentBound_completed τ hτ x k hone hx v hbound hp hw
  have htotal : momentBudget ε (budgetSlope N η) (1-η)+C*Real.sqrt (1-(τ v.support).re) ≤ α := by
    rw [hbudget,hcut,show 1-(1-η)=η by ring]
    change α/4+C*Real.sqrt (r^2) ≤ α
    rw [Real.sqrt_sq hr.le]
    linarith
  refine ⟨v.completion,v.completed_mem M R hvR,?_⟩
  rw [PartialUnitary.ofUnitary_completion]
  exact momentBound_mono τ x k hfull htotal
end Kadison.FinitePatching
end
end
end
end OAI
-- CountableUnitaryTests
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder Topology
open Filter
namespace Kadison.FinitePatching
open Words
section Reindex
variable {A : Type*} [CStarAlgebra A]
lemma eventually_letter_truncate (x : ℕ → A) (k : ℕ → ℤ) (v : ℕ → PartialUnitary A)
    (i : Letter ℕ ℕ) : ∀ᶠ n : ℕ in atTop,
    letter (fun j => x (min j n)) (fun j => k (min j n)) (v n) i=letter x k (v n) i := by
  rcases i with ⟨j,s⟩
  cases s with
  | none =>
    filter_upwards [eventually_ge_atTop j] with n hn
    simp [letter,slotPower,min_eq_left hn]
  | some s =>
    cases s with
    | none =>
      filter_upwards [eventually_ge_atTop j] with n hn
      simp [letter,slotPower,min_eq_left hn]
    | some i =>
      filter_upwards [eventually_ge_atTop j,eventually_ge_atTop i] with n hn hi
      simp [letter,slotPower,min_eq_left hn,min_eq_left hi]
lemma eventually_word_truncate (x : ℕ → A) (k : ℕ → ℤ) (v : ℕ → PartialUnitary A)
    (l : List (Letter ℕ ℕ)) : ∀ᶠ n : ℕ in atTop,
    word (fun j => x (min j n)) (fun j => k (min j n)) (v n) l=word x k (v n) l := by
  induction l with
  | nil => exact Eventually.of_forall (fun _ => rfl)
  | cons i l ih =>
    filter_upwards [eventually_letter_truncate x k v i,ih] with n hn hl
    simp only [word_cons,hn,hl]
end Reindex
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M R : VonNeumannAlgebra H) (hRM : R ≤ M)
variable (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
variable {ι : ℕ → Type*} [∀ n,Fintype (ι n)] [∀ n,LinearOrder (ι n)]
  [∀ n,Nonempty (ι n)]
variable (stage : ∀ n,Matrix (ι n) (ι n) ℂ →⋆ₐ[ℂ] M)
variable (hmono : ∀ {n m : ℕ},n ≤ m → (stage n).range ≤ (stage m).range)
include hRM hτ hmono in
theorem exists_countable_unitary_tests
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (hone : τ 1=1)
    (hirr : ∀ b : M,(∀ n (a : Matrix (ι n) (ι n) ℂ),stage n a*b=b*stage n a) →
      ∃ c : ℂ,b=algebraMap ℂ M c)
    (hgrow : Tendsto (fun n => (Fintype.card (ι n):ℝ)) atTop atTop)
    (hstage : ∀ n a,(stage n a : H →L[ℂ] H)∈R)
    (hdiffuse : DiffuseProjection.HasNoMinimalProjections R)
    (x : ℕ → M) (k : ℕ → ℤ) (hx : ∀ j,‖x j‖ ≤ 1)
    (hcenter : ∀ j,τ (x j)=0) (hk : ∀ i,k i≠0) :
    ∃ u : ℕ → unitary M, (∀ n, ((u n:M) : H →L[ℂ] H)∈R) ∧
      (∀ i,Tendsto (fun n => τ ((PartialUnitary.ofUnitary (u n)).power (k i))) atTop (𝓝 0)) ∧
      (∀ l : List (Letter ℕ ℕ), l≠[] → Valid l →
        Tendsto (fun n => τ (word x k (PartialUnitary.ofUnitary (u n)) l)) atTop (𝓝 0)) := by
  classical
  have hfinite (n : ℕ) := exists_full_unitary_finite_tests M R hRM τ hτ stage hmono
    hnormal hfaith hone hirr hgrow hstage hdiffuse
    (fun j : Fin (n+1) => x j) (fun i : Fin (n+1) => k i)
    (fun j => hx j) (fun j => hcenter j) (fun i => hk i) n
    (pow_pos (by norm_num : (0:ℝ)<1/2) n)
  choose u huR hu using hfinite
  have hbound (n : ℕ) : MomentBound τ (fun j => x (min j n)) (fun i => k (min i n))
      (PartialUnitary.ofUnitary (u n)) n ((1/2:ℝ)^n) := by
    let f : ℕ → Fin (n+1) := fun j => ⟨min j n,Nat.lt_succ_of_le (min_le_right _ _)⟩
    exact momentBound_reindex τ _ _ f f _ (hu n)
  have hlim : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨u,huR,?_,?_⟩
  · intro i
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
    filter_upwards [eventually_ge_atTop i] with n hn
    simpa only [min_eq_left hn] using (hbound n).1 i
  · intro l hl hv
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
    filter_upwards [eventually_ge_atTop l.length,
      eventually_word_truncate x k (fun n => PartialUnitary.ofUnitary (u n)) l] with n hn he
    rw [←he]
    exact (hbound n).2 l hl hn hv
end Kadison.FinitePatching
end
end
end
end OAI
-- WordCoefficientContinuity
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder Topology
open Filter
namespace Kadison.FinitePatching.Words
variable {A J K : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A,τ (a*b)=τ (b*a))
include hτ in
lemma word_coefficients_norm_sub (x y : J → A) (k : K → ℤ)
    (hx : ∀ j,‖x j‖ ≤ 1) (hy : ∀ j,‖y j‖ ≤ 1)
    {δ : ℝ} (hxy : ∀ j,TracialL2.norm τ (x j-y j) ≤ δ)
    (v : PartialUnitary A) (l : List (Letter J K)) :
    TracialL2.norm τ (word x k v l-word y k v l) ≤ (l.length:ℝ)*δ := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hh : TracialL2.norm τ (letter x k v i-letter y k v i) ≤ δ := by
      change TracialL2.norm τ (x i.1*slotPower k v i.2-y i.1*slotPower k v i.2) ≤ δ
      rw [←sub_mul]
      exact (TracialL2.norm_mul_right τ hτ _ _).trans
        ((mul_le_of_le_one_right (TracialL2.norm_nonneg τ _) (slotPower_norm k v _)).trans (hxy _))
    rw [word_cons,word_cons]
    have h1 := TracialL2.norm_mul_sub_mul τ hτ (letter x k v i) (word x k v l)
      (letter y k v i) (word y k v l)
    have h2 := add_le_add
      ((mul_le_of_le_one_right (TracialL2.norm_nonneg τ _) (word_norm x k hx v l)).trans hh)
      ((mul_le_of_le_one_left (TracialL2.norm_nonneg τ _) (letter_norm y k hy v i)).trans ih)
    apply h1.trans (h2.trans_eq _)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    ring
include hτ in
lemma trace_word_coefficients_norm_sub (hone : τ 1=1)
    (x y : J → A) (k : K → ℤ) (hx : ∀ j,‖x j‖ ≤ 1) (hy : ∀ j,‖y j‖ ≤ 1)
    {δ : ℝ} (hxy : ∀ j,TracialL2.norm τ (x j-y j) ≤ δ)
    (v : PartialUnitary A) (l : List (Letter J K)) :
    ‖τ (word x k v l)-τ (word y k v l)‖ ≤ (l.length:ℝ)*δ := by
  rw [←map_sub]
  exact (TracialL2.norm_trace_le τ hτ hone _).trans
    (word_coefficients_norm_sub τ hτ x y k hx hy hxy v l)
include hτ in
lemma moment_limit_of_dense_coefficients (hone : τ 1=1)
    (x : ℕ → A) (k : K → ℤ) (hx : ∀ j,‖x j‖ ≤ 1)
    (hden : ∀ a : A,‖a‖ ≤ 1 → τ a=0 → ∀ ε : ℝ,0<ε → ∃ j,TracialL2.norm τ (a-x j)<ε)
    (v : ℕ → PartialUnitary A)
    (hlim : ∀ l : List (Letter ℕ K),l≠[] → Valid l →
      Tendsto (fun n => τ (word x k (v n) l)) atTop (𝓝 0))
    (y : J → A) (hy : ∀ j,‖y j‖ ≤ 1) (hcy : ∀ j,τ (y j)=0)
    (l : List (Letter J K)) (hl : l≠[]) (hv : Valid l) :
    Tendsto (fun n => τ (word y k (v n) l)) atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(2*((l.length:ℝ)+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  choose f hf using (fun j => hden (y j) (hy j) (hcy j) δ hδ)
  have he : (l.length:ℝ)*δ ≤ ε/2 := by
    have hh : 2*((l.length:ℝ)+1)*δ=ε := by dsimp [δ]; field_simp
    nlinarith
  have hsmall := (hlim (l.map (mapLetter f id)) (by simpa using hl) (valid_map f id hv)).eventually
    (Metric.ball_mem_nhds (0:ℂ) (half_pos hε))
  filter_upwards [hsmall] with n hn
  have hh : ‖τ (word (x ∘ f) k (v n) l)‖<ε/2 := by
    simpa only [Metric.mem_ball,dist_zero_right,word_reindex,Function.comp_id] using hn
  have hd := trace_word_coefficients_norm_sub τ hτ hone y (x ∘ f) k hy
    (fun j => hx (f j)) (fun j => (hf j).le) (v n) l
  rw [dist_zero_right]
  have htri := norm_le_norm_sub_add (τ (word y k (v n) l)) (τ (word (x ∘ f) k (v n) l))
  linarith
end Kadison.FinitePatching.Words
end
end
end
end OAI
-- AllUnitaryTests
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder Topology
open Filter
namespace Kadison.FinitePatching
open Words
abbrev NonzeroInteger := {k : ℤ // k≠0}
def integerEnumeration : ℕ → NonzeroInteger :=
  letI := Encodable.ofCountable NonzeroInteger
  fun n => (Encodable.decode (α:=NonzeroInteger) n).getD ⟨1,by norm_num⟩
lemma integerEnumeration_surjective : Function.Surjective integerEnumeration := by
  let := Encodable.ofCountable NonzeroInteger
  intro k
  refine ⟨Encodable.encode k,?_⟩
  simp [integerEnumeration,Encodable.encodek]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M R : VonNeumannAlgebra H) (hRM : R ≤ M)
variable (τ : M →ₚ[ℂ] ℂ) (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
variable {ι : ℕ → Type*} [∀ n,Fintype (ι n)] [∀ n,LinearOrder (ι n)]
  [∀ n,Nonempty (ι n)]
variable (stage : ∀ n,Matrix (ι n) (ι n) ℂ →⋆ₐ[ℂ] M)
variable (hmono : ∀ {n m : ℕ},n ≤ m → (stage n).range ≤ (stage m).range)
include hRM hτ hmono in
theorem exists_all_unitary_tests [TopologicalSpace.SeparableSpace τ.GNS]
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (hone : τ 1=1)
    (hirr : ∀ b : M,(∀ n (a : Matrix (ι n) (ι n) ℂ),stage n a*b=b*stage n a) →
      ∃ c : ℂ,b=algebraMap ℂ M c)
    (hgrow : Tendsto (fun n => (Fintype.card (ι n):ℝ)) atTop atTop)
    (hstage : ∀ n a,(stage n a : H →L[ℂ] H)∈R)
    (hdiffuse : DiffuseProjection.HasNoMinimalProjections R) :
    ∃ u : ℕ → unitary M, (∀ n, ((u n:M) : H →L[ℂ] H)∈R) ∧
      (∀ k : ℤ,k≠0 → Tendsto (fun n => τ ((PartialUnitary.ofUnitary (u n)).power k)) atTop (𝓝 0)) ∧
      (∀ (J K : Type) (x : J → M) (k : K → ℤ), (∀ j,‖x j‖≤1) →
        (∀ j,τ (x j)=0) → (∀ i,k i≠0) →
        ∀ l : List (Letter J K), l≠[] → Valid l →
          Tendsto (fun n => τ (word x k (PartialUnitary.ofUnitary (u n)) l)) atTop (𝓝 0)) := by
  classical
  obtain ⟨x,hx,hxc,hxd⟩ := TracialL2.exists_centered_contraction_dense_sequence τ
  obtain ⟨u,huR,hpow,hword⟩ := exists_countable_unitary_tests M R hRM τ hτ stage hmono
    hnormal hfaith hone hirr hgrow hstage hdiffuse x (fun i => (integerEnumeration i).val)
    hx hxc (fun i => (integerEnumeration i).property)
  refine ⟨u,huR,?_,?_⟩
  · intro k hk
    obtain ⟨i,hi⟩ := integerEnumeration_surjective ⟨k,hk⟩
    simpa only [hi] using hpow i
  · intro J K y k hy hyc hk l hl hv
    choose g hg using (fun i => integerEnumeration_surjective ⟨k i,hk i⟩)
    have hl' (l' : List (Letter ℕ K)) (hne : l'≠[]) (hvl : Valid l') :
        Tendsto (fun n => τ (word x k (PartialUnitary.ofUnitary (u n)) l')) atTop (𝓝 0) := by
      have hh := hword (l'.map (mapLetter id g)) (by simpa using hne) (valid_map id g hvl)
      have he : (fun i => (integerEnumeration i).val) ∘ g=k := by
        funext i
        exact congrArg Subtype.val (hg i)
      simpa only [word_reindex,Function.comp_id,he] using hh
    exact moment_limit_of_dense_coefficients τ hτ hone x k hx hxd
      (fun n => PartialUnitary.ofUnitary (u n)) hl' y hy hyc l hl hv
end Kadison.FinitePatching
end
end
end
end OAI
-- ConstantSequenceRange
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder Topology BoundedContinuousFunction
open Filter
namespace Kadison.TracialSequence
open TracialGNS HilbertSequence
section Represented
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
lemma constant_vectorIn (a : M) : vectorIn τ ω (constantSequence a)=constantIn τ ω (algebraVector τ a) := by
  apply Subtype.ext
  exact vector_const τ ω a
lemma constant_vector_unitball_isClosed (hnormal : NormalGNS.BoundedWOTContinuous M τ) :
    IsClosed {x : boundedSubspace τ ω | ∃ a : M, ‖a‖≤1 ∧ vectorIn τ ω (constantSequence a)=x} := by
  have hc := (constantIn τ ω).isometry.isClosedEmbedding.isClosedMap _
    (NormalGNS.vector_unitball_isClosed M τ hnormal)
  suffices he : {x : boundedSubspace τ ω | ∃ a : M, ‖a‖≤1 ∧ vectorIn τ ω (constantSequence a)=x} =
      (constantIn τ ω) '' {x : τ.GNS | ∃ a : M, ‖a‖≤1 ∧ algebraVector τ a=x} by
    exact (congrArg IsClosed he).mpr hc
  ext x
  constructor
  · rintro ⟨a,ha,hax⟩
    exact ⟨algebraVector τ a,⟨a,ha,rfl⟩,(constant_vectorIn M τ ω a).symm.trans hax⟩
  · rintro ⟨y,⟨a,ha,rfl⟩,hy⟩
    exact ⟨a,ha,(constant_vectorIn M τ ω a).trans hy⟩
end Represented
section Abstract
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
variable (hτ : ∀ a b : A,τ (a*b)=τ (b*a))
include hτ in
lemma constant_bicommutant_contraction (hclosed : IsClosed {x : boundedSubspace τ ω | ∃ a : A, ‖a‖≤1 ∧ vectorIn τ ω (constantSequence a)=x})
    {T : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range ((leftRestricted τ ω).comp constantSequence))))
    (hsT : IsSelfAdjoint T) (hnT : ‖T‖≤1) :
    ∃ a : A, ‖a‖≤1 ∧ leftRestricted τ ω (constantSequence a)=T := by
  let φ := (leftRestricted τ ω).comp constantSequence
  have hx : T (sequenceVacuum τ ω)∈closure
      {x : boundedSubspace τ ω | ∃ a : A, ‖a‖≤1 ∧ vectorIn τ ω (constantSequence a)=x} := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨a,_,hna,ha⟩ := Kaplansky.range_selfAdjoint_contraction_finite_approx
      Unit φ hT hsT hnT (fun _ => sequenceVacuum τ ω) ε hε
    refine ⟨vectorIn τ ω (constantSequence a),⟨a,hna,rfl⟩,?_⟩
    rw [dist_eq_norm,norm_sub_rev]
    change ‖vectorIn τ ω (constantSequence a)-T (sequenceVacuum τ ω)‖<ε
    rw [←leftRestricted_vacuum]
    exact ha ()
  rw [hclosed.closure_eq] at hx
  obtain ⟨a,hna,ha⟩ := hx
  refine ⟨a,hna,bicommutant_eq_of_vacuum τ ω hτ _ _ ?_ ?_ ?_⟩
  · exact Set.subset_centralizer_centralizer (Set.mem_range_self (constantSequence a))
  · intro c hc
    apply hT c
    rintro _ ⟨b,rfl⟩
    exact hc _ ⟨constantSequence b,rfl⟩
  · simpa only [leftRestricted_vacuum] using ha
lemma constant_range_bicommutant_of_closed
    {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ) (hτ : ∀ a b : A,τ (a*b)=τ (b*a))
    (hclosed : IsClosed {x : boundedSubspace τ ω | ∃ a : A, ‖a‖≤1 ∧ vectorIn τ ω (constantSequence a)=x}) :
    Set.centralizer (Set.centralizer (Set.range ((leftRestricted τ ω).comp constantSequence)))=
      Set.range ((leftRestricted τ ω).comp constantSequence) := by
  exact BicommutantRange.operatorHom_range (H := boundedSubspace τ ω)
    ((leftRestricted τ ω).comp constantSequence) fun T hT hsT hnT =>
      (constant_bicommutant_contraction τ ω hτ hclosed hT hsT hnT).imp fun _ ha => ha.2
end Abstract
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
lemma constant_range_bicommutant (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (hnormal : NormalGNS.BoundedWOTContinuous M τ) :
    Set.centralizer (Set.centralizer (Set.range ((leftRestricted τ ω).comp constantSequence)))=
      Set.range ((leftRestricted τ ω).comp constantSequence) :=
  constant_range_bicommutant_of_closed τ ω hτ (constant_vector_unitball_isClosed M τ ω hnormal)
end Kadison.TracialSequence
end
end
end
end OAI
-- TraceEquivGNS
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.TraceEquivGNS
open TracialGNS
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable (e : A ≃⋆ₐ[ℂ] B) (τ : A →ₚ[ℂ] ℂ) (σ : B →ₚ[ℂ] ℂ)
  (htrace : ∀ a,σ (e a)=τ a)
omit [StarOrderedRing A] in
include htrace in
lemma vector_trace (a : A) : τ a=inner ℂ (vacuum σ)
    ((σ.gnsStarAlgHom.comp e.toStarAlgHom) a (vacuum σ)) := by
  rw [←htrace a]
  change σ (e a)=inner ℂ (algebraVector σ 1) (σ.gnsStarAlgHom (e a) (vacuum σ))
  rw [left_vacuum,←algebraVector_apply,inner_algebraVector,star_one,one_mul]
omit [PartialOrder A] [StarOrderedRing A] in
lemma dense_orbit : DenseRange (fun a : A => (σ.gnsStarAlgHom.comp e.toStarAlgHom) a (vacuum σ)) := by
  apply (dense_cyclic_orbit σ).mono
  rintro y ⟨b,rfl⟩
  exact ⟨e.symm b,by simp⟩
def unitary : τ.GNS ≃ₗᵢ[ℂ] σ.GNS :=
  VectorGNS.equivalence τ (σ.gnsStarAlgHom.comp e.toStarAlgHom) (vacuum σ)
    (vector_trace e τ σ htrace) (dense_orbit e σ)
lemma unitary_algebraVector (a : A) :
    unitary e τ σ htrace (algebraVector τ a)=algebraVector σ (e a) := by
  rw [unitary,VectorGNS.equivalence_algebraVector]
  exact left_vacuum σ (e a)
include e htrace in
lemma vector_unitball_closed (hc : IsClosed {x : σ.GNS | ∃ b : B,‖b‖≤1 ∧ algebraVector σ b=x}) :
    IsClosed {x : τ.GNS | ∃ a : A,‖a‖≤1 ∧ algebraVector τ a=x} := by
  have he : {x : τ.GNS | ∃ a : A,‖a‖≤1 ∧ algebraVector τ a=x} =
      (unitary e τ σ htrace) ⁻¹' {x : σ.GNS | ∃ b : B,‖b‖≤1 ∧ algebraVector σ b=x} := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨e a,by simpa only [StarAlgEquiv.norm_map] using ha,(unitary_algebraVector e τ σ htrace a).symm⟩
    · rintro ⟨b,hb,hbx⟩
      refine ⟨e.symm b,by simpa only [StarAlgEquiv.norm_map] using hb,?_⟩
      apply (unitary e τ σ htrace).injective
      rw [unitary_algebraVector,e.apply_symm_apply,hbx]
  rw [he]
  exact hc.preimage (unitary e τ σ htrace).continuous
end Kadison.TraceEquivGNS
end
end
end
end OAI
-- ConstantSequenceClosedTransport
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder Topology BoundedContinuousFunction
namespace Kadison.TracialSequence
open TracialGNS
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
lemma constant_vector_closed_of_GNS (hclosed : IsClosed {x : τ.GNS | ∃ a : A,‖a‖≤1 ∧ algebraVector τ a=x}) :
    IsClosed {x : boundedSubspace τ ω | ∃ a : A,‖a‖≤1 ∧ vectorIn τ ω (constantSequence a)=x} := by
  have heq (a : A) : vectorIn τ ω (constantSequence a)=constantIn τ ω (algebraVector τ a) := by
    apply Subtype.ext
    exact vector_const τ ω a
  have hc := (constantIn τ ω).isometry.isClosedEmbedding.isClosedMap _ hclosed
  suffices he : {x : boundedSubspace τ ω | ∃ a : A,‖a‖≤1 ∧ vectorIn τ ω (constantSequence a)=x} =
      (constantIn τ ω) '' {x : τ.GNS | ∃ a : A,‖a‖≤1 ∧ algebraVector τ a=x} by
    rw [he]
    exact hc
  ext x
  constructor
  · rintro ⟨a,ha,hax⟩
    exact ⟨algebraVector τ a,⟨a,ha,rfl⟩,(heq a).symm.trans hax⟩
  · rintro ⟨y,⟨a,ha,rfl⟩,hy⟩
    exact ⟨a,ha,(heq a).trans hy⟩
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (e : A ≃⋆ₐ[ℂ] M) (σ : M →ₚ[ℂ] ℂ)
lemma constant_range_bicommutant_of_equiv (hτ : ∀ a b : A,τ (a*b)=τ (b*a))
    (htrace : ∀ a,σ (e a)=τ a) (hnormal : NormalGNS.BoundedWOTContinuous M σ) :
    Set.centralizer (Set.centralizer (Set.range ((leftRestricted τ ω).comp constantSequence)))=Set.range ((leftRestricted τ ω).comp constantSequence) := by
  apply constant_range_bicommutant_of_closed τ ω hτ
  apply constant_vector_closed_of_GNS τ ω
  exact TraceEquivGNS.vector_unitball_closed e τ σ htrace
    (NormalGNS.vector_unitball_isClosed M σ hnormal)
end Kadison.TracialSequence
end
end
end
end OAI
-- UnitarySequence
namespace OAI
noncomputable section
open scoped ComplexOrder Topology BoundedContinuousFunction
open Filter
namespace Kadison.TracialSequence
open FinitePatching FinitePatching.Words
variable {A : Type} [CStarAlgebra A]
local instance unitarySequenceOrder : PartialOrder (ℕ →ᵇ A) := CStarAlgebra.spectralOrder _
local instance unitarySequenceStarOrderedRing : StarOrderedRing (ℕ →ᵇ A) :=
  CStarAlgebra.spectralOrderedRing _
def boundedUnitary (u : ℕ → unitary A) : unitary (ℕ →ᵇ A) :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n => (u n:A)) 1
    (fun n => (PartialUnitary.ofUnitary (u n)).norm_le_one),by
    constructor <;> ext n
    · exact (u n).property.1
    · exact (u n).property.2⟩
@[simp] lemma boundedUnitary_apply (u : ℕ → unitary A) (n : ℕ) :
    ((boundedUnitary u : ℕ →ᵇ A) n)=(u n:A) := rfl
def evalSequence (n : ℕ) : (ℕ →ᵇ A) →⋆ₐ[ℂ] A where
  toFun a := a n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl
lemma eval_partialUnitary (u : ℕ → unitary A) (n : ℕ) :
    (PartialUnitary.ofUnitary (boundedUnitary u)).map (evalSequence n)=
      PartialUnitary.ofUnitary (u n) := PartialUnitary.ext rfl
lemma eval_power (u : ℕ → unitary A) (k : ℤ) (n : ℕ) :
    ((PartialUnitary.ofUnitary (boundedUnitary u)).power k) n=
      (PartialUnitary.ofUnitary (u n)).power k := by
  change evalSequence n _=_
  rw [PartialUnitary.map_power,eval_partialUnitary]
lemma eval_word {J K : Type*} (u : ℕ → unitary A) (x : J → A) (k : K → ℤ)
    (l : List (Letter J K)) (n : ℕ) :
    (word (constantSequence ∘ x) k (PartialUnitary.ofUnitary (boundedUnitary u)) l) n=
      word x k (PartialUnitary.ofUnitary (u n)) l := by
  change evalSequence n _=_
  rw [map_word,eval_partialUnitary]
  rfl
def sequenceUnitary {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ) (u : ℕ → unitary A) :
    unitary (boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω) :=
  ⟨leftRestricted τ ω (boundedUnitary u),Unitary.map_mem (leftRestricted τ ω) (boundedUnitary u).property⟩
private lemma sequence_partial_map {A : Type} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
    (u : ℕ → unitary A) :
    PartialUnitary.map (B := boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)
      (by exact leftRestricted τ ω) (PartialUnitary.ofUnitary (boundedUnitary u)) =
      PartialUnitary.ofUnitary (by exact sequenceUnitary τ ω u) := by
  apply PartialUnitary.ext
  rfl
private lemma trace_left_zero_of_tendsto {A : Type} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
    (hω : (ω : Filter ℕ) ≤ atTop) (a : ℕ →ᵇ A)
    (hlim : Tendsto (fun n => τ (a n)) atTop (𝓝 0)) :
    sequenceTrace τ ω (leftRestricted τ ω a) = 0 :=
  tendsto_nhds_unique (tendsto_trace τ ω a) (hlim.mono_left hω)
private lemma sequence_power_map {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ) (u : ℕ → unitary A) (k : ℤ) :
    leftRestricted τ ω ((PartialUnitary.ofUnitary (boundedUnitary u)).power k) =
      (PartialUnitary.ofUnitary (by exact sequenceUnitary τ ω u)).power k := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact map_one (leftRestricted τ ω)
    | succ n =>
      change leftRestricted τ ω ((boundedUnitary u : ℕ →ᵇ A) ^ (n + 1)) =
        (leftRestricted τ ω (boundedUnitary u)) ^ (n + 1)
      exact map_pow (leftRestricted τ ω) (boundedUnitary u : ℕ →ᵇ A) (n + 1)
  | negSucc n =>
    change leftRestricted τ ω (star (boundedUnitary u : ℕ →ᵇ A) ^ (n + 1)) =
      (star (leftRestricted τ ω (boundedUnitary u))) ^ (n + 1)
    exact (map_pow (leftRestricted τ ω) (star (boundedUnitary u : ℕ →ᵇ A)) (n + 1)).trans
      (congrArg (fun a : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω => a ^ (n + 1))
        (map_star (leftRestricted τ ω) (boundedUnitary u : ℕ →ᵇ A)))
private lemma sequence_word_map {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ) (u : ℕ → unitary A)
    {J K : Type*} (x : J → A) (k : K → ℤ) (l : List (Letter J K)) :
    leftRestricted τ ω (word (constantSequence ∘ x) k (PartialUnitary.ofUnitary (boundedUnitary u)) l) =
      word (((leftRestricted τ ω).comp constantSequence) ∘ x) k
        (PartialUnitary.ofUnitary (by exact sequenceUnitary τ ω u)) l := by
  have hs (s : Slot K) :
      leftRestricted τ ω (slotPower k (PartialUnitary.ofUnitary (boundedUnitary u)) s) =
        slotPower k (PartialUnitary.ofUnitary (by exact sequenceUnitary τ ω u)) s := by
    cases s with
    | none => exact map_one (leftRestricted τ ω)
    | some s =>
      cases s with
      | none => exact map_one (leftRestricted τ ω)
      | some i => exact sequence_power_map τ ω u (k i)
  have hl (i : Letter J K) :
      leftRestricted τ ω (letter (constantSequence ∘ x) k
        (PartialUnitary.ofUnitary (boundedUnitary u)) i) =
      letter (((leftRestricted τ ω).comp constantSequence) ∘ x) k
        (PartialUnitary.ofUnitary (by exact sequenceUnitary τ ω u)) i := by
    exact (map_mul (leftRestricted τ ω) (constantSequence (x i.1))
      (slotPower k (PartialUnitary.ofUnitary (boundedUnitary u)) i.2)).trans
      (congrArg (fun a : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω =>
        leftRestricted τ ω (constantSequence (x i.1)) * a) (hs i.2))
  induction l with
  | nil => exact map_one (leftRestricted τ ω)
  | cons i l ih =>
    exact (map_mul (leftRestricted τ ω)
      (letter (constantSequence ∘ x) k (PartialUnitary.ofUnitary (boundedUnitary u)) i)
      (word (constantSequence ∘ x) k (PartialUnitary.ofUnitary (boundedUnitary u)) l)).trans
      (congrArg₂ (fun a b : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω => a * b)
        (hl i) ih)
private lemma trace_sequence_power {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
    (hω : (ω : Filter ℕ)≤atTop) (u : ℕ → unitary A) (k : ℤ)
    (hlim : Tendsto (fun n => τ ((PartialUnitary.ofUnitary (u n)).power k)) atTop (𝓝 0)) :
    sequenceTrace τ ω ((PartialUnitary.ofUnitary
      (by exact sequenceUnitary τ ω u)).power k)=0 := by
  have hz := trace_left_zero_of_tendsto τ ω hω
    ((PartialUnitary.ofUnitary (boundedUnitary u)).power k)
    (Filter.Tendsto.congr (fun n => congrArg τ (eval_power u k n).symm) hlim)
  have he := sequence_power_map τ ω u k
  exact (congrArg (fun T : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω =>
    sequenceTrace τ ω T) he).symm.trans hz
private lemma trace_sequence_word {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
    {J K : Type*} (hω : (ω : Filter ℕ)≤atTop) (u : ℕ → unitary A)
    (x : J → A) (k : K → ℤ) (l : List (Letter J K))
    (hlim : Tendsto (fun n => τ (word x k (PartialUnitary.ofUnitary (u n)) l)) atTop (𝓝 0)) :
    sequenceTrace τ ω (word (((leftRestricted τ ω).comp constantSequence) ∘ x) k
      (PartialUnitary.ofUnitary
        (by exact sequenceUnitary τ ω u)) l)=0 := by
  have hz := trace_left_zero_of_tendsto τ ω hω
    (word (constantSequence ∘ x) k (PartialUnitary.ofUnitary (boundedUnitary u)) l)
    (Filter.Tendsto.congr (fun n => congrArg τ (eval_word u x k l n).symm) hlim)
  have he := sequence_word_map τ ω u x k l
  exact (congrArg (fun T : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω =>
    sequenceTrace τ ω T) he).symm.trans hz
end Kadison.TracialSequence
end
end OAI
-- WordScaling
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder Topology
open Filter
namespace Kadison.FinitePatching.Words
variable {A J K : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
omit [PartialOrder A] [StarOrderedRing A] in
lemma letter_smul (x : J → A) (c : J → ℂ) (k : K → ℤ) (v : PartialUnitary A) (i : Letter J K) :
    letter (fun j => c j • x j) k v i=c i.1 • letter x k v i := by
  simp only [letter,smul_mul_assoc]
omit [PartialOrder A] [StarOrderedRing A] in
lemma word_smul (x : J → A) (c : J → ℂ) (k : K → ℤ) (v : PartialUnitary A)
    (l : List (Letter J K)) :
    word (fun j => c j • x j) k v l=(l.map (fun i => c i.1)).prod • word x k v l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [word_cons,letter_smul,ih,List.map_cons,List.prod_cons,
      smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm]
omit [StarOrderedRing A] in
lemma moment_limit_of_contractions (τ : A →ₚ[ℂ] ℂ) (k : K → ℤ) (v : ℕ → PartialUnitary A)
    (hlim : ∀ x : J → A,(∀ j,‖x j‖≤1) → (∀ j,τ (x j)=0) →
      ∀ l : List (Letter J K),l≠[] → Valid l →
        Tendsto (fun n => τ (word x k (v n) l)) atTop (𝓝 0))
    (x : J → A) (hx : ∀ j,τ (x j)=0)
    (l : List (Letter J K)) (hl : l≠[]) (hv : Valid l) :
    Tendsto (fun n => τ (word x k (v n) l)) atTop (𝓝 0) := by
  let c : J → ℂ := fun j => ((‖x j‖+1 : ℝ):ℂ)
  let y : J → A := fun j => (c j)⁻¹ • x j
  have hc (j : J) : c j≠0 := by
    dsimp [c]
    exact_mod_cast (show ‖x j‖+1≠0 by positivity)
  have hy (j : J) : ‖y j‖≤1 := by
    dsimp [y,c]
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    apply (inv_mul_le_iff₀ (by positivity : 0<‖x j‖+1)).mpr
    linarith
  have hyc (j : J) : τ (y j)=0 := by simp [y,map_smul,hx]
  have he : (fun j => c j • y j)=x := by
    funext j
    simp [y,smul_smul,hc]
  have h := (hlim y hy hyc l hl hv).const_smul ((l.map (fun i => c i.1)).prod)
  have hword (n : ℕ) : τ (word x k (v n) l)=
      ((l.map (fun i => c i.1)).prod) • τ (word y k (v n) l) := by
    rw [←he,word_smul,map_smul]
  simpa only [smul_zero,←hword] using h
end Kadison.FinitePatching.Words
end
end
end
end OAI
-- FreeSequenceUnitary
namespace OAI
noncomputable section
open scoped ComplexOrder Topology BoundedContinuousFunction
open Filter
namespace Kadison.TracialSequence
open FinitePatching FinitePatching.Words FinitePatching.ConjugatedWords
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
lemma sequenceUnitary_free (hτ : ∀ a b : A,τ (a*b)=τ (b*a))
    (hω : (ω : Filter ℕ)≤atTop) (u : ℕ → unitary A)
    (hlim : ∀ (J : Type) (x : J → A),(∀ j,‖x j‖≤1) → (∀ j,τ (x j)=0) →
      ∀ l : List (Letter J Bool),l≠[] → Valid l →
        Tendsto (fun n => τ (word x signPower (PartialUnitary.ofUnitary (u n)) l)) atTop (𝓝 0)) :
    FreeMoments.Free (pair (A := A) (B := boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)
      ((leftRestricted τ ω).comp constantSequence) (sequenceUnitary τ ω u))
      (sequenceTrace τ ω).toLinearMap := by
  apply free_of_centered_unitary_words (A := A) (B := boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)
    _ _ (leftRestricted τ ω).range (sequenceTrace τ ω).toLinearMap
    τ.toLinearMap
  · exact ⟨boundedUnitary u,rfl⟩
  · intro a
    exact ⟨constantSequence a,rfl⟩
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    change sequenceTrace τ ω (leftRestricted τ ω a * leftRestricted τ ω b)=
      sequenceTrace τ ω (leftRestricted τ ω b * leftRestricted τ ω a)
    exact (congrArg (fun T : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω =>
      sequenceTrace τ ω T) (map_mul (leftRestricted τ ω) a b)).symm.trans
        ((trace_mul τ ω hτ a b).trans
          (congrArg (fun T : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω =>
            sequenceTrace τ ω T) (map_mul (leftRestricted τ ω) b a)))
  · exact trace_constant τ ω
  · intro J x hx l hl hv
    apply trace_sequence_word τ ω hω u x signPower l
    exact moment_limit_of_contractions τ signPower (fun n => PartialUnitary.ofUnitary (u n))
      (hlim J) x hx l hl hv
section Relative
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M R : VonNeumannAlgebra H) (hRM : R≤M)
variable (τ : M →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
def restrictBoundedUnitary (u : ℕ → unitary M) (hu : ∀ n,((u n:M):H →L[ℂ] H)∈R) : ℕ →ᵇ R :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n => ⟨u n,hu n⟩) 1
    (fun n => (PartialUnitary.ofUnitary (u n)).norm_le_one)
lemma map_restrictBoundedUnitary (u : ℕ → unitary M) (hu : ∀ n,((u n:M):H →L[ℂ] H)∈R) :
    mapSequence (NormalSubalgebra.inclusion M R hRM) (restrictBoundedUnitary M R u hu)=boundedUnitary u := by
  ext n
  rfl
lemma sequenceUnitary_in_relative_range (u : ℕ → unitary M)
    (hu : ∀ n,((u n:M):H →L[ℂ] H)∈R) :
    (sequenceUnitary τ ω u : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)∈
      Set.range ((leftRestricted τ ω).comp (mapSequence (NormalSubalgebra.inclusion M R hRM))) := by
  refine ⟨restrictBoundedUnitary M R u hu,?_⟩
  change leftRestricted τ ω (mapSequence _ _)=leftRestricted τ ω (boundedUnitary u)
  exact congrArg (leftRestricted τ ω) (map_restrictBoundedUnitary M R hRM u hu)
lemma constant_in_relative_range (a : M) (ha : (a:H →L[ℂ] H)∈R) :
    leftRestricted τ ω (constantSequence a)∈
      Set.range ((leftRestricted τ ω).comp (mapSequence (NormalSubalgebra.inclusion M R hRM))) := by
  refine ⟨constantSequence (⟨a,ha⟩ : R),?_⟩
  change leftRestricted τ ω (mapSequence _ _)=leftRestricted τ ω (constantSequence a)
  congr 1
end Relative
end Kadison.TracialSequence
end
end OAI
-- UnitaryEquivMoments
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder Topology BoundedContinuousFunction
open Filter
namespace Kadison.TracialSequence
open FinitePatching FinitePatching.Words FinitePatching.ConjugatedWords
variable {A B : Type} [CStarAlgebra A] [CStarAlgebra B]
def pullUnitary (e : A ≃⋆ₐ[ℂ] B) (u : unitary B) : unitary A :=
  ⟨e.symm u,Unitary.map_mem e.symm.toStarAlgHom u.property⟩
lemma map_pullUnitary (e : A ≃⋆ₐ[ℂ] B) (u : unitary B) :
    (PartialUnitary.ofUnitary (pullUnitary e u)).map e.toStarAlgHom=PartialUnitary.ofUnitary u := by
  rw [PartialUnitary.map_ofUnitary]
  congr 1
  apply Subtype.ext
  exact e.apply_symm_apply u
lemma word_pullUnitary {J K : Type} (e : A ≃⋆ₐ[ℂ] B) (u : unitary B)
    (x : J → A) (k : K → ℤ) (l : List (Letter J K)) :
    e (word x k (PartialUnitary.ofUnitary (pullUnitary e u)) l)=
      word (e ∘ x) k (PartialUnitary.ofUnitary u) l := by
  rw [show e (word x k (PartialUnitary.ofUnitary (pullUnitary e u)) l)=
    word (e ∘ x) k ((PartialUnitary.ofUnitary (pullUnitary e u)).map e.toStarAlgHom) l from
    map_word e.toStarAlgHom x k _ l,map_pullUnitary]
variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
lemma pullUnitary_moment_limits (e : A ≃⋆ₐ[ℂ] B) (τ : A →ₚ[ℂ] ℂ) (σ : B →ₚ[ℂ] ℂ)
    (htrace : ∀ a,σ (e a)=τ a) (u : ℕ → unitary B)
    (hu : ∀ (J : Type) (x : J → B),(∀ j,‖x j‖≤1) → (∀ j,σ (x j)=0) →
      ∀ l : List (Letter J Bool),l≠[] → Valid l →
        Tendsto (fun n => σ (word x signPower (PartialUnitary.ofUnitary (u n)) l)) atTop (𝓝 0)) :
    ∀ (J : Type) (x : J → A),(∀ j,‖x j‖≤1) → (∀ j,τ (x j)=0) →
      ∀ l : List (Letter J Bool),l≠[] → Valid l →
        Tendsto (fun n => τ (word x signPower (PartialUnitary.ofUnitary (pullUnitary e (u n))) l)) atTop (𝓝 0) := by
  intro J x hx hxc l hl hv
  have hh := hu J (e ∘ x) (fun j => by simpa only [Function.comp_apply,StarAlgEquiv.norm_map] using hx j)
    (fun j => (htrace (x j)).trans (hxc j)) l hl hv
  convert hh using 1
  funext n
  rw [←htrace,word_pullUnitary]
section Relative
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M R : VonNeumannAlgebra H) (hRM : R≤M) (e : A ≃⋆ₐ[ℂ] M) (j : R →⋆ₐ[ℂ] A)
    (hj : ∀ q,e (j q)=NormalSubalgebra.inclusion M R hRM q)
    (τ : A →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
include hRM hj in
lemma pullUnitary_in_relative_range (u : ℕ → unitary M)
    (hu : ∀ n,((u n:M):H →L[ℂ] H)∈R) :
    (sequenceUnitary τ ω (fun n => pullUnitary e (u n)) : boundedSubspace τ ω →L[ℂ] boundedSubspace τ ω)∈
      Set.range ((leftRestricted τ ω).comp (mapSequence j)) := by
  have he : mapSequence j (restrictBoundedUnitary M R u hu)=boundedUnitary (fun n => pullUnitary e (u n)) := by
    ext n
    apply e.injective
    change e (j ⟨u n,hu n⟩)=e (e.symm (u n))
    rw [hj,e.apply_symm_apply]
    rfl
  exact ⟨restrictBoundedUnitary M R u hu,congrArg (leftRestricted τ ω) he⟩
end Relative
end Kadison.TracialSequence
end
end
end
end OAI
-- RelativeEquivFreePosition
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder Matrix.Norms.L2Operator Topology
open Filter
namespace Kadison.TracialSequence
open FinitePatching FinitePatching.ConjugatedWords
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (M R : VonNeumannAlgebra H) (hRM : R ≤ M) (e : A ≃⋆ₐ[ℂ] M) (j : R →⋆ₐ[ℂ] A)
    (hj : ∀ q,e (j q)=NormalSubalgebra.inclusion M R hRM q)
variable (τ : A →ₚ[ℂ] ℂ) (σ : M →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
variable (size : ℕ → ℕ)
variable (stage : ∀ n,Matrix (Fin (size n+1)) (Fin (size n+1)) ℂ →⋆ₐ[ℂ] M)
variable (inc : ∀ {n m : ℕ},n ≤ m → Matrix (Fin (size n+1)) (Fin (size n+1)) ℂ →⋆ₐ[ℂ]
  Matrix (Fin (size m+1)) (Fin (size m+1)) ℂ)
include hRM hj in
theorem exists_freeCornerPosition_of_equiv_tower [TopologicalSpace.SeparableSpace σ.GNS]
    (htrace : ∀ a,σ (e a)=τ a)
    (hτ : ∀ a b : A,τ (a*b)=τ (b*a)) (hσ : ∀ a b : M,σ (a*b)=σ (b*a))
    (hω : (ω : Filter ℕ) ≤ atTop)
    (hnormal : NormalGNS.BoundedWOTContinuous M σ)
    (hfaith : ∀ a : M,σ (star a*a)=0 → a=0) (hone : τ 1=1)
    (hirr : ∀ b : M,(∀ n (a : Matrix (Fin (size n+1)) (Fin (size n+1)) ℂ),
      stage n a*b=b*stage n a) → ∃ c : ℂ,b=algebraMap ℂ M c)
    (hstage : ∀ n a,(stage n a : H →L[ℂ] H)∈R)
    (hinc : ∀ n m (h : n ≤ m) a,stage m (inc h a)=stage n a)
    (hgrow : Tendsto (fun n => (size n+1:ℝ)) atTop atTop)
    (hdiffuse : DiffuseProjection.HasNoMinimalProjections R) :
    Nonempty (FreeCornerPosition τ ω R j) := by
  have hσone : σ 1=1 := by rw [←map_one e,htrace,hone]
  have hmono : ∀ {n m : ℕ},n ≤ m → (stage n).range ≤ (stage m).range := by
    intro n m h a ha
    obtain ⟨b,rfl⟩ := ha
    exact ⟨inc h b,hinc n m h b⟩
  obtain ⟨u,huR,_,huword⟩ := exists_all_unitary_tests M R hRM σ hσ stage hmono
    hnormal hfaith hσone hirr (by simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using hgrow)
    hstage hdiffuse
  let v := fun n => pullUnitary e (u n)
  have hfree := sequenceUnitary_free τ ω hτ hω v (pullUnitary_moment_limits e τ σ htrace u (by
    intro J x hx hxc l hl hv
    exact huword J Bool x signPower hx hxc (by intro b; cases b <;> norm_num [signPower]) l hl hv))
  let stageA := fun n => e.symm.toStarAlgHom.comp (stage n)
  have hfaithA (a : A) (ha : τ (star a*a)=0) : a=0 := by
    apply (show Function.Injective e from e.injective)
    rw [map_zero]
    apply hfaith
    rw [←map_star e,←map_mul e,htrace,ha]
  have hirrA (b : A) (hb : ∀ n a,stageA n a*b=b*stageA n a) :
      ∃ c : ℂ,b=algebraMap ℂ A c := by
    obtain ⟨c,hc⟩ := hirr (e b) (by
      intro n a
      have hh := congrArg e (hb n a)
      have hsa : e (stageA n a)=stage n a := e.apply_symm_apply _
      simpa only [map_mul,hsa] using hh)
    refine ⟨c,(show Function.Injective e from e.injective) ?_⟩
    rw [Algebra.algebraMap_eq_smul_one,map_smul,map_one]
    exact hc
  have hstageA (n : ℕ) (a : Matrix (Fin (size n+1)) (Fin (size n+1)) ℂ) : stageA n a∈Set.range j := by
    refine ⟨⟨stage n a,hstage n a⟩,(show Function.Injective e from e.injective) ?_⟩
    rw [hj]
    change (stage n a)=e (e.symm (stage n a))
    rw [e.apply_symm_apply]
  apply freeCornerPosition_of_unitary_abstract R j τ ω size stageA inc hτ hω
    (constant_range_bicommutant_of_equiv τ ω M e σ hτ htrace hnormal) hfaithA hone hirrA hstageA
    (fun n m h a => congrArg e.symm (hinc n m h a)) _ (sequenceUnitary τ ω v)
    (pullUnitary_in_relative_range M R hRM e j hj τ ω u huR) hfree
  intro n q
  have he := (tendsto_atTop.1 hgrow) (q:ℝ)
  obtain ⟨m,hmq,hmn⟩ := (he.and (eventually_ge_atTop n)).exists
  exact ⟨m,hmn,by exact_mod_cast hmq⟩
end Kadison.TracialSequence
end
end
end
end OAI
-- NormalizedTowerFreePosition
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology ComplexOrder Matrix.Norms.L2Operator
open Filter
namespace Kadison.TracialSequence
open MatrixTower
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (M R : VonNeumannAlgebra H) [Nontrivial M] (hRM : R ≤ M)
  (e : A ≃⋆ₐ[ℂ] M) (j : R →⋆ₐ[ℂ] A)
  (hj : ∀ q,e (j q)=NormalSubalgebra.inclusion M R hRM q)
variable (τ : A →ₚ[ℂ] ℂ) (σ : M →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
variable (E : ℕ → Stage M) (hE : Monotone (fun n => (E n).hom.range))
include hRM hj hE in
theorem exists_freeCornerPosition_of_equiv_stages [TopologicalSpace.SeparableSpace σ.GNS]
    (htrace : ∀ a,σ (e a)=τ a)
    (hτ : ∀ a b : A,τ (a*b)=τ (b*a)) (hσ : ∀ a b : M,σ (a*b)=σ (b*a))
    (hω : (ω : Filter ℕ) ≤ atTop)
    (hnormal : NormalGNS.BoundedWOTContinuous M σ)
    (hfaith : ∀ a : M,σ (star a*a)=0 → a=0) (hone : τ 1=1)
    (hirr : ∀ b : M,(∀ n a,(E n).hom a*b=b*(E n).hom a) →
      ∃ c : ℂ,b=algebraMap ℂ M c)
    (hstage : ∀ n a,((E n).hom a : H →L[ℂ] H)∈R)
    (hgrow : Tendsto (fun n => (Fintype.card (E n).I:ℝ)) atTop atTop)
    (hdiffuse : DiffuseProjection.HasNoMinimalProjections R) :
    Nonempty (FreeCornerPosition τ ω R j) := by
  apply exists_freeCornerPosition_of_equiv_tower M R hRM e j hj τ σ ω
    (normalizedSize M E) (normalizedStage M E) (normalizedInclusion M E hE)
    htrace hτ hσ hω hnormal hfaith hone _ _
    (fun n m h a => normalizedInclusion_commutes M E hE h a) _ hdiffuse
  · intro b hb
    apply hirr b
    intro n a
    have hh := hb n ((matrixIndexEquiv (normalizedIndex M E n)).symm a)
    change (E n).hom ((matrixIndexEquiv (normalizedIndex M E n))
      ((matrixIndexEquiv (normalizedIndex M E n)).symm a))*b=
      b*(E n).hom ((matrixIndexEquiv (normalizedIndex M E n))
      ((matrixIndexEquiv (normalizedIndex M E n)).symm a)) at hh
    simpa only [StarAlgEquiv.apply_symm_apply] using hh
  · intro n a
    exact hstage n (matrixIndexEquiv (normalizedIndex M E n) a)
  · convert hgrow using 1
    ext n
    exact_mod_cast normalizedSize_succ M E n
end Kadison.TracialSequence
end
end
end
end OAI
-- MatrixFreePositionProducer
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology ComplexOrder Matrix.Norms.L2Operator
open Filter
namespace Kadison.MatrixTower
open OperatorAmplification TracialSequence
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type) [Fintype ι] (i₀ : ι) (M : VonNeumannAlgebra H) [Nontrivial M]
local instance matrixFreePositionProducerDecidableEq : DecidableEq ι := Classical.decEq ι
variable (E : ℕ → Stage M) (τ : M →ₚ[ℂ] ℂ) (ω : Ultrafilter ℕ)
theorem exists_matrix_freeCornerPosition [TopologicalSpace.SeparableSpace τ.GNS]
    (hE : Monotone (fun n => (E n).hom.range))
    (hsize : ∀ n,n+1 ≤ Fintype.card (E n).I)
    (hirr : ∀ a : M,(∀ n b,(E n).hom b*a=a*(E n).hom b) → ∃ z : ℂ,a=z • (1:M))
    (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (h1 : τ 1=1)
    (hω : (ω : Filter ℕ) ≤ atTop) :
    Nonempty (FreeCornerPosition (MatrixGNS.trace (ι:=ι) τ) ω
      (matrixVonNeumann ι i₀ (generated M E))
      (matrixInclusion ι i₀ M (generated M E) (generated_le M E))) := by
  let : Nonempty ι := ⟨i₀⟩
  let P := matrixVonNeumann ι i₀ M
  let R := generated M E
  let Q := matrixVonNeumann ι i₀ R
  let σ := matrixTrace ι i₀ M τ
  let F := fun n => amplifiedStage ι i₀ M (E n)
  let : Nontrivial P := (diagonalHom_injective ι i₀ M).nontrivial
  let U := standardMatrixUnitary ι i₀ M τ
  let : TopologicalSpace.SeparableSpace σ.GNS :=
    U.symm.surjective.denseRange.separableSpace U.symm.continuous
  have hQP : Q ≤ P := matrixVonNeumann_mono ι i₀ (generated_le M E)
  have hj (q : Q) : matrixEquiv ι i₀ M
      (matrixInclusion ι i₀ M R (generated_le M E) q)=NormalSubalgebra.inclusion P Q hQP q := by
    change matrixEquiv ι i₀ M ((matrixEquiv ι i₀ M).symm _)=_
    rw [StarAlgEquiv.apply_symm_apply]
    rfl
  have hQdiff : DiffuseProjection.HasNoMinimalProjections Q := by
    let ρ := NormalSubalgebra.trace M R (generated_le M E) τ
    apply matrix_diffuse_of_stages ι i₀ R (generated_factor M E hirr) ρ
      (NormalSubalgebra.tracial M R (generated_le M E) τ hτ)
      (NormalSubalgebra.faithful M R (generated_le M E) τ hfaith)
      (NormalSubalgebra.one M R (generated_le M E) τ h1) (generatedStage M E)
    intro N
    exact ⟨N,lt_of_lt_of_le (Nat.lt_succ_self N) (hsize N)⟩
  apply exists_freeCornerPosition_of_equiv_stages P Q hQP (matrixEquiv ι i₀ M)
    (matrixInclusion ι i₀ M R (generated_le M E)) hj (MatrixGNS.trace (ι:=ι) τ) σ ω F
    (amplifiedStage_monotone ι i₀ M E hE)
    (matrixTrace_equiv ι i₀ M τ) (MatrixGNS.trace_mul τ hτ)
    (matrixTrace_tracial ι i₀ M τ hτ) hω (matrixTrace_normal ι i₀ M τ hnormal)
    (matrixTrace_faithful ι i₀ M τ hfaith) (MatrixGNS.trace_one τ h1)
    (amplifiedStage_irreducible ι i₀ M E hirr) _ _ hQdiff
  · intro n a
    apply amplifiedStage_in_relative ι i₀ M E R _ n a
    intro k b
    exact stage_mem M E k b
  · apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    have hc : 1 ≤ Fintype.card ι := Fintype.card_pos
    have hcard : n ≤ Fintype.card (F n).I := by
      rw [amplifiedStage_size]
      exact (Nat.le_succ n).trans ((hsize n).trans (Nat.le_mul_of_pos_left _ hc))
    exact_mod_cast hcard
end Kadison.MatrixTower
end
end
end
end OAI
-- FiniteStandardUnconditional
namespace OAI
noncomputable section
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator Topology
open Filter
namespace Kadison.MatrixTower
open OperatorAmplification TracialSequence CyclicColumns HilbertPadding
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) [Nontrivial M]
variable (τ : M →ₚ[ℂ] ℂ)
omit [Nontrivial M] in
theorem exists_irreducible_stage_tower [TopologicalSpace.SeparableSpace τ.GNS]
    (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (hone : τ 1=1)
    (hfac : FactorCorner.IsFactor M) (hdiffuse : DiffuseProjection.HasNoMinimalProjections M) :
    ∃ E : ℕ → Stage M, Monotone (fun n => (E n).hom.range) ∧
      (∀ n,n+1 ≤ Fintype.card (E n).I) ∧
      (∀ a : M,(∀ n b,(E n).hom b*a=a*(E n).hom b) → ∃ z : ℂ,a=z • (1:M)) := by
  obtain ⟨x,hx,hxden⟩ := exists_selfAdjoint_dense_sequence M τ
  let E := tower M τ hτ hnormal hfaith hone hfac hdiffuse x hx
  refine ⟨E,tower_increasing M τ hτ hnormal hfaith hone hfac hdiffuse x hx,
    tower_size M τ hτ hnormal hfaith hone hfac hdiffuse x hx,?_⟩
  intro a ha
  refine ⟨τ a,?_⟩
  exact scalar_of_commutes M τ hτ hone x hxden E
    (fun j _ hε => tower_requirement M τ hτ hnormal hfaith hone hfac hdiffuse x hx j hε)
    hfaith a ha
variable (ι : Type) [Fintype ι] [Nonempty ι]
local instance finiteStandardUnconditionalIndexDecidableEq : DecidableEq ι := Classical.decEq ι
theorem finite_standard_bound [hsym : Fact OAI.Kadison.TracialSequence.SymmetryEstimate] [TopologicalSpace.SeparableSpace τ.GNS]
    (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (hone : τ 1=1)
    (hfac : FactorCorner.IsFactor M) (hdiffuse : DiffuseProjection.HasNoMinimalProjections M)
    (h : ℕ) (hh : 1 ≤ h)
    (Y : SumSpace (H:=τ.GNS) ι →L[ℂ] SumSpace (H:=τ.GNS) ι)
    (X : Matrix (Fin h) (Fin h) (SumSpace (H:=τ.GNS) ι →L[ℂ] SumSpace (H:=τ.GNS) ι))
    (hX : ∀ i j,X i j∈finiteStandardAlgebra ι M τ) :
    ‖diagonalAmplification h Y*matrixOperator h X-
      matrixOperator h X*diagonalAmplification h Y‖ ≤
      (3122*commutatorSeminorm (finiteStandardAlgebra ι M τ) Y)*‖matrixOperator h X‖ := by
  obtain ⟨E,hE,hsize,hirr⟩ := exists_irreducible_stage_tower M τ hτ hnormal hfaith hone hfac hdiffuse
  let k₀ : Fin h := ⟨0,lt_of_lt_of_le Nat.zero_lt_one hh⟩
  let i₀ : (Fin 2)×(Fin h⊕ι) := (0,Sum.inl k₀)
  let ω : Ultrafilter ℕ := Ultrafilter.of atTop
  have hω : (ω : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨F⟩ := exists_matrix_freeCornerPosition ((Fin 2)×(Fin h⊕ι)) i₀ M E τ ω
    hE hsize hirr hτ hnormal hfaith hone hω
  have bound := finite_standard_matrixOperator_bound ι h hh M E τ hnormal ω hω
  change _ at bound F
  delta finiteStandardMainInterfaceDoubledSumDecidableEq
    matrixFreePositionProducerDecidableEq at bound F
  exact bound F hE hirr hτ hfaith hone Y X hX
end Kadison.MatrixTower
end
end OAI
-- IntertwinerCompression
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder
open ContinuousLinearMap
namespace Kadison.IntertwinerCompression
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable {A : Type*} [CStarAlgebra A]
variable (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ψ : A →⋆ₐ[ℂ] (G →L[ℂ] G))
variable (T : H →L[ℂ] G) (hT : ∀ a,T.comp (φ a)=(ψ a).comp T)
def transfer (Y : H →L[ℂ] H) : G →L[ℂ] G := T.comp (Y.comp T.adjoint)
include hT
lemma adjoint_intertwines (a : A) : T.adjoint.comp (ψ a)=(φ a).comp T.adjoint := by
  have h := congrArg (fun U : H →L[ℂ] G => U.adjoint) (hT (star a))
  simpa only [adjoint_comp,map_star,star_eq_adjoint,adjoint_adjoint] using h.symm
lemma transfer_left (Y : H →L[ℂ] H) (a : A) :
    transfer T (φ a*Y)=ψ a*transfer T Y := by
  simp only [transfer,mul_def,←comp_assoc]
  rw [hT a]
lemma transfer_right (Y : H →L[ℂ] H) (a : A) :
    transfer T (Y*φ a)=transfer T Y*ψ a := by
  simp only [transfer,mul_def,comp_assoc]
  rw [adjoint_intertwines φ ψ T hT]
omit hT
lemma transfer_sub (Y Z : H →L[ℂ] H) : transfer T (Y-Z)=transfer T Y-transfer T Z := by
  simp only [transfer,comp_sub,sub_comp]
lemma transfer_norm_le (hcon : ‖T‖≤1) (Y : H →L[ℂ] H) : ‖transfer T Y‖≤‖Y‖ := by
  calc
    _≤‖T‖*(‖Y‖*‖T.adjoint‖) := (opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _≤1*(‖Y‖*1) := mul_le_mul hcon
      (mul_le_mul_of_nonneg_left (by simpa only [adjoint.norm_map] using hcon) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
    _=‖Y‖ := by ring
include hT
lemma transfer_commutator (Y : H →L[ℂ] H) (a : A) :
    transfer T (Y*φ a-φ a*Y)=transfer T Y*ψ a-ψ a*transfer T Y := by
  rw [transfer_sub,transfer_left φ ψ T hT,transfer_right φ ψ T hT]
lemma transfer_commutator_norm_le (hcon : ‖T‖≤1) (Y : H →L[ℂ] H) (a : A) :
    ‖transfer T Y*ψ a-ψ a*transfer T Y‖≤‖Y*φ a-φ a*Y‖ := by
  rw [←transfer_commutator φ ψ T hT]
  exact transfer_norm_le T hcon _
include hT
lemma amplify_intertwines (h : ℕ) (X : Matrix (Fin h) (Fin h) A) :
    (HilbertFiniteMaps.amplify (Fin h) T).comp (matrixOperator h (fun i j => φ (X i j)))=
      (matrixOperator h (fun i j => ψ (X i j))).comp (HilbertFiniteMaps.amplify (Fin h) T) := by
  ext x i
  change T (matrixOperator h (fun i j => φ (X i j)) x i)=
    matrixOperator h (fun i j => ψ (X i j)) (HilbertFiniteMaps.amplify (Fin h) T x) i
  rw [@Kadison.matrixOperator_apply H _ _ h (fun i j => φ (X i j)) x i,
    @Kadison.matrixOperator_apply G _ _ h (fun i j => ψ (X i j)) (HilbertFiniteMaps.amplify (Fin h) T x) i,
    map_sum]
  simp only [HilbertFiniteMaps.amplify_apply]
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg (fun U : H →L[ℂ] G => U (x j)) (hT (X i j))
omit hT
lemma amplify_transfer (h : ℕ) (Y : H →L[ℂ] H) :
    diagonalAmplification h (transfer T Y)=
      transfer (HilbertFiniteMaps.amplify (Fin h) T) (diagonalAmplification h Y) := by
  change HilbertFiniteMaps.amplify (Fin h) (transfer T Y)=_
  rw [transfer,HilbertFiniteMaps.amplify_comp,HilbertFiniteMaps.amplify_comp,
    HilbertFiniteMaps.amplify_adjoint]
  rfl
end Kadison.IntertwinerCompression
end
end
end
end OAI
-- IntertwinerMatrixTransfer
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder
open ContinuousLinearMap
namespace Kadison.IntertwinerCompression
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
lemma transfer_raw_commutator (T : H →L[ℂ] G) (A : H →L[ℂ] H) (B : G →L[ℂ] G)
    (hleft : T.comp A=B.comp T) (hright : T.adjoint.comp B=A.comp T.adjoint)
    (Y : H →L[ℂ] H) :
    transfer T (Y*A-A*Y)=transfer T Y*B-B*transfer T Y := by
  have hl : transfer T (A*Y)=B*transfer T Y := by
    simp only [transfer,mul_def,←comp_assoc]
    rw [hleft]
  have hr : transfer T (Y*A)=transfer T Y*B := by
    simp only [transfer,mul_def,comp_assoc]
    rw [hright]
  rw [transfer_sub,hl,hr]
lemma transfer_raw_commutator_norm_le (T : H →L[ℂ] G) (hcon : ‖T‖≤1)
    (A : H →L[ℂ] H) (B : G →L[ℂ] G)
    (hleft : T.comp A=B.comp T) (hright : T.adjoint.comp B=A.comp T.adjoint)
    (Y : H →L[ℂ] H) :
    ‖transfer T Y*B-B*transfer T Y‖≤‖Y*A-A*Y‖ := by
  rw [←transfer_raw_commutator T A B hleft hright]
  exact transfer_norm_le T hcon _
variable {A : Type*} [CStarAlgebra A]
variable (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ψ : A →⋆ₐ[ℂ] (G →L[ℂ] G))
variable (T : H →L[ℂ] G) (hT : ∀ a,T.comp (φ a)=(ψ a).comp T)
include hT
lemma pullback_matrix_commutator_norm_le (hcon : ‖T‖≤1) (h : ℕ)
    (X : Matrix (Fin h) (Fin h) A) (Z : G →L[ℂ] G) :
    ‖diagonalAmplification h (transfer T.adjoint Z)*matrixOperator h (fun i j => φ (X i j))-
      matrixOperator h (fun i j => φ (X i j))*diagonalAmplification h (transfer T.adjoint Z)‖≤
    ‖diagonalAmplification h Z*matrixOperator h (fun i j => ψ (X i j))-
      matrixOperator h (fun i j => ψ (X i j))*diagonalAmplification h Z‖ := by
  rw [amplify_transfer]
  apply transfer_raw_commutator_norm_le
  · exact (HilbertFiniteMaps.amplify_norm_le _ _).trans (by simpa only [adjoint.norm_map] using hcon)
  · exact amplify_intertwines ψ φ T.adjoint (adjoint_intertwines φ ψ T hT) h X
  · rw [←HilbertFiniteMaps.amplify_adjoint,adjoint_adjoint]
    exact amplify_intertwines φ ψ T hT h X
omit hT
lemma transfer_back (Y : H →L[ℂ] H) :
    transfer T.adjoint (transfer T Y)=(T.adjoint.comp T)*Y*(T.adjoint.comp T) := by
  simp only [transfer,adjoint_adjoint,mul_def,comp_assoc]
end Kadison.IntertwinerCompression
end
end
end
end OAI
-- IntertwinerSeminorm
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder
open ContinuousLinearMap
namespace Kadison.IntertwinerCompression
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
lemma seminorm_le_of_ball (Q : VonNeumannAlgebra G) (Z : G →L[ℂ] G) (δ : ℝ)
    (hball : ∀ b∈Q,‖b‖≤1 → ‖Z*b-b*Z‖≤δ) : commutatorSeminorm Q Z≤δ := by
  apply csSup_le
  · exact ⟨0,0,Q.zero_mem,by simp,by simp⟩
  rintro r ⟨b,hb,hbn,rfl⟩
  exact hball b hb hbn
lemma faithful_norm (M : VonNeumannAlgebra H)
    (ψ : M →⋆ₐ[ℂ] (G →L[ℂ] G)) (hinj : Function.Injective ψ) (a : M) : ‖ψ a‖=‖a‖ :=
  NonUnitalStarAlgHom.norm_map ψ.toNonUnitalStarAlgHom hinj a
lemma seminorm_le (M : VonNeumannAlgebra H) (Q : VonNeumannAlgebra G)
    (ψ : M →⋆ₐ[ℂ] (G →L[ℂ] G)) (hinj : Function.Injective ψ)
    (hrange : ∀ b∈Q,∃ a : M,ψ a=b)
    (T : H →L[ℂ] G) (hcon : ‖T‖≤1)
    (hT : ∀ a : M,T.comp (a:H →L[ℂ] H)=(ψ a).comp T) (Y : H →L[ℂ] H) :
    commutatorSeminorm Q (transfer T Y)≤commutatorSeminorm M Y := by
  apply seminorm_le_of_ball
  intro b hb hbn
  obtain ⟨a,rfl⟩ := hrange b hb
  have han : ‖(a:H →L[ℂ] H)‖≤1 := by
    change ‖a‖≤1
    have hn : ‖ψ a‖=‖a‖ := faithful_norm M ψ hinj a
    rwa [hn] at hbn
  exact (transfer_commutator_norm_le (A:=M) (H:=H) (G:=G) M.toStarSubalgebra.subtype ψ T hT hcon Y a).trans
    (commutator_bound_unitball M Y a.property han)
end Kadison.IntertwinerCompression
end
end
end
end OAI
-- RepresentationMatrixNorm
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
lemma matrixOperator_representation (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (h : ℕ)
    (X : Matrix (Fin h) (Fin h) A) :
    matrixOperator h (fun i j => φ (X i j))=
      CyclicColumns.matrixRepresentation φ (CStarMatrix.ofMatrix X) := rfl
lemma matrixOperator_representation_norm_le (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hφ : Function.Injective φ) (ψ : A →⋆ₐ[ℂ] (G →L[ℂ] G)) (h : ℕ)
    (X : Matrix (Fin h) (Fin h) A) :
    ‖matrixOperator h (fun i j => ψ (X i j))‖≤‖matrixOperator h (fun i j => φ (X i j))‖ := by
  rw [matrixOperator_representation,matrixOperator_representation,
    CyclicSpatial.matrixRepresentation_norm_eq φ hφ]
  exact CyclicColumns.matrixRepresentation_norm_le ψ _
lemma matrixOperator_subtype_norm_le (M : VonNeumannAlgebra H)
    (ψ : M →⋆ₐ[ℂ] (G →L[ℂ] G)) (h : ℕ)
    (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H)) (hX : ∀ i j,X i j∈M) :
    ‖matrixOperator h (fun i j => ψ ⟨X i j,hX i j⟩)‖≤‖matrixOperator h X‖ :=
  matrixOperator_representation_norm_le (A:=M) (H:=H) (G:=G)
    M.toStarSubalgebra.subtype Subtype.val_injective ψ h (fun i j => ⟨X i j,hX i j⟩)
end Kadison
end
end
end
end OAI
-- FiniteStandardCompression
namespace OAI
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.NormalRepresentation
open OperatorAmplification IntertwinerCompression MatrixTower
private lemma diagonal_compression_bound
    {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : VonNeumannAlgebra H) (π : M →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hπ : Function.Injective π) (ι : Type) [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (Q : VonNeumannAlgebra (SumSpace (H := K) ι))
    (hrange : ∀ b ∈ Q, ∃ a : M, diagonal (H := K) ι (π a) = b)
    (h : ℕ)
    (hbound : ∀ (Z : SumSpace (H := K) ι →L[ℂ] SumSpace (H := K) ι)
      (B : Matrix (Fin h) (Fin h) (SumSpace (H := K) ι →L[ℂ] SumSpace (H := K) ι)),
      (∀ i j, B i j ∈ Q) →
      ‖diagonalAmplification h Z * matrixOperator h B -
        matrixOperator h B * diagonalAmplification h Z‖ ≤
        (3122 * commutatorSeminorm Q Z) * ‖matrixOperator h B‖)
    (T : H →L[ℂ] SumSpace (H := K) ι) (hcon : ‖T‖ ≤ 1)
    (hT : ∀ a : M, T.comp (a : H →L[ℂ] H) =
      (diagonal (H := K) ι (π a)).comp T)
    (Y : H →L[ℂ] H) (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H))
    (hX : ∀ i j, X i j ∈ M)
    (hmem : ∀ a : M, diagonal (H := K) ι (π a) ∈ Q) :
    ‖diagonalAmplification h ((T.adjoint.comp T) * Y * (T.adjoint.comp T)) * matrixOperator h X -
      matrixOperator h X * diagonalAmplification h ((T.adjoint.comp T) * Y * (T.adjoint.comp T))‖ ≤
      (3122 * commutatorSeminorm M Y) * ‖matrixOperator h X‖ := by
  let ψ := (diagonal (H := K) ι).comp π
  have hψ : Function.Injective ψ := by
    intro a b hab
    apply hπ
    let i : ι := Classical.choice (inferInstance : Nonempty ι)
    ext x
    have he := congrArg (fun U : SumSpace (H := K) ι →L[ℂ] SumSpace (H := K) ι =>
      U (single ι i x) i) hab
    simpa only [ψ, StarAlgHom.comp_apply, diagonal_apply, single_apply, ite_true] using he
  have hsemi := seminorm_le M Q ψ hψ hrange T hcon hT Y
  let A : Matrix (Fin h) (Fin h) M := fun i j => ⟨X i j, hX i j⟩
  have hA : ∀ i j, ψ (A i j) ∈ Q := fun i j => hmem (A i j)
  have hb := hbound (transfer T Y) (fun i j => ψ (A i j)) hA
  have hp := pullback_matrix_commutator_norm_le M.toStarSubalgebra.subtype ψ T hT hcon h A (transfer T Y)
  rw [transfer_back] at hp
  refine hp.trans (hb.trans ?_)
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left hsemi (by norm_num)
  · exact matrixOperator_subtype_norm_le M ψ h X hX
  · exact norm_nonneg _
  · exact mul_nonneg (by norm_num) (commutatorSeminorm_nonneg M Y)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) [Nontrivial M] (τ : M →ₚ[ℂ] ℂ)
variable (ι : Type) [Fintype ι] [Nonempty ι]
local instance finiteStandardCompressionDecidableEq : DecidableEq ι := Classical.decEq ι
theorem finite_standard_compression_bound [hsym : Fact OAI.Kadison.TracialSequence.SymmetryEstimate] [TopologicalSpace.SeparableSpace τ.GNS]
    (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (hone : τ 1=1)
    (hfac : FactorCorner.IsFactor M) (hdiffuse : DiffuseProjection.HasNoMinimalProjections M)
    (T : H →L[ℂ] SumSpace (H:=τ.GNS) ι) (hcon : ‖T‖≤1)
    (hT : ∀ a : M,T.comp (a:H →L[ℂ] H)=
      (diagonal (H:=τ.GNS) ι (τ.gnsStarAlgHom a)).comp T)
    (h : ℕ) (hh : 1≤h) (Y : H →L[ℂ] H)
    (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H)) (hX : ∀ i j,X i j∈M) :
    ‖diagonalAmplification h ((T.adjoint.comp T)*Y*(T.adjoint.comp T))*matrixOperator h X-
      matrixOperator h X*diagonalAmplification h ((T.adjoint.comp T)*Y*(T.adjoint.comp T))‖≤
      (3122*commutatorSeminorm M Y)*‖matrixOperator h X‖ := by
  apply diagonal_compression_bound M τ.gnsStarAlgHom
    (NormalGNS.gns_injective M τ hfaith) ι (finiteStandardAlgebra ι M τ)
    (fun b hb => (finiteStandard_range ι M τ hτ hnormal b).mp hb)
    h ?_ T hcon hT Y X hX
    (fun a => (finiteStandard_range ι M τ hτ hnormal _).mpr ⟨a, rfl⟩)
  intro Z B hB
  have bound := finite_standard_bound M τ ι hτ hnormal hfaith hone hfac hdiffuse
  exact bound h hh Z B hB
end Kadison.NormalRepresentation
end
end OAI
-- DiagonalBlockCommutant
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison.HilbertBiprod
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable {A : Type*} [CStarAlgebra A]
variable (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ψ : A →⋆ₐ[ℂ] (G →L[ℂ] G))
variable (h : Set.centralizer (Set.centralizer (Set.range (diagHom φ ψ)))=Set.range (diagHom φ ψ))
lemma left_mem_diagonal_commutant :
    left (H:=H) (G:=G)∈(BicommutantRange.ofStarHom (H:=Space H G) (diagHom φ ψ) h).commutant := by
  rw [←SetLike.mem_coe,VonNeumannAlgebra.coe_commutant]
  rintro _ ⟨a,rfl⟩
  exact left_commutes _ _
lemma right_mem_diagonal_commutant :
    right (H:=H) (G:=G)∈(BicommutantRange.ofStarHom (H:=Space H G) (diagHom φ ψ) h).commutant := by
  rw [←SetLike.mem_coe,VonNeumannAlgebra.coe_commutant]
  rintro _ ⟨a,rfl⟩
  exact right_commutes _ _
end Kadison.HilbertBiprod
end
end
end
end OAI
-- KaplanskyStarHomNet
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology
open Filter
namespace Kadison.Kaplansky
variable {A H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
variable (T : H →L[ℂ] H)
  (hT : T∈Set.centralizer (Set.centralizer (Set.range φ)))
  (hsT : IsSelfAdjoint T) (hnT : ‖T‖ ≤ 1)
include hT hsT hnT in
lemma starHom_net_approx_exists (j : Finset H × ℕ) : ∃ a : A,
    ‖a‖ ≤ 1 ∧ ∀ x∈j.1,‖φ a x-T x‖<(j.2+1:ℝ)⁻¹ := by
  classical
  obtain ⟨a,_,hna,he⟩ := range_selfAdjoint_contraction_finite_approx j.1 φ hT hsT hnT
    (fun x => (x:H)) ((j.2+1:ℝ)⁻¹) (by positivity)
  exact ⟨a,hna,fun x hx => he ⟨x,hx⟩⟩
def starHomNet (j : Finset H × ℕ) : A :=
  (starHom_net_approx_exists φ T hT hsT hnT j).choose
lemma starHomNet_spec (j : Finset H × ℕ) :
    ‖starHomNet φ T hT hsT hnT j‖ ≤ 1 ∧
      ∀ x∈j.1,‖φ (starHomNet φ T hT hsT hnT j) x-T x‖<(j.2+1:ℝ)⁻¹ :=
  (starHom_net_approx_exists φ T hT hsT hnT j).choose_spec
lemma starHomNet_tendsto (x : H) :
    Tendsto (fun j => φ (starHomNet φ T hT hsT hnT j) x) atTop (𝓝 (T x)) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop (({x}:Finset H),N)] with j hj
  rw [dist_eq_norm]
  have hxj : x∈j.1 := hj.1 (Finset.mem_singleton_self x)
  apply (starHomNet_spec φ T hT hsT hnT j).2 x hxj |>.trans_le
  have hnj : (N+1:ℝ) ≤ j.2+1 := by exact_mod_cast Nat.succ_le_succ hj.2
  exact (inv_anti₀ (by positivity) hnj).trans (by simpa only [one_div] using hN.le)
end Kadison.Kaplansky
end
end
end
end OAI
-- NormalOperatorHom
namespace OAI
noncomputable section
open scoped Topology
open Filter ContinuousLinearMapWOT
namespace Kadison.NormalOperatorHom
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable (M : VonNeumannAlgebra H) (φ : M →⋆ₐ[ℂ] (G →L[ℂ] G))
def BoundedNormal : Prop :=
  ∀ (C : ℝ) (x y : G), Continuous
    (fun a : {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C} =>
      inner ℂ x (φ ⟨a.val.toCLM,a.property.1⟩ y))
lemma sourceBall_tendsto
    {ι : Type*} {l : Filter ι} (a : ι → M) (b : M) (C : ℝ)
    (ha : ∀ i,‖a i‖≤C) (hb : ‖b‖≤C)
    (hlim : ∀ x y,Tendsto (fun i => inner ℂ ((a i:H →L[ℂ] H) x) y) l
      (𝓝 (inner ℂ ((b:H →L[ℂ] H) x) y))) :
    Tendsto (fun i => (⟨ofCLM (a i),(a i).property,ha i⟩ :
      {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C})) l
      (𝓝 ⟨ofCLM b,b.property,hb⟩) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_iff_forall_inner_apply_tendsto.mpr
  intro u v
  simpa only [RCLike.star_def,inner_conj_symm,ofCLM_apply] using (hlim u v).star
lemma tendsto (hφ : BoundedNormal M φ)
    {ι : Type*} {l : Filter ι} (a : ι → M) (b : M) (C : ℝ)
    (ha : ∀ i,‖a i‖≤C) (hb : ‖b‖≤C)
    (hlim : ∀ x y,Tendsto (fun i => inner ℂ ((a i:H →L[ℂ] H) x) y) l
      (𝓝 (inner ℂ ((b:H →L[ℂ] H) x) y))) (x y : G) :
    Tendsto (fun i => inner ℂ x (φ (a i) y)) l (𝓝 (inner ℂ x (φ b y))) := by
  let F : {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C} → ℂ :=
    fun z => inner ℂ x (φ ⟨z.val.toCLM,z.property.1⟩ y)
  have hF : Continuous F := hφ C x y
  have hf := sourceBall_tendsto (H:=H) M a b C ha hb hlim
  have ht := (hF.tendsto ⟨ofCLM (b:H →L[ℂ] H),b.property,hb⟩).comp hf
  exact ht
theorem range_bicommutant (hφ : BoundedNormal M φ) :
    Set.centralizer (Set.centralizer (Set.range φ))=Set.range φ := by
  classical
  apply BicommutantRange.operatorHom_range
  intro T hT hsT hnT
  let a := Kaplansky.starHomNet φ T hT hsT hnT
  let ω : Ultrafilter (Finset G × ℕ) := Ultrafilter.of atTop
  have hω : (ω : Filter (Finset G × ℕ))≤atTop := Ultrafilter.of_le _
  have ha : ∀ i,‖a i‖≤1 := fun i => (Kaplansky.starHomNet_spec φ T hT hsT hnT i).1
  obtain ⟨W,hW,hlim⟩ := WeakOperatorLimit.exists_ultralimit ω
    (fun i => (a i:H →L[ℂ] H)) 1 (by norm_num) ha
  have hWM : W∈M := WeakOperatorLimit.mem_vonNeumann hlim M
    (Eventually.of_forall fun i => (a i).property)
  let b : M := ⟨W,hWM⟩
  refine ⟨b,?_⟩
  ext y
  apply ext_inner_left ℂ
  intro x
  have hb := tendsto M φ hφ a b 1 ha hW hlim x y
  have hc : Continuous (fun z : G => inner ℂ x z) := continuous_const.inner continuous_id
  have ht := (hc.tendsto (T y)).comp
    ((Kaplansky.starHomNet_tendsto φ T hT hsT hnT y).mono_left hω)
  exact tendsto_nhds_unique hb ht
end Kadison.NormalOperatorHom
end
end OAI
-- NormalBiprodGNS
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology ComplexOrder NNReal
open Filter ContinuousLinearMapWOT
namespace Kadison.NormalOperatorHom
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable (M : VonNeumannAlgebra H)
lemma gns_normal (τ : M →ₚ[ℂ] ℂ) (hτ : NormalGNS.BoundedWOTContinuous M τ) :
    BoundedNormal M τ.gnsStarAlgHom := by
  intro C x y
  apply continuous_iff_continuousAt.mpr
  intro a
  let C' : ℝ≥0 := ⟨max C 0,le_max_right _ _⟩
  let f : {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C} → M :=
    fun b => ⟨b.val.toCLM,b.property.1⟩
  have hf : ∀ b,‖f b‖≤C' := fun b => b.property.2.trans (le_max_left _ _)
  apply NormalGNS.tendsto_gns M τ hτ f (f a) C' hf (hf a)
  intro u v
  have hc := (ContinuousLinearMapWOT.continuous_inner_apply continuous_subtype_val u v).tendsto a
  simpa only [f,RCLike.star_def,inner_conj_symm,coe_toCLM] using hc.star
lemma subtype_normal : BoundedNormal M M.toStarSubalgebra.subtype := by
  intro C x y
  exact ContinuousLinearMapWOT.continuous_inner_apply continuous_subtype_val y x
lemma diag_normal {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (φ : M →⋆ₐ[ℂ] (G →L[ℂ] G)) (ψ : M →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hφ : BoundedNormal M φ) (hψ : BoundedNormal M ψ) :
    BoundedNormal M (HilbertBiprod.diagHom φ ψ) := by
  intro C x y
  have hc := (hφ C x.ofLp.1 y.ofLp.1).add (hψ C x.ofLp.2 y.ofLp.2)
  change Continuous (fun a : {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C} => inner ℂ x.ofLp.1 (φ ⟨a.val.toCLM,a.property.1⟩ y.ofLp.1) +
    inner ℂ x.ofLp.2 (ψ ⟨a.val.toCLM,a.property.1⟩ y.ofLp.2)) at hc
  simpa only [HilbertBiprod.diagHom_apply,HilbertBiprod.block_apply,WithLp.prod_inner_apply]
    using hc
lemma diagonal_gns_range (τ : M →ₚ[ℂ] ℂ) (hτ : NormalGNS.BoundedWOTContinuous M τ) :
    Set.centralizer (Set.centralizer
      (Set.range (HilbertBiprod.diagHom (A:=M) (H:=H) (G:=τ.GNS) M.toStarSubalgebra.subtype τ.gnsStarAlgHom)))=
      Set.range (HilbertBiprod.diagHom (A:=M) (H:=H) (G:=τ.GNS) M.toStarSubalgebra.subtype τ.gnsStarAlgHom) :=
  range_bicommutant M _ (diag_normal M _ _ (subtype_normal M) (gns_normal M τ hτ))
end Kadison.NormalOperatorHom
end
end
end
end OAI
-- RepresentedFactorTransport
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison.FactorCorner
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable (M : VonNeumannAlgebra H)
lemma commutant_factor (hM : IsFactor M) : IsFactor M.commutant := by
  intro z hz hzc
  have hzM : z∈M := by
    have hc : z∈M.commutant.commutant := by
      rw [←SetLike.mem_coe,VonNeumannAlgebra.coe_commutant]
      exact hzc
    simpa only [VonNeumannAlgebra.commutant_commutant] using hc
  apply hM z hzM
  simpa only [←SetLike.mem_coe,VonNeumannAlgebra.coe_commutant] using hz
lemma image_factor (hM : IsFactor M) (φ : M →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hinj : Function.Injective φ)
    (hclosed : Set.centralizer (Set.centralizer (Set.range φ))=Set.range φ) :
    IsFactor (BicommutantRange.ofStarHom φ hclosed) := by
  intro z hz hzc
  obtain ⟨a,rfl⟩ := hz
  have hac : (a:H →L[ℂ] H)∈Set.centralizer (M : Set (H →L[ℂ] H)) := by
    intro b hb
    have he : (⟨b,hb⟩:M)*a=a*⟨b,hb⟩ := by
      apply hinj
      simp only [map_mul]
      exact hzc _ (Set.mem_range_self (⟨b,hb⟩:M))
    exact congrArg (fun c : M => (c:H →L[ℂ] H)) he
  obtain ⟨c,hc⟩ := hM a a.property hac
  have ha : a=c • (1:M) := Subtype.ext hc
  refine ⟨c,?_⟩
  change φ a=c • 1
  rw [ha,map_smul,map_one]
end Kadison.FactorCorner
end
end
end
end OAI
-- NormalRepresentationLinks
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.NormalRepresentation
open HilbertBiprod PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
lemma gns_nontrivial (h1 : τ 1=1) : Nontrivial τ.GNS := by
  let v := TracialGNS.algebraVector τ (1:M)
  have hv : inner ℂ v v=1 := by
    rw [TracialGNS.inner_algebraVector]
    simpa using h1
  have hne : v≠0 := by
    intro h
    rw [h,inner_zero_left] at hv
    exact zero_ne_one hv
  exact ⟨⟨v,0,hne⟩⟩
def diagonalAlgebra (hnormal : NormalGNS.BoundedWOTContinuous M τ) :
    VonNeumannAlgebra (Space H τ.GNS) :=
  BicommutantRange.ofStarHom (A:=M) (H:=Space H τ.GNS)
    (diagHom (A:=M) (H:=H) (G:=τ.GNS) M.toStarSubalgebra.subtype τ.gnsStarAlgHom)
    (NormalOperatorHom.diagonal_gns_range M τ hnormal)
lemma diagonal_factor (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hM : FactorCorner.IsFactor M) : FactorCorner.IsFactor (diagonalAlgebra M τ hnormal) :=
  FactorCorner.image_factor M hM _
    (diagHom_injective M.toStarSubalgebra.subtype τ.gnsStarAlgHom Subtype.val_injective)
    (NormalOperatorHom.diagonal_gns_range M τ hnormal)
lemma left_mem_commutant (hnormal : NormalGNS.BoundedWOTContinuous M τ) :
    left (H:=H) (G:=τ.GNS)∈(diagonalAlgebra M τ hnormal).commutant :=
  left_mem_diagonal_commutant (A:=M) (H:=H) (G:=τ.GNS)
    M.toStarSubalgebra.subtype τ.gnsStarAlgHom (NormalOperatorHom.diagonal_gns_range M τ hnormal)
lemma right_mem_commutant (hnormal : NormalGNS.BoundedWOTContinuous M τ) :
    right (H:=H) (G:=τ.GNS)∈(diagonalAlgebra M τ hnormal).commutant :=
  right_mem_diagonal_commutant (A:=M) (H:=H) (G:=τ.GNS)
    M.toStarSubalgebra.subtype τ.gnsStarAlgHom (NormalOperatorHom.diagonal_gns_range M τ hnormal)
theorem exists_orthogonal_links (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hM : FactorCorner.IsFactor M) (h1 : τ 1=1) :
    ∃ S : Set (Link (diagonalAlgebra M τ hnormal).commutant
      (right (H:=H) (G:=τ.GNS)) left),
      OrthogonalLinks _ _ _ S ∧ (familySpace _ _ _ S).starProjection=left := by
  let : Nontrivial τ.GNS := gns_nontrivial M τ h1
  obtain ⟨S,hS⟩ := exists_maximal_orthogonalLinks (diagonalAlgebra M τ hnormal).commutant
    (right (H:=H) (G:=τ.GNS)) left
  refine ⟨S,hS.1,?_⟩
  exact maximal_family_spans _ _ _
    (FactorCorner.commutant_factor _ (diagonal_factor M τ hnormal hM))
    (right_mem_commutant M τ hnormal) (left_mem_commutant M τ hnormal)
    right_projection left_projection right_ne_zero S hS
end Kadison.NormalRepresentation
end
end
end
end OAI
-- NormalRepresentationColumns
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.NormalRepresentation
open HilbertBiprod PartialIsometryOrder BiprodLinkColumn OperatorAmplification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
variable (hnormal : NormalGNS.BoundedWOTContinuous M τ)
lemma link_intertwines (v : Intertwiner (diagonalAlgebra M τ hnormal).commutant) (a : M) :
    (component _ v).comp (a:H →L[ℂ] H)=(τ.gnsStarAlgHom a).comp (component _ v) := by
  apply component_intertwines _ M.toStarSubalgebra.subtype τ.gnsStarAlgHom v a
  have hv : star v.val ∈ (diagonalAlgebra M τ hnormal).commutant :=
    (diagonalAlgebra M τ hnormal).commutant.star_mem' v.mem
  have ha : block (a:H →L[ℂ] H) (τ.gnsStarAlgHom a)∈diagonalAlgebra M τ hnormal := by
    exact ⟨a,rfl⟩
  rw [←SetLike.mem_coe,VonNeumannAlgebra.coe_commutant] at hv
  exact hv _ ha
variable (S : Set (Intertwiner (diagonalAlgebra M τ hnormal).commutant))
lemma finiteColumn_intertwines (s : Finset S) (a : M) :
    (finiteColumn _ S s).comp (a:H →L[ℂ] H)=
      (diagonal (H:=τ.GNS) s (τ.gnsStarAlgHom a)).comp (finiteColumn _ S s) := by
  classical
  ext x i
  exact congrArg (fun T : H →L[ℂ] τ.GNS => T x) (link_intertwines M τ hnormal i.val.val a)
lemma diagonal_representation_injective (ι : Type*) [Fintype ι] [Nonempty ι]
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) :
    Function.Injective ((diagonal (H:=τ.GNS) ι).comp τ.gnsStarAlgHom) := by
  classical
  intro a b hab
  apply NormalGNS.gns_injective M τ hfaith
  let i : ι := Classical.choice (inferInstance : Nonempty ι)
  ext x
  have h := congrArg (fun T : SumSpace (H:=τ.GNS) ι →L[ℂ] SumSpace (H:=τ.GNS) ι =>
    T (single ι i x) i) hab
  simpa only [StarAlgHom.comp_apply,diagonal_apply,single_apply,ite_true] using h
end Kadison.NormalRepresentation
end
end
end
end OAI
-- NormalTracedFactorMain
namespace OAI
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology
open Filter
namespace Kadison.NormalRepresentation
open HilbertBiprod PartialIsometryOrder BiprodLinkColumn IntertwinerCompression
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) [Nontrivial M] (τ : M →ₚ[ℂ] ℂ)
theorem traced_factor_bound [hsym : Fact OAI.Kadison.TracialSequence.SymmetryEstimate] [TopologicalSpace.SeparableSpace τ.GNS]
    (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (hone : τ 1=1)
    (hfac : FactorCorner.IsFactor M) (hdiffuse : DiffuseProjection.HasNoMinimalProjections M)
    (h : ℕ) (hh : 1≤h) (Y : H →L[ℂ] H)
    (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H)) (hX : ∀ i j,X i j∈M) :
    ‖diagonalAmplification h Y*matrixOperator h X-
      matrixOperator h X*diagonalAmplification h Y‖≤
      (3122*commutatorSeminorm M Y)*‖matrixOperator h X‖ := by
  classical
  let N := (diagonalAlgebra M τ hnormal).commutant
  obtain ⟨S,hS,hspan⟩ := exists_orthogonal_links M τ hnormal hfac hone
  let P : Finset S → H →L[ℂ] H := compression N S
  have hP (s : Finset S) : ‖P s‖≤1 := compression_norm_le N S hS s
  have hstrong (x : H) : Tendsto (fun s : Finset S => P s x) atTop (𝓝 x) :=
    compression_tendsto N S hS hspan x
  have hbound (s : Finset S) :
      ‖diagonalAmplification h (P s*Y*P s)*matrixOperator h X-
        matrixOperator h X*diagonalAmplification h (P s*Y*P s)‖≤
          (3122*commutatorSeminorm M Y)*‖matrixOperator h X‖ := by
    rcases s.eq_empty_or_nonempty with hs|hs
    · subst s
      have hz : P ∅=0 := compression_empty N S
      rw [hz,zero_mul,mul_zero]
      have hd : diagonalAmplification h (0:H →L[ℂ] H)=0 := by ext x i; rfl
      rw [hd,zero_mul,mul_zero,sub_zero,norm_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (commutatorSeminorm_nonneg M Y)) (norm_nonneg _)
    · let : Nonempty s := ⟨⟨hs.choose,hs.choose_spec⟩⟩
      have hc := column_norm_le N S hS s
      have hi := finiteColumn_intertwines M τ hnormal S s
      have hb := finite_standard_compression_bound M τ s hτ hnormal hfaith hone hfac hdiffuse
        (finiteColumn N S s) hc hi h hh Y X hX
      have hsq : (finiteColumn N S s).adjoint.comp (finiteColumn N S s)=P s :=
        column_square N S s
      exact (congrArg (fun Q : H →L[ℂ] H =>
        ‖diagonalAmplification h (Q*Y*Q)*matrixOperator h X-
          matrixOperator h X*diagonalAmplification h (Q*Y*Q)‖ ≤
            (3122*commutatorSeminorm M Y)*‖matrixOperator h X‖) hsq).mp hb
  exact StrongContractionLimit.commutator_bound_limit
    (fun s : Finset S => P s*Y*P s) Y
    (StrongContractionLimit.sandwich_tendsto P hP hstrong Y) h X
    ((3122*commutatorSeminorm M Y)*‖matrixOperator h X‖)
    (mul_nonneg (mul_nonneg (by norm_num) (commutatorSeminorm_nonneg M Y)) (norm_nonneg _))
    (Filter.Eventually.of_forall hbound)
end Kadison.NormalRepresentation
end
end OAI
-- TracedSeparableFactorMain
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.NormalRepresentation
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
variable (M : VonNeumannAlgebra H) [Nontrivial M] (τ : M →ₚ[ℂ] ℂ)
theorem separable_traced_factor_bound [hsym : Fact OAI.Kadison.TracialSequence.SymmetryEstimate]
    (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) (hone : τ 1=1)
    (hfac : FactorCorner.IsFactor M) (hdiffuse : DiffuseProjection.HasNoMinimalProjections M)
    (h : ℕ) (hh : 1≤h) (Y : H →L[ℂ] H)
    (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H)) (hX : ∀ i j,X i j∈M) :
    ‖diagonalAmplification h Y*matrixOperator h X-
      matrixOperator h X*diagonalAmplification h Y‖≤
      (3122*commutatorSeminorm M Y)*‖matrixOperator h X‖ := by
  let := NormalGNS.separable_gns M τ hnormal
  exact traced_factor_bound M τ hτ hnormal hfaith hone hfac hdiffuse h hh Y X hX
end Kadison.NormalRepresentation
end
end
end
end OAI
open OAI.Kadison OMA.R_mo_51680_R2_H1_R1
theorem OMA.solution : OMA.R_mo_51680_R2_H1_R1.H2 := by
  intro ha
  letI : Fact (Classical.choose optimal ≤ ENNReal.ofReal 1040) := ⟨ha⟩
  letI : Fact TracialSequence.SymmetryEstimate :=
    ⟨by
      intro A K _ _ _ _ _ _ τ ω Q j
      exact TracialSequence.FreeCornerPosition.symmetry_bound τ ω Q j⟩
  intro H _ _ _ _ M _ τ
  exact NormalRepresentation.separable_traced_factor_bound M τ
