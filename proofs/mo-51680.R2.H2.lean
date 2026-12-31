import OMAReductions.R_mo_51680_R2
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
end Kadison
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
-- CommutatorPerturbation
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma commutatorSeminorm_le (P : VonNeumannAlgebra H) (Y : H →L[ℂ] H) (C : ℝ)
    (hC : ∀ a : H →L[ℂ] H,a∈P → ‖a‖≤1 → ‖Y*a-a*Y‖≤C) :
    commutatorSeminorm P Y≤C := by
  apply csSup_le
  · exact ⟨0,0,P.zero_mem,by simp,by simp⟩
  · rintro r ⟨a,ha,hna,rfl⟩
    exact hC a ha hna
lemma commutatorSeminorm_perturb (P : VonNeumannAlgebra H) (Y Z : H →L[ℂ] H) :
    commutatorSeminorm P Z≤commutatorSeminorm P Y+2*‖Z-Y‖ := by
  apply commutatorSeminorm_le
  intro a ha hna
  have he : Z*a-a*Z=(Y*a-a*Y)+((Z-Y)*a-a*(Z-Y)) := by
    simp only [sub_mul,mul_sub]; abel
  rw [he]
  calc
    _ ≤ ‖Y*a-a*Y‖+‖(Z-Y)*a-a*(Z-Y)‖ := norm_add_le _ _
    _ ≤ commutatorSeminorm P Y+2*‖Z-Y‖*‖a‖ :=
      add_le_add (commutator_bound_unitball P Y ha hna) (operator_commutator_norm_le _ _)
    _ ≤ commutatorSeminorm P Y+2*‖Z-Y‖ := by nlinarith [norm_nonneg (Z-Y)]
lemma commutatorSeminorm_three (P : VonNeumannAlgebra H) (Y Z : H →L[ℂ] H)
    (hZ : ‖Z-Y‖≤commutatorSeminorm P Y) : commutatorSeminorm P Z≤3*commutatorSeminorm P Y := by
  have hh := commutatorSeminorm_perturb P Y Z
  linarith
lemma matrix_commutator_perturb (P : VonNeumannAlgebra H) (Y Z : H →L[ℂ] H)
    (hZ : ‖Z-Y‖≤commutatorSeminorm P Y) (c : ℝ) (hc : 0≤c)
    (h : ℕ) (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H))
    (hb : ‖diagonalAmplification h Z*matrixOperator h X-matrixOperator h X*diagonalAmplification h Z‖ ≤
      c*commutatorSeminorm P Z*‖matrixOperator h X‖) :
    ‖diagonalAmplification h Y*matrixOperator h X-matrixOperator h X*diagonalAmplification h Y‖ ≤
      (3*c+2)*commutatorSeminorm P Y*‖matrixOperator h X‖ := by
  let A := matrixOperator h X
  have he : diagonalAmplification h Y*A-A*diagonalAmplification h Y=
      (diagonalAmplification h Z*A-A*diagonalAmplification h Z)+
      (diagonalAmplification h (Y-Z)*A-A*diagonalAmplification h (Y-Z)) := by
    rw [diagonalAmplification_sub,sub_mul,mul_sub]
    abel
  have hdelta : ‖Y-Z‖≤commutatorSeminorm P Y := by rwa [norm_sub_rev]
  have herr := (operator_commutator_norm_le (diagonalAmplification h (Y-Z)) A).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((diagonalAmplification_norm_le h (Y-Z)).trans hdelta) (by norm_num))
      (norm_nonneg A))
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (commutatorSeminorm_three P Y Z hZ) hc) (norm_nonneg A)
  change ‖diagonalAmplification h Y*A-A*diagonalAmplification h Y‖≤_
  rw [he]
  calc
    _ ≤ ‖diagonalAmplification h Z*A-A*diagonalAmplification h Z‖+
      ‖diagonalAmplification h (Y-Z)*A-A*diagonalAmplification h (Y-Z)‖ := norm_add_le _ _
    _ ≤ c*(3*commutatorSeminorm P Y)*‖A‖+2*commutatorSeminorm P Y*‖A‖ :=
      add_le_add (hb.trans hh) herr
    _ = _ := by dsimp [A]; ring
end Kadison
end
end
end
end OAI
-- ColumnModule
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace CStarAlgebra
open Filter Set
namespace Kadison.ColumnModule
variable {A E : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
lemma regularized_factor (a : A) {ε : ℝ} (hε : 0<ε) :
    ∃ b c : A, ‖b‖≤ 1 ∧ IsSelfAdjoint c ∧
      c*c=star a*a+ε • (1:A) ∧ a=b*c := by
  let d := star a*a+ε • (1:A)
  have hd : IsStrictlyPositive d := by
    simpa only [d,add_comm] using
      (IsStrictlyPositive.smul hε (isStrictlyPositive_one (A:=A))).add_nonneg
        (star_mul_self_nonneg a)
  let c := CFC.sqrt d
  have hc : IsSelfAdjoint c := (CFC.sqrt_nonneg d).isSelfAdjoint
  have hcunit : IsUnit c := CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hd
  let v : Aˣ := hcunit.unit
  have hv : (v:A)=c := hcunit.unit_spec
  have hvs : star (v:A)=(v:A) := by rw [hv]; exact hc.star_eq
  have hivi : star ((v⁻¹:Aˣ):A)=((v⁻¹:Aˣ):A) := by
    have ht : star v=v := Units.ext hvs
    change ((star (v⁻¹):Aˣ):A)=((v⁻¹:Aˣ):A)
    rw [star_inv,ht]
  let b := a*((v⁻¹:Aˣ):A)
  have hcc : c*c=d := CFC.sqrt_mul_sqrt_self d hd.nonneg
  have hs : star b*b≤ 1 := by
    have hle : star a*a ≤ d := le_add_of_nonneg_right (smul_nonneg hε.le zero_le_one)
    have hh := star_left_conjugate_le_conjugate hle (((v⁻¹:Aˣ):A))
    have he : star ((v⁻¹:Aˣ):A)*d*((v⁻¹:Aˣ):A)=1 := by
      rw [hivi,←hcc,←hv]
      simp only [←mul_assoc,Units.inv_mul,one_mul,Units.mul_inv]
    rw [he] at hh
    simpa only [b,star_mul,mul_assoc] using hh
  have hn : ‖b‖≤ 1 := by
    have hh := (CStarAlgebra.norm_le_one_iff_of_nonneg (star b*b)
      (star_mul_self_nonneg b)).mpr hs
    rw [CStarRing.norm_star_mul_self] at hh
    nlinarith [norm_nonneg b]
  refine ⟨b,c,hn,hc,hcc,?_⟩
  simp only [b,←hv,mul_assoc,Units.inv_mul,mul_one]
omit [PartialOrder A] [StarOrderedRing A] in
lemma selfAdjoint_square_max (T : A →L[ℂ] E) (u : unitary A)
    (hu : ∀ v : unitary A, ‖T (v:A)‖≤‖T (u:A)‖)
    (a : A) (ha : IsSelfAdjoint a) :
    ‖T (a*(u:A))‖^2 ≤ (inner ℂ (T (u:A)) (T ((a*a)*(u:A)))).re := by
  let S : A →L[ℂ] E := T.comp ((ContinuousLinearMap.mul ℂ A).flip (u:A))
  have hS : ∀ v : unitary A, ‖S (v:A)‖≤‖S (1:A)‖ := by
    intro v
    simpa only [S,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply',one_mul,Submonoid.coe_mul] using hu (v*u)
  simpa only [S,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply',OneMemClass.coe_one,one_mul] using
      LittleGrothendieck.selfAdjoint_square_at_unitary_max S 1 hS a ha
def maxFunctional (T : A →L[ℂ] E) (u : unitary A) : A →L[ℝ] ℝ :=
  Complex.reCLM.comp (((innerSL ℂ (T (u:A))).comp
    (T.comp ((ContinuousLinearMap.mul ℂ A).flip (u:A)))).restrictScalars ℝ)
omit [PartialOrder A] [StarOrderedRing A] in
@[simp] lemma maxFunctional_apply (T : A →L[ℂ] E) (u : unitary A) (a : A) :
    maxFunctional T u a=(inner ℂ (T (u:A)) (T (a*(u:A)))).re := rfl
omit [PartialOrder A] [StarOrderedRing A] in
@[simp] lemma maxFunctional_one (T : A →L[ℂ] E) (u : unitary A) :
    maxFunctional T u 1=‖T (u:A)‖^2 := by
  simp only [maxFunctional_apply,one_mul]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _
lemma maxFunctional_nonneg (T : A →L[ℂ] E) (u : unitary A)
    (hu : ∀ v : unitary A, ‖T (v:A)‖≤‖T (u:A)‖) {a : A} (ha : 0≤a) :
    0≤ maxFunctional T u a := by
  have h := selfAdjoint_square_max T u hu (CFC.sqrt a)
    (CFC.sqrt_nonneg a).isSelfAdjoint
  rw [CFC.sqrt_mul_sqrt_self a ha] at h
  exact (sq_nonneg _).trans h
lemma maxFunctional_mono (T : A →L[ℂ] E) (u : unitary A)
    (hu : ∀ v : unitary A, ‖T (v:A)‖≤‖T (u:A)‖) :
    Monotone (maxFunctional T u) := by
  intro a b hab
  have h := maxFunctional_nonneg T u hu (sub_nonneg.mpr hab)
  rwa [map_sub,sub_nonneg] at h
lemma maxFunctional_bound (T : A →L[ℂ] E) (u : unitary A)
    (hu : ∀ v : unitary A, ‖T (v:A)‖≤‖T (u:A)‖) {a : A}
    (ha : IsSelfAdjoint a) : maxFunctional T u a≤‖a‖*‖T (u:A)‖^2 := by
  have h := maxFunctional_mono T u hu ha.le_algebraMap_norm_self
  simpa only [Algebra.algebraMap_eq_smul_one,map_smul,maxFunctional_one,smul_eq_mul] using h
lemma module_square_max (T : A →L[ℂ] E) {M : ℝ} (hM : 0≤ M)
    (hmod : ∀ a b : A, ‖T (a*b)‖≤ M*‖a‖*‖T b‖)
    (u : unitary A) (hu : ∀ v : unitary A, ‖T (v:A)‖≤‖T (u:A)‖)
    (a : A) : ‖T (a*(u:A))‖^2≤ M^2*maxFunctional T u (star a*a) := by
  have heps (ε : ℝ) (hε : 0<ε) :
      ‖T (a*(u:A))‖^2≤ M^2*(maxFunctional T u (star a*a)+ε*maxFunctional T u 1) := by
    obtain ⟨b,c,hb,hc,hcc,hbc⟩ := regularized_factor a hε
    have hn : ‖T (a*(u:A))‖≤ M*‖T (c*(u:A))‖ := by
      rw [hbc,mul_assoc]
      exact (hmod b (c*(u:A))).trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hb hM) (norm_nonneg (T (c*(u:A)))))
    have hs := selfAdjoint_square_max T u hu c hc
    change ‖T (c*(u:A))‖^2≤ maxFunctional T u (c*c) at hs
    rw [hcc,map_add,map_smul,smul_eq_mul] at hs
    calc
      _ ≤ (M*‖T (c*(u:A))‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = M^2*‖T (c*(u:A))‖^2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (sq_nonneg M)
  have hlim : Tendsto
      (fun ε : ℝ => M^2*(maxFunctional T u (star a*a)+ε*maxFunctional T u 1))
      (𝓝[>] 0) (𝓝 (M^2*maxFunctional T u (star a*a))) := by
    have h : Continuous (fun ε : ℝ => M^2*(maxFunctional T u (star a*a)+ε*maxFunctional T u 1)) := by
      fun_prop
    simpa only [zero_mul,add_zero] using
      (h.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Filter.eventually_of_mem self_mem_nhdsWithin heps)
theorem sum_sq_at_max {ι : Type*} [Fintype ι]
    (T : A →L[ℂ] E) {M : ℝ} (hM : 0≤ M)
    (hmod : ∀ a b : A, ‖T (a*b)‖≤ M*‖a‖*‖T b‖)
    (u : unitary A) (hu : ∀ v : unitary A, ‖T (v:A)‖≤‖T (u:A)‖)
    (a : ι → A) : ∑ i, ‖T (a i)‖^2≤ M^2*‖T‖^2*‖∑ i,star (a i)*a i‖ := by
  classical
  let b : ι → A := fun i => a i*(star u:A)
  have hb (i : ι) : b i*(u:A)=a i := by
    simp only [b,mul_assoc,Unitary.star_mul_self_of_mem u.property,mul_one]
  have hs := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => module_square_max T hM hmod u hu (b i))
  simp only [hb,←Finset.mul_sum,←map_sum] at hs
  have hpos : 0≤∑ i,star (b i)*b i := Finset.sum_nonneg (fun _ _ => star_mul_self_nonneg _)
  have hn : ‖∑ i,star (b i)*b i‖=‖∑ i,star (a i)*a i‖ := by
    have he : (∑ i,star (b i)*b i)=(u:A)*(∑ i,star (a i)*a i)*(star u:A) := by
      simp only [b,star_mul,star_star,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [he]
    change ‖(u:A)*(∑ i,star (a i)*a i)*(↑(star u):A)‖=_
    rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
  have huT : ‖T (u:A)‖≤‖T‖ := by
    cases subsingleton_or_nontrivial A with
    | inl h => simpa only [Subsingleton.elim (u:A) 0,map_zero,norm_zero] using norm_nonneg T
    | inr h => simpa only [CStarRing.norm_coe_unitary,mul_one] using T.le_opNorm (u:A)
  calc
    _ ≤ M^2*maxFunctional T u (∑ i,star (b i)*b i) := hs
    _ ≤ M^2*(‖∑ i,star (b i)*b i‖*‖T (u:A)‖^2) :=
      mul_le_mul_of_nonneg_left (maxFunctional_bound T u hu hpos.isSelfAdjoint) (sq_nonneg M)
    _ ≤ M^2*(‖∑ i,star (b i)*b i‖*‖T‖^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) huT 2) (norm_nonneg _)) (sq_nonneg M)
    _ = _ := by rw [hn]; ring
end Kadison.ColumnModule
end
end
end
end OAI
-- ColumnEstimate
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace BoundedContinuousFunction
open Filter Set UniformSpace Completion
namespace Kadison.ColumnModule
open LittleGrothendieck HilbertSequence
variable {A E : Type*} [CStarAlgebra A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
lemma sequence_module_bound (ω : Ultrafilter ℕ) (T : A →L[ℂ] E)
    {M : ℝ} (hM : 0≤M) (hmod : ∀ a b : A, ‖T (a*b)‖≤ M*‖a‖*‖T b‖)
    (a b : ℕ →ᵇ A) :
    ‖sequenceMap ω T (a*b)‖≤ M*‖a‖*‖sequenceMap ω T b‖ := by
  apply le_of_tendsto_of_tendsto (sequenceMap_norm_tendsto ω T (a*b))
    (tendsto_const_nhds.mul (sequenceMap_norm_tendsto ω T b))
  apply Filter.Eventually.of_forall
  intro n
  exact (hmod (a n) (b n)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (a.norm_coe_le_norm n) hM) (norm_nonneg _))
theorem sum_norm_sq_le {ι : Type*} [Fintype ι] (T : A →L[ℂ] E)
    {M : ℝ} (hM : 0≤M) (hmod : ∀ a b : A, ‖T (a*b)‖≤ M*‖a‖*‖T b‖)
    (a : ι → A) : ∑ i, ‖T (a i)‖^2≤ M^2*‖T‖^2*‖∑ i,star (a i)*a i‖ := by
  classical
  obtain ⟨ω,u,hu⟩ := exists_sequence_unitary_max T
  let : PartialOrder (ℕ →ᵇ A) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing (ℕ →ᵇ A) := CStarAlgebra.spectralOrderedRing _
  have h := sum_sq_at_max (sequenceMap ω T) hM (sequence_module_bound ω T hM hmod)
    u hu (fun i => BoundedContinuousFunction.const ℕ (a i))
  simp only [sequenceMap_const,LinearIsometry.norm_map] at h
  have hc : (∑ i,star (BoundedContinuousFunction.const ℕ (a i))*
      BoundedContinuousFunction.const ℕ (a i))=
      BoundedContinuousFunction.const ℕ (∑ i,star (a i)*a i) := by
    ext n
    simp
  rw [hc,BoundedContinuousFunction.norm_const_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (sequenceMap_norm_le ω T) 2) (sq_nonneg M)) (norm_nonneg _))
def homOrbit (φ : A →ₐ[ℂ] (E →L[ℂ] E)) {M : ℝ} (_hM : 0≤M)
    (hφ : ∀ a, ‖φ a‖≤ M*‖a‖) (ξ : E) : A →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun a := φ a ξ
      map_add' a b := by simp only [map_add,_root_.add_apply]
      map_smul' z a := by simp only [map_smul,_root_.smul_apply, RingHom.id_apply] }
    (M*‖ξ‖) (by
    intro a
    exact ((φ a).le_opNorm ξ).trans (by
      nlinarith [hφ a,norm_nonneg ξ]))
@[simp] lemma homOrbit_apply (φ : A →ₐ[ℂ] (E →L[ℂ] E)) {M : ℝ} (hM : 0≤M)
    (hφ : ∀ a, ‖φ a‖≤ M*‖a‖) (ξ : E) (a : A) : homOrbit φ hM hφ ξ a=φ a ξ := rfl
lemma homOrbit_norm (φ : A →ₐ[ℂ] (E →L[ℂ] E)) {M : ℝ} (hM : 0≤M)
    (hφ : ∀ a, ‖φ a‖≤ M*‖a‖) (ξ : E) : ‖homOrbit φ hM hφ ξ‖≤ M*‖ξ‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg hM (norm_nonneg ξ)) _
theorem hom_column_sq {ι : Type*} [Fintype ι]
    (φ : A →ₐ[ℂ] (E →L[ℂ] E)) {M : ℝ} (hM : 0≤M)
    (hφ : ∀ a, ‖φ a‖≤ M*‖a‖) (a : ι → A) (ξ : E) :
    ∑ i, ‖φ (a i) ξ‖^2 ≤ M^4*‖ξ‖^2*‖∑ i,star (a i)*a i‖ := by
  have hm (a b : A) : ‖homOrbit φ hM hφ ξ (a*b)‖≤ M*‖a‖*‖homOrbit φ hM hφ ξ b‖ := by
    simp only [homOrbit_apply,map_mul,mul_apply_eq_comp]
    exact ((φ a).le_opNorm (φ b ξ)).trans
      (mul_le_mul_of_nonneg_right (hφ a) (norm_nonneg _))
  have h := sum_norm_sq_le (homOrbit φ hM hφ ξ) hM hm a
  calc
    _ ≤ M^2*‖homOrbit φ hM hφ ξ‖^2*‖∑ i,star (a i)*a i‖ := h
    _ ≤ M^2*(M*‖ξ‖)^2*‖∑ i,star (a i)*a i‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (homOrbit_norm φ hM hφ ξ) 2) (sq_nonneg M)) (norm_nonneg _)
    _ = _ := by ring
end Kadison.ColumnModule
end
end
end
end OAI
-- RectangularColumn
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace BigOperators
namespace Kadison.RectangularColumn
variable {A K F : Type*} [CStarAlgebra A]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
local instance : NormedAddCommGroup (K →L[ℂ] F) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℂ (K →L[ℂ] F) := ContinuousLinearMap.toNormedSpace
abbrev SumHilbert (F K : Type*) := WithLp 2 (F × K)
def triangularMap (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (lam : A →⋆ₐ[ℂ] (F →L[ℂ] F)) (D : A →L[ℂ] (K →L[ℂ] F)) (a : A) :
    SumHilbert F K →L[ℂ] SumHilbert F K :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ F K
  e.symm.toContinuousLinearMap.comp
    (((lam a).comp (ContinuousLinearMap.fst ℂ F K)+
      (D a).comp (ContinuousLinearMap.snd ℂ F K)).prod
      ((σ a).comp (ContinuousLinearMap.snd ℂ F K)) |>.comp e.toContinuousLinearMap)
@[simp] lemma triangularMap_apply (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (lam : A →⋆ₐ[ℂ] (F →L[ℂ] F)) (D : A →L[ℂ] (K →L[ℂ] F))
    (a : A) (x : SumHilbert F K) :
    triangularMap σ lam D a x=WithLp.toLp 2 (lam a x.fst+D a x.snd,σ a x.snd) := rfl
lemma derivation_one (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (lam : A →⋆ₐ[ℂ] (F →L[ℂ] F)) (D : A →L[ℂ] (K →L[ℂ] F))
    (hD : ∀ a b, D (a*b)=(D a).comp (σ b)+(lam a).comp (D b)) : D 1=0 := by
  have h := hD 1 1
  have he : D 1=D 1+D 1 := by
    simpa only [one_mul,map_one,ContinuousLinearMap.one_def,ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp] using h
  exact (add_eq_left.mp he.symm)
def triangularHom (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (lam : A →⋆ₐ[ℂ] (F →L[ℂ] F)) (D : A →L[ℂ] (K →L[ℂ] F))
    (hD : ∀ a b, D (a*b)=(D a).comp (σ b)+(lam a).comp (D b)) :
    A →ₐ[ℂ] (SumHilbert F K →L[ℂ] SumHilbert F K) where
  toFun := triangularMap σ lam D
  map_one' := by
    ext x
    apply (WithLp.equiv 2 (F × K)).injective
    apply Prod.ext <;> simp [derivation_one σ lam D hD]
  map_mul' a b := by
    ext x
    apply (WithLp.equiv 2 (F × K)).injective
    apply Prod.ext
    · simp [hD,mul_apply_eq_comp,map_add]
      abel
    · simp [mul_apply_eq_comp]
  map_zero' := by
    ext x
    apply (WithLp.equiv 2 (F × K)).injective
    apply Prod.ext <;> simp
  map_add' a b := by
    ext x
    apply (WithLp.equiv 2 (F × K)).injective
    apply Prod.ext <;> simp [add_add_add_comm]
  commutes' z := by
    ext x
    apply (WithLp.equiv 2 (F × K)).injective
    apply Prod.ext <;> simp [Algebra.algebraMap_eq_smul_one,
      derivation_one σ lam D hD]
@[simp] lemma triangularHom_apply (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (lam : A →⋆ₐ[ℂ] (F →L[ℂ] F)) (D : A →L[ℂ] (K →L[ℂ] F)) hD
    (a : A) : triangularHom σ lam D hD a=triangularMap σ lam D a := rfl
lemma triangularMap_norm_le (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (lam : A →⋆ₐ[ℂ] (F →L[ℂ] F)) (D : A →L[ℂ] (K →L[ℂ] F))
    (hD : ∀ a, ‖D a‖≤‖a‖) (a : A) : ‖triangularMap σ lam D a‖≤2*‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hl : ‖lam a x.fst‖≤‖a‖*‖x.fst‖ :=
    ((lam a).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (NonUnitalStarAlgHom.norm_apply_le lam a) (norm_nonneg _))
  have hs : ‖σ a x.snd‖≤‖a‖*‖x.snd‖ :=
    ((σ a).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (NonUnitalStarAlgHom.norm_apply_le σ a) (norm_nonneg _))
  have hd : ‖WithLp.toLp 2 (lam a x.fst,σ a x.snd)‖≤‖a‖*‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,mul_pow,WithLp.prod_norm_sq_eq_of_L2]
    change ‖lam a x.fst‖^2+‖σ a x.snd‖^2≤
      ‖a‖^2*(‖x.fst‖^2+‖x.snd‖^2)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hl 2,
      pow_le_pow_left₀ (norm_nonneg _) hs 2]
  have ho : ‖WithLp.toLp 2 (D a x.snd,(0:K))‖≤‖a‖*‖x‖ := by
    rw [WithLp.norm_toLp_fst]
    exact ((D a).le_opNorm _).trans (mul_le_mul (hD a) (WithLp.norm_snd_le F x)
      (norm_nonneg _) (norm_nonneg _))
  have he : triangularMap σ lam D a x=
      WithLp.toLp 2 (lam a x.fst,σ a x.snd)+WithLp.toLp 2 (D a x.snd,(0:K)) := by
    apply (WithLp.equiv 2 (F × K)).injective
    exact Prod.ext rfl (by simp)
  rw [he]
  exact (norm_add_le _ _).trans (by linarith)
lemma normalized_column_sq {ι : Type*} [Fintype ι]
    (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (lam : A →⋆ₐ[ℂ] (F →L[ℂ] F))
    (D : A →L[ℂ] (K →L[ℂ] F))
    (hD : ∀ a b, D (a*b)=(D a).comp (σ b)+(lam a).comp (D b))
    (hn : ∀ a, ‖D a‖≤‖a‖) (a : ι → A) (ξ : K) :
    ∑ i, ‖D (a i) ξ‖^2 ≤ 16*‖ξ‖^2*‖∑ i,star (a i)*a i‖ := by
  have h := ColumnModule.hom_column_sq (triangularHom σ lam D hD)
    (M:=2) (by norm_num) (triangularMap_norm_le σ lam D hn) a
    (WithLp.toLp 2 ((0:F),ξ))
  simp only [WithLp.norm_toLp_snd] at h
  norm_num only [show (2:ℝ)^4=16 by norm_num] at h
  refine (Finset.sum_le_sum (fun i _ => ?_)).trans h
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  have hh := WithLp.norm_fst_le F ((triangularHom σ lam D hD) (a i)
    (WithLp.toLp 2 ((0:F),ξ)))
  simpa using hh
theorem column_sq {ι : Type*} [Fintype ι]
    (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (lam : A →⋆ₐ[ℂ] (F →L[ℂ] F))
    (Δ : A →L[ℂ] (K →L[ℂ] F))
    (hΔ : ∀ a b, Δ (a*b)=(Δ a).comp (σ b)+(lam a).comp (Δ b))
    (a : ι → A) (ξ : K) :
    ∑ i, ‖Δ (a i) ξ‖^2 ≤ 16*‖Δ‖^2*‖ξ‖^2*‖∑ i,star (a i)*a i‖ := by
  by_cases hz : Δ=0
  · rw [hz]
    simp only [zero_apply,norm_zero,zero_pow (by norm_num : 2≠0),Finset.sum_const_zero,
      mul_zero,zero_mul]
    positivity
  have hd : 0<‖Δ‖ := norm_pos_iff.mpr hz
  let D : A →L[ℂ] (K →L[ℂ] F) := ‖Δ‖⁻¹ • Δ
  have hD (a b : A) : D (a*b)=(D a).comp (σ b)+(lam a).comp (D b) := by
    simp only [D,smul_apply,hΔ,smul_add,ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul]
  have hn (a : A) : ‖D a‖≤‖a‖ := by
    simp only [D,smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
    calc
      _ ≤ ‖Δ‖⁻¹*(‖Δ‖*‖a‖) := mul_le_mul_of_nonneg_left (Δ.le_opNorm a) (by positivity)
      _ = ‖a‖ := by rw [←mul_assoc,inv_mul_cancel₀ hd.ne',one_mul]
  have h := normalized_column_sq σ lam D hD hn a ξ
  have he (i : ι) : Δ (a i) ξ=‖Δ‖ • D (a i) ξ := by
    simp only [D,smul_apply,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  calc
    _ = ‖Δ‖^2 * ∑ i, ‖D (a i) ξ‖^2 := by
      simp only [he,norm_smul,Real.norm_eq_abs,abs_norm,mul_pow,Finset.mul_sum]
    _ ≤ ‖Δ‖^2*(16*‖ξ‖^2*‖∑ i,star (a i)*a i‖) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring
theorem column_bound [PartialOrder A] [StarOrderedRing A] {ι : Type*} [Fintype ι]
    (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (lam : A →⋆ₐ[ℂ] (F →L[ℂ] F))
    (Δ : A →L[ℂ] (K →L[ℂ] F))
    (hΔ : ∀ a b, Δ (a*b)=(Δ a).comp (σ b)+(lam a).comp (Δ b))
    (a : ι → A) (ξ : K) :
    ‖WithLp.toLp 2 (fun i => Δ (a i) ξ)‖≤
      (4*‖Δ‖)*CyclicColumns.columnNorm a*‖ξ‖ := by
  have hn := CyclicColumns.columnNorm_nonneg a
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  have h := column_sq σ lam Δ hΔ a ξ
  rw [←CyclicColumns.columnNorm_sq a] at h
  calc
    _ ≤ 16*‖Δ‖^2*‖ξ‖^2*CyclicColumns.columnNorm a^2 := h
    _ = _ := by ring
end Kadison.RectangularColumn
end
end
end
end OAI
-- KaplanskyFullRange
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace Topology
open Filter
namespace Kadison.Kaplansky
open OperatorAmplification CyclicColumns CyclicSpatial
variable {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance : DecidableEq (Fin 2) := Classical.decEq (Fin 2)
variable (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
lemma matrixUnit_mem_matrixRange (i j : Fin 2) :
    matrixUnit (H:=H) (Fin 2) i j ∈ (matrixRepresentation (ι:=Fin 2) φ).range := by
  let X : CStarMatrix (Fin 2) (Fin 2) A := CStarMatrix.ofMatrix
    (fun k l => if k=i ∧ l=j then 1 else 0)
  refine ⟨X,?_⟩
  ext x k
  change (∑ l,φ (X k l) (x l))=single (Fin 2) i (x j) k
  change (∑ l,φ (if k=i ∧ l=j then 1 else 0) (x l))=single (Fin 2) i (x j) k
  by_cases hk : k=i
  · fin_cases j <;> simp [hk,single_apply]
  · simp [hk,single_apply]
lemma diagonal_mem_matrixRange (a : A) :
    diagonal (H:=H) (Fin 2) (φ a) ∈ (matrixRepresentation (ι:=Fin 2) φ).range := by
  let X : CStarMatrix (Fin 2) (Fin 2) A := CStarMatrix.ofMatrix
    (fun k l => if k=l then a else 0)
  refine ⟨X,?_⟩
  ext x k
  change (∑ l,φ (if k=l then a else 0) (x l))=φ a (x k)
  fin_cases k <;> simp
lemma offDiagonal_matrixRange_bicommutant {T : H →L[ℂ] H}
    (hT : T∈Set.centralizer (Set.centralizer (Set.range φ))) :
    offDiagonal T∈Set.centralizer (Set.centralizer
      (Set.range (matrixRepresentation (ι:=Fin 2) φ))) := by
  intro R hR
  have hU : ∀ i j,matrixUnit (Fin 2) i j*R=R*matrixUnit (Fin 2) i j :=
    fun i j => hR _ (matrixUnit_mem_matrixRange φ i j)
  let a := entry (Fin 2) R 0 0
  have he : R=diagonal (H:=H) (Fin 2) a := diagonal_of_matrixUnits (Fin 2) 0 R hU
  have ha : a∈Set.centralizer (Set.range φ) := by
    rintro _ ⟨b,rfl⟩
    exact entry_commutes (Fin 2) R (φ b) (hR _ (diagonal_mem_matrixRange φ b)) 0 0
  rw [he]
  apply commutes_of_entries (Fin 2)
  intro i j
  rw [entry_offDiagonal]
  split_ifs
  · exact hT a ha
  · exact star_bicommutant φ.range hT a ha
  · simp
theorem range_contraction_finite_approx (ι : Type*) [Fintype ι] [DecidableEq ι]
    {T : H →L[ℂ] H} (hT : T∈Set.centralizer (Set.centralizer (Set.range φ)))
    (hnT : ‖T‖≤1) (x : ι → H) (ε : ℝ) (hε : 0<ε) :
    ∃ a : A,‖a‖≤1 ∧ ∀ i,‖φ a (x i)-T (x i)‖<ε := by
  obtain ⟨X,_,hnX,he⟩ := range_selfAdjoint_contraction_finite_approx ι
    (matrixRepresentation (ι:=Fin 2) φ) (offDiagonal_matrixRange_bicommutant φ hT)
    (offDiagonal_selfAdjoint T) (offDiagonal_norm_le hnT)
    (fun i => single (Fin 2) 1 (x i)) ε hε
  refine ⟨X 0 1,CStarMatrix.norm_entry_le_norm.trans hnX,?_⟩
  intro i
  have h := (PiLp.norm_apply_le
    (matrixRepresentation φ X (single (Fin 2) 1 (x i))-offDiagonal T (single (Fin 2) 1 (x i))) 0).trans_lt (he i)
  simpa [represented_matrix_apply,single_apply,apply_ite] using h
variable (T : H →L[ℂ] H)
  (hT : T∈Set.centralizer (Set.centralizer (Set.range φ))) (hnT : ‖T‖≤1)
include hT hnT in
lemma fullNet_exists (j : Finset H × ℕ) : ∃ a : A,
    ‖a‖≤1 ∧ ∀ x∈j.1,‖φ a x-T x‖<(j.2+1:ℝ)⁻¹ := by
  classical
  obtain ⟨a,ha,he⟩ := range_contraction_finite_approx φ j.1 hT hnT
    (fun x => (x:H)) ((j.2+1:ℝ)⁻¹) (by positivity)
  exact ⟨a,ha,fun x hx => he ⟨x,hx⟩⟩
def fullNet (j : Finset H × ℕ) : A := (fullNet_exists φ T hT hnT j).choose
lemma fullNet_spec (j : Finset H × ℕ) :
    ‖fullNet φ T hT hnT j‖≤1 ∧ ∀ x∈j.1,‖φ (fullNet φ T hT hnT j) x-T x‖<(j.2+1:ℝ)⁻¹ :=
  (fullNet_exists φ T hT hnT j).choose_spec
lemma fullNet_tendsto (x : H) :
    Tendsto (fun j => φ (fullNet φ T hT hnT j) x) atTop (𝓝 (T x)) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop (({x}:Finset H),N)] with j hj
  rw [dist_eq_norm]
  apply (fullNet_spec φ T hT hnT j).2 x (hj.1 (Finset.mem_singleton_self x)) |>.trans_le
  have hn : (N+1:ℝ)≤j.2+1 := by exact_mod_cast Nat.succ_le_succ hj.2
  exact (inv_anti₀ (by positivity) hn).trans (by simpa only [one_div] using hN.le)
end Kadison.Kaplansky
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
-- DerivationKaplansky
namespace OAI
noncomputable section
section
noncomputable section
open scoped BigOperators InnerProductSpace Topology
open Filter
namespace Kadison.DerivationColumns
variable {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
theorem seminorm_bicommutant_le (Y : H →L[ℂ] H) {c : ℝ} (hc : 0≤c)
    (hY : ∀ a : A,‖Y*σ a-σ a*Y‖≤c*‖a‖) :
    commutatorSeminorm (NormalGNS.bicommutant σ.range) Y≤c := by
  classical
  change sSup {r : ℝ | ∃ T : H →L[ℂ] H,T∈NormalGNS.bicommutant σ.range ∧ ‖T‖≤1 ∧ r=‖Y*T-T*Y‖}≤c
  refine csSup_le ⟨0,0,zero_mem _,by simp,by simp⟩ ?_
  rintro r ⟨T,hT,hnT,rfl⟩
  have hTb := (NormalGNS.mem_bicommutant σ.range T).mp hT
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  have ht := ((Y.continuous.tendsto (T x)).comp
    (Kaplansky.fullNet_tendsto σ T hTb hnT x)).sub
      (Kaplansky.fullNet_tendsto σ T hTb hnT (Y x))
  change Tendsto (fun j => (Y*σ (Kaplansky.fullNet σ T hTb hnT j)-
    σ (Kaplansky.fullNet σ T hTb hnT j)*Y) x) atTop (𝓝 ((Y*T-T*Y) x)) at ht
  apply le_of_tendsto ht.norm
  apply Filter.Eventually.of_forall
  intro j
  calc
    _≤‖Y*σ (Kaplansky.fullNet σ T hTb hnT j)-σ (Kaplansky.fullNet σ T hTb hnT j)*Y‖*‖x‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _≤(c*‖Kaplansky.fullNet σ T hTb hnT j‖)*‖x‖ :=
      mul_le_mul_of_nonneg_right (hY _) (norm_nonneg x)
    _≤c*‖x‖ := by
      have hn := (Kaplansky.fullNet_spec σ T hTb hnT j).1
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hn hc).trans_eq (mul_one c)) (norm_nonneg x)
end Kadison.DerivationColumns
end
end
end
end OAI
-- ProjectionCommutant
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace BigOperators
namespace Kadison
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def vonNeumannIntersection (M N : VonNeumannAlgebra H) : VonNeumannAlgebra H where
  toStarSubalgebra := M.toStarSubalgebra ⊓ N.toStarSubalgebra
  centralizer_centralizer' := by
    apply Set.Subset.antisymm
    · intro a ha
      constructor
      · have hh := Set.centralizer_subset (Set.centralizer_subset
          (show ((M.toStarSubalgebra ⊓ N.toStarSubalgebra : StarSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H)) ⊆ (M : Set (H →L[ℂ] H)) from fun _ h => h.1)) ha
        simpa only [VonNeumannAlgebra.centralizer_centralizer,VonNeumannAlgebra.coe_toStarSubalgebra] using hh
      · have hh := Set.centralizer_subset (Set.centralizer_subset
          (show ((M.toStarSubalgebra ⊓ N.toStarSubalgebra : StarSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H)) ⊆ (N : Set (H →L[ℂ] H)) from fun _ h => h.2)) ha
        simpa only [VonNeumannAlgebra.centralizer_centralizer,VonNeumannAlgebra.coe_toStarSubalgebra] using hh
    · exact Set.subset_centralizer_centralizer
@[simp] lemma mem_vonNeumannIntersection (M N : VonNeumannAlgebra H) (a : H →L[ℂ] H) :
    a∈vonNeumannIntersection M N ↔ a∈M ∧ a∈N := Iff.rfl
theorem commutes_algebra_of_commutes_projections (M : VonNeumannAlgebra H) (T : H →L[ℂ] H)
    (hT : ∀ p∈M,IsStarProjection p → T*p=p*T) :
    ∀ a∈M,T*a=a*T := by
  have hself : ∀ a∈M,IsSelfAdjoint a → T*a=a*T := by
    intro a ha hsa
    have hclosed : IsClosed {b : H →L[ℂ] H | T*b=b*T} := isClosed_eq
      (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    apply hclosed.closure_subset
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n,p,c,hp,_,he⟩ := Polar.exists_selfadjoint_spectral_sum M ha hsa hε
    refine ⟨∑ i,c i • p i,?_,?_⟩
    · change T*(∑ i,c i • p i)=(∑ i,c i • p i)*T
      simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
      exact Finset.sum_congr rfl (fun i _ => congrArg (fun z : H →L[ℂ] H => c i • z)
        (hT (p i) (hp i).1 (hp i).2))
    · simpa only [dist_eq_norm] using he
  intro a ha
  let b : M := ⟨a,ha⟩
  have hR := hself (((realPart b):M):H →L[ℂ] H) ((realPart b):M).property
    ((realPart b).property.map M.toStarSubalgebra.subtype)
  have hI := hself (((imaginaryPart b):M):H →L[ℂ] H) ((imaginaryPart b):M).property
    ((imaginaryPart b).property.map M.toStarSubalgebra.subtype)
  have hid : (((realPart b):M):H →L[ℂ] H)+
      Complex.I • (((imaginaryPart b):M):H →L[ℂ] H)=a :=
    congrArg (fun x : M => (x:H →L[ℂ] H)) (realPart_add_I_smul_imaginaryPart b)
  rw [←hid,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,hR,hI]
end Kadison
end
end
end
end OAI
-- MinimalProjection
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace BigOperators
namespace Kadison
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def vonNeumannCentralizer (s : Set (H →L[ℂ] H)) : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ s
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (↑(StarSubalgebra.centralizer ℂ s) : Set (H →L[ℂ] H))) = (↑(StarSubalgebra.centralizer ℂ s) : Set (H →L[ℂ] H))
    rw [StarSubalgebra.coe_centralizer,Set.centralizer_centralizer_centralizer]
namespace AtomicFactor
def IsMinimalProjection (M : VonNeumannAlgebra H) (p : H →L[ℂ] H) : Prop :=
  p∈M ∧ IsStarProjection p ∧ p≠0 ∧
    ∀ q∈M,IsStarProjection q → q≤p → q=0 ∨ q=p
lemma exists_minimal_of_not_diffuse (M : VonNeumannAlgebra H)
    (h : ¬DiffuseProjection.HasNoMinimalProjections M) :
    ∃ p,IsMinimalProjection M p := by
  simp only [DiffuseProjection.HasNoMinimalProjections,not_forall] at h
  obtain ⟨p,hpM,hp,hpn,h⟩ := h
  refine ⟨p,hpM,hp,hpn,?_⟩
  intro q hqM hq hqp
  by_cases hq0 : q=0
  · exact Or.inl hq0
  · right
    by_contra hqne
    exact h ⟨q,hqM,hq,hq0,hqne,hqp⟩
lemma selfadjoint_corner_scalar (M : VonNeumannAlgebra H) {p : H →L[ℂ] H}
    (hp : IsMinimalProjection M p) {a : H →L[ℂ] H} (haM : a∈M)
    (ha : IsSelfAdjoint a) (hpa : p*a=a) (hap : a*p=a) :
    ∃ z : ℂ,a=z • p := by
  let N := vonNeumannIntersection M (vonNeumannCentralizer {p})
  have haN : a∈N := by
    refine ⟨haM,?_⟩
    change a∈((StarSubalgebra.centralizer ℂ {p} : StarSubalgebra ℂ (H →L[ℂ] H)) : Set _)
    rw [StarSubalgebra.coe_centralizer]
    intro q hq
    rcases hq with hq|hq
    · have he : q=p := Set.mem_singleton_iff.mp hq
      subst q
      exact hpa.trans hap.symm
    · have he : q=star p := by simpa only [Set.star_singleton,Set.mem_singleton_iff] using hq
      rw [he,hp.2.1.isSelfAdjoint.star_eq]
      exact hpa.trans hap.symm
  let K : Submodule ℂ (H →L[ℂ] H) := Submodule.span ℂ {p}
  have hc : IsClosed (K : Set (H →L[ℂ] H)) := K.closed_of_finiteDimensional
  have haK : a∈K := by
    apply hc.closure_subset
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n,q,c,hq,_,he⟩ := Polar.exists_selfadjoint_spectral_sum N haN ha hε
    have hpq (i : Fin n) : p*q i=q i*p := by
      have hh := (hq i).1
      change q i∈M ∧ q i∈vonNeumannCentralizer {p} at hh
      have hh' := hh.2
      change q i∈((StarSubalgebra.centralizer ℂ {p} : StarSubalgebra ℂ (H →L[ℂ] H)) : Set _) at hh'
      rw [StarSubalgebra.coe_centralizer] at hh'
      exact hh' p (Or.inl (Set.mem_singleton p))
    have hmem (i : Fin n) : p*q i∈K := by
      have hproj : IsStarProjection (p*q i) := hp.2.1.mul (hq i).2 (hpq i)
      have hle : p*q i≤p := by
        apply (hproj.le_iff_mul_eq_right hp.2.1).mpr
        rw [←mul_assoc,hp.2.1.isIdempotentElem.eq]
      rcases hp.2.2.2 (p*q i) (M.mul_mem hp.1 (hq i).1.1) hproj hle with hz|hz
      · rw [hz]; exact K.zero_mem
      · rw [hz]; exact Submodule.subset_span (Set.mem_singleton p)
    refine ⟨p*(∑ i,c i • q i),?_,?_⟩
    · rw [Finset.mul_sum]
      apply K.sum_mem
      intro i _
      rw [mul_smul_comm]
      exact K.smul_mem (c i : ℂ) (hmem i)
    · rw [dist_eq_norm,←hpa,←mul_sub]
      have hnorm : ‖p‖≤1 := hp.2.1.norm_le
      exact (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans_lt
        (by simpa only [one_mul] using he))
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp haK
  exact ⟨z,hz.symm⟩
end AtomicFactor
end Kadison
end
end
end
end OAI
-- MinimalCorner
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.AtomicFactor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma corner_scalar (M : VonNeumannAlgebra H) {p : H →L[ℂ] H}
    (hp : IsMinimalProjection M p) {a : H →L[ℂ] H} (haM : a∈M)
    (hpa : p*a=a) (hap : a*p=a) : ∃ z : ℂ,a=z • p := by
  have hps : p*star a=star a := by
    simpa only [star_mul,hp.2.1.isSelfAdjoint.star_eq] using congrArg star hap
  have hsp : star a*p=star a := by
    simpa only [star_mul,hp.2.1.isSelfAdjoint.star_eq] using congrArg star hpa
  let ar : H →L[ℂ] H := realPart a
  let ai : H →L[ℂ] H := imaginaryPart a
  have hrM : ar∈M := by
    rw [show ar=(2:ℝ)⁻¹ • (a+star a) from realPart_apply_coe a]
    exact (M.toSubalgebra.restrictScalars ℝ).smul_mem (M.add_mem haM (M.star_mem' haM)) _
  have hiM : ai∈M := by
    rw [show ai= -Complex.I • (2:ℝ)⁻¹ • (a-star a) from imaginaryPart_apply_coe a]
    exact M.smul_mem ((M.toSubalgebra.restrictScalars ℝ).smul_mem (M.sub_mem haM (M.star_mem' haM)) _) _
  have hpr : p*ar=ar := by
    simp only [ar,realPart_apply_coe,mul_smul_comm,mul_add,hpa,hps]
  have hrp : ar*p=ar := by
    simp only [ar,realPart_apply_coe,smul_mul_assoc,add_mul,hap,hsp]
  have hpi : p*ai=ai := by
    simp only [ai,imaginaryPart_apply_coe,mul_smul_comm,mul_sub,hpa,hps]
  have hip : ai*p=ai := by
    simp only [ai,imaginaryPart_apply_coe,smul_mul_assoc,sub_mul,hap,hsp]
  obtain ⟨r,hr⟩ := selfadjoint_corner_scalar M hp hrM (realPart a).property hpr hrp
  obtain ⟨s,hs⟩ := selfadjoint_corner_scalar M hp hiM (imaginaryPart a).property hpi hip
  refine ⟨r+Complex.I*s,?_⟩
  calc
    a=ar+Complex.I • ai := (realPart_add_I_smul_imaginaryPart a).symm
    _=(r+Complex.I*s) • p := by rw [hr,hs,smul_smul,add_smul]
end Kadison.AtomicFactor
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
-- ReducingMatrix
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace BigOperators
open ContinuousLinearMap
namespace Kadison.ReducingRepresentation
variable {A H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def matrixInclusion (K : Submodule ℂ H) (h : ℕ) :
    (PiLp 2 fun _ : Fin h => K) →ₗᵢ[ℂ] (PiLp 2 fun _ : Fin h => H) where
  toFun x := WithLp.toLp 2 (fun i => (x i:H))
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl
  norm_map' x := by
    rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
    rfl
omit [CompleteSpace H] in
@[simp] lemma matrixInclusion_apply (K : Submodule ℂ H) (h : ℕ)
    (x : PiLp 2 fun _ : Fin h => K) (i : Fin h) : matrixInclusion K h x i=(x i:H) := rfl
variable (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (K : Submodule ℂ H) [CompleteSpace K]
  (hinv : ∀ (a : A) (x : H),x∈K → σ a x∈K)
lemma matrix_intertwines (h : ℕ) (X : Matrix (Fin h) (Fin h) A) :
    (matrixOperator h (fun i j => σ (X i j))).comp (matrixInclusion K h).toContinuousLinearMap=
    (matrixInclusion K h).toContinuousLinearMap.comp
      (matrixOperator h (fun i j => restrict σ K hinv (X i j))) := by
  ext x i
  change (matrixOperator h (fun i j => σ (X i j)) (matrixInclusion K h x)) i=
    ((matrixOperator h (fun i j => restrict σ K hinv (X i j)) x) i:H)
  erw [matrixOperator_apply,matrixOperator_apply]
  exact (map_sum K.subtype (fun j => restrict σ K hinv (X i j) (x j)) Finset.univ).symm
lemma restricted_matrix_norm_le (h : ℕ) (X : Matrix (Fin h) (Fin h) A) :
    ‖matrixOperator h (fun i j => restrict σ K hinv (X i j))‖≤
      ‖matrixOperator h (fun i j => σ (X i j))‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have he := congrArg (fun T => T x) (matrix_intertwines σ K hinv h X)
  change matrixOperator h (fun i j => σ (X i j)) (matrixInclusion K h x)=
    matrixInclusion K h (matrixOperator h (fun i j => restrict σ K hinv (X i j)) x) at he
  rw [←(matrixInclusion K h).norm_map,←he]
  simpa only [LinearIsometry.norm_map] using
    (matrixOperator h (fun i j => σ (X i j))).le_opNorm (matrixInclusion K h x)
omit [CompleteSpace H] [CompleteSpace K] in
lemma diagonal_intertwines (Y : H →L[ℂ] H) (hY : ∀ x∈K,Y x∈K) (h : ℕ) :
    (diagonalAmplification h Y).comp (matrixInclusion K h).toContinuousLinearMap=
      (matrixInclusion K h).toContinuousLinearMap.comp (diagonalAmplification h (Y.restrict hY)) := by
  ext x i
  rfl
lemma matrix_commutator_intertwines (Y : H →L[ℂ] H) (hY : ∀ x∈K,Y x∈K)
    (h : ℕ) (X : Matrix (Fin h) (Fin h) A) :
    (diagonalAmplification h Y*matrixOperator h (fun i j => σ (X i j))-
      matrixOperator h (fun i j => σ (X i j))*diagonalAmplification h Y).comp
        (matrixInclusion K h).toContinuousLinearMap=
    (matrixInclusion K h).toContinuousLinearMap.comp
      (diagonalAmplification h (Y.restrict hY)*matrixOperator h (fun i j => restrict σ K hinv (X i j))-
       matrixOperator h (fun i j => restrict σ K hinv (X i j))*diagonalAmplification h (Y.restrict hY)) := by
  simp only [sub_comp,comp_sub,mul_def]
  congr 1
  · rw [comp_assoc,matrix_intertwines σ K hinv h X,←comp_assoc,
      diagonal_intertwines K Y hY h,comp_assoc]
  · rw [comp_assoc,diagonal_intertwines K Y hY h,←comp_assoc,
      matrix_intertwines σ K hinv h X,comp_assoc]
omit [CompleteSpace H] in
lemma compression_eq_restrict (Y : H →L[ℂ] H) (hY : ∀ x∈K,Y x∈K) :
    compression K Y=Y.restrict hY := by
  apply ContinuousLinearMap.ext
  intro x
  change K.orthogonalProjectionOnto (Y (x:H))=(Y.restrict hY) x
  exact K.orthogonalProjectionOnto_mem_subspace_eq_self (Y.restrict hY x)
end Kadison.ReducingRepresentation
end
end
end
end OAI
-- CentralCorner
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder
namespace Kadison.CentralCorner
open ConcreteCorner MatrixCornerHilbert ReducingRepresentation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def center (M : VonNeumannAlgebra H) : VonNeumannAlgebra H :=
  vonNeumannIntersection M M.commutant
lemma mem_center (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) :
    a∈center M ↔ a∈M ∧ a∈Set.centralizer (M : Set (H →L[ℂ] H)) := by
  change a∈M ∧ a∈M.commutant ↔ _
  rw [VonNeumannAlgebra.mem_commutant_iff]
  rfl
variable (M : VonNeumannAlgebra H) {p : M} (hp : IsStarProjection p)
    (hz : (p:H →L[ℂ] H)∈Set.centralizer (M : Set (H →L[ℂ] H)))
include hz
lemma invariant (a : M) (x : H) (hx : x∈Space hp) : (a:H →L[ℂ] H) x∈Space hp := by
  rw [mem_fixedSpace] at hx ⊢
  change (p:H →L[ℂ] H) x=x at hx
  change (p:H →L[ℂ] H) ((a:H →L[ℂ] H) x)=(a:H →L[ℂ] H) x
  rw [←mul_apply_eq_comp,←hz a a.property,mul_apply_eq_comp,hx]
def restriction : M →⋆ₐ[ℂ] (Space hp →L[ℂ] Space hp) :=
  restrict M.toStarSubalgebra.subtype (Space hp) (invariant M hp hz)
lemma restriction_apply (a : M) (x : Space hp) : (restriction M hp hz a x:H)=(a:H →L[ℂ] H) (x:H) := rfl
def cut (a : M) : Corner hp := ⟨p*a,by rw [←mul_assoc,hp.isIdempotentElem.eq],by
  have hc : a*p=p*a := Subtype.ext (hz a a.property)
  rw [mul_assoc,hc,←mul_assoc,hp.isIdempotentElem.eq]⟩
lemma restriction_eq_corner (a : M) : restriction M hp hz a=representation hp (cut M hp hz a) := by
  ext x
  change (a:H →L[ℂ] H) (x:H)=(p:H →L[ℂ] H) ((a:H →L[ℂ] H) (x:H))
  exact ((mem_fixedSpace _ _).mp (invariant M hp hz a x x.property)).symm
lemma corner_restriction (a : Corner hp) : restriction M hp hz (a:M)=representation hp a := by
  ext x
  rfl
lemma restriction_range : (restriction M hp hz).range=(vonNeumann hp).toStarSubalgebra := by
  apply SetLike.coe_injective
  change Set.range (restriction M hp hz)=Set.range (representation hp)
  apply Set.Subset.antisymm
  · rintro _ ⟨a,rfl⟩
    exact ⟨cut M hp hz a,(restriction_eq_corner M hp hz a).symm⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨(a:M),corner_restriction M hp hz a⟩
lemma lift_restriction (T : Space hp →L[ℂ] Space hp) (a : M) :
    (a:H →L[ℂ] H)*lift hp T=lift hp (restriction M hp hz a*T) := by
  ext x
  rfl
lemma project_mul (a : M) (x : H) :
    project hp ((a:H →L[ℂ] H) x)=restriction M hp hz a (project hp x) := by
  apply Subtype.ext
  exact congrArg (fun T : H →L[ℂ] H => T x) (hz a a.property).symm
lemma lift_mul_restriction (T : Space hp →L[ℂ] Space hp) (a : M) :
    lift hp T*(a:H →L[ℂ] H)=lift hp (T*restriction M hp hz a) := by
  ext x
  change (T (project hp ((a:H →L[ℂ] H) x)):H)=(T (restriction M hp hz a (project hp x)):H)
  rw [project_mul M hp hz]
lemma lift_central {T : Space hp →L[ℂ] Space hp}
    (hT : T∈vonNeumann hp)
    (hTc : T∈Set.centralizer (vonNeumann hp : Set (Space hp →L[ℂ] Space hp))) :
    lift hp T∈center M := by
  apply (mem_center M _).mpr
  refine ⟨lift_mem hp (by rw [corner_bicommutant]; exact hT),?_⟩
  intro a ha
  rcases (show ∃ b : M,(b:H →L[ℂ] H)=a from ⟨⟨a,ha⟩,rfl⟩) with ⟨b,rfl⟩
  rw [lift_restriction M hp hz,lift_mul_restriction M hp hz]
  congr 1
  apply hTc
  change restriction M hp hz b∈(vonNeumann hp).toStarSubalgebra
  rw [←restriction_range M hp hz]
  exact Set.mem_range_self b
theorem factor_of_minimal_center
    (hmin : AtomicFactor.IsMinimalProjection (center M) (p:H →L[ℂ] H)) :
    FactorCorner.IsFactor (vonNeumann hp) := by
  intro T hT hTc
  obtain ⟨c,hc⟩ := AtomicFactor.corner_scalar (center M) hmin
    (lift_central M hp hz hT hTc) (lift_left hp T) (lift_right hp T)
  refine ⟨c,?_⟩
  ext x
  have he := congrArg (fun S : H →L[ℂ] H => S (x:H)) hc
  change (T x:H)=c • (x:H)
  change (T (project hp (x:H)):H)=c • (p:H →L[ℂ] H) (x:H) at he
  rw [project_fixed,show (p:H →L[ℂ] H) (x:H)=(x:H) from MatrixCornerHilbert.fixed_apply (inclusion M p) x] at he
  exact he
lemma bicommutant_restriction : NormalGNS.bicommutant (restriction M hp hz).range=vonNeumann hp := by
  rw [restriction_range M hp hz]
  apply SetLike.coe_injective
  apply Set.ext
  intro T
  rw [SetLike.mem_coe,SetLike.mem_coe,NormalGNS.mem_bicommutant]
  change T∈Set.centralizer (Set.centralizer (vonNeumann hp : Set (Space hp →L[ℂ] Space hp))) ↔ T∈vonNeumann hp
  rw [(vonNeumann hp).centralizer_centralizer]
  rfl
theorem seminorm_le (Y : H →L[ℂ] H)
    (hY : ∀ x∈Space hp,Y x∈Space hp) :
    commutatorSeminorm (vonNeumann hp) (Y.restrict hY)≤commutatorSeminorm M Y := by
  rw [←bicommutant_restriction M hp hz]
  apply DerivationColumns.seminorm_bicommutant_le _ _ (commutatorSeminorm_nonneg M Y)
  intro a
  rw [←compression_eq_restrict (Space hp) Y hY]
  exact (norm_commutator_compression_le M.toStarSubalgebra.subtype (Space hp)
    (invariant M hp hz) Y a).trans (commutator_bound M Y a.property)
end Kadison.CentralCorner
end
end
end
end OAI
-- InfiniteAmplification
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace ENNReal
namespace Kadison.InfiniteAmplification
variable {ι : Type*}
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
abbrev Space (ι H : Type*) [NormedAddCommGroup H] := lp (fun _ : ι => H) 2
omit [CompleteSpace H] [CompleteSpace G] in
lemma map_mem (T : H →L[ℂ] G) (x : Space ι H) : Memℓp (fun i => T (x i)) 2 := by
  apply ((lp.memℓp x).norm.const_smul ‖T‖).mono
  intro i
  exact T.le_opNorm (x i)
def mapLinear (T : H →L[ℂ] G) : Space ι H →ₗ[ℂ] Space ι G where
  toFun x := ⟨fun i => T (x i),map_mem T x⟩
  map_add' x y := by ext i; exact map_add _ _ _
  map_smul' c x := by ext i; exact map_smul _ _ _
omit [CompleteSpace H] [CompleteSpace G] in
lemma norm_mapLinear_le (T : H →L[ℂ] G) (x : Space ι H) :
    ‖mapLinear T x‖≤‖T‖*‖x‖ := by
  calc
    _≤‖(‖T‖:ℂ) • x‖ := lp.norm_mono (by norm_num) (by
      intro i
      change ‖T (x i)‖≤‖(‖T‖:ℂ) • x i‖
      simpa only [norm_smul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg T)] using T.le_opNorm (x i))
    _=_ := by rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg T)]
def map (T : H →L[ℂ] G) : Space ι H →L[ℂ] Space ι G :=
  (mapLinear T).mkContinuous ‖T‖ (norm_mapLinear_le T)
omit [CompleteSpace H] [CompleteSpace G] in
@[simp] lemma map_apply (T : H →L[ℂ] G) (x : Space ι H) (i : ι) : map T x i=T (x i) := rfl
lemma map_adjoint (T : H →L[ℂ] G) : (map (ι:=ι) T).adjoint=map T.adjoint := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp only [lp.inner_eq_tsum,map_apply,ContinuousLinearMap.adjoint_inner_left]
def diagonal : (H →L[ℂ] H) →⋆ₐ[ℂ] (Space ι H →L[ℂ] Space ι H) where
  toFun := map
  map_one' := by ext x i; rfl
  map_zero' := by ext x i; rfl
  map_add' a b := by ext x i; rfl
  map_mul' a b := by ext x i; rfl
  commutes' c := by ext x i; rfl
  map_star' a := (map_adjoint a).symm
@[simp] lemma diagonal_apply (T : H →L[ℂ] H) (x : Space ι H) (i : ι) : (diagonal (ι:=ι) (H:=H)) T x i=T (x i) := rfl
def mapIsometry (V : H →ₗᵢ[ℂ] G) : Space ι H →ₗᵢ[ℂ] Space ι G where
  toLinearMap := (map V.toContinuousLinearMap).toLinearMap
  norm_map' x := by
    apply le_antisymm
    · exact lp.norm_mono (by norm_num) (fun i => (V.norm_map (x i)).le)
    · exact lp.norm_mono (by norm_num) (fun i => (V.norm_map (x i)).ge)
omit [CompleteSpace H] [CompleteSpace G] in
@[simp] lemma mapIsometry_apply (V : H →ₗᵢ[ℂ] G) (x : Space ι H) (i : ι) :
    mapIsometry V x i=V (x i) := rfl
end Kadison.InfiniteAmplification
end
end
end
end OAI
-- InfiniteDiagonalRange
namespace OAI
noncomputable section
section
noncomputable section
local instance {α : Sort*} : DecidableEq α := Classical.decEq α
open scoped InnerProductSpace Topology
namespace Kadison.InfiniteAmplification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def block (i j : ℕ) : Space ℕ H →L[ℂ] Space ℕ H :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => H) 2 i).comp (lp.evalCLM ℂ (fun _ : ℕ => H) 2 j)
omit [CompleteSpace H] in
lemma block_map_commute (T : H →L[ℂ] H) (i j : ℕ) :
    map T*block (H:=H) i j=block i j*map T := by
  ext x k
  change T (lp.single (E:=fun _ : ℕ => H) 2 i (x j) k)=lp.single (E:=fun _ : ℕ => H) 2 i (T (x j)) k
  by_cases hk : k=i <;> simp [lp.single_apply,hk]
def zeroth (T : Space ℕ H →L[ℂ] Space ℕ H) : H →L[ℂ] H :=
  (lp.evalCLM ℂ (fun _ : ℕ => H) 2 0).comp
    (T.comp (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => H) 2 0))
omit [CompleteSpace H] in
lemma eq_map_of_blocks (T : Space ℕ H →L[ℂ] Space ℕ H)
    (hT : ∀ i j,block i j*T=T*block i j) : T=map (zeroth T) := by
  ext x i
  have he := congrArg (fun S : Space ℕ H →L[ℂ] Space ℕ H => S x 0) (hT 0 i)
  change lp.single (E:=fun _ : ℕ => H) 2 0 (T x i) 0=T (lp.single (E:=fun _ : ℕ => H) 2 0 (x i)) 0 at he
  change T x i=T (lp.single (E:=fun _ : ℕ => H) 2 0 (x i)) 0
  simpa only [lp.single_apply,Pi.single_eq_same] using he
lemma diagonal_bicommutant_range (M : VonNeumannAlgebra H) :
    Set.centralizer (Set.centralizer (Set.range ((diagonal (ι:=ℕ) (H:=H)).comp M.subtype)))=
      Set.range ((diagonal (ι:=ℕ) (H:=H)).comp M.subtype) := by
  apply Set.Subset.antisymm
  · intro T hT
    have hb : ∀ i j,block i j*T=T*block i j := fun i j => hT (block i j) (by
      rintro _ ⟨a,rfl⟩
      exact block_map_commute a.val i j)
    have he := eq_map_of_blocks T hb
    have hz : zeroth T∈M := by
      change zeroth T∈(M : Set (H →L[ℂ] H))
      rw [←M.centralizer_centralizer]
      intro b hb
      have hm : map b∈Set.centralizer (Set.range ((diagonal (ι:=ℕ) (H:=H)).comp M.subtype)) := by
        rintro _ ⟨a,rfl⟩
        change map (a : H →L[ℂ] H)*map b=map b*map a
        ext x i
        exact congrArg (fun R : H →L[ℂ] H => R (x i)) (hb a a.property)
      have hcomm := hT (map b) hm
      rw [he] at hcomm
      ext x
      have h := congrArg (fun R : Space ℕ H →L[ℂ] Space ℕ H => R (lp.single (E:=fun _ : ℕ => H) 2 0 x) 0) hcomm
      simpa only [mul_apply_eq_comp,map_apply,lp.single_apply,Pi.single_eq_same] using h
    exact ⟨⟨zeroth T,hz⟩,he.symm⟩
  · exact Set.subset_centralizer_centralizer
def algebra (M : VonNeumannAlgebra H) : VonNeumannAlgebra (Space ℕ H) where
  toStarSubalgebra := ((diagonal (ι:=ℕ) (H:=H)).comp M.subtype).range
  centralizer_centralizer' := diagonal_bicommutant_range M
end Kadison.InfiniteAmplification
end
end
end
end OAI
-- InfiniteCenter
namespace OAI
noncomputable section
section
noncomputable section
local instance infiniteCenterDecidableEq {α : Sort*} : DecidableEq α := Classical.decEq α
open scoped InnerProductSpace ComplexOrder
namespace Kadison.InfiniteAmplification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in
lemma map_injective : Function.Injective (map (ι:=ℕ) (H:=H) (G:=H)) := by
  intro S T h
  ext x
  have he := congrArg (fun R : Space ℕ H →L[ℂ] Space ℕ H => R (lp.single 2 0 x) 0) h
  simpa only [map_apply,lp.single_apply,Pi.single_eq_same] using he
lemma map_norm (T : H →L[ℂ] H) : ‖map (ι:=ℕ) T‖=‖T‖ :=
  NonUnitalStarAlgHom.norm_map (diagonal (ι:=ℕ) (H:=H)).toNonUnitalStarAlgHom map_injective T
lemma mem_algebra (M : VonNeumannAlgebra H) (T : Space ℕ H →L[ℂ] Space ℕ H) :
    T∈algebra M ↔ ∃ a : M,map (a : H →L[ℂ] H)=T := Iff.rfl
lemma map_mem_algebra (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) (ha : a∈M) :
    map (ι:=ℕ) a∈algebra M := ⟨⟨a,ha⟩,rfl⟩
lemma map_mem_center (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) :
    map (ι:=ℕ) a∈CentralCorner.center (algebra M) ↔ a∈CentralCorner.center M := by
  rw [CentralCorner.mem_center,CentralCorner.mem_center]
  constructor
  · rintro ⟨⟨b,hb⟩,hc⟩
    have hba : (b:H →L[ℂ] H)=a := map_injective hb
    refine ⟨hba ▸ b.property,?_⟩
    intro c hc'
    apply map_injective
    change diagonal (ι:=ℕ) (H:=H) (c*a)=diagonal (ι:=ℕ) (H:=H) (a*c)
    rw [map_mul,map_mul]
    exact hc (map c) (map_mem_algebra M c hc')
  · rintro ⟨ha,hc⟩
    refine ⟨map_mem_algebra M a ha,?_⟩
    rintro _ ⟨b,rfl⟩
    change diagonal (ι:=ℕ) (H:=H) b.val*diagonal (ι:=ℕ) (H:=H) a=
      diagonal (ι:=ℕ) (H:=H) a*diagonal (ι:=ℕ) (H:=H) b.val
    rw [←map_mul,←map_mul,hc b b.property]
lemma center_range (M : VonNeumannAlgebra H) (T : Space ℕ H →L[ℂ] Space ℕ H)
    (hT : T∈CentralCorner.center (algebra M)) :
    ∃ a : CentralCorner.center M,map (a : H →L[ℂ] H)=T := by
  obtain ⟨a,rfl⟩ := (mem_algebra M T).mp ((CentralCorner.mem_center _ _).mp hT).1
  exact ⟨⟨a,(map_mem_center M a).mp hT⟩,rfl⟩
end Kadison.InfiniteAmplification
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
-- InfiniteBoundTransfer
namespace OAI
noncomputable section
section
noncomputable section
local instance infiniteBoundTransferDecidableEq {α : Sort*} : DecidableEq α := Classical.decEq α
open scoped InnerProductSpace ComplexOrder
namespace Kadison.InfiniteAmplification
open IntertwinerCompression
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def single0 : H →ₗᵢ[ℂ] Space ℕ H :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => H) 2 0).toLinearMap.isometryOfInner
    (fun x y => by
      change inner ℂ (lp.single (E:=fun _ : ℕ => H) 2 0 x)
        (lp.single (E:=fun _ : ℕ => H) 2 0 y)=inner ℂ x y
      rw [lp.inner_single_left,lp.single_apply,Pi.single_eq_same])
lemma single0_adjoint : (single0 (H:=H)).toContinuousLinearMap.adjoint=
    lp.evalCLM ℂ (fun _ : ℕ => H) 2 0 := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  exact (lp.inner_single_right (𝕜:=ℂ) 0 y x).symm
omit [CompleteSpace H] in
lemma single0_intertwines (T : H →L[ℂ] H) :
    (single0 (H:=H)).toContinuousLinearMap.comp T=(map T).comp single0.toContinuousLinearMap := by
  ext x i
  change lp.single (E:=fun _ : ℕ => H) 2 0 (T x) i=T (lp.single (E:=fun _ : ℕ => H) 2 0 x i)
  by_cases hi : i=0 <;> simp [lp.single_apply,hi]
lemma pullback_map (Y : H →L[ℂ] H) :
    transfer (single0 (H:=H)).toContinuousLinearMap.adjoint (map Y)=Y := by
  rw [transfer,ContinuousLinearMap.adjoint_adjoint,single0_adjoint]
  ext x
  change Y (lp.single (E:=fun _ : ℕ => H) 2 0 x 0)=Y x
  simp only [lp.single_apply,Pi.single_eq_same]
lemma seminorm_map_le (M : VonNeumannAlgebra H) (Y : H →L[ℂ] H) :
    commutatorSeminorm (algebra M) (map Y)≤commutatorSeminorm M Y := by
  apply commutatorSeminorm_le
  rintro _ ⟨a,rfl⟩ ha
  change ‖diagonal (ι:=ℕ) (H:=H) Y*diagonal (ι:=ℕ) (H:=H) a.val-
    diagonal (ι:=ℕ) (H:=H) a.val*diagonal (ι:=ℕ) (H:=H) Y‖≤_
  rw [←map_mul,←map_mul,←map_sub]
  change ‖map (ι:=ℕ) (Y*a.val-a.val*Y)‖≤_
  rw [map_norm]
  exact commutator_bound_unitball M Y a.property (by
    change ‖map (ι:=ℕ) a.val‖≤1 at ha
    rwa [map_norm] at ha)
theorem bound_of_stable_bound (M : VonNeumannAlgebra H) (Y : H →L[ℂ] H)
    (h : ℕ) (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H)) (hX : ∀ i j,X i j∈M)
    {c : ℝ} (hc : 0≤c)
    (hb : ‖diagonalAmplification h (map Y)*matrixOperator h (fun i j => map (ι:=ℕ) (X i j))-
      matrixOperator h (fun i j => map (ι:=ℕ) (X i j))*diagonalAmplification h (map Y)‖≤
      c*commutatorSeminorm (algebra M) (map Y)*‖matrixOperator h (fun i j => map (ι:=ℕ) (X i j))‖) :
    ‖diagonalAmplification h Y*matrixOperator h X-matrixOperator h X*diagonalAmplification h Y‖≤
      c*commutatorSeminorm M Y*‖matrixOperator h X‖ := by
  let ψ := (diagonal (ι:=ℕ) (H:=H)).comp M.subtype
  have hT : ∀ a : M,single0.toContinuousLinearMap.comp (a:H →L[ℂ] H)=
      (ψ a).comp single0.toContinuousLinearMap := fun a => single0_intertwines a.val
  have hnorm : ‖(single0 (H:=H)).toContinuousLinearMap‖≤1 :=
    (single0 (H:=H)).norm_toContinuousLinearMap_le
  have hp := pullback_matrix_commutator_norm_le (A:=M) (H:=H) (G:=Space ℕ H)
    M.subtype ψ (single0 (H:=H)).toContinuousLinearMap hT
    hnorm h (fun i j => ⟨X i j,hX i j⟩) (map Y)
  rw [pullback_map] at hp
  apply hp.trans (hb.trans ?_)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (seminorm_map_le M Y) hc)
    (matrixOperator_subtype_norm_le M ψ h X hX) (norm_nonneg _)
    (mul_nonneg hc (commutatorSeminorm_nonneg M Y))
end Kadison.InfiniteAmplification
end
end
end
end OAI
-- SeparableReducingHull
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap
namespace Kadison.SeparableReducingHull
variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
def generator (T : ι → H →L[ℂ] H) (i : ι × Bool) : H →L[ℂ] H :=
  if i.2 then star (T i.1) else T i.1
def orbit (T : ι → H →L[ℂ] H) (v : κ → H) (p : List (ι × Bool) × κ) : H :=
  (p.1.map (generator T)).prod (v p.2)
def hull (T : ι → H →L[ℂ] H) (v : κ → H) : Submodule ℂ H :=
  (Submodule.span ℂ (Set.range (orbit T v))).topologicalClosure
lemma hull_closed (T : ι → H →L[ℂ] H) (v : κ → H) :
    IsClosed (hull T v : Set H) := Submodule.isClosed_topologicalClosure _
instance hull_complete (T : ι → H →L[ℂ] H) (v : κ → H) : CompleteSpace (hull T v) :=
  (hull_closed T v).completeSpace_coe
lemma vector_mem (T : ι → H →L[ℂ] H) (v : κ → H) (j : κ) : v j∈hull T v := by
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨([],j),by simp [orbit]⟩
lemma generator_invariant (T : ι → H →L[ℂ] H) (v : κ → H) (i : ι × Bool) :
    ∀ x∈hull T v, generator T i x∈hull T v := by
  change (Submodule.span ℂ (Set.range (orbit T v))).topologicalClosure ≤
    (hull T v).comap (generator T i).toLinearMap
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨w,j⟩,rfl⟩
    change generator T i (orbit T v (w,j))∈hull T v
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨(i::w,j),by simp [orbit,mul_apply_eq_comp]⟩
  · exact (hull_closed T v).preimage (generator T i).continuous
lemma invariant (T : ι → H →L[ℂ] H) (v : κ → H) (i : ι) :
    ∀ x∈hull T v,T i x∈hull T v := by
  simpa only [generator,Bool.false_eq_true,ite_false] using generator_invariant T v (i,false)
lemma star_invariant (T : ι → H →L[ℂ] H) (v : κ → H) (i : ι) :
    ∀ x∈hull T v,star (T i) x∈hull T v := by
  simpa only [generator,ite_true] using generator_invariant T v (i,true)
instance hull_separable [Countable ι] [Countable κ]
    (T : ι → H →L[ℂ] H) (v : κ → H) : TopologicalSpace.SeparableSpace (hull T v) := by
  apply TopologicalSpace.IsSeparable.separableSpace
  exact ((Set.countable_range (orbit T v)).isSeparable.span (R := ℂ)).closure
def reducingAlgebra (K : Submodule ℂ H) : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {T | (∀ x∈K,T x∈K) ∧ (∀ x∈K,star T x∈K)}
  zero_mem' := by simp
  add_mem' := by
    rintro S T ⟨hS,hSs⟩ ⟨hT,hTs⟩
    constructor
    · intro x hx; exact K.add_mem (hS x hx) (hT x hx)
    · intro x hx; simpa only [star_add,add_apply] using K.add_mem (hSs x hx) (hTs x hx)
  mul_mem' := by
    rintro S T ⟨hS,hSs⟩ ⟨hT,hTs⟩
    constructor
    · intro x hx; exact hS _ (hT x hx)
    · intro x hx; simpa only [star_mul,mul_apply_eq_comp] using hTs _ (hSs x hx)
  algebraMap_mem' := by
    intro c
    constructor
    · intro x hx; simpa only [Algebra.algebraMap_eq_smul_one,smul_apply,
        one_apply_eq_self] using K.smul_mem c hx
    · intro x hx; simpa only [Algebra.algebraMap_eq_smul_one,star_smul,star_one,
        smul_apply,one_apply_eq_self] using K.smul_mem (star c) hx
  star_mem' := by rintro T ⟨hT,hTs⟩; exact ⟨hTs,by simpa only [star_star] using hT⟩
lemma reducingAlgebra_closed (K : Submodule ℂ H) (hK : IsClosed (K : Set H)) :
    IsClosed (reducingAlgebra K : Set (H →L[ℂ] H)) := by
  change IsClosed {T : H →L[ℂ] H | (∀ x∈K,T x∈K) ∧ (∀ x∈K,star T x∈K)}
  simp only [Set.ofPred_and,Set.ofPred_forall]
  apply IsClosed.inter
  · exact isClosed_iInter (fun x => isClosed_iInter (fun _ =>
      hK.preimage (show Continuous (fun T : H →L[ℂ] H => T x) by fun_prop)))
  · exact isClosed_iInter (fun x => isClosed_iInter (fun _ =>
      hK.preimage (show Continuous (fun T : H →L[ℂ] H => star T x) by fun_prop)))
lemma generator_mem_reducingAlgebra (T : ι → H →L[ℂ] H) (v : κ → H) (i : ι) :
    T i∈reducingAlgebra (hull T v) := ⟨invariant T v i,star_invariant T v i⟩
lemma generated_reduces (T : ι → H →L[ℂ] H) (v : κ → H) :
    (StarAlgebra.adjoin ℂ (Set.range T)).topologicalClosure ≤ reducingAlgebra (hull T v) := by
  apply StarSubalgebra.topologicalClosure_minimal
  · apply StarAlgebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact generator_mem_reducingAlgebra T v i
  · exact reducingAlgebra_closed _ (hull_closed T v)
end Kadison.SeparableReducingHull
end
end
end
end OAI
-- SeparableTestGeometry
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace BigOperators
namespace Kadison.SeparableTest
open SeparableReducingHull ReducingRepresentation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (h : ℕ) (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H)) (Y : H →L[ℂ] H)
def generators : ((Fin h×Fin h)⊕Unit) → H →L[ℂ] H :=
  Sum.elim (fun ij => X ij.1 ij.2) (fun _ => Y)
def space (ξ : PiLp 2 (fun _ : Fin h => H)) : Submodule ℂ H := hull (generators h X Y) (fun i => ξ i)
instance space_complete (ξ : PiLp 2 (fun _ : Fin h => H)) : CompleteSpace (space h X Y ξ) :=
  SeparableReducingHull.hull_complete _ _
instance space_separable (ξ : PiLp 2 (fun _ : Fin h => H)) : TopologicalSpace.SeparableSpace (space h X Y ξ) :=
  SeparableReducingHull.hull_separable _ _
def algebra : StarSubalgebra ℂ (H →L[ℂ] H) :=
  (StarAlgebra.adjoin ℂ (Set.range (fun ij : Fin h×Fin h => X ij.1 ij.2))).topologicalClosure
instance algebra_closed : IsClosed (algebra h X : Set (H →L[ℂ] H)) :=
  StarSubalgebra.isClosed_topologicalClosure _
instance algebra_cstar : CStarAlgebra (algebra h X) := StarSubalgebra.cstarAlgebra _
local instance : PartialOrder (algebra h X) := CStarAlgebra.spectralOrder _
local instance : StarOrderedRing (algebra h X) := CStarAlgebra.spectralOrderedRing _
lemma entry_mem (i j : Fin h) : X i j∈algebra h X :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self (i,j)))
def entries : Matrix (Fin h) (Fin h) (algebra h X) := fun i j => ⟨X i j,entry_mem h X i j⟩
lemma algebra_le (P : VonNeumannAlgebra H) (hX : ∀ i j,X i j∈P) : algebra h X≤P.toStarSubalgebra := by
  apply StarSubalgebra.topologicalClosure_minimal
  · exact StarAlgebra.adjoin_le (by rintro _ ⟨⟨i,j⟩,rfl⟩; exact hX i j)
  · exact VonNeumannCStar.isClosed P
variable (ξ : PiLp 2 (fun _ : Fin h => H))
lemma algebra_reduces : algebra h X≤reducingAlgebra (space h X Y ξ) := by
  apply StarSubalgebra.topologicalClosure_minimal
  · apply StarAlgebra.adjoin_le
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact generator_mem_reducingAlgebra (generators h X Y) (fun i => ξ i) (Sum.inl (i,j))
  · exact reducingAlgebra_closed _ (hull_closed _ _)
lemma algebra_invariant (a : algebra h X) (x : H) (hx : x∈space h X Y ξ) :
    (a:H →L[ℂ] H) x∈space h X Y ξ := (algebra_reduces h X Y ξ a.property).1 x hx
lemma Y_invariant : ∀ x∈space h X Y ξ,Y x∈space h X Y ξ :=
  invariant (generators h X Y) (fun i => ξ i) (Sum.inr Unit.unit)
def representation : algebra h X →⋆ₐ[ℂ] (space h X Y ξ →L[ℂ] space h X Y ξ) :=
  restrict (algebra h X).subtype _ (algebra_invariant h X Y ξ)
def restrictedY : space h X Y ξ →L[ℂ] space h X Y ξ := Y.restrict (Y_invariant h X Y ξ)
def vector : PiLp 2 (fun _ : Fin h => space h X Y ξ) :=
  WithLp.toLp 2 (fun i => ⟨ξ i,vector_mem _ _ i⟩)
lemma include_vector : matrixInclusion (space h X Y ξ) h (vector h X Y ξ)=ξ := by ext i; rfl
lemma vector_norm : ‖vector h X Y ξ‖=‖ξ‖ := by
  rw [←(matrixInclusion (space h X Y ξ) h).norm_map,include_vector]
lemma scalar_bound (P : VonNeumannAlgebra H) (hX : ∀ i j,X i j∈P) (a : algebra h X) :
    ‖restrictedY h X Y ξ*representation h X Y ξ a-representation h X Y ξ a*restrictedY h X Y ξ‖≤
      commutatorSeminorm P Y*‖a‖ := by
  have hb := norm_commutator_compression_le (algebra h X).subtype (space h X Y ξ)
    (algebra_invariant h X Y ξ) Y a
  rw [compression_eq_restrict _ Y (Y_invariant h X Y ξ)] at hb
  exact hb.trans (commutator_bound P Y (algebra_le h X P hX a.property))
lemma seminorm_bound (P : VonNeumannAlgebra H) (hX : ∀ i j,X i j∈P) :
    commutatorSeminorm (NormalGNS.bicommutant (representation h X Y ξ).range) (restrictedY h X Y ξ)≤
      commutatorSeminorm P Y :=
  DerivationColumns.seminorm_bicommutant_le _ _ (commutatorSeminorm_nonneg P Y)
    (scalar_bound h X Y ξ P hX)
lemma matrix_norm_le : ‖matrixOperator h (fun i j => representation h X Y ξ (entries h X i j))‖≤
    ‖matrixOperator h X‖ :=
  restricted_matrix_norm_le (algebra h X).subtype (space h X Y ξ)
    (algebra_invariant h X Y ξ) h (entries h X)
lemma commutator_vector :
    (diagonalAmplification h Y*matrixOperator h X-matrixOperator h X*diagonalAmplification h Y) ξ=
    matrixInclusion (space h X Y ξ) h
      ((diagonalAmplification h (restrictedY h X Y ξ)*
        matrixOperator h (fun i j => representation h X Y ξ (entries h X i j))-
        matrixOperator h (fun i j => representation h X Y ξ (entries h X i j))*
        diagonalAmplification h (restrictedY h X Y ξ)) (vector h X Y ξ)) := by
  have hh := congrArg (fun L => L (vector h X Y ξ))
    (matrix_commutator_intertwines (algebra h X).subtype (space h X Y ξ)
      (algebra_invariant h X Y ξ) Y (Y_invariant h X Y ξ) h (entries h X))
  change (diagonalAmplification h Y*matrixOperator h X-matrixOperator h X*diagonalAmplification h Y)
      (matrixInclusion (space h X Y ξ) h (vector h X Y ξ))=_ at hh
  rw [include_vector] at hh
  exact hh
end Kadison.SeparableTest
end
end
end
end OAI
-- SeparableBoundTransfer
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace BigOperators
universe u
namespace Kadison.SeparableTest
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (P : VonNeumannAlgebra H) (Y : H →L[ℂ] H) (h : ℕ)
  (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H)) (hX : ∀ i j,X i j∈P)
include hX
lemma bound_on_vector {c : ℝ} (hc : 0≤c) (ξ : PiLp 2 (fun _ : Fin h => H))
    (hb : ‖diagonalAmplification h (restrictedY h X Y ξ)*
      matrixOperator h (fun i j => representation h X Y ξ (entries h X i j))-
      matrixOperator h (fun i j => representation h X Y ξ (entries h X i j))*
      diagonalAmplification h (restrictedY h X Y ξ)‖≤
      c*commutatorSeminorm (NormalGNS.bicommutant (representation h X Y ξ).range)
        (restrictedY h X Y ξ)*
      ‖matrixOperator h (fun i j => representation h X Y ξ (entries h X i j))‖) :
    ‖(diagonalAmplification h Y*matrixOperator h X-matrixOperator h X*diagonalAmplification h Y) ξ‖≤
      (c*commutatorSeminorm P Y*‖matrixOperator h X‖)*‖ξ‖ := by
  let σ := representation h X Y ξ
  let Z := restrictedY h X Y ξ
  let X₀ := fun i j => σ (entries h X i j)
  have hb' : ‖diagonalAmplification h Z*matrixOperator h X₀-
      matrixOperator h X₀*diagonalAmplification h Z‖≤
      c*commutatorSeminorm P Y*‖matrixOperator h X‖ :=
    hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left (seminorm_bound h X Y ξ P hX) hc)
      (matrix_norm_le h X Y ξ) (norm_nonneg (matrixOperator h X₀))
      (mul_nonneg hc (commutatorSeminorm_nonneg P Y)))
  rw [commutator_vector h X Y ξ,LinearIsometry.norm_map]
  exact ((diagonalAmplification h Z*matrixOperator h X₀-
    matrixOperator h X₀*diagonalAmplification h Z).le_opNorm (vector h X Y ξ)).trans
      (by rw [vector_norm]; exact mul_le_mul_of_nonneg_right hb' (norm_nonneg ξ))
def SeparableBound (c : ℝ) : Prop :=
  ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [TopologicalSpace.SeparableSpace K]
    (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) (h : ℕ),1≤h →
    ∀ X : Matrix (Fin h) (Fin h) (K →L[ℂ] K), (∀ i j,X i j∈P) →
    ‖diagonalAmplification h Y*matrixOperator h X-matrixOperator h X*diagonalAmplification h Y‖≤
      c*commutatorSeminorm P Y*‖matrixOperator h X‖
omit hX in
lemma SeparableBound.on_range {c : ℝ} (hsep : SeparableBound.{u} c)
    {A K : Type u} [CStarAlgebra A] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [TopologicalSpace.SeparableSpace K]
    (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (Z : K →L[ℂ] K) (h : ℕ) (hh : 1≤h)
    (W : Matrix (Fin h) (Fin h) A) :
    ‖diagonalAmplification h Z*matrixOperator h (fun i j => σ (W i j))-
      matrixOperator h (fun i j => σ (W i j))*diagonalAmplification h Z‖≤
      c*commutatorSeminorm (NormalGNS.bicommutant σ.range) Z*
        ‖matrixOperator h (fun i j => σ (W i j))‖ := by
  apply hsep K _ Z h hh
  intro i j
  exact NormalGNS.subset_bicommutant σ.range ⟨W i j,rfl⟩
omit hX in
lemma restricted_bound {c : ℝ} (hsep : SeparableBound.{u} c) (hh : 1≤h)
    (ξ : PiLp 2 (fun _ : Fin h => H)) :
    ‖diagonalAmplification h (restrictedY h X Y ξ)*
      matrixOperator h (fun i j => representation h X Y ξ (entries h X i j))-
      matrixOperator h (fun i j => representation h X Y ξ (entries h X i j))*
      diagonalAmplification h (restrictedY h X Y ξ)‖≤
      c*commutatorSeminorm (NormalGNS.bicommutant (representation h X Y ξ).range)
        (restrictedY h X Y ξ)*
      ‖matrixOperator h (fun i j => representation h X Y ξ (entries h X i j))‖ := by
  exact hsep.on_range (representation h X Y ξ) (restrictedY h X Y ξ) h hh (entries h X)
theorem bound_of_separable_bound {c : ℝ} (hc : 0≤c)
    (hsep : SeparableBound.{u} c) (hh : 1≤h) :
    ‖diagonalAmplification h Y*matrixOperator h X-matrixOperator h X*diagonalAmplification h Y‖≤
      c*commutatorSeminorm P Y*‖matrixOperator h X‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hc (commutatorSeminorm_nonneg P Y)) (norm_nonneg _))
  intro ξ
  exact bound_on_vector P Y h X hX hc ξ (restricted_bound Y h X hsep hh ξ)
end Kadison.SeparableTest
end
end
end
end OAI
-- SeparableSmall
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace
universe u
namespace Kadison.SeparableSmall
variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem small : Small.{0} H := by
  obtain ⟨F,hF⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X:=H)
  exact small_of_injective hF.injective
local instance separableSmallSmall : Small.{0} H := small H
abbrev Model : Type := Shrink H
instance model_inner : InnerProductSpace ℂ (Model H) where
  inner x y := inner ℂ ((equivShrink H).symm x) ((equivShrink H).symm y)
  conj_inner_symm x y := inner_conj_symm _ _
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner ((equivShrink H).symm x)
  add_left x y z := by
    change inner ℂ (Shrink.linearEquiv ℂ H (x+y)) _ = _
    rw [map_add,inner_add_left]
    rfl
  smul_left x y c := by
    change inner ℂ (Shrink.linearEquiv ℂ H (c • x)) _ = _
    rw [map_smul,inner_smul_left]
    rfl
def unitary : Model H ≃ₗᵢ[ℂ] H where
  toLinearEquiv := Shrink.linearEquiv ℂ H
  norm_map' _ := rfl
instance model_complete : CompleteSpace (Model H) :=
  (unitary H).toIsometryEquiv.completeSpace_iff.mpr inferInstance
instance model_separable : TopologicalSpace.SeparableSpace (Model H) :=
  (unitary H).symm.surjective.denseRange.separableSpace (unitary H).symm.continuous
end Kadison.SeparableSmall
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
-- UnitaryMainTransport
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace BigOperators
namespace Kadison.UnitaryTransport
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (U : H ≃ₗᵢ[ℂ] K)
def algebra (M : VonNeumannAlgebra H) : VonNeumannAlgebra K where
  toStarSubalgebra := M.toStarSubalgebra.map U.conjStarAlgEquiv.toStarAlgHom
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (U.conjStarAlgEquiv.toMulEquiv '' (M : Set (H →L[ℂ] H))))=_
    rw [EquivariantBicommutant.bicommutant_image U.conjStarAlgEquiv.toMulEquiv]
    change U.conjStarAlgEquiv.toMulEquiv '' Set.centralizer (Set.centralizer M.carrier)=_
    rw [M.centralizer_centralizer']
    rfl
@[simp] lemma mem_algebra (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) :
    U.conjStarAlgEquiv a∈algebra U M ↔ a∈M := by
  change (∃ b,b∈M ∧ U.conjStarAlgEquiv b=U.conjStarAlgEquiv a) ↔ a∈M
  constructor
  · rintro ⟨b,hb,he⟩
    exact U.conjStarAlgEquiv.injective he ▸ hb
  · intro ha; exact ⟨a,ha,rfl⟩
lemma conj_norm (a : H →L[ℂ] H) : ‖U.conjStarAlgEquiv a‖=‖a‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
    intro x
    simpa only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.norm_map]
      using a.le_opNorm (U.symm x)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.norm_map,
      U.symm_apply_apply] using (U.conjStarAlgEquiv a).le_opNorm (U x)
lemma seminorm (M : VonNeumannAlgebra H) (Y : H →L[ℂ] H) :
    commutatorSeminorm (algebra U M) (U.conjStarAlgEquiv Y)=commutatorSeminorm M Y := by
  apply le_antisymm
  · apply commutatorSeminorm_le
    rintro a ⟨b,hb,rfl⟩ hna
    change ‖U.conjStarAlgEquiv Y * U.conjStarAlgEquiv b -
      U.conjStarAlgEquiv b * U.conjStarAlgEquiv Y‖ ≤ _
    rw [←map_mul,←map_mul,←map_sub,conj_norm]
    change ‖U.conjStarAlgEquiv b‖ ≤ 1 at hna
    exact commutator_bound_unitball M Y hb (by simpa only [conj_norm] using hna)
  · apply commutatorSeminorm_le
    intro a ha hna
    have hh := commutator_bound_unitball (algebra U M) (U.conjStarAlgEquiv Y)
      ((mem_algebra U M a).mpr ha) (by
        rw [conj_norm]
        exact hna)
    simpa only [←map_mul U.conjStarAlgEquiv,←map_sub U.conjStarAlgEquiv,
      conj_norm] using hh
def copies (h : ℕ) : PiLp 2 (fun _ : Fin h => H) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin h => K) :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ => U)
omit [CompleteSpace H] [CompleteSpace K] in
@[simp] lemma copies_apply (h : ℕ) (x : PiLp 2 (fun _ : Fin h => H)) (i : Fin h) :
    copies U h x i=U (x i) := rfl
omit [CompleteSpace H] [CompleteSpace K] in
@[simp] lemma copies_symm_apply (h : ℕ) (x : PiLp 2 (fun _ : Fin h => K)) (i : Fin h) :
    (copies U h).symm x i=U.symm (x i) := rfl
lemma diagonal (h : ℕ) (Y : H →L[ℂ] H) :
    (copies U h).conjStarAlgEquiv (diagonalAmplification h Y)=
      diagonalAmplification h (U.conjStarAlgEquiv Y) := by
  ext x i
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,copies_apply,copies_symm_apply,
    diagonalAmplification_apply]
lemma matrix (h : ℕ) (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H)) :
    (copies U h).conjStarAlgEquiv (matrixOperator h X)=
      matrixOperator h (fun i j => U.conjStarAlgEquiv (X i j)) := by
  ext x i
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,copies_apply,copies_symm_apply,
    matrixOperator_apply,map_sum]
  simpa only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] using
    (matrixOperator_apply h (fun i j => U.conjStarAlgEquiv (X i j)) x i).symm
lemma matrix_norm (h : ℕ) (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H)) :
    ‖matrixOperator h (fun i j => U.conjStarAlgEquiv (X i j))‖=‖matrixOperator h X‖ := by
  rw [←matrix,conj_norm]
lemma matrix_commutator_norm (h : ℕ) (Y : H →L[ℂ] H)
    (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H)) :
    ‖diagonalAmplification h (U.conjStarAlgEquiv Y)*
        matrixOperator h (fun i j => U.conjStarAlgEquiv (X i j))-
      matrixOperator h (fun i j => U.conjStarAlgEquiv (X i j))*
        diagonalAmplification h (U.conjStarAlgEquiv Y)‖=
      ‖diagonalAmplification h Y*matrixOperator h X-matrixOperator h X*diagonalAmplification h Y‖ := by
  rw [←diagonal,←matrix,←map_mul,←map_mul,←map_sub,conj_norm]
end Kadison.UnitaryTransport
end
end
end
end OAI
-- SeparableUniverseTransfer
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace BigOperators
universe u
namespace Kadison.SeparableTest
theorem SeparableBound.lift {c : ℝ} (hsmall : SeparableBound.{0} c) :
    SeparableBound.{u} c := by
  intro H _ _ _ _ P Y h hh X hX
  let U := (SeparableSmall.unitary H).symm
  let Q := UnitaryTransport.algebra U P
  have hb := hsmall (SeparableSmall.Model H) Q (U.conjStarAlgEquiv Y) h hh
    (fun i j => U.conjStarAlgEquiv (X i j))
    (fun i j => (UnitaryTransport.mem_algebra U P (X i j)).mpr (hX i j))
  change ‖diagonalAmplification h (U.conjStarAlgEquiv Y)*
    matrixOperator h (fun i j => U.conjStarAlgEquiv (X i j))-
    matrixOperator h (fun i j => U.conjStarAlgEquiv (X i j))*
    diagonalAmplification h (U.conjStarAlgEquiv Y)‖≤
    c*commutatorSeminorm (UnitaryTransport.algebra U P) (U.conjStarAlgEquiv Y)*
    ‖matrixOperator h (fun i j => U.conjStarAlgEquiv (X i j))‖ at hb
  simpa only [UnitaryTransport.matrix_commutator_norm,UnitaryTransport.seminorm,
    UnitaryTransport.matrix_norm] using hb
theorem bound_of_small_separable_bound {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (P : VonNeumannAlgebra H)
    (Y : H →L[ℂ] H) (h : ℕ) (hh : 1≤h)
    (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H)) (hX : ∀ i j,X i j∈P)
    {c : ℝ} (hc : 0≤c) (hsmall : SeparableBound.{0} c) :
    ‖diagonalAmplification h Y*matrixOperator h X-matrixOperator h X*diagonalAmplification h Y‖≤
      c*commutatorSeminorm P Y*‖matrixOperator h X‖ :=
  bound_of_separable_bound P Y h X hX hc hsmall.lift hh
end Kadison.SeparableTest
end
end
end
end OAI
-- AbelianGNSMaximal
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace Topology ComplexOrder
namespace Kadison.NormalGNS
open TracialGNS
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
lemma rightMul_eq_left_of_commutative (hc : ∀ a b : M,a*b=b*a)
    (hτ : ∀ a b : M,τ (a*b)=τ (b*a)) (a : M) :
    rightMul τ hτ a=τ.gnsStarAlgHom a := by
  ext x
  refine (algebraVector_dense τ).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro b
  simp only [algebraVector_apply,rightMul_coe,PositiveLinearMap.ofPreGNS_toPreGNS,left_coe,hc b a]
theorem commutant_range_eq_of_commutative (hc : ∀ a b : M,a*b=b*a)
    (hn : BoundedWOTContinuous M τ) :
    Set.centralizer (Set.range τ.gnsStarAlgHom)=Set.range τ.gnsStarAlgHom := by
  have ht : ∀ a b : M,τ (a*b)=τ (b*a) := fun a b => congrArg τ (hc a b)
  apply Set.Subset.antisymm
  · intro T hT
    obtain ⟨b,hb,hTb,_⟩ := TracialGNS.commutation τ ht hT
    rw [range_bicommutant M τ ht hn] at hb
    obtain ⟨a,rfl⟩ := hb
    refine ⟨a,?_⟩
    rw [rightOperator_original] at hTb
    exact (hTb.trans (rightMul_eq_left_of_commutative M τ hc ht a)).symm
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact (map_mul τ.gnsStarAlgHom b a).symm.trans
      ((congrArg τ.gnsStarAlgHom (hc b a)).trans (map_mul τ.gnsStarAlgHom a b))
end Kadison.NormalGNS
end
end
end
end OAI
-- CyclicSpectralMeasure
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory
open scoped ComplexOrder InnerProductSpace CompactlySupported
namespace Kadison.CyclicSpectral
variable {Ω H : Type*} [TopologicalSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def complexify (f : C_c(Ω,ℝ)) : C(Ω,ℂ) :=
  ⟨fun x => (f x:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
lemma complexify_add (f g : C_c(Ω,ℝ)) : complexify (f+g)=complexify f+complexify g := by
  ext x
  simp [complexify]
lemma complexify_smul (r : ℝ) (f : C_c(Ω,ℝ)) : complexify (r•f)=(r:ℂ)•complexify f := by
  ext x
  simp [complexify]
lemma complexify_sub (f g : C_c(Ω,ℝ)) : complexify (f-g)=complexify f-complexify g := by
  ext x
  simp [complexify]
lemma complexify_nonneg {f : C_c(Ω,ℝ)} (hf : 0≤f) : 0≤complexify f := by
  intro x
  exact Complex.zero_le_real.mpr (hf x)
def vectorFunctional (ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) : C_c(Ω,ℝ) →ₚ[ℝ] ℝ where
  toFun f := (inner ℂ ξ (ρ (complexify f) ξ)).re
  map_add' f g := by simp [complexify_add]
  map_smul' r f := by
    rw [complexify_smul,map_smul]
    simp
  monotone' := by
    intro f g hfg
    have hp : 0≤ρ (complexify (g-f)) := map_nonneg ρ (complexify_nonneg (sub_nonneg.mpr hfg))
    have hi := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hp).re_inner_nonneg_right ξ
    simpa [complexify_sub,inner_sub_right,sub_nonneg] using hi
variable [T2Space Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
def measure (ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) : Measure Ω :=
  RealRMK.rieszMeasure (vectorFunctional ρ ξ)
instance measure_regular (ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) :
    (measure ρ ξ).Regular := inferInstanceAs (RealRMK.rieszMeasure (vectorFunctional ρ ξ)).Regular
instance measure_finite (ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) :
    IsFiniteMeasure (measure ρ ξ) := inferInstance
lemma integral_real (ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (f : C_c(Ω,ℝ)) :
    ∫ x,f x ∂measure ρ ξ=(inner ℂ ξ (ρ (complexify f) ξ)).re :=
  RealRMK.integral_rieszMeasure (vectorFunctional ρ ξ) f
end Kadison.CyclicSpectral
end
end
end
end OAI
-- CyclicSpectralNorm
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory
open scoped ComplexOrder InnerProductSpace CompactlySupported ComplexConjugate
namespace Kadison.CyclicSpectral
variable {Ω H : Type*} [TopologicalSpace Ω] [T2Space Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def normSqFunction (f : C(Ω,ℂ)) : C_c(Ω,ℝ) :=
  CompactlySupportedContinuousMap.continuousMapEquiv
    ⟨fun x => Complex.normSq (f x),Complex.continuous_normSq.comp f.continuous⟩
omit [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
lemma complexify_normSq (f : C(Ω,ℂ)) : complexify (normSqFunction f)=star f*f := by
  ext x
  change (Complex.normSq (f x):ℂ)=star (f x)*f x
  simp [Complex.normSq_eq_conj_mul_self]
lemma representation_norm_integral (ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (f : C(Ω,ℂ)) :
    ‖ρ f ξ‖^2=∫ x,Complex.normSq (f x) ∂measure ρ ξ := by
  have hi := integral_real ρ ξ (normSqFunction f)
  rw [complexify_normSq,map_mul,map_star] at hi
  change (∫ x,Complex.normSq (f x) ∂measure ρ ξ)=
    (inner ℂ ξ ((ρ f).adjoint (ρ f ξ))).re at hi
  rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K] at hi
  change (∫ x,Complex.normSq (f x) ∂measure ρ ξ)=
    ((Complex.ofReal ‖ρ f ξ‖)^2).re at hi
  rw [←Complex.ofReal_pow, Complex.ofReal_re] at hi
  exact hi.symm
lemma toLp_norm_eq (ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (f : C(Ω,ℂ)) :
    ‖ContinuousMap.toLp 2 (measure ρ ξ) ℂ f‖=‖ρ f ξ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),MeasureTheory.ContinuousMap.inner_toLp]
  simp_rw [Complex.mul_conj]
  rw [integral_complex_ofReal]
  simpa using (representation_norm_integral ρ ξ f).symm
end Kadison.CyclicSpectral
end
end
end
end OAI
-- DecomposableOperator
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexOrder InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
lemma measurable_apply_simple (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ) (f : SimpleFunc Ω H) :
    AEStronglyMeasurable (fun a => T a (f a)) μ := by
  classical
  induction f with
  | const c => exact hm c
  | @pcw f g s hs hf hg =>
    convert AEStronglyMeasurable.piecewise hs hf.restrict hg.restrict using 1
    funext a
    change T a (if a∈s then f a else g a)=(if a∈s then T a (f a) else T a (g a))
    split_ifs <;> rfl
lemma measurable_apply (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    {f : Ω → H} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun a => T a (f a)) μ := by
  obtain ⟨s,hs⟩ := hf.stronglyMeasurable_mk
  apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => measurable_apply_simple μ T hm (s n))
  filter_upwards [hf.ae_eq_mk] with a ha
  rw [ha]
  exact (T a).continuous.continuousAt.tendsto.comp (hs a)
lemma memLp_apply (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (f : Lp H 2 μ) :
    MemLp (fun a => T a (f a)) 2 μ := by
  apply (Lp.memLp f).of_le_mul (measurable_apply μ T hm (Lp.aestronglyMeasurable f))
  filter_upwards [hb] with a ha
  exact ((T a).le_opNorm (f a)).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
def act (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (f : Lp H 2 μ) : Lp H 2 μ :=
  (memLp_apply μ T hm hb f).toLp _
lemma act_ae (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (f : Lp H 2 μ) :
    act μ T hm hb f =ᵐ[μ] fun a => T a (f a) := MemLp.coeFn_toLp _
lemma act_add (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (f g : Lp H 2 μ) :
    act μ T hm hb (f+g)=act μ T hm hb f+act μ T hm hb g := by
  apply Lp.ext
  filter_upwards [act_ae μ T hm hb (f+g),act_ae μ T hm hb f,act_ae μ T hm hb g,
    Lp.coeFn_add f g,Lp.coeFn_add (act μ T hm hb f) (act μ T hm hb g)] with a h1 h2 h3 h4 h5
  rw [h1,h4,h5]
  change T a (f a+g a)=act μ T hm hb f a+act μ T hm hb g a
  rw [map_add,h2,h3]
lemma act_smul (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (c : ℂ) (f : Lp H 2 μ) :
    act μ T hm hb (c • f)=c • act μ T hm hb f := by
  apply Lp.ext
  filter_upwards [act_ae μ T hm hb (c • f),act_ae μ T hm hb f,
    Lp.coeFn_smul c f,Lp.coeFn_smul c (act μ T hm hb f)] with a h1 h2 h3 h4
  simp [h1,h2,h3,h4]
lemma act_norm_le (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b d : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (hd : ∀ᵐ a ∂μ,‖T a‖≤d) (f : Lp H 2 μ) :
    ‖act μ T hm hb f‖≤d*‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [act_ae μ T hm hb f,hd] with a ha hda
  rw [ha]
  exact ((T a).le_opNorm (f a)).trans (mul_le_mul_of_nonneg_right hda (norm_nonneg _))
def operator (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  ({toFun := act μ T hm hb
    map_add' := act_add μ T hm hb
    map_smul' := act_smul μ T hm hb} : Lp H 2 μ →ₗ[ℂ] Lp H 2 μ).mkContinuous b
      (act_norm_le μ T hm hb hb)
lemma operator_ae (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (f : Lp H 2 μ) :
    operator μ T hm hb f =ᵐ[μ] fun a => T a (f a) := act_ae μ T hm hb f
lemma operator_norm_le (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b d : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (hd0 : 0≤d) (hd : ∀ᵐ a ∂μ,‖T a‖≤d) :
    ‖operator μ T hm hb‖≤d :=
  ContinuousLinearMap.opNorm_le_bound _ hd0 (act_norm_le μ T hm hb hd)
end Kadison.Decomposable
end
end
end
end OAI
-- CyclicSpectralUnitary
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.CyclicSpectral
variable {Ω H : Type*} [TopologicalSpace Ω] [T2Space Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def orbitMap (ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) : C(Ω,ℂ) →ₗ[ℂ] H where
  toFun f := ρ f ξ
  map_add' f g := by simp
  map_smul' z f := by simp
def unitary (ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hd : DenseRange (orbitMap ρ ξ)) : Lp ℂ 2 (measure ρ ξ) ≃ₗᵢ[ℂ] H :=
  (LinearEquiv.refl ℂ C(Ω,ℂ)).extendOfIsometry
    (ContinuousMap.toLp 2 (measure ρ ξ) ℂ).toLinearMap (orbitMap ρ ξ)
    (ContinuousMap.toLp_denseRange ℂ (measure ρ ξ) ℂ (p:=2) (by norm_num)) hd
    (fun f => (toLp_norm_eq ρ ξ f).symm)
lemma unitary_toLp (ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hd : DenseRange (orbitMap ρ ξ)) (f : C(Ω,ℂ)) :
    unitary ρ ξ hd (ContinuousMap.toLp 2 (measure ρ ξ) ℂ f)=ρ f ξ := by
  exact LinearEquiv.extendOfIsometry_eq ..
variable (μ : Measure Ω)
def scalarMultiplier (f : C(Ω,ℂ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  Decomposable.operator μ (fun x => (f x) • (1 : ℂ →L[ℂ] ℂ))
    (fun z => by
      change AEStronglyMeasurable (fun x => f x*z) μ
      exact (f.continuous.mul continuous_const).aestronglyMeasurable)
    (Eventually.of_forall (fun x => by
      simpa using f.norm_coe_le_norm x))
omit [T2Space Ω] in
lemma scalarMultiplier_ae (f : C(Ω,ℂ)) (v : Lp ℂ 2 μ) :
    scalarMultiplier μ f v=ᵐ[μ] fun x => f x*v x :=
  Decomposable.operator_ae ..
omit [T2Space Ω] in
lemma scalarMultiplier_toLp [IsFiniteMeasure μ] (f g : C(Ω,ℂ)) :
    scalarMultiplier μ f (ContinuousMap.toLp 2 μ ℂ g)=ContinuousMap.toLp 2 μ ℂ (f*g) := by
  apply Lp.ext
  filter_upwards [scalarMultiplier_ae μ f (ContinuousMap.toLp 2 μ ℂ g),
    ContinuousMap.coeFn_toLp (𝕜:=ℂ) (p:=2) μ g,ContinuousMap.coeFn_toLp (𝕜:=ℂ) (p:=2) μ (f*g)] with x hx hg hfg
  rw [hx,hg,hfg]
  rfl
lemma unitary_intertwines (ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hd : DenseRange (orbitMap ρ ξ)) (f : C(Ω,ℂ)) (v : Lp ℂ 2 (measure ρ ξ)) :
    unitary ρ ξ hd (scalarMultiplier (measure ρ ξ) f v)=ρ f (unitary ρ ξ hd v) := by
  apply (ContinuousMap.toLp_denseRange ℂ (measure ρ ξ) ℂ (p:=2) (by norm_num)).induction_on v
    (p:=fun v => unitary ρ ξ hd (scalarMultiplier (measure ρ ξ) f v)=ρ f (unitary ρ ξ hd v))
  · apply isClosed_eq
    · exact (unitary ρ ξ hd).continuous.comp (scalarMultiplier (measure ρ ξ) f).continuous
    · exact (ρ f).continuous.comp (unitary ρ ξ hd).continuous
  · intro g
    rw [scalarMultiplier_toLp,unitary_toLp,unitary_toLp,map_mul]
    rfl
end Kadison.CyclicSpectral
end
end
end
end OAI
-- CyclicGelfandModel
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory
open scoped Topology
namespace Kadison.CyclicSpectral
variable {A H : Type*} [CommCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
abbrev spectrumSpace := WeakDual.characterSpace ℂ A
variable [MeasurableSpace (spectrumSpace (A:=A))] [BorelSpace (spectrumSpace (A:=A))]
def gelfandRepresentation (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    C(spectrumSpace (A:=A),ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  ρ.comp (gelfandStarTransform A).symm.toStarAlgHom
omit [MeasurableSpace (spectrumSpace (A:=A))] [BorelSpace (spectrumSpace (A:=A))] in
lemma gelfandRepresentation_dense (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hd : DenseRange (fun a : A => ρ a ξ)) :
    DenseRange (orbitMap (gelfandRepresentation ρ) ξ) := by
  apply hd.mono
  rintro y ⟨a,rfl⟩
  refine ⟨gelfandStarTransform A a,?_⟩
  change ρ ((gelfandStarTransform A).symm (gelfandStarTransform A a)) ξ=ρ a ξ
  rw [(gelfandStarTransform A).symm_apply_apply]
theorem exists_gelfand_model (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hd : DenseRange (fun a : A => ρ a ξ)) :
    ∃ μ : Measure (spectrumSpace (A:=A)), IsFiniteMeasure μ ∧
      ∃ U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] H,
        ∀ (a : A) (v : Lp ℂ 2 μ), U (scalarMultiplier μ (gelfandStarTransform A a) v)=ρ a (U v) := by
  let σ := gelfandRepresentation ρ
  let μ := measure σ ξ
  let U := unitary σ ξ (gelfandRepresentation_dense ρ ξ hd)
  refine ⟨μ,inferInstance,U,?_⟩
  intro a v
  have h := unitary_intertwines σ ξ (gelfandRepresentation_dense ρ ξ hd)
    (gelfandStarTransform A a) v
  have he : σ (gelfandStarTransform A a)=ρ a := by
    change ρ ((gelfandStarTransform A).symm (gelfandStarTransform A a))=ρ a
    rw [(gelfandStarTransform A).symm_apply_apply]
  rw [he] at h
  exact h
end Kadison.CyclicSpectral
end
end
end
end OAI
-- FaithfulNormalFunctional
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped InnerProductSpace ComplexOrder Topology
namespace Kadison.FaithfulNormalFunctional
variable {H : Type*} [NormedAddCommGroup H]
variable (x : ℕ → H)
def weight (n : ℕ) : ℝ := (1/2:ℝ)^n/(1+‖x n‖^2)
lemma weight_pos (n : ℕ) : 0<weight x n := by
  apply div_pos
  · positivity
  · positivity
lemma weight_norm_bound (n : ℕ) : weight x n*‖x n‖^2≤(1/2:ℝ)^n := by
  have hd : 0<1+‖x n‖^2 := by positivity
  rw [weight,div_mul_eq_mul_div,div_le_iff₀ hd]
  nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤1/2) n]
variable [InnerProductSpace ℂ H]
def term (n : ℕ) (T : H →L[ℂ] H) : ℂ :=
  (weight x n:ℂ)*inner ℂ (x n) (T (x n))
lemma term_bound (n : ℕ) (T : H →L[ℂ] H) : ‖term x n T‖≤(1/2:ℝ)^n*‖T‖ := by
  rw [term,norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_pos x n).le]
  calc
    _≤weight x n*(‖x n‖*(‖T‖*‖x n‖)) := mul_le_mul_of_nonneg_left
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)))
      (weight_pos x n).le
    _=(weight x n*‖x n‖^2)*‖T‖ := by ring
    _≤_ := mul_le_mul_of_nonneg_right (weight_norm_bound x n) (norm_nonneg T)
lemma term_summable (T : H →L[ℂ] H) : Summable (fun n => term x n T) :=
  ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)).mul_right ‖T‖).of_norm_bounded
    (fun n => term_bound x n T)
lemma term_add (n : ℕ) (S T : H →L[ℂ] H) : term x n (S+T)=term x n S+term x n T := by
  simp [term,mul_add]
lemma term_smul (n : ℕ) (z : ℂ) (T : H →L[ℂ] H) : term x n (z•T)=z*term x n T := by
  simp only [term,smul_apply,inner_smul_right]
  ring
lemma term_nonneg (n : ℕ) {T : H →L[ℂ] H} (hT : 0≤T) : 0≤term x n T := by
  apply mul_nonneg (Complex.zero_le_real.mpr (weight_pos x n).le)
  exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hT).inner_nonneg_right _
def functional : (H →L[ℂ] H) →ₚ[ℂ] ℂ where
  toFun T := ∑' n,term x n T
  map_add' S T := by simp_rw [term_add]; exact (term_summable x S).tsum_add (term_summable x T)
  map_smul' z T := by simp_rw [term_smul,tsum_mul_left]; rfl
  monotone' := by
    intro S T hST
    have hnon : 0≤∑' n,term x n (T-S) := tsum_nonneg (fun n => term_nonneg x n ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr ((ContinuousLinearMap.le_def _ _).mp hST)))
    have hsub : (∑' n,term x n (T-S))=(∑' n,term x n T)-(∑' n,term x n S) := by
      rw [←(term_summable x T).tsum_sub (term_summable x S)]
      congr 1
      ext n
      simp [term,mul_sub]
    rw [hsub] at hnon
    exact sub_nonneg.mp hnon
variable [CompleteSpace H]
lemma functional_faithful (hd : DenseRange x) (T : H →L[ℂ] H)
    (hz : functional x (star T*T)=0) : T=0 := by
  have hzero (n : ℕ) : T (x n)=0 := by
    have hterm : term x n (star T*T)=0 := by
      apply le_antisymm ?_ (term_nonneg x n (star_mul_self_nonneg _))
      have ht := (term_summable x (star T*T)).le_tsum n
        (fun j _ => term_nonneg x j (star_mul_self_nonneg _))
      exact ht.trans_eq hz
    change (weight x n:ℂ)*inner ℂ (x n) (T.adjoint (T (x n)))=0 at hterm
    rw [ContinuousLinearMap.adjoint_inner_right] at hterm
    exact inner_self_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (weight_pos x n))))
  ext y
  exact hd.induction_on y (isClosed_eq T.continuous continuous_const) hzero
lemma functional_boundedWOT (C : ℝ) :
    Continuous (fun a : {T : H →WOT[ℂ] H // ‖T.toCLM‖≤C} => functional x a.val.toCLM) := by
  apply continuous_tsum
    (u:=fun n => (1/2:ℝ)^n*max C 0)
  · intro n
    exact continuous_const.mul (ContinuousLinearMapWOT.continuous_inner_apply
      continuous_subtype_val (x n) (x n))
  · exact (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)).mul_right _
  · intro n a
    exact (term_bound x n a.val.toCLM).trans (mul_le_mul_of_nonneg_left
      (a.property.trans (le_max_left _ _)) (by positivity))
end Kadison.FaithfulNormalFunctional
end
end
end
end OAI
-- FaithfulNormalStateProducer
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology ComplexOrder
namespace Kadison
namespace FaithfulNormalFunctional
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (x : ℕ → H) (M : VonNeumannAlgebra H)
def restricted : M →ₚ[ℂ] ℂ where
  toFun a := functional x (a : H →L[ℂ] H)
  map_add' _ _ := (functional x).map_add _ _
  map_smul' _ _ := (functional x).map_smul _ _
  monotone' := fun _ _ h => (functional x).monotone h
lemma restricted_faithful (hd : DenseRange x) (a : M)
    (hz : restricted x M (star a*a)=0) : a=0 :=
  Subtype.ext (functional_faithful x hd (a : H →L[ℂ] H) hz)
lemma restricted_normal : NormalGNS.BoundedWOTContinuous M (restricted x M) := by
  intro C
  let f : {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C} →
      {T : H →WOT[ℂ] H // ‖T.toCLM‖≤C} := fun a => ⟨a.val,a.property.2⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk (fun a => a.property.2)
  exact (functional_boundedWOT x C).comp hf
end FaithfulNormalFunctional
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem exists_faithful_normal_positive [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) :
    ∃ τ : M →ₚ[ℂ] ℂ, NormalGNS.BoundedWOTContinuous M τ ∧
      ∀ a : M,τ (star a*a)=0 → a=0 := by
  obtain ⟨x,hx⟩ := TopologicalSpace.exists_dense_seq H
  exact ⟨FaithfulNormalFunctional.restricted x M,
    FaithfulNormalFunctional.restricted_normal x M,
    FaithfulNormalFunctional.restricted_faithful x M hx⟩
end Kadison
end
end
end
end OAI
-- AbelianGNSSpectral
namespace OAI
noncomputable section
open MeasureTheory
open scoped Topology ComplexOrder
namespace Kadison.CentralSpectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H)
instance centerCommCStar : CommCStarAlgebra (CentralCorner.center M) where
  mul_comm a b := Subtype.ext (((CentralCorner.mem_center M a).mp a.property).2 b
    (((CentralCorner.mem_center M b).mp b.property).1)).symm
abbrev Spectrum := WeakDual.characterSpace ℂ (CentralCorner.center M)
instance spectrumMeasurable : MeasurableSpace (Spectrum M) := borel (Spectrum M)
instance spectrumBorel : BorelSpace (Spectrum M) := ⟨rfl⟩
theorem exists_center_gns_model [TopologicalSpace.SeparableSpace H] :
    ∃ τ : (CentralCorner.center M) →ₚ[ℂ] ℂ,
      NormalGNS.BoundedWOTContinuous (CentralCorner.center M) τ ∧
      (∀ a,τ (star a*a)=0 → a=0) ∧
      ∃ μ : Measure (Spectrum M), IsFiniteMeasure μ ∧
        ∃ U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] τ.GNS,
          (∀ (a : CentralCorner.center M) (v : Lp ℂ 2 μ),
            U (CyclicSpectral.scalarMultiplier μ (gelfandStarTransform _ a) v)=
              τ.gnsStarAlgHom a (U v)) ∧
          TopologicalSpace.SeparableSpace (Lp ℂ 2 μ) := by
  classical
  let hτ := exists_faithful_normal_positive (H := H) (CentralCorner.center M)
  let τ := hτ.choose
  have hn := hτ.choose_spec.1
  have hf := hτ.choose_spec.2
  let hmodel := CyclicSpectral.exists_gelfand_model
    (A := CentralCorner.center M) (H := τ.GNS)
    (by exact τ.gnsStarAlgHom) (by exact TracialGNS.vacuum τ)
    (by exact TracialGNS.dense_cyclic_orbit τ)
  let μ := hmodel.choose
  have hμ := hmodel.choose_spec.1
  let U := hmodel.choose_spec.2.choose
  have hU := hmodel.choose_spec.2.choose_spec
  let : TopologicalSpace.SeparableSpace τ.GNS := NormalGNS.separable_gns _ τ hn
  exact ⟨τ,hn,hf,μ,hμ,U,hU,U.isometry.isEmbedding.separableSpace⟩
end Kadison.CentralSpectral
end
end OAI
-- MaximalAbelianTransport
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison
variable {A H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
lemma range_of_maximal_conjugate (U : H ≃ₗᵢ[ℂ] G) (σ : A → (H →L[ℂ] H)) (ρ : A → (G →L[ℂ] G))
    (hρ : Set.centralizer (Set.range ρ)=Set.range ρ)
    (hU : ∀ a,U.conjStarAlgEquiv (σ a)=ρ a)
    (T : H →L[ℂ] H) (hT : ∀ a,Commute (σ a) T) : ∃ a,σ a=T := by
  have ht : U.conjStarAlgEquiv T∈Set.centralizer (Set.range ρ) := by
    rintro _ ⟨a,rfl⟩
    rw [←hU,←map_mul,←map_mul]
    exact congrArg U.conjStarAlgEquiv (hT a).eq
  rw [hρ] at ht
  obtain ⟨a,ha⟩ := ht
  exact ⟨a,U.conjStarAlgEquiv.injective ((hU a).trans ha)⟩
end Kadison
end
end
end
end OAI
-- DecomposableNorm
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexOrder InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
lemma l2_norm_sq (f : Lp H 2 μ) : ‖f‖^2=∫ a,‖f a‖^2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ←integral_re (L2.integrable_inner f f)]
  congr 1
  ext a
  exact (norm_sq_eq_re_inner (𝕜:=ℂ) (f a)).symm
lemma indicator_norm_sq (s : Set Ω) (hs : MeasurableSet s) (hμs : μ s≠⊤) (ξ : H) :
    ‖indicatorConstLp 2 hs hμs ξ‖^2=∫ _ in s,‖ξ‖^2 ∂μ := by
  classical
  rw [l2_norm_sq,←integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p:=2) (hs:=hs) (hμs:=hμs) (c:=ξ)] with a ha
  rw [ha]
  by_cases hx : a∈s <;> simp [hx]
lemma operator_indicator_norm_sq (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b)
    (s : Set Ω) (hs : MeasurableSet s) (hμs : μ s≠⊤) (ξ : H) :
    ‖operator μ T hm hb (indicatorConstLp 2 hs hμs ξ)‖^2=∫ a in s,‖T a ξ‖^2 ∂μ := by
  classical
  rw [l2_norm_sq,←integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [operator_ae μ T hm hb (indicatorConstLp 2 hs hμs ξ),
    indicatorConstLp_coeFn (p:=2) (hs:=hs) (hμs:=hμs) (c:=ξ)] with a ha hc
  rw [ha,hc]
  by_cases hx : a∈s <;> simp [hx]
variable [IsFiniteMeasure μ]
lemma fixed_vector_ae_bound (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b d : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (hd : 0≤d)
    (hn : ‖operator μ T hm hb‖≤d) (ξ : H) :
    ∀ᵐ a ∂μ,‖T a ξ‖≤d*‖ξ‖ := by
  have hmem : MemLp (fun a => T a ξ) 2 μ := by
    apply (memLp_const ξ).of_le_mul (hm ξ)
    filter_upwards [hb] with a ha
    exact ((T a).le_opNorm ξ).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have hi := (memLp_two_iff_integrable_sq_norm (hm ξ)).mp hmem
  have hle : (fun a => ‖T a ξ‖^2) ≤ᵐ[μ] (fun _ => (d*‖ξ‖)^2) := by
    apply ae_le_of_forall_setIntegral_le hi (integrable_const _) 
    intro s hs hμs
    let f := indicatorConstLp 2 hs hμs.ne ξ
    have hnorm : ‖operator μ T hm hb f‖≤d*‖f‖ :=
      ((operator μ T hm hb).le_opNorm f).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg f))
    calc
      (∫ a in s,‖T a ξ‖^2 ∂μ)=‖operator μ T hm hb f‖^2 :=
        (operator_indicator_norm_sq μ T hm hb s hs hμs.ne ξ).symm
      _≤(d*‖f‖)^2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg f))).mpr hnorm
      _=d^2*(∫ a in s,‖ξ‖^2 ∂μ) := by rw [mul_pow,indicator_norm_sq μ s hs hμs.ne ξ]
      _=(∫ a in s,(d*‖ξ‖)^2 ∂μ) := by simp only [mul_pow,integral_const_mul]
  filter_upwards [hle] with a ha
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg ξ))).mp ha
theorem operator_norm_le_iff_ae [TopologicalSpace.SeparableSpace H]
    (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b d : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (hd : 0≤d) :
    ‖operator μ T hm hb‖≤d ↔ ∀ᵐ a ∂μ,‖T a‖≤d := by
  constructor
  · intro hn
    have htest (n : ℕ) := fixed_vector_ae_bound μ T hm hb hd hn (TopologicalSpace.denseSeq H n)
    filter_upwards [ae_all_iff.mpr htest] with a ha
    apply ContinuousLinearMap.opNorm_le_bound _ hd
    intro ξ
    exact (TopologicalSpace.denseRange_denseSeq H).induction_on ξ
      (isClosed_le (T a).continuous.norm (continuous_const.mul continuous_norm)) (ha)
  · exact operator_norm_le μ T hm hb hd
end Kadison.Decomposable
end
end
end
end OAI
-- ScalarIndicator
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
lemma indicator_measurable (s : Set Ω) (hs : MeasurableSet s) (ξ : H) :
    AEStronglyMeasurable (fun a => (s.indicator (fun _ => (1:H →L[ℂ] H)) a) ξ) μ := by
  classical
  convert (aestronglyMeasurable_const (b:=ξ)).indicator hs using 1
  ext a
  by_cases ha : a∈s <;> simp [ha]
lemma indicator_bound (s : Set Ω) :
    ∀ᵐ a ∂μ,‖s.indicator (fun _ => (1:H →L[ℂ] H)) a‖≤1 := by
  classical
  apply Eventually.of_forall
  intro a
  by_cases ha : a∈s
  · simp only [Set.indicator_of_mem ha]
    exact ContinuousLinearMap.norm_id_le
  · simp [ha]
def indicatorOperator (s : Set Ω) (hs : MeasurableSet s) : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  operator μ (s.indicator (fun _ => (1:H →L[ℂ] H)))
    (indicator_measurable μ s hs) (indicator_bound μ s)
lemma indicatorOperator_ae (s : Set Ω) (hs : MeasurableSet s) (f : Lp H 2 μ) :
    indicatorOperator μ s hs f =ᵐ[μ] s.indicator f := by
  classical
  filter_upwards [operator_ae μ _ (indicator_measurable μ s hs) (indicator_bound μ s) f] with a ha
  change indicatorOperator μ s hs f a=_ at ha ⊢
  rw [ha]
  by_cases hx : a∈s <;> simp [hx]
lemma indicatorOperator_norm_sq (s : Set Ω) (hs : MeasurableSet s) (f : Lp H 2 μ) :
    ‖indicatorOperator μ s hs f‖^2=∫ a in s,‖f a‖^2 ∂μ := by
  classical
  rw [l2_norm_sq,←integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorOperator_ae μ s hs f] with a ha
  rw [ha]
  by_cases hx : a∈s <;> simp [hx]
variable [IsFiniteMeasure μ]
lemma indicatorOperator_const (s : Set Ω) (hs : MeasurableSet s) (ξ : H) :
    indicatorOperator μ s hs (Lp.const 2 μ ξ)=indicatorConstLp 2 hs (measure_ne_top μ s) ξ := by
  classical
  apply Lp.ext
  filter_upwards [indicatorOperator_ae μ s hs (Lp.const 2 μ ξ),Lp.coeFn_const (p:=2) (μ:=μ) (c:=ξ),
    indicatorConstLp_coeFn (p:=2) (hs:=hs) (hμs:=measure_ne_top μ s) (c:=ξ)] with a ha hc hi
  rw [ha,hi]
  by_cases hx : a∈s
  · simp only [Set.indicator_of_mem hx]
    exact hc
  · simp [hx]
theorem local_constant_ae_bound (Y : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (hcomm : ∀ (s : Set Ω) (hs : MeasurableSet s),Commute Y (indicatorOperator μ s hs))
    (ξ : H) : ∀ᵐ a ∂μ,‖Y (Lp.const 2 μ ξ) a‖≤‖Y‖*‖ξ‖ := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (Y (Lp.const 2 μ ξ)))).mp
    (Lp.memLp (Y (Lp.const 2 μ ξ)))
  have hh : (fun a => ‖Y (Lp.const 2 μ ξ) a‖^2) ≤ᵐ[μ] (fun _ => (‖Y‖*‖ξ‖)^2) := by
    apply ae_le_of_forall_setIntegral_le hi (integrable_const _)
    intro s hs hμs
    have he : indicatorOperator μ s hs (Y (Lp.const 2 μ ξ))=
        Y (indicatorConstLp 2 hs (measure_ne_top μ s) ξ) := by
      rw [←indicatorOperator_const μ s hs ξ]
      exact congrArg (fun A : Lp H 2 μ →L[ℂ] Lp H 2 μ => A (Lp.const 2 μ ξ)) (hcomm s hs).eq.symm
    calc
      (∫ a in s,‖Y (Lp.const 2 μ ξ) a‖^2 ∂μ)=
          ‖indicatorOperator μ s hs (Y (Lp.const 2 μ ξ))‖^2 :=
        (indicatorOperator_norm_sq μ s hs _).symm
      _=‖Y (indicatorConstLp 2 hs (measure_ne_top μ s) ξ)‖^2 := by rw [he]
      _≤(‖Y‖*‖indicatorConstLp 2 hs (measure_ne_top μ s) ξ‖)^2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg Y) (norm_nonneg _))).mpr (Y.le_opNorm _)
      _=‖Y‖^2*(∫ a in s,‖ξ‖^2 ∂μ) := by rw [mul_pow,indicator_norm_sq μ s hs (measure_ne_top μ s) ξ]
      _=(∫ a in s,(‖Y‖*‖ξ‖)^2 ∂μ) := by simp only [mul_pow,integral_const_mul]
  filter_upwards [hh] with a ha
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg Y) (norm_nonneg ξ))).mp ha
end Kadison.Decomposable
end
end
end
end OAI
-- AbelianSpectralIndicators
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexOrder
namespace Kadison.CentralSpectral
open CyclicSpectral Decomposable
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private lemma conjugate_eq_of_intertwines {Domain Codomain : Type*}
    [NormedAddCommGroup Domain] [InnerProductSpace ℂ Domain] [CompleteSpace Domain]
    [NormedAddCommGroup Codomain] [InnerProductSpace ℂ Codomain] [CompleteSpace Codomain]
    (equiv : Domain ≃ₗᵢ[ℂ] Codomain)
    (first : Domain →L[ℂ] Domain) (second : Codomain →L[ℂ] Codomain)
    (intertwines : ∀ vector,equiv (first vector)=second (equiv vector)) :
    equiv.conjStarAlgEquiv first=second := by
  apply ContinuousLinearMap.ext
  intro vector
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,intertwines,equiv.apply_symm_apply]
variable (M : VonNeumannAlgebra H)
variable (τ : (CentralCorner.center M) →ₚ[ℂ] ℂ)
variable (μ : Measure (Spectrum M))
variable (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] τ.GNS)
lemma scalar_indicator_commutes (f : C(Spectrum M,ℂ)) (s : Set (Spectrum M)) (hs : MeasurableSet s) :
    Commute (scalarMultiplier μ f) (indicatorOperator (H:=ℂ) μ s hs) := by
  classical
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [scalarMultiplier_ae μ f (indicatorOperator μ s hs v),
    indicatorOperator_ae μ s hs v,indicatorOperator_ae μ s hs (scalarMultiplier μ f v),
    scalarMultiplier_ae μ f v] with x h₁ h₂ h₃ h₄
  change scalarMultiplier μ f (indicatorOperator μ s hs v) x=
    indicatorOperator μ s hs (scalarMultiplier μ f v) x
  rw [h₁,h₃]
  by_cases hx : x∈s
  · simp only [Set.indicator_of_mem hx]
    rw [h₂,Set.indicator_of_mem hx,h₄]
  · simp [hx,h₂]
lemma scalar_conjugate
    (hU : ∀ (a : CentralCorner.center M) (v : Lp ℂ 2 μ),
      U (scalarMultiplier μ (gelfandStarTransform _ a) v)=τ.gnsStarAlgHom a (U v))
    (a : CentralCorner.center M) :
    U.conjStarAlgEquiv (scalarMultiplier μ (gelfandStarTransform _ a))=τ.gnsStarAlgHom a := by
  exact conjugate_eq_of_intertwines (Domain:=Lp ℂ 2 μ) (Codomain:=τ.GNS) U
    (scalarMultiplier μ (gelfandStarTransform _ a)) (τ.gnsStarAlgHom a) (hU a)
theorem indicator_in_scalar_spectral_range
    (hn : NormalGNS.BoundedWOTContinuous (CentralCorner.center M) τ)
    (hU : ∀ (a : CentralCorner.center M) (v : Lp ℂ 2 μ),
      U (scalarMultiplier μ (gelfandStarTransform _ a) v)=τ.gnsStarAlgHom a (U v))
    (s : Set (Spectrum M)) (hs : MeasurableSet s) :
    ∃ a : CentralCorner.center M,
      scalarMultiplier μ (gelfandStarTransform _ a)=indicatorOperator μ s hs := by
  exact range_of_maximal_conjugate U
    (fun a : CentralCorner.center M => scalarMultiplier μ (gelfandStarTransform _ a))
    τ.gnsStarAlgHom
    (NormalGNS.commutant_range_eq_of_commutative (CentralCorner.center M) τ
      (fun _ _ => mul_comm _ _) hn)
    (scalar_conjugate M τ μ U hU) (indicatorOperator μ s hs)
    (fun a => scalar_indicator_commutes M μ (gelfandStarTransform _ a) s hs)
end Kadison.CentralSpectral
end
end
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
-- FullCentralSupportLinks
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder Topology
namespace Kadison.FactorCorner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem exists_nonzero_corner_of_full_support (M : VonNeumannAlgebra H)
    {e f : H →L[ℂ] H} (hsupport : (supportSpace M e).starProjection=1) (hff : f≠0) :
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
  rw [hsupport] at hm
  exact hz x hm
theorem exists_linking_partialIsometry_of_full_support (M : VonNeumannAlgebra H)
    {e f : H →L[ℂ] H} (he : e∈M) (hfM : f∈M)
    (hpe : IsStarProjection e) (hpf : IsStarProjection f)
    (hsupport : (supportSpace M e).starProjection=1) (hnf : f≠0) :
    ∃ v∈M, v≠0 ∧ v*star v*v=v ∧ star v*v≤e ∧ v*star v≤f := by
  obtain ⟨a,ha,hna⟩ := exists_nonzero_corner_of_full_support M hsupport hnf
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
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (e f : H →L[ℂ] H)
theorem maximal_family_spans_of_full_support
    (hsupport : (FactorCorner.supportSpace M e).starProjection=1)
    (heM : e∈M) (hfM : f∈M) (he : IsStarProjection e) (hf : IsStarProjection f)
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
    FactorCorner.exists_linking_partialIsometry_of_full_support M heM (M.sub_mem hfM hqM) he hr hsupport hrne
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
-- FaithfulNormalRepresentationLinks
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder Topology
namespace Kadison.NormalRepresentation
open HilbertBiprod PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private lemma faithful_diagonal_support {G A : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [CStarAlgebra A]
    (first : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (second : A →⋆ₐ[ℂ] (G →L[ℂ] G))
    (bicommutant : Set.centralizer (Set.centralizer (Set.range (diagHom first second))) =
      Set.range (diagHom first second)) (faithful : Function.Injective second) :
    (FactorCorner.supportSpace (BicommutantRange.ofStarHom (diagHom first second)
      bicommutant).commutant (right (H:=H) (G:=G))).starProjection=1 := by
  let algebra := BicommutantRange.ofStarHom (diagHom first second) bicommutant
  let projection := (FactorCorner.supportSpace algebra.commutant
    (right (H:=H) (G:=G))).starProjection
  have membership : projection ∈ algebra := by
    have membership := FactorCorner.projection_commutant algebra.commutant
      (right (H:=H) (G:=G))
    rw [VonNeumannAlgebra.coe_commutant] at membership
    rwa [algebra.centralizer_centralizer] at membership
  obtain ⟨element,image_eq⟩ := membership
  have fixes_right : projection * right=right := by
    apply ContinuousLinearMap.ext
    intro vector
    apply Submodule.starProjection_eq_self_iff.mpr
    exact FactorCorner.generator_mem algebra.commutant
      (right (H:=H) (G:=G)) algebra.commutant.one_mem vector
  rw [←image_eq] at fixes_right
  have second_eq : second element=1 := by
    apply ContinuousLinearMap.ext
    intro vector
    have evaluation := congrArg (fun operator : Space H G →L[ℂ] Space H G =>
      (operator (inr vector)).ofLp.2) fixes_right
    exact evaluation
  have element_eq : element=1 := faithful (by simpa using second_eq)
  change projection=1
  rw [←image_eq,element_eq,map_one]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
lemma right_full_central_support (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) :
    (FactorCorner.supportSpace (diagonalAlgebra M τ hnormal).commutant
      (right (H:=H) (G:=τ.GNS))).starProjection=1 := by
  exact faithful_diagonal_support (A:=M) (H:=H) (G:=τ.GNS)
    M.toStarSubalgebra.subtype τ.gnsStarAlgHom
    (NormalOperatorHom.diagonal_gns_range M τ hnormal) (NormalGNS.gns_injective M τ hfaith)
theorem exists_orthogonal_links_of_faithful
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) :
    ∃ S : Set (Link (diagonalAlgebra M τ hnormal).commutant
      (right (H:=H) (G:=τ.GNS)) left),
      OrthogonalLinks _ _ _ S ∧ (familySpace _ _ _ S).starProjection=left := by
  obtain ⟨S,hS⟩ := exists_maximal_orthogonalLinks (diagonalAlgebra M τ hnormal).commutant
    (right (H:=H) (G:=τ.GNS)) left
  refine ⟨S,hS.1,?_⟩
  exact maximal_family_spans_of_full_support _ _ _
    (right_full_central_support M τ hnormal hfaith)
    (right_mem_commutant M τ hnormal) (left_mem_commutant M τ hnormal)
    right_projection left_projection S hS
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
-- CountableOrthogonal
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace
namespace Kadison
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H]
lemma countable_of_orthonormal_vectors (v : ι → H) (hn : ∀ i,‖v i‖=1)
    (ho : Pairwise (fun i j => inner ℂ (v i) (v j)=0)) : Countable ι := by
  have hd : Pairwise (fun i j => Disjoint (Metric.ball (v i) (1/3:ℝ)) (Metric.ball (v j) (1/3:ℝ))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hsq := norm_sub_sq (𝕜:=ℂ) (v i) (v j)
    rw [hn,hn,ho hij] at hsq
    have hdist : dist (v i) (v j)<2/3 := by
      have hx' : dist (v i) x<1/3 := by simpa only [Metric.mem_ball,dist_comm] using hx
      have hy' : dist x (v j)<1/3 := hy
      linarith [dist_triangle (v i) x (v j)]
    rw [dist_eq_norm] at hdist
    norm_num at hsq
    nlinarith [norm_nonneg (v i-v j)]
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨v i,Metric.mem_ball_self (by norm_num)⟩)
variable [CompleteSpace H]
namespace PartialIsometryOrder
variable (M : VonNeumannAlgebra H) (e f : H →L[ℂ] H)
variable (S : Set (Link M e f)) (hS : OrthogonalLinks M e f S)
include hS
lemma nonzero_links_countable : Countable {v : S // v.val.val≠0} := by
  classical
  let I := {v : S // v.val.val≠0}
  have he (v : I) : ∃ x : H,v.val.val.val x≠0 := by
    by_contra h
    apply v.property
    ext x
    exact not_not.mp (fun hx => h ⟨x,hx⟩)
  choose x hx using he
  let w (v : I) : H := (‖v.val.val.val (x v)‖:ℂ)⁻¹ • v.val.val.val (x v)
  apply countable_of_orthonormal_vectors w
  · intro v
    simp only [w,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hx v))
  · intro v u hvu
    have hne : v.val.val≠u.val.val := fun h => hvu (Subtype.ext (Subtype.ext h))
    have ho := hS v.val.property u.val.property hne
    have hi : inner ℂ (v.val.val.val (x v)) (u.val.val.val (x u))=0 := by
      rw [←ContinuousLinearMap.adjoint_inner_right]
      have hz := congrArg (fun T : H →L[ℂ] H => T (x u)) ho
      change v.val.val.val.adjoint (u.val.val.val (x u))=0 at hz
      rw [hz,inner_zero_right]
    simp only [w,inner_smul_left,inner_smul_right,hi,mul_zero]
lemma links_countable : Countable S := by
  classical
  let : Countable {v : S // v.val.val≠0} := nonzero_links_countable M e f S hS
  let : Subsingleton {v : S // ¬v.val.val≠0} := ⟨by
    intro a b
    apply Subtype.ext
    apply Subtype.ext
    apply Link.ext
    exact (not_not.mp a.property).trans (not_not.mp b.property).symm⟩
  exact (Equiv.sumCompl (fun v : S => v.val.val≠0)).symm.injective.countable
end PartialIsometryOrder
end Kadison
end
end
end
end OAI
-- InfiniteLinkColumn
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace ENNReal NNReal
open Filter
namespace Kadison.BiprodLinkColumn
open HilbertBiprod PartialIsometryOrder HilbertFiniteMaps
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable (N : VonNeumannAlgebra (Space H G))
variable (S : Set (Intertwiner N)) (hS : OrthogonalLinks N right left S)
variable (hspan : (familySpace N right left S).starProjection=left)
lemma finite_sum_norm_sq (s : Finset S) (x : H) :
    ∑ v∈s,‖component N v.val x‖^2=(inner ℂ x (compression N S s x)).re := by
  have he := congrArg (fun T : H →L[ℂ] H => inner ℂ x (T x)) (column_square N S s)
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right] at he
  rw [←he]
  change _ = RCLike.re (inner ℂ (finiteColumn N S s x) (finiteColumn N S s x))
  rw [←norm_sq_eq_re_inner (𝕜:=ℂ)]
  rw [PiLp.norm_sq_eq_of_L2]
  exact (Finset.sum_attach s (fun v => ‖component N v.val x‖^2)).symm
include hS hspan
lemma column_hasSum (x : H) :
    HasSum (fun v : S => ‖component N v.val x‖^2) (‖x‖^2) := by
  have hc : Continuous (fun y : H => (inner ℂ x y).re) :=
    Complex.continuous_re.comp (continuous_const.inner continuous_id)
  have ht := (hc.tendsto x).comp (compression_tendsto N S hS hspan x)
  have hn : (inner ℂ x x).re=‖x‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) x).symm
  change Tendsto (fun s : Finset S => ∑ v∈s,‖component N v.val x‖^2) atTop (𝓝 (‖x‖^2))
  convert ht using 1
  · ext s
    exact finite_sum_norm_sq N S s x
  · rw [hn]
lemma column_memℓp (x : H) : Memℓp (fun v : S => component N v.val x) 2 := by
  apply (memℓp_gen_iff (by norm_num : (0:ℝ)<(2:ℝ≥0∞).toReal)).mpr
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using (column_hasSum N S hS hspan x).summable
def infiniteColumn : H →ₗᵢ[ℂ] lp (fun _ : S => G) 2 where
  toFun x := ⟨fun v => component N v.val x,column_memℓp N S hS hspan x⟩
  map_add' x y := by ext v; exact map_add _ _ _
  map_smul' c x := by ext v; exact map_smul _ _ _
  norm_map' x := by
    let v : lp (fun _ : S => G) 2 := ⟨fun v => component N v.val x,column_memℓp N S hS hspan x⟩
    have hn : ‖v‖^2=‖x‖^2 := by
      have he := lp.norm_rpow_eq_tsum (by norm_num : (0:ℝ)<(2:ℝ≥0∞).toReal) v
      simp only [ENNReal.toReal_ofNat,Real.rpow_two] at he
      exact he.trans (column_hasSum N S hS hspan x).tsum_eq
    exact (sq_eq_sq₀ (norm_nonneg v) (norm_nonneg x)).mp hn
@[simp] lemma infiniteColumn_apply (x : H) (v : S) :
    infiniteColumn N S hS hspan x v=component N v.val x := rfl
end Kadison.BiprodLinkColumn
end
end
end
end OAI
-- CountableGNSColumn
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace ComplexOrder
universe u
namespace Kadison.NormalRepresentation
open HilbertBiprod PartialIsometryOrder BiprodLinkColumn
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private lemma embedding_of_links {G : Type u} {A : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [TopologicalSpace.SeparableSpace H] [TopologicalSpace.SeparableSpace G]
    (algebra : VonNeumannAlgebra (Space H G))
    (first : A → (H →L[ℂ] H)) (second : A → (G →L[ℂ] G))
    (links : ∃ family : Set (Intertwiner algebra),
      OrthogonalLinks algebra right left family ∧
        (familySpace algebra right left family).starProjection=left)
    (intertwines : ∀ (link : Intertwiner algebra) (element : A),
      (component algebra link).comp (first element)=
        (second element).comp (component algebra link)) :
    ∃ ι : Type u, Countable ι ∧ ∃ embedding : H →ₗᵢ[ℂ] lp (fun _ : ι => G) 2,
      ∀ (element : A) (vector : H) (index : ι),
        embedding (first element vector) index=second element (embedding vector index) := by
  obtain ⟨family,orthogonal,spans⟩ := links
  let embedding := infiniteColumn algebra family orthogonal spans
  refine ⟨family,links_countable algebra right left family orthogonal,embedding,?_⟩
  intro element vector index
  exact congrArg (fun operator : H →L[ℂ] G => operator vector)
    (intertwines index.val element)
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
theorem exists_countable_gns_embedding [TopologicalSpace.SeparableSpace H]
    (hnormal : NormalGNS.BoundedWOTContinuous M τ)
    (hfaith : ∀ a : M,τ (star a*a)=0 → a=0) :
    ∃ ι : Type u, Countable ι ∧ ∃ V : H →ₗᵢ[ℂ] lp (fun _ : ι => τ.GNS) 2,
      ∀ (a : M) (x : H) (i : ι),V (a.val x) i=τ.gnsStarAlgHom a (V x i) := by
  let : TopologicalSpace.SeparableSpace τ.GNS := NormalGNS.separable_gns M τ hnormal
  exact embedding_of_links (H:=H) (G:=τ.GNS) (A:=M)
    (diagonalAlgebra M τ hnormal).commutant (fun element => element.val) τ.gnsStarAlgHom
    (exists_orthogonal_links_of_faithful (H:=H) M τ hnormal hfaith)
    (link_intertwines M τ hnormal)
end Kadison.NormalRepresentation
end
end
end
end OAI
-- FaithfulVectorGNS
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder Topology ENNReal
namespace Kadison.FaithfulNormalFunctional
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (x : ℕ → H)
def weighted (n : ℕ) : H := (Real.sqrt (weight x n) : ℂ) • x n
omit [CompleteSpace H] in
lemma weighted_norm_sq (n : ℕ) : ‖weighted x n‖^2=weight x n*‖x n‖^2 := by
  rw [weighted,norm_smul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (weight_pos x n).le]
omit [CompleteSpace H] in
lemma weighted_mem : Memℓp (weighted x) 2 := by
  apply (memℓp_gen_iff (by norm_num : 0<(2:ℝ≥0∞).toReal)).mpr
  have hs : Summable (fun n => ‖weighted x n‖^2) :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => by
      rw [weighted_norm_sq]; exact weight_norm_bound x n)
      (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1))
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hs
def vector : InfiniteAmplification.Space ℕ H := ⟨weighted x,weighted_mem x⟩
lemma vector_inner (T : H →L[ℂ] H) :
    inner ℂ (vector x) ((InfiniteAmplification.diagonal (H:=H) (ι:=ℕ)) T (vector x))=functional x T := by
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  change inner ℂ ((Real.sqrt (weight x n):ℂ) • x n)
    (T ((Real.sqrt (weight x n):ℂ) • x n))=term x n T
  rw [map_smul,inner_smul_left,inner_smul_right]
  simp only [Complex.conj_ofReal,term]
  rw [←mul_assoc,←Complex.ofReal_mul,←pow_two,Real.sq_sqrt (weight_pos x n).le]
variable (M : VonNeumannAlgebra H)
def gnsEmbedding : (restricted x M).GNS →ₗᵢ[ℂ] InfiniteAmplification.Space ℕ H :=
  VectorGNS.embedding (restricted x M)
    ((InfiniteAmplification.diagonal (H:=H) (ι:=ℕ)).comp M.subtype) (vector x) (fun a => (vector_inner x a.val).symm)
lemma gnsEmbedding_intertwines (a : M) (v : (restricted x M).GNS) (n : ℕ) :
    gnsEmbedding x M ((restricted x M).gnsStarAlgHom a v) n=a.val (gnsEmbedding x M v n) := by
  exact congrArg (fun T : (restricted x M).GNS →L[ℂ] InfiniteAmplification.Space ℕ H => T v n)
    (VectorGNS.intertwines (restricted x M)
      ((InfiniteAmplification.diagonal (H:=H) (ι:=ℕ)).comp M.subtype) (vector x)
      (fun a => (vector_inner x a.val).symm) a)
end Kadison.FaithfulNormalFunctional
end
end
end
end OAI
-- FiniteCancellation
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def IsFiniteAlgebra (M : VonNeumannAlgebra H) : Prop :=
  ∀ v∈M,star v*v=1 → v*star v=1
lemma IsFiniteAlgebra.coisometry {M : VonNeumannAlgebra H} (hM : IsFiniteAlgebra M)
    {v : H →L[ℂ] H} (hv : v∈M) (h : v*star v=1) : star v*v=1 := by
  simpa only [star_star] using hM (star v) (M.star_mem' hv) (by simpa only [star_star] using h)
lemma finite_corner_cancel {M : VonNeumannAlgebra H} (hM : IsFiniteAlgebra M)
    {e : H →L[ℂ] H} (heM : e∈M) (he : IsStarProjection e)
    (v : Link M e e) (hve : v.initial=e) : v.final=e := by
  let r := 1-e
  have hr : IsStarProjection r := he.one_sub
  have hvr : v.val*r=0 := by
    change v.val*(1-e)=0
    rw [mul_sub,mul_one,v.mul_source he,sub_self]
  have hrv : r*v.val=0 := by
    change (1-e)*v.val=0
    rw [sub_mul,one_mul,v.target_mul he,sub_self]
  have hsvr : star v.val*r=0 := by
    simpa only [star_mul,hr.isSelfAdjoint.star_eq,star_zero] using congrArg star hrv
  have hrsv : r*star v.val=0 := by
    simpa only [star_mul,hr.isSelfAdjoint.star_eq,star_zero] using congrArg star hvr
  have hi : star (v.val+r)*(v.val+r)=1 := by
    rw [star_add,hr.isSelfAdjoint.star_eq,add_mul,mul_add,mul_add,hsvr,hrv,
      hr.isIdempotentElem.eq,add_zero,zero_add]
    change v.initial+(1-e)=1
    rw [hve]; abel
  have hf := hM (v.val+r) (M.add_mem v.mem (M.sub_mem M.one_mem heM)) hi
  rw [star_add,hr.isSelfAdjoint.star_eq,add_mul,mul_add,mul_add,hvr,hrsv,
    hr.isIdempotentElem.eq,add_zero,zero_add] at hf
  change v.final+(1-e)=1 at hf
  have := congrArg (fun x : H →L[ℂ] H => x-(1-e)) hf
  have hc : (1 : H →L[ℂ] H)-(1-e)=e := by abel
  simpa only [add_sub_cancel_right,hc] using this
namespace Link
variable {M : VonNeumannAlgebra H} {e f : H →L[ℂ] H}
lemma extend_initial (v : Link M e f) (he : IsStarProjection e) (hf : IsStarProjection f)
    (w : Link M (e-v.initial) (f-v.final)) : (v.extend he hf w).initial=v.initial+w.initial := by
  obtain ⟨hvw,_⟩ := v.residual_cross he hf w
  have hwv : star w.val*v.val=0 := by simpa only [star_mul,star_star,star_zero] using congrArg star hvw
  change star (v.val+w.val)*(v.val+w.val)=v.initial+w.initial
  simp only [star_add,add_mul,mul_add,hvw,hwv,add_zero,zero_add,initial]
lemma extend_final (v : Link M e f) (he : IsStarProjection e) (hf : IsStarProjection f)
    (w : Link M (e-v.initial) (f-v.final)) : (v.extend he hf w).final=v.final+w.final := by
  obtain ⟨_,hvw⟩ := v.residual_cross he hf w
  have hwv : w.val*star v.val=0 := by simpa only [star_mul,star_star,star_zero] using congrArg star hvw
  change (v.val+w.val)*star (v.val+w.val)=v.final+w.final
  simp only [star_add,add_mul,mul_add,hvw,hwv,add_zero,zero_add,final]
end Link
theorem finite_unitary_extension (M : VonNeumannAlgebra H)
    (hfac : FactorCorner.IsFactor M) (hfin : IsFiniteAlgebra M)
    {p q : H →L[ℂ] H} (hpM : p∈M) (hqM : q∈M)
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (v : Link M p q) (hvi : v.initial=p) (hvf : v.final=q) :
    ∃ u∈M,star u*u=1 ∧ u*star u=1 ∧ u*p=v.val := by
  let b : Link M 1 1 := ⟨v.val,v.mem,v.triple,v.source_le.trans hp.le_one,v.target_le.trans hq.le_one⟩
  have hbi : b.initial=p := hvi
  have hbf : b.final=q := hvf
  have hiM : 1-b.initial∈M := by rw [hbi]; exact M.sub_mem M.one_mem hpM
  have hfM : 1-b.final∈M := by rw [hbf]; exact M.sub_mem M.one_mem hqM
  obtain ⟨w,hw⟩ := factor_comparison M hfac hiM hfM
    (b.residual_source_projection (IsStarProjection.one _))
    (b.residual_target_projection (IsStarProjection.one _))
  let z := b.extend (IsStarProjection.one _) (IsStarProjection.one _) w
  have hz : z.initial=1 ∧ z.final=1 := by
    rcases hw with hw|hw
    · have he : z.initial=1 := by
        rw [show z.initial=b.initial+w.initial from b.extend_initial _ _ w,hw]; abel
      exact ⟨he,hfin z.val z.mem he⟩
    · have he : z.final=1 := by
        rw [show z.final=b.final+w.final from b.extend_final _ _ w,hw]; abel
      exact ⟨hfin.coisometry z.mem he,he⟩
  refine ⟨z.val,z.mem,hz.1,hz.2,?_⟩
  simpa only [hbi] using (b.le_extend (IsStarProjection.one _) (IsStarProjection.one _) w).2
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- ProjectionEquivalence
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def SubEquivalent (M : VonNeumannAlgebra H) (e f : H →L[ℂ] H) : Prop :=
  ∃ v : Link M e f, v.initial=e
def Equivalent (M : VonNeumannAlgebra H) (e f : H →L[ℂ] H) : Prop :=
  ∃ v : Link M e f, v.initial=e ∧ v.final=f
namespace Link
variable {M : VonNeumannAlgebra H} {e f g : H →L[ℂ] H}
def adjoint (v : Link M e f) : Link M f e :=
  ⟨star v.val,M.star_mem' v.mem,by
    simpa only [star_mul,star_star,←mul_assoc] using congrArg star v.triple,
    by simpa only [star_star] using v.target_le,
    by simpa only [star_star] using v.source_le⟩
@[simp] lemma adjoint_initial (v : Link M e f) : v.adjoint.initial=v.final := by
  simp only [initial,final,adjoint,star_star]
@[simp] lemma adjoint_final (v : Link M e f) : v.adjoint.final=v.initial := by
  simp only [initial,final,adjoint,star_star]
def compFull (w : Link M f g) (v : Link M e f)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (hvi : v.initial=e) (hwi : w.initial=f) : Link M e g := by
  have hi : star (w.val*v.val)*(w.val*v.val)=e := by
    rw [star_mul,mul_assoc,←mul_assoc (star w.val),←Link.initial,hwi,v.target_mul hf,←Link.initial,hvi]
  have ht : (w.val*v.val)*star (w.val*v.val)*(w.val*v.val)=w.val*v.val := by
    rw [mul_assoc,hi,mul_assoc,v.mul_source he]
  have hfin : IsStarProjection ((w.val*v.val)*star (w.val*v.val)) := by
    refine ⟨?_,IsSelfAdjoint.mul_star_self _⟩
    change ((w.val*v.val)*star (w.val*v.val))*((w.val*v.val)*star (w.val*v.val))=_
    rw [←mul_assoc,ht]
  have hle : (w.val*v.val)*star (w.val*v.val)≤w.final := by
    apply (hfin.le_iff_mul_eq_right w.final_projection).mpr
    change (w.val*star w.val)*((w.val*v.val)*star (w.val*v.val))=_
    rw [←mul_assoc,←mul_assoc,w.triple]
  exact ⟨w.val*v.val,M.mul_mem w.mem v.mem,ht,hi.le,hle.trans w.target_le⟩
@[simp] lemma compFull_initial (w : Link M f g) (v : Link M e f)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (hvi : v.initial=e) (hwi : w.initial=f) :
    (w.compFull v he hf hvi hwi).initial=e := by
  change star (w.val*v.val)*(w.val*v.val)=e
  rw [star_mul,mul_assoc,←mul_assoc (star w.val),←Link.initial,hwi,v.target_mul hf,←Link.initial,hvi]
lemma compFull_final (w : Link M f g) (v : Link M e f)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (hvi : v.initial=e) (hwi : w.initial=f) (hvf : v.final=f) :
    (w.compFull v he hf hvi hwi).final=w.final := by
  change (w.val*v.val)*star (w.val*v.val)=w.val*star w.val
  rw [star_mul,mul_assoc,←mul_assoc v.val,←Link.final,hvf,←mul_assoc,w.mul_source hf]
end Link
lemma subEquivalent_of_le {M : VonNeumannAlgebra H} {e f : H →L[ℂ] H}
    (heM : e∈M) (he : IsStarProjection e) (hef : e≤f) : SubEquivalent M e f := by
  have hi : star e*e=e := by rw [he.isSelfAdjoint.star_eq,he.isIdempotentElem.eq]
  refine ⟨⟨e,heM,?_,by rw [hi],?_⟩,hi⟩
  · rw [he.isSelfAdjoint.star_eq,he.isIdempotentElem.eq,he.isIdempotentElem.eq]
  · rwa [he.isSelfAdjoint.star_eq,he.isIdempotentElem.eq]
lemma equivalent_refl {M : VonNeumannAlgebra H} {e : H →L[ℂ] H}
    (heM : e∈M) (he : IsStarProjection e) : Equivalent M e e := by
  have hi : star e*e=e := by rw [he.isSelfAdjoint.star_eq,he.isIdempotentElem.eq]
  exact ⟨⟨e,heM,by rw [he.isSelfAdjoint.star_eq,he.isIdempotentElem.eq,he.isIdempotentElem.eq],
    hi.le,by simp only [he.isSelfAdjoint.star_eq,he.isIdempotentElem.eq,le_refl]⟩,
    hi,by simp only [Link.final,he.isSelfAdjoint.star_eq,he.isIdempotentElem.eq]⟩
lemma Equivalent.symm {M : VonNeumannAlgebra H} {e f : H →L[ℂ] H}
    (h : Equivalent M e f) : Equivalent M f e := by
  obtain ⟨v,hi,hf⟩ := h
  exact ⟨v.adjoint,by simpa using hf,by simpa using hi⟩
lemma Equivalent.subEquivalent {M : VonNeumannAlgebra H} {e f : H →L[ℂ] H}
    (h : Equivalent M e f) : SubEquivalent M e f := by
  obtain ⟨v,hi,_⟩ := h
  exact ⟨v,hi⟩
lemma SubEquivalent.trans {M : VonNeumannAlgebra H} {e f g : H →L[ℂ] H}
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (h : SubEquivalent M e f) (k : SubEquivalent M f g) : SubEquivalent M e g := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw⟩ := k
  exact ⟨w.compFull v he hf hv hw,w.compFull_initial v he hf hv hw⟩
lemma Equivalent.trans {M : VonNeumannAlgebra H} {e f g : H →L[ℂ] H}
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (h : Equivalent M e f) (k : Equivalent M f g) : Equivalent M e g := by
  obtain ⟨v,hvi,hvf⟩ := h
  obtain ⟨w,hwi,hwf⟩ := k
  exact ⟨w.compFull v he hf hvi hwi,w.compFull_initial v he hf hvi hwi,
    (w.compFull_final v he hf hvi hwi hvf).trans hwf⟩
lemma factor_subEquivalent_total (M : VonNeumannAlgebra H)
    (hfac : FactorCorner.IsFactor M) {e f : H →L[ℂ] H}
    (heM : e∈M) (hfM : f∈M) (he : IsStarProjection e) (hf : IsStarProjection f) :
    SubEquivalent M e f ∨ SubEquivalent M f e := by
  obtain ⟨v,hv⟩ := factor_comparison M hfac heM hfM he hf
  rcases hv with hv|hv
  · exact Or.inl ⟨v,hv⟩
  · exact Or.inr ⟨v.adjoint,by simpa using hv⟩
lemma finite_subEquivalent_antisymm_of_le {M : VonNeumannAlgebra H}
    (hfin : IsFiniteAlgebra M) {e f : H →L[ℂ] H}
    (hfM : f∈M) (hf : IsStarProjection f) (hef : e≤f)
    (hfe : SubEquivalent M f e) : e=f := by
  obtain ⟨v,hvi⟩ := hfe
  let w : Link M f f := ⟨v.val,v.mem,v.triple,v.source_le,v.target_le.trans hef⟩
  have hwf : w.final=f := finite_corner_cancel hfin hfM hf w hvi
  apply le_antisymm hef
  exact hwf ▸ v.target_le
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- ProjectionStrong
namespace OAI
noncomputable section
section
noncomputable section
open Filter ContinuousLinearMapWOT
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.ProjectionChains
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma projection_norm_sq {P : H →L[ℂ] H} (hP : IsStarProjection P) (x : H) :
    ‖P x‖^2=(inner ℂ (P x) x).re := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP.isSelfAdjoint
  have he : inner ℂ (P (P x)) x=inner ℂ (P x) (P x) := hs (P x) x
  rw [←he]
  have hp := congrArg (fun T : H →L[ℂ] H => T x) hP.isIdempotentElem.eq
  change P (P x)=P x at hp
  rw [hp]
  rfl
lemma projection_norm_mono {P Q : H →L[ℂ] H} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hPQ : P≤Q) (x : H) : ‖P x‖≤‖Q x‖ := by
  have h := (hP.le_iff_mul_eq_left hQ).mp hPQ
  have hx : P (Q x)=P x := congrArg (fun T : H →L[ℂ] H => T x) h
  rw [←hx]
  exact (P.le_opNorm (Q x)).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hP.norm_le P) (norm_nonneg (Q x)))
theorem exists_strong_sup (M : VonNeumannAlgebra H)
    (P : ℕ → H →L[ℂ] H) (hp : ∀ n,IsStarProjection (P n))
    (hmem : ∀ n,P n∈M) (hmono : Monotone P) :
    ∃ W : H →L[ℂ] H,W∈M ∧ IsStarProjection W ∧ (∀ n,P n≤W) ∧
      (∀ x,Tendsto (fun n => P n x) atTop (𝓝 (W x))) ∧
      ∀ Q : H →L[ℂ] H,IsStarProjection Q → (∀ n,P n≤Q) → W≤Q := by
  let ω : Ultrafilter ℕ := Ultrafilter.of atTop
  have hω : (ω : Filter ℕ)≤atTop := Ultrafilter.of_le atTop
  obtain ⟨W,hW,hPW,hlim,hle⟩ := monotone_ultralimit ω hω P hp hmono
  have hs (x y : H) : Tendsto (fun n => inner ℂ (P n x) y) (ω : Filter ℕ)
      (𝓝 (inner ℂ (W x) y)) := by
    have hh := tendsto_iff_forall_inner_apply_tendsto.mp hlim x y
    simpa only [RCLike.star_def,inner_conj_symm,ofCLM_apply] using hh.star
  refine ⟨W,WeakOperatorLimit.mem_vonNeumann hs M (Filter.Eventually.of_forall hmem),hW,hPW,?_,hle⟩
  intro x
  have hdiff (n : ℕ) : IsStarProjection (W-P n) :=
    (hp n).sub_of_mul_eq_left hW ((hp n).le_iff_mul_eq_left hW |>.mp (hPW n))
  have hnorm : Tendsto (fun n => ‖(W-P n) x‖^2) (ω : Filter ℕ) (𝓝 0) := by
    simp_rw [projection_norm_sq (hdiff _)]
    simp only [_root_.sub_apply,inner_sub_left,Complex.sub_re]
    simpa only [sub_self,Function.comp_apply] using (tendsto_const_nhds (x := (inner ℂ (W x) x).re)).sub (Complex.continuous_re.tendsto _ |>.comp (hs x x))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := (hnorm.eventually_lt_const (sq_pos_of_pos hε)).exists
  refine ⟨N,?_⟩
  intro n hn
  have hle' : W-P n≤W-P N := sub_le_sub_left (hmono hn) W
  have hnm := projection_norm_mono (hdiff n) (hdiff N) hle' x
  have hlt : ‖(W-P N) x‖<ε := by nlinarith [norm_nonneg ((W-P N) x)]
  rw [dist_eq_norm,←norm_neg,neg_sub]
  exact hnm.trans_lt hlt
end Kadison.ProjectionChains
end
end
end
end OAI
-- ProjectionShift
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology
open Filter
namespace Kadison.ProjectionShift
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (w p : H →L[ℂ] H)
def partialSum : ℕ → H →L[ℂ] H
  | 0 => 0
  | n+1 => p+w*partialSum n*star w
variable {w p} {e : H →L[ℂ] H}
lemma conjugate_projection (he : IsStarProjection e) (hw : star w*w=e)
    {q : H →L[ℂ] H} (hq : IsStarProjection q) (hqe : q≤e) :
    IsStarProjection (w*q*star w) := by
  have heq : e*q=q := (hq.le_iff_mul_eq_right he).mp hqe
  constructor
  · calc
      _=w*q*(star w*w)*q*star w := by noncomm_ring
      _=w*q*star w := by rw [hw,mul_assoc (w*q) e q,heq,mul_assoc w q q,hq.isIdempotentElem.eq]
  · simp only [star_mul,star_star,hq.isSelfAdjoint.star_eq,IsSelfAdjoint,mul_assoc]
lemma partial_projection_le (he : IsStarProjection e) (hp : IsStarProjection p)
    (hw : star w*w=e) (hwe : w*e=w) (hpw : p*w=0)
    (hbound : p+w*star w≤e) (n : ℕ) :
    IsStarProjection (partialSum w p n) ∧ partialSum w p n≤e := by
  induction n with
  | zero => exact ⟨IsStarProjection.zero _,he.nonneg⟩
  | succ n ih =>
    refine ⟨hp.add (conjugate_projection he hw ih.1 ih.2) ?_,?_⟩
    · rw [←mul_assoc,←mul_assoc,hpw,zero_mul,zero_mul]
    · exact (add_le_add le_rfl (star_right_conjugate_le_conjugate ih.2 w)).trans
        (by simpa only [hwe] using hbound)
lemma partial_mono (hp : IsStarProjection p) : Monotone (partialSum w p) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => simpa only [partialSum,mul_zero,zero_mul,add_zero] using hp.nonneg
  | succ n ih => exact add_le_add le_rfl (star_right_conjugate_le_conjugate ih w)
lemma partial_mem (M : VonNeumannAlgebra H) (hw : w∈M) (hp : p∈M) (n : ℕ) :
    partialSum w p n∈M := by
  induction n with
  | zero => exact M.zero_mem
  | succ n ih => exact M.add_mem hp (M.mul_mem (M.mul_mem hw ih) (M.star_mem' hw))
theorem exists_fixed_projection (M : VonNeumannAlgebra H)
    (he : IsStarProjection e) (hp : IsStarProjection p)
    (hw : star w*w=e) (hwe : w*e=w) (hpw : p*w=0)
    (hbound : p+w*star w≤e) (hwM : w∈M) (hpM : p∈M) :
    ∃ q : H →L[ℂ] H,q∈M ∧ IsStarProjection q ∧ q≤e ∧ q=p+w*q*star w := by
  obtain ⟨q,hqM,hq,hle,hlim,hleast⟩ := ProjectionChains.exists_strong_sup M (partialSum w p)
    (fun n => (partial_projection_le he hp hw hwe hpw hbound n).1)
    (partial_mem M hwM hpM) (partial_mono hp)
  refine ⟨q,hqM,hq,hleast e he (fun n => (partial_projection_le he hp hw hwe hpw hbound n).2),?_⟩
  ext x
  have hs := (hlim x).comp (tendsto_add_atTop_nat 1)
  have hr := (tendsto_const_nhds (x:=p x) (f:=atTop (α:=ℕ))).add (w.continuous.tendsto (q (star w x)) |>.comp (hlim (star w x)))
  have hh : Tendsto (fun n => partialSum w p (n+1) x) atTop (𝓝 ((p+w*q*star w) x)) := by
    simpa only [Function.comp_def,partialSum,add_apply,mul_apply_eq_comp] using hr
  exact tendsto_nhds_unique hs hh
end Kadison.ProjectionShift
end
end
end
end OAI
-- ProjectionSchroederBernstein
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem subEquivalent_antisymm (M : VonNeumannAlgebra H)
    {e f : H →L[ℂ] H} (heM : e∈M) (he : IsStarProjection e) (hf : IsStarProjection f)
    (hef : SubEquivalent M e f) (hfe : SubEquivalent M f e) : Equivalent M e f := by
  obtain ⟨u,hu⟩ := hef
  obtain ⟨v,hv⟩ := hfe
  let a := u.val
  let b := v.val
  let w := b*a
  let p := e-v.final
  have hai : star a*a=e := hu
  have hbi : star b*b=f := hv
  have hea : a*e=a := u.mul_source he
  have hfa : f*a=a := u.target_mul hf
  have heb : e*b=b := v.target_mul he
  have hbf : b*f=b := v.mul_source hf
  have hve : v.final*e=v.final := (v.final_projection.le_iff_mul_eq_left he).mp v.target_le
  have hp : IsStarProjection p := v.final_projection.sub_of_mul_eq_left he hve
  have hw : star w*w=e := by
    calc
      _=star a*(star b*b)*a := by simp only [w,star_mul]; noncomm_ring
      _=e := by rw [hbi,mul_assoc,hfa,hai]
  have hwe : w*e=w := by dsimp [w]; rw [mul_assoc,hea]
  have hew : e*w=w := by dsimp [w]; rw [←mul_assoc,heb]
  have hpw : p*w=0 := by
    change (e-v.final)*(b*a)=0
    rw [←mul_assoc,sub_mul,heb]
    have hvb : v.final*b=b := v.final_mul
    rw [hvb,sub_self,zero_mul]
  have hbound : p+w*star w≤e := by
    have hh : w*star w≤v.final := by
      calc
        _=b*u.final*star b := by simp only [w,Link.final,star_mul]; noncomm_ring
        _≤b*f*star b := star_right_conjugate_le_conjugate u.target_le b
        _=v.final := by rw [hbf]; rfl
    exact (add_le_add le_rfl hh).trans_eq (sub_add_cancel e v.final)
  obtain ⟨q,hqM,hq,hqe,hfix⟩ := ProjectionShift.exists_fixed_projection M he hp hw hwe hpw hbound
    (M.mul_mem v.mem u.mem) (M.sub_mem heM (M.mul_mem v.mem (M.star_mem' v.mem)))
  have heq : e*q=q := (hq.le_iff_mul_eq_right he).mp hqe
  have hqe' : q*e=q := (hq.le_iff_mul_eq_left he).mp hqe
  have hpq : p≤q := by
    rw [hfix]
    exact le_add_of_nonneg_right (star_right_conjugate_nonneg hq.nonneg w)
  have hpq' : p*q=p := (hp.le_iff_mul_eq_left hq).mp hpq
  have hqp : q*p=p := (hp.le_iff_mul_eq_right hq).mp hpq
  have hqw : q*w=w*q := by
    calc
      _=(p+w*q*star w)*w := by rw [←hfix]
      _=w*q*(star w*w) := by rw [add_mul,hpw,zero_add]; noncomm_ring
      _=w*q := by rw [hw,mul_assoc,hqe']
  have hcross : (e-q)*w*q=0 := by
    calc
      _=w*q-(w*q)*q := by rw [sub_mul,sub_mul,hew,hqw]
      _=0 := by rw [mul_assoc w q q,hq.isIdempotentElem.eq,sub_self]
  have hcross' : q*star w*(e-q)=0 := by
    simpa only [star_mul,star_sub,he.isSelfAdjoint.star_eq,hq.isSelfAdjoint.star_eq,star_zero,mul_assoc]
      using congrArg star hcross
  have hrem : (e-q)*(b*star b)=e-q := by
    have hb : b*star b=e-p := by dsimp [p,Link.final,b]; noncomm_ring
    rw [hb]
    have hpe : p*e=p := (hp.le_iff_mul_eq_left he).mp (hpq.trans hqe)
    have hep : e*p=p := (hp.le_iff_mul_eq_right he).mp (hpq.trans hqe)
    calc
      _=e*e-e*p-q*e+q*p := by noncomm_ring
      _=e-q := by rw [he.isIdempotentElem.eq,hep,hqe',hqp]; abel
  let r := a*q+star b*(e-q)
  have hri : star r*r=e := by
    have hs : star r=q*star a+(e-q)*b := by
      dsimp [r]
      simp only [star_add,star_mul,star_sub,star_star,hq.isSelfAdjoint.star_eq,he.isSelfAdjoint.star_eq]
    calc
      _=(q*(star a*a)*q)+(q*star w*(e-q))+((e-q)*w*q)+((e-q)*(b*star b)*(e-q)) := by
        rw [hs]; dsimp [r,w]; simp only [star_mul]; noncomm_ring
      _=q+(e-q)*(e-q) := by
        rw [hai,mul_assoc q e q,heq,hq.isIdempotentElem.eq,hcross',hcross,hrem,add_zero,add_zero]
      _=e := by
        have hremP := hq.sub_of_mul_eq_left he hqe'
        rw [hremP.isIdempotentElem.eq]; abel
  have hconj : star b*q*b=a*q*star a := by
    calc
      _=star b*(p+w*q*star w)*b := by rw [←hfix]
      _=star b*e*b-(star b*b)*(star b*b)+(star b*b)*a*q*star a*(star b*b) := by
        dsimp [p,w,Link.final,b]; simp only [star_mul]; noncomm_ring
      _=a*q*star a := by
        have hsa : star a*f=star a := by
          simpa only [star_mul,hf.isSelfAdjoint.star_eq] using congrArg star hfa
        rw [mul_assoc (star b) e b,heb,hbi,hf.isIdempotentElem.eq,sub_self,zero_add,hfa]
        rw [mul_assoc (a*q) (star a) f,hsa]
  have hrf : r*star r=f := by
    have hqq : q*(e-q)=0 := by rw [mul_sub,hqe',hq.isIdempotentElem.eq,sub_self]
    have hqq' : (e-q)*q=0 := by rw [sub_mul,heq,hq.isIdempotentElem.eq,sub_self]
    calc
      _=a*(q*q)*star a+a*(q*(e-q))*b+star b*((e-q)*q)*star a+star b*((e-q)*(e-q))*b := by
        dsimp [r]; simp only [star_add,star_mul,star_sub,star_star,hq.isSelfAdjoint.star_eq,he.isSelfAdjoint.star_eq]
        noncomm_ring
      _=a*q*star a+star b*(e-q)*b := by
        rw [hq.isIdempotentElem.eq,hqq,hqq',mul_zero,zero_mul,mul_zero,zero_mul,add_zero,add_zero,
          (hq.sub_of_mul_eq_left he hqe').isIdempotentElem.eq]
      _=f := by
        rw [mul_sub,sub_mul,hconj,mul_assoc (star b) e b,heb,hbi]; abel
  have hre : r*e=r := by
    dsimp [r]
    have hrq : (e-q)*e=e-q := by rw [sub_mul,he.isIdempotentElem.eq,hqe']
    rw [add_mul,mul_assoc a q e,hqe',mul_assoc (star b) (e-q) e,hrq]
  exact ⟨⟨r,M.add_mem (M.mul_mem u.mem hqM) (M.mul_mem (M.star_mem' v.mem) (M.sub_mem heM hqM)),
    by rw [mul_assoc,hri,hre],hri.le,hrf.le⟩,hri,hrf⟩
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- HilbertModuleSchroederBernstein
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.HilbertModuleSB
open HilbertBiprod PartialIsometryOrder
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable {A : Type*} [CStarAlgebra A]
variable (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ψ : A →⋆ₐ[ℂ] (G →L[ℂ] G))
def intertwinerAlgebra : VonNeumannAlgebra (Space H G) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ ((diagHom φ ψ).range : Set _)
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (Set.centralizer
      (((diagHom φ ψ).range : Set (Space H G →L[ℂ] Space H G)) ∪ star ((diagHom φ ψ).range : Set (Space H G →L[ℂ] Space H G))))) = _
    exact Set.centralizer_centralizer_centralizer _
lemma mem_intertwinerAlgebra (T : Space H G →L[ℂ] Space H G) :
    T∈intertwinerAlgebra φ ψ ↔ ∀ a,block (φ a) (ψ a)*T=T*block (φ a) (ψ a) := by
  change T∈StarSubalgebra.centralizer ℂ ((diagHom φ ψ).range : Set _) ↔ _
  rw [←SetLike.mem_coe,StarSubalgebra.coe_centralizer,StarMemClass.star_coe_eq,Set.union_self]
  constructor
  · intro h a; exact h _ ⟨a,rfl⟩
  · rintro h _ ⟨a,rfl⟩; exact h a
lemma left_mem : left (H:=H) (G:=G) ∈ intertwinerAlgebra φ ψ :=
  (mem_intertwinerAlgebra φ ψ _).mpr (fun scalar => left_commutes (φ scalar) (ψ scalar))
lemma right_mem : right (H:=H) (G:=G) ∈ intertwinerAlgebra φ ψ :=
  (mem_intertwinerAlgebra φ ψ _).mpr (fun scalar => right_commutes (φ scalar) (ψ scalar))
def offDiagonal (V : H →ₗᵢ[ℂ] G) : Space H G →L[ℂ] Space H G :=
  inrL.comp (V.toContinuousLinearMap.comp inlL.adjoint)
lemma offDiagonal_apply (V : H →ₗᵢ[ℂ] G) (x : Space H G) :
    offDiagonal V x=WithLp.toLp 2 (0,V x.ofLp.1) := by
  simp only [offDiagonal,ContinuousLinearMap.comp_apply,adjoint_inlL,inrL_apply]
  rfl
lemma offDiagonal_initial (V : H →ₗᵢ[ℂ] G) :
    star (offDiagonal V)*offDiagonal V=left := by
  change (offDiagonal V).adjoint.comp (offDiagonal V)=left
  simp only [offDiagonal,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]
  have hr : (inrL (H:=H) (G:=G)).adjoint.comp inrL=1 :=
    (inr (H:=H) (G:=G)).adjoint_comp_self
  have hv := V.adjoint_comp_self
  simp only [ContinuousLinearMap.comp_assoc] at *
  rw [←ContinuousLinearMap.comp_assoc (inrL (H:=H) (G:=G)).adjoint (inrL (H:=H) (G:=G)),hr]
  simp only [ContinuousLinearMap.one_def,ContinuousLinearMap.id_comp]
  rw [←ContinuousLinearMap.comp_assoc V.toContinuousLinearMap.adjoint V.toContinuousLinearMap (inlL (H:=H) (G:=G)).adjoint,hv]
  simp only [ContinuousLinearMap.one_def,ContinuousLinearMap.id_comp,inl_adjoint]
lemma offDiagonal_right (V : H →ₗᵢ[ℂ] G) : right*offDiagonal V=offDiagonal V := by
  ext x
  simp only [mul_apply_eq_comp,offDiagonal_apply,block_apply]
  rfl
lemma offDiagonal_left (V : H →ₗᵢ[ℂ] G) : offDiagonal V*left=offDiagonal V := by
  ext x
  simp only [mul_apply_eq_comp,offDiagonal_apply,block_apply]
  rfl
lemma offDiagonal_mem (V : H →ₗᵢ[ℂ] G)
    (hV : ∀ a x,V (φ a x)=ψ a (V x)) : offDiagonal V∈intertwinerAlgebra φ ψ := by
  apply (mem_intertwinerAlgebra φ ψ _).mpr
  intro a
  ext x
  simp only [mul_apply_eq_comp,offDiagonal_apply,block_apply,map_zero]
  rw [hV]
lemma subEquivalent_of_embedding (V : H →ₗᵢ[ℂ] G)
    (hV : ∀ a x,V (φ a x)=ψ a (V x)) :
    SubEquivalent (intertwinerAlgebra φ ψ) left right := by
  let v := offDiagonal V
  have hi : star v*v=left := offDiagonal_initial V
  have ht : v*star v*v=v := by rw [mul_assoc,hi]; exact offDiagonal_left V
  have hp : IsStarProjection (v*star v) := ⟨by change (v*star v)*(v*star v)=v*star v; rw [←mul_assoc,ht],by simp⟩
  have hle : v*star v≤right := (hp.le_iff_mul_eq_right right_projection).mpr (by
    rw [←mul_assoc,offDiagonal_right])
  exact ⟨⟨v,offDiagonal_mem φ ψ V hV,ht,hi.le,hle⟩,hi⟩
def offDiagonalReverse (V : G →ₗᵢ[ℂ] H) : Space H G →L[ℂ] Space H G :=
  inlL.comp (V.toContinuousLinearMap.comp inrL.adjoint)
lemma offDiagonalReverse_apply (V : G →ₗᵢ[ℂ] H) (x : Space H G) :
    offDiagonalReverse V x=WithLp.toLp 2 (V x.ofLp.2,0) := by
  simp only [offDiagonalReverse,ContinuousLinearMap.comp_apply,adjoint_inrL,inlL_apply]
  rfl
lemma offDiagonalReverse_initial (V : G →ₗᵢ[ℂ] H) :
    star (offDiagonalReverse V)*offDiagonalReverse V=right := by
  change (offDiagonalReverse V).adjoint.comp (offDiagonalReverse V)=right
  simp only [offDiagonalReverse,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]
  have hr : (inlL (H:=H) (G:=G)).adjoint.comp inlL=1 :=
    (inl (H:=H) (G:=G)).adjoint_comp_self
  have hv := V.adjoint_comp_self
  simp only [ContinuousLinearMap.comp_assoc] at *
  rw [←ContinuousLinearMap.comp_assoc (inlL (H:=H) (G:=G)).adjoint (inlL (H:=H) (G:=G)),hr]
  simp only [ContinuousLinearMap.one_def,ContinuousLinearMap.id_comp]
  rw [←ContinuousLinearMap.comp_assoc V.toContinuousLinearMap.adjoint V.toContinuousLinearMap (inrL (H:=H) (G:=G)).adjoint,hv]
  simp only [ContinuousLinearMap.one_def,ContinuousLinearMap.id_comp,inr_adjoint]
lemma offDiagonalReverse_left (V : G →ₗᵢ[ℂ] H) : left*offDiagonalReverse V=offDiagonalReverse V := by
  ext x
  simp only [mul_apply_eq_comp,offDiagonalReverse_apply,block_apply]
  rfl
lemma offDiagonalReverse_right (V : G →ₗᵢ[ℂ] H) : offDiagonalReverse V*right=offDiagonalReverse V := by
  ext x
  simp only [mul_apply_eq_comp,offDiagonalReverse_apply,block_apply]
  rfl
lemma offDiagonalReverse_mem (V : G →ₗᵢ[ℂ] H)
    (hV : ∀ a x,V (ψ a x)=φ a (V x)) : offDiagonalReverse V∈intertwinerAlgebra φ ψ := by
  apply (mem_intertwinerAlgebra φ ψ _).mpr
  intro a
  ext x
  simp only [mul_apply_eq_comp,offDiagonalReverse_apply,block_apply,map_zero]
  rw [hV]
lemma subEquivalent_of_reverse_embedding (V : G →ₗᵢ[ℂ] H)
    (hV : ∀ a x,V (ψ a x)=φ a (V x)) :
    SubEquivalent (intertwinerAlgebra φ ψ) right left := by
  let v := offDiagonalReverse V
  have hi : star v*v=right := offDiagonalReverse_initial V
  have ht : v*star v*v=v := by rw [mul_assoc,hi]; exact offDiagonalReverse_right V
  have hp : IsStarProjection (v*star v) := ⟨by change (v*star v)*(v*star v)=v*star v; rw [←mul_assoc,ht],by simp⟩
  have hle : v*star v≤left := (hp.le_iff_mul_eq_right left_projection).mpr (by
    rw [←mul_assoc,offDiagonalReverse_left])
  exact ⟨⟨v,offDiagonalReverse_mem φ ψ V hV,ht,hi.le,hle⟩,hi⟩
lemma link_component_isometry (N : VonNeumannAlgebra (Space H G))
    (v : Link N left right) (hi : v.initial=left) :
    Isometry (BiprodLinkColumn.component N v.adjoint) := by
  apply (ContinuousLinearMap.isometry_iff_adjoint_comp_self _).mpr
  rw [BiprodLinkColumn.component_square,Link.adjoint_final,hi]
  have hl : (left (H:=H) (G:=G)).comp inlL=inlL := by ext x; rfl
  rw [hl]
  exact (inl (H:=H) (G:=G)).adjoint_comp_self
lemma link_component_coisometry (N : VonNeumannAlgebra (Space H G))
    (v : Link N left right) (hf : v.final=right) :
    (BiprodLinkColumn.component N v.adjoint).comp
      (BiprodLinkColumn.component N v.adjoint).adjoint=1 := by
  have hl : v.val.comp (left (H:=H) (G:=G))=v.val := v.mul_source left_projection
  have hf' : v.val.comp v.val.adjoint=right := hf
  have hr : (right (H:=H) (G:=G)).comp inrL=inrL := by ext x; rfl
  have hs : v.adjoint.val.adjoint=v.val := by
    change (star v.val).adjoint=v.val
    simp only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_adjoint]
  rw [BiprodLinkColumn.component_adjoint,BiprodLinkColumn.component,hs]
  change (inrL.adjoint.comp (v.val.comp inlL)).comp
    (inlL.adjoint.comp (v.val.adjoint.comp inrL)) = 1
  calc
    _=inrL.adjoint.comp ((v.val.comp left).comp (v.val.adjoint.comp inrL)) := by
      simp only [←inl_adjoint,ContinuousLinearMap.comp_assoc]
    _=inrL.adjoint.comp ((v.val.comp v.val.adjoint).comp inrL) := by
      rw [hl,ContinuousLinearMap.comp_assoc]
    _=1 := by rw [hf',hr]; exact (inr (H:=H) (G:=G)).adjoint_comp_self
theorem exists_unitary_of_embeddings
    (V : H →ₗᵢ[ℂ] G) (W : G →ₗᵢ[ℂ] H)
    (hV : ∀ a x,V (φ a x)=ψ a (V x))
    (hW : ∀ a x,W (ψ a x)=φ a (W x)) :
    ∃ U : H ≃ₗᵢ[ℂ] G, ∀ a x,U (φ a x)=ψ a (U x) := by
  let N := intertwinerAlgebra φ ψ
  obtain ⟨v,hi,hf⟩ := subEquivalent_antisymm N (left_mem φ ψ) left_projection right_projection
    (subEquivalent_of_embedding φ ψ V hV) (subEquivalent_of_reverse_embedding φ ψ W hW)
  let T := BiprodLinkColumn.component N v.adjoint
  let F : H →ₗᵢ[ℂ] G := ⟨T.toLinearMap,
    (AddMonoidHomClass.isometry_iff_norm T).mp (link_component_isometry N v hi)⟩
  have hsur : Function.Surjective F := by
    intro y
    refine ⟨T.adjoint y,?_⟩
    exact congrArg (fun R : G →L[ℂ] G => R y) (link_component_coisometry N v hf)
  refine ⟨LinearIsometryEquiv.ofSurjective F hsur,?_⟩
  intro a x
  have hc : block (φ a) (ψ a)*star v.adjoint.val=star v.adjoint.val*block (φ a) (ψ a) := by
    simpa only [Link.adjoint,star_star] using (mem_intertwinerAlgebra φ ψ v.val).mp v.mem a
  exact congrArg (fun R : H →L[ℂ] G => R x)
    (BiprodLinkColumn.component_intertwines N φ ψ v.adjoint a hc)
end Kadison.HilbertModuleSB
end
end
end
end OAI
-- InfiniteReindex
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace ENNReal
namespace Kadison.InfiniteAmplification
variable {ι κ : Type*}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma norm_sq (x : Space ι H) : ‖x‖^2=∑' i,‖x i‖^2 := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) x
omit [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma extend_sq (e : ι ↪ κ) (x : ι → H) (k : κ) :
    ‖Function.extend e x 0 k‖^2=Function.extend e (fun i => ‖x i‖^2) 0 k := by
  classical
  by_cases hk : k∈Set.range e
  · obtain ⟨i,rfl⟩ := hk
    simp only [e.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hk,Function.extend_apply' _ _ _ hk]
    simp
omit [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma reindex_mem (e : ι ↪ κ) (x : Space ι H) : Memℓp (Function.extend e x 0) 2 := by
  apply (memℓp_gen_iff (by norm_num : 0<(2:ℝ≥0∞).toReal)).mpr
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,extend_sq]
  apply (summable_extend_zero e.injective).mpr
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using (lp.memℓp x).summable
    (by norm_num : 0<(2:ℝ≥0∞).toReal)
def reindex (e : ι ↪ κ) : Space ι H →ₗᵢ[ℂ] Space κ H where
  toFun x := ⟨Function.extend e x 0,reindex_mem e x⟩
  map_add' x y := by
    classical
    ext k
    by_cases hk : k∈Set.range e
    · obtain ⟨i,rfl⟩ := hk
      simp only [e.injective.extend_apply,lp.coeFn_add,Pi.add_apply]
    · simp only [lp.coeFn_add,Pi.add_apply,Function.extend_apply' _ _ _ hk,Pi.zero_apply,add_zero]
  map_smul' c x := by
    classical
    ext k
    by_cases hk : k∈Set.range e
    · obtain ⟨i,rfl⟩ := hk
      simp only [e.injective.extend_apply,lp.coeFn_smul,Pi.smul_apply,RingHom.id_apply]
    · simp only [lp.coeFn_smul,Pi.smul_apply,Function.extend_apply' _ _ _ hk,Pi.zero_apply,smul_zero]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq,norm_sq]
    change (∑' k,‖Function.extend e x 0 k‖^2)=∑' i,‖x i‖^2
    simp only [extend_sq]
    exact tsum_extend_zero e.injective (fun i => ‖x i‖^2)
omit [CompleteSpace H] in
@[simp] lemma reindex_apply (e : ι ↪ κ) (x : Space ι H) (i : ι) : reindex e x (e i)=x i :=
  e.injective.extend_apply _ _ _
omit [CompleteSpace H] in
lemma reindex_intertwines (e : ι ↪ κ) (T : H →L[ℂ] H) (x : Space ι H) :
    reindex e (map T x)=map T (reindex e x) := by
  classical
  ext k
  by_cases hk : k∈Set.range e
  · obtain ⟨i,rfl⟩ := hk
    simp only [reindex_apply,map_apply]
  · change Function.extend e (map T x) 0 k=T (Function.extend e x 0 k)
    rw [Function.extend_apply' _ _ _ hk,Function.extend_apply' _ _ _ hk]
    exact (map_zero T).symm
omit [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma flatten_mem (x : Space ι (Space κ H)) : Memℓp (fun p : ι×κ => x p.1 p.2) 2 := by
  apply (memℓp_gen_iff (by norm_num : 0<(2:ℝ≥0∞).toReal)).mpr
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  apply (summable_prod_of_nonneg (fun p => sq_nonneg ‖x p.1 p.2‖)).mpr
  constructor
  · intro i
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using (lp.memℓp (x i)).summable
      (by norm_num : 0<(2:ℝ≥0∞).toReal)
  · simp only [←norm_sq]
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using (lp.memℓp x).summable
      (by norm_num : 0<(2:ℝ≥0∞).toReal)
def flatten : Space ι (Space κ H) →ₗᵢ[ℂ] Space (ι×κ) H where
  toFun x := ⟨fun p => x p.1 p.2,flatten_mem x⟩
  map_add' x y := by ext p; rfl
  map_smul' c x := by ext p; rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq,norm_sq]
    have hs : Summable (fun p : ι×κ => ‖x p.1 p.2‖^2) := by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using (flatten_mem x).summable
        (by norm_num : 0<(2:ℝ≥0∞).toReal)
    change (∑' p : ι×κ,‖x p.1 p.2‖^2)=∑' i,‖x i‖^2
    rw [hs.tsum_prod]
    exact tsum_congr (fun i => (norm_sq (x i)).symm)
omit [CompleteSpace H] in
@[simp] lemma flatten_apply (x : Space ι (Space κ H)) (p : ι×κ) : flatten x p=x p.1 p.2 := rfl
end Kadison.InfiniteAmplification
end
end
end
end OAI
-- StableGNSModule
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace ComplexOrder
namespace Kadison.InfiniteAmplification
variable {ι H G : Type*} [Countable ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
def stableEmbedding (V : H →ₗᵢ[ℂ] Space ι G) : Space ℕ H →ₗᵢ[ℂ] Space ℕ G :=
  letI := Encodable.ofCountable (ℕ×ι)
  (reindex (Encodable.encode' (ℕ×ι))).comp (flatten.comp (mapIsometry V))
omit [CompleteSpace H] [CompleteSpace G] in
lemma stableEmbedding_intertwines (V : H →ₗᵢ[ℂ] Space ι G)
    (S : H →L[ℂ] H) (T : G →L[ℂ] G) (hV : ∀ x i,V (S x) i=T (V x i))
    (x : Space ℕ H) :
    stableEmbedding V (map S x)=map T (stableEmbedding V x) := by
  let := Encodable.ofCountable (ℕ×ι)
  change reindex (Encodable.encode' (ℕ×ι)) (flatten (mapIsometry V (map S x)))=
    map T (reindex (Encodable.encode' (ℕ×ι)) (flatten (mapIsometry V x)))
  rw [←reindex_intertwines]
  congr 1
  ext p
  exact hV (x p.1) p.2
private lemma stable_unitary_of_embeddings {A : Type*} [CStarAlgebra A]
    (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ψ : A →⋆ₐ[ℂ] (G →L[ℂ] G))
    (V : H →ₗᵢ[ℂ] Space ι G) (W : G →ₗᵢ[ℂ] Space ℕ H)
    (hV : ∀ a x i, V (φ a x) i=ψ a (V x i))
    (hW : ∀ a x i, W (ψ a x) i=φ a (W x i)) :
    ∃ U : Space ℕ H ≃ₗᵢ[ℂ] Space ℕ G,
      ∀ a x, U (map (φ a) x)=map (ψ a) (U x) := by
  exact HilbertModuleSB.exists_unitary_of_embeddings
    ((diagonal (ι:=ℕ) (H:=H)).comp φ) ((diagonal (ι:=ℕ) (H:=G)).comp ψ)
    (stableEmbedding V) (stableEmbedding W)
    (fun a x => stableEmbedding_intertwines V (φ a) (ψ a) (hV a) x)
    (fun a x => stableEmbedding_intertwines W (ψ a) (φ a) (hW a) x)
end InfiniteAmplification
namespace NormalRepresentation
open InfiniteAmplification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H)
private lemma stable_gns_model_of_embedding [TopologicalSpace.SeparableSpace H]
    (τ : M →ₚ[ℂ] ℂ) (hn : NormalGNS.BoundedWOTContinuous M τ)
    (hf : ∀ a, τ (star a*a)=0 → a=0)
    (W : τ.GNS →ₗᵢ[ℂ] Space ℕ H)
    (hW : ∀ (a : M) x i, W (τ.gnsStarAlgHom a x) i=a.val (W x i)) :
    ∃ U : Space ℕ H ≃ₗᵢ[ℂ] Space ℕ τ.GNS,
      ∀ (a : M) x, U (map a.val x)=map (τ.gnsStarAlgHom a) (U x) := by
  have embeddings := exists_countable_gns_embedding (H:=H) M τ hn hf
  obtain ⟨ι,hι,V,hV⟩ := embeddings
  let : Countable ι := hι
  exact stable_unitary_of_embeddings (H:=H) (G:=τ.GNS) (ι:=ι) (A:=M)
    M.subtype τ.gnsStarAlgHom V W hV hW
theorem exists_stable_gns_model [TopologicalSpace.SeparableSpace H] :
    ∃ τ : M →ₚ[ℂ] ℂ, NormalGNS.BoundedWOTContinuous M τ ∧
      (∀ a,τ (star a*a)=0 → a=0) ∧
      ∃ U : Space ℕ H ≃ₗᵢ[ℂ] Space ℕ τ.GNS,
        ∀ (a : M) x,U (map (a : H →L[ℂ] H) x)=map (τ.gnsStarAlgHom a) (U x) := by
  let x : ℕ → H := TopologicalSpace.denseSeq H
  have hx : DenseRange x := TopologicalSpace.denseRange_denseSeq H
  let τ := FaithfulNormalFunctional.restricted x M
  have hn := FaithfulNormalFunctional.restricted_normal x M
  have hf := FaithfulNormalFunctional.restricted_faithful x M hx
  refine ⟨τ,hn,hf,?_⟩
  exact stable_gns_model_of_embedding M τ hn hf
    (FaithfulNormalFunctional.gnsEmbedding x M)
    (FaithfulNormalFunctional.gnsEmbedding_intertwines x M)
end NormalRepresentation
end Kadison
end
end
end
end OAI
-- InfiniteUnitary
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace
namespace Kadison.InfiniteAmplification
variable {ι H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
def mapEquiv (U : H ≃ₗᵢ[ℂ] G) : Space ι H ≃ₗᵢ[ℂ] Space ι G :=
  LinearIsometryEquiv.ofSurjective (mapIsometry U.toLinearIsometry) (fun x =>
    ⟨mapIsometry U.symm.toLinearIsometry x,by ext i; exact U.apply_symm_apply (x i)⟩)
omit [CompleteSpace H] [CompleteSpace G] in
@[simp] lemma mapEquiv_apply (U : H ≃ₗᵢ[ℂ] G) (x : Space ι H) (i : ι) :
    mapEquiv U x i=U (x i) := rfl
omit [CompleteSpace H] [CompleteSpace G] in
lemma mapEquiv_intertwines (U : H ≃ₗᵢ[ℂ] G) (S : H →L[ℂ] H) (T : G →L[ℂ] G)
    (hU : ∀ x,U (S x)=T (U x)) (x : Space ι H) : mapEquiv U (map S x)=map T (mapEquiv U x) := by
  ext i
  exact hU (x i)
end Kadison.InfiniteAmplification
end
end
end
end OAI
-- L2InfiniteSum
namespace OAI
noncomputable section
section
noncomputable section
local instance l2InfiniteSumDecidableEq {α : Sort*} : DecidableEq α := Classical.decEq α
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal
namespace Kadison.Decomposable
variable {Ω H ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Countable ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open InfiniteAmplification
def singleL (i : ι) : Lp H 2 μ →L[ℂ] Lp (Space ι H) 2 μ :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ι => H) 2 i).compLpL 2 μ
def evalL (i : ι) : Lp (Space ι H) 2 μ →L[ℂ] Lp H 2 μ :=
  (lp.evalCLM ℂ (fun _ : ι => H) 2 i).compLpL 2 μ
omit [Countable ι] [CompleteSpace H] in
lemma inner_singleL (i : ι) (f : Lp H 2 μ) (g : Lp (Space ι H) 2 μ) :
    inner ℂ (singleL μ i f) g=inner ℂ f (evalL μ i g) := by
  classical
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousLinearMap.coeFn_compLp
    (lp.singleContinuousLinearMap ℂ (fun _ : ι => H) 2 i) f,
    ContinuousLinearMap.coeFn_compLp (lp.evalCLM ℂ (fun _ : ι => H) 2 i) g] with a ha hb
  change inner ℂ ((lp.singleContinuousLinearMap ℂ (fun _ : ι => H) 2 i).compLp f a) (g a)=
    inner ℂ (f a) ((lp.evalCLM ℂ (fun _ : ι => H) 2 i).compLp g a)
  rw [ha,hb]
  exact lp.inner_single_left (𝕜:=ℂ) i (f a) (g a)
omit [Countable ι] [CompleteSpace H] in
lemma evalL_singleL (i j : ι) (f : Lp H 2 μ) :
    evalL μ i (singleL μ j f)=if i=j then f else 0 := by
  classical
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLp
    (lp.evalCLM ℂ (fun _ : ι => H) 2 i) (singleL μ j f),
    ContinuousLinearMap.coeFn_compLp (lp.singleContinuousLinearMap ℂ (fun _ : ι => H) 2 j) f,
    Lp.coeFn_zero H 2 μ] with a ha hb hz
  change ((lp.evalCLM ℂ (fun _ : ι => H) 2 i).compLp (singleL μ j f)) a=_
  rw [ha]
  change singleL μ j f a i=_
  change ((lp.singleContinuousLinearMap ℂ (fun _ : ι => H) 2 j).compLp f) a i=_
  rw [hb]
  change lp.single (E:=fun _ : ι => H) 2 j (f a) i=_
  by_cases hij : i=j
  · subst j
    simp [lp.single_apply]
  · rw [if_neg hij,hz]
    simp [lp.single_apply,hij]
def singleLI (i : ι) : Lp H 2 μ →ₗᵢ[ℂ] Lp (Space ι H) 2 μ :=
  (singleL μ i).toLinearMap.isometryOfInner (fun f g => by
    change inner ℂ (singleL μ i f) (singleL μ i g)=inner ℂ f g
    rw [inner_singleL,evalL_singleL,if_pos rfl])
omit [Countable ι] [CompleteSpace H] in
lemma singleLI_orthogonal : OrthogonalFamily ℂ (fun _ : ι => Lp H 2 μ) (singleLI μ) := by
  intro i j hij f g
  change inner ℂ (singleL μ i f) (singleL μ j g)=0
  rw [inner_singleL,evalL_singleL,if_neg hij,inner_zero_right]
omit [CompleteSpace H] in
lemma evalL_separates (f : Lp (Space ι H) 2 μ) (hf : ∀ i,evalL μ i f=0) : f=0 := by
  classical
  apply Lp.ext
  have hcoord : ∀ᵐ a ∂μ,∀ i : ι,f a i=0 := ae_all_iff.mpr (fun i => by
    filter_upwards [ContinuousLinearMap.coeFn_compLp (lp.evalCLM ℂ (fun _ : ι => H) 2 i) f,
      Lp.coeFn_zero H 2 μ] with a ha hz
    have he : (evalL μ i f) a=0 := by rw [hf]; exact hz
    change ((lp.evalCLM ℂ (fun _ : ι => H) 2 i).compLp f) a=0 at he
    rw [ha] at he
    exact he)
  filter_upwards [hcoord,Lp.coeFn_zero (Space ι H) 2 μ] with a ha hz
  rw [hz]
  ext i
  exact ha i
lemma singleLI_total :
    ⊤≤(⨆ i,LinearMap.range (singleLI (H:=H) (ι:=ι) μ i).toLinearMap).topologicalClosure := by
  let K : Submodule ℂ (Lp (Space ι H) 2 μ) :=
    (⨆ i,LinearMap.range (singleLI μ i).toLinearMap).topologicalClosure
  have hclosed : IsClosed (K : Set (Lp (Space ι H) 2 μ)) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := hclosed.completeSpace_coe
  have hbot : Kᗮ=⊥ := by
    apply le_antisymm ?_ bot_le
    intro f hf
    rw [Submodule.mem_bot]
    apply evalL_separates μ f
    intro i
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    rw [←inner_singleL]
    exact Submodule.inner_right_of_mem_orthogonal
      ((Submodule.le_topologicalClosure _)
        ((le_iSup (fun i => LinearMap.range (singleLI μ i).toLinearMap) i)
          ⟨evalL μ i f,rfl⟩)) hf
  exact le_of_eq ((Submodule.orthogonal_eq_bot_iff).mp hbot).symm
def infiniteSumEquiv : Space ι (Lp H 2 μ) ≃ₗᵢ[ℂ] Lp (Space ι H) 2 μ :=
  (IsHilbertSum.mk (singleLI_orthogonal (ι:=ι) μ) (singleLI_total μ)).linearIsometryEquiv.symm
end Kadison.Decomposable
end
end
end
end OAI
-- L2InfiniteSumCoordinates
namespace OAI
noncomputable section
section
noncomputable section
local instance l2InfiniteSumCoordinatesDecidableEq {α : Sort*} : DecidableEq α := Classical.decEq α
open MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal
namespace Kadison.Decomposable
open InfiniteAmplification
variable {Ω H ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Countable ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma infiniteSumEquiv_single (i : ι) (f : Lp H 2 μ) :
    infiniteSumEquiv μ (lp.single 2 i f)=singleL μ i f := by
  classical
  exact IsHilbertSum.linearIsometryEquiv_symm_apply_single _ _
lemma evalL_infiniteSumEquiv (i : ι) (f : Space ι (Lp H 2 μ)) :
    evalL μ i (infiniteSumEquiv μ f)=f i := by
  apply ext_inner_left ℂ
  intro g
  rw [←inner_singleL,←infiniteSumEquiv_single]
  exact ((infiniteSumEquiv (H:=H) (ι:=ι) μ).inner_map_map
    (lp.single (E:=fun _ : ι => Lp H 2 μ) 2 i g) f).trans
      (lp.inner_single_left (𝕜:=ℂ) i g f)
variable [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
def scalarVectorMultiplier (f : C(Ω,ℂ)) : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  operator μ (fun x => f x • (1 : H →L[ℂ] H))
    (fun z => f.continuous.aestronglyMeasurable.smul aestronglyMeasurable_const)
    (Eventually.of_forall (fun x => by
      calc
        ‖f x • (1 : H →L[ℂ] H)‖=‖f x‖*‖(1 : H →L[ℂ] H)‖ := norm_smul _ _
        _≤‖f x‖*1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
        _≤‖f‖ := by simpa using f.norm_coe_le_norm x))
lemma scalarVectorMultiplier_ae (f : C(Ω,ℂ)) (v : Lp H 2 μ) :
    scalarVectorMultiplier μ f v=ᵐ[μ] fun x => f x • v x := operator_ae ..
omit [Countable ι] in
lemma evalL_scalarMultiplier (i : ι) (f : C(Ω,ℂ)) (v : Lp (Space ι H) 2 μ) :
    evalL μ i (scalarVectorMultiplier μ f v)=scalarVectorMultiplier μ f (evalL μ i v) := by
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLp (lp.evalCLM ℂ (fun _ : ι => H) 2 i)
    (scalarVectorMultiplier μ f v),scalarVectorMultiplier_ae μ f v,
    scalarVectorMultiplier_ae μ f (evalL μ i v),
    ContinuousLinearMap.coeFn_compLp (lp.evalCLM ℂ (fun _ : ι => H) 2 i) v] with x h₁ h₂ h₃ h₄
  change ((lp.evalCLM ℂ (fun _ : ι => H) 2 i).compLp (scalarVectorMultiplier μ f v)) x=_
  rw [h₁,h₃]
  change (scalarVectorMultiplier μ f v) x i=f x • ((lp.evalCLM ℂ (fun _ : ι => H) 2 i).compLp v) x
  rw [h₂,h₄]
  rfl
lemma infiniteSumEquiv_scalar (f : C(Ω,ℂ)) (v : Space ι (Lp H 2 μ)) :
    infiniteSumEquiv μ (map (scalarVectorMultiplier μ f) v)=
      scalarVectorMultiplier μ f (infiniteSumEquiv μ v) := by
  apply sub_eq_zero.mp
  apply evalL_separates μ
  intro i
  rw [map_sub,evalL_infiniteSumEquiv,evalL_scalarMultiplier,evalL_infiniteSumEquiv]
  simp only [map_apply,sub_self]
end Kadison.Decomposable
end
end
end
end OAI
-- StableSpectralUnitary
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace
namespace Kadison.CyclicSpectral
open InfiniteAmplification Decomposable
variable {Ω H G : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
def stableUnitary (W : Space ℕ H ≃ₗᵢ[ℂ] Space ℕ G) (V : Lp ℂ 2 μ ≃ₗᵢ[ℂ] G) :
    Space ℕ H ≃ₗᵢ[ℂ] Lp (Space ℕ ℂ) 2 μ :=
  W.trans ((mapEquiv (ι:=ℕ) V.symm).trans (infiniteSumEquiv (ι:=ℕ) μ))
lemma stableUnitary_intertwines (W : Space ℕ H ≃ₗᵢ[ℂ] Space ℕ G) (V : Lp ℂ 2 μ ≃ₗᵢ[ℂ] G)
    (S : H →L[ℂ] H) (T : G →L[ℂ] G) (f : C(Ω,ℂ))
    (hW : ∀ x,W (map S x)=map T (W x))
    (hV : ∀ x,V (scalarMultiplier μ f x)=T (V x)) (v : Space ℕ H) :
    stableUnitary μ W V (map S v)=scalarVectorMultiplier μ f (stableUnitary μ W V v) := by
  change infiniteSumEquiv μ (mapEquiv V.symm (W (map S v)))=_
  rw [hW]
  have he : ∀ x,V.symm (T x)=scalarMultiplier μ f (V.symm x) := by
    intro x
    apply V.injective
    rw [V.apply_symm_apply,hV,V.apply_symm_apply]
  rw [mapEquiv_intertwines V.symm _ _ he]
  exact infiniteSumEquiv_scalar μ f _
end Kadison.CyclicSpectral
end
end
end
end OAI
-- InfiniteSeparable
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace Topology
namespace Kadison.InfiniteAmplification
variable {ι H : Type*} [Countable ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
theorem separable_space : TopologicalSpace.SeparableSpace (Space ι H) := by
  classical
  obtain ⟨x,hx⟩ := TopologicalSpace.exists_dense_seq H
  let v : ι × ℕ → Space ι H := fun p => lp.single 2 p.1 (x p.2)
  let K : Submodule ℂ (Space ι H) := Submodule.span ℂ (Set.range v)
  have hK : K.topologicalClosure=⊤ := by
    apply Submodule.topologicalClosure_eq_top_iff.mpr
    apply le_antisymm ?_ bot_le
    intro f hf
    have hv (i : ι) (n : ℕ) : inner ℂ (x n) (f i)=0 := by
      have hh := (K.mem_orthogonal f).mp hf _ (Submodule.subset_span (Set.mem_range_self (i,n)))
      exact (lp.inner_single_left (𝕜:=ℂ) i (x n) f).symm.trans hh
    have hf0 : f=0 := by
      ext i
      exact hx.eq_of_inner_right ℂ (fun n => by simpa only [lp.coeFn_zero,Pi.zero_apply,inner_zero_right] using hv i n)
    simpa only [Submodule.mem_bot] using hf0
  have hs : TopologicalSpace.IsSeparable (K.topologicalClosure : Set (Space ι H)) :=
    ((Set.countable_range v).isSeparable.span (R:=ℂ)).closure
  rw [hK] at hs
  exact TopologicalSpace.isSeparable_univ_iff.mp hs
end Kadison.InfiniteAmplification
end
end
end
end OAI
-- StableCentralSpectral
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexOrder
namespace Kadison.CentralSpectral
open CyclicSpectral Decomposable InfiniteAmplification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H)
theorem exists_stable_center_spectral_model [TopologicalSpace.SeparableSpace H] :
    ∃ μ : Measure (Spectrum M), IsFiniteMeasure μ ∧
      ∃ U : Space ℕ H ≃ₗᵢ[ℂ] Lp (Space ℕ ℂ) 2 μ,
        (∀ (a : CentralCorner.center M) (v : Space ℕ H),
          U (map (a : H →L[ℂ] H) v)=
            scalarVectorMultiplier μ (gelfandStarTransform _ a) (U v)) ∧
        (∀ (s : Set (Spectrum M)) (hs : MeasurableSet s),
          ∃ a : CentralCorner.center M,
            scalarMultiplier μ (gelfandStarTransform _ a)=indicatorOperator μ s hs) ∧
        TopologicalSpace.SeparableSpace (Lp (Space ℕ ℂ) 2 μ) := by
  obtain ⟨τ,hn,hf,W,hW⟩ := NormalRepresentation.exists_stable_gns_model (CentralCorner.center M)
  obtain ⟨μ,hμ,V,hV⟩ := CyclicSpectral.exists_gelfand_model τ.gnsStarAlgHom
    (TracialGNS.vacuum τ) (by
      have he : (fun a => τ.gnsStarAlgHom a (TracialGNS.vacuum τ))=
          (fun a => TracialGNS.algebraVector τ a) :=
        funext (fun a => TracialGNS.left_vacuum τ a)
      rw [he]
      exact TracialGNS.algebraVector_dense τ)
  let U := stableUnitary μ W V
  refine ⟨μ,hμ,U,?_,?_,?_⟩
  · intro a v
    exact stableUnitary_intertwines μ W V a.val (τ.gnsStarAlgHom a)
      (gelfandStarTransform _ a) (hW a) (hV a) v
  · intro s hs
    exact indicator_in_scalar_spectral_range M τ μ V hn hV s hs
  · let : TopologicalSpace.SeparableSpace (Space ℕ H) := separable_space
    exact U.symm.isometry.isEmbedding.separableSpace
end Kadison.CentralSpectral
end
end
end
end OAI
-- UnitaryCenterTransport
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison.UnitaryTransport
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (U : H ≃ₗᵢ[ℂ] K) (M : VonNeumannAlgebra H)
lemma mem_center_algebra (a : H →L[ℂ] H) :
    U.conjStarAlgEquiv a∈CentralCorner.center (algebra U M) ↔ a∈CentralCorner.center M := by
  rw [CentralCorner.mem_center,CentralCorner.mem_center,mem_algebra]
  constructor
  · rintro ⟨ha,hc⟩
    refine ⟨ha,?_⟩
    intro b hb
    apply U.conjStarAlgEquiv.injective
    rw [map_mul,map_mul]
    exact hc _ ((mem_algebra U M b).mpr hb)
  · rintro ⟨ha,hc⟩
    refine ⟨ha,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    change U.conjStarAlgEquiv b*U.conjStarAlgEquiv a=U.conjStarAlgEquiv a*U.conjStarAlgEquiv b
    rw [←map_mul,←map_mul,hc b hb]
lemma center_range (Z : K →L[ℂ] K) (hZ : Z∈CentralCorner.center (algebra U M)) :
    ∃ T : H →L[ℂ] H,T∈CentralCorner.center M ∧ U.conjStarAlgEquiv T=Z := by
  obtain ⟨T,rfl⟩ := U.conjStarAlgEquiv.surjective Z
  exact ⟨T,(mem_center_algebra U M T).mp hZ,rfl⟩
end Kadison.UnitaryTransport
end
end
end
end OAI
-- StableCenterRange
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison.InfiniteAmplification
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
lemma stable_center_range (M : VonNeumannAlgebra H) (U : Space ℕ H ≃ₗᵢ[ℂ] K)
    (Z : K →L[ℂ] K) (hZ : Z∈CentralCorner.center (UnitaryTransport.algebra U (algebra M))) :
    ∃ a : CentralCorner.center M,U.conjStarAlgEquiv (map a.val)=Z := by
  obtain ⟨T,hT,hTZ⟩ := UnitaryTransport.center_range U (algebra M) Z hZ
  obtain ⟨a,ha⟩ := center_range M T hT
  exact ⟨a,by rw [ha]; exact hTZ⟩
end Kadison.InfiniteAmplification
end
end
end
end OAI
-- StableScalarGeometry
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
open InfiniteAmplification
variable {Ω H ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Countable ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [Countable ι] [CompleteSpace H] in
lemma evalL_indicator (i : ι) (s : Set Ω) (hs : MeasurableSet s) (v : Lp (Space ι H) 2 μ) :
    evalL μ i (indicatorOperator μ s hs v)=indicatorOperator μ s hs (evalL μ i v) := by
  classical
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLp (lp.evalCLM ℂ (fun _ : ι => H) 2 i)
    (indicatorOperator μ s hs v),indicatorOperator_ae μ s hs v,
    indicatorOperator_ae μ s hs (evalL μ i v),
    ContinuousLinearMap.coeFn_compLp (lp.evalCLM ℂ (fun _ : ι => H) 2 i) v] with x h₁ h₂ h₃ h₄
  change ((lp.evalCLM ℂ (fun _ : ι => H) 2 i).compLp (indicatorOperator μ s hs v)) x=_
  rw [h₁,h₃]
  change (indicatorOperator μ s hs v) x i=s.indicator (evalL μ i v) x
  rw [h₂]
  by_cases hx : x∈s
  · simp only [Set.indicator_of_mem hx]
    exact h₄.symm
  · simp [hx]
variable [TopologicalSpace Ω] [T2Space Ω] [CompactSpace Ω] [BorelSpace Ω]
omit [T2Space Ω] in
lemma vector_indicator_of_scalar (f : C(Ω,ℂ)) (s : Set Ω) (hs : MeasurableSet s)
    (hf : CyclicSpectral.scalarMultiplier μ f=indicatorOperator μ s hs) :
    scalarVectorMultiplier (H:=Space ι ℂ) μ f=indicatorOperator μ s hs := by
  apply ContinuousLinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply evalL_separates μ
  intro i
  rw [map_sub,evalL_scalarMultiplier,evalL_indicator]
  change (CyclicSpectral.scalarMultiplier μ f) (evalL μ i v)-indicatorOperator μ s hs (evalL μ i v)=0
  rw [hf,sub_self]
omit [T2Space Ω] in
lemma scalarVectorMultiplier_commutes_constant (f : C(Ω,ℂ)) (C : H →L[ℂ] H) :
    Commute (operator μ (fun _ => C) (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall (fun _ => le_rfl))) (scalarVectorMultiplier μ f) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [operator_ae μ (fun _ => C) (fun _ => aestronglyMeasurable_const)
    (Eventually.of_forall (fun _ => le_rfl)) (scalarVectorMultiplier μ f v),
    scalarVectorMultiplier_ae μ f v,
    scalarVectorMultiplier_ae μ f (operator μ (fun _ => C) (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall (fun _ => le_rfl)) v),
    operator_ae μ (fun _ => C) (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall (fun _ => le_rfl)) v] with x h₁ h₂ h₃ h₄
  change operator μ (fun _ => C) (fun _ => aestronglyMeasurable_const)
    (Eventually.of_forall (fun _ => le_rfl)) (scalarVectorMultiplier μ f v) x=
    scalarVectorMultiplier μ f (operator μ (fun _ => C) (fun _ => aestronglyMeasurable_const)
    (Eventually.of_forall (fun _ => le_rfl)) v) x
  rw [h₁,h₂,h₃,h₄]
  exact C.map_smul _ _
end Kadison.Decomposable
end
end
end
end OAI
-- CentralSpectralGeometry
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexOrder
namespace Kadison.CentralSpectral
open CyclicSpectral Decomposable InfiniteAmplification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (μ : Measure (Spectrum M))
variable (U : Space ℕ H ≃ₗᵢ[ℂ] Lp (Space ℕ ℂ) 2 μ)
variable (hU : ∀ (a : CentralCorner.center M) (v : Space ℕ H),
  U (map (a : H →L[ℂ] H) v)=scalarVectorMultiplier μ (gelfandStarTransform _ a) (U v))
include hU
lemma conjugate_center (a : CentralCorner.center M) :
    U.conjStarAlgEquiv (map a.val)=scalarVectorMultiplier μ (gelfandStarTransform _ a) := by
  apply ContinuousLinearMap.ext
  intro v
  change U (map a.val (U.symm v))=scalarVectorMultiplier μ (gelfandStarTransform _ a) v
  rw [hU,U.apply_symm_apply]
lemma central_indicators
    (hind : ∀ (s : Set (Spectrum M)) (hs : MeasurableSet s),
      ∃ a : CentralCorner.center M,
        scalarMultiplier μ (gelfandStarTransform _ a)=indicatorOperator μ s hs)
    (s : Set (Spectrum M)) (hs : MeasurableSet s) :
    indicatorOperator (H:=Space ℕ ℂ) μ s hs ∈
      CentralCorner.center (UnitaryTransport.algebra U (algebra M)) := by
  obtain ⟨a,ha⟩ := hind s hs
  rw [←vector_indicator_of_scalar μ _ s hs ha,←conjugate_center M μ U hU a]
  exact (UnitaryTransport.mem_center_algebra U (algebra M) (map a.val)).mpr
    ((map_mem_center M a.val).mpr a.property)
lemma center_commutes_constant
    (Z : Lp (Space ℕ ℂ) 2 μ →L[ℂ] Lp (Space ℕ ℂ) 2 μ)
    (hZ : Z∈CentralCorner.center (UnitaryTransport.algebra U (algebra M)))
    (C : Space ℕ ℂ →L[ℂ] Space ℕ ℂ) :
    Commute (operator μ (fun _ => C) (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall (fun _ => le_rfl))) Z := by
  obtain ⟨a,ha⟩ := stable_center_range M U Z hZ
  rw [←ha,conjugate_center M μ U hU a]
  exact scalarVectorMultiplier_commutes_constant μ _ C
end Kadison.CentralSpectral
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
-- FiniteDimensionalAverage
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap MeasureTheory
universe u
namespace Kadison
variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
def algebraUnitaryLift (P : VonNeumannAlgebra K) : unitary P →* unitary (K →L[ℂ] K) where
  toFun v := ⟨((v:P):K →L[ℂ] K),Unitary.map_mem P.toStarSubalgebra.subtype v.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
def algebraUnitaryRepresentation (P : VonNeumannAlgebra K) : unitary P →* (K ≃ₗᵢ[ℂ] K) :=
  Unitary.linearIsometryEquiv.toMonoidHom.comp
    (algebraUnitaryLift P)
@[simp] lemma algebraUnitaryRepresentation_coe (P : VonNeumannAlgebra K) (v : unitary P) :
    (algebraUnitaryRepresentation P v : K →L[ℂ] K)=((v:P):K →L[ℂ] K) := rfl
lemma algebraUnitaryRepresentation_continuous (P : VonNeumannAlgebra K) (x : K) :
    Continuous fun v : unitary P => algebraUnitaryRepresentation P v x := by
  change Continuous fun v : unitary P => ((v:P):K →L[ℂ] K) x
  exact (continuous_subtype_val.comp continuous_subtype_val).clm_apply continuous_const
lemma commutes_algebra_of_commutes_unitaries (P : VonNeumannAlgebra K) (T : K →L[ℂ] K)
    (hT : ∀ v : unitary P,T*((v:P):K →L[ℂ] K)=((v:P):K →L[ℂ] K)*T) :
    ∀ a : P,T*(a:K →L[ℂ] K)=(a:K →L[ℂ] K)*T := by
  have hz : innerDerivation P T=0 := by
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.ext_on (CStarAlgebra.span_unitary P)
    intro v hv
    exact sub_eq_zero.mpr (hT ⟨v,hv⟩)
  intro a
  exact sub_eq_zero.mp (congrArg (fun f : P →L[ℂ] (K →L[ℂ] K) => f a) hz)
lemma unitary_conjugate_distance (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) (v : unitary P) :
    ‖CompactAverage.conjugate (algebraUnitaryRepresentation P) Y v-Y‖≤commutatorSeminorm P Y := by
  let w : unitary (K →L[ℂ] K) := algebraUnitaryLift P v
  have he : CompactAverage.conjugate (algebraUnitaryRepresentation P) Y v-Y=
      (((w:K →L[ℂ] K)*Y-Y*(w:K →L[ℂ] K))*star (w:K →L[ℂ] K)) := by
    change (w:K →L[ℂ] K)*Y*star (w:K →L[ℂ] K)-Y=_
    rw [sub_mul,mul_assoc Y (w:K →L[ℂ] K) (star (w:K →L[ℂ] K)),w.property.2,mul_one]
  rw [he]
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem w.property), norm_sub_rev]
  apply commutator_bound_unitball P Y (v:P).property
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(w:K →L[ℂ] K) x‖≤1*‖x‖
  rw [one_mul]
  exact (Unitary.norm_map w x).le
theorem finiteDimensional_commutant_approximation (P : VonNeumannAlgebra K)
    [FiniteDimensional ℂ P] (Y : K →L[ℂ] K) :
    ∃ Y₀ : K →L[ℂ] K, (∀ a : P,Y₀*(a:K →L[ℂ] K)=(a:K →L[ℂ] K)*Y₀) ∧
      ‖Y-Y₀‖≤commutatorSeminorm P Y := by
  cases subsingleton_or_nontrivial K with
  | inl h =>
    exact ⟨Y,fun a => Subsingleton.elim _ _,by simpa using commutatorSeminorm_nonneg P Y⟩
  | inr h =>
    let := UnitaryHaar.compactUnitary P
    let : MeasurableSpace (unitary P) := borel (unitary P)
    let : BorelSpace (unitary P) := ⟨rfl⟩
    let U := algebraUnitaryRepresentation P
    have hU := algebraUnitaryRepresentation_continuous P
    let μ := UnitaryHaar.probability (unitary P)
    obtain ⟨Y₀,_,hc,hcoeff⟩ := CompactAverage.exists_average U hU Y μ
    refine ⟨Y₀,commutes_algebra_of_commutes_unitaries P Y₀ hc,?_⟩
    rw [norm_sub_rev]
    apply WeakOperatorIntegral.difference_norm μ (CompactAverage.conjugate U Y) _ Y₀ hcoeff Y
      (commutatorSeminorm_nonneg P Y) (unitary_conjugate_distance P Y)
    intro x y
    exact ((CompactAverage.conjugate_continuous U hU Y x).inner continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
end Kadison
end
end
end
end OAI
-- UnitaryOrbitHull
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace
namespace Kadison.UnitaryOrbit
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H)
def conjugate (v : unitary M) (Y : H →L[ℂ] H) : H →L[ℂ] H :=
  ((v:M):H →L[ℂ] H)*Y*star ((v:M):H →L[ℂ] H)
def conjugateLinear (v : unitary M) : (H →L[ℂ] H) →ₗ[ℝ] (H →L[ℂ] H) where
  toFun := conjugate M v
  map_add' _ _ := by simp [conjugate,mul_add,add_mul]
  map_smul' _ _ := by simp [conjugate]
def hull (Y : H →L[ℂ] H) : Set (H →L[ℂ] H) :=
  convexHull ℝ (Set.range (fun v : unitary M => conjugate M v Y))
lemma hull_self (Y : H →L[ℂ] H) : Y∈hull M Y := by
  apply subset_convexHull
  exact ⟨1,by simp [conjugate]⟩
lemma conjugate_mul (v w : unitary M) (Y : H →L[ℂ] H) :
    conjugate M v (conjugate M w Y)=conjugate M (v*w) Y := by
  change ((v:M):H →L[ℂ] H)*(((w:M):H →L[ℂ] H)*Y*star ((w:M):H →L[ℂ] H))*
    star ((v:M):H →L[ℂ] H)=
    (((v:M):H →L[ℂ] H)*((w:M):H →L[ℂ] H))*Y*
      star (((v:M):H →L[ℂ] H)*((w:M):H →L[ℂ] H))
  simp only [star_mul,mul_assoc]
lemma conjugate_mem_hull (v : unitary M) {T Y : H →L[ℂ] H} (hT : T∈hull M Y) :
    conjugate M v T∈hull M Y := by
  have him : conjugateLinear M v '' (Set.range (fun w : unitary M => conjugate M w Y)) ⊆
      Set.range (fun w : unitary M => conjugate M w Y) := by
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨v*w,(conjugate_mul M v w Y).symm⟩
  have hc := convexHull_mono (𝕜 := ℝ) him
  rw [← LinearMap.image_convexHull] at hc
  exact hc ⟨T,hT,rfl⟩
lemma hull_distance {Y T : H →L[ℂ] H} (hT : T∈hull M Y) :
    ‖T-Y‖≤commutatorSeminorm M Y := by
  have hs : Set.range (fun v : unitary M => conjugate M v Y) ⊆
      Metric.closedBall Y (commutatorSeminorm M Y) := by
    rintro _ ⟨v,rfl⟩
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact unitary_conjugate_distance M Y v
  simpa only [Metric.mem_closedBall,dist_eq_norm] using
    (convexHull_min hs (convex_closedBall Y _) hT)
lemma hull_norm {Y T : H →L[ℂ] H} (hT : T∈hull M Y) :
    ‖T‖≤commutatorSeminorm M Y+‖Y‖ := by
  calc
    ‖T‖=‖T-Y+Y‖ := by rw [sub_add_cancel]
    _≤‖T-Y‖+‖Y‖ := norm_add_le _ _
    _≤commutatorSeminorm M Y+‖Y‖ := by linarith [hull_distance M hT]
lemma midpoint_mem {Y T V : H →L[ℂ] H} (hT : T∈hull M Y) (hV : V∈hull M Y) :
    (1/2:ℝ) • T+(1/2:ℝ) • V∈hull M Y :=
  convex_convexHull ℝ _ hT hV (by norm_num) (by norm_num) (by norm_num)
end Kadison.UnitaryOrbit
end
end
end
end OAI
-- CentralPinching
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace
namespace Kadison.CentralAverage
open UnitaryOrbit
section Algebra
variable {A : Type*} [Ring A] [StarRing A]
def reflection (p : A) (hp : IsStarProjection p) : unitary A :=
  ⟨p+p-1,by
    have hs : star (p+p-1)=p+p-1 := by simp only [star_sub,star_add,star_one,hp.isSelfAdjoint.star_eq]
    have hsq : (p+p-1)*(p+p-1)=1 := by noncomm_ring [hp.isIdempotentElem.eq]
    exact ⟨by rw [hs,hsq],by rw [hs,hsq]⟩⟩
lemma reflection_star (p : A) (hp : IsStarProjection p) :
    star (reflection p hp:A)=p+p-1 := by
  simp only [reflection,star_sub,star_add,star_one,hp.isSelfAdjoint.star_eq]
lemma pinch_commutes (p T : A) (hp : IsStarProjection p) :
    (T+(p+p-1)*T*(p+p-1))*p=p*(T+(p+p-1)*T*(p+p-1)) := by
  have hpp (x : A) : p*(p*x)=p*x := by rw [←mul_assoc,hp.isIdempotentElem.eq]
  noncomm_ring [hp.isIdempotentElem.eq,hpp]
end Algebra
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H)
def CentralProjection := {p : H →L[ℂ] H // p∈M ∧ IsStarProjection p ∧
  p∈Set.centralizer (M : Set (H →L[ℂ] H))}
def projectionElement (p : CentralProjection M) : M := ⟨p.val,p.property.1⟩
lemma projectionElement_projection (p : CentralProjection M) : IsStarProjection (projectionElement M p) := by
  constructor
  · apply Subtype.ext
    exact p.property.2.1.isIdempotentElem.eq
  · apply Subtype.ext
    exact p.property.2.1.isSelfAdjoint.star_eq
def pinch (p : CentralProjection M) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  (1/2:ℝ) • T+(1/2:ℝ) • conjugate M
    (reflection (projectionElement M p) (projectionElement_projection M p)) T
lemma pinch_mem {Y T : H →L[ℂ] H} (p : CentralProjection M) (hT : T∈hull M Y) :
    pinch M p T∈hull M Y :=
  midpoint_mem M hT (conjugate_mem_hull M _ hT)
lemma pinch_formula (p : CentralProjection M) (T : H →L[ℂ] H) :
    pinch M p T=(1/2:ℝ) • (T+(p.val+p.val-1)*T*(p.val+p.val-1)) := by
  change (1/2:ℝ) • T+(1/2:ℝ) • ((p.val+p.val-1)*T*star (p.val+p.val-1))=_
  simp only [star_sub,star_add,star_one,p.property.2.1.isSelfAdjoint.star_eq,smul_add]
lemma pinch_commutes_projection (p : CentralProjection M) (T : H →L[ℂ] H) :
    pinch M p T*p.val=p.val*pinch M p T := by
  rw [pinch_formula,smul_mul_assoc,mul_smul_comm,pinch_commutes _ _ p.property.2.1]
lemma pinch_preserves (p q : CentralProjection M) {T : H →L[ℂ] H}
    (hT : T*q.val=q.val*T) : pinch M p T*q.val=q.val*pinch M p T := by
  have hpq : Commute p.val q.val := (p.property.2.2 _ q.property.1).symm
  have hU : Commute (p.val+p.val-1) q.val := (hpq.add_left hpq).sub_left (Commute.one_left _)
  have hr := (show Commute T q.val from hT).add_left
    ((hU.mul_left hT).mul_left hU)
  rw [pinch_formula,smul_mul_assoc,mul_smul_comm,hr.eq]
theorem exists_finite_average (Y : H →L[ℂ] H) (s : Finset (CentralProjection M)) :
    ∃ T : H →L[ℂ] H,T∈hull M Y ∧ ∀ p∈s,T*p.val=p.val*T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Y,hull_self M Y,by simp⟩
  | @insert p s hp ih =>
    obtain ⟨T,hT,hc⟩ := ih
    refine ⟨pinch M p T,pinch_mem M p hT,?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with hqp|hq
    · subst q
      exact pinch_commutes_projection M p T
    · exact pinch_preserves M p q (hc q hq)
end Kadison.CentralAverage
end
end
end
end OAI
-- CentralAverage
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped InnerProductSpace Topology
namespace Kadison.CentralAverage
open UnitaryOrbit
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem exists_center_average (M : VonNeumannAlgebra H) (Y : H →L[ℂ] H) :
    ∃ Y₁ : H →L[ℂ] H,
      (∀ a∈M,a∈Set.centralizer (M : Set (H →L[ℂ] H)) → Y₁*a=a*Y₁) ∧
      ‖Y₁-Y‖≤commutatorSeminorm M Y ∧
      commutatorSeminorm M Y₁≤3*commutatorSeminorm M Y := by
  classical
  choose T hT hcomm using exists_finite_average M Y
  let ω : Ultrafilter (Finset (CentralProjection M)) := Ultrafilter.of atTop
  have hω : (ω : Filter (Finset (CentralProjection M)))≤atTop := Ultrafilter.of_le atTop
  obtain ⟨Y₁,_,hlim⟩ := WeakOperatorLimit.exists_ultralimit ω T
    (commutatorSeminorm M Y+‖Y‖) (add_nonneg (commutatorSeminorm_nonneg M Y) (norm_nonneg Y))
    (fun s => hull_norm M (hT s))
  have hd : ‖Y₁-Y‖≤commutatorSeminorm M Y := by
    apply WeakOperatorLimit.norm_le_of_tendsto (l := (ω : Filter (Finset (CentralProjection M))))
      (T := fun s => T s-Y)
      (fun x y => ?_) (commutatorSeminorm_nonneg M Y)
      (Filter.Eventually.of_forall fun s => hull_distance M (hT s))
    simpa only [sub_apply,inner_sub_left] using
      (hlim x y).sub_const (inner ℂ (Y x) y)
  have hc (p : CentralProjection M) : Y₁*p.val=p.val*Y₁ := by
    apply WeakOperatorLimit.intertwine hlim p.val p.val
    have he := (Filter.eventually_ge_atTop ({p} : Finset (CentralProjection M))).filter_mono hω
    filter_upwards [he] with s hs
    exact hcomm s p (hs (Finset.mem_singleton_self p))
  refine ⟨Y₁,?_,hd,?_⟩
  · intro a ha haz
    apply commutes_algebra_of_commutes_projections (vonNeumannIntersection M M.commutant) Y₁
      (fun p hp hpp => hc ⟨p,hp.1,hpp,by
        simpa only [VonNeumannAlgebra.coe_toStarSubalgebra,VonNeumannAlgebra.coe_commutant] using hp.2⟩) a
    exact ⟨ha,by
      simpa only [VonNeumannAlgebra.coe_toStarSubalgebra,VonNeumannAlgebra.coe_commutant] using haz⟩
  · exact commutatorSeminorm_three M Y Y₁ hd
end Kadison.CentralAverage
end
end
end
end OAI
-- RationalDense
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped Topology
namespace Kadison.RationalDense
variable (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
  [TopologicalSpace.SeparableSpace H]
local instance : NormedSpace ℚ H := NormedSpace.restrictScalars ℚ ℂ H
def subspace : Submodule ℚ H := Submodule.span ℚ (Set.range (TopologicalSpace.denseSeq H))
instance : Countable (subspace H) := by unfold subspace; infer_instance
lemma dense : DenseRange ((subspace H).subtypeL : subspace H →L[ℚ] H) := by
  apply denseRange_subtype_val.mpr
  exact Dense.mono (Submodule.subset_span) (TopologicalSpace.denseRange_denseSeq H)
lemma exists_seq (x : H) : ∃ f : ℕ → subspace H,Tendsto (fun n => (f n:H)) atTop (𝓝 x) := by
  obtain ⟨f,hf,hl⟩ := mem_closure_iff_seq_limit.mp ((dense H) x)
  choose g hg using hf
  have he : (fun n => (g n:H))=f := funext hg
  exact ⟨g,by rw [he]; exact hl⟩
end Kadison.RationalDense
namespace Kadison.ComplexLinearization
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
def part (U : H →L[ℝ] H) : H →L[ℝ] H :=
  (1/2:ℝ) • (U-(Complex.I • U).comp ((Complex.I • ContinuousLinearMap.id ℂ H).restrictScalars ℝ))
lemma part_apply (U : H →L[ℝ] H) (x : H) :
    part U x=(1/2:ℝ) • (U x-Complex.I • U (Complex.I • x)) := rfl
lemma part_map_I (U : H →L[ℝ] H) (x : H) : part U (Complex.I • x)=Complex.I • part U x := by
  simp only [part_apply,smul_sub,smul_comm (1/2:ℝ) Complex.I,smul_smul,Complex.I_mul_I,
    neg_one_smul,map_neg,smul_neg,sub_neg_eq_add]
  rw [smul_add,smul_comm (1/2:ℝ) Complex.I]
  abel
lemma complex_smul (V : H →L[ℝ] H) (hI : ∀ x,V (Complex.I • x)=Complex.I • V x)
    (z : ℂ) (x : H) : V (z • x)=z • V x := by
  rw [←Complex.re_add_im z,add_smul,map_add,add_smul,mul_smul,mul_smul]
  have hr (r : ℝ) (y : H) : V ((r:ℂ) • y)=(r:ℂ) • V y := by
    change V (r • y)=r • V y
    exact map_smul V r y
  rw [hr,hr,hI]
def operator (U : H →L[ℝ] H) : H →L[ℂ] H where
  toFun := part U
  map_add' := map_add _
  map_smul' := complex_smul (part U) (part_map_I U)
  cont := (part U).continuous
lemma operator_apply (U : H →L[ℝ] H) (x : H) :
    operator U x=(1/2:ℝ) • (U x-Complex.I • U (Complex.I • x)) := rfl
lemma norm_le (U : H →L[ℝ] H) : ‖operator U‖≤‖U‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg U)
  intro x
  rw [operator_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  have hi : ‖Complex.I • x‖=‖x‖ := by simp only [norm_smul,Complex.norm_I,one_mul]
  have h := norm_sub_le (U x) (Complex.I • U (Complex.I • x))
  simp only [norm_smul,Complex.norm_I,one_mul] at h
  have h1 := U.le_opNorm x
  have h2 := U.le_opNorm (Complex.I • x)
  rw [hi] at h2
  linarith
end Kadison.ComplexLinearization
end
end
end
end OAI
-- PointwiseLinearLift
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.PointwiseLift
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
local instance : NormedSpace ℚ H := NormedSpace.restrictScalars ℚ ℂ H
variable (A : H →L[ℂ] Lp H 2 μ) (b : ℝ)
def Good (a : Ω) : Prop :=
  (∀ x y : RationalDense.subspace H,A ((x+y:H)) a=A (x:H) a+A (y:H) a) ∧
  (∀ (r : ℚ) (x : RationalDense.subspace H),A (r • (x:H)) a=r • A (x:H) a) ∧
  (∀ x : RationalDense.subspace H,‖A (x:H) a‖≤b*‖(x:H)‖)
omit [CompleteSpace H] in
lemma good_ae (hbound : ∀ x : H,∀ᵐ a ∂μ,‖A x a‖≤b*‖x‖) : ∀ᵐ a ∂μ,Good μ A b a := by
  have ha (x y : RationalDense.subspace H) :
      ∀ᵐ a ∂μ,A ((x+y:H)) a=A (x:H) a+A (y:H) a := by
    rw [map_add]
    exact Lp.coeFn_add _ _
  have hs (r : ℚ) (x : RationalDense.subspace H) :
      ∀ᵐ a ∂μ,A (r • (x:H)) a=r • A (x:H) a := by
    rw [map_rat_smul]
    exact Lp.coeFn_smul _ _
  filter_upwards [ae_all_iff.mpr (fun x => ae_all_iff.mpr (ha x)),
    ae_all_iff.mpr (fun r => ae_all_iff.mpr (hs r)),
    ae_all_iff.mpr (fun x : RationalDense.subspace H => hbound (x:H))] with a ha hs hn
  exact ⟨ha,hs,hn⟩
def raw (a : Ω) (ha : Good μ A b a) : RationalDense.subspace H →L[ℚ] H :=
  ({toFun := fun x => A (x:H) a
    map_add' := ha.1
    map_smul' := ha.2.1} : RationalDense.subspace H →ₗ[ℚ] H).mkContinuous b ha.2.2
def rationalField (a : Ω) : H →L[ℚ] H := by
  classical
  exact if ha : Good μ A b a then (raw μ A b a ha).extend (RationalDense.subspace H).subtypeL else 0
lemma rationalField_subtype (a : Ω) (ha : Good μ A b a) (x : RationalDense.subspace H) :
    rationalField μ A b a (x:H)=A (x:H) a := by
  rw [rationalField,dif_pos ha]
  exact ContinuousLinearMap.extend_eq _ (RationalDense.dense H)
    isUniformEmbedding_subtype_val.isUniformInducing x
lemma rationalField_norm_le (hb : 0≤b) (a : Ω) : ‖rationalField μ A b a‖≤b := by
  by_cases ha : Good μ A b a
  · apply ContinuousLinearMap.opNorm_le_bound _ hb
    intro x
    exact (RationalDense.dense H).induction_on x
      (isClosed_le (rationalField μ A b a).continuous.norm (continuous_const.mul continuous_norm))
      (fun y => by
        change ‖rationalField μ A b a (y:H)‖≤b*‖(y:H)‖
        rw [rationalField_subtype μ A b a ha y]
        exact ha.2.2 y)
  · simp [rationalField,ha,hb]
lemma rationalField_ae (hb : 0≤b)
    (hbound : ∀ x : H,∀ᵐ a ∂μ,‖A x a‖≤b*‖x‖) (x : H) :
    (fun a => rationalField μ A b a x)=ᵐ[μ] A x := by
  obtain ⟨f,hf⟩ := RationalDense.exists_seq H x
  have hA : Tendsto (fun n => A (f n:H)) atTop (𝓝 (A x)) := A.continuous.tendsto x |>.comp hf
  obtain ⟨k,hk,hka⟩ := (tendstoInMeasure_of_tendsto_Lp hA).exists_seq_tendsto_ae
  filter_upwards [good_ae μ A b hbound,hka] with a ha hka
  have hcont := (ContinuousLinearMap.lipschitzWith_of_opNorm_le (K := ⟨b,hb⟩)
    (rationalField_norm_le μ A b hb a)).continuous
  have hf' := hcont.tendsto x |>.comp (hf.comp hk.tendsto_atTop)
  have he : (fun n => rationalField μ A b a (f (k n):H))=(fun n => A (f (k n):H) a) :=
    funext (fun n => rationalField_subtype μ A b a ha (f (k n)))
  change Tendsto (fun n => rationalField μ A b a (f (k n):H)) atTop
    (𝓝 (rationalField μ A b a x)) at hf'
  rw [he] at hf'
  exact tendsto_nhds_unique hf' hka
lemma rationalField_measurable (hb : 0≤b)
    (hbound : ∀ x : H,∀ᵐ a ∂μ,‖A x a‖≤b*‖x‖) (x : H) :
    AEStronglyMeasurable (fun a => rationalField μ A b a x) μ :=
  (Lp.aestronglyMeasurable (A x)).congr (rationalField_ae μ A b hb hbound x).symm
def realField (a : Ω) : H →L[ℝ] H :=
  (rationalField μ A b a).toLinearMap.toAddMonoidHom.toRealLinearMap (rationalField μ A b a).continuous
lemma realField_norm_le (hb : 0≤b) (a : Ω) : ‖realField μ A b a‖≤b := by
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro x
  exact ((rationalField μ A b a).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (rationalField_norm_le μ A b hb a) (norm_nonneg x))
def field (a : Ω) : H →L[ℂ] H := ComplexLinearization.operator (realField μ A b a)
lemma field_norm_le (hb : 0≤b) (a : Ω) : ‖field μ A b a‖≤b :=
  (ComplexLinearization.norm_le _).trans (realField_norm_le μ A b hb a)
lemma field_ae (hb : 0≤b) (hbound : ∀ x : H,∀ᵐ a ∂μ,‖A x a‖≤b*‖x‖) (x : H) :
    (fun a => field μ A b a x)=ᵐ[μ] A x := by
  have hs : A (Complex.I • x)=Complex.I • A x := map_smul A _ _
  filter_upwards [rationalField_ae μ A b hb hbound x,
    rationalField_ae μ A b hb hbound (Complex.I • x),Lp.coeFn_smul Complex.I (A x)] with a hx hi hs'
  change (1/2:ℝ) • (rationalField μ A b a x-Complex.I • rationalField μ A b a (Complex.I • x))=_
  rw [hx,hi,hs,hs']
  dsimp only [Pi.smul_apply]
  simp only [smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add,smul_add]
  module
lemma field_measurable (hb : 0≤b)
    (hbound : ∀ x : H,∀ᵐ a ∂μ,‖A x a‖≤b*‖x‖) (x : H) :
    AEStronglyMeasurable (fun a => field μ A b a x) μ :=
  (Lp.aestronglyMeasurable (A x)).congr (field_ae μ A b hb hbound x).symm
end Kadison.PointwiseLift
end
end
end
end OAI
-- DiagonalCommute
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in
lemma operator_commutes_indicator (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (s : Set Ω) (hs : MeasurableSet s) :
    Commute (operator μ T hm hb) (indicatorOperator μ s hs) := by
  classical
  change operator μ T hm hb*indicatorOperator μ s hs=
    indicatorOperator μ s hs*operator μ T hm hb
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [operator_ae μ T hm hb (indicatorOperator μ s hs f),
    indicatorOperator_ae μ s hs f,indicatorOperator_ae μ s hs (operator μ T hm hb f),
    operator_ae μ T hm hb f] with a ha hi hi' ha'
  change operator μ T hm hb (indicatorOperator μ s hs f) a=
    indicatorOperator μ s hs (operator μ T hm hb f) a
  rw [ha,hi,hi']
  by_cases hx : a∈s
  · simp only [Set.indicator_of_mem hx,ha']
  · simp [hx]
variable [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H]
theorem exists_field_of_commutes_indicator (Y : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (hcomm : ∀ (s : Set Ω) (hs : MeasurableSet s),Commute Y (indicatorOperator μ s hs)) :
    ∃ (T : Ω → H →L[ℂ] H) (hm : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
      (hb : ∀ᵐ a ∂μ,‖T a‖≤‖Y‖),Y=operator μ T hm hb := by
  let A := Y.comp (Lp.constL 2 μ ℂ)
  have hA : ∀ ξ : H,∀ᵐ a ∂μ,‖A ξ a‖≤‖Y‖*‖ξ‖ := fun ξ =>
    local_constant_ae_bound μ Y hcomm ξ
  let T := PointwiseLift.field μ A ‖Y‖
  have hm := PointwiseLift.field_measurable μ A ‖Y‖ (norm_nonneg Y) hA
  have hb : ∀ᵐ a ∂μ,‖T a‖≤‖Y‖ := Eventually.of_forall
    (PointwiseLift.field_norm_le μ A ‖Y‖ (norm_nonneg Y))
  let M := operator μ T hm hb
  have he (ξ : H) : M (Lp.const 2 μ ξ)=Y (Lp.const 2 μ ξ) := by
    apply Lp.ext
    filter_upwards [operator_ae μ T hm hb (Lp.const 2 μ ξ),
      Lp.coeFn_const (p:=2) (μ:=μ) (c:=ξ),
      PointwiseLift.field_ae μ A ‖Y‖ (norm_nonneg Y) hA ξ] with a ha hc hf
    change M (Lp.const 2 μ ξ) a=T a ((Lp.const 2 μ ξ) a) at ha
    change T a ξ=Y (Lp.const 2 μ ξ) a at hf
    rw [ha,hc]
    exact hf
  have hM : M=Y := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.induction (by norm_num : (2:ENNReal)≠⊤) (fun f => M f=Y f)
    · intro ξ s hs hμs
      rw [Lp.simpleFunc.coe_indicatorConst,←indicatorOperator_const μ s hs ξ]
      calc
        M (indicatorOperator μ s hs (Lp.const 2 μ ξ))=
            indicatorOperator μ s hs (M (Lp.const 2 μ ξ)) :=
          congrArg (fun B : Lp H 2 μ →L[ℂ] Lp H 2 μ => B (Lp.const 2 μ ξ))
            (operator_commutes_indicator μ T hm hb s hs).eq
        _=indicatorOperator μ s hs (Y (Lp.const 2 μ ξ)) := by rw [he]
        _=Y (indicatorOperator μ s hs (Lp.const 2 μ ξ)) :=
          congrArg (fun B : Lp H 2 μ →L[ℂ] Lp H 2 μ => B (Lp.const 2 μ ξ)) (hcomm s hs).eq.symm
    · intro f g hf hg hd hMf hMg
      simp only [map_add,hMf,hMg]
    · exact isClosed_eq M.continuous Y.continuous
  exact ⟨T,hm,hb,hM.symm⟩
end Kadison.Decomposable
end
end
end
end OAI
-- DecomposableAlgebra
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
lemma operator_eq_of_ae_apply (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (A : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (hA : ∀ f : Lp H 2 μ,A f =ᵐ[μ] fun a => T a (f a)) :
    A=operator μ T hm hb := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  exact (hA f).trans (operator_ae μ T hm hb f).symm
lemma add_measurable (T S : Ω → H →L[ℂ] H)
    (hT : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    (hS : ∀ ξ : H,AEStronglyMeasurable (fun a => S a ξ) μ) (ξ : H) :
    AEStronglyMeasurable (fun a => (T a+S a) ξ) μ := (hT ξ).add (hS ξ)
lemma sub_measurable (T S : Ω → H →L[ℂ] H)
    (hT : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    (hS : ∀ ξ : H,AEStronglyMeasurable (fun a => S a ξ) μ) (ξ : H) :
    AEStronglyMeasurable (fun a => (T a-S a) ξ) μ := (hT ξ).sub (hS ξ)
lemma mul_measurable (T S : Ω → H →L[ℂ] H)
    (hT : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    (hS : ∀ ξ : H,AEStronglyMeasurable (fun a => S a ξ) μ) (ξ : H) :
    AEStronglyMeasurable (fun a => (T a*S a) ξ) μ := measurable_apply μ T hT (hS ξ)
lemma sub_bound (T S : Ω → H →L[ℂ] H) {b c : ℝ}
    (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (hc : ∀ᵐ a ∂μ,‖S a‖≤c) :
    ∀ᵐ a ∂μ,‖T a-S a‖≤b+c := by
  filter_upwards [hb,hc] with a ha hb
  exact (norm_sub_le _ _).trans (add_le_add ha hb)
lemma mul_bound (T S : Ω → H →L[ℂ] H) {b c : ℝ} (hb0 : 0≤b)
    (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (hc : ∀ᵐ a ∂μ,‖S a‖≤c) :
    ∀ᵐ a ∂μ,‖T a*S a‖≤b*c := by
  filter_upwards [hb,hc] with a ha hc
  exact (norm_mul_le _ _).trans (mul_le_mul ha hc (norm_nonneg _) hb0)
lemma operator_sub (T S : Ω → H →L[ℂ] H)
    (hT : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    (hS : ∀ ξ : H,AEStronglyMeasurable (fun a => S a ξ) μ)
    {b c : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (hc : ∀ᵐ a ∂μ,‖S a‖≤c) :
    operator μ T hT hb-operator μ S hS hc=
      operator μ (fun a => T a-S a) (sub_measurable μ T S hT hS) (sub_bound μ T S hb hc) := by
  apply operator_eq_of_ae_apply
  intro f
  filter_upwards [operator_ae μ T hT hb f,operator_ae μ S hS hc f,
    Lp.coeFn_sub (operator μ T hT hb f) (operator μ S hS hc f)] with a h1 h2 h3
  change (operator μ T hT hb f-operator μ S hS hc f) a=_
  rw [h3]
  exact congrArg₂ (·-·) h1 h2
lemma operator_mul (T S : Ω → H →L[ℂ] H)
    (hT : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    (hS : ∀ ξ : H,AEStronglyMeasurable (fun a => S a ξ) μ)
    {b c : ℝ} (hb0 : 0≤b) (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (hc : ∀ᵐ a ∂μ,‖S a‖≤c) :
    operator μ T hT hb*operator μ S hS hc=
      operator μ (fun a => T a*S a) (mul_measurable μ T S hT hS) (mul_bound μ T S hb0 hb hc) := by
  apply operator_eq_of_ae_apply
  intro f
  filter_upwards [operator_ae μ T hT hb (operator μ S hS hc f),operator_ae μ S hS hc f]
    with a ha hs
  change (operator μ T hT hb (operator μ S hS hc f)) a=_
  rw [ha,hs]
  rfl
end Kadison.Decomposable
end
end
end
end OAI
-- L2FiniteSum
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in
lemma memLp_vector (f : PiLp 2 (fun _ : ι => Lp H 2 μ)) :
    MemLp (fun a => WithLp.toLp 2 (fun i => f i a)) 2 μ := by
  have hm : MemLp (fun a i => f i a) 2 μ := memLp_pi_iff.mpr (fun i => Lp.memLp (f i))
  exact hm.continuousLinearMap_comp (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap
def assemble (f : PiLp 2 (fun _ : ι => Lp H 2 μ)) : Lp (PiLp 2 (fun _ : ι => H)) 2 μ :=
  (memLp_vector μ f).toLp _
omit [CompleteSpace H] in
lemma assemble_ae (f : PiLp 2 (fun _ : ι => Lp H 2 μ)) :
    assemble μ f =ᵐ[μ] fun a => WithLp.toLp 2 (fun i => f i a) := MemLp.coeFn_toLp _
omit [CompleteSpace H] in
lemma assemble_add (f g : PiLp 2 (fun _ : ι => Lp H 2 μ)) :
    assemble μ (f+g)=assemble μ f+assemble μ g := by
  apply Lp.ext
  have hv : ∀ᵐ a ∂μ,∀ i,(f i+g i) a=f i a+g i a := ae_all_iff.mpr (fun i => Lp.coeFn_add (f i) (g i))
  filter_upwards [assemble_ae μ (f+g),assemble_ae μ f,assemble_ae μ g,
    Lp.coeFn_add (assemble μ f) (assemble μ g),hv] with a h1 h2 h3 h4 ha
  rw [h1,h4]
  change _=assemble μ f a+assemble μ g a
  rw [h2,h3]
  ext i
  exact ha i
omit [CompleteSpace H] in
lemma assemble_smul (c : ℂ) (f : PiLp 2 (fun _ : ι => Lp H 2 μ)) :
    assemble μ (c • f)=c • assemble μ f := by
  apply Lp.ext
  have hv : ∀ᵐ a ∂μ,∀ i,(c • f i) a=c • (f i a) := ae_all_iff.mpr (fun i => Lp.coeFn_smul c (f i))
  filter_upwards [assemble_ae μ (c • f),assemble_ae μ f,Lp.coeFn_smul c (assemble μ f),hv]
    with a h1 h2 h3 ha
  rw [h1,h3]
  change _=c • (assemble μ f a)
  rw [h2]
  ext i
  exact ha i
omit [CompleteSpace H] in
lemma assemble_norm (f : PiLp 2 (fun _ : ι => Lp H 2 μ)) : ‖assemble μ f‖=‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [l2_norm_sq,PiLp.norm_sq_eq_of_L2]
  calc
    _=(∫ a,∑ i,‖f i a‖^2 ∂μ) := by
      apply integral_congr_ae
      filter_upwards [assemble_ae μ f] with a ha
      rw [ha,PiLp.norm_sq_eq_of_L2]
    _=∑ i,∫ a,‖f i a‖^2 ∂μ := integral_finsetSum _ (fun i _ =>
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (f i))).mp (Lp.memLp (f i)))
    _=_ := by congr 1; ext i; exact (l2_norm_sq μ (f i)).symm
def assembleIsometry : PiLp 2 (fun _ : ι => Lp H 2 μ) →ₗᵢ[ℂ] Lp (PiLp 2 (fun _ : ι => H)) 2 μ where
  toFun := assemble μ
  map_add' := assemble_add μ
  map_smul' := assemble_smul μ
  norm_map' := assemble_norm μ
omit [CompleteSpace H] in
lemma assemble_surjective : Function.Surjective (assembleIsometry (H:=H) (ι:=ι) μ) := by
  intro f
  let g : PiLp 2 (fun _ : ι => Lp H 2 μ) :=
    WithLp.toLp 2 (fun i => (PiLp.proj 2 (fun _ : ι => H) i : PiLp 2 (fun _ : ι => H) →L[ℂ] H).compLp f)
  refine ⟨g,?_⟩
  apply Lp.ext
  have hg : ∀ᵐ a ∂μ,∀ i,g i a=f a i := ae_all_iff.mpr (fun i => ContinuousLinearMap.coeFn_compLp _ _)
  filter_upwards [assemble_ae μ g,hg] with a ha hb
  change assemble μ g a=f a
  rw [ha]
  ext i
  exact hb i
def finiteSumEquiv : PiLp 2 (fun _ : ι => Lp H 2 μ) ≃ₗᵢ[ℂ] Lp (PiLp 2 (fun _ : ι => H)) 2 μ :=
  LinearIsometryEquiv.ofSurjective (assembleIsometry μ) (assemble_surjective μ)
end Kadison.Decomposable
end
end
end
end OAI
-- DiagonalField
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in
lemma diagonal_field_measurable (h : ℕ) (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
    (ξ : PiLp 2 (fun _ : Fin h => H)) :
    AEStronglyMeasurable (fun a => diagonalAmplification h (T a) ξ) μ := by
  classical
  have eqn (a) : diagonalAmplification h (T a) ξ=
      ∑ i,OperatorAmplification.single (Fin h) i (T a (ξ i)) := by
    ext i
    simp [diagonalAmplification_apply,OperatorAmplification.single_apply]
  simp_rw [eqn]
  exact Finset.aestronglyMeasurable_fun_sum _ (fun i _ =>
    (OperatorAmplification.single (Fin h) i).continuous.comp_aestronglyMeasurable (hm (ξ i)))
omit [CompleteSpace H] in
lemma diagonal_field_bound (h : ℕ) (T : Ω → H →L[ℂ] H)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) :
    ∀ᵐ a ∂μ,‖diagonalAmplification h (T a)‖≤b := by
  filter_upwards [hb] with a ha
  exact (diagonalAmplification_norm_le h (T a)).trans ha
omit [CompleteSpace H] in
lemma assemble_diagonal_ae (h : ℕ) (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b)
    (f : PiLp 2 (fun _ : Fin h => Lp H 2 μ)) :
    assemble μ (diagonalAmplification h (operator μ T hm hb) f)=ᵐ[μ]
    fun a => diagonalAmplification h (T a) (assemble μ f a) := by
  have he : ∀ᵐ a ∂μ,∀ i,operator μ T hm hb (f i) a=T a (f i a) :=
    ae_all_iff.mpr (fun i => operator_ae μ _ _ _ (f i))
  filter_upwards [assemble_ae μ (diagonalAmplification h (operator μ T hm hb) f),
    assemble_ae μ f,he] with a ha hf he
  rw [ha,hf]
  ext i
  exact he i
lemma diagonal_conjugate (h : ℕ) (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) :
    (finiteSumEquiv μ).conjStarAlgEquiv (diagonalAmplification h (operator μ T hm hb))=
    operator μ (fun a => diagonalAmplification h (T a))
      (diagonal_field_measurable μ h T hm) (diagonal_field_bound μ h T hb) := by
  apply operator_eq_of_ae_apply
  intro f
  have hh := assemble_diagonal_ae μ h T hm hb ((finiteSumEquiv μ).symm f)
  change (assemble μ (diagonalAmplification h (operator μ T hm hb)
    ((finiteSumEquiv μ).symm f))) =ᵐ[μ] _
  convert hh using 1
  rw [show assemble μ ((finiteSumEquiv μ).symm f)=f from (finiteSumEquiv μ).apply_symm_apply f]
end Kadison.Decomposable
end
end
end
end OAI
-- FiberCommutator
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in
lemma commutator_measurable (T S : Ω → H →L[ℂ] H)
    (hT : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    (hS : ∀ ξ : H,AEStronglyMeasurable (fun a => S a ξ) μ) (ξ : H) :
    AEStronglyMeasurable (fun a => (T a*S a-S a*T a) ξ) μ :=
  (mul_measurable μ T S hT hS ξ).sub (mul_measurable μ S T hS hT ξ)
omit [CompleteSpace H] in
lemma commutator_field_bound (T S : Ω → H →L[ℂ] H) {b c : ℝ} (hb0 : 0≤b) (hc0 : 0≤c)
    (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (hc : ∀ᵐ a ∂μ,‖S a‖≤c) :
    ∀ᵐ a ∂μ,‖T a*S a-S a*T a‖≤2*b*c := by
  filter_upwards [mul_bound μ T S hb0 hb hc,mul_bound μ S T hc0 hc hb] with a h1 h2
  exact (norm_sub_le _ _).trans (by nlinarith)
omit [CompleteSpace H] in
lemma operator_commutator (T S : Ω → H →L[ℂ] H)
    (hT : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    (hS : ∀ ξ : H,AEStronglyMeasurable (fun a => S a ξ) μ)
    {b c : ℝ} (hb0 : 0≤b) (hc0 : 0≤c)
    (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (hc : ∀ᵐ a ∂μ,‖S a‖≤c) :
    operator μ T hT hb*operator μ S hS hc-operator μ S hS hc*operator μ T hT hb=
    operator μ (fun a => T a*S a-S a*T a) (commutator_measurable μ T S hT hS)
      (commutator_field_bound μ T S hb0 hc0 hb hc) := by
  apply operator_eq_of_ae_apply
  intro f
  filter_upwards [operator_ae μ T hT hb (operator μ S hS hc f),
    operator_ae μ S hS hc (operator μ T hT hb f),operator_ae μ T hT hb f,
    operator_ae μ S hS hc f,
    Lp.coeFn_sub (operator μ T hT hb (operator μ S hS hc f))
      (operator μ S hS hc (operator μ T hT hb f))] with a h1 h2 h3 h4 h5
  change (operator μ T hT hb (operator μ S hS hc f)-operator μ S hS hc (operator μ T hT hb f)) a=_
  rw [h5]
  change operator μ T hT hb (operator μ S hS hc f) a-
    operator μ S hS hc (operator μ T hT hb f) a=_
  rw [h1,h2,h3,h4]
  rfl
variable [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H]
omit [CompleteSpace H] in
lemma commutator_ae_bound (T S : Ω → H →L[ℂ] H)
    (hT : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    (hS : ∀ ξ : H,AEStronglyMeasurable (fun a => S a ξ) μ)
    {b c d : ℝ} (hb0 : 0≤b) (hc0 : 0≤c) (hd : 0≤d)
    (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (hc : ∀ᵐ a ∂μ,‖S a‖≤c)
    (hn : ‖operator μ T hT hb*operator μ S hS hc-operator μ S hS hc*operator μ T hT hb‖≤d) :
    ∀ᵐ a ∂μ,‖T a*S a-S a*T a‖≤d := by
  rw [operator_commutator μ T S hT hS hb0 hc0 hb hc] at hn
  exact (operator_norm_le_iff_ae μ _ _ _ hd).mp hn
theorem seminorm_ae_le (P : VonNeumannAlgebra (Lp H 2 μ)) (Q : Ω → VonNeumannAlgebra H)
    (T : Ω → H →L[ℂ] H)
    (hT : ∀ ξ : H,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b : ℝ} (hb0 : 0≤b) (hb : ∀ᵐ a ∂μ,‖T a‖≤b)
    (c : ℕ → Ω → H →L[ℂ] H)
    (hm : ∀ n ξ,AEStronglyMeasurable (fun a => c n a ξ) μ)
    (hc : ∀ n,∀ᵐ a ∂μ,‖c n a‖≤1)
    (hmem : ∀ n,operator μ (c n) (hm n) (hc n)∈P)
    (hdense : ∀ᵐ a ∂μ,∀ A : H →L[ℂ] H,A∈Q a → ‖A‖≤1 →
      ∃ k : ℕ → ℕ,∀ ξ,Tendsto (fun n => c (k n) a ξ) atTop (𝓝 (A ξ))) :
    ∀ᵐ a ∂μ,commutatorSeminorm (Q a) (T a)≤commutatorSeminorm P (operator μ T hT hb) := by
  let d := commutatorSeminorm P (operator μ T hT hb)
  have hd : 0≤d := commutatorSeminorm_nonneg P _
  have ht (n : ℕ) : ∀ᵐ a ∂μ,‖T a*c n a-c n a*T a‖≤d := by
    apply commutator_ae_bound μ T (c n) hT (hm n) hb0 (by norm_num) hd hb (hc n)
    exact commutator_bound_unitball P _ (hmem n)
      (operator_norm_le μ (c n) (hm n) (hc n) (by norm_num) (hc n))
  filter_upwards [ae_all_iff.mpr ht,hdense] with a ha hda
  apply commutatorSeminorm_le
  intro A hA hnA
  obtain ⟨k,hk⟩ := hda A hA hnA
  apply StrongContractionLimit.norm_le_of_strong (l:=atTop) (fun n => T a*c (k n) a-c (k n) a*T a) _ _ hd
    (Eventually.of_forall (fun n => ha (k n)))
  intro ξ
  exact ((T a).continuous.tendsto (A ξ) |>.comp (hk ξ)).sub (hk (T a ξ))
end Kadison.Decomposable
end
end
end
end OAI
-- MatrixField
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma vector_norm_le_sum {ι : Type*} [Fintype ι] (v : PiLp 2 (fun _ : ι => H)) :
    ‖v‖≤∑ i,‖v i‖ := by
  classical
  have he : ∑ i,PiLp.single 2 i (v i)=v := by ext i; simp
  rw [←he]
  convert norm_sum_le (Finset.univ) (fun i => PiLp.single 2 i (v i)) using 1
  simp only [PiLp.norm_single]
  rw [he]
omit [CompleteSpace H] in
lemma matrix_norm_le_sum (h : ℕ) (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H)) :
    ‖matrixOperator h X‖≤∑ i,∑ j,‖X i j‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  calc
    ‖matrixOperator h X x‖≤∑ i,‖matrixOperator h X x i‖ := vector_norm_le_sum _
    _≤∑ i,∑ j,‖X i j‖*‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [matrixOperator_apply]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      exact ((X i j).le_opNorm (x j)).trans
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _))
    _=(∑ i,∑ j,‖X i j‖)*‖x‖ := by simp only [Finset.sum_mul]
omit [CompleteSpace H] in
lemma matrix_field_measurable (h : ℕ) (X : Fin h → Fin h → Ω → H →L[ℂ] H)
    (hm : ∀ i j ξ,AEStronglyMeasurable (fun a => X i j a ξ) μ)
    (ξ : PiLp 2 (fun _ : Fin h => H)) :
    AEStronglyMeasurable (fun a => matrixOperator h (fun i j => X i j a) ξ) μ := by
  classical
  have eqn (a) : matrixOperator h (fun i j => X i j a) ξ=
      ∑ i,OperatorAmplification.single (Fin h) i (∑ j,X i j a (ξ j)) := by
    ext i
    erw [matrixOperator_apply]
    simp [OperatorAmplification.single_apply]
  simp_rw [eqn]
  apply Finset.aestronglyMeasurable_fun_sum
  intro i _
  exact (OperatorAmplification.single (Fin h) i).continuous.comp_aestronglyMeasurable
    (Finset.aestronglyMeasurable_fun_sum _ (fun j _ => hm i j (ξ j)))
omit [CompleteSpace H] in
lemma matrix_field_bound (h : ℕ) (X : Fin h → Fin h → Ω → H →L[ℂ] H)
    {b : Fin h → Fin h → ℝ} (hb : ∀ i j,∀ᵐ a ∂μ,‖X i j a‖≤b i j) :
    ∀ᵐ a ∂μ,‖matrixOperator h (fun i j => X i j a)‖≤∑ i,∑ j,b i j := by
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hb i))] with a ha
  exact (matrix_norm_le_sum h _).trans (Finset.sum_le_sum (fun i _ =>
    Finset.sum_le_sum (fun j _ => ha i j)))
omit [CompleteSpace H] in
lemma assemble_matrix_ae (h : ℕ) (X : Fin h → Fin h → Ω → H →L[ℂ] H)
    (hm : ∀ i j ξ,AEStronglyMeasurable (fun a => X i j a ξ) μ)
    {b : Fin h → Fin h → ℝ} (hb : ∀ i j,∀ᵐ a ∂μ,‖X i j a‖≤b i j)
    (f : PiLp 2 (fun _ : Fin h => Lp H 2 μ)) :
    assemble μ (matrixOperator h (fun i j => operator μ (X i j) (hm i j) (hb i j)) f)=ᵐ[μ]
    fun a => matrixOperator h (fun i j => X i j a) (assemble μ f a) := by
  have he : ∀ᵐ a ∂μ,∀ i j,operator μ (X i j) (hm i j) (hb i j) (f j) a=X i j a (f j a) :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => operator_ae μ _ _ _ (f j)))
  have hs : ∀ᵐ a ∂μ,∀ i,(∑ j,operator μ (X i j) (hm i j) (hb i j) (f j)) a=
      ∑ j,operator μ (X i j) (hm i j) (hb i j) (f j) a :=
    ae_all_iff.mpr (fun i => Lp.coeFn_fun_finsetSum _ _)
  filter_upwards [assemble_ae μ (matrixOperator h (fun i j => operator μ (X i j) (hm i j) (hb i j)) f),
    assemble_ae μ f,he,hs] with a ha hf he hs
  rw [ha,hf]
  ext i
  change (matrixOperator h (fun i j => operator μ (X i j) (hm i j) (hb i j)) f i) a=
    matrixOperator h (fun i j => X i j a) (WithLp.toLp 2 (fun i => f i a)) i
  erw [matrixOperator_apply,matrixOperator_apply]
  rw [hs i]
  exact Finset.sum_congr rfl (fun j _ => he i j)
lemma matrix_conjugate (h : ℕ) (X : Fin h → Fin h → Ω → H →L[ℂ] H)
    (hm : ∀ i j ξ,AEStronglyMeasurable (fun a => X i j a ξ) μ)
    {b : Fin h → Fin h → ℝ} (hb : ∀ i j,∀ᵐ a ∂μ,‖X i j a‖≤b i j) :
    (finiteSumEquiv μ).conjStarAlgEquiv
      (matrixOperator h (fun i j => operator μ (X i j) (hm i j) (hb i j)))=
    operator μ (fun a => matrixOperator h (fun i j => X i j a))
      (matrix_field_measurable μ h X hm) (matrix_field_bound μ h X hb) := by
  apply operator_eq_of_ae_apply
  intro f
  have hh := assemble_matrix_ae μ h X hm hb ((finiteSumEquiv μ).symm f)
  change (assemble μ (matrixOperator h (fun i j => operator μ (X i j) (hm i j) (hb i j))
    ((finiteSumEquiv μ).symm f))) =ᵐ[μ] _
  convert hh using 1
  rw [show assemble μ ((finiteSumEquiv μ).symm f)=f from (finiteSumEquiv μ).apply_symm_apply f]
end Kadison.Decomposable
end
end
end
end OAI
-- AtomicDecomposition
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology BigOperators
open Filter
universe u
namespace Kadison.AtomicFactor
open PartialIsometryOrder
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
structure Decomposition (M : VonNeumannAlgebra H) (p : H →L[ℂ] H) where
  I : Type u
  v : I → H →L[ℂ] H
  mem : ∀ i,v i∈M
  initial : ∀ i,star (v i)*v i=p
  cross : ∀ i j,i≠j → star (v i)*v j=0
  source : ∀ i,v i*p=v i
  strong : ∀ x : H,Tendsto (fun s : Finset I => (∑ i∈s,v i*star (v i)) x) atTop (𝓝 x)
theorem exists_decomposition (M : VonNeumannAlgebra H) (hM : FactorCorner.IsFactor M)
    {p : H →L[ℂ] H} (hp : IsMinimalProjection M p) : Nonempty (Decomposition M p) := by
  classical
  obtain ⟨S,hS⟩ := exists_maximal_orthogonalLinks M p 1
  let T : Set (Link M p 1) := {v | v∈S ∧ v.val≠0}
  have hTS : T⊆S := fun _ h => h.1
  have hT : OrthogonalLinks M p 1 T := fun _ hv _ hw hne => hS.1 (hTS hv) (hTS hw) hne
  have hspaces : familySpace M p 1 T=familySpace M p 1 S := by
    apply le_antisymm
    · apply Submodule.topologicalClosure_mono
      apply Submodule.span_mono
      rintro x ⟨v,hv,ξ,rfl⟩
      exact ⟨v,hTS hv,ξ,rfl⟩
    · apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rintro x ⟨v,hv,ξ,rfl⟩
        change v.val ξ∈familySpace M p 1 T
        by_cases hz : v.val=0
        · rw [hz]
          exact (familySpace M p 1 T).zero_mem
        · exact familySpace_generator M p 1 T ⟨hv,hz⟩ ξ
      · exact Submodule.isClosed_topologicalClosure _
  have hspan : (familySpace M p 1 T).starProjection=1 := by
    have he : (familySpace M p 1 T).starProjection=(familySpace M p 1 S).starProjection := by
      congr 1
    rw [he]
    exact maximal_family_spans M p 1 hM hp.1 M.one_mem hp.2.1 (IsStarProjection.one _) hp.2.2.1 S hS
  refine ⟨⟨T,fun i => i.val.val,fun i => i.val.mem,?_,?_,?_,?_⟩⟩
  · intro i
    rcases hp.2.2.2 i.val.initial (M.mul_mem (M.star_mem' i.val.mem) i.val.mem)
      i.val.initial_projection i.val.source_le with hz|hz
    · have he := i.val.mul_initial
      rw [hz,mul_zero] at he
      exact (i.property.2 he.symm).elim
    · exact hz
  · intro i j hne
    exact family_cross M p 1 T hT hne
  · intro i
    exact i.val.mul_source hp.2.1
  · intro x
    simpa only [finiteProjection,Link.final,one_apply_eq_self] using
      finiteProjection_tendsto M p 1 T hT (IsStarProjection.one _) hspan x
end Kadison.AtomicFactor
end
end
end
end OAI
-- AtomicCoefficients
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology BigOperators
open Filter
namespace Kadison.AtomicFactor.Decomposition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H} {p : H →L[ℂ] H} (D : Decomposition M p)
def support (s : Finset D.I) : H →L[ℂ] H := ∑ i∈s,D.v i*star (D.v i)
lemma support_mem (s : Finset D.I) : D.support s∈M :=
  M.sum_mem (fun i _ => M.mul_mem (D.mem i) (M.star_mem' (D.mem i)))
lemma support_projection (s : Finset D.I) : IsStarProjection (D.support s) := by
  classical
  constructor
  · change D.support s*D.support s=D.support s
    rw [support,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i hi]
    · calc
        _=(D.v i*(star (D.v i)*D.v i))*star (D.v i) := by noncomm_ring
        _=D.v i*star (D.v i) := by rw [D.initial,D.source]
    · intro j hj hne
      calc
        _=(D.v i*(star (D.v i)*D.v j))*star (D.v j) := by noncomm_ring
        _=0 := by rw [D.cross i j hne.symm,mul_zero,zero_mul]
  · change star (D.support s)=D.support s
    rw [support,star_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [star_mul,star_star]
lemma support_norm_le (s : Finset D.I) : ‖D.support s‖≤1 :=
  (D.support_projection s).norm_le _
lemma support_tendsto (x : H) : Tendsto (fun s : Finset D.I => D.support s x) atTop (𝓝 x) :=
  D.strong x
lemma eq_zero_of_coefficients_zero {a : H →L[ℂ] H}
    (ha : ∀ i j,star (D.v i)*a*D.v j=0) : a=0 := by
  have hleft (i : D.I) : star (D.v i)*a=0 := by
    ext x
    have he (s : Finset D.I) : (star (D.v i)*a) (D.support s x)=0 := by
      have ht : (star (D.v i)*a)*D.support s=0 := by
        rw [support,Finset.mul_sum]
        apply Finset.sum_eq_zero
        intro j hj
        rw [←mul_assoc,ha i j,zero_mul]
      exact congrArg (fun T : H →L[ℂ] H => T x) ht
    exact tendsto_nhds_unique
      (((star (D.v i)*a).continuous.tendsto x).comp (D.support_tendsto x))
      (by simpa only [Function.comp_def,he,zero_apply] using (tendsto_const_nhds : Tendsto (fun _ : Finset D.I => (0:H)) atTop (𝓝 0)))
  ext x
  have he (s : Finset D.I) : D.support s (a x)=0 := by
    have ht : D.support s*a=0 := by
      rw [support,Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro i hi
      rw [mul_assoc,hleft i,mul_zero]
    exact congrArg (fun T : H →L[ℂ] H => T x) ht
  exact tendsto_nhds_unique (D.support_tendsto (a x))
    (by simpa only [Function.comp_def,he,zero_apply] using (tendsto_const_nhds : Tendsto (fun _ : Finset D.I => (0:H)) atTop (𝓝 0)))
lemma eq_of_coefficients_eq {a b : H →L[ℂ] H}
    (h : ∀ i j,star (D.v i)*a*D.v j=star (D.v i)*b*D.v j) : a=b := by
  apply sub_eq_zero.mp
  apply D.eq_zero_of_coefficients_zero
  intro i j
  rw [mul_sub,sub_mul,h i j,sub_self]
end Kadison.AtomicFactor.Decomposition
end
end
end
end OAI
-- AtomicFinite
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.AtomicFactor.Decomposition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H} {p : H →L[ℂ] H} (D : Decomposition M p)
theorem finite_dimensional [Finite D.I] (hp : IsMinimalProjection M p) :
    FiniteDimensional ℂ M := by
  classical
  let := Fintype.ofFinite D.I
  let K : Submodule ℂ (H →L[ℂ] H) := Submodule.span ℂ {p}
  have hcoeff (a : M) (ij : D.I×D.I) : star (D.v ij.1)*(a:H →L[ℂ] H)*D.v ij.2∈K := by
    have hpa : p*star (D.v ij.1)=star (D.v ij.1) := by
      simpa only [star_mul,hp.2.1.isSelfAdjoint.star_eq] using congrArg star (D.source ij.1)
    obtain ⟨z,hz⟩ := corner_scalar M hp
      (M.mul_mem (M.mul_mem (M.star_mem' (D.mem ij.1)) a.property) (D.mem ij.2))
      (by rw [←mul_assoc,←mul_assoc,hpa])
      (by rw [mul_assoc,D.source])
    rw [hz]
    exact K.smul_mem z (Submodule.subset_span (Set.mem_singleton p))
  let L : M →ₗ[ℂ] ((D.I×D.I) → K) :=
    { toFun := fun a ij => ⟨star (D.v ij.1)*(a:H →L[ℂ] H)*D.v ij.2,hcoeff a ij⟩
      map_add' := by
        intro a b
        funext ij
        apply Subtype.ext
        change star (D.v ij.1)*((a:H →L[ℂ] H)+(b:H →L[ℂ] H))*D.v ij.2=
          star (D.v ij.1)*(a:H →L[ℂ] H)*D.v ij.2+star (D.v ij.1)*(b:H →L[ℂ] H)*D.v ij.2
        rw [mul_add,add_mul]
      map_smul' := by
        intro c a
        funext ij
        apply Subtype.ext
        change star (D.v ij.1)*(c • (a:H →L[ℂ] H))*D.v ij.2=
          c • (star (D.v ij.1)*(a:H →L[ℂ] H)*D.v ij.2)
        rw [mul_smul_comm,smul_mul_assoc] }
  apply FiniteDimensional.of_injective L
  intro a b hab
  apply Subtype.ext
  apply D.eq_of_coefficients_eq
  intro i j
  exact congrArg (fun f : (D.I×D.I) → K => ((f (i,j)):H →L[ℂ] H)) hab
end Kadison.AtomicFactor.Decomposition
end
end
end
end OAI
-- AtomicShift
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology BigOperators
open Filter
namespace Kadison.AtomicFactor.Decomposition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H} {p : H →L[ℂ] H} (D : Decomposition M p)
def finiteShift (f : D.I → D.I) (s : Finset D.I) : H →L[ℂ] H :=
  ∑ i∈s,D.v (f i)*star (D.v i)
lemma finiteShift_star_mul (f : D.I → D.I) (hf : Function.Injective f) (s : Finset D.I) :
    star (D.finiteShift f s)*D.finiteShift f s=D.support s := by
  classical
  rw [finiteShift,star_sum,Finset.sum_mul,support]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i hi]
  · simp only [star_mul,star_star]
    calc
      _=(D.v i*(star (D.v (f i))*D.v (f i)))*star (D.v i) := by noncomm_ring
      _=D.v i*star (D.v i) := by rw [D.initial,D.source]
  · intro j hj hne
    simp only [star_mul,star_star]
    calc
      _=(D.v i*(star (D.v (f i))*D.v (f j)))*star (D.v j) := by noncomm_ring
      _=0 := by rw [D.cross (f i) (f j) (fun h => hne (hf h).symm),mul_zero,zero_mul]
lemma finiteShift_norm_le (f : D.I → D.I) (hf : Function.Injective f) (s : Finset D.I) :
    ‖D.finiteShift f s‖≤1 := by
  have he := D.support_norm_le s
  rw [←D.finiteShift_star_mul f hf s,CStarRing.norm_star_mul_self] at he
  nlinarith [norm_nonneg (D.finiteShift f s)]
lemma finiteShift_mul_val (f : D.I → D.I) (s : Finset D.I) {i : D.I} (hi : i∈s) :
    D.finiteShift f s*D.v i=D.v (f i) := by
  classical
  rw [finiteShift,Finset.sum_mul,Finset.sum_eq_single_of_mem i hi,mul_assoc,D.initial,D.source]
  intro j hj hne
  rw [mul_assoc,D.cross j i hne,mul_zero]
theorem exists_shift (f : D.I → D.I) (hf : Function.Injective f) :
    ∃ W : H →L[ℂ] H,W∈M ∧ ∀ i,W*D.v i=D.v (f i) := by
  classical
  let ω : Ultrafilter (Finset D.I) := Ultrafilter.of atTop
  have hω : (ω : Filter (Finset D.I))≤atTop := Ultrafilter.of_le _
  obtain ⟨W,hW,hlim⟩ := WeakOperatorLimit.exists_ultralimit ω (D.finiteShift f) 1
    (by norm_num) (D.finiteShift_norm_le f hf)
  have hWM : W∈M := WeakOperatorLimit.mem_vonNeumann hlim M
    (Eventually.of_forall fun s => M.sum_mem (fun i _ => M.mul_mem (D.mem (f i)) (M.star_mem' (D.mem i))))
  refine ⟨W,hWM,?_⟩
  intro i
  ext x
  apply ext_inner_right ℂ
  intro y
  apply tendsto_nhds_unique (hlim (D.v i x) y)
  apply tendsto_const_nhds.congr'
  filter_upwards [hω (eventually_ge_atTop ({i}:Finset D.I))] with s hs
  have he := D.finiteShift_mul_val f s (i:=i) (hs (Finset.mem_singleton_self i))
  exact congrArg (fun T : H →L[ℂ] H => inner ℂ (T x) y) he.symm
lemma shift_isometry (f : D.I → D.I) (hf : Function.Injective f)
    {W : H →L[ℂ] H} (hW : ∀ i,W*D.v i=D.v (f i)) : star W*W=1 := by
  apply D.eq_of_coefficients_eq
  intro i j
  calc
    star (D.v i)*(star W*W)*D.v j=star (W*D.v i)*(W*D.v j) := by
      rw [star_mul]; noncomm_ring
    _=star (D.v (f i))*D.v (f j) := by rw [hW i,hW j]
    _=star (D.v i)*D.v j := by
      by_cases hij : i=j
      · subst j; rw [D.initial,D.initial]
      · rw [D.cross i j hij,D.cross (f i) (f j) (fun h => hij (hf h))]
    _=star (D.v i)*1*D.v j := by rw [mul_one]
lemma shifts_orthogonal (f g : D.I → D.I) (hfg : ∀ i j,f i≠g j)
    {W V : H →L[ℂ] H} (hW : ∀ i,W*D.v i=D.v (f i))
    (hV : ∀ i,V*D.v i=D.v (g i)) : star W*V=0 := by
  apply D.eq_zero_of_coefficients_zero
  intro i j
  calc
    _=star (W*D.v i)*(V*D.v j) := by rw [star_mul]; noncomm_ring
    _=star (D.v (f i))*D.v (g j) := by rw [hW i,hV j]
    _=0 := D.cross _ _ (hfg i j)
end Kadison.AtomicFactor.Decomposition
end
end
end
end OAI
-- AtomicInfinite
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison.AtomicFactor.Decomposition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H} {p : H →L[ℂ] H} (D : Decomposition M p)
theorem two_isometries [Infinite D.I] :
    ∃ s t : M,star s*s=1 ∧ star t*t=1 ∧ star s*t=0 := by
  classical
  obtain ⟨e⟩ : Nonempty (D.I ≃ D.I×Bool) := by
    apply Cardinal.eq.mp
    rw [Cardinal.mk_prod,Cardinal.mk_bool]
    simpa using (Cardinal.mul_eq_left (Cardinal.aleph0_le_mk D.I)
      ((Cardinal.natCast_le_aleph0 (n:=2)).trans (Cardinal.aleph0_le_mk D.I)) (by norm_num)).symm
  let f : D.I → D.I := fun i => e.symm (i,false)
  let g : D.I → D.I := fun i => e.symm (i,true)
  have hf : Function.Injective f := by
    intro i j h
    exact congrArg Prod.fst (e.symm.injective h)
  have hg : Function.Injective g := by
    intro i j h
    exact congrArg Prod.fst (e.symm.injective h)
  have hfg : ∀ i j,f i≠g j := by
    intro i j h
    have he := congrArg Prod.snd (e.symm.injective h)
    exact Bool.false_ne_true he
  obtain ⟨W,hWM,hW⟩ := D.exists_shift f hf
  obtain ⟨V,hVM,hV⟩ := D.exists_shift g hg
  refine ⟨⟨W,hWM⟩,⟨V,hVM⟩,?_,?_,?_⟩
  · apply Subtype.ext
    exact D.shift_isometry f hf hW
  · apply Subtype.ext
    exact D.shift_isometry g hg hV
  · apply Subtype.ext
    exact D.shifts_orthogonal f g hfg hW hV
end Kadison.AtomicFactor.Decomposition
end
end
end
end OAI
-- FiniteDimensionalMain
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace
universe u
namespace Kadison
variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
theorem uniform_commutator_finiteDimensional
    (P : VonNeumannAlgebra K) [FiniteDimensional ℂ P]
    (Y : K →L[ℂ] K) (h : ℕ)
    (X : Matrix (Fin h) (Fin h) (K →L[ℂ] K)) (hX : ∀ i j,X i j∈P) :
    ‖diagonalAmplification h Y*matrixOperator h X-matrixOperator h X*diagonalAmplification h Y‖ ≤
      2*commutatorSeminorm P Y*‖matrixOperator h X‖ := by
  obtain ⟨Y₀,hcomm,hnear⟩ := finiteDimensional_commutant_approximation P Y
  exact matrix_commutator_bound_of_commutant_approximation P Y Y₀ hnear hcomm h X hX
end Kadison
end
end
end
end OAI
-- ProperlyInfinite
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace BigOperators
universe u
namespace Kadison
variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
lemma commutatorSeminorm_star_le (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) :
    commutatorSeminorm P (star Y) ≤ commutatorSeminorm P Y := by
  apply csSup_le
  · exact ⟨0,0,zero_mem P,by simp,by simp⟩
  rintro r ⟨a,ha,hn,rfl⟩
  have hb := commutator_bound_unitball P Y (star_mem ha) (by simpa using hn)
  calc
    ‖star Y*a-a*star Y‖ = ‖star (star Y*a-a*star Y)‖ := (norm_star _).symm
    _ = ‖star a*Y-Y*star a‖ := by rw [star_sub,star_mul,star_mul,star_star]
    _ = ‖Y*star a-star a*Y‖ := norm_sub_rev _ _
    _ ≤ _ := hb
@[simp] lemma commutatorSeminorm_star (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) :
    commutatorSeminorm P (star Y)=commutatorSeminorm P Y :=
  le_antisymm (commutatorSeminorm_star_le P Y)
    (by simpa using commutatorSeminorm_star_le P (star Y))
def operatorColumn (h : ℕ) (a : Fin h → (K →L[ℂ] K)) :
    K →L[ℂ] PiLp 2 (fun _ : Fin h => K) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin h => K)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi a)
def operatorRow (h : ℕ) (a : Fin h → (K →L[ℂ] K)) :
    PiLp 2 (fun _ : Fin h => K) →L[ℂ] K :=
  ∑ i, (a i).comp (PiLp.proj 2 (fun _ : Fin h => K) i)
omit [CompleteSpace K] in
@[simp] lemma operatorColumn_apply (h : ℕ) (a : Fin h → (K →L[ℂ] K)) (x : K) (i : Fin h) :
    operatorColumn h a x i=a i x := by simp [operatorColumn]
omit [CompleteSpace K] in
@[simp] lemma operatorRow_apply (h : ℕ) (a : Fin h → (K →L[ℂ] K))
    (x : PiLp 2 (fun _ : Fin h => K)) : operatorRow h a x=∑ i,a i (x i) := by
  simp [operatorRow]
lemma operatorRow_adjoint (h : ℕ) (a : Fin h → (K →L[ℂ] K)) :
    (operatorRow h a).adjoint=operatorColumn h (fun i => (a i).adjoint) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp only [PiLp.inner_apply,operatorColumn_apply,operatorRow_apply,inner_sum,
    ContinuousLinearMap.adjoint_inner_left]
lemma commutator_column_bound (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K)
    (h : ℕ) (a : Fin h → P) (ha : CyclicColumns.columnNorm a≤1) :
    ‖operatorColumn h (fun i => Y*(a i : K →L[ℂ] K)-(a i : K →L[ℂ] K)*Y)‖ ≤
      4*commutatorSeminorm P Y := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [commutatorSeminorm_nonneg P Y])
  intro ξ
  let : StarOrderedRing P.toStarSubalgebra := VonNeumannCStar.starOrderedRing P
  have hb := RectangularColumn.column_bound P.toStarSubalgebra.subtype P.toStarSubalgebra.subtype
    (innerDerivation P Y) (innerDerivation_mul P Y) a ξ
  have he : operatorColumn h (fun i => Y*(a i : K →L[ℂ] K)-(a i : K →L[ℂ] K)*Y) ξ =
      WithLp.toLp 2 (fun i => innerDerivation P Y (a i) ξ) := by ext i; rfl
  rw [he]
  refine hb.trans ?_
  have hn := innerDerivation_norm_le P Y
  have hp := CyclicColumns.columnNorm_nonneg a
  have hm := (mul_le_mul hn ha hp (commutatorSeminorm_nonneg P Y)).trans_eq (mul_one _)
  calc
    (4*‖innerDerivation P Y‖)*CyclicColumns.columnNorm a*‖ξ‖ =
      4*(‖innerDerivation P Y‖*CyclicColumns.columnNorm a)*‖ξ‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (norm_nonneg ξ)
section Isometries
variable (P : VonNeumannAlgebra K) (h : ℕ) (v : Fin h → P)
  (hv : ∀ i j, star (v i)*v j=if i=j then 1 else 0)
include hv in
lemma isometry_range_sum_projection : IsStarProjection (∑ i,v i*star (v i)) := by
  refine ⟨?_,?_⟩
  · change (∑ i,v i*star (v i))*(∑ i,v i*star (v i))=∑ i,v i*star (v i)
    have he (i j : Fin h) : v i*star (v i)*(v j*star (v j))=
        if i=j then v i*star (v i) else 0 := by
      rw [show v i*star (v i)*(v j*star (v j))=v i*(star (v i)*v j)*star (v j) by noncomm_ring,hv]
      split_ifs with he
      · subst j; simp
      · simp
    simp only [Finset.sum_mul,Finset.mul_sum,he]
    simp
  · change star (∑ i,v i*star (v i))=∑ i,v i*star (v i)
    simp only [star_sum,star_mul,star_star]
include hv in
lemma isometry_star_columnNorm_le : CyclicColumns.columnNorm (fun i => star (v i))≤1 := by
  have hn := IsStarProjection.norm_le _ (isometry_range_sum_projection P h v hv)
  have he := CyclicColumns.columnNorm_sq (fun i => star (v i))
  simp only [star_star] at he
  nlinarith [CyclicColumns.columnNorm_nonneg (fun i => star (v i))]
include hv in
lemma isometry_row_adjoint_comp :
    (operatorRow h (fun i => (v i : K →L[ℂ] K))).adjoint.comp
      (operatorRow h (fun i => (v i : K →L[ℂ] K)))=ContinuousLinearMap.id ℂ _ := by
  rw [operatorRow_adjoint]
  ext x i
  change (operatorColumn h (fun j => (v j : K →L[ℂ] K).adjoint)
    (operatorRow h (fun j => (v j : K →L[ℂ] K)) x)) i=x i
  rw [operatorColumn_apply,operatorRow_apply,map_sum]
  have he (j : Fin h) : (v i : K →L[ℂ] K).adjoint ((v j : K →L[ℂ] K) (x j))=
      if i=j then x j else 0 := by
    by_cases hij : i=j
    · subst j
      have hh : (v i : K →L[ℂ] K).adjoint.comp (v i : K →L[ℂ] K)=ContinuousLinearMap.id ℂ K :=
        congrArg (fun a : P => (a:K →L[ℂ] K)) (by simpa using hv i i)
      simpa using congrArg (fun T : K →L[ℂ] K => T (x i)) hh
    · have hh : (v i : K →L[ℂ] K).adjoint.comp (v j : K →L[ℂ] K)=0 :=
        congrArg (fun a : P => (a:K →L[ℂ] K)) (by simpa only [if_neg hij] using hv i j)
      simpa [hij] using congrArg (fun T : K →L[ℂ] K => T (x j)) hh
  simp only [he]
  simp
include hv in
lemma isometry_row_norm_le : ‖operatorRow h (fun i => (v i : K →L[ℂ] K))‖≤1 := by
  have he := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mpr
    (isometry_row_adjoint_comp P h v hv)
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [he x,one_mul]
end Isometries
end Kadison
end
end
end
end OAI
-- ProperlyInfiniteBound
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace BigOperators
open ContinuousLinearMap
universe u
namespace Kadison
variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
lemma isometry_column_error_eq (P : VonNeumannAlgebra K) (h : ℕ) (v : Fin h → P)
    (Y : K →L[ℂ] K) :
    (diagonalAmplification h Y).comp (operatorRow h (fun i => (v i : K →L[ℂ] K))).adjoint-
      (operatorRow h (fun i => (v i : K →L[ℂ] K))).adjoint.comp Y =
    operatorColumn h (fun i => Y*(star (v i) : K →L[ℂ] K)-(star (v i) : K →L[ℂ] K)*Y) := by
  rw [operatorRow_adjoint]
  ext x i
  change (diagonalAmplification h Y
    (operatorColumn h (fun i => (v i : K →L[ℂ] K).adjoint) x)) i-
      (operatorColumn h (fun i => (v i : K →L[ℂ] K).adjoint) (Y x)) i = _
  rw [diagonalAmplification_apply,operatorColumn_apply,operatorColumn_apply]
  rfl
lemma isometry_column_error_bound (P : VonNeumannAlgebra K) (h : ℕ) (v : Fin h → P)
    (hv : ∀ i j, star (v i)*v j=if i=j then 1 else 0) (Y : K →L[ℂ] K) :
    ‖(diagonalAmplification h Y).comp (operatorRow h (fun i => (v i : K →L[ℂ] K))).adjoint-
      (operatorRow h (fun i => (v i : K →L[ℂ] K))).adjoint.comp Y‖ ≤
      4*commutatorSeminorm P Y := by
  rw [isometry_column_error_eq]
  exact commutator_column_bound P Y h (fun i => star (v i)) (isometry_star_columnNorm_le P h v hv)
lemma isometry_row_error_bound (P : VonNeumannAlgebra K) (h : ℕ) (v : Fin h → P)
    (hv : ∀ i j, star (v i)*v j=if i=j then 1 else 0) (Y : K →L[ℂ] K) :
    ‖Y.comp (operatorRow h (fun i => (v i : K →L[ℂ] K)))-
      (operatorRow h (fun i => (v i : K →L[ℂ] K))).comp (diagonalAmplification h Y)‖ ≤
      4*commutatorSeminorm P Y := by
  rw [←adjoint.norm_map]
  simp only [map_sub,adjoint_comp,diagonalAmplification_adjoint]
  rw [norm_sub_rev]
  have hb := isometry_column_error_bound P h v hv Y.adjoint
  simpa only [←star_eq_adjoint,commutatorSeminorm_star] using hb
lemma row_matrix_row_adjoint (P : VonNeumannAlgebra K) (h : ℕ) (v : Fin h → P)
    (X : Matrix (Fin h) (Fin h) (K →L[ℂ] K)) :
    ((operatorRow h (fun i => (v i : K →L[ℂ] K))).comp (matrixOperator h X)).comp
      (operatorRow h (fun i => (v i : K →L[ℂ] K))).adjoint =
      ∑ i, ∑ j, (v i : K →L[ℂ] K)*X i j*star (v j : K →L[ℂ] K) := by
  rw [operatorRow_adjoint]
  ext ξ
  simp only [comp_apply,operatorRow_apply,matrixOperator_apply,operatorColumn_apply,map_sum,
    sum_apply]
  rfl
lemma row_matrix_row_adjoint_mem (P : VonNeumannAlgebra K) (h : ℕ) (v : Fin h → P)
    (X : Matrix (Fin h) (Fin h) (K →L[ℂ] K)) (hX : ∀ i j,X i j∈P) :
    ((operatorRow h (fun i => (v i : K →L[ℂ] K))).comp (matrixOperator h X)).comp
      (operatorRow h (fun i => (v i : K →L[ℂ] K))).adjoint ∈P := by
  rw [row_matrix_row_adjoint]
  exact sum_mem (fun i _ => sum_mem (fun j _ => mul_mem (mul_mem (v i).property (hX i j))
    (star_mem (v j).property)))
omit [CompleteSpace K] in
lemma isometry_commutator_identity
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L]
    (V : L →L[ℂ] K) (U : K →L[ℂ] L) (hUV : U.comp V=ContinuousLinearMap.id ℂ L)
    (Y : K →L[ℂ] K) (D X : L →L[ℂ] L) :
    D*X-X*D =
      (U.comp (Y*((V.comp X).comp U)-((V.comp X).comp U)*Y)).comp V-
        ((U.comp (Y.comp V-V.comp D)).comp X)-
        X.comp ((D.comp U-U.comp Y).comp V) := by
  have hc (Z : L →L[ℂ] L) : U.comp (V.comp Z)=Z := by
    rw [←comp_assoc,hUV,id_comp]
  simp only [mul_def,comp_sub,sub_comp,comp_assoc,hUV,comp_id,hc]
  abel
lemma norm_comp_contractions {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (A : F →L[ℂ] G) (B : E →L[ℂ] F) (hA : ‖A‖≤1) : ‖A.comp B‖≤‖B‖ := by
  exact (opNorm_comp_le A B).trans (by nlinarith [norm_nonneg B])
lemma norm_contractive_sandwich {E F G J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup J] [NormedSpace ℂ J]
    (U : G →L[ℂ] J) (A : F →L[ℂ] G) (V : E →L[ℂ] F) (hU : ‖U‖≤1) (hV : ‖V‖≤1) :
    ‖(U.comp A).comp V‖≤‖A‖ := by
  calc
    _ ≤ ‖U.comp A‖*‖V‖ := opNorm_comp_le _ _
    _ ≤ ‖A‖*1 := mul_le_mul (norm_comp_contractions U A hU) hV (norm_nonneg V) (norm_nonneg A)
    _ = _ := mul_one _
omit [CompleteSpace K] in
lemma isometry_commutator_norm_bound
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L]
    (V : L →L[ℂ] K) (U : K →L[ℂ] L) (hUV : U.comp V=ContinuousLinearMap.id ℂ L)
    (hV : ‖V‖≤1) (hU : ‖U‖≤1)
    (Y : K →L[ℂ] K) (D A : L →L[ℂ] L) {δ : ℝ} (hδ : 0≤δ)
    (hBF : ‖Y*((V.comp A).comp U)-((V.comp A).comp U)*Y‖≤δ*‖A‖)
    (hR : ‖Y.comp V-V.comp D‖≤4*δ) (hC : ‖D.comp U-U.comp Y‖≤4*δ) :
    ‖D*A-A*D‖≤9*δ*‖A‖ := by
  let F := (V.comp A).comp U
  let R := Y.comp V-V.comp D
  let C := D.comp U-U.comp Y
  have hleft : ‖(U.comp (Y*F-F*Y)).comp V‖≤δ*‖A‖ :=
    (norm_contractive_sandwich U _ V hU hV).trans hBF
  have hr : ‖(U.comp R).comp A‖≤(4*δ)*‖A‖ := by
    exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_comp_contractions U R hU).trans hR) (norm_nonneg A))
  have hc : ‖A.comp (C.comp V)‖≤(4*δ)*‖A‖ := by
    have hcv : ‖C.comp V‖≤4*δ :=
      (opNorm_comp_le _ _).trans ((mul_le_mul hC hV (norm_nonneg V) (by positivity)).trans_eq (mul_one _))
    exact (opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg A])
  rw [isometry_commutator_identity V U hUV Y D A]
  calc
    _ ≤ ‖(U.comp (Y*F-F*Y)).comp V-(U.comp R).comp A‖+‖A.comp (C.comp V)‖ := norm_sub_le _ _
    _ ≤ (‖(U.comp (Y*F-F*Y)).comp V‖+‖(U.comp R).comp A‖)+‖A.comp (C.comp V)‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ _ := by linarith
theorem uniform_commutator_of_isometries
    (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) (h : ℕ) (v : Fin h → P)
    (hv : ∀ i j, star (v i)*v j=if i=j then 1 else 0)
    (X : Matrix (Fin h) (Fin h) (K →L[ℂ] K)) (hX : ∀ i j,X i j∈P) :
    ‖diagonalAmplification h Y*matrixOperator h X-matrixOperator h X*diagonalAmplification h Y‖ ≤
      9*commutatorSeminorm P Y*‖matrixOperator h X‖ := by
  let V := operatorRow h (fun i => (v i : K →L[ℂ] K))
  have hV : ‖V‖≤1 := isometry_row_norm_le P h v hv
  have hU : ‖V.adjoint‖≤1 := by simpa only [adjoint.norm_map] using hV
  apply isometry_commutator_norm_bound V V.adjoint (isometry_row_adjoint_comp P h v hv) hV hU
    Y (diagonalAmplification h Y) (matrixOperator h X) (commutatorSeminorm_nonneg P Y)
  · exact (commutator_bound P Y (row_matrix_row_adjoint_mem P h v X hX)).trans
      (mul_le_mul_of_nonneg_left (norm_contractive_sandwich V (matrixOperator h X) V.adjoint hV hU)
        (commutatorSeminorm_nonneg P Y))
  · exact isometry_row_error_bound P h v hv Y
  · exact isometry_column_error_bound P h v hv Y
end Kadison
end
end
end
end OAI
-- TwoIsometries
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison
section Isometries
variable {A : Type*} [Ring A] [StarRing A] (s t : A)
    (hs : star s*s=1) (ht : star t*t=1) (hst : star s*t=0)
include hs ht hst in
lemma two_isometries_words (n m : ℕ) :
    star (s^n*t)*(s^m*t)=if n=m then 1 else 0 := by
  classical
  have hts : star t*s=0 := by
    have he := congrArg star hst
    simpa only [star_mul,star_star,star_zero] using he
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simpa using ht
    | succ m =>
      simp only [pow_zero,one_mul,pow_succ',Nat.zero_ne_add_one,ite_false]
      rw [show star t*(s*s^m*t)=(star t*s)*(s^m*t) by noncomm_ring,hts,zero_mul]
  | succ n ih =>
    cases m with
    | zero =>
      simp only [pow_zero,one_mul,pow_succ',Nat.add_one_ne_zero,ite_false,star_mul]
      rw [show star t*(star (s^n)*star s)*t=star t*star (s^n)*(star s*t) by noncomm_ring,hst,mul_zero]
    | succ m =>
      rw [pow_succ',pow_succ',star_mul,star_mul]
      rw [show star t*(star (s^n)*star s)*(s*s^m*t)=star (s^n*t)*(star s*s)*(s^m*t) by
        rw [star_mul]; noncomm_ring,hs,mul_one,ih]
      simp
include hs ht hst in
theorem two_isometries_finite_family (h : ℕ) :
    ∃ v : Fin h → A, ∀ i j, star (v i)*v j=if i=j then 1 else 0 := by
  classical
  refine ⟨fun i => s^i.val*t,?_⟩
  intro i j
  simpa only [Fin.val_inj] using two_isometries_words s t hs ht hst i.val j.val
end Isometries
end Kadison
end
end
end
end OAI
-- ProperlyInfiniteMain
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace
universe u
namespace Kadison
variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
theorem uniform_commutator_of_two_isometries
    (P : VonNeumannAlgebra K) (s t : P)
    (hs : star s*s=1) (ht : star t*t=1) (hst : star s*t=0)
    (Y : K →L[ℂ] K) (h : ℕ)
    (X : Matrix (Fin h) (Fin h) (K →L[ℂ] K)) (hX : ∀ i j,X i j∈P) :
    ‖diagonalAmplification h Y*matrixOperator h X-matrixOperator h X*diagonalAmplification h Y‖ ≤
      9*commutatorSeminorm P Y*‖matrixOperator h X‖ := by
  obtain ⟨v,hv⟩ := two_isometries_finite_family s t hs ht hst h
  exact uniform_commutator_of_isometries P Y h v hv X hX
end Kadison
end
end
end
end OAI
-- AtomicFactorMain
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace
namespace Kadison
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem uniform_commutator_atomic_factor (P : VonNeumannAlgebra H)
    (hfac : FactorCorner.IsFactor P)
    (hatom : ¬DiffuseProjection.HasNoMinimalProjections P)
    (Y : H →L[ℂ] H) (h : ℕ)
    (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H)) (hX : ∀ i j,X i j∈P) :
    ‖diagonalAmplification h Y*matrixOperator h X-
      matrixOperator h X*diagonalAmplification h Y‖ ≤
      9*commutatorSeminorm P Y*‖matrixOperator h X‖ := by
  obtain ⟨p,hp⟩ := AtomicFactor.exists_minimal_of_not_diffuse P hatom
  obtain ⟨D⟩ := AtomicFactor.exists_decomposition P hfac hp
  rcases finite_or_infinite D.I with hD|hD
  · let := hD
    let := D.finite_dimensional hp
    exact (uniform_commutator_finiteDimensional P Y h X hX).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)≤9)
        (commutatorSeminorm_nonneg P Y)) (norm_nonneg _))
  · let := hD
    obtain ⟨s,t,hs,ht,hst⟩ := D.two_isometries
    exact uniform_commutator_of_two_isometries P s t hs ht hst Y h X hX
end Kadison
end
end
end
end OAI
-- ProjectionFaithfulFunctional
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped ComplexOrder InnerProductSpace Topology BigOperators
namespace Kadison.ProjectionFaithfulFunctional
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
theorem positive_eq_zero_of_projection_faithful
    (hfaith : ∀ p : M,IsStarProjection (p : H →L[ℂ] H) → τ p=0 → p=0)
    (a : M) (ha : 0≤a) (hτa : τ a=0) : a=0 := by
  let c : ℝ := ‖a‖+1
  have hc : 0<c := by dsimp [c]; positivity
  let b : M := ((c⁻¹:ℝ):ℂ) • a
  have hb : 0≤b := smul_nonneg (show (0:ℂ)≤(c⁻¹:ℝ) from by exact_mod_cast inv_nonneg.mpr hc.le) ha
  have hbn : ‖b‖≤1 := by
    have he : ‖a‖≤c := by dsimp [c]; linarith
    have hh : c⁻¹ * ‖a‖≤1 := by
      simpa only [inv_mul_cancel₀ hc.ne'] using mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hc.le)
    simpa only [b,norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hc.le)] using hh
  have hb1 : b≤1 := (CStarAlgebra.norm_le_one_iff_of_nonneg b hb).mp hbn
  have hτb : τ b=0 := by simp only [b,map_smul,hτa,smul_zero]
  let B (n : ℕ) : M := ⟨Polar.dyadicRemainder (b:H →L[ℂ] H) n,
    Polar.dyadicRemainder_mem M b.property n⟩
  let P (n : ℕ) : M := ⟨Polar.halfCut (B n : H →L[ℂ] H),Polar.halfCut_mem M (B n).property⟩
  have hBpos (n : ℕ) : 0≤B n := (Polar.dyadicRemainder_bounds hb hb1 n).1
  have hPproj (n : ℕ) : IsStarProjection (P n : H →L[ℂ] H) := Polar.isProjection_halfCut _
  have hnext (n : ℕ) : B (n+1)=B n+B n-P n := rfl
  have hPpos (n : ℕ) : 0≤P n := (hPproj n).nonneg
  have hPτ (n : ℕ) : τ (B n)=0 ∧ P n=0 := by
    induction n with
    | zero =>
      have hz : τ (B 0)=0 := hτb
      have hsmall : τ (P 0)≤0 := by
        have h : τ (P 0)≤τ (B 0+B 0) := τ.monotone
          (show P 0≤B 0+B 0 from sub_nonneg.mp (hnext 0 ▸ hBpos 1))
        simpa only [map_add,hz,zero_add] using h
      exact ⟨hz,hfaith (P 0) (hPproj 0) (le_antisymm hsmall (τ.map_nonneg (hPpos 0)))⟩
    | succ n ih =>
      have hz : τ (B (n+1))=0 := by rw [hnext,ih.2,sub_zero,map_add,ih.1,zero_add]
      have hsmall : τ (P (n+1))≤0 := by
        have h : τ (P (n+1))≤τ (B (n+1)+B (n+1)) := τ.monotone
          (show P (n+1)≤B (n+1)+B (n+1) from
          sub_nonneg.mp (hnext (n+1) ▸ hBpos (n+2)))
        simpa only [map_add,hz,zero_add] using h
      exact ⟨hz,hfaith (P (n+1)) (hPproj (n+1))
        (le_antisymm hsmall (τ.map_nonneg (hPpos (n+1))))⟩
  have hstep (n : ℕ) : Polar.dyadicStep (b:H →L[ℂ] H) n=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have he : Polar.halfCut (Polar.dyadicRemainder (b:H →L[ℂ] H) i)=0 :=
      congrArg (fun a : M => (a:H →L[ℂ] H)) (hPτ i).2
    rw [he,smul_zero]
  have hnorm : ‖b‖≤0 := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=‖b‖))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num))
    apply Eventually.of_forall
    intro n
    have h := Polar.dyadicStep_norm_error hb hb1 n
    change ‖(b:H →L[ℂ] H)‖≤2⁻¹^n
    simpa only [hstep,sub_zero] using h
  have hzero : b=0 := norm_le_zero_iff.mp hnorm
  have hc0 : ((c⁻¹:ℝ):ℂ)≠0 := by exact_mod_cast inv_ne_zero hc.ne'
  exact (smul_eq_zero.mp hzero).resolve_left hc0
end Kadison.ProjectionFaithfulFunctional
end
end
end
end OAI
-- SquareZeroPolar
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.Polar
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma partialIsometry_square_zero (T : H →L[ℂ] H) (hT : T*T=0) :
    partialIsometry T*partialIsometry T=0 := by
  let K : Submodule ℂ H := LinearMap.ker T.toLinearMap
  let : CompleteSpace K := T.isClosed_ker.completeSpace_coe
  let e : H →L[ℂ] H := K.starProjection
  have he : IsStarProjection e := isStarProjection_starProjection
  have heT : e*T=T := by
    ext x
    apply Submodule.starProjection_eq_self_iff.mpr
    exact congrArg (fun R : H →L[ℂ] H => R x) hT
  have hTe : T*e=0 := by
    ext x
    exact K.starProjection_apply_mem x
  have hTcomp : T*(1-e)=T := by rw [mul_sub,mul_one,hTe,sub_zero]
  have hsource := rightSupport_le T (1-e) he.one_sub hTcomp
  have hes : e*partialIsometry T=partialIsometry T := mul_partialIsometry_of_mul T e heT
  have hP : (rightSupport T)*(1-e)=rightSupport T :=
    ((isProjection_rightSupport T).le_iff_mul_eq_left he.one_sub).mp hsource
  have hPe : rightSupport T*e=0 := by
    rw [mul_sub,mul_one] at hP
    exact sub_eq_self.mp hP
  have hse : partialIsometry T*e=0 := by
    calc
      _=(partialIsometry T*rightSupport T)*e := by rw [rightSupport,partialIsometry_mul_initial]
      _=0 := by rw [mul_assoc,hPe,mul_zero]
  calc
    _=partialIsometry T*(e*partialIsometry T) := by rw [hes]
    _=0 := by rw [←mul_assoc,hse,zero_mul]
end Kadison.Polar
namespace Kadison.PartialIsometryOrder.Link
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H} {e f : H →L[ℂ] H}
lemma initial_mul_final_eq_zero (v : Link M e f) (hv : v.val*v.val=0) :
    v.initial*v.final=0 := by
  change (star v.val*v.val)*(v.val*star v.val)=0
  calc
    _=star v.val*(v.val*v.val)*star v.val := by noncomm_ring
    _=0 := by rw [hv,mul_zero,zero_mul]
lemma initial_mul_self_eq_zero (v : Link M e f) (hv : v.val*v.val=0) :
    v.initial*v.val=0 := by
  change (star v.val*v.val)*v.val=0
  rw [mul_assoc,hv,mul_zero]
lemma self_mul_final_eq_zero (v : Link M e f) (hv : v.val*v.val=0) :
    v.val*v.final=0 := by
  change v.val*(v.val*star v.val)=0
  rw [←mul_assoc,hv,zero_mul]
end Kadison.PartialIsometryOrder.Link
end
end
end
end OAI
-- SquareZeroMaximal
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
abbrev SquareZeroLink (M : VonNeumannAlgebra H) (e : H →L[ℂ] H) :=
  {v : Link M e e // v.val*v.val=0}
variable (M : VonNeumannAlgebra H) {e : H →L[ℂ] H} (he : IsStarProjection e)
include he
lemma squareZero_chain_has_upper (c : Set (SquareZeroLink M e)) (hc : IsChain (·≤·) c)
    (hne : c.Nonempty) : BddAbove c := by
  let : Nonempty c := hne.to_subtype
  let : IsDirectedOrder c := hc.directedOn.isDirectedOrder
  let ω : Ultrafilter c := Ultrafilter.of atTop
  have hω : (ω : Filter c)≤atTop := Ultrafilter.of_le atTop
  obtain ⟨W,hnW,hlim⟩ := WeakOperatorLimit.exists_ultralimit ω (fun v : c => v.val.val.val)
    1 zero_le_one (fun v => v.val.val.norm_le_one)
  have hWM : W∈M := WeakOperatorLimit.mem_vonNeumann hlim M
    (Filter.Eventually.of_forall fun v => v.val.val.mem)
  have hWe : W*e=W := by
    have h := WeakOperatorLimit.intertwine hlim e 1 (Filter.Eventually.of_forall
      fun v => by simpa only [one_mul] using v.val.val.mul_source he)
    simpa only [one_mul] using h
  have heW : e*W=W := by
    have h := WeakOperatorLimit.intertwine hlim 1 e (Filter.Eventually.of_forall
      fun v => by simpa only [mul_one] using (v.val.val.target_mul he).symm)
    simpa only [mul_one] using h.symm
  have hWv (v : c) : W*v.val.val.val=0 := by
    have hev : ∀ᶠ w : c in (ω : Filter c), v.val≤w.val :=
      (Filter.eventually_ge_atTop v).filter_mono hω
    apply WeakOperatorLimit.right_eq hlim v.val.val.val 0
    filter_upwards [hev] with w hw
    have hfix := (Link.le_def v.val.val w.val.val).mp hw |>.2
    calc
      _=w.val.val.val*(w.val.val.val*v.val.val.initial) := by rw [hfix]
      _=0 := by rw [←mul_assoc,w.val.property,zero_mul]
  have hWW : W*W=0 := by
    ext x
    apply ext_inner_right ℂ
    intro y
    have hs : ∀ v : c, inner ℂ (v.val.val.val x) (star W y)=0 := by
      intro v
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
      simpa only [mul_apply_eq_comp,zero_apply,inner_zero_left] using
        congrArg (fun U : H →L[ℂ] H => inner ℂ (U x) y) (hWv v)
    have hl := hlim x (star W y)
    simp only [hs] at hl
    have h := tendsto_nhds_unique hl tendsto_const_nhds
    simpa only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
      mul_apply_eq_comp,zero_apply,inner_zero_left] using h
  let u : Link M e e :=
    { val := Polar.partialIsometry W
      mem := Polar.partialIsometry_mem_vonNeumann M hWM
      triple := Polar.partialIsometry_triple W
      source_le := by rw [Polar.partialIsometry_initial]; exact Polar.rightSupport_le W e he hWe
      target_le := Polar.leftSupport_le W e he heW }
  let u' : SquareZeroLink M e := ⟨u,Polar.partialIsometry_square_zero W hWW⟩
  refine ⟨u',?_⟩
  intro v hv
  have hev : ∀ᶠ w : c in (ω : Filter c), v≤w.val :=
    (Filter.eventually_ge_atTop (⟨v,hv⟩ : c)).filter_mono hω
  have hWext : W*v.val.initial=v.val.val := WeakOperatorLimit.right_eq hlim v.val.initial v.val.val
    (hev.mono fun w hw => (Link.le_def v.val w.val.val).mp hw |>.2)
  have hExt := Polar.partialIsometry_extends hnW v.val.triple hWext
  change v.val≤u
  apply (Link.le_def v.val u).mpr
  constructor
  · change v.val.initial ≤ star (Polar.partialIsometry W)*Polar.partialIsometry W
    rw [Polar.partialIsometry_initial]
    exact hExt.2
  · exact hExt.1
theorem exists_maximal_squareZero : ∃ v : SquareZeroLink M e, IsMax v := by
  let v0 : Link M e e :=
    { val := 0
      mem := M.zero_mem
      triple := by simp
      source_le := by simpa using he.nonneg
      target_le := by simpa using he.nonneg }
  let : Nonempty (SquareZeroLink M e) := ⟨⟨v0,by simp [v0]⟩⟩
  exact zorn_le_nonempty (squareZero_chain_has_upper M he)
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- DiffuseHalving
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem diffuse_halving (M : VonNeumannAlgebra H) (hM : FactorCorner.IsFactor M)
    (hd : DiffuseProjection.HasNoMinimalProjections M)
    {e : H →L[ℂ] H} (heM : e∈M) (he : IsStarProjection e) :
    ∃ v : Link M e e, v.val*v.val=0 ∧ v.initial+v.final=e := by
  classical
  obtain ⟨v,hmax⟩ := exists_maximal_squareZero M he
  refine ⟨v.val,v.property,?_⟩
  have hpq := v.val.initial_mul_final_eq_zero v.property
  have hsum : IsStarProjection (v.val.initial+v.val.final) :=
    v.val.initial_projection.add v.val.final_projection hpq
  have hsume : v.val.initial+v.val.final≤e := by
    apply (hsum.le_iff_mul_eq_right he).mpr
    rw [mul_add,(v.val.initial_projection.le_iff_mul_eq_right he).mp v.val.source_le,
      (v.val.final_projection.le_iff_mul_eq_right he).mp v.val.target_le]
  let r := e-(v.val.initial+v.val.final)
  have hr : IsStarProjection r := hsum.sub_of_mul_eq_left he
    ((hsum.le_iff_mul_eq_left he).mp hsume)
  have hrM : r∈M := M.sub_mem heM (M.add_mem
    (M.mul_mem (M.star_mem' v.val.mem) v.val.mem)
    (M.mul_mem v.val.mem (M.star_mem' v.val.mem)))
  by_contra hn
  have hrn : r≠0 := fun hz => hn (sub_eq_zero.mp hz).symm
  obtain ⟨a,haM,ha,han,har,hle⟩ := hd r hrM hr hrn
  have hrr : IsStarProjection (r-a) := ha.sub_of_mul_eq_left hr
    ((ha.le_iff_mul_eq_left hr).mp hle)
  have hrrn : r-a≠0 := fun hz => har (sub_eq_zero.mp hz).symm
  obtain ⟨w,hwM,hwn,hwt,hwi,hwf⟩ := FactorCorner.exists_linking_partialIsometry M hM
    haM (M.sub_mem hrM haM) ha hrr han hrrn
  let w₀ : Link M a (r-a) := ⟨w,hwM,hwt,hwi,hwf⟩
  have hww : w*w=0 := by
    have har0 : a*(r-a)=0 := by
      rw [mul_sub,(ha.le_iff_mul_eq_left hr).mp hle,ha.isIdempotentElem.eq,sub_self]
    calc
      _=(w*a)*((r-a)*w) := by rw [w₀.mul_source ha,w₀.target_mul hrr]
      _=0 := by rw [mul_assoc,←mul_assoc a,har0,zero_mul,mul_zero]
  have hir : star w*w≤r := hwi.trans hle
  have hfr : w*star w≤r := hwf.trans (sub_le_self r ha.nonneg)
  let wr : Link M r r := ⟨w,hwM,hwt,hir,hfr⟩
  have hie : r≤e-v.val.initial := sub_le_sub_left
    (le_add_of_nonneg_right v.val.final_projection.nonneg) e
  have hfe : r≤e-v.val.final := sub_le_sub_left
    (le_add_of_nonneg_left v.val.initial_projection.nonneg) e
  let w' : Link M (e-v.val.initial) (e-v.val.final) :=
    ⟨w,hwM,hwt,hir.trans hie,hfr.trans hfe⟩
  have hvr : v.val.val*r=0 := by
    change v.val.val*(e-(v.val.initial+v.val.final))=0
    rw [mul_sub,mul_add,v.val.mul_source he,v.val.mul_initial,
      v.val.self_mul_final_eq_zero v.property,add_zero,sub_self]
  have hrv : r*v.val.val=0 := by
    change (e-(v.val.initial+v.val.final))*v.val.val=0
    rw [sub_mul,add_mul,v.val.target_mul he,v.val.initial_mul_self_eq_zero v.property,
      v.val.final_mul,zero_add,sub_self]
  have hvw : v.val.val*w=0 := by
    calc
      _=v.val.val*(r*w) := by rw [wr.target_mul hr]
      _=0 := by rw [←mul_assoc,hvr,zero_mul]
  have hwv : w*v.val.val=0 := by
    calc
      _=(w*r)*v.val.val := by rw [wr.mul_source hr]
      _=0 := by rw [mul_assoc,hrv,mul_zero]
  let u : SquareZeroLink M e := ⟨v.val.extend he he w',by
    change (v.val.val+w)*(v.val.val+w)=0
    rw [add_mul,mul_add,mul_add,v.property,hvw,hwv,hww,zero_add,zero_add]⟩
  have hvu : v≤u := v.val.le_extend he he w'
  have heq : u=v := le_antisymm (hmax hvu) hvu
  have hval := congrArg (fun z : SquareZeroLink M e => z.val.val) heq
  change v.val.val+w=v.val.val at hval
  exact hwn (add_left_cancel (hval.trans (add_zero v.val.val).symm))
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- PartialDecomposition
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology BigOperators
open Filter
universe u
namespace Kadison.PartialIsometryOrder
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
structure PartialDecomposition (M : VonNeumannAlgebra H) (p : H →L[ℂ] H) where
  I : Type u
  v : I → Link M p 1
  nonzero : ∀ i,(v i).val≠0
  cross : ∀ i j,i≠j → star (v i).val*(v j).val=0
  strong : ∀ x : H,Tendsto (fun s : Finset I => (∑ i∈s,(v i).final) x) atTop (𝓝 x)
theorem exists_partialDecomposition (M : VonNeumannAlgebra H)
    (hM : FactorCorner.IsFactor M) {p : H →L[ℂ] H}
    (hpM : p∈M) (hp : IsStarProjection p) (hpn : p≠0) :
    Nonempty (PartialDecomposition M p) := by
  classical
  obtain ⟨S,hS⟩ := exists_maximal_orthogonalLinks M p 1
  let T : Set (Link M p 1) := {v | v∈S ∧ v.val≠0}
  have hTS : T⊆S := fun _ h => h.1
  have hT : OrthogonalLinks M p 1 T := fun _ hv _ hw hne => hS.1 (hTS hv) (hTS hw) hne
  have hspaces : familySpace M p 1 T=familySpace M p 1 S := by
    apply le_antisymm
    · apply Submodule.topologicalClosure_mono
      apply Submodule.span_mono
      rintro x ⟨v,hv,ξ,rfl⟩
      exact ⟨v,hTS hv,ξ,rfl⟩
    · apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rintro x ⟨v,hv,ξ,rfl⟩
        change v.val ξ∈familySpace M p 1 T
        by_cases hz : v.val=0
        · rw [hz]
          exact (familySpace M p 1 T).zero_mem
        · exact familySpace_generator M p 1 T ⟨hv,hz⟩ ξ
      · exact Submodule.isClosed_topologicalClosure _
  have hspan : (familySpace M p 1 T).starProjection=1 := by
    have he : (familySpace M p 1 T).starProjection=(familySpace M p 1 S).starProjection := by
      congr 1
    rw [he]
    exact maximal_family_spans M p 1 hM hpM M.one_mem hp (IsStarProjection.one _) hpn S hS
  refine ⟨⟨T,fun i => i.val,fun i => i.property.2,?_,?_⟩⟩
  · intro i j hij
    exact family_cross M p 1 T hT hij
  · intro x
    simpa only [finiteProjection,one_apply_eq_self] using
      finiteProjection_tendsto M p 1 T hT (IsStarProjection.one _) hspan x
namespace PartialDecomposition
variable {M : VonNeumannAlgebra H} {p : H →L[ℂ] H} (D : PartialDecomposition M p)
def support (s : Finset D.I) : H →L[ℂ] H := ∑ i∈s,(D.v i).final
lemma support_projection (s : Finset D.I) : IsStarProjection (D.support s) := by
  classical
  constructor
  · change D.support s*D.support s=D.support s
    rw [support,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i hi]
    · exact (D.v i).final_projection.isIdempotentElem.eq
    · intro j hj hne
      change ((D.v i).val*star (D.v i).val)*((D.v j).val*star (D.v j).val)=0
      calc
        _=((D.v i).val*(star (D.v i).val*(D.v j).val))*star (D.v j).val := by noncomm_ring
        _=0 := by rw [D.cross i j hne.symm,mul_zero,zero_mul]
  · change star (D.support s)=D.support s
    rw [support,star_sum]
    exact Finset.sum_congr rfl (fun i _ => (D.v i).final_projection.isSelfAdjoint.star_eq)
lemma support_norm_le (s : Finset D.I) : ‖D.support s‖≤1 :=
  (D.support_projection s).norm_le _
lemma support_tendsto (x : H) : Tendsto (fun s : Finset D.I => D.support s x) atTop (𝓝 x) :=
  D.strong x
lemma eq_zero_of_coefficients_zero {a : H →L[ℂ] H}
    (ha : ∀ i j,star (D.v i).val*a*(D.v j).val=0) : a=0 := by
  have hleft (i : D.I) : star (D.v i).val*a=0 := by
    ext x
    have he (s : Finset D.I) : (star (D.v i).val*a) (D.support s x)=0 := by
      have ht : (star (D.v i).val*a)*D.support s=0 := by
        rw [support,Finset.mul_sum]
        apply Finset.sum_eq_zero
        intro j hj
        change (star (D.v i).val*a)*((D.v j).val*star (D.v j).val)=0
        rw [←mul_assoc,ha i j,zero_mul]
      exact congrArg (fun T : H →L[ℂ] H => T x) ht
    exact tendsto_nhds_unique
      (((star (D.v i).val*a).continuous.tendsto x).comp (D.support_tendsto x))
      (by simpa only [Function.comp_def,he,zero_apply] using
        (tendsto_const_nhds : Tendsto (fun _ : Finset D.I => (0:H)) atTop (𝓝 0)))
  ext x
  have he (s : Finset D.I) : D.support s (a x)=0 := by
    have ht : D.support s*a=0 := by
      rw [support,Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro i hi
      change ((D.v i).val*star (D.v i).val)*a=0
      rw [mul_assoc,hleft i,mul_zero]
    exact congrArg (fun T : H →L[ℂ] H => T x) ht
  exact tendsto_nhds_unique (D.support_tendsto (a x))
    (by simpa only [Function.comp_def,he,zero_apply] using
      (tendsto_const_nhds : Tendsto (fun _ : Finset D.I => (0:H)) atTop (𝓝 0)))
lemma eq_of_coefficients_eq {a b : H →L[ℂ] H}
    (h : ∀ i j,star (D.v i).val*a*(D.v j).val=star (D.v i).val*b*(D.v j).val) : a=b := by
  apply sub_eq_zero.mp
  apply D.eq_zero_of_coefficients_zero
  intro i j
  rw [mul_sub,sub_mul,h i j,sub_self]
end PartialDecomposition
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- OrthogonalCountability
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace
namespace Kadison
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [TopologicalSpace.SeparableSpace H]
theorem countable_orthogonal_family {I : Type*} (v : I → H)
    (hne : ∀ i,v i≠0) (hortho : ∀ i j,i≠j → inner ℂ (v i) (v j)=0) : Countable I := by
  let B : I → Set H := fun i => Metric.ball (v i) (‖v i‖/2)
  have hdis : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hi : dist x (v i)<‖v i‖/2 := hxi
    have hj : dist x (v j)<‖v j‖/2 := hxj
    have hd := dist_triangle (v i) x (v j)
    rw [dist_comm (v i) x] at hd
    have hd' : ‖v i-v j‖ < (‖v i‖+‖v j‖)/2 := by
      rw [←dist_eq_norm]
      linarith
    have hs : ‖v i-v j‖^2=‖v i‖^2+‖v j‖^2 := by
      rw [@norm_sub_sq ℂ,hortho i j hij]
      simp
    have hs' := sq_nonneg (‖v i‖-‖v j‖)
    have hn := norm_pos_iff.mpr (hne i)
    have hn' := norm_pos_iff.mpr (hne j)
    nlinarith [norm_nonneg (v i-v j)]
  exact hdis.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨v i, Metric.mem_ball_self (by exact div_pos (norm_pos_iff.mpr (hne i)) (by norm_num))⟩)
end Kadison
end
end
end
end OAI
-- PartialDecompositionCountable
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace
namespace Kadison.PartialIsometryOrder.PartialDecomposition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
variable {M : VonNeumannAlgebra H} {p : H →L[ℂ] H} (D : PartialDecomposition M p)
theorem countable : Countable D.I := by
  have hx (i : D.I) : ∃ x : H,(D.v i).val x≠0 := by
    by_contra hn
    push Not at hn
    exact D.nonzero i (ContinuousLinearMap.ext hn)
  choose x hx using hx
  apply Kadison.countable_orthogonal_family (fun i => (D.v i).val (x i)) hx
  intro i j hij
  rw [←ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (x i) ((star (D.v i).val*(D.v j).val) (x j))=0
  rw [D.cross i j hij]
  simp
end Kadison.PartialIsometryOrder.PartialDecomposition
end
end
end
end OAI
-- ProperIsometryReplicas
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
structure Replicas (M : VonNeumannAlgebra H) (r : H →L[ℂ] H) where
  a : ℕ → H →L[ℂ] H
  mem : ∀ n,a n∈M
  initial : ∀ n,star (a n)*a n=r
  cross : ∀ n m,n≠m → star (a n)*a m=0
  source : ∀ n,a n*r=a n
theorem nonfinite_replicas (M : VonNeumannAlgebra H) (hfin : ¬IsFiniteAlgebra M) :
    ∃ r,r∈M ∧ IsStarProjection r ∧ r≠0 ∧ Nonempty (Replicas M r) := by
  classical
  simp only [IsFiniteAlgebra,not_forall] at hfin
  obtain ⟨v,hvM,hvi,hvn⟩ := hfin
  have hq : IsStarProjection (v*star v) := by
    constructor
    · change (v*star v)*(v*star v)=v*star v
      calc
        _=v*(star v*v)*star v := by noncomm_ring
        _=v*star v := by rw [hvi,mul_one]
    · exact IsSelfAdjoint.mul_star_self v
  let r : H →L[ℂ] H := 1-v*star v
  have hr : IsStarProjection r := hq.one_sub
  have hrn : r≠0 := by
    intro h
    exact hvn (sub_eq_zero.mp h).symm
  have hsvr : star v*r=0 := by
    change star v*(1-v*star v)=0
    rw [mul_sub,mul_one,←mul_assoc,hvi,one_mul,sub_self]
  have hrvs : r*v=0 := by
    simpa only [star_mul,hr.isSelfAdjoint.star_eq,star_star,star_zero] using congrArg star hsvr
  have hwords (n m : ℕ) : star (v^n*r)*(v^m*r)=if n=m then r else 0 := by
    induction n generalizing m with
    | zero =>
      cases m with
      | zero => simpa [hr.isSelfAdjoint.star_eq] using hr.isIdempotentElem.eq
      | succ m =>
        simp only [pow_zero,one_mul,pow_succ',Nat.zero_ne_add_one,ite_false,hr.isSelfAdjoint.star_eq]
        rw [show r*(v*v^m*r)=(r*v)*(v^m*r) by noncomm_ring,hrvs,zero_mul]
    | succ n ih =>
      cases m with
      | zero =>
        simp only [pow_zero,one_mul,pow_succ',Nat.add_one_ne_zero,ite_false,star_mul]
        rw [show star r*(star (v^n)*star v)*r=star r*star (v^n)*(star v*r) by noncomm_ring,hsvr,mul_zero]
      | succ m =>
        rw [pow_succ',pow_succ',star_mul,star_mul]
        rw [show star r*(star (v^n)*star v)*(v*v^m*r)=star (v^n*r)*(star v*v)*(v^m*r) by
          rw [star_mul]; noncomm_ring,hvi,mul_one,ih]
        simp
  refine ⟨r,M.sub_mem M.one_mem (M.mul_mem hvM (M.star_mem' hvM)),hr,hrn,
    ⟨⟨fun n => v^n*r,?_,?_,?_,?_⟩⟩⟩
  · intro n
    exact M.mul_mem (M.pow_mem hvM n) (M.sub_mem M.one_mem (M.mul_mem hvM (M.star_mem' hvM)))
  · intro n
    simpa using hwords n n
  · intro n m hnm
    simpa only [if_neg hnm] using hwords n m
  · intro n
    rw [mul_assoc,hr.isIdempotentElem.eq]
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- ReplicaPacking
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology BigOperators
open Filter
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace PartialDecomposition
variable {M : VonNeumannAlgebra H} {r : H →L[ℂ] H}
variable (D : PartialDecomposition M r) (R : Replicas M r) (hr : IsStarProjection r)
def finitePacking (f : D.I → ℕ) (s : Finset D.I) : H →L[ℂ] H :=
  ∑ i∈s,R.a (f i)*star (D.v i).val
include hr in
lemma finitePacking_star_mul (f : D.I → ℕ) (hf : Function.Injective f) (s : Finset D.I) :
    star (D.finitePacking R f s)*D.finitePacking R f s=D.support s := by
  classical
  rw [finitePacking,star_sum,Finset.sum_mul,support]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i hi]
  · simp only [star_mul,star_star]
    calc
      _=((D.v i).val*(star (R.a (f i))*R.a (f i)))*star (D.v i).val := by noncomm_ring
      _=(D.v i).final := by rw [R.initial,(D.v i).mul_source hr]; rfl
  · intro j hj hne
    simp only [star_mul,star_star]
    calc
      _=((D.v i).val*(star (R.a (f i))*R.a (f j)))*star (D.v j).val := by noncomm_ring
      _=0 := by rw [R.cross (f i) (f j) (fun h => hne (hf h).symm),mul_zero,zero_mul]
include hr in
lemma finitePacking_norm_le (f : D.I → ℕ) (hf : Function.Injective f) (s : Finset D.I) :
    ‖D.finitePacking R f s‖≤1 := by
  have he := D.support_norm_le s
  rw [←D.finitePacking_star_mul R hr f hf s,CStarRing.norm_star_mul_self] at he
  nlinarith [norm_nonneg (D.finitePacking R f s)]
lemma finitePacking_mul_val (f : D.I → ℕ) (s : Finset D.I) {i : D.I} (hi : i∈s) :
    D.finitePacking R f s*(D.v i).val=R.a (f i)*(D.v i).initial := by
  classical
  rw [finitePacking,Finset.sum_mul,Finset.sum_eq_single_of_mem i hi,mul_assoc]
  · rfl
  · intro j hj hne
    rw [mul_assoc,D.cross j i hne,mul_zero]
include hr in
theorem exists_packing (f : D.I → ℕ) (hf : Function.Injective f) :
    ∃ W : H →L[ℂ] H,W∈M ∧ ∀ i,W*(D.v i).val=R.a (f i)*(D.v i).initial := by
  classical
  let ω : Ultrafilter (Finset D.I) := Ultrafilter.of atTop
  have hω : (ω : Filter (Finset D.I))≤atTop := Ultrafilter.of_le _
  obtain ⟨W,hW,hlim⟩ := WeakOperatorLimit.exists_ultralimit ω (D.finitePacking R f) 1
    (by norm_num) (D.finitePacking_norm_le R hr f hf)
  have hWM : W∈M := WeakOperatorLimit.mem_vonNeumann hlim M
    (Eventually.of_forall fun s => M.sum_mem (fun i _ =>
      M.mul_mem (R.mem (f i)) (M.star_mem' (D.v i).mem)))
  refine ⟨W,hWM,?_⟩
  intro i
  apply WeakOperatorLimit.right_eq hlim (D.v i).val (R.a (f i)*(D.v i).initial)
  filter_upwards [hω (eventually_ge_atTop ({i}:Finset D.I))] with s hs
  exact D.finitePacking_mul_val R f s (i:=i) (hs (Finset.mem_singleton_self i))
include hr in
lemma packing_isometry (f : D.I → ℕ) (hf : Function.Injective f)
    {W : H →L[ℂ] H} (hW : ∀ i,W*(D.v i).val=R.a (f i)*(D.v i).initial) : star W*W=1 := by
  apply D.eq_of_coefficients_eq
  intro i j
  calc
    star (D.v i).val*(star W*W)*(D.v j).val=star (W*(D.v i).val)*(W*(D.v j).val) := by
      rw [star_mul]; noncomm_ring
    _=star (R.a (f i)*(D.v i).initial)*(R.a (f j)*(D.v j).initial) := by rw [hW i,hW j]
    _=star (D.v i).val*(D.v j).val := by
      rw [star_mul,(D.v i).initial_projection.isSelfAdjoint.star_eq]
      rw [show (D.v i).initial*star (R.a (f i))*(R.a (f j)*(D.v j).initial)=
        (D.v i).initial*(star (R.a (f i))*R.a (f j))*(D.v j).initial by noncomm_ring]
      by_cases hij : i=j
      · subst j
        rw [R.initial,((D.v i).initial_projection.le_iff_mul_eq_left hr).mp (D.v i).source_le,
          (D.v i).initial_projection.isIdempotentElem.eq]
        rfl
      · rw [R.cross (f i) (f j) (fun h => hij (hf h)),mul_zero,zero_mul,D.cross i j hij]
    _=star (D.v i).val*1*(D.v j).val := by rw [mul_one]
lemma packings_orthogonal (f g : D.I → ℕ) (hfg : ∀ i j,f i≠g j)
    {W V : H →L[ℂ] H} (hW : ∀ i,W*(D.v i).val=R.a (f i)*(D.v i).initial)
    (hV : ∀ i,V*(D.v i).val=R.a (g i)*(D.v i).initial) : star W*V=0 := by
  apply D.eq_zero_of_coefficients_zero
  intro i j
  calc
    _=star (W*(D.v i).val)*(V*(D.v j).val) := by rw [star_mul]; noncomm_ring
    _=star (R.a (f i)*(D.v i).initial)*(R.a (g j)*(D.v j).initial) := by rw [hW i,hV j]
    _=star (D.v i).initial*(star (R.a (f i))*R.a (g j))*(D.v j).initial := by
      rw [star_mul]; noncomm_ring
    _=0 := by rw [R.cross _ _ (hfg i j),mul_zero,zero_mul]
end PartialDecomposition
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- FiniteNoReplicas
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
theorem finite_no_replicas (M : VonNeumannAlgebra H)
    (hfac : FactorCorner.IsFactor M) (hfin : IsFiniteAlgebra M)
    {r : H →L[ℂ] H} (hrM : r∈M) (hr : IsStarProjection r) (hrn : r≠0)
    (R : Replicas M r) : False := by
  classical
  obtain ⟨D⟩ := exists_partialDecomposition M hfac hrM hr hrn
  have := D.countable
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (D.I × Bool)
  let f : D.I → ℕ := fun i => e (i,false)
  let g : D.I → ℕ := fun i => e (i,true)
  have hf : Function.Injective f := fun i j h => (Prod.mk.inj (he h)).1
  have hg : Function.Injective g := fun i j h => (Prod.mk.inj (he h)).1
  have hfg : ∀ i j,f i≠g j := by
    intro i j hij
    have := (Prod.mk.inj (he hij)).2
    contradiction
  obtain ⟨s,hs,hsv⟩ := D.exists_packing R hr f hf
  obtain ⟨t,ht,htv⟩ := D.exists_packing R hr g hg
  have hsi : star s*s=1 := D.packing_isometry R hr f hf hsv
  have hti : star t*t=1 := D.packing_isometry R hr g hg htv
  have hst : star s*t=0 := D.packings_orthogonal R f g hfg hsv htv
  have hsf : s*star s=1 := hfin s hs hsi
  have htz : t=0 := by
    calc
      t=(s*star s)*t := by rw [hsf,one_mul]
      _=0 := by rw [mul_assoc,hst,mul_zero]
  have hone : (1 : H →L[ℂ] H)=0 := by simpa only [htz,mul_zero] using hti.symm
  exact hrn (by simpa only [mul_one,mul_zero] using congrArg (fun z : H →L[ℂ] H => r*z) hone)
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- DyadicCuts
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
structure ProjectionIn (M : VonNeumannAlgebra H) where
  val : H →L[ℂ] H
  mem : val∈M
  projection : IsStarProjection val
namespace DyadicCuts
variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
    (hd : DiffuseProjection.HasNoMinimalProjections M)
def half (e : ProjectionIn M) : Link M e.val e.val :=
  (diffuse_halving M hfac hd e.mem e.projection).choose
lemma half_square (e : ProjectionIn M) : (half M hfac hd e).val*(half M hfac hd e).val=0 :=
  (diffuse_halving M hfac hd e.mem e.projection).choose_spec.1
lemma half_sum (e : ProjectionIn M) :
    (half M hfac hd e).initial+(half M hfac hd e).final=e.val :=
  (diffuse_halving M hfac hd e.mem e.projection).choose_spec.2
def next (e : ProjectionIn M) : ProjectionIn M :=
  ⟨(half M hfac hd e).initial,
    M.mul_mem (M.star_mem' (half M hfac hd e).mem) (half M hfac hd e).mem,
    (half M hfac hd e).initial_projection⟩
def cut : ℕ → ProjectionIn M
  | 0 => ⟨1,M.one_mem,IsStarProjection.one _⟩
  | n+1 => next M hfac hd (cut n)
def link (n : ℕ) := half M hfac hd (cut M hfac hd n)
def side (n : ℕ) : H →L[ℂ] H := (link M hfac hd n).final
lemma cut_succ (n : ℕ) : (cut M hfac hd (n+1)).val=(link M hfac hd n).initial := rfl
lemma side_projection (n : ℕ) : IsStarProjection (side M hfac hd n) :=
  (link M hfac hd n).final_projection
lemma side_mem (n : ℕ) : side M hfac hd n∈M :=
  M.mul_mem (link M hfac hd n).mem (M.star_mem' (link M hfac hd n).mem)
lemma side_le (n : ℕ) : side M hfac hd n≤(cut M hfac hd n).val :=
  (link M hfac hd n).target_le
lemma cut_antitone : Antitone (fun n => (cut M hfac hd n).val) := by
  apply antitone_nat_of_succ_le
  intro n
  exact (link M hfac hd n).source_le
lemma cut_succ_add_side (n : ℕ) :
    (cut M hfac hd (n+1)).val+side M hfac hd n=(cut M hfac hd n).val :=
  half_sum M hfac hd (cut M hfac hd n)
lemma side_mul_cut_succ (n : ℕ) :
    side M hfac hd n*(cut M hfac hd (n+1)).val=0 := by
  have h := (link M hfac hd n).initial_mul_final_eq_zero
    (half_square M hfac hd (cut M hfac hd n))
  change (cut M hfac hd (n+1)).val*side M hfac hd n=0 at h
  simpa only [star_mul,(side_projection M hfac hd n).isSelfAdjoint.star_eq,
    (cut M hfac hd (n+1)).projection.isSelfAdjoint.star_eq,star_zero] using congrArg star h
lemma side_mul_side_of_lt {n m : ℕ} (hnm : n < m) : side M hfac hd n*side M hfac hd m=0 := by
  have hle : side M hfac hd m≤(cut M hfac hd (n+1)).val :=
    (side_le M hfac hd m).trans (cut_antitone M hfac hd (Nat.succ_le_of_lt hnm))
  have he := ((side_projection M hfac hd m).le_iff_mul_eq_right
    (cut M hfac hd (n+1)).projection).mp hle
  calc
    _=side M hfac hd n*((cut M hfac hd (n+1)).val*side M hfac hd m) := by rw [he]
    _=0 := by rw [←mul_assoc,side_mul_cut_succ,zero_mul]
lemma side_cross (n m : ℕ) (hne : n≠m) : side M hfac hd n*side M hfac hd m=0 := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact side_mul_side_of_lt M hfac hd h
  · simpa only [star_mul,(side_projection M hfac hd n).isSelfAdjoint.star_eq,
      (side_projection M hfac hd m).isSelfAdjoint.star_eq,star_zero] using
      congrArg star (side_mul_side_of_lt M hfac hd h)
theorem exists_subEquivalent [TopologicalSpace.SeparableSpace H]
    (hfin : IsFiniteAlgebra M) {e : H →L[ℂ] H}
    (heM : e∈M) (he : IsStarProjection e) (hen : e≠0) :
    ∃ n,SubEquivalent M (cut M hfac hd n).val e := by
  classical
  by_contra hn
  push Not at hn
  have hrev (n : ℕ) : SubEquivalent M e (cut M hfac hd n).val := by
    exact (factor_subEquivalent_total M hfac heM (cut M hfac hd n).mem
      he (cut M hfac hd n).projection).resolve_right (hn n)
  choose v hv using hrev
  let b (n : ℕ) : Link M (cut M hfac hd (n+1)).val (side M hfac hd n) :=
    ⟨(link M hfac hd n).val,(link M hfac hd n).mem,(link M hfac hd n).triple,le_rfl,le_rfl⟩
  let a (n : ℕ) : Link M e (side M hfac hd n) :=
    (b n).compFull (v (n+1)) he (cut M hfac hd (n+1)).projection (hv (n+1)) rfl
  have hai (n : ℕ) : (a n).initial=e :=
    (b n).compFull_initial (v (n+1)) he (cut M hfac hd (n+1)).projection (hv (n+1)) rfl
  have hac (n m : ℕ) (hne : n≠m) : star (a n).val*(a m).val=0 := by
    have hl : star (a n).val*side M hfac hd n=star (a n).val := by
      simpa only [star_mul,(side_projection M hfac hd n).isSelfAdjoint.star_eq] using
        congrArg star ((a n).target_mul (side_projection M hfac hd n))
    calc
      _=(star (a n).val*side M hfac hd n)*(side M hfac hd m*(a m).val) := by
        rw [hl,(a m).target_mul (side_projection M hfac hd m)]
      _=star (a n).val*(side M hfac hd n*side M hfac hd m)*(a m).val := by noncomm_ring
      _=0 := by rw [side_cross M hfac hd n m hne,mul_zero,zero_mul]
  exact finite_no_replicas M hfac hfin heM he hen
    ⟨fun n => (a n).val,fun n => (a n).mem,hai,hac,fun n => (a n).mul_source he⟩
end DyadicCuts
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- EqualProjectionPartition
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace BigOperators
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
structure EqualPartition (M : VonNeumannAlgebra H) (ι : Type*) [Fintype ι] where
  base : H →L[ℂ] H
  base_mem : base∈M
  base_projection : IsStarProjection base
  v : ι → H →L[ℂ] H
  mem : ∀ i,v i∈M
  initial : ∀ i,star (v i)*v i=base
  source : ∀ i,v i*base=v i
  cross : ∀ i j,i≠j → star (v i)*v j=0
  total : ∑ i,v i*star (v i)=1
namespace EqualPartition
variable {M : VonNeumannAlgebra H} {ι : Type*} [Fintype ι]
variable (D : EqualPartition M ι)
local instance : DecidableEq ι := Classical.decEq ι
lemma triple (i : ι) : D.v i*star (D.v i)*D.v i=D.v i := by
  rw [mul_assoc,D.initial,D.source]
lemma final_projection (i : ι) : IsStarProjection (D.v i*star (D.v i)) :=
  ⟨by change (D.v i*star (D.v i))*(D.v i*star (D.v i))=D.v i*star (D.v i)
      rw [←mul_assoc,D.triple],IsSelfAdjoint.mul_star_self _⟩
lemma final_cross (i j : ι) (hij : i≠j) :
    (D.v i*star (D.v i))*(D.v j*star (D.v j))=0 := by
  rw [mul_assoc,←mul_assoc (star (D.v i)),D.cross i j hij,zero_mul,mul_zero]
def matrixHom : Matrix ι ι ℂ →⋆ₐ[ℂ] M := by
  classical
  let q : M := ⟨D.base,D.base_mem⟩
  let v : ι → M := fun i => ⟨D.v i,D.mem i⟩
  let p : ι → M := fun i => v i*star (v i)
  exact MatrixUnits.ofPartialIsometries q p v
    (fun i => Subtype.ext (D.initial i)) (fun _ => rfl)
    (fun i => Subtype.ext (D.source i)) (fun i => Subtype.ext (D.triple i))
    (fun i => IsSelfAdjoint.star_eq (IsSelfAdjoint.mul_star_self (v i)))
    (fun i j hij => Subtype.ext (D.final_cross i j hij))
    (Subtype.ext (by
      change M.toStarSubalgebra.subtype (∑ i,p i)=M.toStarSubalgebra.subtype 1
      rw [map_sum,map_one]
      exact D.total))
include D in
theorem exists_double (hfac : FactorCorner.IsFactor M)
    (hd : DiffuseProjection.HasNoMinimalProjections M) : Nonempty (EqualPartition M (ι × Bool)) := by
  classical
  obtain ⟨w,hww,hsum⟩ := diffuse_halving M hfac hd D.base_mem D.base_projection
  let a := w.initial
  let t : Bool → H →L[ℂ] H := fun b => if b then w.val else a
  have ha : IsStarProjection a := w.initial_projection
  have hti : ∀ b,star (t b)*t b=a := by
    intro b
    cases b <;> simp only [t,Bool.false_eq_true,↓reduceIte,ha.isSelfAdjoint.star_eq,
      ha.isIdempotentElem.eq]
    rfl
  have hts : ∀ b,t b*a=t b := by
    intro b
    cases b
    · exact ha.isIdempotentElem.eq
    · exact w.mul_initial
  have htb : ∀ b,D.base*t b=t b := by
    intro b
    cases b
    · exact (ha.le_iff_mul_eq_right D.base_projection).mp w.source_le
    · exact w.target_mul D.base_projection
  have htc : ∀ b c,b≠c → star (t b)*t c=0 := by
    intro b c hbc
    cases b <;> cases c
    · exact (hbc rfl).elim
    · simpa only [t,Bool.false_eq_true,↓reduceIte,ha.isSelfAdjoint.star_eq] using
        w.initial_mul_self_eq_zero hww
    · simpa only [t,Bool.false_eq_true,↓reduceIte,star_mul,star_zero,←show a=w.initial from rfl,ha.isSelfAdjoint.star_eq,star_star] using
        congrArg star (w.initial_mul_self_eq_zero hww)
    · exact (hbc rfl).elim
  have hsumt : (∑ b : Bool,t b*star (t b))=D.base := by
    simpa only [Fintype.sum_bool,t,Bool.false_eq_true,↓reduceIte,
      ha.isSelfAdjoint.star_eq,ha.isIdempotentElem.eq,add_comm,a,Link.final] using hsum
  refine ⟨⟨a,M.mul_mem (M.star_mem' w.mem) w.mem,ha,
    fun i => D.v i.1*t i.2,?_,?_,?_,?_,?_⟩⟩
  · intro i
    apply M.mul_mem (D.mem i.1)
    cases i.2
    · exact M.mul_mem (M.star_mem' w.mem) w.mem
    · exact w.mem
  · intro i
    rw [star_mul,show star (t i.2)*star (D.v i.1)*(D.v i.1*t i.2)=
      star (t i.2)*(star (D.v i.1)*D.v i.1)*t i.2 by noncomm_ring,
      D.initial,mul_assoc,htb,hti]
  · intro i
    rw [mul_assoc,hts]
  · intro i j hij
    rw [star_mul,show star (t i.2)*star (D.v i.1)*(D.v j.1*t j.2)=
      star (t i.2)*(star (D.v i.1)*D.v j.1)*t j.2 by noncomm_ring]
    by_cases he : i.1=j.1
    · rw [he,D.initial,mul_assoc,htb,htc i.2 j.2 (fun h => hij (Prod.ext he h))]
    · rw [D.cross i.1 j.1 he,mul_zero,zero_mul]
  · rw [Fintype.sum_prod_type]
    simp only [star_mul]
    calc
      _=∑ i,D.v i*(∑ b : Bool,t b*star (t b))*star (D.v i) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b hb
        noncomm_ring
      _=∑ i,D.v i*star (D.v i) := by simp only [hsumt,D.source]
      _=1 := D.total
def singleton (M : VonNeumannAlgebra H) : EqualPartition M Unit where
  base := 1
  base_mem := M.one_mem
  base_projection := IsStarProjection.one _
  v := fun _ => 1
  mem := fun _ => M.one_mem
  initial := by simp
  source := by simp
  cross := by intros; contradiction
  total := by simp
end EqualPartition
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- DyadicPartition
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace BigOperators
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace EqualPartition
variable {M : VonNeumannAlgebra H} {ι : Type*} [Fintype ι]
variable (D : EqualPartition M ι)
local instance : DecidableEq ι := Classical.decEq ι
def double (w : Link M D.base D.base) (hww : w.val*w.val=0)
    (hsum : w.initial+w.final=D.base) : EqualPartition M (ι × Bool) := by
  classical
  let a := w.initial
  let t : Bool → H →L[ℂ] H := fun b => if b then w.val else a
  have ha : IsStarProjection a := w.initial_projection
  have hti : ∀ b,star (t b)*t b=a := by
    intro b
    cases b <;> simp only [t,Bool.false_eq_true,↓reduceIte,ha.isSelfAdjoint.star_eq,
      ha.isIdempotentElem.eq]
    rfl
  have hts : ∀ b,t b*a=t b := by
    intro b
    cases b
    · exact ha.isIdempotentElem.eq
    · exact w.mul_initial
  have htb : ∀ b,D.base*t b=t b := by
    intro b
    cases b
    · exact (ha.le_iff_mul_eq_right D.base_projection).mp w.source_le
    · exact w.target_mul D.base_projection
  have htc : ∀ b c,b≠c → star (t b)*t c=0 := by
    intro b c hbc
    cases b <;> cases c
    · exact (hbc rfl).elim
    · simpa only [t,Bool.false_eq_true,↓reduceIte,ha.isSelfAdjoint.star_eq] using
        w.initial_mul_self_eq_zero hww
    · simpa only [t,Bool.false_eq_true,↓reduceIte,star_mul,star_zero,←show a=w.initial from rfl,ha.isSelfAdjoint.star_eq,star_star] using
        congrArg star (w.initial_mul_self_eq_zero hww)
    · exact (hbc rfl).elim
  have hsumt : (∑ b : Bool,t b*star (t b))=D.base := by
    simpa only [Fintype.sum_bool,t,Bool.false_eq_true,↓reduceIte,
      ha.isSelfAdjoint.star_eq,ha.isIdempotentElem.eq,add_comm,a,Link.final] using hsum
  refine ⟨a,M.mul_mem (M.star_mem' w.mem) w.mem,ha,
    fun i => D.v i.1*t i.2,?_,?_,?_,?_,?_⟩
  · intro i
    apply M.mul_mem (D.mem i.1)
    cases i.2
    · exact M.mul_mem (M.star_mem' w.mem) w.mem
    · exact w.mem
  · intro i
    rw [star_mul,show star (t i.2)*star (D.v i.1)*(D.v i.1*t i.2)=
      star (t i.2)*(star (D.v i.1)*D.v i.1)*t i.2 by noncomm_ring,
      D.initial,mul_assoc,htb,hti]
  · intro i
    rw [mul_assoc,hts]
  · intro i j hij
    rw [star_mul,show star (t i.2)*star (D.v i.1)*(D.v j.1*t j.2)=
      star (t i.2)*(star (D.v i.1)*D.v j.1)*t j.2 by noncomm_ring]
    by_cases he : i.1=j.1
    · rw [he,D.initial,mul_assoc,htb,htc i.2 j.2 (fun h => hij (Prod.ext he h))]
    · rw [D.cross i.1 j.1 he,mul_zero,zero_mul]
  · rw [Fintype.sum_prod_type]
    simp only [star_mul]
    calc
      _=∑ i,D.v i*(∑ b : Bool,t b*star (t b))*star (D.v i) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b hb
        noncomm_ring
      _=∑ i,D.v i*star (D.v i) := by simp only [hsumt,D.source]
      _=1 := D.total
lemma double_base (w : Link M D.base D.base) (hww : w.val*w.val=0)
    (hsum : w.initial+w.final=D.base) : (D.double w hww hsum).base=w.initial := rfl
lemma double_val (w : Link M D.base D.base) (hww : w.val*w.val=0)
    (hsum : w.initial+w.final=D.base) (i : ι) (b : Bool) :
    (D.double w hww hsum).v (i,b)=D.v i*(if b then w.val else w.initial) := rfl
lemma base_ne_zero [Nontrivial H] : D.base≠0 := by
  intro hz
  have hv : ∀ i,D.v i=0 := by
    intro i
    simpa only [hz,mul_zero] using (D.source i).symm
  have hone : (1 : H →L[ℂ] H)=0 := by
    rw [←D.total]
    simp only [hv,zero_mul,Finset.sum_const_zero]
  exact one_ne_zero hone
end EqualPartition
namespace DyadicPartition
variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M)
def Index : ℕ → Type
  | 0 => Unit
  | n+1 => Index n × Bool
instance indexFintype : (n : ℕ) → Fintype (Index n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd (Index n) Bool (indexFintype n) inferInstance
instance indexNonempty : (n : ℕ) → Nonempty (Index n)
  | 0 => inferInstanceAs (Nonempty Unit)
  | n+1 => @instNonemptyProd (Index n) Bool (indexNonempty n) inferInstance
def partition : (n : ℕ) → EqualPartition M (Index n)
  | 0 => EqualPartition.singleton M
  | n+1 =>
    let D := partition n
    let e : ProjectionIn M := ⟨D.base,D.base_mem,D.base_projection⟩
    D.double (DyadicCuts.half M hfac hd e) (DyadicCuts.half_square M hfac hd e)
      (DyadicCuts.half_sum M hfac hd e)
lemma cardinality (n : ℕ) : Fintype.card (Index n)=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Index n × Bool)=2^(n+1)
    rw [Fintype.card_prod,Fintype.card_bool,ih,pow_succ]
lemma base_eq_cut (n : ℕ) : (partition M hfac hd n).base=(DyadicCuts.cut M hfac hd n).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (DyadicCuts.half M hfac hd ⟨(partition M hfac hd n).base,_,_⟩).initial=_
    have he : (⟨(partition M hfac hd n).base,(partition M hfac hd n).base_mem,
      (partition M hfac hd n).base_projection⟩ : ProjectionIn M)=DyadicCuts.cut M hfac hd n := by
      cases h : DyadicCuts.cut M hfac hd n
      simp only [h] at ih
      cases ih
      rfl
    rw [he]
    rfl
lemma exists_base_subEquivalent [TopologicalSpace.SeparableSpace H]
    (hfin : IsFiniteAlgebra M) {e : H →L[ℂ] H}
    (heM : e∈M) (he : IsStarProjection e) (hen : e≠0) :
    ∃ n,SubEquivalent M (partition M hfac hd n).base e := by
  obtain ⟨n,hn⟩ := DyadicCuts.exists_subEquivalent M hfac hd hfin heM he hen
  exact ⟨n,by rwa [base_eq_cut]⟩
end DyadicPartition
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- ProjectionAddition
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Link
variable {M : VonNeumannAlgebra H} {e f e' f' : H →L[ℂ] H}
def orthogonalSum (v : Link M e f) (w : Link M e' f')
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (he' : IsStarProjection e') (hf' : IsStarProjection f')
    (hes : e*e'=0) (hfs : f*f'=0) (hvi : v.initial=e) : Link M (e+e') (f+f') := by
  let b : Link M (e+e') (f+f') :=
    ⟨v.val,v.mem,v.triple,v.source_le.trans (le_add_of_nonneg_right he'.nonneg),
      v.target_le.trans (le_add_of_nonneg_right hf'.nonneg)⟩
  have hbi : b.initial=e := hvi
  let c : Link M ((e+e')-b.initial) ((f+f')-b.final) :=
    ⟨w.val,w.mem,w.triple,by simpa only [hbi,add_sub_cancel_left] using w.source_le,
      w.target_le.trans (by
        apply le_sub_iff_add_le.mpr
        change f' + v.final ≤ f + f'
        have hv : v.final ≤ f := v.target_le
        calc
          f' + v.final = v.final + f' := add_comm _ _
          _ ≤ f+f' := add_le_add hv le_rfl)⟩
  exact b.extend (he.add he' hes) (hf.add hf' hfs) c
lemma orthogonalSum_initial (v : Link M e f) (w : Link M e' f')
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (he' : IsStarProjection e') (hf' : IsStarProjection f')
    (hes : e*e'=0) (hfs : f*f'=0) (hvi : v.initial=e) :
    (v.orthogonalSum w he hf he' hf' hes hfs hvi).initial=v.initial+w.initial := by
  apply Link.extend_initial
  · exact he.add he' hes
  · exact hf.add hf' hfs
lemma orthogonalSum_final (v : Link M e f) (w : Link M e' f')
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (he' : IsStarProjection e') (hf' : IsStarProjection f')
    (hes : e*e'=0) (hfs : f*f'=0) (hvi : v.initial=e) :
    (v.orthogonalSum w he hf he' hf' hes hfs hvi).final=v.final+w.final := by
  apply Link.extend_final
  · exact he.add he' hes
  · exact hf.add hf' hfs
end Link
lemma SubEquivalent.orthogonal_add {M : VonNeumannAlgebra H} {e f e' f' : H →L[ℂ] H}
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (he' : IsStarProjection e') (hf' : IsStarProjection f')
    (hes : e*e'=0) (hfs : f*f'=0)
    (h : SubEquivalent M e f) (k : SubEquivalent M e' f') :
    SubEquivalent M (e+e') (f+f') := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw⟩ := k
  exact ⟨v.orthogonalSum w he hf he' hf' hes hfs hv,
    (v.orthogonalSum_initial w he hf he' hf' hes hfs hv).trans (by rw [hv,hw])⟩
lemma Equivalent.orthogonal_add {M : VonNeumannAlgebra H} {e f e' f' : H →L[ℂ] H}
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (he' : IsStarProjection e') (hf' : IsStarProjection f')
    (hes : e*e'=0) (hfs : f*f'=0)
    (h : Equivalent M e f) (k : Equivalent M e' f') :
    Equivalent M (e+e') (f+f') := by
  obtain ⟨v,hvi,hvf⟩ := h
  obtain ⟨w,hwi,hwf⟩ := k
  exact ⟨v.orthogonalSum w he hf he' hf' hes hfs hvi,
    (v.orthogonalSum_initial w he hf he' hf' hes hfs hvi).trans (by rw [hvi,hwi]),
    (v.orthogonalSum_final w he hf he' hf' hes hfs hvi).trans (by rw [hvf,hwf])⟩
theorem subEquivalent_unitary (M : VonNeumannAlgebra H)
    (hfac : FactorCorner.IsFactor M) (hfin : IsFiniteAlgebra M)
    {e f : H →L[ℂ] H} (heM : e∈M) (he : IsStarProjection e)
    (h : SubEquivalent M e f) :
    ∃ u∈M,star u*u=1 ∧ u*star u=1 ∧ u*e*star u≤f := by
  obtain ⟨v,hvi⟩ := h
  obtain ⟨u,hu,hui,huf,huv⟩ := finite_unitary_extension M hfac hfin
    heM (M.mul_mem v.mem (M.star_mem' v.mem)) he v.final_projection
    (⟨v.val,v.mem,v.triple,v.source_le,le_rfl⟩ : Link M e v.final) hvi rfl
  have heq : u*e*star u=v.final := by
    calc
      _=(u*e)*star (u*e) := by rw [star_mul,he.isSelfAdjoint.star_eq,←mul_assoc,
        mul_assoc u e e,he.isIdempotentElem.eq]
      _=v.final := by rw [huv]; rfl
  exact ⟨u,hu,hui,huf,heq ▸ v.target_le⟩
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- ProjectionSumEquivalence
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace BigOperators
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}
lemma orthogonal_sum_projection (e : ι → H →L[ℂ] H)
    (he : ∀ i,IsStarProjection (e i)) (hc : ∀ i j,i≠j → e i*e j=0)
    (s : Finset ι) : IsStarProjection (∑ i∈s,e i) := by
  classical
  constructor
  · change (∑ i∈s,e i)*(∑ i∈s,e i)=∑ i∈s,e i
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i hi]
    · exact (he i).isIdempotentElem.eq
    · intro j hj hne
      exact hc i j hne.symm
  · change star (∑ i∈s,e i)=∑ i∈s,e i
    rw [star_sum]
    exact Finset.sum_congr rfl (fun i _ => (he i).isSelfAdjoint.star_eq)
omit [CompleteSpace H] in
lemma orthogonal_mul_sum_eq_zero (e : ι → H →L[ℂ] H)
    (hc : ∀ i j,i≠j → e i*e j=0) (s : Finset ι) {i : ι} (hi : i∉s) :
    e i*(∑ j∈s,e j)=0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro j hj
  exact hc i j (fun h => hi (h ▸ hj))
lemma Equivalent.finset_sum {M : VonNeumannAlgebra H} (e f : ι → H →L[ℂ] H)
    (he : ∀ i,IsStarProjection (e i)) (hf : ∀ i,IsStarProjection (f i))
    (hec : ∀ i j,i≠j → e i*e j=0) (hfc : ∀ i j,i≠j → f i*f j=0)
    (h : ∀ i,Equivalent M (e i) (f i)) (s : Finset ι) :
    Equivalent M (∑ i∈s,e i) (∑ i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using equivalent_refl M.zero_mem (IsStarProjection.zero _)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).orthogonal_add (he i) (hf i)
      (orthogonal_sum_projection e he hec s) (orthogonal_sum_projection f hf hfc s)
      (orthogonal_mul_sum_eq_zero e hec s hi) (orthogonal_mul_sum_eq_zero f hfc s hi) ih
lemma SubEquivalent.finset_sum {M : VonNeumannAlgebra H} (e f : ι → H →L[ℂ] H)
    (he : ∀ i,IsStarProjection (e i)) (hf : ∀ i,IsStarProjection (f i))
    (hec : ∀ i j,i≠j → e i*e j=0) (hfc : ∀ i j,i≠j → f i*f j=0)
    (h : ∀ i,SubEquivalent M (e i) (f i)) (s : Finset ι) :
    SubEquivalent M (∑ i∈s,e i) (∑ i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      subEquivalent_of_le M.zero_mem (IsStarProjection.zero (H →L[ℂ] H)) (le_refl 0)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).orthogonal_add (he i) (hf i)
      (orthogonal_sum_projection e he hec s) (orthogonal_sum_projection f hf hfc s)
      (orthogonal_mul_sum_eq_zero e hec s hi) (orthogonal_mul_sum_eq_zero f hfc s hi) ih
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- EqualPartitionSums
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace BigOperators
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace EqualPartition
variable {M : VonNeumannAlgebra H} {ι : Type*} [Fintype ι]
variable (D : EqualPartition M ι)
local instance equalPartitionSumsDecidableEq : DecidableEq ι := Classical.decEq ι
def piece (i : ι) : H →L[ℂ] H := D.v i*star (D.v i)
def part (s : Finset ι) : H →L[ℂ] H := ∑ i∈s,D.piece i
lemma piece_mem (i : ι) : D.piece i∈M := M.mul_mem (D.mem i) (M.star_mem' (D.mem i))
lemma piece_projection (i : ι) : IsStarProjection (D.piece i) := D.final_projection i
lemma piece_cross (i j : ι) (hij : i≠j) : D.piece i*D.piece j=0 := D.final_cross i j hij
lemma part_mem (s : Finset ι) : D.part s∈M := M.sum_mem (fun i _ => D.piece_mem i)
lemma part_projection (s : Finset ι) : IsStarProjection (D.part s) :=
  orthogonal_sum_projection D.piece D.piece_projection D.piece_cross s
@[simp] lemma part_empty : D.part ∅=0 := by simp [part]
@[simp] lemma part_univ : D.part Finset.univ=1 := D.total
@[simp] lemma part_singleton (i : ι) : D.part {i}=D.piece i := by simp [part]
lemma part_insert (s : Finset ι) {i : ι} (hi : i∉s) : D.part (insert i s)=D.piece i+D.part s := by
  exact Finset.sum_insert hi
lemma part_mono {s t : Finset ι} (hst : s⊆t) : D.part s≤D.part t := by
  apply Finset.sum_le_sum_of_subset_of_nonneg hst
  intro i _ _
  exact (D.piece_projection i).nonneg
lemma part_le_one (s : Finset ι) : D.part s≤1 := by
  simpa only [D.part_univ] using D.part_mono (Finset.subset_univ s)
lemma part_cross {s t : Finset ι} (hst : Disjoint s t) : D.part s*D.part t=0 := by
  rw [part,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i hi
  apply orthogonal_mul_sum_eq_zero D.piece D.piece_cross t
  exact fun ht => (Finset.disjoint_left.mp hst) hi ht
lemma base_equiv_piece (i : ι) : Equivalent M D.base (D.piece i) := by
  exact ⟨⟨D.v i,D.mem i,D.triple i,(D.initial i).le,le_rfl⟩,D.initial i,rfl⟩
lemma piece_equiv (i j : ι) : Equivalent M (D.piece i) (D.piece j) :=
  (D.base_equiv_piece i).symm.trans (D.piece_projection i) D.base_projection (D.base_equiv_piece j)
lemma part_equiv_of_card_eq (s t : Finset ι) (hst : s.card=t.card) :
    Equivalent M (D.part s) (D.part t) := by
  let f : s ≃ t := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hst)
  have h := Equivalent.finset_sum (M:=M) (fun i : s => D.piece i.val)
    (fun i : s => D.piece (f i).val)
    (fun i => D.piece_projection i.val) (fun i => D.piece_projection (f i).val)
    (fun i j hne => D.piece_cross i.val j.val (fun h => hne (Subtype.ext h)))
    (fun i j hne => D.piece_cross (f i).val (f j).val
      (fun h => hne (f.injective (Subtype.ext h))))
    (fun i => D.piece_equiv i.val (f i).val) Finset.univ
  have hf : (∑ i : s,D.piece (f i).val)=D.part t := by
    exact (f.sum_comp (fun j : t => D.piece j.val)).trans (Finset.sum_coe_sort t D.piece)
  simpa only [part,Finset.sum_coe_sort,hf] using h
lemma part_subEquivalent_of_card_le (s t : Finset ι) (hst : s.card≤t.card) :
    SubEquivalent M (D.part s) (D.part t) := by
  obtain ⟨r,hrt,hr⟩ := Finset.exists_subset_card_eq hst
  exact (D.part_equiv_of_card_eq s r hr.symm).subEquivalent.trans
    (D.part_projection s) (D.part_projection r)
    (subEquivalent_of_le (D.part_mem r) (D.part_projection r) (D.part_mono hrt))
lemma piece_ne_zero [Nontrivial H] (i : ι) : D.piece i≠0 := by
  intro hz
  have hv : D.v i=0 := by
    have ht := D.triple i
    change D.piece i*D.v i=D.v i at ht
    simpa only [hz,zero_mul] using ht.symm
  exact D.base_ne_zero (by rw [←D.initial i,hv,star_zero,zero_mul])
lemma part_ne_zero_of_nonempty [Nontrivial H] {s : Finset ι} (hs : s.Nonempty) : D.part s≠0 := by
  obtain ⟨i,hi⟩ := hs
  intro hz
  have hle : D.piece i≤D.part s := by
    simpa only [D.part_singleton] using D.part_mono (Finset.singleton_subset_iff.mpr hi)
  exact D.piece_ne_zero i (le_antisymm (hz ▸ hle) (D.piece_projection i).nonneg)
end EqualPartition
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- PartitionRankComparison
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace BigOperators
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace EqualPartition
variable {M : VonNeumannAlgebra H} {ι : Type*} [Fintype ι]
variable (D : EqualPartition M ι)
local instance : DecidableEq ι := Classical.decEq ι
lemma piece_mul_part_of_mem (s : Finset ι) {i : ι} (hi : i∈s) :
    D.piece i*D.part s=D.piece i := by
  rw [part,Finset.mul_sum,Finset.sum_eq_single_of_mem i hi]
  · exact (D.piece_projection i).isIdempotentElem.eq
  · intro j hj hne
    exact D.piece_cross i j hne.symm
lemma piece_mul_part_of_not_mem (s : Finset ι) {i : ι} (hi : i∉s) :
    D.piece i*D.part s=0 := orthogonal_mul_sum_eq_zero D.piece D.piece_cross s hi
lemma part_injective [Nontrivial H] : Function.Injective D.part := by
  intro s t hst
  apply Finset.ext
  intro i
  constructor
  · intro hi
    by_contra ht
    have h := D.piece_mul_part_of_mem s hi
    rw [hst,D.piece_mul_part_of_not_mem t ht] at h
    exact D.piece_ne_zero i h.symm
  · intro hi
    by_contra hs
    have h := D.piece_mul_part_of_mem t hi
    rw [←hst,D.piece_mul_part_of_not_mem s hs] at h
    exact D.piece_ne_zero i h.symm
lemma card_le_of_part_subEquivalent [Nontrivial H] (hfin : IsFiniteAlgebra M)
    (s t : Finset ι) (h : SubEquivalent M (D.part s) (D.part t)) : s.card≤t.card := by
  by_contra hle
  have hlt : t.card<s.card := Nat.lt_of_not_ge hle
  obtain ⟨r,hrs,hr⟩ := Finset.exists_subset_card_eq hlt.le
  have htr := (D.part_equiv_of_card_eq t r hr.symm).subEquivalent
  have hsr : SubEquivalent M (D.part s) (D.part r) :=
    h.trans (D.part_projection s) (D.part_projection t) htr
  have heq : D.part r=D.part s := finite_subEquivalent_antisymm_of_le hfin
    (D.part_mem s) (D.part_projection s) (D.part_mono hrs) hsr
  have hrc : r.card=s.card := congrArg Finset.card (D.part_injective heq)
  omega
lemma part_subEquivalent_iff_card_le [Nontrivial H] (hfin : IsFiniteAlgebra M)
    (s t : Finset ι) : SubEquivalent M (D.part s) (D.part t) ↔ s.card≤t.card :=
  ⟨D.card_le_of_part_subEquivalent hfin s t,D.part_subEquivalent_of_card_le s t⟩
lemma part_equivalent_iff_card_eq [Nontrivial H] (hfin : IsFiniteAlgebra M)
    (s t : Finset ι) : Equivalent M (D.part s) (D.part t) ↔ s.card=t.card := by
  constructor
  · intro h
    exact Nat.le_antisymm (D.card_le_of_part_subEquivalent hfin s t h.subEquivalent)
      (D.card_le_of_part_subEquivalent hfin t s h.symm.subEquivalent)
  · exact D.part_equiv_of_card_eq s t
end EqualPartition
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- PartitionRank
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace BigOperators
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace EqualPartition
variable {M : VonNeumannAlgebra H} {ι : Type*} [Fintype ι]
variable (D : EqualPartition M ι)
local instance partitionRankDecidableEq : DecidableEq ι := Classical.decEq ι
def rank (e : H →L[ℂ] H) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => ∃ s : Finset ι,s.card=k ∧ SubEquivalent M (D.part s) e)
    (Fintype.card ι)
lemma rank_le_card (e : H →L[ℂ] H) : D.rank e≤Fintype.card ι := by
  classical
  exact Nat.findGreatest_le _
lemma exists_rank (e : H →L[ℂ] H) (he : IsStarProjection e) :
    ∃ s : Finset ι,s.card=D.rank e ∧ SubEquivalent M (D.part s) e := by
  classical
  apply Nat.findGreatest_spec (P := fun k => ∃ s : Finset ι, s.card=k ∧ SubEquivalent M (D.part s) e)
    (Nat.zero_le (Fintype.card ι))
  exact ⟨∅,by simp,by simpa only [D.part_empty] using
    subEquivalent_of_le M.zero_mem (IsStarProjection.zero _) he.nonneg⟩
lemma card_le_rank_of_subEquivalent {e : H →L[ℂ] H} (s : Finset ι)
    (h : SubEquivalent M (D.part s) e) : s.card≤D.rank e := by
  classical
  exact Nat.le_findGreatest (Finset.card_le_univ s) ⟨s,rfl,h⟩
lemma part_subEquivalent_of_card_le_rank {e : H →L[ℂ] H} (he : IsStarProjection e)
    (s : Finset ι) (hs : s.card≤D.rank e) : SubEquivalent M (D.part s) e := by
  obtain ⟨t,ht,hte⟩ := D.exists_rank e he
  exact (D.part_subEquivalent_of_card_le s t (ht ▸ hs)).trans
    (D.part_projection s) (D.part_projection t) hte
lemma part_subEquivalent_iff_card_le_rank {e : H →L[ℂ] H} (he : IsStarProjection e)
    (s : Finset ι) : SubEquivalent M (D.part s) e ↔ s.card≤D.rank e :=
  ⟨D.card_le_rank_of_subEquivalent s,D.part_subEquivalent_of_card_le_rank he s⟩
lemma rank_mono_subEquivalent {e f : H →L[ℂ] H}
    (he : IsStarProjection e) (h : SubEquivalent M e f) : D.rank e≤D.rank f := by
  obtain ⟨s,hs,hse⟩ := D.exists_rank e he
  rw [←hs]
  exact D.card_le_rank_of_subEquivalent s (hse.trans (D.part_projection s) he h)
lemma rank_congr_equivalent {e f : H →L[ℂ] H}
    (he : IsStarProjection e) (hf : IsStarProjection f) (h : Equivalent M e f) : D.rank e=D.rank f :=
  Nat.le_antisymm (D.rank_mono_subEquivalent he h.subEquivalent)
    (D.rank_mono_subEquivalent hf h.symm.subEquivalent)
lemma rank_mono {e f : H →L[ℂ] H} (heM : e∈M) (he : IsStarProjection e) (hef : e≤f) :
    D.rank e≤D.rank f := D.rank_mono_subEquivalent he (subEquivalent_of_le heM he hef)
lemma rank_part [Nontrivial H] (hfin : IsFiniteAlgebra M) (s : Finset ι) : D.rank (D.part s)=s.card := by
  obtain ⟨t,ht,hts⟩ := D.exists_rank (D.part s) (D.part_projection s)
  apply Nat.le_antisymm
  · rw [←ht]
    exact D.card_le_of_part_subEquivalent hfin t s hts
  · exact D.card_le_rank_of_subEquivalent s
      (subEquivalent_of_le (D.part_mem s) (D.part_projection s) le_rfl)
lemma rank_one : D.rank 1=Fintype.card ι := by
  apply Nat.le_antisymm (D.rank_le_card 1)
  simpa only [Finset.card_univ] using D.card_le_rank_of_subEquivalent Finset.univ
    (subEquivalent_of_le (D.part_mem Finset.univ) (D.part_projection Finset.univ)
      (D.part_univ.le))
lemma rank_zero [Nontrivial H] (hfin : IsFiniteAlgebra M) : D.rank 0=0 := by
  simpa only [D.part_empty,Finset.card_empty] using D.rank_part hfin ∅
end EqualPartition
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- DyadicRankStep
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace BigOperators
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace EqualPartition
variable {M : VonNeumannAlgebra H} {ι : Type*} [Fintype ι]
variable (D : EqualPartition M ι)
local instance : DecidableEq ι := Classical.decEq ι
variable (w : Link M D.base D.base) (hww : w.val*w.val=0) (hsum : w.initial+w.final=D.base)
lemma double_piece_sum (i : ι) :
    (∑ b : Bool,(D.double w hww hsum).piece (i,b))=D.piece i := by
  rw [Fintype.sum_bool]
  simp only [piece,double_val,Bool.false_eq_true,↓reduceIte,star_mul,
    w.initial_projection.isSelfAdjoint.star_eq]
  have hi : w.initial*w.initial=w.initial := w.initial_projection.isIdempotentElem.eq
  calc
    _=D.v i*(w.final+w.initial*w.initial)*star (D.v i) := by
      dsimp only [Link.final]
      noncomm_ring
    _=D.v i*D.base*star (D.v i) := by rw [hi,add_comm w.final,hsum]
    _=D.piece i := by rw [D.source]; rfl
lemma double_part (s : Finset ι) :
    (D.double w hww hsum).part ((s ×ˢ Finset.univ))=D.part s := by
  change (∑ j∈(s ×ˢ Finset.univ),(D.double w hww hsum).piece j)=_
  rw [Finset.sum_product]
  simp only [double_piece_sum]
  rfl
lemma double_rank_lower {e : H →L[ℂ] H} (he : IsStarProjection e) :
    2*D.rank e≤(D.double w hww hsum).rank e := by
  obtain ⟨s,hs,hse⟩ := D.exists_rank e he
  have h := (D.double w hww hsum).card_le_rank_of_subEquivalent ((s ×ˢ Finset.univ))
    (by rwa [D.double_part w hww hsum])
  simpa only [Finset.card_product,Finset.card_univ,Fintype.card_bool,hs,Nat.mul_comm] using h
lemma double_rank_upper {e : H →L[ℂ] H} (he : IsStarProjection e) :
    (D.double w hww hsum).rank e≤2*D.rank e+1 := by
  by_cases hk : D.rank e=Fintype.card ι
  · have h := (D.double w hww hsum).rank_le_card e
    rw [Fintype.card_prod,Fintype.card_bool] at h
    omega
  have hklt : D.rank e<Fintype.card ι := lt_of_le_of_ne (D.rank_le_card e) hk
  obtain ⟨s,hsu,hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (by
    simpa only [Finset.card_univ] using Nat.succ_le_of_lt hklt)
  by_contra hnot
  have hnew : (s ×ˢ (Finset.univ : Finset Bool)).card≤(D.double w hww hsum).rank e := by
    rw [Finset.card_product,Finset.card_univ,Fintype.card_bool,hs]
    omega
  have hse : SubEquivalent M (D.part s) e := by
    have h := (D.double w hww hsum).part_subEquivalent_of_card_le_rank he
      ((s ×ˢ Finset.univ)) hnew
    rwa [D.double_part w hww hsum] at h
  have h := D.card_le_rank_of_subEquivalent s hse
  omega
end EqualPartition
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- DyadicDimension
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology
open Filter
namespace Kadison.PartialIsometryOrder.DyadicPartition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M)
def lower (e : H →L[ℂ] H) (n : ℕ) : ℝ :=
  ((partition M hfac hd n).rank e : ℝ)/(2:ℝ)^n
def upper (e : H →L[ℂ] H) (n : ℕ) : ℝ :=
  (((partition M hfac hd n).rank e : ℝ)+1)/(2:ℝ)^n
def dimension (e : H →L[ℂ] H) : ℝ := sSup (Set.range (lower M hfac hd e))
lemma lower_nonneg (e : H →L[ℂ] H) (n : ℕ) : 0≤lower M hfac hd e n :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)
lemma lower_le_one (e : H →L[ℂ] H) (n : ℕ) : lower M hfac hd e n≤1 := by
  apply (div_le_one (by positivity : (0:ℝ)<2^n)).mpr
  have h := (partition M hfac hd n).rank_le_card e
  rw [cardinality] at h
  exact_mod_cast h
lemma lower_le_upper (e : H →L[ℂ] H) (n : ℕ) : lower M hfac hd e n≤upper M hfac hd e n := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith
lemma rank_succ_lower {e : H →L[ℂ] H} (he : IsStarProjection e) (n : ℕ) :
    2*(partition M hfac hd n).rank e≤(partition M hfac hd (n+1)).rank e := by
  let D := partition M hfac hd n
  let p : ProjectionIn M := ⟨D.base,D.base_mem,D.base_projection⟩
  change 2*D.rank e≤(D.double (DyadicCuts.half M hfac hd p)
    (DyadicCuts.half_square M hfac hd p) (DyadicCuts.half_sum M hfac hd p)).rank e
  exact D.double_rank_lower (DyadicCuts.half M hfac hd p)
    (DyadicCuts.half_square M hfac hd p) (DyadicCuts.half_sum M hfac hd p) he
lemma rank_succ_upper {e : H →L[ℂ] H} (he : IsStarProjection e) (n : ℕ) :
    (partition M hfac hd (n+1)).rank e≤2*(partition M hfac hd n).rank e+1 := by
  let D := partition M hfac hd n
  let p : ProjectionIn M := ⟨D.base,D.base_mem,D.base_projection⟩
  change (D.double (DyadicCuts.half M hfac hd p)
    (DyadicCuts.half_square M hfac hd p) (DyadicCuts.half_sum M hfac hd p)).rank e≤2*D.rank e+1
  exact D.double_rank_upper (DyadicCuts.half M hfac hd p)
    (DyadicCuts.half_square M hfac hd p) (DyadicCuts.half_sum M hfac hd p) he
lemma lower_monotone {e : H →L[ℂ] H} (he : IsStarProjection e) : Monotone (lower M hfac hd e) := by
  apply monotone_nat_of_le_succ
  intro n
  have h : (2:ℝ)*(partition M hfac hd n).rank e≤(partition M hfac hd (n+1)).rank e :=
    by exact_mod_cast rank_succ_lower M hfac hd he n
  dsimp only [lower]
  rw [pow_succ]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [pow_pos (by norm_num : (0:ℝ)<2) n]
lemma upper_antitone {e : H →L[ℂ] H} (he : IsStarProjection e) : Antitone (upper M hfac hd e) := by
  apply antitone_nat_of_succ_le
  intro n
  have h : ((partition M hfac hd (n+1)).rank e:ℝ)≤2*(partition M hfac hd n).rank e+1 :=
    by exact_mod_cast rank_succ_upper M hfac hd he n
  dsimp only [upper]
  rw [pow_succ]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [pow_pos (by norm_num : (0:ℝ)<2) n]
lemma lower_le_dimension (e : H →L[ℂ] H) (n : ℕ) :
    lower M hfac hd e n≤dimension M hfac hd e :=
  le_csSup ⟨1,by rintro _ ⟨k,rfl⟩; exact lower_le_one M hfac hd e k⟩ ⟨n,rfl⟩
lemma dimension_le_upper {e : H →L[ℂ] H} (he : IsStarProjection e) (n : ℕ) :
    dimension M hfac hd e≤upper M hfac hd e n := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k,rfl⟩
  rcases le_total k n with h|h
  · exact (lower_monotone M hfac hd he h).trans (lower_le_upper M hfac hd e n)
  · exact (lower_le_upper M hfac hd e k).trans (upper_antitone M hfac hd he h)
lemma dimension_nonneg (e : H →L[ℂ] H) : 0≤dimension M hfac hd e :=
  (lower_nonneg M hfac hd e 0).trans (lower_le_dimension M hfac hd e 0)
lemma dimension_le_one (e : H →L[ℂ] H) : dimension M hfac hd e≤1 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k,rfl⟩
  exact lower_le_one M hfac hd e k
lemma upper_sub_lower (e : H →L[ℂ] H) (n : ℕ) :
    upper M hfac hd e n-lower M hfac hd e n=(1:ℝ)/2^n := by
  dsimp only [upper,lower]
  rw [←sub_div]
  congr 1
  ring
lemma lower_tendsto_dimension {e : H →L[ℂ] H} (he : IsStarProjection e) :
    Tendsto (lower M hfac hd e) atTop (𝓝 (dimension M hfac hd e)) := by
  exact tendsto_atTop_ciSup (lower_monotone M hfac hd he)
    ⟨1,by rintro _ ⟨k,rfl⟩; exact lower_le_one M hfac hd e k⟩
lemma dimension_mono_subEquivalent {e f : H →L[ℂ] H} (he : IsStarProjection e)
    (h : SubEquivalent M e f) : dimension M hfac hd e≤dimension M hfac hd f := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k,rfl⟩
  apply le_trans _ (lower_le_dimension M hfac hd f k)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (partition M hfac hd k).rank_mono_subEquivalent he h
lemma dimension_congr_equivalent {e f : H →L[ℂ] H}
    (he : IsStarProjection e) (hf : IsStarProjection f) (h : Equivalent M e f) :
    dimension M hfac hd e=dimension M hfac hd f := by
  apply le_antisymm
  · exact dimension_mono_subEquivalent M hfac hd he h.subEquivalent
  · exact dimension_mono_subEquivalent M hfac hd hf h.symm.subEquivalent
lemma dimension_one : dimension M hfac hd 1=1 := by
  apply le_antisymm (dimension_le_one M hfac hd 1)
  have h := lower_le_dimension M hfac hd 1 0
  simpa only [lower,EqualPartition.rank_one,cardinality,pow_zero,Nat.cast_one,div_one] using h
lemma dimension_zero [Nontrivial H] (hfin : IsFiniteAlgebra M) : dimension M hfac hd 0=0 := by
  apply le_antisymm _ (dimension_nonneg M hfac hd 0)
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k,rfl⟩
  simp only [lower,EqualPartition.rank_zero _ hfin,Nat.cast_zero,zero_div,le_refl]
lemma dimension_pos [Nontrivial H] [TopologicalSpace.SeparableSpace H]
    (hfin : IsFiniteAlgebra M) {e : H →L[ℂ] H}
    (heM : e∈M) (he : IsStarProjection e) (hen : e≠0) : 0<dimension M hfac hd e := by
  obtain ⟨n,hn⟩ := exists_base_subEquivalent M hfac hd hfin heM he hen
  obtain ⟨i⟩ := (inferInstance : Nonempty (Index n))
  let D := partition M hfac hd n
  have hi : SubEquivalent M (D.piece i) e :=
    (D.base_equiv_piece i).symm.subEquivalent.trans (D.piece_projection i) D.base_projection hn
  have hk : 1≤D.rank e := by
    simpa only [Finset.card_singleton] using D.card_le_rank_of_subEquivalent {i}
      (by simpa only [D.part_singleton] using hi)
  apply lt_of_lt_of_le _ (lower_le_dimension M hfac hd e n)
  apply div_pos _ (by positivity)
  exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
end Kadison.PartialIsometryOrder.DyadicPartition
end
end
end
end OAI
-- ProjectionComplements
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma conjugate_projection {e u : H →L[ℂ] H} (he : IsStarProjection e)
    (hui : star u*u=1) : IsStarProjection (u*e*star u) := by
  constructor
  · change (u*e*star u)*(u*e*star u)=u*e*star u
    calc
      _=u*e*(star u*u)*e*star u := by noncomm_ring
      _=u*e*star u := by rw [hui,mul_one,mul_assoc u e e,he.isIdempotentElem.eq]
  · change star (u*e*star u)=u*e*star u
    simp only [star_mul,star_star,he.isSelfAdjoint.star_eq,mul_assoc]
lemma equivalent_conjugate {M : VonNeumannAlgebra H} {e u : H →L[ℂ] H}
    (heM : e∈M) (huM : u∈M) (he : IsStarProjection e) (hui : star u*u=1) :
    Equivalent M e (u*e*star u) := by
  have hi : star (u*e)*(u*e)=e := by
    rw [star_mul,he.isSelfAdjoint.star_eq,mul_assoc,←mul_assoc (star u),hui,one_mul,
      he.isIdempotentElem.eq]
  have hf : (u*e)*star (u*e)=u*e*star u := by
    rw [star_mul,he.isSelfAdjoint.star_eq,←mul_assoc,mul_assoc u e e,he.isIdempotentElem.eq]
  have ht : (u*e)*star (u*e)*(u*e)=u*e := by
    rw [mul_assoc,hi,mul_assoc,he.isIdempotentElem.eq]
  exact ⟨⟨u*e,M.mul_mem huM heM,ht,hi.le,hf.le⟩,hi,hf⟩
lemma subEquivalent_complement (M : VonNeumannAlgebra H)
    (hfac : FactorCorner.IsFactor M) (hfin : IsFiniteAlgebra M)
    {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f) (hef : SubEquivalent M e f) :
    SubEquivalent M (1-f) (1-e) := by
  obtain ⟨u,hu,hui,huf,hle⟩ := subEquivalent_unitary M hfac hfin heM he hef
  have hconj : star u*(u*e*star u)*u=e := by
    calc
      _=(star u*u)*e*(star u*u) := by noncomm_ring
      _=e := by rw [hui,one_mul,mul_one]
  have he_le : e ≤ star u*f*u := by
    simpa only [hconj] using star_left_conjugate_le_conjugate hle u
  have hcomp : star u*(1-f)*u≤1-e := by
    calc
      _=1-star u*f*u := by rw [mul_sub,sub_mul,mul_one,hui]
      _≤1-e := sub_le_sub_left he_le 1
  have hsu : star (star u)*star u=1 := by simpa only [star_star] using huf
  have hg : IsStarProjection (star u*(1-f)*u) := by
    simpa only [star_star] using (conjugate_projection (u := star u) hf.one_sub hsu)
  have hgM : star u*(1-f)*u∈M :=
    M.mul_mem (M.mul_mem (M.star_mem' hu) (M.sub_mem M.one_mem hfM)) hu
  have heq : Equivalent M (1-f) (star u*(1-f)*u) := by
    simpa only [star_star] using
      (equivalent_conjugate (M.sub_mem M.one_mem hfM) (M.star_mem' hu) hf.one_sub hsu)
  exact heq.subEquivalent.trans hf.one_sub hg (subEquivalent_of_le hgM hg hcomp)
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- OrthogonalRank
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace BigOperators
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace EqualPartition
variable {M : VonNeumannAlgebra H} {ι : Type*} [Fintype ι]
variable (D : EqualPartition M ι)
local instance orthogonalRankDecidableEq : DecidableEq ι := Classical.decEq ι
lemma part_union {s t : Finset ι} (hst : Disjoint s t) : D.part (s∪t)=D.part s+D.part t :=
  Finset.sum_union hst
lemma part_compl (s : Finset ι) : D.part sᶜ=1-D.part s := by
  have h : D.part s+D.part sᶜ=1 := by
    have hh := Finset.sum_add_sum_compl s D.piece
    change D.part s+D.part sᶜ=D.part Finset.univ at hh
    rwa [D.part_univ] at hh
  exact eq_sub_of_add_eq' h
variable [Nontrivial H]
lemma rank_add_le_card (hfac : FactorCorner.IsFactor M) (hfin : IsFiniteAlgebra M)
    {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e*f=0) :
    D.rank e+D.rank f ≤ Fintype.card ι := by
  obtain ⟨s,hs,hse⟩ := D.exists_rank e he
  have hscomp := subEquivalent_complement M hfac hfin (D.part_mem s) heM
    (D.part_projection s) he hse
  have hfle : f ≤ 1-e := by
    apply le_sub_iff_add_le.mpr
    simpa only [add_comm f e] using (he.add hf hef).le_one
  have hfs : SubEquivalent M f (D.part sᶜ) := by
    rw [D.part_compl]
    exact (subEquivalent_of_le hfM hf hfle).trans hf he.one_sub hscomp
  have hr := D.rank_mono_subEquivalent hf hfs
  rw [D.rank_part hfin,Finset.card_compl] at hr
  have hsc := Finset.card_le_univ s
  omega
lemma orthogonal_rank_lower (hfac : FactorCorner.IsFactor M) (hfin : IsFiniteAlgebra M)
    {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e*f=0) :
    D.rank e+D.rank f ≤ D.rank (e+f) := by
  have hc := D.rank_add_le_card hfac hfin heM hfM he hf hef
  obtain ⟨s,hs,hse⟩ := D.exists_rank e he
  have hfc : D.rank f ≤ sᶜ.card := by rw [Finset.card_compl,hs]; omega
  obtain ⟨t,hts,ht⟩ := Finset.exists_subset_card_eq hfc
  have hst : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro i hi hit
    exact (Finset.mem_compl.mp (hts hit)) hi
  have htf := D.part_subEquivalent_of_card_le_rank hf t ht.le
  have hsub := hse.orthogonal_add (D.part_projection s) he (D.part_projection t) hf
    (D.part_cross hst) hef htf
  have hh : (s∪t).card ≤ D.rank (e+f) := D.card_le_rank_of_subEquivalent (s∪t)
    (by rwa [D.part_union hst])
  simpa only [Finset.card_union_of_disjoint hst,hs,ht] using hh
omit [Nontrivial H] in
lemma subEquivalent_part_of_rank_lt (hfac : FactorCorner.IsFactor M)
    {e : H →L[ℂ] H} (heM : e∈M) (he : IsStarProjection e) (s : Finset ι)
    (hs : D.rank e<s.card) : SubEquivalent M e (D.part s) := by
  rcases factor_subEquivalent_total M hfac heM (D.part_mem s) he (D.part_projection s) with h|h
  · exact h
  · exact (Nat.not_le_of_lt hs (D.card_le_rank_of_subEquivalent s h)).elim
lemma orthogonal_rank_upper (hfac : FactorCorner.IsFactor M) (hfin : IsFiniteAlgebra M)
    {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e*f=0) :
    D.rank (e+f) ≤ D.rank e+D.rank f+2 := by
  by_cases hc : Fintype.card ι ≤ D.rank e+D.rank f+2
  · exact (D.rank_le_card (e+f)).trans hc
  have hsc : D.rank e+1 ≤ (Finset.univ : Finset ι).card := by rw [Finset.card_univ]; omega
  obtain ⟨s,hsu,hs⟩ := Finset.exists_subset_card_eq hsc
  have htc : D.rank f+1 ≤ sᶜ.card := by rw [Finset.card_compl,hs]; omega
  obtain ⟨t,hts,ht⟩ := Finset.exists_subset_card_eq htc
  have hst : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro i hi hit
    exact (Finset.mem_compl.mp (hts hit)) hi
  have hes := D.subEquivalent_part_of_rank_lt hfac heM he s (by omega)
  have hft := D.subEquivalent_part_of_rank_lt hfac hfM hf t (by omega)
  have hsub := hes.orthogonal_add he (D.part_projection s) hf (D.part_projection t)
    hef (D.part_cross hst) hft
  have hh : D.rank (e+f) ≤ D.rank (D.part (s∪t)) := D.rank_mono_subEquivalent (he.add hf hef)
    (by rwa [D.part_union hst])
  rw [D.rank_part hfin,Finset.card_union_of_disjoint hst,hs,ht] at hh
  omega
end EqualPartition
end Kadison.PartialIsometryOrder
end
end
end
end OAI
-- DyadicDimensionAdd
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology
open Filter
namespace Kadison.PartialIsometryOrder.DyadicPartition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Nontrivial H]
variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M) (hfin : IsFiniteAlgebra M)
include hfin in
lemma lower_orthogonal_add_le {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e*f=0) (n : ℕ) :
    lower M hfac hd e n+lower M hfac hd f n≤lower M hfac hd (e+f) n := by
  dsimp only [lower]
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (partition M hfac hd n).orthogonal_rank_lower hfac hfin heM hfM he hf hef
include hfin in
lemma lower_orthogonal_add_upper {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e*f=0) (n : ℕ) :
    lower M hfac hd (e+f) n≤lower M hfac hd e n+lower M hfac hd f n+2/(2:ℝ)^n := by
  dsimp only [lower]
  rw [←add_div,←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (partition M hfac hd n).orthogonal_rank_upper hfac hfin heM hfM he hf hef
lemma dyadic_error_tendsto : Tendsto (fun n : ℕ => (2:ℝ)/2^n) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ))
    (by norm_num : (1/2:ℝ)<1)).const_mul 2
  simpa only [div_pow,one_pow,mul_one_div,mul_zero] using h
include hfin in
theorem dimension_orthogonal_add {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e*f=0) :
    dimension M hfac hd (e+f)=dimension M hfac hd e+dimension M hfac hd f := by
  have heT := lower_tendsto_dimension M hfac hd he
  have hfT := lower_tendsto_dimension M hfac hd hf
  have hefT := lower_tendsto_dimension M hfac hd (he.add hf hef)
  apply le_antisymm
  · have ht := (heT.add hfT).add dyadic_error_tendsto
    rw [add_zero] at ht
    exact le_of_tendsto_of_tendsto hefT ht (Eventually.of_forall
      (lower_orthogonal_add_upper M hfac hd hfin heM hfM he hf hef))
  · exact le_of_tendsto_of_tendsto (heT.add hfT) hefT (Eventually.of_forall
      (lower_orthogonal_add_le M hfac hd hfin heM hfM he hf hef))
include hfin in
lemma dimension_complement {e : H →L[ℂ] H} (heM : e∈M) (he : IsStarProjection e) :
    dimension M hfac hd (1-e)=1-dimension M hfac hd e := by
  have h := dimension_orthogonal_add M hfac hd hfin heM (M.sub_mem M.one_mem heM)
    he he.one_sub he.mul_one_sub_self
  have ha : e+(1-e)=1 := by abel
  rw [ha,dimension_one] at h
  linarith
end Kadison.PartialIsometryOrder.DyadicPartition
end
end
end
end OAI
-- TraceDimension
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped ComplexOrder InnerProductSpace Topology BigOperators
namespace Kadison.TraceDimension
open PartialIsometryOrder PartialIsometryOrder.DyadicPartition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
variable (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
include hτ
lemma trace_subEquivalent {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (h : SubEquivalent M e f) : (τ ⟨e,heM⟩).re≤(τ ⟨f,hfM⟩).re := by
  obtain ⟨v,hv⟩ := h
  let a : M := ⟨v.val,v.mem⟩
  have ha : star a*a=⟨e,heM⟩ := Subtype.ext hv
  have hb : a*star a≤⟨f,hfM⟩ := v.target_le
  calc
    _=(τ (star a*a)).re := by rw [ha]
    _=(τ (a*star a)).re := congrArg Complex.re (hτ (star a) a)
    _≤_ := (τ.monotone hb).1
lemma trace_equivalent {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (h : Equivalent M e f) : τ ⟨e,heM⟩=τ ⟨f,hfM⟩ := by
  obtain ⟨v,hvi,hvf⟩ := h
  let a : M := ⟨v.val,v.mem⟩
  have ha : star a*a=⟨e,heM⟩ := Subtype.ext hvi
  have hb : a*star a=⟨f,hfM⟩ := Subtype.ext hvf
  rw [←ha,←hb,hτ]
lemma partition_base_trace {ι : Type*} [Fintype ι] [Nonempty ι]
    (D : EqualPartition M ι) (hone : τ 1=1) :
    τ ⟨D.base,D.base_mem⟩=(Fintype.card ι:ℂ)⁻¹ := by
  have hpiece (i : ι) : τ ⟨D.piece i,D.piece_mem i⟩=τ ⟨D.base,D.base_mem⟩ :=
    (trace_equivalent M τ hτ D.base_mem (D.piece_mem i) (D.base_equiv_piece i)).symm
  have hsum : (∑ i, (⟨D.piece i,D.piece_mem i⟩:M))=1 := by
    apply Subtype.ext
    change M.toStarSubalgebra.subtype (∑ i,(⟨D.piece i,D.piece_mem i⟩:M))=1
    rw [map_sum]
    exact D.total
  have he := congrArg τ hsum
  rw [map_sum] at he
  simp_rw [hpiece] at he
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hone] at he
  have hn : (Fintype.card ι:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel₀ hn]
  exact he
lemma partition_part_trace {ι : Type*} [Fintype ι] [Nonempty ι]
    (D : EqualPartition M ι) (hone : τ 1=1) (s : Finset ι) :
    (τ ⟨D.part s,D.part_mem s⟩).re=(s.card:ℝ)/(Fintype.card ι:ℝ) := by
  have hp : (⟨D.part s,D.part_mem s⟩:M)=∑ i∈s,(⟨D.piece i,D.piece_mem i⟩:M) := by
    apply Subtype.ext
    change D.part s=M.toStarSubalgebra.subtype _
    rw [map_sum]
    rfl
  rw [hp,map_sum]
  have he (i : ι) : τ ⟨D.piece i,D.piece_mem i⟩=(Fintype.card ι:ℂ)⁻¹ :=
    (trace_equivalent M τ hτ D.base_mem (D.piece_mem i) (D.base_equiv_piece i)).symm.trans
      (partition_base_trace M τ hτ D hone)
  simp_rw [he]
  simp only [Finset.sum_const,nsmul_eq_mul,←Complex.ofReal_natCast,
    ←Complex.ofReal_inv,←Complex.ofReal_mul,Complex.ofReal_re,div_eq_mul_inv]
variable (hfac : FactorCorner.IsFactor M) (hd : DiffuseProjection.HasNoMinimalProjections M)
lemma dimension_le_trace (hone : τ 1=1) {e : H →L[ℂ] H}
    (heM : e∈M) (he : IsStarProjection e) :
    dimension M hfac hd e≤(τ ⟨e,heM⟩).re := by
  apply le_of_tendsto (lower_tendsto_dimension M hfac hd he)
  apply Eventually.of_forall
  intro n
  let D := partition M hfac hd n
  obtain ⟨s,hs,hse⟩ := D.exists_rank e he
  have ht := trace_subEquivalent M τ hτ (D.part_mem s) heM hse
  rw [partition_part_trace M τ hτ D hone s,hs] at ht
  change ((D.rank e:ℝ)/(2:ℝ)^n)≤_
  simpa only [D,cardinality,Nat.cast_pow,Nat.cast_ofNat] using ht
theorem trace_projection_dimension [Nontrivial H] (hfin : IsFiniteAlgebra M)
    (hone : τ 1=1) {e : H →L[ℂ] H} (heM : e∈M) (he : IsStarProjection e) :
    (τ ⟨e,heM⟩).re=dimension M hfac hd e := by
  apply le_antisymm _ (dimension_le_trace M τ hτ hfac hd hone heM he)
  have hc := dimension_le_trace M τ hτ hfac hd hone (M.sub_mem M.one_mem heM) he.one_sub
  have hsub : (⟨1-e,M.sub_mem M.one_mem heM⟩:M)=1-⟨e,heM⟩ := rfl
  rw [hsub,map_sub,hone,Complex.sub_re,Complex.one_re,
    dimension_complement M hfac hd hfin heM he] at hc
  linarith
end Kadison.TraceDimension
end
end
end
end OAI
-- DyadicDimensionComparison
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology BigOperators
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma Link.equivalentSupports {M : VonNeumannAlgebra H} {e f : H →L[ℂ] H}
    (v : Link M e f) : Equivalent M v.initial v.final :=
  ⟨⟨v.val,v.mem,v.triple,le_rfl,le_rfl⟩,rfl,rfl⟩
end Kadison.PartialIsometryOrder
namespace Kadison.PartialIsometryOrder.DyadicPartition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Nontrivial H]
variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M) (hfin : IsFiniteAlgebra M)
include hfin in
lemma dimension_difference {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f) (hfe : f≤e) :
    dimension M hfac hd (e-f)=dimension M hfac hd e-dimension M hfac hd f := by
  have hfe' := (hf.le_iff_mul_eq_left he).mp hfe
  have hp := hf.sub_of_mul_eq_left he hfe'
  have ho : f*(e-f)=0 := by rw [mul_sub,hfe',hf.isIdempotentElem.eq,sub_self]
  have h := dimension_orthogonal_add M hfac hd hfin hfM (M.sub_mem heM hfM) hf hp ho
  have ha : f+(e-f)=e := by abel
  rw [ha] at h
  linarith
omit [Nontrivial H] in
lemma dimension_mono {e f : H →L[ℂ] H} (heM : e∈M) (he : IsStarProjection e)
    (hef : e≤f) : dimension M hfac hd e≤dimension M hfac hd f :=
  dimension_mono_subEquivalent M hfac hd he (subEquivalent_of_le heM he hef)
include hfin in
lemma dimension_finset_sum {ι : Type*} (e : ι → H →L[ℂ] H)
    (heM : ∀ i,e i∈M) (he : ∀ i,IsStarProjection (e i))
    (hc : ∀ i j,i≠j → e i*e j=0) (s : Finset ι) :
    dimension M hfac hd (∑ i∈s,e i)=∑ i∈s,dimension M hfac hd (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using dimension_zero M hfac hd hfin
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      dimension_orthogonal_add M hfac hd hfin (heM i) (M.sum_mem fun j _ => heM j)
        (he i) (orthogonal_sum_projection e he hc s) (orthogonal_mul_sum_eq_zero e hc s hi),ih]
include hfin in
lemma dimension_base (n : ℕ) :
    dimension M hfac hd (partition M hfac hd n).base=(1:ℝ)/2^n := by
  let D := partition M hfac hd n
  have hp : ∀ i,dimension M hfac hd (D.piece i)=dimension M hfac hd D.base := by
    intro i
    exact dimension_congr_equivalent M hfac hd (D.piece_projection i) D.base_projection
      (D.base_equiv_piece i).symm
  have hs := dimension_finset_sum M hfac hd hfin D.piece D.piece_mem D.piece_projection
    D.piece_cross Finset.univ
  change dimension M hfac hd (D.part Finset.univ)=_ at hs
  rw [D.part_univ,dimension_one] at hs
  simp only [hp,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  change 1=(Fintype.card (Index n):ℝ)*dimension M hfac hd D.base at hs
  rw [cardinality,Nat.cast_pow,Nat.cast_ofNat] at hs
  apply (eq_div_iff (by positivity : (2:ℝ)^n≠0)).mpr
  simpa only [mul_comm] using hs.symm
section Separable
variable [TopologicalSpace.SeparableSpace H]
include hfin
lemma dimension_eq_zero_iff {e : H →L[ℂ] H} (heM : e∈M) (he : IsStarProjection e) :
    dimension M hfac hd e=0 ↔ e=0 := by
  constructor
  · intro h
    by_contra hn
    have hp := dimension_pos M hfac hd hfin heM he hn
    linarith
  · rintro rfl
    exact dimension_zero M hfac hd hfin
lemma subEquivalent_of_dimension_le {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (h : dimension M hfac hd e≤dimension M hfac hd f) : SubEquivalent M e f := by
  rcases factor_subEquivalent_total M hfac heM hfM he hf with hcmp|hcmp
  · exact hcmp
  obtain ⟨v,hvi⟩ := hcmp
  have hqM : v.final∈M := M.mul_mem v.mem (M.star_mem' v.mem)
  have heq : dimension M hfac hd v.final=dimension M hfac hd f := by
    exact dimension_congr_equivalent M hfac hd v.final_projection hf
      (by simpa only [hvi] using v.equivalentSupports.symm)
  have hdiff := dimension_difference M hfac hd hfin heM hqM he v.final_projection v.target_le
  have hz : dimension M hfac hd (e-v.final)=0 := by
    have hn := dimension_nonneg M hfac hd (e-v.final)
    rw [heq] at hdiff
    linarith
  have heq' : v.final=e := sub_eq_zero.mp
    ((dimension_eq_zero_iff M hfac hd hfin (M.sub_mem heM hqM)
      (v.residual_target_projection he)).mp hz) |>.symm
  refine ⟨v.adjoint,?_⟩
  simpa only [Link.adjoint_initial] using heq'
lemma equivalent_of_dimension_eq {e f : H →L[ℂ] H} (heM : e∈M) (hfM : f∈M)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (h : dimension M hfac hd e=dimension M hfac hd f) : Equivalent M e f := by
  obtain ⟨v,hvi⟩ := subEquivalent_of_dimension_le M hfac hd hfin heM hfM he hf h.le
  have hqM : v.final∈M := M.mul_mem v.mem (M.star_mem' v.mem)
  have hq : dimension M hfac hd v.final=dimension M hfac hd e :=
    dimension_congr_equivalent M hfac hd v.final_projection he (by simpa only [hvi] using v.equivalentSupports.symm)
  have hz : dimension M hfac hd (f-v.final)=0 := by
    rw [dimension_difference M hfac hd hfin hfM hqM hf v.final_projection v.target_le,hq,h,sub_self]
  have hp := (dimension_eq_zero_iff M hfac hd hfin (M.sub_mem hfM hqM)
    (v.residual_target_projection hf)).mp hz
  exact ⟨v,hvi,(sub_eq_zero.mp hp).symm⟩
end Separable
end Kadison.PartialIsometryOrder.DyadicPartition
end
end
end
end OAI
-- CoherentComparison
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology
open Filter
namespace Kadison.PartialIsometryOrder.DyadicPartition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Nontrivial H] [TopologicalSpace.SeparableSpace H]
variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M) (hfin : IsFiniteAlgebra M)
include hfin in
lemma extend_comparison {p r q : H →L[ℂ] H} (hp : IsStarProjection p)
    (hrM : r∈M) (hr : IsStarProjection r) (hqM : q∈M) (hq : IsStarProjection q)
    (hqp : q≤p) (v : Link M p r) (hvi : v.initial≤q)
    (hdr : dimension M hfac hd q≤dimension M hfac hd r) :
    ∃ w : Link M p r,v≤w ∧ w.initial=q := by
  let b : Link M q r := ⟨v.val,v.mem,v.triple,hvi,v.target_le⟩
  have hiM : b.initial∈M := M.mul_mem (M.star_mem' b.mem) b.mem
  have hfM : b.final∈M := M.mul_mem b.mem (M.star_mem' b.mem)
  have heq := dimension_congr_equivalent M hfac hd b.initial_projection b.final_projection
    b.equivalentSupports
  have hds := dimension_difference M hfac hd hfin hqM hiM hq b.initial_projection b.source_le
  have hdt := dimension_difference M hfac hd hfin hrM hfM hr b.final_projection b.target_le
  obtain ⟨u,hui⟩ := subEquivalent_of_dimension_le M hfac hd hfin
    (M.sub_mem hqM hiM) (M.sub_mem hrM hfM) (b.residual_source_projection hq)
    (b.residual_target_projection hr) (by rw [hds,hdt,heq]; linarith)
  let z := b.extend hq hr u
  have hzp : z.initial≤p := by
    apply (z.initial_projection.le_iff_mul_eq_right hp).mpr
    calc
      p*z.initial = p*(q*z.initial) := by
        rw [(z.initial_projection.le_iff_mul_eq_right hq).mp z.source_le]
      _ = z.initial := by
        rw [←mul_assoc,(hq.le_iff_mul_eq_right hp).mp hqp,
          (z.initial_projection.le_iff_mul_eq_right hq).mp z.source_le]
  let w : Link M p r := ⟨z.val,z.mem,z.triple,hzp,z.target_le⟩
  refine ⟨w,?_,?_⟩
  · exact b.le_extend hq hr u
  · change z.initial=q
    rw [Link.extend_initial,hui]
    abel
include hfin in
theorem exists_coherent_comparisons {p r : H →L[ℂ] H} (hp : IsStarProjection p)
    (hrM : r∈M) (hr : IsStarProjection r) (P : ℕ → H →L[ℂ] H)
    (hPM : ∀ n,P n∈M) (hP : ∀ n,IsStarProjection (P n)) (hmono : Monotone P)
    (hPp : ∀ n,P n≤p) (hdim : ∀ n,dimension M hfac hd (P n)≤dimension M hfac hd r) :
    ∃ v : ℕ → Link M p r,Monotone v ∧ ∀ n,(v n).initial=P n := by
  classical
  obtain ⟨b,hb⟩ := subEquivalent_of_dimension_le M hfac hd hfin (hPM 0) hrM (hP 0) hr (hdim 0)
  let V (n : ℕ) := {v : Link M p r // v.initial=P n}
  let v0 : V 0 := ⟨⟨b.val,b.mem,b.triple,b.source_le.trans (hPp 0),b.target_le⟩,hb⟩
  have hstep (n : ℕ) (v : V n) : ∃ w : V (n+1),v.val≤w.val := by
    obtain ⟨w,hvw,hw⟩ := extend_comparison M hfac hd hfin hp hrM hr (hPM (n+1))
      (hP (n+1)) (hPp (n+1)) v.val (by rw [v.property]; exact hmono (Nat.le_succ n)) (hdim (n+1))
    exact ⟨⟨w,hw⟩,hvw⟩
  let step (n : ℕ) (v : V n) : V (n+1) := (hstep n v).choose
  let v : (n : ℕ) → V n := fun n => Nat.rec v0 step n
  refine ⟨fun n => (v n).val,?_,fun n => (v n).property⟩
  apply monotone_nat_of_le_succ
  intro n
  exact (hstep n (v n)).choose_spec
include hfin in
theorem subEquivalent_of_strong_increasing {p r : H →L[ℂ] H} (hp : IsStarProjection p)
    (hrM : r∈M) (hr : IsStarProjection r) (P : ℕ → H →L[ℂ] H)
    (hPM : ∀ n,P n∈M) (hP : ∀ n,IsStarProjection (P n)) (hmono : Monotone P)
    (hPp : ∀ n,P n≤p) (hdim : ∀ n,dimension M hfac hd (P n)≤dimension M hfac hd r)
    (hlim : ∀ x,Tendsto (fun n => P n x) atTop (𝓝 (p x))) : SubEquivalent M p r := by
  obtain ⟨v,hvmono,hvi⟩ := exists_coherent_comparisons M hfac hd hfin hp hrM hr P hPM hP hmono hPp hdim
  have hc : IsChain (·≤·) (Set.range v) := by
    rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩ hne
    rcases le_total n m with h|h
    · exact Or.inl (hvmono h)
    · exact Or.inr (hvmono h)
  obtain ⟨u,hu⟩ := chain_has_upper M hp hr (Set.range v) hc (Set.range_nonempty v)
  have hPu (n : ℕ) : P n≤u.initial := by
    rw [←hvi n]
    exact ((Link.le_def _ _).mp (hu (Set.mem_range_self n))).1
  have hEq : u.initial*p=p := by
    ext x
    have hconv := u.initial.continuous.tendsto (p x) |>.comp (hlim x)
    have heq (n : ℕ) : u.initial (P n x)=P n x := by
      exact congrArg (fun T : H →L[ℂ] H => T x)
        (((hP n).le_iff_mul_eq_right u.initial_projection).mp (hPu n))
    have hconv' : Tendsto (fun n => u.initial (P n x)) atTop (𝓝 (p x)) := by
      simpa only [heq] using hlim x
    exact tendsto_nhds_unique hconv hconv'
  refine ⟨u,le_antisymm u.source_le ((hp.le_iff_mul_eq_right u.initial_projection).mpr hEq)⟩
end Kadison.PartialIsometryOrder.DyadicPartition
end
end
end
end OAI
-- DyadicDimensionNormal
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology
open Filter
namespace Kadison.PartialIsometryOrder.DyadicPartition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Nontrivial H] [TopologicalSpace.SeparableSpace H]
variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M) (hfin : IsFiniteAlgebra M)
include hfin in
theorem dimension_tendsto_of_strong_increasing {p : H →L[ℂ] H}
    (hpM : p∈M) (hp : IsStarProjection p) (P : ℕ → H →L[ℂ] H)
    (hPM : ∀ n,P n∈M) (hP : ∀ n,IsStarProjection (P n)) (hmono : Monotone P)
    (hPp : ∀ n,P n≤p) (hlim : ∀ x,Tendsto (fun n => P n x) atTop (𝓝 (p x))) :
    Tendsto (fun n => dimension M hfac hd (P n)) atTop (𝓝 (dimension M hfac hd p)) := by
  let d (n : ℕ) := dimension M hfac hd (P n)
  let L := sSup (Set.range d)
  have hdmono : Monotone d := fun n m h => dimension_mono M hfac hd (hPM n) (hP n) (hmono h)
  have hb : BddAbove (Set.range d) := ⟨1,by
    rintro _ ⟨n,rfl⟩
    exact dimension_le_one M hfac hd (P n)⟩
  have hnL (n : ℕ) : d n≤L := le_csSup hb (Set.mem_range_self n)
  have hLpos : 0≤L := (dimension_nonneg M hfac hd (P 0)).trans (hnL 0)
  have hLp : L≤dimension M hfac hd p := by
    apply csSup_le (Set.range_nonempty d)
    rintro _ ⟨n,rfl⟩
    exact dimension_mono M hfac hd (hPM n) (hP n) (hPp n)
  have hLeq : L=dimension M hfac hd p := by
    by_contra hne
    have hlt : L<dimension M hfac hd p := lt_of_le_of_ne hLp hne
    have ht : Tendsto (fun n : ℕ => (1:ℝ)/2^n) atTop (𝓝 0) := by
      simpa only [div_pow,one_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ))
          (by norm_num : (1/2:ℝ)<1))
    obtain ⟨n,hn⟩ := (ht.eventually_lt_const (sub_pos.mpr hlt)).exists
    let D := partition M hfac hd n
    have hDb : dimension M hfac hd D.base=(1:ℝ)/2^n := dimension_base M hfac hd hfin n
    have hDpos : 0<dimension M hfac hd D.base := by rw [hDb]; positivity
    have hDp : dimension M hfac hd D.base≤dimension M hfac hd p := by rw [hDb]; linarith
    obtain ⟨v,hvi⟩ := subEquivalent_of_dimension_le M hfac hd hfin D.base_mem hpM
      D.base_projection hp hDp
    have hqM : v.final∈M := M.mul_mem v.mem (M.star_mem' v.mem)
    have hq : dimension M hfac hd v.final=dimension M hfac hd D.base :=
      dimension_congr_equivalent M hfac hd v.final_projection D.base_projection
        (by simpa only [hvi] using v.equivalentSupports.symm)
    have hr := v.residual_target_projection hp
    have hdr := dimension_difference M hfac hd hfin hpM hqM hp v.final_projection v.target_le
    have hPr : ∀ k,dimension M hfac hd (P k)≤dimension M hfac hd (p-v.final) := by
      intro k
      have hk := hnL k
      change dimension M hfac hd (P k)≤L at hk
      rw [hdr,hq,hDb]
      linarith
    have hcmp := subEquivalent_of_strong_increasing M hfac hd hfin hp
      (M.sub_mem hpM hqM) hr P hPM hP hmono hPp hPr hlim
    have heq : p-v.final=p := finite_subEquivalent_antisymm_of_le hfin hpM hp
      (sub_le_self _ v.final_projection.nonneg) hcmp
    rw [heq,hq] at hdr
    linarith
  rw [←hLeq]
  exact tendsto_atTop_ciSup hdmono hb
end Kadison.PartialIsometryOrder.DyadicPartition
end
end
end
end OAI
-- NormalizedTrace
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.TraceDimension
open PartialIsometryOrder PartialIsometryOrder.DyadicPartition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Nontrivial H] [TopologicalSpace.SeparableSpace H]
variable (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
variable (hτ : ∀ a b : M,τ (a*b)=τ (b*a))
variable (hfac : FactorCorner.IsFactor M) (hd : DiffuseProjection.HasNoMinimalProjections M)
variable (hfin : IsFiniteAlgebra M) (hone : τ 1=1)
include hτ hfac hd hfin hone
theorem positive_faithful (a : M) (ha : 0≤a) (hzero : τ a=0) : a=0 := by
  apply ProjectionFaithfulFunctional.positive_eq_zero_of_projection_faithful M τ _ a ha hzero
  intro p hp hτp
  have he := trace_projection_dimension M τ hτ hfac hd hfin hone p.property hp
  rw [hτp,Complex.zero_re] at he
  apply Subtype.ext
  exact (dimension_eq_zero_iff M hfac hd hfin p.property hp).mp he.symm
theorem faithful (a : M) (hzero : τ (star a*a)=0) : a=0 := by
  have he := positive_faithful M τ hτ hfac hd hfin hone (star a*a) (star_mul_self_nonneg a) hzero
  apply norm_eq_zero.mp
  have hn := congrArg norm he
  rw [CStarRing.norm_star_mul_self,norm_zero] at hn
  nlinarith [norm_nonneg a]
omit [TopologicalSpace.SeparableSpace H] in
lemma projection_value {p : H →L[ℂ] H} (hpM : p∈M) (hp : IsStarProjection p) :
    τ ⟨p,hpM⟩=(dimension M hfac hd p:ℝ) := by
  apply Complex.ext
  · exact trace_projection_dimension M τ hτ hfac hd hfin hone hpM hp
  · exact (τ.map_nonneg hp.nonneg).2.symm
theorem projection_tendsto
    (p : M) (hp : IsStarProjection (p:H →L[ℂ] H)) (P : ℕ → M)
    (hP : ∀ n,IsStarProjection (P n:H →L[ℂ] H))
    (hmono : Monotone (fun n => (P n:H →L[ℂ] H)))
    (hPp : ∀ n,(P n:H →L[ℂ] H)≤(p:H →L[ℂ] H))
    (hlim : ∀ x,Tendsto (fun n => (P n:H →L[ℂ] H) x) atTop (𝓝 ((p:H →L[ℂ] H) x))) :
    Tendsto (fun n => τ (P n)) atTop (𝓝 (τ p)) := by
  have he : ∀ n,τ (P n)=(dimension M hfac hd (P n):ℝ) := fun n =>
    projection_value M τ hτ hfac hd hfin hone (P n).property (hP n)
  simp_rw [he]
  rw [projection_value M τ hτ hfac hd hfin hone p.property hp]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    (dimension_tendsto_of_strong_increasing M hfac hd hfin p.property hp
      (fun n => (P n:H →L[ℂ] H)) (fun n => (P n).property) hP hmono hPp hlim)
end Kadison.TraceDimension
end
end
end
end OAI
-- DeMarrCenter
namespace OAI
noncomputable section
section
noncomputable section
open Set
open scoped BigOperators
namespace Kadison.DeMarrCenter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem exists_center {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (D : ℝ) (hD : 0<D) (hdiam : ∀ x∈K,∀ y∈K,dist x y≤D) :
    ∃ c∈convexHull ℝ K,∃ r : ℝ,0≤r ∧ r<D ∧ ∀ x∈K,dist c x≤r := by
  classical
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball (x:E) (D/2))
    (fun _ => Metric.isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,by simpa only [Metric.mem_ball,dist_self] using half_pos hD⟩)
  have htn : t.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨i,hi⟩
  have hcard : 0<(t.card : ℝ) := by exact_mod_cast htn.card_pos
  let c : E := (t.card : ℝ)⁻¹ • ∑ i∈t,(i:E)
  let r : ℝ := (t.card : ℝ)⁻¹*(D/2+((t.erase htn.choose).card : ℝ)*D)
  have herase (i : K) (hi : i∈t) : ((t.erase i).card : ℝ)=(t.card : ℝ)-1 := by
    have hc := Finset.card_erase_add_one hi
    have hc' : ((t.erase i).card : ℝ)+1=(t.card : ℝ) := by exact_mod_cast hc
    linarith
  have hcent : c∈convexHull ℝ K := by
    have hh := t.centerMass_mem_convexHull (R:=ℝ) (s:=K) (w:=fun _ => (1:ℝ))
      (fun _ _ => zero_le_one) (by simpa only [Finset.sum_const,nsmul_eq_mul,smul_eq_mul,mul_one] using hcard)
      (fun i _ => i.property)
    simpa only [Finset.centerMass,Finset.sum_const,nsmul_eq_mul,smul_eq_mul,mul_one,one_smul] using hh
  have hr : 0≤r := mul_nonneg (inv_nonneg.mpr hcard.le)
    (add_nonneg (half_pos hD).le (mul_nonneg (Nat.cast_nonneg _) hD.le))
  have hrD : r<D := by
    dsimp [r]
    rw [herase _ htn.choose_spec]
    apply (inv_mul_lt_iff₀ hcard).mpr
    nlinarith
  refine ⟨c,hcent,r,hr,hrD,?_⟩
  intro x hx
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (ht hx)
  have hid : dist (i:E) x≤D/2 := by
    rw [dist_comm]
    exact hxi.le
  have hs : ∑ j∈t,dist (j:E) x≤D/2+((t.erase i).card : ℝ)*D := by
    rw [←Finset.sum_erase_add _ _ hi]
    have hb : ∑ j∈t.erase i,dist (j:E) x≤((t.erase i).card : ℝ)*D := by
      simpa only [Finset.sum_const,nsmul_eq_mul] using
        (Finset.sum_le_sum (s:=t.erase i) (fun j _ => hdiam j j.property x hx))
    linarith
  have hcx : c-x=(t.card : ℝ)⁻¹ • ∑ j∈t,((j:E)-x) := by
    rw [Finset.sum_sub_distrib,smul_sub,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ]
    dsimp [c]
    rw [smul_smul,inv_mul_cancel₀ hcard.ne',one_smul]
  rw [dist_eq_norm,hcx,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hcard)]
  calc
    _ ≤ (t.card : ℝ)⁻¹*∑ j∈t,‖(j:E)-x‖ := mul_le_mul_of_nonneg_left
      (norm_sum_le _ _) (inv_nonneg.mpr hcard.le)
    _ ≤ (t.card : ℝ)⁻¹*(D/2+((t.erase i).card : ℝ)*D) := by
      simp only [←dist_eq_norm]
      exact mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hcard.le)
    _ = r := by dsimp [r]; rw [herase i hi,herase _ htn.choose_spec]
end Kadison.DeMarrCenter
end
end
end
end OAI
-- BaireSmallPiece
namespace OAI
noncomputable section
section
noncomputable section
open Set TopologicalSpace
namespace Kadison.BaireSmallPiece
variable {X E : Type*} [TopologicalSpace X] [T2Space X] [MetricSpace E]
theorem exists_open_piece (j : X → E) {C : Set X} (hC : IsCompact C)
    (hne : C.Nonempty) (hsep : IsSeparable (j '' C))
    (hball : ∀ y : E,∀ r : ℝ,IsClosed {x : X | dist (j x) y≤r})
    (ε : ℝ) (hε : 0<ε) :
    ∃ U : Set X,IsOpen U ∧ (C∩U).Nonempty ∧
      ∀ x∈C∩U,∀ y∈C∩U,dist (j x) (j y)<ε := by
  classical
  obtain ⟨D,hDc,hD⟩ := hsep
  have : Countable D := hDc.to_subtype
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have : Nonempty C := hne.to_subtype
  let A : D → Set C := fun d => {x | dist (j x) d≤ε/4}
  have hAc (d : D) : IsClosed (A d) := (hball d (ε/4)).preimage continuous_subtype_val
  have hAu : ⋃ d,A d=univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    have hx : j x∈closure D := hD ⟨x,x.property,rfl⟩
    obtain ⟨d,hd,hxd⟩ := Metric.mem_closure_iff.mp hx (ε/4) (by positivity)
    exact mem_iUnion.mpr ⟨⟨d,hd⟩,hxd.le⟩
  obtain ⟨d,hd⟩ := nonempty_interior_of_iUnion_of_closed hAc hAu
  obtain ⟨U,hU,hUi⟩ := isOpen_induced_iff.mp (show IsOpen (interior (A d)) from isOpen_interior)
  refine ⟨U,hU,?_,?_⟩
  · obtain ⟨x,hx⟩ := hd
    refine ⟨x,x.property,?_⟩
    have hx' : x∈Subtype.val ⁻¹' U := by rw [hUi]; exact hx
    exact hx'
  · intro x hx y hy
    have hxd : dist (j x) d≤ε/4 := by
      change (⟨x,hx.1⟩ : C)∈A d
      apply interior_subset (s:=A d)
      rw [←hUi]
      exact (show (⟨x,hx.1⟩ : C)∈Subtype.val ⁻¹' U from hx.2)
    have hyd : dist (j y) d≤ε/4 := by
      change (⟨y,hy.1⟩ : C)∈A d
      apply interior_subset (s:=A d)
      rw [←hUi]
      exact (show (⟨y,hy.1⟩ : C)∈Subtype.val ⁻¹' U from hy.2)
    calc
      dist (j x) (j y) ≤ dist (j x) d+dist (d : E) (j y) := dist_triangle _ _ _
      _ ≤ ε/4+ε/4 := add_le_add hxd (by simpa only [dist_comm] using hyd)
      _ < ε := by linarith
end Kadison.BaireSmallPiece
end
end
end
end OAI
-- CompactInvariant
namespace OAI
noncomputable section
section
noncomputable section
open Set
namespace Kadison.CompactInvariant
variable {G E : Type*} [Monoid G] [TopologicalSpace E] [T2Space E] [MulAction G E]
def Invariant (S : Set E) : Prop := ∀ g : G,∀ x∈S,g • x∈S
omit [TopologicalSpace E] [T2Space E] in
lemma invariant_sInter {F : Set (Set E)} (hF : ∀ S∈F,Invariant (G:=G) S) :
    Invariant (G:=G) (⋂₀ F) := by
  intro g x hx
  exact fun S hS => hF S hS g x (hx S hS)
theorem exists_minimal {C : Set E} (hC : IsCompact C) (hne : C.Nonempty)
    (hinv : Invariant (G:=G) C) (P : Set E → Prop) (hP : P C)
    (hPi : ∀ F : Set (Set E),F.Nonempty → (∀ S∈F,P S) → P (⋂₀ F)) :
    ∃ K : Set E,Minimal (fun S => S⊆C ∧ S.Nonempty ∧ IsClosed S ∧
      Invariant (G:=G) S ∧ P S) K := by
  apply zorn_superset
  intro F hFC hF
  obtain rfl | hFn := F.eq_empty_or_nonempty
  · exact ⟨C,⟨subset_rfl,hne,hC.isClosed,hinv,hP⟩,by simp⟩
  have hsub : ⋂₀ F⊆C := by
    obtain ⟨S,hS⟩ := hFn
    exact (sInter_subset_of_mem hS).trans (hFC hS).1
  have hneI : (⋂₀ F).Nonempty := by
    have : Nonempty F := hFn.to_subtype
    rw [sInter_eq_iInter]
    apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    · intro S T
      obtain hST | hTS := hF.total S.property T.property
      · exact ⟨S,subset_rfl,hST⟩
      · exact ⟨T,hTS,subset_rfl⟩
    · exact fun S => (hFC S.property).2.1
    · exact fun S => hC.of_isClosed_subset (hFC S.property).2.2.1 (hFC S.property).1
    · exact fun S => (hFC S.property).2.2.1
  refine ⟨⋂₀ F,⟨hsub,hneI,isClosed_sInter (fun S hS => (hFC hS).2.2.1),
    invariant_sInter (fun S hS => (hFC hS).2.2.2.1),hPi F hFn (fun S hS => (hFC hS).2.2.2.2)⟩,?_⟩
  exact fun S hS => sInter_subset_of_mem hS
lemma exists_minimal_compact {C : Set E} (hC : IsCompact C) (hne : C.Nonempty)
    (hinv : Invariant (G:=G) C) :
    ∃ K : Set E,Minimal (fun S => S⊆C ∧ S.Nonempty ∧ IsClosed S ∧
      Invariant (G:=G) S) K := by
  obtain ⟨K,hK⟩ := exists_minimal hC hne hinv (fun _ => True) trivial (by simp)
  refine ⟨K,⟨⟨hK.prop.1,hK.prop.2.1,hK.prop.2.2.1,hK.prop.2.2.2.1⟩,?_⟩⟩
  intro S hS hSK
  exact hK.le_of_le ⟨hS.1,hS.2.1,hS.2.2.1,hS.2.2.2,trivial⟩ hSK
variable [AddCommGroup E] [Module ℝ E]
lemma exists_minimal_convex {C : Set E} (hC : IsCompact C) (hne : C.Nonempty)
    (hinv : Invariant (G:=G) C) (hconv : Convex ℝ C) :
    ∃ K : Set E,Minimal (fun S => S⊆C ∧ S.Nonempty ∧ IsClosed S ∧
      Invariant (G:=G) S ∧ Convex ℝ S) K :=
  exists_minimal hC hne hinv (Convex ℝ) hconv (fun _ _ h => convex_sInter h)
end Kadison.CompactInvariant
end
end
end
end OAI
-- MinimalOrbit
namespace OAI
noncomputable section
section
noncomputable section
open Set
namespace Kadison.CompactInvariant
variable {G X : Type*} [Group G] [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X]
omit [T2Space X] in
lemma invariant_closure {S : Set X} (hS : Invariant (G:=G) S) :
    Invariant (G:=G) (closure S) := by
  intro g x hx
  apply closure_mono (show (fun y : X => g • y) '' S⊆S from by
    rintro _ ⟨y,hy,rfl⟩; exact hS g y hy)
  exact mem_closure_image (continuous_const_smul g).continuousAt hx
omit [TopologicalSpace X] [T2Space X] [ContinuousConstSMul G X] in
lemma invariant_orbit (x : X) : Invariant (G:=G) (MulAction.orbit G x) := by
  intro g y hy
  obtain ⟨h,rfl⟩ := hy
  exact ⟨g*h,mul_smul g h x⟩
omit [T2Space X] in
lemma minimal_orbit_closure {C K : Set X}
    (hK : Minimal (fun S => S⊆C ∧ S.Nonempty ∧ IsClosed S ∧ Invariant (G:=G) S) K)
    {x : X} (hx : x∈K) : closure (MulAction.orbit G x)=K := by
  have ho : MulAction.orbit G x⊆K := by
    rintro y ⟨g,rfl⟩
    exact hK.prop.2.2.2 g x hx
  have hs : closure (MulAction.orbit G x)⊆K := closure_minimal ho hK.prop.2.2.1
  apply hs.antisymm
  apply hK.le_of_le _ hs
  exact ⟨hs.trans hK.prop.1,⟨x,subset_closure ⟨1,one_smul G x⟩⟩,isClosed_closure,
    invariant_closure (invariant_orbit x)⟩
omit [T2Space X] in
lemma minimal_finite_open_cover {C K : Set X} (hcomp : IsCompact K)
    (hK : Minimal (fun S => S⊆C ∧ S.Nonempty ∧ IsClosed S ∧ Invariant (G:=G) S) K)
    {U : Set X} (hU : IsOpen U) (hne : (K∩U).Nonempty) :
    ∃ t : Finset G,K⊆⋃ g∈t,(fun x : X => g • x) ⁻¹' U := by
  apply hcomp.elim_finite_subcover (fun g : G => (fun x : X => g • x) ⁻¹' U)
    (fun g => hU.preimage (continuous_const_smul g))
  intro x hx
  obtain ⟨y,hyK,hyU⟩ := hne
  have hycl : y∈closure (MulAction.orbit G x) := by
    rw [minimal_orbit_closure hK hx]
    exact hyK
  obtain ⟨z,hzU,hzorbit⟩ := mem_closure_iff.mp hycl U hU hyU
  obtain ⟨g,rfl⟩ := hzorbit
  exact mem_iUnion.mpr ⟨g,hzU⟩
end Kadison.CompactInvariant
end
end
end
end OAI
-- MinimalNormCompact
namespace OAI
noncomputable section
section
noncomputable section
open Set TopologicalSpace
namespace Kadison.CompactInvariant
variable {G X E : Type*} [Group G] [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X] [MetricSpace E] [CompleteSpace E]
theorem minimal_norm_compact (j : X ≃ E) (hj : Continuous j.symm)
    (hball : ∀ y : E,∀ r : ℝ,IsClosed {x : X | dist (j x) y≤r})
    (hiso : ∀ g : G,∀ x y : X,dist (j (g • x)) (j (g • y))=dist (j x) (j y))
    {C K : Set X} (hcomp : IsCompact K)
    (hK : Minimal (fun S => S⊆C ∧ S.Nonempty ∧ IsClosed S ∧ Invariant (G:=G) S) K)
    (hsep : IsSeparable (j '' K)) : IsCompact (j '' K) := by
  classical
  have hclosed : IsClosed (j '' K) := by
    have he : j '' K=j.symm ⁻¹' K := by
      ext y
      simp only [mem_image,mem_preimage]
      constructor
      · rintro ⟨x,hx,rfl⟩; simpa only [j.symm_apply_apply] using hx
      · intro hy; exact ⟨j.symm y,hy,j.apply_symm_apply y⟩
    rw [he]
    exact hK.prop.2.2.1.preimage hj
  apply isCompact_iff_totallyBounded_isComplete.mpr
  refine ⟨?_,hclosed.isComplete⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨U,hU,hUn,hd⟩ := BaireSmallPiece.exists_open_piece j hcomp hK.prop.2.1 hsep hball ε hε
  obtain ⟨u,huK,huU⟩ := hUn
  obtain ⟨t,ht⟩ := minimal_finite_open_cover hcomp hK hU ⟨u,huK,huU⟩
  let T : Set E := (fun g : G => j (g⁻¹ • u)) '' (t : Set G)
  refine ⟨T,t.finite_toSet.image _,?_⟩
  rintro y ⟨x,hx,rfl⟩
  obtain ⟨g,hg,hgx⟩ := mem_iUnion₂.mp (ht hx)
  refine mem_iUnion₂.mpr ⟨j (g⁻¹ • u),⟨g,hg,rfl⟩,?_⟩
  change dist (j x) (j (g⁻¹ • u))<ε
  rw [←hiso g x (g⁻¹ • u)]
  simp only [smul_inv_smul]
  exact hd (g • x) ⟨hK.prop.2.2.2 g x hx,hgx⟩ u ⟨huK,huU⟩
end Kadison.CompactInvariant
end
end
end
end OAI
-- NormSeparableFixedPoint
namespace OAI
noncomputable section
section
noncomputable section
open Set TopologicalSpace
namespace Kadison.CompactInvariant
variable {G X E : Type*} [Group G] [TopologicalSpace X] [T2Space X]
  [AddCommGroup X] [Module ℝ X] [MulAction G X] [ContinuousConstSMul G X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem exists_fixed_point (j : X ≃ₗ[ℝ] E) (hj : Continuous j.symm)
    (hball : ∀ y : E,∀ r : ℝ,IsClosed {x : X | dist (j x) y≤r})
    (hiso : ∀ g : G,∀ x y : X,dist (j (g • x)) (j (g • y))=dist (j x) (j y))
    {C : Set X} (hcomp : IsCompact C) (hne : C.Nonempty) (hconv : Convex ℝ C)
    (hinv : Invariant (G:=G) C) (hsep : IsSeparable (j '' C)) :
    ∃ x∈C,∀ g : G,g • x=x := by
  classical
  obtain ⟨C₀,hC₀⟩ := exists_minimal_convex hcomp hne hinv hconv
  have hCcomp : IsCompact C₀ := hcomp.of_isClosed_subset hC₀.prop.2.2.1 hC₀.prop.1
  obtain ⟨K,hK⟩ := exists_minimal_compact hCcomp hC₀.prop.2.1 hC₀.prop.2.2.2.1
  have hKcomp : IsCompact K := hCcomp.of_isClosed_subset hK.prop.2.2.1 hK.prop.1
  have hnormcomp : IsCompact (j '' K) := minimal_norm_compact j.toEquiv hj hball hiso
    hKcomp hK (hsep.mono (image_mono (hK.prop.1.trans hC₀.prop.1)))
  have hsubsingleton : (j '' K).Subsingleton := by
    by_contra hnot
    have hnontriv : (j '' K).Nontrivial := Set.not_subsingleton_iff.mp hnot
    let D := Metric.diam (j '' K)
    have hD : 0<D := Metric.diam_pos hnontriv hnormcomp.isBounded
    have hdiam : ∀ x∈j '' K,∀ y∈j '' K,dist x y≤D :=
      fun _ hx _ hy => Metric.dist_le_diam_of_mem hnormcomp.isBounded hx hy
    obtain ⟨c,hc,r,hr,hrD,hcr⟩ := DeMarrCenter.exists_center hnormcomp
      (hK.prop.2.1.image j) D hD hdiam
    have hcin : j.symm c∈C₀ := by
      change c∈convexHull ℝ (j.toLinearMap '' K) at hc
      rw [←j.toLinearMap.image_convexHull] at hc
      obtain ⟨z,hz,rfl⟩ := hc
      change j.symm (j z)∈C₀
      rw [j.symm_apply_apply]
      exact convexHull_min hK.prop.1 hC₀.prop.2.2.2.2 hz
    let L : Set X := C₀∩⋂ x∈K,j ⁻¹' Metric.closedBall (j x) r
    have hLc : IsClosed L := hC₀.prop.2.2.1.inter (isClosed_iInter fun x =>
      isClosed_iInter fun _ => hball (j x) r)
    have hLconv : Convex ℝ L := hC₀.prop.2.2.2.2.inter (convex_iInter fun x =>
      convex_iInter fun _ => (convex_closedBall (j x) r).linear_preimage j.toLinearMap)
    have hLne : L.Nonempty := by
      refine ⟨j.symm c,hcin,?_⟩
      apply mem_iInter₂.mpr
      intro x hx
      change dist (j (j.symm c)) (j x)≤r
      rw [j.apply_symm_apply]
      exact hcr _ ⟨x,hx,rfl⟩
    have hLinv : Invariant (G:=G) L := by
      intro g z hz
      refine ⟨hC₀.prop.2.2.2.1 g z hz.1,mem_iInter₂.mpr ?_⟩
      intro x hx
      have hgi : g⁻¹ • x∈K := hK.prop.2.2.2 g⁻¹ x hx
      have hb : dist (j z) (j (g⁻¹ • x))≤r := mem_iInter₂.mp hz.2 _ hgi
      change dist (j (g • z)) (j x)≤r
      rw [←hiso g z (g⁻¹ • x),smul_inv_smul] at hb
      exact hb
    have hCL : C₀⊆L := hC₀.le_of_le
      ⟨(inter_subset_left.trans hC₀.prop.1),hLne,hLc,hLinv,hLconv⟩ inter_subset_left
    have hDle : D≤r := by
      apply Metric.diam_le_of_forall_dist_le hr
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact mem_iInter₂.mp (hCL (hK.prop.1 hx)).2 y hy
    linarith
  obtain ⟨x,hx⟩ := hK.prop.2.1
  refine ⟨x,hC₀.prop.1 (hK.prop.1 hx),?_⟩
  intro g
  apply j.injective
  exact hsubsingleton ⟨g • x,hK.prop.2.2.2 g x hx,rfl⟩ ⟨x,hx,rfl⟩
end Kadison.CompactInvariant
end
end
end
end OAI
-- WeakDualHull
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology ComplexOrder
namespace Kadison.WeakDualHull
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local instance : AddCommGroup (WeakDual ℂ E) := inferInstanceAs (AddCommGroup (E →L[ℂ] ℂ))
local instance : Module ℝ (WeakDual ℂ E) := inferInstanceAs (Module ℝ (E →L[ℂ] ℂ))
def hull (S : Set (WeakDual ℂ E)) : Set (WeakDual ℂ E) := closure (convexHull ℝ S)
lemma subset_hull (S : Set (WeakDual ℂ E)) : S⊆hull S :=
  (subset_convexHull ℝ S).trans subset_closure
lemma convex_hull (S : Set (WeakDual ℂ E)) : Convex ℝ (hull S) :=
  (convex_convexHull ℝ S).closure
lemma eval_norm_le {S : Set (WeakDual ℂ E)} (a : E) (R : ℝ)
    (h : ∀ f∈S,‖f a‖≤R) {f : WeakDual ℂ E} (hf : f∈hull S) : ‖f a‖≤R := by
  have hc : IsClosed {f : WeakDual ℂ E | ‖f a‖≤R} :=
    isClosed_le (WeakDual.eval_continuous a).norm continuous_const
  have hv : Convex ℝ {f : WeakDual ℂ E | ‖f a‖≤R} := by
    intro g hg k hk s t hs ht hst
    change ‖s • g a+t • k a‖≤R
    calc
      _ ≤ ‖s • g a‖+‖t • k a‖ := norm_add_le _ _
      _ = s*‖g a‖+t*‖k a‖ := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg hs,abs_of_nonneg ht]
      _ ≤ s*R+t*R := add_le_add (mul_le_mul_of_nonneg_left hg hs)
        (mul_le_mul_of_nonneg_left hk ht)
      _ = R := by rw [←add_mul,hst,one_mul]
  exact closure_minimal (convexHull_min h hv) hc hf
lemma norm_le {S : Set (WeakDual ℂ E)} (R : ℝ) (hR : 0≤R)
    (h : ∀ f∈S,‖f.toStrongDual‖≤R) {f : WeakDual ℂ E} (hf : f∈hull S) :
    ‖f.toStrongDual‖≤R := by
  apply ContinuousLinearMap.opNorm_le_bound _ hR
  intro a
  exact eval_norm_le a (R*‖a‖) (fun g hg =>
    (g.toStrongDual.le_opNorm a).trans (mul_le_mul_of_nonneg_right (h g hg) (norm_nonneg a))) hf
lemma compact_hull {S : Set (WeakDual ℂ E)} (R : ℝ) (hR : 0≤R)
    (h : ∀ f∈S,‖f.toStrongDual‖≤R) : IsCompact (hull S) := by
  apply (WeakDual.isCompact_closedBall (0 : StrongDual ℂ E) R).of_isClosed_subset isClosed_closure
  intro f hf
  simpa only [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right] using norm_le R hR h hf
lemma eval_eq {S : Set (WeakDual ℂ E)} (a : E) (c : ℂ)
    (h : ∀ f∈S,f a=c) {f : WeakDual ℂ E} (hf : f∈hull S) : f a=c := by
  have hc : IsClosed {f : WeakDual ℂ E | f a=c} :=
    isClosed_eq (WeakDual.eval_continuous a) continuous_const
  have hv : Convex ℝ {f : WeakDual ℂ E | f a=c} := by
    intro g hg k hk s t _ _ hst
    change (s • g a+t • k a)=c
    rw [hg,hk,←add_smul,hst,one_smul]
  exact closure_minimal (convexHull_min h hv) hc hf
lemma eval_nonneg {S : Set (WeakDual ℂ E)} (a : E)
    (h : ∀ f∈S,0≤f a) {f : WeakDual ℂ E} (hf : f∈hull S) : 0≤f a := by
  have hc : IsClosed {f : WeakDual ℂ E | 0≤f a} :=
    isClosed_le continuous_const (WeakDual.eval_continuous a)
  have hv : Convex ℝ {f : WeakDual ℂ E | 0≤f a} := by
    intro g hg k hk s t hs ht _
    change 0 ≤ s • g a+t • k a
    exact add_nonneg (smul_nonneg hs (show 0≤g a from hg))
      (smul_nonneg ht (show 0≤k a from hk))
  exact closure_minimal (convexHull_min h hv) hc hf
end Kadison.WeakDualHull
end
end
end
end OAI
-- ProjectionJoin
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.ProjectionJoin
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def remainder (p q : H →L[ℂ] H) : H →L[ℂ] H := Polar.leftSupport ((1-p)*q)
def join (p q : H →L[ℂ] H) : H →L[ℂ] H := p+remainder p q
lemma remainder_projection (p q : H →L[ℂ] H) : IsStarProjection (remainder p q) :=
  Polar.isProjection_leftSupport _
lemma remainder_le {p : H →L[ℂ] H} (hp : IsStarProjection p) (q : H →L[ℂ] H) :
    remainder p q≤1-p := by
  apply Polar.leftSupport_le _ _ hp.one_sub
  rw [←mul_assoc,hp.one_sub.isIdempotentElem.eq]
lemma remainder_mul {p : H →L[ℂ] H} (hp : IsStarProjection p) (q : H →L[ℂ] H) :
    remainder p q*p=0 := by
  have h := ((remainder_projection p q).le_iff_mul_eq_left hp.one_sub).mp (remainder_le hp q)
  rw [mul_sub,mul_one] at h
  exact sub_eq_self.mp h
lemma mul_remainder {p : H →L[ℂ] H} (hp : IsStarProjection p) (q : H →L[ℂ] H) :
    p*remainder p q=0 := by
  simpa only [star_mul,hp.isSelfAdjoint.star_eq,(remainder_projection p q).isSelfAdjoint.star_eq,
    star_zero] using congrArg star (remainder_mul hp q)
lemma join_projection {p : H →L[ℂ] H} (hp : IsStarProjection p) (q : H →L[ℂ] H) :
    IsStarProjection (join p q) := by
  refine ⟨?_,hp.isSelfAdjoint.add (remainder_projection p q).isSelfAdjoint⟩
  change (p+remainder p q)*(p+remainder p q)=p+remainder p q
  rw [add_mul,mul_add,mul_add,hp.isIdempotentElem.eq,(remainder_projection p q).isIdempotentElem.eq,
    mul_remainder hp q,remainder_mul hp q,add_zero,zero_add]
lemma left_le {p : H →L[ℂ] H} (hp : IsStarProjection p) (q : H →L[ℂ] H) : p≤join p q := by
  apply (hp.le_iff_mul_eq_left (join_projection hp q)).mpr
  change p*(p+remainder p q)=p
  rw [mul_add,hp.isIdempotentElem.eq,mul_remainder hp q,add_zero]
lemma right_le {p q : H →L[ℂ] H} (hp : IsStarProjection p) (hq : IsStarProjection q) : q≤join p q := by
  apply (hq.le_iff_mul_eq_right (join_projection hp q)).mpr
  have hs : remainder p q*((1-p)*q)=(1-p)*q := Polar.leftSupport_mul _
  have hsp : remainder p q*(1-p)=remainder p q := by
    rw [mul_sub,mul_one,remainder_mul hp q,sub_zero]
  rw [←mul_assoc,hsp] at hs
  change (p+remainder p q)*q=q
  rw [add_mul,hs,sub_mul,one_mul]
  abel
lemma join_le {p q r : H →L[ℂ] H} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hr : IsStarProjection r) (hpr : p≤r) (hqr : q≤r) : join p q≤r := by
  have hrp := (hp.le_iff_mul_eq_right hr).mp hpr
  have hrq := (hq.le_iff_mul_eq_right hr).mp hqr
  have hs : remainder p q≤r := by
    apply Polar.leftSupport_le _ _ hr
    rw [←mul_assoc,mul_sub,mul_one,hrp,sub_mul,hrq,sub_mul,one_mul]
  apply ((join_projection hp q).le_iff_mul_eq_right hr).mpr
  change r*(p+remainder p q)=p+remainder p q
  rw [mul_add,hrp,((remainder_projection p q).le_iff_mul_eq_right hr).mp hs]
lemma remainder_mem (M : VonNeumannAlgebra H) {p q : H →L[ℂ] H} (hp : p∈M) (hq : q∈M) :
    remainder p q∈M := Polar.leftSupport_mem M (M.mul_mem (M.sub_mem M.one_mem hp) hq)
lemma join_mem (M : VonNeumannAlgebra H) {p q : H →L[ℂ] H} (hp : p∈M) (hq : q∈M) :
    join p q∈M := M.add_mem hp (remainder_mem M hp hq)
open PartialIsometryOrder PartialIsometryOrder.DyadicPartition
variable [Nontrivial H] (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M) (hfin : IsFiniteAlgebra M)
include hfin in
theorem dimension_join_le {p q : H →L[ℂ] H} (hpM : p∈M) (hqM : q∈M)
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    dimension M hfac hd (join p q)≤dimension M hfac hd p+dimension M hfac hd q := by
  let T := (1-p)*q
  have hTM : T∈M := M.mul_mem (M.sub_mem M.one_mem hpM) hqM
  have heq : Equivalent M (Polar.rightSupport T) (Polar.leftSupport T) := by
    let v := Polar.partialIsometry T
    refine ⟨⟨v,Polar.partialIsometry_mem_vonNeumann M hTM,Polar.partialIsometry_triple T,?_,le_rfl⟩,?_,rfl⟩
    · rw [Polar.rightSupport,Polar.partialIsometry_initial]
    · exact Polar.partialIsometry_initial T
  have hdim := dimension_congr_equivalent M hfac hd (Polar.isProjection_rightSupport T)
    (Polar.isProjection_leftSupport T) heq
  have hle : Polar.rightSupport T≤q := by
    apply Polar.rightSupport_le T q hq
    dsimp [T]
    rw [mul_assoc,hq.isIdempotentElem.eq]
  have hdle := dimension_mono M hfac hd (Polar.rightSupport_mem M hTM)
    (Polar.isProjection_rightSupport T) hle
  rw [join,dimension_orthogonal_add M hfac hd hfin hpM (remainder_mem M hpM hqM)
    hp (remainder_projection p q) (mul_remainder hp q)]
  apply add_le_add le_rfl
  change dimension M hfac hd (Polar.leftSupport T)≤_
  rw [←hdim]
  exact hdle
end Kadison.ProjectionJoin
end
end
end
end OAI
-- CountableProjectionJoin
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped ComplexOrder InnerProductSpace Topology BigOperators
namespace Kadison.ProjectionJoin
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def finiteJoin (P : ℕ → H →L[ℂ] H) : ℕ → H →L[ℂ] H
  | 0 => 0
  | n+1 => join (finiteJoin P n) (P n)
lemma finiteJoin_projection (P : ℕ → H →L[ℂ] H) (n : ℕ) : IsStarProjection (finiteJoin P n) := by
  induction n with
  | zero => exact IsStarProjection.zero _
  | succ n ih => exact join_projection ih _
lemma finiteJoin_mem (M : VonNeumannAlgebra H) (P : ℕ → H →L[ℂ] H) (hP : ∀ n,P n∈M) (n : ℕ) :
    finiteJoin P n∈M := by
  induction n with
  | zero => exact M.zero_mem
  | succ n ih => exact join_mem M ih (hP n)
lemma finiteJoin_mono (P : ℕ → H →L[ℂ] H) : Monotone (finiteJoin P) :=
  monotone_nat_of_le_succ fun n => left_le (finiteJoin_projection P n) _
lemma le_finiteJoin_succ (P : ℕ → H →L[ℂ] H) (hP : ∀ n,IsStarProjection (P n)) (n : ℕ) :
    P n≤finiteJoin P (n+1) := right_le (finiteJoin_projection P n) (hP n)
lemma finiteJoin_le (P : ℕ → H →L[ℂ] H) (hP : ∀ n,IsStarProjection (P n))
    {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) (hle : ∀ n,P n≤Q) (n : ℕ) : finiteJoin P n≤Q := by
  induction n with
  | zero => exact hQ.nonneg
  | succ n ih => exact join_le (finiteJoin_projection P n) (hP n) hQ ih (hle n)
theorem exists_countable_sup (M : VonNeumannAlgebra H) (P : ℕ → H →L[ℂ] H)
    (hP : ∀ n,IsStarProjection (P n)) (hPM : ∀ n,P n∈M) :
    ∃ W : H →L[ℂ] H,W∈M ∧ IsStarProjection W ∧ (∀ n,P n≤W) ∧
      (∀ x,Tendsto (fun n => finiteJoin P n x) atTop (𝓝 (W x))) ∧
      ∀ Q : H →L[ℂ] H,IsStarProjection Q → (∀ n,P n≤Q) → W≤Q := by
  obtain ⟨W,hWM,hW,hPW,hlim,hle⟩ := ProjectionChains.exists_strong_sup M (finiteJoin P)
    (finiteJoin_projection P) (finiteJoin_mem M P hPM) (finiteJoin_mono P)
  exact ⟨W,hWM,hW,fun n => (le_finiteJoin_succ P hP n).trans (hPW (n+1)),hlim,
    fun Q hQ hPQ => hle Q hQ (finiteJoin_le P hP hQ hPQ)⟩
def sup (M : VonNeumannAlgebra H) (P : ℕ → H →L[ℂ] H)
    (hP : ∀ n,IsStarProjection (P n)) (hPM : ∀ n,P n∈M) : H →L[ℂ] H :=
  (exists_countable_sup M P hP hPM).choose
lemma sup_mem (M : VonNeumannAlgebra H) (P : ℕ → H →L[ℂ] H)
    (hP : ∀ n,IsStarProjection (P n)) (hPM : ∀ n,P n∈M) : sup M P hP hPM∈M :=
  (exists_countable_sup M P hP hPM).choose_spec.1
lemma sup_projection (M : VonNeumannAlgebra H) (P : ℕ → H →L[ℂ] H)
    (hP : ∀ n,IsStarProjection (P n)) (hPM : ∀ n,P n∈M) : IsStarProjection (sup M P hP hPM) :=
  (exists_countable_sup M P hP hPM).choose_spec.2.1
lemma le_sup (M : VonNeumannAlgebra H) (P : ℕ → H →L[ℂ] H)
    (hP : ∀ n,IsStarProjection (P n)) (hPM : ∀ n,P n∈M) (n : ℕ) : P n≤ sup M P hP hPM :=
  (exists_countable_sup M P hP hPM).choose_spec.2.2.1 n
lemma sup_strong (M : VonNeumannAlgebra H) (P : ℕ → H →L[ℂ] H)
    (hP : ∀ n,IsStarProjection (P n)) (hPM : ∀ n,P n∈M) (x : H) :
    Tendsto (fun n => finiteJoin P n x) atTop (𝓝 (sup M P hP hPM x)) :=
  (exists_countable_sup M P hP hPM).choose_spec.2.2.2.1 x
lemma sup_le (M : VonNeumannAlgebra H) (P : ℕ → H →L[ℂ] H)
    (hP : ∀ n,IsStarProjection (P n)) (hPM : ∀ n,P n∈M)
    {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) (hle : ∀ n,P n≤Q) : sup M P hP hPM≤Q :=
  (exists_countable_sup M P hP hPM).choose_spec.2.2.2.2 Q hQ hle
open PartialIsometryOrder PartialIsometryOrder.DyadicPartition
variable [Nontrivial H] [TopologicalSpace.SeparableSpace H]
variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M) (hfin : IsFiniteAlgebra M)
include hfin
omit [TopologicalSpace.SeparableSpace H] in
lemma dimension_finiteJoin_le (P : ℕ → H →L[ℂ] H) (hP : ∀ n,IsStarProjection (P n))
    (hPM : ∀ n,P n∈M) (n : ℕ) :
    dimension M hfac hd (finiteJoin P n)≤∑ k∈Finset.range n,dimension M hfac hd (P k) := by
  induction n with
  | zero => simpa only [finiteJoin,Finset.range_zero,Finset.sum_empty] using dimension_zero M hfac hd hfin |>.le
  | succ n ih =>
    rw [finiteJoin,Finset.sum_range_succ]
    exact (dimension_join_le M hfac hd hfin (finiteJoin_mem M P hPM n) (hPM n)
      (finiteJoin_projection P n) (hP n)).trans (by linarith)
theorem dimension_sup_le (P : ℕ → H →L[ℂ] H) (hP : ∀ n,IsStarProjection (P n))
    (hPM : ∀ n,P n∈M) (b : ℕ → ℝ) (hb : Summable b)
    (hPb : ∀ n,dimension M hfac hd (P n)≤b n) :
    dimension M hfac hd (sup M P hP hPM)≤∑' n,b n := by
  have hlim := dimension_tendsto_of_strong_increasing M hfac hd hfin (sup_mem M P hP hPM)
    (sup_projection M P hP hPM) (finiteJoin P) (finiteJoin_mem M P hPM) (finiteJoin_projection P)
    (finiteJoin_mono P) (finiteJoin_le P hP (sup_projection M P hP hPM) (le_sup M P hP hPM))
    (sup_strong M P hP hPM)
  apply le_of_tendsto_of_tendsto hlim hb.hasSum.tendsto_sum_nat
  exact Filter.Eventually.of_forall fun n => (dimension_finiteJoin_le M hfac hd hfin P hP hPM n).trans
    (Finset.sum_le_sum fun k _ => hPb k)
end Kadison.ProjectionJoin
end
end
end
end OAI
-- ProjectionDimensionTopology
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.ProjectionDimensionTopology
open PartialIsometryOrder PartialIsometryOrder.DyadicPartition ProjectionJoin
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Nontrivial H] [TopologicalSpace.SeparableSpace H]
variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M) (hfin : IsFiniteAlgebra M)
include hfin
theorem strong_zero_of_geometric_dimension (P : ℕ → H →L[ℂ] H)
    (hPM : ∀ n,P n∈M) (hP : ∀ n,IsStarProjection (P n))
    (hbound : ∀ n,dimension M hfac hd (P n)≤(1/2:ℝ)^n) (x : H) :
    Tendsto (fun n => P n x) atTop (𝓝 0) := by
  let T (n : ℕ) := sup M (fun k => P (n+k)) (fun k => hP (n+k)) (fun k => hPM (n+k))
  have hTM (n : ℕ) : T n∈M := sup_mem M _ _ _
  have hTP (n : ℕ) : IsStarProjection (T n) := sup_projection M _ _ _
  have hPT (n : ℕ) : P n≤T n := by
    simpa only [Nat.add_zero] using le_sup M (fun k => P (n+k))
      (fun k => hP (n+k)) (fun k => hPM (n+k)) 0
  have hmono : Antitone T := by
    apply antitone_nat_of_succ_le
    intro n
    apply sup_le M _ _ _ (hTP n)
    intro k
    have hh := le_sup M (fun k => P (n+k)) (fun k => hP (n+k)) (fun k => hPM (n+k)) (k+1)
    simpa only [Nat.add_assoc,Nat.add_comm 1 k] using hh
  have hdim (n : ℕ) : dimension M hfac hd (T n)≤2*(1/2:ℝ)^n := by
    have hs : Summable (fun k : ℕ => (1/2:ℝ)^(n+k)) := by
      simpa only [pow_add] using (summable_geometric_of_lt_one
        (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).mul_left ((1/2:ℝ)^n)
    have hh := dimension_sup_le M hfac hd hfin (fun k => P (n+k))
      (fun k => hP (n+k)) (fun k => hPM (n+k)) (fun k => (1/2:ℝ)^(n+k)) hs
      (fun k => hbound (n+k))
    have he : (∑' k : ℕ,(1/2:ℝ)^(n+k))=2*(1/2:ℝ)^n := by
      simp only [pow_add,tsum_mul_left]
      rw [tsum_geometric_of_abs_lt_one (by norm_num : |(1/2:ℝ)|<1)]
      ring
    exact he ▸ hh
  let Q (n : ℕ) := 1-T n
  have hQM (n : ℕ) : Q n∈M := M.sub_mem M.one_mem (hTM n)
  have hQP (n : ℕ) : IsStarProjection (Q n) := (hTP n).one_sub
  have hQmono : Monotone Q := fun n m h => sub_le_sub_left (hmono h) 1
  obtain ⟨W,hWM,hWP,hQW,hlim,_⟩ := ProjectionChains.exists_strong_sup M Q hQP hQM hQmono
  have hc : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hdW : 1≤dimension M hfac hd W := by
    have ht : Tendsto (fun n : ℕ => 1-2*(1/2:ℝ)^n) atTop (𝓝 1) := by
      simpa only [mul_zero,sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.mul hc)
    apply le_of_tendsto ht
    apply Filter.Eventually.of_forall
    intro n
    have hh := dimension_mono M hfac hd (hQM n) (hQP n) (hQW n)
    change dimension M hfac hd (1-T n)≤_ at hh
    rw [dimension_complement M hfac hd hfin (hTM n) (hTP n)] at hh
    linarith [hdim n]
  have hW : W=1 := by
    have hdz : dimension M hfac hd (1-W)=0 := by
      rw [dimension_complement M hfac hd hfin hWM hWP]
      linarith [dimension_le_one M hfac hd W]
    have he := (dimension_eq_zero_iff M hfac hd hfin (M.sub_mem M.one_mem hWM)
      hWP.one_sub).mp hdz
    exact (sub_eq_zero.mp he).symm
  have hTlim : Tendsto (fun n => T n x) atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := x)).sub (hlim x)
    rw [hW] at hh
    simpa only [Q,sub_apply,one_apply_eq_self,sub_sub_cancel,sub_self] using hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun n => norm_nonneg _) (fun n =>
    ProjectionChains.projection_norm_mono (hP n) (hTP n) (hPT n) x) (by
      simpa only [norm_zero] using hTlim.norm)
theorem vector_uniform_absolute_continuity (x : H) (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ p : H →L[ℂ] H,p∈M → IsStarProjection p →
      dimension M hfac hd p<δ → ‖p x‖<ε := by
  classical
  by_contra hn
  push Not at hn
  have hex (n : ℕ) : ∃ p : H →L[ℂ] H,p∈M ∧ IsStarProjection p ∧
      dimension M hfac hd p<(1/2:ℝ)^n ∧ ε≤‖p x‖ := hn ((1/2:ℝ)^n) (by positivity)
  choose P hPM hP hdP hnorm using hex
  have ht := strong_zero_of_geometric_dimension M hfac hd hfin P hPM hP (fun n => (hdP n).le) x
  have he := (show Tendsto (fun n => ‖P n x‖) atTop (𝓝 0) by
    simpa only [norm_zero] using ht.norm).eventually_lt_const hε
  obtain ⟨n,hn⟩ := he.exists
  exact (not_lt_of_ge (hnorm n)) hn
end Kadison.ProjectionDimensionTopology
end
end
end
end OAI
-- ProjectionDimensionUnitary
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.PartialIsometryOrder.DyadicPartition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M)
lemma projection_unitary_equivalent {p : H →L[ℂ] H} (hpM : p∈M) (hp : IsStarProjection p)
    (u : unitary (H →L[ℂ] H)) (hu : (u : H →L[ℂ] H)∈M) :
    Equivalent M p ((u : H →L[ℂ] H)*p*star (u : H →L[ℂ] H)) := by
  have hi : star ((u : H →L[ℂ] H)*p)*((u : H →L[ℂ] H)*p)=p := by
    simp only [star_mul,hp.isSelfAdjoint.star_eq,mul_assoc,
      ←mul_assoc (star (u : H →L[ℂ] H)),u.property.1,one_mul,hp.isIdempotentElem.eq]
  have hf : ((u : H →L[ℂ] H)*p)*star ((u : H →L[ℂ] H)*p)=
      (u : H →L[ℂ] H)*p*star (u : H →L[ℂ] H) := by
    rw [star_mul,hp.isSelfAdjoint.star_eq,←mul_assoc, mul_assoc (u : H →L[ℂ] H) p p,
      hp.isIdempotentElem.eq]
  refine ⟨⟨(u : H →L[ℂ] H)*p,M.mul_mem hu hpM,?_,hi.le,hf.le⟩,hi,hf⟩
  rw [mul_assoc,hi,mul_assoc,hp.isIdempotentElem.eq]
lemma unitary_projection {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (u : unitary (H →L[ℂ] H)) :
    IsStarProjection ((u : H →L[ℂ] H)*p*star (u : H →L[ℂ] H)) := by
  exact hp.map (Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) u)
lemma dimension_unitary {p : H →L[ℂ] H} (hpM : p∈M) (hp : IsStarProjection p)
    (u : unitary (H →L[ℂ] H)) (hu : (u : H →L[ℂ] H)∈M) :
    dimension M hfac hd ((u : H →L[ℂ] H)*p*star (u : H →L[ℂ] H))=
      dimension M hfac hd p :=
  (dimension_congr_equivalent M hfac hd hp (unitary_projection hp u)
    (projection_unitary_equivalent M hpM hp u hu)).symm
variable [Nontrivial H] [TopologicalSpace.SeparableSpace H]
variable (hfin : IsFiniteAlgebra M)
include hfin in
theorem orbit_vector_uniform_absolute_continuity (x : H) (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ p : H →L[ℂ] H,p∈M → IsStarProjection p →
      dimension M hfac hd p<δ → ∀ u : unitary (H →L[ℂ] H),
      (u : H →L[ℂ] H)∈M → ‖p ((u : H →L[ℂ] H) x)‖<ε := by
  obtain ⟨δ,hδ,h⟩ := ProjectionDimensionTopology.vector_uniform_absolute_continuity
    M hfac hd hfin x ε hε
  refine ⟨δ,hδ,?_⟩
  intro p hpM hp hdp u hu
  have hqM : ((star u : unitary (H →L[ℂ] H)) : H →L[ℂ] H)*p*
      star ((star u : unitary (H →L[ℂ] H)) : H →L[ℂ] H)∈M :=
    M.mul_mem (M.mul_mem (M.star_mem' hu) hpM) (by simpa using hu)
  have hq := h _ hqM (unitary_projection hp (star u)) (by
    rw [dimension_unitary M hfac hd hpM hp (star u) (M.star_mem' hu)]
    exact hdp)
  simpa only [Unitary.coe_star,star_star,mul_apply_eq_comp,
    ←Unitary.coe_star,Unitary.norm_map] using hq
end Kadison.PartialIsometryOrder.DyadicPartition
end
end
end
end OAI
-- OrbitStateHull
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.OrbitStateHull
open PartialIsometryOrder PartialIsometryOrder.DyadicPartition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H)
def vector (x : H) : StrongDual ℂ M :=
  LinearMap.mkContinuous
    { toFun := fun a => inner ℂ x ((a : H →L[ℂ] H) x)
      map_add' := by
        intro a b
        change inner ℂ x ((a : H →L[ℂ] H) x+(b : H →L[ℂ] H) x)=_
        exact inner_add_right _ _ _
      map_smul' := by
        intro c a
        change inner ℂ x (c • (a : H →L[ℂ] H) x)=c*inner ℂ x ((a : H →L[ℂ] H) x)
        exact inner_smul_right _ _ _ }
    (‖x‖*‖x‖) (by
      intro a
      calc
        _ ≤ ‖x‖*‖(a : H →L[ℂ] H) x‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖*(‖a‖*‖x‖) := mul_le_mul_of_nonneg_left ((a : H →L[ℂ] H).le_opNorm x) (norm_nonneg x)
        _ = ‖x‖*‖x‖*‖a‖ := by ring)
@[simp] lemma vector_apply (x : H) (a : M) :
    vector M x a=inner ℂ x ((a : H →L[ℂ] H) x) := rfl
lemma vector_norm (x : H) : ‖vector M x‖≤‖x‖*‖x‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_self_nonneg _) _
lemma vector_nonneg (x : H) {a : M} (ha : 0≤a) : 0≤vector M x a :=
  ((ContinuousLinearMap.nonneg_iff_isPositive _).mp ha).inner_nonneg_right x
def orbit (x : H) : Set (WeakDual ℂ M) :=
  {f | ∃ u : unitary (H →L[ℂ] H), (u : H →L[ℂ] H)∈M ∧
    f=(vector M ((u : H →L[ℂ] H) x)).toWeakDual}
def hull (x : H) : Set (WeakDual ℂ M) := WeakDualHull.hull (orbit M x)
lemma vector_mem_hull (x : H) : (vector M x).toWeakDual∈hull M x := by
  apply WeakDualHull.subset_hull
  exact ⟨1,M.one_mem,rfl⟩
lemma hull_nonempty (x : H) : (hull M x).Nonempty := ⟨_,vector_mem_hull M x⟩
lemma hull_compact (x : H) : IsCompact (hull M x) := by
  apply WeakDualHull.compact_hull (‖x‖*‖x‖) (mul_self_nonneg _)
  rintro f ⟨u,_,rfl⟩
  simpa only [StrongDual.toStrongDual_toWeakDual,Unitary.norm_map] using vector_norm M ((u : H →L[ℂ] H) x)
lemma hull_norm (x : H) {f : WeakDual ℂ M} (hf : f∈hull M x) :
    ‖f.toStrongDual‖≤‖x‖*‖x‖ := by
  apply WeakDualHull.norm_le (‖x‖*‖x‖) (mul_self_nonneg _) _ hf
  rintro g ⟨u,_,rfl⟩
  simpa only [StrongDual.toStrongDual_toWeakDual,Unitary.norm_map] using vector_norm M ((u : H →L[ℂ] H) x)
lemma hull_one (x : H) {f : WeakDual ℂ M} (hf : f∈hull M x) :
    f 1=(‖x‖^2 : ℝ) := by
  apply WeakDualHull.eval_eq (1 : M) ((‖x‖^2 : ℝ) : ℂ) _ hf
  rintro g ⟨u,_,rfl⟩
  change inner ℂ ((u : H →L[ℂ] H) x) ((u : H →L[ℂ] H) x)=_
  rw [inner_self_eq_norm_sq_to_K,Unitary.norm_map,Complex.ofReal_pow]
  rfl
lemma hull_nonneg (x : H) {f : WeakDual ℂ M} (hf : f∈hull M x)
    {a : M} (ha : 0≤a) : 0≤f a := by
  apply WeakDualHull.eval_nonneg a _ hf
  rintro g ⟨u,_,rfl⟩
  exact vector_nonneg M _ ha
def positive (x : H) (f : WeakDual ℂ M) (hf : f∈hull M x) : M →ₚ[ℂ] ℂ where
  toLinearMap := f.toStrongDual.toLinearMap
  monotone' := by
    intro a b hab
    apply sub_nonneg.mp
    change 0≤f.toStrongDual b-f.toStrongDual a
    rw [←map_sub]
    exact hull_nonneg M x hf (sub_nonneg.mpr hab)
variable [Nontrivial H] [TopologicalSpace.SeparableSpace H]
variable (hfac : FactorCorner.IsFactor M) (hd : DiffuseProjection.HasNoMinimalProjections M)
variable (hfin : IsFiniteAlgebra M)
include hfac hd hfin
theorem hull_projection_absolute_continuity (x : H) (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ p : M,IsStarProjection (p : H →L[ℂ] H) →
      dimension M hfac hd p<δ → ∀ f∈hull M x,‖f p‖≤ε := by
  obtain ⟨δ,hδ,hp⟩ := orbit_vector_uniform_absolute_continuity M hfac hd hfin x
    (ε/(‖x‖+1)) (div_pos hε (by positivity))
  refine ⟨δ,hδ,?_⟩
  intro p hproj hdim f hf
  apply WeakDualHull.eval_norm_le p ε _ hf
  rintro g ⟨u,hu,rfl⟩
  have hv := hp p p.property hproj hdim u hu
  calc
    _ ≤ ‖(u : H →L[ℂ] H) x‖*‖(p : H →L[ℂ] H) ((u : H →L[ℂ] H) x)‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖*(ε/(‖x‖+1)) := by
      rw [Unitary.norm_map]
      exact mul_le_mul_of_nonneg_left hv.le (norm_nonneg x)
    _ ≤ (‖x‖+1)*(ε/(‖x‖+1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)
theorem hull_projection_tendsto (x : H) {f : WeakDual ℂ M} (hf : f∈hull M x)
    (p : M) (hp : IsStarProjection (p : H →L[ℂ] H)) (P : ℕ → M)
    (hP : ∀ n,IsStarProjection ((P n : M) : H →L[ℂ] H))
    (hmono : Monotone (fun n => ((P n : M) : H →L[ℂ] H)))
    (hPp : ∀ n,(P n : H →L[ℂ] H)≤(p : H →L[ℂ] H))
    (hlim : ∀ y,Tendsto (fun n => (P n : H →L[ℂ] H) y) atTop (𝓝 ((p : H →L[ℂ] H) y))) :
    Tendsto (fun n => f (P n)) atTop (𝓝 (f p)) := by
  have hdlim := dimension_tendsto_of_strong_increasing M hfac hd hfin p.property hp
    (fun n => (P n : H →L[ℂ] H)) (fun n => (P n).property) hP hmono hPp hlim
  have hdiff : Tendsto (fun n => dimension M hfac hd ((p-P n : M) : H →L[ℂ] H)) atTop (𝓝 0) := by
    have he (n : ℕ) : dimension M hfac hd ((p-P n : M) : H →L[ℂ] H)=
        dimension M hfac hd p-dimension M hfac hd (P n) :=
      dimension_difference M hfac hd hfin p.property (P n).property hp (hP n) (hPp n)
    simp_rw [he]
    simpa only [sub_self] using (tendsto_const_nhds (x := dimension M hfac hd p)).sub hdlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ,hδ,hδp⟩ := hull_projection_absolute_continuity M hfac hd hfin x (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hdiff.eventually_lt_const hδ)
  refine ⟨N,?_⟩
  intro n hn
  have hb := hδp (p-P n) ((hP n).le_iff_sub hp |>.mp (hPp n)) (hN n hn) f hf
  rw [map_sub,norm_sub_rev] at hb
  simpa only [dist_zero_right,Real.norm_eq_abs,abs_norm] using lt_of_le_of_lt hb (by linarith : ε/2<ε)
end Kadison.OrbitStateHull
end
end
end
end OAI
-- UnitaryDualAction
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison.UnitaryDualAction
variable {A : Type*} [CStarAlgebra A]
lemma weak_ext {f g : WeakDual ℂ A} (h : ∀ a,f a=g a) : f=g :=
  WeakDual.toStrongDual.injective (ContinuousLinearMap.ext h)
def act (u : unitary A) (f : WeakDual ℂ A) : WeakDual ℂ A :=
  StrongDual.toWeakDual (f.toStrongDual.comp (ContinuousLinearMap.mulLeftRight ℂ A (star (u:A)) (u:A)))
@[simp] lemma act_apply (u : unitary A) (f : WeakDual ℂ A) (a : A) :
    act u f a=f (star (u:A)*a*(u:A)) := rfl
instance action : MulAction (unitary A) (WeakDual ℂ A) where
  smul := act
  one_smul f := by apply weak_ext; intro a; change f (star (1:A)*a*1)=f a; simp
  mul_smul u v f := by
    apply weak_ext
    intro a
    change f (star ((u:A)*(v:A))*a*((u:A)*(v:A)))=
      f (star (v:A)*(star (u:A)*a*(u:A))*(v:A))
    simp only [star_mul,mul_assoc]
@[simp] lemma smul_apply (u : unitary A) (f : WeakDual ℂ A) (a : A) :
    (u • f) a=f (star (u:A)*a*(u:A)) := rfl
instance continuous_action : ContinuousConstSMul (unitary A) (WeakDual ℂ A) where
  continuous_const_smul u := WeakDual.continuous_of_continuous_eval
    (fun a => WeakDual.eval_continuous (star (u:A)*a*(u:A)))
lemma conjugate_norm (u : unitary A) (a : A) :
    ‖star (u:A)*a*(u:A)‖=‖a‖ := by
  rw [CStarRing.norm_mul_coe_unitary]
  exact CStarRing.norm_coe_unitary_mul (star u) a
lemma act_norm_le (u : unitary A) (f : WeakDual ℂ A) :
    ‖(u • f).toStrongDual‖≤‖f.toStrongDual‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro a
  change ‖f.toStrongDual (star (u:A)*a*(u:A))‖≤‖f.toStrongDual‖*‖a‖
  simpa only [conjugate_norm] using f.toStrongDual.le_opNorm (star (u:A)*a*(u:A))
lemma act_norm (u : unitary A) (f : WeakDual ℂ A) :
    ‖(u • f).toStrongDual‖=‖f.toStrongDual‖ := by
  apply (act_norm_le u f).antisymm
  have h := act_norm_le u⁻¹ (u • f)
  simpa only [inv_smul_smul] using h
lemma act_sub (u : unitary A) (f g : WeakDual ℂ A) : u • (f-g)=u • f-u • g := by
  apply weak_ext
  intro a
  rfl
lemma act_dist (u : unitary A) (f g : WeakDual ℂ A) :
    dist (u • f).toStrongDual (u • g).toStrongDual=dist f.toStrongDual g.toStrongDual := by
  rw [dist_eq_norm,dist_eq_norm]
  have he : (u • f).toStrongDual-(u • g).toStrongDual=(u • (f-g)).toStrongDual := by
    rw [act_sub,map_sub]
  rw [he,act_norm,map_sub]
lemma act_linear (u : unitary A) :
    ∃ L : WeakDual ℂ A →ₗ[ℝ] WeakDual ℂ A,∀ f,L f=u • f := by
  exact ⟨{ toFun := fun f => u • f
           map_add' := fun f g => by apply weak_ext; intro a; rfl
           map_smul' := fun c f => by apply weak_ext; intro a; rfl },fun _ => rfl⟩
theorem trace_of_fixed (f : WeakDual ℂ A) (hf : ∀ u : unitary A,u • f=f) :
    ∀ a b : A,f (a*b)=f (b*a) := by
  intro a b
  let L : A →ₗ[ℂ] ℂ := f.toStrongDual.toLinearMap.comp (LinearMap.mulRight ℂ b)
  let R : A →ₗ[ℂ] ℂ := f.toStrongDual.toLinearMap.comp (LinearMap.mulLeft ℂ b)
  have hEq : L=R := by
    apply LinearMap.ext_on (CStarAlgebra.span_unitary A)
    intro v hv
    let u : unitary A := ⟨v,hv⟩
    have h := congrArg (fun g : WeakDual ℂ A => g (v*b)) (hf u)
    change f (star v*(v*b)*v)=f (v*b) at h
    have he : star v*(v*b)*v=b*v := by
      rw [←mul_assoc (star v) v b,hv.1,one_mul]
    rw [he] at h
    exact h.symm
  exact congrArg (fun T : A →ₗ[ℂ] ℂ => T a) hEq
end Kadison.UnitaryDualAction
end
end
end
end OAI
-- OrbitFixedTrace
namespace OAI
noncomputable section
section
noncomputable section
open scoped InnerProductSpace ComplexOrder Topology
namespace Kadison.OrbitStateHull
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H)
lemma act_vector (u : unitary M) (x : H) :
    u • (vector M x).toWeakDual=(vector M (((u:M):H →L[ℂ] H) x)).toWeakDual := by
  apply UnitaryDualAction.weak_ext
  intro a
  change inner ℂ x ((star ((u:M):H →L[ℂ] H)) (((a:M):H →L[ℂ] H) (((u:M):H →L[ℂ] H) x))) =
    inner ℂ (((u:M):H →L[ℂ] H) x) (((a:M):H →L[ℂ] H) (((u:M):H →L[ℂ] H) x))
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
lemma orbit_invariant (x : H) : CompactInvariant.Invariant (G:=unitary M) (orbit M x) := by
  intro u f hf
  obtain ⟨v,hv,rfl⟩ := hf
  let w : unitary (H →L[ℂ] H) := ⟨((u:M):H →L[ℂ] H),by
    constructor
    · exact congrArg (fun a : M => (a:H →L[ℂ] H)) u.property.1
    · exact congrArg (fun a : M => (a:H →L[ℂ] H)) u.property.2⟩
  refine ⟨w*v,M.mul_mem (u:M).property hv,?_⟩
  exact act_vector M u ((v:H →L[ℂ] H) x)
lemma hull_invariant (x : H) : CompactInvariant.Invariant (G:=unitary M) (hull M x) := by
  intro u f hf
  obtain ⟨L,hL⟩ := UnitaryDualAction.act_linear u
  have hLcont : Continuous L := by
    have he : (L : WeakDual ℂ M → WeakDual ℂ M)=(fun f => u • f) := funext hL
    rw [he]
    exact continuous_const_smul u
  have hmap : L '' convexHull ℝ (orbit M x) ⊆ convexHull ℝ (orbit M x) := by
    rw [L.image_convexHull]
    apply convexHull_mono
    rintro _ ⟨g,hg,rfl⟩
    rw [hL]
    exact orbit_invariant M x u g hg
  have hpre : closure (convexHull ℝ (orbit M x)) ⊆ L ⁻¹' closure (convexHull ℝ (orbit M x)) :=
    closure_minimal (fun g hg => subset_closure (hmap ⟨g,hg,rfl⟩))
      (isClosed_closure.preimage hLcont)
  have he := hpre hf
  change L f∈hull M x at he
  rwa [hL] at he
theorem exists_tracial_hull_of_norm_separable (x : H)
    (hsep : TopologicalSpace.IsSeparable (WeakDual.toStrongDual '' hull M x)) :
    ∃ f : WeakDual ℂ M, f∈hull M x ∧ ∀ a b : M,f (a*b)=f (b*a) := by
  let j : WeakDual ℂ M ≃ₗ[ℝ] StrongDual ℂ M :=
    { toFun := WeakDual.toStrongDual
      invFun := StrongDual.toWeakDual
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hj : Continuous j.symm := by
    apply WeakDual.continuous_of_continuous_eval
    intro a
    change Continuous (fun f : StrongDual ℂ M => f a)
    exact (ContinuousLinearMap.apply ℂ ℂ a).continuous
  have hb : ∀ y : StrongDual ℂ M,∀ r : ℝ,IsClosed {f : WeakDual ℂ M | dist (j f) y≤r} := by
    intro y r
    change IsClosed (WeakDual.toStrongDual ⁻¹' Metric.closedBall y r)
    exact WeakDual.isClosed_closedBall y r
  obtain ⟨f,hf,hfix⟩ := CompactInvariant.exists_fixed_point j hj hb
    (fun u f g => UnitaryDualAction.act_dist u f g) (hull_compact M x)
    (hull_nonempty M x) (WeakDualHull.convex_hull (orbit M x)) (hull_invariant M x) hsep
  exact ⟨f,hf,UnitaryDualAction.trace_of_fixed f hfix⟩
end Kadison.OrbitStateHull
end
end
end
end OAI
-- FiniteStrongTest
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped Topology
namespace Kadison.FiniteStrongTest
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def evaluation (M : VonNeumannAlgebra H) (x : H) : M →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun a => (a : H →L[ℂ] H) x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    ‖x‖ (fun a => by
      change ‖(a : H →L[ℂ] H) x‖≤‖x‖*‖(a:H →L[ℂ] H)‖
      rw [mul_comm]
      exact (a : H →L[ℂ] H).le_opNorm x)
def testMap (M : VonNeumannAlgebra H) (v : ℕ → H) (N : ℕ) : M →L[ℂ] PiLp 2 (fun _ : Fin N => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j : Fin N => evaluation M (v j)))
@[simp] lemma testMap_apply (M : VonNeumannAlgebra H) (v : ℕ → H) (N : ℕ) (a : M)
    (j : Fin N) : testMap M v N a j=(a : H →L[ℂ] H) (v j) := rfl
lemma strong_null_of_dense_tests (M : VonNeumannAlgebra H) (v : ℕ → H) (hv : DenseRange v)
    (T : ℕ → M) (hT : ∀ n,‖T n‖≤1)
    (ht : ∀ n,∀ j : Fin n,‖(T n : H →L[ℂ] H) (v j)‖≤1/((n:ℝ)+1)) :
    ∀ x,Tendsto (fun n => (T n : H →L[ℂ] H) x) atTop (𝓝 0) := by
  intro x
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := hv.exists_dist_lt x (by positivity : (0:ℝ)<ε/3)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (by positivity : (0:ℝ)<ε/3))
  refine ⟨max N (j+1),?_⟩
  intro n hn
  have hnN : N≤n := le_trans (le_max_left _ _) hn
  have hjn : j<n := by omega
  have he : (T n : H →L[ℂ] H) x=(T n : H →L[ℂ] H) (x-v j)+(T n : H →L[ℂ] H) (v j) := by simp
  have hb : ‖(T n : H →L[ℂ] H) (x-v j)‖≤‖x-v j‖ := by
    calc
      _ ≤ ‖T n‖*‖x-v j‖ := (T n : H →L[ℂ] H).le_opNorm _
      _ ≤ 1*‖x-v j‖ := mul_le_mul_of_nonneg_right (hT n) (norm_nonneg _)
      _ = _ := one_mul _
  have hd : ‖x-v j‖<ε/3 := by simpa only [dist_eq_norm] using hj
  have hb2 := ht n ⟨j,hjn⟩
  have hh : ‖(T n : H →L[ℂ] H) x‖<ε := by
    rw [he]
    have hh := norm_add_le ((T n : H →L[ℂ] H) (x-v j)) ((T n : H →L[ℂ] H) (v j))
    have hsmall := hN n hnN
    change ‖(T n : H →L[ℂ] H) (v j)‖≤1/((n:ℝ)+1) at hb2
    linarith
  simpa only [dist_zero_right,Real.norm_eq_abs,abs_norm] using hh
theorem exists_test (M : VonNeumannAlgebra H) (v : ℕ → H) (hv : DenseRange v)
    (f : StrongDual ℂ M)
    (hf : ∀ T : ℕ → M,(∀ n,‖T n‖≤1) →
      (∀ x,Tendsto (fun n => (T n : H →L[ℂ] H) x) atTop (𝓝 0)) →
      Tendsto (fun n => f (T n)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ,∀ a : M,‖a‖≤1 → (∀ j : Fin N,‖(a : H →L[ℂ] H) (v j)‖≤1/((N:ℝ)+1)) →
      ‖f a‖≤ε := by
  by_contra h
  push Not at h
  choose T hT ht hlarge using h
  have hlim := (hf T hT (strong_null_of_dense_tests M v hv T hT ht)).norm
  have hsmall : ∀ᶠ n in atTop,‖f (T n)‖<ε := by
    apply hlim.eventually_lt_const
    simpa only [norm_zero] using hε
  obtain ⟨n,hn⟩ := hsmall.exists
  exact (hlarge n).not_ge hn.le
end Kadison.FiniteStrongTest
end
end
end
end OAI
-- FiniteTestHahnBanach
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison.FiniteTestHahnBanach
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
lemma scaled_test_bound (f : StrongDual ℂ E) (A : E →L[ℂ] F)
    {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ)
    (h : ∀ x : E,‖x‖≤1 → ‖A x‖≤δ → ‖f x‖≤ε) (x : E) :
    ‖f x‖≤ε*max ‖x‖ (‖A x‖/δ) := by
  by_cases hx : x=0
  · subst x
    simp only [map_zero,norm_zero]
    exact mul_nonneg hε.le (le_max_left _ _)
  let r : ℝ := max ‖x‖ (‖A x‖/δ)
  have hr : 0<r := lt_of_lt_of_le (norm_pos_iff.mpr hx) (le_max_left _ _)
  have hxr : ‖x‖≤r := le_max_left _ _
  have har : ‖A x‖≤δ*r := by
    have hh : ‖A x‖/δ≤r := le_max_right _ _
    exact (div_le_iff₀ hδ).mp hh |>.trans_eq (mul_comm _ _)
  have hc : ‖((r⁻¹:ℝ):ℂ)‖=r⁻¹ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  have hx1 : ‖((r⁻¹:ℝ):ℂ) • x‖≤1 := by
    rw [norm_smul,hc]
    calc
      _ ≤ r⁻¹*r := mul_le_mul_of_nonneg_left hxr (le_of_lt (inv_pos.mpr hr))
      _ = 1 := inv_mul_cancel₀ hr.ne'
  have ha1 : ‖A (((r⁻¹:ℝ):ℂ) • x)‖≤δ := by
    rw [map_smul,norm_smul,hc]
    calc
      _ ≤ r⁻¹*(δ*r) := mul_le_mul_of_nonneg_left har (le_of_lt (inv_pos.mpr hr))
      _ = δ := by field_simp
  have hh := h (((r⁻¹:ℝ):ℂ) • x) hx1 ha1
  rw [map_smul,norm_smul,hc] at hh
  have ht := mul_le_mul_of_nonneg_left hh hr.le
  simpa only [←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul,mul_comm] using ht
theorem exists_approx_comp (f : StrongDual ℂ E) (A : E →L[ℂ] F)
    {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ)
    (h : ∀ x : E,‖x‖≤1 → ‖A x‖≤δ → ‖f x‖≤ε) :
    ∃ ψ : StrongDual ℂ F,‖f-ψ.comp A‖≤ε := by
  let g : E →L[ℂ] E×F := ((ε:ℂ) • ContinuousLinearMap.id ℂ E).prod (((ε/δ:ℝ):ℂ) • A)
  have hg (x : E) : g x=((ε:ℂ) • x,((ε/δ:ℝ):ℂ) • A x) := rfl
  have hgnorm (x : E) : ‖g x‖=ε*max ‖x‖ (‖A x‖/δ) := by
    rw [hg,Prod.norm_def]
    simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hε,abs_of_pos (div_pos hε hδ)]
    rw [mul_max_of_nonneg _ _ hε.le]
    congr 1
    ring
  have hgi : Function.Injective g := by
    intro x y hxy
    have hh : (ε:ℂ) • x=(ε:ℂ) • y := congrArg Prod.fst hxy
    exact (smul_right_injective E (by exact_mod_cast hε.ne')) hh
  let e := LinearEquiv.ofInjective g.toLinearMap hgi
  have heb (y : g.toLinearMap.range) : ‖f (e.symm y)‖≤‖y‖ := by
    have hh := scaled_test_bound f A hε hδ h (e.symm y)
    rw [←hgnorm] at hh
    have he : g (e.symm y)=(y:E×F) := LinearEquiv.ofInjective_symm_apply g.toLinearMap y
    rw [he] at hh
    exact hh
  let l : StrongDual ℂ g.toLinearMap.range :=
    (f.toLinearMap.comp e.symm.toLinearMap).mkContinuous 1 (by
      intro y
      change ‖f (e.symm y)‖≤1*‖y‖
      simpa only [one_mul] using heb y)
  have hln : ‖l‖≤1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  obtain ⟨G,hGe,hGn⟩ := exists_extension_norm_eq g.toLinearMap.range l
  have hG : ‖G‖≤1 := hGn.trans_le hln
  have hGg (x : E) : G (g x)=f x := by
    have hh := hGe (e x)
    change G (g x)=f (e.symm (e x)) at hh
    simpa only [LinearEquiv.symm_apply_apply] using hh
  let ψ : StrongDual ℂ F := G.comp (((ε/δ:ℝ):ℂ) • ContinuousLinearMap.inr ℂ E F)
  refine ⟨ψ,?_⟩
  apply (f-ψ.comp A).opNorm_le_bound hε.le
  intro x
  have he : (f-ψ.comp A) x=G ((ε:ℂ) • x,0) := by
    change f x-G (((ε/δ:ℝ):ℂ) • ((0:E),A x))=_
    rw [Prod.smul_mk,smul_zero]
    rw [←hGg x,hg,←map_sub]
    congr 1
    simp
  rw [he]
  calc
    _ ≤ ‖G‖*‖((ε:ℂ) • x,(0:F))‖ := G.le_opNorm _
    _ ≤ 1*‖((ε:ℂ) • x,(0:F))‖ := mul_le_mul_of_nonneg_right hG (norm_nonneg _)
    _ = ε*‖x‖ := by
      simp [Prod.norm_def,norm_smul,abs_of_pos hε,mul_nonneg hε.le (norm_nonneg x)]
end Kadison.FiniteTestHahnBanach
end
end
end
end OAI
-- NormalPredual
namespace OAI
noncomputable section
section
noncomputable section
open Filter ContinuousLinearMapWOT
open scoped Topology InnerProductSpace
namespace Kadison.NormalPredual
open FiniteStrongTest
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def coefficient (M : VonNeumannAlgebra H) (v : ℕ → H) (N : ℕ)
    (y : PiLp 2 (fun _ : Fin N => H)) : StrongDual ℂ M :=
  (innerSL ℂ y).comp (testMap M v N)
def finiteTests (M : VonNeumannAlgebra H) (v : ℕ → H) : Set (StrongDual ℂ M) :=
  ⋃ N : ℕ,Set.range (coefficient M v N)
lemma finiteTests_separable [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) (v : ℕ → H) : TopologicalSpace.IsSeparable (finiteTests M v) := by
  apply TopologicalSpace.IsSeparable.iUnion
  intro N
  apply TopologicalSpace.isSeparable_range
  exact (innerSL ℂ).continuous.clm_comp_const (testMap M v N)
theorem mem_closure_of_strong_null (M : VonNeumannAlgebra H) (v : ℕ → H)
    (hv : DenseRange v) (f : StrongDual ℂ M)
    (hf : ∀ T : ℕ → M,(∀ n,‖T n‖≤1) →
      (∀ x,Tendsto (fun n => (T n : H →L[ℂ] H) x) atTop (𝓝 0)) →
      Tendsto (fun n => f (T n)) atTop (𝓝 0)) :
    f∈closure (finiteTests M v) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_test M v hv f hf (ε/2) (by positivity)
  obtain ⟨ψ,hψ⟩ := FiniteTestHahnBanach.exists_approx_comp f (testMap M v N)
    (by positivity : (0:ℝ)<ε/2) (by positivity : (0:ℝ)<1/((N:ℝ)+1)) (by
      intro a ha htest
      apply hN a ha
      intro j
      exact (PiLp.norm_apply_le (testMap M v N a) j).trans htest)
  let y := (InnerProductSpace.toDual ℂ (PiLp 2 (fun _ : Fin N => H))).symm ψ
  have he : coefficient M v N y=ψ.comp (testMap M v N) := by
    apply ContinuousLinearMap.ext
    intro a
    change inner ℂ ((InnerProductSpace.toDual ℂ (PiLp 2 (fun _ : Fin N => H))).symm ψ)
      (testMap M v N a)=ψ (testMap M v N a)
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨coefficient M v N y,Set.mem_iUnion.mpr ⟨N,Set.mem_range_self y⟩,?_⟩
  rw [he,dist_eq_norm]
  exact hψ.trans_lt (by linarith)
def BoundedWOTContinuous (M : VonNeumannAlgebra H) (f : StrongDual ℂ M) : Prop :=
  ∀ C : ℝ,Continuous (fun a : {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C} =>
    f ⟨a.val.toCLM,a.property.1⟩)
lemma coefficient_normal (M : VonNeumannAlgebra H) (v : ℕ → H) (N : ℕ)
    (y : PiLp 2 (fun _ : Fin N => H)) : BoundedWOTContinuous M (coefficient M v N y) := by
  intro C
  change Continuous (fun a : {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C} =>
    inner ℂ y (testMap M v N ⟨a.val.toCLM,a.property.1⟩))
  simp_rw [PiLp.inner_apply,testMap_apply]
  apply continuous_finsetSum
  intro j _
  exact ContinuousLinearMapWOT.continuous_inner_apply continuous_subtype_val (v j) (y j)
theorem normal_of_mem_closure (M : VonNeumannAlgebra H) (v : ℕ → H)
    {f : StrongDual ℂ M} (hf : f∈closure (finiteTests M v)) : BoundedWOTContinuous M f := by
  obtain ⟨g,hg,hlim⟩ := mem_closure_iff_seq_limit.mp hf
  intro C
  let D := {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C}
  let a (T : D) : M := ⟨T.val.toCLM,T.property.1⟩
  have hn : Tendsto (fun n => ‖g n-f‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hlim.sub (tendsto_const_nhds (x:=f))).norm
  have hu : TendstoUniformly (fun n (T:D) => g n (a T)) (fun T => f (a T)) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hev := hn.eventually_lt_const (by positivity : (0:ℝ)<ε/(|C|+1))
    filter_upwards [hev] with n hn
    intro T
    have ha : ‖a T‖≤|C|+1 := (show ‖a T‖≤C from T.property.2).trans
      (by linarith [le_abs_self C])
    have hb : ‖(g n-f) (a T)‖≤‖g n-f‖*(|C|+1) :=
      ((g n-f).le_opNorm (a T)).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
    have hh : ‖g n-f‖*(|C|+1)<ε := (lt_div_iff₀ (by positivity : (0:ℝ)< |C|+1)).mp hn
    rw [dist_eq_norm,norm_sub_rev]
    exact hb.trans_lt hh
  apply hu.continuous
  apply Filter.Eventually.frequently
  apply Filter.Eventually.of_forall
  intro n
  obtain ⟨N,y,hy⟩ := Set.mem_iUnion.mp (hg n)
  rw [←hy]
  exact coefficient_normal M v N y C
end Kadison.NormalPredual
end
end
end
end OAI
-- PositiveCauchySchwarz
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.PositiveWOT
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma sqrt_inner (A : H →L[ℂ] H) (ha : 0≤A) (x y : H) :
    inner ℂ (CFC.sqrt A x) (CFC.sqrt A y)=inner ℂ (A x) y := by
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A))
  have he := hs (CFC.sqrt A x) y
  have hh : CFC.sqrt A*CFC.sqrt A=A := by simpa only [pow_two] using CFC.sq_sqrt A ha
  change inner ℂ ((CFC.sqrt A*CFC.sqrt A) x) y=
    inner ℂ (CFC.sqrt A x) (CFC.sqrt A y) at he
  exact he.symm.trans (congrArg (fun T : H →L[ℂ] H => inner ℂ (T x) y) hh)
lemma sqrt_norm_sq (A : H →L[ℂ] H) (ha : 0≤A) (x : H) :
    ‖CFC.sqrt A x‖^2=(inner ℂ (A x) x).re := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),sqrt_inner A ha x x]
  rfl
lemma positive_cauchySchwarz (A : H →L[ℂ] H) (ha : 0≤A) (x y : H) :
    ‖inner ℂ (A x) y‖^2≤(inner ℂ (A x) x).re*(inner ℂ (A y) y).re := by
  have hh := norm_inner_le_norm (𝕜:=ℂ) (CFC.sqrt A x) (CFC.sqrt A y)
  have hs := sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr hh
  rw [mul_pow,sqrt_norm_sq A ha x,sqrt_norm_sq A ha y,sqrt_inner A ha x y] at hs
  exact hs
lemma inverse_cauchySchwarz (A : (H →L[ℂ] H)ˣ) (ha : 0≤(A:H →L[ℂ] H)) (x y : H) :
    ‖inner ℂ x y‖^2≤(inner ℂ ((↑A⁻¹:H →L[ℂ] H) x) x).re*(inner ℂ ((A:H →L[ℂ] H) y) y).re := by
  have hh := positive_cauchySchwarz (A:H →L[ℂ] H) ha ((↑A⁻¹:H →L[ℂ] H) x) y
  have he : (A:H →L[ℂ] H) ((↑A⁻¹:H →L[ℂ] H) x)=x := by
    change ((A:H →L[ℂ] H)*(↑A⁻¹:H →L[ℂ] H)) x=x
    rw [Units.mul_inv,one_apply_eq_self]
  rw [he] at hh
  have hre : (inner ℂ x ((↑A⁻¹:H →L[ℂ] H) x)).re=
      (inner ℂ ((↑A⁻¹:H →L[ℂ] H) x) x).re := inner_re_symm (𝕜:=ℂ) _ _
  rw [hre] at hh
  exact hh
end Kadison.PositiveWOT
end
end
end
end OAI
-- PositiveWOT
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.PositiveWOT
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in
private lemma positive_diff {A B : H →L[ℂ] H} : 0 ≤ B - A ↔ A ≤ B :=
  (ContinuousLinearMap.nonneg_iff_isPositive _).trans (ContinuousLinearMap.le_def _ _).symm
omit [CompleteSpace H] in
lemma inner_mono {A B : H →L[ℂ] H} (h : A≤B) (x : H) :
    (inner ℂ (A x) x).re≤(inner ℂ (B x) x).re := by
  have hp := (ContinuousLinearMap.nonneg_iff_isPositive _).mp (positive_diff.mpr h)
  have hh : 0≤(inner ℂ ((B-A) x) x).re := hp.re_inner_nonneg_left x
  simpa only [sub_apply,inner_sub_left,Complex.sub_re,sub_nonneg] using hh
omit [CompleteSpace H] in
lemma nonneg_limit {l : Filter I} [l.NeBot] {T : I → H →L[ℂ] H} {W : H →L[ℂ] H}
    (ht : ∀ x y,Tendsto (fun i => inner ℂ (T i x) y) l (𝓝 (inner ℂ (W x) y)))
    (hp : ∀ᶠ i in l,0≤T i) : 0≤W := by
  apply (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
  apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
  intro x
  have hh : 0 ≤ inner ℂ (W x) x := ge_of_tendsto (ht x x) (hp.mono fun i hi =>
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hi).inner_nonneg_left x)
  exact ⟨Complex.ext (by simp) (by simpa using hh.2),hh.1⟩
omit [CompleteSpace H] in
lemma le_limit {l : Filter I} [l.NeBot] {T : I → H →L[ℂ] H} {W A : H →L[ℂ] H}
    (ht : ∀ x y,Tendsto (fun i => inner ℂ (T i x) y) l (𝓝 (inner ℂ (W x) y)))
    (hp : ∀ᶠ i in l,A≤T i) : A≤W := by
  apply positive_diff.mp
  refine nonneg_limit (T:=fun i => T i-A) ?_ (hp.mono fun _ hi => positive_diff.mpr hi)
  intro x y
  simpa only [sub_apply,inner_sub_left] using
    ((ht x y).sub (tendsto_const_nhds (x:=inner ℂ (A x) y)))
omit [CompleteSpace H] in
lemma limit_le {l : Filter I} [l.NeBot] {T : I → H →L[ℂ] H} {W A : H →L[ℂ] H}
    (ht : ∀ x y,Tendsto (fun i => inner ℂ (T i x) y) l (𝓝 (inner ℂ (W x) y)))
    (hp : ∀ᶠ i in l,T i≤A) : W≤A := by
  apply positive_diff.mp
  refine nonneg_limit (T:=fun i => A-T i) ?_ (hp.mono fun _ hi => positive_diff.mpr hi)
  intro x y
  simpa only [sub_apply,inner_sub_left] using
    ((tendsto_const_nhds (x:=inner ℂ (A x) y)).sub (ht x y))
lemma contraction_square_le {A : H →L[ℂ] H} (ha : 0≤A) (h1 : A≤1) : A*A≤A := by
  have hc : Commute A (1-A) := (Commute.one_right A).sub_right (Commute.refl A)
  have hh := hc.mul_nonneg ha (sub_nonneg.mpr h1)
  have he : A*(1-A)=A-A*A := by noncomm_ring
  rw [he] at hh
  exact sub_nonneg.mp hh
lemma contraction_norm_sq_le {A : H →L[ℂ] H} (ha : 0≤A) (h1 : A≤1) (x : H) :
    ‖A x‖^2≤(inner ℂ (A x) x).re := by
  have hh := inner_mono (contraction_square_le ha h1) x
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (IsSelfAdjoint.of_nonneg ha)
  have he : inner ℂ ((A*A) x) x=inner ℂ (A x) (A x) := hs (A x) x
  rw [he] at hh
  rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
  exact hh
theorem exists_strong_inf (M : VonNeumannAlgebra H) (P : ℕ → H →L[ℂ] H)
    (hPM : ∀ n,P n∈M) (hpos : ∀ n,0≤P n) (hone : ∀ n,P n≤1) (hmono : Antitone P) :
    ∃ B : H →L[ℂ] H,B∈M ∧ 0≤B ∧ B≤1 ∧ (∀ n,B≤P n) ∧
      (∀ x,Tendsto (fun n => P n x) atTop (𝓝 (B x))) := by
  let ω : Ultrafilter ℕ := Ultrafilter.of atTop
  have hω : (ω : Filter ℕ)≤atTop := Ultrafilter.of_le atTop
  obtain ⟨B,hBn,hlim⟩ := WeakOperatorLimit.exists_ultralimit ω P 1 zero_le_one
    (fun n => (CStarAlgebra.norm_le_one_iff_of_nonneg _ (hpos n)).mpr (hone n))
  have hBpos : 0≤B := nonneg_limit hlim (Eventually.of_forall hpos)
  have hB1 : B≤1 := limit_le hlim (Eventually.of_forall hone)
  have hBP (n : ℕ) : B≤P n := limit_le hlim
    (((eventually_ge_atTop n).filter_mono hω).mono fun m hnm => hmono hnm)
  refine ⟨B,WeakOperatorLimit.mem_vonNeumann hlim M (Eventually.of_forall hPM),hBpos,hB1,hBP,?_⟩
  intro x
  have hscalar : Tendsto (fun n => (inner ℂ ((P n-B) x) x).re) (ω : Filter ℕ) (𝓝 0) := by
    simpa only [sub_apply,inner_sub_left,Complex.sub_re,Function.comp_apply,sub_self]
      using (Complex.continuous_re.tendsto _ |>.comp (hlim x x)).sub (tendsto_const_nhds (x:=(inner ℂ (B x) x).re))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := (hscalar.eventually_lt_const (sq_pos_of_pos hε)).exists
  refine ⟨N,?_⟩
  intro n hn
  have hDpos : 0≤P n-B := sub_nonneg.mpr (hBP n)
  have hD1 : P n-B≤1 := (sub_le_self _ hBpos).trans (hone n)
  have hsq := contraction_norm_sq_le hDpos hD1 x
  have hle := inner_mono (sub_le_sub_right (hmono hn) B) x
  have hlt : ‖(P n-B) x‖<ε := by nlinarith [norm_nonneg ((P n-B) x)]
  simpa only [dist_eq_norm,sub_apply] using hlt
end Kadison.PositiveWOT
end
end
end
end OAI
-- InverseLimit
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.PositiveWOT
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma units_inverse_mem (M : VonNeumannAlgebra H) (A : (H →L[ℂ] H)ˣ)
    (hA : (A:H →L[ℂ] H)∈M) : (↑A⁻¹:H →L[ℂ] H)∈M := by
  change (↑A⁻¹:H →L[ℂ] H)∈M.carrier
  rw [←M.centralizer_centralizer']
  intro T hT
  exact (show Commute (A:H →L[ℂ] H) T from hT _ hA).units_inv_left.eq.symm
theorem exists_injective_inverse_limit (M : VonNeumannAlgebra H)
    (S : ℕ → H →L[ℂ] H) (hSM : ∀ n,S n∈M) (hone : ∀ n,1≤S n)
    (hmono : Monotone S) (v : J → H) (hdense : DenseRange v)
    (hbounded : ∀ j,∃ C : ℝ,∀ n,(inner ℂ (S n (v j)) (v j)).re≤C) :
    ∃ B : H →L[ℂ] H,B∈M ∧ 0≤B ∧ B≤1 ∧ Function.Injective B ∧
      (∀ n,B≤Ring.inverse (S n)) ∧
      (∀ x,Tendsto (fun n => Ring.inverse (S n) x) atTop (𝓝 (B x))) := by
  let U (n : ℕ) : (H →L[ℂ] H)ˣ := (CStarAlgebra.isUnit_of_le 1 (hone n)).unit
  have hu (n : ℕ) : (U n:H →L[ℂ] H)=S n := IsUnit.unit_spec _
  have hp (n : ℕ) : 0≤(U n:H →L[ℂ] H) := by rw [hu]; exact zero_le_one.trans (hone n)
  let P (n : ℕ) : H →L[ℂ] H := (↑(U n)⁻¹:H →L[ℂ] H)
  have hPeq (n : ℕ) : P n=Ring.inverse (S n) := by rw [←hu,Ring.inverse_unit]
  have hPM (n : ℕ) : P n∈M := units_inverse_mem M (U n) (by rw [hu]; exact hSM n)
  have hPpos (n : ℕ) : 0≤P n := CFC.inv_nonneg_of_nonneg (U n) (hp n)
  have hPone (n : ℕ) : P n≤1 := CStarAlgebra.inv_le_one (by change (1:H →L[ℂ] H)≤(U n:H →L[ℂ] H); rw [hu]; exact hone n)
  have hPmono : Antitone P := by
    intro n m hnm
    exact CStarAlgebra.inv_le_inv (hp n) (by rw [hu,hu]; exact hmono hnm)
  obtain ⟨B,hBM,hBpos,hB1,hBP,hlim⟩ := exists_strong_inf M P hPM hPpos hPone hPmono
  have hker : ∀ x,B x=0 → x=0 := by
    intro x hx
    have hin (j : J) : inner ℂ x (v j)=0 := by
      obtain ⟨C,hC⟩ := hbounded j
      have hh (n : ℕ) : ‖inner ℂ x (v j)‖^2≤(inner ℂ (P n x) x).re*C := by
        have hcs := inverse_cauchySchwarz (U n) (hp n) x (v j)
        rw [hu] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_left (hC n)
          (((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hPpos n)).re_inner_nonneg_left x))
      have ht : Tendsto (fun n => (inner ℂ (P n x) x).re*C) atTop (𝓝 0) := by
        have hh := (Complex.continuous_re.tendsto _ |>.comp
          ((hlim x).inner (tendsto_const_nhds (x:=x)))).mul_const C
        simpa only [hx,inner_zero_left,Complex.zero_re,zero_mul,Function.comp_apply] using hh
      have hz : ‖inner ℂ x (v j)‖^2≤0 := ge_of_tendsto ht (Eventually.of_forall hh)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (inner ℂ x (v j))])
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    exact hdense.induction_on (p:=fun y => inner ℂ x y=0) x
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hin
  refine ⟨B,hBM,hBpos,hB1,?_,?_,?_⟩
  · intro x y hxy
    apply sub_eq_zero.mp
    apply hker
    simp only [map_sub,hxy,sub_self]
  · intro n; rw [←hPeq]; exact hBP n
  · intro x; simpa only [hPeq] using hlim x
end Kadison.PositiveWOT
end
end
end
end OAI
-- WeightedSubsequence
namespace OAI
noncomputable section
section
noncomputable section
open Filter Finset
open scoped Topology
namespace Kadison.PositiveWOT
theorem exists_weighted_subsequence (q : ℕ → ℕ → ℝ)
    (hq : ∀ n j,0≤q n j) (ht : ∀ j,Tendsto (fun n => q n j) atTop (𝓝 0)) :
    ∃ u : ℕ → ℕ,StrictMono u ∧ ∀ j,∃ C : ℝ,∀ N,
      ∑ k∈range N,((k:ℝ)+1)*q (u k) j≤C := by
  have hev (k : ℕ) : ∀ᶠ n in atTop,∀ j∈range (k+1),
      q n j≤(1/2:ℝ)^k/((k:ℝ)+1) := by
    apply (eventually_all_finset (range (k+1))).mpr
    intro j _
    exact ((ht j).eventually_lt_const (by positivity : (0:ℝ)<(1/2:ℝ)^k/((k:ℝ)+1))).mono
      fun _ h => h.le
  obtain ⟨u,hu,huq⟩ := Tendsto.subseq_mem (V:=fun k => {n | ∀ j∈range (k+1),
    q n j≤(1/2:ℝ)^k/((k:ℝ)+1)}) hev (tendsto_id (α:=ℕ) : Tendsto id atTop atTop)
  refine ⟨u,hu,?_⟩
  intro j
  let z (k : ℕ) : ℝ := ((k:ℝ)+1)*q (u k) j
  have hz (k : ℕ) : 0≤z k := mul_nonneg (by positivity) (hq _ _)
  have hsmall (k : ℕ) (hjk : j≤k) : z k≤(1/2:ℝ)^k := by
    have h := huq k j (mem_range.mpr (by omega))
    dsimp [z]
    simpa only [mul_comm,id_eq] using (le_div_iff₀ (by positivity : (0:ℝ)<(k:ℝ)+1)).mp h
  refine ⟨(∑ k∈range j,z k)+2,?_⟩
  intro N
  change (∑ k∈range N,z k)≤_
  rcases le_total N j with hNj|hjN
  · have hh : (∑ k∈range N,z k)≤∑ k∈range j,z k :=
      sum_le_sum_of_subset_of_nonneg (range_mono hNj) (fun k _ _ => hz k)
    linarith
  · rw [←sum_range_add_sum_Ico z hjN]
    refine add_le_add le_rfl ?_
    calc
      (∑ k∈Ico j N,z k)≤∑ k∈Ico j N,(1/2:ℝ)^k :=
        sum_le_sum (fun k hk => hsmall k (mem_Ico.mp hk).1)
      _ ≤ ∑ k∈range N,(1/2:ℝ)^k := sum_le_sum_of_subset_of_nonneg
        (by intro k hk; exact mem_range.mpr (mem_Ico.mp hk).2) (by intros; positivity)
      _ ≤ 2 := sum_geometric_two_le N
end Kadison.PositiveWOT
end
end
end
end OAI
-- SmoothingSubsequence
namespace OAI
noncomputable section
section
noncomputable section
open Filter Finset
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.PositiveWOT
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma sandwich_nonneg {A B : H →L[ℂ] H} (hA : 0≤A) (hB : IsSelfAdjoint B) : 0≤B*A*B := by
  simpa using hB.conjugate_le_conjugate hA
lemma inverse_sandwich_le (S : H →L[ℂ] H) (hS : 1≤S) {A : H →L[ℂ] H} (hA : A≤S) :
    Ring.inverse S*A*Ring.inverse S≤Ring.inverse S := by
  let U := (CStarAlgebra.isUnit_of_le 1 hS).unit
  have hu : (U:H →L[ℂ] H)=S := IsUnit.unit_spec _
  have hi : Ring.inverse S=(↑U⁻¹:H →L[ℂ] H) := by rw [←hu,Ring.inverse_unit]
  have hpos : 0≤(↑U⁻¹:H →L[ℂ] H) := CFC.inv_nonneg_of_nonneg U (by rw [hu]; exact zero_le_one.trans hS)
  rw [hi]
  have hh := (IsSelfAdjoint.of_nonneg hpos).conjugate_le_conjugate hA
  rw [←hu,Units.inv_mul,one_mul] at hh
  exact hh
lemma sandwich_inner {A B : H →L[ℂ] H} (hb : IsSelfAdjoint B) (x y : H) :
    inner ℂ ((B*A*B) x) y=inner ℂ (A (B x)) (B y) := by
  have hh := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hb (A (B x)) y
  exact hh
lemma sandwich_strong_limit {P : ℕ → H →L[ℂ] H} {B A : H →L[ℂ] H}
    (hP : ∀ n,IsSelfAdjoint (P n)) (hB : IsSelfAdjoint B)
    (ht : ∀ x,Tendsto (fun n => P n x) atTop (𝓝 (B x))) (x y : H) :
    Tendsto (fun n => inner ℂ ((P n*A*P n) x) y) atTop (𝓝 (inner ℂ ((B*A*B) x) y)) := by
  simp only [sandwich_inner (hP _),sandwich_inner hB]
  exact (A.continuous.tendsto _ |>.comp (ht x)).inner (ht y)
theorem exists_smoothing_subsequence [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) (A : ℕ → H →L[ℂ] H) (hAM : ∀ n,A n∈M)
    (hA : ∀ n,0≤A n) (ht : ∀ x,Tendsto (fun n => A n x) atTop (𝓝 0)) :
    ∃ u : ℕ → ℕ,StrictMono u ∧ ∃ B : H →L[ℂ] H,
      B∈M ∧ 0≤B ∧ B≤1 ∧ Function.Injective B ∧
      ∀ k,‖B*A (u k)*B‖≤1/((k:ℝ)+1) := by
  obtain ⟨v,hv⟩ := TopologicalSpace.exists_dense_seq H
  let q (n j : ℕ) := (inner ℂ (A n (v j)) (v j)).re
  have hq (n j : ℕ) : 0≤q n j :=
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hA n)).re_inner_nonneg_left _
  have hqt (j : ℕ) : Tendsto (fun n => q n j) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => (inner ℂ (A n (v j)) (v j)).re) atTop (𝓝 ((inner ℂ (0:H) (v j)).re)) :=
      Complex.continuous_re.tendsto _ |>.comp ((ht (v j)).inner (tendsto_const_nhds (x:=v j)))
    simpa only [q,Function.comp_apply,inner_zero_left,Complex.zero_re] using hh
  obtain ⟨u,hu,hbounded⟩ := exists_weighted_subsequence q hq hqt
  let S (N : ℕ) : H →L[ℂ] H := 1+∑ k∈range N,((k:ℝ)+1) • A (u k)
  have hp (k : ℕ) : 0≤((k:ℝ)+1) • A (u k) := smul_nonneg (by positivity) (hA _)
  have hS1 (N : ℕ) : 1≤S N := le_add_of_nonneg_right (sum_nonneg fun k _ => hp k)
  have hSM (N : ℕ) : S N∈M := M.add_mem M.one_mem
    (M.sum_mem fun k _ => by
      rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
      change (Complex.ofReal ((k:ℝ)+1)) • A (u k)∈M
      exact M.toStarSubalgebra.smul_mem (hAM (u k)) (Complex.ofReal ((k:ℝ)+1)))
  have hSmono : Monotone S := by
    intro n m hnm
    exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (range_mono hnm) (fun k _ _ => hp k))
  have hform (N j : ℕ) : (inner ℂ (S N (v j)) (v j)).re=
      (inner ℂ (v j) (v j)).re+∑ k∈range N,((k:ℝ)+1)*q (u k) j := by
    have hsm (r : ℝ) (T : H →L[ℂ] H) :
        inner ℂ ((r • T) (v j)) (v j)=r • inner ℂ (T (v j)) (v j) := by
      rw [smul_apply,RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_real_left]
    simp only [S,add_apply,one_apply_eq_self,
      _root_.sum_apply,inner_add_left,sum_inner,hsm,
      Complex.add_re,Complex.re_sum,Complex.smul_re,smul_eq_mul,q]
  have hSb (j : ℕ) : ∃ C : ℝ,∀ N,(inner ℂ (S N (v j)) (v j)).re≤C := by
    obtain ⟨C,hC⟩ := hbounded j
    exact ⟨(inner ℂ (v j) (v j)).re+C,fun N => by rw [hform]; exact add_le_add le_rfl (hC N)⟩
  obtain ⟨B,hBM,hBp,hB1,hBi,hBSl,hBS⟩ := exists_injective_inverse_limit M S hSM hS1 hSmono v hv hSb
  refine ⟨u,hu,B,hBM,hBp,hB1,hBi,?_⟩
  intro k
  have hBB : IsSelfAdjoint B := IsSelfAdjoint.of_nonneg hBp
  have hSipos (n : ℕ) : 0≤Ring.inverse (S n) := by
    let U := (CStarAlgebra.isUnit_of_le 1 (hS1 n)).unit
    have hu : (U:H →L[ℂ] H)=S n := IsUnit.unit_spec _
    rw [←hu,Ring.inverse_unit]
    exact CFC.inv_nonneg_of_nonneg U (by rw [hu]; exact zero_le_one.trans (hS1 n))
  have hSi1 (n : ℕ) : Ring.inverse (S n)≤1 := by
    let U := (CStarAlgebra.isUnit_of_le 1 (hS1 n)).unit
    have hu : (U:H →L[ℂ] H)=S n := IsUnit.unit_spec _
    rw [←hu,Ring.inverse_unit]
    exact CStarAlgebra.inv_le_one (by change 1≤(U:H →L[ℂ] H); rw [hu]; exact hS1 n)
  have hsand : B*(((k:ℝ)+1) • A (u k))*B≤1 := by
    apply limit_le (sandwich_strong_limit (fun n => IsSelfAdjoint.of_nonneg (hSipos n)) hBB hBS)
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    have hle : ((k:ℝ)+1) • A (u k)≤S n := by
      have hh : ((k:ℝ)+1) • A (u k)≤∑ j∈range n,((j:ℝ)+1) • A (u j) :=
        single_le_sum (fun j _ => hp j) (mem_range.mpr (by omega))
      exact hh.trans (le_add_of_nonneg_left zero_le_one)
    exact (inverse_sandwich_le (S n) (hS1 n) hle).trans (hSi1 n)
  rw [mul_smul_comm,smul_mul_assoc] at hsand
  have hnorm := (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (smul_nonneg (by positivity : (0:ℝ)≤(k:ℝ)+1) (sandwich_nonneg (hA _) hBB))).mpr hsand
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ)≤(k:ℝ)+1)] at hnorm
  exact (le_div_iff₀ (by positivity : (0:ℝ)<(k:ℝ)+1)).mpr (by simpa only [mul_comm] using hnorm)
end Kadison.PositiveWOT
end
end
end
end OAI
-- SpectralThreshold
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.PositiveWOT
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma positive_apply_eq_zero {A : H →L[ℂ] H} (ha : 0≤A) {x : H}
    (hx : (inner ℂ (A x) x).re=0) : A x=0 := by
  have hh := positive_cauchySchwarz A ha x (A x)
  rw [hx,zero_mul] at hh
  have hn : inner ℂ (A x) (A x)=0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (inner ℂ (A x) (A x))])
  exact (inner_self_eq_zero (𝕜:=ℂ)).mp hn
lemma rightSupport_mono {A B : H →L[ℂ] H} (hA : 0≤A) (hB : 0≤B) (hab : A≤B) :
    Polar.rightSupport A≤Polar.rightSupport B := by
  have hp := Polar.isProjection_rightSupport B
  have hfix : B*Polar.rightSupport B=B := by
    simpa only [CFC.abs_of_nonneg B hB] using Polar.abs_mul_initial B
  have he : B*(1-Polar.rightSupport B)=0 := by rw [mul_sub,mul_one,hfix,sub_self]
  have ha : A*(1-Polar.rightSupport B)=0 := by
    ext x
    change A ((1-Polar.rightSupport B) x)=0
    apply positive_apply_eq_zero hA
    have hh := inner_mono hab ((1-Polar.rightSupport B) x)
    have hz : B ((1-Polar.rightSupport B) x)=0 := congrArg (fun T : H →L[ℂ] H => T x) he
    rw [hz,inner_zero_left,Complex.zero_re] at hh
    exact le_antisymm hh (((ContinuousLinearMap.nonneg_iff_isPositive _).mp hA).re_inner_nonneg_left _)
  apply Polar.rightSupport_le A (Polar.rightSupport B) hp
  rw [mul_sub,mul_one,sub_eq_zero] at ha
  exact ha.symm
lemma cfc_shift_posPart (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (r : ℝ) :
    (B-r • (1:H →L[ℂ] H))⁺=cfc (fun t : ℝ => (t-r)⁺) B := by
  rw [CFC.posPart_def,cfcₙ_eq_cfc]
  have he : cfc (fun t : ℝ => t-r) B=B-r • (1:H →L[ℂ] H) := by
    change cfc (fun t : ℝ => id t - (fun _ : ℝ => r) t) B = _
    rw [cfc_sub (id : ℝ → ℝ) (fun _ => r),cfc_id ℝ B hB,cfc_const r B hB]
    exact congrArg (B-·) (Algebra.algebraMap_eq_smul_one r)
  rw [←he]
  exact (cfc_comp (fun t : ℝ => t⁺) (fun t : ℝ => t-r) B).symm
def threshold (B : H →L[ℂ] H) (r : ℝ) : H →L[ℂ] H :=
  Polar.rightSupport (B-r • (1:H →L[ℂ] H))⁺
lemma threshold_projection (B : H →L[ℂ] H) (r : ℝ) : IsStarProjection (threshold B r) :=
  Polar.isProjection_rightSupport _
lemma threshold_mem (M : VonNeumannAlgebra H) {B : H →L[ℂ] H} (hB : B∈M) (r : ℝ) :
    threshold B r∈M := by
  apply Polar.rightSupport_mem M
  apply Polar.posPart_mem M
  apply M.toStarSubalgebra.sub_mem hB
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  change (Complex.ofReal r) • (1:H →L[ℂ] H)∈M
  exact M.toStarSubalgebra.smul_mem M.one_mem _
lemma threshold_antitone {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) : Antitone (threshold B) := by
  intro r s hrs
  have hle : (B-s • (1:H →L[ℂ] H))⁺≤(B-r • (1:H →L[ℂ] H))⁺ := by
    rw [cfc_shift_posPart B hB,cfc_shift_posPart B hB]
    exact cfc_mono (R:=ℝ) (a:=B) (fun t _ => sup_le_sup (sub_le_sub_left hrs t) le_rfl)
      (Continuous.continuousOn ((continuous_id.sub continuous_const).max continuous_const))
      (Continuous.continuousOn ((continuous_id.sub continuous_const).max continuous_const))
  exact rightSupport_mono (CFC.posPart_nonneg (B-s • (1:H →L[ℂ] H)))
    (CFC.posPart_nonneg (B-r • (1:H →L[ℂ] H))) hle
lemma threshold_commute {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (r : ℝ) :
    Commute (threshold B r) B := by
  let a : H →L[ℂ] H := B-r • (1:H →L[ℂ] H)
  have hr : Commute (r • (1:H →L[ℂ] H)) B := (Commute.one_left B).smul_left r
  have hc : Commute a B := (Commute.refl B).sub_left hr
  have hp : Commute a⁺ B := hc.cfcₙ_real (·⁺)
  have hs : Commute a⁺ (star B) := by rwa [hB.star_eq]
  have hh : Commute (Polar.partialIsometry a⁺) B := Polar.partialIsometry_commutes a⁺ B hp hs
  rw [Polar.partialIsometry_of_nonneg (CFC.posPart_nonneg a)] at hh
  exact hh
lemma threshold_mul_shift {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (r : ℝ) :
    threshold B r*(B-r • (1:H →L[ℂ] H))=(B-r • (1:H →L[ℂ] H))⁺ := by
  let a := B-r • (1:H →L[ℂ] H)
  have ha : IsSelfAdjoint a := hB.sub ((IsSelfAdjoint.all r).smul (IsSelfAdjoint.one _))
  have hp : Polar.rightSupport a⁺*a⁺=a⁺ := by
    simpa only [CFC.abs_of_nonneg _ (CFC.posPart_nonneg a)] using Polar.initial_mul_abs a⁺
  have hn : Polar.rightSupport a⁺*a⁻=0 :=
    Polar.rightSupport_mul_eq_zero_of_nonneg (CFC.posPart_nonneg a) (CFC.posPart_mul_negPart a)
  change Polar.rightSupport a⁺*a=a⁺
  nth_rw 2 [←CFC.posPart_sub_negPart a ha]
  rw [mul_sub,hp,hn,sub_zero]
end Kadison.PositiveWOT
end
end
end
end OAI
-- SpectralThresholdBounds
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.PositiveWOT
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma threshold_lower {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (r : ℝ) :
    r • threshold B r≤B*threshold B r := by
  have hh := CFC.posPart_nonneg (B-r • (1:H →L[ℂ] H))
  rw [←threshold_mul_shift hB r,mul_sub,mul_smul_comm,mul_one,
    (threshold_commute hB r).eq] at hh
  exact sub_nonneg.mp hh
lemma threshold_remainder {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (r : ℝ) :
    B*(1-threshold B r)≤r • (1-threshold B r) := by
  let a := B-r • (1:H →L[ℂ] H)
  have ha : IsSelfAdjoint a := hB.sub ((IsSelfAdjoint.all r).smul (IsSelfAdjoint.one _))
  have he : (1-threshold B r)*a= -a⁻ := by
    rw [sub_mul,one_mul,threshold_mul_shift hB r]
    change a-a⁺= -a⁻
    nth_rw 1 [←CFC.posPart_sub_negPart a ha]
    abel
  have hh : (1-threshold B r)*a≤0 := he ▸ neg_nonpos.mpr (CFC.negPart_nonneg a)
  dsimp only [a] at hh
  rw [mul_sub,mul_smul_comm,mul_one] at hh
  have hc : Commute (1-threshold B r) B := (Commute.one_left B).sub_left (threshold_commute hB r)
  rw [hc.eq] at hh
  exact sub_nonpos.mp hh
lemma threshold_remainder_nonneg {B : H →L[ℂ] H} (hB : 0≤B) (r : ℝ) :
    0≤B*(1-threshold B r) := by
  exact Commute.mul_nonneg hB (threshold_projection B r).one_sub.nonneg
    (((Commute.one_left B).sub_left (threshold_commute (IsSelfAdjoint.of_nonneg hB) r)).symm)
lemma threshold_lower_whole {B : H →L[ℂ] H} (hB : 0≤B) (r : ℝ) :
    r • threshold B r≤B := by
  have hh := threshold_lower (IsSelfAdjoint.of_nonneg hB) r
  have hl : B*threshold B r≤B := by
    have hh := threshold_remainder_nonneg hB r
    rw [mul_sub,mul_one] at hh
    exact sub_nonneg.mp hh
  exact hh.trans hl
lemma threshold_remainder_norm {B : H →L[ℂ] H} (hB : 0≤B) {r : ℝ} (hr : 0≤r) :
    ‖B*(1-threshold B r)‖≤r := by
  have hh := CStarAlgebra.norm_le_norm_of_nonneg_of_le
    (threshold_remainder_nonneg hB r) (threshold_remainder (IsSelfAdjoint.of_nonneg hB) r)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr] at hh
  exact hh.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left ((threshold_projection B r).one_sub.norm_le _) hr)
lemma threshold_completion_unit {B : H →L[ℂ] H} (hB : 0≤B) {r : ℝ} (hr : 0<r) :
    IsUnit (B+r • (1-threshold B r)) := by
  let E := threshold B r
  have hdecomp : r • (1:H →L[ℂ] H)=r • E+r • (1-E) := by
    rw [smul_sub]
    abel
  have hlow : r • E≤B := threshold_lower_whole hB r
  have hl : r • (1:H →L[ℂ] H)≤B+r • (1-E) := by
    rw [hdecomp]
    exact add_le_add hlow le_rfl
  have hs : IsStrictlyPositive (1:H →L[ℂ] H) := by cfc_tac
  exact CStarAlgebra.isUnit_of_le _ hl (IsStrictlyPositive.smul hr hs)
end Kadison.PositiveWOT
end
end
end
end OAI
-- SpectralCompression
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.PositiveWOT
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma threshold_factor {B : H →L[ℂ] H} (hB : 0≤B) {r : ℝ} (hr : 0<r) :
    ∃ C : H →L[ℂ] H,C*B=threshold B r ∧ B*star C=threshold B r := by
  let E := threshold B r
  let D := B+r • (1-E)
  let U : (H →L[ℂ] H)ˣ := (threshold_completion_unit hB hr).unit
  have hu : (U:H →L[ℂ] H)=D := IsUnit.unit_spec _
  let C := (↑U⁻¹:H →L[ℂ] H)*E
  have hp : E*E=E := (threshold_projection B r).isIdempotentElem.eq
  have he : D*E=B*E := by
    dsimp only [D]
    rw [add_mul,smul_mul_assoc,sub_mul,one_mul,hp,sub_self,smul_zero,add_zero]
  have hc : C*B=E := by
    dsimp only [C]
    rw [mul_assoc,(threshold_commute (IsSelfAdjoint.of_nonneg hB) r).eq,←he,←hu,←mul_assoc,Units.inv_mul,one_mul]
  refine ⟨C,hc,?_⟩
  have hh := congrArg star hc
  simpa only [star_mul,(IsSelfAdjoint.of_nonneg hB).star_eq,
    (show star E=E from (threshold_projection B r).isSelfAdjoint.star_eq)] using hh
lemma threshold_compression_tendsto {B : H →L[ℂ] H} (hB : 0≤B) {r : ℝ} (hr : 0<r)
    (A : ℕ → H →L[ℂ] H)
    (ht : Tendsto (fun n => B*A n*B) atTop (𝓝 0)) :
    Tendsto (fun n => threshold B r*A n*threshold B r) atTop (𝓝 0) := by
  obtain ⟨C,hCB,hBC⟩ := threshold_factor hB hr
  have he (n : ℕ) : threshold B r*A n*threshold B r=C*(B*A n*B)*star C := by
    nth_rw 1 [←hCB]
    nth_rw 1 [←hBC]
    simp only [mul_assoc]
  simp_rw [he]
  simpa only [mul_zero,zero_mul] using (tendsto_const_nhds (x:=C)).mul ht |>.mul (tendsto_const_nhds (x:=star C))
lemma positive_compression_bound {A E : H →L[ℂ] H} (hA : 0≤A) (hA1 : A≤1)
    (hE : IsStarProjection E) : A≤(2:ℝ) • (E*A*E)+(2:ℝ) • (1-E) := by
  let Q := 1-E
  have hQ : IsStarProjection Q := hE.one_sub
  have hsa : IsSelfAdjoint (E-Q) := hE.isSelfAdjoint.sub hQ.isSelfAdjoint
  have hp : 0≤(E-Q)*A*(E-Q) := sandwich_nonneg hA hsa
  have hs : A≤(2:ℝ) • (E*A*E)+(2:ℝ) • (Q*A*Q) := by
    apply sub_nonneg.mp
    convert hp using 1
    dsimp only [Q]
    simp only [two_smul ℝ]
    noncomm_ring
  have hle : Q*A*Q≤Q := by
    have hh := hQ.isSelfAdjoint.conjugate_le_conjugate hA1
    simpa only [mul_one,hQ.isIdempotentElem.eq] using hh
  have htwo : (2:ℝ) • (Q*A*Q)≤(2:ℝ) • Q := by
    simpa only [two_smul ℝ] using add_le_add hle hle
  exact hs.trans (add_le_add le_rfl htwo)
end Kadison.PositiveWOT
end
end
end
end OAI
-- SpectralExhaustion
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.PositiveWOT
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem threshold_exhaustion (M : VonNeumannAlgebra H) {B : H →L[ℂ] H}
    (hBM : B∈M) (hB : 0≤B) (hi : Function.Injective B) :
    Monotone (fun n : ℕ => threshold B (1/((n:ℝ)+1))) ∧
      ∀ x,Tendsto (fun n : ℕ => threshold B (1/((n:ℝ)+1)) x) atTop (𝓝 x) := by
  let P (n : ℕ) := threshold B (1/((n:ℝ)+1))
  have hP (n : ℕ) : IsStarProjection (P n) := threshold_projection B _
  have hPM (n : ℕ) : P n∈M := threshold_mem M hBM _
  have hmono : Monotone P := by
    intro n m hnm
    apply threshold_antitone (IsSelfAdjoint.of_nonneg hB)
    apply one_div_le_one_div_of_le (by positivity : (0:ℝ)<(n:ℝ)+1)
    exact_mod_cast Nat.add_le_add_right hnm 1
  obtain ⟨W,hWM,hW,hPW,ht,hleast⟩ := ProjectionChains.exists_strong_sup M P hP hPM hmono
  have hnorm (n : ℕ) : ‖B*(1-W)‖≤1/((n:ℝ)+1) := by
    have he : P n*W=P n := ((hP n).le_iff_mul_eq_left hW).mp (hPW n)
    have hid : B*(1-W)=(B*(1-P n))*(1-W) := by noncomm_ring [he]
    rw [hid]
    calc
      _≤‖B*(1-P n)‖*‖1-W‖ := norm_mul_le _ _
      _≤(1/((n:ℝ)+1))*1 := mul_le_mul
        (threshold_remainder_norm hB (by positivity)) (hW.one_sub.norm_le _)
        (norm_nonneg _) (by positivity)
      _=1/((n:ℝ)+1) := mul_one _
  have hz : B*(1-W)=0 := norm_eq_zero.mp (le_antisymm
    (ge_of_tendsto (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)) (Eventually.of_forall hnorm))
    (norm_nonneg _))
  have he : W=1 := by
    ext x
    have hh : B ((1-W) x)=B 0 := by
      rw [map_zero]
      exact congrArg (fun T : H →L[ℂ] H => T x) hz
    have hx := hi hh
    change x-W x=0 at hx
    exact (sub_eq_zero.mp hx).symm
  refine ⟨hmono,?_⟩
  intro x
  simpa only [he,one_apply_eq_self] using ht x
end Kadison.PositiveWOT
end
end
end
end OAI
-- ProjectionNormalPositive
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.PositiveWOT
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def ProjectionContinuousAtOne (M : VonNeumannAlgebra H) (f : M →ₚ[ℂ] ℂ) : Prop :=
  ∀ P : ℕ → M,(∀ n,IsStarProjection (P n : H →L[ℂ] H)) →
    Monotone (fun n => (P n : H →L[ℂ] H)) →
    (∀ x,Tendsto (fun n => (P n : H →L[ℂ] H) x) atTop (𝓝 x)) →
    Tendsto (fun n => f (P n)) atTop (𝓝 (f 1))
lemma functional_compression_bound (M : VonNeumannAlgebra H) (f : M →ₚ[ℂ] ℂ)
    (A E : M) (hA : 0≤A) (h1 : A≤1) (hE : IsStarProjection (E : H →L[ℂ] H)) :
    ‖f A‖≤2*‖f (E*A*E)‖+2*‖f (1-E)‖ := by
  have hl : A≤(E*A*E+E*A*E)+((1-E)+(1-E)) := by
    have hh := positive_compression_bound (show 0≤(A:H →L[ℂ] H) from hA)
      (show (A:H →L[ℂ] H)≤1 from h1) hE
    change (A:H →L[ℂ] H)≤(E:H →L[ℂ] H)*(A:H →L[ℂ] H)*(E:H →L[ℂ] H)+
      (E:H →L[ℂ] H)*(A:H →L[ℂ] H)*(E:H →L[ℂ] H)+
      ((1:H →L[ℂ] H)-(E:H →L[ℂ] H)+((1:H →L[ℂ] H)-(E:H →L[ℂ] H)))
    simpa only [two_smul ℝ] using hh
  have hn := CStarAlgebra.norm_le_norm_of_nonneg_of_le (f.map_nonneg hA) (f.monotone hl)
  change ‖f A‖≤‖f ((E*A*E+E*A*E)+((1-E)+(1-E)))‖ at hn
  simp only [map_add] at hn
  have ht := norm_add_le (f (E*A*E)+f (E*A*E)) (f (1-E)+f (1-E))
  have ht1 := norm_add_le (f (E*A*E)) (f (E*A*E))
  have ht2 := norm_add_le (f (1-E)) (f (1-E))
  linarith
theorem positive_subsequence_null [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) (f : M →ₚ[ℂ] ℂ) (hf : ProjectionContinuousAtOne M f)
    (A : ℕ → M) (hA : ∀ n,0≤A n) (h1 : ∀ n,A n≤1)
    (ht : ∀ x,Tendsto (fun n => (A n : H →L[ℂ] H) x) atTop (𝓝 0)) :
    ∃ u : ℕ → ℕ,StrictMono u ∧ Tendsto (fun n => f (A (u n))) atTop (𝓝 0) := by
  obtain ⟨u,hu,B,hBM,hB,hB1,hi,hdecay⟩ := exists_smoothing_subsequence M
    (fun n => (A n : H →L[ℂ] H)) (fun n => (A n).property) hA ht
  let P (n : ℕ) : M := ⟨threshold B (1/((n:ℝ)+1)),threshold_mem M hBM _⟩
  have hp (n : ℕ) : IsStarProjection (P n : H →L[ℂ] H) := threshold_projection B _
  obtain ⟨hmono,hstrong⟩ := threshold_exhaustion M hBM hB hi
  have hfp : Tendsto (fun n => f (P n)) atTop (𝓝 (f 1)) := hf P hp hmono hstrong
  have hfq : Tendsto (fun n => ‖f (1-P n)‖) atTop (𝓝 0) := by
    simp only [map_sub]
    simpa only [sub_self,norm_zero] using ((tendsto_const_nhds (x:=f 1)).sub hfp).norm
  have hbab : Tendsto (fun k => B*(A (u k) : H →L[ℂ] H)*B) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) hdecay tendsto_one_div_add_atTop_nhds_zero_nat)
  have hcompress (n : ℕ) : Tendsto (fun k => ‖f (P n*A (u k)*P n)‖) atTop (𝓝 0) := by
    have hh := threshold_compression_tendsto hB (by positivity : (0:ℝ)<1/((n:ℝ)+1))
      (fun k => (A (u k) : H →L[ℂ] H)) hbab
    have hs : Tendsto (fun k => P n*A (u k)*P n) atTop (𝓝 (0:M)) := tendsto_subtype_rng.mpr hh
    have hfc : Continuous f := map_continuous f
    simpa only [Function.comp_def,map_zero,norm_zero] using (hfc.tendsto 0 |>.comp hs).norm
  refine ⟨u,hu,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (hfq.eventually_lt_const (show (0:ℝ)<ε/8 by positivity)).exists
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((hcompress n).eventually_lt_const (show (0:ℝ)<ε/8 by positivity))
  refine ⟨K,?_⟩
  intro k hk
  have hb := functional_compression_bound M f (A (u k)) (P n) (hA _) (h1 _) (hp n)
  have hsmall := hK k hk
  simpa only [dist_zero_right,Real.norm_eq_abs,abs_norm] using (show ‖f (A (u k))‖<ε by linarith)
theorem positive_strong_null [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) (f : M →ₚ[ℂ] ℂ) (hf : ProjectionContinuousAtOne M f)
    (A : ℕ → M) (hA : ∀ n,0≤A n) (h1 : ∀ n,A n≤1)
    (ht : ∀ x,Tendsto (fun n => (A n : H →L[ℂ] H) x) atTop (𝓝 0)) :
    Tendsto (fun n => f (A n)) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro v hv
  obtain ⟨u,hu,hlim⟩ := positive_subsequence_null M f hf (fun n => A (v n))
    (fun n => hA (v n)) (fun n => h1 (v n)) (fun x => (ht x).comp hv)
  exact ⟨u,hlim⟩
end Kadison.PositiveWOT
end
end
end
end OAI
-- ProjectionNormalStrong
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.PositiveWOT
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma functional_cauchySchwarz (M : VonNeumannAlgebra H) (f : M →ₚ[ℂ] ℂ) (a : M) :
    ‖f a‖^2≤(f 1).re*(f (star a*a)).re := by
  have hi := norm_inner_le_norm (𝕜:=ℂ) (f.toPreGNS 1) (f.toPreGNS a)
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hi
  have he (b : M) : ‖f.toPreGNS b‖^2=(f (star b*b)).re := by
    rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
    rfl
  rw [mul_pow,he 1,he a] at hs
  simpa only [f.preGNS_inner_def,f.ofPreGNS_toPreGNS,star_one,one_mul] using hs
theorem contraction_strong_null [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) (f : M →ₚ[ℂ] ℂ) (hf : ProjectionContinuousAtOne M f)
    (T : ℕ → M) (hT : ∀ n,‖T n‖≤1)
    (ht : ∀ x,Tendsto (fun n => (T n : H →L[ℂ] H) x) atTop (𝓝 0)) :
    Tendsto (fun n => f (T n)) atTop (𝓝 0) := by
  have hpos (n : ℕ) : (0:M)≤ star (T n)*T n := star_mul_self_nonneg _
  have hnorm (n : ℕ) : ‖star (T n)*T n‖≤1 := by
    rw [CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg (T n),hT n]
  have hone (n : ℕ) : star (T n)*T n≤1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (hpos n)).mp (hnorm n)
  have hs (x : H) : Tendsto (fun n => ((star (T n)*T n : M) : H →L[ℂ] H) x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ ((ht x).norm.trans (by simp))
    intro n
    change ‖(star (T n) : H →L[ℂ] H) ((T n : H →L[ℂ] H) x)‖≤_
    calc
      _ ≤ ‖(star (T n) : H →L[ℂ] H)‖*‖(T n : H →L[ℂ] H) x‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1*‖(T n : H →L[ℂ] H) x‖ := mul_le_mul_of_nonneg_right
        (by simpa using hT n) (norm_nonneg _)
      _ = _ := one_mul _
  have hlim := positive_strong_null M f hf (fun n => star (T n)*T n) hpos hone hs
  have hre : Tendsto (fun n => (f 1).re*(f (star (T n)*T n)).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.zero_re,mul_zero] using
      (Complex.continuous_re.tendsto 0 |>.comp hlim).const_mul (f 1).re
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hre.eventually_lt_const (sq_pos_of_pos hε))
  refine ⟨N,?_⟩
  intro n hn
  have hc := functional_cauchySchwarz M f (T n)
  have hh := hN n hn
  have hl : ‖f (T n)‖<ε := by nlinarith [norm_nonneg (f (T n))]
  simpa only [dist_zero_right,Real.norm_eq_abs,abs_norm] using hl
end Kadison.PositiveWOT
end
end
end
end OAI
-- ProjectionNormalBridge
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped ComplexOrder Topology
namespace Kadison.PositiveWOT
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def strongFunctional (M : VonNeumannAlgebra H) (f : M →ₚ[ℂ] ℂ) : StrongDual ℂ M where
  toLinearMap := f.toLinearMap
  cont := map_continuous f
theorem mem_predual [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) (f : M →ₚ[ℂ] ℂ) (hf : ProjectionContinuousAtOne M f) :
    strongFunctional M f∈closure (NormalPredual.finiteTests M (TopologicalSpace.denseSeq H)) := by
  apply NormalPredual.mem_closure_of_strong_null M (TopologicalSpace.denseSeq H)
    (TopologicalSpace.denseRange_denseSeq H)
  intro T hT ht
  exact contraction_strong_null M f hf T hT ht
theorem boundedWOTContinuous [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) (f : M →ₚ[ℂ] ℂ) (hf : ProjectionContinuousAtOne M f) :
    NormalPredual.BoundedWOTContinuous M (strongFunctional M f) :=
  NormalPredual.normal_of_mem_closure M (TopologicalSpace.denseSeq H) (mem_predual M f hf)
end Kadison.PositiveWOT
end
end
end
end OAI
-- FiniteFactorTrace
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped ComplexOrder InnerProductSpace Topology
namespace Kadison.OrbitStateHull
open PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Nontrivial H] [TopologicalSpace.SeparableSpace H]
variable (M : VonNeumannAlgebra H) (hfac : FactorCorner.IsFactor M)
  (hd : DiffuseProjection.HasNoMinimalProjections M) (hfin : IsFiniteAlgebra M)
include hfac hd hfin
lemma hull_projectionContinuousAtOne (x : H) {f : WeakDual ℂ M} (hf : f∈hull M x) :
    PositiveWOT.ProjectionContinuousAtOne M (positive M x f hf) := by
  intro P hP hmono hlim
  exact hull_projection_tendsto M hfac hd hfin x hf 1 (IsStarProjection.one _) P hP hmono
    (fun n => (hP n).le_one) hlim
theorem hull_norm_separable (x : H) :
    TopologicalSpace.IsSeparable (WeakDual.toStrongDual '' hull M x) := by
  apply (NormalPredual.finiteTests_separable M (TopologicalSpace.denseSeq H)).closure.mono
  rintro _ ⟨f,hf,rfl⟩
  exact PositiveWOT.mem_predual M (positive M x f hf)
    (hull_projectionContinuousAtOne M hfac hd hfin x hf)
theorem hull_normal (x : H) {f : WeakDual ℂ M} (hf : f∈hull M x) :
    NormalGNS.BoundedWOTContinuous M (positive M x f hf) :=
  PositiveWOT.boundedWOTContinuous M (positive M x f hf)
    (hull_projectionContinuousAtOne M hfac hd hfin x hf)
theorem exists_faithful_normal_trace :
    ∃ τ : M →ₚ[ℂ] ℂ,(∀ a b : M,τ (a*b)=τ (b*a)) ∧
      NormalGNS.BoundedWOTContinuous M τ ∧ (∀ a : M,τ (star a*a)=0 → a=0) ∧ τ 1=1 := by
  obtain ⟨x,hx⟩ := exists_norm_eq H (show (0:ℝ)≤1 from zero_le_one)
  obtain ⟨f,hf,htr⟩ := exists_tracial_hull_of_norm_separable M x (hull_norm_separable M hfac hd hfin x)
  let τ := positive M x f hf
  have ht : ∀ a b : M,τ (a*b)=τ (b*a) := htr
  have hone : τ 1=1 := by
    change f 1=1
    rw [hull_one M x hf,hx]
    norm_num
  exact ⟨τ,ht,hull_normal M hfac hd hfin x hf,
    TraceDimension.faithful M τ ht hfac hd hfin hone,hone⟩
end Kadison.OrbitStateHull
end
end
end
end OAI
-- NonfiniteFactor
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison.PartialIsometryOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
theorem nonfinite_two_isometries (M : VonNeumannAlgebra H)
    (hfac : FactorCorner.IsFactor M) (hfin : ¬IsFiniteAlgebra M) :
    ∃ s t : M,star s*s=1 ∧ star t*t=1 ∧ star s*t=0 := by
  classical
  obtain ⟨r,hrM,hr,hrn,⟨R⟩⟩ := nonfinite_replicas M hfin
  obtain ⟨D⟩ := exists_partialDecomposition M hfac hrM hr hrn
  let := D.countable
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (D.I × Bool)
  let f : D.I → ℕ := fun i => e (i,false)
  let g : D.I → ℕ := fun i => e (i,true)
  have hf : Function.Injective f := fun i j h => (Prod.mk.inj (he h)).1
  have hg : Function.Injective g := fun i j h => (Prod.mk.inj (he h)).1
  have hfg : ∀ i j,f i≠g j := by
    intro i j hij
    have := (Prod.mk.inj (he hij)).2
    contradiction
  obtain ⟨s,hs,hsv⟩ := D.exists_packing R hr f hf
  obtain ⟨t,ht,htv⟩ := D.exists_packing R hr g hg
  refine ⟨⟨s,hs⟩,⟨t,ht⟩,?_,?_,?_⟩
  · apply Subtype.ext
    exact D.packing_isometry R hr f hf hsv
  · apply Subtype.ext
    exact D.packing_isometry R hr g hg htv
  · apply Subtype.ext
    exact D.packings_orthogonal R f g hfg hsv htv
end Kadison.PartialIsometryOrder
namespace Kadison
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
theorem uniform_commutator_nonfinite_factor (P : VonNeumannAlgebra H)
    (hfac : FactorCorner.IsFactor P) (hfin : ¬PartialIsometryOrder.IsFiniteAlgebra P)
    (Y : H →L[ℂ] H) (h : ℕ)
    (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H)) (hX : ∀ i j,X i j∈P) :
    ‖diagonalAmplification h Y*matrixOperator h X-
      matrixOperator h X*diagonalAmplification h Y‖ ≤
      9*commutatorSeminorm P Y*‖matrixOperator h X‖ := by
  obtain ⟨s,t,hs,ht,hst⟩ := PartialIsometryOrder.nonfinite_two_isometries P hfac hfin
  exact uniform_commutator_of_two_isometries P s t hs ht hst Y h X hX
end Kadison
end
end
end
end OAI
-- SeparableFactorMain
namespace OAI
noncomputable section
section
noncomputable section
open scoped ComplexOrder InnerProductSpace
namespace Kadison
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
theorem uniform_commutator_separable_factor [htx : Fact TracedEstimate] (P : VonNeumannAlgebra H)
    (hfac : FactorCorner.IsFactor P) (Y : H →L[ℂ] H) (h : ℕ) (hh : 1≤h)
    (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H)) (hX : ∀ i j,X i j∈P) :
    ‖diagonalAmplification h Y*matrixOperator h X-
      matrixOperator h X*diagonalAmplification h Y‖ ≤
      3122*commutatorSeminorm P Y*‖matrixOperator h X‖ := by
  classical
  rcases subsingleton_or_nontrivial H with hH|hH
  · let := hH
    have hz : diagonalAmplification h Y*matrixOperator h X-
      matrixOperator h X*diagonalAmplification h Y=0 := by
      ext x i
      exact Subsingleton.elim _ _
    rw [hz,norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (commutatorSeminorm_nonneg P Y)) (norm_nonneg _)
  · let := hH
    have hc : 9*commutatorSeminorm P Y*‖matrixOperator h X‖≤
        3122*commutatorSeminorm P Y*‖matrixOperator h X‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (9:ℝ)≤3122)
        (commutatorSeminorm_nonneg P Y)) (norm_nonneg _)
    by_cases hd : DiffuseProjection.HasNoMinimalProjections P
    · by_cases hf : PartialIsometryOrder.IsFiniteAlgebra P
      · obtain ⟨τ,htr,hnormal,hfaith,hone⟩ :=
          OrbitStateHull.exists_faithful_normal_trace P hfac hd hf
        exact htx.out P τ htr hnormal hfaith hone
          hfac hd h hh Y X hX
      · exact (uniform_commutator_nonfinite_factor P hfac hf Y h X hX).trans hc
    · exact (uniform_commutator_atomic_factor P hfac hd Y h X hX).trans hc
end Kadison
end
end
end
end OAI
-- FactorFieldBound
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω : Type*} {H : Type} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H]
theorem matrix_commutator_bound_of_factor_fields [htx : Fact TracedEstimate]
    (Q : Ω → VonNeumannAlgebra H) (hfac : ∀ᵐ a ∂μ,FactorCorner.IsFactor (Q a))
    (T : Ω → H →L[ℂ] H)
    (hT : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b d : ℝ} (hb0 : 0≤b) (hd : 0≤d) (hb : ∀ᵐ a ∂μ,‖T a‖≤b)
    (hg : ∀ᵐ a ∂μ,commutatorSeminorm (Q a) (T a)≤d)
    (h : ℕ) (hh : 1≤h) (X : Fin h → Fin h → Ω → H →L[ℂ] H)
    (hX : ∀ i j ξ,AEStronglyMeasurable (fun a => X i j a ξ) μ)
    {c : Fin h → Fin h → ℝ} (hc0 : ∀ i j,0≤c i j)
    (hc : ∀ i j,∀ᵐ a ∂μ,‖X i j a‖≤c i j)
    (hmem : ∀ᵐ a ∂μ,∀ i j,X i j a∈Q a) :
    ‖diagonalAmplification h (operator μ T hT hb)*
        matrixOperator h (fun i j => operator μ (X i j) (hX i j) (hc i j))-
      matrixOperator h (fun i j => operator μ (X i j) (hX i j) (hc i j))*
        diagonalAmplification h (operator μ T hT hb)‖≤
      3122*d*‖matrixOperator h (fun i j => operator μ (X i j) (hX i j) (hc i j))‖ := by
  let D := fun a => diagonalAmplification h (T a)
  let M := fun a => matrixOperator h (fun i j => X i j a)
  let G := matrixOperator h (fun i j => operator μ (X i j) (hX i j) (hc i j))
  have hD := diagonal_field_measurable μ h T hT
  have hM := matrix_field_measurable μ h X hX
  have hDb := diagonal_field_bound μ h T hb
  have hMb := matrix_field_bound μ h X hc
  have hcnonneg : 0≤∑ i,∑ j,c i j :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hc0 i j))
  have hmatrix : ∀ᵐ a ∂μ,‖M a‖≤‖G‖ := by
    apply (operator_norm_le_iff_ae μ M hM hMb (norm_nonneg G)).mp
    rw [←matrix_conjugate μ h X hX hc,UnitaryTransport.conj_norm]
  have hfiber : ∀ᵐ a ∂μ,‖D a*M a-M a*D a‖≤3122*d*‖G‖ := by
    filter_upwards [hfac,hmem,hg,hmatrix] with a hfa hma hga hna
    have hf := uniform_commutator_separable_factor (Q a) hfa (T a) h hh
      (fun i j => X i j a) hma
    exact hf.trans (mul_le_mul (mul_le_mul_of_nonneg_left hga (by norm_num)) hna
      (norm_nonneg _) (mul_nonneg (by norm_num) hd))
  have hn := operator_norm_le μ (fun a => D a*M a-M a*D a)
    (commutator_measurable μ D M hD hM)
    (commutator_field_bound μ D M hb0 hcnonneg hDb hMb)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤3122) hd) (norm_nonneg G)) hfiber
  rw [←operator_commutator μ D M hD hM hb0 hcnonneg hDb hMb] at hn
  change ‖operator μ D hD hDb*operator μ M hM hMb-
    operator μ M hM hMb*operator μ D hD hDb‖≤_ at hn
  rw [←diagonal_conjugate μ h T hT hb,←matrix_conjugate μ h X hX hc,
    ←map_mul,←map_mul,←map_sub,UnitaryTransport.conj_norm] at hn
  exact hn
theorem matrix_commutator_bound_of_countable_factor_fields [htx : Fact TracedEstimate]
    (P : VonNeumannAlgebra (Lp H 2 μ)) (Q : Ω → VonNeumannAlgebra H)
    (hfac : ∀ᵐ a ∂μ,FactorCorner.IsFactor (Q a))
    (T : Ω → H →L[ℂ] H)
    (hT : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b : ℝ} (hb0 : 0≤b) (hb : ∀ᵐ a ∂μ,‖T a‖≤b)
    (test : ℕ → Ω → H →L[ℂ] H)
    (ht : ∀ n ξ,AEStronglyMeasurable (fun a => test n a ξ) μ)
    (htb : ∀ n,∀ᵐ a ∂μ,‖test n a‖≤1)
    (htmem : ∀ n,operator μ (test n) (ht n) (htb n)∈P)
    (htdense : ∀ᵐ a ∂μ,∀ A : H →L[ℂ] H,A∈Q a → ‖A‖≤1 →
      ∃ k : ℕ → ℕ,∀ ξ,Tendsto (fun n => test (k n) a ξ) atTop (𝓝 (A ξ)))
    (h : ℕ) (hh : 1≤h) (X : Fin h → Fin h → Ω → H →L[ℂ] H)
    (hX : ∀ i j ξ,AEStronglyMeasurable (fun a => X i j a ξ) μ)
    {c : Fin h → Fin h → ℝ} (hc0 : ∀ i j,0≤c i j)
    (hc : ∀ i j,∀ᵐ a ∂μ,‖X i j a‖≤c i j)
    (hmem : ∀ᵐ a ∂μ,∀ i j,X i j a∈Q a) :
    ‖diagonalAmplification h (operator μ T hT hb)*
        matrixOperator h (fun i j => operator μ (X i j) (hX i j) (hc i j))-
      matrixOperator h (fun i j => operator μ (X i j) (hX i j) (hc i j))*
        diagonalAmplification h (operator μ T hT hb)‖≤
      3122*commutatorSeminorm P (operator μ T hT hb)*
        ‖matrixOperator h (fun i j => operator μ (X i j) (hX i j) (hc i j))‖ :=
  matrix_commutator_bound_of_factor_fields μ Q hfac T hT hb0
    (commutatorSeminorm_nonneg P _) hb
    (seminorm_ae_le μ P Q T hT hb0 hb test ht htb htmem htdense)
    h hh X hX hc0 hc hmem
end Kadison.Decomposable
end
end
end
end OAI
-- FactorFieldLocalization
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω : Type*} {H : Type} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H]
theorem localized_matrix_commutator_bound [htx : Fact TracedEstimate]
    (P : VonNeumannAlgebra (Lp H 2 μ)) (Q : Ω → VonNeumannAlgebra H)
    (hfac : ∀ᵐ a ∂μ,FactorCorner.IsFactor (Q a))
    (hdiag : ∀ (s : Set Ω) (hs : MeasurableSet s),
      indicatorOperator (H:=H) μ s hs∈P ∧
      indicatorOperator (H:=H) μ s hs∈Set.centralizer (P : Set (Lp H 2 μ →L[ℂ] Lp H 2 μ)))
    (test : ℕ → Ω → H →L[ℂ] H)
    (ht : ∀ n ξ,AEStronglyMeasurable (fun a => test n a ξ) μ)
    (htb : ∀ n,∀ᵐ a ∂μ,‖test n a‖≤1)
    (htmem : ∀ n,operator μ (test n) (ht n) (htb n)∈P)
    (htdense : ∀ᵐ a ∂μ,∀ A : H →L[ℂ] H,A∈Q a → ‖A‖≤1 →
      ∃ k : ℕ → ℕ,∀ ξ,Tendsto (fun n => test (k n) a ξ) atTop (𝓝 (A ξ)))
    (Y : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (h : ℕ) (hh : 1≤h) (X : Fin h → Fin h → Ω → H →L[ℂ] H)
    (hX : ∀ i j ξ,AEStronglyMeasurable (fun a => X i j a ξ) μ)
    {c : Fin h → Fin h → ℝ} (hc0 : ∀ i j,0≤c i j)
    (hc : ∀ i j,∀ᵐ a ∂μ,‖X i j a‖≤c i j)
    (hmem : ∀ᵐ a ∂μ,∀ i j,X i j a∈Q a) :
    ‖diagonalAmplification h Y*
        matrixOperator h (fun i j => operator μ (X i j) (hX i j) (hc i j))-
      matrixOperator h (fun i j => operator μ (X i j) (hX i j) (hc i j))*
        diagonalAmplification h Y‖≤
      9368*commutatorSeminorm P Y*
        ‖matrixOperator h (fun i j => operator μ (X i j) (hX i j) (hc i j))‖ := by
  obtain ⟨Z,hz,hd,_⟩ := CentralAverage.exists_center_average P Y
  have hcomm (s : Set Ω) (hs : MeasurableSet s) : Commute Z (indicatorOperator μ s hs) :=
    hz _ (hdiag s hs).1 (hdiag s hs).2
  obtain ⟨T,hT,hb,he⟩ := exists_field_of_commutes_indicator μ Z hcomm
  have hbnd := matrix_commutator_bound_of_countable_factor_fields μ P Q hfac T hT
    (norm_nonneg Z) hb test ht htb htmem htdense h hh X hX hc0 hc hmem
  rw [←he] at hbnd
  convert matrix_commutator_perturb P Y Z hd 3122 (by norm_num) h
    (fun i j => operator μ (X i j) (hX i j) (hc i j)) hbnd using 1
  norm_num
end Kadison.Decomposable
end
end
end
end OAI
-- DenseFieldClosure
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace Kadison
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem mem_vonNeumann_of_dense_finite_tests (Q : VonNeumannAlgebra H)
    (v : ℕ → H) (hv : DenseRange v) (T : H →L[ℂ] H) (b : ℝ) (hb : 0≤b)
    (ha : ∀ m : ℕ,∃ A : H →L[ℂ] H,A∈Q ∧ ‖A‖≤b ∧
      ∀ j : Fin m,‖A (v j)-T (v j)‖≤1/((m:ℝ)+1)) : T∈Q := by
  choose A hAQ hAb hA using ha
  let ω : Ultrafilter ℕ := Ultrafilter.of atTop
  have hω : (ω : Filter ℕ)≤atTop := Ultrafilter.of_le _
  obtain ⟨W,hW,hlim⟩ := WeakOperatorLimit.exists_ultralimit ω A b hb hAb
  have hWQ : W∈Q := WeakOperatorLimit.mem_vonNeumann hlim Q (Eventually.of_forall hAQ)
  have htest (j : ℕ) : W (v j)=T (v j) := by
    have hn : Tendsto (fun m => ‖A m (v j)-T (v j)‖) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [eventually_ge_atTop (j+1)] with m hm
      exact hA m ⟨j,by omega⟩
    have hl : Tendsto (fun m => A m (v j)) atTop (𝓝 (T (v j))) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hn
    apply ext_inner_right ℂ
    intro y
    exact tendsto_nhds_unique (hlim (v j) y)
      (((continuous_id.inner continuous_const).tendsto (T (v j))).comp (hl.mono_left hω))
  have he : W=T := ContinuousLinearMap.ext (fun x => hv.induction_on x
    (isClosed_eq W.continuous T.continuous) htest)
  rwa [he] at hWQ
end Kadison
end
end
end
end OAI
-- FiniteVectorLpConvergence
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in
theorem exists_finite_test_subsequence (f : ℕ → ι → Lp H 2 μ) (g : ι → Lp H 2 μ)
    (h : ∀ i,Tendsto (fun n => f n i) atTop (𝓝 (g i))) :
    ∃ k : ℕ → ℕ,StrictMono k ∧
      ∀ᵐ a ∂μ,∀ i,Tendsto (fun n => f (k n) i a) atTop (𝓝 (g i a)) := by
  let F : ℕ → PiLp 2 (fun _ : ι => Lp H 2 μ) := fun n => WithLp.toLp 2 (f n)
  let G : PiLp 2 (fun _ : ι => Lp H 2 μ) := WithLp.toLp 2 g
  have hFG : Tendsto F atTop (𝓝 G) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => Lp H 2 μ)).symm.continuous.tendsto g |>.comp
      (tendsto_pi_nhds.mpr h)
  have hL : Tendsto (fun n => assemble μ (F n)) atTop (𝓝 (assemble μ G)) :=
    (assembleIsometry μ).continuous.tendsto G |>.comp hFG
  obtain ⟨k,hk,hka⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  refine ⟨k,hk,?_⟩
  filter_upwards [hka,assemble_ae μ G,ae_all_iff.mpr (fun n => assemble_ae μ (F n))]
    with a hka hG hF
  intro i
  have he (n : ℕ) : assemble μ (F (k n)) a=WithLp.toLp 2 (fun i => f (k n) i a) := hF (k n)
  simp only [he] at hka
  rw [hG] at hka
  exact (PiLp.proj 2 (fun _ : ι => H) i : PiLp 2 (fun _ : ι => H) →L[ℂ] H).continuous.tendsto _ |>.comp hka
end Kadison.Decomposable
end
end
end
end OAI
-- DecomposableLimit
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H]
theorem mem_ae_of_bounded_strong_limit (Q : Ω → VonNeumannAlgebra H)
    (T : Ω → H →L[ℂ] H) (hT : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
    {c : ℝ} (hc : ∀ᵐ a ∂μ,‖T a‖≤c)
    (S : ℕ → Ω → H →L[ℂ] H)
    (hS : ∀ n ξ,AEStronglyMeasurable (fun a => S n a ξ) μ)
    {b : ℝ} (hb : 0≤b) (hSb : ∀ n,∀ᵐ a ∂μ,‖S n a‖≤b)
    (hmem : ∀ n,∀ᵐ a ∂μ,S n a∈Q a)
    (hlim : ∀ f,Tendsto (fun n => operator μ (S n) (hS n) (hSb n) f) atTop
      (𝓝 (operator μ T hT hc f))) : ∀ᵐ a ∂μ,T a∈Q a := by
  let v : ℕ → H := TopologicalSpace.denseSeq H
  let V : ℕ → Lp H 2 μ := fun j => Lp.constL 2 μ ℂ (v j)
  have hconst (j : ℕ) : V j =ᵐ[μ] fun _ => v j := Lp.coeFn_const 2 μ (v j)
  have hfinite (m : ℕ) : ∀ᵐ a ∂μ,∃ k : ℕ → ℕ,∀ j : Fin m,
      Tendsto (fun n => S (k n) a (v j)) atTop (𝓝 (T a (v j))) := by
    obtain ⟨k,hk,hka⟩ := exists_finite_test_subsequence μ
      (fun n (j : Fin m) => operator μ (S n) (hS n) (hSb n) (V j))
      (fun (j : Fin m) => operator μ T hT hc (V j)) (fun j => hlim (V j))
    filter_upwards [hka,ae_all_iff.mpr hconst,
      ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun j : ℕ =>
        operator_ae μ (S n) (hS n) (hSb n) (V j))),
      ae_all_iff.mpr (fun j : ℕ => operator_ae μ T hT hc (V j))]
      with a hka hv hs ht
    refine ⟨k,fun j => ?_⟩
    have he (n : ℕ) : operator μ (S (k n)) (hS (k n)) (hSb (k n)) (V j) a=
        S (k n) a (v j) := by rw [hs,hv]
    have he' : operator μ T hT hc (V j) a=T a (v j) := by rw [ht,hv]
    simpa only [he,he'] using hka j
  filter_upwards [ae_all_iff.mpr hfinite,ae_all_iff.mpr hSb,ae_all_iff.mpr hmem]
    with a hf hba hma
  apply mem_vonNeumann_of_dense_finite_tests (Q a) v
    (TopologicalSpace.denseRange_denseSeq H) (T a) b hb
  intro m
  obtain ⟨k,hk⟩ := hf m
  have hevent : ∀ᶠ n in atTop,∀ j : Fin m,
      ‖S (k n) a (v j)-T a (v j)‖<1/((m:ℝ)+1) := by
    apply eventually_all.mpr
    intro j
    exact (tendsto_iff_norm_sub_tendsto_zero.mp (hk j)).eventually
      (gt_mem_nhds (by positivity : (0:ℝ)<1/((m:ℝ)+1)))
  obtain ⟨n,hn⟩ := hevent.exists
  exact ⟨S (k n) a,hma (k n),hba (k n),fun j => (hn j).le⟩
end Kadison.Decomposable
end
end
end
end OAI
-- ScalarField
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in
lemma smul_measurable (z : ℂ) (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ) :
    ∀ ξ,AEStronglyMeasurable (fun a => (z • T a) ξ) μ := fun ξ => (hm ξ).const_smul z
lemma smul_field_bound (z : ℂ) (T : Ω → H →L[ℂ] H)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) : ∀ᵐ a ∂μ,‖z • T a‖≤‖z‖*b := by
  filter_upwards [hb] with a ha
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ha (norm_nonneg z)
lemma operator_smul (z : ℂ) (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) :
    operator μ (fun a => z • T a) (smul_measurable μ z T hm)
      (smul_field_bound μ z T hb)=z • operator μ T hm hb := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [operator_ae μ (fun a => z • T a) (smul_measurable μ z T hm)
    (smul_field_bound μ z T hb) f,operator_ae μ T hm hb f,
    Lp.coeFn_smul z (operator μ T hm hb f)] with a h1 h2 h3
  change operator μ (fun a => z • T a) (smul_measurable μ z T hm)
    (smul_field_bound μ z T hb) f a=(z • operator μ T hm hb f) a
  rw [h1,h3]
  change z • T a (f a)=z • operator μ T hm hb f a
  rw [h2]
end Kadison.Decomposable
end
end
end
end OAI
-- FieldMembership
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H]
theorem exists_member_field (P : VonNeumannAlgebra (Lp H 2 μ))
    (Q : Ω → VonNeumannAlgebra H)
    (hdiag : ∀ (s : Set Ω) (hs : MeasurableSet s),
      indicatorOperator (H:=H) μ s hs∈Set.centralizer
        (P : Set (Lp H 2 μ →L[ℂ] Lp H 2 μ)))
    (test : ℕ → Ω → H →L[ℂ] H)
    (ht : ∀ n ξ,AEStronglyMeasurable (fun a => test n a ξ) μ)
    (htb : ∀ n,∀ᵐ a ∂μ,‖test n a‖≤1)
    (htmem : ∀ n,∀ᵐ a ∂μ,test n a∈Q a)
    (htdense : ∀ A : Lp H 2 μ →L[ℂ] Lp H 2 μ,A∈P → ‖A‖≤1 →
      ∃ k : ℕ → ℕ,∀ f,Tendsto
        (fun n => operator μ (test (k n)) (ht (k n)) (htb (k n)) f) atTop (𝓝 (A f)))
    (A : Lp H 2 μ →L[ℂ] Lp H 2 μ) (hA : A∈P) :
    ∃ (T : Ω → H →L[ℂ] H) (hm : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
      (hb : ∀ᵐ a ∂μ,‖T a‖≤‖A‖),A=operator μ T hm hb ∧ ∀ᵐ a ∂μ,T a∈Q a := by
  obtain ⟨T,hm,hb,he⟩ := exists_field_of_commutes_indicator μ A
    (fun s hs => (hdiag s hs) A hA)
  refine ⟨T,hm,hb,he,?_⟩
  let d : ℂ := ((‖A‖+1:ℝ):ℂ)
  have hdR : 0<‖A‖+1 := by positivity
  have hd : d≠0 := by
    dsimp only [d]
    exact_mod_cast (ne_of_gt hdR)
  have hdn : ‖d⁻¹ • A‖≤1 := by
    rw [norm_smul,norm_inv]
    have hnd : ‖d‖=‖A‖+1 := by
      dsimp only [d]
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hdR]
    rw [hnd]
    have hi : (‖A‖+1)⁻¹*‖A‖=‖A‖/(‖A‖+1) := by ring
    rw [hi]
    exact (div_le_one hdR).mpr (by linarith)
  obtain ⟨k,hk⟩ := htdense (d⁻¹ • A) (P.smul_mem hA d⁻¹) hdn
  have hlim : ∀ f,Tendsto
      (fun n => operator μ (test (k n)) (ht (k n)) (htb (k n)) f) atTop
      (𝓝 (operator μ (fun a => d⁻¹ • T a) (smul_measurable μ d⁻¹ T hm)
        (smul_field_bound μ d⁻¹ T hb) f)) := by
    intro f
    rw [operator_smul μ d⁻¹ T hm hb,←he]
    exact hk f
  have hmem := mem_ae_of_bounded_strong_limit μ Q
    (fun a => d⁻¹ • T a) (smul_measurable μ d⁻¹ T hm)
    (smul_field_bound μ d⁻¹ T hb) (fun n => test (k n)) (fun n => ht (k n))
    (by norm_num : (0:ℝ)≤1) (fun n => htb (k n)) (fun n => htmem (k n)) hlim
  filter_upwards [hmem] with a ha
  have h := (Q a).smul_mem (r:=d) ha
  change T a∈(Q a).toStarSubalgebra
  simpa only [smul_smul,mul_inv_cancel₀ hd,one_smul] using h
end Kadison.Decomposable
end
end
end
end OAI
-- FactorModelMain
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H]
theorem uniform_commutator_in_factor_model [htx : Fact TracedEstimate]
    (P : VonNeumannAlgebra (Lp H 2 μ)) (Q : Ω → VonNeumannAlgebra H)
    (hfac : ∀ᵐ a ∂μ,FactorCorner.IsFactor (Q a))
    (hdiag : ∀ (s : Set Ω) (hs : MeasurableSet s),
      indicatorOperator (H:=H) μ s hs∈P ∧
      indicatorOperator (H:=H) μ s hs∈Set.centralizer (P : Set (Lp H 2 μ →L[ℂ] Lp H 2 μ)))
    (test : ℕ → Ω → H →L[ℂ] H)
    (ht : ∀ n ξ,AEStronglyMeasurable (fun a => test n a ξ) μ)
    (htb : ∀ n,∀ᵐ a ∂μ,‖test n a‖≤1)
    (htP : ∀ n,operator μ (test n) (ht n) (htb n)∈P)
    (htQ : ∀ n,∀ᵐ a ∂μ,test n a∈Q a)
    (hfiberdense : ∀ᵐ a ∂μ,∀ A : H →L[ℂ] H,A∈Q a → ‖A‖≤1 →
      ∃ k : ℕ → ℕ,∀ ξ,Tendsto (fun n => test (k n) a ξ) atTop (𝓝 (A ξ)))
    (hglobaldense : ∀ A : Lp H 2 μ →L[ℂ] Lp H 2 μ,A∈P → ‖A‖≤1 →
      ∃ k : ℕ → ℕ,∀ f,Tendsto
        (fun n => operator μ (test (k n)) (ht (k n)) (htb (k n)) f) atTop (𝓝 (A f)))
    (Y : Lp H 2 μ →L[ℂ] Lp H 2 μ) (h : ℕ) (hh : 1≤h)
    (X : Matrix (Fin h) (Fin h) (Lp H 2 μ →L[ℂ] Lp H 2 μ)) (hX : ∀ i j,X i j∈P) :
    ‖diagonalAmplification h Y*matrixOperator h X-
      matrixOperator h X*diagonalAmplification h Y‖≤
      9368*commutatorSeminorm P Y*‖matrixOperator h X‖ := by
  choose T hm hb he hq using (fun i j => exists_member_field μ P Q
    (fun s hs => (hdiag s hs).2) test ht htb htQ hglobaldense (X i j) (hX i j))
  have hmem : ∀ᵐ a ∂μ,∀ i j,T i j a∈Q a :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => hq i j))
  have hg := localized_matrix_commutator_bound μ P Q hfac hdiag test ht htb htP
    hfiberdense Y h hh T hm (fun i j => norm_nonneg (X i j)) hb hmem
  simpa only [←he] using hg
end Kadison.Decomposable
end
end
end
end OAI
-- DenseCommutes
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace Kadison
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma commutes_of_dense_contraction_tests (P : VonNeumannAlgebra H)
    (test : ℕ → H →L[ℂ] H)
    (hdense : ∀ A : H →L[ℂ] H,A∈P → ‖A‖≤1 →
      ∃ k : ℕ → ℕ,∀ ξ,Tendsto (fun n => test (k n) ξ) atTop (𝓝 (A ξ)))
    (B : H →L[ℂ] H) (htest : ∀ n,Commute (test n) B)
    (A : H →L[ℂ] H) (hA : A∈P) : Commute A B := by
  let d : ℂ := ((‖A‖+1:ℝ):ℂ)
  have hdR : 0<‖A‖+1 := by positivity
  have hd : d≠0 := by
    dsimp only [d]
    exact_mod_cast (ne_of_gt hdR)
  have hdn : ‖d⁻¹ • A‖≤1 := by
    rw [norm_smul,norm_inv]
    have hnd : ‖d‖=‖A‖+1 := by
      dsimp only [d]
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hdR]
    rw [hnd]
    have hi : (‖A‖+1)⁻¹*‖A‖=‖A‖/(‖A‖+1) := by ring
    rw [hi]
    exact (div_le_one hdR).mpr (by linarith)
  obtain ⟨k,hk⟩ := hdense (d⁻¹ • A) (P.smul_mem hA d⁻¹) hdn
  have hlim (x y : H) : Tendsto (fun n => inner ℂ (test (k n) x) y) atTop
      (𝓝 (inner ℂ ((d⁻¹ • A) x) y)) := (hk x).inner tendsto_const_nhds
  have hc := WeakOperatorLimit.intertwine hlim B B
    (Eventually.of_forall (fun n => (htest (k n)).eq))
  have h := congrArg (fun C : H →L[ℂ] H => d • C) hc
  change A*B=B*A
  simpa only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ hd,one_smul] using h
end Kadison
end
end
end
end OAI
-- FiberCommutes
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H]
lemma commute_ae_of_commuting_fields (T S : Ω → H →L[ℂ] H)
    (hT : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
    (hS : ∀ ξ,AEStronglyMeasurable (fun a => S a ξ) μ)
    {b c : ℝ} (hb0 : 0≤b) (hc0 : 0≤c)
    (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (hc : ∀ᵐ a ∂μ,‖S a‖≤c)
    (hcomm : Commute (operator μ T hT hb) (operator μ S hS hc)) :
    ∀ᵐ a ∂μ,Commute (T a) (S a) := by
  have hnorm := commutator_ae_bound μ T S hT hS hb0 hc0 (by norm_num : (0:ℝ)≤0) hb hc
    (by rw [hcomm.eq,sub_self,norm_zero])
  filter_upwards [hnorm] with a ha
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ha (norm_nonneg _)))
theorem commutant_ae_of_dense_commuting_fields
    (Q R : Ω → VonNeumannAlgebra H)
    (T S : ℕ → Ω → H →L[ℂ] H)
    (hT : ∀ n ξ,AEStronglyMeasurable (fun a => T n a ξ) μ)
    (hS : ∀ n ξ,AEStronglyMeasurable (fun a => S n a ξ) μ)
    (hTb : ∀ n,∀ᵐ a ∂μ,‖T n a‖≤1) (hSb : ∀ n,∀ᵐ a ∂μ,‖S n a‖≤1)
    (hcomm : ∀ i j,Commute (operator μ (T i) (hT i) (hTb i))
      (operator μ (S j) (hS j) (hSb j)))
    (hTd : ∀ᵐ a ∂μ,∀ A : H →L[ℂ] H,A∈Q a → ‖A‖≤1 →
      ∃ k : ℕ → ℕ,∀ ξ,Tendsto (fun n => T (k n) a ξ) atTop (𝓝 (A ξ)))
    (hSd : ∀ᵐ a ∂μ,∀ B : H →L[ℂ] H,B∈R a → ‖B‖≤1 →
      ∃ k : ℕ → ℕ,∀ ξ,Tendsto (fun n => S (k n) a ξ) atTop (𝓝 (B ξ))) :
    ∀ᵐ a ∂μ,R a≤(Q a).commutant := by
  have ht (i j : ℕ) := commute_ae_of_commuting_fields μ (T i) (S j) (hT i) (hS j)
    (by norm_num) (by norm_num) (hTb i) (hSb j) (hcomm i j)
  filter_upwards [hTd,hSd,ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ht i j))]
    with a hTd hSd hc
  intro B hB
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro A hA
  have hcQ (j : ℕ) : Commute A (S j a) := commutes_of_dense_contraction_tests (Q a)
    (fun i => T i a) hTd (S j a) (fun i => hc i j) A hA
  exact (commutes_of_dense_contraction_tests (R a) (fun j => S j a) hSd A
    (fun j => (hcQ j).symm) B hB).eq.symm
end Kadison.Decomposable
end
end
end
end OAI
-- DecomposableDenseLimit
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H]
theorem mem_ae_of_bounded_dense_const_limit (Q : Ω → VonNeumannAlgebra H)
    (T : Ω → H →L[ℂ] H) (hT : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
    {c : ℝ} (hc : ∀ᵐ a ∂μ,‖T a‖≤c)
    (S : ℕ → Ω → H →L[ℂ] H)
    (hS : ∀ n ξ,AEStronglyMeasurable (fun a => S n a ξ) μ)
    {b : ℝ} (hb : 0≤b) (hSb : ∀ n,∀ᵐ a ∂μ,‖S n a‖≤b)
    (hmem : ∀ n,∀ᵐ a ∂μ,S n a∈Q a)
    (hlim : ∀ j : ℕ,Tendsto (fun n => operator μ (S n) (hS n) (hSb n)
      (Lp.const 2 μ (TopologicalSpace.denseSeq H j))) atTop
      (𝓝 (operator μ T hT hc (Lp.const 2 μ (TopologicalSpace.denseSeq H j))))) : ∀ᵐ a ∂μ,T a∈Q a := by
  let v : ℕ → H := TopologicalSpace.denseSeq H
  let V : ℕ → Lp H 2 μ := fun j => Lp.constL 2 μ ℂ (v j)
  have hconst (j : ℕ) : V j =ᵐ[μ] fun _ => v j := Lp.coeFn_const 2 μ (v j)
  have hfinite (m : ℕ) : ∀ᵐ a ∂μ,∃ k : ℕ → ℕ,∀ j : Fin m,
      Tendsto (fun n => S (k n) a (v j)) atTop (𝓝 (T a (v j))) := by
    obtain ⟨k,hk,hka⟩ := exists_finite_test_subsequence μ
      (fun n (j : Fin m) => operator μ (S n) (hS n) (hSb n) (V j))
      (fun (j : Fin m) => operator μ T hT hc (V j)) (fun j => hlim j)
    filter_upwards [hka,ae_all_iff.mpr hconst,
      ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun j : ℕ =>
        operator_ae μ (S n) (hS n) (hSb n) (V j))),
      ae_all_iff.mpr (fun j : ℕ => operator_ae μ T hT hc (V j))]
      with a hka hv hs ht
    refine ⟨k,fun j => ?_⟩
    have he (n : ℕ) : operator μ (S (k n)) (hS (k n)) (hSb (k n)) (V j) a=
        S (k n) a (v j) := by rw [hs,hv]
    have he' : operator μ T hT hc (V j) a=T a (v j) := by rw [ht,hv]
    simpa only [he,he'] using hka j
  filter_upwards [ae_all_iff.mpr hfinite,ae_all_iff.mpr hSb,ae_all_iff.mpr hmem]
    with a hf hba hma
  apply mem_vonNeumann_of_dense_finite_tests (Q a) v
    (TopologicalSpace.denseRange_denseSeq H) (T a) b hb
  intro m
  obtain ⟨k,hk⟩ := hf m
  have hevent : ∀ᶠ n in atTop,∀ j : Fin m,
      ‖S (k n) a (v j)-T a (v j)‖<1/((m:ℝ)+1) := by
    apply eventually_all.mpr
    intro j
    exact (tendsto_iff_norm_sub_tendsto_zero.mp (hk j)).eventually
      (gt_mem_nhds (by positivity : (0:ℝ)<1/((m:ℝ)+1)))
  obtain ⟨n,hn⟩ := hevent.exists
  exact ⟨S (k n) a,hma (k n),hba (k n),fun j => (hn j).le⟩
end Kadison.Decomposable
end
end
end
end OAI
-- AddField
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in
lemma add_field_bound (T S : Ω → H →L[ℂ] H) {b c : ℝ}
    (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (hc : ∀ᵐ a ∂μ,‖S a‖≤c) :
    ∀ᵐ a ∂μ,‖T a+S a‖≤b+c := by
  filter_upwards [hb,hc] with a ha hc
  exact (norm_add_le _ _).trans (add_le_add ha hc)
omit [CompleteSpace H] in
lemma operator_add (T S : Ω → H →L[ℂ] H)
    (hT : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
    (hS : ∀ ξ,AEStronglyMeasurable (fun a => S a ξ) μ)
    {b c : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (hc : ∀ᵐ a ∂μ,‖S a‖≤c) :
    operator μ (fun a => T a+S a) (add_measurable μ T S hT hS)
      (add_field_bound μ T S hb hc)=operator μ T hT hb+operator μ S hS hc := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [operator_ae μ (fun a => T a+S a) (add_measurable μ T S hT hS)
    (add_field_bound μ T S hb hc) f,operator_ae μ T hT hb f,operator_ae μ S hS hc f,
    Lp.coeFn_add (operator μ T hT hb f) (operator μ S hS hc f)] with a h1 h2 h3 h4
  change operator μ (fun a => T a+S a) (add_measurable μ T S hT hS)
    (add_field_bound μ T S hb hc) f a=(operator μ T hT hb f+operator μ S hS hc f) a
  rw [h1,h4]
  change T a (f a)+S a (f a)=operator μ T hT hb f a+operator μ S hS hc f a
  rw [h2,h3]
end Kadison.Decomposable
end
end
end
end OAI
-- FieldAdjoint
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [IsFiniteMeasure μ]
omit [CompleteSpace H] in
lemma field_inner_integrable (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (ξ η : H) :
    Integrable (fun a => inner ℂ (T a ξ) η) μ := by
  apply (integrable_const (b*‖ξ‖*‖η‖)).mono' ((hm ξ).inner aestronglyMeasurable_const)
  filter_upwards [hb] with a ha
  exact (norm_inner_le_norm (T a ξ) η).trans
    (mul_le_mul_of_nonneg_right (((T a).le_opNorm ξ).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg ξ))) (norm_nonneg η))
omit [CompleteSpace H] in
lemma field_inner_right_integrable (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (ξ η : H) :
    Integrable (fun a => inner ℂ ξ (T a η)) μ := by
  apply (integrable_const (‖ξ‖*(b*‖η‖))).mono' (aestronglyMeasurable_const.inner (hm η))
  filter_upwards [hb] with a ha
  exact (norm_inner_le_norm ξ (T a η)).trans
    (mul_le_mul_of_nonneg_left (((T a).le_opNorm η).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg η))) (norm_nonneg ξ))
omit [CompleteSpace H] in
lemma operator_const_inner_indicator (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (ξ η : H) (s : Set Ω) (hs : MeasurableSet s) :
    inner ℂ (operator μ T hm hb (Lp.const 2 μ ξ))
      (indicatorOperator μ s hs (Lp.const 2 μ η))=∫ a in s,inner ℂ (T a ξ) η ∂μ := by
  classical
  rw [L2.inner_def,←integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [operator_ae μ T hm hb (Lp.const 2 μ ξ),
    Lp.coeFn_const 2 μ ξ,Lp.coeFn_const 2 μ η,
    indicatorOperator_ae μ s hs (Lp.const 2 μ η)] with a h1 h2 h3 h4
  rw [h1,h2,h4]
  by_cases ha : a∈s
  · simp only [Set.indicator_of_mem ha,h3,Function.const_apply]
  · simp [ha]
omit [CompleteSpace H] in
lemma const_inner_operator_indicator (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (ξ η : H) (s : Set Ω) (hs : MeasurableSet s) :
    inner ℂ (Lp.const 2 μ ξ)
      (operator μ T hm hb (indicatorOperator μ s hs (Lp.const 2 μ η)))=
      ∫ a in s,inner ℂ ξ (T a η) ∂μ := by
  classical
  rw [L2.inner_def,←integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [operator_ae μ T hm hb (indicatorOperator μ s hs (Lp.const 2 μ η)),
    Lp.coeFn_const 2 μ ξ,Lp.coeFn_const 2 μ η,
    indicatorOperator_ae μ s hs (Lp.const 2 μ η)] with a h1 h2 h3 h4
  rw [h1,h2,h4]
  by_cases ha : a∈s
  · simp only [Set.indicator_of_mem ha,h3,Function.const_apply]
  · simp [ha]
theorem adjoint_ae [TopologicalSpace.SeparableSpace H]
    (T U : Ω → H →L[ℂ] H)
    (hT : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
    (hU : ∀ ξ,AEStronglyMeasurable (fun a => U a ξ) μ)
    {b c : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (hc : ∀ᵐ a ∂μ,‖U a‖≤c)
    (h : operator μ U hU hc=(operator μ T hT hb).adjoint) :
    ∀ᵐ a ∂μ,U a=(T a).adjoint := by
  have hp (ξ η : H) : ∀ᵐ a ∂μ,inner ℂ (U a ξ) η=inner ℂ ξ (T a η) := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
      (field_inner_integrable μ U hU hc ξ η)
      (field_inner_right_integrable μ T hT hb ξ η)
    intro s hs _
    rw [←operator_const_inner_indicator μ U hU hc ξ η s hs,
      ←const_inner_operator_indicator μ T hT hb ξ η s hs,h]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  let v : ℕ → H := TopologicalSpace.denseSeq H
  have hv : DenseRange v := TopologicalSpace.denseRange_denseSeq H
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => hp (v i) (v j)))]
    with a ha
  apply ContinuousLinearMap.ext
  intro ξ
  apply ext_inner_right ℂ
  intro η
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact hv.induction_on ξ
    (isClosed_eq ((U a).continuous.inner continuous_const)
      (continuous_id.inner continuous_const))
    (fun i => hv.induction_on η
      (isClosed_eq (continuous_const.inner continuous_id)
        (continuous_const.inner (T a).continuous)) (ha i))
end Kadison.Decomposable
end
end
end
end OAI
-- ScalarIndicatorAdjoint
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma indicatorOperator_selfAdjoint (s : Set Ω) (hs : MeasurableSet s) :
    IsSelfAdjoint (indicatorOperator (H:=H) μ s hs) := by
  classical
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [indicatorOperator_ae μ s hs f,indicatorOperator_ae μ s hs g]
    with a hf hg
  rw [hf,hg]
  by_cases ha : a∈s <;> simp [ha]
end Kadison.Decomposable
end
end
end
end OAI
-- StarField
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H]
lemma adjoint_measurable (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) :
    ∀ ξ,AEStronglyMeasurable (fun a => (T a).adjoint ξ) μ := by
  let A := operator μ T hm hb
  have hcomm (s : Set Ω) (hs : MeasurableSet s) :
      Commute A.adjoint (indicatorOperator μ s hs) := by
    have h := congrArg star (operator_commutes_indicator μ T hm hb s hs).symm
    change A.adjoint*indicatorOperator μ s hs=indicatorOperator μ s hs*A.adjoint
    simpa only [A,star_mul,(indicatorOperator_selfAdjoint (H:=H) μ s hs).star_eq,ContinuousLinearMap.star_eq_adjoint] using h
  obtain ⟨U,hU,hUb,he⟩ := exists_field_of_commutes_indicator μ A.adjoint hcomm
  have hea := adjoint_ae μ T U hm hU hb hUb he.symm
  intro ξ
  apply (hU ξ).congr
  filter_upwards [hea] with a ha
  rw [ha]
omit [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H] in
lemma adjoint_field_bound (T : Ω → H →L[ℂ] H)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) : ∀ᵐ a ∂μ,‖(T a).adjoint‖≤b := by
  simpa only [←ContinuousLinearMap.star_eq_adjoint,norm_star] using hb
lemma operator_adjoint (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) :
    operator μ (fun a => (T a).adjoint) (adjoint_measurable μ T hm hb)
      (adjoint_field_bound μ T hb)=(operator μ T hm hb).adjoint := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [operator_ae μ (fun a => (T a).adjoint) (adjoint_measurable μ T hm hb)
    (adjoint_field_bound μ T hb) f,operator_ae μ T hm hb g] with a ha ht
  rw [ha,ht,ContinuousLinearMap.adjoint_inner_left]
end Kadison.Decomposable
end
end
end
end OAI
-- FieldAlgebra
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def FieldMember (Q : Ω → VonNeumannAlgebra H) (A : Lp H 2 μ →L[ℂ] Lp H 2 μ) : Prop :=
  ∃ (T : Ω → H →L[ℂ] H) (hm : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
    (b : ℝ) (hb : ∀ᵐ a ∂μ,‖T a‖≤b),0≤b ∧ A=operator μ T hm hb ∧ ∀ᵐ a ∂μ,T a∈Q a
lemma fieldMember_const (Q : Ω → VonNeumannAlgebra H) (T : H →L[ℂ] H)
    (hmem : ∀ᵐ a ∂μ,T∈Q a) :
    FieldMember μ Q (operator μ (fun _ => T) (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall (fun _ => le_rfl))) :=
  ⟨(fun _ => T),(fun _ => aestronglyMeasurable_const),‖T‖,
    Eventually.of_forall (fun _ => le_rfl),norm_nonneg T,rfl,hmem⟩
lemma fieldMember_zero (Q : Ω → VonNeumannAlgebra H) : FieldMember μ Q 0 := by
  have he : (0 : Lp H 2 μ →L[ℂ] Lp H 2 μ)=
      operator μ (fun _ => (0:H →L[ℂ] H)) (fun _ => aestronglyMeasurable_const)
        (Eventually.of_forall (fun _ => le_rfl)) := by
    apply operator_eq_of_ae_apply
    intro f
    filter_upwards [Lp.coeFn_zero H 2 μ] with a ha
    exact ha
  rw [he]
  exact fieldMember_const μ Q 0 (Eventually.of_forall (fun a => (Q a).zero_mem))
lemma fieldMember_one (Q : Ω → VonNeumannAlgebra H) : FieldMember μ Q 1 := by
  have he : (1 : Lp H 2 μ →L[ℂ] Lp H 2 μ)=
      operator μ (fun _ => (1:H →L[ℂ] H)) (fun _ => aestronglyMeasurable_const)
        (Eventually.of_forall (fun _ => le_rfl)) := by
    apply operator_eq_of_ae_apply
    intro f
    exact Eventually.of_forall (fun _ => rfl)
  rw [he]
  exact fieldMember_const μ Q 1 (Eventually.of_forall (fun a => (Q a).one_mem))
lemma fieldMember_add (Q : Ω → VonNeumannAlgebra H)
    {A B : Lp H 2 μ →L[ℂ] Lp H 2 μ} (hA : FieldMember μ Q A)
    (hB : FieldMember μ Q B) : FieldMember μ Q (A+B) := by
  obtain ⟨T,hT,b,hb,hb0,rfl,hTm⟩ := hA
  obtain ⟨S,hS,c,hc,hc0,rfl,hSm⟩ := hB
  refine ⟨(fun a => T a+S a),add_measurable μ T S hT hS,b+c,
    add_field_bound μ T S hb hc,add_nonneg hb0 hc0,(operator_add μ T S hT hS hb hc).symm,?_⟩
  filter_upwards [hTm,hSm] with a ha hb
  exact (Q a).add_mem ha hb
lemma fieldMember_mul (Q : Ω → VonNeumannAlgebra H)
    {A B : Lp H 2 μ →L[ℂ] Lp H 2 μ} (hA : FieldMember μ Q A)
    (hB : FieldMember μ Q B) : FieldMember μ Q (A*B) := by
  obtain ⟨T,hT,b,hb,hb0,rfl,hTm⟩ := hA
  obtain ⟨S,hS,c,hc,hc0,rfl,hSm⟩ := hB
  refine ⟨(fun a => T a*S a),mul_measurable μ T S hT hS,b*c,
    mul_bound μ T S hb0 hb hc,mul_nonneg hb0 hc0,operator_mul μ T S hT hS hb0 hb hc,?_⟩
  filter_upwards [hTm,hSm] with a ha hb
  exact (Q a).mul_mem ha hb
lemma fieldMember_smul (Q : Ω → VonNeumannAlgebra H) (z : ℂ)
    {A : Lp H 2 μ →L[ℂ] Lp H 2 μ} (hA : FieldMember μ Q A) :
    FieldMember μ Q (z • A) := by
  obtain ⟨T,hT,b,hb,hb0,rfl,hTm⟩ := hA
  refine ⟨(fun a => z • T a),smul_measurable μ z T hT,‖z‖*b,
    smul_field_bound μ z T hb,mul_nonneg (norm_nonneg z) hb0,
    (operator_smul μ z T hT hb).symm,?_⟩
  filter_upwards [hTm] with a ha
  exact (Q a).smul_mem ha z
variable [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H]
lemma fieldMember_star (Q : Ω → VonNeumannAlgebra H)
    {A : Lp H 2 μ →L[ℂ] Lp H 2 μ} (hA : FieldMember μ Q A) :
    FieldMember μ Q (star A) := by
  obtain ⟨T,hT,b,hb,hb0,rfl,hTm⟩ := hA
  refine ⟨(fun a => (T a).adjoint),adjoint_measurable μ T hT hb,b,
    adjoint_field_bound μ T hb,hb0,(operator_adjoint μ T hT hb).symm,?_⟩
  filter_upwards [hTm] with a ha
  exact (Q a).star_mem' ha
def fieldAlgebra (Q : Ω → VonNeumannAlgebra H) :
    StarSubalgebra ℂ (Lp H 2 μ →L[ℂ] Lp H 2 μ) where
  carrier := FieldMember μ Q
  zero_mem' := fieldMember_zero μ Q
  one_mem' := fieldMember_one μ Q
  add_mem' := fieldMember_add μ Q
  mul_mem' := fieldMember_mul μ Q
  algebraMap_mem' z := by
    change FieldMember μ Q (algebraMap ℂ _ z)
    simpa only [Algebra.algebraMap_eq_smul_one] using
      fieldMember_smul μ Q z (fieldMember_one μ Q)
  star_mem' := fieldMember_star μ Q
end Kadison.Decomposable
end
end
end
end OAI
-- TightField
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H]
omit [CompleteSpace H] [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H] in
lemma operator_bound_irrel (T : Ω → H →L[ℂ] H)
    (hm : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
    {b c : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (hc : ∀ᵐ a ∂μ,‖T a‖≤c) :
    operator μ T hm hb=operator μ T hm hc := by
  apply operator_eq_of_ae_apply
  exact operator_ae μ T hm hb
lemma fieldMember_tight (Q : Ω → VonNeumannAlgebra H)
    {A : Lp H 2 μ →L[ℂ] Lp H 2 μ} (hA : FieldMember μ Q A)
    {c : ℝ} (hc : 0≤c) (hAc : ‖A‖≤c) :
    ∃ (T : Ω → H →L[ℂ] H) (hm : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
      (hb : ∀ᵐ a ∂μ,‖T a‖≤c),A=operator μ T hm hb ∧ ∀ᵐ a ∂μ,T a∈Q a := by
  obtain ⟨T,hm,b,hb,hb0,rfl,hmem⟩ := hA
  have hb' := (operator_norm_le_iff_ae μ T hm hb hc).mp hAc
  exact ⟨T,hm,hb',operator_bound_irrel μ T hm hb hb',hmem⟩
omit [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H] in
lemma fieldMember_commutes_indicator (Q : Ω → VonNeumannAlgebra H)
    {A : Lp H 2 μ →L[ℂ] Lp H 2 μ} (hA : FieldMember μ Q A)
    (s : Set Ω) (hs : MeasurableSet s) : Commute A (indicatorOperator μ s hs) := by
  obtain ⟨T,hm,b,hb,_,rfl,_⟩ := hA
  exact operator_commutes_indicator μ T hm hb s hs
end Kadison.Decomposable
end
end
end
end OAI
-- FieldNormClosure
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H]
lemma fieldAlgebra_isClosed (Q : Ω → VonNeumannAlgebra H) :
    IsClosed (fieldAlgebra μ Q : Set (Lp H 2 μ →L[ℂ] Lp H 2 μ)) := by
  apply isClosed_of_closure_subset
  intro A hA
  have hcomm (s : Set Ω) (hs : MeasurableSet s) : Commute A (indicatorOperator μ s hs) := by
    apply closure_minimal (t:={B : Lp H 2 μ →L[ℂ] Lp H 2 μ |
      B*indicatorOperator μ s hs=indicatorOperator μ s hs*B}) ?_
      (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)) hA
    intro B hB
    exact fieldMember_commutes_indicator μ Q hB s hs
  obtain ⟨T,hm,hb,he⟩ := exists_field_of_commutes_indicator μ A hcomm
  have hseq (n : ℕ) : ∃ B : Lp H 2 μ →L[ℂ] Lp H 2 μ,
      B∈fieldAlgebra μ Q ∧ ‖B-A‖<1/((n:ℝ)+1) := by
    obtain ⟨B,hB,hd⟩ := Metric.mem_closure_iff.mp hA (1/((n:ℝ)+1)) (by positivity)
    exact ⟨B,hB,by simpa only [dist_eq_norm,norm_sub_rev] using hd⟩
  choose B hB hdist using hseq
  have hBn (n : ℕ) : ‖B n‖≤‖A‖+1 := by
    have heps : 1/((n:ℝ)+1)≤1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    have hnorm := norm_sub_le (B n-A) (-A)
    have hn : ‖B n‖≤‖B n-A‖+‖A‖ := by simpa using hnorm
    linarith [hdist n]
  have hfields (n : ℕ) := fieldMember_tight μ Q (hB n) (by positivity : 0≤‖A‖+1) (hBn n)
  choose S hS hSb hSe hSm using hfields
  have hlimB : Tendsto B atTop (𝓝 A) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [dist_eq_norm]
    apply (hdist n).trans_le
    exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le
  have hlim (f : Lp H 2 μ) : Tendsto
      (fun n => operator μ (S n) (hS n) (hSb n) f) atTop
      (𝓝 (operator μ T hm hb f)) := by
    have hh : Tendsto (fun n => B n f) atTop (𝓝 (A f)) :=
      (ContinuousLinearMap.apply ℂ (Lp H 2 μ) f).continuous.tendsto A |>.comp hlimB
    simpa only [←hSe,←he] using hh
  exact ⟨T,hm,‖A‖,hb,norm_nonneg A,he,
    mem_ae_of_bounded_strong_limit μ Q T hm hb S hS (by positivity) hSb hSm hlim⟩
end Kadison.Decomposable
end
end
end
end OAI
-- FieldBicommutant
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H]
lemma fieldMember_of_bicommutant_contraction (Q : Ω → VonNeumannAlgebra H)
    (A : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (hA : A∈Set.centralizer (Set.centralizer (fieldAlgebra μ Q : Set (Lp H 2 μ →L[ℂ] Lp H 2 μ))))
    (hnA : ‖A‖≤1) : FieldMember μ Q A := by
  have hcomm (s : Set Ω) (hs : MeasurableSet s) : Commute A (indicatorOperator μ s hs) := by
    exact (hA (indicatorOperator μ s hs)
      (fun B hB => (fieldMember_commutes_indicator μ Q hB s hs).eq)).symm
  obtain ⟨T,hm,hb,he⟩ := exists_field_of_commutes_indicator μ A hcomm
  let v : ℕ → H := TopologicalSpace.denseSeq H
  have hap (n : ℕ) : ∃ B : Lp H 2 μ →L[ℂ] Lp H 2 μ,
      B∈fieldAlgebra μ Q ∧ ‖B‖≤1 ∧ ∀ j : Fin n,
      ‖B (Lp.const 2 μ (v j))-A (Lp.const 2 μ (v j))‖<1/((n:ℝ)+1) :=
    Kaplansky.contraction_finite_approx (Fin n) (fieldAlgebra μ Q) (fieldAlgebra_isClosed μ Q)
      hA hnA (fun j => Lp.const 2 μ (v j)) _ (by positivity)
  choose B hB hBn hBe using hap
  choose S hS hSb hSe hSm using (fun n => fieldMember_tight μ Q (hB n) (by norm_num : (0:ℝ)≤1) (hBn n))
  have hlim (j : ℕ) : Tendsto (fun n => operator μ (S n) (hS n) (hSb n)
      (Lp.const 2 μ (TopologicalSpace.denseSeq H j))) atTop
      (𝓝 (operator μ T hm hb (Lp.const 2 μ (TopologicalSpace.denseSeq H j)))) := by
    simp only [←hSe,←he]
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop (j+1)] with n hn
    exact (hBe n ⟨j,by omega⟩).le
  exact ⟨T,hm,‖A‖,hb,norm_nonneg A,he,
    mem_ae_of_bounded_dense_const_limit μ Q T hm hb S hS (by norm_num) hSb hSm hlim⟩
lemma fieldMember_of_bicommutant (Q : Ω → VonNeumannAlgebra H)
    (A : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (hA : A∈Set.centralizer (Set.centralizer (fieldAlgebra μ Q : Set (Lp H 2 μ →L[ℂ] Lp H 2 μ)))) :
    FieldMember μ Q A := by
  let d : ℂ := ((‖A‖+1:ℝ):ℂ)
  have hdR : 0<‖A‖+1 := by positivity
  have hd : d≠0 := by
    dsimp only [d]
    exact_mod_cast (ne_of_gt hdR)
  have hdn : ‖d⁻¹ • A‖≤1 := by
    rw [norm_smul,norm_inv]
    have hnd : ‖d‖=‖A‖+1 := by
      dsimp only [d]
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hdR]
    rw [hnd]
    have hi : (‖A‖+1)⁻¹*‖A‖=‖A‖/(‖A‖+1) := by ring
    rw [hi]
    exact (div_le_one hdR).mpr (by linarith)
  have hdc : d⁻¹ • A∈Set.centralizer (Set.centralizer
      (fieldAlgebra μ Q : Set (Lp H 2 μ →L[ℂ] Lp H 2 μ))) := by
    intro B hB
    change B*(d⁻¹ • A)=(d⁻¹ • A)*B
    rw [mul_smul_comm,smul_mul_assoc,hA B hB]
  have hmem := fieldMember_smul μ Q d
    (fieldMember_of_bicommutant_contraction μ Q (d⁻¹ • A) hdc hdn)
  simpa only [smul_smul,mul_inv_cancel₀ hd,one_smul] using hmem
def fieldVonNeumann (Q : Ω → VonNeumannAlgebra H) : VonNeumannAlgebra (Lp H 2 μ) where
  __ := fieldAlgebra μ Q
  centralizer_centralizer' := Set.Subset.antisymm
    (fun A hA => fieldMember_of_bicommutant μ Q A hA)
    (fun A hA _ hB => (hB A hA).symm)
end Kadison.Decomposable
end
end
end
end OAI
-- FieldUniqueness
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H]
lemma field_eq_ae_of_operator_eq (T S : Ω → H →L[ℂ] H)
    (hT : ∀ ξ,AEStronglyMeasurable (fun a => T a ξ) μ)
    (hS : ∀ ξ,AEStronglyMeasurable (fun a => S a ξ) μ)
    {b c : ℝ} (hb : ∀ᵐ a ∂μ,‖T a‖≤b) (hc : ∀ᵐ a ∂μ,‖S a‖≤c)
    (he : operator μ T hT hb=operator μ S hS hc) : T=ᵐ[μ]S := by
  have hz : operator μ (fun a => T a-S a) (sub_measurable μ T S hT hS)
      (sub_bound μ T S hb hc)=0 := by
    rw [←operator_sub μ T S hT hS hb hc,he,sub_self]
  have hn := (operator_norm_le_iff_ae μ (fun a => T a-S a)
    (sub_measurable μ T S hT hS) (sub_bound μ T S hb hc) (by norm_num : (0:ℝ)≤0)).mp
    (by rw [hz]; simp)
  filter_upwards [hn] with a ha
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ha (norm_nonneg _)))
end Kadison.Decomposable
end
end
end
end OAI
-- RankOneFactor
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology InnerProductSpace
namespace Kadison
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in
lemma scalar_of_commutes_rankOne (Z : H →L[ℂ] H)
    (hz : ∀ x y : H,Commute Z (InnerProductSpace.rankOne ℂ x y)) :
    ∃ c : ℂ,Z=c • (1:H →L[ℂ] H) := by
  rcases subsingleton_or_nontrivial H with hH|hH
  · let := hH
    exact ⟨0,Subsingleton.elim _ _⟩
  · let := hH
    obtain ⟨e,he⟩ := exists_ne (0:H)
    have hee : inner ℂ e e≠0 := inner_self_ne_zero.mpr he
    refine ⟨((inner ℂ e e)⁻¹*inner ℂ e (Z e)),?_⟩
    apply ContinuousLinearMap.ext
    intro x
    have hc := congrArg (fun A : H →L[ℂ] H => A e) (hz x e).eq
    change Z (inner ℂ e e • x)=inner ℂ e (Z e) • x at hc
    rw [map_smul] at hc
    have hc' := congrArg (fun y : H => (inner ℂ e e)⁻¹ • y) hc
    simpa only [smul_smul,inv_mul_cancel₀ hee,one_smul,
      smul_apply,one_apply_eq_self] using hc'
omit [CompleteSpace H] in
lemma scalar_of_dense_rankOne_tests (v : ℕ → H) (hv : DenseRange v)
    (Z : H →L[ℂ] H)
    (hz : ∀ i j,Commute Z (InnerProductSpace.rankOne ℂ (v i) (v j))) :
    ∃ c : ℂ,Z=c • (1:H →L[ℂ] H) := by
  have ht (i j : ℕ) (e : H) :
      inner ℂ (v j) e • Z (v i)=inner ℂ (v j) (Z e) • v i := by
    have h := congrArg (fun A : H →L[ℂ] H => A e) (hz i j).eq
    change Z (inner ℂ (v j) e • v i)=inner ℂ (v j) (Z e) • v i at h
    simpa only [map_smul] using h
  have hy (i : ℕ) (y e : H) :
      inner ℂ y e • Z (v i)=inner ℂ y (Z e) • v i := by
    exact hv.induction_on y
      (isClosed_eq ((continuous_id.inner continuous_const).smul continuous_const)
        ((continuous_id.inner continuous_const).smul continuous_const))
      (fun j => ht i j e)
  have hx (x y e : H) : inner ℂ y e • Z x=inner ℂ y (Z e) • x := by
    exact hv.induction_on x
      (isClosed_eq (continuous_const.smul Z.continuous)
        (continuous_const.smul continuous_id)) (fun i => hy i y e)
  apply scalar_of_commutes_rankOne Z
  intro x y
  change Z*InnerProductSpace.rankOne ℂ x y=InnerProductSpace.rankOne ℂ x y*Z
  apply ContinuousLinearMap.ext
  intro e
  change Z (inner ℂ y e • x)=inner ℂ y (Z e) • x
  rw [map_smul]
  exact hx x y e
end Kadison
end
end
end
end OAI
-- FiberFactorProducer
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H]
omit [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H] in
lemma fieldMember_mono {Q R : Ω → VonNeumannAlgebra H}
    (hQR : ∀ᵐ a ∂μ,Q a≤R a) {A : Lp H 2 μ →L[ℂ] Lp H 2 μ}
    (hA : FieldMember μ Q A) : FieldMember μ R A := by
  obtain ⟨T,hm,b,hb,hb0,he,hmem⟩ := hA
  refine ⟨T,hm,b,hb,hb0,he,?_⟩
  filter_upwards [hQR,hmem] with a ha hm
  exact ha hm
def fiberJoin (Q R : VonNeumannAlgebra H) : VonNeumannAlgebra H :=
  (vonNeumannIntersection Q.commutant R.commutant).commutant
omit [TopologicalSpace.SeparableSpace H] in
lemma le_fiberJoin_left (Q R : VonNeumannAlgebra H) : Q≤fiberJoin Q R := by
  intro A hA
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro Z hZ
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hZ.1 A hA).symm
omit [TopologicalSpace.SeparableSpace H] in
lemma le_fiberJoin_right (Q R : VonNeumannAlgebra H) : R≤fiberJoin Q R := by
  intro A hA
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro Z hZ
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hZ.2 A hA).symm
omit [TopologicalSpace.SeparableSpace H] in
lemma factor_of_rankOne_mem_join (Q R : VonNeumannAlgebra H)
    (hRQ : R≤Q.commutant) (v : ℕ → H) (hv : DenseRange v)
    (hmem : ∀ i j,InnerProductSpace.rankOne ℂ (v i) (v j)∈fiberJoin Q R) :
    FactorCorner.IsFactor Q := by
  intro Z hZ hZc
  apply scalar_of_dense_rankOne_tests v hv Z
  intro i j
  apply VonNeumannAlgebra.mem_commutant_iff.mp (hmem i j) Z
  exact ⟨VonNeumannAlgebra.mem_commutant_iff.mpr hZc,
    VonNeumannAlgebra.mem_commutant_iff.mpr (fun B hB =>
      (VonNeumannAlgebra.mem_commutant_iff.mp (hRQ hB) Z hZ).symm)⟩
theorem factors_ae_of_central_geometry
    (P : VonNeumannAlgebra (Lp H 2 μ)) (Q R : Ω → VonNeumannAlgebra H)
    (hP : ∀ A,A∈P → FieldMember μ Q A)
    (hPc : ∀ A,A∈P.commutant → FieldMember μ R A)
    (hRQ : ∀ᵐ a ∂μ,R a≤(Q a).commutant)
    (hcenter : ∀ (Z : Lp H 2 μ →L[ℂ] Lp H 2 μ),Z∈P → Z∈P.commutant →
      ∀ B : H →L[ℂ] H,Commute
        (operator μ (fun _ => B) (fun _ => aestronglyMeasurable_const)
          (Eventually.of_forall (fun _ => le_rfl))) Z) :
    ∀ᵐ a ∂μ,FactorCorner.IsFactor (Q a) := by
  let J : Ω → VonNeumannAlgebra H := fun a => fiberJoin (Q a) (R a)
  let N := fieldVonNeumann μ J
  have hPN : P≤N := fun A hA => fieldMember_mono μ
    (Eventually.of_forall (fun a => le_fiberJoin_left (Q a) (R a))) (hP A hA)
  have hPcN : P.commutant≤N := fun A hA => fieldMember_mono μ
    (Eventually.of_forall (fun a => le_fiberJoin_right (Q a) (R a))) (hPc A hA)
  have hconstant (B : H →L[ℂ] H) : ∀ᵐ a ∂μ,B∈J a := by
    let C := operator μ (fun _ => B) (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall (fun _ => le_rfl))
    have hCN : C∈N := by
      change C∈N.carrier
      rw [←N.centralizer_centralizer']
      intro Z hZ
      have hZc : Z∈P.commutant :=
        VonNeumannAlgebra.mem_commutant_iff.mpr (fun A hA => hZ A (hPN hA))
      have hZP : Z∈P := by
        change Z∈P.carrier
        rw [←P.centralizer_centralizer']
        intro A hA
        exact hZ A (hPcN (VonNeumannAlgebra.mem_commutant_iff.mpr hA))
      exact (hcenter Z hZP hZc B).eq.symm
    obtain ⟨T,hm,b,hb,_,he,hmem⟩ := hCN
    have heae := field_eq_ae_of_operator_eq μ T (fun _ => B) hm
      (fun _ => aestronglyMeasurable_const) hb
      (Eventually.of_forall (fun _ => le_rfl)) he.symm
    filter_upwards [heae,hmem] with a ha hm
    rwa [ha] at hm
  let v : ℕ → H := TopologicalSpace.denseSeq H
  filter_upwards [hRQ,ae_all_iff.mpr (fun i => ae_all_iff.mpr
    (fun j => hconstant (InnerProductSpace.rankOne ℂ (v i) (v j))))] with a ha hm
  exact factor_of_rankOne_mem_join (Q a) (R a) ha v
    (TopologicalSpace.denseRange_denseSeq H) hm
end Kadison.Decomposable
end
end
end
end OAI
-- CentralGeometryModel
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Kadison.Decomposable
variable {Ω H : Type} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H]
theorem uniform_commutator_in_central_model [htx : Fact TracedEstimate]
    (P : VonNeumannAlgebra (Lp H 2 μ)) (Q R : Ω → VonNeumannAlgebra H)
    (hdiag : ∀ (s : Set Ω) (hs : MeasurableSet s),
      indicatorOperator (H:=H) μ s hs∈P ∧
      indicatorOperator (H:=H) μ s hs∈Set.centralizer (P : Set (Lp H 2 μ →L[ℂ] Lp H 2 μ)))
    (test cotest : ℕ → Ω → H →L[ℂ] H)
    (ht : ∀ n ξ,AEStronglyMeasurable (fun a => test n a ξ) μ)
    (hs : ∀ n ξ,AEStronglyMeasurable (fun a => cotest n a ξ) μ)
    (htb : ∀ n,∀ᵐ a ∂μ,‖test n a‖≤1)
    (hsb : ∀ n,∀ᵐ a ∂μ,‖cotest n a‖≤1)
    (htP : ∀ n,operator μ (test n) (ht n) (htb n)∈P)
    (hsP : ∀ n,operator μ (cotest n) (hs n) (hsb n)∈P.commutant)
    (htQ : ∀ n,∀ᵐ a ∂μ,test n a∈Q a)
    (hsR : ∀ n,∀ᵐ a ∂μ,cotest n a∈R a)
    (hfiberdense : ∀ᵐ a ∂μ,∀ A : H →L[ℂ] H,A∈Q a → ‖A‖≤1 →
      ∃ k : ℕ → ℕ,∀ ξ,Tendsto (fun n => test (k n) a ξ) atTop (𝓝 (A ξ)))
    (hcofiberdense : ∀ᵐ a ∂μ,∀ A : H →L[ℂ] H,A∈R a → ‖A‖≤1 →
      ∃ k : ℕ → ℕ,∀ ξ,Tendsto (fun n => cotest (k n) a ξ) atTop (𝓝 (A ξ)))
    (hglobaldense : ∀ A : Lp H 2 μ →L[ℂ] Lp H 2 μ,A∈P → ‖A‖≤1 →
      ∃ k : ℕ → ℕ,∀ f,Tendsto
        (fun n => operator μ (test (k n)) (ht (k n)) (htb (k n)) f) atTop (𝓝 (A f)))
    (hcoglobaldense : ∀ A : Lp H 2 μ →L[ℂ] Lp H 2 μ,A∈P.commutant → ‖A‖≤1 →
      ∃ k : ℕ → ℕ,∀ f,Tendsto
        (fun n => operator μ (cotest (k n)) (hs (k n)) (hsb (k n)) f) atTop (𝓝 (A f)))
    (hcenter : ∀ (Z : Lp H 2 μ →L[ℂ] Lp H 2 μ),Z∈P → Z∈P.commutant →
      ∀ B : H →L[ℂ] H,Commute
        (operator μ (fun _ => B) (fun _ => aestronglyMeasurable_const)
          (Eventually.of_forall (fun _ => le_rfl))) Z)
    (Y : Lp H 2 μ →L[ℂ] Lp H 2 μ) (h : ℕ) (hh : 1≤h)
    (X : Matrix (Fin h) (Fin h) (Lp H 2 μ →L[ℂ] Lp H 2 μ)) (hX : ∀ i j,X i j∈P) :
    ‖diagonalAmplification h Y*matrixOperator h X-
      matrixOperator h X*diagonalAmplification h Y‖≤
      9368*commutatorSeminorm P Y*‖matrixOperator h X‖ := by
  have hPd : ∀ (s : Set Ω) (hs : MeasurableSet s),
      indicatorOperator (H:=H) μ s hs∈Set.centralizer
        (P.commutant : Set (Lp H 2 μ →L[ℂ] Lp H 2 μ)) := by
    intro s hs B hB
    exact (VonNeumannAlgebra.mem_commutant_iff.mp hB _ (hdiag s hs).1).symm
  have hPmem : ∀ A,A∈P → FieldMember μ Q A := by
    intro A hA
    obtain ⟨T,hm,hb,he,hmem⟩ := exists_member_field μ P Q (fun s hs => (hdiag s hs).2)
      test ht htb htQ hglobaldense A hA
    exact ⟨T,hm,‖A‖,hb,norm_nonneg A,he,hmem⟩
  have hPcmem : ∀ A,A∈P.commutant → FieldMember μ R A := by
    intro A hA
    obtain ⟨T,hm,hb,he,hmem⟩ := exists_member_field μ P.commutant R hPd
      cotest hs hsb hsR hcoglobaldense A hA
    exact ⟨T,hm,‖A‖,hb,norm_nonneg A,he,hmem⟩
  have hRQ := commutant_ae_of_dense_commuting_fields μ Q R test cotest ht hs htb hsb
    (fun i j => VonNeumannAlgebra.mem_commutant_iff.mp (hsP j) _ (htP i))
    hfiberdense hcofiberdense
  have hfac := factors_ae_of_central_geometry μ P Q R hPmem hPcmem hRQ hcenter
  exact uniform_commutator_in_factor_model μ P Q hfac hdiag test ht htb htP htQ
    hfiberdense hglobaldense Y h hh X hX
end Kadison.Decomposable
end
end
end
end OAI
-- StrongDenseTests
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped Topology
namespace Kadison
variable {H G : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
lemma strong_tendsto_of_dense_tests {ι κ : Type*} {l : Filter ι}
    (v : κ → H) (hv : DenseRange v) (T : ι → H →L[ℂ] G) (A : H →L[ℂ] G)
    (hT : ∀ i,‖T i‖≤1) (hA : ‖A‖≤1)
    (ht : ∀ j,Tendsto (fun i => T i (v j)) l (𝓝 (A (v j)))) :
    ∀ ξ,Tendsto (fun i => T i ξ) l (𝓝 (A ξ)) := by
  intro ξ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp hv ξ (ε/4) (by positivity)
  have hs : ‖ξ-v j‖<ε/4 := by simpa only [dist_eq_norm,norm_sub_rev] using hj
  have he := Metric.tendsto_nhds.mp (ht j) (ε/2) (by positivity)
  filter_upwards [he] with i hi
  rw [dist_eq_norm] at hi ⊢
  have h1 : ‖T i (ξ-v j)‖≤‖ξ-v j‖ :=
    ((T i).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right (hT i) (norm_nonneg (ξ-v j)))
  have h2 : ‖A (v j-ξ)‖≤‖ξ-v j‖ :=
    (A.le_opNorm _).trans (by simpa only [one_mul,norm_sub_rev] using
      mul_le_mul_of_nonneg_right hA (norm_nonneg (v j-ξ)))
  have hid : T i ξ-A ξ=T i (ξ-v j)+(T i (v j)-A (v j))+A (v j-ξ) := by
    simp only [map_sub]
    abel
  rw [hid]
  exact (norm_add_le _ _).trans_lt (by
    have hn := norm_add_le (T i (ξ-v j)) (T i (v j)-A (v j))
    linarith)
end Kadison
end
end
end
end OAI
-- CountableStarHomTests
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped Topology
namespace Kadison
variable {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [TopologicalSpace.SeparableSpace A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
abbrev CStarContractions (A : Type*) [CStarAlgebra A] := {a : A // ‖a‖≤1}
instance contraction_nonempty : Nonempty (CStarContractions A) := ⟨⟨0,by simp⟩⟩
def countableContractions : ℕ → A := fun n =>
  (TopologicalSpace.denseSeq (CStarContractions A) n).val
omit [PartialOrder A] [StarOrderedRing A] in
lemma countableContractions_norm (n : ℕ) : ‖countableContractions (A:=A) n‖≤1 :=
  (TopologicalSpace.denseSeq (CStarContractions A) n).property
omit [PartialOrder A] [StarOrderedRing A] in
lemma countableContractions_approx (a : A) (ha : ‖a‖≤1) {ε : ℝ} (hε : 0<ε) :
    ∃ n,‖countableContractions (A:=A) n-a‖<ε := by
  obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp
    (TopologicalSpace.denseRange_denseSeq (CStarContractions A)) ⟨a,ha⟩ ε hε
  exact ⟨n,by simpa only [Subtype.dist_eq,dist_eq_norm,norm_sub_rev,countableContractions] using hn⟩
theorem countableContractions_strong_dense (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (T : H →L[ℂ] H)
    (hT : T∈Set.centralizer (Set.centralizer (Set.range φ))) (hnT : ‖T‖≤1) :
    ∃ k : ℕ → ℕ,∀ ξ,Tendsto
      (fun n => φ (countableContractions (A:=A) (k n)) ξ) atTop (𝓝 (T ξ)) := by
  classical
  let v : ℕ → H := TopologicalSpace.denseSeq H
  have hap (n : ℕ) : ∃ k : ℕ,∀ j : Fin n,
      ‖φ (countableContractions (A:=A) k) (v j)-T (v j)‖<1/((n:ℝ)+1) := by
    let ε : ℝ := 1/((n:ℝ)+1)
    have hε : 0<ε := by dsimp [ε]; positivity
    obtain ⟨a,ha,he⟩ := Kaplansky.range_contraction_finite_approx φ (Fin n) hT hnT
      (fun j => v j) (ε/2) (by positivity)
    let M : ℝ := 1+∑ j : Fin n,‖v j‖
    have hM : 0<M := by dsimp [M]; positivity
    obtain ⟨k,hk⟩ := countableContractions_approx a ha (div_pos (half_pos hε) hM)
    refine ⟨k,?_⟩
    intro j
    have hvM : ‖v j‖≤M := by
      have hh := Finset.single_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin n))) => norm_nonneg (v i))
        (Finset.mem_univ j)
      dsimp only [M]
      linarith
    have hsmall : ‖φ (countableContractions (A:=A) k-a) (v j)‖<ε/2 := by
      calc
        ‖φ (countableContractions (A:=A) k-a) (v j)‖≤
            ‖φ (countableContractions (A:=A) k-a)‖*‖v j‖ :=
          (φ (countableContractions (A:=A) k-a)).le_opNorm _
        _≤‖countableContractions (A:=A) k-a‖*‖v j‖ :=
          mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le φ _) (norm_nonneg _)
        _≤‖countableContractions (A:=A) k-a‖*M :=
          mul_le_mul_of_nonneg_left hvM (norm_nonneg _)
        _<(ε/2/M)*M := mul_lt_mul_of_pos_right hk hM
        _=ε/2 := div_mul_cancel₀ _ (ne_of_gt hM)
    have hid : φ (countableContractions (A:=A) k) (v j)-T (v j)=
        φ (countableContractions (A:=A) k-a) (v j)+(φ a (v j)-T (v j)) := by
      simp only [map_sub,sub_apply]
      abel
    rw [hid]
    exact (norm_add_le _ _).trans_lt (by linarith [he j])
  choose k hk using hap
  have hlim (j : ℕ) : Tendsto (fun n => φ (countableContractions (A:=A) (k n)) (v j))
      atTop (𝓝 (T (v j))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop (j+1)] with n hn
    exact (hk n ⟨j,by omega⟩).le
  exact ⟨k,strong_tendsto_of_dense_tests v (TopologicalSpace.denseRange_denseSeq H)
    (fun n => φ (countableContractions (A:=A) (k n))) T
    (fun n => (NonUnitalStarAlgHom.norm_apply_le φ _).trans (countableContractions_norm _))
    hnT hlim⟩
end Kadison
end
end
end
end OAI
-- RepresentationFieldTests
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Kadison.Decomposable
variable {Ω H A : Type} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [IsFiniteMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp H 2 μ)]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [TopologicalSpace.SeparableSpace A]
omit [IsFiniteMeasure μ] in
theorem exists_common_tests
    (ρ : A →⋆ₐ[ℂ] (Lp H 2 μ →L[ℂ] Lp H 2 μ))
    (σ : Ω → A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hm : ∀ a ξ,AEStronglyMeasurable (fun x => σ x a ξ) μ)
    (hact : ∀ a (f : Lp H 2 μ),ρ a f =ᵐ[μ] fun x => σ x a (f x)) :
    ∃ (test : ℕ → Ω → H →L[ℂ] H)
      (ht : ∀ n ξ,AEStronglyMeasurable (fun x => test n x ξ) μ)
      (hb : ∀ n,∀ᵐ x ∂μ,‖test n x‖≤1),
      (∀ n,operator μ (test n) (ht n) (hb n)∈NormalGNS.bicommutant ρ.range) ∧
      (∀ n,∀ᵐ x ∂μ,test n x∈NormalGNS.bicommutant (σ x).range) ∧
      (∀ᵐ x ∂μ,∀ T : H →L[ℂ] H,T∈NormalGNS.bicommutant (σ x).range → ‖T‖≤1 →
        ∃ k : ℕ → ℕ,∀ ξ,Tendsto (fun n => test (k n) x ξ) atTop (𝓝 (T ξ))) ∧
      (∀ T : Lp H 2 μ →L[ℂ] Lp H 2 μ,T∈NormalGNS.bicommutant ρ.range → ‖T‖≤1 →
        ∃ k : ℕ → ℕ,∀ f,Tendsto
          (fun n => operator μ (test (k n)) (ht (k n)) (hb (k n)) f) atTop (𝓝 (T f))) := by
  let test : ℕ → Ω → H →L[ℂ] H := fun n x => σ x (countableContractions (A:=A) n)
  have ht : ∀ n ξ,AEStronglyMeasurable (fun x => test n x ξ) μ :=
    fun n ξ => hm _ ξ
  have hb : ∀ n,∀ᵐ x ∂μ,‖test n x‖≤1 := fun n => Eventually.of_forall (fun x =>
    (NonUnitalStarAlgHom.norm_apply_le (σ x) _).trans (countableContractions_norm n))
  have he (n : ℕ) : operator μ (test n) (ht n) (hb n)=ρ (countableContractions (A:=A) n) := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    exact (operator_ae μ (test n) (ht n) (hb n) f).trans (hact _ f).symm
  refine ⟨test,ht,hb,?_,?_,?_,?_⟩
  · intro n
    rw [he]
    exact NormalGNS.subset_bicommutant ρ.range ⟨_,rfl⟩
  · intro n
    exact Eventually.of_forall (fun x => NormalGNS.subset_bicommutant (σ x).range ⟨_,rfl⟩)
  · apply Eventually.of_forall
    intro x T hT hn
    exact countableContractions_strong_dense (σ x) T
      ((NormalGNS.mem_bicommutant _ _).mp hT) hn
  · intro T hT hn
    obtain ⟨k,hk⟩ := countableContractions_strong_dense ρ T
      ((NormalGNS.mem_bicommutant _ _).mp hT) hn
    refine ⟨k,?_⟩
    intro f
    simpa only [he] using hk f
end Kadison.Decomposable
end
end
end
end OAI
-- CentralRepresentationModel
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Kadison.Decomposable
variable {Ω H A B : Type} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [IsFiniteMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp H 2 μ)]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [TopologicalSpace.SeparableSpace A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [TopologicalSpace.SeparableSpace B]
theorem uniform_commutator_in_representation_model [htx : Fact TracedEstimate]
    (P : VonNeumannAlgebra (Lp H 2 μ))
    (ρ : A →⋆ₐ[ℂ] (Lp H 2 μ →L[ℂ] Lp H 2 μ))
    (σ : Ω → A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (ρc : B →⋆ₐ[ℂ] (Lp H 2 μ →L[ℂ] Lp H 2 μ))
    (σc : Ω → B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hm : ∀ a ξ,AEStronglyMeasurable (fun x => σ x a ξ) μ)
    (hmc : ∀ b ξ,AEStronglyMeasurable (fun x => σc x b ξ) μ)
    (hact : ∀ a (f : Lp H 2 μ),ρ a f =ᵐ[μ] fun x => σ x a (f x))
    (hactc : ∀ b (f : Lp H 2 μ),ρc b f =ᵐ[μ] fun x => σc x b (f x))
    (hP : NormalGNS.bicommutant ρ.range=P)
    (hPc : NormalGNS.bicommutant ρc.range=P.commutant)
    (hdiag : ∀ (s : Set Ω) (hs : MeasurableSet s),
      indicatorOperator (H:=H) μ s hs∈P ∧
      indicatorOperator (H:=H) μ s hs∈Set.centralizer (P : Set (Lp H 2 μ →L[ℂ] Lp H 2 μ)))
    (hcenter : ∀ (Z : Lp H 2 μ →L[ℂ] Lp H 2 μ),Z∈P → Z∈P.commutant →
      ∀ C : H →L[ℂ] H,Commute
        (operator μ (fun _ => C) (fun _ => aestronglyMeasurable_const)
          (Eventually.of_forall (fun _ => le_rfl))) Z)
    (Y : Lp H 2 μ →L[ℂ] Lp H 2 μ) (h : ℕ) (hh : 1≤h)
    (X : Matrix (Fin h) (Fin h) (Lp H 2 μ →L[ℂ] Lp H 2 μ)) (hX : ∀ i j,X i j∈P) :
    ‖diagonalAmplification h Y*matrixOperator h X-
      matrixOperator h X*diagonalAmplification h Y‖≤
      9368*commutatorSeminorm P Y*‖matrixOperator h X‖ := by
  obtain ⟨test,ht,hb,htP,htQ,hfd,hgd⟩ := exists_common_tests μ ρ σ hm hact
  obtain ⟨cotest,hs,hc,hsP,hsR,hcfd,hcgd⟩ := exists_common_tests μ ρc σc hmc hactc
  rw [hP] at htP hgd
  rw [hPc] at hsP hcgd
  exact uniform_commutator_in_central_model μ P
    (fun x => NormalGNS.bicommutant (σ x).range)
    (fun x => NormalGNS.bicommutant (σc x).range) hdiag test cotest ht hs hb hc
    htP hsP htQ hsR hfd hcfd hgd hcgd hcenter Y h hh X hX
end Kadison.Decomposable
end
end
end
end OAI
-- ClosedCStarOrder
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison.ClosedCStar
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem starOrderedRing (S : StarSubalgebra ℂ (H →L[ℂ] H))
    [IsClosed (S:Set (H →L[ℂ] H))] : StarOrderedRing S :=
  StarOrderedRing.of_nonneg_iff' (fun {x y} h z => (show (z : H →L[ℂ] H)+(x : H →L[ℂ] H)≤(z : H →L[ℂ] H)+(y : H →L[ℂ] H) from add_le_add_right (show (x : H →L[ℂ] H)≤(y : H →L[ℂ] H) from h) _)) (by
    intro T
    constructor
    · intro hT
      have hm : CFC.sqrt (T : H →L[ℂ] H)∈S := by
        rw [CFC.sqrt_eq_real_sqrt (T : H →L[ℂ] H) hT]
        exact cfcₙ_mem (𝕜':=ℂ) Real.sqrt T.property
      refine ⟨⟨CFC.sqrt (T : H →L[ℂ] H),hm⟩,?_⟩
      apply Subtype.ext
      change (T : H →L[ℂ] H)=star (CFC.sqrt (T : H →L[ℂ] H))*CFC.sqrt (T : H →L[ℂ] H)
      rw [(CFC.sqrt_nonneg (T : H →L[ℂ] H)).star_eq,CFC.sqrt_mul_sqrt_self (T : H →L[ℂ] H) hT]
    · rintro ⟨T,rfl⟩
      exact (star_mul_self_nonneg (T : H →L[ℂ] H)))
end Kadison.ClosedCStar
end
end
end
end OAI
-- RationalStarExtension
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology
namespace Kadison.RationalStarExtension
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
local instance : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
local instance : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
local instance : StarModule ℚ A where
  star_smul r a := by
    change star ((r:ℂ) • a)=((star r:ℚ):ℂ) • star a
    simp
local instance : StarModule ℚ B where
  star_smul r b := by
    change star ((r:ℂ) • b)=((star r:ℚ):ℂ) • star b
    simp
variable (S : StarSubalgebra ℚ A)
  (hd : DenseRange (fun a : S => (a:A)))
  (φ : S →⋆ₐ[ℚ] B) (hb : ∀ a : S,‖φ a‖≤‖(a:A)‖)
def raw : S →L[ℚ] B := φ.toAlgHom.toLinearMap.mkContinuous 1 (by
  intro a
  simpa using hb a)
def lift : A →L[ℚ] B := (raw S φ hb).extend S.toSubalgebra.toSubmodule.subtypeL
include hd in
lemma lift_subtype (a : S) : lift S φ hb (a:A)=φ a :=
  ContinuousLinearMap.extend_eq _ hd isUniformEmbedding_subtype_val.isUniformInducing a
include hd in
lemma lift_norm (a : A) : ‖lift S φ hb a‖≤‖a‖ := by
  refine hd.induction_on (p:=fun x => ‖lift S φ hb x‖≤‖x‖) a
    (isClosed_le (lift S φ hb).continuous.norm continuous_norm) ?_
  intro b
  rw [lift_subtype S hd φ hb]
  exact hb b
def realLift : A →L[ℝ] B :=
  (lift S φ hb).toLinearMap.toAddMonoidHom.toRealLinearMap (lift S φ hb).continuous
include hd hb in
theorem exists_complex_extension (hI : Complex.I • (1:A)∈S)
    (hφI : φ ⟨Complex.I • (1:A),hI⟩=Complex.I • (1:B)) :
    ∃ Φ : A →⋆ₐ[ℂ] B,(∀ a : S,Φ (a:A)=φ a) ∧ (∀ a : A,‖Φ a‖≤‖a‖) := by
  let L := realLift S φ hb
  have hsub (a : S) : L (a:A)=φ a := lift_subtype S hd φ hb a
  have hLI (a : A) : L (Complex.I • a)=Complex.I • L a := by
    refine hd.induction_on (p:=fun x => L (Complex.I • x)=Complex.I • L x) a (isClosed_eq
      (L.continuous.comp (continuous_const.smul continuous_id))
      (continuous_const.smul L.continuous)) ?_
    intro a
    let i : S := ⟨Complex.I • (1:A),hI⟩
    have he : Complex.I • (a:A)=((i*a:S):A) := by simp [i]
    rw [he,hsub,map_mul,hsub]
    change φ ⟨Complex.I • (1:A),hI⟩*φ a=Complex.I • φ a
    rw [hφI]
    simp
  have hsmul (z : ℂ) (a : A) : L (z • a)=z • L a := by
    rw [←Complex.re_add_im z,add_smul,map_add,add_smul,mul_smul,mul_smul]
    have hr (r : ℝ) (x : A) : L ((r:ℂ) • x)=(r:ℂ) • L x := by
      change L (r • x)=r • L x
      exact map_smul L r x
    rw [hr,hr,hLI]
  have hmul (a b : A) : L (a*b)=L a*L b := by
    refine hd.induction_on (p:=fun x => L (x*b)=L x*L b) a
      (isClosed_eq (L.continuous.comp (continuous_id.mul continuous_const))
        (L.continuous.mul continuous_const)) ?_
    intro a
    refine hd.induction_on (p:=fun x => L ((a:A)*x)=L (a:A)*L x) b
      (isClosed_eq (L.continuous.comp (continuous_const.mul continuous_id))
        (continuous_const.mul L.continuous)) ?_
    intro b
    change L ((a*b:S):A)=L (a:A)*L (b:A)
    rw [hsub,hsub,hsub,map_mul]
  have hstar (a : A) : L (star a)=star (L a) := by
    refine hd.induction_on (p:=fun x => L (star x)=star (L x)) a
      (isClosed_eq (L.continuous.comp continuous_star) L.continuous.star) ?_
    intro a
    change L ((star a:S):A)=star (L (a:A))
    rw [hsub,hsub,map_star]
  have hone : L (1:A)=1 := by
    change L ((1:S):A)=1
    rw [hsub,map_one]
  let Φ : A →⋆ₐ[ℂ] B :=
    { toAlgHom :=
      { toFun := L
        map_one' := hone
        map_mul' := hmul
        map_zero' := map_zero L
        map_add' := map_add L
        commutes' := by
          intro z
          change L (algebraMap ℂ A z)=algebraMap ℂ B z
          rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,hsmul,hone] }
      map_star' := hstar }
  exact ⟨Φ,hsub,lift_norm S hd φ hb⟩
end Kadison.RationalStarExtension
end
end
end
end OAI
-- CountableFieldHom
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Kadison.Decomposable
variable {Ω H A : Type} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [IsFiniteMeasure μ] [CStarAlgebra A]
local instance : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
local instance : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
local instance : StarModule ℚ A where
  star_smul r a := by
    change star ((r:ℂ) • a)=((star r:ℚ):ℂ) • star a
    simp
local instance : StarModule ℚ (H →L[ℂ] H) where
  star_smul r a := by
    change star ((r:ℂ) • a)=((star r:ℚ):ℂ) • star a
    simp
omit [TopologicalSpace.SeparableSpace H] [IsFiniteMeasure μ] in
theorem homomorphisms_ae_of_countable_relations
    (S : StarSubalgebra ℚ A) [Countable S]
    (hd : DenseRange (fun a : S => (a:A))) (hI : Complex.I • (1:A)∈S)
    (T : A → Ω → H →L[ℂ] H)
    (hb : ∀ a,∀ᵐ x ∂μ,‖T a x‖≤‖a‖)
    (ha : ∀ a b,∀ᵐ x ∂μ,T (a+b) x=T a x+T b x)
    (hm : ∀ a b,∀ᵐ x ∂μ,T (a*b) x=T a x*T b x)
    (hst : ∀ a,∀ᵐ x ∂μ,T (star a) x=star (T a x))
    (hsc : ∀ z : ℂ,∀ᵐ x ∂μ,T (z • (1:A)) x=z • (1:H →L[ℂ] H)) :
    ∀ᵐ x ∂μ,∃ Φ : A →⋆ₐ[ℂ] (H →L[ℂ] H),∀ a : S,Φ (a:A)=T (a:A) x := by
  filter_upwards [ae_all_iff.mpr (fun a : S => hb (a:A)),
    ae_all_iff.mpr (fun a : S => ae_all_iff.mpr (fun b : S => ha (a:A) (b:A))),
    ae_all_iff.mpr (fun a : S => ae_all_iff.mpr (fun b : S => hm (a:A) (b:A))),
    ae_all_iff.mpr (fun a : S => hst (a:A)),
    ae_all_iff.mpr (fun r : ℚ => hsc (r:ℂ)),hsc Complex.I] with x hx ha hm hs hc hi
  let φ : S →⋆ₐ[ℚ] (H →L[ℂ] H) :=
    { toAlgHom :=
      { toFun := fun a => T (a:A) x
        map_one' := by simpa using hc (1:ℚ)
        map_zero' := by simpa using hc (0:ℚ)
        map_add' := fun a b => ha a b
        map_mul' := fun a b => hm a b
        commutes' := by
          intro r
          change T (algebraMap ℚ A r) x=algebraMap ℚ (H →L[ℂ] H) r
          rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
          exact hc r }
      map_star' := fun a => hs a }
  obtain ⟨Φ,hΦ,hnb⟩ := RationalStarExtension.exists_complex_extension S hd φ hx hI hi
  exact ⟨Φ,hΦ⟩
end Kadison.Decomposable
end
end
end
end OAI
-- CountableStrongTests
namespace OAI
noncomputable section
section
noncomputable section
open Filter
open scoped Topology
namespace Kadison
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
theorem exists_countable_strong_contraction_tests (P : VonNeumannAlgebra H) :
    ∃ test : ℕ → H →L[ℂ] H,(∀ n,test n∈P ∧ ‖test n‖≤1) ∧
      ∀ A : H →L[ℂ] H,A∈P → ‖A‖≤1 →
        ∃ k : ℕ → ℕ,∀ ξ,Tendsto (fun n => test (k n) ξ) atTop (𝓝 (A ξ)) := by
  let v : ℕ → H := TopologicalSpace.denseSeq H
  let S : Set (ℕ → H) := {f | ∃ A : H →L[ℂ] H,A∈P ∧ ‖A‖≤1 ∧ ∀ j,f j=A (v j)}
  have hS : S.Nonempty := ⟨fun _ => 0,0,P.zero_mem,by simp,by simp⟩
  let : Nonempty S := hS.to_subtype
  let s : ℕ → S := TopologicalSpace.denseSeq S
  choose test hP hb ht using (fun n => (s n).property)
  refine ⟨test,fun n => ⟨hP n,hb n⟩,?_⟩
  intro A hA hnA
  let f : S := ⟨fun j => A (v j),A,hA,hnA,fun _ => rfl⟩
  have hd : DenseRange s := TopologicalSpace.denseRange_denseSeq S
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp (hd f)
  choose k hk using hu
  have hlim : Tendsto (fun n => s (k n)) atTop (𝓝 f) := by
    have he : (fun n => s (k n))=u := funext hk
    rwa [he]
  have hj (j : ℕ) : Tendsto (fun n => test (k n) (v j)) atTop (𝓝 (A (v j))) := by
    have hv := (continuous_apply j |>.comp continuous_subtype_val).tendsto f |>.comp hlim
    change Tendsto (fun n => (s (k n)).val j) atTop (𝓝 (A (v j))) at hv
    simpa only [ht] using hv
  exact ⟨k,strong_tendsto_of_dense_tests v (TopologicalSpace.denseRange_denseSeq H)
    (fun n => test (k n)) A (fun n => hb (k n)) hnA hj⟩
end Kadison
end
end
end
end OAI
-- CountablyGeneratedCStar
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology
namespace Kadison
lemma countable_submonoidClosure {A : Type*} [Monoid A] {s : Set A} (hs : s.Countable) :
    (Submonoid.closure s : Set A).Countable := by
  let := hs.to_subtype
  rw [Submonoid.closure_eq_mrange,MonoidHom.coe_mrange]
  exact Set.countable_range _
lemma separable_starAdjoin {A : Type*} [CStarAlgebra A] {s : Set A} (hs : s.Countable) :
    TopologicalSpace.IsSeparable (StarAlgebra.adjoin ℂ s : Set A) := by
  have hss : (s ∪ star s).Countable := hs.union (by simpa only [Set.image_star] using hs.image star)
  have hh := ((countable_submonoidClosure hss).isSeparable.span (R:=ℂ))
  have he : (StarAlgebra.adjoin ℂ s : Set A)=
      (Submodule.span ℂ (Submonoid.closure (s∪star s) : Set A) : Set A) :=
    congrArg (fun M : Submodule ℂ A => (M:Set A)) (StarAlgebra.adjoin_eq_span (R:=ℂ) s)
  rwa [he]
theorem exists_separable_cstar_bicommutant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (P : VonNeumannAlgebra H) :
    ∃ S : StarSubalgebra ℂ (H →L[ℂ] H),IsClosed (S:Set (H →L[ℂ] H)) ∧
      TopologicalSpace.SeparableSpace S ∧ S≤P.toStarSubalgebra ∧ NormalGNS.bicommutant S=P := by
  obtain ⟨test,ht,hd⟩ := exists_countable_strong_contraction_tests P
  let S := (StarAlgebra.adjoin ℂ (Set.range test)).topologicalClosure
  have hclosed : IsClosed (S:Set (H →L[ℂ] H)) := StarSubalgebra.isClosed_topologicalClosure _
  have hsep : TopologicalSpace.SeparableSpace S := by
    apply TopologicalSpace.IsSeparable.separableSpace
    exact (separable_starAdjoin (Set.countable_range test)).closure
  have hSP : S≤P.toStarSubalgebra := StarSubalgebra.topologicalClosure_minimal
    (StarAlgebra.adjoin_le (by rintro _ ⟨n,rfl⟩; exact (ht n).1)) (VonNeumannCStar.isClosed P)
  have htt (n : ℕ) : test n∈S := StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self n))
  refine ⟨S,hclosed,hsep,hSP,?_⟩
  apply SetLike.ext
  intro A
  rw [NormalGNS.mem_bicommutant]
  constructor
  · intro ha
    have hc := Set.centralizer_subset (Set.centralizer_subset hSP) ha
    change A∈Set.centralizer (Set.centralizer (P : Set (H →L[ℂ] H))) at hc
    change A∈(P : Set (H →L[ℂ] H))
    rwa [VonNeumannAlgebra.centralizer_centralizer] at hc
  · intro hA B hB
    exact (commutes_of_dense_contraction_tests P test hd B
      (fun n => hB _ (htt n)) A hA).eq.symm
end Kadison
end
end
end
end OAI
-- DenseRationalStar
namespace OAI
noncomputable section
section
noncomputable section
open scoped Topology
namespace Kadison.DenseRationalStar
variable (A : Type*) [CStarAlgebra A] [TopologicalSpace.SeparableSpace A]
local instance denseRationalStarNormedAlgebra : NormedAlgebra ℚ A :=
  NormedAlgebra.restrictScalars ℚ ℂ A
local instance denseRationalStarStarModule : StarModule ℚ A where
  star_smul r a := by
    change star ((r:ℂ) • a)=((star r:ℚ):ℂ) • star a
    simp
theorem exists_dense_countable : ∃ S : StarSubalgebra ℚ A,
    Countable S ∧ DenseRange (fun a : S => (a:A)) ∧ Complex.I • (1:A)∈S := by
  let s : Set A := Set.range (TopologicalSpace.denseSeq A) ∪ {Complex.I • (1:A)}
  have hs : s.Countable := (Set.countable_range _).union (Set.countable_singleton _)
  let S := StarAlgebra.adjoin ℚ s
  have hms : (Submonoid.closure (s∪star s) : Set A).Countable :=
    countable_submonoidClosure (hs.union (by simpa only [Set.image_star] using hs.image star))
  let M := Submonoid.closure (s∪star s)
  let : Countable M := hms.to_subtype
  have hc : (Submodule.span ℚ (M:Set A) : Set A).Countable := by
    have hr : Set.range (fun a : M => (a:A))=(M:Set A) := by ext a; simp
    have : Countable (Submodule.span ℚ (Set.range (fun a : M => (a:A)))) := inferInstance
    rw [←hr]
    exact Set.countable_coe_iff.mp inferInstance
  have he : (S:Set A)=(Submodule.span ℚ (M:Set A) : Set A) :=
    congrArg (fun N : Submodule ℚ A => (N:Set A)) (StarAlgebra.adjoin_eq_span (R:=ℚ) s)
  have hsc : Countable S := Set.countable_coe_iff.mpr (by rw [he]; exact hc)
  refine ⟨S,hsc,?_,StarAlgebra.subset_adjoin ℚ s (Or.inr (Set.mem_singleton _))⟩
  apply denseRange_subtype_val.mpr
  apply (TopologicalSpace.denseRange_denseSeq A).mono
  intro a ha
  exact StarAlgebra.subset_adjoin ℚ s (Or.inl ha)
end Kadison.DenseRationalStar
end
end
end
end OAI
-- StarHomFieldLip
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
namespace Kadison.Decomposable
variable {Ω H A : Type} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [IsFiniteMeasure μ] [CStarAlgebra A]
lemma representation_field_diff_bound
    (ρ : A →⋆ₐ[ℂ] (Lp H 2 μ →L[ℂ] Lp H 2 μ))
    (T : A → Ω → H →L[ℂ] H)
    (hm : ∀ a ξ,AEStronglyMeasurable (fun x => T a x ξ) μ)
    (hb : ∀ a,∀ᵐ x ∂μ,‖T a x‖≤‖a‖)
    (he : ∀ a,ρ a=operator μ (T a) (hm a) (hb a)) (a b : A) :
    ∀ᵐ x ∂μ,‖T a x-T b x‖≤‖a-b‖ := by
  apply (operator_norm_le_iff_ae μ (fun x => T a x-T b x)
    (sub_measurable μ _ _ (hm a) (hm b)) (sub_bound μ _ _ (hb a) (hb b))
    (norm_nonneg (a-b))).mp
  rw [←operator_sub μ _ _ (hm a) (hm b) (hb a) (hb b),←he a,←he b,←map_sub]
  exact NonUnitalStarAlgHom.norm_apply_le ρ (a-b)
end Kadison.Decomposable
end
end
end
end OAI
-- StarHomFieldRaw
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Kadison.Decomposable
variable {Ω H A : Type} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [IsFiniteMeasure μ]
  [CStarAlgebra A]
theorem exists_starHom_fields
    (ρ : A →⋆ₐ[ℂ] (Lp H 2 μ →L[ℂ] Lp H 2 μ))
    (hcomm : ∀ a (s : Set Ω) (hs : MeasurableSet s),
      Commute (ρ a) (indicatorOperator (H:=H) μ s hs)) :
    ∃ (T : A → Ω → H →L[ℂ] H)
      (hm : ∀ a ξ,AEStronglyMeasurable (fun x => T a x ξ) μ)
      (hb : ∀ a,∀ᵐ x ∂μ,‖T a x‖≤‖a‖),
      (∀ a,ρ a=operator μ (T a) (hm a) (hb a)) ∧
      (∀ a b,∀ᵐ x ∂μ,T (a+b) x=T a x+T b x) ∧
      (∀ a b,∀ᵐ x ∂μ,T (a*b) x=T a x*T b x) ∧
      (∀ a,∀ᵐ x ∂μ,T (star a) x=star (T a x)) ∧
      (∀ z : ℂ,∀ᵐ x ∂μ,T (z • (1:A)) x=z • (1:H →L[ℂ] H)) := by
  choose T hm hbn he using fun a => exists_field_of_commutes_indicator μ (ρ a) (hcomm a)
  have hb : ∀ a,∀ᵐ x ∂μ,‖T a x‖≤‖a‖ := fun a =>
    (hbn a).mono (fun _ hx => hx.trans (NonUnitalStarAlgHom.norm_apply_le ρ a))
  have he' (a : A) : ρ a=operator μ (T a) (hm a) (hb a) := by
    apply operator_eq_of_ae_apply
    intro f
    rw [he a]
    exact operator_ae μ (T a) (hm a) (hbn a) f
  refine ⟨T,hm,hb,he',?_,?_,?_,?_⟩
  · intro a b
    apply field_eq_ae_of_operator_eq μ (T (a+b)) (fun x => T a x+T b x)
      (hm (a+b)) (add_measurable μ _ _ (hm a) (hm b)) (hb (a+b))
      (add_field_bound μ _ _ (hb a) (hb b))
    rw [operator_add μ _ _ (hm a) (hm b) (hb a) (hb b),←he',←he',←he',map_add]
  · intro a b
    apply field_eq_ae_of_operator_eq μ (T (a*b)) (fun x => T a x*T b x)
      (hm (a*b)) (mul_measurable μ _ _ (hm a) (hm b)) (hb (a*b))
      (mul_bound μ _ _ (norm_nonneg a) (hb a) (hb b))
    rw [←operator_mul μ _ _ (hm a) (hm b) (norm_nonneg a) (hb a) (hb b),
      ←he',←he',←he',map_mul]
  · intro a
    exact adjoint_ae μ (T a) (T (star a)) (hm a) (hm (star a)) (hb a) (hb (star a))
      (by rw [←he',←he',map_star]; rfl)
  · intro z
    have hc : (z • (1 : Lp H 2 μ →L[ℂ] Lp H 2 μ))=
        operator μ (fun _ => z • (1:H →L[ℂ] H))
          (fun _ => aestronglyMeasurable_const) (Eventually.of_forall (fun _ => le_rfl)) := by
      apply operator_eq_of_ae_apply
      intro f
      exact Lp.coeFn_smul z f
    apply field_eq_ae_of_operator_eq μ (T (z • (1:A))) (fun _ => z • (1:H →L[ℂ] H))
      (hm _) (fun _ => aestronglyMeasurable_const) (hb _)
      (Eventually.of_forall (fun _ => le_rfl))
    rw [←he',←hc,map_smul,map_one]
end Kadison.Decomposable
end
end
end
end OAI
-- PointwiseStarHom
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology CStarAlgebra
namespace Kadison.Decomposable
variable {Ω H A : Type} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [IsFiniteMeasure μ] [NeZero μ]
  [CStarAlgebra A] [TopologicalSpace.SeparableSpace A]
local instance pointwiseStarHomNormedAlgebra : NormedAlgebra ℚ A :=
  NormedAlgebra.restrictScalars ℚ ℂ A
local instance pointwiseStarHomStarModule : StarModule ℚ A where
  star_smul r a := by
    change star ((r:ℂ) • a)=((star r:ℚ):ℂ) • star a
    simp
theorem exists_pointwise_starHom
    (ρ : A →⋆ₐ[ℂ] (Lp H 2 μ →L[ℂ] Lp H 2 μ))
    (hcomm : ∀ a (s : Set Ω) (hs : MeasurableSet s),
      Commute (ρ a) (indicatorOperator (H:=H) μ s hs)) :
    ∃ σ : Ω → A →⋆ₐ[ℂ] (H →L[ℂ] H),
      (∀ a ξ,AEStronglyMeasurable (fun x => σ x a ξ) μ) ∧
      (∀ a (f : Lp H 2 μ),ρ a f =ᵐ[μ] fun x => σ x a (f x)) := by
  classical
  obtain ⟨T,hm,hb,he,ha,hmu,hst,hsc⟩ := exists_starHom_fields μ ρ hcomm
  obtain ⟨S,hcount,hd,hI⟩ := DenseRationalStar.exists_dense_countable A
  let : Countable S := hcount
  have hg := homomorphisms_ae_of_countable_relations μ S hd hI T hb ha hmu hst hsc
  obtain ⟨x₀,hx₀⟩ := hg.exists
  obtain ⟨Φ₀,hΦ₀⟩ := hx₀
  have hex (x : Ω) : ∃ Φ : A →⋆ₐ[ℂ] (H →L[ℂ] H),
      (∃ Ψ : A →⋆ₐ[ℂ] (H →L[ℂ] H),∀ a : S,Ψ (a:A)=T (a:A) x) →
        ∀ a : S,Φ (a:A)=T (a:A) x := by
    by_cases hx : ∃ Ψ : A →⋆ₐ[ℂ] (H →L[ℂ] H),∀ a : S,Ψ (a:A)=T (a:A) x
    · obtain ⟨Ψ,hΨ⟩ := hx
      exact ⟨Ψ,fun _ => hΨ⟩
    · exact ⟨Φ₀,fun h => (hx h).elim⟩
  choose σ hσ using hex
  have hσg : ∀ᵐ x ∂μ,∀ a : S,σ x (a:A)=T (a:A) x :=
    hg.mono (fun x hx => hσ x hx)
  have hσae (a : A) : (fun x => σ x a)=ᵐ[μ]T a := by
    obtain ⟨s,hs,hl⟩ := mem_closure_iff_seq_limit.mp (hd a)
    choose b hbs using hs
    have hbl : Tendsto (fun n => (b n:A)) atTop (𝓝 a) := by
      have heq : (fun n => (b n:A))=s := funext hbs
      rwa [heq]
    filter_upwards [hσg,ae_all_iff.mpr (fun n =>
      representation_field_diff_bound μ ρ T hm hb he (b n:A) a)] with x hx hxb
    have ht : Tendsto (fun n => T (b n:A) x) atTop (𝓝 (T a x)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      exact squeeze_zero (fun _ => norm_nonneg _) hxb
        (by simpa using (hbl.sub_const a).norm)
    have hc : Continuous (σ x : A → (H →L[ℂ] H)) :=
      map_continuous (σ x)
    have hlim := (hc.tendsto a).comp hbl
    have heq : (fun n => σ x (b n:A))=(fun n => T (b n:A) x) := funext (fun n => hx (b n))
    change Tendsto (fun n => σ x (b n:A)) atTop (𝓝 (σ x a)) at hlim
    rw [heq] at hlim
    exact tendsto_nhds_unique hlim ht
  refine ⟨σ,?_,?_⟩
  · intro a ξ
    apply (hm a ξ).congr
    filter_upwards [hσae a] with x hx
    exact congrArg (fun U : H →L[ℂ] H => U ξ) hx.symm
  · intro a f
    rw [he a]
    filter_upwards [operator_ae μ (T a) (hm a) (hb a) f,hσae a] with x hx hs
    rw [hx,hs]
end Kadison.Decomposable
end
end
end
end OAI
-- CentralSpectralModel
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Kadison.Decomposable
variable {Ω H : Type} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [IsFiniteMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp H 2 μ)]
theorem uniform_commutator_in_central_spectral_model_nonzero [htx : Fact TracedEstimate] [NeZero μ]
    (P : VonNeumannAlgebra (Lp H 2 μ))
    (hdiag : ∀ (s : Set Ω) (hs : MeasurableSet s),
      indicatorOperator (H:=H) μ s hs∈P ∧
      indicatorOperator (H:=H) μ s hs∈Set.centralizer (P : Set (Lp H 2 μ →L[ℂ] Lp H 2 μ)))
    (hcenter : ∀ (Z : Lp H 2 μ →L[ℂ] Lp H 2 μ),Z∈P → Z∈P.commutant →
      ∀ C : H →L[ℂ] H,Commute
        (operator μ (fun _ => C) (fun _ => aestronglyMeasurable_const)
          (Eventually.of_forall (fun _ => le_rfl))) Z)
    (Y : Lp H 2 μ →L[ℂ] Lp H 2 μ) (h : ℕ) (hh : 1≤h)
    (X : Matrix (Fin h) (Fin h) (Lp H 2 μ →L[ℂ] Lp H 2 μ)) (hX : ∀ i j,X i j∈P) :
    ‖diagonalAmplification h Y*matrixOperator h X-
      matrixOperator h X*diagonalAmplification h Y‖≤
      9368*commutatorSeminorm P Y*‖matrixOperator h X‖ := by
  obtain ⟨S,hclosedS,hsepS,hSP,hSS⟩ := exists_separable_cstar_bicommutant P
  obtain ⟨T,hclosedT,hsepT,hTP,hTT⟩ := exists_separable_cstar_bicommutant P.commutant
  let : IsClosed (S:Set (Lp H 2 μ →L[ℂ] Lp H 2 μ)) := hclosedS
  let : IsClosed (T:Set (Lp H 2 μ →L[ℂ] Lp H 2 μ)) := hclosedT
  let : CStarAlgebra S := StarSubalgebra.cstarAlgebra S
  let : CStarAlgebra T := StarSubalgebra.cstarAlgebra T
  let : StarOrderedRing S := ClosedCStar.starOrderedRing S
  let : StarOrderedRing T := ClosedCStar.starOrderedRing T
  let : TopologicalSpace.SeparableSpace S := hsepS
  let : TopologicalSpace.SeparableSpace T := hsepT
  obtain ⟨σ,hm,hact⟩ := exists_pointwise_starHom μ S.subtype (by
    intro a s hs
    exact (hdiag s hs).2 a (hSP a.property))
  obtain ⟨σc,hmc,hactc⟩ := exists_pointwise_starHom μ T.subtype (by
    intro a s hs
    exact (VonNeumannAlgebra.mem_commutant_iff.mp (hTP a.property) _ (hdiag s hs).1).symm)
  have hrS : S.subtype.range=S := by
    ext a
    constructor
    · rintro ⟨b,rfl⟩
      exact b.property
    · intro ha
      exact ⟨⟨a,ha⟩,rfl⟩
  have hrT : T.subtype.range=T := by
    ext a
    constructor
    · rintro ⟨b,rfl⟩
      exact b.property
    · intro ha
      exact ⟨⟨a,ha⟩,rfl⟩
  exact uniform_commutator_in_representation_model μ P S.subtype σ T.subtype σc
    hm hmc hact hactc (by rwa [hrS]) (by rwa [hrT]) hdiag hcenter Y h hh X hX
theorem uniform_commutator_in_central_spectral_model [htx : Fact TracedEstimate]
    (P : VonNeumannAlgebra (Lp H 2 μ))
    (hdiag : ∀ (s : Set Ω) (hs : MeasurableSet s),
      indicatorOperator (H:=H) μ s hs∈P ∧
      indicatorOperator (H:=H) μ s hs∈Set.centralizer (P : Set (Lp H 2 μ →L[ℂ] Lp H 2 μ)))
    (hcenter : ∀ (Z : Lp H 2 μ →L[ℂ] Lp H 2 μ),Z∈P → Z∈P.commutant →
      ∀ C : H →L[ℂ] H,Commute
        (operator μ (fun _ => C) (fun _ => aestronglyMeasurable_const)
          (Eventually.of_forall (fun _ => le_rfl))) Z)
    (Y : Lp H 2 μ →L[ℂ] Lp H 2 μ) (h : ℕ) (hh : 1≤h)
    (X : Matrix (Fin h) (Fin h) (Lp H 2 μ →L[ℂ] Lp H 2 μ)) (hX : ∀ i j,X i j∈P) :
    ‖diagonalAmplification h Y*matrixOperator h X-
      matrixOperator h X*diagonalAmplification h Y‖≤
      9368*commutatorSeminorm P Y*‖matrixOperator h X‖ := by
  by_cases hz : μ=0
  · have hY : Y=0 := by
      apply ContinuousLinearMap.ext
      intro f
      apply Lp.ext
      simp only [hz,MeasureTheory.ae_zero]
      exact Filter.eventually_bot
    have hd : diagonalAmplification h Y=0 := by
      ext f i
      simp [hY,diagonalAmplification_apply]
    rw [hd,zero_mul,mul_zero,sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (commutatorSeminorm_nonneg P Y)) (norm_nonneg _)
  · let : NeZero μ := ⟨hz⟩
    exact uniform_commutator_in_central_spectral_model_nonzero μ P hdiag hcenter Y h hh X hX
end Kadison.Decomposable
end
end
end
end OAI
-- UnitaryBoundTransfer
namespace OAI
noncomputable section
section
noncomputable section
namespace Kadison.UnitaryTransport
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
theorem bound_of_conjugate_bound (U : H ≃ₗᵢ[ℂ] K) (M : VonNeumannAlgebra H)
    (Y : H →L[ℂ] H) (h : ℕ) (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H)) (c : ℝ)
    (hb : ‖diagonalAmplification h (U.conjStarAlgEquiv Y)*
      matrixOperator h (fun i j => U.conjStarAlgEquiv (X i j))-
      matrixOperator h (fun i j => U.conjStarAlgEquiv (X i j))*
      diagonalAmplification h (U.conjStarAlgEquiv Y)‖≤
      c*commutatorSeminorm (algebra U M) (U.conjStarAlgEquiv Y)*
      ‖matrixOperator h (fun i j => U.conjStarAlgEquiv (X i j))‖) :
    ‖diagonalAmplification h Y*matrixOperator h X-matrixOperator h X*diagonalAmplification h Y‖≤
      c*commutatorSeminorm M Y*‖matrixOperator h X‖ := by
  simpa only [matrix_commutator_norm,seminorm,matrix_norm] using hb
end Kadison.UnitaryTransport
end
end
end
end OAI
-- StableModelBound
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexOrder
namespace Kadison.CentralSpectral
open CyclicSpectral Decomposable InfiniteAmplification
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (μ : Measure (Spectrum M))
variable (U : Space ℕ H ≃ₗᵢ[ℂ] Lp (Space ℕ ℂ) 2 μ)
variable (hU : ∀ (a : CentralCorner.center M) (v : Space ℕ H),
  U (map (a : H →L[ℂ] H) v)=scalarVectorMultiplier μ (gelfandStarTransform _ a) (U v))
variable (hind : ∀ (s : Set (Spectrum M)) (hs : MeasurableSet s),
  ∃ a : CentralCorner.center M,
    scalarMultiplier μ (gelfandStarTransform _ a)=indicatorOperator μ s hs)
include hU hind
lemma stable_model_indicators [IsFiniteMeasure μ] (s : Set (Spectrum M)) (hs : MeasurableSet s) :
    indicatorOperator (H:=Space ℕ ℂ) μ s hs∈UnitaryTransport.algebra U (algebra M) ∧
    indicatorOperator (H:=Space ℕ ℂ) μ s hs∈Set.centralizer
      (UnitaryTransport.algebra U (algebra M) : Set _) :=
  (CentralCorner.mem_center _ _).mp (central_indicators M μ U hU hind s hs)
omit hind in
lemma stable_model_center [IsFiniteMeasure μ] (Z : Lp (Space ℕ ℂ) 2 μ →L[ℂ] Lp (Space ℕ ℂ) 2 μ)
    (hZ : Z∈UnitaryTransport.algebra U (algebra M))
    (hZc : Z∈(UnitaryTransport.algebra U (algebra M)).commutant)
    (C : Space ℕ ℂ →L[ℂ] Space ℕ ℂ) :
    Commute (operator μ (fun _ => C) (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall (fun _ => le_rfl))) Z :=
  center_commutes_constant M μ U hU Z ⟨hZ,hZc⟩ C
variable [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace (Lp (Space ℕ ℂ) 2 μ)]
lemma stable_model_bound [htx : Fact TracedEstimate] (Y : Space ℕ H →L[ℂ] Space ℕ H)
    (h : ℕ) (hh : 1≤h) (X : Matrix (Fin h) (Fin h) (Space ℕ H →L[ℂ] Space ℕ H))
    (hX : ∀ i j,X i j∈algebra M) :
    ‖diagonalAmplification h Y*matrixOperator h X-matrixOperator h X*diagonalAmplification h Y‖≤
      9368*commutatorSeminorm (algebra M) Y*‖matrixOperator h X‖ := by
  let : TopologicalSpace.SeparableSpace (Space ℕ ℂ) := separable_space
  apply UnitaryTransport.bound_of_conjugate_bound U (algebra M) Y h X 9368
  exact uniform_commutator_in_central_spectral_model μ (UnitaryTransport.algebra U (algebra M))
    (stable_model_indicators M μ U hU hind) (stable_model_center M μ U hU)
    (U.conjStarAlgEquiv Y) h hh (fun i j => U.conjStarAlgEquiv (X i j))
    (fun i j => (UnitaryTransport.mem_algebra U (algebra M) _).mpr (hX i j))
end Kadison.CentralSpectral
end
end
end
end OAI
-- StableUniversalAssembly
namespace OAI
noncomputable section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexOrder
namespace Kadison.CentralSpectral
open CyclicSpectral Decomposable InfiniteAmplification
theorem separable_uniform_bound [htx : Fact TracedEstimate] : SeparableTest.SeparableBound.{0} 9368 := by
  intro H _ _ _ _ M Y h hh X hX
  obtain ⟨μ,hμ,U,hU,hind,hsep⟩ := exists_stable_center_spectral_model M
  let : IsFiniteMeasure μ := hμ
  let : TopologicalSpace.SeparableSpace (Space ℕ ℂ) := separable_space
  let : TopologicalSpace.SeparableSpace (Lp (Space ℕ ℂ) 2 μ) := hsep
  apply bound_of_stable_bound M Y h X hX (by norm_num)
  exact stable_model_bound M μ U hU hind (map Y) h hh (fun i j => map (ι:=ℕ) (X i j))
    (fun i j => map_mem_algebra M _ (hX i j))
theorem universal_bound [htx : Fact TracedEstimate] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : VonNeumannAlgebra H) (Y : H →L[ℂ] H)
    (h : ℕ) (hh : 1≤h) (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H))
    (hX : ∀ i j,X i j∈P) :
    ‖diagonalAmplification h Y*matrixOperator h X-matrixOperator h X*diagonalAmplification h Y‖≤
      9368*commutatorSeminorm P Y*‖matrixOperator h X‖ :=
  SeparableTest.bound_of_small_separable_bound P Y h hh X hX (by norm_num) separable_uniform_bound
end Kadison.CentralSpectral
end
end
end
end OAI
-- UniformCommutantApproximation
namespace OAI
noncomputable section
noncomputable section
namespace Kadison
open OperatorAmplification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem uniform_commutant_approximation [htx : Fact TracedEstimate] (M : VonNeumannAlgebra H) (G : H →L[ℂ] H) :
    ∃ T : H →L[ℂ] H, T∈M.commutant ∧
      ‖G-T‖≤9368*commutatorSeminorm M G := by
  apply WOTDistance.exists_commutant_approximation M G
    (mul_nonneg (by norm_num) (commutatorSeminorm_nonneg M G))
  intro n T hT
  cases n with
  | zero =>
    have hT0 : T=0 := Subsingleton.elim _ _
    simp [hT0]
  | succ n =>
    have he : matrixOperator (n+1) (entry (Fin (n+1)) T)=T := by
      ext x i
      exact (matrixOperator_apply (n+1) (entry (Fin (n+1)) T) x i).trans
        (apply_eq_sum_entries (Fin (n+1)) T x i).symm
    have hd : diagonal (H:=H) (Fin (n+1)) G=diagonalAmplification (n+1) G := rfl
    rw [hd]
    simpa only [he] using
      CentralSpectral.universal_bound M G (n+1) (Nat.succ_pos n) (entry (Fin (n+1)) T) hT
end Kadison
end
end
end OAI
open OAI.Kadison
theorem OMA.solution : OMA.R_mo_51680_R2.H2 := by
  intro ht
  letI : Fact TracedEstimate := ⟨@ht⟩
  intro H _ _ _ M Y
  exact uniform_commutant_approximation M Y
