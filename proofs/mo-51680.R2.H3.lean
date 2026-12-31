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
-- Cocycle
namespace OAI
/-! Cocycle algebra in an arbitrary ring, specializing to bounded complex Hilbert-space operators. -/
namespace Dixmier
section Ring
variable {G R : Type*} [Group G] [Ring R]
def conjugate (U : G →* R) (g : G) (T : R) : R := U g * T * U g⁻¹
def coboundary (U : G →* R) (T : R) (g : G) : R := T - conjugate U g T
end Ring
end Dixmier
end OAI
-- KernelEnergy
namespace OAI
/-! Positive rank-one kernel energy. Matrices are represented by their entries
with the unnormalized Hilbert–Schmidt (Euclidean coefficient) norm. -/
noncomputable section
namespace Dixmier
open scoped Classical
open Finset
open scoped ComplexConjugate
variable {K I G : Type*} [Fintype K] [Fintype I]
def rankOneCoefficients (v : EuclideanSpace ℂ K) : EuclideanSpace ℂ (K × K) :=
  WithLp.toLp 2 (fun p => v p.1 * conj (v p.2))
omit [Fintype K] in
@[simp] theorem rankOneCoefficients_apply (v : EuclideanSpace ℂ K) (a b : K) :
    rankOneCoefficients v (a, b) = v a * conj (v b) := rfl
theorem rankOne_inner (v w : EuclideanSpace ℂ K) :
    inner ℂ (rankOneCoefficients v) (rankOneCoefficients w) =
      inner ℂ v w * conj (inner ℂ v w) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    rankOneCoefficients, map_sum, map_mul]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [← Complex.star_def, star_mul, star_star]
  ring
theorem rankOne_inner_re (v w : EuclideanSpace ℂ K) :
    (inner ℂ (rankOneCoefficients v) (rankOneCoefficients w)).re = ‖inner ℂ v w‖^2 := by
  rw [rankOne_inner, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_eq_norm_sq _
theorem rankOne_norm_sq (v : EuclideanSpace ℂ K) (hv : ‖v‖ = 1) :
    ‖rankOneCoefficients v‖^2 = 1 := by
  rw [← @inner_self_eq_norm_sq ℂ]
  change (inner ℂ (rankOneCoefficients v) (rankOneCoefficients v)).re = 1
  rw [rankOne_inner_re, inner_self_eq_norm_sq_to_K, hv]
  norm_num
/-- Collision blocks are sums of the rank-one matrices with that label value. -/
def kernelCoefficients (v : I → EuclideanSpace ℂ K) (s : I → G) (g : G) :
    EuclideanSpace ℂ (K × K) :=
  ∑ i ∈ (Finset.univ.filter fun i => s i = g), rankOneCoefficients (v i)
omit [Fintype I] in
/-- Positivity of every pairwise Hilbert–Schmidt inner product makes each
block’s energy at least the number of its unit rank-one summands. -/
theorem rankOne_sum_energy (v : I → EuclideanSpace ℂ K) (hv : ∀ i, ‖v i‖ = 1)
    (J : Finset I) : (J.card : ℝ) ≤ ‖∑ i ∈ J, rankOneCoefficients (v i)‖^2 := by
  rw [← @inner_self_eq_norm_sq ℂ]
  simp only [sum_inner, inner_sum, map_sum]
  calc
    (J.card : ℝ) = ∑ i ∈ J, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ J, ∑ j ∈ J, (inner ℂ (rankOneCoefficients (v j)) (rankOneCoefficients (v i))).re := by
      apply Finset.sum_le_sum
      intro i hi
      have he : (inner ℂ (rankOneCoefficients (v i)) (rankOneCoefficients (v i))).re = 1 := by
        change RCLike.re (inner ℂ (rankOneCoefficients (v i)) (rankOneCoefficients (v i))) = 1
        rw [inner_self_eq_norm_sq, rankOne_norm_sq _ (hv i)]
      rw [← he]
      apply Finset.single_le_sum (f := fun j => (inner ℂ (rankOneCoefficients (v j)) (rankOneCoefficients (v i))).re) _ hi
      intro j hj
      rw [rankOne_inner_re]
      positivity
def coefficientMatrix (W : EuclideanSpace ℂ (K × K)) : Matrix K K ℂ :=
  fun a b => W (a,b)
/-- The coefficient norm is the unnormalized trace definition of
Hilbert–Schmidt squared norm. -/
theorem coefficient_norm_sq_eq_trace (W : EuclideanSpace ℂ (K × K)) :
    ‖W‖^2 = (Matrix.trace (Matrix.conjTranspose (coefficientMatrix W) * coefficientMatrix W)).re := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    coefficientMatrix, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, Fintype.sum_prod_type]
  simp only [← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_comm (f := fun (a b : K) => ‖W (a,b)‖^2)
omit [Fintype K] in
theorem kernelCoefficients_offsupport (v : I → EuclideanSpace ℂ K) (s : I → G)
    {g : G} (hg : g ∉ Finset.univ.image s) : kernelCoefficients v s g = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i hi
  exact (hg (Finset.mem_image.mpr ⟨i, mem_univ _, (mem_filter.mp hi).2⟩)).elim
theorem kernel_energy_summable (v : I → EuclideanSpace ℂ K) (s : I → G) :
    Summable (fun g => ‖kernelCoefficients v s g‖^2) := by
  classical
  apply summable_of_ne_finset_zero (s := Finset.univ.image s)
  intro g hg
  simp [kernelCoefficients_offsupport v s hg]
/-- The kernel-energy lower bound preserves every colliding product label. -/
theorem kernel_energy_ge_card (v : I → EuclideanSpace ℂ K) (hv : ∀ i, ‖v i‖ = 1)
    (s : I → G) : (Fintype.card I : ℝ) ≤ ∑' g, ‖kernelCoefficients v s g‖^2 := by
  classical
  rw [tsum_eq_sum (s := Finset.univ.image s) (fun g hg => by
    simp [kernelCoefficients_offsupport v s hg])]
  have hc := congrArg (fun n : ℕ => (n : ℝ)) (Finset.card_eq_sum_card_image s Finset.univ)
  simp only [Finset.card_univ, Nat.cast_sum] at hc
  calc
    (Fintype.card I : ℝ) = ∑ g ∈ Finset.univ.image s, ((Finset.univ.filter fun i => s i = g).card : ℝ) := hc
    _ ≤ ∑ g ∈ Finset.univ.image s, ‖kernelCoefficients v s g‖^2 := by
      apply Finset.sum_le_sum
      intro g hg
      exact rankOne_sum_energy v hv _
end Dixmier
end
end OAI
-- KernelObstruction
namespace OAI
/-! Coordinate maps and the invariant-kernel obstruction.
The Hilbert space is the lp space with finite Euclidean fibres. -/
noncomputable section
namespace Dixmier
namespace KernelObstruction
open scoped ComplexConjugate
open Finset
variable {G K : Type*} [Fintype K]
local instance : DecidableEq G := Classical.decEq G
local instance : DecidableEq K := Classical.decEq K
abbrev Fibre (K : Type*) [Fintype K] := EuclideanSpace ℂ K
abbrev Space (G K : Type*) [Fintype K] := lp (fun _ : G => Fibre K) 2
abbrev Op (G K : Type*) [Fintype K] := Space G K →L[ℂ] Space G K
def inclusion (x : G) : Fibre K →L[ℂ] Space G K :=
  lp.singleContinuousLinearMap ℂ (fun _ : G => Fibre K) 2 x
def evaluation (x : G) : Space G K →L[ℂ] Fibre K :=
  lp.evalCLM ℂ (fun _ : G => Fibre K) 2 x
@[simp] theorem inclusion_apply (x : G) (v : Fibre K) :
    inclusion x v = lp.single 2 x v := rfl
@[simp] theorem evaluation_apply (x : G) (ξ : Space G K) :
    evaluation x ξ = ξ x := rfl
@[simp] theorem inclusion_norm (x : G) (v : Fibre K) : ‖inclusion x v‖ = ‖v‖ :=
  lp.norm_single (p := 2) (E := fun _ : G => Fibre K) (by norm_num) x v
theorem inclusion_opNorm_le (x : G) : ‖inclusion (K := K) x‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simp
theorem evaluation_opNorm_le (x : G) : ‖evaluation (K := K) x‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro ξ
  simpa using lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) ξ x
@[simp] theorem inclusion_adjoint (x : G) :
    (inclusion (K := K) x).adjoint = evaluation x := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (lp.single 2 x v) ξ = inner ℂ v (ξ x)
  exact lp.inner_single_left (𝕜 := ℂ) (G := fun _ : G => Fibre K) x v ξ
@[simp] theorem evaluation_inclusion (x : G) :
    (evaluation (K := K) x).comp (inclusion x) = ContinuousLinearMap.id ℂ (Fibre K) := by
  ext v a
  simp
def block (F : Op G K) (x y : G) : Fibre K →L[ℂ] Fibre K :=
  (evaluation x).comp (F.comp (inclusion y))
def row (F : Op G K) (x : G) : Space G K →L[ℂ] Fibre K :=
  (evaluation x).comp F
def col (F : Op G K) (y : G) : Fibre K →L[ℂ] Space G K :=
  F.comp (inclusion y)
def coefficients (B : Fibre K →L[ℂ] Fibre K) : EuclideanSpace ℂ (K × K) :=
  WithLp.toLp 2 (fun ab => (B (EuclideanSpace.basisFun K ℂ ab.2)) ab.1)
@[simp] theorem coefficients_apply (B : Fibre K →L[ℂ] Fibre K) (a b : K) :
    coefficients B (a,b) = (B (EuclideanSpace.basisFun K ℂ b)) a := rfl
theorem coefficients_norm_sq (B : Fibre K →L[ℂ] Fibre K) :
    ‖coefficients B‖^2 = ∑ b : K, ‖B (EuclideanSpace.basisFun K ℂ b)‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, coefficients_apply]
  exact Finset.sum_comm
theorem space_norm_sq (ξ : Space G K) : ‖ξ‖^2 = ∑' x, ‖ξ x‖^2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ξ
theorem space_summable (ξ : Space G K) : Summable (fun x => ‖ξ x‖^2) := by
  simpa using (lp.memℓp ξ).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
theorem column_summable (L : Fibre K →L[ℂ] Space G K) :
    Summable (fun x => ‖coefficients ((evaluation x).comp L)‖^2) := by
  simp_rw [coefficients_norm_sq]
  exact summable_sum (fun b _ => space_summable (L (EuclideanSpace.basisFun K ℂ b)))
theorem column_energy (L : Fibre K →L[ℂ] Space G K) :
    ∑' x, ‖coefficients ((evaluation x).comp L)‖^2 =
      ∑ b : K, ‖L (EuclideanSpace.basisFun K ℂ b)‖^2 := by
  simp_rw [coefficients_norm_sq]
  rw [Summable.tsum_finsetSum]
  · apply Finset.sum_congr rfl
    intro b hb
    exact (space_norm_sq _).symm
  · intro b hb
    exact space_summable _
theorem column_energy_le (L : Fibre K →L[ℂ] Space G K) :
    ∑' x, ‖coefficients ((evaluation x).comp L)‖^2 ≤
      (Fintype.card K : ℝ) * ‖L‖^2 := by
  rw [column_energy]
  calc
    _ ≤ ∑ b : K, ‖L‖^2 := by
      apply Finset.sum_le_sum
      intro b hb
      have h := L.le_opNorm (EuclideanSpace.basisFun K ℂ b)
      simp only [(EuclideanSpace.basisFun K ℂ).norm_eq_one, mul_one] at h
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by simp [nsmul_eq_mul]
theorem coefficients_adjoint_apply (B : Fibre K →L[ℂ] Fibre K) (a b : K) :
    coefficients B.adjoint (a,b) = conj (coefficients B (b,a)) := by
  simp only [coefficients_apply]
  rw [← EuclideanSpace.basisFun_inner, ← EuclideanSpace.basisFun_inner]
  rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
theorem coefficients_adjoint_norm (B : Fibre K →L[ℂ] Fibre K) :
    ‖coefficients B.adjoint‖ = ‖coefficients B‖ := by
  have h : ‖coefficients B.adjoint‖^2 = ‖coefficients B‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      coefficients_adjoint_apply, RCLike.norm_conj]
    exact Finset.sum_comm
  nlinarith [norm_nonneg (coefficients B.adjoint), norm_nonneg (coefficients B)]
theorem row_block_norm (R : Space G K →L[ℂ] Fibre K) (x : G) :
    ‖coefficients (R.comp (inclusion x))‖ =
      ‖coefficients ((evaluation x).comp R.adjoint)‖ := by
  rw [← coefficients_adjoint_norm (R.comp (inclusion x)),
    ContinuousLinearMap.adjoint_comp, inclusion_adjoint]
theorem row_summable (R : Space G K →L[ℂ] Fibre K) :
    Summable (fun x => ‖coefficients (R.comp (inclusion x))‖^2) := by
  simp_rw [row_block_norm]
  exact column_summable R.adjoint
theorem row_energy_le (R : Space G K →L[ℂ] Fibre K) :
    ∑' x, ‖coefficients (R.comp (inclusion x))‖^2 ≤
      (Fintype.card K : ℝ) * ‖R‖^2 := by
  simp_rw [row_block_norm]
  simpa only [ContinuousLinearMap.adjoint.norm_map] using column_energy_le R.adjoint
variable [Group G]
def reindex (e : G ≃ G) (ξ : Space G K) : Space G K :=
  ⟨fun x => ξ (e x), memℓp_gen (((lp.memℓp ξ).summable (by norm_num)).comp_injective e.injective)⟩
omit [Group G] in
theorem reindex_norm (e : G ≃ G) (ξ : Space G K) : ‖reindex e ξ‖ = ‖ξ‖ := by
  have h : ‖reindex e ξ‖^2 = ‖ξ‖^2 := by
    rw [space_norm_sq, space_norm_sq]
    exact e.tsum_eq (fun x => ‖ξ x‖^2)
  nlinarith [norm_nonneg (reindex e ξ), norm_nonneg ξ]
def reindexIsometry (e : G ≃ G) : Space G K →ₗᵢ[ℂ] Space G K where
  toFun := reindex e
  map_add' ξ η := by ext x a; rfl
  map_smul' z ξ := by ext x a; rfl
  norm_map' := reindex_norm e
/-- The fibre-valued left regular representation. -/
def translation : G →* Op G K where
  toFun g := (reindexIsometry (K := K) (Equiv.mulLeft g⁻¹)).toContinuousLinearMap
  map_one' := by ext ξ x a; simp [reindexIsometry, reindex]
  map_mul' g h := by ext ξ x a; simp [reindexIsometry, reindex]
@[simp] theorem translation_apply (g : G) (ξ : Space G K) (x : G) :
    translation g ξ x = ξ (g⁻¹ * x) := rfl
@[simp] theorem translation_inclusion (g y : G) (v : Fibre K) :
    translation g (inclusion y v) = inclusion (g*y) v := by
  ext x a
  simp only [translation_apply, inclusion_apply, lp.single_apply]
  by_cases h : x = g*y
  · subst x
    simp
  · have h' : g⁻¹*x ≠ y := by intro he; apply h; rw [← he]; simp
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
def Commutant : Set (Op G K) := {F | ∀ g, Commute F (translation g)}
theorem block_invariant {F : Op G K} (hF : F ∈ Commutant) (g x y : G) :
    block F (g*x) (g*y) = block F x y := by
  ext v a
  have h := congrArg (fun B : Op G K => B (inclusion y v) (g*x)) (hF g).eq
  simp only [mul_apply_eq_comp, translation_inclusion, translation_apply,
    inv_mul_cancel_left] at h
  exact congrArg (fun v : Fibre K => v a) h
theorem block_kernel {F : Op G K} (hF : F ∈ Commutant) (x y : G) :
    block F x y = block F 1 (x⁻¹*y) := by
  simpa only [mul_one, mul_inv_cancel_left] using block_invariant hF x 1 (x⁻¹*y)
omit [Group G] in
@[simp] theorem block_sub (A C : Op G K) (x y : G) :
    block (A-C) x y = block A x y - block C x y := by
  ext v a
  rfl
@[simp] theorem coefficients_sub (A C : Fibre K →L[ℂ] Fibre K) :
    coefficients (A-C) = coefficients A - coefficients C := by ext ab; rfl
theorem commutant_sub {A C : Op G K} (hA : A ∈ Commutant) (hC : C ∈ Commutant) :
    A-C ∈ Commutant := by
  intro g
  change (A-C) * translation g = translation g * (A-C)
  simp only [sub_mul, mul_sub, (hA g).eq, (hC g).eq]
def energy (A : Op G K) : ℝ := ∑' s, ‖coefficients (block A 1 s)‖^2
theorem energy_summable (A : Op G K) :
    Summable (fun s => ‖coefficients (block A 1 s)‖^2) :=
  row_summable (row A 1)
theorem energy_nonneg (A : Op G K) : 0 ≤ energy A := tsum_nonneg (fun _ => sq_nonneg _)
theorem energy_le_row (A : Op G K) :
    energy A ≤ (Fintype.card K : ℝ) * ‖row A 1‖^2 :=
  row_energy_le (row A 1)
theorem energy_eq_column {A : Op G K} (hA : A ∈ Commutant) :
    energy A = ∑' x, ‖coefficients ((evaluation x).comp (col A 1))‖^2 := by
  change (∑' s, ‖coefficients (block A 1 s)‖^2) = ∑' x, ‖coefficients (block A x 1)‖^2
  simp_rw [block_kernel hA _ 1, mul_one]
  exact ((Equiv.inv G).tsum_eq (fun s => ‖coefficients (block A 1 s)‖^2)).symm
theorem energy_le_column {A : Op G K} (hA : A ∈ Commutant) :
    energy A ≤ (Fintype.card K : ℝ) * ‖col A 1‖^2 := by
  rw [energy_eq_column hA]
  exact column_energy_le _
omit [Group G] in
theorem row_norm_le (F : Op G K) (x : G) : ‖row F x‖ ≤ ‖F‖ := by
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa using mul_le_mul_of_nonneg_right (evaluation_opNorm_le (K := K) x) (norm_nonneg F))
omit [Group G] in
theorem col_norm_le (F : Op G K) (x : G) : ‖col F x‖ ≤ ‖F‖ := by
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa using mul_le_mul_of_nonneg_left (inclusion_opNorm_le (K := K) x) (norm_nonneg F))
omit [Group G] in
theorem row_difference_bound (T C : Op G K) (x : G) :
    ‖row C x‖ ≤ ‖row T x‖ + ‖T-C‖ := by
  have h : row C x = row T x - row (T-C) x := by ext v a; simp [row]
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add (le_refl _) (row_norm_le _ _))
omit [Group G] in
theorem col_difference_bound (A T C : Op G K) (x : G) :
    ‖col (A-C) x‖ ≤ ‖col (A-T) x‖ + ‖T-C‖ := by
  have h : col (A-C) x = col (A-T) x + col (T-C) x := by
    ext v y a
    simp [col]
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (le_refl _) (col_norm_le _ _))
theorem energy_split_le (A C : Op G K) : energy A ≤ 2 * energy C + 2 * energy (A-C) := by
  have hp (s : G) : ‖coefficients (block A 1 s)‖^2 ≤
      2 * ‖coefficients (block C 1 s)‖^2 + 2 * ‖coefficients (block (A-C) 1 s)‖^2 := by
    rw [block_sub, coefficients_sub]
    have ht := norm_add_le (coefficients (block C 1 s))
      (coefficients (block A 1 s) - coefficients (block C 1 s))
    rw [add_sub_cancel] at ht
    nlinarith [norm_nonneg (coefficients (block A 1 s)),
      norm_nonneg (coefficients (block C 1 s)),
      norm_nonneg (coefficients (block A 1 s) - coefficients (block C 1 s)),
      sq_nonneg (‖coefficients (block C 1 s)‖ -
        ‖coefficients (block A 1 s) - coefficients (block C 1 s)‖)]
  have hs := ((energy_summable C).mul_left 2).add ((energy_summable (A-C)).mul_left 2)
  have h := (energy_summable A).tsum_le_tsum hp hs
  rw [((energy_summable C).mul_left 2).tsum_add ((energy_summable (A-C)).mul_left 2),
    tsum_mul_left, tsum_mul_left] at h
  exact h
/-- The kernel-energy obstruction, proved from coordinate estimates and commutation. -/
theorem kernel_obstruction {A T : Op G K} (hA : A ∈ Commutant)
    {κ : ℝ} (_hκ : 0 ≤ κ) (hr : ‖row T 1‖ ≤ κ) (hc : ‖col (A-T) 1‖ ≤ κ)
    {C : Op G K} (hC : C ∈ Commutant) :
    energy A ≤ 4 * (Fintype.card K : ℝ) * (κ + ‖T-C‖)^2 := by
  have hR : ‖row C 1‖ ≤ κ + ‖T-C‖ :=
    (row_difference_bound T C 1).trans (add_le_add hr (le_refl _))
  have hL : ‖col (A-C) 1‖ ≤ κ + ‖T-C‖ :=
    (col_difference_bound A T C 1).trans (add_le_add hc (le_refl _))
  have heC := (energy_le_row C).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hR 2) (Nat.cast_nonneg (Fintype.card K)))
  have heAC := (energy_le_column (commutant_sub hA hC)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hL 2) (Nat.cast_nonneg (Fintype.card K)))
  nlinarith [energy_split_le A C]
/-- Pointwise distance inequality for positive fibre dimension. -/
theorem kernel_distance_pointwise [Nonempty K] {A T : Op G K} (hA : A ∈ Commutant)
    {κ : ℝ} (hκ : 0 ≤ κ) (hr : ‖row T 1‖ ≤ κ) (hc : ‖col (A-T) 1‖ ≤ κ)
    {C : Op G K} (hC : C ∈ Commutant) :
    (1/2 : ℝ) * Real.sqrt (energy A / Fintype.card K) - κ ≤ ‖T-C‖ := by
  have hk : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have he := kernel_obstruction hA hκ hr hc hC
  have hdiv : energy A / Fintype.card K ≤ 4 * (κ + ‖T-C‖)^2 := by
    apply (div_le_iff₀ hk).mpr
    nlinarith [he]
  have hs := Real.sq_sqrt (div_nonneg (energy_nonneg A) hk.le)
  have hh : 0 ≤ κ + ‖T-C‖ := add_nonneg hκ (norm_nonneg _)
  have hsqrt : Real.sqrt (energy A / Fintype.card K) ≤ 2 * (κ + ‖T-C‖) := by
    nlinarith [Real.sqrt_nonneg (energy A / Fintype.card K)]
  linarith
/-- The distance obstruction for the metric distance to
all bounded translation-commuting operators. -/
theorem kernel_distance [Nonempty K] {A T : Op G K} (hA : A ∈ Commutant)
    {κ : ℝ} (hκ : 0 ≤ κ) (hr : ‖row T 1‖ ≤ κ) (hc : ‖col (A-T) 1‖ ≤ κ) :
    (1/2 : ℝ) * Real.sqrt (energy A / Fintype.card K) - κ ≤ Metric.infDist T Commutant := by
  apply (Metric.le_infDist (s := Commutant) ⟨0, fun g => Commute.zero_left _⟩).mpr
  intro C hC
  simpa only [dist_eq_norm] using kernel_distance_pointwise hA hκ hr hc hC
end KernelObstruction
end Dixmier
end
end OAI
namespace OMA.R_mo_51680_R2
noncomputable section
open OAI.Kadison OAI.Kadison.Polar OAI.Dixmier OAI.Dixmier.KernelObstruction
open scoped InnerProductSpace ComplexOrder

def Amplified (G : Type) [Group G] : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ (k : ℕ), 0 < k → ∀ T : Op G (Fin k),
    (∀ g, ‖coboundary translation T g‖ ≤ 100) →
    ∃ S ∈ Commutant, ‖T - S‖ ≤ c

variable {G H E : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def clip (U : H →L[ℂ] E) (T : E →L[ℂ] E) : H →L[ℂ] H :=
  U.adjoint.comp (T.comp U)

lemma clip_apply (U : H →L[ℂ] E) (T : E →L[ℂ] E) (x : H) :
    clip U T x = U.adjoint (T (U x)) := rfl

lemma clip_bound (U : H →L[ℂ] E) (hu : ‖U‖ ≤ 1) (T : E →L[ℂ] E) :
    ‖clip U T‖ ≤ ‖T‖ := by
  have ha : ‖U.adjoint‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
  calc
    _ ≤ ‖U.adjoint‖ * ‖T.comp U‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖T‖ * 1) := by
      apply mul_le_mul ha _ (norm_nonneg _) zero_le_one
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
    _ = _ := by ring

lemma polar_vector (N : VonNeumannAlgebra E) (U : H →L[ℂ] E)
    (hu : ‖U‖ ≤ 1) (hui : U.adjoint.comp U = 1)
    (hp : U.comp U.adjoint ∈ N) (v : H) (A : E →L[ℂ] E) (ha : A ∈ N) :
    ∃ B ∈ N, ‖B‖ ≤ 1 ∧ ∃ w : H, ‖w‖ ≤ ‖A (U v)‖ ∧ B (U w) = A (U v) := by
  let p := U.comp U.adjoint
  have hpi (x : H) : p (U x) = U x := by
    change U ((U.adjoint.comp U) x) = _
    rw [hui]; rfl
  let Y := A * p
  have hy : Y ∈ N := N.mul_mem ha hp
  have hye : Y * p = Y := by
    ext x
    change A (p (U (U.adjoint x))) = _
    rw [hpi]
    rfl
  have hpy : p * CFC.abs Y = CFC.abs Y := by
    have hps : star p = p := by
      rw [ContinuousLinearMap.star_eq_adjoint]
      simp [p, ContinuousLinearMap.adjoint_comp]
    have hs := (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg Y)).star_eq
    simpa only [star_mul,hs,hps] using congrArg star (abs_mul_of_mul Y p hye)
  have hyu : Y (U v) = A (U v) := by change A (p (U v)) = _; rw [hpi]
  refine ⟨partialIsometry Y, partialIsometry_mem_vonNeumann N hy, ?_,
    U.adjoint (CFC.abs Y (U v)), ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul, partialIsometry, ContinuousLinearMap.comp_apply, initialMap_norm]
    exact (initial Y).norm_orthogonalProjectionOnto_apply_le x
  · have ha' : ‖U.adjoint‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
    apply (U.adjoint.le_of_opNorm_le ha' _).trans
    rw [one_mul,norm_abs_apply,hyu]
  · change partialIsometry Y ((p * CFC.abs Y) (U v)) = _
    rw [hpy]
    exact (congrArg (fun L : E →L[ℂ] E => L (U v)) (factorization Y)).trans hyu

lemma norm_of_clips (N : VonNeumannAlgebra E) (U : H →L[ℂ] E)
    (hu : ‖U‖ ≤ 1) (hui : U.adjoint.comp U = 1)
    (hp : U.comp U.adjoint ∈ N) (v : H)
    (hd : DenseRange (fun A : N => (A : E →L[ℂ] E) (U v)))
    (D : E →L[ℂ] E) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ A ∈ N, ‖A‖ ≤ 1 → ∀ B ∈ N, ‖B‖ ≤ 1 → ‖clip U (A * D * B)‖ ≤ c) :
    ‖D‖ ≤ c := by
  have bound (x y : E) : ‖inner ℂ y (D x)‖ ≤ ‖y‖ * (c * ‖x‖) := by
    refine hd.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro B
    refine hd.induction_on y (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro A
    obtain ⟨B',hb,hb1,z,hz,hzb⟩ := polar_vector N U hu hui hp v B B.property
    obtain ⟨A',ha,ha1,w,hw,hwa⟩ := polar_vector N U hu hui hp v A A.property
    have hn := h (star A') (N.star_mem' ha) (by rwa [norm_star]) B' hb hb1
    have he : inner ℂ (A.val (U v)) (D (B.val (U v))) =
        inner ℂ w (clip U (star A' * D * B') z) := by
      rw [← hwa, ← hzb, clip_apply, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.star_eq_adjoint]
      change _ = inner ℂ (U w) (A'.adjoint (D (B' (U z))))
      rw [ContinuousLinearMap.adjoint_inner_right]
    rw [he]
    apply (norm_inner_le_norm _ _).trans
    exact mul_le_mul hw (((clip U _).le_of_opNorm_le hn _).trans
      (mul_le_mul_of_nonneg_left hz hc)) (norm_nonneg _) (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  by_cases hx : ‖D x‖ = 0
  · rw [hx]; positivity
  have hh := bound x (D x)
  have Hle : ‖D x‖ * ‖D x‖ ≤ ‖D x‖ * (c * ‖x‖) := by
    rw [←pow_two, ←inner_self_eq_norm_sq (𝕜:=ℂ)]
    exact (Complex.re_le_norm _).trans hh
  exact le_of_mul_le_mul_left Hle (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))

lemma scalar_control (lam : G → H →L[ℂ] H) {C : ℝ} (hC : 0 < C)
    (bd : ∀ T : H →L[ℂ] H,
      Metric.infDist T {S : H →L[ℂ] H | ∀ g, S * lam g = lam g * S} ≤
        C * ⨆ g, ‖lam g * T - T * lam g‖)
    (Q X : H →L[ℂ] H) (hx : ‖X‖ ≤ 1)
    (hX : ∀ S : H →L[ℂ] H, (∀ g, S * lam g = lam g * S) → S * X = X * S)
    (hQ : ∀ g, ‖Q * lam g - lam g * Q‖ ≤ 100) :
    ‖Q * X - X * Q‖ ≤ 2 * (C * 100) := by
  let s := {S : H →L[ℂ] H | ∀ g, S * lam g = lam g * S}
  have hi : ‖Q * X - X * Q‖ / 2 ≤ Metric.infDist Q s := by
    apply (Metric.le_infDist (s := s) ⟨0, by intro g; simp⟩).mpr
    intro S hS
    have he : Q * X - X * Q = (Q-S) * X - X * (Q-S) := by
      rw [sub_mul, mul_sub, hX S hS]; abel
    rw [dist_eq_norm, he]
    have ht := (norm_sub_le ((Q-S)*X) (X*(Q-S))).trans
      (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    nlinarith [mul_le_mul_of_nonneg_left hx (norm_nonneg (Q-S))]
  have hs : (⨆ g, ‖lam g * Q - Q * lam g‖) ≤ 100 :=
    ciSup_le fun g => by rw [norm_sub_rev]; exact hQ g
  linarith only [hi.trans ((bd Q).trans (mul_le_mul_of_nonneg_left hs hC.le))]

end
end OMA.R_mo_51680_R2
namespace OMA.R_mo_51680_R2
noncomputable section
open OAI.Kadison OAI.Dixmier OAI.Dixmier.KernelObstruction
open scoped InnerProductSpace ComplexOrder
variable {G H E : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

lemma clip_comm (U : H →L[ℂ] E) (T X : E →L[ℂ] E)
    (hui : U.adjoint.comp U = 1) (hx : Commute (U.comp U.adjoint) X) :
    clip U (T * X - X * T) = clip U T * clip U X - clip U X * clip U T := by
  have h (x : E) : U (U.adjoint (X x)) = X (U (U.adjoint x)) :=
    congrArg (fun S : E →L[ℂ] E => S x) hx.eq
  have he (x : H) : U.adjoint (U x) = x := by change (U.adjoint.comp U) x = _; rw [hui]; rfl
  ext x
  change U.adjoint (T (X (U x)) - X (T (U x))) =
    U.adjoint (T (U (U.adjoint (X (U x))))) - U.adjoint (X (U (U.adjoint (T (U x)))))
  rw [map_sub, h, he, ← h (T (U x)), he]

lemma clip_sandwich (U : H →L[ℂ] E) (T X A B : E →L[ℂ] E)
    (hui : U.adjoint.comp U = 1) (hx : Commute (U.comp U.adjoint) X)
    (ha : Commute A X) (hb : Commute B X) :
    clip U (A * (T * X - X * T) * B) =
    clip U (A*T*B) * clip U X - clip U X * clip U (A*T*B) := by
  rw [←clip_comm U _ _ hui hx, mul_sub, sub_mul]
  rw [←mul_assoc, ←mul_assoc A X T, ha.eq, mul_assoc X A T, mul_assoc X,
    mul_assoc (A*T) X B, ←hb.eq, ←mul_assoc]

lemma transfer (a : Approximation) (lam : G → H →L[ℂ] H) {C : ℝ} (hC : 0 < C)
    (bd : ∀ T : H →L[ℂ] H,
      Metric.infDist T {S : H →L[ℂ] H | ∀ g, S * lam g = lam g * S} ≤
        C * ⨆ g, ‖lam g * T - T * lam g‖)
    (L : G → E →L[ℂ] E) (N : VonNeumannAlgebra E)
    (hn : ∀ R : E →L[ℂ] E, R ∈ N ↔ ∀ g, R * L g = L g * R)
    (U : H →L[ℂ] E) (hu : ‖U‖ ≤ 1) (hui : U.adjoint.comp U = 1)
    (hl : ∀ g x, U (lam g x) = L g (U x))
    (hr : ∀ g y, U.adjoint (L g y) = lam g (U.adjoint y))
    (v : H) (hd : DenseRange (fun A : N => (A : E →L[ℂ] E) (U v)))
    (T : E →L[ℂ] E) (hdiff : ∀ g, ‖T * L g - L g * T‖ ≤ 100) :
    ∃ S ∈ N, ‖T - S‖ ≤ 9368 * (2 * (C * 100)) := by
  have hu' (x : H) : U.adjoint (U x) = x := by
    change (U.adjoint.comp U) x = _; rw [hui]; rfl
  have hmem (S : H →L[ℂ] H) (hs : ∀ g, S * lam g = lam g * S) :
      U.comp (S.comp U.adjoint) ∈ N := by
    apply (hn _).mpr
    intro g
    ext y
    change U (S (U.adjoint (L g y))) = L g (U (S (U.adjoint y)))
    rw [hr, ←hl]
    exact congrArg U (congrArg (fun R : H →L[ℂ] H => R (U.adjoint y)) (hs g))
  have hp : U.comp U.adjoint ∈ N := by simpa only [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] using hmem 1 (by intro g; simp)
  have hL (g : G) : clip U (L g) = lam g := by
    ext x; rw [clip_apply, ←hl, hu']
  have hctrl (X : E →L[ℂ] E) (hx : X ∈ N.commutant) (hx1 : ‖X‖ ≤ 1) :
      ‖T * X - X * T‖ ≤ 2 * (C * 100) := by
    have hx' := VonNeumannAlgebra.mem_commutant_iff.mp hx
    apply norm_of_clips N U hu hui hp v hd _ (by positivity)
    intro A ha ha1 B hb hb1
    rw [clip_sandwich U T X A B hui (hx' _ hp) (hx' _ ha) (hx' _ hb)]
    apply scalar_control lam hC bd _ _ ((clip_bound U hu _).trans hx1)
    · intro S hs
      have hz := hx' _ (hmem S hs)
      ext x
      have he := congrArg (fun R : E →L[ℂ] E => U.adjoint (R (U x))) hz
      change U.adjoint (U (S (U.adjoint (X (U x))))) =
        U.adjoint (X (U (S (U.adjoint (U x))))) at he
      rw [hu', hu'] at he
      exact he
    · intro g
      rw [←hL g, ←clip_sandwich U T (L g) A B hui ((hn _).mp hp g)
        ((hn _).mp ha g) ((hn _).mp hb g)]
      apply (clip_bound U hu _).trans
      apply (norm_mul_le _ _).trans
      have hm := (norm_mul_le A (T * L g - L g * T)).trans
        (mul_le_mul ha1 (hdiff g) (norm_nonneg _) zero_le_one)
      exact (mul_le_mul hm hb1 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hc : commutatorSeminorm N.commutant T ≤ 2 * (C * 100) := by
    apply csSup_le
    · exact ⟨0,0,N.commutant.zero_mem,by simp,by simp⟩
    · rintro r ⟨X,hx,hx1,rfl⟩
      exact hctrl X hx hx1
  obtain ⟨S,hs,hst⟩ := a N.commutant T
  rw [VonNeumannAlgebra.commutant_commutant] at hs
  exact ⟨S,hs,hst.trans (mul_le_mul_of_nonneg_left hc (by norm_num))⟩
end
end OMA.R_mo_51680_R2
namespace OMA.R_mo_51680_R2
noncomputable section
open OAI.Kadison OAI.Dixmier OAI.Dixmier.KernelObstruction
open scoped InnerProductSpace ComplexOrder
variable {G H K : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype K]

lemma trans_norm (g : G) (x : Space G K) : ‖translation g x‖ = ‖x‖ :=
  reindex_norm _ _

lemma trans_star (g : G) : star (translation (K := K) g) = translation g⁻¹ := by
  have h : star (translation (K := K) g) * translation g = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp (trans_norm g)
  calc
    _ = star (translation (K := K) g) * (translation g * translation g⁻¹) := by
      rw [← map_mul, mul_inv_cancel, map_one, mul_one]
    _ = _ := by rw [←mul_assoc, h, one_mul]

def regComm (G K : Type) [Group G] [Fintype K] : VonNeumannAlgebra (Space G K) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.range (translation : G → Op G K))
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (Set.centralizer _)) = Set.centralizer _
    simp

lemma mem_reg (R : Op G K) :
    R ∈ regComm G K ↔ ∀ g, R * translation g = translation g * R := by
  change R ∈ StarSubalgebra.centralizer ℂ (Set.range (translation : G → Op G K)) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · exact fun h g => (h _ ⟨g,rfl⟩).1.symm
  · rintro h _ ⟨g,rfl⟩
    exact ⟨(h g).symm, by rw [trans_star]; exact (h g⁻¹).symm⟩

def embed (b : HilbertBasis G ℂ H) (v : Fibre K) : H →L[ℂ] Space G K :=
  (lp.mapCLM 2 (fun _ : G => ContinuousLinearMap.toSpanSingleton ℂ v)
      (norm_nonneg _) (fun _ => le_rfl)).comp b.repr.toLinearIsometry.toContinuousLinearMap

lemma embed_apply (b : HilbertBasis G ℂ H) (v : Fibre K) (x : H) (y : G) :
    embed b v x y = b.repr x y • v := rfl

lemma embed_basis (b : HilbertBasis G ℂ H) (v : Fibre K) (x : G) :
    embed b v (b x) = inclusion x v := by
  classical
  apply lp.ext
  apply funext
  intro y
  rw [embed_apply, b.repr_self, inclusion_apply, lp.single_apply, lp.single_apply]
  by_cases h : y = x
  · subst y; simp
  · simp [Pi.single_eq_of_ne h]

lemma embed_iso (b : HilbertBasis G ℂ H) {v : Fibre K} (hv : ‖v‖ = 1) (x : H) :
    ‖embed b v x‖ = ‖x‖ := by
  have he : ‖embed b v x‖^2 = ‖b.repr x‖^2 := by
    rw [space_norm_sq]
    have hs : ‖b.repr x‖^2 = ∑' y, ‖b.repr x y‖^2 := by
      simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (b.repr x)
    rw [hs]
    simp_rw [embed_apply, norm_smul, hv, mul_one]
  rw [b.repr.norm_map] at he
  nlinarith [norm_nonneg (embed b v x), norm_nonneg x]

def shifted (b : HilbertBasis G ℂ H) (y : G) (v : Fibre K) : H →L[ℂ] Space G K :=
  (reindexIsometry (K := K) (Equiv.mulRight y⁻¹)).toContinuousLinearMap.comp (embed b v)

lemma shifted_basis (b : HilbertBasis G ℂ H) (y : G) (v : Fibre K) (x : G) :
    shifted b y v (b x) = inclusion (x*y) v := by
  classical
  apply lp.ext
  apply funext
  intro z
  change embed b v (b x) (z*y⁻¹) = _
  rw [embed_basis, inclusion_apply, inclusion_apply, lp.single_apply, lp.single_apply]
  by_cases h : z = x*y
  · subst z; simp
  · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (mt (mul_inv_eq_iff_eq_mul.mp) h)]

lemma intertwine (b : HilbertBasis G ℂ H) (lam : G → H →L[ℂ] H)
    (hl : ∀ g x, lam g (b x) = b (g*x))
    (V : H →L[ℂ] Space G K) (hV : ∀ g x, V (b (g*x)) = translation g (V (b x)))
    (g : G) (x : H) : V (lam g x) = translation g (V x) := by
  have ha := ((b.hasSum_repr x).mapL (lam g)).mapL V
  have hb := ((b.hasSum_repr x).mapL V).mapL (translation (K := K) g)
  simp only [map_smul, hl, hV] at ha hb
  exact ha.unique hb

lemma back (lam : G → H →L[ℂ] H) (U : H →L[ℂ] Space G K) (hui : U.adjoint.comp U = 1)
    (hl : ∀ g x, U (lam g x) = translation g (U x)) (g : G) (y : Space G K) :
    U.adjoint (translation g y) = lam g (U.adjoint y) := by
  have he (g : G) : U.comp (lam g) = (translation g).comp U :=
    ContinuousLinearMap.ext (hl g)
  have hclip (g : G) : clip U (translation g) = lam g := by
    rw [clip, ←he, ←ContinuousLinearMap.comp_assoc, hui]
    rfl
  have hstar (g : G) : (translation (K := K) g).adjoint = translation g⁻¹ := trans_star g
  have hla : (lam g⁻¹).adjoint = lam g := by
    rw [←hclip g⁻¹, clip, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, hstar, inv_inv, ContinuousLinearMap.comp_assoc]
    exact hclip g
  have ha := congrArg ContinuousLinearMap.adjoint (he g⁻¹)
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hstar, inv_inv, hla] at ha
  exact congrArg (fun R : Space G K →L[ℂ] H => R y) ha.symm

end
end OMA.R_mo_51680_R2
namespace OMA.R_mo_51680_R2
noncomputable section
open OAI.Kadison OAI.Dixmier OAI.Dixmier.KernelObstruction
open scoped InnerProductSpace ComplexOrder
variable {G H K : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype K]

lemma orbit_dense (b : HilbertBasis G ℂ H) (lam : G → H →L[ℂ] H)
    (hl : ∀ g x, lam g (b x) = b (g*x)) (U : H →L[ℂ] Space G K)
    (hui : U.adjoint.comp U = 1)
    (hr : ∀ g y, U.adjoint (translation g y) = lam g (U.adjoint y)) :
    DenseRange (fun A : regComm G K => (A : Op G K) (U (b 1))) := by
  classical
  intro ξ
  let V (y : G) := shifted b y (ξ y)
  let R (y : G) := (V y).comp U.adjoint
  have hR (y : G) : R y ∈ regComm G K := by
    apply (mem_reg _).mpr
    intro g
    ext z x i
    have ht := intertwine b lam hl (V y) (by
      intro g x
      simp only [V, shifted_basis, translation_inclusion, mul_assoc]) g (U.adjoint z)
    change V y (U.adjoint (translation g z)) x i = _
    rw [hr,ht]
    rfl
  have hval (y : G) : R y (U (b 1)) = inclusion y (ξ y) := by
    change shifted b y (ξ y) ((U.adjoint.comp U) (b 1)) = _
    rw [hui, one_apply_eq_self, shifted_basis, one_mul]
  apply mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top ξ)
  apply Filter.Eventually.of_forall
  intro s
  refine ⟨⟨∑ y ∈ s, R y, ?_⟩, ?_⟩
  · exact sum_mem (fun y _ => hR y)
  · change (∑ y ∈ s, R y) (U (b 1)) = _
    rw [sum_apply]
    exact Finset.sum_congr rfl fun y _ => hval y

lemma lift_regular (a : Approximation) (b : HilbertBasis G ℂ H) (lam : G → H →L[ℂ] H)
    (hl : ∀ g x, lam g (b x) = b (g*x)) {C : ℝ} (hC : 0 < C)
    (bd : ∀ T : H →L[ℂ] H,
      Metric.infDist T {S : H →L[ℂ] H | ∀ g, S * lam g = lam g * S} ≤
        C * ⨆ g, ‖lam g * T - T * lam g‖) : Amplified G := by
  refine ⟨9368 * (2 * (C * 100)), by positivity, ?_⟩
  intro k hk T hd
  let v := EuclideanSpace.basisFun (Fin k) ℂ ⟨0,hk⟩
  have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin k) ℂ).norm_eq_one _
  let U := embed b v
  have hi : ∀ x, ‖U x‖ = ‖x‖ := embed_iso b hv
  have hu : ‖U‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun x => by rw [hi,one_mul])
  have hui := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self U).mp hi
  have hL : ∀ g x, U (lam g x) = translation g (U x) :=
    intertwine b lam hl U (by intro g x; simp only [U,embed_basis,translation_inclusion])
  have hr := back lam U hui hL
  have hc (g : G) : ‖T * translation g - translation g * T‖ ≤ 100 := by
    have he : T * translation g - translation g * T =
        coboundary translation T g * translation g := by
      rw [coboundary,conjugate,sub_mul,mul_assoc (translation g * T),←map_mul,
        inv_mul_cancel, map_one, mul_one]
    have hn : ‖translation (K := Fin k) g‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by intro x; rw [trans_norm,one_mul])
    rw [he]
    exact (norm_mul_le _ _).trans ((mul_le_mul (hd g) hn (norm_nonneg _) (by norm_num)).trans
      (by norm_num))
  obtain ⟨S,hs,hst⟩ := transfer a lam hC bd translation (regComm G (Fin k))
    mem_reg U hu hui hL hr (b 1) (orbit_dense b lam hl U hui hr) T hc
  exact ⟨S,fun g => (mem_reg S).mp hs g,hst⟩
end

open OAI.Kadison

end OMA.R_mo_51680_R2
open OAI.Kadison OAI.Dixmier OAI.Dixmier.KernelObstruction OMA.R_mo_51680_R2
theorem OMA.solution : OMA.R_mo_51680_R2.H3 := by
  rintro a G _ _ H _ _ _ b lam hl ⟨C,hC,bd⟩
  obtain ⟨c,hc,h⟩ := lift_regular (@a) b lam hl hC bd
  refine ⟨c,hc,?_⟩
  intro k hk E U hU T hT
  have he : U = (translation (G := G) (K := Fin k)) := by
    apply MonoidHom.ext
    intro g
    apply ContinuousLinearMap.ext
    intro ξ
    exact lp.ext (funext (fun x => hU g ξ x))
  subst U
  exact h k hk T hT
