/-
基于 humanfia/math 的 watanabe_four_dim_smale_disproof（aabc74053a8e7adbb6ae3d38fc26b7765b0aac87）。
已为本题改写证明、调整依赖并移植至本题的 Lean 与 Mathlib 版本。
球面同调与单形论证改编自 LeanPool.HopfProblem（e9d53e9cbcff8dfd0cc816ba94db7a26b082929f）。
Copyright (c) 2026 Boris Alexeev. All rights reserved.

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
import OMAReductions.R_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere_R2
section
open Set Function Filter Manifold Topology
open scoped BigOperators CategoryTheory Complex.UnitDisc ComplexConjugate ContDiff ContinuousMap
  Convolution ENNReal EuclideanSpace Fin.NatCast InnerProductSpace Interval Matrix MatrixGroups
  Modular NNReal Pointwise RealInnerProductSpace TensorProduct UniformConvergence Uniformity
  UpperHalfPlane
universe u v
noncomputable section
namespace Mathoverflow1973
private theorem SmallChainBiprod.fst_lift_apply {A B I : ModuleCat.{0} ℤ} (a : I ⟶ A) (b : I ⟶ B)
    (z : I) :
    (CategoryTheory.Limits.biprod.fst : A ⊞ B ⟶ A).hom
        ((CategoryTheory.Limits.biprod.lift a b).hom z) =
      a.hom z := by
  exact congrArg (fun f : I ⟶ A => f.hom z) (CategoryTheory.Limits.biprod.lift_fst a b)
private theorem SmallChainBiprod.snd_lift_apply {A B I : ModuleCat.{0} ℤ} (a : I ⟶ A) (b : I ⟶ B)
    (z : I) :
    (CategoryTheory.Limits.biprod.snd : A ⊞ B ⟶ B).hom
        ((CategoryTheory.Limits.biprod.lift a b).hom z) =
      b.hom z := by
  exact congrArg (fun f : I ⟶ B => f.hom z) (CategoryTheory.Limits.biprod.lift_snd a b)
private theorem SmallChainBiprod.desc_inl_apply {A B S : ModuleCat.{0} ℤ} (u : A ⟶ S) (v : B ⟶ S)
    (x : A) :
    (CategoryTheory.Limits.biprod.desc u v).hom
        ((CategoryTheory.Limits.biprod.inl : A ⟶ A ⊞ B).hom x) =
      u.hom x := by
  exact congrArg (fun f : A ⟶ S => f.hom x) (CategoryTheory.Limits.biprod.inl_desc u v)
private theorem SmallChainBiprod.desc_inr_apply {A B S : ModuleCat.{0} ℤ} (u : A ⟶ S) (v : B ⟶ S)
    (y : B) :
    (CategoryTheory.Limits.biprod.desc u v).hom
        ((CategoryTheory.Limits.biprod.inr : B ⟶ A ⊞ B).hom y) =
      v.hom y := by
  exact congrArg (fun f : B ⟶ S => f.hom y) (CategoryTheory.Limits.biprod.inr_desc u v)
private theorem SmallChainBiprod.total_apply {A B : ModuleCat.{0} ℤ} (z : (A ⊞ B : ModuleCat ℤ)) :
    (CategoryTheory.Limits.biprod.inl : A ⟶ A ⊞ B).hom
          ((CategoryTheory.Limits.biprod.fst : A ⊞ B ⟶ A).hom z) +
        (CategoryTheory.Limits.biprod.inr : B ⟶ A ⊞ B).hom
          ((CategoryTheory.Limits.biprod.snd : A ⊞ B ⟶ B).hom z) =
      z := by exact congrArg (fun f : A ⊞ B ⟶ A ⊞ B => f.hom z) CategoryTheory.Limits.biprod.total
private theorem SmallChainBiprod.element_ext {A B : ModuleCat.{0} ℤ} {z z' : (A ⊞ B : ModuleCat ℤ)}
    (hfst :
      (CategoryTheory.Limits.biprod.fst : A ⊞ B ⟶ A).hom z =
        (CategoryTheory.Limits.biprod.fst : A ⊞ B ⟶ A).hom z')
    (hsnd :
      (CategoryTheory.Limits.biprod.snd : A ⊞ B ⟶ B).hom z =
        (CategoryTheory.Limits.biprod.snd : A ⊞ B ⟶ B).hom z') :
    z = z' := by
  calc
    z =
        (CategoryTheory.Limits.biprod.inl : A ⟶ A ⊞ B).hom
            ((CategoryTheory.Limits.biprod.fst : A ⊞ B ⟶ A).hom z) +
          (CategoryTheory.Limits.biprod.inr : B ⟶ A ⊞ B).hom
            ((CategoryTheory.Limits.biprod.snd : A ⊞ B ⟶ B).hom z) :=
      (total_apply z).symm
    _ =
        (CategoryTheory.Limits.biprod.inl : A ⟶ A ⊞ B).hom
            ((CategoryTheory.Limits.biprod.fst : A ⊞ B ⟶ A).hom z') +
          (CategoryTheory.Limits.biprod.inr : B ⟶ A ⊞ B).hom
            ((CategoryTheory.Limits.biprod.snd : A ⊞ B ⟶ B).hom z') := by rw [hfst, hsnd]
    _ = z' := total_apply z'
private theorem SmallChainBiprod.desc_apply {A B S : ModuleCat.{0} ℤ} (u : A ⟶ S) (v : B ⟶ S)
    (z : (A ⊞ B : ModuleCat ℤ)) :
    (CategoryTheory.Limits.biprod.desc u v).hom z =
      u.hom ((CategoryTheory.Limits.biprod.fst : A ⊞ B ⟶ A).hom z) +
        v.hom ((CategoryTheory.Limits.biprod.snd : A ⊞ B ⟶ B).hom z) := by
  calc
    (CategoryTheory.Limits.biprod.desc u v).hom z =
        (CategoryTheory.Limits.biprod.desc u v).hom
          ((CategoryTheory.Limits.biprod.inl : A ⟶ A ⊞ B).hom
              ((CategoryTheory.Limits.biprod.fst : A ⊞ B ⟶ A).hom z) +
            (CategoryTheory.Limits.biprod.inr : B ⟶ A ⊞ B).hom
              ((CategoryTheory.Limits.biprod.snd : A ⊞ B ⟶ B).hom z)) :=
      congrArg (CategoryTheory.Limits.biprod.desc u v).hom (total_apply z).symm
    _ = _ := by rw [map_add, desc_inl_apply, desc_inr_apply]
private def
    SmallChainBiprod.shortComplex {A B I S : ModuleCat.{0} ℤ} (a : I ⟶ A) (b : I ⟶ B) (u : A ⟶ S)
    (v : B ⟶ S) (w : a ≫ u = b ≫ v) : CategoryTheory.ShortComplex (ModuleCat.{0} ℤ) :=
  CategoryTheory.ShortComplex.mk (CategoryTheory.Limits.biprod.lift a (-b))
    (CategoryTheory.Limits.biprod.desc u v)
    (by
      rw [CategoryTheory.Limits.biprod.lift_desc, CategoryTheory.Preadditive.neg_comp, w,
        add_neg_cancel])
private theorem SmallChainBiprod.left_injective {A B I : ModuleCat.{0} ℤ} (a : I ⟶ A) (b : I ⟶ B)
    (ha : Function.Injective a.hom) :
    Function.Injective (CategoryTheory.Limits.biprod.lift a (-b)).hom := by
  intro z z' h
  apply ha
  have hf := congrArg (CategoryTheory.Limits.biprod.fst : A ⊞ B ⟶ A).hom h
  simpa only [fst_lift_apply] using hf
private theorem SmallChainBiprod.right_surjective {A B S : ModuleCat.{0} ℤ} (u : A ⟶ S) (v : B ⟶ S)
    (hjoint : ∀ s : S, ∃ x : A, ∃ y : B, u.hom x + v.hom y = s) :
    Function.Surjective (CategoryTheory.Limits.biprod.desc u v).hom := by
  intro s
  obtain ⟨x, y, hxy⟩ := hjoint s
  refine
    ⟨(CategoryTheory.Limits.biprod.inl : A ⟶ A ⊞ B).hom x +
        (CategoryTheory.Limits.biprod.inr : B ⟶ A ⊞ B).hom y,
      ?_⟩
  simpa only [map_add, desc_inl_apply, desc_inr_apply] using hxy
private theorem
    SmallChainBiprod.exact {A B I S : ModuleCat.{0} ℤ} (a : I ⟶ A) (b : I ⟶ B) (u : A ⟶ S)
    (v : B ⟶ S) (w : a ≫ u = b ≫ v)
    (hoverlap : ∀ (x : A) (y : B), u.hom x = v.hom y → ∃ z : I, a.hom z = x ∧ b.hom z = y) :
    (shortComplex a b u v w).Exact := by
  apply (CategoryTheory.ShortComplex.moduleCat_exact_iff _).mpr
  intro q hq
  change (CategoryTheory.Limits.biprod.desc u v).hom q = 0 at hq
  have hsum :
    u.hom ((CategoryTheory.Limits.biprod.fst : A ⊞ B ⟶ A).hom q) +
        v.hom ((CategoryTheory.Limits.biprod.snd : A ⊞ B ⟶ B).hom q) =
      0 :=
    (desc_apply u v q).symm.trans hq
  have heq :
    u.hom ((CategoryTheory.Limits.biprod.fst : A ⊞ B ⟶ A).hom q) =
      v.hom (-(CategoryTheory.Limits.biprod.snd : A ⊞ B ⟶ B).hom q) := by
    rw [map_neg]
    exact eq_neg_iff_add_eq_zero.mpr hsum
  obtain ⟨z, haz, hbz⟩ := hoverlap _ _ heq
  refine ⟨z, ?_⟩
  change (CategoryTheory.Limits.biprod.lift a (-b)).hom z = q
  apply element_ext
  · simpa only [fst_lift_apply] using haz
  · rw [snd_lift_apply]
    change -b.hom z = (CategoryTheory.Limits.biprod.snd : A ⊞ B ⟶ B).hom q
    rw [hbz, neg_neg]
private theorem SmallChainBiprod.shortExact {A B I S : ModuleCat.{0} ℤ} (a : I ⟶ A) (b : I ⟶ B)
    (u : A ⟶ S) (v : B ⟶ S) (w : a ≫ u = b ≫ v) (ha : Function.Injective a.hom)
    (hjoint : ∀ s : S, ∃ x : A, ∃ y : B, u.hom x + v.hom y = s)
    (hoverlap : ∀ (x : A) (y : B), u.hom x = v.hom y → ∃ z : I, a.hom z = x ∧ b.hom z = y) :
    (shortComplex a b u v w).ShortExact
    where
  exact := exact a b u v w hoverlap
  mono_f := (ModuleCat.mono_iff_injective _).mpr (left_injective a b ha)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (right_surjective u v hjoint)
private theorem SmallChainBiprod.lift_f_biprodXIso_hom {K L J : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (a : J ⟶ K) (b : J ⟶ L) (n : ℕ) :
    (CategoryTheory.Limits.biprod.lift a b).f n ≫ (HomologicalComplex.biprodXIso K L n).hom =
      CategoryTheory.Limits.biprod.lift (a.f n) (b.f n) := by
  apply CategoryTheory.Limits.biprod.hom_ext
  · simp only [CategoryTheory.Category.assoc, HomologicalComplex.biprodXIso_hom_fst,
      HomologicalComplex.biprod_lift_fst_f, CategoryTheory.Limits.biprod.lift_fst]
  · simp only [CategoryTheory.Category.assoc, HomologicalComplex.biprodXIso_hom_snd,
      HomologicalComplex.biprod_lift_snd_f, CategoryTheory.Limits.biprod.lift_snd]
private theorem SmallChainBiprod.biprodXIso_inv_desc_f {K L T : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (u : K ⟶ T) (v : L ⟶ T) (n : ℕ) :
    (HomologicalComplex.biprodXIso K L n).inv ≫ (CategoryTheory.Limits.biprod.desc u v).f n =
      CategoryTheory.Limits.biprod.desc (u.f n) (v.f n) := by
  apply CategoryTheory.Limits.biprod.hom_ext'
  · simp only [← CategoryTheory.Category.assoc, HomologicalComplex.inl_biprodXIso_inv,
      HomologicalComplex.biprod_inl_desc_f, CategoryTheory.Limits.biprod.inl_desc]
  · simp only [← CategoryTheory.Category.assoc, HomologicalComplex.inr_biprodXIso_inv,
      HomologicalComplex.biprod_inr_desc_f, CategoryTheory.Limits.biprod.inr_desc]
private theorem SmallChainBiprod.biprodXIso_hom_desc_f {K L T : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (u : K ⟶ T) (v : L ⟶ T) (n : ℕ) :
    (HomologicalComplex.biprodXIso K L n).hom ≫
        CategoryTheory.Limits.biprod.desc (u.f n) (v.f n) =
      (CategoryTheory.Limits.biprod.desc u v).f n := by
  rw [← biprodXIso_inv_desc_f u v n, CategoryTheory.Iso.hom_inv_id_assoc]
private def SmallChainBiprod.shortComplexOfComplexes {K L J T : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (a : J ⟶ K) (b : J ⟶ L) (u : K ⟶ T) (v : L ⟶ T) (w : a ≫ u = b ≫ v) :
    CategoryTheory.ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  CategoryTheory.ShortComplex.mk (CategoryTheory.Limits.biprod.lift a (-b))
    (CategoryTheory.Limits.biprod.desc u v)
    (by
      rw [CategoryTheory.Limits.biprod.lift_desc, CategoryTheory.Preadditive.neg_comp, w,
        add_neg_cancel])
theorem SmallChainBiprod.square_f {K L J T : ChainComplex (ModuleCat.{0} ℤ) ℕ} (a : J ⟶ K)
    (b : J ⟶ L) (u : K ⟶ T) (v : L ⟶ T) (w : a ≫ u = b ≫ v) (n : ℕ) :
    a.f n ≫ u.f n = b.f n ≫ v.f n :=
  congrArg (fun f : J ⟶ T => f.f n) w
private def
    SmallChainBiprod.shortComplexOfComplexesEvalIso {K L J T : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (a : J ⟶ K) (b : J ⟶ L) (u : K ⟶ T) (v : L ⟶ T) (w : a ≫ u = b ≫ v) (n : ℕ) :
    (shortComplexOfComplexes a b u v w).map
        (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n) ≅
      shortComplex (a.f n) (b.f n) (u.f n) (v.f n) (square_f a b u v w n) := by
  refine
    CategoryTheory.ShortComplex.isoMk (CategoryTheory.Iso.refl _)
      (HomologicalComplex.biprodXIso K L n) (CategoryTheory.Iso.refl _) ?_ ?_
  · change
      𝟙 _ ≫ CategoryTheory.Limits.biprod.lift (a.f n) (-(b.f n)) =
        (CategoryTheory.Limits.biprod.lift a (-b)).f n ≫ (HomologicalComplex.biprodXIso K L n).hom
    simpa only [CategoryTheory.Category.id_comp, HomologicalComplex.neg_f_apply] using
      (lift_f_biprodXIso_hom a (-b) n).symm
  · change
      (HomologicalComplex.biprodXIso K L n).hom ≫
          CategoryTheory.Limits.biprod.desc (u.f n) (v.f n) =
        (CategoryTheory.Limits.biprod.desc u v).f n ≫ 𝟙 _
    simpa only [CategoryTheory.Category.comp_id] using biprodXIso_hom_desc_f u v n
private theorem SmallChainBiprod.shortExactOfComplexes {K L J T : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (a : J ⟶ K) (b : J ⟶ L) (u : K ⟶ T) (v : L ⟶ T) (w : a ≫ u = b ≫ v)
    (ha : ∀ n : ℕ, Function.Injective (a.f n).hom)
    (hjoint : ∀ (n : ℕ) (s : T.X n), ∃ x : K.X n, ∃ y : L.X n, (u.f n).hom x + (v.f n).hom y = s)
    (hoverlap :
      ∀ (n : ℕ) (x : K.X n) (y : L.X n),
        (u.f n).hom x = (v.f n).hom y → ∃ z : J.X n, (a.f n).hom z = x ∧ (b.f n).hom z = y) :
    (shortComplexOfComplexes a b u v w).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact
    CategoryTheory.ShortComplex.shortExact_of_iso
      (shortComplexOfComplexesEvalIso a b u v w n).symm
      (shortExact (a.f n) (b.f n) (u.f n) (v.f n) (square_f a b u v w n) (ha n) (hjoint n)
        (hoverlap n))
end Mathoverflow1973
end
end
section
open Set Function Filter Manifold Topology
open scoped BigOperators CategoryTheory Complex.UnitDisc ComplexConjugate ContDiff ContinuousMap
  Convolution ENNReal EuclideanSpace Fin.NatCast InnerProductSpace Interval Matrix MatrixGroups
  Modular NNReal Pointwise RealInnerProductSpace TensorProduct UniformConvergence Uniformity
  UpperHalfPlane
universe u v
noncomputable section
namespace Mathoverflow1973
section SimplexSet
variable (S : Type*) (ι : Type*) [Semiring S] [PartialOrder S] [Fintype ι]
private def SimplexSet : Set (ι → S) :=
  { f | (∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1 }
private theorem SimplexSet.convex [IsOrderedRing S] : Convex S (SimplexSet S ι) := by
  refine fun f hf g hg a b ha hb hab => ⟨fun x => ?_, ?_⟩
  · apply_rules [add_nonneg, mul_nonneg, hf.1, hg.1]
  · simp_rw [Pi.add_apply, Pi.smul_apply]
    rwa [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hf.2, hg.2, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one]
variable {S ι}
private theorem SimplexSet.mem_Icc [IsOrderedAddMonoid S] {f : ι → S} (hf : f ∈ SimplexSet S ι)
    (x : ι) : f x ∈ Set.Icc (0 : S) 1 :=
  ⟨hf.1 x, hf.2 ▸ Finset.single_le_sum (fun y _ => hf.1 y) (Finset.mem_univ x)⟩
private theorem SimplexSet.single_mem [DecidableEq ι] [ZeroLEOneClass S] (i : ι) :
    Pi.single i 1 ∈ SimplexSet S ι :=
  ⟨le_update_iff.2 ⟨zero_le_one, fun _ _ => le_rfl⟩, by simp⟩
namespace SimplexSet
private instance : FunLike (SimplexSet S ι) ι S where
  coe s := s.val
  coe_injective := Subtype.val_injective
private theorem ext {s t : SimplexSet S ι} (h : (s : ι → S) = t) : s = t :=
  Subtype.ext h
@[simp]
private theorem zero_le (s : SimplexSet S ι) (x : ι) : 0 ≤ s x :=
  s.2.1 x
@[simp]
private theorem sum_eq_one (s : SimplexSet S ι) : ∑ x, s x = 1 :=
  s.2.2
@[simp]
private theorem add_eq_one (s : SimplexSet S (Fin 2)) : s 0 + s 1 = 1 := by
  simpa only [Fin.sum_univ_two] using sum_eq_one s
section OrderedRing
variable [IsOrderedRing S] {κ : Type*} [Fintype κ]
@[simp]
private theorem le_one (s : SimplexSet S ι) (x : ι) : s x ≤ 1 := by
  rw [← sum_eq_one s]
  exact Finset.single_le_sum (by simp) (by simp)
private theorem image_linearMap (f : ι → κ) :
    Set.image (FunOnFinite.linearMap S S f) (SimplexSet S ι) ⊆ SimplexSet S κ := by
  classical
  rintro _ ⟨s, ⟨hs₀, hs₁⟩, rfl⟩
  refine ⟨fun y => ?_, ?_⟩
  · rw [FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_nonneg (by aesop)
  · simp only [FunOnFinite.linearMap_apply_apply, ← hs₁]
    exact Finset.sum_fiberwise Finset.univ f s
private noncomputable def map (f : ι → κ) (s : SimplexSet S ι) : SimplexSet S κ :=
  ⟨FunOnFinite.linearMap S S f s, image_linearMap f (by aesop)⟩
@[simp]
private theorem map_coe (f : ι → κ) (s : SimplexSet S ι) :
    ⇑(map f s) = FunOnFinite.linearMap S S f s :=
  rfl
private theorem map_comp_apply {μ : Type*} [Fintype μ] (f : ι → κ) (g : κ → μ)
    (x : SimplexSet S ι) : map g (map f x) = map (g.comp f) x := by
  exact stdSimplex.map_comp_apply f g (show stdSimplex S ι from x)
private abbrev vertex [DecidableEq ι] (x : ι) : SimplexSet S ι :=
  ⟨Pi.single x 1, single_mem x⟩
@[simp]
private theorem vertex_coe [DecidableEq ι] (x : ι) : ⇑(vertex (S := S) x) = Pi.single x 1 :=
  rfl
@[simp]
private theorem map_vertex [DecidableEq ι] [DecidableEq κ] (f : ι → κ) (x : ι) :
    map (S := S) f (vertex x) = vertex (f x) := by
  exact stdSimplex.map_vertex (S := S) f x
private theorem continuous_map [TopologicalSpace S] [IsTopologicalSemiring S] (f : ι → κ) :
    Continuous (map (S := S) f) :=
  Continuous.subtype_mk ((FunOnFinite.continuous_linearMap S S f).comp continuous_induced_dom) _
private theorem vertex_injective [Nontrivial S] [DecidableEq ι] :
    Function.Injective (vertex (S := S) (ι := ι)) := by
  intro x y h
  replace h := DFunLike.congr_fun h x
  by_contra!
  simp [Pi.single_eq_of_ne this] at h
private instance [Nonempty ι] : Nonempty (SimplexSet S ι) := by
  classical
  exact ⟨vertex (Classical.arbitrary _)⟩
private instance [Subsingleton ι] : Subsingleton (SimplexSet S ι) where
  allEq s t := by
    ext i
    have (u : SimplexSet S ι) : u i = 1 := by
      rw [← sum_eq_one u, Finset.sum_eq_single i _ (by simp)]
      intro j _ hj
      exact (hj (Subsingleton.elim j i)).elim
    exact (this s).trans (this t).symm
private instance [Unique ι] : Unique (SimplexSet S ι) where
  default := ⟨1, by simp, by simp⟩
  uniq := by subsingleton
@[simp]
private theorem eq_one_of_unique [Unique ι] (s : SimplexSet S ι) (x : ι) : s x = 1 := by
  obtain rfl : s = default := by subsingleton
  rfl
end OrderedRing
section Real
variable (ι)
private theorem isClosed : IsClosed (SimplexSet ℝ ι) := by
  have : SimplexSet ℝ ι = (⋂ x, { f | 0 ≤ f x }) ∩ { f | ∑ x, f x = 1 } := by
    ext f
    simp only [SimplexSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [this]
  apply IsClosed.inter
  · apply isClosed_iInter
    exact fun i => isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_eq (by fun_prop) continuous_const
private theorem subset_Icc : SimplexSet ℝ ι ⊆ Set.Icc 0 1 := by
  intro f h
  rw [← Set.pi_univ_Icc, Set.univ_pi_eq_iInter, Set.mem_iInter]
  simpa using fun i => mem_Icc h i
private instance : CompactSpace (SimplexSet ℝ ι) :=
  isCompact_iff_compactSpace.mp <|
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed ι) (subset_Icc ι)
private theorem subset_closedBall : SimplexSet ℝ ι ⊆ Metric.closedBall 0 1 := fun f hf => by
  rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
  intro x
  rw [Pi.zero_apply, Real.dist_0_eq_abs, abs_of_nonneg <| hf.1 x]
  exact (mem_Icc hf x).2
private theorem isBounded : Bornology.IsBounded (SimplexSet ℝ ι) :=
  (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, subset_closedBall ι⟩
private instance [Nonempty ι] : PathConnectedSpace (SimplexSet ℝ ι) :=
  isPathConnected_iff_pathConnectedSpace.1 <|
    (convex ℝ ι).isPathConnected (by
      classical
      exact ⟨_, single_mem (Classical.arbitrary ι)⟩)
variable {ι}
private theorem diam_le : Metric.diam (SimplexSet ℝ ι) ≤ 1 :=
  Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy =>
    (dist_pi_le_iff zero_le_one).2 fun i => by
      have hx := mem_Icc hx i
      have hy := mem_Icc hy i
      grind [Real.dist_eq]
private noncomputable def barycenter [Nonempty ι] : SimplexSet ℝ ι :=
  ⟨fun _ => (Fintype.card ι : ℝ)⁻¹, by simp [SimplexSet]⟩
@[simp]
private theorem barycenter_apply [Nonempty ι] (x : ι) :
    (barycenter : SimplexSet ℝ ι).val x = (Fintype.card ι : ℝ)⁻¹ :=
  rfl
private noncomputable def homeomorphUnitInterval : SimplexSet ℝ (Fin 2) ≃ₜ unitInterval where
  toFun f :=
    ⟨f.1 1, f.2.1 _, f.2.2 ▸ Finset.single_le_sum (fun i _ => f.2.1 i) (Finset.mem_univ _)⟩
  invFun x := ⟨![1 - x, x], Fin.forall_fin_two.2 ⟨sub_nonneg.2 x.2.2, x.2.1⟩, by simp⟩
  left_inv f :=
    Subtype.ext <| funext <| Fin.forall_fin_two.2 <| by
      simp [← (show f.1 0 + f.1 1 = 1 by simpa using f.2.2)]
  right_inv x := Subtype.ext rfl
  continuous_toFun := .subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact
      continuous_pi <|
        Fin.forall_fin_two.2 ⟨continuous_const.sub continuous_subtype_val, continuous_subtype_val⟩
@[simp]
private theorem homeomorphUnitInterval_zero :
    homeomorphUnitInterval (vertex (S := ℝ) (0 : Fin 2)) = 0 :=
  rfl
@[simp]
private theorem homeomorphUnitInterval_one :
    homeomorphUnitInterval (vertex (S := ℝ) (1 : Fin 2)) = 1 :=
  rfl
end Real
end SimplexSet
end SimplexSet
private abbrev FirstHurewicz.Simplex (n : ℕ) :=
  SimplexSet ℝ (Fin (n + 1))
private def FirstHurewicz.simplexFace (n : ℕ) (i : Fin (n + 2)) : C(Simplex n, Simplex (n + 1)) :=
  ⟨SimplexSet.map (SimplexCategory.δ i).toOrderHom,
    SimplexSet.continuous_map (SimplexCategory.δ i).toOrderHom⟩
private theorem FirstHurewicz.simplexFace_apply (n : ℕ) (i : Fin (n + 2)) (s : Simplex n) :
    simplexFace n i s = SimplexSet.map i.succAbove s :=
  rfl
private def FirstHurewicz.simplexCoordinate (n : ℕ) (i : Fin (n + 1)) : C(Simplex n, unitInterval)
    where
  toFun s := ⟨s i, SimplexSet.zero_le s i, SimplexSet.le_one s i⟩
  continuous_toFun := ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
@[simp]
private theorem FirstHurewicz.simplexFace_apply_self (n : ℕ) (i : Fin (n + 2)) (s : Simplex n) :
    simplexFace n i s i = 0 := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove (s : Fin (n + 1) → ℝ) i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_zero
  intro k hk
  exact False.elim (Fin.succAbove_ne i k (Finset.mem_filter.mp hk).2)
@[simp]
private theorem FirstHurewicz.simplexFace_apply_succAbove (n : ℕ) (i : Fin (n + 2)) (s : Simplex n)
    (k : Fin (n + 1)) : simplexFace n i s (i.succAbove k) = s k := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove (s : Fin (n + 1) → ℝ) (i.succAbove k) = s k
  simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_right_injective.eq_iff,
    Finset.sum_filter]
private theorem FirstHurewicz.simplexFace_one_zero (s : Simplex 1) :
    (simplexFace 1 0 s : Fin 3 → ℝ) = ![0, s 0, s 1] := by
  funext k
  fin_cases k
  · exact simplexFace_apply_self 1 0 s
  · exact simplexFace_apply_succAbove 1 0 s 0
  · exact simplexFace_apply_succAbove 1 0 s 1
private theorem FirstHurewicz.simplexFace_one_one (s : Simplex 1) :
    (simplexFace 1 1 s : Fin 3 → ℝ) = ![s 0, 0, s 1] := by
  funext k
  fin_cases k
  · exact simplexFace_apply_succAbove 1 1 s 0
  · exact simplexFace_apply_self 1 1 s
  · exact simplexFace_apply_succAbove 1 1 s 1
private theorem FirstHurewicz.simplexFace_one_two (s : Simplex 1) :
    (simplexFace 1 2 s : Fin 3 → ℝ) = ![s 0, s 1, 0] := by
  funext k
  fin_cases k
  · exact simplexFace_apply_succAbove 1 2 s 0
  · exact simplexFace_apply_succAbove 1 2 s 1
  · exact simplexFace_apply_self 1 2 s
private theorem FirstHurewicz.simplexZero_eq_vertex (s : Simplex 0) :
    s = SimplexSet.vertex (S := ℝ) (0 : Fin 1) := by
  let : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
  apply Subtype.ext
  funext k
  fin_cases k
  change s 0 = 1
  exact SimplexSet.eq_one_of_unique (s : SimplexSet ℝ (Fin 1)) (0 : Fin 1)
@[simp]
private theorem FirstHurewicz.simplexFace_zero_zero (s : Simplex 0) :
    simplexFace 0 0 s = SimplexSet.vertex (S := ℝ) (1 : Fin 2) := by
  rw [simplexZero_eq_vertex s, simplexFace_apply, SimplexSet.map_vertex]
  rfl
@[simp]
private theorem FirstHurewicz.simplexFace_zero_one (s : Simplex 0) :
    simplexFace 0 1 s = SimplexSet.vertex (S := ℝ) (0 : Fin 2) := by
  rw [simplexZero_eq_vertex s, simplexFace_apply, SimplexSet.map_vertex]
  rfl
private def FirstHurewicz.pathSimplex {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) :
    C(Simplex 1, X) :=
  p.toContinuousMap.comp
    ⟨SimplexSet.homeomorphUnitInterval, SimplexSet.homeomorphUnitInterval.continuous⟩
@[simp]
private theorem FirstHurewicz.pathSimplex_vertex_zero {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) : pathSimplex p (SimplexSet.vertex (S := ℝ) (0 : Fin 2)) = x := by
  change p (SimplexSet.homeomorphUnitInterval _) = x
  rw [SimplexSet.homeomorphUnitInterval_zero, p.source]
@[simp]
private theorem FirstHurewicz.pathSimplex_vertex_one {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) : pathSimplex p (SimplexSet.vertex (S := ℝ) (1 : Fin 2)) = y := by
  change p (SimplexSet.homeomorphUnitInterval _) = y
  rw [SimplexSet.homeomorphUnitInterval_one, p.target]
@[simp]
private theorem FirstHurewicz.pathSimplex_face_zero {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) : (pathSimplex p).comp (simplexFace 0 0) = ContinuousMap.const (Simplex 0) y :=
  by
  apply ContinuousMap.ext
  intro s
  change pathSimplex p (simplexFace 0 0 s) = y
  rw [simplexFace_zero_zero, pathSimplex_vertex_one]
@[simp]
private theorem FirstHurewicz.pathSimplex_face_one {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) : (pathSimplex p).comp (simplexFace 0 1) = ContinuousMap.const (Simplex 0) x :=
  by
  apply ContinuousMap.ext
  intro s
  change pathSimplex p (simplexFace 0 1 s) = x
  rw [simplexFace_zero_one, pathSimplex_vertex_zero]
private def FirstHurewicz.simplexPath {X : Type*} [TopologicalSpace X] (σ : C(Simplex 1, X)) :
    Path (σ (SimplexSet.vertex (S := ℝ) (0 : Fin 2))) (σ (SimplexSet.vertex (S := ℝ) (1 : Fin 2)))
    where
  toFun t := σ (SimplexSet.homeomorphUnitInterval.symm t)
  continuous_toFun := σ.continuous.comp SimplexSet.homeomorphUnitInterval.symm.continuous
  source' :=
    congrArg σ
      (SimplexSet.homeomorphUnitInterval.symm_apply_eq.mpr
        SimplexSet.homeomorphUnitInterval_zero.symm)
  target' :=
    congrArg σ
      (SimplexSet.homeomorphUnitInterval.symm_apply_eq.mpr
        SimplexSet.homeomorphUnitInterval_one.symm)
@[simp]
private theorem FirstHurewicz.pathSimplex_simplexPath {X : Type*} [TopologicalSpace X]
    (σ : C(Simplex 1, X)) : pathSimplex (simplexPath σ) = σ := by
  apply ContinuousMap.ext
  intro s
  change σ (SimplexSet.homeomorphUnitInterval.symm (SimplexSet.homeomorphUnitInterval s)) = σ s
  rw [Homeomorph.symm_apply_apply]
private def FirstHurewicz.concatTime : C(Simplex 2, unitInterval)
    where
  toFun
    s :=
    ⟨s 1 / 2 + s 2, by
      have h0 := SimplexSet.zero_le s 0
      have h1 := SimplexSet.zero_le s 1
      have h2 := SimplexSet.zero_le s 2
      have hs := SimplexSet.sum_eq_one s
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs
      change s 0 + (s 1 + s 2) = 1 at hs
      constructor <;> linarith⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact
      ((continuous_apply (1 : Fin 3)).comp continuous_subtype_val).div_const 2 |>.add
        ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val)
private def FirstHurewicz.concatSimplex {X : Type*} [TopologicalSpace X] {x y z : X} (p : Path x y)
    (q : Path y z) : C(Simplex 2, X) :=
  (p.trans q).toContinuousMap.comp concatTime
private theorem FirstHurewicz.concatSimplex_apply {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (q : Path y z) (s : Simplex 2) :
    concatSimplex p q s = (p.trans q).extend (s 1 / 2 + s 2) :=
  (Path.extend_apply (p.trans q) (concatTime s).property).symm
@[simp]
private theorem FirstHurewicz.concatSimplex_face_zero {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (q : Path y z) : (concatSimplex p q).comp (simplexFace 1 0) = pathSimplex q := by
  apply ContinuousMap.ext
  intro s
  change concatSimplex p q (simplexFace 1 0 s) = pathSimplex q s
  rw [concatSimplex_apply]
  have h1 : simplexFace 1 0 s 1 = s 0 := simplexFace_apply_succAbove 1 0 s 0
  have h2 : simplexFace 1 0 s 2 = s 1 := simplexFace_apply_succAbove 1 0 s 1
  rw [h1, h2]
  have hs := SimplexSet.add_eq_one s
  have hnonneg := SimplexSet.zero_le s 1
  rw [Path.extend_trans_of_half_le p q (show 1 / 2 ≤ s 0 / 2 + s 1 by linarith)]
  have he : 2 * (s 0 / 2 + s 1) - 1 = s 1 := by linarith
  rw [he]
  exact Path.extend_apply q (simplexCoordinate 1 1 s).property
@[simp]
private theorem FirstHurewicz.concatSimplex_face_one {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (q : Path y z) :
    (concatSimplex p q).comp (simplexFace 1 1) = pathSimplex (p.trans q) := by
  apply ContinuousMap.ext
  intro s
  change concatSimplex p q (simplexFace 1 1 s) = pathSimplex (p.trans q) s
  rw [concatSimplex_apply, simplexFace_apply_self]
  have h2 : simplexFace 1 1 s 2 = s 1 := simplexFace_apply_succAbove 1 1 s 1
  rw [h2, zero_div, zero_add]
  exact Path.extend_apply (p.trans q) (simplexCoordinate 1 1 s).property
@[simp]
private theorem FirstHurewicz.concatSimplex_face_two {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (q : Path y z) : (concatSimplex p q).comp (simplexFace 1 2) = pathSimplex p := by
  apply ContinuousMap.ext
  intro s
  change concatSimplex p q (simplexFace 1 2 s) = pathSimplex p s
  rw [concatSimplex_apply, simplexFace_apply_self]
  have h1 : simplexFace 1 2 s 1 = s 1 := simplexFace_apply_succAbove 1 2 s 1
  rw [h1, add_zero]
  have hle := SimplexSet.le_one s 1
  rw [Path.extend_trans_of_le_half p q (show s 1 / 2 ≤ 1 / 2 by linarith)]
  rw [show 2 * (s 1 / 2) = s 1 by ring]
  exact Path.extend_apply p (simplexCoordinate 1 1 s).property
abbrev FirstHurewicz.singularComplex (X : Type) [TopologicalSpace X] :
    ChainComplex (ModuleCat ℤ) ℕ :=
  (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)
abbrev FirstHurewicz.Chains (X : Type) [TopologicalSpace X] (n : ℕ) :=
  (singularComplex X).X n
abbrev FirstHurewicz.SingularH1 (X : Type) [TopologicalSpace X] :=
  (singularComplex X).homology 1
private abbrev FirstHurewicz.SingularSimplex (X : Type) [TopologicalSpace X] (n : ℕ) :=
  C(SimplexSet ℝ (Fin (n + 1)), X)
private abbrev FirstHurewicz.simplexIndexEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    SingularSimplex X n ≃
      (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk n)) :=
  ((TopCat.of X).toSSetObjEquiv (.op (SimplexCategory.mk n))).symm
private def
    FirstHurewicz.simplexIndex (X : Type) [TopologicalSpace X] (n : ℕ) (σ : SingularSimplex X n) :
    (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk (n))) :=
  simplexIndexEquiv X n σ
private def
    FirstHurewicz.simplexChain (X : Type) [TopologicalSpace X] (n : ℕ) (σ : SingularSimplex X n) :
    Chains X n :=
  ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) (simplexIndex X n σ)) 1
private abbrev
    FirstHurewicz.boundaryOne (X : Type) [TopologicalSpace X] : Chains X 1 →ₗ[ℤ] Chains X 0 :=
  (singularComplex X).d 1 0 |>.hom
private abbrev
    FirstHurewicz.boundaryTwo (X : Type) [TopologicalSpace X] : Chains X 2 →ₗ[ℤ] Chains X 1 :=
  (singularComplex X).d 2 1 |>.hom
private theorem FirstHurewicz.simplexIndex_face (X : Type) [TopologicalSpace X] (n : ℕ)
    (σ : SingularSimplex X (n + 1)) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i (simplexIndex X (n + 1) σ) =
      simplexIndex X n (σ.comp (simplexFace n i)) := by
  exact TopCat.toSSetObjEquiv_symm_naturality (X := TopCat.of X) (SimplexCategory.δ i) σ
private theorem FirstHurewicz.boundary_simplex (X : Type) [TopologicalSpace X] (n : ℕ)
    (σ : SingularSimplex X (n + 1)) :
    (singularComplex X).d (n + 1) n (simplexChain X (n + 1) σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • simplexChain X n (σ.comp (simplexFace n i)) := by
  have h :=
    (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex_d (R := ModuleCat.of ℤ ℤ)
      (simplexIndex X (n + 1) σ)
  let ev : (ModuleCat.of ℤ ℤ ⟶ Chains X n) →+ Chains X n :=
    { toFun := fun f => f.hom 1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he := congrArg ev h
  rw [map_sum] at he
  simp only [map_zsmul, simplexIndex_face] at he
  exact he
private theorem FirstHurewicz.boundaryOne_simplex (X : Type) [TopologicalSpace X]
    (σ : SingularSimplex X 1) :
    boundaryOne X (simplexChain X 1 σ) =
      simplexChain X 0 (σ.comp (simplexFace 0 0)) - simplexChain X 0 (σ.comp (simplexFace 0 1)) :=
  by simpa [Fin.sum_univ_succ, sub_eq_add_neg] using boundary_simplex X 0 σ
private theorem FirstHurewicz.boundaryTwo_simplex (X : Type) [TopologicalSpace X]
    (σ : SingularSimplex X 2) :
    boundaryTwo X (simplexChain X 2 σ) =
      simplexChain X 1 (σ.comp (simplexFace 1 0)) - simplexChain X 1 (σ.comp (simplexFace 1 1)) +
        simplexChain X 1 (σ.comp (simplexFace 1 2)) := by
  simpa [Fin.sum_univ_succ, sub_eq_add_neg, add_assoc] using boundary_simplex X 1 σ
private def
    FirstHurewicz.chainLift (X : Type) [TopologicalSpace X] (n : ℕ) {M : Type} [AddCommGroup M]
    [Module ℤ M] (f : SingularSimplex X n → M) : Chains X n →ₗ[ℤ] M :=
  (CategoryTheory.Limits.Sigma.desc
        (fun s : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk (n))) =>
          ModuleCat.ofHom
            (LinearMap.toSpanSingleton ℤ M
              (f ((simplexIndexEquiv X n).symm s)))) :
      Chains X n ⟶ ModuleCat.of ℤ M).hom
@[simp]
private theorem FirstHurewicz.chainLift_simplex (X : Type) [TopologicalSpace X] (n : ℕ) {M : Type}
    [AddCommGroup M] [Module ℤ M] (f : SingularSimplex X n → M) (σ : SingularSimplex X n) :
    chainLift X n f (simplexChain X n σ) = f σ := by
  have h :=
    CategoryTheory.Limits.Sigma.ι_desc
      (fun s : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk (n))) =>
        ModuleCat.ofHom
          (LinearMap.toSpanSingleton ℤ M
            (f ((simplexIndexEquiv X n).symm s))))
      (simplexIndex X n σ)
  have he := congrArg (fun g : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ M => g.hom 1) h
  change
    chainLift X n f (simplexChain X n σ) =
      (LinearMap.toSpanSingleton ℤ M
          (f ((simplexIndexEquiv X n).symm (simplexIndex X n σ))))
        1 at he
  simpa only [LinearMap.toSpanSingleton_apply_one, simplexIndex, Equiv.symm_apply_apply] using he
private theorem FirstHurewicz.chainMap_ext (X : Type) [TopologicalSpace X] (n : ℕ) {M : Type}
    [AddCommGroup M] [Module ℤ M] {f g : Chains X n →ₗ[ℤ] M}
    (h : ∀ σ : SingularSimplex X n, f (simplexChain X n σ) = g (simplexChain X n σ)) : f = g := by
  have hcat : (ModuleCat.ofHom f : Chains X n ⟶ ModuleCat.of ℤ M) = ModuleCat.ofHom g := by
    apply SSet.chainComplex_hom_ext
    intro s
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change
      f (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) s).hom 1) =
        g (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) s).hom 1)
    have hs := h ((simplexIndexEquiv X n).symm s)
    simpa only [simplexChain, simplexIndex, Equiv.apply_symm_apply] using hs
  exact congrArg ModuleCat.Hom.hom hcat
abbrev FirstHurewicz.ChainHomology.ShortCycle
    (S : CategoryTheory.ShortComplex (ModuleCat.{0} ℤ)) :=
  LinearMap.ker S.g.hom
local instance FirstHurewicz.ChainHomology.shortCycleModule
    (S : CategoryTheory.ShortComplex (ModuleCat.{0} ℤ)) : Module ℤ (ShortCycle S) :=
  (LinearMap.ker S.g.hom).module
private abbrev FirstHurewicz.ChainHomology.ShortBoundaries
    (S : CategoryTheory.ShortComplex (ModuleCat.{0} ℤ)) : Submodule ℤ (ShortCycle S) :=
  LinearMap.range S.moduleCatToCycles
private def FirstHurewicz.ChainHomology.shortCycleClass
    (S : CategoryTheory.ShortComplex (ModuleCat.{0} ℤ)) : ShortCycle S →ₗ[ℤ] S.homology :=
  S.moduleCatHomologyIso.inv.hom.comp (ShortBoundaries S).mkQ
private theorem FirstHurewicz.ChainHomology.shortCycleClass_surjective
    (S : CategoryTheory.ShortComplex (ModuleCat.{0} ℤ)) :
    Function.Surjective (shortCycleClass S) :=
  ((ModuleCat.epi_iff_surjective S.moduleCatHomologyIso.inv).mp inferInstance).comp
    (ShortBoundaries S).mkQ_surjective
private theorem FirstHurewicz.ChainHomology.shortCycleClass_eq_zero_iff
    (S : CategoryTheory.ShortComplex (ModuleCat.{0} ℤ)) (c : ShortCycle S) :
    shortCycleClass S c = 0 ↔ ∃ b : S.X₁, S.f b = c.1 := by
  have hinj : Function.Injective S.moduleCatHomologyIso.inv :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  constructor
  · intro h
    have hq : (Submodule.Quotient.mk c : ShortCycle S ⧸ ShortBoundaries S) = 0 :=
      hinj (h.trans S.moduleCatHomologyIso.inv.hom.map_zero.symm)
    obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero (ShortBoundaries S)).mp hq
    exact ⟨b, congrArg Subtype.val hb⟩
  · rintro ⟨b, hb⟩
    have hc : c ∈ ShortBoundaries S := ⟨b, Subtype.ext hb⟩
    have hq := (Submodule.Quotient.mk_eq_zero (ShortBoundaries S)).mpr hc
    exact
      (congrArg S.moduleCatHomologyIso.inv.hom hq).trans S.moduleCatHomologyIso.inv.hom.map_zero
private abbrev FirstHurewicz.ChainHomology.ShortOpchains
    (S : CategoryTheory.ShortComplex (ModuleCat.{0} ℤ)) :=
  S.X₂ ⧸ LinearMap.range S.f.hom
local instance FirstHurewicz.ChainHomology.shortOpchainsModule
    (S : CategoryTheory.ShortComplex (ModuleCat.{0} ℤ)) : Module ℤ (ShortOpchains S) :=
  Submodule.Quotient.module (LinearMap.range S.f.hom)
private def FirstHurewicz.ChainHomology.shortHomologyToChainClass
    (S : CategoryTheory.ShortComplex (ModuleCat.{0} ℤ)) : S.homology →ₗ[ℤ] ShortOpchains S :=
  (S.homologyι ≫ S.moduleCatOpcyclesIso.hom).hom
private theorem FirstHurewicz.ChainHomology.shortHomologyToChainClass_injective
    (S : CategoryTheory.ShortComplex (ModuleCat.{0} ℤ)) :
    Function.Injective (shortHomologyToChainClass S) :=
  (ModuleCat.mono_iff_injective (S.homologyι ≫ S.moduleCatOpcyclesIso.hom)).mp inferInstance
private theorem FirstHurewicz.ChainHomology.shortHomologyToChainClass_cycleClass
    (S : CategoryTheory.ShortComplex (ModuleCat.{0} ℤ)) (c : ShortCycle S) :
    shortHomologyToChainClass S (shortCycleClass S c) =
      (Submodule.Quotient.mk c.1 : ShortOpchains S) := by
  have hcat :
    S.moduleCatLeftHomologyData.π ≫
        S.moduleCatHomologyIso.inv ≫ S.homologyι ≫ S.moduleCatOpcyclesIso.hom =
      S.moduleCatLeftHomologyData.i ≫ ModuleCat.ofHom (LinearMap.range S.f.hom).mkQ := by
    rw [← S.moduleCatCyclesIso_inv_π_assoc, S.homology_π_ι_assoc,
      S.moduleCatCyclesIso_inv_iCycles_assoc, S.pOpcycles_comp_moduleCatOpcyclesIso_hom]
  exact congrArg (fun f => f.hom c) hcat
abbrev FirstHurewicz.ChainHomology.Cycle1 (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  ShortCycle (K.sc 1)
private abbrev FirstHurewicz.ChainHomology.Boundaries1 (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) :
    Submodule ℤ (Cycle1 K) :=
  ShortBoundaries (K.sc 1)
def FirstHurewicz.ChainHomology.cycleClass (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) :
    Cycle1 K →ₗ[ℤ] K.homology 1 :=
  shortCycleClass (K.sc 1)
private theorem
    FirstHurewicz.ChainHomology.cycleClass_surjective (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) :
    Function.Surjective (cycleClass K) :=
  shortCycleClass_surjective (K.sc 1)
private def FirstHurewicz.ChainHomology.mkCycle1 (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (z : K.X 1)
    (hz : (K.d 1 0).hom z = 0) : Cycle1 K :=
  ⟨z, by
    change (K.d 1 ((ComplexShape.down ℕ).next 1)).hom z = 0
    have hn : (ComplexShape.down ℕ).next 1 = 0 := (ComplexShape.down ℕ).next_eq' (by simp)
    rw [hn]
    exact hz⟩
private theorem
    FirstHurewicz.ChainHomology.cycleClass_eq_zero_iff (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    (c : Cycle1 K) : cycleClass K c = 0 ↔ ∃ b : K.X 2, (K.d 2 1).hom b = c.1 := by
  change shortCycleClass (K.sc 1) c = 0 ↔ _
  rw [shortCycleClass_eq_zero_iff]
  change
    (∃ b : K.X ((ComplexShape.down ℕ).prev 1),
        (K.d ((ComplexShape.down ℕ).prev 1) 1).hom b = c.1) ↔
      _
  have hp : (ComplexShape.down ℕ).prev 1 = 2 := (ComplexShape.down ℕ).prev_eq' (by simp)
  rw [hp]
private def FirstHurewicz.ChainHomology.boundaryCycle1 (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    (b : K.X 2) : Cycle1 K :=
  mkCycle1 K ((K.d 2 1).hom b) (congrArg (fun f : K.X 2 ⟶ K.X 0 => f.hom b) (K.d_comp_d 2 1 0))
private abbrev FirstHurewicz.ChainHomology.Opchains (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  K.X 1 ⧸ LinearMap.range (K.d 2 1).hom
local instance FirstHurewicz.ChainHomology.opchainsModule (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) :
    Module ℤ (Opchains K) :=
  Submodule.Quotient.module (LinearMap.range (K.d 2 1).hom)
private def FirstHurewicz.ChainHomology.chainClass (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) :
    K.X 1 →ₗ[ℤ] Opchains K :=
  (LinearMap.range (K.d 2 1).hom).mkQ
@[simp]
private theorem
    FirstHurewicz.ChainHomology.chainClass_boundary (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    (b : K.X 2) : chainClass K ((K.d 2 1).hom b) = 0 :=
  (Submodule.Quotient.mk_eq_zero (LinearMap.range (K.d 2 1).hom)).mpr ⟨b, rfl⟩
private theorem FirstHurewicz.ChainHomology.chainClass_eq_iff (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    (x y : K.X 1) : chainClass K x = chainClass K y ↔ ∃ b : K.X 2, (K.d 2 1).hom b = x - y :=
  Submodule.Quotient.eq _
private theorem FirstHurewicz.ChainHomology.range_sc_one_f (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) :
    LinearMap.range (K.sc 1).f.hom = LinearMap.range (K.d 2 1).hom := by
  change LinearMap.range (K.d ((ComplexShape.down ℕ).prev 1) 1).hom = _
  have hp : (ComplexShape.down ℕ).prev 1 = 2 := (ComplexShape.down ℕ).prev_eq' (by simp)
  rw [hp]
private def FirstHurewicz.ChainHomology.opchainsEquiv (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) :
    ShortOpchains (K.sc 1) ≃ₗ[ℤ] Opchains K :=
  Submodule.quotEquivOfEq _ _ (range_sc_one_f K)
private def
    FirstHurewicz.ChainHomology.homologyToChainClass (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) :
    K.homology 1 →ₗ[ℤ] Opchains K :=
  (opchainsEquiv K).toLinearMap.comp (shortHomologyToChainClass (K.sc 1))
private theorem FirstHurewicz.ChainHomology.homologyToChainClass_injective
    (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) : Function.Injective (homologyToChainClass K) :=
  (opchainsEquiv K).injective.comp (shortHomologyToChainClass_injective (K.sc 1))
@[simp]
private theorem FirstHurewicz.ChainHomology.homologyToChainClass_cycleClass
    (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (c : Cycle1 K) :
    homologyToChainClass K (cycleClass K c) = chainClass K c.1 := by
  change opchainsEquiv K (shortHomologyToChainClass (K.sc 1) (shortCycleClass (K.sc 1) c)) = _
  rw [shortHomologyToChainClass_cycleClass]
  rfl
private theorem
    FirstHurewicz.ChainHomology.boundaries1_le_ker (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    {M : Type*} [AddCommGroup M] [Module ℤ M] (f : Cycle1 K →ₗ[ℤ] M)
    (hf : ∀ b : K.X 2, f (boundaryCycle1 K b) = 0) : Boundaries1 K ≤ LinearMap.ker f := by
  rintro c ⟨b, hb⟩
  have hc : cycleClass K c = 0 :=
    (shortCycleClass_eq_zero_iff (K.sc 1) c).mpr ⟨b, congrArg Subtype.val hb⟩
  obtain ⟨b', hb'⟩ := (cycleClass_eq_zero_iff K c).mp hc
  have he : boundaryCycle1 K b' = c := Subtype.ext hb'
  exact (congrArg f he).symm.trans (hf b')
private def
    FirstHurewicz.ChainHomology.homologyDesc (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) {M : Type*}
    [AddCommGroup M] [Module ℤ M] (f : Cycle1 K →ₗ[ℤ] M)
    (hf : ∀ b : K.X 2, f (boundaryCycle1 K b) = 0) : K.homology 1 →ₗ[ℤ] M :=
  ((Boundaries1 K).liftQ f (boundaries1_le_ker K f hf)).comp (K.sc 1).moduleCatHomologyIso.hom.hom
@[simp]
private theorem
    FirstHurewicz.ChainHomology.homologyDesc_cycleClass (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    {M : Type*} [AddCommGroup M] [Module ℤ M] (f : Cycle1 K →ₗ[ℤ] M)
    (hf : ∀ b : K.X 2, f (boundaryCycle1 K b) = 0) (c : Cycle1 K) :
    homologyDesc K f hf (cycleClass K c) = f c := by
  have h :=
    congrArg (fun q => q.hom (Submodule.Quotient.mk c)) (K.sc 1).moduleCatHomologyIso.inv_hom_id
  exact congrArg ((Boundaries1 K).liftQ f (boundaries1_le_ker K f hf)) h
abbrev FirstHurewicz.Cycles1 (X : Type) [TopologicalSpace X] :=
  ChainHomology.Cycle1 (singularComplex X)
instance FirstHurewicz.cycles1Module (X : Type) [TopologicalSpace X] : Module ℤ (Cycles1 X) :=
  ChainHomology.shortCycleModule ((singularComplex X).sc 1)
private def FirstHurewicz.cycleVal (X : Type) [TopologicalSpace X] : Cycles1 X →ₗ[ℤ] Chains X 1 :=
  (LinearMap.ker ((singularComplex X).sc 1).g.hom).subtype
private def FirstHurewicz.mkCycle1 (X : Type) [TopologicalSpace X] (c : Chains X 1)
    (hc : boundaryOne X c = 0) : Cycles1 X :=
  ChainHomology.mkCycle1 (singularComplex X) c hc
private theorem FirstHurewicz.cycles1_boundary (X : Type) [TopologicalSpace X] (c : Cycles1 X) :
    boundaryOne X c.1 = 0 := by
  have hc := c.2
  change ((singularComplex X).d 1 ((ComplexShape.down ℕ).next 1)).hom c.1 = 0 at hc
  have hn : (ComplexShape.down ℕ).next 1 = 0 := (ComplexShape.down ℕ).next_eq' (by simp)
  rw [hn] at hc
  exact hc
abbrev FirstHurewicz.cycleClass (X : Type) [TopologicalSpace X] : Cycles1 X →ₗ[ℤ] SingularH1 X :=
  ChainHomology.cycleClass (singularComplex X)
private theorem FirstHurewicz.cycleClass_surjective (X : Type) [TopologicalSpace X] :
    Function.Surjective (cycleClass X) :=
  ChainHomology.cycleClass_surjective (singularComplex X)
private def
    FirstHurewicz.boundaryCycle (X : Type) [TopologicalSpace X] (b : Chains X 2) : Cycles1 X :=
  ChainHomology.boundaryCycle1 (singularComplex X) b
private abbrev FirstHurewicz.Opchains (X : Type) [TopologicalSpace X] :=
  ChainHomology.Opchains (singularComplex X)
private instance
    FirstHurewicz.opchainsModule (X : Type) [TopologicalSpace X] : Module ℤ (Opchains X) :=
  ChainHomology.opchainsModule (singularComplex X)
private abbrev
    FirstHurewicz.chainClass (X : Type) [TopologicalSpace X] : Chains X 1 →ₗ[ℤ] Opchains X :=
  ChainHomology.chainClass (singularComplex X)
private theorem FirstHurewicz.chainClass_boundary (X : Type) [TopologicalSpace X] (b : Chains X 2) :
    chainClass X (boundaryTwo X b) = 0 :=
  ChainHomology.chainClass_boundary (singularComplex X) b
private theorem FirstHurewicz.chainClass_eq_iff (X : Type) [TopologicalSpace X] (x y : Chains X 1) :
    chainClass X x = chainClass X y ↔ ∃ b : Chains X 2, boundaryTwo X b = x - y :=
  ChainHomology.chainClass_eq_iff (singularComplex X) x y
private abbrev FirstHurewicz.homologyToChainClass (X : Type) [TopologicalSpace X] :
    SingularH1 X →ₗ[ℤ] Opchains X :=
  ChainHomology.homologyToChainClass (singularComplex X)
private theorem FirstHurewicz.homologyToChainClass_injective (X : Type) [TopologicalSpace X] :
    Function.Injective (homologyToChainClass X) :=
  ChainHomology.homologyToChainClass_injective (singularComplex X)
private theorem FirstHurewicz.homologyToChainClass_cycleClass (X : Type) [TopologicalSpace X]
    (c : Cycles1 X) : homologyToChainClass X (cycleClass X c) = chainClass X c.1 :=
  ChainHomology.homologyToChainClass_cycleClass (singularComplex X) c
private def FirstHurewicz.homologyDesc (X : Type) [TopologicalSpace X] {M : Type*} [AddCommGroup M]
    [Module ℤ M] (f : Cycles1 X →ₗ[ℤ] M) (hf : ∀ b : Chains X 2, f (boundaryCycle X b) = 0) :
    SingularH1 X →ₗ[ℤ] M :=
  ChainHomology.homologyDesc (singularComplex X) f hf
@[simp]
private theorem FirstHurewicz.homologyDesc_cycleClass (X : Type) [TopologicalSpace X] {M : Type*}
    [AddCommGroup M] [Module ℤ M] (f : Cycles1 X →ₗ[ℤ] M)
    (hf : ∀ b : Chains X 2, f (boundaryCycle X b) = 0) (c : Cycles1 X) :
    homologyDesc X f hf (cycleClass X c) = f c :=
  ChainHomology.homologyDesc_cycleClass (singularComplex X) f hf c
private def
    FirstHurewicz.homologyDescOfChain (X : Type) [TopologicalSpace X] {M : Type*} [AddCommGroup M]
    [Module ℤ M] (f : Chains X 1 →ₗ[ℤ] M) (hf : ∀ b : Chains X 2, f (boundaryTwo X b) = 0) :
    SingularH1 X →ₗ[ℤ] M :=
  homologyDesc X (f.comp (cycleVal X)) hf
@[simp]
private theorem
    FirstHurewicz.homologyDescOfChain_cycleClass (X : Type) [TopologicalSpace X] {M : Type*}
    [AddCommGroup M] [Module ℤ M] (f : Chains X 1 →ₗ[ℤ] M)
    (hf : ∀ b : Chains X 2, f (boundaryTwo X b) = 0) (c : Cycles1 X) :
    homologyDescOfChain X f hf (cycleClass X c) = f c.1 :=
  homologyDesc_cycleClass X (f.comp (cycleVal X)) hf c
abbrev FirstHurewicz.singularChainMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : singularComplex X ⟶ singularComplex Y :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ)
private abbrev FirstHurewicz.inducedChain {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) : Chains X n →ₗ[ℤ] Chains Y n :=
  ((singularChainMap f).f n).hom
private abbrev FirstHurewicz.inducedHomology {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : SingularH1 X →ₗ[ℤ] SingularH1 Y :=
  (HomologicalComplex.homologyMap (singularChainMap f) 1).hom
@[simp]
private theorem
    FirstHurewicz.inducedChain_simplex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (σ : SingularSimplex X n) :
    inducedChain f n (simplexChain X n σ) = simplexChain Y n (f.comp σ) := by
  have h :=
    SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of X)) (TopCat.toSSet.obj (TopCat.of Y))
      (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ) (simplexIndex X n σ)
  have he := congrArg (fun g : ModuleCat.of ℤ ℤ ⟶ Chains Y n => g.hom 1) h
  change inducedChain f n (simplexChain X n σ) = simplexChain Y n (f.comp σ) at he
  exact he
private theorem
    FirstHurewicz.inducedChain_boundary {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (i j : ℕ) (c : Chains X i) :
    inducedChain f j (((singularComplex X).d i j).hom c) =
      ((singularComplex Y).d i j).hom (inducedChain f i c) :=
  congrArg (fun g : Chains X i ⟶ Chains Y j => g.hom c) ((singularChainMap f).comm i j).symm
@[simp]
private theorem FirstHurewicz.inducedChain_id {X : Type} [TopologicalSpace X] (n : ℕ) :
    inducedChain (ContinuousMap.id X) n = LinearMap.id := by
  apply chainMap_ext X n
  intro σ
  simp only [inducedChain_simplex, LinearMap.id_apply]
  rfl
private theorem
    FirstHurewicz.inducedChain_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) :
    inducedChain (g.comp f) n = (inducedChain g n).comp (inducedChain f n) := by
  apply chainMap_ext X n
  intro σ
  simp only [LinearMap.comp_apply, inducedChain_simplex]
  rfl
private theorem FirstHurewicz.inducedHomology_id {X : Type} [TopologicalSpace X] :
    inducedHomology (ContinuousMap.id X) = LinearMap.id := by
  have h :=
    ((AlgebraicTopology.singularHomologyFunctor.{0}
      (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map_id
      (TopCat.of X)
  exact congrArg ModuleCat.Hom.hom h
private theorem FirstHurewicz.inducedHomology_comp {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) :
    inducedHomology (g.comp f) = (inducedHomology g).comp (inducedHomology f) := by
  have h :=
    ((AlgebraicTopology.singularHomologyFunctor.{0}
      (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map_comp
      (TopCat.ofHom f) (TopCat.ofHom g)
  exact congrArg ModuleCat.Hom.hom h
private abbrev
    FirstHurewicz.ChainHomology.shortMap {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (F : K ⟶ L) :
    K.sc 1 ⟶ L.sc 1 :=
  (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 1).map F
private def
    FirstHurewicz.ChainHomology.mapCycles {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (F : K ⟶ L) :
    Cycle1 K →ₗ[ℤ] Cycle1 L :=
  ((K.sc 1).moduleCatCyclesIso.inv ≫
      CategoryTheory.ShortComplex.cyclesMap (shortMap F) ≫ (L.sc 1).moduleCatCyclesIso.hom).hom
@[simp]
private theorem FirstHurewicz.ChainHomology.mapCycles_val {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (F : K ⟶ L) (c : Cycle1 K) : (mapCycles F c).1 = (F.f 1).hom c.1 := by
  have hcat :
    (K.sc 1).moduleCatCyclesIso.inv ≫
        CategoryTheory.ShortComplex.cyclesMap (shortMap F) ≫
          (L.sc 1).moduleCatCyclesIso.hom ≫ (L.sc 1).moduleCatLeftHomologyData.i =
      (K.sc 1).moduleCatLeftHomologyData.i ≫ (shortMap F).τ₂ := by
    rw [(L.sc 1).moduleCatCyclesIso_hom_i, CategoryTheory.ShortComplex.cyclesMap_i,
      (K.sc 1).moduleCatCyclesIso_inv_iCycles_assoc]
  exact congrArg (fun f => f.hom c) hcat
private theorem FirstHurewicz.ChainHomology.homologyMap_cycleClass
    {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (F : K ⟶ L) (c : Cycle1 K) :
    (HomologicalComplex.homologyMap F 1).hom (cycleClass K c) = cycleClass L (mapCycles F c) := by
  have hcat :
    (K.sc 1).moduleCatLeftHomologyData.π ≫
        (K.sc 1).moduleCatHomologyIso.inv ≫ CategoryTheory.ShortComplex.homologyMap (shortMap F) =
      ((K.sc 1).moduleCatCyclesIso.inv ≫
          CategoryTheory.ShortComplex.cyclesMap (shortMap F) ≫ (L.sc 1).moduleCatCyclesIso.hom) ≫
        (L.sc 1).moduleCatLeftHomologyData.π ≫ (L.sc 1).moduleCatHomologyIso.inv := by
    simp only [CategoryTheory.Category.assoc, ← (K.sc 1).moduleCatCyclesIso_inv_π_assoc,
      ← (L.sc 1).moduleCatCyclesIso_inv_π, CategoryTheory.Iso.hom_inv_id_assoc]
    rw [CategoryTheory.ShortComplex.homologyπ_naturality]
  exact congrArg (fun f => f.hom c) hcat
private def FirstHurewicz.inducedCycles {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : Cycles1 X →ₗ[ℤ] Cycles1 Y :=
  ChainHomology.mapCycles (singularChainMap f)
@[simp]
private theorem
    FirstHurewicz.inducedCycles_val {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (c : Cycles1 X) : (inducedCycles f c).1 = inducedChain f 1 c.1 :=
  ChainHomology.mapCycles_val (singularChainMap f) c
@[simp]
private theorem FirstHurewicz.inducedHomology_cycleClass {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (c : Cycles1 X) :
    inducedHomology f (cycleClass X c) = cycleClass Y (inducedCycles f c) :=
  ChainHomology.homologyMap_cycleClass (singularChainMap f) c
private def
    SingularMayerVietoris.supportedChainSubmodule {X : Type} [TopologicalSpace X] (U : Set X)
    (n : ℕ) : Submodule ℤ (FirstHurewicz.Chains X n) :=
  Submodule.span ℤ
    (FirstHurewicz.simplexChain X n '' {σ : FirstHurewicz.SingularSimplex X n | Set.range σ ⊆ U})
private def SingularMayerVietoris.smallChainSubmodule {X : Type} [TopologicalSpace X] (U V : Set X)
    (n : ℕ) : Submodule ℤ (FirstHurewicz.Chains X n) :=
  supportedChainSubmodule U n ⊔ supportedChainSubmodule V n
private theorem SingularMayerVietoris.smallChainSubmodule_eq_span {X : Type} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    smallChainSubmodule U V n =
      Submodule.span ℤ
        (FirstHurewicz.simplexChain X n ''
          {σ : FirstHurewicz.SingularSimplex X n | Set.range σ ⊆ U ∨ Set.range σ ⊆ V}) := by
  rw [smallChainSubmodule, supportedChainSubmodule, supportedChainSubmodule, ←
    Submodule.span_union, ← Set.image_union]
  rfl
private theorem SingularMayerVietoris.simplexChain_mem_supported {X : Type} [TopologicalSpace X]
    (U : Set X) (n : ℕ) (σ : FirstHurewicz.SingularSimplex X n) (hσ : Set.range σ ⊆ U) :
    FirstHurewicz.simplexChain X n σ ∈ supportedChainSubmodule U n :=
  Submodule.subset_span ⟨σ, hσ, rfl⟩
private theorem
    SingularMayerVietoris.simplexChain_mem_small {X : Type} [TopologicalSpace X] (U V : Set X)
    (n : ℕ) (σ : FirstHurewicz.SingularSimplex X n) (hσ : Set.range σ ⊆ U ∨ Set.range σ ⊆ V) :
    FirstHurewicz.simplexChain X n σ ∈ smallChainSubmodule U V n := by
  rw [smallChainSubmodule_eq_span]
  exact Submodule.subset_span ⟨σ, hσ, rfl⟩
private theorem
    SingularMayerVietoris.simplex_face_supported {X : Type} [TopologicalSpace X] (U : Set X)
    (n : ℕ) (σ : FirstHurewicz.SingularSimplex X (n + 1)) (hσ : Set.range σ ⊆ U)
    (i : Fin (n + 2)) : Set.range (σ.comp (FirstHurewicz.simplexFace n i)) ⊆ U := by
  rintro x ⟨s, rfl⟩
  exact hσ ⟨FirstHurewicz.simplexFace n i s, rfl⟩
private theorem SingularMayerVietoris.boundary_mem_small_succ {X : Type} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (c : FirstHurewicz.Chains X (n + 1))
    (hc : c ∈ smallChainSubmodule U V (n + 1)) :
    ((FirstHurewicz.singularComplex X).d (n + 1) n).hom c ∈ smallChainSubmodule U V n := by
  have hle :
    smallChainSubmodule U V (n + 1) ≤
      (smallChainSubmodule U V n).comap ((FirstHurewicz.singularComplex X).d (n + 1) n).hom := by
    rw [smallChainSubmodule_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, hσ, rfl⟩
    change
      (FirstHurewicz.singularComplex X).d (n + 1) n (FirstHurewicz.simplexChain X (n + 1) σ) ∈
        smallChainSubmodule U V n
    rw [FirstHurewicz.boundary_simplex]
    apply Submodule.sum_mem
    intro i hi
    apply (smallChainSubmodule U V n).toAddSubgroup.zsmul_mem
    apply simplexChain_mem_small
    exact
      hσ.imp (fun h => simplex_face_supported U n σ h i)
        (fun h => simplex_face_supported V n σ h i)
  exact hle hc
private theorem
    SingularMayerVietoris.boundary_mem_small {X : Type} [TopologicalSpace X] (U V : Set X)
    (i j : ℕ) (c : FirstHurewicz.Chains X i) (hc : c ∈ smallChainSubmodule U V i) :
    ((FirstHurewicz.singularComplex X).d i j).hom c ∈ smallChainSubmodule U V j := by
  by_cases hij : (ComplexShape.down ℕ).Rel i j
  · have he : j + 1 = i := hij
    subst i
    exact boundary_mem_small_succ U V j c hc
  · have he :=
      congrArg (fun f : FirstHurewicz.Chains X i ⟶ FirstHurewicz.Chains X j => f.hom c)
        ((FirstHurewicz.singularComplex X).shape i j hij)
    rw [he]
    exact Submodule.zero_mem _
private instance
    SingularMayerVietoris.smallChainModule {X : Type} [TopologicalSpace X] (U V : Set X)
    (n : ℕ) : Module ℤ (smallChainSubmodule U V n) :=
  (smallChainSubmodule U V n).module
private def SingularMayerVietoris.smallDifferential {X : Type} [TopologicalSpace X] (U V : Set X)
    (i j : ℕ) : smallChainSubmodule U V i →ₗ[ℤ] smallChainSubmodule U V j :=
  (((FirstHurewicz.singularComplex X).d i j).hom.comp
        (smallChainSubmodule U V i).subtype).codRestrict
    _ (fun c => boundary_mem_small U V i j c.1 c.2)
private def SingularMayerVietoris.smallComplex {X : Type} [TopologicalSpace X] (U V : Set X) :
    ChainComplex (ModuleCat ℤ) ℕ
    where
  X n := ModuleCat.of ℤ (smallChainSubmodule U V n)
  d i j := ModuleCat.ofHom (smallDifferential U V i j)
  shape i j
    hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact
      congrArg (fun f : FirstHurewicz.Chains X i ⟶ FirstHurewicz.Chains X j => f.hom c.1)
        ((FirstHurewicz.singularComplex X).shape i j hij)
  d_comp_d' i j k hij
    hjk := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact
      congrArg (fun f : FirstHurewicz.Chains X i ⟶ FirstHurewicz.Chains X k => f.hom c.1)
        ((FirstHurewicz.singularComplex X).d_comp_d i j k)
private def SingularMayerVietoris.smallInclusion {X : Type} [TopologicalSpace X] (U V : Set X) :
    smallComplex U V ⟶ FirstHurewicz.singularComplex X
    where
  f n := ModuleCat.ofHom (smallChainSubmodule U V n).subtype
  comm' i j
    hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl
private theorem SingularMayerVietoris.smallInclusion_f_injective {X : Type} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : Function.Injective ((smallInclusion U V).f n) :=
  Subtype.val_injective
private instance
    SingularMayerVietoris.smallInclusion_mono {X : Type} [TopologicalSpace X] (U V : Set X) :
    CategoryTheory.Mono (smallInclusion U V) :=
  HomologicalComplex.mono_of_mono_f _
    (fun n => (ModuleCat.mono_iff_injective _).mpr (smallInclusion_f_injective U V n))
private def SingularMayerVietoris.liftToSmall {X : Type} [TopologicalSpace X] (U V : Set X)
    {K : ChainComplex (ModuleCat ℤ) ℕ} (f : K ⟶ FirstHurewicz.singularComplex X)
    (hf : ∀ n (c : K.X n), (f.f n).hom c ∈ smallChainSubmodule U V n) : K ⟶ smallComplex U V
    where
  f n := ModuleCat.ofHom ((f.f n).hom.codRestrict _ (hf n))
  comm' i j
    hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun g : K.X i ⟶ FirstHurewicz.Chains X j => g.hom c) (f.comm i j)
@[simp]
private theorem
    SingularMayerVietoris.liftToSmall_inclusion {X : Type} [TopologicalSpace X] (U V : Set X)
    {K : ChainComplex (ModuleCat ℤ) ℕ} (f : K ⟶ FirstHurewicz.singularComplex X)
    (hf : ∀ n (c : K.X n), (f.f n).hom c ∈ smallChainSubmodule U V n) :
    liftToSmall U V f hf ≫ smallInclusion U V = f := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  rfl
private def FirstHurewicz.chainsRepr (X : Type) [TopologicalSpace X] (n : ℕ) :
    Chains X n →ₗ[ℤ] (SingularSimplex X n →₀ ℤ) :=
  chainLift X n (fun σ => Finsupp.single σ 1)
@[simp]
private theorem FirstHurewicz.chainsRepr_simplex (X : Type) [TopologicalSpace X] (n : ℕ)
    (σ : SingularSimplex X n) : chainsRepr X n (simplexChain X n σ) = Finsupp.single σ 1 :=
  chainLift_simplex X n _ σ
private def FirstHurewicz.chainsFromFinsupp (X : Type) [TopologicalSpace X] (n : ℕ) :
    (SingularSimplex X n →₀ ℤ) →ₗ[ℤ] Chains X n :=
  Finsupp.linearCombination ℤ (simplexChain X n)
@[simp]
private theorem FirstHurewicz.chainsFromFinsupp_single (X : Type) [TopologicalSpace X] (n : ℕ)
    (σ : SingularSimplex X n) (a : ℤ) :
    chainsFromFinsupp X n (Finsupp.single σ a) = a • simplexChain X n σ :=
  (Finsupp.linearCombination_single ℤ (v := simplexChain X n) a σ).trans
    (int_smul_eq_zsmul (Chains X n).isModule a (simplexChain X n σ))
private theorem FirstHurewicz.chainsFromFinsupp_comp_repr (X : Type) [TopologicalSpace X] (n : ℕ) :
    (chainsFromFinsupp X n).comp (chainsRepr X n) = LinearMap.id := by
  apply chainMap_ext X n
  intro σ
  simp only [LinearMap.comp_apply, chainsRepr_simplex, chainsFromFinsupp_single, one_smul,
    LinearMap.id_apply]
private theorem FirstHurewicz.chainsRepr_comp_fromFinsupp (X : Type) [TopologicalSpace X] (n : ℕ) :
    (chainsRepr X n).comp (chainsFromFinsupp X n) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro σ a
  simp only [LinearMap.comp_apply, chainsFromFinsupp_single, map_zsmul, chainsRepr_simplex,
    Finsupp.smul_single, smul_eq_mul, mul_one, LinearMap.id_apply]
private def FirstHurewicz.chainsEquivFinsupp (X : Type) [TopologicalSpace X] (n : ℕ) :
    Chains X n ≃ₗ[ℤ] (SingularSimplex X n →₀ ℤ)
    where
  toLinearMap := chainsRepr X n
  invFun := chainsFromFinsupp X n
  left_inv c := LinearMap.congr_fun (chainsFromFinsupp_comp_repr X n) c
  right_inv c := LinearMap.congr_fun (chainsRepr_comp_fromFinsupp X n) c
private def FirstHurewicz.chainBasis (X : Type) [TopologicalSpace X] (n : ℕ) :
    Module.Basis (SingularSimplex X n) ℤ (Chains X n) :=
  Module.Basis.ofRepr (chainsEquivFinsupp X n)
@[simp]
private theorem FirstHurewicz.chainBasis_repr (X : Type) [TopologicalSpace X] (n : ℕ) :
    (chainBasis X n).repr = chainsEquivFinsupp X n :=
  rfl
@[simp]
private theorem FirstHurewicz.chainBasis_apply (X : Type) [TopologicalSpace X] (n : ℕ)
    (σ : SingularSimplex X n) : chainBasis X n σ = simplexChain X n σ := by
  change chainsFromFinsupp X n (Finsupp.single σ 1) = _
  rw [chainsFromFinsupp_single, one_smul]
private theorem FirstHurewicz.chainBasis_coe (X : Type) [TopologicalSpace X] (n : ℕ) :
    ⇑(chainBasis X n) = simplexChain X n :=
  funext (chainBasis_apply X n)
private theorem FirstHurewicz.simplexChain_span (X : Type) [TopologicalSpace X] (n : ℕ) :
    Submodule.span ℤ (Set.range (simplexChain X n)) = ⊤ := by
  simpa only [chainBasis_coe] using (chainBasis X n).span_eq
private theorem FirstHurewicz.mem_simplex_span_iff (X : Type) [TopologicalSpace X] (n : ℕ)
    (S : Set (SingularSimplex X n)) (c : Chains X n) :
    c ∈ Submodule.span ℤ (simplexChain X n '' S) ↔ ↑(chainsEquivFinsupp X n c).support ⊆ S := by
  simpa only [chainBasis_coe, chainBasis_repr] using
    (chainBasis X n).mem_span_image (m := c) (s := S)
private theorem FirstHurewicz.simplex_span_inter (X : Type) [TopologicalSpace X] (n : ℕ)
    (S T : Set (SingularSimplex X n)) :
    Submodule.span ℤ (simplexChain X n '' S) ⊓ Submodule.span ℤ (simplexChain X n '' T) =
      Submodule.span ℤ (simplexChain X n '' (S ∩ T)) := by
  ext c
  simp only [Submodule.mem_inf, mem_simplex_span_iff, Set.subset_inter_iff]
private def SingularMayerVietoris.subtypeInclusion {X : Type} [TopologicalSpace X] (U : Set X) :
    C(U, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩
private def
    SingularMayerVietoris.restrictSimplex {X : Type} [TopologicalSpace X] (U : Set X) (n : ℕ)
    (σ : FirstHurewicz.SingularSimplex X n) (hσ : Set.range σ ⊆ U) :
    FirstHurewicz.SingularSimplex U n :=
  ⟨fun p => ⟨σ p, hσ ⟨p, rfl⟩⟩, σ.continuous.subtype_mk _⟩
@[simp]
private theorem SingularMayerVietoris.subtypeInclusion_comp_restrictSimplex {X : Type}
    [TopologicalSpace X] (U : Set X) (n : ℕ) (σ : FirstHurewicz.SingularSimplex X n)
    (hσ : Set.range σ ⊆ U) : (subtypeInclusion U).comp (restrictSimplex U n σ hσ) = σ := by
  ext p
  rfl
private theorem SingularMayerVietoris.range_subtypeInclusion_comp {X : Type} [TopologicalSpace X]
    (U : Set X) (n : ℕ) (σ : FirstHurewicz.SingularSimplex U n) :
    Set.range ((subtypeInclusion U).comp σ) ⊆ U := by
  rintro x ⟨p, rfl⟩
  exact (σ p).2
@[simp]
private theorem SingularMayerVietoris.restrictSimplex_inclusion {X : Type} [TopologicalSpace X]
    (U : Set X) (n : ℕ) (σ : FirstHurewicz.SingularSimplex U n)
    (hσ : Set.range ((subtypeInclusion U).comp σ) ⊆ U) :
    restrictSimplex U n ((subtypeInclusion U).comp σ) hσ = σ := by
  ext p
  rfl
private def
    SingularMayerVietoris.simplexRetraction {X : Type} [TopologicalSpace X] (U : Set X) (n : ℕ)
    (σ : FirstHurewicz.SingularSimplex X n) : FirstHurewicz.Chains U n := by
  classical
    exact
    if hσ : Set.range σ ⊆ U then FirstHurewicz.simplexChain U n (restrictSimplex U n σ hσ) else 0
private def SingularMayerVietoris.subtypeChainRetraction {X : Type} [TopologicalSpace X] (U : Set X)
    (n : ℕ) : FirstHurewicz.Chains X n →ₗ[ℤ] FirstHurewicz.Chains U n :=
  FirstHurewicz.chainLift X n (simplexRetraction U n)
private theorem SingularMayerVietoris.subtypeChainRetraction_inclusion_simplex {X : Type}
    [TopologicalSpace X] (U : Set X) (n : ℕ) (σ : FirstHurewicz.SingularSimplex U n) :
    subtypeChainRetraction U n
        (FirstHurewicz.inducedChain (subtypeInclusion U) n (FirstHurewicz.simplexChain U n σ)) =
      FirstHurewicz.simplexChain U n σ := by
  rw [FirstHurewicz.inducedChain_simplex]
  change FirstHurewicz.chainLift X n (simplexRetraction U n) _ = _
  rw [FirstHurewicz.chainLift_simplex]
  simp only [simplexRetraction, dif_pos (range_subtypeInclusion_comp U n σ),
    restrictSimplex_inclusion]
private theorem SingularMayerVietoris.subtypeChainRetraction_comp {X : Type} [TopologicalSpace X]
    (U : Set X) (n : ℕ) :
    (subtypeChainRetraction U n).comp (FirstHurewicz.inducedChain (subtypeInclusion U) n) =
      LinearMap.id := by
  apply FirstHurewicz.chainMap_ext U n
  intro σ
  exact subtypeChainRetraction_inclusion_simplex U n σ
private theorem
    SingularMayerVietoris.subtypeInclusion_chain_injective {X : Type} [TopologicalSpace X]
    (U : Set X) (n : ℕ) :
    Function.Injective (FirstHurewicz.inducedChain (subtypeInclusion U) n) :=
  (show
      Function.LeftInverse (subtypeChainRetraction U n)
        (FirstHurewicz.inducedChain (subtypeInclusion U) n)
      from fun c => LinearMap.congr_fun (subtypeChainRetraction_comp U n) c).injective
private theorem
    SingularMayerVietoris.subtypeInclusion_generator_image {X : Type} [TopologicalSpace X]
    (U : Set X) (n : ℕ) :
    FirstHurewicz.inducedChain (subtypeInclusion U) n ''
        Set.range (FirstHurewicz.simplexChain U n) =
      FirstHurewicz.simplexChain X n ''
        {σ : FirstHurewicz.SingularSimplex X n | Set.range σ ⊆ U} := by
  ext c
  constructor
  · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
    exact
      ⟨(subtypeInclusion U).comp σ, range_subtypeInclusion_comp U n σ,
        (FirstHurewicz.inducedChain_simplex (subtypeInclusion U) n σ).symm⟩
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨FirstHurewicz.simplexChain U n (restrictSimplex U n σ hσ), ⟨_, rfl⟩, ?_⟩
    rw [FirstHurewicz.inducedChain_simplex, subtypeInclusion_comp_restrictSimplex]
private theorem SingularMayerVietoris.subtypeInclusion_chain_range {X : Type} [TopologicalSpace X]
    (U : Set X) (n : ℕ) :
    LinearMap.range (FirstHurewicz.inducedChain (subtypeInclusion U) n) =
      supportedChainSubmodule U n := by
  rw [LinearMap.range_eq_map, ← FirstHurewicz.simplexChain_span U n, Submodule.map_span,
    subtypeInclusion_generator_image]
  rfl
private theorem SingularMayerVietoris.supportedChainSubmodule_inf {X : Type} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    supportedChainSubmodule U n ⊓ supportedChainSubmodule V n =
      supportedChainSubmodule (U ∩ V) n := by
  have hsets :
    ({σ : FirstHurewicz.SingularSimplex X n | Set.range σ ⊆ U} ∩
        {σ : FirstHurewicz.SingularSimplex X n | Set.range σ ⊆ V}) =
      {σ : FirstHurewicz.SingularSimplex X n | Set.range σ ⊆ U ∩ V} := by
    ext σ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.subset_inter_iff]
  unfold supportedChainSubmodule
  rw [FirstHurewicz.simplex_span_inter, hsets]
private theorem SingularMayerVietoris.subtypeInclusion_chain_mem {X : Type} [TopologicalSpace X]
    (U : Set X) (n : ℕ) (c : FirstHurewicz.Chains U n) :
    FirstHurewicz.inducedChain (subtypeInclusion U) n c ∈ supportedChainSubmodule U n := by
  rw [← subtypeInclusion_chain_range U n]
  exact ⟨c, rfl⟩
private def SingularMayerVietoris.toSmallLeft {X : Type} [TopologicalSpace X] (U V : Set X) :
    FirstHurewicz.singularComplex U ⟶ smallComplex U V :=
  liftToSmall U V (FirstHurewicz.singularChainMap (subtypeInclusion U))
    (fun n c =>
      (show supportedChainSubmodule U n ≤ smallChainSubmodule U V n from le_sup_left)
        (subtypeInclusion_chain_mem U n c))
private def SingularMayerVietoris.toSmallRight {X : Type} [TopologicalSpace X] (U V : Set X) :
    FirstHurewicz.singularComplex V ⟶ smallComplex U V :=
  liftToSmall U V (FirstHurewicz.singularChainMap (subtypeInclusion V))
    (fun n c =>
      (show supportedChainSubmodule V n ≤ smallChainSubmodule U V n from le_sup_right)
        (subtypeInclusion_chain_mem V n c))
@[simp]
private theorem SingularMayerVietoris.toSmallLeft_inclusion {X : Type} [TopologicalSpace X]
    (U V : Set X) :
    toSmallLeft U V ≫ smallInclusion U V = FirstHurewicz.singularChainMap (subtypeInclusion U) :=
  liftToSmall_inclusion U V _ _
@[simp]
private theorem SingularMayerVietoris.toSmallRight_inclusion {X : Type} [TopologicalSpace X]
    (U V : Set X) :
    toSmallRight U V ≫ smallInclusion U V = FirstHurewicz.singularChainMap (subtypeInclusion V) :=
  liftToSmall_inclusion U V _ _
private theorem SingularMayerVietoris.toSmall_jointly_surjective {X : Type} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (s : (smallComplex U V).X n) :
    ∃ x : FirstHurewicz.Chains U n,
      ∃ y : FirstHurewicz.Chains V n,
        ((toSmallLeft U V).f n).hom x + ((toSmallRight U V).f n).hom y = s := by
  obtain ⟨c, hc, d, hd, hcd⟩ := Submodule.mem_sup.mp s.2
  rw [← subtypeInclusion_chain_range U n] at hc
  rw [← subtypeInclusion_chain_range V n] at hd
  obtain ⟨x, hx⟩ := hc
  obtain ⟨y, hy⟩ := hd
  refine ⟨x, y, ?_⟩
  apply Subtype.ext
  change
    FirstHurewicz.inducedChain (subtypeInclusion U) n x +
        FirstHurewicz.inducedChain (subtypeInclusion V) n y =
      s.1
  rw [hx, hy]
  exact hcd
private def SingularMayerVietoris.intersectionToLeft {X : Type} [TopologicalSpace X] (U V : Set X) :
    FirstHurewicz.singularComplex (U ∩ V : Set X) ⟶ FirstHurewicz.singularComplex U :=
  FirstHurewicz.singularChainMap (ContinuousMap.inclusion (Set.inter_subset_left : U ∩ V ⊆ U))
private def
    SingularMayerVietoris.intersectionToRight {X : Type} [TopologicalSpace X] (U V : Set X) :
    FirstHurewicz.singularComplex (U ∩ V : Set X) ⟶ FirstHurewicz.singularComplex V :=
  FirstHurewicz.singularChainMap (ContinuousMap.inclusion (Set.inter_subset_right : U ∩ V ⊆ V))
private theorem SingularMayerVietoris.intersectionToLeft_ambient {X : Type} [TopologicalSpace X]
    (U V : Set X) :
    intersectionToLeft U V ≫ FirstHurewicz.singularChainMap (subtypeInclusion U) =
      FirstHurewicz.singularChainMap (subtypeInclusion (U ∩ V)) := by
  have h :=
    ((AlgebraicTopology.singularChainComplexFunctor.{0} (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ ℤ)).map_comp
      (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left : U ∩ V ⊆ U)))
      (TopCat.ofHom (subtypeInclusion U))
  exact h.symm
private theorem SingularMayerVietoris.intersectionToRight_ambient {X : Type} [TopologicalSpace X]
    (U V : Set X) :
    intersectionToRight U V ≫ FirstHurewicz.singularChainMap (subtypeInclusion V) =
      FirstHurewicz.singularChainMap (subtypeInclusion (U ∩ V)) := by
  have h :=
    ((AlgebraicTopology.singularChainComplexFunctor.{0} (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ ℤ)).map_comp
      (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right : U ∩ V ⊆ V)))
      (TopCat.ofHom (subtypeInclusion V))
  exact h.symm
@[simp]
private theorem
    SingularMayerVietoris.intersectionToLeft_ambient_apply {X : Type} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (c : FirstHurewicz.Chains (U ∩ V : Set X) n) :
    FirstHurewicz.inducedChain (subtypeInclusion U) n (((intersectionToLeft U V).f n).hom c) =
      FirstHurewicz.inducedChain (subtypeInclusion (U ∩ V)) n c :=
  congrArg (fun f => (f.f n).hom c) (intersectionToLeft_ambient U V)
@[simp]
private theorem
    SingularMayerVietoris.intersectionToRight_ambient_apply {X : Type} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (c : FirstHurewicz.Chains (U ∩ V : Set X) n) :
    FirstHurewicz.inducedChain (subtypeInclusion V) n (((intersectionToRight U V).f n).hom c) =
      FirstHurewicz.inducedChain (subtypeInclusion (U ∩ V)) n c :=
  congrArg (fun f => (f.f n).hom c) (intersectionToRight_ambient U V)
private theorem SingularMayerVietoris.intersectionToLeft_f_injective {X : Type} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : Function.Injective ((intersectionToLeft U V).f n).hom := by
  intro a b hab
  apply subtypeInclusion_chain_injective (U ∩ V) n
  calc
    _ =
        FirstHurewicz.inducedChain (subtypeInclusion U) n
          (((intersectionToLeft U V).f n).hom a) :=
      (intersectionToLeft_ambient_apply U V n a).symm
    _ =
        FirstHurewicz.inducedChain (subtypeInclusion U) n
          (((intersectionToLeft U V).f n).hom b) :=
      (congrArg (FirstHurewicz.inducedChain (subtypeInclusion U) n) hab)
    _ = _ := intersectionToLeft_ambient_apply U V n b
private theorem SingularMayerVietoris.intersection_toSmall_comm {X : Type} [TopologicalSpace X]
    (U V : Set X) :
    intersectionToLeft U V ≫ toSmallLeft U V = intersectionToRight U V ≫ toSmallRight U V := by
  apply (CategoryTheory.cancel_mono (smallInclusion U V)).mp
  simp only [CategoryTheory.Category.assoc, toSmallLeft_inclusion, toSmallRight_inclusion,
    intersectionToLeft_ambient, intersectionToRight_ambient]
private theorem
    SingularMayerVietoris.toSmall_overlap_lift {X : Type} [TopologicalSpace X] (U V : Set X)
    (n : ℕ) (x : FirstHurewicz.Chains U n) (y : FirstHurewicz.Chains V n)
    (hxy : ((toSmallLeft U V).f n).hom x = ((toSmallRight U V).f n).hom y) :
    ∃ z : FirstHurewicz.Chains (U ∩ V : Set X) n,
      ((intersectionToLeft U V).f n).hom z = x ∧ ((intersectionToRight U V).f n).hom z = y := by
  have hxy' :
    FirstHurewicz.inducedChain (subtypeInclusion U) n x =
      FirstHurewicz.inducedChain (subtypeInclusion V) n y :=
    congrArg (fun s : (smallComplex U V).X n => s.1) hxy
  have hy : FirstHurewicz.inducedChain (subtypeInclusion U) n x ∈ supportedChainSubmodule V n := by
    rw [hxy']
    exact subtypeInclusion_chain_mem V n y
  have hi :
    FirstHurewicz.inducedChain (subtypeInclusion U) n x ∈
      supportedChainSubmodule U n ⊓ supportedChainSubmodule V n :=
    ⟨subtypeInclusion_chain_mem U n x, hy⟩
  rw [supportedChainSubmodule_inf, ← subtypeInclusion_chain_range (U ∩ V) n] at hi
  obtain ⟨z, hz⟩ := hi
  refine ⟨z, ?_, ?_⟩
  · apply subtypeInclusion_chain_injective U n
    rw [intersectionToLeft_ambient_apply]
    exact hz
  · apply subtypeInclusion_chain_injective V n
    rw [intersectionToRight_ambient_apply]
    exact hz.trans hxy'
private def SingularMayerVietoris.middleComplex {X : Type} [TopologicalSpace X] (U V : Set X) :
    ChainComplex (ModuleCat ℤ) ℕ :=
  FirstHurewicz.singularComplex U ⊞ FirstHurewicz.singularComplex V
private def SingularMayerVietoris.leftMap {X : Type} [TopologicalSpace X] (U V : Set X) :
    FirstHurewicz.singularComplex (U ∩ V : Set X) ⟶ middleComplex U V :=
  CategoryTheory.Limits.biprod.lift (intersectionToLeft U V) (-(intersectionToRight U V))
private def SingularMayerVietoris.rightMap {X : Type} [TopologicalSpace X] (U V : Set X) :
    middleComplex U V ⟶ smallComplex U V :=
  CategoryTheory.Limits.biprod.desc (toSmallLeft U V) (toSmallRight U V)
@[simp]
private theorem SingularMayerVietoris.leftMap_fst {X : Type} [TopologicalSpace X] (U V : Set X) :
    leftMap U V ≫
        (CategoryTheory.Limits.biprod.fst : middleComplex U V ⟶ FirstHurewicz.singularComplex U) =
      intersectionToLeft U V :=
  CategoryTheory.Limits.biprod.lift_fst _ _
@[simp]
private theorem SingularMayerVietoris.leftMap_snd {X : Type} [TopologicalSpace X] (U V : Set X) :
    leftMap U V ≫
        (CategoryTheory.Limits.biprod.snd : middleComplex U V ⟶ FirstHurewicz.singularComplex V) =
      -(intersectionToRight U V) :=
  CategoryTheory.Limits.biprod.lift_snd _ _
@[simp]
private theorem SingularMayerVietoris.inl_rightMap {X : Type} [TopologicalSpace X] (U V : Set X) :
    (CategoryTheory.Limits.biprod.inl : FirstHurewicz.singularComplex U ⟶ middleComplex U V) ≫
        rightMap U V =
      toSmallLeft U V :=
  CategoryTheory.Limits.biprod.inl_desc _ _
@[simp]
private theorem SingularMayerVietoris.inr_rightMap {X : Type} [TopologicalSpace X] (U V : Set X) :
    (CategoryTheory.Limits.biprod.inr : FirstHurewicz.singularComplex V ⟶ middleComplex U V) ≫
        rightMap U V =
      toSmallRight U V :=
  CategoryTheory.Limits.biprod.inr_desc _ _
private theorem
    SingularMayerVietoris.leftMap_rightMap {X : Type} [TopologicalSpace X] (U V : Set X) :
    leftMap U V ≫ rightMap U V = 0 := by
  change
    CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.biprod.lift _ _)
        (CategoryTheory.Limits.biprod.desc _ _) =
      0
  rw [CategoryTheory.Limits.biprod.lift_desc, CategoryTheory.Preadditive.neg_comp,
    intersection_toSmall_comm, add_neg_cancel]
private def SingularMayerVietoris.chainSequence {X : Type} [TopologicalSpace X] (U V : Set X) :
    CategoryTheory.ShortComplex (ChainComplex (ModuleCat ℤ) ℕ) :=
  CategoryTheory.ShortComplex.mk (leftMap U V) (rightMap U V) (leftMap_rightMap U V)
private theorem SingularMayerVietoris.chainSequence_shortExact {X : Type} [TopologicalSpace X]
    (U V : Set X) : (chainSequence U V).ShortExact :=
  SmallChainBiprod.shortExactOfComplexes (intersectionToLeft U V) (intersectionToRight U V)
    (toSmallLeft U V) (toSmallRight U V) (intersection_toSmall_comm U V)
    (intersectionToLeft_f_injective U V) (toSmall_jointly_surjective U V)
    (toSmall_overlap_lift U V)
abbrev SingularMayerVietoris.homologyLinearMap {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : K ⟶ L) (n : ℕ) : K.homology n →ₗ[ℤ] L.homology n :=
  (HomologicalComplex.homologyMap f n).hom
private theorem
    SingularMayerVietoris.homologyLinearMap_comp {K L M : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : K ⟶ L) (g : L ⟶ M) (n : ℕ) :
    homologyLinearMap (f ≫ g) n = (homologyLinearMap g n).comp (homologyLinearMap f n) :=
  congrArg ModuleCat.Hom.hom (HomologicalComplex.homologyMap_comp f g n)
@[simp]
private theorem SingularMayerVietoris.homologyLinearMap_neg {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : K ⟶ L) (n : ℕ) : homologyLinearMap (-f) n = -homologyLinearMap f n :=
  congrArg ModuleCat.Hom.hom (HomologicalComplex.homologyMap_neg f n)
private def SingularMayerVietoris.connectingMap
    {S : CategoryTheory.ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)} (hS : S.ShortExact)
    (n : ℕ) : S.X₃.homology (n + 1) →ₗ[ℤ] S.X₁.homology n :=
  (hS.δ (n + 1) n (by simp)).hom
private theorem SingularMayerVietoris.exact_at_leftHomology
    {S : CategoryTheory.ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)} (hS : S.ShortExact)
    (n : ℕ) : LinearMap.range (connectingMap hS n) = LinearMap.ker (homologyLinearMap S.f n) :=
  (hS.homology_exact₁ (n + 1) n (by simp)).moduleCat_range_eq_ker
private theorem SingularMayerVietoris.exact_at_middleHomology
    {S : CategoryTheory.ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)} (hS : S.ShortExact)
    (n : ℕ) :
    LinearMap.range (homologyLinearMap S.f n) = LinearMap.ker (homologyLinearMap S.g n) :=
  (hS.homology_exact₂ n).moduleCat_range_eq_ker
private theorem SingularMayerVietoris.exact_at_rightHomology
    {S : CategoryTheory.ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)} (hS : S.ShortExact)
    (n : ℕ) :
    LinearMap.range (homologyLinearMap S.g (n + 1)) = LinearMap.ker (connectingMap hS n) :=
  (hS.homology_exact₃ (n + 1) n (by simp)).moduleCat_range_eq_ker
private theorem SingularMayerVietoris.homologyLinearMap_second_zero_surjective
    {S : CategoryTheory.ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)} (hS : S.ShortExact) :
    Function.Surjective (homologyLinearMap S.g 0) := by
  have := hS.epi_g
  have := HomologicalComplex.epi_homologyMap_of_epi_of_not_rel S.g 0 (by intro j; simp)
  exact (ModuleCat.epi_iff_surjective _).mp inferInstance
private theorem SingularMayerVietoris.connectingMap_naturality
    {S T : CategoryTheory.ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)} (hS : S.ShortExact)
    (φ : S ⟶ T) (hT : T.ShortExact) (n : ℕ) :
    (homologyLinearMap φ.τ₁ n).comp (connectingMap hS n) =
      (connectingMap hT n).comp (homologyLinearMap φ.τ₃ (n + 1)) :=
  congrArg ModuleCat.Hom.hom
    (HomologicalComplex.HomologySequence.δ_naturality φ hS hT (n + 1) n (by simp))
private def
    SingularMayerVietoris.homologyClassOfCycle (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) {i : ℕ}
    (z : K.X i) (j : ℕ) (hj : (ComplexShape.down ℕ).next i = j) (hz : (K.d i j).hom z = 0) :
    K.homology i :=
  (K.homologyπ i).hom (K.cyclesMk z j hj hz)
private theorem SingularMayerVietoris.connectingMap_lift_is_cycle
    {S : CategoryTheory.ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)} (hS : S.ShortExact)
    (n : ℕ) (z₂ : S.X₂.X (n + 1)) (z₁ : S.X₁.X n)
    (hz₁ : (S.f.f n).hom z₁ = (S.X₂.d (n + 1) n).hom z₂) (k : ℕ) : (S.X₁.d n k).hom z₁ = 0 :=
  hS.d_eq_zero_of_f_eq_d_apply (n + 1) n z₂ z₁ hz₁ k
private theorem SingularMayerVietoris.connectingMap_homologyClassOfCycle
    {S : CategoryTheory.ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)} (hS : S.ShortExact)
    (n : ℕ) (z₃ : S.X₃.X (n + 1)) (hz₃ : (S.X₃.d (n + 1) n).hom z₃ = 0) (z₂ : S.X₂.X (n + 1))
    (hz₂ : (S.g.f (n + 1)).hom z₂ = z₃) (z₁ : S.X₁.X n)
    (hz₁ : (S.f.f n).hom z₁ = (S.X₂.d (n + 1) n).hom z₂) :
    connectingMap hS n
        (homologyClassOfCycle S.X₃ z₃ n ((ComplexShape.down ℕ).next_eq' (by simp)) hz₃) =
      homologyClassOfCycle S.X₁ z₁ ((ComplexShape.down ℕ).next n) rfl
        (connectingMap_lift_is_cycle hS n z₂ z₁ hz₁ _) :=
  hS.δ_apply (n + 1) n (by simp) z₃ hz₃ z₂ hz₂ z₁ hz₁ _ rfl
private theorem SingularMayerVietoris.homology_fst_inl_mo1973_2361
    (K L : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) (a : K.homology n) :
    (HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.fst : K ⊞ L ⟶ K) n).hom
        ((HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.inl : K ⟶ K ⊞ L) n).hom
          a) =
      a := by
  have h :=
    HomologicalComplex.homologyMap_comp (CategoryTheory.Limits.biprod.inl : K ⟶ K ⊞ L)
      CategoryTheory.Limits.biprod.fst n
  rw [CategoryTheory.Limits.biprod.inl_fst, HomologicalComplex.homologyMap_id] at h
  exact (congrArg (fun f => f.hom a) h).symm
private theorem SingularMayerVietoris.homology_snd_inl_mo1973_2362
    (K L : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) (a : K.homology n) :
    (HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.snd : K ⊞ L ⟶ L) n).hom
        ((HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.inl : K ⟶ K ⊞ L) n).hom
          a) =
      0 := by
  have h :=
    HomologicalComplex.homologyMap_comp (CategoryTheory.Limits.biprod.inl : K ⟶ K ⊞ L)
      CategoryTheory.Limits.biprod.snd n
  rw [CategoryTheory.Limits.biprod.inl_snd, HomologicalComplex.homologyMap_zero] at h
  exact (congrArg (fun f => f.hom a) h).symm
private theorem SingularMayerVietoris.homology_fst_inr_mo1973_2363
    (K L : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) (b : L.homology n) :
    (HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.fst : K ⊞ L ⟶ K) n).hom
        ((HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.inr : L ⟶ K ⊞ L) n).hom
          b) =
      0 := by
  have h :=
    HomologicalComplex.homologyMap_comp (CategoryTheory.Limits.biprod.inr : L ⟶ K ⊞ L)
      CategoryTheory.Limits.biprod.fst n
  rw [CategoryTheory.Limits.biprod.inr_fst, HomologicalComplex.homologyMap_zero] at h
  exact (congrArg (fun f => f.hom b) h).symm
private theorem SingularMayerVietoris.homology_snd_inr_mo1973_2364
    (K L : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) (b : L.homology n) :
    (HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.snd : K ⊞ L ⟶ L) n).hom
        ((HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.inr : L ⟶ K ⊞ L) n).hom
          b) =
      b := by
  have h :=
    HomologicalComplex.homologyMap_comp (CategoryTheory.Limits.biprod.inr : L ⟶ K ⊞ L)
      CategoryTheory.Limits.biprod.snd n
  rw [CategoryTheory.Limits.biprod.inr_snd, HomologicalComplex.homologyMap_id] at h
  exact (congrArg (fun f => f.hom b) h).symm
private theorem SingularMayerVietoris.homology_biprod_total_mo1973_2365
    (K L : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) (a : (K ⊞ L).homology n) :
    (HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.inl : K ⟶ K ⊞ L) n).hom
          ((HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.fst : K ⊞ L ⟶ K) n).hom
            a) +
        (HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.inr : L ⟶ K ⊞ L) n).hom
          ((HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.snd : K ⊞ L ⟶ L) n).hom
            a) =
      a := by
  have h :
    HomologicalComplex.homologyMap
        (CategoryTheory.CategoryStruct.comp CategoryTheory.Limits.biprod.fst
              CategoryTheory.Limits.biprod.inl +
            CategoryTheory.CategoryStruct.comp CategoryTheory.Limits.biprod.snd
              CategoryTheory.Limits.biprod.inr :
          K ⊞ L ⟶ K ⊞ L)
        n =
      𝟙 ((K ⊞ L).homology n) := by
    rw [CategoryTheory.Limits.biprod.total, HomologicalComplex.homologyMap_id]
  rw [HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp] at h
  exact congrArg (fun f => f.hom a) h
private def
    SingularMayerVietoris.homologyBiprodEquiv (K L : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) :
    (K ⊞ L).homology n ≃ₗ[ℤ] (K.homology n × L.homology n) :=
  ({    toFun
          a :=
          ((HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.fst : K ⊞ L ⟶ K) n).hom
              a,
            (HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.snd : K ⊞ L ⟶ L) n).hom
              a)
        invFun
          a :=
          (HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.inl : K ⟶ K ⊞ L) n).hom
              a.1 +
            (HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.inr : L ⟶ K ⊞ L) n).hom
              a.2
        left_inv := homology_biprod_total_mo1973_2365 K L n
        right_inv
          a := by
          apply Prod.ext
          · change
              (HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.fst : K ⊞ L ⟶ K)
                      n).hom
                  ((HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.inl : K ⟶ K ⊞ L)
                          n).hom
                      a.1 +
                    (HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.inr : L ⟶ K ⊞ L)
                          n).hom
                      a.2) =
                a.1
            rw [map_add, homology_fst_inl_mo1973_2361, homology_fst_inr_mo1973_2363, add_zero]
          · change
              (HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.snd : K ⊞ L ⟶ L)
                      n).hom
                  ((HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.inl : K ⟶ K ⊞ L)
                          n).hom
                      a.1 +
                    (HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.inr : L ⟶ K ⊞ L)
                          n).hom
                      a.2) =
                a.2
            rw [map_add, homology_snd_inl_mo1973_2362, homology_snd_inr_mo1973_2364, zero_add]
        map_add' a
          b := by
          change (_, _) = (_, _)
          rw [map_add, map_add] } :
      (K ⊞ L).homology n ≃+ (K.homology n × L.homology n)).toIntLinearEquiv
private theorem SingularMayerVietoris.homologyBiprodEquiv_symm_apply
    (K L : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) (a : K.homology n × L.homology n) :
    (homologyBiprodEquiv K L n).symm a =
      (HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.inl : K ⟶ K ⊞ L) n).hom a.1 +
        (HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.inr : L ⟶ K ⊞ L) n).hom
          a.2 :=
  rfl
private theorem
    SingularMayerVietoris.homologyBiprodEquiv_desc {K : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    {L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (n : ℕ) {A : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : K ⟶ A) (g : L ⟶ A) (a : K.homology n × L.homology n) :
    (HomologicalComplex.homologyMap (CategoryTheory.Limits.biprod.desc f g) n).hom
        ((homologyBiprodEquiv K L n).symm a) =
      (HomologicalComplex.homologyMap f n).hom a.1 +
        (HomologicalComplex.homologyMap g n).hom a.2 := by
  rw [homologyBiprodEquiv_symm_apply, map_add]
  congr 1
  · have h :=
      HomologicalComplex.homologyMap_comp (CategoryTheory.Limits.biprod.inl : K ⟶ K ⊞ L)
        (CategoryTheory.Limits.biprod.desc f g) n
    rw [CategoryTheory.Limits.biprod.inl_desc] at h
    exact (congrArg (fun k => k.hom a.1) h).symm
  · have h :=
      HomologicalComplex.homologyMap_comp (CategoryTheory.Limits.biprod.inr : L ⟶ K ⊞ L)
        (CategoryTheory.Limits.biprod.desc f g) n
    rw [CategoryTheory.Limits.biprod.inr_desc] at h
    exact (congrArg (fun k => k.hom a.2) h).symm
private def SingularMayerVietoris.biprodSequenceFirstMap {A K L : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : A ⟶ K ⊞ L) (n : ℕ) : A.homology n →ₗ[ℤ] (K.homology n × L.homology n) :=
  (homologyBiprodEquiv K L n).toLinearMap.comp (homologyLinearMap f n)
private def SingularMayerVietoris.biprodSequenceSecondMap {K L B : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (g : K ⊞ L ⟶ B) (n : ℕ) : (K.homology n × L.homology n) →ₗ[ℤ] B.homology n :=
  (homologyLinearMap g n).comp (homologyBiprodEquiv K L n).symm.toLinearMap
private theorem SingularMayerVietoris.biprodSequenceSecondMap_desc
    {K L B : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : K ⟶ B) (g : L ⟶ B) (n : ℕ)
    (a : K.homology n × L.homology n) :
    biprodSequenceSecondMap (CategoryTheory.Limits.biprod.desc f g) n a =
      homologyLinearMap f n a.1 + homologyLinearMap g n a.2 :=
  homologyBiprodEquiv_desc n f g a
private theorem SingularMayerVietoris.biprodSequence_exact_at_leftHomology
    {A K L B : ChainComplex (ModuleCat.{0} ℤ) ℕ} {f : A ⟶ K ⊞ L} {g : K ⊞ L ⟶ B} {hfg : f ≫ g = 0}
    (hS : (CategoryTheory.ShortComplex.mk f g hfg).ShortExact) (n : ℕ) :
    LinearMap.range (connectingMap hS n) = LinearMap.ker (biprodSequenceFirstMap f n) := by
  rw [exact_at_leftHomology hS n]
  ext a
  change homologyLinearMap f n a = 0 ↔ homologyBiprodEquiv K L n (homologyLinearMap f n a) = 0
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    exact (homologyBiprodEquiv K L n).injective (h.trans (map_zero _).symm)
private theorem SingularMayerVietoris.biprodSequence_exact_at_middleHomology
    {A K L B : ChainComplex (ModuleCat.{0} ℤ) ℕ} {f : A ⟶ K ⊞ L} {g : K ⊞ L ⟶ B} {hfg : f ≫ g = 0}
    (hS : (CategoryTheory.ShortComplex.mk f g hfg).ShortExact) (n : ℕ) :
    LinearMap.range (biprodSequenceFirstMap f n) = LinearMap.ker (biprodSequenceSecondMap g n) := by
  ext a
  change
    (∃ b, homologyBiprodEquiv K L n (homologyLinearMap f n b) = a) ↔
      homologyLinearMap g n ((homologyBiprodEquiv K L n).symm a) = 0
  constructor
  · rintro ⟨b, rfl⟩
    rw [LinearEquiv.symm_apply_apply]
    have hb : homologyLinearMap f n b ∈ LinearMap.range (homologyLinearMap f n) := ⟨b, rfl⟩
    rw [exact_at_middleHomology hS n] at hb
    exact hb
  · intro ha
    have hb : (homologyBiprodEquiv K L n).symm a ∈ LinearMap.range (homologyLinearMap f n) := by
      rw [exact_at_middleHomology hS n]
      exact ha
    obtain ⟨b, hb⟩ := hb
    exact
      ⟨b,
        (congrArg (homologyBiprodEquiv K L n) hb).trans
          ((homologyBiprodEquiv K L n).apply_symm_apply a)⟩
private theorem SingularMayerVietoris.biprodSequence_exact_at_rightHomology
    {A K L B : ChainComplex (ModuleCat.{0} ℤ) ℕ} {f : A ⟶ K ⊞ L} {g : K ⊞ L ⟶ B} {hfg : f ≫ g = 0}
    (hS : (CategoryTheory.ShortComplex.mk f g hfg).ShortExact) (n : ℕ) :
    LinearMap.range (biprodSequenceSecondMap g (n + 1)) = LinearMap.ker (connectingMap hS n) := by
  rw [← exact_at_rightHomology hS n]
  ext b
  change
    (∃ a, homologyLinearMap g (n + 1) ((homologyBiprodEquiv K L (n + 1)).symm a) = b) ↔
      ∃ a, homologyLinearMap g (n + 1) a = b
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨(homologyBiprodEquiv K L (n + 1)).symm a, ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨homologyBiprodEquiv K L (n + 1) a, ?_⟩
    rwa [LinearEquiv.symm_apply_apply]
private theorem SingularMayerVietoris.biprodSequence_second_zero_surjective
    {A K L B : ChainComplex (ModuleCat.{0} ℤ) ℕ} {f : A ⟶ K ⊞ L} {g : K ⊞ L ⟶ B} {hfg : f ≫ g = 0}
    (hS : (CategoryTheory.ShortComplex.mk f g hfg).ShortExact) :
    Function.Surjective (biprodSequenceSecondMap g 0) :=
  (homologyLinearMap_second_zero_surjective hS).comp (homologyBiprodEquiv K L 0).symm.surjective
abbrev SingularMayerVietoris.SingularHomology (Y : Type) [TopologicalSpace Y] (n : ℕ) :=
  (FirstHurewicz.singularComplex Y).homology n
abbrev SingularMayerVietoris.singularHomologyMap {Y Z : Type} [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(Y, Z)) (n : ℕ) :
    SingularHomology Y n →ₗ[ℤ] SingularHomology Z n :=
  homologyLinearMap (FirstHurewicz.singularChainMap f) n
@[simp]
private theorem SingularMayerVietoris.singularHomologyMap_one {Y Z : Type} [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(Y, Z)) :
    singularHomologyMap f 1 = FirstHurewicz.inducedHomology f :=
  rfl
private abbrev SingularMayerVietoris.SmallHomology {X : Type} [TopologicalSpace X] (U V : Set X)
    (n : ℕ) :=
  (smallComplex U V).homology n
private def SingularMayerVietoris.smallLeftHomologyMap {X : Type} [TopologicalSpace X] (U V : Set X)
    (n : ℕ) :
    SingularHomology (U ∩ V : Set X) n →ₗ[ℤ] (SingularHomology U n × SingularHomology V n) :=
  biprodSequenceFirstMap (leftMap U V) n
private def
    SingularMayerVietoris.smallRightHomologyMap {X : Type} [TopologicalSpace X] (U V : Set X)
    (n : ℕ) : (SingularHomology U n × SingularHomology V n) →ₗ[ℤ] SmallHomology U V n :=
  biprodSequenceSecondMap (rightMap U V) n
private def SingularMayerVietoris.smallConnectingMap {X : Type} [TopologicalSpace X] (U V : Set X)
    (n : ℕ) : SmallHomology U V (n + 1) →ₗ[ℤ] SingularHomology (U ∩ V : Set X) n :=
  connectingMap (chainSequence_shortExact U V) n
private def
    SingularMayerVietoris.smallHomologyComparison {X : Type} [TopologicalSpace X] (U V : Set X)
    (n : ℕ) : SmallHomology U V n →ₗ[ℤ] SingularHomology X n :=
  homologyLinearMap (smallInclusion U V) n
private theorem
    SingularMayerVietoris.smallLeftHomologyMap_components {X : Type} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (a : SingularHomology (U ∩ V : Set X) n) :
    smallLeftHomologyMap U V n a =
      (homologyLinearMap
          (leftMap U V ≫
            (CategoryTheory.Limits.biprod.fst :
              middleComplex U V ⟶ FirstHurewicz.singularComplex U))
          n a,
        homologyLinearMap
          (leftMap U V ≫
            (CategoryTheory.Limits.biprod.snd :
              middleComplex U V ⟶ FirstHurewicz.singularComplex V))
          n a) := by
  apply Prod.ext
  · exact
      (LinearMap.congr_fun
          (homologyLinearMap_comp (leftMap U V) CategoryTheory.Limits.biprod.fst n) a).symm
  · exact
      (LinearMap.congr_fun
          (homologyLinearMap_comp (leftMap U V) CategoryTheory.Limits.biprod.snd n) a).symm
private theorem
    SingularMayerVietoris.smallRightHomologyMap_components {X : Type} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (a : SingularHomology U n × SingularHomology V n) :
    smallRightHomologyMap U V n a =
      homologyLinearMap
          ((CategoryTheory.Limits.biprod.inl :
              FirstHurewicz.singularComplex U ⟶ middleComplex U V) ≫
            rightMap U V)
          n a.1 +
        homologyLinearMap
          ((CategoryTheory.Limits.biprod.inr :
              FirstHurewicz.singularComplex V ⟶ middleComplex U V) ≫
            rightMap U V)
          n a.2 := by
  rw [inl_rightMap, inr_rightMap]
  exact biprodSequenceSecondMap_desc (toSmallLeft U V) (toSmallRight U V) n a
private theorem SingularMayerVietoris.smallLeftHomologyMap_apply {X : Type} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (a : SingularHomology (U ∩ V : Set X) n) :
    smallLeftHomologyMap U V n a =
      (singularHomologyMap (ContinuousMap.inclusion (Set.inter_subset_left : U ∩ V ⊆ U)) n a,
        -singularHomologyMap (ContinuousMap.inclusion (Set.inter_subset_right : U ∩ V ⊆ V)) n
            a) := by
  rw [smallLeftHomologyMap_components, leftMap_fst, leftMap_snd, homologyLinearMap_neg]
  rfl
private theorem SingularMayerVietoris.smallRightHomologyMap_apply {X : Type} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (a : SingularHomology U n × SingularHomology V n) :
    smallRightHomologyMap U V n a =
      homologyLinearMap (toSmallLeft U V) n a.1 + homologyLinearMap (toSmallRight U V) n a.2 := by
  rw [smallRightHomologyMap_components, inl_rightMap, inr_rightMap]
private theorem SingularMayerVietoris.smallHomologyComparison_right {X : Type} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (a : SingularHomology U n × SingularHomology V n) :
    smallHomologyComparison U V n (smallRightHomologyMap U V n a) =
      singularHomologyMap (subtypeInclusion U) n a.1 +
        singularHomologyMap (subtypeInclusion V) n a.2 := by
  rw [smallRightHomologyMap_apply, map_add]
  apply congrArg₂ (· + ·)
  · change
      homologyLinearMap (smallInclusion U V) n (homologyLinearMap (toSmallLeft U V) n a.1) = _
    rw [← LinearMap.comp_apply, ← homologyLinearMap_comp, toSmallLeft_inclusion]
  · change
      homologyLinearMap (smallInclusion U V) n (homologyLinearMap (toSmallRight U V) n a.2) = _
    rw [← LinearMap.comp_apply, ← homologyLinearMap_comp, toSmallRight_inclusion]
private theorem SingularMayerVietoris.small_exact_at_intersection {X : Type} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    LinearMap.range (smallConnectingMap U V n) = LinearMap.ker (smallLeftHomologyMap U V n) :=
  biprodSequence_exact_at_leftHomology (chainSequence_shortExact U V) n
private theorem
    SingularMayerVietoris.small_exact_at_pair {X : Type} [TopologicalSpace X] (U V : Set X)
    (n : ℕ) :
    LinearMap.range (smallLeftHomologyMap U V n) = LinearMap.ker (smallRightHomologyMap U V n) :=
  biprodSequence_exact_at_middleHomology (chainSequence_shortExact U V) n
private theorem SingularMayerVietoris.small_exact_at_smallHomology {X : Type} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    LinearMap.range (smallRightHomologyMap U V (n + 1)) =
      LinearMap.ker (smallConnectingMap U V n) :=
  biprodSequence_exact_at_rightHomology (chainSequence_shortExact U V) n
private theorem SingularMayerVietoris.smallRightHomologyMap_zero_surjective {X : Type}
    [TopologicalSpace X] (U V : Set X) : Function.Surjective (smallRightHomologyMap U V 0) :=
  biprodSequence_second_zero_surjective (chainSequence_shortExact U V)
private theorem
    SingularMayerVietoris.smallLeftHomologyMap_comp_right {X : Type} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : (smallRightHomologyMap U V n).comp (smallLeftHomologyMap U V n) = 0 :=
  by
  apply LinearMap.ext
  intro a
  have ha : smallLeftHomologyMap U V n a ∈ LinearMap.range (smallLeftHomologyMap U V n) :=
    ⟨a, rfl⟩
  rw [small_exact_at_pair] at ha
  exact ha
private theorem SingularMayerVietoris.rightTransport_range_eq_ker {A P B C : Type*} [AddCommGroup A]
    [Module ℤ A] [AddCommGroup P] [Module ℤ P] [AddCommGroup B] [Module ℤ B] [AddCommGroup C]
    [Module ℤ C] (e : B ≃ₗ[ℤ] C) (g : P →ₗ[ℤ] B) (δ : B →ₗ[ℤ] A)
    (h : LinearMap.range g = LinearMap.ker δ) :
    LinearMap.range (e.toLinearMap.comp g) = LinearMap.ker (δ.comp e.symm.toLinearMap) := by
  ext c
  change (∃ p, e (g p) = c) ↔ δ (e.symm c) = 0
  constructor
  · rintro ⟨p, rfl⟩
    rw [LinearEquiv.symm_apply_apply]
    have hp : g p ∈ LinearMap.range g := ⟨p, rfl⟩
    rw [h] at hp
    exact hp
  · intro hc
    have hp : e.symm c ∈ LinearMap.range g := by
      rw [h]
      exact hc
    obtain ⟨p, hp⟩ := hp
    exact ⟨p, (congrArg e hp).trans (e.apply_symm_apply c)⟩
private theorem
    SingularMayerVietoris.rightTransport_connecting_range {A B C : Type*} [AddCommGroup A]
    [Module ℤ A] [AddCommGroup B] [Module ℤ B] [AddCommGroup C] [Module ℤ C] (e : B ≃ₗ[ℤ] C)
    (δ : B →ₗ[ℤ] A) : LinearMap.range (δ.comp e.symm.toLinearMap) = LinearMap.range δ :=
  e.symm.range_comp δ
private theorem SingularMayerVietoris.rightTransport_second_ker {P B C : Type*} [AddCommGroup P]
    [Module ℤ P] [AddCommGroup B] [Module ℤ B] [AddCommGroup C] [Module ℤ C] (e : B ≃ₗ[ℤ] C)
    (g : P →ₗ[ℤ] B) : LinearMap.ker (e.toLinearMap.comp g) = LinearMap.ker g :=
  e.ker_comp g
private theorem
    SingularMayerVietoris.rightTransport_second_surjective {P B C : Type*} [AddCommGroup P]
    [Module ℤ P] [AddCommGroup B] [Module ℤ B] [AddCommGroup C] [Module ℤ C] (e : B ≃ₗ[ℤ] C)
    (g : P →ₗ[ℤ] B) (hg : Function.Surjective g) : Function.Surjective (e.toLinearMap.comp g) :=
  e.surjective.comp hg
private abbrev SingularMayerVietoris.ModuleHomology.Cycle (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    (n : ℕ) :=
  LinearMap.ker (K.d n ((ComplexShape.down ℕ).next n)).hom
private instance
    SingularMayerVietoris.ModuleHomology.cycleModule (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    (n : ℕ) : Module ℤ (SingularMayerVietoris.ModuleHomology.Cycle K n) :=
  (SingularMayerVietoris.ModuleHomology.Cycle K n).module
private theorem SingularMayerVietoris.ModuleHomology.next_nat (n : ℕ) :
    (ComplexShape.down ℕ).next n = n - 1 := by cases n <;> simp
private theorem SingularMayerVietoris.ModuleHomology.cycle_condition
    (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (c : SingularMayerVietoris.ModuleHomology.Cycle K n) : (K.d n (n - 1)).hom c.1 = 0 := by
  rw [← next_nat n]
  exact c.2
private def
    SingularMayerVietoris.ModuleHomology.mkCycle (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (c : K.X n) (hc : (K.d n (n - 1)).hom c = 0) :
    SingularMayerVietoris.ModuleHomology.Cycle K n :=
  ⟨c, by
    change (K.d n ((ComplexShape.down ℕ).next n)).hom c = 0
    rw [next_nat n]
    exact hc⟩
private def SingularMayerVietoris.ModuleHomology.cycleClass (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    (n : ℕ) : SingularMayerVietoris.ModuleHomology.Cycle K n →ₗ[ℤ] K.homology n :=
  FirstHurewicz.ChainHomology.shortCycleClass (K.sc n)
private theorem SingularMayerVietoris.ModuleHomology.cycleClass_surjective
    (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) : Function.Surjective (cycleClass K n) :=
  FirstHurewicz.ChainHomology.shortCycleClass_surjective (K.sc n)
private theorem SingularMayerVietoris.ModuleHomology.cycleClass_eq_zero_iff
    (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (c : SingularMayerVietoris.ModuleHomology.Cycle K n) :
    cycleClass K n c = 0 ↔ ∃ b : K.X (n + 1), (K.d (n + 1) n).hom b = c.1 := by
  refine (FirstHurewicz.ChainHomology.shortCycleClass_eq_zero_iff (K.sc n) c).trans ?_
  change
    (∃ b : K.X ((ComplexShape.down ℕ).prev n),
        (K.d ((ComplexShape.down ℕ).prev n) n).hom b = c.1) ↔
      _
  rw [ChainComplex.prev]
private theorem SingularMayerVietoris.ModuleHomology.cycleClass_eq_iff
    (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (c d : SingularMayerVietoris.ModuleHomology.Cycle K n) :
    cycleClass K n c = cycleClass K n d ↔ ∃ b : K.X (n + 1), (K.d (n + 1) n).hom b = c.1 - d.1 := by
  simpa only [map_sub, sub_eq_zero, Submodule.coe_sub] using cycleClass_eq_zero_iff K n (c - d)
private def
    SingularMayerVietoris.ModuleHomology.boundaryCycle (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    (n : ℕ) (b : K.X (n + 1)) : SingularMayerVietoris.ModuleHomology.Cycle K n :=
  mkCycle K n ((K.d (n + 1) n).hom b)
    (congrArg (fun f : K.X (n + 1) ⟶ K.X (n - 1) => f.hom b) (K.d_comp_d (n + 1) n (n - 1)))
private abbrev
    SingularMayerVietoris.ModuleHomology.shortMap {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : L ⟶ K) (n : ℕ) : L.sc n ⟶ K.sc n :=
  (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).map f
private def SingularMayerVietoris.ModuleHomology.mapCycles {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : L ⟶ K) (n : ℕ) :
    SingularMayerVietoris.ModuleHomology.Cycle L n →ₗ[ℤ]
      SingularMayerVietoris.ModuleHomology.Cycle K n :=
  ((L.sc n).moduleCatCyclesIso.inv ≫
      CategoryTheory.ShortComplex.cyclesMap (shortMap f n) ≫ (K.sc n).moduleCatCyclesIso.hom).hom
@[simp]
private theorem SingularMayerVietoris.ModuleHomology.mapCycles_val
    {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : L ⟶ K) (n : ℕ)
    (c : SingularMayerVietoris.ModuleHomology.Cycle L n) :
    (mapCycles f n c).1 = (f.f n).hom c.1 := by
  have hcat :
    (L.sc n).moduleCatCyclesIso.inv ≫
        CategoryTheory.ShortComplex.cyclesMap (shortMap f n) ≫
          (K.sc n).moduleCatCyclesIso.hom ≫ (K.sc n).moduleCatLeftHomologyData.i =
      (L.sc n).moduleCatLeftHomologyData.i ≫ (shortMap f n).τ₂ := by
    rw [(K.sc n).moduleCatCyclesIso_hom_i, CategoryTheory.ShortComplex.cyclesMap_i,
      (L.sc n).moduleCatCyclesIso_inv_iCycles_assoc]
  exact congrArg (fun g => g.hom c) hcat
private theorem SingularMayerVietoris.ModuleHomology.homologyMap_cycleClass
    {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : L ⟶ K) (n : ℕ)
    (c : SingularMayerVietoris.ModuleHomology.Cycle L n) :
    (HomologicalComplex.homologyMap f n).hom (cycleClass L n c) =
      cycleClass K n (mapCycles f n c) := by
  have hcat :
    (L.sc n).moduleCatLeftHomologyData.π ≫
        (L.sc n).moduleCatHomologyIso.inv ≫
          CategoryTheory.ShortComplex.homologyMap (shortMap f n) =
      ((L.sc n).moduleCatCyclesIso.inv ≫
          CategoryTheory.ShortComplex.cyclesMap (shortMap f n) ≫
            (K.sc n).moduleCatCyclesIso.hom) ≫
        (K.sc n).moduleCatLeftHomologyData.π ≫ (K.sc n).moduleCatHomologyIso.inv := by
    simp only [CategoryTheory.Category.assoc, ← (L.sc n).moduleCatCyclesIso_inv_π_assoc,
      ← (K.sc n).moduleCatCyclesIso_inv_π, CategoryTheory.Iso.hom_inv_id_assoc]
    rw [CategoryTheory.ShortComplex.homologyπ_naturality]
  exact congrArg (fun g => g.hom c) hcat
private theorem SingularMayerVietoris.ModuleHomology.homologyMap_surjective_of_cycle_lifting
    {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : L ⟶ K) (n : ℕ)
    (hlift :
      ∀ c : SingularMayerVietoris.ModuleHomology.Cycle K n,
        ∃ z : SingularMayerVietoris.ModuleHomology.Cycle L n,
          ∃ b : K.X (n + 1), (K.d (n + 1) n).hom b = (c.1 : K.X n) - (f.f n).hom z.1) :
    Function.Surjective (HomologicalComplex.homologyMap f n).hom := by
  intro h
  obtain ⟨c, rfl⟩ := cycleClass_surjective K n h
  obtain ⟨z, b, hb⟩ := hlift c
  refine ⟨cycleClass L n z, ?_⟩
  rw [homologyMap_cycleClass]
  apply Eq.symm
  apply (cycleClass_eq_iff K n c (mapCycles f n z)).mpr
  exact ⟨b, by simpa only [mapCycles_val] using hb⟩
private theorem SingularMayerVietoris.ModuleHomology.homologyMap_injective_of_boundary_lifting
    {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : L ⟶ K) (n : ℕ)
    (hlift :
      ∀ c : SingularMayerVietoris.ModuleHomology.Cycle L n,
        ∀ b : K.X (n + 1),
          (K.d (n + 1) n).hom b = (f.f n).hom c.1 →
            ∃ a : L.X (n + 1), (L.d (n + 1) n).hom a = c.1) :
    Function.Injective (HomologicalComplex.homologyMap f n).hom := by
  intro x y hxy
  obtain ⟨c, rfl⟩ := cycleClass_surjective L n x
  obtain ⟨d, rfl⟩ := cycleClass_surjective L n y
  have hz : (HomologicalComplex.homologyMap f n).hom (cycleClass L n (c - d)) = 0 := by
    simp only [map_sub]
    rw [hxy, sub_self]
  rw [homologyMap_cycleClass] at hz
  obtain ⟨b, hb⟩ := (cycleClass_eq_zero_iff K n (mapCycles f n (c - d))).mp hz
  apply (cycleClass_eq_iff L n c d).mpr
  exact hlift (c - d) b (hb.trans (mapCycles_val f n (c - d)))
private theorem SingularMayerVietoris.ModuleHomology.quasiIsoAt_of_cycle_boundary_lifting
    {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : L ⟶ K) (n : ℕ)
    (hsurj :
      ∀ c : SingularMayerVietoris.ModuleHomology.Cycle K n,
        ∃ z : SingularMayerVietoris.ModuleHomology.Cycle L n,
          ∃ b : K.X (n + 1), (K.d (n + 1) n).hom b = (c.1 : K.X n) - (f.f n).hom z.1)
    (hinj :
      ∀ c : SingularMayerVietoris.ModuleHomology.Cycle L n,
        ∀ b : K.X (n + 1),
          (K.d (n + 1) n).hom b = (f.f n).hom c.1 →
            ∃ a : L.X (n + 1), (L.d (n + 1) n).hom a = c.1) :
    QuasiIsoAt f n := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).mpr
  exact
    ⟨homologyMap_injective_of_boundary_lifting f n hinj,
      homologyMap_surjective_of_cycle_lifting f n hsurj⟩
private theorem SingularMayerVietoris.ModuleHomology.quasiIso_of_cycle_boundary_lifting
    {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : L ⟶ K)
    (hsurj :
      ∀ n,
        ∀ c : SingularMayerVietoris.ModuleHomology.Cycle K n,
          ∃ z : SingularMayerVietoris.ModuleHomology.Cycle L n,
            ∃ b : K.X (n + 1), (K.d (n + 1) n).hom b = (c.1 : K.X n) - (f.f n).hom z.1)
    (hinj :
      ∀ n,
        ∀ c : SingularMayerVietoris.ModuleHomology.Cycle L n,
          ∀ b : K.X (n + 1),
            (K.d (n + 1) n).hom b = (f.f n).hom c.1 →
              ∃ a : L.X (n + 1), (L.d (n + 1) n).hom a = c.1) :
    QuasiIso f := by
  rw [quasiIso_iff]
  intro n
  exact quasiIsoAt_of_cycle_boundary_lifting f n (hsurj n) (hinj n)
private theorem SingularMayerVietoris.ModuleHomology.cycle_of_boundary_relation
    {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : L ⟶ K) (n : ℕ)
    (hf : Function.Injective (f.f (n - 1)).hom) (c : K.X n) (hc : (K.d n (n - 1)).hom c = 0)
    (z : L.X n) (b : K.X (n + 1)) (hb : (K.d (n + 1) n).hom b = c - (f.f n).hom z) :
    (L.d n (n - 1)).hom z = 0 := by
  have hdd : (K.d n (n - 1)).hom ((K.d (n + 1) n).hom b) = 0 :=
    congrArg (fun g : K.X (n + 1) ⟶ K.X (n - 1) => g.hom b) (K.d_comp_d (n + 1) n (n - 1))
  have he := congrArg (K.d n (n - 1)).hom hb
  rw [hdd, map_sub, hc, zero_sub] at he
  have hz : (K.d n (n - 1)).hom ((f.f n).hom z) = 0 := neg_eq_zero.mp he.symm
  apply hf
  rw [map_zero]
  exact (congrArg (fun g : L.X n ⟶ K.X (n - 1) => g.hom z) (f.comm n (n - 1))).symm.trans hz
private theorem SingularMayerVietoris.ModuleHomology.quasiIso_of_injective_chain_conditions
    {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : L ⟶ K)
    (hf : ∀ n, Function.Injective (f.f n).hom)
    (hsurj :
      ∀ n,
        ∀ c : K.X n,
          (K.d n (n - 1)).hom c = 0 →
            ∃ z : L.X n, ∃ b : K.X (n + 1), (K.d (n + 1) n).hom b = c - (f.f n).hom z)
    (hinj :
      ∀ n,
        ∀ c : L.X n,
          (L.d n (n - 1)).hom c = 0 →
            ∀ b : K.X (n + 1),
              (K.d (n + 1) n).hom b = (f.f n).hom c →
                ∃ a : L.X (n + 1), (L.d (n + 1) n).hom a = c) :
    QuasiIso f := by
  apply quasiIso_of_cycle_boundary_lifting f
  · intro n c
    obtain ⟨z, b, hb⟩ := hsurj n c.1 (cycle_condition K n c)
    refine ⟨mkCycle L n z ?_, b, hb⟩
    exact cycle_of_boundary_relation f n (hf (n - 1)) c.1 (cycle_condition K n c) z b hb
  · intro n c b hb
    exact hinj n c.1 (cycle_condition L n c) b hb
private def
    SingularMayerVietoris.affineSimplex {n p : ℕ} (v : Fin (n + 1) → FirstHurewicz.Simplex p) :
    C(FirstHurewicz.Simplex n, FirstHurewicz.Simplex p)
    where
  toFun
    t :=
    ⟨∑ i, t i • (v i : Fin (p + 1) → ℝ),
      (SimplexSet.convex ℝ (Fin (p + 1))).sum_mem (fun i _ => SimplexSet.zero_le t i)
        (SimplexSet.sum_eq_one t) (fun i _ => (v i).property)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact
      continuous_finsetSum _
        (fun i _ => ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)
@[simp]
private theorem SingularMayerVietoris.affineSimplex_coordinate {n p : ℕ}
    (v : Fin (n + 1) → FirstHurewicz.Simplex p) (t : FirstHurewicz.Simplex n) (j : Fin (p + 1)) :
    affineSimplex v t j = ∑ i, t i * v i j := by
  change (∑ i, t i • (v i : Fin (p + 1) → ℝ)) j = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
@[simp]
private theorem SingularMayerVietoris.affineSimplex_vertex {n p : ℕ}
    (v : Fin (n + 1) → FirstHurewicz.Simplex p) (i : Fin (n + 1)) :
    affineSimplex v (SimplexSet.vertex (S := ℝ) i) = v i := by
  apply Subtype.ext
  change
    (∑ j : Fin (n + 1), ((Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j) • (v j : Fin (p + 1) → ℝ)) =
      (v i : Fin (p + 1) → ℝ)
  simp [Pi.single_apply]
private def SingularMayerVietoris.stdVertices (n : ℕ) : Fin (n + 1) → FirstHurewicz.Simplex n :=
  SimplexSet.vertex
@[simp]
private theorem SingularMayerVietoris.affineSimplex_stdVertices (n : ℕ) :
    affineSimplex (stdVertices n) = ContinuousMap.id (FirstHurewicz.Simplex n) := by
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  funext j
  change (∑ i, t i • Pi.single i (1 : ℝ)) j = t j
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
private theorem SingularMayerVietoris.affineSimplex_face {n p : ℕ}
    (v : Fin (n + 2) → FirstHurewicz.Simplex p) (i : Fin (n + 2)) :
    (affineSimplex v).comp (FirstHurewicz.simplexFace n i) =
      affineSimplex (fun j => v (i.succAbove j)) := by
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  change
    (∑ j : Fin (n + 2), FirstHurewicz.simplexFace n i t j • (v j : Fin (p + 1) → ℝ)) =
      ∑ j : Fin (n + 1), t j • (v (i.succAbove j) : Fin (p + 1) → ℝ)
  rw [Fin.sum_univ_succAbove _ i]
  simp only [FirstHurewicz.simplexFace_apply_self, zero_smul,
    FirstHurewicz.simplexFace_apply_succAbove, zero_add]
private theorem SingularMayerVietoris.affineSimplex_comp {m n p : ℕ}
    (v : Fin (n + 1) → FirstHurewicz.Simplex p) (w : Fin (m + 1) → FirstHurewicz.Simplex n) :
    (affineSimplex v).comp (affineSimplex w) = affineSimplex (fun j => affineSimplex v (w j)) := by
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  funext k
  change
    affineSimplex v (affineSimplex w t) k = affineSimplex (fun j => affineSimplex v (w j)) t k
  simp only [affineSimplex_coordinate, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
private theorem SingularMayerVietoris.affineSimplex_mem_convexHull {n p : ℕ}
    (v : Fin (n + 1) → FirstHurewicz.Simplex p) (t : FirstHurewicz.Simplex n) :
    (affineSimplex v t : Fin (p + 1) → ℝ) ∈
      convexHull ℝ (Set.range fun i => (v i : Fin (p + 1) → ℝ)) := by
  change (∑ i, t i • (v i : Fin (p + 1) → ℝ)) ∈ _
  apply (convex_convexHull ℝ _).sum_mem
  · intro i _
    exact SimplexSet.zero_le t i
  · exact SimplexSet.sum_eq_one t
  · intro i _
    exact subset_convexHull ℝ _ (Set.mem_range_self i)
private def SingularMayerVietoris.simplexBarycenter {n p : ℕ}
    (v : Fin (n + 1) → FirstHurewicz.Simplex p) : FirstHurewicz.Simplex p :=
  affineSimplex v (SimplexSet.barycenter : FirstHurewicz.Simplex n)
private theorem SingularMayerVietoris.simplexBarycenter_coe {n p : ℕ}
    (v : Fin (n + 1) → FirstHurewicz.Simplex p) :
    (simplexBarycenter v : Fin (p + 1) → ℝ) =
      ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i, (v i : Fin (p + 1) → ℝ) := by
  change (∑ i, (Fintype.card (Fin (n + 1)) : ℝ)⁻¹ • (v i : Fin (p + 1) → ℝ)) = _
  simp only [Fintype.card_fin, Finset.smul_sum]
private theorem SingularMayerVietoris.affineSimplex_simplexBarycenter {m n p : ℕ}
    (v : Fin (n + 1) → FirstHurewicz.Simplex p) (w : Fin (m + 1) → FirstHurewicz.Simplex n) :
    affineSimplex v (simplexBarycenter w) = simplexBarycenter (fun j => affineSimplex v (w j)) :=
  ContinuousMap.congr_fun (affineSimplex_comp v w)
    (SimplexSet.barycenter : FirstHurewicz.Simplex m)
abbrev SingularMayerVietoris.FormalChains (V : Type*) (n : ℕ) :=
  (Fin n → V) →₀ ℤ
private def
    SingularMayerVietoris.formalSimplex {V : Type*} {n : ℕ} (v : Fin n → V) : FormalChains V n :=
  Finsupp.single v 1
private def SingularMayerVietoris.formalLift {V M : Type*} {n : ℕ} [AddCommGroup M] [Module ℤ M]
    (f : (Fin n → V) → M) : FormalChains V n →ₗ[ℤ] M :=
  Finsupp.linearCombination ℤ f
@[simp]
private theorem SingularMayerVietoris.formalLift_simplex {V M : Type*} {n : ℕ} [AddCommGroup M]
    [modM : Module ℤ M] (f : (Fin n → V) → M) (v : Fin n → V) :
    formalLift f (formalSimplex v) = f v := by
  exact (Finsupp.linearCombination_single ℤ 1 v).trans (modM.one_smul (f v))
private theorem
    SingularMayerVietoris.formalChains_ext {V M : Type*} {n : ℕ} [AddCommGroup M] [Module ℤ M]
    {f g : FormalChains V n →ₗ[ℤ] M} (h : ∀ v, f (formalSimplex v) = g (formalSimplex v)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro v z
  have hs : Finsupp.single v z = z • formalSimplex v := by
    simp [formalSimplex, Finsupp.smul_single]
  rw [hs, f.map_smul, g.map_smul, h]
private def SingularMayerVietoris.formalMap {V W : Type*} (f : V → W) (n : ℕ) :
    FormalChains V n →ₗ[ℤ] FormalChains W n :=
  Finsupp.lmapDomain ℤ ℤ (fun v => f ∘ v)
@[simp]
private theorem SingularMayerVietoris.formalMap_simplex {V W : Type*} (f : V → W) {n : ℕ}
    (v : Fin n → V) : formalMap f n (formalSimplex v) = formalSimplex (f ∘ v) := by
  simp [formalMap, formalSimplex]
private def SingularMayerVietoris.formalCone {V : Type*} (a : V) (n : ℕ) :
    FormalChains V n →ₗ[ℤ] FormalChains V (n + 1) :=
  Finsupp.lmapDomain ℤ ℤ (fun v => Fin.cons a v)
@[simp]
private theorem
    SingularMayerVietoris.formalCone_simplex {V : Type*} (a : V) {n : ℕ} (v : Fin n → V) :
    formalCone a n (formalSimplex v) = formalSimplex (Fin.cons a v) := by
  simp [formalCone, formalSimplex]
private def SingularMayerVietoris.formalBoundary {V : Type*} (n : ℕ) :
    FormalChains V (n + 1) →ₗ[ℤ] FormalChains V n :=
  formalLift fun v => ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • formalSimplex (v ∘ i.succAbove)
@[simp]
private theorem
    SingularMayerVietoris.formalBoundary_simplex {V : Type*} (n : ℕ) (v : Fin (n + 1) → V) :
    formalBoundary n (formalSimplex v) =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • formalSimplex (v ∘ i.succAbove) :=
  formalLift_simplex _ _
private theorem SingularMayerVietoris.formalBoundary_cone_zero {V : Type*} (a : V)
    (c : FormalChains V 0) : formalBoundary 0 (formalCone a 0 c) = c := by
  have h : (formalBoundary 0).comp (formalCone a 0) = LinearMap.id := by
    apply formalChains_ext
    intro v
    simp only [LinearMap.comp_apply, formalCone_simplex, formalBoundary_simplex,
      LinearMap.id_apply]
    change
      (∑ i : Fin 1, (-1 : ℤ) ^ i.val • formalSimplex (Fin.cons a v ∘ i.succAbove)) =
        formalSimplex v
    simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
    congr 1
  exact LinearMap.congr_fun h c
private theorem SingularMayerVietoris.formalBoundary_cone {V : Type*} (a : V) (n : ℕ)
    (c : FormalChains V (n + 1)) :
    formalBoundary (n + 1) (formalCone a (n + 1) c) = c - formalCone a n (formalBoundary n c) := by
  have h :
    (formalBoundary (n + 1)).comp (formalCone a (n + 1)) =
      LinearMap.id - (formalCone a n).comp (formalBoundary n) := by
    apply formalChains_ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, formalCone_simplex,
      formalBoundary_simplex]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul]
    have hz : Fin.cons a v ∘ (0 : Fin (n + 2)).succAbove = v := by
      funext i
      simp
    rw [hz, sub_eq_add_neg]
    congr 1
    rw [map_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Fin.cons_comp_succ_succAbove,
      map_smul, formalCone_simplex]
    rfl
  exact LinearMap.congr_fun h c
private theorem SingularMayerVietoris.formalBoundary_comp {V : Type*} (n : ℕ) :
    (formalBoundary (V := V) n).comp (formalBoundary (n + 1)) = 0 := by
  induction n with
  | zero =>
    apply formalChains_ext
    intro v
    change formalBoundary 0 (formalBoundary 1 (formalSimplex v)) = 0
    have hv : formalSimplex v = formalCone (v 0) 1 (formalSimplex (Fin.tail v)) := by
      rw [formalCone_simplex, Fin.cons_self_tail]
    rw [hv, formalBoundary_cone, map_sub, formalBoundary_cone_zero, sub_self]
  | succ n ih =>
    apply formalChains_ext
    intro v
    change formalBoundary (n + 1) (formalBoundary (n + 2) (formalSimplex v)) = 0
    have hv : formalSimplex v = formalCone (v 0) (n + 2) (formalSimplex (Fin.tail v)) := by
      rw [formalCone_simplex, Fin.cons_self_tail]
    have hb := LinearMap.congr_fun ih (formalSimplex (Fin.tail v))
    change formalBoundary n (formalBoundary (n + 1) (formalSimplex (Fin.tail v))) = 0 at hb
    rw [hv, formalBoundary_cone, map_sub, formalBoundary_cone, hb, map_zero, sub_zero, sub_self]
@[simp]
private theorem SingularMayerVietoris.formalBoundary_boundary {V : Type*} (n : ℕ)
    (c : FormalChains V (n + 2)) : formalBoundary n (formalBoundary (n + 1) c) = 0 :=
  LinearMap.congr_fun (formalBoundary_comp n) c
private theorem SingularMayerVietoris.formalMap_boundary {V W : Type*} (f : V → W) (n : ℕ)
    (c : FormalChains V (n + 1)) :
    formalMap f n (formalBoundary n c) = formalBoundary n (formalMap f (n + 1) c) := by
  have h :
    (formalMap f n).comp (formalBoundary n) = (formalBoundary n).comp (formalMap f (n + 1)) := by
    apply formalChains_ext
    intro v
    simp only [LinearMap.comp_apply, formalBoundary_simplex, map_sum, map_smul, formalMap_simplex,
      Function.comp_assoc]
  exact LinearMap.congr_fun h c
private theorem SingularMayerVietoris.formalMap_cone {V W : Type*} (f : V → W) (a : V) (n : ℕ)
    (c : FormalChains V n) :
    formalMap f (n + 1) (formalCone a n c) = formalCone (f a) n (formalMap f n c) := by
  have h :
    (formalMap f (n + 1)).comp (formalCone a n) = (formalCone (f a) n).comp (formalMap f n) := by
    apply formalChains_ext
    intro v
    simp only [LinearMap.comp_apply, formalCone_simplex, formalMap_simplex]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  exact LinearMap.congr_fun h c
private abbrev SingularMayerVietoris.FormalCenter (V : Type*) :=
  ∀ n : ℕ, (Fin (n + 1) → V) → V
private def SingularMayerVietoris.formalSubdivision {V : Type*} (center : FormalCenter V) :
    (n : ℕ) → FormalChains V n →ₗ[ℤ] FormalChains V n
  | 0 => LinearMap.id
  | n + 1 =>
    formalLift fun v =>
      formalCone (center n v) n (formalSubdivision center n (formalBoundary n (formalSimplex v)))
@[simp]
private theorem SingularMayerVietoris.formalSubdivision_zero {V : Type*} (center : FormalCenter V)
    (c : FormalChains V 0) : formalSubdivision center 0 c = c :=
  rfl
@[simp]
private theorem
    SingularMayerVietoris.formalSubdivision_simplex_succ {V : Type*} (center : FormalCenter V)
    (n : ℕ) (v : Fin (n + 1) → V) :
    formalSubdivision center (n + 1) (formalSimplex v) =
      formalCone (center n v) n
        (formalSubdivision center n (formalBoundary n (formalSimplex v))) :=
  formalLift_simplex _ _
private theorem
    SingularMayerVietoris.formalBoundary_subdivision {V : Type*} (center : FormalCenter V) :
    ∀ (n : ℕ) (c : FormalChains V (n + 1)),
      formalBoundary n (formalSubdivision center (n + 1) c) =
        formalSubdivision center n (formalBoundary n c) := by
  intro n
  induction n with
  | zero =>
    intro c
    have h :
      (formalBoundary 0).comp (formalSubdivision center 1) =
        (formalSubdivision center 0).comp (formalBoundary 0) := by
      apply formalChains_ext
      intro v
      simp only [LinearMap.comp_apply, formalSubdivision_simplex_succ, formalBoundary_cone_zero]
    exact LinearMap.congr_fun h c
  | succ n ih =>
    intro c
    have h :
      (formalBoundary (n + 1)).comp (formalSubdivision center (n + 2)) =
        (formalSubdivision center (n + 1)).comp (formalBoundary (n + 1)) := by
      apply formalChains_ext
      intro v
      simp only [LinearMap.comp_apply, formalSubdivision_simplex_succ]
      rw [formalBoundary_cone, ih, formalBoundary_boundary, map_zero, map_zero, sub_zero]
    exact LinearMap.congr_fun h c
private theorem SingularMayerVietoris.formalMap_subdivision {V W : Type*} (center : FormalCenter V)
    (center' : FormalCenter W) (f : V → W) (hf : ∀ n v, f (center n v) = center' n (f ∘ v)) :
    ∀ (n : ℕ) (c : FormalChains V n),
      formalMap f n (formalSubdivision center n c) =
        formalSubdivision center' n (formalMap f n c) := by
  intro n
  induction n with
  | zero => intro c; rfl
  | succ n ih =>
    intro c
    have h :
      (formalMap f (n + 1)).comp (formalSubdivision center (n + 1)) =
        (formalSubdivision center' (n + 1)).comp (formalMap f (n + 1)) := by
      apply formalChains_ext
      intro v
      simp only [LinearMap.comp_apply, formalSubdivision_simplex_succ, formalMap_simplex]
      rw [formalMap_cone, ih, formalMap_boundary, formalMap_simplex, hf]
    exact LinearMap.congr_fun h c
private def SingularMayerVietoris.simplexCenter (p : ℕ) : FormalCenter (FirstHurewicz.Simplex p) :=
  fun _ v => simplexBarycenter v
private def SingularMayerVietoris.affineChainMap (p n : ℕ) :
    FormalChains (FirstHurewicz.Simplex p) (n + 1) →ₗ[ℤ]
      FirstHurewicz.Chains (FirstHurewicz.Simplex p) n :=
  formalLift fun v => FirstHurewicz.simplexChain (FirstHurewicz.Simplex p) n (affineSimplex v)
@[simp]
private theorem SingularMayerVietoris.affineChainMap_simplex (p n : ℕ)
    (v : Fin (n + 1) → FirstHurewicz.Simplex p) :
    affineChainMap p n (formalSimplex v) =
      FirstHurewicz.simplexChain (FirstHurewicz.Simplex p) n (affineSimplex v) :=
  formalLift_simplex _ _
private theorem SingularMayerVietoris.affineChainMap_boundary (p n : ℕ)
    (c : FormalChains (FirstHurewicz.Simplex p) (n + 2)) :
    ((FirstHurewicz.singularComplex (FirstHurewicz.Simplex p)).d (n + 1) n).hom
        (affineChainMap p (n + 1) c) =
      affineChainMap p n (formalBoundary (n + 1) c) := by
  have h :
    (((FirstHurewicz.singularComplex (FirstHurewicz.Simplex p)).d (n + 1) n).hom).comp
        (affineChainMap p (n + 1)) =
      (affineChainMap p n).comp (formalBoundary (n + 1)) := by
    apply formalChains_ext
    intro v
    change
      ((FirstHurewicz.singularComplex (FirstHurewicz.Simplex p)).d (n + 1) n).hom
          (affineChainMap p (n + 1) (formalSimplex v)) =
        _
    rw [affineChainMap_simplex, FirstHurewicz.boundary_simplex]
    change _ = affineChainMap p n (formalBoundary (n + 1) (formalSimplex v))
    rw [formalBoundary_simplex, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_zsmul, affineChainMap_simplex, affineSimplex_face]
    rfl
  exact LinearMap.congr_fun h c
private theorem SingularMayerVietoris.inducedChain_affineChainMap {m n p : ℕ}
    (v : Fin (n + 1) → FirstHurewicz.Simplex p)
    (c : FormalChains (FirstHurewicz.Simplex n) (m + 1)) :
    FirstHurewicz.inducedChain (affineSimplex v) m (affineChainMap n m c) =
      affineChainMap p m (formalMap (affineSimplex v) (m + 1) c) := by
  have h :
    (FirstHurewicz.inducedChain (affineSimplex v) m).comp (affineChainMap n m) =
      (affineChainMap p m).comp (formalMap (affineSimplex v) (m + 1)) := by
    apply formalChains_ext
    intro w
    simp only [LinearMap.comp_apply, affineChainMap_simplex, FirstHurewicz.inducedChain_simplex,
      formalMap_simplex, affineSimplex_comp]
    rfl
  exact LinearMap.congr_fun h c
private theorem SingularMayerVietoris.affineChainMap_stdVertices (n : ℕ) :
    affineChainMap n n (formalSimplex (stdVertices n)) =
      FirstHurewicz.simplexChain (FirstHurewicz.Simplex n) n
        (ContinuousMap.id (FirstHurewicz.Simplex n)) := by
  rw [affineChainMap_simplex, affineSimplex_stdVertices]
private theorem SingularMayerVietoris.affineSimplex_preserves_center {n p : ℕ}
    (v : Fin (n + 1) → FirstHurewicz.Simplex p) (m : ℕ)
    (w : Fin (m + 1) → FirstHurewicz.Simplex n) :
    affineSimplex v (simplexCenter n m w) = simplexCenter p m (affineSimplex v ∘ w) :=
  affineSimplex_simplexBarycenter v w
private def SingularMayerVietoris.formalSubdivisionHomotopy {V : Type*} (center : FormalCenter V) :
    (n : ℕ) → FormalChains V n →ₗ[ℤ] FormalChains V (n + 1)
  | 0 => 0
  | n + 1 =>
    formalLift fun v =>
      formalCone (v 0) (n + 1)
        (formalSimplex v - formalSubdivision center (n + 1) (formalSimplex v) -
          formalSubdivisionHomotopy center n (formalBoundary n (formalSimplex v)))
@[simp]
private theorem
    SingularMayerVietoris.formalSubdivisionHomotopy_zero {V : Type*} (center : FormalCenter V)
    (c : FormalChains V 0) : formalSubdivisionHomotopy center 0 c = 0 :=
  rfl
@[simp]
private theorem SingularMayerVietoris.formalSubdivisionHomotopy_simplex_succ {V : Type*}
    (center : FormalCenter V) (n : ℕ) (v : Fin (n + 1) → V) :
    formalSubdivisionHomotopy center (n + 1) (formalSimplex v) =
      formalCone (v 0) (n + 1)
        (formalSimplex v - formalSubdivision center (n + 1) (formalSimplex v) -
          formalSubdivisionHomotopy center n (formalBoundary n (formalSimplex v))) :=
  formalLift_simplex _ _
private theorem SingularMayerVietoris.formalSubdivisionHomotopy_boundary {V : Type*}
    (center : FormalCenter V) :
    ∀ (n : ℕ) (c : FormalChains V (n + 1)),
      formalBoundary (n + 1) (formalSubdivisionHomotopy center (n + 1) c) +
          formalSubdivisionHomotopy center n (formalBoundary n c) =
        c - formalSubdivision center (n + 1) c := by
  intro n
  induction n with
  | zero =>
    intro c
    have h :
      (formalBoundary 1).comp (formalSubdivisionHomotopy center 1) +
          (formalSubdivisionHomotopy center 0).comp (formalBoundary 0) =
        LinearMap.id - formalSubdivision center 1 := by
      apply formalChains_ext
      intro v
      change
        formalBoundary 1 (formalSubdivisionHomotopy center 1 (formalSimplex v)) +
            formalSubdivisionHomotopy center 0 (formalBoundary 0 (formalSimplex v)) =
          formalSimplex v - formalSubdivision center 1 (formalSimplex v)
      have hc :
        formalBoundary 0
            (formalSimplex v - formalSubdivision center 1 (formalSimplex v) -
              formalSubdivisionHomotopy center 0 (formalBoundary 0 (formalSimplex v))) =
          0 := by
        simp only [map_sub, formalBoundary_subdivision, formalSubdivision_zero,
          formalSubdivisionHomotopy_zero, sub_self, sub_zero]
      rw [formalSubdivisionHomotopy_simplex_succ, formalBoundary_cone, hc, map_zero, sub_zero,
        sub_add_cancel]
    exact LinearMap.congr_fun h c
  | succ n ih =>
    intro c
    have h :
      (formalBoundary (n + 2)).comp (formalSubdivisionHomotopy center (n + 2)) +
          (formalSubdivisionHomotopy center (n + 1)).comp (formalBoundary (n + 1)) =
        LinearMap.id - formalSubdivision center (n + 2) := by
      apply formalChains_ext
      intro v
      change
        formalBoundary (n + 2) (formalSubdivisionHomotopy center (n + 2) (formalSimplex v)) +
            formalSubdivisionHomotopy center (n + 1) (formalBoundary (n + 1) (formalSimplex v)) =
          formalSimplex v - formalSubdivision center (n + 2) (formalSimplex v)
      have hp :
        formalBoundary (n + 1)
            (formalSubdivisionHomotopy center (n + 1)
              (formalBoundary (n + 1) (formalSimplex v))) =
          formalBoundary (n + 1) (formalSimplex v) -
            formalSubdivision center (n + 1) (formalBoundary (n + 1) (formalSimplex v)) := by
        simpa only [formalBoundary_boundary, map_zero, add_zero] using
          ih (formalBoundary (n + 1) (formalSimplex v))
      have hc :
        formalBoundary (n + 1)
            (formalSimplex v - formalSubdivision center (n + 2) (formalSimplex v) -
              formalSubdivisionHomotopy center (n + 1)
                (formalBoundary (n + 1) (formalSimplex v))) =
          0 := by rw [map_sub, map_sub, formalBoundary_subdivision, hp, sub_self]
      rw [formalSubdivisionHomotopy_simplex_succ, formalBoundary_cone, hc, map_zero, sub_zero,
        sub_add_cancel]
    exact LinearMap.congr_fun h c
private theorem SingularMayerVietoris.formalMap_subdivisionHomotopy {V W : Type*}
    (center : FormalCenter V) (center' : FormalCenter W) (f : V → W)
    (hf : ∀ n v, f (center n v) = center' n (f ∘ v)) :
    ∀ (n : ℕ) (c : FormalChains V n),
      formalMap f (n + 1) (formalSubdivisionHomotopy center n c) =
        formalSubdivisionHomotopy center' n (formalMap f n c) := by
  intro n
  induction n with
  | zero => intro c; simp
  | succ n ih =>
    intro c
    have h :
      (formalMap f (n + 2)).comp (formalSubdivisionHomotopy center (n + 1)) =
        (formalSubdivisionHomotopy center' (n + 1)).comp (formalMap f (n + 1)) := by
      apply formalChains_ext
      intro v
      simp only [LinearMap.comp_apply, formalSubdivisionHomotopy_simplex_succ, formalMap_simplex]
      rw [formalMap_cone]
      congr 1
      rw [map_sub, map_sub, formalMap_simplex, formalMap_subdivision center center' f hf, ih,
        formalMap_boundary, formalMap_simplex]
    exact LinearMap.congr_fun h c
private theorem SingularMayerVietoris.formalBoundary_subdivision_iterate {V : Type*}
    (center : FormalCenter V) (k n : ℕ) (c : FormalChains V (n + 1)) :
    formalBoundary n ((formalSubdivision center (n + 1))^[k] c) =
      (formalSubdivision center n)^[k] (formalBoundary n c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', formalBoundary_subdivision,
      ih]
private theorem SingularMayerVietoris.formalMap_subdivision_iterate {V W : Type*}
    (center : FormalCenter V) (center' : FormalCenter W) (f : V → W)
    (hf : ∀ n v, f (center n v) = center' n (f ∘ v)) (k n : ℕ) (c : FormalChains V n) :
    formalMap f n ((formalSubdivision center n)^[k] c) =
      (formalSubdivision center' n)^[k] (formalMap f n c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      formalMap_subdivision center center' f hf, ih]
private def
    SingularMayerVietoris.formalSubdivisionIteratedHomotopy {V : Type*} (center : FormalCenter V)
    (k n : ℕ) : FormalChains V n →ₗ[ℤ] FormalChains V (n + 1) :=
  ∑ j ∈ Finset.range k,
    (formalSubdivisionHomotopy center n).comp ((formalSubdivision center n) ^ j)
private theorem SingularMayerVietoris.formalSubdivisionIteratedHomotopy_apply {V : Type*}
    (center : FormalCenter V) (k n : ℕ) (c : FormalChains V n) :
    formalSubdivisionIteratedHomotopy center k n c =
      ∑ j ∈ Finset.range k,
        formalSubdivisionHomotopy center n ((formalSubdivision center n)^[j] c) := by
  simp only [formalSubdivisionIteratedHomotopy, LinearMap.sum_apply, LinearMap.comp_apply,
    Module.End.pow_apply]
@[simp]
private theorem SingularMayerVietoris.formalSubdivisionIteratedHomotopy_zero {V : Type*}
    (center : FormalCenter V) (n : ℕ) (c : FormalChains V n) :
    formalSubdivisionIteratedHomotopy center 0 n c = 0 := by
  simp [formalSubdivisionIteratedHomotopy]
private theorem SingularMayerVietoris.formalSubdivisionIteratedHomotopy_succ {V : Type*}
    (center : FormalCenter V) (k n : ℕ) (c : FormalChains V n) :
    formalSubdivisionIteratedHomotopy center (k + 1) n c =
      formalSubdivisionIteratedHomotopy center k n c +
        formalSubdivisionHomotopy center n ((formalSubdivision center n)^[k] c) := by
  simp only [formalSubdivisionIteratedHomotopy_apply, Finset.sum_range_succ]
@[simp]
private theorem SingularMayerVietoris.formalSubdivisionIteratedHomotopy_degree_zero {V : Type*}
    (center : FormalCenter V) (k : ℕ) (c : FormalChains V 0) :
    formalSubdivisionIteratedHomotopy center k 0 c = 0 := by
  simp [formalSubdivisionIteratedHomotopy_apply]
private theorem SingularMayerVietoris.formalSubdivisionIteratedHomotopy_boundary {V : Type*}
    (center : FormalCenter V) (k n : ℕ) (c : FormalChains V (n + 1)) :
    formalBoundary (n + 1) (formalSubdivisionIteratedHomotopy center k (n + 1) c) +
        formalSubdivisionIteratedHomotopy center k n (formalBoundary n c) =
      c - (formalSubdivision center (n + 1))^[k] c := by
  induction k with
  | zero => simp
  | succ k
    ih =>
    rw [formalSubdivisionIteratedHomotopy_succ, formalSubdivisionIteratedHomotopy_succ, map_add]
    have hh :=
      formalSubdivisionHomotopy_boundary center n ((formalSubdivision center (n + 1))^[k] c)
    rw [formalBoundary_subdivision_iterate] at hh
    calc
      _ =
          (formalBoundary (n + 1) (formalSubdivisionIteratedHomotopy center k (n + 1) c) +
              formalSubdivisionIteratedHomotopy center k n (formalBoundary n c)) +
            (formalBoundary (n + 1)
                (formalSubdivisionHomotopy center (n + 1)
                  ((formalSubdivision center (n + 1))^[k] c)) +
              formalSubdivisionHomotopy center n
                ((formalSubdivision center n)^[k] (formalBoundary n c))) := by abel
      _ =
          (c - (formalSubdivision center (n + 1))^[k] c) +
            ((formalSubdivision center (n + 1))^[k] c -
              formalSubdivision center (n + 1) ((formalSubdivision center (n + 1))^[k] c)) := by
        rw [ih, hh]
      _ = c - (formalSubdivision center (n + 1))^[k + 1] c := by
        rw [Function.iterate_succ_apply']
        abel
private theorem SingularMayerVietoris.formalMap_subdivisionIteratedHomotopy {V W : Type*}
    (center : FormalCenter V) (center' : FormalCenter W) (f : V → W)
    (hf : ∀ n v, f (center n v) = center' n (f ∘ v)) (k n : ℕ) (c : FormalChains V n) :
    formalMap f (n + 1) (formalSubdivisionIteratedHomotopy center k n c) =
      formalSubdivisionIteratedHomotopy center' k n (formalMap f n c) := by
  simp only [formalSubdivisionIteratedHomotopy_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [formalMap_subdivisionHomotopy center center' f hf,
    formalMap_subdivision_iterate center center' f hf]
private def SingularMayerVietoris.subdivision (X : Type) [TopologicalSpace X] (k n : ℕ) :
    FirstHurewicz.Chains X n →ₗ[ℤ] FirstHurewicz.Chains X n :=
  FirstHurewicz.chainLift X n fun σ =>
    FirstHurewicz.inducedChain σ n
      (affineChainMap n n
        ((formalSubdivision (simplexCenter n) (n + 1))^[k] (formalSimplex (stdVertices n))))
@[simp]
private theorem SingularMayerVietoris.subdivision_simplex (X : Type) [TopologicalSpace X] (k n : ℕ)
    (σ : FirstHurewicz.SingularSimplex X n) :
    subdivision X k n (FirstHurewicz.simplexChain X n σ) =
      FirstHurewicz.inducedChain σ n
        (affineChainMap n n
          ((formalSubdivision (simplexCenter n) (n + 1))^[k] (formalSimplex (stdVertices n)))) :=
  FirstHurewicz.chainLift_simplex X n _ σ
private theorem SingularMayerVietoris.inducedChain_subdivision {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (k n : ℕ) (c : FirstHurewicz.Chains X n) :
    FirstHurewicz.inducedChain f n (subdivision X k n c) =
      subdivision Y k n (FirstHurewicz.inducedChain f n c) := by
  have h :
    (FirstHurewicz.inducedChain f n).comp (subdivision X k n) =
      (subdivision Y k n).comp (FirstHurewicz.inducedChain f n) := by
    apply FirstHurewicz.chainMap_ext X n
    intro σ
    simp only [LinearMap.comp_apply, subdivision_simplex, FirstHurewicz.inducedChain_simplex]
    rw [FirstHurewicz.inducedChain_comp]
    rfl
  exact LinearMap.congr_fun h c
private theorem SingularMayerVietoris.affineSimplex_comp_stdVertices {n p : ℕ}
    (v : Fin (n + 1) → FirstHurewicz.Simplex p) : affineSimplex v ∘ stdVertices n = v := by
  funext i
  exact affineSimplex_vertex v i
private theorem SingularMayerVietoris.subdivision_affineChainMap (p k n : ℕ)
    (c : FormalChains (FirstHurewicz.Simplex p) (n + 1)) :
    subdivision (FirstHurewicz.Simplex p) k n (affineChainMap p n c) =
      affineChainMap p n ((formalSubdivision (simplexCenter p) (n + 1))^[k] c) := by
  have h :
    (subdivision (FirstHurewicz.Simplex p) k n).comp (affineChainMap p n) =
      (affineChainMap p n).comp ((formalSubdivision (simplexCenter p) (n + 1)) ^ k) := by
    apply formalChains_ext
    intro v
    simp only [LinearMap.comp_apply, affineChainMap_simplex, subdivision_simplex,
      Module.End.pow_apply]
    rw [inducedChain_affineChainMap,
      formalMap_subdivision_iterate (simplexCenter n) (simplexCenter p) (affineSimplex v)
        (affineSimplex_preserves_center v),
      formalMap_simplex, affineSimplex_comp_stdVertices]
  simpa only [LinearMap.comp_apply, Module.End.pow_apply] using LinearMap.congr_fun h c
private theorem SingularMayerVietoris.subdivision_boundary {X : Type} [TopologicalSpace X] (k n : ℕ)
    (c : FirstHurewicz.Chains X (n + 1)) :
    ((FirstHurewicz.singularComplex X).d (n + 1) n).hom (subdivision X k (n + 1) c) =
      subdivision X k n (((FirstHurewicz.singularComplex X).d (n + 1) n).hom c) := by
  have h :
    (((FirstHurewicz.singularComplex X).d (n + 1) n).hom).comp (subdivision X k (n + 1)) =
      (subdivision X k n).comp ((FirstHurewicz.singularComplex X).d (n + 1) n).hom := by
    apply FirstHurewicz.chainMap_ext X (n + 1)
    intro σ
    change
      ((FirstHurewicz.singularComplex X).d (n + 1) n).hom
          (subdivision X k (n + 1) (FirstHurewicz.simplexChain X (n + 1) σ)) =
        _
    rw [subdivision_simplex, ← FirstHurewicz.inducedChain_boundary, affineChainMap_boundary,
      formalBoundary_subdivision_iterate, ← subdivision_affineChainMap, inducedChain_subdivision,
      ← affineChainMap_boundary, FirstHurewicz.inducedChain_boundary, affineChainMap_stdVertices,
      FirstHurewicz.inducedChain_simplex, ContinuousMap.comp_id]
    rfl
  exact LinearMap.congr_fun h c
private def SingularMayerVietoris.subdivisionHomotopy (X : Type) [TopologicalSpace X] (k n : ℕ) :
    FirstHurewicz.Chains X n →ₗ[ℤ] FirstHurewicz.Chains X (n + 1) :=
  FirstHurewicz.chainLift X n fun σ =>
    FirstHurewicz.inducedChain σ (n + 1)
      (affineChainMap n (n + 1)
        (formalSubdivisionIteratedHomotopy (simplexCenter n) k (n + 1)
          (formalSimplex (stdVertices n))))
@[simp]
private theorem SingularMayerVietoris.subdivisionHomotopy_simplex (X : Type) [TopologicalSpace X]
    (k n : ℕ) (σ : FirstHurewicz.SingularSimplex X n) :
    subdivisionHomotopy X k n (FirstHurewicz.simplexChain X n σ) =
      FirstHurewicz.inducedChain σ (n + 1)
        (affineChainMap n (n + 1)
          (formalSubdivisionIteratedHomotopy (simplexCenter n) k (n + 1)
            (formalSimplex (stdVertices n)))) :=
  FirstHurewicz.chainLift_simplex X n _ σ
private theorem
    SingularMayerVietoris.inducedChain_subdivisionHomotopy {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (k n : ℕ) (c : FirstHurewicz.Chains X n) :
    FirstHurewicz.inducedChain f (n + 1) (subdivisionHomotopy X k n c) =
      subdivisionHomotopy Y k n (FirstHurewicz.inducedChain f n c) := by
  have h :
    (FirstHurewicz.inducedChain f (n + 1)).comp (subdivisionHomotopy X k n) =
      (subdivisionHomotopy Y k n).comp (FirstHurewicz.inducedChain f n) := by
    apply FirstHurewicz.chainMap_ext X n
    intro σ
    simp only [LinearMap.comp_apply, subdivisionHomotopy_simplex,
      FirstHurewicz.inducedChain_simplex]
    rw [FirstHurewicz.inducedChain_comp]
    rfl
  exact LinearMap.congr_fun h c
private theorem SingularMayerVietoris.subdivisionHomotopy_affineChainMap (p k n : ℕ)
    (c : FormalChains (FirstHurewicz.Simplex p) (n + 1)) :
    subdivisionHomotopy (FirstHurewicz.Simplex p) k n (affineChainMap p n c) =
      affineChainMap p (n + 1)
        (formalSubdivisionIteratedHomotopy (simplexCenter p) k (n + 1) c) := by
  have h :
    (subdivisionHomotopy (FirstHurewicz.Simplex p) k n).comp (affineChainMap p n) =
      (affineChainMap p (n + 1)).comp
        (formalSubdivisionIteratedHomotopy (simplexCenter p) k (n + 1)) := by
    apply formalChains_ext
    intro v
    simp only [LinearMap.comp_apply, affineChainMap_simplex, subdivisionHomotopy_simplex]
    rw [inducedChain_affineChainMap,
      formalMap_subdivisionIteratedHomotopy (simplexCenter n) (simplexCenter p) (affineSimplex v)
        (affineSimplex_preserves_center v),
      formalMap_simplex, affineSimplex_comp_stdVertices]
  exact LinearMap.congr_fun h c
private theorem SingularMayerVietoris.subdivisionHomotopy_boundary_zero_affineChainMap (p k : ℕ)
    (c : FormalChains (FirstHurewicz.Simplex p) 1) :
    ((FirstHurewicz.singularComplex (FirstHurewicz.Simplex p)).d 1 0).hom
        (subdivisionHomotopy (FirstHurewicz.Simplex p) k 0 (affineChainMap p 0 c)) =
      affineChainMap p 0 c - subdivision (FirstHurewicz.Simplex p) k 0 (affineChainMap p 0 c) := by
  rw [subdivisionHomotopy_affineChainMap, affineChainMap_boundary, subdivision_affineChainMap, ←
    map_sub]
  apply congrArg (affineChainMap p 0)
  simpa only [formalSubdivisionIteratedHomotopy_degree_zero, add_zero] using
    formalSubdivisionIteratedHomotopy_boundary (simplexCenter p) k 0 c
private theorem SingularMayerVietoris.subdivisionHomotopy_boundary_affineChainMap (p k n : ℕ)
    (c : FormalChains (FirstHurewicz.Simplex p) (n + 2)) :
    ((FirstHurewicz.singularComplex (FirstHurewicz.Simplex p)).d (n + 2) (n + 1)).hom
          (subdivisionHomotopy (FirstHurewicz.Simplex p) k (n + 1) (affineChainMap p (n + 1) c)) +
        subdivisionHomotopy (FirstHurewicz.Simplex p) k n
          (((FirstHurewicz.singularComplex (FirstHurewicz.Simplex p)).d (n + 1) n).hom
            (affineChainMap p (n + 1) c)) =
      affineChainMap p (n + 1) c -
        subdivision (FirstHurewicz.Simplex p) k (n + 1) (affineChainMap p (n + 1) c) := by
  rw [subdivisionHomotopy_affineChainMap, affineChainMap_boundary, affineChainMap_boundary,
    subdivisionHomotopy_affineChainMap, subdivision_affineChainMap, ← map_add, ← map_sub]
  exact
    congrArg (affineChainMap p (n + 1))
      (formalSubdivisionIteratedHomotopy_boundary (simplexCenter p) k (n + 1) c)
private theorem
    SingularMayerVietoris.subdivisionHomotopy_boundary_zero {X : Type} [TopologicalSpace X]
    (k : ℕ) (c : FirstHurewicz.Chains X 0) :
    ((FirstHurewicz.singularComplex X).d 1 0).hom (subdivisionHomotopy X k 0 c) =
      c - subdivision X k 0 c := by
  have h :
    (((FirstHurewicz.singularComplex X).d 1 0).hom).comp (subdivisionHomotopy X k 0) =
      LinearMap.id - subdivision X k 0 := by
    apply FirstHurewicz.chainMap_ext X 0
    intro σ
    have hstd :=
      subdivisionHomotopy_boundary_zero_affineChainMap 0 k (formalSimplex (stdVertices 0))
    have hσ := congrArg (FirstHurewicz.inducedChain σ 0) hstd
    simpa only [map_sub, FirstHurewicz.inducedChain_boundary, inducedChain_subdivisionHomotopy,
      inducedChain_subdivision, affineChainMap_stdVertices, FirstHurewicz.inducedChain_simplex,
      ContinuousMap.comp_id, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] using
      hσ
  exact LinearMap.congr_fun h c
private theorem SingularMayerVietoris.subdivisionHomotopy_boundary {X : Type} [TopologicalSpace X]
    (k n : ℕ) (c : FirstHurewicz.Chains X (n + 1)) :
    ((FirstHurewicz.singularComplex X).d (n + 2) (n + 1)).hom
          (subdivisionHomotopy X k (n + 1) c) +
        subdivisionHomotopy X k n (((FirstHurewicz.singularComplex X).d (n + 1) n).hom c) =
      c - subdivision X k (n + 1) c := by
  have h :
    (((FirstHurewicz.singularComplex X).d (n + 2) (n + 1)).hom).comp
          (subdivisionHomotopy X k (n + 1)) +
        (subdivisionHomotopy X k n).comp (((FirstHurewicz.singularComplex X).d (n + 1) n).hom) =
      LinearMap.id - subdivision X k (n + 1) := by
    apply FirstHurewicz.chainMap_ext X (n + 1)
    intro σ
    have hstd :=
      subdivisionHomotopy_boundary_affineChainMap (n + 1) k n
        (formalSimplex (stdVertices (n + 1)))
    have hσ := congrArg (FirstHurewicz.inducedChain σ (n + 1)) hstd
    simpa only [map_add, map_sub, FirstHurewicz.inducedChain_boundary,
      inducedChain_subdivisionHomotopy, inducedChain_subdivision, affineChainMap_stdVertices,
      FirstHurewicz.inducedChain_simplex, ContinuousMap.comp_id, LinearMap.comp_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply] using hσ
  exact LinearMap.congr_fun h c
private theorem SingularMayerVietoris.subdivisionHomotopy_boundary_of_cycle {X : Type}
    [TopologicalSpace X] (k n : ℕ) (c : FirstHurewicz.Chains X n)
    (hc : ((FirstHurewicz.singularComplex X).d n (n - 1)).hom c = 0) :
    ((FirstHurewicz.singularComplex X).d (n + 1) n).hom (subdivisionHomotopy X k n c) =
      c - subdivision X k n c := by
  cases n with
  | zero => exact subdivisionHomotopy_boundary_zero k c
  | succ
    n =>
    have hc' : ((FirstHurewicz.singularComplex X).d (n + 1) n).hom c = 0 := by
      simpa only [Nat.succ_sub_one] using hc
    simpa only [hc', map_zero, add_zero] using subdivisionHomotopy_boundary k n c
def SingularMayerVietoris.formalChainsSupported {V : Type*} (S : Set V) (n : ℕ) :
    Submodule ℤ (FormalChains V n) :=
  Finsupp.supported ℤ ℤ {v | ∀ i, v i ∈ S}
private theorem SingularMayerVietoris.mem_formalChainsSupported_iff {V : Type*} {n : ℕ} {S : Set V}
    {c : FormalChains V n} : c ∈ formalChainsSupported S n ↔ ∀ v ∈ c.support, ∀ i, v i ∈ S :=
  Iff.rfl
private theorem SingularMayerVietoris.formalChainsSupported_mono {V : Type*} {n : ℕ} {S T : Set V}
    (h : S ⊆ T) : formalChainsSupported S n ≤ formalChainsSupported T n := by
  intro c hc v hv i
  exact h (hc hv i)
@[simp]
private theorem SingularMayerVietoris.formalChainsSupported_univ {V : Type*} (n : ℕ) :
    formalChainsSupported (Set.univ : Set V) n = ⊤ := by
  apply top_unique
  intro c _ v hv i
  exact Set.mem_univ _
@[simp]
private theorem
    SingularMayerVietoris.formalSimplex_mem_supported_iff {V : Type*} {n : ℕ} {S : Set V}
    (v : Fin n → V) : formalSimplex v ∈ formalChainsSupported S n ↔ ∀ i, v i ∈ S := by
  classical simp [formalSimplex, formalChainsSupported, Finsupp.mem_supported]
private theorem SingularMayerVietoris.formalSimplex_mem_supported {V : Type*} {n : ℕ} {S : Set V}
    {v : Fin n → V} (hv : ∀ i, v i ∈ S) : formalSimplex v ∈ formalChainsSupported S n :=
  (formalSimplex_mem_supported_iff v).mpr hv
private theorem SingularMayerVietoris.formalChainsSupported_le {V : Type*} {n : ℕ} {S : Set V}
    {P : Submodule ℤ (FormalChains V n)} (h : ∀ v, (∀ i, v i ∈ S) → formalSimplex v ∈ P) :
    formalChainsSupported S n ≤ P := by
  rw [formalChainsSupported, Finsupp.supported_eq_span_single]
  apply Submodule.span_le.mpr
  rintro _ ⟨v, hv, rfl⟩
  exact h v hv
private theorem SingularMayerVietoris.formalLinearMap_mem_of_supported {V M : Type*} {n : ℕ}
    [AddCommGroup M] [Module ℤ M] {S : Set V} (f : FormalChains V n →ₗ[ℤ] M) (P : Submodule ℤ M)
    {c : FormalChains V n} (hc : c ∈ formalChainsSupported S n)
    (h : ∀ v, (∀ i, v i ∈ S) → f (formalSimplex v) ∈ P) : f c ∈ P := by
  exact (formalChainsSupported_le (P := P.comap f) h) hc
private theorem SingularMayerVietoris.formalBoundary_mem_supported {V : Type*} {S : Set V} (n : ℕ)
    {c : FormalChains V (n + 1)} (hc : c ∈ formalChainsSupported S (n + 1)) :
    formalBoundary n c ∈ formalChainsSupported S n := by
  apply formalLinearMap_mem_of_supported (formalBoundary n) (formalChainsSupported S n) hc
  intro v hv
  rw [formalBoundary_simplex]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  exact formalSimplex_mem_supported fun j => hv (i.succAbove j)
private theorem
    SingularMayerVietoris.formalCone_mem_supported {V : Type*} {n : ℕ} {S : Set V} {a : V}
    (ha : a ∈ S) {c : FormalChains V n} (hc : c ∈ formalChainsSupported S n) :
    formalCone a n c ∈ formalChainsSupported S (n + 1) := by
  apply formalLinearMap_mem_of_supported (formalCone a n) (formalChainsSupported S (n + 1)) hc
  intro v hv
  rw [formalCone_simplex]
  apply formalSimplex_mem_supported
  intro i
  exact Fin.cases ha hv i
private theorem SingularMayerVietoris.formalMap_mem_supported {V W : Type*} {n : ℕ} {S : Set V}
    {T : Set W} (f : V → W) (hf : Set.MapsTo f S T) {c : FormalChains V n}
    (hc : c ∈ formalChainsSupported S n) : formalMap f n c ∈ formalChainsSupported T n := by
  apply formalLinearMap_mem_of_supported (formalMap f n) (formalChainsSupported T n) hc
  intro v hv
  rw [formalMap_simplex]
  exact formalSimplex_mem_supported fun i => hf (hv i)
private theorem SingularMayerVietoris.formalSubdivision_mem_supported {V : Type*}
    (center : FormalCenter V) {S : Set V} (hcenter : ∀ k v, (∀ i, v i ∈ S) → center k v ∈ S) :
    ∀ (n : ℕ) {c : FormalChains V n},
      c ∈ formalChainsSupported S n → formalSubdivision center n c ∈ formalChainsSupported S n := by
  intro n
  induction n with
  | zero =>
    intro c hc
    exact hc
  | succ n ih =>
    intro c hc
    apply
      formalLinearMap_mem_of_supported (formalSubdivision center (n + 1))
        (formalChainsSupported S (n + 1)) hc
    intro v hv
    rw [formalSubdivision_simplex_succ]
    exact
      formalCone_mem_supported (hcenter n v hv)
        (ih (formalBoundary_mem_supported n (formalSimplex_mem_supported hv)))
private theorem SingularMayerVietoris.formalCone_support_exists {V : Type*} {n : ℕ} (a : V)
    {c : FormalChains V n} {w : Fin (n + 1) → V} (hw : w ∈ (formalCone a n c).support) :
    ∃ v ∈ c.support, w = Fin.cons a v := by
  classical
  change w ∈ (Finsupp.mapDomain (Fin.cons a) c).support at hw
  obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  exact ⟨v, hv, heq.symm⟩
private theorem SingularMayerVietoris.formalLift_support_exists {V W : Type*} {n : ℕ} {m : ℕ}
    (f : (Fin n → V) → FormalChains W m) {c : FormalChains V n} {w : Fin m → W}
    (hw : w ∈ (formalLift f c).support) : ∃ v ∈ c.support, w ∈ (f v).support := by
  classical
  change w ∈ (c.sum fun v z => z • f v).support at hw
  obtain ⟨v, hv, hterm⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
  exact ⟨v, hv, Finsupp.support_smul hterm⟩
private theorem SingularMayerVietoris.formalLinearMap_support_exists {V W : Type*} {n : ℕ} {m : ℕ}
    (f : FormalChains V n →ₗ[ℤ] FormalChains W m) {c : FormalChains V n} {w : Fin m → W}
    (hw : w ∈ (f c).support) : ∃ v ∈ c.support, w ∈ (f (formalSimplex v)).support := by
  have hf : f = formalLift (fun v => f (formalSimplex v)) := by
    apply formalChains_ext
    intro v
    simp only [formalLift_simplex]
  rw [hf] at hw
  exact formalLift_support_exists _ hw
private theorem SingularMayerVietoris.formalBoundary_support_exists {V : Type*} (n : ℕ)
    (v : Fin (n + 1) → V) {w : Fin n → V}
    (hw : w ∈ (formalBoundary n (formalSimplex v)).support) :
    ∃ i : Fin (n + 1), w = v ∘ i.succAbove := by
  classical
  rw [formalBoundary_simplex] at hw
  obtain ⟨i, hi, hterm⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
  refine ⟨i, ?_⟩
  have hs : w ∈ (formalSimplex (v ∘ i.succAbove)).support := Finsupp.support_smul hterm
  simpa [formalSimplex] using hs
private theorem SingularMayerVietoris.formalLinearMap_mem_of_support {V M : Type*} [AddCommGroup M]
    [Module ℤ M] {n : ℕ} (f : FormalChains V n →ₗ[ℤ] M) (P : Submodule ℤ M) (c : FormalChains V n)
    (hf : ∀ v ∈ c.support, f (formalSimplex v) ∈ P) : f c ∈ P := by
  have h : Finsupp.supported ℤ ℤ (c.support : Set (Fin n → V)) ≤ P.comap f := by
    rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    exact hf v hv
  exact h (fun _ hv => hv)
private theorem SingularMayerVietoris.singularLinearMap_mem_of_support {M : Type*} [AddCommGroup M]
    [Module ℤ M] {X : Type} [TopologicalSpace X] (n : ℕ) (f : FirstHurewicz.Chains X n →ₗ[ℤ] M)
    (P : Submodule ℤ M) (c : FirstHurewicz.Chains X n)
    (hf :
      ∀ σ ∈ (FirstHurewicz.chainsEquivFinsupp X n c).support,
        f (FirstHurewicz.simplexChain X n σ) ∈ P) :
    f c ∈ P := by
  let S : Set (FirstHurewicz.SingularSimplex X n) :=
    (FirstHurewicz.chainsEquivFinsupp X n c).support
  have hc : c ∈ Submodule.span ℤ (FirstHurewicz.simplexChain X n '' S) :=
    (FirstHurewicz.mem_simplex_span_iff X n S c).mpr (Set.Subset.refl _)
  have h : Submodule.span ℤ (FirstHurewicz.simplexChain X n '' S) ≤ P.comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, hσ, rfl⟩
    exact hf σ hσ
  exact h hc
private theorem SingularMayerVietoris.singularLinearMap_mem_of_small {M : Type*} [AddCommGroup M]
    [Module ℤ M] {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ)
    (f : FirstHurewicz.Chains X n →ₗ[ℤ] M) (P : Submodule ℤ M) (c : FirstHurewicz.Chains X n)
    (hc : c ∈ smallChainSubmodule U V n)
    (hf :
      ∀ σ : FirstHurewicz.SingularSimplex X n,
        (Set.range σ ⊆ U ∨ Set.range σ ⊆ V) → f (FirstHurewicz.simplexChain X n σ) ∈ P) :
    f c ∈ P := by
  have h : smallChainSubmodule U V n ≤ P.comap f := by
    rw [smallChainSubmodule_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, hσ, rfl⟩
    exact hf σ hσ
  exact h hc
private theorem SingularMayerVietoris.realizedChain_mem_supported {X : Type} [TopologicalSpace X]
    (U : Set X) (p n : ℕ) (σ : C(FirstHurewicz.Simplex p, X)) (hσ : Set.range σ ⊆ U)
    (c : FormalChains (FirstHurewicz.Simplex p) (n + 1)) :
    FirstHurewicz.inducedChain σ n (affineChainMap p n c) ∈ supportedChainSubmodule U n := by
  apply
    formalLinearMap_mem_of_support ((FirstHurewicz.inducedChain σ n).comp (affineChainMap p n))
      (supportedChainSubmodule U n) c
  intro v hv
  simp only [LinearMap.comp_apply, affineChainMap_simplex, FirstHurewicz.inducedChain_simplex]
  apply simplexChain_mem_supported
  rintro x ⟨t, rfl⟩
  exact hσ ⟨affineSimplex v t, rfl⟩
private theorem SingularMayerVietoris.realizedChain_mem_small {X : Type} [TopologicalSpace X]
    (U V : Set X) (p n : ℕ) (σ : C(FirstHurewicz.Simplex p, X))
    (hσ : Set.range σ ⊆ U ∨ Set.range σ ⊆ V)
    (c : FormalChains (FirstHurewicz.Simplex p) (n + 1)) :
    FirstHurewicz.inducedChain σ n (affineChainMap p n c) ∈ smallChainSubmodule U V n := by
  rcases hσ with hσ | hσ
  · exact
      (le_sup_left : supportedChainSubmodule U n ≤ smallChainSubmodule U V n)
        (realizedChain_mem_supported U p n σ hσ c)
  · exact
      (le_sup_right : supportedChainSubmodule V n ≤ smallChainSubmodule U V n)
        (realizedChain_mem_supported V p n σ hσ c)
private theorem
    SingularMayerVietoris.realizedChain_mem_small_of_support {X : Type} [TopologicalSpace X]
    (U V : Set X) (p n : ℕ) (σ : C(FirstHurewicz.Simplex p, X))
    (c : FormalChains (FirstHurewicz.Simplex p) (n + 1))
    (hc :
      ∀ v ∈ c.support,
        Set.range (σ.comp (affineSimplex v)) ⊆ U ∨ Set.range (σ.comp (affineSimplex v)) ⊆ V) :
    FirstHurewicz.inducedChain σ n (affineChainMap p n c) ∈ smallChainSubmodule U V n := by
  apply
    formalLinearMap_mem_of_support ((FirstHurewicz.inducedChain σ n).comp (affineChainMap p n))
      (smallChainSubmodule U V n) c
  intro v hv
  simp only [LinearMap.comp_apply, affineChainMap_simplex, FirstHurewicz.inducedChain_simplex]
  exact simplexChain_mem_small U V n (σ.comp (affineSimplex v)) (hc v hv)
private def SingularMayerVietoris.vertexBarycenter {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (v : Fin (n + 1) → E) : E :=
  (1 / ((n : ℝ) + 1)) • ∑ i, v i
private theorem SingularMayerVietoris.vertexBarycenter_mem_of_convex {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (v : Fin (n + 1) → E) {s : Set E}
    (hs : Convex ℝ s) (hv : ∀ i, v i ∈ s) : vertexBarycenter v ∈ s := by
  simpa [vertexBarycenter, Finset.centerMass, Nat.cast_add, Nat.cast_one, one_div] using
    hs.centerMass_mem (t := Finset.univ) (w := fun _ : Fin (n + 1) => (1 : ℝ)) (z := v)
      (by intro i hi; exact zero_le_one)
      (by simpa using (Nat.cast_pos.mpr (Nat.succ_pos n) : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)))
      (by intro i hi; exact hv i)
private theorem SingularMayerVietoris.vertexBarycenter_sub {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (v : Fin (n + 1) → E) (x : E) :
    vertexBarycenter v - x = (1 / ((n : ℝ) + 1)) • ∑ i, (v i - x) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [vertexBarycenter, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  simp [hn]
private theorem SingularMayerVietoris.sum_norm_vertex_sub_le {E : Type*} [SeminormedAddCommGroup E]
    {n : ℕ} (v : Fin (n + 1) → E) {D : ℝ} (hpair : ∀ i j, Dist.dist (v i) (v j) ≤ D)
    (j : Fin (n + 1)) : (∑ i, ‖v i - v j‖) ≤ (n : ℝ) * D := by
  calc
    (∑ i, ‖v i - v j‖) = ∑ i ∈ Finset.univ.erase j, ‖v i - v j‖ := by
      simpa only [sub_self, norm_zero, add_zero] using
        (Finset.sum_erase_add Finset.univ (fun i => ‖v i - v j‖) (Finset.mem_univ j)).symm
    _ ≤ ∑ _i ∈ Finset.univ.erase j, D := by
      apply Finset.sum_le_sum
      intro i _hi
      simpa only [dist_eq_norm] using hpair i j
    _ = (n : ℝ) * D := by simp
private theorem SingularMayerVietoris.dist_vertexBarycenter_vertex_le {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (v : Fin (n + 1) → E) {D : ℝ}
    (hpair : ∀ i j, Dist.dist (v i) (v j) ≤ D) (j : Fin (n + 1)) :
    Dist.dist (vertexBarycenter v) (v j) ≤ (n : ℝ) / ((n : ℝ) + 1) * D := by
  have hc : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  rw [dist_eq_norm, vertexBarycenter_sub, norm_smul, Real.norm_of_nonneg hc]
  calc
    _ ≤ (1 / ((n : ℝ) + 1)) * ∑ i, ‖v i - v j‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc
    _ ≤ (1 / ((n : ℝ) + 1)) * ((n : ℝ) * D) :=
      (mul_le_mul_of_nonneg_left (sum_norm_vertex_sub_le v hpair j) hc)
    _ = (n : ℝ) / ((n : ℝ) + 1) * D := by ring
private theorem SingularMayerVietoris.dist_vertexBarycenter_convexHull_le {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (v : Fin (n + 1) → E) {D : ℝ}
    (hpair : ∀ i j, Dist.dist (v i) (v j) ≤ D) {x : E} (hx : x ∈ convexHull ℝ (Set.range v)) :
    Dist.dist (vertexBarycenter v) x ≤ (n : ℝ) / ((n : ℝ) + 1) * D := by
  have hball :
    Set.range v ⊆ Metric.closedBall (vertexBarycenter v) ((n : ℝ) / ((n : ℝ) + 1) * D) := by
    rintro _ ⟨j, rfl⟩
    rw [Metric.mem_closedBall, dist_comm]
    exact dist_vertexBarycenter_vertex_le v hpair j
  have h := convexHull_min hball (convex_closedBall _ _) hx
  simpa only [Metric.mem_closedBall, dist_comm] using h
private theorem
    SingularMayerVietoris.dist_convexHull_range_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (v : Fin (n + 1) → E) {D : ℝ}
    (hpair : ∀ i j, Dist.dist (v i) (v j) ≤ D) {x y : E} (hx : x ∈ convexHull ℝ (Set.range v))
    (hy : y ∈ convexHull ℝ (Set.range v)) : Dist.dist x y ≤ D := by
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ := convexHull_exists_dist_ge2 hx hy
  exact h.trans (hpair i j)
private theorem SingularMayerVietoris.exists_lebesgue_number_two_pairwise {K X : Type*}
    [PseudoMetricSpace K] [CompactSpace K] [TopologicalSpace X] (σ : C(K, X)) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcover : Set.range σ ⊆ U ∪ V) :
    ∃ δ > 0, ∀ s : Set K, (∀ x ∈ s, ∀ y ∈ s, Dist.dist x y ≤ δ) → σ '' s ⊆ U ∨ σ '' s ⊆ V := by
  let W : Bool → Set K := fun b => if b then σ ⁻¹' U else σ ⁻¹' V
  have hW : ∀ b, IsOpen (W b) := by
    intro b
    cases b
    · exact hV.preimage σ.continuous
    · exact hU.preimage σ.continuous
  have hWcover : (Set.univ : Set K) ⊆ ⋃ b, W b := by
    intro x _
    rcases hcover ⟨x, rfl⟩ with hx | hx
    · exact Set.mem_iUnion.mpr ⟨Bool.true, hx⟩
    · exact Set.mem_iUnion.mpr ⟨Bool.false, hx⟩
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hW hWcover
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro s hdist
  by_cases hs : s.Nonempty
  · obtain ⟨x, hx⟩ := hs
    obtain ⟨b, hb⟩ := hball x (Set.mem_univ x)
    have hsub : s ⊆ Metric.ball x ε := by
      intro y hy
      exact (hdist y hy x hx).trans_lt (half_lt_self hε)
    cases b
    · right
      rintro _ ⟨y, hy, rfl⟩
      exact hb (hsub hy)
    · left
      rintro _ ⟨y, hy, rfl⟩
      exact hb (hsub hy)
  · left
    rw [Set.not_nonempty_iff_eq_empty.mp hs, Set.image_empty]
    exact Set.empty_subset _
private theorem SingularMayerVietoris.exists_lebesgue_number_two {K X : Type*} [PseudoMetricSpace K]
    [CompactSpace K] [TopologicalSpace X] (σ : C(K, X)) {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hcover : Set.range σ ⊆ U ∪ V) :
    ∃ δ > 0, ∀ s : Set K, Metric.diam s ≤ δ → σ '' s ⊆ U ∨ σ '' s ⊆ V := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_lebesgue_number_two_pairwise σ hU hV hcover
  refine ⟨δ, hδ, fun s hs => hsmall s ?_⟩
  intro x hx y hy
  exact (Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hx hy).trans hs
private def SingularMayerVietoris.meshFactor (n : ℕ) : ℝ :=
  (n : ℝ) / ((n : ℝ) + 1)
private theorem SingularMayerVietoris.meshFactor_nonneg (n : ℕ) : 0 ≤ meshFactor n := by
  exact div_nonneg (Nat.cast_nonneg n) (by positivity)
private theorem SingularMayerVietoris.meshFactor_lt_one (n : ℕ) : meshFactor n < 1 := by
  apply (div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
  linarith
private theorem SingularMayerVietoris.meshFactor_mono : Monotone meshFactor := by
  intro n m hnm
  dsimp [meshFactor]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  nlinarith
private theorem SingularMayerVietoris.meshFactor_pow_tendsto (n : ℕ) :
    Filter.Tendsto (fun k : ℕ => meshFactor n ^ k) Filter.atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (meshFactor_nonneg n) (meshFactor_lt_one n)
private theorem SingularMayerVietoris.meshFactor_pow_mul_tendsto (n : ℕ) (D : ℝ) :
    Filter.Tendsto (fun k : ℕ => meshFactor n ^ k * D) Filter.atTop (𝓝 0) := by
  simpa only [MulZeroClass.zero_mul] using (meshFactor_pow_tendsto n).mul_const D
private theorem SingularMayerVietoris.eventually_meshFactor_pow_mul_lt (n : ℕ) (D : ℝ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ N : ℕ, ∀ k ≥ N, meshFactor n ^ k * D < δ := by
  apply Filter.eventually_atTop.mp
  exact (meshFactor_pow_mul_tendsto n D).eventually (eventually_lt_nhds hδ)
private theorem SingularMayerVietoris.simplex_lebesgue_number_two {X : Type*} [TopologicalSpace X]
    {U V : Set X} {n : ℕ} (σ : C(FirstHurewicz.Simplex n, X)) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : Set.range σ ⊆ U ∪ V) :
    ∃ δ > 0, ∀ s : Set (FirstHurewicz.Simplex n), Metric.diam s ≤ δ → σ '' s ⊆ U ∨ σ '' s ⊆ V :=
  exists_lebesgue_number_two σ hU hV hcover
private theorem SingularMayerVietoris.simplex_lebesgue_number_subsimplices {X : Type*}
    [TopologicalSpace X] {U V : Set X} {n : ℕ} (σ : C(FirstHurewicz.Simplex n, X)) (hU : IsOpen U)
    (hV : IsOpen V) (hcover : Set.range σ ⊆ U ∪ V) :
    ∃ δ > 0,
      ∀ (m : ℕ) (f : C(FirstHurewicz.Simplex m, FirstHurewicz.Simplex n)),
        Metric.diam (Set.range f) ≤ δ → Set.range (σ.comp f) ⊆ U ∨ Set.range (σ.comp f) ⊆ V := by
  obtain ⟨δ, hδ, hsmall⟩ := simplex_lebesgue_number_two σ hU hV hcover
  refine ⟨δ, hδ, ?_⟩
  intro m f hf
  simpa only [ContinuousMap.coe_comp, Set.range_comp] using hsmall (Set.range f) hf
private theorem SingularMayerVietoris.simplex_eventually_small_of_diameter {X : Type*}
    [TopologicalSpace X] {U V : Set X} {n : ℕ} (σ : C(FirstHurewicz.Simplex n, X)) (hU : IsOpen U)
    (hV : IsOpen V) (hcover : Set.range σ ⊆ U ∪ V) (D : ℝ) :
    ∃ N : ℕ,
      ∀ k ≥ N,
        ∀ (m : ℕ) (f : C(FirstHurewicz.Simplex m, FirstHurewicz.Simplex n)),
          Metric.diam (Set.range f) ≤ meshFactor n ^ k * D →
            Set.range (σ.comp f) ⊆ U ∨ Set.range (σ.comp f) ⊆ V := by
  obtain ⟨δ, hδ, hsmall⟩ := simplex_lebesgue_number_subsimplices σ hU hV hcover
  obtain ⟨N, hN⟩ := eventually_meshFactor_pow_mul_lt n D hδ
  refine ⟨N, ?_⟩
  intro k hk m f hf
  exact hsmall m f (hf.trans (hN k hk).le)
private theorem SingularMayerVietoris.finite_family_eventually_small_of_diameter {X : Type*}
    [TopologicalSpace X] {U V : Set X} {n : ℕ} (s : Finset C(FirstHurewicz.Simplex n, X))
    (hU : IsOpen U) (hV : IsOpen V) (hcover : ∀ σ ∈ s, Set.range σ ⊆ U ∪ V) (D : ℝ) :
    ∃ N : ℕ,
      ∀ k ≥ N,
        ∀ σ ∈ s,
          ∀ (m : ℕ) (f : C(FirstHurewicz.Simplex m, FirstHurewicz.Simplex n)),
            Metric.diam (Set.range f) ≤ meshFactor n ^ k * D →
              Set.range (σ.comp f) ⊆ U ∨ Set.range (σ.comp f) ⊆ V := by
  classical
    induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ _ hσ => False.elim (Finset.notMem_empty _ hσ)⟩
  | @insert σ s hσ
    ih =>
    obtain ⟨Nσ, hNσ⟩ :=
      simplex_eventually_small_of_diameter σ hU hV (hcover σ (Finset.mem_insert_self σ s)) D
    obtain ⟨Ns, hNs⟩ := ih (fun τ hτ => hcover τ (Finset.mem_insert_of_mem hτ))
    refine ⟨Max.max Nσ Ns, ?_⟩
    intro k hk τ hτ m f hf
    rcases Finset.mem_insert.mp hτ with rfl | hτ
    · exact hNσ k ((le_max_left _ _).trans hk) m f hf
    · exact hNs k ((le_max_right _ _).trans hk) τ hτ m f hf
private theorem SingularMayerVietoris.simplexBarycenter_eq_vertexBarycenter {n p : ℕ}
    (v : Fin (n + 1) → FirstHurewicz.Simplex p) :
    (simplexBarycenter v : Fin (p + 1) → ℝ) =
      vertexBarycenter (fun i => (v i : Fin (p + 1) → ℝ)) := by
  rw [simplexBarycenter_coe]
  simp only [vertexBarycenter, Nat.cast_add, Nat.cast_one, one_div]
private theorem SingularMayerVietoris.dist_affineSimplex_le {n p : ℕ}
    (v : Fin (n + 1) → FirstHurewicz.Simplex p) {D : ℝ} (hpair : ∀ i j, Dist.dist (v i) (v j) ≤ D)
    (t u : FirstHurewicz.Simplex n) : Dist.dist (affineSimplex v t) (affineSimplex v u) ≤ D :=
  dist_convexHull_range_le (fun i => (v i : Fin (p + 1) → ℝ)) hpair
    (affineSimplex_mem_convexHull v t) (affineSimplex_mem_convexHull v u)
private theorem SingularMayerVietoris.affineSimplex_diam_le {n p : ℕ}
    (v : Fin (n + 1) → FirstHurewicz.Simplex p) {D : ℝ}
    (hpair : ∀ i j, Dist.dist (v i) (v j) ≤ D) : Metric.diam (Set.range (affineSimplex v)) ≤ D := by
  apply Metric.diam_le_of_forall_dist_le_of_nonempty (Set.range_nonempty (affineSimplex v))
  rintro _ ⟨t, rfl⟩ _ ⟨u, rfl⟩
  exact dist_affineSimplex_le v hpair t u
private theorem SingularMayerVietoris.finite_family_eventually_small_of_vertices {p : ℕ} {X : Type*}
    [TopologicalSpace X] {U V : Set X} (s : Finset C(FirstHurewicz.Simplex p, X)) (hU : IsOpen U)
    (hV : IsOpen V) (hcover : ∀ σ ∈ s, Set.range σ ⊆ U ∪ V) (D : ℝ) :
    ∃ N : ℕ,
      ∀ k ≥ N,
        ∀ σ ∈ s,
          ∀ (m : ℕ) (v : Fin (m + 1) → FirstHurewicz.Simplex p),
            (∀ i j, Dist.dist (v i) (v j) ≤ meshFactor p ^ k * D) →
              Set.range (σ.comp (affineSimplex v)) ⊆ U ∨
                Set.range (σ.comp (affineSimplex v)) ⊆ V := by
  obtain ⟨N, hN⟩ := finite_family_eventually_small_of_diameter s hU hV hcover D
  refine ⟨N, ?_⟩
  intro k hk σ hσ m v hv
  exact hN k hk σ hσ m (affineSimplex v) (affineSimplex_diam_le v hv)
private theorem
    SingularMayerVietoris.formalCenter_mem_of_convex {V E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (center : FormalCenter V) (coords : V → E)
    (hcenter : ∀ n (v : Fin (n + 1) → V), coords (center n v) = vertexBarycenter (coords ∘ v))
    {S : Set E} (hS : Convex ℝ S) (n : ℕ) (v : Fin (n + 1) → V) (hv : ∀ i, coords (v i) ∈ S) :
    coords (center n v) ∈ S := by
  rw [hcenter]
  exact vertexBarycenter_mem_of_convex (coords ∘ v) hS hv
private theorem
    SingularMayerVietoris.formalSubdivision_simplex_vertices_mem_convexHull {V E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (center : FormalCenter V) (coords : V → E)
    (hcenter : ∀ n (v : Fin (n + 1) → V), coords (center n v) = vertexBarycenter (coords ∘ v))
    {n : ℕ} (v : Fin n → V) {w : Fin n → V}
    (hw : w ∈ (formalSubdivision center n (formalSimplex v)).support) (i : Fin n) :
    coords (w i) ∈ convexHull ℝ (Set.range (coords ∘ v)) := by
  let S : Set V := coords ⁻¹' convexHull ℝ (Set.range (coords ∘ v))
  have hv : formalSimplex v ∈ formalChainsSupported S n := by
    apply formalSimplex_mem_supported
    intro j
    exact subset_convexHull ℝ _ (Set.mem_range_self j)
  have hS : ∀ k (u : Fin (k + 1) → V), (∀ j, u j ∈ S) → center k u ∈ S := by
    intro k u hu
    exact formalCenter_mem_of_convex center coords hcenter (convex_convexHull ℝ _) k u hu
  have hsub := formalSubdivision_mem_supported center hS n hv
  exact (mem_formalChainsSupported_iff.mp hsub) w hw i
private theorem SingularMayerVietoris.formalSubdivision_simplex_mesh {V E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (center : FormalCenter V) (coords : V → E)
    (hcenter : ∀ n (v : Fin (n + 1) → V), coords (center n v) = vertexBarycenter (coords ∘ v))
    (n : ℕ) :
    ∀ (v : Fin (n + 1) → V) {D : ℝ},
      (∀ i j, Dist.dist (coords (v i)) (coords (v j)) ≤ D) →
        ∀ {w : Fin (n + 1) → V},
          w ∈ (formalSubdivision center (n + 1) (formalSimplex v)).support →
            ∀ i j, Dist.dist (coords (w i)) (coords (w j)) ≤ meshFactor n * D := by
  induction n with
  | zero =>
    intro v D hpair w hw i j
    let : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp [meshFactor]
  | succ n ih =>
    intro v D hpair w hw
    have hD : 0 ≤ D := by simpa only [dist_self] using hpair 0 0
    have hHull := formalSubdivision_simplex_vertices_mem_convexHull center coords hcenter v hw
    rw [formalSubdivision_simplex_succ] at hw
    obtain ⟨u, hu, rfl⟩ := formalCone_support_exists (center (n + 1) v) hw
    obtain ⟨face, hface, hu⟩ :=
      formalLinearMap_support_exists (formalSubdivision center (n + 1)) hu
    obtain ⟨r, rfl⟩ := formalBoundary_support_exists (n + 1) v hface
    have huMesh := ih (v ∘ r.succAbove) (fun i j => hpair (r.succAbove i) (r.succAbove j)) hu
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [Fin.cons_zero, dist_self] using mul_nonneg (meshFactor_nonneg (n + 1)) hD
      · change Dist.dist (coords (center (n + 1) v)) (coords (u j)) ≤ meshFactor (n + 1) * D
        rw [hcenter]
        exact dist_vertexBarycenter_convexHull_le (coords ∘ v) hpair (hHull j.succ)
    · refine Fin.cases ?_ (fun j => ?_) j
      · change Dist.dist (coords (u i)) (coords (center (n + 1) v)) ≤ meshFactor (n + 1) * D
        rw [dist_comm, hcenter]
        exact dist_vertexBarycenter_convexHull_le (coords ∘ v) hpair (hHull i.succ)
      · change Dist.dist (coords (u i)) (coords (u j)) ≤ meshFactor (n + 1) * D
        exact (huMesh i j).trans (mul_le_mul_of_nonneg_right (meshFactor_mono (Nat.le_succ n)) hD)
private theorem
    SingularMayerVietoris.formalSubdivision_mesh {V E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (center : FormalCenter V) (coords : V → E)
    (hcenter : ∀ n (v : Fin (n + 1) → V), coords (center n v) = vertexBarycenter (coords ∘ v))
    (n : ℕ) (c : FormalChains V (n + 1)) {D : ℝ}
    (hc : ∀ v ∈ c.support, ∀ i j, Dist.dist (coords (v i)) (coords (v j)) ≤ D) :
    ∀ w ∈ (formalSubdivision center (n + 1) c).support,
      ∀ i j, Dist.dist (coords (w i)) (coords (w j)) ≤ meshFactor n * D := by
  intro w hw
  obtain ⟨v, hv, hw⟩ := formalLinearMap_support_exists (formalSubdivision center (n + 1)) hw
  exact formalSubdivision_simplex_mesh center coords hcenter n v (hc v hv) hw
private theorem SingularMayerVietoris.formalSubdivision_iterate_mesh {V E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (center : FormalCenter V) (coords : V → E)
    (hcenter : ∀ n (v : Fin (n + 1) → V), coords (center n v) = vertexBarycenter (coords ∘ v))
    (n k : ℕ) (c : FormalChains V (n + 1)) {D : ℝ}
    (hc : ∀ v ∈ c.support, ∀ i j, Dist.dist (coords (v i)) (coords (v j)) ≤ D) :
    ∀ w ∈ ((formalSubdivision center (n + 1))^[k] c).support,
      ∀ i j, Dist.dist (coords (w i)) (coords (w j)) ≤ meshFactor n ^ k * D := by
  induction k with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, one_mul] using hc
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro w hw i j
    have h :=
      formalSubdivision_mesh center coords hcenter n ((formalSubdivision center (n + 1))^[k] c) ih
        w hw i j
    simpa only [pow_succ, mul_assoc, mul_left_comm] using h
private theorem SingularMayerVietoris.simplex_dist_le_one {p : ℕ} (x y : FirstHurewicz.Simplex p) :
    Dist.dist x y ≤ 1 :=
  (Metric.dist_le_diam_of_mem (SimplexSet.isBounded (Fin (p + 1))) x.property y.property).trans
    SimplexSet.diam_le
private theorem SingularMayerVietoris.simplex_formalSubdivision_iterate_mesh {p n : ℕ} (k : ℕ)
    (c : FormalChains (FirstHurewicz.Simplex p) (n + 1)) :
    ∀ w ∈ ((formalSubdivision (fun _ v => simplexBarycenter v) (n + 1))^[k] c).support,
      ∀ i j, Dist.dist (w i) (w j) ≤ meshFactor n ^ k := by
  have h :=
    formalSubdivision_iterate_mesh
      (fun n (v : Fin (n + 1) → FirstHurewicz.Simplex p) => simplexBarycenter v)
      (fun x : FirstHurewicz.Simplex p => (x : Fin (p + 1) → ℝ))
      (fun _ v => simplexBarycenter_eq_vertexBarycenter v) n k c (D := 1)
      (fun v _ i j => simplex_dist_le_one (v i) (v j))
  intro w hw i j
  change Dist.dist (w i : Fin (p + 1) → ℝ) (w j : Fin (p + 1) → ℝ) ≤ meshFactor n ^ k
  simpa only [mul_one] using h w hw i j
private theorem
    SingularMayerVietoris.finite_family_formalSubdivision_eventually_small {p : ℕ} {X : Type*}
    [TopologicalSpace X] {U V : Set X} (s : Finset C(FirstHurewicz.Simplex p, X)) (hU : IsOpen U)
    (hV : IsOpen V) (hcover : ∀ σ ∈ s, Set.range σ ⊆ U ∪ V) :
    ∃ N : ℕ,
      ∀ k ≥ N,
        ∀ σ ∈ s,
          ∀ c : FormalChains (FirstHurewicz.Simplex p) (p + 1),
            ∀ w ∈ ((formalSubdivision (fun _ v => simplexBarycenter v) (p + 1))^[k] c).support,
              Set.range (σ.comp (affineSimplex w)) ⊆ U ∨
                Set.range (σ.comp (affineSimplex w)) ⊆ V := by
  obtain ⟨N, hN⟩ := finite_family_eventually_small_of_vertices s hU hV hcover 1
  refine ⟨N, ?_⟩
  intro k hk σ hσ c w hw
  apply hN k hk σ hσ p w
  simpa only [mul_one] using simplex_formalSubdivision_iterate_mesh k c w hw
private theorem SingularMayerVietoris.subdivisionHomotopy_mem_small {X : Type} [TopologicalSpace X]
    (U V : Set X) (k n : ℕ) (c : FirstHurewicz.Chains X n) (hc : c ∈ smallChainSubmodule U V n) :
    subdivisionHomotopy X k n c ∈ smallChainSubmodule U V (n + 1) := by
  apply
    singularLinearMap_mem_of_small U V n (subdivisionHomotopy X k n)
      (smallChainSubmodule U V (n + 1)) c hc
  intro σ hσ
  rw [subdivisionHomotopy_simplex]
  exact realizedChain_mem_small U V n (n + 1) σ hσ _
private theorem
    SingularMayerVietoris.eventually_subdivision_mem_small {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (n : ℕ)
    (c : FirstHurewicz.Chains X n) :
    ∃ N : ℕ, ∀ k ≥ N, subdivision X k n c ∈ smallChainSubmodule U V n := by
  classical
  have hc : ∀ σ ∈ (FirstHurewicz.chainsEquivFinsupp X n c).support, Set.range σ ⊆ U ∪ V := by
    intro σ hσ
    rw [hcover]
    exact Set.subset_univ _
  obtain ⟨N, hN⟩ :=
    finite_family_formalSubdivision_eventually_small
      (FirstHurewicz.chainsEquivFinsupp X n c).support hU hV hc
  refine ⟨N, ?_⟩
  intro k hk
  apply singularLinearMap_mem_of_support n (subdivision X k n) (smallChainSubmodule U V n) c
  intro σ hσ
  rw [subdivision_simplex]
  apply realizedChain_mem_small_of_support U V n n σ
  intro v hv
  exact hN k hk σ hσ (formalSimplex (stdVertices n)) v hv
private theorem SingularMayerVietoris.smallInclusion_quasiIso_of_deformation {X : Type}
    [TopologicalSpace X] (U V : Set X)
    (s : ∀ _k n : ℕ, FirstHurewicz.Chains X n →ₗ[ℤ] FirstHurewicz.Chains X n)
    (h : ∀ _k n : ℕ, FirstHurewicz.Chains X n →ₗ[ℤ] FirstHurewicz.Chains X (n + 1))
    (hs :
      ∀ k n,
        ∀ c : FirstHurewicz.Chains X (n + 1),
          ((FirstHurewicz.singularComplex X).d (n + 1) n).hom (s k (n + 1) c) =
            s k n (((FirstHurewicz.singularComplex X).d (n + 1) n).hom c))
    (hh :
      ∀ k n,
        ∀ c : FirstHurewicz.Chains X n,
          ((FirstHurewicz.singularComplex X).d n (n - 1)).hom c = 0 →
            ((FirstHurewicz.singularComplex X).d (n + 1) n).hom (h k n c) = c - s k n c)
    (hsmall :
      ∀ k n,
        ∀ c : FirstHurewicz.Chains X n,
          c ∈ smallChainSubmodule U V n → h k n c ∈ smallChainSubmodule U V (n + 1))
    (heventually :
      ∀ n, ∀ c : FirstHurewicz.Chains X n, ∃ k, s k n c ∈ smallChainSubmodule U V n) :
    QuasiIso (smallInclusion U V) := by
  apply ModuleHomology.quasiIso_of_injective_chain_conditions (smallInclusion U V)
  · intro n
    exact smallInclusion_f_injective U V n
  · intro n c hc
    obtain ⟨k, hk⟩ := heventually n c
    exact ⟨⟨s k n c, hk⟩, h k n c, hh k n c hc⟩
  · intro n c hc b hb
    have hc' : ((FirstHurewicz.singularComplex X).d n (n - 1)).hom c.1 = 0 :=
      congrArg (fun z : (smallComplex U V).X (n - 1) => z.1) hc
    change ((FirstHurewicz.singularComplex X).d (n + 1) n).hom b = c.1 at hb
    obtain ⟨k, hk⟩ := heventually (n + 1) b
    refine
      ⟨⟨s k (n + 1) b + h k n c.1,
          (smallChainSubmodule U V (n + 1)).add_mem hk (hsmall k n c.1 c.2)⟩,
        ?_⟩
    apply Subtype.ext
    change ((FirstHurewicz.singularComplex X).d (n + 1) n).hom (s k (n + 1) b + h k n c.1) = c.1
    rw [map_add, hs, hb, hh k n c.1 hc']
    rw [← add_sub_assoc, add_comm, add_sub_cancel_right]
private theorem SingularMayerVietoris.smallInclusion_quasiIso {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) :
    QuasiIso (smallInclusion U V) := by
  apply smallInclusion_quasiIso_of_deformation U V (subdivision X) (subdivisionHomotopy X)
  · exact fun k n c => subdivision_boundary k n c
  · exact fun k n c hc => subdivisionHomotopy_boundary_of_cycle k n c hc
  · exact fun k n c hc => subdivisionHomotopy_mem_small U V k n c hc
  · intro n c
    obtain ⟨N, hN⟩ := eventually_subdivision_mem_small U V hU hV hcover n c
    exact ⟨N, hN N le_rfl⟩
private def SingularMayerVietoris.smallHomologyIso {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (n : ℕ) :
    (smallComplex U V).homology n ≅ (FirstHurewicz.singularComplex X).homology n := by
  letI := smallInclusion_quasiIso U V hU hV hcover
  exact isoOfQuasiIsoAt (smallInclusion U V) n
private def SingularMayerVietoris.smallHomologyEquiv {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (n : ℕ) :
    (smallComplex U V).homology n ≃ₗ[ℤ] (FirstHurewicz.singularComplex X).homology n :=
  (smallHomologyIso U V hU hV hcover n).toLinearEquiv
@[simp]
private theorem SingularMayerVietoris.smallHomologyEquiv_toLinearMap {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (n : ℕ) :
    (smallHomologyEquiv U V hU hV hcover n).toLinearMap =
      (HomologicalComplex.homologyMap (smallInclusion U V) n).hom :=
  rfl
private abbrev SingularMayerVietoris.leftHomologyMap {X : Type} [TopologicalSpace X] (U V : Set X)
    (n : ℕ) :
    SingularHomology (U ∩ V : Set X) n →ₗ[ℤ] (SingularHomology U n × SingularHomology V n) :=
  smallLeftHomologyMap U V n
private def
    SingularMayerVietoris.rightHomologyMap {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    (SingularHomology U n × SingularHomology V n) →ₗ[ℤ] SingularHomology X n := by
  let f :=
    (singularHomologyMap (subtypeInclusion U) n).toAddMonoidHom.coprod
      (singularHomologyMap (subtypeInclusion V) n).toAddMonoidHom
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' r
        a := by
        convert! f.map_zsmul r a using 1
        exact int_smul_eq_zsmul .. }
private theorem
    SingularMayerVietoris.leftHomologyMap_apply {X : Type} [TopologicalSpace X] (U V : Set X)
    (n : ℕ) (a : SingularHomology (U ∩ V : Set X) n) :
    leftHomologyMap U V n a =
      (singularHomologyMap (ContinuousMap.inclusion (Set.inter_subset_left : U ∩ V ⊆ U)) n a,
        -singularHomologyMap (ContinuousMap.inclusion (Set.inter_subset_right : U ∩ V ⊆ V)) n
            a) :=
  smallLeftHomologyMap_apply U V n a
@[simp]
private theorem
    SingularMayerVietoris.rightHomologyMap_apply {X : Type} [TopologicalSpace X] (U V : Set X)
    (n : ℕ) (a : SingularHomology U n × SingularHomology V n) :
    rightHomologyMap U V n a =
      singularHomologyMap (subtypeInclusion U) n a.1 +
        singularHomologyMap (subtypeInclusion V) n a.2 :=
  rfl
private theorem SingularMayerVietoris.rightHomologyMap_eq_comparison {X : Type} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    rightHomologyMap U V n = (smallHomologyComparison U V n).comp (smallRightHomologyMap U V n) :=
  by
  apply LinearMap.ext
  intro a
  exact (smallHomologyComparison_right U V n a).symm
private theorem SingularMayerVietoris.leftHomologyMap_comp_right {X : Type} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : (rightHomologyMap U V n).comp (leftHomologyMap U V n) = 0 := by
  apply LinearMap.ext
  intro a
  have ha := LinearMap.congr_fun (smallLeftHomologyMap_comp_right U V n) a
  change smallRightHomologyMap U V n (smallLeftHomologyMap U V n a) = 0 at ha
  rw [rightHomologyMap_eq_comparison]
  change
    smallHomologyComparison U V n (smallRightHomologyMap U V n (smallLeftHomologyMap U V n a)) = 0
  rw [ha, map_zero]
private theorem
    SingularMayerVietoris.smallHomologyEquiv_eq_comparison {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (n : ℕ) :
    (smallHomologyEquiv U V hU hV hcover n).toLinearMap = smallHomologyComparison U V n :=
  smallHomologyEquiv_toLinearMap U V hU hV hcover n
private def
    SingularMayerVietoris.connectingHomomorphism {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (n : ℕ) :
    SingularHomology X (n + 1) →ₗ[ℤ] SingularHomology (U ∩ V : Set X) n :=
  (smallConnectingMap U V n).comp (smallHomologyEquiv U V hU hV hcover (n + 1)).symm.toLinearMap
private theorem
    SingularMayerVietoris.connectingHomomorphism_comparison {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (n : ℕ)
    (a : SmallHomology U V (n + 1)) :
    connectingHomomorphism U V hU hV hcover n (smallHomologyComparison U V (n + 1) a) =
      smallConnectingMap U V n a := by
  rw [← smallHomologyEquiv_eq_comparison U V hU hV hcover]
  exact
    congrArg (smallConnectingMap U V n)
      ((smallHomologyEquiv U V hU hV hcover (n + 1)).symm_apply_apply a)
private theorem SingularMayerVietoris.rightHomologyMap_eq_transport {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (n : ℕ) :
    rightHomologyMap U V n =
      (smallHomologyEquiv U V hU hV hcover n).toLinearMap.comp (smallRightHomologyMap U V n) := by
  rw [smallHomologyEquiv_eq_comparison, rightHomologyMap_eq_comparison]
private theorem
    SingularMayerVietoris.exact_at_intersection {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (n : ℕ) :
    LinearMap.range (connectingHomomorphism U V hU hV hcover n) =
      LinearMap.ker (leftHomologyMap U V n) := by
  rw [connectingHomomorphism, rightTransport_connecting_range]
  exact small_exact_at_intersection U V n
private theorem SingularMayerVietoris.exact_at_pair {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (n : ℕ) :
    LinearMap.range (leftHomologyMap U V n) = LinearMap.ker (rightHomologyMap U V n) := by
  rw [rightHomologyMap_eq_transport U V hU hV hcover, rightTransport_second_ker]
  exact small_exact_at_pair U V n
private theorem SingularMayerVietoris.exact_at_ambient {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (n : ℕ) :
    LinearMap.range (rightHomologyMap U V (n + 1)) =
      LinearMap.ker (connectingHomomorphism U V hU hV hcover n) := by
  rw [rightHomologyMap_eq_transport U V hU hV hcover]
  exact
    rightTransport_range_eq_ker (smallHomologyEquiv U V hU hV hcover (n + 1))
      (smallRightHomologyMap U V (n + 1)) (smallConnectingMap U V n)
      (small_exact_at_smallHomology U V n)
private theorem
    SingularMayerVietoris.rightHomologyMap_zero_surjective {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) :
    Function.Surjective (rightHomologyMap U V 0) := by
  rw [rightHomologyMap_eq_transport U V hU hV hcover]
  exact
    rightTransport_second_surjective (smallHomologyEquiv U V hU hV hcover 0)
      (smallRightHomologyMap U V 0) (smallRightHomologyMap_zero_surjective U V)
private theorem
    SingularMayerVietoris.connectingHomomorphism_comp_left {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (n : ℕ) :
    (leftHomologyMap U V n).comp (connectingHomomorphism U V hU hV hcover n) = 0 := by
  apply LinearMap.ext
  intro a
  have ha :
    connectingHomomorphism U V hU hV hcover n a ∈
      LinearMap.range (connectingHomomorphism U V hU hV hcover n) :=
    ⟨a, rfl⟩
  rw [exact_at_intersection] at ha
  exact ha
end Mathoverflow1973
end
end
section
open Set Function Filter Manifold Topology
open scoped BigOperators CategoryTheory Complex.UnitDisc ComplexConjugate ContDiff ContinuousMap
  Convolution ENNReal EuclideanSpace Fin.NatCast InnerProductSpace Interval Matrix MatrixGroups
  Modular NNReal Pointwise RealInnerProductSpace TensorProduct UniformConvergence Uniformity
  UpperHalfPlane
universe u v
noncomputable section
namespace Mathoverflow1973
@[simp]
private theorem
    PeriodTorusHigherHomology.singularHomologyMap_id (X : Type) [TopologicalSpace X] (n : ℕ) :
    SingularMayerVietoris.singularHomologyMap (ContinuousMap.id X) n = LinearMap.id := by
  have h :=
    ((AlgebraicTopology.singularHomologyFunctor.{0}
      (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map_id
      (TopCat.of X)
  exact congrArg ModuleCat.Hom.hom h
theorem PeriodTorusHigherHomology.singularHomologyMap_comp {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) :
    SingularMayerVietoris.singularHomologyMap (g.comp f) n =
      (SingularMayerVietoris.singularHomologyMap g n).comp
        (SingularMayerVietoris.singularHomologyMap f n) := by
  have h :=
    ((AlgebraicTopology.singularHomologyFunctor.{0}
      (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map_comp
      (TopCat.ofHom f) (TopCat.ofHom g)
  exact congrArg ModuleCat.Hom.hom h
private def PeriodTorusHigherHomology.singularChainHomotopy {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {f g : C(X, Y)} (H : f.Homotopy g) :
    _root_.Homotopy (FirstHurewicz.singularChainMap f) (FirstHurewicz.singularChainMap g) :=
  TopCat.Homotopy.singularChainComplexFunctorObjMap (f := TopCat.ofHom f) (g := TopCat.ofHom g) H
    (ModuleCat.of ℤ ℤ)
private theorem PeriodTorusHigherHomology.homotopy_homologyMap {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {f g : C(X, Y)} (H : f.Homotopy g) (n : ℕ) :
    SingularMayerVietoris.singularHomologyMap f n =
      SingularMayerVietoris.singularHomologyMap g n :=
  congrArg ModuleCat.Hom.hom ((singularChainHomotopy H).homologyMap_eq n)
private theorem PeriodTorusHigherHomology.homotopic_homologyMap {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {f g : C(X, Y)} (h : f.Homotopic g) (n : ℕ) :
    SingularMayerVietoris.singularHomologyMap f n =
      SingularMayerVietoris.singularHomologyMap g n := by
  obtain ⟨H⟩ := h
  exact homotopy_homologyMap H n
private def PeriodTorusHigherHomology.homotopyInverseHomologyEquiv {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (g : C(Y, X))
    (hgf : (g.comp f).Homotopic (ContinuousMap.id X))
    (hfg : (f.comp g).Homotopic (ContinuousMap.id Y)) (n : ℕ) :
    SingularMayerVietoris.SingularHomology X n ≃ₗ[ℤ] SingularMayerVietoris.SingularHomology Y n
    where
  toLinearMap := SingularMayerVietoris.singularHomologyMap f n
  invFun := SingularMayerVietoris.singularHomologyMap g n
  left_inv
    a := by
    have h := homotopic_homologyMap hgf n
    rw [singularHomologyMap_comp, singularHomologyMap_id] at h
    exact LinearMap.congr_fun h a
  right_inv
    a := by
    have h := homotopic_homologyMap hfg n
    rw [singularHomologyMap_comp, singularHomologyMap_id] at h
    exact LinearMap.congr_fun h a
private def PeriodTorusHigherHomology.homotopyEquivHomologyEquiv {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₕ Y) (n : ℕ) :
    SingularMayerVietoris.SingularHomology X n ≃ₗ[ℤ] SingularMayerVietoris.SingularHomology Y n :=
  homotopyInverseHomologyEquiv e.toFun e.invFun e.left_inv e.right_inv n
@[simp]
private theorem PeriodTorusHigherHomology.homotopyEquivHomologyEquiv_toLinearMap {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) (n : ℕ) :
    (homotopyEquivHomologyEquiv e n).toLinearMap =
      SingularMayerVietoris.singularHomologyMap e.toFun n :=
  rfl
@[simp]
private theorem PeriodTorusHigherHomology.homotopyEquivHomologyEquiv_apply {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) (n : ℕ)
    (a : SingularMayerVietoris.SingularHomology X n) :
    homotopyEquivHomologyEquiv e n a = SingularMayerVietoris.singularHomologyMap e.toFun n a :=
  rfl
@[simp]
private theorem PeriodTorusHigherHomology.homotopyEquivHomologyEquiv_symm_apply {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) (n : ℕ)
    (a : SingularMayerVietoris.SingularHomology Y n) :
    (homotopyEquivHomologyEquiv e n).symm a =
      SingularMayerVietoris.singularHomologyMap e.symm.toFun n a :=
  rfl
private def PeriodTorusHigherHomology.homeomorphHomologyEquiv {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) :
    SingularMayerVietoris.SingularHomology X n ≃ₗ[ℤ] SingularMayerVietoris.SingularHomology Y n :=
  homotopyEquivHomologyEquiv e.toHomotopyEquiv n
@[simp]
private theorem PeriodTorusHigherHomology.homeomorphHomologyEquiv_toLinearMap {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) :
    (homeomorphHomologyEquiv e n).toLinearMap =
      SingularMayerVietoris.singularHomologyMap (e : C(X, Y)) n :=
  rfl
@[simp]
private theorem
    PeriodTorusHigherHomology.homeomorphHomologyEquiv_apply {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) (a : SingularMayerVietoris.SingularHomology X n) :
    homeomorphHomologyEquiv e n a = SingularMayerVietoris.singularHomologyMap (e : C(X, Y)) n a :=
  rfl
@[simp]
private theorem PeriodTorusHigherHomology.homeomorphHomologyEquiv_symm_apply {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ)
    (a : SingularMayerVietoris.SingularHomology Y n) :
    (homeomorphHomologyEquiv e n).symm a =
      SingularMayerVietoris.singularHomologyMap (e.symm : C(Y, X)) n a :=
  rfl
@[simp]
private theorem
    PeriodTorusHigherHomology.homeomorphHomologyEquiv_symm {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) :
    (homeomorphHomologyEquiv e n).symm = homeomorphHomologyEquiv e.symm n := by
  apply LinearEquiv.ext
  intro a
  rfl
@[simp]
private theorem
    PeriodTorusHigherHomology.homeomorphHomologyEquiv_refl (X : Type) [TopologicalSpace X]
    (n : ℕ) :
    homeomorphHomologyEquiv (Homeomorph.refl X) n =
      LinearEquiv.refl ℤ (SingularMayerVietoris.SingularHomology X n) := by
  apply LinearEquiv.ext
  intro a
  change SingularMayerVietoris.singularHomologyMap (ContinuousMap.id X) n a = a
  rw [singularHomologyMap_id]
  rfl
private theorem PeriodTorusHigherHomology.homeomorphHomologyEquiv_trans {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (e : X ≃ₜ Y) (f : Y ≃ₜ Z)
    (n : ℕ) :
    homeomorphHomologyEquiv (e.trans f) n =
      (homeomorphHomologyEquiv e n).trans (homeomorphHomologyEquiv f n) := by
  apply LinearEquiv.ext
  intro a
  change
    SingularMayerVietoris.singularHomologyMap ((f : C(Y, Z)).comp (e : C(X, Y))) n a =
      SingularMayerVietoris.singularHomologyMap (f : C(Y, Z)) n
        (SingularMayerVietoris.singularHomologyMap (e : C(X, Y)) n a)
  rw [singularHomologyMap_comp]
  rfl
private def PeriodTorusHigherHomology.connectedHomologyZeroEquiv (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] : SingularMayerVietoris.SingularHomology X 0 ≃ₗ[ℤ] ℤ :=
  (CategoryTheory.asIso ((TopCat.of X).singularHomology₀ε (ModuleCat.of ℤ ℤ))).toLinearEquiv
private theorem PeriodTorusHigherHomology.totallyDisconnected_homology_isZero (X : Type)
    [TopologicalSpace X] [TotallyDisconnectedSpace X] (n : ℕ) (hn : n ≠ 0) :
    CategoryTheory.Limits.IsZero (SingularMayerVietoris.SingularHomology X n) :=
  AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat ℤ) n
    (ModuleCat.of ℤ ℤ) (TopCat.of X) hn
private theorem PeriodTorusHigherHomology.totallyDisconnected_homology_subsingleton (X : Type)
    [TopologicalSpace X] [TotallyDisconnectedSpace X] (n : ℕ) (hn : n ≠ 0) :
    Subsingleton (SingularMayerVietoris.SingularHomology X n) :=
  ModuleCat.subsingleton_of_isZero (totallyDisconnected_homology_isZero X n hn)
private abbrev PeriodTorusHigherHomology.pointHomologyZeroEquiv :
    SingularMayerVietoris.SingularHomology Unit 0 ≃ₗ[ℤ] ℤ :=
  connectedHomologyZeroEquiv Unit
private theorem PeriodTorusHigherHomology.point_homology_subsingleton (n : ℕ) (hn : n ≠ 0) :
    Subsingleton (SingularMayerVietoris.SingularHomology Unit n) :=
  totallyDisconnected_homology_subsingleton Unit n hn
private def PeriodTorusHigherHomology.contractibleHomologyEquivPoint (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] (n : ℕ) :
    SingularMayerVietoris.SingularHomology X n ≃ₗ[ℤ]
      SingularMayerVietoris.SingularHomology Unit n :=
  homotopyEquivHomologyEquiv (Classical.choice (ContractibleSpace.hequiv_unit X)) n
private theorem PeriodTorusHigherHomology.contractible_homology_subsingleton (X : Type)
    [TopologicalSpace X] [ContractibleSpace X] (n : ℕ) (hn : n ≠ 0) :
    Subsingleton (SingularMayerVietoris.SingularHomology X n) := by
  let := point_homology_subsingleton n hn
  exact (contractibleHomologyEquivPoint X n).injective.subsingleton
end Mathoverflow1973
end
end
section
open Set Function Filter Manifold Topology
open scoped BigOperators CategoryTheory Complex.UnitDisc ComplexConjugate ContDiff ContinuousMap
  Convolution ENNReal EuclideanSpace Fin.NatCast InnerProductSpace Interval Matrix MatrixGroups
  Modular NNReal Pointwise RealInnerProductSpace TensorProduct UniformConvergence Uniformity
  UpperHalfPlane
universe u v
noncomputable section
namespace Mathoverflow1973
private theorem PeriodTorusHigherHomology.splitExactPair_injective_mo1973_4431 {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module ℤ A] [Module ℤ B] [Module ℤ C]
    (i : A →ₗ[ℤ] B) (p : B →ₗ[ℤ] A) (d : B →ₗ[ℤ] C) (hpi : p.comp i = LinearMap.id)
    (hex : LinearMap.range i = LinearMap.ker d) : Function.Injective (p.prod d) := by
  intro b b' h
  have hp : p b = p b' := congrArg Prod.fst h
  have hd : d b = d b' := congrArg Prod.snd h
  have hb : b - b' ∈ LinearMap.ker d := by
    change d (b - b') = 0
    rw [map_sub, hd, sub_self]
  rw [← hex] at hb
  obtain ⟨a, ha⟩ := hb
  have hpa : p (i a) = a := LinearMap.congr_fun hpi a
  have ha0 : a = 0 := by
    calc
      a = p (i a) := hpa.symm
      _ = p (b - b') := (congrArg p ha)
      _ = 0 := by rw [map_sub, hp, sub_self]
  have hdiff : b - b' = 0 := by rw [← ha, ha0, map_zero]
  exact sub_eq_zero.mp hdiff
private theorem PeriodTorusHigherHomology.splitExactPair_surjective_mo1973_4432 {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module ℤ A] [Module ℤ B] [Module ℤ C]
    (i : A →ₗ[ℤ] B) (p : B →ₗ[ℤ] A) (d : B →ₗ[ℤ] C) (hpi : p.comp i = LinearMap.id)
    (hex : LinearMap.range i = LinearMap.ker d) (hsurj : Function.Surjective d) :
    Function.Surjective (p.prod d) := by
  rintro ⟨a, c⟩
  obtain ⟨b, hb⟩ := hsurj c
  refine ⟨b + i (a - p b), ?_⟩
  apply Prod.ext
  · change p (b + i (a - p b)) = a
    have hpa : p (i (a - p b)) = a - p b := LinearMap.congr_fun hpi (a - p b)
    rw [map_add, hpa, ← add_sub_assoc, add_comm (p b) a, add_sub_cancel_right]
  · change d (b + i (a - p b)) = c
    have hi : i (a - p b) ∈ LinearMap.range i := ⟨a - p b, rfl⟩
    rw [hex] at hi
    have hdi : d (i (a - p b)) = 0 := hi
    rw [map_add, hdi, add_zero, hb]
private def
    PeriodTorusHigherHomology.splitExactEquiv {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module ℤ A] [Module ℤ B] [Module ℤ C] (i : A →ₗ[ℤ] B) (p : B →ₗ[ℤ] A)
    (d : B →ₗ[ℤ] C) (hpi : p.comp i = LinearMap.id) (hex : LinearMap.range i = LinearMap.ker d)
    (hsurj : Function.Surjective d) : B ≃ₗ[ℤ] (A × C) :=
  ({
        Equiv.ofBijective (fun b : B => (p b, d b))
          ⟨splitExactPair_injective_mo1973_4431 i p d hpi hex,
            splitExactPair_surjective_mo1973_4432 i p d hpi hex hsurj⟩ with
        map_add' b b' := Prod.ext (map_add p b b') (map_add d b b') } :
      B ≃+ (A × C)).toIntLinearEquiv
@[simp]
private theorem PeriodTorusHigherHomology.splitExactEquiv_apply {A B C : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup C] [Module ℤ A] [Module ℤ B] [Module ℤ C] (i : A →ₗ[ℤ] B)
    (p : B →ₗ[ℤ] A) (d : B →ₗ[ℤ] C) (hpi : p.comp i = LinearMap.id)
    (hex : LinearMap.range i = LinearMap.ker d) (hsurj : Function.Surjective d) (b : B) :
    splitExactEquiv i p d hpi hex hsurj b = (p b, d b) :=
  rfl
private theorem
    PeriodTorusHigherHomology.splitExactEquiv_apply_inclusion {A B C : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup C] [Module ℤ A] [Module ℤ B] [Module ℤ C] (i : A →ₗ[ℤ] B)
    (p : B →ₗ[ℤ] A) (d : B →ₗ[ℤ] C) (hpi : p.comp i = LinearMap.id)
    (hex : LinearMap.range i = LinearMap.ker d) (hsurj : Function.Surjective d) (a : A) :
    splitExactEquiv i p d hpi hex hsurj (i a) = (a, 0) := by
  have hpa : p (i a) = a := LinearMap.congr_fun hpi a
  have hi : i a ∈ LinearMap.range i := ⟨a, rfl⟩
  rw [hex] at hi
  have hdi : d (i a) = 0 := hi
  rw [splitExactEquiv_apply, hpa, hdi]
private def
    PeriodTorusHigherHomology.intLinearMapOfAddHom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {modA : Module ℤ A} {modB : Module ℤ B} (f : A →+ B) : A →ₗ[ℤ] B
    where
  toFun := f
  map_add' := f.map_add
  map_smul' n
    a := by
    change f (modA.smul n a) = modB.smul n (f a)
    rw [int_smul_eq_zsmul, int_smul_eq_zsmul]
    exact f.map_zsmul n a
private def PeriodTorusHigherHomology.pairSumMap (A : Type*) [AddCommGroup A] [Module ℤ A] :
    (A × A) →ₗ[ℤ] A :=
  intLinearMapOfAddHom
    { toFun ac := ac.1 + ac.2
      map_zero' := add_zero 0
      map_add' ac bd := add_add_add_comm ac.1 bd.1 ac.2 bd.2 }
private def PeriodTorusHigherHomology.negativeFirstMap (A : Type*) [AddCommGroup A] [Module ℤ A] :
    (A × A) →ₗ[ℤ] A :=
  intLinearMapOfAddHom
    { toFun ac := -ac.1
      map_zero' := neg_zero
      map_add' ac bd := neg_add ac.1 bd.1 }
@[simp]
private theorem PeriodTorusHigherHomology.pairSumMap_apply (A : Type*) [AddCommGroup A] [Module ℤ A]
    (ac : A × A) : pairSumMap A ac = ac.1 + ac.2 :=
  rfl
private theorem PeriodTorusHigherHomology.circleBoundary_sum_eq_zero {A : Type*} [AddCommGroup A]
    [Module ℤ A] {B : Type*} [AddCommGroup B] [Module ℤ B] (δ : B →ₗ[ℤ] (A × A))
    (hrange : LinearMap.range δ = LinearMap.ker (pairSumMap A)) (b : B) : (δ b).1 + (δ b).2 = 0 :=
  by
  have hb : δ b ∈ LinearMap.range δ := ⟨b, rfl⟩
  rw [hrange] at hb
  exact hb
private theorem
    PeriodTorusHigherHomology.circleBoundary_negativeFirst_ker {A : Type*} [AddCommGroup A]
    [Module ℤ A] {B : Type*} [AddCommGroup B] [Module ℤ B] (δ : B →ₗ[ℤ] (A × A))
    (hrange : LinearMap.range δ = LinearMap.ker (pairSumMap A)) :
    LinearMap.ker ((negativeFirstMap A).comp δ) = LinearMap.ker δ := by
  ext b
  change -(δ b).1 = 0 ↔ δ b = 0
  constructor
  · intro hb
    have hfst : (δ b).1 = 0 := neg_eq_zero.mp hb
    have hsnd := circleBoundary_sum_eq_zero δ hrange b
    rw [hfst, zero_add] at hsnd
    exact Prod.ext hfst hsnd
  · intro hb
    rw [hb]
    exact neg_zero
private theorem PeriodTorusHigherHomology.circleBoundary_negativeFirst_surjective {A : Type*}
    [AddCommGroup A] [Module ℤ A] {B : Type*} [AddCommGroup B] [Module ℤ B] (δ : B →ₗ[ℤ] (A × A))
    (hrange : LinearMap.range δ = LinearMap.ker (pairSumMap A)) :
    Function.Surjective ((negativeFirstMap A).comp δ) := by
  intro a
  have ha : (-a, a) ∈ LinearMap.ker (pairSumMap A) := neg_add_cancel a
  rw [← hrange] at ha
  obtain ⟨b, hb⟩ := ha
  refine ⟨b, ?_⟩
  change -(δ b).1 = a
  rw [hb]
  exact neg_neg a
private def
    PeriodTorusHigherHomology.circleSplitExactEquiv {A : Type*} [AddCommGroup A] [Module ℤ A]
    {B P : Type*} [AddCommGroup B] [AddCommGroup P] [Module ℤ B] [Module ℤ P] (i : P →ₗ[ℤ] B)
    (p : B →ₗ[ℤ] P) (δ : B →ₗ[ℤ] (A × A)) (hpi : p.comp i = LinearMap.id)
    (hker : LinearMap.range i = LinearMap.ker δ)
    (hrange : LinearMap.range δ = LinearMap.ker (pairSumMap A)) : B ≃ₗ[ℤ] (P × A) :=
  splitExactEquiv i p ((negativeFirstMap A).comp δ) hpi
    (hker.trans (circleBoundary_negativeFirst_ker δ hrange).symm)
    (circleBoundary_negativeFirst_surjective δ hrange)
@[simp]
private theorem PeriodTorusHigherHomology.circleSplitExactEquiv_apply_inclusion {A : Type*}
    [AddCommGroup A] [Module ℤ A] {B P : Type*} [AddCommGroup B] [AddCommGroup P] [Module ℤ B]
    [Module ℤ P] (i : P →ₗ[ℤ] B) (p : B →ₗ[ℤ] P) (δ : B →ₗ[ℤ] (A × A))
    (hpi : p.comp i = LinearMap.id) (hker : LinearMap.range i = LinearMap.ker δ)
    (hrange : LinearMap.range δ = LinearMap.ker (pairSumMap A)) (a : P) :
    circleSplitExactEquiv i p δ hpi hker hrange (i a) = (a, 0) :=
  splitExactEquiv_apply_inclusion i p ((negativeFirstMap A).comp δ) hpi
    (hker.trans (circleBoundary_negativeFirst_ker δ hrange).symm)
    (circleBoundary_negativeFirst_surjective δ hrange) a
private def
    PeriodTorusHigherHomology.sumInlMap (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    C(X, X ⊕ Y) :=
  ⟨Sum.inl, continuous_inl⟩
private def
    PeriodTorusHigherHomology.sumInrMap (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    C(Y, X ⊕ Y) :=
  ⟨Sum.inr, continuous_inr⟩
private def
    PeriodTorusHigherHomology.sumElimMap {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Z)) (g : C(Y, Z)) : C(X ⊕ Y, Z) :=
  ⟨Sum.elim f g, f.continuous.sumElim g.continuous⟩
private theorem
    PeriodTorusHigherHomology.singularSimplex_sum_split (X Y : Type) [TopologicalSpace X]
    [TopologicalSpace Y] (n : ℕ) (σ : FirstHurewicz.SingularSimplex (X ⊕ Y) n) :
    (∃ τ : FirstHurewicz.SingularSimplex X n, σ = (sumInlMap X Y).comp τ) ∨
      (∃ τ : FirstHurewicz.SingularSimplex Y n, σ = (sumInrMap X Y).comp τ) := by
  rcases Sum.isConnected_iff.mp (isConnected_range σ.continuous) with ⟨s, _, hs⟩ | ⟨s, _, hs⟩
  · have hr : Set.range σ ⊆ Set.range (Sum.inl : X → X ⊕ Y) :=
      hs.trans_subset (Set.image_subset_range _ _)
    obtain ⟨g, hg⟩ := Set.range_subset_range_iff_exists_comp.mp hr
    have hc : Continuous g := Topology.IsEmbedding.inl.continuous_iff.mpr (hg ▸ σ.continuous)
    exact Or.inl ⟨⟨g, hc⟩, ContinuousMap.ext (congrFun hg)⟩
  · have hr : Set.range σ ⊆ Set.range (Sum.inr : Y → X ⊕ Y) :=
      hs.trans_subset (Set.image_subset_range _ _)
    obtain ⟨g, hg⟩ := Set.range_subset_range_iff_exists_comp.mp hr
    have hc : Continuous g := Topology.IsEmbedding.inr.continuous_iff.mpr (hg ▸ σ.continuous)
    exact Or.inr ⟨⟨g, hc⟩, ContinuousMap.ext (congrFun hg)⟩
private def
    PeriodTorusHigherHomology.sumSimplexMap (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) :
    FirstHurewicz.SingularSimplex X n ⊕ FirstHurewicz.SingularSimplex Y n →
      FirstHurewicz.SingularSimplex (X ⊕ Y) n :=
  Sum.elim ((sumInlMap X Y).comp) ((sumInrMap X Y).comp)
private theorem PeriodTorusHigherHomology.sumSimplexMap_injective (X Y : Type) [TopologicalSpace X]
    [TopologicalSpace Y] (n : ℕ) : Function.Injective (sumSimplexMap X Y n) := by
  classical
  let z : SimplexSet ℝ (Fin (n + 1)) := Classical.choice inferInstance
  intro σ τ h
  cases σ with
  | inl σ =>
    cases τ with
    | inl τ =>
      congr 1
      exact ContinuousMap.ext fun t => Sum.inl.inj (congrArg (fun f => f t) h)
    | inr τ => exact False.elim (Sum.inl_ne_inr (congrArg (fun f => f z) h))
  | inr σ =>
    cases τ with
    | inl τ => exact False.elim (Sum.inr_ne_inl (congrArg (fun f => f z) h))
    | inr τ =>
      congr 1
      exact ContinuousMap.ext fun t => Sum.inr.inj (congrArg (fun f => f t) h)
private theorem PeriodTorusHigherHomology.sumSimplexMap_surjective (X Y : Type) [TopologicalSpace X]
    [TopologicalSpace Y] (n : ℕ) : Function.Surjective (sumSimplexMap X Y n) := by
  intro σ
  rcases singularSimplex_sum_split X Y n σ with ⟨τ, hτ⟩ | ⟨τ, hτ⟩
  · exact ⟨Sum.inl τ, hτ.symm⟩
  · exact ⟨Sum.inr τ, hτ.symm⟩
private def PeriodTorusHigherHomology.sumSimplexEquiv (X Y : Type) [TopologicalSpace X]
    [TopologicalSpace Y] (n : ℕ) :
    FirstHurewicz.SingularSimplex X n ⊕ FirstHurewicz.SingularSimplex Y n ≃
      FirstHurewicz.SingularSimplex (X ⊕ Y) n :=
  Equiv.ofBijective (sumSimplexMap X Y n)
    ⟨sumSimplexMap_injective X Y n, sumSimplexMap_surjective X Y n⟩
@[simp]
private theorem PeriodTorusHigherHomology.sumSimplexEquiv_symm_inl (X Y : Type) [TopologicalSpace X]
    [TopologicalSpace Y] (n : ℕ) (σ : FirstHurewicz.SingularSimplex X n) :
    (sumSimplexEquiv X Y n).symm ((sumInlMap X Y).comp σ) = Sum.inl σ :=
  (sumSimplexEquiv X Y n).symm_apply_apply (Sum.inl σ)
@[simp]
private theorem PeriodTorusHigherHomology.sumSimplexEquiv_symm_inr (X Y : Type) [TopologicalSpace X]
    [TopologicalSpace Y] (n : ℕ) (σ : FirstHurewicz.SingularSimplex Y n) :
    (sumSimplexEquiv X Y n).symm ((sumInrMap X Y).comp σ) = Sum.inr σ :=
  (sumSimplexEquiv X Y n).symm_apply_apply (Sum.inr σ)
private def PeriodTorusHigherHomology.sumChainComplexMap (X Y : Type) [TopologicalSpace X]
    [TopologicalSpace Y] :
    FirstHurewicz.singularComplex X ⊞ FirstHurewicz.singularComplex Y ⟶
      FirstHurewicz.singularComplex (X ⊕ Y) :=
  CategoryTheory.Limits.biprod.desc (FirstHurewicz.singularChainMap (sumInlMap X Y))
    (FirstHurewicz.singularChainMap (sumInrMap X Y))
private def PeriodTorusHigherHomology.sumChainInverseDegree_mo1973_4506 (X Y : Type)
    [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) :
    FirstHurewicz.Chains (X ⊕ Y) n →ₗ[ℤ]
      (FirstHurewicz.singularComplex X ⊞ FirstHurewicz.singularComplex Y).X n :=
  FirstHurewicz.chainLift (X ⊕ Y) n fun σ =>
    Sum.elim
      (fun τ =>
        (CategoryTheory.Limits.biprod.inl :
                FirstHurewicz.singularComplex X ⟶
                  FirstHurewicz.singularComplex X ⊞ FirstHurewicz.singularComplex Y).f
            n |>.hom
          (FirstHurewicz.simplexChain X n τ))
      (fun τ =>
        (CategoryTheory.Limits.biprod.inr :
                FirstHurewicz.singularComplex Y ⟶
                  FirstHurewicz.singularComplex X ⊞ FirstHurewicz.singularComplex Y).f
            n |>.hom
          (FirstHurewicz.simplexChain Y n τ))
      ((sumSimplexEquiv X Y n).symm σ)
private theorem PeriodTorusHigherHomology.sumChainInverseDegree_inl_mo1973_4507 (X Y : Type)
    [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) (σ : FirstHurewicz.SingularSimplex X n) :
    sumChainInverseDegree_mo1973_4506 X Y n
        (FirstHurewicz.simplexChain (X ⊕ Y) n ((sumInlMap X Y).comp σ)) =
      ((CategoryTheory.Limits.biprod.inl :
                FirstHurewicz.singularComplex X ⟶
                  FirstHurewicz.singularComplex X ⊞ FirstHurewicz.singularComplex Y).f
            n).hom
        (FirstHurewicz.simplexChain X n σ) := by
  simp only [sumChainInverseDegree_mo1973_4506, FirstHurewicz.chainLift_simplex,
    sumSimplexEquiv_symm_inl, Sum.elim_inl]
private theorem PeriodTorusHigherHomology.sumChainInverseDegree_inr_mo1973_4508 (X Y : Type)
    [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) (σ : FirstHurewicz.SingularSimplex Y n) :
    sumChainInverseDegree_mo1973_4506 X Y n
        (FirstHurewicz.simplexChain (X ⊕ Y) n ((sumInrMap X Y).comp σ)) =
      ((CategoryTheory.Limits.biprod.inr :
                FirstHurewicz.singularComplex Y ⟶
                  FirstHurewicz.singularComplex X ⊞ FirstHurewicz.singularComplex Y).f
            n).hom
        (FirstHurewicz.simplexChain Y n σ) := by
  simp only [sumChainInverseDegree_mo1973_4506, FirstHurewicz.chainLift_simplex,
    sumSimplexEquiv_symm_inr, Sum.elim_inr]
private theorem PeriodTorusHigherHomology.sumChainComplexMap_comp_inverse_mo1973_4509 (X Y : Type)
    [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) :
    (sumChainComplexMap X Y).f n ≫ ModuleCat.ofHom (sumChainInverseDegree_mo1973_4506 X Y n) =
      𝟙 ((FirstHurewicz.singularComplex X ⊞ FirstHurewicz.singularComplex Y).X n) := by
  apply HomologicalComplex.biprodX_ext_from
  · calc
      _ =
          ((CategoryTheory.Limits.biprod.inl :
                    FirstHurewicz.singularComplex X ⟶
                      FirstHurewicz.singularComplex X ⊞ FirstHurewicz.singularComplex Y).f
                n ≫
              (sumChainComplexMap X Y).f n) ≫
            ModuleCat.ofHom (sumChainInverseDegree_mo1973_4506 X Y n) :=
        (CategoryTheory.Category.assoc _ _ _).symm
      _ =
          (FirstHurewicz.singularChainMap (sumInlMap X Y)).f n ≫
            ModuleCat.ofHom (sumChainInverseDegree_mo1973_4506 X Y n) :=
        (congrArg
          (fun f : FirstHurewicz.Chains X n ⟶ FirstHurewicz.Chains (X ⊕ Y) n =>
            f ≫ ModuleCat.ofHom (sumChainInverseDegree_mo1973_4506 X Y n))
          (HomologicalComplex.biprod_inl_desc_f (FirstHurewicz.singularChainMap (sumInlMap X Y))
            (FirstHurewicz.singularChainMap (sumInrMap X Y)) n))
      _ = _ := by
        apply ModuleCat.hom_ext
        apply FirstHurewicz.chainMap_ext X n
        intro σ
        change
          sumChainInverseDegree_mo1973_4506 X Y n
              (FirstHurewicz.inducedChain (sumInlMap X Y) n (FirstHurewicz.simplexChain X n σ)) =
            _
        rw [FirstHurewicz.inducedChain_simplex, sumChainInverseDegree_inl_mo1973_4507,
          CategoryTheory.Category.comp_id]
  · calc
      _ =
          ((CategoryTheory.Limits.biprod.inr :
                    FirstHurewicz.singularComplex Y ⟶
                      FirstHurewicz.singularComplex X ⊞ FirstHurewicz.singularComplex Y).f
                n ≫
              (sumChainComplexMap X Y).f n) ≫
            ModuleCat.ofHom (sumChainInverseDegree_mo1973_4506 X Y n) :=
        (CategoryTheory.Category.assoc _ _ _).symm
      _ =
          (FirstHurewicz.singularChainMap (sumInrMap X Y)).f n ≫
            ModuleCat.ofHom (sumChainInverseDegree_mo1973_4506 X Y n) :=
        (congrArg
          (fun f : FirstHurewicz.Chains Y n ⟶ FirstHurewicz.Chains (X ⊕ Y) n =>
            f ≫ ModuleCat.ofHom (sumChainInverseDegree_mo1973_4506 X Y n))
          (HomologicalComplex.biprod_inr_desc_f (FirstHurewicz.singularChainMap (sumInlMap X Y))
            (FirstHurewicz.singularChainMap (sumInrMap X Y)) n))
      _ = _ := by
        apply ModuleCat.hom_ext
        apply FirstHurewicz.chainMap_ext Y n
        intro σ
        change
          sumChainInverseDegree_mo1973_4506 X Y n
              (FirstHurewicz.inducedChain (sumInrMap X Y) n (FirstHurewicz.simplexChain Y n σ)) =
            _
        rw [FirstHurewicz.inducedChain_simplex, sumChainInverseDegree_inr_mo1973_4508,
          CategoryTheory.Category.comp_id]
private theorem PeriodTorusHigherHomology.sumChainInverse_comp_map_mo1973_4510 (X Y : Type)
    [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) :
    ModuleCat.ofHom (sumChainInverseDegree_mo1973_4506 X Y n) ≫ (sumChainComplexMap X Y).f n =
      𝟙 (FirstHurewicz.Chains (X ⊕ Y) n) := by
  apply ModuleCat.hom_ext
  apply FirstHurewicz.chainMap_ext (X ⊕ Y) n
  intro σ
  rcases singularSimplex_sum_split X Y n σ with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
  · change
      ((sumChainComplexMap X Y).f n).hom
          (sumChainInverseDegree_mo1973_4506 X Y n
            (FirstHurewicz.simplexChain (X ⊕ Y) n ((sumInlMap X Y).comp τ))) =
        _
    rw [sumChainInverseDegree_inl_mo1973_4507]
    exact
      (congrArg (fun f => f.hom (FirstHurewicz.simplexChain X n τ))
            (HomologicalComplex.biprod_inl_desc_f (FirstHurewicz.singularChainMap (sumInlMap X Y))
              (FirstHurewicz.singularChainMap (sumInrMap X Y)) n)).trans
        (FirstHurewicz.inducedChain_simplex (sumInlMap X Y) n τ)
  · change
      ((sumChainComplexMap X Y).f n).hom
          (sumChainInverseDegree_mo1973_4506 X Y n
            (FirstHurewicz.simplexChain (X ⊕ Y) n ((sumInrMap X Y).comp τ))) =
        _
    rw [sumChainInverseDegree_inr_mo1973_4508]
    exact
      (congrArg (fun f => f.hom (FirstHurewicz.simplexChain Y n τ))
            (HomologicalComplex.biprod_inr_desc_f (FirstHurewicz.singularChainMap (sumInlMap X Y))
              (FirstHurewicz.singularChainMap (sumInrMap X Y)) n)).trans
        (FirstHurewicz.inducedChain_simplex (sumInrMap X Y) n τ)
private theorem PeriodTorusHigherHomology.sumChainComplexMap_component_isIso_mo1973_4511
    (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) :
    CategoryTheory.IsIso ((sumChainComplexMap X Y).f n) :=
  ⟨⟨ModuleCat.ofHom (sumChainInverseDegree_mo1973_4506 X Y n),
      sumChainComplexMap_comp_inverse_mo1973_4509 X Y n,
      sumChainInverse_comp_map_mo1973_4510 X Y n⟩⟩
private def PeriodTorusHigherHomology.sumChainComplexIso (X Y : Type) [TopologicalSpace X]
    [TopologicalSpace Y] :
    FirstHurewicz.singularComplex X ⊞ FirstHurewicz.singularComplex Y ≅
      FirstHurewicz.singularComplex (X ⊕ Y) := by
  letI (n : ℕ) : CategoryTheory.IsIso ((sumChainComplexMap X Y).f n) :=
    sumChainComplexMap_component_isIso_mo1973_4511 X Y n
  letI : CategoryTheory.IsIso (sumChainComplexMap X Y) :=
    HomologicalComplex.Hom.isIso_of_components (sumChainComplexMap X Y)
  exact CategoryTheory.asIso (sumChainComplexMap X Y)
private def PeriodTorusHigherHomology.sumHomologyEquiv (X Y : Type) [TopologicalSpace X]
    [TopologicalSpace Y] (n : ℕ) :
    SingularMayerVietoris.SingularHomology (X ⊕ Y) n ≃ₗ[ℤ]
      (SingularMayerVietoris.SingularHomology X n × SingularMayerVietoris.SingularHomology Y n) :=
  ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).mapIso
        (sumChainComplexIso X Y)).symm.toLinearEquiv.trans
    (SingularMayerVietoris.homologyBiprodEquiv (FirstHurewicz.singularComplex X)
      (FirstHurewicz.singularComplex Y) n)
private theorem
    PeriodTorusHigherHomology.sumHomologyEquiv_symm_apply (X Y : Type) [TopologicalSpace X]
    [TopologicalSpace Y] (n : ℕ)
    (a :
      SingularMayerVietoris.SingularHomology X n × SingularMayerVietoris.SingularHomology Y n) :
    (sumHomologyEquiv X Y n).symm a =
      SingularMayerVietoris.singularHomologyMap (sumInlMap X Y) n a.1 +
        SingularMayerVietoris.singularHomologyMap (sumInrMap X Y) n a.2 := by
  change
    (HomologicalComplex.homologyMap (sumChainComplexMap X Y) n).hom
        ((SingularMayerVietoris.homologyBiprodEquiv (FirstHurewicz.singularComplex X)
              (FirstHurewicz.singularComplex Y) n).symm
          a) =
      _
  exact
    SingularMayerVietoris.homologyBiprodEquiv_desc n
      (FirstHurewicz.singularChainMap (sumInlMap X Y))
      (FirstHurewicz.singularChainMap (sumInrMap X Y)) a
@[simp]
private theorem PeriodTorusHigherHomology.sumHomologyEquiv_inl (X Y : Type) [TopologicalSpace X]
    [TopologicalSpace Y] (n : ℕ) (a : SingularMayerVietoris.SingularHomology X n) :
    sumHomologyEquiv X Y n (SingularMayerVietoris.singularHomologyMap (sumInlMap X Y) n a) =
      (a, 0) := by
  apply (sumHomologyEquiv X Y n).symm.injective
  rw [LinearEquiv.symm_apply_apply, sumHomologyEquiv_symm_apply, map_zero, add_zero]
@[simp]
private theorem PeriodTorusHigherHomology.sumHomologyEquiv_inr (X Y : Type) [TopologicalSpace X]
    [TopologicalSpace Y] (n : ℕ) (a : SingularMayerVietoris.SingularHomology Y n) :
    sumHomologyEquiv X Y n (SingularMayerVietoris.singularHomologyMap (sumInrMap X Y) n a) =
      (0, a) := by
  apply (sumHomologyEquiv X Y n).symm.injective
  rw [LinearEquiv.symm_apply_apply, sumHomologyEquiv_symm_apply, map_zero, zero_add]
private theorem PeriodTorusHigherHomology.sumElim_homology_inl_mo1973_4520 {X : Type} {Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {Z : Type} [TopologicalSpace Z] (f : C(X, Z))
    (g : C(Y, Z)) (n : ℕ) (a : SingularMayerVietoris.SingularHomology X n) :
    SingularMayerVietoris.singularHomologyMap (sumElimMap f g) n
        (SingularMayerVietoris.singularHomologyMap (sumInlMap X Y) n a) =
      SingularMayerVietoris.singularHomologyMap f n a := by
  have h :=
    ((AlgebraicTopology.singularHomologyFunctor.{0}
      (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map_comp
      (TopCat.ofHom (sumInlMap X Y)) (TopCat.ofHom (sumElimMap f g))
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) a).symm
private theorem PeriodTorusHigherHomology.sumElim_homology_inr_mo1973_4521 {X : Type} {Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {Z : Type} [TopologicalSpace Z] (f : C(X, Z))
    (g : C(Y, Z)) (n : ℕ) (a : SingularMayerVietoris.SingularHomology Y n) :
    SingularMayerVietoris.singularHomologyMap (sumElimMap f g) n
        (SingularMayerVietoris.singularHomologyMap (sumInrMap X Y) n a) =
      SingularMayerVietoris.singularHomologyMap g n a := by
  have h :=
    ((AlgebraicTopology.singularHomologyFunctor.{0}
      (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map_comp
      (TopCat.ofHom (sumInrMap X Y)) (TopCat.ofHom (sumElimMap f g))
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) a).symm
private theorem PeriodTorusHigherHomology.disjointHomology_id_apply_mo1973_4522 {X : Type}
    [TopologicalSpace X] (n : ℕ) (a : SingularMayerVietoris.SingularHomology X n) :
    SingularMayerVietoris.singularHomologyMap (ContinuousMap.id X) n a = a := by
  have h :=
    ((AlgebraicTopology.singularHomologyFunctor.{0}
      (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map_id
      (TopCat.of X)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) a
private theorem PeriodTorusHigherHomology.sumHomologyEquiv_sumElim_symm {X : Type} {Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {Z : Type} [TopologicalSpace Z] (f : C(X, Z))
    (g : C(Y, Z)) (n : ℕ)
    (a :
      SingularMayerVietoris.SingularHomology X n × SingularMayerVietoris.SingularHomology Y n) :
    SingularMayerVietoris.singularHomologyMap (sumElimMap f g) n
        ((sumHomologyEquiv X Y n).symm a) =
      SingularMayerVietoris.singularHomologyMap f n a.1 +
        SingularMayerVietoris.singularHomologyMap g n a.2 := by
  rw [sumHomologyEquiv_symm_apply, map_add, sumElim_homology_inl_mo1973_4520,
    sumElim_homology_inr_mo1973_4521]
private theorem PeriodTorusHigherHomology.sumHomologyEquiv_sumElim {X : Type} {Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {Z : Type} [TopologicalSpace Z] (f : C(X, Z))
    (g : C(Y, Z)) (n : ℕ) (a : SingularMayerVietoris.SingularHomology (X ⊕ Y) n) :
    SingularMayerVietoris.singularHomologyMap (sumElimMap f g) n a =
      SingularMayerVietoris.singularHomologyMap f n (sumHomologyEquiv X Y n a).1 +
        SingularMayerVietoris.singularHomologyMap g n (sumHomologyEquiv X Y n a).2 := by
  have h := sumHomologyEquiv_sumElim_symm f g n (sumHomologyEquiv X Y n a)
  rwa [LinearEquiv.symm_apply_apply] at h
private theorem
    PeriodTorusHigherHomology.sumHomologyEquiv_fold {X : Type} [TopologicalSpace X] (n : ℕ)
    (a : SingularMayerVietoris.SingularHomology (X ⊕ X) n) :
    SingularMayerVietoris.singularHomologyMap
        (sumElimMap (ContinuousMap.id X) (ContinuousMap.id X)) n a =
      (sumHomologyEquiv X X n a).1 + (sumHomologyEquiv X X n a).2 := by
  rw [sumHomologyEquiv_sumElim, disjointHomology_id_apply_mo1973_4522,
    disjointHomology_id_apply_mo1973_4522]
private theorem
    PeriodTorusHigherHomology.CircleTopology.intervalContractible (a b : ℝ) (hab : a < b) :
    ContractibleSpace (Set.Ioo a b) :=
  (convex_Ioo a b).contractibleSpace ⟨(a + b) / 2, by constructor <;> linarith⟩
private def
    PeriodTorusHigherHomology.CircleTopology.puncturedIntervalInl (t : Set.Ioo (0 : ℝ) (1 / 2)) :
    { s : Set.Ioo (0 : ℝ) 1 // (s : ℝ) ≠ 1 / 2 } :=
  ⟨⟨t, t.property.1, t.property.2.trans (by norm_num)⟩, ne_of_lt t.property.2⟩
private def
    PeriodTorusHigherHomology.CircleTopology.puncturedIntervalInr (t : Set.Ioo (1 / 2 : ℝ) 1) :
    { s : Set.Ioo (0 : ℝ) 1 // (s : ℝ) ≠ 1 / 2 } :=
  ⟨⟨t, (by norm_num : (0 : ℝ) < 1 / 2).trans t.property.1, t.property.2⟩, ne_of_gt t.property.1⟩
private theorem PeriodTorusHigherHomology.CircleTopology.puncturedIntervalInl_continuous :
    Continuous puncturedIntervalInl :=
  (continuous_subtype_val.subtype_mk _).subtype_mk _
private theorem PeriodTorusHigherHomology.CircleTopology.puncturedIntervalInr_continuous :
    Continuous puncturedIntervalInr :=
  (continuous_subtype_val.subtype_mk _).subtype_mk _
private theorem PeriodTorusHigherHomology.CircleTopology.puncturedIntervalInl_isOpenMap :
    IsOpenMap puncturedIntervalInl :=
  (isOpen_Ioo.isOpenMap_subtype_val.subtype_mk _).subtype_mk _
private theorem PeriodTorusHigherHomology.CircleTopology.puncturedIntervalInr_isOpenMap :
    IsOpenMap puncturedIntervalInr :=
  (isOpen_Ioo.isOpenMap_subtype_val.subtype_mk _).subtype_mk _
private def PeriodTorusHigherHomology.CircleTopology.puncturedIntervalSumEquiv_mo1973_4536 :
    (Set.Ioo (0 : ℝ) (1 / 2) ⊕ Set.Ioo (1 / 2 : ℝ) 1) ≃
      { t : Set.Ioo (0 : ℝ) 1 // (t : ℝ) ≠ 1 / 2 } :=
  Equiv.ofBijective (Sum.elim puncturedIntervalInl puncturedIntervalInr)
    (by
      constructor
      · intro s t h
        have hcoord :=
          congrArg (fun u : { t : Set.Ioo (0 : ℝ) 1 // (t : ℝ) ≠ 1 / 2 } => (u.val : ℝ)) h
        rcases s with s | s <;> rcases t with t | t
        · exact congrArg Sum.inl (Subtype.ext hcoord)
        · change (s : ℝ) = (t : ℝ) at hcoord
          linarith [s.property.2, t.property.1]
        · change (s : ℝ) = (t : ℝ) at hcoord
          linarith [s.property.1, t.property.2]
        · exact congrArg Sum.inr (Subtype.ext hcoord)
      · intro t
        rcases lt_or_gt_of_ne t.property with ht | ht
        · exact ⟨Sum.inl ⟨t.val, t.val.property.1, ht⟩, rfl⟩
        · exact ⟨Sum.inr ⟨t.val, ht, t.val.property.2⟩, rfl⟩)
private def PeriodTorusHigherHomology.CircleTopology.puncturedIntervalHomeomorph :
    { t : Set.Ioo (0 : ℝ) 1 // (t : ℝ) ≠ 1 / 2 } ≃ₜ
      (Set.Ioo (0 : ℝ) (1 / 2) ⊕ Set.Ioo (1 / 2 : ℝ) 1) :=
  (puncturedIntervalSumEquiv_mo1973_4536.toHomeomorphOfContinuousOpen
      (puncturedIntervalInl_continuous.sumElim puncturedIntervalInr_continuous)
      (puncturedIntervalInl_isOpenMap.sumElim puncturedIntervalInr_isOpenMap)).symm
abbrev PeriodTorusHigherHomology.CircleTopology.Circle :=
  AddCircle (1 : ℝ)
private def PeriodTorusHigherHomology.CircleTopology.halfPoint :
    PeriodTorusHigherHomology.CircleTopology.Circle :=
  ((1 / 2 : ℝ) : PeriodTorusHigherHomology.CircleTopology.Circle)
private theorem PeriodTorusHigherHomology.CircleTopology.halfPoint_ne_zero : halfPoint ≠ 0 := by
  intro h
  have he :=
    (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ)) (a := (1 / 2 : ℝ)) (by norm_num)).mp h
  norm_num at he
private def PeriodTorusHigherHomology.CircleTopology.arcU :
    Set PeriodTorusHigherHomology.CircleTopology.Circle :=
  ({0} : Set PeriodTorusHigherHomology.CircleTopology.Circle)ᶜ
private def PeriodTorusHigherHomology.CircleTopology.arcV :
    Set PeriodTorusHigherHomology.CircleTopology.Circle :=
  ({ halfPoint } : Set PeriodTorusHigherHomology.CircleTopology.Circle)ᶜ
@[simp]
private theorem PeriodTorusHigherHomology.CircleTopology.mem_arcU
    (x : PeriodTorusHigherHomology.CircleTopology.Circle) : x ∈ arcU ↔ x ≠ 0 :=
  Iff.rfl
@[simp]
private theorem PeriodTorusHigherHomology.CircleTopology.mem_arcV
    (x : PeriodTorusHigherHomology.CircleTopology.Circle) : x ∈ arcV ↔ x ≠ halfPoint :=
  Iff.rfl
private theorem PeriodTorusHigherHomology.CircleTopology.arcU_open : IsOpen arcU :=
  isOpen_compl_singleton
private theorem PeriodTorusHigherHomology.CircleTopology.arcV_open : IsOpen arcV :=
  isOpen_compl_singleton
private theorem PeriodTorusHigherHomology.CircleTopology.arc_cover : arcU ∪ arcV = Set.univ := by
  ext x
  simp only [Set.mem_union, mem_arcU, mem_arcV, Set.mem_univ, iff_true]
  by_cases hx : x = 0
  · right
    rw [hx]
    exact Ne.symm halfPoint_ne_zero
  · exact Or.inl hx
private def PeriodTorusHigherHomology.CircleTopology.puncturedCircleHomeomorph (a : ℝ) :
    ({(a : PeriodTorusHigherHomology.CircleTopology.Circle)}ᶜ :
        Set PeriodTorusHigherHomology.CircleTopology.Circle) ≃ₜ
      Set.Ioo a (a + 1) :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).toHomeomorphSourceTarget.symm
private def PeriodTorusHigherHomology.CircleTopology.arcUHomeomorph : arcU ≃ₜ Set.Ioo (0 : ℝ) 1 :=
  (puncturedCircleHomeomorph 0).trans (Homeomorph.setCongr (by simp))
private def PeriodTorusHigherHomology.CircleTopology.arcVHomeomorph :
    arcV ≃ₜ Set.Ioo (1 / 2 : ℝ) (3 / 2) :=
  (puncturedCircleHomeomorph (1 / 2)).trans (Homeomorph.setCongr (by norm_num))
@[simp]
private theorem PeriodTorusHigherHomology.CircleTopology.arcUHomeomorph_coe (x : arcU) :
    (((arcUHomeomorph x : Set.Ioo (0 : ℝ) 1) : ℝ) :
        PeriodTorusHigherHomology.CircleTopology.Circle) =
      (x : PeriodTorusHigherHomology.CircleTopology.Circle) :=
  congrArg Subtype.val (arcUHomeomorph.symm_apply_apply x)
@[simp]
private theorem PeriodTorusHigherHomology.CircleTopology.arcVHomeomorph_coe (x : arcV) :
    (((arcVHomeomorph x : Set.Ioo (1 / 2 : ℝ) (3 / 2)) : ℝ) :
        PeriodTorusHigherHomology.CircleTopology.Circle) =
      (x : PeriodTorusHigherHomology.CircleTopology.Circle) :=
  congrArg Subtype.val (arcVHomeomorph.symm_apply_apply x)
private instance
    PeriodTorusHigherHomology.CircleTopology.arcUContractible : ContractibleSpace arcU := by
  let : ContractibleSpace (Set.Ioo (0 : ℝ) 1) := intervalContractible 0 1 zero_lt_one
  exact arcUHomeomorph.contractibleSpace
private instance
    PeriodTorusHigherHomology.CircleTopology.arcVContractible : ContractibleSpace arcV := by
  let : ContractibleSpace (Set.Ioo (1 / 2 : ℝ) (3 / 2)) :=
    intervalContractible (1 / 2) (3 / 2) (by norm_num)
  exact arcVHomeomorph.contractibleSpace
private instance PeriodTorusHigherHomology.CircleTopology.leftIntervalContractible :
    ContractibleSpace (Set.Ioo (0 : ℝ) (1 / 2)) :=
  intervalContractible 0 (1 / 2) (by norm_num)
private instance PeriodTorusHigherHomology.CircleTopology.rightIntervalContractible :
    ContractibleSpace (Set.Ioo (1 / 2 : ℝ) 1) :=
  intervalContractible (1 / 2) 1 (by norm_num)
private def PeriodTorusHigherHomology.CircleTopology.intersectionSubtypeHomeomorph {T : Type*}
    [TopologicalSpace T] (U V : Set T) : ↥(U ∩ V) ≃ₜ { x : U // (x : T) ∈ V }
    where
  toFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  invFun x := ⟨x.val.val, x.val.property, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
private theorem PeriodTorusHigherHomology.CircleTopology.arcU_mem_arcV_iff (x : arcU) :
    (x : PeriodTorusHigherHomology.CircleTopology.Circle) ∈ arcV ↔
      (arcUHomeomorph x : ℝ) ≠ 1 / 2 := by
  change (x : PeriodTorusHigherHomology.CircleTopology.Circle) ≠ halfPoint ↔ _
  let m : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hm :
    (arcUHomeomorph.symm m : PeriodTorusHigherHomology.CircleTopology.Circle) = halfPoint := rfl
  constructor
  · intro hx ht
    have ht' : arcUHomeomorph x = m := Subtype.ext ht
    have hx' : x = arcUHomeomorph.symm m :=
      (arcUHomeomorph.symm_apply_apply x).symm.trans (congrArg arcUHomeomorph.symm ht')
    exact hx ((congrArg Subtype.val hx').trans hm)
  · intro hx ht
    have hx' : x = arcUHomeomorph.symm m := Subtype.ext (ht.trans hm.symm)
    apply hx
    change (arcUHomeomorph x : ℝ) = (m : ℝ)
    rw [hx', Homeomorph.apply_symm_apply]
private def PeriodTorusHigherHomology.CircleTopology.intersectionPuncturedHomeomorph :
    ↥(arcU ∩ arcV) ≃ₜ { t : Set.Ioo (0 : ℝ) 1 // (t : ℝ) ≠ 1 / 2 } :=
  (intersectionSubtypeHomeomorph arcU arcV).trans (arcUHomeomorph.subtype arcU_mem_arcV_iff)
private def PeriodTorusHigherHomology.CircleTopology.intersectionHomeomorph :
    ↥(arcU ∩ arcV) ≃ₜ (Set.Ioo (0 : ℝ) (1 / 2) ⊕ Set.Ioo (1 / 2 : ℝ) 1) :=
  intersectionPuncturedHomeomorph.trans puncturedIntervalHomeomorph
private def
    PeriodTorusHigherHomology.CircleTopology.contractionPoint (S : Type*) [TopologicalSpace S]
    [ContractibleSpace S] : S :=
  Classical.choose (id_nullhomotopic S)
private theorem PeriodTorusHigherHomology.CircleTopology.contractionPoint_homotopic (S : Type*)
    [TopologicalSpace S] [ContractibleSpace S] :
    (ContinuousMap.const S (contractionPoint S)).Homotopic (ContinuousMap.id S) :=
  (Classical.choose_spec (id_nullhomotopic S)).symm
private def PeriodTorusHigherHomology.CircleTopology.contractibleProdHomotopyEquiv (S X : Type*)
    [TopologicalSpace S] [TopologicalSpace X] [ContractibleSpace S] : (S × X) ≃ₕ X
    where
  toFun := ContinuousMap.snd
  invFun := (ContinuousMap.const X (contractionPoint S)).prodMk (ContinuousMap.id X)
  left_inv := (contractionPoint_homotopic S).prodMap (.refl (ContinuousMap.id X))
  right_inv := .refl (ContinuousMap.id X)
private def PeriodTorusHigherHomology.CircleTopology.sumContinuousMap {A A' B B' : Type*}
    [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace B] [TopologicalSpace B']
    (f : C(A, A')) (g : C(B, B')) : C(A ⊕ B, A' ⊕ B') :=
  ⟨Sum.map f g, f.continuous.sumMap g.continuous⟩
private def
    PeriodTorusHigherHomology.CircleTopology.sumHomotopy {A A' B B' : Type*} [TopologicalSpace A]
    [TopologicalSpace A'] [TopologicalSpace B] [TopologicalSpace B'] {f₀ f₁ : C(A, A')}
    {g₀ g₁ : C(B, B')} (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁) :
    (sumContinuousMap f₀ g₀).Homotopy (sumContinuousMap f₁ g₁)
    where
  toFun := Sum.elim (fun p => Sum.inl (F p)) (fun p => Sum.inr (G p)) ∘ Homeomorph.prodSumDistrib
  continuous_toFun :=
    ((continuous_inl.comp F.continuous).sumElim (continuous_inr.comp G.continuous)).comp
      Homeomorph.prodSumDistrib.continuous
  map_zero_left := by
    intro x
    cases x with
    | inl a => exact congrArg Sum.inl (F.map_zero_left a)
    | inr b => exact congrArg Sum.inr (G.map_zero_left b)
  map_one_left := by
    intro x
    cases x with
    | inl a => exact congrArg Sum.inl (F.map_one_left a)
    | inr b => exact congrArg Sum.inr (G.map_one_left b)
private def PeriodTorusHigherHomology.CircleTopology.sumHomotopyEquiv {A A' B B' : Type*}
    [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace B] [TopologicalSpace B']
    (eA : A ≃ₕ A') (eB : B ≃ₕ B') : (A ⊕ B) ≃ₕ (A' ⊕ B')
    where
  toFun := sumContinuousMap eA.toFun eB.toFun
  invFun := sumContinuousMap eA.invFun eB.invFun
  left_inv := by
    rcases eA.left_inv with ⟨F⟩
    rcases eB.left_inv with ⟨G⟩
    refine ⟨(sumHomotopy F G).cast ?_ ?_⟩
    · ext x
      cases x <;> rfl
    · ext x
      cases x <;> rfl
  right_inv := by
    rcases eA.right_inv with ⟨F⟩
    rcases eB.right_inv with ⟨G⟩
    refine ⟨(sumHomotopy F G).cast ?_ ?_⟩
    · ext x
      cases x <;> rfl
    · ext x
      cases x <;> rfl
private def PeriodTorusHigherHomology.CircleTopology.circleLiftContraction {S : Type*}
    [TopologicalSpace S] (f : C(S, AddCircle (1 : ℝ))) (l : C(S, ℝ))
    (hlift : ∀ s, (l s : AddCircle (1 : ℝ)) = f s) : f.Homotopy (ContinuousMap.const S 0)
    where
  toFun p := (((1 - (p.1 : ℝ)) * l p.2 : ℝ) : AddCircle (1 : ℝ))
  continuous_toFun :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (l.continuous.comp continuous_snd))
  map_zero_left s := by simpa using hlift s
  map_one_left s := by simp
private def PeriodTorusHigherHomology.CircleTopology.circleProductLiftContraction {S X : Type*}
    [TopologicalSpace S] [TopologicalSpace X] (f : C(S, AddCircle (1 : ℝ) × X)) (l : C(S, ℝ))
    (hlift : ∀ s, (l s : AddCircle (1 : ℝ)) = (f s).1) :
    f.Homotopy ⟨fun s => (0, (f s).2), continuous_const.prodMk f.continuous.snd⟩
    where
  toFun p := ((((1 - (p.1 : ℝ)) * l p.2 : ℝ) : AddCircle (1 : ℝ)), (f p.2).2)
  continuous_toFun :=
    ((AddCircle.continuous_mk' (1 : ℝ)).comp
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (l.continuous.comp continuous_snd))).prodMk
      (f.continuous.snd.comp continuous_snd)
  map_zero_left
    s := by
    apply Prod.ext
    · simpa using hlift s
    · rfl
  map_one_left s := by simp
private def PeriodTorusHigherHomology.CircleTopology.productU (X : Type*) :
    Set (PeriodTorusHigherHomology.CircleTopology.Circle × X) :=
  Prod.fst ⁻¹' arcU
private def PeriodTorusHigherHomology.CircleTopology.productV (X : Type*) :
    Set (PeriodTorusHigherHomology.CircleTopology.Circle × X) :=
  Prod.fst ⁻¹' arcV
private theorem
    PeriodTorusHigherHomology.CircleTopology.productU_open (X : Type*) [TopologicalSpace X] :
    IsOpen (productU X) :=
  arcU_open.preimage continuous_fst
private theorem
    PeriodTorusHigherHomology.CircleTopology.productV_open (X : Type*) [TopologicalSpace X] :
    IsOpen (productV X) :=
  arcV_open.preimage continuous_fst
private theorem PeriodTorusHigherHomology.CircleTopology.product_cover (X : Type*) :
    productU X ∪ productV X = Set.univ := by
  change
    Prod.fst ⁻¹' arcU ∪ Prod.fst ⁻¹' arcV =
      (Set.univ : Set (PeriodTorusHigherHomology.CircleTopology.Circle × X))
  rw [← Set.preimage_union, arc_cover, Set.preimage_univ]
private def
    PeriodTorusHigherHomology.CircleTopology.productProjection (X : Type*) [TopologicalSpace X] :
    C(PeriodTorusHigherHomology.CircleTopology.Circle × X, X) :=
  ContinuousMap.snd
private def
    PeriodTorusHigherHomology.CircleTopology.productSection (X : Type*) [TopologicalSpace X] :
    C(X, PeriodTorusHigherHomology.CircleTopology.Circle × X) :=
  (ContinuousMap.const X (0 : PeriodTorusHigherHomology.CircleTopology.Circle)).prodMk
    (ContinuousMap.id X)
@[simp]
private theorem
    PeriodTorusHigherHomology.CircleTopology.productProjection_comp_productSection (X : Type*)
    [TopologicalSpace X] : (productProjection X).comp (productSection X) = ContinuousMap.id X :=
  rfl
private def
    PeriodTorusHigherHomology.CircleTopology.productUInclusion (X : Type*) [TopologicalSpace X] :
    C(productU X, PeriodTorusHigherHomology.CircleTopology.Circle × X) :=
  ⟨Subtype.val, continuous_subtype_val⟩
private def
    PeriodTorusHigherHomology.CircleTopology.productVInclusion (X : Type*) [TopologicalSpace X] :
    C(productV X, PeriodTorusHigherHomology.CircleTopology.Circle × X) :=
  ⟨Subtype.val, continuous_subtype_val⟩
private def PeriodTorusHigherHomology.CircleTopology.productIntersectionToU (X : Type*)
    [TopologicalSpace X] : C(↥(productU X ∩ productV X), productU X) :=
  ⟨fun z => ⟨z.val, z.property.1⟩, continuous_subtype_val.subtype_mk _⟩
private def PeriodTorusHigherHomology.CircleTopology.productIntersectionToV (X : Type*)
    [TopologicalSpace X] : C(↥(productU X ∩ productV X), productV X) :=
  ⟨fun z => ⟨z.val, z.property.2⟩, continuous_subtype_val.subtype_mk _⟩
private def PeriodTorusHigherHomology.CircleTopology.foldMap (X : Type*) [TopologicalSpace X] :
    C(X ⊕ X, X) :=
  ⟨Sum.elim id id, continuous_id.sumElim continuous_id⟩
private def
    PeriodTorusHigherHomology.CircleTopology.productArcHomeomorph (X : Type*) [TopologicalSpace X]
    (S : Set PeriodTorusHigherHomology.CircleTopology.Circle) :
    ↥(Prod.fst ⁻¹' S : Set (PeriodTorusHigherHomology.CircleTopology.Circle × X)) ≃ₜ S × X
    where
  toFun z := (⟨z.val.1, z.property⟩, z.val.2)
  invFun z := ⟨(z.1.val, z.2), z.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _
private def
    PeriodTorusHigherHomology.CircleTopology.productUHomeomorph (X : Type*) [TopologicalSpace X] :
    productU X ≃ₜ arcU × X :=
  productArcHomeomorph X arcU
private def
    PeriodTorusHigherHomology.CircleTopology.productVHomeomorph (X : Type*) [TopologicalSpace X] :
    productV X ≃ₜ arcV × X :=
  productArcHomeomorph X arcV
private def PeriodTorusHigherHomology.CircleTopology.productIntersectionArcHomeomorph (X : Type*)
    [TopologicalSpace X] : ↥(productU X ∩ productV X) ≃ₜ ↥(arcU ∩ arcV) × X :=
  productArcHomeomorph X (arcU ∩ arcV)
private def PeriodTorusHigherHomology.CircleTopology.productIntersectionHomeomorph (X : Type*)
    [TopologicalSpace X] :
    ↥(productU X ∩ productV X) ≃ₜ (Set.Ioo (0 : ℝ) (1 / 2) × X) ⊕ (Set.Ioo (1 / 2 : ℝ) 1 × X) :=
  ((productIntersectionArcHomeomorph X).trans
        (intersectionHomeomorph.prodCongr (Homeomorph.refl X))).trans
    Homeomorph.sumProdDistrib
private def PeriodTorusHigherHomology.CircleTopology.productUHomotopyEquiv (X : Type*)
    [TopologicalSpace X] : productU X ≃ₕ X :=
  (productUHomeomorph X).toHomotopyEquiv.trans (contractibleProdHomotopyEquiv arcU X)
private def PeriodTorusHigherHomology.CircleTopology.productVHomotopyEquiv (X : Type*)
    [TopologicalSpace X] : productV X ≃ₕ X :=
  (productVHomeomorph X).toHomotopyEquiv.trans (contractibleProdHomotopyEquiv arcV X)
private def PeriodTorusHigherHomology.CircleTopology.productIntersectionHomotopyEquiv (X : Type*)
    [TopologicalSpace X] : ↥(productU X ∩ productV X) ≃ₕ X ⊕ X :=
  (productIntersectionHomeomorph X).toHomotopyEquiv.trans
    (sumHomotopyEquiv (contractibleProdHomotopyEquiv (Set.Ioo (0 : ℝ) (1 / 2)) X)
      (contractibleProdHomotopyEquiv (Set.Ioo (1 / 2 : ℝ) 1) X))
@[simp]
private theorem
    PeriodTorusHigherHomology.CircleTopology.productIntersectionHomotopyEquiv_fold (X : Type*)
    [TopologicalSpace X] (z : ↥(productU X ∩ productV X)) :
    foldMap X (productIntersectionHomotopyEquiv X z) = z.val.2 := by
  let c : ↥(arcU ∩ arcV) := ⟨z.val.1, z.property⟩
  change
    Sum.elim id id
        (Sum.map (fun t : Set.Ioo (0 : ℝ) (1 / 2) × X => t.2)
          (fun t : Set.Ioo (1 / 2 : ℝ) 1 × X => t.2)
          (Homeomorph.sumProdDistrib (intersectionHomeomorph c, z.val.2))) =
      z.val.2
  cases h : intersectionHomeomorph c <;> rfl
private theorem PeriodTorusHigherHomology.CircleTopology.productIntersectionToU_fold (X : Type*)
    [TopologicalSpace X] :
    (productUHomotopyEquiv X).toFun.comp (productIntersectionToU X) =
      (foldMap X).comp (productIntersectionHomotopyEquiv X).toFun := by
  apply ContinuousMap.ext
  intro z
  exact (productIntersectionHomotopyEquiv_fold X z).symm
private theorem PeriodTorusHigherHomology.CircleTopology.productIntersectionToV_fold (X : Type*)
    [TopologicalSpace X] :
    (productVHomotopyEquiv X).toFun.comp (productIntersectionToV X) =
      (foldMap X).comp (productIntersectionHomotopyEquiv X).toFun := by
  apply ContinuousMap.ext
  intro z
  exact (productIntersectionHomotopyEquiv_fold X z).symm
private def
    PeriodTorusHigherHomology.CircleTopology.productUCoordinate (X : Type*) [TopologicalSpace X] :
    C(productU X, ℝ) :=
  ⟨fun z => (arcUHomeomorph ((productUHomeomorph X z).1) : ℝ),
    continuous_subtype_val.comp
      (arcUHomeomorph.continuous.comp (productUHomeomorph X).continuous.fst)⟩
private def
    PeriodTorusHigherHomology.CircleTopology.productVCoordinate (X : Type*) [TopologicalSpace X] :
    C(productV X, ℝ) :=
  ⟨fun z => (arcVHomeomorph ((productVHomeomorph X z).1) : ℝ),
    continuous_subtype_val.comp
      (arcVHomeomorph.continuous.comp (productVHomeomorph X).continuous.fst)⟩
@[simp]
private theorem PeriodTorusHigherHomology.CircleTopology.productUCoordinate_coe (X : Type*)
    [TopologicalSpace X] (z : productU X) :
    ((productUCoordinate X z : ℝ) : PeriodTorusHigherHomology.CircleTopology.Circle) = z.val.1 :=
  arcUHomeomorph_coe _
@[simp]
private theorem PeriodTorusHigherHomology.CircleTopology.productVCoordinate_coe (X : Type*)
    [TopologicalSpace X] (z : productV X) :
    ((productVCoordinate X z : ℝ) : PeriodTorusHigherHomology.CircleTopology.Circle) = z.val.1 :=
  arcVHomeomorph_coe _
private def PeriodTorusHigherHomology.CircleTopology.productUInclusionHomotopy (X : Type*)
    [TopologicalSpace X] :
    (productUInclusion X).Homotopy ((productSection X).comp (productUHomotopyEquiv X).toFun) :=
  circleProductLiftContraction (productUInclusion X) (productUCoordinate X)
    (productUCoordinate_coe X)
private def PeriodTorusHigherHomology.CircleTopology.productVInclusionHomotopy (X : Type*)
    [TopologicalSpace X] :
    (productVInclusion X).Homotopy ((productSection X).comp (productVHomotopyEquiv X).toFun) :=
  circleProductLiftContraction (productVInclusion X) (productVCoordinate X)
    (productVCoordinate_coe X)
private def
    PeriodTorusHigherHomology.productArcHomologyEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    (SingularMayerVietoris.SingularHomology (CircleTopology.productU X) n ×
        SingularMayerVietoris.SingularHomology (CircleTopology.productV X) n) ≃ₗ[ℤ]
      (SingularMayerVietoris.SingularHomology X n × SingularMayerVietoris.SingularHomology X n) :=
  ((homotopyEquivHomologyEquiv (CircleTopology.productUHomotopyEquiv X) n).toAddEquiv.prodCongr
      (homotopyEquivHomologyEquiv (CircleTopology.productVHomotopyEquiv X)
          n).toAddEquiv).toIntLinearEquiv
private def
    PeriodTorusHigherHomology.productIntersectionHomologyEquiv (X : Type) [TopologicalSpace X]
    (n : ℕ) :
    SingularMayerVietoris.SingularHomology
        (CircleTopology.productU X ∩ CircleTopology.productV X :
          Set ((PeriodTorusHigherHomology.CircleTopology.Circle) × X))
        n ≃ₗ[ℤ]
      (SingularMayerVietoris.SingularHomology X n × SingularMayerVietoris.SingularHomology X n) :=
  (homotopyEquivHomologyEquiv (CircleTopology.productIntersectionHomotopyEquiv X) n).trans
    (sumHomologyEquiv X X n)
@[simp]
private theorem PeriodTorusHigherHomology.productIntersectionHomologyEquiv_apply (X : Type)
    [TopologicalSpace X] (n : ℕ)
    (a :
      SingularMayerVietoris.SingularHomology
        (CircleTopology.productU X ∩ CircleTopology.productV X :
          Set ((PeriodTorusHigherHomology.CircleTopology.Circle) × X))
        n) :
    productIntersectionHomologyEquiv X n a =
      sumHomologyEquiv X X n
        (SingularMayerVietoris.singularHomologyMap
          (CircleTopology.productIntersectionHomotopyEquiv X).toFun n a) :=
  rfl
private abbrev
    PeriodTorusHigherHomology.circleSectionHomology (X : Type) [TopologicalSpace X] (n : ℕ) :
    SingularMayerVietoris.SingularHomology X n →ₗ[ℤ]
      SingularMayerVietoris.SingularHomology
        ((PeriodTorusHigherHomology.CircleTopology.Circle) × X) n :=
  SingularMayerVietoris.singularHomologyMap (CircleTopology.productSection X) n
private abbrev PeriodTorusHigherHomology.circleProjectionHomology (X : Type) [TopologicalSpace X]
    (n : ℕ) :
    SingularMayerVietoris.SingularHomology ((PeriodTorusHigherHomology.CircleTopology.Circle) × X)
        n →ₗ[ℤ]
      SingularMayerVietoris.SingularHomology X n :=
  SingularMayerVietoris.singularHomologyMap (CircleTopology.productProjection X) n
@[simp]
private theorem PeriodTorusHigherHomology.circleProjection_section (X : Type) [TopologicalSpace X]
    (n : ℕ) : (circleProjectionHomology X n).comp (circleSectionHomology X n) = LinearMap.id := by
  rw [← singularHomologyMap_comp, CircleTopology.productProjection_comp_productSection,
    singularHomologyMap_id]
private theorem PeriodTorusHigherHomology.productUInclusion_homology (X : Type) [TopologicalSpace X]
    (n : ℕ) :
    SingularMayerVietoris.singularHomologyMap (CircleTopology.productUInclusion X) n =
      (circleSectionHomology X n).comp
        (homotopyEquivHomologyEquiv (CircleTopology.productUHomotopyEquiv X) n).toLinearMap := by
  rw [homotopy_homologyMap (CircleTopology.productUInclusionHomotopy X) n,
    singularHomologyMap_comp]
  rfl
private theorem PeriodTorusHigherHomology.productVInclusion_homology (X : Type) [TopologicalSpace X]
    (n : ℕ) :
    SingularMayerVietoris.singularHomologyMap (CircleTopology.productVInclusion X) n =
      (circleSectionHomology X n).comp
        (homotopyEquivHomologyEquiv (CircleTopology.productVHomotopyEquiv X) n).toLinearMap := by
  rw [homotopy_homologyMap (CircleTopology.productVInclusionHomotopy X) n,
    singularHomologyMap_comp]
  rfl
private theorem
    PeriodTorusHigherHomology.productFold_homology (X : Type) [TopologicalSpace X] (n : ℕ)
    (a : SingularMayerVietoris.SingularHomology (X ⊕ X) n) :
    SingularMayerVietoris.singularHomologyMap (CircleTopology.foldMap X) n a =
      (sumHomologyEquiv X X n a).1 + (sumHomologyEquiv X X n a).2 :=
  sumHomologyEquiv_fold n a
private theorem
    PeriodTorusHigherHomology.productIntersectionToU_homology (X : Type) [TopologicalSpace X]
    (n : ℕ)
    (a :
      SingularMayerVietoris.SingularHomology
        (CircleTopology.productU X ∩ CircleTopology.productV X :
          Set ((PeriodTorusHigherHomology.CircleTopology.Circle) × X))
        n) :
    homotopyEquivHomologyEquiv (CircleTopology.productUHomotopyEquiv X) n
        (SingularMayerVietoris.singularHomologyMap (CircleTopology.productIntersectionToU X) n
          a) =
      (productIntersectionHomologyEquiv X n a).1 + (productIntersectionHomologyEquiv X n a).2 := by
  change
    SingularMayerVietoris.singularHomologyMap (CircleTopology.productUHomotopyEquiv X).toFun n
        (SingularMayerVietoris.singularHomologyMap (CircleTopology.productIntersectionToU X) n
          a) =
      _
  rw [← LinearMap.comp_apply, ← singularHomologyMap_comp,
    CircleTopology.productIntersectionToU_fold, singularHomologyMap_comp]
  exact productFold_homology X n _
private theorem
    PeriodTorusHigherHomology.productIntersectionToV_homology (X : Type) [TopologicalSpace X]
    (n : ℕ)
    (a :
      SingularMayerVietoris.SingularHomology
        (CircleTopology.productU X ∩ CircleTopology.productV X :
          Set ((PeriodTorusHigherHomology.CircleTopology.Circle) × X))
        n) :
    homotopyEquivHomologyEquiv (CircleTopology.productVHomotopyEquiv X) n
        (SingularMayerVietoris.singularHomologyMap (CircleTopology.productIntersectionToV X) n
          a) =
      (productIntersectionHomologyEquiv X n a).1 + (productIntersectionHomologyEquiv X n a).2 := by
  change
    SingularMayerVietoris.singularHomologyMap (CircleTopology.productVHomotopyEquiv X).toFun n
        (SingularMayerVietoris.singularHomologyMap (CircleTopology.productIntersectionToV X) n
          a) =
      _
  rw [← LinearMap.comp_apply, ← singularHomologyMap_comp,
    CircleTopology.productIntersectionToV_fold, singularHomologyMap_comp]
  exact productFold_homology X n _
private theorem PeriodTorusHigherHomology.circleProductLeftHomologyMap_apply (X : Type)
    [TopologicalSpace X] (n : ℕ)
    (a :
      SingularMayerVietoris.SingularHomology
        (CircleTopology.productU X ∩ CircleTopology.productV X :
          Set ((PeriodTorusHigherHomology.CircleTopology.Circle) × X))
        n) :
    productArcHomologyEquiv X n
        (SingularMayerVietoris.leftHomologyMap (CircleTopology.productU X)
          (CircleTopology.productV X) n a) =
      ((productIntersectionHomologyEquiv X n a).1 + (productIntersectionHomologyEquiv X n a).2,
        -((productIntersectionHomologyEquiv X n a).1 +
            (productIntersectionHomologyEquiv X n a).2)) := by
  rw [SingularMayerVietoris.leftHomologyMap_apply]
  change
    (homotopyEquivHomologyEquiv (CircleTopology.productUHomotopyEquiv X) n
          (SingularMayerVietoris.singularHomologyMap (CircleTopology.productIntersectionToU X) n
            a),
        homotopyEquivHomologyEquiv (CircleTopology.productVHomotopyEquiv X) n
          (-SingularMayerVietoris.singularHomologyMap (CircleTopology.productIntersectionToV X) n
              a)) =
      _
  rw [map_neg, productIntersectionToU_homology, productIntersectionToV_homology]
private theorem PeriodTorusHigherHomology.circleProductRightHomologyMap_apply (X : Type)
    [TopologicalSpace X] (n : ℕ)
    (a :
      SingularMayerVietoris.SingularHomology (CircleTopology.productU X) n ×
        SingularMayerVietoris.SingularHomology (CircleTopology.productV X) n) :
    SingularMayerVietoris.rightHomologyMap (CircleTopology.productU X) (CircleTopology.productV X)
        n a =
      circleSectionHomology X n
        ((productArcHomologyEquiv X n a).1 + (productArcHomologyEquiv X n a).2) := by
  rw [SingularMayerVietoris.rightHomologyMap_apply]
  change
    SingularMayerVietoris.singularHomologyMap (CircleTopology.productUInclusion X) n a.1 +
        SingularMayerVietoris.singularHomologyMap (CircleTopology.productVInclusion X) n a.2 =
      _
  rw [productUInclusion_homology, productVInclusion_homology]
  exact (map_add (circleSectionHomology X n) _ _).symm
private abbrev
    PeriodTorusHigherHomology.circleMayerVietorisConnecting (X : Type) [TopologicalSpace X]
    (n : ℕ) :
    SingularMayerVietoris.SingularHomology ((PeriodTorusHigherHomology.CircleTopology.Circle) × X)
        (n + 1) →ₗ[ℤ]
      SingularMayerVietoris.SingularHomology
        (CircleTopology.productU X ∩ CircleTopology.productV X :
          Set ((PeriodTorusHigherHomology.CircleTopology.Circle) × X))
        n :=
  SingularMayerVietoris.connectingHomomorphism (CircleTopology.productU X)
    (CircleTopology.productV X) (CircleTopology.productU_open X) (CircleTopology.productV_open X)
    (CircleTopology.product_cover X) n
private def
    PeriodTorusHigherHomology.circleBoundaryCoordinates (X : Type) [TopologicalSpace X] (n : ℕ) :
    SingularMayerVietoris.SingularHomology ((PeriodTorusHigherHomology.CircleTopology.Circle) × X)
        (n + 1) →ₗ[ℤ]
      (SingularMayerVietoris.SingularHomology X n × SingularMayerVietoris.SingularHomology X n) :=
  (productIntersectionHomologyEquiv X n).toLinearMap.comp (circleMayerVietorisConnecting X n)
private theorem
    PeriodTorusHigherHomology.circleBoundaryCoordinates_range (X : Type) [TopologicalSpace X]
    (n : ℕ) :
    LinearMap.range (circleBoundaryCoordinates X n) =
      LinearMap.ker (pairSumMap (SingularMayerVietoris.SingularHomology X n)) := by
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    have hb :
      circleMayerVietorisConnecting X n b ∈ LinearMap.range (circleMayerVietorisConnecting X n) :=
      ⟨b, rfl⟩
    rw [SingularMayerVietoris.exact_at_intersection (CircleTopology.productU X)
        (CircleTopology.productV X) (CircleTopology.productU_open X)
        (CircleTopology.productV_open X) (CircleTopology.product_cover X)] at hb
    have he := congrArg (productArcHomologyEquiv X n) hb
    rw [circleProductLeftHomologyMap_apply, map_zero] at he
    exact congrArg Prod.fst he
  · intro ha
    have ha' : a.1 + a.2 = 0 := ha
    have hleft :
      SingularMayerVietoris.leftHomologyMap (CircleTopology.productU X)
          (CircleTopology.productV X) n ((productIntersectionHomologyEquiv X n).symm a) =
        0 := by
      apply (productArcHomologyEquiv X n).injective
      rw [circleProductLeftHomologyMap_apply, LinearEquiv.apply_symm_apply, map_zero]
      exact Prod.ext ha' (ha' ▸ neg_zero)
    have hi :
      (productIntersectionHomologyEquiv X n).symm a ∈
        LinearMap.range (circleMayerVietorisConnecting X n) := by
      rw [SingularMayerVietoris.exact_at_intersection (CircleTopology.productU X)
          (CircleTopology.productV X) (CircleTopology.productU_open X)
          (CircleTopology.productV_open X) (CircleTopology.product_cover X)]
      exact hleft
    obtain ⟨b, hb⟩ := hi
    refine ⟨b, ?_⟩
    change productIntersectionHomologyEquiv X n (circleMayerVietorisConnecting X n b) = a
    rw [hb, LinearEquiv.apply_symm_apply]
private theorem PeriodTorusHigherHomology.circleProductRightHomologyMap_range (X : Type)
    [TopologicalSpace X] (n : ℕ) :
    LinearMap.range
        (SingularMayerVietoris.rightHomologyMap (CircleTopology.productU X)
          (CircleTopology.productV X) n) =
      LinearMap.range (circleSectionHomology X n) := by
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    exact
      ⟨(productArcHomologyEquiv X n a).1 + (productArcHomologyEquiv X n a).2,
        (circleProductRightHomologyMap_apply X n a).symm⟩
  · rintro ⟨a, rfl⟩
    refine ⟨(productArcHomologyEquiv X n).symm (a, 0), ?_⟩
    rw [circleProductRightHomologyMap_apply, LinearEquiv.apply_symm_apply]
    exact congrArg (circleSectionHomology X n) (add_zero a)
private theorem
    PeriodTorusHigherHomology.circleBoundaryCoordinates_ker (X : Type) [TopologicalSpace X]
    (n : ℕ) :
    LinearMap.range (circleSectionHomology X (n + 1)) =
      LinearMap.ker (circleBoundaryCoordinates X n) := by
  rw [circleBoundaryCoordinates, SingularMayerVietoris.rightTransport_second_ker]
  rw [←
    SingularMayerVietoris.exact_at_ambient (CircleTopology.productU X) (CircleTopology.productV X)
      (CircleTopology.productU_open X) (CircleTopology.productV_open X)
      (CircleTopology.product_cover X)]
  exact (circleProductRightHomologyMap_range X (n + 1)).symm
private def PeriodTorusHigherHomology.circleBoundary (X : Type) [TopologicalSpace X] (n : ℕ) :
    SingularMayerVietoris.SingularHomology ((PeriodTorusHigherHomology.CircleTopology.Circle) × X)
        (n + 1) →ₗ[ℤ]
      SingularMayerVietoris.SingularHomology X n :=
  (negativeFirstMap (SingularMayerVietoris.SingularHomology X n)).comp
    (circleBoundaryCoordinates X n)
@[simp]
private theorem
    PeriodTorusHigherHomology.circleBoundary_apply (X : Type) [TopologicalSpace X] (n : ℕ)
    (a :
      SingularMayerVietoris.SingularHomology
        ((PeriodTorusHigherHomology.CircleTopology.Circle) × X) (n + 1)) :
    circleBoundary X n a = -(circleBoundaryCoordinates X n a).1 :=
  rfl
private theorem PeriodTorusHigherHomology.circleBoundary_surjective (X : Type) [TopologicalSpace X]
    (n : ℕ) : Function.Surjective (circleBoundary X n) :=
  circleBoundary_negativeFirst_surjective (circleBoundaryCoordinates X n)
    (circleBoundaryCoordinates_range X n)
private theorem
    PeriodTorusHigherHomology.circleBoundary_exact (X : Type) [TopologicalSpace X] (n : ℕ) :
    LinearMap.range (circleSectionHomology X (n + 1)) = LinearMap.ker (circleBoundary X n) :=
  (circleBoundaryCoordinates_ker X n).trans
    (circleBoundary_negativeFirst_ker (circleBoundaryCoordinates X n)
        (circleBoundaryCoordinates_range X n)).symm
private def
    PeriodTorusHigherHomology.circleProductHomologyEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    SingularMayerVietoris.SingularHomology ((PeriodTorusHigherHomology.CircleTopology.Circle) × X)
        (n + 1) ≃ₗ[ℤ]
      (SingularMayerVietoris.SingularHomology X (n + 1) ×
        SingularMayerVietoris.SingularHomology X n) :=
  circleSplitExactEquiv (circleSectionHomology X (n + 1)) (circleProjectionHomology X (n + 1))
    (circleBoundaryCoordinates X n) (circleProjection_section X (n + 1))
    (circleBoundaryCoordinates_ker X n) (circleBoundaryCoordinates_range X n)
@[simp]
private theorem
    PeriodTorusHigherHomology.circleProductHomologyEquiv_apply (X : Type) [TopologicalSpace X]
    (n : ℕ)
    (a :
      SingularMayerVietoris.SingularHomology
        ((PeriodTorusHigherHomology.CircleTopology.Circle) × X) (n + 1)) :
    circleProductHomologyEquiv X n a =
      (circleProjectionHomology X (n + 1) a, circleBoundary X n a) :=
  rfl
private theorem PeriodTorusHigherHomology.circleProductHomologyEquiv_section (X : Type)
    [TopologicalSpace X] (n : ℕ) (a : SingularMayerVietoris.SingularHomology X (n + 1)) :
    circleProductHomologyEquiv X n (circleSectionHomology X (n + 1) a) = (a, 0) :=
  circleSplitExactEquiv_apply_inclusion _ _ _ _ _ _ a
private theorem PeriodTorusHigherHomology.circleSectionHomology_zero_surjective (X : Type)
    [TopologicalSpace X] : Function.Surjective (circleSectionHomology X 0) := by
  intro b
  obtain ⟨a, ha⟩ :=
    SingularMayerVietoris.rightHomologyMap_zero_surjective (CircleTopology.productU X)
      (CircleTopology.productV X) (CircleTopology.productU_open X)
      (CircleTopology.productV_open X) (CircleTopology.product_cover X) b
  exact
    ⟨(productArcHomologyEquiv X 0 a).1 + (productArcHomologyEquiv X 0 a).2,
      (circleProductRightHomologyMap_apply X 0 a).symm.trans ha⟩
private def
    PeriodTorusHigherHomology.circleProductHomologyZeroEquiv (X : Type) [TopologicalSpace X] :
    SingularMayerVietoris.SingularHomology ((PeriodTorusHigherHomology.CircleTopology.Circle) × X)
        0 ≃ₗ[ℤ]
      SingularMayerVietoris.SingularHomology X 0
    where
  toLinearMap := circleProjectionHomology X 0
  invFun := circleSectionHomology X 0
  left_inv
    b := by
    obtain ⟨a, rfl⟩ := circleSectionHomology_zero_surjective X b
    exact
      congrArg (circleSectionHomology X 0) (LinearMap.congr_fun (circleProjection_section X 0) a)
  right_inv a := LinearMap.congr_fun (circleProjection_section X 0) a
end Mathoverflow1973
end
end
section
open Set Function Filter Manifold Topology
open scoped BigOperators CategoryTheory Complex.UnitDisc ComplexConjugate ContDiff ContinuousMap
  Convolution ENNReal EuclideanSpace Fin.NatCast InnerProductSpace Interval Matrix MatrixGroups
  Modular NNReal Pointwise RealInnerProductSpace TensorProduct UniformConvergence Uniformity
  UpperHalfPlane
universe u v
noncomputable section
namespace Mathoverflow1973
private def CuspCentralHomology.suspensionSetoid (X : Type*) : Setoid (unitInterval × X)
    where
  r p q := p.1 = q.1 ∧ (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = q.2)
  iseqv :=
    { refl := fun _ => ⟨rfl, Or.inr (Or.inr rfl)⟩
      symm := by
        rintro p q ⟨ht, h | h | h⟩
        · exact ⟨ht.symm, Or.inl (ht.symm.trans h)⟩
        · exact ⟨ht.symm, Or.inr (Or.inl (ht.symm.trans h))⟩
        · exact ⟨ht.symm, Or.inr (Or.inr h.symm)⟩
      trans := by
        rintro p q r ⟨hpq, hp | hp | hp⟩ ⟨hqr, hq⟩
        · exact ⟨hpq.trans hqr, Or.inl hp⟩
        · exact ⟨hpq.trans hqr, Or.inr (Or.inl hp)⟩
        · rcases hq with hq | hq | hq
          · exact ⟨hpq.trans hqr, Or.inl (hpq.trans hq)⟩
          · exact ⟨hpq.trans hqr, Or.inr (Or.inl (hpq.trans hq))⟩
          · exact ⟨hpq.trans hqr, Or.inr (Or.inr (hp.trans hq))⟩ }
private def CuspCentralHomology.Suspension (X : Type*) :=
  Quotient (suspensionSetoid X)
private instance CuspCentralHomology.instLocal1 {X : Type*} [TopologicalSpace X] :
    TopologicalSpace (Suspension X) :=
  inferInstanceAs (TopologicalSpace (Quotient (suspensionSetoid X)))
private def CuspCentralHomology.Suspension.mk {X : Type*} (t : unitInterval) (x : X) :
    CuspCentralHomology.Suspension X :=
  Quotient.mk (CuspCentralHomology.suspensionSetoid X) (t, x)
private theorem
    CuspCentralHomology.Suspension.mk_eq_mk_iff {X : Type*} (t s : unitInterval) (x y : X) :
    CuspCentralHomology.Suspension.mk t x = CuspCentralHomology.Suspension.mk s y ↔
      t = s ∧ (t = 0 ∨ t = 1 ∨ x = y) :=
  Quotient.eq
private theorem CuspCentralHomology.Suspension.mk_surjective {X : Type*} :
    Function.Surjective (fun p : unitInterval × X => CuspCentralHomology.Suspension.mk p.1 p.2) :=
  Quotient.mk_surjective
private theorem CuspCentralHomology.Suspension.isQuotientMap_mk {X : Type*} [TopologicalSpace X] :
    Topology.IsQuotientMap
      (fun p : unitInterval × X => CuspCentralHomology.Suspension.mk p.1 p.2) :=
  isQuotientMap_quotient_mk'
private theorem CuspCentralHomology.Suspension.continuous_mk {X : Type*} [TopologicalSpace X] :
    Continuous (fun p : unitInterval × X => CuspCentralHomology.Suspension.mk p.1 p.2) :=
  isQuotientMap_mk.continuous
private def CuspCentralHomology.Suspension.height {X : Type*} :
    CuspCentralHomology.Suspension X → unitInterval :=
  Quotient.lift Prod.fst (fun _ _ h => h.1)
private theorem CuspCentralHomology.Suspension.continuous_height {X : Type*} [TopologicalSpace X] :
    Continuous (height : CuspCentralHomology.Suspension X → _) :=
  isQuotientMap_mk.continuous_iff.mpr continuous_fst
private theorem
    CuspCentralHomology.Suspension.continuous_realHeight {X : Type*} [TopologicalSpace X] :
    Continuous (fun p : CuspCentralHomology.Suspension X => (height p : ℝ)) :=
  continuous_subtype_val.comp continuous_height
private theorem CuspCentralHomology.Suspension.mk_zero_eq {X : Type*} (x y : X) :
    CuspCentralHomology.Suspension.mk 0 x = CuspCentralHomology.Suspension.mk 0 y :=
  Quotient.sound ⟨rfl, Or.inl rfl⟩
private theorem CuspCentralHomology.Suspension.mk_one_eq {X : Type*} (x y : X) :
    CuspCentralHomology.Suspension.mk 1 x = CuspCentralHomology.Suspension.mk 1 y :=
  Quotient.sound ⟨rfl, Or.inr (Or.inl rfl)⟩
private def CuspCentralHomology.Suspension.northOpen {X : Type*} :
    Set (CuspCentralHomology.Suspension X) :=
  {p | (height p : ℝ) < 3 / 4}
private def CuspCentralHomology.Suspension.southOpen {X : Type*} :
    Set (CuspCentralHomology.Suspension X) :=
  {p | 1 / 4 < (height p : ℝ)}
@[simp]
private theorem CuspCentralHomology.Suspension.mem_northOpen {X : Type*}
    (p : CuspCentralHomology.Suspension X) : p ∈ northOpen ↔ (height p : ℝ) < 3 / 4 :=
  Iff.rfl
@[simp]
private theorem CuspCentralHomology.Suspension.mem_southOpen {X : Type*}
    (p : CuspCentralHomology.Suspension X) : p ∈ southOpen ↔ 1 / 4 < (height p : ℝ) :=
  Iff.rfl
private theorem CuspCentralHomology.Suspension.northOpen_isOpen {X : Type*} [TopologicalSpace X] :
    IsOpen (northOpen : Set (CuspCentralHomology.Suspension X)) :=
  isOpen_lt continuous_realHeight continuous_const
private theorem CuspCentralHomology.Suspension.southOpen_isOpen {X : Type*} [TopologicalSpace X] :
    IsOpen (southOpen : Set (CuspCentralHomology.Suspension X)) :=
  isOpen_lt continuous_const continuous_realHeight
private theorem CuspCentralHomology.Suspension.open_cover {X : Type*} :
    (northOpen ∪ southOpen : Set (CuspCentralHomology.Suspension X)) = Set.univ := by
  ext p
  simp only [Set.mem_union, mem_northOpen, mem_southOpen, Set.mem_univ, iff_true]
  by_cases h : (height p : ℝ) < 3 / 4
  · exact Or.inl h
  · exact Or.inr (by linarith)
private def CuspCentralHomology.Suspension.north {X : Type*} [Nonempty X] :
    CuspCentralHomology.Suspension X :=
  CuspCentralHomology.Suspension.mk 0 (Classical.choice ‹Nonempty X›)
private def CuspCentralHomology.Suspension.south {X : Type*} [Nonempty X] :
    CuspCentralHomology.Suspension X :=
  CuspCentralHomology.Suspension.mk 1 (Classical.choice ‹Nonempty X›)
@[simp]
private theorem CuspCentralHomology.Suspension.mk_zero {X : Type*} [Nonempty X] (x : X) :
    CuspCentralHomology.Suspension.mk 0 x = north :=
  mk_zero_eq _ _
@[simp]
private theorem CuspCentralHomology.Suspension.mk_one {X : Type*} [Nonempty X] (x : X) :
    CuspCentralHomology.Suspension.mk 1 x = south :=
  mk_one_eq _ _
private theorem CuspCentralHomology.Suspension.north_mem_northOpen {X : Type*} [Nonempty X] :
    (north : CuspCentralHomology.Suspension X) ∈ northOpen := by
  change (0 : ℝ) < 3 / 4
  norm_num
private theorem CuspCentralHomology.Suspension.south_mem_southOpen {X : Type*} [Nonempty X] :
    (south : CuspCentralHomology.Suspension X) ∈ southOpen := by
  change (1 / 4 : ℝ) < 1
  norm_num
private instance CuspCentralHomology.Suspension.instLocal1 {X : Type*} [Nonempty X] :
    Nonempty (CuspCentralHomology.Suspension X) :=
  ⟨north⟩
private abbrev CuspCentralHomology.Suspension.middleBand (X : Type*) :=
  (northOpen ∩ southOpen : Set (CuspCentralHomology.Suspension X))
private abbrev CuspCentralHomology.Suspension.middleCylinder (X : Type*) :=
  (fun p : unitInterval × X => CuspCentralHomology.Suspension.mk p.1 p.2) ⁻¹' middleBand X
private theorem CuspCentralHomology.Suspension.middleBand_isOpen {X : Type*} [TopologicalSpace X] :
    IsOpen (middleBand X) :=
  northOpen_isOpen.inter southOpen_isOpen
private theorem CuspCentralHomology.Suspension.middleCylinder_height_mo1973_4378 {X : Type*}
    (p : middleCylinder X) : (1 / 4 : ℝ) < (p.1.1 : ℝ) ∧ (p.1.1 : ℝ) < 3 / 4 :=
  ⟨p.2.2, p.2.1⟩
private theorem CuspCentralHomology.Suspension.middleBand_restrict_injective {X : Type*} :
    Function.Injective
      ((middleBand X).restrictPreimage
        (fun p : unitInterval × X => CuspCentralHomology.Suspension.mk p.1 p.2)) := by
  intro p q h
  have hmk :
    CuspCentralHomology.Suspension.mk p.1.1 p.1.2 =
      CuspCentralHomology.Suspension.mk q.1.1 q.1.2 :=
    congrArg Subtype.val h
  obtain ⟨ht, hx⟩ := (mk_eq_mk_iff _ _ _ _).mp hmk
  have hp := middleCylinder_height_mo1973_4378 p
  have hx' : p.1.2 = q.1.2 := by
    rcases hx with h0 | h1 | hx
    · have hz : (p.1.1 : ℝ) = 0 := congrArg Subtype.val h0
      linarith [hp.1]
    · have hz : (p.1.1 : ℝ) = 1 := congrArg Subtype.val h1
      linarith [hp.2]
    · exact hx
  exact Subtype.ext (Prod.ext ht hx')
private def
    CuspCentralHomology.Suspension.middleBandQuotientHomeomorph {X : Type*} [TopologicalSpace X] :
    middleCylinder X ≃ₜ middleBand X :=
  ((isHomeomorph_iff_isQuotientMap_injective).mpr
        ⟨isQuotientMap_mk.restrictPreimage_isOpen middleBand_isOpen,
          middleBand_restrict_injective⟩).homeomorph
    _
private def
    CuspCentralHomology.Suspension.middleCylinderHomeomorph {X : Type*} [TopologicalSpace X] :
    middleCylinder X ≃ₜ (Set.Ioo (1 / 4 : ℝ) (3 / 4) × X)
    where
  toFun p := (⟨p.1.1, middleCylinder_height_mo1973_4378 p⟩, p.1.2)
  invFun p := ⟨(⟨p.1, by constructor <;> linarith [p.1.2.1, p.1.2.2]⟩, p.2), p.1.2.2, p.1.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    · exact continuous_snd.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_subtype_val.comp continuous_fst
    · exact continuous_snd
private def CuspCentralHomology.Suspension.middleBandHomeomorph {X : Type*} [TopologicalSpace X] :
    middleBand X ≃ₜ (Set.Ioo (1 / 4 : ℝ) (3 / 4) × X) :=
  middleBandQuotientHomeomorph.symm.trans middleCylinderHomeomorph
private instance CuspCentralHomology.Suspension.middleInterval_contractibleSpace :
    ContractibleSpace (Set.Ioo (1 / 4 : ℝ) (3 / 4)) :=
  (convex_Ioo (1 / 4 : ℝ) (3 / 4)).contractibleSpace ⟨1 / 2, by norm_num⟩
private def
    CuspCentralHomology.Suspension.middleBandHomotopyEquiv {X : Type*} [TopologicalSpace X] :
    middleBand X ≃ₕ X :=
  middleBandHomeomorph.toHomotopyEquiv.trans
    (((Classical.choice (ContractibleSpace.hequiv_unit (Set.Ioo (1 / 4 : ℝ) (3 / 4)))).prodCongr
          (ContinuousMap.HomotopyEquiv.refl X)).trans
      (Homeomorph.uniqueProd Unit X).toHomotopyEquiv)
private theorem
    CuspCentralHomology.Suspension.joined_north {X : Type*} [TopologicalSpace X] [Nonempty X]
    (p : CuspCentralHomology.Suspension X) :
    Joined (north : CuspCentralHomology.Suspension X) p := by
  obtain ⟨⟨t, x⟩, rfl⟩ := mk_surjective p
  refine
    ⟨{  toFun := fun s : unitInterval => CuspCentralHomology.Suspension.mk (s * t) x
        continuous_toFun := by
          apply continuous_mk.comp (f := fun s : unitInterval => (s * t, x))
          apply Continuous.prodMk
          · apply Continuous.subtype_mk
            exact continuous_subtype_val.mul continuous_const
          · exact continuous_const
        source' := by simp
        target' := by simp }⟩
private instance CuspCentralHomology.Suspension.suspension_pathConnectedSpace {X : Type*}
    [TopologicalSpace X] [Nonempty X] : PathConnectedSpace (CuspCentralHomology.Suspension X)
    where
  nonempty := inferInstance
  joined p q := (joined_north p).symm.trans (joined_north q)
def CuspCentralHomology.Suspension.liftFromSurjection {A B S Z : Type*}
    (q : A → B) (hq : Function.Surjective q) (F : S × A → Z) (p : S × B) : Z :=
  F (p.1, Function.surjInv hq p.2)
private theorem CuspCentralHomology.Suspension.liftFromSurjection_comp_mo1973_4392
    {A B S Z : Type*} (q : A → B) (hq : Function.Surjective q) (F : S × A → Z)
    (hF : ∀ s a b, q a = q b → F (s, a) = F (s, b)) (s : S) (a : A) :
    liftFromSurjection q hq F (s, q a) = F (s, a) :=
  hF s _ _ (Function.surjInv_eq hq (q a))
theorem CuspCentralHomology.Suspension.liftFromSurjection_continuous_mo1973_4393
    {A B S Z : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace S]
    [TopologicalSpace Z] [LocallyCompactSpace S] (q : A → B) (hq : Topology.IsQuotientMap q)
    (F : S × A → Z) (hF : ∀ s a b, q a = q b → F (s, a) = F (s, b)) (hcont : Continuous F) :
    Continuous (liftFromSurjection q hq.surjective F) := by
  apply hq.continuous_lift_prod_right
  convert hcont using 1
  funext p
  exact liftFromSurjection_comp_mo1973_4392 q hq.surjective F hF p.1 p.2
private abbrev CuspCentralHomology.Suspension.NorthCylinder_mo1973_4394 (X : Type*)
     :=
  (fun p : unitInterval × X => CuspCentralHomology.Suspension.mk p.1 p.2) ⁻¹' northOpen
private def CuspCentralHomology.Suspension.northProjection_mo1973_4395 {X : Type*}
     :
    NorthCylinder_mo1973_4394 X → (northOpen : Set (CuspCentralHomology.Suspension X)) :=
  northOpen.restrictPreimage
    (fun p : unitInterval × X => CuspCentralHomology.Suspension.mk p.1 p.2)
private theorem CuspCentralHomology.Suspension.northProjection_isQuotientMap_mo1973_4396
    {X : Type*} [TopologicalSpace X] :
    Topology.IsQuotientMap (northProjection_mo1973_4395 (X := X)) :=
  isQuotientMap_mk.restrictPreimage_isOpen northOpen_isOpen
private def CuspCentralHomology.Suspension.northCylinderContraction_mo1973_4397 {X : Type*}
     (p : unitInterval × NorthCylinder_mo1973_4394 X) :
    (northOpen : Set (CuspCentralHomology.Suspension X)) :=
  ⟨CuspCentralHomology.Suspension.mk (unitInterval.symm p.1 * p.2.1.1) p.2.1.2,
    by
    change ((unitInterval.symm p.1 * p.2.1.1 : unitInterval) : ℝ) < 3 / 4
    exact lt_of_le_of_lt unitInterval.mul_le_right p.2.2⟩
private theorem CuspCentralHomology.Suspension.northCylinderContraction_respects_mo1973_4398
    {X : Type*} (s : unitInterval) (a b : NorthCylinder_mo1973_4394 X)
    (h : northProjection_mo1973_4395 a = northProjection_mo1973_4395 b) :
    northCylinderContraction_mo1973_4397 (s, a) = northCylinderContraction_mo1973_4397 (s, b) := by
  apply Subtype.ext
  have hab :
    CuspCentralHomology.Suspension.mk a.1.1 a.1.2 =
      CuspCentralHomology.Suspension.mk b.1.1 b.1.2 :=
    congrArg Subtype.val h
  rcases (mk_eq_mk_iff _ _ _ _).mp hab with ⟨ht, hzero | hone | hx⟩
  · apply (mk_eq_mk_iff _ _ _ _).mpr
    exact
      ⟨congrArg (fun t => unitInterval.symm s * t) ht,
        Or.inl (by rw [hzero, MulZeroClass.mul_zero])⟩
  · have ha : (a.1.1 : ℝ) < 3 / 4 := a.2
    rw [hone] at ha
    norm_num at ha
  · change
      CuspCentralHomology.Suspension.mk (unitInterval.symm s * a.1.1) a.1.2 =
        CuspCentralHomology.Suspension.mk (unitInterval.symm s * b.1.1) b.1.2
    rw [ht, hx]
private theorem CuspCentralHomology.Suspension.northCylinderContraction_continuous_mo1973_4399
    {X : Type*} [TopologicalSpace X] :
    Continuous (northCylinderContraction_mo1973_4397 (X := X)) := by
  apply Continuous.subtype_mk
  apply
    continuous_mk.comp (f := fun p : unitInterval × NorthCylinder_mo1973_4394 X =>
      (unitInterval.symm p.1 * p.2.1.1, p.2.1.2))
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp
          (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
  · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
private def CuspCentralHomology.Suspension.northContract_mo1973_4400 {X : Type*}
    [TopologicalSpace X] :
    unitInterval × (northOpen : Set (CuspCentralHomology.Suspension X)) →
      (northOpen : Set (CuspCentralHomology.Suspension X)) :=
  liftFromSurjection northProjection_mo1973_4395
    northProjection_isQuotientMap_mo1973_4396.surjective northCylinderContraction_mo1973_4397
private theorem CuspCentralHomology.Suspension.northContract_projection_mo1973_4401 {X : Type*}
    [TopologicalSpace X] (s : unitInterval) (a : NorthCylinder_mo1973_4394 X) :
    northContract_mo1973_4400 (s, northProjection_mo1973_4395 a) =
      northCylinderContraction_mo1973_4397 (s, a) :=
  liftFromSurjection_comp_mo1973_4392 _ _ _ northCylinderContraction_respects_mo1973_4398 s a
private theorem CuspCentralHomology.Suspension.northContract_continuous_mo1973_4402 {X : Type*}
    [TopologicalSpace X] : Continuous (northContract_mo1973_4400 (X := X)) :=
  liftFromSurjection_continuous_mo1973_4393 _ northProjection_isQuotientMap_mo1973_4396 _
    northCylinderContraction_respects_mo1973_4398 northCylinderContraction_continuous_mo1973_4399
private def CuspCentralHomology.Suspension.northContraction {X : Type*} [TopologicalSpace X]
    [Nonempty X] :
    ContinuousMap.Homotopy (ContinuousMap.id (northOpen : Set (CuspCentralHomology.Suspension X)))
      (ContinuousMap.const _ ⟨north, north_mem_northOpen⟩)
    where
  toFun := northContract_mo1973_4400
  continuous_toFun := northContract_continuous_mo1973_4402
  map_zero_left
    q := by
    obtain ⟨a, rfl⟩ := northProjection_isQuotientMap_mo1973_4396.surjective q
    rw [northContract_projection_mo1973_4401]
    apply Subtype.ext
    change
      CuspCentralHomology.Suspension.mk (unitInterval.symm 0 * a.1.1) a.1.2 =
        CuspCentralHomology.Suspension.mk a.1.1 a.1.2
    simp
  map_one_left
    q := by
    obtain ⟨a, rfl⟩ := northProjection_isQuotientMap_mo1973_4396.surjective q
    rw [northContract_projection_mo1973_4401]
    apply Subtype.ext
    change CuspCentralHomology.Suspension.mk (unitInterval.symm 1 * a.1.1) a.1.2 = north
    simp
private instance CuspCentralHomology.Suspension.northOpen_contractibleSpace {X : Type*}
    [TopologicalSpace X] [Nonempty X] :
    ContractibleSpace (northOpen : Set (CuspCentralHomology.Suspension X)) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨⟨north, north_mem_northOpen⟩, ⟨northContraction⟩⟩
private abbrev CuspCentralHomology.Suspension.SouthCylinder_mo1973_4406 (X : Type*)
     :=
  (fun p : unitInterval × X => CuspCentralHomology.Suspension.mk p.1 p.2) ⁻¹' southOpen
private def CuspCentralHomology.Suspension.southProjection_mo1973_4407 {X : Type*}
     :
    SouthCylinder_mo1973_4406 X → (southOpen : Set (CuspCentralHomology.Suspension X)) :=
  southOpen.restrictPreimage
    (fun p : unitInterval × X => CuspCentralHomology.Suspension.mk p.1 p.2)
private theorem CuspCentralHomology.Suspension.southProjection_isQuotientMap_mo1973_4408
    {X : Type*} [TopologicalSpace X] :
    Topology.IsQuotientMap (southProjection_mo1973_4407 (X := X)) :=
  isQuotientMap_mk.restrictPreimage_isOpen southOpen_isOpen
private def CuspCentralHomology.Suspension.southCylinderContraction_mo1973_4409 {X : Type*}
     (p : unitInterval × SouthCylinder_mo1973_4406 X) :
    (southOpen : Set (CuspCentralHomology.Suspension X)) :=
  ⟨CuspCentralHomology.Suspension.mk
      (unitInterval.symm (unitInterval.symm p.1 * unitInterval.symm p.2.1.1)) p.2.1.2,
    by
    change
      1 / 4 <
        ((unitInterval.symm (unitInterval.symm p.1 * unitInterval.symm p.2.1.1) : unitInterval) :
          ℝ)
    have hle : unitInterval.symm p.1 * unitInterval.symm p.2.1.1 ≤ unitInterval.symm p.2.1.1 :=
      unitInterval.mul_le_right
    have hbound :
      p.2.1.1 ≤ unitInterval.symm (unitInterval.symm p.1 * unitInterval.symm p.2.1.1) :=
      unitInterval.le_symm_comm.mpr hle
    exact lt_of_lt_of_le p.2.2 hbound⟩
private theorem CuspCentralHomology.Suspension.southCylinderContraction_respects_mo1973_4410
    {X : Type*} (s : unitInterval) (a b : SouthCylinder_mo1973_4406 X)
    (h : southProjection_mo1973_4407 a = southProjection_mo1973_4407 b) :
    southCylinderContraction_mo1973_4409 (s, a) = southCylinderContraction_mo1973_4409 (s, b) := by
  apply Subtype.ext
  have hab :
    CuspCentralHomology.Suspension.mk a.1.1 a.1.2 =
      CuspCentralHomology.Suspension.mk b.1.1 b.1.2 :=
    congrArg Subtype.val h
  rcases (mk_eq_mk_iff _ _ _ _).mp hab with ⟨ht, hzero | hone | hx⟩
  · have ha : 1 / 4 < (a.1.1 : ℝ) := a.2
    rw [hzero] at ha
    norm_num at ha
  · apply (mk_eq_mk_iff _ _ _ _).mpr
    refine
      ⟨congrArg (fun t => unitInterval.symm (unitInterval.symm s * unitInterval.symm t)) ht,
        Or.inr (Or.inl ?_)⟩
    simp [hone]
  · change
      CuspCentralHomology.Suspension.mk
          (unitInterval.symm (unitInterval.symm s * unitInterval.symm a.1.1)) a.1.2 =
        CuspCentralHomology.Suspension.mk
          (unitInterval.symm (unitInterval.symm s * unitInterval.symm b.1.1)) b.1.2
    rw [ht, hx]
private theorem CuspCentralHomology.Suspension.southCylinderContraction_continuous_mo1973_4411
    {X : Type*} [TopologicalSpace X] :
    Continuous (southCylinderContraction_mo1973_4409 (X := X)) := by
  apply Continuous.subtype_mk
  apply
    continuous_mk.comp (f := fun p : unitInterval × SouthCylinder_mo1973_4406 X =>
      (unitInterval.symm (unitInterval.symm p.1 * unitInterval.symm p.2.1.1), p.2.1.2))
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact
      continuous_const.sub
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_const.sub
            (continuous_subtype_val.comp
              (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))))
  · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
private def CuspCentralHomology.Suspension.southContract_mo1973_4412 {X : Type*}
    [TopologicalSpace X] :
    unitInterval × (southOpen : Set (CuspCentralHomology.Suspension X)) →
      (southOpen : Set (CuspCentralHomology.Suspension X)) :=
  liftFromSurjection southProjection_mo1973_4407
    southProjection_isQuotientMap_mo1973_4408.surjective southCylinderContraction_mo1973_4409
private theorem CuspCentralHomology.Suspension.southContract_projection_mo1973_4413 {X : Type*}
    [TopologicalSpace X] (s : unitInterval) (a : SouthCylinder_mo1973_4406 X) :
    southContract_mo1973_4412 (s, southProjection_mo1973_4407 a) =
      southCylinderContraction_mo1973_4409 (s, a) :=
  liftFromSurjection_comp_mo1973_4392 _ _ _ southCylinderContraction_respects_mo1973_4410 s a
private theorem CuspCentralHomology.Suspension.southContract_continuous_mo1973_4414 {X : Type*}
    [TopologicalSpace X] : Continuous (southContract_mo1973_4412 (X := X)) :=
  liftFromSurjection_continuous_mo1973_4393 _ southProjection_isQuotientMap_mo1973_4408 _
    southCylinderContraction_respects_mo1973_4410 southCylinderContraction_continuous_mo1973_4411
private def CuspCentralHomology.Suspension.southContraction {X : Type*} [TopologicalSpace X]
    [Nonempty X] :
    ContinuousMap.Homotopy (ContinuousMap.id (southOpen : Set (CuspCentralHomology.Suspension X)))
      (ContinuousMap.const _ ⟨south, south_mem_southOpen⟩)
    where
  toFun := southContract_mo1973_4412
  continuous_toFun := southContract_continuous_mo1973_4414
  map_zero_left
    q := by
    obtain ⟨a, rfl⟩ := southProjection_isQuotientMap_mo1973_4408.surjective q
    rw [southContract_projection_mo1973_4413]
    apply Subtype.ext
    change
      CuspCentralHomology.Suspension.mk
          (unitInterval.symm (unitInterval.symm 0 * unitInterval.symm a.1.1)) a.1.2 =
        CuspCentralHomology.Suspension.mk a.1.1 a.1.2
    simp
  map_one_left
    q := by
    obtain ⟨a, rfl⟩ := southProjection_isQuotientMap_mo1973_4408.surjective q
    rw [southContract_projection_mo1973_4413]
    apply Subtype.ext
    change
      CuspCentralHomology.Suspension.mk
          (unitInterval.symm (unitInterval.symm 1 * unitInterval.symm a.1.1)) a.1.2 =
        south
    simp
private instance CuspCentralHomology.Suspension.southOpen_contractibleSpace {X : Type*}
    [TopologicalSpace X] [Nonempty X] :
    ContractibleSpace (southOpen : Set (CuspCentralHomology.Suspension X)) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨⟨south, south_mem_southOpen⟩, ⟨southContraction⟩⟩
@[simp]
private theorem CuspCentralHomology.Suspension.middleBandHomotopyEquiv_apply {X : Type*}
    [TopologicalSpace X] (p : middleBand X) :
    middleBandHomotopyEquiv p = (middleBandHomeomorph p).2 :=
  rfl
private instance
    CuspCentralHomology.Suspension.suspension_compactSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] : CompactSpace (CuspCentralHomology.Suspension X) :=
  mk_surjective.compactSpace continuous_mk
private theorem
    CuspCentralHomology.contractibleCoverConnecting_injective {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    [ContractibleSpace U] [ContractibleSpace V] (n : ℕ) :
    Function.Injective (SingularMayerVietoris.connectingHomomorphism U V hU hV hcover n) := by
  let :=
    PeriodTorusHigherHomology.contractible_homology_subsingleton U (n + 1) (Nat.succ_ne_zero _)
  let :=
    PeriodTorusHigherHomology.contractible_homology_subsingleton V (n + 1) (Nat.succ_ne_zero _)
  apply LinearMap.ker_eq_bot.mp
  rw [← SingularMayerVietoris.exact_at_ambient U V hU hV hcover n]
  apply LinearMap.range_eq_bot.mpr
  apply LinearMap.ext
  intro a
  have ha : a = 0 := Subsingleton.elim _ _
  rw [ha, map_zero, LinearMap.zero_apply]
private theorem
    CuspCentralHomology.contractibleCoverConnecting_surjective {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    [ContractibleSpace U] [ContractibleSpace V] (n : ℕ) :
    Function.Surjective (SingularMayerVietoris.connectingHomomorphism U V hU hV hcover (n + 1)) :=
  by
  let :=
    PeriodTorusHigherHomology.contractible_homology_subsingleton U (n + 1) (Nat.succ_ne_zero _)
  let :=
    PeriodTorusHigherHomology.contractible_homology_subsingleton V (n + 1) (Nat.succ_ne_zero _)
  intro a
  have ha : a ∈ LinearMap.ker (SingularMayerVietoris.leftHomologyMap U V (n + 1)) := by
    exact Subsingleton.elim _ _
  rw [← SingularMayerVietoris.exact_at_intersection U V hU hV hcover (n + 1)] at ha
  exact ha
private def CuspCentralHomology.contractibleCoverHomologyHigherEquiv {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    [ContractibleSpace U] [ContractibleSpace V] (n : ℕ) :
    SingularMayerVietoris.SingularHomology X (n + 2) ≃ₗ[ℤ]
      SingularMayerVietoris.SingularHomology (U ∩ V : Set X) (n + 1) :=
  LinearEquiv.ofBijective (SingularMayerVietoris.connectingHomomorphism U V hU hV hcover (n + 1))
    ⟨contractibleCoverConnecting_injective U V hU hV hcover (n + 1),
      contractibleCoverConnecting_surjective U V hU hV hcover n⟩
private def CuspCentralHomology.contractibleCoverConnectingToKernel {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) :
    SingularMayerVietoris.SingularHomology X 1 →ₗ[ℤ]
      LinearMap.ker (SingularMayerVietoris.leftHomologyMap U V 0) :=
  PeriodTorusHigherHomology.intLinearMapOfAddHom
    ((SingularMayerVietoris.connectingHomomorphism U V hU hV hcover 0).codRestrict
        (LinearMap.ker (SingularMayerVietoris.leftHomologyMap U V 0))
        (by
          intro a
          rw [← SingularMayerVietoris.exact_at_intersection U V hU hV hcover 0]
          exact ⟨a, rfl⟩)).toAddMonoidHom
private theorem CuspCentralHomology.contractibleCoverConnectingToKernel_bijective {X : Type}
    [TopologicalSpace X] (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    [ContractibleSpace U] [ContractibleSpace V] :
    Function.Bijective (contractibleCoverConnectingToKernel U V hU hV hcover) := by
  constructor
  · intro a b hab
    apply contractibleCoverConnecting_injective U V hU hV hcover 0
    exact congrArg Subtype.val hab
  · intro a
    have ha :
      (a : SingularMayerVietoris.SingularHomology (U ∩ V : Set X) 0) ∈
        LinearMap.range (SingularMayerVietoris.connectingHomomorphism U V hU hV hcover 0) :=
      (SingularMayerVietoris.exact_at_intersection U V hU hV hcover 0).symm.le a.property
    obtain ⟨b, hb⟩ := ha
    exact ⟨b, Subtype.ext hb⟩
private def
    CuspCentralHomology.contractibleCoverHomologyOneEquivKernel {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    [ContractibleSpace U] [ContractibleSpace V] :
    SingularMayerVietoris.SingularHomology X 1 ≃ₗ[ℤ]
      LinearMap.ker (SingularMayerVietoris.leftHomologyMap U V 0) :=
  LinearEquiv.ofBijective (contractibleCoverConnectingToKernel U V hU hV hcover)
    (contractibleCoverConnectingToKernel_bijective U V hU hV hcover)
end Mathoverflow1973
end
end
section
open Set Function Filter Manifold Topology
open scoped BigOperators CategoryTheory Complex.UnitDisc ComplexConjugate ContDiff ContinuousMap
  Convolution ENNReal EuclideanSpace Fin.NatCast InnerProductSpace Interval Matrix MatrixGroups
  Modular NNReal Pointwise RealInnerProductSpace TensorProduct UniformConvergence Uniformity
  UpperHalfPlane
universe u v
noncomputable section
namespace Mathoverflow1973
abbrev SphereHomology.UnitSphere (n : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
private theorem SphereHomology.unitSphere_norm {n : ℕ} (x : UnitSphere n) : ‖x.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using x.property
private def SphereHomology.basePoint (n : ℕ) : UnitSphere n :=
  ⟨PiLp.single 2 (0 : Fin (n + 1)) (1 : ℝ), by simp⟩
private instance SphereHomology.unitSphere_nonempty (n : ℕ) : Nonempty (UnitSphere n) :=
  ⟨basePoint n⟩
private instance SphereHomology.unitSphere_compactSpace (n : ℕ) : CompactSpace (UnitSphere n) :=
  inferInstance
private def SphereHomology.Latitude.height (t : unitInterval) : ℝ :=
  2 * (t : ℝ) - 1
private def SphereHomology.Latitude.radius (t : unitInterval) : ℝ :=
  Real.sqrt (1 - height t ^ 2)
private theorem SphereHomology.Latitude.height_sq_le_one (t : unitInterval) : height t ^ 2 ≤ 1 := by
  have h0 := t.property.1
  have h1 := t.property.2
  dsimp [height]
  nlinarith
private theorem
    SphereHomology.Latitude.radius_sq (t : unitInterval) : radius t ^ 2 = 1 - height t ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr (height_sq_le_one t))
private theorem SphereHomology.Latitude.radius_nonneg (t : unitInterval) : 0 ≤ radius t :=
  Real.sqrt_nonneg _
@[simp]
private theorem SphereHomology.Latitude.height_zero : height 0 = -1 := by norm_num [height]
@[simp]
private theorem SphereHomology.Latitude.height_one : height 1 = 1 := by norm_num [height]
@[simp]
private theorem SphereHomology.Latitude.radius_zero : radius 0 = 0 := by simp [radius]
@[simp]
private theorem SphereHomology.Latitude.radius_one : radius 1 = 0 := by simp [radius]
private theorem SphereHomology.Latitude.height_injective : Function.Injective height := by
  intro t s h
  apply Subtype.ext
  dsimp [height] at h
  linarith
private theorem SphereHomology.Latitude.radius_pos_of_interior (t : unitInterval) (h0 : t ≠ 0)
    (h1 : t ≠ 1) : 0 < radius t := by
  have ht0 : 0 < (t : ℝ) :=
    lt_of_le_of_ne t.property.1
      (by
        intro h
        exact h0 (Subtype.ext h.symm))
  have ht1 : (t : ℝ) < 1 :=
    lt_of_le_of_ne t.property.2
      (by
        intro h
        exact h1 (Subtype.ext h))
  apply Real.sqrt_pos.mpr
  dsimp [height]
  nlinarith
private theorem SphereHomology.Latitude.height_continuous : Continuous height := by
  unfold height
  fun_prop
private theorem SphereHomology.Latitude.radius_continuous : Continuous radius := by
  unfold radius
  exact Real.continuous_sqrt.comp (continuous_const.sub (height_continuous.pow 2))
private def
    SphereHomology.Latitude.vector (n : ℕ) (t : unitInterval) (x : SphereHomology.UnitSphere n) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  WithLp.toLp 2 (Fin.cons (height t) (fun i => radius t * x.val i))
@[simp]
private theorem SphereHomology.Latitude.vector_zero (n : ℕ) (t : unitInterval)
    (x : SphereHomology.UnitSphere n) : vector n t x 0 = height t :=
  rfl
@[simp]
private theorem SphereHomology.Latitude.vector_succ (n : ℕ) (t : unitInterval)
    (x : SphereHomology.UnitSphere n) (i : Fin (n + 1)) :
    vector n t x i.succ = radius t * x.val i :=
  rfl
private theorem SphereHomology.Latitude.vector_norm_sq (n : ℕ) (t : unitInterval)
    (x : SphereHomology.UnitSphere n) : ‖vector n t x‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp only [vector_zero, vector_succ, mul_pow]
  rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, SphereHomology.unitSphere_norm]
  rw [one_pow, mul_one, radius_sq]
  ring
private theorem SphereHomology.Latitude.vector_mem_sphere (n : ℕ) (t : unitInterval)
    (x : SphereHomology.UnitSphere n) :
    vector n t x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := by
  have hn := vector_norm_sq n t x
  have hnorm : ‖vector n t x‖ = 1 := by nlinarith [norm_nonneg (vector n t x)]
  simpa only [Metric.mem_sphere, dist_zero_right] using hnorm
private def
    SphereHomology.Latitude.point (n : ℕ) (t : unitInterval) (x : SphereHomology.UnitSphere n) :
    SphereHomology.UnitSphere (n + 1) :=
  ⟨vector n t x, vector_mem_sphere n t x⟩
private theorem SphereHomology.Latitude.vector_continuous (n : ℕ) :
    Continuous (fun p : unitInterval × SphereHomology.UnitSphere n => vector n p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (n + 2) => ℝ)).comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact height_continuous.comp continuous_fst
  · exact
      (radius_continuous.comp continuous_fst).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) j).comp
          (continuous_subtype_val.comp continuous_snd))
private theorem SphereHomology.Latitude.point_continuous (n : ℕ) :
    Continuous (fun p : unitInterval × SphereHomology.UnitSphere n => point n p.1 p.2) :=
  (vector_continuous n).subtype_mk _
private theorem SphereHomology.Latitude.point_zero_eq (n : ℕ) (x y : SphereHomology.UnitSphere n) :
    point n 0 x = point n 0 y := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change radius 0 * x.val j = radius 0 * y.val j
    rw [radius_zero, MulZeroClass.zero_mul, MulZeroClass.zero_mul]
private theorem SphereHomology.Latitude.point_one_eq (n : ℕ) (x y : SphereHomology.UnitSphere n) :
    point n 1 x = point n 1 y := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change radius 1 * x.val j = radius 1 * y.val j
    rw [radius_one, MulZeroClass.zero_mul, MulZeroClass.zero_mul]
private theorem SphereHomology.Latitude.point_eq_iff (n : ℕ) (t s : unitInterval)
    (x y : SphereHomology.UnitSphere n) :
    point n t x = point n s y ↔ t = s ∧ (t = 0 ∨ t = 1 ∨ x = y) := by
  constructor
  · intro h
    have hh := congrArg (fun p : SphereHomology.UnitSphere (n + 1) => p.val 0) h
    change height t = height s at hh
    have ht : t = s := height_injective hh
    subst s
    refine ⟨rfl, ?_⟩
    by_cases h0 : t = 0
    · exact Or.inl h0
    by_cases h1 : t = 1
    · exact Or.inr (Or.inl h1)
    refine Or.inr (Or.inr ?_)
    ext i
    have hi := congrArg (fun p : SphereHomology.UnitSphere (n + 1) => p.val i.succ) h
    change radius t * x.val i = radius t * y.val i at hi
    exact mul_left_cancel₀ (ne_of_gt (radius_pos_of_interior t h0 h1)) hi
  · rintro ⟨rfl, h0 | h1 | rfl⟩
    · subst t
      exact point_zero_eq n x y
    · subst t
      exact point_one_eq n x y
    · rfl
private def SphereHomology.Latitude.tail (n : ℕ) (y : SphereHomology.UnitSphere (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (fun i => y.val i.succ)
@[simp]
private theorem SphereHomology.Latitude.tail_apply (n : ℕ) (y : SphereHomology.UnitSphere (n + 1))
    (i : Fin (n + 1)) : tail n y i = y.val i.succ :=
  rfl
private theorem SphereHomology.Latitude.head_tail_norm_sq (n : ℕ)
    (y : SphereHomology.UnitSphere (n + 1)) : y.val 0 ^ 2 + ‖tail n y‖ ^ 2 = 1 := by
  have h : ‖y.val‖ ^ 2 = 1 := by rw [SphereHomology.unitSphere_norm, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] at h
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa only [tail_apply] using h
private theorem
    SphereHomology.Latitude.head_bounds (n : ℕ) (y : SphereHomology.UnitSphere (n + 1)) :
    -1 ≤ y.val 0 ∧ y.val 0 ≤ 1 := by
  have h := head_tail_norm_sq n y
  constructor
  · nlinarith [sq_nonneg ‖tail n y‖, sq_nonneg (y.val 0 + 1)]
  · nlinarith [sq_nonneg ‖tail n y‖, sq_nonneg (y.val 0 - 1)]
private def SphereHomology.Latitude.parameter (n : ℕ) (y : SphereHomology.UnitSphere (n + 1)) :
    unitInterval :=
  ⟨(y.val 0 + 1) / 2, by
    have h := head_bounds n y
    constructor <;> linarith [h.1, h.2]⟩
@[simp]
private theorem
    SphereHomology.Latitude.height_parameter (n : ℕ) (y : SphereHomology.UnitSphere (n + 1)) :
    height (parameter n y) = y.val 0 := by
  change 2 * ((y.val 0 + 1) / 2) - 1 = y.val 0
  ring
private theorem SphereHomology.Latitude.radius_parameter_eq_norm_tail (n : ℕ)
    (y : SphereHomology.UnitSphere (n + 1)) : radius (parameter n y) = ‖tail n y‖ := by
  apply (sq_eq_sq₀ (radius_nonneg _) (norm_nonneg _)).mp
  rw [radius_sq, height_parameter]
  linarith [head_tail_norm_sq n y]
private theorem SphereHomology.Latitude.point_surjective (n : ℕ) :
    Function.Surjective (fun p : unitInterval × SphereHomology.UnitSphere n => point n p.1 p.2) :=
  by
  intro y
  let t := parameter n y
  have hr := radius_parameter_eq_norm_tail n y
  by_cases hzero : radius t = 0
  · have ht : tail n y = 0 := norm_eq_zero.mp (hr.symm.trans hzero)
    refine ⟨(t, SphereHomology.basePoint n), ?_⟩
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact height_parameter n y
    · change radius t * (SphereHomology.basePoint n).val j = y.val j.succ
      rw [hzero, MulZeroClass.zero_mul]
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v j) ht
      change y.val j.succ = 0 at hj
      exact hj.symm
  · let v : EuclideanSpace ℝ (Fin (n + 1)) := (radius t)⁻¹ • tail n y
    have hv : ‖v‖ = 1 := by
      calc
        ‖v‖ = |(radius t)⁻¹| * ‖tail n y‖ := norm_smul _ _
        _ = (radius t)⁻¹ * radius t := by rw [abs_inv, abs_of_nonneg (radius_nonneg t), ← hr]
        _ = 1 := inv_mul_cancel₀ hzero
    let x : SphereHomology.UnitSphere n :=
      ⟨v, by simpa only [Metric.mem_sphere, dist_zero_right] using hv⟩
    refine ⟨(t, x), ?_⟩
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact height_parameter n y
    · change radius t * ((radius t)⁻¹ * tail n y j) = y.val j.succ
      rw [← mul_assoc, mul_inv_cancel₀ hzero, one_mul, tail_apply]
private def SphereHomology.suspensionSphereMap (n : ℕ) :
    CuspCentralHomology.Suspension (UnitSphere n) → UnitSphere (n + 1) :=
  Quotient.lift (fun p => Latitude.point n p.1 p.2)
    (fun p q h => (Latitude.point_eq_iff n p.1 q.1 p.2 q.2).mpr h)
private theorem SphereHomology.suspensionSphereMap_continuous (n : ℕ) :
    Continuous (suspensionSphereMap n) :=
  CuspCentralHomology.Suspension.isQuotientMap_mk.continuous_iff.mpr (Latitude.point_continuous n)
private theorem SphereHomology.suspensionSphereMap_injective (n : ℕ) :
    Function.Injective (suspensionSphereMap n) := by
  intro a b
  induction a using Quotient.inductionOn with
  | _ p =>
    induction b using Quotient.inductionOn with
    | _ q =>
      intro h
      exact Quotient.sound ((Latitude.point_eq_iff n p.1 q.1 p.2 q.2).mp h)
private theorem SphereHomology.suspensionSphereMap_surjective (n : ℕ) :
    Function.Surjective (suspensionSphereMap n) := by
  intro y
  obtain ⟨⟨t, x⟩, h⟩ := Latitude.point_surjective n y
  exact ⟨CuspCentralHomology.Suspension.mk t x, h⟩
private def SphereHomology.suspensionSphereHomeomorph (n : ℕ) :
    CuspCentralHomology.Suspension (UnitSphere n) ≃ₜ UnitSphere (n + 1) :=
  Continuous.homeoOfEquivCompactToT2 (f :=
    Equiv.ofBijective (suspensionSphereMap n)
      ⟨suspensionSphereMap_injective n, suspensionSphereMap_surjective n⟩)
    (suspensionSphereMap_continuous n)
@[simp]
private theorem SphereHomology.suspensionSphereHomeomorph_mk (n : ℕ) (t : unitInterval)
    (x : UnitSphere n) :
    suspensionSphereHomeomorph n (CuspCentralHomology.Suspension.mk t x) = Latitude.point n t x :=
  rfl
private instance SphereHomology.unitSphere_pathConnectedSpace (n : ℕ) :
    PathConnectedSpace (UnitSphere (n + 1)) :=
  (suspensionSphereHomeomorph n).surjective.pathConnectedSpace
    (suspensionSphereHomeomorph n).continuous
private def
    SphereHomology.suspensionHomologyHigherEquiv (X : Type) [TopologicalSpace X] [Nonempty X]
    (k : ℕ) :
    SingularMayerVietoris.SingularHomology (CuspCentralHomology.Suspension X) (k + 2) ≃ₗ[ℤ]
      SingularMayerVietoris.SingularHomology X (k + 1) :=
  (CuspCentralHomology.contractibleCoverHomologyHigherEquiv
        CuspCentralHomology.Suspension.northOpen CuspCentralHomology.Suspension.southOpen
        CuspCentralHomology.Suspension.northOpen_isOpen
        CuspCentralHomology.Suspension.southOpen_isOpen CuspCentralHomology.Suspension.open_cover
        k).trans
    (PeriodTorusHigherHomology.homotopyEquivHomologyEquiv
      CuspCentralHomology.Suspension.middleBandHomotopyEquiv (k + 1))
private def SphereHomology.unitSphereHomologySuspensionEquiv (n k : ℕ) :
    SingularMayerVietoris.SingularHomology (UnitSphere (n + 1)) (k + 2) ≃ₗ[ℤ]
      SingularMayerVietoris.SingularHomology (UnitSphere n) (k + 1) :=
  (PeriodTorusHigherHomology.homeomorphHomologyEquiv (suspensionSphereHomeomorph n).symm
        (k + 2)).trans
    (suspensionHomologyHigherEquiv (UnitSphere n) k)
private def SphereHomology.euclideanPlaneComplexIsometry : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm
private theorem
    SphereHomology.euclideanPlaneComplexIsometry_mem_sphere (x : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) :
    euclideanPlaneComplexIsometry x ∈ Metric.sphere (0 : ℂ) r ↔
      x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := by
  simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
private def SphereHomology.sphereCircleHomeomorph :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ _root_.Circle :=
  euclideanPlaneComplexIsometry.toHomeomorph.subtype
    (fun x => (euclideanPlaneComplexIsometry_mem_sphere x 1).symm)
private def SphereHomology.sphereCircleHomologyEquiv (n : ℕ) :
    SingularMayerVietoris.SingularHomology (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        n ≃ₗ[ℤ]
      SingularMayerVietoris.SingularHomology _root_.Circle n :=
  PeriodTorusHigherHomology.homeomorphHomologyEquiv sphereCircleHomeomorph n
private theorem SingularMayerVietoris.ModuleHomology.cyclesMk_eq_moduleCatCyclesIso_inv
    (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (c : SingularMayerVietoris.ModuleHomology.Cycle K n) (j : ℕ)
    (hj : (ComplexShape.down ℕ).next n = j) (hc : (K.d n j).hom c.1 = 0) :
    K.cyclesMk c.1 j hj hc = ((K.sc n).moduleCatCyclesIso.inv).hom c := by
  apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
  have h₁ : (K.iCycles n).hom (K.cyclesMk c.1 j hj hc) = c.1 := K.i_cyclesMk c.1 j hj hc
  have h₂ := congrArg (fun f => f.hom c) ((K.sc n).moduleCatCyclesIso_inv_iCycles)
  exact h₁.trans h₂.symm
private theorem SingularMayerVietoris.ModuleHomology.cycleClass_eq_homologyClassOfCycle_of_next
    (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (c : SingularMayerVietoris.ModuleHomology.Cycle K n) (j : ℕ)
    (hj : (ComplexShape.down ℕ).next n = j) (hc : (K.d n j).hom c.1 = 0) :
    cycleClass K n c = SingularMayerVietoris.homologyClassOfCycle K c.1 j hj hc := by
  rw [SingularMayerVietoris.homologyClassOfCycle, cyclesMk_eq_moduleCatCyclesIso_inv]
  exact (congrArg (fun f => f.hom c) ((K.sc n).moduleCatCyclesIso_inv_π)).symm
private theorem SingularMayerVietoris.ModuleHomology.cycleClass_eq_homologyClassOfCycle
    (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (c : SingularMayerVietoris.ModuleHomology.Cycle K n) :
    cycleClass K n c =
      SingularMayerVietoris.homologyClassOfCycle K c.1 (n - 1) (next_nat n)
        (cycle_condition K n c) :=
  cycleClass_eq_homologyClassOfCycle_of_next K n c (n - 1) (next_nat n) (cycle_condition K n c)
private def SphereHomology.unitCircleAddCircleHomeomorph :
    _root_.Circle ≃ₜ PeriodTorusHigherHomology.CircleTopology.Circle :=
  (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
private def SphereHomology.unitCircleHomologyEquiv (n : ℕ) :
    SingularMayerVietoris.SingularHomology _root_.Circle n ≃ₗ[ℤ]
      SingularMayerVietoris.SingularHomology PeriodTorusHigherHomology.CircleTopology.Circle n :=
  PeriodTorusHigherHomology.homeomorphHomologyEquiv unitCircleAddCircleHomeomorph n
end Mathoverflow1973
end
end
section
open Set Function Filter Manifold Topology
open scoped BigOperators CategoryTheory Complex.UnitDisc ComplexConjugate ContDiff ContinuousMap
  Convolution ENNReal EuclideanSpace Fin.NatCast InnerProductSpace Interval Matrix MatrixGroups
  Modular NNReal Pointwise RealInnerProductSpace TensorProduct UniformConvergence Uniformity
  UpperHalfPlane
universe u v
noncomputable section
namespace Mathoverflow1973
private theorem PeriodTorusHigherHomology.connectingMap_cycleClass
    {S : CategoryTheory.ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)} (hS : S.ShortExact)
    (n : ℕ) (c : SingularMayerVietoris.ModuleHomology.Cycle S.X₃ (n + 1)) (z₂ : S.X₂.X (n + 1))
    (hz₂ : (S.g.f (n + 1)).hom z₂ = c.1) (z₁ : SingularMayerVietoris.ModuleHomology.Cycle S.X₁ n)
    (hz₁ : (S.f.f n).hom z₁.1 = (S.X₂.d (n + 1) n).hom z₂) :
    SingularMayerVietoris.connectingMap hS n
        (SingularMayerVietoris.ModuleHomology.cycleClass S.X₃ (n + 1) c) =
      SingularMayerVietoris.ModuleHomology.cycleClass S.X₁ n z₁ := by
  have hc : (S.X₃.d (n + 1) n).hom c.1 = 0 := by
    have h := SingularMayerVietoris.ModuleHomology.cycle_condition S.X₃ (n + 1) c
    rw [Nat.add_sub_cancel] at h
    exact h
  have hnext : (ComplexShape.down ℕ).next (n + 1) = n := (ComplexShape.down ℕ).next_eq' (by simp)
  have h₃ :=
    SingularMayerVietoris.ModuleHomology.cycleClass_eq_homologyClassOfCycle_of_next S.X₃ (n + 1) c
      n hnext hc
  have hδ := SingularMayerVietoris.connectingMap_homologyClassOfCycle hS n c.1 hc z₂ hz₂ z₁.1 hz₁
  have h₁ :=
    SingularMayerVietoris.ModuleHomology.cycleClass_eq_homologyClassOfCycle_of_next S.X₁ n z₁
      ((ComplexShape.down ℕ).next n) rfl
      (SingularMayerVietoris.connectingMap_lift_is_cycle hS n z₂ z₁.1 hz₁ _)
  exact (congrArg (SingularMayerVietoris.connectingMap hS n) h₃).trans (hδ.trans h₁.symm)
private theorem
    PeriodTorusHigherHomology.smallConnectingMap_cycleClass {X : Type} [TopologicalSpace X]
    (U V : Set X) (n : ℕ)
    (c :
      SingularMayerVietoris.ModuleHomology.Cycle (SingularMayerVietoris.smallComplex U V) (n + 1))
    (z₂ : (SingularMayerVietoris.middleComplex U V).X (n + 1))
    (hz₂ : ((SingularMayerVietoris.rightMap U V).f (n + 1)).hom z₂ = c.1)
    (z₁ :
      SingularMayerVietoris.ModuleHomology.Cycle (FirstHurewicz.singularComplex (U ∩ V : Set X))
        n)
    (hz₁ :
      ((SingularMayerVietoris.leftMap U V).f n).hom z₁.1 =
        ((SingularMayerVietoris.middleComplex U V).d (n + 1) n).hom z₂) :
    SingularMayerVietoris.smallConnectingMap U V n
        (SingularMayerVietoris.ModuleHomology.cycleClass (SingularMayerVietoris.smallComplex U V)
          (n + 1) c) =
      SingularMayerVietoris.ModuleHomology.cycleClass
        (FirstHurewicz.singularComplex (U ∩ V : Set X)) n z₁ :=
  connectingMap_cycleClass (SingularMayerVietoris.chainSequence_shortExact U V) n c z₂ hz₂ z₁ hz₁
private theorem PeriodTorusHigherHomology.connectingHomomorphism_cycleClass {X : Type}
    [TopologicalSpace X] (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    (n : ℕ)
    (c :
      SingularMayerVietoris.ModuleHomology.Cycle (SingularMayerVietoris.smallComplex U V) (n + 1))
    (z₂ : (SingularMayerVietoris.middleComplex U V).X (n + 1))
    (hz₂ : ((SingularMayerVietoris.rightMap U V).f (n + 1)).hom z₂ = c.1)
    (z₁ :
      SingularMayerVietoris.ModuleHomology.Cycle (FirstHurewicz.singularComplex (U ∩ V : Set X))
        n)
    (hz₁ :
      ((SingularMayerVietoris.leftMap U V).f n).hom z₁.1 =
        ((SingularMayerVietoris.middleComplex U V).d (n + 1) n).hom z₂) :
    SingularMayerVietoris.connectingHomomorphism U V hU hV hcover n
        (SingularMayerVietoris.ModuleHomology.cycleClass (FirstHurewicz.singularComplex X) (n + 1)
          (SingularMayerVietoris.ModuleHomology.mapCycles
            (SingularMayerVietoris.smallInclusion U V) (n + 1) c)) =
      SingularMayerVietoris.ModuleHomology.cycleClass
        (FirstHurewicz.singularComplex (U ∩ V : Set X)) n z₁ := by
  rw [← SingularMayerVietoris.ModuleHomology.homologyMap_cycleClass]
  change
    SingularMayerVietoris.connectingHomomorphism U V hU hV hcover n
        (SingularMayerVietoris.smallHomologyComparison U V (n + 1)
          (SingularMayerVietoris.ModuleHomology.cycleClass
            (SingularMayerVietoris.smallComplex U V) (n + 1) c)) =
      _
  rw [SingularMayerVietoris.connectingHomomorphism_comparison]
  exact smallConnectingMap_cycleClass U V n c z₂ hz₂ z₁ hz₁
private def PeriodTorusHigherHomology.pointCycle {X : Type} [TopologicalSpace X] (x : X) :
    SingularMayerVietoris.ModuleHomology.Cycle (FirstHurewicz.singularComplex X) 0 :=
  SingularMayerVietoris.ModuleHomology.mkCycle (FirstHurewicz.singularComplex X) 0
    (FirstHurewicz.simplexChain X 0 (ContinuousMap.const (FirstHurewicz.Simplex 0) x))
    (by
      have h := (FirstHurewicz.singularComplex X).shape 0 0 (by simp)
      exact
        congrArg
          (fun f =>
            f.hom
              (FirstHurewicz.simplexChain X 0 (ContinuousMap.const (FirstHurewicz.Simplex 0) x)))
          h)
@[simp]
private theorem PeriodTorusHigherHomology.pointCycle_val {X : Type} [TopologicalSpace X] (x : X) :
    (pointCycle x).1 =
      FirstHurewicz.simplexChain X 0 (ContinuousMap.const (FirstHurewicz.Simplex 0) x) :=
  rfl
private def PeriodTorusHigherHomology.pointClass {X : Type} [TopologicalSpace X] (x : X) :
    SingularMayerVietoris.SingularHomology X 0 :=
  SingularMayerVietoris.ModuleHomology.cycleClass (FirstHurewicz.singularComplex X) 0
    (pointCycle x)
@[simp]
private theorem PeriodTorusHigherHomology.mapCycles_pointCycle {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (x : X) :
    SingularMayerVietoris.ModuleHomology.mapCycles (FirstHurewicz.singularChainMap f) 0
        (pointCycle x) =
      pointCycle (f x) := by
  apply Subtype.ext
  rw [SingularMayerVietoris.ModuleHomology.mapCycles_val, pointCycle_val, pointCycle_val]
  change
    FirstHurewicz.inducedChain f 0
        (FirstHurewicz.simplexChain X 0 (ContinuousMap.const (FirstHurewicz.Simplex 0) x)) =
      _
  rw [FirstHurewicz.inducedChain_simplex]
  apply congrArg (FirstHurewicz.simplexChain Y 0)
  apply ContinuousMap.ext
  intro t
  rfl
@[simp]
private theorem
    PeriodTorusHigherHomology.singularHomologyMap_pointClass {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (x : X) :
    SingularMayerVietoris.singularHomologyMap f 0 (pointClass x) = pointClass (f x) := by
  change
    (HomologicalComplex.homologyMap (FirstHurewicz.singularChainMap f) 0).hom
        (SingularMayerVietoris.ModuleHomology.cycleClass (FirstHurewicz.singularComplex X) 0
          (pointCycle x)) =
      _
  rw [SingularMayerVietoris.ModuleHomology.homologyMap_cycleClass, mapCycles_pointCycle]
  rfl
private def PeriodTorusHigherHomology.pointCycleLift_mo1973_4686 {X : Type} [TopologicalSpace X]
    (x : X) : ModuleCat.of ℤ ℤ ⟶ (FirstHurewicz.singularComplex X).cycles 0 :=
  (FirstHurewicz.singularComplex X).liftCycles
    ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ)
      (FirstHurewicz.simplexIndex X 0 (ContinuousMap.const (FirstHurewicz.Simplex 0) x)))
    0 (by simp) (by simp)
private theorem PeriodTorusHigherHomology.pointClass_eq_pointCycleLift_mo1973_4687 {X : Type}
    [TopologicalSpace X] (x : X) :
    pointClass x =
      (FirstHurewicz.singularComplex X).homologyπ 0 ((pointCycleLift_mo1973_4686 x).hom 1) := by
  rw [pointClass, SingularMayerVietoris.ModuleHomology.cycleClass_eq_homologyClassOfCycle,
    SingularMayerVietoris.homologyClassOfCycle]
  apply congrArg ((FirstHurewicz.singularComplex X).homologyπ 0).hom
  apply
    (ModuleCat.mono_iff_injective ((FirstHurewicz.singularComplex X).iCycles 0)).mp inferInstance
  have h₁ :=
    (FirstHurewicz.singularComplex X).i_cyclesMk (pointCycle x).1 (0 - 1)
      (SingularMayerVietoris.ModuleHomology.next_nat 0)
      (SingularMayerVietoris.ModuleHomology.cycle_condition (FirstHurewicz.singularComplex X) 0
        (pointCycle x))
  have h₂ :=
    congrArg (fun f => f.hom 1)
      ((FirstHurewicz.singularComplex X).liftCycles_i
        ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ)
          (FirstHurewicz.simplexIndex X 0 (ContinuousMap.const (FirstHurewicz.Simplex 0) x)))
        0 (by simp) (by simp))
  exact h₁.trans h₂.symm
@[simp]
private theorem PeriodTorusHigherHomology.pointClass_augmentation {X : Type} [TopologicalSpace X]
    (x : X) : ((TopCat.of X).singularHomology₀ε (ModuleCat.of ℤ ℤ)).hom (pointClass x) = 1 := by
  rw [pointClass_eq_pointCycleLift_mo1973_4687]
  exact
    congrArg (fun f => f.hom 1)
      ((TopCat.toSSet.obj (TopCat.of X)).liftCycles_ιChainComplex_homologyπ_homology₀ε
        (ModuleCat.of ℤ ℤ)
        (FirstHurewicz.simplexIndex X 0 (ContinuousMap.const (FirstHurewicz.Simplex 0) x)))
@[simp]
private theorem PeriodTorusHigherHomology.connectedHomologyZeroEquiv_pointClass {X : Type}
    [TopologicalSpace X] [PathConnectedSpace X] (x : X) :
    connectedHomologyZeroEquiv X (pointClass x) = 1 :=
  pointClass_augmentation x
private theorem PeriodTorusHigherHomology.eq_zsmul_pointClass {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) (a : SingularMayerVietoris.SingularHomology X 0) :
    a = connectedHomologyZeroEquiv X a • pointClass x := by
  apply (connectedHomologyZeroEquiv X).injective
  rw [map_zsmul, connectedHomologyZeroEquiv_pointClass, zsmul_eq_mul, mul_one]
  simp
private theorem PeriodTorusHigherHomology.connectedHomologyZeroEquiv_natural {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : C(X, Y)) (a : SingularMayerVietoris.SingularHomology X 0) :
    connectedHomologyZeroEquiv Y (SingularMayerVietoris.singularHomologyMap f 0 a) =
      connectedHomologyZeroEquiv X a := by
  let x : X := Classical.arbitrary X
  calc
    connectedHomologyZeroEquiv Y (SingularMayerVietoris.singularHomologyMap f 0 a) =
        connectedHomologyZeroEquiv Y
          (SingularMayerVietoris.singularHomologyMap f 0
            (connectedHomologyZeroEquiv X a • pointClass x)) :=
      congrArg
        (fun b => connectedHomologyZeroEquiv Y (SingularMayerVietoris.singularHomologyMap f 0 b))
        (eq_zsmul_pointClass x a)
    _ = connectedHomologyZeroEquiv X a := by
      rw [map_zsmul, map_zsmul, singularHomologyMap_pointClass,
        connectedHomologyZeroEquiv_pointClass, zsmul_eq_mul, mul_one]
      simp
private def PeriodTorusHigherHomology.trivialFirstEquiv_mo1973_4693 (A B : Type*) [AddCommGroup A]
    [AddCommGroup B] [Module ℤ B] [Subsingleton A] : (A × B) ≃ₗ[ℤ] B :=
  ({    toFun a := a.2
        invFun b := (0, b)
        left_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
        right_inv _ := rfl
        map_add' _ _ := rfl } : (A × B) ≃+ B).toIntLinearEquiv
def PeriodTorusHigherHomology.circleHomologyOneEquiv :
    SingularMayerVietoris.SingularHomology (PeriodTorusHigherHomology.CircleTopology.Circle)
        1 ≃ₗ[ℤ]
      ℤ := by
  letI := point_homology_subsingleton 1 (by decide)
  exact
    ((homeomorphHomologyEquiv
              (Homeomorph.prodUnique (PeriodTorusHigherHomology.CircleTopology.Circle) Unit).symm
              1).trans
          (circleProductHomologyEquiv Unit 0)).trans
      ((trivialFirstEquiv_mo1973_4693 (SingularMayerVietoris.SingularHomology Unit 1)
            (SingularMayerVietoris.SingularHomology Unit 0)).trans
        pointHomologyZeroEquiv)
private theorem PeriodTorusHigherHomology.circleHomologyOneEquiv_apply
    (a :
      SingularMayerVietoris.SingularHomology (PeriodTorusHigherHomology.CircleTopology.Circle)
        1) :
    circleHomologyOneEquiv a =
      pointHomologyZeroEquiv
        (circleBoundary Unit 0
          (homeomorphHomologyEquiv
            (Homeomorph.prodUnique (PeriodTorusHigherHomology.CircleTopology.Circle) Unit).symm 1
            a)) :=
  rfl
private theorem PeriodTorusHigherHomology.circle_homology_subsingleton (n : ℕ) :
    Subsingleton
      (SingularMayerVietoris.SingularHomology (PeriodTorusHigherHomology.CircleTopology.Circle)
        (n + 2)) := by
  let := point_homology_subsingleton (n + 2) (Nat.succ_ne_zero _)
  let := point_homology_subsingleton (n + 1) (Nat.succ_ne_zero _)
  exact
    ((homeomorphHomologyEquiv
            (Homeomorph.prodUnique (PeriodTorusHigherHomology.CircleTopology.Circle) Unit).symm
            (n + 2)).trans
        (circleProductHomologyEquiv Unit (n + 1))).injective.subsingleton
end Mathoverflow1973
end
end
section
open Set Function Filter Manifold Topology
open scoped BigOperators CategoryTheory Complex.UnitDisc ComplexConjugate ContDiff ContinuousMap
  Convolution ENNReal EuclideanSpace Fin.NatCast InnerProductSpace Interval Matrix MatrixGroups
  Modular NNReal Pointwise RealInnerProductSpace TensorProduct UniformConvergence Uniformity
  UpperHalfPlane
universe u v
noncomputable section
namespace Mathoverflow1973
private def SphereHomology.unitCircleHomologyOneEquiv :
    SingularMayerVietoris.SingularHomology _root_.Circle 1 ≃ₗ[ℤ] ℤ :=
  (unitCircleHomologyEquiv 1).trans PeriodTorusHigherHomology.circleHomologyOneEquiv
private theorem SphereHomology.unitCircle_homology_subsingleton (n : ℕ) :
    Subsingleton (SingularMayerVietoris.SingularHomology _root_.Circle (n + 2)) := by
  let := PeriodTorusHigherHomology.circle_homology_subsingleton n
  exact (unitCircleHomologyEquiv (n + 2)).injective.subsingleton
private def SphereHomology.sphereCircleHomologyOneEquiv :
    SingularMayerVietoris.SingularHomology (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        1 ≃ₗ[ℤ]
      ℤ :=
  (sphereCircleHomologyEquiv 1).trans unitCircleHomologyOneEquiv
theorem SphereHomology.sphereCircle_homology_subsingleton (n : ℕ) :
    Subsingleton
      (SingularMayerVietoris.SingularHomology (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (n + 2)) := by
  let := unitCircle_homology_subsingleton n
  exact (sphereCircleHomologyEquiv (n + 2)).injective.subsingleton
end Mathoverflow1973
end
end
section
lemma stdSimplex.continuous_weights_apply (S : Type*) [Semiring S] [PartialOrder S] [TopologicalSpace S]
    {ι : Type*} [Fintype ι] (i : ι) : Continuous (fun p : stdSimplex S ι ↦ p.val i) :=
  (continuous_apply i).comp continuous_subtype_val
lemma stdSimplex.isEmbedding_toFun_comp_weights (S : Type*) [Semiring S] [PartialOrder S] [TopologicalSpace S]
    (ι : Type*) [Fintype ι] : Topology.IsEmbedding (fun p : stdSimplex S ι ↦ p.val) :=
  Topology.IsEmbedding.subtypeVal
open Convexity Finset Set Topology
namespace Submission.Lib.SphereRealization
noncomputable section
abbrev PositiveSimplex (n : ℕ) := {p : stdSimplex ℝ (Fin (n + 1)) // ∀ i, 0 < p.val i}
private def weight {n : ℕ} (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons 1 (fun i ↦ Real.exp (x i))
private theorem weight_pos {n : ℕ} (x : Fin n → ℝ) (i) : 0 < weight x i :=
  Fin.cases (by simp [weight]) (fun j ↦ by simp [weight, Real.exp_pos]) i
private theorem sum_weight_pos {n : ℕ} (x : Fin n → ℝ) : 0 < ∑ i, weight x i :=
  sum_pos (fun i _ ↦ weight_pos x i) univ_nonempty
private def normalizeWeights {n : ℕ} (x : Fin n → ℝ) : PositiveSimplex n := by
  classical
  let s := ∑ i, weight x i
  let p : Fin (n + 1) → ℝ := fun i ↦ weight x i / s
  let w := p
  have hw (i) : 0 < w i := div_pos (weight_pos x i) (sum_weight_pos x)
  refine ⟨⟨w, fun i ↦ (hw i).le, ?_⟩, hw⟩
  change ∑ i, weight x i / s = 1
  rw [← Finset.sum_div, div_self (sum_weight_pos x).ne']
private def logRatio {n : ℕ} (p : PositiveSimplex n) (i : Fin n) : ℝ :=
  Real.log (p.val.val i.succ / p.val.val 0)
def positiveSimplexHomeomorph (n : ℕ) : (Fin n → ℝ) ≃ₜ PositiveSimplex n where
  toFun := normalizeWeights
  invFun := logRatio
  left_inv x := by
    funext i
    change Real.log ((weight x i.succ / ∑ j, weight x j) / (weight x 0 / ∑ j, weight x j)) = _
    rw [div_div_div_cancel_right₀ (sum_weight_pos x).ne']
    simp [weight]
  right_inv p := by
    have h (i : Fin (n + 1)) : weight (logRatio p) i = p.val.val i / p.val.val 0 := by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [weight, (p.prop 0).ne']
      · simp [weight, logRatio, Real.exp_log (div_pos (p.prop _) (p.prop 0))]
    apply Subtype.ext
    apply stdSimplex.ext
    ext i
    change weight (logRatio p) i / (∑ j, weight (logRatio p) j) = _
    simp_rw [h]
    rw [← Finset.sum_div, p.val.property.2, div_div_div_cancel_right₀ (p.prop 0).ne', div_one] <;> rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (stdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
    apply continuous_pi
    intro i
    have hw (j : Fin (n + 1)) : Continuous (fun x : Fin n → ℝ ↦ weight x j) := by
      refine Fin.cases (by simpa [weight] using (continuous_const : Continuous (fun _ : Fin n → ℝ ↦ (1 : ℝ)))) ?_ j
      intro k
      simpa [weight, Function.comp_def] using (Real.continuous_exp.comp (continuous_apply k))
    exact (hw i).div (continuous_finsetSum _ (fun j _ ↦ hw j)) (fun x ↦ (sum_weight_pos x).ne')
  continuous_invFun := by
    apply continuous_pi
    intro i
    exact (((stdSimplex.continuous_weights_apply ℝ i.succ).comp continuous_subtype_val).div
      ((stdSimplex.continuous_weights_apply ℝ 0).comp continuous_subtype_val)
      (fun p ↦ (p.prop 0).ne')).log (fun p ↦ (div_pos (p.prop _) (p.prop _)).ne')
private def collapseComplement {K : Type*} (U : Set K) (x : K) : OnePoint U := by
  classical
  exact if hx : x ∈ U then (⟨x, hx⟩ : U) else OnePoint.infty
private theorem preimage_collapseComplement {K : Type*} (U : Set K) (s : Set (OnePoint U))
    (h : OnePoint.infty ∉ s) :
    collapseComplement U ⁻¹' s = Subtype.val '' (((↑) : U → OnePoint U) ⁻¹' s) := by
  classical
  ext x
  by_cases hx : x ∈ U
  · constructor
    · exact fun h' ↦ ⟨⟨x, hx⟩, by simpa [collapseComplement, hx] using h', rfl⟩
    · rintro ⟨⟨_, hp⟩, h', rfl⟩
      simpa [collapseComplement, hp] using h'
  · constructor
    · intro h'
      exact (h (by simpa [collapseComplement, hx] using h')).elim
    · rintro ⟨y, _, rfl⟩
      exact (hx y.prop).elim
private theorem continuous_collapseComplement {K : Type*} [TopologicalSpace K] [T2Space K]
    {U : Set K} (hU : IsOpen U) : Continuous (collapseComplement U) := by
  apply continuous_def.mpr
  intro s hs
  by_cases hin : OnePoint.infty ∈ s
  · apply isClosed_compl_iff.mp
    rw [← preimage_compl, preimage_collapseComplement U _ (notMem_compl_iff.mpr hin)]
    apply IsCompact.isClosed
    apply IsCompact.image _ continuous_subtype_val
    exact ((OnePoint.isOpen_iff_of_mem hin).mp hs).2
  · rw [preimage_collapseComplement U s hin]
    exact hU.isOpenEmbedding_subtypeVal.isOpenMap _ ((OnePoint.isOpen_iff_of_notMem hin).mp hs)
private def positiveSet (n : ℕ) : Set (stdSimplex ℝ (Fin (n + 1))) := {p | ∀ i, 0 < p.val i}
private theorem isOpen_positiveSet (n : ℕ) : IsOpen (positiveSet n) := by
  change IsOpen {p : stdSimplex ℝ (Fin (n + 1)) | ∀ i, 0 < p.val i}
  simp_rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (stdSimplex.continuous_weights_apply ℝ i)
abbrev UnitSphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
private def positiveCompactificationSphere (n : ℕ) : OnePoint (positiveSet n) ≃ₜ UnitSphere n :=
  (positiveSimplexHomeomorph n).symm.onePointCongr.trans
    (onePointEquivSphereOfFinrankEq (by simp))
def simplexSphereMap (n : ℕ) : C(stdSimplex ℝ (Fin (n + 1)), UnitSphere n) := by
  letI : T2Space (stdSimplex ℝ (Fin (n + 1))) :=
    (stdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  exact ⟨fun p ↦ positiveCompactificationSphere n (collapseComplement (positiveSet n) p),
    (positiveCompactificationSphere n).continuous.comp (continuous_collapseComplement (isOpen_positiveSet n))⟩
private theorem simplexSphereMap_eq_iff (n : ℕ) (p q : stdSimplex ℝ (Fin (n + 1))) :
    simplexSphereMap n p = simplexSphereMap n q ↔
      p = q ∨ (p ∉ positiveSet n ∧ q ∉ positiveSet n) := by
  classical
  change positiveCompactificationSphere n _ = positiveCompactificationSphere n _ ↔ _
  rw [(positiveCompactificationSphere n).injective.eq_iff]
  by_cases hp : p ∈ positiveSet n <;> by_cases hq : q ∈ positiveSet n
  · simp [collapseComplement, hp, hq]
  · have h : p ≠ q := fun h ↦ hq (h ▸ hp)
    simp [collapseComplement, hp, hq, h]
  · have h : p ≠ q := fun h ↦ hp (h ▸ hq)
    simp [collapseComplement, hp, hq, h]
  · simp [collapseComplement, hp, hq]
theorem isQuotientMap_simplexSphereMap (n : ℕ) : IsQuotientMap (simplexSphereMap (n + 1)) := by
  let q := simplexSphereMap (n + 1)
  apply q.continuous.isClosedMap.isQuotientMap q.continuous
  intro x
  obtain ⟨y, rfl⟩ := (positiveCompactificationSphere (n + 1)).surjective x
  induction y using OnePoint.rec with
  | infty =>
    let v : stdSimplex ℝ (Fin (n + 1 + 1)) := stdSimplex.vertex 0
    have hv : v ∉ positiveSet (n + 1) := by
      intro h
      have he := h (Fin.succ 0)
      simp [v, stdSimplex.vertex] at he
    exact ⟨v, by simp [q, simplexSphereMap, collapseComplement, hv]⟩
  | coe p =>
    exact ⟨p.val, by simp [q, simplexSphereMap, collapseComplement, p.prop]⟩
end
end Submission.Lib.SphereRealization
end
section
namespace Submission.Lib.CubicalLoopPowers
open Set Metric Topology
open SphereRealization
open scoped unitInterval OnePoint
noncomputable section
variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
variable {N : Type*} [DecidableEq N] [Nonempty N]
abbrev cubeClass (a : GenLoop N G 1) : HomotopyGroup N G 1 := ⟦a⟧
def pointwiseMul (a b : GenLoop N G 1) : GenLoop N G 1 :=
  ⟨a.val * b.val, fun u hu ↦ by simp [a.property u hu, b.property u hu]⟩
theorem pointwise_mul_class (a b : GenLoop N G 1) :
    cubeClass (pointwiseMul a b) = cubeClass a * cubeClass b := by
  let i := Classical.arbitrary N
  let c : GenLoop N G 1 := GenLoop.const
  let L := GenLoop.transAt i c a
  let R := GenLoop.transAt i b c
  have hL : cubeClass L = cubeClass a :=
    (HomotopyGroup.mul_spec (i := i) (p := a) (q := c)).symm.trans (mul_one _)
  have hR : cubeClass R = cubeClass b :=
    (HomotopyGroup.mul_spec (i := i) (p := c) (q := b)).symm.trans (one_mul _)
  obtain ⟨H⟩ := Quotient.exact hL.symm
  obtain ⟨K⟩ := Quotient.exact hR.symm
  have hmul : cubeClass (pointwiseMul a b) = cubeClass (pointwiseMul L R) := by
    apply Quotient.sound
    exact ⟨{
      toFun := fun z ↦ H z * K z
      continuous_toFun := H.continuous.mul K.continuous
      map_zero_left := fun z ↦ congrArg₂ (· * ·) (H.apply_zero z) (K.apply_zero z)
      map_one_left := fun z ↦ congrArg₂ (· * ·) (H.apply_one z) (K.apply_one z)
      prop' := fun t z hz ↦ congrArg₂ (· * ·) (H.eq_fst t hz) (K.eq_fst t hz) }⟩
  refine hmul.trans (Eq.trans ?_ (HomotopyGroup.mul_spec (i := i) (p := a) (q := b)).symm)
  apply congrArg Quotient.mk''
  apply GenLoop.ext
  intro z
  change GenLoop.transAt i c a z * GenLoop.transAt i b c z = GenLoop.transAt i b a z
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs
  · exact one_mul _
  · exact mul_one _
def pointwisePow (a : GenLoop N G 1) (d : ℕ) : GenLoop N G 1 :=
  ⟨a.val ^ d, fun u hu ↦ by simp [a.property u hu]⟩
theorem pointwise_pow_class (a : GenLoop N G 1) (d : ℕ) :
    cubeClass (pointwisePow a d) = cubeClass a ^ d := by
  induction d with
  | zero =>
    rw [pow_zero]
    exact congrArg Quotient.mk'' (GenLoop.ext _ _ fun u ↦ pow_zero (a u))
  | succ d ih =>
    rw [pow_succ, ← ih, ← pointwise_mul_class]
    apply congrArg Quotient.mk''
    apply GenLoop.ext
    exact fun u ↦ pow_succ (a u) d
private def openCube (n : ℕ) : Set (Fin n → I) :=
  {u | ∀ i, 0 < (u i : ℝ) ∧ (u i : ℝ) < 1}
private theorem isOpen_openCube (n : ℕ) : IsOpen (openCube n) := by
  change IsOpen {u : Fin n → I | ∀ i, (u i : ℝ) ∈ Ioo 0 1}
  simp_rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (continuous_subtype_val.comp (continuous_apply i))
private theorem outside_iff {n : ℕ} {u : Fin n → I} :
    u ∉ openCube n ↔ u ∈ Cube.boundary (Fin n) := by
  change (¬ ∀ i, 0 < (u i : ℝ) ∧ (u i : ℝ) < 1) ↔ ∃ i, u i = 0 ∨ u i = 1
  push Not
  constructor
  · rintro ⟨i, h⟩
    by_cases hz : (u i : ℝ) = 0
    · exact ⟨i, Or.inl (Subtype.ext hz)⟩
    · exact ⟨i, Or.inr (Subtype.ext (le_antisymm (u i).2.2 (h (lt_of_le_of_ne (u i).2.1 (Ne.symm hz)))))⟩
  · rintro ⟨i, hi | hi⟩ <;> exact ⟨i, by simp [hi]⟩
private def openCubeUnitBall (n : ℕ) : openCube n ≃ₜ ball (0 : Fin n → ℝ) 1 where
  toFun u := ⟨fun i ↦ 2 * (u.val i : ℝ) - 1, by
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
    intro i
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [(u.prop i).1, (u.prop i).2]⟩
  invFun v := by
    have h (i) := abs_lt.mp ((pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp v.prop) i)
    exact ⟨fun i ↦ ⟨(v.val i + 1) / 2, by constructor <;> linarith [(h i).1, (h i).2]⟩,
      fun i ↦ by change 0 < (v.val i + 1) / 2 ∧ (v.val i + 1) / 2 < 1
                 constructor <;> linarith [(h i).1, (h i).2]⟩
  left_inv u := by apply Subtype.ext; funext i; apply Subtype.ext; dsimp; ring
  right_inv v := by apply Subtype.ext; funext i; dsimp; ring
  continuous_toFun := (continuous_pi fun i ↦ (continuous_const.mul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val))).sub continuous_const).subtype_mk _
  continuous_invFun := (continuous_pi fun i ↦
    ((((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const _).subtype_mk _).subtype_mk _
theorem exists_cube_sphere (n : ℕ) :
    ∃ (q : C(Fin (n+1) → I, UnitSphere (n+1))) (b : UnitSphere (n+1)),
      IsQuotientMap q ∧ (∀ u ∈ Cube.boundary _, q u = b) ∧
      ∀ u v, q u = q v → u = v ∨ u ∈ Cube.boundary _ ∧ v ∈ Cube.boundary _ := by
  classical
  let e := ((openCubeUnitBall (n+1)).trans Homeomorph.unitBall.symm).onePointCongr.trans
    (onePointEquivSphereOfFinrankEq (ι := Fin (n+1+1)) (by simp))
  let q : C(Fin (n+1) → I, UnitSphere (n+1)) :=
    ⟨e ∘ collapseComplement (openCube _), e.continuous.comp (continuous_collapseComplement (isOpen_openCube _))⟩
  have out (u) (hu : u ∉ openCube (n+1)) : q u = e ∞ := by simp [q, collapseComplement, hu]
  have ins (u) (hu : u ∈ openCube (n+1)) : q u = e (OnePoint.some ⟨u,hu⟩) := by
    simp [q, collapseComplement, hu]
  refine ⟨q, e ∞, q.continuous.isClosedMap.isQuotientMap q.continuous ?_,
    fun u hu ↦ out u (outside_iff.mpr hu), ?_⟩
  · intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    induction z using OnePoint.rec with
    | infty => exact ⟨0, out _ (outside_iff.mpr ⟨0, Or.inl rfl⟩)⟩
    | coe x => exact ⟨x.val, ins _ x.prop⟩
  · intro u v huv
    by_cases hu : u ∈ openCube (n+1) <;> by_cases hv : v ∈ openCube (n+1)
    · rw [ins _ hu, ins _ hv] at huv
      exact Or.inl (congrArg Subtype.val (OnePoint.coe_injective (e.injective huv)))
    · rw [ins _ hu, out _ hv] at huv
      exact (OnePoint.coe_ne_infty _ (e.injective huv)).elim
    · rw [out _ hu, ins _ hv] at huv
      exact (OnePoint.infty_ne_coe _ (e.injective huv)).elim
    · exact Or.inr ⟨outside_iff.mp hu, outside_iff.mp hv⟩
theorem torsion_of_sphere_power (n : ℕ)
    (h : ∀ f : C(UnitSphere (n+1), G), ∃ d : ℕ, 0 < d ∧ (f ^ d).Homotopic 1)
    (a : HomotopyGroup.Pi (n+1) G 1) : IsOfFinOrder a := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  obtain ⟨q, b, hq, hb, hs⟩ := exists_cube_sphere n
  have hf : Function.FactorsThrough p.val q := by
    intro u v huv
    rcases hs _ _ huv with rfl | ⟨hu, hv⟩
    · rfl
    · exact (p.property _ hu).trans (p.property _ hv).symm
  let f := hq.lift p.val hf
  have he (u) : f (q u) = p u := DFunLike.congr_fun (hq.lift_comp p.val hf) u
  have h0 : (0 : Fin (n+1) → I) ∈ Cube.boundary _ := ⟨0, Or.inl rfl⟩
  have hfb : f b = 1 := by rw [← hb 0 h0, he]; exact p.property 0 h0
  obtain ⟨d, hd, ⟨H⟩⟩ := h f
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd, ?_⟩
  change cubeClass p ^ d = 1
  rw [← pointwise_pow_class]
  apply Quotient.sound
  refine ⟨{
    toFun := fun z ↦ H (z.1, q z.2) / H (z.1, b)
    continuous_toFun := (H.continuous.comp (continuous_fst.prodMk (q.continuous.comp continuous_snd))).div'
      (H.continuous.comp (continuous_fst.prodMk continuous_const))
    map_zero_left := fun u ↦ by simp [pointwisePow, he, hfb]
    map_one_left := fun u ↦ by simp
    prop' := fun t u hu ↦ by simp [hb u hu, pointwisePow, p.property u hu] }⟩
end
end Submission.Lib.CubicalLoopPowers
end
section
namespace Submission.Lib.SingularCocycles
open CategoryTheory CategoryTheory.Limits
abbrev integerCoefficients := ModuleCat.of ℤ ℤ
noncomputable abbrev linearization (X : SSet.{0}) : SimplicialObject (ModuleCat ℤ) :=
  X ⋙ sigmaConst.obj integerCoefficients
end Submission.Lib.SingularCocycles
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive AlgebraicTopology
open scoped Simplicial DoldKan
open Submission.Lib.SingularCocycles
namespace Submission.Obl.Configuration__existsPoweredPairDirection
noncomputable section
variable (X : SSet.{0})
def chainCoeffs (n : ℕ) :
    (X.chainComplex integerCoefficients).X n ⟶ ModuleCat.of ℤ (X _⦋n⦌ →₀ ℤ) :=
  Sigma.desc fun x ↦ ModuleCat.ofHom (Finsupp.lsingle x)
theorem chainCoeffs_gen {n : ℕ} (x : X _⦋n⦌) :
    X.ιChainComplex (R := integerCoefficients) x ≫ chainCoeffs X n =
      ModuleCat.ofHom (Finsupp.lsingle x) := by
  exact Sigma.ι_desc _ _
theorem gen_face {n : ℕ} (x : X _⦋n+1⦌) (i : Fin (n+2)) :
    X.ιChainComplex (R := integerCoefficients) x ≫ (linearization X).δ i =
      X.ιChainComplex (X.δ i x) := by
  change Sigma.ι (fun _ : X _⦋n+1⦌ ↦ integerCoefficients) x ≫
    (sigmaConst.obj integerCoefficients).map (X.δ i) =
    Sigma.ι (fun _ : X _⦋n⦌ ↦ integerCoefficients) (X.δ i x)
  simp
theorem chainCoeffs_face {n : ℕ} (i : Fin (n+2)) :
    (linearization X).δ i ≫ chainCoeffs X n =
      chainCoeffs X (n+1) ≫ ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ (X.δ i)) := by
  apply SSet.chainComplex_hom_ext (X := X) (R := integerCoefficients)
  intro x
  erw [← Category.assoc, gen_face, chainCoeffs_gen, ← Category.assoc, chainCoeffs_gen]
  apply ConcreteCategory.hom_ext
  intro z
  change Finsupp.single _ z = Finsupp.mapDomain _ (Finsupp.single _ z)
  simp
theorem normalized_filler {n : ℕ}
    (x y : X _⦋n+1⦌) (hxy : ∀ i, X.δ i x = X.δ i y)
    (hz : Subsingleton ↥((X.chainComplex integerCoefficients).homology (n+1))) :
    ∃ B : X _⦋n+2⦌ →₀ ℤ,
      Finsupp.mapDomain (X.δ 0) B = Finsupp.single x 1 - Finsupp.single y 1 ∧
      ∀ i : Fin (n+2), Finsupp.mapDomain (X.δ i.succ) B = 0 := by
  classical
  let C := X.chainComplex integerCoefficients
  let A := linearization X
  let φ : integerCoefficients ⟶ A _⦋n+1⦌ :=
    X.ιChainComplex (R := integerCoefficients) x - X.ιChainComplex y
  have hφ (i : Fin (n+2)) : φ ≫ A.δ i = 0 := by
    unfold φ A
    erw [sub_comp,gen_face,gen_face,hxy,sub_self]
  have hφd : φ ≫ C.d (n+1) n = 0 := by
    change φ ≫ (AlternatingFaceMapComplex.obj A).d (n+1) n = 0
    simp [AlternatingFaceMapComplex.obj_d_eq, comp_sum, hφ]
  have hex := (C.exactAt_iff_isZero_homology (n+1)).mpr
    (ModuleCat.isZero_iff_subsingleton.mpr hz)
  rw [C.exactAt_iff' (n+2) (n+1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hex
  obtain ⟨w, hw⟩ := hex (φ 1) (CategoryTheory.congr_fun hφd 1)
  change (C.d (n+2) (n+1)) w = φ 1 at hw
  let P : C ⟶ C := DoldKan.P (X := A) (n+2)
  have hfix : φ ≫ P.f (n+1) = φ :=
    DoldKan.HigherFacesVanish.comp_P_eq_self (X := A) (fun j _ ↦ hφ j.succ)
  have hbd : (C.d (n+2) (n+1)) ((P.f (n+2)) w) = φ 1 := by
    calc
      _ = (P.f (n+1)) ((C.d (n+2) (n+1)) w) := CategoryTheory.congr_fun (P.comm _ _) w
      _ = _ := by rw [hw]; exact CategoryTheory.congr_fun hfix 1
  have hpf (j : Fin (n+2)) : P.f (n+2) ≫ A.δ j.succ = 0 :=
    DoldKan.HigherFacesVanish.of_P (X := A) (n+2) (n+1) j (by omega)
  have hzero : P.f (n+2) ≫ C.d (n+2) (n+1) = P.f (n+2) ≫ A.δ 0 := by
    change P.f (n+2) ≫ (AlternatingFaceMapComplex.obj A).d (n+2) (n+1) = _
    let p : A _⦋n+2⦌ ⟶ A _⦋n+2⦌ := P.f (n+2)
    change ∀ j : Fin (n+2), p ≫ A.δ j.succ = 0 at hpf
    rw [AlternatingFaceMapComplex.obj_d_eq]
    change p ≫ (∑ i : Fin (n+3), (-1:ℤ) ^ i.val • A.δ i) = p ≫ A.δ 0
    rw [comp_sum, Fin.sum_univ_succ]
    simp only [comp_zsmul, hpf, smul_zero, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_smul]
  let b := (P.f (n+2)) w
  have hb0 : (A.δ 0) b = φ 1 := (CategoryTheory.congr_fun hzero w).symm.trans hbd
  have hbi (j : Fin (n+2)) : (A.δ j.succ) b = 0 := CategoryTheory.congr_fun (hpf j) w
  have readFace (i : Fin (n+3)) : Finsupp.mapDomain (X.δ i) ((chainCoeffs X _) b) =
      (chainCoeffs X _) ((A.δ i) b) := (CategoryTheory.congr_fun (chainCoeffs_face X i) b).symm
  refine ⟨(chainCoeffs X _) b, ?_, ?_⟩
  · rw [readFace, hb0]
    have hgen (z : X _⦋n+1⦌) : (chainCoeffs X _) ((X.ιChainComplex (R := integerCoefficients) z) 1) = Finsupp.single z 1 :=
      CategoryTheory.congr_fun (chainCoeffs_gen X z) 1
    change (chainCoeffs X _) ((X.ιChainComplex (R := integerCoefficients) x) 1 - (X.ιChainComplex (R := integerCoefficients) y) 1) = _
    rw [map_sub, hgen, hgen]
  · intro j
    rw [readFace, hbi]
    exact (chainCoeffs X (n+1)).hom.map_zero
end
end Submission.Obl.Configuration__existsPoweredPairDirection
end
section
namespace Submission.Obl.Configuration__existsPoweredPairDirection
noncomputable section
variable {α β M N : Type*}
def tupleSum [Fintype M] (a : M → α) : α →₀ ℤ := ∑ i, Finsupp.single (a i) 1
theorem tupleSum_append {m n : ℕ} (a : Fin m → α) (b : Fin n → α) :
    tupleSum (Fin.append a b) = tupleSum a + tupleSum b := by
  simp only [tupleSum, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
theorem tupleSum_const (m : ℕ) (x : α) :
    tupleSum (fun _ : Fin m ↦ x) = Finsupp.single x (m : ℤ) := by
  simp [tupleSum, Finsupp.smul_single]
theorem signed_tuples (b : α →₀ ℤ) :
    ∃ (m n : ℕ) (p : Fin m → α) (q : Fin n → α), b = tupleSum p - tupleSum q := by
  induction b using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, Fin.elim0, Fin.elim0, by simp⟩
  | add b c hb hc =>
    obtain ⟨m,n,p,q,rfl⟩ := hb
    obtain ⟨l,k,s,t,rfl⟩ := hc
    exact ⟨m+l,n+k,Fin.append p s,Fin.append q t, by simp only [tupleSum_append]; abel⟩
  | single x k =>
    cases k with
    | ofNat m => exact ⟨m,0,fun _ ↦ x, Fin.elim0, by simp [tupleSum]⟩
    | negSucc m => exact ⟨0,m+1,Fin.elim0,fun _ ↦ x, by
        rw [tupleSum_const]
        simp [tupleSum,Int.negSucc_eq,Finsupp.single_neg]⟩
theorem tupleSum_map [Fintype M] (r : α → β) (a : M → α) :
    Finsupp.mapDomain r (tupleSum a) = tupleSum (r ∘ a) := by
  simp [tupleSum, Finsupp.mapDomain_finsetSum]
theorem tupleSum_option [Fintype M] (x : α) (a : M → α) :
    tupleSum (fun i : Option M ↦ i.elim x a) = Finsupp.single x 1 + tupleSum a := by
  rw [tupleSum,Fintype.sum_option]
  rfl
theorem tupleSum_coeff [Fintype M] (a : M → α) (x : α) [Fintype {i // a i = x}] :
    (tupleSum a) x = (Fintype.card {i // a i = x} : ℤ) := by
  classical
  simp [tupleSum, Finsupp.finsetSum_apply, Finsupp.single_apply, Fintype.card_subtype, Finset.sum_boole]
theorem tuple_equiv [Fintype M] [Fintype N] {a : M → α} {b : N → α}
    (h : tupleSum a = tupleSum b) : ∃ e : M ≃ N, ∀ i, a i = b (e i) := by
  classical
  have hc (x : α) : Fintype.card {i // a i = x} = Fintype.card {i // b i = x} := by
    have hh := DFunLike.congr_fun h x
    rw [tupleSum_coeff,tupleSum_coeff] at hh
    exact_mod_cast hh
  let e (x : α) := Fintype.equivOfCardEq (hc x)
  exact ⟨Equiv.ofFiberEquiv e, fun i ↦ (Equiv.ofFiberEquiv_map e i).symm⟩
theorem paired_faces {r : ℕ} (d : Fin (r+2) → β → α) (x y : α)
    (B : β →₀ ℤ)
    (h₀ : Finsupp.mapDomain (d 0) B = Finsupp.single x 1 - Finsupp.single y 1)
    (hs : ∀ i : Fin (r+1), Finsupp.mapDomain (d i.succ) B = 0) :
    ∃ (m : ℕ) (a b : Fin m → β),
      (∃ e : Equiv.Perm (Option (Fin m)), ∀ j : Option (Fin m),
        j.elim y (d 0 ∘ a) = (e j).elim x (d 0 ∘ b)) ∧
      ∀ i : Fin (r+1), ∃ e : Equiv.Perm (Fin m), ∀ j, d i.succ (a j) = d i.succ (b (e j)) := by
  obtain ⟨m,n,a,b,rfl⟩ := signed_tuples B
  simp only [Finsupp.mapDomain_sub,tupleSum_map,sub_eq_zero] at hs
  obtain ⟨e,_⟩ := tuple_equiv (hs 0)
  have hmn : m = n := by simpa using Fintype.card_congr e
  subst n
  refine ⟨m,a,b,tuple_equiv (a := fun j : Option (Fin m) ↦ j.elim y (d 0 ∘ a))
    (b := fun j : Option (Fin m) ↦ j.elim x (d 0 ∘ b)) ?_,fun i ↦ tuple_equiv (hs i)⟩
  rw [tupleSum_option,tupleSum_option]
  simp only [Finsupp.mapDomain_sub,tupleSum_map] at h₀
  rw [sub_eq_sub_iff_add_eq_add] at h₀
  simpa only [add_comm] using h₀
end
end Submission.Obl.Configuration__existsPoweredPairDirection
end
section
namespace Submission.Obl.Configuration__existsPoweredPairDirection
open Set Function Topology
open scoped unitInterval
noncomputable section
abbrev Box (J : Type*) := J → I
abbrev Face (J : Type*) := J → Option Bool
variable {J : Type*}
def tip (b : Bool) : I := if b then 1 else 0
def cell (f : Face J) : Set (Box J) := {x | ∀ j b, f j = some b → x j = tip b}
def clamp (f : Face J) : C(Box J, Box J) where
  toFun x j := match f j with
    | none => x j
    | some b => tip b
  continuous_toFun := continuous_pi fun j ↦ by
    cases f j <;> first | exact continuous_const | exact continuous_apply j
theorem clamp_mem (f : Face J) (x : Box J) : clamp f x ∈ cell f := by
  intro j b h
  simp [clamp,h]
theorem clamp_eq {f : Face J} {x : Box J} (h : x ∈ cell f) : clamp f x = x := by
  funext j
  cases hj : f j with
  | none => simp [clamp,hj]
  | some b => simp [clamp,hj,h j b hj]
variable [Fintype J]
def faceWeight (f : Face J) (x : Box J) : I :=
  ∏ j, match f j with
    | none => 1
    | some true => x j
    | some false => σ (x j)
theorem continuous_faceWeight (f : Face J) : Continuous (faceWeight f) := by
  apply continuous_finsetProd
  intro j _
  cases f j with
  | none => exact continuous_const
  | some b => cases b
              · exact unitInterval.continuous_symm.comp (continuous_apply j)
              · exact continuous_apply j
theorem faceWeight_mem {f : Face J} {x : Box J} (h : x ∈ cell f) : faceWeight f x = 1 := by
  apply Finset.prod_eq_one
  intro j _
  cases hj : f j with
  | none => rfl
  | some b => cases b <;> simp [h j _ hj, tip]
def freeCoords (f : Face J) : Finset J := Finset.univ.filter (fun j ↦ f j = none)
def dimFace (f : Face J) : ℕ := (freeCoords f).card
def walls (f : Face J) : Set (Box J) :=
  {x | ∃ j b, f j = none ∧ x j = tip b}
theorem wall_lower_cell [DecidableEq J] (f : Face J) {x : Box J} (hx : x ∈ cell f) (hb : x ∈ walls f) :
    ∃ e : Face J, dimFace e < dimFace f ∧ x ∈ cell e := by
  obtain ⟨j,b,hj,hxj⟩ := hb
  let e := Function.update f j (some b)
  refine ⟨e, Finset.card_lt_card ?_, ?_⟩
  · refine (Finset.ssubset_iff_of_subset ?_).mpr ?_
    · intro i hi
      simp only [freeCoords,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
      by_cases he : i = j
      · simp [e,he] at hi
      · simpa [e,Function.update_of_ne he] using hi
    · exact ⟨j, by simp [freeCoords,hj], by simp [freeCoords,e]⟩
  · intro i c h
    by_cases he : i = j
    · subst i
      have hc : b = c := by simpa [e] using h
      exact hc ▸ hxj
    · exact hx i c (by simpa [e,Function.update_of_ne he] using h)
theorem clamp_other {f e : Face J} (hne : ¬ cell f ⊆ cell e) {x : Box J} (hx : x ∈ cell e) :
    faceWeight f x = 0 ∨ clamp f x ∈ walls f := by
  classical
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hne
  change ¬ ∀ i b, e i = some b → y i = tip b at hy'
  push Not at hy'
  obtain ⟨j,b,hj,hb⟩ := hy'
  cases h : f j with
  | none =>
    right
    exact ⟨j,b,h, by simpa [clamp,h] using hx j b hj⟩
  | some c =>
    have hne' : c ≠ b := by rintro rfl; exact hb (hy j c h)
    left
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [h,hx j b hj]
    cases b <;> cases c <;> simp_all [tip]
end
end Submission.Obl.Configuration__existsPoweredPairDirection
end
section
open Convexity Finset Set Topology
open scoped unitInterval
namespace Submission.Obl.Configuration__existsPoweredPairDirection
noncomputable section
abbrev Delta (n : ℕ) := stdSimplex ℝ (Fin (n+1))
def mkDelta {n : ℕ} (w : Fin (n+1) → ℝ) (h : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    Delta n :=
  ⟨w,h,hs⟩
def border (n : ℕ) : Set (Delta n) := {p | ∃ i, p.val i = 0}
def faceIn {n : ℕ} (i : Fin (n+2)) : C(Delta n, Delta (n+1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩
theorem face_val {n : ℕ} (i : Fin (n+2)) (p : Delta n) (j : Fin (n+1)) :
    (faceIn i p).val (i.succAbove j) = p.val j := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove p.val (i.succAbove j) = _
  classical
  rw [FunOnFinite.linearMap_apply_apply]
  simp [Fin.succAbove_right_injective.eq_iff,Finset.sum_filter]
theorem face_zero {n : ℕ} (i : Fin (n+2)) (p : Delta n) : (faceIn i p).val i = 0 := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove p.val i = _
  classical
  rw [FunOnFinite.linearMap_apply_apply]
  simp [Fin.succAbove_ne]
theorem faceIn_range {n : ℕ} (i : Fin (n+2)) (p : Delta (n+1)) :
    p ∈ Set.range (faceIn i) ↔ p.val i = 0 := by
  constructor
  · rintro ⟨z,rfl⟩; exact face_zero i z
  intro h
  let z : Delta n := ⟨fun j ↦ p.val (i.succAbove j), fun j ↦ p.property.1 _, by
    have hs := p.property.2
    rw [Fin.sum_univ_succAbove _ i, h, zero_add] at hs
    exact hs⟩
  refine ⟨z,Subtype.ext (funext fun j ↦ ?_)⟩
  by_cases hj : j = i
  · subst j; exact (face_zero i z).trans h.symm
  obtain ⟨k,rfl⟩ := (show j ∈ Set.range i.succAbove by simpa [Fin.range_succAbove] using hj)
  exact face_val _ _ _
theorem faceIn_border {n : ℕ} (i : Fin (n+2)) (p : Delta n) : faceIn i p ∈ border _ :=
  ⟨i, (faceIn_range i _).mp ⟨p,rfl⟩⟩
def maxWeight {n : ℕ} (p : Delta n) := univ.sup' univ_nonempty p.val
theorem le_maxWeight {n : ℕ} (p : Delta n) (i : Fin (n+1)) : p.val i ≤ maxWeight p :=
  Finset.le_sup' (fun i ↦ p.val i) (mem_univ i)
theorem maxWeight_pos {n : ℕ} (p : Delta n) : 0 < maxWeight p := by
  by_contra! h
  have h0 (i : Fin (n+1)) : p.val i = 0 :=
    le_antisymm ((le_maxWeight p i).trans h) (p.property.1 i)
  have := p.property.2
  simp [h0] at this
theorem continuous_maxWeight (n : ℕ) : Continuous (maxWeight (n := n)) := by
  rw [show maxWeight (n := n) = Finset.univ.sup' Finset.univ_nonempty (fun i (p : Delta n) ↦ p.val i) by
    funext p; rw [Finset.sup'_apply]; rfl]
  exact
    (Continuous.finset_sup' (f := fun i (p : Delta n) ↦ p.val i) univ_nonempty
      (fun i _ ↦ stdSimplex.continuous_weights_apply ℝ i))
def toUpper (n : ℕ) : C(Delta n, Box (Fin (n+1))) where
  toFun p i := ⟨p.val i / maxWeight p, div_nonneg (p.property.1 i) (maxWeight_pos p).le,
    (div_le_one (maxWeight_pos p)).mpr (le_maxWeight p i)⟩
  continuous_toFun := continuous_pi fun i ↦ Continuous.subtype_mk
    ((stdSimplex.continuous_weights_apply ℝ i).div (continuous_maxWeight n)
      (fun p ↦ (maxWeight_pos p).ne')) _
theorem toUpper_hits {n : ℕ} (p : Delta n) : ∃ j, toUpper n p j = 1 := by
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' univ_nonempty (fun i ↦ p.val i)
  exact ⟨j, Subtype.ext (show p.val j / maxWeight p = 1 by
    rw [← show maxWeight p = p.val j from hj, div_self (maxWeight_pos p).ne'])⟩
def cubeMass {n : ℕ} (u : Box (Fin (n+1))) : ℝ := ∑ i, (u i : ℝ)
theorem upper_mass {n : ℕ} (u : Box (Fin (n+1))) {j} (h : u j = 1) : 1 ≤ cubeMass u := by
  have hj := Finset.single_le_sum (f := fun i ↦ (u i : ℝ)) (fun i _ ↦ (u i).2.1) (mem_univ j)
  simpa [h,cubeMass] using hj
def extraMass {n : ℕ} (u : Box (Fin (n+1))) := max 1 (cubeMass u) - cubeMass u
def fromCube (n : ℕ) : C(Box (Fin (n+1)), Delta n) where
  toFun u := mkDelta (fun i ↦ ((u i : ℝ) + if i = 0 then extraMass u else 0) / max 1 (cubeMass u))
    (fun i ↦ div_nonneg (add_nonneg (u i).2.1 (by
      split <;> simp [extraMass])) (le_trans zero_le_one (le_max_left _ _))) (by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      change (cubeMass u + (max 1 (cubeMass u) - cubeMass u)) / _ = _
      rw [add_sub_cancel, div_self (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'])
  continuous_toFun := by
    apply (stdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
    apply continuous_pi
    intro i
    change Continuous fun u : Box (Fin (n+1)) ↦
      ((u i : ℝ) + if i = 0 then extraMass u else 0) / max 1 (cubeMass u)
    have hm : Continuous (cubeMass (n := n)) :=
      continuous_finsetSum _ fun j _ ↦ continuous_subtype_val.comp (continuous_apply j)
    have he : Continuous (extraMass (n := n)) := (continuous_const.max hm).sub hm
    have hi : Continuous (fun u : Box (Fin (n+1)) ↦ if i = 0 then extraMass u else 0) := by
      by_cases h : i = 0 <;> simp only [h,ite_true,ite_false]
      · exact he
      · exact continuous_const
    exact ((continuous_subtype_val.comp (continuous_apply i)).add hi).div (continuous_const.max hm)
      fun u ↦ (lt_of_lt_of_le zero_lt_one (le_max_left 1 (cubeMass u))).ne'
theorem fromCube_of_upper {n : ℕ} (u : Box (Fin (n+1))) {j} (hj : u j = 1) (i) :
    (fromCube n u).val i = (u i : ℝ) / cubeMass u := by
  change ((u i : ℝ) + if i = 0 then extraMass u else 0) / max 1 (cubeMass u) = _
  simp [extraMass, max_eq_right (upper_mass u hj)]
theorem fromCube_toUpper {n : ℕ} (p : Delta n) : fromCube n (toUpper n p) = p := by
  obtain ⟨j,hj⟩ := toUpper_hits p
  apply Subtype.ext
  funext i
  rw [fromCube_of_upper _ hj]
  have hm : cubeMass (toUpper n p) = 1 / maxWeight p := by
    change ∑ i, p.val i / maxWeight p = _
    rw [← Finset.sum_div,p.property.2]
  change (p.val i / maxWeight p) / cubeMass (toUpper n p) = _
  rw [hm,div_div_div_cancel_right₀ (maxWeight_pos p).ne',div_one]
def simplexCone (n : ℕ) : C(I × Delta n, Delta (n+1)) where
  toFun z := mkDelta (Fin.cons (1-(z.1:ℝ)) (fun i ↦ (z.1:ℝ)*z.2.val i))
    (by intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact sub_nonneg.mpr z.1.2.2
        · exact mul_nonneg z.1.2.1 (z.2.property.1 j))
    (by simp [Fin.sum_univ_succ,← Finset.mul_sum, z.2.property.2])
  continuous_toFun := by
    apply (stdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    · exact (continuous_subtype_val.comp continuous_fst).mul
        ((stdSimplex.continuous_weights_apply ℝ j).comp continuous_snd)
theorem cone_succ {n : ℕ} (z : I × Delta n) (i) :
    (simplexCone n z).val i.succ = (z.1:ℝ) * z.2.val i := rfl
theorem cone_top {n : ℕ} (p : Delta n) : simplexCone n (1,p) = faceIn 0 p := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact (sub_self (1 : ℝ)).trans ((faceIn_range 0 _).mp ⟨p,rfl⟩).symm
  · rw [cone_succ]
    exact (one_mul (p.val j)).trans (face_val 0 p j).symm
end
end Submission.Obl.Configuration__existsPoweredPairDirection
end
section
open CategoryTheory Convexity Opposite
open Submission.Lib.SingularCocycles
open scoped Simplicial
namespace Submission.Obl.Configuration__existsPoweredPairDirection
noncomputable section
variable (T : Type) [TopologicalSpace T]
abbrev singSet := TopCat.toSSet.obj (TopCat.of T)
abbrev integralHomology (n : ℕ) := ((singSet T).chainComplex integerCoefficients).homology n
abbrev readSimplex (n : ℕ) : (singSet T) _⦋n⦌ ≃ C(Delta n,T) :=
  (TopCat.of T).toSSetObjEquiv (op ⦋n⦌)
theorem readSimplex_face {n : ℕ} (b : (singSet T) _⦋n+1⦌) (i : Fin (n+2)) :
    readSimplex T n ((singSet T).δ i b) = (readSimplex T _ b).comp (faceIn i) := by
  apply (readSimplex T n).symm.injective
  rw [Equiv.symm_apply_apply]
  conv_lhs => rw [← (readSimplex T (n+1)).symm_apply_apply b]
  exact TopCat.toSSetObjEquiv_symm_naturality (SimplexCategory.δ i) _
structure FacePairs {T : Type} [TopologicalSpace T] {n : ℕ} (f : C(Delta n,T)) (c : T) where
  count : ℕ
  a : Fin count → C(Delta (n+1),T)
  b : Fin count → C(Delta (n+1),T)
  top : ∃ e : Equiv.Perm (Option (Fin count)), ∀ (j : Option (Fin count)) (p : Delta n),
    j.elim c (fun k ↦ a k (faceIn 0 p)) = (e j).elim (f p) (fun k ↦ b k (faceIn 0 p))
  side : ∀ i : Fin (n+1), ∃ e : Equiv.Perm (Fin count), ∀ k (p : Delta (n+1)),
    p.val i.succ = 0 → a k p = b (e k) p
theorem exists_facePairs {n : ℕ} (f : C(Delta (n+1),T)) (c : T)
    (hc : ∀ p ∈ border (n+1), f p = c) (hz : Subsingleton ↥(integralHomology T (n+1))) :
    Nonempty (FacePairs f c) := by
  let E := readSimplex T (n+1)
  let x := E.symm f
  let y := E.symm (ContinuousMap.const _ c)
  have hx : E x = f := E.apply_symm_apply _
  have hy : E y = ContinuousMap.const _ c := E.apply_symm_apply _
  have hxy (i : Fin (n+2)) : (singSet T).δ i x = (singSet T).δ i y := by
    apply (readSimplex T n).injective
    rw [readSimplex_face,readSimplex_face]
    change (E x).comp _ = (E y).comp _
    rw [hx,hy]
    ext p
    exact hc _ (faceIn_border i p)
  obtain ⟨B,h₀,hs⟩ := normalized_filler (singSet T) x y hxy hz
  obtain ⟨m,a,b,⟨v,hv⟩,hside⟩ := paired_faces (fun i ↦ (singSet T).δ i) x y B h₀ hs
  refine ⟨⟨m,fun j ↦ readSimplex T _ (a j), fun j ↦ readSimplex T _ (b j),
    ⟨v,?_⟩,?_⟩⟩
  · intro j p
    have h := congrArg (fun u ↦ E u p) (hv j)
    cases j <;> cases h' : v _ <;>
      simp only [h',Option.elim_none,Option.elim_some,Function.comp_apply] at h ⊢ <;>
      simp only [E,readSimplex_face,ContinuousMap.comp_apply] at h <;> exact h
  · intro i
    obtain ⟨e,he⟩ := hside i
    refine ⟨e,fun j p hp ↦ ?_⟩
    obtain ⟨q,rfl⟩ := (faceIn_range i.succ p).mpr hp
    exact DFunLike.congr_fun ((readSimplex_face T _ i.succ).symm.trans
      ((congrArg (readSimplex T _) (he j)).trans (readSimplex_face T _ i.succ))) q
end
end Submission.Obl.Configuration__existsPoweredPairDirection
end
section
namespace Submission.Obl.Configuration__existsPoweredPairDirection
open Set Function Filter Topology ContinuousMap
open scoped unitInterval
noncomputable section
variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
theorem mul_rel {a b c d : C(X,G)} {s : Set X} (h : a.HomotopicRel b s) (k : c.HomotopicRel d s) :
    (a*c).HomotopicRel (b*d) s := by
  obtain ⟨H⟩ := h
  obtain ⟨K⟩ := k
  exact ⟨{ toFun := fun z ↦ H z * K z
           continuous_toFun := H.continuous.mul K.continuous
           map_zero_left := fun x ↦ by simp
           map_one_left := fun x ↦ by simp
           prop' := fun t x hx ↦ congrArg₂ (·*·) (H.prop t x hx) (K.prop t x hx) }⟩
theorem swap_rel {a b : C(X,G)} {s : Set X} (he : EqOn a b s) (hb : b.Homotopic 1) :
    (a*b).HomotopicRel (b*a) s := by
  obtain ⟨H⟩ := hb
  let c := a*b⁻¹
  have hc (x) (hx : x ∈ s) : c x = 1 := by simp [c, he hx]
  refine ⟨{ toFun := fun z ↦ c z.2 * H z * (c z.2)⁻¹ * (H z)⁻¹ * (b z.2 * a z.2)
            continuous_toFun := by fun_prop
            map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro x
    simp [c, mul_assoc]
  · intro x
    simp
  · intro t x hx
    change c x * H (t,x) * (c x)⁻¹ * (H (t,x))⁻¹ * (b x * a x) = a x * b x
    simp [hc x hx, he hx]
theorem perm_prod_rel {ι : Type*} (f : ι → C(X,G)) {s : Set X}
    (he : ∀ i j, EqOn (f i) (f j) s) (hn : ∀ i, (f i).Homotopic 1)
    {l l' : List ι} (h : l.Perm l') : ((l.map f).prod).HomotopicRel ((l'.map f).prod) s := by
  induction h with
  | nil => exact .refl _
  | cons a _ ih => exact mul_rel (.refl _) ih
  | swap a b l =>
    simpa only [List.map_cons,List.prod_cons,← mul_assoc] using
      mul_rel (swap_rel (he b a) (hn a)) (.refl (l.map f).prod)
  | trans _ _ ih ih' => exact ih.trans ih'
def enumeration (α : Type*) [Fintype α] : List α :=
  List.ofFn (Fintype.equivFin α).symm
theorem perm_enumeration {α : Type*} [Fintype α] (e : Equiv.Perm α) :
    ((enumeration α).map e).Perm (enumeration α) := by
  classical
  have hn : (enumeration α).Nodup := List.nodup_ofFn.mpr (Fintype.equivFin α).symm.injective
  apply (List.perm_ext_iff_of_nodup (hn.map e.injective) hn).mpr
  simp [enumeration, List.mem_ofFn]
  intro a
  exact iff_of_true (((Fintype.equivFin α).symm.trans e).surjective a) ((Fintype.equivFin α).symm.surjective a)
end
end Submission.Obl.Configuration__existsPoweredPairDirection
end
section
namespace Submission.Obl.Configuration__existsPoweredPairDirection
open Set Function Topology ContinuousMap
open scoped unitInterval
noncomputable section
variable {J M G : Type*} [Fintype J] [Fintype M]
  [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
abbrev Tuple (J M G : Type*) [TopologicalSpace G] := M → C(Box J,G)
def orderedProduct {α H : Type*} [Fintype α] [Monoid H] (a : α → H) : H :=
  ((enumeration α).map a).prod
theorem orderedProduct_const {α H : Type*} [Fintype α] [Monoid H] (a : H) :
    orderedProduct (fun _ : α ↦ a) = a ^ Fintype.card α := by
  rw [orderedProduct,List.map_const',List.prod_replicate]
  simp [enumeration]
theorem orderedProduct_single {α H : Type*} [Fintype α] [Monoid H] (a : α → H) (i : α)
    (h : ∀ j, j ≠ i → a j = 1) : orderedProduct a = a i := by
  classical
  have ht : i ∈ enumeration α := by simpa [enumeration,List.mem_ofFn] using (Fintype.equivFin α).symm.surjective i
  have hn : (enumeration α).Nodup := List.nodup_ofFn.mpr (Fintype.equivFin α).symm.injective
  generalize hl : enumeration α = l at ht hn ⊢
  unfold orderedProduct
  rw [hl]
  clear hl
  induction l with
  | nil => simp at ht
  | cons x xs ih =>
    rw [List.map_cons,List.prod_cons]
    rcases List.mem_cons.mp ht with e|hi
    · subst x
      have h' : (xs.map a).prod = 1 := List.prod_eq_one (by
        intro z hz
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        exact h y (by rintro rfl; exact (List.nodup_cons.mp hn).1 hy))
      simp [h']
    · have ht' : x ≠ i := by rintro rfl; exact (List.nodup_cons.mp hn).1 hi
      rw [h x ht',one_mul]
      exact ih hi (List.nodup_cons.mp hn).2
theorem orderedProduct_apply {α X : Type*} [Fintype α] [TopologicalSpace X]
    (a : α → C(X,G)) (x : X) : orderedProduct a x = orderedProduct (fun i ↦ a i x) := by
  unfold orderedProduct
  induction enumeration α with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,List.prod_cons,ContinuousMap.mul_apply,ih]
def orderSetoid (M A : Type*) : Setoid (M → A) where
  r a b := ∃ e : Equiv.Perm M, b = a ∘ e
  iseqv := ⟨fun a ↦ ⟨Equiv.refl _,rfl⟩, by
    rintro a _ ⟨e,rfl⟩; exact ⟨e.symm,funext fun i ↦ by simp⟩, by
    rintro a _ _ ⟨e,rfl⟩ ⟨f,rfl⟩; exact ⟨f.trans e,rfl⟩⟩
def representative {A : Type*} (a : M → A) : M → A := (Quotient.mk (orderSetoid M A) a).out
theorem representative_perm {A : Type*} (a : M → A) (e : Equiv.Perm M) :
    representative (a ∘ e) = representative a :=
  congrArg Quotient.out <| (Quotient.sound (s := orderSetoid M A) (show ∃ e' : Equiv.Perm M, a ∘ e = a ∘ e' from ⟨e,rfl⟩)).symm
theorem representative_spec {A : Type*} (a : M → A) :
    ∃ e : Equiv.Perm M, representative a = a ∘ e :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (orderSetoid M A) a)).symm
structure ProductRule (J M G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] where
  D : ℕ
  positive : 0 < D
  op : Tuple J M G → C(Box J,G)
  restrict_face : ∀ f a b, (∀ i, EqOn (a i) (b i) (cell f)) → EqOn (op a) (op b) (cell f)
  single : ∀ a i, (∀ j, j ≠ i → a j = 1) → op a = a i ^ D
def startingRule : ProductRule J M G where
  D := 1
  positive := zero_lt_one
  op := orderedProduct
  restrict_face f a b h x hx := by
    rw [orderedProduct_apply,orderedProduct_apply]
    exact congrArg orderedProduct (funext fun i ↦ h i hx)
  single a i h := (orderedProduct_single a i h).trans (pow_one _).symm
namespace ProductRule
variable [DecidableEq M]
def SymmetricOn (A : ProductRule J M G) (f : Face J) : Prop :=
  ∀ a (e : Equiv.Perm M), EqOn (A.op (a ∘ e)) (A.op a) (cell f)
def productOrbit (A : ProductRule J M G) (a : Tuple J M G) : C(Box J,G) :=
  orderedProduct fun e : Equiv.Perm M ↦ A.op (a ∘ e)
theorem productOrbit_local (A : ProductRule J M G) {e : Face J} {a b : Tuple J M G}
    (h : ∀ i, EqOn (a i) (b i) (cell e)) : EqOn (A.productOrbit a) (A.productOrbit b) (cell e) := by
  intro x hx
  unfold productOrbit
  rw [orderedProduct_apply,orderedProduct_apply]
  exact congrArg orderedProduct <| funext fun perm ↦ A.restrict_face e _ _ (fun i ↦ h (perm i)) hx
theorem productOrbit_single (A : ProductRule J M G) {a : Tuple J M G} (i : M) (hi : ∀ j, j ≠ i → a j = 1) :
    A.productOrbit a = a i ^ (A.D * Fintype.card (Equiv.Perm M)) := by
  have h (e : Equiv.Perm M) : A.op (a ∘ e) = a i ^ A.D := by
    rw [A.single (a ∘ e) (e.symm i) (fun j hj ↦ hi (e j) (fun he ↦ hj (e.eq_symm_apply.mpr he)))]
    simp
  simp only [productOrbit,h,orderedProduct_const,pow_mul]
def restricted (f : Face J) (a : Tuple J M G) : Tuple J M G := fun i ↦ (a i).comp (clamp f)
theorem restricted_eq {f e : Face J} (h : cell f ⊆ cell e) {a b : Tuple J M G}
    (he : ∀ i, EqOn (a i) (b i) (cell e)) : restricted f a = restricted f b :=
  funext fun i ↦ ContinuousMap.ext fun x ↦ he i (h (clamp_mem f x))
theorem productOrbit_clamp (A : ProductRule J M G) (f : Face J) (a : Tuple J M G) (x : Box J) :
    A.productOrbit (restricted f a) (clamp f x) = A.productOrbit a (clamp f x) :=
  A.productOrbit_local (e := f) (a := restricted f a) (b := a) (fun i _ hz ↦ congrArg (a i) (clamp_eq hz))
    (clamp_mem f x)
end ProductRule
end
end Submission.Obl.Configuration__existsPoweredPairDirection
end
section
namespace Submission.Obl.Configuration__existsPoweredPairDirection
open Set Function Topology ContinuousMap
open scoped unitInterval
noncomputable section
variable {J M G : Type*} [Fintype J] [DecidableEq J] [Fintype M] [DecidableEq M]
  [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [PathConnectedSpace G]
theorem box_null (h : C(Box J,G)) : h.Homotopic 1 := by
  let H : h.Homotopy (ContinuousMap.const _ (h 0)) :=
    { toFun := fun z ↦ h (fun j ↦ σ z.1 * z.2 j)
      continuous_toFun := h.continuous.comp (continuous_pi fun j ↦
        (unitInterval.continuous_symm.comp continuous_fst).mul ((continuous_apply j).comp continuous_snd))
      map_zero_left := by simp
      map_one_left := by simp; rfl }
  let p := PathConnectedSpace.somePath (h 0) (1:G)
  exact ⟨H.trans { toFun := fun z ↦ p z.1
                   continuous_toFun := p.continuous.comp continuous_fst
                   map_zero_left := by simp [p]
                   map_one_left := by simp [p] }⟩
namespace ProductRule
variable (A : ProductRule J M G) (f : Face J)
def slice (a : Tuple J M G) : C(Box J,G) :=
  orderedProduct fun e : Equiv.Perm M ↦ (A.op (a ∘ e)).comp (clamp f)
theorem slice_apply (a : Tuple J M G) (x : Box J) : A.slice f a x = A.productOrbit a (clamp f x) := by
  simp only [slice,productOrbit,orderedProduct_apply,ContinuousMap.comp_apply]
theorem reorder_slice (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e)
    (a : Tuple J M G) (perm : Equiv.Perm M) :
    (A.slice f a).HomotopicRel (A.slice f (a ∘ perm)) ((clamp f) ⁻¹' walls f) := by
  let v (e : Equiv.Perm M) := (A.op (a ∘ e)).comp (clamp f)
  have hv (i j : Equiv.Perm M) : EqOn (v i) (v j) ((clamp f) ⁻¹' walls f) := by
    intro x hx
    obtain ⟨g,hd,hx'⟩ := wall_lower_cell f (clamp_mem f x) hx
    exact (hs g hd a i hx').trans (hs g hd a j hx').symm
  have h := perm_prod_rel v hv (fun e ↦ box_null (v e))
    (perm_enumeration (Equiv.mulLeft perm)).symm
  have hl (q : Equiv.Perm M) (j : M) : ((Equiv.mulLeft perm) q) j = perm (q j) := rfl
  simpa only [slice, orderedProduct, v, List.map_map, Function.comp_def, hl] using h
def chosenChange (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e) (a : Tuple J M G) :
    (A.slice f a).HomotopyRel (A.slice f (representative a)) ((clamp f) ⁻¹' walls f) :=
  Classical.choice (by
    obtain ⟨e,he⟩ := representative_spec a
    rw [he]
    exact A.reorder_slice f hs a e)
def correction (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e) (a : Tuple J M G) : C(Box J,G) := by
  classical
  let B := A.slice f a
  let C := A.slice f (representative a)
  exact if B = C then 1 else
    ⟨fun x ↦ (B x)⁻¹ * A.chosenChange f hs a (faceWeight f x,x),
      B.continuous.inv.mul ((A.chosenChange f hs a).continuous.comp
        ((continuous_faceWeight f).prodMk continuous_id))⟩
theorem correction_of_eq (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e) (a : Tuple J M G)
    (h : A.slice f a = A.slice f (representative a)) : A.correction f hs a = 1 := by
  simp [correction,h]
theorem correction_on (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e) (a : Tuple J M G)
    {x : Box J} (hx : x ∈ cell f) :
    A.correction f hs a x = (A.slice f a x)⁻¹ * A.slice f (representative a) x := by
  classical
  unfold correction
  dsimp only
  split
  · rename_i he
    rw [he,inv_mul_cancel,ContinuousMap.one_apply]
  · simp [faceWeight_mem hx]
theorem correction_off (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e) (a : Tuple J M G)
    {e : Face J} (hf : ¬ cell f ⊆ cell e) {x : Box J} (hx : x ∈ cell e) :
    A.correction f hs a x = 1 := by
  classical
  unfold correction
  dsimp only
  split
  · rfl
  · rcases clamp_other hf hx with hh | hh
    · simp [hh]
    · exact (congrArg ((A.slice f a x)⁻¹ * ·) ((A.chosenChange f hs a).prop (faceWeight f x) x hh)).trans
        (inv_mul_cancel _)
def improvedOp (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e) (a : Tuple J M G) : C(Box J,G) :=
  A.productOrbit a * A.correction f hs (restricted f a)
theorem improved_on (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e) (a : Tuple J M G)
    {x : Box J} (hx : x ∈ cell f) :
    A.improvedOp f hs a x = A.productOrbit (representative (restricted f a)) x := by
  rw [improvedOp, ContinuousMap.mul_apply, correction_on _ _ _ _ hx, slice_apply,slice_apply,
    productOrbit_clamp,clamp_eq hx,mul_inv_cancel_left]
def improve (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e) : ProductRule J M G where
  D := A.D * Fintype.card (Equiv.Perm M)
  positive := Nat.mul_pos A.positive Fintype.card_pos
  op := A.improvedOp f hs
  restrict_face e a b he x hx := by
    rw [improvedOp,improvedOp,ContinuousMap.mul_apply,ContinuousMap.mul_apply,A.productOrbit_local he hx]
    by_cases hfe : cell f ⊆ cell e
    · rw [restricted_eq hfe he]
    · rw [A.correction_off f hs _ hfe hx,A.correction_off f hs _ hfe hx]
  single a i hi := by
    rw [improvedOp, A.productOrbit_single i hi]
    apply (mul_eq_left).mpr
    apply A.correction_of_eq
    obtain ⟨e,he⟩ := representative_spec (restricted f a)
    rw [he]
    ext x
    rw [slice_apply,slice_apply,productOrbit_single A i]
    · rw [productOrbit_single A (e.symm i)]
      · simp
      · intro j hj
        change (a (e j)).comp (clamp f) = 1
        rw [hi _ (fun h ↦ hj (e.eq_symm_apply.mpr h)), one_comp]
    · intro j hj
      simp [restricted, hi j hj]
theorem improve_new (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e) :
    (A.improve f hs).SymmetricOn f := by
  intro a e x hx
  change A.improvedOp f hs (a ∘ e) x = A.improvedOp f hs a x
  rw [improved_on _ _ _ _ hx, improved_on _ _ _ _ hx]
  exact congrArg (fun b ↦ A.productOrbit b x) (representative_perm (restricted f a) e)
theorem improve_keeps (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e)
    {g : Face J} (hg : A.SymmetricOn g) : (A.improve f hs).SymmetricOn g := by
  intro a e x hx
  have hprod (b : Tuple J M G) {z : Box J} (hz : z ∈ cell g) :
      A.productOrbit b z = A.op b z ^ Fintype.card (Equiv.Perm M) := by
    unfold productOrbit
    rw [orderedProduct_apply]
    simp only [hg b _ hz,orderedProduct_const]
  change A.improvedOp f hs (a ∘ e) x = A.improvedOp f hs a x
  rw [improvedOp,improvedOp,ContinuousMap.mul_apply,ContinuousMap.mul_apply,hprod _ hx,hprod _ hx,hg a e hx]
  by_cases hfg : cell f ⊆ cell g
  · have hc (b : Tuple J M G) : A.correction f hs b = 1 := by
      apply A.correction_of_eq
      obtain ⟨k,hk⟩ := representative_spec b
      ext z
      rw [hk,slice_apply,slice_apply,hprod _ (hfg (clamp_mem f z)),hprod _ (hfg (clamp_mem f z)),
        hg b k (hfg (clamp_mem f z))]
    rw [hc,hc]
  · rw [A.correction_off f hs _ hfg hx,A.correction_off f hs _ hfg hx]
end ProductRule
theorem exists_symmetric_rule : ∃ A : ProductRule J M G, ∀ f, A.SymmetricOn f := by
  classical
  have step (n : ℕ) : ∃ A : ProductRule J M G, ∀ f, dimFace f < n → A.SymmetricOn f := by
    induction n with
    | zero => exact ⟨startingRule,fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      have aux (T : Finset (Face J)) :
          ∃ A : ProductRule J M G, (∀ f, dimFace f < n → A.SymmetricOn f) ∧
            ∀ f ∈ T, dimFace f = n → A.SymmetricOn f := by
        induction T using Finset.induction_on with
        | empty => exact ⟨ih.choose,ih.choose_spec,by simp⟩
        | insert f T _ h =>
          obtain ⟨A,ha,ht⟩ := h
          by_cases hf : dimFace f = n
          · have hl : ∀ e, dimFace e < dimFace f → A.SymmetricOn e := hf ▸ ha
            refine ⟨A.improve f hl,fun e he ↦ A.improve_keeps f hl (ha e he),?_⟩
            intro e he hd
            rcases Finset.mem_insert.mp he with rfl | hT
            · exact A.improve_new _ _
            · exact A.improve_keeps _ _ (ht e hT hd)
          · refine ⟨A,ha,?_⟩
            intro e he hd
            rcases Finset.mem_insert.mp he with rfl | hT
            · exact (hf hd).elim
            · exact ht e hT hd
      obtain ⟨A,ha,ht⟩ := aux Finset.univ
      exact ⟨A,fun f hf ↦ (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hf)).elim (ha f) (ht f (Finset.mem_univ _))⟩
  obtain ⟨A,ha⟩ := step (Fintype.card J + 1)
  exact ⟨A,fun f ↦ ha f (Nat.lt_succ_of_le (Finset.card_le_univ _))⟩
end
end Submission.Obl.Configuration__existsPoweredPairDirection
end
section
open Convexity Set Topology Function ContinuousMap
open scoped unitInterval
namespace Submission.Obl.Configuration__existsPoweredPairDirection
noncomputable section
variable {J : Type*} [DecidableEq J]
def wallFace (j : J) (b : Bool) : Face J := Function.update (fun _ ↦ none) j (some b)
theorem cell_wall (j : J) (b : Bool) (x : Box J) : x ∈ cell (wallFace j b) ↔ x j = tip b := by
  constructor
  · intro h; exact h j b (by simp [wallFace])
  · intro h i c hi
    by_cases he : i = j
    · subst i; simpa [wallFace, h] using congrArg (Option.elim · (tip b) tip) hi
    · simp [wallFace, Function.update_of_ne he] at hi
def twoWalls (i j : J) : Face J := Function.update (wallFace j true) i (some false)
theorem cell_twoWalls {i j : J} (hij : i ≠ j) (x : Box J) :
    x ∈ cell (twoWalls i j) ↔ x i = 0 ∧ x j = 1 := by
  constructor
  · intro h
    exact ⟨h i false (by simp [twoWalls]), h j true (by simp [twoWalls,hij.symm,wallFace])⟩
  · rintro ⟨hi,hj⟩ k b he
    by_cases hk : k = i
    · subst k
      have : false = b := by simpa [twoWalls] using he
      exact this ▸ hi
    · apply ((cell_wall j true x).mpr hj) k b
      simpa [twoWalls,hk] using he
abbrev Prism (n : ℕ) := I × Delta n
def prismRead (n : ℕ) : C(Box (Fin (n+2)), Prism n) :=
  ⟨fun x ↦ (x 0,fromCube n (fun i ↦ x i.succ)),
    (continuous_apply 0).prodMk ((fromCube n).continuous.comp
      (continuous_pi fun i ↦ continuous_apply i.succ))⟩
def prismWrite (n : ℕ) : C(Prism n,Box (Fin (n+2))) :=
  ⟨fun z ↦ Fin.cons z.1 (toUpper n z.2), continuous_pi (fun i ↦ Fin.cases
    continuous_fst (fun j ↦ ((continuous_apply j).comp (toUpper n).continuous).comp continuous_snd) i)⟩
theorem prismRead_write {n : ℕ} (z : Prism n) : prismRead n (prismWrite n z) = z :=
  Prod.ext rfl (fromCube_toUpper z.2)
structure PrismRule (n : ℕ) (M G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] where
  D : ℕ
  positive : 0 < D
  op : (M → C(Prism n,G)) → C(Prism n,G)
  permute : ∀ a (e : Equiv.Perm M), op (a ∘ e) = op a
  single : ∀ a i, (∀ j, j ≠ i → a j = 1) → op a = a i ^ D
  cap : ∀ (side : Bool) a b, (∀ j p, a j (tip side,p) = b j (tip side,p)) →
    ∀ p, op a (tip side,p) = op b (tip side,p)
  side : ∀ (i : Fin (n+1)) a b,
    (∀ j (z : Prism n), z.2.val i = 0 → a j z = b j z) →
    ∀ z : Prism n, z.2.val i = 0 → op a z = op b z
variable {n : ℕ} {M G : Type*} [Fintype M] [DecidableEq M]
  [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [PathConnectedSpace G]
theorem exists_prism_rule : Nonempty (PrismRule n M G) := by
  obtain ⟨A,hA⟩ := exists_symmetric_rule (J := Fin (n+2)) (M := M) (G := G)
  let lift (a : M → C(Prism n,G)) : Tuple (Fin (n+2)) M G := fun j ↦ (a j).comp (prismRead n)
  let op (a : M → C(Prism n,G)) := (A.op (lift a)).comp (prismWrite n)
  refine ⟨⟨A.D,A.positive,op,?_,?_,?_,?_⟩⟩
  · intro a e
    ext z
    exact hA (fun _ ↦ none) (lift a) e (show prismWrite n z ∈ cell (fun _ ↦ none) by
      intro j b h; contradiction)
  · intro a i h
    have ht (j) (hj : j ≠ i) : lift a j = 1 := by simp [lift,h j hj]
    ext z
    change A.op (lift a) (prismWrite n z) = (a i z) ^ A.D
    rw [A.single _ i ht]
    simp [lift,prismRead_write]
  · intro b a c h p
    apply A.restrict_face (wallFace 0 b) (lift a) (lift c) _ ((cell_wall _ _ _).mpr rfl)
    intro j x hx
    have he := (cell_wall 0 b x).mp hx
    change a j (x 0,_) = c j (x 0,_)
    rw [he]
    apply h
  · intro i a c h z hz
    obtain ⟨j,hj⟩ := toUpper_hits z.2
    have hi : toUpper n z.2 i = 0 := Subtype.ext (by change z.2.val i / _ = 0; rw [hz,zero_div])
    have hij : i ≠ j := by rintro rfl; exact zero_ne_one (hi.symm.trans hj)
    have hij' := (Fin.succ_injective _).ne hij
    have hc := cell_twoWalls hij'
    apply A.restrict_face (twoWalls i.succ j.succ) (lift a) (lift c) _ ((hc _).mpr ⟨hi,hj⟩)
    intro k x hx
    obtain ⟨hx₁,hx₂⟩ := (hc x).mp hx
    apply h
    change (fromCube n (fun k ↦ x k.succ)).val i = 0
    rw [fromCube_of_upper (fun k ↦ x k.succ) (j := j) hx₂, hx₁]
    exact zero_div _
end
end Submission.Obl.Configuration__existsPoweredPairDirection
end
section
open Convexity Topology Set ContinuousMap Function
open scoped unitInterval
namespace Submission.Obl.Configuration__existsPoweredPairDirection
noncomputable section
variable {n : ℕ} {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [PathConnectedSpace G]
def growSimplex (a : C(Delta n,G)) : (1 : C(Delta n,G)).Homotopy a :=
  (((box_null (a.comp (fromCube n))).some.symm).compContinuousMap (toUpper n)).cast rfl
    (by ext p; simp [fromCube_toUpper])
def insertHead {M A : Type*} (x : A) (a : M → A) (j : Option M) := j.elim x a
omit [Group G] [IsTopologicalGroup G] [PathConnectedSpace G] in
theorem insertHead_apply {M X : Type*} [TopologicalSpace X] (x : C(X,G)) (a : M → C(X,G))
    (j : Option M) (z : X) : (insertHead x a j) z = j.elim (x z) (fun i ↦ a i z) := by
  cases j <;> rfl
namespace PrismRule
variable {M : Type*} (A : PrismRule n M G) {a b : M → C(Prism n,G)}
omit [PathConnectedSpace G] in
theorem cap_perm (s : Bool) (e : Equiv.Perm M)
    (h : ∀ j p, a j (tip s,p) = b (e j) (tip s,p)) (p : Delta n) :
    A.op a (tip s,p) = A.op b (tip s,p) :=
  (A.cap s a (b ∘ e) h p).trans (DFunLike.congr_fun (A.permute b e) _)
omit [PathConnectedSpace G] in
theorem side_perm (i : Fin (n+1)) (e : Equiv.Perm M)
    (h : ∀ j (z : Prism n), z.2.val i = 0 → a j z = b (e j) z)
    (z : Prism n) (hz : z.2.val i = 0) : A.op a z = A.op b z :=
  (A.side i a (b ∘ e) h z hz).trans (DFunLike.congr_fun (A.permute b e) z)
end PrismRule
def joinPrisms (v w : C(Prism n,G)) (l r : C(Delta n,G))
    (hvl : ∀ p, v (0,p) = l p) (hwr : ∀ p, w (0,p) = r p)
    (ht : ∀ p, v (1,p) = w (1,p))
    (hvs : ∀ t p, p ∈ border n → v (t,p) = l p)
    (hws : ∀ t p, p ∈ border n → w (t,p) = r p) : l.HomotopyRel r (border n) := by
  let m := w.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id (Delta n)))
  let H : l.HomotopyRel m (border n) :=
    ⟨⟨v,hvl,ht⟩,fun t p hp ↦ hvs t p hp⟩
  let K : r.HomotopyRel m (border n) :=
    ⟨⟨w,hwr,fun _ ↦ rfl⟩,fun t p hp ↦ hws t p hp⟩
  exact H.trans K.symm
theorem homotopic_power_of_facePairs {f : C(Delta n,G)} {c : G} (F : FacePairs f c)
    (hc : ∀ p ∈ border n, f p = c) :
    ∃ d : ℕ, 0 < d ∧ (f ^ d).HomotopicRel (ContinuousMap.const _ (c ^ d)) (border n) := by
  let m := F.count
  let A : PrismRule n (Option (Fin m)) G := exists_prism_rule.some
  let C := ContinuousMap.const (Prism n) c
  let main (a : Fin m → C(Delta (n+1),G)) :=
    insertHead C (fun i ↦ (a i).comp (simplexCone n))
  let extra (i : Fin m) := growSimplex ((F.b i).comp (faceIn 0))
  let aux (g : C(Delta n,G)) := insertHead (g.comp ContinuousMap.snd)
    (fun i : Fin m ↦ (extra i).toContinuousMap)
  let constC := ContinuousMap.const (Delta n) c
  have aux_one (g : C(Delta n,G)) (p : Delta n) : A.op (aux g) (0,p) = (g p) ^ A.D := by
    let s := insertHead (g.comp (@ContinuousMap.snd I (Delta n) _ _)) (fun _ : Fin m ↦ 1)
    have e := A.cap false (aux g) s (fun j q ↦ by
      cases j with
      | none => rfl
      | some i => exact (extra i).apply_zero q) p
    have hs := A.single s none (fun j hj ↦ by cases j <;> simp_all [s,insertHead])
    exact e.trans ((DFunLike.congr_fun hs (0,p)).trans rfl)
  have mbot (p : Delta n) : A.op (main F.a) (0,p) = A.op (main F.b) (0,p) := by
    obtain ⟨e,he⟩ := F.side 0
    apply A.cap_perm false e.optionCongr _ p
    intro j q
    cases j with
    | none => rfl
    | some j => exact he j _ (by rw [cone_succ]; exact zero_mul _)
  have mside (i : Fin (n+1)) (z : Prism n) (hz : z.2.val i = 0) :
      A.op (main F.a) z = A.op (main F.b) z := by
    obtain ⟨e,he⟩ := F.side i
    apply A.side_perm i e.optionCongr _ z hz
    intro j z hz
    cases j with
    | none => rfl
    | some j => exact he j _ (by rw [cone_succ,hz,mul_zero])
  have aside (i : Fin (n+1)) (z : Prism n) (hz : z.2.val i = 0) :
      A.op (aux f) z = A.op (aux constC) z := by
    apply A.side i _ _ _ z hz
    intro j z hz
    cases j with
    | none => exact hc z.2 ⟨i,hz⟩
    | some j => rfl
  have main_top (a : Fin m → C(Delta (n+1),G)) (j : Option (Fin m)) (p : Delta n) :
      main a j (1,p) = j.elim c (fun i ↦ a i (faceIn 0 p)) := by
    rw [show main a j (1,p) = _ from insertHead_apply _ _ _ _]
    simp [C,cone_top]
  have aux_top (g : C(Delta n,G)) (j : Option (Fin m)) (p : Delta n) :
      aux g j (1,p) = j.elim (g p) (fun i ↦ F.b i (faceIn 0 p)) := by
    cases j with
    | none => rfl
    | some j => exact (extra j).apply_one p
  have mtop (p : Delta n) : A.op (main F.a) (1,p) = A.op (aux f) (1,p) := by
    obtain ⟨e,he⟩ := F.top
    exact A.cap_perm true e (fun j q ↦ (main_top _ j q).trans ((he j q).trans (aux_top _ _ q).symm)) p
  have btop (p : Delta n) : A.op (main F.b) (1,p) = A.op (aux constC) (1,p) :=
    A.cap true _ _ (fun j q ↦ (main_top _ j q).trans (aux_top constC j q).symm) p
  let val := ContinuousMap.const (Prism n) (c ^ A.D)
  let v := A.op (aux f) / A.op (aux constC) * val
  let w := A.op (main F.a) / A.op (main F.b) * val
  refine ⟨A.D,A.positive,⟨joinPrisms v w (f ^ A.D) (ContinuousMap.const _ (c ^ A.D))
    ?_ ?_ ?_ ?_ ?_⟩⟩
  · intro p
    simp [v, val, aux_one, constC]
  · intro p
    simp [w, val, mbot]
  · intro p
    simp [v, w, mtop, btop]
  · intro t p hp
    obtain ⟨i,hi⟩ := hp
    simp [v, val, aside i (t,p) hi, hc p ⟨i,hi⟩]
  · intro t p hp
    obtain ⟨i,hi⟩ := hp
    simp [w, val, mside i (t,p) hi]
end
end Submission.Obl.Configuration__existsPoweredPairDirection
end
section
open CategoryTheory Convexity Function Topology Metric ContinuousMap
open Submission.Lib.SphereRealization
open scoped unitInterval Quaternion
namespace Submission.Obl.Configuration__existsPoweredPairDirection
noncomputable section
theorem border_iff {n : ℕ} {p : Delta n} : p ∈ border n ↔ p ∉ positiveSet n := by
  change (∃ i, p.val i = 0) ↔ ¬ ∀ i, 0 < p.val i
  constructor
  · rintro ⟨i,hi⟩ h; exact (h i).ne' hi
  · intro h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact ⟨i,le_antisymm (not_lt.mp hi) (p.property.1 i)⟩
theorem descend_simplex {Y : Type*} [TopologicalSpace Y] (n : ℕ) (f g : C(UnitSphere (n+1),Y))
    (H : (f.comp (simplexSphereMap _)).HomotopyRel (g.comp (simplexSphereMap _)) (border (n+1))) :
    f.Homotopic g := by
  let q := simplexSphereMap (n+1)
  let Q := (ContinuousMap.id I).prodMap q
  have hq := isQuotientMap_simplexSphereMap n
  have hQ : IsQuotientMap Q := Q.continuous.isClosedMap.isQuotientMap Q.continuous
    (Function.surjective_id.prodMap hq.surjective)
  let h := H.toHomotopy.toContinuousMap
  have hf : Function.FactorsThrough h Q := by
    rintro ⟨s,p⟩ ⟨t,v⟩ hp
    have ht : s = t := congrArg Prod.fst hp
    subst t
    have hv : q p = q v := congrArg Prod.snd hp
    rcases (simplexSphereMap_eq_iff _ p v).mp hv with rfl | ⟨h₁,h₂⟩
    · rfl
    · exact (H.eq_fst s (border_iff.mpr h₁)).trans
        ((congrArg f hv).trans (H.eq_fst s (border_iff.mpr h₂)).symm)
  let k := hQ.lift h hf
  have hk (t : I) (p) : k (t,q p) = h (t,p) := DFunLike.congr_fun (hQ.lift_comp h hf) (t,p)
  refine ⟨⟨k,?_,?_⟩⟩
  · intro x; obtain ⟨p,rfl⟩ := hq.surjective x
    exact (hk 0 p).trans (H.apply_zero p)
  · intro x; obtain ⟨p,rfl⟩ := hq.surjective x
    exact (hk 1 p).trans (H.apply_one p)
theorem power_null_of_homology {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [PathConnectedSpace G] (n : ℕ) (hG : Subsingleton ↥(integralHomology G (n+1)))
    (f : C(UnitSphere (n+1),G)) : ∃ d : ℕ, 0 < d ∧ (f ^ d).Homotopic 1 := by
  let q := simplexSphereMap (n+1)
  let v := faceIn (0 : Fin (n+2)) (stdSimplex.vertex 0)
  let c := f (q v)
  have hc (p) (hp : p ∈ border (n+1)) : f.comp q p = c :=
    congrArg f ((simplexSphereMap_eq_iff _ _ _).mpr (.inr
      ⟨border_iff.mp hp, border_iff.mp (faceIn_border 0 _)⟩))
  obtain ⟨F⟩ := exists_facePairs G (f.comp q) c hc hG
  obtain ⟨d,hd,⟨H⟩⟩ := homotopic_power_of_facePairs F hc
  let C := ContinuousMap.const (UnitSphere (n+1)) (c ^ d)
  have h := descend_simplex n (f ^ d) C (H.cast rfl rfl)
  let path := PathConnectedSpace.somePath (c ^ d) (1 : G)
  let K : C.Homotopy 1 := {
    toFun := fun z ↦ path z.1
    continuous_toFun := path.continuous.comp continuous_fst
    map_zero_left := by simp [C,path]
    map_one_left := by simp [path] }
  exact ⟨d,hd,h.trans ⟨K⟩⟩
abbrev UnitQuaternion := Metric.sphere (0 : Quaternion ℝ) 1
def quatSphereHomeo : UnitQuaternion ≃ₜ UnitSphere 3 :=
  Quaternion.linearIsometryEquivTuple.toHomeomorph.subtype (fun x ↦ by
    change x ∈ sphere (0 : Quaternion ℝ) 1 ↔ Quaternion.linearIsometryEquivTuple x ∈ sphere 0 1
    rw [mem_sphere_zero_iff_norm,mem_sphere_zero_iff_norm,Quaternion.linearIsometryEquivTuple.norm_map])
theorem quaternion_homology_zero (n : ℕ) (hn : 3 < n) :
    Subsingleton ↥(integralHomology UnitQuaternion n) := by
  have hz : Subsingleton ↥(integralHomology (UnitSphere 3) n) :=
    by
      obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4,by omega⟩
      letI h₁ := Mathoverflow1973.SphereHomology.sphereCircle_homology_subsingleton k
      letI h₂ := (Mathoverflow1973.SphereHomology.unitSphereHomologySuspensionEquiv 1 (k+1)).injective.subsingleton
      exact (Mathoverflow1973.SphereHomology.unitSphereHomologySuspensionEquiv 2 (k+2)).injective.subsingleton
  let F := TopCat.toSSet ⋙ SSet.homologyFunctor (ModuleCat.of ℤ ℤ) n
  let e := F.mapIso (TopCat.isoOfHomeo (X := TopCat.of UnitQuaternion)
    (Y := TopCat.of (UnitSphere 3)) quatSphereHomeo)
  let : Subsingleton ↥(F.obj (TopCat.of (UnitSphere 3))) := hz
  exact e.toLinearEquiv.injective.subsingleton
theorem torsion (n : ℕ) (hn : 3 < n+1) (u : HomotopyGroup.Pi (n+1) UnitQuaternion 1) :
    IsOfFinOrder u := by
  have : PathConnectedSpace UnitQuaternion := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank]
      norm_cast
      rw [Quaternion.finrank_eq_four]
      decide) _ zero_le_one)
  exact Submission.Lib.CubicalLoopPowers.torsion_of_sphere_power n
    (power_null_of_homology n (quaternion_homology_zero _ hn)) u
end
end Submission.Obl.Configuration__existsPoweredPairDirection
end

theorem OMA.solution : OMA.R_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere_R2.H1 := Submission.Obl.Configuration__existsPoweredPairDirection.torsion
