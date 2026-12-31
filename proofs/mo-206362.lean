import OMAStatements.S_mo_206362

/-
Adapted, combined and modified from OpenAI, openai/math,
lean/OAI/NumberTheory/Transcendence/Curves (Apache License, Version 2.0).
https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Curves
Also uses parts of Geo/An/Henselian, Analysis/SymmetricDomains/AnalyticImplicitScalar
and Analysis/SymmetricDomains/PolynomialRootFiberFinite from the same repository.
Modifications include dependency pruning, namespace and version adjustments.

证明思路
在有限穿孔平面上选择割线和基本群的自由基。用超滤子把各层的解析延拓
放到同一域中，得到作用在代数闭包上的自同构。每个代数元只有有限个
可能的分歧点，从而得到收敛性。由单值代数函数的有理性和无限 Galois
对应得到稠密性。最后用全纯分离函数实现有限群的左正则作用，并由
稠密性证明延拓唯一。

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
-- Curves.Basic
/-! ## Basic naming conventions

The papers work with curves finite étale over punctured lines. Finite punctures are
indexed by a `Finset ℂ`. For path classes recall `.trans` is in chronological order
(not categorical order).
-/

section

namespace OAI.NumberTheory.Transcendence.Curves

/-- A punctured affine line. -/
abbrev U (S : Finset ℂ) : Set ℂ := (S : Set ℂ)ᶜ

@[simp] lemma mem_U {S : Finset ℂ} {z : ℂ} : z ∈ U S ↔ z ∉ S := Iff.rfl

lemma isOpen_U (S : Finset ℂ) : IsOpen (U S) := S.finite_toSet.isClosed.isOpen_compl

/-- Alias for path classes. -/
abbrev πpath {X : Type*} [TopologicalSpace X] := (Path.Homotopic.Quotient (X := X))

end OAI.NumberTheory.Transcendence.Curves
end
end

section
-- Curves.Punctured
/-!
# Segment paths

Path class helpers; direct (short, for nearby points) paths in the
punctured plane. To test analyticity of a path transport `T` at `x : U A`
one can use
`AnalyticAt ℂ (fun z => T (direct x (toU A z))) (x : ℂ)`.
-/

section
noncomputable section

open Set Filter Path.Homotopic.Quotient
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Curves

/-! ## More identities of the path groupoid -/
namespace πpath

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {x y z : X}

protected theorem ind {motive : πpath x y → Prop}
    (mk : (p : Path x y) → motive (mk p)) (p : πpath x y) : motive p :=
  Path.Homotopic.Quotient.ind mk p

@[simp] lemma symm_refl (x : X) : (refl x).symm = refl x := rfl

@[simp] lemma symm_symm (p : πpath x y) : p.symm.symm = p := by
  induction p using πpath.ind with
  | mk p => exact congrArg mk p.symm_symm

@[simp] lemma symm_of_trans (p : πpath x y) (q : πpath y z) :
    (p.trans q).symm = q.symm.trans p.symm := by
  induction p using πpath.ind with
  | mk p =>
    induction q using πpath.ind with
    | mk q => exact congrArg mk (Path.trans_symm p q)

@[simp] lemma trans_symm_trans (p : πpath x y) (q : πpath x z) :
    p.trans (p.symm.trans q) = q := by
  rw [← trans_assoc, trans_symm, refl_trans]

@[simp] lemma symm_trans_trans (p : πpath x y) (q : πpath y z) :
    p.symm.trans (p.trans q) = q := by
  rw [← trans_assoc, symm_trans, refl_trans]

@[simp] lemma map_refl (x : X) (f : C(X,Y)) :
    (refl x).map f = refl (f x) := rfl

@[simp] lemma map_symm (p : πpath x y) (f : C(X,Y)) :
    p.symm.map f = (p.map f).symm := by
  induction p using πpath.ind with
  | mk p => rfl

@[simp] lemma map_trans (p : πpath x y) (q : πpath y z) (f : C(X,Y)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using πpath.ind with
  | mk p =>
    induction q using πpath.ind with
    | mk q => exact congrArg mk (p.map_trans q f.continuous)

@[simp] lemma map_id (p : πpath x y) :
    p.map (.id X) = p := by
  induction p using πpath.ind with
  | mk p => rfl

lemma cast_trans {x' y' z' : X} (p : πpath x y) (q : πpath y z)
    (hx : x' = x) (hy : y' = y) (hz : z' = z) :
    (p.trans q).cast hx hz = (p.cast hx hy).trans (q.cast hy hz) := by
  subst x' y' z'; simp

lemma cast_symm {x' y' : X} (p : πpath x y) (hx : x' = x) (hy : y' = y) :
    p.symm.cast hy hx = (p.cast hx hy).symm := by
  subst x' y'; simp

lemma trans_left_cancel (p : πpath x y) {q₁ q₂ : πpath y z}
    (h : p.trans q₁ = p.trans q₂) : q₁ = q₂ := by
  simpa using congrArg p.symm.trans h

lemma trans_right_cancel {p₁ p₂ : πpath x y} (q : πpath y z)
    (h : p₁.trans q = p₂.trans q) : p₁ = p₂ := by
  simpa using congrArg (·.trans q.symm) h

end πpath

/-! ## Segment homotopies and paths -/
section segments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s t : Set E}

/-- A straight-line homotopy. -/
lemma πpath.eq_of_segment {x y : s} (p q : Path x y)
    (h : ∀ b, segment ℝ (p b : E) (q b : E) ⊆ s) : mk p = mk q := by
  let f (a b : unitInterval) : E := Path.segment (p b : E) (q b : E) a
  have hf (a b) : f a b ∈ s := by
    apply h b
    rw [← Path.range_segment]
    exact mem_range_self (f := Path.segment _ _) a
  apply eq.mpr
  refine ⟨{
    toFun := fun (a,b) => ⟨f a b, hf a b⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_
  }⟩
  · exact Continuous.subtype_mk (by
      simp only [f, Path.segment_apply, AffineMap.lineMap_apply_module]
      exact ((continuous_const.sub continuous_fst.subtype_val).smul
        (p.continuous.subtype_val.comp continuous_snd)).add
        (continuous_fst.subtype_val.smul (q.continuous.subtype_val.comp continuous_snd))) _
  · intro b
    apply Subtype.ext
    exact Path.source _
  · intro b
    apply Subtype.ext
    exact Path.target _
  · intro a b hb
    change b = 0 ∨ b = 1 at hb
    rcases hb with hb | hb <;> simp [hb, f]

lemma πpath.eq_of_convex {x y : s} {p q : Path x y}
    (ht : Convex ℝ t) (hts : t ⊆ s)
    (hp : ∀ b, (p b : E) ∈ t)
    (hq : ∀ b, (q b : E) ∈ t) : mk p = mk q :=
  πpath.eq_of_segment p q fun b => (ht.segment_subset (hp b) (hq b)).trans hts

lemma πpath.allEq_of_convex {x y : s} (hs : Convex ℝ s)
    (p q : πpath x y) : p = q := by
  induction p using πpath.ind with | mk p =>
    induction q using πpath.ind with | mk q =>
      exact πpath.eq_of_convex hs (Subset.refl _) (fun b => (p b).prop) (fun b => (q b).prop)

/-- A segment path in the subspace. -/
def segPathRep (x y : s) (h : segment ℝ (x : E) y ⊆ s) : Path x y where
  toFun b := ⟨Path.segment (x : E) y b, h (Path.range_segment (x : E) y ▸ mem_range_self b)⟩
  continuous_toFun := (Path.segment _ _).continuous.subtype_mk _
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)

/-- Path class of a segment. -/
def segPath (x y : s) (h : segment ℝ (x : E) y ⊆ s) : πpath x y :=
  mk (segPathRep x y h)

variable {x y z : s}

lemma segPathRep_apply (h : segment ℝ (x : E) y ⊆ s) (b : unitInterval) :
    (segPathRep x y h b : E) = Path.segment (x : E) y b := rfl

lemma segPathRep_mem (h : segment ℝ (x : E) y ⊆ s) (b : unitInterval) :
    (segPathRep x y h b : E) ∈ segment ℝ (x : E) y := by
  rw [segPathRep_apply, ← Path.range_segment]
  exact mem_range_self b

@[simp] lemma segPath_refl (x : s) (h : segment ℝ (x : E) x ⊆ s) :
    segPath x x h = refl x := by
  apply congrArg mk
  ext b
  rw [segPathRep_apply, Path.segment_same]
  rfl

lemma segPath_symm (h : segment ℝ (x : E) y ⊆ s) :
    (segPath x y h).symm = segPath y x (by rwa [segment_symm]) := by
  unfold segPath
  rw [← mk_symm]
  apply congrArg mk
  ext b
  exact congrArg (fun p => p b) (Path.segment_symm (x : E) y)

lemma segPath_inclusion (hst : s ⊆ t) (h : segment ℝ (x : E) y ⊆ s) :
    (segPath x y h).map (.inclusion hst) = segPath _ _ (by exact h.trans hst) := rfl

lemma segPath_trans (ht : Convex ℝ t) (hts : t ⊆ s)
    (hx : (x : E) ∈ t) (hy : (y : E) ∈ t) (hz : (z : E) ∈ t) :
    (segPath x y ((ht.segment_subset hx hy).trans hts)).trans
        (segPath y z ((ht.segment_subset hy hz).trans hts)) =
      segPath x z ((ht.segment_subset hx hz).trans hts) := by
  let X : t := ⟨x, hx⟩
  let Y : t := ⟨y, hy⟩
  let Z : t := ⟨z, hz⟩
  let p := segPath X Y (ht.segment_subset hx hy)
  let q := segPath Y Z (ht.segment_subset hy hz)
  let r := segPath X Z (ht.segment_subset hx hz)
  let i := ContinuousMap.inclusion hts
  change (p.map i).trans (q.map i) = r.map i
  rw [← πpath.map_trans, πpath.allEq_of_convex ht (p.trans q) r]

lemma segPath_cast (h : segment ℝ (x : E) y ⊆ s) {x' y' : s}
    (hx : x' = x) (hy : y' = y) :
    (segPath x y h).cast hx hy = segPath x' y' (by rwa [hx,hy]) := by
  subst x' y'; simp

lemma exists_open_convex_of_segment_subset (hs : IsOpen s) {a b : E}
    (h : segment ℝ a b ⊆ s) :
    ∃ t ⊆ s, IsOpen t ∧ Convex ℝ t ∧ a ∈ t ∧ b ∈ t := by
  have hc : IsCompact (segment ℝ a b) := Path.range_segment a b ▸
    isCompact_range (Path.segment a b).continuous
  obtain ⟨δ,hδ,hsub⟩ := hc.exists_thickening_subset_open hs h
  exact ⟨_, hsub, Metric.isOpen_thickening, (convex_segment ..).thickening δ,
    Metric.self_subset_thickening hδ _ (left_mem_segment ..),
    Metric.self_subset_thickening hδ _ (right_mem_segment ..)⟩

lemma isOpen_segment_subset (hs : IsOpen s) :
    IsOpen {p : E × E | segment ℝ p.1 p.2 ⊆ s} := by
  refine isOpen_iff_mem_nhds.mpr fun _ hp => ?_
  obtain ⟨t, hsub, ho, hc, ha, hb⟩ := exists_open_convex_of_segment_subset hs hp
  exact mem_of_superset ((ho.prod ho).mem_nhds ⟨ha,hb⟩) fun p hp =>
    (hc.segment_subset hp.1 hp.2).trans hsub

lemma eventually_segment_subset (hs : IsOpen s) {a b : E}
    (h : segment ℝ a b ⊆ s) :
    ∀ᶠ c in 𝓝 b, segment ℝ a c ⊆ s :=
  (continuous_const.prodMk continuous_id).continuousAt.eventually
    ((isOpen_segment_subset hs).eventually_mem h)

end segments

/-! ## Punctured line -/
variable (A : Finset ℂ)

lemma isPathConnected_U : IsPathConnected (U A) :=
  A.finite_toSet.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact_mod_cast Nat.one_lt_two)

instance U_pathConnectedSpace : PathConnectedSpace (U A) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_U A)

instance U_locPathConnectedSpace : LocallyPathConnectedSpace (U A) :=
  (isOpen_U A).locallyPathConnectedSpace

open Classical in
/-- Include as a point of the punctured plane;
arbitrary value on the deleted points. -/
def toU (z : ℂ) : U A :=
  if h : z ∈ U A then ⟨z, h⟩ else Classical.ofNonempty

variable {A}

lemma toU_of_mem {z : ℂ} (h : z ∈ U A) : toU A z = ⟨z, h⟩ := dif_pos h

lemma coe_toU {z : ℂ} (h : z ∈ U A) : (toU A z : ℂ) = z := by rw [toU_of_mem h]

@[simp] lemma toU_coe (x : U A) : toU A x = x := toU_of_mem x.prop

lemma map_coe_nhds_U (x : U A) :
    map (fun y : U A => (y : ℂ)) (𝓝 x) = 𝓝 (x : ℂ) :=
  (map_nhds_subtype_val x).trans ((isOpen_U A).nhdsWithin_eq x.prop)

lemma map_toU_nhds (x : U A) :
    map (toU A) (𝓝 (x : ℂ)) = 𝓝 x := by
  rw [← map_coe_nhds_U, map_map]
  simp [Function.comp_def]

lemma tendsto_toU (x : U A) : Tendsto (toU A) (𝓝 (x : ℂ)) (𝓝 x) :=
  (map_toU_nhds x).le

lemma eventually_coe_toU (x : U A) : ∀ᶠ z in 𝓝 (x : ℂ), (toU A z : ℂ) = z :=
  ((isOpen_U A).eventually_mem x.prop).mono fun _ => coe_toU

/-! ## Direct paths -/

private def baseLeg (x : U A) : πpath (toU A 0) x :=
  mk (PathConnectedSpace.somePath _ _)

open Classical in
/-- The direct path class in `U A`: given by the straight segment if
that lies in `U A`; otherwise, an arbitrary choice respecting symmetry. -/
def direct (x y : U A) : πpath x y :=
  if h : segment ℝ (x : ℂ) y ⊆ U A then segPath x y h
  else (baseLeg x).symm.trans (baseLeg y)

variable {x y z : U A}

lemma direct_eq (h : segment ℝ (x : ℂ) y ⊆ U A) :
    direct x y = segPath x y h := dif_pos h

@[simp] lemma direct_refl (x : U A) : direct x x = refl x := by
  rw [direct_eq, segPath_refl]
  rw [segment_same]
  exact singleton_subset_iff.mpr x.prop

lemma direct_symm (x y : U A) : (direct x y).symm = direct y x := by
  by_cases h : segment ℝ (x : ℂ) y ⊆ U A
  · rw [direct_eq h, direct_eq (by rwa [segment_symm]), segPath_symm]
  · unfold direct
    rw [dif_neg h, dif_neg (by rwa [segment_symm])]
    simp

lemma direct_trans {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    (hx : (x : ℂ) ∈ s) (hy : (y : ℂ) ∈ s) (hz : (z : ℂ) ∈ s) :
    (direct x y).trans (direct y z) = direct x z := by
  rw [direct_eq ((hs.segment_subset hx hy).trans hsU),
    direct_eq ((hs.segment_subset hy hz).trans hsU),
    direct_eq ((hs.segment_subset hx hz).trans hsU)]
  exact segPath_trans hs hsU hx hy hz

lemma direct_inclusion {B : Finset ℂ} (hAB : U A ⊆ U B)
    (h : segment ℝ (x : ℂ) y ⊆ U A) :
    (direct x y).map (.inclusion hAB) = direct _ _ := by
  rw [direct_eq h, direct_eq (by exact h.trans hAB)]
  exact segPath_inclusion hAB h

lemma direct_cast {x' y' : U A} (hx : x' = x) (hy : y' = y) :
    (direct x y).cast hx hy = direct x' y' := by subst x' y'; simp

lemma eq_direct {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    {p : Path x y} (hp : ∀ b, (p b : ℂ) ∈ s) : mk p = direct x y := by
  have hx : (x : ℂ) ∈ s := p.source ▸ hp 0
  have hy : (y : ℂ) ∈ s := p.target ▸ hp 1
  rw [direct_eq ((hs.segment_subset hx hy).trans hsU)]
  exact πpath.eq_of_convex hs hsU hp
    fun b => hs.segment_subset hx hy (segPathRep_mem _ b)

lemma map_inclusion_eq_direct {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    {a b : s} (p : πpath a b) : p.map (.inclusion hsU) = direct _ _ := by
  induction p using πpath.ind with
  | mk p =>
    rw [← mk_map]
    exact eq_direct hs hsU (fun t => (p t).prop)

lemma eventually_segment_subset_U (x : U A) :
    ∀ᶠ y : U A in 𝓝 x, segment ℝ (x : ℂ) y ⊆ U A :=
  continuous_subtype_val.continuousAt.eventually <|
    eventually_segment_subset (isOpen_U A)
      (by rw [segment_same]; exact singleton_subset_iff.mpr x.prop)

lemma eventually_direct_trans (h : segment ℝ (x : ℂ) y ⊆ U A) :
    ∀ᶠ z in 𝓝 y, (direct x y).trans (direct y z) = direct x z := by
  obtain ⟨t, hsub, ho, hc, hx, hy⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  exact (continuous_subtype_val.continuousAt.eventually (ho.eventually_mem hy)).mono
    fun z hz => direct_trans hc hsub hx hy hz

lemma eventually_direct_trans_left (h : segment ℝ (y : ℂ) z ⊆ U A) :
    ∀ᶠ x in 𝓝 y, (direct x y).trans (direct y z) = direct x z := by
  obtain ⟨t, hsub, ho, hc, hy, hz⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  exact (continuous_subtype_val.continuousAt.eventually (ho.eventually_mem hy)).mono
    fun x hx => direct_trans hc hsub hx hy hz

/-- Moving both endpoints. -/
lemma eventually_direct_square (h : segment ℝ (x : ℂ) y ⊆ U A) :
    ∀ᶠ p in 𝓝 (x,y), (direct x y).trans (direct y p.2) =
      (direct x p.1).trans (direct p.1 p.2) := by
  obtain ⟨t, hsub, ho, hc, hx, hy⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  have ho' := ho.preimage (continuous_subtype_val (p := (· ∈ U A)))
  exact ((ho'.prod ho').eventually_mem (x := (x,y)) ⟨hx,hy⟩).mono fun p hp =>
    (direct_trans hc hsub hx hy hp.2).trans (direct_trans hc hsub hx hp.1 hp.2).symm

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- Curves.Localization.Defs
noncomputable section

open Path.Homotopic.Quotient

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

variable {A : Finset ℂ}

/-! ## Quantitative geometry -/

/-- Basic sizes for the punctures, in terms of one parameter `R`. -/
structure Geometry (A : Finset ℂ) (R : ℝ) : Prop where
  large : 100 ≤ R
  card_le : (A.card : ℝ) ≤ R
  norm_le {a : ℂ} : a ∈ A → ‖a‖ ≤ R / 4
  sep {a b : ℂ} : a ∈ A → b ∈ A → a ≠ b → 4 / R ≤ dist a b

/-- In the closed core (intended for `R > 0`). -/
structure InCore (R : ℝ) (x : U A) : Prop where
  norm_le : ‖(x : ℂ)‖ ≤ R
  le_dist {a : ℂ} : a ∈ A → 1 / R ≤ dist (x : ℂ) a

def core (A : Finset ℂ) (R : ℝ) : Set (U A) := {x | InCore R x}

/-- Endpoints in core, near each other relative to all punctures.
In particular, `direct x y` is given by the segment. The segment
itself needn't lie in the same core. -/
structure Edge (R : ℝ) (x y : U A) : Prop where
  source : InCore R x
  target : InCore R y
  left {a : ℂ} : a ∈ A → dist x y ≤ dist (x : ℂ) a / 2
  right {a : ℂ} : a ∈ A → dist x y ≤ dist (y : ℂ) a / 2

/-- A path class given by `n` steps along edges, allowing stationary
steps. For example, `Short R 0 p` means a constant path based in the core. -/
inductive Short (R : ℝ) {x : U A} : ℕ → {y : U A} → πpath x y → Prop where
| refl (hx : InCore R x) : Short R 0 (.refl x)
| step {n : ℕ} {y z : U A} {p : πpath x y} (hp : Short R n p) (h : Edge R y z) :
    Short R (n + 1) (p.trans (direct y z))

/-! ## Localization packet -/

/-- A generous polynomial overhead in the basic geometry parameter. -/
def overhead (R : ℝ) : ℝ := R ^ 200

/-- Radius of a larger core, for testing growth. -/
def testRadius (R X : ℝ) : ℝ := Real.exp (overhead R * X)

section
variable {M : Type*}

/-- `P` is a polynomial function of degree at most `n`,
in the sense of an ordinary linear combination of monomials. -/
def Poly [AddCommMonoid M] [Module ℂ M] (n : ℕ) (P : ℂ → M) : Prop :=
  ∃ f : ℕ → M, ∀ z, P z = ∑ i ∈ Finset.range (n + 1), z ^ i • f i

/-- Auxiliary condition on varying norms `N` on a set `K`: ability to
extend any value by a polynomial with mild norm cost, despite
possible bad conditioning of the coordinates. For constant norms,
automatic with `B ≥ 1`. -/
structure Extends [AddCommGroup M] [Module ℂ M] (K : Set (U A))
    (N : U A → Seminorm ℂ M) (n : ℕ) (B : ℝ) : Prop where
  sep {y} : y ∈ K → ∀ m : M, N y m = 0 → m = 0
  poly {y} : y ∈ K → ∀ m : M, ∃ P : ℂ → M,
    Poly n P ∧ P y = m ∧ ∀ z ∈ K, N z (P z) ≤ B * N y m

variable [NormedAddCommGroup M] [NormedSpace ℂ M] {x : U A}

/-- Analytic continuations with growth controlled in varying norms,
eligible for localization. -/
structure Test (R X : ℝ) (h : ℕ) (N : U A → Seminorm ℂ M)
    (q : ∀ y, πpath x y → M) : Prop where
  extn : Extends (core A (testRadius R X)) N h (Real.exp (X * h))
  analytic {y} (p : πpath x y) :
    AnalyticAt ℂ (fun z => q _ (p.trans (direct y (toU A z)))) (y : ℂ)
  growth {n : ℕ} {y} {p : πpath x y} : Short (testRadius R X) n p →
    N y (q y p) ≤ Real.exp (X * h + (n : ℝ) * h / (overhead R * X))

end

/-- Universal weight packet. All vector spaces to be tested can use
the same weights. -/
structure Packet (A : Finset ℂ) (R X : ℝ) (h : ℕ) where
  w : ∀ x y : U A, πpath x y →₀ ℂ
  short {x y p} : p ∈ (w x y).support → Short R ⌈overhead R * X ^ 2⌉₊ p
  diag {x : U A} : InCore R x → w x x = Finsupp.single (.refl x) 1
  mass (x y : U A) : ∑ p ∈ (w x y).support, ‖w x y p‖ ≤ Real.exp (overhead R * h)
  direct_lower {x y : U A} : InCore R x → InCore R y → dist x y ≤ 1 / overhead R →
    Real.exp (-overhead R * h) ≤ ‖w x y (direct x y)‖
  off_direct {x y : U A} : InCore R x → InCore R y → dist x y ≤ 1 / overhead R →
    ∀ s : Finset (πpath x y), direct x y ∉ s →
    ∑ p ∈ s, ‖w x y p‖ ≤ Real.exp (-(h : ℝ)) * ‖w x y (direct x y)‖
  localize {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    {x : U A} {N : U A → Seminorm ℂ M} {q : ∀ y, πpath x y → M} :
    InCore R x → Test R X h N q → ∃ P : ℂ → M, Poly ⌈overhead R * h⌉₊ P ∧ P x = q x (.refl x) ∧
      ∀ y, InCore R y →
        N y (P y - ∑ p ∈ (w x y).support, w x y p • q y p) ≤ Real.exp (-X * h)

/-- Quantitative localization theorem. -/
class KernelClaim : Prop where
  packet {A : Finset ℂ} {R X : ℝ} {h : ℕ} :
    Geometry A R → 1 ≤ X → 4 ≤ h → Nonempty (Packet A R X h)

/-- On a sheet local system one can separate points above a given
base point by holomorphic functions of polynomial growth (bounded
at the finite punctures). -/
def SeparatorClaim.{u} : Prop :=
  ∀ {A : Finset ℂ} {S : U A → Type u}
    (T : ∀ {x y}, πpath x y → S x ≃ S y),
    (∀ x, T (.refl x) = .refl _) →
    (∀ {x y z} (p : πpath x y) (q : πpath y z), T (p.trans q) = (T p).trans (T q)) →
    ∀ (x : U A) (s : S x), ∃ F : ∀ y, S y → ℂ,
      F x s = 1 ∧ (∀ i, i ≠ s → F x i = 0) ∧
      (∀ y i, AnalyticAt ℂ (fun z => F _ (T (direct y (toU A z)) i)) (y : ℂ)) ∧
      ∃ (d : ℕ) (B : ℝ), 0 < B ∧ ∀ y i, ‖F y i‖ ≤ B * (1 + ‖(y : ℂ)‖) ^ d

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

section
-- Curves.Localization.Geometry
/-!
# Short paths — basic lemmas

Cores exhaust the punctured plane. Short paths are monotone in both
parameters (for positive radius); every path class is short with
some parameters; can certify by relative motion over subintervals.
-/

noncomputable section

open Set Filter Path.Homotopic.Quotient Metric
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

variable {A : Finset ℂ} {R S X : ℝ}

/-! ## Basic geometry parameter -/

lemma Geometry.one_le (h : Geometry A R) : 1 ≤ R := (by norm_num : (1:ℝ) ≤ 100).trans h.large

lemma Geometry.pos (h : Geometry A R) : 0 < R := one_pos.trans_le h.one_le

lemma Geometry.mono (h : Geometry A R) (hrs : R ≤ S) : Geometry A S where
  large := h.large.trans hrs
  card_le := h.card_le.trans hrs
  norm_le ha := (h.norm_le ha).trans (by gcongr)
  sep ha hb hab := le_trans (div_le_div_of_nonneg_left (by norm_num) h.pos hrs) (h.sep ha hb hab)

lemma eventually_geometry (A : Finset ℂ) : ∀ᶠ R in atTop, Geometry A R := by
  have h₁ : ∀ᶠ R in atTop, ∀ a ∈ A, ‖a‖ ≤ R / 4 := by
    exact A.eventually_all.mpr fun a _ =>
      (eventually_ge_atTop (‖a‖ * 4)).mono fun _ => (le_div_iff₀ (by norm_num)).mpr
  have h₂ : ∀ᶠ R in atTop, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 4 / R ≤ dist a b := by
    refine A.eventually_all.mpr fun a _ => A.eventually_all.mpr fun b _ => ?_
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (4 / dist a b)]
      with R hR h hab
    exact (div_le_iff₀' hR).mpr ((div_le_iff₀ (dist_pos.mpr hab)).mp h)
  filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop (A.card : ℝ), h₁, h₂]
    with R hR h hc hs
  exact ⟨hR, h, fun {_} => hc _, fun ha => hs _ ha _⟩

lemma Geometry.subset (h : Geometry A R) {B : Finset ℂ} (hBA : B ⊆ A) : Geometry B R where
  large := h.large
  card_le := (Nat.cast_le.mpr (Finset.card_le_card hBA)).trans h.card_le
  norm_le ha := h.norm_le (hBA ha)
  sep ha hb := h.sep (hBA ha) (hBA hb)

lemma overhead_mono (hR : 0 ≤ R) (hrs : R ≤ S) : overhead R ≤ overhead S :=
  pow_le_pow_left₀ hR hrs _

lemma overhead_ge (hR : 1 ≤ R) : R ≤ overhead R :=
  le_self_pow₀ hR (by decide)

lemma overhead_pos (hR : 0 < R) : 0 < overhead R :=
  pow_pos hR _

lemma testRadius_pos (R X : ℝ) : 0 < testRadius R X := Real.exp_pos _

lemma testRadius_ge (hR : 1 ≤ R) (hX : 1 ≤ X) : R ≤ testRadius R X := calc
  _ ≤ overhead R := overhead_ge hR
  _ ≤ overhead R * X := le_mul_of_one_le_right (overhead_pos (one_pos.trans_le hR)).le hX
  _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

/-! ## Cores -/

variable {x y z : U A}

@[simp] lemma mem_core : x ∈ core A R ↔ InCore R x := .rfl

lemma InCore.mono (hx : InCore R x) (hR : 0 < R) (hrs : R ≤ S) : InCore S x where
  norm_le := hx.norm_le.trans hrs
  le_dist ha := (one_div_le_one_div_of_le hR hrs).trans (hx.le_dist ha)

lemma core_mono (hR : 0 < R) (hrs : R ≤ S) : core A R ⊆ core A S :=
  fun _ hx => InCore.mono hx hR hrs

lemma dist_pos_puncture (x : U A) {a : ℂ} (ha : a ∈ A) :
    0 < dist (x : ℂ) a :=
  dist_pos.mpr fun he => x.prop (he.symm ▸ ha)

lemma mem_U_of_separated (hR : 0 < R) {z : ℂ}
    (h : ∀ a ∈ A, 1 / R ≤ dist z a) : z ∈ U A :=
  fun hz => (one_div_pos.mpr hR).not_ge ((h z hz).trans_eq (dist_self _))

lemma image_val_core (A : Finset ℂ) (hR : 0 < R) :
    Subtype.val '' core A R = closedBall 0 R ∩ ⋂ a ∈ A, {z | 1 / R ≤ dist z a} := by
  ext w
  simp only [mem_inter_iff, mem_closedBall_zero_iff, mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hw.norm_le, fun _ => hw.le_dist⟩
  · rintro ⟨hn, hd⟩
    exact ⟨⟨w, mem_U_of_separated hR hd⟩, ⟨hn, fun {_} => hd _⟩, rfl⟩

lemma isCompact_core (A : Finset ℂ) (hR : 0 < R) :
    IsCompact (core A R) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_val_core A hR]
  exact (isCompact_closedBall ..).inter_right
    (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const))

lemma eventually_subset_core {K : Set (U A)} (hK : IsCompact K) :
    ∀ᶠ R in atTop, K ⊆ core A R := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image continuous_subtype_val.norm.continuousOn
  have hd : ∀ᶠ R in atTop, ∀ a ∈ A, ∀ y ∈ K, 1 / R ≤ dist (y : ℂ) a := by
    refine A.eventually_all.mpr fun a ha => ?_
    obtain ⟨d, hd, hd'⟩ := hK.exists_forall_le'
      (continuous_subtype_val.dist continuous_const).continuousOn
      (fun y _ => dist_pos_puncture y ha)
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (1 / d)] with R hR h y hy
    exact ((div_le_iff₀' hR).mpr ((div_le_iff₀ hd).mp h)).trans (hd' y hy)
  filter_upwards [eventually_ge_atTop B, hd] with R hR hd y hy
  exact ⟨(hB (mem_image_of_mem _ hy)).trans hR, fun ha => hd _ ha y hy⟩

lemma eventually_inCore (x : U A) : ∀ᶠ R in atTop, InCore R x := by
  filter_upwards [eventually_subset_core (K := {x}) isCompact_singleton]
    with R h using h (mem_singleton x)

lemma InCore.ball_subset (hx : InCore R x) : ball (x : ℂ) (1 / R) ⊆ U A :=
  fun _ hz h => (hx.le_dist h).not_gt (mem_ball'.mp hz)

lemma InCore.of_near (hx : InCore R x) {d : ℝ} (hxy : dist x y ≤ d)
    (hn : R + d ≤ S) (hd : 1 / S + d ≤ 1 / R) : InCore S y where
  norm_le := by
    calc
      _ ≤ ‖(x : ℂ)‖ + dist (x : ℂ) y := by
        rw [dist_comm, dist_eq_norm]
        exact norm_le_insert' ..
      _ ≤ R + d := add_le_add hx.norm_le hxy
      _ ≤ _ := hn
  le_dist {a} ha := by
    have h := hd.trans (hx.le_dist ha)
    change dist (x : ℂ) y ≤ d at hxy
    linarith [dist_triangle (x : ℂ) y a]

lemma InCore.of_close (hx : InCore R x) (hR : 1 ≤ R)
    (hxy : dist x y ≤ 1 / R / 2) : InCore (2 * R) y := by
  apply hx.of_near hxy
  · linarith [one_div_le_one_div_of_le one_pos hR]
  · rw [mul_comm 2, ← div_div]; linarith

lemma core_subset_interior (A : Finset ℂ) (hR : 0 < R) (hrs : R < S) :
    core A R ⊆ interior (core A S) := by
  intro x hx
  let d := min (S - R) (1 / R - 1 / S)
  have hd : 0 < d := lt_min (sub_pos.mpr hrs)
    (sub_pos.mpr (one_div_lt_one_div_of_lt hR hrs))
  refine mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (ball_mem_nhds x hd) fun y hy => ?_)
  exact InCore.of_near hx (mem_ball'.mp hy).le
    (le_sub_iff_add_le'.mp (min_le_left ..))
    (le_sub_iff_add_le'.mp (min_le_right ..))

/-! ## Edges -/

lemma Edge.refl (hx : InCore R x) : Edge R x x := by
  refine ⟨hx, hx, ?_, ?_⟩ <;> intro _ _ <;> rw [dist_self] <;> positivity

lemma Edge.symm (h : Edge R x y) : Edge R y x :=
  ⟨h.target, h.source,
    fun ha => (dist_comm y x).trans_le (h.right ha),
    fun ha => (dist_comm y x).trans_le (h.left ha)⟩

lemma Edge.mono (h : Edge R x y) (hR : 0 < R) (hrs : R ≤ S) : Edge S x y :=
  ⟨h.source.mono hR hrs, h.target.mono hR hrs, h.left, h.right⟩

lemma Edge.of_dist (hx : InCore R x) (hy : InCore R y)
    (hxy : dist x y ≤ 1 / R / 2) : Edge R x y :=
  ⟨hx, hy,
    fun ha => hxy.trans (by gcongr; exact hx.le_dist ha),
    fun ha => hxy.trans (by gcongr; exact hy.le_dist ha)⟩

lemma Edge.of_close (hx : InCore R x) (hR : 1 ≤ R)
    (hxy : dist x y ≤ 1 / R / 4) : Edge (2 * R) x y := by
  have hr := one_pos.trans_le hR
  exact .of_dist (hx.mono hr (by linarith)) (hx.of_close hR (by
      linarith [one_div_pos.mpr hr]))
    (by rw [mul_comm 2, ← div_div]; linarith)

lemma isCompact_edges (A : Finset ℂ) (hR : 0 < R) :
    IsCompact {p : U A × U A | Edge R p.1 p.2} := by
  let K := core A R
  have heq : {p : U A × U A | Edge R p.1 p.2} = K ×ˢ K ∩ ⋂ a ∈ A,
      ({p | dist p.1 p.2 ≤ dist (p.1 : ℂ) a / 2} ∩ {p | dist p.1 p.2 ≤ dist (p.2 : ℂ) a / 2}) := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_prod, mem_iInter]
    exact ⟨fun h => ⟨⟨h.source, h.target⟩, fun _ ha => ⟨h.left ha, h.right ha⟩⟩,
      fun h => ⟨h.1.1, h.1.2, fun ha => (h.2 _ ha).1, fun ha => (h.2 _ ha).2⟩⟩
  rw [heq]
  refine ((isCompact_core A hR).prod (isCompact_core A hR)).inter_right ?_
  refine isClosed_iInter fun a => isClosed_iInter fun _ => IsClosed.inter ?_ ?_
  all_goals exact isClosed_le (continuous_fst.dist continuous_snd) (by fun_prop)

/-- An open convex region centered at x and containing every edge
neighbor of x. (All of ℂ if A is empty.) -/
def bubble (x : U A) : Set ℂ :=
  ⋂ a ∈ A, ball (x : ℂ) (dist (x : ℂ) a)

lemma mem_bubble {t : ℂ} :
    t ∈ bubble x ↔ ∀ a ∈ A, dist (x : ℂ) t < dist (x : ℂ) a := by
  simp only [bubble, mem_iInter, mem_ball']

lemma isOpen_bubble (x : U A) : IsOpen (bubble x) :=
  isOpen_biInter_finset fun _ _ => isOpen_ball

lemma convex_bubble (x : U A) : Convex ℝ (bubble x) :=
  convex_iInter fun _ => convex_iInter fun _ => convex_ball ..

lemma self_mem_bubble (x : U A) : (x : ℂ) ∈ bubble x :=
  mem_bubble.mpr fun _ ha => (dist_self _).trans_lt (dist_pos_puncture x ha)

lemma bubble_subset (x : U A) : bubble x ⊆ U A :=
  fun _ ht ha => lt_irrefl _ (mem_bubble.mp ht _ ha)

lemma Edge.mem_bubble (h : Edge R x y) : (y : ℂ) ∈ bubble x :=
  Kernel.mem_bubble.mpr fun _ ha =>
    (h.left ha).trans_lt (half_lt_self (dist_pos_puncture x ha))

lemma Edge.segment_subset (h : Edge R x y) :
    segment ℝ (x : ℂ) y ⊆ U A :=
  ((convex_bubble x).segment_subset (self_mem_bubble x) h.mem_bubble).trans (bubble_subset x)

lemma Edge.direct_trans (h : Edge R x y) (g : Edge S y z) :
    (direct x y).trans (direct y z) = direct x z :=
  Curves.direct_trans (convex_bubble y) (bubble_subset y)
    h.symm.mem_bubble (self_mem_bubble y) g.mem_bubble

lemma Edge.segment_core (h : Edge R x y) {t : U A}
    (ht : (t : ℂ) ∈ segment ℝ (x : ℂ) y) : InCore (2 * R) t where
  norm_le := by
    have hx := h.source.norm_le
    have ht' : ‖(t : ℂ)‖ ≤ R :=
      mem_closedBall_zero_iff.mp ((convex_closedBall (0 : ℂ) R).segment_subset
        (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr h.target.norm_le) ht)
    linarith [norm_nonneg (x : ℂ)]
  le_dist {a} ha := by
    have hxt : dist (x : ℂ) t ≤ dist (x : ℂ) a / 2 :=
      mem_closedBall'.mp ((convex_closedBall (x : ℂ) (dist (x : ℂ) a / 2)).segment_subset
        (mem_closedBall_self (by positivity)) (mem_closedBall'.mpr (h.left ha)) ht)
    rw [mul_comm 2, ← div_div]
    linarith [dist_triangle (x : ℂ) t a, h.source.le_dist ha]

/-! ## Short paths -/

variable {n m : ℕ} {p : πpath x y}

lemma Short.source (hp : Short R n p) : InCore R x := by
  induction hp with
  | refl hx => exact hx
  | step _ _ ih => exact ih

lemma Short.target (hp : Short R n p) : InCore R y := by
  cases hp with
  | refl hx => exact hx
  | step _ h => exact h.target

lemma Edge.short (h : Edge R x y) : Short R 1 (direct x y) := by
  simpa only [refl_trans] using (Short.refl h.source).step h

lemma Short.trans (hp : Short R n p) {q : πpath y z} (hq : Short R m q) :
    Short R (n + m) (p.trans q) := by
  induction hq with
  | refl _ => simpa only [trans_refl, Nat.add_zero] using hp
  | step _ h ih =>
    rw [← trans_assoc, ← Nat.add_assoc]
    exact ih.step h

lemma Short.symm (hp : Short R n p) : Short R n p.symm := by
  induction hp with
  | refl hx => exact Short.refl hx
  | step _ h ih =>
    rw [πpath.symm_of_trans, direct_symm, Nat.add_comm]
    exact h.symm.short.trans ih

lemma Short.cast (hp : Short R n p) {x' y' : U A}
    (hx : x' = x) (hy : y' = y) : Short R n (p.cast hx hy) := by
  subst x' y'
  simpa using hp

lemma Short.mono_length (hp : Short R n p) (hnm : n ≤ m) : Short R m p := by
  induction m, hnm using Nat.le_induction with
  | base => exact hp
  | succ _ _ ih =>
    simpa only [direct_refl, trans_refl] using ih.step (Edge.refl hp.target)

lemma Short.mono_radius (hp : Short R n p) (hR : 0 < R) (hrs : R ≤ S) : Short S n p := by
  induction hp with
  | refl hx => exact Short.refl (hx.mono hR hrs)
  | step _ h ih => exact ih.step (h.mono hR hrs)

lemma Short.mono (hp : Short R n p) (hR : 0 < R) (hrs : R ≤ S) (hnm : n ≤ m) : Short S m p :=
  (hp.mono_length hnm).mono_radius hR hrs

/-! Inclusion of punctured lines -/
section

variable {B : Finset ℂ}

lemma InCore.inclusion (hx : InCore R x) (hAB : U A ⊆ U B) :
    InCore R (inclusion hAB x) :=
  let h : (B : Set ℂ) ⊆ A := compl_subset_compl.mp hAB
  ⟨hx.norm_le, fun ha => hx.le_dist (h ha)⟩

lemma Edge.inclusion (h : Edge R x y) (hAB : U A ⊆ U B) :
    Edge R (inclusion hAB x) (inclusion hAB y) :=
  let hh : (B : Set ℂ) ⊆ A := compl_subset_compl.mp hAB
  ⟨h.source.inclusion hAB, h.target.inclusion hAB,
    fun ha => h.left (hh ha), fun ha => h.right (hh ha)⟩

lemma Short.inclusion (hp : Short R n p) (hAB : U A ⊆ U B) :
    Short R n (p.map (.inclusion hAB)) := by
  induction hp with
  | refl hx => exact Short.refl (hx.inclusion hAB)
  | step _ h ih =>
    rw [πpath.map_trans, direct_inclusion hAB h.segment_subset]
    exact ih.step (h.inclusion hAB)

end

/-! ## A relative motion criterion -/

lemma iterate_unit (P : ℕ → unitInterval → Prop) (hn : 0 < n)
    (h₀ : P 0 0)
    (hstep : ∀ k < n, ∀ a b : unitInterval, a ≤ b → dist a b ≤ 1 / (n : ℝ) →
        P k a → P (k + 1) b) :
    P n 1 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let t (k : ℕ) (hk : k ≤ n) : unitInterval :=
    ⟨k / (n : ℝ), by positivity, (div_le_one hn').mpr (by exact_mod_cast hk)⟩
  have H (k : ℕ) (hk : k ≤ n) : P k (t k hk) := by
    induction k with
    | zero =>
      simpa [t] using h₀
    | succ k ih =>
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have he : (t k hk' : ℝ) ≤ t (k + 1) hk :=
        show (k : ℝ) / n ≤ ((k + 1 : ℕ) : ℝ) / n by gcongr; exact Nat.le_succ _
      refine hstep _ hk _ _ he ?_ (ih hk')
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr he)]
      dsimp [t]
      rw [← sub_div]
      simp
  simpa [t, hn'.ne'] using H n le_rfl

/-- It suffices that motions in `1/n` time stay within the relative scale of an edge. -/
lemma short_of_motion {γ : Path x y} (hn : 0 < n)
    (h : ∀ s t : unitInterval, dist s t ≤ 1 / (n : ℝ) → Edge R (γ s) (γ t)) :
    Short R n (mk γ) := by
  have H : Short R n (mk (γ.subpath 0 1)) := by
    refine iterate_unit (fun k t => Short R k (mk (γ.subpath 0 t))) hn ?_ ?_
    · rw [γ.subpath_self, mk_refl]
      exact Short.refl (h 0 0 (by rw [dist_self]; positivity)).source
    · intro k _ s t hst hd hk
      have heq : mk (γ.subpath s t) = direct (γ s) (γ t) := by
        refine eq_direct (convex_bubble (γ s)) (bubble_subset _) ?_
        intro b
        obtain ⟨u, hu, hu'⟩ := (γ.range_subpath_of_le s t hst).le (mem_range_self b)
        have hd' : dist s u ≤ dist s t := by
          rw [Subtype.dist_eq, Subtype.dist_eq]
          exact Real.dist_le_of_mem_uIcc left_mem_uIcc (Icc_subset_uIcc hu)
        rw [← hu']
        exact (h s u (hd'.trans hd)).mem_bubble
      have heq' : mk ((γ.subpath 0 s).trans (γ.subpath s t)) = mk (γ.subpath 0 t) :=
        eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩
      rw [← heq', mk_trans, heq]
      exact hk.step (h s t hd)
  rw [γ.subpath_zero_one, mk_cast] at H
  simpa using H.cast γ.source.symm γ.target.symm

lemma exists_short_of_inCore {γ : Path x y} (hR : 0 < R)
    (h : ∀ t, InCore R (γ t)) : ∃ n, Short R n (mk γ) := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) (1 / R / 2) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n + 1, short_of_motion (by omega) ?_⟩
  intro s t hst
  exact .of_dist (h s) (h t) (hcont (hst.trans_lt (by simpa using hn))).le

lemma exists_short (p : πpath x y) :
    ∃ R, Geometry A R ∧ ∃ n, Short R n p := by
  induction p using πpath.ind with
  | mk γ =>
    obtain ⟨R, hR, h⟩ := ((eventually_geometry A).and
      (eventually_subset_core (isCompact_range γ.continuous))).exists
    exact ⟨R, hR, exists_short_of_inCore hR.pos fun t => h (mem_range_self t)⟩

lemma eventually_short (p : πpath x y) :
    ∀ᶠ R in atTop, Short R ⌈R⌉₊ p := by
  obtain ⟨S, hS, n, h⟩ := exists_short p
  filter_upwards [eventually_ge_atTop S, eventually_ge_atTop (n : ℝ)] with R hrs hn
  exact h.mono hS.pos hrs (Nat.cast_le.mp (hn.trans (Nat.le_ceil R)))

lemma eventually_short_nat (p : πpath x y) :
    ∀ᶠ n : ℕ in atTop, Short n n p := by
  simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_short p)

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

section
-- Curves.Localization.ModerateSpec
/-!
# Moderate growth version of localization (specification)

With a *global* growth condition one can get exact norm inequalities
and doesn't need the `Extends` test. In fact this result can be used
to supply the latter test for other bundles sharing the same geometry.

* `ModerateClaim`: main ingredient.
* `ModerateClaim.with_multiplier`: allow a weight in the growth
  bound (e.g., a polynomial clearing poles).
-/

noncomputable section

open Path.Homotopic.Quotient

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

/-- Extra exponent allowed in the moderate bound. -/
def extra (A : Finset ℂ) : ℕ := 1000 * (A.card + 2)

section
variable {A : Finset ℂ} {x : U A} {M : Type*}

/-- Analytic continuation condition on a function of path classes
from a fixed point; as in `Test`. -/
def Hol [NormedAddCommGroup M] [NormedSpace ℂ M] (q : ∀ y, πpath x y → M) : Prop :=
  ∀ {y} (p : πpath x y),
    AnalyticAt ℂ (fun z => q _ (p.trans (direct y (toU A z)))) (y : ℂ)

end

/-- Efficient polynomial gauges from moderate multivalued sections.

Given a germ admitting analytic continuation with a polynomial
growth bound, its central value can be matched by a polynomial with
pointwise seminorms bounded using those of the continuation values.
The degree overhead and loss factor are independent of the dimension
and the growth constant. -/
class ModerateClaim : Prop where
  extend {A : Finset ℂ} {R : ℝ}
    {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    {x : U A} {q : ∀ y, πpath x y → M} {d : ℕ} :
    Geometry A R → InCore R x → Hol q →
    (∃ C : ℝ, ∀ y p, ‖q y p‖ ≤ C * (1 + ‖(y : ℂ)‖) ^ d) →
    ∃ P : ℂ → M, Poly (d + extra A) P ∧ P x = q x (.refl x) ∧
      ∀ y, InCore R y → ∀ (N : Seminorm ℂ M) (B : ℝ), (∀ p, N (q y p) ≤ B) →
        N (P y) ≤ R ^ extra A * B

variable {A : Finset ℂ} {x : U A}

lemma Hol.smul {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {q : ∀ y, πpath x y → M} (hq : Hol q)
    {D : ℂ → ℂ} (hD : ∀ y : U A, AnalyticAt ℂ D (y : ℂ)) :
    Hol (x := x) (fun y p => D y • q y p) := by
  intro y p
  refine AnalyticAt.smul ?_ (hq p)
  exact (hD y).congr ((eventually_coe_toU y).mono fun z hz => congrArg D hz.symm)

variable [ModerateClaim] {R : ℝ}
variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]

lemma ModerateClaim.with_multiplier
    {D : ℂ → ℂ} (hD : ∀ y : U A, AnalyticAt ℂ D (y : ℂ)) (hxD : D x ≠ 0)
    (hg : Geometry A R) (hx : InCore R x)
    {q : ∀ y, πpath x y → M} (hq : Hol q)
    {d : ℕ} (hgr : ∃ C : ℝ, ∀ (y : U A) p, ‖D y‖ * ‖q y p‖ ≤ C * (1 + ‖(y : ℂ)‖) ^ d) :
    ∃ P : ℂ → M, Poly (d + extra A) P ∧ P x = q x (.refl x) ∧
      ∀ y, InCore R y → ∀ (N : Seminorm ℂ M) (B : ℝ), (∀ p, N (q y p) ≤ B) →
        N (P y) ≤ R ^ extra A * (‖D y‖ / ‖D x‖) * B := by
  let f (y : U A) (p : πpath x y) := (D y / D x) • q y p
  have hf : Hol f := hq.smul (D := fun z => D z / D x) fun y =>
    (hD y).div analyticAt_const hxD
  have hfgr : ∃ C : ℝ, ∀ y p, ‖f y p‖ ≤ C * (1 + ‖(y : ℂ)‖) ^ d := by
    obtain ⟨C, hC⟩ := hgr
    refine ⟨C / ‖D x‖, fun y p => ?_⟩
    dsimp only [f]
    rw [norm_smul, norm_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hC y p) (norm_nonneg _)
  obtain ⟨P, hpoly, hPx, hP⟩ := ModerateClaim.extend hg hx hf hfgr
  refine ⟨P, hpoly, ?_, ?_⟩
  · simpa [f, hxD] using hPx
  · intro y hy N B hB
    rw [mul_assoc]
    apply hP y hy N
    intro p
    dsimp only [f]
    rw [map_smul_eq_mul, norm_div]
    exact mul_le_mul_of_nonneg_left (hB p) (by positivity)

omit [ModerateClaim] in
/-- A single loss bound works in `with_multiplier`, independently of
the two evaluation points. -/
lemma exists_bound_moderate_multiplier
    {D : ℂ → ℂ} (hD : ∀ y : U A, ContinuousAt D (y : ℂ))
    (hne : ∀ y : U A, D y ≠ 0)
    (hR : 0 < R) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y : U A, InCore R x → InCore R y →
      R ^ extra A * (‖D y‖ / ‖D x‖) ≤ L := by
  have hd : Continuous (fun y : U A => D y) := continuous_iff_continuousAt.mpr fun y =>
    (hD y).comp continuous_subtype_val.continuousAt
  have hc : Continuous (fun p : U A × U A => R ^ extra A * (‖D p.2‖ / ‖D p.1‖)) :=
    continuous_const.mul ((hd.comp continuous_snd).norm.div (hd.comp continuous_fst).norm
      (fun _ => norm_ne_zero_iff.mpr (hne _)))
  obtain ⟨L, hL⟩ := ((isCompact_core A hR).prod (isCompact_core A hR)).bddAbove_image hc.continuousOn
  exact ⟨max L 1, lt_max_of_lt_right one_pos, fun x y hx hy =>
    (hL ⟨(x,y), ⟨hx,hy⟩, rfl⟩).trans (le_max_left ..)⟩

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

section
-- Curves.Localization.Schottky
/-!
# Effective bounds on holomorphic maps omitting two values

Inputs for an elementary uniformization argument, and to control constants
in localization. We include a Bloch estimate (also used later for packing).
For Schottky, after taking a suitable log to omit the integers, lifting
through cosh gives a function omitting a net; Bloch controls its derivative.

Also convenience results about locally bounded holomorphic families.
-/

open Filter Metric Set
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Disc

variable {c : ℂ} {r : ℝ} {f : ℂ → ℂ}

/-! ## Lifts -/

theorem exists_log (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c r) ∧
      (∀ z ∈ ball c r, Complex.exp (g z) = f z) ∧ g c = Complex.log (f c) := by
  have hc := mem_ball_self (x := c) hr
  have hsc : IsSimplyConnected (ball c r) := by
    have := (convex_ball c r).contractibleSpace ⟨_, hc⟩
    exact inferInstanceAs (SimplyConnectedSpace (ball c r))
  obtain ⟨h, hh, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball
    hf.continuousOn (by rintro ⟨x, hx, h0⟩; exact hn x hx h0)
  have hd : DifferentiableOn ℂ h (ball c r) := by
    intro z hz
    have hU := isOpen_ball.mem_nhds hz
    exact (HasDerivAt.of_comp_left (hh.continuousAt hU) (Complex.hasDerivAt_exp _)
      (hf.differentiableAt hU).hasDerivAt (Complex.exp_ne_zero _)
      (he.eventuallyEq_of_mem hU)).differentiableAt.differentiableWithinAt
  refine ⟨fun z => h z + (Complex.log (f c) - h c), hd.add_const _, ?_, by ring⟩
  intro z hz
  simp only [EqOn, Function.comp_apply] at he
  rw [Complex.exp_add, he hz, Complex.exp_sub, he hc, Complex.exp_log (hn c hc),
    div_self (hn c hc), mul_one]

private theorem exists_sqrt (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c r) ∧
      ∀ z ∈ ball c r, g z ^ 2 = f z := by
  obtain ⟨h, hd, he, -⟩ := exists_log hr hf hn
  refine ⟨fun z => Complex.exp (h z / 2), (hd.div_const _).cexp, fun z hz => ?_⟩
  rw [sq, ← Complex.exp_add, add_halves, he z hz]

theorem exists_based_sqrt (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, f z ≠ 0)
    {x a : ℂ} (hx : x ∈ ball c r) (ha : a ^ 2 = f x) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c r) ∧
      (∀ z ∈ ball c r, g z ^ 2 = f z) ∧ g x = a := by
  obtain ⟨g, hd, he⟩ := exists_sqrt (pos_of_mem_ball hx) hf hn
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((he _ hx).trans ha.symm) with h | h
  · exact ⟨g, hd, he, h⟩
  · exact ⟨fun z => -g z, hd.neg, fun z hz => by rw [neg_sq, he z hz], neg_eq_iff_eq_neg.mpr h⟩

/-! ## Bloch estimate -/

/-- Derivative varying in norm by a bounded factor: quantitative
open mapping, via square root of f minus an omitted value. -/
private theorem local_bloch (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    {x : ℂ} {M s : ℝ} (hs : 0 < s) (hsub : closedBall x s ⊆ ball c r)
    (hx : ‖deriv f x‖ = M)
    (hM : ∀ z ∈ closedBall x s, ‖deriv f z‖ ≤ 2 * M) :
    ball (f x) (M * s / 10) ⊆ f '' ball c r := by
  intro a ha
  rw [mem_ball, dist_comm, dist_eq_norm] at ha
  have mp : 0 < M * s := by linarith [norm_nonneg (f x - a)]
  by_contra ha'
  obtain ⟨g, gd, ge⟩ := exists_sqrt hr (hf.sub_const a)
    (fun z hz => sub_ne_zero.mpr (fun e => ha' ⟨_, hz, e⟩))
  have hxc := mem_closedBall_self (x := x) hs.le
  have hU := isOpen_ball.mem_nhds (hsub hxc)
  have de : 2 * g x * deriv g x = deriv f x := by
    have hfg : (fun z => f z - a) =ᶠ[𝓝 x] g ^ 2 :=
      eventually_of_mem hU fun z hz => (ge z hz).symm
    simpa using (((gd.differentiableAt hU).hasDerivAt.pow 2).congr_of_eventuallyEq hfg).unique
      ((hf.differentiableAt hU).hasDerivAt.sub_const a)
  have hbound : ‖deriv g x‖ * s ≤ √((21 / 10) * (M * s)) := by
    rw [← le_div_iff₀ hs]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs
      (gd.diffContOnCl_ball hsub) fun z hz => Real.le_sqrt_of_sq_le ?_
    have hz' := sphere_subset_closedBall hz
    rw [← norm_pow, ge z (hsub hz')]
    have var := (convex_closedBall x s).norm_image_sub_le_of_norm_deriv_le
      (fun z' hz' => hf.differentiableAt (isOpen_ball.mem_nhds (hsub hz'))) hM hxc hz'
    rw [← dist_eq_norm_sub z x, mem_sphere.mp hz] at var
    linarith [norm_sub_le_norm_sub_add_norm_sub (f z) (f x) a]
  have bad : (M * s)^2 ≤ 4 * (M * s / 10) * (21/10 * (M * s)) := calc
    _ = 4 * ‖g x‖ ^ 2 * (‖deriv g x‖ * s)^2 := by
        rw [← hx, ← de, norm_mul, norm_mul, Complex.norm_ofNat]
        ring
    _ ≤ _ := by
        have hxg : ‖g x‖ ^ 2 ≤ M * s / 10 := by
          rw [← norm_pow, ge x (hsub hxc)]
          exact ha.le
        gcongr
        exact (Real.le_sqrt (by positivity) (by positivity)).mp hbound
  linarith [sq_pos_of_pos mp]

/-- Bloch: the image contains a disc of a definite size. -/
theorem bloch (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r)) :
    ∃ a : ℂ, ball a (‖deriv f c‖ * r / 40) ⊆ f '' ball c r := by
  rcases (norm_nonneg (deriv f c)).eq_or_lt with h | h
  · exact ⟨0, by simp [← h]⟩
  have hsub := closedBall_subset_ball (x := c) (half_lt_self hr)
  have hc := mem_closedBall_self (x := c) (half_pos hr).le
  have co : ContinuousOn (fun z => ‖deriv f z‖ * (r/2 - dist z c)) (closedBall c (r/2)) :=
    (((hf.deriv isOpen_ball).continuousOn.mono hsub).norm).mul
      (continuous_const.sub (continuous_id.dist continuous_const)).continuousOn
  obtain ⟨x, _, hmax⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨_, hc⟩ co
  have base : ‖deriv f c‖ * (r/2) ≤ ‖deriv f x‖ * (r/2 - dist x c) := by
    simpa using hmax hc
  let s := (r/2 - dist x c) / 2
  have hs : 0 < s := half_pos (pos_of_mul_pos_right ((mul_pos h (half_pos hr)).trans_le base)
    (norm_nonneg _))
  have hds : ∀ z ∈ closedBall x s, s ≤ r/2 - dist z c := by
    intro z hz
    rw [mem_closedBall] at hz
    unfold s at *
    linarith [dist_triangle z x c]
  have hss : closedBall x s ⊆ closedBall c (r/2) :=
    fun z hz => mem_closedBall.mpr (by linarith [hds z hz])
  refine ⟨f x, (ball_subset_ball ?_).trans (local_bloch hr hf hs (hss.trans hsub) rfl ?_)⟩
  · dsimp [s]; linarith
  · intro z hz
    refine le_of_mul_le_mul_right ?_ hs
    calc
      ‖deriv f z‖ * s ≤ ‖deriv f z‖ * (r/2 - dist z c) := by gcongr; exact hds z hz
      _ ≤ ‖deriv f x‖ * (r/2 - dist x c) := hmax (hss hz)
      _ = _ := by dsimp [s]; ring

/-! ## Schottky estimate -/

private theorem real_cosh_net (x : ℝ) :
    ∃ y : ℝ, ∃ m : ℤ, |y - x| ≤ 4 ∧ Real.cosh y = m := by
  wlog hx : 0 ≤ x generalizing x
  · obtain ⟨y, m, hy, he⟩ := this (-x) (by linarith)
    exact ⟨-y, m, by rwa [show -y - x = -(y - -x) by ring, abs_neg], by rwa [Real.cosh_neg]⟩
  have hgap : Real.cosh x + 1 ≤ Real.cosh (x + 4) := by
    rw [Real.cosh_eq, Real.cosh_eq, Real.exp_add]
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 4) (Real.exp_pos x).le,
      Real.exp_pos (-(x+4)), Real.add_one_le_exp x,
      Real.exp_le_exp.mpr (show -x ≤ x by linarith)]
  obtain ⟨y, ⟨h₁, h₂⟩, he⟩ := intermediate_value_Icc (show x ≤ x + 4 by linarith)
    Real.continuous_cosh.continuousOn ⟨Int.le_ceil _, (Int.ceil_lt_add_one _).le.trans hgap⟩
  exact ⟨y, _, abs_le.mpr ⟨by linarith, by linarith⟩, he⟩


private theorem cosh_net (z : ℂ) :
    ∃ w : ℂ, ∃ m : ℤ, dist w z ≤ 12 ∧ Complex.cosh w = m := by
  obtain ⟨y, m, hy, he⟩ := real_cosh_net z.re
  obtain ⟨n, ⟨hl, hr⟩⟩ := (existsUnique_add_zsmul_mem_Ico
    (by positivity : (0:ℝ) < 2 * Real.pi) 0 z.im).exists
  refine ⟨↑y + n • (2 * Real.pi * Complex.I), m, ?_, ?_⟩
  · rw [dist_eq_norm]
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    rw [show (12:ℝ) = 4 + 8 by norm_num]
    apply add_le_add
    · simpa
    · simp [zsmul_eq_mul] at hl hr ⊢
      exact abs_le.mpr ⟨by linarith, by linarith [Real.pi_le_four]⟩
  · rw [Complex.cosh_periodic.zsmul n _, ← Complex.ofReal_cosh, he]
    push_cast
    rfl

private theorem hexp (w : ℂ) :
    ‖Complex.exp w‖ ≤ 2 * ‖Complex.cosh w‖ + 1 := by
  rcases le_total ‖Complex.exp w‖ 1 with h | h
  · exact h.trans (by linarith [norm_nonneg (Complex.cosh w)])
  calc
    ‖Complex.exp w‖ = ‖2 * Complex.cosh w - Complex.exp (-w)‖ := by
      congr 1; unfold Complex.cosh; ring
    _ ≤ _ := (norm_sub_le ..).trans (by
      rw [norm_mul, Complex.norm_ofNat, Complex.exp_neg, norm_inv]
      exact add_le_add le_rfl (inv_le_one_of_one_le₀ h))

private theorem hcosh (w v : ℂ) :
    ‖Complex.cosh v‖ ≤ Real.exp ‖v - w‖ * (2 * ‖Complex.cosh w‖ + 1) := by
  have aux (a b : ℂ) : ‖Complex.exp a‖ ≤ Real.exp ‖a - b‖ * (2 * ‖Complex.cosh b‖ + 1) := by
    calc
      ‖Complex.exp a‖ = Real.exp (a - b).re * ‖Complex.exp b‖ := by
        rw [← Complex.norm_exp, ← norm_mul, ← Complex.exp_add, sub_add_cancel]
      _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr (Complex.re_le_norm _)) (hexp _)
        (norm_nonneg _) (Real.exp_pos _).le
  have h := aux (-v) (-w)
  rw [← neg_sub', norm_neg, Complex.cosh_neg] at h
  rw [Complex.cosh, norm_div, Complex.norm_ofNat]
  linarith [norm_add_le (Complex.exp v) (Complex.exp (-v)), aux v w]

private theorem exists_acosh (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, ∀ m : ℤ, f z ≠ m) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c r) ∧
      ∀ z ∈ ball c r, Complex.cosh (h z) = f z := by
  have harg : ∀ z ∈ ball c r, f z ^ 2 - 1 ≠ 0 := by
    intro z hz
    rw [← one_pow (n := 2), sq_sub_sq]
    exact mul_ne_zero
      (mt eq_neg_of_add_eq_zero_left (by simpa using hn z hz (-1)))
      (sub_ne_zero.mpr (by simpa using hn z hz 1))
  obtain ⟨w, wd, we⟩ := exists_sqrt hr ((hf.pow 2).sub_const 1) harg
  have hid (z) (hz : z ∈ ball c r) : (f z + w z) * (f z - w z) = 1 := by
    rw [← sq_sub_sq, we z hz]
    change _ - (f z ^ 2 - 1) = _
    ring
  obtain ⟨h, hd, he, -⟩ := exists_log hr (hf.add wd)
    (fun z hz => left_ne_zero_of_mul_eq_one (hid z hz))
  refine ⟨h, hd, fun z hz => ?_⟩
  rw [Complex.cosh, Complex.exp_neg, he z hz]
  change (_ + (f z + w z)⁻¹) / _ = _
  rw [inv_eq_of_mul_eq_one_right (hid z hz)]
  simp

private theorem omit_int_bound {s : ℝ} (hs : 0 ≤ s) (hsr : s < r)
    (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, ∀ m : ℤ, f z ≠ m)
    {z : ℂ} (hz : z ∈ closedBall c s) :
    ‖f z‖ ≤ Real.exp (480 / (r - s) * s) * (2 * ‖f c‖ + 1) := by
  obtain ⟨h, hd, he⟩ := exists_acosh (hs.trans_lt hsr) hf hn
  have hs' : 0 < r - s := sub_pos.mpr hsr
  have sub := closedBall_subset_ball (x := c) hsr
  have hd' : ∀ x ∈ closedBall c s, ‖deriv h x‖ ≤ 480 / (r - s) := by
    intro x hx
    have sub' : ball x (r - s) ⊆ ball c r :=
      ball_subset_ball' (by linarith [mem_closedBall.mp hx])
    rw [le_div_iff₀ hs']
    by_contra! bad
    obtain ⟨a, ha⟩ := bloch hs' (hd.mono sub')
    obtain ⟨w, m, hw, hew⟩ := cosh_net a
    obtain ⟨y, hy, rfl⟩ := ha (mem_ball.mpr (hw.trans_lt (by linarith)))
    exact hn y (sub' hy) m ((he y (sub' hy)).symm.trans hew)
  have hc := mem_closedBall_self (x := c) hs
  have var := (convex_closedBall c s).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hd.differentiableAt (isOpen_ball.mem_nhds (sub hx))) hd' hc hz
  rw [← he c (sub hc), ← he z (sub hz)]
  refine (hcosh (h c) (h z)).trans ?_
  gcongr
  refine var.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rwa [← dist_eq_norm]

/-- Effective Schottky bound. -/
theorem schottky {s : ℝ} (hs : 0 ≤ s) (hsr : s < r)
    (hf : DifferentiableOn ℂ f (ball c r))
    (h0 : ∀ z ∈ ball c r, f z ≠ 0)
    (h1 : ∀ z ∈ ball c r, f z ≠ 1)
    {z : ℂ} (hz : z ∈ closedBall c s) :
    |Real.log ‖f z‖| ≤ Real.exp (480 / (r - s) * s) * (2 * ‖Complex.log (f c)‖ + 8) := by
  have ht : (2 * Real.pi * Complex.I) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast mul_ne_zero (by norm_num) Real.pi_ne_zero) Complex.I_ne_zero
  obtain ⟨g, gd, ge, gc⟩ := exists_log (hs.trans_lt hsr) hf h0
  have hn : ∀ x ∈ ball c r, ∀ m : ℤ, g x / (2 * Real.pi * Complex.I) ≠ m := by
    intro x hx m e
    apply h1 x hx
    rw [← ge x hx, (div_eq_iff ht).mp e, Complex.exp_int_mul_two_pi_mul_I]
  rw [← ge z (closedBall_subset_ball hsr hz), Complex.norm_exp, Real.log_exp, ← gc]
  refine (Complex.abs_re_le_norm _).trans ?_
  have bd := omit_int_bound hs hsr (gd.div_const (2 * Real.pi * Complex.I)) hn hz
  change ‖g z / (2 * Real.pi * Complex.I)‖ ≤ _ * (2 * ‖g c / (2 * Real.pi * Complex.I)‖ + 1) at bd
  rw [norm_div, norm_div, div_le_iff₀ (norm_pos_iff.mpr ht), mul_assoc,
    add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ht)] at bd
  refine bd.trans ?_
  gcongr
  rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  linarith [Real.pi_le_four]

private theorem schottky' {s : ℝ} {a b : ℂ} {B : ℝ} (hab : a ≠ b)
    (hs : 0 ≤ s) (hsr : s < r)
    (hf : DifferentiableOn ℂ f (ball c r))
    (ha : ∀ z ∈ ball c r, f z ≠ a)
    (hb : ∀ z ∈ ball c r, f z ≠ b)
    (hB : Real.exp (480 / (r - s) * s) * (2 * ‖Complex.log ((f c - a) / (b - a))‖ + 8) ≤ B)
    {z : ℂ} (hz : z ∈ closedBall c s) :
    Real.exp (-B) * ‖b - a‖ ≤ ‖f z - a‖ ∧ ‖f z‖ ≤ Real.exp B * ‖b - a‖ + ‖a‖ := by
  have hba := sub_ne_zero.mpr hab.symm
  have h0 : ∀ x ∈ ball c r, (f x - a) / (b - a) ≠ 0 :=
    fun x hx => div_ne_zero (sub_ne_zero.mpr (ha x hx)) hba
  have h1 : ∀ x ∈ ball c r, (f x - a) / (b - a) ≠ 1 := by
    intro x hx
    simpa [div_eq_one_iff_eq hba] using hb x hx
  obtain ⟨l, u⟩ := abs_le.mp ((schottky hs hsr
    ((hf.sub_const _).div_const _) h0 h1 hz).trans hB)
  have hp := norm_pos_iff.mpr (h0 z (closedBall_subset_ball hsr hz))
  have hpl := (Real.le_log_iff_exp_le hp).mp l
  have hpu := (Real.log_le_iff_le_exp hp).mp u
  rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hba)] at hpl
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hba)] at hpu
  exact ⟨hpl, (norm_le_norm_sub_add (f z) a).trans (by gcongr)⟩

theorem schottky_uniform {s : ℝ} {a b : ℂ} (hab : a ≠ b)
    (hs : 0 ≤ s) (hsr : s < r) (c w : ℂ) :
    ∃ δ > 0, ∃ C : ℝ, ∀ ⦃f : ℂ → ℂ⦄, DifferentiableOn ℂ f (ball c r) → f c = w →
      (∀ z ∈ ball c r, f z ≠ a) →
      (∀ z ∈ ball c r, f z ≠ b) →
      ∀ z ∈ closedBall c s, δ ≤ ‖f z - a‖ ∧ ‖f z‖ ≤ C := by
  let B := Real.exp (480 / (r - s) * s) * (2 * ‖Complex.log ((w - a) / (b - a))‖ + 8)
  refine ⟨Real.exp (-B) * ‖b - a‖, mul_pos (Real.exp_pos _)
      (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)), Real.exp B * ‖b - a‖ + ‖a‖,
    fun f hf he ha hb z hz => schottky' hab hs hsr hf ha hb ?_ hz⟩
  rw [he]

private theorem log_bound {z : ℂ} (l : 1/4 ≤ ‖z‖) (u : ‖z‖ ≤ 1) :
    ‖Complex.log z‖ ≤ 7 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  rw [abs_of_nonpos (Real.log_nonpos (by linarith) u)]
  have hl : -3 ≤ Real.log ‖z‖ := by
    rw [Real.le_log_iff_exp_le (by linarith), Real.exp_neg]
    exact (show (Real.exp 3)⁻¹ ≤ 1/4 by
      rw [← one_div]
      gcongr; linarith [Real.add_one_le_exp 3]).trans l
  linarith [(Complex.abs_arg_le_pi z).trans Real.pi_le_four]

/-- Crude polynomial bound sufficing for kernel normalization. -/
theorem schottky_small {R : ℝ} (hR : 100 ≤ R)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (h0 : ‖f 0‖ ≤ R)
    (ha : ∀ z ∈ ball 0 1, f z ≠ -(2 * R : ℂ))
    (hb : ∀ z ∈ ball 0 1, f z ≠ 2 * R)
    {z : ℂ} (hz : ‖z‖ ≤ 1/1000) :
    ‖f z‖ ≤ R^20 := by
  let a := -(2 * R : ℂ)
  let b := (2 * R : ℂ)
  have hp : 0 < R := by linarith
  have ha' : ‖a‖ = 2 * R := by simp [a, abs_of_pos hp]
  have hb' : ‖b - a‖ = 4 * R := by
    rw [show b - a = 4 * R by unfold a b; ring]
    simp [abs_of_pos hp]
  have hab := sub_ne_zero.mp (norm_pos_iff.mp (show 0 < ‖b - a‖ by rw [hb']; positivity))
  have hlog : ‖Complex.log ((f 0 - a) / (b - a))‖ ≤ 7 := by
    apply log_bound
    · rw [norm_div, hb', le_div_iff₀ (by positivity), norm_sub_rev]
      linarith [norm_le_norm_sub_add a (f 0)]
    · rw [norm_div, hb', div_le_iff₀ (by positivity)]
      linarith [norm_sub_le (f 0) a]
  have half : Real.exp (1/2) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have B : Real.exp (480 / (1 - 1/1000) * (1/1000)) *
      (2 * ‖Complex.log ((f 0 - a) / (b - a))‖ + 8) ≤ 44 := by
    rw [show (44:ℝ) = 2 * (2 * 7 + 8) by norm_num]
    gcongr
    exact le_trans (Real.exp_le_exp.mpr (by norm_num)) half
  have be : Real.exp 44 ≤ R^15 := calc
    _ = Real.exp (1/2) ^ 88 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ 2 ^ 88 := by gcongr
    _ ≤ 100 ^ 15 := by norm_num
    _ ≤ _ := by gcongr
  refine (schottky' hab.symm (by norm_num) (by norm_num) hf ha hb B (by simpa using hz)).2.trans ?_
  rw [ha', hb']
  have hr1 : 1 ≤ R := by linarith
  calc
    _ ≤ R^15 * (4 * R) + R^15 * (2 * R) := add_le_add
      (by gcongr)
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr1))
    _ = R^16 * 6 := by ring
    _ ≤ R^16 * R^4 := by
      gcongr
      exact le_trans (by linarith) (le_self_pow₀ hr1 (by decide))
    _ = _ := by ring

/-! ## Normal family lemmas -/

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set ℂ} {L : Filter ι} {F : ι → ℂ → E} {g : ℂ → E}

/-- Pointwise limits of bounded holomorphic functions converge locally uniformly. -/
theorem locallyUniform_of_bounded [L.NeBot] {C : ℝ} (hU : IsOpen U)
    (hF : ∀ᶠ i in L, DifferentiableOn ℂ (F i) U ∧ ∀ x ∈ U, ‖F i x‖ ≤ C)
    (hpt : ∀ x ∈ U, Tendsto (fun i => F i x) L (𝓝 (g x))) :
    TendstoLocallyUniformlyOn F g L U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  let k := (C + C) / s
  have lip : ∀ᶠ i in L, ∀ y ∈ ball x s, dist (F i y) (F i x) ≤ k * dist y x := by
    filter_upwards [hF] with i hi y hy
    exact Complex.dist_le_div_mul_dist_of_mapsTo_ball (hi.1.mono hsub)
      (fun z hz => mem_closedBall.mpr ((dist_le_norm_add_norm ..).trans
        (add_le_add (hi.2 z (hsub hz)) (hi.2 x hx)))) hy
  refine ⟨ball x s ∩ {y | k * dist y x < ε/3}, mem_nhdsWithin_of_mem_nhds ?_, ?_⟩
  · refine inter_mem (ball_mem_nhds _ hs)
      ((isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_)
    simpa using hε
  · filter_upwards [lip, Metric.tendsto_nhds.mp (hpt x hx) (ε/3) (by positivity)]
      with i hi hix y hy
    refine (dist_triangle4 _ (g x) (F i x) _).trans_lt ?_
    have hgy : dist (g y) (g x) ≤ k * dist y x :=
      le_of_tendsto ((hpt y (hsub hy.1)).dist (hpt x hx)) (lip.mono fun _ h => h y hy.1)
    rw [dist_comm (g x), dist_comm (F i x) (F i y)]
    linarith [hi y hy.1, (show k * dist y x < ε/3 from hy.2)]

theorem holomorphic_of_bounded [L.NeBot] [CompleteSpace E] {C : ℝ}
    (hU : IsOpen U)
    (hF : ∀ᶠ i in L, DifferentiableOn ℂ (F i) U ∧ ∀ x ∈ U, ‖F i x‖ ≤ C)
    (hpt : ∀ x ∈ U, Tendsto (fun i => F i x) L (𝓝 (g x))) :
    DifferentiableOn ℂ g U :=
  (locallyUniform_of_bounded hU hF hpt).differentiableOn (hF.mono fun _ h => h.1) hU

theorem normal_limit [ProperSpace E] (p : Ultrafilter ι)
    (hF : ∀ x ∈ U, ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧
      ∃ C : ℝ, ∀ᶠ i in (p : Filter ι), DifferentiableOn ℂ (F i) V ∧ ∀ y ∈ V, ‖F i y‖ ≤ C) :
    ∃ g : ℂ → E, DifferentiableOn ℂ g U ∧
      ∀ x ∈ U, ∀ a : ι → ℂ, Tendsto a p (𝓝 x) → Tendsto (fun i => F i (a i)) p (𝓝 (g x)) := by
  have hpt : ∀ x : ℂ, ∃ y : E, x ∈ U → Tendsto (fun i => F i x) p (𝓝 y) := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨_, -, -, hxV, C, hb⟩ := hF x hx
      have he : ∀ᶠ i in (p : Filter ι), F i x ∈ closedBall 0 C :=
        hb.mono fun i h => mem_closedBall_zero_iff.mpr (h.2 x hxV)
      obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : E) C).ultrafilter_le_nhds
        (p.map fun i => F i x) (le_principal_iff.mpr he)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose g hg using hpt
  have gd : DifferentiableOn ℂ g U := by
    intro x hx
    obtain ⟨V, sub, ho, hxV, C, hb⟩ := hF x hx
    exact ((holomorphic_of_bounded ho hb (fun y hy => hg y (sub hy))).differentiableAt
      (ho.mem_nhds hxV)).differentiableWithinAt
  refine ⟨g, gd, fun x hx a ha => ?_⟩
  obtain ⟨V, sub, ho, hxV, C, hb⟩ := hF x hx
  exact (locallyUniform_of_bounded ho hb (fun y hy => hg y (sub hy))).tendsto_comp
    ((gd.continuousOn x hx).mono sub) hxV (by rwa [ho.nhdsWithin_eq hxV])

end OAI.NumberTheory.Transcendence.Curves.Kernel.Disc
end

section
-- Curves.Localization.Uniformization
/-!
# Uniformization of open sets omitting two points, for localization

For bounded targets, consider projections with analytic inverse branches
as desired, but from a possibly smaller open subset of the disc.
Try to *minimize* the absolute derivative at 0. Pullback through
two-sheeted disc maps branched at omitted points shows that domains of
near minimizers must fill out the disc. Now exhaust the actual target by
bounded targets and take limits, using normality (Schottky), both of
projections and of inverse branches.

No global statements like surjectivity needed. We use the local
disc-lifting property directly instead of covering-space terminology.

Also prove the derivative square-sum estimate for inverse branches
by Bloch and a packing bound.
-/

open Filter Metric Set
open scoped Topology ComplexConjugate

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Disc

def D : Set ℂ := ball 0 1

theorem open_D : IsOpen D := isOpen_ball

theorem zero_D : (0 : ℂ) ∈ D := mem_ball_self one_pos

theorem mem_D {z : ℂ} : z ∈ D ↔ ‖z‖ < 1 := mem_ball_zero_iff

/-- Inverse branch on B of the map f from V. -/
structure Branch (f : ℂ → ℂ) (V B : Set ℂ) (s : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ s B
  maps : MapsTo s B V
  rightInv : ∀ ⦃y : ℂ⦄, y ∈ B → f (s y) = y

/-- Projection to U based at x, from (possibly a subset V of)
the unit disc, with disc lifting property. -/
structure Cover (U : Set ℂ) (x : ℂ) (V : Set ℂ) (f : ℂ → ℂ) : Prop where
  open_target : IsOpen U
  open_source : IsOpen V
  sub : V ⊆ D
  zero : 0 ∈ V
  base : f 0 = x
  diff : DifferentiableOn ℂ f V
  maps : MapsTo f V U
  branch {c : ℂ} {r : ℝ} : ball c r ⊆ U →
    ∀ ⦃z : ℂ⦄, z ∈ V → f z ∈ ball c r →
    ∃ s : ℂ → ℂ, Branch f V (ball c r) s ∧ s (f z) = z

variable {U V : Set ℂ} {x z a : ℂ} {f : ℂ → ℂ}

/-! ## Disc automorphisms -/

private def T (a z : ℂ) : ℂ := (a - z) / (1 - conj a * z)

private theorem T_zero (a : ℂ) : T a 0 = a := by simp [T]

private theorem T_self (a : ℂ) : T a a = 0 := by simp [T]

private theorem gap_pos (hz : z ∈ D) : 0 < 1 - ‖z‖^2 :=
  sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_D.mp hz) (by decide))

private theorem T_den_lt (ha : a ∈ D) (hz : z ∈ D) : ‖a - z‖ < ‖1 - conj a * z‖ := by
  have h : ‖1 - conj a * z‖^2 - ‖a - z‖^2 = (1 - ‖a‖^2) * (1 - ‖z‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_sub, map_one, map_mul,
      Complex.normSq_conj, starRingEnd_self_apply, one_mul]
    ring
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (sub_pos.mp (h.symm ▸ mul_pos
    (gap_pos ha) (gap_pos hz)))

private theorem T_den (ha : a ∈ D) (hz : z ∈ D) : 1 - conj a * z ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (T_den_lt ha hz))

private theorem T_maps (ha : a ∈ D) : MapsTo (T a) D D := by
  intro z hz
  rw [mem_D, T, norm_div, div_lt_one (norm_pos_iff.mpr (T_den ha hz))]
  exact T_den_lt ha hz

private theorem T_twice (ha : a ∈ D) (hz : z ∈ D) : T a (T a z) = z := by
  rw [T, div_eq_iff (T_den ha (T_maps ha hz))]
  have h : a - z = T a z * (1 - conj a * z) := (div_eq_iff (T_den ha hz)).mp rfl
  linear_combination h

private theorem T_deriv (ha : a ∈ D) (hz : z ∈ D) :
    HasDerivAt (T a) ((-(1 - ‖a‖ ^ 2) : ℝ) / (1 - conj a * z)^2) z := by
  convert! ((hasDerivAt_id' z).const_sub a).div
    (((hasDerivAt_id' z).const_mul (conj a)).const_sub 1) (T_den ha hz) using 1
  rw [Complex.sq_norm, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one, ← Complex.mul_conj]
  ring

private theorem T_diff (ha : a ∈ D) : DifferentiableOn ℂ (T a) D :=
  fun _ hz => (T_deriv ha hz).differentiableAt.differentiableWithinAt

private theorem T_deriv_zero (ha : a ∈ D) :
    ‖deriv (T a) 0‖ = 1 - ‖a‖^2 := by
  rw [(T_deriv ha zero_D).deriv, mul_zero, sub_zero, one_pow, div_one,
    Complex.norm_real, norm_neg, Real.norm_of_nonneg (gap_pos ha).le]

private theorem T_deriv_self (ha : a ∈ D) :
    ‖deriv (T a) a‖ = (1 - ‖a‖^2)⁻¹ := by
  have e : 1 - conj a * a = (↑(1 - ‖a‖^2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.sq_norm, Complex.ofReal_sub, Complex.ofReal_one]
  rw [(T_deriv ha ha).deriv, norm_div, norm_pow, e, Complex.norm_real,
    norm_neg, Complex.norm_real, Real.norm_of_nonneg (gap_pos ha).le]
  field_simp [(gap_pos ha).ne']

/-! ## Branch derivative estimates -/

theorem schwarz_pick {s : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (sd : DifferentiableOn ℂ s (ball z r)) (sm : MapsTo s (ball z r) D) :
    ‖deriv s z‖ * r ≤ 1 - ‖s z‖^2 := by
  have hz := mem_ball_self (x := z) hr
  have ha := sm hz
  have cd := (T_diff ha).comp sd sm
  have cm : MapsTo (T (s z) ∘ s) (ball z r) (closedBall ((T (s z) ∘ s) z) 1) := by
    rw [Function.comp_apply, T_self]
    exact ((T_maps ha).comp sm).mono_right ball_subset_closedBall
  have h := Complex.norm_deriv_le_div_of_mapsTo_ball cd cm hr
  rw [deriv_comp z (T_deriv ha ha).differentiableAt (sd.differentiableAt (ball_mem_nhds _ hr)),
    norm_mul, T_deriv_self ha, le_div_iff₀ hr, mul_assoc, inv_mul_le_iff₀ (gap_pos ha), mul_one] at h
  exact h

theorem Cover.diffAt (h : Cover U x V f) (hz : z ∈ V) :
    DifferentiableAt ℂ f z :=
  h.diff.differentiableAt (h.open_source.mem_nhds hz)

theorem Cover.deriv_branch (h : Cover U x V f) {B : Set ℂ} (hB : IsOpen B)
    {s : ℂ → ℂ} (hs : Branch f V B s) {y : ℂ} (hy : y ∈ B) :
    deriv f (s y) * deriv s y = 1 := by
  have e : f ∘ s =ᶠ[𝓝 y] id := eventually_of_mem (hB.mem_nhds hy) fun _ h' => hs.rightInv h'
  rw [← deriv_comp y (h.diffAt (hs.maps hy)) (hs.diff.differentiableAt (hB.mem_nhds hy)),
    e.deriv_eq, deriv_id]

theorem Cover.lower_deriv_gap (h : Cover U x V f) (hz : z ∈ V) {r : ℝ}
    (hr : 0 < r) (sub : ball (f z) r ⊆ U) :
    r ≤ ‖deriv f z‖ * (1 - ‖z‖^2) := by
  have hy := mem_ball_self (x := f z) hr
  obtain ⟨s, hs, e⟩ := h.branch sub hz hy
  have d := h.deriv_branch isOpen_ball hs hy
  have b := schwarz_pick hr hs.diff (hs.maps.mono_right h.sub)
  rw [e] at b d
  calc
    r = ‖deriv f z‖ * (‖deriv s (f z)‖ * r) := by
        rw [← mul_assoc, ← norm_mul, d, norm_one, one_mul]
    _ ≤ _ := by gcongr

theorem Cover.lower_deriv (h : Cover U x V f) (hz : z ∈ V) {r : ℝ}
    (hr : 0 < r) (sub : ball (f z) r ⊆ U) :
    r ≤ ‖deriv f z‖ :=
  (h.lower_deriv_gap hz hr sub).trans (mul_le_of_le_one_right (norm_nonneg _)
    (sub_le_self _ (sq_nonneg _)))

theorem Cover.deriv_ne_zero (h : Cover U x V f) (hz : z ∈ V) : deriv f z ≠ 0 := by
  obtain ⟨_, hr, sub⟩ := Metric.isOpen_iff.mp h.open_target (f z) (h.maps hz)
  exact norm_pos_iff.mp (hr.trans_le (h.lower_deriv hz hr sub))

/-! ## Squaring operation -/

variable {b : ℂ}

private theorem sq_mem_D : z^2 ∈ D ↔ z ∈ D := by
  rw [mem_D, mem_D, norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg _) (by decide)]

private def ψ (b : ℂ) : ℂ → ℂ := T (b^2) ∘ (T b ^ 2)

private theorem ψ_zero (b : ℂ) : ψ b 0 = 0 := by
  simp [ψ, T_zero, T_self]

private theorem ψ_diff (hb : b ∈ D) : DifferentiableOn ℂ (ψ b) D :=
  (T_diff (sq_mem_D.mpr hb)).comp ((T_diff hb).pow _) fun _ hz =>
    sq_mem_D.mpr (T_maps hb hz)

private theorem ψ_deriv (hb : b ∈ D) :
    ‖deriv (ψ b) 0‖ = 2 * ‖b‖ / (1 + ‖b‖^2) := by
  have ha := sq_mem_D.mpr hb
  have d := ((T_diff hb).differentiableAt (open_D.mem_nhds zero_D)).hasDerivAt.pow 2
  have e : (T b ^ 2) 0 = b^2 := by simp [T_zero]
  rw [ψ, deriv_comp _ ((T_diff ha).differentiableAt (open_D.mem_nhds (e.symm ▸ ha))) d.differentiableAt,
    d.deriv, e, T_zero, norm_mul, T_deriv_self ha, norm_pow, norm_mul, T_deriv_zero hb]
  norm_num
  rw [show 1 - (‖b‖^2)^2 = (1 - ‖b‖^2) * (1 + ‖b‖^2) by ring]
  field_simp [(gap_pos hb).ne']

private theorem ψ_lift (hb : b ∈ D) {c : ℂ} {r : ℝ} {s : ℂ → ℂ}
    (sd : DifferentiableOn ℂ s (ball c r))
    (sm : MapsTo s (ball c r) D) (sn : ∀ y ∈ ball c r, s y ≠ b^2)
    {y : ℂ} (hy : y ∈ ball c r) (hz : z ∈ D) (sy : s y = ψ b z) :
    ∃ t : ℂ → ℂ, DifferentiableOn ℂ t (ball c r) ∧ MapsTo t (ball c r) D ∧
      (∀ w ∈ ball c r, ψ b (t w) = s w) ∧ t y = z := by
  have ha := sq_mem_D.mpr hb
  have ne : ∀ w ∈ ball c r, T (b^2) (s w) ≠ 0 :=
    fun w hw => div_ne_zero (sub_ne_zero.mpr (sn w hw).symm) (T_den ha (sm hw))
  have base : T b z ^ 2 = T (b^2) (s y) := by
    rw [sy]
    exact (T_twice ha (sq_mem_D.mpr (T_maps hb hz))).symm
  obtain ⟨q, qd, qe, qy⟩ := exists_based_sqrt ((T_diff ha).comp sd sm) ne hy base
  have qm : MapsTo q (ball c r) D := by
    intro w hw
    rw [← sq_mem_D, qe w hw]
    exact T_maps ha (sm hw)
  refine ⟨T b ∘ q, (T_diff hb).comp qd qm, (T_maps hb).comp qm, fun w hw => ?_, ?_⟩
  · change T _ ((T b (T b (q w)))^2) = s w
    rw [T_twice hb (qm hw), qe w hw]
    exact T_twice ha (sm hw)
  · rw [Function.comp_apply, qy, T_twice hb hz]

private theorem ψ_cover (h : Cover U x V f) (hb : b ∈ D) (hn : b^2 ∉ V) :
    Cover U x (D ∩ ψ b ⁻¹' V) (f ∘ ψ b) where
  open_target := h.open_target
  open_source := (ψ_diff hb).continuousOn.isOpen_inter_preimage open_D h.open_source
  sub := inter_subset_left
  zero := ⟨zero_D, by rw [mem_preimage, ψ_zero]; exact h.zero⟩
  base := by rw [Function.comp_apply, ψ_zero, h.base]
  diff := h.diff.comp ((ψ_diff hb).mono inter_subset_left) (fun _ hz => hz.2)
  maps _ hz := h.maps hz.2
  branch sub z hz hy := by
    obtain ⟨s, hs, e⟩ := h.branch sub hz.2 hy
    obtain ⟨t, td, tm, te, ty⟩ := ψ_lift hb hs.diff (hs.maps.mono_right h.sub)
      (fun _ hw => ne_of_mem_of_not_mem (hs.maps hw) hn) hy hz.1 e
    refine ⟨t, ⟨td, fun w hw => ⟨tm hw, ?_⟩, fun w hw => ?_⟩, ty⟩
    · rw [mem_preimage, te w hw]; exact hs.maps hw
    · rw [Function.comp_apply, te w hw]; exact hs.rightInv hw

/-! ## Approximate projections for bounded targets -/

private theorem initial_cover (ho : IsOpen U) (hx : x ∈ U) {R : ℝ} (hR : 0 < R)
    (hbound : U ⊆ ball x R) :
    ∃ V f, Cover U x V f := by
  let F (z : ℂ) := z * R + x
  have Fd : Differentiable ℂ F := by unfold F; fun_prop
  let G (w : ℂ) := (w - x) / R
  have Gd : Differentiable ℂ G := by unfold G; fun_prop
  have hr : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have F0 : F 0 = x := by simp [F]
  have FG (w : ℂ) : F (G w) = w := by simp [F, G, hr]
  have GF (z : ℂ) : G (F z) = z := by simp [F, G, hr]
  have Gm : MapsTo G U D := by
    intro w hw
    unfold G
    rw [mem_D, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR,
      ← dist_eq_norm]
    exact hbound hw
  refine ⟨F ⁻¹' U, F, ⟨ho, ho.preimage Fd.continuous, ?_, ?_, F0, Fd.differentiableOn,
    mapsTo_preimage .., ?_⟩⟩
  · exact fun z hz => GF z ▸ Gm (show F z ∈ U from hz)
  · rwa [mem_preimage, F0]
  · intro c r sub z _ _
    refine ⟨G, ⟨Gd.differentiableOn, fun w hw => ?_, fun _ _ => FG _⟩, GF z⟩
    rw [mem_preimage, FG]; exact sub hw

private theorem approximate_cover (ho : IsOpen U) (hx : x ∈ U)
    {R : ℝ} (hR : 0 < R) (hbound : U ⊆ ball x R)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ V f, Cover U x V f ∧ ball 0 s ⊆ V := by
  let S := {d : ℝ | ∃ V f, Cover U x V f ∧ ‖deriv f 0‖ = d}
  have hne : S.Nonempty := by
    obtain ⟨_, _, h⟩ := initial_cover ho hx hR hbound
    exact ⟨_, _, _, h, rfl⟩
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp ho x hx
  have hlr : ∀ d ∈ S, r ≤ d := by
    rintro _ ⟨_, _, h, rfl⟩
    exact h.lower_deriv h.zero hr (by rwa [h.base])
  have hpos : 0 < sInf S := hr.trans_le (le_csInf hne hlr)
  have hbb : BddBelow S := ⟨r, fun {d} => hlr d⟩
  let q := 2 * √s / (1 + √s ^ 2)
  have hs1 : √s < 1 := by simpa using Real.sqrt_lt_sqrt hs.le hs'
  have qp : 0 < q := by unfold q; positivity
  have ql : q < 1 := (div_lt_one (by positivity)).mpr
    (by linarith [sq_pos_of_pos (sub_pos.mpr hs1)])
  obtain ⟨_, ⟨V, F, h, rfl⟩, hsmall⟩ := exists_lt_of_csInf_lt hne
    ((lt_div_iff₀ qp).mpr (mul_lt_of_lt_one_right hpos ql))
  refine ⟨V, F, h, fun w hw => ?_⟩
  by_contra hn
  have hn0 : w ≠ 0 := ne_of_mem_of_not_mem h.zero hn |>.symm
  obtain ⟨b, rfl⟩ : ∃ b : ℂ, b^2 = w :=
    ⟨Complex.exp (Complex.log w / 2),
      by rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hn0]⟩
  rw [mem_ball_zero_iff, norm_pow] at hw
  have hbs : ‖b‖ ≤ √s := Real.le_sqrt_of_sq_le hw.le
  have hb := mem_D.mpr (hbs.trans_lt hs1)
  apply not_lt_of_ge (csInf_le hbb ⟨_, _, ψ_cover h hb hn, rfl⟩)
  rw [deriv_comp _ (h.diffAt (by rw [ψ_zero]; exact h.zero))
    ((ψ_diff hb).differentiableAt (open_D.mem_nhds zero_D)),
    norm_mul, ψ_zero, ψ_deriv hb]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    ((lt_div_iff₀ qp).mp hsmall)
  unfold q
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : ‖b‖ * √s ≤ 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) hs1.le).trans (mem_D.mp hb).le
  linarith [mul_nonneg (sub_nonneg.mpr hbs) (sub_nonneg.mpr this)]

/-! ## Taking limits -/

private structure Approx (U : Set ℂ) (x : ℂ) (p : Ultrafilter ℕ) (W S : ℕ → Set ℂ)
    (F : ℕ → ℂ → ℂ) : Prop where
  cov (n : ℕ) : Cover (W n) x (S n) (F n)
  sub (n : ℕ) : W n ⊆ U
  source {r : ℝ} : r < 1 → ∀ᶠ n in (p : Filter ℕ), ball 0 r ⊆ S n
  target {c : ℂ} {r : ℝ} : ball c r ⊆ U → ∀ᶠ n in (p : Filter ℕ), ball c r ⊆ W n

private theorem exists_approx (ho : IsOpen U) (hx : x ∈ U) :
    ∃ p W S F, Approx U x p W S F := by
  obtain ⟨s, -, hs, ht⟩ := exists_seq_strictMono_tendsto' (by exact one_pos : (0:ℝ) < 1)
  let W (n : ℕ) := U ∩ ball x (n + 1)
  have step (n : ℕ) : ∃ V f, Cover (W n) x V f ∧ ball 0 (s n) ⊆ V :=
    approximate_cover (ho.inter isOpen_ball) ⟨hx, mem_ball_self (by positivity)⟩
      (by positivity) inter_subset_right (hs n).1 (hs n).2
  choose S F h using step
  refine ⟨Ultrafilter.of atTop, W, S, F, ⟨fun n => (h n).1, fun _ => inter_subset_left,
    ?_, ?_⟩⟩
  · intro r hr
    refine Eventually.filter_mono (Ultrafilter.of_le _) ?_
    filter_upwards [ht.eventually (le_mem_nhds hr)] with n hn
    exact (ball_subset_ball hn).trans (h n).2
  · intro c r sub
    refine Eventually.filter_mono (Ultrafilter.of_le _) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (r + dist c x)] with n hn
    exact subset_inter sub (ball_subset_ball' (by linarith))

variable {p : Ultrafilter ℕ} {W S : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ}

private theorem Approx.bounds (h : Approx U x p W S F) (ha : a ∉ U) (hb : b ∉ U)
    (hab : a ≠ b) (hz : z ∈ D) :
    ∃ V ⊆ D, IsOpen V ∧ z ∈ V ∧ ∃ δ > 0, ∃ C : ℝ, ∀ᶠ n in (p : Filter ℕ),
      DifferentiableOn ℂ (F n) V ∧ ∀ y ∈ V, δ ≤ ‖F n y - a‖ ∧ ‖F n y‖ ≤ C := by
  obtain ⟨s, hs, hs'⟩ := exists_between (mem_D.mp hz)
  obtain ⟨r, hsr, hr⟩ := exists_between hs'
  obtain ⟨δ, hδ, C, hc⟩ := schottky_uniform hab ((norm_nonneg _).trans hs.le) hsr 0 x
  refine ⟨ball 0 s, ball_subset_ball hs'.le, isOpen_ball, mem_ball_zero_iff.mpr hs, δ, hδ, C, ?_⟩
  filter_upwards [h.source hr] with n hn
  have fd := (h.cov n).diff.mono hn
  have fm := (h.cov n).maps.mono hn (h.sub n)
  exact ⟨fd.mono (ball_subset_ball hsr.le), fun y hy => hc fd (h.cov n).base
    (fun _ hw => ne_of_mem_of_not_mem (fm hw) ha)
    (fun _ hw => ne_of_mem_of_not_mem (fm hw) hb) y (ball_subset_closedBall hy)⟩

private theorem Approx.limit_branch (h : Approx U x p W S F)
    (lim : ∀ w ∈ D, ∀ a : ℕ → ℂ, Tendsto a p (𝓝 w) →
      Tendsto (fun n => F n (a n)) p (𝓝 (f w)))
    {c : ℂ} {r : ℝ} (sub : ball c r ⊆ U) (hz : z ∈ D) (hy : f z ∈ ball c r) :
    ∃ s : ℂ → ℂ, Branch f D (ball c r) s ∧ s (f z) = z := by
  have lz := lim z hz _ tendsto_const_nhds
  have aux : ∀ᶠ n in (p : Filter ℕ),
      ∃ s, Branch (F n) (S n) (ball c r) s ∧ s (F n z) = z := by
    obtain ⟨_, hz', hr⟩ := exists_between (mem_D.mp hz)
    filter_upwards [h.source hr, h.target sub, lz.eventually (isOpen_ball.mem_nhds hy)]
      with n hs hw hzn
    exact (h.cov n).branch hw (hs (mem_ball_zero_iff.mpr hz')) hzn
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℂ → ℂ, ∀ᶠ n in (p : Filter ℕ),
      Branch (F n) (S n) (ball c r) (t n) ∧ t n (F n z) = z := by
    obtain ⟨v, hv, haux⟩ := eventually_iff_exists_mem.mp aux
    choose! t ht using haux
    exact ⟨t, eventually_of_mem hv ht⟩
  have hbounded : ∀ᶠ n in (p : Filter ℕ),
      DifferentiableOn ℂ (t n) (ball c r) ∧ ∀ w ∈ ball c r, ‖t n w‖ ≤ 1 :=
    ht.mono fun n hn => ⟨hn.1.diff, fun _ hw => (mem_D.mp ((h.cov n).sub (hn.1.maps hw))).le⟩
  obtain ⟨s, sd, sl⟩ := normal_limit p (fun _ hw =>
    ⟨_, subset_rfl, isOpen_ball, hw, _, hbounded⟩)
  have sy : s (f z) = z :=
    tendsto_nhds_unique_of_eventuallyEq (sl _ hy _ lz) tendsto_const_nhds (ht.mono fun _ hn => hn.2)
  have sb (w) (hw : w ∈ ball c r) : ‖s w‖ ≤ 1 :=
    le_of_tendsto (sl w hw _ tendsto_const_nhds).norm
      (hbounded.mono fun _ hn => hn.2 w hw)
  have sm : MapsTo s (ball c r) D := by
    intro w hw
    rw [mem_D]
    by_contra! bad
    have ee : s (f z) = s w := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball c r).isPreconnected isOpen_ball sd hw
      (fun {v} hv => (sb v hv).trans bad) hy
    rw [← ee, sy] at bad
    exact bad.not_gt (mem_D.mp hz)
  refine ⟨s, ⟨sd, sm, fun w hw => ?_⟩, sy⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    (lim _ (sm hw) _ (sl w hw _ tendsto_const_nhds)) tendsto_const_nhds
    (ht.mono fun _ hn => hn.1.rightInv hw)

/-- Disc projection to an open set omitting two values,
with through-points inverse branches on every disc. -/
theorem exists_cover (ho : IsOpen U) (hx : x ∈ U)
    (ha : a ∉ U) (hb : b ∉ U) (hab : a ≠ b) :
    ∃ f : ℂ → ℂ, Cover U x D f := by
  obtain ⟨p, W, S, F, h⟩ := exists_approx ho hx
  obtain ⟨f, fd, lim⟩ := normal_limit (U := D) (F := F) p (by
    intro z hz
    obtain ⟨_, sub, hv, hz', _, -, _, hbd⟩ := h.bounds ha hb hab hz
    exact ⟨_, sub, hv, hz', _, hbd.mono fun _ hn =>
      ⟨hn.1, fun y hy => (hn.2 y hy).2⟩⟩)
  have base := tendsto_nhds_unique_of_eventuallyEq (lim 0 zero_D _ tendsto_const_nhds)
    tendsto_const_nhds (Eventually.of_forall fun n => (h.cov n).base)
  refine ⟨f, ⟨ho, open_D, subset_rfl, zero_D, base, fd, ?_, fun sub _ => h.limit_branch lim sub⟩⟩
  intro z hz
  by_contra bad
  obtain ⟨d, hd, hne⟩ : ∃ d ∉ U, f z ≠ d := by
    by_cases e : f z = a
    · exact ⟨b, hb, e.symm ▸ hab⟩
    · exact ⟨a, ha, e⟩
  obtain ⟨_, -, -, hz', δ, hδ, _, hbd⟩ := h.bounds bad hd hne hz
  have contra : δ ≤ ‖f z - f z‖ :=
    ge_of_tendsto ((lim z hz _ tendsto_const_nhds).sub_const _).norm
      (hbd.mono fun _ hn => (hn.2 z hz').1)
  simpa using hδ.trans_le contra

/-! ## Fibre API and packing estimate -/

variable {c y : ℂ} {r : ℝ} {s t : ℂ → ℂ}

/-- Uniqueness for analytic lifts on discs. -/
theorem Cover.lift_unique (h : Cover U x V f)
    (sd : DifferentiableOn ℂ s (ball c r)) (td : DifferentiableOn ℂ t (ball c r))
    (e : EqOn (f ∘ s) (f ∘ t) (ball c r))
    (hy : y ∈ ball c r) (sy : s y ∈ V) (eq : s y = t y) :
    EqOn s t (ball c r) := by
  refine (sd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (td.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hy ?_
  have li := (h.diff.analyticOnNhd h.open_source _ sy).hasStrictDerivAt.eventually_left_inverse
    (h.deriv_ne_zero sy)
  have nh := isOpen_ball.mem_nhds hy
  have ts : Tendsto t (𝓝 y) (𝓝 (s y)) := eq.symm ▸ td.continuousOn.continuousAt nh
  filter_upwards [nh, (sd.continuousOn.continuousAt nh).eventually li, ts.eventually li]
    with w hw hws hwt
  exact hws.symm.trans ((congrArg _ (e hw)).trans hwt)

private theorem Cover.branch_unique (h : Cover U x V f)
    (hs : Branch f V (ball c r) s) (ht : Branch f V (ball c r) t)
    (hy : y ∈ ball c r) (eq : s y = t y) :
    EqOn s t (ball c r) :=
  h.lift_unique hs.diff ht.diff
    (fun _ hw => (hs.rightInv hw).trans (ht.rightInv hw).symm) hy (hs.maps hy) eq

structure Fiber (f : ℂ → ℂ) (y : ℂ) where
  z : ℂ
  mem : z ∈ D
  aboveEq : f z = y

lemma Fiber.ext {f : ℂ → ℂ} {y : ℂ} {i j : Fiber f y} (e : i.z = j.z) : i = j := by
  cases i
  cases j
  simp_all

theorem Cover.branch_at (h : Cover U x D f)
    (sub : ball c r ⊆ U) (hy : y ∈ ball c r) (i : Fiber f y) :
    ∃ s, Branch f D (ball c r) s ∧ s y = i.z := by
  simpa only [i.aboveEq] using h.branch sub i.mem (by rwa [i.aboveEq])

theorem Cover.branches (h : Cover U x D f)
    (hr : 0 < r) (sub : ball c r ⊆ U) :
    ∃ s : Fiber f c → ℂ → ℂ,
      (∀ i, Branch f D (ball c r) (s i)) ∧ (∀ i, s i c = i.z) ∧
      ∀ y ∈ ball c r, ∃ e : Fiber f c ≃ Fiber f y, ∀ i, (e i).z = s i y := by
  have hc := mem_ball_self (x := c) hr
  choose s hs base using h.branch_at sub hc
  refine ⟨s, hs, base, fun w hw => ?_⟩
  let g (i : Fiber f c) : Fiber f w := ⟨s i w, (hs i).maps hw, (hs i).rightInv hw⟩
  have bij : Function.Bijective g := by
    constructor
    · intro i j eqij
      apply Fiber.ext
      rw [← base, ← base]
      exact h.branch_unique (hs i) (hs j) hw (congrArg Fiber.z eqij) hc
    · intro j
      obtain ⟨t, ht, tj⟩ := h.branch_at sub hw j
      let i : Fiber f c := ⟨t c, ht.maps hc, ht.rightInv hc⟩
      exact ⟨i, Fiber.ext ((h.branch_unique (hs i) ht hc (base i) hw).trans tj)⟩
  exact ⟨.ofBijective g bij, fun _ => rfl⟩

open MeasureTheory

private theorem pack {ι : Type*} (p : ι → ℂ) (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (sub : ∀ i, ball (p i) (ρ i) ⊆ D)
    (disj : ∀ i j, i ≠ j → Disjoint (ball (p i) (ρ i)) (ball (p j) (ρ j)))
    (S : Finset ι) :
    ∑ i ∈ S, ρ i ^ 2 ≤ 1 := by
  have hp : 0 < volume.real D :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  rw [← mul_le_mul_iff_left₀ hp, one_mul, Finset.sum_mul]
  calc
    _ = ∑ i ∈ S, volume.real (ball (p i) (ρ i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [measureReal_def]
        rw [Measure.addHaar_ball _ _ (hρ i), Complex.finrank_real_complex,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
        rfl
    _ = volume.real (⋃ i ∈ S, ball (p i) (ρ i)) :=
        (measureReal_biUnion_finset (fun i _ j _ => disj i j)
          (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_lt_top.ne)).symm
    _ ≤ _ := measureReal_mono (iUnion₂_subset fun i _ => sub i) measure_ball_lt_top.ne

/-- Square sum bound on scaled inverse derivatives at a fibre. -/
theorem Cover.packing (h : Cover U x D f)
    (hr : 0 < r) (sub : ball c r ⊆ U) (S : Finset (Fiber f c)) :
    ∑ i ∈ S, (r / ‖deriv f i.z‖ / 40)^2 ≤ 1 := by
  obtain ⟨g, hg, base, -⟩ := h.branches hr sub
  have hc := mem_ball_self (x := c) hr
  have aux (i : Fiber f c) : ∃ a, ball a (r / ‖deriv f i.z‖ / 40) ⊆ g i '' ball c r := by
    have de := h.deriv_branch isOpen_ball (hg i) hc
    rw [base] at de
    rw [div_eq_inv_mul r, ← norm_inv, inv_eq_of_mul_eq_one_right de]
    exact bloch hr (hg i).diff
  choose p hp using aux
  refine pack p _ (fun i => by positivity)
    (fun i => (hp i).trans (hg i).maps.image_subset) ?_ S
  intro i j hij
  refine disjoint_left.mpr fun w hwi hwj => hij ?_
  obtain ⟨u, hu, rfl⟩ := hp i hwi
  obtain ⟨v, hv, eq⟩ := hp j hwj
  have : v = u := ((hg j).rightInv hv).symm.trans ((congrArg f eq).trans ((hg i).rightInv hu))
  subst v
  apply Fiber.ext
  rw [← base, ← base]
  exact h.branch_unique (hg i) (hg j) hu eq.symm hc

end OAI.NumberTheory.Transcendence.Curves.Kernel.Disc
end
end

section
-- Curves.Localization.Weight
/-!
# Holomorphic weights for localization

* The base is an open Ω in the punctured plane, containing the core
  with a little margin. We also omit two auxiliary points.
* Construct a holomorphic weight on the projecting disc, delta on the
  fibre of x. Key factors are the inverse derivative and the slope
  based at the origin.
* The weight is summable over fibres, even with an exponential cost
  in disc distance. We give estimates showing polynomial growth and
  decay near punctures (assuming enough room in Ω).

This construction is for all three modes (trimmed quantitative
localization, moderate variant, and sheet separation).
-/

open Filter Metric Set
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare

open Disc

variable {A : Finset ℂ} {R : ℝ}

/-! ## Auxiliary punctures -/

/-- Punctures including the two auxiliaries. -/
def holes (A : Finset ℂ) (R : ℝ) : Finset ℂ :=
  insert (-(2 * R : ℂ)) (insert (2 * R : ℂ) A)

lemma holes_left (A : Finset ℂ) (R : ℝ) : -(2 * R : ℂ) ∈ holes A R := by
  simp [holes]

lemma holes_right (A : Finset ℂ) (R : ℝ) : (2 * R : ℂ) ∈ holes A R := by
  simp [holes]

lemma holes_sub (A : Finset ℂ) (R : ℝ) : A ⊆ holes A R := by
  intro a ha; simp [holes, ha]

lemma holes_card (A : Finset ℂ) (R : ℝ) :
    (holes A R).card ≤ A.card + 2 :=
  (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_insert_le ..) _)

private lemma holes_cases (hg : Geometry A R) {a : ℂ} (ha : a ∈ holes A R) :
    (a ∈ A) ∨ (‖a‖ = 2 * R ∧ (a = -(2 * R : ℂ) ∨ a = 2 * R)) := by
  simp only [holes, Finset.mem_insert] at ha
  rcases ha with rfl | rfl | ha
  · simp [abs_of_pos hg.pos]
  · simp [abs_of_pos hg.pos]
  · exact .inl ha

lemma holes_norm (hg : Geometry A R) {a : ℂ} (ha : a ∈ holes A R) :
    ‖a‖ ≤ 2 * R := by
  rcases holes_cases hg ha with ha' | ha'
  · exact (hg.norm_le ha').trans (by linarith [hg.pos])
  · exact ha'.1.le

private lemma holes_gap (hg : Geometry A R) {a b : ℂ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ = 2 * R) :
    4 / R ≤ dist a b := by
  calc
    _ ≤ 1 := (div_le_one hg.pos).mpr (by linarith [hg.large])
    _ ≤ dist a b := by
      linarith [dist_triangle 0 a b, dist_zero_left a, dist_zero_left b, hg.large]

lemma holes_sep (hg : Geometry A R) {a b : ℂ}
    (ha : a ∈ holes A R) (hb : b ∈ holes A R) (hne : a ≠ b) :
    4 / R ≤ dist a b := by
  rcases holes_cases hg ha with ha' | ha' <;> rcases holes_cases hg hb with hb' | hb'
  · exact hg.sep ha' hb' hne
  · exact holes_gap hg (by linarith [hg.norm_le ha', hg.pos]) hb'.1
  · rw [dist_comm]; exact holes_gap hg (by linarith [hg.norm_le hb', hg.pos]) ha'.1
  · have he : b = -a := by
      rcases ha'.2 with rfl | rfl <;> rcases hb'.2 with rfl | rfl <;> first | contradiction | simp
    rw [he, dist_eq_norm, sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_ofNat, ha'.1]
    exact (div_le_one hg.pos |>.mpr (by linarith [hg.large])).trans (by linarith [hg.large])

lemma core_sep (hg : Geometry A R) {x : U A} (hx : InCore R x)
    {a : ℂ} (ha : a ∈ holes A R) :
    1 / R ≤ dist (x : ℂ) a := by
  rcases holes_cases hg ha with ha' | ha'
  · exact hx.le_dist ha'
  · exact (div_le_div_of_nonneg_right (by norm_num) hg.pos.le).trans
      (holes_gap hg hx.norm_le ha'.1)

/-! ## Setup -/

/-- Region suitable for the weights. -/
structure Region (A : Finset ℂ) (R : ℝ) (Ω : Set ℂ) : Prop where
  geo : Geometry A R
  open_target : IsOpen Ω
  sub : Ω ⊆ U (holes A R)
  margin {y : U A} : InCore R y → ball (y : ℂ) (1 / R^2) ⊆ Ω

variable {Ω : Set ℂ}

lemma full_region (hg : Geometry A R) : Region A R (U (holes A R)) where
  geo := hg
  open_target := isOpen_U _
  sub := subset_rfl
  margin hy a ha ha' := by
    rw [mem_ball, dist_comm] at ha
    exact ha.not_ge ((one_div_le_one_div_of_le hg.pos (le_self_pow₀ hg.one_le (by decide))).trans
      (core_sep hg hy ha'))

lemma Region.core_mem (h : Region A R Ω) {y : U A} (hy : InCore R y) :
    (y : ℂ) ∈ Ω :=
  h.margin hy (mem_ball_self (one_div_pos.mpr (pow_pos h.geo.pos _)))

lemma Region.subU (h : Region A R Ω) : Ω ⊆ U A :=
  fun _ hz ha => h.sub hz (holes_sub _ _ ha)

/-- A choice of projecting disc. -/
structure Model (Ω : Set ℂ) (R : ℝ) (h : ℕ) (x : U A) where
  region : Region A R Ω
  four : 4 ≤ h
  core_x : InCore R x
  f : ℂ → ℂ
  cov : Cover Ω x D f

variable {x : U A} {h : ℕ}

lemma exists_model (hregion : Region A R Ω) (hh : 4 ≤ h) (hx : InCore R x) :
    Nonempty (Model Ω R h x) := by
  have hne : -(2 * R : ℂ) ≠ 2 * R := by
    exact_mod_cast show -(2 * R) ≠ 2 * R by linarith [hregion.geo.pos]
  obtain ⟨f, hf⟩ := exists_cover hregion.open_target (hregion.core_mem hx)
    (fun ha => hregion.sub ha (holes_left _ _)) (fun hb => hregion.sub hb (holes_right _ _)) hne
  exact ⟨⟨hregion, hh, hx, f, hf⟩⟩

/-! ## Scale factors -/

/-- Disc depth (comparable to hyperbolic distance from zero). -/
def depth (z : ℂ) : ℝ := -Real.log (1 - ‖z‖)

lemma exp_depth {z : ℂ} (hz : z ∈ D) :
    Real.exp (-depth z) = 1 - ‖z‖ := by
  rw [depth, neg_neg, Real.exp_log (sub_pos.mpr (mem_D.mp hz))]

lemma depth_nonneg {z : ℂ} (hz : z ∈ D) : 0 ≤ depth z :=
  neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr (mem_D.mp hz).le)
    (sub_le_self _ (norm_nonneg _)))

@[simp] lemma depth_zero : depth 0 = 0 := by simp [depth]

/-- Ratio for puncture factors. -/
def ratio (A : Finset ℂ) (R : ℝ) (x y : ℂ) : ℂ :=
  ∏ a ∈ holes A R, ((y - a) / (x - a))

private lemma ratio_self {u : ℂ} (hu : u ∈ U (holes A R)) :
    ratio A R u u = 1 :=
  Finset.prod_eq_one fun _ ha =>
    div_self (sub_ne_zero.mpr (fun e => hu (e.symm ▸ ha)))

private lemma ratio_mul {u v : ℂ} (hu : u ∈ U (holes A R)) (hv : v ∈ U (holes A R)) :
    ratio A R u v * ratio A R v u = 1 := by
  rw [ratio, ratio, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun a ha => ?_
  exact div_mul_div_cancel₀ (sub_ne_zero.mpr (fun e : u = a => hu (e.symm ▸ ha))) |>.trans
    (div_self (sub_ne_zero.mpr (fun e => hv (e.symm ▸ ha))))

/-- Allowed decay factor at y. -/
def Decay (A : Finset ℂ) (R : ℝ) (y : ℂ) (δ : ℝ) : Prop :=
  δ = 1 ∨ ∃ a ∈ holes A R, δ = dist y a

lemma Decay.nonneg {y : ℂ} {δ : ℝ} (hd : Decay A R y δ) : 0 ≤ δ := by
  rcases hd with rfl | ⟨_, -, rfl⟩
  · exact zero_le_one
  · exact dist_nonneg

variable {y : ℂ} {Z δ : ℝ}

private lemma ratio_bound (hg : Geometry A R) (hx : InCore R x)
    (hZ : R ≤ Z) (hy : ‖y‖ ≤ Z) (hd : Decay A R y δ) :
    ‖ratio A R x y‖ ≤ Z ^ (3 * (A.card + 2)) * δ := by
  have Z1 := hg.one_le.trans hZ
  have Zp := one_pos.trans_le Z1
  have fac (a : ℂ) (ha : a ∈ holes A R) :
      ‖(y - a) / ((x : ℂ) - a)‖ ≤ Z * dist y a := by
    rw [norm_div, ← dist_eq_norm, ← dist_eq_norm]
    calc
      _ ≤ dist y a / (1/R) :=
        div_le_div_of_nonneg_left dist_nonneg (one_div_pos.mpr hg.pos) (core_sep hg hx ha)
      _ ≤ _ := by rw [one_div, div_inv_eq_mul, mul_comm]; gcongr
  have fac' (a : ℂ) (ha : a ∈ holes A R) :
      ‖(y - a) / ((x : ℂ) - a)‖ ≤ Z^3 := by
    rw [show Z ^ 3 = Z * Z ^ 2 by ring]
    refine (fac a ha).trans (mul_le_mul_of_nonneg_left ?_ Zp.le)
    calc
      dist y a ≤ 3 * Z := by linarith [dist_le_norm_add_norm y a, holes_norm hg ha]
      _ ≤ Z^2 := by rw [sq]; gcongr; linarith [hg.large]
  obtain ⟨a, ha, he⟩ : ∃ a ∈ holes A R, ‖(y - a) / ((x : ℂ) - a)‖ ≤ Z^3 * δ := by
    rcases hd with rfl | ⟨a, ha, rfl⟩
    · exact ⟨_, holes_left A R, by rw [mul_one]; exact fac' _ (holes_left ..)⟩
    · exact ⟨a, ha, (fac a ha).trans
        (mul_le_mul_of_nonneg_right (le_self_pow₀ Z1 (by decide)) dist_nonneg)⟩
  rw [ratio, norm_prod, ← Finset.prod_erase_mul _ _ ha]
  calc
    _ ≤ (∏ _b ∈ (holes A R).erase a, Z^3) * (Z^3 * δ) := by
      exact mul_le_mul (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun _ hb => fac' _ (Finset.mem_of_mem_erase hb))) he (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, Finset.prod_erase_mul _ (fun _ => Z^3) ha, Finset.prod_const, ← pow_mul]
      have := hd.nonneg
      gcongr; exact holes_card ..

lemma ratio_lower (hg : Geometry A R) (hx : InCore R x)
    {w : U A} (hw : InCore R w) :
    1 ≤ ‖ratio A R x w‖ * R ^ (3 * (A.card + 2)) := by
  have hu := (full_region hg).core_mem hx
  have hv := (full_region hg).core_mem hw
  calc
    _ = ‖ratio A R x w‖ * ‖ratio A R w x‖ := by rw [← norm_mul, ratio_mul hu hv, norm_one]
    _ ≤ _ := by
      gcongr
      simpa using ratio_bound hg hw le_rfl hx.norm_le (.inl rfl)

/-! ## Weights -/

namespace Model

variable (m : Model Ω R h x)

/-- Holomorphic weight on the disc. -/
def weight (z : ℂ) : ℂ :=
  (ratio A R x (m.f z) ^ 20 * dslope m.f 0 z / deriv m.f z) ^ h

lemma weight_zero : m.weight 0 = 1 := by
  rw [weight, m.cov.base, ratio_self (m.region.sub (m.region.core_mem m.core_x)), one_pow,
    dslope_same, one_mul, div_self (m.cov.deriv_ne_zero zero_D), one_pow]

lemma weight_diag {z : ℂ} (hz : z ≠ 0) (he : m.f z = x) : m.weight z = 0 := by
  rw [weight, dslope_of_ne _ hz, slope_def_field, he, m.cov.base, sub_self, zero_div,
    mul_zero, zero_div, zero_pow (by have := m.four; omega)]

lemma weight_diff : DifferentiableOn ℂ m.weight D := by
  have ratio_d : DifferentiableOn ℂ (fun z => ratio A R x (m.f z)) D := by
    unfold ratio
    exact DifferentiableOn.fun_finsetProd (fun a _ => (m.cov.diff.sub_const _).div_const _)
  exact (((ratio_d.pow _).mul
    ((Complex.differentiableOn_dslope (open_D.mem_nhds zero_D)).mpr m.cov.diff)).div
    (m.cov.diff.deriv open_D) (fun _ => m.cov.deriv_ne_zero)).pow _

variable {z : ℂ}

lemma local_dslope {w : ℂ} (hw : ‖w‖ ≤ 1/2000) (hz : z ∈ ball w (1/2000)) :
    ‖dslope m.f w z‖ ≤ R^22 := by
  have hg := m.region.geo
  have sub : ball w (1/2000) ⊆ ball 0 (1/1000) :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have bound (v : ℂ) (hv : v ∈ ball w (1/2000)) : ‖m.f v‖ ≤ R^20 := by
    refine schottky_small hg.large m.cov.diff (by rw [m.cov.base]; exact m.core_x.norm_le)
      (fun _ ht e => m.region.sub (m.cov.maps ht) (e.symm ▸ holes_left A R))
      (fun _ ht e => m.region.sub (m.cov.maps ht) (e.symm ▸ holes_right A R))
      (mem_ball_zero_iff.mp (sub hv)).le
  have map : MapsTo m.f (ball w (1/2000)) (closedBall (m.f w) (2 * R^20)) :=
    fun v hv => (dist_le_norm_add_norm _ _).trans
      (by linarith [bound v hv, bound w (mem_ball_self (by norm_num))])
  refine (Complex.norm_dslope_le_div_of_mapsTo_ball
    (m.cov.diff.mono (sub.trans (ball_subset_ball (by norm_num)))) map hz).trans ?_
  have hs : (4000 : ℝ) ≤ R^2 := (show (4000:ℝ) ≤ 100^2 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) hg.large _)
  linarith [mul_le_mul_of_nonneg_right hs (pow_nonneg hg.pos.le 20)]

lemma dslope_bound (hZ : R ≤ Z) (hz : ‖m.f z‖ ≤ Z) :
    ‖dslope m.f 0 z‖ ≤ Z ^ 22 := by
  have g := m.region.geo
  rcases lt_or_ge ‖z‖ (1/2000) with h | h
  · exact (m.local_dslope (by norm_num) (mem_ball_zero_iff.mpr h)).trans
      (pow_le_pow_left₀ g.pos.le hZ _)
  · rw [dslope_of_ne _ (norm_pos_iff.mp (by linarith)), slope_def_field, norm_div, sub_zero,
      m.cov.base]
    have Zl := g.large.trans hZ
    calc
      _ ≤ (Z + Z) / (1/2000) := by
          gcongr
          exact (norm_sub_le ..).trans (add_le_add hz (m.core_x.norm_le.trans hZ))
      _ = Z * 4000 := by ring
      _ ≤ Z * Z^21 := mul_le_mul_of_nonneg_left (calc
          (4000:ℝ) ≤ 100^2 := by norm_num
          _ ≤ Z^2 := by gcongr
          _ ≤ Z^21 := by gcongr <;> linarith) (by linarith)
      _ = _ := by ring

/-! ## Mass estimates -/

/-- Absolute weight with room to charge a growth factor. -/
def mass (z : ℂ) : ℝ :=
  ‖m.weight z‖ * Real.exp (depth z * h / 2)

lemma mass_nonneg (z : ℂ) : 0 ≤ m.mass z := by
  unfold mass; positivity

lemma norm_weight_le (hz : z ∈ D) : ‖m.weight z‖ ≤ m.mass z :=
  le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_exp (by have := depth_nonneg hz; positivity))

variable {ρ : ℝ}

private lemma decay_factor (hp : 0 < ρ) (sub : ball y ρ ⊆ Ω) (i : Fiber m.f y) :
    (ρ / ‖deriv m.f i.z‖ / 40 * Real.exp (depth i.z / 2)) ^ h ≤
      (ρ / ‖deriv m.f i.z‖ / 40) ^ 2 := by
  set b := ρ / ‖deriv m.f i.z‖ / 40
  have bp : 0 ≤ b := by unfold b; positivity
  have bd : b ≤ Real.exp (-depth i.z) := by
    have hy := m.cov.lower_deriv_gap i.mem hp (by rwa [i.aboveEq])
    have dd := (div_le_iff₀' (norm_pos_iff.mpr (m.cov.deriv_ne_zero i.mem))).mpr hy
    rw [exp_depth i.mem]
    unfold b
    linarith [sq_nonneg (1 - ‖i.z‖), mem_D.mp i.mem]
  have ble (u : ℝ) (hu : u ≤ depth i.z) : b * Real.exp u ≤ 1 := by
    calc
      _ ≤ Real.exp (-depth i.z) * Real.exp (depth i.z) := by gcongr
      _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    _ ≤ (b * Real.exp (depth i.z / 2)) ^ 4 :=
      pow_le_pow_of_le_one (by positivity) (ble _ (by linarith [depth_nonneg i.mem])) m.four
    _ = (b * (b * Real.exp (depth i.z))) ^ 2 := by
      have eq : Real.exp (depth i.z / 2) ^ 2 = Real.exp (depth i.z) := by
        rw [sq, ← Real.exp_add, add_halves]
      rw [← eq]; ring
    _ ≤ _ := by
      gcongr
      exact mul_le_of_le_one_right bp (ble _ le_rfl)

lemma sum_mass_of_dslope (hp : 0 < ρ) (sub : ball y ρ ⊆ Ω)
    {M : ℝ} (hM : 0 ≤ M)
    {S : Finset (Fiber m.f y)} (hs : ∀ i ∈ S, ‖dslope m.f 0 i.z‖ ≤ M) :
    ∑ i ∈ S, m.mass i.z ≤ (‖ratio A R x y‖ ^ 20 * (M * 40 / ρ)) ^ h := by
  let C := ‖ratio A R x y‖ ^ 20 * (M * 40 / ρ)
  have Cp : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ i ∈ S, C ^ h * (ρ / ‖deriv m.f i.z‖ / 40) ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (m.decay_factor hp sub i) (pow_nonneg Cp h))
      rw [mass, weight, norm_pow, norm_div, norm_mul, norm_pow, i.aboveEq,
        show depth i.z * h / 2 = h * (depth i.z / 2) by ring, Real.exp_nat_mul,
        ← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      calc
        _ ≤ ‖ratio A R x y‖ ^ 20 * M / ‖deriv m.f i.z‖ * Real.exp (depth i.z / 2) := by
          gcongr; exact hs i hi
        _ = _ := by unfold C; field_simp
    _ ≤ C ^ h := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (pow_nonneg Cp h) (m.cov.packing hp sub S)

private lemma sum_mass (hp : 0 < ρ) (sub : ball y ρ ⊆ Ω)
    (hZ : R ≤ Z) (hy : ‖y‖ ≤ Z) (hd : Decay A R y δ)
    (S : Finset (Fiber m.f y)) :
    ∑ i ∈ S, m.mass i.z ≤
      (Z ^ (100 * (A.card + 2)) * δ ^ 20 / ρ) ^ h := by
  have g := m.region.geo
  have Z1 := g.one_le.trans hZ
  have Zp := one_pos.trans_le Z1
  refine le_trans (m.sum_mass_of_dslope hp sub (by positivity)
    (fun i _ => m.dslope_bound hZ (by rwa [i.aboveEq]))) ?_
  have dp := hd.nonneg
  gcongr
  calc
    _ ≤ (Z ^ (3 * (A.card + 2)) * δ) ^ 20 * (Z ^ 22 * Z / ρ) := by
      gcongr
      · exact ratio_bound g m.core_x hZ hy hd
      · linarith [g.large]
    _ = Z ^ (3 * (A.card + 2) * 20 + 23) * δ ^ 20 / ρ := by
      rw [mul_pow, pow_add, pow_mul]
      ring
    _ ≤ _ := by gcongr; omega

def total (y : ℂ) : ℝ :=
  ∑' i : Fiber m.f y, m.mass i.z

lemma total_nonneg (y : ℂ) : 0 ≤ m.total y :=
  tsum_nonneg (fun _ => m.mass_nonneg _)

lemma fiber_empty (hy : y ∉ Ω) : IsEmpty (Fiber m.f y) :=
  ⟨fun i => hy (i.aboveEq ▸ m.cov.maps i.mem)⟩

lemma total_out (hy : y ∉ Ω) : m.total y = 0 := by
  have := m.fiber_empty hy
  simp [total]

lemma summable_mass (y : ℂ) : Summable (fun i : Fiber m.f y => m.mass i.z) := by
  by_cases hy : y ∈ Ω
  · obtain ⟨_, hp, sub⟩ := Metric.isOpen_iff.mp m.region.open_target y hy
    exact summable_of_sum_le (fun _ => m.mass_nonneg _)
      (m.sum_mass hp sub (le_max_left ..) (le_max_right ..) (.inl rfl))
  · have := m.fiber_empty hy
    let : Fintype (Fiber m.f y) := Fintype.ofIsEmpty
    exact (hasSum_fintype _).summable

lemma sum_mass_le_total (S : Finset (Fiber m.f y)) :
    ∑ i ∈ S, m.mass i.z ≤ m.total y :=
  (m.summable_mass y).sum_le_tsum _ (fun _ _ => m.mass_nonneg _)

lemma total_bound (hp : 0 < ρ) (sub : ball y ρ ⊆ Ω)
    (hZ : R ≤ Z) (hy : ‖y‖ ≤ Z) (hd : Decay A R y δ) :
    m.total y ≤ (Z ^ (100 * (A.card + 2)) * δ ^ 20 / ρ) ^ h :=
  (m.summable_mass y).tsum_le_of_sum_le (m.sum_mass hp sub hZ hy hd)

lemma locally_bounded_total (hy : y ∈ Ω) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 y, m.total w ≤ C := by
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp m.region.open_target y hy
  let Z := max R (‖y‖ + r)
  refine ⟨(Z ^ (100 * (A.card + 2)) * 1 ^ 20 / (r/2)) ^ h, ?_⟩
  filter_upwards [ball_mem_nhds y (half_pos hr)] with w hw
  rw [mem_ball] at hw
  exact m.total_bound (half_pos hr) ((ball_subset_ball' (by linarith)).trans sub)
    (le_max_left ..)
    (le_trans (by rw [dist_eq_norm] at hw; linarith [norm_le_norm_sub_add w y]) (le_max_right ..))
    (.inl rfl)

lemma total_core {w : U A} (hw : InCore R w) :
    m.total w ≤ (R ^ (110 * (A.card + 2))) ^ h := by
  have R1 := m.region.geo.one_le
  have Rp := one_pos.trans_le R1
  refine (m.total_bound (by positivity) (m.region.margin hw) le_rfl hw.norm_le (.inl rfl)).trans ?_
  rw [one_pow, mul_one, one_div, div_inv_eq_mul, ← pow_add]
  gcongr; omega

lemma total_full (full : U (holes A R) ⊆ Ω)
    (hZ : R ≤ Z) (hy : ‖y‖ ≤ Z) (hd : Decay A R y δ) :
    m.total y ≤ Z ^ (100 * (A.card + 2) * h) * δ ^ 2 := by
  have Zp := m.region.geo.pos.trans_le hZ
  by_cases hy' : y ∈ Ω
  case neg => rw [m.total_out hy']; positivity
  obtain ⟨a, ha, hmin⟩ := (holes A R).exists_min_image (dist y) ⟨_, holes_left A R⟩
  let d := min 1 (dist y a)
  have dp : 0 < d := lt_min one_pos (dist_pos.mpr (fun he => m.region.sub hy' (he.symm ▸ ha)))
  have d1 : d ≤ 1 := min_le_left ..
  have sd (b) (hb : b ∈ holes A R) : d ≤ dist y b :=
    (min_le_right ..).trans (hmin b hb)
  have sub : ball y d ⊆ Ω := by
    intro z hz
    rw [mem_ball, dist_comm] at hz
    exact full (fun he => hz.not_ge (sd z he))
  have ddec : Decay A R y d := by
    rcases min_choice 1 (dist y a) with e | e
    · exact .inl e
    · exact .inr ⟨a, ha, e⟩
  have dd : d ≤ δ := by
    rcases hd with rfl | ⟨_, hb, rfl⟩
    · exact d1
    · exact sd _ hb
  refine (m.total_bound dp sub hZ hy ddec).trans ?_
  rw [mul_div_assoc, show d^20 / d = d^19 by field_simp, mul_pow, ← pow_mul, ← pow_mul]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one dp.le d1 (show 2 ≤ 19 * h by have := m.four; omega)).trans
      (pow_le_pow_left₀ dp.le dd _)) (by positivity)

/-! ## Near-diagonal dominance -/

private lemma dist_dslope (z : ℂ) :
    dist (m.f z) x = ‖z‖ * ‖dslope m.f 0 z‖ := by
  rw [dist_eq_norm, ← m.cov.base, ← sub_smul_dslope, norm_smul, sub_zero]

private lemma small_two (g : Geometry A R) : 1 / R^2 < 1/2000 :=
  one_div_lt_one_div_of_lt (by norm_num)
    (lt_of_lt_of_le (show (2000:ℝ) < 100^2 by norm_num)
      (pow_le_pow_left₀ (by norm_num) g.large _))

variable {s : ℂ → ℂ}

private lemma small_branch (hs : Branch m.f D (ball (x : ℂ) (1 / R^2)) s)
    (sx : s x = 0) (hz : ‖z‖ < 1 / R^24) :
    s (m.f z) = z := by
  have g := m.region.geo
  have Rp := g.pos
  have lt : 1 / R^24 < 1/2000 :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ g.one_le (by decide))) (small_two g)
  have sub : ball 0 (1 / R^24) ⊆ D := ball_subset_ball (by linarith)
  have map : MapsTo m.f (ball 0 (1 / R^24)) (ball (x : ℂ) (1 / R^2)) := by
    intro w hw
    rw [mem_ball, m.dist_dslope]
    have le := m.local_dslope (by norm_num : ‖(0 : ℂ)‖ ≤ _) (ball_subset_ball lt.le hw)
    calc
      _ ≤ ‖w‖ * R^22 := by gcongr
      _ < 1 / R^24 * R^22 := by gcongr; exact mem_ball_zero_iff.mp hw
      _ = _ := by field_simp
  exact (m.cov.lift_unique differentiableOn_id (hs.diff.comp (m.cov.diff.mono sub) map)
    (fun _ hw => (hs.rightInv (map hw)).symm) (mem_ball_self (by positivity)) zero_D
    (by rw [Function.comp_apply, m.cov.base, sx]; rfl) (mem_ball_zero_iff.mpr hz)).symm

private lemma off_dslope (hs : Branch m.f D (ball (x : ℂ) (1 / R^2)) s)
    (sx : s x = 0) (hy : dist y x ≤ 1 / overhead R)
    (i : Fiber m.f y) (hne : i.z ≠ s y) :
    ‖dslope m.f 0 i.z‖ ≤ 1 / R^176 := by
  have lo : 1 / R^24 ≤ ‖i.z‖ := by
    by_contra! bad
    exact hne ((m.small_branch hs sx bad).symm.trans (congrArg _ i.aboveEq))
  have Rp := m.region.geo.pos
  rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 1 / R^24)]
  calc
    _ ≤ ‖i.z‖ * ‖dslope m.f 0 i.z‖ := by gcongr
    _ ≤ 1 / overhead R := by rw [← m.dist_dslope, i.aboveEq]; exact hy
    _ = _ := by rw [one_div_mul_one_div, ← pow_add]; rfl

private lemma direct_lower (hs : Branch m.f D (ball (x : ℂ) (1 / R^2)) s)
    (sx : s x = 0) (hy : dist y x ≤ 1 / overhead R) (hy' : y ∈ ball (x : ℂ) (1 / R^2)) :
    depth (s y) ≤ 1 ∧
      (‖ratio A R x y‖ ^ 20 / R^24) ^ h ≤ ‖m.weight (s y)‖ := by
  have g := m.region.geo
  have Rp := g.pos
  have d := Complex.dist_le_div_mul_dist_of_mapsTo_ball hs.diff
    (R₂ := 1) (by rw [sx]; exact hs.maps.mono_right ball_subset_closedBall) hy'
  rw [sx, dist_zero_right, one_div_one_div] at d
  have ly : ‖s y‖ ≤ 1/2000 := by
    refine d.trans (le_trans ?_ (small_two g).le)
    calc
      _ ≤ R^2 * (1 / overhead R) := by gcongr
      _ ≤ R^2 * (1 / R^4) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ g.one_le (by decide))) (by positivity)
      _ = _ := by field_simp
  constructor
  · rw [← neg_le_neg_iff, ← Real.exp_le_exp, exp_depth (hs.maps hy'), Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num) |>.mpr (Real.add_one_le_exp 1)).trans
      (by linarith)
  have hi : ‖deriv m.f (s y)‖ ≤ R^22 := by
    rw [← dslope_same]
    exact m.local_dslope ly (mem_ball_self (by norm_num))
  have lo : 1 / R^2 ≤ ‖dslope m.f 0 (s y)‖ := by
    by_cases e : s y = 0
    · rw [e, dslope_same]
      exact m.cov.lower_deriv zero_D (by positivity)
        (by rw [m.cov.base]; exact m.region.margin m.core_x)
    rw [div_le_iff₀' (by positivity)]
    have ds := m.dist_dslope (s y)
    rw [hs.rightInv hy'] at ds
    rw [ds] at d
    exact le_of_mul_le_mul_left (by linarith) (norm_pos_iff.mpr e)
  rw [weight, norm_pow, norm_div, norm_mul, norm_pow, hs.rightInv hy']
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have dp := norm_pos_iff.mpr (m.cov.deriv_ne_zero (hs.maps hy'))
  calc
    _ = ‖ratio A R x y‖ ^ 20 * (1 / R^2) / R^22 := by field_simp
    _ ≤ _ := by gcongr

/-- Near x, the inverse branch through 0 dominates exponentially
over the rest of the fibre. -/
theorem dominant {w : U A} (hw : InCore R w) (hy : dist x w ≤ 1 / overhead R) :
    (w : ℂ) ∈ ball (x : ℂ) (1 / R^2) ∧
    ∃ (s : ℂ → ℂ) (i : Fiber m.f w),
      Branch m.f D (ball (x : ℂ) (1 / R^2)) s ∧ s x = 0 ∧ s w = i.z ∧ depth i.z ≤ 1 ∧
      1 ≤ ‖m.weight i.z‖ * (R ^ (110 * (A.card + 2))) ^ h ∧
      ∀ S : Finset (Fiber m.f w), i ∉ S →
        ∑ j ∈ S, ‖m.weight j.z‖ ≤ (1/10 : ℝ) ^ h * ‖m.weight i.z‖ := by
  have g := m.region.geo
  have Rp := g.pos
  rw [dist_comm] at hy
  have hy' : (w : ℂ) ∈ ball (x : ℂ) (1 / R^2) :=
    hy.trans_lt (one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_right₀ (by linarith [g.large]) (by decide)))
  obtain ⟨s, hs, sx⟩ := m.cov.branch_at (m.region.margin m.core_x)
    (mem_ball_self (by positivity)) ⟨0, zero_D, m.cov.base⟩
  let i : Fiber m.f w := ⟨s w, hs.maps hy', hs.rightInv hy'⟩
  obtain ⟨l, lo⟩ := m.direct_lower hs sx hy hy'
  refine ⟨hy', s, i, hs, sx, rfl, l, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right lo (by positivity))
    rw [← mul_pow]
    apply one_le_pow₀
    calc
      1 ≤ (‖ratio A R x w‖ * R ^ (3 * (A.card + 2))) ^ 20 :=
        one_le_pow₀ (ratio_lower g m.core_x hw)
      _ = ‖ratio A R x w‖ ^ 20 / R^24 * R ^ (24 + 3 * (A.card + 2) * 20) := by
        rw [mul_pow, pow_add, pow_mul R (3 * (A.card + 2)), ← mul_assoc,
          div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g.one_le (by omega)) (by positivity)
  · intro S hS
    have ds (j) (hj : j ∈ S) := m.off_dslope hs sx hy j
      (fun e => hS ((Fiber.ext e : j = i) ▸ hj))
    refine le_trans (Finset.sum_le_sum fun j _ => m.norm_weight_le j.mem) ?_
    refine (m.sum_mass_of_dslope (by positivity) (m.region.margin hw) (by positivity) ds).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by positivity))
    rw [← mul_pow, mul_comm (1 / 10 : ℝ), div_eq_mul_one_div (‖ratio A R x w‖ ^ 20),
      mul_assoc]
    refine pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
    field_simp
    exact le_trans (by norm_num : (40:ℝ)*10 ≤ 100^2)
      ((pow_le_pow_left₀ (by norm_num) g.large _).trans (pow_le_pow_right₀ g.one_le (by decide)))

/-! ## Finite cutoff -/

private lemma finite_cut (y : ℂ) (T : ℝ) :
    {i : Fiber m.f y | depth i.z ≤ T}.Finite := by
  by_cases hy : y ∈ Ω
  case neg =>
    have := m.fiber_empty hy
    exact toFinite _
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp m.region.open_target y hy
  have sub' : closedBall 0 (1 - Real.exp (-T)) ⊆ D :=
    closedBall_subset_ball (by linarith [Real.exp_pos (-T)])
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    ((m.cov.diff.deriv open_D).continuousOn.mono sub')
  have summ := summable_of_sum_le (fun i => by positivity) (m.cov.packing hr sub)
  have ev : ∀ᶠ i : Fiber m.f y in cofinite, ¬ depth i.z ≤ T := by
    filter_upwards [summ.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (by positivity : 0 < (r / max 1 C / 40)^2))]
      with i hi he
    have b := hC i.z (mem_closedBall_zero_iff.mpr (by
      linarith [exp_depth i.mem, Real.exp_le_exp.mpr (neg_le_neg he)]))
    have := norm_pos_iff.mpr (m.cov.deriv_ne_zero i.mem)
    apply not_le_of_gt hi
    gcongr
    exact b.trans (le_max_right ..)
  exact (mem_cofinite.mp ev).subset fun _ he hn => hn he

def cut (y : ℂ) (T : ℝ) : Finset (Fiber m.f y) :=
  (m.finite_cut y T).toFinset

lemma mem_cut {T : ℝ} {i : Fiber m.f y} :
    i ∈ m.cut y T ↔ depth i.z ≤ T := by simp [cut]

end Model

end OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare
end
end

section
-- Curves.Localization.Poly
/-!
# Vector polynomials and extension costs

We use an unbundled degree condition `Poly` on vector-valued functions
so that API does not depend on bases or the choice of a coefficient array.
This is equivalent to ordinary polynomiality of the coordinates
in any basis. Here we give conversions, operations, and links to analysis.
Also some lemmas about `Extends`, including a coarse norm comparison.
-/

noncomputable section

open Set

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

variable {M N T ι : Type*} {n m : ℕ}

namespace Poly

section

variable [AddCommGroup M] [Module ℂ M] {P Q : ℂ → M}
variable [AddCommGroup N] [Module ℂ N]
variable [AddCommGroup T] [Module ℂ T]

lemma congr (hP : Poly n P) (h : ∀ z, P z = Q z) : Poly n Q :=
  funext h ▸ hP

lemma zero : Poly n (fun _ => (0 : M)) :=
  ⟨fun _ => 0, by simp⟩

lemma add (hP : Poly n P) (hQ : Poly n Q) :
    Poly n (fun z => P z + Q z) := by
  obtain ⟨f, hf⟩ := hP
  obtain ⟨g, hg⟩ := hQ
  exact ⟨fun i => f i + g i, by simp_rw [hf, hg, smul_add, Finset.sum_add_distrib]; simp⟩

lemma map (hP : Poly n P) (f : M →ₗ[ℂ] N) :
    Poly n (fun z => f (P z)) := by
  obtain ⟨g, hg⟩ := hP
  exact ⟨fun i => f (g i), by simp [hg]⟩

lemma neg (hP : Poly n P) : Poly n (fun z => -P z) :=
  hP.map (-LinearMap.id)

lemma sub (hP : Poly n P) (hQ : Poly n Q) :
    Poly n (fun z => P z - Q z) := by
  simpa only [sub_eq_add_neg] using hP.add hQ.neg

lemma const_smul (a : ℂ) (hP : Poly n P) : Poly n (fun z => a • P z) :=
  hP.map (a • LinearMap.id)

lemma smul_const {p : ℂ → ℂ} (hp : Poly n p) (x : M) :
    Poly n (fun z => p z • x) :=
  hp.map (LinearMap.id.smulRight x)

lemma sum (s : Finset ι) {P : ι → ℂ → M}
    (h : ∀ i ∈ s, Poly n (P i)) : Poly n (fun z => ∑ i ∈ s, P i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (n := n) (M := M))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self ..)) (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

lemma monomial {i : ℕ} (hi : i ≤ n) (x : M) :
    Poly n (fun z => z ^ i • x) :=
  ⟨fun j => if j = i then x else 0, by simp [smul_ite, hi]⟩

lemma const (x : M) : Poly n (fun _ => x) := by
  simpa using monomial (Nat.zero_le n) x

lemma zero_iff (P : ℂ → M) : Poly 0 P ↔ ∃ x, P = fun _ => x := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f 0, funext (by simpa using hf)⟩
  · rintro ⟨x, rfl⟩; exact const x

lemma pow_id (n : ℕ) : Poly n (fun z => z ^ n) := by
  simpa using monomial (le_refl n) (1 : ℂ)

protected lemma id : Poly 1 (fun z => z) := by simpa using pow_id 1

lemma mono (hP : Poly n P) (hn : n ≤ m) : Poly m P := by
  obtain ⟨f, hf⟩ := hP
  exact (sum _ (fun i hi =>
    monomial ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hn) (f i))).congr
    (fun z => (hf z).symm)

lemma bilinear {Q : ℂ → N} (hP : Poly n P) (hQ : Poly m Q)
    (b : M →ₗ[ℂ] N →ₗ[ℂ] T) :
    Poly (n + m) (fun z => b (P z) (Q z)) := by
  obtain ⟨f, hf⟩ := hP
  obtain ⟨g, hg⟩ := hQ
  simp only [hf, hg, map_sum, LinearMap.sum_apply]
  refine sum _ fun j hj => sum _ fun i hi => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi hj
  exact (monomial (Nat.add_le_add hi hj) (b (f i) (g j))).congr (by
    intro z; simp [pow_add, mul_smul]; exact smul_comm _ _ _)

lemma smul {p : ℂ → ℂ} (hp : Poly n p) (hP : Poly m P) :
    Poly (n + m) (fun z => p z • P z) :=
  hp.bilinear hP (LinearMap.lsmul ℂ M)

end

section

variable [Ring M] [Algebra ℂ M] {P Q : ℂ → M}

lemma mul (hP : Poly n P) (hQ : Poly m Q) :
    Poly (n + m) (fun z => P z * Q z) :=
  hP.bilinear hQ (LinearMap.mul ℂ M)

lemma const_mul (a : M) (hP : Poly n P) :
    Poly n (fun z => a * P z) :=
  hP.map (LinearMap.mul ℂ M a)

lemma mul_const (hP : Poly n P) (a : M) :
    Poly n (fun z => P z * a) :=
  hP.map ((LinearMap.mul ℂ M).flip a)

lemma pow (hP : Poly n P) (k : ℕ) :
    Poly (n * k) (fun z => P z ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const _
  | succ k ih => simp only [pow_succ, Nat.mul_succ]; exact ih.mul hP

end

section

variable [AddCommGroup M] [Module ℂ M] {P : ℂ → M}

lemma comp {p : ℂ → ℂ} (hP : Poly n P) (hp : Poly m p) :
    Poly (n * m) (fun z => P (p z)) := by
  obtain ⟨f, hf⟩ := hP
  simp only [hf]
  refine sum _ fun i hi => ((hp.pow i).smul_const (f i)).mono ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  rw [Nat.mul_comm n]
  gcongr

lemma comp_linear {p : ℂ → ℂ} (hP : Poly n P) (hp : Poly 1 p) :
    Poly n (fun z => P (p z)) := by
  simpa using hP.comp hp

lemma split (hP : Poly (n + 1) P) :
    ∃ Q, Poly n Q ∧ ∀ z : ℂ, z • Q z = P z - P 0 := by
  obtain ⟨f, hf⟩ := hP
  let Q (z : ℂ) := ∑ i ∈ Finset.range (n + 1), z ^ i • f (i + 1)
  have hd (z) : P z = z • Q z + f 0 := by
    rw [hf, Finset.sum_range_succ']
    simp [Q, pow_succ', Finset.smul_sum, mul_smul]
  exact ⟨Q, ⟨_, fun _ => rfl⟩, by simp [hd]⟩

lemma divide (hP : Poly n P) (a : ℂ) :
    ∃ Q, Poly (n - 1) Q ∧ ∀ z, (z - a) • Q z = P z - P a := by
  obtain ⟨Q, hQ, h⟩ := ((hP.comp_linear (Poly.id.add (const a))).mono
    (show n ≤ n - 1 + 1 by omega)).split
  exact ⟨_, hQ.comp_linear (Poly.id.sub (const a)), fun z => by simpa using h (z - a)⟩

end

/-! ## Conversions -/

open Polynomial

section

variable [Ring M] [Algebra ℂ M]

lemma eval_alg (p : M[X]) (hp : p.natDegree ≤ n) :
    Poly n (fun z => p.eval (algebraMap ℂ M z)) := by
  refine ⟨p.coeff, fun z => ?_⟩
  dsimp only
  rw [eval_eq_sum_range' (Nat.lt_succ_iff.mpr hp)]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, Algebra.commutes, map_pow]

lemma iff_eval_alg {P : ℂ → M} :
    Poly n P ↔ ∃ p : M[X], p.natDegree ≤ n ∧ ∀ z, P z = p.eval (algebraMap ℂ M z) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (f i),
      natDegree_sum_le_of_forall_le _ _ ?_, ?_⟩
    · exact fun i hi =>
        (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    · intro z
      rw [hf, eval_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [eval_monomial, Algebra.smul_def, Algebra.commutes, map_pow]
  · rintro ⟨p, hp, h⟩
    exact (eval_alg p hp).congr (fun z => (h z).symm)

end

lemma eval (p : ℂ[X]) (hp : p.natDegree ≤ n) : Poly n (fun z => p.eval z) :=
  eval_alg p hp

lemma iff_eval {P : ℂ → ℂ} :
    Poly n P ↔ ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, P z = p.eval z :=
  iff_eval_alg

section

variable [AddCommGroup M] [Module ℂ M]
variable [AddCommGroup N] [Module ℂ N]
variable {F : ι → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)]

lemma map_iff (f : M →ₗ[ℂ] N) (hf : Function.Injective f) (P : ℂ → M) :
    Poly n (fun z => f (P z)) ↔ Poly n P := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact ⟨fun h => (h.map g).congr (fun z => DFunLike.congr_fun hg (P z)), fun h => h.map f⟩

lemma pi_iff {P : ℂ → ∀ i, F i} :
    Poly n P ↔ ∀ i, Poly n (fun z => P z i) := by
  refine ⟨fun h i => h.map (LinearMap.proj i), fun h => ?_⟩
  choose f hf using h
  refine ⟨fun k i => f i k, fun z => funext fun i => ?_⟩
  simpa using hf i z

lemma separating_iff (f : ∀ i, M →ₗ[ℂ] F i)
    (hf : ∀ x y, (∀ i, f i x = f i y) → x = y) {P : ℂ → M} :
    Poly n P ↔ ∀ i, Poly n (fun z => f i (P z)) := by
  rw [← map_iff (LinearMap.pi f) (fun x y h => hf x y (congrFun h)), pi_iff]
  rfl

lemma basis_iff (b : Module.Basis ι ℂ M) {P : ℂ → M} :
    Poly n P ↔ ∀ i, ∃ p : ℂ[X], p.natDegree ≤ n ∧
      ∀ z, b.repr (P z) i = p.eval z := by
  rw [separating_iff b.coord (fun _ _ h => b.repr.injective (Finsupp.ext h))]
  exact forall_congr' fun _ => iff_eval

lemma matrix_iff {κ : Type*} {P : ℂ → Matrix ι κ M} :
    Poly n P ↔ ∀ i j, Poly n (fun z => P z i j) := by
  refine (separating_iff
    (fun a : ι × κ => Matrix.entryLinearMap ℂ M a.1 a.2)
    (fun _ _ h => Matrix.ext fun i j => h (i,j))).trans ?_
  exact Prod.forall

lemma entry {κ : Type*} {P : ℂ → Matrix ι κ M}
    (hp : Poly n P) (i j) : Poly n (fun z => P z i j) :=
  matrix_iff.mp hp i j

end

/-! ## Analysis -/

section

variable [NormedAddCommGroup M] [NormedSpace ℂ M] {P : ℂ → M}

lemma mapCLM [NormedAddCommGroup N] [NormedSpace ℂ N] (hP : Poly n P)
    (f : M →L[ℂ] N) : Poly n (fun z => f (P z)) :=
  hP.map f.toLinearMap

lemma analyticAt (hP : Poly n P) (z : ℂ) : AnalyticAt ℂ P z := by
  obtain ⟨f, hf⟩ := hP
  rw [funext hf]
  exact Finset.analyticAt_fun_sum _ (fun _ _ => (analyticAt_id.pow _).smul analyticAt_const)

lemma analyticOnNhd (hP : Poly n P) (s : Set ℂ) :
    AnalyticOnNhd ℂ P s :=
  fun z _ => hP.analyticAt z

lemma differentiable (hP : Poly n P) : Differentiable ℂ P :=
  fun z => (hP.analyticAt z).differentiableAt

lemma continuous (hP : Poly n P) : Continuous P :=
  hP.differentiable.continuous

protected lemma deriv (hP : Poly n P) : Poly (n - 1) (deriv P) := by
  obtain ⟨f, hf⟩ := hP
  have h (z) : deriv P z =
      ∑ i ∈ Finset.range (n + 1), (↑i * z ^ (i - 1)) • f i := by
    rw [funext hf]
    exact (HasDerivAt.fun_sum (fun i _ => (hasDerivAt_pow i z).smul_const (f i))).deriv
  rw [funext h]
  refine sum _ fun i hi => ?_
  exact (((pow_id _).mono (Nat.sub_le_sub_right
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) 1)).const_mul _).smul_const _

protected lemma iteratedDeriv (hP : Poly n P) (m : ℕ) :
    Poly (n - m) (iteratedDeriv m P) := by
  induction m with
  | zero => simpa
  | succ m ih => simpa only [iteratedDeriv_succ, Nat.sub_sub] using ih.deriv

lemma iteratedDeriv_eq_zero (hP : Poly n P) (hm : n < m) :
    iteratedDeriv m P = 0 := by
  cases m with
  | zero => omega
  | succ m =>
    have h := hP.iteratedDeriv m
    rw [Nat.sub_eq_zero_of_le (by omega), zero_iff] at h
    obtain ⟨x, hx⟩ := h
    rw [iteratedDeriv_succ, hx]
    ext z; simp

open Metric

/-- Liouville with polynomial growth outside a disk. -/
lemma of_growth_exterior [CompleteSpace M] (hP : Differentiable ℂ P)
    {R C : ℝ} (h : ∀ z, R ≤ ‖z‖ → ‖P z‖ ≤ C * ‖z‖ ^ n) :
    Poly n P := by
  induction n generalizing P R C with
  | zero =>
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hP.continuous.norm.continuousOn
    have hb (z) : ‖P z‖ ≤ max C B := by
      rcases le_total R ‖z‖ with hz | hz
      · exact le_max_of_le_left (by simpa using h z hz)
      · exact le_max_of_le_right (hB ⟨z, mem_closedBall_zero_iff.mpr hz, rfl⟩)
    rw [zero_iff]
    exact hP.exists_eq_const_of_bounded
      ((isBounded_closedBall (x := (0 : M))).subset
        (range_subset_iff.mpr fun z => mem_closedBall_zero_iff.mpr (hb z)))
  | succ n ih =>
    let Q := dslope P 0
    have hQ : Differentiable ℂ Q :=
      differentiableOn_univ.mp
        ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hP.differentiableOn)
    have he (z) : z • Q z = P z - P 0 := by simpa using sub_smul_dslope P 0 z
    have hp : Poly n Q := by
      refine ih hQ (R := max R 1) (C := C + ‖P 0‖) ?_
      intro z hz
      obtain ⟨hz, hz'⟩ := max_le_iff.mp hz
      apply le_of_mul_le_mul_left _ (one_pos.trans_le hz')
      rw [← norm_smul, he, mul_left_comm, ← pow_succ', add_mul]
      exact (norm_sub_le ..).trans (add_le_add (h z hz)
        (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz')))
    rw [Nat.add_comm]
    exact ((Poly.id.smul hp).add (const (P 0))).congr fun z => by rw [he, sub_add_cancel]

lemma of_growth [CompleteSpace M] (hP : Differentiable ℂ P)
    {C : ℝ} (h : ∀ z, ‖P z‖ ≤ C * (1 + ‖z‖) ^ n) :
    Poly n P :=
  let hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  of_growth_exterior hP (R := 1) (C := C * 2 ^ n) fun z hz =>
    (h z).trans (by rw [mul_assoc, ← mul_pow]; gcongr; linarith)

lemma growth (hP : Poly n P) :
    ∃ C : ℝ, ∀ z, ‖P z‖ ≤ C * (1 + ‖z‖) ^ n := by
  obtain ⟨f, hf⟩ := hP
  refine ⟨∑ i ∈ Finset.range (n + 1), ‖f i‖, fun z => ?_⟩
  rw [hf, Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_smul, norm_pow, mul_comm]
  gcongr
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

end

/-! ## Finite-dimensional polynomial spaces -/

section

variable [AddCommGroup M] [Module ℂ M]

lemma iff_fin {P : ℂ → M} :
    Poly n P ↔ ∃ f : Fin (n + 1) → M, ∀ z, P z = ∑ i, z ^ i.val • f i := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨fun i => f i, fun z => (hf z).trans
      (Fin.sum_univ_eq_sum_range (fun i => z ^ i • f i) (n + 1)).symm⟩
  · rintro ⟨f, hf⟩
    rw [funext hf]
    exact sum _ fun i _ => monomial (Nat.lt_succ_iff.mp i.isLt) (f i)

private def synth (n : ℕ) (g : ι → ℂ) : (Fin (n + 1) → M) →ₗ[ℂ] (ι → M) where
  toFun f i := ∑ j, (g i) ^ j.val • f j
  map_add' f f' := by ext; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

variable (M) in
/-- Polynomial space, restricting along any map. -/
def space (n : ℕ) (g : ι → ℂ) : Submodule ℂ (ι → M) :=
  (synth n g).range

instance [FiniteDimensional ℂ M] (n : ℕ) (g : ι → ℂ) :
    FiniteDimensional ℂ (space M n g) := by
  unfold space; infer_instance

lemma mem_space {g : ι → ℂ} {q : ι → M} :
    q ∈ space M n g ↔ ∃ P, Poly n P ∧ ∀ i, P (g i) = q i := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨fun z => ∑ j, z ^ j.val • f j, iff_fin.mpr ⟨f, fun _ => rfl⟩, fun _ => rfl⟩
  · rintro ⟨P, hp, h⟩
    obtain ⟨f, hf⟩ := iff_fin.mp hp
    exact ⟨f, funext fun i => (hf (g i)).symm.trans (h i)⟩

end

section

variable [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]

lemma closed_space (n : ℕ) (g : ι → ℂ) :
    IsClosed (space M n g : Set (ι → M)) :=
  (space M n g).closed_of_finiteDimensional

lemma continuous_eval_space [TopologicalSpace ι] (n : ℕ) {g : ι → ℂ} (hg : Continuous g) :
    Continuous (fun p : space M n g × ι => p.1.val p.2) := by
  -- lift by linear right inverse
  let L : (Fin (n + 1) → M) →ₗ[ℂ] space M n g := (synth n g).rangeRestrict
  obtain ⟨F, hF⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  have he (q : space M n g) (i) :
      q.val i = ∑ j, g i ^ j.val • F q j :=
    congrArg (fun p : space M n g => p.val i) (DFunLike.congr_fun hF q).symm
  simp_rw [he]
  exact continuous_finsetSum _ (fun j _ =>
    ((hg.comp continuous_snd).pow _).smul
      ((continuous_apply j).comp (F.continuous_of_finiteDimensional.comp continuous_fst)))

end

end Poly

/-! ## Seminorm estimates -/

lemma seminorm_sum_le [AddCommGroup M] [Module ℂ M] (p : Seminorm ℂ M)
    (s : Finset ι) (f : ι → M) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ hi hs =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add p _ _).trans (by gcongr)

section

variable [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]

lemma continuous_seminorm (p : Seminorm ℂ M) : Continuous p := by
  let b := Module.finBasis ℂ M
  let g x := ∑ i, ‖b.coord i x‖ * p (b i)
  have hg : Continuous g := continuous_finsetSum _ fun i _ =>
    ((b.coord i).continuous_of_finiteDimensional.norm).mul continuous_const
  have he : g 0 = 0 := by simp [g]
  refine Seminorm.continuous_of_continuousAt_zero ?_
  rw [ContinuousAt, map_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (he ▸ hg.tendsto 0) (apply_nonneg p) (fun x => calc
      p x = p (∑ i, b.repr x i • b i) := congrArg p (b.sum_repr x).symm
      _ ≤ _ := (seminorm_sum_le p _ _).trans_eq
        (Finset.sum_congr rfl fun _ _ => map_smul_eq_mul ..))

lemma lower_seminorm {p : Seminorm ℂ M} (hp : ∀ x, p x = 0 → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ p x := by
  let := FiniteDimensional.proper ℂ M
  have hpos (x : M) (hx : x ∈ Metric.sphere 0 1) : 0 < p x :=
    (apply_nonneg p x).lt_of_ne' (fun h => by simp [hp x h] at hx)
  obtain ⟨c, hc, h⟩ := (isCompact_sphere _ _).exists_forall_le'
    (continuous_seminorm p).continuousOn hpos
  refine ⟨c, hc, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hx' := norm_pos_iff.mpr hx
  have h' := h ((‖x‖ : ℂ)⁻¹ • x) (by simp [norm_smul, hx'.ne'])
  rw [map_smul_eq_mul, norm_inv, Complex.norm_of_nonneg hx'.le] at h'
  exact (le_inv_mul_iff₀' hx').mp h'

lemma compact_seminorm {p : Seminorm ℂ M} (hp : ∀ x, p x = 0 → x = 0) (B : ℝ) :
    IsCompact {x | p x ≤ B} := by
  let := FiniteDimensional.proper ℂ M
  obtain ⟨c, hc, h⟩ := lower_seminorm hp
  exact (isCompact_closedBall 0 (B / c)).of_isClosed_subset
    (isClosed_le (continuous_seminorm p) continuous_const) fun x hx =>
      mem_closedBall_zero_iff.mpr ((le_div_iff₀' hc).mpr ((h x).trans hx))

end

/-! ## Extension costs -/

namespace Extends

variable {A : Finset ℂ} {K K' : Set (U A)} {B B' : ℝ}

section
variable [AddCommGroup M] [Module ℂ M]

lemma mono {p : U A → Seminorm ℂ M} (h : Extends K p n B)
    (hK : K' ⊆ K) (hn : n ≤ m) (hB : B ≤ B') :
    Extends K' p m B' where
  sep hy := h.sep (hK hy)
  poly hy x :=
    let ⟨P, hp, he, hz⟩ := h.poly (hK hy) x
    ⟨P, hp.mono hn, he, fun z hz' =>
      (hz z (hK hz')).trans (mul_le_mul_of_nonneg_right hB (apply_nonneg _ _))⟩

lemma of_direct_bound {p : U A → Seminorm ℂ M}
    (hsep : ∀ y ∈ K, ∀ x, p y x = 0 → x = 0)
    (h : ∀ y ∈ K, ∀ z ∈ K, ∀ x, p z x ≤ B * p y x) :
    Extends K p n B where
  sep := hsep _
  poly hy x := ⟨_, Poly.const x, rfl, fun z hz => h _ hy z hz x⟩

lemma const {p : Seminorm ℂ M} (hp : ∀ x, p x = 0 → x = 0) (hB : 1 ≤ B) :
    Extends K (fun _ => p) n B :=
  of_direct_bound (fun _ _ => hp) fun _ _ _ _ x =>
    le_mul_of_one_le_left (apply_nonneg p x) hB

end

variable [NormedAddCommGroup M] [NormedSpace ℂ M]

lemma norm (hB : 1 ≤ B) :
    Extends K (fun _ => normSeminorm ℂ M) n B :=
  const (fun x (hx : ‖x‖ = 0) => norm_eq_zero.mp hx) hB

/-- Uniform control of the raw norm, even without any regularity in
the base variable, follows from the extension condition. -/
lemma uniform [FiniteDimensional ℂ M] {p : U A → Seminorm ℂ M}
    (h : Extends K p n B) (hK : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧ ∀ y ∈ K, ∀ x, ‖x‖ ≤ D * p y x := by
  let := isCompact_iff_compactSpace.mp hK
  let g : K → ℂ := fun y => y.val
  have hg : Continuous g := continuous_subtype_val.comp continuous_subtype_val
  let S := Poly.space M n g
  let T := {q : K → M | ∀ y, p y.val (q y) ≤ B}
  have hT : IsCompact T :=
    isCompact_pi_infinite fun y => compact_seminorm (h.sep y.prop) B
  have hST : IsCompact ((Subtype.val : S → K → M) ⁻¹' T) :=
    (Poly.closed_space _ _).isClosedEmbedding_subtypeVal.isCompact_preimage hT
  obtain ⟨D, hD⟩ := (hST.prod isCompact_univ).bddAbove_image
    (Poly.continuous_eval_space n hg).norm.continuousOn
  have hu (y) (hy : y ∈ K) (x : M) (hx : p y x = 1) : ‖x‖ ≤ D := by
    obtain ⟨P, hp, he, hP⟩ := h.poly hy x
    let q : S := ⟨_, Poly.mem_space.mpr ⟨P, hp, fun _ => rfl⟩⟩
    have hq : q.val ∈ T := fun z => (hP z z.prop).trans_eq (by rw [hx, mul_one])
    exact hD ⟨(q, ⟨y, hy⟩), ⟨hq, trivial⟩, congrArg (‖·‖) he⟩
  refine ⟨max D 1, lt_max_of_lt_right one_pos, fun y hy x => ?_⟩
  rcases (apply_nonneg (p y) x).eq_or_lt with hx | hx
  · simp [h.sep hy x hx.symm]
  have h' := hu y hy ((p y x : ℂ)⁻¹ • x) (by
    rw [map_smul_eq_mul, norm_inv, Complex.norm_of_nonneg hx.le, inv_mul_cancel₀ hx.ne'])
  rw [norm_smul, norm_inv, Complex.norm_of_nonneg hx.le] at h'
  exact (inv_mul_le_iff₀' hx).mp (h'.trans (le_max_left ..))

end Extends

/-! ## Approximation with point-dependent tolerances -/

def PolyApprox [AddCommGroup M] [Module ℂ M]
    (n : ℕ) (g : ι → ℂ) (p : ι → Seminorm ℂ M) (d : ι → ℝ) (q : ι → M) : Prop :=
  ∃ P, Poly n P ∧ ∀ i, p i (q i - P (g i)) ≤ d i

namespace PolyApprox

section
variable [AddCommGroup M] [Module ℂ M]
variable {g : ι → ℂ} {p : ι → Seminorm ℂ M}
variable {d d' : ι → ℝ} {q q' : ι → M}

lemma mono (h : PolyApprox n g p d q) (hn : n ≤ m) (hd : d ≤ d') :
    PolyApprox m g p d' q :=
  let ⟨P, hp, hq⟩ := h
  ⟨P, hp.mono hn, fun i => (hq i).trans (hd i)⟩

lemma zero : PolyApprox n g p (fun _ => 0) (fun _ => 0) :=
  ⟨_, Poly.zero, fun _ => by simp⟩

lemma neg (h : PolyApprox n g p d q) :
    PolyApprox n g p d (fun i => -q i) := by
  obtain ⟨P, hp, hq⟩ := h
  refine ⟨_, hp.neg, fun i => ?_⟩
  dsimp only
  rw [← neg_sub', map_neg_eq_map]
  exact hq i

lemma add (h : PolyApprox n g p d q) (h' : PolyApprox n g p d' q') :
    PolyApprox n g p (fun i => d i + d' i) (fun i => q i + q' i) := by
  obtain ⟨P, hp, hq⟩ := h
  obtain ⟨P', hp', hq'⟩ := h'
  refine ⟨_, hp.add hp', fun i => ?_⟩
  dsimp only
  rw [add_sub_add_comm]
  exact (map_add_le_add ..).trans (add_le_add (hq i) (hq' i))

lemma sub (h : PolyApprox n g p d q) (h' : PolyApprox n g p d' q') :
    PolyApprox n g p (fun i => d i + d' i) (fun i => q i - q' i) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma smul (c : ℂ) (h : PolyApprox n g p d q) :
    PolyApprox n g p (fun i => ‖c‖ * d i) (fun i => c • q i) := by
  obtain ⟨P, hp, hq⟩ := h
  refine ⟨_, hp.const_smul c, fun i => ?_⟩
  dsimp only
  rw [← smul_sub, map_smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hq i) (norm_nonneg _)

lemma sum {κ : Type*} (s : Finset κ) {d : κ → ι → ℝ} {q : κ → ι → M}
    (h : ∀ k ∈ s, PolyApprox n g p (d k) (q k)) :
    PolyApprox n g p (fun i => ∑ k ∈ s, d k i) (fun i => ∑ k ∈ s, q k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self ..)).add
      (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

lemma convex [Module ℝ M] [IsScalarTower ℝ ℂ M]
    (n) (g : ι → ℂ) (p : ι → Seminorm ℂ M) (d) :
    Convex ℝ {q | PolyApprox n g p d q} := by
  intro q hq q' hq' a b ha hb hab
  have h := (smul (a : ℂ) (show PolyApprox n g p d q from hq)).add (smul (b : ℂ) hq')
  have he (r : ℝ) (x : M) : (r : ℂ) • x = r • x := IsScalarTower.algebraMap_smul ℂ r x
  simp only [Complex.norm_of_nonneg ha, Complex.norm_of_nonneg hb, he,
    ← add_mul, hab, one_mul] at h
  exact h

end

open scoped Pointwise in
lemma isClosed [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    (n) (g : ι → ℂ) {p : ι → Seminorm ℂ M}
    (hp : ∀ i x, p i x = 0 → x = 0) (d) :
    IsClosed {q | PolyApprox n g p d q} := by
  let T := {q : ι → M | ∀ i, p i (q i) ≤ d i}
  have hT : IsCompact T := isCompact_pi_infinite fun i => compact_seminorm (hp i) _
  have he : {q | PolyApprox n g p d q} = T + (Poly.space M n g : Set (ι → M)) := by
    ext q
    constructor
    · rintro ⟨P, hP, h⟩
      let f (i) := P (g i)
      exact ⟨q - f, h, f, Poly.mem_space.mpr ⟨P, hP, fun _ => rfl⟩, sub_add_cancel ..⟩
    · rintro ⟨e, he, f, hf, rfl⟩
      obtain ⟨P, hP, h⟩ := Poly.mem_space.mp hf
      exact ⟨P, hP, fun i => by simpa [h] using he i⟩
  rw [he]
  exact (Poly.closed_space n g).add_left_of_isCompact hT

end PolyApprox

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

section
-- Curves.Localization.Trace
/-!
# Analyticity of the trace

For suitable continuations, evaluate them along the paths provided by
the projecting disc and sum with the localization weights. We give
growth and holomorphy statements for this pushforward. This already
gives two of the main claims: moderate localization and sheet separation.
-/

noncomputable section

open Set Filter Metric Path.Homotopic.Quotient
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare.Model

open Disc

variable {A : Finset ℂ} {R : ℝ} {Ω : Set ℂ} {x : U A} {h : ℕ}
  (m : Model Ω R h x)

/-! ## Paths -/

private abbrev pt {y : U A} (i : Fiber m.f y) : D := ⟨i.z, i.mem⟩

private def discMap : C(D, U A) where
  toFun z := ⟨m.f z, m.region.subU (m.cov.maps z.prop)⟩
  continuous_toFun := m.cov.diff.continuousOn.domRestrict.subtype_mk _

variable {y w v : U A}

private lemma pt_eq (i : Fiber m.f y) : y = m.discMap (m.pt i) := Subtype.ext i.aboveEq.symm

private lemma convex_D : Convex ℝ D := convex_ball ..

private def link (i : Fiber m.f y) (j : Fiber m.f w) : πpath y w :=
  ((segPath (m.pt i) (m.pt j) (convex_D.segment_subset i.mem j.mem)).map
    m.discMap).cast (m.pt_eq i) (m.pt_eq j)

def origin : Fiber m.f x :=
  ⟨0, zero_D, m.cov.base⟩

def path (i : Fiber m.f y) : πpath x y :=
  m.link m.origin i

private lemma link_eq (i : Fiber m.f y) (j : Fiber m.f w) (p : Path (m.pt i) (m.pt j)) :
    m.link i j = .mk ((p.map m.discMap.continuous).cast (m.pt_eq i) (m.pt_eq j)) := by
  rw [link, mk_cast, mk_map]
  exact congrArg (fun q => (q.map m.discMap).cast (m.pt_eq i) (m.pt_eq j))
    (πpath.allEq_of_convex convex_D _ (.mk p))

private lemma link_trans (i : Fiber m.f y) (j : Fiber m.f w) (k : Fiber m.f v) :
    (m.link i j).trans (m.link j k) = m.link i k := by
  rw [link, link, link, ← πpath.cast_trans, ← πpath.map_trans]
  rw [segPath_trans convex_D subset_rfl (m.pt i).prop (m.pt j).prop (m.pt k).prop]

lemma path_origin : m.path m.origin = refl x := by
  have e := m.link_trans m.origin m.origin m.origin
  exact πpath.trans_left_cancel _ (e.trans (trans_refl _).symm)

/-- Continuation along a branch. -/
lemma path_trans {B : Set ℂ} (hc : Convex ℝ B) (sub : B ⊆ Ω)
    (hy : (y : ℂ) ∈ B) (hw : (w : ℂ) ∈ B)
    {s : ℂ → ℂ} (hs : Branch m.f D B s)
    {i : Fiber m.f y} {j : Fiber m.f w} (hi : s y = i.z) (hj : s w = j.z) :
    (m.path i).trans (direct y w) = m.path j := by
  suffices e : m.link i j = direct y w by
    rw [← e]
    exact m.link_trans m.origin i j
  let S (z : B) : D := ⟨s z, hs.maps z.2⟩
  have cs : Continuous S := hs.diff.continuousOn.domRestrict.subtype_mk _
  let p := segPathRep (s := B) ⟨y, hy⟩ ⟨w, hw⟩ (hc.segment_subset hy hw)
  let q : Path (m.pt i) (m.pt j) :=
    (p.map cs).cast (Subtype.ext hi.symm) (Subtype.ext hj.symm)
  rw [m.link_eq i j q]
  refine eq_direct hc (sub.trans m.region.subU) fun b => ?_
  change m.f (s (p b)) ∈ B
  rw [hs.rightInv (p b).2]
  exact (p b).2

/-- To bound the path complexity it suffices to get a motion estimate
for projection along some curve in the disc. -/
lemma short_of_lift (i : Fiber m.f y)
    {g : unitInterval → ℂ} (g0 : g 0 = 0) (g1 : g 1 = i.z)
    (cg : Continuous g) (hg : ∀ t, g t ∈ D)
    {n : ℕ} (hn : 0 < n) {S : ℝ}
    (h : ∀ s t : unitInterval, dist s t ≤ 1 / (n : ℝ) →
      ∀ a b : U A, m.f (g s) = a → m.f (g t) = b → Edge S a b) :
    Short S n (m.path i) := by
  let p : Path (m.pt m.origin) (m.pt i) :=
    { toFun := fun t => ⟨g t, hg t⟩
      continuous_toFun := cg.subtype_mk _
      source' := Subtype.ext g0
      target' := Subtype.ext g1 }
  rw [path, m.link_eq _ _ p]
  exact short_of_motion hn fun s t d => h s t d _ _ rfl rfl

/-! ## Fibre sum and bounds -/

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]

/-- Single term at a point above y. -/
def term (q : πpath x y → M) (i : Fiber m.f y) : M :=
  m.weight i.z • q (m.path i)

/-- Trace with given data on a single fibre. -/
def fiberSum (q : πpath x y → M) : M :=
  ∑' i, m.term q i

lemma term_origin (q : πpath x x → M) :
    m.term q m.origin = q (refl x) := by
  rw [term, path_origin]
  simp [origin, m.weight_zero]

lemma term_off_origin (q : πpath x x → M) (i : Fiber m.f x) (hi : i ≠ m.origin) :
    m.term q i = 0 := by
  rw [term, m.weight_diag (fun e => hi (Fiber.ext e)) i.aboveEq, zero_smul]

lemma fiberSum_diag (q : πpath x x → M) :
    m.fiberSum q = q (refl x) := by
  rw [fiberSum, tsum_eq_single _ (m.term_off_origin q), m.term_origin]

variable {q : πpath x y → M} {C : ℝ}

private lemma seminorm_sum {N : Seminorm ℂ M} (hC : 0 ≤ C) (s : Finset (Fiber m.f y))
    (hq : ∀ i ∈ s, N (q (m.path i)) ≤ Real.exp (depth i.z * h / 2) * C) :
    N (∑ i ∈ s, m.term q i) ≤ m.total y * C := by
  refine (seminorm_sum_le ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (m.sum_mass_le_total s) hC))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [term, map_smul_eq_mul, mass, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq i hi) (norm_nonneg _)

lemma seminorm_fiberSum [FiniteDimensional ℂ M]
    (N : Seminorm ℂ M) (hC : 0 ≤ C)
    (hq : ∀ i, N (q (m.path i)) ≤ Real.exp (depth i.z * h / 2) * C) :
    N (m.fiberSum q) ≤ m.total y * C := by
  by_cases h : Summable (m.term q)
  · exact le_of_tendsto ((continuous_seminorm N).continuousAt.tendsto.comp h.hasSum)
      (.of_forall fun s => m.seminorm_sum hC s (fun i _ => hq i))
  rw [fiberSum, tsum_eq_zero_of_not_summable h, map_zero]
  exact mul_nonneg (m.total_nonneg y) hC

lemma tail [FiniteDimensional ℂ M]
    (hsum : Summable (m.term q)) (N : Seminorm ℂ M) (hC : 0 ≤ C)
    (s : Finset (Fiber m.f y))
    (hq : ∀ i ∉ s, N (q (m.path i)) ≤ Real.exp (depth i.z * h / 2) * C) :
    N (m.fiberSum q - ∑ i ∈ s, m.term q i) ≤ m.total y * C := by
  classical
  refine le_of_tendsto ((continuous_seminorm N).continuousAt.tendsto.comp
    (hsum.hasSum.sub_const _)) ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [Function.comp_apply, ← Finset.sum_sdiff_eq_sub ht]
  exact m.seminorm_sum hC _ fun i hi => hq i (Finset.mem_sdiff.mp hi).2

/-- Growth for convergence of the fibre sum. -/
def Growth (q : πpath x y → M) (C : ℝ) : Prop :=
  ∀ i, ‖q (m.path i)‖ ≤ Real.exp (depth i.z * h / 2) * C

omit [NormedSpace ℂ M] in
lemma growth_of_bounded (hC : 0 ≤ C) (hq : ∀ p, ‖q p‖ ≤ C) :
    m.Growth q C :=
  fun i => (hq _).trans (le_mul_of_one_le_left hC
    (Real.one_le_exp (by have := depth_nonneg i.mem; positivity)))

lemma summable_term [CompleteSpace M] (hq : m.Growth q C) :
    Summable (m.term q) := by
  refine ((m.summable_mass y).mul_right C).of_norm_bounded fun i => ?_
  rw [term, norm_smul, mass, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq i) (norm_nonneg _)

lemma norm_fiberSum [FiniteDimensional ℂ M] (hC : 0 ≤ C) (hq : m.Growth q C) :
    ‖m.fiberSum q‖ ≤ m.total y * C :=
  m.seminorm_fiberSum (normSeminorm ℂ M) hC hq

/-! ## Analytic trace -/

open Classical in
/-- Trace, extended by zero to the punctures. -/
def push (q : ∀ y, πpath x y → M) (z : ℂ) : M :=
  if h : z ∈ U A then m.fiberSum (q ⟨z,h⟩) else 0

variable {u : ∀ y, πpath x y → M}

lemma push_at (u : ∀ y, πpath x y → M) (v : U A) :
    m.push u v = m.fiberSum (u v) :=
  dif_pos v.prop

lemma push_diag (u : ∀ y, πpath x y → M) :
    m.push u x = u x (refl x) := by
  rw [push_at, fiberSum_diag]

lemma norm_push [FiniteDimensional ℂ M] {z : ℂ}
    (hC : 0 ≤ C) (hq : ∀ hz : z ∈ U A, m.Growth (u ⟨z,hz⟩) C) :
    ‖m.push u z‖ ≤ m.total z * C := by
  unfold push
  split
  · exact m.norm_fiberSum hC (hq _)
  · rw [norm_zero]; exact mul_nonneg (m.total_nonneg _) hC

/-- Analytic continuation on the set V. -/
def Continues (u : ∀ y, πpath x y → M) (V : Set ℂ) : Prop :=
  ∀ (y : U A), (y : ℂ) ∈ V → ∀ p : πpath x y,
    AnalyticAt ℂ (fun z => u _ (p.trans (direct y (toU A z)))) (y : ℂ)

variable {V : Set ℂ}

private lemma continuesOn {B : Set ℂ} (hu : Continues u V)
    (hc : Convex ℝ B) (sub : B ⊆ U A) (sub' : B ⊆ V)
    (hy : (y : ℂ) ∈ B) (p : πpath x y) :
    DifferentiableOn ℂ (fun z => u _ (p.trans (direct y (toU A z)))) B := by
  intro z hz
  let w : U A := ⟨z,sub hz⟩
  apply DifferentiableAt.differentiableWithinAt
  apply AnalyticAt.differentiableAt
  refine (hu w (sub' hz) (p.trans (direct y w))).congr ?_
  have seg : segment ℝ (y : ℂ) w ⊆ U A := (hc.segment_subset hy hz).trans sub
  filter_upwards [(tendsto_toU w).eventually (eventually_direct_trans seg)] with b hb
  rw [trans_assoc, hb]

/-- The pushforward is differentiable in the region wherever the data
give analytic continuations obeying a locally uniform growth condition. -/
theorem push_diff [CompleteSpace M] {z : ℂ} (hz : z ∈ Ω)
    (hV : V ∈ 𝓝 z) (hu : Continues u V) (hC : 0 ≤ C)
    (hgr : ∀ᶠ b in 𝓝 z, ∀ hb : b ∈ U A, m.Growth (u ⟨b,hb⟩) C) :
    DifferentiableAt ℂ (m.push u) z := by
  obtain ⟨B, hB⟩ := m.locally_bounded_total hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (m.region.open_target.mem_nhds hz) hV) (hB.and hgr))
  have sub : ball z r ⊆ Ω := fun _ hb => (hball hb).1.1
  have subU := sub.trans m.region.subU
  let y : U A := ⟨z,m.region.subU hz⟩
  have hy : (y : ℂ) ∈ ball z r := mem_ball_self hr
  obtain ⟨s, hs, hsi, equiv⟩ := m.cov.branches hr sub
  let g (i : Fiber m.f y) (b : ℂ) :=
    m.weight (s i b) • u _ ((m.path i).trans (direct y (toU A b)))
  have gd (i) : DifferentiableOn ℂ (g i) (ball z r) :=
    (m.weight_diff.comp (hs i).diff (hs i).maps).smul
      (continuesOn hu (convex_ball ..) subU (fun _ hb => (hball hb).1.2) hy (m.path i))
  let F (S : Finset (Fiber m.f y)) (b : ℂ) := ∑ i ∈ S, g i b
  have pt (b : ℂ) (hb : b ∈ ball z r) :
      Tendsto (fun S => F S b) atTop (𝓝 (m.push u b)) ∧
      ∀ S, ‖F S b‖ ≤ B * C := by
    let w : U A := ⟨b,subU hb⟩
    have gr : m.Growth (u w) C := (hball hb).2.2 _
    obtain ⟨e, he⟩ : ∃ e : Fiber m.f y ≃ Fiber m.f w, ∀ i, (e i).z = s i w := equiv w hb
    have eq (i : Fiber m.f y) : g i b = m.term (u w) (e i) := by
      change g i w = _
      rw [term, he, ← m.path_trans (convex_ball ..) sub hy
        (show (w : ℂ) ∈ _ from hb) (hs i) (hsi i) (he i).symm]
      unfold g
      rw [toU_coe]
    constructor
    · change HasSum (fun i => g i b) (m.push u w)
      simp only [eq, push_at]
      exact e.hasSum_iff.mpr (m.summable_term gr).hasSum
    · intro S
      calc
        ‖F S b‖ = ‖∑ j ∈ S.map e.toEmbedding, m.term (u w) j‖ := by simp [F, eq]
        _ ≤ m.total w * C := m.seminorm_sum (N := normSeminorm ℂ M) hC _ (fun _ _ => gr _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (hball hb).2.1 hC
  refine DifferentiableOn.differentiableAt ?_ (ball_mem_nhds z hr)
  refine holomorphic_of_bounded (C := B * C) isOpen_ball ?_ (fun b hb => (pt b hb).1)
  exact .of_forall fun S =>
    ⟨DifferentiableOn.fun_sum (fun i _ => gd i), fun b hb => (pt b hb).2 S⟩

/-! ## Untrimmed region -/

variable (M₀ : Model (U (holes A R)) R 4 x)

private lemma moderate_mass {z : ℂ} {δ : ℝ} (hd : Decay A R z δ) :
    M₀.total z ≤ R ^ extra A * (1 + ‖z‖) ^ extra A * δ ^ 2 := by
  have g := M₀.region.geo
  rw [← mul_pow]
  have hz : 1 ≤ 1 + ‖z‖ := by simp
  have hZ : R ≤ R * (1 + ‖z‖) := le_mul_of_one_le_right g.pos.le hz
  have hZ' : ‖z‖ ≤ R * (1 + ‖z‖) :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (zero_le_one.trans hz) g.one_le)
  refine (M₀.total_full subset_rfl hZ hZ' hd).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (g.one_le.trans hZ) (by unfold extra; omega)) (sq_nonneg _)

variable [FiniteDimensional ℂ M]

private lemma moderate_diff {z : ℂ}
    (hV : V ∈ 𝓝 z) (hu : Continues u V) (hC : 0 ≤ C)
    (hgr : ∀ᶠ b in 𝓝 z, ∀ hb : b ∈ U A, M₀.Growth (u ⟨b,hb⟩) C) :
    DifferentiableAt ℂ (M₀.push u) z := by
  by_cases hz : z ∈ holes A R
  case neg => exact M₀.push_diff hz hV hu hC hgr
  have vz : M₀.push u z = 0 := by
    have h := M₀.norm_push hC hgr.self_of_nhds
    rw [M₀.total_out (fun hn => hn hz), zero_mul, norm_le_zero_iff] at h
    exact h
  let g (b : ℂ) := R ^ extra A * (1 + ‖b‖) ^ extra A * dist b z * C
  have cg : Continuous g := by unfold g; fun_prop
  have gz : g z = 0 := by simp [g]
  refine (hasDerivAt_iff_tendsto_slope.mpr
    (squeeze_zero_norm' ?_ (gz ▸ cg.continuousWithinAt.tendsto))).differentiableAt
  filter_upwards [hgr.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with b hb hne
  rw [slope_def_module, vz, sub_zero, norm_smul, norm_inv, ← dist_eq_norm,
    inv_mul_le_iff₀ (dist_pos.mpr hne)]
  refine (M₀.norm_push hC hb).trans ?_
  refine (mul_le_mul_of_nonneg_right (M₀.moderate_mass (.inr ⟨z,hz,rfl⟩)) hC).trans ?_
  unfold g
  exact le_of_eq (by ring)

private lemma moderate_poly {d : ℕ} (hu : Hol u) (hC : 0 ≤ C)
    (hg : ∀ y p, ‖u y p‖ ≤ C * (1 + ‖(y : ℂ)‖) ^ d) :
    Poly (d + extra A) (M₀.push u) := by
  have diff : Differentiable ℂ (M₀.push u) := by
    intro z
    refine M₀.moderate_diff univ_mem (fun _ _ => hu)
      (by positivity : 0 ≤ C * (1 + (‖z‖ + 1)) ^ d) ?_
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖z‖ < ‖z‖ + 1 by simp))] with b hb hb'
    exact M₀.growth_of_bounded (by positivity) fun p => (hg _ p).trans (by gcongr)
  refine Poly.of_growth diff (C := R ^ extra A * C) (fun z => ?_)
  have ub := M₀.moderate_mass (z := z) (.inl rfl)
  refine le_trans (M₀.norm_push (by positivity : 0 ≤ C * (1 + ‖z‖) ^ d)
    (fun _ => M₀.growth_of_bounded (by positivity) (hg _))) ?_
  refine (mul_le_mul_of_nonneg_right ub (by positivity)).trans ?_
  rw [pow_add]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare.Model

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

open Poincare

theorem ModerateClaim.assemblyStep : ModerateClaim := by
  constructor
  intro A R M _ _ _ x q d hg hx hq hgr
  obtain ⟨C, hC⟩ := hgr
  obtain ⟨m⟩ := exists_model (full_region hg) (h := 4) le_rfl hx
  refine ⟨m.push q, ?_, m.push_diag q, ?_⟩
  · exact m.moderate_poly hq (le_max_right C 0) (fun y p =>
      (hC y p).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
  · intro y hy N B hB
    have hB0 : 0 ≤ B := (apply_nonneg N _).trans (hB (direct x y))
    rw [m.push_at]
    refine (m.seminorm_fiberSum N hB0 (fun i => (hB _).trans
      (le_mul_of_one_le_left hB0 (Real.one_le_exp (by have := depth_nonneg i.mem; positivity))))).trans ?_
    refine mul_le_mul_of_nonneg_right ((m.total_core hy).trans ?_) hB0
    rw [← pow_mul]
    exact pow_le_pow_right₀ hg.one_le (by unfold extra; omega)

theorem SeparatorClaim.assemblyStep.{u} : SeparatorClaim.{u} := by
  intro A S T hrefl htrans x s
  classical
  obtain ⟨R, hg, hx⟩ := ((eventually_geometry A).and (eventually_inCore x)).exists
  obtain ⟨m⟩ := exists_model (full_region hg) (h := 4) le_rfl hx
  -- Indicator continuation on the individual fibres.
  let q (y) (i : S y) (p : πpath x y) : ℂ := if i = T p s then 1 else 0
  have growth (y i) : m.Growth (q y i) 1 :=
    m.growth_of_bounded zero_le_one fun p => by unfold q; split <;> simp
  refine ⟨fun y i => m.fiberSum (q y i), ?_, ?_, ?_, ?_⟩
  · simp [m.fiberSum_diag, q, hrefl]
  · intro i hi
    simp [m.fiberSum_diag, q, hrefl, hi]
  · intro y i
    -- Locally, pin down the sheet by direct transport.
    let u (w) := q w (T (direct y w) i)
    have hu : Model.Continues u (bubble y) := by
      intro w hw p
      refine (analyticAt_const (v := u w p)).congr ?_
      have seg := ((convex_bubble y).segment_subset (self_mem_bubble y) hw).trans
        (bubble_subset y)
      filter_upwards [(tendsto_toU w).eventually (eventually_direct_trans seg)] with b hb
      unfold u q
      rw [← hb, htrans, htrans]
      simp
    have diff : DifferentiableOn ℂ (m.push u) (bubble y) := fun _ hz =>
      (m.moderate_diff ((isOpen_bubble y).mem_nhds hz) hu zero_le_one
        (.of_forall fun _ _ => growth _ _)).differentiableWithinAt
    refine (diff.analyticAt ((isOpen_bubble y).mem_nhds (self_mem_bubble y))).congr ?_
    filter_upwards [eventually_coe_toU y] with b hb
    exact (congrArg (m.push u) hb.symm).trans (m.push_at u _)
  · refine ⟨extra A, R ^ extra A, pow_pos hg.pos _, fun y i => ?_⟩
    refine (m.norm_fiberSum zero_le_one (growth y i)).trans ?_
    simpa using m.moderate_mass (z := y) (.inl rfl)

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

section
-- PathTopology
/-!
# Paths on complex manifolds

* Path induction principles, including a relative variant with endpoints
  in a dense set
* Disk bases, local path connectedness
* Removing countably many points (+ dimension) doesn't affect connectivity,
  gives surjection of path classes
-/

section
noncomputable section

open Filter Set Topology

namespace OAI.NumberTheory.Transcendence.Curves

open Path.Homotopic.Quotient

section Path

open scoped unitInterval

variable {X Y : Type*} [TopologicalSpace Y]

private theorem small_subpath {x y : Y} (p : Path x y) (t : I) {s : Set Y} (hs : s ∈ 𝓝 (p t)) :
    ∀ᶠ z : I × I in 𝓝 (t,t), range (p.subpath z.1 z.2) ⊆ s := by
  have hc : Continuous (fun z : (I × I) × I => p.subpath z.1.1 z.1.2 z.2) :=
    p.subpath_continuous_family.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have h : ∀ᶠ z : I × I in 𝓝 (t,t), ∀ u ∈ (univ : Set I), p.subpath z.1 z.2 u ∈ s :=
    isCompact_univ.eventually_forall_of_forall_eventually fun u _ =>
      (hc.tendsto ((t,t),u)).eventually (by simpa [Path.subpath_self] using hs)
  simpa only [mem_univ, forall_const, range_subset_iff] using h

/-- Path classes are generated by arbitrarily small paths. -/
theorem path_induction (P : ∀ x y : Y, πpath x y → Prop)
    (trans : ∀ x y z γ δ, P x y γ → P y z δ → P x z (γ.trans δ))
    (loc : ∀ x, ∃ s ∈ 𝓝 x, ∀ y z (p : Path y z), range p ⊆ s → P y z (.mk p)) :
    ∀ x y γ, P x y γ := by
  rintro x y ⟨p⟩
  let R (a b) := P _ _ (.mk (p.subpath a b))
  have tr (a b c) : R a b → R b c → R a c := by
    intro h h'
    have := trans _ _ _ _ _ h h'
    rwa [← mk_trans, eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩] at this
  have near (t) : ∀ᶠ z in 𝓝 t, R t z ∧ R z t := by
    obtain ⟨s,hs,h⟩ := loc (p t)
    have h₀ := small_subpath p t hs
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h₀,
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h₀] with z h₁ h₂
    exact ⟨h _ _ _ h₁,h _ _ _ h₂⟩
  have lc : IsLocallyConstant (R 0) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun t => (near t).mono fun z hz =>
      propext ⟨fun h => tr _ _ _ h hz.2, fun h => tr _ _ _ h hz.1⟩
  have h : R 0 1 := (lc.apply_eq_of_preconnectedSpace 0 1).mp (near 0).self_of_nhds.1
  simp only [R, Path.subpath_zero_one] at h
  have step : ∀ {a b} (hx : a = x) (hy : b = y),
      P a b (.mk (p.cast hx hy)) → P x y (.mk p) := by
    rintro _ _ rfl rfl; exact id
  exact step _ _ h

/-- Paths with dense endpoint constraint are generated by small paths
also with endpoints in the specified set. -/
theorem path_induction_dense [LocallyPathConnectedSpace Y] {f : X → Y} (hf : DenseRange f)
    (P : ∀ x y : X, πpath (f x) (f y) → Prop)
    (trans : ∀ x y z γ δ, P x y γ → P y z δ → P x z (γ.trans δ))
    (loc : ∀ a, ∃ s ∈ 𝓝 a, ∀ x y (p : Path (f x) (f y)), range p ⊆ s → P x y (.mk p)) :
    ∀ x y γ, P x y γ := by
  let R (a b : Y) (γ : πpath a b) :=
    ∃ s ∈ 𝓝 a, ∃ t ∈ 𝓝 b, ∀ x y (p : Path (f x) a) (q : Path b (f y)),
      range p ⊆ s → range q ⊆ t → P x y ((mk p).trans (γ.trans (mk q)))
  have all : ∀ a b γ, R a b γ := by
    apply path_induction
    · rintro a b c γ δ ⟨s,hs,u,hu,hγ⟩ ⟨v,hv,t,ht,hδ⟩
      refine ⟨s,hs,t,ht,fun x z p q hp hq => ?_⟩
      obtain ⟨w,⟨hw,hwc⟩,hsub⟩ :=
        (LocallyPathConnectedSpace.path_connected_basis b).mem_iff.mp (inter_mem hu hv)
      obtain ⟨y,hy⟩ := hf.mem_nhds hw
      obtain ⟨r,hr⟩ := hwc.joinedIn _ (mem_of_mem_nhds hw) _ hy
      have h := trans _ y _ _ _
        (hγ _ _ _ r hp (range_subset_iff.mpr fun i => (hsub (hr i)).1))
        (hδ _ _ r.symm _ (range_subset_iff.mpr fun i => (hsub (hr (unitInterval.symm i))).2) hq)
      simp only [mk_symm, trans_assoc] at h
      rw [← trans_assoc (mk r)] at h
      simpa [trans_assoc γ δ] using h
    · intro x
      obtain ⟨s,hs,h⟩ := loc x
      refine ⟨interior s,interior_mem_nhds.mpr hs,fun a b r hr =>
        ⟨s,mem_interior_iff_mem_nhds.mp (hr r.source_mem_range),
          s,mem_interior_iff_mem_nhds.mp (hr r.target_mem_range),
          fun y z p q hp hq => ?_⟩⟩
      rw [← mk_trans, ← mk_trans]
      apply h
      rw [Path.trans_range, Path.trans_range]
      exact union_subset hp (union_subset (hr.trans interior_subset) hq)
  intro x y γ
  obtain ⟨s,hs,t,ht,h⟩ := all _ _ γ
  simpa using h x y (.refl _) (.refl _)
    (range_subset_iff.mpr fun _ => mem_of_mem_nhds hs)
    (range_subset_iff.mpr fun _ => mem_of_mem_nhds ht)

/-- Paths in a simply connected subset have the same class. -/
theorem path_class_eq {s : Set Y} (hs : IsSimplyConnected s)
    {x y : Y} {p q : Path x y} (hp : range p ⊆ s) (hq : range q ⊆ s) :
    mk p = mk q := by
  have := hs.simplyConnectedSpace
  lift x to s using hp p.source_mem_range
  lift y to s using hp p.target_mem_range
  let lift (r : Path (x : Y) (y : Y)) (hr : range r ⊆ s) : Path x y :=
    ⟨⟨fun t => ⟨r t,hr (mem_range_self _)⟩,r.continuous.subtype_mk _⟩,
      Subtype.ext r.source, Subtype.ext r.target⟩
  exact eq.mpr ((SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    ⟨_,continuous_subtype_val⟩)

variable [LocallyPathConnectedSpace Y] [TopologicalSpace X]

/-- A local criterion for a map to be surjective on path classes. -/
theorem paths_surjective_locus (f : C(X,Y)) (hf : DenseRange f)
    (loc : ∀ a, ∃ s ∈ 𝓝 a, IsSimplyConnected s ∧ IsPathConnected (f ⁻¹' s)) :
    ∀ x y, Function.Surjective (fun γ : πpath x y => γ.map f) := by
  apply path_induction_dense hf (fun x y δ => ∃ γ : πpath x y, γ.map f = δ)
  · rintro x y z _ _ ⟨⟨p⟩,rfl⟩ ⟨⟨q⟩,rfl⟩
    exact ⟨mk (p.trans q),congrArg mk (p.map_trans q f.continuous)⟩
  · intro a
    obtain ⟨s,hs,hY,hX⟩ := loc a
    refine ⟨s,hs,fun x y p hp => ?_⟩
    obtain ⟨q,hq⟩ := hX.joinedIn x (hp p.source_mem_range) y (hp p.target_mem_range)
    refine ⟨mk q, ?_⟩
    rw [← mk_map]
    exact path_class_eq hY (range_subset_iff.mpr hq) hp

theorem connected_iff_paths (f : C(X,Y)) (hf : DenseRange f)
    (hp : ∀ x y, Function.Surjective (fun γ : πpath x y => γ.map f)) :
    ConnectedSpace X ↔ ConnectedSpace Y := by
  constructor
  · intro h
    rw [connectedSpace_iff_univ, ← hf.closure_range]
    exact (isConnected_range f.continuous).closure
  · intro h
    have := pathConnectedSpace_iff_connectedSpace.mpr h
    have : PathConnectedSpace X := by
      refine ⟨hf.nonempty,fun x y => ?_⟩
      obtain ⟨⟨p⟩,-⟩ := hp x y (.mk (PathConnectedSpace.somePath ..))
      exact ⟨p⟩
    infer_instance

end Path
end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- Paths.PathBasis
/-!
# Free bases for path torsors; Betti paths

`PathBasis C α` gives a concrete multiplicative trivialization of all
path homotopy classes on `C` by a free group. It amounts to picking free
generators at one basepoint, plus paths to all other points (the space
is typically nonempty).

Given a basis we model all truncated Betti path torsors (linearized
path classes modulo the (n+1)-st power of the augmentation ideal) by
a **single** module `TWords R α n`, with path classes mapping in via
the Magnus expansion. We give some universal properties in this file.
Always multiply in **reverse chronological** order.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Path.Homotopic.Quotient

/-- A free basis for the fundamental groupoid. -/
structure PathBasis (C : Type*) [TopologicalSpace C] (α : Type*) where
  equiv {x y : C} : πpath x y ≃ FreeGroup α
  equiv_trans {x y z : C} (p : πpath x y) (q : πpath y z) :
    equiv (p.trans q) = equiv q * equiv p

@[simp] theorem PathBasis.equiv_comp {C α : Type*} [TopologicalSpace C]
    (b : PathBasis C α) {x y z : C} (p : πpath x y) (q : πpath y z) :
    b.equiv (p.trans q) = b.equiv q * b.equiv p := b.equiv_trans p q

variable {C D α β R S : Type*} [TopologicalSpace C] [TopologicalSpace D]
variable {a x y z : C} {n : ℕ}

namespace PathBasis

variable (b : PathBasis C α)

@[simp] theorem equiv_cast (p : πpath x y) {u v : C} (hx : u = x) (hy : v = y) :
    b.equiv (p.cast hx hy) = b.equiv p := by subst u v; simp

/-- The identification on loops. -/
def loops (x : C) : FundamentalGroup C x ≃* FreeGroup α where
  __ := b.equiv
  map_mul' p q := b.equiv_trans q p

theorem loops_apply (p : FundamentalGroup C x) :
    b.loops x p = b.equiv p := rfl

@[simp] theorem equiv_refl (x : C) : b.equiv (refl x) = 1 := map_one (b.loops x)

@[simp] theorem equiv_symm (p : πpath x y) :
    b.equiv p.symm = (b.equiv p)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← equiv_trans, trans_symm, equiv_refl])

/-- Reference path. -/
def refPath (x y : C) : πpath x y := b.equiv.symm 1

@[simp] theorem equiv_refPath (x y : C) : b.equiv (b.refPath x y) = 1 :=
  b.equiv.apply_symm_apply _

@[simp] theorem refPath_self (x : C) : b.refPath x x = refl x :=
  b.equiv.injective (by simp)

@[simp] theorem refPath_symm (x y : C) : (b.refPath x y).symm = b.refPath y x :=
  b.equiv.injective (by simp)

@[simp] theorem refPath_trans (x y z : C) :
    (b.refPath x y).trans (b.refPath y z) = b.refPath x z :=
  b.equiv.injective (by simp)

include b in
theorem joined (x y : C) : Joined x y := by
  obtain ⟨p, _⟩ := mk_surjective (b.refPath x y)
  exact ⟨p⟩

/-- Generating loops. -/
def gen (x : C) (i : α) : πpath x x := b.equiv.symm (FreeGroup.of i)

@[simp] theorem equiv_gen (x : C) (i : α) :
    b.equiv (b.gen x i) = FreeGroup.of i := b.equiv.apply_symm_apply _

theorem gen_change_point (x y : C) (i : α) :
    b.gen y i =
      (b.refPath y x).trans ((b.gen x i).trans (b.refPath x y)) :=
  b.equiv.injective (by simp)

/-- Two representations of the fundamental group are equal if they
agree on generators. -/
theorem hom_ext {M : Type*} [Monoid M] {f g : FundamentalGroup C x →* M}
    (h : ∀ i, f (b.gen x i) = g (b.gen x i)) : f = g := by
  let e := (b.loops x).symm
  have he : f.comp e.toMonoidHom = g.comp e.toMonoidHom := FreeGroup.ext_hom _ _ h
  exact MonoidHom.ext fun p => by
    obtain ⟨q, rfl⟩ := e.surjective p
    exact DFunLike.congr_fun he q

end PathBasis
end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- Paths.Graph
/-!
# Path coordinates from a bipartite decomposition

Suppose a space is covered by two opens U, V, each made up of
contractible patches, and likewise for the overlap. We use
a spanning tree of the resulting graph; paths carry words in the
remaining edges. A positive crossing goes **from U to V**.

Construction via monodromy: glue two frames using edge labels.
* Generation (surjectivity) by connectedness of the tree.
* Faithfulness (injectivity): every monodromy factors through ours,
  because we can trivialize on each patch and renormalize along the tree
  (possible by acyclicity).
-/

section
noncomputable section
open Function Set Topology

namespace OAI.NumberTheory.Transcendence.Curves
namespace Bipartite

variable {X A B : Type} [TopologicalSpace X]

/-- Split an open into contractible pieces. -/
structure Parts (U : Set X) (A : Type) where
  part : A → Set X
  open_part : ∀ i, IsOpen (part i)
  contractible : ∀ i, ContractibleSpace (part i)
  unique : ∀ {x i j}, x ∈ part i → x ∈ part j → i = j
  union : ⋃ i, part i = U

namespace Parts

variable {U : Set X} (P : Parts U A)

include P in
theorem isOpen : IsOpen U := P.union ▸ isOpen_iUnion P.open_part

theorem path (i) : IsPathConnected (P.part i) :=
  have := P.contractible i
  isPathConnected_iff_pathConnectedSpace.mpr inferInstance

lemma sub (i) : P.part i ⊆ U :=
  fun _ h => P.union.le (mem_iUnion.mpr ⟨_, h⟩)

lemma exists_mem {x} (hx : x ∈ U) : ∃ i, x ∈ P.part i :=
  mem_iUnion.mp (P.union.ge hx)

def idx {x} (hx : x ∈ U) : A := (P.exists_mem hx).choose

lemma idx_mem {x} (hx : x ∈ U) : x ∈ P.part (P.idx hx) :=
  (P.exists_mem hx).choose_spec

lemma contains {s : Set X} (hs : IsPreconnected s) (sub : s ⊆ U)
    {x i} (hx : x ∈ s) (hi : x ∈ P.part i) : s ⊆ P.part i := by
  have := Subtype.preconnectedSpace hs
  have h : IsLocallyConstant (fun y : s => P.idx (sub y.property)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    filter_upwards [continuous_subtype_val.continuousAt
      ((P.open_part _).mem_nhds (P.idx_mem (sub y.property)))] with z hz
    exact P.unique (P.idx_mem _) hz
  intro y hy
  rw [← P.unique (P.idx_mem (sub hx)) hi,
    show P.idx (sub hx) = P.idx (sub hy) from h.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩]
  exact P.idx_mem _

open Classical in
def piece {G : Type} (f : A → X → G) (g : X → G) : X → G :=
  fun x => if h : x ∈ U then f (P.idx h) x else g x

lemma piece_apply {G : Type} (f : A → X → G) (g : X → G) {x i} (hx : x ∈ P.part i) :
    P.piece f g x = f i x := by
  rw [piece, dif_pos (P.sub i hx), P.unique (P.idx_mem (P.sub i hx)) hx]

end Parts

section Tree

/-! A tree criterion with just what we'll need. -/

variable {V E : Type} (l r : E → V)

def Joins (T : Set E) (s : Set V) : Prop :=
  ∀ P : V → Prop, (∀ e ∈ T, P (l e) ↔ P (r e)) → ∀ a ∈ s, ∀ b ∈ s, P a → P b

/-- Edge set on which one can synchronize along arbitrary transition rules. -/
def Sync (T : Set E) : Prop :=
  ∀ {G : Type} [Nonempty G] (f : E → Equiv.Perm G),
    ∃ g : V → G, ∀ e ∈ T, f e (g (l e)) = g (r e)

structure Tree (T : Set E) : Prop where
  joins : Joins l r T univ
  sync : Sync l r T

variable {l r}
end Tree

/-- Group-valued path transport. -/
structure Trace (X G : Type) [TopologicalSpace X] [Group G] where
  val {x y : X} : πpath x y → G
  mul {x y z : X} (p : πpath x y) (q : πpath y z) :
    val (p.trans q) = val q * val p

variable {G : Type} [Group G]

namespace Trace

variable (t : Trace X G)

lemma refl (x : X) : t.val (.refl x) = 1 := by
  have := t.mul (.refl x) (.refl x)
  simpa using this.symm

lemma inv {x y} (p : πpath x y) : t.val p.symm = (t.val p)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← mul]; simp [refl])

def Flat (U : Set X) (c : X → G) : Prop :=
  ∀ ⦃x y⦄ (p : Path x y), range p ⊆ U → t.val (.mk p) * c x = c y

lemma exists_flat {U : Set X} (hu : IsSimplyConnected U) : ∃ c, t.Flat U c := by
  classical
  obtain ⟨o, ho⟩ := hu.isPathConnected.nonempty
  choose p hp using fun x => hu.isPathConnected.joinedIn _ ho x
  refine ⟨fun x => if hx : x ∈ U then t.val (.mk (p x hx)) else 1, ?_⟩
  intro x y q hq
  dsimp only
  rw [dif_pos (hq q.source_mem_range), dif_pos (hq q.target_mem_range), ← mul,
    ← Path.Homotopic.Quotient.mk_trans]
  exact congrArg _ (path_class_eq hu
    (by rw [Path.trans_range]; exact union_subset (range_subset_iff.mpr (hp _ _)) hq)
    (range_subset_iff.mpr (hp _ _)))

lemma exists_faithful [PathConnectedSpace X] (o : X) :
    ∃ t : Trace X (FundamentalGroup X o), ∀ x y, Injective (t.val (x := x) (y := y)) := by
  let p x : πpath o x := .mk (PathConnectedSpace.somePath o x)
  refine ⟨⟨fun {x y} q => ((p x).trans q).trans (p y).symm, ?_⟩, ?_⟩
  · intro x y z a b
    change _ = Path.Homotopic.Quotient.trans _ _
    simp [Path.Homotopic.Quotient.trans_assoc]
  · intro x y a b h
    have := congrArg (fun g => ((p x).symm.trans g).trans (p y)) h
    simpa [Path.Homotopic.Quotient.trans_assoc] using this

lemma from_frames {U V : Set X} (ou : IsOpen U) (ov : IsOpen V) (cover : ∀ x, x ∈ U ∨ x ∈ V)
    (w : X → G) (hw : ∀ x ∈ U ∩ V, ∀ᶠ y in 𝓝 x, w y = w x) :
    ∃ t : Trace X G, t.Flat U (fun _ => 1) ∧ t.Flat V w := by
  classical
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  let h : Bool → X → G := fun b => if b then w else fun _ => 1
  let O : Bool → Set X := fun b => if b then V else U
  have oc (x) : ∃ i, x ∈ O i := (cover x).elim (fun hx => ⟨false,hx⟩) (fun hx => ⟨true,hx⟩)
  choose k hk using oc
  let a : FiberBundleCore Bool X G :=
    { baseSet := O
      isOpen_baseSet := fun | true => ov | false => ou
      indexAt := k
      mem_baseSet_at := hk
      coordChange := fun i j x r => (h j x)⁻¹ * (h i x * r)
      coordChange_self := by simp
      continuousOn_coordChange := by
        rintro i j ⟨x,r⟩ hx
        apply ContinuousAt.continuousWithinAt
        by_cases e : i = j
        · subst j
          simpa using (continuous_snd : Continuous (Prod.snd : X × G → G)).continuousAt (x := (x,r))
        have hm : x ∈ U ∩ V := by
          have hm : x ∈ O i ∩ O j := hx.1
          cases i <;> cases j <;> simp_all [O]
        refine (continuousAt_const (y := (h j x)⁻¹ * (h i x * r))).congr_of_eventuallyEq ?_
        filter_upwards [continuous_fst.continuousAt.eventually (hw x hm),
          continuous_snd.continuousAt.eventually (isOpen_discrete ({r} : Set G) |>.eventually_mem (Set.mem_singleton r))] with y hy hy'
        have g (b) : h b y.1 = h b x := by cases b <;> simp [h, hy]
        change y.2 = r at hy'
        rw [g, g, hy']
      coordChange_comp := by intros; simp }
  have cov : IsCoveringMap a.proj := FiberBundle.isCoveringMap (F := G) (E := a.Fiber)
  let e (x : X) : G ≃ a.proj ⁻¹' {x} :=
    { toFun r := ⟨⟨x, (h (k x) x)⁻¹ * r⟩,rfl⟩
      invFun q := h (k x) x * (show G from q.val.2)
      left_inv r := mul_inv_cancel_left _ _
      right_inv := by
        rintro ⟨⟨y,r⟩,hy⟩
        change y = x at hy
        subst y
        exact Subtype.ext (congrArg (Bundle.TotalSpace.mk (F := G) (E := a.Fiber) x)
          (inv_mul_cancel_left _ (show G from r))) }
  let act {x y : X} (p : πpath x y) (r : G) := (e y).symm (cov.monodromy p (e x r))
  have tr {x y z : X} (p : πpath x y) (q : πpath y z) (r : G) :
      act (p.trans q) r = act q (act p r) := by
    simp [act, cov.monodromy_trans_apply]
  have loc (i) {x y} (p : Path x y) (hp : range p ⊆ O i) (r : G) :
      act (.mk p) (h i x * r) = h i y * r := by
    let f (z : X) : a.TotalSpace := (a.localTriv i).toOpenPartialHomeomorph.symm (z,r)
    have hc : Continuous (f ∘ p) := by
      refine (a.localTriv i).toOpenPartialHomeomorph.continuousOn_invFun.comp_continuous
        (p.continuous.prodMk continuous_const) ?_
      intro t
      exact (a.mem_localTriv_target i _).mpr (hp (mem_range_self t))
    let q : Path (e x (h i x * r)).val (e y (h i y * r)).val :=
      ⟨⟨_,hc⟩, by simp only [Function.comp_apply,p.source]; rfl,
        by simp only [Function.comp_apply,p.target]; rfl⟩
    exact (e y).symm_apply_eq.mpr (cov.monodromy_eq_of_map_eq (.mk q) rfl)
  have right : ∀ x y (p : πpath x y) (r s : G), act p r * s = act p (r*s) := by
    apply path_induction
    · intro x y z p q hp hq r s
      rw [tr, hq, hp, tr]
    · intro x
      refine ⟨_, (a.isOpen_baseSet _).mem_nhds (hk x), fun y z p hp r s => ?_⟩
      rw [← mul_inv_cancel_left (h (k x) y) r, loc _ p hp, mul_assoc (h (k x) y), loc _ p hp, mul_assoc]
  let t : Trace X G := ⟨fun p => act p 1, fun p q => by rw [tr, right, one_mul]⟩
  have flat (i) : t.Flat (O i) (h i) := by
    intro x y p hp
    change act _ 1 * _ = _
    rw [right, one_mul]
    simpa only [mul_one] using loc i p hp 1
  exact ⟨t, flat false, flat true⟩
end Trace

structure Split (U V : Set X) (A B E : Type) where
  cover : ∀ x, x ∈ U ∨ x ∈ V
  left : Parts U A
  right : Parts V B
  band : Parts (U ∩ V) E

namespace Split

variable {U V : Set X} {E : Type} (D : Split U V A B E)

def patch : A ⊕ B → Set X := Sum.elim D.left.part D.right.part

lemma open_patch (i) : IsOpen (D.patch i) := by
  cases i
  · exact D.left.open_part _
  · exact D.right.open_part _

lemma covers_patch (x : X) : ∃ i, x ∈ D.patch i := by
  cases D.cover x with
  | inl m => exact ⟨.inl _, D.left.idx_mem m⟩
  | inr m => exact ⟨.inr _, D.right.idx_mem m⟩

lemma patch_sc (i) : IsSimplyConnected (D.patch i) := by
  have : ContractibleSpace (D.patch i) := by
    cases i
    · exact D.left.contractible _
    · exact D.right.contractible _
  exact inferInstanceAs (SimplyConnectedSpace _)

def point (e) : D.band.part e := Classical.choice (D.band.path e).nonempty.to_subtype

def l (e : E) : A ⊕ B := .inl (D.left.idx (D.band.sub _ (D.point e).property).1)

def r (e : E) : A ⊕ B := .inr (D.right.idx (D.band.sub _ (D.point e).property).2)

lemma band_left (e) : D.band.part e ⊆ D.patch (D.l e) :=
  D.left.contains (D.band.path e).isConnected.isPreconnected
    (fun _ h => (D.band.sub e h).1) (D.point e).property (D.left.idx_mem _)

lemma band_right (e) : D.band.part e ⊆ D.patch (D.r e) :=
  D.right.contains (D.band.path e).isConnected.isPreconnected
    (fun _ h => (D.band.sub e h).2) (D.point e).property (D.right.idx_mem _)

lemma agree {x : X} {Z : Type} {f : A ⊕ B → Z}
    (hf : ∀ e, x ∈ D.band.part e → f (D.l e) = f (D.r e))
    {i j} (hi : x ∈ D.patch i) (hj : x ∈ D.patch j) :
    f i = f j := by
  have lr {a b} (ha : x ∈ D.left.part a) (hb : x ∈ D.right.part b) :
      f (.inl a) = f (.inr b) := by
    obtain ⟨e, he⟩ := D.band.exists_mem ⟨D.left.sub _ ha, D.right.sub _ hb⟩
    rw [D.left.unique ha (D.band_left e he), D.right.unique hb (D.band_right e he)]
    exact hf e he
  cases i <;> cases j
  · rw [D.left.unique hi hj]
  · exact lr hi hj
  · exact (lr hj hi).symm
  · rw [D.right.unique hi hj]

def vertex (x : X) : A ⊕ B := (D.covers_patch x).choose
lemma vertex_mem (x) : x ∈ D.patch (D.vertex x) := (D.covers_patch x).choose_spec

lemma joins [PreconnectedSpace X] : Joins D.l D.r univ univ := by
  intro P h i _ j _
  have a {x k} (mx : x ∈ D.patch k) : P (D.vertex x) = P k :=
    D.agree (fun e _ => propext (h e trivial)) (D.vertex_mem x) mx
  have lc : IsLocallyConstant (P ∘ D.vertex) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(D.open_patch _).mem_nhds (D.vertex_mem x)] with y hy using a hy
  obtain ⟨x, hx⟩ := (D.patch_sc i).isPathConnected.nonempty
  obtain ⟨y, hy⟩ := (D.patch_sc j).isPathConnected.nonempty
  rw [← a hx, ← a hy]
  exact Eq.mp (lc.apply_eq_of_preconnectedSpace x y)

/-- Flat frames, with transition conventions taking left coords to right. -/
structure Frames (t : Trace X G) (s : E → G) (f : A ⊕ B → X → G) : Prop where
  flat (i) : t.Flat (D.patch i) (f i)
  transition (e) {x} : x ∈ D.band.part e → f (D.r e) x * s e = f (D.l e) x

lemma exists_frames (t : Trace X G) : ∃ s f, D.Frames t s f := by
  choose f hf using fun i => t.exists_flat (D.patch_sc i)
  refine ⟨fun e => (f (D.r e) (D.point e))⁻¹ * f (D.l e) (D.point e), f, hf, ?_⟩
  intro e x hx
  obtain ⟨p, hp⟩ := (D.band.path e).joinedIn _ (D.point e).property _ hx
  rw [← hf _ p (range_subset_iff.mpr fun z => D.band_left e (hp z)),
    ← hf _ p (range_subset_iff.mpr fun z => D.band_right e (hp z)),
    mul_assoc, mul_inv_cancel_left]

variable {T : Set E}

lemma normalized_frames (tree : Tree D.l D.r T) (t : Trace X G) :
    ∃ s f, D.Frames t s f ∧ ∀ e ∈ T, s e = 1 := by
  obtain ⟨s, f, h⟩ := D.exists_frames t
  obtain ⟨g, hg⟩ := tree.sync (fun e => Equiv.mulLeft (s e))
  refine ⟨fun e => (g (D.r e))⁻¹ * (s e * g (D.l e)), fun i x => f i x * g i,
    ⟨?_, ?_⟩, ?_⟩
  · intro i x y p hp
    dsimp only; rw [← mul_assoc, h.flat i p hp]
  · intro e x hx
    rw [mul_assoc, mul_inv_cancel_left, ← mul_assoc, h.transition e hx]
  · intro e he
    dsimp only
    rw [show s e * g (D.l e) = g (D.r e) from hg e he, inv_mul_cancel]

def rightFrame (s : E → G) : X → G :=
  D.band.piece (fun e _ => (s e)⁻¹) (fun _ => 1)

lemma rightFrame_apply (s : E → G) {x e} (hx : x ∈ D.band.part e) :
    D.rightFrame s x = (s e)⁻¹ :=
  D.band.piece_apply _ _ hx

lemma trace_of_label (s : E → G) :
    ∃ t : Trace X G,
      t.Flat U (fun _ => 1) ∧ t.Flat V (D.rightFrame s) ∧ ∃ f, D.Frames t s f := by
  obtain ⟨t, tu, tv⟩ := Trace.from_frames D.left.isOpen D.right.isOpen D.cover (D.rightFrame s) (by
    intro x hx
    obtain ⟨e, he⟩ := D.band.exists_mem hx
    filter_upwards [(D.band.open_part e).mem_nhds he] with y hy
    rw [D.rightFrame_apply s hy, D.rightFrame_apply s he])
  refine ⟨t, tu, tv, Sum.elim (fun _ _ => 1) (fun _ => D.rightFrame s), ?_, ?_⟩
  · rintro (a|b) x y p hp
    · exact tu p (hp.trans (D.left.sub _))
    · exact tv p (hp.trans (D.right.sub _))
  · intro e x hx
    change D.rightFrame s x * s e = 1
    rw [D.rightFrame_apply s hx, inv_mul_cancel]

variable {D} {t : Trace X G} {s : E → G} {f : A ⊕ B → X → G}

lemma Frames.surj (h : D.Frames t s f) (tree : Tree D.l D.r T) (ht : ∀ e ∈ T, s e = 1)
    (gen : Subgroup.closure (range s) = ⊤)
    (x y : X) : Surjective (t.val (x := x) (y := y)) := by
  let P i z g := ∃ p : πpath x z, t.val p = f i z * g
  let V i g := ∀ z ∈ D.patch i, P i z g
  have step {i z g} (hz : z ∈ D.patch i) : V i g ↔ P i z g := by
    refine ⟨fun hv => hv z hz, ?_⟩
    rintro ⟨p, hp⟩ z' hz'
    obtain ⟨q, hq⟩ := (D.patch_sc i).isPathConnected.joinedIn _ hz _ hz'
    refine ⟨p.trans (.mk q), ?_⟩
    rw [t.mul, hp, ← mul_assoc, h.flat i q (range_subset_iff.mpr hq)]
  have edge e g : V (D.l e) g ↔ V (D.r e) (s e * g) := by
    rw [step (D.band_left _ (D.point e).property), step (D.band_right _ (D.point e).property)]
    unfold P
    rw [← mul_assoc, h.transition e (D.point e).property]
  have same i j g : V i g ↔ V j g := by
    have a := tree.joins (fun i => V i g) (fun e he => by
      simpa [ht e he] using edge e g)
    exact ⟨a i trivial j trivial, a j trivial i trivial⟩
  obtain ⟨i, hi⟩ := D.covers_patch x
  obtain ⟨j, hj⟩ := D.covers_patch y
  have trans (a : G) : ∀ g, V i g ↔ V i (a * g) := by
    have ma : a ∈ Subgroup.closure (range s) := gen ▸ Subgroup.mem_top _
    induction ma using Subgroup.closure_induction with
    | mem _ m =>
      obtain ⟨e, rfl⟩ := m
      exact fun g => (same i _ _).trans ((edge e g).trans (same _ i _))
    | one => simp
    | mul a b _ _ ha hb => intro g; rw [mul_assoc, ← ha, ← hb]
    | inv a _ ha => intro g; simpa using (ha (a⁻¹ * g)).symm
  have full (g) : V j g := by
    rw [same j i, trans ((f i x)⁻¹ * g⁻¹), inv_mul_cancel_right, step hi]
    exact ⟨.refl x, by rw [t.refl, mul_inv_cancel]⟩
  intro a
  obtain ⟨p, hp⟩ := full ((f j y)⁻¹ * a) y hj
  exact ⟨p, hp.trans (mul_inv_cancel_left _ _)⟩

lemma Frames.factor (h : D.Frames t s f)
    {H : Type} [Group H] {t' : Trace X H} {f' : A ⊕ B → X → H} {s' : E → H}
    (h' : D.Frames t' s' f')
    (φ : G →* H) (he : ∀ e, φ (s e) = s' e) :
    ∃ g : X → H, ∀ x y (p : πpath x y), t'.val p * g x = g y * φ (t.val p) := by
  let c i x := f' i x * (φ (f i x))⁻¹
  let g x := c (D.vertex x) x
  have hg {i x} (hx : x ∈ D.patch i) : g x = c i x := by
    refine D.agree (f := fun j => c j x) ?_ (D.vertex_mem x) hx
    intro e he'
    unfold c
    rw [← h.transition e he', ← h'.transition e he', map_mul, he,
      mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  refine ⟨g, path_induction _ ?_ ?_⟩
  · intro x y z p q hp hq
    rw [t'.mul, t.mul, map_mul, mul_assoc, hp, ← mul_assoc, hq, mul_assoc]
  · intro x
    obtain ⟨i, hi⟩ := D.covers_patch x
    refine ⟨_, (D.open_patch i).mem_nhds hi, fun w y p hp => ?_⟩
    rw [hg (hp p.source_mem_range), hg (hp p.target_mem_range)]
    unfold c
    rw [← mul_assoc, h'.flat i p hp, ← h.flat i p hp, map_mul, mul_inv_rev, mul_assoc,
      inv_mul_cancel_right]

variable {α : Type}

open Classical in
def canonical (lab : ↥(Tᶜ) ≃ α) (e : E) : FreeGroup α :=
  if he : e ∈ Tᶜ then FreeGroup.of (lab ⟨e, he⟩) else 1

lemma tree_basis (tree : Tree D.l D.r T) (lab : ↥(Tᶜ) ≃ α) :
    ∃ b : PathBasis X α,
      (∀ {x y} (p : Path x y), range p ⊆ U → b.equiv (.mk p) = 1) ∧
      (∀ {e e' x y} (p : Path x y), range p ⊆ V →
        x ∈ D.band.part e → y ∈ D.band.part e' →
        b.equiv (.mk p) = (canonical lab e')⁻¹ * canonical lab e) := by
  obtain ⟨t, tu, tv, f, h⟩ := D.trace_of_label (canonical lab)
  have surj := h.surj tree (fun e m => by simp [canonical, m]) ?_
  swap
  · rw [eq_top_iff, ← FreeGroup.closure_range_of]
    apply Subgroup.closure_mono
    rintro _ ⟨a, rfl⟩
    obtain ⟨⟨e, m⟩, rfl⟩ := lab.surjective a
    exact ⟨e, dif_pos m⟩
  have inj (x y : X) : Injective (t.val (x := x) (y := y)) := by
    have : PathConnectedSpace X := by
      refine ⟨⟨x⟩, fun a b => ?_⟩
      obtain ⟨⟨p⟩, -⟩ := surj a b 1
      exact ⟨p⟩
    obtain ⟨t', hi⟩ := Trace.exists_faithful x
    obtain ⟨s', f', h', k⟩ := D.normalized_frames tree t'
    obtain ⟨g, hg⟩ := h.factor h' (FreeGroup.lift fun a => s' (lab.symm a).val) (by
      intro e
      by_cases m : e ∈ T <;> simp [canonical, m]
      exact (k e m).symm)
    intro p q e
    apply hi
    apply mul_right_cancel (b := g x)
    rw [hg, hg, e]
  refine ⟨⟨Equiv.ofBijective t.val ⟨inj _ _, surj _ _⟩, fun p q => t.mul p q⟩,
    fun p hp => (mul_one _).symm.trans (tu p hp), ?_⟩
  intro e e' x y p hp hx hy
  have v := tv p hp
  rw [D.rightFrame_apply _ hx, D.rightFrame_apply _ hy] at v
  exact (mul_inv_eq_iff_eq_mul.mp v)

end Split
end Bipartite
end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- Paths.Pieces
/-!
# Transport of bipartite patches

Topological lemmas for splitting patches after pullback, unramified
or with one critical value.
-/

section
noncomputable section
open Set Topology Filter Function
open scoped unitInterval

namespace OAI.NumberTheory.Transcendence.Curves.Bipartite

variable {X Y A B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X}

namespace Parts

def single (ou : IsOpen U) (h : ContractibleSpace U) : Parts U Unit where
  part _ := U
  open_part _ := ou
  contractible _ := h
  unique _ _ := Subsingleton.elim ..
  union := Set.iUnion_const _

end Parts

/-- Contracting into a small piece. -/
lemma contractible_via (f : C(X, Y)) (g : C(Y, X)) [ContractibleSpace Y]
    (h : (ContinuousMap.id X).Homotopic (g.comp f)) : ContractibleSpace X := by
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨x, e⟩ := ((id_nullhomotopic Y).comp_left f).comp_right g
  exact ⟨x, h.trans e⟩

end OAI.NumberTheory.Transcendence.Curves.Bipartite
end
end
end

section
-- Paths.Cuts
/-!
# A slit partition of the punctured complex plane

Applied to finite étale covers of punctured lines and to finite projections of
smooth curves. The ramified variant uses whole vertical strips as the second
open of the bipartite splitting. Explicit positive generators in the base case.
-/

section
noncomputable section
open Function Set Topology

namespace OAI.NumberTheory.Transcendence.Curves.Bipartite

variable {α : Type}

/-- Multiplication by nonzero `c` yields coordinates in which the punctures are
`2d`-separated horizontally. -/
structure Cuts (p : α → ℂ) where
  c : ℂ
  c_ne : c ≠ 0
  d : ℝ
  pos : 0 < d
  sep : ∀ i j, i ≠ j → 2 * d ≤ dist (c*p i).re (c*p j).re

namespace Cuts

variable {p : α → ℂ}

lemma exists_cuts [Finite α] (h : Injective p) : Nonempty (Cuts p) := by
  let bad : α × α → ℝ := fun (i, j) => (p i - p j).re / (p i - p j).im
  obtain ⟨r, hr⟩ := (finite_range bad).exists_notMem
  let c : ℂ := ⟨1, r⟩
  have hc (i j : α) (ne : i ≠ j) : (c*p i).re ≠ (c*p j).re := by
    intro he
    have : (c*(p i - p j)).re = 0 := by rw [mul_sub, Complex.sub_re, he, sub_self]
    rw [Complex.mul_re, show c.re = 1 from rfl, show c.im = r from rfl, one_mul,
      sub_eq_zero] at this
    have hi : (p i - p j).im ≠ 0 := by
      intro e
      rw [e, mul_zero] at this
      exact ne (h (sub_eq_zero.mp (Complex.ext this e)))
    exact hr ⟨(i, j), (div_eq_iff hi).mpr this⟩
  have : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 2*d ≤ dist (c*p i).re (c*p j).re := by
    simp only [Filter.eventually_all]
    intro i j ne
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (half_pos (dist_pos.mpr (hc i j ne))))] with d hd
    linarith
  obtain ⟨d, hd, se⟩ := (Filter.Eventually.and (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0<d from self_mem_nhdsWithin) this).exists
  refine ⟨c, ?_, d, hd, se⟩
  exact fun e => one_ne_zero (show (1 : ℝ) = 0 from congrArg Complex.re e)

variable (C : Cuts p)

def X : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (C.c • ContinuousLinearMap.id ℝ ℂ)
def Y : ℂ →L[ℝ] ℝ := Complex.imCLM.comp (C.c • ContinuousLinearMap.id ℝ ℂ)

def xy (x y : ℝ) : ℂ := (x + y * Complex.I) / C.c

@[simp] lemma X_xy (x y) : C.X (C.xy x y) = x := by
  change (C.c * (_ / C.c)).re = _
  simp [mul_div_cancel₀ _ C.c_ne]
@[simp] lemma Y_xy (x y) : C.Y (C.xy x y) = y := by
  change (C.c * (_ / C.c)).im = _
  simp [mul_div_cancel₀ _ C.c_ne]

lemma continuous_xy {Z : Type} [TopologicalSpace Z] {x y : Z → ℝ}
    (hx : Continuous x) (hy : Continuous y) : Continuous (fun z => C.xy (x z) (y z)) := by
  unfold xy
  fun_prop

lemma ext {z w} (hx : C.X z = C.X w) (hy : C.Y z = C.Y w) : z = w :=
  mul_left_cancel₀ C.c_ne (Complex.ext hx hy)

def slit : Set ℂ := {z | ∀ i, C.X z = C.X (p i) → C.Y z < C.Y (p i)}

lemma slit_sub : C.slit ⊆ (range p)ᶜ := by
  rintro _ hz ⟨i, rfl⟩
  exact lt_irrefl _ (hz i rfl)

lemma open_slit [Finite α] : IsOpen C.slit := by
  simp only [slit, imp_iff_not_or, ofPred_forall, ofPred_or]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_ne.preimage C.X.continuous).union (isOpen_gt' _ |>.preimage C.Y.continuous)

open unitInterval in
lemma slit_vert [Finite α] {S : Set ℝ} [ContractibleSpace S] :
    ContractibleSpace ↥(C.slit ∩ (C.X ⁻¹' S)) := by
  obtain ⟨m, hm⟩ := (finite_range fun i => C.Y (p i)).bddBelow
  obtain ⟨y, hy⟩ := exists_lt m
  have hy' (i) : y < C.Y (p i) := hy.trans_le (hm ⟨i, rfl⟩)
  let D := C.slit ∩ C.X ⁻¹' S
  let f : C(D, S) := ⟨fun z => ⟨_, z.property.2⟩, by fun_prop⟩
  let g : C(S, D) := ⟨fun x => ⟨C.xy x y, fun i _ => by simpa using hy' i,
    show C.X _ ∈ S by rw [X_xy]; exact x.property⟩, by unfold xy; fun_prop⟩
  let h : I × D → ℂ := fun q =>
    C.xy (C.X q.2) ((1-q.1.val) • C.Y q.2 + q.1.val • y)
  have hm' (q) : h q ∈ D := by
    constructor
    · intro i e
      simp only [h, X_xy] at e
      simp only [h, Y_xy]
      rw [← mem_Iio]
      exact convex_Iio _ (mem_Iio.mpr (q.2.property.1 i e)) (mem_Iio.mpr (hy' i)) (sub_nonneg.mpr q.1.2.2) q.1.2.1 (by ring)
    · simpa [h] using q.2.property.2
  refine contractible_via f g ⟨⟨⟨_, Continuous.subtype_mk (by unfold h xy; fun_prop) hm'⟩, ?_, ?_⟩⟩
  · intro z
    apply Subtype.ext
    apply C.ext <;> simp [h]
  · intro z
    apply Subtype.ext
    simp [h, g, f]

def slitParts [Finite α] : Parts C.slit Unit :=
  Parts.single C.open_slit (by
    have := (convex_univ (𝕜:=ℝ)).contractibleSpace (univ_nonempty (α:=ℝ))
    have h := C.slit_vert (S:=univ)
    rwa [preimage_univ, inter_univ] at h)

def strip (i : α) := C.X ⁻¹' Metric.ball (C.X (p i)) C.d

lemma convex_strip (i) : Convex ℝ (C.strip i) :=
  (convex_ball ..).linear_preimage C.X.toLinearMap

lemma open_strip (i) : IsOpen (C.strip i) := Metric.isOpen_ball.preimage C.X.continuous

lemma mem_strip {z i} (hx : C.X z = C.X (p i)) : z ∈ C.strip i := by
  rw [strip, mem_preimage, hx]
  exact Metric.mem_ball_self C.pos

lemma strip_unique {z i j} (hi : z ∈ C.strip i) (hj : z ∈ C.strip j) : i = j := by
  by_contra ne
  have he : 2*C.d ≤ dist (C.X (p i)) (C.X (p j)) := C.sep i j ne
  rw [strip, mem_preimage, Metric.mem_ball] at hi hj
  rw [dist_comm] at hi
  linarith [dist_triangle (C.X (p i)) (C.X z) (C.X (p j))]

lemma strip_sub (i) : C.strip i \ {p i} ⊆ (range p)ᶜ := by
  rintro _ ⟨h, n⟩ ⟨j, rfl⟩
  cases C.strip_unique h (C.mem_strip rfl)
  exact n rfl

lemma strip_slit {z i} (hi : z ∈ C.strip i)
    (h : C.X z = C.X (p i) → C.Y z < C.Y (p i)) : z ∈ C.slit := by
  intro j hx
  cases C.strip_unique hi (C.mem_strip hx)
  exact h hx

lemma slit_or_strip (z) : z ∈ C.slit ∨ z ∈ ⋃ i, C.strip i :=
  or_iff_not_imp_right.mpr fun h i hx => (h (mem_iUnion.mpr ⟨i, C.mem_strip hx⟩)).elim

def stripParts [Finite α] : Parts (C.slit ∩ ⋃ i, C.strip i) α where
  part i := C.slit ∩ C.strip i
  open_part i := C.open_slit.inter (C.open_strip i)
  contractible i := by
    have := (convex_ball (C.X (p i)) C.d).contractibleSpace ⟨_, Metric.mem_ball_self C.pos⟩
    exact C.slit_vert
  unique hi hj := C.strip_unique hi.2 hj.2
  union := (inter_iUnion ..).symm

def spike (i) := C.strip i ∩ C.Y ⁻¹' Ioi (C.Y (p i))

lemma convex_spike (i) : Convex ℝ (C.spike i) :=
  (C.convex_strip i).inter ((convex_Ioi _).linear_preimage C.Y.toLinearMap)
lemma open_spike (i) : IsOpen (C.spike i) :=
  (C.open_strip i).inter (isOpen_Ioi.preimage C.Y.continuous)

def spikes := ⋃ i, C.spike i

lemma spikes_sub : C.spikes ⊆ (range p)ᶜ := by
  refine iUnion_subset fun i z hz => C.strip_sub i ⟨hz.1, ?_⟩
  rintro (rfl : z = p i)
  exact lt_irrefl (C.Y (p i)) hz.2

lemma slit_or_spikes {z} (hz : z ∈ (range p)ᶜ) : z ∈ C.slit ∨ z ∈ C.spikes := by
  refine or_iff_not_imp_right.mpr fun h i hx => lt_of_le_of_ne
    (not_lt.mp fun lt => h (mem_iUnion.mpr ⟨i, C.mem_strip hx, lt⟩))
    fun e => hz ⟨i, (C.ext hx e).symm⟩

def lip (i : α) (right : Bool) :=
  C.spike i ∩ C.X ⁻¹' ((if right then Ioi else Iio) (C.X (p i)))

lemma lip_nonempty (i b) : (C.lip i b).Nonempty := by
  refine ⟨C.xy (C.X (p i) + if b then C.d/2 else -C.d/2) (C.Y (p i)+1), ?_⟩
  cases b <;> simp [lip, spike, strip, Metric.mem_ball, abs_of_pos C.pos] <;>
    repeat' first | constructor | linarith [C.pos]

lemma convex_lip (i b) : Convex ℝ (C.lip i b) := by
  refine (C.convex_spike i).inter (Convex.linear_preimage ?_ C.X.toLinearMap)
  split
  · exact convex_Ioi _
  · exact convex_Iio _

lemma open_lip (i b) : IsOpen (C.lip i b) := by
  refine (C.open_spike i).inter (IsOpen.preimage C.X.continuous ?_)
  split
  · exact isOpen_Ioi
  · exact isOpen_Iio

def spikeParts : Parts C.spikes α where
  part := C.spike
  open_part := C.open_spike
  contractible i := (C.convex_spike i).contractibleSpace
    ((C.lip_nonempty i true).mono inter_subset_left)
  unique hi hj := C.strip_unique hi.1 hj.1
  union := rfl

def lipParts : Parts (C.slit ∩ C.spikes) (α × Bool) where
  part e := C.lip e.1 e.2
  open_part e := C.open_lip e.1 e.2
  contractible e := (C.convex_lip e.1 e.2).contractibleSpace (C.lip_nonempty ..)
  unique := by
    rintro z ⟨i, b⟩ ⟨j, c⟩ hi hj
    obtain rfl : i=j := C.strip_unique hi.1.1 hj.1.1
    cases b <;> cases c
    · rfl
    · exact (lt_asymm (a:=C.X z) (b:=C.X (p i)) hi.2 hj.2).elim
    · exact (lt_asymm (a:=C.X z) (b:=C.X (p i)) hj.2 hi.2).elim
    · rfl
  union := by
    apply Subset.antisymm
    · refine iUnion_subset ?_
      rintro ⟨i, b⟩ z ⟨h, hb⟩
      refine ⟨C.strip_slit h.1 (fun hx => ?_), mem_iUnion.mpr ⟨i, h⟩⟩
      cases b <;> simp [hx] at hb
    · rintro z ⟨h, k⟩
      obtain ⟨i, m⟩ := mem_iUnion.mp k
      rcases lt_trichotomy (C.X z) (C.X (p i)) with l|e|g
      · exact mem_iUnion.mpr ⟨(i, false), m, l⟩
      · exact (lt_asymm (h i e) m.2).elim
      · exact mem_iUnion.mpr ⟨(i, true), m, g⟩

end Cuts

def Parts.subtype {X : Type} [TopologicalSpace X] {s U : Set X}
    (P : Parts U α) (h : U ⊆ s) : Parts ((Subtype.val : s → X) ⁻¹' U) α where
  part i := Subtype.val ⁻¹' P.part i
  open_part i := (P.open_part i).preimage continuous_subtype_val
  contractible i := by
    have := P.contractible i
    exact Homeomorph.contractibleSpace (Y:=P.part i) {
      toFun z := ⟨z.val.val, z.property⟩
      invFun z := ⟨⟨z.val, h (P.sub i z.property)⟩, z.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop
    }
  unique hi hj := P.unique hi hj
  union := by rw [← preimage_iUnion, P.union]

namespace Cuts

variable {p : α → ℂ} (C : Cuts p)

def split [Finite α] :
    Split ((Subtype.val : ↥(range p)ᶜ → ℂ) ⁻¹' C.slit) (Subtype.val ⁻¹' C.spikes)
      Unit α (α × Bool) where
  left := C.slitParts.subtype C.slit_sub
  right := C.spikeParts.subtype C.spikes_sub
  band := C.lipParts.subtype (inter_subset_left.trans C.slit_sub)
  cover z := C.slit_or_spikes z.property

def treeSet : Set (α × Bool) := {e | e.2 = false}

def lab : ↥((treeSet (α:=α))ᶜ) ≃ α where
  toFun e := e.val.1
  invFun i := ⟨(i, true), show true ≠ false by decide⟩
  left_inv := by
    rintro ⟨⟨i, _|_⟩, h⟩
    · exact (h rfl).elim
    · rfl
  right_inv _ := rfl

lemma tree [Finite α] : Tree C.split.l C.split.r treeSet := by
  have el : C.split.l = fun _ => .inl () := rfl
  have er : C.split.r = fun e => .inr e.1 := by
    funext e
    rw [Split.r]
    apply congrArg
    apply C.split.right.unique (C.split.right.idx_mem _)
    exact (C.split.point e).property.1
  rw [el, er]
  constructor
  · intro P h
    have h' : ∀ a, P (.inl ()) ↔ P a
      | .inl _ => Iff.rfl
      | .inr i => h (i, false) rfl
    intro a _ b _
    exact ((h' a).symm.trans (h' b)).mp
  · intro G inst f
    obtain ⟨g⟩ := inst
    refine ⟨Sum.elim (fun _ => g) (fun i => f (i, false) g), ?_⟩
    rintro ⟨i, b⟩ (rfl : b = false)
    rfl


end Cuts
end OAI.NumberTheory.Transcendence.Curves.Bipartite
end
end
end

noncomputable section
namespace OMA.Douady
open OAI.NumberTheory.Transcendence.Curves Bipartite Set Filter Topology
open Path.Homotopic.Quotient
open scoped Classical
abbrev Index := Finset ℂ
abbrev Coord (A : Index) := Cuts (fun i : A => i.val)
variable {A B : Index}

theorem subU (h : B ⊆ A) : U A ⊆ U B := fun _ hn e => hn (h e)

def inc (h : B ⊆ A) : C(U A, U B) := .inclusion (subU h)

lemma rng (A : Index) : range (fun i : A => i.val) = (A : Set ℂ) :=
  Subtype.range_coe

lemma slitSub (c : Coord A) : c.slit ⊆ U A := by
  simpa only [rng, U] using c.slit_sub

def Good (c : Coord A) (b : PathBasis (U A) A) : Prop :=
  (∀ {x y : U A} (p : Path x y), (∀ t, (p t).val ∈ c.slit) → b.equiv (.mk p) = 1) ∧
  ∀ (i : A) {x y : U A} (p : Path x y), (∀ t, (p t).val ∈ c.spike i) →
    x.val ∈ c.lip i true → y.val ∈ c.lip i false → b.equiv (.mk p) = FreeGroup.of i

lemma hasGood (c : Coord A) : ∃ b : PathBasis (U A) A, Good c b := by
  have g {s : Set ℂ} (e : s = (range (fun i : A => i.val))ᶜ) :
      ∃ b : PathBasis s A,
      (∀ {x y : s} (p : Path x y), (∀ t, (p t).val ∈ c.slit) → b.equiv (.mk p) = 1) ∧
      ∀ (i : A) {x y : s} (p : Path x y), (∀ t, (p t).val ∈ c.spike i) →
        x.val ∈ c.lip i true → y.val ∈ c.lip i false → b.equiv (.mk p) = FreeGroup.of i := by
    subst s
    obtain ⟨b,h,k⟩ := Split.tree_basis c.tree Cuts.lab
    refine ⟨b, fun p hp => h p (range_subset_iff.mpr hp), ?_⟩
    intro i x y p hp hx hy
    rw [k (e := (i,true)) (e' := (i,false)) p
      (range_subset_iff.mpr fun t => mem_iUnion.mpr ⟨i,hp t⟩) hx hy]
    simp [Split.canonical, Cuts.treeSet]
    rfl
  exact g (by rw [rng])

def cut (A : Index) : Coord A := Classical.choice (Cuts.exists_cuts Subtype.val_injective)
def basis (A : Index) := (hasGood (cut A)).choose

def restrict (c : Coord A) (h : B ⊆ A) : Coord B where
  c := c.c
  c_ne := c.c_ne
  d := c.d
  pos := c.pos
  sep i j ne := c.sep ⟨i,h i.prop⟩ ⟨j,h j.prop⟩ (fun e => ne (Subtype.ext (congrArg (fun a : A => a.val) e)))

lemma pathIn {s : Set ℂ} (hs : IsPathConnected s) (he : s ⊆ U A)
    {x y : U A} (hx : x.val ∈ s) (hy : y.val ∈ s) :
    ∃ p : Path x y, ∀ t, (p t).val ∈ s := by
  obtain ⟨p,hp⟩ := hs.joinedIn _ hx _ hy
  exact ⟨⟨⟨fun t => ⟨p t, he (hp t)⟩, p.continuous.subtype_mk _⟩,
    Subtype.ext p.source,Subtype.ext p.target⟩, hp⟩

lemma slitConn (c : Coord A) : IsPathConnected c.slit := c.slitParts.path ()

def pt (A : Index) : U A :=
  ⟨(slitConn (cut A)).nonempty.choose, slitSub _ (slitConn (cut A)).nonempty.choose_spec⟩

def loop (A : Index) (z : ℂ) : πpath (pt A) (pt A) :=
  if h : z ∈ A then (basis A).gen (pt A) ⟨z,h⟩ else .refl _

lemma loop_eq (h : B ⊆ A) (z : ℂ) :
    (loop A z).map (inc h) =
    if hz : z ∈ B then
      (hasGood (restrict (cut A) h)).choose.gen (inc h (pt A)) ⟨z,hz⟩
    else .refl _ := by
  let c := cut A
  let d := restrict c h
  let b := (hasGood d).choose
  have hb : Good d b := (hasGood d).choose_spec
  have ha : Good c (basis A) := (hasGood c).choose_spec
  by_cases hz : z ∈ A
  · let i : A := ⟨z,hz⟩
    have lips (j : Bool) : ∃ x : U A, x.val ∈ c.lip i j ∧ x.val ∈ c.slit := by
      obtain ⟨u,hu⟩ := c.lip_nonempty i j
      have hs := (c.lipParts.sub (i,j) hu).1
      exact ⟨⟨u,slitSub c hs⟩,hu,hs⟩
    obtain ⟨x,hx,sx⟩ := lips true
    obtain ⟨y,hy,sy⟩ := lips false
    have so : (pt A).val ∈ c.slit := (slitConn c).nonempty.choose_spec
    obtain ⟨p,hp⟩ := pathIn (slitConn c) (slitSub c) so sx
    obtain ⟨r,hr⟩ := pathIn (slitConn c) (slitSub c) sy so
    have sv : c.spike i ⊆ U A := by
      have ss : c.spikes ⊆ U A := by simpa only [rng, U] using c.spikes_sub
      exact (subset_iUnion c.spike i).trans ss
    obtain ⟨q,hq⟩ := pathIn ((c.convex_spike i).isPathConnected ⟨x,hx.1⟩) sv hx.1 hy.1
    have gl : loop A z = (mk p).trans ((mk q).trans (mk r)) := by
      apply (basis A).equiv.injective
      rw [loop, dif_pos hz, PathBasis.equiv_gen, PathBasis.equiv_trans, PathBasis.equiv_trans,
        ha.1 p hp,ha.1 r hr,ha.2 i q hq hx hy,one_mul,mul_one]
    have sub : c.slit ⊆ d.slit := fun _ hs j => hs ⟨j,h j.prop⟩
    rw [gl,πpath.map_trans,πpath.map_trans,← mk_map,← mk_map,← mk_map]
    apply b.equiv.injective
    rw [PathBasis.equiv_trans,PathBasis.equiv_trans,
      hb.1 _ (fun t => sub (hr t)), hb.1 (p.map (inc h).continuous) (fun t => sub (hp t)),one_mul,mul_one]
    split
    · rename_i hz'
      exact (hb.2 ⟨z,hz'⟩ (q.map (inc h).continuous) hq hx hy).trans (b.equiv_gen _ _).symm
    · rename_i hz'
      rw [PathBasis.equiv_refl]
      apply hb.1
      intro t j he
      have e := c.strip_unique (hq t).1 (j := ⟨j,h j.prop⟩) (c.mem_strip he)
      exact (hz' (show z ∈ B from (show j.val = z from (congrArg Subtype.val e).symm) ▸ j.prop)).elim
  · rw [loop,dif_neg hz,dif_neg (fun m => hz (h m)),πpath.map_refl]

end OMA.Douady
end

noncomputable section
namespace OMA.Douady
open Filter Set Topology Polynomial
open scoped ContDiff Classical
-- Adapted from OpenAI, openai/math, Geo/An/Henselian and
-- Analysis/SymmetricDomains/{AnalyticImplicitScalar,PolynomialRootFiberFinite}.
theorem monic_root_norm_lt_coeff_sum {K : Type*} [NormedField K]
    {p : Polynomial K} (hp : p.Monic) {z : K} (hz : p.IsRoot z) :
    ‖z‖₊ < (∑ j ∈ Finset.range p.natDegree, ‖p.coeff j‖₊) + 1 := by
  apply (hz.norm_lt_cauchyBound hp.ne_zero).trans_le
  simp only [Polynomial.cauchyBound, hp.leadingCoeff, nnnorm_one, div_one]
  exact add_le_add (Finset.sup_le fun j hj =>
    Finset.single_le_sum (f := fun j => ‖p.coeff j‖₊) (fun _ _ => zero_le) hj) le_rfl

private theorem implicit_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : E × ℂ → ℂ} {p : E} {a b : ℂ} (h : AnalyticAt ℂ f (p,a)) (hz : f (p,a) = 0)
    (hd : HasDerivAt (fun t => f (p,t)) b a) (hb : b ≠ 0) :
    ∃ g, AnalyticAt ℂ g p ∧ g p = a ∧ ∀ᶠ x in 𝓝 p, f (x,g x) = 0 := by
  have hi : (fderiv ℂ f (p,a) ∘L .inr ℂ E ℂ).IsInvertible := by
    rw [((h.differentiableAt.hasFDerivAt.comp a
      (hasFDerivAt_prodMk_right p a)).unique hd.hasFDerivAt)]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut _ (Units.mk0 b hb), rfl⟩
  have hc := h.contDiffAt (n := ω)
  have pn : (ω : ℕ∞ω) ≠ 0 := by simp
  exact ⟨_, (hc.contDiffAt_implicitFunction pn hi).analyticAt,
    hc.implicitFunction_apply_self pn hi, (hc.eventually_apply_implicitFunction pn hi).mono
      fun _ he => he.trans hz⟩


theorem polynomial_analytic_root (P : Polynomial ℂ[X]) (a t : ℂ)
    (h : P.eval₂ (evalRingHom a) t = 0)
    (hd : P.derivative.eval₂ (evalRingHom a) t ≠ 0) :
    ∃ g, AnalyticAt ℂ g a ∧ g a = t ∧ ∀ᶠ y in 𝓝 a, P.eval₂ (evalRingHom y) (g y) = 0 := by
  let f (z : ℂ × ℂ) := P.eval₂ (evalRingHom z.1) z.2
  have hf : AnalyticAt ℂ f (a,t) := by
    unfold f
    simp only [eval₂_eq_sum_range, coe_evalRingHom]
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    have hu : AnalyticAt ℂ (fun z : ℂ × ℂ => (P.coeff i).eval z.1) (a,t) :=
      analyticAt_fst.aeval_polynomial _
    exact hu.mul (analyticAt_snd.pow i)
  have he (v : ℂ) : f (a,v) = (P.map (evalRingHom a)).eval v := (eval_map ..).symm
  have der := (P.map (evalRingHom a)).hasDerivAt t
  rw [← funext he, derivative_map, eval_map] at der
  exact implicit_root hf h der hd

theorem polynomial_analytic_sheets_nonmonic
    (P : Polynomial (ℂ[X]))
    (a : ℂ) (hlead : Polynomial.evalRingHom a P.leadingCoeff ≠ 0) (ha : (P.map (Polynomial.evalRingHom a)).Separable) :
    ∃ (I : Finset ℂ) (g : I → ℂ → ℂ) (W : Set ℂ),
      I.card = P.natDegree ∧ IsOpen W ∧ a ∈ W ∧
      (∀ i, AnalyticOnNhd ℂ (g i) W) ∧ (∀ i, g i a = i.val) ∧
      ∀ y ∈ W, Function.Injective (fun i => g i y) ∧
        ∀ z : ℂ, Polynomial.eval₂ (Polynomial.evalRingHom y) z P = 0 ↔
          ∃ i, g i y = z := by
  classical
  have hne (y : ℂ) (hy : Polynomial.evalRingHom y P.leadingCoeff ≠ 0) :
      P.map (Polynomial.evalRingHom y) ≠ 0 := by
    intro hz
    have H := congrArg (fun Q : Polynomial ℂ => Q.coeff P.natDegree) hz
    apply hy
    simpa only [Polynomial.coeff_map,Polynomial.coeff_natDegree,Polynomial.coeff_zero] using H
  let I : Finset ℂ := (P.map (Polynomial.evalRingHom a)).roots.toFinset
  have hcard : I.card = P.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots ha),
      IsAlgClosed.card_roots_map_eq_natDegree_of_leadingCoeff_ne_zero hlead]
  have hi (i : I) : Polynomial.eval₂ (Polynomial.evalRingHom a) i.val P = 0 := by
    have h := Polynomial.mem_roots (hne a hlead) |>.mp
      (Multiset.mem_toFinset.mp i.property)
    simpa only [Polynomial.IsRoot.def, Polynomial.eval_map] using h
  have hs (i : I) : Polynomial.eval₂ (Polynomial.evalRingHom a) i.val P.derivative ≠ 0 := by
    simpa only [Polynomial.eval₂_id, Polynomial.eval₂_at_apply, Polynomial.derivative_map,
      Polynomial.eval_map] using
      ha.eval₂_derivative_ne_zero (RingHom.id ℂ) (x := i.val)
        (by simpa only [Polynomial.eval₂_id, Polynomial.eval₂_at_apply, Polynomial.eval_map] using hi i)
  choose g hg hga hgr using fun i : I => polynomial_analytic_root P a i.val (hi i) (hs i)
  have hgi : ∀ᶠ y in 𝓝 a, Function.Injective (fun i => g i y) := by
    have hj : ∀ i j : I, ∀ᶠ y in 𝓝 a, i ≠ j → g i y ≠ g j y := by
      intro i j
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
      · have hval : g i a ≠ g j a := by
          rw [hga, hga]
          exact fun h => hij (Subtype.ext h)
        exact ((hg i).continuousAt.ne_iff_eventually_ne (hg j).continuousAt).mp hval |>.mono
          (fun _ hh _ => hh)
    filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hj i))] with y hy
    intro i j hij
    by_contra h
    exact hy i j h hij
  have hall : ∀ᶠ y in 𝓝 a,
      (∀ i, AnalyticAt ℂ (g i) y) ∧
      (∀ i, Polynomial.eval₂ (Polynomial.evalRingHom y) (g i y) P = 0) ∧
      Function.Injective (fun i => g i y) := by
    exact (Filter.eventually_all.mpr (fun i => (hg i).eventually_analyticAt)).and
      ((Filter.eventually_all.mpr hgr).and hgi)
  have hle : ∀ᶠ y in 𝓝 a, Polynomial.evalRingHom y P.leadingCoeff ≠ 0 :=
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P.leadingCoeff a (Set.mem_univ _)).continuousAt.ne_iff_eventually_ne continuousAt_const).mp hlead
  obtain ⟨W, hWsub, hW, haW⟩ := _root_.mem_nhds_iff.mp (hall.and hle)
  have hWlead : ∀ y ∈ W, Polynomial.evalRingHom y P.leadingCoeff ≠ 0 := fun y hy => (hWsub hy).2
  have hWsub := fun {y} (hy : y ∈ W) => (hWsub hy).1
  refine ⟨I, g, W, hcard, hW, haW, fun i y hy => (hWsub hy).1 i, hga, ?_⟩
  intro y hy
  have hyroot := (hWsub hy).2.1
  have hyinj := (hWsub hy).2.2
  refine ⟨hyinj, ?_⟩
  let J : Finset ℂ := Finset.univ.image (fun i : I => g i y)
  let K : Finset ℂ := (P.map (Polynomial.evalRingHom y)).roots.toFinset
  have hJK : J ⊆ K := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hne y (hWlead y hy))).mpr
      (by simpa only [Polynomial.IsRoot.def, Polynomial.eval_map] using hyroot i))
  have hJcard : J.card = I.card := by
    rw [Finset.card_image_of_injective _ hyinj]
    simp
  have hKcard : K.card ≤ P.natDegree := by
    exact (Multiset.toFinset_card_le _).trans (le_of_eq
      (IsAlgClosed.card_roots_map_eq_natDegree_of_leadingCoeff_ne_zero (hWlead y hy)))
  have hJKeq : J = K := Finset.eq_of_subset_of_card_le hJK (by rw [hJcard, hcard]; exact hKcard)
  intro z
  constructor
  · intro hz
    have hzK : z ∈ K := Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (hne y (hWlead y hy))).mpr
        (by simpa only [Polynomial.IsRoot.def, Polynomial.eval_map] using hz))
    rw [← hJKeq] at hzK
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hzK
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    exact hyroot i

theorem relation_evenlyCovered_of_sheets {X Y J : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace J] [DiscreteTopology J] [Finite J]
    (R : Set (X × Y)) (a : X) (W : Set X) (hW : IsOpen W) (ha : a ∈ W)
    (g : J → X → Y) (hg : ∀ j, ContinuousOn (g j) W)
    (hi : ∀ x ∈ W, Function.Injective (fun j => g j x))
    (he : ∀ x ∈ W, ∀ y, (x,y) ∈ R ↔ ∃ j, g j x = y) :
    IsEvenlyCovered (fun r : R => r.val.1) a J := by
  classical
  let p : R → X := fun r => r.val.1
  let ψ : W × J → p ⁻¹' W := fun x =>
    ⟨⟨(x.1.val,g x.2 x.1.val),(he x.1.val x.1.property _).mpr ⟨x.2,rfl⟩⟩,x.1.property⟩
  have hψc : Continuous ψ := by
    apply continuous_prod_of_discrete_right.mpr
    intro j
    exact (continuous_subtype_val.prodMk (continuousOn_iff_continuous_domRestrict.mp (hg j))).subtype_mk _ |>.subtype_mk _
  have hψinj : Function.Injective ψ := by
    intro x y hxy
    have hx : x.1 = y.1 := Subtype.ext (congrArg (fun r : p ⁻¹' W => r.val.val.1) hxy)
    have hy : g x.2 x.1.val = g y.2 y.1.val := congrArg (fun r : p ⁻¹' W => r.val.val.2) hxy
    rw [← hx] at hy
    exact Prod.ext hx (hi _ x.1.property hy)
  have hψsurj : Function.Surjective ψ := by
    intro r
    obtain ⟨j,hj⟩ := (he r.val.val.1 r.property r.val.val.2).mp r.val.property
    refine ⟨(⟨r.val.val.1,r.property⟩,j),?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl hj
  let π : p ⁻¹' W → W := fun r => ⟨r.val.val.1,r.property⟩
  have hπ : Continuous π :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have hproper : IsProperMap ψ := isProperMap_of_comp_of_t2 hψc hπ isProperMap_fst_of_compactSpace
  let H : W × J ≃ₜ p ⁻¹' W :=
    (Equiv.ofBijective ψ ⟨hψinj,hψsurj⟩).toHomeomorphOfContinuousClosed hψc hproper.isClosedMap
  refine ⟨inferInstance,W,ha,hW,hW.preimage (continuous_fst.comp continuous_subtype_val),H.symm,?_⟩
  intro r
  have h := congrArg (fun t : p ⁻¹' W => t.val.val.1) (H.apply_symm_apply r)
  exact h

theorem polynomial_root_covering {X : Type*}
    [TopologicalSpace X] [T2Space X]
    (P : Polynomial (ℂ[X])) (A : X → ℂ)
    (hA : Continuous A) (hlead : ∀ x, Polynomial.evalRingHom (A x) P.leadingCoeff ≠ 0)
    (hsep : ∀ x, (P.map (Polynomial.evalRingHom (A x))).Separable) :
    IsCoveringMap (fun r : {r : X × ℂ | Polynomial.eval₂ (Polynomial.evalRingHom (A r.1)) r.2 P = 0} =>
      r.val.1) := by
  intro x
  obtain ⟨J,g,W,_,hWo,hxW,hg,_,hge⟩ := polynomial_analytic_sheets_nonmonic P (A x) (hlead x) (hsep x)
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := J)
  refine relation_evenlyCovered_of_sheets _ x (A ⁻¹' W) (hWo.preimage hA) hxW
    (fun j y => g j (A y)) ?_ ?_ ?_
  · intro j
    exact (hg j).continuousOn.comp hA.continuousOn (fun _ h => h)
  · intro y hy
    exact (hge (A y) hy).1
  · intro y hy z
    exact (hge (A y) hy).2 z


end OMA.Douady
end

noncomputable section
namespace OMA.Douady
open OAI.NumberTheory.Transcendence.Curves Set Filter Topology Polynomial
open scoped Classical
open OMA.S_mo_206362
abbrev K := RationalFunctions
abbrev L := AlgebraicClosure K

theorem germ_eval {ι k : Type} [Field k] (u : Ultrafilter ι)
    {R : Type} [CommRing R] (e : ι → R →+* k)
    (v : R →+* Germ (u : Filter ι) k) (hv : ∀ r, v r = ↑(fun i => e i r))
    (p : R[X]) (a : ι → k) :
    p.eval₂ v (↑a) = ↑(fun i => p.eval₂ (e i) (a i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval₂_add,hp,hq]; rfl
  | monomial n r =>
    simp only [eval₂_monomial,hv]
    rfl

theorem algClosedGerm {ι k : Type} [Field k] [IsAlgClosed k] (u : Ultrafilter ι) :
    IsAlgClosed (Germ (u : Filter ι) k) := by
  let v : (ι → k) →+* Germ (u : Filter ι) k := Germ.coeRingHom _
  apply IsAlgClosed.of_exists_root
  intro p hm hir
  have sur : Function.Surjective v := fun b => Germ.inductionOn b fun f => ⟨f,rfl⟩
  obtain ⟨q,rfl⟩ := Polynomial.map_surjective v sur p
  let n := (q.map v).natDegree
  have hn : n ≠ 0 := (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hir)).ne'
  have hl : (↑(q.coeff n) : Germ (u : Filter ι) k) = 1 := by
    change v _ = _
    rw [← coeff_map]; exact hm
  let e (i : ι) := Pi.evalRingHom (fun _ : ι => k) i
  have ex (i) (hi : q.coeff n i = 1) : ∃ z : k, q.eval₂ (e i) z = 0 := by
    have hd : (q.map (e i)).degree ≠ 0 := by
      intro h
      have hh := coeff_eq_zero_of_degree_lt (p := q.map (e i)) (n := n)
        (by rw [h]; exact_mod_cast Nat.pos_of_ne_zero hn)
      rw [coeff_map] at hh
      exact one_ne_zero (hi.symm.trans hh)
    simpa only [IsRoot.def,eval_map] using IsAlgClosed.exists_root (q.map (e i)) hd
  choose! a ha using ex
  refine ⟨↑a, ?_⟩
  rw [eval_map, germ_eval u e v (fun _ => rfl)]
  exact Germ.coe_eq.mpr ((Germ.coe_eq.mp hl).mono fun i hi => ha i hi)

def nearZero := Ultrafilter.of (𝓝[≠] (0 : ℂ))
def large := Ultrafilter.of (atTop : Filter Index)
abbrev W := Germ (nearZero : Filter ℂ) ℂ
abbrev D := Germ (large : Filter Index) W

lemma big (B : Index) : ∀ᶠ A in (large : Filter Index), B ⊆ A :=
  (eventually_ge_atTop B).filter_mono (Ultrafilter.of_le _)

def localVal (x : ℂ) (f : ℂ → ℂ) : W := ↑(fun t => f (x+t))

lemma near (x : ℂ) : Tendsto (fun t => x + t) (nearZero : Filter ℂ) (𝓝[≠] x) := by
  apply Tendsto.mono_left _ (Ultrafilter.of_le _)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · have h : Tendsto (fun t : ℂ => x + t) (𝓝[≠] 0) (𝓝 (x+0)) :=
      (continuous_const.add continuous_id).continuousAt.continuousWithinAt
    simpa only [add_zero] using h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using ht

lemma localVal_congr {x : ℂ} {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 x] g) :
    localVal x f = localVal x g :=
  Germ.coe_eq.mpr ((near x).eventually (h.filter_mono nhdsWithin_le_nhds))

lemma localVal_eq {x : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (h : localVal x f = localVal x g) : f =ᶠ[𝓝 x] g := by
  apply (hf.frequently_eq_iff_eventually_eq hg).mp
  intro he
  obtain ⟨t,ht,ht'⟩ := ((near x).eventually he |>.and (Germ.coe_eq.mp h)).exists
  exact ht ht'

def polyAt (x : ℂ) : ℂ[X] →+* W where
  toFun p := localVal x (fun t => p.eval t)
  map_one' := Germ.coe_eq.mpr (.of_forall fun _ => eval_one)
  map_zero' := Germ.coe_eq.mpr (.of_forall fun _ => eval_zero)
  map_mul' _ _ := Germ.coe_eq.mpr (.of_forall fun _ => eval_mul)
  map_add' _ _ := Germ.coe_eq.mpr (.of_forall fun _ => eval_add)

def pol : ℂ[X] →+* D where
  toFun p := ↑(fun A : Index => polyAt (pt A).val p)
  map_one' := Germ.coe_eq.mpr (.of_forall fun _ => map_one _)
  map_zero' := Germ.coe_eq.mpr (.of_forall fun _ => map_zero _)
  map_mul' _ _ := Germ.coe_eq.mpr (.of_forall fun _ => map_mul _ _ _)
  map_add' _ _ := Germ.coe_eq.mpr (.of_forall fun _ => map_add _ _ _)

lemma pol_inj : Function.Injective pol := by
  intro p q h
  obtain ⟨A,hA⟩ := (Germ.coe_eq.mp h).exists
  have f := AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p
  have g := AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) q
  have e := localVal_eq (f (pt A).val trivial) (g _ trivial) hA
  exact Polynomial.funext (congrFun (f.eq_of_eventuallyEq g e))

instance algD : Algebra K D := (IsFractionRing.lift (K := K) pol_inj).toAlgebra

lemma algD_pol (p : ℂ[X]) : algebraMap K D (algebraMap ℂ[X] K p) = pol p :=
  IsFractionRing.lift_algebraMap pol_inj p

def iso : L ≃ₐ[K] algebraicClosure K D := by
  letI : IsAlgClosed W := algClosedGerm nearZero
  letI : IsAlgClosed D := algClosedGerm large
  exact IsAlgClosure.equiv K L _
def emb : L →ₐ[K] D := (algebraicClosure K D).val.comp iso.toAlgHom
lemma emb_range {a : D} (h : IsAlgebraic K a) : ∃ y, emb y = a := by
  obtain ⟨y,hy⟩ := iso.surjective ⟨a,mem_algebraicClosure_iff.mpr h⟩
  exact ⟨y,congrArg Subtype.val hy⟩

end OMA.Douady
end

noncomputable section
namespace OMA.Douady
open OAI.NumberTheory.Transcendence.Curves Set Filter Topology Polynomial
open scoped Classical
variable {A B : Index} {x y : U A}

abbrev Fn (x : U A) := ∀ y : U A, πpath x y → ℂ

def branch (f : Fn x) (p : πpath x y) (z : ℂ) := f _ (p.trans (direct y (toU A z)))
def Hol (f : Fn x) : Prop := ∀ ⦃y⦄ (p : πpath x y), AnalyticAt ℂ (branch f p) y.val
def ev (f : Fn x) (p : πpath x y) := localVal y.val (branch f p)

lemma branch_self (f : Fn x) (p : πpath x y) : branch f p y = f _ p := by
  unfold branch; rw [toU_coe,direct_refl,Path.Homotopic.Quotient.trans_refl]

lemma bshift {z : U A} (f : Fn x) (p : πpath x y)
    (h : segment ℝ y.val z.val ⊆ U A) :
    branch f (p.trans (direct y z)) =ᶠ[𝓝 z.val] branch f p := by
  filter_upwards [(tendsto_toU z).eventually (eventually_direct_trans h)] with w hw
  simp only [branch,Path.Homotopic.Quotient.trans_assoc,hw]

lemma ev_propagate {f g : Fn x} (hf : Hol f) (hg : Hol g)
    (h : ev f (.refl x) = ev g (.refl x)) (p : πpath x y) : ev f p = ev g p := by
  have move : ∀ a b (r : πpath a b), ∀ q : πpath x a, ev f q = ev g q →
      ev f (q.trans r) = ev g (q.trans r) := by
    apply path_induction
    · intro a b c r s hr hs q he
      rw [← Path.Homotopic.Quotient.trans_assoc]
      exact hs _ (hr _ he)
    · intro a
      obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp (isOpen_U A) _ a.prop
      let V := Metric.ball a.val ε
      have co : Convex ℝ V := convex_ball _ _
      refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)), ?_⟩
      intro b c r hr q he
      have hb : b.val ∈ V := hr r.source_mem_range
      have hc : c.val ∈ V := hr r.target_mem_range
      rw [eq_direct co hs (p := r) (fun t => hr (mem_range_self _))]
      have an {u : Fn x} (hu : Hol u) : AnalyticOnNhd ℂ (branch u q) V := by
        intro w hw
        let z : U A := ⟨w,hs hw⟩
        exact (hu (q.trans (direct b z))).congr (bshift u q ((co.segment_subset hb hw).trans hs))
      have eq := (an hf).eqOn_of_preconnected_of_eventuallyEq (an hg) co.isPreconnected hb
        (localVal_eq (hf q) (hg q) he)
      have seg := (co.segment_subset hb hc).trans hs
      exact localVal_congr ((bshift f q seg).trans
        ((eq.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hc)).trans (bshift g q seg).symm))
  simpa using move x y p (.refl x) h

def pull (h : B ⊆ A) {x : U A} (f : Fn (inc h x)) : Fn x :=
  fun _ p => f _ (p.map (inc h))

lemma pull_branch (h : B ⊆ A) (f : Fn (inc h x)) (p : πpath x y) :
    branch (pull h f) p =ᶠ[𝓝 y.val] branch f (p.map (inc h)) := by
  filter_upwards [(tendsto_toU y).eventually (eventually_segment_subset_U y),
    (isOpen_U A).eventually_mem y.prop] with z hz hz'
  have e : inc h (toU A z) = toU B z := by
    rw [toU_of_mem hz', toU_of_mem (subU h hz')]; rfl
  have e' : (direct y (toU A z)).map (inc h) = direct (inc h y) (inc h (toU A z)) :=
    direct_inclusion (subU h) hz
  simp only [branch,pull,πpath.map_trans,e']
  rw [e]

lemma pull_hol (h : B ⊆ A) {f : Fn (inc h x)} (hf : Hol f) : Hol (pull h f) :=
  fun _ p => (hf (p.map (inc h))).congr (pull_branch h f p).symm

lemma pull_ev (h : B ⊆ A) (f : Fn (inc h x)) (p : πpath x y) :
    ev (pull h f) p = ev f (p.map (inc h)) :=
  localVal_congr (pull_branch h f p)

def Rel (x : U A) (p : πpath x x) (a b : W) : Prop :=
  ∃ f : Fn x, Hol f ∧ ev f (.refl x) = a ∧ ev f p = b

lemma Rel.unique {p : πpath x x} {a b c : W} (h : Rel x p a b) (h' : Rel x p a c) : b = c := by
  obtain ⟨f,hf,rfl,rfl⟩ := h
  obtain ⟨g,hg,e,rfl⟩ := h'
  exact ev_propagate hf hg e.symm p

def Move (z : ℂ) (a b : D) : Prop :=
  ∃ f g : Index → W, (↑f : D) = a ∧ (↑g : D) = b ∧
    ∀ᶠ A in (large : Filter Index), Rel (pt A) (loop A z) (f A) (g A)

theorem move_iff {a b : Index → W} {z : ℂ} : Move z (↑a) (↑b) ↔
    ∀ᶠ A in (large : Filter Index), Rel (pt A) (loop A z) (a A) (b A) := by
  refine ⟨?_, fun h => ⟨_,_,rfl,rfl,h⟩⟩
  rintro ⟨f,g,hf,hg,h⟩
  filter_upwards [Germ.coe_eq.mp hf,Germ.coe_eq.mp hg,h] with i e e' hi
  rwa [← e,← e']

variable {z : ℂ} {a b c d : D}

lemma Move.unique (h : Move z a b) (h' : Move z a c) : b = c := by
  obtain ⟨f,g,rfl,rfl,h⟩ := h
  obtain ⟨u,v,e,rfl,h'⟩ := h'
  apply Germ.coe_eq.mpr
  filter_upwards [Germ.coe_eq.mp e,h,h'] with i e hi hi'
  rw [e] at hi'
  exact hi.unique hi'

lemma Move.add (h : Move z a b) (h' : Move z c d) : Move z (a+c) (b+d) := by
  obtain ⟨f,g,rfl,rfl,h⟩ := h
  obtain ⟨u,v,rfl,rfl,h'⟩ := h'
  refine ⟨f+u,g+v,rfl,rfl,?_⟩
  filter_upwards [h,h'] with i hi hi'
  obtain ⟨l,hl,hl₁,hl₂⟩ := hi
  obtain ⟨m,hm,hm₁,hm₂⟩ := hi'
  refine ⟨l+m,fun _ p => (hl p).add (hm p),?_,?_⟩
  · rw [Pi.add_apply,← hl₁,← hm₁]; rfl
  · rw [Pi.add_apply,← hl₂,← hm₂]; rfl

lemma Move.mul (h : Move z a b) (h' : Move z c d) : Move z (a*c) (b*d) := by
  obtain ⟨f,g,rfl,rfl,h⟩ := h
  obtain ⟨u,v,rfl,rfl,h'⟩ := h'
  refine ⟨f*u,g*v,rfl,rfl,?_⟩
  filter_upwards [h,h'] with i hi hi'
  obtain ⟨l,hl,hl₁,hl₂⟩ := hi
  obtain ⟨m,hm,hm₁,hm₂⟩ := hi'
  refine ⟨l*m,fun _ p => (hl p).mul (hm p),?_,?_⟩
  · rw [Pi.mul_apply,← hl₁,← hm₁]; rfl
  · rw [Pi.mul_apply,← hl₂,← hm₂]; rfl

end OMA.Douady
end

noncomputable section
namespace OMA.Douady
open OAI.NumberTheory.Transcendence.Curves Set Filter Topology Polynomial
open scoped Classical
variable {A B : Index} {x y : U A} {P : Polynomial ℂ[X]}

abbrev GoodPoly (A : Index) (P : Polynomial ℂ[X]) :=
  ∀ x : U A, (P.map (evalRingHom x.val)).Separable

lemma goodPoly_exists (hm : P.Monic) (hs : (P.map (algebraMap ℂ[X] K)).Separable) :
    ∃ A, GoodPoly A P := by
  let r := P.resultant P.derivative
  have e {k : Type} [Field k] [CharZero k] (f : ℂ[X] →+* k) :
      (P.map f).resultant (P.map f).derivative = f r := by
    unfold r
    rw [← resultant_map_map]
    simp only [natDegree_derivative, hm.natDegree_map]
    rw [derivative_map]
  have hr : r ≠ 0 := by
    intro h
    apply resultant_ne_zero _ _ hs
    rw [e,h,map_zero]
  refine ⟨r.roots.toFinset,fun x => ?_⟩
  apply (isUnit_resultant_iff_isCoprime (hm.map _)).mp
  rw [e, isUnit_iff_ne_zero]
  exact fun h => x.prop (Multiset.mem_toFinset.mpr ((mem_roots hr).mpr h))

def graph (P : Polynomial ℂ[X]) (A : Index) : Set (U A × ℂ) :=
  {r | P.eval₂ (evalRingHom r.1.val) r.2 = 0}

def proj (P : Polynomial ℂ[X]) (A : Index) (r : graph P A) : U A := r.val.1

lemma cov (hm : P.Monic) (hs : GoodPoly A P) : IsCoveringMap (proj P A) := by
  intro x
  obtain ⟨J,g,V,_,ho,hx,hg,_,he⟩ :=
    polynomial_analytic_sheets_nonmonic P x.val (by simp [hm.leadingCoeff]) (hs x)
  let : TopologicalSpace J := ⊥
  let : DiscreteTopology J := ⟨rfl⟩
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := J)
  refine relation_evenlyCovered_of_sheets (graph P A) x (Subtype.val ⁻¹' V)
    (ho.preimage continuous_subtype_val) hx (fun j y => g j y.val) ?_ ?_ ?_
  · intro j
    exact (hg j).continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)
  · exact fun y hy => (he y.val hy).1
  · exact fun y hy => (he y.val hy).2

abbrev Sheet (P : Polynomial ℂ[X]) (x : U A) := (proj P A) ⁻¹' {x}

def val {x : U A} (i : Sheet P x) := i.val.val.2

lemma is_root {i : Sheet P x} : P.eval₂ (evalRingHom x.val) (val i) = 0 := by
  rcases i with ⟨⟨⟨y,t⟩,h⟩,he⟩
  change y = x at he
  subst y
  exact h

lemma sheet_ext {i j : Sheet P x} (h : val i = val j) : i = j :=
  Subtype.ext (Subtype.ext (Prod.ext (i.prop.trans j.prop.symm) h))

def orbit (c : IsCoveringMap (proj P A)) (i : Sheet P x) : Fn x :=
  fun _ p => val (c.monodromy p i)

lemma local_sheet (c : IsCoveringMap (proj P A)) (i : Sheet P x)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g x.val) (hi : g x.val = val i)
    (he : ∀ᶠ z in 𝓝 x.val, P.eval₂ (evalRingHom z) (g z) = 0) :
    branch (orbit c i) (.refl x) =ᶠ[𝓝 x.val] g := by
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp
    (he.and (hg.eventually_analyticAt.and ((isOpen_U A).eventually_mem x.prop)))
  let V := Metric.ball x.val ε
  have hx : x.val ∈ V := Metric.mem_ball_self hε
  have su : V ⊆ U A := fun _ h => (hs h).2.2
  have co : Convex ℝ V := convex_ball ..
  let j : C(V,U A) := .inclusion su
  let l : V → graph P A := fun z => ⟨(j z,g z), (hs z.prop).1⟩
  have hc : Continuous l := by
    have cg : ContinuousOn g V := fun z hz => (hs hz).2.1.continuousAt.continuousWithinAt
    exact (j.continuous.prodMk (continuousOn_iff_continuous_domRestrict.mp cg)).subtype_mk _
  let u : V := ⟨x.val,hx⟩
  have hl : (⟨l u,rfl⟩ : Sheet P x) = i := sheet_ext hi
  filter_upwards [Metric.ball_mem_nhds x.val hε] with z hz
  let v : V := ⟨z,hz⟩
  let p := segPath u v (co.segment_subset hx hz)
  have m : c.monodromy (p.map j) (⟨l u,rfl⟩ : Sheet P (j u)) = ⟨l v,rfl⟩ :=
    c.monodromy_eq_of_map_eq (p.map ⟨l,hc⟩) rfl
  have mp : p.map j = direct x (j v) := map_inclusion_eq_direct co su _
  unfold branch orbit
  rw [toU_of_mem (su hz),Path.Homotopic.Quotient.refl_trans,← hl]
  exact (congrArg (fun q => val (c.monodromy q (⟨l u,rfl⟩ : Sheet P x))) mp.symm).trans
    (congrArg val m)

lemma orbit_hol (c : IsCoveringMap (proj P A)) (hs : GoodPoly A P)
    (i : Sheet P x) : Hol (orbit c i) := by
  intro y p
  let j := c.monodromy p i
  have h := is_root (i := j)
  have hd : P.derivative.eval₂ (evalRingHom y.val) (val j) ≠ 0 := by
    simpa only [eval₂_id, eval₂_at_apply, derivative_map,eval_map] using
      (hs y).eval₂_derivative_ne_zero (RingHom.id ℂ) (x := val j)
        (by simpa only [eval₂_id,eval₂_at_apply,eval_map] using h)
  obtain ⟨g,hg,hv,he⟩ := polynomial_analytic_root P y.val (val j) h hd
  apply hg.congr
  filter_upwards [(local_sheet c j hg hv he).symm] with t ht
  unfold branch orbit at ht ⊢
  rw [Path.Homotopic.Quotient.refl_trans] at ht
  rw [c.monodromy_trans_apply]
  exact ht

lemma exists_sheet (hm : P.Monic) (hs : GoodPoly A P) (c : IsCoveringMap (proj P A))
    (x : U A) (a : W) (ha : P.eval₂ (polyAt x.val) a = 0) :
    ∃ i : Sheet P x, ev (orbit c i) (.refl x) = a := by
  obtain ⟨J,g,V,_,ho,hx,hg,hv,he⟩ :=
    polynomial_analytic_sheets_nonmonic P x.val (by simp [hm.leadingCoeff]) (hs x)
  induction a using Germ.inductionOn with
  | _ a =>
    rw [germ_eval nearZero (fun t => evalRingHom (x.val+t)) (polyAt x.val) (fun _ => rfl)] at ha
    have hV := (near x.val).eventually ((ho.eventually_mem hx).filter_mono nhdsWithin_le_nhds)
    have H : ∀ᶠ t in (nearZero : Filter ℂ), ∃ j, g j (x.val+t) = a t := by
      filter_upwards [hV,Germ.coe_eq.mp ha] with t ht hu
      exact ((he _ ht).2 _).mp hu
    obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp H
    have gr (z) (hz : z ∈ V) : P.eval₂ (evalRingHom z) (g j z) = 0 :=
      ((he z hz).2 _).mpr ⟨j,rfl⟩
    let i : Sheet P x := ⟨⟨(x,g j x.val),gr _ hx⟩,rfl⟩
    exact ⟨i,(localVal_congr (local_sheet c i (hg j _ hx) rfl
      ((ho.eventually_mem hx).mono gr))).trans (Germ.coe_eq.mpr hj)⟩

end OMA.Douady
end

noncomputable section
namespace OMA.Douady
open OAI.NumberTheory.Transcendence.Curves Set Filter Topology Polynomial
open OMA.S_mo_206362
open scoped Classical
variable {A B : Index} {P : Polynomial ℂ[X]} {z : ℂ}

lemma single_valued {f : ℂ → ℂ} (hf : ∀ x ∈ U B, AnalyticAt ℂ f x) :
    Move z (↑(fun A => localVal (pt A).val f)) (↑(fun A => localVal (pt A).val f)) := by
  apply move_iff.mpr
  filter_upwards [big B] with A h
  let g : Fn (pt A) := fun y _ => f y.val
  have e {y} (p : πpath (pt A) y) : branch g p =ᶠ[𝓝 y.val] f :=
    (eventually_coe_toU y).mono fun _ hw => congrArg f hw
  exact ⟨g,fun y p => (hf _ (subU h y.prop)).congr (e p).symm,
    localVal_congr (e _),localVal_congr (e _)⟩

lemma move_pol (p : ℂ[X]) : Move z (pol p) (pol p) :=
  single_valued (B := ∅) (f := fun t => p.eval t) fun x _ =>
    AnalyticOnNhd.eval_polynomial p x trivial

lemma move_inv (p : ℂ[X]) (hp : p ≠ 0) : Move z (pol p)⁻¹ (pol p)⁻¹ := by
  exact single_valued (B := p.roots.toFinset) (f := fun t => (p.eval t)⁻¹) fun x hx =>
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p x trivial).inv
      (fun h => hx (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h)))

lemma move_K (k : K) : Move z (algebraMap K D k) (algebraMap K D k) := by
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective ℂ[X] k
  rw [map_div₀,algD_pol,algD_pol,div_eq_mul_inv]
  exact (move_pol p).mul (move_inv q (nonZeroDivisors.ne_zero hq))

lemma eval_pol (a : D) (p : Polynomial ℂ[X]) :
    aeval a (p.map (algebraMap ℂ[X] K)) = p.eval₂ pol a := by
  have he : (algebraMap K D).comp (algebraMap ℂ[X] K) = pol := RingHom.ext algD_pol
  rw [aeval_def,eval₂_map,he]

lemma integral_rep {a : L} (ha : IsIntegral ℂ[X] a) :
    ∃ (P : Polynomial ℂ[X]) (B : Index) (w : Index → W),
      P = minpoly ℂ[X] a ∧ P.Monic ∧ GoodPoly B P ∧ (↑w : D) = emb a ∧
      ∀ᶠ A in (large : Filter Index), P.eval₂ (polyAt (pt A).val) (w A) = 0 := by
  let P := minpoly ℂ[X] a
  have hm : P.Monic := minpoly.monic ha
  have hP : minpoly K a = P.map (algebraMap ℂ[X] K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K ha
  have hs : (P.map (algebraMap ℂ[X] K)).Separable := by
    rw [← hP]; exact (minpoly.irreducible (Algebra.IsIntegral.isIntegral a)).separable
  obtain ⟨B,hB⟩ := goodPoly_exists hm hs
  have hr : P.eval₂ pol (emb a) = 0 := by
    rw [← eval_pol,← hP,aeval_algHom_apply,minpoly.aeval,map_zero]
  obtain ⟨w,hw⟩ : ∃ w : Index → W, (↑w : D) = emb a :=
    Germ.inductionOn (emb a) (p := fun b => ∃ w : Index → W, (↑w : D) = b) fun w => ⟨w,rfl⟩
  rw [← hw,germ_eval large (fun A => polyAt (pt A).val) pol (fun _ => rfl)] at hr
  exact ⟨P,B,w,rfl,hm,hB,hw,Germ.coe_eq.mp hr⟩

lemma move_integral {a : L} (ha : IsIntegral ℂ[X] a) : ∃ b, Move z (emb a) b := by
  obtain ⟨P,B,w,_,hm,hs,hw,he⟩ := integral_rep ha
  have ex (A : Index) (h : B ⊆ A) (e : P.eval₂ (polyAt (pt A).val) (w A) = 0) :
      ∃ b, Rel (pt A) (loop A z) (w A) b := by
    have hs' : GoodPoly A P := fun x => hs (inc h x)
    let c := cov hm hs'
    obtain ⟨i,hi⟩ := exists_sheet hm hs' c (pt A) (w A) e
    exact ⟨_,orbit c i,orbit_hol c hs' i,hi,rfl⟩
  choose! b hb using ex
  exact ⟨↑b,w,b,hw,rfl, ((big B).and he).mono fun A h => hb A h.1 h.2⟩

lemma multiple (a : L) : ∃ p : ℂ[X], p ≠ 0 ∧ IsIntegral ℂ[X] (algebraMap ℂ[X] L p * a) := by
  have : Algebra.IsAlgebraic ℂ[X] L := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic K L)
  simpa only [Algebra.smul_def] using
    (Algebra.IsAlgebraic.isAlgebraic (R := ℂ[X]) a).exists_integral_multiple

lemma emb_pol (p : ℂ[X]) : emb (algebraMap ℂ[X] L p) = pol p := by
  rw [IsScalarTower.algebraMap_apply ℂ[X] K L,emb.commutes,algD_pol]

lemma move_total (a : L) : ∃ b, Move z (emb a) b := by
  obtain ⟨p,hp,hi⟩ := multiple a
  obtain ⟨b,hb⟩ := move_integral (z := z) hi
  rw [map_mul,emb_pol] at hb
  have h := (move_inv p hp).mul hb
  rw [inv_mul_cancel_left₀ ((map_ne_zero_iff pol pol_inj).mpr hp)] at h
  exact ⟨_,h⟩

def transEmb (z : ℂ) : L →ₐ[K] D where
  toFun a := (move_total (z := z) a).choose
  map_zero' := (move_total _).choose_spec.unique (by
    rw [map_zero,← map_zero pol]; exact move_pol _)
  map_one' := (move_total _).choose_spec.unique (by
    rw [map_one,← map_one pol]; exact move_pol _)
  map_add' a b := (move_total _).choose_spec.unique (by
    rw [map_add];exact (move_total _).choose_spec.add (move_total _).choose_spec)
  map_mul' a b := (move_total _).choose_spec.unique (by
    rw [map_mul];exact (move_total _).choose_spec.mul (move_total _).choose_spec)
  commutes' k := (move_total _).choose_spec.unique (by rw [emb.commutes];exact move_K k)

def autHom (z : ℂ) : L →ₐ[K] L :=
  iso.symm.toAlgHom.comp ((transEmb z).codRestrict (algebraicClosure K D).toSubalgebra
    fun a => mem_algebraicClosure_iff'.mpr ((Algebra.IsIntegral.isIntegral a).map (transEmb z)))

def gen (z : ℂ) : GaloisGroup :=
  AlgEquiv.ofBijective (autHom z) ((Algebra.IsAlgebraic.algHom_bijective₂ (autHom z) (AlgHom.id K L)).1)

lemma move_gen (z : ℂ) (a : L) : Move z (emb a) (emb (gen z a)) := by
  have e : emb (gen z a) = transEmb z a := by
    unfold emb
    change (iso (iso.symm _)).val = _
    rw [iso.apply_symm_apply];rfl
  rw [e]
  exact (move_total _).choose_spec

lemma eventually_fixed (a : L) : ∀ᶠ z in cofinite, gen z a = a := by
  obtain ⟨p,hp,hi⟩ := multiple a
  let b := algebraMap ℂ[X] L p * a
  obtain ⟨P,B,w,_,hm,hs,hw,he⟩ := integral_rep hi
  filter_upwards [B.finite_toSet.compl_mem_cofinite] with z hz
  have hfix : Move z (emb b) (emb b) := by
    change (↑w : D) = emb b at hw
    rw [← hw, move_iff]
    filter_upwards [big B,he] with A h e
    let c := cov hm hs
    obtain ⟨i,hi⟩ := exists_sheet hm hs c (inc h (pt A)) (w A) e
    refine ⟨pull h (orbit c i),pull_hol h (orbit_hol c hs i),?_,?_⟩
    · rw [pull_ev,πpath.map_refl,hi]
    · rw [pull_ev,loop_eq,dif_neg (show z ∉ B from hz),hi]
  have eq := emb.injective ((move_gen z b).unique hfix)
  apply emb.injective
  apply mul_left_cancel₀ ((map_ne_zero_iff pol pol_inj).mpr hp)
  apply_fun emb at eq
  simp only [b,map_mul,IsScalarTower.algebraMap_apply ℂ[X] K L,AlgEquiv.commutes,
    emb.commutes,algD_pol] at eq
  exact eq

end OMA.Douady
end

noncomputable section
namespace OMA.Douady
open OAI.NumberTheory.Transcendence.Curves Kernel Set Filter Topology Polynomial
open scoped Classical
variable {B : Index}

lemma poly_of_bound {f : U B → ℂ} (an : ∀ y : U B, AnalyticAt ℂ (f ∘ toU B) y.val)
    {C : ℝ} {n : ℕ} (bound : ∀ y : U B, ‖f y‖ ≤ C * (1+‖y.val‖)^n) :
    ∃ p : ℂ[X], ∀ y : U B, f y = p.eval y.val := by
  let g := f ∘ toU B
  let M (z : ℂ) := C * (1+‖z‖)^n
  have hc : Continuous M := by unfold M; fun_prop
  have away (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, w ∈ U B := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((isOpen_U (B.erase z)).mem_nhds (show z ∈ U (B.erase z) by simp))] with w hw he
    exact fun h => he (Finset.mem_erase.mpr ⟨hw,h⟩)
  have hb (w) (h : w ∈ U B) : ‖g w‖ ≤ M w := by
    simpa only [g,Function.comp_apply,toU_of_mem h] using bound ⟨w,h⟩
  let F (z : ℂ) := limUnder (𝓝[≠] z) g
  have eq (z) (h : z ∈ U B) : F z = g z :=
    (an ⟨z,h⟩).continuousAt.continuousWithinAt.tendsto.limUnder_eq
  have hdiff (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ g w :=
    (away z).mono fun w hw => (an ⟨w,hw⟩).differentiableAt
  have lim (z : ℂ) : Tendsto g (𝓝[≠] z) (𝓝 (F z)) := by
    apply Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under (hdiff z)
    refine ⟨M z + 1 + ‖g z‖, eventually_map.mpr ?_⟩
    filter_upwards [away z, mem_nhdsWithin_of_mem_nhds (hc.continuousAt
      (gt_mem_nhds (show M z < M z + 1 by linarith)))] with w hw hm
    exact norm_sub_le_of_le ((hb w hw).trans (le_of_lt hm)) le_rfl
  have df : Differentiable ℂ F := by
    intro z
    apply AnalyticAt.differentiableAt
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousAt_iff_punctured_nhds.mpr ((lim z).congr' ((away z).mono
        fun w hw => (eq w hw).symm)))
    filter_upwards [away z,hdiff z] with w hw hd
    exact hd.congr_of_eventuallyEq (((isOpen_U B).eventually_mem hw).mono eq)
  have hF : Poly n F := Poly.of_growth df (C := C) fun z =>
    le_of_tendsto_of_tendsto (lim z).norm (hc.continuousAt.continuousWithinAt.tendsto)
      ((away z).mono hb)
  obtain ⟨p,_,hp⟩ := Poly.iff_eval.mp hF
  exact ⟨p,fun y => by simpa [eq y.val y.prop,g] using hp y.val⟩

lemma root_poly {P : Polynomial ℂ[X]} (hm : P.Monic) {f : U B → ℂ}
    (an : ∀ y : U B, AnalyticAt ℂ (f ∘ toU B) y.val)
    (root : ∀ y : U B, P.eval₂ (evalRingHom y.val) (f y) = 0) :
    ∃ p : ℂ[X], ∀ y : U B, f y = p.eval y.val := by
  let S := Finset.range P.natDegree
  let n := S.sup fun i => (P.coeff i).natDegree
  have g (i : ℕ) (hi : i ∈ S) : ∃ C : ℝ, ∀ z : ℂ, ‖(P.coeff i).eval z‖ ≤ C * (1+‖z‖)^n :=
    (Poly.eval (P.coeff i) (Finset.le_sup (f := fun j => (P.coeff j).natDegree) hi)).growth
  choose! c hc using g
  refine poly_of_bound an (n := n) (C := (∑ i ∈ S, c i) + 1) fun y => ?_
  have he : (P.map (evalRingHom y.val)).IsRoot (f y) := by
    rw [IsRoot.def,eval_map]; exact root y
  have h := monic_root_norm_lt_coeff_sum (hm.map _) he
  rw [hm.natDegree_map] at h
  simp only [coeff_map,coe_evalRingHom] at h
  have h' : ‖f y‖ < (∑ j ∈ S, ‖(P.coeff j).eval y.val‖) + 1 := by
    simpa only [NNReal.coe_add,NNReal.coe_sum,NNReal.coe_one,coe_nnnorm] using (NNReal.coe_lt_coe.mpr h)
  rw [add_mul,Finset.sum_mul,one_mul]
  exact h'.le.trans (add_le_add (Finset.sum_le_sum fun i hi => hc i hi _)
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))))

lemma eval_at_poly {P : Polynomial ℂ[X]} (p : ℂ[X])
    (root : ∀ y : U B, P.eval₂ (evalRingHom y.val) (p.eval y.val) = 0) :
    aeval (algebraMap ℂ[X] K p) (P.map (algebraMap ℂ[X] K)) = 0 := by
  have h : P.eval p = 0 := by
    apply eq_of_infinite_eval_eq
    apply (show (U B).Infinite from B.finite_toSet.infinite_compl).mono
    intro y hy
    change eval y _ = eval y _
    rw [eval_zero]
    exact (eval₂_hom (p := P) (evalRingHom y) p).symm.trans (root ⟨y,hy⟩)
  rw [aeval_def, Algebra.algebraMap_self,eval₂_id,eval_map,eval₂_hom,h,map_zero]

lemma fixed_sheet {P : Polynomial ℂ[X]} (hm : P.Monic) (hs : GoodPoly B P)
    (c : IsCoveringMap (proj P B)) {x : U B} (i : Sheet P x)
    (h : ∀ p : πpath x x, c.monodromy p i = i) :
    ∃ p : ℂ[X], aeval (algebraMap ℂ[X] K p) (P.map (algebraMap ℂ[X] K)) = 0 := by
  let f (y : U B) := orbit c i y (direct x y)
  have unique (y : U B) (q : πpath x y) : f y = orbit c i y q := by
    have e := congrArg (c.monodromy q) (h ((direct x y).trans q.symm))
    rw [← c.monodromy_trans_apply,Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.trans_refl] at e
    exact congrArg val e
  have an (y : U B) : AnalyticAt ℂ (f ∘ toU B) y.val :=
    (orbit_hol c hs i (direct x y)).congr (.of_forall fun _ => (unique _ _).symm)
  have hr (y : U B) : P.eval₂ (evalRingHom y.val) (f y) = 0 :=
    is_root (i := c.monodromy (direct x y) i)
  obtain ⟨p,hp⟩ := root_poly hm an hr
  exact ⟨p,eval_at_poly (B := B) p fun y => (hp y) ▸ hr y⟩

end OMA.Douady
end

noncomputable section
namespace OMA.Douady
open OAI.NumberTheory.Transcendence.Curves Set Filter Topology Polynomial
open OMA.S_mo_206362
open scoped Classical

lemma generated {X : Type} [TopologicalSpace X] {ι : Type} (b : PathBasis X ι)
    (x : X) (S : Subgroup (FundamentalGroup X x)) (h : ∀ j, b.gen x j ∈ S) :
    ∀ p : πpath x x, p ∈ S := by
  have ht : ⊤ ≤ S.comap (b.loops x).symm.toMonoidHom := by
    rw [← FreeGroup.closure_range_of,Subgroup.closure_le]
    rintro _ ⟨j,rfl⟩
    exact h j
  intro p
  obtain ⟨u,hu⟩ := (b.loops x).symm.surjective p
  exact hu ▸ (show (b.loops x).symm u ∈ S from ht (Subgroup.mem_top u))

lemma fixed_integral {a : L} (ha : IsIntegral ℂ[X] a) (hf : ∀ z, gen z a = a) :
    ∃ k : K, algebraMap K L k = a := by
  obtain ⟨P,B,w,hP,hm,hs,hw,he⟩ := integral_rep ha
  have cond : ∀ᶠ A in (large : Filter Index), ∀ z : B,
      Rel (pt A) (loop A z.val) (w A) (w A) := by
    rw [eventually_all]
    intro z
    have h := move_gen z a
    rw [hf,← hw] at h
    exact move_iff.mp h
  obtain ⟨A,sub,hr,hA⟩ := ((big B).and (he.and cond)).exists
  let x := inc sub (pt A)
  let c := cov hm hs
  obtain ⟨i,hi⟩ := exists_sheet hm hs c x (w A) hr
  let b := (hasGood (restrict (cut A) sub)).choose
  have act (z : B) : c.monodromy (b.gen x z) i = i := by
    have rel : Rel (pt A) (loop A z.val) (w A) (ev (orbit c i) (b.gen x z)) := by
      refine ⟨pull sub (orbit c i),pull_hol sub (orbit_hol c hs i),?_,?_⟩
      · rw [pull_ev,πpath.map_refl];exact hi
      · rw [pull_ev,loop_eq,dif_pos z.prop]
    have e := (rel.unique (hA z)).trans hi.symm
    have hh := orbit_hol c hs i
    have hv := (localVal_eq (hh _) (hh _) e).self_of_nhds
    rw [branch_self,branch_self] at hv
    unfold orbit at hv
    rw [c.monodromy_refl] at hv
    exact sheet_ext hv
  have all : ∀ p : πpath x x, c.monodromy p i = i :=
    generated b x ((MulAction.stabilizer (Equiv.Perm (↥(Sheet P x))) i).comap
      (c.monodromyPerm x)) act
  obtain ⟨p,hp⟩ := fixed_sheet hm hs c i all
  rw [hP,← minpoly.isIntegrallyClosed_eq_field_fractions' K ha] at hp
  have hi' := Algebra.IsIntegral.isIntegral (R := K) a
  have heq := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi') hp (minpoly.monic hi')
  have heval := minpoly.aeval K a
  rw [heq,minpoly.eq_X_sub_C',map_sub,aeval_X,aeval_C,sub_eq_zero] at heval
  exact ⟨_,heval.symm⟩

lemma fixed {a : L} (hf : ∀ z, gen z a = a) : ∃ k : K, algebraMap K L k = a := by
  obtain ⟨p,hp,hi⟩ := multiple a
  obtain ⟨k,hk⟩ := fixed_integral hi (fun z => by
    rw [map_mul,hf,IsScalarTower.algebraMap_apply ℂ[X] K L,AlgEquiv.commutes])
  have hn : algebraMap ℂ[X] L p ≠ 0 := fun h =>
    (map_ne_zero_iff pol pol_inj).mpr hp (by rw [← emb_pol,h,map_zero])
  refine ⟨k / algebraMap ℂ[X] K p,?_⟩
  rw [map_div₀,← IsScalarTower.algebraMap_apply ℂ[X] K L,div_eq_iff hn,hk,mul_comm]

def generatedGroup := Subgroup.closure (range gen)

lemma dense : generatedGroup.topologicalClosure = ⊤ := by
  let H : ClosedSubgroup GaloisGroup :=
    ⟨generatedGroup.topologicalClosure,generatedGroup.isClosed_topologicalClosure⟩
  have he : IntermediateField.fixedField H.toSubgroup = ⊥ := by
    apply le_bot_iff.mp
    intro a ha
    rw [IntermediateField.mem_fixedField_iff] at ha
    exact IntermediateField.mem_bot.mpr (fixed fun z => ha (gen z)
      (generatedGroup.le_topologicalClosure (Subgroup.subset_closure (mem_range_self z))))
  have ht := InfiniteGalois.fixingSubgroup_fixedField H
  rw [he,IntermediateField.fixingSubgroup_bot] at ht
  exact ht.symm

lemma tendsto : Tendsto gen cofinite (𝓝 1) := by
  refine tendsto_def.mpr fun s hs => ?_
  obtain ⟨M,hM,hm⟩ := (krullTopology_mem_nhds_one_iff K L s).mp hs
  let b := Module.finBasis K M
  have h : ∀ᶠ z in cofinite, ∀ i, gen z (b i) = b i :=
    eventually_all.mpr fun i => eventually_fixed _
  filter_upwards [h] with z hz
  apply hm
  rw [SetLike.mem_coe,IntermediateField.mem_fixingSubgroup_iff]
  have e : ((gen z).toAlgHom.comp M.val).toLinearMap = M.val.toLinearMap :=
    b.ext hz
  intro a ha
  exact DFunLike.congr_fun e (⟨a,ha⟩ : M)

end OMA.Douady
end

noncomputable section
namespace OMA.Douady
open OAI.NumberTheory.Transcendence.Curves Kernel Set Filter Topology Polynomial
open OMA.S_mo_206362
open scoped Classical

variable {B : Index} {H : Type} [Group H]
abbrev Rep (B : Index) (H : Type) [Group H] := FreeGroup B →* H

def label (t : Rep B H) {x y : U B} (p : πpath x y) : H := t ((basis B).equiv p)

@[simp] lemma label_refl (t : Rep B H) (x : U B) : label t (.refl x) = 1 := by
  simp [label]

lemma label_trans (t : Rep B H) {x y z : U B} (p : πpath x y) (q : πpath y z) :
    label t (p.trans q) = label t q * label t p := by
  simp [label]

variable [Fintype H]

lemma exists_label (v : ℂ → H) (hv : ∀ z, z ∉ B → v z = 1) :
    ∃ t : Rep B H, ∀ᶠ A in (large : Filter Index),
      ∀ (h : B ⊆ A) (z : ℂ), label t ((loop A z).map (inc h)) = v z := by
  have ex : ∀ᶠ A in (large : Filter Index), ∃ f : B → H,
      ∀ (h : B ⊆ A) (z : ℂ), label (FreeGroup.lift f) ((loop A z).map (inc h)) = v z := by
    filter_upwards [big B] with A h
    let x := inc h (pt A)
    let b := (hasGood (restrict (cut A) h)).choose
    let φ := (FreeGroup.lift (fun i : B => v i.val)).comp
      ((b.loops x).toMonoidHom.comp (basis B |>.loops x).symm.toMonoidHom)
    let f : B → H := fun i => φ (FreeGroup.of i)
    have ef : FreeGroup.lift f = φ := FreeGroup.ext_hom _ _ fun i => FreeGroup.lift_apply_of
    refine ⟨f,fun h' z => ?_⟩
    rw [loop_eq]
    split
    · rename_i hz
      change FreeGroup.lift f ((basis B).loops x (b.gen x ⟨z,hz⟩)) = v z
      rw [ef]
      simp only [φ,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply]
      simp only [
        PathBasis.loops_apply,PathBasis.equiv_gen,FreeGroup.lift_apply_of]
    · rename_i hz
      rw [label_refl,hv _ hz]
  obtain ⟨f,hf⟩ := Ultrafilter.eventually_exists_iff.mp ex
  exact ⟨_,hf⟩

lemma polynomial_descent (p : D[X]) (h : ∀ z : ℂ, ∃ k : K, algebraMap K D k =
    p.eval (algebraMap K D (algebraMap ℂ K z))) : ∃ q : K[X], q.map (algebraMap K D) = p := by
  choose k hk using h
  obtain ⟨s,_,hs⟩ := (Set.infinite_univ (α := ℂ)).exists_subset_card_eq (p.natDegree+1)
  let v := algebraMap ℂ K
  let ι := algebraMap K D
  have hv : Function.Injective v := v.injective
  let q := Lagrange.interpolate s v k
  refine ⟨q,Polynomial.eq_of_degrees_lt_of_eval_index_eq s (ι.injective.comp hv).injOn ?_ ?_ ?_⟩
  · rw [degree_map_eq_of_injective ι.injective]
    exact Lagrange.degree_interpolate_lt _ hv.injOn
  · rw [hs]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  · intro i hi
    change (q.map ι).eval (ι (v i)) = _
    rw [eval_map,eval₂_hom, show q.eval (v i) = k i from
      Lagrange.eval_interpolate_at_node k hv.injOn hi]
    exact hk i

structure Family (t : Rep B H) where
  F : U B → H → ℂ
  diag : F (pt B) 1 = 1
  off : ∀ i, i ≠ 1 → F (pt B) i = 0
  an : ∀ y : U B, ∀ i, AnalyticAt ℂ
    (fun z => F (toU B z) (label t (direct y (toU B z)) * i)) y.val
  growth : ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ y i, ‖F y i‖ ≤ C * (1+‖y.val‖)^d

namespace Family
variable {t : Rep B H} (m : Family t)

def sectionFn (x : U B) (i : H) : Fn x := fun y p => m.F y (label t p * i)

omit [Fintype H] in
lemma hol (x : U B) (i : H) : Hol (m.sectionFn x i) := by
  intro y p
  refine (m.an y (label t p * i)).congr (.of_forall fun w => ?_)
  simp only [branch,sectionFn,label_trans,mul_assoc]

def atPt (x : U B) (i : H) := ev (m.sectionFn x i) (.refl x)
def start (B A : Index) := toU B (pt A).val
def value (i : H) : D := ↑(fun A : Index => m.atPt (start B A) i)

omit [Fintype H] in
lemma shift (i : H) {x : U B} (p : πpath x x) :
    ev (m.sectionFn x i) p = m.atPt x (label t p * i) := by
  apply localVal_congr
  exact .of_forall fun w => by
    simp only [branch,sectionFn,Path.Homotopic.Quotient.refl_trans,label_trans,mul_assoc]

lemma faithful (g h : H) (e : ∀ i, m.value (g*i) = m.value (h*i)) : g = h := by
  have he : ∀ᶠ A in (large : Filter Index), ∀ i, m.atPt (start B A) (g*i) =
      m.atPt (start B A) (h*i) := eventually_all.mpr fun i => Germ.coe_eq.mp (e i)
  obtain ⟨A,ha⟩ := he.exists
  let x := start B A
  let p := direct x (pt B)
  let a := label t p
  let i := g⁻¹ * a⁻¹
  have ee := ev_propagate (m.hol x (g*i)) (m.hol x (h*i)) (ha i) p
  have eq := (localVal_eq (m.hol x _ p) (m.hol x _ p) ee).self_of_nhds
  rw [branch_self,branch_self] at eq
  change m.F (pt B) (a * (g*i)) = m.F (pt B) (a * (h*i)) at eq
  have ea : a * (g*i) = 1 := by simp [i]
  by_contra hn
  have ne : a * (h*i) ≠ 1 := fun eh => hn (mul_right_cancel (mul_left_cancel (ea.trans eh.symm)))
  rw [ea,m.diag,m.off _ ne] at eq
  exact one_ne_zero eq

lemma value_move {v : ℂ → H}
    (ht : ∀ᶠ A in (large : Filter Index), ∀ (h : B ⊆ A) (z : ℂ),
      label t ((loop A z).map (inc h)) = v z) (z : ℂ) (i : H) :
    Move z (m.value i) (m.value (v z * i)) := by
  apply move_iff.mpr
  filter_upwards [big B,ht] with A h ha
  have e : start B A = inc h (pt A) := toU_of_mem (subU h (pt A).prop)
  simp only [e]
  refine ⟨pull h (m.sectionFn (inc h (pt A)) i),pull_hol h (m.hol _ _),?_,?_⟩
  · rw [pull_ev,πpath.map_refl];rfl
  · rw [pull_ev,m.shift,ha]

lemma product_poly (r : ℂ) : ∃ q : ℂ[X], ∀ y : U B,
    (∏ i, (r - m.F y i)) = q.eval y.val := by
  obtain ⟨n,C,hC,bound⟩ := m.growth
  refine poly_of_bound (f := fun y : U B => ∏ i, (r - m.F y i)) ?_
    (n := n * Fintype.card H) (C := (‖r‖ + C)^Fintype.card H) ?_
  · intro y
    have he (z : ℂ) : (∏ i, (r - m.F (toU B z) (label t (direct y (toU B z)) * i))) =
        ∏ i, (r - m.F (toU B z) i) :=
      Equiv.prod_comp (Equiv.mulLeft (label t (direct y (toU B z)))) (fun i => r - m.F (toU B z) i)
    exact (Finset.analyticAt_fun_prod Finset.univ
      (f := fun i z => r - m.F (toU B z) (label t (direct y (toU B z)) * i))
      (fun i _ => analyticAt_const.sub (m.an y i))).congr (.of_forall he)
  · intro y
    rw [norm_prod,pow_mul,← mul_pow,← Finset.card_univ,← Finset.prod_const]
    refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
    rw [add_mul]
    exact (norm_sub_le ..).trans (add_le_add
      (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right
        (norm_nonneg _)))) (bound y i))

def orbitPoly : D[X] := ∏ i, (X - C (m.value i))

lemma poly_eval (r : ℂ) : ∃ k : K, algebraMap K D k =
    m.orbitPoly.eval (algebraMap K D (algebraMap ℂ K r)) := by
  obtain ⟨q,hq⟩ := m.product_poly r
  have ec : algebraMap ℂ K r = algebraMap ℂ[X] K (C r) := by
    rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] K]; rfl
  refine ⟨algebraMap ℂ[X] K q,?_⟩
  rw [ec,algD_pol,algD_pol,orbitPoly,eval_prod]
  simp only [eval_sub,eval_X,eval_C]
  let Φ (x : U B) (i : H) (z : ℂ) :=
    m.F (toU B z) (label t (direct x (toU B z)) * i)
  have ee (x : U B) (i : H) : m.atPt x i = localVal x.val (Φ x i) := by
    apply localVal_congr
    exact .of_forall fun w => by
      simp only [branch,sectionFn,Path.Homotopic.Quotient.refl_trans,Φ]
  let u := Germ.coeRingHom (R := W) (large : Filter Index)
  change u (fun A => polyAt (pt A).val q) =
    ∏ i, (u (fun A => polyAt (pt A).val (C r)) - u (fun A => m.atPt (start B A) i))
  simp only [← map_sub,← map_prod]
  apply Germ.coe_eq.mpr
  filter_upwards [big B] with A h
  simp only [Finset.prod_apply,Pi.sub_apply,ee]
  let x := inc h (pt A)
  have ex : start B A = x := toU_of_mem (subU h (pt A).prop)
  rw [ex]
  let w := Germ.coeRingHom (R := ℂ) (nearZero : Filter ℂ)
  change w (fun s => q.eval (x.val+s)) =
    ∏ i, (w (fun s => (C r).eval (x.val+s)) - w (fun s => Φ x i (x.val+s)))
  simp only [← map_sub,← map_prod]
  apply Germ.coe_eq.mpr
  filter_upwards [(near x.val).eventually
    (((isOpen_U B).eventually_mem x.prop).filter_mono nhdsWithin_le_nhds)] with s hs
  simp only [Finset.prod_apply,Pi.sub_apply,eval_C,Φ]
  let y := toU B (x.val+s)
  exact (show q.eval (x.val+s) = ∏ i, (r - m.F y i) from
    by simpa only [y,coe_toU hs] using (hq y).symm).trans
    (Equiv.prod_comp (Equiv.mulLeft (label t (direct x y))) (fun i => r - m.F y i)).symm

lemma algebraic (i : H) : IsAlgebraic K (m.value i) := by
  obtain ⟨q,hq⟩ := polynomial_descent m.orbitPoly m.poly_eval
  refine ⟨q,fun he => ?_,?_⟩
  · rw [he,Polynomial.map_zero] at hq
    exact (monic_prod_X_sub_C m.value Finset.univ).ne_zero hq.symm
  · rw [aeval_def,← eval_map,hq,orbitPoly,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end Family
end OMA.Douady
end

noncomputable section
namespace OMA.Douady
open OAI.NumberTheory.Transcendence.Curves Kernel Set Filter Topology
open OMA.S_mo_206362
open scoped Classical

variable {B : Index} {H : Type} [Group H] [Fintype H]

omit [Fintype H] in
lemma family_exists (sep : SeparatorClaim.{0}) (t : Rep B H) : Nonempty (Family t) := by
  let T {x y : U B} (p : πpath x y) : H ≃ H := Equiv.mulLeft (label t p)
  have hr (x : U B) : T (.refl x) = Equiv.refl _ := by ext; simp [T]
  have ht {x y z : U B} (p : πpath x y) (q : πpath y z) : T (p.trans q) = (T p).trans (T q) := by
    ext; simp [T,label_trans]
  obtain ⟨F,hf,ho,ha,hg⟩ := sep (S := fun _ : U B => H) T hr ht (pt B) 1
  exact ⟨⟨F,hf,ho,ha,hg⟩⟩

lemma full (S : Subgroup GaloisGroup) (h : ∀ z, gen z ∈ S) (ho : (S : Set GaloisGroup) ∈ 𝓝 1) :
    ∀ σ : GaloisGroup, σ ∈ S := by
  have hsub : generatedGroup ≤ S := (Subgroup.closure_le _).mpr (by rintro _ ⟨z,rfl⟩;exact h z)
  have hcl : IsClosed (S : Set GaloisGroup) :=
    OpenSubgroup.isClosed ⟨S,S.isOpen_of_mem_nhds ho⟩
  have he := generatedGroup.topologicalClosure_minimal hsub hcl
  rw [dense] at he
  exact fun σ => he (Subgroup.mem_top _)

omit [Fintype H] in
lemma extend_unique (φ ψ : GaloisGroup →* H) (hφ : IsOpen (φ.ker : Set GaloisGroup))
    (hψ : IsOpen (ψ.ker : Set GaloisGroup)) (h : ∀ z, φ (gen z) = ψ (gen z)) : φ = ψ := by
  apply MonoidHom.ext
  refine full (φ.eqLocus ψ) h ?_
  filter_upwards [hφ.mem_nhds φ.ker.one_mem,hψ.mem_nhds ψ.ker.one_mem] with σ h₁ h₂
  exact (show φ σ = 1 from h₁).trans (show ψ σ = 1 from h₂).symm

lemma realization (a : H → L) (faithful : ∀ g h : H, (∀ i, a (g*i) = a (h*i)) → g = h)
    (v : ℂ → H) (law : ∀ z i, gen z (a i) = a (v z * i)) :
    ∃ φ : GaloisGroup →* H, IsOpen (φ.ker : Set GaloisGroup) ∧ ∀ z, φ (gen z) = v z := by
  let S : Subgroup GaloisGroup :=
    { carrier := {σ | ∃ g : H, ∀ i, σ (a i) = a (g * i)}
      one_mem' := ⟨1,by intro i; rw [one_mul];rfl⟩
      mul_mem' := by
        rintro σ τ ⟨g,hg⟩ ⟨h,hh⟩
        exact ⟨g*h,fun i => by rw [AlgEquiv.mul_apply,hh,hg,mul_assoc]⟩
      inv_mem' := by
        rintro σ ⟨g,hg⟩
        refine ⟨g⁻¹,fun i => σ.injective ?_⟩
        rw [hg,mul_inv_cancel_left]
        exact σ.apply_symm_apply (a i) }
  have nh : ∀ᶠ σ : GaloisGroup in 𝓝 1, ∀ i, σ (a i) = a i :=
    eventually_all.mpr fun i =>
      (stabilizer_isOpen_of_isIntegral (K := K) (a i)).mem_nhds
        (MulAction.stabilizer GaloisGroup (a i)).one_mem
  have he : ∀ σ : GaloisGroup, ∃ g : H, ∀ i, σ (a i) = a (g*i) := by
    refine full S (fun z => ⟨v z,law z⟩) ?_
    filter_upwards [nh] with σ h
    exact ⟨1,by simpa using h⟩
  choose f hf using he
  let φ : GaloisGroup →* H :=
    { toFun := f
      map_one' := faithful _ _ fun i => by rw [← hf,one_mul]; rfl
      map_mul' := fun σ τ => faithful _ _ fun i => by
        rw [← hf,AlgEquiv.mul_apply,hf τ,hf σ,mul_assoc] }
  refine ⟨φ,φ.ker.isOpen_of_mem_nhds (g := 1) ?_,fun z => faithful _ _ fun i =>
    (hf (gen z) i).symm.trans (law z i)⟩
  filter_upwards [nh] with σ h
  exact faithful (f σ) 1 fun i => by rw [← hf,h,one_mul]

lemma exists_extend (sep : SeparatorClaim.{0}) (v : ℂ → H) (hv : {z | v z ≠ 1}.Finite) :
    ∃ φ : GaloisGroup →* H, IsOpen (φ.ker : Set GaloisGroup) ∧ ∀ z, φ (gen z) = v z := by
  obtain ⟨t,ht⟩ := exists_label (B := hv.toFinset) v (by simp)
  obtain ⟨m⟩ := family_exists sep t
  choose a ha using fun i => emb_range (m.algebraic i)
  refine realization a (fun g h he => m.faithful g h fun i => ?_) v ?_
  · rw [← ha,← ha,he]
  · intro z i
    apply emb.injective
    apply (move_gen z _).unique
    change Move z (emb (a i)) (emb (a (v z * i)))
    rw [ha,ha]
    exact m.value_move ht z i

lemma injective (sep : SeparatorClaim.{0}) : Function.Injective gen := by
  intro x y e
  by_contra h
  let v (z : ℂ) : Equiv.Perm Bool := if z = x then Equiv.swap true false else 1
  have hv : {z | v z ≠ 1}.Finite := (finite_singleton x).subset fun z hz =>
    by_contra fun hn => hz (if_neg hn)
  obtain ⟨φ,_,hφ⟩ := exists_extend sep v hv
  have eq := (hφ x).symm.trans ((congrArg φ e).trans (hφ y))
  simpa [v,Ne.symm h] using DFunLike.congr_fun eq true

end OMA.Douady
end

open OMA.Douady OAI.NumberTheory.Transcendence.Curves.Kernel in
theorem OMA.solution : type_of% @OMA.S_mo_206362.main := by
  have sep : SeparatorClaim.{0} := @SeparatorClaim.assemblyStep.{0}
  refine ⟨gen,injective sep,tendsto,dense,?_⟩
  intro H _ _ v hv
  let := Fintype.ofFinite H
  obtain ⟨φ,ho,hφ⟩ := exists_extend sep v hv
  exact ⟨φ,⟨ho,hφ⟩,fun ψ hψ => extend_unique ψ φ hψ.1 ho fun z =>
    (hψ.2 z).trans (hφ z).symm⟩
